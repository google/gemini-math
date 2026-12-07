/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-
  MultiPlayerParallelRepetition.FinSum
  Self-contained finite enumerations (`FinEnum`), equivalences (`Equiv`), rational
  finite sums/products (`fsum`, `finProd`), weighted Cauchy-Schwarz, Bernoulli
  inequalities, and basic decidability helpers in pure Lean 4 (`Init` only).
-/

@[expose] public section

namespace MultiPlayerParallelRepetition

/-- Explicit bijection between two types. -/
structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Equiv

def refl (α : Type u) : Equiv α α where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def symm (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by rw [e₁.right_inv, e₂.right_inv]

theorem injective (e : Equiv α β) : ∀ ⦃x y⦄, e.toFun x = e.toFun y → x = y := by
  intro x y h
  have := congrArg e.invFun h
  simpa [e.left_inv] using this

end Equiv

/-- Explicit duplicate-free exhaustive enumeration of a finite `Type`. -/
structure FinEnum (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x : α, x ∈ elems

namespace ListHelpers

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ ⦃x y⦄, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hf h.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨x, hx, hfx⟩
    exact h.1 (hf hfx ▸ hx)

theorem nodup_append_of_disjoint {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ → x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h₂, _ => h₂
  | a :: t, l₂, h₁, h₂, hdisj => by
    rw [List.cons_append, List.nodup_cons]
    rw [List.nodup_cons] at h₁
    refine ⟨?_, nodup_append_of_disjoint h₁.2 h₂ (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rw [List.mem_append]
    rintro (ht | hl₂)
    · exact h₁.1 ht
    · exact hdisj a List.mem_cons_self hl₂

theorem nodup_ofFn_id : ∀ n : Nat, (List.ofFn (fun i : Fin n => i)).Nodup
  | 0 => by simp
  | n + 1 => by
    rw [List.ofFn_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm
      rw [List.mem_ofFn] at hm
      rcases hm with ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
    · have hmap : (List.ofFn (fun i : Fin n => i.succ)) =
          (List.ofFn (fun i : Fin n => i)).map Fin.succ := by
        rw [List.map_ofFn]; rfl
      rw [hmap]
      exact nodup_map_of_inj (fun _ _ h => Fin.succ_inj.mp h) (nodup_ofFn_id n)

theorem perm_of_nodup_iff {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → List.Perm l₁ l₂
  | [], l₂, _, _, hiff => by
    cases l₂ with
    | nil => exact List.Perm.refl []
    | cons b t =>
      exfalso
      exact List.not_mem_nil ((hiff b).mpr List.mem_cons_self)
  | a :: t, l₂, h₁, h₂, hiff => by
    rw [List.nodup_cons] at h₁
    have ha₂ : a ∈ l₂ := (hiff a).mp List.mem_cons_self
    have hp_erase : List.Perm l₂ (a :: l₂.erase a) := List.perm_cons_erase ha₂
    have h_erase_nodup : (l₂.erase a).Nodup := h₂.erase a
    have h_erase_iff : ∀ x, x ∈ t ↔ x ∈ l₂.erase a := by
      intro x
      constructor
      · intro hxt
        have hxa : x ≠ a := fun h => h₁.1 (h ▸ hxt)
        have hxl₂ : x ∈ l₂ := (hiff x).mp (List.mem_cons_of_mem a hxt)
        exact (List.mem_erase_of_ne hxa).mpr hxl₂
      · intro hxe
        by_cases hxa : x = a
        · subst hxa
          exfalso
          have hnd : (x :: l₂.erase x).Nodup := hp_erase.nodup_iff.mp h₂
          rw [List.nodup_cons] at hnd
          exact hnd.1 hxe
        · have hxl₂ : x ∈ l₂ := List.mem_of_mem_erase hxe
          rcases List.mem_cons.mp ((hiff x).mpr hxl₂) with heq | hxt
          · exact absurd heq hxa
          · exact hxt
    have ih := perm_of_nodup_iff h₁.2 h_erase_nodup h_erase_iff
    exact (ih.cons a).trans hp_erase.symm

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, h₁, hsub => by
    rw [List.nodup_cons] at h₁
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hp : List.Perm l₂ (a :: l₂.erase a) := List.perm_cons_erase ha
    have hlen : l₂.length = (l₂.erase a).length + 1 := by
      simpa using hp.length_eq
    have hsub' : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hxt
      have hne : x ≠ a := fun h => h₁.1 (h ▸ hxt)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hxt))
    have ih := length_le_of_nodup_subset h₁.2 hsub'
    simp only [List.length_cons]
    omega

end ListHelpers

namespace FinEnum

def ofEquiv {α β : Type} (e : Equiv α β) (h : FinEnum α) : FinEnum β where
  elems := h.elems.map e.toFun
  nodup := ListHelpers.nodup_map_of_inj e.injective h.nodup
  complete y := by
    rw [List.mem_map]
    exact ⟨e.invFun y, h.complete _, e.right_inv y⟩

def fin (n : Nat) : FinEnum (Fin n) where
  elems := List.ofFn (fun i : Fin n => i)
  nodup := ListHelpers.nodup_ofFn_id n
  complete i := by
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩

@[simp] theorem fin_length (n : Nat) : (fin n).elems.length = n := by
  simp [fin]

def punit : FinEnum PUnit where
  elems := [PUnit.unit]
  nodup := by simp
  complete u := by cases u; simp

def bool : FinEnum Bool where
  elems := [true, false]
  nodup := by decide
  complete b := by cases b <;> simp

def option {α : Type} (hα : FinEnum α) : FinEnum (Option α) where
  elems := none :: hα.elems.map some
  nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ListHelpers.nodup_map_of_inj (fun _ _ h => Option.some.inj h) hα.nodup⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨_, _, h⟩
    cases h
  complete x := by
    cases x with
    | none => exact List.mem_cons_self
    | some a =>
      apply List.mem_cons_of_mem
      rw [List.mem_map]
      exact ⟨a, hα.complete a, rfl⟩

def prod {α β : Type} (hα : FinEnum α) (hβ : FinEnum β) : FinEnum (α × β) where
  elems := hα.elems.flatMap (fun a => hβ.elems.map (fun b => (a, b)))
  nodup := by
    have aux : ∀ {l : List α}, l.Nodup →
        (l.flatMap (fun a => hβ.elems.map (fun b => (a, b)))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons]
        apply ListHelpers.nodup_append_of_disjoint
        · exact ListHelpers.nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) hβ.nodup
        · exact ih hl.2
        · intro p hp₁ hp₂
          rw [List.mem_map] at hp₁
          rcases hp₁ with ⟨b, _, rfl⟩
          rw [List.mem_flatMap] at hp₂
          rcases hp₂ with ⟨a', ha', hp₂⟩
          rw [List.mem_map] at hp₂
          rcases hp₂ with ⟨b', _, heq⟩
          cases heq
          exact hl.1 ha'
    exact aux hα.nodup
  complete p := by
    rcases p with ⟨a, b⟩
    rw [List.mem_flatMap]
    refine ⟨a, hα.complete a, ?_⟩
    rw [List.mem_map]
    exact ⟨b, hβ.complete b, rfl⟩

def sum {α β : Type} (hα : FinEnum α) (hβ : FinEnum β) : FinEnum (α ⊕ β) where
  elems := (hα.elems.map Sum.inl) ++ (hβ.elems.map Sum.inr)
  nodup := by
    apply ListHelpers.nodup_append_of_disjoint
    · exact ListHelpers.nodup_map_of_inj (fun _ _ h => Sum.inl.inj h) hα.nodup
    · exact ListHelpers.nodup_map_of_inj (fun _ _ h => Sum.inr.inj h) hβ.nodup
    · intro x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨a, _, rfl⟩
      rcases hx₂ with ⟨b, _, h⟩
      cases h
  complete x := by
    rw [List.mem_append]
    cases x with
    | inl a => left; rw [List.mem_map]; exact ⟨a, hα.complete a, rfl⟩
    | inr b => right; rw [List.mem_map]; exact ⟨b, hβ.complete b, rfl⟩

def filterSubtype {α : Type} (p : α → Prop) [DecidablePred p] : List α → List {x : α // p x}
  | [] => []
  | a :: t => if ha : p a then ⟨a, ha⟩ :: filterSubtype p t else filterSubtype p t

theorem mem_filterSubtype {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ (l : List α) (x : {x : α // p x}), x ∈ filterSubtype p l ↔ x.val ∈ l
  | [], _ => by simp [filterSubtype]
  | a :: t, ⟨x, hx⟩ => by
    simp only [filterSubtype]
    split
    · next ha =>
      simp only [List.mem_cons, Subtype.mk.injEq, mem_filterSubtype p t]
    · next ha =>
      simp only [mem_filterSubtype p t, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hxt)
        · exact absurd hx ha
        · exact hxt

theorem nodup_filterSubtype {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ {l : List α}, l.Nodup → (filterSubtype p l).Nodup
  | [], _ => List.Pairwise.nil
  | a :: t, hl => by
    rw [List.nodup_cons] at hl
    simp only [filterSubtype]
    split
    · next ha =>
      rw [List.nodup_cons]
      refine ⟨?_, nodup_filterSubtype p hl.2⟩
      intro hm
      rw [mem_filterSubtype] at hm
      exact hl.1 hm
    · exact nodup_filterSubtype p hl.2

def subtype {α : Type} (hα : FinEnum α) (p : α → Prop) [DecidablePred p] :
    FinEnum {x : α // p x} where
  elems := filterSubtype p hα.elems
  nodup := nodup_filterSubtype p hα.nodup
  complete x := (mem_filterSubtype p hα.elems x).mpr (hα.complete x.val)

def listMemToFin {α : Type} [DecidableEq α] :
    (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, hx => nomatch hx
  | a :: t, x, hx =>
    if hxa : x = a then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd rfl hxa
        · exact hxt
      (listMemToFin t x hxt).succ

def finToListMem {α : Type} : (l : List α) → Fin l.length → {x : α // x ∈ l}
  | [], i => Fin.elim0 i
  | a :: _, ⟨0, _⟩ => ⟨a, List.mem_cons_self⟩
  | a :: t, ⟨j + 1, hj⟩ =>
    let r := finToListMem t ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    ⟨r.val, List.mem_cons_of_mem a r.property⟩

theorem finToListMem_listMemToFin {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (hx : x ∈ l), (finToListMem l (listMemToFin l x hx)).val = x
  | [], _, hx => nomatch hx
  | a :: t, x, hx => by
    unfold listMemToFin
    split
    · next hxa => exact hxa.symm
    · next hxa =>
      have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd rfl hxa
        · exact hxt
      exact finToListMem_listMemToFin t x hxt

theorem listMemToFin_finToListMem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (_hl : l.Nodup) (i : Fin l.length),
      listMemToFin l (finToListMem l i).val (finToListMem l i).property = i
  | [], _, i => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩ => by
    simp [finToListMem, listMemToFin]
  | a :: t, hl, ⟨j + 1, hj⟩ => by
    rw [List.nodup_cons] at hl
    have hne : (finToListMem t ⟨j, Nat.lt_of_succ_lt_succ hj⟩).val ≠ a :=
      fun heq => hl.1 (heq ▸ (finToListMem t ⟨j, Nat.lt_of_succ_lt_succ hj⟩).property)
    dsimp only [finToListMem, listMemToFin]
    rw [dif_neg hne]
    exact congrArg Fin.succ (listMemToFin_finToListMem t hl.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

def toFin {α : Type} [DecidableEq α] (hα : FinEnum α) : Equiv α (Fin hα.elems.length) where
  toFun x := listMemToFin hα.elems x (hα.complete x)
  invFun i := (finToListMem hα.elems i).val
  left_inv x := finToListMem_listMemToFin hα.elems x (hα.complete x)
  right_inv i := listMemToFin_finToListMem hα.elems hα.nodup i

def finZeroPiEquiv (β : Fin 0 → Type) : Equiv PUnit ((i : Fin 0) → β i) where
  toFun _ i := Fin.elim0 i
  invFun _ := PUnit.unit
  left_inv u := by cases u; rfl
  right_inv f := funext (fun i => Fin.elim0 i)

def finSuccPiEquiv {n : Nat} (β : Fin (n + 1) → Type) :
    Equiv (β 0 × ((i : Fin n) → β i.succ)) ((i : Fin (n + 1)) → β i) where
  toFun p := Fin.cases p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    rcases p with ⟨x, g⟩
    simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

def finPi : {n : Nat} → {β : Fin n → Type} → (∀ i, FinEnum (β i)) → FinEnum ((i : Fin n) → β i)
  | 0, β, _ => ofEquiv (finZeroPiEquiv β) punit
  | _ + 1, β, h => ofEquiv (finSuccPiEquiv β) (prod (h 0) (finPi (fun i => h i.succ)))

def sigma {α : Type} {β : α → Type} (hα : FinEnum α) (hβ : ∀ a, FinEnum (β a)) :
    FinEnum (Sigma β) where
  elems := hα.elems.flatMap (fun a => (hβ a).elems.map (fun b => ⟨a, b⟩))
  nodup := by
    have aux : ∀ {l : List α}, l.Nodup →
        (l.flatMap (fun a => (hβ a).elems.map (fun b => (⟨a, b⟩ : Sigma β)))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons]
        apply ListHelpers.nodup_append_of_disjoint
        · refine ListHelpers.nodup_map_of_inj ?_ (hβ a).nodup
          intro b₁ b₂ heq
          cases heq
          rfl
        · exact ih hl.2
        · intro p hp₁ hp₂
          rw [List.mem_map] at hp₁
          rcases hp₁ with ⟨b, _, rfl⟩
          rw [List.mem_flatMap] at hp₂
          rcases hp₂ with ⟨a', ha', hp₂⟩
          rw [List.mem_map] at hp₂
          rcases hp₂ with ⟨b', _, heq⟩
          cases heq
          exact hl.1 ha'
    exact aux hα.nodup
  complete s := by
    rcases s with ⟨a, b⟩
    rw [List.mem_flatMap]
    refine ⟨a, hα.complete a, ?_⟩
    rw [List.mem_map]
    exact ⟨b, (hβ a).complete b, rfl⟩

theorem prod_length {α β : Type} (hα : FinEnum α) (hβ : FinEnum β) :
    (prod hα hβ).elems.length = hα.elems.length * hβ.elems.length := by
  simp only [prod]
  induction hα.elems with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]

theorem ofEquiv_length {α β : Type} (e : Equiv α β) (h : FinEnum α) :
    (ofEquiv e h).elems.length = h.elems.length := by
  simp [ofEquiv]

theorem length_pos_of_inh {α : Type} (hα : FinEnum α) (inh : Inhabited α) :
    0 < hα.elems.length := by
  have hm := hα.complete inh.default
  cases h : hα.elems with
  | nil => rw [h] at hm; cases hm
  | cons _ _ => simp

def finProdNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => f 0 * finProdNat (fun i => f i.succ)

theorem finPi_length : ∀ {k : Nat} {β : Fin k → Type} (hβ : ∀ p, FinEnum (β p)),
    (finPi hβ).elems.length = finProdNat (fun p => (hβ p).elems.length)
  | 0, _, _ => by simp [finPi, ofEquiv, punit, finProdNat]
  | _ + 1, _, hβ => by
    simp [finPi, ofEquiv_length, prod_length, finPi_length (fun i => hβ i.succ), finProdNat]

theorem finPi_const_length : ∀ {α : Type} (n : Nat) (hα : FinEnum α),
    (finPi (fun _ : Fin n => hα)).elems.length = hα.elems.length ^ n
  | _, 0, _ => by simp [finPi, ofEquiv, punit]
  | α, n + 1, hα => by
    simp only [finPi, ofEquiv_length, prod_length, finPi_const_length n hα]
    rw [Nat.pow_succ, Nat.mul_comm]

def arrow {α β : Type} [DecidableEq α] (hα : FinEnum α) (hβ : FinEnum β) : FinEnum (α → β) :=
  let e := hα.toFin
  let eArr : Equiv ((_ : Fin hα.elems.length) → β) (α → β) :=
    { toFun := fun g a => g (e.toFun a)
      invFun := fun f i => f (e.invFun i)
      left_inv := fun g => funext (fun i => by simp [e.right_inv])
      right_inv := fun f => funext (fun a => by simp [e.left_inv]) }
  ofEquiv eArr (finPi (fun _ => hβ))

theorem length_eq_of_decEq {α : Type} [DecidableEq α] (h₁ h₂ : FinEnum α) :
    h₁.elems.length = h₂.elems.length :=
  (ListHelpers.perm_of_nodup_iff h₁.nodup h₂.nodup
    (fun x => ⟨fun _ => h₂.complete x, fun _ => h₁.complete x⟩)).length_eq

end FinEnum

/-! ### Constructive `DecidableEq` helpers -/

def decEqDepFinPi : {m : Nat} → {β : Fin m → Type} → (∀ i, DecidableEq (β i)) →
    DecidableEq ((i : Fin m) → β i)
  | 0, _, _ => fun _ _ => isTrue (funext (fun i => Fin.elim0 i))
  | _ + 1, _, hβ => fun f g =>
    match hβ 0 (f 0) (g 0) with
    | isFalse h0 => isFalse (fun hfg => h0 (congrFun hfg 0))
    | isTrue h0 =>
      match decEqDepFinPi (fun i => hβ i.succ) (fun i => f i.succ) (fun i => g i.succ) with
      | isFalse hrest =>
        isFalse (fun hfg => hrest (funext (fun i => congrFun hfg i.succ)))
      | isTrue hrest =>
        isTrue (funext (fun i => Fin.cases h0 (fun j => congrFun hrest j) i))

def decEqFinArrow {m : Nat} {α : Type} (hα : DecidableEq α) : DecidableEq (Fin m → α) :=
  decEqDepFinPi (fun _ => hα)

def decEqArrow {α β : Type} (hα : FinEnum α) (hβ : DecidableEq β) : DecidableEq (α → β) :=
  fun f g =>
    if h : hα.elems.all (fun a => decide (@Eq β (f a) (g a))) = true then
      isTrue (funext (fun a => by
        have ha := List.all_eq_true.mp h a (hα.complete a)
        exact of_decide_eq_true ha))
    else
      isFalse (fun hfg => by
        apply h
        apply List.all_eq_true.mpr
        intro a _
        rw [hfg]
        exact decide_eq_true rfl)

def decEqProd {α β : Type} (hα : DecidableEq α) (hβ : DecidableEq β) : DecidableEq (α × β) :=
  fun x y =>
    match hα x.1 y.1, hβ x.2 y.2 with
    | isTrue h1, isTrue h2 => isTrue (by cases x; cases y; cases h1; cases h2; rfl)
    | isFalse h1, _ => isFalse (fun h => h1 (congrArg Prod.fst h))
    | _, isFalse h2 => isFalse (fun h => h2 (congrArg Prod.snd h))

def decEqSum {α β : Type} (hα : DecidableEq α) (hβ : DecidableEq β) : DecidableEq (α ⊕ β) :=
  fun x y =>
    match x, y with
    | Sum.inl a₁, Sum.inl a₂ =>
      match hα a₁ a₂ with
      | isTrue h => isTrue (congrArg Sum.inl h)
      | isFalse h => isFalse (fun heq => h (Sum.inl.inj heq))
    | Sum.inr b₁, Sum.inr b₂ =>
      match hβ b₁ b₂ with
      | isTrue h => isTrue (congrArg Sum.inr h)
      | isFalse h => isFalse (fun heq => h (Sum.inr.inj heq))
    | Sum.inl _, Sum.inr _ => isFalse (fun h => by cases h)
    | Sum.inr _, Sum.inl _ => isFalse (fun h => by cases h)

def decEqOption {α : Type} (hα : DecidableEq α) : DecidableEq (Option α) :=
  fun x y =>
    match x, y with
    | none, none => isTrue rfl
    | some a₁, some a₂ =>
      match hα a₁ a₂ with
      | isTrue h => isTrue (congrArg some h)
      | isFalse h => isFalse (fun heq => h (Option.some.inj heq))
    | none, some _ => isFalse (fun h => by cases h)
    | some _, none => isFalse (fun h => by cases h)

def decEqSubtype {α : Type} {p : α → Prop} (hα : DecidableEq α) :
    DecidableEq {x : α // p x} :=
  fun a b =>
    match hα a.val b.val with
    | isTrue h => isTrue (Subtype.ext h)
    | isFalse h => isFalse (fun heq => h (congrArg Subtype.val heq))

/-! ### Finite rational sums and products -/

def rsum {α : Type} (l : List α) (f : α → Rat) : Rat :=
  match l with
  | [] => 0
  | a :: t => f a + rsum t f

def rprod {α : Type} (l : List α) (f : α → Rat) : Rat :=
  match l with
  | [] => 1
  | a :: t => f a * rprod t f

@[simp] theorem rsum_nil {α : Type} (f : α → Rat) : rsum ([] : List α) f = 0 := rfl
@[simp] theorem rsum_cons {α : Type} (a : α) (t : List α) (f : α → Rat) :
    rsum (a :: t) f = f a + rsum t f := rfl

@[simp] theorem rprod_nil {α : Type} (f : α → Rat) : rprod ([] : List α) f = 1 := rfl
@[simp] theorem rprod_cons {α : Type} (a : α) (t : List α) (f : α → Rat) :
    rprod (a :: t) f = f a * rprod t f := rfl

theorem rsum_append {α : Type} (l₁ l₂ : List α) (f : α → Rat) :
    rsum (l₁ ++ l₂) f = rsum l₁ f + rsum l₂ f := by
  induction l₁ with
  | nil => simp; grind
  | cons a t ih => simp [ih]; grind

theorem rprod_append {α : Type} (l₁ l₂ : List α) (f : α → Rat) :
    rprod (l₁ ++ l₂) f = rprod l₁ f * rprod l₂ f := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih]; grind

theorem rsum_map {α β : Type} (l : List α) (g : α → β) (f : β → Rat) :
    rsum (l.map g) f = rsum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem rprod_map {α β : Type} (l : List α) (g : α → β) (f : β → Rat) :
    rprod (l.map g) f = rprod l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem rsum_congr {α : Type} {l : List α} {f g : α → Rat} (h : ∀ x ∈ l, f x = g x) :
    rsum l f = rsum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [rsum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem rprod_congr {α : Type} {l : List α} {f g : α → Rat} (h : ∀ x ∈ l, f x = g x) :
    rprod l f = rprod l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [rprod_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem rsum_zero {α : Type} (l : List α) : rsum l (fun _ => (0 : Rat)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [ih]; grind

theorem rsum_const {α : Type} (l : List α) (c : Rat) :
    rsum l (fun _ => c) = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons _ t ih =>
    simp only [rsum_cons, ih, List.length_cons, Rat.natCast_add]
    grind

theorem rsum_add {α : Type} (l : List α) (f g : α → Rat) :
    rsum l (fun x => f x + g x) = rsum l f + rsum l g := by
  induction l with
  | nil => simp; grind
  | cons a t ih => simp [ih]; grind

theorem rsum_sub {α : Type} (l : List α) (f g : α → Rat) :
    rsum l (fun x => f x - g x) = rsum l f - rsum l g := by
  induction l with
  | nil => simp; grind
  | cons a t ih => simp [ih]; grind

theorem rsum_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    rsum l (fun x => c * f x) = c * rsum l f := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; grind

theorem rsum_mul_right {α : Type} (l : List α) (f : α → Rat) (c : Rat) :
    rsum l (fun x => f x * c) = rsum l f * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; grind

theorem rsum_nonneg {α : Type} {l : List α} {f : α → Rat} (hf : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ rsum l f := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a t ih =>
    simp only [rsum_cons]
    have ha := hf a List.mem_cons_self
    have ht := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    grind

theorem rsum_le_rsum {α : Type} {l : List α} {f g : α → Rat} (h : ∀ x ∈ l, f x ≤ g x) :
    rsum l f ≤ rsum l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a t ih =>
    simp only [rsum_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    grind

theorem rsum_perm {α : Type} {l₁ l₂ : List α} (hp : List.Perm l₁ l₂) (f : α → Rat) :
    rsum l₁ f = rsum l₂ f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem rprod_perm {α : Type} {l₁ l₂ : List α} (hp : List.Perm l₁ l₂) (f : α → Rat) :
    rprod l₁ f = rprod l₂ f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem rsum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Rat) :
    rsum l₁ (fun a => rsum l₂ (fun b => f a b)) =
      rsum l₂ (fun b => rsum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [rsum_zero]
  | cons a t ih => simp [ih, rsum_add]

theorem mem_le_rsum_of_nonneg {α : Type} {l : List α} {f : α → Rat} {x : α}
    (hx : x ∈ l) (hf : ∀ y ∈ l, 0 ≤ f y) : f x ≤ rsum l f := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [rsum_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have ht : 0 ≤ rsum t f := rsum_nonneg (fun y hy => hf y (List.mem_cons_of_mem x hy))
      grind
    · have ha : 0 ≤ f a := hf a List.mem_cons_self
      have hle := ih hxt (fun y hy => hf y (List.mem_cons_of_mem a hy))
      grind

def fsum {α : Type} (hα : FinEnum α) (f : α → Rat) : Rat :=
  rsum hα.elems f

theorem fsum_irrel {α : Type} [DecidableEq α] (h₁ h₂ : FinEnum α) (f : α → Rat) :
    fsum h₁ f = fsum h₂ f := by
  apply rsum_perm
  exact ListHelpers.perm_of_nodup_iff h₁.nodup h₂.nodup
    (fun x => ⟨fun _ => h₂.complete x, fun _ => h₁.complete x⟩)

theorem fsum_congr {α : Type} (hα : FinEnum α) {f g : α → Rat} (h : ∀ x, f x = g x) :
    fsum hα f = fsum hα g :=
  rsum_congr (fun x _ => h x)

theorem fsum_zero {α : Type} (hα : FinEnum α) : fsum hα (fun _ => 0) = 0 :=
  rsum_zero hα.elems

theorem fsum_const {α : Type} (hα : FinEnum α) (c : Rat) :
    fsum hα (fun _ => c) = (hα.elems.length : Rat) * c :=
  rsum_const hα.elems c

theorem fsum_add {α : Type} (hα : FinEnum α) (f g : α → Rat) :
    fsum hα (fun x => f x + g x) = fsum hα f + fsum hα g :=
  rsum_add hα.elems f g

theorem fsum_sub {α : Type} (hα : FinEnum α) (f g : α → Rat) :
    fsum hα (fun x => f x - g x) = fsum hα f - fsum hα g :=
  rsum_sub hα.elems f g

theorem fsum_mul_left {α : Type} (hα : FinEnum α) (c : Rat) (f : α → Rat) :
    fsum hα (fun x => c * f x) = c * fsum hα f :=
  rsum_mul_left hα.elems c f

theorem fsum_mul_right {α : Type} (hα : FinEnum α) (f : α → Rat) (c : Rat) :
    fsum hα (fun x => f x * c) = fsum hα f * c :=
  rsum_mul_right hα.elems f c

theorem fsum_comm {α β : Type} (hα : FinEnum α) (hβ : FinEnum β) (f : α → β → Rat) :
    fsum hα (fun a => fsum hβ (fun b => f a b)) =
      fsum hβ (fun b => fsum hα (fun a => f a b)) :=
  rsum_comm hα.elems hβ.elems f

theorem fsum_nonneg {α : Type} (hα : FinEnum α) {f : α → Rat} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ fsum hα f :=
  rsum_nonneg (fun x _ => hf x)

theorem fsum_le_fsum {α : Type} (hα : FinEnum α) {f g : α → Rat} (h : ∀ x, f x ≤ g x) :
    fsum hα f ≤ fsum hα g :=
  rsum_le_rsum (fun x _ => h x)

theorem le_fsum_of_nonneg {α : Type} (hα : FinEnum α) {f : α → Rat} (x : α)
    (hf : ∀ y, 0 ≤ f y) : f x ≤ fsum hα f :=
  mem_le_rsum_of_nonneg (hα.complete x) (fun y _ => hf y)

theorem fsum_ofEquiv {α β : Type} (e : Equiv α β) (hα : FinEnum α) (f : β → Rat) :
    fsum (FinEnum.ofEquiv e hα) f = fsum hα (fun a => f (e.toFun a)) := by
  simp [fsum, FinEnum.ofEquiv, rsum_map]

theorem fsum_equiv {α β : Type} [DecidableEq β]
    (e : Equiv α β) (hα : FinEnum α) (hβ : FinEnum β) (f : β → Rat) :
    fsum hα (fun a => f (e.toFun a)) = fsum hβ f := by
  rw [← fsum_ofEquiv e hα f]
  exact fsum_irrel (FinEnum.ofEquiv e hα) hβ f

theorem fsum_punit (f : PUnit → Rat) : fsum FinEnum.punit f = f PUnit.unit := by
  simp [fsum, FinEnum.punit, rsum]; grind

theorem fsum_bool (f : Bool → Rat) : fsum FinEnum.bool f = f true + f false := by
  simp [fsum, FinEnum.bool, rsum]; grind

theorem fsum_prod {α β : Type} (hα : FinEnum α) (hβ : FinEnum β) (f : α × β → Rat) :
    fsum (FinEnum.prod hα hβ) f = fsum hα (fun a => fsum hβ (fun b => f (a, b))) := by
  simp only [fsum, FinEnum.prod]
  induction hα.elems with
  | nil => rfl
  | cons a t ih =>
    simp [List.flatMap_cons, rsum_append, rsum_map, ih]

theorem fsum_subtype_eq_if {α : Type} (hα : FinEnum α) (p : α → Prop) [DecidablePred p]
    (f : α → Rat) :
    fsum (FinEnum.subtype hα p) (fun x => f x.val) =
      fsum hα (fun a => if p a then f a else 0) := by
  simp only [fsum, FinEnum.subtype]
  induction hα.elems with
  | nil => rfl
  | cons a t ih =>
    simp only [FinEnum.filterSubtype]
    split
    · next ha => simp [ha, ih]
    · next ha => simp [ha, ih]; grind

theorem fsum_eq_single {α : Type} [DecidableEq α] (hα : FinEnum α) (x₀ : α) (f : α → Rat)
    (hzero : ∀ x, x ≠ x₀ → f x = 0) : fsum hα f = f x₀ := by
  have hp : List.Perm hα.elems (x₀ :: hα.elems.erase x₀) :=
    List.perm_cons_erase (hα.complete x₀)
  have hnd : (x₀ :: hα.elems.erase x₀).Nodup := hp.nodup_iff.mp hα.nodup
  rw [List.nodup_cons] at hnd
  calc
    fsum hα f = rsum (x₀ :: hα.elems.erase x₀) f := rsum_perm hp f
    _ = f x₀ + rsum (hα.elems.erase x₀) f := rfl
    _ = f x₀ + rsum (hα.elems.erase x₀) (fun _ => 0) := by
      congr 1
      apply rsum_congr
      intro x hx
      exact hzero x (fun heq => hnd.1 (heq ▸ hx))
    _ = f x₀ := by rw [rsum_zero]; grind

theorem fsum_fiberwise {α β : Type} [DecidableEq β]
    (hα : FinEnum α) (hβ : FinEnum β) (π : α → β) (f : α → Rat) :
    fsum hα f = fsum hβ (fun b => fsum hα (fun a => if π a = b then f a else 0)) := by
  have h_inner : ∀ a : α, fsum hβ (fun b => if π a = b then f a else 0) = f a := by
    intro a
    rw [fsum_eq_single hβ (π a)]
    · simp
    · intro b hb
      have hne : π a ≠ b := Ne.symm hb
      simp [hne]
  calc
    fsum hα f = fsum hα (fun a => fsum hβ (fun b => if π a = b then f a else 0)) :=
      fsum_congr hα (fun a => (h_inner a).symm)
    _ = fsum hβ (fun b => fsum hα (fun a => if π a = b then f a else 0)) :=
      fsum_comm hα hβ _

def finProd : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i => f i.succ)

@[simp] theorem finProd_zero (f : Fin 0 → Rat) : finProd f = 1 := rfl
@[simp] theorem finProd_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    finProd f = f 0 * finProd (fun i => f i.succ) := rfl

theorem finProd_congr : ∀ {n : Nat} {f g : Fin n → Rat}, (∀ i, f i = g i) → finProd f = finProd g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [finProd_succ]
    rw [h 0, finProd_congr (fun i => h i.succ)]

theorem finProd_const : ∀ (n : Nat) (c : Rat), finProd (fun _ : Fin n => c) = c ^ n
  | 0, c => by simp
  | n + 1, c => by
    simp only [finProd_succ, finProd_const n c]
    grind

theorem finProd_mul_distrib : ∀ {n : Nat} (f g : Fin n → Rat),
    finProd (fun i => f i * g i) = finProd f * finProd g
  | 0, _, _ => by simp
  | n + 1, f, g => by
    simp only [finProd_succ, finProd_mul_distrib (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem finProd_div_distrib : ∀ {n : Nat} (f g : Fin n → Rat),
    finProd (fun i => f i / g i) = finProd f / finProd g
  | 0, _, _ => by simp; grind
  | n + 1, f, g => by
    simp only [finProd_succ, finProd_div_distrib (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem finProd_nonneg : ∀ {n : Nat} {f : Fin n → Rat}, (∀ i, 0 ≤ f i) → 0 ≤ finProd f
  | 0, _, _ => by simp; grind
  | _ + 1, _, hf => Rat.mul_nonneg (hf 0) (finProd_nonneg (fun i => hf i.succ))

theorem finProd_pos : ∀ {n : Nat} {f : Fin n → Rat}, (∀ i, 0 < f i) → 0 < finProd f
  | 0, _, _ => by simp; grind
  | _ + 1, _, hf => Rat.mul_pos (hf 0) (finProd_pos (fun i => hf i.succ))

theorem finProd_le_finProd : ∀ {n : Nat} {f g : Fin n → Rat},
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → finProd f ≤ finProd g
  | 0, _, _, _, _ => Rat.le_refl
  | n + 1, f, g, hf, hfg => by
    simp only [finProd_succ]
    have ih := finProd_le_finProd (fun i => hf i.succ) (fun i => hfg i.succ)
    have hpf : 0 ≤ finProd (fun i => f i.succ) := finProd_nonneg (fun i => hf i.succ)
    have hg0 : 0 ≤ g 0 := Rat.le_trans (hf 0) (hfg 0)
    have h1 : f 0 * finProd (fun i => f i.succ) ≤ g 0 * finProd (fun i => f i.succ) := by
      have : 0 ≤ (g 0 - f 0) * finProd (fun i => f i.succ) :=
        Rat.mul_nonneg (by have := hfg 0; grind) hpf
      grind
    have h2 : g 0 * finProd (fun i => f i.succ) ≤ g 0 * finProd (fun i => g i.succ) := by
      have : 0 ≤ g 0 * (finProd (fun i => g i.succ) - finProd (fun i => f i.succ)) :=
        Rat.mul_nonneg hg0 (by grind)
      grind
    exact Rat.le_trans h1 h2

theorem finProd_le_one : ∀ {n : Nat} {f : Fin n → Rat},
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → finProd f ≤ 1
  | 0, _, _, _ => Rat.le_refl
  | n + 1, f, hf0, hf1 => by
    have h := finProd_le_finProd hf0 hf1
    rw [finProd_const] at h
    have h1 : (1 : Rat) ^ (n + 1) = 1 := by
      clear h hf0 hf1 f
      induction n with
      | zero => simp
      | succ m ih => rw [Rat.pow_succ, ih]; grind
    rwa [h1] at h

theorem finProd_eq_rprod : ∀ {n : Nat} (f : Fin n → Rat),
    finProd f = rprod (FinEnum.fin n).elems f
  | 0, _ => rfl
  | n + 1, f => by
    have ih := finProd_eq_rprod (fun i => f i.succ)
    dsimp only [FinEnum.fin] at ih ⊢
    rw [List.ofFn_succ, rprod_cons, finProd_succ, ih]
    have hmap : List.ofFn (fun i : Fin n => i.succ) =
        (List.ofFn (fun i : Fin n => i)).map Fin.succ := by
      rw [List.map_ofFn]; rfl
    rw [hmap, rprod_map]

/-- Product-sum distributivity: `∑_{x : Π i, β i} ∏_i g_i(x_i) = ∏_i ∑_{b : β i} g_i(b)`. -/
theorem fsum_finPi_prod : ∀ {n : Nat} {β : Fin n → Type} (hβ : ∀ i, FinEnum (β i))
    (g : (i : Fin n) → β i → Rat),
    fsum (FinEnum.finPi hβ) (fun x => finProd (fun i => g i (x i))) =
      finProd (fun i => fsum (hβ i) (g i))
  | 0, β, _, _ => by
    simp [FinEnum.finPi, fsum_ofEquiv, fsum_punit]
  | n + 1, β, hβ, g => by
    simp only [FinEnum.finPi, fsum_ofEquiv, fsum_prod, finProd_succ]
    have h_step : ∀ b₀ : β 0,
        fsum (FinEnum.finPi (fun i => hβ i.succ))
          (fun rest =>
            g 0 ((FinEnum.finSuccPiEquiv β).toFun (b₀, rest) 0) *
              finProd (fun i : Fin n =>
                g i.succ ((FinEnum.finSuccPiEquiv β).toFun (b₀, rest) i.succ))) =
        g 0 b₀ * finProd (fun i : Fin n => fsum (hβ i.succ) (g i.succ)) := by
      intro b₀
      have h_eq : ∀ rest : (i : Fin n) → β i.succ,
          g 0 ((FinEnum.finSuccPiEquiv β).toFun (b₀, rest) 0) *
            finProd (fun i : Fin n =>
              g i.succ ((FinEnum.finSuccPiEquiv β).toFun (b₀, rest) i.succ)) =
          g 0 b₀ * finProd (fun i : Fin n => g i.succ (rest i)) := by
        intro rest
        simp [FinEnum.finSuccPiEquiv]
      rw [fsum_congr _ h_eq, fsum_mul_left, fsum_finPi_prod (fun i => hβ i.succ) (fun i => g i.succ)]
    rw [fsum_congr (hβ 0) h_step, fsum_mul_right]

/-! ### Rational inequalities: squares, Cauchy-Schwarz, powers, Bernoulli -/

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have heq : x * x = (-x) * (-x) := by grind
    rw [heq]
    exact Rat.mul_nonneg hnx hnx

/-- Weighted finite Cauchy-Schwarz: `(∑ p_t u_t)^2 ≤ (∑ p_t)(∑ p_t u_t^2)` for `p_t ≥ 0`. -/
theorem fsum_mul_sq_le {T : Type} (hT : FinEnum T) (p u : T → Rat) (hp : ∀ t, 0 ≤ p t) :
    (fsum hT (fun t => p t * u t)) ^ 2 ≤
      (fsum hT p) * fsum hT (fun t => p t * (u t) ^ 2) := by
  let S₀ := fsum hT p
  let S₁ := fsum hT (fun t => p t * u t)
  let S₂ := fsum hT (fun t => p t * (u t) ^ 2)
  have h_nonneg : 0 ≤ fsum hT (fun t => fsum hT (fun s => p t * p s * ((u t - u s) * (u t - u s)))) := by
    apply fsum_nonneg hT
    intro t
    apply fsum_nonneg hT
    intro s
    exact Rat.mul_nonneg (Rat.mul_nonneg (hp t) (hp s)) (rat_sq_nonneg (u t - u s))
  have h_inner : ∀ t : T,
      fsum hT (fun s => p t * p s * ((u t - u s) * (u t - u s))) =
        (p t * (u t) ^ 2) * S₀ - 2 * ((p t * u t) * S₁) + p t * S₂ := by
    intro t
    have hexp : ∀ s : T,
        p t * p s * ((u t - u s) * (u t - u s)) =
          ((p t * (u t) ^ 2) * p s - (2 * (p t * u t)) * (p s * u s)) + p t * (p s * (u s) ^ 2) := by
      intro s; grind
    rw [fsum_congr hT hexp, fsum_add, fsum_sub, fsum_mul_left, fsum_mul_left, fsum_mul_left]
    dsimp [S₀, S₁, S₂]
    grind
  rw [fsum_congr hT h_inner, fsum_add, fsum_sub, fsum_mul_right, fsum_mul_left, fsum_mul_right,
    fsum_mul_right] at h_nonneg
  change 0 ≤ S₂ * S₀ - 2 * (S₁ * S₁) + S₀ * S₂ at h_nonneg
  change S₁ ^ 2 ≤ S₀ * S₂
  grind

/-- Ratio form of Cauchy-Schwarz / conditional Jensen:
    if `p ≥ 0`, `∑ p = 1`, and `p t = 0 → a t = 0`, then `(∑ a_t)^2 ≤ ∑ a_t^2 / p_t`. -/
theorem fsum_div_sq_le {T : Type} (hT : FinEnum T) (p a : T → Rat)
    (hp : ∀ t, 0 ≤ p t) (hp1 : fsum hT p = 1) (ha0 : ∀ t, p t = 0 → a t = 0) :
    (fsum hT a) ^ 2 ≤ fsum hT (fun t => (a t) ^ 2 / p t) := by
  let u : T → Rat := fun t => a t / p t
  have ha_eq : ∀ t : T, a t = p t * u t := by
    intro t
    dsimp [u]
    by_cases hpt : p t = 0
    · simp [hpt, ha0 t hpt]
    · grind
  have hq_eq : ∀ t : T, (a t) ^ 2 / p t = p t * (u t) ^ 2 := by
    intro t
    dsimp [u]
    by_cases hpt : p t = 0
    · rw [ha0 t hpt, hpt]; grind
    · grind
  rw [fsum_congr hT ha_eq, fsum_congr hT hq_eq]
  have hcs := fsum_mul_sq_le hT p u hp
  rw [hp1, Rat.one_mul] at hcs
  exact hcs

theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by simp; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg (rat_pow_nonneg hx n) hx

theorem rat_pow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by simp; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    exact Rat.mul_pos (rat_pow_pos hx n) hx

theorem rat_pow_le_pow_left {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, x ^ n ≤ y ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    have hy : 0 ≤ y := by grind
    have ih := rat_pow_le_pow_left hx hxy n
    have h1 : x ^ n * x ≤ y ^ n * x := by
      have : 0 ≤ (y ^ n - x ^ n) * x := Rat.mul_nonneg (by grind) hx
      grind
    have h2 : y ^ n * x ≤ y ^ n * y := by
      have hyn : 0 ≤ y ^ n := rat_pow_nonneg hy n
      have : 0 ≤ y ^ n * (y - x) := Rat.mul_nonneg hyn (by grind)
      grind
    exact Rat.le_trans h1 h2

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  grind

theorem rat_pow_lt_pow_left {x y : Rat} (hx : 0 ≤ x) (hxy : x < y) :
    ∀ {m : Nat}, 0 < m → x ^ m < y ^ m
  | 0, hm => absurd hm (Nat.lt_irrefl 0)
  | 1, _ => by simpa using hxy
  | n + 2, _ => by
    rw [Rat.pow_succ x (n + 1), Rat.pow_succ y (n + 1)]
    have hy : 0 < y := by grind
    have hyn : 0 < y ^ (n + 1) := rat_pow_pos hy (n + 1)
    have ih := rat_pow_lt_pow_left hx hxy (Nat.succ_pos n)
    have h1 : x ^ (n + 1) * x ≤ y ^ (n + 1) * x := by
      have : 0 ≤ (y ^ (n + 1) - x ^ (n + 1)) * x := Rat.mul_nonneg (by grind) hx
      grind
    have h2 : y ^ (n + 1) * x < y ^ (n + 1) * y := Rat.mul_lt_mul_of_pos_left hxy hyn
    exact rat_lt_of_le_of_lt h1 h2

theorem rat_le_of_pow_le_pow {x y : Rat} {m : Nat}
    (hy : 0 ≤ y) (hm : 0 < m) (h : x ^ m ≤ y ^ m) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have hlt : y < x := by grind
    have hpow := rat_pow_lt_pow_left hy hlt hm
    grind

theorem rat_pow_add (x : Rat) (a : Nat) : ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by simp
  | b + 1 => by
    rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, rat_pow_add x a b]
    grind

theorem rat_one_pow : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Rat.pow_succ, rat_one_pow n]; grind

theorem rat_pow_le_one {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) : x ^ n ≤ 1 := by
  have h := rat_pow_le_pow_left hx0 hx1 n
  rwa [rat_one_pow] at h

theorem rat_pow_mul (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, rat_pow_add, Rat.pow_succ, rat_pow_mul a m n]

theorem rat_mul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow a b n]
    grind

theorem rat_pow_comm (a : Rat) (m n : Nat) : (a ^ m) ^ n = (a ^ n) ^ m := by
  rw [← rat_pow_mul, Nat.mul_comm, rat_pow_mul]

theorem rat_one_div_pow (a : Rat) : ∀ n : Nat, (1 / a) ^ n = 1 / (a ^ n)
  | 0 => by simp; grind
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ, rat_one_div_pow a n]
    grind

theorem rat_natCast_pow (a : Nat) : ∀ n : Nat, ((a ^ n : Nat) : Rat) = (a : Rat) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, rat_natCast_pow a n]

theorem rat_pow_antitone {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a b : Nat} (hab : a ≤ b) :
    x ^ b ≤ x ^ a := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, rat_pow_add]
  have hxa : 0 ≤ x ^ a := rat_pow_nonneg hx0 a
  have hxd : x ^ (b - a) ≤ 1 := rat_pow_le_one hx0 hx1 (b - a)
  have : 0 ≤ x ^ a * (1 - x ^ (b - a)) := Rat.mul_nonneg hxa (by grind)
  grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hprod : (a / b) * b = a := by grind
  by_cases hle : 0 ≤ a / b
  · exact hle
  · have hm := Rat.mul_lt_mul_of_pos_right (show a / b < 0 by grind) hb
    grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hprod : (a / b) * b = a := by grind
  have hnn := rat_div_nonneg (Rat.le_of_lt ha) hb
  by_cases h0 : a / b = 0
  · rw [h0] at hprod; grind
  · grind

theorem rat_div_le_one {a b : Rat} (hb : 0 < b) (hab : a ≤ b) : a / b ≤ 1 := by
  have hprod : (a / b) * b = a := by grind
  by_cases hle : a / b ≤ 1
  · exact hle
  · have hm := Rat.mul_lt_mul_of_pos_right (show 1 < a / b by grind) hb
    grind

theorem rat_one_div_le_one_div {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  have hpa : (1 / a) * a = 1 := by grind
  have hpb : (1 / b) * b = 1 := by grind
  by_cases hle : 1 / b ≤ 1 / a
  · exact hle
  · have hm1 := Rat.mul_lt_mul_of_pos_right (show 1 / a < 1 / b by grind) ha
    have hm2 := Rat.mul_lt_mul_of_pos_right hm1 hb
    have hc1 : (1 / a) * a * b = b := by grind
    have hc2 : (1 / b) * a * b = a := by grind
    grind

/-- Bernoulli's inequality: for `c ≤ 1` and `m : Nat`, `1 - m * c ≤ (1 - c) ^ m`. -/
theorem rat_bernoulli {c : Rat} (hc : c ≤ 1) : ∀ m : Nat, 1 - (m : Rat) * c ≤ (1 - c) ^ m
  | 0 => by simp; grind
  | m + 1 => by
    rw [Rat.pow_succ]
    have ih := rat_bernoulli hc m
    have h1mc : 0 ≤ 1 - c := by grind
    have hmul : (1 - (m : Rat) * c) * (1 - c) ≤ (1 - c) ^ m * (1 - c) := by
      have : 0 ≤ ((1 - c) ^ m - (1 - (m : Rat) * c)) * (1 - c) :=
        Rat.mul_nonneg (by grind) h1mc
      grind
    have hsq : 0 ≤ (m : Rat) * (c * c) := by
      have hm0 : (0 : Rat) ≤ (m : Rat) := @Rat.natCast_nonneg m
      exact Rat.mul_nonneg hm0 (rat_sq_nonneg c)
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast]
    grind

/-- General Bernoulli root extraction: if `v^w ≤ (1 - x)^n` with `0 < x ≤ 1` and `1 ≤ w`,
    then `c := x / w` satisfies `0 < c ≤ 1` and `v ≤ (1 - c)^n`. -/
theorem exp_bound_of_root_bound_general {x : Rat} (hx_pos : 0 < x) (hx_le1 : x ≤ 1)
    {w : Nat} (hw : 1 ≤ w) :
    let c : Rat := x / (w : Rat)
    0 < c ∧ c ≤ 1 ∧
      ∀ {v : Rat} (n : Nat), v ^ w ≤ (1 - x) ^ n → v ≤ (1 - c) ^ n := by
  have hw_pos : 0 < w := hw
  have hw_ge1 : (1 : Rat) ≤ (w : Rat) := Rat.natCast_le_natCast.mpr hw
  have hw_rat_pos : (0 : Rat) < (w : Rat) := by grind
  let c : Rat := x / (w : Rat)
  have hc_pos : 0 < c := rat_div_pos hx_pos hw_rat_pos
  have hc_le_one : c ≤ 1 := rat_div_le_one hw_rat_pos (by grind)
  have hwc_eq : (w : Rat) * c = x := by dsimp [c]; grind
  have hbern : 1 - x ≤ (1 - c) ^ w := by
    rw [← hwc_eq]
    exact rat_bernoulli hc_le_one w
  refine ⟨hc_pos, hc_le_one, ?_⟩
  intro v n halg
  have h2 : (1 - x) ^ n ≤ ((1 - c) ^ w) ^ n := rat_pow_le_pow_left (by grind) hbern n
  rw [rat_pow_comm (1 - c) w n] at h2
  exact rat_le_of_pow_le_pow (rat_pow_nonneg (by grind) n) hw_pos (Rat.le_trans halg h2)

/-- Elementary rational bound `(1 - c)^n * (1 + n * c) ≤ 1` for `0 ≤ c ≤ 1`. -/
theorem one_sub_pow_mul_linear_le_one {c : Rat} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ n : Nat, (1 - c) ^ n * (1 + (n : Rat) * c) ≤ 1
  | 0 => by simp; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    have ih := one_sub_pow_mul_linear_le_one hc0 hc1 n
    have hpow_nn : 0 ≤ (1 - c) ^ n := rat_pow_nonneg (by grind) n
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast]
    have hsq : 0 ≤ ((n : Rat) + 1) * (c * c) := by
      have hn0 : (0 : Rat) ≤ (n : Rat) := @Rat.natCast_nonneg n
      exact Rat.mul_nonneg (by grind) (rat_sq_nonneg c)
    have hstep_factor : (1 - c) * (1 + ((n : Rat) + 1) * c) ≤ 1 + (n : Rat) * c := by
      grind
    have hmul :
        (1 - c) ^ n * ((1 - c) * (1 + ((n : Rat) + 1) * c)) ≤
        (1 - c) ^ n * (1 + (n : Rat) * c) := by
      have : 0 ≤ (1 - c) ^ n * ((1 + (n : Rat) * c) - (1 - c) * (1 + ((n : Rat) + 1) * c)) :=
        Rat.mul_nonneg hpow_nn (by grind)
      grind
    have hassoc :
        (1 - c) ^ n * (1 - c) * (1 + ((n : Rat) + 1) * c) =
        (1 - c) ^ n * ((1 - c) * (1 + ((n : Rat) + 1) * c)) := by
      grind
    rw [hassoc]
    exact Rat.le_trans hmul ih

theorem rat_lt_nat_ceil (q : Rat) : q < ((q.num.natAbs + 1 : Nat) : Rat) := by
  rw [Rat.lt_iff]
  simp only [Rat.num_natCast, Rat.den_natCast]
  have hd : (1 : Int) ≤ (q.den : Int) := by
    have hp : 0 < q.den := q.den_pos
    omega
  have hn : q.num < (((q.num.natAbs + 1 : Nat) : Int)) := by
    omega
  have hmul : (((q.num.natAbs + 1 : Nat) : Int)) ≤
      (((q.num.natAbs + 1 : Nat) : Int)) * (q.den : Int) := by
    have : 0 ≤ (((q.num.natAbs + 1 : Nat) : Int)) * ((q.den : Int) - 1) :=
      Int.mul_nonneg (by omega) (by omega)
    grind
  grind

theorem geom_decay_tendsto_zero {c : Rat} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {ε : Rat} (hε : 0 < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → (1 - c) ^ n < ε := by
  let target : Rat := 1 / (ε * c)
  let N : Nat := target.num.natAbs + 1
  have hlt_target : target < (N : Rat) := rat_lt_nat_ceil target
  refine ⟨N, ?_⟩
  intro n hn
  have hNn : (N : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
  have htarget_lt_n : target < (n : Rat) := by grind
  have hεc_pos : 0 < ε * c := Rat.mul_pos hε hc0
  have h1_lt : 1 < (n : Rat) * (ε * c) := by
    have hm := Rat.mul_lt_mul_of_pos_right htarget_lt_n hεc_pos
    have hcancel : target * (ε * c) = 1 := by dsimp [target]; grind
    rwa [hcancel] at hm
  have h1_lt_lin : 1 < ε * (1 + (n : Rat) * c) := by grind
  have hbound := one_sub_pow_mul_linear_le_one (Rat.le_of_lt hc0) hc1 n
  have hprod_lt : (1 - c) ^ n * (1 + (n : Rat) * c) < ε * (1 + (n : Rat) * c) := by grind
  have hlin_pos : 0 < 1 + (n : Rat) * c := by
    have hn0 : (0 : Rat) ≤ (n : Rat) := @Rat.natCast_nonneg n
    have hnc : 0 ≤ (n : Rat) * c := Rat.mul_nonneg hn0 (Rat.le_of_lt hc0)
    grind
  by_cases hres : (1 - c) ^ n < ε
  · exact hres
  · exfalso
    have hge : ε ≤ (1 - c) ^ n := by grind
    have : 0 ≤ ((1 - c) ^ n - ε) * (1 + (n : Rat) * c) :=
      Rat.mul_nonneg (by grind) (Rat.le_of_lt hlin_pos)
    grind

/-! ### List `max` and `min` over `Rat` and `Nat` -/

def maxListRat (x : Rat) : List Rat → Rat
  | [] => x
  | y :: t => max x (maxListRat y t)

theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a
  split <;> grind

theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a
  split <;> grind

theorem rat_max_mem (a b : Rat) : max a b = a ∨ max a b = b := by
  change (if a ≤ b then b else a) = a ∨ (if a ≤ b then b else a) = b
  split <;> simp

theorem le_maxListRat_of_mem : ∀ {x : Rat} {l : List Rat} {z : Rat},
    z ∈ x :: l → z ≤ maxListRat x l
  | x, [], z, hz => by simp at hz; subst z; exact Rat.le_refl
  | x, y :: t, z, hz => by
    simp only [maxListRat]
    rcases List.mem_cons.mp hz with heq | hzt
    · subst z; exact rat_le_max_left x _
    · exact Rat.le_trans (le_maxListRat_of_mem hzt) (rat_le_max_right x _)

theorem maxListRat_mem : ∀ (x : Rat) (l : List Rat), maxListRat x l ∈ x :: l
  | x, [] => List.mem_cons_self
  | x, y :: t => by
    simp only [maxListRat]
    rcases rat_max_mem x (maxListRat y t) with h | h
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem x (maxListRat_mem y t)

theorem maxListRat_le_iff {x B : Rat} {l : List Rat} :
    maxListRat x l ≤ B ↔ ∀ z ∈ x :: l, z ≤ B := by
  constructor
  · intro h z hz
    exact Rat.le_trans (le_maxListRat_of_mem hz) h
  · intro hall
    exact hall (maxListRat x l) (maxListRat_mem x l)

def minListRat (x : Rat) : List Rat → Rat
  | [] => x
  | y :: t => min x (minListRat y t)

theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  split <;> grind

theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  split <;> grind

theorem rat_min_mem (a b : Rat) : min a b = a ∨ min a b = b := by
  change (if a ≤ b then a else b) = a ∨ (if a ≤ b then a else b) = b
  split <;> simp

theorem minListRat_le_of_mem : ∀ {x : Rat} {l : List Rat} {z : Rat},
    z ∈ x :: l → minListRat x l ≤ z
  | x, [], z, hz => by simp at hz; subst z; exact Rat.le_refl
  | x, y :: t, z, hz => by
    simp only [minListRat]
    rcases List.mem_cons.mp hz with heq | hzt
    · subst z; exact rat_min_le_left x _
    · exact Rat.le_trans (rat_min_le_right x _) (minListRat_le_of_mem hzt)

theorem minListRat_mem : ∀ (x : Rat) (l : List Rat), minListRat x l ∈ x :: l
  | x, [] => List.mem_cons_self
  | x, y :: t => by
    simp only [minListRat]
    rcases rat_min_mem x (minListRat y t) with h | h
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem x (minListRat_mem y t)

def maxListNat (x : Nat) : List Nat → Nat
  | [] => x
  | y :: t => Nat.max x (maxListNat y t)

theorem le_maxListNat_head (x : Nat) : ∀ l : List Nat, x ≤ maxListNat x l
  | [] => Nat.le_refl x
  | _ :: _ => Nat.le_max_left x _

theorem le_maxListNat_of_mem : ∀ {x : Nat} {l : List Nat} {z : Nat},
    z ∈ l → z ≤ maxListNat x l
  | _, [], _, hz => nomatch hz
  | x, y :: t, z, hz => by
    simp only [maxListNat]
    rcases List.mem_cons.mp hz with heq | hzt
    · subst z; exact Nat.le_trans (le_maxListNat_head y t) (Nat.le_max_right x _)
    · exact Nat.le_trans (le_maxListNat_of_mem hzt) (Nat.le_max_right x _)

end MultiPlayerParallelRepetition
