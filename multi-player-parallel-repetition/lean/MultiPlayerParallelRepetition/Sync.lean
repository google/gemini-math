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

public import MultiPlayerParallelRepetition.Closure

/-
  MultiPlayerParallelRepetition.Sync
  Section 4 & Section 5.1 of the paper (Lemma 4.1 & explicit tower-type bounds):
    - Answer product k-system (`answerKSystem`) and max answer cardinality (`maxAnswerCard`)
    - Splitting a single shared question (`KSystem.splitCoord`) and shared-pair measure
      (`sharedPairCount`, `sharedPairCount_splitCoord_lt`, `sharedPairCount_le`)
    - Explicit computable parameter recursion (`syncStep`, `syncIter`, `syncBoundW`, `syncBoundP`)
      and monotonicity
    - Answer synchronization by self-application (`SyncWitness`, `exists_syncWitness`,
      `exists_syncWitness_uniform`)
-/

@[expose] public section

namespace MultiPlayerParallelRepetition

/-! ### Product answer k-system -/

/-- The k-system `A = A_1 × ... × A_k` of answer tuples with coordinate projections `a ↦ a j`. -/
def answerKSystem {k : Nat} (A : Fin k → Type)
    (decA : ∀ j, DecidableEq (A j)) (finA : ∀ j, FinEnum (A j)) (inhA : ∀ j, Inhabited (A j)) :
    KSystem k where
  Elem := (j : Fin k) → A j
  decEq := decEqDepFinPi decA
  finElem := FinEnum.finPi finA
  inh := ⟨fun j => (inhA j).default⟩
  Coord j := A j
  decEqCoord := decA
  coord a j := a j

/-- Maximum answer alphabet size `d = max(1, max_{j ∈ [k]} |A_j|)`. -/
def maxCard {k : Nat} (A : Fin k → Type) (finA : ∀ j, FinEnum (A j)) : Nat :=
  maxListNat 1 ((FinEnum.fin k).elems.map (fun j => (finA j).elems.length))

theorem one_le_maxCard {k : Nat} (A : Fin k → Type) (finA : ∀ j, FinEnum (A j)) :
    1 ≤ maxCard A finA :=
  le_maxListNat_head 1 _

theorem card_le_maxCard {k : Nat} (A : Fin k → Type) (finA : ∀ j, FinEnum (A j)) (j : Fin k) :
    (finA j).elems.length ≤ maxCard A finA := by
  apply le_maxListNat_of_mem
  rw [List.mem_map]
  exact ⟨j, (FinEnum.fin k).complete j, rfl⟩

/-! ### Splitting a shared coordinate and counting shared pairs -/

namespace KSystem

/-- Split all atoms of `S` whose `r`-th coordinate equals `xStar` into distinct fresh `r`-coordinates,
    keeping all other coordinates and the underlying finite set `S.Elem` unchanged. -/
def splitCoord {k : Nat} (S : KSystem k) (r : Fin k) (xStar : S.Coord r) : KSystem k where
  Elem := S.Elem
  decEq := S.decEq
  finElem := S.finElem
  inh := S.inh
  Coord j := S.Coord j ⊕ S.Elem
  decEqCoord j := decEqSum (S.decEqCoord j) S.decEq
  coord e j :=
    if j = r then
      letI := S.decEqCoord r
      if S.coord e r = xStar then Sum.inr e else Sum.inl (S.coord e j)
    else
      Sum.inl (S.coord e j)

theorem splitCoord_card {k : Nat} (S : KSystem k) (r : Fin k) (xStar : S.Coord r) :
    (S.splitCoord r xStar).card = S.card := rfl

/-- The identity map on `S.Elem` is a local homomorphism `S.splitCoord r xStar → S`. -/
def splitCoordToBase {k : Nat} (S : KSystem k) (r : Fin k) (xStar : S.Coord r) :
    Hom (S.splitCoord r xStar) S :=
  ⟨fun e => e, by
    intro j e₁ e₂ h
    dsimp [splitCoord] at h
    by_cases hj : j = r
    · subst hj
      simp only [↓reduceIte] at h
      letI := S.decEqCoord j
      split at h
      · split at h
        · have he : e₁ = e₂ := Sum.inr.inj h
          rw [he]
        · cases h
      · split at h
        · cases h
        · exact Sum.inl.inj h
    · simp only [hj, ↓reduceIte] at h
      exact Sum.inl.inj h⟩

theorem splitCoord_coord_eq_of_ne {k : Nat} (S : KSystem k) (r : Fin k) (xStar : S.Coord r)
    {j : Fin k} {e₁ e₂ : S.Elem} (hcoord : S.coord e₁ j = S.coord e₂ j)
    (hne : ¬ (j = r ∧ S.coord e₁ r = xStar)) :
    (S.splitCoord r xStar).coord e₁ j = (S.splitCoord r xStar).coord e₂ j := by
  dsimp [splitCoord]
  by_cases hj : j = r
  · subst hj
    simp only [↓reduceIte]
    have h1 : S.coord e₁ j ≠ xStar := fun hx => hne ⟨rfl, hx⟩
    have h2 : S.coord e₂ j ≠ xStar := fun hx => h1 (hcoord.trans hx)
    letI := S.decEqCoord j
    rw [if_neg h1, if_neg h2, hcoord]
  · simp only [hj, ↓reduceIte, hcoord]

/-- Multiplicity of the `i`-th canonical coordinate class for player `r` in `S`. -/
def coordMult {k : Nat} (S : KSystem k) (r : Fin k) (i : Fin S.card) : Nat :=
  (S.finElem.elems.filter (fun e => decide (S.coordRep r e = i))).length

/-- Number of shared coordinate classes (multiplicity ≥ 2) for player `r`. -/
def sharedCountAt {k : Nat} (S : KSystem k) (r : Fin k) : Nat :=
  ((FinEnum.fin S.card).elems.filter (fun i => decide (2 ≤ S.coordMult r i))).length

/-- Sum of a `Nat`-valued function over a list. -/
def natSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: t, f => f a + natSum t f

/-- Total number `M(S)` of shared pairs `(r, x^*)` with `|{e ∈ S : e_r = x^*}| ≥ 2`. -/
def sharedPairCount {k : Nat} (S : KSystem k) : Nat :=
  natSum (FinEnum.fin k).elems (fun r => S.sharedCountAt r)

theorem natSum_le_natSum {α : Type} :
    ∀ {l : List α} {f g : α → Nat}, (∀ x ∈ l, f x ≤ g x) → natSum l f ≤ natSum l g
  | [], _, _, _ => Nat.le_refl 0
  | a :: _, _, _, h =>
    Nat.add_le_add (h a List.mem_cons_self)
      (natSum_le_natSum (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem natSum_lt_natSum {α : Type} :
    ∀ {l : List α} {f g : α → Nat} {x₀ : α},
      x₀ ∈ l → (∀ x ∈ l, f x ≤ g x) → f x₀ < g x₀ → natSum l f < natSum l g
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: t, f, g, x₀, hx, hle, hlt => by
    simp only [natSum]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hrest := natSum_le_natSum (l := t) (fun x h => hle x (List.mem_cons_of_mem x₀ h))
      omega
    · have ha := hle a List.mem_cons_self
      have hrest := natSum_lt_natSum hxt (fun x h => hle x (List.mem_cons_of_mem a h)) hlt
      omega

theorem natSum_const {α : Type} : ∀ (l : List α) (c : Nat), natSum l (fun _ => c) = l.length * c
  | [], _ => by simp [natSum]
  | _ :: t, c => by
    simp only [natSum, List.length_cons, natSum_const t c, Nat.add_mul, Nat.one_mul]
    omega

theorem filter_length_le_of_imp {α : Type} :
    ∀ {l : List α} {p q : α → Bool}, (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _, _, _ => Nat.le_refl 0
  | a :: t, p, q, h => by
    simp only [List.filter_cons]
    have ih := filter_length_le_of_imp (l := t) (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp <;> omega
    | true =>
      have hq : q a = true := h a List.mem_cons_self hp
      simp [hq]
      omega

theorem filter_length_lt_of_imp {α : Type} :
    ∀ {l : List α} {p q : α → Bool} {a₀ : α},
      a₀ ∈ l → (∀ x ∈ l, p x = true → q x = true) → p a₀ = false → q a₀ = true →
      (l.filter p).length < (l.filter q).length
  | [], _, _, _, ha, _, _, _ => nomatch ha
  | a :: t, p, q, a₀, ha, himp, hp0, hq0 => by
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | hat
    · simp only [hp0, hq0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hrest := filter_length_le_of_imp (l := t) (fun x hx => himp x (List.mem_cons_of_mem a₀ hx))
      omega
    · have ih := filter_length_lt_of_imp hat (fun x hx => himp x (List.mem_cons_of_mem a hx)) hp0 hq0
      cases hp : p a with
      | false =>
        cases hq : q a <;> simp <;> omega
      | true =>
        have hq : q a = true := himp a List.mem_cons_self hp
        simp [hq]
        omega

/-- Helper: `firstCoordIdx` agrees between `S.splitCoord r xStar` and `S` whenever the matching predicate agrees. -/
theorem firstCoordIdx_splitCoord_eq {k : Nat} (S : KSystem k) (r : Fin k) (xStar : S.Coord r)
    (j : Fin k) (c₁ : (S.splitCoord r xStar).Coord j) (c₂ : S.Coord j) :
    ∀ (l : List S.Elem),
      (∀ e ∈ l, (S.splitCoord r xStar).coord e j = c₁ ↔ S.coord e j = c₂) →
      ∀ (h₁ : ∃ y ∈ l, (S.splitCoord r xStar).coord y j = c₁)
        (h₂ : ∃ y ∈ l, S.coord y j = c₂),
      ((S.splitCoord r xStar).firstCoordIdx j c₁ l h₁).val = (S.firstCoordIdx j c₂ l h₂).val
  | [], _, h₁, _ => absurd h₁ (by rintro ⟨_, hm, _⟩; cases hm)
  | a :: t, hiff, h₁, h₂ => by
    simp only [firstCoordIdx]
    letI := (S.splitCoord r xStar).decEqCoord j
    letI := S.decEqCoord j
    have ha_iff := hiff a List.mem_cons_self
    by_cases ha₁ : (S.splitCoord r xStar).coord a j = c₁
    · have ha₂ : S.coord a j = c₂ := ha_iff.mp ha₁
      simp [ha₁, ha₂]
    · have ha₂ : S.coord a j ≠ c₂ := fun h => ha₁ (ha_iff.mpr h)
      simp only [ha₁, ha₂, ↓reduceDIte, Fin.val_succ]
      have ht₁ : ∃ y ∈ t, (S.splitCoord r xStar).coord y j = c₁ := by
        rcases h₁ with ⟨y, hm, hy⟩
        rcases List.mem_cons.mp hm with rfl | hyt
        · exact absurd hy ha₁
        · exact ⟨y, hyt, hy⟩
      have ht₂ : ∃ y ∈ t, S.coord y j = c₂ := by
        rcases h₂ with ⟨y, hm, hy⟩
        rcases List.mem_cons.mp hm with rfl | hyt
        · exact absurd hy ha₂
        · exact ⟨y, hyt, hy⟩
      have ih := firstCoordIdx_splitCoord_eq S r xStar j c₁ c₂ t
        (fun e he => hiff e (List.mem_cons_of_mem a he)) ht₁ ht₂
      omega

theorem splitCoord_coordRep_of_ne_player {k : Nat} (S : KSystem k) (r : Fin k) (xStar : S.Coord r)
    {j : Fin k} (hj : j ≠ r) (e : S.Elem) :
    ((S.splitCoord r xStar).coordRep j e).val = (S.coordRep j e).val := by
  unfold coordRep
  exact firstCoordIdx_splitCoord_eq S r xStar j
    ((S.splitCoord r xStar).coord e j) (S.coord e j) S.finElem.elems
    (by intro y _; simp [splitCoord, hj])
    ⟨e, S.finElem.complete e, rfl⟩ ⟨e, S.finElem.complete e, rfl⟩

theorem splitCoord_coordRep_of_ne_val {k : Nat} (S : KSystem k) (r : Fin k) (xStar : S.Coord r)
    {e : S.Elem} (hne : S.coord e r ≠ xStar) :
    ((S.splitCoord r xStar).coordRep r e).val = (S.coordRep r e).val := by
  unfold coordRep
  exact firstCoordIdx_splitCoord_eq S r xStar r
    ((S.splitCoord r xStar).coord e r) (S.coord e r) S.finElem.elems
    (by
      intro y _
      dsimp [splitCoord]
      letI := S.decEqCoord r
      simp only [↓reduceIte, hne]
      by_cases hy : S.coord y r = xStar
      · simp [hy, hne.symm]
      · simp [hy])
    ⟨e, S.finElem.complete e, rfl⟩ ⟨e, S.finElem.complete e, rfl⟩

theorem length_filter_le_one_of_unique {α : Type} :
    ∀ {l : List α} (_hl : l.Nodup) {p : α → Bool} {e₀ : α},
      (∀ x ∈ l, p x = true → x = e₀) → (l.filter p).length ≤ 1
  | [], _, _, _, _ => by simp
  | a :: t, hl, p, e₀, huniq => by
    rw [List.nodup_cons] at hl
    simp only [List.filter_cons]
    cases hp : p a with
    | false =>
      exact length_filter_le_one_of_unique hl.2 (fun x hx => huniq x (List.mem_cons_of_mem a hx))
    | true =>
      have hae : a = e₀ := huniq a List.mem_cons_self hp
      subst hae
      have hzero : t.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hxt hpx
        have hxa := huniq x (List.mem_cons_of_mem a hxt) hpx
        exact hl.1 (hxa ▸ hxt)
      simp [hzero]

theorem sharedPairCount_splitCoord_lt {k : Nat} (S : KSystem k) (r : Fin k) (xStar : S.Coord r)
    (e₁ e₂ : S.Elem) (hne : e₁ ≠ e₂) (h1 : S.coord e₁ r = xStar) (h2 : S.coord e₂ r = xStar) :
    (S.splitCoord r xStar).sharedPairCount < S.sharedPairCount := by
  let S' := S.splitCoord r xStar
  unfold sharedPairCount
  apply natSum_lt_natSum ((FinEnum.fin k).complete r)
  · intro j _
    by_cases hj : j = r
    · subst hj
      -- `sharedCountAt S' j ≤ sharedCountAt S j`
      apply filter_length_le_of_imp
      intro i _ hi'
      have hmult' : 2 ≤ S'.coordMult j i := of_decide_eq_true hi'
      apply decide_eq_true
      -- Any element in S''s fiber of i cannot have S.coord e j = xStar (else fiber has size ≤ 1).
      have hfilt_ne_nil : (S'.finElem.elems.filter (fun e => decide (S'.coordRep j e = i))) ≠ [] := by
        intro hnil
        unfold coordMult at hmult'
        rw [hnil] at hmult'
        simp at hmult'
      obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ ∈ S'.finElem.elems.filter (fun e => decide (S'.coordRep j e = i)) := by
        cases hf : S'.finElem.elems.filter (fun e => decide (S'.coordRep j e = i)) with
        | nil => exact absurd hf hfilt_ne_nil
        | cons a _ => exact ⟨a, List.mem_cons_self⟩
      rw [List.mem_filter] at he₀
      have hrep0 : S'.coordRep j e₀ = i := of_decide_eq_true he₀.2
      have hne_star : S.coord e₀ j ≠ xStar := by
        intro hstar
        have hle1 : S'.coordMult j i ≤ 1 := by
          apply length_filter_le_one_of_unique S.finElem.nodup (e₀ := e₀)
          intro x _ hx
          have hrepx : S'.coordRep j x = i := of_decide_eq_true hx
          have hceq : S'.coord x j = S'.coord e₀ j :=
            (S'.coordRep_eq_iff j x e₀).mp (hrepx.trans hrep0.symm)
          dsimp [S', splitCoord] at hceq
          letI := S.decEqCoord j
          simp only [↓reduceIte, hstar] at hceq
          split at hceq
          · exact Sum.inr.inj hceq
          · cases hceq
        omega
      -- Every element in S''s fiber of i also lies in S's fiber of i.
      let iS : Fin S.card := ⟨i.val, i.isLt⟩
      have hsub : S'.coordMult j i ≤ S.coordMult j iS := by
        apply filter_length_le_of_imp
        intro x _ hx
        have hrepx : S'.coordRep j x = i := of_decide_eq_true hx
        have hceq : S'.coord x j = S'.coord e₀ j :=
          (S'.coordRep_eq_iff j x e₀).mp (hrepx.trans hrep0.symm)
        have hx_ne_star : S.coord x j ≠ xStar := by
          intro hxs
          dsimp [S', splitCoord] at hceq
          letI := S.decEqCoord j
          simp only [↓reduceIte, hxs, hne_star] at hceq
          cases hceq
        have hval := splitCoord_coordRep_of_ne_val S j xStar hx_ne_star
        have heq_fin : S.coordRep j x = iS := Fin.ext (hval.symm.trans (congrArg Fin.val hrepx))
        exact decide_eq_true heq_fin
      have hsub' : S'.coordMult j i ≤ S.coordMult j i := hsub
      omega
    · -- For `j ≠ r`, `sharedCountAt S' j = sharedCountAt S j`
      apply filter_length_le_of_imp
      intro i _ hi'
      have hmult' : 2 ≤ S'.coordMult j i := of_decide_eq_true hi'
      apply decide_eq_true
      let iS : Fin S.card := ⟨i.val, i.isLt⟩
      have hsub : S'.coordMult j i ≤ S.coordMult j iS := by
        apply filter_length_le_of_imp
        intro x _ hx
        have hrepx : S'.coordRep j x = i := of_decide_eq_true hx
        have hval := splitCoord_coordRep_of_ne_player S r xStar hj x
        have heq_fin : S.coordRep j x = iS := Fin.ext (hval.symm.trans (congrArg Fin.val hrepx))
        exact decide_eq_true heq_fin
      have hsub' : S'.coordMult j i ≤ S.coordMult j i := hsub
      omega
  · -- Strict inequality at `r`: the class `i₀ := S.coordRep r e₁` drops from ≥ 2 to ≤ 1.
    let i₀ : Fin S.card := S.coordRep r e₁
    apply filter_length_lt_of_imp ((FinEnum.fin S.card).complete i₀)
    · -- Same implication as above for `j = r`
      intro i _ hi'
      let i' : Fin S'.card := i
      have hmult' : 2 ≤ S'.coordMult r i' := of_decide_eq_true hi'
      apply decide_eq_true
      have hfilt_ne_nil : (S'.finElem.elems.filter (fun e => decide (S'.coordRep r e = i'))) ≠ [] := by
        intro hnil
        unfold coordMult at hmult'
        rw [hnil] at hmult'
        simp at hmult'
      obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ ∈ S'.finElem.elems.filter (fun e => decide (S'.coordRep r e = i')) := by
        cases hf : S'.finElem.elems.filter (fun e => decide (S'.coordRep r e = i')) with
        | nil => exact absurd hf hfilt_ne_nil
        | cons a _ => exact ⟨a, List.mem_cons_self⟩
      rw [List.mem_filter] at he₀
      have hrep0 : S'.coordRep r e₀ = i' := of_decide_eq_true he₀.2
      have hne_star : S.coord e₀ r ≠ xStar := by
        intro hstar
        have hle1 : S'.coordMult r i' ≤ 1 := by
          apply length_filter_le_one_of_unique S.finElem.nodup (e₀ := e₀)
          intro x _ hx
          have hrepx : S'.coordRep r x = i' := of_decide_eq_true hx
          have hceq : S'.coord x r = S'.coord e₀ r :=
            (S'.coordRep_eq_iff r x e₀).mp (hrepx.trans hrep0.symm)
          dsimp [S', splitCoord] at hceq
          letI := S.decEqCoord r
          simp only [↓reduceIte, hstar] at hceq
          split at hceq
          · exact Sum.inr.inj hceq
          · cases hceq
        omega
      have hsub : S'.coordMult r i' ≤ S.coordMult r i := by
        apply filter_length_le_of_imp
        intro x _ hx
        have hrepx : S'.coordRep r x = i' := of_decide_eq_true hx
        have hceq : S'.coord x r = S'.coord e₀ r :=
          (S'.coordRep_eq_iff r x e₀).mp (hrepx.trans hrep0.symm)
        have hx_ne_star : S.coord x r ≠ xStar := by
          intro hxs
          dsimp [S', splitCoord] at hceq
          letI := S.decEqCoord r
          simp only [↓reduceIte, hxs, hne_star] at hceq
          cases hceq
        have hval := splitCoord_coordRep_of_ne_val S r xStar hx_ne_star
        have heq_fin : S.coordRep r x = i := by
          apply Fin.ext
          exact hval.symm.trans (congrArg Fin.val hrepx)
        exact decide_eq_true heq_fin
      omega
    · -- In `S'`, `i₀` has multiplicity ≤ 1:
      apply decide_eq_false
      intro hge2
      let i₀' : Fin S'.card := ⟨i₀.val, i₀.isLt⟩
      let eStar := (FinEnum.finToListMem S.finElem.elems i₀).val
      have heStar_coord : S.coord eStar r = xStar := by
        have h := coord_finToListMem_firstCoordIdx S r (S.coord e₁ r) S.finElem.elems
          ⟨e₁, S.finElem.complete e₁, rfl⟩
        exact h.trans h1
      have hle1 : S'.coordMult r i₀' ≤ 1 := by
        apply length_filter_le_one_of_unique S.finElem.nodup (e₀ := eStar)
        intro x _ hx
        have hrepx : S'.coordRep r x = i₀' := of_decide_eq_true hx
        have hcx := coord_finToListMem_firstCoordIdx S' r (S'.coord x r) S'.finElem.elems
          ⟨x, S'.finElem.complete x, rfl⟩
        change S'.coord (FinEnum.finToListMem S.finElem.elems (S'.coordRep r x)).val r = S'.coord x r at hcx
        rw [hrepx] at hcx
        change S'.coord eStar r = S'.coord x r at hcx
        dsimp [S', splitCoord] at hcx
        letI := S.decEqCoord r
        simp only [↓reduceIte, heStar_coord] at hcx
        split at hcx
        · exact (Sum.inr.inj hcx).symm
        · cases hcx
      have hge2' : 2 ≤ S'.coordMult r i₀' := hge2
      omega
    · -- In `S`, `i₀` has multiplicity ≥ 2 because both `e₁` and `e₂` lie in its fiber.
      apply decide_eq_true
      letI := S.decEq
      let l := S.finElem.elems.filter (fun e => decide (S.coordRep r e = i₀))
      have hmem1 : e₁ ∈ l := by
        rw [List.mem_filter]
        exact ⟨S.finElem.complete e₁, decide_eq_true rfl⟩
      have hmem2 : e₂ ∈ l := by
        rw [List.mem_filter]
        refine ⟨S.finElem.complete e₂, decide_eq_true ?_⟩
        exact (S.coordRep_eq_iff r e₂ e₁).mpr (h2.trans h1.symm)
      have h2le : ([e₁, e₂] : List S.Elem).length ≤ l.length := by
        apply ListHelpers.length_le_of_nodup_subset
        · rw [List.nodup_cons]
          refine ⟨by simp [hne], by simp⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact hmem1
          · rcases List.mem_cons.mp hx2 with rfl | hx3
            · exact hmem2
            · cases hx3
      simpa [coordMult, l] using h2le

/-- If `sharedPairCount S = 0`, then `S` is coordinate-injective. -/
theorem isCoordInjective_of_sharedPairCount_zero {k : Nat} (S : KSystem k)
    (hz : S.sharedPairCount = 0) : IsCoordInjective S := by
  intro j e₁ e₂ hcoord
  letI := S.decEq
  by_cases hne : e₁ = e₂
  · exact hne
  · exfalso
    have hlt := sharedPairCount_splitCoord_lt S j (S.coord e₁ j) e₁ e₂ hne rfl hcoord.symm
    omega

/-- Existence of a shared pair whenever `sharedPairCount S > 0`. -/
theorem exists_shared_of_sharedPairCount_pos {k : Nat} (S : KSystem k)
    (hpos : 0 < S.sharedPairCount) :
    ∃ (r : Fin k) (e₁ e₂ : S.Elem), e₁ ≠ e₂ ∧ S.coord e₁ r = S.coord e₂ r := by
  apply Classical.byContradiction
  intro hno
  have hinj : IsCoordInjective S := by
    intro j e₁ e₂ hcoord
    apply Classical.byContradiction
    intro hne
    exact hno ⟨j, e₁, e₂, hne, hcoord⟩
  have hzero : S.sharedPairCount = 0 := by
    have hzero_all : ∀ r : Fin k, S.sharedCountAt r = 0 := by
      intro r
      unfold sharedCountAt
      have hnil : (FinEnum.fin S.card).elems.filter (fun i => decide (2 ≤ S.coordMult r i)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _ hge
        have hmult : 2 ≤ S.coordMult r i := of_decide_eq_true hge
        let e₀ := (FinEnum.finToListMem S.finElem.elems i).val
        have hle1 : S.coordMult r i ≤ 1 := by
          apply length_filter_le_one_of_unique S.finElem.nodup (e₀ := e₀)
          intro x _ hx
          have hrepx : S.coordRep r x = i := of_decide_eq_true hx
          have hcx := coord_finToListMem_firstCoordIdx S r (S.coord x r) S.finElem.elems
            ⟨x, S.finElem.complete x, rfl⟩
          change S.coord (FinEnum.finToListMem S.finElem.elems (S.coordRep r x)).val r = S.coord x r at hcx
          rw [hrepx] at hcx
          exact hinj r x e₀ hcx.symm
        omega
      rw [hnil]; rfl
    have hnat_zero : ∀ l : List (Fin k), natSum l (fun r => S.sharedCountAt r) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih => simp [natSum, hzero_all a, ih]
    exact hnat_zero _
  omega

/-- Fiberwise length sum over a partition by `π : α → β`. -/
theorem natSum_filter_length {α β : Type} [DecidableEq β] :
    ∀ (lα : List α) (hβ : FinEnum β) (π : α → β),
      natSum hβ.elems (fun b => (lα.filter (fun a => decide (π a = b))).length) = lα.length
  | [], hβ, _ => by
    have hz : ∀ l : List β, natSum l (fun _ => 0) = 0 := by
      intro l; induction l with | nil => rfl | cons _ t ih => simp [natSum, ih]
    simpa using hz hβ.elems
  | a :: t, hβ, π => by
    have ih := natSum_filter_length t hβ π
    have hstep : ∀ l : List β, l.Nodup →
        natSum l (fun b => ((a :: t).filter (fun x => decide (π x = b))).length) =
          (if π a ∈ l then 1 else 0) + natSum l (fun b => (t.filter (fun x => decide (π x = b))).length) := by
      intro l hl
      induction l with
      | nil => simp [natSum]
      | cons b rest ih' =>
        rw [List.nodup_cons] at hl
        simp only [natSum, List.mem_cons]
        rw [ih' hl.2]
        simp only [List.filter_cons]
        by_cases hba : π a = b
        · simp [hba, hl.1]
          omega
        · simp [hba]
          omega
    rw [hstep hβ.elems hβ.nodup, if_pos (hβ.complete (π a)), ih, List.length_cons]
    omega

/-- Upper bound `M(S) ≤ k * (|S| / 2)`. -/
theorem sharedPairCount_le {k : Nat} (S : KSystem k) :
    S.sharedPairCount ≤ k * (S.card / 2) := by
  have hAt : ∀ r : Fin k, S.sharedCountAt r ≤ S.card / 2 := by
    intro r
    have h2 : 2 * S.sharedCountAt r ≤ S.card := by
      have htot := natSum_filter_length S.finElem.elems (FinEnum.fin S.card) (S.coordRep r)
      have hle : ∀ l : List (Fin S.card),
          2 * (l.filter (fun i => decide (2 ≤ S.coordMult r i))).length ≤
            natSum l (fun i => S.coordMult r i) := by
        intro l
        induction l with
        | nil => simp [natSum]
        | cons i t ih =>
          simp only [List.filter_cons, natSum]
          by_cases hge : 2 ≤ S.coordMult r i
          · simp only [decide_eq_true hge, ↓reduceIte, List.length_cons]
            omega
          · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
            omega
      have h := hle (FinEnum.fin S.card).elems
      change 2 * S.sharedCountAt r ≤
        natSum (FinEnum.fin S.card).elems (fun i => (S.finElem.elems.filter (fun e => decide (S.coordRep r e = i))).length) at h
      rw [htot] at h
      exact h
    omega
  unfold sharedPairCount
  have hle := natSum_le_natSum (l := (FinEnum.fin k).elems) (f := fun r => S.sharedCountAt r)
    (g := fun _ => S.card / 2) (fun r _ => hAt r)
  rw [natSum_const, FinEnum.fin_length] at hle
  exact hle

end KSystem

/-! ### Binary ceiling logarithm `ceilLog2` and explicit parameter recursion (Section 5.1) -/

/-- Fuel-bounded computation of `⌈log₂ n⌉`. -/
def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

/-- Exact binary ceiling logarithm `⌈log₂ n⌉` (with `ceilLog2 0 = ceilLog2 1 = 0`). -/
def ceilLog2 (n : Nat) : Nat :=
  ceilLog2Aux n n

theorem le_pow_ceilLog2Aux : ∀ (fuel n : Nat), n ≤ fuel → n ≤ 2 ^ ceilLog2Aux fuel n
  | 0, n, h => by
    have : n = 0 := by omega
    subst this; simp [ceilLog2Aux]
  | fuel + 1, n, h => by
    unfold ceilLog2Aux
    split
    · next hle => simp; omega
    · next hgt =>
      have hsub : (n + 1) / 2 ≤ fuel := by omega
      have ih := le_pow_ceilLog2Aux fuel ((n + 1) / 2) hsub
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega

theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n :=
  le_pow_ceilLog2Aux n n (Nat.le_refl n)

theorem ceilLog2Aux_mono : ∀ (fuel n₁ n₂ : Nat), n₁ ≤ n₂ → ceilLog2Aux fuel n₁ ≤ ceilLog2Aux fuel n₂
  | 0, _, _, _ => Nat.le_refl 0
  | fuel + 1, n₁, n₂, hle => by
    unfold ceilLog2Aux
    split
    · exact Nat.zero_le _
    · next hgt₁ =>
      have hgt₂ : ¬ (n₂ ≤ 1) := by omega
      rw [if_neg hgt₂]
      have ih := ceilLog2Aux_mono fuel ((n₁ + 1) / 2) ((n₂ + 1) / 2) (by omega)
      omega

theorem ceilLog2Aux_eq_of_le : ∀ (fuel₁ fuel₂ n : Nat),
    n ≤ fuel₁ → n ≤ fuel₂ → ceilLog2Aux fuel₁ n = ceilLog2Aux fuel₂ n
  | 0, fuel₂, n, h₁, _ => by
    have : n = 0 := by omega
    subst this
    cases fuel₂ with
    | zero => rfl
    | succ _ => simp [ceilLog2Aux]
  | fuel₁ + 1, 0, n, _, h₂ => by
    have : n = 0 := by omega
    subst this
    simp [ceilLog2Aux]
  | fuel₁ + 1, fuel₂ + 1, n, h₁, h₂ => by
    unfold ceilLog2Aux
    split
    · rfl
    · next hgt =>
      have ih := ceilLog2Aux_eq_of_le fuel₁ fuel₂ ((n + 1) / 2) (by omega) (by omega)
      rw [ih]

theorem ceilLog2_mono {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) : ceilLog2 n₁ ≤ ceilLog2 n₂ := by
  unfold ceilLog2
  rw [ceilLog2Aux_eq_of_le n₁ n₂ n₁ (Nat.le_refl n₁) hle]
  exact ceilLog2Aux_mono n₂ n₁ n₂ hle

theorem ceilLog2Aux_le : ∀ (fuel n : Nat), ceilLog2Aux fuel n ≤ n
  | 0, _ => Nat.zero_le _
  | fuel + 1, n => by
    unfold ceilLog2Aux
    split
    · exact Nat.zero_le _
    · next hgt =>
      have ih := ceilLog2Aux_le fuel ((n + 1) / 2)
      omega

theorem ceilLog2_le (n : Nat) : ceilLog2 n ≤ n :=
  ceilLog2Aux_le n n

theorem ceilLog2Aux_pos_of_two_le : ∀ (fuel n : Nat), 2 ≤ n → n ≤ fuel → 1 ≤ ceilLog2Aux fuel n
  | 0, n, h2, hf => by omega
  | _ + 1, n, h2, _ => by
    unfold ceilLog2Aux
    have hgt : ¬ (n ≤ 1) := by omega
    rw [if_neg hgt]
    omega

theorem pow_ceilLog2Aux_lt_two_mul : ∀ (fuel n : Nat), 1 ≤ n → n ≤ fuel →
    2 ^ ceilLog2Aux fuel n < 2 * n
  | 0, n, h1, hf => by omega
  | fuel + 1, n, h1, hf => by
    unfold ceilLog2Aux
    split
    · next hle => simp; omega
    · next hgt =>
      have hm1 : 1 ≤ (n + 1) / 2 := by omega
      have hmf : (n + 1) / 2 ≤ fuel := by omega
      have ih := pow_ceilLog2Aux_lt_two_mul fuel ((n + 1) / 2) hm1 hmf
      rw [Nat.add_comm 1, Nat.pow_succ]
      by_cases hm2 : 2 ≤ (n + 1) / 2
      · have hpos : 1 ≤ ceilLog2Aux fuel ((n + 1) / 2) :=
          ceilLog2Aux_pos_of_two_le fuel ((n + 1) / 2) hm2 hmf
        have heven : 2 ^ ceilLog2Aux fuel ((n + 1) / 2) = 2 * 2 ^ (ceilLog2Aux fuel ((n + 1) / 2) - 1) := by
          have hs : ceilLog2Aux fuel ((n + 1) / 2) = (ceilLog2Aux fuel ((n + 1) / 2) - 1) + 1 := by omega
          conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm]
        omega
      · omega

theorem pow_ceilLog2_lt_two_mul {n : Nat} (h1 : 1 ≤ n) : 2 ^ ceilLog2 n < 2 * n :=
  pow_ceilLog2Aux_lt_two_mul n n h1 (Nat.le_refl n)

/-- One synchronization step on `(size, w, p)`:
    `L := w * size^p * ⌈log₂ d⌉ + 1`, updating
    `(size, w, p) ↦ ((L + 1) * size^L, 2^L * w^L, (L + 1) * p^L)`. -/
def syncStep (d : Nat) (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let s := st.1
  let w := st.2.1
  let p := st.2.2
  let L := w * s ^ p * ceilLog2 d + 1
  ((L + 1) * s ^ L, 2 ^ L * w ^ L, (L + 1) * p ^ L)

/-- `m`-fold iteration of `syncStep d` starting from `(s₀, w₀, p₀)`. -/
def syncIter (d : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, st => st
  | m + 1, st => syncStep d (syncIter d m st)

/-- Componentwise order on parameter triples `(s, w, p)`. -/
def TripleLe (a b : Nat × Nat × Nat) : Prop :=
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2

theorem tripleLe_refl (a : Nat × Nat × Nat) : TripleLe a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem tripleLe_trans {a b c : Nat × Nat × Nat} (h1 : TripleLe a b) (h2 : TripleLe b c) :
    TripleLe a c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

theorem nat_pow_le_pow_both {a₁ a₂ b₁ b₂ : Nat} (ha1 : 1 ≤ a₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ ^ b₁ ≤ a₂ ^ b₂ := by
  have h1 : a₁ ^ b₁ ≤ a₂ ^ b₁ := Nat.pow_le_pow_left ha b₁
  have h2 : a₂ ^ b₁ ≤ a₂ ^ b₂ := Nat.pow_le_pow_right (Nat.le_trans ha1 ha) hb
  exact Nat.le_trans h1 h2

theorem syncStep_pos {d : Nat} (st : Nat × Nat × Nat) (h1 : 1 ≤ st.1) (h2 : 1 ≤ st.2.1) (h3 : 1 ≤ st.2.2) :
    1 ≤ (syncStep d st).1 ∧ 1 ≤ (syncStep d st).2.1 ∧ 1 ≤ (syncStep d st).2.2 := by
  dsimp [syncStep]
  refine ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ h1),
          Nat.mul_pos (Nat.one_le_pow _ 2 (by decide)) (Nat.one_le_pow _ _ h2),
          Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ h3)⟩

theorem syncIter_pos (d : Nat) : ∀ (m : Nat) (st : Nat × Nat × Nat),
    1 ≤ st.1 → 1 ≤ st.2.1 → 1 ≤ st.2.2 →
    1 ≤ (syncIter d m st).1 ∧ 1 ≤ (syncIter d m st).2.1 ∧ 1 ≤ (syncIter d m st).2.2
  | 0, _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | m + 1, st, h1, h2, h3 => by
    have ih := syncIter_pos d m st h1 h2 h3
    exact syncStep_pos _ ih.1 ih.2.1 ih.2.2

theorem le_syncStep {d : Nat} (st : Nat × Nat × Nat) (h1 : 1 ≤ st.1) (h2 : 1 ≤ st.2.1) (h3 : 1 ≤ st.2.2) :
    TripleLe st (syncStep d st) := by
  dsimp [syncStep, TripleLe]
  let L := st.2.1 * st.1 ^ st.2.2 * ceilLog2 d + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  refine ⟨?_, ?_, ?_⟩
  · calc st.1 = 1 * st.1 ^ 1 := by simp
      _ ≤ (L + 1) * st.1 ^ L := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right h1 hL)
  · calc st.2.1 = 1 * st.2.1 ^ 1 := by simp
      _ ≤ 2 ^ L * st.2.1 ^ L := Nat.mul_le_mul (Nat.one_le_pow L 2 (by decide)) (Nat.pow_le_pow_right h2 hL)
  · calc st.2.2 = 1 * st.2.2 ^ 1 := by simp
      _ ≤ (L + 1) * st.2.2 ^ L := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right h3 hL)

theorem syncStep_mono {d₁ d₂ : Nat} {a b : Nat × Nat × Nat}
    (hd : d₁ ≤ d₂) (ha1 : 1 ≤ a.1) (ha2 : 1 ≤ a.2.1) (ha3 : 1 ≤ a.2.2) (hab : TripleLe a b) :
    TripleLe (syncStep d₁ a) (syncStep d₂ b) := by
  dsimp [syncStep, TripleLe]
  have hL : a.2.1 * a.1 ^ a.2.2 * ceilLog2 d₁ + 1 ≤ b.2.1 * b.1 ^ b.2.2 * ceilLog2 d₂ + 1 :=
    Nat.add_le_add_right
      (Nat.mul_le_mul
        (Nat.mul_le_mul hab.2.1 (nat_pow_le_pow_both ha1 hab.1 hab.2.2))
        (ceilLog2_mono hd)) 1
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.mul_le_mul (Nat.add_le_add_right hL 1) (nat_pow_le_pow_both ha1 hab.1 hL)
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hL) (nat_pow_le_pow_both ha2 hab.2.1 hL)
  · exact Nat.mul_le_mul (Nat.add_le_add_right hL 1) (nat_pow_le_pow_both ha3 hab.2.2 hL)

theorem syncIter_mono {d₁ d₂ m₁ m₂ : Nat} {a b : Nat × Nat × Nat}
    (hd : d₁ ≤ d₂) (hm : m₁ ≤ m₂)
    (ha1 : 1 ≤ a.1) (ha2 : 1 ≤ a.2.1) (ha3 : 1 ≤ a.2.2) (hab : TripleLe a b) :
    TripleLe (syncIter d₁ m₁ a) (syncIter d₂ m₂ b) := by
  have hstep_same : ∀ m : Nat, TripleLe (syncIter d₁ m a) (syncIter d₂ m b) := by
    intro m
    induction m with
    | zero => exact hab
    | succ m ih =>
      have hp := syncIter_pos d₁ m a ha1 ha2 ha3
      exact syncStep_mono hd hp.1 hp.2.1 hp.2.2 ih
  have hgrow : ∀ (t : Nat) (st : Nat × Nat × Nat),
      1 ≤ st.1 → 1 ≤ st.2.1 → 1 ≤ st.2.2 → TripleLe st (syncIter d₂ t st) := by
    intro t
    induction t with
    | zero => intro st _ _ _; exact tripleLe_refl st
    | succ t ih =>
      intro st hs1 hs2 hs3
      have hpos := syncIter_pos d₂ t st hs1 hs2 hs3
      exact tripleLe_trans (ih st hs1 hs2 hs3) (le_syncStep _ hpos.1 hpos.2.1 hpos.2.2)
  have hsplit : ∀ (m t : Nat), syncIter d₂ (m + t) b = syncIter d₂ t (syncIter d₂ m b) := by
    intro m t
    induction t with
    | zero => rfl
    | succ t ih => simp [syncIter, ih]
  have hm_eq : m₂ = m₁ + (m₂ - m₁) := by omega
  rw [hm_eq, hsplit m₁ (m₂ - m₁)]
  have hpos_b := syncIter_pos d₂ m₁ b (Nat.le_trans ha1 hab.1) (Nat.le_trans ha2 hab.2.1) (Nat.le_trans ha3 hab.2.2)
  exact tripleLe_trans (hstep_same m₁) (hgrow (m₂ - m₁) _ hpos_b.1 hpos_b.2.1 hpos_b.2.2)

/-- Uniform computable weakly Sidorenko exponent `w̄_k(M, d)` for any `k`-system of size `≤ M`
    and answer alphabet bound `d`. -/
def syncBoundW (k M d : Nat) : Nat :=
  (syncIter d (k * (M / 2)) (M, M, M)).2.1

/-- Uniform computable minimum-atom exponent `p̄_k(M, d)` for any `k`-system of size `≤ M`
    and answer alphabet bound `d`. -/
def syncBoundP (k M d : Nat) : Nat :=
  (syncIter d (k * (M / 2)) (M, M, M)).2.2

theorem one_le_syncBoundW {k M d : Nat} (hM : 1 ≤ M) : 1 ≤ syncBoundW k M d :=
  (syncIter_pos d (k * (M / 2)) (M, M, M) hM hM hM).2.1

theorem one_le_syncBoundP {k M d : Nat} (hM : 1 ≤ M) : 1 ≤ syncBoundP k M d :=
  (syncIter_pos d (k * (M / 2)) (M, M, M) hM hM hM).2.2

/-! ### Lemma 4.1: Answer synchronization by self-application -/

/-- Witness produced by Lemma 4.1 for a `k`-system `S` and answer alphabets `A`. -/
structure SyncWitness {k : Nat} (S : KSystem k)
    (A : Fin k → Type) (decA : ∀ j, DecidableEq (A j)) (finA : ∀ j, FinEnum (A j))
    (inhA : ∀ j, Inhabited (A j)) (s w p : Nat) where
  H : KSystem k
  card_eq : H.card = s
  wsid : WeaklySidorenko H w p
  proj : Hom H S
  sync : ∀ χ : Hom H (answerKSystem A decA finA inhA),
    ∃ sec : S.Elem → H.Elem,
      (∀ e : S.Elem, proj.val (sec e) = e) ∧
      IsLocal S (answerKSystem A decA finA inhA) (fun e => χ.val (sec e))

/-- Pigeonhole over a finite type `α` under a probability distribution `μ` on `β`:
    if `c : β → α` is any coloring, some color `a : α` has `μ(c⁻¹(a)) ≥ 1 / |α|`. -/
theorem pigeonhole_prob {α β : Type} [DecidableEq α]
    (hα : FinEnum α) (inhα : Inhabited α) (hβ : FinEnum β) (μ : β → Rat) (hμ : IsProbDist hβ μ)
    (c : β → α) :
    ∃ a : α, 1 / (hα.elems.length : Rat) ≤
      eventProb hβ μ (fun x => decide (c x = a)) := by
  have hlen_pos : (0 : Rat) < (hα.elems.length : Rat) := by
    have hp := FinEnum.length_pos_of_inh hα inhα
    have : (0 : Rat) < ((hα.elems.length : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hp
    exact this
  apply Classical.byContradiction
  intro hno
  have hlt : ∀ a : α, eventProb hβ μ (fun x => decide (c x = a)) < 1 / (hα.elems.length : Rat) := by
    intro a
    have hna : ¬ (1 / (hα.elems.length : Rat) ≤ eventProb hβ μ (fun x => decide (c x = a))) :=
      fun h => hno ⟨a, h⟩
    grind
  have hsum_eq : fsum hα (fun a => eventProb hβ μ (fun x => decide (c x = a))) = 1 := by
    have hrew : ∀ a : α,
        eventProb hβ μ (fun x => decide (c x = a)) =
          fsum hβ (fun x => if c x = a then μ x else 0) := by
      intro a
      unfold eventProb
      apply fsum_congr hβ
      intro x
      by_cases hx : c x = a <;> simp [hx]
    rw [fsum_congr hα hrew, ← fsum_fiberwise hβ hα c μ, hμ.2]
  -- Strict sum inequality over nonempty list
  have hstrict : ∀ (l : List α) (f : α → Rat) (B : Rat), l ≠ [] → (∀ a ∈ l, f a < B) →
      rsum l f < (l.length : Rat) * B := by
    intro l f B hne hlt'
    induction l with
    | nil => exact absurd rfl hne
    | cons a t ih =>
      simp only [rsum_cons, List.length_cons, Rat.natCast_add]
      have ha := hlt' a List.mem_cons_self
      cases t with
      | nil =>
        simp only [rsum_nil, List.length_nil]
        grind
      | cons b t' =>
        have ht := ih (by simp) (fun x hx => hlt' x (List.mem_cons_of_mem a hx))
        grind
  have hne : hα.elems ≠ [] := by
    intro hnil
    have hp := FinEnum.length_pos_of_inh hα inhα
    rw [hnil] at hp
    simp at hp
  have hlt_sum := hstrict hα.elems (fun a => eventProb hβ μ (fun x => decide (c x = a)))
    (1 / (hα.elems.length : Rat)) hne (fun a _ => hlt a)
  change fsum hα (fun a => eventProb hβ μ (fun x => decide (c x = a))) <
    (hα.elems.length : Rat) * (1 / (hα.elems.length : Rat)) at hlt_sum
  rw [hsum_eq] at hlt_sum
  have h1 : (hα.elems.length : Rat) * (1 / (hα.elems.length : Rat)) = 1 := by grind
  rw [h1] at hlt_sum
  grind

/-- Rational hitting-threshold lemma for self-application:
    for `L = w * s^p * ⌈log₂ d⌉ + 1`, `(1 - (1/s)^p)^L < (1/d)^w`. -/
theorem self_hit_threshold {d s w p : Nat} (hd : 1 ≤ d) (hs : 1 ≤ s) (hw : 1 ≤ w) :
    let L := w * s ^ p * ceilLog2 d + 1
    (1 - (1 / (s : Rat)) ^ p) ^ L < (1 / (d : Rat)) ^ w := by
  intro L
  have hd_pos : (0 : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr hd
  have hs_pos : (0 : Rat) < (s : Rat) := Rat.natCast_lt_natCast.mpr hs
  have hw_pos : (0 : Rat) < (w : Rat) := Rat.natCast_lt_natCast.mpr hw
  have hsp_pos_nat : 1 ≤ s ^ p := Nat.one_le_pow p s hs
  have hsp_pos : (0 : Rat) < ((s ^ p : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hsp_pos_nat
  let x : Rat := (1 / (s : Rat)) ^ p
  have hx_eq : x = 1 / ((s ^ p : Nat) : Rat) := by
    dsimp [x]
    rw [rat_one_div_pow, rat_natCast_pow]
  have hx_pos : 0 < x := rat_pow_pos (rat_div_pos (by decide) hs_pos) p
  have hx_le1 : x ≤ 1 := by
    rw [hx_eq]
    have hsp_ge1 : (1 : Rat) ≤ ((s ^ p : Nat) : Rat) := Rat.natCast_le_natCast.mpr hsp_pos_nat
    exact rat_div_le_one hsp_pos hsp_ge1
  let c : Rat := x / (w : Rat)
  have hc_pos : 0 < c := rat_div_pos hx_pos hw_pos
  have hc_le1 : c ≤ 1 := by
    have hw_ge1 : (1 : Rat) ≤ (w : Rat) := Rat.natCast_le_natCast.mpr hw
    exact rat_div_le_one hw_pos (by grind)
  have hwc_eq : (w : Rat) * c = x := by dsimp [c]; grind
  have hbern : 1 - x ≤ (1 - c) ^ w := by
    rw [← hwc_eq]
    exact rat_bernoulli hc_le1 w
  have hpowL : (1 - x) ^ L ≤ ((1 - c) ^ L) ^ w := by
    have h1 := rat_pow_le_pow_left (by grind) hbern L
    rwa [rat_pow_comm (1 - c) w L] at h1
  -- Set `K := w * s^p` and `b := ceilLog2 d`. Since `K * c = 1`, `(1 - c)^K ≤ 1/2`.
  let K : Nat := w * s ^ p
  let b : Nat := ceilLog2 d
  have hKc_eq : (K : Rat) * c = 1 := by
    have hK_cast : (K : Rat) = (w : Rat) * ((s ^ p : Nat) : Rat) := by
      dsimp [K]; simp [Rat.natCast_mul]
    have hc_eq : c = 1 / ((w : Rat) * ((s ^ p : Nat) : Rat)) := by
      dsimp [c]; rw [hx_eq]; grind
    have hws_pos : (0 : Rat) < (w : Rat) * ((s ^ p : Nat) : Rat) := Rat.mul_pos hw_pos hsp_pos
    rw [hK_cast, hc_eq]
    grind
  have hlinK := one_sub_pow_mul_linear_le_one (Rat.le_of_lt hc_pos) hc_le1 K
  rw [hKc_eq] at hlinK
  have h1mcK_le_half : (1 - c) ^ K ≤ 1 / 2 := by grind
  have h1mcKb_le : (1 - c) ^ (K * b) ≤ 1 / (d : Rat) := by
    rw [rat_pow_mul]
    have h1 : ((1 - c) ^ K) ^ b ≤ (1 / 2 : Rat) ^ b :=
      rat_pow_le_pow_left (rat_pow_nonneg (by grind) K) h1mcK_le_half b
    have h2 : (1 / 2 : Rat) ^ b = 1 / ((2 ^ b : Nat) : Rat) := by
      rw [rat_one_div_pow, rat_natCast_pow]
      rfl
    have h3 : 1 / ((2 ^ b : Nat) : Rat) ≤ 1 / (d : Rat) :=
      rat_one_div_le_one_div hd_pos (Rat.natCast_le_natCast.mpr (le_pow_ceilLog2 d))
    rw [h2] at h1
    exact Rat.le_trans h1 h3
  have h1mcL_lt : (1 - c) ^ L < 1 / (d : Rat) := by
    have hL_eq : L = K * b + 1 := rfl
    rw [hL_eq, Rat.pow_succ]
    have hnn : 0 ≤ (1 - c) ^ (K * b) := rat_pow_nonneg (by grind) (K * b)
    by_cases h0 : (1 - c) ^ (K * b) = 0
    · rw [h0]
      have hdinv_pos : 0 < 1 / (d : Rat) := rat_div_pos (by decide) hd_pos
      grind
    · have hpos_kb : 0 < (1 - c) ^ (K * b) := by grind
      have hstrict : (1 - c) ^ (K * b) * (1 - c) < (1 - c) ^ (K * b) * 1 :=
        Rat.mul_lt_mul_of_pos_left (by grind) hpos_kb
      have hmul1 : (1 - c) ^ (K * b) * 1 = (1 - c) ^ (K * b) := by grind
      rw [hmul1] at hstrict
      grind
  have hpoww : ((1 - c) ^ L) ^ w < (1 / (d : Rat)) ^ w :=
    rat_pow_lt_pow_left (rat_pow_nonneg (by grind) L) h1mcL_lt hw
  exact rat_lt_of_le_of_lt hpowL hpoww

/-- Strong-induction version of Lemma 4.1 (Answer Synchronization by Self-Application):
    for any `k`-system `S` with `S.sharedPairCount ≤ m`, there exists a weakly Sidorenko
    synchronizing `k`-system `H` whose `(card, w, p)` is bounded by
    `syncIter d m (S.card, S.card, S.card)`. -/
theorem exists_syncWitness {k : Nat}
    (A : Fin k → Type) (decA : ∀ j, DecidableEq (A j)) (finA : ∀ j, FinEnum (A j))
    (inhA : ∀ j, Inhabited (A j)) :
    ∀ (m : Nat) (S : KSystem k), S.sharedPairCount ≤ m →
      let d := maxCard A finA
      let st := syncIter d m (S.card, S.card, S.card)
      ∃ (s w p : Nat),
        TripleLe (s, w, p) st ∧
        Nonempty (SyncWitness S A decA finA inhA s w p) := by
  intro m
  induction m with
  | zero =>
    intro S hm
    have hz : S.sharedPairCount = 0 := Nat.le_zero.mp hm
    have hinj : IsCoordInjective S := S.isCoordInjective_of_sharedPairCount_zero hz
    refine ⟨S.card, S.card, S.card, tripleLe_refl _, ⟨{
      H := S
      card_eq := rfl
      wsid := weaklySidorenko_of_injective S hinj
      proj := homId S
      sync := fun χ => ⟨fun e => e, fun _ => rfl, χ.property⟩
    }⟩⟩
  | succ m ih =>
    intro S hm
    let d := maxCard A finA
    have hd1 : 1 ≤ d := one_le_maxCard A finA
    by_cases hz : S.sharedPairCount = 0
    · have hinj : IsCoordInjective S := S.isCoordInjective_of_sharedPairCount_zero hz
      have hle : TripleLe (S.card, S.card, S.card) (syncIter d (m + 1) (S.card, S.card, S.card)) :=
        syncIter_mono (Nat.le_refl d) (Nat.zero_le (m + 1)) S.card_pos S.card_pos S.card_pos (tripleLe_refl _)
      exact ⟨S.card, S.card, S.card, hle, ⟨{
        H := S
        card_eq := rfl
        wsid := weaklySidorenko_of_injective S hinj
        proj := homId S
        sync := fun χ => ⟨fun e => e, fun _ => rfl, χ.property⟩
      }⟩⟩
    · have hpos : 0 < S.sharedPairCount := Nat.pos_of_ne_zero hz
      obtain ⟨r, e₁, e₂, hne, hcoord12⟩ := S.exists_shared_of_sharedPairCount_pos hpos
      let xStar : S.Coord r := S.coord e₁ r
      let S' := S.splitCoord r xStar
      have hlt : S'.sharedPairCount < S.sharedPairCount :=
        S.sharedPairCount_splitCoord_lt r xStar e₁ e₂ hne rfl hcoord12.symm
      have hm' : S'.sharedPairCount ≤ m := by omega
      obtain ⟨s', w', p', hle', ⟨wit'⟩⟩ := ih S' hm'
      let H' := wit'.H
      have hs'_pos : 1 ≤ s' := wit'.card_eq ▸ H'.card_pos
      have hw'_pos : 1 ≤ w' := wit'.wsid.1
      have hp'_pos : 1 ≤ p' := wit'.wsid.2.1
      let L : Nat := w' * s' ^ p' * ceilLog2 d + 1
      let T : KSystem k := H'.pow L
      letI : DecidableEq (S.Coord r) := S.decEqCoord r
      let F : Fin L → T.Elem → Bool := fun t u => decide (S.coord (wit'.proj.val (u t)) r = xStar)
      have hF : ∀ t : Fin L, IsCoordDetermined T r (F t) := by
        intro t u₁ u₂ hcoord
        have ht : H'.coord (u₁ t) r = H'.coord (u₂ t) r := congrFun hcoord t
        have hS' : S'.coord (wit'.proj.val (u₁ t)) r = S'.coord (wit'.proj.val (u₂ t)) r :=
          wit'.proj.property r (u₁ t) (u₂ t) ht
        have hS : S.coord (wit'.proj.val (u₁ t)) r = S.coord (wit'.proj.val (u₂ t)) r :=
          (S.splitCoordToBase r xStar).property r _ _ hS'
        simp [F, hS]
      let H : KSystem k := T.star r F
      have hH_card : H.card = (L + 1) * s' ^ L := by
        rw [KSystem.star_card, KSystem.pow_card, wit'.card_eq]
      have hT_wsid : WeaklySidorenko T (w' ^ L) (p' ^ L) :=
        weaklySidorenko_pow wit'.wsid L
      have hH_wsid : WeaklySidorenko H (2 ^ L * w' ^ L) ((L + 1) * p' ^ L) :=
        weaklySidorenko_star hT_wsid r F hF
      have hstep_le : TripleLe ((L + 1) * s' ^ L, 2 ^ L * w' ^ L, (L + 1) * p' ^ L)
          (syncIter d (m + 1) (S.card, S.card, S.card)) := by
        change TripleLe (syncStep d (s', w', p')) (syncStep d (syncIter d m (S.card, S.card, S.card)))
        exact syncStep_mono (Nat.le_refl d) hs'_pos hw'_pos hp'_pos hle'
      -- Define local projection `q : Hom H S`: center maps to `e₁`, leaf `t` maps `u ↦ q'(u t)`.
      let q : Hom H S :=
        ⟨fun p => match p.1 with | none => e₁ | some t => wit'.proj.val (p.2 t), by
          intro j p₁ p₂ hpq
          rcases p₁ with ⟨b₁, u₁⟩
          rcases p₂ with ⟨b₂, u₂⟩
          cases b₁ with
          | none =>
            cases b₂ with
            | none => rfl
            | some t₂ =>
              dsimp [H, KSystem.star] at hpq
              split at hpq
              · next hcond =>
                rcases hcond with ⟨rfl, hFt₂⟩
                have hq2 : S.coord (wit'.proj.val (u₂ t₂)) j = xStar := of_decide_eq_true hFt₂
                exact hq2.symm
              · cases congrArg Prod.fst hpq
          | some t₁ =>
            cases b₂ with
            | none =>
              dsimp [H, KSystem.star] at hpq
              split at hpq
              · next hcond =>
                rcases hcond with ⟨rfl, hFt₁⟩
                exact of_decide_eq_true hFt₁
              · cases congrArg Prod.fst hpq
            | some t₂ =>
              dsimp [H, KSystem.star] at hpq
              split at hpq
              · next hcond₁ =>
                split at hpq
                · next hcond₂ =>
                  rcases hcond₁ with ⟨rfl, hFt₁⟩
                  rcases hcond₂ with ⟨_, hFt₂⟩
                  exact (of_decide_eq_true hFt₁).trans (of_decide_eq_true hFt₂).symm
                · cases congrArg Prod.fst hpq
              · split at hpq
                · cases congrArg Prod.fst hpq
                · have ht : t₁ = t₂ := Option.some.inj (congrArg Prod.fst hpq)
                  subst ht
                  have hcoord : T.coord u₁ j = T.coord u₂ j := congrArg Prod.snd hpq
                  have hu : H'.coord (u₁ t₁) j = H'.coord (u₂ t₁) j := congrFun hcoord t₁
                  exact (S.splitCoordToBase r xStar).property j _ _ (wit'.proj.property j _ _ hu)⟩
      -- Uniform distribution on `H'`
      let U : H'.Elem → Rat := fun _ => 1 / (H'.card : Rat)
      have hU_prob : IsProbDist H'.finElem U := by
        have hpos_rat : (0 : Rat) < (H'.card : Rat) := Rat.natCast_lt_natCast.mpr H'.card_pos
        refine ⟨fun _ => rat_div_pos (by decide) hpos_rat, ?_⟩
        dsimp [U]
        rw [fsum_const]
        change (H'.card : Rat) * (1 / (H'.card : Rat)) = 1
        grind
      refine ⟨(L + 1) * s' ^ L, 2 ^ L * w' ^ L, (L + 1) * p' ^ L, hstep_le, ⟨{
        H := H
        card_eq := hH_card
        wsid := hH_wsid
        proj := q
        sync := ?_
      }⟩⟩
      -- Synchronize an arbitrary `χ : Hom H (answerKSystem A ...)`
      intro χ
      let Ans := answerKSystem A decA finA inhA
      letI : DecidableEq (A r) := decA r
      -- Apply pigeonhole on the central copy `{none} × T` under `U^{⊗L}`
      have hU_L : IsProbDist T.finElem (tensorDist U L) := isProbDist_tensorDist hU_prob L
      obtain ⟨a₀, ha₀⟩ := pigeonhole_prob (finA r) (inhA r) T.finElem (tensorDist U L) hU_L
        (fun u => χ.val (none, u) r)
      let W : (Fin L → H'.Elem) → Bool := fun u => decide (χ.val (none, u) r = a₀)
      have hW_ge_inv_d : 1 / (d : Rat) ≤ tensorEventProb H'.finElem U L W := by
        have hAr_pos : (0 : Rat) < ((finA r).elems.length : Rat) :=
          Rat.natCast_lt_natCast.mpr (FinEnum.length_pos_of_inh (finA r) (inhA r))
        have hAr_le_d : ((finA r).elems.length : Rat) ≤ (d : Rat) :=
          Rat.natCast_le_natCast.mpr (card_le_maxCard A finA r)
        exact Rat.le_trans (rat_one_div_le_one_div hAr_pos hAr_le_d) ha₀
      -- Compare `(1 - (1/s')^{p'})^L < (1/d)^{w'} ≤ (tensorEventProb H' U L W)^{w'}`
      have hthresh : (1 - (1 / (H'.card : Rat)) ^ p') ^ L <
          (tensorEventProb H'.finElem U L W) ^ w' := by
        have h1 : (1 - (1 / (H'.card : Rat)) ^ p') ^ L < (1 / (d : Rat)) ^ w' := by
          rw [wit'.card_eq]
          exact self_hit_threshold (d := d) (s := s') (w := w') (p := p') hd1 hs'_pos hw'_pos
        have h2 : (1 / (d : Rat)) ^ w' ≤ (tensorEventProb H'.finElem U L W) ^ w' :=
          rat_pow_le_pow_left
            (rat_div_nonneg (by decide) (Rat.natCast_lt_natCast.mpr hd1)) hW_ge_inv_d w'
        grind
      -- Self-apply Lemma 2.3 (`coord_hitting`) to `H'` on `(H', U)` with target `homId H'`!
      have hm0 : 0 ≤ 1 / (H'.card : Rat) :=
        rat_div_nonneg (by decide) (Rat.natCast_lt_natCast.mpr H'.card_pos)
      obtain ⟨Ψ, t, hΨW, hΨt⟩ := coord_hitting wit'.wsid hU_prob hm0 (fun _ => Rat.le_refl)
        (homId H') L W hthresh
      -- Leaf `t` pullback `χ' : Hom H' Ans`
      let χ' : Hom H' Ans :=
        ⟨fun h' => χ.val (some t, evalTuple Ψ h'), by
          intro j h₁ h₂ hcoord
          apply χ.property j (some t, evalTuple Ψ h₁) (some t, evalTuple Ψ h₂)
          have hTcoord : T.coord (evalTuple Ψ h₁) j = T.coord (evalTuple Ψ h₂) j := by
            funext i
            exact (Ψ i).property j h₁ h₂ hcoord
          dsimp [H, KSystem.star]
          by_cases hj : j = r
          · subst hj
            have hFeq : F t (evalTuple Ψ h₁) = F t (evalTuple Ψ h₂) := hF t _ _ hTcoord
            rw [hFeq]
            split <;> exact Prod.ext rfl hTcoord
          · simp [hj, hTcoord]⟩
      obtain ⟨sec', hsec'_proj, hsec'_local⟩ := wit'.sync χ'
      let sec : S.Elem → H.Elem := fun e => (some t, evalTuple Ψ (sec' e))
      refine ⟨sec, ?_, ?_⟩
      · intro e
        dsimp [sec, q, evalTuple]
        rw [hΨt]
        exact hsec'_proj e
      · intro j eₐ e_b hcoord
        by_cases hcase : j = r ∧ S.coord eₐ r = xStar
        · rcases hcase with ⟨rfl, hea⟩
          have heb : S.coord e_b j = xStar := hcoord.symm.trans hea
          have hFa : F t (evalTuple Ψ (sec' eₐ)) = true := by
            have hqa : wit'.proj.val ((Ψ t).val (sec' eₐ)) = eₐ := by
              rw [hΨt]; exact hsec'_proj eₐ
            have hceq : S.coord (wit'.proj.val ((Ψ t).val (sec' eₐ))) j = xStar :=
              (congrArg (fun x => S.coord x j) hqa).trans hea
            exact decide_eq_true hceq
          have hFb : F t (evalTuple Ψ (sec' e_b)) = true := by
            have hqb : wit'.proj.val ((Ψ t).val (sec' e_b)) = e_b := by
              rw [hΨt]; exact hsec'_proj e_b
            have hceq : S.coord (wit'.proj.val ((Ψ t).val (sec' e_b))) j = xStar :=
              (congrArg (fun x => S.coord x j) hqb).trans heb
            exact decide_eq_true hceq
          have hga : χ.val (some t, evalTuple Ψ (sec' eₐ)) j = χ.val (none, evalTuple Ψ (sec' eₐ)) j := by
            apply χ.property j (some t, evalTuple Ψ (sec' eₐ)) (none, evalTuple Ψ (sec' eₐ))
            simp [H, KSystem.star, hFa]
          have hgb : χ.val (some t, evalTuple Ψ (sec' e_b)) j = χ.val (none, evalTuple Ψ (sec' e_b)) j := by
            apply χ.property j (some t, evalTuple Ψ (sec' e_b)) (none, evalTuple Ψ (sec' e_b))
            simp [H, KSystem.star, hFb]
          have hWa : χ.val (none, evalTuple Ψ (sec' eₐ)) j = a₀ := of_decide_eq_true (hΨW (sec' eₐ))
          have hWb : χ.val (none, evalTuple Ψ (sec' e_b)) j = a₀ := of_decide_eq_true (hΨW (sec' e_b))
          exact (hga.trans hWa).trans (hgb.trans hWb).symm
        · have hS'coord : S'.coord eₐ j = S'.coord e_b j :=
            S.splitCoord_coord_eq_of_ne r xStar hcoord hcase
          exact hsec'_local j eₐ e_b hS'coord

/-- Uniform version of Lemma 4.1: for any `k`-system `S` with `S.card ≤ M` and answer alphabets `A`
    with `maxCard A finA ≤ d`, there exists a weakly Sidorenko synchronizing `k`-system `H` with
    uniform computable parameters `(syncBoundW k M d, syncBoundP k M d)`. -/
theorem exists_syncWitness_uniform {k M d : Nat} {S : KSystem k}
    (hSM : S.card ≤ M)
    (A : Fin k → Type) (decA : ∀ j, DecidableEq (A j)) (finA : ∀ j, FinEnum (A j))
    (inhA : ∀ j, Inhabited (A j)) (hd : maxCard A finA ≤ d) :
    ∃ (H : KSystem k) (q : Hom H S),
      WeaklySidorenko H (syncBoundW k M d) (syncBoundP k M d) ∧
      ∀ χ : Hom H (answerKSystem A decA finA inhA),
        ∃ sec : S.Elem → H.Elem,
          (∀ e : S.Elem, q.val (sec e) = e) ∧
          IsLocal S (answerKSystem A decA finA inhA) (fun e => χ.val (sec e)) := by
  obtain ⟨s, w, p, hle1, ⟨wit⟩⟩ := exists_syncWitness A decA finA inhA S.sharedPairCount S (Nat.le_refl _)
  have hm_le : S.sharedPairCount ≤ k * (M / 2) :=
    Nat.le_trans S.sharedPairCount_le (Nat.mul_le_mul_left k (Nat.div_le_div_right hSM))
  have hle2 : TripleLe (syncIter (maxCard A finA) S.sharedPairCount (S.card, S.card, S.card))
      (syncIter d (k * (M / 2)) (M, M, M)) :=
    syncIter_mono hd hm_le S.card_pos S.card_pos S.card_pos ⟨hSM, hSM, hSM⟩
  have hle := tripleLe_trans hle1 hle2
  exact ⟨wit.H, wit.proj, weaklySidorenko_mono wit.wsid hle.2.1 hle.2.2, wit.sync⟩

/-! ### Section 5.1: Explicit Quantitative Bounds (M = 0, M = 1, and Exponential Tower Height) -/

/-- Exact `M = 0` values: when no questions are shared, `w = p = |H| = m`, independent of `d`. -/
theorem syncIter_zero (d m : Nat) : syncIter d 0 (m, m, m) = (m, m, m) := rfl

theorem nat_add_one_le_two_pow : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_add_one_le_two_pow n
    rw [Nat.pow_succ]
    omega

theorem nat_add_four_le_two_pow : ∀ n : Nat, 3 ≤ n → n + 4 ≤ 2 ^ n
  | 0, h | 1, h | 2, h => by omega
  | 3, _ => by decide
  | n + 4, _ => by
    have ih := nat_add_four_le_two_pow (n + 3) (by omega)
    rw [Nat.pow_succ]
    omega

/-- Exact `M = 1` polynomial-in-`d` bound (Section 5.1, bullet 2):
    after one synchronization step from `(m, m, m)`, both `w₁` and `p₁` are bounded by
    `(2 * m) * (2 * d) ^ (m ^ (m + 1) * (m + 1))` — polynomial in `d` for fixed `m`. -/
theorem syncIter_one_poly_d {d m : Nat} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    let st := syncIter d 1 (m, m, m)
    let L₀ := m ^ (m + 1) * ceilLog2 d + 1
    st.2.1 = (2 * m) ^ L₀ ∧
    st.2.1 ≤ (2 * m) * (2 * d) ^ (m ^ (m + 1) * (m + 1)) ∧
    st.2.2 ≤ (2 * m) * (2 * d) ^ (m ^ (m + 1) * (m + 1)) := by
  dsimp only [syncIter, syncStep]
  have hpow_m : m * m ^ m = m ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  let L₀ := m ^ (m + 1) * ceilLog2 d + 1
  have hL_eq : m * m ^ m * ceilLog2 d + 1 = L₀ := by dsimp [L₀]; rw [hpow_m]
  have hw_eq : 2 ^ (m * m ^ m * ceilLog2 d + 1) * m ^ (m * m ^ m * ceilLog2 d + 1) = (2 * m) ^ L₀ := by
    rw [hL_eq, Nat.mul_pow]
  have h2m_le : 2 * m ≤ 2 ^ (m + 1) := by
    have h1 := nat_add_one_le_two_pow m
    rw [Nat.pow_succ]
    omega
  have hpoly : (2 * m) ^ L₀ ≤ (2 * m) * (2 * d) ^ (m ^ (m + 1) * (m + 1)) := by
    change (2 * m) ^ (m ^ (m + 1) * ceilLog2 d + 1) ≤ _
    rw [Nat.pow_succ, Nat.mul_comm _ (2 * m)]
    apply Nat.mul_le_mul_left (2 * m)
    calc
      (2 * m) ^ (m ^ (m + 1) * ceilLog2 d)
          ≤ (2 ^ (m + 1)) ^ (m ^ (m + 1) * ceilLog2 d) := Nat.pow_le_pow_left h2m_le _
      _ = 2 ^ ((m + 1) * (m ^ (m + 1) * ceilLog2 d)) := by rw [← Nat.pow_mul]
      _ = 2 ^ (ceilLog2 d * (m ^ (m + 1) * (m + 1))) := by
            congr 1
            have : (m + 1) * (m ^ (m + 1) * ceilLog2 d) = ceilLog2 d * (m ^ (m + 1) * (m + 1)) := by
              rw [Nat.mul_comm (m + 1), Nat.mul_assoc, Nat.mul_comm (ceilLog2 d), ← Nat.mul_assoc,
                Nat.mul_comm (m ^ (m + 1) * (m + 1))]
            exact this
      _ = (2 ^ ceilLog2 d) ^ (m ^ (m + 1) * (m + 1)) := by rw [Nat.pow_mul]
      _ ≤ (2 * d) ^ (m ^ (m + 1) * (m + 1)) :=
            Nat.pow_le_pow_left (Nat.le_of_lt (pow_ceilLog2_lt_two_mul hd)) _
  have hp_le_w : (m * m ^ m * ceilLog2 d + 1 + 1) * m ^ (m * m ^ m * ceilLog2 d + 1) ≤ (2 * m) ^ L₀ := by
    rw [← hw_eq]
    exact Nat.mul_le_mul_right _ (nat_add_one_le_two_pow _)
  have _ := hm
  exact ⟨hw_eq, hw_eq ▸ hpoly, Nat.le_trans hp_le_w hpoly⟩

/-- Base-2 exponential tower: `tower2 0 x = x`, `tower2 (h + 1) x = 2 ^ tower2 h x`. -/
def tower2 : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => 2 ^ tower2 h x

theorem tower2_mono_arg : ∀ (h : Nat) {a b : Nat}, a ≤ b → tower2 h a ≤ tower2 h b
  | 0, _, _, hab => hab
  | h + 1, _, _, hab => Nat.pow_le_pow_right (by decide) (tower2_mono_arg h hab)

theorem tower2_succ_arg : ∀ (h a : Nat), tower2 h a + 1 ≤ tower2 h (a + 1)
  | 0, a => Nat.le_refl (a + 1)
  | h + 1, a => by
    have ih := tower2_succ_arg h a
    have hpos : 1 ≤ 2 ^ tower2 h a := Nat.one_le_pow _ 2 (by decide)
    calc
      tower2 (h + 1) a + 1 = 2 ^ tower2 h a + 1 := rfl
      _ ≤ 2 ^ tower2 h a * 2 := by omega
      _ = 2 ^ (tower2 h a + 1) := (Nat.pow_succ 2 _).symm
      _ ≤ 2 ^ tower2 h (a + 1) := Nat.pow_le_pow_right (by decide) ih

theorem tower2_ge_arg : ∀ (h a : Nat), a ≤ tower2 h a
  | 0, a => Nat.le_refl a
  | h + 1, a =>
    Nat.le_trans (Nat.le_trans (Nat.le_succ a) (nat_add_one_le_two_pow a))
      (Nat.pow_le_pow_right (by decide) (tower2_ge_arg h a))

/-- Core two-exponentials-per-step bound (Section 5.1):
    if `st ≤ (2^X, 2^X, 2^X)` with `X = 2^v`, `v ≥ 3`, and `ceilLog2 d ≤ 2^X`, then every component
    of `syncStep d st` is at most `2 ^ 2 ^ 2 ^ 2 ^ (v + 1)`. -/
theorem syncStep_tower2_step {d v : Nat} {st : Nat × Nat × Nat}
    (hv : 3 ≤ v) (h1 : 1 ≤ st.1) (h2 : 1 ≤ st.2.1) (h3 : 1 ≤ st.2.2)
    (hs : st.1 ≤ 2 ^ (2 ^ v)) (hw : st.2.1 ≤ 2 ^ (2 ^ v)) (hp : st.2.2 ≤ 2 ^ (2 ^ v))
    (hd : ceilLog2 d ≤ 2 ^ (2 ^ v)) :
    let B' := 2 ^ (2 ^ (2 ^ (2 ^ (v + 1))))
    (syncStep d st).1 ≤ B' ∧ (syncStep d st).2.1 ≤ B' ∧ (syncStep d st).2.2 ≤ B' := by
  let X := 2 ^ v
  have hX3 : 3 ≤ X := by
    have : 8 ≤ 2 ^ v := Nat.pow_le_pow_right (show 0 < 2 by decide) hv
    omega
  have hX_le_2X : X ≤ 2 ^ X := Nat.le_trans (Nat.le_succ X) (nat_add_one_le_two_pow X)
  have h2X_pos : 1 ≤ 2 ^ X := Nat.one_le_pow X 2 (by decide)
  let L := st.2.1 * st.1 ^ st.2.2 * ceilLog2 d + 1
  have hL_le : L ≤ 2 ^ (X * 2 ^ X + 2 * X + 1) := by
    have hpow : st.1 ^ st.2.2 ≤ 2 ^ (X * 2 ^ X) := by
      calc
        st.1 ^ st.2.2 ≤ (2 ^ X) ^ (2 ^ X) := nat_pow_le_pow_both h1 hs hp
        _ = 2 ^ (X * 2 ^ X) := (Nat.pow_mul 2 X (2 ^ X)).symm
    have hmul : st.2.1 * st.1 ^ st.2.2 * ceilLog2 d ≤ 2 ^ (X * 2 ^ X + 2 * X) := by
      calc
        st.2.1 * st.1 ^ st.2.2 * ceilLog2 d
            ≤ 2 ^ X * 2 ^ (X * 2 ^ X) * 2 ^ X :=
              Nat.mul_le_mul (Nat.mul_le_mul hw hpow) hd
        _ = 2 ^ (X + X * 2 ^ X + X) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (X * 2 ^ X + 2 * X) := by congr 1; omega
    have h1le : 1 ≤ 2 ^ (X * 2 ^ X + 2 * X) := Nat.one_le_pow _ 2 (by decide)
    calc
      L = st.2.1 * st.1 ^ st.2.2 * ceilLog2 d + 1 := rfl
      _ ≤ 2 ^ (X * 2 ^ X + 2 * X) + 2 ^ (X * 2 ^ X + 2 * X) := Nat.add_le_add hmul h1le
      _ = 2 ^ (X * 2 ^ X + 2 * X) * 2 := by omega
      _ = 2 ^ (X * 2 ^ X + 2 * X + 1) := (Nat.pow_succ 2 _).symm
  have hXL_le : (X + 1) * L ≤ 2 ^ (2 ^ (2 ^ (v + 1))) := by
    have h1 : (X + 1) * L ≤ 2 ^ (X * 2 ^ X + 3 * X + 1) := by
      calc
        (X + 1) * L ≤ 2 ^ X * 2 ^ (X * 2 ^ X + 2 * X + 1) :=
          Nat.mul_le_mul (nat_add_one_le_two_pow X) hL_le
        _ = 2 ^ (X + (X * 2 ^ X + 2 * X + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (X * 2 ^ X + 3 * X + 1) := by congr 1; omega
    have hexp_le : X * 2 ^ X + 3 * X + 1 ≤ 2 ^ (2 ^ (v + 1)) := by
      have h2X_eq : 2 * X = 2 ^ (v + 1) := by
        dsimp [X]; rw [Nat.pow_succ, Nat.mul_comm]
      rw [← h2X_eq, Nat.two_mul, Nat.pow_add]
      have hX4 : X + 4 ≤ 2 ^ X := nat_add_four_le_two_pow X hX3
      have hlin : X * 2 ^ X + 3 * X + 1 ≤ (X + 4) * 2 ^ X := by
        rw [Nat.add_mul]
        have : 3 * X + 1 ≤ 4 * 2 ^ X := by omega
        omega
      exact Nat.le_trans hlin (Nat.mul_le_mul_right (2 ^ X) hX4)
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) hexp_le)
  have hbound : ∀ a : Nat, a ≤ 2 ^ X → 2 ^ L * a ^ L ≤ 2 ^ (2 ^ (2 ^ (2 ^ (v + 1)))) := by
    intro a ha
    calc
      2 ^ L * a ^ L ≤ 2 ^ L * (2 ^ X) ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha L)
      _ = 2 ^ L * 2 ^ (X * L) := by rw [← Nat.pow_mul]
      _ = 2 ^ (L + X * L) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ ((X + 1) * L) := by congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ (2 ^ (2 ^ (2 ^ (v + 1)))) := Nat.pow_le_pow_right (by decide) hXL_le
  have hL1 : L + 1 ≤ 2 ^ L := nat_add_one_le_two_pow L
  have _ := h2
  have _ := h3
  dsimp only [syncStep]
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ hL1) (hbound st.1 hs),
          hbound st.2.1 hw,
          Nat.le_trans (Nat.mul_le_mul_right _ hL1) (hbound st.2.2 hp)⟩

/-- Iterated exponential-tower bound for `syncIter`:
    after `i` synchronization steps from `(m, m, m)`, every component of `syncIter d i (m, m, m)`
    is bounded by `tower2 (2 * i + 2) (max m (ceilLog2 d) + 3 + i)` (at most 2 exponentials per step). -/
theorem syncIter_le_tower2 {d m : Nat} (hm : 1 ≤ m) :
    ∀ i : Nat,
      let u := max m (ceilLog2 d) + 3
      let B := tower2 (2 * i + 2) (u + i)
      let st := syncIter d i (m, m, m)
      st.1 ≤ B ∧ st.2.1 ≤ B ∧ st.2.2 ≤ B
  | 0 => by
    dsimp only [syncIter]
    have hmu : m ≤ max m (ceilLog2 d) + 3 := by omega
    have hB : m ≤ tower2 2 (max m (ceilLog2 d) + 3) :=
      Nat.le_trans hmu (tower2_ge_arg 2 _)
    exact ⟨hB, hB, hB⟩
  | i + 1 => by
    let u := max m (ceilLog2 d) + 3
    have ih := syncIter_le_tower2 (d := d) hm i
    have hpos := syncIter_pos d i (m, m, m) hm hm hm
    let v := tower2 (2 * i) (u + i)
    have hv3 : 3 ≤ v := Nat.le_trans (by omega) (tower2_ge_arg (2 * i) (u + i))
    have hd_le : ceilLog2 d ≤ 2 ^ (2 ^ v) := by
      have h1 : ceilLog2 d ≤ u + i := by dsimp [u]; omega
      exact Nat.le_trans h1 (tower2_ge_arg (2 * i + 2) (u + i))
    have hstep := syncStep_tower2_step hv3 hpos.1 hpos.2.1 hpos.2.2 ih.1 ih.2.1 ih.2.2 hd_le
    have hv_succ : v + 1 ≤ tower2 (2 * i) (u + (i + 1)) := by
      have heq : u + (i + 1) = (u + i) + 1 := by omega
      rw [heq]
      exact tower2_succ_arg (2 * i) (u + i)
    have hB_le : 2 ^ (2 ^ (2 ^ (2 ^ (v + 1)))) ≤ tower2 (2 * (i + 1) + 2) (u + (i + 1)) := by
      have h1 : 2 ^ (v + 1) ≤ tower2 (2 * i + 1) (u + (i + 1)) :=
        Nat.pow_le_pow_right (by decide) hv_succ
      have h2 : 2 ^ (2 ^ (v + 1)) ≤ tower2 (2 * i + 2) (u + (i + 1)) :=
        Nat.pow_le_pow_right (by decide) h1
      have h3 : 2 ^ (2 ^ (2 ^ (v + 1))) ≤ tower2 (2 * i + 3) (u + (i + 1)) :=
        Nat.pow_le_pow_right (by decide) h2
      have h4 : 2 ^ (2 ^ (2 ^ (2 ^ (v + 1)))) ≤ tower2 (2 * i + 4) (u + (i + 1)) :=
        Nat.pow_le_pow_right (by decide) h3
      have heq : 2 * (i + 1) + 2 = 2 * i + 4 := by omega
      rwa [heq]
    exact ⟨Nat.le_trans hstep.1 hB_le, Nat.le_trans hstep.2.1 hB_le, Nat.le_trans hstep.2.2 hB_le⟩

/-- Uniform tower-height bound for `syncBoundW` and `syncBoundP` (Section 5.1):
    with `M := k * (m / 2)` and `u := max m (ceilLog2 d) + 3`, both `syncBoundW k m d` and
    `syncBoundP k m d` are bounded by an exponential tower of height `2 * M + 2 ≤ k * m + 2`. -/
theorem syncBound_le_tower2 {k m d : Nat} (hm : 1 ≤ m) :
    let M := k * (m / 2)
    let u := max m (ceilLog2 d) + 3
    2 * M + 2 ≤ k * m + 2 ∧
    syncBoundW k m d ≤ tower2 (2 * M + 2) (u + M) ∧
    syncBoundP k m d ≤ tower2 (2 * M + 2) (u + M) := by
  have h := syncIter_le_tower2 (d := d) hm (k * (m / 2))
  have h2M : 2 * (k * (m / 2)) ≤ k * m := by
    have : 2 * (m / 2) ≤ m := by omega
    calc
      2 * (k * (m / 2)) = k * (2 * (m / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 k, Nat.mul_assoc]
      _ ≤ k * m := Nat.mul_le_mul_left k this
  exact ⟨by omega, h.2.1, h.2.2⟩

end MultiPlayerParallelRepetition
