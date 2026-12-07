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

public import MultiPlayerParallelRepetition.FinSum

/-
  MultiPlayerParallelRepetition.KSystem
  Core definitions for Section 2 of the paper:
    - k-systems (`KSystem k`) and local homomorphisms (`Hom H K`)
    - Canonical coordinate representatives (`KSystem.coordRep`)
    - Full-support probability distributions (`IsProbDist`) and tensor powers (`tensorDist`)
    - Weakly Sidorenko k-systems (`WeaklySidorenko H w p`)
    - Coordinate hitting lemma (`coord_hitting`, `coord_hitting_contra`, Lemma 2.3)
-/

@[expose] public section

namespace MultiPlayerParallelRepetition

/-- A finite nonempty k-system: a finite nonempty set `Elem` equipped with k coordinate projections. -/
structure KSystem (k : Nat) where
  Elem : Type
  decEq : DecidableEq Elem
  finElem : FinEnum Elem
  inh : Inhabited Elem
  Coord : Fin k → Type
  decEqCoord : ∀ j, DecidableEq (Coord j)
  coord : Elem → (j : Fin k) → Coord j

namespace KSystem

def card {k : Nat} (S : KSystem k) : Nat :=
  S.finElem.elems.length

theorem card_pos {k : Nat} (S : KSystem k) : 0 < S.card :=
  FinEnum.length_pos_of_inh S.finElem S.inh

/-- Index of the first element in `l` whose `j`-th coordinate equals `c`. -/
def firstCoordIdx {k : Nat} (S : KSystem k) (j : Fin k) (c : S.Coord j) :
    (l : List S.Elem) → (∃ y ∈ l, S.coord y j = c) → Fin l.length
  | [], h => absurd h (by rintro ⟨_, hm, _⟩; cases hm)
  | a :: t, h =>
    letI := S.decEqCoord j
    if ha : S.coord a j = c then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      have ht : ∃ y ∈ t, S.coord y j = c := by
        rcases h with ⟨y, hm, hy⟩
        rcases List.mem_cons.mp hm with rfl | hyt
        · exact absurd hy ha
        · exact ⟨y, hyt, hy⟩
      (firstCoordIdx S j c t ht).succ

theorem coord_finToListMem_firstCoordIdx {k : Nat} (S : KSystem k) (j : Fin k) (c : S.Coord j) :
    ∀ (l : List S.Elem) (h : ∃ y ∈ l, S.coord y j = c),
      S.coord (FinEnum.finToListMem l (firstCoordIdx S j c l h)).val j = c
  | [], h => absurd h (by rintro ⟨_, hm, _⟩; cases hm)
  | a :: t, h => by
    unfold firstCoordIdx
    letI := S.decEqCoord j
    split
    · next ha =>
      simpa [FinEnum.finToListMem] using ha
    · next ha =>
      have ht : ∃ y ∈ t, S.coord y j = c := by
        rcases h with ⟨y, hm, hy⟩
        rcases List.mem_cons.mp hm with rfl | hyt
        · exact absurd hy ha
        · exact ⟨y, hyt, hy⟩
      have ih := coord_finToListMem_firstCoordIdx S j c t ht
      simpa [FinEnum.finToListMem, Fin.succ] using ih

/-- Canonical `Fin S.card` representative of the `j`-th coordinate of `x`. -/
def coordRep {k : Nat} (S : KSystem k) (j : Fin k) (x : S.Elem) : Fin S.card :=
  firstCoordIdx S j (S.coord x j) S.finElem.elems ⟨x, S.finElem.complete x, rfl⟩

theorem coordRep_eq_iff {k : Nat} (S : KSystem k) (j : Fin k) (x y : S.Elem) :
    S.coordRep j x = S.coordRep j y ↔ S.coord x j = S.coord y j := by
  constructor
  · intro heq
    have hx := coord_finToListMem_firstCoordIdx S j (S.coord x j) S.finElem.elems
      ⟨x, S.finElem.complete x, rfl⟩
    have hy := coord_finToListMem_firstCoordIdx S j (S.coord y j) S.finElem.elems
      ⟨y, S.finElem.complete y, rfl⟩
    change S.coord (FinEnum.finToListMem S.finElem.elems (S.coordRep j x)).val j = S.coord x j at hx
    change S.coord (FinEnum.finToListMem S.finElem.elems (S.coordRep j y)).val j = S.coord y j at hy
    rw [heq] at hx
    exact hx.symm.trans hy
  · intro hcoord
    unfold coordRep
    have haux : ∀ (c₁ c₂ : S.Coord j) (h₁ : ∃ z ∈ S.finElem.elems, S.coord z j = c₁)
        (h₂ : ∃ z ∈ S.finElem.elems, S.coord z j = c₂),
        c₁ = c₂ → firstCoordIdx S j c₁ S.finElem.elems h₁ = firstCoordIdx S j c₂ S.finElem.elems h₂ := by
      intro c₁ c₂ h₁ h₂ hc
      subst hc
      rfl
    exact haux (S.coord x j) (S.coord y j) _ _ hcoord

end KSystem

/-! ### Local homomorphisms between k-systems -/

/-- A map `φ : H.Elem → K.Elem` is local if each coordinate of `φ(h)` depends only on the
    corresponding coordinate of `h`. -/
def IsLocal {k : Nat} (H K : KSystem k) (φ : H.Elem → K.Elem) : Prop :=
  ∀ (j : Fin k) (h₁ h₂ : H.Elem),
    H.coord h₁ j = H.coord h₂ j → K.coord (φ h₁) j = K.coord (φ h₂) j

def isLocalBool {k : Nat} (H K : KSystem k) (φ : H.Elem → K.Elem) : Bool :=
  (FinEnum.fin k).elems.all fun j =>
    H.finElem.elems.all fun h₁ =>
      H.finElem.elems.all fun h₂ =>
        letI := H.decEqCoord j
        letI := K.decEqCoord j
        if H.coord h₁ j = H.coord h₂ j then decide (K.coord (φ h₁) j = K.coord (φ h₂) j) else true

theorem isLocalBool_eq_true_iff {k : Nat} (H K : KSystem k) (φ : H.Elem → K.Elem) :
    isLocalBool H K φ = true ↔ IsLocal H K φ := by
  simp only [isLocalBool, List.all_eq_true]
  constructor
  · intro h j h₁ h₂ hcoord
    have h1 := h j ((FinEnum.fin k).complete j) h₁ (H.finElem.complete h₁) h₂ (H.finElem.complete h₂)
    letI := H.decEqCoord j
    letI := K.decEqCoord j
    rw [if_pos hcoord] at h1
    exact of_decide_eq_true h1
  · intro h j _ h₁ _ h₂ _
    letI := H.decEqCoord j
    letI := K.decEqCoord j
    split
    · next hcoord => exact decide_eq_true (h j h₁ h₂ hcoord)
    · rfl

def decIsLocal {k : Nat} (H K : KSystem k) (φ : H.Elem → K.Elem) : Decidable (IsLocal H K φ) :=
  decidable_of_iff (isLocalBool H K φ = true) (isLocalBool_eq_true_iff H K φ)

/-- The finite nonempty set `Hom(H, K)` of local homomorphisms from `H` to `K`. -/
abbrev Hom {k : Nat} (H K : KSystem k) : Type :=
  { φ : H.Elem → K.Elem // IsLocal H K φ }

def homDecEq {k : Nat} (H K : KSystem k) : DecidableEq (Hom H K) :=
  decEqSubtype (decEqArrow H.finElem K.decEq)

def homFinEnum {k : Nat} (H K : KSystem k) : FinEnum (Hom H K) := by
  letI := H.decEq
  letI : DecidablePred (IsLocal H K) := fun φ => decIsLocal H K φ
  exact FinEnum.subtype (FinEnum.arrow H.finElem K.finElem) (IsLocal H K)

def homConst {k : Nat} (H K : KSystem k) (x : K.Elem) : Hom H K :=
  ⟨fun _ => x, fun _ _ _ _ => rfl⟩

@[instance_reducible]
def homInh {k : Nat} (H K : KSystem k) : Inhabited (Hom H K) :=
  ⟨homConst H K K.inh.default⟩

def homId {k : Nat} (H : KSystem k) : Hom H H :=
  ⟨fun x => x, fun _ _ _ h => h⟩

def homComp {k : Nat} {H K L : KSystem k} (ψ : Hom K L) (φ : Hom H K) : Hom H L :=
  ⟨fun h => ψ.val (φ.val h), fun j h₁ h₂ h => ψ.property j (φ.val h₁) (φ.val h₂) (φ.property j h₁ h₂ h)⟩

theorem homExt {k : Nat} {H K : KSystem k} {φ ψ : Hom H K} (h : ∀ x, φ.val x = ψ.val x) :
    φ = ψ :=
  Subtype.ext (funext h)

/-- An isomorphism of k-systems. -/
structure KSystemEquiv {k : Nat} (H K : KSystem k) where
  toHom : Hom H K
  invHom : Hom K H
  left_inv : ∀ h, invHom.val (toHom.val h) = h
  right_inv : ∀ x, toHom.val (invHom.val x) = x

namespace KSystemEquiv

def symm {k : Nat} {H K : KSystem k} (e : KSystemEquiv H K) : KSystemEquiv K H where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

def homEquivLeft {k : Nat} {H₁ H₂ : KSystem k} (e : KSystemEquiv H₁ H₂) (K : KSystem k) :
    Equiv (Hom H₁ K) (Hom H₂ K) where
  toFun φ := homComp φ e.invHom
  invFun ψ := homComp ψ e.toHom
  left_inv φ := homExt (fun h => by simp [homComp, e.left_inv])
  right_inv ψ := homExt (fun h => by simp [homComp, e.right_inv])

end KSystemEquiv

/-! ### Full-support probability distributions and tensor powers -/

/-- Full-support rational probability distribution on a finite set. -/
def IsProbDist {α : Type} (hα : FinEnum α) (μ : α → Rat) : Prop :=
  (∀ x, 0 < μ x) ∧ fsum hα μ = 1

theorem isProbDist_nonneg {α : Type} {hα : FinEnum α} {μ : α → Rat} (hμ : IsProbDist hα μ) :
    ∀ x, 0 ≤ μ x :=
  fun x => Rat.le_of_lt (hμ.1 x)

theorem isProbDist_le_one {α : Type} {hα : FinEnum α} {μ : α → Rat} (hμ : IsProbDist hα μ)
    (x : α) : μ x ≤ 1 := by
  have h := le_fsum_of_nonneg hα x (isProbDist_nonneg hμ)
  rwa [hμ.2] at h

/-- `n`-fold product distribution `μ^{⊗n}`. -/
def tensorDist {α : Type} (μ : α → Rat) (n : Nat) (x : Fin n → α) : Rat :=
  finProd (fun i => μ (x i))

theorem tensorDist_pos {α : Type} {μ : α → Rat} (hpos : ∀ a, 0 < μ a) (n : Nat)
    (x : Fin n → α) : 0 < tensorDist μ n x :=
  finProd_pos (fun i => hpos (x i))

theorem tensorDist_nonneg {α : Type} {μ : α → Rat} (hnn : ∀ a, 0 ≤ μ a) (n : Nat)
    (x : Fin n → α) : 0 ≤ tensorDist μ n x :=
  finProd_nonneg (fun i => hnn (x i))

theorem fsum_tensorDist {α : Type} (hα : FinEnum α) (μ : α → Rat) (n : Nat) :
    fsum (FinEnum.finPi (fun _ : Fin n => hα)) (tensorDist μ n) = (fsum hα μ) ^ n := by
  unfold tensorDist
  rw [fsum_finPi_prod (fun _ : Fin n => hα) (fun _ a => μ a), finProd_const]

theorem isProbDist_tensorDist {α : Type} {hα : FinEnum α} {μ : α → Rat}
    (hμ : IsProbDist hα μ) (n : Nat) :
    IsProbDist (FinEnum.finPi (fun _ : Fin n => hα)) (tensorDist μ n) := by
  refine ⟨tensorDist_pos hμ.1 n, ?_⟩
  rw [fsum_tensorDist, hμ.2, rat_one_pow]

/-- Probability of a Boolean event `W` under `μ`. -/
def eventProb {α : Type} (hα : FinEnum α) (μ : α → Rat) (W : α → Bool) : Rat :=
  fsum hα (fun x => if W x then μ x else 0)

theorem eventProb_nonneg {α : Type} {hα : FinEnum α} {μ : α → Rat}
    (hnn : ∀ x, 0 ≤ μ x) (W : α → Bool) : 0 ≤ eventProb hα μ W := by
  apply fsum_nonneg hα
  intro x
  split
  · exact hnn x
  · exact Rat.le_refl

theorem eventProb_le_one {α : Type} {hα : FinEnum α} {μ : α → Rat}
    (hμ : IsProbDist hα μ) (W : α → Bool) : eventProb hα μ W ≤ 1 := by
  have hle : eventProb hα μ W ≤ fsum hα μ := by
    apply fsum_le_fsum hα
    intro x
    split
    · exact Rat.le_refl
    · exact isProbDist_nonneg hμ x
  rwa [hμ.2] at hle

theorem eventProb_mono {α : Type} {hα : FinEnum α} {μ : α → Rat}
    (hnn : ∀ x, 0 ≤ μ x) {W₁ W₂ : α → Bool} (hsub : ∀ x, W₁ x = true → W₂ x = true) :
    eventProb hα μ W₁ ≤ eventProb hα μ W₂ := by
  apply fsum_le_fsum hα
  intro x
  cases h1 : W₁ x with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact hnn x
    · exact Rat.le_refl
  | true =>
    have h2 : W₂ x = true := hsub x h1
    simp [h2]

/-- Probability of `W ⊆ α^n` under `μ^{⊗n}`. -/
def tensorEventProb {α : Type} (hα : FinEnum α) (μ : α → Rat) (n : Nat)
    (W : (Fin n → α) → Bool) : Rat :=
  eventProb (FinEnum.finPi (fun _ : Fin n => hα)) (tensorDist μ n) W

theorem tensorEventProb_nonneg {α : Type} {hα : FinEnum α} {μ : α → Rat}
    (hnn : ∀ x, 0 ≤ μ x) (n : Nat) (W : (Fin n → α) → Bool) :
    0 ≤ tensorEventProb hα μ n W :=
  eventProb_nonneg (tensorDist_nonneg hnn n) W

theorem tensorEventProb_le_one {α : Type} {hα : FinEnum α} {μ : α → Rat}
    (hμ : IsProbDist hα μ) (n : Nat) (W : (Fin n → α) → Bool) :
    tensorEventProb hα μ n W ≤ 1 :=
  eventProb_le_one (isProbDist_tensorDist hμ n) W

/-! ### Coordinatewise evaluation and the Weakly Sidorenko property -/

/-- Evaluate a tuple of homomorphisms `Φ : Fin n → Hom H K` at `h : H.Elem` to obtain a tuple in `K^n`. -/
def evalTuple {k n : Nat} {H K : KSystem k} (Φ : Fin n → Hom H K) (h : H.Elem) : Fin n → K.Elem :=
  fun i => (Φ i).val h

/-- Boolean event that `Φ(h) ∈ W` for every `h ∈ H`. -/
def allInW {k n : Nat} (H : KSystem k) {K : KSystem k}
    (W : (Fin n → K.Elem) → Bool) (Φ : Fin n → Hom H K) : Bool :=
  H.finElem.elems.all (fun h => W (evalTuple Φ h))

theorem allInW_eq_true_iff {k n : Nat} (H : KSystem k) {K : KSystem k}
    (W : (Fin n → K.Elem) → Bool) (Φ : Fin n → Hom H K) :
    allInW H W Φ = true ↔ ∀ h : H.Elem, W (evalTuple Φ h) = true := by
  simp only [allInW, List.all_eq_true]
  exact ⟨fun hall h => hall h (H.finElem.complete h), fun hall h _ => hall h⟩

/-- Definition 2.2 (Weakly Sidorenko k-system):
    `H` is `(w, p)`-weakly Sidorenko if `w ≥ 1`, `p ≥ 1`, and for every finite nonempty `k`-system
    `(K, μ)` with full support, there exists a full-support distribution `ν` on `Hom(H, K)` such that:
      1. for every lower bound `0 ≤ m_min ≤ min_x μ(x)`, `ν(φ) ≥ m_min^p` for all `φ ∈ Hom(H, K)`;
      2. for every `n ≥ 0` and every `W ⊆ K^n`, `μ^{⊗n}(W)^w ≤ ν^{⊗n}({Φ : ∀ h ∈ H, Φ(h) ∈ W})`. -/
def WeaklySidorenko {k : Nat} (H : KSystem k) (w p : Nat) : Prop :=
  1 ≤ w ∧ 1 ≤ p ∧
  ∀ (K : KSystem k) (μ : K.Elem → Rat),
    IsProbDist K.finElem μ →
    ∃ ν : Hom H K → Rat,
      IsProbDist (homFinEnum H K) ν ∧
      (∀ m_min : Rat, 0 ≤ m_min → (∀ x, m_min ≤ μ x) → ∀ q : Hom H K, m_min ^ p ≤ ν q) ∧
      (∀ (n : Nat) (W : (Fin n → K.Elem) → Bool),
        (tensorEventProb K.finElem μ n W) ^ w ≤
          tensorEventProb (homFinEnum H K) ν n (allInW H W))

theorem weaklySidorenko_mono {k : Nat} {H : KSystem k} {w p w' p' : Nat}
    (hH : WeaklySidorenko H w p) (hw : w ≤ w') (hp : p ≤ p') :
    WeaklySidorenko H w' p' := by
  rcases hH with ⟨hw1, hp1, hmain⟩
  refine ⟨Nat.le_trans hw1 hw, Nat.le_trans hp1 hp, ?_⟩
  intro K μ hμ
  rcases hmain K μ hμ with ⟨ν, hν, hmin, hsid⟩
  refine ⟨ν, hν, ?_, ?_⟩
  · intro m_min hm0 hmle q
    have hm1 : m_min ≤ 1 := Rat.le_trans (hmle K.inh.default) (isProbDist_le_one hμ K.inh.default)
    exact Rat.le_trans (rat_pow_antitone hm0 hm1 hp) (hmin m_min hm0 hmle q)
  · intro n W
    have hW0 : 0 ≤ tensorEventProb K.finElem μ n W := tensorEventProb_nonneg (isProbDist_nonneg hμ) n W
    have hW1 : tensorEventProb K.finElem μ n W ≤ 1 := tensorEventProb_le_one hμ n W
    exact Rat.le_trans (rat_pow_antitone hW0 hW1 hw) (hsid n W)

/-! ### Lemma 2.3: Coordinate hitting -/

/-- Helper: for a full-support distribution `ν` on a finite type `α` and a fixed point `q : α`,
    the probability under `ν^{⊗n}` that a tuple avoids `q` in every coordinate is `(1 - ν q)^n`. -/
theorem avoid_point_prob {α : Type} [DecidableEq α] (hα : FinEnum α) (ν : α → Rat)
    (hν : IsProbDist hα ν) (q : α) (n : Nat) :
    fsum (FinEnum.finPi (fun _ : Fin n => hα))
      (fun Φ => if (FinEnum.fin n).elems.all (fun i => decide (Φ i ≠ q)) then tensorDist ν n Φ else 0) =
      (1 - ν q) ^ n := by
  have hpoint : ∀ Φ : Fin n → α,
      (if (FinEnum.fin n).elems.all (fun i => decide (Φ i ≠ q)) then tensorDist ν n Φ else 0) =
        finProd (fun i => if Φ i = q then 0 else ν (Φ i)) := by
    intro Φ
    by_cases hall : ∀ i : Fin n, Φ i ≠ q
    · have hbool : (FinEnum.fin n).elems.all (fun i => decide (Φ i ≠ q)) = true := by
        rw [List.all_eq_true]
        intro i _
        exact decide_eq_true (hall i)
      rw [if_pos hbool]
      unfold tensorDist
      apply finProd_congr
      intro i
      rw [if_neg (hall i)]
    · have hbool : ¬ ((FinEnum.fin n).elems.all (fun i => decide (Φ i ≠ q)) = true) := by
        intro htrue
        apply hall
        intro i
        have hi := List.all_eq_true.mp htrue i ((FinEnum.fin n).complete i)
        exact of_decide_eq_true hi
      rw [if_neg hbool]
      have hex : ∃ i : Fin n, Φ i = q := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro i heq
        exact hno ⟨i, heq⟩
      rcases hex with ⟨i₀, hi₀⟩
      -- A `finProd` with a zero factor equals 0.
      have hzero_prod : ∀ {m : Nat} (f : Fin m → Rat) (j : Fin m), f j = 0 → finProd f = 0 := by
        intro m
        induction m with
        | zero => intro _ j; exact Fin.elim0 j
        | succ m ih =>
          intro f j hj
          refine Fin.cases ?_ ?_ j hj
          · intro h0; simp [finProd_succ, h0]
          · intro j' hj'; simp [finProd_succ, ih (fun t => f t.succ) j' hj']
      symm
      exact hzero_prod (fun i => if Φ i = q then 0 else ν (Φ i)) i₀ (by simp [hi₀])
  rw [fsum_congr _ hpoint, fsum_finPi_prod (fun _ : Fin n => hα) (fun _ a => if a = q then 0 else ν a),
    finProd_const]
  congr 1
  have hsplit : fsum hα (fun a => if a = q then 0 else ν a) =
      fsum hα ν - fsum hα (fun a => if a = q then ν a else 0) := by
    rw [← fsum_sub]
    apply fsum_congr hα
    intro a
    by_cases ha : a = q
    · simp [ha]; grind
    · simp [ha]; grind
  rw [hsplit, hν.2, fsum_eq_single hα q (fun a => if a = q then ν a else 0)
    (fun a ha => by simp [ha])]
  simp

/-- Witness-level contrapositive of Lemma 2.3 (Coordinate Hitting):
    for any full-support distribution `ν` on `Hom(H, K)` satisfying the Sidorenko bound
    `μ^{⊗n}(W)^w ≤ ν^{⊗n}({Φ : Φ(H) ⊆ W})`, if no copy inside `W` hits `q` at any coordinate,
    then `μ^{⊗n}(W)^w ≤ (1 - ν(q))^n`. -/
theorem coord_hitting_witness_contra {k : Nat} {H K : KSystem k} {w : Nat}
    {μ : K.Elem → Rat} {ν : Hom H K → Rat}
    (hν : IsProbDist (homFinEnum H K) ν)
    (q : Hom H K) (n : Nat) (W : (Fin n → K.Elem) → Bool)
    (hsid : (tensorEventProb K.finElem μ n W) ^ w ≤
      tensorEventProb (homFinEnum H K) ν n (allInW H W))
    (hno : ∀ (Φ : Fin n → Hom H K), (∀ h : H.Elem, W (evalTuple Φ h) = true) → ∀ i : Fin n, Φ i ≠ q) :
    (tensorEventProb K.finElem μ n W) ^ w ≤ (1 - ν q) ^ n := by
  letI : DecidableEq (Hom H K) := homDecEq H K
  let avoidQ : (Fin n → Hom H K) → Bool :=
    fun Φ => (FinEnum.fin n).elems.all (fun i => decide (Φ i ≠ q))
  have hsub : ∀ Φ : Fin n → Hom H K, allInW H W Φ = true → avoidQ Φ = true := by
    intro Φ hΦ
    rw [allInW_eq_true_iff] at hΦ
    dsimp [avoidQ]
    rw [List.all_eq_true]
    intro i _
    exact decide_eq_true (hno Φ hΦ i)
  have h2 : tensorEventProb (homFinEnum H K) ν n (allInW H W) ≤
      tensorEventProb (homFinEnum H K) ν n avoidQ :=
    eventProb_mono (tensorDist_nonneg (isProbDist_nonneg hν) n) hsub
  have h3 : tensorEventProb (homFinEnum H K) ν n avoidQ = (1 - ν q) ^ n :=
    avoid_point_prob (homFinEnum H K) ν hν q n
  exact Rat.le_trans hsid (by rw [← h3]; exact h2)

/-- Exact witness-level form of Lemma 2.3 (Coordinate Hitting):
    given a witness distribution `ν` on `Hom(H, K)` and `q ∈ Hom(H, K)`, set `γ := ν(q) / w`.
    For every `n : Nat` and `W ⊆ K^n`, if `μ^{⊗n}(W) > (1 - γ)^n`, then there exist
    `Φ : Fin n → Hom(H, K)` and `i : Fin n` with `Φ(H) ⊆ W` and `Φ_i = q`. -/
theorem coord_hitting_of_witness {k : Nat} {H K : KSystem k} {w : Nat} (hw : 1 ≤ w)
    {μ : K.Elem → Rat} {ν : Hom H K → Rat}
    (hν : IsProbDist (homFinEnum H K) ν)
    (q : Hom H K) (n : Nat) (W : (Fin n → K.Elem) → Bool)
    (hsid : (tensorEventProb K.finElem μ n W) ^ w ≤
      tensorEventProb (homFinEnum H K) ν n (allInW H W))
    (hgt : (1 - ν q / (w : Rat)) ^ n < tensorEventProb K.finElem μ n W) :
    ∃ (Φ : Fin n → Hom H K) (i : Fin n),
      (∀ h : H.Elem, W (evalTuple Φ h) = true) ∧ Φ i = q := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ (Φ : Fin n → Hom H K), (∀ h : H.Elem, W (evalTuple Φ h) = true) → ∀ i : Fin n, Φ i ≠ q := by
    intro Φ hΦ i heq
    exact hno ⟨Φ, i, hΦ, heq⟩
  have hpow := coord_hitting_witness_contra hν q n W hsid hno'
  obtain ⟨_, _, hroot⟩ := exp_bound_of_root_bound_general (hν.1 q) (isProbDist_le_one hν q) hw
  have hle := hroot n hpow
  grind

/-- Contrapositive form of Lemma 2.3 (Coordinate Hitting):
    if no copy `Φ ∈ Hom(H, K)^n` inside `W` has `Φ_i = q` at any coordinate `i`, then
    `μ^{⊗n}(W)^w ≤ (1 - m_min^p)^n`. -/
theorem coord_hitting_contra {k : Nat} {H K : KSystem k} {w p : Nat}
    (hH : WeaklySidorenko H w p) {μ : K.Elem → Rat} (hμ : IsProbDist K.finElem μ)
    {m_min : Rat} (hm0 : 0 ≤ m_min) (hmle : ∀ x, m_min ≤ μ x)
    (q : Hom H K) (n : Nat) (W : (Fin n → K.Elem) → Bool)
    (hno : ∀ (Φ : Fin n → Hom H K), (∀ h : H.Elem, W (evalTuple Φ h) = true) → ∀ i : Fin n, Φ i ≠ q) :
    (tensorEventProb K.finElem μ n W) ^ w ≤ (1 - m_min ^ p) ^ n := by
  rcases hH with ⟨_, _, hmain⟩
  rcases hmain K μ hμ with ⟨ν, hν, hmin, hsid⟩
  have hpow := coord_hitting_witness_contra hν q n W (hsid n W) hno
  have hq_ge : m_min ^ p ≤ ν q := hmin m_min hm0 hmle q
  have hq_le1 : ν q ≤ 1 := isProbDist_le_one hν q
  have h4 : (1 - ν q) ^ n ≤ (1 - m_min ^ p) ^ n :=
    rat_pow_le_pow_left (by grind) (by grind) n
  exact Rat.le_trans hpow h4

/-- Lemma 2.3 (Coordinate Hitting):
    if `μ^{⊗n}(W)^w > (1 - m_min^p)^n`, then for every target `q ∈ Hom(H, K)` there exist
    `Φ ∈ Hom(H, K)^n` and a coordinate `i ∈ [n]` such that `Φ(h) ∈ W` for all `h ∈ H` and `Φ_i = q`. -/
theorem coord_hitting {k : Nat} {H K : KSystem k} {w p : Nat}
    (hH : WeaklySidorenko H w p) {μ : K.Elem → Rat} (hμ : IsProbDist K.finElem μ)
    {m_min : Rat} (hm0 : 0 ≤ m_min) (hmle : ∀ x, m_min ≤ μ x)
    (q : Hom H K) (n : Nat) (W : (Fin n → K.Elem) → Bool)
    (hgt : (1 - m_min ^ p) ^ n < (tensorEventProb K.finElem μ n W) ^ w) :
    ∃ (Φ : Fin n → Hom H K) (i : Fin n),
      (∀ h : H.Elem, W (evalTuple Φ h) = true) ∧ Φ i = q := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ (Φ : Fin n → Hom H K), (∀ h : H.Elem, W (evalTuple Φ h) = true) → ∀ i : Fin n, Φ i ≠ q := by
    intro Φ hΦ i heq
    exact hno ⟨Φ, i, hΦ, heq⟩
  have hle := coord_hitting_contra hH hμ hm0 hmle q n W hno'
  grind

end MultiPlayerParallelRepetition
