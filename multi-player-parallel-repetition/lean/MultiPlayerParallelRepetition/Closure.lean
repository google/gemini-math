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

public import MultiPlayerParallelRepetition.KSystem

/-
  MultiPlayerParallelRepetition.Closure
  Section 3 of the paper (Lemma 3.1): Closure properties of weakly Sidorenko k-systems:
    - Invariance under k-system isomorphism (`weaklySidorenko_of_equiv`)
    - (1) Injective base case (`weaklySidorenko_of_injective`)
    - (2) Products and powers via currying (`KSystem.prod`, `KSystem.pow`,
          `weaklySidorenko_prod`, `weaklySidorenko_pow`)
    - (3) Single-player star gluing via iterated Cauchy-Schwarz
          (`KSystem.star`, `weaklySidorenko_star`)
-/

@[expose] public section

namespace MultiPlayerParallelRepetition

/-! ### Helper combinators for `Equiv` and `finProd` -/

def equivFinPi {n : Nat} {α β : Type} (e : Equiv α β) : Equiv (Fin n → α) (Fin n → β) where
  toFun f i := e.toFun (f i)
  invFun g i := e.invFun (g i)
  left_inv f := funext (fun i => e.left_inv (f i))
  right_inv g := funext (fun i => e.right_inv (g i))

def equivSwapFin {m n : Nat} (α : Type) : Equiv (Fin m → Fin n → α) (Fin n → Fin m → α) where
  toFun f j i := f i j
  invFun g i j := g j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem finProd_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Rat),
    finProd (fun i => finProd (fun j => f i j)) =
      finProd (fun j => finProd (fun i => f i j))
  | 0, n, f => by
    simp only [finProd_zero]
    symm
    exact (finProd_const n 1).trans (rat_one_pow n)
  | m + 1, n, f => by
    simp only [finProd_succ]
    rw [finProd_comm (fun i => f i.succ)]
    rw [← finProd_mul_distrib]

theorem finProd_eq_zero_of_exists {m : Nat} (f : Fin m → Rat) (j : Fin m) (hj : f j = 0) :
    finProd f = 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ ?_ j hj
    · intro h0; simp [finProd_succ, h0]
    · intro j' hj'; simp [finProd_succ, ih (fun t => f t.succ) j' hj']

theorem finProd_if_forall {m : Nat} (P : Fin m → Prop) [∀ i, Decidable (P i)] (f : Fin m → Rat) :
    finProd (fun i => if P i then f i else 0) =
      if (FinEnum.fin m).elems.all (fun i => decide (P i)) then finProd f else 0 := by
  by_cases hall : ∀ i : Fin m, P i
  · have hb : (FinEnum.fin m).elems.all (fun i => decide (P i)) = true := by
      rw [List.all_eq_true]
      intro i _
      exact decide_eq_true (hall i)
    rw [if_pos hb]
    exact finProd_congr (fun i => if_pos (hall i))
  · have hb : ¬ ((FinEnum.fin m).elems.all (fun i => decide (P i)) = true) := by
      intro htrue
      apply hall
      intro i
      exact of_decide_eq_true (List.all_eq_true.mp htrue i ((FinEnum.fin m).complete i))
    rw [if_neg hb]
    have hex : ∃ i : Fin m, ¬ P i := by
      apply Classical.byContradiction
      intro hno
      apply hall
      intro i
      apply Classical.byContradiction
      intro hni
      exact hno ⟨i, hni⟩
    rcases hex with ⟨i₀, hi₀⟩
    exact finProd_eq_zero_of_exists (fun i => if P i then f i else 0) i₀ (if_neg hi₀)

/-! ### Invariance of `WeaklySidorenko` under k-system isomorphism -/

theorem weaklySidorenko_of_equiv {k : Nat} {H₁ H₂ : KSystem k} {w p : Nat}
    (e : KSystemEquiv H₁ H₂) (hH₁ : WeaklySidorenko H₁ w p) :
    WeaklySidorenko H₂ w p := by
  rcases hH₁ with ⟨hw, hp, hmain⟩
  refine ⟨hw, hp, ?_⟩
  intro K μ hμ
  rcases hmain K μ hμ with ⟨ν₁, hν₁, hmin₁, hsid₁⟩
  let eqv : Equiv (Hom H₁ K) (Hom H₂ K) := e.homEquivLeft K
  let ν₂ : Hom H₂ K → Rat := fun q => ν₁ (eqv.invFun q)
  have hν₂ : IsProbDist (homFinEnum H₂ K) ν₂ := by
    letI : DecidableEq (Hom H₂ K) := homDecEq H₂ K
    refine ⟨fun q => hν₁.1 (eqv.invFun q), ?_⟩
    rw [← fsum_equiv eqv (homFinEnum H₁ K) (homFinEnum H₂ K) ν₂]
    have hcongr : ∀ q₁ : Hom H₁ K, ν₂ (eqv.toFun q₁) = ν₁ q₁ := by
      intro q₁; simp [ν₂, eqv.left_inv]
    rw [fsum_congr (homFinEnum H₁ K) hcongr, hν₁.2]
  refine ⟨ν₂, hν₂, ?_, ?_⟩
  · intro m_min hm0 hmle q
    exact hmin₁ m_min hm0 hmle (eqv.invFun q)
  · intro n W
    have h1 := hsid₁ n W
    refine Rat.le_trans h1 ?_
    letI : DecidableEq (Hom H₂ K) := homDecEq H₂ K
    letI : DecidableEq (Fin n → Hom H₂ K) := decEqFinArrow (homDecEq H₂ K)
    let eqvN : Equiv (Fin n → Hom H₁ K) (Fin n → Hom H₂ K) := equivFinPi eqv
    unfold tensorEventProb eventProb
    rw [← fsum_equiv eqvN (FinEnum.finPi (fun _ : Fin n => homFinEnum H₁ K))
          (FinEnum.finPi (fun _ : Fin n => homFinEnum H₂ K))]
    have heqSum : fsum (FinEnum.finPi (fun _ : Fin n => homFinEnum H₁ K))
        (fun Φ => if allInW H₁ W Φ = true then tensorDist ν₁ n Φ else 0) =
      fsum (FinEnum.finPi (fun _ : Fin n => homFinEnum H₁ K))
        (fun Φ => if allInW H₂ W (eqvN.toFun Φ) = true then tensorDist ν₂ n (eqvN.toFun Φ) else 0) := by
      apply fsum_congr
      intro Φ
      have hdist : tensorDist ν₂ n (eqvN.toFun Φ) = tensorDist ν₁ n Φ := by
        unfold tensorDist
        apply finProd_congr
        intro i
        simp [ν₂, eqvN, equivFinPi, eqv.left_inv]
      have hbool : allInW H₁ W Φ = allInW H₂ W (eqvN.toFun Φ) := by
        apply Bool.eq_iff_iff.mpr
        rw [allInW_eq_true_iff, allInW_eq_true_iff]
        constructor
        · intro hall h₂
          have h1' := hall (e.invHom.val h₂)
          have heq : evalTuple (eqvN.toFun Φ) h₂ = evalTuple Φ (e.invHom.val h₂) := rfl
          rwa [heq]
        · intro hall h₁
          have h2' := hall (e.toHom.val h₁)
          have heq : evalTuple (eqvN.toFun Φ) (e.toHom.val h₁) = evalTuple Φ h₁ := by
            funext i
            simp [evalTuple, eqvN, equivFinPi, eqv, KSystemEquiv.homEquivLeft, homComp, e.left_inv]
          rwa [heq] at h2'
      rw [hdist, hbool]
    rw [heqSum]
    exact Rat.le_refl

/-! ### Lemma 3.1(1): Injective base case -/

/-- A k-system is coordinate-injective if every player's coordinate map is injective. -/
def IsCoordInjective {k : Nat} (H : KSystem k) : Prop :=
  ∀ (j : Fin k) (h₁ h₂ : H.Elem), H.coord h₁ j = H.coord h₂ j → h₁ = h₂

theorem weaklySidorenko_of_injective {k : Nat} (H : KSystem k) (hinj : IsCoordInjective H) :
    WeaklySidorenko H H.card H.card := by
  refine ⟨H.card_pos, H.card_pos, ?_⟩
  intro K μ hμ
  letI : DecidableEq H.Elem := H.decEq
  letI : DecidableEq (Hom H K) := homDecEq H K
  let eIdx : Equiv H.Elem (Fin H.card) := H.finElem.toFin
  let eHom : Equiv (Fin H.card → K.Elem) (Hom H K) :=
    { toFun := fun g =>
        ⟨fun h => g (eIdx.toFun h), fun j h₁ h₂ hcoord => by
          have := hinj j h₁ h₂ hcoord
          rw [this]⟩
      invFun := fun φ r => φ.val (eIdx.invFun r)
      left_inv := fun g => funext (fun r => by simp [eIdx.right_inv])
      right_inv := fun φ => homExt (fun h => by simp [eIdx.left_inv]) }
  let ν : Hom H K → Rat := fun φ => finProd (fun r : Fin H.card => μ (eHom.invFun φ r))
  have hν_pos : ∀ q : Hom H K, 0 < ν q := fun q => finProd_pos (fun r => hμ.1 _)
  have hν_sum : fsum (homFinEnum H K) ν = 1 := by
    rw [← fsum_equiv eHom (FinEnum.finPi (fun _ : Fin H.card => K.finElem)) (homFinEnum H K) ν]
    have hcongr : ∀ g : Fin H.card → K.Elem, ν (eHom.toFun g) = finProd (fun r => μ (g r)) := by
      intro g
      dsimp [ν]
      apply finProd_congr
      intro r
      rw [eHom.left_inv]
    rw [fsum_congr _ hcongr, fsum_finPi_prod (fun _ : Fin H.card => K.finElem) (fun _ x => μ x),
      finProd_const, hμ.2, rat_one_pow]
  have hν : IsProbDist (homFinEnum H K) ν := ⟨hν_pos, hν_sum⟩
  refine ⟨ν, hν, ?_, ?_⟩
  · intro m_min hm0 hmle q
    dsimp [ν]
    rw [← finProd_const H.card m_min]
    exact finProd_le_finProd (fun _ => hm0) (fun r => hmle _)
  · intro n W
    letI : DecidableEq (Fin n → Hom H K) := decEqFinArrow (homDecEq H K)
    let eAll : Equiv (Fin H.card → Fin n → K.Elem) (Fin n → Hom H K) :=
      (equivSwapFin K.Elem).trans (equivFinPi eHom)
    unfold tensorEventProb eventProb
    rw [← fsum_equiv eAll
          (FinEnum.finPi (fun _ : Fin H.card => FinEnum.finPi (fun _ : Fin n => K.finElem)))
          (FinEnum.finPi (fun _ : Fin n => homFinEnum H K))]
    have hterm : ∀ X : Fin H.card → Fin n → K.Elem,
        (if allInW H W (eAll.toFun X) = true then tensorDist ν n (eAll.toFun X) else 0) =
          finProd (fun r : Fin H.card => if W (X r) = true then tensorDist μ n (X r) else 0) := by
      intro X
      have hdist : tensorDist ν n (eAll.toFun X) = finProd (fun r : Fin H.card => tensorDist μ n (X r)) := by
        unfold tensorDist
        have hinner : ∀ i : Fin n,
            ν (eAll.toFun X i) = finProd (fun r : Fin H.card => μ (X r i)) := by
          intro i
          dsimp [ν, eAll, Equiv.trans, equivFinPi, equivSwapFin]
          apply finProd_congr
          intro r
          rw [eHom.left_inv]
        rw [finProd_congr hinner, finProd_comm]
      have hiff : (allInW H W (eAll.toFun X) = true) ↔
          ((FinEnum.fin H.card).elems.all (fun r => decide (W (X r) = true)) = true) := by
        rw [allInW_eq_true_iff, List.all_eq_true]
        constructor
        · intro hall r _
          apply decide_eq_true
          have hr := hall (eIdx.invFun r)
          have heq : evalTuple (eAll.toFun X) (eIdx.invFun r) = X r := by
            funext i
            simp [evalTuple, eAll, Equiv.trans, equivFinPi, equivSwapFin, eHom, eIdx.right_inv]
          rwa [heq] at hr
        · intro hall h
          have hr := of_decide_eq_true (hall (eIdx.toFun h) ((FinEnum.fin H.card).complete _))
          have heq : evalTuple (eAll.toFun X) h = X (eIdx.toFun h) := by
            funext i
            simp [evalTuple, eAll, Equiv.trans, equivFinPi, equivSwapFin, eHom]
          rwa [heq]
      rw [finProd_if_forall (fun r => W (X r) = true) (fun r => tensorDist μ n (X r))]
      by_cases hcond : allInW H W (eAll.toFun X) = true
      · rw [if_pos hcond, if_pos (hiff.mp hcond), hdist]
      · rw [if_neg hcond, if_neg (fun h' => hcond (hiff.mpr h'))]
    rw [fsum_congr _ hterm,
      fsum_finPi_prod (fun _ : Fin H.card => FinEnum.finPi (fun _ : Fin n => K.finElem))
        (fun _ x => if W x = true then tensorDist μ n x else 0),
      finProd_const]
    exact Rat.le_refl

/-! ### Lemma 3.1(2): Products and powers via currying -/

namespace KSystem

/-- Cartesian product `H₁ × H₂` of two k-systems. -/
def prod {k : Nat} (H₁ H₂ : KSystem k) : KSystem k where
  Elem := H₁.Elem × H₂.Elem
  decEq := decEqProd H₁.decEq H₂.decEq
  finElem := FinEnum.prod H₁.finElem H₂.finElem
  inh := ⟨(H₁.inh.default, H₂.inh.default)⟩
  Coord j := H₁.Coord j × H₂.Coord j
  decEqCoord j := decEqProd (H₁.decEqCoord j) (H₂.decEqCoord j)
  coord p j := (H₁.coord p.1 j, H₂.coord p.2 j)

theorem prod_card {k : Nat} (H₁ H₂ : KSystem k) :
    (H₁.prod H₂).card = H₁.card * H₂.card :=
  FinEnum.prod_length H₁.finElem H₂.finElem

/-- The `L`-fold power `H^L` of a k-system `H`. -/
def pow {k : Nat} (H : KSystem k) (L : Nat) : KSystem k where
  Elem := Fin L → H.Elem
  decEq := decEqFinArrow H.decEq
  finElem := FinEnum.finPi (fun _ : Fin L => H.finElem)
  inh := ⟨fun _ => H.inh.default⟩
  Coord j := Fin L → H.Coord j
  decEqCoord j := decEqFinArrow (H.decEqCoord j)
  coord u j := fun t => H.coord (u t) j

theorem pow_card {k : Nat} (H : KSystem k) (L : Nat) :
    (H.pow L).card = H.card ^ L :=
  FinEnum.finPi_const_length L H.finElem

/-- The curried k-system `Hom(H, K)` with `j`-th coordinate `φ ↦ (φ(h)_j)_{h ∈ H}`. -/
def homKSystem {k : Nat} (H K : KSystem k) : KSystem k where
  Elem := Hom H K
  decEq := homDecEq H K
  finElem := homFinEnum H K
  inh := homInh H K
  Coord j := H.Elem → K.Coord j
  decEqCoord j := decEqArrow H.finElem (K.decEqCoord j)
  coord φ j := fun h => K.coord (φ.val h) j

end KSystem

/-- Currying bijection `Hom(H₁, Hom(H₂, K)) ≃ Hom(H₁ × H₂, K)`. -/
def homProdCurryEquiv {k : Nat} (H₁ H₂ K : KSystem k) :
    Equiv (Hom H₁ (KSystem.homKSystem H₂ K)) (Hom (H₁.prod H₂) K) where
  toFun Ψ :=
    ⟨fun p => (Ψ.val p.1).val p.2, by
      intro j p q hpq
      have h1 : H₁.coord p.1 j = H₁.coord q.1 j := congrArg Prod.fst hpq
      have h2 : H₂.coord p.2 j = H₂.coord q.2 j := congrArg Prod.snd hpq
      have hΨ : ∀ h₂, K.coord ((Ψ.val p.1).val h₂) j = K.coord ((Ψ.val q.1).val h₂) j :=
        fun h₂ => congrFun (Ψ.property j p.1 q.1 h1) h₂
      exact (hΨ p.2).trans ((Ψ.val q.1).property j p.2 q.2 h2)⟩
  invFun φ :=
    ⟨fun h₁ =>
      ⟨fun h₂ => φ.val (h₁, h₂), fun j h₂ h₂' h2 =>
        φ.property j (h₁, h₂) (h₁, h₂') (Prod.ext rfl h2)⟩,
      by
        intro j h₁ h₁' h1
        funext h₂
        exact φ.property j (h₁, h₂) (h₁', h₂) (Prod.ext h1 rfl)⟩
  left_inv Ψ := homExt (fun h₁ => homExt (fun _ => rfl))
  right_inv φ := homExt (fun p => by cases p; rfl)

theorem weaklySidorenko_prod {k : Nat} {H₁ H₂ : KSystem k} {w₁ p₁ w₂ p₂ : Nat}
    (h₁ : WeaklySidorenko H₁ w₁ p₁) (h₂ : WeaklySidorenko H₂ w₂ p₂) :
    WeaklySidorenko (H₁.prod H₂) (w₁ * w₂) (p₁ * p₂) := by
  rcases h₁ with ⟨hw₁, hp₁, hmain₁⟩
  rcases h₂ with ⟨hw₂, hp₂, hmain₂⟩
  refine ⟨Nat.mul_pos hw₁ hw₂, Nat.mul_pos hp₁ hp₂, ?_⟩
  intro K μ hμ
  -- First apply H₂ to (K, μ) to get λ on K' := Hom(H₂, K).
  rcases hmain₂ K μ hμ with ⟨lam, hlam, hmin₂, hsid₂⟩
  -- Then apply H₁ to (K', λ) to get ρ on Hom(H₁, K').
  let K' := KSystem.homKSystem H₂ K
  rcases hmain₁ K' lam hlam with ⟨rho, hrho, hmin₁, hsid₁⟩
  let eqv := homProdCurryEquiv H₁ H₂ K
  let ν : Hom (H₁.prod H₂) K → Rat := fun q => rho (eqv.invFun q)
  have hν : IsProbDist (homFinEnum (H₁.prod H₂) K) ν := by
    letI : DecidableEq (Hom (H₁.prod H₂) K) := homDecEq (H₁.prod H₂) K
    refine ⟨fun q => hrho.1 (eqv.invFun q), ?_⟩
    rw [← fsum_equiv eqv (homFinEnum H₁ K') (homFinEnum (H₁.prod H₂) K) ν]
    have hcongr : ∀ q₁ : Hom H₁ K', ν (eqv.toFun q₁) = rho q₁ := by
      intro q₁; simp [ν, eqv.left_inv]
    rw [fsum_congr (homFinEnum H₁ K') hcongr, hrho.2]
  refine ⟨ν, hν, ?_, ?_⟩
  · intro m_min hm0 hmle q
    have hlam_min : ∀ x : K'.Elem, m_min ^ p₂ ≤ lam x := hmin₂ m_min hm0 hmle
    have hrho_min := hmin₁ (m_min ^ p₂) (rat_pow_nonneg hm0 p₂) hlam_min (eqv.invFun q)
    rw [← rat_pow_mul, Nat.mul_comm] at hrho_min
    exact hrho_min
  · intro n W
    let W' : (Fin n → K'.Elem) → Bool := allInW H₂ W
    have step1 : (tensorEventProb K.finElem μ n W) ^ w₂ ≤
        tensorEventProb K'.finElem lam n W' := hsid₂ n W
    have step2 : (tensorEventProb K'.finElem lam n W') ^ w₁ ≤
        tensorEventProb (homFinEnum H₁ K') rho n (allInW H₁ W') := hsid₁ n W'
    have hpow : (tensorEventProb K.finElem μ n W) ^ (w₁ * w₂) ≤
        tensorEventProb (homFinEnum H₁ K') rho n (allInW H₁ W') := by
      rw [Nat.mul_comm, rat_pow_mul]
      exact Rat.le_trans
        (rat_pow_le_pow_left (rat_pow_nonneg (tensorEventProb_nonneg (isProbDist_nonneg hμ) n W) w₂) step1 w₁)
        step2
    refine Rat.le_trans hpow ?_
    letI : DecidableEq (Hom (H₁.prod H₂) K) := homDecEq (H₁.prod H₂) K
    letI : DecidableEq (Fin n → Hom (H₁.prod H₂) K) := decEqFinArrow (homDecEq (H₁.prod H₂) K)
    let eqvN : Equiv (Fin n → Hom H₁ K') (Fin n → Hom (H₁.prod H₂) K) := equivFinPi eqv
    unfold tensorEventProb eventProb
    rw [← fsum_equiv eqvN
          (FinEnum.finPi (fun _ : Fin n => homFinEnum H₁ K'))
          (FinEnum.finPi (fun _ : Fin n => homFinEnum (H₁.prod H₂) K))]
    have heqSum : fsum (FinEnum.finPi (fun _ : Fin n => homFinEnum H₁ K'))
        (fun Φ => if allInW H₁ W' Φ = true then tensorDist rho n Φ else 0) =
      fsum (FinEnum.finPi (fun _ : Fin n => homFinEnum H₁ K'))
        (fun Φ => if allInW (H₁.prod H₂) W (eqvN.toFun Φ) = true then tensorDist ν n (eqvN.toFun Φ) else 0) := by
      apply fsum_congr
      intro Φ
      have hdist : tensorDist ν n (eqvN.toFun Φ) = tensorDist rho n Φ := by
        unfold tensorDist
        apply finProd_congr
        intro i
        simp [ν, eqvN, equivFinPi, eqv.left_inv]
      have hbool : allInW H₁ W' Φ = allInW (H₁.prod H₂) W (eqvN.toFun Φ) := by
        apply Bool.eq_iff_iff.mpr
        rw [allInW_eq_true_iff, allInW_eq_true_iff]
        constructor
        · intro hall p
          have hp1 := hall p.1
          exact (allInW_eq_true_iff H₂ W (fun i => (Φ i).val p.1)).mp hp1 p.2
        · intro hall h₁
          exact (allInW_eq_true_iff H₂ W (fun i => (Φ i).val h₁)).mpr (fun h₂ => hall (h₁, h₂))
      rw [hdist, hbool]
    rw [heqSum]
    exact Rat.le_refl

/-- Isomorphism `H × H^L ≃ H^{L+1}`. -/
def prodPowEquiv {k : Nat} (H : KSystem k) (L : Nat) :
    KSystemEquiv (H.prod (H.pow L)) (H.pow (L + 1)) where
  toHom :=
    ⟨fun p => Fin.cases p.1 p.2, by
      intro j p q hpq
      have h1 : H.coord p.1 j = H.coord q.1 j := congrArg Prod.fst hpq
      have h2 : (fun t => H.coord (p.2 t) j) = (fun t => H.coord (q.2 t) j) := congrArg Prod.snd hpq
      funext t
      refine Fin.cases ?_ ?_ t
      · simp [KSystem.pow, h1]
      · intro t'; simp [KSystem.pow, congrFun h2 t']⟩
  invHom :=
    ⟨fun u => (u 0, fun t => u t.succ), by
      intro j u v huv
      exact Prod.ext (congrFun huv 0) (funext (fun t => congrFun huv t.succ))⟩
  left_inv p := by rcases p with ⟨a, b⟩; exact Prod.ext rfl (funext (fun _ => rfl))
  right_inv u := by funext t; refine Fin.cases ?_ ?_ t <;> simp

theorem weaklySidorenko_pow {k : Nat} {H : KSystem k} {w p : Nat}
    (hH : WeaklySidorenko H w p) :
    ∀ L : Nat, WeaklySidorenko (H.pow L) (w ^ L) (p ^ L)
  | 0 => by
    have hinj : IsCoordInjective (H.pow 0) := by
      intro _ u v _
      funext t
      exact Fin.elim0 t
    have h0 := weaklySidorenko_of_injective (H.pow 0) hinj
    have hcard : (H.pow 0).card = 1 := by
      rw [KSystem.pow_card, Nat.pow_zero]
    rw [hcard] at h0
    simpa using h0
  | L + 1 => by
    have ih := weaklySidorenko_pow hH L
    have hprod := weaklySidorenko_prod hH ih
    have heqv := weaklySidorenko_of_equiv (prodPowEquiv H L) hprod
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (w ^ L), Nat.mul_comm (p ^ L)]
    exact heqv

/-! ### Lemma 3.1(3): Single-player star gluing via Cauchy-Schwarz -/

/-- Predicate expressing that `F ⊆ H` is determined by coordinate `r`. -/
def IsCoordDetermined {k : Nat} (H : KSystem k) (r : Fin k) (F : H.Elem → Bool) : Prop :=
  ∀ h₁ h₂ : H.Elem, H.coord h₁ r = H.coord h₂ r → F h₁ = F h₂

namespace KSystem

/-- Single-player star `Star_r(H; F_1, ..., F_L)`:
    center branch `none` and leaf branches `some ℓ` (`ℓ : Fin L`), where leaf `ℓ` is glued
    to the center along coordinate `r` on `F ℓ`. -/
def star {k : Nat} (H : KSystem k) (r : Fin k) {L : Nat} (F : Fin L → H.Elem → Bool) : KSystem k where
  Elem := Option (Fin L) × H.Elem
  decEq := decEqProd (decEqOption inferInstance) H.decEq
  finElem := FinEnum.prod (FinEnum.option (FinEnum.fin L)) H.finElem
  inh := ⟨(none, H.inh.default)⟩
  Coord j := Option (Fin L) × H.Coord j
  decEqCoord j := decEqProd (decEqOption inferInstance) (H.decEqCoord j)
  coord p j :=
    match p.1 with
    | none => (none, H.coord p.2 j)
    | some ℓ =>
      if j = r ∧ F ℓ p.2 = true then (none, H.coord p.2 j) else (some ℓ, H.coord p.2 j)

theorem star_card {k : Nat} (H : KSystem k) (r : Fin k) {L : Nat} (F : Fin L → H.Elem → Bool) :
    (H.star r F).card = (L + 1) * H.card := by
  change (FinEnum.prod (FinEnum.option (FinEnum.fin L)) H.finElem).elems.length = (L + 1) * H.card
  rw [FinEnum.prod_length]
  have hopt : (FinEnum.option (FinEnum.fin L)).elems.length = L + 1 := by
    simp [FinEnum.option, FinEnum.fin_length]
  rw [hopt]
  rfl

end KSystem

/-- The coordinate-`r` gluing interface of a homomorphism `φ : Hom H K` on `F ℓ`,
    valued in `H.Elem → Option (Fin K.card)` via `K.coordRep`. -/
def starIface {k : Nat} {H K : KSystem k} (r : Fin k) (F : H.Elem → Bool) (φ : Hom H K) :
    H.Elem → Option (Fin K.card) :=
  fun h => if F h = true then some (K.coordRep r (φ.val h)) else none

theorem starIface_eq_iff {k : Nat} {H K : KSystem k} (r : Fin k) (F : H.Elem → Bool)
    (φ ψ : Hom H K) :
    starIface r F φ = starIface r F ψ ↔
      ∀ h : H.Elem, F h = true → K.coord (φ.val h) r = K.coord (ψ.val h) r := by
  constructor
  · intro heq h hF
    have hh := congrFun heq h
    simp only [starIface, hF, ↓reduceIte, Option.some.injEq] at hh
    exact (K.coordRep_eq_iff r (φ.val h) (ψ.val h)).mp hh
  · intro hall
    funext h
    dsimp [starIface]
    split
    · next hF => exact congrArg some ((K.coordRep_eq_iff r _ _).mpr (hall h hF))
    · rfl

/-- Star branch tuples compatible along coordinate `r` on each `F ℓ`. -/
abbrev StarTuple {k L : Nat} (H K : KSystem k) (r : Fin k) (F : Fin L → H.Elem → Bool) : Type :=
  { p : Hom H K × (Fin L → Hom H K) // ∀ ℓ : Fin L, starIface r (F ℓ) (p.2 ℓ) = starIface r (F ℓ) p.1 }

def starTupleEquivHom {k L : Nat} (H K : KSystem k) (r : Fin k) (F : Fin L → H.Elem → Bool)
    (hF : ∀ ℓ, IsCoordDetermined H r (F ℓ)) :
    Equiv (StarTuple H K r F) (Hom (H.star r F) K) where
  toFun s :=
    ⟨fun p => match p.1 with | none => s.val.1.val p.2 | some ℓ => (s.val.2 ℓ).val p.2, by
      intro j p q hpq
      rcases p with ⟨b₁, h₁⟩
      rcases q with ⟨b₂, h₂⟩
      cases b₁ with
      | none =>
        cases b₂ with
        | none =>
          have hcoord : H.coord h₁ j = H.coord h₂ j := congrArg Prod.snd hpq
          exact s.val.1.property j h₁ h₂ hcoord
        | some ℓ₂ =>
          dsimp [KSystem.star] at hpq
          split at hpq
          · next hcond =>
            rcases hcond with ⟨rfl, hF₂⟩
            have hcoord : H.coord h₁ j = H.coord h₂ j := congrArg Prod.snd hpq
            have hglue := (starIface_eq_iff j (F ℓ₂) (s.val.2 ℓ₂) s.val.1).mp (s.property ℓ₂) h₂ hF₂
            exact (s.val.1.property j h₁ h₂ hcoord).trans hglue.symm
          · cases congrArg Prod.fst hpq
      | some ℓ₁ =>
        cases b₂ with
        | none =>
          dsimp [KSystem.star] at hpq
          split at hpq
          · next hcond =>
            rcases hcond with ⟨rfl, hF₁⟩
            have hcoord : H.coord h₁ j = H.coord h₂ j := congrArg Prod.snd hpq
            have hglue := (starIface_eq_iff j (F ℓ₁) (s.val.2 ℓ₁) s.val.1).mp (s.property ℓ₁) h₁ hF₁
            exact hglue.trans (s.val.1.property j h₁ h₂ hcoord)
          · cases congrArg Prod.fst hpq
        | some ℓ₂ =>
          dsimp [KSystem.star] at hpq
          split at hpq
          · next hcond₁ =>
            split at hpq
            · next hcond₂ =>
              rcases hcond₁ with ⟨rfl, hF₁⟩
              rcases hcond₂ with ⟨_, hF₂⟩
              have hcoord : H.coord h₁ j = H.coord h₂ j := congrArg Prod.snd hpq
              have hg₁ := (starIface_eq_iff j (F ℓ₁) (s.val.2 ℓ₁) s.val.1).mp (s.property ℓ₁) h₁ hF₁
              have hg₂ := (starIface_eq_iff j (F ℓ₂) (s.val.2 ℓ₂) s.val.1).mp (s.property ℓ₂) h₂ hF₂
              exact hg₁.trans ((s.val.1.property j h₁ h₂ hcoord).trans hg₂.symm)
            · cases congrArg Prod.fst hpq
          · split at hpq
            · cases congrArg Prod.fst hpq
            · have hℓ : ℓ₁ = ℓ₂ := Option.some.inj (congrArg Prod.fst hpq)
              subst hℓ
              have hcoord : H.coord h₁ j = H.coord h₂ j := congrArg Prod.snd hpq
              exact (s.val.2 ℓ₁).property j h₁ h₂ hcoord⟩
  invFun φ :=
    ⟨(⟨fun h => φ.val (none, h), fun j h₁ h₂ hcoord =>
        φ.property j (none, h₁) (none, h₂) (Prod.ext rfl hcoord)⟩,
      fun ℓ => ⟨fun h => φ.val (some ℓ, h), by
        intro j h₁ h₂ hcoord
        apply φ.property j (some ℓ, h₁) (some ℓ, h₂)
        dsimp [KSystem.star]
        by_cases hj : j = r
        · subst hj
          have hFeq : F ℓ h₁ = F ℓ h₂ := hF ℓ h₁ h₂ hcoord
          rw [hFeq]
          split <;> exact Prod.ext rfl hcoord
        · simp [hj, hcoord]⟩),
      by
        intro ℓ
        rw [starIface_eq_iff]
        intro h hFh
        apply φ.property r (some ℓ, h) (none, h)
        simp [KSystem.star, hFh]⟩
  left_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · exact homExt (fun _ => rfl)
    · funext ℓ; exact homExt (fun _ => rfl)
  right_inv φ := by
    apply homExt
    intro p
    rcases p with ⟨b, h⟩
    cases b <;> rfl

/-- One-step Cauchy-Schwarz / conditional Jensen lemma on a finite fibered probability space:
    if `0 ≤ h(x) ≤ 1_{E}(x)` for all `x`, then multiplying by `g(x) := P[E | π = π(x)]`
    satisfies `(∑ μ(x) h(x))^2 ≤ ∑ μ(x) h(x) g(x)`. -/
theorem cauchy_schwarz_fiber_step {α β : Type} [DecidableEq β]
    (hα : FinEnum α) (hβ : FinEnum β) (μ : α → Rat) (hμ : IsProbDist hα μ)
    (π : α → β) (E : α → Bool) (h : α → Rat)
    (hh0 : ∀ x, 0 ≤ h x) (hhE : ∀ x, h x ≤ if E x = true then 1 else 0) :
    let P : β → Rat := fun z => fsum hα (fun x => if π x = z then μ x else 0)
    let B : β → Rat := fun z => fsum hα (fun x => if π x = z ∧ E x = true then μ x else 0)
    (fsum hα (fun x => μ x * h x)) ^ 2 ≤
      fsum hα (fun x => μ x * h x * (B (π x) / P (π x))) := by
  intro P B
  let A : β → Rat := fun z => fsum hα (fun x => if π x = z then μ x * h x else 0)
  have hP_nonneg : ∀ z, 0 ≤ P z := by
    intro z
    apply fsum_nonneg hα
    intro x
    split
    · exact isProbDist_nonneg hμ x
    · exact Rat.le_refl
  have hP_sum : fsum hβ P = 1 := by
    rw [← fsum_fiberwise hα hβ π μ, hμ.2]
  have hA_zero : ∀ z, P z = 0 → A z = 0 := by
    intro z hPz
    have hnone : ∀ x, π x ≠ z := by
      intro x hxz
      have hle : μ x ≤ P z := by
        have h1 := le_fsum_of_nonneg hα x (f := fun y => if π y = z then μ y else 0)
          (fun y => by split; exact isProbDist_nonneg hμ y; exact Rat.le_refl)
        simpa [hxz] using h1
      have hpos := hμ.1 x
      grind
    dsimp [A]
    rw [fsum_congr hα (fun x => if_neg (hnone x)), fsum_zero]
  have hA_nonneg : ∀ z, 0 ≤ A z := by
    intro z
    apply fsum_nonneg hα
    intro x
    split
    · exact Rat.mul_nonneg (isProbDist_nonneg hμ x) (hh0 x)
    · exact Rat.le_refl
  have hA_le_B : ∀ z, A z ≤ B z := by
    intro z
    apply fsum_le_fsum hα
    intro x
    by_cases hxz : π x = z
    · cases hEx : E x with
      | true =>
        simp only [hxz, and_self, ↓reduceIte]
        have hle1 : h x ≤ 1 := by simpa [hEx] using hhE x
        have hμ0 := isProbDist_nonneg hμ x
        have : 0 ≤ μ x * (1 - h x) := Rat.mul_nonneg hμ0 (by grind)
        grind
      | false =>
        simp only [hxz, Bool.false_eq_true, and_false, ↓reduceIte]
        have hle0 : h x ≤ 0 := by simpa [hEx] using hhE x
        have heq0 : h x = 0 := by have := hh0 x; grind
        simp [heq0]
    · simp [hxz]
  have hsum_A : fsum hβ A = fsum hα (fun x => μ x * h x) :=
    (fsum_fiberwise hα hβ π (fun x => μ x * h x)).symm
  have hsum_rhs : fsum hα (fun x => μ x * h x * (B (π x) / P (π x))) =
      fsum hβ (fun z => A z * B z / P z) := by
    rw [fsum_fiberwise hα hβ π (fun x => μ x * h x * (B (π x) / P (π x)))]
    apply fsum_congr hβ
    intro z
    have hinner :
        fsum hα (fun x => if π x = z then μ x * h x * (B (π x) / P (π x)) else 0) =
          fsum hα (fun x => (if π x = z then μ x * h x else 0) * (B z / P z)) := by
      apply fsum_congr hα
      intro x
      by_cases hxz : π x = z
      · simp [hxz]
      · simp [hxz]
    rw [hinner, fsum_mul_right]
    change A z * (B z / P z) = A z * B z / P z
    grind
  have hstep1 : (fsum hα (fun x => μ x * h x)) ^ 2 ≤ fsum hβ (fun z => (A z) ^ 2 / P z) := by
    rw [← hsum_A]
    exact fsum_div_sq_le hβ P A hP_nonneg hP_sum hA_zero
  have hstep2 : fsum hβ (fun z => (A z) ^ 2 / P z) ≤ fsum hβ (fun z => A z * B z / P z) := by
    apply fsum_le_fsum hβ
    intro z
    by_cases hPz : P z = 0
    · simp [hPz, hA_zero z hPz]; grind
    · have hPpos : 0 < P z := by have := hP_nonneg z; grind
      have hnum : (A z) ^ 2 ≤ A z * B z := by
        have : 0 ≤ A z * (B z - A z) := Rat.mul_nonneg (hA_nonneg z) (by have := hA_le_B z; grind)
        grind
      have hdiff : 0 ≤ (A z * B z - (A z) ^ 2) / P z := rat_div_nonneg (by grind) hPpos
      grind
  rw [hsum_rhs]
  exact Rat.le_trans hstep1 hstep2

/-- Iterated Cauchy-Schwarz bound for `L` independent conditional leaves. -/
theorem star_leaves_cauchy_schwarz {α : Type} (hα : FinEnum α) (μ : α → Rat) (hμ : IsProbDist hα μ)
    (E : α → Bool) :
    ∀ {L : Nat} {β : Fin L → Type} [∀ ℓ, DecidableEq (β ℓ)] (_hβ : ∀ ℓ, FinEnum (β ℓ))
      (π : (ℓ : Fin L) → α → β ℓ),
      let g : (ℓ : Fin L) → α → Rat := fun ℓ x =>
        (fsum hα (fun y => if π ℓ y = π ℓ x ∧ E y = true then μ y else 0)) /
          (fsum hα (fun y => if π ℓ y = π ℓ x then μ y else 0))
      (eventProb hα μ E) ^ (2 ^ L) ≤
        fsum hα (fun x => (if E x = true then μ x else 0) * finProd (fun ℓ : Fin L => g ℓ x))
  | 0, _, _, _, _ => by
    dsimp only
    simp only [Nat.pow_zero, finProd_zero]
    unfold eventProb
    have h1 : ∀ x : α, (if E x = true then μ x else 0) * 1 = if E x = true then μ x else 0 := by
      intro x; grind
    rw [fsum_congr hα h1]
    have hpow1 : ∀ q : Rat, q ^ 1 = q := fun q => by simp
    rw [hpow1]
    exact Rat.le_refl
  | L + 1, β, hdecβ, hβ, π => by
    intro g
    let hTail : α → Rat := fun x =>
      if E x = true then finProd (fun ℓ : Fin L => g ℓ.succ x) else 0
    have hg_bounds : ∀ (ℓ : Fin (L + 1)) (x : α), 0 ≤ g ℓ x ∧ g ℓ x ≤ 1 := by
      intro ℓ x
      dsimp [g]
      have hden_pos : 0 < fsum hα (fun y => if π ℓ y = π ℓ x then μ y else 0) := by
        have hle := le_fsum_of_nonneg hα x (f := fun y => if π ℓ y = π ℓ x then μ y else 0)
          (fun y => by split; exact isProbDist_nonneg hμ y; exact Rat.le_refl)
        simp only [↓reduceIte] at hle
        have := hμ.1 x
        grind
      have hnum_nn : 0 ≤ fsum hα (fun y => if π ℓ y = π ℓ x ∧ E y = true then μ y else 0) := by
        apply fsum_nonneg hα
        intro y
        split
        · exact isProbDist_nonneg hμ y
        · exact Rat.le_refl
      have hnum_le_den :
          fsum hα (fun y => if π ℓ y = π ℓ x ∧ E y = true then μ y else 0) ≤
            fsum hα (fun y => if π ℓ y = π ℓ x then μ y else 0) := by
        apply fsum_le_fsum hα
        intro y
        by_cases h1 : π ℓ y = π ℓ x
        · cases h2 : E y <;> simp [h1, isProbDist_nonneg hμ y]
        · simp [h1]
      exact ⟨rat_div_nonneg hnum_nn hden_pos, rat_div_le_one hden_pos hnum_le_den⟩
    have hhTail0 : ∀ x, 0 ≤ hTail x := by
      intro x
      dsimp [hTail]
      split
      · exact finProd_nonneg (fun ℓ => (hg_bounds ℓ.succ x).1)
      · exact Rat.le_refl
    have hhTailE : ∀ x, hTail x ≤ if E x = true then 1 else 0 := by
      intro x
      dsimp [hTail]
      split
      · exact finProd_le_one (fun ℓ => (hg_bounds ℓ.succ x).1) (fun ℓ => (hg_bounds ℓ.succ x).2)
      · exact Rat.le_refl
    have hcs := cauchy_schwarz_fiber_step hα (hβ 0) μ hμ (π 0) E hTail hhTail0 hhTailE
    have ih := star_leaves_cauchy_schwarz hα μ hμ E (fun ℓ : Fin L => hβ ℓ.succ) (fun ℓ => π ℓ.succ)
    have htail_eq :
        fsum hα (fun x => μ x * hTail x) =
          fsum hα (fun x => (if E x = true then μ x else 0) * finProd (fun ℓ : Fin L => g ℓ.succ x)) := by
      apply fsum_congr hα
      intro x
      dsimp [hTail]
      split
      · rfl
      · grind
    have hrhs_eq :
        fsum hα (fun x => μ x * hTail x * g 0 x) =
          fsum hα (fun x => (if E x = true then μ x else 0) * finProd (fun ℓ : Fin (L + 1) => g ℓ x)) := by
      apply fsum_congr hα
      intro x
      dsimp [hTail]
      split
      · grind
      · grind
    have hsq : (eventProb hα μ E) ^ (2 ^ (L + 1)) ≤ (fsum hα (fun x => μ x * hTail x)) ^ 2 := by
      have hexp : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      rw [hexp, rat_pow_mul, htail_eq]
      exact rat_pow_le_pow_left
        (rat_pow_nonneg (eventProb_nonneg (isProbDist_nonneg hμ) E) (2 ^ L)) ih 2
    rw [← hrhs_eq]
    exact Rat.le_trans hsq hcs

theorem weaklySidorenko_star {k L : Nat} {H : KSystem k} {w p : Nat}
    (hH : WeaklySidorenko H w p) (r : Fin k) (F : Fin L → H.Elem → Bool)
    (hF : ∀ ℓ, IsCoordDetermined H r (F ℓ)) :
    WeaklySidorenko (H.star r F) (2 ^ L * w) ((L + 1) * p) := by
  rcases hH with ⟨hw, hp, hmain⟩
  have h2L_pos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  refine ⟨Nat.mul_pos h2L_pos hw, Nat.mul_pos (Nat.succ_pos L) hp, ?_⟩
  intro K μ hμ
  rcases hmain K μ hμ with ⟨ν, hν, hmin, hsid⟩
  letI : DecidableEq H.Elem := H.decEq
  letI : DecidableEq (Hom H K) := homDecEq H K
  letI : DecidableEq (H.Elem → Option (Fin K.card)) :=
    decEqArrow H.finElem (decEqOption inferInstance)
  let hHom := homFinEnum H K
  let hIface : FinEnum (H.Elem → Option (Fin K.card)) :=
    FinEnum.arrow H.finElem (FinEnum.option (FinEnum.fin K.card))
  let fiberMass : Fin L → Hom H K → Rat := fun ℓ φ₀ =>
    fsum hHom (fun ψ => if starIface r (F ℓ) ψ = starIface r (F ℓ) φ₀ then ν ψ else 0)
  have hfiber_pos : ∀ ℓ φ₀, 0 < fiberMass ℓ φ₀ := by
    intro ℓ φ₀
    have hle := le_fsum_of_nonneg hHom φ₀
      (f := fun ψ => if starIface r (F ℓ) ψ = starIface r (F ℓ) φ₀ then ν ψ else 0)
      (fun ψ => by split; exact isProbDist_nonneg hν ψ; exact Rat.le_refl)
    simp only [↓reduceIte] at hle
    have := hν.1 φ₀
    grind
  have hfiber_le_one : ∀ ℓ φ₀, fiberMass ℓ φ₀ ≤ 1 := by
    intro ℓ φ₀
    have hle : fiberMass ℓ φ₀ ≤ fsum hHom ν := by
      apply fsum_le_fsum hHom
      intro ψ
      split
      · exact Rat.le_refl
      · exact isProbDist_nonneg hν ψ
    rwa [hν.2] at hle
  let eqv := starTupleEquivHom H K r F hF
  -- Distribution on `StarTuple`
  let νTup : StarTuple H K r F → Rat := fun s =>
    ν s.val.1 * finProd (fun ℓ : Fin L => ν (s.val.2 ℓ) / fiberMass ℓ s.val.1)
  let νStar : Hom (H.star r F) K → Rat := fun φ => νTup (eqv.invFun φ)
  have hνTup_pos : ∀ s, 0 < νTup s := by
    intro s
    exact Rat.mul_pos (hν.1 s.val.1)
      (finProd_pos (fun ℓ => rat_div_pos (hν.1 (s.val.2 ℓ)) (hfiber_pos ℓ s.val.1)))
  let isCompat : Hom H K × (Fin L → Hom H K) → Prop :=
    fun p => ∀ ℓ : Fin L, starIface r (F ℓ) (p.2 ℓ) = starIface r (F ℓ) p.1
  letI : DecidablePred isCompat := fun p =>
    decidable_of_iff
      ((FinEnum.fin L).elems.all (fun ℓ => decide (starIface r (F ℓ) (p.2 ℓ) = starIface r (F ℓ) p.1)) = true)
      (by
        rw [List.all_eq_true]
        exact ⟨fun h ℓ => of_decide_eq_true (h ℓ ((FinEnum.fin L).complete ℓ)),
               fun h ℓ _ => decide_eq_true (h ℓ)⟩)
  let hTup : FinEnum (StarTuple H K r F) :=
    FinEnum.subtype (FinEnum.prod hHom (FinEnum.finPi (fun _ : Fin L => hHom))) isCompat
  have hνTup_sum : fsum hTup νTup = 1 := by
    rw [fsum_subtype_eq_if (FinEnum.prod hHom (FinEnum.finPi (fun _ : Fin L => hHom))) isCompat
      (fun p => ν p.1 * finProd (fun ℓ : Fin L => ν (p.2 ℓ) / fiberMass ℓ p.1)), fsum_prod]
    have hinner : ∀ φ₀ : Hom H K,
        fsum (FinEnum.finPi (fun _ : Fin L => hHom))
          (fun leaves => if isCompat (φ₀, leaves) then
            ν φ₀ * finProd (fun ℓ : Fin L => ν (leaves ℓ) / fiberMass ℓ φ₀) else 0) = ν φ₀ := by
      intro φ₀
      have hfactor : ∀ leaves : Fin L → Hom H K,
          (if isCompat (φ₀, leaves) then
            ν φ₀ * finProd (fun ℓ : Fin L => ν (leaves ℓ) / fiberMass ℓ φ₀) else 0) =
          ν φ₀ * finProd (fun ℓ : Fin L =>
            if starIface r (F ℓ) (leaves ℓ) = starIface r (F ℓ) φ₀ then
              ν (leaves ℓ) / fiberMass ℓ φ₀ else 0) := by
        intro leaves
        rw [finProd_if_forall (fun ℓ => starIface r (F ℓ) (leaves ℓ) = starIface r (F ℓ) φ₀)]
        have hiff : isCompat (φ₀, leaves) ↔
            (FinEnum.fin L).elems.all (fun ℓ => decide (starIface r (F ℓ) (leaves ℓ) = starIface r (F ℓ) φ₀)) = true := by
          rw [List.all_eq_true]
          exact ⟨fun h ℓ _ => decide_eq_true (h ℓ),
                 fun h ℓ => of_decide_eq_true (h ℓ ((FinEnum.fin L).complete ℓ))⟩
        by_cases hc : isCompat (φ₀, leaves)
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun h' => hc (hiff.mpr h'))]; grind
      rw [fsum_congr _ hfactor, fsum_mul_left,
        fsum_finPi_prod (fun _ : Fin L => hHom)
          (fun ℓ ψ => if starIface r (F ℓ) ψ = starIface r (F ℓ) φ₀ then ν ψ / fiberMass ℓ φ₀ else 0)]
      have heach : ∀ ℓ : Fin L,
          fsum hHom (fun ψ => if starIface r (F ℓ) ψ = starIface r (F ℓ) φ₀ then ν ψ / fiberMass ℓ φ₀ else 0) = 1 := by
        intro ℓ
        have hpull : ∀ ψ : Hom H K,
            (if starIface r (F ℓ) ψ = starIface r (F ℓ) φ₀ then ν ψ / fiberMass ℓ φ₀ else 0) =
              (if starIface r (F ℓ) ψ = starIface r (F ℓ) φ₀ then ν ψ else 0) * (1 / fiberMass ℓ φ₀) := by
          intro ψ
          split <;> grind
        rw [fsum_congr hHom hpull, fsum_mul_right]
        have hpos := hfiber_pos ℓ φ₀
        change fiberMass ℓ φ₀ * (1 / fiberMass ℓ φ₀) = 1
        grind
      rw [finProd_congr heach, finProd_const, rat_one_pow]
      grind
    rw [fsum_congr hHom hinner, hν.2]
  have hνStar : IsProbDist (homFinEnum (H.star r F) K) νStar := by
    letI : DecidableEq (Hom (H.star r F) K) := homDecEq (H.star r F) K
    refine ⟨fun q => hνTup_pos (eqv.invFun q), ?_⟩
    rw [← fsum_equiv eqv hTup (homFinEnum (H.star r F) K) νStar]
    have hcongr : ∀ s, νStar (eqv.toFun s) = νTup s := fun s => by simp [νStar, eqv.left_inv]
    rw [fsum_congr hTup hcongr, hνTup_sum]
  refine ⟨νStar, hνStar, ?_, ?_⟩
  · intro m_min hm0 hmle q
    let s := eqv.invFun q
    have hν0 : m_min ^ p ≤ ν s.val.1 := hmin m_min hm0 hmle s.val.1
    have hνℓ : ∀ ℓ : Fin L, m_min ^ p ≤ ν (s.val.2 ℓ) / fiberMass ℓ s.val.1 := by
      intro ℓ
      have h1 := hmin m_min hm0 hmle (s.val.2 ℓ)
      have hpos := hfiber_pos ℓ s.val.1
      have hle1 := hfiber_le_one ℓ s.val.1
      have hge : ν (s.val.2 ℓ) ≤ ν (s.val.2 ℓ) / fiberMass ℓ s.val.1 := by
        have hmul : ν (s.val.2 ℓ) * fiberMass ℓ s.val.1 ≤ ν (s.val.2 ℓ) := by
          have : 0 ≤ ν (s.val.2 ℓ) * (1 - fiberMass ℓ s.val.1) :=
            Rat.mul_nonneg (isProbDist_nonneg hν _) (by grind)
          grind
        have hdiv : (ν (s.val.2 ℓ) / fiberMass ℓ s.val.1) * fiberMass ℓ s.val.1 = ν (s.val.2 ℓ) := by grind
        by_cases hle : ν (s.val.2 ℓ) ≤ ν (s.val.2 ℓ) / fiberMass ℓ s.val.1
        · exact hle
        · have hm := Rat.mul_lt_mul_of_pos_right (show ν (s.val.2 ℓ) / fiberMass ℓ s.val.1 < ν (s.val.2 ℓ) by grind) hpos
          grind
      exact Rat.le_trans h1 hge
    have hprod_ge : (m_min ^ p) ^ L ≤ finProd (fun ℓ : Fin L => ν (s.val.2 ℓ) / fiberMass ℓ s.val.1) := by
      rw [← finProd_const L (m_min ^ p)]
      exact finProd_le_finProd (fun _ => rat_pow_nonneg hm0 p) hνℓ
    have hmp_nn : 0 ≤ m_min ^ p := rat_pow_nonneg hm0 p
    have hmpL_nn : 0 ≤ (m_min ^ p) ^ L := rat_pow_nonneg hmp_nn L
    have hcomb : m_min ^ p * (m_min ^ p) ^ L ≤ νTup s := by
      dsimp [νTup]
      have h1 : m_min ^ p * (m_min ^ p) ^ L ≤ ν s.val.1 * (m_min ^ p) ^ L := by
        have : 0 ≤ (ν s.val.1 - m_min ^ p) * (m_min ^ p) ^ L := Rat.mul_nonneg (by grind) hmpL_nn
        grind
      have h2 : ν s.val.1 * (m_min ^ p) ^ L ≤
          ν s.val.1 * finProd (fun ℓ : Fin L => ν (s.val.2 ℓ) / fiberMass ℓ s.val.1) := by
        have : 0 ≤ ν s.val.1 * (finProd (fun ℓ : Fin L => ν (s.val.2 ℓ) / fiberMass ℓ s.val.1) - (m_min ^ p) ^ L) :=
          Rat.mul_nonneg (isProbDist_nonneg hν _) (by grind)
        grind
      exact Rat.le_trans h1 h2
    have hexp : m_min ^ ((L + 1) * p) = m_min ^ p * (m_min ^ p) ^ L := by
      rw [Nat.add_mul, Nat.one_mul, rat_pow_add, rat_pow_mul, rat_pow_comm m_min L p]
      grind
    rw [hexp]
    exact hcomb
  · intro n W
    -- Step 1: apply H's Sidorenko bound and raise to power 2^L.
    have hH_sid := hsid n W
    have hstep1 : (tensorEventProb K.finElem μ n W) ^ (2 ^ L * w) ≤
        (tensorEventProb hHom ν n (allInW H W)) ^ (2 ^ L) := by
      rw [Nat.mul_comm, rat_pow_mul]
      exact rat_pow_le_pow_left
        (rat_pow_nonneg (tensorEventProb_nonneg (isProbDist_nonneg hμ) n W) w) hH_sid (2 ^ L)
    -- Step 2: apply `star_leaves_cauchy_schwarz` to `ν^{⊗n}` on `Fin n → Hom H K`.
    let hHomN := FinEnum.finPi (fun _ : Fin n => hHom)
    let hIfaceN : FinEnum (Fin n → H.Elem → Option (Fin K.card)) :=
      FinEnum.finPi (fun _ : Fin n => hIface)
    letI : DecidableEq (Fin n → H.Elem → Option (Fin K.card)) :=
      decEqFinArrow (decEqArrow H.finElem (decEqOption inferInstance))
    let π : Fin L → (Fin n → Hom H K) → (Fin n → H.Elem → Option (Fin K.card)) :=
      fun ℓ Φ i => starIface r (F ℓ) (Φ i)
    have hcs := star_leaves_cauchy_schwarz hHomN (tensorDist ν n) (isProbDist_tensorDist hν n)
      (allInW H W) (fun _ : Fin L => hIfaceN) π
    refine Rat.le_trans hstep1 (Rat.le_trans hcs ?_)
    -- Step 3: show the RHS of `hcs` equals `tensorEventProb (homFinEnum (H.star r F) K) νStar n (allInW (H.star r F) W)`.
    letI : DecidableEq (Hom (H.star r F) K) := homDecEq (H.star r F) K
    letI : DecidableEq (Fin n → Hom (H.star r F) K) := decEqFinArrow (homDecEq (H.star r F) K)
    let isCompatN : (Fin n → Hom H K) × (Fin L → Fin n → Hom H K) → Prop :=
      fun p => ∀ ℓ : Fin L, π ℓ (p.2 ℓ) = π ℓ p.1
    letI : DecidablePred isCompatN := fun p =>
      decidable_of_iff
        ((FinEnum.fin L).elems.all (fun ℓ => decide (π ℓ (p.2 ℓ) = π ℓ p.1)) = true)
        (by
          rw [List.all_eq_true]
          exact ⟨fun h ℓ => of_decide_eq_true (h ℓ ((FinEnum.fin L).complete ℓ)),
                 fun h ℓ _ => decide_eq_true (h ℓ)⟩)
    let eStarN : Equiv { p : (Fin n → Hom H K) × (Fin L → Fin n → Hom H K) // isCompatN p }
        (Fin n → Hom (H.star r F) K) :=
      { toFun := fun s i =>
          eqv.toFun ⟨(s.val.1 i, fun ℓ => s.val.2 ℓ i), fun ℓ => congrFun (s.property ℓ) i⟩
        invFun := fun Φ =>
          ⟨(fun i => (eqv.invFun (Φ i)).val.1, fun ℓ i => (eqv.invFun (Φ i)).val.2 ℓ),
            fun ℓ => funext (fun i => (eqv.invFun (Φ i)).property ℓ)⟩
        left_inv := fun s => by
          apply Subtype.ext
          apply Prod.ext
          · funext i
            have := congrArg (fun x => x.val.1) (eqv.left_inv ⟨(s.val.1 i, fun ℓ => s.val.2 ℓ i), fun ℓ => congrFun (s.property ℓ) i⟩)
            exact this
          · funext ℓ i
            have := congrArg (fun x => x.val.2 ℓ) (eqv.left_inv ⟨(s.val.1 i, fun ℓ => s.val.2 ℓ i), fun ℓ => congrFun (s.property ℓ) i⟩)
            exact this
        right_inv := fun Φ => funext (fun i => by simpa using eqv.right_inv (Φ i)) }
    let hTupN := FinEnum.subtype (FinEnum.prod hHomN (FinEnum.finPi (fun _ : Fin L => hHomN))) isCompatN
    let fPair : (Fin n → Hom H K) × (Fin L → Fin n → Hom H K) → Rat := fun p =>
      if hcomp : isCompatN p then
        if allInW (H.star r F) W (eStarN.toFun ⟨p, hcomp⟩) = true then
          tensorDist νStar n (eStarN.toFun ⟨p, hcomp⟩)
        else 0
      else 0
    unfold tensorEventProb eventProb
    rw [← fsum_equiv eStarN hTupN (FinEnum.finPi (fun _ : Fin n => homFinEnum (H.star r F) K))]
    have hfPair_eq : ∀ s : { p : (Fin n → Hom H K) × (Fin L → Fin n → Hom H K) // isCompatN p },
        (if allInW (H.star r F) W (eStarN.toFun s) = true then tensorDist νStar n (eStarN.toFun s) else 0) =
          fPair s.val := by
      intro s
      dsimp [fPair]
      rw [dif_pos s.property]
    rw [fsum_congr hTupN hfPair_eq, fsum_subtype_eq_if, fsum_prod]
    have hmain_eq :
        fsum hHomN (fun Φ₀ => (if allInW H W Φ₀ = true then tensorDist ν n Φ₀ else 0) *
          finProd (fun ℓ : Fin L =>
            fsum hHomN (fun y => if π ℓ y = π ℓ Φ₀ ∧ allInW H W y = true then tensorDist ν n y else 0) /
              fsum hHomN (fun y => if π ℓ y = π ℓ Φ₀ then tensorDist ν n y else 0))) =
        fsum hHomN (fun Φ₀ => fsum (FinEnum.finPi (fun _ : Fin L => hHomN))
          (fun leaves => if isCompatN (Φ₀, leaves) then fPair (Φ₀, leaves) else 0)) := by
      apply fsum_congr hHomN
      intro Φ₀
      -- Helper: fiber mass over `n` coordinates factors as product of single-coordinate fiber masses.
      have hfiberN : ∀ ℓ : Fin L,
          fsum hHomN (fun ψ => if π ℓ ψ = π ℓ Φ₀ then tensorDist ν n ψ else 0) =
            finProd (fun i : Fin n => fiberMass ℓ (Φ₀ i)) := by
        intro ℓ
        have hterm : ∀ ψ : Fin n → Hom H K,
            (if π ℓ ψ = π ℓ Φ₀ then tensorDist ν n ψ else 0) =
              finProd (fun i : Fin n => if starIface r (F ℓ) (ψ i) = starIface r (F ℓ) (Φ₀ i) then ν (ψ i) else 0) := by
          intro ψ
          rw [finProd_if_forall (fun i => starIface r (F ℓ) (ψ i) = starIface r (F ℓ) (Φ₀ i))]
          have hiff : π ℓ ψ = π ℓ Φ₀ ↔
              (FinEnum.fin n).elems.all (fun i => decide (starIface r (F ℓ) (ψ i) = starIface r (F ℓ) (Φ₀ i))) = true := by
            rw [List.all_eq_true]
            exact ⟨fun h i _ => decide_eq_true (congrFun h i),
                   fun h => funext (fun i => of_decide_eq_true (h i ((FinEnum.fin n).complete i)))⟩
          by_cases hc : π ℓ ψ = π ℓ Φ₀
          · rw [if_pos hc, if_pos (hiff.mp hc)]; rfl
          · rw [if_neg hc, if_neg (fun h' => hc (hiff.mpr h'))]
        rw [fsum_congr hHomN hterm]
        exact fsum_finPi_prod (fun _ : Fin n => hHom)
          (fun i ψ => if starIface r (F ℓ) ψ = starIface r (F ℓ) (Φ₀ i) then ν ψ else 0)
      -- Rewrite each inner summand in `fsum_prod`
      have hinner : ∀ leaves : Fin L → Fin n → Hom H K,
          (if isCompatN (Φ₀, leaves) then fPair (Φ₀, leaves) else 0) =
          (if allInW H W Φ₀ = true then tensorDist ν n Φ₀ else 0) *
            finProd (fun ℓ : Fin L =>
              if π ℓ (leaves ℓ) = π ℓ Φ₀ ∧ allInW H W (leaves ℓ) = true then
                tensorDist ν n (leaves ℓ) / (fsum hHomN (fun ψ => if π ℓ ψ = π ℓ Φ₀ then tensorDist ν n ψ else 0))
              else 0) := by
        intro leaves
        by_cases hcomp : isCompatN (Φ₀, leaves)
        · rw [if_pos hcomp]
          dsimp [fPair]
          rw [dif_pos hcomp]
          have hall_iff : allInW (H.star r F) W (eStarN.toFun ⟨(Φ₀, leaves), hcomp⟩) = true ↔
              (allInW H W Φ₀ = true ∧ ∀ ℓ : Fin L, allInW H W (leaves ℓ) = true) := by
            rw [allInW_eq_true_iff, allInW_eq_true_iff]
            constructor
            · intro hall
              refine ⟨fun h => hall (none, h), fun ℓ => ?_⟩
              rw [allInW_eq_true_iff]
              intro h
              exact hall (some ℓ, h)
            · rintro ⟨h0, hL⟩ ⟨b, h⟩
              cases b with
              | none => exact h0 h
              | some ℓ =>
                have hℓ := hL ℓ
                rw [allInW_eq_true_iff] at hℓ
                exact hℓ h
          have hdist : tensorDist νStar n (eStarN.toFun ⟨(Φ₀, leaves), hcomp⟩) =
              tensorDist ν n Φ₀ *
                finProd (fun ℓ : Fin L =>
                  tensorDist ν n (leaves ℓ) / (fsum hHomN (fun ψ => if π ℓ ψ = π ℓ Φ₀ then tensorDist ν n ψ else 0))) := by
            have heach : ∀ i : Fin n,
                νStar (eStarN.toFun ⟨(Φ₀, leaves), hcomp⟩ i) =
                  ν (Φ₀ i) * finProd (fun ℓ : Fin L => ν (leaves ℓ i) / fiberMass ℓ (Φ₀ i)) := by
              intro i
              dsimp [νStar, eStarN, νTup]
              rw [eqv.left_inv]
            calc
              tensorDist νStar n (eStarN.toFun ⟨(Φ₀, leaves), hcomp⟩)
                  = finProd (fun i : Fin n => ν (Φ₀ i) * finProd (fun ℓ : Fin L => ν (leaves ℓ i) / fiberMass ℓ (Φ₀ i))) :=
                    finProd_congr heach
              _ = tensorDist ν n Φ₀ * finProd (fun i : Fin n => finProd (fun ℓ : Fin L => ν (leaves ℓ i) / fiberMass ℓ (Φ₀ i))) :=
                    finProd_mul_distrib _ _
              _ = tensorDist ν n Φ₀ * finProd (fun ℓ : Fin L => finProd (fun i : Fin n => ν (leaves ℓ i) / fiberMass ℓ (Φ₀ i))) := by
                    rw [finProd_comm]
              _ = tensorDist ν n Φ₀ * finProd (fun ℓ : Fin L =>
                    tensorDist ν n (leaves ℓ) / (fsum hHomN (fun ψ => if π ℓ ψ = π ℓ Φ₀ then tensorDist ν n ψ else 0))) := by
                    congr 1
                    apply finProd_congr
                    intro ℓ
                    rw [hfiberN ℓ, finProd_div_distrib]
                    rfl
          by_cases hW0 : allInW H W Φ₀ = true
          · by_cases hWL : ∀ ℓ : Fin L, allInW H W (leaves ℓ) = true
            · rw [if_pos (hall_iff.mpr ⟨hW0, hWL⟩), if_pos hW0, hdist]
              congr 1
              apply finProd_congr
              intro ℓ
              rw [if_pos ⟨hcomp ℓ, hWL ℓ⟩]
            · rw [if_neg (fun h => hWL (hall_iff.mp h).2), if_pos hW0]
              have hex : ∃ ℓ : Fin L, ¬ (allInW H W (leaves ℓ) = true) := by
                apply Classical.byContradiction
                intro hno; apply hWL; intro ℓ
                apply Classical.byContradiction; intro hni; exact hno ⟨ℓ, hni⟩
              rcases hex with ⟨ℓ₀, hℓ₀⟩
              have hz : finProd (fun ℓ : Fin L =>
                  if π ℓ (leaves ℓ) = π ℓ Φ₀ ∧ allInW H W (leaves ℓ) = true then
                    tensorDist ν n (leaves ℓ) / fsum hHomN (fun ψ => if π ℓ ψ = π ℓ Φ₀ then tensorDist ν n ψ else 0)
                  else 0) = 0 :=
                finProd_eq_zero_of_exists _ ℓ₀ (if_neg (fun h => hℓ₀ h.2))
              rw [hz]; grind
          · rw [if_neg (fun h => hW0 (hall_iff.mp h).1), if_neg hW0]; grind
        · rw [if_neg hcomp]
          have hex : ∃ ℓ : Fin L, π ℓ (leaves ℓ) ≠ π ℓ Φ₀ := by
            apply Classical.byContradiction
            intro hno; apply hcomp; intro ℓ
            apply Classical.byContradiction; intro hne; exact hno ⟨ℓ, hne⟩
          rcases hex with ⟨ℓ₀, hℓ₀⟩
          have hz : finProd (fun ℓ : Fin L =>
              if π ℓ (leaves ℓ) = π ℓ Φ₀ ∧ allInW H W (leaves ℓ) = true then
                tensorDist ν n (leaves ℓ) / fsum hHomN (fun ψ => if π ℓ ψ = π ℓ Φ₀ then tensorDist ν n ψ else 0)
              else 0) = 0 :=
            finProd_eq_zero_of_exists _ ℓ₀ (if_neg (fun h => hℓ₀ h.1))
          rw [hz]; grind
      symm
      rw [fsum_congr _ hinner, fsum_mul_left,
        fsum_finPi_prod (fun _ : Fin L => hHomN)
          (fun ℓ ψ => if π ℓ ψ = π ℓ Φ₀ ∧ allInW H W ψ = true then
            tensorDist ν n ψ / fsum hHomN (fun ψ' => if π ℓ ψ' = π ℓ Φ₀ then tensorDist ν n ψ' else 0)
          else 0)]
      congr 1
      apply finProd_congr
      intro ℓ
      have hdiv_pull : ∀ ψ : Fin n → Hom H K,
          (if π ℓ ψ = π ℓ Φ₀ ∧ allInW H W ψ = true then
            tensorDist ν n ψ / fsum hHomN (fun ψ' => if π ℓ ψ' = π ℓ Φ₀ then tensorDist ν n ψ' else 0)
          else 0) =
          (if π ℓ ψ = π ℓ Φ₀ ∧ allInW H W ψ = true then tensorDist ν n ψ else 0) *
            (1 / fsum hHomN (fun ψ' => if π ℓ ψ' = π ℓ Φ₀ then tensorDist ν n ψ' else 0)) := by
        intro ψ
        split <;> grind
      rw [fsum_congr hHomN hdiv_pull, fsum_mul_right]
      grind
    rw [hmain_eq]
    exact Rat.le_refl

end MultiPlayerParallelRepetition
