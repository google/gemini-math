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

public import ExponentialPsdRankLifting.Gadget
public import ExponentialPsdRankLifting.Helstrom

/-!
# Non-Expanding Helstrom–Fourier–Gram Decomposition (Definition 4.3, Lemma 4.6, Proposition 4.4)

We define the matrix Fourier transform `matHat` and the **unshifted** weighted Fourier Gram
matrix `weightedGram m H := ∑_p λ^{|p|} Ĥ(p) Ĥ(p)ᵀ` with fixed weight `λ := √(q/2)`.
Using the sign flip `z₀` on the `P₁`-branch together with `centered_spectral_decoupling`
and `helstrom_frobenius`, the one-coordinate split (`one_coord_split`, Lemma 4.6) is
**strictly non-expanding** in the quadratic Frobenius potential `Φ_t = 𝔼[‖𝒞(H_u)‖_F²]`.
Structural induction on `n` gives the `n`-coordinate decomposition (`n_coord_decomp`,
Proposition 4.4) over the recursive block-index type `BlockIdx m ρ n`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ExponentialPsdRankLifting

section ConsHelpers

/-- Splitting a sum over `Cube (t + 1)` into the head bit `Bool` and tail `Cube t`. -/
lemma sum_cube_succ {t : ℕ} {α : Type*} [AddCommMonoid α] (F : Cube (t + 1) → α) :
    ∑ z : Cube (t + 1), F z = ∑ z0 : Bool, ∑ z' : Cube t, F (Fin.cons z0 z') := by
  rw [← Fintype.sum_prod_type']
  let e : Bool × Cube t ≃ Cube (t + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun z => (z 0, Fin.tail z)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun z => Fin.cons_self_tail z }
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

lemma cubeExp_succ {t : ℕ} (F : Cube (t + 1) → ℝ) :
    cubeExp F = (1 / 2 : ℝ) * ∑ z0 : Bool, cubeExp (fun z' : Cube t => F (Fin.cons z0 z')) := by
  unfold cubeExp
  rw [sum_cube_succ, pow_succ']
  simp_rw [← Finset.mul_sum]
  ring

lemma chi_cons {t : ℕ} (α z0 : Bool) (p' z' : Cube t) :
    chi (Fin.cons α p') (Fin.cons z0 z') = (if α then bsign z0 else 1) * chi p' z' := by
  unfold chi
  rw [Fin.prod_univ_succ]
  simp

lemma weight_cons {t : ℕ} (a : Bool) (p' : Cube t) :
    weight (Fin.cons a p') = (if a then 1 else 0) + weight p' := by
  unfold weight
  have h1 : ∀ s : Cube (t + 1),
      (Finset.univ.filter (fun i : Fin (t + 1) => s i = true)).card =
        ∑ i : Fin (t + 1), if s i = true then 1 else 0 := fun s => by simp
  have h2 : ∀ s : Cube t,
      (Finset.univ.filter (fun i : Fin t => s i = true)).card =
        ∑ i : Fin t, if s i = true then 1 else 0 := fun s => by simp
  rw [h1, h2, Fin.sum_univ_succ]
  simp

end ConsHelpers

section MatrixFourier

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- Entrywise Fourier–Walsh transform `Ĥ(p)` of a matrix-valued function `H : Cube t → Matrix ι ρ ℝ`. -/
noncomputable def matHat {t : ℕ} (H : Cube t → Matrix ι ρ ℝ) (p : Cube t) : Matrix ι ρ ℝ :=
  fun i j => fhat (fun z => H z i j) p

omit [Fintype ρ] in
lemma matHat_mul_left {t : ℕ} {κ : Type*} [Fintype κ]
    (P : Matrix κ ι ℝ) (H : Cube t → Matrix ι ρ ℝ) (p : Cube t) :
    matHat (fun z => P * H z) p = P * matHat H p := by
  ext a j
  simp only [matHat, Matrix.mul_apply, fhat, cubeExp]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have h1 : ∑ z : Cube t, P a i * H z i j * chi p z =
      P a i * ∑ z : Cube t, H z i j * chi p z := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
  rw [h1]; ring

omit [Fintype ι] [Fintype ρ] in
/-- Multiplying `H(z)` by the head sign `bsign (z 0)` swaps even and odd Fourier modes in the
head coordinate: `matHat (fun z => bsign (z 0) • H z) (cons α p') = matHat H (cons (!α) p')`. -/
lemma matHat_sign_head {t : ℕ} (H : Cube (t + 1) → Matrix ι ρ ℝ) (α : Bool) (p' : Cube t) :
    matHat (fun z => bsign (z 0) • H z) (Fin.cons α p') = matHat H (Fin.cons (!α) p') := by
  ext i j
  unfold matHat fhat
  rw [cubeExp_succ, cubeExp_succ]
  congr 1
  apply Finset.sum_congr rfl; intro z0 _
  congr 1; ext z'
  simp only [Matrix.smul_apply, smul_eq_mul, Fin.cons_zero, chi_cons]
  cases α
  · simp; ring
  · have hz := bsign_mul_self z0
    simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true, one_mul]
    calc
      bsign z0 * H (Fin.cons z0 z') i j * (bsign z0 * chi p' z')
          = (bsign z0 * bsign z0) * (H (Fin.cons z0 z') i j * chi p' z') := by ring
      _ = H (Fin.cons z0 z') i j * chi p' z' := by rw [hz, one_mul]

/-- **Definition 4.3 (Weighted Fourier Gram Matrix):**
`𝒞(H) := ∑_{p ∈ F₂^t} λ^{|p|} Ĥ(p) Ĥ(p)ᵀ` with fixed `λ = gadgetLambda m = √(q/2)`. -/
noncomputable def weightedGram {t : ℕ} (m : ℕ)
    (H : Cube t → Matrix ι ρ ℝ) : Matrix ι ι ℝ :=
  ∑ p : Cube t, (gadgetLambda m ^ weight p) • (matHat H p * (matHat H p)ᵀ)

lemma weightedGram_posSemidef {t : ℕ} (m : ℕ) (H : Cube t → Matrix ι ρ ℝ) :
    (weightedGram m H).PosSemidef := by
  unfold weightedGram
  refine posSemidef_finset_sum Finset.univ _ fun p _ => ?_
  have hterm : (matHat H p * (matHat H p)ᵀ).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (matHat H p)
    rwa [conjTranspose_eq_transpose_real] at h
  exact hterm.smul (pow_nonneg (gadgetLambda_pos m).le _)

lemma weightedGram_mul_left {t : ℕ} {κ : Type*} [Fintype κ]
    (m : ℕ) (P : Matrix κ ι ℝ) (H : Cube t → Matrix ι ρ ℝ) :
    weightedGram m (fun z => P * H z) = P * weightedGram m H * Pᵀ := by
  unfold weightedGram
  simp_rw [matHat_mul_left, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end MatrixFourier

section OneCoordSplit

variable {m t : ℕ} {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- Gated stacked matrix `[H^{gate}(z; y)]_w := (2 / √q) 1_{g(w,y) = z₀} H_w(z')` (Lemma 4.6). -/
noncomputable def gatedMat (H : GadgetDom m → Cube t → Matrix ι ρ ℝ)
    (y : GadgetDom m) (z : Cube (t + 1)) : Matrix (GadgetDom m × ι) ρ ℝ :=
  fun p j => if gadgetBool p.1 y = z 0 then
    (2 / Real.sqrt (qReal m)) * H p.1 (Fin.tail z) p.2 j else 0

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
/-- Fourier coefficient of `gatedMat`: `[Ĥ^{gate}(cons α p'; y)]_w = q^{-1/2} g(w,y)^α Ĥ_w(p')`. -/
lemma matHat_gatedMat (H : GadgetDom m → Cube t → Matrix ι ρ ℝ)
    (y : GadgetDom m) (α : Bool) (p' : Cube t) :
    matHat (gatedMat H y) (Fin.cons α p') =
      fun p j => (Real.sqrt (qReal m))⁻¹ *
        (if α then gadget p.1 y else 1) * matHat (H p.1) p' p.2 j := by
  ext ⟨w, i⟩ j
  unfold matHat fhat
  rw [cubeExp_succ]
  have hbool : ∀ z0 : Bool,
      cubeExp (fun z' : Cube t =>
        gatedMat H y (Fin.cons z0 z') (w, i) j * chi (Fin.cons α p') (Fin.cons z0 z')) =
      if gadgetBool w y = z0 then
        (2 / Real.sqrt (qReal m)) * (if α then bsign z0 else 1) *
          cubeExp (fun z' : Cube t => H w z' i j * chi p' z')
      else 0 := by
    intro z0
    by_cases hgz : gadgetBool w y = z0
    · simp only [hgz, ↓reduceIte]
      have hfn : (fun z' : Cube t =>
          gatedMat H y (Fin.cons z0 z') (w, i) j * chi (Fin.cons α p') (Fin.cons z0 z')) =
          fun z' => ((2 / Real.sqrt (qReal m)) * (if α then bsign z0 else 1)) *
            (H w z' i j * chi p' z') := by
        ext z'
        simp only [gatedMat, Fin.cons_zero, Fin.tail_cons, hgz, ↓reduceIte, chi_cons]
        ring
      rw [hfn, cubeExp_smul]
    · simp only [hgz, ↓reduceIte]
      have hfn : (fun z' : Cube t =>
          gatedMat H y (Fin.cons z0 z') (w, i) j * chi (Fin.cons α p') (Fin.cons z0 z')) =
          fun _ => 0 := by
        ext z'; simp [gatedMat, hgz]
      rw [hfn, cubeExp_const]
  simp_rw [hbool]
  have hsum : ∑ z0 : Bool,
      (if gadgetBool w y = z0 then
        (2 / Real.sqrt (qReal m)) * (if α then bsign z0 else 1) *
          cubeExp (fun z' : Cube t => H w z' i j * chi p' z')
      else 0) =
      (2 / Real.sqrt (qReal m)) * (if α then gadget w y else 1) *
        cubeExp (fun z' : Cube t => H w z' i j * chi p' z') := by
    rw [Finset.sum_ite_eq]; simp [gadget]
  rw [hsum]
  ring

/-- Helper matrix `Y_w : Matrix ι (Cube t × ρ) ℝ` whose Gram matrix is `weightedGram m (H w)`. -/
noncomputable def weightedMat (H : GadgetDom m → Cube t → Matrix ι ρ ℝ)
    (w : GadgetDom m) : Matrix ι (Cube t × ρ) ℝ :=
  fun i pj => Real.sqrt (gadgetLambda m ^ weight pj.1) * matHat (H w) pj.1 i pj.2

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
lemma weightedMat_gram (H : GadgetDom m → Cube t → Matrix ι ρ ℝ) (w : GadgetDom m) :
    weightedMat H w * (weightedMat H w)ᵀ = weightedGram m (H w) := by
  ext i₁ i₂
  simp only [weightedMat, weightedGram, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro p' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hsq : Real.sqrt (gadgetLambda m ^ weight p') * Real.sqrt (gadgetLambda m ^ weight p') =
      gadgetLambda m ^ weight p' :=
    Real.mul_self_sqrt (pow_nonneg (gadgetLambda_pos m).le _)
  calc
    Real.sqrt (gadgetLambda m ^ weight p') * matHat (H w) p' i₁ j *
        (Real.sqrt (gadgetLambda m ^ weight p') * matHat (H w) p' i₂ j)
        = (Real.sqrt (gadgetLambda m ^ weight p') * Real.sqrt (gadgetLambda m ^ weight p')) *
            (matHat (H w) p' i₁ j * matHat (H w) p' i₂ j) := by ring
    _ = _ := by rw [hsq]

omit [DecidableEq ρ] in
/-- **Lemma 4.6 (One-Coordinate Helstrom–Fourier Split, exact non-expansion).** -/
lemma one_coord_split (H : GadgetDom m → Cube t → Matrix ι ρ ℝ) :
    ∃ H' : Bool → GadgetDom m → Cube (t + 1) → Matrix (GadgetDom m × ι) ρ ℝ,
      (∀ y z,
        (1 / 2 : ℝ) • ((H' false y z)ᵀ * H' false y z + (H' true y z)ᵀ * H' true y z) =
          (2 / qReal m) • ∑ w ∈ Finset.univ.filter (fun w => gadgetBool w y = z 0),
            (H w (Fin.tail z))ᵀ * H w (Fin.tail z)) ∧
      (qReal m)⁻¹ * ∑ y : GadgetDom m,
          (1 / 2 : ℝ) * (frobSq (weightedGram m (H' false y)) +
            frobSq (weightedGram m (H' true y))) ≤
        (qReal m)⁻¹ * ∑ w : GadgetDom m, frobSq (weightedGram m (H w)) := by
  have hq : 0 < qReal m := qReal_pos m
  have hq_ne : qReal m ≠ 0 := hq.ne'
  have hlam : 1 ≤ gadgetLambda m := gadgetLambda_ge_one m
  have hlam0 : 0 ≤ gadgetLambda m := (gadgetLambda_pos m).le
  let Y := weightedMat H
  let B0 : Matrix (GadgetDom m × ι) (GadgetDom m × ι) ℝ :=
    fun p₁ p₂ => (qReal m)⁻¹ * (Y p₁.1 * (Y p₂.1)ᵀ) p₁.2 p₂.2
  let B1 : GadgetDom m → Matrix (GadgetDom m × ι) (GadgetDom m × ι) ℝ :=
    fun y p₁ p₂ => gadget p₁.1 y * gadget p₂.1 y * B0 p₁ p₂
  have hB0P : B0.PosSemidef := by
    let Yst : Matrix (GadgetDom m × ι) (Cube t × ρ) ℝ := fun p pj => Y p.1 p.2 pj
    have hEq : B0 = (qReal m)⁻¹ • (Yst * Ystᵀ) := by
      ext p₁ p₂
      simp only [B0, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      rfl
    rw [hEq]
    have h := Matrix.posSemidef_self_mul_conjTranspose Yst
    rw [conjTranspose_eq_transpose_real] at h
    exact h.smul (inv_nonneg.mpr hq.le)
  have hB1P : ∀ y, (B1 y).PosSemidef := fun y => by
    let Yst : Matrix (GadgetDom m × ι) (Cube t × ρ) ℝ := fun p pj => gadget p.1 y * Y p.1 p.2 pj
    have hEq : B1 y = (qReal m)⁻¹ • (Yst * Ystᵀ) := by
      ext p₁ p₂
      simp only [B1, B0, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro pj _
      dsimp only [Yst]; ring
    rw [hEq]
    have h := Matrix.posSemidef_self_mul_conjTranspose Yst
    rw [conjTranspose_eq_transpose_real] at h
    exact h.smul (inv_nonneg.mpr hq.le)
  have hB1_frobSq : ∀ y, frobSq (B1 y) = frobSq B0 := fun y => by
    rw [frobSq_eq_sum, frobSq_eq_sum]
    apply Finset.sum_congr rfl; intro p₁ _
    apply Finset.sum_congr rfl; intro p₂ _
    have h1 := gadget_sq p₁.1 y
    have h2 := gadget_sq p₂.1 y
    dsimp only [B1]
    calc
      (gadget p₁.1 y * gadget p₂.1 y * B0 p₁ p₂) ^ 2
          = (gadget p₁.1 y) ^ 2 * (gadget p₂.1 y) ^ 2 * (B0 p₁ p₂) ^ 2 := by ring
      _ = (B0 p₁ p₂) ^ 2 := by rw [h1, h2]; ring
  let hDiff : ∀ y, (B0 - B1 y).IsHermitian := fun y => hB0P.isHermitian.sub (hB1P y).isHermitian
  let P0 : GadgetDom m → Matrix (GadgetDom m × ι) (GadgetDom m × ι) ℝ := fun y => posProj (hDiff y)
  let P1 : GadgetDom m → Matrix (GadgetDom m × ι) (GadgetDom m × ι) ℝ := fun y => negProj (hDiff y)
  let H' : Bool → GadgetDom m → Cube (t + 1) → Matrix (GadgetDom m × ι) ρ ℝ :=
    fun β y z => (if β then bsign (z 0) else 1) • ((if β then P1 y else P0 y) * gatedMat H y z)
  refine ⟨H', ?_, ?_⟩
  -- Part (1): exact fiber average
  · intro y z
    have hP0T := posProj_transpose (hDiff y)
    have hP1T := negProj_transpose (hDiff y)
    have hP02 := posProj_mul_self (hDiff y)
    have hP12 := negProj_mul_self (hDiff y)
    have hsum := posProj_add_negProj (hDiff y)
    have horth : (P0 y)ᵀ * P0 y + (P1 y)ᵀ * P1 y = 1 := by
      rw [hP0T, hP1T, hP02, hP12, hsum]
    have hgate_sq : (H' false y z)ᵀ * H' false y z + (H' true y z)ᵀ * H' true y z =
        (gatedMat H y z)ᵀ * gatedMat H y z := by
      simp only [H', Bool.false_eq_true, ↓reduceIte, one_smul, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, bsign_mul_self, Matrix.transpose_mul]
      calc
        (gatedMat H y z)ᵀ * (P0 y)ᵀ * (P0 y * gatedMat H y z) +
            (gatedMat H y z)ᵀ * (P1 y)ᵀ * (P1 y * gatedMat H y z)
            = (gatedMat H y z)ᵀ * ((P0 y)ᵀ * P0 y + (P1 y)ᵀ * P1 y) * gatedMat H y z := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = (gatedMat H y z)ᵀ * gatedMat H y z := by rw [horth, Matrix.mul_one]
    rw [hgate_sq]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    rw [Fintype.sum_prod_type (f := fun p : GadgetDom m × ι =>
      gatedMat H y z p j₁ * gatedMat H y z p j₂)]
    have hsq : (1 / 2 : ℝ) * ((2 / Real.sqrt (qReal m)) * (2 / Real.sqrt (qReal m))) =
        2 / qReal m := by
      have hsqq : Real.sqrt (qReal m) * Real.sqrt (qReal m) = qReal m :=
        Real.mul_self_sqrt hq.le
      have hne : Real.sqrt (qReal m) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
      field_simp [hne, hq_ne]
      linarith
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro w _
    by_cases hgw : gadgetBool w y = z 0
    · simp only [gatedMat, hgw, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      calc
        (1 / 2 : ℝ) * ((2 / Real.sqrt (qReal m)) * H w (Fin.tail z) i j₁ *
            ((2 / Real.sqrt (qReal m)) * H w (Fin.tail z) i j₂))
            = ((1 / 2 : ℝ) * ((2 / Real.sqrt (qReal m)) * (2 / Real.sqrt (qReal m)))) *
                (H w (Fin.tail z) i j₁ * H w (Fin.tail z) i j₂) := by ring
        _ = _ := by rw [hsq]
    · simp [gatedMat, hgw]
  -- Part (2): exact non-expansion of expected squared Frobenius norm
  · have hsqq : (Real.sqrt (qReal m))⁻¹ * (Real.sqrt (qReal m))⁻¹ = (qReal m)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hq.le]
    have hB0_id : ∀ y,
        ∑ p' : Cube t, (gadgetLambda m ^ weight p') •
          (matHat (gatedMat H y) (Fin.cons false p') *
            (matHat (gatedMat H y) (Fin.cons false p'))ᵀ) = B0 := by
      intro y
      ext ⟨w, i⟩ ⟨w', j⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B0, Y]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p' _
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Matrix.transpose_apply, matHat_gatedMat, weightedMat, Bool.false_eq_true,
        ↓reduceIte, mul_one]
      have hsql : Real.sqrt (gadgetLambda m ^ weight p') * Real.sqrt (gadgetLambda m ^ weight p') =
          gadgetLambda m ^ weight p' := Real.mul_self_sqrt (pow_nonneg hlam0 _)
      calc
        gadgetLambda m ^ weight p' *
            ((Real.sqrt (qReal m))⁻¹ * matHat (H w) p' i k *
              ((Real.sqrt (qReal m))⁻¹ * matHat (H w') p' j k))
            = ((Real.sqrt (qReal m))⁻¹ * (Real.sqrt (qReal m))⁻¹) *
                (gadgetLambda m ^ weight p' * (matHat (H w) p' i k * matHat (H w') p' j k)) := by
                  ring
        _ = (qReal m)⁻¹ *
              ((Real.sqrt (gadgetLambda m ^ weight p') * Real.sqrt (gadgetLambda m ^ weight p')) *
                (matHat (H w) p' i k * matHat (H w') p' j k)) := by rw [hsqq, hsql]
        _ = _ := by ring
    have hB1_id : ∀ y,
        ∑ p' : Cube t, (gadgetLambda m ^ weight p') •
          (matHat (gatedMat H y) (Fin.cons true p') *
            (matHat (gatedMat H y) (Fin.cons true p'))ᵀ) = B1 y := by
      intro y
      ext ⟨w, i⟩ ⟨w', j⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B1, B0, Y]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p' _
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Matrix.transpose_apply, matHat_gatedMat, weightedMat, ↓reduceIte]
      have hsql : Real.sqrt (gadgetLambda m ^ weight p') * Real.sqrt (gadgetLambda m ^ weight p') =
          gadgetLambda m ^ weight p' := Real.mul_self_sqrt (pow_nonneg hlam0 _)
      calc
        gadgetLambda m ^ weight p' *
            ((Real.sqrt (qReal m))⁻¹ * gadget w y * matHat (H w) p' i k *
              ((Real.sqrt (qReal m))⁻¹ * gadget w' y * matHat (H w') p' j k))
            = ((Real.sqrt (qReal m))⁻¹ * (Real.sqrt (qReal m))⁻¹) *
                (gadget w y * gadget w' y) *
                (gadgetLambda m ^ weight p' * (matHat (H w) p' i k * matHat (H w') p' j k)) := by
                  ring
        _ = (qReal m)⁻¹ * (gadget w y * gadget w' y) *
              ((Real.sqrt (gadgetLambda m ^ weight p') * Real.sqrt (gadgetLambda m ^ weight p')) *
                (matHat (H w) p' i k * matHat (H w') p' j k)) := by rw [hsqq, hsql]
        _ = _ := by ring
    have hC0 : ∀ y, weightedGram m (H' false y) =
        P0 y * (B0 + gadgetLambda m • B1 y) * P0 y := by
      intro y
      have hP0T := posProj_transpose (hDiff y)
      have hfn : H' false y = fun z => P0 y * gatedMat H y z := by
        ext z i j; simp [H']
      rw [hfn, weightedGram_mul_left, hP0T]
      congr 1; congr 1
      unfold weightedGram
      rw [sum_cube_succ]
      simp only [Fintype.sum_bool, weight_cons, Bool.false_eq_true, ↓reduceIte,
        pow_add, pow_one, pow_zero, mul_smul, one_smul]
      rw [← Finset.smul_sum, hB0_id y, hB1_id y, add_comm]
    have hC1 : ∀ y, weightedGram m (H' true y) =
        P1 y * (B1 y + gadgetLambda m • B0) * P1 y := by
      intro y
      have hP1T := negProj_transpose (hDiff y)
      have hfn : H' true y = fun z => P1 y * (bsign (z 0) • gatedMat H y z) := by
        ext z i j; simp [H', Matrix.mul_smul]
      rw [hfn, weightedGram_mul_left, hP1T]
      congr 1; congr 1
      unfold weightedGram
      rw [sum_cube_succ]
      simp only [Fintype.sum_bool, matHat_sign_head, Bool.not_true, Bool.not_false,
        weight_cons, Bool.false_eq_true, ↓reduceIte, pow_add, pow_one, pow_zero,
        mul_smul, one_smul]
      rw [← Finset.smul_sum, hB0_id y, hB1_id y, add_comm]
    -- Apply Helstrom pointwise in `y` (`λ² + 2λ - 1 ≤ 2λ²`).
    have hhel : ∀ y : GadgetDom m,
        (1 / 2 : ℝ) * (frobSq (weightedGram m (H' false y)) +
          frobSq (weightedGram m (H' true y))) ≤
        frobSq B0 + (gadgetLambda m) ^ 2 * (B0 * B1 y).trace := by
      intro y
      rw [hC0 y, hC1 y]
      have h := helstrom_frobenius hB0P (hB1P y) hlam
      have h1 := hB1_frobSq y
      have htr_nn : 0 ≤ (B0 * B1 y).trace := trace_mul_nonneg hB0P (hB1P y)
      have hcoeff : gadgetLambda m ^ 2 + 2 * gadgetLambda m - 1 ≤ 2 * gadgetLambda m ^ 2 := by
        nlinarith
      nlinarith
    have havg :
        (qReal m)⁻¹ * ∑ y : GadgetDom m,
            (1 / 2 : ℝ) * (frobSq (weightedGram m (H' false y)) +
              frobSq (weightedGram m (H' true y))) ≤
          frobSq B0 + (gadgetLambda m) ^ 2 *
            ((qReal m)⁻¹ * ∑ y : GadgetDom m, (B0 * B1 y).trace) := by
      calc
        (qReal m)⁻¹ * ∑ y : GadgetDom m,
            (1 / 2 : ℝ) * (frobSq (weightedGram m (H' false y)) +
              frobSq (weightedGram m (H' true y)))
            ≤ (qReal m)⁻¹ * ∑ y : GadgetDom m,
                (frobSq B0 + (gadgetLambda m) ^ 2 * (B0 * B1 y).trace) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun y _ => hhel y) (inv_nonneg.mpr hq.le)
        _ = frobSq B0 + (gadgetLambda m) ^ 2 *
              ((qReal m)⁻¹ * ∑ y : GadgetDom m, (B0 * B1 y).trace) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                card_gadgetDom, ← Finset.mul_sum]
              field_simp [hq_ne]
    -- Centered spectral decoupling + `λ² = q / 2` cancels `frobSq B0` identically.
    have hdec := centered_spectral_decoupling Y
    have hgram : ∀ w, Y w * (Y w)ᵀ = weightedGram m (H w) := fun w => weightedMat_gram H w
    simp_rw [hgram] at hdec
    have hlsq : (gadgetLambda m) ^ 2 = qReal m / 2 := gadgetLambda_sq m
    have hmul : (gadgetLambda m) ^ 2 *
        ((qReal m)⁻¹ * ∑ y : GadgetDom m, (B0 * B1 y).trace) ≤
        (qReal m)⁻¹ * ∑ w : GadgetDom m, frobSq (weightedGram m (H w)) - frobSq B0 := by
      calc
        (gadgetLambda m) ^ 2 * ((qReal m)⁻¹ * ∑ y : GadgetDom m, (B0 * B1 y).trace)
            ≤ (gadgetLambda m) ^ 2 *
                ((2 / qReal m) *
                  ((qReal m)⁻¹ * ∑ w : GadgetDom m, frobSq (weightedGram m (H w)) - frobSq B0)) :=
              mul_le_mul_of_nonneg_left hdec (sq_nonneg _)
        _ = (qReal m)⁻¹ * ∑ w : GadgetDom m, frobSq (weightedGram m (H w)) - frobSq B0 := by
              rw [hlsq]; field_simp [hq_ne]
    linarith

end OneCoordSplit

section NCoordDecomp

/-- Recursive block-index type `Q^n × ρ`, definitionally `Q × BlockIdx m ρ n` at `n + 1`. -/
def BlockIdx (m : ℕ) (ρ : Type) : ℕ → Type
  | 0 => ρ
  | n + 1 => GadgetDom m × BlockIdx m ρ n

instance instFintypeBlockIdx (m : ℕ) (ρ : Type) [Fintype ρ] : ∀ n, Fintype (BlockIdx m ρ n)
  | 0 => inferInstanceAs (Fintype ρ)
  | n + 1 => @instFintypeProd _ _ inferInstance (instFintypeBlockIdx m ρ n)

instance instDecidableEqBlockIdx (m : ℕ) (ρ : Type) [DecidableEq ρ] :
    ∀ n, DecidableEq (BlockIdx m ρ n)
  | 0 => inferInstanceAs (DecidableEq ρ)
  | n + 1 => @instDecidableEqProd _ _ inferInstance (instDecidableEqBlockIdx m ρ n)

/-- **Proposition 4.4 (`n`-Coordinate Decomposition)** by direct structural induction on `n`. -/
theorem n_coord_decomp {m : ℕ} {ρ : Type} [Fintype ρ] [DecidableEq ρ] :
    ∀ (n : ℕ) (F : (Fin n → GadgetDom m) → Matrix ρ ρ ℝ)
      (_hF_psd : ∀ x, (F x).PosSemidef),
      ∃ H : Cube n → (Fin n → GadgetDom m) → Cube n → Matrix (BlockIdx m ρ n) ρ ℝ,
        (∀ y z,
          ((2 : ℝ) ^ n)⁻¹ • ∑ u : Cube n, (H u y z)ᵀ * H u y z =
            ((2 / qReal m) ^ n) •
              ∑ x ∈ Finset.univ.filter (fun x => liftCoord x y = z), F x) ∧
        (qReal m ^ n)⁻¹ * ∑ y : Fin n → GadgetDom m,
            ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n, frobSq (weightedGram m (H u y)) ≤
          (qReal m ^ n)⁻¹ * ∑ x : Fin n → GadgetDom m, frobSq (F x) := by
  intro n
  induction n with
  | zero =>
    intro F hF_psd
    let H : Cube 0 → (Fin 0 → GadgetDom m) → Cube 0 → Matrix (BlockIdx m ρ 0) ρ ℝ :=
      fun _ _ _ => psdSqrt (hF_psd Fin.elim0)
    have hT : (psdSqrt (hF_psd Fin.elim0))ᵀ = psdSqrt (hF_psd Fin.elim0) :=
      isHermitian_transpose_eq (psdSqrt_isHermitian (hF_psd Fin.elim0))
    have huniq_u : (Finset.univ : Finset (Cube 0)) = {Fin.elim0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim u Fin.elim0
    have huniq_y : (Finset.univ : Finset (Fin 0 → GadgetDom m)) = {Fin.elim0} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim y Fin.elim0
    refine ⟨H, ?_, ?_⟩
    · intro y z
      have huniq_x : Finset.univ.filter (fun x : Fin 0 → GadgetDom m => liftCoord x y = z) =
          {Fin.elim0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim x Fin.elim0, fun _ => Subsingleton.elim _ _⟩
      rw [huniq_u, huniq_x]
      simp only [Finset.sum_singleton, pow_zero, inv_one, one_smul]
      change (psdSqrt (hF_psd Fin.elim0))ᵀ * psdSqrt (hF_psd Fin.elim0) = F Fin.elim0
      rw [hT, psdSqrt_mul_self]
    · have hC : weightedGram m (H Fin.elim0 Fin.elim0) = F Fin.elim0 := by
        unfold weightedGram
        rw [huniq_u]
        have hhat : matHat (H Fin.elim0 Fin.elim0) Fin.elim0 = psdSqrt (hF_psd Fin.elim0) := by
          ext i j
          simp only [matHat, fhat, cubeExp, huniq_u, Finset.sum_singleton, pow_zero, inv_one,
            one_mul, H]
          have hchi : chi (Fin.elim0 : Cube 0) Fin.elim0 = 1 := by simp [chi]
          rw [hchi, mul_one]; rfl
        simp only [Finset.sum_singleton, hhat]
        have hw : weight (Fin.elim0 : Cube 0) = 0 := by simp [weight]
        rw [hw, pow_zero, one_smul]
        change psdSqrt (hF_psd Fin.elim0) * (psdSqrt (hF_psd Fin.elim0))ᵀ = F Fin.elim0
        rw [hT, psdSqrt_mul_self]
      rw [huniq_y, huniq_u]
      simp [hC]
      exact le_rfl
  | succ n ih =>
    intro F hF_psd
    have hsub : ∀ w : GadgetDom m,
        ∃ Hw : Cube n → (Fin n → GadgetDom m) → Cube n → Matrix (BlockIdx m ρ n) ρ ℝ,
          (∀ y' z',
            ((2 : ℝ) ^ n)⁻¹ • ∑ u' : Cube n, (Hw u' y' z')ᵀ * Hw u' y' z' =
              ((2 / qReal m) ^ n) •
                ∑ x' ∈ Finset.univ.filter (fun x' => liftCoord x' y' = z'), F (Fin.cons w x')) ∧
          (qReal m ^ n)⁻¹ * ∑ y' : Fin n → GadgetDom m,
              ((2 : ℝ) ^ n)⁻¹ * ∑ u' : Cube n, frobSq (weightedGram m (Hw u' y')) ≤
            (qReal m ^ n)⁻¹ * ∑ x' : Fin n → GadgetDom m, frobSq (F (Fin.cons w x')) :=
      fun w => ih (fun x' => F (Fin.cons w x')) (fun x' => hF_psd (Fin.cons w x'))
    choose Hsub hsub_fib hsub_pot using hsub
    have hstep : ∀ (u' : Cube n) (y' : Fin n → GadgetDom m),
        ∃ H' : Bool → GadgetDom m → Cube (n + 1) → Matrix (BlockIdx m ρ (n + 1)) ρ ℝ,
          (∀ y0 z,
            (1 / 2 : ℝ) • ((H' false y0 z)ᵀ * H' false y0 z + (H' true y0 z)ᵀ * H' true y0 z) =
              (2 / qReal m) • ∑ w ∈ Finset.univ.filter (fun w => gadgetBool w y0 = z 0),
                (Hsub w u' y' (Fin.tail z))ᵀ * Hsub w u' y' (Fin.tail z)) ∧
          (qReal m)⁻¹ * ∑ y0 : GadgetDom m,
              (1 / 2 : ℝ) * (frobSq (weightedGram m (H' false y0)) +
                frobSq (weightedGram m (H' true y0))) ≤
            (qReal m)⁻¹ * ∑ w : GadgetDom m, frobSq (weightedGram m (Hsub w u' y')) :=
      fun u' y' => one_coord_split (fun w => Hsub w u' y')
    choose Hsplit hsplit_fib hsplit_pot using hstep
    let H : Cube (n + 1) → (Fin (n + 1) → GadgetDom m) → Cube (n + 1) →
        Matrix (BlockIdx m ρ (n + 1)) ρ ℝ :=
      fun u y z => Hsplit (Fin.tail u) (Fin.tail y) (u 0) (y 0) z
    refine ⟨H, ?_, ?_⟩
    -- Fiber average at `n + 1`
    · intro y z
      rw [sum_cube_succ, Finset.sum_comm]
      have hterm : ∀ u' : Cube n,
          (1 / 2 : ℝ) • ∑ β : Bool, (H (Fin.cons β u') y z)ᵀ * H (Fin.cons β u') y z =
            (2 / qReal m) • ∑ w ∈ Finset.univ.filter (fun w => gadgetBool w (y 0) = z 0),
              (Hsub w u' (Fin.tail y) (Fin.tail z))ᵀ * Hsub w u' (Fin.tail y) (Fin.tail z) := by
        intro u'
        simp only [Fintype.sum_bool, H, Fin.cons_zero, Fin.tail_cons]
        rw [add_comm]
        exact hsplit_fib u' (Fin.tail y) (y 0) z
      have h2pow : ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * (1 / 2 : ℝ) := by
        rw [pow_succ]; ring
      rw [h2pow, mul_smul, Finset.smul_sum]
      simp_rw [hterm]
      rw [← Finset.smul_sum, smul_comm, Finset.sum_comm, Finset.smul_sum]
      have hinner_fib : ∀ w : GadgetDom m,
          ((2 : ℝ) ^ n)⁻¹ • ∑ u' : Cube n, (Hsub w u' (Fin.tail y) (Fin.tail z))ᵀ *
            Hsub w u' (Fin.tail y) (Fin.tail z) =
          (2 / qReal m) ^ n •
            ∑ x' ∈ Finset.univ.filter (fun x' => liftCoord x' (Fin.tail y) = Fin.tail z),
              F (Fin.cons w x') := fun w => hsub_fib w (Fin.tail y) (Fin.tail z)
      simp_rw [hinner_fib, ← Finset.smul_sum, smul_smul, ← pow_succ']
      congr 1
      rw [← Finset.sum_product']
      symm
      apply Finset.sum_nbij (fun x => (x 0, Fin.tail x))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
        refine ⟨?_, ?_⟩
        · have h0 := congr_fun hx 0; simpa [liftCoord] using h0
        · ext i; have hi := congr_fun hx i.succ; simpa [liftCoord, Fin.tail] using hi
      · intro x₁ _ x₂ _ heq
        have h0 : x₁ 0 = x₂ 0 := congr_arg Prod.fst heq
        have ht : Fin.tail x₁ = Fin.tail x₂ := congr_arg Prod.snd heq
        rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h0, ht]
      · intro ⟨w, x'⟩ hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        refine ⟨Fin.cons w x', ?_, by dsimp only; rw [Fin.cons_zero, Fin.tail_cons]⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        ext i
        refine Fin.cases ?_ ?_ i
        · simpa [liftCoord] using hp.1
        · intro j; have hj := congr_fun hp.2 j; simpa [liftCoord, Fin.tail] using hj
      · intro x _; rw [Fin.cons_self_tail]
    -- Potential non-expansion at `n + 1`
    · have hsum_y : ∀ G : (Fin (n + 1) → GadgetDom m) → ℝ,
          ∑ y : Fin (n + 1) → GadgetDom m, G y =
            ∑ y0 : GadgetDom m, ∑ y' : Fin n → GadgetDom m, G (Fin.cons y0 y') := by
        intro G
        rw [← Fintype.sum_prod_type']
        let e : GadgetDom m × (Fin n → GadgetDom m) ≃ (Fin (n + 1) → GadgetDom m) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun y => (y 0, Fin.tail y)
            left_inv := fun ⟨_, _⟩ => by simp
            right_inv := fun y => Fin.cons_self_tail y }
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      have hH_eq : ∀ (β : Bool) (u' : Cube n) (y0 : GadgetDom m) (y' : Fin n → GadgetDom m),
          H (Fin.cons β u') (Fin.cons y0 y') = Hsplit u' y' β y0 := by
        intro β u' y0 y'; ext z i j; simp [H]
      have hpot_step :
          (qReal m ^ (n + 1))⁻¹ * ∑ y : Fin (n + 1) → GadgetDom m,
              ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ u : Cube (n + 1), frobSq (weightedGram m (H u y)) ≤
          (qReal m)⁻¹ * ∑ w : GadgetDom m,
            (qReal m ^ n)⁻¹ * ∑ y' : Fin n → GadgetDom m,
              ((2 : ℝ) ^ n)⁻¹ * ∑ u' : Cube n, frobSq (weightedGram m (Hsub w u' y')) := by
        rw [hsum_y]
        have hrew : ∑ y0 : GadgetDom m, ∑ y' : Fin n → GadgetDom m,
              ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ u : Cube (n + 1),
                frobSq (weightedGram m (H u (Fin.cons y0 y'))) =
            ((2 : ℝ) ^ n)⁻¹ * ∑ y' : Fin n → GadgetDom m, ∑ u' : Cube n, ∑ y0 : GadgetDom m,
              (1 / 2 : ℝ) * (frobSq (weightedGram m (Hsplit u' y' false y0)) +
                frobSq (weightedGram m (Hsplit u' y' true y0))) := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∑ y' : Fin n → GadgetDom m, ∑ y0 : GadgetDom m,
                ∑ u : Cube (n + 1), frobSq (weightedGram m (H u (Fin.cons y0 y'))) =
              ∑ y' : Fin n → GadgetDom m, ∑ u' : Cube n, ∑ y0 : GadgetDom m,
                (frobSq (weightedGram m (Hsplit u' y' false y0)) +
                  frobSq (weightedGram m (Hsplit u' y' true y0))) := by
            apply Finset.sum_congr rfl; intro y' _
            simp_rw [sum_cube_succ, Fintype.sum_bool, hH_eq]
            have h1 : ∀ y0 : GadgetDom m,
                ∑ u' : Cube n, frobSq (weightedGram m (Hsplit u' y' true y0)) +
                ∑ u' : Cube n, frobSq (weightedGram m (Hsplit u' y' false y0)) =
                ∑ u' : Cube n,
                  (frobSq (weightedGram m (Hsplit u' y' false y0)) +
                    frobSq (weightedGram m (Hsplit u' y' true y0))) := by
              intro y0; rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro u' _; ring
            simp_rw [h1]
            exact Finset.sum_comm
          rw [hinner, pow_succ]
          ring
        rw [hrew, pow_succ', mul_inv]
        have hstep_sum :
            ((qReal m)⁻¹ * (qReal m ^ n)⁻¹) *
              (((2 : ℝ) ^ n)⁻¹ * ∑ y' : Fin n → GadgetDom m, ∑ u' : Cube n, ∑ y0 : GadgetDom m,
                (1 / 2 : ℝ) * (frobSq (weightedGram m (Hsplit u' y' false y0)) +
                  frobSq (weightedGram m (Hsplit u' y' true y0)))) =
            ((qReal m ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
              ∑ y' : Fin n → GadgetDom m, ∑ u' : Cube n,
                ((qReal m)⁻¹ * ∑ y0 : GadgetDom m,
                  (1 / 2 : ℝ) * (frobSq (weightedGram m (Hsplit u' y' false y0)) +
                    frobSq (weightedGram m (Hsplit u' y' true y0)))) := by
          simp_rw [← Finset.mul_sum]; ring
        rw [hstep_sum]
        have hc_nn : 0 ≤ (qReal m ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
          have := pow_pos (qReal_pos m) n; positivity
        calc
          ((qReal m ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
              ∑ y' : Fin n → GadgetDom m, ∑ u' : Cube n,
                ((qReal m)⁻¹ * ∑ y0 : GadgetDom m,
                  (1 / 2 : ℝ) * (frobSq (weightedGram m (Hsplit u' y' false y0)) +
                    frobSq (weightedGram m (Hsplit u' y' true y0))))
              ≤ ((qReal m ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
                  ∑ y' : Fin n → GadgetDom m, ∑ u' : Cube n,
                    ((qReal m)⁻¹ * ∑ w : GadgetDom m,
                      frobSq (weightedGram m (Hsub w u' y'))) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun y' _ => Finset.sum_le_sum fun u' _ => hsplit_pot u' y')
                  hc_nn
          _ = (qReal m)⁻¹ * ∑ w : GadgetDom m,
                (qReal m ^ n)⁻¹ * ∑ y' : Fin n → GadgetDom m,
                  ((2 : ℝ) ^ n)⁻¹ * ∑ u' : Cube n, frobSq (weightedGram m (Hsub w u' y')) := by
                simp_rw [← Finset.mul_sum]
                have hswap' : ∑ y' : Fin n → GadgetDom m, ∑ u' : Cube n, ∑ w : GadgetDom m,
                      frobSq (weightedGram m (Hsub w u' y')) =
                    ∑ w : GadgetDom m, ∑ y' : Fin n → GadgetDom m, ∑ u' : Cube n,
                      frobSq (weightedGram m (Hsub w u' y')) := by
                  calc
                    ∑ y', ∑ u', ∑ w, frobSq (weightedGram m (Hsub w u' y'))
                        = ∑ y', ∑ w, ∑ u', frobSq (weightedGram m (Hsub w u' y')) :=
                          Finset.sum_congr rfl fun y' _ => Finset.sum_comm
                    _ = ∑ w, ∑ y', ∑ u', frobSq (weightedGram m (Hsub w u' y')) :=
                          Finset.sum_comm
                rw [hswap']; ring
      have hq_nn : 0 ≤ (qReal m)⁻¹ := inv_nonneg.mpr (qReal_pos m).le
      calc
        (qReal m ^ (n + 1))⁻¹ * ∑ y : Fin (n + 1) → GadgetDom m,
            ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ u : Cube (n + 1), frobSq (weightedGram m (H u y))
            ≤ (qReal m)⁻¹ * ∑ w : GadgetDom m,
                (qReal m ^ n)⁻¹ * ∑ y' : Fin n → GadgetDom m,
                  ((2 : ℝ) ^ n)⁻¹ * ∑ u' : Cube n, frobSq (weightedGram m (Hsub w u' y')) :=
              hpot_step
        _ ≤ (qReal m)⁻¹ * ∑ w : GadgetDom m,
              (qReal m ^ n)⁻¹ * ∑ x' : Fin n → GadgetDom m, frobSq (F (Fin.cons w x')) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hsub_pot w) hq_nn
        _ = (qReal m ^ (n + 1))⁻¹ * ∑ x : Fin (n + 1) → GadgetDom m, frobSq (F x) := by
              rw [hsum_y (fun x => frobSq (F x)), pow_succ', mul_inv]
              simp_rw [← Finset.mul_sum]; ring

/-- Normalized specialization of Proposition 4.4: when `‖F_x‖_F² ≤ 1` for all `x`,
`𝔼_{y, u}[‖𝒞(H_u(·; y))‖_F²] ≤ 1`. -/
theorem n_coord_decomp_normalized {m n : ℕ} {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (F : (Fin n → GadgetDom m) → Matrix ρ ρ ℝ)
    (hF_psd : ∀ x, (F x).PosSemidef)
    (hF_norm : ∀ x, frobSq (F x) ≤ 1) :
    ∃ H : Cube n → (Fin n → GadgetDom m) → Cube n → Matrix (BlockIdx m ρ n) ρ ℝ,
      (∀ y z,
        ((2 : ℝ) ^ n)⁻¹ • ∑ u : Cube n, (H u y z)ᵀ * H u y z =
          ((2 / qReal m) ^ n) •
            ∑ x ∈ Finset.univ.filter (fun x => liftCoord x y = z), F x) ∧
      (qReal m ^ n)⁻¹ * ∑ y : Fin n → GadgetDom m,
          ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n, frobSq (weightedGram m (H u y)) ≤ 1 := by
  obtain ⟨H, hfib, hpot⟩ := n_coord_decomp n F hF_psd
  refine ⟨H, hfib, hpot.trans ?_⟩
  have hqn_pos : 0 < qReal m ^ n := pow_pos (qReal_pos m) n
  calc
    (qReal m ^ n)⁻¹ * ∑ x : Fin n → GadgetDom m, frobSq (F x)
        ≤ (qReal m ^ n)⁻¹ * ∑ _x : Fin n → GadgetDom m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hF_norm x) (inv_nonneg.mpr hqn_pos.le)
    _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, card_gadgetDom]
          exact inv_mul_cancel₀ hqn_pos.ne'

end NCoordDecomp

end ExponentialPsdRankLifting
