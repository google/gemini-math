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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic

/-!
# Basic Real PSD Matrix Inequalities

Frobenius inner product / norm, PSD square roots via the real spectral theorem,
and the three basic PSD facts `(P1)`–`(P3)`:
- `(P1)` `0 ≤ (A * B).trace` for `A, B` PSD (with `(A * B).trace = frobSq (sqrt A * sqrt B)`),
- `(P2)` `frobNorm X ≤ X.trace ≤ √(X.rank) * frobNorm X` for `X` PSD,
- `(P3)` `∑ j, frobSq (X j) ≤ frobSq (∑ j, X j)` for PSD summands,
plus the definition of a rank-`r` PSD factorization `HasPsdFact`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ExponentialPsdRankLifting

section Frobenius

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Frobenius inner product `⟨A, B⟩_F = Tr(Aᵀ B)`. -/
def frobInner (A B : Matrix ι κ ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Squared Frobenius norm `‖A‖_F² = Tr(Aᵀ A) = ∑_{i,j} A_{ij}²`. -/
def frobSq (A : Matrix ι κ ℝ) : ℝ :=
  frobInner A A

/-- Frobenius norm `‖A‖_F = √(‖A‖_F²)`. -/
noncomputable def frobNorm (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (frobSq A)

lemma frobInner_eq_sum (A B : Matrix ι κ ℝ) :
    frobInner A B = ∑ i : ι, ∑ j : κ, A i j * B i j := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma frobSq_eq_sum (A : Matrix ι κ ℝ) :
    frobSq A = ∑ i : ι, ∑ j : κ, (A i j) ^ 2 := by
  unfold frobSq
  rw [frobInner_eq_sum]
  simp [sq]

lemma frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma frobNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq (A : Matrix ι κ ℝ) : (frobNorm A) ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

lemma frobSq_eq_zero_iff (A : Matrix ι κ ℝ) : frobSq A = 0 ↔ A = 0 := by
  rw [frobSq_eq_sum]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : κ, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j'))).mp h i (Finset.mem_univ i)
    have hj : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (A i j'))).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · intro h; subst h; simp

lemma frobSq_transpose (A : Matrix ι κ ℝ) : frobSq Aᵀ = frobSq A := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.sum_comm]
  rfl

lemma frobInner_symm (A B : Matrix ι κ ℝ) : frobInner A B = frobInner B A := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma frobSq_add (A B : Matrix ι κ ℝ) :
    frobSq (A + B) = frobSq A + frobSq B + 2 * frobInner A B := by
  rw [frobSq_eq_sum, frobSq_eq_sum, frobSq_eq_sum, frobInner_eq_sum]
  simp only [Matrix.add_apply, add_sq, Finset.sum_add_distrib]
  have h2 : ∑ i : ι, ∑ j : κ, 2 * A i j * B i j = 2 * ∑ i : ι, ∑ j : κ, A i j * B i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h2]; ring

lemma frobSq_smul (c : ℝ) (A : Matrix ι κ ℝ) :
    frobSq (c • A) = c ^ 2 * frobSq A := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp [mul_pow]

lemma frobInner_smul_right (c : ℝ) (A B : Matrix ι κ ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_eq_sum, frobInner_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp [mul_left_comm]

omit [Fintype ι] [Fintype κ] in
lemma conjTranspose_eq_transpose_real (A : Matrix ι κ ℝ) : Aᴴ = Aᵀ := by
  ext i j; simp

omit [Fintype ι] in
lemma isHermitian_transpose_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  rw [← conjTranspose_eq_transpose_real]
  exact hA.eq

lemma frobSq_symm (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    frobSq A = (A * A).trace := by
  unfold frobSq frobInner
  rw [isHermitian_transpose_eq hA]

lemma frobInner_symm_left (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    frobInner A B = (A * B).trace := by
  unfold frobInner
  rw [isHermitian_transpose_eq hA]

lemma frobSq_mul_transpose_eq (A : Matrix ι κ ℝ) :
    frobSq A = (A * Aᵀ).trace := by
  unfold frobSq frobInner
  exact Matrix.trace_mul_comm Aᵀ A

end Frobenius

section SpectralPsd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real orthogonal matrix of eigenvectors from `IsHermitian.spectral_theorem`. -/
noncomputable def eigU {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : Matrix ι ι ℝ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℝ)

lemma eigU_transpose_mul_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (eigU hA)ᵀ * eigU hA = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  rw [← conjTranspose_eq_transpose_real]
  exact h

lemma eigU_mul_transpose_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    eigU hA * (eigU hA)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  rw [← conjTranspose_eq_transpose_real]
  exact h

lemma spectral_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = eigU hA * Matrix.diagonal hA.eigenvalues * (eigU hA)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hstar : star (hA.eigenvectorUnitary : Matrix ι ι ℝ) = (eigU hA)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real]; rfl
  rw [hstar] at h
  simpa [eigU, Matrix.mul_assoc] using h

/-- Square root of a real symmetric PSD matrix via its spectral decomposition. -/
noncomputable def psdSqrt {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : Matrix ι ι ℝ :=
  eigU hA.isHermitian * Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
    (eigU hA.isHermitian)ᵀ

lemma psdSqrt_isHermitian {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (psdSqrt hA).IsHermitian := by
  unfold psdSqrt Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_real]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

lemma psdSqrt_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (psdSqrt hA).PosSemidef := by
  have hdiag : (Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact Real.sqrt_nonneg _
  have h := hdiag.mul_mul_conjTranspose_same (eigU hA.isHermitian)
  rwa [conjTranspose_eq_transpose_real] at h

lemma psdSqrt_mul_self {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  have hU := eigU_transpose_mul_self hA.isHermitian
  calc
    eigU hA.isHermitian * Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
        (eigU hA.isHermitian)ᵀ *
        (eigU hA.isHermitian * Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
          (eigU hA.isHermitian)ᵀ)
        = eigU hA.isHermitian *
            (Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
              ((eigU hA.isHermitian)ᵀ * eigU hA.isHermitian) *
              Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))) *
            (eigU hA.isHermitian)ᵀ := by simp only [Matrix.mul_assoc]
    _ = eigU hA.isHermitian * Matrix.diagonal hA.isHermitian.eigenvalues * (eigU hA.isHermitian)ᵀ := by
        rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have hdiag_eq : (fun i => Real.sqrt (hA.isHermitian.eigenvalues i) *
            Real.sqrt (hA.isHermitian.eigenvalues i)) = hA.isHermitian.eigenvalues := by
          ext i; exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
        rw [hdiag_eq]
    _ = A := (spectral_eq hA.isHermitian).symm

/-- `(P1)`: `Tr(A B) = ‖A^{1/2} B^{1/2}‖_F² ≥ 0` for real PSD matrices `A, B`. -/
lemma trace_mul_eq_frobSq_sqrt {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace = frobSq (psdSqrt hA * psdSqrt hB) := by
  have hAT : (psdSqrt hA)ᵀ = psdSqrt hA := isHermitian_transpose_eq (psdSqrt_isHermitian hA)
  have hBT : (psdSqrt hB)ᵀ = psdSqrt hB := isHermitian_transpose_eq (psdSqrt_isHermitian hB)
  unfold frobSq frobInner
  rw [Matrix.transpose_mul, hAT, hBT]
  calc
    (A * B).trace = (psdSqrt hA * psdSqrt hA * (psdSqrt hB * psdSqrt hB)).trace := by
      rw [psdSqrt_mul_self hA, psdSqrt_mul_self hB]
    _ = (psdSqrt hB * (psdSqrt hA * psdSqrt hA * psdSqrt hB)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (psdSqrt hB * psdSqrt hA * (psdSqrt hA * psdSqrt hB)).trace := by
      simp only [Matrix.mul_assoc]

lemma trace_mul_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  rw [trace_mul_eq_frobSq_sqrt hA hB]
  exact frobSq_nonneg _

lemma frobSq_eq_sum_eigenvalues_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    frobSq A = ∑ i : ι, (hA.eigenvalues i) ^ 2 := by
  rw [frobSq_symm A hA]
  have hU := eigU_transpose_mul_self hA
  have hU' := eigU_mul_transpose_self hA
  have hAA : A * A = eigU hA * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) * (eigU hA)ᵀ := by
    conv_lhs => rw [spectral_eq hA]
    calc
      eigU hA * Matrix.diagonal hA.eigenvalues * (eigU hA)ᵀ *
          (eigU hA * Matrix.diagonal hA.eigenvalues * (eigU hA)ᵀ)
          = eigU hA * (Matrix.diagonal hA.eigenvalues * ((eigU hA)ᵀ * eigU hA) *
              Matrix.diagonal hA.eigenvalues) * (eigU hA)ᵀ := by simp only [Matrix.mul_assoc]
      _ = eigU hA * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) * (eigU hA)ᵀ := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hsq : (fun i => hA.eigenvalues i * hA.eigenvalues i) = fun i => (hA.eigenvalues i) ^ 2 := by
            ext i; ring
          rw [hsq]
  rw [hAA, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

/-- `(P2a)`: `‖X‖_F ≤ Tr(X)` for PSD `X`. -/
lemma frobNorm_le_trace {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    frobNorm X ≤ X.trace := by
  have htr : 0 ≤ X.trace := hX.trace_nonneg
  unfold frobNorm
  rw [Real.sqrt_le_left htr, frobSq_eq_sum_eigenvalues_sq hX.isHermitian,
    hX.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ hX.isHermitian.eigenvalues i :=
    fun i _ => hX.eigenvalues_nonneg i
  simpa using Finset.sum_sq_le_sq_sum_of_nonneg hnonneg

/-- `(P2b)`: `Tr(X) ≤ √(rank X) * ‖X‖_F` for PSD `X`. -/
lemma trace_le_sqrt_rank_mul_frobNorm {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    X.trace ≤ Real.sqrt (X.rank : ℝ) * frobNorm X := by
  have htr_nonneg : 0 ≤ X.trace := hX.trace_nonneg
  have hrhs_nonneg : 0 ≤ Real.sqrt (X.rank : ℝ) * frobNorm X :=
    mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)
  rw [← sq_le_sq₀ htr_nonneg hrhs_nonneg, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_sq]
  rw [hX.isHermitian.trace_eq_sum_eigenvalues, frobSq_eq_sum_eigenvalues_sq hX.isHermitian,
    hX.isHermitian.rank_eq_card_non_zero_eigs]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let S : Finset ι := Finset.univ.filter (fun i => hX.isHermitian.eigenvalues i ≠ 0)
  have hcard : (Fintype.card {i : ι // hX.isHermitian.eigenvalues i ≠ 0} : ℝ) = (S.card : ℝ) := by
    simp [S, Fintype.card_subtype]
  have hsum_eq : ∑ i : ι, hX.isHermitian.eigenvalues i = ∑ i ∈ S, hX.isHermitian.eigenvalues i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hsq_eq : ∑ i : ι, (hX.isHermitian.eigenvalues i) ^ 2 =
      ∑ i ∈ S, (hX.isHermitian.eigenvalues i) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hcard, hsum_eq, hsq_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) hX.isHermitian.eigenvalues
  simpa using hcs

omit [Fintype ι] [DecidableEq ι] in
lemma posSemidef_finset_sum {α : Type*} (s : Finset α) (X : α → Matrix ι ι ℝ)
    (hX : ∀ j ∈ s, (X j).PosSemidef) :
    (∑ j ∈ s, X j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add
      (ih fun j hj => hX j (Finset.mem_insert_of_mem hj))

/-- `(P3)`: `∑ j, ‖X_j‖_F² ≤ ‖∑ j, X_j‖_F²` for PSD matrices `X_j`. -/
lemma sum_frobSq_le_frobSq_sum {α : Type*} (s : Finset α) (X : α → Matrix ι ι ℝ)
    (hX : ∀ j ∈ s, (X j).PosSemidef) :
    ∑ j ∈ s, frobSq (X j) ≤ frobSq (∑ j ∈ s, X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobSq_eq_sum]
  | @insert a s ha ih =>
    have haP : (X a).PosSemidef := hX a (Finset.mem_insert_self a s)
    have hsP : ∀ j ∈ s, (X j).PosSemidef := fun j hj => hX j (Finset.mem_insert_of_mem hj)
    have hsumP : (∑ j ∈ s, X j).PosSemidef := posSemidef_finset_sum s X hsP
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobSq_add,
      frobInner_symm_left _ _ haP.isHermitian]
    have htr : 0 ≤ (X a * ∑ j ∈ s, X j).trace := trace_mul_nonneg haP hsumP
    linarith [ih hsP]

/-- A rank-`r` real PSD factorization of `M : X → Y → ℝ`. -/
def HasPsdFact {X Y : Type*} (r : ℕ) (M : X → Y → ℝ) : Prop :=
  ∃ (A : X → Matrix (Fin r) (Fin r) ℝ) (B : Y → Matrix (Fin r) (Fin r) ℝ),
    (∀ x, (A x).PosSemidef) ∧ (∀ y, (B y).PosSemidef) ∧
      ∀ x y, M x y = (A x * B y).trace

end SpectralPsd

end ExponentialPsdRankLifting
