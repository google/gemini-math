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

public import ExponentialPsdRankLifting.PsdBasics

/-!
# Two-Matrix Helstrom Frobenius Inequality (Lemma 3.5)

Given `B₀, B₁ ∈ 𝒮₊^ℓ` and `λ ≥ 1`, let `P₀, P₁` be the orthogonal projections
onto the nonnegative and negative eigenspaces of `B₀ - B₁`. Setting
`C₀ := P₀ (B₀ + λ B₁) P₀` and `C₁ := P₁ (B₁ + λ B₀) P₁`, we prove
`‖C₀‖_F² + ‖C₁‖_F² ≤ ‖B₀‖_F² + ‖B₁‖_F² + (λ² + 2λ - 1) Tr(B₀ B₁)`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ExponentialPsdRankLifting

section Helstrom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive-eigenspace spectral projection `P₀` of a real symmetric matrix `M`. -/
noncomputable def posProj {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : Matrix ι ι ℝ :=
  eigU hM * Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) * (eigU hM)ᵀ

/-- Negative-eigenspace spectral projection `P₁` of a real symmetric matrix `M`. -/
noncomputable def negProj {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : Matrix ι ι ℝ :=
  eigU hM * Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) * (eigU hM)ᵀ

lemma posProj_transpose {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (posProj hM)ᵀ = posProj hM := by
  unfold posProj
  simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.diagonal_transpose]

lemma negProj_transpose {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (negProj hM)ᵀ = negProj hM := by
  unfold negProj
  simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.diagonal_transpose]

lemma posProj_add_negProj {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    posProj hM + negProj hM = 1 := by
  unfold posProj negProj
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  have h1 : Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) +
      Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> linarith
  rw [h1, Matrix.mul_one, eigU_mul_transpose_self hM]

lemma posProj_mul_self {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    posProj hM * posProj hM = posProj hM := by
  unfold posProj
  have hU := eigU_transpose_mul_self hM
  calc
    eigU hM * Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) * (eigU hM)ᵀ *
        (eigU hM * Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) * (eigU hM)ᵀ)
        = eigU hM * (Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) *
            ((eigU hM)ᵀ * eigU hM) *
            Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0)) * (eigU hM)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have hd : (fun i => (if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) *
            (if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0)) =
            (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) := by
          ext i; split_ifs <;> norm_num
        rw [hd]

lemma negProj_mul_self {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    negProj hM * negProj hM = negProj hM := by
  unfold negProj
  have hU := eigU_transpose_mul_self hM
  calc
    eigU hM * Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) * (eigU hM)ᵀ *
        (eigU hM * Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) * (eigU hM)ᵀ)
        = eigU hM * (Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) *
            ((eigU hM)ᵀ * eigU hM) *
            Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0)) * (eigU hM)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have hd : (fun i => (if hM.eigenvalues i < 0 then (1 : ℝ) else 0) *
            (if hM.eigenvalues i < 0 then (1 : ℝ) else 0)) =
            (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) := by
          ext i; split_ifs <;> norm_num
        rw [hd]

lemma posProj_mul_negProj {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    posProj hM * negProj hM = 0 := by
  unfold posProj negProj
  have hU := eigU_transpose_mul_self hM
  calc
    eigU hM * Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) * (eigU hM)ᵀ *
        (eigU hM * Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) * (eigU hM)ᵀ)
        = eigU hM * (Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) *
            ((eigU hM)ᵀ * eigU hM) *
            Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0)) * (eigU hM)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have hz : Matrix.diagonal (fun i => (if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) *
            (if hM.eigenvalues i < 0 then (1 : ℝ) else 0)) = 0 := by
          ext i j
          simp only [Matrix.diagonal_apply, Matrix.zero_apply]
          split_ifs with hij hge hlt <;> linarith
        rw [hz, Matrix.mul_zero, Matrix.zero_mul]

lemma negProj_mul_posProj {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    negProj hM * posProj hM = 0 := by
  have h := congr_arg Matrix.transpose (posProj_mul_negProj hM)
  rw [Matrix.transpose_mul, posProj_transpose, negProj_transpose, Matrix.transpose_zero] at h
  exact h

lemma posProj_mul_M_mul_posProj_posSemidef {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (posProj hM * M * posProj hM).PosSemidef := by
  have hU := eigU_transpose_mul_self hM
  have hspec := spectral_eq hM
  have heq : posProj hM * M * posProj hM =
      eigU hM * Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then hM.eigenvalues i else 0) *
        (eigU hM)ᵀ := by
    calc
      posProj hM * M * posProj hM
          = (eigU hM * Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) * (eigU hM)ᵀ) *
              (eigU hM * Matrix.diagonal hM.eigenvalues * (eigU hM)ᵀ) *
              (eigU hM * Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) * (eigU hM)ᵀ) := by
            conv_lhs => arg 1; arg 2; rw [hspec]
            rfl
      _ = eigU hM * (Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) *
              ((eigU hM)ᵀ * eigU hM) * Matrix.diagonal hM.eigenvalues *
              ((eigU hM)ᵀ * eigU hM) *
              Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0)) * (eigU hM)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          have hd : (fun i => (if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) * hM.eigenvalues i *
              (if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0)) =
              (fun i => if 0 ≤ hM.eigenvalues i then hM.eigenvalues i else 0) := by
            ext i; split_ifs <;> ring
          rw [hd]
  rw [heq]
  have hdiag : (Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then hM.eigenvalues i else 0)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs with h <;> linarith
  have h := hdiag.mul_mul_conjTranspose_same (eigU hM)
  rwa [conjTranspose_eq_transpose_real] at h

lemma negProj_mul_negM_mul_negProj_posSemidef {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (negProj hM * (-M) * negProj hM).PosSemidef := by
  have hU := eigU_transpose_mul_self hM
  have hspec := spectral_eq hM
  have heq : negProj hM * (-M) * negProj hM =
      eigU hM * Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then -hM.eigenvalues i else 0) *
        (eigU hM)ᵀ := by
    calc
      negProj hM * (-M) * negProj hM
          = (eigU hM * Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) * (eigU hM)ᵀ) *
              (-(eigU hM * Matrix.diagonal hM.eigenvalues * (eigU hM)ᵀ)) *
              (eigU hM * Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) * (eigU hM)ᵀ) := by
            conv_lhs => arg 1; arg 2; arg 1; rw [hspec]
            rfl
      _ = -(eigU hM * (Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) *
              ((eigU hM)ᵀ * eigU hM) * Matrix.diagonal hM.eigenvalues *
              ((eigU hM)ᵀ * eigU hM) *
              Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0)) * (eigU hM)ᵀ) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [hU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal, ← Matrix.neg_mul, ← Matrix.mul_neg]
          have hd : -Matrix.diagonal (fun i => (if hM.eigenvalues i < 0 then (1 : ℝ) else 0) *
              hM.eigenvalues i * (if hM.eigenvalues i < 0 then (1 : ℝ) else 0)) =
              Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then -hM.eigenvalues i else 0) := by
            ext i j; simp only [Matrix.neg_apply, Matrix.diagonal_apply]; split_ifs <;> ring
          rw [hd]
  rw [heq]
  have hdiag : (Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then -hM.eigenvalues i else 0)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs with h <;> linarith
  have h := hdiag.mul_mul_conjTranspose_same (eigU hM)
  rwa [conjTranspose_eq_transpose_real] at h

lemma posProj_mul_M_mul_negProj {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    posProj hM * M * negProj hM = 0 := by
  have hU := eigU_transpose_mul_self hM
  have hspec := spectral_eq hM
  calc
    posProj hM * M * negProj hM
        = (eigU hM * Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) * (eigU hM)ᵀ) *
            (eigU hM * Matrix.diagonal hM.eigenvalues * (eigU hM)ᵀ) *
            (eigU hM * Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0) * (eigU hM)ᵀ) := by
          conv_lhs => arg 1; arg 2; rw [hspec]
          rfl
    _ = eigU hM * (Matrix.diagonal (fun i => if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) *
            ((eigU hM)ᵀ * eigU hM) * Matrix.diagonal hM.eigenvalues *
            ((eigU hM)ᵀ * eigU hM) *
            Matrix.diagonal (fun i => if hM.eigenvalues i < 0 then (1 : ℝ) else 0)) * (eigU hM)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [hU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        have hz : Matrix.diagonal (fun i => (if 0 ≤ hM.eigenvalues i then (1 : ℝ) else 0) *
            hM.eigenvalues i * (if hM.eigenvalues i < 0 then (1 : ℝ) else 0)) = 0 := by
          ext i j
          simp only [Matrix.diagonal_apply, Matrix.zero_apply]
          split_ifs with hij hge hlt <;> linarith
        rw [hz, Matrix.mul_zero, Matrix.zero_mul]

/-- Orthogonal block decomposition of `Tr(X Y)` under `P₀ + P₁ = 1`, `P₀ P₁ = 0`. -/
private lemma trace_block_decomp {P₀ P₁ X Y : Matrix ι ι ℝ}
    (hP₀T : P₀ᵀ = P₀) (hP₁T : P₁ᵀ = P₁)
    (_hP₀₂ : P₀ * P₀ = P₀) (_hP₁₂ : P₁ * P₁ = P₁)
    (hsum : P₀ + P₁ = 1) (h01 : P₀ * P₁ = 0) (h10 : P₁ * P₀ = 0)
    (hXT : Xᵀ = X) (hYT : Yᵀ = Y) :
    (X * Y).trace =
      ((P₀ * X * P₀) * (P₀ * Y * P₀)).trace +
      ((P₁ * X * P₁) * (P₁ * Y * P₁)).trace +
      2 * frobInner (P₀ * X * P₁) (P₀ * Y * P₁) := by
  have hX : X = P₀ * X * P₀ + P₀ * X * P₁ + P₁ * X * P₀ + P₁ * X * P₁ := by
    calc X = (P₀ + P₁) * X * (P₀ + P₁) := by rw [hsum, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by noncomm_ring
  have hY : Y = P₀ * Y * P₀ + P₀ * Y * P₁ + P₁ * Y * P₀ + P₁ * Y * P₁ := by
    calc Y = (P₀ + P₁) * Y * (P₀ + P₁) := by rw [hsum, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by noncomm_ring
  have hkill : ∀ (A B C D : Matrix ι ι ℝ),
      B * C = 0 → ((A * B) * (C * D)).trace = 0 := by
    intro A B C D hBC
    calc ((A * B) * (C * D)).trace = (A * (B * C) * D).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBC, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hkill' : ∀ (A B C D : Matrix ι ι ℝ),
      D * A = 0 → ((A * B) * (C * D)).trace = 0 := by
    intro A B C D hDA
    rw [Matrix.trace_mul_comm]
    calc ((C * D) * (A * B)).trace = (C * (D * A) * B).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hDA, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hcross1 : ((P₀ * X * P₁) * (P₁ * Y * P₀)).trace = frobInner (P₀ * X * P₁) (P₀ * Y * P₁) := by
    rw [frobInner_symm]
    unfold frobInner
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP₀T, hP₁T, hYT, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hcross2 : ((P₁ * X * P₀) * (P₀ * Y * P₁)).trace = frobInner (P₀ * X * P₁) (P₀ * Y * P₁) := by
    unfold frobInner
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP₀T, hP₁T, hXT]
    simp only [Matrix.mul_assoc]
  conv_lhs => rw [hX, hY]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  have hz1 : ((P₀ * X * P₀) * (P₀ * Y * P₁)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill' P₀ (X * P₀) (P₀ * Y) P₁ h10
  have hz2 : ((P₀ * X * P₀) * (P₁ * Y * P₀)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill (P₀ * X) P₀ P₁ (Y * P₀) h01
  have hz3 : ((P₀ * X * P₀) * (P₁ * Y * P₁)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill (P₀ * X) P₀ P₁ (Y * P₁) h01
  have hz4 : ((P₀ * X * P₁) * (P₀ * Y * P₀)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill (P₀ * X) P₁ P₀ (Y * P₀) h10
  have hz5 : ((P₀ * X * P₁) * (P₀ * Y * P₁)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill (P₀ * X) P₁ P₀ (Y * P₁) h10
  have hz6 : ((P₀ * X * P₁) * (P₁ * Y * P₁)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill' P₀ (X * P₁) (P₁ * Y) P₁ h10
  have hz7 : ((P₁ * X * P₀) * (P₀ * Y * P₀)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill' P₁ (X * P₀) (P₀ * Y) P₀ h01
  have hz8 : ((P₁ * X * P₀) * (P₁ * Y * P₀)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill (P₁ * X) P₀ P₁ (Y * P₀) h01
  have hz9 : ((P₁ * X * P₀) * (P₁ * Y * P₁)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill (P₁ * X) P₀ P₁ (Y * P₁) h01
  have hz10 : ((P₁ * X * P₁) * (P₀ * Y * P₀)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill (P₁ * X) P₁ P₀ (Y * P₀) h10
  have hz11 : ((P₁ * X * P₁) * (P₀ * Y * P₁)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill (P₁ * X) P₁ P₀ (Y * P₁) h10
  have hz12 : ((P₁ * X * P₁) * (P₁ * Y * P₀)).trace = 0 := by
    simpa [Matrix.mul_assoc] using hkill' P₁ (X * P₁) (P₁ * Y) P₀ h01
  rw [hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hcross1, hcross2]
  ring

/-- **Lemma 3.5 (Two-Matrix Helstrom Frobenius Inequality).**
For `B₀, B₁ ∈ 𝒮₊^ι` and `λ ≥ 1`, projecting onto the nonnegative and negative
eigenspaces `P₀, P₁` of `B₀ - B₁` yields
`‖P₀(B₀ + λB₁)P₀‖_F² + ‖P₁(B₁ + λB₀)P₁‖_F² ≤ ‖B₀‖_F² + ‖B₁‖_F² + (λ² + 2λ - 1) Tr(B₀ B₁)`. -/
theorem helstrom_frobenius {B₀ B₁ : Matrix ι ι ℝ}
    (hB₀ : B₀.PosSemidef) (hB₁ : B₁.PosSemidef) {lam : ℝ} (hlam : 1 ≤ lam) :
    let hM : (B₀ - B₁).IsHermitian := hB₀.isHermitian.sub hB₁.isHermitian
    let P₀ := posProj hM
    let P₁ := negProj hM
    frobSq (P₀ * (B₀ + lam • B₁) * P₀) + frobSq (P₁ * (B₁ + lam • B₀) * P₁) ≤
      frobSq B₀ + frobSq B₁ + (lam ^ 2 + 2 * lam - 1) * (B₀ * B₁).trace := by
  intro hM P₀ P₁
  have hP₀T : P₀ᵀ = P₀ := posProj_transpose hM
  have hP₁T : P₁ᵀ = P₁ := negProj_transpose hM
  have hP₀₂ : P₀ * P₀ = P₀ := posProj_mul_self hM
  have hP₁₂ : P₁ * P₁ = P₁ := negProj_mul_self hM
  have hsum : P₀ + P₁ = 1 := posProj_add_negProj hM
  have h01 : P₀ * P₁ = 0 := posProj_mul_negProj hM
  have h10 : P₁ * P₀ = 0 := negProj_mul_posProj hM
  have hB₀T : B₀ᵀ = B₀ := isHermitian_transpose_eq hB₀.isHermitian
  have hB₁T : B₁ᵀ = B₁ := isHermitian_transpose_eq hB₁.isHermitian
  set A₀ := P₀ * B₀ * P₀
  set E₀ := P₀ * B₁ * P₀
  set A₁ := P₁ * B₁ * P₁
  set E₁ := P₁ * B₀ * P₁
  set W := P₀ * B₀ * P₁
  have hW : P₀ * B₁ * P₁ = W := by
    have h0 := posProj_mul_M_mul_negProj hM
    have hsub : P₀ * B₀ * P₁ - P₀ * B₁ * P₁ = 0 := by
      simpa [Matrix.mul_sub, Matrix.sub_mul] using h0
    exact (sub_eq_zero.mp hsub).symm
  have hA₀P : A₀.PosSemidef := by
    have h := hB₀.mul_mul_conjTranspose_same P₀
    rwa [conjTranspose_eq_transpose_real, hP₀T] at h
  have hE₀P : E₀.PosSemidef := by
    have h := hB₁.mul_mul_conjTranspose_same P₀
    rwa [conjTranspose_eq_transpose_real, hP₀T] at h
  have hA₁P : A₁.PosSemidef := by
    have h := hB₁.mul_mul_conjTranspose_same P₁
    rwa [conjTranspose_eq_transpose_real, hP₁T] at h
  have hE₁P : E₁.PosSemidef := by
    have h := hB₀.mul_mul_conjTranspose_same P₁
    rwa [conjTranspose_eq_transpose_real, hP₁T] at h
  have hdiff0 : (A₀ - E₀).PosSemidef := by
    simpa [A₀, E₀, Matrix.mul_sub, Matrix.sub_mul] using posProj_mul_M_mul_posProj_posSemidef hM
  have hdiff1 : (A₁ - E₁).PosSemidef := by
    have hneg : -(B₀ - B₁) = B₁ - B₀ := by abel
    simpa [A₁, E₁, hneg, Matrix.mul_sub, Matrix.sub_mul] using
      negProj_mul_negM_mul_negProj_posSemidef hM
  have hE₀_le : frobSq E₀ ≤ (A₀ * E₀).trace := by
    have htr : 0 ≤ ((A₀ - E₀) * E₀).trace := trace_mul_nonneg hdiff0 hE₀P
    rw [Matrix.sub_mul, Matrix.trace_sub, ← frobSq_symm E₀ hE₀P.isHermitian] at htr
    linarith
  have hE₁_le : frobSq E₁ ≤ (A₁ * E₁).trace := by
    have htr : 0 ≤ ((A₁ - E₁) * E₁).trace := trace_mul_nonneg hdiff1 hE₁P
    rw [Matrix.sub_mul, Matrix.trace_sub, ← frobSq_symm E₁ hE₁P.isHermitian] at htr
    linarith
  have hB₀_sq : frobSq B₀ = frobSq A₀ + frobSq E₁ + 2 * frobSq W := by
    rw [frobSq_symm B₀ hB₀.isHermitian,
      trace_block_decomp hP₀T hP₁T hP₀₂ hP₁₂ hsum h01 h10 hB₀T hB₀T,
      ← frobSq_symm A₀ hA₀P.isHermitian, ← frobSq_symm E₁ hE₁P.isHermitian]
    rfl
  have hB₁_sq : frobSq B₁ = frobSq E₀ + frobSq A₁ + 2 * frobSq W := by
    rw [frobSq_symm B₁ hB₁.isHermitian,
      trace_block_decomp hP₀T hP₁T hP₀₂ hP₁₂ hsum h01 h10 hB₁T hB₁T,
      ← frobSq_symm E₀ hE₀P.isHermitian, ← frobSq_symm A₁ hA₁P.isHermitian, hW]
    rfl
  have htr01 : (B₀ * B₁).trace = (A₀ * E₀).trace + (A₁ * E₁).trace + 2 * frobSq W := by
    rw [trace_block_decomp hP₀T hP₁T hP₀₂ hP₁₂ hsum h01 h10 hB₀T hB₁T, hW,
      Matrix.trace_mul_comm E₁ A₁]
    rfl
  have hC₀ : frobSq (P₀ * (B₀ + lam • B₁) * P₀) =
      frobSq A₀ + lam ^ 2 * frobSq E₀ + 2 * lam * (A₀ * E₀).trace := by
    have heq : P₀ * (B₀ + lam • B₁) * P₀ = A₀ + lam • E₀ := by
      simp [A₀, E₀, Matrix.mul_add, Matrix.add_mul]
    rw [heq, frobSq_add, frobSq_smul, frobInner_smul_right, frobInner_symm_left A₀ E₀ hA₀P.isHermitian]
    ring
  have hC₁ : frobSq (P₁ * (B₁ + lam • B₀) * P₁) =
      frobSq A₁ + lam ^ 2 * frobSq E₁ + 2 * lam * (A₁ * E₁).trace := by
    have heq : P₁ * (B₁ + lam • B₀) * P₁ = A₁ + lam • E₁ := by
      simp [A₁, E₁, Matrix.mul_add, Matrix.add_mul]
    rw [heq, frobSq_add, frobSq_smul, frobInner_smul_right, frobInner_symm_left A₁ E₁ hA₁P.isHermitian]
    ring
  have hW_nonneg : 0 ≤ frobSq W := frobSq_nonneg W
  have h1 : 0 ≤ (lam ^ 2 - 1) * ((A₀ * E₀).trace - frobSq E₀) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h2 : 0 ≤ (lam ^ 2 - 1) * ((A₁ * E₁).trace - frobSq E₁) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h3 : 0 ≤ (lam ^ 2 + 2 * lam - 1) * frobSq W :=
    mul_nonneg (by nlinarith) hW_nonneg
  rw [hC₀, hC₁, hB₀_sq, hB₁_sq, htr01]
  linarith

end Helstrom

end ExponentialPsdRankLifting
