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

public import ExponentialPsdRankLifting.Normalization
public import ExponentialPsdRankLifting.Decomposition
public import ExponentialPsdRankLifting.ConeSeparation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Main SDP Lifting Theorem (Lemma 3.1 & Theorem 1.2)

Follows Section 3 and Section 4.1 of `sdp_lifting.tex` verbatim:
1. **Elementary binomial bounds (Lemma 3.1):** `binomial_prefix_bound`, `monomCount_2d_sub_2_le`,
   and `binomial_tail_bound`.
2. **Direct Frobenius tail bound:** replaces the old directional eigenvector-shell argument with
   a short proof using cyclic invariance `‖Xᵀ X‖_F = ‖X Xᵀ‖_F`, Cauchy–Schwarz, and `(P3)`.
3. **Ratio bound (`lifting_ratio_bound`):** combines `isotropic_normalization` (Lemma 4.2),
   `n_coord_decomp_normalized` (Proposition 4.4), `sos_separation` (Lemma 4.5), and the
   one-line quadratic contradiction `t ≤ η/3 ⟹ 2t + t² ≤ 3t ≤ η` to get
   `η² < 9 * V_{2d-2}² * T_d * r`.
4. **Main Lifting Theorem (Theorem 1.2):** `main_lifting_theorem_exp`, `main_lifting_theorem`
   (with explicit constants `C = 32`, `c₁ = 1/8`, `c₂ = 2`), and the existential wrapper
   `theorem_1_2`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ExponentialPsdRankLifting

section BinomialBounds

lemma monomCount_ge_one (n m : ℕ) : 1 ≤ monomCount n m := by
  unfold monomCount
  have h0 : (0 : ℕ) ∈ Finset.range (min m n + 1) := by simp
  have hle : (Nat.choose n 0 : ℝ) ≤
      ∑ j ∈ Finset.range (min m n + 1), (Nat.choose n j : ℝ) :=
    Finset.single_le_sum (fun j _ => Nat.cast_nonneg _) h0
  simpa using hle

lemma monomCount_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    monomCount n m₁ ≤ monomCount n m₂ := by
  unfold monomCount
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun _ _ _ => Nat.cast_nonneg _

lemma monomCount_le_two_pow (n m : ℕ) : monomCount n m ≤ (2 : ℝ) ^ n := by
  unfold monomCount
  have hsub : Finset.range (min m n + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  calc
    ∑ j ∈ Finset.range (min m n + 1), (Nat.choose n j : ℝ)
        ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ = ((∑ j ∈ Finset.range (n + 1), Nat.choose n j : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ = ((2 ^ n : ℕ) : ℝ) := by rw [Nat.sum_range_choose]
    _ = (2 : ℝ) ^ n := by norm_cast

/-- **Lemma 3.1(1a):** for `1 ≤ m ≤ n`, `V_m ≤ (e n / m)^m`. -/
lemma binomial_prefix_bound {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    monomCount n m ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  unfold monomCount
  rw [min_eq_left hmn]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (m : ℝ) / (n : ℝ)
  have hx_pos : 0 < x := div_pos hm_pos hn_pos
  have hx_le : x ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hmn)
  have hmul : x ^ m * ∑ j ∈ Finset.range (m + 1), (Nat.choose n j : ℝ) ≤ (Real.exp 1) ^ m := by
    calc
      x ^ m * ∑ j ∈ Finset.range (m + 1), (Nat.choose n j : ℝ)
          = ∑ j ∈ Finset.range (m + 1), (Nat.choose n j : ℝ) * x ^ m := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ ∑ j ∈ Finset.range (m + 1), (Nat.choose n j : ℝ) * x ^ j := by
            apply Finset.sum_le_sum; intro j hj
            rw [Finset.mem_range] at hj
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hx_pos.le hx_le (by omega)) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * x ^ j := by
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le j)
      _ = (x + 1) ^ n := by
            rw [add_pow]
            apply Finset.sum_congr rfl; intro j _
            simp only [one_pow, mul_one]; ring
      _ ≤ (Real.exp x) ^ n :=
            pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) n
      _ = Real.exp ((n : ℝ) * x) := (Real.exp_nat_mul x n).symm
      _ = Real.exp (m : ℝ) := by congr 1; unfold x; field_simp
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
  have hx_pow_pos : 0 < x ^ m := pow_pos hx_pos m
  have hdiv : ∑ j ∈ Finset.range (m + 1), (Nat.choose n j : ℝ) ≤ (Real.exp 1) ^ m / x ^ m :=
    (le_div_iff₀ hx_pow_pos).mpr (by linarith)
  refine hdiv.trans_eq ?_
  rw [← div_pow]; congr 1; unfold x; field_simp

/-- **Lemma 3.1(1b):** for `1 ≤ d ≤ n`, `V_{2d-2} ≤ (2 e n / d)^{2d}`. -/
lemma monomCount_2d_sub_2_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    monomCount n (2 * (d - 1)) ≤ (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ (2 * d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have he_ge : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  by_cases h2d : 2 * d ≤ n
  · calc
      monomCount n (2 * (d - 1))
          ≤ monomCount n (2 * d) := monomCount_mono (by omega)
      _ ≤ (Real.exp 1 * (n : ℝ) / ((2 * d : ℕ) : ℝ)) ^ (2 * d) :=
            binomial_prefix_bound (by omega) h2d
      _ ≤ (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ (2 * d) := by
            apply pow_le_pow_left₀ (by positivity)
            push_cast
            have hnum : 0 ≤ Real.exp 1 * (n : ℝ) := by positivity
            rw [div_le_div_iff₀ (by positivity) hd_pos]
            nlinarith
  · have hnd : n ≤ 2 * d := by omega
    calc
      monomCount n (2 * (d - 1))
          ≤ (2 : ℝ) ^ n := monomCount_le_two_pow n _
      _ ≤ (2 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) hnd
      _ ≤ (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ (2 * d) := by
            apply pow_le_pow_left₀ (by norm_num)
            have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
            rw [le_div_iff₀ hd_pos]
            nlinarith

/-- **Lemma 3.1(2):** for `1 ≤ d ≤ n` and `0 < κ ≤ d / n`,
`∑_{s=d}^n C(n, s) κ^s ≤ (e n κ / d)^d`. -/
lemma binomial_tail_bound {n d : ℕ} {κ : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hκ : 0 < κ) (hκ_le : κ ≤ (d : ℝ) / (n : ℝ)) :
    ∑ s ∈ Finset.Icc d n, (Nat.choose n s : ℝ) * κ ^ s ≤
      (Real.exp 1 * (n : ℝ) * κ / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (d : ℝ) / ((n : ℝ) * κ)
  have ht_ge_one : 1 ≤ t := by
    unfold t
    rw [one_le_div (by positivity)]
    have h := (le_div_iff₀ hn_pos).mp hκ_le
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
  have hmul : t ^ d * ∑ s ∈ Finset.Icc d n, (Nat.choose n s : ℝ) * κ ^ s ≤ (Real.exp 1) ^ d := by
    calc
      t ^ d * ∑ s ∈ Finset.Icc d n, (Nat.choose n s : ℝ) * κ ^ s
          = ∑ s ∈ Finset.Icc d n, (Nat.choose n s : ℝ) * (t ^ d * κ ^ s) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
      _ ≤ ∑ s ∈ Finset.Icc d n, (Nat.choose n s : ℝ) * (t * κ) ^ s := by
            apply Finset.sum_le_sum; intro s hs
            rw [Finset.mem_Icc] at hs
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht_ge_one hs.1) (pow_nonneg hκ.le s))
              (Nat.cast_nonneg _)
      _ ≤ ∑ s ∈ Finset.range (n + 1), (Nat.choose n s : ℝ) * (t * κ) ^ s := by
            have hsub : Finset.Icc d n ⊆ Finset.range (n + 1) := by
              intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) s)
      _ = (t * κ + 1) ^ n := by
            rw [add_pow]
            apply Finset.sum_congr rfl; intro s _
            simp only [one_pow, mul_one]; ring
      _ ≤ (Real.exp (t * κ)) ^ n :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (t * κ)) n
      _ = Real.exp ((n : ℝ) * (t * κ)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (d : ℝ) := by congr 1; unfold t; field_simp
      _ = (Real.exp 1) ^ d := by rw [← Real.exp_nat_mul, mul_one]
  have ht_pow_pos : 0 < t ^ d := pow_pos ht_pos d
  have hdiv : ∑ s ∈ Finset.Icc d n, (Nat.choose n s : ℝ) * κ ^ s ≤ (Real.exp 1) ^ d / t ^ d :=
    (le_div_iff₀ ht_pow_pos).mpr (by linarith)
  refine hdiv.trans_eq ?_
  rw [← div_pow]; congr 1; unfold t; field_simp

end BinomialBounds

section FrobeniusTailBound

/-- Fourier tail norm `T_d := (∑_{s=d}^n C(n, s) (2 / q)^s)^{1/2}`. -/
noncomputable def tailNorm (n m d : ℕ) : ℝ :=
  Real.sqrt (∑ s ∈ Finset.Icc d n, (Nat.choose n s : ℝ) * (2 / qReal m) ^ s)

lemma tailNorm_nonneg (n m d : ℕ) : 0 ≤ tailNorm n m d := Real.sqrt_nonneg _

lemma tailNorm_sq (n m d : ℕ) :
    (tailNorm n m d) ^ 2 = ∑ s ∈ Finset.Icc d n, (Nat.choose n s : ℝ) * (2 / qReal m) ^ s := by
  unfold tailNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun s _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by have := qReal_pos m; positivity) s))

lemma sum_inv_lambda_sq_weight_ge (n m d : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : Cube n => d ≤ weight p),
        ((gadgetLambda m ^ weight p)⁻¹) ^ 2 = (tailNorm n m d) ^ 2 := by
  rw [tailNorm_sq]
  have hbi : Finset.univ.filter (fun p : Cube n => d ≤ weight p) =
      (Finset.Icc d n).biUnion (fun s => Finset.univ.filter (fun p : Cube n => weight p = s)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro hp; exact ⟨weight p, ⟨hp, weight_le p⟩, rfl⟩
    · rintro ⟨s, ⟨hds, _⟩, rfl⟩; exact hds
  rw [hbi, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro s _
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : Cube n => weight p = s),
        ((gadgetLambda m ^ weight p)⁻¹) ^ 2 = (2 / qReal m) ^ s := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
      rw [inv_pow, ← pow_mul, mul_comm s 2, pow_mul, gadgetLambda_sq m, ← inv_pow]
      congr 1; field_simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hEq : Finset.univ.filter (fun p : Cube n => hammingDist (fun _ => false) p = s) =
        Finset.univ.filter (fun p : Cube n => weight p = s) := by
      ext p; rw [Finset.mem_filter, Finset.mem_filter]
      have h0 : cubeXor (fun _ : Fin n => false) p = p := by ext i; simp [cubeXor]
      simp [hammingDist, h0]
    rw [← hEq]
    exact_mod_cast card_hammingShell (fun _ => false) s
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Direct Frobenius Cauchy–Schwarz bound: `Tr(Xᵀ X G) ≤ ‖X Xᵀ‖_F ‖G‖_F`. -/
lemma trace_transpose_mul_self_mul_le {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (X : Matrix ι ρ ℝ) (G : Matrix ρ ρ ℝ) :
    (Xᵀ * X * G).trace ≤ frobNorm (X * Xᵀ) * frobNorm G := by
  have htr : (Xᵀ * X * G).trace = frobInner (Xᵀ * X) G := by
    unfold frobInner
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr]
  have hcs_sq : (frobInner (Xᵀ * X) G) ^ 2 ≤ frobSq (Xᵀ * X) * frobSq G := by
    rw [frobInner_eq_sum, frobSq_eq_sum, frobSq_eq_sum,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ab : ρ × ρ => (Xᵀ * X) ab.1 ab.2) (fun ab : ρ × ρ => G ab.1 ab.2)
  have hle : frobInner (Xᵀ * X) G ≤ Real.sqrt (frobSq (Xᵀ * X) * frobSq G) := by
    have := Real.sqrt_le_sqrt hcs_sq
    exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at this)
  rw [Real.sqrt_mul (frobSq_nonneg _), frobSq_transpose_mul_self_eq X] at hle
  exact hle

/-- **Direct 2-line Frobenius tail bound (Proof of Theorem 1.2, Step 3):**
for any branch `H : Cube n → Matrix ι ρ ℝ` and `G : Matrix ρ ρ ℝ`,
`∑_{|p| > k} Tr(Ĥ(p)ᵀ Ĥ(p) G) ≤ T_{k+1} ‖G‖_F ‖𝒞(H)‖_F`. -/
lemma branch_tail_bound {n m k : ℕ} {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (H : Cube n → Matrix ι ρ ℝ) (G : Matrix ρ ρ ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Cube n => k + 1 ≤ weight p),
        ((matHat H p)ᵀ * matHat H p * G).trace ≤
      tailNorm n m (k + 1) * frobNorm G * frobNorm (weightedGram m H) := by
  let S : Finset (Cube n) := Finset.univ.filter (fun p : Cube n => k + 1 ≤ weight p)
  let M : Cube n → Matrix ι ι ℝ := fun p =>
    (gadgetLambda m ^ weight p) • (matHat H p * (matHat H p)ᵀ)
  have hM_psd : ∀ p, (M p).PosSemidef := fun p => by
    have h := Matrix.posSemidef_self_mul_conjTranspose (matHat H p)
    rw [conjTranspose_eq_transpose_real] at h
    exact h.smul (pow_nonneg (gadgetLambda_pos m).le _)
  have hterm : ∀ p ∈ S,
      ((matHat H p)ᵀ * matHat H p * G).trace ≤
        frobNorm G * ((gadgetLambda m ^ weight p)⁻¹ * frobNorm (M p)) := by
    intro p _
    have h1 := trace_transpose_mul_self_mul_le (matHat H p) G
    have hlam_pos : 0 < gadgetLambda m ^ weight p := pow_pos (gadgetLambda_pos m) _
    have hnorm : frobNorm (M p) = gadgetLambda m ^ weight p * frobNorm (matHat H p * (matHat H p)ᵀ) := by
      unfold frobNorm M
      rw [frobSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le]
    rw [hnorm]
    have hcancel : (gadgetLambda m ^ weight p)⁻¹ *
        (gadgetLambda m ^ weight p * frobNorm (matHat H p * (matHat H p)ᵀ)) =
        frobNorm (matHat H p * (matHat H p)ᵀ) := by
      field_simp [hlam_pos.ne']
    rw [hcancel]
    linarith
  have hsum_le : ∑ p ∈ S, ((matHat H p)ᵀ * matHat H p * G).trace ≤
      frobNorm G * ∑ p ∈ S, (gadgetLambda m ^ weight p)⁻¹ * frobNorm (M p) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  -- Apply Cauchy–Schwarz over `S` and `(P3)` `∑_p ‖M p‖_F² ≤ ‖𝒞(H)‖_F²`.
  have hcs_sq : (∑ p ∈ S, (gadgetLambda m ^ weight p)⁻¹ * frobNorm (M p)) ^ 2 ≤
      (tailNorm n m (k + 1)) ^ 2 * frobSq (weightedGram m H) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun p => (gadgetLambda m ^ weight p)⁻¹) (fun p => frobNorm (M p))
    have h1 : ∑ p ∈ S, ((gadgetLambda m ^ weight p)⁻¹) ^ 2 = (tailNorm n m (k + 1)) ^ 2 :=
      sum_inv_lambda_sq_weight_ge n m (k + 1)
    have h2 : ∑ p ∈ S, (frobNorm (M p)) ^ 2 ≤ frobSq (weightedGram m H) := by
      simp_rw [frobNorm_sq]
      calc
        ∑ p ∈ S, frobSq (M p)
            ≤ ∑ p : Cube n, frobSq (M p) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                fun p _ _ => frobSq_nonneg _
        _ ≤ frobSq (∑ p : Cube n, M p) := sum_frobSq_le_frobSq_sum Finset.univ M fun p _ => hM_psd p
        _ = frobSq (weightedGram m H) := rfl
    rw [h1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hcs : ∑ p ∈ S, (gadgetLambda m ^ weight p)⁻¹ * frobNorm (M p) ≤
      tailNorm n m (k + 1) * frobNorm (weightedGram m H) := by
    have h := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (tailNorm_nonneg n m (k + 1))] at h
    exact (le_abs_self _).trans h
  calc
    ∑ p ∈ S, ((matHat H p)ᵀ * matHat H p * G).trace
        ≤ frobNorm G * ∑ p ∈ S, (gadgetLambda m ^ weight p)⁻¹ * frobNorm (M p) := hsum_le
    _ ≤ frobNorm G * (tailNorm n m (k + 1) * frobNorm (weightedGram m H)) :=
          mul_le_mul_of_nonneg_left hcs (frobNorm_nonneg _)
    _ = tailNorm n m (k + 1) * frobNorm G * frobNorm (weightedGram m H) := by ring

end FrobeniusTailBound

section MatrixFourierHelpers

lemma mat_fourier_inversion {n : ℕ} {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (H : Cube n → Matrix ι ρ ℝ) (z : Cube n) :
    ∑ p : Cube n, (chi p z) • matHat H p = H z := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matHat]
  have hcomm : ∑ p : Cube n, chi p z * fhat (fun w => H w i j) p =
      ∑ p : Cube n, fhat (fun w => H w i j) p * chi p z :=
    Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hcomm, fourier_inversion]

lemma matHat_mul_right {n : ℕ} {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ]
    (H : Cube n → Matrix ι ρ ℝ) (M : Matrix ρ κ ℝ) (p : Cube n) :
    matHat (fun z => H z * M) p = matHat H p * M := by
  ext i j
  simp only [matHat, Matrix.mul_apply, fhat, cubeExp]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  have h1 : ∑ z : Cube n, H z i a * M a j * chi p z =
      (∑ z : Cube n, H z i a * chi p z) * M a j := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro z _; ring
  rw [h1]; ring

lemma mat_parseval {n : ℕ} {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ]
    (H : Cube n → Matrix ι ρ ℝ) (M : Matrix ρ κ ℝ) :
    cubeExp (fun z => frobSq (H z * M)) = ∑ p : Cube n, frobSq (matHat H p * M) := by
  have h1 : ∀ z, frobSq (H z * M) = ∑ i : ι, ∑ j : κ, ((H z * M) i j) ^ 2 :=
    fun z => frobSq_eq_sum _
  simp_rw [h1]
  unfold cubeExp
  rw [Finset.sum_comm, Finset.mul_sum]
  have hinner : ∀ i : ι,
      ((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, ∑ j : κ, ((H z * M) i j) ^ 2 =
        ∑ j : κ, ∑ p : Cube n, ((matHat H p * M) i j) ^ 2 := by
    intro i
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have hp := parseval (fun z => (H z * M) i j)
    have hcoeff : ∀ p, fhat (fun z => (H z * M) i j) p = (matHat H p * M) i j := fun p => by
      have := congr_fun (congr_fun (matHat_mul_right H M p) i) j
      simpa [matHat] using this
    simp_rw [hcoeff] at hp
    exact hp
  simp_rw [hinner]
  calc
    ∑ i : ι, ∑ j : κ, ∑ p : Cube n, ((matHat H p * M) i j) ^ 2
        = ∑ i : ι, ∑ p : Cube n, ∑ j : κ, ((matHat H p * M) i j) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p : Cube n, ∑ i : ι, ∑ j : κ, ((matHat H p * M) i j) ^ 2 := Finset.sum_comm
    _ = ∑ p : Cube n, frobSq (matHat H p * M) :=
          Finset.sum_congr rfl fun p _ => (frobSq_eq_sum (matHat H p * M)).symm

lemma matHat_fourierSum {n : ℕ} {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (S : Finset (Cube n)) (X : Cube n → Matrix ι ρ ℝ) (q : Cube n) :
    matHat (fun z => ∑ p ∈ S, (chi p z) • X p) q = if q ∈ S then X q else 0 := by
  ext i j
  simp only [matHat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, fhat, cubeExp]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ p ∈ S,
      ((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, chi p z * X p i j * chi q z =
        if p = q then X p i j else 0 := by
    intro p _
    have h1 : ((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, chi p z * X p i j * chi q z =
        X p i j * cubeExp (fun z => chi p z * chi q z) := by
      unfold cubeExp
      have h2 : ∑ z : Cube n, chi p z * X p i j * chi q z =
          X p i j * ∑ z : Cube n, chi p z * chi q z := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      rw [h2]; ring
    rw [h1, cubeExp_chi_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : q ∈ S <;> simp [hq]

lemma isSos_finset_sum {α : Type*} {n k : ℕ} (S : Finset α)
    (g : α → Cube n → ℝ) (hg : ∀ a ∈ S, IsSos k (g a)) :
    IsSos k (fun z => ∑ a ∈ S, g a z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩
  | @insert a S ha ih =>
    have hfun : (fun z => ∑ b ∈ insert a S, g b z) = fun z => g a z + ∑ b ∈ S, g b z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact isSos_add (hg a (Finset.mem_insert_self a S))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

lemma degLe_finset_sum {α : Type*} {n k : ℕ} (S : Finset α)
    (g : α → Cube n → ℝ) (hg : ∀ a ∈ S, DegLe k (g a)) :
    DegLe k (fun z => ∑ a ∈ S, g a z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using degLe_const k (0 : ℝ)
  | @insert a S ha ih =>
    have hfun : (fun z => ∑ b ∈ insert a S, g b z) = fun z => g a z + ∑ b ∈ S, g b z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact degLe_add (hg a (Finset.mem_insert_self a S))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

lemma abs_sum_frobSq_sub_le {α ι ρ : Type*} [Fintype α] [Fintype ι] [Fintype ρ]
    (U V : α → Matrix ι ρ ℝ) :
    |(∑ u : α, frobSq (U u)) - (∑ u : α, frobSq (U u + V u))| ≤
      2 * Real.sqrt ((∑ u : α, frobSq (U u + V u)) * (∑ u : α, frobSq (V u))) +
        (∑ u : α, frobSq (V u)) := by
  have hdiff : (∑ u : α, frobSq (U u)) - (∑ u : α, frobSq (U u + V u)) =
      (∑ u : α, frobSq (V u)) - 2 * (∑ u : α, frobInner (U u + V u) (V u)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _
    have h1 := frobSq_add (U u) (V u)
    have h2 : frobInner (U u + V u) (V u) = frobInner (U u) (V u) + frobSq (V u) := by
      rw [frobInner_eq_sum, frobInner_eq_sum, frobSq_eq_sum]
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, sq]
    linarith
  rw [hdiff]
  have hcs_sq : (∑ u : α, frobInner (U u + V u) (V u)) ^ 2 ≤
      (∑ u : α, frobSq (U u + V u)) * (∑ u : α, frobSq (V u)) := by
    have hlin : ∑ u : α, frobInner (U u + V u) (V u) =
        ∑ p : α × ι × ρ, (U p.1 + V p.1) p.2.1 p.2.2 * V p.1 p.2.1 p.2.2 := by
      simp_rw [frobInner_eq_sum]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro _ _
      rw [Fintype.sum_prod_type]
    have hsq1 : ∑ u : α, frobSq (U u + V u) =
        ∑ p : α × ι × ρ, ((U p.1 + V p.1) p.2.1 p.2.2) ^ 2 := by
      simp_rw [frobSq_eq_sum]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro _ _
      rw [Fintype.sum_prod_type]
    have hsq2 : ∑ u : α, frobSq (V u) =
        ∑ p : α × ι × ρ, (V p.1 p.2.1 p.2.2) ^ 2 := by
      simp_rw [frobSq_eq_sum]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro _ _
      rw [Fintype.sum_prod_type]
    rw [hlin, hsq1, hsq2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : α × ι × ρ => (U p.1 + V p.1) p.2.1 p.2.2)
      (fun p : α × ι × ρ => V p.1 p.2.1 p.2.2)
  have hcs_abs : |∑ u : α, frobInner (U u + V u) (V u)| ≤
      Real.sqrt ((∑ u : α, frobSq (U u + V u)) * (∑ u : α, frobSq (V u))) := by
    have := Real.sqrt_le_sqrt hcs_sq
    rwa [Real.sqrt_sq_eq_abs] at this
  have hV_nn : 0 ≤ ∑ u : α, frobSq (V u) := Finset.sum_nonneg fun _ _ => frobSq_nonneg _
  have htri := abs_sub (∑ u : α, frobSq (V u)) (2 * ∑ u : α, frobInner (U u + V u) (V u))
  rw [abs_of_nonneg hV_nn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  linarith

lemma frobSq_mul_psdSqrt_eq_trace {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ι ρ ℝ) {G : Matrix ρ ρ ℝ} (hG : G.PosSemidef) :
    frobSq (X * psdSqrt hG) = (Xᵀ * X * G).trace := by
  have hGT : (psdSqrt hG)ᵀ = psdSqrt hG := isHermitian_transpose_eq (psdSqrt_isHermitian hG)
  unfold frobSq frobInner
  rw [Matrix.transpose_mul, hGT]
  calc
    (psdSqrt hG * Xᵀ * (X * psdSqrt hG)).trace
        = (Xᵀ * (X * psdSqrt hG) * psdSqrt hG).trace := by
          rw [Matrix.mul_assoc (psdSqrt hG) Xᵀ _, Matrix.trace_mul_comm (psdSqrt hG) _]
    _ = (Xᵀ * X * (psdSqrt hG * psdSqrt hG)).trace := by simp only [Matrix.mul_assoc]
    _ = (Xᵀ * X * G).trace := by rw [psdSqrt_mul_self hG]

end MatrixFourierHelpers

section RatioBound

/-- Steps 1–3 of the proof of Theorem 1.2: produce `h ∈ Σ_k` and `Δ ≥ 0` approximating `f`
pointwise with mean tail `𝔼[Δ] ≤ r * T_{k+1}`. -/
lemma exists_sos_approx {n m k r : ℕ} {f : Cube n → ℝ}
    (hf_exp : cubeExp f = 1) (hfact : HasPsdFact r (liftedMatrix (m := m) f)) :
    ∃ (h Δ : Cube n → ℝ),
      IsSos k h ∧
      (∀ z, 0 ≤ Δ z) ∧
      (∀ z, |h z - f z| ≤ 2 * Real.sqrt (f z * Δ z) + Δ z) ∧
      cubeExp Δ ≤ (r : ℝ) * tailNorm n m (k + 1) := by
  let nf := isotropic_normalization hf_exp hfact
  obtain ⟨H, hH_fiber, hH_pot⟩ :=
    n_coord_decomp_normalized (m := m) nf.F nf.F_psd nf.frobSq_F_le
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hqn_pos : 0 < qReal m ^ n := pow_pos (qReal_pos m) n
  let Hlow : Cube n → (Fin n → GadgetDom m) → Cube n → Matrix (BlockIdx m nf.ρ n) nf.ρ ℝ :=
    fun u y z =>
      ∑ p ∈ Finset.univ.filter (fun p : Cube n => weight p ≤ k), (chi p z) • matHat (H u y) p
  let Hhigh : Cube n → (Fin n → GadgetDom m) → Cube n → Matrix (BlockIdx m nf.ρ n) nf.ρ ℝ :=
    fun u y z =>
      ∑ p ∈ Finset.univ.filter (fun p : Cube n => k < weight p), (chi p z) • matHat (H u y) p
  have hH_split : ∀ u y z, Hlow u y z + Hhigh u y z = H u y z := by
    intro u y z
    rw [← mat_fourier_inversion (H u y) z]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Cube n))
      (fun p : Cube n => weight p ≤ k) (fun p => (chi p z) • matHat (H u y) p)
    simpa [Hlow, Hhigh, not_le] using hpart
  let hy : (Fin n → GadgetDom m) → Cube n → ℝ :=
    fun y z => ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n, frobSq (Hlow u y z * psdSqrt (nf.G_psd y))
  let Δy : (Fin n → GadgetDom m) → Cube n → ℝ :=
    fun y z => ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n, frobSq (Hhigh u y z * psdSqrt (nf.G_psd y))
  -- Step 1(a): `hy y ∈ Σ_k` (no `χ_u` unshifting needed since `weightedGram` is unshifted!).
  have hhy_sos : ∀ y, IsSos k (hy y) := by
    intro y
    refine isSos_smul (inv_nonneg.mpr h2n_pos.le) ?_
    refine isSos_finset_sum Finset.univ _ fun u _ => ?_
    have hrew : (fun z => frobSq (Hlow u y z * psdSqrt (nf.G_psd y))) =
        fun z => ∑ i : BlockIdx m nf.ρ n, ∑ j : nf.ρ,
          ((Hlow u y z * psdSqrt (nf.G_psd y)) i j) ^ 2 := by
      ext z; exact frobSq_eq_sum _
    rw [hrew]
    refine isSos_finset_sum Finset.univ _ fun i _ =>
      isSos_finset_sum Finset.univ _ fun j _ => isSos_sq ?_
    have hentry : (fun z => (Hlow u y z * psdSqrt (nf.G_psd y)) i j) =
        fun z => ∑ p ∈ Finset.univ.filter (fun p : Cube n => weight p ≤ k),
          ((matHat (H u y) p * psdSqrt (nf.G_psd y)) i j) * chi p z := by
      ext z
      have hmul : Hlow u y z * psdSqrt (nf.G_psd y) =
          ∑ p ∈ Finset.univ.filter (fun p : Cube n => weight p ≤ k),
            (chi p z) • (matHat (H u y) p * psdSqrt (nf.G_psd y)) := by
        unfold Hlow; rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun p _ => Matrix.smul_mul _ _ _
      rw [hmul]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hentry]
    exact degLe_finset_sum _ _ fun p hp => degLe_smul _ (degLe_chi (Finset.mem_filter.mp hp).2)
  -- Step 1(b): Exact fiber average `𝔼_u[‖H_u(z; y) G_y^{1/2}‖_F²] = f(z)`.
  have hfiber_f : ∀ y z,
      ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n, frobSq (H u y z * psdSqrt (nf.G_psd y)) = f z := by
    intro y z
    simp_rw [frobSq_mul_psdSqrt_eq_trace, ← Matrix.trace_sum, ← Finset.sum_mul]
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hH_fiber y z,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x => liftCoord x y = z),
        (nf.F x * nf.G y).trace = f z := by
      intro x hx
      rw [nf.factor_eq x y, liftedMatrix, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_col_fiber_n y z,
      ← mul_assoc, ← mul_pow]
    have hq : qReal m ≠ 0 := (qReal_pos m).ne'
    have h1 : (2 / qReal m) * (qReal m / 2) = 1 := by field_simp
    rw [h1, one_pow, one_mul]
  -- Step 2: Pointwise error `|hy y z - f z| ≤ 2 √(f z * Δy y z) + Δy y z`.
  have hpw : ∀ y z, |hy y z - f z| ≤ 2 * Real.sqrt (f z * Δy y z) + Δy y z := by
    intro y z
    have hsum_eq : ∀ u, Hlow u y z * psdSqrt (nf.G_psd y) + Hhigh u y z * psdSqrt (nf.G_psd y) =
        H u y z * psdSqrt (nf.G_psd y) := fun u => by rw [← Matrix.add_mul, hH_split u y z]
    have htri := abs_sum_frobSq_sub_le
      (fun u => Hlow u y z * psdSqrt (nf.G_psd y))
      (fun u => Hhigh u y z * psdSqrt (nf.G_psd y))
    simp_rw [hsum_eq] at htri
    have hsf : ∑ u : Cube n, frobSq (H u y z * psdSqrt (nf.G_psd y)) = (2 : ℝ) ^ n * f z := by
      have := hfiber_f y z; field_simp at this ⊢; linarith
    have hsΔ : ∑ u : Cube n, frobSq (Hhigh u y z * psdSqrt (nf.G_psd y)) = (2 : ℝ) ^ n * Δy y z := by
      dsimp only [Δy]; field_simp
    have hdiff : hy y z - f z =
        ((2 : ℝ) ^ n)⁻¹ * ((∑ u, frobSq (Hlow u y z * psdSqrt (nf.G_psd y))) -
          (∑ u, frobSq (H u y z * psdSqrt (nf.G_psd y)))) := by
      rw [← hfiber_f y z]; dsimp only [hy]; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr h2n_pos)]
    calc
      ((2 : ℝ) ^ n)⁻¹ * |(∑ u, frobSq (Hlow u y z * psdSqrt (nf.G_psd y))) -
          (∑ u, frobSq (H u y z * psdSqrt (nf.G_psd y)))|
          ≤ ((2 : ℝ) ^ n)⁻¹ * (2 * Real.sqrt (((2 : ℝ) ^ n * f z) * ((2 : ℝ) ^ n * Δy y z)) +
              (2 : ℝ) ^ n * Δy y z) := by
            rw [hsf, hsΔ] at htri
            rw [hsf]
            exact mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr h2n_pos.le)
      _ = 2 * Real.sqrt (f z * Δy y z) + Δy y z := by
            have hmul : ((2 : ℝ) ^ n * f z) * ((2 : ℝ) ^ n * Δy y z) =
                ((2 : ℝ) ^ n) ^ 2 * (f z * Δy y z) := by ring
            rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2n_pos.le]
            field_simp
  -- Step 3: Mean tail bound via Parseval + `branch_tail_bound`.
  let eC : (Fin n → GadgetDom m) → ℝ :=
    fun y => ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n, frobNorm (weightedGram m (H u y))
  have hΔ_bound : ∀ y,
      cubeExp (Δy y) ≤ tailNorm n m (k + 1) * frobNorm (nf.G y) * eC y := by
    intro y
    have hpar : cubeExp (Δy y) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n,
          ∑ p ∈ Finset.univ.filter (fun p : Cube n => k + 1 ≤ weight p),
            ((matHat (H u y) p)ᵀ * matHat (H u y) p * nf.G y).trace := by
      change cubeExp (fun z => ((2 : ℝ) ^ n)⁻¹ *
        ∑ u : Cube n, frobSq (Hhigh u y z * psdSqrt (nf.G_psd y))) = _
      rw [cubeExp_smul]
      congr 1
      have hcomm : cubeExp (fun z => ∑ u : Cube n, frobSq (Hhigh u y z * psdSqrt (nf.G_psd y))) =
          ∑ u : Cube n, cubeExp (fun z => frobSq (Hhigh u y z * psdSqrt (nf.G_psd y))) := by
        unfold cubeExp; rw [Finset.sum_comm, Finset.mul_sum]
      rw [hcomm]
      apply Finset.sum_congr rfl; intro u _
      rw [mat_parseval (Hhigh u y) (psdSqrt (nf.G_psd y))]
      have hhat : ∀ p : Cube n,
          matHat (Hhigh u y) p = if k < weight p then matHat (H u y) p else 0 := fun p => by
        simpa [Hhigh] using matHat_fourierSum
          (Finset.univ.filter (fun p : Cube n => k < weight p)) (fun p => matHat (H u y) p) p
      simp_rw [hhat]
      have hfilt : ∑ p : Cube n,
            frobSq ((if k < weight p then matHat (H u y) p else 0) * psdSqrt (nf.G_psd y)) =
          ∑ p ∈ Finset.univ.filter (fun p : Cube n => k + 1 ≤ weight p),
            frobSq (matHat (H u y) p * psdSqrt (nf.G_psd y)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro p _
        by_cases hp : k < weight p
        · have hp' : k + 1 ≤ weight p := hp; simp [hp, hp']
        · have hp' : ¬ k + 1 ≤ weight p := hp; simp [hp, hp', frobSq_eq_sum]
      rw [hfilt]
      exact Finset.sum_congr rfl fun p _ => frobSq_mul_psdSqrt_eq_trace _ (nf.G_psd y)
    rw [hpar]
    calc
      ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n,
          ∑ p ∈ Finset.univ.filter (fun p : Cube n => k + 1 ≤ weight p),
            ((matHat (H u y) p)ᵀ * matHat (H u y) p * nf.G y).trace
          ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n,
              (tailNorm n m (k + 1) * frobNorm (nf.G y) * frobNorm (weightedGram m (H u y))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun u _ => branch_tail_bound (H u y) (nf.G y))
              (inv_nonneg.mpr h2n_pos.le)
      _ = tailNorm n m (k + 1) * frobNorm (nf.G y) * eC y := by
            rw [← Finset.mul_sum]; dsimp only [eC]; ring
  -- Cauchy–Schwarz over `(y, u)` gives `𝔼_y[eC y] ≤ 1`.
  have heC_avg : (qReal m ^ n)⁻¹ * ∑ y : Fin n → GadgetDom m, eC y ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ((Fin n → GadgetDom m) × Cube n))
      (fun _ => (1 : ℝ))
      (fun yu => frobNorm (weightedGram m (H yu.2 yu.1)))
    have h1 : ∑ yu : (Fin n → GadgetDom m) × Cube n,
          1 * frobNorm (weightedGram m (H yu.2 yu.1)) =
        (2 : ℝ) ^ n * ∑ y : Fin n → GadgetDom m, eC y := by
      simp_rw [one_mul]
      rw [Fintype.sum_prod_type (f := fun yu : (Fin n → GadgetDom m) × Cube n =>
        frobNorm (weightedGram m (H yu.2 yu.1)))]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      dsimp only [eC]; field_simp
    have h2 : ∑ _yu : (Fin n → GadgetDom m) × Cube n, (1 : ℝ) ^ 2 =
        qReal m ^ n * (2 : ℝ) ^ n := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      unfold qReal; rw [pow_succ']
    have h3 : ∑ yu : (Fin n → GadgetDom m) × Cube n,
          (frobNorm (weightedGram m (H yu.2 yu.1))) ^ 2 =
        (2 : ℝ) ^ n * ∑ y : Fin n → GadgetDom m,
          ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n, frobSq (weightedGram m (H u y)) := by
      simp_rw [frobNorm_sq]
      rw [Fintype.sum_prod_type (f := fun yu : (Fin n → GadgetDom m) × Cube n =>
        frobSq (weightedGram m (H yu.2 yu.1)))]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _; field_simp
    rw [h1, h2, h3] at hcs
    have hsq_le : ((qReal m ^ n)⁻¹ * ∑ y : Fin n → GadgetDom m, eC y) ^ 2 ≤ 1 ^ 2 := by
      have hpot' : ∑ y : Fin n → GadgetDom m,
            ((2 : ℝ) ^ n)⁻¹ * ∑ u : Cube n, frobSq (weightedGram m (H u y)) ≤ qReal m ^ n := by
        have := mul_le_mul_of_nonneg_left hH_pot hqn_pos.le
        field_simp [hqn_pos.ne'] at this ⊢; linarith
      have hbound : ((2 : ℝ) ^ n * ∑ y, eC y) ^ 2 ≤ (qReal m ^ n * (2 : ℝ) ^ n) ^ 2 := by
        calc
          ((2 : ℝ) ^ n * ∑ y, eC y) ^ 2
              ≤ qReal m ^ n * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * ∑ y,
                  ((2 : ℝ) ^ n)⁻¹ * ∑ u, frobSq (weightedGram m (H u y))) := hcs
          _ ≤ qReal m ^ n * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * qReal m ^ n) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_left hpot' h2n_pos.le
          _ = (qReal m ^ n * (2 : ℝ) ^ n) ^ 2 := by ring
      have hlhs : ((qReal m ^ n)⁻¹ * ∑ y, eC y) ^ 2 =
          ((2 : ℝ) ^ n * ∑ y, eC y) ^ 2 / (qReal m ^ n * (2 : ℝ) ^ n) ^ 2 := by
        field_simp [hqn_pos.ne', h2n_pos.ne']
      rw [hlhs, one_pow, div_le_one (by positivity)]
      exact hbound
    have hnn : 0 ≤ (qReal m ^ n)⁻¹ * ∑ y : Fin n → GadgetDom m, eC y :=
      mul_nonneg (inv_nonneg.mpr hqn_pos.le) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (inv_nonneg.mpr h2n_pos.le) (Finset.sum_nonneg fun _ _ => frobNorm_nonneg _))
    nlinarith
  -- Cauchy–Schwarz on `√(cubeExp (Δy y))` over `y` gives `𝔼_y[√(Δ̄_y)] ≤ √(r * T_{k+1})`.
  have hsqrt_avg :
      (qReal m ^ n)⁻¹ * ∑ y : Fin n → GadgetDom m, Real.sqrt (cubeExp (Δy y)) ≤
        Real.sqrt ((r : ℝ) * tailNorm n m (k + 1)) := by
    have hpt : ∀ y, Real.sqrt (cubeExp (Δy y)) ≤
        Real.sqrt (tailNorm n m (k + 1)) *
          (Real.sqrt (frobNorm (nf.G y)) * Real.sqrt (eC y)) := by
      intro y
      have h1 := Real.sqrt_le_sqrt (hΔ_bound y)
      rw [Real.sqrt_mul (mul_nonneg (tailNorm_nonneg _ _ _) (frobNorm_nonneg _)),
        Real.sqrt_mul (tailNorm_nonneg _ _ _), mul_assoc] at h1
      exact h1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n → GadgetDom m))
      (fun y => Real.sqrt (frobNorm (nf.G y)))
      (fun y => Real.sqrt (eC y))
    have heC_nn : ∀ y, 0 ≤ eC y := fun y =>
      mul_nonneg (inv_nonneg.mpr h2n_pos.le) (Finset.sum_nonneg fun _ _ => frobNorm_nonneg _)
    simp_rw [Real.sq_sqrt (frobNorm_nonneg _), Real.sq_sqrt (heC_nn _)] at hcs
    have hsum_le : ∑ y : Fin n → GadgetDom m, Real.sqrt (frobNorm (nf.G y)) * Real.sqrt (eC y) ≤
        qReal m ^ n * Real.sqrt (r : ℝ) := by
      have hG_sum : ∑ y, frobNorm (nf.G y) ≤ qReal m ^ n * (r : ℝ) := by
        have h := mul_le_mul_of_nonneg_left nf.avg_frobNorm_G_le hqn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hqn_pos.ne', one_mul] at h
      have heC_sum : ∑ y, eC y ≤ qReal m ^ n := by
        have h := mul_le_mul_of_nonneg_left heC_avg hqn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hqn_pos.ne', one_mul, mul_one] at h
      have hsq : (∑ y, Real.sqrt (frobNorm (nf.G y)) * Real.sqrt (eC y)) ^ 2 ≤
          (qReal m ^ n * Real.sqrt (r : ℝ)) ^ 2 := by
        calc
          (∑ y, Real.sqrt (frobNorm (nf.G y)) * Real.sqrt (eC y)) ^ 2
              ≤ (∑ y, frobNorm (nf.G y)) * (∑ y, eC y) := hcs
          _ ≤ (qReal m ^ n * (r : ℝ)) * qReal m ^ n :=
                mul_le_mul hG_sum heC_sum (Finset.sum_nonneg fun y _ => heC_nn y) (by positivity)
          _ = (qReal m ^ n * Real.sqrt (r : ℝ)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; ring
      have hnn1 : 0 ≤ ∑ y, Real.sqrt (frobNorm (nf.G y)) * Real.sqrt (eC y) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ qReal m ^ n * Real.sqrt (r : ℝ) := by positivity
      nlinarith
    calc
      (qReal m ^ n)⁻¹ * ∑ y, Real.sqrt (cubeExp (Δy y))
          ≤ (qReal m ^ n)⁻¹ * ∑ y, Real.sqrt (tailNorm n m (k + 1)) *
              (Real.sqrt (frobNorm (nf.G y)) * Real.sqrt (eC y)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) (inv_nonneg.mpr hqn_pos.le)
      _ = Real.sqrt (tailNorm n m (k + 1)) *
            ((qReal m ^ n)⁻¹ * ∑ y, Real.sqrt (frobNorm (nf.G y)) * Real.sqrt (eC y)) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ Real.sqrt (tailNorm n m (k + 1)) * Real.sqrt (r : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hqn_pos.le)
            field_simp [hqn_pos.ne'] at this ⊢; linarith
      _ = Real.sqrt ((r : ℝ) * tailNorm n m (k + 1)) := by
            rw [← Real.sqrt_mul (tailNorm_nonneg _ _ _), mul_comm]
  -- Pick `y*` with `√(cubeExp (Δy y*)) ≤ √(r * T_{k+1})`.
  have hex : ∃ yStar : Fin n → GadgetDom m,
      Real.sqrt (cubeExp (Δy yStar)) ≤ Real.sqrt ((r : ℝ) * tailNorm n m (k + 1)) := by
    by_contra hnot
    push Not at hnot
    have hgt : qReal m ^ n * Real.sqrt ((r : ℝ) * tailNorm n m (k + 1)) <
        ∑ y : Fin n → GadgetDom m, Real.sqrt (cubeExp (Δy y)) := by
      have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun y _ => hnot y)
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, card_gadgetDom] at hlt
    have hlt' := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hqn_pos)
    rw [← mul_assoc, inv_mul_cancel₀ hqn_pos.ne', one_mul] at hlt'
    linarith
  obtain ⟨yStar, hyStar⟩ := hex
  have hΔ_nn : ∀ z, 0 ≤ Δy yStar z := fun z =>
    mul_nonneg (inv_nonneg.mpr h2n_pos.le) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  have hΔ_exp_le : cubeExp (Δy yStar) ≤ (r : ℝ) * tailNorm n m (k + 1) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hyStar 2
    rwa [Real.sq_sqrt (cubeExp_nonneg hΔ_nn),
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg r) (tailNorm_nonneg _ _ _))] at h1
  exact ⟨hy yStar, Δy yStar, hhy_sos yStar, hΔ_nn, hpw yStar, hΔ_exp_le⟩

/-- **Core ratio inequality (Proof of Theorem 1.2, Step 4):**
`η² < 9 * V_{2k}² * T_{k+1} * r` whenever `f ≥ 0`, `𝔼[f] = 1`, `η ∈ (0, 1]`, `DegLe (2*k) f`,
`¬ IsSos k (f + η)`, and `M_f` has a rank-`r` PSD factorization. -/
theorem lifting_ratio_bound {n m k r : ℕ} {f : Cube n → ℝ} {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_exp : cubeExp f = 1)
    (hf_deg : DegLe (2 * k) f) (hnsos : ¬ IsSos k (fun z => f z + η))
    (hfact : HasPsdFact r (liftedMatrix (m := m) f)) :
    η ^ 2 < 9 * (monomCount n (2 * k)) ^ 2 * tailNorm n m (k + 1) * (r : ℝ) := by
  obtain ⟨h, Δ, hh_sos, hΔ_nn, hpw, hΔ_le⟩ := exists_sos_approx (k := k) hf_exp hfact
  have hdeg_shift : DegLe (2 * k) (fun z => f z + η) := degLe_add hf_deg (degLe_const _ η)
  obtain ⟨D, _hD_deg, hD_exp, hD_dual, hD_neg, _hD_fhat, hD_inf, _hD_l2⟩ :=
    sos_separation hdeg_shift hnsos
  set V := monomCount n (2 * k)
  have hV_ge_one : 1 ≤ V := monomCount_ge_one n (2 * k)
  have hV_pos : 0 < V := by linarith
  have hDf_lt : cubeExp (fun z => D z * f z) < -η := by
    have hsplit : (fun z => D z * (f z + η)) = fun z => D z * f z + η * D z := by
      ext z; ring
    rw [hsplit, cubeExp_add, cubeExp_smul, hD_exp, mul_one] at hD_neg
    linarith
  have hDh_nn : 0 ≤ cubeExp (fun z => D z * h z) := hD_dual h hh_sos
  have hη_lt : η < cubeExp (fun z => D z * (h z - f z)) := by
    have hsplit : (fun z => D z * (h z - f z)) = fun z => D z * h z - D z * f z := by
      ext z; ring
    rw [hsplit, cubeExp_sub]; linarith
  have hcs_fΔ : cubeExp (fun z => Real.sqrt (f z * Δ z)) ≤ Real.sqrt (cubeExp Δ) := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n))
      (fun z => Real.sqrt (f z)) (fun z => Real.sqrt (Δ z))
    have hprod : ∀ z, Real.sqrt (f z) * Real.sqrt (Δ z) = Real.sqrt (f z * Δ z) := fun z =>
      (Real.sqrt_mul (hf_nn z) (Δ z)).symm
    simp_rw [hprod, Real.sq_sqrt (hf_nn _), Real.sq_sqrt (hΔ_nn _)] at hcs
    have hsum_f : ∑ z : Cube n, f z = (2 : ℝ) ^ n := by
      unfold cubeExp at hf_exp; field_simp [h2n_pos.ne'] at hf_exp ⊢; linarith
    rw [hsum_f] at hcs
    have hsq : (cubeExp (fun z => Real.sqrt (f z * Δ z))) ^ 2 ≤ cubeExp Δ := by
      unfold cubeExp
      rw [mul_pow, inv_pow]
      have h1 : (∑ z, Real.sqrt (f z * Δ z)) ^ 2 / ((2 : ℝ) ^ n) ^ 2 ≤
          (∑ z, Δ z) / (2 : ℝ) ^ n := by
        rw [div_le_div_iff₀ (pow_pos h2n_pos 2) h2n_pos]
        nlinarith
      simpa [div_eq_inv_mul] using h1
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (cubeExp_nonneg fun _ => Real.sqrt_nonneg _)] at this
  have hD_err : cubeExp (fun z => D z * (h z - f z)) ≤
      2 * V * Real.sqrt (cubeExp Δ) + V * cubeExp Δ := by
    calc
      cubeExp (fun z => D z * (h z - f z))
          ≤ cubeExp (fun z => |D z| * (2 * Real.sqrt (f z * Δ z) + Δ z)) := by
            apply cubeExp_mono; intro z
            calc
              D z * (h z - f z) ≤ |D z * (h z - f z)| := le_abs_self _
              _ = |D z| * |h z - f z| := abs_mul _ _
              _ ≤ |D z| * (2 * Real.sqrt (f z * Δ z) + Δ z) :=
                    mul_le_mul_of_nonneg_left (hpw z) (abs_nonneg _)
      _ ≤ cubeExp (fun z => V * (2 * Real.sqrt (f z * Δ z) + Δ z)) := by
            apply cubeExp_mono; intro z
            exact mul_le_mul_of_nonneg_right (hD_inf z)
              (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (hΔ_nn z))
      _ = 2 * V * cubeExp (fun z => Real.sqrt (f z * Δ z)) + V * cubeExp Δ := by
            have hfn : (fun z => V * (2 * Real.sqrt (f z * Δ z) + Δ z)) =
                fun z => (2 * V) * Real.sqrt (f z * Δ z) + V * Δ z := by ext z; ring
            rw [hfn, cubeExp_add, cubeExp_smul, cubeExp_smul]
      _ ≤ 2 * V * Real.sqrt (cubeExp Δ) + V * cubeExp Δ := by
            linarith [mul_le_mul_of_nonneg_left hcs_fΔ (by linarith : 0 ≤ 2 * V)]
  -- One-line quadratic contradiction: `t := V √(Δ̄)` satisfies `η < 2t + t²`, hence `t > η/3`.
  set t : ℝ := V * Real.sqrt (cubeExp Δ)
  have ht_nn : 0 ≤ t := mul_nonneg hV_pos.le (Real.sqrt_nonneg _)
  have hΔ_exp_nn : 0 ≤ cubeExp Δ := cubeExp_nonneg hΔ_nn
  have ht_quad : η < 2 * t + t ^ 2 := by
    have hVΔ : V * cubeExp Δ ≤ t ^ 2 := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt hΔ_exp_nn]
      have hV2 : V ≤ V ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hV2 hΔ_exp_nn
    linarith
  have ht_gt : η / 3 < t := by
    by_contra hle
    push Not at hle
    have ht_le_one : t ≤ 1 := by linarith
    have ht_sq_le : t ^ 2 ≤ t := by nlinarith
    linarith
  have hΔ_gt : η ^ 2 < 9 * V ^ 2 * cubeExp Δ := by
    have hsq : (η / 3) ^ 2 < t ^ 2 := by nlinarith
    dsimp only [t] at hsq
    rw [mul_pow, Real.sq_sqrt hΔ_exp_nn] at hsq
    linarith
  have hmul_le : 9 * V ^ 2 * cubeExp Δ ≤ 9 * V ^ 2 * ((r : ℝ) * tailNorm n m (k + 1)) :=
    mul_le_mul_of_nonneg_left hΔ_le (by positivity)
  linarith

end RatioBound

section MainLiftingTheorem

private lemma degLe_zero_eq_cubeExp {n : ℕ} {f : Cube n → ℝ} (hf : DegLe 0 f) (z : Cube n) :
    f z = cubeExp f := by
  rw [← fourier_inversion f z]
  have h0 : (fun _ : Fin n => false) ∈ (Finset.univ : Finset (Cube n)) := Finset.mem_univ _
  rw [Finset.sum_eq_single (fun _ : Fin n => false)]
  · simp [fhat, chi]
  · intro p _ hp
    have hpos : 0 < weight p := by
      by_contra hle
      push Not at hle
      have hw0 : weight p = 0 := Nat.eq_zero_of_le_zero hle
      apply hp; ext i
      by_contra hi
      have hti : p i = true := by cases hpi : p i <;> simp_all
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n => p j = true) := by simp [hti]
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      unfold weight at hw0; omega
    simp [hf p hpos]
  · intro h; exact absurd h0 h

/-- Automatic degree bounds `2 ≤ d ≤ n` from the hypotheses of Theorem 1.2. -/
lemma degree_bounds_of_not_sos {n d : ℕ} {f : Cube n → ℝ} {η : ℝ}
    (hη_pos : 0 < η) (hf_nn : ∀ z, 0 ≤ f z) (hf_exp : cubeExp f = 1)
    (hd : 1 ≤ d) (hf_deg : DegLe (2 * (d - 1)) f)
    (hnsos : ¬ IsSos (d - 1) (fun z => f z + η)) :
    2 ≤ d ∧ d ≤ n := by
  constructor
  · by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    apply hnsos
    have hf1 : ∀ z, f z = 1 := fun z => by
      have := degLe_zero_eq_cubeExp (by simpa using hf_deg) z
      linarith
    have hconst : (fun z => f z + η) = fun _ => (Real.sqrt (1 + η)) ^ 2 := by
      ext z; rw [hf1 z, Real.sq_sqrt (by linarith)]
    rw [hconst]
    exact isSos_sq (degLe_const 0 _)
  · by_contra hgt
    have hnd : n ≤ d - 1 := by omega
    apply hnsos
    exact isSos_mono hnd (isSos_all fun z => by linarith [hf_nn z])

/-- **Theorem 1.2 (Exponential Form, explicit `C = 32`):**
Note that `DegLe (2 * (d - 1)) f` is equivalent to `⌈deg(f) / 2⌉ < d`, and
`¬ IsSos (d - 1) (fun z => f z + η)` is equivalent to `d ≤ sosdeg(f + η)`. -/
theorem main_lifting_theorem_exp {n d b r : ℕ} {f : Cube n → ℝ} {η : ℝ}
    (_hn : 2 ≤ n) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_exp : cubeExp f = 1)
    (hd : 1 ≤ d) (hf_deg : DegLe (2 * (d - 1)) f)
    (hnsos : ¬ IsSos (d - 1) (fun z => f z + η))
    (hb : 2 ≤ b)
    (hb_scale : (32 : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (d : ℝ)) ≤ (b : ℝ))
    (hfact : HasPsdFact r (liftedMatrix (m := b - 1) f)) :
    1 ≤ r ∧ η ^ 2 * (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4) < 9 * (r : ℝ) := by
  obtain ⟨hd2, hdn⟩ := degree_bounds_of_not_sos hη_pos hf_nn hf_exp hd hf_deg hnsos
  set k : ℕ := d - 1
  have hkd : k + 1 = d := by omega
  have hratio := lifting_ratio_bound (k := k) hη_pos hη_le hf_nn hf_exp hf_deg hnsos hfact
  rw [hkd] at hratio
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0; simp at hratio; nlinarith
  refine ⟨hr_pos, ?_⟩
  set x : ℝ := Real.exp 1 * (n : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have he_gt : (5 / 2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hx_ge_e : Real.exp 1 ≤ x := by
    unfold x; rw [le_div_iff₀ hd_pos]
    have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
    nlinarith [Real.exp_pos 1]
  have hx_gt : (5 / 2 : ℝ) < x := lt_of_lt_of_le he_gt hx_ge_e
  have hx_pos : 0 < x := by linarith
  have hq_eq : qReal (b - 1) = (2 : ℝ) ^ b := by
    unfold qReal; congr 1; omega
  -- From `32 * log₂(x) ≤ b`, deduce `x^32 ≤ 2^b`.
  have hx32_le : x ^ 32 ≤ (2 : ℝ) ^ b := by
    have hlog : Real.logb 2 (x ^ 32) ≤ (b : ℝ) := by
      rw [Real.logb_pow]; simpa using hb_scale
    have h2 : (2 : ℝ) ^ Real.logb 2 (x ^ 32) ≤ (2 : ℝ) ^ (b : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) (pow_pos hx_pos 32),
      Real.rpow_natCast] at h2
    exact h2
  -- Key numerical inequality: `512 < (5/2)^7 < x^7`, so `(512 * x^9)^2 ≤ x^32 ≤ 2^b`.
  have hx7 : (512 : ℝ) ≤ x ^ 7 := by
    have h1 : (512 : ℝ) ≤ (5 / 2 : ℝ) ^ 7 := by norm_num
    have h2 : (5 / 2 : ℝ) ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ (by norm_num) hx_gt.le 7
    linarith
  have hbase : (512 * x ^ 9) ^ 2 ≤ (2 : ℝ) ^ b := by
    calc
      (512 * x ^ 9) ^ 2 = 512 ^ 2 * x ^ 18 := by ring
      _ ≤ (x ^ 7) ^ 2 * x ^ 18 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx7 2) (by positivity)
      _ = x ^ 32 := by ring
      _ ≤ (2 : ℝ) ^ b := hx32_le
  -- Apply Lemma 3.1(1)–(2) to bound `V_{2d-2}⁴ * T_d² ≤ (512 * x⁹ / 2^b)^d`.
  have hV_le : monomCount n (2 * k) ≤ (2 * x) ^ (2 * d) := by
    have h := monomCount_2d_sub_2_le hd hdn
    have heq : 2 * Real.exp 1 * (n : ℝ) / (d : ℝ) = 2 * x := by unfold x; ring
    rwa [heq] at h
  have hκ_le : 2 / qReal (b - 1) ≤ (d : ℝ) / (n : ℝ) := by
    rw [hq_eq, div_le_div_iff₀ (by positivity) hn_pos]
    have h2n : 2 * (n : ℝ) ≤ (d : ℝ) * x := by
      unfold x; field_simp [hd_pos.ne']; linarith [Real.exp_pos 1]
    have hx_le_x32 : x ≤ x ^ 32 := by
      have : x ^ 1 ≤ x ^ 32 := pow_le_pow_right₀ (by linarith) (by omega)
      simpa using this
    nlinarith
  have hT_sq : (tailNorm n (b - 1) d) ^ 2 ≤ (2 * x / (2 : ℝ) ^ b) ^ d := by
    rw [tailNorm_sq, hq_eq]
    have h := binomial_tail_bound hd hdn (by have := qReal_pos (b - 1); positivity) hκ_le
    rw [hq_eq] at h
    have heq : Real.exp 1 * (n : ℝ) * (2 / (2 : ℝ) ^ b) / (d : ℝ) = 2 * x / (2 : ℝ) ^ b := by
      unfold x; field_simp
    rwa [heq] at h
  have hVT4 : ((monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d) ^ 4 * (2 : ℝ) ^ (b * d) ≤ 1 := by
    have hV4 : (monomCount n (2 * k)) ^ 4 ≤ (256 * x ^ 8) ^ d := by
      calc
        (monomCount n (2 * k)) ^ 4
            ≤ ((2 * x) ^ (2 * d)) ^ 4 :=
              pow_le_pow_left₀ (monomCount_pos n (2 * k)).le hV_le 4
        _ = ((2 * x) ^ 8) ^ d := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ = (256 * x ^ 8) ^ d := by congr 1; ring
    have hVT2 : (monomCount n (2 * k)) ^ 4 * (tailNorm n (b - 1) d) ^ 2 ≤
        (512 * x ^ 9 / (2 : ℝ) ^ b) ^ d := by
      calc
        (monomCount n (2 * k)) ^ 4 * (tailNorm n (b - 1) d) ^ 2
            ≤ (256 * x ^ 8) ^ d * (2 * x / (2 : ℝ) ^ b) ^ d :=
              mul_le_mul hV4 hT_sq (sq_nonneg _) (by positivity)
        _ = (256 * x ^ 8 * (2 * x / (2 : ℝ) ^ b)) ^ d := (mul_pow _ _ d).symm
        _ = (512 * x ^ 9 / (2 : ℝ) ^ b) ^ d := by congr 1; ring
    have hVT4' : ((monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d) ^ 4 ≤
        ((512 * x ^ 9) ^ 2 / ((2 : ℝ) ^ b) ^ 2) ^ d := by
      have heq : ((monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d) ^ 4 =
          ((monomCount n (2 * k)) ^ 4 * (tailNorm n (b - 1) d) ^ 2) ^ 2 := by ring
      rw [heq]
      calc
        ((monomCount n (2 * k)) ^ 4 * (tailNorm n (b - 1) d) ^ 2) ^ 2
            ≤ ((512 * x ^ 9 / (2 : ℝ) ^ b) ^ d) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hVT2 2
        _ = ((512 * x ^ 9 / (2 : ℝ) ^ b) ^ 2) ^ d := by
              rw [← pow_mul, ← pow_mul, mul_comm d 2]
        _ = ((512 * x ^ 9) ^ 2 / ((2 : ℝ) ^ b) ^ 2) ^ d := by rw [div_pow]
    calc
      ((monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d) ^ 4 * (2 : ℝ) ^ (b * d)
          ≤ ((512 * x ^ 9) ^ 2 / ((2 : ℝ) ^ b) ^ 2) ^ d * ((2 : ℝ) ^ b) ^ d := by
            rw [pow_mul (2 : ℝ) b d]
            exact mul_le_mul_of_nonneg_right hVT4' (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ b) ^ d)
      _ = ((512 * x ^ 9) ^ 2 / ((2 : ℝ) ^ b) ^ 2 * (2 : ℝ) ^ b) ^ d := (mul_pow _ _ d).symm
      _ ≤ (1 : ℝ) ^ d := by
            apply pow_le_pow_left₀ (by positivity)
            have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
            have hsimp : (512 * x ^ 9) ^ 2 / ((2 : ℝ) ^ b) ^ 2 * (2 : ℝ) ^ b =
                (512 * x ^ 9) ^ 2 / (2 : ℝ) ^ b := by field_simp [h2b_pos.ne']
            rw [hsimp, div_le_one h2b_pos]
            exact hbase
      _ = 1 := one_pow d
  -- Take 4th roots to conclude `η² * 2^(bd/4) < 9 * r`.
  have hVT_rpow : (monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d *
      (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4) ≤ 1 := by
    have hpow4 : ((monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d *
        (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4)) ^ 4 ≤ 1 ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have hexp : ((b * d : ℕ) : ℝ) / 4 * (4 : ℕ) = ((b * d : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, one_pow]
      exact hVT4
    have hnn : 0 ≤ (monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d *
        (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (tailNorm_nonneg _ _ _)) (by positivity)
    by_contra hgt
    push Not at hgt
    have : (1 : ℝ) ^ 4 < ((monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d *
        (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4)) ^ 4 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  have hmul : η ^ 2 * (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4) <
      9 * (r : ℝ) * ((monomCount n (2 * k)) ^ 2 * tailNorm n (b - 1) d *
        (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4)) := by
    have h := mul_lt_mul_of_pos_right hratio (by positivity : (0 : ℝ) < (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4))
    linarith
  have hr_nn : (0 : ℝ) ≤ 9 * (r : ℝ) := by positivity
  nlinarith

/-- **Theorem 1.2 (Logarithmic Form, explicit `C = 32`, `c₁ = 1/8`, `c₂ = 2`):**
`log₂ r > (1/8) b d - 2 log₂(1 / η)`. -/
theorem main_lifting_theorem {n d b r : ℕ} {f : Cube n → ℝ} {η : ℝ}
    (hn : 2 ≤ n) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_exp : cubeExp f = 1)
    (hd : 1 ≤ d) (hf_deg : DegLe (2 * (d - 1)) f)
    (hnsos : ¬ IsSos (d - 1) (fun z => f z + η))
    (hb : 2 ≤ b)
    (hb_scale : (32 : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (d : ℝ)) ≤ (b : ℝ))
    (hfact : HasPsdFact r (liftedMatrix (m := b - 1) f)) :
    (1 / 8 : ℝ) * (b : ℝ) * (d : ℝ) - 2 * Real.logb 2 (1 / η) < Real.logb 2 (r : ℝ) := by
  obtain ⟨hd2, hdn⟩ := degree_bounds_of_not_sos hη_pos hf_nn hf_exp hd hf_deg hnsos
  obtain ⟨hr_pos, hexp⟩ :=
    main_lifting_theorem_exp hn hη_pos hη_le hf_nn hf_exp hd hf_deg hnsos hb hb_scale hfact
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hlog : Real.logb 2 (η ^ 2 * (2 : ℝ) ^ (((b * d : ℕ) : ℝ) / 4)) <
      Real.logb 2 (9 * (r : ℝ)) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hexp
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by norm_num) hr_rpos.ne',
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_pow] at hlog
  have hlog_inv : Real.logb 2 (1 / η) = -Real.logb 2 η := by
    rw [one_div, Real.logb_inv]
  -- Absorb `log₂ 9 ≤ 8 ≤ b * d / 8` (since `b ≥ 32` and `d ≥ 2`).
  have hb_ge32 : (32 : ℝ) ≤ (b : ℝ) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hx_ge2 : (2 : ℝ) ≤ Real.exp 1 * (n : ℝ) / (d : ℝ) := by
      have he := Real.exp_one_gt_d9
      have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
      rw [le_div_iff₀ hd_pos]; nlinarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hx_ge2
      rwa [Real.logb_self_eq_one (by norm_num)] at h
    linarith
  have hlog9 : Real.logb 2 9 ≤ (b : ℝ) * (d : ℝ) / 8 := by
    have h1 : Real.logb 2 9 ≤ 8 := by
      have h9 : (9 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h9
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
    nlinarith
  push_cast at hlog
  linarith

/-- **Theorem 1.2 (Existential Statement matching `sdp_lifting.tex` verbatim).** -/
theorem theorem_1_2 :
    ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n d b r : ℕ) (f : Cube n → ℝ) (η : ℝ),
        2 ≤ n → 0 < η → η ≤ 1 →
        (∀ z, 0 ≤ f z) → cubeExp f = 1 →
        1 ≤ d → DegLe (2 * (d - 1)) f → ¬ IsSos (d - 1) (fun z => f z + η) →
        2 ≤ b → C * Real.logb 2 (Real.exp 1 * (n : ℝ) / (d : ℝ)) ≤ (b : ℝ) →
        HasPsdFact r (liftedMatrix (m := b - 1) f) →
        c₁ * (b : ℝ) * (d : ℝ) - c₂ * Real.logb 2 (1 / η) ≤ Real.logb 2 (r : ℝ) :=
  ⟨32, 1 / 8, 2, by norm_num, by norm_num, by norm_num,
    fun _ _ _ _ _ _ hn hη0 hη1 hf0 hfe hd hdeg hns hb hbs hfact =>
      (main_lifting_theorem hn hη0 hη1 hf0 hfe hd hdeg hns hb hbs hfact).le⟩

end MainLiftingTheorem

end ExponentialPsdRankLifting
