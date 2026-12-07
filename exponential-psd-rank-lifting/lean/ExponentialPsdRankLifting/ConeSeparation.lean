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

public import ExponentialPsdRankLifting.BooleanFourier
public import ExponentialPsdRankLifting.PsdBasics
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Finset.Powerset

/-!
# SoS Cone Separation and Pseudo-Density Bound (Lemma 4.5)

Clean extraction of `monomCount` (`V_m`) and `sos_separation` (nearest-point projection
onto the closed convex cone `Σ_k ⊆ 𝒫_{2k}`). The old directional eigenvector-shell tail
bound is no longer needed in the simplified proof.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ExponentialPsdRankLifting

section ShellCardinality

/-- Cardinality of a Hamming shell `{p : Cube n | hammingDist u p = s}` equals `C(n, s)`. -/
lemma card_hammingShell {n : ℕ} (u : Cube n) (s : ℕ) :
    (Finset.univ.filter (fun p : Cube n => hammingDist u p = s)).card = Nat.choose n s := by
  have hshift :
      (Finset.univ.filter (fun p : Cube n => hammingDist u p = s)).card =
        (Finset.univ.filter (fun q : Cube n => weight q = s)).card := by
    apply Finset.card_bij (fun p _ => cubeXor u p)
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p₁ _ p₂ _ h
      have := congr_arg (cubeXor u) h
      simpa [cubeXor_invol] using this
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨cubeXor u q, ?_, cubeXor_invol u q⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [hammingDist, cubeXor_invol] using hq.2⟩
  rw [hshift]
  have hpow :
      (Finset.univ.filter (fun q : Cube n => weight q = s)).card =
        ((Finset.univ : Finset (Fin n)).powersetCard s).card := by
    apply Finset.card_bij (fun q _ => Finset.univ.filter (fun i : Fin n => q i = true))
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hq.2⟩
    · intro q₁ _ q₂ _ h
      ext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => q₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j : Fin n => q₂ j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : q₁ i <;> cases h2 : q₂ i <;> simp [h1, h2] at hi ⊢
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold weight
        have hEq : Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [hEq, hS.2]
      · ext i; simp
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Degree-`≤ m` monomial count `M_m = ∑_{j=0}^{min(m, n)} C(n, j)`. -/
def monomCount (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min m n + 1), (Nat.choose n j : ℝ)

lemma monomCount_pos (n m : ℕ) : 0 < monomCount n m := by
  unfold monomCount
  have h0 : (0 : ℕ) ∈ Finset.range (min m n + 1) := by simp
  have hle : (Nat.choose n 0 : ℝ) ≤
      ∑ j ∈ Finset.range (min m n + 1), (Nat.choose n j : ℝ) :=
    Finset.single_le_sum (fun j _ => Nat.cast_nonneg _) h0
  rw [Nat.choose_zero_right, Nat.cast_one] at hle
  linarith

lemma card_weight_le (n m : ℕ) :
    ((Finset.univ.filter (fun p : Cube n => weight p ≤ m)).card : ℝ) = monomCount n m := by
  have hbi : (Finset.univ.filter (fun p : Cube n => weight p ≤ m)).card =
      ∑ j ∈ Finset.range (min m n + 1),
        (Finset.univ.filter (fun p : Cube n => weight p = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro hp
        exact ⟨weight p, by have := weight_le p; omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
  rw [hbi, Nat.cast_sum]
  unfold monomCount
  apply Finset.sum_congr rfl
  intro j _
  have hEq : Finset.univ.filter (fun p : Cube n => hammingDist (fun _ => false) p = j) =
      Finset.univ.filter (fun p : Cube n => weight p = j) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    have h0 : cubeXor (fun _ : Fin n => false) p = p := by ext i; simp [cubeXor]
    simp [hammingDist, h0]
  rw [← hEq]
  exact_mod_cast card_hammingShell (fun _ => false) j

end ShellCardinality

section SosSeparation

/-- Index type of Fourier parities of weight at most `k`. -/
abbrev LowPar (n k : ℕ) := {p : Cube n // weight p ≤ k}

/-- Evaluate a Gram matrix `Γ` on the degree-`≤ k` parity basis:
`gramEval Γ z = ∑ p q, Γ p q * χ_p(z) * χ_q(z)`. -/
def gramEval {n k : ℕ} (Γ : Matrix (LowPar n k) (LowPar n k) ℝ) (z : Cube n) : ℝ :=
  ∑ p : LowPar n k, ∑ q : LowPar n k, Γ p q * chi p.1 z * chi q.1 z

lemma cubeExp_gramEval {n k : ℕ} (Γ : Matrix (LowPar n k) (LowPar n k) ℝ) :
    cubeExp (gramEval Γ) = Γ.trace := by
  unfold gramEval cubeExp
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ q : LowPar n k,
      ((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, Γ p q * chi p.1 z * chi q.1 z =
        if p = q then Γ p q else 0 := by
    intro q
    have h1 : ∑ z : Cube n, Γ p q * chi p.1 z * chi q.1 z =
        Γ p q * ∑ z : Cube n, chi p.1 z * chi q.1 z := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _; ring
    rw [h1]
    have h2 : ((2 : ℝ) ^ n)⁻¹ * (Γ p q * ∑ z : Cube n, chi p.1 z * chi q.1 z) =
        Γ p q * cubeExp (fun z => chi p.1 z * chi q.1 z) := by
      unfold cubeExp; ring
    rw [h2, cubeExp_chi_mul]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      simp [hpq, hpq']
  rw [Finset.sum_congr rfl fun q _ => hterm q]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

lemma isSos_iff_gram {n k : ℕ} (s : Cube n → ℝ) :
    IsSos k s ↔ ∃ Γ : Matrix (LowPar n k) (LowPar n k) ℝ, Γ.PosSemidef ∧ s = gramEval Γ := by
  constructor
  · rintro ⟨M, g, hg, hsum⟩
    let A : Matrix (LowPar n k) (Fin M) ℝ := Matrix.of fun p i => fhat (g i) p.1
    refine ⟨A * Aᵀ, ?_, ?_⟩
    · have h := Matrix.posSemidef_self_mul_conjTranspose A
      rwa [conjTranspose_eq_transpose_real] at h
    · ext z
      rw [hsum z]
      unfold gramEval
      have hg_exp : ∀ i : Fin M, g i z = ∑ p : LowPar n k, fhat (g i) p.1 * chi p.1 z := by
        intro i
        rw [← fourier_inversion (g i) z]
        have hsub : ∑ p : Cube n, fhat (g i) p * chi p z =
            ∑ p ∈ Finset.univ.filter (fun p : Cube n => weight p ≤ k), fhat (g i) p * chi p z := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro p _ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
          simp [hg i p hp]
        rw [hsub]
        exact Finset.sum_subtype (p := fun p : Cube n => weight p ≤ k)
          (Finset.univ.filter (fun p : Cube n => weight p ≤ k))
          (fun p => by simp) (fun p => fhat (g i) p * chi p z)
      simp_rw [hg_exp, sq, Finset.sum_mul, Finset.mul_sum]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply]
      calc
        ∑ i : Fin M, ∑ p : LowPar n k, ∑ q : LowPar n k,
            fhat (g i) p.1 * chi p.1 z * (fhat (g i) q.1 * chi q.1 z)
            = ∑ p : LowPar n k, ∑ i : Fin M, ∑ q : LowPar n k,
                fhat (g i) p.1 * chi p.1 z * (fhat (g i) q.1 * chi q.1 z) := Finset.sum_comm
        _ = ∑ p : LowPar n k, ∑ q : LowPar n k, ∑ i : Fin M,
              fhat (g i) p.1 * chi p.1 z * (fhat (g i) q.1 * chi q.1 z) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p : LowPar n k, ∑ q : LowPar n k,
              (∑ i : Fin M, fhat (g i) p.1 * fhat (g i) q.1) * chi p.1 z * chi q.1 z := by
              apply Finset.sum_congr rfl; intro p _
              apply Finset.sum_congr rfl; intro q _
              simp_rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _; ring
  · rintro ⟨Γ, hΓ, rfl⟩
    let e : Fin (Fintype.card (LowPar n k)) ≃ LowPar n k := (Fintype.equivFin (LowPar n k)).symm
    let R : Matrix (LowPar n k) (LowPar n k) ℝ := psdSqrt hΓ
    have hRT : Rᵀ = R := isHermitian_transpose_eq (psdSqrt_isHermitian hΓ)
    have hRR : R * Rᵀ = Γ := by rw [hRT]; exact psdSqrt_mul_self hΓ
    refine ⟨Fintype.card (LowPar n k),
      fun i z => ∑ p : LowPar n k, R p (e i) * chi p.1 z, ?_, ?_⟩
    · intro i p hp
      unfold fhat cubeExp
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro q _
      have hne : q.1 ≠ p := fun h => by have := q.2; rw [h] at this; omega
      have h0 : ((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, R q (e i) * chi q.1 z * chi p z = 0 := by
        have h1 : ((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, R q (e i) * chi q.1 z * chi p z =
            R q (e i) * cubeExp (fun z => chi q.1 z * chi p z) := by
          unfold cubeExp
          have h2 : ∑ z : Cube n, R q (e i) * chi q.1 z * chi p z =
              R q (e i) * ∑ z : Cube n, chi q.1 z * chi p z := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
          rw [h2]; ring
        rw [h1, cubeExp_chi_mul, if_neg hne, mul_zero]
      exact h0
    · intro z
      unfold gramEval
      rw [← hRR]
      have hre : ∑ i : Fin (Fintype.card (LowPar n k)),
            (∑ p : LowPar n k, R p (e i) * chi p.1 z) ^ 2 =
          ∑ r : LowPar n k, (∑ p : LowPar n k, R p r * chi p.1 z) ^ 2 :=
        Equiv.sum_comp e (fun r => (∑ p : LowPar n k, R p r * chi p.1 z) ^ 2)
      rw [hre]
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc
        ∑ p : LowPar n k, ∑ q : LowPar n k,
            (∑ r : LowPar n k, R p r * R q r) * chi p.1 z * chi q.1 z
            = ∑ p : LowPar n k, ∑ q : LowPar n k, ∑ r : LowPar n k,
                R p r * chi p.1 z * (R q r * chi q.1 z) := by
              apply Finset.sum_congr rfl; intro p _
              apply Finset.sum_congr rfl; intro q _
              simp_rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro r _; ring
        _ = ∑ p : LowPar n k, ∑ r : LowPar n k, ∑ q : LowPar n k,
              R p r * chi p.1 z * (R q r * chi q.1 z) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ r : LowPar n k, ∑ p : LowPar n k, ∑ q : LowPar n k,
              R p r * chi p.1 z * (R q r * chi q.1 z) := Finset.sum_comm

/-- Split any parity `p` of weight `≤ 2k` into `p = p₁ ⊕ p₂` with `weight p₁, weight p₂ ≤ k`. -/
lemma exists_xor_split {n k : ℕ} {p : Cube n} (hp : weight p ≤ 2 * k) :
    ∃ p₁ p₂ : Cube n, weight p₁ ≤ k ∧ weight p₂ ≤ k ∧ cubeXor p₁ p₂ = p := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => p i = true)
  have hS : S.card ≤ 2 * k := hp
  by_cases hle : S.card ≤ k
  · refine ⟨p, fun _ => false, hle, by simp [weight], ?_⟩
    ext i; simp [cubeXor]
  · push Not at hle
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq (le_of_lt hle)
    let S₂ : Finset (Fin n) := S \ S₁
    have hS₂_card : S₂.card ≤ k := by
      have hcard : S₂.card = S.card - (S₁ ∩ S).card := Finset.card_sdiff
      have hinter : S₁ ∩ S = S₁ := Finset.inter_eq_left.mpr hS₁_sub
      rw [hinter] at hcard
      omega
    refine ⟨fun i => decide (i ∈ S₁), fun i => decide (i ∈ S₂), ?_, ?_, ?_⟩
    · have hEq : Finset.univ.filter (fun i : Fin n => decide (i ∈ S₁) = true) = S₁ := by
        ext i; simp
      unfold weight; rw [hEq]; omega
    · have hEq : Finset.univ.filter (fun i : Fin n => decide (i ∈ S₂) = true) = S₂ := by
        ext i; simp
      unfold weight; rw [hEq]; exact hS₂_card
    · ext i
      simp only [cubeXor, S₂, Finset.mem_sdiff]
      by_cases hi1 : i ∈ S₁
      · have hiS : i ∈ S := hS₁_sub hi1
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
        simp [hi1, hiS]
      · by_cases hiS : i ∈ S
        · have hpi : p i = true := by
            simpa [S] using hiS
          simp [hi1, hiS, hpi]
        · have hpi : p i = false := by
            cases h : p i
            · rfl
            · exact absurd (by simp [S, h]) hiS
          simp [hi1, hiS, hpi]

/-- For `|p| ≤ 2k`, both `1 + χ_p` and `1 - χ_p` lie in `Σ_k`. -/
lemma isSos_one_add_chi {n k : ℕ} {p : Cube n} (hp : weight p ≤ 2 * k) :
    IsSos k (fun z => 1 + chi p z) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hxor⟩ := exists_xor_split hp
  have h1 : (fun z => 1 + chi p z) = fun z => (1 / 2 : ℝ) * (chi p₁ z + chi p₂ z) ^ 2 := by
    ext z
    have hmul : chi p₁ z * chi p₂ z = chi p z := by rw [chi_mul, hxor]
    have hsq1 := chi_sq p₁ z
    have hsq2 := chi_sq p₂ z
    linarith [show (chi p₁ z + chi p₂ z) ^ 2 = (chi p₁ z) ^ 2 + (chi p₂ z) ^ 2 +
        2 * (chi p₁ z * chi p₂ z) by ring]
  rw [h1]
  exact isSos_smul (by norm_num) (isSos_sq (degLe_add (degLe_chi hp₁) (degLe_chi hp₂)))

lemma isSos_one_sub_chi {n k : ℕ} {p : Cube n} (hp : weight p ≤ 2 * k) :
    IsSos k (fun z => 1 - chi p z) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hxor⟩ := exists_xor_split hp
  have h1 : (fun z => 1 - chi p z) = fun z => (1 / 2 : ℝ) * (chi p₁ z - chi p₂ z) ^ 2 := by
    ext z
    have hmul : chi p₁ z * chi p₂ z = chi p z := by rw [chi_mul, hxor]
    have hsq1 := chi_sq p₁ z
    have hsq2 := chi_sq p₂ z
    linarith [show (chi p₁ z - chi p₂ z) ^ 2 = (chi p₁ z) ^ 2 + (chi p₂ z) ^ 2 -
        2 * (chi p₁ z * chi p₂ z) by ring]
  rw [h1]
  exact isSos_smul (by norm_num) (isSos_sq (degLe_sub (degLe_chi hp₁) (degLe_chi hp₂)))

/-- Existence of a nearest SoS polynomial `s* ∈ Σ_k` to any `h : Cube n → ℝ` in `L²`. -/
lemma exists_nearest_sos {n k : ℕ} (h : Cube n → ℝ) :
    ∃ sStar : Cube n → ℝ, IsSos k sStar ∧
      ∀ s : Cube n → ℝ, IsSos k s →
        cubeExp (fun z => (sStar z - h z) ^ 2) ≤ cubeExp (fun z => (s z - h z) ^ 2) := by
  let B : ℝ := 2 * Real.sqrt (cubeExp (fun z => (h z) ^ 2))
  have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  -- Work on `E := (LowPar n k × LowPar n k) → ℝ` with standard Pi topology.
  let toMat : (LowPar n k × LowPar n k → ℝ) → Matrix (LowPar n k) (LowPar n k) ℝ :=
    fun v => Matrix.of fun p q => v (p, q)
  let S : Set (LowPar n k × LowPar n k → ℝ) :=
    {v | (toMat v).PosSemidef ∧ (toMat v).trace ≤ B}
  let box : Set (LowPar n k × LowPar n k → ℝ) :=
    Set.univ.pi (fun _ => Set.Icc (-B) B)
  have hS_sub : S ⊆ box := by
    rintro v ⟨hpsd, htr⟩ ⟨p, q⟩ _
    have hfrob : frobNorm (toMat v) ≤ B := (frobNorm_le_trace hpsd).trans htr
    have hsq_le : ((toMat v) p q) ^ 2 ≤ frobSq (toMat v) := by
      rw [frobSq_eq_sum]
      have h1 : ((toMat v) p q) ^ 2 ≤ ∑ q' : LowPar n k, ((toMat v) p q') ^ 2 :=
        Finset.single_le_sum (fun q' _ => sq_nonneg _) (Finset.mem_univ q)
      have h2 : ∑ q' : LowPar n k, ((toMat v) p q') ^ 2 ≤
          ∑ p' : LowPar n k, ∑ q' : LowPar n k, ((toMat v) p' q') ^ 2 :=
        Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun q' _ => sq_nonneg _)
          (Finset.mem_univ p)
      exact h1.trans h2
    have hsq_B : (v (p, q)) ^ 2 ≤ B ^ 2 := by
      have : frobSq (toMat v) ≤ B ^ 2 := by
        rw [← frobNorm_sq]
        exact pow_le_pow_left₀ (frobNorm_nonneg _) hfrob 2
      exact hsq_le.trans this
    have habs : |v (p, q)| ≤ B := by
      rw [← abs_of_nonneg hB_nn]
      exact sq_le_sq.mp hsq_B
    exact abs_le.mp habs
  have hS_closed : IsClosed S := by
    have hSymm : IsClosed {v : LowPar n k × LowPar n k → ℝ | (toMat v).IsHermitian} := by
      have hEq : {v : LowPar n k × LowPar n k → ℝ | (toMat v).IsHermitian} =
          ⋂ p : LowPar n k, ⋂ q : LowPar n k, {v | v (q, p) = v (p, q)} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
        constructor
        · intro h p q; simpa [toMat] using congr_fun (congr_fun h p) q
        · intro h; ext p q; simpa [toMat] using h p q
      rw [hEq]
      exact isClosed_iInter fun p => isClosed_iInter fun q =>
        isClosed_eq (continuous_apply (q, p)) (continuous_apply (p, q))
    have hQuad : IsClosed {v : LowPar n k × LowPar n k → ℝ |
        ∀ x : LowPar n k → ℝ, 0 ≤ star x ⬝ᵥ (toMat v).mulVec x} := by
      have hEq : {v : LowPar n k × LowPar n k → ℝ |
          ∀ x : LowPar n k → ℝ, 0 ≤ star x ⬝ᵥ (toMat v).mulVec x} =
          ⋂ x : LowPar n k → ℝ, {v | 0 ≤ ∑ p : LowPar n k, x p * ∑ q : LowPar n k, v (p, q) * x q} := by
        ext v
        simp [dotProduct, Matrix.mulVec, toMat]
      rw [hEq]
      refine isClosed_iInter fun x => isClosed_le continuous_const ?_
      refine continuous_finsetSum _ fun p _ => continuous_const.mul ?_
      exact continuous_finsetSum _ fun q _ => (continuous_apply (p, q)).mul continuous_const
    have hTr : IsClosed {v : LowPar n k × LowPar n k → ℝ | (toMat v).trace ≤ B} := by
      have hEq : {v : LowPar n k × LowPar n k → ℝ | (toMat v).trace ≤ B} =
          {v | ∑ p : LowPar n k, v (p, p) ≤ B} := by
        ext v; simp [Matrix.trace, Matrix.diag, toMat]
      rw [hEq]
      exact isClosed_le (continuous_finsetSum _ fun p _ => continuous_apply (p, p)) continuous_const
    have hS_eq : S = ({v | (toMat v).IsHermitian} ∩
        {v | ∀ x : LowPar n k → ℝ, 0 ≤ star x ⬝ᵥ (toMat v).mulVec x}) ∩
        {v | (toMat v).trace ≤ B} := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    rw [hS_eq]
    exact (hSymm.inter hQuad).inter hTr
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  have h0_mem : (0 : LowPar n k × LowPar n k → ℝ) ∈ S := by
    refine ⟨?_, ?_⟩
    · have : toMat 0 = 0 := by ext p q; rfl
      rw [this]; exact Matrix.PosSemidef.zero
    · have : toMat 0 = 0 := by ext p q; rfl
      rw [this, Matrix.trace_zero]; exact hB_nn
  let J : (LowPar n k × LowPar n k → ℝ) → ℝ :=
    fun v => cubeExp (fun z => (gramEval (toMat v) z - h z) ^ 2)
  have hJ_cont : Continuous J := by
    unfold J cubeExp gramEval
    refine continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)
    refine Continuous.pow ?_ 2
    refine (continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_).sub
      continuous_const
    exact ((continuous_apply (p, q)).mul continuous_const).mul continuous_const
  obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
    hS_compact.exists_isMinOn ⟨0, h0_mem⟩ hJ_cont.continuousOn
  refine ⟨gramEval (toMat vStar), (isSos_iff_gram _).mpr ⟨toMat vStar, hvStar_mem.1, rfl⟩, ?_⟩
  intro s hs
  by_cases hbig : cubeExp (fun z => (h z) ^ 2) < cubeExp (fun z => (s z - h z) ^ 2)
  · have hle0 : J vStar ≤ J 0 := hvStar_min h0_mem
    have hJ0 : J 0 = cubeExp (fun z => (h z) ^ 2) := by
      unfold J gramEval
      have : toMat 0 = 0 := by ext p q; rfl
      simp [this]
    exact le_trans (hle0.trans_eq hJ0) hbig.le
  · push Not at hbig
    -- Show `cubeExp s ≤ B`, so the Gram matrix of `s` lies in `S`.
    have hs_l2 : Real.sqrt (cubeExp (fun z => (s z) ^ 2)) ≤ B := by
      have h1 : Real.sqrt (cubeExp (fun z => (s z - h z) ^ 2)) ≤
          Real.sqrt (cubeExp (fun z => (h z) ^ 2)) := Real.sqrt_le_sqrt hbig
      have htri : cubeExp (fun z => (s z) ^ 2) ≤
          (Real.sqrt (cubeExp (fun z => (s z - h z) ^ 2)) +
            Real.sqrt (cubeExp (fun z => (h z) ^ 2))) ^ 2 := by
        have hdecomp : ∀ z, (s z) ^ 2 = ((s z - h z) ^ 2 + (h z) ^ 2) + 2 * ((s z - h z) * h z) :=
          fun z => by ring
        have hcs : cubeExp (fun z => (s z - h z) * h z) ≤
            Real.sqrt (cubeExp (fun z => (s z - h z) ^ 2)) *
              Real.sqrt (cubeExp (fun z => (h z) ^ 2)) := by
          have hsq : (cubeExp (fun z => (s z - h z) * h z)) ^ 2 ≤
              cubeExp (fun z => (s z - h z) ^ 2) * cubeExp (fun z => (h z) ^ 2) := by
            unfold cubeExp
            rw [mul_pow]
            have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n))
              (fun z => s z - h z) (fun z => h z)
            have hfac : (0 : ℝ) ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 := sq_nonneg _
            have hmul := mul_le_mul_of_nonneg_left hcs' hfac
            linarith [show (((2 : ℝ) ^ n)⁻¹) ^ 2 *
                ((∑ z : Cube n, (s z - h z) ^ 2) * ∑ z : Cube n, (h z) ^ 2) =
                (((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, (s z - h z) ^ 2) *
                  (((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, (h z) ^ 2) by ring]
          have ha : 0 ≤ cubeExp (fun z => (s z - h z) ^ 2) :=
            cubeExp_nonneg fun z => sq_nonneg _
          have hb : 0 ≤ cubeExp (fun z => (h z) ^ 2) :=
            cubeExp_nonneg fun z => sq_nonneg _
          have hrhs_nn : 0 ≤ Real.sqrt (cubeExp (fun z => (s z - h z) ^ 2)) *
              Real.sqrt (cubeExp (fun z => (h z) ^ 2)) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hrhs : (Real.sqrt (cubeExp (fun z => (s z - h z) ^ 2)) *
              Real.sqrt (cubeExp (fun z => (h z) ^ 2))) ^ 2 =
              cubeExp (fun z => (s z - h z) ^ 2) * cubeExp (fun z => (h z) ^ 2) := by
            rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
          nlinarith
        have hsum_eq : cubeExp (fun z => (s z) ^ 2) =
            cubeExp (fun z => (s z - h z) ^ 2) + cubeExp (fun z => (h z) ^ 2) +
              2 * cubeExp (fun z => (s z - h z) * h z) := by
          simp_rw [hdecomp, cubeExp_add, cubeExp_smul]
        have ha : 0 ≤ cubeExp (fun z => (s z - h z) ^ 2) := cubeExp_nonneg fun z => sq_nonneg _
        have hb : 0 ≤ cubeExp (fun z => (h z) ^ 2) := cubeExp_nonneg fun z => sq_nonneg _
        rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, hsum_eq]
        linarith
      have hsq_B : cubeExp (fun z => (s z) ^ 2) ≤ B ^ 2 := by
        refine htri.trans ?_
        exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by unfold B; linarith) 2
      rw [Real.sqrt_le_left hB_nn]
      exact hsq_B
    have hs_exp_le : cubeExp s ≤ B := by
      have hcs : (cubeExp s) ^ 2 ≤ cubeExp (fun z => (s z) ^ 2) := by
        unfold cubeExp
        have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n))
          (fun _ => (1 : ℝ)) s
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat] at hcs'
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [mul_pow, inv_pow]
        have : (∑ z : Cube n, s z) ^ 2 / ((2 : ℝ) ^ n) ^ 2 ≤
            (∑ z : Cube n, (s z) ^ 2) / (2 : ℝ) ^ n := by
          rw [div_le_div_iff₀ (pow_pos h2pos 2) h2pos]
          nlinarith
        simpa [div_eq_inv_mul] using this
      have hsq_le : cubeExp s ≤ Real.sqrt (cubeExp (fun z => (s z) ^ 2)) := by
        have := Real.sqrt_le_sqrt hcs
        exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at this)
      exact hsq_le.trans hs_l2
    obtain ⟨Γ, hΓ_psd, rfl⟩ := (isSos_iff_gram s).mp hs
    let v : LowPar n k × LowPar n k → ℝ := fun pq => Γ pq.1 pq.2
    have hv_toMat : toMat v = Γ := by ext p q; rfl
    have hv_mem : v ∈ S := by
      refine ⟨?_, ?_⟩
      · rwa [hv_toMat]
      · rw [hv_toMat, ← cubeExp_gramEval Γ]
        exact hs_exp_le
    simpa [J, hv_toMat] using hvStar_min hv_mem

/-- **Lemma 3.9 (SoS Cone Separation and Pseudo-Density Bound).** -/
theorem sos_separation {n k : ℕ} {h : Cube n → ℝ}
    (hdeg : DegLe (2 * k) h) (hnsos : ¬ IsSos k h) :
    ∃ D : Cube n → ℝ,
      DegLe (2 * k) D ∧
      cubeExp D = 1 ∧
      (∀ s : Cube n → ℝ, IsSos k s → 0 ≤ cubeExp (fun z => D z * s z)) ∧
      cubeExp (fun z => D z * h z) < 0 ∧
      (∀ p : Cube n, |fhat D p| ≤ 1) ∧
      (∀ z : Cube n, |D z| ≤ monomCount n (2 * k)) ∧
      cubeExp (fun z => (D z) ^ 2) ≤ monomCount n (2 * k) := by
  obtain ⟨sStar, hsStar_sos, hsStar_min⟩ := exists_nearest_sos (k := k) h
  let D0 : Cube n → ℝ := fun z => sStar z - h z
  have hD0_deg : DegLe (2 * k) D0 := degLe_sub (isSos_degLe hsStar_sos) hdeg
  -- Variational inequality 1: `𝔼[D0 * s] ≥ 0` for all `s ∈ Σ_k`.
  have hD0_dual : ∀ s : Cube n → ℝ, IsSos k s → 0 ≤ cubeExp (fun z => D0 z * s z) := by
    intro s hs
    by_contra hlt
    push Not at hlt
    set a := cubeExp (fun z => D0 z * s z)
    set b := cubeExp (fun z => (s z) ^ 2)
    have hb_nn : 0 ≤ b := cubeExp_nonneg fun z => sq_nonneg _
    let t : ℝ := (-a) / (b + 1)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have hpert : IsSos k (fun z => sStar z + t * s z) :=
      isSos_add hsStar_sos (isSos_smul ht_pos.le hs)
    have hmin := hsStar_min _ hpert
    have hexp : cubeExp (fun z => (sStar z + t * s z - h z) ^ 2) =
        cubeExp (fun z => (D0 z) ^ 2) + 2 * t * a + t ^ 2 * b := by
      have hpw : ∀ z, (sStar z + t * s z - h z) ^ 2 =
          ((D0 z) ^ 2 + (2 * t) * (D0 z * s z)) + (t ^ 2) * (s z) ^ 2 := fun z => by
        dsimp [D0]; ring
      simp_rw [hpw, cubeExp_add, cubeExp_smul]
      ring
    have hdiff : 0 ≤ 2 * t * a + t ^ 2 * b := by linarith [hmin, hexp]
    have hneg : 2 * t * a + t ^ 2 * b < 0 := by
      have hb1 : t * b ≤ -a := by
        have : t * (b + 1) = -a := div_mul_cancel₀ (-a) (by linarith)
        nlinarith
      nlinarith
    linarith
  -- Variational inequality 2: `𝔼[D0 * sStar] = 0`.
  have hD0_orth : cubeExp (fun z => D0 z * sStar z) = 0 := by
    apply le_antisymm _ (hD0_dual sStar hsStar_sos)
    by_contra hgt
    push Not at hgt
    set a := cubeExp (fun z => D0 z * sStar z)
    set b := cubeExp (fun z => (sStar z) ^ 2)
    have hb_nn : 0 ≤ b := cubeExp_nonneg fun z => sq_nonneg _
    let t : ℝ := min (1 / 2) (a / (b + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgt (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_ab : t ≤ a / (b + 1) := min_le_right _ _
    have hpert : IsSos k (fun z => (1 - t) * sStar z) :=
      isSos_smul (by linarith) hsStar_sos
    have hmin := hsStar_min _ hpert
    have hexp : cubeExp (fun z => ((1 - t) * sStar z - h z) ^ 2) =
        cubeExp (fun z => (D0 z) ^ 2) - 2 * t * a + t ^ 2 * b := by
      have hpw : ∀ z, ((1 - t) * sStar z - h z) ^ 2 =
          ((D0 z) ^ 2 + (-2 * t) * (D0 z * sStar z)) + (t ^ 2) * (sStar z) ^ 2 := fun z => by
        dsimp [D0]; ring
      simp_rw [hpw, cubeExp_add, cubeExp_smul]
      ring
    have hdiff : 0 ≤ -2 * t * a + t ^ 2 * b := by linarith [hmin, hexp]
    have htb : t * b < a := by
      have h1 : t * (b + 1) ≤ a := (le_div_iff₀ (by linarith)).mp ht_le_ab
      linarith
    nlinarith
  -- Strict separation: `𝔼[D0 * h] = -𝔼[D0²] < 0`.
  have hD0_ne : ∃ z, D0 z ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnsos
    have heq : h = sStar := by
      ext z
      have := hall z
      dsimp [D0] at this
      linarith
    rwa [heq]
  have hD0_sq_pos : 0 < cubeExp (fun z => (D0 z) ^ 2) := by
    obtain ⟨z₀, hz₀⟩ := hD0_ne
    unfold cubeExp
    apply mul_pos (by positivity)
    have h1 : 0 < (D0 z₀) ^ 2 := sq_pos_of_ne_zero hz₀
    have h2 : (D0 z₀) ^ 2 ≤ ∑ z : Cube n, (D0 z) ^ 2 :=
      Finset.single_le_sum (fun z _ => sq_nonneg _) (Finset.mem_univ z₀)
    linarith
  have hD0_h_neg : cubeExp (fun z => D0 z * h z) < 0 := by
    have heq : cubeExp (fun z => D0 z * h z) =
        cubeExp (fun z => D0 z * sStar z) - cubeExp (fun z => (D0 z) ^ 2) := by
      have hpw : ∀ z, D0 z * h z = D0 z * sStar z - (D0 z) ^ 2 := fun z => by
        dsimp [D0]; ring
      simp_rw [hpw, cubeExp_sub]
    linarith
  -- Bound `|fhat D0 p| ≤ cubeExp D0` for all `p`.
  have hD0_fhat_le : ∀ p : Cube n, |fhat D0 p| ≤ cubeExp D0 := by
    intro p
    by_cases hp : weight p ≤ 2 * k
    · have h1 := hD0_dual _ (isSos_one_add_chi hp)
      have h2 := hD0_dual _ (isSos_one_sub_chi hp)
      have hadd : cubeExp (fun z => D0 z * (1 + chi p z)) = cubeExp D0 + fhat D0 p := by
        simp_rw [mul_add, mul_one, cubeExp_add]; rfl
      have hsub : cubeExp (fun z => D0 z * (1 - chi p z)) = cubeExp D0 - fhat D0 p := by
        simp_rw [mul_sub, mul_one, cubeExp_sub]; rfl
      rw [hadd] at h1
      rw [hsub] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · push Not at hp
      rw [hD0_deg p hp, abs_zero]
      have h1 := hD0_dual (fun _ => 1) (by
        have h0 := isSos_sq (degLe_const (n := n) k (1 : ℝ))
        simpa using h0)
      simpa using h1
  -- Deduce `cubeExp D0 > 0`.
  have hD0_exp_pos : 0 < cubeExp D0 := by
    have hpar := parseval D0
    rw [hpar] at hD0_sq_pos
    by_contra hle
    push Not at hle
    have hzero : ∀ p : Cube n, fhat D0 p = 0 := by
      intro p
      have habs := hD0_fhat_le p
      have : |fhat D0 p| ≤ 0 := habs.trans hle
      exact abs_nonpos_iff.mp this
    simp [hzero] at hD0_sq_pos
  -- Normalize `D := (cubeExp D0)⁻¹ * D0`.
  let c : ℝ := (cubeExp D0)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hD0_exp_pos
  let D : Cube n → ℝ := fun z => c * D0 z
  have hD_deg : DegLe (2 * k) D := degLe_smul c hD0_deg
  have hD_fhat : ∀ p : Cube n, |fhat D p| ≤ 1 := by
    intro p
    rw [show fhat D p = c * fhat D0 p from fhat_smul c D0 p, abs_mul, abs_of_pos hc_pos]
    calc
      c * |fhat D0 p| ≤ c * cubeExp D0 := mul_le_mul_of_nonneg_left (hD0_fhat_le p) hc_pos.le
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hD0_exp_pos)
  refine ⟨D, hD_deg, ?_, ?_, ?_, hD_fhat, ?_, ?_⟩
  · change cubeExp (fun z => c * D0 z) = 1
    rw [cubeExp_smul]
    exact inv_mul_cancel₀ (ne_of_gt hD0_exp_pos)
  · intro s hs
    have : (fun z => D z * s z) = fun z => c * (D0 z * s z) := by ext z; dsimp [D]; ring
    rw [this, cubeExp_smul]
    exact mul_nonneg hc_pos.le (hD0_dual s hs)
  · have : (fun z => D z * h z) = fun z => c * (D0 z * h z) := by ext z; dsimp [D]; ring
    rw [this, cubeExp_smul]
    exact mul_neg_of_pos_of_neg hc_pos hD0_h_neg
  · intro z
    rw [← fourier_inversion D z]
    calc
      |∑ p : Cube n, fhat D p * chi p z|
          ≤ ∑ p : Cube n, |fhat D p * chi p z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ Finset.univ.filter (fun p : Cube n => weight p ≤ 2 * k), |fhat D p| := by
            symm
            rw [Finset.sum_subset (Finset.filter_subset _ _)]
            · apply Finset.sum_congr rfl; intro p _
              rw [abs_mul, abs_chi, mul_one]
            · intro p _ hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
              simp [hD_deg p hp]
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Cube n => weight p ≤ 2 * k), (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => hD_fhat p
      _ = monomCount n (2 * k) := by
            simp [card_weight_le]
  · rw [parseval D]
    calc
      ∑ p : Cube n, (fhat D p) ^ 2
          = ∑ p ∈ Finset.univ.filter (fun p : Cube n => weight p ≤ 2 * k), (fhat D p) ^ 2 := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro p _ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
            simp [hD_deg p hp]
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Cube n => weight p ≤ 2 * k), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro p _
            have h1 := hD_fhat p
            have h2 : |fhat D p| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq_abs] using h2
      _ = monomCount n (2 * k) := by
            simp [card_weight_le]

end SosSeparation

end ExponentialPsdRankLifting
