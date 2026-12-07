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

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Boolean Cube Fourier Analysis and Sum-of-Squares Cones

Finite-dimensional Fourier–Walsh analysis on `Cube n := Fin n → Bool` with
uniform expectation `cubeExp`, parity characters `chi`, Fourier coefficients
`fhat`, multilinear degree `DegLe`, and the degree-`k` sum-of-squares cone `IsSos`.
-/

@[expose] public section

open scoped BigOperators

namespace ExponentialPsdRankLifting

/-- The `n`-dimensional Boolean cube, represented as `Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Maps `false ↦ +1`, `true ↦ -1`. -/
def bsign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma bsign_false : bsign false = 1 := rfl
@[simp] lemma bsign_true : bsign true = -1 := rfl

lemma bsign_sq (b : Bool) : (bsign b) ^ 2 = 1 := by cases b <;> norm_num

lemma bsign_mul_self (b : Bool) : bsign b * bsign b = 1 := by cases b <;> norm_num

lemma bsign_xor (a b : Bool) : bsign (xor a b) = bsign a * bsign b := by
  cases a <;> cases b <;> norm_num

lemma sum_bsign : ∑ b : Bool, bsign b = 0 := by simp [bsign]

/-- Coordinatewise XOR on `Cube n`. -/
def cubeXor {n : ℕ} (u p : Cube n) : Cube n := fun i => xor (u i) (p i)

lemma cubeXor_comm {n : ℕ} (u p : Cube n) : cubeXor u p = cubeXor p u := by
  ext i; simp [cubeXor, Bool.xor_comm]

lemma cubeXor_self {n : ℕ} (u : Cube n) : cubeXor u u = fun _ => false := by
  ext i; simp [cubeXor]

lemma cubeXor_invol {n : ℕ} (u p : Cube n) : cubeXor u (cubeXor u p) = p := by
  ext i; simp only [cubeXor]; cases u i <;> cases p i <;> rfl

/-- Hamming weight of `p : Cube n`. -/
def weight {n : ℕ} (p : Cube n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => p i = true)).card

/-- Hamming distance `|u ⊕ p|`. -/
def hammingDist {n : ℕ} (u p : Cube n) : ℕ := weight (cubeXor u p)

lemma weight_le {n : ℕ} (p : Cube n) : weight p ≤ n := by
  unfold weight
  simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => p i = true))

lemma hammingDist_comm {n : ℕ} (u p : Cube n) : hammingDist u p = hammingDist p u := by
  rw [hammingDist, cubeXor_comm, hammingDist]

/-- Parity character `χ_p(z) = ∏_{i : p i = true} bsign (z i)`. -/
def chi {n : ℕ} (p z : Cube n) : ℝ :=
  ∏ i : Fin n, if p i then bsign (z i) else 1

lemma chi_sq {n : ℕ} (p z : Cube n) : (chi p z) ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  split_ifs
  · exact bsign_sq (z i)
  · norm_num

lemma chi_mul_self {n : ℕ} (p z : Cube n) : chi p z * chi p z = 1 := by
  simpa [sq] using chi_sq p z

lemma chi_mul {n : ℕ} (u p z : Cube n) : chi u z * chi p z = chi (cubeXor u p) z := by
  unfold chi cubeXor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases u i <;> cases p i <;> simp [bsign_mul_self]

lemma chi_false {n : ℕ} (z : Cube n) : chi (fun _ => false) z = 1 := by
  simp [chi]

lemma abs_chi {n : ℕ} (p z : Cube n) : |chi p z| = 1 := by
  have h := chi_sq p z
  have h1 : |chi p z| ^ 2 = 1 := by rw [sq_abs, h]
  nlinarith [abs_nonneg (chi p z)]

/-- Uniform expectation over `Cube n`. -/
noncomputable def cubeExp {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, f z

lemma cubeExp_const {n : ℕ} (c : ℝ) : cubeExp (fun _ : Cube n => c) = c := by
  unfold cubeExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp [nsmul_eq_mul]

lemma cubeExp_add {n : ℕ} (f g : Cube n → ℝ) :
    cubeExp (fun z => f z + g z) = cubeExp f + cubeExp g := by
  unfold cubeExp; rw [Finset.sum_add_distrib, mul_add]

lemma cubeExp_sub {n : ℕ} (f g : Cube n → ℝ) :
    cubeExp (fun z => f z - g z) = cubeExp f - cubeExp g := by
  unfold cubeExp; rw [Finset.sum_sub_distrib, mul_sub]

lemma cubeExp_smul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    cubeExp (fun z => c * f z) = c * cubeExp f := by
  unfold cubeExp; rw [← Finset.mul_sum]; ring

lemma cubeExp_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ cubeExp f := by
  unfold cubeExp
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hf z)

lemma cubeExp_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ z, f z ≤ g z) :
    cubeExp f ≤ cubeExp g := by
  unfold cubeExp
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => h z) (by positivity)

/-- `∑_z χ_p(z)` equals `2^n` if `p = 0` and `0` otherwise. -/
lemma sum_chi {n : ℕ} (p : Cube n) :
    ∑ z : Cube n, chi p z = if p = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  unfold chi
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if p i then bsign b else 1)]
  by_cases hp : p = (fun _ => false)
  · subst hp
    simp
  · rw [if_neg hp]
    have hex : ∃ i : Fin n, p i = true := by
      by_contra hall
      push Not at hall
      apply hp
      ext i
      cases hpi : p i
      · rfl
      · exact absurd hpi (hall i)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

lemma cubeExp_chi {n : ℕ} (p : Cube n) :
    cubeExp (chi p) = if p = (fun _ => false) then 1 else 0 := by
  unfold cubeExp
  rw [sum_chi]
  split_ifs
  · field_simp
  · simp

lemma cubeExp_chi_mul {n : ℕ} (u p : Cube n) :
    cubeExp (fun z => chi u z * chi p z) = if u = p then 1 else 0 := by
  have h : (fun z => chi u z * chi p z) = chi (cubeXor u p) := by
    ext z; exact chi_mul u p z
  rw [h, cubeExp_chi]
  have hiff : cubeXor u p = (fun _ => false) ↔ u = p := by
    constructor
    · intro h0
      ext i
      have hi := congr_fun h0 i
      cases hui : u i <;> cases hpi : p i <;> simp [cubeXor, hui, hpi] at hi ⊢
    · intro heq; subst heq; exact cubeXor_self u
  simp [hiff]

/-- Fourier–Walsh coefficient `f̂(p) = 𝔼_z[f(z) χ_p(z)]`. -/
noncomputable def fhat {n : ℕ} (f : Cube n → ℝ) (p : Cube n) : ℝ :=
  cubeExp (fun z => f z * chi p z)

lemma fhat_false {n : ℕ} (f : Cube n → ℝ) : fhat f (fun _ => false) = cubeExp f := by
  simp [fhat, chi_false]

lemma fhat_add {n : ℕ} (f g : Cube n → ℝ) (p : Cube n) :
    fhat (fun z => f z + g z) p = fhat f p + fhat g p := by
  simp [fhat, add_mul, cubeExp_add]

lemma fhat_sub {n : ℕ} (f g : Cube n → ℝ) (p : Cube n) :
    fhat (fun z => f z - g z) p = fhat f p - fhat g p := by
  simp [fhat, sub_mul, cubeExp_sub]

lemma fhat_smul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) (p : Cube n) :
    fhat (fun z => c * f z) p = c * fhat f p := by
  simp [fhat, mul_assoc, cubeExp_smul]

/-- Fourier–Walsh inversion on `Cube n`. -/
theorem fourier_inversion {n : ℕ} (f : Cube n → ℝ) (z : Cube n) :
    ∑ p : Cube n, fhat f p * chi p z = f z := by
  unfold fhat cubeExp
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ w : Cube n,
      ∑ p : Cube n, ((2 : ℝ) ^ n)⁻¹ * (f w * chi p w) * chi p z =
        f w * (if w = z then 1 else 0) := by
    intro w
    have h1 : ∀ p : Cube n,
        ((2 : ℝ) ^ n)⁻¹ * (f w * chi p w) * chi p z =
          f w * (((2 : ℝ) ^ n)⁻¹ * chi (cubeXor w z) p) := by
      intro p
      have hsym : chi p w * chi p z = chi (cubeXor w z) p := by
        unfold chi cubeXor
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        cases p i <;> cases w i <;> cases z i <;> norm_num [bsign]
      rw [show ((2 : ℝ) ^ n)⁻¹ * (f w * chi p w) * chi p z =
          f w * (((2 : ℝ) ^ n)⁻¹ * (chi p w * chi p z)) by ring, hsym]
    simp_rw [h1, ← Finset.mul_sum]
    have hce : ((2 : ℝ) ^ n)⁻¹ * ∑ p : Cube n, chi (cubeXor w z) p =
        cubeExp (chi (cubeXor w z)) := rfl
    rw [hce, cubeExp_chi]
    have hiff : cubeXor w z = (fun _ => false) ↔ w = z := by
      constructor
      · intro h0; ext i; have hi := congr_fun h0 i
        cases hwi : w i <;> cases hzi : z i <;> simp [cubeXor, hwi, hzi] at hi ⊢
      · intro heq; subst heq; exact cubeXor_self w
    simp [hiff]
  simp_rw [hterm]
  simp

/-- Plancherel / Parseval identity on `Cube n`. -/
theorem plancherel {n : ℕ} (f g : Cube n → ℝ) :
    cubeExp (fun z => f z * g z) = ∑ p : Cube n, fhat f p * fhat g p := by
  have h1 : (fun z => f z * g z) = fun z => ∑ p : Cube n, fhat f p * (g z * chi p z) := by
    ext z
    conv_lhs => rw [← fourier_inversion f z]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _; ring
  rw [h1]
  unfold cubeExp
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum]
  unfold fhat cubeExp
  ring

theorem parseval {n : ℕ} (f : Cube n → ℝ) :
    cubeExp (fun z => (f z) ^ 2) = ∑ p : Cube n, (fhat f p) ^ 2 := by
  simpa [sq] using plancherel f f

/-- `DegLe k f` means `f` has multilinear Fourier degree at most `k`. -/
def DegLe {n : ℕ} (k : ℕ) (f : Cube n → ℝ) : Prop :=
  ∀ p : Cube n, k < weight p → fhat f p = 0

lemma degLe_all {n : ℕ} (f : Cube n → ℝ) : DegLe n f := by
  intro p hp
  exact absurd (weight_le p) (not_le.mpr hp)

lemma degLe_mono {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : Cube n → ℝ} (hf : DegLe k₁ f) :
    DegLe k₂ f :=
  fun p hp => hf p (lt_of_le_of_lt hk hp)

lemma degLe_const {n : ℕ} (k : ℕ) (c : ℝ) : DegLe (n := n) k (fun _ => c) := by
  intro p hp
  unfold fhat
  rw [cubeExp_smul, cubeExp_chi]
  split_ifs with h0
  · subst h0
    simp [weight] at hp
  · simp

lemma degLe_add {n : ℕ} {k : ℕ} {f g : Cube n → ℝ} (hf : DegLe k f) (hg : DegLe k g) :
    DegLe k (fun z => f z + g z) := by
  intro p hp; rw [fhat_add, hf p hp, hg p hp, add_zero]

lemma degLe_sub {n : ℕ} {k : ℕ} {f g : Cube n → ℝ} (hf : DegLe k f) (hg : DegLe k g) :
    DegLe k (fun z => f z - g z) := by
  intro p hp; rw [fhat_sub, hf p hp, hg p hp, sub_zero]

lemma degLe_smul {n : ℕ} {k : ℕ} (c : ℝ) {f : Cube n → ℝ} (hf : DegLe k f) :
    DegLe k (fun z => c * f z) := by
  intro p hp; rw [fhat_smul, hf p hp, mul_zero]

lemma degLe_chi {n : ℕ} {k : ℕ} {p : Cube n} (hp : weight p ≤ k) : DegLe k (chi p) := by
  intro q hq
  unfold fhat
  rw [cubeExp_chi_mul]
  split_ifs with heq
  · subst heq; omega
  · rfl

lemma weight_cubeXor_le {n : ℕ} (p₁ p₂ : Cube n) :
    weight (cubeXor p₁ p₂) ≤ weight p₁ + weight p₂ := by
  unfold weight
  calc
    (Finset.univ.filter (fun i : Fin n => cubeXor p₁ p₂ i = true)).card
        ≤ ((Finset.univ.filter (fun i : Fin n => p₁ i = true)) ∪
            (Finset.univ.filter (fun i : Fin n => p₂ i = true))).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            cubeXor] at hi ⊢
          cases h1 : p₁ i <;> cases h2 : p₂ i <;> simp [h1, h2] at hi ⊢
    _ ≤ _ := Finset.card_union_le _ _

lemma degLe_mul {n : ℕ} {k₁ k₂ : ℕ} {f g : Cube n → ℝ}
    (hf : DegLe k₁ f) (hg : DegLe k₂ g) :
    DegLe (k₁ + k₂) (fun z => f z * g z) := by
  intro q hq
  unfold fhat
  have hexp : ∀ z, f z * g z * chi q z =
      ∑ p₁ : Cube n, ∑ p₂ : Cube n, (fhat f p₁ * fhat g p₂) * (chi (cubeXor p₁ p₂) z * chi q z) := by
    intro z
    conv_lhs => rw [← fourier_inversion f z, ← fourier_inversion g z]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p₁ _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p₂ _
    rw [← chi_mul]; ring
  simp_rw [hexp]
  unfold cubeExp
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro p₁ _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro p₂ _
  by_cases h1 : k₁ < weight p₁
  · simp [hf p₁ h1]
  · by_cases h2 : k₂ < weight p₂
    · simp [hg p₂ h2]
    · push Not at h1 h2
      have hne : cubeXor p₁ p₂ ≠ q := by
        intro heq
        have hw := weight_cubeXor_le p₁ p₂
        rw [heq] at hw
        omega
      rw [← Finset.mul_sum]
      have h0 : ((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, chi (cubeXor p₁ p₂) z * chi q z = 0 := by
        change cubeExp (fun z => chi (cubeXor p₁ p₂) z * chi q z) = 0
        rw [cubeExp_chi_mul, if_neg hne]
      rw [show ((2 : ℝ) ^ n)⁻¹ *
          ((fhat f p₁ * fhat g p₂) * ∑ z : Cube n, chi (cubeXor p₁ p₂) z * chi q z) =
          (fhat f p₁ * fhat g p₂) *
            (((2 : ℝ) ^ n)⁻¹ * ∑ z : Cube n, chi (cubeXor p₁ p₂) z * chi q z) by ring,
        h0, mul_zero]

/-- The degree-`k` sum-of-squares cone `Σ_k`: finite sums of squares of degree-`≤ k` functions. -/
def IsSos {n : ℕ} (k : ℕ) (f : Cube n → ℝ) : Prop :=
  ∃ (M : ℕ) (g : Fin M → Cube n → ℝ),
    (∀ i, DegLe k (g i)) ∧ ∀ z, f z = ∑ i : Fin M, (g i z) ^ 2

lemma isSos_degLe {n : ℕ} {k : ℕ} {f : Cube n → ℝ} (hf : IsSos k f) : DegLe (2 * k) f := by
  rcases hf with ⟨M, g, hg, hsum⟩
  have hfun : f = fun z => ∑ i : Fin M, (g i z) ^ 2 := funext hsum
  rw [hfun]
  have hterm : ∀ i : Fin M, DegLe (k + k) (fun z => g i z * g i z) :=
    fun i => degLe_mul (hg i) (hg i)
  have h2k : 2 * k = k + k := two_mul k
  rw [h2k]
  intro p hp
  unfold fhat cubeExp
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  simpa [sq, fhat, cubeExp] using hterm i p hp

lemma isSos_all {n : ℕ} {f : Cube n → ℝ} (hf : ∀ z, 0 ≤ f z) : IsSos n f := by
  refine ⟨1, fun _ z => Real.sqrt (f z), fun _ => degLe_all _, fun z => ?_⟩
  simp [Real.sq_sqrt (hf z)]

lemma isSos_add {n : ℕ} {k : ℕ} {f₁ f₂ : Cube n → ℝ}
    (h₁ : IsSos k f₁) (h₂ : IsSos k f₂) : IsSos k (fun z => f₁ z + f₂ z) := by
  rcases h₁ with ⟨M₁, g₁, hg₁, hs₁⟩
  rcases h₂ with ⟨M₂, g₂, hg₂, hs₂⟩
  refine ⟨M₁ + M₂, Fin.append g₁ g₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using hg₁ j
    · simpa [Fin.append_right] using hg₂ j
  · intro z
    dsimp only
    rw [hs₁ z, hs₂ z, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

lemma isSos_smul {n : ℕ} {k : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : Cube n → ℝ}
    (hf : IsSos k f) : IsSos k (fun z => c * f z) := by
  rcases hf with ⟨M, g, hg, hs⟩
  refine ⟨M, fun i z => Real.sqrt c * g i z, fun i => degLe_smul _ (hg i), fun z => ?_⟩
  dsimp only
  rw [hs z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, Real.sq_sqrt hc]

lemma isSos_sq {n : ℕ} {k : ℕ} {g : Cube n → ℝ} (hg : DegLe k g) :
    IsSos k (fun z => (g z) ^ 2) :=
  ⟨1, fun _ => g, fun _ => hg, fun z => by simp⟩

lemma isSos_mono {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : Cube n → ℝ} (hf : IsSos k₁ f) :
    IsSos k₂ f := by
  rcases hf with ⟨M, g, hg, hs⟩
  exact ⟨M, g, fun i => degLe_mono hk (hg i), hs⟩

end ExponentialPsdRankLifting
