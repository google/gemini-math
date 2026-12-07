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

/-!
# Isotropic Normalization (Lemma 3.4)

Given `f : Cube n → ℝ` with `𝔼[f] = 1` and a rank-`r` PSD factorization
`M_f(x, y) = Tr(A_x B_y)`, we whiten `B̄ := 𝔼_y[B_y]` on its positive eigenspace
`ρ := {i : Fin r // 0 < hBbar.eigenvalues i}` (`Fintype.card ρ ≤ r`), producing
normalized PSD factors `F_x, G_y : Matrix ρ ρ ℝ` with:
- `Tr(F_x G_y) = M_f(x, y)`,
- `𝔼_y[G_y] = 1` (and `𝔼_y[‖G_y‖_F] ≤ r`),
- `Tr(F_x) = 1` and `‖F_x‖_F² ≤ 1`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ExponentialPsdRankLifting

/-- Bundle holding a normalized PSD factorization over an index type `ρ` of cardinality `≤ r`. -/
structure NormalizedFact {n m : ℕ} (r : ℕ) (f : Cube n → ℝ) where
  ρ : Type
  [instFintype : Fintype ρ]
  [instDecEq : DecidableEq ρ]
  card_le : Fintype.card ρ ≤ r
  F : (Fin n → GadgetDom m) → Matrix ρ ρ ℝ
  G : (Fin n → GadgetDom m) → Matrix ρ ρ ℝ
  F_psd : ∀ x, (F x).PosSemidef
  G_psd : ∀ y, (G y).PosSemidef
  factor_eq : ∀ x y, (F x * G y).trace = liftedMatrix f x y
  avg_G : (qReal m ^ n)⁻¹ • ∑ y : Fin n → GadgetDom m, G y = 1
  trace_F : ∀ x, (F x).trace = 1
  frobSq_F_le : ∀ x, frobSq (F x) ≤ 1
  avg_frobNorm_G_le : (qReal m ^ n)⁻¹ * ∑ y : Fin n → GadgetDom m, frobNorm (G y) ≤ (r : ℝ)

attribute [instance] NormalizedFact.instFintype NormalizedFact.instDecEq

/-- **Lemma 3.4 (Isotropic Normalization).** -/
noncomputable def isotropic_normalization {n m r : ℕ} {f : Cube n → ℝ}
    (hf_mean : cubeExp f = 1) (hfact : HasPsdFact r (liftedMatrix (m := m) f)) :
    NormalizedFact (m := m) r f := by
  classical
  let A := hfact.choose
  let B := hfact.choose_spec.choose
  have hA : ∀ x, (A x).PosSemidef := hfact.choose_spec.choose_spec.1
  have hB : ∀ y, (B y).PosSemidef := hfact.choose_spec.choose_spec.2.1
  have hM : ∀ x y, liftedMatrix f x y = (A x * B y).trace := hfact.choose_spec.choose_spec.2.2
  -- Average column matrix `B̄ = 𝔼_y[B_y]`.
  let c : ℝ := (qReal m ^ n)⁻¹
  have hc_pos : 0 < c := by unfold c; exact inv_pos.mpr (pow_pos (qReal_pos m) n)
  let Bbar : Matrix (Fin r) (Fin r) ℝ := c • ∑ y : Fin n → GadgetDom m, B y
  have hBsum_psd : (∑ y : Fin n → GadgetDom m, B y).PosSemidef := by
    have hgen : ∀ s : Finset (Fin n → GadgetDom m), (∑ y ∈ s, B y).PosSemidef := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hB a).add ih
    exact hgen Finset.univ
  have hBbar_psd : Bbar.PosSemidef := hBsum_psd.smul (le_of_lt hc_pos)
  let hBbarH := hBbar_psd.isHermitian
  let U := eigU hBbarH
  let ev := hBbarH.eigenvalues
  have hev_nonneg : ∀ i, 0 ≤ ev i := hBbar_psd.eigenvalues_nonneg
  -- Positive-eigenvalue index subtype `ρ`.
  let ρ := {i : Fin r // 0 < ev i}
  -- Rectangular matrix `V : Matrix (Fin r) ρ ℝ` of positive-eigenvalue columns of `U`,
  -- and scaling factors `Λ^{1/2}`, `Λ^{-1/2}`.
  let V : Matrix (Fin r) ρ ℝ := fun i j => U i j.1
  let sHalf : Matrix ρ ρ ℝ := Matrix.diagonal (fun j => Real.sqrt (ev j.1))
  let sInvHalf : Matrix ρ ρ ℝ := Matrix.diagonal (fun j => (Real.sqrt (ev j.1))⁻¹)
  let Wpos : Matrix (Fin r) ρ ℝ := V * sHalf
  let Winv : Matrix (Fin r) ρ ℝ := V * sInvHalf
  -- Projection `P = V Vᵀ` and `P_⊥ = 1 - P`.
  let P : Matrix (Fin r) (Fin r) ℝ := V * Vᵀ
  let Pperp : Matrix (Fin r) (Fin r) ℝ := 1 - P
  have hP_eq : P = U * Matrix.diagonal (fun i => if 0 < ev i then (1 : ℝ) else 0) * Uᵀ := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have h1 : ∑ x : Fin r, (∑ y : Fin r, U a y * (if y = x then if 0 < ev y then 1 else 0 else 0)) * U b x =
        ∑ x : Fin r, if 0 < ev x then U a x * U b x else 0 := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]; split_ifs <;> ring
      · intro y _ hy; simp [hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [h1, ← Finset.sum_filter]
    symm
    exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin r => 0 < ev i))
      (fun i => by simp) (fun i => U a i * U b i)
  have hPperp_eq : Pperp = U * Matrix.diagonal (fun i => if 0 < ev i then (0 : ℝ) else 1) * Uᵀ := by
    unfold Pperp
    rw [hP_eq]
    have h1 : (1 : Matrix (Fin r) (Fin r) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, eigU_mul_transpose_self hBbarH]
    conv_lhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have hd : Matrix.diagonal (fun _ : Fin r => (1 : ℝ)) -
        Matrix.diagonal (fun i => if 0 < ev i then (1 : ℝ) else 0) =
        Matrix.diagonal (fun i => if 0 < ev i then (0 : ℝ) else 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
    rw [hd]
  have hPperp_T : Pperpᵀ = Pperp := by
    rw [hPperp_eq]; simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.diagonal_transpose]
  have hPperp_Bbar : Pperp * Bbar = 0 := by
    rw [hPperp_eq, spectral_eq hBbarH]
    have hU := eigU_transpose_mul_self hBbarH
    calc
      U * Matrix.diagonal (fun i => if 0 < ev i then (0 : ℝ) else 1) * Uᵀ *
          (U * Matrix.diagonal ev * Uᵀ)
          = U * (Matrix.diagonal (fun i => if 0 < ev i then (0 : ℝ) else 1) * (Uᵀ * U) *
              Matrix.diagonal ev) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hz : Matrix.diagonal (fun i => (if 0 < ev i then (0 : ℝ) else 1) * ev i) = 0 := by
            ext i j
            simp only [Matrix.diagonal_apply, Matrix.zero_apply]
            split_ifs with hij h
            · simp
            · have h0 : ev i = 0 := le_antisymm (not_lt.mp h) (hev_nonneg i)
              simp [h0]
            · rfl
          rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  -- Every `B y` satisfies `B y = P * B y * P` because `Tr(P_⊥ B̄ P_⊥) = 0`.
  have hB_support : ∀ y, Pperp * B y = 0 ∧ B y * Pperp = 0 := by
    have htr_zero : (Pperp * Bbar * Pperp).trace = 0 := by
      rw [hPperp_Bbar, Matrix.zero_mul, Matrix.trace_zero]
    have hsum_zero : c * ∑ y, (Pperp * B y * Pperp).trace = 0 := by
      have heq : Pperp * Bbar * Pperp = c • ∑ y, Pperp * B y * Pperp := by
        simp [Bbar, Finset.mul_sum, Finset.sum_mul]
      rw [heq, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum] at htr_zero
      exact htr_zero
    have hsum0 : ∑ y, (Pperp * B y * Pperp).trace = 0 :=
      (mul_eq_zero.mp hsum_zero).resolve_left (ne_of_gt hc_pos)
    have hterm_nonneg : ∀ y ∈ Finset.univ, 0 ≤ (Pperp * B y * Pperp).trace := by
      intro y _
      have hP : (Pperp * B y * Pperp).PosSemidef := by
        have h := (hB y).mul_mul_conjTranspose_same Pperp
        rwa [conjTranspose_eq_transpose_real, hPperp_T] at h
      exact hP.trace_nonneg
    intro y
    have hy0 : (Pperp * B y * Pperp).trace = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0 y (Finset.mem_univ y)
    have hsqrt0 : frobSq (psdSqrt (hB y) * Pperp) = 0 := by
      have hST : (psdSqrt (hB y))ᵀ = psdSqrt (hB y) :=
        isHermitian_transpose_eq (psdSqrt_isHermitian (hB y))
      unfold frobSq frobInner
      rw [Matrix.transpose_mul, hPperp_T, hST, Matrix.mul_assoc,
        ← Matrix.mul_assoc (psdSqrt (hB y)), psdSqrt_mul_self (hB y), ← Matrix.mul_assoc]
      exact hy0
    have hsp : psdSqrt (hB y) * Pperp = 0 := (frobSq_eq_zero_iff _).mp hsqrt0
    have hR : B y * Pperp = 0 := by
      rw [← psdSqrt_mul_self (hB y), Matrix.mul_assoc, hsp, Matrix.mul_zero]
    have hL : Pperp * B y = 0 := by
      have hT := congr_arg Matrix.transpose hR
      have hBT : (B y)ᵀ = B y := isHermitian_transpose_eq (hB y).isHermitian
      rw [Matrix.transpose_mul, hPperp_T, hBT, Matrix.transpose_zero] at hT
      exact hT
    exact ⟨hL, hR⟩
  have hB_eq_PBP : ∀ y, B y = P * B y * P := by
    intro y
    obtain ⟨hL, hR⟩ := hB_support y
    have hPB : P * B y = B y := by
      have h1 : (1 - P) * B y = 0 := hL
      rw [Matrix.sub_mul, Matrix.one_mul] at h1
      exact (sub_eq_zero.mp h1).symm
    have hBP : B y * P = B y := by
      have h1 : B y * (1 - P) = 0 := hR
      rw [Matrix.mul_sub, Matrix.mul_one] at h1
      exact (sub_eq_zero.mp h1).symm
    rw [hPB, hBP]
  -- Define normalized `F x := Wposᵀ * A x * Wpos` and `G y := Winvᵀ * B y * Winv`.
  let F : (Fin n → GadgetDom m) → Matrix ρ ρ ℝ := fun x => Wposᵀ * A x * Wpos
  let G : (Fin n → GadgetDom m) → Matrix ρ ρ ℝ := fun y => Winvᵀ * B y * Winv
  have hF_psd : ∀ x, (F x).PosSemidef := fun x => by
    have h := (hA x).mul_mul_conjTranspose_same Wposᵀ
    rwa [conjTranspose_eq_transpose_real, Matrix.transpose_transpose] at h
  have hG_psd : ∀ y, (G y).PosSemidef := fun y => by
    have h := (hB y).mul_mul_conjTranspose_same Winvᵀ
    rwa [conjTranspose_eq_transpose_real, Matrix.transpose_transpose] at h
  -- `Wpos * Winvᵀ = P`.
  have hWW : Wpos * Winvᵀ = P := by
    unfold Wpos Winv P
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc sHalf, Matrix.diagonal_mul_diagonal]
    have h1 : (fun j : ρ => Real.sqrt (ev j.1) * (Real.sqrt (ev j.1))⁻¹) = fun _ => (1 : ℝ) := by
      ext j
      exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr j.2))
    rw [h1, Matrix.diagonal_one, Matrix.one_mul]
  have hWW' : Winv * Wposᵀ = P := by
    have h := congr_arg Matrix.transpose hWW
    have hPT : Pᵀ = P := by simp [P, Matrix.transpose_mul]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hPT] at h
    exact h
  have hfactor : ∀ x y, (F x * G y).trace = liftedMatrix f x y := by
    intro x y
    rw [hM x y]
    calc
      (F x * G y).trace
          = (Wposᵀ * (A x * Wpos * (Winvᵀ * B y * Winv))).trace := by
              simp only [F, G, Matrix.mul_assoc]
      _ = ((A x * Wpos * (Winvᵀ * B y * Winv)) * Wposᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (A x * (Wpos * Winvᵀ) * B y * (Winv * Wposᵀ)).trace := by
              simp only [Matrix.mul_assoc]
      _ = (A x * (P * B y * P)).trace := by
          rw [hWW, hWW']; simp only [Matrix.mul_assoc]
      _ = (A x * B y).trace := by rw [← hB_eq_PBP y]
  -- `Vᵀ * Bbar * V = diagonal (fun j : ρ => ev j.1)`.
  have hV_Bbar_V : Vᵀ * Bbar * V = Matrix.diagonal (fun j : ρ => ev j.1) := by
    have hVU : Vᵀ * U = fun (j : ρ) (k : Fin r) => if j.1 = k then (1 : ℝ) else 0 := by
      ext j k
      have hU := eigU_transpose_mul_self hBbarH
      have hjk := congr_fun (congr_fun hU j.1) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hjk
    have hUV : Uᵀ * V = fun (k : Fin r) (j : ρ) => if k = j.1 then (1 : ℝ) else 0 := by
      ext k j
      have hU := eigU_transpose_mul_self hBbarH
      have hkj := congr_fun (congr_fun hU k) j.1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hkj
    rw [spectral_eq hBbarH]
    calc
      Vᵀ * (U * Matrix.diagonal ev * Uᵀ) * V
          = (Vᵀ * U) * Matrix.diagonal ev * (Uᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j : ρ => ev j.1) := by
          ext j₁ j₂
          rw [hVU, hUV]
          change ∑ k : Fin r, (∑ l : Fin r, (if j₁.1 = l then (1 : ℝ) else 0) *
              Matrix.diagonal ev l k) * (if k = j₂.1 then (1 : ℝ) else 0) =
            Matrix.diagonal (fun j : ρ => ev j.1) j₁ j₂
          rw [Finset.sum_eq_single j₂.1]
          · rw [Finset.sum_eq_single j₁.1]
            · simp only [Matrix.diagonal_apply, ↓reduceIte, one_mul, mul_one]
              by_cases h : j₁ = j₂
              · subst h; simp
              · have hne : j₁.1 ≠ j₂.1 := fun heq => h (Subtype.ext heq)
                simp [h, hne]
            · intro l _ hl; simp [Ne.symm hl]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
  have havg_G : c • ∑ y, G y = 1 := by
    have hsInvT : sInvHalfᵀ = sInvHalf := Matrix.diagonal_transpose _
    have heq : c • ∑ y, G y = sInvHalf * (Vᵀ * Bbar * V) * sInvHalf := by
      have hsum : ∑ y : Fin n → GadgetDom m, G y =
          sInvHalf * (Vᵀ * (∑ y, B y) * V) * sInvHalf := by
        simp only [G, Winv, Matrix.transpose_mul, hsInvT]
        calc
          ∑ y : Fin n → GadgetDom m, sInvHalf * Vᵀ * B y * (V * sInvHalf)
              = (∑ y : Fin n → GadgetDom m, sInvHalf * Vᵀ * B y) * (V * sInvHalf) := by
                rw [Matrix.sum_mul]
          _ = sInvHalf * Vᵀ * (∑ y : Fin n → GadgetDom m, B y) * (V * sInvHalf) := by
                rw [← Matrix.mul_sum]
          _ = sInvHalf * (Vᵀ * (∑ y : Fin n → GadgetDom m, B y) * V) * sInvHalf := by
                simp only [Matrix.mul_assoc]
      rw [hsum]
      simp only [Bbar, Matrix.mul_smul, Matrix.smul_mul]
    rw [heq, hV_Bbar_V, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have h1 : (fun j : ρ => (Real.sqrt (ev j.1))⁻¹ * ev j.1 * (Real.sqrt (ev j.1))⁻¹) =
        fun _ => (1 : ℝ) := by
      ext j
      have hsq : Real.sqrt (ev j.1) * Real.sqrt (ev j.1) = ev j.1 :=
        Real.mul_self_sqrt (le_of_lt j.2)
      have hne : Real.sqrt (ev j.1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr j.2)
      field_simp [hne]
      linarith
    rw [h1, Matrix.diagonal_one]
  have htrace_F : ∀ x, (F x).trace = 1 := by
    intro x
    calc
      (F x).trace = (F x * (c • ∑ y, G y)).trace := by rw [havg_G, Matrix.mul_one]
      _ = c * ∑ y, (F x * G y).trace := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
      _ = c * ∑ y, liftedMatrix f x y := by simp_rw [hfactor]
      _ = cubeExp f := row_avg_liftedMatrix f x
      _ = 1 := hf_mean
  have hfrobSq_F : ∀ x, frobSq (F x) ≤ 1 := by
    intro x
    have h1 : frobNorm (F x) ≤ (F x).trace := frobNorm_le_trace (hF_psd x)
    rw [htrace_F x] at h1
    have h2 := frobNorm_nonneg (F x)
    rw [← frobNorm_sq]
    nlinarith
  have hcard_le : Fintype.card ρ ≤ r := by
    simpa [ρ] using Fintype.card_subtype_le (fun i : Fin r => 0 < ev i)
  have havg_frobNorm_G : c * ∑ y, frobNorm (G y) ≤ (r : ℝ) := by
    calc
      c * ∑ y, frobNorm (G y)
          ≤ c * ∑ y, (G y).trace :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun y _ => frobNorm_le_trace (hG_psd y)) (le_of_lt hc_pos)
      _ = (c • ∑ y, G y).trace := by
            rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
      _ = (1 : Matrix ρ ρ ℝ).trace := by rw [havg_G]
      _ = (Fintype.card ρ : ℝ) := by simp [Matrix.trace_one]
      _ ≤ (r : ℝ) := Nat.cast_le.mpr hcard_le
  exact {
    ρ := ρ
    card_le := hcard_le
    F := F
    G := G
    F_psd := hF_psd
    G_psd := hG_psd
    factor_eq := hfactor
    avg_G := havg_G
    trace_F := htrace_F
    frobSq_F_le := hfrobSq_F
    avg_frobNorm_G_le := havg_frobNorm_G
  }

end ExponentialPsdRankLifting
