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

/-!
# Shifted Inner-Product Gadget and Centered Spectral Decoupling (Lemma 4.1 & Lemma 4.6 Step 2)

We represent the `b`-bit alphabet (`b = m + 1`, so `b ≥ 2` corresponds to `m ≥ 1`, though all
identities here hold for all `m : ℕ`) directly as `GadgetDom m := Bool × Cube m`, with
`qReal m := 2^(m+1)`. The shifted inner-product gadget is
`gadgetBool (u₁, u') (v₁, v') := xor u₁ (xor v₁ (ipBool u' v'))`
and `gadget u v := bsign (gadgetBool u v) ∈ {-1, +1}`.

Matching Section 4 of the simplified paper:
- **`(G1)` Row balance:** `∑ v, gadget u v = 0`, fiber size `2^m`, `𝔼_y[M_f(x, y)] = 𝔼[f]`.
- **`(G2)` Column balance:** `∑ u, gadget u v = 0`, fiber size `(q/2)^n`.
- **`(G3)` Spectral norm:** `∑ v, (∑ u, gadget u v * x u)^2 ≤ 2 * q * ∑ u, (x u)^2`
  (i.e. `G_g G_gᵀ ⪯ 2 q I_Q`, `‖G_g‖_op ≤ √(2q)`).
- **Centered spectral decoupling:** for any family `Y : GadgetDom m → Matrix ι κ ℝ`, setting
  `C_w = Y_w Y_wᵀ`, `B₀ = q⁻¹ Y Yᵀ`, and `B₁(y) = S_y B₀ S_y`,
  `𝔼_y[Tr(B₀ B₁(y))] ≤ (2 / q) * (𝔼_w[‖C_w‖_F²] - ‖B₀‖_F²)`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ExponentialPsdRankLifting

/-- Alphabet `Q = {0,1}^{m+1}` represented as `Bool × Cube m`. -/
abbrev GadgetDom (m : ℕ) := Bool × Cube m

/-- Size `q = |Q| = 2^{m+1}` as a real number. -/
def qReal (m : ℕ) : ℝ := (2 : ℝ) ^ (m + 1)

lemma qReal_pos (m : ℕ) : 0 < qReal m := by unfold qReal; positivity

lemma card_gadgetDom (m : ℕ) : (Fintype.card (GadgetDom m) : ℝ) = qReal m := by
  simp [GadgetDom, qReal, Fintype.card_prod, pow_succ']

/-- Fixed degree weight `λ := √(q/2) = 2^{m/2} ≥ 1` (Definition 4.3). -/
noncomputable def gadgetLambda (m : ℕ) : ℝ := Real.sqrt (qReal m / 2)

lemma gadgetLambda_sq (m : ℕ) : (gadgetLambda m) ^ 2 = qReal m / 2 := by
  unfold gadgetLambda
  exact Real.sq_sqrt (by have := qReal_pos m; linarith)

lemma gadgetLambda_ge_one (m : ℕ) : 1 ≤ gadgetLambda m := by
  unfold gadgetLambda qReal
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) / 2 := by
    rw [pow_succ']
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  calc
    (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt ((2 : ℝ) ^ (m + 1) / 2) := Real.sqrt_le_sqrt h1

lemma gadgetLambda_pos (m : ℕ) : 0 < gadgetLambda m :=
  lt_of_lt_of_le zero_lt_one (gadgetLambda_ge_one m)

/-- Inner-product bit `⊕_{i : Fin m} (u' i && v' i)`, evaluated directly as `chi u' v'`. -/
lemma chi_eq_innerProd {m : ℕ} (u' v' : Cube m) :
    chi u' v' = ∏ i : Fin m, bsign (u' i && v' i) := by
  unfold chi
  apply Finset.prod_congr rfl
  intro i _
  cases u' i <;> cases v' i <;> rfl

/-- Boolean inner-product bit `⊕_i (u' i && v' i)`. -/
def ipBool {m : ℕ} (u' v' : Cube m) : Bool :=
  (Finset.univ.filter (fun i : Fin m => u' i && v' i)).card % 2 == 1

lemma bsign_ipBool {m : ℕ} (u' v' : Cube m) : bsign (ipBool u' v') = chi u' v' := by
  rw [chi_eq_innerProd]
  unfold ipBool
  have hprod : ∀ s : Finset (Fin m),
      ∏ i ∈ s, bsign (u' i && v' i) =
        (-1 : ℝ) ^ (s.filter (fun i => u' i && v' i)).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.filter_insert]
      cases h : (u' a && v' a)
      · simp [bsign]
      · have hnot : a ∉ s.filter (fun i => u' i && v' i) := by simp [ha]
        simp only [↓reduceIte]
        rw [Finset.card_insert_of_notMem hnot, pow_succ']
        simp [bsign]
  rw [hprod Finset.univ]
  set k := (Finset.univ.filter (fun i : Fin m => u' i && v' i)).card
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · simp [ht, bsign, ← two_mul, pow_mul]
  · simp [ht, bsign, pow_add, pow_mul]

/-- The shifted inner-product gadget as a Boolean bit. -/
def gadgetBool {m : ℕ} (u v : GadgetDom m) : Bool :=
  xor u.1 (xor v.1 (ipBool u.2 v.2))

/-- The shifted inner-product gadget `g(u, v) ∈ {-1, +1}`. -/
def gadget {m : ℕ} (u v : GadgetDom m) : ℝ :=
  bsign (gadgetBool u v)

lemma gadget_eq {m : ℕ} (u v : GadgetDom m) :
    gadget u v = bsign u.1 * bsign v.1 * chi u.2 v.2 := by
  unfold gadget gadgetBool
  rw [bsign_xor, bsign_xor, bsign_ipBool, mul_assoc]

lemma gadget_sq {m : ℕ} (u v : GadgetDom m) : (gadget u v) ^ 2 = 1 :=
  bsign_sq _

lemma gadget_mul_self {m : ℕ} (u v : GadgetDom m) : gadget u v * gadget u v = 1 :=
  bsign_mul_self _

/-- Coordinatewise lift `g(x, y) : Cube n` for `x, y : Fin n → GadgetDom m`. -/
def liftCoord {n m : ℕ} (x y : Fin n → GadgetDom m) : Cube n :=
  fun i => gadgetBool (x i) (y i)

/-- Lifted matrix `M_f(x, y) = f(g(x₁, y₁), …, g(xₙ, yₙ))`. -/
def liftedMatrix {n m : ℕ} (f : Cube n → ℝ)
    (x y : Fin n → GadgetDom m) : ℝ :=
  f (liftCoord x y)

/-- **(G1) Row balance:** `∑ v, g(u, v) = 0`. -/
lemma gadget_row_balance {m : ℕ} (u : GadgetDom m) :
    ∑ v : GadgetDom m, gadget u v = 0 := by
  simp_rw [gadget_eq]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ v₁ : Bool, ∑ v' : Cube m, bsign u.1 * bsign v₁ * chi u.2 v' =
      bsign v₁ * (bsign u.1 * ∑ v' : Cube m, chi u.2 v') := by
    intro v₁; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v' _; ring
  simp_rw [h1, ← Finset.sum_mul, sum_bsign, zero_mul]

/-- **(G2) Column balance:** `∑ u, g(u, v) = 0`. -/
lemma gadget_col_balance {m : ℕ} (v : GadgetDom m) :
    ∑ u : GadgetDom m, gadget u v = 0 := by
  simp_rw [gadget_eq]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ u₁ : Bool, ∑ u' : Cube m, bsign u₁ * bsign v.1 * chi u' v.2 =
      bsign u₁ * (bsign v.1 * ∑ u' : Cube m, chi u' v.2) := by
    intro u₁; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u' _; ring
  simp_rw [h1, ← Finset.sum_mul, sum_bsign, zero_mul]

/-- Exact row fiber cardinality: for fixed `u` and `z : Bool`, `|{v : g(u, v) = z}| = 2^m`. -/
lemma card_row_fiber {m : ℕ} (u : GadgetDom m) (z : Bool) :
    (Finset.univ.filter (fun v : GadgetDom m => gadgetBool u v = z)).card = 2 ^ m := by
  have hbij : (Finset.univ.filter (fun v : GadgetDom m => gadgetBool u v = z)).card =
      (Finset.univ : Finset (Cube m)).card := by
    apply Finset.card_bij (fun v _ => v.2)
    · intro v _; exact Finset.mem_univ v.2
    · intro v₁ hv₁ v₂ hv₂ h2
      have hv₁' : xor u.1 (xor v₁.1 (ipBool u.2 v₁.2)) = z := (Finset.mem_filter.mp hv₁).2
      have hv₂' : xor u.1 (xor v₂.1 (ipBool u.2 v₂.2)) = z := (Finset.mem_filter.mp hv₂).2
      apply Prod.ext _ h2
      rw [h2] at hv₁'
      cases hu1 : u.1 <;> cases hv11 : v₁.1 <;> cases hv21 : v₂.1 <;>
        cases hip : ipBool u.2 v₂.2 <;> simp_all
    · intro v' _
      refine ⟨(xor u.1 (xor z (ipBool u.2 v')), v'), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [gadgetBool]
      cases u.1 <;> cases z <;> cases ipBool u.2 v' <;> rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact column fiber cardinality: for fixed `v` and `z : Bool`, `|{u : g(u, v) = z}| = 2^m`. -/
lemma card_col_fiber {m : ℕ} (v : GadgetDom m) (z : Bool) :
    (Finset.univ.filter (fun u : GadgetDom m => gadgetBool u v = z)).card = 2 ^ m := by
  have hbij : (Finset.univ.filter (fun u : GadgetDom m => gadgetBool u v = z)).card =
      (Finset.univ : Finset (Cube m)).card := by
    apply Finset.card_bij (fun u _ => u.2)
    · intro u _; exact Finset.mem_univ u.2
    · intro u₁ hu₁ u₂ hu₂ h2
      have hu₁' : xor u₁.1 (xor v.1 (ipBool u₁.2 v.2)) = z := (Finset.mem_filter.mp hu₁).2
      have hu₂' : xor u₂.1 (xor v.1 (ipBool u₂.2 v.2)) = z := (Finset.mem_filter.mp hu₂).2
      apply Prod.ext _ h2
      rw [h2] at hu₁'
      cases hv1 : v.1 <;> cases hu11 : u₁.1 <;> cases hu21 : u₂.1 <;>
        cases hip : ipBool u₂.2 v.2 <;> simp_all
    · intro u' _
      refine ⟨(xor v.1 (xor z (ipBool u' v.2)), u'), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [gadgetBool]
      cases v.1 <;> cases z <;> cases ipBool u' v.2 <;> rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact `n`-coordinate row expectation: fixing `x`, `𝔼_y[M_f(x, y)] = 𝔼_z[f(z)]`. -/
lemma row_avg_liftedMatrix {n m : ℕ} (f : Cube n → ℝ) (x : Fin n → GadgetDom m) :
    (qReal m ^ n)⁻¹ * ∑ y : Fin n → GadgetDom m, liftedMatrix f x y = cubeExp f := by
  have hfiber : ∀ z : Cube n,
      (Finset.univ.filter (fun y : Fin n → GadgetDom m => liftCoord x y = z)).card =
        (2 ^ m) ^ n := by
    intro z
    have hset : Finset.univ.filter (fun y : Fin n → GadgetDom m => liftCoord x y = z) =
        Fintype.piFinset (fun i : Fin n =>
          Finset.univ.filter (fun v : GadgetDom m => gadgetBool (x i) v = z i)) := by
      ext y
      simp [Fintype.mem_piFinset, liftCoord, funext_iff]
    rw [hset, Fintype.card_piFinset]
    simp [card_row_fiber]
  unfold liftedMatrix cubeExp
  rw [← Finset.sum_fiberwise_of_maps_to (g := liftCoord x) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hinner : ∀ z : Cube n,
      ∑ y ∈ Finset.univ.filter (fun y => liftCoord x y = z), f (liftCoord x y) =
        ((2 : ℝ) ^ m) ^ n * f z := by
    intro z
    have hcongr : ∑ y ∈ Finset.univ.filter (fun y => liftCoord x y = z), f (liftCoord x y) =
        ∑ _y ∈ Finset.univ.filter (fun y => liftCoord x y = z), f z :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [hcongr, Finset.sum_const, hfiber z, nsmul_eq_mul]
    push_cast; rfl
  simp_rw [hinner, ← Finset.mul_sum]
  have hq : qReal m ^ n = (2 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n := by
    unfold qReal; rw [pow_succ', mul_pow]
  rw [hq]
  have h2m : ((2 : ℝ) ^ m) ^ n ≠ 0 := by positivity
  field_simp

/-- Exact `n`-coordinate column fiber cardinality: `|{x : g(x, y) = z}| = (q/2)^n`. -/
lemma card_col_fiber_n {n m : ℕ} (y : Fin n → GadgetDom m) (z : Cube n) :
    ((Finset.univ.filter (fun x : Fin n → GadgetDom m => liftCoord x y = z)).card : ℝ) =
      (qReal m / 2) ^ n := by
  have hset : Finset.univ.filter (fun x : Fin n → GadgetDom m => liftCoord x y = z) =
      Fintype.piFinset (fun i : Fin n =>
        Finset.univ.filter (fun u : GadgetDom m => gadgetBool u (y i) = z i)) := by
    ext x; simp [Fintype.mem_piFinset, liftCoord, funext_iff]
  rw [hset, Fintype.card_piFinset]
  simp only [card_col_fiber, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hq2 : qReal m / 2 = (2 : ℝ) ^ m := by unfold qReal; rw [pow_succ']; ring
  rw [hq2]; push_cast; rfl

/-- Exact Gram entry `(G_g G_gᵀ)(u, w) = q · bsign(u₁) bsign(w₁) · δ_{u', w'}` (Lemma 4.1). -/
lemma gadget_row_corr {m : ℕ} (u w : GadgetDom m) :
    ∑ v : GadgetDom m, gadget u v * gadget w v =
      if u.2 = w.2 then qReal m * (bsign u.1 * bsign w.1) else 0 := by
  simp_rw [gadget_eq]
  have h1 : ∀ v : GadgetDom m,
      (bsign u.1 * bsign v.1 * chi u.2 v.2) * (bsign w.1 * bsign v.1 * chi w.2 v.2) =
        (bsign u.1 * bsign w.1) * chi (cubeXor u.2 w.2) v.2 := by
    intro v
    have hv := bsign_mul_self v.1
    have hchi := chi_mul u.2 w.2 v.2
    calc
      bsign u.1 * bsign v.1 * chi u.2 v.2 * (bsign w.1 * bsign v.1 * chi w.2 v.2)
          = bsign u.1 * bsign w.1 * (bsign v.1 * bsign v.1) * (chi u.2 v.2 * chi w.2 v.2) := by ring
      _ = bsign u.1 * bsign w.1 * chi (cubeXor u.2 w.2) v.2 := by rw [hv, hchi, mul_one]
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  have h2 : ∑ _v₁ : Bool, ∑ v' : Cube m, bsign u.1 * bsign w.1 * chi (cubeXor u.2 w.2) v' =
      2 * (bsign u.1 * bsign w.1 * ∑ v' : Cube m, chi (cubeXor u.2 w.2) v') := by
    simp [Finset.mul_sum, two_mul]
  rw [h2, sum_chi]
  have hiff : cubeXor u.2 w.2 = (fun _ => false) ↔ u.2 = w.2 := by
    constructor
    · intro h0; ext i; have hi := congr_fun h0 i
      cases hu : u.2 i <;> cases hw : w.2 i <;> simp [cubeXor, hu, hw] at hi ⊢
    · intro heq; rw [heq]; exact cubeXor_self w.2
  simp only [hiff]
  split_ifs
  · unfold qReal; rw [pow_succ']; ring
  · ring

/-- **(G3) Spectral norm (Lemma 4.1):** `‖G_gᵀ x‖₂² ≤ 2 q ‖x‖₂²` for every real vector `x`
(without any nonnegativity hypothesis on `x`). -/
theorem gadget_spectral_norm {m : ℕ} (x : GadgetDom m → ℝ) :
    ∑ y : GadgetDom m, (∑ w : GadgetDom m, gadget w y * x w) ^ 2 ≤
      2 * qReal m * ∑ w : GadgetDom m, (x w) ^ 2 := by
  have hexpand :
      ∑ y : GadgetDom m, (∑ w : GadgetDom m, gadget w y * x w) ^ 2 =
        ∑ u : GadgetDom m, ∑ w : GadgetDom m,
          (∑ y : GadgetDom m, gadget u y * gadget w y) * (x u * x w) := by
    have hsq : ∀ y : GadgetDom m,
        (∑ w : GadgetDom m, gadget w y * x w) ^ 2 =
          ∑ u : GadgetDom m, ∑ w : GadgetDom m, (gadget u y * gadget w y) * (x u * x w) := by
      intro y
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_mul]
  rw [hexpand]
  simp_rw [gadget_row_corr]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (u₁ : Bool) (u' : Cube m),
      ∑ w : GadgetDom m,
          (if u' = w.2 then qReal m * (bsign u₁ * bsign w.1) else 0) * (x (u₁, u') * x w) =
        qReal m * (x (u₁, u') * (x (u₁, u') - x (!u₁, u'))) := by
    intro u₁ u'
    rw [Fintype.sum_prod_type]
    have hslice : ∀ w₁ : Bool,
        ∑ w' : Cube m,
            (if u' = w' then qReal m * (bsign u₁ * bsign w₁) else 0) *
              (x (u₁, u') * x (w₁, w')) =
          qReal m * (bsign u₁ * bsign w₁) * (x (u₁, u') * x (w₁, u')) := by
      intro w₁; simp [Finset.sum_ite_eq]
    simp_rw [hslice]
    cases u₁ <;> simp [bsign] <;> ring
  simp_rw [hinner]
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
  have hrhs : ∑ w : GadgetDom m, (x w) ^ 2 =
      ∑ u' : Cube m, ((x (true, u')) ^ 2 + (x (false, u')) ^ 2) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  rw [hrhs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u' _
  have hq : 0 ≤ qReal m := (qReal_pos m).le
  have hsq_nn : 0 ≤ (x (true, u') + x (false, u')) ^ 2 := sq_nonneg _
  simp only [Bool.not_true, Bool.not_false]
  nlinarith

section CenteredDecoupling

variable {m : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Cyclic invariance of squared Frobenius norm: `‖Xᵀ X‖_F² = ‖X Xᵀ‖_F²`. -/
lemma frobSq_transpose_mul_self_eq (X : Matrix ι κ ℝ) :
    frobSq (Xᵀ * X) = frobSq (X * Xᵀ) := by
  unfold frobSq frobInner
  rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (Xᵀ * X * (Xᵀ * X)).trace = ((Xᵀ * X * Xᵀ) * X).trace := by simp only [Matrix.mul_assoc]
    _ = (X * (Xᵀ * X * Xᵀ)).trace := Matrix.trace_mul_comm _ X
    _ = (X * Xᵀ * (X * Xᵀ)).trace := by simp only [Matrix.mul_assoc]

/-- Dual-Gram inner product identity: `‖Y_u Y_wᵀ‖_F² = ⟨Y_uᵀ Y_u, Y_wᵀ Y_w⟩_F`. -/
lemma frobSq_mul_transpose_eq_frobInner_gram (A B : Matrix ι κ ℝ) :
    frobSq (A * Bᵀ) = frobInner (Aᵀ * A) (Bᵀ * B) := by
  unfold frobSq frobInner
  rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (B * Aᵀ * (A * Bᵀ)).trace = (B * (Aᵀ * A) * Bᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Bᵀ * (B * (Aᵀ * A))).trace := Matrix.trace_mul_comm _ Bᵀ
    _ = ((Bᵀ * B) * (Aᵀ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Aᵀ * A) * (Bᵀ * B)).trace := Matrix.trace_mul_comm _ _

/-- Centered spectral decoupling for block Gram matrices (Lemma 4.6 Step 2):
for any family `Y : GadgetDom m → Matrix ι κ ℝ`, setting
`B₀((u,i),(w,j)) := q⁻¹ (Y u * (Y w)ᵀ) i j` and
`B₁(y)((u,i),(w,j)) := g(u,y) g(w,y) B₀((u,i),(w,j))`, we have
`𝔼_y[Tr(B₀ B₁(y))] ≤ (2 / q) * (𝔼_w[‖Y_w Y_wᵀ‖_F²] - ‖B₀‖_F²)`. -/
theorem centered_spectral_decoupling (Y : GadgetDom m → Matrix ι κ ℝ) :
    let q := qReal m
    let B₀ : Matrix (GadgetDom m × ι) (GadgetDom m × ι) ℝ :=
      fun p₁ p₂ => q⁻¹ * (Y p₁.1 * (Y p₂.1)ᵀ) p₁.2 p₂.2
    let B₁ : GadgetDom m → Matrix (GadgetDom m × ι) (GadgetDom m × ι) ℝ :=
      fun y p₁ p₂ => gadget p₁.1 y * gadget p₂.1 y * B₀ p₁ p₂
    q⁻¹ * ∑ y : GadgetDom m, (B₀ * B₁ y).trace ≤
      (2 / q) * (q⁻¹ * ∑ w : GadgetDom m, frobSq (Y w * (Y w)ᵀ) - frobSq B₀) := by
  intro q B₀ B₁
  have hq : 0 < q := qReal_pos m
  have hq_ne : q ≠ 0 := hq.ne'
  let Z : GadgetDom m → Matrix κ κ ℝ := fun w => (Y w)ᵀ * Y w
  let Zbar : Matrix κ κ ℝ := q⁻¹ • ∑ w : GadgetDom m, Z w
  let Zperp : GadgetDom m → Matrix κ κ ℝ := fun w => Z w - Zbar
  have hswap4 : ∀ (F : GadgetDom m → GadgetDom m → κ → κ → ℝ),
      ∑ u : GadgetDom m, ∑ w : GadgetDom m, ∑ a : κ, ∑ b : κ, F u w a b =
        ∑ a : κ, ∑ b : κ, ∑ u : GadgetDom m, ∑ w : GadgetDom m, F u w a b := by
    intro F
    have h1 : ∀ u : GadgetDom m, ∑ w : GadgetDom m, ∑ a : κ, ∑ b : κ, F u w a b =
        ∑ a : κ, ∑ b : κ, ∑ w : GadgetDom m, F u w a b := fun u => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  -- 1. `‖B₀‖_F² = ‖Zbar‖_F²`.
  have hB0_sq : frobSq B₀ = frobSq Zbar := by
    rw [frobSq_eq_sum]
    calc
      ∑ p₁ : GadgetDom m × ι, ∑ p₂ : GadgetDom m × ι, (B₀ p₁ p₂) ^ 2
          = ∑ u : GadgetDom m, ∑ w : GadgetDom m,
              q⁻¹ ^ 2 * ∑ i : ι, ∑ j : ι, ((Y u * (Y w)ᵀ) i j) ^ 2 := by
            rw [Fintype.sum_prod_type (f := fun p₁ : GadgetDom m × ι =>
              ∑ p₂ : GadgetDom m × ι, (B₀ p₁ p₂) ^ 2)]
            have hinner : ∀ u : GadgetDom m, ∀ i : ι,
                ∑ p₂ : GadgetDom m × ι, (B₀ (u, i) p₂) ^ 2 =
                  ∑ w : GadgetDom m, ∑ j : ι, (B₀ (u, i) (w, j)) ^ 2 :=
              fun u i => Fintype.sum_prod_type _
            simp_rw [hinner]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro w _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            simp only [B₀]; ring
      _ = q⁻¹ ^ 2 * ∑ u : GadgetDom m, ∑ w : GadgetDom m, frobInner (Z u) (Z w) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _
            rw [← frobSq_eq_sum, frobSq_mul_transpose_eq_frobInner_gram]
      _ = frobSq Zbar := by
            rw [frobSq_eq_sum]
            have hsw : ∑ u : GadgetDom m, ∑ w : GadgetDom m, frobInner (Z u) (Z w) =
                ∑ a : κ, ∑ b : κ, ∑ u : GadgetDom m, ∑ w : GadgetDom m, Z u a b * Z w a b := by
              have hinner : ∀ u w : GadgetDom m,
                  frobInner (Z u) (Z w) = ∑ a : κ, ∑ b : κ, Z u a b * Z w a b :=
                fun u w => frobInner_eq_sum (Z u) (Z w)
              simp_rw [hinner]
              exact hswap4 (fun u w a b => Z u a b * Z w a b)
            rw [hsw, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            simp only [Zbar, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
            rw [mul_pow]
            congr 1
            rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
  -- 2. Variance identity `𝔼_w[‖Zperp_w‖_F²] = 𝔼_w[‖Y_w Y_wᵀ‖_F²] - ‖B₀‖_F²`.
  have hvar : q⁻¹ * ∑ w : GadgetDom m, frobSq (Zperp w) =
      q⁻¹ * ∑ w : GadgetDom m, frobSq (Y w * (Y w)ᵀ) - frobSq B₀ := by
    rw [hB0_sq]
    have hZ_eq : ∀ w : GadgetDom m, frobSq (Y w * (Y w)ᵀ) = frobSq (Z w) := fun w =>
      (frobSq_transpose_mul_self_eq (Y w)).symm
    simp_rw [hZ_eq, frobSq_eq_sum, Zperp, Matrix.sub_apply]
    have hswap : ∀ F : GadgetDom m → κ → κ → ℝ,
        q⁻¹ * ∑ w : GadgetDom m, ∑ a : κ, ∑ b : κ, F w a b =
          ∑ a : κ, ∑ b : κ, (q⁻¹ * ∑ w : GadgetDom m, F w a b) := by
      intro F
      rw [Finset.sum_comm]
      have h2 : ∑ a : κ, ∑ w : GadgetDom m, ∑ b : κ, F w a b =
          ∑ a : κ, ∑ b : κ, ∑ w : GadgetDom m, F w a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [hswap, hswap, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    have hmean : ∑ w : GadgetDom m, Z w a b = q * Zbar a b := by
      simp only [Zbar, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      field_simp
    have hcard : (∑ _w : GadgetDom m, (Zbar a b) ^ 2) = q * (Zbar a b) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_gadgetDom]
    have hexp : ∑ w : GadgetDom m, (Z w a b - Zbar a b) ^ 2 =
        (∑ w : GadgetDom m, (Z w a b) ^ 2) - 2 * Zbar a b * (∑ w : GadgetDom m, Z w a b) +
          ∑ _w : GadgetDom m, (Zbar a b) ^ 2 := by
      calc
        ∑ w : GadgetDom m, (Z w a b - Zbar a b) ^ 2
            = ∑ w : GadgetDom m, ((Z w a b) ^ 2 - 2 * Zbar a b * Z w a b + (Zbar a b) ^ 2) := by
              apply Finset.sum_congr rfl; intro w _; ring
        _ = (∑ w : GadgetDom m, (Z w a b) ^ 2) -
              (∑ w : GadgetDom m, 2 * Zbar a b * Z w a b) +
              ∑ _w : GadgetDom m, (Zbar a b) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum]
    rw [hexp, hmean, hcard]
    field_simp; ring
  -- 3. `Tr(B₀ B₁(y)) = q⁻² * ∑_{a,b} (∑_w g(w, y) Zperp w a b)²`.
  have htr : ∀ y : GadgetDom m,
      (B₀ * B₁ y).trace =
        q⁻¹ ^ 2 * ∑ a : κ, ∑ b : κ, (∑ w : GadgetDom m, gadget w y * Zperp w a b) ^ 2 := by
    intro y
    have hB0_symm : ∀ p₁ p₂, B₀ p₂ p₁ = B₀ p₁ p₂ := by
      intro p₁ p₂
      simp only [B₀]
      congr 1
      have := congr_fun (congr_fun (Matrix.transpose_mul (Y p₁.1) (Y p₂.1)ᵀ) p₂.2) p₁.2
      simpa [Matrix.transpose_transpose] using this.symm
    have h1 : (B₀ * B₁ y).trace =
        ∑ p₁ : GadgetDom m × ι, ∑ p₂ : GadgetDom m × ι,
          gadget p₁.1 y * gadget p₂.1 y * (B₀ p₁ p₂) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro p₁ _
      apply Finset.sum_congr rfl; intro p₂ _
      simp only [B₁, hB0_symm p₁ p₂]; ring
    rw [h1]
    calc
      ∑ p₁ : GadgetDom m × ι, ∑ p₂ : GadgetDom m × ι,
          gadget p₁.1 y * gadget p₂.1 y * (B₀ p₁ p₂) ^ 2
          = q⁻¹ ^ 2 * ∑ u : GadgetDom m, ∑ w : GadgetDom m,
              gadget u y * gadget w y * frobInner (Z u) (Z w) := by
            rw [Fintype.sum_prod_type (f := fun p₁ : GadgetDom m × ι =>
              ∑ p₂ : GadgetDom m × ι, gadget p₁.1 y * gadget p₂.1 y * (B₀ p₁ p₂) ^ 2)]
            have hinner : ∀ u : GadgetDom m, ∀ i : ι,
                ∑ p₂ : GadgetDom m × ι, gadget u y * gadget p₂.1 y * (B₀ (u, i) p₂) ^ 2 =
                  ∑ w : GadgetDom m, ∑ j : ι, gadget u y * gadget w y * (B₀ (u, i) (w, j)) ^ 2 :=
              fun u i => Fintype.sum_prod_type _
            simp_rw [hinner]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _
            rw [← frobSq_mul_transpose_eq_frobInner_gram, frobSq_eq_sum]
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            simp only [B₀]; ring
      _ = q⁻¹ ^ 2 * ∑ a : κ, ∑ b : κ, (∑ w : GadgetDom m, gadget w y * Z w a b) ^ 2 := by
            congr 1
            have hsw : ∑ u : GadgetDom m, ∑ w : GadgetDom m,
                  gadget u y * gadget w y * frobInner (Z u) (Z w) =
                ∑ a : κ, ∑ b : κ, ∑ u : GadgetDom m, ∑ w : GadgetDom m,
                  gadget u y * gadget w y * (Z u a b * Z w a b) := by
              have hinner : ∀ u w : GadgetDom m,
                  gadget u y * gadget w y * frobInner (Z u) (Z w) =
                    ∑ a : κ, ∑ b : κ, gadget u y * gadget w y * (Z u a b * Z w a b) := by
                intro u w
                rw [frobInner_eq_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
              simp_rw [hinner]
              exact hswap4 (fun u w a b => gadget u y * gadget w y * (Z u a b * Z w a b))
            rw [hsw]
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w _; ring
      _ = q⁻¹ ^ 2 * ∑ a : κ, ∑ b : κ, (∑ w : GadgetDom m, gadget w y * Zperp w a b) ^ 2 := by
            congr 1
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            congr 1
            have hcol : ∑ w : GadgetDom m, gadget w y * Zbar a b = 0 := by
              rw [← Finset.sum_mul, gadget_col_balance y, zero_mul]
            have hdiff : ∑ w : GadgetDom m, gadget w y * Zperp w a b =
                (∑ w : GadgetDom m, gadget w y * Z w a b) -
                  ∑ w : GadgetDom m, gadget w y * Zbar a b := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro w _
              simp only [Zperp, Matrix.sub_apply]; ring
            linarith
  -- 4. Average over `y` using `(G3)` entrywise.
  rw [← hvar]
  simp_rw [htr, ← Finset.mul_sum]
  have hsum_y :
      ∑ y : GadgetDom m, ∑ a : κ, ∑ b : κ, (∑ w : GadgetDom m, gadget w y * Zperp w a b) ^ 2 ≤
        2 * q * ∑ w : GadgetDom m, frobSq (Zperp w) := by
    rw [Finset.sum_comm]
    trans (∑ a : κ, ∑ b : κ, ∑ y : GadgetDom m,
        (∑ w : GadgetDom m, gadget w y * Zperp w a b) ^ 2)
    · apply le_of_eq
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    · calc
        ∑ a : κ, ∑ b : κ, ∑ y : GadgetDom m,
            (∑ w : GadgetDom m, gadget w y * Zperp w a b) ^ 2
            ≤ ∑ a : κ, ∑ b : κ, (2 * q * ∑ w : GadgetDom m, (Zperp w a b) ^ 2) := by
              apply Finset.sum_le_sum; intro a _
              apply Finset.sum_le_sum; intro b _
              exact gadget_spectral_norm (fun w => Zperp w a b)
        _ = 2 * q * ∑ w : GadgetDom m, frobSq (Zperp w) := by
              simp_rw [← Finset.mul_sum, frobSq_eq_sum]
              congr 1
              trans (∑ a : κ, ∑ w : GadgetDom m, ∑ b : κ, (Zperp w a b) ^ 2)
              · apply Finset.sum_congr rfl; intro a _
                exact Finset.sum_comm
              · exact Finset.sum_comm
  have hcoef_nn : 0 ≤ q⁻¹ * q⁻¹ ^ 2 := by positivity
  calc
    q⁻¹ * (q⁻¹ ^ 2 * ∑ y : GadgetDom m, ∑ a : κ, ∑ b : κ,
        (∑ w : GadgetDom m, gadget w y * Zperp w a b) ^ 2)
        = (q⁻¹ * q⁻¹ ^ 2) * ∑ y : GadgetDom m, ∑ a : κ, ∑ b : κ,
            (∑ w : GadgetDom m, gadget w y * Zperp w a b) ^ 2 := by ring
    _ ≤ (q⁻¹ * q⁻¹ ^ 2) * (2 * q * ∑ w : GadgetDom m, frobSq (Zperp w)) :=
          mul_le_mul_of_nonneg_left hsum_y hcoef_nn
    _ = (2 / q) * (q⁻¹ * ∑ w : GadgetDom m, frobSq (Zperp w)) := by
          field_simp

end CenteredDecoupling

end ExponentialPsdRankLifting
