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
public import ExponentialPsdRankLifting.Helstrom
public import ExponentialPsdRankLifting.Gadget
public import ExponentialPsdRankLifting.Normalization
public import ExponentialPsdRankLifting.Decomposition
public import ExponentialPsdRankLifting.ConeSeparation
public import ExponentialPsdRankLifting.MainTheorem

/-!
# ExponentialPsdRankLifting (v2 — Simplified Proof)

Top-level Lean 4 entry point matching the simplified proof of **Theorem 1.2** in
Sections 3–4 of `paper/main.tex`:
- plain spectral norm `(G3)` (`gadget_spectral_norm`) and centered spectral decoupling
  (`centered_spectral_decoupling`),
- isotropic normalization (`isotropic_normalization`, Lemma 4.2),
- two-matrix Helstrom Frobenius inequality (`helstrom_frobenius`, Lemma 4.7),
- unshifted, strictly non-expanding decomposition (`one_coord_split`, Lemma 4.6;
  `n_coord_decomp`, `n_coord_decomp_normalized`, Proposition 4.4) with fixed `λ = √(q/2)`,
- SoS cone separation (`sos_separation`, Lemma 4.5),
- direct Frobenius tail bound (`branch_tail_bound`), ratio bound (`lifting_ratio_bound`),
  and the Main Lifting Theorem (`main_lifting_theorem_exp`, `main_lifting_theorem`,
  `theorem_1_2`).

Kernel axiom audit below verifies zero `sorryAx` and only standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

#print axioms ExponentialPsdRankLifting.gadget_row_balance
#print axioms ExponentialPsdRankLifting.gadget_col_balance
#print axioms ExponentialPsdRankLifting.gadget_spectral_norm
#print axioms ExponentialPsdRankLifting.centered_spectral_decoupling
#print axioms ExponentialPsdRankLifting.isotropic_normalization
#print axioms ExponentialPsdRankLifting.helstrom_frobenius
#print axioms ExponentialPsdRankLifting.one_coord_split
#print axioms ExponentialPsdRankLifting.n_coord_decomp
#print axioms ExponentialPsdRankLifting.n_coord_decomp_normalized
#print axioms ExponentialPsdRankLifting.sos_separation
#print axioms ExponentialPsdRankLifting.binomial_prefix_bound
#print axioms ExponentialPsdRankLifting.monomCount_2d_sub_2_le
#print axioms ExponentialPsdRankLifting.binomial_tail_bound
#print axioms ExponentialPsdRankLifting.branch_tail_bound
#print axioms ExponentialPsdRankLifting.lifting_ratio_bound
#print axioms ExponentialPsdRankLifting.main_lifting_theorem_exp
#print axioms ExponentialPsdRankLifting.main_lifting_theorem
#print axioms ExponentialPsdRankLifting.theorem_1_2

-- Concrete sanity check: gadget truth table for b = 2 (m = 1).
example : ExponentialPsdRankLifting.gadgetBool (m := 1) (false, fun _ => false) (false, fun _ => false) = false := rfl
example : ExponentialPsdRankLifting.gadgetBool (m := 1) (true, fun _ => false) (false, fun _ => false) = true := rfl
example : ExponentialPsdRankLifting.gadgetBool (m := 1) (false, fun _ => true) (false, fun _ => true) = true := rfl
example : ExponentialPsdRankLifting.gadgetBool (m := 1) (true, fun _ => true) (false, fun _ => true) = false := rfl
