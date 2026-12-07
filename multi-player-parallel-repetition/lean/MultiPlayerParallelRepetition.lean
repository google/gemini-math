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

public import MultiPlayerParallelRepetition.FinSum
public import MultiPlayerParallelRepetition.KSystem
public import MultiPlayerParallelRepetition.Closure
public import MultiPlayerParallelRepetition.Sync
public import MultiPlayerParallelRepetition.Game
public import MultiPlayerParallelRepetition.SanityCheck

/-
  MultiPlayerParallelRepetition
  Top-level Lean 4 entry point for the weakly Sidorenko formalization of exponential parallel
  repetition for all `k`-player nonlocal games (pure `Init`, zero Mathlib dependencies):
    - Lemma 2.3: `coord_hitting`, `coord_hitting_contra`
    - Lemma 3.1: `weaklySidorenko_of_injective`, `weaklySidorenko_prod`,
                 `weaklySidorenko_pow`, `weaklySidorenko_star`
    - Lemma 4.1: `exists_syncWitness`, `exists_syncWitness_uniform`
    - Proposition 5.1: `Game.parallel_repetition_muMin`
    - Theorem 1.2: `parallel_repetition_muMin_free`, `parallel_repetition_muMin_free_N`
    - Conjecture 1.1: `exponential_parallel_repetition`
    - Non-vacuity sanity checks on 2-player CHSH, 3-player Mermin-GHZ, and 4-player Mermin-GHZ
-/

@[expose] public section

-- Kernel axiom audit: verify zero `sorryAx` and only standard Lean 4 axioms
-- (`propext`, `Classical.choice`, `Quot.sound`).
#print axioms MultiPlayerParallelRepetition.coord_hitting_of_witness
#print axioms MultiPlayerParallelRepetition.coord_hitting
#print axioms MultiPlayerParallelRepetition.weaklySidorenko_of_injective
#print axioms MultiPlayerParallelRepetition.weaklySidorenko_prod
#print axioms MultiPlayerParallelRepetition.weaklySidorenko_pow
#print axioms MultiPlayerParallelRepetition.weaklySidorenko_star
#print axioms MultiPlayerParallelRepetition.exists_syncWitness
#print axioms MultiPlayerParallelRepetition.exists_syncWitness_uniform
#print axioms MultiPlayerParallelRepetition.syncIter_zero
#print axioms MultiPlayerParallelRepetition.syncIter_one_poly_d
#print axioms MultiPlayerParallelRepetition.syncBound_le_tower2
#print axioms MultiPlayerParallelRepetition.Game.sharedRandWinProb_le_val
#print axioms MultiPlayerParallelRepetition.Game.parallel_repetition_muMin_exact
#print axioms MultiPlayerParallelRepetition.Game.parallel_repetition_muMin
#print axioms MultiPlayerParallelRepetition.pruningRate_inv_le_tower2
#print axioms MultiPlayerParallelRepetition.parallel_repetition_muMin_free
#print axioms MultiPlayerParallelRepetition.parallel_repetition_muMin_free_N
#print axioms MultiPlayerParallelRepetition.exponential_parallel_repetition
#print axioms MultiPlayerParallelRepetition.chsh2_parallel_repetition
#print axioms MultiPlayerParallelRepetition.ghz3_parallel_repetition
#print axioms MultiPlayerParallelRepetition.ghz4_parallel_repetition
