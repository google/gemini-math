# `MultiPlayerParallelRepetition`: Weakly Sidorenko Lean 4 Formalization of $k$-Player Parallel Repetition

This directory contains a standalone, zero-dependency (pure Lean 4 `Init`)
formalization of the **weakly Sidorenko** proof of unconditional exponential
parallel repetition for all $k$-player nonlocal games, corresponding to
Sections 1–5 of the revised paper.

## Proof Architecture & Paper Correspondence

| Module | Paper Section | Key Definitions & Theorems |
| :--- | :--- | :--- |
| [`MultiPlayerParallelRepetition/FinSum.lean`](MultiPlayerParallelRepetition/FinSum.lean) | Preliminaries | Constructive `FinEnum`, `Equiv`, finite rational sums/products (`fsum`, `finProd`), fiberwise summation (`fsum_fiberwise`), weighted Cauchy–Schwarz (`fsum_mul_sq_le`, `fsum_div_sq_le`), Bernoulli root extraction (`rat_bernoulli`, `exp_bound_of_root_bound_general`), geometric decay (`geom_decay_tendsto_zero`). |
| [`MultiPlayerParallelRepetition/KSystem.lean`](MultiPlayerParallelRepetition/KSystem.lean) | Section 2 | `KSystem k`, local maps (`IsLocal`, `Hom`), canonical coordinate representatives (`KSystem.coordRep`), full-support distributions (`IsProbDist`, `tensorDist`), `WeaklySidorenko`, and **Lemma 2.3 (Coordinate Hitting)**: witness-level form `coord_hitting_of_witness` (`γ = ν(q)/w`), `coord_hitting`, and `coord_hitting_contra`. |
| [`MultiPlayerParallelRepetition/Closure.lean`](MultiPlayerParallelRepetition/Closure.lean) | Section 3 (Lemma 3.1) | Invariance under isomorphism (`weaklySidorenko_of_equiv`), **(1) Injective base case** (`weaklySidorenko_of_injective`), **(2) Products & powers via currying** (`KSystem.prod`, `KSystem.pow`, `weaklySidorenko_prod`, `weaklySidorenko_pow`), and **(3) Single-player star gluing via iterated Cauchy–Schwarz** (`KSystem.star`, `weaklySidorenko_star`). |
| [`MultiPlayerParallelRepetition/Sync.lean`](MultiPlayerParallelRepetition/Sync.lean) | Sections 4 & 5.1 (Lemma 4.1) | Answer product `answerKSystem`, coordinate splitting (`KSystem.splitCoord`), shared-pair measure (`sharedPairCount ≤ k * (|S| / 2)`), `ceilLog2` (`⌈log₂ d⌉`), computable parameter recursion (`syncStep` with `L = w · |H|^p · ⌈log₂ d⌉ + 1`, `syncIter`, `syncBoundW`, `syncBoundP`), **Lemma 4.1** (`exists_syncWitness`, `exists_syncWitness_uniform`), and **Section 5.1 quantitative bounds**: exact `M = 0` (`syncIter_zero`), `M = 1` polynomial-in-`d` bound (`syncIter_one_poly_d`), and exponential-tower bound (`tower2`, `syncIter_le_tower2`, `syncBound_le_tower2`, height `2M + 2 ≤ km + 2`). |
| [`MultiPlayerParallelRepetition/Game.lean`](MultiPlayerParallelRepetition/Game.lean) | Section 5 (Prop. 5.1, Thm. 1.2) | Finite `k`-player games (`Game k`), `Game.val`, Yao's principle (`sharedRandWinProb_le_val`), `Game.tensorPow`, support system (`supportKSystem`), **Proposition 5.1** in both exact game-specific (`Game.parallel_repetition_muMin_exact`) and uniform (`Game.parallel_repetition_muMin`) forms, **Theorem 1.2** via binomial heavy-atom pruning (`parallel_repetition_muMin_free`, `parallel_repetition_muMin_free_N`), tower-height bound on `1 / pruningRate` (`pruningRate_inv_le_tower2`, height `2M + 3 ≤ km + 3`), and **Conjecture 1.1** (`exponential_parallel_repetition`). |
| [`MultiPlayerParallelRepetition/SanityCheck.lean`](MultiPlayerParallelRepetition/SanityCheck.lean) | Non-vacuity checks | Concrete instantiations of `parallel_repetition_muMin_free` on 2-player CHSH (`chsh2_parallel_repetition`), 3-player Mermin–GHZ (`ghz3_parallel_repetition`), and 4-player Mermin–GHZ (`ghz4_parallel_repetition`). |
| [`MultiPlayerParallelRepetition.lean`](MultiPlayerParallelRepetition.lean) | Top-level & audit | Re-exports all modules and runs `#print axioms` on all main theorems (verifying only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` and zero `sorryAx`). |

## Scope & Differences from the Paper

1.  **Rational distributions (`Rat`)**: Question distributions `μ` and
    witnessing distributions `ν` are `Rat`-valued (pure Lean 4 `Init`, without
    Mathlib's `Real`). Extending Theorem 1.2 to arbitrary real distributions
    with the same constant follows outside Lean by density of rationals and
    continuity of `val(G^{⊗n})` in `μ`.
2.  **Geometric form `(1 - c)^n` in place of `exp(-cn)`**: All decay bounds are
    proved in exact rational geometric form `val(G^{⊗n}) ≤ (1 - c)^n` with
    `0 < c ≤ 1`, which implies `exp(-cn)` via `1 - x ≤ e^{-x}`.
3.  **Binary ceiling logarithm in `L`**: Because Lean `Init` has no real `ln`,
    Lemma 4.1 sets `L = w' · |H'|^{p'} · ⌈log₂ d⌉ + 1` instead of
    `⌊w' · |H'|^{p'} · ln d⌋ + 1`. This matches the paper's recursion up to the
    constant `1 / ln 2` and preserves all Section 5.1 asymptotic bounds: `M = 0`
    is `d`-independent (`syncIter_zero`), `M = 1` is polynomial in `d`
    (`syncIter_one_poly_d`), and the general bound is an exponential tower of
    height `2M + 3 ≤ km + 3` (`pruningRate_inv_le_tower2`).
4.  **Section 6 not formalized**: The $k \ge 4$ question-size lower bound
    (Theorem 6.1 / Corollary 6.2) is outside the scope of this package.

## Building and Verifying

```bash
lake build
```

All Lean files are compiled with `warningAsError = true`
(`-DwarningAsError=true`) and zero external dependencies beyond Lean 4's core
`Init`.
