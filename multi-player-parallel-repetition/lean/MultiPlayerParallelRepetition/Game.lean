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

public import MultiPlayerParallelRepetition.Sync

/-
  MultiPlayerParallelRepetition.Game
  Section 5 of the paper:
    - General finite `k`-player games (`Game k`), strategies, exact rational value (`Game.val`),
      shared-randomness convexity (`sharedRandWinProb_le_val`), support (`Game.support`),
      minimum atom (`Game.muMin`), and `n`-fold parallel repetition (`Game.tensorPow`)
    - Support k-system (`Game.supportKSystem`)
    - Proposition 5.1 (`parallel_repetition_muMin`): `μ_min`-dependent exponential decay via
      Lemma 2.3 (`coord_hitting_contra`) and Lemma 4.1 (`exists_syncWitness_uniform`)
    - Theorem 1.2 (`parallel_repetition_muMin_free` and `parallel_repetition_muMin_free_N`):
      `μ_min`-free exponential decay with linear dependence on `ε = 1 - val(G)` via binomial
      heavy-atom pruning, plus Conjecture 1.1 (`exponential_parallel_repetition`)
-/

@[expose] public section

namespace MultiPlayerParallelRepetition

/-! ### Part 1: Finite `k`-player nonlocal games and parallel repetition -/

/-- A finite `k`-player game `G = (Q_1,...,Q_k, A_1,...,A_k, μ, V)`. -/
structure Game (k : Nat) where
  Q : Fin k → Type
  decEqQ : ∀ j, DecidableEq (Q j)
  finQ : ∀ j, FinEnum (Q j)
  inhQ : ∀ j, Inhabited (Q j)
  A : Fin k → Type
  decEqA : ∀ j, DecidableEq (A j)
  finA : ∀ j, FinEnum (A j)
  inhA : ∀ j, Inhabited (A j)
  μ : ((j : Fin k) → Q j) → Rat
  μ_nonneg : ∀ x, 0 ≤ μ x
  μ_sum : fsum (FinEnum.finPi finQ) μ = 1
  V : ((j : Fin k) → Q j) → ((j : Fin k) → A j) → Bool

namespace Game

/-- Deterministic strategy for `G`: player `j` maps `G.Q j → G.A j`. -/
abbrev Strategy {k : Nat} (G : Game k) : Type := (j : Fin k) → G.Q j → G.A j

def defaultStrategy {k : Nat} (G : Game k) : G.Strategy :=
  fun j _ => (G.inhA j).default

def strategyFinEnum {k : Nat} (G : Game k) : FinEnum G.Strategy :=
  FinEnum.finPi (fun j => @FinEnum.arrow (G.Q j) (G.A j) (G.decEqQ j) (G.finQ j) (G.finA j))

/-- Winning probability of a deterministic strategy `s` in `G`. -/
def winProb {k : Nat} (G : Game k) (s : G.Strategy) : Rat :=
  fsum (FinEnum.finPi G.finQ) (fun e =>
    if G.V e (fun j => s j (e j)) = true then G.μ e else 0)

theorem winProb_nonneg {k : Nat} (G : Game k) (s : G.Strategy) : 0 ≤ G.winProb s := by
  apply fsum_nonneg
  intro e
  split
  · exact G.μ_nonneg e
  · exact Rat.le_refl

theorem winProb_le_one {k : Nat} (G : Game k) (s : G.Strategy) : G.winProb s ≤ 1 := by
  rw [← G.μ_sum]
  apply fsum_le_fsum
  intro e
  split
  · exact Rat.le_refl
  · exact G.μ_nonneg e

/-- Classical value `val(G)` = maximum winning probability over all deterministic strategies. -/
def val {k : Nat} (G : Game k) : Rat :=
  maxListRat (G.winProb G.defaultStrategy) (G.strategyFinEnum.elems.map G.winProb)

theorem winProb_le_val {k : Nat} (G : Game k) (s : G.Strategy) : G.winProb s ≤ G.val := by
  apply le_maxListRat_of_mem
  apply List.mem_cons_of_mem
  rw [List.mem_map]
  exact ⟨s, G.strategyFinEnum.complete s, rfl⟩

theorem exists_opt_strategy {k : Nat} (G : Game k) : ∃ s : G.Strategy, G.val = G.winProb s := by
  have hm := maxListRat_mem (G.winProb G.defaultStrategy) (G.strategyFinEnum.elems.map G.winProb)
  rcases List.mem_cons.mp hm with h0 | hmap
  · exact ⟨G.defaultStrategy, h0⟩
  · rw [List.mem_map] at hmap
    rcases hmap with ⟨s, _, hs⟩
    exact ⟨s, hs.symm⟩

theorem val_le_iff {k : Nat} (G : Game k) (B : Rat) :
    G.val ≤ B ↔ ∀ s : G.Strategy, G.winProb s ≤ B := by
  constructor
  · intro h s
    exact Rat.le_trans (G.winProb_le_val s) h
  · intro hall
    apply maxListRat_le_iff.mpr
    intro z hz
    rcases List.mem_cons.mp hz with heq | hmap
    · subst z; exact hall G.defaultStrategy
    · rw [List.mem_map] at hmap
      rcases hmap with ⟨s, _, rfl⟩
      exact hall s

theorem val_nonneg {k : Nat} (G : Game k) : 0 ≤ G.val :=
  Rat.le_trans (G.winProb_nonneg G.defaultStrategy) (G.winProb_le_val G.defaultStrategy)

theorem val_le_one {k : Nat} (G : Game k) : G.val ≤ 1 :=
  (G.val_le_iff 1).mpr G.winProb_le_one

/-- Winning probability of a shared-randomness classical strategy `(hΩ, w, s)` in `G`. -/
def sharedRandWinProb {k : Nat} (G : Game k) {Ω : Type} (hΩ : FinEnum Ω)
    (w : Ω → Rat) (s : Ω → G.Strategy) : Rat :=
  fsum hΩ (fun ω => w ω * G.winProb (s ω))

/-- Convexity (Yao's principle): shared randomness cannot exceed the deterministic value `G.val`. -/
theorem sharedRandWinProb_le_val {k : Nat} (G : Game k) {Ω : Type} (hΩ : FinEnum Ω)
    (w : Ω → Rat) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : fsum hΩ w = 1)
    (s : Ω → G.Strategy) :
    G.sharedRandWinProb hΩ w s ≤ G.val := by
  calc
    fsum hΩ (fun ω => w ω * G.winProb (s ω))
      ≤ fsum hΩ (fun ω => w ω * G.val) := by
        apply fsum_le_fsum hΩ
        intro ω
        have hdiff : 0 ≤ w ω * (G.val - G.winProb (s ω)) :=
          Rat.mul_nonneg (hw_nn ω) (by have := G.winProb_le_val (s ω); grind)
        grind
    _ = fsum hΩ w * G.val := fsum_mul_right hΩ w G.val
    _ = G.val := by rw [hw_sum]; grind

/-- Support `S_μ = {e : μ(e) > 0}` of `G.μ`. -/
def support {k : Nat} (G : Game k) : List ((j : Fin k) → G.Q j) :=
  (FinEnum.finPi G.finQ).elems.filter (fun e => decide (0 < G.μ e))

theorem mem_support_iff {k : Nat} (G : Game k) (e : (j : Fin k) → G.Q j) :
    e ∈ G.support ↔ 0 < G.μ e := by
  simp only [support, List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2,
    fun h => ⟨(FinEnum.finPi G.finQ).complete e, decide_eq_true h⟩⟩

theorem support_nodup {k : Nat} (G : Game k) : G.support.Nodup :=
  (FinEnum.finPi G.finQ).nodup.filter _

theorem support_nonempty {k : Nat} (G : Game k) : G.support ≠ [] := by
  intro hemp
  have hall0 : ∀ e : (j : Fin k) → G.Q j, G.μ e = 0 := by
    intro e
    have hnot : e ∉ G.support := by rw [hemp]; exact List.not_mem_nil
    have hle : ¬ (0 < G.μ e) := fun hp => hnot ((G.mem_support_iff e).mpr hp)
    have hnn := G.μ_nonneg e
    grind
  have h0 : fsum (FinEnum.finPi G.finQ) G.μ = 0 := by
    rw [fsum_congr _ hall0, fsum_zero]
  have h1 := G.μ_sum
  grind

theorem support_length_bounds {k : Nat} (G : Game k) :
    1 ≤ G.support.length ∧
    G.support.length ≤ FinEnum.finProdNat (fun j => (G.finQ j).elems.length) := by
  constructor
  · cases h : G.support with
    | nil => exact absurd h G.support_nonempty
    | cons _ _ => simp
  · rw [← FinEnum.finPi_length G.finQ]
    letI : DecidableEq ((j : Fin k) → G.Q j) := decEqDepFinPi G.decEqQ
    exact ListHelpers.length_le_of_nodup_subset G.support_nodup
      (fun e _ => (FinEnum.finPi G.finQ).complete e)

/-- Maximum answer alphabet size `d = max(1, max_{j ∈ [k]} |A_j|)`. -/
def maxAnswerCard {k : Nat} (G : Game k) : Nat :=
  maxCard G.A G.finA

theorem one_le_maxAnswerCard {k : Nat} (G : Game k) : 1 ≤ G.maxAnswerCard :=
  one_le_maxCard G.A G.finA

/-- Minimum non-zero atom probability `μ_min = min_{e ∈ supp(μ)} μ(e)`. -/
def muMin {k : Nat} (G : Game k) : Rat :=
  match h : G.support with
  | [] => absurd h G.support_nonempty
  | a :: t => minListRat (G.μ a) (t.map G.μ)

theorem muMin_le_of_mem_support {k : Nat} (G : Game k) {e : (j : Fin k) → G.Q j}
    (he : e ∈ G.support) : G.muMin ≤ G.μ e := by
  unfold muMin
  split
  · next h => exact absurd h G.support_nonempty
  · next a t h =>
    rw [h] at he
    apply minListRat_le_of_mem
    rcases List.mem_cons.mp he with rfl | het
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      rw [List.mem_map]
      exact ⟨e, het, rfl⟩

theorem muMin_mem_support {k : Nat} (G : Game k) :
    ∃ e ∈ G.support, G.muMin = G.μ e := by
  unfold muMin
  split
  · next h => exact absurd h G.support_nonempty
  · next a t h =>
    have hm := minListRat_mem (G.μ a) (t.map G.μ)
    rcases List.mem_cons.mp hm with heq | hmap
    · exact ⟨a, h ▸ List.mem_cons_self, heq⟩
    · rw [List.mem_map] at hmap
      rcases hmap with ⟨e, het, hμe⟩
      exact ⟨e, h ▸ List.mem_cons_of_mem a het, hμe.symm⟩

theorem muMin_pos {k : Nat} (G : Game k) : 0 < G.muMin := by
  rcases G.muMin_mem_support with ⟨e, he, heq⟩
  rw [heq]
  exact (G.mem_support_iff e).mp he

theorem muMin_le_one {k : Nat} (G : Game k) : G.muMin ≤ 1 := by
  rcases G.muMin_mem_support with ⟨e, _, heq⟩
  rw [heq, ← G.μ_sum]
  exact le_fsum_of_nonneg (FinEnum.finPi G.finQ) e G.μ_nonneg

/-- The `n`-fold parallel repetition `G^{⊗n}` of a `k`-player game `G`. -/
def tensorPow {k : Nat} (G : Game k) (n : Nat) : Game k where
  Q j := Fin n → G.Q j
  decEqQ j := decEqFinArrow (G.decEqQ j)
  finQ j := FinEnum.finPi (fun _ : Fin n => G.finQ j)
  inhQ j := ⟨fun _ => (G.inhQ j).default⟩
  A j := Fin n → G.A j
  decEqA j := decEqFinArrow (G.decEqA j)
  finA j := FinEnum.finPi (fun _ : Fin n => G.finA j)
  inhA j := ⟨fun _ => (G.inhA j).default⟩
  μ E := finProd (fun i : Fin n => G.μ (fun j => E j i))
  μ_nonneg E := finProd_nonneg (fun i => G.μ_nonneg (fun j => E j i))
  μ_sum := by
    let flipEquiv : Equiv (Fin n → ((j : Fin k) → G.Q j)) ((j : Fin k) → (Fin n → G.Q j)) :=
      { toFun := fun x j i => x i j
        invFun := fun E i j => E j i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    letI : DecidableEq ((j : Fin k) → (Fin n → G.Q j)) :=
      decEqDepFinPi (fun j => decEqFinArrow (G.decEqQ j))
    rw [← fsum_equiv flipEquiv
          (FinEnum.finPi (fun _ : Fin n => FinEnum.finPi G.finQ))
          (FinEnum.finPi (fun j => FinEnum.finPi (fun _ : Fin n => G.finQ j)))]
    have hprod := fsum_finPi_prod (fun _ : Fin n => FinEnum.finPi G.finQ) (fun _ e => G.μ e)
    change fsum (FinEnum.finPi (fun _ : Fin n => FinEnum.finPi G.finQ))
        (fun x => finProd (fun i => G.μ (x i))) = 1
    rw [hprod, finProd_const, G.μ_sum, rat_one_pow]
  V E ans := (List.ofFn (fun i : Fin n => i)).all (fun i => G.V (fun j => E j i) (fun j => ans j i))

/-- Rewriting `(G.tensorPow n).winProb S_n` as a sum over `Fin n → ((j : Fin k) → G.Q j)`. -/
theorem tensorPow_winProb_eq_vec {k : Nat} (G : Game k) (n : Nat)
    (S_n : (G.tensorPow n).Strategy) :
    (G.tensorPow n).winProb S_n =
      fsum (FinEnum.finPi (fun _ : Fin n => FinEnum.finPi G.finQ)) (fun x =>
        if (List.ofFn (fun i : Fin n => i)).all
             (fun i => G.V (x i) (fun j => S_n j (fun t => x t j) i)) = true
        then finProd (fun i => G.μ (x i))
        else 0) := by
  let flipEquiv :
      Equiv (Fin n → ((j : Fin k) → G.Q j)) ((j : Fin k) → (Fin n → G.Q j)) :=
    { toFun := fun x j i => x i j
      invFun := fun E i j => E j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : DecidableEq ((j : Fin k) → (Fin n → G.Q j)) :=
    decEqDepFinPi (fun j => decEqFinArrow (G.decEqQ j))
  have h_flip := fsum_equiv flipEquiv
    (FinEnum.finPi (fun _ : Fin n => FinEnum.finPi G.finQ))
    (FinEnum.finPi (G.tensorPow n).finQ)
    (fun E => if (G.tensorPow n).V E (fun j => S_n j (E j)) = true
              then (G.tensorPow n).μ E else 0)
  dsimp [Game.winProb]
  exact h_flip.symm

/-! ### Part 2: The support `k`-system `S_μ` and Proposition 5.1 (`μ_min`-dependent decay) -/

/-- Default element in the support of `G`. -/
def supportDefault {k : Nat} (G : Game k) : { e : (j : Fin k) → G.Q j // 0 < G.μ e } :=
  match h : G.support with
  | [] => absurd h G.support_nonempty
  | a :: _ => ⟨a, (G.mem_support_iff a).mp (h ▸ List.mem_cons_self)⟩

/-- The support `k`-system `S_μ = {e : μ(e) > 0}` of a `k`-player game `G`. -/
def supportKSystem {k : Nat} (G : Game k) : KSystem k where
  Elem := { e : (j : Fin k) → G.Q j // 0 < G.μ e }
  decEq := decEqSubtype (decEqDepFinPi G.decEqQ)
  finElem := FinEnum.subtype (FinEnum.finPi G.finQ) (fun e => 0 < G.μ e)
  inh := ⟨G.supportDefault⟩
  Coord j := G.Q j
  decEqCoord := G.decEqQ
  coord e j := e.val j

theorem supportKSystem_card {k : Nat} (G : Game k) :
    G.supportKSystem.card = G.support.length := by
  change (FinEnum.filterSubtype (fun e => 0 < G.μ e) (FinEnum.finPi G.finQ).elems).length =
    ((FinEnum.finPi G.finQ).elems.filter (fun e => decide (0 < G.μ e))).length
  have hlen : ∀ (l : List ((j : Fin k) → G.Q j)),
      (FinEnum.filterSubtype (fun e => 0 < G.μ e) l).length =
        (l.filter (fun e => decide (0 < G.μ e))).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [FinEnum.filterSubtype, List.filter_cons]
      by_cases ha : 0 < G.μ a
      · simp [ha, ih]
      · simp [ha, ih]
  exact hlen _

/-- Restriction of `G.μ` to `G.supportKSystem`. -/
def supportMu {k : Nat} (G : Game k) (e : G.supportKSystem.Elem) : Rat :=
  G.μ e.val

theorem isProbDist_supportMu {k : Nat} (G : Game k) :
    IsProbDist G.supportKSystem.finElem G.supportMu := by
  refine ⟨fun e => e.property, ?_⟩
  change fsum (FinEnum.subtype (FinEnum.finPi G.finQ) (fun e => 0 < G.μ e)) (fun e => G.μ e.val) = 1
  rw [fsum_subtype_eq_if, ← G.μ_sum]
  apply fsum_congr (FinEnum.finPi G.finQ)
  intro e
  by_cases hp : 0 < G.μ e
  · rw [if_pos hp]
  · rw [if_neg hp]
    have hnn := G.μ_nonneg e
    grind

/-- Winning probability of `S_n` in `G^{⊗n}` equals the `supportMu^{⊗n}` probability of its
    winning event on `S_μ^n`. -/
theorem tensorPow_winProb_eq_support {k : Nat} (G : Game k) (n : Nat)
    (S_n : (G.tensorPow n).Strategy) :
    let W : (Fin n → G.supportKSystem.Elem) → Bool := fun x =>
      (List.ofFn (fun i : Fin n => i)).all
        (fun i => G.V (x i).val (fun j => S_n j (fun t => (x t).val j) i))
    (G.tensorPow n).winProb S_n = tensorEventProb G.supportKSystem.finElem G.supportMu n W := by
  intro W
  rw [tensorPow_winProb_eq_vec G n S_n]
  let hAtom := FinEnum.finPi G.finQ
  let hAtomN := FinEnum.finPi (fun _ : Fin n => hAtom)
  let hSuppN := FinEnum.finPi (fun _ : Fin n => G.supportKSystem.finElem)
  let allPos : (Fin n → ((j : Fin k) → G.Q j)) → Prop := fun x => ∀ i : Fin n, 0 < G.μ (x i)
  letI : DecidablePred allPos := fun x =>
    decidable_of_iff ((FinEnum.fin n).elems.all (fun i => decide (0 < G.μ (x i))) = true)
      (by
        rw [List.all_eq_true]
        exact ⟨fun h i => of_decide_eq_true (h i ((FinEnum.fin n).complete i)),
               fun h i _ => decide_eq_true (h i)⟩)
  let eSub : Equiv (Fin n → G.supportKSystem.Elem) { x : Fin n → ((j : Fin k) → G.Q j) // allPos x } :=
    { toFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      invFun := fun y i => ⟨y.val i, y.property i⟩
      left_inv := fun x => funext (fun _ => rfl)
      right_inv := fun y => Subtype.ext (funext (fun _ => rfl)) }
  letI : DecidableEq ((j : Fin k) → G.Q j) := decEqDepFinPi G.decEqQ
  letI : DecidableEq { x : Fin n → ((j : Fin k) → G.Q j) // allPos x } :=
    decEqSubtype (decEqFinArrow (decEqDepFinPi G.decEqQ))
  let winFull : (Fin n → ((j : Fin k) → G.Q j)) → Rat := fun x =>
    if (List.ofFn (fun i : Fin n => i)).all
        (fun i => G.V (x i) (fun j => S_n j (fun t => x t j) i)) = true
    then finProd (fun i => G.μ (x i))
    else 0
  have hsub_eq : tensorEventProb G.supportKSystem.finElem G.supportMu n W =
      fsum (FinEnum.subtype hAtomN allPos) (fun y => winFull y.val) := by
    unfold tensorEventProb eventProb tensorDist supportMu
    rw [← fsum_equiv eSub hSuppN (FinEnum.subtype hAtomN allPos) (fun y => winFull y.val)]
  rw [hsub_eq, fsum_subtype_eq_if]
  apply fsum_congr hAtomN
  intro x
  by_cases hpos : allPos x
  · rw [if_pos hpos]
  · rw [if_neg hpos]
    have hex : ∃ i : Fin n, ¬ (0 < G.μ (x i)) := by
      apply Classical.byContradiction
      intro hno; apply hpos; intro i
      apply Classical.byContradiction; intro hni; exact hno ⟨i, hni⟩
    rcases hex with ⟨i₀, hi₀⟩
    have hz : G.μ (x i₀) = 0 := by have := G.μ_nonneg (x i₀); grind
    have hprod0 : finProd (fun i => G.μ (x i)) = 0 := finProd_eq_zero_of_exists _ i₀ hz
    rw [hprod0]
    split <;> rfl

/-- Extract a deterministic strategy on `G` from a local map `f : S_μ → A`. -/
def strategyOfLocal {k : Nat} (G : Game k)
    (f : G.supportKSystem.Elem → ((j : Fin k) → G.A j)) : G.Strategy :=
  fun j q =>
    letI := G.decEqQ j
    match G.supportKSystem.finElem.elems.find? (fun e => decide (e.val j = q)) with
    | some e => f e j
    | none => (G.inhA j).default

theorem strategyOfLocal_spec {k : Nat} (G : Game k)
    (f : G.supportKSystem.Elem → ((j : Fin k) → G.A j))
    (hloc : IsLocal G.supportKSystem (answerKSystem G.A G.decEqA G.finA G.inhA) f)
    (e : G.supportKSystem.Elem) (j : Fin k) :
    G.strategyOfLocal f j (e.val j) = f e j := by
  unfold strategyOfLocal
  letI := G.decEqQ j
  cases hf : G.supportKSystem.finElem.elems.find? (fun x => decide (x.val j = e.val j)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf e (G.supportKSystem.finElem.complete e)
    exact hnone (decide_eq_true rfl)
  | some e' =>
    have hpred := List.find?_some hf
    have hcoord : e'.val j = e.val j := of_decide_eq_true hpred
    exact hloc j e' e hcoord

/-- **Proposition 5.1 (core extraction from any synchronizing witness)**:
    given any `(w, p)`-weakly Sidorenko synchronizing witness `(H, q)` for `G.supportKSystem`,
    every `n`-round parallel repetition of a game `G` with `G.val < 1` satisfies:
      `((G.tensorPow n).val) ^ w ≤ (1 - G.muMin ^ p) ^ n`
    and
      `(G.tensorPow n).val ≤ (1 - G.muMin ^ p / (w : Rat)) ^ n`. -/
theorem parallel_repetition_muMin_of_witness {k w p : Nat} (G : Game k) (hval : G.val < 1)
    (H : KSystem k) (q : Hom H G.supportKSystem) (hH_wsid : WeaklySidorenko H w p)
    (hsync : ∀ χ : Hom H (answerKSystem G.A G.decEqA G.finA G.inhA),
      ∃ sec : G.supportKSystem.Elem → H.Elem,
        (∀ e : G.supportKSystem.Elem, q.val (sec e) = e) ∧
        IsLocal G.supportKSystem (answerKSystem G.A G.decEqA G.finA G.inhA) (fun e => χ.val (sec e))) :
    let c : Rat := G.muMin ^ p / (w : Rat)
    0 < c ∧ c ≤ 1 ∧
    (∀ n : Nat, ((G.tensorPow n).val) ^ w ≤ (1 - G.muMin ^ p) ^ n) ∧
    (∀ n : Nat, (G.tensorPow n).val ≤ (1 - c) ^ n) := by
  have hw1 : 1 ≤ w := hH_wsid.1
  have halg : ∀ n : Nat, ((G.tensorPow n).val) ^ w ≤ (1 - G.muMin ^ p) ^ n := by
    intro n
    rcases (G.tensorPow n).exists_opt_strategy with ⟨S_n, hopt⟩
    rw [hopt, G.tensorPow_winProb_eq_support n S_n]
    let W : (Fin n → G.supportKSystem.Elem) → Bool := fun x =>
      (List.ofFn (fun i : Fin n => i)).all
        (fun i => G.V (x i).val (fun j => S_n j (fun t => (x t).val j) i))
    apply coord_hitting_contra hH_wsid G.isProbDist_supportMu (Rat.le_of_lt G.muMin_pos)
      (fun e => G.muMin_le_of_mem_support ((G.mem_support_iff e.val).mpr e.property)) q n W
    intro Φ hΦW i₀ hΦi₀
    let Ans := answerKSystem G.A G.decEqA G.finA G.inhA
    let χ : Hom H Ans :=
      ⟨fun h j => S_n j (fun t => ((Φ t).val h).val j) i₀, by
        intro j h₁ h₂ hcoord
        dsimp [Ans, answerKSystem]
        have hqeq : (fun t : Fin n => ((Φ t).val h₁).val j) = (fun t : Fin n => ((Φ t).val h₂).val j) := by
          funext t
          exact (Φ t).property j h₁ h₂ hcoord
        rw [hqeq]⟩
    obtain ⟨sec, hsec_q, hsec_loc⟩ := hsync χ
    let σ : G.Strategy := G.strategyOfLocal (fun e => χ.val (sec e))
    have hσ_wins_supp : ∀ e : G.supportKSystem.Elem, G.V e.val (fun j => σ j (e.val j)) = true := by
      intro e
      have hWe := hΦW (sec e)
      have hall := List.all_eq_true.mp hWe
      have hi₀_mem : i₀ ∈ List.ofFn (fun i : Fin n => i) := by
        rw [List.mem_ofFn]; exact ⟨i₀, rfl⟩
      have hwin := hall i₀ hi₀_mem
      dsimp only [evalTuple] at hwin
      have hqe : ((Φ i₀).val (sec e)).val = e.val := by
        rw [hΦi₀, hsec_q e]
      have hans : (fun j : Fin k => S_n j (fun t => ((Φ t).val (sec e)).val j) i₀) =
          (fun j : Fin k => σ j (e.val j)) := by
        funext j
        exact (G.strategyOfLocal_spec (fun e => χ.val (sec e)) hsec_loc e j).symm
      rw [hqe, hans] at hwin
      exact hwin
    have hwin1 : G.winProb σ = 1 := by
      rw [← G.μ_sum]
      apply fsum_congr (FinEnum.finPi G.finQ)
      intro e
      by_cases hpos : 0 < G.μ e
      · rw [if_pos (hσ_wins_supp ⟨e, hpos⟩)]
      · have hz : G.μ e = 0 := by have := G.μ_nonneg e; grind
        rw [hz]; split <;> rfl
    have hle := G.winProb_le_val σ
    rw [hwin1] at hle
    grind
  have hx_pos : 0 < G.muMin ^ p := rat_pow_pos G.muMin_pos p
  have hx_le1 : G.muMin ^ p ≤ 1 := rat_pow_le_one (Rat.le_of_lt G.muMin_pos) G.muMin_le_one p
  obtain ⟨hc_pos, hc_le1, hroot⟩ := exp_bound_of_root_bound_general hx_pos hx_le1 hw1
  exact ⟨hc_pos, hc_le1, halg, fun n => hroot n (halg n)⟩

/-- **Proposition 5.1 (exact game-specific parameters from Lemma 4.1)**:
    uses `G.supportKSystem.sharedPairCount` steps of Lemma 4.1 directly (so e.g. when
    `G.supportKSystem.sharedPairCount = 0`, `w = p = |supp μ|`, independent of `d`). -/
theorem parallel_repetition_muMin_exact {k : Nat} (G : Game k) (hval : G.val < 1) :
    let m := G.support.length
    let d := G.maxAnswerCard
    let M := G.supportKSystem.sharedPairCount
    let st := syncIter d M (m, m, m)
    ∃ (w p : Nat),
      1 ≤ w ∧ 1 ≤ p ∧ w ≤ st.2.1 ∧ p ≤ st.2.2 ∧
      let c : Rat := G.muMin ^ p / (w : Rat)
      0 < c ∧ c ≤ 1 ∧
      (∀ n : Nat, ((G.tensorPow n).val) ^ w ≤ (1 - G.muMin ^ p) ^ n) ∧
      (∀ n : Nat, (G.tensorPow n).val ≤ (1 - c) ^ n) := by
  obtain ⟨s, w, p, hle, ⟨wit⟩⟩ :=
    exists_syncWitness G.A G.decEqA G.finA G.inhA G.supportKSystem.sharedPairCount
      G.supportKSystem (Nat.le_refl _)
  have hcard : G.supportKSystem.card = G.support.length := G.supportKSystem_card
  rw [hcard] at hle
  have hdec := G.parallel_repetition_muMin_of_witness hval wit.H wit.proj wit.wsid wit.sync
  exact ⟨w, p, wit.wsid.1, wit.wsid.2.1, hle.2.1, hle.2.2, hdec⟩

/-- **Proposition 5.1 (`μ_min`-dependent parallel repetition)** for any upper bound `M ≥ |supp(μ)|`:
    setting `w := syncBoundW k M d` and `p := syncBoundP k M d` (where `d = G.maxAnswerCard`),
    every `n`-round parallel repetition of a game `G` with `G.val < 1` satisfies:
      `((G.tensorPow n).val) ^ w ≤ (1 - G.muMin ^ p) ^ n`
    and
      `(G.tensorPow n).val ≤ (1 - G.muMin ^ p / (w : Rat)) ^ n`. -/
theorem parallel_repetition_muMin_bound {k M : Nat} (G : Game k) (hval : G.val < 1)
    (hM : G.support.length ≤ M) :
    let d := G.maxAnswerCard
    let w := syncBoundW k M d
    let p := syncBoundP k M d
    let c : Rat := G.muMin ^ p / (w : Rat)
    0 < c ∧ c ≤ 1 ∧
    (∀ n : Nat, ((G.tensorPow n).val) ^ w ≤ (1 - G.muMin ^ p) ^ n) ∧
    (∀ n : Nat, (G.tensorPow n).val ≤ (1 - c) ^ n) := by
  have hS_card : G.supportKSystem.card ≤ M := by
    rw [G.supportKSystem_card]; exact hM
  obtain ⟨H, q, hH_wsid, hsync⟩ :=
    exists_syncWitness_uniform hS_card G.A G.decEqA G.finA G.inhA (Nat.le_refl G.maxAnswerCard)
  exact G.parallel_repetition_muMin_of_witness hval H q hH_wsid hsync

/-- **Proposition 5.1** instantiated at `M = |supp(μ)|`. -/
theorem parallel_repetition_muMin {k : Nat} (G : Game k) (hval : G.val < 1) :
    let N_Q := G.support.length
    let d := G.maxAnswerCard
    let w := syncBoundW k N_Q d
    let p := syncBoundP k N_Q d
    let c : Rat := G.muMin ^ p / (w : Rat)
    0 < c ∧ c ≤ 1 ∧
    (∀ n : Nat, ((G.tensorPow n).val) ^ w ≤ (1 - G.muMin ^ p) ^ n) ∧
    (∀ n : Nat, (G.tensorPow n).val ≤ (1 - c) ^ n) :=
  G.parallel_repetition_muMin_bound hval (Nat.le_refl _)

end Game

/-! ### Part 3: Binomial mask splitting & finite-sum helpers for Theorem 1.2 -/

private theorem finProd_add_eq_sum_mask {n : Nat} (a b : Fin n → Rat) :
    finProd (fun i => a i + b i) =
      fsum (FinEnum.finPi (fun _ : Fin n => FinEnum.bool))
        (fun M => finProd (fun i => if M i then a i else b i)) := by
  have h := fsum_finPi_prod (fun _ : Fin n => FinEnum.bool) (fun i m => if m then a i else b i)
  rw [h]
  apply finProd_congr
  intro i
  rw [fsum_bool]
  simp

private def maskInFinEnum {n : Nat} (M : Fin n → Bool) :
    FinEnum {i : Fin n // M i = true} :=
  FinEnum.subtype (FinEnum.fin n) (fun i => M i = true)

private def maskOutFinEnum {n : Nat} (M : Fin n → Bool) :
    FinEnum {i : Fin n // M i = false} :=
  FinEnum.subtype (FinEnum.fin n) (fun i => M i = false)

private instance instDecEqMaskSub {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    DecidableEq {i : Fin n // P i} :=
  decEqSubtype inferInstance

private def splitMaskEquiv {n : Nat} (M : Fin n → Bool) (α : Type) :
    Equiv (Fin n → α)
      ((Fin (maskInFinEnum M).elems.length → α) × (Fin (maskOutFinEnum M).elems.length → α)) :=
  let eIn := (maskInFinEnum M).toFin
  let eOut := (maskOutFinEnum M).toFin
  { toFun := fun x =>
      (fun j => x (eIn.invFun j).val, fun r => x (eOut.invFun r).val)
    invFun := fun pair i =>
      if hM : M i = true then
        pair.1 (eIn.toFun ⟨i, hM⟩)
      else
        pair.2 (eOut.toFun ⟨i, Bool.eq_false_iff.mpr hM⟩)
    left_inv := fun x => by
      funext i
      dsimp only
      by_cases hM : M i = true
      · rw [dif_pos hM, eIn.left_inv ⟨i, hM⟩]
      · rw [dif_neg hM, eOut.left_inv ⟨i, Bool.eq_false_iff.mpr hM⟩]
    right_inv := fun pair => by
      rcases pair with ⟨xIn, xOut⟩
      apply Prod.ext
      · funext j
        dsimp only
        have hj : M (eIn.invFun j).val = true := (eIn.invFun j).property
        rw [dif_pos hj]
        have heta : (⟨(eIn.invFun j).val, hj⟩ : {i : Fin n // M i = true}) = eIn.invFun j :=
          Subtype.ext rfl
        rw [heta, eIn.right_inv j]
      · funext r
        dsimp only
        have hr : M (eOut.invFun r).val = false := (eOut.invFun r).property
        have hnot : ¬ (M (eOut.invFun r).val = true) := by rw [hr]; decide
        rw [dif_neg hnot]
        have heta :
            (⟨(eOut.invFun r).val, Bool.eq_false_iff.mpr hnot⟩ : {i : Fin n // M i = false}) =
            eOut.invFun r := Subtype.ext rfl
        rw [heta, eOut.right_inv r] }

private theorem finProd_split_mask {n : Nat} (M : Fin n → Bool) (u v : Fin n → Rat) :
    let eIn := (maskInFinEnum M).toFin
    let eOut := (maskOutFinEnum M).toFin
    finProd (fun i => if M i then u i else v i) =
      finProd (fun j => u (eIn.invFun j).val) * finProd (fun r => v (eOut.invFun r).val) := by
  let hIn := maskInFinEnum M
  let hOut := maskOutFinEnum M
  let eIn := hIn.toFin
  let eOut := hOut.toFin
  let g : Fin n → Rat := fun i => if M i then u i else v i
  change finProd g =
    finProd (fun j => u (eIn.invFun j).val) * finProd (fun r => v (eOut.invFun r).val)
  rw [finProd_eq_rprod g, finProd_eq_rprod, finProd_eq_rprod]
  let lIn := hIn.elems.map Subtype.val
  let lOut := hOut.elems.map Subtype.val
  have hlIn_nd : lIn.Nodup :=
    ListHelpers.nodup_map_of_inj (fun _ _ h => Subtype.ext h) hIn.nodup
  have hlOut_nd : lOut.Nodup :=
    ListHelpers.nodup_map_of_inj (fun _ _ h => Subtype.ext h) hOut.nodup
  have hdisj : ∀ i, i ∈ lIn → i ∉ lOut := by
    intro i hi₁ hi₂
    rw [List.mem_map] at hi₁ hi₂
    rcases hi₁ with ⟨⟨_, ht⟩, _, rfl⟩
    rcases hi₂ with ⟨⟨_, hf⟩, _, heq⟩
    subst heq
    rw [ht] at hf
    cases hf
  have hsplit_nd : (lIn ++ lOut).Nodup :=
    ListHelpers.nodup_append_of_disjoint hlIn_nd hlOut_nd hdisj
  have hperm_all : List.Perm (FinEnum.fin n).elems (lIn ++ lOut) := by
    apply ListHelpers.perm_of_nodup_iff (FinEnum.fin n).nodup hsplit_nd
    intro i
    refine ⟨fun _ => ?_, fun _ => (FinEnum.fin n).complete i⟩
    rw [List.mem_append]
    cases hMi : M i with
    | true =>
      left; rw [List.mem_map]; exact ⟨⟨i, hMi⟩, hIn.complete ⟨i, hMi⟩, rfl⟩
    | false =>
      right; rw [List.mem_map]; exact ⟨⟨i, hMi⟩, hOut.complete ⟨i, hMi⟩, rfl⟩
  rw [rprod_perm hperm_all g, rprod_append]
  dsimp [lIn, lOut]
  rw [rprod_map, rprod_map]
  have hpIn : List.Perm hIn.elems ((FinEnum.fin hIn.elems.length).elems.map eIn.invFun) := by
    have hnd_rhs : ((FinEnum.fin hIn.elems.length).elems.map eIn.invFun).Nodup :=
      ListHelpers.nodup_map_of_inj eIn.symm.injective (FinEnum.fin _).nodup
    apply ListHelpers.perm_of_nodup_iff hIn.nodup hnd_rhs
    intro x
    refine ⟨fun _ => ?_, fun _ => hIn.complete x⟩
    rw [List.mem_map]
    exact ⟨eIn.toFun x, (FinEnum.fin _).complete _, eIn.left_inv x⟩
  have hpOut : List.Perm hOut.elems ((FinEnum.fin hOut.elems.length).elems.map eOut.invFun) := by
    have hnd_rhs : ((FinEnum.fin hOut.elems.length).elems.map eOut.invFun).Nodup :=
      ListHelpers.nodup_map_of_inj eOut.symm.injective (FinEnum.fin _).nodup
    apply ListHelpers.perm_of_nodup_iff hOut.nodup hnd_rhs
    intro x
    refine ⟨fun _ => ?_, fun _ => hOut.complete x⟩
    rw [List.mem_map]
    exact ⟨eOut.toFun x, (FinEnum.fin _).complete _, eOut.left_inv x⟩
  rw [rprod_perm hpIn, rprod_perm hpOut, rprod_map, rprod_map]
  have hcongr_in : rprod (FinEnum.fin hIn.elems.length).elems (fun j => g (eIn.invFun j).val) =
      rprod (FinEnum.fin hIn.elems.length).elems (fun j => u (eIn.invFun j).val) := by
    apply rprod_congr
    intro j _
    dsimp [g]; rw [(eIn.invFun j).property]; simp
  have hcongr_out : rprod (FinEnum.fin hOut.elems.length).elems (fun r => g (eOut.invFun r).val) =
      rprod (FinEnum.fin hOut.elems.length).elems (fun r => v (eOut.invFun r).val) := by
    apply rprod_congr
    intro r _
    dsimp [g]; rw [(eOut.invFun r).property]; simp
  rw [hcongr_in, hcongr_out]

private theorem rsum_lt_length_mul {α : Type} :
    ∀ {l : List α}, l ≠ [] → ∀ {f : α → Rat} {B : Rat},
      (∀ x ∈ l, f x < B) → rsum l f < (l.length : Rat) * B
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, f, B, hall => by
    simp only [rsum_cons, rsum_nil, List.length_singleton]
    have ha := hall a List.mem_cons_self
    grind
  | a :: b :: rest, _, f, B, hall => by
    have ih := rsum_lt_length_mul (l := b :: rest) (by simp)
      (fun x hx => hall x (List.mem_cons_of_mem a hx))
    have ha := hall a List.mem_cons_self
    have hlen : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
    rw [rsum_cons, hlen, Rat.natCast_add]
    grind

private theorem rsum_filter_pos_eq {α : Type} :
    ∀ (l : List α) (f : α → Rat), (∀ x ∈ l, 0 ≤ f x) →
      rsum (l.filter (fun x => decide (0 < f x))) f = rsum l f
  | [], _, _ => rfl
  | a :: t, f, hf => by
    have ha : 0 ≤ f a := hf a List.mem_cons_self
    have ih := rsum_filter_pos_eq t f (fun x hx => hf x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    by_cases hp : 0 < f a
    · simp [hp, ih]
    · have h0 : f a = 0 := by grind
      have hdec : decide (0 < f a) = false := decide_eq_false hp
      rw [hdec]; simp [h0, ih]; grind

private theorem rsum_filter_le_of_nonneg {α : Type} (p : α → Bool) :
    ∀ (l : List α) {f : α → Rat}, (∀ x ∈ l, 0 ≤ f x) →
      rsum (l.filter p) f ≤ rsum l f
  | [], _, _ => Rat.le_refl
  | a :: t, f, hf => by
    have ha : 0 ≤ f a := hf a List.mem_cons_self
    have ih := rsum_filter_le_of_nonneg p t (fun x hx => hf x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    cases p a with
    | true => simp; grind
    | false => simp; grind

private def indicatorFn {α : Type} [DecidableEq α] (S : List α) (f : α → Rat) (x : α) : Rat :=
  if x ∈ S then f x else 0

private def complIndicatorFn {α : Type} [DecidableEq α] (S : List α) (f : α → Rat) (x : α) : Rat :=
  if x ∈ S then 0 else f x

private def indicatorConst {α : Type} [DecidableEq α] (S : List α) (c : Rat) (x : α) : Rat :=
  if x ∈ S then c else 0

private theorem fsum_indicator_nodup {α : Type} [DecidableEq α] (hα : FinEnum α) (c : Rat) :
    ∀ {S : List α}, S.Nodup →
      fsum hα (indicatorConst S c) = (S.length : Rat) * c
  | [], _ => by
    have h0 : indicatorConst ([] : List α) c = fun _ => 0 := by funext x; simp [indicatorConst]
    rw [h0, fsum_zero]; simp
  | a :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := fsum_indicator_nodup hα c hnd.2
    have hsplit : ∀ x : α,
        indicatorConst (a :: rest) c x =
        (if x = a then c else 0) + indicatorConst rest c x := by
      intro x
      dsimp [indicatorConst]
      by_cases hxa : x = a
      · subst hxa; simp [hnd.1]; grind
      · simp [List.mem_cons, hxa]; grind
    rw [fsum_congr hα hsplit, fsum_add, ih]
    have hsingle : fsum hα (fun x => if x = a then c else 0) = c := by
      rw [fsum_eq_single hα a]
      · simp
      · intro x hne; simp [hne]
    rw [hsingle, List.length_cons, Rat.natCast_add]
    grind

/-! ### Part 4: Theorem 1.2 (`μ_min`-free rate linear in `ε = 1 - val(G)`) -/

/-- Exact rate constant `c_k(M, d) = 1 / (4 * M * w̄_k(M, d) * M^{p̄_k(M, d)})` from
    Theorem 1.2 / Section 5 of the paper. -/
def pruningRate (k M d : Nat) : Rat :=
  let w := syncBoundW k M d
  let p := syncBoundP k M d
  1 / (4 * (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat))

/-- Factor-of-2 sharper rational rate `1 / (2 * M * w̄_k(M, d) * M^{p̄_k(M, d)})` obtained
    directly from the rational binomial bound `(1 - θ * c_0)^n`. -/
def sharpPruningRate (k M d : Nat) : Rat :=
  let w := syncBoundW k M d
  let p := syncBoundP k M d
  1 / (2 * (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat))

theorem pruningRate_pos_and_le {k M d : Nat} (hM : 1 ≤ M) :
    0 < pruningRate k M d ∧
    pruningRate k M d ≤ sharpPruningRate k M d ∧
    sharpPruningRate k M d ≤ 1 / 2 := by
  let w := syncBoundW k M d
  let p := syncBoundP k M d
  have hw : 1 ≤ w := one_le_syncBoundW hM
  have hMpow : 1 ≤ M ^ p := Nat.one_le_pow p M hM
  have hM_r : (1 : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr hM
  have hw_r : (1 : Rat) ≤ (w : Rat) := Rat.natCast_le_natCast.mpr hw
  have hMpow_r : (1 : Rat) ≤ ((M ^ p : Nat) : Rat) := Rat.natCast_le_natCast.mpr hMpow
  let P : Rat := (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat)
  have hP_ge1 : 1 ≤ P := by
    dsimp [P]
    have h1 : 1 ≤ (M : Rat) * (w : Rat) := by
      have : 0 ≤ ((M : Rat) - 1) * (w : Rat) := Rat.mul_nonneg (by grind) (by grind)
      grind
    have : 0 ≤ ((M : Rat) * (w : Rat) - 1) * ((M ^ p : Nat) : Rat) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have h4P_eq : 4 * (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat) = 4 * P := by dsimp [P]; grind
  have h2P_eq : 2 * (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat) = 2 * P := by dsimp [P]; grind
  dsimp [pruningRate, sharpPruningRate]
  change 0 < 1 / (4 * (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat)) ∧
    1 / (4 * (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat)) ≤
      1 / (2 * (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat)) ∧
    1 / (2 * (M : Rat) * (w : Rat) * ((M ^ p : Nat) : Rat)) ≤ 1 / 2
  rw [h4P_eq, h2P_eq]
  have h4P_pos : 0 < 4 * P := by grind
  have h2P_pos : 0 < 2 * P := by grind
  exact ⟨rat_div_pos (by grind) h4P_pos,
    rat_one_div_le_one_div h2P_pos (by grind),
    rat_one_div_le_one_div (by grind) (by grind)⟩

theorem pruningRate_antitone_M {k M₁ M₂ d : Nat} (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    pruningRate k M₂ d ≤ pruningRate k M₁ d := by
  have hM₂ : 1 ≤ M₂ := Nat.le_trans hM₁ hM
  have hle_iter : TripleLe (syncIter d (k * (M₁ / 2)) (M₁, M₁, M₁))
      (syncIter d (k * (M₂ / 2)) (M₂, M₂, M₂)) :=
    syncIter_mono (Nat.le_refl d) (Nat.mul_le_mul_left k (Nat.div_le_div_right hM))
      hM₁ hM₁ hM₁ ⟨hM, hM, hM⟩
  have hw_le : syncBoundW k M₁ d ≤ syncBoundW k M₂ d := hle_iter.2.1
  have hp_le : syncBoundP k M₁ d ≤ syncBoundP k M₂ d := hle_iter.2.2
  have hpow_le : M₁ ^ syncBoundP k M₁ d ≤ M₂ ^ syncBoundP k M₂ d :=
    nat_pow_le_pow_both hM₁ hM hp_le
  have hden_le_nat :
      4 * M₁ * syncBoundW k M₁ d * M₁ ^ syncBoundP k M₁ d ≤
      4 * M₂ * syncBoundW k M₂ d * M₂ ^ syncBoundP k M₂ d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hM) hw_le) hpow_le
  have hden1_pos : (0 : Rat) < 4 * (M₁ : Rat) * (syncBoundW k M₁ d : Rat) * ((M₁ ^ syncBoundP k M₁ d : Nat) : Rat) := by
    have hp := (pruningRate_pos_and_le (k := k) (M := M₁) (d := d) hM₁).1
    have hM₁_pos : (0 : Rat) < (M₁ : Rat) := Rat.natCast_lt_natCast.mpr hM₁
    have hw₁_pos : (0 : Rat) < (syncBoundW k M₁ d : Rat) :=
      Rat.natCast_lt_natCast.mpr (one_le_syncBoundW hM₁)
    have hpow₁_pos : (0 : Rat) < ((M₁ ^ syncBoundP k M₁ d : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (Nat.one_le_pow _ _ hM₁)
    exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) hM₁_pos) hw₁_pos) hpow₁_pos
  have hden_le :
      4 * (M₁ : Rat) * (syncBoundW k M₁ d : Rat) * ((M₁ ^ syncBoundP k M₁ d : Nat) : Rat) ≤
      4 * (M₂ : Rat) * (syncBoundW k M₂ d : Rat) * ((M₂ ^ syncBoundP k M₂ d : Nat) : Rat) := by
    have hcast := Rat.natCast_le_natCast.mpr hden_le_nat
    simp only [Rat.natCast_mul] at hcast
    exact hcast
  exact rat_one_div_le_one_div hden1_pos hden_le

/-- Explicit exponential-tower upper bound for `c_k(m, d)^{-1}` (Section 5.1):
    `1 / pruningRate k m d ≤ tower2 (2 * M + 3) (max m (ceilLog2 d) + 3 + M + 1)`
    where `M = k * (m / 2)` and `2 * M + 3 ≤ k * m + 3`. -/
theorem pruningRate_inv_le_tower2 {k m d : Nat} (hm : 1 ≤ m) :
    let M := k * (m / 2)
    let u := max m (ceilLog2 d) + 3
    2 * M + 3 ≤ k * m + 3 ∧
    4 * m * syncBoundW k m d * m ^ syncBoundP k m d ≤ tower2 (2 * M + 3) (u + M + 1) ∧
    1 / pruningRate k m d ≤ (tower2 (2 * M + 3) (u + M + 1) : Rat) := by
  let M := k * (m / 2)
  let u := max m (ceilLog2 d) + 3
  have hsb := syncBound_le_tower2 (k := k) (m := m) (d := d) hm
  let v := tower2 (2 * M) (u + M)
  let X := 2 ^ v
  have hv3 : 3 ≤ v := Nat.le_trans (by omega) (tower2_ge_arg (2 * M) (u + M))
  have hX3 : 3 ≤ X := by
    have : 8 ≤ 2 ^ v := Nat.pow_le_pow_right (show 0 < 2 by decide) hv3
    omega
  have hX_le_2X : X ≤ 2 ^ X := Nat.le_trans (Nat.le_succ X) (nat_add_one_le_two_pow X)
  have hm_le : m ≤ 2 ^ X := Nat.le_trans (by dsimp [u]; omega) (tower2_ge_arg (2 * M + 2) (u + M))
  have hw_le : syncBoundW k m d ≤ 2 ^ X := hsb.2.1
  have hp_le : syncBoundP k m d ≤ 2 ^ X := hsb.2.2
  have hmpow : m ^ syncBoundP k m d ≤ 2 ^ (X * 2 ^ X) := by
    calc
      m ^ syncBoundP k m d ≤ (2 ^ X) ^ (2 ^ X) := nat_pow_le_pow_both hm hm_le hp_le
      _ = 2 ^ (X * 2 ^ X) := (Nat.pow_mul 2 X (2 ^ X)).symm
  have hden_nat : 4 * m * syncBoundW k m d * m ^ syncBoundP k m d ≤ tower2 (2 * M + 3) (u + M + 1) := by
    have h1 : 4 * m * syncBoundW k m d * m ^ syncBoundP k m d ≤ 2 ^ (X * 2 ^ X + 2 * X + 2) := by
      calc
        4 * m * syncBoundW k m d * m ^ syncBoundP k m d
            ≤ 2 ^ 2 * 2 ^ X * 2 ^ X * 2 ^ (X * 2 ^ X) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm_le) hw_le) hmpow
        _ = 2 ^ (2 + X + X + X * 2 ^ X) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (X * 2 ^ X + 2 * X + 2) := by congr 1; omega
    have hexp : X * 2 ^ X + 2 * X + 2 ≤ 2 ^ (2 ^ (v + 1)) := by
      have h2X_eq : 2 * X = 2 ^ (v + 1) := by dsimp [X]; rw [Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 ^ (2 * X) = 2 ^ X * 2 ^ X := by rw [Nat.two_mul, Nat.pow_add]
      rw [← h2X_eq, hpow2]
      have hX4 : X + 4 ≤ 2 ^ X := nat_add_four_le_two_pow X hX3
      have h2X_pos : 1 ≤ 2 ^ X := Nat.one_le_pow X 2 (by decide)
      have hlin : X * 2 ^ X + 2 * X + 2 ≤ (X + 4) * 2 ^ X := by
        rw [Nat.add_mul]
        have : 2 * X + 2 ≤ 4 * 2 ^ X := by omega
        omega
      exact Nat.le_trans hlin (Nat.mul_le_mul_right (2 ^ X) hX4)
    have hv_succ : v + 1 ≤ tower2 (2 * M) (u + M + 1) := tower2_succ_arg (2 * M) (u + M)
    have h2 : 2 ^ (2 ^ (2 ^ (v + 1))) ≤ tower2 (2 * M + 3) (u + M + 1) := by
      have ha : 2 ^ (v + 1) ≤ tower2 (2 * M + 1) (u + M + 1) :=
        Nat.pow_le_pow_right (by decide) hv_succ
      have hb : 2 ^ (2 ^ (v + 1)) ≤ tower2 (2 * M + 2) (u + M + 1) :=
        Nat.pow_le_pow_right (by decide) ha
      exact Nat.pow_le_pow_right (by decide) hb
    exact Nat.le_trans h1 (Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp) h2)
  have hinv_eq : 1 / pruningRate k m d =
      ((4 * m * syncBoundW k m d * m ^ syncBoundP k m d : Nat) : Rat) := by
    dsimp [pruningRate]
    have hden_pos : (0 : Rat) < 4 * (m : Rat) * (syncBoundW k m d : Rat) * ((m ^ syncBoundP k m d : Nat) : Rat) := by
      have hm_pos : (0 : Rat) < (m : Rat) := Rat.natCast_lt_natCast.mpr hm
      have hw_pos : (0 : Rat) < (syncBoundW k m d : Rat) :=
        Rat.natCast_lt_natCast.mpr (one_le_syncBoundW hm)
      have hp_pos : (0 : Rat) < ((m ^ syncBoundP k m d : Nat) : Rat) :=
        Rat.natCast_lt_natCast.mpr (Nat.one_le_pow _ _ hm)
      exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) hm_pos) hw_pos) hp_pos
    have hcast : ((4 * m * syncBoundW k m d * m ^ syncBoundP k m d : Nat) : Rat) =
        4 * (m : Rat) * (syncBoundW k m d : Rat) * ((m ^ syncBoundP k m d : Nat) : Rat) := by
      simp [Rat.natCast_mul]
    rw [hcast]
    grind
  refine ⟨by have := hsb.1; omega, hden_nat, ?_⟩
  rw [hinv_eq]
  exact Rat.natCast_le_natCast.mpr hden_nat

/-- **Theorem 1.2 (`μ_min`-Free Exponential Parallel Repetition Linear in `ε = 1 - val(G)`)**:
    For every `k : Nat` and every finite `k`-player game `G` with `G.val < 1`, setting
      `ε := 1 - G.val`, `N_Q := G.support.length`, `d := G.maxAnswerCard`,
    the computable `μ_min`-free rate constants `pruningRate k N_Q d` and `sharpPruningRate k N_Q d`
    (depending ONLY on `(k, N_Q, d)`, independent of `G.muMin`, `G.μ`, and `G.V`) satisfy:
      1. `0 < pruningRate k N_Q d` and `pruningRate k N_Q d * ε ≤ 1`,
      2. `(G.tensorPow n).val ≤ (1 - sharpPruningRate k N_Q d * ε) ^ n` for all `n : Nat`,
      3. `(G.tensorPow n).val ≤ (1 - pruningRate k N_Q d * ε) ^ n` for all `n : Nat`,
      4. `(G.tensorPow n).val → 0` as `n → ∞`. -/
theorem parallel_repetition_muMin_free {k : Nat} (G : Game k) (hval : G.val < 1) :
    let ε : Rat := 1 - G.val
    let N_Q : Nat := G.support.length
    let d : Nat := G.maxAnswerCard
    0 < pruningRate k N_Q d ∧
    pruningRate k N_Q d * ε ≤ 1 ∧
    (∀ n : Nat, (G.tensorPow n).val ≤ (1 - sharpPruningRate k N_Q d * ε) ^ n) ∧
    (∀ n : Nat, (G.tensorPow n).val ≤ (1 - pruningRate k N_Q d * ε) ^ n) ∧
    (∀ δ : Rat, 0 < δ → ∃ N : Nat, ∀ n : Nat, N ≤ n → (G.tensorPow n).val < δ) := by
  let ε : Rat := 1 - G.val
  have hval_nn : 0 ≤ G.val := G.val_nonneg
  have hε_pos : 0 < ε := by dsimp [ε]; grind
  have hε_le1 : ε ≤ 1 := by dsimp [ε]; grind
  let N_Q : Nat := G.support.length
  have hNQ : 1 ≤ N_Q := G.support_length_bounds.1
  have hNQ_pos : (0 : Rat) < (N_Q : Rat) := Rat.natCast_lt_natCast.mpr hNQ
  let d : Nat := G.maxAnswerCard
  have hpr := pruningRate_pos_and_le (k := k) (M := N_Q) (d := d) hNQ
  have hrate_le1 : pruningRate k N_Q d * ε ≤ 1 := by
    have h1 : pruningRate k N_Q d ≤ 1 / 2 := Rat.le_trans hpr.2.1 hpr.2.2
    have h2 : 0 ≤ (1 / 2 - pruningRate k N_Q d) * ε := Rat.mul_nonneg (by grind) (by grind)
    grind
  -- Step 1: Heavy-atom sub-support `S' = {e ∈ G.support : μ(e) ≥ ε / (2 N_Q)}`
  let AtomG := (j : Fin k) → G.Q j
  letI : DecidableEq AtomG := decEqDepFinPi G.decEqQ
  let hAtom := FinEnum.finPi G.finQ
  let θ_cut : Rat := ε / (2 * (N_Q : Rat))
  have hθ_pos : 0 < θ_cut := rat_div_pos hε_pos (by grind)
  let S' : List AtomG := G.support.filter (fun e => decide (θ_cut ≤ G.μ e))
  have hS'_nd : S'.Nodup := G.support_nodup.filter _
  have hS'_sub : ∀ e ∈ S', e ∈ G.support := fun _ h => (List.mem_filter.mp h).1
  have hS'_heavy : ∀ e ∈ S', θ_cut ≤ G.μ e :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hS'_len_le : S'.length ≤ N_Q :=
    ListHelpers.length_le_of_nodup_subset hS'_nd hS'_sub
  let heavyFn : AtomG → Rat := indicatorFn S' G.μ
  let lightFn : AtomG → Rat := complIndicatorFn S' G.μ
  have hlight_lt : ∀ e ∈ G.support, lightFn e < θ_cut := by
    intro e he
    dsimp [lightFn, complIndicatorFn]
    by_cases hm : e ∈ S'
    · rw [if_pos hm]; exact hθ_pos
    · rw [if_neg hm]
      by_cases hge : θ_cut ≤ G.μ e
      · exact absurd (List.mem_filter.mpr ⟨he, decide_eq_true hge⟩) hm
      · grind
  have hlight_sum : rsum G.support lightFn < ε / 2 := by
    have hlt := rsum_lt_length_mul G.support_nonempty hlight_lt
    have hmul : (N_Q : Rat) * θ_cut = ε / 2 := by dsimp [θ_cut]; grind
    change rsum G.support lightFn < (N_Q : Rat) * θ_cut at hlt
    rwa [hmul] at hlt
  have hsupp_sum_one : rsum G.support G.μ = 1 := by
    have hf := rsum_filter_pos_eq hAtom.elems G.μ (fun e _ => G.μ_nonneg e)
    change rsum G.support G.μ = fsum hAtom G.μ at hf
    rw [G.μ_sum] at hf
    exact hf
  have hhl_split : rsum G.support G.μ = rsum G.support heavyFn + rsum G.support lightFn := by
    rw [← rsum_add]
    apply rsum_congr
    intro e _
    dsimp [heavyFn, lightFn, indicatorFn, complIndicatorFn]
    by_cases hm : e ∈ S'
    · rw [if_pos hm, if_pos hm]; grind
    · rw [if_neg hm, if_neg hm]; grind
  have hheavy_gt : 1 - ε / 2 < rsum G.support heavyFn := by grind
  have hS'_ne : S' ≠ [] := by
    intro hemp
    have hzero : rsum G.support heavyFn = 0 := by
      have hc : rsum G.support heavyFn = rsum G.support (fun _ => 0) := by
        apply rsum_congr
        intro e _
        dsimp [heavyFn, indicatorFn]
        rw [hemp]; simp
      rw [hc, rsum_zero]
    grind
  have hS'_unsat : ∀ s : G.Strategy, ∃ e ∈ S', G.V e (fun j => s j (e j)) = false := by
    intro s
    apply Classical.byContradiction
    intro hno
    have hall_win : ∀ e ∈ S', G.V e (fun j => s j (e j)) = true := by
      intro e he
      cases hv : G.V e (fun j => s j (e j)) with
      | true => rfl
      | false => exact absurd ⟨e, he, hv⟩ hno
    let winTerm : AtomG → Rat := fun e => if G.V e (fun j => s j (e j)) = true then G.μ e else 0
    have hwin_nn : ∀ e : AtomG, 0 ≤ winTerm e := by
      intro e; dsimp [winTerm]; split
      · exact G.μ_nonneg e
      · exact Rat.le_refl
    have hwin_supp : rsum G.support winTerm ≤ G.winProb s :=
      rsum_filter_le_of_nonneg (fun e => decide (0 < G.μ e)) hAtom.elems (fun e _ => hwin_nn e)
    have hheavy_le_win : rsum G.support heavyFn ≤ rsum G.support winTerm := by
      apply rsum_le_rsum
      intro e _
      dsimp [heavyFn, indicatorFn, winTerm]
      by_cases hm : e ∈ S'
      · rw [if_pos hm, hall_win e hm, if_pos rfl]; exact Rat.le_refl
      · rw [if_neg hm]; exact hwin_nn e
    have hle_val := G.winProb_le_val s
    have hval_eq : G.val = 1 - ε := by dsimp [ε]; grind
    grind
  -- Step 2: Uniform game `G_unif` on `S'`
  let M' : Nat := S'.length
  have hM'1 : 1 ≤ M' := by
    dsimp [M']
    cases h : S' with
    | nil => exact absurd h hS'_ne
    | cons _ _ => simp
  have hM'_pos : (0 : Rat) < (M' : Rat) := Rat.natCast_lt_natCast.mpr hM'1
  have h1M'_pos : 0 < (1 : Rat) / (M' : Rat) := rat_div_pos (by grind) hM'_pos
  let μ_unif : AtomG → Rat := indicatorConst S' (1 / (M' : Rat))
  have hμ_unif_nn : ∀ e, 0 ≤ μ_unif e := by
    intro e; dsimp [μ_unif, indicatorConst]; split <;> grind
  have hμ_unif_sum : fsum hAtom μ_unif = 1 := by
    have hind := fsum_indicator_nodup hAtom (1 / (M' : Rat)) hS'_nd
    change fsum hAtom μ_unif = (M' : Rat) * (1 / (M' : Rat)) at hind
    rw [hind]; grind
  let G_unif : Game k :=
    { Q := G.Q
      decEqQ := G.decEqQ
      finQ := G.finQ
      inhQ := G.inhQ
      A := G.A
      decEqA := G.decEqA
      finA := G.finA
      inhA := G.inhA
      μ := μ_unif
      μ_nonneg := hμ_unif_nn
      μ_sum := hμ_unif_sum
      V := G.V }
  have hGu_supp_iff : ∀ e : AtomG, e ∈ G_unif.support ↔ e ∈ S' := by
    intro e
    rw [G_unif.mem_support_iff]
    dsimp [G_unif, μ_unif, indicatorConst]
    by_cases hm : e ∈ S'
    · rw [if_pos hm]; exact ⟨fun _ => hm, fun _ => h1M'_pos⟩
    · rw [if_neg hm]; refine ⟨fun hp => by grind, fun h => absurd h hm⟩
  have hGu_supp_len : G_unif.support.length = M' :=
    (ListHelpers.perm_of_nodup_iff G_unif.support_nodup hS'_nd hGu_supp_iff).length_eq
  have hGu_muMin : 1 / (N_Q : Rat) ≤ G_unif.muMin := by
    rcases G_unif.muMin_mem_support with ⟨e₀, he₀, heq⟩
    have he₀_S' : e₀ ∈ S' := (hGu_supp_iff e₀).mp he₀
    have hmu_eq : G_unif.muMin = 1 / (M' : Rat) := by
      rw [heq]; dsimp [G_unif, μ_unif, indicatorConst]; rw [if_pos he₀_S']
    rw [hmu_eq]
    exact rat_one_div_le_one_div hM'_pos (Rat.natCast_le_natCast.mpr hS'_len_le)
  have hGu_val_lt1 : G_unif.val < 1 := by
    by_cases hlt : G_unif.val < 1
    · exact hlt
    · exfalso
      have hle1 := G_unif.val_le_one
      have heq1 : G_unif.val = 1 := by grind
      rcases G_unif.exists_opt_strategy with ⟨s, hs⟩
      rw [heq1] at hs
      rcases hS'_unsat s with ⟨e₀, he₀_S', hfalse⟩
      let diffFn : AtomG → Rat := fun e =>
        μ_unif e - (if G.V e (fun j => s j (e j)) = true then μ_unif e else 0)
      have hdiff_nn : ∀ e : AtomG, 0 ≤ diffFn e := by
        intro e; dsimp [diffFn]; split
        · grind
        · have := hμ_unif_nn e; grind
      have hdiff_e₀ : diffFn e₀ = 1 / (M' : Rat) := by
        dsimp [diffFn, μ_unif, indicatorConst]
        rw [if_pos he₀_S', hfalse]; simp; grind
      have hle_sum : diffFn e₀ ≤ fsum hAtom diffFn :=
        le_fsum_of_nonneg hAtom e₀ hdiff_nn
      have hsum_zero : fsum hAtom diffFn = 0 := by
        dsimp [diffFn]
        rw [fsum_sub, hμ_unif_sum]
        change 1 - G_unif.winProb s = 0
        rw [← hs]; grind
      grind
  -- Step 3: Apply Proposition 5.1 to `G_unif` with bound `M := N_Q`
  let w_bar := syncBoundW k N_Q d
  let p_bar := syncBoundP k N_Q d
  have hw_bar1 : 1 ≤ w_bar := one_le_syncBoundW hNQ
  have hGu_len_le : G_unif.support.length ≤ N_Q := by rw [hGu_supp_len]; exact hS'_len_le
  have hGu_prop := G_unif.parallel_repetition_muMin_bound hGu_val_lt1 hGu_len_le
  have h1NQ_pos : 0 < 1 / (N_Q : Rat) := rat_div_pos (by grind) hNQ_pos
  have h1NQ_le1 : 1 / (N_Q : Rat) ≤ 1 :=
    rat_div_le_one hNQ_pos (Rat.natCast_le_natCast.mpr hNQ)
  let c₀ : Rat := (1 / (N_Q : Rat)) ^ p_bar / (w_bar : Rat)
  have hx0_pos : 0 < (1 / (N_Q : Rat)) ^ p_bar := rat_pow_pos h1NQ_pos p_bar
  have hx0_le1 : (1 / (N_Q : Rat)) ^ p_bar ≤ 1 := rat_pow_le_one (Rat.le_of_lt h1NQ_pos) h1NQ_le1 p_bar
  obtain ⟨hc₀_pos, hc₀_le1, hroot₀⟩ := exp_bound_of_root_bound_general hx0_pos hx0_le1 hw_bar1
  have hGu_decay : ∀ t : Nat, (G_unif.tensorPow t).val ≤ (1 - c₀) ^ t := by
    intro t
    have halg_u := hGu_prop.2.2.1 t
    have hmu_pow : (1 / (N_Q : Rat)) ^ p_bar ≤ G_unif.muMin ^ p_bar :=
      rat_pow_le_pow_left (Rat.le_of_lt h1NQ_pos) hGu_muMin p_bar
    have hmu_le1 : G_unif.muMin ^ p_bar ≤ 1 :=
      rat_pow_le_one (Rat.le_of_lt G_unif.muMin_pos) G_unif.muMin_le_one p_bar
    have hrhs_le : (1 - G_unif.muMin ^ p_bar) ^ t ≤ (1 - (1 / (N_Q : Rat)) ^ p_bar) ^ t :=
      rat_pow_le_pow_left (by grind) (by grind) t
    exact hroot₀ t (Rat.le_trans halg_u hrhs_le)
  -- Step 4: Convex decomposition `G.μ e = θ * μ_unif e + rem e` and binomial splicing
  let θ : Rat := (M' : Rat) * θ_cut
  have hθ_ge : θ_cut ≤ θ := by
    have hM'1_r : (1 : Rat) ≤ (M' : Rat) := Rat.natCast_le_natCast.mpr hM'1
    have : 0 ≤ ((M' : Rat) - 1) * θ_cut := Rat.mul_nonneg (by grind) (Rat.le_of_lt hθ_pos)
    grind
  have hθ_pos' : 0 < θ := by grind
  have hθ_le_half : θ ≤ 1 / 2 := by
    have hM'_le : (M' : Rat) ≤ (N_Q : Rat) := Rat.natCast_le_natCast.mpr hS'_len_le
    have h1 : (M' : Rat) * θ_cut ≤ (N_Q : Rat) * θ_cut := by
      have : 0 ≤ ((N_Q : Rat) - (M' : Rat)) * θ_cut := Rat.mul_nonneg (by grind) (Rat.le_of_lt hθ_pos)
      grind
    have h2 : (N_Q : Rat) * θ_cut = ε / 2 := by dsimp [θ_cut]; grind
    grind
  let aDist : AtomG → Rat := fun e => θ * μ_unif e
  let remDist : AtomG → Rat := fun e => G.μ e - aDist e
  have hrem_nn : ∀ e, 0 ≤ remDist e := by
    intro e
    dsimp [remDist, aDist, μ_unif, indicatorConst]
    by_cases hm : e ∈ S'
    · rw [if_pos hm]
      have hcancel : θ * (1 / (M' : Rat)) = θ_cut := by dsimp [θ]; grind
      rw [hcancel]
      have hh := hS'_heavy e hm
      grind
    · rw [if_neg hm]
      have hnn := G.μ_nonneg e
      grind
  have hrem_sum : fsum hAtom remDist = 1 - θ := by
    dsimp [remDist, aDist]
    rw [fsum_sub, G.μ_sum, fsum_mul_left, hμ_unif_sum]
    grind
  have hsharp_eq : sharpPruningRate k N_Q d * ε = θ_cut * c₀ := by
    dsimp [sharpPruningRate, w_bar, p_bar, θ_cut, c₀]
    rw [rat_one_div_pow, ← rat_natCast_pow]
    grind
  have hmain_sharp : ∀ n : Nat, (G.tensorPow n).val ≤ (1 - sharpPruningRate k N_Q d * ε) ^ n := by
    intro n
    apply ((G.tensorPow n).val_le_iff _).mpr
    intro S_n
    rw [G.tensorPow_winProb_eq_vec n S_n]
    let hVec := FinEnum.finPi (fun _ : Fin n => hAtom)
    let hMask := FinEnum.finPi (fun _ : Fin n => FinEnum.bool)
    let winBool : (Fin n → AtomG) → Bool := fun x =>
      (List.ofFn (fun i : Fin n => i)).all
        (fun i => G.V (x i) (fun j => S_n j (fun t => x t j) i))
    have hprod_expand : ∀ x : Fin n → AtomG,
        (if winBool x = true then finProd (fun i => G.μ (x i)) else 0) =
        fsum hMask (fun M =>
          if winBool x = true
          then finProd (fun i => if M i then aDist (x i) else remDist (x i))
          else 0) := by
      intro x
      by_cases hw : winBool x = true
      · simp only [hw, ↓reduceIte]
        have hmu_split : (fun i : Fin n => G.μ (x i)) =
            (fun i : Fin n => aDist (x i) + remDist (x i)) := by
          funext i; dsimp [remDist]; grind
        rw [hmu_split, finProd_add_eq_sum_mask]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, fsum_zero]
    rw [fsum_congr hVec hprod_expand, fsum_comm hVec hMask]
    have hmask_bound : ∀ M : Fin n → Bool,
        fsum hVec (fun x =>
          if winBool x = true
          then finProd (fun i => if M i then aDist (x i) else remDist (x i))
          else 0) ≤
        finProd (fun i : Fin n => if M i then θ * (1 - c₀) else 1 - θ) := by
      intro M
      let t := (maskInFinEnum M).elems.length
      let s := (maskOutFinEnum M).elems.length
      let eIn := (maskInFinEnum M).toFin
      let eOut := (maskOutFinEnum M).toFin
      let hVecIn := FinEnum.finPi (fun _ : Fin t => hAtom)
      let hVecOut := FinEnum.finPi (fun _ : Fin s => hAtom)
      letI : DecidableEq ((Fin t → AtomG) × (Fin s → AtomG)) :=
        decEqProd (decEqFinArrow (decEqDepFinPi G.decEqQ)) (decEqFinArrow (decEqDepFinPi G.decEqQ))
      let eSplit := splitMaskEquiv M AtomG
      have h_bij := fsum_equiv eSplit hVec (FinEnum.prod hVecIn hVecOut)
        (fun pair =>
          let x := eSplit.invFun pair
          if winBool x = true
          then finProd (fun i => if M i then aDist (x i) else remDist (x i))
          else 0)
      have h_bij_lhs :
          fsum hVec (fun x =>
            if winBool x = true
            then finProd (fun i => if M i then aDist (x i) else remDist (x i))
            else 0) =
          fsum hVec (fun x =>
            let x' := eSplit.invFun (eSplit.toFun x)
            if winBool x' = true
            then finProd (fun i => if M i then aDist (x' i) else remDist (x' i))
            else 0) := by
        apply fsum_congr hVec
        intro x; dsimp only; rw [eSplit.left_inv x]
      rw [h_bij_lhs, h_bij, fsum_prod, fsum_comm hVecIn hVecOut]
      have hout_bound : ∀ xOut : Fin s → AtomG,
          fsum hVecIn (fun xIn =>
            let x := eSplit.invFun (xIn, xOut)
            if winBool x = true
            then finProd (fun i => if M i then aDist (x i) else remDist (x i))
            else 0) ≤
          (θ * (1 - c₀)) ^ t * finProd (fun r => remDist (xOut r)) := by
        intro xOut
        let S_sub : (G_unif.tensorPow t).Strategy :=
          fun pl qIn j =>
            S_n pl ((splitMaskEquiv M (G.Q pl)).invFun (qIn, fun r => xOut r pl))
              (eIn.invFun j).val
        let winBoolSub : (Fin t → AtomG) → Bool := fun xIn =>
          (List.ofFn (fun j : Fin t => j)).all
            (fun j => G.V (xIn j) (fun pl => S_sub pl (fun j' => xIn j' pl) j))
        have h_term_le : ∀ xIn : Fin t → AtomG,
            (let x := eSplit.invFun (xIn, xOut)
             if winBool x = true
             then finProd (fun i => if M i then aDist (x i) else remDist (x i))
             else 0) ≤
            θ ^ t *
              (if winBoolSub xIn = true then finProd (fun j => μ_unif (xIn j)) else 0) *
              finProd (fun r => remDist (xOut r)) := by
          intro xIn
          let x := eSplit.invFun (xIn, xOut)
          have hpair_eq : eSplit.toFun x = (xIn, xOut) := eSplit.right_inv (xIn, xOut)
          have hx_in : ∀ j : Fin t, x (eIn.invFun j).val = xIn j :=
            fun j => congrFun (congrArg Prod.fst hpair_eq) j
          have hx_out : ∀ r : Fin s, x (eOut.invFun r).val = xOut r :=
            fun r => congrFun (congrArg Prod.snd hpair_eq) r
          by_cases hw : winBool x = true
          · have hw_sub : winBoolSub xIn = true := by
              have hall := List.all_eq_true.mp hw
              apply List.all_eq_true.mpr
              intro j _
              let i := (eIn.invFun j).val
              have hi_mem : i ∈ List.ofFn (fun idx : Fin n => idx) := by
                rw [List.mem_ofFn]; exact ⟨i, rfl⟩
              have hwi := hall i hi_mem
              have hx_ij : x i = xIn j := hx_in j
              have hans_eq : (fun pl : Fin k => S_n pl (fun idx => x idx pl) i) =
                  (fun pl : Fin k => S_sub pl (fun j' => xIn j' pl) j) := by
                funext pl
                dsimp [S_sub, i]
                have hq_eq : (fun idx : Fin n => x idx pl) =
                    (splitMaskEquiv M (G.Q pl)).invFun (fun j' => xIn j' pl, fun r => xOut r pl) := by
                  funext idx
                  dsimp [x, eSplit, splitMaskEquiv]
                  by_cases hMidx : M idx = true
                  · rw [dif_pos hMidx, dif_pos hMidx]
                  · rw [dif_neg hMidx, dif_neg hMidx]
                rw [hq_eq]
              rw [← hx_ij, ← hans_eq]
              exact hwi
            change (if winBool x = true
                then finProd (fun i => if M i then aDist (x i) else remDist (x i))
                else 0) ≤
              θ ^ t *
                (if winBoolSub xIn = true then finProd (fun j => μ_unif (xIn j)) else 0) *
                finProd (fun r => remDist (xOut r))
            rw [if_pos hw, if_pos hw_sub]
            have hsplit_p := finProd_split_mask M (fun i => aDist (x i)) (fun i => remDist (x i))
            change finProd (fun i => if M i then aDist (x i) else remDist (x i)) =
              finProd (fun j => aDist (x (eIn.invFun j).val)) *
                finProd (fun r => remDist (x (eOut.invFun r).val)) at hsplit_p
            have hin_eq : finProd (fun j => aDist (x (eIn.invFun j).val)) =
                θ ^ t * finProd (fun j => μ_unif (xIn j)) := by
              have h1 : (fun j : Fin t => aDist (x (eIn.invFun j).val)) =
                  (fun j : Fin t => θ * μ_unif (xIn j)) := by
                funext j; rw [hx_in j]
              rw [h1, finProd_mul_distrib, finProd_const]
            have hout_eq : finProd (fun r => remDist (x (eOut.invFun r).val)) =
                finProd (fun r => remDist (xOut r)) :=
              finProd_congr (fun r => by rw [hx_out r])
            rw [hsplit_p, hin_eq, hout_eq]
            exact Rat.le_refl
          · change (if winBool x = true
                then finProd (fun i => if M i then aDist (x i) else remDist (x i))
                else 0) ≤
              θ ^ t *
                (if winBoolSub xIn = true then finProd (fun j => μ_unif (xIn j)) else 0) *
                finProd (fun r => remDist (xOut r))
            rw [if_neg hw]
            have hθt_nn : 0 ≤ θ ^ t := rat_pow_nonneg (Rat.le_of_lt hθ_pos') t
            have hrem_prod_nn : 0 ≤ finProd (fun r => remDist (xOut r)) :=
              finProd_nonneg (fun r => hrem_nn (xOut r))
            have hmid_nn : 0 ≤ (if winBoolSub xIn = true
                then finProd (fun j => μ_unif (xIn j)) else 0) := by
              split
              · exact finProd_nonneg (fun j => hμ_unif_nn (xIn j))
              · exact Rat.le_refl
            exact Rat.mul_nonneg (Rat.mul_nonneg hθt_nn hmid_nn) hrem_prod_nn
        have hsum_in := fsum_le_fsum hVecIn h_term_le
        have hfactor_in :
            fsum hVecIn (fun xIn =>
              θ ^ t *
                (if winBoolSub xIn = true then finProd (fun j => μ_unif (xIn j)) else 0) *
                finProd (fun r => remDist (xOut r))) =
            θ ^ t * (G_unif.tensorPow t).winProb S_sub * finProd (fun r => remDist (xOut r)) := by
          rw [fsum_mul_right, fsum_mul_left, G_unif.tensorPow_winProb_eq_vec t S_sub]
        rw [hfactor_in] at hsum_in
        have hsub_le : (G_unif.tensorPow t).winProb S_sub ≤ (1 - c₀) ^ t :=
          Rat.le_trans ((G_unif.tensorPow t).winProb_le_val S_sub) (hGu_decay t)
        have hθt_nn : 0 ≤ θ ^ t := rat_pow_nonneg (Rat.le_of_lt hθ_pos') t
        have hrem_prod_nn : 0 ≤ finProd (fun r => remDist (xOut r)) :=
          finProd_nonneg (fun r => hrem_nn (xOut r))
        have hrhs_step :
            θ ^ t * (G_unif.tensorPow t).winProb S_sub * finProd (fun r => remDist (xOut r)) ≤
            (θ * (1 - c₀)) ^ t * finProd (fun r => remDist (xOut r)) := by
          rw [rat_mul_pow θ (1 - c₀) t]
          have hdiff : 0 ≤ θ ^ t * ((1 - c₀) ^ t - (G_unif.tensorPow t).winProb S_sub) *
              finProd (fun r => remDist (xOut r)) :=
            Rat.mul_nonneg (Rat.mul_nonneg hθt_nn (by grind)) hrem_prod_nn
          grind
        exact Rat.le_trans hsum_in hrhs_step
      have hsum_out := fsum_le_fsum hVecOut hout_bound
      rw [fsum_mul_left, fsum_finPi_prod (fun _ => hAtom) (fun _ => remDist)] at hsum_out
      have hconst_rem : (fun _ : Fin s => fsum hAtom remDist) = (fun _ : Fin s => 1 - θ) :=
        funext (fun _ => hrem_sum)
      rw [hconst_rem, finProd_const] at hsum_out
      have hsplit_const := finProd_split_mask M
        (fun _ => θ * (1 - c₀)) (fun _ => 1 - θ)
      change finProd (fun i => if M i then θ * (1 - c₀) else 1 - θ) =
        finProd (fun _ : Fin t => θ * (1 - c₀)) * finProd (fun _ : Fin s => 1 - θ) at hsplit_const
      rw [finProd_const, finProd_const] at hsplit_const
      rwa [← hsplit_const] at hsum_out
    have htotal_mask := fsum_le_fsum hMask hmask_bound
    rw [← finProd_add_eq_sum_mask (fun _ => θ * (1 - c₀)) (fun _ => 1 - θ)] at htotal_mask
    have hsimp_base : (fun _ : Fin n => θ * (1 - c₀) + (1 - θ)) =
        (fun _ : Fin n => 1 - θ * c₀) := by
      funext _; grind
    rw [hsimp_base, finProd_const] at htotal_mask
    have hθc₀_le1 : θ * c₀ ≤ 1 := by
      have : 0 ≤ (1 - θ) + θ * (1 - c₀) :=
        Rat.add_nonneg (by grind) (Rat.mul_nonneg (Rat.le_of_lt hθ_pos') (by grind))
      grind
    have hθcut_le : θ_cut * c₀ ≤ θ * c₀ := by
      have : 0 ≤ (θ - θ_cut) * c₀ := Rat.mul_nonneg (by grind) (Rat.le_of_lt hc₀_pos)
      grind
    have hpow_mono : (1 - θ * c₀) ^ n ≤ (1 - sharpPruningRate k N_Q d * ε) ^ n := by
      rw [hsharp_eq]
      exact rat_pow_le_pow_left (by grind) (by grind) n
    exact Rat.le_trans htotal_mask hpow_mono
  have hmain_pruning : ∀ n : Nat, (G.tensorPow n).val ≤ (1 - pruningRate k N_Q d * ε) ^ n := by
    intro n
    have h1 := hmain_sharp n
    have hle_rate : pruningRate k N_Q d * ε ≤ sharpPruningRate k N_Q d * ε := by
      have : 0 ≤ (sharpPruningRate k N_Q d - pruningRate k N_Q d) * ε :=
        Rat.mul_nonneg (by grind) (Rat.le_of_lt hε_pos)
      grind
    have hsharp_le1 : sharpPruningRate k N_Q d * ε ≤ 1 := by
      have h12 : sharpPruningRate k N_Q d ≤ 1 / 2 := hpr.2.2
      have : 0 ≤ (1 / 2 - sharpPruningRate k N_Q d) * ε :=
        Rat.mul_nonneg (by grind) (Rat.le_of_lt hε_pos)
      grind
    have h2 : (1 - sharpPruningRate k N_Q d * ε) ^ n ≤ (1 - pruningRate k N_Q d * ε) ^ n :=
      rat_pow_le_pow_left (by grind) (by grind) n
    exact Rat.le_trans h1 h2
  refine ⟨hpr.1, hrate_le1, hmain_sharp, hmain_pruning, ?_⟩
  intro δ hδ
  have hce_pos : 0 < pruningRate k N_Q d * ε := Rat.mul_pos hpr.1 hε_pos
  rcases geom_decay_tendsto_zero hce_pos hrate_le1 hδ with ⟨N, hN⟩
  exact ⟨N, fun n hn => rat_lt_of_le_of_lt (hmain_pruning n) (hN n hn)⟩

/-- Alphabet-size-only form of Theorem 1.2 in terms of `N = ∏_j |Q_j|` and `d = max_j |A_j|`,
    completely independent of the distribution `μ` (even its support size `|supp(μ)|`). -/
theorem parallel_repetition_muMin_free_N {k : Nat} (G : Game k) (hval : G.val < 1) :
    let ε : Rat := 1 - G.val
    let N : Nat := FinEnum.finProdNat (fun j => (G.finQ j).elems.length)
    let d : Nat := G.maxAnswerCard
    0 < pruningRate k N d ∧
    pruningRate k N d * ε ≤ 1 ∧
    (∀ n : Nat, (G.tensorPow n).val ≤ (1 - pruningRate k N d * ε) ^ n) := by
  let ε : Rat := 1 - G.val
  let N_Q : Nat := G.support.length
  let N : Nat := FinEnum.finProdNat (fun j => (G.finQ j).elems.length)
  let d : Nat := G.maxAnswerCard
  have hbounds := G.support_length_bounds
  have hN1 : 1 ≤ N := Nat.le_trans hbounds.1 hbounds.2
  have hε_pos : 0 < ε := by dsimp [ε]; grind
  have hε_le1 : ε ≤ 1 := by have := G.val_nonneg; dsimp [ε]; grind
  have hprN := pruningRate_pos_and_le (k := k) (M := N) (d := d) hN1
  have hanti : pruningRate k N d ≤ pruningRate k N_Q d :=
    pruningRate_antitone_M hbounds.1 hbounds.2
  have hmain := parallel_repetition_muMin_free G hval
  have hrate_le : pruningRate k N d * ε ≤ pruningRate k N_Q d * ε := by
    have : 0 ≤ (pruningRate k N_Q d - pruningRate k N d) * ε :=
      Rat.mul_nonneg (by grind) (Rat.le_of_lt hε_pos)
    grind
  refine ⟨hprN.1, Rat.le_trans hrate_le hmain.2.1, ?_⟩
  intro n
  have hpow : (1 - pruningRate k N_Q d * ε) ^ n ≤ (1 - pruningRate k N d * ε) ^ n :=
    rat_pow_le_pow_left (by have := hmain.2.1; grind) (by grind) n
  exact Rat.le_trans (hmain.2.2.2.1 n) hpow

/-- **Conjecture 1.1 (Exponential Parallel Repetition for All `k`)**:
    For every `k : Nat` and every finite `k`-player game `G` with `G.val < 1`, there exists
    `c ∈ (0, 1]` such that `(G.tensorPow n).val ≤ (1 - c)^n` for all `n : Nat`
    and `(G.tensorPow n).val → 0` as `n → ∞`. -/
theorem exponential_parallel_repetition {k : Nat} (G : Game k) (hval : G.val < 1) :
    ∃ c : Rat, 0 < c ∧ c ≤ 1 ∧
      (∀ n : Nat, (G.tensorPow n).val ≤ (1 - c) ^ n) ∧
      (∀ δ : Rat, 0 < δ → ∃ N : Nat, ∀ n : Nat, N ≤ n → (G.tensorPow n).val < δ) := by
  have h := parallel_repetition_muMin_free G hval
  let ε : Rat := 1 - G.val
  have hε_pos : 0 < ε := by dsimp [ε]; grind
  exact ⟨pruningRate k G.support.length G.maxAnswerCard * ε,
    Rat.mul_pos h.1 hε_pos, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end MultiPlayerParallelRepetition
