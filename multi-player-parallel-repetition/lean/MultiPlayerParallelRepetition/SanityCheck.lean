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

public import MultiPlayerParallelRepetition.Game

/-
  MultiPlayerParallelRepetition.SanityCheck
  Non-vacuity checks for the weakly Sidorenko parallel repetition theorems across concrete
  k-player games:
    - 2-player CHSH game (`k = 2`),
    - 3-player Mermin-GHZ parity game (`k = 3`),
    - 4-player Mermin-GHZ parity game (`k = 4`).
-/

@[expose] public section

namespace MultiPlayerParallelRepetition

private theorem fsum_fin2 (g : Fin 2 → Rat) : fsum (FinEnum.fin 2) g = g 0 + g 1 := by
  have hel : (FinEnum.fin 2).elems = [0, 1] := by decide
  simp only [fsum, hel, rsum_cons, rsum_nil]
  grind

private theorem fsum_finPi_succ {n : Nat} {β : Fin (n + 1) → Type}
    (h : ∀ i, FinEnum (β i)) (f : ((i : Fin (n + 1)) → β i) → Rat) :
    fsum (FinEnum.finPi h) f =
      fsum (h 0) (fun x => fsum (FinEnum.finPi (fun i => h i.succ))
        (fun g => f (Fin.cases x g))) := by
  dsimp only [FinEnum.finPi]
  rw [fsum_ofEquiv, fsum_prod]
  rfl

private theorem fsum_finPi_zero {β : Fin 0 → Type} (h : ∀ i, FinEnum (β i))
    (f : ((i : Fin 0) → β i) → Rat) :
    fsum (FinEnum.finPi h) f = f (fun i => Fin.elim0 i) := by
  dsimp only [FinEnum.finPi]
  rw [fsum_ofEquiv, fsum_punit]
  rfl

/-! ### 4-Player Mermin-GHZ Non-Vacuity Check (`k = 4`) -/

def isEven4 (e : Fin 4 → Fin 2) : Bool :=
  ((e 0).val + (e 1).val + (e 2).val + (e 3).val) % 2 == 0

def ghz4Pred (e : Fin 4 → Fin 2) (a : Fin 4 → Fin 2) : Bool :=
  let lhsParity := ((a 0).val + (a 1).val + (a 2).val + (a 3).val) % 2
  let rhsTarget := if (e 0).val + (e 1).val + (e 2).val + (e 3).val == 0 then 0 else 1
  lhsParity == rhsTarget

theorem ghz4_no_perfect_strategy :
    ∀ (b00 b01 b10 b11 b20 b21 b30 b31 : Fin 2),
      let s : Fin 4 → Fin 2 → Fin 2 := fun j q =>
        match j.val, q.val with
        | 0, 0 => b00 | 0, _ => b01
        | 1, 0 => b10 | 1, _ => b11
        | 2, 0 => b20 | 2, _ => b21
        | _, 0 => b30 | _, _ => b31
      (List.ofFn (fun x : Fin 2 => x)).any (fun x0 =>
      (List.ofFn (fun x : Fin 2 => x)).any (fun x1 =>
      (List.ofFn (fun x : Fin 2 => x)).any (fun x2 =>
      (List.ofFn (fun x : Fin 2 => x)).any (fun x3 =>
        let e : Fin 4 → Fin 2 := fun j =>
          match j.val with
          | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
        isEven4 e && !ghz4Pred e (fun j => s j (e j)))))) = true := by
  decide

def ghz4Mu (e : Fin 4 → Fin 2) : Rat :=
  if isEven4 e then (1 : Rat) / 8 else 0

theorem ghz4Mu_nonneg (e : Fin 4 → Fin 2) : 0 ≤ ghz4Mu e := by
  dsimp [ghz4Mu]
  split <;> grind

private theorem ghz4Mu_tuple4 (b0 b1 b2 b3 : Fin 2) :
    ghz4Mu (Fin.cases b0 (Fin.cases b1 (Fin.cases b2 (Fin.cases b3 (fun i => Fin.elim0 i))))) =
      if (b0.val + b1.val + b2.val + b3.val) % 2 == 0 then (1 : Rat) / 8 else 0 := by
  let e : Fin 4 → Fin 2 :=
    Fin.cases b0 (Fin.cases b1 (Fin.cases b2 (Fin.cases b3 (fun i => Fin.elim0 i))))
  have h0 : e 0 = b0 := rfl
  have h1 : e 1 = b1 := by
    dsimp only [e]
    rw [show (1 : Fin 4) = Fin.succ 0 from rfl, Fin.cases_succ]
    rfl
  have h2 : e 2 = b2 := by
    dsimp only [e]
    rw [show (2 : Fin 4) = Fin.succ (Fin.succ 0) from rfl, Fin.cases_succ, Fin.cases_succ]
    rfl
  have h3 : e 3 = b3 := by
    dsimp only [e]
    rw [show (3 : Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
        Fin.cases_succ, Fin.cases_succ, Fin.cases_succ]
    rfl
  change (if ((e 0).val + (e 1).val + (e 2).val + (e 3).val) % 2 == 0 then (1 : Rat) / 8 else 0) = _
  rw [h0, h1, h2, h3]

theorem ghz4Mu_sum :
    fsum (FinEnum.finPi (fun _ : Fin 4 => FinEnum.fin 2)) ghz4Mu = 1 := by
  simp only [fsum_finPi_succ, fsum_finPi_zero, fsum_fin2, ghz4Mu_tuple4]
  simp only [Fin.val_zero, Fin.val_one]
  grind

@[reducible] def ghz4Game : Game 4 where
  Q _ := Fin 2
  decEqQ _ := inferInstance
  finQ _ := FinEnum.fin 2
  inhQ _ := ⟨0⟩
  A _ := Fin 2
  decEqA _ := inferInstance
  finA _ := FinEnum.fin 2
  inhA _ := ⟨0⟩
  μ := ghz4Mu
  μ_nonneg := ghz4Mu_nonneg
  μ_sum := ghz4Mu_sum
  V := ghz4Pred

theorem ghz4Game_val_lt_one : ghz4Game.val < 1 := by
  rcases ghz4Game.exists_opt_strategy with ⟨s, hs_opt⟩
  rw [hs_opt]
  have hcheck := ghz4_no_perfect_strategy
    (s 0 0) (s 0 1) (s 1 0) (s 1 1) (s 2 0) (s 2 1) (s 3 0) (s 3 1)
  simp only [List.any_eq_true, List.mem_ofFn, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
  rcases hcheck with ⟨x0, _, x1, _, x2, _, x3, _, heven, hpred_false⟩
  let eStar : Fin 4 → Fin 2 := fun j =>
    match j.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
  have hans_eq :
      (fun j : Fin 4 =>
        (match j.val, (eStar j).val with
         | 0, 0 => s 0 0 | 0, _ => s 0 1
         | 1, 0 => s 1 0 | 1, _ => s 1 1
         | 2, 0 => s 2 0 | 2, _ => s 2 1
         | _, 0 => s 3 0 | _, _ => s 3 1)) =
      (fun j : Fin 4 => s j (eStar j)) := by
    funext j
    rcases j with ⟨jv, hjv⟩
    have hj_cases : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl
    · rcases x0 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
    · rcases x1 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
    · rcases x2 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
    · rcases x3 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
  rw [hans_eq] at hpred_false
  let hDom := FinEnum.finPi (fun _ : Fin 4 => FinEnum.fin 2)
  letI : DecidableEq (Fin 4 → Fin 2) := decEqFinArrow inferInstance
  have h_ptwise : ∀ e : Fin 4 → Fin 2,
      (if ghz4Game.V e (fun j => s j (e j)) = true then ghz4Game.μ e else 0) +
      (if e = eStar then ghz4Game.μ e else 0) ≤ ghz4Game.μ e := by
    intro e
    by_cases he : e = eStar
    · subst e
      change (if ghz4Pred eStar (fun j => s j (eStar j)) = true then ghz4Mu eStar else 0) +
        (if eStar = eStar then ghz4Mu eStar else 0) ≤ ghz4Mu eStar
      rw [hpred_false]; simp; grind
    · rw [if_neg he]
      split
      · grind
      · have := ghz4Game.μ_nonneg e; grind
  have hsum_le := fsum_le_fsum hDom h_ptwise
  rw [fsum_add, ghz4Game.μ_sum] at hsum_le
  have hsingle : fsum hDom (fun e => if e = eStar then ghz4Game.μ e else 0) = ghz4Game.μ eStar := by
    rw [fsum_eq_single hDom eStar]
    · simp
    · intro e hne; rw [if_neg hne]
  rw [hsingle] at hsum_le
  have hpos_star : 0 < ghz4Game.μ eStar := by
    change 0 < ghz4Mu eStar; dsimp [ghz4Mu]; rw [if_pos heven]; grind
  change ghz4Game.winProb s < 1
  dsimp [Game.winProb]
  grind

theorem ghz4_parallel_repetition :
    let ε : Rat := 1 - ghz4Game.val
    let N_Q : Nat := ghz4Game.support.length
    let d : Nat := ghz4Game.maxAnswerCard
    0 < pruningRate 4 N_Q d ∧
    pruningRate 4 N_Q d * ε ≤ 1 ∧
    (∀ n : Nat, (ghz4Game.tensorPow n).val ≤ (1 - sharpPruningRate 4 N_Q d * ε) ^ n) ∧
    (∀ n : Nat, (ghz4Game.tensorPow n).val ≤ (1 - pruningRate 4 N_Q d * ε) ^ n) ∧
    (∀ δ : Rat, 0 < δ → ∃ N : Nat, ∀ n : Nat, N ≤ n → (ghz4Game.tensorPow n).val < δ) :=
  parallel_repetition_muMin_free ghz4Game ghz4Game_val_lt_one

/-! ### 3-Player Mermin-GHZ Non-Vacuity Check (`k = 3`) -/

def isEven3 (e : Fin 3 → Fin 2) : Bool :=
  ((e 0).val + (e 1).val + (e 2).val) % 2 == 0

def ghz3Pred (e : Fin 3 → Fin 2) (a : Fin 3 → Fin 2) : Bool :=
  let lhsParity := ((a 0).val + (a 1).val + (a 2).val) % 2
  let rhsTarget := if (e 0).val + (e 1).val + (e 2).val == 0 then 0 else 1
  lhsParity == rhsTarget

theorem ghz3_no_perfect_strategy :
    ∀ (b00 b01 b10 b11 b20 b21 : Fin 2),
      let s : Fin 3 → Fin 2 → Fin 2 := fun j q =>
        match j.val, q.val with
        | 0, 0 => b00 | 0, _ => b01
        | 1, 0 => b10 | 1, _ => b11
        | _, 0 => b20 | _, _ => b21
      (List.ofFn (fun x : Fin 2 => x)).any (fun x0 =>
      (List.ofFn (fun x : Fin 2 => x)).any (fun x1 =>
      (List.ofFn (fun x : Fin 2 => x)).any (fun x2 =>
        let e : Fin 3 → Fin 2 := fun j =>
          match j.val with
          | 0 => x0 | 1 => x1 | _ => x2
        isEven3 e && !ghz3Pred e (fun j => s j (e j))))) = true := by
  decide

def ghz3Mu (e : Fin 3 → Fin 2) : Rat :=
  if isEven3 e then (1 : Rat) / 4 else 0

theorem ghz3Mu_nonneg (e : Fin 3 → Fin 2) : 0 ≤ ghz3Mu e := by
  dsimp [ghz3Mu]; split <;> grind

private theorem ghz3Mu_tuple3 (b0 b1 b2 : Fin 2) :
    ghz3Mu (Fin.cases b0 (Fin.cases b1 (Fin.cases b2 (fun i => Fin.elim0 i)))) =
      if (b0.val + b1.val + b2.val) % 2 == 0 then (1 : Rat) / 4 else 0 := by
  let e : Fin 3 → Fin 2 := Fin.cases b0 (Fin.cases b1 (Fin.cases b2 (fun i => Fin.elim0 i)))
  have h0 : e 0 = b0 := rfl
  have h1 : e 1 = b1 := by
    dsimp only [e]; rw [show (1 : Fin 3) = Fin.succ 0 from rfl, Fin.cases_succ]; rfl
  have h2 : e 2 = b2 := by
    dsimp only [e]; rw [show (2 : Fin 3) = Fin.succ (Fin.succ 0) from rfl, Fin.cases_succ, Fin.cases_succ]; rfl
  change (if ((e 0).val + (e 1).val + (e 2).val) % 2 == 0 then (1 : Rat) / 4 else 0) = _
  rw [h0, h1, h2]

theorem ghz3Mu_sum :
    fsum (FinEnum.finPi (fun _ : Fin 3 => FinEnum.fin 2)) ghz3Mu = 1 := by
  simp only [fsum_finPi_succ, fsum_finPi_zero, fsum_fin2, ghz3Mu_tuple3]
  simp only [Fin.val_zero, Fin.val_one]
  grind

@[reducible] def ghz3Game : Game 3 where
  Q _ := Fin 2
  decEqQ _ := inferInstance
  finQ _ := FinEnum.fin 2
  inhQ _ := ⟨0⟩
  A _ := Fin 2
  decEqA _ := inferInstance
  finA _ := FinEnum.fin 2
  inhA _ := ⟨0⟩
  μ := ghz3Mu
  μ_nonneg := ghz3Mu_nonneg
  μ_sum := ghz3Mu_sum
  V := ghz3Pred

theorem ghz3Game_val_lt_one : ghz3Game.val < 1 := by
  rcases ghz3Game.exists_opt_strategy with ⟨s, hs_opt⟩
  rw [hs_opt]
  have hcheck := ghz3_no_perfect_strategy (s 0 0) (s 0 1) (s 1 0) (s 1 1) (s 2 0) (s 2 1)
  simp only [List.any_eq_true, List.mem_ofFn, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
  rcases hcheck with ⟨x0, _, x1, _, x2, _, heven, hpred_false⟩
  let eStar : Fin 3 → Fin 2 := fun j =>
    match j.val with
    | 0 => x0 | 1 => x1 | _ => x2
  have hans_eq :
      (fun j : Fin 3 =>
        (match j.val, (eStar j).val with
         | 0, 0 => s 0 0 | 0, _ => s 0 1
         | 1, 0 => s 1 0 | 1, _ => s 1 1
         | _, 0 => s 2 0 | _, _ => s 2 1)) =
      (fun j : Fin 3 => s j (eStar j)) := by
    funext j
    rcases j with ⟨jv, hjv⟩
    have hj_cases : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · rcases x0 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
    · rcases x1 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
    · rcases x2 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
  rw [hans_eq] at hpred_false
  let hDom := FinEnum.finPi (fun _ : Fin 3 => FinEnum.fin 2)
  letI : DecidableEq (Fin 3 → Fin 2) := decEqFinArrow inferInstance
  have h_ptwise : ∀ e : Fin 3 → Fin 2,
      (if ghz3Game.V e (fun j => s j (e j)) = true then ghz3Game.μ e else 0) +
      (if e = eStar then ghz3Game.μ e else 0) ≤ ghz3Game.μ e := by
    intro e
    by_cases he : e = eStar
    · subst e
      change (if ghz3Pred eStar (fun j => s j (eStar j)) = true then ghz3Mu eStar else 0) +
        (if eStar = eStar then ghz3Mu eStar else 0) ≤ ghz3Mu eStar
      rw [hpred_false]; simp; grind
    · rw [if_neg he]
      split
      · grind
      · have := ghz3Game.μ_nonneg e; grind
  have hsum_le := fsum_le_fsum hDom h_ptwise
  rw [fsum_add, ghz3Game.μ_sum] at hsum_le
  have hsingle : fsum hDom (fun e => if e = eStar then ghz3Game.μ e else 0) = ghz3Game.μ eStar := by
    rw [fsum_eq_single hDom eStar]
    · simp
    · intro e hne; rw [if_neg hne]
  rw [hsingle] at hsum_le
  have hpos_star : 0 < ghz3Game.μ eStar := by
    change 0 < ghz3Mu eStar; dsimp [ghz3Mu]; rw [if_pos heven]; grind
  change ghz3Game.winProb s < 1
  dsimp [Game.winProb]
  grind

theorem ghz3_parallel_repetition :
    let ε : Rat := 1 - ghz3Game.val
    let N_Q : Nat := ghz3Game.support.length
    let d : Nat := ghz3Game.maxAnswerCard
    0 < pruningRate 3 N_Q d ∧
    pruningRate 3 N_Q d * ε ≤ 1 ∧
    (∀ n : Nat, (ghz3Game.tensorPow n).val ≤ (1 - sharpPruningRate 3 N_Q d * ε) ^ n) ∧
    (∀ n : Nat, (ghz3Game.tensorPow n).val ≤ (1 - pruningRate 3 N_Q d * ε) ^ n) ∧
    (∀ δ : Rat, 0 < δ → ∃ N : Nat, ∀ n : Nat, N ≤ n → (ghz3Game.tensorPow n).val < δ) :=
  parallel_repetition_muMin_free ghz3Game ghz3Game_val_lt_one

/-! ### 2-Player CHSH Non-Vacuity Check (`k = 2`) -/

def chsh2Pred (e : Fin 2 → Fin 2) (a : Fin 2 → Fin 2) : Bool :=
  ((a 0).val + (a 1).val) % 2 == (e 0).val * (e 1).val

theorem chsh2_no_perfect_strategy :
    ∀ (b00 b01 b10 b11 : Fin 2),
      let s : Fin 2 → Fin 2 → Fin 2 := fun j q =>
        match j.val, q.val with
        | 0, 0 => b00 | 0, _ => b01
        | _, 0 => b10 | _, _ => b11
      (List.ofFn (fun x : Fin 2 => x)).any (fun x0 =>
      (List.ofFn (fun x : Fin 2 => x)).any (fun x1 =>
        let e : Fin 2 → Fin 2 := fun j =>
          match j.val with
          | 0 => x0 | _ => x1
        !chsh2Pred e (fun j => s j (e j)))) = true := by
  decide

def chsh2Mu (_ : Fin 2 → Fin 2) : Rat := (1 : Rat) / 4

theorem chsh2Mu_nonneg (e : Fin 2 → Fin 2) : 0 ≤ chsh2Mu e := by
  dsimp [chsh2Mu]; grind

theorem chsh2Mu_sum :
    fsum (FinEnum.finPi (fun _ : Fin 2 => FinEnum.fin 2)) chsh2Mu = 1 := by
  simp only [fsum_finPi_succ, fsum_finPi_zero, fsum_fin2]
  dsimp [chsh2Mu]
  grind

@[reducible] def chsh2Game : Game 2 where
  Q _ := Fin 2
  decEqQ _ := inferInstance
  finQ _ := FinEnum.fin 2
  inhQ _ := ⟨0⟩
  A _ := Fin 2
  decEqA _ := inferInstance
  finA _ := FinEnum.fin 2
  inhA _ := ⟨0⟩
  μ := chsh2Mu
  μ_nonneg := chsh2Mu_nonneg
  μ_sum := chsh2Mu_sum
  V := chsh2Pred

theorem chsh2Game_val_lt_one : chsh2Game.val < 1 := by
  rcases chsh2Game.exists_opt_strategy with ⟨s, hs_opt⟩
  rw [hs_opt]
  have hcheck := chsh2_no_perfect_strategy (s 0 0) (s 0 1) (s 1 0) (s 1 1)
  simp only [List.any_eq_true, List.mem_ofFn, Bool.not_eq_true'] at hcheck
  rcases hcheck with ⟨x0, _, x1, _, hpred_false⟩
  let eStar : Fin 2 → Fin 2 := fun j =>
    match j.val with
    | 0 => x0 | _ => x1
  have hans_eq :
      (fun j : Fin 2 =>
        (match j.val, (eStar j).val with
         | 0, 0 => s 0 0 | 0, _ => s 0 1
         | _, 0 => s 1 0 | _, _ => s 1 1)) =
      (fun j : Fin 2 => s j (eStar j)) := by
    funext j
    rcases j with ⟨jv, hjv⟩
    have hj_cases : jv = 0 ∨ jv = 1 := by omega
    rcases hj_cases with rfl | rfl
    · rcases x0 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
    · rcases x1 with ⟨qv, hqv⟩
      have hq : qv = 0 ∨ qv = 1 := by omega
      rcases hq with rfl | rfl <;> rfl
  rw [hans_eq] at hpred_false
  let hDom := FinEnum.finPi (fun _ : Fin 2 => FinEnum.fin 2)
  letI : DecidableEq (Fin 2 → Fin 2) := decEqFinArrow inferInstance
  have h_ptwise : ∀ e : Fin 2 → Fin 2,
      (if chsh2Game.V e (fun j => s j (e j)) = true then chsh2Game.μ e else 0) +
      (if e = eStar then chsh2Game.μ e else 0) ≤ chsh2Game.μ e := by
    intro e
    by_cases he : e = eStar
    · subst e
      change (if chsh2Pred eStar (fun j => s j (eStar j)) = true then chsh2Mu eStar else 0) +
        (if eStar = eStar then chsh2Mu eStar else 0) ≤ chsh2Mu eStar
      rw [hpred_false]; simp; grind
    · rw [if_neg he]
      split
      · grind
      · have := chsh2Game.μ_nonneg e; grind
  have hsum_le := fsum_le_fsum hDom h_ptwise
  rw [fsum_add, chsh2Game.μ_sum] at hsum_le
  have hsingle : fsum hDom (fun e => if e = eStar then chsh2Game.μ e else 0) = chsh2Game.μ eStar := by
    rw [fsum_eq_single hDom eStar]
    · simp
    · intro e hne; rw [if_neg hne]
  rw [hsingle] at hsum_le
  have hpos_star : 0 < chsh2Game.μ eStar := by
    change 0 < chsh2Mu eStar; dsimp [chsh2Mu]; grind
  change chsh2Game.winProb s < 1
  dsimp [Game.winProb]
  grind

theorem chsh2_parallel_repetition :
    let ε : Rat := 1 - chsh2Game.val
    let N_Q : Nat := chsh2Game.support.length
    let d : Nat := chsh2Game.maxAnswerCard
    0 < pruningRate 2 N_Q d ∧
    pruningRate 2 N_Q d * ε ≤ 1 ∧
    (∀ n : Nat, (chsh2Game.tensorPow n).val ≤ (1 - sharpPruningRate 2 N_Q d * ε) ^ n) ∧
    (∀ n : Nat, (chsh2Game.tensorPow n).val ≤ (1 - pruningRate 2 N_Q d * ε) ^ n) ∧
    (∀ δ : Rat, 0 < δ → ∃ N : Nat, ∀ n : Nat, N ≤ n → (chsh2Game.tensorPow n).val < δ) :=
  parallel_repetition_muMin_free chsh2Game chsh2Game_val_lt_one

end MultiPlayerParallelRepetition
