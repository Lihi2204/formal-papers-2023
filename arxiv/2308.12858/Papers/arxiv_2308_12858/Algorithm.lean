module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Salvatierra, Juan G. Colonna, Mario
   Salvatierra Jr., Alcides de C. Amorim Neto, "A note on improving the search of optimal prices in
   envy-free perfect matchings", arXiv:2308.12858, https://arxiv.org/abs/2308.12858. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2308_12858.Foundation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Envy-Free Perfect Matchings: Algorithm `PricesEFPM`, Correctness, and Complexity

Formalization of Section 3 (`\label{sec:algorithm}`, `main.tex:270-356`) and the divergence remark
in Section 5 (`\label{sec:conclusions}`, `main.tex:428`) of Salvatierra, Colonna, Salvatierra,
and Amorim Neto,
*A note on improving the search of optimal prices in envy-free perfect matchings*
(`arXiv:2308.12858`).

## Cost model

Steps 1–5 of `PricesEFPM` (`main.tex:275-288`) are instrumented in `Cslib.Algorithms.Lean.TimeM ℕ`
charging `1` tick per elementary arithmetic/comparison/initialization operation on `n = card ι`
consumers and items:
* Step 1 (construct `𝒰` with `u_{ij} = v'_{ij} - v'_{jj}`): `n²` ticks.
* Step 2 (initialize `y^{(0)} = 0`): `n` ticks.
* Step 3 (compute `y_j^{(1)} = max_k u_{jk}`): `n²` ticks.
* Step 4 (while-loop guard `∃ j, y_j^{(t-1)} < y_j^{(t)}`): `n` ticks per guard check, plus
  `2 n²` ticks per iteration to compute `y_j^{(t+1)} = max_k (y_k^{(t)} + u_{jk})` (`n²` additions
  and `n²` maximum comparisons).
* Step 5 (compute `p_j = v'_{jj} - y_j^{(t)}`): `n` ticks.

## Main definitions

* `whileLoopFuel`: instrumented Step 4 while loop with explicit fuel parameter.
* `stoppingStep`: exact loop index `t ∈ {1, …, n}` at which the stopping condition first holds.
* `pricesEFPM`: full instrumented `PricesEFPM` procedure (`Steps 1–5`, `main.tex:275-288`).
* `worstCasePricesEFPMTime`: closed-form worst-case operation bound `2 n³ + n² + 2 n`.

## Main results

* `theorem_invariant`: **Theorem 3.1 (invariant)** (containing Eq. (5), `main.tex:296-315`).
* `theorem_termination`: **Theorem 3.2 (termination)** (`main.tex:317-326`), proving termination
  via the loop exit condition (never exhausting fuel for any `fuel ≥ n - 1`) in at most `n - 1`
  iterations.
* `theorem_correctness_utilities`: **Theorem 3.3 (correctness for utilities)**
  (containing Eq. (6), `main.tex:327-340`).
* `theorem_correctness_prices`: **Theorem 3.4 (correctness for prices)** (`main.tex:342-347`).
* `pricesEFPM_time_eq`, `pricesEFPM_time_le`, `theorem_time_complexity`, and
  `theorem_worstCase_time_complexity`: **Theorem 3.5 (time complexity)** (`main.tex:350-355`),
  establishing exact and `O(n³)` asymptotic time complexity.
* Concrete intended-domain non-vacuity and sharpness witnesses (`witnessV₃`, `witnessσ₃`,
  attaining the worst-case `n - 1 = 2` iterations and distinct prices `![5, 3, 2]`), plus the
  `2 × 2` suboptimal-matching divergence witness (`suboptimal_diverges`, `main.tex:428`).
-/

public section

namespace Papers.arxiv_2308_12858

open Finset Matrix Filter Asymptotics
open Cslib.Algorithms.Lean

section Procedure

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Instrumented Step 4 while loop of `PricesEFPM` (`main.tex:283`): checks whether
`∃ j, yPrev j < yCurr j` (`n` ticks); if so, computes `yNext j = max_k (yCurr k + U j k)`
(`2 n²` ticks) and continues with decremented `fuel`, returning `(iterationsExecuted, yFinal)`. -/
noncomputable def whileLoopFuel (U : Matrix ι ι ℝ) :
    ℕ → (ι → ℝ) → (ι → ℝ) → TimeM ℕ (ℕ × (ι → ℝ))
  | 0, _, yCurr => do
      TimeM.tick (Fintype.card ι)
      return (0, yCurr)
  | fuel + 1, yPrev, yCurr => do
      TimeM.tick (Fintype.card ι)
      have := Classical.propDecidable (∃ j : ι, yPrev j < yCurr j)
      if ∃ j : ι, yPrev j < yCurr j then
        TimeM.tick (2 * Fintype.card ι * Fintype.card ι)
        let yNext : ι → ℝ := fun j ↦
          Finset.univ.sup' Finset.univ_nonempty fun k ↦ yCurr k + U j k
        let res ← whileLoopFuel U fuel yCurr yNext
        return (res.1 + 1, res.2)
      else
        return (0, yCurr)

/-- The loop index `t ≥ 1` at which the while-loop stopping condition
`¬ ∃ j, y_j^{(t - 1)} < y_j^{(t)}` first holds (or `card ι` if the sequence never stabilizes). -/
noncomputable def stoppingStep (U : Matrix ι ι ℝ) : ℕ :=
  have := Classical.propDecidable (∃ k : ℕ, ∀ j : ι, utilitySeq U (k + 1) j ≤ utilitySeq U k j)
  if h : ∃ k : ℕ, ∀ j : ι, utilitySeq U (k + 1) j ≤ utilitySeq U k j then
    Nat.find h + 1
  else
    Fintype.card ι

/-- The full `PricesEFPM` procedure (`main.tex:275-288`, Steps 1–5), returning the computed price
vector `p` together with its `TimeM ℕ` elementary-operation count. -/
noncomputable def pricesEFPM [DecidableEq ι] (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    TimeM ℕ (ι → ℝ) := do
  let V' := permutedValuation V σ
  -- Step 1: construct matrix U with u_{ij} = v'_{ij} - v'_{jj}
  TimeM.tick (Fintype.card ι * Fintype.card ι)
  let U := utilityMatrix V'
  -- Step 2: initial utility vector y^{(0)} = 0
  TimeM.tick (Fintype.card ι)
  let y0 : ι → ℝ := fun _ ↦ 0
  -- Step 3: first utility vector y_j^{(1)} = max_k u_{jk}
  TimeM.tick (Fintype.card ι * Fintype.card ι)
  let y1 : ι → ℝ := fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ U j k
  -- Step 4: while loop
  let res ← whileLoopFuel U (Fintype.card ι - 1) y0 y1
  -- Step 5: set prices p_j = v'_{jj} - y_j^{(t)}
  TimeM.tick (Fintype.card ι)
  return fun j ↦ V' j j - res.2 j

/-- Closed-form worst-case elementary-operation bound `2 n³ + n² + 2 n` for `pricesEFPM`. -/
def worstCasePricesEFPMTime (n : ℕ) : ℕ :=
  2 * n ^ 3 + n ^ 2 + 2 * n

private theorem whileLoopFuel_time_le (U : Matrix ι ι ℝ) :
    ∀ (fuel : ℕ) (yPrev yCurr : ι → ℝ),
      (whileLoopFuel U fuel yPrev yCurr).time ≤
        (fuel + 1) * Fintype.card ι + fuel * (2 * Fintype.card ι * Fintype.card ι)
  | 0, yPrev, yCurr => by
    simp [whileLoopFuel]
  | fuel + 1, yPrev, yCurr => by
    unfold whileLoopFuel
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have ih := whileLoopFuel_time_le U fuel yCurr
        (fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ yCurr k + U j k)
      linarith
    · simp only [TimeM.time_pure, add_zero]
      have h1 : Fintype.card ι ≤ (fuel + 1 + 1) * Fintype.card ι :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega

private theorem whileLoopFuel_utilitySeq_aux (U : Matrix ι ι ℝ)
    (hstop : ∃ m : ℕ, ∀ j : ι, utilitySeq U (m + 1) j ≤ utilitySeq U m j) :
    let k₀ := Nat.find hstop
    ∀ (d : ℕ) (k fuel : ℕ), k + d = k₀ → d ≤ fuel →
      (whileLoopFuel U fuel (utilitySeq U k) (utilitySeq U (k + 1))).ret =
        (d, utilitySeq U (k₀ + 1)) ∧
      (whileLoopFuel U fuel (utilitySeq U k) (utilitySeq U (k + 1))).time =
        (d + 1) * Fintype.card ι + d * (2 * Fintype.card ι * Fintype.card ι) := by
  intro k₀ d
  induction d with
  | zero =>
    intro k fuel hk _
    have hkeq : k = k₀ := by omega
    subst hkeq
    have hle : ∀ j : ι, utilitySeq U (k₀ + 1) j ≤ utilitySeq U k₀ j := Nat.find_spec hstop
    have hnot : ¬ ∃ j : ι, utilitySeq U k₀ j < utilitySeq U (k₀ + 1) j := by
      push Not
      exact hle
    cases fuel with
    | zero =>
      simp [whileLoopFuel]
    | succ fuel' =>
      unfold whileLoopFuel
      simp [hnot]
  | succ d ih =>
    intro k fuel hk hfuel
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hklt : k < k₀ := by omega
    have hex : ∃ j : ι, utilitySeq U k j < utilitySeq U (k + 1) j := by
      have hmin := Nat.find_min hstop hklt
      push Not at hmin
      exact hmin
    have hrec := ih (k + 1) fuel' (by omega) (by omega)
    unfold whileLoopFuel
    simp only [hex, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
      TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have hnext :
        (fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ utilitySeq U (k + 1) l + U j l) =
          utilitySeq U (k + 2) := by
      funext j
      exact (utilitySeq_succ U (k + 1) j).symm
    rw [hnext, hrec.1, hrec.2]
    refine ⟨rfl, ?_⟩
    ring

end Procedure

/-! ### Section 3 Correctness and Complexity Theorems -/

section CorrectnessAndComplexity

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Theorem 3.1 (invariant)** (Eq. (5), `main.tex:296-315`): for
every `t ∈ ℕ` and all `j, k ∈ ι` (in particular, all `j ≠ k`),
`y_j^{(t+1)} ≥ y_k^{(t)} + u_{jk}`. -/
theorem theorem_invariant (U : Matrix ι ι ℝ) (t : ℕ) (j k : ι) :
    utilitySeq U t k + U j k ≤ utilitySeq U (t + 1) j :=
  add_le_utilitySeq_succ U t j k

/-- Helper relating `stoppingStep` to `Nat.find` for a maximum-weight perfect matching. -/
private theorem stoppingStep_spec [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    let U := utilityMatrix (permutedValuation V σ)
    ∃ hstop : ∃ m : ℕ, ∀ j : ι, utilitySeq U (m + 1) j ≤ utilitySeq U m j,
      stoppingStep U = Nat.find hstop + 1 ∧
      Nat.find hstop ≤ Fintype.card ι - 1 ∧
      (∀ j : ι, utilitySeq U (stoppingStep U) j = utilitySeq U (stoppingStep U - 1) j) ∧
      (∀ t ≥ stoppingStep U - 1, ∀ j : ι, utilitySeq U t j = optimalUtilities V σ j) := by
  intro U
  have hdiag : ∀ j, U j j = 0 := utilityMatrix_diag (permutedValuation V σ)
  have hstop : ∃ m : ℕ, ∀ j : ι, utilitySeq U (m + 1) j ≤ utilitySeq U m j :=
    ⟨Fintype.card ι - 1, fun j ↦ ((theorem_converge hσ).2 (Fintype.card ι - 1) le_rfl j).le⟩
  have hstep_eq : stoppingStep U = Nat.find hstop + 1 := by
    simp only [stoppingStep, hstop, ↓reduceDIte]
  have hfind_le : Nat.find hstop ≤ Fintype.card ι - 1 :=
    Nat.find_min' hstop fun j ↦ ((theorem_converge hσ).2 (Fintype.card ι - 1) le_rfl j).le
  have hstab : ∀ j : ι, utilitySeq U (Nat.find hstop + 1) j = utilitySeq U (Nat.find hstop) j :=
    fun j ↦ le_antisymm (Nat.find_spec hstop j) (utilitySeq_le_succ hdiag (Nat.find hstop) j)
  have hconst := utilitySeq_eq_of_eq_succ hstab
  have hopt : ∀ j : ι, utilitySeq U (Nat.find hstop) j = optimalUtilities V σ j := fun j ↦ by
    rw [optimalUtilities_apply]
    exact (hconst (Fintype.card ι - 1) hfind_le j).symm
  refine ⟨hstop, hstep_eq, hfind_le, fun j ↦ ?_, fun t ht j ↦ ?_⟩
  · simpa only [hstep_eq, Nat.add_sub_cancel] using hstab j
  · rw [hstep_eq, Nat.add_sub_cancel] at ht
    rw [hconst t ht j, hopt j]

/-- **Theorem 3.2 (termination)** (`main.tex:317-326`): for a maximum-weight perfect matching `σ`,
the while loop stops via its exit condition in at most `n - 1` iterations (`stoppingStep U ∈
{1, …, n}`). In particular, for *every* `fuel ≥ n - 1`, `whileLoopFuel` returns the exact same
iteration count `stoppingStep U - 1 ≤ n - 1` and final vector `y^{(stoppingStep U)}` without
exhausting fuel. -/
theorem theorem_termination [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    1 ≤ stoppingStep (utilityMatrix (permutedValuation V σ)) ∧
    stoppingStep (utilityMatrix (permutedValuation V σ)) ≤ Fintype.card ι ∧
    stoppingStep (utilityMatrix (permutedValuation V σ)) - 1 ≤ Fintype.card ι - 1 ∧
    ∀ fuel ≥ Fintype.card ι - 1,
      (whileLoopFuel (utilityMatrix (permutedValuation V σ)) fuel
          (utilitySeq (utilityMatrix (permutedValuation V σ)) 0)
          (utilitySeq (utilityMatrix (permutedValuation V σ)) 1)).ret =
        (stoppingStep (utilityMatrix (permutedValuation V σ)) - 1,
          utilitySeq (utilityMatrix (permutedValuation V σ))
            (stoppingStep (utilityMatrix (permutedValuation V σ)))) ∧
      (whileLoopFuel (utilityMatrix (permutedValuation V σ)) fuel
          (utilitySeq (utilityMatrix (permutedValuation V σ)) 0)
          (utilitySeq (utilityMatrix (permutedValuation V σ)) 1)).ret.1 ≤ Fintype.card ι - 1 := by
  set U := utilityMatrix (permutedValuation V σ)
  obtain ⟨hstop, hstep_eq, hfind_le, _, _⟩ := stoppingStep_spec hσ
  change stoppingStep U = Nat.find hstop + 1 at hstep_eq
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨by omega, by omega, by omega, fun fuel hfuel ↦ ?_⟩
  have haux := whileLoopFuel_utilitySeq_aux U hstop (Nat.find hstop) 0 fuel (zero_add _)
    (le_trans hfind_le hfuel)
  have hret :
      (whileLoopFuel U fuel (utilitySeq U 0) (utilitySeq U 1)).ret =
        (stoppingStep U - 1, utilitySeq U (stoppingStep U)) := by
    rw [hstep_eq, Nat.add_sub_cancel]
    exact haux.1
  exact ⟨hret, by rw [hret]; omega⟩

/-- **Theorem 3.3 (correctness for utilities)** (Eq. (6),
`main.tex:327-340`): at the end of the while loop (`t = stoppingStep U ∈ {1, …, n}`), the returned
utility vector equals `y^{(t)} = optimalUtilities V σ` and satisfies
`y_j^{(t)} ≥ y_k^{(t)} + u_{jk}` for all `j ≠ k`. -/
theorem theorem_correctness_utilities [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    1 ≤ stoppingStep (utilityMatrix (permutedValuation V σ)) ∧
    stoppingStep (utilityMatrix (permutedValuation V σ)) ≤ Fintype.card ι ∧
    (whileLoopFuel (utilityMatrix (permutedValuation V σ)) (Fintype.card ι - 1)
        (utilitySeq (utilityMatrix (permutedValuation V σ)) 0)
        (utilitySeq (utilityMatrix (permutedValuation V σ)) 1)).ret.2 =
      utilitySeq (utilityMatrix (permutedValuation V σ))
        (stoppingStep (utilityMatrix (permutedValuation V σ))) ∧
    utilitySeq (utilityMatrix (permutedValuation V σ))
        (stoppingStep (utilityMatrix (permutedValuation V σ))) = optimalUtilities V σ ∧
    ∀ j k : ι, j ≠ k →
      utilitySeq (utilityMatrix (permutedValuation V σ))
          (stoppingStep (utilityMatrix (permutedValuation V σ))) k +
        utilityMatrix (permutedValuation V σ) j k ≤
      utilitySeq (utilityMatrix (permutedValuation V σ))
          (stoppingStep (utilityMatrix (permutedValuation V σ))) j := by
  set U := utilityMatrix (permutedValuation V σ)
  set t := stoppingStep U
  obtain ⟨_, _, _, hstab, hconst⟩ := stoppingStep_spec hσ
  have hterm := theorem_termination hσ
  have hret := (hterm.2.2.2 (Fintype.card ι - 1) le_rfl).1
  have hy_eq : utilitySeq U t = optimalUtilities V σ := by
    funext j
    exact hconst t (Nat.sub_le t 1) j
  refine ⟨hterm.1, hterm.2.1, by rw [hret], hy_eq, fun j k _ ↦ ?_⟩
  have hprev : utilitySeq U (t - 1) k + U j k ≤ utilitySeq U t j := by
    have hsucc : t - 1 + 1 = t := Nat.sub_add_cancel hterm.1
    simpa only [hsucc] using theorem_invariant U (t - 1) j k
  rwa [← hstab k] at hprev

/-- **Theorem 3.4 (correctness for prices)** (`main.tex:342-347`): for a nonnegative valuation
matrix `V` and maximum-weight perfect matching `σ`, `pricesEFPM V σ` returns `optimalPrices V σ`,
which is an envy-free price vector supporting `σ`, dominates every envy-free price vector
componentwise, and maximizes the seller's revenue. -/
theorem theorem_correctness_prices [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : ∀ i j, 0 ≤ V i j)
    {σ : Equiv.Perm ι} (hσ : IsMaxWeightMatching V σ) :
    (pricesEFPM V σ).ret = optimalPrices V σ ∧
    IsEnvyFreePerfectMatching V (pricesEFPM V σ).ret σ ∧
    (∀ q : ι → ℝ, IsEnvyFreePricing V q → ∀ j : ι, q j ≤ (pricesEFPM V σ).ret j) ∧
    IsRevenueOptimalEnvyFreePricing V (pricesEFPM V σ).ret := by
  have hutil := theorem_correctness_utilities hσ
  have hret_eq : (pricesEFPM V σ).ret = optimalPrices V σ := by
    unfold pricesEFPM
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hy0 : (fun _ : ι ↦ (0 : ℝ)) = utilitySeq (utilityMatrix (permutedValuation V σ)) 0 := by
      funext j; exact (utilitySeq_zero _ j).symm
    have hy1 :
        (fun j : ι ↦
          Finset.univ.sup' Finset.univ_nonempty fun k ↦
            utilityMatrix (permutedValuation V σ) j k) =
          utilitySeq (utilityMatrix (permutedValuation V σ)) 1 := by
      funext j
      exact (utilitySeq_one _ j).symm
    rw [hy0, hy1, hutil.2.2.1, hutil.2.2.2.1]
    exact (optimalPrices_eq V σ).symm
  rw [hret_eq]
  exact ⟨rfl, theorem_max_prices hV hσ⟩

/-- Exact elementary-operation count of `pricesEFPM V σ` for a maximum-weight perfect matching `σ`:
`2 * stoppingStep U * n² + (stoppingStep U + 2) * n`. -/
theorem pricesEFPM_time_eq [DecidableEq ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (hσ : IsMaxWeightMatching V σ) :
    (pricesEFPM V σ).time =
      2 * stoppingStep (utilityMatrix (permutedValuation V σ)) * (Fintype.card ι) ^ 2 +
        (stoppingStep (utilityMatrix (permutedValuation V σ)) + 2) * Fintype.card ι := by
  set U := utilityMatrix (permutedValuation V σ)
  obtain ⟨hstop, hstep_eq, hfind_le, _, _⟩ := stoppingStep_spec hσ
  unfold pricesEFPM
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hy0 : (fun _ : ι ↦ (0 : ℝ)) = utilitySeq U 0 := by
    funext j; exact (utilitySeq_zero U j).symm
  have hy1 :
      (fun j : ι ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ U j k) = utilitySeq U 1 := by
    funext j
    exact (utilitySeq_one U j).symm
  rw [hy0, hy1]
  have haux := whileLoopFuel_utilitySeq_aux U hstop (Nat.find hstop) 0 (Fintype.card ι - 1)
    (zero_add _) hfind_le
  rw [haux.2, hstep_eq]
  ring

/-- Universal cubic operation upper bound for `pricesEFPM V σ` on any `n × n` instance (`n ≥ 1`):
`(pricesEFPM V σ).time ≤ 2 n³ + n² + 2 n ≤ 5 n³` (`main.tex:350-355`). -/
theorem pricesEFPM_time_le [DecidableEq ι] (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    (pricesEFPM V σ).time ≤ worstCasePricesEFPMTime (Fintype.card ι) ∧
    (pricesEFPM V σ).time ≤ 5 * (Fintype.card ι) ^ 3 := by
  set n := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  have hwhile := whileLoopFuel_time_le (utilityMatrix (permutedValuation V σ)) (n - 1)
    (fun _ ↦ 0)
    (fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
      utilityMatrix (permutedValuation V σ) j k)
  have htime :
      (pricesEFPM V σ).time ≤
        n * n + n + n * n + ((n - 1 + 1) * n + (n - 1) * (2 * n * n)) + n := by
    unfold pricesEFPM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    linarith
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hmul : (n - 1) * (2 * n * n) + 2 * n * n = 2 * n ^ 3 := by
    zify [hn]
    ring
  have hworst : (pricesEFPM V σ).time ≤ worstCasePricesEFPMTime n := by
    unfold worstCasePricesEFPMTime
    rw [hsub] at htime
    nlinarith
  refine ⟨hworst, le_trans hworst ?_⟩
  unfold worstCasePricesEFPMTime
  have h1 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h2 : n ≤ n ^ 3 := by nlinarith
  linarith

/-- **Theorem 3.5 (time complexity, worst-case bound)** (`main.tex:350-355`):
the worst-case operation bound `worstCasePricesEFPMTime n` is `O(n³)` as `n → ∞`. -/
theorem theorem_worstCase_time_complexity :
    (fun n : ℕ ↦ (worstCasePricesEFPMTime n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  unfold worstCasePricesEFPMTime
  push_cast
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- **Theorem 3.5 (time complexity)** (`main.tex:350-355`): for any family of `n × n` instances
`(V n, σ n)` (`n ≥ 1`), the elementary-operation count of `pricesEFPM` runs in `O(n³)` time. -/
theorem theorem_time_complexity
    (V : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (σ : ∀ n : ℕ, Equiv.Perm (Fin (n + 1))) :
    (fun n : ℕ ↦ ((pricesEFPM (V n) (σ n)).time : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 3) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards with n
  have hle : (pricesEFPM (V n) (σ n)).time ≤ 5 * (Fintype.card (Fin (n + 1))) ^ 3 :=
    (pricesEFPM_time_le (V n) (σ n)).2
  rw [Fintype.card_fin] at hle
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hle

end CorrectnessAndComplexity

/-! ### Non-Degenerate Intended-Domain Witnesses and Suboptimal Divergence -/

section Witnesses

/-- Concrete `3 × 3` nonnegative valuation matrix used as a non-degenerate joint-hypothesis
witness: buyer `0` is matched to item `1`, buyer `1` to item `0`, and buyer `2` to item `2`,
requiring the full `n - 1 = 2` iterations of `PricesEFPM`. -/
def witnessV₃ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => 5
    | 0, 2 => 4
    | 1, 0 => 10
    | 1, 1 => 8
    | 1, 2 => 3
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 2
    | _, _ => 0

/-- Non-identity maximum-weight perfect matching `σ₃ = swap 0 1` for `witnessV₃`. -/
def witnessσ₃ : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1

/-- `witnessσ₃` is a nontrivial (non-identity) matching. -/
theorem witnessσ₃_ne_one : witnessσ₃ ≠ 1 := by
  intro h
  have h0 : witnessσ₃ 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun f ↦ f 0) h
  norm_num [witnessσ₃] at h0

/-- All valuations of `witnessV₃` are nonnegative. -/
theorem witnessV₃_nonneg (i j : Fin 3) : 0 ≤ witnessV₃ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [witnessV₃]

private theorem witnessσ₃_apply_zero : witnessσ₃ 0 = 1 := by decide

private theorem witnessσ₃_apply_one : witnessσ₃ 1 = 0 := by decide

private theorem witnessσ₃_apply_two : witnessσ₃ 2 = 2 := by decide

private theorem witnessσ₃_symm : witnessσ₃.symm = witnessσ₃ :=
  Equiv.symm_swap (0 : Fin 3) 1

/-- `witnessσ₃` is a maximum-weight perfect matching for `witnessV₃` (with social welfare `17`). -/
theorem witnessσ₃_isMaxWeightMatching : IsMaxWeightMatching witnessV₃ witnessσ₃ := by
  rw [isMaxWeightMatching_iff]
  intro τ
  have hσval : matchingWeight witnessV₃ witnessσ₃ = 17 := by
    simp only [matchingWeight_eq_sum, Fin.sum_univ_three, witnessσ₃_apply_zero,
      witnessσ₃_apply_one, witnessσ₃_apply_two, witnessV₃, Matrix.of_apply]
    norm_num
  rw [hσval, matchingWeight_eq_sum, Fin.sum_univ_three]
  have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have h02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  generalize ha : τ 0 = a at h01 h02
  generalize hb : τ 1 = b at h01 h12
  generalize hc : τ 2 = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [witnessV₃] <;> norm_num

private theorem fin3_sup'_eq (f : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (max (f 0) (f 1)) (f 2) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
      (Finset.le_sup' f (Finset.mem_univ 2))

private theorem fin2_sup'_eq (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

/-- Exact trajectory of `utilitySeq` on `(witnessV₃, witnessσ₃)`:
`y^{(0)} = (0, 0, 0)`, `y^{(1)} = (3, 2, 0)`, `y^{(2)} = (5, 2, 0)`, `y^{(3)} = (5, 2, 0)`,
witnessing sharpness of the `n - 1 = 2` step convergence bound (Theorems 2.4 and 3.2) and
distinct first-convergence times `0, 1, 2` for buyers `2, 1, 0` (Corollary 2.6). -/
theorem witness_trajectory :
    utilitySeq (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) 0 = ![0, 0, 0] ∧
    utilitySeq (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) 1 = ![3, 2, 0] ∧
    utilitySeq (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) 2 = ![5, 2, 0] ∧
    utilitySeq (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) 3 = ![5, 2, 0] := by
  set U := utilityMatrix (permutedValuation witnessV₃ witnessσ₃)
  have hU : ∀ i j : Fin 3, U i j = witnessV₃ (witnessσ₃ i) j -
      witnessV₃ (witnessσ₃ j) j := fun i j ↦ by
    simp [U, witnessσ₃_symm]
  have h0 : utilitySeq U 0 = ![0, 0, 0] := by
    funext j; fin_cases j <;> simp
  have h1 : utilitySeq U 1 = ![3, 2, 0] := by
    funext j
    rw [utilitySeq_one, fin3_sup'_eq]
    fin_cases j <;>
      simp [hU, witnessσ₃_apply_zero, witnessσ₃_apply_one, witnessσ₃_apply_two, witnessV₃] <;>
      norm_num
  have h2 : utilitySeq U 2 = ![5, 2, 0] := by
    funext j
    rw [utilitySeq_succ, fin3_sup'_eq, h1]
    fin_cases j <;>
      simp [hU, witnessσ₃_apply_zero, witnessσ₃_apply_one, witnessσ₃_apply_two, witnessV₃] <;>
      norm_num
  have h3 : utilitySeq U 3 = ![5, 2, 0] := by
    funext j
    rw [utilitySeq_succ, fin3_sup'_eq, h2]
    fin_cases j <;>
      simp [hU, witnessσ₃_apply_zero, witnessσ₃_apply_one, witnessσ₃_apply_two, witnessV₃] <;>
      norm_num
  exact ⟨h0, h1, h2, h3⟩

/-- Concrete joint-hypothesis non-vacuity and sharpness witness for `PricesEFPM`:
on `(witnessV₃, witnessσ₃)`, the algorithm terminates in `2 = n - 1` iterations, returns the
envy-free revenue-optimal price vector `![5, 3, 2]` with total revenue `10`, and executes in
`69 ≤ 5 * 3³ = 135` elementary operations. -/
theorem witness_pricesEFPM :
    (pricesEFPM witnessV₃ witnessσ₃).ret = ![5, 3, 2] ∧
    revenue (pricesEFPM witnessV₃ witnessσ₃).ret = 10 ∧
    IsEnvyFreePerfectMatching witnessV₃ ![5, 3, 2] witnessσ₃ ∧
    IsRevenueOptimalEnvyFreePricing witnessV₃ ![5, 3, 2] ∧
    stoppingStep (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) = 3 := by
  have hcorr := theorem_correctness_prices witnessV₃_nonneg witnessσ₃_isMaxWeightMatching
  have htraj := witness_trajectory
  have hopt : optimalPrices witnessV₃ witnessσ₃ = ![5, 3, 2] := by
    funext j
    simp only [optimalPrices_apply, optimalUtilities_apply, Fintype.card_fin, Nat.reduceSub,
      htraj.2.2.1, permutedValuation_apply, witnessσ₃_symm]
    fin_cases j <;>
      simp [witnessσ₃_apply_zero, witnessσ₃_apply_one, witnessσ₃_apply_two, witnessV₃] <;>
      norm_num
  have hret : (pricesEFPM witnessV₃ witnessσ₃).ret = ![5, 3, 2] := hcorr.1.trans hopt
  have hrev : revenue (pricesEFPM witnessV₃ witnessσ₃).ret = 10 := by
    rw [hret, revenue_eq_sum, Fin.sum_univ_three]
    norm_num
  have hstop_eq : stoppingStep (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) = 3 := by
    obtain ⟨_, _, _, hstab, _⟩ := stoppingStep_spec witnessσ₃_isMaxWeightMatching
    have hterm := theorem_termination witnessσ₃_isMaxWeightMatching
    have hle3 : stoppingStep (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) ≤ 3 := by
      simpa only [Fintype.card_fin] using hterm.2.1
    have hne1 : stoppingStep (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) ≠ 1 := by
      intro h1
      have h0 := hstab 0
      rw [h1, htraj.1, htraj.2.1] at h0
      norm_num at h0
    have hne2 : stoppingStep (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) ≠ 2 := by
      intro h2
      have h0 := hstab 0
      rw [h2, htraj.2.1, htraj.2.2.1] at h0
      norm_num at h0
    match hval : stoppingStep (utilityMatrix (permutedValuation witnessV₃ witnessσ₃)) with
    | 0 => exact absurd (hval ▸ hterm.1) (by decide)
    | 1 => exact absurd hval hne1
    | 2 => exact absurd hval hne2
    | 3 => rfl
    | _ + 4 => exact absurd (hval ▸ hle3) (by omega)
  refine ⟨hret, hrev, hret ▸ hcorr.2.1, hret ▸ hcorr.2.2.2, hstop_eq⟩

/-- Concrete `2 × 2` valuation matrix illustrating the Section 5 remark (`main.tex:428`) that an
approximate (non-optimal) perfect matching violates Corollary 2.2 and causes the unbounded while
loop of `PricesEFPM` to diverge indefinitely. -/
def suboptimalV₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- The identity matching is strictly suboptimal for `suboptimalV₂` (weight `0 < 2`). -/
theorem suboptimal_not_isMaxWeightMatching :
    ¬ IsMaxWeightMatching suboptimalV₂ (1 : Equiv.Perm (Fin 2)) := by
  intro h
  have hle := h.le (Equiv.swap (0 : Fin 2) 1)
  simp only [matchingWeight_eq_sum, Fin.sum_univ_two, suboptimalV₂, Matrix.of_apply,
    Equiv.Perm.coe_one, id_eq, ↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right] at hle
  norm_num at hle

/-- With the suboptimal identity matching on `suboptimalV₂`, the utility iterates satisfy
`y_j^{(t)} = t` for every `t ∈ ℕ` and `j ∈ Fin 2`. -/
theorem suboptimal_utilitySeq_eq (t : ℕ) (j : Fin 2) :
    utilitySeq (utilityMatrix (permutedValuation suboptimalV₂ 1)) t j = t := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [utilitySeq_succ, fin2_sup'_eq, ih 0, ih 1]
    have hsymm : (1 : Equiv.Perm (Fin 2)).symm = 1 := rfl
    fin_cases j <;> simp [hsymm, suboptimalV₂]

/-- Sharpness of the exact-optimality hypothesis (`main.tex:428`): with the suboptimal identity
matching on `suboptimalV₂`, the while-loop continuation guard `∃ j, y_j^{(t)} < y_j^{(t+1)}` holds
at every step `t ∈ ℕ`, so the unbounded loop never terminates. -/
theorem suboptimal_diverges (t : ℕ) :
    ∃ j : Fin 2,
      utilitySeq (utilityMatrix (permutedValuation suboptimalV₂ 1)) t j <
        utilitySeq (utilityMatrix (permutedValuation suboptimalV₂ 1)) (t + 1) j := by
  refine ⟨0, ?_⟩
  rw [suboptimal_utilitySeq_eq t 0, suboptimal_utilitySeq_eq (t + 1) 0]
  push_cast
  linarith

end Witnesses

end Papers.arxiv_2308_12858
