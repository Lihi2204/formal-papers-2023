module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Lin, Shaowei Cai, Mengchuan Zou, and Jinkun Lin, "New Characterizations and Efficient Local
Search for General Integer Linear Programming", arXiv:2305.00188v1,
https://arxiv.org/abs/2305.00188. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.PrimalIntegral

import Mathlib.Tactic.Linarith

/-!
# Solver Evaluation Metrics: `#feas`, `#win`, Primal Gap, and Primal Integral

This module formalizes the three solver evaluation metrics in Section 7.1.4 of Lin, Cai, Zou, and
Lin, *New Characterizations and Efficient Local Search for General Integer Linear Programming*
(`arXiv:2305.00188v1`, `elsarticle-template-num-names.tex`, lines 764–797):

1. **Feasible-instance count `#feas`** (`countFeasible`): the number of benchmark instances on which
   a solver finds a feasible solution within the time limit, bounded by `S.card`
   (`countFeasible_le_card`).
2. **Winning-instance count `#win`** (`isBestSolverOn`, `countWins`): the number of benchmark
   instances on which a solver achieves the best objective value among all tested solvers, counting
   ties for all winning solvers (`isBestSolverOn_of_eq`) and counting no winner when all solvers
   fail to find a feasible solution (`not_isBestSolverOn_of_all_none`,
   `countWins_eq_zero_of_all_none`), bounded by `instances.card` (`countWins_le_card`) and by
   `#feas` (`countWins_le_countFeasible`).
3. **Primal gap $\gamma$, primal gap function $p(t)$, and primal integral $P(T)$**: 1:1 recall of
   `primalGap`, `primalGapFun`, `primalIntegral`, `primalIntegralSum`, and
   `benchmarkPrimalIntegral` from `PaperLib.Optimization.IntegerProgramming.PrimalIntegral`,
   together with nonnegativity, $[0, 1]$ bounds, zero characterization, monotonicity, antitonicity
   under improving incumbents, the exact piecewise-constant step-sum formula
   `primalIntegral_eq_sum`, benchmark monotonicity `benchmarkPrimalIntegral_mono`, and the concrete
   evaluation witness `primalIntegral_example_witness`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_00188

open Optimization.IntegerProgramming

/-! ### Solver count metrics `#feas` and `#win` (Section 7.1.4, items (1)–(2)) -/

/-- Number of benchmark instances `#feas` in `S` for which a solver finds a feasible solution
within the time limit (Section 7.1.4, item (1)). -/
def countFeasible {ι : Type*} (S : Finset ι) (foundFeasible : ι → Bool) : ℕ :=
  (S.filter fun k ↦ foundFeasible k = true).card

/-- Definitional equality for `countFeasible`. -/
lemma countFeasible_def {ι : Type*} (S : Finset ι) (foundFeasible : ι → Bool) :
    countFeasible S foundFeasible = (S.filter fun k ↦ foundFeasible k = true).card := by
  simp [countFeasible]

/-- The feasible-instance count `#feas` never exceeds the total number of benchmark instances. -/
theorem countFeasible_le_card {ι : Type*} (S : Finset ι) (foundFeasible : ι → Bool) :
    countFeasible S foundFeasible ≤ S.card :=
  Finset.card_filter_le _ _

/-- Predicate expressing that solver `s` finds the best (minimum) objective value among all
tested solvers in `solvers` on instance `k` within the time limit (Section 7.1.4, item (2)). -/
def isBestSolverOn {ι σ : Type*} (solvers : Finset σ)
    (bestVal : σ → ι → Option ℝ) (s : σ) (k : ι) : Prop :=
  ∃ v : ℝ, bestVal s k = some v ∧
    ∀ s' ∈ solvers, ∀ v' : ℝ, bestVal s' k = some v' → v ≤ v'

/-- Definitional equality for `isBestSolverOn`. -/
lemma isBestSolverOn_def {ι σ : Type*} (solvers : Finset σ)
    (bestVal : σ → ι → Option ℝ) (s : σ) (k : ι) :
    isBestSolverOn solvers bestVal s k ↔
      ∃ v : ℝ, bestVal s k = some v ∧
        ∀ s' ∈ solvers, ∀ v' : ℝ, bestVal s' k = some v' → v ≤ v' :=
  Iff.rfl

/-- If every tested solver in `solvers` fails to find a feasible solution on instance `k`, then
no solver `s ∈ solvers` wins on `k` (Section 7.1.4, item (2)). -/
theorem not_isBestSolverOn_of_all_none {ι σ : Type*} {solvers : Finset σ}
    {bestVal : σ → ι → Option ℝ} {s : σ} {k : ι}
    (hs : s ∈ solvers) (hnone : ∀ s' ∈ solvers, bestVal s' k = none) :
    ¬ isBestSolverOn solvers bestVal s k := by
  rintro ⟨v, hv, _⟩
  simp [hnone s hs] at hv

/-- Tie-breaking property of `#win`: if solver `s₁` achieves the best objective value on instance
`k` and solver `s₂` outputs the same objective value, then `s₂` also wins on `k`. -/
theorem isBestSolverOn_of_eq {ι σ : Type*} {solvers : Finset σ}
    {bestVal : σ → ι → Option ℝ} {s₁ s₂ : σ} {k : ι}
    (h1 : isBestSolverOn solvers bestVal s₁ k) (heq : bestVal s₂ k = bestVal s₁ k) :
    isBestSolverOn solvers bestVal s₂ k := by
  rcases h1 with ⟨v, hv, hmin⟩
  exact ⟨v, heq.trans hv, hmin⟩

/-- Number of benchmark instances `#win` in `instances` on which solver `s` finds the best
solution among all tested solvers in `solvers` (Section 7.1.4, item (2)). -/
noncomputable def countWins {ι σ : Type*} (instances : Finset ι) (solvers : Finset σ)
    (bestVal : σ → ι → Option ℝ) (s : σ) : ℕ :=
  @Finset.card ι (@Finset.filter ι (isBestSolverOn solvers bestVal s)
    (Classical.decPred _) instances)

/-- Definitional equality for `countWins`. -/
lemma countWins_def {ι σ : Type*} (instances : Finset ι) (solvers : Finset σ)
    (bestVal : σ → ι → Option ℝ) (s : σ) :
    countWins instances solvers bestVal s =
      @Finset.card ι (@Finset.filter ι (isBestSolverOn solvers bestVal s)
        (Classical.decPred _) instances) := by
  simp [countWins]

/-- The winning-instance count `#win` never exceeds the total number of benchmark instances. -/
theorem countWins_le_card {ι σ : Type*} (instances : Finset ι) (solvers : Finset σ)
    (bestVal : σ → ι → Option ℝ) (s : σ) :
    countWins instances solvers bestVal s ≤ instances.card :=
  @Finset.card_filter_le ι instances (isBestSolverOn solvers bestVal s) (Classical.decPred _)

/-- Every instance won by solver `s` is also an instance on which `s` found a feasible solution,
so `#win ≤ #feas`. -/
theorem countWins_le_countFeasible {ι σ : Type*} (instances : Finset ι) (solvers : Finset σ)
    (bestVal : σ → ι → Option ℝ) (s : σ) (foundFeasible : ι → Bool)
    (hfeas : ∀ k ∈ instances, (∃ v : ℝ, bestVal s k = some v) → foundFeasible k = true) :
    countWins instances solvers bestVal s ≤ countFeasible instances foundFeasible := by
  classical
  rw [countWins_def, countFeasible_def]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hfeas k hk.1 ⟨hk.2.choose, hk.2.choose_spec.1⟩⟩

/-- If no tested solver finds a feasible solution on any instance in `instances`, then `#win = 0`
for every tested solver `s ∈ solvers`. -/
theorem countWins_eq_zero_of_all_none {ι σ : Type*} {instances : Finset ι} {solvers : Finset σ}
    {bestVal : σ → ι → Option ℝ} {s : σ} (hs : s ∈ solvers)
    (hnone : ∀ k ∈ instances, ∀ s' ∈ solvers, bestVal s' k = none) :
    countWins instances solvers bestVal s = 0 := by
  classical
  rw [countWins_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  exact not_isBestSolverOn_of_all_none hs (hnone k hk)

/-- Concrete evaluation witness for `#feas` and `#win` on `Fin 2` solvers and `Fin 3` instances:
solver `0` obtains `[some 5, some 3, none]` and solver `1` obtains `[some 5, some 4, none]`, so
both solvers achieve `#feas = 2`, solver `0` achieves `#win = 2` (tying on instance `0` and strictly
winning on instance `1`), solver `1` achieves `#win = 1`, and neither solver wins on instance `2`
where both return `none`. -/
theorem countFeasible_and_countWins_example_witness :
    let instances : Finset (Fin 3) := Finset.univ
    let solvers : Finset (Fin 2) := Finset.univ
    let bestVal : Fin 2 → Fin 3 → Option ℝ :=
      ![![some 5, some 3, none], ![some 5, some 4, none]]
    let foundFeasible : Fin 2 → Fin 3 → Bool := fun s k ↦ (bestVal s k).isSome
    countFeasible instances (foundFeasible 0) = 2 ∧
      countFeasible instances (foundFeasible 1) = 2 ∧
      countWins instances solvers bestVal 0 = 2 ∧
      countWins instances solvers bestVal 1 = 1 ∧
      ¬ isBestSolverOn solvers bestVal 0 2 ∧
      ¬ isBestSolverOn solvers bestVal 1 2 := by
  intro instances solvers bestVal foundFeasible
  have hfeas0 : countFeasible instances (foundFeasible 0) = 2 := by
    rw [countFeasible_def]
    decide
  have hfeas1 : countFeasible instances (foundFeasible 1) = 2 := by
    rw [countFeasible_def]
    decide
  have hbest00 : isBestSolverOn solvers bestVal 0 0 := by
    rw [isBestSolverOn_def]
    refine ⟨5, rfl, fun s' _ v' hv' ↦ ?_⟩
    fin_cases s' <;> simp [bestVal] at hv' <;> linarith
  have hbest01 : isBestSolverOn solvers bestVal 0 1 := by
    rw [isBestSolverOn_def]
    refine ⟨3, rfl, fun s' _ v' hv' ↦ ?_⟩
    fin_cases s' <;> simp [bestVal] at hv' <;> linarith
  have hnbest02 : ¬ isBestSolverOn solvers bestVal 0 2 :=
    not_isBestSolverOn_of_all_none (Finset.mem_univ 0) fun s' _ ↦ by
      fin_cases s' <;> rfl
  have hbest10 : isBestSolverOn solvers bestVal 1 0 :=
    isBestSolverOn_of_eq hbest00 rfl
  have hnbest11 : ¬ isBestSolverOn solvers bestVal 1 1 := by
    rw [isBestSolverOn_def]
    rintro ⟨v, hv, hmin⟩
    simp [bestVal] at hv
    have hle := hmin 0 (Finset.mem_univ 0) 3 rfl
    linarith
  have hnbest12 : ¬ isBestSolverOn solvers bestVal 1 2 :=
    not_isBestSolverOn_of_all_none (Finset.mem_univ 1) fun s' _ ↦ by
      fin_cases s' <;> rfl
  have hwin0 : countWins instances solvers bestVal 0 = 2 := by
    classical
    rw [countWins_def]
    have hfilt : @Finset.filter (Fin 3) (isBestSolverOn solvers bestVal 0)
        (Classical.decPred _) instances = {0, 1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      fin_cases k
      · simp [instances, hbest00]
      · simp [instances, hbest01]
      · simp [instances, hnbest02]
    rw [hfilt]
    decide
  have hwin1 : countWins instances solvers bestVal 1 = 1 := by
    classical
    rw [countWins_def]
    have hfilt : @Finset.filter (Fin 3) (isBestSolverOn solvers bestVal 1)
        (Classical.decPred _) instances = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton]
      fin_cases k
      · simp [instances, hbest10]
      · simp [instances, hnbest11]
      · simp [instances, hnbest12]
    rw [hfilt]
    decide
  exact ⟨hfeas0, hfeas1, hwin0, hwin1, hnbest02, hnbest12⟩

/-! ### 1:1 Recall of Primal Gap $\gamma$, Primal Gap Function $p(t)$, and Primal Integral $P(T)$ -/

/-- Section 7.1.4, Equation (2): Berthold's primal gap $\gamma(u, v) \in [0, 1]$ between
optimal objective value `u` and incumbent objective value `v`. -/
public noncomputable abbrev primalGap : ℝ → ℝ → ℝ :=
  Optimization.IntegerProgramming.primalGap

/-- Section 7.1.4, Equation (3): time-indexed primal gap function $p(t) \in [0, 1]$. -/
public noncomputable abbrev primalGapFun : ℝ → (ℝ → Option ℝ) → ℝ → ℝ :=
  Optimization.IntegerProgramming.primalGapFun

/-- Section 7.1.4, Equation (4): primal integral $P(T) = \int_0^T p(t)\,dt$. -/
public noncomputable abbrev primalIntegral : (ℝ → ℝ) → ℝ → ℝ :=
  Optimization.IntegerProgramming.primalIntegral

/-- Section 7.1.4, Equation (4): piecewise-constant step sum
$\sum_{i=1}^{I} p(t_{i-1}) (t_i - t_{i-1})$. -/
public abbrev primalIntegralSum {I : ℕ} (t : Fin (I + 1) → ℝ) (p : ℝ → ℝ) : ℝ :=
  Optimization.IntegerProgramming.primalIntegralSum t p

/-- Section 7.1.4 (line 796): average primal integral $P(T)$ across a benchmark suite `S`. -/
public noncomputable abbrev benchmarkPrimalIntegral {ι : Type*} (S : Finset ι)
    (p : ι → ℝ → ℝ) (T : ℝ) : ℝ :=
  Optimization.IntegerProgramming.benchmarkPrimalIntegral S p T

/-- The primal gap $\gamma(u, v)$ is always nonnegative. -/
theorem primalGap_nonneg (u v : ℝ) : 0 ≤ primalGap u v :=
  Optimization.IntegerProgramming.primalGap_nonneg u v

/-- The primal gap $\gamma(u, v)$ never exceeds `1`. -/
theorem primalGap_le_one (u v : ℝ) : primalGap u v ≤ 1 :=
  Optimization.IntegerProgramming.primalGap_le_one u v

/-- The primal gap $\gamma(u, v)$ vanishes if and only if `u = v`. -/
theorem primalGap_eq_zero_iff (u v : ℝ) : primalGap u v = 0 ↔ u = v :=
  Optimization.IntegerProgramming.primalGap_eq_zero_iff u v

/-- Monotonicity of the primal gap above the optimum: if `optVal ≤ v₁ ≤ v₂`, then
$\gamma(\mathrm{optVal}, v_1) \le \gamma(\mathrm{optVal}, v_2)$. -/
theorem primalGap_mono_of_le {optVal v₁ v₂ : ℝ} (h1 : optVal ≤ v₁) (h2 : v₁ ≤ v₂) :
    primalGap optVal v₁ ≤ primalGap optVal v₂ :=
  Optimization.IntegerProgramming.primalGap_mono_of_le h1 h2

/-- If the best-found feasible objective value improves monotonically over time (bounded below by
`optVal`), then $p(t)$ is antitone. -/
theorem primalGapFun_antitone_of_improving (optVal : ℝ) (bestObj : ℝ → Option ℝ)
    (hbound : ∀ t v, bestObj t = some v → optVal ≤ v)
    (himpr : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → ∀ v₁, bestObj t₁ = some v₁ →
      ∃ v₂, bestObj t₂ = some v₂ ∧ v₂ ≤ v₁) :
    Antitone (primalGapFun optVal bestObj) :=
  Optimization.IntegerProgramming.primalGapFun_antitone_of_improving optVal bestObj hbound himpr

/-- Section 7.1.4, Equation (4): exact evaluation of the primal integral $P(T)$ for a
piecewise-constant primal gap trajectory with update timestamps `0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_I = T`. -/
theorem primalIntegral_eq_sum {I : ℕ} {T : ℝ} {t : Fin (I + 1) → ℝ} {p : ℝ → ℝ}
    (ht0 : t 0 = 0) (htI : t (Fin.last I) = T) (hmono : Monotone t)
    (hconst : ∀ i : Fin I, ∀ s ∈ Set.Ico (t i.castSucc) (t i.succ), p s = p (t i.castSucc)) :
    primalIntegral p T = primalIntegralSum t p :=
  Optimization.IntegerProgramming.primalIntegral_eq_sum ht0 htI hmono hconst

/-- For a nonnegative primal gap function bounded by `1` on `[0, T]` with `0 ≤ T`, the primal
integral satisfies `0 ≤ P(T) ≤ T`. -/
theorem primalIntegral_nonneg_and_le {p : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable p MeasureTheory.volume 0 T)
    (hp0 : ∀ s ∈ Set.Icc 0 T, 0 ≤ p s) (hp1 : ∀ s ∈ Set.Icc 0 T, p s ≤ 1) :
    0 ≤ primalIntegral p T ∧ primalIntegral p T ≤ T :=
  Optimization.IntegerProgramming.primalIntegral_nonneg_and_le hT hint hp0 hp1

/-- Benchmark primal integral monotonicity: if solver 1 achieves pointwise weakly smaller primal
gap on `[0, T]` than solver 2 across every instance in `S`, then its benchmark primal integral is
weakly smaller. -/
theorem benchmarkPrimalIntegral_mono {ι : Type*} {S : Finset ι}
    {p₁ p₂ : ι → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint₁ : ∀ k ∈ S, IntervalIntegrable (p₁ k) MeasureTheory.volume 0 T)
    (hint₂ : ∀ k ∈ S, IntervalIntegrable (p₂ k) MeasureTheory.volume 0 T)
    (hle : ∀ k ∈ S, ∀ s ∈ Set.Icc 0 T, p₁ k s ≤ p₂ k s) :
    benchmarkPrimalIntegral S p₁ T ≤ benchmarkPrimalIntegral S p₂ T :=
  Optimization.IntegerProgramming.benchmarkPrimalIntegral_mono hT hint₁ hint₂ hle

/-- Concrete evaluation witness: if `optVal = 2`, no feasible solution is found on `[0, 2)`,
a feasible solution of value `4` (gap `1/2`) is found on `[2, 6)`, and an optimal solution of
value `2` (gap `0`) is found on `[6, 10]`, then `P(10) = 4`. -/
theorem primalIntegral_example_witness :
    let bestObj : ℝ → Option ℝ := fun s ↦
      if s < 2 then none else if s < 6 then some 4 else some 2
    primalIntegral (primalGapFun 2 bestObj) 10 = 4 := by
  intro bestObj
  let t : Fin 4 → ℝ := ![0, 2, 6, 10]
  have ht0 : t 0 = 0 := rfl
  have ht3 : t 3 = 10 := rfl
  have hmono : Monotone t := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢ <;> linarith
  have hconst : ∀ i : Fin 3, ∀ s ∈ Set.Ico (t i.castSucc) (t i.succ),
      primalGapFun 2 bestObj s = primalGapFun 2 bestObj (t i.castSucc) := by
    intro i s hs
    fin_cases i
    · change 0 ≤ s ∧ s < 2 at hs
      simp [bestObj, t, hs.2]
    · change 2 ≤ s ∧ s < 6 at hs
      have hs1 : ¬ s < 2 := not_lt.mpr hs.1
      norm_num [primalGapFun_def, bestObj, t, hs1, hs.2]
    · change 6 ≤ s ∧ s < 10 at hs
      have hs1 : ¬ s < 2 := not_lt.mpr (by linarith [hs.1])
      have hs2 : ¬ s < 6 := not_lt.mpr hs.1
      norm_num [primalGapFun_def, bestObj, t, hs1, hs2]
  rw [primalIntegral_eq_sum (t := t) ht0 ht3 hmono hconst]
  dsimp only [primalIntegralSum]
  rw [Optimization.IntegerProgramming.primalIntegralSum_def, Fin.sum_univ_three]
  have hg4 : primalGap 2 4 = 1 / 2 := by
    dsimp only [primalGap]
    rw [Optimization.IntegerProgramming.primalGap_def]
    norm_num
  have hg2 : primalGap 2 2 = 0 := Optimization.IntegerProgramming.primalGap_self 2
  change primalGapFun 2 bestObj 0 * (2 - 0) +
      primalGapFun 2 bestObj 2 * (6 - 2) +
      primalGapFun 2 bestObj 6 * (10 - 6) = 4
  norm_num [primalGapFun_def, bestObj, hg4, hg2]

end Papers.arxiv_2305_00188
