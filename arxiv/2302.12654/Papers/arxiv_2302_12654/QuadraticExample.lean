module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Dubois, Jonathan Dumas, Paolo
   Thiran, Gauthier Limpens, Damien Ernst, "Multi-objective near-optimal necessary conditions
   for multi-sectoral planning", arXiv:2302.12654, https://arxiv.org/abs/2302.12654. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Range
public import Papers.arxiv_2302_12654.MultiObjective
public import Papers.arxiv_2302_12654.SingleObjective

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Quadratic Benchmark for Multi-Objective Near-Optimal Spaces

Formalization under standard Lean axioms of the analytical one- and two-objective quadratic
benchmark on $\mathcal{X} = \mathbb{R}_+$ from Dubois, Dumas, Thiran, Limpens, and Ernst
(`arXiv:2302.12654`), including exact closed-form characterizations of the individual minima,
the one-dimensional $\epsilon$-optimal interval, the decision-space Pareto set, the single-point
near-optimal fiber at $\hat{x} = 3/5$, compiling counterexamples and the sharp repaired theorem
for the full two-objective $\boldsymbol{\epsilon}$-optimal space
$\mathcal{X}^{\boldsymbol{\epsilon}}$, and the three finite approximate Pareto fronts comparing
point count against spread.

## Main declarations

- `Papers.arxiv_2302_12654.quadFeasibleSpace`, `Papers.arxiv_2302_12654.quadObj1`,
  `Papers.arxiv_2302_12654.quadObj2`, `Papers.arxiv_2302_12654.quadBiObj`: feasible half-line
  $\mathcal{X} = [0, \infty)$ and quadratic criteria $f_1(x) = 10(2x - 3/4)^2 + 2$ and
  $f_2(x) = 10(x - 3/4)^2 + 3/2$, with `isNonnegObjectives_quadBiObj`, `argminOn_quadObj1`, and
  `argminOn_quadObj2`.
- `Papers.arxiv_2302_12654.epsOptimalSpace_quadObj1_eq_Icc`,
  `Papers.arxiv_2302_12654.epsOptimalSpace_quadObj1_bounds`: exact one-dimensional
  $\epsilon_1$-optimal interval $[3/8 - \sqrt{1/20}/2,\; 3/8 + \sqrt{1/20}/2]$ at
  $\epsilon_1 = 1/4$ and tight rational enclosures matching $[0.263, 0.487]$.
- `Papers.arxiv_2302_12654.paretoSet_quadBiObj`: exact Pareto set identity
  $\mathcal{P}_{\mathcal{X}} = [3/8, 3/4]$.
- `Papers.arxiv_2302_12654.quadEpsVec`,
  `Papers.arxiv_2302_12654.pointEpsOptimalSpace_quadBiObj_three_fifths`: exact closed-form fiber
  $[3/4 - \sqrt{63/500},\; 3/8 + \sqrt{485/1600}/2]$ around $\hat{x} = 3/5$ at
  $\boldsymbol{\epsilon} = (1/4, 3/5)$ with numerical bounds matching $[0.395, 0.65]$.
- `Papers.arxiv_2302_12654.quadMax`, `Papers.arxiv_2302_12654.quadMin`,
  `Papers.arxiv_2302_12654.twenty_one_twentieths_notMem_multiEpsOptimalSpace`,
  `Papers.arxiv_2302_12654.one_fourth_mem_multiEpsOptimalSpace`,
  `Papers.arxiv_2302_12654.multiEpsOptimalSpace_quadBiObj_ne_extremeShortcut`,
  `Papers.arxiv_2302_12654.multiEpsOptimalSpace_quadBiObj_eq_Icc`,
  `Papers.arxiv_2302_12654.existsUnique_coupled_active_pareto_at_quadMin`: refutation of both
  endpoints of the extreme-point shortcut $[0.263, 1.05]$ and sharp repaired characterization
  $\mathcal{X}^{\boldsymbol{\epsilon}} = [\mathrm{quadMin}, \mathrm{quadMax}]$ with
  $\mathrm{quadMin} \in (0.246, 0.247)$, $\mathrm{quadMax} = 3/8 + \sqrt{241/320}/2 \in
  (0.8089, 0.809)$, and a unique interior Pareto point $\hat{x}_{\min} \in (3/8, 3/4)$ where both
  objective tolerances bind simultaneously.
- `Papers.arxiv_2302_12654.quadApproxGrid3`,
  `Papers.arxiv_2302_12654.quadApproxGrid11Clustered`,
  `Papers.arxiv_2302_12654.quadApproxGrid11Spread`,
  `Papers.arxiv_2302_12654.approxMultiEpsOptimalSpace_quadApproxGrid_strict_chain`,
  `Papers.arxiv_2302_12654.alg2Threshold_quadApproxGrid_strict_chain`: the three finite
  approximate Pareto fronts ($m = 3$ well-spread, $m = 11$ clustered, $m = 11$ well-spread),
  strict inclusion chain of their approximate $\boldsymbol{\epsilon}$-optimal spaces, and strict
  ordering of their finite-sample linear thresholds proving that well-spread $3$-point coverage
  outperforms clustered $11$-point coverage.

## Source correspondence

Anchored to `main.tex`, Appendix A (,
lines 1662–1729) and Figures 2, 3, and 4 ( at lines 300–315,
 at lines 521–550, and
 at lines 677–709):

- Quadratic objectives $f_1, f_2$ on $\mathcal{X} = \mathbb{R}_+$ and individual optima
  (lines 1664–1670): `quadFeasibleSpace`, `quadObj1`, `quadObj2`, `quadBiObj`,
  `isNonnegObjectives_quadBiObj`, `argminOn_quadObj1`, `argminOn_quadObj2`.
- One-dimensional $\epsilon_1$-optimal space at $\epsilon_1 = 0.25$ (lines 300–315, 1672–1681):
  `one_plus_eps1_mul_quadObj1_min`, `epsOptimalSpace_quadObj1_eq_Icc`,
  `epsOptimalSpace_quadObj1_bounds`.
- Two-dimensional Pareto front $\mathcal{P}_{\mathcal{X}} = [x_1^\star, x_2^\star] = [0.375, 0.75]$
  (lines 521–550, 1682–1688): `paretoSet_quadBiObj`, `not_exists_strict_both_quadObj_of_mem_Icc`.
- Single-point fiber around $\hat{x} = 0.6$ for $\boldsymbol{\epsilon} = (0.25, 0.6)$
  (lines 1689–1705): `quadEpsVec`, `three_fifths_mem_paretoSet_quadBiObj`,
  `quadObj1_sublevel_three_fifths`, `quadObj2_sublevel_three_fifths`,
  `pointEpsOptimalSpace_quadBiObj_three_fifths`,
  `pointEpsOptimalSpace_quadBiObj_three_fifths_bounds`.
- Full two-objective $\boldsymbol{\epsilon}$-optimal space $\mathcal{X}^{\boldsymbol{\epsilon}}$
  (lines 1706–1718): `twenty_one_twentieths_notMem_multiEpsOptimalSpace`,
  `one_fourth_mem_multiEpsOptimalSpace`, `multiEpsOptimalSpace_quadBiObj_eq_Icc`,
  `quadMin_bounds`, `quadMax_bounds`, `existsUnique_coupled_active_pareto_at_quadMin`.
- Three approximate Pareto fronts $\mathcal{P}_{\mathcal{X}, m}$ and approximate spaces
  $\mathcal{X}^{\boldsymbol{\epsilon}}_m$ (lines 677–709, 771–778, 1720–1728):
  `quadApproxGrid3`, `quadApproxGrid11Clustered`, `quadApproxGrid11Spread`,
  `isApproxParetoFront_quadApproxGrid3`, `isApproxParetoFront_quadApproxGrid11Clustered`,
  `isApproxParetoFront_quadApproxGrid11Spread`,
  `approxMultiEpsOptimalSpace_quadApproxGrid_strict_chain`,
  `alg2Threshold_quadApproxGrid_strict_chain`.

## Formalization Notes

In `arXiv:2302.12654`, Appendix A (, lines 1706–1718) states that
for $f_1(x) = 10(2x - 0.75)^2 + 2$ and $f_2(x) = 10(x - 0.75)^2 + 1.5$ on $\mathcal{X} =
\mathbb{R}_+$ with $\boldsymbol{\epsilon} = (0.25, 0.6)$, the lower and upper endpoints of the
full multi-objective near-optimal space $\mathcal{X}^{\boldsymbol{\epsilon}}$ can be obtained
separately from the individual optima $x_1^\star = 0.375$ and $x_2^\star = 0.75$ via the single
constraints $f_1(x) \le (1 + \epsilon_1) f_1(x_1^\star) = 2.5$ (giving $[0.263, 0.487]$) and
$f_2(x) \le (1 + \epsilon_2) f_2(x_2^\star) = 2.4$ (giving $[0.45, 1.05]$), concluding that
$\mathcal{X}^{\boldsymbol{\epsilon}} = [0.263, 1.05]$ (exact form
$[3/8 - \sqrt{1/20}/2,\; 21/20]$).

Under Definition `\ref{equ:epsilon-space-multi-criteria-def2}`, membership $x \in
\mathcal{X}^{\boldsymbol{\epsilon}}$ requires a single Pareto-efficient reference point $\hat{x}
\in \mathcal{P}_{\mathcal{X}} = [3/8, 3/4]$ satisfying *both* $f_1(x) \le (1 + \epsilon_1)
f_1(\hat{x})$ and $f_2(x) \le (1 + \epsilon_2) f_2(\hat{x})$ simultaneously. Consequently, both
endpoints of $[3/8 - \sqrt{1/20}/2,\; 21/20]$ differ from those of
$\mathcal{X}^{\boldsymbol{\epsilon}}$:

1. **Upper endpoint**: For every $\hat{x} \in [3/8, 3/4]$, $f_1(\hat{x}) \le f_1(3/4) = 61/8$, so
   $(1 + \epsilon_1) f_1(\hat{x}) \le 305/32 = 9.53125$, which forces every $x \in
   \mathcal{X}^{\boldsymbol{\epsilon}}$ to satisfy $x \le 3/8 + \sqrt{241/320}/2 \approx 0.80891$.
   In particular, $21/20 = 1.05 \notin \mathcal{X}^{\boldsymbol{\epsilon}}$ (where
   $f_1(21/20) = 809/40 = 20.225 > 305/32$; see
   `twenty_one_twentieths_notMem_multiEpsOptimalSpace`).
2. **Lower endpoint**: At $\hat{x} = x_1^\star = 3/8$, the second objective constraint
   $f_2(x) \le (8/5) f_2(3/8) = 93/20 = 4.65$ is non-binding at $x = 3/8 - \sqrt{1/20}/2 \approx
   0.2632$. Moving $\hat{x}$ slightly into the interior of $[3/8, 3/4]$ relaxes the first bound
   before the second bound becomes active: at $\hat{x} = 17/40 = 0.425 \in [3/8, 3/4]$, the point
   $x = 1/4 = 0.25 < 0.263 < 3/8 - \sqrt{1/20}/2$ satisfies $f_1(1/4) = 21/8 = (5/4) f_1(17/40)$
   and $f_2(1/4) = 4 \le 409/100 = (8/5) f_2(17/40)$, so $1/4 \in
   \mathcal{X}^{\boldsymbol{\epsilon}}$ (`one_fourth_mem_multiEpsOptimalSpace`).

The sharp repaired theorem (`multiEpsOptimalSpace_quadBiObj_eq_Icc` and
`existsUnique_coupled_active_pareto_at_quadMin`) proves $\mathcal{X}^{\boldsymbol{\epsilon}} =
[\mathrm{quadMin}, \mathrm{quadMax}]$ where $\mathrm{quadMax} = 3/8 + \sqrt{241/320}/2 \in
(0.8089, 0.809)$ is attained at $\hat{x} = 3/4$ and $\mathrm{quadMin} \in (0.246, 0.247)$ is
determined by the unique interior Pareto point $\hat{x}_{\min} \in (3/8, 3/4)$ at which
$f_1(\mathrm{quadMin}) = (5/4) f_1(\hat{x}_{\min})$ and
$f_2(\mathrm{quadMin}) = (8/5) f_2(\hat{x}_{\min})$ hold simultaneously.
-/

@[expose] public section

namespace Papers.arxiv_2302_12654

/-! ### 1. Quadratic objectives on $\mathbb{R}_+$ and individual minima -/

section QuadraticObjectives

/-- Feasible decision space $\mathcal{X} = \mathbb{R}_+ = [0, \infty)$ for the one-dimensional
quadratic multi-objective benchmark. -/
def quadFeasibleSpace : Set ℝ := Set.Ici 0

theorem quadFeasibleSpace_def : quadFeasibleSpace = Set.Ici 0 := rfl

@[simp, grind =]
theorem mem_quadFeasibleSpace_iff {x : ℝ} : x ∈ quadFeasibleSpace ↔ 0 ≤ x := Iff.rfl

/-- First quadratic objective $f_1(x) = 10 (2x - 3/4)^2 + 2$ on $\mathbb{R}$. -/
noncomputable def quadObj1 (x : ℝ) : ℝ := 10 * (2 * x - 3 / 4) ^ 2 + 2

theorem quadObj1_def (x : ℝ) : quadObj1 x = 10 * (2 * x - 3 / 4) ^ 2 + 2 := rfl

/-- Second quadratic objective $f_2(x) = 10 (x - 3/4)^2 + 3/2$ on $\mathbb{R}$. -/
noncomputable def quadObj2 (x : ℝ) : ℝ := 10 * (x - 3 / 4) ^ 2 + 3 / 2

theorem quadObj2_def (x : ℝ) : quadObj2 x = 10 * (x - 3 / 4) ^ 2 + 3 / 2 := rfl

/-- Bi-objective vector $\mathbf{f}(x) = (f_1(x), f_2(x)) \in \mathbb{R}^2$ of the quadratic
benchmark. -/
noncomputable def quadBiObj (x : ℝ) : Fin 2 → ℝ := ![quadObj1 x, quadObj2 x]

theorem quadBiObj_def (x : ℝ) : quadBiObj x = ![quadObj1 x, quadObj2 x] := rfl

@[simp, grind =]
theorem quadBiObj_zero (x : ℝ) : quadBiObj x 0 = quadObj1 x := rfl

@[simp, grind =]
theorem quadBiObj_one (x : ℝ) : quadBiObj x 1 = quadObj2 x := rfl

/-- Global lower bound $2 \le f_1(x)$ for all $x \in \mathbb{R}$. -/
theorem two_le_quadObj1 (x : ℝ) : 2 ≤ quadObj1 x := by
  rw [quadObj1_def]
  linarith [sq_nonneg (2 * x - 3 / 4)]

/-- Nonnegativity $0 \le f_1(x)$ for all $x \in \mathbb{R}$. -/
theorem quadObj1_nonneg (x : ℝ) : 0 ≤ quadObj1 x :=
  le_trans (by norm_num) (two_le_quadObj1 x)

/-- Global lower bound $3/2 \le f_2(x)$ for all $x \in \mathbb{R}$. -/
theorem three_halves_le_quadObj2 (x : ℝ) : 3 / 2 ≤ quadObj2 x := by
  rw [quadObj2_def]
  linarith [sq_nonneg (x - 3 / 4)]

/-- Nonnegativity $0 \le f_2(x)$ for all $x \in \mathbb{R}$. -/
theorem quadObj2_nonneg (x : ℝ) : 0 ≤ quadObj2 x :=
  le_trans (by norm_num) (three_halves_le_quadObj2 x)

/-- Both quadratic criteria are nonnegative across `quadFeasibleSpace`. -/
theorem isNonnegObjectives_quadBiObj : IsNonnegObjectives quadFeasibleSpace quadBiObj := by
  rw [isNonnegObjectives_iff]
  intro x _
  rw [Fin.forall_fin_two]
  exact ⟨quadObj1_nonneg x, quadObj2_nonneg x⟩

/-- Optimal value $f_1(3/8) = 2$ at the first individual minimizer $x_1^\star = 3/8$. -/
theorem quadObj1_three_eighths : quadObj1 (3 / 8) = 2 := by
  rw [quadObj1_def]; norm_num

/-- Optimal value $f_2(3/4) = 3/2$ at the second individual minimizer $x_2^\star = 3/4$. -/
theorem quadObj2_three_fourths : quadObj2 (3 / 4) = 3 / 2 := by
  rw [quadObj2_def]; norm_num

/-- Continuity of `quadObj1` on $\mathbb{R}$. -/
theorem continuous_quadObj1 : Continuous quadObj1 := by
  rw [funext quadObj1_def]
  exact Continuous.add
    (Continuous.mul continuous_const
      (Continuous.pow (Continuous.sub (Continuous.mul continuous_const continuous_id)
        continuous_const) 2))
    continuous_const

/-- Continuity of `quadObj2` on $\mathbb{R}$. -/
theorem continuous_quadObj2 : Continuous quadObj2 := by
  rw [funext quadObj2_def]
  exact Continuous.add
    (Continuous.mul continuous_const
      (Continuous.pow (Continuous.sub continuous_id continuous_const) 2))
    continuous_const

/-- Strict monotonicity of `quadObj1` on $[3/8, \infty)$. -/
theorem strictMonoOn_quadObj1 : StrictMonoOn quadObj1 (Set.Ici (3 / 8)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [quadObj1_def, quadObj1_def]; nlinarith

/-- Strict antitonicity of `quadObj1` on $(-\infty, 3/8]$. -/
theorem strictAntiOn_quadObj1 : StrictAntiOn quadObj1 (Set.Iic (3 / 8)) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy
  rw [quadObj1_def, quadObj1_def]; nlinarith

/-- Strict monotonicity of `quadObj2` on $[3/4, \infty)$. -/
theorem strictMonoOn_quadObj2 : StrictMonoOn quadObj2 (Set.Ici (3 / 4)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [quadObj2_def, quadObj2_def]; nlinarith

/-- Strict antitonicity of `quadObj2` on $(-\infty, 3/4]$. -/
theorem strictAntiOn_quadObj2 : StrictAntiOn quadObj2 (Set.Iic (3 / 4)) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy
  rw [quadObj2_def, quadObj2_def]; nlinarith

/-- Exact global minimizer set $\arg\min_{x \in \mathbb{R}_+} f_1(x) = \{3/8\}$. -/
theorem argminOn_quadObj1 : Optimization.argminOn quadFeasibleSpace quadObj1 = {3 / 8} := by
  ext x
  rw [Optimization.mem_argminOn_iff, mem_quadFeasibleSpace_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : quadObj1 x ≤ quadObj1 (3 / 8) :=
      hmin (3 / 8) (mem_quadFeasibleSpace_iff.mpr (by norm_num))
    rw [quadObj1_def, quadObj1_three_eighths] at hle
    have hzero : 2 * x - 3 / 4 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    linarith
  · rintro rfl
    refine ⟨by norm_num, fun y _ ↦ ?_⟩
    rw [quadObj1_three_eighths]; exact two_le_quadObj1 y

/-- Exact global minimizer set $\arg\min_{x \in \mathbb{R}_+} f_2(x) = \{3/4\}$. -/
theorem argminOn_quadObj2 : Optimization.argminOn quadFeasibleSpace quadObj2 = {3 / 4} := by
  ext x
  rw [Optimization.mem_argminOn_iff, mem_quadFeasibleSpace_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : quadObj2 x ≤ quadObj2 (3 / 4) :=
      hmin (3 / 4) (mem_quadFeasibleSpace_iff.mpr (by norm_num))
    rw [quadObj2_def, quadObj2_three_fourths] at hle
    have hzero : x - 3 / 4 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    linarith
  · rintro rfl
    refine ⟨by norm_num, fun y _ ↦ ?_⟩
    rw [quadObj2_three_fourths]; exact three_halves_le_quadObj2 y

/-- Exact sublevel-set interval formula for `quadObj1` at any threshold `2 ≤ c`. -/
theorem quadObj1_le_iff_mem_Icc {x c : ℝ} (hc : 2 ≤ c) :
    quadObj1 x ≤ c ↔
      x ∈ Set.Icc (3 / 8 - Real.sqrt ((c - 2) / 10) / 2)
        (3 / 8 + Real.sqrt ((c - 2) / 10) / 2) := by
  have hrad_nonneg : 0 ≤ (c - 2) / 10 := by linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((c - 2) / 10) := Real.sqrt_nonneg _
  have hsq : Real.sqrt ((c - 2) / 10) ^ 2 = (c - 2) / 10 := Real.sq_sqrt hrad_nonneg
  rw [quadObj1_def, Set.mem_Icc]
  constructor
  · intro hle
    have h1 : (2 * x - 3 / 4) ^ 2 ≤ Real.sqrt ((c - 2) / 10) ^ 2 := by rw [hsq]; linarith
    rw [sq_le_sq, abs_of_nonneg hsqrt_nonneg] at h1
    rcases abs_le.mp h1 with ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩
    have habs : |2 * x - 3 / 4| ≤ Real.sqrt ((c - 2) / 10) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : (2 * x - 3 / 4) ^ 2 ≤ (c - 2) / 10 := by
      rw [← hsq, sq_le_sq, abs_of_nonneg hsqrt_nonneg]
      exact habs
    linarith

/-- Exact sublevel-set interval formula for `quadObj2` at any threshold `3 / 2 ≤ c`. -/
theorem quadObj2_le_iff_mem_Icc {x c : ℝ} (hc : 3 / 2 ≤ c) :
    quadObj2 x ≤ c ↔
      x ∈ Set.Icc (3 / 4 - Real.sqrt ((c - 3 / 2) / 10))
        (3 / 4 + Real.sqrt ((c - 3 / 2) / 10)) := by
  have hrad_nonneg : 0 ≤ (c - 3 / 2) / 10 := by linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((c - 3 / 2) / 10) := Real.sqrt_nonneg _
  have hsq : Real.sqrt ((c - 3 / 2) / 10) ^ 2 = (c - 3 / 2) / 10 := Real.sq_sqrt hrad_nonneg
  rw [quadObj2_def, Set.mem_Icc]
  constructor
  · intro hle
    have h1 : (x - 3 / 4) ^ 2 ≤ Real.sqrt ((c - 3 / 2) / 10) ^ 2 := by rw [hsq]; linarith
    rw [sq_le_sq, abs_of_nonneg hsqrt_nonneg] at h1
    rcases abs_le.mp h1 with ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩
    have habs : |x - 3 / 4| ≤ Real.sqrt ((c - 3 / 2) / 10) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : (x - 3 / 4) ^ 2 ≤ (c - 3 / 2) / 10 := by
      rw [← hsq, sq_le_sq, abs_of_nonneg hsqrt_nonneg]
      exact habs
    linarith

private lemma sqrt_strict_bounds {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b :=
  ⟨(Real.lt_sqrt ha).mpr h1, (Real.sqrt_lt' hb).mpr h2⟩

end QuadraticObjectives

/-! ### 2. One-dimensional $\epsilon$-optimal space at $\epsilon_1 = 1/4$ -/

section OneDimEpsOptimal

/-- Near-optimal objective bound $(1 + 1/4) f_1(3/8) = 5/2$ for suboptimality tolerance
$\epsilon_1 = 1/4$. -/
theorem one_plus_eps1_mul_quadObj1_min :
    (1 + 1 / 4 : ℝ) * quadObj1 (3 / 8) = 5 / 2 := by
  rw [quadObj1_three_eighths]; norm_num

/-- Tight rational enclosures $(0.263, 0.264)$ and $(0.486, 0.487)$ for the endpoints
$3/8 \mp \sqrt{1/20}/2$ of the one-dimensional $\epsilon_1$-optimal interval. -/
theorem epsOptimalSpace_quadObj1_bounds :
    (0.263 < 3 / 8 - Real.sqrt (1 / 20) / 2 ∧
      3 / 8 - Real.sqrt (1 / 20) / 2 < 0.264) ∧
    (0.486 < 3 / 8 + Real.sqrt (1 / 20) / 2 ∧
      3 / 8 + Real.sqrt (1 / 20) / 2 < 0.487) := by
  obtain ⟨hl, hr⟩ := sqrt_strict_bounds (x := 1 / 20) (a := 0.222) (b := 0.224)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact closed-interval identity for the one-dimensional $\epsilon_1$-optimal space of
`quadObj1` on `quadFeasibleSpace` at $x_1^\star = 3/8$ and $\epsilon_1 = 1/4$. -/
theorem epsOptimalSpace_quadObj1_eq_Icc :
    epsOptimalSpace quadFeasibleSpace quadObj1 (3 / 8) (1 / 4) =
      Set.Icc (3 / 8 - Real.sqrt (1 / 20) / 2) (3 / 8 + Real.sqrt (1 / 20) / 2) := by
  have hlow_pos : 0 < 3 / 8 - Real.sqrt (1 / 20) / 2 := by
    linarith [epsOptimalSpace_quadObj1_bounds.1.1]
  ext x
  rw [mem_epsOptimalSpace_iff, mem_quadFeasibleSpace_iff, one_plus_eps1_mul_quadObj1_min,
    quadObj1_le_iff_mem_Icc (by norm_num)]
  have hrad : ((5 / 2 : ℝ) - 2) / 10 = 1 / 20 := by norm_num
  rw [hrad, Set.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.1], h⟩⟩

end OneDimEpsOptimal

/-! ### 3. Two-dimensional Pareto front $\mathcal{P}_{\mathcal{X}} = [3/8, 3/4]$ -/

section ParetoFront

/-- On $[3/8, 3/4]$, no feasible point simultaneously strictly decreases both `quadObj1` and
`quadObj2`. -/
theorem not_exists_strict_both_quadObj_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (3 / 8) (3 / 4)) :
    ¬ ∃ xHat ∈ quadFeasibleSpace, quadObj1 xHat < quadObj1 x ∧ quadObj2 xHat < quadObj2 x := by
  rintro ⟨xHat, _, h1, h2⟩
  rcases hx with ⟨hxL, hxR⟩
  by_cases hcmp : xHat ≤ x
  · linarith [strictAntiOn_quadObj2.antitoneOn (Set.mem_Iic.mpr (hcmp.trans hxR))
      (Set.mem_Iic.mpr hxR) hcmp]
  · push Not at hcmp
    linarith [strictMonoOn_quadObj1.monotoneOn (Set.mem_Ici.mpr hxL)
      (Set.mem_Ici.mpr (hxL.trans hcmp.le)) hcmp.le]

/-- Exact characterization of the decision-space Pareto set for `(quadFeasibleSpace, quadBiObj)` as
the closed interval $[3/8, 3/4]$ connecting the two individual optima. -/
theorem paretoSet_quadBiObj :
    Multiobjective.paretoSet quadFeasibleSpace quadBiObj = Set.Icc (3 / 8) (3 / 4) := by
  ext x
  rw [mem_paretoSet_paper_iff, mem_quadFeasibleSpace_iff, Set.mem_Icc]
  constructor
  · rintro ⟨_, hndom⟩
    constructor
    · by_contra hlt
      push Not at hlt
      apply hndom
      refine ⟨3 / 8, mem_quadFeasibleSpace_iff.mpr (by norm_num), ?_, 0, ?_⟩
      · rw [Fin.forall_fin_two]
        exact ⟨(strictAntiOn_quadObj1 (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt).le,
          (strictAntiOn_quadObj2 (Set.mem_Iic.mpr (by linarith))
            (Set.mem_Iic.mpr (by norm_num)) hlt).le⟩
      · exact strictAntiOn_quadObj1 (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
    · by_contra hgt
      push Not at hgt
      apply hndom
      refine ⟨3 / 4, mem_quadFeasibleSpace_iff.mpr (by norm_num), ?_, 0, ?_⟩
      · rw [Fin.forall_fin_two]
        exact ⟨(strictMonoOn_quadObj1 (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith)) hgt).le,
          (strictMonoOn_quadObj2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt).le⟩
      · exact strictMonoOn_quadObj1 (Set.mem_Ici.mpr (by norm_num))
          (Set.mem_Ici.mpr (by linarith)) hgt
  · rintro ⟨hxL, hxR⟩
    refine ⟨by linarith, ?_⟩
    rintro ⟨xHat, _, hle, i, hlt⟩
    have hle1 : quadObj1 xHat ≤ quadObj1 x := hle 0
    have hle2 : quadObj2 xHat ≤ quadObj2 x := hle 1
    have hxHatL : 3 / 8 ≤ xHat := by
      by_contra hc; push Not at hc
      linarith [strictAntiOn_quadObj2 (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr hxR)
        (lt_of_lt_of_le hc hxL)]
    have hxHatR : xHat ≤ 3 / 4 := by
      by_contra hc; push Not at hc
      linarith [strictMonoOn_quadObj1 (Set.mem_Ici.mpr hxL) (Set.mem_Ici.mpr (by linarith))
        (lt_of_le_of_lt hxR hc)]
    have hge_x : x ≤ xHat := by
      by_contra hc; push Not at hc
      linarith [strictAntiOn_quadObj2 (Set.mem_Iic.mpr hxHatR) (Set.mem_Iic.mpr hxR) hc]
    have hle_x : xHat ≤ x := by
      by_contra hc; push Not at hc
      linarith [strictMonoOn_quadObj1 (Set.mem_Ici.mpr hxL) (Set.mem_Ici.mpr hxHatL) hc]
    have heq : xHat = x := le_antisymm hle_x hge_x
    subst heq
    exact lt_irrefl _ hlt

end ParetoFront

/-! ### 4. Single-point fiber at $\hat{x} = 3/5$ with $\boldsymbol{\epsilon} = (1/4, 3/5)$ -/

section SinglePointFiber

/-- Benchmark suboptimality coefficient vector $\boldsymbol{\epsilon} = (1/4, 3/5)$. -/
noncomputable def quadEpsVec : Fin 2 → ℝ := ![1 / 4, 3 / 5]

theorem quadEpsVec_def : quadEpsVec = ![1 / 4, 3 / 5] := rfl

@[simp, grind =]
theorem quadEpsVec_zero : quadEpsVec 0 = 1 / 4 := rfl

@[simp, grind =]
theorem quadEpsVec_one : quadEpsVec 1 = 3 / 5 := rfl

/-- Componentwise nonnegativity of `quadEpsVec`. -/
theorem quadEpsVec_nonneg (k : Fin 2) : 0 ≤ quadEpsVec k := by
  fin_cases k <;> norm_num

/-- The reference point $\hat{x} = 3/5$ belongs to the Pareto set of `(quadFeasibleSpace,
quadBiObj)`. -/
theorem three_fifths_mem_paretoSet_quadBiObj :
    (3 / 5 : ℝ) ∈ Multiobjective.paretoSet quadFeasibleSpace quadBiObj := by
  rw [paretoSet_quadBiObj, Set.mem_Icc]; norm_num

/-- Exact evaluation $f_1(3/5) = 161/40 = 4.025$. -/
theorem quadObj1_three_fifths : quadObj1 (3 / 5) = 161 / 40 := by
  rw [quadObj1_def]; norm_num

/-- Exact evaluation $f_2(3/5) = 69/40 = 1.725$. -/
theorem quadObj2_three_fifths : quadObj2 (3 / 5) = 69 / 40 := by
  rw [quadObj2_def]; norm_num

/-- Exact scaled tolerance bound $(1 + 1/4) f_1(3/5) = 805/160 = 5.03125$. -/
theorem one_plus_eps1_mul_quadObj1_three_fifths :
    (1 + 1 / 4 : ℝ) * quadObj1 (3 / 5) = 805 / 160 := by
  rw [quadObj1_three_fifths]; norm_num

/-- Exact scaled tolerance bound $(1 + 3/5) f_2(3/5) = 69/25 = 2.76$. -/
theorem one_plus_eps2_mul_quadObj2_three_fifths :
    (1 + 3 / 5 : ℝ) * quadObj2 (3 / 5) = 69 / 25 := by
  rw [quadObj2_three_fifths]; norm_num

/-- Tight rational enclosures around $0.0997$ and $0.6503$ for the $f_1$-sublevel endpoints at
$\hat{x} = 3/5$. -/
theorem quadObj1_sublevel_three_fifths_bounds :
    (0.0997 < 3 / 8 - Real.sqrt (485 / 1600) / 2 ∧
      3 / 8 - Real.sqrt (485 / 1600) / 2 < 0.0998) ∧
    (0.6502 < 3 / 8 + Real.sqrt (485 / 1600) / 2 ∧
      3 / 8 + Real.sqrt (485 / 1600) / 2 < 0.6503) := by
  obtain ⟨hl, hr⟩ := sqrt_strict_bounds (x := 485 / 1600) (a := 0.5504) (b := 0.5506)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Tight rational enclosures around $0.3950$ and $1.1050$ for the $f_2$-sublevel endpoints at
$\hat{x} = 3/5$. -/
theorem quadObj2_sublevel_three_fifths_bounds :
    (0.395 < 3 / 4 - Real.sqrt (63 / 500) ∧
      3 / 4 - Real.sqrt (63 / 500) < 0.3951) ∧
    (1.1049 < 3 / 4 + Real.sqrt (63 / 500) ∧
      3 / 4 + Real.sqrt (63 / 500) < 1.105) := by
  obtain ⟨hl, hr⟩ := sqrt_strict_bounds (x := 63 / 500) (a := 0.3549) (b := 0.355)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact sublevel characterization $f_1(x) \le 805/160$ on `quadFeasibleSpace`. -/
theorem quadObj1_sublevel_three_fifths {x : ℝ} :
    (x ∈ quadFeasibleSpace ∧ quadObj1 x ≤ 805 / 160) ↔
      x ∈ Set.Icc (3 / 8 - Real.sqrt (485 / 1600) / 2)
        (3 / 8 + Real.sqrt (485 / 1600) / 2) := by
  rw [mem_quadFeasibleSpace_iff, quadObj1_le_iff_mem_Icc (by norm_num)]
  have hrad : ((805 / 160 : ℝ) - 2) / 10 = 485 / 1600 := by norm_num
  rw [hrad, Set.mem_Icc]
  have hlow : 0 < 3 / 8 - Real.sqrt (485 / 1600) / 2 := by
    linarith [quadObj1_sublevel_three_fifths_bounds.1.1]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.1], h⟩⟩

/-- Exact sublevel characterization $f_2(x) \le 69/25$ on `quadFeasibleSpace`. -/
theorem quadObj2_sublevel_three_fifths {x : ℝ} :
    (x ∈ quadFeasibleSpace ∧ quadObj2 x ≤ 69 / 25) ↔
      x ∈ Set.Icc (3 / 4 - Real.sqrt (63 / 500)) (3 / 4 + Real.sqrt (63 / 500)) := by
  rw [mem_quadFeasibleSpace_iff, quadObj2_le_iff_mem_Icc (by norm_num)]
  have hrad : ((69 / 25 : ℝ) - 3 / 2) / 10 = 63 / 500 := by norm_num
  rw [hrad, Set.mem_Icc]
  have hlow : 0 < 3 / 4 - Real.sqrt (63 / 500) := by
    linarith [quadObj2_sublevel_three_fifths_bounds.1.1]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.1], h⟩⟩

/-- Exact closed-interval formula for `pointEpsOptimalSpace` at $\hat{x} = 3/5$. -/
theorem pointEpsOptimalSpace_quadBiObj_three_fifths :
    pointEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec (3 / 5) =
      Set.Icc (3 / 4 - Real.sqrt (63 / 500)) (3 / 8 + Real.sqrt (485 / 1600) / 2) := by
  have hb1 := quadObj1_sublevel_three_fifths_bounds
  have hb2 := quadObj2_sublevel_three_fifths_bounds
  ext x
  rw [mem_pointEpsOptimalSpace_iff, Fin.forall_fin_two]
  simp only [quadBiObj_zero, quadBiObj_one, quadEpsVec_zero, quadEpsVec_one,
    one_plus_eps1_mul_quadObj1_three_fifths, one_plus_eps2_mul_quadObj2_three_fifths]
  have hiff :
      (x ∈ quadFeasibleSpace ∧ quadObj1 x ≤ 805 / 160 ∧ quadObj2 x ≤ 69 / 25) ↔
        (x ∈ quadFeasibleSpace ∧ quadObj1 x ≤ 805 / 160) ∧
          (x ∈ quadFeasibleSpace ∧ quadObj2 x ≤ 69 / 25) :=
    ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩, fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hx, h1, h2⟩⟩
  rw [hiff, quadObj1_sublevel_three_fifths, quadObj2_sublevel_three_fifths,
    Set.mem_Icc, Set.mem_Icc, Set.mem_Icc]
  exact ⟨fun ⟨⟨_, hr1⟩, ⟨hl2, _⟩⟩ ↦ ⟨hl2, hr1⟩,
    fun ⟨hl2, hr1⟩ ↦ ⟨⟨by linarith [hb1.1.2, hb2.1.1], hr1⟩,
      ⟨hl2, by linarith [hb1.2.2, hb2.2.1]⟩⟩⟩

/-- Tight numerical enclosures matching $[0.395, 0.65]$ for the fiber endpoints at
$\hat{x} = 3/5$. -/
theorem pointEpsOptimalSpace_quadBiObj_three_fifths_bounds :
    (0.395 < 3 / 4 - Real.sqrt (63 / 500) ∧
      3 / 4 - Real.sqrt (63 / 500) < 0.3951) ∧
    (0.6502 < 3 / 8 + Real.sqrt (485 / 1600) / 2 ∧
      3 / 8 + Real.sqrt (485 / 1600) / 2 < 0.6503) :=
  ⟨quadObj2_sublevel_three_fifths_bounds.1, quadObj1_sublevel_three_fifths_bounds.2⟩

end SinglePointFiber

/-! ### 5. Counterexamples and sharp characterization of $\mathcal{X}^{\boldsymbol{\epsilon}}$ -/

section FullMultiEpsOptimalSpace

/-- Exact upper endpoint $3/8 + \sqrt{241/320}/2$ of the full two-objective
$\boldsymbol{\epsilon}$-optimal space $\mathcal{X}^{\boldsymbol{\epsilon}}$. -/
noncomputable def quadMax : ℝ := 3 / 8 + Real.sqrt (241 / 320) / 2

theorem quadMax_def : quadMax = 3 / 8 + Real.sqrt (241 / 320) / 2 := rfl

/-- Exact lower endpoint $\inf \mathcal{X}^{\boldsymbol{\epsilon}}$ of the full two-objective
$\boldsymbol{\epsilon}$-optimal space. -/
noncomputable def quadMin : ℝ :=
  sInf (multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec)

theorem quadMin_def :
    quadMin = sInf (multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec) := rfl

/-- Tight rational bounds $0.8089 < \mathrm{quadMax} < 0.809$. -/
theorem quadMax_bounds : 0.8089 < quadMax ∧ quadMax < 0.809 := by
  rw [quadMax_def]
  obtain ⟨hl, hr⟩ := sqrt_strict_bounds (x := 241 / 320) (a := 0.8678) (b := 0.868)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Every point $x \in \mathcal{X}^{\boldsymbol{\epsilon}}$ satisfies $f_1(x) \le 305/32$ and
$x \le \mathrm{quadMax}$. -/
theorem le_quadMax_of_mem_multiEpsOptimalSpace {x : ℝ}
    (hx : x ∈ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec) :
    x ≤ quadMax := by
  rw [mem_multiEpsOptimalSpace_iff, paretoSet_quadBiObj] at hx
  rcases hx with ⟨_, xHat, ⟨hxHatL, hxHatR⟩, hle⟩
  have hf1_le : quadObj1 x ≤ (1 + 1 / 4 : ℝ) * quadObj1 xHat := hle 0
  have hxHat_f1 : quadObj1 xHat ≤ 61 / 8 := by
    have hmono : quadObj1 xHat ≤ quadObj1 (3 / 4) :=
      strictMonoOn_quadObj1.monotoneOn (Set.mem_Ici.mpr hxHatL)
        (Set.mem_Ici.mpr (by norm_num)) hxHatR
    have hval : quadObj1 (3 / 4) = 61 / 8 := by rw [quadObj1_def]; norm_num
    linarith
  have hf1_bound : quadObj1 x ≤ 305 / 32 := by linarith
  have hmem := (quadObj1_le_iff_mem_Icc (by norm_num)).mp hf1_bound
  have hrad : ((305 / 32 : ℝ) - 2) / 10 = 241 / 320 := by norm_num
  rw [hrad, Set.mem_Icc] at hmem
  rw [quadMax_def]; exact hmem.2

/-- Upper-endpoint counterexample: no $x > 0.809$ lies in $\mathcal{X}^{\boldsymbol{\epsilon}}$;
in particular both $81/100 = 0.81$ and the heuristic upper bound $21/20 = 1.05$ lie outside
$\mathcal{X}^{\boldsymbol{\epsilon}}$. -/
theorem twenty_one_twentieths_notMem_multiEpsOptimalSpace :
    (21 / 20 : ℝ) ∉ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec ∧
      (81 / 100 : ℝ) ∉ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec := by
  have hmax := quadMax_bounds.2
  exact ⟨fun h ↦ by linarith [le_quadMax_of_mem_multiEpsOptimalSpace h],
    fun h ↦ by linarith [le_quadMax_of_mem_multiEpsOptimalSpace h]⟩

/-- Lower-endpoint counterexample: $1/4 = 0.25$ belongs to $\mathcal{X}^{\boldsymbol{\epsilon}}$
(witnessed by the interior Pareto point $\hat{x} = 17/40 = 0.425 \in [3/8, 3/4]$), even though
$1/4 < 0.263 < 3/8 - \sqrt{1/20}/2$. -/
theorem one_fourth_mem_multiEpsOptimalSpace :
    (1 / 4 : ℝ) ∈ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec ∧
      (1 / 4 : ℝ) < 3 / 8 - Real.sqrt (1 / 20) / 2 := by
  refine ⟨?_, by linarith [epsOptimalSpace_quadObj1_bounds.1.1]⟩
  rw [mem_multiEpsOptimalSpace_iff, mem_quadFeasibleSpace_iff, paretoSet_quadBiObj]
  refine ⟨by norm_num, 17 / 40, by norm_num, ?_⟩
  rw [Fin.forall_fin_two]
  simp only [quadBiObj_zero, quadBiObj_one, quadEpsVec_zero, quadEpsVec_one,
    quadObj1_def, quadObj2_def]
  norm_num

/-- Combined refutation of the extreme-point shortcut interval
$[3/8 - \sqrt{1/20}/2,\; 21/20] \approx [0.263, 1.05]$: $\mathcal{X}^{\boldsymbol{\epsilon}}$ is
neither a subset nor a superset of $[3/8 - \sqrt{1/20}/2,\; 21/20]$, hence unequal to it. -/
theorem multiEpsOptimalSpace_quadBiObj_ne_extremeShortcut :
    ¬ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec ⊆
        Set.Icc (3 / 8 - Real.sqrt (1 / 20) / 2) (21 / 20) ∧
      ¬ Set.Icc (3 / 8 - Real.sqrt (1 / 20) / 2) (21 / 20) ⊆
        multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec ∧
      multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec ≠
        Set.Icc (3 / 8 - Real.sqrt (1 / 20) / 2) (21 / 20) := by
  refine ⟨fun hsub ↦ ?_, fun hsup ↦ ?_, fun heq ↦ ?_⟩
  · have hmem := hsub one_fourth_mem_multiEpsOptimalSpace.1
    linarith [hmem.1, one_fourth_mem_multiEpsOptimalSpace.2]
  · have h21 : (21 / 20 : ℝ) ∈ Set.Icc (3 / 8 - Real.sqrt (1 / 20) / 2) (21 / 20) :=
      ⟨by linarith [epsOptimalSpace_quadObj1_bounds.1.2], le_rfl⟩
    exact twenty_one_twentieths_notMem_multiEpsOptimalSpace.1 (hsup h21)
  · have hmem : (1 / 4 : ℝ) ∈ Set.Icc (3 / 8 - Real.sqrt (1 / 20) / 2) (21 / 20) :=
      heq ▸ one_fourth_mem_multiEpsOptimalSpace.1
    linarith [hmem.1, one_fourth_mem_multiEpsOptimalSpace.2]

private noncomputable def quadFiberLow1 (xHat : ℝ) : ℝ :=
  3 / 8 - Real.sqrt (((5 / 4) * quadObj1 xHat - 2) / 10) / 2

private noncomputable def quadFiberHigh1 (xHat : ℝ) : ℝ :=
  3 / 8 + Real.sqrt (((5 / 4) * quadObj1 xHat - 2) / 10) / 2

private noncomputable def quadFiberLow2 (xHat : ℝ) : ℝ :=
  3 / 4 - Real.sqrt (((8 / 5) * quadObj2 xHat - 3 / 2) / 10)

private noncomputable def quadFiberHigh2 (xHat : ℝ) : ℝ :=
  3 / 4 + Real.sqrt (((8 / 5) * quadObj2 xHat - 3 / 2) / 10)

private noncomputable def quadFiberLow (xHat : ℝ) : ℝ :=
  max (quadFiberLow1 xHat) (quadFiberLow2 xHat)

private noncomputable def quadFiberHigh (xHat : ℝ) : ℝ :=
  min (quadFiberHigh1 xHat) (quadFiberHigh2 xHat)

private lemma continuous_quadFiberLow1 : Continuous quadFiberLow1 :=
  Continuous.sub continuous_const
    (Continuous.div_const
      (Real.continuous_sqrt.comp
        (Continuous.div_const
          (Continuous.sub (Continuous.mul continuous_const continuous_quadObj1) continuous_const)
          10))
      2)

private lemma continuous_quadFiberLow2 : Continuous quadFiberLow2 :=
  Continuous.sub continuous_const
    (Real.continuous_sqrt.comp
      (Continuous.div_const
        (Continuous.sub (Continuous.mul continuous_const continuous_quadObj2) continuous_const)
        10))

private lemma strictAntiOn_quadFiberLow1 :
    StrictAntiOn quadFiberLow1 (Set.Icc (3 / 8) (3 / 4)) := by
  intro x hx y hy hxy
  have hobj : quadObj1 x < quadObj1 y :=
    strictMonoOn_quadObj1 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy
  have hsqrt : Real.sqrt (((5 / 4) * quadObj1 x - 2) / 10) <
      Real.sqrt (((5 / 4) * quadObj1 y - 2) / 10) :=
    Real.sqrt_lt_sqrt (by linarith [two_le_quadObj1 x]) (by linarith)
  change 3 / 8 - Real.sqrt (((5 / 4) * quadObj1 y - 2) / 10) / 2 <
    3 / 8 - Real.sqrt (((5 / 4) * quadObj1 x - 2) / 10) / 2
  linarith

private lemma strictMonoOn_quadFiberLow2 :
    StrictMonoOn quadFiberLow2 (Set.Icc (3 / 8) (3 / 4)) := by
  intro x hx y hy hxy
  have hobj : quadObj2 y < quadObj2 x :=
    strictAntiOn_quadObj2 (Set.mem_Iic.mpr hx.2) (Set.mem_Iic.mpr hy.2) hxy
  have hsqrt : Real.sqrt (((8 / 5) * quadObj2 y - 3 / 2) / 10) <
      Real.sqrt (((8 / 5) * quadObj2 x - 3 / 2) / 10) :=
    Real.sqrt_lt_sqrt (by linarith [three_halves_le_quadObj2 y]) (by linarith)
  change 3 / 4 - Real.sqrt (((8 / 5) * quadObj2 x - 3 / 2) / 10) <
    3 / 4 - Real.sqrt (((8 / 5) * quadObj2 y - 3 / 2) / 10)
  linarith

private lemma pointEpsOptimalSpace_eq_Icc_fiber {xHat : ℝ}
    (hxHat : xHat ∈ Set.Icc (3 / 8) (3 / 4)) :
    pointEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec xHat =
      Set.Icc (quadFiberLow xHat) (quadFiberHigh xHat) := by
  have hc1 : 2 ≤ (5 / 4) * quadObj1 xHat := by linarith [two_le_quadObj1 xHat]
  have hc2 : 3 / 2 ≤ (8 / 5) * quadObj2 xHat := by linarith [three_halves_le_quadObj2 xHat]
  have hf2_max : quadObj2 xHat ≤ 93 / 32 := by
    have hanti : quadObj2 xHat ≤ quadObj2 (3 / 8) :=
      strictAntiOn_quadObj2.antitoneOn (Set.mem_Iic.mpr (by norm_num))
        (Set.mem_Iic.mpr hxHat.2) hxHat.1
    have hval : quadObj2 (3 / 8) = 93 / 32 := by rw [quadObj2_def]; norm_num
    linarith
  have hsqrt_ub : Real.sqrt (((8 / 5) * quadObj2 xHat - 3 / 2) / 10) < 3 / 5 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hlow2_pos : 0 < quadFiberLow2 xHat := by
    change 0 < 3 / 4 - Real.sqrt (((8 / 5) * quadObj2 xHat - 3 / 2) / 10)
    linarith
  ext x
  rw [mem_pointEpsOptimalSpace_iff, Fin.forall_fin_two]
  simp only [quadBiObj_zero, quadBiObj_one, quadEpsVec_zero, quadEpsVec_one]
  have h15 : (1 + 1 / 4 : ℝ) = 5 / 4 := by norm_num
  have h16 : (1 + 3 / 5 : ℝ) = 8 / 5 := by norm_num
  rw [h15, h16, mem_quadFeasibleSpace_iff, quadObj1_le_iff_mem_Icc hc1,
    quadObj2_le_iff_mem_Icc hc2, Set.mem_Icc, Set.mem_Icc, Set.mem_Icc]
  change (0 ≤ x ∧ (quadFiberLow1 xHat ≤ x ∧ x ≤ quadFiberHigh1 xHat) ∧
      quadFiberLow2 xHat ≤ x ∧ x ≤ quadFiberHigh2 xHat) ↔
    max (quadFiberLow1 xHat) (quadFiberLow2 xHat) ≤ x ∧
      x ≤ min (quadFiberHigh1 xHat) (quadFiberHigh2 xHat)
  rw [max_le_iff, le_min_iff]
  exact ⟨fun ⟨_, ⟨hl1, hr1⟩, hl2, hr2⟩ ↦ ⟨⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩,
    fun ⟨⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩ ↦ ⟨by linarith, ⟨hl1, hr1⟩, hl2, hr2⟩⟩

private lemma quadFiberLow_le_self_le_quadFiberHigh {xHat : ℝ}
    (hxHat : xHat ∈ Set.Icc (3 / 8) (3 / 4)) :
    quadFiberLow xHat ≤ xHat ∧ xHat ≤ quadFiberHigh xHat := by
  have hmem : xHat ∈ pointEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec xHat :=
    self_mem_pointEpsOptimalSpace (mem_quadFeasibleSpace_iff.mpr (by linarith [hxHat.1]))
      isNonnegObjectives_quadBiObj quadEpsVec_nonneg
  rwa [pointEpsOptimalSpace_eq_Icc_fiber hxHat, Set.mem_Icc] at hmem

/-- `quadMax` belongs to the fiber at $x_2^\star = 3/4$ and therefore to
$\mathcal{X}^{\boldsymbol{\epsilon}}$. -/
theorem quadMax_mem_multiEpsOptimalSpace :
    quadMax ∈ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec := by
  have hx2Par : (3 / 4 : ℝ) ∈ Multiobjective.paretoSet quadFeasibleSpace quadBiObj := by
    rw [paretoSet_quadBiObj, Set.mem_Icc]; norm_num
  refine pointEpsOptimalSpace_subset_multiEpsOptimalSpace hx2Par ?_
  rw [mem_pointEpsOptimalSpace_iff, mem_quadFeasibleSpace_iff, Fin.forall_fin_two]
  simp only [quadBiObj_zero, quadBiObj_one, quadEpsVec_zero, quadEpsVec_one]
  have hmax := quadMax_bounds
  refine ⟨by linarith [hmax.1], ?_, ?_⟩
  · have hrad : ((1 + 1 / 4 : ℝ) * quadObj1 (3 / 4) - 2) / 10 = 241 / 320 := by
      rw [quadObj1_def]; norm_num
    rw [quadObj1_le_iff_mem_Icc (by rw [quadObj1_def]; norm_num), hrad, Set.mem_Icc, ← quadMax_def]
    exact ⟨by linarith [Real.sqrt_nonneg (241 / 320 : ℝ)], le_rfl⟩
  · rw [quadObj2_def, quadObj2_three_fourths]
    nlinarith [hmax.1, hmax.2]

private lemma exists_coupled_fiber_root_eq_quadMin :
    ∃ xHatMin ∈ Set.Ioo (3 / 8) (3 / 4),
      quadFiberLow1 xHatMin = quadFiberLow2 xHatMin ∧
        quadMin = quadFiberLow xHatMin ∧
        (∀ x ∈ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec,
          quadFiberLow xHatMin ≤ x) := by
  let g : ℝ → ℝ := fun x ↦ quadFiberLow1 x - quadFiberLow2 x
  have hg_cont : ContinuousOn g (Set.Icc (3 / 8) (3 / 4)) :=
    (continuous_quadFiberLow1.sub continuous_quadFiberLow2).continuousOn
  have hg_left : 0 < g (3 / 8) := by
    have h1 : ((5 / 4) * quadObj1 (3 / 8) - 2) / 10 = 1 / 20 := by
      rw [quadObj1_three_eighths]; norm_num
    have h2 : ((8 / 5) * quadObj2 (3 / 8) - 3 / 2) / 10 = 63 / 200 := by
      rw [quadObj2_def]; norm_num
    have hsq2 : (0.56 : ℝ) < Real.sqrt (63 / 200) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    change 0 < (3 / 8 - Real.sqrt (((5 / 4) * quadObj1 (3 / 8) - 2) / 10) / 2) -
      (3 / 4 - Real.sqrt (((8 / 5) * quadObj2 (3 / 8) - 3 / 2) / 10))
    rw [h1, h2]; linarith [epsOptimalSpace_quadObj1_bounds.1.1, hsq2]
  have hg_right : g (3 / 4) < 0 := by
    have h1 : ((5 / 4) * quadObj1 (3 / 4) - 2) / 10 = 241 / 320 := by
      rw [quadObj1_def]; norm_num
    have h2 : ((8 / 5) * quadObj2 (3 / 4) - 3 / 2) / 10 = (3 / 10 : ℝ) ^ 2 := by
      rw [quadObj2_three_fourths]; norm_num
    have hsq2 : Real.sqrt ((3 / 10 : ℝ) ^ 2) = 3 / 10 := Real.sqrt_sq (by norm_num)
    change (3 / 8 - Real.sqrt (((5 / 4) * quadObj1 (3 / 4) - 2) / 10) / 2) -
      (3 / 4 - Real.sqrt (((8 / 5) * quadObj2 (3 / 4) - 3 / 2) / 10)) < 0
    rw [h1, h2, hsq2]
    have hmax := quadMax_bounds.1
    rw [quadMax_def] at hmax; linarith
  obtain ⟨xHatMin, hxIcc, hg0⟩ :=
    intermediate_value_Icc' (by norm_num : (3 / 8 : ℝ) ≤ 3 / 4) hg_cont ⟨hg_right.le, hg_left.le⟩
  have hne_left : xHatMin ≠ 3 / 8 := fun heq ↦ by rw [heq] at hg0; linarith
  have hne_right : xHatMin ≠ 3 / 4 := fun heq ↦ by rw [heq] at hg0; linarith
  have hxMinIoo : xHatMin ∈ Set.Ioo (3 / 8) (3 / 4) :=
    ⟨lt_of_le_of_ne hxIcc.1 hne_left.symm, lt_of_le_of_ne hxIcc.2 hne_right⟩
  have hroot : quadFiberLow1 xHatMin = quadFiberLow2 xHatMin := sub_eq_zero.mp hg0
  have hxMinPar : xHatMin ∈ Multiobjective.paretoSet quadFeasibleSpace quadBiObj := by
    rwa [paretoSet_quadBiObj]
  have hself := quadFiberLow_le_self_le_quadFiberHigh hxIcc
  have hlow_mem :
      quadFiberLow xHatMin ∈ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec :=
    pointEpsOptimalSpace_subset_multiEpsOptimalSpace hxMinPar <| by
      rw [pointEpsOptimalSpace_eq_Icc_fiber hxIcc, Set.mem_Icc]
      exact ⟨le_rfl, hself.1.trans hself.2⟩
  have hforall_ge : ∀ x ∈ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec,
      quadFiberLow xHatMin ≤ x := by
    intro x hx
    rw [multiEpsOptimalSpace_eq_biUnion, Set.mem_iUnion₂] at hx
    rcases hx with ⟨xHat, hxHatPar, hxFib⟩
    rw [paretoSet_quadBiObj] at hxHatPar
    rw [pointEpsOptimalSpace_eq_Icc_fiber hxHatPar, Set.mem_Icc] at hxFib
    have hmin_val : quadFiberLow xHatMin = quadFiberLow1 xHatMin := by
      change max (quadFiberLow1 xHatMin) (quadFiberLow2 xHatMin) = quadFiberLow1 xHatMin
      rw [hroot, max_self]
    rcases lt_trichotomy xHat xHatMin with hlt | rfl | hgt
    · have h1 := strictAntiOn_quadFiberLow1 hxHatPar hxIcc hlt
      exact ((hmin_val ▸ h1).trans_le (le_max_left _ _)).le.trans hxFib.1
    · exact hxFib.1
    · have h2 := strictMonoOn_quadFiberLow2 hxIcc hxHatPar hgt
      have hlt_low : quadFiberLow xHatMin < quadFiberLow xHat := by
        rw [hmin_val, hroot]; exact h2.trans_le (le_max_right _ _)
      exact hlt_low.le.trans hxFib.1
  have hquadMin_eq : quadMin = quadFiberLow xHatMin := by
    rw [quadMin_def]
    exact le_antisymm (csInf_le ⟨quadFiberLow xHatMin, hforall_ge⟩ hlow_mem)
      (le_csInf ⟨quadFiberLow xHatMin, hlow_mem⟩ hforall_ge)
  exact ⟨xHatMin, hxMinIoo, hroot, hquadMin_eq, hforall_ge⟩

/-- Sharp repaired interval theorem: `multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec`
equals the exact closed interval `Set.Icc quadMin quadMax`, and is therefore nonempty, compact,
convex, and order-connected. -/
theorem multiEpsOptimalSpace_quadBiObj_eq_Icc :
    multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec =
      Set.Icc quadMin quadMax := by
  obtain ⟨xHatMin, hxMinIoo, _, hquadMin_eq, hforall_ge⟩ := exists_coupled_fiber_root_eq_quadMin
  have hxMinIcc : xHatMin ∈ Set.Icc (3 / 8) (3 / 4) := ⟨hxMinIoo.1.le, hxMinIoo.2.le⟩
  have hxMinPar : xHatMin ∈ Multiobjective.paretoSet quadFeasibleSpace quadBiObj := by
    rwa [paretoSet_quadBiObj]
  have hself := quadFiberLow_le_self_le_quadFiberHigh hxMinIcc
  ext z
  rw [Set.mem_Icc]
  constructor
  · exact fun hz ↦ ⟨hquadMin_eq ▸ hforall_ge z hz, le_quadMax_of_mem_multiEpsOptimalSpace hz⟩
  · rintro ⟨hzL, hzR⟩
    by_cases hz1 : z ≤ xHatMin
    · refine pointEpsOptimalSpace_subset_multiEpsOptimalSpace hxMinPar ?_
      rw [pointEpsOptimalSpace_eq_Icc_fiber hxMinIcc, Set.mem_Icc]
      exact ⟨hquadMin_eq ▸ hzL, hz1.trans hself.2⟩
    · push Not at hz1
      by_cases hz2 : z ≤ 3 / 4
      · refine paretoSet_subset_multiEpsOptimalSpace isNonnegObjectives_quadBiObj
          quadEpsVec_nonneg ?_
        rw [paretoSet_quadBiObj, Set.mem_Icc]
        exact ⟨hxMinIcc.1.trans hz1.le, hz2⟩
      · push Not at hz2
        have hx2Par : (3 / 4 : ℝ) ∈ Multiobjective.paretoSet quadFeasibleSpace quadBiObj := by
          rw [paretoSet_quadBiObj, Set.mem_Icc]; norm_num
        refine pointEpsOptimalSpace_subset_multiEpsOptimalSpace hx2Par ?_
        have hx2Icc : (3 / 4 : ℝ) ∈ Set.Icc (3 / 8) (3 / 4) := by norm_num
        have hself2 := quadFiberLow_le_self_le_quadFiberHigh hx2Icc
        have hmaxFib :
            quadMax ∈ pointEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec (3 / 4) := by
          rw [pointEpsOptimalSpace_eq_Icc_fiber hx2Icc, Set.mem_Icc]
          have hrad1 : ((5 / 4) * quadObj1 (3 / 4) - 2) / 10 = 241 / 320 := by
            rw [quadObj1_def]; norm_num
          have hrad2 : ((8 / 5) * quadObj2 (3 / 4) - 3 / 2) / 10 = (3 / 10 : ℝ) ^ 2 := by
            rw [quadObj2_three_fourths]; norm_num
          have hh1 : quadFiberHigh1 (3 / 4) = quadMax := by
            change 3 / 8 + Real.sqrt (((5 / 4) * quadObj1 (3 / 4) - 2) / 10) / 2 = quadMax
            rw [hrad1, quadMax_def]
          have hh2 : quadFiberHigh2 (3 / 4) = 21 / 20 := by
            change 3 / 4 + Real.sqrt (((8 / 5) * quadObj2 (3 / 4) - 3 / 2) / 10) = 21 / 20
            rw [hrad2, Real.sqrt_sq (by norm_num)]; norm_num
          refine ⟨hself2.1.trans (by linarith [quadMax_bounds.1]), ?_⟩
          change quadMax ≤ min (quadFiberHigh1 (3 / 4)) (quadFiberHigh2 (3 / 4))
          rw [hh1, hh2, le_min_iff]
          exact ⟨le_rfl, by linarith [quadMax_bounds.2]⟩
        rw [pointEpsOptimalSpace_eq_Icc_fiber hx2Icc, Set.mem_Icc] at hmaxFib ⊢
        exact ⟨hself2.1.trans hz2.le, hzR.trans hmaxFib.2⟩

/-- Nonemptiness, compactness, and convexity of the full two-objective
$\boldsymbol{\epsilon}$-optimal space $\mathcal{X}^{\boldsymbol{\epsilon}}$. -/
theorem isCompact_and_convex_multiEpsOptimalSpace_quadBiObj :
    (multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec).Nonempty ∧
      IsCompact (multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec) ∧
      Convex ℝ (multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec) := by
  have hne : (multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec).Nonempty :=
    ⟨quadMax, quadMax_mem_multiEpsOptimalSpace⟩
  rw [multiEpsOptimalSpace_quadBiObj_eq_Icc]
  exact ⟨multiEpsOptimalSpace_quadBiObj_eq_Icc ▸ hne, isCompact_Icc, convex_Icc quadMin quadMax⟩

/-- Tight rational bounds $246/1000 < \mathrm{quadMin} < 247/1000$ (`0.246 < quadMin < 0.247`),
strictly below $1/4 < 263/1000 < 3/8 - \sqrt{1/20}/2$. -/
theorem quadMin_bounds : 246 / 1000 < quadMin ∧ quadMin < 247 / 1000 := by
  have hmin_mem : quadMin ∈ multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec := by
    have hmem : quadMax ∈ Set.Icc quadMin quadMax :=
      multiEpsOptimalSpace_quadBiObj_eq_Icc ▸ quadMax_mem_multiEpsOptimalSpace
    rw [multiEpsOptimalSpace_quadBiObj_eq_Icc, Set.mem_Icc]
    exact ⟨le_rfl, hmem.1⟩
  constructor
  · by_contra hle
    push Not at hle
    rw [mem_multiEpsOptimalSpace_iff, mem_quadFeasibleSpace_iff, paretoSet_quadBiObj] at hmin_mem
    rcases hmin_mem with ⟨hq0, xHat, ⟨hxL, hxR⟩, hfib⟩
    have hf1 : quadObj1 quadMin ≤ (1 + 1 / 4 : ℝ) * quadObj1 xHat := hfib 0
    have hf2 : quadObj2 quadMin ≤ (1 + 3 / 5 : ℝ) * quadObj2 xHat := hfib 1
    rw [quadObj1_def, quadObj1_def] at hf1
    rw [quadObj2_def, quadObj2_def] at hf2
    by_cases hsplit : xHat ≤ 43 / 100
    · nlinarith
    · push Not at hsplit; nlinarith
  · have h2469 : (24699 / 100000 : ℝ) ∈
        multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec := by
      rw [mem_multiEpsOptimalSpace_iff, mem_quadFeasibleSpace_iff, paretoSet_quadBiObj]
      refine ⟨by norm_num, 1077 / 2500, by norm_num, ?_⟩
      rw [Fin.forall_fin_two]
      simp only [quadBiObj_zero, quadBiObj_one, quadEpsVec_zero, quadEpsVec_one,
        quadObj1_def, quadObj2_def]
      norm_num
    rw [multiEpsOptimalSpace_quadBiObj_eq_Icc, Set.mem_Icc] at h2469
    linarith [h2469.1]

/-- Coupled boundary characterization at `quadMin`: there exists a unique interior Pareto point
`xHatMin ∈ Set.Ioo (3 / 8) (3 / 4)` where both objective constraints bind simultaneously
(`quadObj1 quadMin = (5 / 4) * quadObj1 xHatMin ∧ quadObj2 quadMin = (8 / 5) * quadObj2 xHatMin`).
-/
theorem existsUnique_coupled_active_pareto_at_quadMin :
    ∃! xHatMin,
      xHatMin ∈ Set.Ioo (3 / 8) (3 / 4) ∧
        quadObj1 quadMin = (5 / 4) * quadObj1 xHatMin ∧
        quadObj2 quadMin = (8 / 5) * quadObj2 xHatMin := by
  obtain ⟨xHatMin, hxMinIoo, hroot, hquadMin_eq, _⟩ := exists_coupled_fiber_root_eq_quadMin
  have hmin1 : quadMin = quadFiberLow1 xHatMin := by
    rw [hquadMin_eq]
    change max (quadFiberLow1 xHatMin) (quadFiberLow2 xHatMin) = quadFiberLow1 xHatMin
    rw [hroot, max_self]
  have hmin2 : quadMin = quadFiberLow2 xHatMin := hmin1.trans hroot
  have heq1 : quadObj1 quadMin = (5 / 4) * quadObj1 xHatMin := by
    have hrad_nonneg : 0 ≤ ((5 / 4) * quadObj1 xHatMin - 2) / 10 := by
      linarith [two_le_quadObj1 xHatMin]
    have hsub : 2 * quadMin - 3 / 4 = -Real.sqrt (((5 / 4) * quadObj1 xHatMin - 2) / 10) := by
      rw [hmin1]
      change 2 * (3 / 8 - Real.sqrt (((5 / 4) * quadObj1 xHatMin - 2) / 10) / 2) - 3 / 4 = _
      ring
    rw [quadObj1_def, hsub, neg_sq, Real.sq_sqrt hrad_nonneg]; ring
  have heq2 : quadObj2 quadMin = (8 / 5) * quadObj2 xHatMin := by
    have hrad_nonneg : 0 ≤ ((8 / 5) * quadObj2 xHatMin - 3 / 2) / 10 := by
      linarith [three_halves_le_quadObj2 xHatMin]
    have hsub : quadMin - 3 / 4 = -Real.sqrt (((8 / 5) * quadObj2 xHatMin - 3 / 2) / 10) := by
      rw [hmin2]
      change (3 / 4 - Real.sqrt (((8 / 5) * quadObj2 xHatMin - 3 / 2) / 10)) - 3 / 4 = _
      ring
    rw [quadObj2_def, hsub, neg_sq, Real.sq_sqrt hrad_nonneg]; ring
  refine ⟨xHatMin, ⟨hxMinIoo, heq1, heq2⟩, ?_⟩
  rintro y ⟨hyIoo, hy1, _⟩
  exact strictMonoOn_quadObj1.injOn (Set.mem_Ici.mpr hyIoo.1.le)
    (Set.mem_Ici.mpr hxMinIoo.1.le) (by linarith)

end FullMultiEpsOptimalSpace

/-! ### 6. Three approximate Pareto fronts, strict space inclusions, and threshold comparison -/

section ApproximateParetoGrids

/-- Three-point well-spread approximate Pareto front $\{3/8, 9/16, 3/4\}$ across $[3/8, 3/4]$. -/
noncomputable def quadApproxGrid3 : Finset ℝ := ({3 / 8, 9 / 16, 3 / 4} : Finset ℝ)

theorem quadApproxGrid3_def : quadApproxGrid3 = ({3 / 8, 9 / 16, 3 / 4} : Finset ℝ) := rfl

@[simp, grind =]
theorem mem_quadApproxGrid3_iff {x : ℝ} :
    x ∈ quadApproxGrid3 ↔ x = 3 / 8 ∨ x = 9 / 16 ∨ x = 3 / 4 := by
  simp [quadApproxGrid3_def]

/-- Eleven-point clustered approximate Pareto front $\{21/40 + k \cdot (3/400) \mid 0 \le k < 11\}$
concentrated in $[0.525, 0.600] \subset [3/8, 3/4]$. -/
noncomputable def quadApproxGrid11Clustered : Finset ℝ :=
  (Finset.range 11).image (fun k : ℕ ↦ (21 : ℝ) / 40 + (k : ℝ) * (3 / 400))

theorem quadApproxGrid11Clustered_def :
    quadApproxGrid11Clustered =
      (Finset.range 11).image (fun k : ℕ ↦ (21 : ℝ) / 40 + (k : ℝ) * (3 / 400)) := rfl

@[simp, grind =]
theorem mem_quadApproxGrid11Clustered_iff {x : ℝ} :
    x ∈ quadApproxGrid11Clustered ↔
      ∃ k : ℕ, k < 11 ∧ (21 : ℝ) / 40 + (k : ℝ) * (3 / 400) = x := by
  simp [quadApproxGrid11Clustered_def]

/-- Eleven-point well-spread approximate Pareto front $\{3/8 + k \cdot (3/80) \mid 0 \le k < 11\}$
uniformly spanning $[3/8, 3/4]$. -/
noncomputable def quadApproxGrid11Spread : Finset ℝ :=
  (Finset.range 11).image (fun k : ℕ ↦ (3 : ℝ) / 8 + (k : ℝ) * (3 / 80))

theorem quadApproxGrid11Spread_def :
    quadApproxGrid11Spread =
      (Finset.range 11).image (fun k : ℕ ↦ (3 : ℝ) / 8 + (k : ℝ) * (3 / 80)) := rfl

@[simp, grind =]
theorem mem_quadApproxGrid11Spread_iff {x : ℝ} :
    x ∈ quadApproxGrid11Spread ↔
      ∃ k : ℕ, k < 11 ∧ (3 : ℝ) / 8 + (k : ℝ) * (3 / 80) = x := by
  simp [quadApproxGrid11Spread_def]

/-- Exact objective vectors of `quadApproxGrid3`: $(2, 93/32)$, $(109/32, 237/128)$, and
$(61/8, 3/2)$, matching the two-decimal rounded table $[(2.0, 2.91), (3.41, 1.85), (7.62, 1.5)]$. -/
theorem quadApproxGrid3_objective_values :
    quadBiObj (3 / 8) = ![2, 93 / 32] ∧
      quadBiObj (9 / 16) = ![109 / 32, 237 / 128] ∧
      quadBiObj (3 / 4) = ![61 / 8, 3 / 2] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext k; fin_cases k <;> simp [quadObj1_def, quadObj2_def] <;> norm_num)

/-- `quadApproxGrid3` is a $3$-point approximate Pareto front for `(quadFeasibleSpace,
quadBiObj)`. -/
theorem isApproxParetoFront_quadApproxGrid3 :
    IsApproxParetoFront quadFeasibleSpace quadBiObj 3 quadApproxGrid3 := by
  rw [isApproxParetoFront_iff, paretoSet_quadBiObj]
  refine ⟨?_, ?_⟩
  · rw [quadApproxGrid3_def, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  · intro x hx
    rw [Finset.mem_coe, mem_quadApproxGrid3_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num

/-- `quadApproxGrid11Clustered` is an $11$-point approximate Pareto front for
`(quadFeasibleSpace, quadBiObj)`. -/
theorem isApproxParetoFront_quadApproxGrid11Clustered :
    IsApproxParetoFront quadFeasibleSpace quadBiObj 11 quadApproxGrid11Clustered := by
  rw [isApproxParetoFront_iff, paretoSet_quadBiObj]
  refine ⟨?_, ?_⟩
  · rw [quadApproxGrid11Clustered_def, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  · intro x hx
    rw [Finset.mem_coe, mem_quadApproxGrid11Clustered_iff] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk10N : k ≤ 10 := by omega
    have hk10 : (k : ℝ) ≤ 10 := by exact_mod_cast hk10N
    rw [Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

/-- `quadApproxGrid11Spread` is an $11$-point approximate Pareto front for
`(quadFeasibleSpace, quadBiObj)`. -/
theorem isApproxParetoFront_quadApproxGrid11Spread :
    IsApproxParetoFront quadFeasibleSpace quadBiObj 11 quadApproxGrid11Spread := by
  rw [isApproxParetoFront_iff, paretoSet_quadBiObj]
  refine ⟨?_, ?_⟩
  · rw [quadApproxGrid11Spread_def, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  · intro x hx
    rw [Finset.mem_coe, mem_quadApproxGrid11Spread_iff] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk10N : k ≤ 10 := by omega
    have hk10 : (k : ℝ) ≤ 10 := by exact_mod_cast hk10N
    rw [Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

/-- The $3$-point well-spread grid `quadApproxGrid3` is a subset of `quadApproxGrid11Spread`
(realized at indices $k = 0, 5, 10$). -/
theorem quadApproxGrid3_subset_quadApproxGrid11Spread :
    quadApproxGrid3 ⊆ quadApproxGrid11Spread := by
  intro x hx
  rw [mem_quadApproxGrid3_iff] at hx
  rw [mem_quadApproxGrid11Spread_iff]
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num, by norm_num⟩

/-- Exact minimum $3/8 - \sqrt{1/20}/2$ of `approxMultiEpsOptimalSpace` over `quadApproxGrid3`. -/
theorem csInf_approxMultiEpsOptimalSpace_quadApproxGrid3 :
    sInf (approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj quadApproxGrid3 quadEpsVec) =
      3 / 8 - Real.sqrt (1 / 20) / 2 := by
  let S3 := approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj quadApproxGrid3 quadEpsVec
  have hmem_min : 3 / 8 - Real.sqrt (1 / 20) / 2 ∈ S3 := by
    have h38 : (3 / 8 : ℝ) ∈ quadApproxGrid3 := by simp
    refine pointEpsOptimalSpace_subset_approxMultiEpsOptimalSpace h38 ?_
    rw [mem_pointEpsOptimalSpace_iff, mem_quadFeasibleSpace_iff, Fin.forall_fin_two]
    simp only [quadBiObj_zero, quadBiObj_one, quadEpsVec_zero, quadEpsVec_one]
    have hb := epsOptimalSpace_quadObj1_bounds.1
    refine ⟨by linarith [hb.1], ?_, ?_⟩
    · have hx : 3 / 8 - Real.sqrt (1 / 20) / 2 ∈
          epsOptimalSpace quadFeasibleSpace quadObj1 (3 / 8) (1 / 4) := by
        rw [epsOptimalSpace_quadObj1_eq_Icc, Set.mem_Icc]
        exact ⟨le_rfl, by linarith [Real.sqrt_nonneg (1 / 20 : ℝ)]⟩
      exact (mem_epsOptimalSpace_iff.mp hx).2
    · rw [quadObj2_def, quadObj2_def]
      nlinarith [hb.1, hb.2]
  have hlb : ∀ x ∈ S3, 3 / 8 - Real.sqrt (1 / 20) / 2 ≤ x := by
    intro x hx
    rw [mem_approxMultiEpsOptimalSpace_iff] at hx
    rcases hx with ⟨hxFeas, xHat, hxHat, hle⟩
    rw [mem_quadApproxGrid3_iff] at hxHat
    rcases hxHat with rfl | rfl | rfl
    · have h0 : x ∈ epsOptimalSpace quadFeasibleSpace quadObj1 (3 / 8) (1 / 4) :=
        mem_epsOptimalSpace_iff.mpr ⟨hxFeas, hle 0⟩
      rw [epsOptimalSpace_quadObj1_eq_Icc, Set.mem_Icc] at h0
      exact h0.1
    · have hf2 : quadObj2 x ≤ (1 + 3 / 5 : ℝ) * quadObj2 (9 / 16) := hle 1
      rw [quadObj2_def, quadObj2_def] at hf2
      have hxge : 0.3 < x := by nlinarith
      linarith [epsOptimalSpace_quadObj1_bounds.1.2]
    · have hf2 : quadObj2 x ≤ (1 + 3 / 5 : ℝ) * quadObj2 (3 / 4) := hle 1
      rw [quadObj2_def, quadObj2_three_fourths] at hf2
      have hxge : 0.44 < x := by nlinarith
      linarith [epsOptimalSpace_quadObj1_bounds.1.2]
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem_min) (le_csInf ⟨_, hmem_min⟩ hlb)

private lemma thirty_two_125_mem_approxSpread :
    (32 / 125 : ℝ) ∈
      approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj quadApproxGrid11Spread quadEpsVec := by
  have h33 : (33 / 80 : ℝ) ∈ quadApproxGrid11Spread :=
    mem_quadApproxGrid11Spread_iff.mpr ⟨1, by norm_num, by norm_num⟩
  refine pointEpsOptimalSpace_subset_approxMultiEpsOptimalSpace h33 ?_
  rw [mem_pointEpsOptimalSpace_iff, mem_quadFeasibleSpace_iff, Fin.forall_fin_two]
  simp only [quadBiObj_zero, quadBiObj_one, quadEpsVec_zero, quadEpsVec_one,
    quadObj1_def, quadObj2_def]
  norm_num

/-- Strict inclusion chain of approximate $\boldsymbol{\epsilon}$-optimal spaces:
$\mathcal{X}^{\boldsymbol{\epsilon}}_{\mathrm{Grid3}} \subset
\mathcal{X}^{\boldsymbol{\epsilon}}_{\mathrm{Grid11Spread}} \subset
\mathcal{X}^{\boldsymbol{\epsilon}}$. -/
theorem approxMultiEpsOptimalSpace_quadApproxGrid_strict_chain :
    approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj quadApproxGrid3 quadEpsVec ⊂
      approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj quadApproxGrid11Spread quadEpsVec ∧
    approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj quadApproxGrid11Spread quadEpsVec ⊂
      multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec := by
  refine ⟨⟨approxMultiEpsOptimalSpace_mono_finset quadApproxGrid3_subset_quadApproxGrid11Spread,
    ?_⟩, ⟨isApproxParetoFront_quadApproxGrid11Spread.approxMultiEpsOptimalSpace_subset quadEpsVec,
    ?_⟩⟩
  · intro hsub
    have h256_g3 := hsub thirty_two_125_mem_approxSpread
    have hle : 3 / 8 - Real.sqrt (1 / 20) / 2 ≤ 32 / 125 := by
      rw [← csInf_approxMultiEpsOptimalSpace_quadApproxGrid3]
      refine csInf_le ⟨0, fun y hy ↦ ?_⟩ h256_g3
      exact mem_quadFeasibleSpace_iff.mp (approxMultiEpsOptimalSpace_subset _ _ _ _ hy)
    linarith [epsOptimalSpace_quadObj1_bounds.1.1]
  · intro hsub
    have h14_spread := hsub one_fourth_mem_multiEpsOptimalSpace.1
    rw [mem_approxMultiEpsOptimalSpace_iff] at h14_spread
    rcases h14_spread with ⟨_, xHat, hxHat, hle⟩
    rw [mem_quadApproxGrid11Spread_iff] at hxHat
    rcases hxHat with ⟨k, hk, rfl⟩
    by_cases hk1 : k ≤ 1
    · have hkR : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hf1 : quadObj1 (1 / 4) ≤ (1 + 1 / 4 : ℝ) * quadObj1 ((3 : ℝ) / 8 + k * (3 / 80)) :=
        hle 0
      rw [quadObj1_def, quadObj1_def] at hf1
      nlinarith
    · have hk2N : 2 ≤ k := by omega
      have hk10N : k ≤ 10 := by omega
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2N
      have hk10 : (k : ℝ) ≤ 10 := by exact_mod_cast hk10N
      have hf2 : quadObj2 (1 / 4) ≤ (1 + 3 / 5 : ℝ) * quadObj2 ((3 : ℝ) / 8 + k * (3 / 80)) :=
        hle 1
      rw [quadObj2_def, quadObj2_def] at hf2
      nlinarith

/-- One-dimensional vector-space feasible set `{v : Fin 1 → ℝ | 0 ≤ v 0}` lifting
`quadFeasibleSpace` to `Fin 1 → ℝ` for linear-sum threshold evaluation. -/
def quadFeasibleVec : Set (Fin 1 → ℝ) := {v | v 0 ∈ quadFeasibleSpace}

theorem quadFeasibleVec_def : quadFeasibleVec = {v | v 0 ∈ quadFeasibleSpace} := rfl

@[simp, grind =]
theorem mem_quadFeasibleVec_iff {v : Fin 1 → ℝ} : v ∈ quadFeasibleVec ↔ 0 ≤ v 0 := Iff.rfl

/-- Bi-objective map on `Fin 1 → ℝ` evaluating `quadBiObj` at coordinate `0`. -/
noncomputable def quadBiObjVec (v : Fin 1 → ℝ) : Fin 2 → ℝ := quadBiObj (v 0)

theorem quadBiObjVec_def (v : Fin 1 → ℝ) : quadBiObjVec v = quadBiObj (v 0) := rfl

@[simp, grind =]
theorem quadBiObjVec_apply (v : Fin 1 → ℝ) (k : Fin 2) :
    quadBiObjVec v k = quadBiObj (v 0) k := rfl

/-- Binary unit direction vector `d = 1` on `Fin 1 → ℝ`, representing the threshold family
$x \ge c$. -/
def quadUnitDir : Fin 1 → ℝ := 1

theorem quadUnitDir_def : quadUnitDir = 1 := rfl

/-- `quadUnitDir` is a binary `{0, 1}` direction vector. -/
theorem isBinaryVec_quadUnitDir : Optimization.IsBinaryVec quadUnitDir :=
  Optimization.isBinaryVec_one

/-- Order-preserving embedding lifting a finite grid `Pm : Finset ℝ` to `Finset (Fin 1 → ℝ)`. -/
def quadLiftFinset (Pm : Finset ℝ) : Finset (Fin 1 → ℝ) :=
  Pm.map ⟨fun x _ ↦ x, fun _ _ h ↦ congr_fun h 0⟩

theorem quadLiftFinset_def (Pm : Finset ℝ) :
    quadLiftFinset Pm = Pm.map ⟨fun x _ ↦ x, fun _ _ h ↦ congr_fun h 0⟩ := rfl

@[simp, grind =]
theorem mem_quadLiftFinset_iff {Pm : Finset ℝ} {v : Fin 1 → ℝ} :
    v ∈ quadLiftFinset Pm ↔ v 0 ∈ Pm := by
  rw [quadLiftFinset_def, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hv
    refine ⟨v 0, hv, ?_⟩
    ext i
    rw [Subsingleton.elim i 0]
    rfl

private lemma isNonnegObjectives_quadBiObjVec :
    IsNonnegObjectives quadFeasibleVec quadBiObjVec := by
  rw [isNonnegObjectives_iff]
  exact fun v hv k ↦ isNonnegObjectives_quadBiObj.apply_nonneg hv k

private lemma mem_paretoSet_quadBiObjVec_iff {v : Fin 1 → ℝ} :
    v ∈ Multiobjective.paretoSet quadFeasibleVec quadBiObjVec ↔
      v 0 ∈ Multiobjective.paretoSet quadFeasibleSpace quadBiObj := by
  rw [mem_paretoSet_paper_iff, mem_paretoSet_paper_iff, mem_quadFeasibleVec_iff,
    mem_quadFeasibleSpace_iff]
  refine and_congr_right fun _ ↦ not_congr ?_
  exact ⟨fun ⟨vHat, hvHat, hle, i, hlt⟩ ↦ ⟨vHat 0, hvHat, hle, i, hlt⟩,
    fun ⟨xHat, hxHat, hle, i, hlt⟩ ↦ ⟨fun _ ↦ xHat, hxHat, hle, i, hlt⟩⟩

/-- Lifting an `m`-point approximate Pareto front on `ℝ` yields an `m`-point approximate Pareto
front on `Fin 1 → ℝ`. -/
theorem isApproxParetoFront_quadLiftFinset {m : ℕ} {Pm : Finset ℝ}
    (h : IsApproxParetoFront quadFeasibleSpace quadBiObj m Pm) :
    IsApproxParetoFront quadFeasibleVec quadBiObjVec m (quadLiftFinset Pm) := by
  rw [isApproxParetoFront_iff] at h ⊢
  refine ⟨by rw [quadLiftFinset_def, Finset.card_map, h.1], fun v hv ↦ ?_⟩
  rw [Finset.mem_coe, mem_quadLiftFinset_iff] at hv
  exact mem_paretoSet_quadBiObjVec_iff.mpr (h.2 hv)

private lemma dotProduct_quadUnitDir (v : Fin 1 → ℝ) : dotProduct quadUnitDir v = v 0 := by
  simp [quadUnitDir_def, dotProduct]

private lemma image_multiEpsOptimalSpace_quadBiObjVec :
    dotProduct quadUnitDir '' multiEpsOptimalSpace quadFeasibleVec quadBiObjVec quadEpsVec =
      multiEpsOptimalSpace quadFeasibleSpace quadBiObj quadEpsVec := by
  ext x
  simp only [Set.mem_image, dotProduct_quadUnitDir, mem_multiEpsOptimalSpace_iff,
    mem_paretoSet_quadBiObjVec_iff, mem_quadFeasibleVec_iff, mem_quadFeasibleSpace_iff,
    quadBiObjVec_apply]
  constructor
  · rintro ⟨v, ⟨hv0, vHat, hvHat, hle⟩, rfl⟩
    exact ⟨hv0, vHat 0, hvHat, hle⟩
  · rintro ⟨hx0, xHat, hxHat, hle⟩
    exact ⟨fun _ ↦ x, ⟨hx0, fun _ ↦ xHat, hxHat, hle⟩, rfl⟩

private lemma image_approxMultiEpsOptimalSpace_quadBiObjVec (Pm : Finset ℝ) :
    dotProduct quadUnitDir ''
        approxMultiEpsOptimalSpace quadFeasibleVec quadBiObjVec (quadLiftFinset Pm) quadEpsVec =
      approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj Pm quadEpsVec := by
  ext x
  simp only [Set.mem_image, dotProduct_quadUnitDir, mem_approxMultiEpsOptimalSpace_iff,
    mem_quadLiftFinset_iff, mem_quadFeasibleVec_iff, mem_quadFeasibleSpace_iff,
    quadBiObjVec_apply]
  constructor
  · rintro ⟨v, ⟨hv0, vHat, hvHat, hle⟩, rfl⟩
    exact ⟨hv0, vHat 0, hvHat, hle⟩
  · rintro ⟨hx0, xHat, hxHat, hle⟩
    exact ⟨fun _ ↦ x, ⟨hx0, fun _ ↦ xHat, hxHat, hle⟩, rfl⟩

/-- Exact identity between `multiOptimalThreshold` on `Fin 1 → ℝ` for `quadUnitDir` and
`quadMin`. -/
theorem multiOptimalThreshold_quadBiObjVec_eq_quadMin :
    multiOptimalThreshold quadFeasibleVec quadBiObjVec quadEpsVec quadUnitDir = quadMin := by
  rw [multiOptimalThreshold_def, image_multiEpsOptimalSpace_quadBiObjVec, quadMin_def]

/-- Exact evaluation of `alg2Threshold` on `quadLiftFinset Pm` as the infimum of
`approxMultiEpsOptimalSpace` on `ℝ`. -/
theorem alg2Threshold_quadLiftFinset_eq_csInf {Pm : Finset ℝ}
    (hPm : (quadLiftFinset Pm).Nonempty)
    (hPmFeas : (↑Pm : Set ℝ) ⊆ quadFeasibleSpace) :
    alg2Threshold quadFeasibleVec quadBiObjVec (quadLiftFinset Pm) hPm quadEpsVec quadUnitDir =
      sInf (approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj Pm quadEpsVec) := by
  have hPmVecFeas : (↑(quadLiftFinset Pm) : Set (Fin 1 → ℝ)) ⊆ quadFeasibleVec := by
    intro v hv
    rw [Finset.mem_coe, mem_quadLiftFinset_iff] at hv
    exact hPmFeas hv
  have hbdd : BddBelow (dotProduct quadUnitDir ''
      approxMultiEpsOptimalSpace quadFeasibleVec quadBiObjVec (quadLiftFinset Pm) quadEpsVec) := by
    rw [image_approxMultiEpsOptimalSpace_quadBiObjVec]
    exact ⟨0, fun x hx ↦
      mem_quadFeasibleSpace_iff.mp (approxMultiEpsOptimalSpace_subset _ _ _ _ hx)⟩
  rw [alg2Threshold_eq_approxOptimalThreshold hPm isNonnegObjectives_quadBiObjVec
    quadEpsVec_nonneg hPmVecFeas hbdd, approxOptimalThreshold_def,
    image_approxMultiEpsOptimalSpace_quadBiObjVec]

/-- Spread versus point count theorem for finite-sample thresholds:
`multiOptimalThreshold < alg2Threshold(Grid11Spread) < alg2Threshold(Grid3) <
alg2Threshold(Grid11Clustered)`, with explicit numerical separations (`< 0.247`, `≤ 0.256`,
`∈ (0.263, 0.264)`, and `≥ 0.336 > 0.33`). Even though `quadApproxGrid11Clustered` contains
$11 > 3$ efficient points, its finite-sample threshold is strictly looser than that of the
well-spread $3$-point grid `quadApproxGrid3`. -/
theorem alg2Threshold_quadApproxGrid_strict_chain :
    let h3 : (quadLiftFinset quadApproxGrid3).Nonempty :=
      ⟨fun _ ↦ 3 / 8, mem_quadLiftFinset_iff.mpr (by simp)⟩
    let h11c : (quadLiftFinset quadApproxGrid11Clustered).Nonempty :=
      ⟨fun _ ↦ 21 / 40, mem_quadLiftFinset_iff.mpr
        (mem_quadApproxGrid11Clustered_iff.mpr ⟨0, by norm_num, by norm_num⟩)⟩
    let h11s : (quadLiftFinset quadApproxGrid11Spread).Nonempty :=
      ⟨fun _ ↦ 3 / 8, mem_quadLiftFinset_iff.mpr
        (mem_quadApproxGrid11Spread_iff.mpr ⟨0, by norm_num, by norm_num⟩)⟩
    let cStar := multiOptimalThreshold quadFeasibleVec quadBiObjVec quadEpsVec quadUnitDir
    let cSpread := alg2Threshold quadFeasibleVec quadBiObjVec
      (quadLiftFinset quadApproxGrid11Spread) h11s quadEpsVec quadUnitDir
    let cGrid3 := alg2Threshold quadFeasibleVec quadBiObjVec
      (quadLiftFinset quadApproxGrid3) h3 quadEpsVec quadUnitDir
    let cClustered := alg2Threshold quadFeasibleVec quadBiObjVec
      (quadLiftFinset quadApproxGrid11Clustered) h11c quadEpsVec quadUnitDir
    cStar < 247 / 1000 ∧
      255 / 1000 < cSpread ∧ cSpread ≤ 32 / 125 ∧
      cGrid3 = 3 / 8 - Real.sqrt (1 / 20) / 2 ∧
      336 / 1000 ≤ cClustered ∧
      cStar < cSpread ∧ cSpread < cGrid3 ∧ cGrid3 < cClustered := by
  intro h3 h11c h11s cStar cSpread cGrid3 cClustered
  have hcStar : cStar = quadMin := multiOptimalThreshold_quadBiObjVec_eq_quadMin
  have hcGrid3 : cGrid3 = 3 / 8 - Real.sqrt (1 / 20) / 2 := by
    change alg2Threshold _ _ _ _ _ _ = _
    rw [alg2Threshold_quadLiftFinset_eq_csInf h3
      isApproxParetoFront_quadApproxGrid3.coe_subset_feasible,
      csInf_approxMultiEpsOptimalSpace_quadApproxGrid3]
  have hcSpread_eq :
      cSpread = sInf (approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj
        quadApproxGrid11Spread quadEpsVec) :=
    alg2Threshold_quadLiftFinset_eq_csInf h11s
      isApproxParetoFront_quadApproxGrid11Spread.coe_subset_feasible
  have hcClustered_eq :
      cClustered = sInf (approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj
        quadApproxGrid11Clustered quadEpsVec) :=
    alg2Threshold_quadLiftFinset_eq_csInf h11c
      isApproxParetoFront_quadApproxGrid11Clustered.coe_subset_feasible
  have hcSpread_ub : cSpread ≤ 32 / 125 := by
    rw [hcSpread_eq]
    refine csInf_le ⟨0, fun x hx ↦ ?_⟩ thirty_two_125_mem_approxSpread
    exact mem_quadFeasibleSpace_iff.mp (approxMultiEpsOptimalSpace_subset _ _ _ _ hx)
  have hcSpread_lb : 255 / 1000 < cSpread := by
    have hlb : ∀ x ∈ approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj
        quadApproxGrid11Spread quadEpsVec, (2555 / 10000 : ℝ) ≤ x := by
      intro x hx
      rw [mem_approxMultiEpsOptimalSpace_iff] at hx
      rcases hx with ⟨hx0, xHat, hxHat, hle⟩
      rw [mem_quadApproxGrid11Spread_iff] at hxHat
      rcases hxHat with ⟨k, hk, rfl⟩
      rw [mem_quadFeasibleSpace_iff] at hx0
      by_contra hlt
      push Not at hlt
      by_cases hk1 : k ≤ 1
      · have hkR : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hf1 : quadObj1 x ≤ (1 + 1 / 4 : ℝ) * quadObj1 ((3 : ℝ) / 8 + k * (3 / 80)) := hle 0
        rw [quadObj1_def, quadObj1_def] at hf1
        nlinarith
      · have hk2N : 2 ≤ k := by omega
        have hk10N : k ≤ 10 := by omega
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2N
        have hk10 : (k : ℝ) ≤ 10 := by exact_mod_cast hk10N
        have hf2 : quadObj2 x ≤ (1 + 3 / 5 : ℝ) * quadObj2 ((3 : ℝ) / 8 + k * (3 / 80)) := hle 1
        rw [quadObj2_def, quadObj2_def] at hf2
        nlinarith
    have hne : (approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj
        quadApproxGrid11Spread quadEpsVec).Nonempty :=
      approxMultiEpsOptimalSpace_nonempty
        ⟨3 / 8, mem_quadApproxGrid11Spread_iff.mpr ⟨0, by norm_num, by norm_num⟩⟩
        isApproxParetoFront_quadApproxGrid11Spread.coe_subset_feasible
        isNonnegObjectives_quadBiObj quadEpsVec_nonneg
    have hge : (2555 / 10000 : ℝ) ≤ cSpread := by
      rw [hcSpread_eq]; exact le_csInf hne hlb
    linarith
  have hcClustered_lb : 336 / 1000 ≤ cClustered := by
    have hlb : ∀ x ∈ approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj
        quadApproxGrid11Clustered quadEpsVec, (336 / 1000 : ℝ) ≤ x := by
      intro x hx
      rw [mem_approxMultiEpsOptimalSpace_iff] at hx
      rcases hx with ⟨hx0, xHat, hxHat, hle⟩
      rw [mem_quadApproxGrid11Clustered_iff] at hxHat
      rcases hxHat with ⟨k, hk, rfl⟩
      rw [mem_quadFeasibleSpace_iff] at hx0
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk10N : k ≤ 10 := by omega
      have hk10 : (k : ℝ) ≤ 10 := by exact_mod_cast hk10N
      have hf2 : quadObj2 x ≤ (1 + 3 / 5 : ℝ) * quadObj2 ((21 : ℝ) / 40 + k * (3 / 400)) := hle 1
      rw [quadObj2_def, quadObj2_def] at hf2
      by_contra hlt
      push Not at hlt
      nlinarith
    have hne : (approxMultiEpsOptimalSpace quadFeasibleSpace quadBiObj
        quadApproxGrid11Clustered quadEpsVec).Nonempty :=
      approxMultiEpsOptimalSpace_nonempty
        ⟨21 / 40, mem_quadApproxGrid11Clustered_iff.mpr ⟨0, by norm_num, by norm_num⟩⟩
        isApproxParetoFront_quadApproxGrid11Clustered.coe_subset_feasible
        isNonnegObjectives_quadBiObj quadEpsVec_nonneg
    rw [hcClustered_eq]; exact le_csInf hne hlb
  have hcStar_lt : cStar < 247 / 1000 := hcStar ▸ quadMin_bounds.2
  have hb3 := epsOptimalSpace_quadObj1_bounds.1
  refine ⟨hcStar_lt, hcSpread_lb, hcSpread_ub, hcGrid3, hcClustered_lb,
    by linarith, by linarith [hcGrid3, hb3.1], by linarith [hcGrid3, hb3.2]⟩

end ApproximateParetoGrids

end Papers.arxiv_2302_12654
