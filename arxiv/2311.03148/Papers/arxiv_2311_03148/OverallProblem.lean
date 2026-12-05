module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rebecca Richter, Alberto De Marchi, Matthias Gerdts, "Collision Avoidance using Iterative Dynamic
and Nonlinear Programming with Adaptive Grid Refinements", arXiv:2311.03148,
https://arxiv.org/abs/2311.03148 (DOI: 10.23919/ECC64448.2024.10591064). Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical problem formulations, operators, and structural properties translated
and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2311_03148/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Overall Trajectory Feasibility Problem, Positive-Part Penalty, and Discrete Time Grids

Formalization of the continuous-time collision-avoidance trajectory feasibility problem, the
componentwise nonpositivity and Euclidean positive-part violation operators, the admissible
time-step sequence set $\mathbb{H}$, the cumulative discrete time grid $\mathbb{G}_\tau$, and
the rescaled NLP waypoint timestamps from Rebecca Richter, Alberto De Marchi, and Matthias Gerdts,
*Collision Avoidance using Iterative Dynamic and Nonlinear Programming with Adaptive Grid
Refinements* (`arXiv:2311.03148`).

## Main declarations

- `Papers.arxiv_2311_03148.IsCompNonpos`, `Papers.arxiv_2311_03148.posPartVec`,
  `Papers.arxiv_2311_03148.posPartVec_eq_zero_iff`,
  `Papers.arxiv_2311_03148.norm_posPartVec_eq_zero_iff`,
  `Papers.arxiv_2311_03148.posPartVec_lipschitz`,
  `Papers.arxiv_2311_03148.continuous_posPartVec`:
  componentwise inequality $g(x) \le 0$ and $1$-Lipschitz Euclidean positive part
  $\max\{0, v\}$ on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2311_03148.IsOverallFeasible`,
`Papers.arxiv_2311_03148.IsOverallPiecewiseFeasible`,
  `Papers.arxiv_2311_03148.IsOverallFeasible.toPiecewise`: continuous-time and piecewise-smooth
  trajectory feasibility for `\label{eq:OverallProb}`.
- `Papers.arxiv_2311_03148.stepSeqSet`, `Papers.arxiv_2311_03148.mem_stepSeqSet_of_box_bounds`,
  `Papers.arxiv_2311_03148.cumTimeGrid`, `Papers.arxiv_2311_03148.cumTimeGrid_succ`,
  `Papers.arxiv_2311_03148.cumTimeGrid_last`, `Papers.arxiv_2311_03148.cumTimeGrid_monotone`,
  `Papers.arxiv_2311_03148.cumTimeGrid_nonneg`, `Papers.arxiv_2311_03148.cumTimeGrid_le_last`,
  `Papers.arxiv_2311_03148.cumTimeGrid_last_mem_Icc`: admissible step-size sequences $\mathbb{H}$
  and
  monotone cumulative time grids $\mathbb{G}_\tau$.
- `Papers.arxiv_2311_03148.literalTimeGrid`,
`Papers.arxiv_2311_03148.erratum_time_grid_inclusive_sum`:
  concrete witness documenting the inclusive-sum indexing discrepancy in the source time-grid
  formula.
- `Papers.arxiv_2311_03148.scaledWaypointTime`,
`Papers.arxiv_2311_03148.scaledWaypointTime_zero`,
  `Papers.arxiv_2311_03148.scaledWaypointTime_last`,
  `Papers.arxiv_2311_03148.scaledWaypointTime_mem_Icc`,
  `Papers.arxiv_2311_03148.scaledWaypointTime_monotone`,
  `Papers.arxiv_2311_03148.scaledWaypointTime_eq_self_of_eq_last`: free-final-time NLP waypoint
  timestamps $T \tau_j / \tau_M$.
- `Papers.arxiv_2311_03148.exists_overallFeasible_doubleIntegrator_witness`: explicit $2$-state,
  $1$-control collision-avoiding trajectory witness on $[0, 1]$ satisfying
  `Papers.arxiv_2311_03148.IsOverallFeasible`.

## Source correspondence

- `Text/introduction.tex` (`\label{eq:OverallProb}`, lines 4–12):
  `Papers.arxiv_2311_03148.IsCompNonpos`, `Papers.arxiv_2311_03148.IsOverallFeasible`,
  `Papers.arxiv_2311_03148.IsOverallPiecewiseFeasible`,
  `Papers.arxiv_2311_03148.IsOverallFeasible.toPiecewise`.
- `Text/dynamic_programming.tex` (lines 28–36, 67):
  `Papers.arxiv_2311_03148.posPartVec`, `Papers.arxiv_2311_03148.stepSeqSet`,
  `Papers.arxiv_2311_03148.mem_stepSeqSet_of_box_bounds`, `Papers.arxiv_2311_03148.cumTimeGrid`,
  `Papers.arxiv_2311_03148.literalTimeGrid`,
  `Papers.arxiv_2311_03148.erratum_time_grid_inclusive_sum`.
- `Text/nonlinear_programming.tex` (lines 7, 18, 25):
  `Papers.arxiv_2311_03148.scaledWaypointTime` and its structural properties.

## Formalization Notes

In `Text/dynamic_programming.tex` (line 36), the discrete time grid
$\mathbb{G}_\tau$ for $h \in \mathbb{H} \subset \mathbb{R}_+^M$ is written with the inclusive
sum $\tau_i = \sum_{j=0}^i h_j$ for $i = 0, \dots, M$. That formula references an out-of-bounds
step $h_M$ at $i = M$ and yields $\tau_0 = h_0 \ne 0$ whenever $h_0 > 0$
(`Papers.arxiv_2311_03148.erratum_time_grid_inclusive_sum`), whereas the initial condition and
waypoint scaling require $\tau_0 = 0$ and $\tau_M = \sum_{j=0}^{M-1} h_j$. We formalize the
prefix-sum grid $\tau_i = \sum_{j < i} h_j$ (`Papers.arxiv_2311_03148.cumTimeGrid`).
-/

@[expose] public section

namespace Papers.arxiv_2311_03148

/-! ### Euclidean vector inequalities and positive part -/

section VectorPositivePart

/-- Componentwise nonpositivity `v r ≤ 0` for all coordinates `r : Fin n` of a Euclidean vector
`v : EuclideanSpace ℝ (Fin n)`. -/
def IsCompNonpos {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ r : Fin n, v r ≤ 0

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsCompNonpos`. -/
lemma isCompNonpos_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    IsCompNonpos v = ∀ r : Fin n, v r ≤ 0 :=
  rfl

/-- Componentwise characterization of `Papers.arxiv_2311_03148.IsCompNonpos`. -/
@[simp, grind =]
lemma isCompNonpos_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    IsCompNonpos v ↔ ∀ r : Fin n, v r ≤ 0 :=
  Iff.rfl

/-- Componentwise positive part `r ↦ max 0 (v r)` in `EuclideanSpace ℝ (Fin n)`. -/
def posPartVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun r ↦ max 0 (v r)

/-- Definitional unfolding of `Papers.arxiv_2311_03148.posPartVec`. -/
lemma posPartVec_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    posPartVec v = (WithLp.equiv 2 (Fin n → ℝ)).symm fun r ↦ max 0 (v r) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2311_03148.posPartVec`. -/
@[simp, grind =]
lemma posPartVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    posPartVec v r = max 0 (v r) :=
  rfl

/-- `posPartVec v` vanishes iff every coordinate of `v` is nonpositive. -/
theorem posPartVec_eq_zero_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    posPartVec v = 0 ↔ IsCompNonpos v := by
  simp only [PiLp.ext_iff, PiLp.zero_apply, posPartVec_apply, max_eq_left_iff, isCompNonpos_iff]

/-- The Euclidean norm `‖posPartVec v‖` vanishes iff `IsCompNonpos v`. -/
theorem norm_posPartVec_eq_zero_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖posPartVec v‖ = 0 ↔ IsCompNonpos v :=
  norm_eq_zero.trans (posPartVec_eq_zero_iff v)

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- `Papers.arxiv_2311_03148.posPartVec` is `1`-Lipschitz in the Euclidean norm:
`‖posPartVec u - posPartVec v‖ ≤ ‖u - v‖`. -/
theorem posPartVec_lipschitz {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖posPartVec u - posPartVec v‖ ≤ ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [PiLp.sub_apply, posPartVec_apply]
  rw [← sq_abs (max 0 (u r) - max 0 (v r)), ← sq_abs (u r - v r)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_zero_sub_max_zero_le (u r) (v r)) 2

/-- `Papers.arxiv_2311_03148.posPartVec` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_posPartVec {n : ℕ} : Continuous (posPartVec (n := n)) := by
  have hLip : LipschitzWith 1 (posPartVec (n := n)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using posPartVec_lipschitz u v
  exact hLip.continuous

end VectorPositivePart

/-! ### Overall trajectory feasibility problem -/

section OverallProblem

/-- Continuous-time trajectory feasibility for the obstacle-avoidance problem: `(x, u, T)` satisfies
`0 < T`, `T ∈ [T_min, T_max]`, initial condition `x 0 = x₀`, terminal condition `b (x T) = 0`, and
for every `t ∈ [0, T]`, state/control inclusion `x t ∈ X`, `u t ∈ U`, collision avoidance
`IsCompNonpos (g (x t))`, and ODE dynamics `HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t`. -/
def IsOverallFeasible {n_x n_u n_g n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (T : ℝ) : Prop :=
  0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧ b (x T) = 0 ∧
    ∀ t ∈ Set.Icc 0 T,
      x t ∈ X ∧ u t ∈ U ∧ IsCompNonpos (g (x t)) ∧
        HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsOverallFeasible`. -/
lemma isOverallFeasible_def {n_x n_u n_g n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (T : ℝ) :
    IsOverallFeasible X U f g b x₀ T_min T_max x u T =
      (0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧ b (x T) = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          x t ∈ X ∧ u t ∈ U ∧ IsCompNonpos (g (x t)) ∧
            HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2311_03148.IsOverallFeasible`. -/
@[simp, grind =]
lemma isOverallFeasible_iff {n_x n_u n_g n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ} :
    IsOverallFeasible X U f g b x₀ T_min T_max x u T ↔
      0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧ b (x T) = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          x t ∈ X ∧ u t ∈ U ∧ IsCompNonpos (g (x t)) ∧
            HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Piecewise-smooth trajectory feasibility for piecewise-continuous controls: replaces global
`HasDerivWithinAt` on `[0, T]` with `ContinuousOn x (Set.Icc 0 T)` and `HasDerivAt` outside a
finite breakpoint set `F : Finset ℝ` in `(0, T)`. -/
def IsOverallPiecewiseFeasible {n_x n_u n_g n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (T : ℝ) : Prop :=
  0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧ b (x T) = 0 ∧
    ContinuousOn x (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, x t ∈ X ∧ u t ∈ U ∧ IsCompNonpos (g (x t))) ∧
    ∃ F : Finset ℝ, ∀ t ∈ Set.Ioo 0 T \ (F : Set ℝ), HasDerivAt x (f (x t) (u t)) t

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsOverallPiecewiseFeasible`. -/
lemma isOverallPiecewiseFeasible_def {n_x n_u n_g n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (T : ℝ) :
    IsOverallPiecewiseFeasible X U f g b x₀ T_min T_max x u T =
      (0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧ b (x T) = 0 ∧
        ContinuousOn x (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, x t ∈ X ∧ u t ∈ U ∧ IsCompNonpos (g (x t))) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Set.Ioo 0 T \ (F : Set ℝ), HasDerivAt x (f (x t) (u t)) t) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2311_03148.IsOverallPiecewiseFeasible`. -/
@[simp, grind =]
lemma isOverallPiecewiseFeasible_iff {n_x n_u n_g n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ} :
    IsOverallPiecewiseFeasible X U f g b x₀ T_min T_max x u T ↔
      0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧ b (x T) = 0 ∧
        ContinuousOn x (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, x t ∈ X ∧ u t ∈ U ∧ IsCompNonpos (g (x t))) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Set.Ioo 0 T \ (F : Set ℝ), HasDerivAt x (f (x t) (u t)) t :=
  Iff.rfl

/-- Every `IsOverallFeasible` trajectory is `IsOverallPiecewiseFeasible` with empty breakpoint
set `F = ∅`. -/
theorem IsOverallFeasible.toPiecewise {n_x n_u n_g n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h : IsOverallFeasible X U f g b x₀ T_min T_max x u T) :
    IsOverallPiecewiseFeasible X U f g b x₀ T_min T_max x u T := by
  rcases h with ⟨hT, hTIcc, hx0, hb, hall⟩
  refine ⟨hT, hTIcc, hx0, hb, ?_, fun t ht ↦ ?_, ∅, fun t ht ↦ ?_⟩
  · exact HasDerivWithinAt.continuousOn fun t ht ↦ (hall t ht).2.2.2
  · exact ⟨(hall t ht).1, (hall t ht).2.1, (hall t ht).2.2.1⟩
  · have ht_Ioo : t ∈ Set.Ioo 0 T := ht.1
    exact (hall t (Set.Ioo_subset_Icc_self ht_Ioo)).2.2.2.hasDerivAt
      (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)

end OverallProblem

/-! ### Time-step sequences, discrete time grid, and scaled NLP timestamps -/

section TimeGrids

/-- Admissible time-step sequence set $\mathbb{H} = \{h \in \mathbb{R}_+^M \mid
\sum_{i=0}^{M-1} h_i \in [T_{\min}, T_{\max}]\}$. -/
def stepSeqSet (M : ℕ) (T_min T_max : ℝ) : Set (Fin M → ℝ) :=
  {h | (∀ i, 0 ≤ h i) ∧ (∑ i : Fin M, h i) ∈ Set.Icc T_min T_max}

/-- Definitional unfolding of `Papers.arxiv_2311_03148.stepSeqSet`. -/
lemma stepSeqSet_def (M : ℕ) (T_min T_max : ℝ) :
    stepSeqSet M T_min T_max = {h | (∀ i, 0 ≤ h i) ∧ (∑ i : Fin M, h i) ∈ Set.Icc T_min T_max} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2311_03148.stepSeqSet`. -/
@[simp, grind =]
lemma mem_stepSeqSet_iff {M : ℕ} {T_min T_max : ℝ} {h : Fin M → ℝ} :
    h ∈ stepSeqSet M T_min T_max ↔ (∀ i, 0 ≤ h i) ∧ (∑ i : Fin M, h i) ∈ Set.Icc T_min T_max :=
  Iff.rfl

/-- Sufficient uniform box bounds ensuring `h ∈ stepSeqSet M T_min T_max`: if `0 < M`,
`0 ≤ T_min`, and `T_min / M ≤ h i ≤ T_max / M` for every `i`, then `h ∈ stepSeqSet M T_min T_max`.
-/
theorem mem_stepSeqSet_of_box_bounds {M : ℕ} {T_min T_max : ℝ} {h : Fin M → ℝ}
    (hM : 0 < M) (hT : 0 ≤ T_min) (hh : ∀ i, T_min / M ≤ h i ∧ h i ≤ T_max / M) :
    h ∈ stepSeqSet M T_min T_max := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  refine ⟨fun i ↦ le_trans (div_nonneg hT hM_pos.le) (hh i).1, ?_, ?_⟩
  · have hsum := Finset.univ.sum_le_sum fun i _ ↦ (hh i).1
    simpa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hM_ne] using hsum
  · have hsum := Finset.univ.sum_le_sum fun i _ ↦ (hh i).2
    simpa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hM_ne] using hsum

/-- Discrete cumulative time grid $\mathbb{G}_\tau$: `cumTimeGrid h i = ∑ j : Fin M, if j < i
then h j else 0`, giving `τ_0 = 0` and `τ_{i+1} = τ_i + h_i`. -/
def cumTimeGrid {M : ℕ} (h : Fin M → ℝ) (i : Fin (M + 1)) : ℝ :=
  ∑ j : Fin M, if j.1 < i.1 then h j else 0

/-- Definitional unfolding of `Papers.arxiv_2311_03148.cumTimeGrid`. -/
lemma cumTimeGrid_def {M : ℕ} (h : Fin M → ℝ) (i : Fin (M + 1)) :
    cumTimeGrid h i = ∑ j : Fin M, if j.1 < i.1 then h j else 0 :=
  rfl

/-- At the initial grid index `0`, `cumTimeGrid h 0 = 0`. -/
@[simp, grind =]
lemma cumTimeGrid_zero {M : ℕ} (h : Fin M → ℝ) : cumTimeGrid h 0 = 0 := by
  simp [cumTimeGrid]

/-- One-step recurrence along `Papers.arxiv_2311_03148.cumTimeGrid`:
`cumTimeGrid h i.succ = cumTimeGrid h i.castSucc + h i`. -/
theorem cumTimeGrid_succ {M : ℕ} (h : Fin M → ℝ) (i : Fin M) :
    cumTimeGrid h i.succ = cumTimeGrid h i.castSucc + h i := by
  have hpt : ∀ j : Fin M,
      (if j.1 < (i.succ).1 then h j else 0) =
        (if j.1 < (i.castSucc).1 then h j else 0) + (if j = i then h j else 0) := by
    intro j
    rw [Fin.val_succ, Fin.val_castSucc]
    by_cases hij : j = i
    · subst hij; simp
    · have hne : j.1 ≠ i.1 := fun heq ↦ hij (Fin.ext heq)
      simp only [hij, ↓reduceIte, add_zero]
      have hlt : j.1 < i.1 + 1 ↔ j.1 < i.1 :=
        ⟨fun hlt ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne, fun hlt ↦ Nat.lt_succ_of_lt hlt⟩
      simp [hlt]
  simp only [cumTimeGrid, hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- At the terminal grid index `Fin.last M`, `cumTimeGrid h (Fin.last M)` equals `∑ j, h j`. -/
theorem cumTimeGrid_last {M : ℕ} (h : Fin M → ℝ) :
    cumTimeGrid h (Fin.last M) = ∑ j : Fin M, h j := by
  simp [cumTimeGrid]

/-- Monotonicity of `cumTimeGrid h` for nonnegative step sizes `∀ j, 0 ≤ h j`. -/
theorem cumTimeGrid_monotone {M : ℕ} {h : Fin M → ℝ} (hh : ∀ j, 0 ≤ h j) :
    Monotone (cumTimeGrid h) := by
  intro i k hik
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hji : j.1 < i.1
  · have hjk : j.1 < k.1 := lt_of_lt_of_le hji hik
    simp [hji, hjk]
  · by_cases hjk : j.1 < k.1
    · simp [hji, hjk, hh j]
    · simp [hji, hjk]

/-- Nonnegativity of `cumTimeGrid h i` for nonnegative step sizes `∀ j, 0 ≤ h j`. -/
theorem cumTimeGrid_nonneg {M : ℕ} {h : Fin M → ℝ} (hh : ∀ j, 0 ≤ h j) (i : Fin (M + 1)) :
    0 ≤ cumTimeGrid h i :=
  cumTimeGrid_zero h ▸ cumTimeGrid_monotone hh (Fin.zero_le i)

/-- Every grid node `cumTimeGrid h i` is bounded above by `cumTimeGrid h (Fin.last M)` when
`∀ j, 0 ≤ h j`. -/
theorem cumTimeGrid_le_last {M : ℕ} {h : Fin M → ℝ} (hh : ∀ j, 0 ≤ h j) (i : Fin (M + 1)) :
    cumTimeGrid h i ≤ cumTimeGrid h (Fin.last M) :=
  cumTimeGrid_monotone hh (Fin.le_last i)

/-- For `h ∈ stepSeqSet M T_min T_max`, the final grid time `cumTimeGrid h (Fin.last M)` lies in
`Set.Icc T_min T_max`. -/
theorem cumTimeGrid_last_mem_Icc {M : ℕ} {T_min T_max : ℝ} {h : Fin M → ℝ}
    (hh : h ∈ stepSeqSet M T_min T_max) :
    cumTimeGrid h (Fin.last M) ∈ Set.Icc T_min T_max := by
  rw [cumTimeGrid_last]
  exact (mem_stepSeqSet_iff.mp hh).2

/-- Literal inclusive-sum time grid `∑ j ≤ i, h j` matching the literal formula in the source
text (requiring `M + 1` entries `h : Fin (M + 1) → ℝ`). -/
def literalTimeGrid {M : ℕ} (h : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  ∑ j : Fin (M + 1), if j.1 ≤ i.1 then h j else 0

/-- Definitional unfolding of `Papers.arxiv_2311_03148.literalTimeGrid`. -/
lemma literalTimeGrid_def {M : ℕ} (h : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    literalTimeGrid h i = ∑ j : Fin (M + 1), if j.1 ≤ i.1 then h j else 0 :=
  rfl

/-- At `i = 0`, `literalTimeGrid h 0 = h 0`. -/
theorem literalTimeGrid_zero {M : ℕ} (h : Fin (M + 1) → ℝ) : literalTimeGrid h 0 = h 0 := by
  rw [literalTimeGrid_def]
  have h0 : ∀ j : Fin (M + 1), (if j.1 ≤ (0 : Fin (M + 1)).1 then h j else 0) =
      if j = 0 then h j else 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Erratum witness for the inclusive-sum time grid**: for `M = 1` and constant step `1`,
`h 0 = 1 > 0` gives an admissible step sequence in `stepSeqSet 1 1 2`, yet `literalTimeGrid h 0 ≠ 0`
(failing `τ_0 = 0`) and `literalTimeGrid h (Fin.last 1) ≠ cumTimeGrid h' (Fin.last 1)` (the
inclusive sum incorporates an out-of-bounds `h_M` entry). -/
theorem erratum_time_grid_inclusive_sum :
    ∃ h : Fin (1 + 1) → ℝ,
      0 < h 0 ∧
      (fun j : Fin 1 ↦ h j.castSucc) ∈ stepSeqSet 1 1 2 ∧
      literalTimeGrid h 0 ≠ 0 ∧
      literalTimeGrid h (Fin.last 1) ≠ cumTimeGrid (fun j : Fin 1 ↦ h j.castSucc) (Fin.last 1) := by
  refine ⟨fun _ ↦ 1, zero_lt_one, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ zero_le_one, ?_⟩
    simp
  · rw [literalTimeGrid_zero]
    exact one_ne_zero
  · have hlit : literalTimeGrid (fun _ : Fin (1 + 1) ↦ (1 : ℝ)) (Fin.last 1) = 2 := by
      rw [literalTimeGrid_def, Fin.sum_univ_two]
      norm_num
    have hcum : cumTimeGrid (fun _ : Fin 1 ↦ (1 : ℝ)) (Fin.last 1) = 1 := by
      rw [cumTimeGrid_last, Fin.sum_univ_one]
    rw [hlit, hcum]
    norm_num

/-- Rescaled NLP waypoint timestamp `T * (τ j / τ (Fin.last M))`. -/
noncomputable def scaledWaypointTime {M : ℕ} (T : ℝ) (τ : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) : ℝ :=
  T * (τ j / τ (Fin.last M))

/-- Definitional unfolding of `Papers.arxiv_2311_03148.scaledWaypointTime`. -/
lemma scaledWaypointTime_def {M : ℕ} (T : ℝ) (τ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    scaledWaypointTime T τ j = T * (τ j / τ (Fin.last M)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2311_03148.scaledWaypointTime`. -/
@[simp, grind =]
lemma scaledWaypointTime_apply {M : ℕ} (T : ℝ) (τ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    scaledWaypointTime T τ j = T * (τ j / τ (Fin.last M)) :=
  rfl

/-- When `τ 0 = 0`, the initial scaled waypoint timestamp `scaledWaypointTime T τ 0` is `0`. -/
theorem scaledWaypointTime_zero {M : ℕ} (T : ℝ) {τ : Fin (M + 1) → ℝ} (hτ0 : τ 0 = 0) :
    scaledWaypointTime T τ 0 = 0 := by
  rw [scaledWaypointTime_apply, hτ0, zero_div, mul_zero]

/-- When `τ (Fin.last M) ≠ 0`, the terminal scaled waypoint timestamp equals `T`. -/
theorem scaledWaypointTime_last {M : ℕ} (T : ℝ) {τ : Fin (M + 1) → ℝ}
    (hτM : τ (Fin.last M) ≠ 0) :
    scaledWaypointTime T τ (Fin.last M) = T := by
  rw [scaledWaypointTime_apply, div_self hτM, mul_one]

/-- When `0 ≤ T`, `0 ≤ τ j ≤ τ (Fin.last M)`, and `0 < τ (Fin.last M)`, the scaled waypoint
timestamp `scaledWaypointTime T τ j` lies in `[0, T]`. -/
theorem scaledWaypointTime_mem_Icc {M : ℕ} {T : ℝ} {τ : Fin (M + 1) → ℝ} {j : Fin (M + 1)}
    (hT : 0 ≤ T) (h0 : 0 ≤ τ j) (hle : τ j ≤ τ (Fin.last M)) (hτM : 0 < τ (Fin.last M)) :
    scaledWaypointTime T τ j ∈ Set.Icc 0 T := by
  rw [scaledWaypointTime_apply]
  refine ⟨mul_nonneg hT (div_nonneg h0 hτM.le), ?_⟩
  have hdiv : τ j / τ (Fin.last M) ≤ 1 := (div_le_one hτM).mpr hle
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hT

/-- When `0 ≤ T`, `0 < τ (Fin.last M)`, and `τ` is monotone, `scaledWaypointTime T τ` is
monotone. -/
theorem scaledWaypointTime_monotone {M : ℕ} {T : ℝ} {τ : Fin (M + 1) → ℝ}
    (hT : 0 ≤ T) (hτM : 0 < τ (Fin.last M)) (hτ : Monotone τ) :
    Monotone (scaledWaypointTime T τ) := fun i j hij ↦ by
  rw [scaledWaypointTime_apply, scaledWaypointTime_apply]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hτ hij) hτM.le) hT

/-- Fixing `T = τ (Fin.last M)` with `τ (Fin.last M) ≠ 0` recovers the original timestamps
`scaledWaypointTime T τ j = τ j`. -/
theorem scaledWaypointTime_eq_self_of_eq_last {M : ℕ} {T : ℝ} {τ : Fin (M + 1) → ℝ}
    (hT : T = τ (Fin.last M)) (hτM : τ (Fin.last M) ≠ 0) (j : Fin (M + 1)) :
    scaledWaypointTime T τ j = τ j := by
  rw [scaledWaypointTime_apply, hT, mul_div_cancel₀ _ hτM]

end TimeGrids

/-! ### Concrete non-degenerate trajectory witness -/

section Witness

/-- Concrete non-degenerate `n_x = 2`, `n_u = 1` trajectory witness on `[0, 1]` satisfying
`Papers.arxiv_2311_03148.IsOverallFeasible`:
`x(t) = (t, t(1 - t))`, `u(t) = 1 - 2t`, `f(x, u) = (1, u)`, `x₀ = (0, 0)`, `b(x) = x - (1, 0)`,
`T = 1 ∈ [1/2, 2]`, and circular obstacle avoidance
`g(x) = 1/25 - ((x₀ - 1/2)^2 + x₁^2) ≤ 0`. -/
theorem exists_overallFeasible_doubleIntegrator_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      {v | v 0 ∈ Set.Icc (-1) 1}
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ v ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, v 0]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1 / 25 - ((x 0 - 1 / 2) ^ 2 + (x 1) ^ 2)]
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x - (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → EuclideanSpace ℝ (Fin 1)) (T : ℝ),
      IsOverallFeasible X U f g b x₀ (1 / 2) 2 x u T := by
  intro X U f g b x₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, t * (1 - t)]
  let u : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1 - 2 * t]
  refine ⟨x, u, 1, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_, ?_, fun t ht ↦ ?_⟩
  · ext i; fin_cases i <;> simp [x, x₀]
  · ext i; fin_cases i <;> simp [b, x]
  · have hx0 : ∀ s, x s 0 = s := fun _ ↦ rfl
    have hx1 : ∀ s, x s 1 = s * (1 - s) := fun _ ↦ rfl
    have hu0 : ∀ s, u s 0 = 1 - 2 * s := fun _ ↦ rfl
    refine ⟨⟨ht, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Set.mem_Icc, hx1]
      exact ⟨mul_nonneg ht.1 (sub_nonneg.mpr ht.2), by nlinarith [ht.1, ht.2]⟩
    · simp only [U, Set.mem_ofPred, Set.mem_Icc, hu0]
      constructor <;> linarith [ht.1, ht.2]
    · intro r
      fin_cases r
      change 1 / 25 - ((t - 1 / 2) ^ 2 + (t * (1 - t)) ^ 2) ≤ 0
      have h_obs : (t - 1 / 2) ^ 2 + (t * (1 - t)) ^ 2 = ((t - 1 / 2) ^ 2 + 1 / 4) ^ 2 := by
        ring
      have h_min : (1 / 16 : ℝ) ≤ ((t - 1 / 2) ^ 2 + 1 / 4) ^ 2 := by
        have hsq : (0 : ℝ) ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
        nlinarith
      rw [h_obs]
      linarith
    · have hx_decomp : x = fun s ↦
          s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (s * (1 - s)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext s i
        fin_cases i <;> simp [x]
      have hd0 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t :=
        (hasDerivAt_id t).smul_const _
      have hd1_scalar : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * t) t := by
        have h := (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        exact h.congr_deriv (by dsimp; ring)
      have hd1 : HasDerivAt
          (fun s : ℝ ↦ (s * (1 - s)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          ((1 - 2 * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t :=
        hd1_scalar.smul_const _
      have hd : HasDerivAt x
          ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (1 - 2 * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
        rw [hx_decomp]
        exact hd0.add hd1
      have hval : (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (1 - 2 * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = f (x t) (u t) := by
        ext i
        fin_cases i <;> simp [f, u]
      rw [hval] at hd
      exact hd.hasDerivWithinAt

end Witness

end Papers.arxiv_2311_03148
