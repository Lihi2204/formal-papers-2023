module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600, https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2306_12600.AlgorithmCore
public import Papers.arxiv_2306_12600.ImplicitStabilityRegion
public import Papers.arxiv_2306_12600.TestEquation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Explicit Stability Function, Region Geometry, and Cross-Section Bridges (§3.2, §6)

Formalization of the explicit Euler–composite-trapezium stability function `P_i(z, w)`, its
three-term recurrence, boundary ray `w = 0`, degenerate invariant curve `w = -z ^ 2 / (4 + z)`,
explicit stability region `explicitStabilityRegion`, Schur–Cohn / strict stability triangles,
practical stability predicate, off-curve instability dichotomy, and interior/generic boundedness
from Sections 3.2 and 6 of J. S. C. Prentice, *"Stability analysis of an implicit and explicit
numerical method for Volterra integro-differential equations with kernel $K(x, y(t), t)$"*
(`arXiv:2306.12600v2`), together with cross-section bridges linking `AlgorithmCore`,
`TestEquation`, and `ImplicitStabilityRegion`, under standard Lean axioms.

## Main declarations

* **Cross-section bridges**: `testDrift`, `testKernel`, `deriv_testDrift`, `deriv_testKernel`,
  `isTestEquationSolOnNonneg_iff_isFirstOrderVolterraIDESol`,
  `isFirstOrderVolterraIDESol_of_isTestEquationSol`, `testSol_isFirstOrderVolterraIDESol`,
  `testSol_isVolterraIntegroDiffSolOn`, `isImplicitVolterraStep_testDrift_iff`,
  `isImplicitVolterraTrajectory_testDrift_iff`,
  `isImplicitVolterraTrajectory_testDrift_iff_eq_implicitStabilityFn`,
  `implicitVolterraTrajectory_testDrift_abs_lt_two`,
  `tendsto_implicitVolterraTrajectory_testDrift_zero`.
* **Explicit stability function (§3.2)**: `explicitStabilityFn`, `explicitStabilityFn_zero`,
  `explicitStabilityFn_one`, `explicitStabilityFn_succ_succ`, `explicitStabilityFn_two`,
  `explicitStabilityFn_ge_three`, `explicitStabilityFn_zero_zero`,
  `explicitStabilityFn_recurrence`, `explicitVolterraSeq_testDrift_eq_explicitStabilityFn`.
* **Boundary rays, degenerate curve, and region geometry (§3.2, §6)**:
  `explicitStabilityFn_w_zero`, `abs_explicitStabilityFn_w_zero_lt_two`,
  `tendsto_explicitStabilityFn_w_zero`, `explicitStabilityFn_degenerate_curve`,
  `explicitStabilityRegion`, `explicitSchurCohnTriangle`, `explicitStableTriangle`,
  `IsPracticallyStableExplicit`, `isPracticallyStableExplicit_iff_not_exists_gt_two`,
  `mem_explicitStabilityRegion_degenerate_curve`,
  `neg_four_lt_fst_of_mem_explicitStabilityRegion`, `not_isBounded_explicitStabilityRegion`.
* **Off-curve dichotomy and boundedness (§3.2)**: `explicitRoots_vieta`,
  `explicitRecurrence_factor`, `explicitEnergy_eval`, `explicitEnergy_sq_decomp`,
  `unbounded_explicitStabilityFn_of_offCurve`, `not_mem_explicitStabilityRegion_of_offCurve`,
  `not_mem_explicitStabilityRegion_zero_left`, `explicitStabilityRegion_diff_curve_subset`,
  `isBounded_explicitStabilityRegion_diff_curve`, `interior_explicitStabilityRegion_subset`,
  `isBounded_interior_explicitStabilityRegion`.

## Source correspondence

* Cross-section bridges link `AlgorithmCore`, `TestEquation`, and `ImplicitStabilityRegion` via
  `testDrift`, `testKernel`, `testSol_isVolterraIntegroDiffSolOn`, and
  `explicitVolterraSeq_testDrift_eq_explicitStabilityFn`.
* Section 3.2: `explicitStabilityFn`, `explicitStabilityFn_recurrence`,
  `explicitStabilityFn_w_zero`, `explicitStabilityFn_degenerate_curve`, `explicitStabilityRegion`,
  `explicitSchurCohnTriangle`, `explicitStableTriangle`, and off-curve instability dichotomy.

## Formalization Notes

* Section 3.2 (`Volterra_IDE_general.tex`): along `w = -z ^ 2 / (4 + z)` (`-4 < z < 0`),
  `P_i = 2 (1 + z / 2)^i`, so the literal set `explicitStabilityRegion` is unbounded in `w`
  (`not_isBounded_explicitStabilityRegion`), while its off-curve subset and interior are bounded
  in `[-2, 0] × [-4, 0]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12600

open Filter MeasureTheory PaperLib Set
open scoped Topology

/-! ### 1. Cross-Section Bridges (`AlgorithmCore`, `TestEquation`, `ImplicitStabilityRegion`) -/

section CrossSectionBridges

/-- Drift function `f(x, y) = λ * (y - 1)` for the linear Volterra test equation. -/
def testDrift (lam : ℝ) (_x y : ℝ) : ℝ := lam * (y - 1)

theorem testDrift_def (lam x y : ℝ) : testDrift lam x y = lam * (y - 1) := by rfl

@[simp, grind =]
theorem testDrift_apply (lam x y : ℝ) : testDrift lam x y = lam * (y - 1) := by rfl

/-- Partial derivative `∂f/∂y = λ` for the test-equation drift `testDrift lam x` (§3). -/
theorem deriv_testDrift (lam x u : ℝ) : deriv (testDrift lam x) u = lam :=
  ((((hasDerivAt_id u).sub_const (1 : ℝ)).const_mul lam).deriv).trans (mul_one lam)

/-- Kernel function `K(x, y, t) = γ * y` for the linear Volterra test equation. -/
def testKernel (gam : ℝ) (_x y _t : ℝ) : ℝ := gam * y

theorem testKernel_def (gam x y t : ℝ) : testKernel gam x y t = gam * y := by rfl

@[simp, grind =]
theorem testKernel_apply (gam x y t : ℝ) : testKernel gam x y t = gam * y := by rfl

/-- Partial derivative `∂K/∂y = γ` for the test-equation kernel `testKernel gam x · t` (§3). -/
theorem deriv_testKernel (gam x u t : ℝ) : deriv (fun v ↦ testKernel gam x v t) u = gam :=
  (((hasDerivAt_id u).const_mul gam).deriv).trans (mul_one gam)

/-- Equivalence between `IsTestEquationSolOnNonneg` (`TestEquation`) and
`IsFirstOrderVolterraIDESol` (`AlgorithmCore`) for `(testDrift lam, testKernel gam)` with
`(0, 2)`. -/
theorem isTestEquationSolOnNonneg_iff_isFirstOrderVolterraIDESol (lam gam : ℝ) (y : ℝ → ℝ) :
    IsTestEquationSolOnNonneg lam gam y ↔
      IsFirstOrderVolterraIDESol (testDrift lam) (testKernel gam) 0 2 y := by
  rw [isFirstOrderVolterraIDESol_iff]
  constructor
  · rintro ⟨hy0, hyc, hyd⟩
    refine ⟨hy0, hyc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hsub : Set.uIcc 0 x ⊆ Set.Ici 0 := by
        rw [Set.uIcc_of_le hx]; exact Set.Icc_subset_Ici_self
      exact (continuousOn_const.mul (hyc.mono hsub)).intervalIntegrable
    · simpa [testDrift, testKernel, intervalIntegral.integral_const_mul] using hyd x hx
  · rintro ⟨hy0, hyc, _, hyd⟩
    exact ⟨hy0, hyc, fun x hx ↦ by
      simpa [testDrift, testKernel, intervalIntegral.integral_const_mul] using hyd x hx⟩

/-- Any global test-equation solution satisfies `IsFirstOrderVolterraIDESol` for
`(testDrift lam, testKernel gam)` at `(0, 2)`. -/
theorem isFirstOrderVolterraIDESol_of_isTestEquationSol {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) :
    IsFirstOrderVolterraIDESol (testDrift lam) (testKernel gam) 0 2 y :=
  (isTestEquationSolOnNonneg_iff_isFirstOrderVolterraIDESol lam gam y).mp hy.toOnNonneg

/-- `testSol lam gam` (`TestEquation`) satisfies `IsFirstOrderVolterraIDESol` (`AlgorithmCore`)
for `(testDrift lam, testKernel gam)` from `x₀ = 0, y₀ = 2`. -/
theorem testSol_isFirstOrderVolterraIDESol (lam gam : ℝ) :
    IsFirstOrderVolterraIDESol (testDrift lam) (testKernel gam) 0 2 (testSol lam gam) :=
  (isTestEquationSolOnNonneg_iff_isFirstOrderVolterraIDESol lam gam (testSol lam gam)).mp
    (isTestEquationSolOnNonneg_testSol lam gam)

/-- `testSol lam gam` satisfies `MeasureTheory.IsVolterraIntegroDiffSolOn` on `[0, ∞)` for
`(testDrift lam, testKernel gam)` with initial data `(0, 2)`. -/
theorem testSol_isVolterraIntegroDiffSolOn (lam gam : ℝ) :
    MeasureTheory.IsVolterraIntegroDiffSolOn (testDrift lam)
      (fun x t u ↦ testKernel gam x u t) 0 2 (Set.Ici 0) (testSol lam gam) := by
  refine isVolterraIntegroDiffSolOn_of_isFirstOrderVolterraIDESol
    (testSol_isFirstOrderVolterraIDESol lam gam) ?_
  convert (hasDerivAt_testSol_zero lam gam).hasDerivWithinAt using 1
  rw [testDrift_apply]; norm_num

/-- Stepwise equivalence between `IsImplicitVolterraStep` (`Algorithm`) specialized to
`(testDrift lam, testKernel gam)` and `IsImplicitTestStep` (`ImplicitStability`). -/
theorem isImplicitVolterraStep_testDrift_iff (lam gam h : ℝ) (y : ℕ → ℝ) (i : ℕ) :
    IsImplicitVolterraStep (testDrift lam) (testKernel gam) 0 h y i ↔
      IsImplicitTestStep lam gam h y i := by
  rw [isImplicitVolterraStep_iff, isImplicitTestStep_eq_kernel_form]
  simp only [testDrift_apply]
  have hmul : (h ^ 2 / 2) * ((∑ j ∈ Finset.range (i + 2), 2 * (gam * y j)) -
      gam * y 0 - gam * y (i + 1)) = (h ^ 2 / 2) * trapeziumKernelSum
        (testKernel gam) 0 h (i + 1) (gridNode 0 h (i + 1)) y := by
    rw [trapeziumKernelSum_def]; simp only [testKernel_apply]
  rw [hmul]

/-- Trajectory equivalence between `IsImplicitVolterraTrajectory` (`Algorithm`) specialized to
`(testDrift lam, testKernel gam)` from `(0, 2)` and `y 0 = 2 ∧ ∀ i, IsImplicitTestStep`. -/
theorem isImplicitVolterraTrajectory_testDrift_iff (lam gam h : ℝ) (y : ℕ → ℝ) :
    IsImplicitVolterraTrajectory (testDrift lam) (testKernel gam) 0 2 h y ↔
      y 0 = 2 ∧ ∀ i, IsImplicitTestStep lam gam h y i := by
  simp only [isImplicitVolterraTrajectory_iff, isImplicitVolterraStep_testDrift_iff]

/-- Whenever `2 - 2 * (h * lam) - h ^ 2 * gam ≠ 0`, `IsImplicitVolterraTrajectory` for
`(testDrift lam, testKernel gam)` from `(0, 2)` holds iff `y` equals `implicitStabilityFn`. -/
theorem isImplicitVolterraTrajectory_testDrift_iff_eq_implicitStabilityFn {lam gam h : ℝ}
    (hden : 2 - 2 * (h * lam) - h ^ 2 * gam ≠ 0) (y : ℕ → ℝ) :
    IsImplicitVolterraTrajectory (testDrift lam) (testKernel gam) 0 2 h y ↔
      ∀ i, y i = implicitStabilityFn (h * lam) (h ^ 2 * gam) i :=
  (isImplicitVolterraTrajectory_testDrift_iff lam gam h y).trans
    (isImplicitTestStep_iff_eq_implicitStabilityFn hden)

/-- Unconditional third-quadrant strict stability for any implicit Volterra trajectory of
`(testDrift lam, testKernel gam)` from `(0, 2)`. -/
theorem implicitVolterraTrajectory_testDrift_abs_lt_two {lam gam h : ℝ}
    (hlam : lam ≤ 0) (hgam : gam ≤ 0) (hh : 0 < h) (hne : lam < 0 ∨ gam < 0)
    {y : ℕ → ℝ} (hy : IsImplicitVolterraTrajectory (testDrift lam) (testKernel gam) 0 2 h y)
    {i : ℕ} (hi : 1 ≤ i) : |y i| < 2 := by
  obtain ⟨hy0, hstep⟩ := (isImplicitVolterraTrajectory_testDrift_iff lam gam h y).mp hy
  exact abs_testStep_lt_two_of_nonpos hlam hgam hh hne hy0 hstep hi

/-- Unconditional asymptotic decay to `0` for any implicit Volterra trajectory of
`(testDrift lam, testKernel gam)` from `(0, 2)` with `lam ≤ 0`, `gam < 0`, `0 < h`. -/
theorem tendsto_implicitVolterraTrajectory_testDrift_zero {lam gam h : ℝ}
    (hlam : lam ≤ 0) (hgam : gam < 0) (hh : 0 < h) {y : ℕ → ℝ}
    (hy : IsImplicitVolterraTrajectory (testDrift lam) (testKernel gam) 0 2 h y) :
    Tendsto y atTop (𝓝 0) := by
  obtain ⟨hy0, hstep⟩ := (isImplicitVolterraTrajectory_testDrift_iff lam gam h y).mp hy
  exact tendsto_testStep_zero hlam hgam hh hy0 hstep

end CrossSectionBridges

/-! ### 2. Explicit Stability Function and Algorithm Bridge (§3.2) -/

section ExplicitStabilityFunction

private def explicitStepAux (z w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (2, 0)
  | 1 => (z + 2, 2)
  | k + 2 =>
      let prev := explicitStepAux z w (k + 1)
      let qNext := 2 * (((1 + z + w / 2) * prev.1 - z - w + w * prev.2) / 2)
      (qNext, prev.2 + prev.1)

/-- The explicit stability function `P_i(z, w)` from Section 3.2 of the source paper, satisfying
`P_0 = 2`, `P_1 = z + 2`, `P_2 = z^2 + zw/2 + 2z + 2w + 2`, and the cumulative-sum recurrence
for `i ≥ 2`. -/
def explicitStabilityFn (z w : ℝ) (i : ℕ) : ℝ :=
  (explicitStepAux z w i).1

private lemma explicitStepAux_snd_eq_sum (z w : ℝ) (k : ℕ) :
    (explicitStepAux z w (k + 1)).2 =
      ∑ j ∈ Finset.range (k + 1), explicitStabilityFn z w j := by
  induction k with
  | zero => simp [explicitStepAux, explicitStabilityFn]
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- At `i = 0`, `explicitStabilityFn z w 0 = 2`. -/
@[simp, grind =]
theorem explicitStabilityFn_zero (z w : ℝ) : explicitStabilityFn z w 0 = 2 := by rfl

/-- At `i = 1`, `explicitStabilityFn z w 1 = z + 2`. -/
theorem explicitStabilityFn_one (z w : ℝ) : explicitStabilityFn z w 1 = z + 2 := by rfl

/-- Recursive defining equation for `explicitStabilityFn z w (k + 2)` for all `k : ℕ`. -/
theorem explicitStabilityFn_succ_succ (z w : ℝ) (k : ℕ) :
    explicitStabilityFn z w (k + 2) =
      2 * (((1 + z + w / 2) * explicitStabilityFn z w (k + 1) - z - w +
        w * ∑ j ∈ Finset.range (k + 1), explicitStabilityFn z w j) / 2) := by
  rw [← explicitStepAux_snd_eq_sum z w k]; rfl

/-- Closed-form polynomial formula for `explicitStabilityFn z w 2`. -/
theorem explicitStabilityFn_two (z w : ℝ) :
    explicitStabilityFn z w 2 = z ^ 2 + z * w / 2 + 2 * z + 2 * w + 2 := by
  rw [explicitStabilityFn_succ_succ z w 0, Finset.sum_range_one, explicitStabilityFn_zero,
    explicitStabilityFn_one]; ring

/-- Source cumulative-sum recurrence for `i ≥ 3` matching Section 3.2 verbatim. -/
theorem explicitStabilityFn_ge_three (z w : ℝ) {i : ℕ} (hi : 3 ≤ i) :
    explicitStabilityFn z w i =
      2 * (((1 + z + w / 2) * explicitStabilityFn z w (i - 1) - z - w +
        w * ∑ j ∈ Finset.range (i - 1), explicitStabilityFn z w j) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  simpa using explicitStabilityFn_succ_succ z w k

/-- At `(z, w) = (0, 0)`, `explicitStabilityFn 0 0 i = 2` for every `i : ℕ`. -/
theorem explicitStabilityFn_zero_zero (i : ℕ) : explicitStabilityFn 0 0 i = 2 := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | k
      · exact explicitStabilityFn_zero 0 0
      · rw [explicitStabilityFn_one]; norm_num
      · rw [explicitStabilityFn_succ_succ, ih (k + 1) (by omega)]; ring

/-- **Three-term linear recurrence** satisfied by `explicitStabilityFn z w` for all `i : ℕ`:
`P_{i+2} = (2 + z + w / 2) * P_{i+1} - (1 + z - w / 2) * P_i`. -/
theorem explicitStabilityFn_recurrence (z w : ℝ) (i : ℕ) :
    explicitStabilityFn z w (i + 2) = (2 + z + w / 2) * explicitStabilityFn z w (i + 1) -
      (1 + z - w / 2) * explicitStabilityFn z w i := by
  rcases i with _ | k
  · rw [explicitStabilityFn_two, explicitStabilityFn_one, explicitStabilityFn_zero]; ring
  · have h1 := explicitStabilityFn_succ_succ z w k
    have h2 := explicitStabilityFn_succ_succ z w (k + 1)
    rw [Finset.sum_range_succ] at h2; linarith

/-- **Exact bridge from `Algorithm.explicitVolterraSeq` to `explicitStabilityFn`**. -/
theorem explicitVolterraSeq_testDrift_eq_explicitStabilityFn (lam gam h : ℝ) (i : ℕ) :
    explicitVolterraSeq (testDrift lam) (testKernel gam) 0 2 h i =
      explicitStabilityFn (h * lam) (h ^ 2 * gam) i := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · rw [explicitVolterraSeq_one, testDrift_apply, explicitStabilityFn_one]; ring
      · rw [explicitVolterraSeq_succ, explicitVolterraNext_def, testDrift_apply,
          trapeziumKernelSum_def]
        have hih : ∀ j, j ≤ k + 1 →
            explicitVolterraSeq (testDrift lam) (testKernel gam) 0 2 h j =
              explicitStabilityFn (h * lam) (h ^ 2 * gam) j :=
          fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
        have hsum : ∑ j ∈ Finset.range (k + 2), 2 * testKernel gam (gridNode 0 h (k + 1))
            (explicitVolterraSeq (testDrift lam) (testKernel gam) 0 2 h j) (gridNode 0 h j) =
            2 * gam * (∑ j ∈ Finset.range (k + 1), explicitStabilityFn (h * lam) (h ^ 2 * gam) j) +
              2 * gam * explicitStabilityFn (h * lam) (h ^ 2 * gam) (k + 1) := by
          rw [Finset.sum_range_succ, Finset.mul_sum]
          have hpre : ∑ j ∈ Finset.range (k + 1), 2 * testKernel gam (gridNode 0 h (k + 1))
              (explicitVolterraSeq (testDrift lam) (testKernel gam) 0 2 h j) (gridNode 0 h j) =
              ∑ j ∈ Finset.range (k + 1),
                2 * gam * explicitStabilityFn (h * lam) (h ^ 2 * gam) j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
            rw [testKernel_apply, hih j hjk]; ring
          rw [hpre, testKernel_apply, hih (k + 1) le_rfl]; ring
        rw [hsum, testKernel_apply, testKernel_apply, hih 0 (Nat.zero_le _),
          hih (k + 1) le_rfl, explicitStabilityFn_zero, explicitStabilityFn_succ_succ]
        ring

end ExplicitStabilityFunction

/-! ### 3. Boundary Rays, Degenerate Curve, Region Geometry, and Stability Analysis (§3.2) -/

section StabilityAnalysis

/-- Closed-form formula on the ray `w = 0`: `explicitStabilityFn z 0 i = 1 + (1 + z) ^ i`. -/
theorem explicitStabilityFn_w_zero (z : ℝ) (i : ℕ) :
    explicitStabilityFn z 0 i = 1 + (1 + z) ^ i := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | k
      · rw [explicitStabilityFn_zero]; norm_num
      · rw [explicitStabilityFn_one]; ring
      · rw [explicitStabilityFn_recurrence, ih (k + 1) (by omega), ih k (by omega)]; ring

/-- On the ray `w = 0` with `-2 < z < 0`, `|explicitStabilityFn z 0 i| < 2` for all `i ≥ 1`. -/
theorem abs_explicitStabilityFn_w_zero_lt_two {z : ℝ} (hz1 : -2 < z) (hz2 : z < 0)
    {i : ℕ} (hi : 1 ≤ i) : |explicitStabilityFn z 0 i| < 2 := by
  rw [explicitStabilityFn_w_zero]
  have habs : |1 + z| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow : |(1 + z) ^ i| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) habs (Nat.pos_iff_ne_zero.mp hi)
  rcases abs_lt.mp hpow with ⟨hlo, hhi⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- On the ray `w = 0` with `-2 < z < 0`, `explicitStabilityFn z 0 i → 1` as `i → ∞`. -/
theorem tendsto_explicitStabilityFn_w_zero {z : ℝ} (hz1 : -2 < z) (hz2 : z < 0) :
    Tendsto (explicitStabilityFn z 0) atTop (𝓝 1) := by
  have heq : explicitStabilityFn z 0 = fun i ↦ 1 + (1 + z) ^ i :=
    funext (explicitStabilityFn_w_zero z)
  rw [heq]
  have habs : |1 + z| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa using tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_iff.mpr habs)

/-- **Degenerate invariant curve**: along `w = -z ^ 2 / (4 + z)` (`z ≠ -4`),
`explicitStabilityFn z (-z ^ 2 / (4 + z)) i = 2 * (1 + z / 2) ^ i` for all `i : ℕ`. -/
theorem explicitStabilityFn_degenerate_curve {z : ℝ} (hz : z ≠ -4) (i : ℕ) :
    explicitStabilityFn z (-(z ^ 2) / (4 + z)) i = 2 * (1 + z / 2) ^ i := by
  have h4z : 4 + z ≠ 0 := by intro h; exact hz (by linarith)
  induction i using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · rw [explicitStabilityFn_one]; ring
      · rw [explicitStabilityFn_recurrence, ih (k + 1) (by omega), ih k (by omega)]
        field_simp [h4z]; ring

/-- The explicit stability region `R_E` in the `(z, w)` plane: points with `z < 0`, `w ≤ 0`, and
`|P_i(z, w)| < 2` for all `i ≥ 1`, together with the origin `(0, 0)`. -/
def explicitStabilityRegion : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ p.2 ≤ 0 ∧ ∀ i ≥ 1, |explicitStabilityFn p.1 p.2 i| < 2} ∪ {(0, 0)}

theorem explicitStabilityRegion_def (p : ℝ × ℝ) : p ∈ explicitStabilityRegion ↔
    (p.1 < 0 ∧ p.2 ≤ 0 ∧ ∀ i ≥ 1, |explicitStabilityFn p.1 p.2 i| < 2) ∨ p = (0, 0) := by rfl

/-- The open-top Schur–Cohn triangle `{-2 < z < 0, 2 * z < w ≤ 0}`. -/
def explicitSchurCohnTriangle : Set (ℝ × ℝ) :=
  {p | -2 < p.1 ∧ p.1 < 0 ∧ 2 * p.1 < p.2 ∧ p.2 ≤ 0}

theorem explicitSchurCohnTriangle_def (p : ℝ × ℝ) :
    p ∈ explicitSchurCohnTriangle ↔ -2 < p.1 ∧ p.1 < 0 ∧ 2 * p.1 < p.2 ∧ p.2 ≤ 0 := by rfl

/-- The strict stability sub-triangle `{-2 < z < 0, z ≤ w ≤ 0}` inside `explicitSchurCohnTriangle`
on which `|P_i(z, w)| < 2` holds uniformly for all `i ≥ 1`. -/
def explicitStableTriangle : Set (ℝ × ℝ) :=
  {p | -2 < p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0}

theorem explicitStableTriangle_def (p : ℝ × ℝ) :
    p ∈ explicitStableTriangle ↔ -2 < p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0 := by rfl

/-- Practical explicit stability up to horizon `N`: `|P_i(z, w)| ≤ 2` for `i ∈ [1, N]`. -/
def IsPracticallyStableExplicit (N : ℕ) (p : ℝ × ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 1 N, |explicitStabilityFn p.1 p.2 i| ≤ 2

theorem isPracticallyStableExplicit_def (N : ℕ) (p : ℝ × ℝ) : IsPracticallyStableExplicit N p ↔
    ∀ i ∈ Finset.Icc 1 N, |explicitStabilityFn p.1 p.2 i| ≤ 2 := by rfl

theorem isPracticallyStableExplicit_iff_not_exists_gt_two (N : ℕ) (p : ℝ × ℝ) :
    IsPracticallyStableExplicit N p ↔
      ¬ ∃ i ∈ Finset.Icc 1 N, 2 < |explicitStabilityFn p.1 p.2 i| := by
  rw [isPracticallyStableExplicit_def]; simp only [not_exists, not_and, not_lt]

/-- Every point on `w = -z ^ 2 / (4 + z)` (`-4 < z < 0`) belongs to `explicitStabilityRegion`. -/
theorem mem_explicitStabilityRegion_degenerate_curve {z : ℝ} (hz1 : -4 < z) (hz2 : z < 0) :
    (z, -(z ^ 2) / (4 + z)) ∈ explicitStabilityRegion := by
  have hz_ne : z ≠ -4 := ne_of_gt hz1
  have h4z : 0 < 4 + z := by linarith
  have hw : -(z ^ 2) / (4 + z) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) h4z.le
  refine Or.inl ⟨hz2, hw, fun i hi ↦ ?_⟩
  rw [explicitStabilityFn_degenerate_curve hz_ne i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_pow]
  have habs : |1 + z / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith [pow_lt_one₀ (abs_nonneg _) habs (Nat.pos_iff_ne_zero.mp hi)]

/-- Any point in `explicitStabilityRegion` satisfies `-4 < p.1 ≤ 0` and `p.2 ≤ 0`. -/
theorem neg_four_lt_fst_of_mem_explicitStabilityRegion {p : ℝ × ℝ}
    (hp : p ∈ explicitStabilityRegion) : -4 < p.1 ∧ p.1 ≤ 0 ∧ p.2 ≤ 0 := by
  rcases hp with ⟨hp1, hp2, hbd⟩ | rfl
  · have h1 := hbd 1 le_rfl
    rw [explicitStabilityFn_one] at h1
    exact ⟨by linarith [(abs_lt.mp h1).1], hp1.le, hp2⟩
  · norm_num

/-- **Unboundedness of the literal set `explicitStabilityRegion`**: along the zero-measure curve
`w = -z ^ 2 / (4 + z)` (`-4 < z < 0`), `|P_i(z, w)| = 2 |1 + z/2|^i < 2` for all `i ≥ 1` while
`w → -∞` as `z → -4⁺`. -/
theorem not_isBounded_explicitStabilityRegion :
    ¬ Bornology.IsBounded explicitStabilityRegion := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  let d : ℝ := min 1 (1 / (|R| + 1))
  have hd_pos : 0 < d := by positivity
  have hd_le_one : d ≤ 1 := min_le_left _ _
  have hd_le_inv : d ≤ 1 / (|R| + 1) := min_le_right _ _
  let z : ℝ := -4 + d
  have hmem : (z, -(z ^ 2) / (4 + z)) ∈ explicitStabilityRegion :=
    mem_explicitStabilityRegion_degenerate_curve (by dsimp [z]; linarith) (by dsimp [z]; linarith)
  have hdist_w : |-(z ^ 2) / (4 + z)| ≤ R := by
    have hsnd : dist (-(z ^ 2) / (4 + z)) 0 ≤ dist (z, -(z ^ 2) / (4 + z)) (0, 0) :=
      le_max_right _ _
    have hle := hsnd.trans (hR hmem)
    rwa [Real.dist_eq, sub_zero] at hle
  have h4z : 4 + z = d := by dsimp [z]; ring
  have hz_le : z ≤ -3 := by dsimp [z]; linarith
  have hz_sq : 9 ≤ z ^ 2 := by nlinarith
  have hw_abs : |-(z ^ 2) / (4 + z)| = z ^ 2 / d := by
    rw [h4z, abs_div, abs_neg, abs_of_nonneg (sq_nonneg z), abs_of_pos hd_pos]
  have hR_pos : 0 < |R| + 1 := by positivity
  have hlarge : 9 * (|R| + 1) ≤ z ^ 2 / d := by
    calc 9 * (|R| + 1) = 9 / (1 / (|R| + 1)) := by field_simp [hR_pos.ne']
      _ ≤ z ^ 2 / d := div_le_div₀ (sq_nonneg z) hz_sq hd_pos hd_le_inv
  linarith [le_abs_self R]

/-! #### Off-Curve Instability Dichotomy and Boundedness of the Interior / Generic Set -/

/-- Real quadratic roots via Vieta's formulas for `r ^ 2 - b * r + c = 0` when
`0 ≤ b ^ 2 - 4 * c`. -/
theorem explicitRoots_vieta {b c : ℝ} (hD : 0 ≤ b ^ 2 - 4 * c) :
    ∃ r₁ r₂ : ℝ, r₁ ≤ r₂ ∧ r₁ + r₂ = b ∧ r₁ * r₂ = c ∧
      r₁ ^ 2 - b * r₁ + c = 0 ∧ r₂ ^ 2 - b * r₂ + c = 0 := by
  let s := Real.sqrt (b ^ 2 - 4 * c)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hD
  refine ⟨(b - s) / 2, (b + s) / 2, by linarith, by ring,
    by calc ((b - s) / 2) * ((b + s) / 2) = (b ^ 2 - s ^ 2) / 4 := by ring
      _ = c := by rw [hs_sq]; ring,
    by calc ((b - s) / 2) ^ 2 - b * ((b - s) / 2) + c = (s ^ 2 - (b ^ 2 - 4 * c)) / 4 := by ring
      _ = 0 := by rw [hs_sq]; ring,
    by calc ((b + s) / 2) ^ 2 - b * ((b + s) / 2) + c = (s ^ 2 - (b ^ 2 - 4 * c)) / 4 := by ring
      _ = 0 := by rw [hs_sq]; ring⟩

/-- First-order reduction of the three-term explicit recurrence relative to characteristic roots
`r₁, r₂` satisfying `r₁ + r₂ = 2 + z + w / 2` and `r₁ * r₂ = 1 + z - w / 2`. -/
theorem explicitRecurrence_factor {z w r₁ r₂ : ℝ}
    (hsum : r₁ + r₂ = 2 + z + w / 2) (hprod : r₁ * r₂ = 1 + z - w / 2) (k : ℕ) :
    explicitStabilityFn z w (k + 1) - r₁ * explicitStabilityFn z w k =
      r₂ ^ k * (z + 2 - 2 * r₁) := by
  induction k with
  | zero => simp [explicitStabilityFn_zero, explicitStabilityFn_one]; ring
  | succ k ih =>
      rw [explicitStabilityFn_recurrence, show 2 + z + w / 2 = r₁ + r₂ from hsum.symm,
        show 1 + z - w / 2 = r₁ * r₂ from hprod.symm]
      calc (r₁ + r₂) * explicitStabilityFn z w (k + 1) -
            r₁ * r₂ * explicitStabilityFn z w k - r₁ * explicitStabilityFn z w (k + 1)
          = r₂ * (explicitStabilityFn z w (k + 1) - r₁ * explicitStabilityFn z w k) := by ring
        _ = r₂ ^ (k + 1) * (z + 2 - 2 * r₁) := by rw [ih, pow_succ']; ring

/-- Exact evaluation of the quadratic energy invariant along `explicitStabilityFn z w` at step
`k`. -/
theorem explicitEnergy_eval (z w : ℝ) (k : ℕ) :
    explicitStabilityFn z w (k + 1) ^ 2 -
        (2 + z + w / 2) * explicitStabilityFn z w (k + 1) * explicitStabilityFn z w k +
        (1 + z - w / 2) * explicitStabilityFn z w k ^ 2 =
      (1 + z - w / 2) ^ k * (-z ^ 2 - z * w - 4 * w) := by
  induction k with
  | zero =>
      simp only [pow_zero, one_mul, explicitStabilityFn_zero]; rw [explicitStabilityFn_one]; ring
  | succ k ih =>
      have hrec := explicitStabilityFn_recurrence z w k
      have hstep : explicitStabilityFn z w (k + 2) ^ 2 -
          (2 + z + w / 2) * explicitStabilityFn z w (k + 2) * explicitStabilityFn z w (k + 1) +
          (1 + z - w / 2) * explicitStabilityFn z w (k + 1) ^ 2 =
          (1 + z - w / 2) * (explicitStabilityFn z w (k + 1) ^ 2 -
            (2 + z + w / 2) * explicitStabilityFn z w (k + 1) * explicitStabilityFn z w k +
            (1 + z - w / 2) * explicitStabilityFn z w k ^ 2) := by rw [hrec]; ring
      rw [hstep, ih, pow_succ']; ring

/-- Completing-the-square decomposition of `c * (x₁ ^ 2 - b * x₁ * x₀ + c * x₀ ^ 2)`. -/
theorem explicitEnergy_sq_decomp (b c x₀ x₁ : ℝ) :
    c * (x₁ ^ 2 - b * x₁ * x₀ + c * x₀ ^ 2) =
      (c * x₀ - (b / 2) * x₁) ^ 2 + ((4 * c - b ^ 2) / 4) * x₁ ^ 2 := by ring

private lemma tendsto_max_abs_of_offCurve_real {z w : ℝ} (hcurve : z ^ 2 + (4 + z) * w ≠ 0)
    (hdom : z < -2 ∨ w < 2 * z) (hD : 0 ≤ (2 + z + w / 2) ^ 2 - 4 * (1 + z - w / 2)) :
    Tendsto (fun k : ℕ ↦ max |explicitStabilityFn z w k| |explicitStabilityFn z w (k + 1)|)
      atTop atTop := by
  obtain ⟨rMinus, rPlus, _, hsum, hprod, hrM_root, hrP_root⟩ := explicitRoots_vieta hD
  have hroot_gt_one : 1 < |rMinus| ∨ 1 < |rPlus| := by
    rcases hdom with hz | hw
    · have hPneg : (-1 - rMinus) * (-1 - rPlus) < 0 := by
        have hid : (-1 - rMinus) * (-1 - rPlus) = 1 + (rMinus + rPlus) + rMinus * rPlus := by ring
        rw [hid, hsum, hprod]; linarith
      rcases mul_neg_iff.mp hPneg with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl (lt_abs.mpr (Or.inr (by linarith)))
      · exact Or.inr (lt_abs.mpr (Or.inr (by linarith)))
    · have hmul_abs : 1 < |rMinus| * |rPlus| := by
        rw [← abs_mul, hprod]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      by_contra hnot; push Not at hnot
      have hle : |rMinus| * |rPlus| ≤ 1 :=
        (mul_le_mul hnot.1 hnot.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      linarith
  have hnot_root : ∀ r : ℝ, r ^ 2 - (2 + z + w / 2) * r + (1 + z - w / 2) = 0 →
      z + 2 - 2 * r ≠ 0 := by
    intro r hr hzero
    rw [show r = 1 + z / 2 by linarith] at hr
    have hid : (1 + z / 2) ^ 2 - (2 + z + w / 2) * (1 + z / 2) + (1 + z - w / 2) =
        -(z ^ 2 + (4 + z) * w) / 4 := by ring
    rw [hid] at hr; exact hcurve (by linarith)
  obtain ⟨rSmall, rBig, hsum', hprod', hBig, hrSmall_root⟩ :
      ∃ rSmall rBig : ℝ, rSmall + rBig = 2 + z + w / 2 ∧ rSmall * rBig = 1 + z - w / 2 ∧
        1 < |rBig| ∧ rSmall ^ 2 - (2 + z + w / 2) * rSmall + (1 + z - w / 2) = 0 := by
    rcases hroot_gt_one with hm | hp
    · exact ⟨rPlus, rMinus, by linarith, by linarith, hm, hrP_root⟩
    · exact ⟨rMinus, rPlus, hsum, hprod, hp, hrM_root⟩
  let A : ℝ := |z + 2 - 2 * rSmall|
  have hA_pos : 0 < A := abs_pos.mpr (hnot_root rSmall hrSmall_root)
  have hden_pos : 0 < 1 + |rSmall| := by positivity
  refine tendsto_atTop_mono (fun k ↦ ?_)
    (((tendsto_pow_atTop_atTop_of_one_lt hBig).const_mul_atTop hA_pos).atTop_div_const hden_pos)
  have hfac := explicitRecurrence_factor hsum' hprod' k
  have htri : A * |rBig| ^ k ≤
      |explicitStabilityFn z w (k + 1)| + |rSmall| * |explicitStabilityFn z w k| := by
    calc A * |rBig| ^ k = |rBig ^ k * (z + 2 - 2 * rSmall)| := by rw [abs_mul, abs_pow, mul_comm]
      _ = |explicitStabilityFn z w (k + 1) - rSmall * explicitStabilityFn z w k| := by rw [hfac]
      _ ≤ |explicitStabilityFn z w (k + 1)| + |rSmall| * |explicitStabilityFn z w k| := by
          simpa [abs_mul] using abs_sub (explicitStabilityFn z w (k + 1))
            (rSmall * explicitStabilityFn z w k)
  have hmax : |explicitStabilityFn z w (k + 1)| + |rSmall| * |explicitStabilityFn z w k| ≤
      (1 + |rSmall|) * max |explicitStabilityFn z w k| |explicitStabilityFn z w (k + 1)| := by
    have h1 := le_max_right |explicitStabilityFn z w k| |explicitStabilityFn z w (k + 1)|
    have h2 := mul_le_mul_of_nonneg_left
      (le_max_left |explicitStabilityFn z w k| |explicitStabilityFn z w (k + 1)|)
      (abs_nonneg rSmall)
    linarith
  exact (div_le_iff₀' hden_pos).mpr (htri.trans hmax)

/-- **Off-curve instability theorem**: if `z ^ 2 + (4 + z) * w ≠ 0` and `z < -2 ∨ w < 2 * z`,
then `max |P_k(z, w)| |P_{k+1}(z, w)| → +∞` as `k → ∞`. -/
theorem unbounded_explicitStabilityFn_of_offCurve {z w : ℝ}
    (hcurve : z ^ 2 + (4 + z) * w ≠ 0) (hdom : z < -2 ∨ w < 2 * z) :
    Tendsto (fun k : ℕ ↦ max |explicitStabilityFn z w k| |explicitStabilityFn z w (k + 1)|)
      atTop atTop := by
  by_cases hD : 0 ≤ (2 + z + w / 2) ^ 2 - 4 * (1 + z - w / 2)
  · exact tendsto_max_abs_of_offCurve_real hcurve hdom hD
  · have hdisc_pos : 0 < 4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2 := by linarith
    have hz_ge : -2 ≤ z := by
      by_contra hlt
      have hP : 1 + (2 + z + w / 2) + (1 + z - w / 2) < 0 := by linarith
      linarith [sq_nonneg (2 + z + w / 2 + 2)]
    have hw_lt : w < 2 * z := hdom.resolve_left (not_lt.mpr hz_ge)
    have hc_gt : 1 < 1 + z - w / 2 := by linarith
    have hE0_pos : 0 < -z ^ 2 - z * w - 4 * w := by
      have hid : -z ^ 2 - z * w - 4 * w =
          (4 * (1 + z - w / 2) - (2 + z + w / 2) ^ 2) + w ^ 2 / 4 := by ring
      rw [hid]; positivity
    let K : ℝ := 1 + |2 + z + w / 2| + (1 + z - w / 2)
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hlim : Tendsto (fun k : ℕ ↦ ((1 + z - w / 2) ^ k * (-z ^ 2 - z * w - 4 * w)) / K)
        atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt hc_gt).atTop_mul_const hE0_pos).atTop_div_const hK_pos
    have hsq_lim : Tendsto
        (fun j : ℕ ↦ (max |explicitStabilityFn z w j| |explicitStabilityFn z w (j + 1)|) ^ 2)
        atTop atTop := by
      refine tendsto_atTop_mono (fun j ↦ ?_) hlim
      set y₀ := explicitStabilityFn z w j
      set y₁ := explicitStabilityFn z w (j + 1)
      set N := max |y₀| |y₁|
      have hy₀ : |y₀| ≤ N := le_max_left _ _
      have hy₁ : |y₁| ≤ N := le_max_right _ _
      have hy₀_sq : y₀ ^ 2 ≤ N ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy₀ 2
      have hy₁_sq : y₁ ^ 2 ≤ N ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy₁ 2
      have hy₀₁ : |y₁ * y₀| ≤ N ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hy₁ hy₀ (abs_nonneg _) (le_trans (abs_nonneg _) hy₀)).trans_eq
          (sq N).symm
      have hE_le : y₁ ^ 2 - (2 + z + w / 2) * y₁ * y₀ + (1 + z - w / 2) * y₀ ^ 2 ≤ K * N ^ 2 := by
        have h1 : -((2 + z + w / 2) * y₁ * y₀) ≤ |(2 + z + w / 2) * (y₁ * y₀)| := by
          simpa [mul_assoc] using neg_le_abs ((2 + z + w / 2) * y₁ * y₀)
        rw [abs_mul] at h1
        have hterm2 := h1.trans (mul_le_mul_of_nonneg_left hy₀₁ (abs_nonneg _))
        have hterm3 := mul_le_mul_of_nonneg_left hy₀_sq (show 0 ≤ 1 + z - w / 2 by linarith)
        dsimp [K]; linarith
      exact (div_le_iff₀' hK_pos).mpr (by rw [← explicitEnergy_eval z w j]; exact hE_le)
    exact (Real.tendsto_sqrt_atTop.comp hsq_lim).congr fun j ↦
      Real.sqrt_sq (le_max_iff.mpr (Or.inl (abs_nonneg _)))

/-- Off-curve points with `z < -2` or `w < 2 * z` lie outside `explicitStabilityRegion`. -/
theorem not_mem_explicitStabilityRegion_of_offCurve {p : ℝ × ℝ}
    (hcurve : p.1 ^ 2 + (4 + p.1) * p.2 ≠ 0) (hdom : p.1 < -2 ∨ p.2 < 2 * p.1) :
    p ∉ explicitStabilityRegion := by
  intro hp
  rcases hp with ⟨_, _, hbd⟩ | rfl
  · obtain ⟨k, hk⟩ := ((unbounded_explicitStabilityFn_of_offCurve hcurve hdom).eventually_gt_atTop
      (2 : ℝ) |>.and (eventually_ge_atTop (1 : ℕ))).exists
    have hmax := max_lt (hbd k hk.2) (hbd (k + 1) (by omega))
    linarith [hk.1]
  · simp at hdom; linarith

/-- The vertical negative `w`-axis lies completely outside `explicitStabilityRegion` (§3.2). -/
theorem not_mem_explicitStabilityRegion_zero_left {w : ℝ} (hw : w < 0) :
    (0, w) ∉ explicitStabilityRegion :=
  not_mem_explicitStabilityRegion_of_offCurve (by simp [hw.ne]) (Or.inr (by simp [hw]))

/-- Every point of `explicitStabilityRegion` off the degenerate curve lies in
`[-2, 0] × [-4, 0]`. -/
theorem explicitStabilityRegion_diff_curve_subset :
    {p ∈ explicitStabilityRegion | p.1 ^ 2 + (4 + p.1) * p.2 ≠ 0} ⊆
      Set.Icc (-2 : ℝ) 0 ×ˢ Set.Icc (-4 : ℝ) 0 := by
  rintro ⟨z, w⟩ ⟨hp, hcurve⟩
  have hbounds := neg_four_lt_fst_of_mem_explicitStabilityRegion hp
  have hz_ge : -2 ≤ z := by
    by_contra hlt
    exact not_mem_explicitStabilityRegion_of_offCurve hcurve (Or.inl (lt_of_not_ge hlt)) hp
  have hw_ge : 2 * z ≤ w := by
    by_contra hlt
    exact not_mem_explicitStabilityRegion_of_offCurve hcurve (Or.inr (lt_of_not_ge hlt)) hp
  refine ⟨⟨hz_ge, hbounds.2.1⟩, ⟨by linarith, hbounds.2.2⟩⟩

/-- **Boundedness off the degenerate curve**. -/
theorem isBounded_explicitStabilityRegion_diff_curve :
    Bornology.IsBounded {p ∈ explicitStabilityRegion | p.1 ^ 2 + (4 + p.1) * p.2 ≠ 0} :=
  ((Metric.isBounded_Icc (-2 : ℝ) 0).prod (Metric.isBounded_Icc (-4 : ℝ) 0)).subset
    explicitStabilityRegion_diff_curve_subset

/-- **Interior boundedness**: every interior point of `explicitStabilityRegion` lies in
`[-2, 0] × [-4, 0]`. -/
theorem interior_explicitStabilityRegion_subset :
    interior explicitStabilityRegion ⊆ Set.Icc (-2 : ℝ) 0 ×ˢ Set.Icc (-4 : ℝ) 0 := by
  intro p hp
  have hbounds := neg_four_lt_fst_of_mem_explicitStabilityRegion (interior_subset hp)
  rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨r, hr_pos, hr_sub⟩
  have hnot_dom : ¬ (p.1 < -2 ∨ p.2 < 2 * p.1) := by
    intro hdom
    let δ : ℝ := min (r / 2) 1
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hball : ∀ s : ℝ, 0 < s → s < r → (p.1, p.2 - s) ∈ explicitStabilityRegion := by
      intro s hs0 hsr
      refine interior_subset (hr_sub (Metric.mem_ball.mpr ?_))
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      refine max_lt hr_pos ?_
      rw [show p.2 - s - p.2 = -s by ring, abs_neg, abs_of_pos hs0]; exact hsr
    have hdom' : ∀ s : ℝ, 0 < s →
        (p.1, p.2 - s).1 < -2 ∨ (p.1, p.2 - s).2 < 2 * (p.1, p.2 - s).1 :=
      fun s hs ↦ hdom.imp id fun hw ↦ by dsimp; linarith
    by_cases hc1 : p.1 ^ 2 + (4 + p.1) * (p.2 - δ) = 0
    · have hc2 : p.1 ^ 2 + (4 + p.1) * (p.2 - δ / 2) ≠ 0 := by
        intro hc2'
        have h4 : 0 < 4 + p.1 := by linarith [hbounds.1]
        have : (4 + p.1) * (δ / 2) = 0 := by linarith
        exact hδ_pos.ne' (by nlinarith)
      exact not_mem_explicitStabilityRegion_of_offCurve hc2 (hdom' (δ / 2) (by linarith))
        (hball (δ / 2) (by linarith) (by linarith))
    · exact not_mem_explicitStabilityRegion_of_offCurve hc1 (hdom' δ hδ_pos)
        (hball δ hδ_pos hδ_lt)
  push Not at hnot_dom
  exact ⟨⟨hnot_dom.1, hbounds.2.1⟩, ⟨by linarith, hbounds.2.2⟩⟩

/-- `interior explicitStabilityRegion` is bounded in `ℝ × ℝ`. -/
theorem isBounded_interior_explicitStabilityRegion :
    Bornology.IsBounded (interior explicitStabilityRegion) :=
  ((Metric.isBounded_Icc (-2 : ℝ) 0).prod (Metric.isBounded_Icc (-4 : ℝ) 0)).subset
    interior_explicitStabilityRegion_subset

end StabilityAnalysis

end Papers.arxiv_2306_12600
