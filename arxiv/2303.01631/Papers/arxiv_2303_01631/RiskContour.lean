module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning for Stochastic Nonlinear
   Systems in Uncertain Environments via Motion Primitives", arXiv:2303.01631 (v2),
   https://arxiv.org/abs/2303.01631. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Data.Finsupp.Weight
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.Moments.Cantelli

/-!
# Risk Contours, Cantelli Concentration, and Moment Polynomials

This module formalizes the polynomial obstacle representation, non-Gaussian risk contours,
Cantelli one-sided concentration bounds, inner risk-contour approximation, multi-obstacle
collision bounds, and exact state-time moment polynomial construction for real-time tube-based
risk-bounded motion planning.

## Main declarations

- **Polynomial uncertain obstacles**:
  `Papers.arxiv_2303_01631.evalObstaclePoly`, `Papers.arxiv_2303_01631.obstacleSet`,
  `Papers.arxiv_2303_01631.negObstacleRV`, and their evaluation, measurability, and closedness
  properties.
- **Risk contours and inner approximation**:
  `Papers.arxiv_2303_01631.riskContour`, `Papers.arxiv_2303_01631.innerRiskContour`,
  `Papers.arxiv_2303_01631.mem_innerRiskContour_iff_sq_le`, and
  `Papers.arxiv_2303_01631.mem_innerRiskContour_of_neg_mean_of_sq_le`.
- **Cantelli's one-sided concentration inequality**:
  `Papers.arxiv_2303_01631.cantelli_integral_sq_mul_measureReal_nonneg_le`,
  `Papers.arxiv_2303_01631.cantelli_measureReal_nonneg_le`, and
  `Papers.arxiv_2303_01631.cantelli_measureReal_nonneg_le_of_neg`.
- **Risk-contour soundness and multi-obstacle bounds**:
  `Papers.arxiv_2303_01631.innerRiskContour_subset_riskContour`,
  `Papers.arxiv_2303_01631.jointObstacleSet`, `Papers.arxiv_2303_01631.jointRiskContour`,
  `Papers.arxiv_2303_01631.jointInnerRiskContour`,
  `Papers.arxiv_2303_01631.jointInnerRiskContour_subset_jointRiskContour`, and
  `Papers.arxiv_2303_01631.jointCollision_measureReal_le`.
- **Exact moment polynomials, grevlex moment ordering, and witnesses**:
  `Papers.arxiv_2303_01631.evalStateTimePoly`,
  `Papers.arxiv_2303_01631.stateTimeNoiseEquiv`,
  `Papers.arxiv_2303_01631.splitStateTimeNoise`,
  `Papers.arxiv_2303_01631.momentPoly`, `Papers.arxiv_2303_01631.firstMomentPoly`,
  `Papers.arxiv_2303_01631.secondMomentPoly`,
  `Papers.arxiv_2303_01631.evalStateTimePoly_firstMomentPoly`,
  `Papers.arxiv_2303_01631.evalStateTimePoly_secondMomentPoly`,
  `Papers.arxiv_2303_01631.memLp_evalObstaclePoly_of_moments`,
  `Papers.arxiv_2303_01631.mem_innerRiskContour_iff_momentPoly`,
  `Papers.arxiv_2303_01631.mem_innerRiskContour_of_momentPoly_neg`,
  `Papers.arxiv_2303_01631.noiseMoment`, `Papers.arxiv_2303_01631.grevlexMomentOrder`,
  `Papers.arxiv_2303_01631.nonvacuous_innerRiskContour_circularObstacle`, and
  `Papers.arxiv_2303_01631.boundary_degeneracy_not_mem_innerRiskContour`.

## Source correspondence

- `sec/problem_definition.tex` (Section 2):
  - Polynomial obstacle representation (Eq. (2), line 9): `evalObstaclePoly`, `obstacleSet`.
  - Moment order and graded reverse lexicographic moment order: `noiseMoment`,
    `grevlexMomentOrder`, `momentExponentsOfOrder`, `sortedMomentExponents`,
    `momentSequenceOfOrder`.
- `sec/method/method_1_risk_contour.tex` (Section 3.1):
  - Risk contour (Eq. (4), line 7): `riskContour`.
  - Inner risk contour approximation (Eq. (5), line 16) and Theorem 1 (citing Theorem 1 of
    Jasour, Wang, and Williams 2021): `innerRiskContour`, `innerRiskContour_subset_riskContour`.
  - Cantelli one-sided concentration inequality (Eq. (6), line 26):
    `cantelli_integral_sq_mul_measureReal_nonneg_le`, `cantelli_measureReal_nonneg_le`,
    `cantelli_measureReal_nonneg_le_of_neg`.
  - Multi-obstacle extensions and deterministic moment polynomial extraction: `jointObstacleSet`,
    `jointRiskContour`, `jointInnerRiskContour`, `jointInnerRiskContour_subset_jointRiskContour`,
    `jointCollision_measureReal_le`, `firstMomentPoly`, `secondMomentPoly`,
    `evalStateTimePoly_firstMomentPoly`, `evalStateTimePoly_secondMomentPoly`.

## Formalization notes

- In `sec/method/method_1_risk_contour.tex` (`arXiv:2303.01631v2`),
  Eqs. (5) and (6) (lines 16, 26) divide by $E[g^2]$ (resp.
  $E[z^2]$) without guarding against $E[g^2] = 0$. When $g = 0$ almost surely (for example, on
  the deterministic obstacle boundary $p(\mathbf{x}, \tilde{\omega}, t) = 0$), we have
  $E[g] = 0 \leq 0$ and $\mathrm{Prob}(g \geq 0) = 1$, while $E[g^2] = 0$ leaves the quotient
  undefined (and under totalized division $0 / 0 = 0 \leq \Delta$ for $\Delta < 1$, would falsely
  include $\mathbf{x}$ in the risk contour). Both `innerRiskContour` and
  `cantelli_measureReal_nonneg_le` explicitly require $0 < E[g^2]$, which holds automatically
  whenever $E[g] < 0$ (`mem_innerRiskContour_of_neg_mean_of_sq_le`).
- In `sec/method/method_1_risk_contour.tex` (`arXiv:2303.01631v2`),
  the discussion of $M$ obstacles (written "$2M$ uncertain obstacles") states that enforcing the
  per-obstacle risk-contour constraints at threshold $\Delta$ bounds the probability of colliding
  with any obstacle by $\Delta$. By the union bound, per-obstacle threshold $\Delta$ bounds the
  joint collision probability by $M \Delta$ (`jointCollision_measureReal_le`), whereas bounding
  joint collision probability by $\Delta$ requires per-obstacle budgets summing to at most
  $\Delta$ (such as $\Delta / M$, `jointCollision_measureReal_le_of_div`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped MonomialOrder

namespace Papers.arxiv_2303_01631

/-! ### 1. Polynomial uncertain obstacles -/

section Obstacles

/-- Polynomial ring `ℝ[x, w, t]` for uncertain obstacle polynomials in `n` state variables
(`Fin n`), `d` noise variables (`Fin d`), and scalar time (`Unit`). -/
@[nolint defsWithUnderscore]
abbrev ObstaclePoly (n d : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ

/-- Polynomial ring `ℝ[x, t]` for state-time moment and contour polynomials in `n` state
variables (`Fin n`) and scalar time (`Unit`). -/
@[nolint defsWithUnderscore]
abbrev StateTimePoly (n : ℕ) : Type := MvPolynomial (Fin n ⊕ Unit) ℝ

/-- Evaluates a state-noise-time polynomial `p` at state `x`, noise `w`, and time `t`. -/
@[nolint defsWithUnderscore]
noncomputable def evalObstaclePoly {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim x (Sum.elim w (fun _ ↦ t))) p

/-- Definitional unfolding of `evalObstaclePoly`. -/
theorem evalObstaclePoly_def {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly p x w t =
      MvPolynomial.eval (Sum.elim x (Sum.elim w (fun _ ↦ t))) p :=
  by rfl

/-- Evaluation of a constant obstacle polynomial. -/
@[simp, grind =]
theorem evalObstaclePoly_C {n d : ℕ} (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (MvPolynomial.C r) x w t = r := by
  simp [evalObstaclePoly_def]

/-- Evaluation of a state coordinate variable in an obstacle polynomial. -/
@[simp, grind =]
theorem evalObstaclePoly_X_state {n d : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (MvPolynomial.X (Sum.inl i)) x w t = x i := by
  simp [evalObstaclePoly_def]

/-- Evaluation of a noise coordinate variable in an obstacle polynomial. -/
@[simp, grind =]
theorem evalObstaclePoly_X_noise {n d : ℕ} (j : Fin d)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (MvPolynomial.X (Sum.inr (Sum.inl j))) x w t = w j := by
  simp [evalObstaclePoly_def]

/-- Evaluation of the time variable in an obstacle polynomial. -/
@[simp, grind =]
theorem evalObstaclePoly_X_time {n d : ℕ} (u : Unit)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (MvPolynomial.X (Sum.inr (Sum.inr u))) x w t = t := by
  simp [evalObstaclePoly_def]

/-- Additivity of obstacle polynomial evaluation. -/
@[simp, grind =]
theorem evalObstaclePoly_add {n d : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (p + q) x w t =
      evalObstaclePoly p x w t + evalObstaclePoly q x w t := by
  simp [evalObstaclePoly_def]

/-- Negation of obstacle polynomial evaluation. -/
@[simp, grind =]
theorem evalObstaclePoly_neg {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (-p) x w t = -evalObstaclePoly p x w t := by
  simp [evalObstaclePoly_def]

/-- Subtraction of obstacle polynomial evaluation. -/
@[simp, grind =]
theorem evalObstaclePoly_sub {n d : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (p - q) x w t =
      evalObstaclePoly p x w t - evalObstaclePoly q x w t := by
  simp [evalObstaclePoly_def]

/-- Multiplicativity of obstacle polynomial evaluation. -/
@[simp, grind =]
theorem evalObstaclePoly_mul {n d : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (p * q) x w t =
      evalObstaclePoly p x w t * evalObstaclePoly q x w t := by
  simp [evalObstaclePoly_def]

/-- Power compatibility of obstacle polynomial evaluation. -/
@[simp, grind =]
theorem evalObstaclePoly_pow {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (p ^ k) x w t = evalObstaclePoly p x w t ^ k := by
  simp [evalObstaclePoly_def]

/-- Scalar multiplication compatibility of obstacle polynomial evaluation. -/
@[simp, grind =]
theorem evalObstaclePoly_smul {n d : ℕ} (c : ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (c • p) x w t = c * evalObstaclePoly p x w t := by
  simp [evalObstaclePoly_def]

/-- For fixed noise `w` and time `t`, `x ↦ evalObstaclePoly p x w t` is continuous on
`EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_evalObstaclePoly {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (w : Fin d → ℝ) (t : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ evalObstaclePoly p x w t) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ evalObstaclePoly p x w t) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ γ ∈ p.support, p.coeff γ *
        ∏ s : Fin n ⊕ Fin d ⊕ Unit, Sum.elim x (Sum.elim w (fun _ ↦ t)) s ^ γ s := by
    ext x
    rw [evalObstaclePoly_def, MvPolynomial.eval_eq']
  rw [heq]
  refine continuous_finsetSum p.support fun γ _ ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun s _ ↦ ?_)
  rcases s with i | (j | u)
  · simp only [Sum.elim_inl]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).pow _
  · simp only [Sum.elim_inr, Sum.elim_inl]
    exact continuous_const
  · simp only [Sum.elim_inr]
    exact continuous_const

/-- For fixed noise `w` and time `t`, `x ↦ evalObstaclePoly p x w t` is Borel measurable. -/
theorem measurable_evalObstaclePoly {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (w : Fin d → ℝ) (t : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ evalObstaclePoly p x w t) :=
  (continuous_evalObstaclePoly p w t).measurable

/-- For a measurable noise vector `w : Ω → Fin d → ℝ`, `ω ↦ evalObstaclePoly p x (w ω) t` is
measurable. -/
theorem measurable_evalObstaclePoly_noise {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {w : Ω → Fin d → ℝ} (hw : Measurable w)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Measurable (fun ω ↦ evalObstaclePoly p x (w ω) t) := by
  have heq : (fun ω ↦ evalObstaclePoly p x (w ω) t) =
      fun ω ↦ ∑ γ ∈ p.support, p.coeff γ *
        ∏ s : Fin n ⊕ Fin d ⊕ Unit,
          Sum.elim x (Sum.elim (w ω) (fun _ ↦ t)) s ^ γ s := by
    ext ω
    rw [evalObstaclePoly_def, MvPolynomial.eval_eq']
  rw [heq]
  refine Finset.measurable_sum p.support fun γ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun s _ ↦ ?_)
  rcases s with i | (j | u)
  · simp only [Sum.elim_inl]
    exact measurable_const
  · exact ((measurable_pi_apply j).comp hw).pow_const _
  · simp only [Sum.elim_inr]
    exact measurable_const

/-- Sublevel obstacle set `{x | evalObstaclePoly p x w t ≤ 0}` at noise realization `w` and time
`t`. -/
@[nolint defsWithUnderscore]
noncomputable def obstacleSet {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Fin d → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | evalObstaclePoly p x w t ≤ 0}

/-- Definitional unfolding of `obstacleSet`. -/
theorem obstacleSet_def {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (w : Fin d → ℝ) (t : ℝ) :
    obstacleSet p w t = {x | evalObstaclePoly p x w t ≤ 0} :=
  by rfl

/-- Membership characterization for `obstacleSet`. -/
@[simp, grind =]
theorem mem_obstacleSet_iff {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Fin d → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ obstacleSet p w t ↔ evalObstaclePoly p x w t ≤ 0 :=
  by rfl

/-- Every polynomial obstacle set `obstacleSet p w t` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_obstacleSet {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (w : Fin d → ℝ) (t : ℝ) :
    IsClosed (obstacleSet p w t) :=
  isClosed_le (continuous_evalObstaclePoly p w t) continuous_const

/-- Every polynomial obstacle set `obstacleSet p w t` is Borel measurable. -/
theorem measurableSet_obstacleSet {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (w : Fin d → ℝ) (t : ℝ) :
    MeasurableSet (obstacleSet p w t) :=
  (isClosed_obstacleSet p w t).measurableSet

/-- For a measurable noise vector `w`, the collision event `{ω | x ∈ obstacleSet p (w ω) t}` is
measurable. -/
theorem measurableSet_obstacleEvent {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {w : Ω → Fin d → ℝ} (hw : Measurable w)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    MeasurableSet {ω | x ∈ obstacleSet p (w ω) t} :=
  measurableSet_le (measurable_evalObstaclePoly_noise p hw x t) measurable_const

/-- Negated obstacle random variable `g(ω) = -p(x, w(ω), t)`, so collision `p ≤ 0` corresponds
to `0 ≤ g`. -/
@[nolint defsWithUnderscore]
noncomputable def negObstacleRV {Ω : Type*} {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Ω → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) : ℝ :=
  -evalObstaclePoly p x (w ω) t

/-- Definitional unfolding of `negObstacleRV`. -/
theorem negObstacleRV_def {Ω : Type*} {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Ω → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    negObstacleRV p w x t = fun ω ↦ -evalObstaclePoly p x (w ω) t :=
  by rfl

/-- Pointwise evaluation of `negObstacleRV`. -/
@[simp, grind =]
theorem negObstacleRV_apply {Ω : Type*} {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Ω → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) :
    negObstacleRV p w x t ω = -evalObstaclePoly p x (w ω) t :=
  by rfl

/-- Nonnegativity of `negObstacleRV p w x t ω` is equivalent to collision
`x ∈ obstacleSet p (w ω) t`. -/
@[grind =]
theorem negObstacleRV_nonneg_iff {Ω : Type*} {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Ω → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) :
    0 ≤ negObstacleRV p w x t ω ↔ x ∈ obstacleSet p (w ω) t := by
  simp [mem_obstacleSet_iff]

/-- Set identity `{ω | 0 ≤ negObstacleRV p w x t ω} = {ω | x ∈ obstacleSet p (w ω) t}`. -/
theorem setOf_negObstacleRV_nonneg {Ω : Type*} {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Ω → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    {ω | 0 ≤ negObstacleRV p w x t ω} = {ω | x ∈ obstacleSet p (w ω) t} := by
  ext ω
  exact negObstacleRV_nonneg_iff p w x t ω

end Obstacles

/-! ### 2. Risk contour and second-moment inner approximation -/

section RiskContourDefs

/-- Risk contour at risk level `Δ` and time `t`: states whose collision probability with the
uncertain obstacle `p(·, w, t) ≤ 0` is at most `Δ`. -/
@[nolint defsWithUnderscore]
noncomputable def riskContour {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | μ.real {ω | x ∈ obstacleSet p (w ω) t} ≤ Δ}

/-- Definitional unfolding of `riskContour`. -/
theorem riskContour_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ) :
    riskContour μ w p Δ t = {x | μ.real {ω | x ∈ obstacleSet p (w ω) t} ≤ Δ} :=
  by rfl

/-- Membership characterization for `riskContour`. -/
@[simp, grind =]
theorem mem_riskContour_iff {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ riskContour μ w p Δ t ↔ μ.real {ω | x ∈ obstacleSet p (w ω) t} ≤ Δ :=
  by rfl

/-- Monotonicity of `riskContour` in the risk threshold `Δ`. -/
theorem riskContour_mono {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) (t : ℝ) :
    riskContour μ w p Δ₁ t ⊆ riskContour μ w p Δ₂ t :=
  fun _ hx ↦ hx.trans hΔ

/-- Second-moment Cantelli inner approximation of the risk contour at level `Δ` and time `t`,
requiring `E[g] ≤ 0`, `0 < E[g ^ 2]`, and `(E[g ^ 2] - E[g] ^ 2) / E[g ^ 2] ≤ Δ` for
`g = negObstacleRV p w x t`. -/
@[nolint defsWithUnderscore]
noncomputable def innerRiskContour {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∫ ω, negObstacleRV p w x t ω ∂μ) ≤ 0 ∧
    0 < (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ∧
    ((∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) -
      (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2) /
      (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ≤ Δ}

/-- Definitional unfolding of `innerRiskContour`. -/
theorem innerRiskContour_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ) :
    innerRiskContour μ w p Δ t =
      {x | (∫ ω, negObstacleRV p w x t ω ∂μ) ≤ 0 ∧
        0 < (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ∧
        ((∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) -
          (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2) /
          (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ≤ Δ} :=
  by rfl

/-- Membership characterization for `innerRiskContour`. -/
@[simp, grind =]
theorem mem_innerRiskContour_iff {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ innerRiskContour μ w p Δ t ↔
      (∫ ω, negObstacleRV p w x t ω ∂μ) ≤ 0 ∧
      0 < (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ∧
      ((∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) -
        (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2) /
        (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ≤ Δ :=
  by rfl

/-- Monotonicity of `innerRiskContour` in the risk threshold `Δ`. -/
theorem innerRiskContour_mono {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) (t : ℝ) :
    innerRiskContour μ w p Δ₁ t ⊆ innerRiskContour μ w p Δ₂ t :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hΔ⟩

/-- Division-free polynomial inequality equivalence for membership in `innerRiskContour`:
`(E[g ^ 2] - E[g] ^ 2) / E[g ^ 2] ≤ Δ` is equivalent to `(1 - Δ) * E[g ^ 2] ≤ E[g] ^ 2`
whenever `0 < E[g ^ 2]`. -/
theorem mem_innerRiskContour_iff_sq_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μ : Measure Ω} {w : Ω → Fin d → ℝ}
    {p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ}
    {Δ t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ innerRiskContour μ w p Δ t ↔
      (∫ ω, negObstacleRV p w x t ω ∂μ) ≤ 0 ∧
      0 < (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ∧
      (1 - Δ) * (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ≤
        (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2 := by
  rw [mem_innerRiskContour_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hsq_pos ↦ ?_
  rw [div_le_iff₀ hsq_pos]
  constructor <;> intro h <;> linarith

/-- When the mean of `g = negObstacleRV p w x t` is strictly negative (`E[g] < 0`) and
`g ∈ L^2(μ)`, the second-moment positivity `0 < E[g ^ 2]` holds automatically from
`E[g ^ 2] = Var[g] + E[g] ^ 2`, so `(1 - Δ) * E[g ^ 2] ≤ E[g] ^ 2` suffices for
`x ∈ innerRiskContour μ w p Δ t`. -/
theorem mem_innerRiskContour_of_neg_mean_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → Fin d → ℝ}
    {p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ}
    {Δ t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hz : MemLp (negObstacleRV p w x t) 2 μ)
    (hneg : (∫ ω, negObstacleRV p w x t ω ∂μ) < 0)
    (hsq : (1 - Δ) * (∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ) ≤
      (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2) :
    x ∈ innerRiskContour μ w p Δ t := by
  have hvar : 0 ≤ variance (negObstacleRV p w x t) μ :=
    variance_nonneg (negObstacleRV p w x t) μ
  rw [variance_eq_sub hz] at hvar
  simp only [Pi.pow_apply] at hvar
  have hsq_pos : 0 < ∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ := by
    have hm2 : 0 < (∫ ω, negObstacleRV p w x t ω ∂μ) ^ 2 := sq_pos_of_neg hneg
    linarith
  exact mem_innerRiskContour_iff_sq_le.mpr ⟨hneg.le, hsq_pos, hsq⟩

end RiskContourDefs

/-! ### 3. Cantelli's one-sided concentration inequality -/

section CantelliConcentration

/-- Division-free Cantelli one-sided concentration inequality for non-positive mean: if
`z ∈ L^2(μ)` on a probability space satisfies `∫ ω, z ω ∂μ ≤ 0`, then
`(∫ ω, z ω ^ 2 ∂μ) * μ.real {ω | 0 ≤ z ω} ≤ (∫ ω, z ω ^ 2 ∂μ) - (∫ ω, z ω ∂μ) ^ 2`. -/
theorem cantelli_integral_sq_mul_measureReal_nonneg_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ℝ}
    (hz : MemLp z 2 μ) (hmean : ∫ ω, z ω ∂μ ≤ 0) :
    (∫ ω, z ω ^ 2 ∂μ) * μ.real {ω | 0 ≤ z ω} ≤
      (∫ ω, z ω ^ 2 ∂μ) - (∫ ω, z ω ∂μ) ^ 2 := by
  have h := ProbabilityTheory.add_sq_mul_measureReal_sub_integral_ge_le_variance
    hz (neg_nonneg.mpr hmean)
  rw [ProbabilityTheory.variance_eq_sub hz] at h
  simp only [Pi.pow_apply] at h
  have hset : {ω | -∫ ω', z ω' ∂μ ≤ z ω - μ[z]} = {ω | 0 ≤ z ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro hω <;> linarith
  have hadd : ((∫ ω, z ω ^ 2 ∂μ) - (∫ ω, z ω ∂μ) ^ 2) + (-∫ ω, z ω ∂μ) ^ 2 =
      ∫ ω, z ω ^ 2 ∂μ := by
    ring
  rwa [hset, hadd] at h

/-- Ratio form of Cantelli's one-sided concentration inequality: if `z ∈ L^2(μ)` on a probability
space satisfies `∫ ω, z ω ∂μ ≤ 0` and `0 < ∫ ω, z ω ^ 2 ∂μ`, then
`μ.real {ω | 0 ≤ z ω} ≤ ((∫ ω, z ω ^ 2 ∂μ) - (∫ ω, z ω ∂μ) ^ 2) / (∫ ω, z ω ^ 2 ∂μ)`. -/
theorem cantelli_measureReal_nonneg_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ℝ}
    (hz : MemLp z 2 μ) (hmean : ∫ ω, z ω ∂μ ≤ 0)
    (hsq_pos : 0 < ∫ ω, z ω ^ 2 ∂μ) :
    μ.real {ω | 0 ≤ z ω} ≤
      ((∫ ω, z ω ^ 2 ∂μ) - (∫ ω, z ω ∂μ) ^ 2) / (∫ ω, z ω ^ 2 ∂μ) := by
  rw [le_div_iff₀ hsq_pos, mul_comm]
  exact cantelli_integral_sq_mul_measureReal_nonneg_le hz hmean

/-- Strict-negative-mean ratio form of Cantelli's one-sided concentration inequality: when
`∫ ω, z ω ∂μ < 0` and `z ∈ L^2(μ)`, `0 < ∫ ω, z ω ^ 2 ∂μ` holds automatically and
`μ.real {ω | 0 ≤ z ω} ≤ ((∫ ω, z ω ^ 2 ∂μ) - (∫ ω, z ω ∂μ) ^ 2) / (∫ ω, z ω ^ 2 ∂μ)`. -/
theorem cantelli_measureReal_nonneg_le_of_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ℝ}
    (hz : MemLp z 2 μ) (hmean : ∫ ω, z ω ∂μ < 0) :
    μ.real {ω | 0 ≤ z ω} ≤
      ((∫ ω, z ω ^ 2 ∂μ) - (∫ ω, z ω ∂μ) ^ 2) / (∫ ω, z ω ^ 2 ∂μ) := by
  have hvar : 0 ≤ variance z μ := variance_nonneg z μ
  rw [variance_eq_sub hz] at hvar
  simp only [Pi.pow_apply] at hvar
  have hsq_pos : 0 < ∫ ω, z ω ^ 2 ∂μ := by
    have hm2 : 0 < (∫ ω, z ω ∂μ) ^ 2 := sq_pos_of_neg hmean
    linarith
  exact cantelli_measureReal_nonneg_le hz hmean.le hsq_pos

end CantelliConcentration

/-! ### 4. Risk-contour inner approximation and multi-obstacle collision bounds -/

section RiskContourTheorems

/-- Pointwise inner approximation soundness: if `x ∈ innerRiskContour μ w p Δ t` and
`ω ↦ evalObstaclePoly p x (w ω) t` lies in `L^2(μ)`, then `x ∈ riskContour μ w p Δ t`. -/
theorem mem_riskContour_of_mem_innerRiskContour {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → Fin d → ℝ}
    {p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ} {Δ t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hp : MemLp (fun ω ↦ evalObstaclePoly p x (w ω) t) 2 μ)
    (hx : x ∈ innerRiskContour μ w p Δ t) :
    x ∈ riskContour μ w p Δ t := by
  obtain ⟨hmean, hsq_pos, hbound⟩ := (mem_innerRiskContour_iff μ w p Δ t x).mp hx
  have hz : MemLp (negObstacleRV p w x t) 2 μ := hp.neg
  have hcant := cantelli_measureReal_nonneg_le hz hmean hsq_pos
  rw [setOf_negObstacleRV_nonneg] at hcant
  exact (mem_riskContour_iff μ w p Δ t x).mpr (hcant.trans hbound)

/-- Inner risk contour inclusion: under square-integrability of `ω ↦ evalObstaclePoly p x (w ω) t`,
the second-moment inner approximation `innerRiskContour μ w p Δ t` is a subset of the exact risk
contour `riskContour μ w p Δ t`. -/
theorem innerRiskContour_subset_riskContour {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → Fin d → ℝ}
    {p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ} {Δ t : ℝ}
    (hp : ∀ x : EuclideanSpace ℝ (Fin n),
      MemLp (fun ω ↦ evalObstaclePoly p x (w ω) t) 2 μ) :
    innerRiskContour μ w p Δ t ⊆ riskContour μ w p Δ t :=
  fun x hx ↦ mem_riskContour_of_mem_innerRiskContour (hp x) hx

/-- Joint obstacle region occupied by `M` uncertain obstacles `p 0, ..., p (M - 1)` at noise
realizations `w` and time `t`. -/
@[nolint defsWithUnderscore]
noncomputable def jointObstacleSet {M n d : ℕ}
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Fin M → Fin d → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ i : Fin M, obstacleSet (p i) (w i) t

/-- Definitional unfolding of `jointObstacleSet`. -/
theorem jointObstacleSet_def {M n d : ℕ}
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Fin M → Fin d → ℝ) (t : ℝ) :
    jointObstacleSet p w t = ⋃ i : Fin M, obstacleSet (p i) (w i) t :=
  by rfl

/-- Membership characterization for `jointObstacleSet`. -/
@[simp, grind =]
theorem mem_jointObstacleSet_iff {M n d : ℕ}
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Fin M → Fin d → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ jointObstacleSet p w t ↔ ∃ i : Fin M, x ∈ obstacleSet (p i) (w i) t :=
  Set.mem_iUnion

/-- Every finite union of polynomial obstacle sets is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_jointObstacleSet {M n d : ℕ}
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Fin M → Fin d → ℝ) (t : ℝ) :
    IsClosed (jointObstacleSet p w t) :=
  isClosed_iUnion_of_finite fun i ↦ isClosed_obstacleSet (p i) (w i) t

/-- Every finite union of polynomial obstacle sets is Borel measurable. -/
theorem measurableSet_jointObstacleSet {M n d : ℕ}
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (w : Fin M → Fin d → ℝ) (t : ℝ) :
    MeasurableSet (jointObstacleSet p w t) :=
  (isClosed_jointObstacleSet p w t).measurableSet

/-- Joint risk contour for `M` uncertain obstacles at per-obstacle threshold `Δ` and time `t`. -/
@[nolint defsWithUnderscore]
noncomputable def jointRiskContour {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin M, riskContour μ (w i) (p i) Δ t

/-- Definitional unfolding of `jointRiskContour`. -/
theorem jointRiskContour_def {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ) :
    jointRiskContour μ w p Δ t = ⋂ i : Fin M, riskContour μ (w i) (p i) Δ t :=
  by rfl

/-- Membership characterization for `jointRiskContour`. -/
@[simp, grind =]
theorem mem_jointRiskContour_iff {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ jointRiskContour μ w p Δ t ↔
      ∀ i : Fin M, μ.real {ω | x ∈ obstacleSet (p i) (w i ω) t} ≤ Δ := by
  simp [jointRiskContour_def]

/-- Monotonicity of `jointRiskContour` in the risk threshold `Δ`. -/
theorem jointRiskContour_mono {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) (t : ℝ) :
    jointRiskContour μ w p Δ₁ t ⊆ jointRiskContour μ w p Δ₂ t :=
  Set.iInter_mono fun i ↦ riskContour_mono μ (w i) (p i) hΔ t

/-- Joint second-moment inner risk contour for `M` uncertain obstacles at threshold `Δ` and
time `t`. -/
@[nolint defsWithUnderscore]
noncomputable def jointInnerRiskContour {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin M, innerRiskContour μ (w i) (p i) Δ t

/-- Definitional unfolding of `jointInnerRiskContour`. -/
theorem jointInnerRiskContour_def {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ) :
    jointInnerRiskContour μ w p Δ t = ⋂ i : Fin M, innerRiskContour μ (w i) (p i) Δ t :=
  by rfl

/-- Membership characterization for `jointInnerRiskContour`. -/
@[simp, grind =]
theorem mem_jointInnerRiskContour_iff {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ jointInnerRiskContour μ w p Δ t ↔
      ∀ i : Fin M, x ∈ innerRiskContour μ (w i) (p i) Δ t :=
  Set.mem_iInter

/-- Monotonicity of `jointInnerRiskContour` in the risk threshold `Δ`. -/
theorem jointInnerRiskContour_mono {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) (t : ℝ) :
    jointInnerRiskContour μ w p Δ₁ t ⊆ jointInnerRiskContour μ w p Δ₂ t :=
  Set.iInter_mono fun i ↦ innerRiskContour_mono μ (w i) (p i) hΔ t

/-- Multi-obstacle inner risk contour inclusion: under per-obstacle square-integrability,
`jointInnerRiskContour μ w p Δ t ⊆ jointRiskContour μ w p Δ t`. -/
theorem jointInnerRiskContour_subset_jointRiskContour {Ω : Type*} [MeasurableSpace Ω]
    {M n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Fin M → Ω → Fin d → ℝ}
    {p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ} {Δ t : ℝ}
    (hp : ∀ (i : Fin M) (x : EuclideanSpace ℝ (Fin n)),
      MemLp (fun ω ↦ evalObstaclePoly (p i) x (w i ω) t) 2 μ) :
    jointInnerRiskContour μ w p Δ t ⊆ jointRiskContour μ w p Δ t :=
  Set.iInter_mono fun i ↦ innerRiskContour_subset_riskContour (hp i)

/-- Union bound on the joint collision probability across `M` uncertain obstacles: if
`x ∈ jointRiskContour μ w p Δ t`, then the probability of colliding with at least one obstacle is
at most `M * Δ`. -/
theorem jointCollision_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    {μ : Measure Ω} {w : Fin M → Ω → Fin d → ℝ}
    {p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ} {Δ t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ jointRiskContour μ w p Δ t) :
    μ.real {ω | ∃ i : Fin M, x ∈ obstacleSet (p i) (w i ω) t} ≤ (M : ℝ) * Δ := by
  have hunion : {ω | ∃ i : Fin M, x ∈ obstacleSet (p i) (w i ω) t} =
      ⋃ i : Fin M, {ω | x ∈ obstacleSet (p i) (w i ω) t} := by
    ext ω
    simp
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    ∑ i : Fin M, μ.real {ω | x ∈ obstacleSet (p i) (w i ω) t}
        ≤ ∑ _i : Fin M, Δ :=
          Finset.sum_le_sum fun i _ ↦ (mem_jointRiskContour_iff μ w p Δ t x).mp hx i
    _ = (M : ℝ) * Δ := by simp

/-- Union bound on the joint collision probability for a point in
`jointInnerRiskContour μ w p Δ t`. -/
theorem jointCollision_measureReal_le_of_mem_jointInnerRiskContour
    {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Fin M → Ω → Fin d → ℝ}
    {p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ} {Δ t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hp : ∀ (i : Fin M) (y : EuclideanSpace ℝ (Fin n)),
      MemLp (fun ω ↦ evalObstaclePoly (p i) y (w i ω) t) 2 μ)
    (hx : x ∈ jointInnerRiskContour μ w p Δ t) :
    μ.real {ω | ∃ i : Fin M, x ∈ obstacleSet (p i) (w i ω) t} ≤ (M : ℝ) * Δ :=
  jointCollision_measureReal_le (jointInnerRiskContour_subset_jointRiskContour hp hx)

/-- Risk-allocation union bound: when `0 ≤ Δ` and each obstacle `i : Fin M` satisfies the
per-obstacle risk contour constraint at budget `Δ / M`, the joint collision probability is bounded
by `Δ`. -/
theorem jointCollision_measureReal_le_of_div {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    {μ : Measure Ω} {w : Fin M → Ω → Fin d → ℝ}
    {p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ} {Δ t : ℝ}
    (hΔ : 0 ≤ Δ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin M, x ∈ riskContour μ (w i) (p i) (Δ / M) t) :
    μ.real {ω | ∃ i : Fin M, x ∈ obstacleSet (p i) (w i ω) t} ≤ Δ := by
  have hle := jointCollision_measureReal_le ((mem_jointRiskContour_iff μ w p (Δ / M) t x).mpr hx)
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hle.trans (by simp [hΔ])
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rwa [mul_div_cancel₀ Δ hM_ne] at hle

end RiskContourTheorems

/-! ### 5. Exact moment polynomials and graded reverse lexicographic moment order -/

section MomentPolynomials

/-- Evaluates a state-time polynomial `P : MvPolynomial (Fin n ⊕ Unit) ℝ` at state `x` and
time `t`. -/
@[nolint defsWithUnderscore]
noncomputable def evalStateTimePoly {n : ℕ} (P : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim x (fun _ ↦ t)) P

/-- Definitional unfolding of `evalStateTimePoly`. -/
theorem evalStateTimePoly_def {n : ℕ} (P : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly P x t = MvPolynomial.eval (Sum.elim x (fun _ ↦ t)) P :=
  by rfl

/-- Evaluation of a constant state-time polynomial. -/
@[simp, grind =]
theorem evalStateTimePoly_C {n : ℕ} (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (MvPolynomial.C r) x t = r := by
  simp [evalStateTimePoly_def]

/-- Evaluation of a state variable in a state-time polynomial. -/
@[simp, grind =]
theorem evalStateTimePoly_X_state {n : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (MvPolynomial.X (Sum.inl i)) x t = x i := by
  simp [evalStateTimePoly_def]

/-- Evaluation of the time variable in a state-time polynomial. -/
@[simp, grind =]
theorem evalStateTimePoly_X_time {n : ℕ} (u : Unit)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (MvPolynomial.X (Sum.inr u)) x t = t := by
  simp [evalStateTimePoly_def]

/-- Additivity of state-time polynomial evaluation. -/
@[simp, grind =]
theorem evalStateTimePoly_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (P + Q) x t = evalStateTimePoly P x t + evalStateTimePoly Q x t := by
  simp [evalStateTimePoly_def]

/-- Negation of state-time polynomial evaluation. -/
@[simp, grind =]
theorem evalStateTimePoly_neg {n : ℕ} (P : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (-P) x t = -evalStateTimePoly P x t := by
  simp [evalStateTimePoly_def]

/-- Subtraction of state-time polynomial evaluation. -/
@[simp, grind =]
theorem evalStateTimePoly_sub {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (P - Q) x t = evalStateTimePoly P x t - evalStateTimePoly Q x t := by
  simp [evalStateTimePoly_def]

/-- Multiplicativity of state-time polynomial evaluation. -/
@[simp, grind =]
theorem evalStateTimePoly_mul {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (P * Q) x t = evalStateTimePoly P x t * evalStateTimePoly Q x t := by
  simp [evalStateTimePoly_def]

/-- Power compatibility of state-time polynomial evaluation. -/
@[simp, grind =]
theorem evalStateTimePoly_pow {n : ℕ} (P : MvPolynomial (Fin n ⊕ Unit) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (P ^ k) x t = evalStateTimePoly P x t ^ k := by
  simp [evalStateTimePoly_def]

/-- Scalar multiplication compatibility of state-time polynomial evaluation. -/
@[simp, grind =]
theorem evalStateTimePoly_smul {n : ℕ} (c : ℝ) (P : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (c • P) x t = c * evalStateTimePoly P x t := by
  simp [evalStateTimePoly_def]

/-- Variable reindexing equivalence grouping state and time variables `(Fin n ⊕ Unit)` separately
from noise variables `Fin d`. -/
@[nolint defsWithUnderscore]
def stateTimeNoiseEquiv (n d : ℕ) : (Fin n ⊕ Unit) ⊕ Fin d ≃ Fin n ⊕ Fin d ⊕ Unit where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr u) => .inr (.inr u)
    | .inr j => .inr (.inl j)
  invFun
    | .inl i => .inl (.inl i)
    | .inr (.inl j) => .inr j
    | .inr (.inr u) => .inl (.inr u)
  left_inv x := by rcases x with (i | u) | j <;> rfl
  right_inv x := by rcases x with i | (j | u) <;> rfl

/-- Definitional unfolding of `stateTimeNoiseEquiv`. -/
theorem stateTimeNoiseEquiv_def (n d : ℕ) :
    stateTimeNoiseEquiv n d =
      { toFun := fun
          | .inl (.inl i) => .inl i
          | .inl (.inr u) => .inr (.inr u)
          | .inr j => .inr (.inl j)
        invFun := fun
          | .inl i => .inl (.inl i)
          | .inr (.inl j) => .inr j
          | .inr (.inr u) => .inl (.inr u)
        left_inv := fun x ↦ by rcases x with (i | u) | j <;> rfl
        right_inv := fun x ↦ by rcases x with i | (j | u) <;> rfl } :=
  by rfl

/-- Algebra equivalence decomposing `MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ` into polynomials in
state-time variables `Fin n ⊕ Unit` with coefficients in noise polynomials
`MvPolynomial (Fin d) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def splitStateTimeNoise (n d : ℕ) :
    MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ ≃ₐ[ℝ]
      MvPolynomial (Fin n ⊕ Unit) (MvPolynomial (Fin d) ℝ) :=
  (MvPolynomial.renameEquiv ℝ (stateTimeNoiseEquiv n d).symm).trans
    (MvPolynomial.sumAlgEquiv ℝ (Fin n ⊕ Unit) (Fin d))

/-- Definitional unfolding of `splitStateTimeNoise`. -/
theorem splitStateTimeNoise_def (n d : ℕ) :
    splitStateTimeNoise n d =
      (MvPolynomial.renameEquiv ℝ (stateTimeNoiseEquiv n d).symm).trans
        (MvPolynomial.sumAlgEquiv ℝ (Fin n ⊕ Unit) (Fin d)) :=
  by rfl

@[simp, grind =]
theorem splitStateTimeNoise_C {n d : ℕ} (r : ℝ) :
    splitStateTimeNoise n d (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) := by
  simp [splitStateTimeNoise_def]

@[simp, grind =]
theorem splitStateTimeNoise_X_state {n d : ℕ} (i : Fin n) :
    splitStateTimeNoise n d (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X (Sum.inl i) := by
  simp [splitStateTimeNoise_def, stateTimeNoiseEquiv]

@[simp, grind =]
theorem splitStateTimeNoise_X_noise {n d : ℕ} (j : Fin d) :
    splitStateTimeNoise n d (MvPolynomial.X (Sum.inr (Sum.inl j))) =
      MvPolynomial.C (MvPolynomial.X j) := by
  simp [splitStateTimeNoise_def, stateTimeNoiseEquiv]

@[simp, grind =]
theorem splitStateTimeNoise_X_time {n d : ℕ} (u : Unit) :
    splitStateTimeNoise n d (MvPolynomial.X (Sum.inr (Sum.inr u))) =
      MvPolynomial.X (Sum.inr u) := by
  simp [splitStateTimeNoise_def, stateTimeNoiseEquiv]

/-- Expected moment of the noise vector `w : Ω → Fin d → ℝ` at multi-index `α : Fin d →₀ ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable def noiseMoment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ) (α : Fin d →₀ ℕ) : ℝ :=
  ∫ ω, ∏ j : Fin d, w ω j ^ α j ∂μ

/-- Definitional unfolding of `noiseMoment`. -/
theorem noiseMoment_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ) (α : Fin d →₀ ℕ) :
    noiseMoment μ w α = ∫ ω, ∏ j : Fin d, w ω j ^ α j ∂μ :=
  by rfl

/-- Zeroth moment of any random noise vector under a probability measure equals `1`. -/
@[simp, grind =]
theorem noiseMoment_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Fin d → ℝ) :
    noiseMoment μ w 0 = 1 := by
  simp [noiseMoment_def]

/-- Deterministic state-time polynomial obtained by taking the expectation over `w` of every
noise-polynomial coefficient of `splitStateTimeNoise n d q`. -/
@[nolint defsWithUnderscore]
noncomputable def momentPoly {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) : MvPolynomial (Fin n ⊕ Unit) ℝ :=
  ∑ α ∈ (splitStateTimeNoise n d q).support,
    MvPolynomial.monomial α
      (∫ ω, MvPolynomial.eval (w ω) ((splitStateTimeNoise n d q).coeff α) ∂μ)

/-- Definitional unfolding of `momentPoly`. -/
theorem momentPoly_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) :
    momentPoly μ w q =
      ∑ α ∈ (splitStateTimeNoise n d q).support,
        MvPolynomial.monomial α
          (∫ ω, MvPolynomial.eval (w ω) ((splitStateTimeNoise n d q).coeff α) ∂μ) :=
  by rfl

/-- First-moment state-time polynomial `P₂(x, t) = E[-p(x, w, t)]` corresponding to `E[g]`. -/
@[nolint defsWithUnderscore]
noncomputable def firstMomentPoly {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) : MvPolynomial (Fin n ⊕ Unit) ℝ :=
  momentPoly μ w (-p)

/-- Definitional unfolding of `firstMomentPoly`. -/
theorem firstMomentPoly_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) :
    firstMomentPoly μ w p = momentPoly μ w (-p) :=
  by rfl

/-- Second-moment state-time polynomial `P₁(x, t) = E[(-p(x, w, t)) ^ 2] = E[p(x, w, t) ^ 2]`
corresponding to `E[g ^ 2]`. -/
@[nolint defsWithUnderscore]
noncomputable def secondMomentPoly {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) : MvPolynomial (Fin n ⊕ Unit) ℝ :=
  momentPoly μ w (p ^ 2)

/-- Definitional unfolding of `secondMomentPoly`. -/
theorem secondMomentPoly_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) :
    secondMomentPoly μ w p = momentPoly μ w (p ^ 2) :=
  by rfl

private lemma eval_map_splitStateTimeNoise {n d : ℕ}
    (q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w₀ : Fin d → ℝ) (t : ℝ) :
    MvPolynomial.eval (Sum.elim x (fun _ : Unit ↦ t))
      (MvPolynomial.map (MvPolynomial.eval w₀) (splitStateTimeNoise n d q)) =
      evalObstaclePoly q x w₀ t := by
  let φ₁ : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ →ₐ[ℝ] ℝ :=
    (MvPolynomial.aeval (Sum.elim x (fun _ : Unit ↦ t))).comp
      ((MvPolynomial.mapAlgHom (MvPolynomial.aeval w₀)).comp
        (splitStateTimeNoise n d).toAlgHom)
  let φ₂ : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ →ₐ[ℝ] ℝ :=
    MvPolynomial.aeval (Sum.elim x (Sum.elim w₀ (fun _ ↦ t)))
  have heq : φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext
    rintro (i | (j | u))
    · simp [φ₁, φ₂]
    · simp [φ₁, φ₂]
    · simp [φ₁, φ₂]
  have hcongr := DFunLike.congr_fun heq q
  simpa [φ₁, φ₂, evalObstaclePoly_def, MvPolynomial.coe_aeval_eq_eval] using hcongr

private lemma evalObstaclePoly_eq_sum_split {n d : ℕ}
    (q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w₀ : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly q x w₀ t =
      ∑ α ∈ (splitStateTimeNoise n d q).support,
        MvPolynomial.eval w₀ ((splitStateTimeNoise n d q).coeff α) *
          (α.prod fun s k ↦ Sum.elim x (fun _ : Unit ↦ t) s ^ k) := by
  rw [← eval_map_splitStateTimeNoise q x w₀ t]
  conv_lhs =>
    arg 2
    rw [MvPolynomial.as_sum (splitStateTimeNoise n d q), map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]

private lemma splitStateTimeNoise_monomial {n d : ℕ}
    (δ : Fin n ⊕ Fin d ⊕ Unit →₀ ℕ) (r : ℝ) :
    let δ' : (Fin n ⊕ Unit) ⊕ Fin d →₀ ℕ :=
      δ.mapDomain (stateTimeNoiseEquiv n d).symm
    let α : Fin n ⊕ Unit →₀ ℕ := δ'.comapDomain Sum.inl Sum.inl_injective.injOn
    let β : Fin d →₀ ℕ := δ'.comapDomain Sum.inr Sum.inr_injective.injOn
    splitStateTimeNoise n d (MvPolynomial.monomial δ r) =
      MvPolynomial.monomial α (MvPolynomial.monomial β r) ∧
      β.degree ≤ δ.degree := by
  intro δ' α β
  have hsplit : α.mapDomain Sum.inl + β.mapDomain Sum.inr = δ' := by
    ext (s | j)
    · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range β (Sum.inl s) (by simp)]
      simp [α]
    · rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range α (Sum.inr j) (by simp),
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      simp [β]
  have hren : MvPolynomial.renameEquiv ℝ (stateTimeNoiseEquiv n d).symm
      (MvPolynomial.monomial δ r) =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial α r) *
        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β (1 : ℝ)) := by
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]
    change MvPolynomial.monomial δ' r = _
    rw [← hsplit, MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have hpoly : splitStateTimeNoise n d (MvPolynomial.monomial δ r) =
      MvPolynomial.monomial α (MvPolynomial.monomial β r) := by
    rw [splitStateTimeNoise_def, AlgEquiv.trans_apply, hren, map_mul]
    have h1 : MvPolynomial.sumAlgEquiv ℝ (Fin n ⊕ Unit) (Fin d)
        (MvPolynomial.rename Sum.inl (MvPolynomial.monomial α r)) =
        MvPolynomial.monomial α (MvPolynomial.C r) := by
      have hc := DFunLike.congr_fun
        (MvPolynomial.sumAlgEquiv_comp_rename_inl ℝ (Fin n ⊕ Unit) (Fin d))
        (MvPolynomial.monomial α r)
      simpa using hc
    have h2 : MvPolynomial.sumAlgEquiv ℝ (Fin n ⊕ Unit) (Fin d)
        (MvPolynomial.rename Sum.inr (MvPolynomial.monomial β (1 : ℝ))) =
        MvPolynomial.C (MvPolynomial.monomial β (1 : ℝ)) := by
      have hc := DFunLike.congr_fun
        (MvPolynomial.sumAlgEquiv_comp_rename_inr ℝ (Fin n ⊕ Unit) (Fin d))
        (MvPolynomial.monomial β (1 : ℝ))
      simpa using hc
    rw [h1, h2, mul_comm, MvPolynomial.C_mul_monomial, mul_comm,
      MvPolynomial.C_mul_monomial, mul_one]
  have hdeg : β.degree ≤ δ.degree := by
    have hβ : β.degree ≤ δ'.degree :=
      Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd Sum.inr_injective.injOn
    have hδ_eq : δ'.degree = δ.degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      exact Finsupp.sum_mapDomain_index (h := fun _ (k : ℕ) ↦ k)
        (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    exact hβ.trans_eq hδ_eq
  exact ⟨hpoly, hdeg⟩

private lemma degree_le_totalDegree_of_mem_support_coeff_split {n d : ℕ}
    (q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {α : Fin n ⊕ Unit →₀ ℕ} {β : Fin d →₀ ℕ}
    (hβ : β ∈ ((splitStateTimeNoise n d q).coeff α).support) :
    β.degree ≤ q.totalDegree := by
  classical
  have hcoeff : (splitStateTimeNoise n d q).coeff α =
      ∑ δ ∈ q.support,
        (splitStateTimeNoise n d (MvPolynomial.monomial δ (q.coeff δ))).coeff α := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [map_sum, MvPolynomial.coeff_sum]
  rw [hcoeff] at hβ
  obtain ⟨δ, hδ, hβδ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ)
  obtain ⟨hpoly, hdeg⟩ := splitStateTimeNoise_monomial δ (q.coeff δ)
  rw [hpoly] at hβδ
  simp only [MvPolynomial.coeff_monomial] at hβδ
  split_ifs at hβδ with hα
  · subst hα
    rw [MvPolynomial.support_monomial] at hβδ
    split_ifs at hβδ
    · simp at hβδ
    · rw [Finset.mem_singleton] at hβδ
      subst hβδ
      exact hdeg.trans (MvPolynomial.le_totalDegree hδ)
  · simp at hβδ

private lemma integrable_eval_noise_of_moments {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {w : Ω → Fin d → ℝ} {K : ℕ}
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ K →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (c : MvPolynomial (Fin d) ℝ) (hc : ∀ β ∈ c.support, β.degree ≤ K) :
    Integrable (fun ω ↦ MvPolynomial.eval (w ω) c) μ := by
  have heq : (fun ω ↦ MvPolynomial.eval (w ω) c) =
      fun ω ↦ ∑ β ∈ c.support, c.coeff β * ∏ j : Fin d, w ω j ^ β j := by
    ext ω
    exact MvPolynomial.eval_eq' (w ω) c
  rw [heq]
  exact integrable_finsetSum c.support fun β hβ ↦
    (hmom β (hc β hβ)).const_mul (c.coeff β)

/-- General evaluation identity for `momentPoly`: under moment integrability up to the total
degree of `q`, evaluating `momentPoly μ w q` at `(x, t)` equals
`∫ ω, evalObstaclePoly q x (w ω) t ∂μ`. -/
theorem evalStateTimePoly_momentPoly {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (q : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ q.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ) :
    evalStateTimePoly (momentPoly μ w q) x t =
      ∫ ω, evalObstaclePoly q x (w ω) t ∂μ := by
  have hlhs : evalStateTimePoly (momentPoly μ w q) x t =
      ∑ α ∈ (splitStateTimeNoise n d q).support,
        (∫ ω, MvPolynomial.eval (w ω) ((splitStateTimeNoise n d q).coeff α) ∂μ) *
          (α.prod fun s k ↦ Sum.elim x (fun _ : Unit ↦ t) s ^ k) := by
    rw [evalStateTimePoly_def, momentPoly_def, map_sum]
    simp_rw [MvPolynomial.eval_monomial]
  have hrhs_fn : (fun ω ↦ evalObstaclePoly q x (w ω) t) =
      fun ω ↦ ∑ α ∈ (splitStateTimeNoise n d q).support,
        (MvPolynomial.eval (w ω) ((splitStateTimeNoise n d q).coeff α)) *
          (α.prod fun s k ↦ Sum.elim x (fun _ : Unit ↦ t) s ^ k) := by
    ext ω
    exact evalObstaclePoly_eq_sum_split q x (w ω) t
  have hint : ∀ α ∈ (splitStateTimeNoise n d q).support,
      Integrable (fun ω ↦ (MvPolynomial.eval (w ω) ((splitStateTimeNoise n d q).coeff α)) *
        (α.prod fun s k ↦ Sum.elim x (fun _ : Unit ↦ t) s ^ k)) μ := by
    intro α _
    exact (integrable_eval_noise_of_moments hmom ((splitStateTimeNoise n d q).coeff α)
      fun β hβ ↦ degree_le_totalDegree_of_mem_support_coeff_split q hβ).mul_const _
  rw [hlhs, hrhs_fn, integral_finsetSum (splitStateTimeNoise n d q).support hint]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← integral_mul_const]

/-- Exact evaluation of `firstMomentPoly μ w p`: under noise moment integrability up to
`p.totalDegree`, evaluating `firstMomentPoly μ w p` at `(x, t)` equals
`∫ ω, negObstacleRV p w x t ω ∂μ`. -/
theorem evalStateTimePoly_firstMomentPoly {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ) :
    evalStateTimePoly (firstMomentPoly μ w p) x t =
      ∫ ω, negObstacleRV p w x t ω ∂μ := by
  rw [firstMomentPoly_def, evalStateTimePoly_momentPoly μ w (-p) x t
    (by simpa [MvPolynomial.totalDegree_neg] using hmom)]
  simp

/-- Exact evaluation of `secondMomentPoly μ w p`: under noise moment integrability up to
`2 * p.totalDegree`, evaluating `secondMomentPoly μ w p` at `(x, t)` equals
`∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ`. -/
theorem evalStateTimePoly_secondMomentPoly {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ) :
    evalStateTimePoly (secondMomentPoly μ w p) x t =
      ∫ ω, negObstacleRV p w x t ω ^ 2 ∂μ := by
  have hmom2 : ∀ β : Fin d →₀ ℕ, β.degree ≤ (p ^ 2).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ :=
    fun β hβ ↦ hmom β (hβ.trans (by simpa [two_mul] using MvPolynomial.totalDegree_pow p 2))
  rw [secondMomentPoly_def, evalStateTimePoly_momentPoly μ w (p ^ 2) x t hmom2]
  simp

/-- Square-integrability (`L^2(μ)`) of `ω ↦ evalObstaclePoly p x (w ω) t` from finite noise moments
up to order `2 * p.totalDegree`. -/
theorem memLp_evalObstaclePoly_of_moments {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ) :
    MemLp (fun ω ↦ evalObstaclePoly p x (w ω) t) 2 μ := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := by
    simpa using hmom 0 (Nat.zero_le _)
  have hfin : IsFiniteMeasure μ := (integrable_const_iff.mp h1).resolve_left one_ne_zero
  rcases Nat.eq_zero_or_pos p.totalDegree with hdeg0 | hdeg_pos
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0]
    simpa using memLp_const (p.coeff 0)
  · have hw_meas : ∀ j : Fin d, AEMeasurable (fun ω ↦ w ω j) μ := by
      intro j
      have hj_deg : (Finsupp.single j 1 : Fin d →₀ ℕ).degree ≤ 2 * p.totalDegree := by
        simp only [Finsupp.degree_single]
        omega
      have hj_int := hmom (Finsupp.single j 1) hj_deg
      have hj_eq : (fun ω ↦ ∏ k : Fin d, w ω k ^ (Finsupp.single j 1 : Fin d →₀ ℕ) k) =
          fun ω ↦ w ω j := by
        ext ω
        simp only [Finsupp.single_apply, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [hj_eq] at hj_int
      exact hj_int.aemeasurable
    have haesm : AEStronglyMeasurable (fun ω ↦ evalObstaclePoly p x (w ω) t) μ := by
      refine AEMeasurable.aestronglyMeasurable ?_
      have heq : (fun ω ↦ evalObstaclePoly p x (w ω) t) =
          fun ω ↦ ∑ γ ∈ p.support, p.coeff γ *
            ∏ s : Fin n ⊕ Fin d ⊕ Unit,
              Sum.elim x (Sum.elim (w ω) (fun _ ↦ t)) s ^ γ s := by
        ext ω
        rw [evalObstaclePoly_def, MvPolynomial.eval_eq']
      rw [heq]
      refine Finset.aemeasurable_fun_sum p.support fun γ _ ↦
        aemeasurable_const.mul (Finset.aemeasurable_fun_prod Finset.univ fun s _ ↦ ?_)
      rcases s with i | (j | u)
      · simp only [Sum.elim_inl]
        exact aemeasurable_const
      · exact (hw_meas j).pow_const _
      · simp only [Sum.elim_inr]
        exact aemeasurable_const
    refine (memLp_two_iff_integrable_sq haesm).mpr ?_
    have hsq_eq : (fun ω ↦ evalObstaclePoly p x (w ω) t ^ 2) =
        fun ω ↦ evalObstaclePoly (p ^ 2) x (w ω) t := by
      ext ω
      simp
    rw [hsq_eq]
    let F := splitStateTimeNoise n d (p ^ 2)
    have hF_eq : (fun ω ↦ evalObstaclePoly (p ^ 2) x (w ω) t) =
        fun ω ↦ ∑ α ∈ F.support, MvPolynomial.eval (w ω) (F.coeff α) *
          (α.prod fun s k ↦ Sum.elim x (fun _ : Unit ↦ t) s ^ k) := by
      ext ω
      exact evalObstaclePoly_eq_sum_split (p ^ 2) x (w ω) t
    rw [hF_eq]
    have hmom2 : ∀ β : Fin d →₀ ℕ, β.degree ≤ (p ^ 2).totalDegree →
        Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ :=
      fun β hβ ↦ hmom β (hβ.trans (by simpa [two_mul] using MvPolynomial.totalDegree_pow p 2))
    refine integrable_finsetSum F.support fun α _ ↦ ?_
    exact (integrable_eval_noise_of_moments hmom2 (F.coeff α)
      fun β hβ ↦ degree_le_totalDegree_of_mem_support_coeff_split (p ^ 2) hβ).mul_const _

/-- Moment-based inner risk-contour inclusion: under finite noise moments up to order
`2 * p.totalDegree`, `innerRiskContour μ w p Δ t ⊆ riskContour μ w p Δ t`. -/
theorem innerRiskContour_subset_riskContour_of_moments {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → Fin d → ℝ}
    {p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ} {Δ t : ℝ}
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ) :
    innerRiskContour μ w p Δ t ⊆ riskContour μ w p Δ t :=
  innerRiskContour_subset_riskContour fun x ↦ memLp_evalObstaclePoly_of_moments μ w p x t hmom

/-- Characterization of `innerRiskContour` in terms of the deterministic state-time moment
polynomials `firstMomentPoly μ w p` and `secondMomentPoly μ w p`. -/
theorem mem_innerRiskContour_iff_momentPoly {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (Δ t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ) :
    x ∈ innerRiskContour μ w p Δ t ↔
      evalStateTimePoly (firstMomentPoly μ w p) x t ≤ 0 ∧
      0 < evalStateTimePoly (secondMomentPoly μ w p) x t ∧
      (1 - Δ) * evalStateTimePoly (secondMomentPoly μ w p) x t ≤
        evalStateTimePoly (firstMomentPoly μ w p) x t ^ 2 := by
  have hmom1 : ∀ β : Fin d →₀ ℕ, β.degree ≤ p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ :=
    fun β hβ ↦ hmom β (hβ.trans (Nat.le_mul_of_pos_left p.totalDegree two_pos))
  rw [mem_innerRiskContour_iff_sq_le, evalStateTimePoly_firstMomentPoly μ w p x t hmom1,
    evalStateTimePoly_secondMomentPoly μ w p x t hmom]

/-- Sufficient moment-polynomial criterion for membership in `innerRiskContour` (and hence in
`riskContour`): if `firstMomentPoly μ w p` is strictly negative at `(x, t)` and
`(1 - Δ) * P₁(x, t) ≤ P₂(x, t) ^ 2`, then `x ∈ innerRiskContour μ w p Δ t`. -/
theorem mem_innerRiskContour_of_momentPoly_neg {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (Δ t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (hneg : evalStateTimePoly (firstMomentPoly μ w p) x t < 0)
    (hsq : (1 - Δ) * evalStateTimePoly (secondMomentPoly μ w p) x t ≤
      evalStateTimePoly (firstMomentPoly μ w p) x t ^ 2) :
    x ∈ innerRiskContour μ w p Δ t := by
  have hmom1 : ∀ β : Fin d →₀ ℕ, β.degree ≤ p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ :=
    fun β hβ ↦ hmom β (hβ.trans (Nat.le_mul_of_pos_left p.totalDegree two_pos))
  rw [evalStateTimePoly_firstMomentPoly μ w p x t hmom1] at hneg hsq
  rw [evalStateTimePoly_secondMomentPoly μ w p x t hmom] at hsq
  exact mem_innerRiskContour_of_neg_mean_of_sq_le
    (memLp_evalObstaclePoly_of_moments μ w p x t hmom).neg hneg hsq

/-- Graded reverse lexicographic (grevlex) monomial order on multi-indices `Fin d →₀ ℕ` of
`d`-dimensional noise moments. -/
@[nolint defsWithUnderscore]
noncomputable def grevlexMomentOrder (d : ℕ) : MonomialOrder (Fin d) :=
  TauCeti.MonomialOrder.degRevLex

/-- Definitional unfolding of `grevlexMomentOrder`. -/
theorem grevlexMomentOrder_def (d : ℕ) :
    grevlexMomentOrder d = TauCeti.MonomialOrder.degRevLex :=
  by rfl

/-- Non-strict comparison under `grevlexMomentOrder d` unfolds to `TauCeti.DegRevLex` order. -/
@[simp, grind =]
theorem grevlexMomentOrder_le_iff {d : ℕ} {α β : Fin d →₀ ℕ} :
    α ≼[grevlexMomentOrder d] β ↔ TauCeti.toDegRevLex α ≤ TauCeti.toDegRevLex β := by
  rw [grevlexMomentOrder_def, TauCeti.MonomialOrder.degRevLex_le_iff]

/-- Strict comparison under `grevlexMomentOrder d` unfolds to `TauCeti.DegRevLex` strict order. -/
@[simp, grind =]
theorem grevlexMomentOrder_lt_iff {d : ℕ} {α β : Fin d →₀ ℕ} :
    α ≺[grevlexMomentOrder d] β ↔ TauCeti.toDegRevLex α < TauCeti.toDegRevLex β := by
  rw [grevlexMomentOrder_def, TauCeti.MonomialOrder.degRevLex_lt_iff]

/-- Variable ordering under `grevlexMomentOrder d`: lower-indexed coordinates precede higher-indexed
coordinates (`w_0 > w_1 > ... > w_{d-1}`). -/
@[grind =]
theorem grevlexMomentOrder_single_lt_iff {d : ℕ} {i j : Fin d} :
    Finsupp.single i 1 ≺[grevlexMomentOrder d] Finsupp.single j 1 ↔ j < i := by
  rw [grevlexMomentOrder_def, TauCeti.MonomialOrder.degRevLex_single_lt_iff]

/-- Monotonicity of total moment order under `grevlexMomentOrder d`. -/
theorem grevlexMomentOrder_degree_le {d : ℕ} {α β : Fin d →₀ ℕ}
    (h : α ≼[grevlexMomentOrder d] β) : α.degree ≤ β.degree := by
  rw [grevlexMomentOrder_le_iff] at h
  exact TauCeti.DegRevLex.monotone_degree h

/-- Finite set of all `d`-variable multi-indices `α : Fin d →₀ ℕ` of total moment order `k`. -/
@[nolint defsWithUnderscore]
noncomputable def momentExponentsOfOrder (d k : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Finset.univ : Finset (Fin d → Fin (k + 1))).image
    (fun f ↦ Finsupp.equivFunOnFinite.symm fun j ↦ (f j : ℕ))).filter
    fun α ↦ α.degree = k

/-- Definitional unfolding of `momentExponentsOfOrder`. -/
theorem momentExponentsOfOrder_def (d k : ℕ) :
    momentExponentsOfOrder d k =
      ((Finset.univ : Finset (Fin d → Fin (k + 1))).image
        (fun f ↦ Finsupp.equivFunOnFinite.symm fun j ↦ (f j : ℕ))).filter
        fun α ↦ α.degree = k :=
  by rfl

/-- Membership characterization for `momentExponentsOfOrder d k`: `α` belongs to
`momentExponentsOfOrder d k` if and only if `α.degree = k`. -/
@[simp, grind =]
theorem mem_momentExponentsOfOrder_iff {d k : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ momentExponentsOfOrder d k ↔ α.degree = k := by
  simp only [momentExponentsOfOrder_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, and_iff_right_iff_imp]
  intro hdeg
  have hj_lt : ∀ j : Fin d, α j < k + 1 := fun j ↦ by
    have hle : α j ≤ ∑ i : Fin d, α i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [← Finsupp.degree_eq_sum, hdeg] at hle
    omega
  refine ⟨fun j ↦ ⟨α j, hj_lt j⟩, ?_⟩
  ext j
  simp

/-- Sequence of all `d`-variable multi-indices of order `k` sorted in graded reverse lexicographic
order (`grevlexMomentOrder d`). -/
@[nolint defsWithUnderscore]
noncomputable def sortedMomentExponents (d k : ℕ) : List (Fin d →₀ ℕ) :=
  List.map TauCeti.ofDegRevLex
    (((momentExponentsOfOrder d k).image TauCeti.toDegRevLex).sort (· ≤ ·))

/-- Definitional unfolding of `sortedMomentExponents`. -/
theorem sortedMomentExponents_def (d k : ℕ) :
    sortedMomentExponents d k =
      List.map TauCeti.ofDegRevLex
        (((momentExponentsOfOrder d k).image TauCeti.toDegRevLex).sort (· ≤ ·)) :=
  by rfl

/-- Membership characterization for `sortedMomentExponents d k`. -/
@[simp, grind =]
theorem mem_sortedMomentExponents_iff {d k : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ sortedMomentExponents d k ↔ α.degree = k := by
  rw [sortedMomentExponents_def, List.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [Finset.mem_sort, Finset.mem_image] at hβ
    obtain ⟨γ, hγ, rfl⟩ := hβ
    simpa using (mem_momentExponentsOfOrder_iff.mp hγ)
  · intro hdeg
    refine ⟨TauCeti.toDegRevLex α, ?_, TauCeti.ofDegRevLex_toDegRevLex α⟩
    rw [Finset.mem_sort, Finset.mem_image]
    exact ⟨α, mem_momentExponentsOfOrder_iff.mpr hdeg, rfl⟩

/-- `sortedMomentExponents d k` has no duplicate entries. -/
theorem sortedMomentExponents_nodup (d k : ℕ) :
    (sortedMomentExponents d k).Nodup :=
  (Finset.sort_nodup _ _).map TauCeti.ofDegRevLex_injective

/-- `sortedMomentExponents d k` is pairwise non-decreasing under `grevlexMomentOrder d`. -/
theorem sortedMomentExponents_pairwise (d k : ℕ) :
    (sortedMomentExponents d k).Pairwise (fun α β ↦ α ≼[grevlexMomentOrder d] β) := by
  rw [sortedMomentExponents_def, List.pairwise_map]
  refine (Finset.pairwise_sort _ (· ≤ ·)).imp fun {a b} hab ↦ ?_
  rw [grevlexMomentOrder_le_iff]
  simpa using hab

/-- Sequence `m_k` of all order-`k` moments of the random vector `w : Ω → Fin d → ℝ` sorted in
graded reverse lexicographic order (`grevlexMomentOrder d`). -/
@[nolint defsWithUnderscore]
noncomputable def momentSequenceOfOrder {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ) (k : ℕ) : List ℝ :=
  (sortedMomentExponents d k).map (noiseMoment μ w)

/-- Definitional unfolding of `momentSequenceOfOrder`. -/
theorem momentSequenceOfOrder_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (w : Ω → Fin d → ℝ) (k : ℕ) :
    momentSequenceOfOrder μ w k = (sortedMomentExponents d k).map (noiseMoment μ w) :=
  by rfl

end MomentPolynomials

/-! ### 6. Non-vacuity and boundary-degeneracy witnesses -/

section Witnesses

/-- Non-vacuity witness on a 2D circular uncertain obstacle `p(x, y, w, t) = x ^ 2 + y ^ 2 - w ^ 2`
with symmetric two-point noise `w(ω) ∈ {3 / 10, 4 / 10}` under
`TauCeti.Probability.rademacherMeasure`: at `x = (1, 0)` and risk threshold `Δ = 1 / 10`, `x`
belongs to `innerRiskContour` and hence to `riskContour`. -/
theorem nonvacuous_innerRiskContour_circularObstacle :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : ℝ → Fin 1 → ℝ := fun ω _ ↦ (7 + ω) / 20
    let p : ObstaclePoly 2 1 :=
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2
    let x : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    x ∈ innerRiskContour μ w p (1 / 10) 0 ∧
      x ∈ riskContour μ w p (1 / 10) 0 := by
  intro μ w p x
  have hval : ∀ ω : ℝ, negObstacleRV p w x 0 ω = ((7 + ω) / 20) ^ 2 - 1 := by
    intro ω
    simp [p, x, w]
  have hmean : (∫ ω, negObstacleRV p w x 0 ω ∂μ) = -(7 : ℝ) / 8 := by
    simp_rw [hval]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hsq : (∫ ω, negObstacleRV p w x 0 ω ^ 2 ∂μ) = (15337 : ℝ) / 20000 := by
    simp_rw [hval]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hmem : x ∈ innerRiskContour μ w p (1 / 10) 0 := by
    rw [mem_innerRiskContour_iff, hmean, hsq]
    norm_num
  have hp : ∀ y : EuclideanSpace ℝ (Fin 2),
      MemLp (fun ω ↦ evalObstaclePoly p y (w ω) 0) 2 μ := by
    intro y
    refine memLp_evalObstaclePoly_of_moments μ w p y 0 fun β _ ↦ ?_
    have hprod : (fun ω ↦ ∏ j : Fin 1, w ω j ^ β j) =
        fun ω ↦ ((7 + ω) / 20) ^ β 0 := by
      ext ω
      simp [w]
    rw [hprod]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  exact ⟨hmem, innerRiskContour_subset_riskContour hp hmem⟩

/-- Boundary-degeneracy sharpness witness: for `p₀(x, y, w, t) = x ^ 2 + y ^ 2`, at `x = 0` we
have `negObstacleRV p₀ w 0 t = 0`, so `E[g] = 0` and `E[g ^ 2] = 0`, excluding `0` from
`innerRiskContour μ w p₀ (1 / 10) t` while the collision probability is `1`. -/
theorem boundary_degeneracy_not_mem_innerRiskContour (t : ℝ) :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : ℝ → Fin 1 → ℝ := fun ω _ ↦ ω
    let p₀ : MvPolynomial (Fin 2 ⊕ Fin 1 ⊕ Unit) ℝ :=
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ innerRiskContour μ w p₀ (1 / 10) t ∧
      μ.real {ω | (0 : EuclideanSpace ℝ (Fin 2)) ∈ obstacleSet p₀ (w ω) t} = 1 := by
  intro μ w p₀
  have heval : ∀ ω : ℝ, evalObstaclePoly p₀ 0 (w ω) t = 0 := by
    intro ω
    simp [p₀]
  have hnot : (0 : EuclideanSpace ℝ (Fin 2)) ∉ innerRiskContour μ w p₀ (1 / 10) t := by
    simp [mem_innerRiskContour_iff, heval]
  have hprob : μ.real {ω | (0 : EuclideanSpace ℝ (Fin 2)) ∈ obstacleSet p₀ (w ω) t} = 1 := by
    have huniv : {ω | (0 : EuclideanSpace ℝ (Fin 2)) ∈ obstacleSet p₀ (w ω) t} = Set.univ := by
      ext ω
      simp [heval]
    rw [huniv, probReal_univ]
  exact ⟨hnot, hprob⟩

end Witnesses

end Papers.arxiv_2303_01631
