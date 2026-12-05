module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Rychener, Daniel Kuhn, Tobias Sutter,
   "End-to-End Learning for Stochastic Optimization: A Bayesian Perspective", arXiv:2306.04174,
   https://arxiv.org/abs/2306.04174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_04174.Defs

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# End-to-End Learning for Stochastic Optimization: Gradient Projection Phenomenon

Formalization of the gradient projection phenomenon for Euclidean unit-ball projection layers
from Section 4.4 and Figure 4 of Rychener, Kuhn, and Sutter, *End-to-End Learning for Stochastic
Optimization: A Bayesian Perspective* (`arXiv:2306.04174`), proved under standard Lean axioms on
the canonical Euclidean carrier `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `gradProjTarget`, `gradProjLoss`, `gradProjLossGrad`, `unitBallProj`, `gradProjDecisionMap`:
  target $(0, 1/2)$, quadratic loss, Euclidean unit-ball projection prescriptor, and composite
  decision map.
* `isMinOn_unitBallProj`, `eq_unitBallProj_of_isMinOn`, `lipschitz_unitBallProj`,
  `not_differentiableAt_unitBallProj_of_norm_eq_one`: exact variational optimality, uniqueness,
  $1$-Lipschitz nonexpansiveness, and boundary non-differentiability of `unitBallProj`.
* `gradProj_const_optimal_static`, `gradProjObjective`,
  `parametricExpectedLoss_eq_gradProjObjective`, `gradProjObjective_eq_zero_iff`,
  `gradProjObjective_of_one_lt_norm`: static optimality of the constant target policy,
  identification of $\varphi(w)$, unique global minimum, and exterior formula
  $\varphi(w) = 5/4 - w_2 / \|w\|_2$.
* `gradProjExteriorGrad`, `hasGradientAt_gradProjObjective_of_one_lt_norm`,
  `inner_gradProjExteriorGrad_self`, `inner_gradient_gradProjObjective_self`,
  `inner_gradient_gradProjObjective_sub_proj`: exterior gradient and exact radial perpendicularity
  to $w$ and to $w - p(w)$.
* `gradProjIterate`, `gradProjIterate_norm_mono_of_one_lt`,
  `gradProjIterate_notMem_closedBall_of_one_lt`, `alg1Iterate_eq_gradProjIterate_of_one_lt`,
  `isLocalMin_gradProjObjective_ray`, `gradProjObjective_south_ray_stationary`: exterior trapping,
  boundary-sphere predictions, coincidence with Algorithm 1, the ray $\{(0, t) : t > 1\}$ of
  strictly suboptimal spurious local minima, and the stationary south anti-ray
  $\{(0, -t) : t > 1\}$.
* `gradProjIterate_exterior_converges`, `gradProjIterate_exterior_converges_invSqrt`: exterior
  iterate convergence to $\{(0, t) : t > 1\}$ with unit-ball predictions converging to $(0, 1)$
  away from the south anti-ray, instantiated on $\eta_k = \frac{1}{4 \sqrt{k + 1}}$.
* `hasGradientAt_gradProjObjective_of_norm_lt_one`, `gradProjIterate_interior_converges`,
  `alg1Iterate_eq_gradProjIterate_of_norm_lt_one`, `gradProjIterate_interior_converges_invSqrt`:
  interior feasibility invariance, iterate-prediction coincidence, and global convergence to
  $(0, 1/2)$, instantiated on $\eta_k = \frac{1}{4 \sqrt{k + 1}}$.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2306.04174`).
* Section 3.2(B) & Proposition 3.1 —
  `unitBallProj_mem_closedBall`, `lipschitz_unitBallProj`.
* Section 4.4, problem instance & prescriptor —
  `gradProjTarget`, `gradProjLoss`, `unitBallProj`, `isMinOn_unitBallProj`,
  `eq_unitBallProj_of_isMinOn`, `not_differentiableAt_unitBallProj_of_norm_eq_one`,
  `gradProj_const_optimal_static`, `parametricExpectedLoss_eq_gradProjObjective`.
* Section 4.4 exterior perpendicularity & Algorithm 1 trapping —
  `hasGradientAt_gradProjObjective_of_one_lt_norm`, `inner_gradProjExteriorGrad_self`,
  `inner_gradient_gradProjObjective_sub_proj`, `gradProjIterate_norm_mono_of_one_lt`,
  `gradProjIterate_notMem_closedBall_of_one_lt`, `alg1Iterate_eq_gradProjIterate_of_one_lt`.
* Figure 4 spurious local minima ray, unstable south anti-ray,
  exterior convergence, & interior convergence —
  `isLocalMin_gradProjObjective_ray`, `gradProjObjective_south_ray_stationary`,
  `gradProjIterate_exterior_converges`, `gradProjIterate_exterior_converges_invSqrt`,
  `hasGradientAt_gradProjObjective_of_norm_lt_one`, `gradProjIterate_interior_converges`,
  `alg1Iterate_eq_gradProjIterate_of_norm_lt_one`, `gradProjIterate_interior_converges_invSqrt`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_04174

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Problem instance and Euclidean unit-ball projection prescriptor -/

section UnitBallProjection

/-- Target vector $(0, 1/2) \in \mathbb{R}^2$ in the Euclidean gradient-projection example. -/
def gradProjTarget : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, (1 / 2 : ℝ)]

/-- Unapplied definitional equation for `gradProjTarget`. -/
theorem gradProjTarget_def : gradProjTarget = WithLp.toLp 2 ![0, (1 / 2 : ℝ)] := by rfl

/-- First coordinate of `gradProjTarget`. -/
@[simp]
theorem gradProjTarget_ofLp_zero : gradProjTarget.ofLp 0 = 0 := by rfl

/-- Second coordinate of `gradProjTarget`. -/
@[simp]
theorem gradProjTarget_ofLp_one : gradProjTarget.ofLp 1 = 1 / 2 := by rfl

/-- Inner product of `gradProjTarget` with any point in $\mathbb{R}^2$. -/
theorem inner_gradProjTarget (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradProjTarget, w⟫_ℝ = (1 / 2 : ℝ) * w.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [gradProjTarget_def, mul_comm]

/-- Euclidean norm of `gradProjTarget`. -/
theorem norm_gradProjTarget : ‖gradProjTarget‖ = 1 / 2 := by
  have hsq : ‖gradProjTarget‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [gradProjTarget_def]
  nlinarith [norm_nonneg gradProjTarget]

/-- The target $(0, 1/2)$ lies in the closed unit ball $\mathcal{A} = \{a : \|a\|_2 \le 1\}$. -/
theorem gradProjTarget_mem_closedBall :
    gradProjTarget ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_gradProjTarget]; norm_num

/-- Squared Euclidean loss $\ell(y, a) = \|y - a\|_2^2$ on $\mathbb{R}^2$. -/
def gradProjLoss (y a : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖y - a‖ ^ 2

/-- Unapplied definitional equation for `gradProjLoss`. -/
theorem gradProjLoss_def : gradProjLoss = fun y a ↦ ‖y - a‖ ^ 2 := by rfl

/-- Pointwise evaluation of `gradProjLoss`. -/
@[simp]
theorem gradProjLoss_apply (y a : EuclideanSpace ℝ (Fin 2)) :
    gradProjLoss y a = ‖y - a‖ ^ 2 := by rfl

/-- Gradient $\nabla_a \|y - a\|_2^2 = 2(a - y)$ of `gradProjLoss` in the decision variable. -/
def gradProjLossGrad (y a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • (a - y)

/-- Unapplied definitional equation for `gradProjLossGrad`. -/
theorem gradProjLossGrad_def : gradProjLossGrad = fun y a ↦ (2 : ℝ) • (a - y) := by rfl

/-- Pointwise evaluation of `gradProjLossGrad`. -/
@[simp]
theorem gradProjLossGrad_apply (y a : EuclideanSpace ℝ (Fin 2)) :
    gradProjLossGrad y a = (2 : ℝ) • (a - y) := by rfl

/-- `gradProjLossGrad y a` is the Hilbert-space gradient of `gradProjLoss y` at `a`. -/
theorem hasGradientAt_gradProjLoss (y a : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun a' ↦ gradProjLoss y a') (gradProjLossGrad y a) a := by
  have hfun : (fun a' ↦ gradProjLoss y a') = (fun a' ↦ ‖a' - y‖ ^ 2) := by
    ext a'; rw [gradProjLoss_apply, norm_sub_rev]
  rw [hfun, Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hclm : (2 : ℕ) • innerSL ℝ (a - y) = innerSL ℝ (gradProjLossGrad y a) := by
    ext v; simp [gradProjLossGrad_apply, two_smul]
  exact hclm ▸ TauCeti.hasFDerivAt_norm_sq_sub y a

/-- Euclidean projection onto the closed unit ball $\mathcal{A} = \{a \in \mathbb{R}^2 :
\|a\|_2 \le 1\}$. -/
def unitBallProj (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ‖r‖ ≤ 1 then r else (‖r‖⁻¹) • r

/-- Unapplied definitional equation for `unitBallProj`. -/
theorem unitBallProj_def : unitBallProj = fun r ↦ if ‖r‖ ≤ 1 then r else (‖r‖⁻¹) • r := by rfl

/-- `unitBallProj` coincides with the canonical closed-ball projection centered at the origin. -/
theorem unitBallProj_eq_projClosedBall (r : EuclideanSpace ℝ (Fin 2)) :
    unitBallProj r = TauCeti.projClosedBall 0 1 r := by
  rw [unitBallProj_def, TauCeti.projClosedBall_def]; simp [one_div]

/-- Inside the closed unit ball, `unitBallProj` acts as the identity. -/
theorem unitBallProj_of_norm_le_one {r : EuclideanSpace ℝ (Fin 2)} (hr : ‖r‖ ≤ 1) :
    unitBallProj r = r := by
  rw [unitBallProj_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Outside the closed unit ball, `unitBallProj` radially normalizes to unit norm. -/
theorem unitBallProj_of_one_lt_norm {r : EuclideanSpace ℝ (Fin 2)} (hr : 1 < ‖r‖) :
    unitBallProj r = (‖r‖⁻¹) • r := by
  rw [unitBallProj_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h)

/-- Every exterior point is projected onto the unit sphere. -/
theorem norm_unitBallProj_eq_one_of_one_lt {r : EuclideanSpace ℝ (Fin 2)} (hr : 1 < ‖r‖) :
    ‖unitBallProj r‖ = 1 := by
  rw [unitBallProj_of_one_lt_norm hr, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (zero_lt_one.trans hr), inv_mul_cancel₀ (zero_lt_one.trans hr).ne']

/-- The projection prescriptor always outputs a feasible point in the closed unit ball. -/
theorem unitBallProj_mem_closedBall (r : EuclideanSpace ℝ (Fin 2)) :
    unitBallProj r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [unitBallProj_eq_projClosedBall]
  exact TauCeti.mem_closedBall_projClosedBall zero_le_one r

/-- Exact variational optimality: `unitBallProj r` minimizes $a \mapsto \|a - r\|_2$ over the
closed unit ball. -/
theorem isMinOn_unitBallProj (r : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (fun a ↦ ‖a - r‖) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (unitBallProj r) := by
  intro a ha
  have hsq := TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le 0 1 r ha
  rw [← unitBallProj_eq_projClosedBall] at hsq
  have hle : ‖unitBallProj r - r‖ ^ 2 ≤ ‖a - r‖ ^ 2 := by
    rw [norm_sub_rev (unitBallProj r) r, norm_sub_rev a r]
    nlinarith [sq_nonneg ‖unitBallProj r - a‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Uniqueness of the metric projection onto the closed unit ball. -/
theorem eq_unitBallProj_of_isMinOn {r a : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hmin : IsMinOn (fun a' ↦ ‖a' - r‖) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) a) :
    a = unitBallProj r := by
  have hle : ‖a - r‖ ≤ ‖unitBallProj r - r‖ := hmin (unitBallProj_mem_closedBall r)
  have hsq := TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le 0 1 r ha
  rw [← unitBallProj_eq_projClosedBall] at hsq
  have hsq' : ‖r - a‖ ^ 2 ≤ ‖r - unitBallProj r‖ ^ 2 := by
    rw [norm_sub_rev r a, norm_sub_rev r (unitBallProj r)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have hnorm : ‖unitBallProj r - a‖ = 0 := by nlinarith [norm_nonneg (unitBallProj r - a)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- Nonexpansiveness ($1$-Lipschitz continuity) of the Euclidean unit-ball projection. -/
theorem lipschitz_unitBallProj (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖unitBallProj r₁ - unitBallProj r₂‖ ≤ 1 * ‖r₁ - r₂‖ := by
  rw [one_mul, unitBallProj_eq_projClosedBall, unitBallProj_eq_projClosedBall]
  exact TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 zero_le_one r₁ r₂

/-- The unit-ball projection `unitBallProj` is nowhere differentiable on the unit sphere
$\{w \in \mathbb{R}^2 : \|w\|_2 = 1\}$. -/
theorem not_differentiableAt_unitBallProj_of_norm_eq_one {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ‖w‖ = 1) : ¬ DifferentiableAt ℝ unitBallProj w := by
  intro hdiff
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 + t) • w
  have hγ : HasDerivAt γ w 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id' (0 : ℝ))
    simpa [γ] using h1.smul_const w
  have hcomp : HasDerivAt (unitBallProj ∘ γ) (fderiv ℝ unitBallProj w w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hdiff.hasFDerivAt hγ (by simp [γ])
  have hleft : HasDerivWithinAt (unitBallProj ∘ γ) w (Iic (0 : ℝ)) 0 := by
    have hev : (unitBallProj ∘ γ) =ᶠ[𝓝[Iic (0 : ℝ)] 0] γ := by
      have hgt : ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0, (-1 : ℝ) < t :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      have hle : ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0, t ≤ 0 := self_mem_nhdsWithin
      filter_upwards [hgt, hle] with t ht1 ht2
      have hnorm : ‖(1 + t) • w‖ ≤ 1 := by
        rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      exact unitBallProj_of_norm_le_one hnorm
    have h0 : (unitBallProj ∘ γ) 0 = γ 0 := by
      simp [γ, unitBallProj_of_norm_le_one hw.le]
    exact hγ.hasDerivWithinAt.congr_of_eventuallyEq hev h0
  have hright : HasDerivWithinAt (unitBallProj ∘ γ) 0 (Ici (0 : ℝ)) 0 := by
    have heq : ∀ t ∈ Ici (0 : ℝ), (unitBallProj ∘ γ) t = w := by
      intro t ht
      have ht0 : 0 ≤ t := ht
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · simp [γ, unitBallProj_of_norm_le_one hw.le]
      · have hnorm : 1 < ‖(1 + t) • w‖ := by
          rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith)]
          linarith
        dsimp only [Function.comp_apply, γ]
        rw [unitBallProj_of_one_lt_norm hnorm, norm_smul, hw, mul_one,
          Real.norm_of_nonneg (by linarith), smul_smul,
          inv_mul_cancel₀ (by linarith : 1 + t ≠ 0), one_smul]
    exact (hasDerivWithinAt_const (x := (0 : ℝ)) (s := Ici (0 : ℝ)) (c := w)).congr
      heq (heq 0 le_rfl)
  have hvw : fderiv ℝ unitBallProj w w = w :=
    UniqueDiffWithinAt.eq_deriv (Iic (0 : ℝ)) (uniqueDiffWithinAt_Iic 0)
      hcomp.hasDerivWithinAt hleft
  have hv0 : fderiv ℝ unitBallProj w w = 0 :=
    UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0)
      hcomp.hasDerivWithinAt hright
  have hw0 : w = 0 := hvw.symm.trans hv0
  rw [hw0, norm_zero] at hw
  norm_num at hw

end UnitBallProjection

/-! ### Static optimality and parametric expected loss -/

section Objective

/-- Composite parametric decision map $m_w(x) = p(x w)$ combining linear feature extraction
$f_w(x) = x w$ with the Euclidean unit-ball projection prescriptor. -/
def gradProjDecisionMap (w : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  unitBallProj (x • w)

/-- Unapplied definitional equation for `gradProjDecisionMap`. -/
theorem gradProjDecisionMap_def :
    gradProjDecisionMap = fun w x ↦ unitBallProj (x • w) := by rfl

/-- Pointwise evaluation of `gradProjDecisionMap`. -/
@[simp]
theorem gradProjDecisionMap_apply (w : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    gradProjDecisionMap w x = unitBallProj (x • w) := by rfl

/-- The constant decision map $m(x) = (0, 1/2)$ is feasible, achieves zero static expected loss,
and minimizes `staticExpectedLoss` over all decision maps when $Y = (0, 1/2)$ almost surely. -/
theorem gradProj_const_optimal_static {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} {Y : Ω → EuclideanSpace ℝ (Fin 2)}
    (hY : Y =ᵐ[P] fun _ ↦ gradProjTarget) :
    (∀ x : ℝ,
        (fun _ : ℝ ↦ gradProjTarget) x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      staticExpectedLoss P X Y gradProjLoss (fun _ ↦ gradProjTarget) = 0 ∧
      ∀ m : ℝ → EuclideanSpace ℝ (Fin 2),
        staticExpectedLoss P X Y gradProjLoss (fun _ ↦ gradProjTarget) ≤
          staticExpectedLoss P X Y gradProjLoss m := by
  have hzero : staticExpectedLoss P X Y gradProjLoss (fun _ ↦ gradProjTarget) = 0 := by
    rw [staticExpectedLoss_apply]
    have hcongr : (fun ω ↦ gradProjLoss (Y ω) gradProjTarget) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hY] with ω hω; simp [hω]
    rw [integral_congr_ae hcongr, integral_zero]
  refine ⟨fun _ ↦ gradProjTarget_mem_closedBall, hzero, fun m ↦ ?_⟩
  rw [hzero, staticExpectedLoss_apply]
  exact integral_nonneg fun ω ↦ by rw [gradProjLoss_apply]; positivity

/-- Reduced expected-loss objective $\varphi(w) = \|(0, 1/2) - p(w)\|_2^2$. -/
def gradProjObjective (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖gradProjTarget - unitBallProj w‖ ^ 2

/-- Unapplied definitional equation for `gradProjObjective`. -/
theorem gradProjObjective_def :
    gradProjObjective = fun w ↦ ‖gradProjTarget - unitBallProj w‖ ^ 2 := by rfl

/-- Pointwise evaluation of `gradProjObjective`. -/
@[simp]
theorem gradProjObjective_apply (w : EuclideanSpace ℝ (Fin 2)) :
    gradProjObjective w = ‖gradProjTarget - unitBallProj w‖ ^ 2 := by rfl

/-- Under $X = 1$ and $Y = (0, 1/2)$ almost surely, the parametric expected loss equals
`gradProjObjective`. -/
theorem parametricExpectedLoss_eq_gradProjObjective {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Y : Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : X =ᵐ[P] fun _ ↦ (1 : ℝ)) (hY : Y =ᵐ[P] fun _ ↦ gradProjTarget)
    (w : EuclideanSpace ℝ (Fin 2)) :
    parametricExpectedLoss P X Y gradProjLoss gradProjDecisionMap w = gradProjObjective w := by
  rw [parametricExpectedLoss_apply]
  have hcongr : (fun ω ↦ gradProjLoss (Y ω) (gradProjDecisionMap w (X ω))) =ᵐ[P]
      fun _ ↦ gradProjObjective w := by
    filter_upwards [hX, hY] with ω hωX hωY; simp [hωX, hωY]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- Nonnegativity of `gradProjObjective`. -/
theorem gradProjObjective_nonneg (w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ gradProjObjective w := by
  rw [gradProjObjective_apply]; positivity

/-- Inside the closed unit ball, `gradProjObjective` reduces to $\|w - (0, 1/2)\|_2^2$. -/
theorem gradProjObjective_of_norm_le_one {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ 1) :
    gradProjObjective w = ‖w - gradProjTarget‖ ^ 2 := by
  rw [gradProjObjective_apply, unitBallProj_of_norm_le_one hw, norm_sub_rev]

/-- `gradProjTarget` is the unique global minimizer of `gradProjObjective` on $\mathbb{R}^2$. -/
theorem gradProjObjective_eq_zero_iff (w : EuclideanSpace ℝ (Fin 2)) :
    gradProjObjective w = 0 ↔ w = gradProjTarget := by
  constructor
  · intro h
    rw [gradProjObjective_apply] at h
    have hproj : unitBallProj w = gradProjTarget :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm
    have hle : ‖w‖ ≤ 1 := by
      by_contra hgt
      have h1 := norm_unitBallProj_eq_one_of_one_lt (lt_of_not_ge hgt)
      rw [hproj, norm_gradProjTarget] at h1; norm_num at h1
    rwa [unitBallProj_of_norm_le_one hle] at hproj
  · rintro rfl
    rw [gradProjObjective_of_norm_le_one (by rw [norm_gradProjTarget]; norm_num), sub_self,
      norm_zero, zero_pow two_ne_zero]

/-- Outside the closed unit ball, $\varphi(w) = 5/4 - w_2 / \|w\|_2$. -/
theorem gradProjObjective_of_one_lt_norm {w : EuclideanSpace ℝ (Fin 2)} (hw : 1 < ‖w‖) :
    gradProjObjective w = 5 / 4 - w.ofLp 1 / ‖w‖ := by
  rw [gradProjObjective_apply, norm_sub_sq_real, norm_gradProjTarget,
    norm_unitBallProj_eq_one_of_one_lt hw, unitBallProj_of_one_lt_norm hw,
    inner_smul_right, inner_gradProjTarget]
  ring

end Objective

/-! ### Exterior orthogonality, iterate trapping, and spurious local minima -/

section ExteriorDynamics

/-- Explicit gradient formula for `gradProjObjective` on the exterior $\{w : \|w\|_2 > 1\}$. -/
def gradProjExteriorGrad (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 / ‖w‖) • ((⟪gradProjTarget, (‖w‖⁻¹) • w⟫_ℝ) • ((‖w‖⁻¹) • w) - gradProjTarget)

/-- Unapplied definitional equation for `gradProjExteriorGrad`. -/
theorem gradProjExteriorGrad_def :
    gradProjExteriorGrad = fun w ↦
      (2 / ‖w‖) • ((⟪gradProjTarget, (‖w‖⁻¹) • w⟫_ℝ) • ((‖w‖⁻¹) • w) - gradProjTarget) := by rfl

/-- Pointwise evaluation of `gradProjExteriorGrad`. -/
@[simp]
theorem gradProjExteriorGrad_apply (w : EuclideanSpace ℝ (Fin 2)) :
    gradProjExteriorGrad w =
      (2 / ‖w‖) • ((⟪gradProjTarget, (‖w‖⁻¹) • w⟫_ℝ) • ((‖w‖⁻¹) • w) - gradProjTarget) := by rfl

/-- Differentiability and exact gradient of `gradProjObjective` at every exterior point. -/
theorem hasGradientAt_gradProjObjective_of_one_lt_norm {w : EuclideanSpace ℝ (Fin 2)}
    (hw : 1 < ‖w‖) :
    HasGradientAt gradProjObjective (gradProjExteriorGrad w) w := by
  have hpos : 0 < ‖w‖ := zero_lt_one.trans hw
  have heq : gradProjObjective =ᶠ[𝓝 w]
      fun u : EuclideanSpace ℝ (Fin 2) ↦ (5 / 4 : ℝ) - (2 * ⟪gradProjTarget, u⟫_ℝ) * ‖u‖⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
    rw [gradProjObjective_of_one_lt_norm hu, inner_gradProjTarget, div_eq_mul_inv]; ring
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have hnum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ 2 * ⟪gradProjTarget, u⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ gradProjTarget) w := by
    simpa [smul_apply] using (innerSL ℝ gradProjTarget).hasFDerivAt.const_mul (2 : ℝ)
  have hinv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖⁻¹)
      ((-(‖w‖ ^ 2)⁻¹) • (‖w‖⁻¹ • innerSL ℝ w)) w :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt w
      (TauCeti.hasFDerivAt_norm_of_ne (norm_pos_iff.mp hpos))
  have hsub := (hasFDerivAt_const (5 / 4 : ℝ) w).sub (hnum.mul hinv)
  convert hsub using 1
  ext v
  simp [gradProjExteriorGrad_apply, inner_smul_right]
  field_simp [hpos.ne']
  ring

/-- Value of `gradient gradProjObjective` at every exterior point. -/
theorem gradient_gradProjObjective_of_one_lt_norm {w : EuclideanSpace ℝ (Fin 2)} (hw : 1 < ‖w‖) :
    gradient gradProjObjective w = gradProjExteriorGrad w :=
  (hasGradientAt_gradProjObjective_of_one_lt_norm hw).gradient

/-- Radial perpendicularity: the exterior gradient is orthogonal to $w$ for every $w \neq 0$. -/
theorem inner_gradProjExteriorGrad_self {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ⟪gradProjExteriorGrad w, w⟫_ℝ = 0 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [gradProjExteriorGrad_apply, inner_smul_left, inner_sub_left, inner_smul_left,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  field_simp [hpos.ne']
  ring

/-- At every exterior point, `gradient gradProjObjective w` is orthogonal to $w$. -/
theorem inner_gradient_gradProjObjective_self {w : EuclideanSpace ℝ (Fin 2)} (hw : 1 < ‖w‖) :
    ⟪gradient gradProjObjective w, w⟫_ℝ = 0 := by
  rw [gradient_gradProjObjective_of_one_lt_norm hw]
  exact inner_gradProjExteriorGrad_self (norm_pos_iff.mp (zero_lt_one.trans hw))

/-- At every exterior point, `gradient gradProjObjective w` is orthogonal to $w - p(w)$, the
shortest path from $w$ to the closed unit ball. -/
theorem inner_gradient_gradProjObjective_sub_proj {w : EuclideanSpace ℝ (Fin 2)} (hw : 1 < ‖w‖) :
    ⟪gradient gradProjObjective w, w - unitBallProj w⟫_ℝ = 0 := by
  have hsub : w - unitBallProj w = (1 - ‖w‖⁻¹) • w := by
    rw [unitBallProj_of_one_lt_norm hw, sub_smul, one_smul]
  rw [hsub, inner_smul_right, inner_gradient_gradProjObjective_self hw, mul_zero]

/-- Deterministic gradient-descent iterate sequence $w_{k+1} = w_k - \eta_k \nabla \varphi(w_k)$
for the gradient-projection objective. -/
def gradProjIterate (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => w₀
  | k + 1 => gradProjIterate η w₀ k - η k • gradient gradProjObjective (gradProjIterate η w₀ k)

/-- Initial iterate of `gradProjIterate`. -/
@[simp]
theorem gradProjIterate_zero (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    gradProjIterate η w₀ 0 = w₀ := by rfl

/-- Step recursion of `gradProjIterate`. -/
@[simp]
theorem gradProjIterate_succ (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    gradProjIterate η w₀ (k + 1) =
      gradProjIterate η w₀ k - η k • gradient gradProjObjective (gradProjIterate η w₀ k) := by rfl

private theorem gradProjIterate_norm_step_and_gt_one (η : ℕ → ℝ)
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : 1 < ‖w₀‖) :
    ∀ k : ℕ, ‖w₀‖ ≤ ‖gradProjIterate η w₀ k‖ ∧
      ‖gradProjIterate η w₀ k‖ ≤ ‖gradProjIterate η w₀ (k + 1)‖ := by
  have hstep : ∀ w : EuclideanSpace ℝ (Fin 2), 1 < ‖w‖ →
      ∀ s : ℝ, ‖w‖ ≤ ‖w - s • gradient gradProjObjective w‖ := by
    intro w hw s
    have horth : ⟪w, s • gradient gradProjObjective w⟫_ℝ = 0 := by
      rw [inner_smul_right, real_inner_comm, inner_gradient_gradProjObjective_self hw, mul_zero]
    have hsq : ‖w - s • gradient gradProjObjective w‖ ^ 2 =
        ‖w‖ ^ 2 + ‖s • gradient gradProjObjective w‖ ^ 2 := by
      rw [norm_sub_sq_real, horth]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖s • gradient gradProjObjective w‖])
  intro k
  induction k with
  | zero => exact ⟨le_rfl, hstep w₀ hw₀ (η 0)⟩
  | succ k ih => exact ⟨ih.1.trans ih.2, hstep _ (hw₀.trans_le (ih.1.trans ih.2)) (η (k + 1))⟩

/-- Exterior trapping norm monotonicity: starting outside the closed unit ball, every gradient
descent iterate has norm at least `‖w₀‖` for any step-size sequence. -/
theorem gradProjIterate_norm_mono_of_one_lt (η : ℕ → ℝ) {w₀ : EuclideanSpace ℝ (Fin 2)}
    (hw₀ : 1 < ‖w₀‖) (k : ℕ) :
    ‖w₀‖ ≤ ‖gradProjIterate η w₀ k‖ :=
  (gradProjIterate_norm_step_and_gt_one η hw₀ k).1

/-- Exterior trapping and boundary predictions: starting outside the closed unit ball, all
iterates remain outside $\mathcal{A}$ and projected predictions remain on the unit sphere. -/
theorem gradProjIterate_notMem_closedBall_of_one_lt (η : ℕ → ℝ) {w₀ : EuclideanSpace ℝ (Fin 2)}
    (hw₀ : 1 < ‖w₀‖) (k : ℕ) :
    gradProjIterate η w₀ k ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      ‖unitBallProj (gradProjIterate η w₀ k)‖ = 1 := by
  have hgt : 1 < ‖gradProjIterate η w₀ k‖ :=
    hw₀.trans_le (gradProjIterate_norm_mono_of_one_lt η hw₀ k)
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact not_le.mpr hgt,
    norm_unitBallProj_eq_one_of_one_lt hgt⟩

private theorem differentiableAt_unitBallProj_of_one_lt_norm {w : EuclideanSpace ℝ (Fin 2)}
    (hw : 1 < ‖w‖) : DifferentiableAt ℝ unitBallProj w := by
  have hpos : 0 < ‖w‖ := zero_lt_one.trans hw
  have heq : unitBallProj =ᶠ[𝓝 w] fun u : EuclideanSpace ℝ (Fin 2) ↦ (‖u‖⁻¹) • u := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
    exact unitBallProj_of_one_lt_norm hu
  have hinv : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖⁻¹) w :=
    (TauCeti.hasFDerivAt_norm_of_ne (norm_pos_iff.mp hpos)).differentiableAt.inv hpos.ne'
  exact (hinv.smul differentiableAt_id).congr_of_eventuallyEq heq

private theorem compGrad_eq_gradient_gradProjObjective {w : EuclideanSpace ℝ (Fin 2)}
    (hdiff : DifferentiableAt ℝ unitBallProj w) :
    compGrad gradProjLossGrad gradProjDecisionMap
      (fun w' x ↦ fderiv ℝ (fun u ↦ gradProjDecisionMap u x) w') w 1 gradProjTarget =
      gradient gradProjObjective w := by
  have hdec : (fun u ↦ gradProjDecisionMap u 1) = unitBallProj := by
    ext u; simp [gradProjDecisionMap_apply]
  have hfd : HasFDerivAt (fun u ↦ gradProjDecisionMap u 1)
      (fderiv ℝ (fun u ↦ gradProjDecisionMap u 1) w) w := by
    rw [hdec]; exact hdiff.hasFDerivAt
  have hloss := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_gradProjLoss gradProjTarget (gradProjDecisionMap w 1))
  have hfun : gradProjObjective =
      fun u ↦ gradProjLoss gradProjTarget (gradProjDecisionMap u 1) := by
    ext u; simp [gradProjObjective_apply, gradProjLoss_apply, gradProjDecisionMap_apply]
  have hcomp : HasFDerivAt gradProjObjective
      ((innerSL ℝ (gradProjLossGrad gradProjTarget (gradProjDecisionMap w 1))).comp
        (fderiv ℝ (fun u ↦ gradProjDecisionMap u 1) w)) w := by
    rw [hfun]; exact hloss.comp w hfd
  have hclm : innerSL ℝ (compGrad gradProjLossGrad gradProjDecisionMap
      (fun w' x ↦ fderiv ℝ (fun u ↦ gradProjDecisionMap u x) w') w 1 gradProjTarget) =
      (innerSL ℝ (gradProjLossGrad gradProjTarget (gradProjDecisionMap w 1))).comp
        (fderiv ℝ (fun u ↦ gradProjDecisionMap u 1) w) := by
    ext v; simp [compGrad_apply, ContinuousLinearMap.adjoint_inner_left]
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hclm ▸ hcomp)).gradient.symm

/-- In the exterior regime, the stochastic gradient recursion `alg1Iterate` on constant samples
$X_k = 1$, $Y_k = (0, 1/2)$ coincides identically with `gradProjIterate`. -/
theorem alg1Iterate_eq_gradProjIterate_of_one_lt {Ω : Type*} (η : ℕ → ℝ)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 2)} {X : ℕ → Ω → ℝ}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω}
    (hw₀ : 1 < ‖w₀ ω‖) (hX : ∀ k, X k ω = 1) (hY : ∀ k, Y k ω = gradProjTarget) (k : ℕ) :
    alg1Iterate gradProjLossGrad gradProjDecisionMap
      (fun w' x ↦ fderiv ℝ (fun u ↦ gradProjDecisionMap u x) w') η w₀ X Y k ω =
      gradProjIterate η (w₀ ω) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgt : 1 < ‖gradProjIterate η (w₀ ω) k‖ :=
      hw₀.trans_le (gradProjIterate_norm_mono_of_one_lt η hw₀ k)
    simp only [alg1Iterate_succ, alg1Grad_apply, ih, hX k, hY k, gradProjIterate_succ]
    rw [compGrad_eq_gradient_gradProjObjective (differentiableAt_unitBallProj_of_one_lt_norm hgt)]

/-- Ray of strictly suboptimal spurious local minima: every exterior point $(0, t)$ with $t > 1$
lies outside $\mathcal{A}$, has zero gradient, is a local minimizer of `gradProjObjective`, and
incurs objective value $1/4 > 0 = \varphi(0, 1/2)$. -/
theorem isLocalMin_gradProjObjective_ray {t : ℝ} (ht : 1 < t) :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t]
    w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      gradient gradProjObjective w = 0 ∧
      IsLocalMin gradProjObjective w ∧
      gradProjObjective w = 1 / 4 ∧
      gradProjObjective gradProjTarget < gradProjObjective w := by
  intro w
  have htpos : 0 < t := zero_lt_one.trans ht
  have hnorm : ‖w‖ = t := by
    have hsq : ‖w‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w]
    nlinarith [norm_nonneg w]
  have hgt : 1 < ‖w‖ := hnorm.symm ▸ ht
  have hw1 : w.ofLp 1 = t := rfl
  have hval : gradProjObjective w = 1 / 4 := by
    rw [gradProjObjective_of_one_lt_norm hgt, hnorm, hw1, div_self htpos.ne']; norm_num
  have hgrad : gradient gradProjObjective w = 0 := by
    rw [gradient_gradProjObjective_of_one_lt_norm hgt, gradProjExteriorGrad_apply, hnorm,
      inner_smul_right, inner_gradProjTarget, hw1]
    have hsub : (t⁻¹ * ((1 / 2 : ℝ) * t)) • (t⁻¹ • w) - gradProjTarget = 0 := by
      ext i; fin_cases i
      · simp [w, gradProjTarget_def]
      · simp [w, gradProjTarget_def]
        field_simp [htpos.ne']; ring
    rw [hsub, smul_zero]
  have hloc : IsLocalMin gradProjObjective w := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with u hu
    rw [hval, gradProjObjective_of_one_lt_norm hu]
    have hcoord : u.ofLp 1 ≤ ‖u‖ :=
      (le_abs_self _).trans (Real.norm_eq_abs (u.ofLp 1) ▸ PiLp.norm_apply_le u 1)
    linarith [(div_le_one (zero_lt_one.trans hu)).mpr hcoord]
  refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact not_le.mpr hgt,
    hgrad, hloc, hval, ?_⟩
  rw [(gradProjObjective_eq_zero_iff gradProjTarget).mpr rfl, hval]; norm_num

/-- Unstable stationary south anti-ray: every exterior point $(0, -t)$ with $t > 1$ satisfies
$\|w\|_2 > 1$, $\nabla \varphi(w) = 0$, $\varphi(w) = 9/4$, and stays fixed under
`gradProjIterate` for every step-size sequence. -/
theorem gradProjObjective_south_ray_stationary {t : ℝ} (ht : 1 < t) :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -t]
    1 < ‖w‖ ∧
      gradient gradProjObjective w = 0 ∧
      gradProjObjective w = 9 / 4 ∧
      ∀ η k, gradProjIterate η w k = w := by
  intro w
  have htpos : 0 < t := zero_lt_one.trans ht
  have hnorm : ‖w‖ = t := by
    have hsq : ‖w‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w]
    nlinarith [norm_nonneg w]
  have hgt : 1 < ‖w‖ := hnorm.symm ▸ ht
  have hw1 : w.ofLp 1 = -t := rfl
  have hval : gradProjObjective w = 9 / 4 := by
    rw [gradProjObjective_of_one_lt_norm hgt, hnorm, hw1, neg_div, div_self htpos.ne']
    norm_num
  have hgrad : gradient gradProjObjective w = 0 := by
    rw [gradient_gradProjObjective_of_one_lt_norm hgt, gradProjExteriorGrad_apply, hnorm,
      inner_smul_right, inner_gradProjTarget, hw1]
    have hsub : (t⁻¹ * ((1 / 2 : ℝ) * -t)) • (t⁻¹ • w) - gradProjTarget = 0 := by
      ext i; fin_cases i
      · simp [w, gradProjTarget_def]
      · simp [w, gradProjTarget_def]
        field_simp [htpos.ne']; ring
    rw [hsub, smul_zero]
  refine ⟨hgt, hgrad, hval, fun η k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [gradProjIterate_succ, ih, hgrad, smul_zero, sub_zero]

private theorem norm_sq_eq_coords (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem gradProjExteriorGrad_ofLp_zero {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    (gradProjExteriorGrad w).ofLp 0 = w.ofLp 0 * w.ofLp 1 / ‖w‖ ^ 3 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [gradProjExteriorGrad_apply, inner_smul_right, inner_gradProjTarget]
  simp
  field_simp [hpos.ne']

private theorem gradProjExteriorGrad_ofLp_one {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    (gradProjExteriorGrad w).ofLp 1 = -(w.ofLp 0 ^ 2) / ‖w‖ ^ 3 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := norm_sq_eq_coords w
  rw [gradProjExteriorGrad_apply, inner_smul_right, inner_gradProjTarget]
  simp
  field_simp [hpos.ne']
  nlinarith [hsq]

private theorem norm_sq_gradProjExteriorGrad {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ‖gradProjExteriorGrad w‖ ^ 2 = w.ofLp 0 ^ 2 / ‖w‖ ^ 4 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := norm_sq_eq_coords w
  rw [norm_sq_eq_coords, gradProjExteriorGrad_ofLp_zero hw, gradProjExteriorGrad_ofLp_one hw]
  field_simp [hpos.ne']
  nlinarith [hsq]

private theorem gradProjIterate_exterior_step_coords (η : ℕ → ℝ)
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : 1 < ‖w₀‖) (k : ℕ) :
    let w := gradProjIterate η w₀
    (w (k + 1)).ofLp 0 = (1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3) * (w k).ofLp 0 ∧
      (w (k + 1)).ofLp 1 = (w k).ofLp 1 + η k * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 3 ∧
      ‖w (k + 1)‖ ^ 2 - ‖w k‖ ^ 2 = η k ^ 2 * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 4 := by
  intro w
  have hgt : 1 < ‖w k‖ := hw₀.trans_le (gradProjIterate_norm_mono_of_one_lt η hw₀ k)
  have hne : w k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hgt)
  have h0 : (w (k + 1)).ofLp 0 = (1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3) * (w k).ofLp 0 := by
    change (gradProjIterate η w₀ (k + 1)).ofLp 0 = _
    rw [gradProjIterate_succ, gradient_gradProjObjective_of_one_lt_norm hgt]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [gradProjExteriorGrad_ofLp_zero hne]
    ring
  have h1 : (w (k + 1)).ofLp 1 = (w k).ofLp 1 + η k * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 3 := by
    change (gradProjIterate η w₀ (k + 1)).ofLp 1 = _
    rw [gradProjIterate_succ, gradient_gradProjObjective_of_one_lt_norm hgt]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [gradProjExteriorGrad_ofLp_one hne]
    ring
  have horth : ⟪w k, η k • gradProjExteriorGrad (w k)⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm, inner_gradProjExteriorGrad_self hne, mul_zero]
  have hnorm : ‖w (k + 1)‖ ^ 2 - ‖w k‖ ^ 2 = η k ^ 2 * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 4 := by
    change ‖gradProjIterate η w₀ (k + 1)‖ ^ 2 - ‖w k‖ ^ 2 = _
    rw [gradProjIterate_succ, gradient_gradProjObjective_of_one_lt_norm hgt, norm_sub_sq_real,
      horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_gradProjExteriorGrad hne]
    ring
  exact ⟨h0, h1, hnorm⟩

private theorem gradProjIterate_exterior_uniform_bound {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2) {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : 1 < ‖w₀‖) :
    ∀ k : ℕ, ‖gradProjIterate η w₀ k‖ ≤ ‖w₀‖ ^ 2 + |w₀.ofLp 1| + 2 := by
  let w := gradProjIterate η w₀
  have hstep : ∀ k : ℕ,
      ‖w (k + 1)‖ ^ 2 - ‖w k‖ ^ 2 ≤ (1 / 2 : ℝ) * ((w (k + 1)).ofLp 1 - (w k).ofLp 1) := by
    intro k
    have hgt : 1 < ‖w k‖ := hw₀.trans_le (gradProjIterate_norm_mono_of_one_lt η hw₀ k)
    have hpos : 0 < ‖w k‖ := zero_lt_one.trans hgt
    obtain ⟨_, h1, hnorm⟩ := gradProjIterate_exterior_step_coords η hw₀ k
    rw [hnorm, h1]
    have hdiff : (1 / 2 : ℝ) * ((w k).ofLp 1 + η k * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 3 - (w k).ofLp 1) -
        η k ^ 2 * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 4 =
        (η k * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 4) * ((1 / 2 : ℝ) * ‖w k‖ - η k) := by
      field_simp [hpos.ne']; ring
    have hfac : 0 ≤ (1 / 2 : ℝ) * ‖w k‖ - η k := by linarith [(hη k).2]
    have hnonneg : 0 ≤ (η k * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 4) * ((1 / 2 : ℝ) * ‖w k‖ - η k) :=
      mul_nonneg (div_nonneg (mul_nonneg (hη k).1.le (sq_nonneg _)) (by positivity)) hfac
    linarith
  have htel : ∀ k : ℕ, ‖w k‖ ^ 2 - ‖w₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ((w k).ofLp 1 - w₀.ofLp 1) := by
    intro k
    induction k with
    | zero => simp [w]
    | succ k ih => linarith [hstep k]
  intro k
  have hcoord : (w k).ofLp 1 ≤ ‖w k‖ := by
    have hsq := norm_sq_eq_coords (w k)
    nlinarith [sq_nonneg ((w k).ofLp 0), norm_nonneg (w k)]
  have habs : -w₀.ofLp 1 ≤ |w₀.ofLp 1| := neg_le_abs _
  have hquad : ‖w k‖ ^ 2 ≤ ‖w₀‖ ^ 2 + (1 / 2 : ℝ) * (‖w k‖ + |w₀.ofLp 1|) := by
    linarith [htel k]
  by_contra hlt
  push Not at hlt
  nlinarith [sq_nonneg ‖w₀‖, abs_nonneg (w₀.ofLp 1), norm_nonneg (w k)]

private theorem gradProjIterate_exterior_exists_pos_coord_one {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2) (hdiv : ¬ Summable η)
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : 1 < ‖w₀‖) (hx0 : w₀.ofLp 0 ≠ 0) :
    ∃ k₀ : ℕ, 0 < (gradProjIterate η w₀ k₀).ofLp 1 := by
  let w := gradProjIterate η w₀
  let R : ℝ := ‖w₀‖ ^ 2 + |w₀.ofLp 1| + 2
  have hRpos : 0 < R := by positivity
  have hR : ∀ k, ‖w k‖ ≤ R := gradProjIterate_exterior_uniform_bound hη hw₀
  by_contra hle
  push Not at hle
  have habs : ∀ k : ℕ, |w₀.ofLp 0| ≤ |(w k).ofLp 0| := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hgt : 1 < ‖w k‖ := hw₀.trans_le (gradProjIterate_norm_mono_of_one_lt η hw₀ k)
      have h0 := (gradProjIterate_exterior_step_coords η hw₀ k).1
      have hnonpos : η k * (w k).ofLp 1 / ‖w k‖ ^ 3 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hη k).1.le (hle k))
          (by positivity)
      have hfac : 1 ≤ 1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3 := by linarith
      have habs_fac :
          |1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3| = 1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3 :=
        abs_of_nonneg (by linarith)
      change |w₀.ofLp 0| ≤ |(gradProjIterate η w₀ (k + 1)).ofLp 0|
      rw [h0, abs_mul, habs_fac]
      exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) hfac)
  have hstep1 : ∀ k : ℕ,
      (w₀.ofLp 0 ^ 2 / R ^ 3) * η k ≤ (w (k + 1)).ofLp 1 - (w k).ofLp 1 := by
    intro k
    have hgt : 1 < ‖w k‖ := hw₀.trans_le (gradProjIterate_norm_mono_of_one_lt η hw₀ k)
    have hpos : 0 < ‖w k‖ := zero_lt_one.trans hgt
    have h1 : (w (k + 1)).ofLp 1 = (w k).ofLp 1 + η k * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 3 :=
      (gradProjIterate_exterior_step_coords η hw₀ k).2.1
    have hxsq : w₀.ofLp 0 ^ 2 ≤ (w k).ofLp 0 ^ 2 := sq_le_sq.mpr (habs k)
    have hpow : ‖w k‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hpos.le (hR k) 3
    have hdiv_le : w₀.ofLp 0 ^ 2 / R ^ 3 ≤ (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 3 :=
      div_le_div₀ (sq_nonneg _) hxsq (by positivity) hpow
    calc (w₀.ofLp 0 ^ 2 / R ^ 3) * η k
        ≤ ((w k).ofLp 0 ^ 2 / ‖w k‖ ^ 3) * η k := mul_le_mul_of_nonneg_right hdiv_le (hη k).1.le
      _ = (w k).ofLp 1 + η k * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 3 - (w k).ofLp 1 := by ring
      _ = (w (k + 1)).ofLp 1 - (w k).ofLp 1 := by rw [h1]
  have hsum_le : ∀ k : ℕ,
      (w₀.ofLp 0 ^ 2 / R ^ 3) * ∑ j ∈ Finset.range k, η j ≤ (w k).ofLp 1 - w₀.ofLp 1 := by
    intro k
    induction k with
    | zero => simp [w]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep1 k]
  have hcpos : 0 < w₀.ofLp 0 ^ 2 / R ^ 3 := div_pos (sq_pos_iff.mpr hx0) (pow_pos hRpos 3)
  have hsum_top : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, η j) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hη k).1.le).mp hdiv
  obtain ⟨k, hk⟩ := ((hsum_top.const_mul_atTop hcpos).eventually_gt_atTop (-w₀.ofLp 1)).exists
  linarith [hsum_le k, hle k]

private theorem gradProjIterate_exterior_coord_zero_tendsto {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2) (hdiv : ¬ Summable η)
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : 1 < ‖w₀‖) (hx0 : w₀.ofLp 0 ≠ 0) :
    ∃ k₀ : ℕ, (∀ k, k₀ ≤ k → 0 < (gradProjIterate η w₀ k).ofLp 1) ∧
      Tendsto (fun k ↦ (gradProjIterate η w₀ k).ofLp 0) atTop (𝓝 0) := by
  let w := gradProjIterate η w₀
  let R : ℝ := ‖w₀‖ ^ 2 + |w₀.ofLp 1| + 2
  have hRpos : 0 < R := by positivity
  have hR : ∀ k, ‖w k‖ ≤ R := gradProjIterate_exterior_uniform_bound hη hw₀
  obtain ⟨k₀, hk₀⟩ := gradProjIterate_exterior_exists_pos_coord_one hη hdiv hw₀ hx0
  have hmono1 : Monotone (fun k ↦ (w k).ofLp 1) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hgt : 1 < ‖w k‖ := hw₀.trans_le (gradProjIterate_norm_mono_of_one_lt η hw₀ k)
    have hpos : 0 < ‖w k‖ := zero_lt_one.trans hgt
    have h1 := (gradProjIterate_exterior_step_coords η hw₀ k).2.1
    have hnonneg : 0 ≤ η k * (w k).ofLp 0 ^ 2 / ‖w k‖ ^ 3 :=
      div_nonneg (mul_nonneg (hη k).1.le (sq_nonneg _)) (by positivity)
    linarith
  have hpos1 : ∀ k, k₀ ≤ k → 0 < (w k).ofLp 1 := fun k hk ↦ hk₀.trans_le (hmono1 hk)
  let α : ℝ := (w k₀).ofLp 1 / R ^ 3
  have hα : 0 < α := div_pos hk₀ (pow_pos hRpos 3)
  have hstep_abs : ∀ m : ℕ,
      |(w (m + 1 + k₀)).ofLp 0| ≤
        Real.exp (-(α * η (m + k₀))) * |(w (m + k₀)).ofLp 0| := by
    intro m
    let k := m + k₀
    have hgt : 1 < ‖w k‖ := hw₀.trans_le (gradProjIterate_norm_mono_of_one_lt η hw₀ k)
    have hpos : 0 < ‖w k‖ := zero_lt_one.trans hgt
    have hk_ge : k₀ ≤ k := Nat.le_add_left k₀ m
    have hyk : 0 < (w k).ofLp 1 := hpos1 k hk_ge
    have hyk_le : (w k).ofLp 1 ≤ ‖w k‖ := by
      have hsq := norm_sq_eq_coords (w k)
      nlinarith [sq_nonneg ((w k).ofLp 0), norm_nonneg (w k)]
    have hθ_upper : η k * (w k).ofLp 1 / ‖w k‖ ^ 3 ≤ 1 / 2 := by
      have hdiv_le : (w k).ofLp 1 / ‖w k‖ ^ 3 ≤ 1 := by
        rw [div_le_one (pow_pos hpos 3)]
        have hsq_ge : 1 ≤ ‖w k‖ ^ 2 := by nlinarith
        have hpow : ‖w k‖ ≤ ‖w k‖ ^ 3 := by nlinarith [hsq_ge, hpos]
        exact hyk_le.trans hpow
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (hη k).1.le
      rw [mul_one, ← mul_div_assoc] at hmul
      exact hmul.trans (hη k).2
    have hθ_lower : α * η k ≤ η k * (w k).ofLp 1 / ‖w k‖ ^ 3 := by
      have hdiv_le : (w k₀).ofLp 1 / R ^ 3 ≤ (w k).ofLp 1 / ‖w k‖ ^ 3 :=
        div_le_div₀ hyk.le (hmono1 hk_ge) (pow_pos hpos 3)
          (pow_le_pow_left₀ hpos.le (hR k) 3)
      calc α * η k
          = ((w k₀).ofLp 1 / R ^ 3) * η k := rfl
        _ ≤ ((w k).ofLp 1 / ‖w k‖ ^ 3) * η k := mul_le_mul_of_nonneg_right hdiv_le (hη k).1.le
        _ = η k * (w k).ofLp 1 / ‖w k‖ ^ 3 := by ring
    have h0 : (w (k + 1)).ofLp 0 = (1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3) * (w k).ofLp 0 :=
      (gradProjIterate_exterior_step_coords η hw₀ k).1
    have hfac_nonneg : 0 ≤ 1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3 := by linarith
    have hexp_bound : 1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3 ≤ Real.exp (-(α * η k)) :=
      (by linarith : 1 - η k * (w k).ofLp 1 / ‖w k‖ ^ 3 ≤ -(α * η k) + 1).trans
        (Real.add_one_le_exp (-(α * η k)))
    have hmul_eq : m + 1 + k₀ = k + 1 := by omega
    rw [hmul_eq, h0, abs_mul, abs_of_nonneg hfac_nonneg]
    exact mul_le_mul_of_nonneg_right hexp_bound (abs_nonneg _)
  have hdecay : ∀ m : ℕ,
      |(w (m + k₀)).ofLp 0| ≤
        Real.exp (-α * ∑ j ∈ Finset.range m, η (j + k₀)) * |(w k₀).ofLp 0| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc |(w (m + 1 + k₀)).ofLp 0|
          ≤ Real.exp (-(α * η (m + k₀))) * |(w (m + k₀)).ofLp 0| := hstep_abs m
        _ ≤ Real.exp (-(α * η (m + k₀))) *
              (Real.exp (-α * ∑ j ∈ Finset.range m, η (j + k₀)) * |(w k₀).ofLp 0|) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (-α * ∑ j ∈ Finset.range (m + 1), η (j + k₀)) * |(w k₀).ofLp 0| := by
            rw [Finset.sum_range_succ, ← mul_assoc, ← Real.exp_add]
            congr 2; ring
  have hdiv_shift : ¬ Summable (fun j : ℕ ↦ η (j + k₀)) :=
    (summable_nat_add_iff k₀).not.mpr hdiv
  have hsum_top : Tendsto (fun m ↦ ∑ j ∈ Finset.range m, η (j + k₀)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ (hη (j + k₀)).1.le).mp hdiv_shift
  have hexp_zero :
      Tendsto (fun m ↦ Real.exp (-α * ∑ j ∈ Finset.range m, η (j + k₀)) * |(w k₀).ofLp 0|)
        atTop (𝓝 0) := by
    have hbot : Tendsto (fun m ↦ -α * ∑ j ∈ Finset.range m, η (j + k₀)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) hsum_top
    simpa [zero_mul] using (Real.tendsto_exp_atBot.comp hbot).mul_const |(w k₀).ofLp 0|
  have habs_shift : Tendsto (fun m ↦ |(w (m + k₀)).ofLp 0|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hdecay hexp_zero
  have habs_zero : Tendsto (fun k ↦ |(w k).ofLp 0|) atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat k₀).mp habs_shift
  have hzero : Tendsto (fun k ↦ (w k).ofLp 0) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [sub_zero, Real.norm_eq_abs] using habs_zero
  exact ⟨k₀, hpos1, hzero⟩

/-- Exterior convergence to the spurious north ray: starting outside the closed unit ball away
from the south anti-ray (so either $w_{0,1} \neq 0$ or $w_{0,2} > 0$) with non-summable step
sizes $\eta_k \in (0, 1/2]$, the iterates `gradProjIterate η w₀` converge to $(0, t)$ for some
$t \ge \|w_0\|_2 > 1$, and their projected predictions converge to $(0, 1)$. -/
theorem gradProjIterate_exterior_converges {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2) (hdiv : ¬ Summable η)
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : 1 < ‖w₀‖)
    (hinit : w₀.ofLp 0 ≠ 0 ∨ 0 < w₀.ofLp 1) :
    ∃ t : ℝ, ‖w₀‖ ≤ t ∧
      Tendsto (gradProjIterate η w₀) atTop (𝓝 (WithLp.toLp 2 ![0, t])) ∧
      Tendsto (fun k ↦ unitBallProj (gradProjIterate η w₀ k)) atTop
        (𝓝 (WithLp.toLp 2 ![0, 1])) := by
  let w := gradProjIterate η w₀
  have hproj_limit : ∀ {t : ℝ}, 1 < t →
      Tendsto w atTop (𝓝 (WithLp.toLp 2 ![0, t])) →
      Tendsto (fun k ↦ unitBallProj (w k)) atTop (𝓝 (WithLp.toLp 2 ![0, 1])) := by
    intro t ht hw_lim
    have htpos : 0 < t := zero_lt_one.trans ht
    have hcont : Continuous unitBallProj := by
      rw [show unitBallProj = TauCeti.projClosedBall 0 1 from funext unitBallProj_eq_projClosedBall]
      exact TauCeti.continuous_projClosedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one
    have hproj_val : unitBallProj (WithLp.toLp 2 ![0, t]) = WithLp.toLp 2 ![0, 1] := by
      have hnorm : ‖(WithLp.toLp 2 ![0, t] : EuclideanSpace ℝ (Fin 2))‖ = t := by
        have hsq : ‖(WithLp.toLp 2 ![0, t] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = t ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![0, t] : EuclideanSpace ℝ (Fin 2))]
      rw [unitBallProj_of_one_lt_norm (hnorm.symm ▸ ht), hnorm]
      ext i; fin_cases i
      · simp
      · simp [inv_mul_cancel₀ htpos.ne']
    exact hproj_val ▸ hcont.continuousAt.tendsto.comp hw_lim
  by_cases hx0 : w₀.ofLp 0 = 0
  · have hy0 : 0 < w₀.ofLp 1 := hinit.resolve_left (not_not.mpr hx0)
    have hnorm : ‖w₀‖ = w₀.ofLp 1 := by
      have hsq : ‖w₀‖ ^ 2 = w₀.ofLp 1 ^ 2 := by
        rw [norm_sq_eq_coords, hx0]; ring
      nlinarith [norm_nonneg w₀]
    have hgrad : gradient gradProjObjective w₀ = 0 := by
      have hne : w₀ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw₀)
      rw [gradient_gradProjObjective_of_one_lt_norm hw₀]
      ext i; fin_cases i
      · dsimp; rw [gradProjExteriorGrad_ofLp_zero hne, hx0]; simp
      · dsimp; rw [gradProjExteriorGrad_ofLp_one hne, hx0]; simp
    have hconst : ∀ k, w k = w₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change gradProjIterate η w₀ k = w₀ at ih
        rw [show w (k + 1) = gradProjIterate η w₀ (k + 1) from rfl,
          gradProjIterate_succ, ih, hgrad, smul_zero, sub_zero]
    have hw₀_eq : w₀ = WithLp.toLp 2 ![0, ‖w₀‖] := by
      ext i; fin_cases i <;> simp [hx0, hnorm]
    have hw_const : w = fun _ ↦ WithLp.toLp 2 ![0, ‖w₀‖] :=
      funext fun k ↦ (hconst k).trans hw₀_eq
    have hw_lim : Tendsto w atTop (𝓝 (WithLp.toLp 2 ![0, ‖w₀‖])) := by
      rw [hw_const]; exact tendsto_const_nhds
    exact ⟨‖w₀‖, le_rfl, hw_lim, hproj_limit hw₀ hw_lim⟩
  · have hmono_norm : Monotone (fun k ↦ ‖w k‖) :=
      monotone_nat_of_le_succ fun k ↦ (gradProjIterate_norm_step_and_gt_one η hw₀ k).2
    have hbdd : BddAbove (Set.range (fun k ↦ ‖w k‖)) :=
      ⟨‖w₀‖ ^ 2 + |w₀.ofLp 1| + 2, by
        rintro _ ⟨k, rfl⟩
        exact gradProjIterate_exterior_uniform_bound hη hw₀ k⟩
    let t : ℝ := ⨆ k, ‖w k‖
    have ht_ge : ‖w₀‖ ≤ t := le_ciSup hbdd 0
    have ht_gt : 1 < t := hw₀.trans_le ht_ge
    have ht_lim : Tendsto (fun k ↦ ‖w k‖) atTop (𝓝 t) := tendsto_atTop_ciSup hmono_norm hbdd
    obtain ⟨k₀, hpos1, hx_lim⟩ :=
      gradProjIterate_exterior_coord_zero_tendsto hη hdiv hw₀ hx0
    have hy_sqrt_lim :
        Tendsto (fun k ↦ Real.sqrt (‖w k‖ ^ 2 - (w k).ofLp 0 ^ 2)) atTop (𝓝 t) := by
      have hsq_lim : Tendsto (fun k ↦ ‖w k‖ ^ 2 - (w k).ofLp 0 ^ 2) atTop (𝓝 (t ^ 2 - 0 ^ 2)) :=
        (ht_lim.pow 2).sub (hx_lim.pow 2)
      have hsqrt_t : Real.sqrt (t ^ 2 - 0 ^ 2) = t := by
        simpa [sub_zero] using Real.sqrt_sq (zero_le_one.trans ht_gt.le)
      exact hsqrt_t ▸ hsq_lim.sqrt
    have hev_eq : (fun k ↦ Real.sqrt (‖w k‖ ^ 2 - (w k).ofLp 0 ^ 2)) =ᶠ[atTop]
        (fun k ↦ (w k).ofLp 1) := by
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have hsq : (w k).ofLp 1 ^ 2 = ‖w k‖ ^ 2 - (w k).ofLp 0 ^ 2 := by
        linarith [norm_sq_eq_coords (w k)]
      rw [← hsq, Real.sqrt_sq (hpos1 k hk).le]
    have hy_lim : Tendsto (fun k ↦ (w k).ofLp 1) atTop (𝓝 t) := hy_sqrt_lim.congr' hev_eq
    have hpi_lim : Tendsto (fun k (i : Fin 2) ↦ (w k).ofLp i) atTop (𝓝 ![0, t]) := by
      rw [tendsto_pi_nhds]
      intro i; fin_cases i
      · simpa using hx_lim
      · simpa using hy_lim
    have hw_lim : Tendsto w atTop (𝓝 (WithLp.toLp 2 ![0, t])) :=
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hpi_lim
    exact ⟨t, ht_ge, hw_lim, hproj_limit ht_gt hw_lim⟩

private theorem invSqrtStep_bounds :
    let η : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) / Real.sqrt ((k : ℝ) + 1)
    (∀ k, 0 < η k ∧ η k ≤ 1 / 2) ∧ ¬ Summable η := by
  intro η
  have hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2 := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hk1)
    refine ⟨div_pos (by norm_num) (zero_lt_one.trans_le hsq), ?_⟩
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4) zero_lt_one hsq
    linarith
  have hdiv : ¬ Summable η := by
    intro hsum
    have hle : ∀ k : ℕ, (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) ≤ η k := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hk1)
      have hsq_le : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
        nlinarith [Real.sq_sqrt (zero_le_one.trans hk1)]
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4) hsq_pos hsq_le
      simpa [η, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hharm_scaled : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1))) :=
      hsum.of_nonneg_of_le (fun k ↦ by positivity) hle
    have hharm_shift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      simpa [← mul_assoc] using hharm_scaled.mul_left (4 : ℝ)
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm_shift)
  exact ⟨hη, hdiv⟩

/-- Explicit exterior convergence instantiation for the inverse-square-root step-size schedule
$\eta_k = \frac{1}{4 \sqrt{k + 1}}$. -/
theorem gradProjIterate_exterior_converges_invSqrt {w₀ : EuclideanSpace ℝ (Fin 2)}
    (hw₀ : 1 < ‖w₀‖) (hinit : w₀.ofLp 0 ≠ 0 ∨ 0 < w₀.ofLp 1) :
    let η : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) / Real.sqrt ((k : ℝ) + 1)
    ∃ t : ℝ, ‖w₀‖ ≤ t ∧
      Tendsto (gradProjIterate η w₀) atTop (𝓝 (WithLp.toLp 2 ![0, t])) ∧
      Tendsto (fun k ↦ unitBallProj (gradProjIterate η w₀ k)) atTop
        (𝓝 (WithLp.toLp 2 ![0, 1])) :=
  gradProjIterate_exterior_converges invSqrtStep_bounds.1 invSqrtStep_bounds.2 hw₀ hinit

end ExteriorDynamics

/-! ### Interior feasibility and convergence to the global minimum -/

section InteriorDynamics

/-- Differentiability and exact gradient of `gradProjObjective` at every interior point. -/
theorem hasGradientAt_gradProjObjective_of_norm_lt_one {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ‖w‖ < 1) :
    HasGradientAt gradProjObjective ((2 : ℝ) • (w - gradProjTarget)) w := by
  have heq : gradProjObjective =ᶠ[𝓝 w] fun u ↦ gradProjLoss gradProjTarget u := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with u hu
    rw [gradProjObjective_of_norm_le_one hu.le, gradProjLoss_apply, norm_sub_rev]
  have hloss := hasGradientAt_gradProjLoss gradProjTarget w
  rw [gradProjLossGrad_apply] at hloss
  exact hloss.congr_of_eventuallyEq heq

/-- Value of `gradient gradProjObjective` at every interior point of the unit ball. -/
theorem gradient_gradProjObjective_of_norm_lt_one {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < 1) :
    gradient gradProjObjective w = (2 : ℝ) • (w - gradProjTarget) :=
  (hasGradientAt_gradProjObjective_of_norm_lt_one hw).gradient

private theorem gradProjIterate_interior_step_and_norm {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2) {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : ‖w₀‖ < 1) :
    ∀ k : ℕ, ‖gradProjIterate η w₀ k‖ < 1 ∧
      ‖gradProjIterate η w₀ k - gradProjTarget‖ =
        (∏ j ∈ Finset.range k, (1 - 2 * η j)) * ‖w₀ - gradProjTarget‖ := by
  intro k
  induction k with
  | zero => simp [hw₀]
  | succ k ih =>
    have hstep : gradProjIterate η w₀ (k + 1) - gradProjTarget =
        (1 - 2 * η k) • (gradProjIterate η w₀ k - gradProjTarget) := by
      rw [gradProjIterate_succ, gradient_gradProjObjective_of_norm_lt_one ih.1, smul_smul,
        mul_comm (η k) 2, sub_smul, one_smul]
      abel
    have hcomb : gradProjIterate η w₀ (k + 1) =
        (1 - 2 * η k) • gradProjIterate η w₀ k + (2 * η k) • gradProjTarget := by
      have := congrArg (· + gradProjTarget) hstep
      simp only [sub_add_cancel] at this
      rw [this, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    have hpos : 0 < η k := (hη k).1
    have hle : η k ≤ 1 / 2 := (hη k).2
    have h1 : 0 ≤ 1 - 2 * η k := by linarith
    have hnorm_lt : ‖gradProjIterate η w₀ (k + 1)‖ < 1 := by
      calc ‖gradProjIterate η w₀ (k + 1)‖
          = ‖(1 - 2 * η k) • gradProjIterate η w₀ k + (2 * η k) • gradProjTarget‖ := by rw [hcomb]
        _ ≤ ‖(1 - 2 * η k) • gradProjIterate η w₀ k‖ + ‖(2 * η k) • gradProjTarget‖ :=
            norm_add_le _ _
        _ = (1 - 2 * η k) * ‖gradProjIterate η w₀ k‖ + (2 * η k) * (1 / 2) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1,
              Real.norm_of_nonneg (by linarith : 0 ≤ 2 * η k), norm_gradProjTarget]
        _ < (1 - 2 * η k) * 1 + (2 * η k) * 1 := by nlinarith [ih.1]
        _ = 1 := by ring
    refine ⟨hnorm_lt, ?_⟩
    rw [hstep, norm_smul, Real.norm_of_nonneg h1, ih.2, Finset.prod_range_succ]; ring

/-- Interior feasibility invariance and convergence to the global minimum: for any interior
starting point $\|w_0\|_2 < 1$ and non-summable step sizes $\eta_k \in (0, 1/2]$, every iterate
stays strictly inside $\mathcal{A}$, predictions equal iterates, and $w_k \to (0, 1/2)$. -/
theorem gradProjIterate_interior_converges {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2) (hdiv : ¬ Summable η)
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : ‖w₀‖ < 1) :
    (∀ k, ‖gradProjIterate η w₀ k‖ < 1) ∧
      (∀ k, gradProjIterate η w₀ k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ k, unitBallProj (gradProjIterate η w₀ k) = gradProjIterate η w₀ k) ∧
      Tendsto (gradProjIterate η w₀) atTop (𝓝 gradProjTarget) := by
  have hall := gradProjIterate_interior_step_and_norm hη hw₀
  refine ⟨fun k ↦ (hall k).1,
    fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact (hall k).1.le,
    fun k ↦ unitBallProj_of_norm_le_one (hall k).1.le, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum_top : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, η j) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hη k).1.le).mp hdiv
  have hexp_zero : Tendsto
      (fun k ↦ Real.exp (-2 * ∑ j ∈ Finset.range k, η j) * ‖w₀ - gradProjTarget‖)
      atTop (𝓝 0) := by
    have hbot : Tendsto (fun k ↦ -2 * ∑ j ∈ Finset.range k, η j) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) hsum_top
    simpa [zero_mul] using (Real.tendsto_exp_atBot.comp hbot).mul_const ‖w₀ - gradProjTarget‖
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hexp_zero
  rw [(hall k).2]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ∏ j ∈ Finset.range k, (1 - 2 * η j)
      ≤ ∏ j ∈ Finset.range k, Real.exp (-2 * η j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by linarith [(hη j).2])
          (fun j _ ↦ by linarith [Real.add_one_le_exp (-2 * η j)])
    _ = Real.exp (∑ j ∈ Finset.range k, -2 * η j) := (Real.exp_sum _ _).symm
    _ = Real.exp (-2 * ∑ j ∈ Finset.range k, η j) := by rw [Finset.mul_sum]

private theorem differentiableAt_unitBallProj_of_norm_lt_one {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ‖w‖ < 1) : DifferentiableAt ℝ unitBallProj w := by
  have heq : unitBallProj =ᶠ[𝓝 w] id := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with u hu
    exact unitBallProj_of_norm_le_one hu.le
  exact differentiableAt_id.congr_of_eventuallyEq heq

/-- In the interior regime, the stochastic gradient recursion `alg1Iterate` on constant samples
$X_k = 1$, $Y_k = (0, 1/2)$ coincides identically with `gradProjIterate`. -/
theorem alg1Iterate_eq_gradProjIterate_of_norm_lt_one {Ω : Type*} {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2)
    {w₀ : Ω → EuclideanSpace ℝ (Fin 2)} {X : ℕ → Ω → ℝ}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω}
    (hw₀ : ‖w₀ ω‖ < 1) (hX : ∀ k, X k ω = 1) (hY : ∀ k, Y k ω = gradProjTarget) (k : ℕ) :
    alg1Iterate gradProjLossGrad gradProjDecisionMap
      (fun w' x ↦ fderiv ℝ (fun u ↦ gradProjDecisionMap u x) w') η w₀ X Y k ω =
      gradProjIterate η (w₀ ω) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : ‖gradProjIterate η (w₀ ω) k‖ < 1 :=
      (gradProjIterate_interior_step_and_norm hη hw₀ k).1
    simp only [alg1Iterate_succ, alg1Grad_apply, ih, hX k, hY k, gradProjIterate_succ]
    rw [compGrad_eq_gradient_gradProjObjective (differentiableAt_unitBallProj_of_norm_lt_one hlt)]

/-- Explicit interior convergence instantiation for the inverse-square-root step-size schedule
$\eta_k = \frac{1}{4 \sqrt{k + 1}}$. -/
theorem gradProjIterate_interior_converges_invSqrt {w₀ : EuclideanSpace ℝ (Fin 2)}
    (hw₀ : ‖w₀‖ < 1) :
    let η : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) / Real.sqrt ((k : ℝ) + 1)
    (∀ k, ‖gradProjIterate η w₀ k‖ < 1) ∧
      (∀ k, gradProjIterate η w₀ k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ k, unitBallProj (gradProjIterate η w₀ k) = gradProjIterate η w₀ k) ∧
      Tendsto (gradProjIterate η w₀) atTop (𝓝 gradProjTarget) := by
  intro η
  have hη : ∀ k, 0 < η k ∧ η k ≤ 1 / 2 := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hk1)
    refine ⟨div_pos (by norm_num) (zero_lt_one.trans_le hsq), ?_⟩
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4) zero_lt_one hsq
    linarith
  have hdiv : ¬ Summable η := by
    intro hsum
    have hle : ∀ k : ℕ, (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) ≤ η k := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hk1)
      have hsq_le : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
        nlinarith [Real.sq_sqrt (zero_le_one.trans hk1)]
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4) hsq_pos hsq_le
      simpa [η, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hharm_scaled : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1))) :=
      hsum.of_nonneg_of_le (fun k ↦ by positivity) hle
    have hharm_shift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      simpa [← mul_assoc] using hharm_scaled.mul_left (4 : ℝ)
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm_shift)
  exact gradProjIterate_interior_converges hη hdiv hw₀

end InteriorDynamics

end Papers.arxiv_2306_04174
