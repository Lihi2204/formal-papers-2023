module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Yuxiao Chen, Heng Yang,
   Marco Pavone, "Verification and Synthesis of Robust Control Barrier Functions: Multilevel
   Polynomial Optimization and Semidefinite Relaxation", arXiv:2303.10081,
   https://arxiv.org/abs/2303.10081. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2303_10081.Reduction

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Uncertain Van der Pol Oscillator: Elliptical Robust CBF, Bounds, and Moments

Formalization of the uncertain controlled Van der Pol oscillator benchmark (`arXiv:2303.10081`,
Section 4.2 and Appendices C, D, and E.2):

1. **Uncertain Van der Pol dynamics and control set**: `uncertainVdpSystem`
   ($\dot{x} = (x_2, \frac{1}{2}(1 - x_2^2) x_2 - x_1)^\top + (0, x_1)^\top u +
   (0, 1)^\top \epsilon$), `isPolynomialDynamics_uncertainVdpSystem`, and
   `uncertainVdpControlConstraint` ($\mathbb{U} = \{u \in \mathbb{R} \mid u^2 \le u_{\max}^2\}$).
2. **Failure of circular CBF candidates**: `uncertainVdpCircularCBF`
   ($b(x, \theta) = \theta_0 - \|x\|^2$) and `uncertainVdp_circularCBF_verificationValue_nonpos`
   ($V(\theta) \le 0$ for all $\theta_0 \ge 0$, $u_{\max} > 0$, $M_\epsilon \ge 0$).
3. **Elliptical robust CBF and parameter space**: `ellipsoidMatrix` ($A(\theta)$),
   `ellipsoidalCBF` ($b(x, \theta) = 1 - x^\top A(\theta) x$), `ellipsoidalParamSet` ($\Theta$),
   positive definiteness (`posDef_ellipsoidMatrix_of_mem`), and compactness
   (`isCompact_ellipsoidalParamSet`, `isCompact_safeSet_ellipsoidalCBF`).
4. **Existence of a strictly positive elliptical robust CBF**: `witnessEllipsoidalParam`
   ($\theta_0 = (3/10, 1/4, 3/20) \in \Theta$) and `exists_strictly_positive_ellipsoidalCBF`
   ($V(\theta_0) > 0$, $V^\star > 0$, and `IsRobustCBF` at $u_{\max} = 5$, $M_\epsilon = 1/10$).
5. **Extremal ellipse determinants**: `min_ellipsoidDet_on_paramSet` (attained at
   $(\theta_{\mathrm{lb}}, \theta_{\mathrm{lb}}, \xi \theta_{\mathrm{lb}})$) and
   `max_ellipsoidDet_on_paramSet` (attained at $(\theta_{\mathrm{ub}}, \theta_{\mathrm{ub}}, 0)$).
6. **Explicit variable bounds and Archimedean ball certificate**: `uncertainVdp_ellipsoidal_bounds`
   for $(x, z, u^\star, \zeta^\star)$ on $b(x, \theta) = 0$ and uniform Archimedean bound
   `uncertainVdp_archimedean`.
7. **Exact three-dimensional parameter-space moments**: `uncertainVdp_ellipsoidal_moment` over
   $\Theta$ for all $(\beta_1, \beta_2, \beta_3) \in \mathbb{N}^3$.

## Main declarations

* `uncertainVdpSystem`, `isPolynomialDynamics_uncertainVdpSystem`,
  `uncertainVdpControlConstraint`.
* `uncertainVdpCircularCBF`, `uncertainVdpCircularCBF_maxMinBarrierRate`,
  `uncertainVdp_circularCBF_verificationValue_nonpos`.
* `ellipsoidMatrix`, `ellipsoidalCBF`, `ellipsoidalCBFPoly`, `ellipsoidalParamSet`,
  `ellipsoidDet`, `ellipsoidTrace`, `posDef_ellipsoidMatrix_of_mem`,
  `isCompact_ellipsoidalParamSet`, `isCompact_safeSet_ellipsoidalCBF`.
* `witnessEllipsoidalParam`, `ellipsoidalCBF_witness_maxMinBarrierRate_ge`,
  `exists_strictly_positive_ellipsoidalCBF`.
* `min_ellipsoidDet_on_paramSet`, `max_ellipsoidDet_on_paramSet`.
* `uncertainVdp_ellipsoidal_bounds`, `uncertainVdp_archimedean`.
* `uncertainVdp_ellipsoidal_moment`.

## Source correspondence

* `sections/experiments.tex`:
  `\label{eq:vdpodynamics}` (`uncertainVdpSystem`, `isPolynomialDynamics_uncertainVdpSystem`),
  `\label{prop:wrongvdpocbf}` (`uncertainVdp_circularCBF_verificationValue_nonpos`),
  `\label{eq:ellipsoidalcbf}` (`ellipsoidMatrix`, `ellipsoidalCBF`, `ellipsoidalCBFPoly`),
  `\label{eq:ellipsoidalparam}` (`ellipsoidalParamSet`, `posDef_ellipsoidMatrix_of_mem`,
  `exists_strictly_positive_ellipsoidalCBF`), smallest and largest ellipse extremal parameters
  (`min_ellipsoidDet_on_paramSet`, `max_ellipsoidDet_on_paramSet`).
* `sections/appendix.tex`:
  `\label{app:proofwrongvdpocbf}` (`uncertainVdpCircularCBF_maxMinBarrierRate`,
  `uncertainVdp_circularCBF_verificationValue_nonpos`),
  `\label{app:bound:y:uncertainvdp}` (`uncertainVdp_ellipsoidal_bounds`,
  `uncertainVdp_archimedean`), and
  `\label{sec:app:computemoments}` (`uncertainVdp_ellipsoidal_moment`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2303_10081

private lemma continuous_coord {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.ofLp x i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

private lemma continuous_coord_sq {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (WithLp.ofLp x i) ^ 2) :=
  (continuous_coord i).pow 2

private lemma continuous_sub_fn {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x - g x) := hf.sub hg

private lemma continuous_add_fn {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x + g x) := hf.add hg

private lemma continuous_mul_fn {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x * g x) := hf.mul hg

private lemma contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.ofLp x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma abs_neg_two_mul (a : ℝ) : |-2 * a| = 2 * |a| := by
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-! ## 1. Uncertain Van der Pol System and Control Set -/

/-- Uncertain controlled Van der Pol oscillator
$\dot{x} = (x_2, \frac{1}{2}(1 - x_2^2) x_2 - x_1)^\top + (0, x_1)^\top u +
(0, 1)^\top \epsilon$. -/
@[expose] noncomputable def uncertainVdpSystem : ControlAffineUncertainSystem 2 1 1 where
  drift x := WithLp.toLp 2 ![WithLp.ofLp x 1,
    (1 / 2 : ℝ) * (1 - (WithLp.ofLp x 1) ^ 2) * WithLp.ofLp x 1 - WithLp.ofLp x 0]
  controlMat x := !![0; WithLp.ofLp x 0]
  disturbMat _ := !![0; 1]

/-- Definitional unfolding of `uncertainVdpSystem`. -/
theorem uncertainVdpSystem_def :
    uncertainVdpSystem =
      { drift := fun x ↦ WithLp.toLp 2 ![WithLp.ofLp x 1,
          (1 / 2 : ℝ) * (1 - (WithLp.ofLp x 1) ^ 2) * WithLp.ofLp x 1 - WithLp.ofLp x 0],
        controlMat := fun x ↦ !![0; WithLp.ofLp x 0],
        disturbMat := fun _ ↦ !![0; 1] } := rfl

/-- Drift evaluation for `uncertainVdpSystem`. -/
@[simp, grind =]
theorem uncertainVdpSystem_drift_apply (x : EuclideanSpace ℝ (Fin 2)) :
    uncertainVdpSystem.drift x = WithLp.toLp 2 ![WithLp.ofLp x 1,
      (1 / 2 : ℝ) * (1 - (WithLp.ofLp x 1) ^ 2) * WithLp.ofLp x 1 - WithLp.ofLp x 0] := rfl

/-- Control matrix evaluation for `uncertainVdpSystem`. -/
@[simp, grind =]
theorem uncertainVdpSystem_controlMat_apply (x : EuclideanSpace ℝ (Fin 2)) :
    uncertainVdpSystem.controlMat x = !![0; WithLp.ofLp x 0] := rfl

/-- Disturbance matrix evaluation for `uncertainVdpSystem`. -/
@[simp, grind =]
theorem uncertainVdpSystem_disturbMat_apply (x : EuclideanSpace ℝ (Fin 2)) :
    uncertainVdpSystem.disturbMat x = !![0; 1] := rfl

/-- Polynomial drift vector field for `uncertainVdpSystem`. -/
noncomputable def uncertainVdpDriftPoly : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 1,
    MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X 1 ^ 2) * MvPolynomial.X 1 - MvPolynomial.X 0]

/-- Polynomial control matrix for `uncertainVdpSystem`. -/
noncomputable def uncertainVdpControlPoly : Fin 2 → Fin 1 → MvPolynomial (Fin 2) ℝ :=
  fun i _ ↦ ![0, MvPolynomial.X 0] i

/-- Polynomial disturbance matrix for `uncertainVdpSystem`. -/
noncomputable def uncertainVdpDisturbPoly : Fin 2 → Fin 1 → MvPolynomial (Fin 2) ℝ :=
  fun i _ ↦ ![0, 1] i

/-- Coordinatewise match between `uncertainVdpSystem.drift` and `uncertainVdpDriftPoly`. -/
theorem eval_uncertainVdpDriftPoly (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.ofLp (uncertainVdpSystem.drift x) i =
      MvPolynomial.eval (WithLp.ofLp x) (uncertainVdpDriftPoly i) := by
  fin_cases i <;> simp [uncertainVdpDriftPoly]

/-- Entrywise match between `uncertainVdpSystem.controlMat` and `uncertainVdpControlPoly`. -/
theorem eval_uncertainVdpControlPoly (i : Fin 2) (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    uncertainVdpSystem.controlMat x i j =
      MvPolynomial.eval (WithLp.ofLp x) (uncertainVdpControlPoly i j) := by
  fin_cases i <;> fin_cases j <;> simp [uncertainVdpControlPoly]

/-- Entrywise match between `uncertainVdpSystem.disturbMat` and `uncertainVdpDisturbPoly`. -/
theorem eval_uncertainVdpDisturbPoly (i : Fin 2) (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    uncertainVdpSystem.disturbMat x i j =
      MvPolynomial.eval (WithLp.ofLp x) (uncertainVdpDisturbPoly i j) := by
  fin_cases i <;> fin_cases j <;> simp [uncertainVdpDisturbPoly]

/-- `uncertainVdpSystem` has polynomial dynamics. -/
theorem isPolynomialDynamics_uncertainVdpSystem : IsPolynomialDynamics uncertainVdpSystem :=
  ⟨fun i ↦ ⟨uncertainVdpDriftPoly i, eval_uncertainVdpDriftPoly i⟩,
   fun i j ↦ ⟨uncertainVdpControlPoly i j, eval_uncertainVdpControlPoly i j⟩,
   fun i j ↦ ⟨uncertainVdpDisturbPoly i j, eval_uncertainVdpDisturbPoly i j⟩⟩

/-- Box control constraint $\mathbb{U} = \{u \in \mathbb{R} \mid u^2 - u_{\max}^2 \le 0\}$
for the Van der Pol system with $u_{\max} > 0$. -/
noncomputable def uncertainVdpControlConstraint (uMax : ℝ) (hu : 0 < uMax) :
    ConvexPolyControlConstraint 1 1 where
  conPoly _ := MvPolynomial.X 0 ^ 2 - MvPolynomial.C (uMax ^ 2)
  isCompact := by
    have hsub : {u : EuclideanSpace ℝ (Fin 1) |
        ∀ _ : Fin 1, MvPolynomial.eval (WithLp.ofLp u)
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (uMax ^ 2)) ≤ 0} ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 1)) uMax := by
      intro u hu_mem
      have hsq : (WithLp.ofLp u 0) ^ 2 ≤ uMax ^ 2 := by
        have h0 := hu_mem 0
        simp only [map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonpos] at h0
        exact h0
      rw [mem_closedBall, dist_zero_right,
        show ‖u‖ = |WithLp.ofLp u 0| by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs], abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    have hclosed : IsClosed {u : EuclideanSpace ℝ (Fin 1) |
        ∀ _ : Fin 1, MvPolynomial.eval (WithLp.ofLp u)
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (uMax ^ 2)) ≤ 0} := by
      have heq : {u : EuclideanSpace ℝ (Fin 1) |
          ∀ _ : Fin 1, MvPolynomial.eval (WithLp.ofLp u)
            (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (uMax ^ 2)) ≤ 0} =
          {u : EuclideanSpace ℝ (Fin 1) | (WithLp.ofLp u 0) ^ 2 - uMax ^ 2 ≤ 0} := by
        ext u; simp
      rw [heq]
      exact isClosed_Iic.preimage (continuous_sub_fn (continuous_coord_sq 0) continuous_const)
    exact (isCompact_closedBall 0 uMax).of_isClosed_subset hclosed hsub
  isConvex _ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hsq : 0 ≤ a * b * (WithLp.ofLp x 0 - WithLp.ofLp y 0) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (WithLp.ofLp x 0) ^ 2 + b * (WithLp.ofLp y 0) ^ 2 -
        (a * WithLp.ofLp x 0 + b * WithLp.ofLp y 0) ^ 2 =
        (a + b) * (a * (WithLp.ofLp x 0) ^ 2 + b * (WithLp.ofLp y 0) ^ 2) -
          (a * WithLp.ofLp x 0 + b * WithLp.ofLp y 0) ^ 2 := by rw [hab, one_mul]
    have halg : (a + b) * (a * (WithLp.ofLp x 0) ^ 2 + b * (WithLp.ofLp y 0) ^ 2) -
        (a * WithLp.ofLp x 0 + b * WithLp.ofLp y 0) ^ 2 =
        a * b * (WithLp.ofLp x 0 - WithLp.ofLp y 0) ^ 2 := by ring
    nlinarith
  exists_slater := ⟨0, fun _ ↦ by simp [sq_pos_of_pos hu]⟩

/-- Membership characterization for `(uncertainVdpControlConstraint uMax hu).controlSet`. -/
theorem mem_uncertainVdpControlConstraint_iff (uMax : ℝ) (hu : 0 < uMax)
    (u : EuclideanSpace ℝ (Fin 1)) :
    u ∈ (uncertainVdpControlConstraint uMax hu).controlSet ↔ (WithLp.ofLp u 0) ^ 2 ≤ uMax ^ 2 := by
  simp [ConvexPolyControlConstraint.mem_controlSet_iff, uncertainVdpControlConstraint]

private lemma sSup_mul_uncertainVdpControlSet {uMax : ℝ} (hu : 0 < uMax) (w : ℝ) :
    sSup ((fun u : EuclideanSpace ℝ (Fin 1) ↦ w * WithLp.ofLp u 0) ''
      (uncertainVdpControlConstraint uMax hu).controlSet) = uMax * |w| := by
  have hne := ((uncertainVdpControlConstraint uMax hu).nonempty_controlSet).image
    (fun u : EuclideanSpace ℝ (Fin 1) ↦ w * WithLp.ofLp u 0)
  have hup : ∀ y ∈ (fun u : EuclideanSpace ℝ (Fin 1) ↦ w * WithLp.ofLp u 0) ''
      (uncertainVdpControlConstraint uMax hu).controlSet, y ≤ uMax * |w| := by
    rintro _ ⟨u, hu_mem, rfl⟩
    have hsq := (mem_uncertainVdpControlConstraint_iff uMax hu u).mp hu_mem
    have habs : |WithLp.ofLp u 0| ≤ uMax := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    calc w * WithLp.ofLp u 0 ≤ |w * WithLp.ofLp u 0| := le_abs_self _
      _ = |w| * |WithLp.ofLp u 0| := abs_mul w _
      _ ≤ |w| * uMax := mul_le_mul_of_nonneg_left habs (abs_nonneg w)
      _ = uMax * |w| := mul_comm _ _
  refine le_antisymm (csSup_le hne hup) ?_
  by_cases hw : 0 ≤ w
  · let uPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![uMax]
    have huPos : uPos ∈ (uncertainVdpControlConstraint uMax hu).controlSet := by
      rw [mem_uncertainVdpControlConstraint_iff]; simp [uPos]
    have hval : w * WithLp.ofLp uPos 0 = uMax * |w| := by
      simp [uPos, abs_of_nonneg hw, mul_comm]
    rw [← hval]; exact le_csSup ⟨uMax * |w|, hup⟩ ⟨uPos, huPos, rfl⟩
  · push Not at hw
    let uNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-uMax]
    have huNeg : uNeg ∈ (uncertainVdpControlConstraint uMax hu).controlSet := by
      rw [mem_uncertainVdpControlConstraint_iff]; simp [uNeg]
    have hval : w * WithLp.ofLp uNeg 0 = uMax * |w| := by simp [uNeg, abs_of_neg hw]; ring
    rw [← hval]; exact le_csSup ⟨uMax * |w|, hup⟩ ⟨uNeg, huNeg, rfl⟩

/-- Closed-form worst-case barrier derivative for `uncertainVdpSystem` and any $C^1$ barrier $b$:
$\sup_{u \in \mathbb{U}} \inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x) =
L_f b(x) + u_{\max} |(L_g b(x))_0| - M_\epsilon |(L_J b(x))_0|$. -/
theorem maxMinBarrierRate_uncertainVdpSystem {uMax M_ε : ℝ} (hu : 0 < uMax) (hM : 0 ≤ M_ε)
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    maxMinBarrierRate uncertainVdpSystem
        (uncertainVdpControlConstraint uMax hu).controlSet M_ε b x =
      lieDerivDrift uncertainVdpSystem b x +
        uMax * |WithLp.ofLp (lieDerivControl uncertainVdpSystem b x) 0| -
        M_ε * |WithLp.ofLp (lieDerivDisturb uncertainVdpSystem b x) 0| := by
  let c₀ : ℝ := lieDerivDrift uncertainVdpSystem b x -
    M_ε * |WithLp.ofLp (lieDerivDisturb uncertainVdpSystem b x) 0|
  let w : ℝ := WithLp.ofLp (lieDerivControl uncertainVdpSystem b x) 0
  have hnorm_J : ‖lieDerivDisturb uncertainVdpSystem b x‖ =
      |WithLp.ofLp (lieDerivDisturb uncertainVdpSystem b x) 0| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have himg : ((fun u ↦ sInf ((fun ε ↦ barrierRate uncertainVdpSystem b x u ε) ''
      disturbanceBall 1 M_ε)) '' (uncertainVdpControlConstraint uMax hu).controlSet) =
      (OrderIso.addLeft c₀) '' ((fun u : EuclideanSpace ℝ (Fin 1) ↦ w * WithLp.ofLp u 0) ''
        (uncertainVdpControlConstraint uMax hu).controlSet) := by
    ext y
    simp only [mem_image, infDisturb_barrierRate_eq uncertainVdpSystem hM, OrderIso.addLeft_apply,
      PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, hnorm_J, c₀, w]
    exact ⟨fun ⟨u, hu_mem, h⟩ ↦ ⟨_, ⟨u, hu_mem, rfl⟩, by linarith [mul_comm (WithLp.ofLp u 0) w]⟩,
      fun ⟨_, ⟨u, hu_mem, rfl⟩, h⟩ ↦ ⟨u, hu_mem, by linarith [mul_comm (WithLp.ofLp u 0) w]⟩⟩
  have hne := ((uncertainVdpControlConstraint uMax hu).nonempty_controlSet).image
    (fun u : EuclideanSpace ℝ (Fin 1) ↦ w * WithLp.ofLp u 0)
  have hbdd : BddAbove ((fun u : EuclideanSpace ℝ (Fin 1) ↦ w * WithLp.ofLp u 0) ''
      (uncertainVdpControlConstraint uMax hu).controlSet) := by
    refine ⟨uMax * |w|, ?_⟩
    rintro _ ⟨u, hu_mem, rfl⟩
    have hsq := (mem_uncertainVdpControlConstraint_iff uMax hu u).mp hu_mem
    have habs : |WithLp.ofLp u 0| ≤ uMax := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    calc w * WithLp.ofLp u 0 ≤ |w * WithLp.ofLp u 0| := le_abs_self _
      _ = |w| * |WithLp.ofLp u 0| := abs_mul w _
      _ ≤ |w| * uMax := mul_le_mul_of_nonneg_left habs (abs_nonneg w)
      _ = uMax * |w| := mul_comm _ _
  rw [maxMinBarrierRate_apply, himg, ← (OrderIso.addLeft c₀).map_csSup' hne hbdd,
    OrderIso.addLeft_apply, sSup_mul_uncertainVdpControlSet hu w]
  dsimp only [c₀, w]; ring

/-! ## 2. Failure of Circular CBF Candidates on Uncertain Van der Pol -/

/-- Circular CBF candidate $b(x, \theta) = \theta_0 - \|x\|^2 = \theta_0 - (x_1^2 + x_2^2)$
for the uncertain Van der Pol system. -/
@[expose] def uncertainVdpCircularCBF (θ : EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  WithLp.ofLp θ 0 - ((WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2)

/-- Definitional unfolding of `uncertainVdpCircularCBF`. -/
theorem uncertainVdpCircularCBF_def (θ : EuclideanSpace ℝ (Fin 1)) :
    uncertainVdpCircularCBF θ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.ofLp θ 0 - ((WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2) := rfl

/-- Pointwise evaluation of `uncertainVdpCircularCBF`. -/
@[simp, grind =]
theorem uncertainVdpCircularCBF_apply (θ : EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    uncertainVdpCircularCBF θ x =
      WithLp.ofLp θ 0 - ((WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2) := rfl

private lemma hasFDerivAt_uncertainVdpCircularCBF (θ : EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (uncertainVdpCircularCBF θ)
      ((-2 * WithLp.ofLp x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (-2 * WithLp.ofLp x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  refine ((hasFDerivAt_const (WithLp.ofLp θ 0) x).sub
    ((hp0.pow 2).add (hp1.pow 2))).congr_fderiv ?_
  ext v; simp; ring

private lemma fderiv_uncertainVdpCircularCBF_apply (θ : EuclideanSpace ℝ (Fin 1))
    (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (uncertainVdpCircularCBF θ) x v =
      -2 * WithLp.ofLp x 0 * WithLp.ofLp v 0 - 2 * WithLp.ofLp x 1 * WithLp.ofLp v 1 := by
  rw [(hasFDerivAt_uncertainVdpCircularCBF θ x).fderiv]
  simp [smul_eq_mul]; ring

/-- Safe set compactness for `uncertainVdpCircularCBF θ`. -/
theorem isCompact_safeSet_uncertainVdpCircularCBF (θ : EuclideanSpace ℝ (Fin 1)) :
    IsCompact (safeSet (uncertainVdpCircularCBF θ)) := by
  have hclosed : IsClosed (safeSet (uncertainVdpCircularCBF θ)) :=
    isClosed_Ici.preimage
      (continuous_sub_fn continuous_const
        (continuous_add_fn (continuous_coord_sq 0) (continuous_coord_sq 1)))
  have hsub : safeSet (uncertainVdpCircularCBF θ) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (max 0 (WithLp.ofLp θ 0))) := by
    intro x hx
    rw [mem_safeSet_iff, uncertainVdpCircularCBF_apply] at hx
    rw [mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linarith [le_max_right 0 (WithLp.ofLp θ 0)]
  exact (isCompact_closedBall 0 _).of_isClosed_subset hclosed hsub

/-- Closed-form worst-case barrier rate for the circular CBF candidate on `uncertainVdpSystem`:
$-x_2^2 (1 - x_2^2) + 2 u_{\max} |x_1 x_2| - 2 M_\epsilon |x_2|$. -/
theorem uncertainVdpCircularCBF_maxMinBarrierRate {uMax M_ε : ℝ} (hu : 0 < uMax) (hM : 0 ≤ M_ε)
    (θ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    maxMinBarrierRate uncertainVdpSystem (uncertainVdpControlConstraint uMax hu).controlSet M_ε
        (uncertainVdpCircularCBF θ) x =
      -(WithLp.ofLp x 1) ^ 2 * (1 - (WithLp.ofLp x 1) ^ 2) +
        2 * uMax * |WithLp.ofLp x 0 * WithLp.ofLp x 1| -
        2 * M_ε * |WithLp.ofLp x 1| := by
  rw [maxMinBarrierRate_uncertainVdpSystem hu hM]
  have hdrift : lieDerivDrift uncertainVdpSystem (uncertainVdpCircularCBF θ) x =
      -(WithLp.ofLp x 1) ^ 2 * (1 - (WithLp.ofLp x 1) ^ 2) := by
    rw [lieDerivDrift_apply, fderiv_uncertainVdpCircularCBF_apply]
    simp only [uncertainVdpSystem_drift_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hctrl : WithLp.ofLp (lieDerivControl uncertainVdpSystem (uncertainVdpCircularCBF θ) x) 0 =
      -2 * (WithLp.ofLp x 0 * WithLp.ofLp x 1) := by
    rw [lieDerivControl_apply, WithLp.ofLp_toLp, fderiv_uncertainVdpCircularCBF_apply]
    simp [uncertainVdpSystem_controlMat_apply]; ring
  have hdist : WithLp.ofLp (lieDerivDisturb uncertainVdpSystem (uncertainVdpCircularCBF θ) x) 0 =
      -2 * WithLp.ofLp x 1 := by
    rw [lieDerivDisturb_apply, WithLp.ofLp_toLp, fderiv_uncertainVdpCircularCBF_apply]
    simp [uncertainVdpSystem_disturbMat_apply]
  rw [hdrift, hctrl, hdist, abs_neg_two_mul, abs_neg_two_mul]; ring

/-- Circular CBF candidates fail to achieve strictly positive verification value on the uncertain
Van der Pol oscillator: $V(\theta) \le 0$ for all $\theta_0 \ge 0$, $u_{\max} > 0$, and
$M_\epsilon \ge 0$ (witnessed at $x^\star = (\sqrt{\theta_0}, 0) \in \partial\mathcal{C}$). -/
theorem uncertainVdp_circularCBF_verificationValue_nonpos {uMax M_ε : ℝ}
    (hu : 0 < uMax) (hM : 0 ≤ M_ε) {θ : EuclideanSpace ℝ (Fin 1)}
    (hθ : 0 ≤ WithLp.ofLp θ 0) :
    verificationValue uncertainVdpSystem (uncertainVdpControlConstraint uMax hu).controlSet M_ε
      uncertainVdpCircularCBF θ ≤ 0 := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (WithLp.ofLp θ 0), 0]
  have hxStar : xStar ∈ zeroLevelSet (uncertainVdpCircularCBF θ) := by
    rw [mem_zeroLevelSet_iff, uncertainVdpCircularCBF_apply]; simp [xStar, Real.sq_sqrt hθ]
  have hrate : maxMinBarrierRate uncertainVdpSystem
      (uncertainVdpControlConstraint uMax hu).controlSet M_ε
      (uncertainVdpCircularCBF θ) xStar = 0 := by
    rw [uncertainVdpCircularCBF_maxMinBarrierRate hu hM]; simp [xStar]
  have hcd_b : ContDiff ℝ 1 (uncertainVdpCircularCBF θ) :=
    contDiff_const.sub (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2))
  have hsys : Continuous uncertainVdpSystem.drift ∧ Continuous uncertainVdpSystem.controlMat ∧
      Continuous uncertainVdpSystem.disturbMat :=
    ⟨isPolynomialDynamics_uncertainVdpSystem.continuous_drift,
     isPolynomialDynamics_uncertainVdpSystem.continuous_controlMat,
     isPolynomialDynamics_uncertainVdpSystem.continuous_disturbMat⟩
  have hΦ := continuous_maxMinBarrierRate hcd_b hsys
    (uncertainVdpControlConstraint uMax hu).isCompact_controlSet
    (uncertainVdpControlConstraint uMax hu).nonempty_controlSet hM
  have hbdd : BddBelow ((maxMinBarrierRate uncertainVdpSystem
      (uncertainVdpControlConstraint uMax hu).controlSet M_ε (uncertainVdpCircularCBF θ)) ''
      zeroLevelSet (uncertainVdpCircularCBF θ)) :=
    ((isCompact_zeroLevelSet (isCompact_safeSet_uncertainVdpCircularCBF θ)
      hcd_b.continuous).image hΦ).bddBelow
  rw [verificationValue_apply, ← hrate]
  exact csInf_le hbdd ⟨xStar, hxStar, rfl⟩

/-! ## 3. Elliptical Robust CBF and Parameter Space -/

section EllipsoidalCBF

/-- Symmetric $2 \times 2$ shape matrix $A(\theta) = \begin{bmatrix} \theta_1 & \theta_3 \\
\theta_3 & \theta_2 \end{bmatrix}$ indexed by $\theta = (\theta_0, \theta_1, \theta_2) \in
\mathbb{R}^3$. -/
@[expose] def ellipsoidMatrix (θ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![WithLp.ofLp θ 0, WithLp.ofLp θ 2; WithLp.ofLp θ 2, WithLp.ofLp θ 1]

/-- Definitional unfolding of `ellipsoidMatrix`. -/
theorem ellipsoidMatrix_def (θ : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidMatrix θ =
      !![WithLp.ofLp θ 0, WithLp.ofLp θ 2; WithLp.ofLp θ 2, WithLp.ofLp θ 1] := rfl

/-- Entrywise evaluation of `ellipsoidMatrix`. -/
@[simp, grind =]
theorem ellipsoidMatrix_apply (θ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 2) :
    ellipsoidMatrix θ i j =
      (!![WithLp.ofLp θ 0, WithLp.ofLp θ 2; WithLp.ofLp θ 2, WithLp.ofLp θ 1] :
        Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

/-- Elliptical robust CBF candidate $b(x, \theta) = 1 - x^\top A(\theta) x$. -/
@[expose] def ellipsoidalCBF (θ : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - dotProduct (WithLp.ofLp x) (Matrix.mulVec (ellipsoidMatrix θ) (WithLp.ofLp x))

/-- Definitional unfolding of `ellipsoidalCBF`. -/
theorem ellipsoidalCBF_def (θ : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidalCBF θ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        1 - dotProduct (WithLp.ofLp x) (Matrix.mulVec (ellipsoidMatrix θ) (WithLp.ofLp x)) := rfl

/-- Pointwise evaluation of `ellipsoidalCBF`. -/
@[simp, grind =]
theorem ellipsoidalCBF_apply (θ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidalCBF θ x =
      1 - dotProduct (WithLp.ofLp x) (Matrix.mulVec (ellipsoidMatrix θ) (WithLp.ofLp x)) := rfl

/-- Expanded quadratic formula for `ellipsoidalCBF θ x`. -/
theorem ellipsoidalCBF_eq (θ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidalCBF θ x =
      1 - (WithLp.ofLp θ 0 * (WithLp.ofLp x 0) ^ 2 +
        2 * WithLp.ofLp θ 2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 +
        WithLp.ofLp θ 1 * (WithLp.ofLp x 1) ^ 2) := by
  simp only [ellipsoidalCBF_apply, ellipsoidMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Polynomial representation of `ellipsoidalCBF θ` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def ellipsoidalCBFPoly (θ : EuclideanSpace ℝ (Fin 3)) : MvPolynomial (Fin 2) ℝ :=
  1 - (MvPolynomial.C (WithLp.ofLp θ 0) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (2 * WithLp.ofLp θ 2) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (WithLp.ofLp θ 1) * MvPolynomial.X 1 ^ 2)

/-- Evaluation of `ellipsoidalCBFPoly θ` matches `ellipsoidalCBF θ`. -/
theorem eval_ellipsoidalCBFPoly (θ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (WithLp.ofLp x) (ellipsoidalCBFPoly θ) = ellipsoidalCBF θ x := by
  rw [ellipsoidalCBF_eq]; simp [ellipsoidalCBFPoly]

/-- Parameter set $\Theta = \{\theta \in \mathbb{R}^3 \mid \theta_0, \theta_1 \in
[\theta_{\mathrm{lb}}, \theta_{\mathrm{ub}}], \; \theta_2^2 \le \xi^2 \theta_0 \theta_1\}$. -/
@[expose] def ellipsoidalParamSet (θ_lb θ_ub ξ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ : EuclideanSpace ℝ (Fin 3) |
    WithLp.ofLp θ 0 ∈ Icc θ_lb θ_ub ∧ WithLp.ofLp θ 1 ∈ Icc θ_lb θ_ub ∧
    (WithLp.ofLp θ 2) ^ 2 ≤ ξ ^ 2 * WithLp.ofLp θ 0 * WithLp.ofLp θ 1}

/-- Definitional unfolding of `ellipsoidalParamSet`. -/
theorem ellipsoidalParamSet_def (θ_lb θ_ub ξ : ℝ) :
    ellipsoidalParamSet θ_lb θ_ub ξ =
      {θ : EuclideanSpace ℝ (Fin 3) |
        WithLp.ofLp θ 0 ∈ Icc θ_lb θ_ub ∧ WithLp.ofLp θ 1 ∈ Icc θ_lb θ_ub ∧
        (WithLp.ofLp θ 2) ^ 2 ≤ ξ ^ 2 * WithLp.ofLp θ 0 * WithLp.ofLp θ 1} := rfl

/-- Membership characterization for `ellipsoidalParamSet`. -/
@[simp, grind =]
theorem mem_ellipsoidalParamSet_iff (θ_lb θ_ub ξ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ ↔
      WithLp.ofLp θ 0 ∈ Icc θ_lb θ_ub ∧ WithLp.ofLp θ 1 ∈ Icc θ_lb θ_ub ∧
      (WithLp.ofLp θ 2) ^ 2 ≤ ξ ^ 2 * WithLp.ofLp θ 0 * WithLp.ofLp θ 1 := Iff.rfl

/-- Determinant $\det A(\theta) = \theta_0 \theta_1 - \theta_2^2$. -/
@[expose] def ellipsoidDet (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  WithLp.ofLp θ 0 * WithLp.ofLp θ 1 - (WithLp.ofLp θ 2) ^ 2

/-- Definitional unfolding of `ellipsoidDet`. -/
theorem ellipsoidDet_def (θ : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidDet θ = WithLp.ofLp θ 0 * WithLp.ofLp θ 1 - (WithLp.ofLp θ 2) ^ 2 := rfl

/-- Pointwise evaluation of `ellipsoidDet`. -/
@[simp, grind =]
theorem ellipsoidDet_apply (θ : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidDet θ = WithLp.ofLp θ 0 * WithLp.ofLp θ 1 - (WithLp.ofLp θ 2) ^ 2 := rfl

/-- Matrix determinant `(ellipsoidMatrix θ).det` equals `ellipsoidDet θ`. -/
theorem det_ellipsoidMatrix (θ : EuclideanSpace ℝ (Fin 3)) :
    (ellipsoidMatrix θ).det = ellipsoidDet θ := by
  simp [ellipsoidMatrix, Matrix.det_fin_two, ellipsoidDet, sq]

/-- Trace $\mathrm{tr} A(\theta) = \theta_0 + \theta_1$. -/
@[expose] def ellipsoidTrace (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  WithLp.ofLp θ 0 + WithLp.ofLp θ 1

/-- Definitional unfolding of `ellipsoidTrace`. -/
theorem ellipsoidTrace_def (θ : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidTrace θ = WithLp.ofLp θ 0 + WithLp.ofLp θ 1 := rfl

/-- Pointwise evaluation of `ellipsoidTrace`. -/
@[simp, grind =]
theorem ellipsoidTrace_apply (θ : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidTrace θ = WithLp.ofLp θ 0 + WithLp.ofLp θ 1 := rfl

/-- Matrix trace `(ellipsoidMatrix θ).trace` equals `ellipsoidTrace θ`. -/
theorem trace_ellipsoidMatrix (θ : EuclideanSpace ℝ (Fin 3)) :
    (ellipsoidMatrix θ).trace = ellipsoidTrace θ := by
  simp [ellipsoidMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_two, ellipsoidTrace]

/-- Determinant lower bound $\det A(\theta) \ge (1 - \xi^2) \theta_{\mathrm{lb}}^2$ on $\Theta$. -/
theorem ellipsoidDet_ge_of_mem_ellipsoidalParamSet {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ) :
    (1 - ξ ^ 2) * θ_lb ^ 2 ≤ ellipsoidDet θ := by
  rcases mem_ellipsoidalParamSet_iff θ_lb θ_ub ξ θ |>.mp hθ with ⟨h0, h1, h2⟩
  have h1mξ : 0 < 1 - ξ ^ 2 := by nlinarith
  have hprod : θ_lb ^ 2 ≤ WithLp.ofLp θ 0 * WithLp.ofLp θ 1 := by nlinarith [h0.1, h1.1]
  have hdet_ge : (1 - ξ ^ 2) * (WithLp.ofLp θ 0 * WithLp.ofLp θ 1) ≤ ellipsoidDet θ := by
    rw [ellipsoidDet_apply]; linarith
  nlinarith

/-- Strict positivity of $\det A(\theta)$ on $\Theta$. -/
theorem ellipsoidDet_pos_of_mem_ellipsoidalParamSet {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ) :
    0 < ellipsoidDet θ := by
  have h1mξ : 0 < 1 - ξ ^ 2 := by nlinarith
  have hpos : 0 < (1 - ξ ^ 2) * θ_lb ^ 2 := mul_pos h1mξ (sq_pos_of_pos hθ_lb)
  exact hpos.trans_le (ellipsoidDet_ge_of_mem_ellipsoidalParamSet hθ_lb hξ_pos hξ_lt hθ)

/-- Strict positivity of $\mathrm{tr} A(\theta)$ on $\Theta$. -/
theorem ellipsoidTrace_pos_of_mem_ellipsoidalParamSet {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ) :
    0 < ellipsoidTrace θ := by
  rcases mem_ellipsoidalParamSet_iff θ_lb θ_ub ξ θ |>.mp hθ with ⟨h0, h1, _⟩
  rw [ellipsoidTrace_apply]; linarith [h0.1, h1.1]

/-- For every $\theta \in \Theta$ ($0 < \theta_{\mathrm{lb}}, 0 < \xi < 1$), $A(\theta)$ is
symmetric positive definite ($A(\theta) \succ 0$). -/
theorem posDef_ellipsoidMatrix_of_mem {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ) :
    (ellipsoidMatrix θ).PosDef := by
  have hdet_pos := ellipsoidDet_pos_of_mem_ellipsoidalParamSet hθ_lb hξ_pos hξ_lt hθ
  rcases mem_ellipsoidalParamSet_iff θ_lb θ_ub ξ θ |>.mp hθ with ⟨h0, _, _⟩
  have hθ0_pos : 0 < WithLp.ofLp θ 0 := hθ_lb.trans_le h0.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ellipsoidMatrix]
  · intro v hv
    rw [star_trivial]
    have hquad : dotProduct v (Matrix.mulVec (ellipsoidMatrix θ) v) =
        WithLp.ofLp θ 0 * (v 0) ^ 2 + 2 * WithLp.ofLp θ 2 * v 0 * v 1 +
          WithLp.ofLp θ 1 * (v 1) ^ 2 := by
      simp only [ellipsoidMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    have hschur : WithLp.ofLp θ 0 *
        (WithLp.ofLp θ 0 * (v 0) ^ 2 + 2 * WithLp.ofLp θ 2 * v 0 * v 1 +
          WithLp.ofLp θ 1 * (v 1) ^ 2) =
        (WithLp.ofLp θ 0 * v 0 + WithLp.ofLp θ 2 * v 1) ^ 2 + ellipsoidDet θ * (v 1) ^ 2 := by
      rw [ellipsoidDet_apply]; ring
    have hmul_pos : 0 < WithLp.ofLp θ 0 *
        (WithLp.ofLp θ 0 * (v 0) ^ 2 + 2 * WithLp.ofLp θ 2 * v 0 * v 1 +
          WithLp.ofLp θ 1 * (v 1) ^ 2) := by
      rw [hschur]
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0_eq ↦ hv <| funext fun i ↦ by fin_cases i <;> assumption
        have hsq0 : 0 < (WithLp.ofLp θ 0 * v 0 + WithLp.ofLp θ 2 * v 1) ^ 2 :=
          sq_pos_of_ne_zero (by simp [hv1, hθ0_pos.ne', hv0])
        nlinarith [sq_nonneg (v 1)]
      · have hsq1 : 0 < ellipsoidDet θ * (v 1) ^ 2 := mul_pos hdet_pos (sq_pos_of_ne_zero hv1)
        nlinarith [sq_nonneg (WithLp.ofLp θ 0 * v 0 + WithLp.ofLp θ 2 * v 1)]
    nlinarith

/-- Nonemptiness of `ellipsoidalParamSet θ_lb θ_ub ξ` when `0 ≤ θ_lb ≤ θ_ub`. -/
theorem nonempty_ellipsoidalParamSet {θ_lb θ_ub ξ : ℝ} (hθ_lb : 0 ≤ θ_lb) (hθ_lu : θ_lb ≤ θ_ub) :
    (ellipsoidalParamSet θ_lb θ_ub ξ).Nonempty := by
  refine ⟨WithLp.toLp 2 ![θ_lb, θ_lb, 0], ?_⟩
  rw [mem_ellipsoidalParamSet_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, mem_Icc, le_refl, true_and,
    Matrix.cons_val_one, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact ⟨hθ_lu, hθ_lu, by positivity⟩

/-- Compactness of `ellipsoidalParamSet θ_lb θ_ub ξ` when `0 ≤ θ_lb ≤ θ_ub` and `0 ≤ ξ`. -/
theorem isCompact_ellipsoidalParamSet {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 ≤ θ_lb) (hθ_lu : θ_lb ≤ θ_ub) (hξ : 0 ≤ ξ) :
    IsCompact (ellipsoidalParamSet θ_lb θ_ub ξ) := by
  have hclosed : IsClosed (ellipsoidalParamSet θ_lb θ_ub ξ) := by
    have heq : ellipsoidalParamSet θ_lb θ_ub ξ =
        {θ : EuclideanSpace ℝ (Fin 3) | WithLp.ofLp θ 0 ∈ Icc θ_lb θ_ub} ∩
        ({θ : EuclideanSpace ℝ (Fin 3) | WithLp.ofLp θ 1 ∈ Icc θ_lb θ_ub} ∩
          {θ : EuclideanSpace ℝ (Fin 3) |
            (WithLp.ofLp θ 2) ^ 2 - ξ ^ 2 * WithLp.ofLp θ 0 * WithLp.ofLp θ 1 ≤ 0}) := by
      ext θ; simp
    rw [heq]
    refine (isClosed_Icc.preimage (continuous_coord 0)).inter
      ((isClosed_Icc.preimage (continuous_coord 1)).inter ?_)
    exact isClosed_Iic.preimage (continuous_sub_fn (continuous_coord_sq 2)
      (continuous_mul_fn (continuous_mul_fn continuous_const (continuous_coord 0))
        (continuous_coord 1)))
  have hθ_ub_nn : 0 ≤ θ_ub := hθ_lb.trans hθ_lu
  have hsub : ellipsoidalParamSet θ_lb θ_ub ξ ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 * θ_ub + ξ * θ_ub) := by
    intro θ hθ
    rcases mem_ellipsoidalParamSet_iff θ_lb θ_ub ξ θ |>.mp hθ with ⟨h0, h1, h2⟩
    have ha0 : (WithLp.ofLp θ 0) ^ 2 ≤ θ_ub ^ 2 := by nlinarith [h0.1, h0.2]
    have ha1 : (WithLp.ofLp θ 1) ^ 2 ≤ θ_ub ^ 2 := by nlinarith [h1.1, h1.2]
    have ha2 : (WithLp.ofLp θ 2) ^ 2 ≤ (ξ * θ_ub) ^ 2 := by
      have hprod : WithLp.ofLp θ 0 * WithLp.ofLp θ 1 ≤ θ_ub ^ 2 := by
        nlinarith [h0.1, h1.1, h0.2, h1.2]
      calc (WithLp.ofLp θ 2) ^ 2 ≤ ξ ^ 2 * WithLp.ofLp θ 0 * WithLp.ofLp θ 1 := h2
        _ = ξ ^ 2 * (WithLp.ofLp θ 0 * WithLp.ofLp θ 1) := by ring
        _ ≤ ξ ^ 2 * θ_ub ^ 2 := mul_le_mul_of_nonneg_left hprod (sq_nonneg ξ)
        _ = (ξ * θ_ub) ^ 2 := by ring
    rw [mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖θ‖ ^ 2 ≤ (2 * θ_ub + ξ * θ_ub) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg hξ hθ_ub_nn]
    nlinarith [norm_nonneg θ, mul_nonneg hξ hθ_ub_nn]
  exact (isCompact_closedBall 0 _).of_isClosed_subset hclosed hsub

private lemma ellipsoid_adjugate_trace_det_identity (θ : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (WithLp.ofLp θ 0 * (WithLp.ofLp x 0) ^ 2 +
        2 * WithLp.ofLp θ 2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 +
        WithLp.ofLp θ 1 * (WithLp.ofLp x 1) ^ 2) *
      (ellipsoidTrace θ * ((WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2) -
        (WithLp.ofLp θ 0 * (WithLp.ofLp x 0) ^ 2 +
          2 * WithLp.ofLp θ 2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 +
          WithLp.ofLp θ 1 * (WithLp.ofLp x 1) ^ 2)) =
      ellipsoidDet θ * ((WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2) ^ 2 +
        (WithLp.ofLp θ 2 * ((WithLp.ofLp x 0) ^ 2 - (WithLp.ofLp x 1) ^ 2) +
          (WithLp.ofLp θ 1 - WithLp.ofLp θ 0) * WithLp.ofLp x 0 * WithLp.ofLp x 1) ^ 2 := by
  rw [ellipsoidTrace_apply, ellipsoidDet_apply]; ring

/-- Compactness of the elliptical safe set $\mathcal{C}(\theta) = \{x \mid 0 \le b(x, \theta)\}$
whenever $\theta_0 > 0$ and $\det A(\theta) > 0$. -/
theorem isCompact_safeSet_ellipsoidalCBF {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ0 : 0 < WithLp.ofLp θ 0) (hdet : 0 < ellipsoidDet θ) :
    IsCompact (safeSet (ellipsoidalCBF θ)) := by
  have hθ1 : 0 < WithLp.ofLp θ 1 := by
    rw [ellipsoidDet_apply] at hdet; nlinarith [sq_nonneg (WithLp.ofLp θ 2)]
  have htr : 0 < ellipsoidTrace θ := by rw [ellipsoidTrace_apply]; linarith
  have hclosed : IsClosed (safeSet (ellipsoidalCBF θ)) := by
    refine (isClosed_Ici (a := (0 : ℝ))).preimage ?_
    have heq : ellipsoidalCBF θ = fun x : EuclideanSpace ℝ (Fin 2) ↦
        1 - (WithLp.ofLp θ 0 * (WithLp.ofLp x 0) ^ 2 +
          2 * WithLp.ofLp θ 2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 +
          WithLp.ofLp θ 1 * (WithLp.ofLp x 1) ^ 2) := funext (ellipsoidalCBF_eq θ)
    rw [heq]
    exact continuous_sub_fn continuous_const
      (continuous_add_fn
        (continuous_add_fn (continuous_mul_fn continuous_const (continuous_coord_sq 0))
          (continuous_mul_fn (continuous_mul_fn continuous_const (continuous_coord 0))
            (continuous_coord 1)))
        (continuous_mul_fn continuous_const (continuous_coord_sq 1)))
  have hsub : safeSet (ellipsoidalCBF θ) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2))
        (Real.sqrt (ellipsoidTrace θ / ellipsoidDet θ)) := by
    intro x hx
    rw [mem_safeSet_iff, ellipsoidalCBF_eq] at hx
    let q : ℝ := WithLp.ofLp θ 0 * (WithLp.ofLp x 0) ^ 2 +
      2 * WithLp.ofLp θ 2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 +
      WithLp.ofLp θ 1 * (WithLp.ofLp x 1) ^ 2
    let r2 : ℝ := (WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2
    have hq_nn : 0 ≤ q := by
      have hschur : WithLp.ofLp θ 0 * q =
          (WithLp.ofLp θ 0 * WithLp.ofLp x 0 + WithLp.ofLp θ 2 * WithLp.ofLp x 1) ^ 2 +
            ellipsoidDet θ * (WithLp.ofLp x 1) ^ 2 := by
        dsimp only [q]; rw [ellipsoidDet_apply]; ring
      nlinarith [sq_nonneg (WithLp.ofLp θ 0 * WithLp.ofLp x 0 + WithLp.ofLp θ 2 * WithLp.ofLp x 1),
        sq_nonneg (WithLp.ofLp x 1)]
    have hq_le : q ≤ 1 := by dsimp only [q]; linarith
    have hid := ellipsoid_adjugate_trace_det_identity θ x
    change q * (ellipsoidTrace θ * r2 - q) = ellipsoidDet θ * r2 ^ 2 + _ at hid
    have hdet_r4 : ellipsoidDet θ * r2 ^ 2 ≤ ellipsoidTrace θ * r2 := by
      nlinarith [sq_nonneg (WithLp.ofLp θ 2 * ((WithLp.ofLp x 0) ^ 2 - (WithLp.ofLp x 1) ^ 2) +
        (WithLp.ofLp θ 1 - WithLp.ofLp θ 0) * WithLp.ofLp x 0 * WithLp.ofLp x 1),
        sq_nonneg q, mul_nonneg htr.le (add_nonneg (sq_nonneg (WithLp.ofLp x 0))
          (sq_nonneg (WithLp.ofLp x 1)))]
    have hr2_le : r2 ≤ ellipsoidTrace θ / ellipsoidDet θ := by
      rw [le_div_iff₀ hdet]
      rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (WithLp.ofLp x 0))
        (sq_nonneg (WithLp.ofLp x 1))) with hr0 | hr_pos
      · have hr2_0 : r2 = 0 := hr0.symm; rw [hr2_0]; linarith
      · have hr2_pos : 0 < r2 := hr_pos; nlinarith
    rw [mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, r2] using hr2_le
  exact (isCompact_closedBall 0 _).of_isClosed_subset hclosed hsub

end EllipsoidalCBF

/-! ## 4. Strictly Positive Elliptical Robust CBF Certificate -/

section PositiveEllipsoidalCertificate

private lemma hasFDerivAt_ellipsoidalCBF (θ : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ellipsoidalCBF θ)
      ((-2 * (WithLp.ofLp θ 0 * WithLp.ofLp x 0 + WithLp.ofLp θ 2 * WithLp.ofLp x 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (-2 * (WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  have heq : ellipsoidalCBF θ = fun y : EuclideanSpace ℝ (Fin 2) ↦
      1 - (WithLp.ofLp θ 0 * (WithLp.ofLp y 0) ^ 2 +
        (2 * WithLp.ofLp θ 2) * (WithLp.ofLp y 0 * WithLp.ofLp y 1) +
        WithLp.ofLp θ 1 * (WithLp.ofLp y 1) ^ 2) := by
    ext y; rw [ellipsoidalCBF_eq]; ring
  rw [heq]
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have h0sq := (hp0.pow 2).const_mul (WithLp.ofLp θ 0)
  have h01 := (hp0.mul hp1).const_mul (2 * WithLp.ofLp θ 2)
  have h1sq := (hp1.pow 2).const_mul (WithLp.ofLp θ 1)
  refine ((hasFDerivAt_const (1 : ℝ) x).sub ((h0sq.add h01).add h1sq)).congr_fderiv ?_
  ext v; simp; ring

private lemma fderiv_ellipsoidalCBF_apply (θ : EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (ellipsoidalCBF θ) x v =
      -2 * (WithLp.ofLp θ 0 * WithLp.ofLp x 0 + WithLp.ofLp θ 2 * WithLp.ofLp x 1) *
          WithLp.ofLp v 0 -
        2 * (WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1) *
          WithLp.ofLp v 1 := by
  rw [(hasFDerivAt_ellipsoidalCBF θ x).fderiv]
  simp [smul_eq_mul]; ring

/-- Closed-form Lie derivatives and worst-case barrier rate for `ellipsoidalCBF θ` on
`uncertainVdpSystem`. -/
theorem ellipsoidalCBF_maxMinBarrierRate {uMax M_ε : ℝ} (hu : 0 < uMax) (hM : 0 ≤ M_ε)
    (θ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    maxMinBarrierRate uncertainVdpSystem (uncertainVdpControlConstraint uMax hu).controlSet M_ε
        (ellipsoidalCBF θ) x =
      -2 * (WithLp.ofLp θ 0 * WithLp.ofLp x 0 + WithLp.ofLp θ 2 * WithLp.ofLp x 1) *
          WithLp.ofLp x 1 -
        2 * (WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1) *
          ((1 / 2 : ℝ) * (1 - (WithLp.ofLp x 1) ^ 2) * WithLp.ofLp x 1 - WithLp.ofLp x 0) +
        2 * uMax * |(WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1) *
          WithLp.ofLp x 0| -
        2 * M_ε * |WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1| := by
  rw [maxMinBarrierRate_uncertainVdpSystem hu hM]
  have hdrift : lieDerivDrift uncertainVdpSystem (ellipsoidalCBF θ) x =
      -2 * (WithLp.ofLp θ 0 * WithLp.ofLp x 0 + WithLp.ofLp θ 2 * WithLp.ofLp x 1) *
          WithLp.ofLp x 1 -
        2 * (WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1) *
          ((1 / 2 : ℝ) * (1 - (WithLp.ofLp x 1) ^ 2) * WithLp.ofLp x 1 - WithLp.ofLp x 0) := by
    rw [lieDerivDrift_apply, fderiv_ellipsoidalCBF_apply]
    simp only [uncertainVdpSystem_drift_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hctrl : WithLp.ofLp (lieDerivControl uncertainVdpSystem (ellipsoidalCBF θ) x) 0 =
      -2 * ((WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1) *
        WithLp.ofLp x 0) := by
    rw [lieDerivControl_apply, WithLp.ofLp_toLp, fderiv_ellipsoidalCBF_apply]
    simp [uncertainVdpSystem_controlMat_apply]; ring
  have hdist : WithLp.ofLp (lieDerivDisturb uncertainVdpSystem (ellipsoidalCBF θ) x) 0 =
      -2 * (WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1) := by
    rw [lieDerivDisturb_apply, WithLp.ofLp_toLp, fderiv_ellipsoidalCBF_apply]
    simp [uncertainVdpSystem_disturbMat_apply]
  rw [hdrift, hctrl, hdist, abs_neg_two_mul, abs_neg_two_mul]; ring

/-- Concrete elliptical parameter witness $\theta_0 = (3/10, 1/4, 3/20) \in \Theta$. -/
@[expose] noncomputable def witnessEllipsoidalParam : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![3 / 10, 1 / 4, 3 / 20]

/-- `witnessEllipsoidalParam` belongs to $\Theta$ for $(\theta_{\mathrm{lb}}, \theta_{\mathrm{ub}},
\xi) = (1/4, 3/4, 3/5)$. -/
theorem witnessEllipsoidalParam_mem_paramSet :
    witnessEllipsoidalParam ∈ ellipsoidalParamSet (1 / 4) (3 / 4) (3 / 5) := by
  rw [mem_ellipsoidalParamSet_iff]
  simp only [witnessEllipsoidalParam, WithLp.ofLp_toLp, mem_Icc, Matrix.cons_val]
  norm_num

private lemma witness_ellipse_lower_bound {x₀ x₁ : ℝ}
    (hell : 6 * x₀ ^ 2 + 6 * x₀ * x₁ + 5 * x₁ ^ 2 = 20) :
    (1 / 100 : ℝ) ≤
      (3 / 10) * x₀ ^ 2 - (1 / 4) * x₀ * x₁ - (11 / 20) * x₁ ^ 2 +
        (3 / 20) * x₀ * x₁ ^ 3 + (1 / 4) * x₁ ^ 4 +
        (1 / 2) * |(3 * x₀ + 5 * x₁) * x₀| - (1 / 100) * |3 * x₀ + 5 * x₁| := by
  have hx₁_sq_le : x₁ ^ 2 ≤ 40 / 7 := by nlinarith [sq_nonneg (x₀ + (1 / 2 : ℝ) * x₁)]
  have hx₀_sq_le : x₀ ^ 2 ≤ 100 / 21 := by nlinarith [sq_nonneg (x₁ + (3 / 5 : ℝ) * x₀)]
  have hlin_abs : |3 * x₀ + 5 * x₁| ≤ 20 := by
    have hsq_lin : (3 * x₀ + 5 * x₁) ^ 2 ≤ 400 := by nlinarith [sq_nonneg (3 * x₀ - 2 * x₁)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  by_cases hsign : 0 ≤ (3 * x₀ + 5 * x₁) * x₀
  · rw [abs_of_nonneg hsign]
    by_cases hx01 : 0 ≤ x₀ * x₁
    · have hquart_nn : 0 ≤ (3 / 20) * x₀ * x₁ ^ 3 + (1 / 4) * x₁ ^ 4 := by
        have hfac : (3 / 20) * x₀ * x₁ ^ 3 + (1 / 4) * x₁ ^ 4 =
            (3 / 20) * (x₀ * x₁) * x₁ ^ 2 + (1 / 4) * (x₁ ^ 2) ^ 2 := by ring
        rw [hfac]; nlinarith [sq_nonneg x₁, sq_nonneg (x₁ ^ 2)]
      by_cases hx₁_3 : 3 ≤ x₁ ^ 2
      · have hx₁_4 : 3 * x₁ ^ 2 ≤ (x₁ ^ 2) ^ 2 := by nlinarith
        nlinarith [sq_nonneg x₀]
      · push Not at hx₁_3
        have hquad_pos : (3 / 2 : ℝ) ≤ (9 / 5) * x₀ ^ 2 + (9 / 4) * x₀ * x₁ := by
          nlinarith [sq_nonneg x₀]
        have hquart_min : -(121 / 400 : ℝ) ≤ -(11 / 20) * x₁ ^ 2 + (1 / 4) * x₁ ^ 4 := by
          nlinarith [sq_nonneg (x₁ ^ 2 - (11 / 10 : ℝ))]
        have hcross_nn : 0 ≤ (3 / 20) * x₀ * x₁ ^ 3 := by
          have hc : (3 / 20) * x₀ * x₁ ^ 3 = (3 / 20) * (x₀ * x₁) * x₁ ^ 2 := by ring
          rw [hc]; exact mul_nonneg (mul_nonneg (by norm_num) hx01) (sq_nonneg x₁)
        nlinarith
    · push Not at hx01
      have hx₀_sq_ge : -(5 / 3 : ℝ) * x₀ * x₁ ≤ x₀ ^ 2 := by nlinarith
      have hquart : -(9 / 400 : ℝ) * x₀ ^ 2 * x₁ ^ 2 ≤
          (3 / 20) * x₀ * x₁ ^ 3 + (1 / 4) * x₁ ^ 4 := by
        nlinarith [sq_nonneg (x₁ * (x₁ + (3 / 10 : ℝ) * x₀))]
      have hquart_sub : -(9 / 400 : ℝ) * (100 / 21) * x₁ ^ 2 ≤
          (3 / 20) * x₀ * x₁ ^ 3 + (1 / 4) * x₁ ^ 4 := by
        have hp : x₀ ^ 2 * x₁ ^ 2 ≤ (100 / 21) * x₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hx₀_sq_le (sq_nonneg x₁)
        nlinarith
      have hquad_id : (9 / 5 : ℝ) * x₀ ^ 2 + (9 / 4) * x₀ * x₁ =
          (27 / 40) * (x₀ ^ 2 + (5 / 3) * x₀ * x₁) +
            (3 / 16) * (6 * x₀ ^ 2 + 6 * x₀ * x₁ + 5 * x₁ ^ 2) - (15 / 16) * x₁ ^ 2 := by ring
      have hquad_lb : (15 / 4 : ℝ) - (15 / 16) * x₁ ^ 2 ≤
          (9 / 5) * x₀ ^ 2 + (9 / 4) * x₀ * x₁ := by nlinarith
      have hpoly_lb : (15 / 10 : ℝ) ≤
          (15 / 4) - (15 / 16) * x₁ ^ 2 - (11 / 20) * x₁ ^ 2 -
            (9 / 400) * (100 / 21) * x₁ ^ 2 + (1 / 4) * x₁ ^ 4 := by
        nlinarith [sq_nonneg (x₁ ^ 2 - (119 / 40 : ℝ))]
      nlinarith
  · push Not at hsign
    rw [abs_of_neg hsign]
    have hx01_neg : x₀ * x₁ ≤ -(3 / 5 : ℝ) * x₀ ^ 2 := by nlinarith
    have hx01_ge : -(5 / 3 : ℝ) * x₁ ^ 2 ≤ x₀ * x₁ := by
      by_cases hx₁ : 0 ≤ x₁
      · have hx₀_le : x₀ ≤ 0 := by nlinarith [sq_nonneg x₀]
        have h35 : 0 ≤ 3 * x₀ + 5 * x₁ := by nlinarith
        nlinarith
      · push Not at hx₁
        have hx₀_ge : 0 ≤ x₀ := by nlinarith [sq_nonneg x₀]
        have h35 : 3 * x₀ + 5 * x₁ ≤ 0 := by nlinarith
        nlinarith
    have hquart_nn : 0 ≤ (3 / 20) * x₀ * x₁ ^ 3 + (1 / 4) * x₁ ^ 4 := by
      have hfactor : (3 / 20) * x₀ * x₁ ^ 3 + (1 / 4) * x₁ ^ 4 =
          (1 / 20) * x₁ ^ 2 * (3 * (x₀ * x₁) + 5 * x₁ ^ 2) := by ring
      rw [hfactor]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg x₁)) (by linarith)
    have hx₁_ge : 12 / 7 ≤ x₁ ^ 2 := by nlinarith
    have hneg_x01 : 5 - (5 / 4 : ℝ) * x₁ ^ 2 ≤ -x₀ * x₁ := by nlinarith
    have hbase : (15 / 10 : ℝ) ≤
        -4 - (31 / 20) * x₀ * x₁ + (9 / 20) * x₁ ^ 2 + (1 / 4) * x₁ ^ 4 := by
      by_cases hx₁_4 : x₁ ^ 2 ≤ 4
      · nlinarith [sq_nonneg (x₁ ^ 2 - (119 / 40 : ℝ))]
      · push Not at hx₁_4; nlinarith [sq_nonneg (x₁ ^ 2 - 4)]
    have hquad_eq : (3 / 10) * x₀ ^ 2 - (1 / 4) * x₀ * x₁ - (11 / 20) * x₁ ^ 2 -
        (1 / 2) * ((3 * x₀ + 5 * x₁) * x₀) =
        -4 - (31 / 20) * x₀ * x₁ + (9 / 20) * x₁ ^ 2 -
          (1 / 5) * (6 * x₀ ^ 2 + 6 * x₀ * x₁ + 5 * x₁ ^ 2 - 20) := by ring
    nlinarith

/-- On the entire boundary ellipse $b(x, \theta_0) = 0$ at $\theta_0 = (3/10, 1/4, 3/20)$, the
worst-case barrier derivative is strictly bounded below by $1/100 > 0$ for $u_{\max} = 5$,
$M_\epsilon = 1/10$. -/
theorem ellipsoidalCBF_witness_maxMinBarrierRate_ge {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ zeroLevelSet (ellipsoidalCBF witnessEllipsoidalParam)) :
    (1 / 100 : ℝ) ≤
      maxMinBarrierRate uncertainVdpSystem
        (uncertainVdpControlConstraint 5 (by norm_num)).controlSet (1 / 10)
        (ellipsoidalCBF witnessEllipsoidalParam) x := by
  rw [mem_zeroLevelSet_iff, ellipsoidalCBF_eq] at hx
  have hw0 : WithLp.ofLp witnessEllipsoidalParam 0 = 3 / 10 := by simp [witnessEllipsoidalParam]
  have hw1 : WithLp.ofLp witnessEllipsoidalParam 1 = 1 / 4 := by simp [witnessEllipsoidalParam]
  have hw2 : WithLp.ofLp witnessEllipsoidalParam 2 = 3 / 20 := by simp [witnessEllipsoidalParam]
  rw [hw0, hw1, hw2] at hx
  have hell : 6 * (WithLp.ofLp x 0) ^ 2 + 6 * WithLp.ofLp x 0 * WithLp.ofLp x 1 +
      5 * (WithLp.ofLp x 1) ^ 2 = 20 := by linarith
  rw [ellipsoidalCBF_maxMinBarrierRate (by norm_num) (by norm_num), hw0, hw1, hw2]
  have hlin_abs :
      |((3 / 20 : ℝ) * WithLp.ofLp x 0 + (1 / 4 : ℝ) * WithLp.ofLp x 1) * WithLp.ofLp x 0| =
        (1 / 20 : ℝ) * |(3 * WithLp.ofLp x 0 + 5 * WithLp.ofLp x 1) * WithLp.ofLp x 0| := by
    have h1 : ((3 / 20 : ℝ) * WithLp.ofLp x 0 + (1 / 4 : ℝ) * WithLp.ofLp x 1) * WithLp.ofLp x 0 =
        (1 / 20 : ℝ) * ((3 * WithLp.ofLp x 0 + 5 * WithLp.ofLp x 1) * WithLp.ofLp x 0) := by ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
  have hlin_abs2 :
      |(3 / 20 : ℝ) * WithLp.ofLp x 0 + (1 / 4 : ℝ) * WithLp.ofLp x 1| =
        (1 / 20 : ℝ) * |3 * WithLp.ofLp x 0 + 5 * WithLp.ofLp x 1| := by
    have h2 : (3 / 20 : ℝ) * WithLp.ofLp x 0 + (1 / 4 : ℝ) * WithLp.ofLp x 1 =
        (1 / 20 : ℝ) * (3 * WithLp.ofLp x 0 + 5 * WithLp.ofLp x 1) := by ring
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
  rw [hlin_abs, hlin_abs2]
  have hlow := witness_ellipse_lower_bound hell
  linarith

private lemma contDiff_ellipsoidalCBF (θ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (ellipsoidalCBF θ) := by
  have heq : ellipsoidalCBF θ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 - (WithLp.ofLp θ 0 * (WithLp.ofLp x 0) ^ 2 +
        2 * WithLp.ofLp θ 2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 +
        WithLp.ofLp θ 1 * (WithLp.ofLp x 1) ^ 2) := funext (ellipsoidalCBF_eq θ)
  rw [heq]
  exact contDiff_const.sub (((contDiff_const.mul ((contDiff_coord 0).pow 2)).add
    ((contDiff_const.mul (contDiff_coord 0)).mul (contDiff_coord 1))).add
    (contDiff_const.mul ((contDiff_coord 1).pow 2)))

/-- Existence of an elliptical robust CBF on $\Theta$ ($[\theta_{\mathrm{lb}},
\theta_{\mathrm{ub}}] = [1/4, 3/4]$, $\xi = 3/5$) with strictly positive verification value
$V(\theta_0) > 0$ and strictly positive synthesis optimal value $V^\star > 0$ for $u_{\max} = 5$,
$M_\epsilon = 1/10$. -/
theorem exists_strictly_positive_ellipsoidalCBF :
    let U := (uncertainVdpControlConstraint 5 (by norm_num)).controlSet
    let Θ := ellipsoidalParamSet (1 / 4) (3 / 4) (3 / 5)
    (∃ θ ∈ Θ,
      0 < verificationValue uncertainVdpSystem U (1 / 10) ellipsoidalCBF θ ∧
      IsRobustCBF uncertainVdpSystem U (1 / 10) (ellipsoidalCBF θ)) ∧
    0 < synthesisValue uncertainVdpSystem U (1 / 10) ellipsoidalCBF Θ := by
  intro U Θ
  have hθ0_mem : witnessEllipsoidalParam ∈ Θ := witnessEllipsoidalParam_mem_paramSet
  have hne_zero : (zeroLevelSet (ellipsoidalCBF witnessEllipsoidalParam)).Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 2], ?_⟩
    rw [mem_zeroLevelSet_iff, ellipsoidalCBF_eq]; simp [witnessEllipsoidalParam]; norm_num
  have hV_ge : (1 / 100 : ℝ) ≤
      verificationValue uncertainVdpSystem U (1 / 10) ellipsoidalCBF witnessEllipsoidalParam := by
    rw [verificationValue_apply]
    refine le_csInf (hne_zero.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ellipsoidalCBF_witness_maxMinBarrierRate_ge hx
  have hV_pos : 0 <
      verificationValue uncertainVdpSystem U (1 / 10) ellipsoidalCBF witnessEllipsoidalParam :=
    lt_of_lt_of_le (by norm_num) hV_ge
  have hdet0 : 0 < ellipsoidDet witnessEllipsoidalParam :=
    ellipsoidDet_pos_of_mem_ellipsoidalParamSet (by norm_num) (by norm_num) (by norm_num) hθ0_mem
  have hθ0_0 : 0 < WithLp.ofLp witnessEllipsoidalParam 0 := by simp [witnessEllipsoidalParam]
  have hsys : Continuous uncertainVdpSystem.drift ∧ Continuous uncertainVdpSystem.controlMat ∧
      Continuous uncertainVdpSystem.disturbMat :=
    ⟨isPolynomialDynamics_uncertainVdpSystem.continuous_drift,
     isPolynomialDynamics_uncertainVdpSystem.continuous_controlMat,
     isPolynomialDynamics_uncertainVdpSystem.continuous_disturbMat⟩
  have hcbf0 : IsRobustCBF uncertainVdpSystem U (1 / 10)
      (ellipsoidalCBF witnessEllipsoidalParam) :=
    isRobustCBF_of_verificationValue_nonneg (contDiff_ellipsoidalCBF witnessEllipsoidalParam)
      (isCompact_safeSet_ellipsoidalCBF hθ0_0 hdet0) hsys
      (uncertainVdpControlConstraint 5 (by norm_num)).isCompact_controlSet
      (uncertainVdpControlConstraint 5 (by norm_num)).nonempty_controlSet
      (by norm_num) hV_pos.le
  refine ⟨⟨witnessEllipsoidalParam, hθ0_mem, hV_pos, hcbf0⟩, ?_⟩
  have hbdd_V :
      BddAbove ((verificationValue uncertainVdpSystem U (1 / 10) ellipsoidalCBF) '' Θ) := by
    refine ⟨(100 : ℝ), ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    have hdet : 0 < ellipsoidDet θ :=
      ellipsoidDet_pos_of_mem_ellipsoidalParamSet (by norm_num) (by norm_num) (by norm_num) hθ
    rcases mem_ellipsoidalParamSet_iff (1 / 4) (3 / 4) (3 / 5) θ |>.mp hθ with ⟨h0, h1, _⟩
    have hθ0_pos : 0 < WithLp.ofLp θ 0 := by linarith [h0.1]
    have hθ1_pos : 0 < WithLp.ofLp θ 1 := by linarith [h1.1]
    let y₀ : ℝ := 1 / Real.sqrt (WithLp.ofLp θ 1)
    let xPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y₀]
    have hy₀_sq : y₀ ^ 2 = 1 / WithLp.ofLp θ 1 := by
      dsimp only [y₀]; rw [div_pow, one_pow, Real.sq_sqrt hθ1_pos.le]
    have hy₀_nn : 0 ≤ y₀ := by dsimp only [y₀]; positivity
    have hy₀_le : y₀ ≤ 2 := by
      dsimp only [y₀]
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (WithLp.ofLp θ 1) := by
        rw [Real.le_sqrt (by norm_num) hθ1_pos.le]; linarith [h1.1]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hθ1_pos)]; linarith
    have hxPt : xPt ∈ zeroLevelSet (ellipsoidalCBF θ) := by
      rw [mem_zeroLevelSet_iff, ellipsoidalCBF_eq]
      have hxPt0 : WithLp.ofLp xPt 0 = 0 := by simp [xPt]
      have hxPt1 : WithLp.ofLp xPt 1 = y₀ := by simp [xPt]
      rw [hxPt0, hxPt1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        zero_add, sub_eq_zero]
      rw [hy₀_sq]; field_simp [hθ1_pos.ne']
    have hU_cpct : IsCompact U :=
      (uncertainVdpControlConstraint 5 (by norm_num)).isCompact_controlSet
    have hU_ne : U.Nonempty :=
      (uncertainVdpControlConstraint 5 (by norm_num)).nonempty_controlSet
    have hΦ := continuous_maxMinBarrierRate (contDiff_ellipsoidalCBF θ) hsys
      hU_cpct hU_ne ((by norm_num) : (0 : ℝ) ≤ 1 / 10)
    have hbdd_θ : BddBelow ((maxMinBarrierRate uncertainVdpSystem U (1 / 10)
        (ellipsoidalCBF θ)) '' zeroLevelSet (ellipsoidalCBF θ)) :=
      ((isCompact_zeroLevelSet (isCompact_safeSet_ellipsoidalCBF hθ0_pos hdet)
        (contDiff_ellipsoidalCBF θ).continuous).image hΦ).bddBelow
    have hle_pt : verificationValue uncertainVdpSystem U (1 / 10) ellipsoidalCBF θ ≤
        maxMinBarrierRate uncertainVdpSystem U (1 / 10) (ellipsoidalCBF θ) xPt :=
      csInf_le hbdd_θ ⟨xPt, hxPt, rfl⟩
    rw [ellipsoidalCBF_maxMinBarrierRate (by norm_num) (by norm_num)] at hle_pt
    have hxPt0 : WithLp.ofLp xPt 0 = 0 := by simp [xPt]
    have hxPt1 : WithLp.ofLp xPt 1 = y₀ := by simp [xPt]
    rw [hxPt0, hxPt1] at hle_pt
    simp only [mul_zero, zero_add, abs_zero] at hle_pt
    have hsub_nn : 0 ≤ (2 / 10 : ℝ) * |WithLp.ofLp θ 1 * y₀| :=
      mul_nonneg (by norm_num) (abs_nonneg _)
    have hy₀_2 : y₀ ^ 2 ≤ 4 := by nlinarith [sq_nonneg y₀]
    have hy₀_4 : y₀ ^ 4 ≤ 16 := by nlinarith [sq_nonneg (y₀ ^ 2)]
    have hdrift_ub :
        -2 * (WithLp.ofLp θ 2 * y₀) * y₀ -
          2 * (WithLp.ofLp θ 1 * y₀) * ((1 / 2 : ℝ) * (1 - y₀ ^ 2) * y₀) ≤ 100 := by
      have hθ2_sq : (WithLp.ofLp θ 2) ^ 2 ≤ 1 := by
        rcases mem_ellipsoidalParamSet_iff (1 / 4) (3 / 4) (3 / 5) θ |>.mp hθ with ⟨_, _, h2⟩
        nlinarith [h0.2, h1.2]
      have hθ2_abs : -2 * (WithLp.ofLp θ 2 * y₀) * y₀ ≤ 8 := by
        nlinarith [sq_nonneg (WithLp.ofLp θ 2 + y₀), sq_nonneg y₀]
      have hθ1_term : -2 * (WithLp.ofLp θ 1 * y₀) * ((1 / 2 : ℝ) * (1 - y₀ ^ 2) * y₀) =
          WithLp.ofLp θ 1 * y₀ ^ 4 - WithLp.ofLp θ 1 * y₀ ^ 2 := by ring
      nlinarith [h0.1, h0.2, h1.1, h1.2, sq_nonneg y₀]
    linarith
  rw [synthesisValue_apply]
  exact hV_pos.trans_le (le_csSup hbdd_V ⟨witnessEllipsoidalParam, hθ0_mem, rfl⟩)

end PositiveEllipsoidalCertificate

/-! ## 5. Smallest and Largest Ellipse Extremal Parameters -/

section ExtremalEllipses

/-- Minimum determinant bound on $\Theta$: $\det A(\theta) \ge (1 - \xi^2) \theta_{\mathrm{lb}}^2$,
attained at $\theta = (\theta_{\mathrm{lb}}, \theta_{\mathrm{lb}}, \xi \theta_{\mathrm{lb}})$
(corresponding to the largest ellipse). -/
theorem min_ellipsoidDet_on_paramSet {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) (hθ_lu : θ_lb ≤ θ_ub) (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1) :
    (∀ θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ, (1 - ξ ^ 2) * θ_lb ^ 2 ≤ ellipsoidDet θ) ∧
    ∃ θMin ∈ ellipsoidalParamSet θ_lb θ_ub ξ,
      ellipsoidDet θMin = (1 - ξ ^ 2) * θ_lb ^ 2 := by
  refine ⟨fun θ hθ ↦ ellipsoidDet_ge_of_mem_ellipsoidalParamSet hθ_lb hξ_pos hξ_lt hθ,
    WithLp.toLp 2 ![θ_lb, θ_lb, ξ * θ_lb], ?_, ?_⟩
  · rw [mem_ellipsoidalParamSet_iff]; simp [hθ_lu]; ring_nf; exact le_rfl
  · simp [ellipsoidDet_apply]; ring

/-- Maximum determinant bound on $\Theta$: $\det A(\theta) \le \theta_{\mathrm{ub}}^2$,
attained at $\theta = (\theta_{\mathrm{ub}}, \theta_{\mathrm{ub}}, 0)$
(corresponding to the smallest ellipse). -/
theorem max_ellipsoidDet_on_paramSet {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) (hθ_lu : θ_lb ≤ θ_ub) :
    (∀ θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ, ellipsoidDet θ ≤ θ_ub ^ 2) ∧
    ∃ θMax ∈ ellipsoidalParamSet θ_lb θ_ub ξ,
      ellipsoidDet θMax = θ_ub ^ 2 := by
  have hθ_ub_nn : 0 ≤ θ_ub := (hθ_lb.trans_le hθ_lu).le
  refine ⟨fun θ hθ ↦ ?_, WithLp.toLp 2 ![θ_ub, θ_ub, 0], ?_, ?_⟩
  · rcases mem_ellipsoidalParamSet_iff θ_lb θ_ub ξ θ |>.mp hθ with ⟨h0, h1, _⟩
    rw [ellipsoidDet_apply]
    nlinarith [h0.1, h0.2, h1.1, h1.2, sq_nonneg (WithLp.ofLp θ 2)]
  · rw [mem_ellipsoidalParamSet_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, mem_Icc, le_refl, and_true,
      Matrix.cons_val_one, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact ⟨hθ_lu, hθ_lu, by positivity⟩
  · simp [ellipsoidDet_apply, sq]

end ExtremalEllipses

/-! ## 6. Explicit Variable Bounds and Archimedean Certificate (Appendix D) -/

private lemma trace_quadForm_sub_row_sq (θ : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidTrace θ *
        (WithLp.ofLp θ 0 * (WithLp.ofLp x 0) ^ 2 +
          2 * WithLp.ofLp θ 2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 +
          WithLp.ofLp θ 1 * (WithLp.ofLp x 1) ^ 2) -
        (WithLp.ofLp θ 2 * WithLp.ofLp x 0 + WithLp.ofLp θ 1 * WithLp.ofLp x 1) ^ 2 =
      (WithLp.ofLp θ 0 * WithLp.ofLp x 0 + WithLp.ofLp θ 2 * WithLp.ofLp x 1) ^ 2 +
        ellipsoidDet θ * ((WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2) := by
  rw [ellipsoidTrace_apply, ellipsoidDet_apply]; ring

private lemma scalar_zeta_sq_bound {uMax tr det x₀ u₀ ζ₀ s : ℝ}
    (hu : 0 < uMax) (hdet : 0 < det) (htr : 0 < tr)
    (hu_eq : u₀ ^ 2 = uMax ^ 2) (hstat : ζ₀ * (2 * u₀) = -2 * (s * x₀))
    (hx0_sq : x₀ ^ 2 ≤ tr / det) (hs_sq : s ^ 2 ≤ tr) :
    ζ₀ ^ 2 ≤ tr ^ 2 / (uMax ^ 2 * det) := by
  have hden_pos : 0 < uMax ^ 2 * det := mul_pos (sq_pos_of_pos hu) hdet
  rw [le_div_iff₀ hden_pos]
  have hsq_stat : (ζ₀ * (2 * u₀)) ^ 2 = (-2 * (s * x₀)) ^ 2 := congr_arg (fun t : ℝ ↦ t ^ 2) hstat
  have h4 : 4 * (ζ₀ ^ 2 * uMax ^ 2) = 4 * (x₀ ^ 2 * s ^ 2) := by
    calc 4 * (ζ₀ ^ 2 * uMax ^ 2) = (ζ₀ * (2 * u₀)) ^ 2 := by rw [mul_pow, mul_pow, hu_eq]; ring
      _ = (-2 * (s * x₀)) ^ 2 := hsq_stat
      _ = 4 * (x₀ ^ 2 * s ^ 2) := by ring
  have hzeta_u : ζ₀ ^ 2 * uMax ^ 2 = x₀ ^ 2 * s ^ 2 := by linarith
  have hx0_det : x₀ ^ 2 * det ≤ tr := (le_div_iff₀ hdet).mp hx0_sq
  calc ζ₀ ^ 2 * (uMax ^ 2 * det) = (ζ₀ ^ 2 * uMax ^ 2) * det := by ring
    _ = (x₀ ^ 2 * det) * s ^ 2 := by rw [hzeta_u]; ring
    _ ≤ tr * tr := mul_le_mul hx0_det hs_sq (sq_nonneg s) htr.le
    _ = tr ^ 2 := (sq tr).symm

/-- Explicit bounds on the lifted POP variables $(x, z, u^\star, \zeta^\star)$ on
$b(x, \theta) = 0$ for the elliptical robust CBF:
- $\|x\|^2 \le \frac{\theta_0 + \theta_1}{\theta_0 \theta_1 - \theta_2^2}$,
- $z^2 = \|L_J b(x, \theta)\|^2 \le 4 (\theta_0 + \theta_1)$,
- $(u_0^\star)^2 \le u_{\max}^2$,
- $(\zeta_0^\star)^2 \le
  \frac{(\theta_0 + \theta_1)^2}{u_{\max}^2 (\theta_0 \theta_1 - \theta_2^2)}$. -/
theorem uncertainVdp_ellipsoidal_bounds {θ_lb θ_ub ξ uMax : ℝ}
    (hθ_lb : 0 < θ_lb) (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1) (hu : 0 < uMax)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ)
    {y : LiftedVerificationState 2 1 1}
    (hy : isLiftedVerificationFeasible uncertainVdpSystem
      (uncertainVdpControlConstraint uMax hu) (ellipsoidalCBF θ) y) :
    ‖y.x‖ ^ 2 ≤ ellipsoidTrace θ / ellipsoidDet θ ∧
    y.z ^ 2 ≤ 4 * ellipsoidTrace θ ∧
    (WithLp.ofLp y.uStar 0) ^ 2 ≤ uMax ^ 2 ∧
    (WithLp.ofLp y.zetaStar 0) ^ 2 ≤
      (ellipsoidTrace θ) ^ 2 / (uMax ^ 2 * ellipsoidDet θ) := by
  have hdet : 0 < ellipsoidDet θ :=
    ellipsoidDet_pos_of_mem_ellipsoidalParamSet hθ_lb hξ_pos hξ_lt hθ
  have htr : 0 < ellipsoidTrace θ := ellipsoidTrace_pos_of_mem_ellipsoidalParamSet hθ_lb hθ
  rcases isLiftedVerificationFeasible_iff.mp hy with ⟨hz_sq, hbx, hkkt⟩
  rcases mem_controlKKTSet_iff.mp hkkt with ⟨hprim, _, hstat, hcomp⟩
  have hquad1 : WithLp.ofLp θ 0 * (WithLp.ofLp y.x 0) ^ 2 +
      2 * WithLp.ofLp θ 2 * WithLp.ofLp y.x 0 * WithLp.ofLp y.x 1 +
      WithLp.ofLp θ 1 * (WithLp.ofLp y.x 1) ^ 2 = 1 := by
    rw [ellipsoidalCBF_eq] at hbx; linarith
  have hx_bound : ‖y.x‖ ^ 2 ≤ ellipsoidTrace θ / ellipsoidDet θ := by
    have hid := ellipsoid_adjugate_trace_det_identity θ y.x
    rw [hquad1, one_mul] at hid
    let r2 : ℝ := (WithLp.ofLp y.x 0) ^ 2 + (WithLp.ofLp y.x 1) ^ 2
    have hdet_r4 : ellipsoidDet θ * r2 ^ 2 ≤ ellipsoidTrace θ * r2 := by
      nlinarith [sq_nonneg (WithLp.ofLp θ 2 * ((WithLp.ofLp y.x 0) ^ 2 - (WithLp.ofLp y.x 1) ^ 2) +
        (WithLp.ofLp θ 1 - WithLp.ofLp θ 0) * WithLp.ofLp y.x 0 * WithLp.ofLp y.x 1)]
    have hr2_le : r2 ≤ ellipsoidTrace θ / ellipsoidDet θ := by
      rw [le_div_iff₀ hdet]
      rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (WithLp.ofLp y.x 0))
        (sq_nonneg (WithLp.ofLp y.x 1))) with hr0 | hr_pos
      · have hr2_0 : r2 = 0 := hr0.symm; rw [hr2_0]; linarith
      · have hr2_pos : 0 < r2 := hr_pos; nlinarith
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, r2] using hr2_le
  have hrow_sq : (WithLp.ofLp θ 2 * WithLp.ofLp y.x 0 + WithLp.ofLp θ 1 * WithLp.ofLp y.x 1) ^ 2 ≤
      ellipsoidTrace θ := by
    have hid := trace_quadForm_sub_row_sq θ y.x
    rw [hquad1, mul_one] at hid
    have hsq_nn := sq_nonneg (WithLp.ofLp θ 0 * WithLp.ofLp y.x 0 +
      WithLp.ofLp θ 2 * WithLp.ofLp y.x 1)
    have hdet_nn : 0 ≤ ellipsoidDet θ *
        ((WithLp.ofLp y.x 0) ^ 2 + (WithLp.ofLp y.x 1) ^ 2) :=
      mul_nonneg hdet.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hz_bound : y.z ^ 2 ≤ 4 * ellipsoidTrace θ := by
    have hLJ : WithLp.ofLp (lieDerivDisturb uncertainVdpSystem (ellipsoidalCBF θ) y.x) 0 =
        -2 * (WithLp.ofLp θ 2 * WithLp.ofLp y.x 0 + WithLp.ofLp θ 1 * WithLp.ofLp y.x 1) := by
      rw [lieDerivDisturb_apply, WithLp.ofLp_toLp, fderiv_ellipsoidalCBF_apply]
      simp [uncertainVdpSystem_disturbMat_apply]
    have hnormJ_sq : ‖lieDerivDisturb uncertainVdpSystem (ellipsoidalCBF θ) y.x‖ ^ 2 =
        4 * (WithLp.ofLp θ 2 * WithLp.ofLp y.x 0 + WithLp.ofLp θ 1 * WithLp.ofLp y.x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, hLJ]
      ring
    rw [hz_sq, hnormJ_sq]; linarith
  have hu_bound : (WithLp.ofLp y.uStar 0) ^ 2 ≤ uMax ^ 2 := by
    have h0_u := hprim 0
    simp only [uncertainVdpControlConstraint, map_sub, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, sub_nonpos] at h0_u
    exact h0_u
  have hzeta_bound : (WithLp.ofLp y.zetaStar 0) ^ 2 ≤
      (ellipsoidTrace θ) ^ 2 / (uMax ^ 2 * ellipsoidDet θ) := by
    have hden_pos : 0 < uMax ^ 2 * ellipsoidDet θ := mul_pos (sq_pos_of_pos hu) hdet
    by_cases hzeta0 : WithLp.ofLp y.zetaStar 0 = 0
    · rw [hzeta0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact div_nonneg (sq_nonneg _) hden_pos.le
    · have hc0 := hcomp 0
      simp only [uncertainVdpControlConstraint, map_sub, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C] at hc0
      have hu_eq : (WithLp.ofLp y.uStar 0) ^ 2 = uMax ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left hzeta0)
      have hgrad0 : gradient (fun u : EuclideanSpace ℝ (Fin 1) ↦
          MvPolynomial.eval (WithLp.ofLp u)
            ((uncertainVdpControlConstraint uMax hu).conPoly 0)) y.uStar =
          (2 * WithLp.ofLp y.uStar 0) • EuclideanSpace.single 0 (1 : ℝ) := by
        have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦
            MvPolynomial.eval (WithLp.ofLp u)
              ((uncertainVdpControlConstraint uMax hu).conPoly 0)) =
            fun u : EuclideanSpace ℝ (Fin 1) ↦ (WithLp.ofLp u 0) ^ 2 - uMax ^ 2 := by
          ext u; simp [uncertainVdpControlConstraint]
        rw [heq]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
        have hp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ WithLp.ofLp u 0)
            (EuclideanSpace.proj (𝕜 := ℝ) 0) y.uStar :=
          (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
        refine ((hp.pow 2).sub_const (uMax ^ 2)).congr_fderiv ?_
        ext v; simp [PiLp.single_apply, PiLp.inner_apply, smul_eq_mul]
      rw [add_eq_zero_iff_neg_eq, neg_neg] at hstat
      have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ WithLp.ofLp z 0) hstat
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hgrad0,
        PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, mul_one, smul_eq_mul] at hcoord
      have hLg0 : WithLp.ofLp (lieDerivControl uncertainVdpSystem (ellipsoidalCBF θ) y.x) 0 =
          -2 * ((WithLp.ofLp θ 2 * WithLp.ofLp y.x 0 + WithLp.ofLp θ 1 * WithLp.ofLp y.x 1) *
            WithLp.ofLp y.x 0) := by
        rw [lieDerivControl_apply, WithLp.ofLp_toLp, fderiv_ellipsoidalCBF_apply]
        simp [uncertainVdpSystem_controlMat_apply]; ring
      have hstat0 : WithLp.ofLp y.zetaStar 0 * (2 * WithLp.ofLp y.uStar 0) =
          -2 * ((WithLp.ofLp θ 2 * WithLp.ofLp y.x 0 + WithLp.ofLp θ 1 * WithLp.ofLp y.x 1) *
            WithLp.ofLp y.x 0) := by linarith
      have hx0_sq : (WithLp.ofLp y.x 0) ^ 2 ≤ ellipsoidTrace θ / ellipsoidDet θ := by
        have hx_norm_eq : ‖y.x‖ ^ 2 = (WithLp.ofLp y.x 0) ^ 2 + (WithLp.ofLp y.x 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (WithLp.ofLp y.x 1)]
      exact scalar_zeta_sq_bound hu hdet htr hu_eq hstat0 hx0_sq hrow_sq
  exact ⟨hx_bound, hz_bound, hu_bound, hzeta_bound⟩

/-- Uniform Archimedean norm-squared bound $M_y$ over $\Theta$ for the lifted single-level POP
of the uncertain Van der Pol oscillator with elliptical robust CBF: every feasible $y$ satisfies
$\sum_{i} y_i^2 \le M_y$, and augmenting `toSemialgebraicPOP` with the redundant ball polynomial
$M_y - \sum_i X_i^2$ yields an Archimedean quadratic module (`IsArchimedeanQuadraticModule`)
without changing the feasible set. -/
theorem uncertainVdp_archimedean {θ_lb θ_ub ξ uMax M_ε : ℝ}
    (hθ_lb : 0 < θ_lb) (hθ_lu : θ_lb ≤ θ_ub) (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1) (hu : 0 < uMax) :
    let M_y : ℝ :=
      2 * θ_ub / ((1 - ξ ^ 2) * θ_lb ^ 2) + 8 * θ_ub + uMax ^ 2 +
        4 * θ_ub ^ 2 / (uMax ^ 2 * (1 - ξ ^ 2) * θ_lb ^ 2)
    0 ≤ M_y ∧
    ∀ θ ∈ ellipsoidalParamSet θ_lb θ_ub ξ,
      let P := toSemialgebraicPOP uncertainVdpDriftPoly uncertainVdpControlPoly
        uncertainVdpDisturbPoly (uncertainVdpControlConstraint uMax hu) M_ε
        (ellipsoidalCBFPoly θ)
      let P_arch : Optimization.SumOfSquares.SemialgebraicPOP
          (LiftedVar 2 1 1) (Unit ⊕ Unit ⊕ Fin 1 ⊕ Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Unit) :=
        { obj := P.obj,
          eqCon := P.eqCon,
          ineqCon := Sum.elim P.ineqCon
            (fun _ ↦ MvPolynomial.C M_y - ∑ idx : LiftedVar 2 1 1, MvPolynomial.X idx ^ 2) }
      (∀ v ∈ P.popFeasibleSet, ∑ idx : LiftedVar 2 1 1, (v idx) ^ 2 ≤ M_y) ∧
      P_arch.popFeasibleSet = P.popFeasibleSet ∧
      P_arch.popQuadraticModule.IsArchimedeanQuadraticModule := by
  intro M_y
  have hθ_ub : 0 < θ_ub := hθ_lb.trans_le hθ_lu
  have h1mξ : 0 < 1 - ξ ^ 2 := by nlinarith
  have hdet_min_pos : 0 < (1 - ξ ^ 2) * θ_lb ^ 2 := mul_pos h1mξ (sq_pos_of_pos hθ_lb)
  have hMy_nn : 0 ≤ M_y := by dsimp only [M_y]; positivity
  refine ⟨hMy_nn, fun θ hθ ↦ ?_⟩
  intro P P_arch
  have hdet_ge : (1 - ξ ^ 2) * θ_lb ^ 2 ≤ ellipsoidDet θ :=
    ellipsoidDet_ge_of_mem_ellipsoidalParamSet hθ_lb hξ_pos hξ_lt hθ
  have hdet_pos : 0 < ellipsoidDet θ := hdet_min_pos.trans_le hdet_ge
  rcases mem_ellipsoidalParamSet_iff θ_lb θ_ub ξ θ |>.mp hθ with ⟨h0, h1, _⟩
  have htr_le : ellipsoidTrace θ ≤ 2 * θ_ub := by rw [ellipsoidTrace_apply]; linarith [h0.2, h1.2]
  have htr_nn : 0 ≤ ellipsoidTrace θ := (ellipsoidTrace_pos_of_mem_ellipsoidalParamSet hθ_lb hθ).le
  have hbound_v : ∀ v ∈ P.popFeasibleSet, ∑ idx : LiftedVar 2 1 1, (v idx) ^ 2 ≤ M_y := by
    intro v hv
    have hy : isLiftedVerificationFeasible uncertainVdpSystem
        (uncertainVdpControlConstraint uMax hu) (ellipsoidalCBF θ)
        (LiftedVerificationState.ofVec v) := by
      have hm := (mem_toSemialgebraicPOP_popFeasibleSet_iff
        eval_uncertainVdpControlPoly eval_uncertainVdpDisturbPoly
        (uncertainVdpControlConstraint uMax hu) M_ε (ellipsoidalCBFPoly θ) v).mp hv
      have heq_fn : (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) (ellipsoidalCBFPoly θ)) =
          ellipsoidalCBF θ := funext (eval_ellipsoidalCBFPoly θ)
      rwa [heq_fn] at hm
    obtain ⟨hx_b, hz_b, hu_b, hzeta_b⟩ :=
      uncertainVdp_ellipsoidal_bounds hθ_lb hξ_pos hξ_lt hu hθ hy
    have hsum_eq : ∑ idx : LiftedVar 2 1 1, (v idx) ^ 2 =
        ‖(LiftedVerificationState.ofVec v).x‖ ^ 2 + (LiftedVerificationState.ofVec v).z ^ 2 +
          (WithLp.ofLp (LiftedVerificationState.ofVec v).uStar 0) ^ 2 +
          (WithLp.ofLp (LiftedVerificationState.ofVec v).zetaStar 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
      have hx0 : WithLp.ofLp (LiftedVerificationState.ofVec v).x 0 = v (Sum.inl 0) := rfl
      have hx1 : WithLp.ofLp (LiftedVerificationState.ofVec v).x 1 = v (Sum.inl 1) := rfl
      have hz0 : (LiftedVerificationState.ofVec v).z = v (Sum.inr (Sum.inl default)) := rfl
      have hu0 : WithLp.ofLp (LiftedVerificationState.ofVec v).uStar 0 =
          v (Sum.inr (Sum.inr (Sum.inl 0))) := rfl
      have hzeta0 : WithLp.ofLp (LiftedVerificationState.ofVec v).zetaStar 0 =
          v (Sum.inr (Sum.inr (Sum.inr 0))) := rfl
      rw [hx0, hx1, hz0, hu0, hzeta0]; ring
    have hx_uni : ellipsoidTrace θ / ellipsoidDet θ ≤ 2 * θ_ub / ((1 - ξ ^ 2) * θ_lb ^ 2) :=
      div_le_div₀ (by positivity) htr_le hdet_min_pos hdet_ge
    have hzeta_uni : (ellipsoidTrace θ) ^ 2 / (uMax ^ 2 * ellipsoidDet θ) ≤
        4 * θ_ub ^ 2 / (uMax ^ 2 * (1 - ξ ^ 2) * θ_lb ^ 2) := by
      have htr_sq : (ellipsoidTrace θ) ^ 2 ≤ 4 * θ_ub ^ 2 := by nlinarith
      have hden_ge : uMax ^ 2 * (1 - ξ ^ 2) * θ_lb ^ 2 ≤ uMax ^ 2 * ellipsoidDet θ := by
        nlinarith [sq_pos_of_pos hu]
      exact div_le_div₀ (by positivity) htr_sq (by positivity) hden_ge
    rw [hsum_eq]; dsimp only [M_y]; linarith
  refine ⟨hbound_v, ?_, ?_⟩
  · ext v
    rw [Optimization.SumOfSquares.SemialgebraicPOP.mem_popFeasibleSet_iff,
      Optimization.SumOfSquares.SemialgebraicPOP.mem_popFeasibleSet_iff]
    refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨heq, fun j ↦ hineq (Sum.inl j)⟩,
      fun ⟨heq, hineq⟩ ↦ ⟨heq, ?_⟩⟩
    rintro (j | ⟨⟩)
    · exact hineq j
    · simp only [P_arch, Sum.elim_inr, map_sub, MvPolynomial.eval_C, map_sum, map_pow,
        MvPolynomial.eval_X, sub_nonneg]
      exact hbound_v v
        ((Optimization.SumOfSquares.SemialgebraicPOP.mem_popFeasibleSet_iff).mpr ⟨heq, hineq⟩)
  · rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
    have hqm : P_arch.popQuadraticModule.IsQuadraticModule := by
      rw [Optimization.SumOfSquares.SemialgebraicPOP.popQuadraticModule_def]
      exact AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
    refine ⟨hqm, ⌈M_y⌉₊, ?_⟩
    have hball_mem :
        MvPolynomial.C M_y - ∑ idx : LiftedVar 2 1 1, MvPolynomial.X idx ^ 2 ∈
          P_arch.popQuadraticModule := by
      rw [Optimization.SumOfSquares.SemialgebraicPOP.popQuadraticModule_def]
      exact AddSubmonoid.subset_quadraticModuleClosure _
        (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_range_self (Sum.inr ()))))
    have hdiff_nn : 0 ≤ (⌈M_y⌉₊ : ℝ) - M_y := sub_nonneg.mpr (Nat.le_ceil M_y)
    have hconst_mem : MvPolynomial.C ((⌈M_y⌉₊ : ℝ) - M_y) ∈ P_arch.popQuadraticModule := by
      have hsq_c : (MvPolynomial.C ((⌈M_y⌉₊ : ℝ) - M_y) : MvPolynomial (LiftedVar 2 1 1) ℝ) =
          (MvPolynomial.C (Real.sqrt ((⌈M_y⌉₊ : ℝ) - M_y))) ^ 2 := by
        rw [← map_pow, Real.sq_sqrt hdiff_nn]
      rw [hsq_c]; exact hqm.sq_mem _
    have hsplit : ((⌈M_y⌉₊ : ℕ) : MvPolynomial (LiftedVar 2 1 1) ℝ) -
        ∑ idx : LiftedVar 2 1 1, MvPolynomial.X idx ^ 2 =
        MvPolynomial.C ((⌈M_y⌉₊ : ℝ) - M_y) +
          (MvPolynomial.C M_y - ∑ idx : LiftedVar 2 1 1, MvPolynomial.X idx ^ 2) := by
      rw [map_sub, map_natCast]; ring
    rw [hsplit]; exact P_arch.popQuadraticModule.add_mem hconst_mem hball_mem

/-! ## 7. Three-Dimensional Ellipsoidal Parameter-Space Moments (Appendix E.2) -/

/-- Exact three-dimensional moment integral over the elliptical parameter set $\Theta$:
$$\int_{\theta_{\mathrm{lb}}}^{\theta_{\mathrm{ub}}}
  \int_{\theta_{\mathrm{lb}}}^{\theta_{\mathrm{ub}}}
  \left(\int_{-\xi\sqrt{\theta_1\theta_2}}^{\xi\sqrt{\theta_1\theta_2}}
    \theta_3^{\beta_3}\,d\theta_3\right)
  \theta_1^{\beta_1}\theta_2^{\beta_2}\,d\theta_2\,d\theta_1 =
  \frac{\xi^{\beta_3+1}(1 - (-1)^{\beta_3+1})}{\beta_3+1} \cdot
  \frac{\theta_{\mathrm{ub}}^{\tilde{\beta}_1} -
    \theta_{\mathrm{lb}}^{\tilde{\beta}_1}}{\tilde{\beta}_1} \cdot
  \frac{\theta_{\mathrm{ub}}^{\tilde{\beta}_2} -
    \theta_{\mathrm{lb}}^{\tilde{\beta}_2}}{\tilde{\beta}_2},$$
where $\tilde{\beta}_i = \beta_i + 1 + \frac{\beta_3 + 1}{2}$. -/
theorem uncertainVdp_ellipsoidal_moment {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) (hθ_lu : θ_lb < θ_ub) (_hξ_pos : 0 < ξ)
    (β₁ β₂ β₃ : ℕ) :
    let β₁Tilde : ℝ := (β₁ : ℝ) + 1 + ((β₃ : ℝ) + 1) / 2
    let β₂Tilde : ℝ := (β₂ : ℝ) + 1 + ((β₃ : ℝ) + 1) / 2
    (∫ θ₁ in θ_lb..θ_ub, ∫ θ₂ in θ_lb..θ_ub,
      (∫ θ₃ in (-ξ * Real.sqrt (θ₁ * θ₂))..(ξ * Real.sqrt (θ₁ * θ₂)), θ₃ ^ β₃) *
        θ₁ ^ β₁ * θ₂ ^ β₂) =
      (ξ ^ (β₃ + 1) * (1 - (-1 : ℝ) ^ (β₃ + 1)) / ((β₃ : ℝ) + 1)) *
        ((θ_ub ^ β₁Tilde - θ_lb ^ β₁Tilde) / β₁Tilde) *
        ((θ_ub ^ β₂Tilde - θ_lb ^ β₂Tilde) / β₂Tilde) := by
  intro β₁Tilde β₂Tilde
  have hβ₁_nn : (0 : ℝ) ≤ (β₁ : ℝ) := Nat.cast_nonneg β₁
  have hβ₂_nn : (0 : ℝ) ≤ (β₂ : ℝ) := Nat.cast_nonneg β₂
  have hβ₃_nn : (0 : ℝ) ≤ (β₃ : ℝ) := Nat.cast_nonneg β₃
  have hinner : ∀ (θ₁ θ₂ : ℝ), 0 ≤ θ₁ → 0 ≤ θ₂ →
      (∫ θ₃ in (-ξ * Real.sqrt (θ₁ * θ₂))..(ξ * Real.sqrt (θ₁ * θ₂)), θ₃ ^ β₃) *
        θ₁ ^ β₁ * θ₂ ^ β₂ =
      (ξ ^ (β₃ + 1) * (1 - (-1 : ℝ) ^ (β₃ + 1)) / ((β₃ : ℝ) + 1)) *
        (θ₁ ^ (β₁Tilde - 1) * θ₂ ^ (β₂Tilde - 1)) := by
    intro θ₁ θ₂ hθ₁ hθ₂
    rw [integral_pow]
    have hneg_pow : (-ξ * Real.sqrt (θ₁ * θ₂)) ^ (β₃ + 1) =
        (-1 : ℝ) ^ (β₃ + 1) * (ξ * Real.sqrt (θ₁ * θ₂)) ^ (β₃ + 1) := by
      have hrew : -ξ * Real.sqrt (θ₁ * θ₂) = (-1 : ℝ) * (ξ * Real.sqrt (θ₁ * θ₂)) := by ring
      rw [hrew, mul_pow]
    have hsqrt_pow : (ξ * Real.sqrt (θ₁ * θ₂)) ^ (β₃ + 1) =
        ξ ^ (β₃ + 1) * (θ₁ ^ (((β₃ : ℝ) + 1) / 2) * θ₂ ^ (((β₃ : ℝ) + 1) / 2)) := by
      rw [mul_pow, Real.sqrt_mul hθ₁, mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (θ₁ ^ (1 / 2 : ℝ)), ← Real.rpow_natCast (θ₂ ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hθ₁, ← Real.rpow_mul hθ₂]
      push_cast; ring_nf
    have hrpow₁ : θ₁ ^ β₁ * θ₁ ^ (((β₃ : ℝ) + 1) / 2) = θ₁ ^ (β₁Tilde - 1) := by
      by_cases h0 : θ₁ = 0
      · subst h0
        have he1 : ((β₃ : ℝ) + 1) / 2 ≠ 0 := by linarith
        have he2 : β₁Tilde - 1 ≠ 0 := by dsimp only [β₁Tilde]; linarith
        simp [Real.zero_rpow he1, Real.zero_rpow he2]
      · have hpos : 0 < θ₁ := lt_of_le_of_ne hθ₁ (Ne.symm h0)
        rw [← Real.rpow_natCast θ₁ β₁, ← Real.rpow_add hpos]
        congr 1; dsimp only [β₁Tilde]; ring
    have hrpow₂ : θ₂ ^ β₂ * θ₂ ^ (((β₃ : ℝ) + 1) / 2) = θ₂ ^ (β₂Tilde - 1) := by
      by_cases h0 : θ₂ = 0
      · subst h0
        have he1 : ((β₃ : ℝ) + 1) / 2 ≠ 0 := by linarith
        have he2 : β₂Tilde - 1 ≠ 0 := by dsimp only [β₂Tilde]; linarith
        simp [Real.zero_rpow he1, Real.zero_rpow he2]
      · have hpos : 0 < θ₂ := lt_of_le_of_ne hθ₂ (Ne.symm h0)
        rw [← Real.rpow_natCast θ₂ β₂, ← Real.rpow_add hpos]
        congr 1; dsimp only [β₂Tilde]; ring
    rw [hneg_pow, hsqrt_pow]
    calc ((ξ ^ (β₃ + 1) * (θ₁ ^ (((β₃ : ℝ) + 1) / 2) * θ₂ ^ (((β₃ : ℝ) + 1) / 2)) -
            (-1 : ℝ) ^ (β₃ + 1) *
              (ξ ^ (β₃ + 1) * (θ₁ ^ (((β₃ : ℝ) + 1) / 2) * θ₂ ^ (((β₃ : ℝ) + 1) / 2)))) /
          ((β₃ : ℝ) + 1)) * θ₁ ^ β₁ * θ₂ ^ β₂
        = (ξ ^ (β₃ + 1) * (1 - (-1 : ℝ) ^ (β₃ + 1)) / ((β₃ : ℝ) + 1)) *
            ((θ₁ ^ β₁ * θ₁ ^ (((β₃ : ℝ) + 1) / 2)) *
              (θ₂ ^ β₂ * θ₂ ^ (((β₃ : ℝ) + 1) / 2))) := by ring
      _ = (ξ ^ (β₃ + 1) * (1 - (-1 : ℝ) ^ (β₃ + 1)) / ((β₃ : ℝ) + 1)) *
            (θ₁ ^ (β₁Tilde - 1) * θ₂ ^ (β₂Tilde - 1)) := by rw [hrpow₁, hrpow₂]
  have hgt₁ : -1 < β₁Tilde - 1 := by dsimp only [β₁Tilde]; linarith
  have hgt₂ : -1 < β₂Tilde - 1 := by dsimp only [β₂Tilde]; linarith
  have houter₁ : EqOn
      (fun θ₁ : ℝ ↦ ∫ θ₂ in θ_lb..θ_ub,
        (∫ θ₃ in (-ξ * Real.sqrt (θ₁ * θ₂))..(ξ * Real.sqrt (θ₁ * θ₂)), θ₃ ^ β₃) *
          θ₁ ^ β₁ * θ₂ ^ β₂)
      (fun θ₁ : ℝ ↦
        ((ξ ^ (β₃ + 1) * (1 - (-1 : ℝ) ^ (β₃ + 1)) / ((β₃ : ℝ) + 1)) *
          ((θ_ub ^ β₂Tilde - θ_lb ^ β₂Tilde) / β₂Tilde)) * θ₁ ^ (β₁Tilde - 1))
      (uIcc θ_lb θ_ub) := by
    intro θ₁ hθ₁_mem
    rw [uIcc_of_le hθ_lu.le] at hθ₁_mem
    have hθ₁_pos : 0 < θ₁ := hθ_lb.trans_le hθ₁_mem.1
    have hcongr : (∫ θ₂ in θ_lb..θ_ub,
        (∫ θ₃ in (-ξ * Real.sqrt (θ₁ * θ₂))..(ξ * Real.sqrt (θ₁ * θ₂)), θ₃ ^ β₃) *
          θ₁ ^ β₁ * θ₂ ^ β₂) =
        ∫ θ₂ in θ_lb..θ_ub,
          ((ξ ^ (β₃ + 1) * (1 - (-1 : ℝ) ^ (β₃ + 1)) / ((β₃ : ℝ) + 1)) * θ₁ ^ (β₁Tilde - 1)) *
            θ₂ ^ (β₂Tilde - 1) := by
      refine intervalIntegral.integral_congr fun θ₂ hθ₂_mem ↦ ?_
      rw [uIcc_of_le hθ_lu.le] at hθ₂_mem
      have hθ₂_pos : 0 < θ₂ := hθ_lb.trans_le hθ₂_mem.1
      rw [hinner θ₁ θ₂ hθ₁_pos.le hθ₂_pos.le]; ring
    dsimp only
    rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hgt₂)]
    have hexp₂ : β₂Tilde - 1 + 1 = β₂Tilde := sub_add_cancel _ _
    rw [hexp₂]; ring
  rw [intervalIntegral.integral_congr houter₁, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hgt₁)]
  have hexp₁ : β₁Tilde - 1 + 1 = β₁Tilde := sub_add_cancel _ _
  rw [hexp₁]; ring

/-- Vanishing of the three-dimensional ellipsoidal moment integral whenever $\beta_3$ is odd. -/
theorem uncertainVdp_ellipsoidal_moment_odd {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) (hθ_lu : θ_lb < θ_ub) (hξ_pos : 0 < ξ)
    (β₁ β₂ : ℕ) {β₃ : ℕ} (hodd : Odd β₃) :
    (∫ θ₁ in θ_lb..θ_ub, ∫ θ₂ in θ_lb..θ_ub,
      (∫ θ₃ in (-ξ * Real.sqrt (θ₁ * θ₂))..(ξ * Real.sqrt (θ₁ * θ₂)), θ₃ ^ β₃) *
        θ₁ ^ β₁ * θ₂ ^ β₂) = 0 := by
  rw [uncertainVdp_ellipsoidal_moment hθ_lb hθ_lu hξ_pos]
  have heven : Even (β₃ + 1) := hodd.add_one
  simp [heven.neg_one_pow]

/-- Simplified moment integral whenever $\beta_3 = 2 k$ is even ($\tilde{\beta}_i = \beta_i + k +
3/2$). -/
theorem uncertainVdp_ellipsoidal_moment_even {θ_lb θ_ub ξ : ℝ}
    (hθ_lb : 0 < θ_lb) (hθ_lu : θ_lb < θ_ub) (hξ_pos : 0 < ξ)
    (β₁ β₂ k : ℕ) :
    (∫ θ₁ in θ_lb..θ_ub, ∫ θ₂ in θ_lb..θ_ub,
      (∫ θ₃ in (-ξ * Real.sqrt (θ₁ * θ₂))..(ξ * Real.sqrt (θ₁ * θ₂)), θ₃ ^ (2 * k)) *
        θ₁ ^ β₁ * θ₂ ^ β₂) =
      (2 * ξ ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) *
        ((θ_ub ^ ((β₁ : ℝ) + (k : ℝ) + 3 / 2) - θ_lb ^ ((β₁ : ℝ) + (k : ℝ) + 3 / 2)) /
          ((β₁ : ℝ) + (k : ℝ) + 3 / 2)) *
        ((θ_ub ^ ((β₂ : ℝ) + (k : ℝ) + 3 / 2) - θ_lb ^ ((β₂ : ℝ) + (k : ℝ) + 3 / 2)) /
          ((β₂ : ℝ) + (k : ℝ) + 3 / 2)) := by
  rw [uncertainVdp_ellipsoidal_moment hθ_lb hθ_lu hξ_pos]
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hpow1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := hodd.neg_one_pow
  have hexp₁ : (β₁ : ℝ) + 1 + (2 * (k : ℝ) + 1) / 2 = (β₁ : ℝ) + (k : ℝ) + 3 / 2 := by ring
  have hexp₂ : (β₂ : ℝ) + 1 + (2 * (k : ℝ) + 1) / 2 = (β₂ : ℝ) + (k : ℝ) + 3 / 2 := by ring
  push_cast
  rw [hpow1, hexp₁, hexp₂]
  ring

end Papers.arxiv_2303_10081
