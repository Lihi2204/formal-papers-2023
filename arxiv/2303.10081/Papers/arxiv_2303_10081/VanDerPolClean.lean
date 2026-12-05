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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_10081.Reduction

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Clean Van der Pol Oscillator: Circular CBF Verification, Variable Bounds, and Moments

Formalization of the clean controlled Van der Pol oscillator benchmark (`arXiv:2303.10081`,
Section 4.1, Appendix B, and Appendix E.1):

1. **System and circular CBF (`eq:cleanvdpodynamics`, `eq:cleanvdpou`, `eq:cleanvdpocbf`)**:
   `cleanVdpSystem`, `isPolynomialDynamics_cleanVdpSystem`, `cleanVdpControlConstraint`,
   `isBoxConstraint_cleanVdpControlConstraint`, `circularCBF`, `circularCBFParam`, and
   `circularCBFPoly`.
2. **Lie derivatives and exact verification value function $V(\theta)$**:
   `cleanVdp_lieDerivDrift`, `cleanVdp_lieDerivControl`, `cleanVdp_lieDerivDisturb`,
   `cleanVdp_maxMinBarrierRate_eq`, and `cleanVdp_verificationValue_eq`.
3. **Exact verification values on $\Theta = [0, 2]$ with $u_{\max} = 5$**:
   `cleanVdp_verificationValue_zero` ($V(0) = 0$), `cleanVdp_verificationValue_one_tenth`
   ($V(1/10) = -9/100 < 0$ attained at $x^\star = (0, \pm\sqrt{1/10})$),
   `cleanVdp_verificationValue_eq_zero_of_one_le` ($V(\theta) = 0$ for all $\theta \ge 1$ when
   $u_{\max} \ge 1/2$, including $\theta = 11/10$), `cleanVdp_verificationValue_neg_of_mem_Ioo`
   ($V(\theta) \le -\theta(1-\theta) < 0$ for $0 < \theta < 1$), and
   `isRobustCBF_circularCBF_iff` (valid CBF iff $\theta = 0$ or $\theta \ge 1$).
4. **Explicit lifted POP variable bounds (`app:bound:y:cleanvdp`)**:
   `cleanVdp_lifted_bounds`, `cleanVdp_archimedean`, `cleanVdpPOP`, and
   `cleanVdpPOP_popInf_eq`.
5. **Exact univariate uniform moments (`sec:app:computemoments`, Eq. (32))**:
   `univariateUniformMoment`, `cleanVdp_uniform_moment`, and `cleanVdp_uniform_moment_zero_left`.

## Main declarations

* `cleanVdpSystem`, `isPolynomialDynamics_cleanVdpSystem`, `cleanVdpControlConstraint`,
  `isBoxConstraint_cleanVdpControlConstraint`, `circularCBF`, `circularCBFParam`,
  `circularCBFPoly`.
* `cleanVdp_lieDerivDrift`, `cleanVdp_lieDerivControl`, `cleanVdp_lieDerivDisturb`,
  `cleanVdp_maxMinBarrierRate_eq`, `cleanVdp_verificationValue_eq`.
* `cleanVdp_verificationValue_zero`, `cleanVdp_verificationValue_one_tenth`,
  `not_isRobustCBF_circularCBF_one_tenth`, `cleanVdp_verificationValue_eq_zero_of_one_le`,
  `cleanVdp_verificationValue_eleven_tenths`, `cleanVdp_verificationValue_neg_of_mem_Ioo`,
  `isRobustCBF_circularCBF_iff`.
* `cleanVdp_lifted_bounds`, `cleanVdp_archimedean`, `cleanVdpPOP`, `cleanVdpPOP_popInf_eq`.
* `univariateUniformMoment`, `cleanVdp_uniform_moment`, `cleanVdp_uniform_moment_zero_left`.

## Source correspondence

* `sections/experiments.tex`:
  `\label{eq:cleanvdpodynamics}` (`cleanVdpSystem`, `isPolynomialDynamics_cleanVdpSystem`);
  `\label{eq:cleanvdpou}` (`cleanVdpControlConstraint`,
  `isBoxConstraint_cleanVdpControlConstraint`); `\label{eq:cleanvdpocbf}` (`circularCBF`,
  `circularCBFParam`, `circularCBFPoly`); verification values at $u_{\max} = 5$, $\theta = 0$,
  $\theta = 0.1$, $\theta = 1.1$, $\theta \in (0, 1)$, and $\theta \ge 1$
  (`cleanVdp_verificationValue_eq`, `cleanVdp_verificationValue_zero`,
  `cleanVdp_verificationValue_one_tenth`, `not_isRobustCBF_circularCBF_one_tenth`,
  `cleanVdp_verificationValue_eq_zero_of_one_le`, `cleanVdp_verificationValue_eleven_tenths`,
  `cleanVdp_verificationValue_neg_of_mem_Ioo`, `isRobustCBF_circularCBF_iff`).
* `sections/appendix.tex`:
  `cleanVdp_lifted_bounds`, `cleanVdp_archimedean`, `cleanVdpPOP`, `cleanVdpPOP_popInf_eq`.
* `sections/appendix.tex`:
  `univariateUniformMoment`, `cleanVdp_uniform_moment`, `cleanVdp_uniform_moment_zero_left`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2303_10081

/-! ## 1. Clean Controlled Van der Pol System and Circular CBF -/

section SystemAndCBF

/-- Clean controlled Van der Pol oscillator dynamics on $\mathbb{R}^2$ ($m = 1, d = 0$):
$\dot{x}_1 = x_2$, $\dot{x}_2 = \frac{1}{2}(1 - x_2^2) x_2 - x_1 + x_1 u$, $J(x) = 0$. -/
@[expose] noncomputable def cleanVdpSystem : ControlAffineUncertainSystem 2 1 0 where
  drift x := WithLp.toLp 2 ![WithLp.ofLp x 1,
    (1 / 2 : ℝ) * (1 - (WithLp.ofLp x 1) ^ 2) * WithLp.ofLp x 1 - WithLp.ofLp x 0]
  controlMat x := Matrix.of fun i _ ↦ if i = 0 then 0 else WithLp.ofLp x 0
  disturbMat _ := 0

/-- Definitional unfolding of `cleanVdpSystem`. -/
theorem cleanVdpSystem_def :
    cleanVdpSystem =
      { drift := fun x ↦ WithLp.toLp 2 ![WithLp.ofLp x 1,
          (1 / 2 : ℝ) * (1 - (WithLp.ofLp x 1) ^ 2) * WithLp.ofLp x 1 - WithLp.ofLp x 0],
        controlMat := fun x ↦ Matrix.of fun i _ ↦ if i = 0 then 0 else WithLp.ofLp x 0,
        disturbMat := fun _ ↦ 0 } := rfl

/-- First drift coordinate of `cleanVdpSystem`. -/
@[simp, grind =]
theorem cleanVdpSystem_drift_zero (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.ofLp (cleanVdpSystem.drift x) 0 = WithLp.ofLp x 1 := rfl

/-- Second drift coordinate of `cleanVdpSystem`. -/
@[simp, grind =]
theorem cleanVdpSystem_drift_one (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.ofLp (cleanVdpSystem.drift x) 1 =
      (1 / 2 : ℝ) * (1 - (WithLp.ofLp x 1) ^ 2) * WithLp.ofLp x 1 - WithLp.ofLp x 0 := rfl

/-- Control matrix entries of `cleanVdpSystem`. -/
@[simp, grind =]
theorem cleanVdpSystem_controlMat_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (j : Fin 1) :
    cleanVdpSystem.controlMat x i j = if i = 0 then 0 else WithLp.ofLp x 0 := rfl

/-- Disturbance matrix entries of `cleanVdpSystem`. -/
@[simp, grind =]
theorem cleanVdpSystem_disturbMat_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (j : Fin 0) :
    cleanVdpSystem.disturbMat x i j = 0 := rfl

/-- Drift polynomial vector of `cleanVdpSystem`. -/
@[expose] noncomputable def cleanVdpDriftPoly : Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0 => MvPolynomial.X 1
  | 1 => MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X 1 ^ 2) * MvPolynomial.X 1 -
      MvPolynomial.X 0

/-- Control matrix polynomial entries of `cleanVdpSystem`. -/
@[expose] noncomputable def cleanVdpControlPoly : Fin 2 → Fin 1 → MvPolynomial (Fin 2) ℝ
  | 0, _ => 0
  | 1, _ => MvPolynomial.X 0

/-- Disturbance matrix polynomial entries of `cleanVdpSystem`. -/
@[expose] noncomputable def cleanVdpDisturbPoly : Fin 2 → Fin 0 → MvPolynomial (Fin 2) ℝ :=
  fun _ j ↦ Fin.elim0 j

/-- Evaluation of `cleanVdpDriftPoly` matches `cleanVdpSystem.drift`. -/
@[simp, grind =]
theorem eval_cleanVdpDriftPoly (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (WithLp.ofLp x) (cleanVdpDriftPoly i) =
      WithLp.ofLp (cleanVdpSystem.drift x) i := by
  fin_cases i <;> simp [cleanVdpDriftPoly]

/-- Evaluation of `cleanVdpControlPoly` matches `cleanVdpSystem.controlMat`. -/
@[simp, grind =]
theorem eval_cleanVdpControlPoly (i : Fin 2) (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (WithLp.ofLp x) (cleanVdpControlPoly i j) =
      cleanVdpSystem.controlMat x i j := by
  fin_cases i <;> fin_cases j <;> simp [cleanVdpControlPoly]

/-- Evaluation of `cleanVdpDisturbPoly` matches `cleanVdpSystem.disturbMat`. -/
@[simp, grind =]
theorem eval_cleanVdpDisturbPoly (i : Fin 2) (j : Fin 0) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (WithLp.ofLp x) (cleanVdpDisturbPoly i j) =
      cleanVdpSystem.disturbMat x i j :=
  Fin.elim0 j

/-- The clean Van der Pol system has polynomial dynamics (`IsPolynomialDynamics`). -/
theorem isPolynomialDynamics_cleanVdpSystem : IsPolynomialDynamics cleanVdpSystem :=
  ⟨fun i ↦ ⟨cleanVdpDriftPoly i, fun x ↦ (eval_cleanVdpDriftPoly i x).symm⟩,
   fun i j ↦ ⟨cleanVdpControlPoly i j, fun x ↦ (eval_cleanVdpControlPoly i j x).symm⟩,
   fun _ j ↦ Fin.elim0 j⟩

/-- Control constraint polynomial $c_{u, 0}(u) = u_0^2 - u_{\max}^2$. -/
@[expose] noncomputable def cleanVdpConPoly (uMax : ℝ) : MvPolynomial (Fin 1) ℝ :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C (uMax ^ 2)

/-- Pointwise evaluation of `cleanVdpConPoly`. -/
@[simp, grind =]
theorem eval_cleanVdpConPoly (uMax : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    MvPolynomial.eval (WithLp.ofLp u) (cleanVdpConPoly uMax) =
      (WithLp.ofLp u 0) ^ 2 - uMax ^ 2 := by
  simp [cleanVdpConPoly]

private lemma isCompact_cleanVdpControlSet (uMax : ℝ) (hu : 0 < uMax) :
    IsCompact {u : EuclideanSpace ℝ (Fin 1) |
      ∀ _i : Fin 1, MvPolynomial.eval (WithLp.ofLp u) (cleanVdpConPoly uMax) ≤ 0} := by
  have heq : {u : EuclideanSpace ℝ (Fin 1) |
      ∀ _i : Fin 1, MvPolynomial.eval (WithLp.ofLp u) (cleanVdpConPoly uMax) ≤ 0} =
      closedBall 0 uMax := by
    ext u
    simp only [mem_ofPred_eq, eval_cleanVdpConPoly, mem_closedBall, dist_zero_right]
    have hnorm : ‖u‖ = |WithLp.ofLp u 0| := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    constructor
    · intro h
      have h0 : (WithLp.ofLp u 0) ^ 2 ≤ uMax ^ 2 := sub_nonpos.mp (h 0)
      have habs_sq : |WithLp.ofLp u 0| ^ 2 ≤ uMax ^ 2 := by rw [sq_abs]; exact h0
      nlinarith [abs_nonneg (WithLp.ofLp u 0)]
    · intro h _
      have habs_sq : |WithLp.ofLp u 0| ^ 2 ≤ uMax ^ 2 := by nlinarith [abs_nonneg (WithLp.ofLp u 0)]
      rw [sq_abs] at habs_sq
      exact sub_nonpos.mpr habs_sq
  rw [heq]
  exact isCompact_closedBall 0 uMax

private lemma convexOn_cleanVdpConPoly (uMax : ℝ) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin 1) ↦
      MvPolynomial.eval (WithLp.ofLp u) (cleanVdpConPoly uMax)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have h0 : WithLp.ofLp (a • u + b • v) 0 = a * WithLp.ofLp u 0 + b * WithLp.ofLp v 0 := rfl
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, eval_cleanVdpConPoly, eval_cleanVdpConPoly,
    eval_cleanVdpConPoly, h0]
  have hid : (a * WithLp.ofLp u 0 + b * WithLp.ofLp v 0) ^ 2 - uMax ^ 2 =
      (a + b) * (a * ((WithLp.ofLp u 0) ^ 2 - uMax ^ 2) +
        b * ((WithLp.ofLp v 0) ^ 2 - uMax ^ 2)) -
      a * b * (WithLp.ofLp u 0 - WithLp.ofLp v 0) ^ 2 +
      ((a + b) ^ 2 - 1) * uMax ^ 2 := by
    ring
  rw [hid, hab]
  have hsq : 0 ≤ a * b * (WithLp.ofLp u 0 - WithLp.ofLp v 0) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Convex polynomial control constraint
$\mathbb{U} = \{u \in \mathbb{R} \mid u^2 - u_{\max}^2 \le 0\}$ for $u_{\max} > 0$. -/
noncomputable def cleanVdpControlConstraint (uMax : ℝ) (hu : 0 < uMax) :
    ConvexPolyControlConstraint 1 1 where
  conPoly := fun _ ↦ cleanVdpConPoly uMax
  isCompact := isCompact_cleanVdpControlSet uMax hu
  isConvex := fun _ ↦ convexOn_cleanVdpConPoly uMax
  exists_slater := ⟨0, fun _ ↦ by
    simp only [cleanVdpConPoly, WithLp.ofLp_zero, map_sub, map_pow, MvPolynomial.eval_X,
      Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, MvPolynomial.eval_C,
      zero_sub, Left.neg_neg_iff]
    exact sq_pos_of_pos hu⟩

/-- Membership characterization for `(cleanVdpControlConstraint uMax hu).controlSet`. -/
theorem mem_cleanVdpControlConstraint_controlSet_iff {uMax : ℝ} (hu : 0 < uMax)
    (u : EuclideanSpace ℝ (Fin 1)) :
    u ∈ (cleanVdpControlConstraint uMax hu).controlSet ↔ (WithLp.ofLp u 0) ^ 2 ≤ uMax ^ 2 := by
  simp [ConvexPolyControlConstraint.mem_controlSet_iff, cleanVdpControlConstraint]

/-- `cleanVdpControlConstraint uMax hu` is a 1D box constraint with half-width `uMax`. -/
theorem isBoxConstraint_cleanVdpControlConstraint {uMax : ℝ} (hu : 0 < uMax) :
    IsBoxConstraint (cleanVdpControlConstraint uMax hu) (fun _ ↦ uMax) := by
  rw [isBoxConstraint_iff]
  refine ⟨fun _ ↦ hu, fun i u ↦ ?_⟩
  fin_cases i
  simp [cleanVdpControlConstraint]

/-- Circular CBF candidate $b(x, \theta) = \theta - \|x\|^2 = \theta - (x_1^2 + x_2^2)$. -/
@[expose] def circularCBF (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  θ - ((WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2)

/-- Definitional unfolding of `circularCBF`. -/
theorem circularCBF_def (θ : ℝ) :
    circularCBF θ = fun x ↦ θ - ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := rfl

/-- Pointwise evaluation of `circularCBF`. -/
@[simp, grind =]
theorem circularCBF_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circularCBF θ x = θ - ((WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2) := rfl

/-- `circularCBF θ x` equals $\theta - \|x\|^2$. -/
theorem circularCBF_eq_sub_norm_sq (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circularCBF θ x = θ - ‖x‖ ^ 2 := by
  rw [circularCBF_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Parameterized circular CBF $b(x, \theta)$ with scalar parameter $\theta \in \mathbb{R}^1$. -/
@[expose] def circularCBFParam (θ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  circularCBF (WithLp.ofLp θ 0) x

/-- Definitional unfolding of `circularCBFParam`. -/
theorem circularCBFParam_def (θ : EuclideanSpace ℝ (Fin 1)) :
    circularCBFParam θ = circularCBF (WithLp.ofLp θ 0) := rfl

/-- Pointwise evaluation of `circularCBFParam`. -/
@[simp, grind =]
theorem circularCBFParam_apply (θ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    circularCBFParam θ x = circularCBF (WithLp.ofLp θ 0) x := rfl

/-- Polynomial representation of the circular CBF $b(x, \theta) = \theta - x_1^2 - x_2^2$. -/
@[expose] noncomputable def circularCBFPoly (θ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C θ - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)

/-- Evaluation of `circularCBFPoly` matches `circularCBF`. -/
@[simp, grind =]
theorem eval_circularCBFPoly (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (WithLp.ofLp x) (circularCBFPoly θ) = circularCBF θ x := by
  simp [circularCBFPoly, circularCBF_apply]

/-- Smoothness ($C^\infty$) of `circularCBF θ`. -/
theorem contDiff_circularCBF (θ : ℝ) : ContDiff ℝ ⊤ (circularCBF θ) := by
  have heq : circularCBF θ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      θ - ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ 2 +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) ^ 2) := rfl
  rw [heq]
  exact contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))

/-- Compactness of the safe set
$\mathcal{C}(\theta) = \{x \in \mathbb{R}^2 \mid \theta - \|x\|^2 \ge 0\}$. -/
theorem isCompact_safeSet_circularCBF (θ : ℝ) : IsCompact (safeSet (circularCBF θ)) := by
  refine isCompact_of_isClosed_isBounded (isClosed_safeSet (contDiff_circularCBF θ).continuous) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (max θ 0), fun x hx ↦ ?_⟩
  rw [mem_safeSet_iff, circularCBF_eq_sub_norm_sq] at hx
  refine Real.le_sqrt_of_sq_le ?_
  exact (sub_nonneg.mp hx).trans (le_max_left θ 0)

/-- Nonemptiness of the zero-level set $\partial\mathcal{C}(\theta) = \{x \mid \|x\|^2 = \theta\}$
whenever $0 \le \theta$. -/
theorem nonempty_zeroLevelSet_circularCBF {θ : ℝ} (hθ : 0 ≤ θ) :
    (zeroLevelSet (circularCBF θ)).Nonempty := by
  refine ⟨WithLp.toLp 2 ![Real.sqrt θ, 0], ?_⟩
  simp [mem_zeroLevelSet_iff, circularCBF_apply, Real.sq_sqrt hθ]

end SystemAndCBF

/-! ## 2. Lie Derivatives and Exact Verification Value Function $V(\theta)$ -/

section VerificationClosedForm

private lemma pderiv_zero_circularCBFPoly (θ : ℝ) :
    MvPolynomial.pderiv 0 (circularCBFPoly θ) = -2 * MvPolynomial.X 0 := by
  have h0 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
      1 := MvPolynomial.pderiv_X_self 0
  have h1 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
      0 := MvPolynomial.pderiv_X_of_ne (by decide)
  rw [circularCBFPoly, sq, sq, map_sub, map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_mul, h0, h1]
  ring

private lemma pderiv_one_circularCBFPoly (θ : ℝ) :
    MvPolynomial.pderiv 1 (circularCBFPoly θ) = -2 * MvPolynomial.X 1 := by
  have h0 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
      0 := MvPolynomial.pderiv_X_of_ne (by decide)
  have h1 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
      1 := MvPolynomial.pderiv_X_self 1
  rw [circularCBFPoly, sq, sq, map_sub, map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_mul, h0, h1]
  ring

/-- Drift Lie derivative $L_f b(x, \theta) = -x_2^2 (1 - x_2^2)$. -/
theorem cleanVdp_lieDerivDrift (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivDrift cleanVdpSystem (circularCBF θ) x =
      -(WithLp.ofLp x 1) ^ 2 * (1 - (WithLp.ofLp x 1) ^ 2) := by
  have hfn : circularCBF θ = fun y ↦ MvPolynomial.eval (WithLp.ofLp y) (circularCBFPoly θ) :=
    funext fun y ↦ (eval_circularCBFPoly θ y).symm
  rw [hfn, ← eval_polyLieDerivDrift (fun i y ↦ (eval_cleanVdpDriftPoly i y).symm)]
  simp only [polyLieDerivDrift_apply, Fin.sum_univ_two, pderiv_zero_circularCBFPoly,
    pderiv_one_circularCBFPoly, map_add, map_mul, map_neg, MvPolynomial.eval_ofNat,
    MvPolynomial.eval_X, eval_cleanVdpDriftPoly, cleanVdpSystem_drift_zero,
    cleanVdpSystem_drift_one]
  ring

/-- Control Lie derivative $L_g b(x, \theta) = -2 x_1 x_2$. -/
theorem cleanVdp_lieDerivControl (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.ofLp (lieDerivControl cleanVdpSystem (circularCBF θ) x) 0 =
      -2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 := by
  have hfn : circularCBF θ = fun y ↦ MvPolynomial.eval (WithLp.ofLp y) (circularCBFPoly θ) :=
    funext fun y ↦ (eval_circularCBFPoly θ y).symm
  rw [hfn, ← eval_polyLieDerivControl (fun i j y ↦ (eval_cleanVdpControlPoly i j y).symm)]
  simp only [polyLieDerivControl_apply, Fin.sum_univ_two, pderiv_zero_circularCBFPoly,
    pderiv_one_circularCBFPoly, map_add, map_mul, map_neg, MvPolynomial.eval_ofNat,
    MvPolynomial.eval_X, eval_cleanVdpControlPoly, cleanVdpSystem_controlMat_apply]
  norm_num; ring

/-- Disturbance Lie derivative $L_J b(x, \theta) = 0$. -/
theorem cleanVdp_lieDerivDisturb (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivDisturb cleanVdpSystem (circularCBF θ) x = 0 := by
  ext j; exact Fin.elim0 j

/-- Pointwise minimax barrier rate for the clean Van der Pol system with circular CBF:
$\max_{|u| \le u_{\max}} \dot{b}(x, \theta) = -x_2^2(1 - x_2^2) + 2 u_{\max} |x_1 x_2|$. -/
theorem cleanVdp_maxMinBarrierRate_eq {uMax : ℝ} (hu : 0 < uMax) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    maxMinBarrierRate cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
        (circularCBF θ) x =
      -(WithLp.ofLp x 1) ^ 2 * (1 - (WithLp.ofLp x 1) ^ 2) +
        2 * uMax * |WithLp.ofLp x 0 * WithLp.ofLp x 1| := by
  let C := cleanVdpControlConstraint uMax hu
  let w := lieDerivControl cleanVdpSystem (circularCBF θ) x
  have hM0 : (0 : ℝ) ≤ 0 := le_rfl
  have himg : ((fun u ↦ sInf ((fun ε ↦ barrierRate cleanVdpSystem (circularCBF θ) x u ε) ''
      disturbanceBall 0 0)) '' C.controlSet) =
      (OrderIso.addLeft (lieDerivDrift cleanVdpSystem (circularCBF θ) x)) ''
        ((fun u ↦ inner ℝ w u) '' C.controlSet) := by
    ext y
    simp only [mem_image, infDisturb_barrierRate_eq cleanVdpSystem hM0, OrderIso.addLeft_apply, w,
      zero_mul, sub_zero]
    exact ⟨fun ⟨u, huU, h⟩ ↦ ⟨_, ⟨u, huU, rfl⟩, h⟩, fun ⟨_, ⟨u, huU, rfl⟩, h⟩ ↦ ⟨u, huU, h⟩⟩
  have hbdd : BddAbove ((fun u ↦ inner ℝ w u) '' C.controlSet) :=
    (C.isCompact_controlSet.image
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id)).bddAbove
  have hsup_eq : sSup ((fun u ↦ inner ℝ w u) '' C.controlSet) =
      2 * uMax * |WithLp.ofLp x 0 * WithLp.ofLp x 1| := by
    have hinner_eq : ∀ u : EuclideanSpace ℝ (Fin 1),
        inner ℝ w u = (-2 * WithLp.ofLp x 0 * WithLp.ofLp x 1) * WithLp.ofLp u 0 := fun u ↦ by
      rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        RCLike.inner_apply, starRingEnd_apply, star_trivial, cleanVdp_lieDerivControl]
      ring
    refine le_antisymm ?_ ?_
    · refine csSup_le (C.nonempty_controlSet.image _) ?_
      rintro _ ⟨u, huU, rfl⟩
      dsimp only
      rw [hinner_eq u]
      have hu_bound : |WithLp.ofLp u 0| ≤ uMax := by
        have hsq : |WithLp.ofLp u 0| ^ 2 ≤ uMax ^ 2 := by
          rw [sq_abs]
          exact (mem_cleanVdpControlConstraint_controlSet_iff hu u).mp huU
        nlinarith [abs_nonneg (WithLp.ofLp u 0)]
      calc (-2 * WithLp.ofLp x 0 * WithLp.ofLp x 1) * WithLp.ofLp u 0
          ≤ |(-2 * WithLp.ofLp x 0 * WithLp.ofLp x 1) * WithLp.ofLp u 0| := le_abs_self _
        _ = (2 * |WithLp.ofLp x 0 * WithLp.ofLp x 1|) * |WithLp.ofLp u 0| := by
            rw [abs_mul, show -2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 =
              (-2) * (WithLp.ofLp x 0 * WithLp.ofLp x 1) by ring, abs_mul]
            norm_num
        _ ≤ (2 * |WithLp.ofLp x 0 * WithLp.ofLp x 1|) * uMax :=
            mul_le_mul_of_nonneg_left hu_bound (by positivity)
        _ = 2 * uMax * |WithLp.ofLp x 0 * WithLp.ofLp x 1| := by ring
    · let uSign : EuclideanSpace ℝ (Fin 1) :=
        WithLp.toLp 2 ![if 0 ≤ -2 * WithLp.ofLp x 0 * WithLp.ofLp x 1 then uMax else -uMax]
      have huSign_mem : uSign ∈ C.controlSet := by
        rw [mem_cleanVdpControlConstraint_controlSet_iff]
        dsimp only [uSign]
        split_ifs <;> simp
      refine le_trans ?_ (le_csSup hbdd ⟨uSign, huSign_mem, rfl⟩)
      dsimp only
      rw [hinner_eq uSign]
      dsimp only [uSign]
      split_ifs with hpos
      · simp only [Matrix.cons_val_zero]
        have habs : |WithLp.ofLp x 0 * WithLp.ofLp x 1| =
            -(WithLp.ofLp x 0 * WithLp.ofLp x 1) := abs_of_nonpos (by linarith)
        rw [habs]; linarith
      · simp only [Matrix.cons_val_zero]
        have habs : |WithLp.ofLp x 0 * WithLp.ofLp x 1| =
            WithLp.ofLp x 0 * WithLp.ofLp x 1 := abs_of_pos (by linarith)
        rw [habs]; linarith
  rw [maxMinBarrierRate_apply, himg,
    ← (OrderIso.addLeft (lieDerivDrift cleanVdpSystem (circularCBF θ) x)).map_csSup'
      (C.nonempty_controlSet.image _) hbdd,
    OrderIso.addLeft_apply, hsup_eq, cleanVdp_lieDerivDrift]

/-- Exact closed-form verification value function $V(\theta)$ for $u_{\max} > 0$:
$$V(\theta) = \inf \{ -\rho_2 (1 - \rho_2) + 2 u_{\max} \sqrt{\rho_1 \rho_2} \mid
0 \le \rho_1, \; 0 \le \rho_2, \; \rho_1 + \rho_2 = \theta \}.$$ -/
theorem cleanVdp_verificationValue_eq {uMax : ℝ} (hu : 0 < uMax) (θ : ℝ) :
    verificationValue cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
        circularCBFParam (WithLp.toLp 2 ![θ]) =
      sInf {val : ℝ | ∃ (ρ₁ ρ₂ : ℝ), 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₁ + ρ₂ = θ ∧
        val = -ρ₂ * (1 - ρ₂) + 2 * uMax * Real.sqrt (ρ₁ * ρ₂)} := by
  rw [verificationValue_apply, circularCBFParam_def]
  congr 1
  ext val
  simp only [Matrix.cons_val_zero, mem_image, mem_zeroLevelSet_iff, circularCBF_apply,
    sub_eq_zero, cleanVdp_maxMinBarrierRate_eq hu, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(WithLp.ofLp x 0) ^ 2, (WithLp.ofLp x 1) ^ 2, sq_nonneg _, sq_nonneg _, hx.symm, ?_⟩
    rw [← mul_pow, Real.sqrt_sq_eq_abs]
  · rintro ⟨ρ₁, ρ₂, hρ₁, hρ₂, hsum, rfl⟩
    refine ⟨WithLp.toLp 2 ![Real.sqrt ρ₁, Real.sqrt ρ₂], ?_, ?_⟩
    · simp [Real.sq_sqrt hρ₁, Real.sq_sqrt hρ₂, hsum]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt hρ₂]
      rw [← Real.sqrt_mul hρ₁, abs_of_nonneg (Real.sqrt_nonneg _)]

end VerificationClosedForm

/-! ## 3. Exact Verification Values on $\Theta = [0, 2]$ with $u_{\max} = 5$ -/

section ExactVerificationValues

/-- At $\theta = 0$, $V(0) = 0$ for every $u_{\max} > 0$. -/
theorem cleanVdp_verificationValue_zero {uMax : ℝ} (hu : 0 < uMax) :
    verificationValue cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
      circularCBFParam (WithLp.toLp 2 ![0]) = 0 := by
  rw [cleanVdp_verificationValue_eq hu 0]
  have hset : {val : ℝ | ∃ (ρ₁ ρ₂ : ℝ), 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₁ + ρ₂ = 0 ∧
      val = -ρ₂ * (1 - ρ₂) + 2 * uMax * Real.sqrt (ρ₁ * ρ₂)} = {0} := by
    ext val
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨ρ₁, ρ₂, hρ₁, hρ₂, hsum, rfl⟩
      have h1 : ρ₁ = 0 := by linarith
      have h2 : ρ₂ = 0 := by linarith
      simp [h1, h2]
    · rintro rfl
      exact ⟨0, 0, le_rfl, le_rfl, add_zero 0, by simp⟩
  rw [hset, csInf_singleton]

/-- At $\theta = 0$, the degenerate circular CBF $b(x, 0) = -\|x\|^2$ is a valid CBF. -/
theorem isRobustCBF_circularCBF_zero {uMax : ℝ} (hu : 0 < uMax) :
    IsRobustCBF cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
      (circularCBF 0) := by
  have hV : 0 ≤ verificationValue cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
      circularCBFParam (WithLp.toLp 2 ![0]) := by
    rw [cleanVdp_verificationValue_zero hu]
  exact isRobustCBF_of_verificationValue_nonneg ((contDiff_circularCBF 0).of_le le_top)
    (isCompact_safeSet_circularCBF 0)
    ⟨isPolynomialDynamics_cleanVdpSystem.continuous_drift,
     isPolynomialDynamics_cleanVdpSystem.continuous_controlMat,
     isPolynomialDynamics_cleanVdpSystem.continuous_disturbMat⟩
    (cleanVdpControlConstraint uMax hu).isCompact_controlSet
    (cleanVdpControlConstraint uMax hu).nonempty_controlSet le_rfl hV

/-- At $u_{\max} = 5$ and $\theta = 1/10 = 0.1$, the verification value is
$V(0.1) = -9/100 = -0.09 < 0$, attained globally at $x^\star = (0, \pm\sqrt{1/10})$. -/
theorem cleanVdp_verificationValue_one_tenth :
    verificationValue cleanVdpSystem (cleanVdpControlConstraint 5 (by norm_num)).controlSet 0
      circularCBFParam (WithLp.toLp 2 ![1 / 10]) = -9 / 100 := by
  rw [cleanVdp_verificationValue_eq (by norm_num) (1 / 10)]
  let S := {val : ℝ | ∃ (ρ₁ ρ₂ : ℝ), 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₁ + ρ₂ = 1 / 10 ∧
    val = -ρ₂ * (1 - ρ₂) + 2 * 5 * Real.sqrt (ρ₁ * ρ₂)}
  have hmem : (-9 / 100 : ℝ) ∈ S :=
    ⟨0, 1 / 10, le_rfl, by norm_num, by norm_num, by norm_num⟩
  refine le_antisymm (csInf_le ⟨-9 / 100, ?_⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_)
  · rintro _ ⟨ρ₁, ρ₂, hρ₁, hρ₂, hsum, rfl⟩
    have hsqrt : 0 ≤ 2 * 5 * Real.sqrt (ρ₁ * ρ₂) := by positivity
    nlinarith
  · rintro _ ⟨ρ₁, ρ₂, hρ₁, hρ₂, hsum, rfl⟩
    have hsqrt : 0 ≤ 2 * 5 * Real.sqrt (ρ₁ * ρ₂) := by positivity
    nlinarith

/-- At $u_{\max} = 5$ and $\theta = 1/10$, $x^\star = (0, \sqrt{1/10}) \in \partial\mathcal{C}(0.1)$
achieves $\max_{|u| \le 5} \dot{b}(x^\star, 0.1) = -9/100 < 0$, refuting `IsRobustCBF`. -/
theorem not_isRobustCBF_circularCBF_one_tenth :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt (1 / 10)]
    xStar ∈ zeroLevelSet (circularCBF (1 / 10)) ∧
    maxMinBarrierRate cleanVdpSystem (cleanVdpControlConstraint 5 (by norm_num)).controlSet 0
      (circularCBF (1 / 10)) xStar = -9 / 100 ∧
    ¬ IsRobustCBF cleanVdpSystem (cleanVdpControlConstraint 5 (by norm_num)).controlSet 0
      (circularCBF (1 / 10)) := by
  intro xStar
  have hxStar : xStar ∈ zeroLevelSet (circularCBF (1 / 10)) := by
    rw [mem_zeroLevelSet_iff, circularCBF_apply]
    simp only [xStar, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Matrix.cons_val_one, zero_add,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10), sub_self]
  have hrate : maxMinBarrierRate cleanVdpSystem
      (cleanVdpControlConstraint 5 (by norm_num)).controlSet 0 (circularCBF (1 / 10)) xStar =
      -9 / 100 := by
    rw [cleanVdp_maxMinBarrierRate_eq (by norm_num)]
    simp only [xStar, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      abs_zero, mul_zero, add_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  refine ⟨hxStar, hrate, not_isRobustCBF_of_zeroLevel_lt_zero hxStar ?_⟩
  rw [hrate]; norm_num

/-- Whenever $u_{\max} \ge 1/2$ (in particular $u_{\max} = 5$) and $\theta \ge 1$, the global
minimum is $V(\theta) = 0$, attained at $x^\star = (\pm\sqrt{\theta}, 0)$. -/
theorem cleanVdp_verificationValue_eq_zero_of_one_le {uMax : ℝ} (hu : 1 / 2 ≤ uMax) {θ : ℝ}
    (hθ : 1 ≤ θ) :
    verificationValue cleanVdpSystem (cleanVdpControlConstraint uMax (by linarith)).controlSet 0
      circularCBFParam (WithLp.toLp 2 ![θ]) = 0 := by
  have hu_pos : 0 < uMax := by linarith
  rw [cleanVdp_verificationValue_eq hu_pos θ]
  let S := {val : ℝ | ∃ (ρ₁ ρ₂ : ℝ), 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₁ + ρ₂ = θ ∧
    val = -ρ₂ * (1 - ρ₂) + 2 * uMax * Real.sqrt (ρ₁ * ρ₂)}
  have hmem : (0 : ℝ) ∈ S :=
    ⟨θ, 0, zero_le_one.trans hθ, le_rfl, add_zero θ, by simp⟩
  have hlow : ∀ val ∈ S, (0 : ℝ) ≤ val := by
    rintro _ ⟨ρ₁, ρ₂, hρ₁, hρ₂, hsum, rfl⟩
    by_cases hρ₂_ge : 1 ≤ ρ₂
    · have h1 : 0 ≤ -ρ₂ * (1 - ρ₂) := by nlinarith
      have h2 : 0 ≤ 2 * uMax * Real.sqrt (ρ₁ * ρ₂) := by positivity
      linarith
    · have hρ₂_lt : ρ₂ < 1 := not_le.mp hρ₂_ge
      have h1_sub_nn : 0 ≤ 1 - ρ₂ := sub_nonneg.mpr hρ₂_lt.le
      have hprod_nn : 0 ≤ ρ₂ * (1 - ρ₂) := mul_nonneg hρ₂ h1_sub_nn
      have hprod_le_one : ρ₂ * (1 - ρ₂) ≤ 1 := by nlinarith
      have hsq_le : (ρ₂ * (1 - ρ₂)) ^ 2 ≤ ρ₁ * ρ₂ := by
        calc (ρ₂ * (1 - ρ₂)) ^ 2
            = (ρ₂ * (1 - ρ₂)) * (ρ₂ * (1 - ρ₂)) := sq _
          _ ≤ (ρ₂ * (1 - ρ₂)) * 1 := mul_le_mul_of_nonneg_left hprod_le_one hprod_nn
          _ = (1 - ρ₂) * ρ₂ := by ring
          _ ≤ ρ₁ * ρ₂ := mul_le_mul_of_nonneg_right (by linarith) hρ₂
      have hsqrt_ge : ρ₂ * (1 - ρ₂) ≤ Real.sqrt (ρ₁ * ρ₂) :=
        Real.le_sqrt_of_sq_le hsq_le
      have hmul_ge : 1 * Real.sqrt (ρ₁ * ρ₂) ≤ 2 * uMax * Real.sqrt (ρ₁ * ρ₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
  exact le_antisymm (csInf_le ⟨0, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

/-- At $u_{\max} = 5$ and $\theta = 11/10 = 1.1$, $V(1.1) = 0$ and $x^\star = (\sqrt{11/10}, 0)$
attains the global minimum on $\partial\mathcal{C}(1.1)$. -/
theorem cleanVdp_verificationValue_eleven_tenths :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (11 / 10), 0]
    verificationValue cleanVdpSystem (cleanVdpControlConstraint 5 (by norm_num)).controlSet 0
      circularCBFParam (WithLp.toLp 2 ![11 / 10]) = 0 ∧
    xStar ∈ zeroLevelSet (circularCBF (11 / 10)) ∧
    maxMinBarrierRate cleanVdpSystem (cleanVdpControlConstraint 5 (by norm_num)).controlSet 0
      (circularCBF (11 / 10)) xStar = 0 := by
  refine ⟨cleanVdp_verificationValue_eq_zero_of_one_le (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [mem_zeroLevelSet_iff, circularCBF_apply]
    simp only [Matrix.cons_val_zero,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 10), Matrix.cons_val_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_self]
  · rw [cleanVdp_maxMinBarrierRate_eq (by norm_num)]; simp

/-- For every $\theta \in (0, 1)$ and $u_{\max} > 0$, $V(\theta) \le -\theta(1 - \theta) < 0$,
attained at $x = (0, \sqrt{\theta})$, so $b(x, \theta)$ is not a valid CBF on $(0, 1)$. -/
theorem cleanVdp_verificationValue_neg_of_mem_Ioo {uMax : ℝ} (hu : 0 < uMax) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    verificationValue cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
      circularCBFParam (WithLp.toLp 2 ![θ]) ≤ -θ * (1 - θ) ∧
    verificationValue cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
      circularCBFParam (WithLp.toLp 2 ![θ]) < 0 := by
  let xTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt θ]
  have hxTest : xTest ∈ zeroLevelSet (circularCBF θ) := by
    simp [xTest, mem_zeroLevelSet_iff, circularCBF_apply, Real.sq_sqrt hθ0.le]
  have hrate : maxMinBarrierRate cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
      (circularCBF θ) xTest = -θ * (1 - θ) := by
    rw [cleanVdp_maxMinBarrierRate_eq hu]
    simp [xTest, Real.sq_sqrt hθ0.le]
  have hΦ := continuous_maxMinBarrierRate ((contDiff_circularCBF θ).of_le le_top)
    ⟨isPolynomialDynamics_cleanVdpSystem.continuous_drift,
     isPolynomialDynamics_cleanVdpSystem.continuous_controlMat,
     isPolynomialDynamics_cleanVdpSystem.continuous_disturbMat⟩
    (cleanVdpControlConstraint uMax hu).isCompact_controlSet
    (cleanVdpControlConstraint uMax hu).nonempty_controlSet le_rfl
  have hbdd : BddBelow ((maxMinBarrierRate cleanVdpSystem
      (cleanVdpControlConstraint uMax hu).controlSet 0 (circularCBF θ)) ''
      zeroLevelSet (circularCBF θ)) :=
    ((isCompact_zeroLevelSet (isCompact_safeSet_circularCBF θ)
      (contDiff_circularCBF θ).continuous).image hΦ).bddBelow
  have hle : verificationValue cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
      circularCBFParam (WithLp.toLp 2 ![θ]) ≤ -θ * (1 - θ) := by
    rw [verificationValue_apply, circularCBFParam_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      ← hrate]
    exact csInf_le hbdd ⟨xTest, hxTest, rfl⟩
  have hneg : -θ * (1 - θ) < 0 := by nlinarith
  exact ⟨hle, hle.trans_lt hneg⟩

/-- Complete characterization of circular CBF validity for the clean Van der Pol oscillator
when $u_{\max} \ge 1/2$ and $\theta \ge 0$: $b(x, \theta) = \theta - \|x\|^2$ is a valid CBF if
and only if $\theta = 0$ or $\theta \ge 1$. -/
theorem isRobustCBF_circularCBF_iff {uMax : ℝ} (hu : 1 / 2 ≤ uMax) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsRobustCBF cleanVdpSystem (cleanVdpControlConstraint uMax (by linarith)).controlSet 0
      (circularCBF θ) ↔ θ = 0 ∨ 1 ≤ θ := by
  have hu_pos : 0 < uMax := by linarith
  constructor
  · intro hcbf
    by_contra hnot
    push Not at hnot
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hnot.1)
    exact not_isRobustCBF_of_verificationValue_lt_zero
      (nonempty_zeroLevelSet_circularCBF hθ)
      (cleanVdp_verificationValue_neg_of_mem_Ioo hu_pos hθ_pos hnot.2).2 hcbf
  · rintro (rfl | hθ_ge)
    · exact isRobustCBF_circularCBF_zero hu_pos
    · have hV : 0 ≤ verificationValue cleanVdpSystem
          (cleanVdpControlConstraint uMax (by linarith)).controlSet 0
          circularCBFParam (WithLp.toLp 2 ![θ]) := by
        rw [cleanVdp_verificationValue_eq_zero_of_one_le hu hθ_ge]
      exact isRobustCBF_of_verificationValue_nonneg ((contDiff_circularCBF θ).of_le le_top)
        (isCompact_safeSet_circularCBF θ)
        ⟨isPolynomialDynamics_cleanVdpSystem.continuous_drift,
         isPolynomialDynamics_cleanVdpSystem.continuous_controlMat,
         isPolynomialDynamics_cleanVdpSystem.continuous_disturbMat⟩
        (cleanVdpControlConstraint uMax hu_pos).isCompact_controlSet
        (cleanVdpControlConstraint uMax hu_pos).nonempty_controlSet le_rfl hV

end ExactVerificationValues

/-! ## 4. Explicit Lifted POP Variable Bounds (Appendix B) -/

section LiftedPOPBounds

/-- Appendix B: explicit coordinatewise bounds on every feasible
lifted state $y = (x, z, u^\star, \zeta^\star)$ of the clean Van der Pol verification POP:
$\|x\|^2 = \theta$, $z = 0$, $(u_0^\star)^2 \le u_{\max}^2$, and
$(\zeta_0^\star)^2 \le \theta^2 / (4 u_{\max}^2)$. -/
theorem cleanVdp_lifted_bounds {uMax : ℝ} (hu : 0 < uMax) {θ : ℝ}
    {y : LiftedVerificationState 2 1 1}
    (hy : isLiftedVerificationFeasible cleanVdpSystem
      (cleanVdpControlConstraint uMax hu) (circularCBF θ) y) :
    ‖y.x‖ ^ 2 = θ ∧ y.z = 0 ∧ (WithLp.ofLp y.uStar 0) ^ 2 ≤ uMax ^ 2 ∧
      (WithLp.ofLp y.zetaStar 0) ^ 2 ≤ θ ^ 2 / (4 * uMax ^ 2) := by
  rcases isLiftedVerificationFeasible_iff.mp hy with ⟨hz_sq, hbx, hkkt⟩
  have hx_sq : ‖y.x‖ ^ 2 = θ := by
    rw [circularCBF_eq_sub_norm_sq, sub_eq_zero] at hbx
    exact hbx.symm
  have hx_coords : (WithLp.ofLp y.x 0) ^ 2 + (WithLp.ofLp y.x 1) ^ 2 = θ := by
    rw [circularCBF_apply] at hbx; linarith
  have hz0 : y.z = 0 := by
    rw [cleanVdp_lieDerivDisturb, norm_zero] at hz_sq
    nlinarith
  have hu_sq : (WithLp.ofLp y.uStar 0) ^ 2 ≤ uMax ^ 2 :=
    (mem_cleanVdpControlConstraint_controlSet_iff hu y.uStar).mp
      (controlInnerSup_eq_of_mem_controlKKTSet hkkt).1
  have hzeta_box := box_dual_coord_sq_le (isBoxConstraint_cleanVdpControlConstraint hu) hkkt 0
  rw [cleanVdp_lieDerivControl] at hzeta_box
  have hzeta_sq : (WithLp.ofLp y.zetaStar 0) ^ 2 ≤ θ ^ 2 / (4 * uMax ^ 2) := by
    refine hzeta_box.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have h4 : (-2 * WithLp.ofLp y.x 0 * WithLp.ofLp y.x 1) ^ 2 =
        4 * (WithLp.ofLp y.x 0) ^ 2 * (WithLp.ofLp y.x 1) ^ 2 := by ring
    rw [h4, ← hx_coords]
    nlinarith [sq_nonneg ((WithLp.ofLp y.x 0) ^ 2 - (WithLp.ofLp y.x 1) ^ 2)]
  exact ⟨hx_sq, hz0, hu_sq, hzeta_sq⟩

/-- Appendix B uniform squared Euclidean norm bound on the lifted decision vector
$y = (x, z, u^\star, \zeta^\star)$:
$\|y\|^2 \le \theta + u_{\max}^2 + \theta^2 / (4 u_{\max}^2)$. -/
theorem cleanVdp_archimedean {uMax : ℝ} (hu : 0 < uMax) {θ : ℝ}
    {y : LiftedVerificationState 2 1 1}
    (hy : isLiftedVerificationFeasible cleanVdpSystem
      (cleanVdpControlConstraint uMax hu) (circularCBF θ) y) :
    ‖y.x‖ ^ 2 + y.z ^ 2 + ‖y.uStar‖ ^ 2 + ‖y.zetaStar‖ ^ 2 ≤
      θ + uMax ^ 2 + θ ^ 2 / (4 * uMax ^ 2) := by
  obtain ⟨hx_sq, hz0, hu_sq, hzeta_sq⟩ := cleanVdp_lifted_bounds hu hy
  have hu_norm : ‖y.uStar‖ ^ 2 = (WithLp.ofLp y.uStar 0) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hzeta_norm : ‖y.zetaStar‖ ^ 2 = (WithLp.ofLp y.zetaStar 0) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [hx_sq, hz0, hu_norm, hzeta_norm]
  linarith

/-- Standard `SemialgebraicPOP` instance for the clean Van der Pol verification problem at
parameter $\theta$. -/
@[expose] noncomputable def cleanVdpPOP (uMax : ℝ) (hu : 0 < uMax) (θ : ℝ) :
    Optimization.SumOfSquares.SemialgebraicPOP
      (LiftedVar 2 1 1) (Unit ⊕ Unit ⊕ Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) :=
  toSemialgebraicPOP cleanVdpDriftPoly cleanVdpControlPoly cleanVdpDisturbPoly
    (cleanVdpControlConstraint uMax hu) 0 (circularCBFPoly θ)

/-- Exact equivalence between the optimal value of `cleanVdpPOP uMax hu θ` and
`verificationValue` for the clean Van der Pol oscillator. -/
theorem cleanVdpPOP_popInf_eq {uMax : ℝ} (hu : 0 < uMax) {θ : ℝ} (hθ : 0 ≤ θ) :
    (cleanVdpPOP uMax hu θ).popInf =
      (verificationValue cleanVdpSystem (cleanVdpControlConstraint uMax hu).controlSet 0
        circularCBFParam (WithLp.toLp 2 ![θ]) : EReal) :=
  toSemialgebraicPOP_popInf_eq
    (fun i x ↦ (eval_cleanVdpDriftPoly i x).symm)
    (fun i j x ↦ (eval_cleanVdpControlPoly i j x).symm)
    (fun i j x ↦ (eval_cleanVdpDisturbPoly i j x).symm)
    (fun x ↦ (eval_circularCBFPoly θ x).symm) le_rfl
    (isCompact_safeSet_circularCBF θ) (nonempty_zeroLevelSet_circularCBF hθ)

end LiftedPOPBounds

/-! ## 5. Exact Univariate Uniform Moments (Appendix E.1) -/

section UniformMoments

/-- Univariate uniform moment $\gamma_\beta = \frac{1}{\theta_{\max} - \theta_{\min}}
\int_{\theta_{\min}}^{\theta_{\max}} \theta^\beta \, d\theta$ over
$\Theta = [\theta_{\min}, \theta_{\max}]$. -/
@[expose] noncomputable def univariateUniformMoment (θMin θMax : ℝ) (β : ℕ) : ℝ :=
  (1 / (θMax - θMin)) * ∫ θ in θMin..θMax, θ ^ β

/-- Definitional unfolding of `univariateUniformMoment`. -/
theorem univariateUniformMoment_def (θMin θMax : ℝ) (β : ℕ) :
    univariateUniformMoment θMin θMax β =
      (1 / (θMax - θMin)) * ∫ θ in θMin..θMax, θ ^ β := rfl

/-- Pointwise evaluation of `univariateUniformMoment`. -/
@[simp, grind =]
theorem univariateUniformMoment_apply (θMin θMax : ℝ) (β : ℕ) :
    univariateUniformMoment θMin θMax β =
      (1 / (θMax - θMin)) * ∫ θ in θMin..θMax, θ ^ β := rfl

/-- Appendix E.1 (`\label{sec:app:computemoments}`, Eq. (32)): exact closed-form univariate
uniform moments on $\Theta = [\theta_{\min}, \theta_{\max}]$ ($\theta_{\min} < \theta_{\max}$):
$$\gamma_\beta = \frac{\theta_{\max}^{\beta + 1} - \theta_{\min}^{\beta + 1}}
{(\beta + 1)(\theta_{\max} - \theta_{\min})}.$$ -/
theorem cleanVdp_uniform_moment {θMin θMax : ℝ} (hθ : θMin < θMax) (β : ℕ) :
    univariateUniformMoment θMin θMax β =
      (θMax ^ (β + 1) - θMin ^ (β + 1)) / (((β : ℝ) + 1) * (θMax - θMin)) := by
  have hdiff : θMax - θMin ≠ 0 := sub_ne_zero.mpr hθ.ne'
  rw [univariateUniformMoment_apply, integral_pow]
  field_simp [hdiff]

/-- Specialized univariate uniform moments on $\Theta = [0, \theta_{\max}]$ ($\theta_{\max} > 0$):
$\gamma_\beta = \theta_{\max}^\beta / (\beta + 1)$. -/
theorem cleanVdp_uniform_moment_zero_left {θMax : ℝ} (hθ : 0 < θMax) (β : ℕ) :
    univariateUniformMoment 0 θMax β = θMax ^ β / ((β : ℝ) + 1) := by
  rw [cleanVdp_uniform_moment hθ β, zero_pow (Nat.succ_ne_zero β), sub_zero, sub_zero, pow_succ]
  field_simp [hθ.ne']

end UniformMoments

end Papers.arxiv_2303_10081
