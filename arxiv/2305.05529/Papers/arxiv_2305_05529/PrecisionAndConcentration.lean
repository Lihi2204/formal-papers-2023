module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lezhi Tan, Jianfeng Lu, "Accelerate
   Langevin Sampling with Birth-Death Process and Exploration Component", arXiv:2305.05529 (v1),
   https://arxiv.org/abs/2305.05529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2305_05529.Algorithm

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Strong Convexity, Precision Matrix Spectral Bounds, and Gaussian Concentration

This module formalizes under standard Lean axioms the convex-smooth potential calculus,
Loewner-order precision-matrix determinant bounds, and Gaussian concentration estimates used in
Section 3.3 of `BDEC.tex` (`arXiv:2305.05529v1`)
on `EuclideanSpace ℝ (Fin d)`:

1. **Strong convexity and $L$-smoothness (`IsStronglyConvexSmoothPotential`)**:
   bridges to canonical `StrongConvexOn` and `TauCeti.HasLipschitzGrad`, automatic
   differentiability and continuity, shift-free quadratic sandwich around a mode $\mu$ (using
   potential shift invariance instead of assuming $V(\mu) = 0$).
2. **Precision-matrix Loewner & determinant bounds (`IsBoundedPrecisionMatrix`)**:
   equivalence with $M \mathbf{I}_d \preceq \Sigma^{-1} \preceq L \mathbf{I}_d$ (without
   smuggling determinant fields), covariance Loewner bounds $L^{-1}\mathbf{I}_d \preceq \Sigma
   \preceq M^{-1}\mathbf{I}_d$, derivation of
   `IsBoundedPrecisionMatrix M L (eucHessianMatrix V μ)⁻¹`
   from $C^2$ regularity at $\mu$, derivation of $|\Sigma|^{1/2} \le M^{-d/2}$ via
   `Matrix.PosSemidef.det_le_det`, and the counterexample `counterexample_sqrt_det_le_rpow_pos_half`
   for the printed $M^{+d/2}$ typo on line 627.
3. **Gaussian concentration and normalizing-constant lower bound**:
   `scaledGaussianTailProb`, `expected_norm_stdGaussian_le_sqrt_dim`,
   `measureReal_stdGaussian_norm_ge_add_le_exp`, `scaledGaussianTailProb_le_exp`, exact Gaussian
   ball integral `setIntegral_exp_neg_half_mul_norm_sub_sq_ball`, and
   `gibbsPartitionFunction_sub_ball_ge_of_smooth`.

## Source correspondence

Corresponds to Section 3.3 (`\label{sec:4.3}`, Eqs. (21)–(22) `\label{eq:boundnc}`, lines 616–646)
of `BDEC.tex` (`arXiv:2305.05529v1`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability Topology WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_05529

variable {d : ℕ}

/-! ### 1. Strong Convexity, $L$-Smoothness, and Precision-Matrix Bounds -/

section ConvexSmoothAndPrecision

/-- Predicate stating that a potential $V : \mathbb{R}^d \to \mathbb{R}$ is $M$-strongly convex and
$L$-smooth ($0 < M \le L$):
$(M / 2)\|y - x\|_2^2 \le V(y) - V(x) - \langle \nabla V(x), y - x \rangle \le (L / 2)\|y - x\|_2^2$
for all $x, y \in \mathbb{R}^d$. -/
def IsStronglyConvexSmoothPotential (M L : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < M ∧ M ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    (M / 2) * ‖y - x‖ ^ 2 ≤ V y - V x - ⟪ProbabilityTheory.eucGrad V x, y - x⟫ ∧
    V y - V x - ⟪ProbabilityTheory.eucGrad V x, y - x⟫ ≤ (L / 2) * ‖y - x‖ ^ 2

/-- Characterization of `IsStronglyConvexSmoothPotential`. -/
@[simp, grind =]
theorem isStronglyConvexSmoothPotential_iff (M L : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvexSmoothPotential M L V ↔
      0 < M ∧ M ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        (M / 2) * ‖y - x‖ ^ 2 ≤ V y - V x - ⟪ProbabilityTheory.eucGrad V x, y - x⟫ ∧
        V y - V x - ⟪ProbabilityTheory.eucGrad V x, y - x⟫ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  rfl

/-- Strict positivity of the strong-convexity constant $M$. -/
theorem IsStronglyConvexSmoothPotential.M_pos {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsStronglyConvexSmoothPotential M L V) : 0 < M := hV.1

/-- Ordering $M \le L$ between strong convexity and smoothness constants. -/
theorem IsStronglyConvexSmoothPotential.M_le_L {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsStronglyConvexSmoothPotential M L V) : M ≤ L := hV.2.1

/-- Strict positivity of the smoothness constant $L$. -/
theorem IsStronglyConvexSmoothPotential.L_pos {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsStronglyConvexSmoothPotential M L V) : 0 < L := lt_of_lt_of_le hV.M_pos hV.M_le_L

/-- First-order quadratic lower bound from $M$-strong convexity. -/
theorem IsStronglyConvexSmoothPotential.lower_bound {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsStronglyConvexSmoothPotential M L V) (x y : EuclideanSpace ℝ (Fin d)) :
    (M / 2) * ‖y - x‖ ^ 2 ≤ V y - V x - ⟪ProbabilityTheory.eucGrad V x, y - x⟫ := (hV.2.2 x y).1

/-- First-order quadratic upper bound from $L$-smoothness. -/
theorem IsStronglyConvexSmoothPotential.upper_bound {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsStronglyConvexSmoothPotential M L V) (x y : EuclideanSpace ℝ (Fin d)) :
    V y - V x - ⟪ProbabilityTheory.eucGrad V x, y - x⟫ ≤ (L / 2) * ‖y - x‖ ^ 2 := (hV.2.2 x y).2

/-- Every potential satisfying `IsStronglyConvexSmoothPotential M L V` has Fréchet derivative
`innerSL ℝ (eucGrad V x)` at every point $x$. -/
theorem IsStronglyConvexSmoothPotential.hasFDerivAt {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsStronglyConvexSmoothPotential M L V) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (ProbabilityTheory.eucGrad V x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hL : 0 < L := hV.L_pos
  have hM : 0 < M := hV.M_pos
  have hδ : 0 < (2 * c) / L := div_pos (mul_pos two_pos hc) hL
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  have hlow := hV.lower_bound x (x + h)
  have hhigh := hV.upper_bound x (x + h)
  rw [add_sub_cancel_left] at hlow hhigh
  have hM_nonneg : 0 ≤ (M / 2) * ‖h‖ ^ 2 := by positivity
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (ProbabilityTheory.eucGrad V x)) h = ⟪ProbabilityTheory.eucGrad V x, h⟫ := rfl
  rw [hdual, Real.norm_of_nonneg (hM_nonneg.trans hlow)]
  have h1 : (L / 2) * ‖h‖ ≤ c := by
    have hlt : (L / 2) * ‖h‖ < (L / 2) * ((2 * c) / L) :=
      mul_lt_mul_of_pos_left hh (by positivity)
    have hEq : (L / 2) * ((2 * c) / L) = c := by field_simp [hL.ne']
    exact (hlt.trans_eq hEq).le
  calc V (x + h) - V x - ⟪ProbabilityTheory.eucGrad V x, h⟫
      ≤ (L / 2) * ‖h‖ ^ 2 := hhigh
    _ = ((L / 2) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

/-- Every potential satisfying `IsStronglyConvexSmoothPotential M L V` is differentiable everywhere.
-/
theorem IsStronglyConvexSmoothPotential.differentiable {M L : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsStronglyConvexSmoothPotential M L V) :
    Differentiable ℝ V := fun x ↦ (hV.hasFDerivAt x).differentiableAt

/-- Every potential satisfying `IsStronglyConvexSmoothPotential M L V` is continuous. -/
theorem IsStronglyConvexSmoothPotential.continuous {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsStronglyConvexSmoothPotential M L V) : Continuous V := hV.differentiable.continuous

/-- Subtracting a constant preserves `IsStronglyConvexSmoothPotential M L`. -/
theorem IsStronglyConvexSmoothPotential.sub_const {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsStronglyConvexSmoothPotential M L V) (c : ℝ) :
    IsStronglyConvexSmoothPotential M L (fun x ↦ V x - c) := by
  refine ⟨hV.M_pos, hV.M_le_L, fun x y ↦ ?_⟩
  have hgrad : ProbabilityTheory.eucGrad (fun z ↦ V z - c) x = ProbabilityTheory.eucGrad V x := by
    apply ext_inner_right ℝ; intro v
    rw [ProbabilityTheory.inner_eucGrad, ProbabilityTheory.inner_eucGrad,
      show (fun z ↦ V z - c) = fun z ↦ V z - (fun _ ↦ c) z by rfl, fderiv_sub_const]
  rw [hgrad]
  simpa only [sub_sub_sub_cancel_right] using hV.2.2 x y

/-- Bridge from canonical `StrongConvexOn univ M V` and `TauCeti.HasLipschitzGrad L V g` (when
$0 < M \le L$) to `IsStronglyConvexSmoothPotential M L V`. -/
theorem isStronglyConvexSmoothPotential_of_strongConvexOn_hasLipschitzGrad_of_le
    {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hML : M ≤ L) (hconv : StrongConvexOn univ M V)
    (hsmooth : TauCeti.HasLipschitzGrad L V g) :
    IsStronglyConvexSmoothPotential M L V := by
  have hgrad_eq (x : EuclideanSpace ℝ (Fin d)) : ProbabilityTheory.eucGrad V x = g x := by
    apply ext_inner_right ℝ; intro v
    rw [ProbabilityTheory.inner_eucGrad, (hsmooth.hasFDerivAt x).fderiv]
    rfl
  refine ⟨hM, hML, fun x y ↦ ?_⟩
  rw [hgrad_eq x]
  have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y
  have hhigh := hsmooth.apply_le_add_inner_add_div_norm_sq x y
  constructor <;> linarith

/-- Bridge from canonical `StrongConvexOn univ M V` and `TauCeti.HasLipschitzGrad L V g` in positive
dimension `[NeZero d]` (automatically deriving $M \le L$ via
`StrongConvexOn.le_of_hasLipschitzGrad`). -/
theorem isStronglyConvexSmoothPotential_of_strongConvexOn_hasLipschitzGrad [NeZero d]
    {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hM : 0 < M)
    (hconv : StrongConvexOn univ M V) (hsmooth : TauCeti.HasLipschitzGrad L V g) :
    IsStronglyConvexSmoothPotential M L V :=
  isStronglyConvexSmoothPotential_of_strongConvexOn_hasLipschitzGrad_of_le hM
    (hconv.le_of_hasLipschitzGrad hsmooth) hconv hsmooth

/-- Shift-free quadratic sandwich
$(M / 2)\|x - \mu\|_2^2 \le V(x) - V(\mu) \le (L / 2)\|x - \mu\|_2^2$ around a critical point
$\mu$ ($\nabla V(\mu) = 0$) without assuming $V(\mu) = 0$. -/
theorem potential_sub_mode_quadratic_sandwich {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hV : IsStronglyConvexSmoothPotential M L V)
    (hgrad : ProbabilityTheory.eucGrad V μ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    (M / 2) * ‖x - μ‖ ^ 2 ≤ V x - V μ ∧ V x - V μ ≤ (L / 2) * ‖x - μ‖ ^ 2 := by
  obtain ⟨hlow, hhigh⟩ := hV.2.2 μ x
  rw [hgrad, inner_zero_left, sub_zero] at hlow hhigh
  exact ⟨hlow, hhigh⟩

/-- Quadratic sandwich $(M / 2)\|x - \mu\|_2^2 \le V(x) \le (L / 2)\|x - \mu\|_2^2$ around a mode
$\mu$ satisfying $V(\mu) = 0$ and $\nabla V(\mu) = 0$. -/
theorem potential_quadratic_sandwich_at_mode {M L : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hV : IsStronglyConvexSmoothPotential M L V)
    (hμ0 : V μ = 0) (hgrad : ProbabilityTheory.eucGrad V μ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    (M / 2) * ‖x - μ‖ ^ 2 ≤ V x ∧ V x ≤ (L / 2) * ‖x - μ‖ ^ 2 := by
  simpa [hμ0] using potential_sub_mode_quadratic_sandwich hV hgrad x

/-- Euclidean gradient of $V(x) = (\kappa / 2)\|x - \mu\|_2^2$: $\nabla V(x) = \kappa (x - \mu)$. -/
theorem eucGrad_half_mul_norm_sub_sq (κ : ℝ) (μ x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ (κ / 2) * ‖y - μ‖ ^ 2) x =
      κ • (x - μ) := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := (hasFDerivAt_id x).sub_const μ
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (κ / 2) * ‖y - μ‖ ^ 2) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (κ / 2) * ⟪y - μ, y - μ⟫ := by
    ext y; rw [real_inner_self_eq_norm_sq]
  have hV := (hsub.inner ℝ hsub).const_mul (κ / 2)
  apply ext_inner_right ℝ; intro v
  rw [ProbabilityTheory.inner_eucGrad, hfun, hV.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    real_inner_comm (x - μ) v, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  ring

/-- The isotropic quadratic potential $V(x) = (\kappa / 2)\|x - \mu\|_2^2$ satisfies
`IsStronglyConvexSmoothPotential M L` whenever $0 < M \le \kappa \le L$. -/
theorem isStronglyConvexSmoothPotential_half_mul_norm_sub_sq {M L κ : ℝ}
    (hM : 0 < M) (hMκ : M ≤ κ) (hκL : κ ≤ L) (μ : EuclideanSpace ℝ (Fin d)) :
    IsStronglyConvexSmoothPotential M L
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (κ / 2) * ‖x - μ‖ ^ 2) := by
  refine ⟨hM, le_trans hMκ hκL, fun x y ↦ ?_⟩
  rw [eucGrad_half_mul_norm_sub_sq, inner_smul_left, RCLike.conj_to_real]
  have hdecomp : ‖y - μ‖ ^ 2 = ‖x - μ‖ ^ 2 + 2 * ⟪x - μ, y - x⟫ + ‖y - x‖ ^ 2 := by
    rw [show y - μ = (x - μ) + (y - x) by abel, norm_add_sq_real]
  rw [show (κ / 2) * ‖y - μ‖ ^ 2 - (κ / 2) * ‖x - μ‖ ^ 2 - κ * ⟪x - μ, y - x⟫ =
    (κ / 2) * ‖y - x‖ ^ 2 by rw [hdecomp]; ring]
  have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Predicate stating that a positive-definite covariance matrix
$\Sigma \in \mathbb{R}^{d \times d}$ has precision matrix $\Sigma^{-1}$ bounded according to
$M \mathbf{I}_d \preceq \Sigma^{-1} \preceq L \mathbf{I}_d$ ($0 < M \le L$). -/
def IsBoundedPrecisionMatrix (M L : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < M ∧ M ≤ L ∧ S.PosDef ∧
    ∀ v : EuclideanSpace ℝ (Fin d),
      M * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ ∧ ⟪v, S⁻¹.toEuclideanLin v⟫ ≤ L * ‖v‖ ^ 2

/-- Characterization of `IsBoundedPrecisionMatrix`. -/
@[simp, grind =]
theorem isBoundedPrecisionMatrix_iff (M L : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsBoundedPrecisionMatrix M L S ↔
      0 < M ∧ M ≤ L ∧ S.PosDef ∧
        ∀ v : EuclideanSpace ℝ (Fin d),
          M * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ ∧ ⟪v, S⁻¹.toEuclideanLin v⟫ ≤ L * ‖v‖ ^ 2 := by
  rfl

/-- Strict positivity of $M$ for `IsBoundedPrecisionMatrix`. -/
theorem IsBoundedPrecisionMatrix.M_pos {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) : 0 < M := hS.1

/-- Ordering $M \le L$ for `IsBoundedPrecisionMatrix`. -/
theorem IsBoundedPrecisionMatrix.M_le_L {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) : M ≤ L := hS.2.1

/-- Strict positivity of $L$ for `IsBoundedPrecisionMatrix`. -/
theorem IsBoundedPrecisionMatrix.L_pos {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) : 0 < L := lt_of_lt_of_le hS.M_pos hS.M_le_L

/-- Positive definiteness of $S$ from `IsBoundedPrecisionMatrix`. -/
theorem IsBoundedPrecisionMatrix.posDef {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) : S.PosDef := hS.2.2.1

/-- Strict positivity of $\det S$ from `IsBoundedPrecisionMatrix`. -/
theorem IsBoundedPrecisionMatrix.det_pos {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) : 0 < S.det := hS.posDef.det_pos

/-- Lower bound on the Mahalanobis quadratic form $\langle v, \Sigma^{-1} v \rangle \ge M \|v\|^2$.
-/
theorem IsBoundedPrecisionMatrix.quadratic_lower_bound {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) (v : EuclideanSpace ℝ (Fin d)) :
    M * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := (hS.2.2.2 v).1

/-- Upper bound on the Mahalanobis quadratic form $\langle v, \Sigma^{-1} v \rangle \le L \|v\|^2$.
-/
theorem IsBoundedPrecisionMatrix.quadratic_upper_bound {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, S⁻¹.toEuclideanLin v⟫ ≤ L * ‖v‖ ^ 2 := (hS.2.2.2 v).2

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, A.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ A.mulVec v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happly : (A.toEuclideanLin v) i = A.mulVec v.ofLp i := rfl
  rw [happly, RCLike.inner_apply, conj_trivial, star_trivial, mul_comm]

private lemma norm_sq_eq_dotProduct_one_mulVec (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = star v.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp := by
  rw [← inner_toEuclideanLin_eq_dotProduct_mulVec]
  simp

private lemma dotProduct_sub_smul_one_mulVec (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : Fin d → ℝ) :
    star x ⬝ᵥ (A - c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x =
      star x ⬝ᵥ A.mulVec x - c * (star x ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

private lemma dotProduct_smul_one_sub_mulVec (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : Fin d → ℝ) :
    star x ⬝ᵥ (c • (1 : Matrix (Fin d) (Fin d) ℝ) - A).mulVec x =
      c * (star x ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x) - star x ⬝ᵥ A.mulVec x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- Equivalence between `IsBoundedPrecisionMatrix M L S` and the matrix Loewner spectral bounds
$M \mathbf{I}_d \preceq \Sigma^{-1} \preceq L \mathbf{I}_d$. -/
theorem isBoundedPrecisionMatrix_iff_loewner (M L : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsBoundedPrecisionMatrix M L S ↔
      0 < M ∧ M ≤ L ∧ S.PosDef ∧
        M • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S⁻¹ ∧
        S⁻¹ ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  constructor
  · rintro ⟨hM, hML, hS, hquad⟩
    refine ⟨hM, hML, hS, ?_, ?_⟩
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hS.inv.isHermitian.sub (by simp [Matrix.IsHermitian]), fun x ↦ ?_⟩
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hv_low := (hquad v).1
      rw [inner_toEuclideanLin_eq_dotProduct_mulVec, norm_sq_eq_dotProduct_one_mulVec] at hv_low
      rw [dotProduct_sub_smul_one_mulVec]
      exact sub_nonneg.mpr hv_low
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(by simp [Matrix.IsHermitian] :
        (L • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian).sub hS.inv.isHermitian, fun x ↦ ?_⟩
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hv_high := (hquad v).2
      rw [inner_toEuclideanLin_eq_dotProduct_mulVec, norm_sq_eq_dotProduct_one_mulVec] at hv_high
      rw [dotProduct_smul_one_sub_mulVec]
      exact sub_nonneg.mpr hv_high
  · rintro ⟨hM, hML, hS, hlow, hhigh⟩
    refine ⟨hM, hML, hS, fun v ↦ ⟨?_, ?_⟩⟩
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hlow
      have h0 := hlow.2 v.ofLp
      rw [dotProduct_sub_smul_one_mulVec, ← norm_sq_eq_dotProduct_one_mulVec,
        ← inner_toEuclideanLin_eq_dotProduct_mulVec] at h0
      linarith
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hhigh
      have h0 := hhigh.2 v.ofLp
      rw [dotProduct_smul_one_sub_mulVec, ← norm_sq_eq_dotProduct_one_mulVec,
        ← inner_toEuclideanLin_eq_dotProduct_mulVec] at h0
      linarith

/-- Covariance Loewner sandwich $L^{-1} \mathbf{I}_d \preceq \Sigma \preceq M^{-1} \mathbf{I}_d$
derived from `IsBoundedPrecisionMatrix M L S` via `Matrix.PosDef.inv_le_inv`. -/
theorem isBoundedPrecisionMatrix_cov_loewner {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) :
    L⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S ∧ S ≤ M⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨hM, _, hPos, hlow, hhigh⟩ := (isBoundedPrecisionMatrix_iff_loewner M L S).mp hS
  have hL : 0 < L := hS.L_pos
  have hS_inv_inv : S⁻¹⁻¹ = S := by
    let _ := hPos.isUnit.invertible
    exact Matrix.inv_inv_of_invertible S
  have hM_inv : (M • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = M⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [hM.ne']
  have hL_inv : (L • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = L⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [hL.ne']
  have hM_pos : (M • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun x hx ↦ ?_⟩
    have hx_norm : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hx))
    have hdot : star x ⬝ᵥ (M • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x =
        M * ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [norm_sq_eq_dotProduct_one_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hdot]; exact mul_pos hM hx_norm
  refine ⟨?_, ?_⟩
  · have hinv := hPos.inv.inv_le_inv hhigh
    rwa [hS_inv_inv, hL_inv] at hinv
  · have hinv := hM_pos.inv_le_inv hlow
    rwa [hS_inv_inv, hM_inv] at hinv

/-- Sharp determinant bounds $|\Sigma|^{1/2} \le M^{-d/2}$ and $M^{d/2} \le |\Sigma|^{-1/2}$
derived from `IsBoundedPrecisionMatrix M L S` via `Matrix.PosSemidef.det_le_det`. -/
theorem sqrt_det_le_rpow_neg_half {M L : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsBoundedPrecisionMatrix M L S) :
    Real.sqrt S.det ≤ M ^ (-(d : ℝ) / 2) ∧ M ^ ((d : ℝ) / 2) ≤ S.det ^ (-(1 : ℝ) / 2) := by
  have hM : 0 < M := hS.M_pos
  have hdet : 0 < S.det := hS.det_pos
  obtain ⟨_, _, _, hlow, _⟩ := (isBoundedPrecisionMatrix_iff_loewner M L S).mp hS
  have hM_psd : (M • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hM.le
  have hdet_le : (M • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≤ S⁻¹.det := hM_psd.det_le_det hlow
  have hM_det : (M • (1 : Matrix (Fin d) (Fin d) ℝ)).det = M ^ d := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hS_inv_det : S⁻¹.det = S.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  rw [hM_det, hS_inv_det] at hdet_le
  have hsqrt_le : Real.sqrt (M ^ d) ≤ Real.sqrt S.det⁻¹ := Real.sqrt_le_sqrt hdet_le
  have hsqrt_M : Real.sqrt (M ^ d) = M ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]; ring_nf
  have hsqrt_S : Real.sqrt S.det⁻¹ = S.det ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hdet.le]
  have hge : M ^ ((d : ℝ) / 2) ≤ S.det ^ (-(1 : ℝ) / 2) := by
    rwa [hsqrt_M, hsqrt_S] at hsqrt_le
  refine ⟨?_, hge⟩
  have hS_inv : S.det ^ (-(1 : ℝ) / 2) = (Real.sqrt S.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hdet.le]
  have hM_inv : M ^ (-(d : ℝ) / 2) = (M ^ ((d : ℝ) / 2))⁻¹ := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hM.le]
  rw [hS_inv] at hge; rw [hM_inv]
  exact (le_inv_comm₀ (Real.sqrt_pos.mpr hdet) (Real.rpow_pos_of_pos hM _)).mpr hge

private lemma inner_eucHessianMatrix_eq_sndFDeriv {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hV2 : ContDiffAt ℝ 2 V μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (eucHessianMatrix V μ).toEuclideanLin v⟫ = fderiv ℝ (fderiv ℝ V) μ v v := by
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hquad : ⟪v, (eucHessianMatrix V μ).toEuclideanLin v⟫ =
      ∑ i : Fin d, ∑ j : Fin d, v i * (v j * eucHessianMatrix V μ i j) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly : ((eucHessianMatrix V μ).toEuclideanLin v) i =
        ∑ j : Fin d, eucHessianMatrix V μ i j * v j := rfl
    rw [happly, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let B := fderiv ℝ (fderiv ℝ V) μ
  have hv1 : B v = ∑ i : Fin d, v i • B (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
  have hB1 : B v v = ∑ i : Fin d, v i * B (EuclideanSpace.single i 1) v := by
    rw [hv1, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]
  have hB2 (i : Fin d) : B (EuclideanSpace.single i 1) v =
      ∑ j : Fin d, v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hv_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hB : fderiv ℝ (fderiv ℝ V) μ v v =
      ∑ i : Fin d, ∑ j : Fin d, v i * (v j *
        fderiv ℝ (fderiv ℝ V) μ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    change B v v = _
    rw [hB1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB2 i, Finset.mul_sum]
  rw [hquad, hB]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eucHessianMatrix_apply, eucHessian_eq_fderiv_fderiv hV2 i j]

private lemma sndFDeriv_sandwich_of_stronglyConvexSmooth {M L : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V) (hV2 : ContDiffAt ℝ 2 V μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) μ v v ∧ fderiv ℝ (fderiv ℝ V) μ v v ≤ L * ‖v‖ ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ V (μ + s • v) - V μ - s * ⟪ProbabilityTheory.eucGrad V μ, v⟫
  let φ' : ℝ → ℝ := fun s ↦ ⟪ProbabilityTheory.eucGrad V (μ + s • v), v⟫ -
    ⟪ProbabilityTheory.eucGrad V μ, v⟫
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2 / 2
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have hline : HasDerivAt (fun t : ℝ ↦ μ + t • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add μ
    have hV_comp : HasDerivAt (fun t : ℝ ↦ V (μ + t • v))
        ⟪ProbabilityTheory.eucGrad V (μ + s • v), v⟫ s := by
      have hfd := ((hV.hasFDerivAt (μ + s • v)).comp s hline.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hfd
    have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪ProbabilityTheory.eucGrad V μ, v⟫)
        ⟪ProbabilityTheory.eucGrad V μ, v⟫ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪ProbabilityTheory.eucGrad V μ, v⟫
    exact (hV_comp.sub_const (V μ)).fun_sub hlin
  have hφ'_deriv : HasDerivAt φ' (fderiv ℝ (fderiv ℝ V) μ v v) 0 := by
    have hφ'_eq : φ' = fun s ↦ fderiv ℝ V (μ + s • v) v - ⟪ProbabilityTheory.eucGrad V μ, v⟫ := by
      ext s
      have heq : fderiv ℝ V (μ + s • v) v = ⟪ProbabilityTheory.eucGrad V (μ + s • v), v⟫ := by
        rw [(hV.hasFDerivAt (μ + s • v)).fderiv]; rfl
      rw [heq]
    have hV1 : DifferentiableAt ℝ (fderiv ℝ V) μ :=
      (hV2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun t : ℝ ↦ μ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add μ
    have hV1' : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) μ) (μ + (0 : ℝ) • v) := by
      simpa using hV1.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ V (μ + t • v)) (fderiv ℝ (fderiv ℝ V) μ v) 0 := by
      have hfd := (hV1'.comp 0 hline.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hfd
    have heval : HasDerivAt (fun t : ℝ ↦ fderiv ℝ V (μ + t • v) v)
        (fderiv ℝ (fderiv ℝ V) μ v v) 0 := by
      simpa using hcomp.clm_apply (hasDerivAt_const 0 v)
    rw [hφ'_eq]
    exact heval.sub_const _
  have hψ_deriv (s : ℝ) : HasDerivAt ψ s s := by
    simpa [ψ] using ((hasDerivAt_id s).pow 2).div_const 2
  have hc_seq : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ c < ((n : ℝ) + 1)⁻¹ ∧
      M * ‖v‖ ^ 2 ≤ φ' c / c ∧ φ' c / c ≤ L * ‖v‖ ^ 2 := by
    intro n
    let t : ℝ := ((n : ℝ) + 1)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by positivity)
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt
    have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
      fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' ht_pos hφ_cont
      (fun s _ ↦ hφ_deriv s) ψ (fun s ↦ s) hψ_cont (fun s _ ↦ hψ_deriv s)
    have hc_pos : 0 < c := hc_mem.1
    have hc_lt : c < t := hc_mem.2
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hφ0, hψ0, sub_zero, sub_zero] at hc_eq
    have hratio : φ' c / c = 2 * φ t / t ^ 2 := by
      have hψt : ψ t = t ^ 2 / 2 := rfl
      rw [hψt] at hc_eq
      field_simp [hc_pos.ne', ht_pos.ne']
      linarith
    obtain ⟨hlow, hhigh⟩ := hV.2.2 μ (μ + t • v)
    rw [add_sub_cancel_left, inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow] at hlow hhigh
    have hφt_eq : φ t = V (μ + t • v) - V μ - t * ⟪ProbabilityTheory.eucGrad V μ, v⟫ := rfl
    rw [← hφt_eq] at hlow hhigh
    have hratio_low : M * ‖v‖ ^ 2 ≤ 2 * φ t / t ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]
      nlinarith
    have hratio_high : 2 * φ t / t ^ 2 ≤ L * ‖v‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
      nlinarith
    exact ⟨c, hc_pos, hc_lt, hratio.symm ▸ hratio_low, hratio.symm ▸ hratio_high⟩
  choose c hc_pos hc_lt hc_low hc_high using hc_seq
  have hc_tendsto_nhdsWithin : Tendsto c atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hc_pos⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun n ↦ (hc_pos n).le) (fun n ↦ (hc_lt n).le)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ' (0 + t) - φ' 0)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ V) μ v v)) := hφ'_deriv.tendsto_slope_zero_right
  have hφ'0 : φ' 0 = 0 := by simp [φ']
  have hlim : Tendsto (fun n : ℕ ↦ φ' (c n) / c n) atTop (𝓝 (fderiv ℝ (fderiv ℝ V) μ v v)) := by
    refine (hslope.comp hc_tendsto_nhdsWithin).congr fun n ↦ ?_
    simp [Function.comp_apply, zero_add, hφ'0, sub_zero, smul_eq_mul, div_eq_inv_mul]
  exact ⟨ge_of_tendsto hlim (Eventually.of_forall hc_low),
    le_of_tendsto hlim (Eventually.of_forall hc_high)⟩

/-- Derivation of `IsBoundedPrecisionMatrix M L (eucHessianMatrix V μ)⁻¹` from
$M$-strong convexity, $L$-smoothness, and $C^2$ regularity at $\mu$ (`BDEC.tex:624–626`):
$\Sigma^{-1} = \nabla^2 V(\mu)$ satisfies $M \mathbf{I}_d \preceq \nabla^2 V(\mu) \preceq
L \mathbf{I}_d$ and $\Sigma = (\nabla^2 V(\mu))^{-1} \succ 0$. -/
theorem isBoundedPrecisionMatrix_inv_eucHessianMatrix {M L : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V) (hV2 : ContDiffAt ℝ 2 V μ) :
    IsBoundedPrecisionMatrix M L (eucHessianMatrix V μ)⁻¹ := by
  let H : Matrix (Fin d) (Fin d) ℝ := eucHessianMatrix V μ
  have hH_herm : H.IsHermitian := eucHessianMatrix_isHermitian hV2
  have hH_quad (v : EuclideanSpace ℝ (Fin d)) :
      M * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫ ∧ ⟪v, H.toEuclideanLin v⟫ ≤ L * ‖v‖ ^ 2 := by
    rw [inner_eucHessianMatrix_eq_sndFDeriv hV2 v]
    exact sndFDeriv_sandwich_of_stronglyConvexSmooth hV hV2 v
  have hH_posDef : H.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun x hx ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hv_ne : v ≠ 0 := by intro h; apply hx; ext i; exact congrArg (fun w ↦ w i) h
    have hv_pos : 0 < M * ‖v‖ ^ 2 := mul_pos hV.M_pos (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
    have hdot : star x ⬝ᵥ H.mulVec x = ⟪v, H.toEuclideanLin v⟫ :=
      (inner_toEuclideanLin_eq_dotProduct_mulVec H v).symm
    rw [hdot]; exact lt_of_lt_of_le hv_pos (hH_quad v).1
  have hS_inv : (H⁻¹)⁻¹ = H := by
    let _ := hH_posDef.isUnit.invertible
    exact Matrix.inv_inv_of_invertible H
  refine ⟨hV.M_pos, hV.M_le_L, hH_posDef.inv, fun v ↦ ?_⟩
  rw [hS_inv]
  exact hH_quad v

/-- Every diagonal covariance matrix $S = \mathrm{diag}(\kappa_1^{-1}, \dots, \kappa_d^{-1})$
whose precision eigenvalues satisfy $0 < M \le \kappa_i \le L$ satisfies
`IsBoundedPrecisionMatrix M L S`. -/
theorem isBoundedPrecisionMatrix_diagonal {M L : ℝ} {κ : Fin d → ℝ}
    (hM : 0 < M) (hML : M ≤ L) (hκ : ∀ i : Fin d, M ≤ κ i ∧ κ i ≤ L) :
    IsBoundedPrecisionMatrix M L (Matrix.diagonal fun i ↦ (κ i)⁻¹) := by
  have hκ_pos : ∀ i : Fin d, 0 < κ i := fun i ↦ lt_of_lt_of_le hM (hκ i).1
  refine ⟨hM, hML, Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (hκ_pos i), fun v ↦ ?_⟩
  have hmul : (Matrix.diagonal fun i ↦ (κ i)⁻¹) * Matrix.diagonal κ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 1; congr 1; ext i; exact inv_mul_cancel₀ (hκ_pos i).ne'
  rw [Matrix.inv_eq_right_inv hmul]
  have hquad : ⟪v, (Matrix.diagonal κ).toEuclideanLin v⟫ = ∑ i : Fin d, κ i * (v i) ^ 2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly : ((Matrix.diagonal κ).toEuclideanLin v) i = κ i * v i := by
      change ((Matrix.diagonal κ).mulVec v.ofLp) i = κ i * v i; rw [Matrix.mulVec_diagonal]
    rw [happly]; simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hquad, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hκ i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hκ i).2 (sq_nonneg _)⟩

/-- The identity covariance matrix $\mathbf{I}_d$ satisfies `IsBoundedPrecisionMatrix M L 1`
whenever $0 < M \le 1 \le L$. -/
theorem isBoundedPrecisionMatrix_one {M L : ℝ} (hM : 0 < M) (hM1 : M ≤ 1) (h1L : 1 ≤ L) :
    IsBoundedPrecisionMatrix M L (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [← show (Matrix.diagonal fun _ : Fin d ↦ (1 : ℝ)⁻¹) = (1 : Matrix (Fin d) (Fin d) ℝ) by simp]
  exact isBoundedPrecisionMatrix_diagonal hM (le_trans hM1 h1L) fun _ ↦ ⟨hM1, h1L⟩

/-- Counterexample to the intermediate positive-exponent determinant display
$|\Sigma|^{1/2} \le M^{d/2}$ (`BDEC.tex`, line 627): for $d = 1$, $M = 1/4$, $L = 1/2$, and
$\Sigma = 4 \mathbf{I}_1$, `IsBoundedPrecisionMatrix M L S` and $|\Sigma|^{1/2} \le M^{-d/2}$ hold,
whereas $|\Sigma|^{1/2} = 2 > 1/2 = M^{d/2}$. -/
theorem counterexample_sqrt_det_le_rpow_pos_half :
    ∃ (M L : ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ),
      0 < M ∧ M ≤ L ∧ IsBoundedPrecisionMatrix M L S ∧
      Real.sqrt S.det ≤ M ^ (-(1 : ℝ) / 2) ∧ ¬ (Real.sqrt S.det ≤ M ^ ((1 : ℝ) / 2)) := by
  let M : ℝ := 1 / 4
  let L : ℝ := 1 / 2
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ : Fin 1 ↦ (M⁻¹ : ℝ)
  have hM : 0 < M := by norm_num [M]
  have hML : M ≤ L := by norm_num [M, L]
  have hS : IsBoundedPrecisionMatrix M L S :=
    isBoundedPrecisionMatrix_diagonal hM hML fun _ ↦ ⟨le_rfl, hML⟩
  have hsqrt : Real.sqrt S.det = 2 := by
    rw [show S.det = 4 by simp [S, M], show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hMp : M ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show M = (1 / 2 : ℝ) ^ 2 by norm_num [M], Real.sqrt_sq (by norm_num)]
  refine ⟨M, L, S, hM, hML, hS, by simpa using (sqrt_det_le_rpow_neg_half hS).1, ?_⟩
  rw [hsqrt, hMp]; norm_num

/-- Shift-free lower bound on the Gaussian approximation exponent on $\mathbf{B}_2(\mu, R)$:
if $V$ is $M$-strongly convex and $L$-smooth with critical point $\mu$ ($\nabla V(\mu) = 0$),
$\Sigma$ satisfies `IsBoundedPrecisionMatrix M L S`, and $\|x - \mu\|_2 \le R$, then
$(V(x) - V(\mu)) - \frac{1}{2}\langle x - \mu, \Sigma^{-1}(x - \mu) \rangle \ge -(L - M) R^2 / 2$.
-/
theorem potential_sub_mode_sub_mahalanobis_ge {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hV : IsStronglyConvexSmoothPotential M L V)
    (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hS : IsBoundedPrecisionMatrix M L S) (hx : ‖x - μ‖ ≤ R) :
    -((L - M) * R ^ 2) / 2 ≤ (V x - V μ) - ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2 := by
  have hVx := (potential_sub_mode_quadratic_sandwich hV hgrad x).1
  have hSx := hS.quadratic_upper_bound (x - μ)
  have hmul : (L - M) * ‖x - μ‖ ^ 2 ≤ (L - M) * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (x - μ)) hx 2)
      (sub_nonneg.mpr hV.M_le_L)
  linarith

/-- Lower bound on the Gaussian approximation exponent on $\mathbf{B}_2(\mu, R)$ when
$V(\mu) = 0$:
$V(x) - \frac{1}{2}\langle x - \mu, \Sigma^{-1}(x - \mu) \rangle \ge -(L - M) R^2 / 2$. -/
theorem potential_sub_mahalanobis_ge_neg_half_sub_mul_sq {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hV : IsStronglyConvexSmoothPotential M L V)
    (hμ0 : V μ = 0) (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hS : IsBoundedPrecisionMatrix M L S) (hx : ‖x - μ‖ ≤ R) :
    -((L - M) * R ^ 2) / 2 ≤ V x - ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2 := by
  simpa [hμ0] using potential_sub_mode_sub_mahalanobis_ge hV hgrad hS hx

end ConvexSmoothAndPrecision

/-! ### 2. Gaussian Concentration Tail Bound and Partition-Function Lower Bound -/

section GaussianTailAndPartitionBound

/-- Tail probability $\Phi(R; L) = \Pr[\|X\|_2 \ge R]$ for an isotropic Gaussian vector
$X = L^{-1/2} Z \sim \mathcal{N}(0, L^{-1} \mathbf{I}_d)$, expressed via
$Z \sim \mathcal{N}(0, \mathbf{I}_d)$ on `EuclideanSpace ℝ (Fin d)` as
$\Pr[\|Z\|_2 \ge \sqrt{L} R]$. -/
def scaledGaussianTailProb (d : ℕ) (L R : ℝ) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | Real.sqrt L * R ≤ ‖z‖}

/-- Definitional unfolding of `scaledGaussianTailProb`. -/
theorem scaledGaussianTailProb_def (d : ℕ) (L R : ℝ) :
    scaledGaussianTailProb d L R =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | Real.sqrt L * R ≤ ‖z‖} := by rfl

/-- The tail probability `scaledGaussianTailProb d L R` is nonnegative. -/
theorem scaledGaussianTailProb_nonneg (d : ℕ) (L R : ℝ) :
    0 ≤ scaledGaussianTailProb d L R := measureReal_nonneg

/-- The tail probability `scaledGaussianTailProb d L R` is at most $1$. -/
theorem scaledGaussianTailProb_le_one (d : ℕ) (L R : ℝ) :
    scaledGaussianTailProb d L R ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Exact second moment $\mathbb{E}[\|Z\|_2^2] = d$ of the standard Gaussian vector
$Z \sim \mathcal{N}(0, \mathbf{I}_d)$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ z, ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = (d : ℝ) := by
  have hcoord (z : EuclideanSpace ℝ (Fin d)) :
      ‖z‖ ^ 2 = ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), z⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.inner_single_left]
  have hsingle (i : Fin d) :
      ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hcoord]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (TauCeti.Probability.memLp_inner_stdGaussian
      (EuclideanSpace.single i (1 : ℝ)) 2 (by simp)).integrable_sq]
  simp_rw [TauCeti.Probability.integral_sq_inner_stdGaussian, hsingle,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Expected Euclidean norm bound $\mathbb{E}[\|Z\|_2] \le \sqrt{d}$ for
$Z \sim \mathcal{N}(0, \mathbf{I}_d)$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem expected_norm_stdGaussian_le_sqrt_dim (d : ℕ) :
    ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ Real.sqrt (d : ℝ) := by
  have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
    integral_norm_sq_stdGaussian] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Sharp one-sided Gaussian concentration tail bounds for the Euclidean norm under
`stdGaussian (EuclideanSpace ℝ (Fin d))`: for all $s \ge 0$,
$\Pr[\|Z\|_2 \ge \mathbb{E}\|Z\|_2 + s] \le \exp(-s^2 / 2)$ and
$\Pr[\|Z\|_2 \ge \sqrt{d} + s] \le \exp(-s^2 / 2)$. -/
theorem measureReal_stdGaussian_norm_ge_add_le_exp (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z | (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) + s ≤ ‖z‖} ≤
      Real.exp (-s ^ 2 / 2) ∧
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z | Real.sqrt (d : ℝ) + s ≤ ‖z‖} ≤
      Real.exp (-s ^ 2 / 2) := by
  have hlip := ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    (E := EuclideanSpace ℝ (Fin d)) lipschitzWith_one_norm hs
  simp only [NNReal.coe_one, one_pow, mul_one] at hlip
  have hset_eq : {z : EuclideanSpace ℝ (Fin d) |
      (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) + s ≤ ‖z‖} =
      {z : EuclideanSpace ℝ (Fin d) |
        s ≤ ‖z‖ - ∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))} := by
    ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have h1 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {z | (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) + s ≤ ‖z‖} ≤
      Real.exp (-s ^ 2 / 2) := by rwa [hset_eq]
  have hmean := expected_norm_stdGaussian_le_sqrt_dim d
  have hsub : {z : EuclideanSpace ℝ (Fin d) | Real.sqrt (d : ℝ) + s ≤ ‖z‖} ⊆
      {z : EuclideanSpace ℝ (Fin d) |
        (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) + s ≤ ‖z‖} :=
    fun _ hz ↦ by simp only [Set.mem_ofPred_eq] at hz ⊢; linarith
  exact ⟨h1, (measureReal_mono hsub).trans h1⟩

/-- Gaussian concentration tail bound for the scaled norm probability $\Phi(R; L)$:
for $L > 0$ and $R \ge \sqrt{d / L}$, $\Phi(R; L) \le \exp(-(L / 2)(R - \sqrt{d / L})^2)$. -/
theorem scaledGaussianTailProb_le_exp (d : ℕ) {L R : ℝ} (hL : 0 < L)
    (hR : Real.sqrt ((d : ℝ) / L) ≤ R) :
    scaledGaussianTailProb d L R ≤
      Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2) := by
  let s : ℝ := Real.sqrt L * (R - Real.sqrt ((d : ℝ) / L))
  have hs : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg L) (sub_nonneg.mpr hR)
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hadd : Real.sqrt (d : ℝ) + s = Real.sqrt L * R := by
    dsimp [s]; rw [Real.sqrt_div (Nat.cast_nonneg d), mul_sub, mul_div_cancel₀ _ hsqrt_pos.ne']
    ring
  have hexp : -s ^ 2 / 2 = -(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2 := by
    dsimp [s]; rw [mul_pow, Real.sq_sqrt hL.le]; ring
  have hbound := (measureReal_stdGaussian_norm_ge_add_le_exp d hs).2
  rw [scaledGaussianTailProb_def, ← hadd]
  rw [hexp] at hbound
  exact hbound

/-- When $L > 0$ and $R > \sqrt{d / L}$, $1 - \Phi(R; L)$ is strictly positive. -/
theorem one_sub_scaledGaussianTailProb_pos (d : ℕ) {L R : ℝ} (hL : 0 < L)
    (hR : Real.sqrt ((d : ℝ) / L) < R) :
    0 < 1 - scaledGaussianTailProb d L R := by
  have hle := scaledGaussianTailProb_le_exp d hL hR.le
  have hsub_pos : 0 < R - Real.sqrt ((d : ℝ) / L) := sub_pos.mpr hR
  have hexp_lt : Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < (L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2 := by positivity
    linarith
  linarith

private lemma stdGaussian_measureReal_ball_eq_setIntegral (d : ℕ) (r : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 r) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
          Real.exp (-‖z‖ ^ 2 / 2) ∂volume := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
  have hg_meas : AEStronglyMeasurable g
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) :=
    (by dsimp [g]; fun_prop : Continuous g).aestronglyMeasurable
  have hint := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg) hg_meas
  rw [measureReal_def, TauCeti.Probability.stdGaussian_eq_withDensity,
    withDensity_apply _ measurableSet_ball]
  simp only [Fintype.card_fin]
  change (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
    ENNReal.ofReal (g x) ∂volume).toReal = _
  rw [← hint, integral_const_mul]

/-- Exact Gaussian ball integral formula on $\mathbf{B}_2(\mu, R)$: for $L > 0$,
$\int_{\mathbf{B}_2(\mu, R)} \exp(-(L / 2)\|x - \mu\|_2^2)\,dx
= ((2\pi)^{d/2} / L^{d/2}) (1 - \Phi(R; L))$. -/
theorem setIntegral_exp_neg_half_mul_norm_sub_sq_ball (d : ℕ)
    (μ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) (R : ℝ) :
    ∫ x in Metric.ball μ R, Real.exp (-(L / 2) * ‖x - μ‖ ^ 2) ∂volume =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2)) *
        (1 - scaledGaussianTailProb d L R) := by
  let c : ℝ := Real.sqrt L
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hL
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.subRight μ).trans (Homeomorph.smulOfNeZero c hc_ne).toMeasurableEquiv
  have he_apply (x : EuclideanSpace ℝ (Fin d)) : e x = c • (x - μ) := rfl
  have hmap_vol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map e =
      ENNReal.ofReal |(c ^ d)⁻¹| • volume := by
    have he_comp : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (c • ·) ∘ (· - μ) := rfl
    rw [he_comp, ← Measure.map_map (measurable_const_smul c) (measurable_sub_const μ),
      map_sub_right_eq_self, Measure.map_addHaar_smul volume hc_ne, finrank_euclideanSpace_fin]
  have hpre : e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R) = Metric.ball μ R := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, he_apply, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
    exact mul_lt_mul_iff_right₀ hc_pos
  have hint_map : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R),
      Real.exp (-‖z‖ ^ 2 / 2) ∂(volume.map e) =
      ∫ x in Metric.ball μ R, Real.exp (-(L / 2) * ‖x - μ‖ ^ 2) ∂volume := by
    rw [e.measurableEmbedding.setIntegral_map, hpre]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [he_apply, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, Real.sq_sqrt hL.le]
    congr 1; ring
  have hc_pow_pos : 0 < c ^ d := pow_pos hc_pos d
  have hc_rpow : c ^ d = L ^ ((d : ℝ) / 2) := by
    dsimp [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; ring
  have hint_smul : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R),
      Real.exp (-‖z‖ ^ 2 / 2) ∂(volume.map e) =
      (L ^ ((d : ℝ) / 2))⁻¹ *
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R),
          Real.exp (-‖z‖ ^ 2 / 2) ∂volume := by
    rw [hmap_vol, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hc_pow_pos), hc_rpow]
  have hcompl : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R)) =
      1 - scaledGaussianTailProb d L R := by
    have hset : {z : EuclideanSpace ℝ (Fin d) | c * R ≤ ‖z‖} =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R))ᶜ := by
      ext z; simp [Metric.mem_ball, dist_zero_right]
    have hsum : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R)) +
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R))ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right measurableSet_ball.compl,
        Set.union_compl_self, probReal_univ]
    rw [scaledGaussianTailProb_def, hset]; linarith
  have hstd := stdGaussian_measureReal_ball_eq_setIntegral d (c * R)
  rw [hcompl, show (2 * Real.pi) ^ (-(d : ℝ) / 2) = ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]] at hstd
  have h2pi_pos : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hint_ball : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R),
      Real.exp (-‖z‖ ^ 2 / 2) ∂volume =
      (2 * Real.pi) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d L R) := by
    calc ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R),
          Real.exp (-‖z‖ ^ 2 / 2) ∂volume
        = (2 * Real.pi) ^ ((d : ℝ) / 2) *
            (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ *
              ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (c * R),
                Real.exp (-‖z‖ ^ 2 / 2) ∂volume) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
      _ = (2 * Real.pi) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d L R) := by rw [← hstd]
  rw [← hint_map, hint_smul, hint_ball]; ring

/-- General partition-function lower bound on $\mathbf{B}_2(\mu, R)$ for any integrable Gibbs weight
satisfying $V(x) \le (L / 2)\|x - \mu\|_2^2$ on $\mathbf{B}_2(\mu, R)$ ($L > 0$):
$Z_\pi \ge ((2\pi)^{d/2} / L^{d/2}) (1 - \Phi(R; L))$. -/
theorem gibbsPartitionFunction_ball_ge_mul_one_sub_tail_of_le
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)} {L R : ℝ} (hL : 0 < L)
    (hV_int : IntegrableOn (fun x ↦ Real.exp (-V x)) (Metric.ball μ R) volume)
    (hV_le : ∀ x ∈ Metric.ball μ R, V x ≤ (L / 2) * ‖x - μ‖ ^ 2) :
    ((2 * Real.pi) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2)) * (1 - scaledGaussianTailProb d L R) ≤
      gibbsPartitionFunction (Metric.ball μ R) V := by
  rw [← setIntegral_exp_neg_half_mul_norm_sub_sq_ball d μ hL R, gibbsPartitionFunction_def]
  have hgauss_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(L / 2) * ‖x - μ‖ ^ 2)) (Metric.ball μ R) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(L / 2) * ‖x - μ‖ ^ 2)) := by fun_prop
    refine (integrableOn_const measure_ball_lt_top.ne (C := (1 : ℝ))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have : 0 ≤ (L / 2) * ‖x - μ‖ ^ 2 := by positivity
    linarith
  refine setIntegral_mono_on hgauss_int hV_int measurableSet_ball fun x hx ↦ ?_
  rw [Real.exp_le_exp]; have h := hV_le x hx; linarith

/-- Shift-free partition-function lower bound for the normalized potential
$x \mapsto V(x) - V(\mu)$ without assuming $V(\mu) = 0$. -/
theorem gibbsPartitionFunction_sub_ball_ge_mul_one_sub_tail {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V) (hgrad : ProbabilityTheory.eucGrad V μ = 0) :
    ((2 * Real.pi) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2)) * (1 - scaledGaussianTailProb d L R) ≤
      gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) := by
  have hM : 0 < M := hV.M_pos
  have hV_cont : Continuous (fun x ↦ Real.exp (-(V x - V μ))) :=
    Real.continuous_exp.comp (hV.continuous.sub continuous_const).neg
  have hV_int : IntegrableOn (fun x ↦ Real.exp (-(V x - V μ))) (Metric.ball μ R) volume := by
    refine (integrableOn_const measure_ball_lt_top.ne (C := (1 : ℝ))).mono'
      hV_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have hlow := (potential_sub_mode_quadratic_sandwich hV hgrad x).1
    have : 0 ≤ (M / 2) * ‖x - μ‖ ^ 2 := by positivity
    linarith
  exact gibbsPartitionFunction_ball_ge_mul_one_sub_tail_of_le hV.L_pos hV_int fun x _ ↦
    (potential_sub_mode_quadratic_sandwich hV hgrad x).2

/-- Partition-function lower bound in terms of $\Phi(R; L)$ for any $M$-strongly convex and
$L$-smooth potential $V$ with mode $\mu$ ($V(\mu) = 0$, $\nabla V(\mu) = 0$):
$Z_\pi = \int_{\mathbf{B}_2(\mu, R)} \exp(-V(x))\,dx \ge ((2\pi)^{d/2} / L^{d/2}) (1 - \Phi(R; L))$.
-/
theorem gibbsPartitionFunction_ball_ge_mul_one_sub_tail {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V)
    (hμ0 : V μ = 0) (hgrad : ProbabilityTheory.eucGrad V μ = 0) :
    ((2 * Real.pi) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2)) * (1 - scaledGaussianTailProb d L R) ≤
      gibbsPartitionFunction (Metric.ball μ R) V := by
  simpa [hμ0] using gibbsPartitionFunction_sub_ball_ge_mul_one_sub_tail (R := R) hV hgrad

/-- Shift-free exponential partition-function lower bound on $\mathbf{B}_2(\mu, R)$ for
$y \mapsto V(y) - V(\mu)$ when $R \ge \sqrt{d / L}$. -/
theorem gibbsPartitionFunction_sub_ball_ge_of_smooth {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V) (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hR : Real.sqrt ((d : ℝ) / L) ≤ R) :
    ((2 * Real.pi) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2)) *
        (1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2)) ≤
      gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) := by
  have hL : 0 < L := hV.L_pos
  have htail := scaledGaussianTailProb_le_exp d hL hR
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left htail 1) (by positivity)).trans
    (gibbsPartitionFunction_sub_ball_ge_mul_one_sub_tail hV hgrad)

/-- Exponential partition-function lower bound on $\mathbf{B}_2(\mu, R)$ for any $M$-strongly
convex and $L$-smooth potential $V$ with mode $\mu$ ($V(\mu) = 0$, $\nabla V(\mu) = 0$) and radius
$R \ge \sqrt{d / L}$:
$Z_\pi \ge ((2\pi)^{d/2} / L^{d/2}) [1 - \exp(-(L / 2)(R - \sqrt{d / L})^2)]$. -/
theorem gibbsPartitionFunction_ball_ge_of_smooth {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V)
    (hμ0 : V μ = 0) (hgrad : ProbabilityTheory.eucGrad V μ = 0) (hR : Real.sqrt ((d : ℝ) / L) ≤ R) :
    ((2 * Real.pi) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2)) *
        (1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2)) ≤
      gibbsPartitionFunction (Metric.ball μ R) V := by
  simpa [hμ0] using gibbsPartitionFunction_sub_ball_ge_of_smooth hV hgrad hR

/-- Strict positivity of `gibbsPartitionFunction (Metric.ball μ R) V` for any $M$-strongly convex
and $L$-smooth potential $V$ with critical point $\mu$ ($\nabla V(\mu) = 0$) when
$R > \sqrt{d / L}$, without requiring $V(\mu) = 0$. -/
theorem gibbsPartitionFunction_ball_pos_of_lt_radius {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V)
    (hgrad : ProbabilityTheory.eucGrad V μ = 0) (hR : Real.sqrt ((d : ℝ) / L) < R) :
    0 < gibbsPartitionFunction (Metric.ball μ R) V := by
  have hL : 0 < L := hV.L_pos
  have hsub_pos : 0 < gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) :=
    lt_of_lt_of_le (mul_pos (by positivity) (one_sub_scaledGaussianTailProb_pos d hL hR))
      (gibbsPartitionFunction_sub_ball_ge_mul_one_sub_tail hV hgrad)
  rw [gibbsPartitionFunction_sub_const] at hsub_pos
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (V μ))).mp hsub_pos

end GaussianTailAndPartitionBound

end Papers.arxiv_2305_05529
