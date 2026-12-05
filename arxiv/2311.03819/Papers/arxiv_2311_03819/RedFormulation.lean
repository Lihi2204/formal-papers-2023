module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasquale Cascarano, Alessandro Benfenati,
   Ulugbek S. Kamilov, and Xiaojian Xu, "Constrained Regularization by Denoising with Automatic
   Parameter Selection", arXiv:2311.03819, https://arxiv.org/abs/2311.03819. Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Constrained Regularization by Denoising: Problem Formulation and Splitting

Formalization of the linear inverse problem setup, Regularization by Denoising (RED),
fixed-point convexity for demicontractive denoisers (RED-PRO), the Constrained RED (CRED)
problem, Weierstrass existence, and variable splitting from Sections 1 and 2 (lines 1–15) of
Pasquale Cascarano, Alessandro Benfenati, Ulugbek S. Kamilov, and Xiaojian Xu, *Constrained
Regularization by Denoising with Automatic Parameter Selection* (`arXiv:2311.03819`).

## Main declarations

* Inverse problem, AWGN fidelity, and regularized models: `ConstrainedRED.IsLinearInverseProblem`,
  `ConstrainedRED.awgnFidelity`, `ConstrainedRED.hasGradientAt_awgnFidelity`,
  `ConstrainedRED.convexOn_awgnFidelity`, `ConstrainedRED.regularizedObj`,
  `ConstrainedRED.IsRegularizedMin`, `ConstrainedRED.redUnconstrainedObj`.
* RED regularizer, gradient, convexity, and sharpness: `ConstrainedRED.redFunctional`,
  `ConstrainedRED.continuous_redFunctional`,
  `ConstrainedRED.redFunctional_eq_zero_of_mem_fixedPoints`,
  `ConstrainedRED.redFunctional_nonneg_of_norm_le`, `ConstrainedRED.IsLocallyHomogeneousAt`,
  `ConstrainedRED.hasFDerivAt_apply_self_of_isLocallyHomogeneousAt`,
  `ConstrainedRED.fderiv_apply_self_of_isLocallyHomogeneousAt`,
  `ConstrainedRED.hasGradientAt_redFunctional`,
  `ConstrainedRED.convexOn_redFunctional_of_lipschitzWith_one`,
  `ConstrainedRED.errata_redFunctional_not_convex_of_two_smul`.
* Demicontractive fixed-point sets and RED-PRO:
  `ConstrainedRED.isDemicontractiveOn_of_lipschitzWith_one`,
  `ConstrainedRED.convex_fixedPoints_of_isDemicontractiveOn`,
  `ConstrainedRED.isClosed_fixedPoints_of_isDemicontractiveOn`,
  `ConstrainedRED.exists_not_convex_fixedPoints_demicontractive_one`, `ConstrainedRED.IsRedProMin`,
  `ConstrainedRED.exists_isRedProMin_of_isDemicontractiveOn_of_injective`.
* CRED formulation, Weierstrass existence, and singular-matrix sharpness:
  `ConstrainedRED.credThreshold`, `ConstrainedRED.credSqThreshold`,
  `ConstrainedRED.credFeasibleSet`, `ConstrainedRED.IsCredMin`,
  `ConstrainedRED.isClosed_credFeasibleSet`, `ConstrainedRED.convex_credFeasibleSet`,
  `ConstrainedRED.isBounded_credFeasibleSet_of_injective`,
  `ConstrainedRED.isCompact_credFeasibleSet_of_injective`,
  `ConstrainedRED.nonempty_credFeasibleSet_of_injective`,
  `ConstrainedRED.exists_isCredMin_of_continuous_of_injective`,
  `ConstrainedRED.exists_not_isBounded_credFeasibleSet_singular_fin2`,
  `ConstrainedRED.exists_not_exists_isCredMin_singular_fin2`.
* Discrepancy ball, indicator, and variable splitting: `ConstrainedRED.discrepancyBall`,
  `ConstrainedRED.discrepancyBall_eq_closedBall`, `ConstrainedRED.convex_discrepancyBall`,
  `ConstrainedRED.isClosed_discrepancyBall`, `ConstrainedRED.ballIndicator`,
  `ConstrainedRED.credSplitObj`, `ConstrainedRED.IsCredSplitMin`,
  `ConstrainedRED.isCredSplitMin_iff_isCredMin`,
  `ConstrainedRED.exists_isCredMin_nonempty_witness_fin2`.

## Source correspondence

Anchored to `introduction.tex` and
`method.tex` (lines 1–15):

* `introduction.tex` (`\label{inverse-problem}`, lines 4–27):
  `IsLinearInverseProblem`, `awgnFidelity`, `hasGradientAt_awgnFidelity`, `convexOn_awgnFidelity`,
  `regularizedObj`, `IsRegularizedMin`, `redFunctional`, `redUnconstrainedObj`,
  `IsLocallyHomogeneousAt`, `fderiv_apply_self_of_isLocallyHomogeneousAt`,
  `hasGradientAt_redFunctional`, `convexOn_redFunctional_of_lipschitzWith_one`,
  `errata_redFunctional_not_convex_of_two_smul`, `isDemicontractiveOn_of_lipschitzWith_one`,
  `convex_fixedPoints_of_isDemicontractiveOn`, `isClosed_fixedPoints_of_isDemicontractiveOn`,
  `exists_not_convex_fixedPoints_demicontractive_one`, `IsRedProMin`.
* `method.tex` (`\label{eq:constrained}`, lines 1–15):
  `credThreshold`, `credSqThreshold`, `credFeasibleSet`, `IsCredMin`, `isClosed_credFeasibleSet`,
  `convex_credFeasibleSet`, `isBounded_credFeasibleSet_of_injective`,
  `isCompact_credFeasibleSet_of_injective`, `nonempty_credFeasibleSet_of_injective`,
  `exists_isCredMin_of_continuous_of_injective`,
  `exists_not_isBounded_credFeasibleSet_singular_fin2`,
  `exists_not_exists_isCredMin_singular_fin2`, `discrepancyBall`, `ballIndicator`, `credSplitObj`,
  `IsCredSplitMin`, `isCredSplitMin_iff_isCredMin`.

## Formalization Notes

* `introduction.tex`, line 23 (statement discrepancy — missing nonexpansiveness hypothesis for
  RED convexity):
  the text states that differentiability, local homogeneity, and a symmetric Jacobian suffice for
  convexity of $\rho_{\mathrm{RED}}$, whereas an additional contraction/monotonicity hypothesis
  such as `LipschitzWith 1 f` is required (`convexOn_redFunctional_of_lipschitzWith_one`);
  `errata_redFunctional_not_convex_of_two_smul` gives a counterexample `f x = 2 • x` satisfying
  every stated condition on `EuclideanSpace ℝ (Fin n)` (`[Nonempty (Fin n)]`) for which
  `redFunctional f` is strictly concave and fails `ConvexOn ℝ Set.univ`.
* `method.tex`, line 10 (statement discrepancy — missing injectivity and nonemptiness conditions):
  the Weierstrass existence argument assumes the constraint set $\{x \mid \|A x - b\|_2^2 \le
  \delta\}$ is bounded and nonempty, which requires injectivity of `A` and feasibility (`0 ≤ δ`);
  `exists_not_isBounded_credFeasibleSet_singular_fin2` and
  `exists_not_exists_isCredMin_singular_fin2` exhibit a rank-1 matrix on `Fin 2` with an
  unbounded feasible set and no CRED minimizer even for a `1`-Lipschitz denoiser.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix NNReal

namespace ConstrainedRED

/-! ### 1. Linear inverse problem, AWGN data fidelity, and regularized models -/

section LinearInverseProblem

variable {n : ℕ}

/-- Linear inverse problem model `b = A x + eta` in `ℝⁿ` with
measurement operator `A : Matrix (Fin n) (Fin n) ℝ`, unknown `x`, measurement `b`, and noise
`eta`. -/
def IsLinearInverseProblem (A : Matrix (Fin n) (Fin n) ℝ)
    (x b eta : EuclideanSpace ℝ (Fin n)) : Prop :=
  b = Matrix.toEuclideanLin A x + eta

theorem isLinearInverseProblem_def (A : Matrix (Fin n) (Fin n) ℝ)
    (x b eta : EuclideanSpace ℝ (Fin n)) :
    IsLinearInverseProblem A x b eta = (b = Matrix.toEuclideanLin A x + eta) := rfl

@[simp, grind =] theorem isLinearInverseProblem_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {x b eta : EuclideanSpace ℝ (Fin n)} :
    IsLinearInverseProblem A x b eta ↔ b = Matrix.toEuclideanLin A x + eta := Iff.rfl

/-- Residual norm identity for `IsLinearInverseProblem`: `‖A x - b‖ = ‖eta‖`. -/
theorem IsLinearInverseProblem.norm_sub_eq_norm {A : Matrix (Fin n) (Fin n) ℝ}
    {x b eta : EuclideanSpace ℝ (Fin n)} (h : IsLinearInverseProblem A x b eta) :
    ‖Matrix.toEuclideanLin A x - b‖ = ‖eta‖ := by
  rw [isLinearInverseProblem_iff] at h
  rw [show Matrix.toEuclideanLin A x - b = -eta by rw [h]; abel, norm_neg]

/-- Additive white Gaussian noise (AWGN) least-squares data-fidelity term
`ℓ(x; b) = (1 / 2) * ‖A x - b‖ ^ 2`. -/
def awgnFidelity (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A x - b‖ ^ 2

theorem awgnFidelity_def (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    awgnFidelity A b x = (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A x - b‖ ^ 2 := rfl

/-- Nonnegativity of `awgnFidelity`. -/
theorem awgnFidelity_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ awgnFidelity A b x := by rw [awgnFidelity_def]; positivity

@[simp, grind =] theorem awgnFidelity_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    awgnFidelity A b x = 0 ↔ Matrix.toEuclideanLin A x = b := by
  rw [awgnFidelity_def]; simp [sub_eq_zero]

private lemma continuous_toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ Matrix.toEuclideanLin A x) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.congr fun x ↦ Matrix.toEuclideanCLM_apply A x

/-- Continuity of `awgnFidelity A b`. -/
theorem continuous_awgnFidelity (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Continuous (awgnFidelity A b) :=
  continuous_const.mul (((continuous_toEuclideanLin A).sub continuous_const).norm.pow 2)

private lemma inner_toEuclideanLin_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Aᵀ u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin A v⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Gradient of `awgnFidelity A b` at `x`: `∇_x ((1 / 2) * ‖A x - b‖ ^ 2) = Aᵀ (A x - b)`. -/
theorem hasGradientAt_awgnFidelity (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (awgnFidelity A b)
      (Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b)) x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hsub : HasFDerivAt (fun y ↦ Matrix.toEuclideanLin A y - b) T x := by
    simpa [T, Matrix.toEuclideanCLM_apply] using T.hasFDerivAt.sub_const b
  have hcomp := (hasFDerivAt_half_norm_sq (Matrix.toEuclideanLin A x - b)).comp x hsub
  have hclm : (innerSL ℝ (Matrix.toEuclideanLin A x - b)).comp T =
      innerSL ℝ (Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b)) := by
    ext v; simp [T, inner_toEuclideanLin_transpose]
  rw [hclm] at hcomp; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hcomp

/-- Global convexity of `awgnFidelity A b` on `ℝⁿ`. -/
theorem convexOn_awgnFidelity (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (awgnFidelity A b) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_awgnFidelity A b z)]
  intro x _ y _
  rw [show Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A y - b) -
      Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b) =
      Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A (y - x)) by
    rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub]]
  rw [inner_toEuclideanLin_transpose, real_inner_self_eq_norm_sq]; exact sq_nonneg _

/-- General regularized objective `ℓ(x) + λ ρ(x)`. -/
def regularizedObj {E : Type*} (fidelity reg : E → ℝ) (lam : ℝ) (x : E) : ℝ :=
  fidelity x + lam * reg x

theorem regularizedObj_def {E : Type*} (fidelity reg : E → ℝ) (lam : ℝ) (x : E) :
    regularizedObj fidelity reg lam x = fidelity x + lam * reg x := rfl

@[simp] theorem regularizedObj_zero {E : Type*} (fidelity reg : E → ℝ) (x : E) :
    regularizedObj fidelity reg 0 x = fidelity x := by simp [regularizedObj_def]

/-- Global minimizer predicate for `regularizedObj`. -/
def IsRegularizedMin {E : Type*} (fidelity reg : E → ℝ) (lam : ℝ) (xStar : E) : Prop :=
  IsMinOn (regularizedObj fidelity reg lam) Set.univ xStar

theorem isRegularizedMin_def {E : Type*} (fidelity reg : E → ℝ) (lam : ℝ) (xStar : E) :
    IsRegularizedMin fidelity reg lam xStar =
      IsMinOn (regularizedObj fidelity reg lam) Set.univ xStar := rfl

@[simp, grind =] theorem isRegularizedMin_iff {E : Type*} (fidelity reg : E → ℝ) (lam : ℝ)
    (xStar : E) : IsRegularizedMin fidelity reg lam xStar ↔
      ∀ x, regularizedObj fidelity reg lam xStar ≤ regularizedObj fidelity reg lam x :=
  isMinOn_univ_iff

end LinearInverseProblem

/-! ### 2. RED regularization functional, gradient, and convexity -/

section LocalHomogeneity

/-- Local homogeneity of `f : E → E` at `x`: there exists `ε > 0` such that
`f (c • x) = c • f x` for all `c ∈ (1 - ε, 1 + ε)`. -/
def IsLocallyHomogeneousAt {E : Type*} [SMul ℝ E] (f : E → E) (x : E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ Set.Ioo (1 - ε) (1 + ε), f (c • x) = c • f x

theorem isLocallyHomogeneousAt_def {E : Type*} [SMul ℝ E] (f : E → E) (x : E) :
    IsLocallyHomogeneousAt f x =
      (∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ Set.Ioo (1 - ε) (1 + ε), f (c • x) = c • f x) := rfl

@[simp, grind =] theorem isLocallyHomogeneousAt_iff {E : Type*} [SMul ℝ E] {f : E → E} {x : E} :
    IsLocallyHomogeneousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ Set.Ioo (1 - ε) (1 + ε), f (c • x) = c • f x := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_smul_const (v : E) : HasDerivAt (fun c : ℝ ↦ c • v) v 1 := by
  have h0 := (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt (x := (1 : ℝ)).hasDerivAt
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h0
  exact h0.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun c ↦ (ContinuousLinearMap.toSpanSingleton_apply ℝ v c).symm)

/-- **Euler homogeneity identity** (`HasFDerivAt` form): if `f` has Fréchet derivative `Df` at
`x` and is locally homogeneous at `x`, then `Df x = f x`. -/
theorem hasFDerivAt_apply_self_of_isLocallyHomogeneousAt {f : E → E} {Df : E →L[ℝ] E} {x : E}
    (hf : HasFDerivAt f Df x) (hhom : IsLocallyHomogeneousAt f x) : Df x = f x := by
  obtain ⟨ε, hε, hc⟩ := hhom
  have hcomp : HasDerivAt (fun c : ℝ ↦ f (c • x)) (Df x) 1 := by
    have hf1 : HasFDerivAt f Df ((1 : ℝ) • x) := by simpa only [one_smul] using hf
    simpa [Function.comp_def] using hf1.comp_hasDerivAt 1 (hasDerivAt_smul_const x)
  have hev : (fun c : ℝ ↦ f (c • x)) =ᶠ[𝓝 (1 : ℝ)] fun c : ℝ ↦ c • f x :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hc
  exact hcomp.unique ((hasDerivAt_smul_const (f x)).congr_of_eventuallyEq hev)

/-- **Euler homogeneity identity** (`fderiv` form): if `f` is differentiable and locally
homogeneous at `x`, then `fderiv ℝ f x x = f x`. -/
theorem fderiv_apply_self_of_isLocallyHomogeneousAt {f : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hhom : IsLocallyHomogeneousAt f x) : fderiv ℝ f x x = f x :=
  hasFDerivAt_apply_self_of_isLocallyHomogeneousAt hf.hasFDerivAt hhom

end LocalHomogeneity

section RedFunctional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Regularization by Denoising (RED) functional `ρ_RED(x) = (1 / 2) * ⟪x, x - f x⟫_ℝ`
(`introduction.tex`, line 21) on a real inner product space `E`. -/
def redFunctional (f : E → E) (x : E) : ℝ := (1 / 2 : ℝ) * ⟪x, x - f x⟫_ℝ

theorem redFunctional_def (f : E → E) (x : E) :
    redFunctional f x = (1 / 2 : ℝ) * ⟪x, x - f x⟫_ℝ := rfl

@[simp]
theorem redFunctional_zero (f : E → E) : redFunctional f 0 = 0 := by simp [redFunctional_def]

@[simp] theorem redFunctional_id (x : E) :
    redFunctional (id : E → E) x = 0 := by simp [redFunctional_def]

/-- Continuity of `redFunctional f` whenever `f` is continuous. -/
theorem continuous_redFunctional {f : E → E} (hf : Continuous f) :
    Continuous (redFunctional f) :=
  continuous_const.mul (continuous_id.inner (continuous_id.sub hf))

/-- On any fixed point of `f`, `redFunctional f` vanishes. -/
theorem redFunctional_eq_zero_of_mem_fixedPoints {f : E → E} {x : E}
    (hx : x ∈ Function.fixedPoints f) : redFunctional f x = 0 := by
  simp [redFunctional_def, hx.eq]

/-- Nonnegativity of `redFunctional f x` whenever `‖f x‖ ≤ ‖x‖`. -/
theorem redFunctional_nonneg_of_norm_le {f : E → E} {x : E} (hfx : ‖f x‖ ≤ ‖x‖) :
    0 ≤ redFunctional f x := by
  rw [redFunctional_def, inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪x, f x⟫_ℝ ≤ ‖x‖ ^ 2 := (real_inner_le_norm x (f x)).trans
    ((mul_le_mul_of_nonneg_left hfx (norm_nonneg x)).trans_eq (sq ‖x‖).symm)
  linarith

/-- Unconstrained RED objective `(1 / 2) * ‖A x - b‖ ^ 2 + lam * ρ_RED(x)` combining AWGN data
fidelity and `redFunctional`. -/
def redUnconstrainedObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  regularizedObj (awgnFidelity A b) (redFunctional f) lam x

theorem redUnconstrainedObj_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    redUnconstrainedObj A b f lam x = awgnFidelity A b x + lam * redFunctional f x := rfl

/-- Fréchet derivative form of the **RED Gradient Theorem**: if `f` has symmetric Fréchet
derivative `Df` at `x` and is locally homogeneous at `x`, then
`HasFDerivAt (redFunctional f) (innerSL ℝ (x - f x)) x`. -/
theorem hasFDerivAt_redFunctional {f : E → E} {Df : E →L[ℝ] E} {x : E}
    (hf : HasFDerivAt f Df x) (hhom : IsLocallyHomogeneousAt f x)
    (hsym : ∀ u v : E, ⟪Df u, v⟫_ℝ = ⟪u, Df v⟫_ℝ) :
    HasFDerivAt (redFunctional f) (innerSL ℝ (x - f x)) x := by
  have heuler : Df x = f x := hasFDerivAt_apply_self_of_isLocallyHomogeneousAt hf hhom
  have hsmul := ((hasFDerivAt_id x).inner ℝ ((hasFDerivAt_id x).sub hf)).const_smul (1 / 2 : ℝ)
  dsimp only [id_eq, Pi.sub_apply] at hsmul
  have hclm : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, x - f x)).comp
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E - Df))) =
      innerSL ℝ (x - f x) := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, FunLike.coe_sub,
      Pi.sub_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
    have hDx : ⟪x, Df v⟫_ℝ = ⟪f x, v⟫_ℝ := by rw [← hsym x v, heuler]
    rw [inner_sub_right, hDx, inner_sub_right, inner_sub_left]
    linarith [real_inner_comm x v, real_inner_comm (f x) v]
  rw [hclm] at hsmul
  exact hsmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [redFunctional_def, smul_eq_mul])

/-- **RED Gradient Theorem** (`introduction.tex`, line 23): on a real Hilbert space `E`, if `f`
has Fréchet derivative `Df` at `x`, is locally homogeneous at `x`, and has symmetric derivative
`Df`, then `∇ ρ_RED(x) = x - f x`. -/
theorem hasGradientAt_redFunctional [CompleteSpace E] {f : E → E} {Df : E →L[ℝ] E} {x : E}
    (hf : HasFDerivAt f Df x) (hhom : IsLocallyHomogeneousAt f x)
    (hsym : ∀ u v : E, ⟪Df u, v⟫_ℝ = ⟪u, Df v⟫_ℝ) :
    HasGradientAt (redFunctional f) (x - f x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_redFunctional hf hhom hsym)

/-- **Repaired RED Convexity Theorem**: on a real Hilbert space `E`, if `f` is everywhere
Fréchet differentiable with symmetric derivative `Df`, locally homogeneous everywhere, and
nonexpansive (`LipschitzWith 1 f`), then `redFunctional f` is convex on `Set.univ`. -/
theorem convexOn_redFunctional_of_lipschitzWith_one [CompleteSpace E] {f : E → E}
    {Df : E → E →L[ℝ] E} (hf : ∀ x, HasFDerivAt f (Df x) x)
    (hhom : ∀ x, IsLocallyHomogeneousAt f x)
    (hsym : ∀ x u v, ⟪Df x u, v⟫_ℝ = ⟪u, Df x v⟫_ℝ)
    (hlip : LipschitzWith 1 f) : ConvexOn ℝ Set.univ (redFunctional f) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_redFunctional (hf x) (hhom x) (hsym x))]
  intro x _ y _
  rw [show (y - f y) - (x - f x) = (y - x) - (f y - f x) by abel, inner_sub_left,
    real_inner_self_eq_norm_sq]
  have hdist : ‖f y - f x‖ ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hlip.dist_le_mul y x
  have hcs : ⟪f y - f x, y - x⟫_ℝ ≤ ‖y - x‖ ^ 2 := (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hdist (norm_nonneg _)).trans_eq (sq _).symm)
  linarith

/-- Gradient of `redUnconstrainedObj A b f lam` at `x` under the RED gradient conditions. -/
theorem hasGradientAt_redUnconstrainedObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : ℝ) (hf : HasFDerivAt f Df x)
    (hhom : IsLocallyHomogeneousAt f x) (hsym : ∀ u v, ⟪Df u, v⟫_ℝ = ⟪u, Df v⟫_ℝ) :
    HasGradientAt (redUnconstrainedObj A b f lam)
      (Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b) + lam • (x - f x)) x := by
  have hadd := (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_awgnFidelity A b x)).add
    ((hasFDerivAt_redFunctional hf hhom hsym).const_smul lam)
  rw [show innerSL ℝ (Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b)) +
      lam • innerSL ℝ (x - f x) =
      innerSL ℝ (Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b) + lam • (x - f x)) by
    ext v; simp] at hadd
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hadd

/-- Global convexity of `redUnconstrainedObj A b f lam` for `0 ≤ lam` and `1`-Lipschitz
denoiser `f` satisfying the RED gradient assumptions. -/
theorem convexOn_redUnconstrainedObj_of_lipschitzWith_one {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} (hlam : 0 ≤ lam) (hf : ∀ x, HasFDerivAt f (Df x) x)
    (hhom : ∀ x, IsLocallyHomogeneousAt f x)
    (hsym : ∀ x u v, ⟪Df x u, v⟫_ℝ = ⟪u, Df x v⟫_ℝ) (hlip : LipschitzWith 1 f) :
    ConvexOn ℝ Set.univ (redUnconstrainedObj A b f lam) :=
  (convexOn_awgnFidelity A b).add
    ((convexOn_redFunctional_of_lipschitzWith_one hf hhom hsym hlip).smul hlam)

/-- **RED convexity disproof** (`introduction.tex`, line 23): on `EuclideanSpace ℝ (Fin n)` with
`[Nonempty (Fin n)]`, the linear denoiser `f x = 2 • x` is `ContDiff ℝ ⊤`, globally
homogeneous, and has symmetric Fréchet derivative `2 • id` everywhere, yet `redFunctional f`
equals `-(1 / 2) * ‖x‖ ^ 2` and is not convex on `Set.univ`. -/
theorem errata_redFunctional_not_convex_of_two_smul {n : ℕ} [Nonempty (Fin n)] :
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (2 : ℝ) • x
    let Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    ContDiff ℝ ⊤ f ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (c : ℝ), f (c • x) = c • f x) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), IsLocallyHomogeneousAt f x) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt f Df x) ∧
    (∀ u v : EuclideanSpace ℝ (Fin n), ⟪Df u, v⟫_ℝ = ⟪u, Df v⟫_ℝ) ∧
    ¬ ConvexOn ℝ Set.univ (redFunctional f) := by
  intro f Df
  refine ⟨(contDiff_const (c := (2 : ℝ))).smul contDiff_id, fun x c ↦ smul_comm (2 : ℝ) c x,
    fun x ↦ ⟨1, zero_lt_one, fun c _ ↦ smul_comm (2 : ℝ) c x⟩,
    fun _ ↦ Df.hasFDerivAt, fun u v ↦ by simp [Df, inner_smul_left, inner_smul_right],
    fun hconv ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hred_val : ∀ x, redFunctional f x = -(1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    rw [redFunctional_def, show x - f x = -x by dsimp [f]; module, inner_neg_right,
      real_inner_self_eq_norm_sq]; ring
  have hmid := hconv.2 (mem_univ e) (mem_univ (-e))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 by module, redFunctional_zero,
    hred_val e, hred_val (-e), norm_neg, he_norm] at hmid
  simp only [smul_eq_mul] at hmid; linarith

end RedFunctional

/-! ### 3. Demicontractive fixed-point sets and RED-PRO -/

section DemicontractiveFixedPoints

variable {E : Type*} [NormedAddCommGroup E]

/-- Any `1`-Lipschitz self-map with a global fixed point is `β`-demicontractive on `Set.univ`
for every `0 ≤ β < 1`. -/
theorem isDemicontractiveOn_of_lipschitzWith_one {f : E → E} {β : ℝ}
    (hlip : LipschitzWith 1 f) (hfix : (fixedPointsOn Set.univ f).Nonempty)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : IsDemicontractiveOn Set.univ β f := by
  have hne : IsNonexpansiveOn Set.univ f := fun x _ y _ ↦ by
    simpa [dist_eq_norm] using hlip.dist_le_mul x y
  exact (hne.isQuasiNonexpansiveOn hfix).isDemicontractiveOn_of_nonneg hβ0 hβ1

/-- On any convex subset `C` of a real inner product space `E`, the subset fixed-point locus
`fixedPointsOn C f` of a `k`-demicontractive map (`k < 1`) is convex. -/
theorem convex_fixedPointsOn_of_isDemicontractiveOn [InnerProductSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) {k : ℝ} {f : E → E} (hf : IsDemicontractiveOn C k f) :
    Convex ℝ (fixedPointsOn C f) := by
  rw [← fixedPointsOn_krasnoselskiiAvg (sub_ne_zero.mpr (ne_of_gt hf.2.1)) C f]
  exact ((isDemicontractiveOn_iff_isQuasiNonexpansiveOn_krasnoselskiiAvg
    hf.2.1).mp hf).convex_fixedPointsOn hC

/-- Convexity of the global fixed-point set `Function.fixedPoints f` for any
`k`-demicontractive operator (`k < 1`) on a real inner product space (`introduction.tex`,
line 25). -/
theorem convex_fixedPoints_of_isDemicontractiveOn [InnerProductSpace ℝ E] {k : ℝ} {f : E → E}
    (hf : IsDemicontractiveOn Set.univ k f) : Convex ℝ (Function.fixedPoints f) := by
  simpa only [fixedPointsOn_univ] using convex_fixedPointsOn_of_isDemicontractiveOn convex_univ hf

/-- Closedness of `fixedPointsOn C f` for any `k`-demicontractive operator (`k < 1`) on a closed
subset `C` of a normed additive group `E`, without assuming continuity of `f`. -/
theorem isClosed_fixedPointsOn_of_isDemicontractiveOn {C : Set E} (hC : IsClosed C) {k : ℝ}
    {f : E → E} (hf : IsDemicontractiveOn C k f) : IsClosed (fixedPointsOn C f) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  have hxC : x ∈ C := hC.closure_subset_iff.mpr (fixedPointsOn_subset C f) hx
  refine ⟨hxC, ?_⟩
  have hnb : (𝓝[fixedPointsOn C f] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hlim : ‖f x - x‖ ^ 2 ≤ ‖x - x‖ ^ 2 + k * ‖x - f x‖ ^ 2 :=
    le_of_tendsto_of_tendsto
      ((continuous_const.sub continuous_id).norm.pow 2).continuousWithinAt
      (((continuous_const.sub continuous_id).norm.pow 2).add
        continuous_const).continuousWithinAt
      (eventually_mem_nhdsWithin.mono fun p hp ↦ hf.2.2 hxC hp)
  rw [norm_sub_rev (f x) x, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hlim
  have hsq : ‖x - f x‖ ^ 2 ≤ 0 := by nlinarith [sub_pos.mpr hf.2.1, sq_nonneg ‖x - f x‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hsq (sq_nonneg _))))).symm

/-- Closedness of `Function.fixedPoints f` for any `k`-demicontractive operator (`k < 1`) on a
normed additive group `E`, without requiring `Continuous f`. -/
theorem isClosed_fixedPoints_of_isDemicontractiveOn {k : ℝ} {f : E → E}
    (hf : IsDemicontractiveOn Set.univ k f) : IsClosed (Function.fixedPoints f) := by
  simpa only [fixedPointsOn_univ] using
    isClosed_fixedPointsOn_of_isDemicontractiveOn isClosed_univ hf

/-- Sharpness of `k < 1` for fixed-point convexity: on `EuclideanSpace ℝ (Fin 2)`, there exists
an operator `f` with nonempty fixed-point set satisfying the `k = 1` demicontractivity inequality
everywhere whose fixed-point set `{0, e₀}` is not convex. -/
theorem exists_not_convex_fixedPoints_demicontractive_one :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (Function.fixedPoints f).Nonempty ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)), ∀ p ∈ Function.fixedPoints f,
        ‖f x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 + 1 * ‖x - f x‖ ^ 2) ∧
      ¬ Convex ℝ (Function.fixedPoints f) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if x = 0 ∨ x = e0 then x
    else if x 1 ≠ 0 then EuclideanSpace.single 0 (x 0)
    else x - e1
  have hfix_iff : ∀ x, x ∈ Function.fixedPoints f ↔ x = 0 ∨ x = e0 := fun x ↦ by
    simp only [Function.mem_fixedPoints_iff, f]
    constructor
    · intro hx
      change (if x = 0 ∨ x = e0 then x else if x 1 ≠ 0 then
        EuclideanSpace.single 0 (x 0) else x - e1) = x at hx
      split_ifs at hx with h0 h1
      · exact h0
      · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx
        simp at hc; exact absurd hc.symm h1
      · have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx; simp [e1] at hc
    · intro h0; simp [h0]
  refine ⟨f, ⟨0, (hfix_iff 0).mpr (Or.inl rfl)⟩, fun x p hp ↦ ?_, fun hconv ↦ ?_⟩
  · have hp1 : p 1 = 0 := by rcases (hfix_iff p).mp hp with rfl | rfl <;> simp [e0]
    by_cases h0 : x = 0 ∨ x = e0
    · rw [show f x = x by simp [f, h0]]; linarith [sq_nonneg ‖x - x‖]
    · by_cases h1 : x 1 ≠ 0
      · have hfx : f x = EuclideanSpace.single 0 (x 0) := by simp [f, h0, h1]
        have hle : ‖f x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
          rw [hfx, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp [hp1, sq_nonneg (x 1)]
        linarith [sq_nonneg ‖x - f x‖]
      · have hfx : f x = x - e1 := by simp [f, h0, h1]
        have hfx_norm : ‖f x - p‖ ^ 2 = ‖x - p‖ ^ 2 + 1 := by
          rw [hfx, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp [e1, hp1, not_not.mp h1]
        rw [hfx_norm, show x - f x = e1 by rw [hfx]; abel,
          show ‖e1‖ ^ 2 = 1 by simp [e1, PiLp.norm_single], mul_one]
  · have hhalf := (hfix_iff ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • e0)).mp <|
      hconv ((hfix_iff 0).mpr (Or.inl rfl)) ((hfix_iff e0).mpr (Or.inr rfl))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rcases hhalf with h | h <;>
      exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h) (by simp [e0])

/-- RED-PRO optimization problem (`introduction.tex`, line 25): `xStar` minimizes the AWGN
least-squares fidelity `awgnFidelity A b` over the fixed-point set `Function.fixedPoints f`. -/
def IsRedProMin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ Function.fixedPoints f ∧ IsMinOn (awgnFidelity A b) (Function.fixedPoints f) xStar

theorem isRedProMin_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : IsRedProMin A b f xStar =
      (xStar ∈ Function.fixedPoints f ∧
        IsMinOn (awgnFidelity A b) (Function.fixedPoints f) xStar) := rfl

@[simp, grind =] theorem isRedProMin_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsRedProMin A b f xStar ↔ xStar ∈ Function.fixedPoints f ∧
      ∀ y ∈ Function.fixedPoints f, awgnFidelity A b xStar ≤ awgnFidelity A b y := Iff.rfl

end DemicontractiveFixedPoints

/-! ### 4. Constrained RED (CRED) formulation and Weierstrass existence -/

section CredFormulation

/-- CRED discrepancy threshold `δ = τ * √n * σ_η` (`method.tex`, line 8). -/
def credThreshold (n : ℕ) (τ σ_η : ℝ) : ℝ := τ * Real.sqrt n * σ_η

theorem credThreshold_def (n : ℕ) (τ σ_η : ℝ) : credThreshold n τ σ_η = τ * Real.sqrt n * σ_η :=
  rfl

theorem credThreshold_nonneg (n : ℕ) {τ σ_η : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ_η) :
    0 ≤ credThreshold n τ σ_η := by rw [credThreshold_def]; positivity

/-- Squared discrepancy threshold `(τ * √n * σ_η) ^ 2`. -/
def credSqThreshold (n : ℕ) (τ σ_η : ℝ) : ℝ := (τ * Real.sqrt n * σ_η) ^ 2

theorem credSqThreshold_def (n : ℕ) (τ σ_η : ℝ) :
    credSqThreshold n τ σ_η = (τ * Real.sqrt n * σ_η) ^ 2 := rfl

theorem credSqThreshold_eq_sq (n : ℕ) (τ σ_η : ℝ) :
    credSqThreshold n τ σ_η = credThreshold n τ σ_η ^ 2 := rfl

theorem credSqThreshold_nonneg (n : ℕ) (τ σ_η : ℝ) : 0 ≤ credSqThreshold n τ σ_η := sq_nonneg _

theorem credSqThreshold_eq_mul_natCast (n : ℕ) (τ σ_η : ℝ) :
    credSqThreshold n τ σ_η = τ ^ 2 * (n : ℝ) * σ_η ^ 2 := by
  rw [credSqThreshold_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

variable {n : ℕ}

/-- CRED discrepancy feasible set `{x : EuclideanSpace ℝ (Fin n) | ‖A x - b‖ ^ 2 ≤ δ}`
(`method.tex`, line 6). -/
def credFeasibleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖Matrix.toEuclideanLin A x - b‖ ^ 2 ≤ δ}

theorem credFeasibleSet_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    credFeasibleSet A b δ = {x | ‖Matrix.toEuclideanLin A x - b‖ ^ 2 ≤ δ} := rfl

@[simp, grind =] theorem mem_credFeasibleSet_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ credFeasibleSet A b δ ↔ ‖Matrix.toEuclideanLin A x - b‖ ^ 2 ≤ δ := Iff.rfl

/-- Any ground truth `x` solving `b = A x + eta` with `‖eta‖ ^ 2 ≤ δ` lies in
`credFeasibleSet A b δ`. -/
theorem mem_credFeasibleSet_of_isLinearInverseProblem {A : Matrix (Fin n) (Fin n) ℝ}
    {x b eta : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hinv : IsLinearInverseProblem A x b eta)
    (heta : ‖eta‖ ^ 2 ≤ δ) : x ∈ credFeasibleSet A b δ := by
  rw [mem_credFeasibleSet_iff, hinv.norm_sub_eq_norm]; exact heta

/-- CRED constrained minimizer predicate (`\label{eq:constrained}`, `method.tex`, line 6):
`xStar` belongs to `credFeasibleSet A b δ` and minimizes `redFunctional f` over it. -/
def IsCredMin (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ credFeasibleSet A b δ ∧ IsMinOn (redFunctional f) (credFeasibleSet A b δ) xStar

theorem isCredMin_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : IsCredMin A b f δ xStar =
      (xStar ∈ credFeasibleSet A b δ ∧ IsMinOn (redFunctional f) (credFeasibleSet A b δ) xStar) :=
  rfl

@[simp, grind =] theorem isCredMin_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCredMin A b f δ xStar ↔ ‖Matrix.toEuclideanLin A xStar - b‖ ^ 2 ≤ δ ∧
      ∀ y, ‖Matrix.toEuclideanLin A y - b‖ ^ 2 ≤ δ →
        redFunctional f xStar ≤ redFunctional f y := Iff.rfl

private lemma credFeasibleSet_eq_empty_of_neg (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ < 0) : credFeasibleSet A b δ = ∅ := by
  ext x; simp only [mem_credFeasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact hδ.trans_le (sq_nonneg _)

/-- Closedness of `credFeasibleSet A b δ`. -/
theorem isClosed_credFeasibleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) : IsClosed (credFeasibleSet A b δ) :=
  isClosed_le (((continuous_toEuclideanLin A).sub continuous_const).norm.pow 2) continuous_const

/-- Convexity of `credFeasibleSet A b δ`. -/
theorem convex_credFeasibleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) : Convex ℝ (credFeasibleSet A b δ) := by
  rcases lt_or_ge δ 0 with hneg | hδ
  · rw [credFeasibleSet_eq_empty_of_neg A b hneg]; exact convex_empty
  · rw [show credFeasibleSet A b δ =
        Matrix.toEuclideanLin A ⁻¹' Metric.closedBall b (Real.sqrt δ) by
      ext x
      simp only [mem_credFeasibleSet_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
      exact ⟨Real.le_sqrt_of_sq_le, fun h ↦ by
        simpa [Real.sq_sqrt hδ] using pow_le_pow_left₀ (norm_nonneg _) h 2⟩]
    exact (convex_closedBall b (Real.sqrt δ)).linear_preimage (Matrix.toEuclideanLin A)

private noncomputable def continuousLinearEquivOfInjective {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofBijective (Matrix.toEuclideanLin A)
    ⟨hA, LinearMap.injective_iff_surjective.mp hA⟩).toContinuousLinearEquiv

/-- Boundedness of `credFeasibleSet A b δ` whenever `Matrix.toEuclideanLin A` is injective. -/
theorem isBounded_credFeasibleSet_of_injective {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) (b : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Bornology.IsBounded (credFeasibleSet A b δ) := by
  rcases lt_or_ge δ 0 with hneg | hδ
  · rw [credFeasibleSet_eq_empty_of_neg A b hneg]; exact Bornology.isBounded_empty
  · let e := continuousLinearEquivOfInjective hA
    let eInv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := e.symm
    refine Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) |>.mpr
      ⟨‖eInv‖ * (‖b‖ + Real.sqrt δ), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hAx : ‖e x - b‖ ≤ Real.sqrt δ :=
      Real.le_sqrt_of_sq_le ((mem_credFeasibleSet_iff A b δ x).mp hx)
    have he : ‖e x‖ ≤ ‖b‖ + Real.sqrt δ :=
      (le_of_eq_of_le (congrArg norm (by abel : e x = (e x - b) + b)) (norm_add_le _ _)).trans
        (by linarith)
    exact (le_of_eq_of_le (by simp [eInv]) (eInv.le_opNorm (e x))).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))

/-- Compactness of `credFeasibleSet A b δ` whenever `Matrix.toEuclideanLin A` is injective. -/
theorem isCompact_credFeasibleSet_of_injective {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) (b : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    IsCompact (credFeasibleSet A b δ) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_credFeasibleSet A b δ, isBounded_credFeasibleSet_of_injective hA b δ⟩

/-- Nonemptiness of `credFeasibleSet A b δ` when `Matrix.toEuclideanLin A` is injective and
`0 ≤ δ`. -/
theorem nonempty_credFeasibleSet_of_injective {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) (b : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 ≤ δ) : (credFeasibleSet A b δ).Nonempty := by
  let e := continuousLinearEquivOfInjective hA
  exact ⟨e.symm b, by
    simpa [mem_credFeasibleSet_iff, show Matrix.toEuclideanLin A (e.symm b) = b from
      e.apply_symm_apply b] using hδ⟩

/-- **Weierstrass existence theorem for CRED** (`method.tex`, line 10): if `A` induces an
injective operator, `f` is continuous, and `0 ≤ δ`, then `IsCredMin A b f δ` has at least one
solution. -/
theorem exists_isCredMin_of_continuous_of_injective {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) (b : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 ≤ δ) : ∃ xStar, IsCredMin A b f δ xStar :=
  (isCompact_credFeasibleSet_of_injective hA b δ).exists_isMinOn
    (nonempty_credFeasibleSet_of_injective hA b hδ) (continuous_redFunctional hf).continuousOn

/-- **Weierstrass existence theorem for RED-PRO**: if `A` induces an injective operator and `f`
is `k`-demicontractive on `Set.univ` (`k < 1`), then `IsRedProMin A b f` has at least one
solution. -/
theorem exists_isRedProMin_of_isDemicontractiveOn_of_injective {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) (b : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {k : ℝ}
    (hf : IsDemicontractiveOn Set.univ k f) : ∃ xStar, IsRedProMin A b f xStar := by
  obtain ⟨x₀, hx₀⟩ := show (Function.fixedPoints f).Nonempty by
    simpa only [fixedPointsOn_univ] using hf.1
  let δ₀ : ℝ := ‖Matrix.toEuclideanLin A x₀ - b‖ ^ 2
  let K : Set (EuclideanSpace ℝ (Fin n)) := Function.fixedPoints f ∩ credFeasibleSet A b δ₀
  have hK_comp : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨(isClosed_fixedPoints_of_isDemicontractiveOn hf).inter (isClosed_credFeasibleSet A b δ₀),
      (isBounded_credFeasibleSet_of_injective hA b δ₀).subset Set.inter_subset_right⟩
  have hx₀K : x₀ ∈ K := ⟨hx₀, (mem_credFeasibleSet_iff A b δ₀ x₀).mpr le_rfl⟩
  obtain ⟨xStar, hxStarK, hxStar_min⟩ :=
    hK_comp.exists_isMinOn ⟨x₀, hx₀K⟩ (continuous_awgnFidelity A b).continuousOn
  refine ⟨xStar, hxStarK.1, fun y hy ↦ ?_⟩
  by_cases hyK : y ∈ K
  · exact hxStar_min hyK
  · have hgt : δ₀ < ‖Matrix.toEuclideanLin A y - b‖ ^ 2 := lt_of_not_ge fun hle ↦ hyK ⟨hy, hle⟩
    exact (hxStar_min hx₀K).trans (by rw [awgnFidelity_def, awgnFidelity_def]; linarith)

private def singularFin2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private lemma singularFin2Matrix_mul_single_one (t : ℝ) :
    Matrix.toEuclideanLin singularFin2Matrix (EuclideanSpace.single 1 t) = 0 := by
  ext i; fin_cases i <;> simp [singularFin2Matrix, Matrix.toLpLin_apply]

/-- Singular-matrix sharpness witness on `Fin 2`: for `A = diag(1, 0)` and `b = 0`, the CRED
feasible set `credFeasibleSet A 0 δ` is unbounded for every `δ ≥ 0`. -/
theorem exists_not_isBounded_credFeasibleSet_singular_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      ∀ δ : ℝ, 0 ≤ δ → ¬ Bornology.IsBounded (credFeasibleSet A b δ) := by
  refine ⟨singularFin2Matrix, 0, fun δ hδ hbdd ↦ ?_⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mp hbdd
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (|R| + 1)
  have hball := hR (show x ∈ credFeasibleSet singularFin2Matrix 0 δ by
    dsimp [x]; simpa [mem_credFeasibleSet_iff, singularFin2Matrix_mul_single_one] using hδ)
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  linarith [le_abs_self R, show ‖x‖ = |R| + 1 by
    simp only [x, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |R| + 1)]]

/-- Singular-matrix nonexistence witness for CRED on `Fin 2`: for `A = diag(1, 0)`, `b = 0`,
and the `1`-Lipschitz continuous denoiser `f x = x + e₁`, `credFeasibleSet A 0 δ` admits no
CRED minimizer for any `δ ≥ 0`. -/
theorem exists_not_exists_isCredMin_singular_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ LipschitzWith 1 f ∧
        ∀ δ : ℝ, 0 ≤ δ → ¬ ∃ xStar, IsCredMin A b f δ xStar := by
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + e1
  refine ⟨singularFin2Matrix, 0, f, continuous_id.add continuous_const,
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by simp [f, dist_eq_norm],
    fun δ hδ ⟨xStar, hxStar⟩ ↦ ?_⟩
  let t : ℝ := -2 * redFunctional f xStar + 2
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 t
  have hle : redFunctional f xStar ≤ redFunctional f y := hxStar.2 (by
    dsimp [y]; simpa [mem_credFeasibleSet_iff, singularFin2Matrix_mul_single_one] using hδ)
  have hred_y : redFunctional f y = -(1 / 2 : ℝ) * t := by
    rw [redFunctional_def, show y - f y = -e1 by dsimp [f]; abel, inner_neg_right, real_inner_comm]
    simp [e1, y, EuclideanSpace.inner_single_left]
  dsimp [t] at hred_y; linarith

end CredFormulation

/-! ### 5. Discrepancy ball, characteristic indicator, and variable splitting -/

section VariableSplitting

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared-norm discrepancy ball `B_δ = {r : E | ‖r‖ ^ 2 ≤ δ}` (`method.tex`, line 15). -/
def discrepancyBall (δ : ℝ) : Set E := {r : E | ‖r‖ ^ 2 ≤ δ}

theorem discrepancyBall_def (δ : ℝ) : (discrepancyBall δ : Set E) = {r : E | ‖r‖ ^ 2 ≤ δ} := rfl

@[simp, grind =] theorem mem_discrepancyBall_iff {δ : ℝ} {r : E} :
    r ∈ (discrepancyBall δ : Set E) ↔ ‖r‖ ^ 2 ≤ δ := Iff.rfl

/-- For `0 ≤ δ`, `discrepancyBall δ` coincides with `Metric.closedBall 0 (Real.sqrt δ)`. -/
theorem discrepancyBall_eq_closedBall {δ : ℝ} (hδ : 0 ≤ δ) :
    (discrepancyBall δ : Set E) = Metric.closedBall (0 : E) (Real.sqrt δ) := by
  ext r; simp only [mem_discrepancyBall_iff, Metric.mem_closedBall, dist_zero_right]
  exact ⟨Real.le_sqrt_of_sq_le, fun h ↦ by
    simpa [Real.sq_sqrt hδ] using pow_le_pow_left₀ (norm_nonneg _) h 2⟩

/-- For `δ < 0`, `discrepancyBall δ` is empty. -/
theorem discrepancyBall_eq_empty_of_neg {δ : ℝ} (hδ : δ < 0) : (discrepancyBall δ : Set E) = ∅ := by
  ext r; simp only [mem_discrepancyBall_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact hδ.trans_le (sq_nonneg _)

/-- Convexity of `discrepancyBall δ` in a real inner product or normed vector space. -/
theorem convex_discrepancyBall [NormedSpace ℝ E] (δ : ℝ) :
    Convex ℝ (discrepancyBall δ : Set E) := by
  rcases lt_or_ge δ 0 with hneg | hnonneg
  · rw [discrepancyBall_eq_empty_of_neg (E := E) hneg]; exact convex_empty
  · rw [discrepancyBall_eq_closedBall (E := E) hnonneg]; exact convex_closedBall 0 (Real.sqrt δ)

/-- Closedness of `discrepancyBall δ`. -/
theorem isClosed_discrepancyBall (δ : ℝ) : IsClosed (discrepancyBall δ : Set E) :=
  isClosed_le (continuous_norm.pow 2) continuous_const

/-- `credFeasibleSet A b δ` is the preimage of `discrepancyBall δ` under `x ↦ A x - b`. -/
theorem credFeasibleSet_eq_preimage_discrepancyBall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    credFeasibleSet A b δ = (fun x ↦ Matrix.toEuclideanLin A x - b) ⁻¹' discrepancyBall δ := rfl

/-- Characteristic indicator `ι_{B_δ} : E → EReal` of `discrepancyBall δ` (`method.tex`, line 12),
taking `0` on `discrepancyBall δ` and `⊤` outside. -/
def ballIndicator (δ : ℝ) (r : E) : EReal :=
  VariationalAnalysis.charIndicator (discrepancyBall δ) r

theorem ballIndicator_def (δ : ℝ) (r : E) :
    ballIndicator δ r = VariationalAnalysis.charIndicator (discrepancyBall δ) r := rfl

theorem ballIndicator_eq_ite (δ : ℝ) (r : E) :
    ballIndicator δ r = (by classical exact if r ∈ (discrepancyBall δ : Set E) then 0 else ⊤) := by
  classical by_cases hr : r ∈ (discrepancyBall δ : Set E) <;> simp [ballIndicator_def, hr]

@[simp, grind =] theorem ballIndicator_of_mem {δ : ℝ} {r : E}
    (hr : r ∈ (discrepancyBall δ : Set E)) : ballIndicator δ r = 0 :=
  VariationalAnalysis.charIndicator_of_mem hr

@[simp, grind =] theorem ballIndicator_of_notMem {δ : ℝ} {r : E}
    (hr : r ∉ (discrepancyBall δ : Set E)) : ballIndicator δ r = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hr

@[simp] theorem ballIndicator_ne_bot (δ : ℝ) (r : E) : ballIndicator δ r ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot _ r

theorem ballIndicator_eq_zero_iff {δ : ℝ} {r : E} :
    ballIndicator δ r = 0 ↔ r ∈ (discrepancyBall δ : Set E) :=
  VariationalAnalysis.charIndicator_eq_zero_iff

theorem ballIndicator_eq_top_iff {δ : ℝ} {r : E} :
    ballIndicator δ r = ⊤ ↔ r ∉ (discrepancyBall δ : Set E) :=
  VariationalAnalysis.charIndicator_eq_top_iff

/-- Lower semicontinuity of `ballIndicator δ`. -/
theorem lowerSemicontinuous_ballIndicator (δ : ℝ) :
    LowerSemicontinuous (ballIndicator δ : E → EReal) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_discrepancyBall δ)

/-- Epigraph convexity of `ballIndicator δ`. -/
theorem convex_epigraph_ballIndicator [NormedSpace ℝ E] (δ : ℝ) :
    Convex ℝ {p : E × ℝ | ballIndicator δ p.1 ≤ (p.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_discrepancyBall δ)

/-- Variable-splitting objective `ρ_RED(t) + ι_{B_δ}(r)` in `EReal` (`\label{eq:unconstrained}`,
`method.tex`, line 12). -/
def credSplitObj [InnerProductSpace ℝ E] (f : E → E) (δ : ℝ) (t r : E) : EReal :=
  (redFunctional f t : EReal) + ballIndicator δ r

theorem credSplitObj_def [InnerProductSpace ℝ E] (f : E → E) (δ : ℝ) (t r : E) :
    credSplitObj f δ t r = (redFunctional f t : EReal) + ballIndicator δ r := rfl

@[simp] theorem credSplitObj_ne_bot [InnerProductSpace ℝ E] (f : E → E) (δ : ℝ) (t r : E) :
    credSplitObj f δ t r ≠ ⊥ := by
  rw [credSplitObj_def]; by_cases hr : r ∈ (discrepancyBall δ : Set E) <;> simp [hr]

@[simp] theorem credSplitObj_of_mem [InnerProductSpace ℝ E] (f : E → E) {δ : ℝ} (t : E) {r : E}
    (hr : r ∈ (discrepancyBall δ : Set E)) :
    credSplitObj f δ t r = (redFunctional f t : EReal) := by
  rw [credSplitObj_def, ballIndicator_of_mem hr, add_zero]

@[simp] theorem credSplitObj_of_notMem [InnerProductSpace ℝ E] (f : E → E) {δ : ℝ} (t : E)
    {r : E} (hr : r ∉ (discrepancyBall δ : Set E)) : credSplitObj f δ t r = ⊤ := by
  rw [credSplitObj_def, ballIndicator_of_notMem hr, EReal.coe_add_top]

theorem credSplitObj_ne_top_iff [InnerProductSpace ℝ E] (f : E → E) {δ : ℝ} {t r : E} :
    credSplitObj f δ t r ≠ ⊤ ↔ r ∈ (discrepancyBall δ : Set E) := by
  by_cases hr : r ∈ (discrepancyBall δ : Set E) <;> simp [hr, EReal.coe_ne_top]

/-- Optimality predicate for the split CRED problem (`\label{eq:unconstrained}`, `method.tex`,
line 12): `(xStar, tStar, rStar)` satisfies `rStar = A xStar - b`, `xStar = tStar`, lies in the
effective domain (`credSplitObj f δ tStar rStar ≠ ⊤`), and minimizes `credSplitObj f δ t r`
over all `(x, t, r)` satisfying `r = A x - b` and `x = t`. -/
def IsCredSplitMin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (xStar tStar rStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  rStar = Matrix.toEuclideanLin A xStar - b ∧ xStar = tStar ∧
    credSplitObj f δ tStar rStar ≠ ⊤ ∧
    ∀ x t r, r = Matrix.toEuclideanLin A x - b → x = t →
      credSplitObj f δ tStar rStar ≤ credSplitObj f δ t r

theorem isCredSplitMin_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (xStar tStar rStar : EuclideanSpace ℝ (Fin n)) :
    IsCredSplitMin A b f δ xStar tStar rStar = (rStar = Matrix.toEuclideanLin A xStar - b ∧
      xStar = tStar ∧ credSplitObj f δ tStar rStar ≠ ⊤ ∧
      ∀ x t r, r = Matrix.toEuclideanLin A x - b → x = t →
        credSplitObj f δ tStar rStar ≤ credSplitObj f δ t r) := rfl

@[simp, grind =] theorem isCredSplitMin_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (xStar tStar rStar : EuclideanSpace ℝ (Fin n)) :
    IsCredSplitMin A b f δ xStar tStar rStar ↔
      rStar = Matrix.toEuclideanLin A xStar - b ∧ xStar = tStar ∧
        credSplitObj f δ tStar rStar ≠ ⊤ ∧
        ∀ x t r, r = Matrix.toEuclideanLin A x - b → x = t →
          credSplitObj f δ tStar rStar ≤ credSplitObj f δ t r := Iff.rfl

/-- **Exact equivalence between the variable-splitting problem and the
constrained CRED problem**. -/
theorem isCredSplitMin_iff_isCredMin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (xStar tStar rStar : EuclideanSpace ℝ (Fin n)) :
    IsCredSplitMin A b f δ xStar tStar rStar ↔
      rStar = Matrix.toEuclideanLin A xStar - b ∧ xStar = tStar ∧ IsCredMin A b f δ xStar := by
  constructor
  · rintro ⟨hr, ht, hfin, hmin⟩
    have hr_mem := (credSplitObj_ne_top_iff f).mp hfin
    refine ⟨hr, ht, by simpa [mem_credFeasibleSet_iff, hr] using hr_mem, fun y hy ↦ ?_⟩
    have hle := hmin y y (Matrix.toEuclideanLin A y - b) rfl rfl
    rwa [← ht, credSplitObj_of_mem f xStar hr_mem, credSplitObj_of_mem f y hy,
      EReal.coe_le_coe_iff] at hle
  · rintro ⟨hr, ht, hx_mem, hx_min⟩
    have hr_mem : rStar ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) :=
      by simpa [mem_credFeasibleSet_iff, hr] using hx_mem
    refine ⟨hr, ht, (credSplitObj_ne_top_iff f).mpr hr_mem, fun x t r hrx hxt ↦ ?_⟩
    subst hxt; rw [← ht, credSplitObj_of_mem f xStar hr_mem]
    by_cases hr_ball : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
    · rw [credSplitObj_of_mem f x hr_ball, EReal.coe_le_coe_iff]
      exact hx_min (by simpa [mem_credFeasibleSet_iff, hrx] using hr_ball)
    · rw [credSplitObj_of_notMem f x hr_ball]; exact le_top

/-- When `credFeasibleSet A b δ` is nonempty, the splitting optimality inequality alone forces
effective-domain finiteness and hence `IsCredSplitMin`. -/
theorem isCredSplitMin_of_forall_le_of_nonempty {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ : ℝ} {xStar tStar rStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : (credFeasibleSet A b δ).Nonempty)
    (hr : rStar = Matrix.toEuclideanLin A xStar - b) (ht : xStar = tStar)
    (hmin : ∀ x t r, r = Matrix.toEuclideanLin A x - b → x = t →
      credSplitObj f δ tStar rStar ≤ credSplitObj f δ t r) :
    IsCredSplitMin A b f δ xStar tStar rStar := by
  refine ⟨hr, ht, ?_, hmin⟩
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hle := hmin x₀ x₀ (Matrix.toEuclideanLin A x₀ - b) rfl rfl
  rw [credSplitObj_of_mem f x₀ hx₀] at hle
  intro htop; rw [htop, top_le_iff] at hle; exact EReal.coe_ne_top _ hle

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: a non-degenerate invertible linear
inverse system with `A = I`, `x_true = e₀`, noise `eta = (1 / 2) • e₁`, non-trivial contraction
denoiser `f x = (1 / 2) • x`, `δ = credSqThreshold 2 (1 / 2) (1 / 2)`, convex `redFunctional`,
and attained CRED and RED-PRO minimizers. -/
theorem exists_isCredMin_nonempty_witness_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let xTrue : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let eta : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 1 1
    let b : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanLin A xTrue + eta
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    let δ : ℝ := credSqThreshold 2 (1 / 2) (1 / 2)
    IsLinearInverseProblem A xTrue b eta ∧
    ConvexOn ℝ Set.univ (redFunctional f) ∧
    IsDemicontractiveOn Set.univ 0 f ∧
    (∃ xStar, IsCredMin A b f δ xStar ∧
      IsCredSplitMin A b f δ xStar xStar (Matrix.toEuclideanLin A xStar - b)) ∧
    (∃ xPro, IsRedProMin A b f xPro) := by
  intro A xTrue eta b f δ
  have hA : Function.Injective (Matrix.toEuclideanLin A) := fun x y hxy ↦ by
    simpa [A, Matrix.toEuclideanLin, Matrix.toLpLin_one] using hxy
  let Df : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hlip : LipschitzWith 1 f := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simp only [f, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_one, one_mul]
    nlinarith [show ‖(1 / 2 : ℝ)‖ ≤ 1 by norm_num, norm_nonneg (x - y)]
  have hconv : ConvexOn ℝ Set.univ (redFunctional f) :=
    convexOn_redFunctional_of_lipschitzWith_one (Df := fun _ ↦ Df) (fun _ ↦ Df.hasFDerivAt)
      (fun x ↦ ⟨1, zero_lt_one, fun c _ ↦ smul_comm (1 / 2 : ℝ) c x⟩)
      (fun _ u v ↦ by simp [Df, inner_smul_left, inner_smul_right]) hlip
  have hdemi : IsDemicontractiveOn Set.univ 0 f :=
    isDemicontractiveOn_of_lipschitzWith_one hlip
      ⟨0, by simp [fixedPointsOn_univ, f, Function.IsFixedPt]⟩ le_rfl zero_lt_one
  obtain ⟨xStar, hxStar⟩ := exists_isCredMin_of_continuous_of_injective hA b
    ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_id)
    (credSqThreshold_nonneg 2 (1 / 2) (1 / 2))
  obtain ⟨xPro, hxPro⟩ := exists_isRedProMin_of_isDemicontractiveOn_of_injective hA b hdemi
  exact ⟨rfl, hconv, hdemi, ⟨xStar, hxStar,
    (isCredSplitMin_iff_isCredMin A b f δ xStar xStar _).mpr ⟨rfl, rfl, hxStar⟩⟩, ⟨xPro, hxPro⟩⟩

end VariableSplitting

end ConstrainedRED
