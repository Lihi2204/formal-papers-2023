module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2305_01055.Algorithms

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bounded-Hessian ISAD, Simplified Adaptive Penalty Oracle, and Logistic Regression

Bounded-Hessian specialization of `Meta-ISAD`, deterministic Rayleigh perturbation sandwich for
Gram minimum eigenvalues, convexity and Lipschitz-gradient bounds for
$\phi(x) = \frac{\gamma}{2}\|x\|^2 - h(x)$, quadratic $x$-update simplification and closed-form
solution, verification that $\mathrm{APO}_{\mathrm{B}}$ fulfills `IsAdaptivePenaltySeq`, and
quadratic and binary logistic regression bounded-Hessian examples from `arXiv:2305.01055v2` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.01055».abs_sqrt_gramMinEig_sub_le_norm`,
  `Papers.«arxiv-2305.01055».gramMinEig_eventually_sandwich_of_tendsto`: singular-value
  perturbation and eventual $(1 \pm \epsilon)$-multiplicative Gram minimum-eigenvalue bounds.
- `Papers.«arxiv-2305.01055».hessianMatrix_boundedHessianPhi_eq`,
  `Papers.«arxiv-2305.01055».posSemidef_hessianMatrix_boundedHessianPhi`,
  `Papers.«arxiv-2305.01055».convexOn_boundedHessianPhi`: Hessian sandwich and convexity of $\phi$.
- `Papers.«arxiv-2305.01055».bregmanDivergence_boundedHessianPhi`,
  `Papers.«arxiv-2305.01055».xSubproblemObj_boundedHessianPhi_eq`,
  `Papers.«arxiv-2305.01055».boundedHessianXUpdateMatrix`,
  `Papers.«arxiv-2305.01055».strongConvexOn_xSubproblemObj_boundedHessianPhi`,
  `Papers.«arxiv-2305.01055».mem_criticalSetReal_xSubproblemObj_boundedHessianPhi_iff_isMinOn`,
  `Papers.«arxiv-2305.01055».mem_criticalSetReal_xSubproblemObj_boundedHessianPhi_iff_eq`,
  `Papers.«arxiv-2305.01055».apoBounded_pos`,
  `Papers.«arxiv-2305.01055».IsBoundedHessianISADRun.isMetaISADRun`: quadratic $x$-subproblem,
  closed-form update, and `Meta-ISAD` reduction.
- `Papers.«arxiv-2305.01055».norm_gradient_boundedHessianPhi_sub_le`,
  `Papers.«arxiv-2305.01055».norm_gradient_add_boundedHessianPhi_sub_le`,
  `Papers.«arxiv-2305.01055».empiricalLipschitz_boundedHessianPhi_le`: Lipschitz bounds.
- `Papers.«arxiv-2305.01055».boundedHessianISAD_isAdaptivePenaltySeq_of_tendsto`,
  `Papers.«arxiv-2305.01055».boundedHessianISAD_isAdaptivePenaltySeq_ae`: `APO` fulfillment.
- `Papers.«arxiv-2305.01055».quadraticObj`, `Papers.«arxiv-2305.01055».contDiff_two_quadraticObj`,
  `Papers.«arxiv-2305.01055».hasBoundedHessian_quadraticObj`,
  `Papers.«arxiv-2305.01055».gradient_halfInfDistSq_of_isClosed_convex`,
  `Papers.«arxiv-2305.01055».lipschitzWith_one_gradient_halfInfDistSq_of_isClosed_convex`,
  `Papers.«arxiv-2305.01055».contDiff_one_halfInfDistSq_of_isClosed_convex`,
  `Papers.«arxiv-2305.01055».logisticLikelihood`,
  `Papers.«arxiv-2305.01055».logisticNegLogLikelihood`,
  `Papers.«arxiv-2305.01055».contDiff_two_logisticNegLogLikelihood`,
  `Papers.«arxiv-2305.01055».posSemidef_hessianMatrix_logisticNegLogLikelihood`,
  `Papers.«arxiv-2305.01055».hasBoundedHessian_logisticNegLogLikelihood`: Section 5 examples.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`): `\label{lem:3}`, Section 5 examples &
`\label{lem:log_likelihood_hessian_is_bounded_restated}`,
`\label{lem:x_update_simplification}` (repaired to use $\bar{M}^{t+1}$ and $\beta_t$; see
`README.md#formalization-notes`), `\label{alg_beta_oracle_simplified}`,
`\label{bounds_for_empirical_lipschitz_constants}`, and
`\label{simplified_beta_oracle_fulfills_requirements_lemma}`.
-/

public section
noncomputable section
open Filter Matrix MeasureTheory PaperLib.Optimization.FirstOrder ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_01055

private abbrev toDualCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearIsometry.toContinuousLinearMap

private lemma isHermitian_smul_real {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma posSemidef_of_inner_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hH : A.IsHermitian)
    (hnn : ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪w, A.toEuclideanLin w⟫_ℝ) : A.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun v ↦ by
    rw [star_trivial, ← Matrix.inner_toEuclideanCLM A (WithLp.toLp 2 v) (WithLp.toLp 2 v)]
    exact hnn (WithLp.toLp 2 v)⟩

private lemma inner_smul_one_sub {n : ℕ} (C : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪w, (C • (1 : Matrix (Fin n) (Fin n) ℝ) - A).toEuclideanLin w⟫_ℝ =
      C * ‖w‖ ^ 2 - ⟪w, A.toEuclideanLin w⟫_ℝ := by
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin w = w :=
    WithLp.ofLp_injective 2 (one_mulVec w.ofLp)
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hone, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq]

private lemma norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0]; simp
  · let : NeZero n := ⟨hn.ne'⟩
    have hsq := (gramMinEig_mul_norm_sq_le M v).2.trans_eq (by rw [gramMaxEig_eq_norm_sq])
    simpa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (norm_nonneg M) (norm_nonneg v))] using Real.sqrt_le_sqrt hsq

private lemma opNorm_le_of_posSemidef_sandwich {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} (hpsd : M.PosSemidef) (hup : (C • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef) :
    ‖M‖ ≤ C := by
  rw [hpsd.l2_opNorm_eq_maxEigenvalue]; let hH : M.IsHermitian := hpsd.isHermitian
  obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let w : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis i
  have hwnorm : ‖w‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hnn : 0 ≤ ⟪w, (C • (1 : Matrix (Fin n) (Fin n) ℝ) - M).toEuclideanLin w⟫_ℝ := by
    change 0 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (C • 1 - M) w⟫_ℝ
    rw [Matrix.inner_toEuclideanCLM]
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hup).2 w.ofLp
  rw [inner_smul_one_sub, hwnorm, one_pow, mul_one] at hnn
  have hwM : ⟪w, M.toEuclideanLin w⟫_ℝ = hH.maxEigenvalue := by
    dsimp only [w]; rw [hH.toEuclideanLin_eigenvectorBasis, inner_smul_right,
      real_inner_self_eq_norm_sq, hwnorm, one_pow, mul_one, ← hi]; simp
  linarith

private lemma hasFDerivAt_quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x ↦ ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ + c)
      (innerSL ℝ ((Q + Qᵀ).toEuclideanLin y + b)) y := by
  let LQ := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  refine (((hasFDerivAt_id y).inner ℝ LQ.hasFDerivAt).add
    (innerSL ℝ b).hasFDerivAt |>.add_const c).congr_fderiv ?_
  ext w; have hadj := inner_toEuclideanLin_eq_transpose Q y w
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, innerSL_apply_apply]
  change ⟪y, Q.toEuclideanLin w⟫_ℝ + ⟪w, LQ y⟫_ℝ + ⟪b, w⟫_ℝ = _
  rw [hadj, real_inner_comm (LQ y) w]
  change ⟪Qᵀ.toEuclideanLin y, w⟫_ℝ + ⟪Q.toEuclideanLin y, w⟫_ℝ + ⟪b, w⟫_ℝ =
    ⟪(Q + Qᵀ).toEuclideanLin y + b, w⟫_ℝ
  rw [map_add, LinearMap.add_apply, inner_add_left, inner_add_left]; ring

/-! ### 1. Deterministic Rayleigh Perturbation and Eventual Gram Eigenvalue Sandwich -/

private lemma sqrt_gramMinEig_sub_le_norm {m n : ℕ} [NeZero n] (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (gramMinEig B) - Real.sqrt (gramMinEig A) ≤ ‖B - A‖ := by
  obtain ⟨w, hw_norm, hw_eq⟩ := exists_unit_norm_sq_eq_gramMinEig A
  have hwB : gramMinEig B ≤ ‖B.toEuclideanLin w‖ ^ 2 := by
    simpa [hw_norm] using (gramMinEig_mul_norm_sq_le B w).1
  have hsqrtA : Real.sqrt (gramMinEig A) = ‖A.toEuclideanLin w‖ := by
    rw [← hw_eq, Real.sqrt_sq (norm_nonneg _)]
  have hsqrtB := (Real.sqrt_le_sqrt hwB).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hsplit : B.toEuclideanLin w = A.toEuclideanLin w + (B - A).toEuclideanLin w := by
    rw [map_sub, LinearMap.sub_apply, add_sub_cancel]
  have htri := (hsplit ▸ norm_add_le _ _).trans
    ((add_le_add le_rfl (norm_toEuclideanLin_le (B - A) w)).trans_eq (by rw [hw_norm, mul_one]))
  linarith

/-- Perturbation bound for $\sqrt{\lambda_{\min}(\cdot^T \cdot)}$ in the induced $\ell_2$ norm. -/
theorem abs_sqrt_gramMinEig_sub_le_norm {m n : ℕ} [NeZero n] (A B : Matrix (Fin m) (Fin n) ℝ) :
    |Real.sqrt (gramMinEig B) - Real.sqrt (gramMinEig A)| ≤ ‖B - A‖ :=
  abs_sub_le_iff.mpr
    ⟨sqrt_gramMinEig_sub_le_norm A B, by simpa [norm_sub_rev] using sqrt_gramMinEig_sub_le_norm B A⟩

/-- Eventual $(1 \pm \epsilon)$-multiplicative sandwich for $\lambda_{\min}((\bar{M}^k)^T\bar{M}^k)$
when $\bar{M}^k \to A$ and $0 < \epsilon < 1$. -/
theorem gramMinEig_eventually_sandwich_of_tendsto {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {MBar : ℕ → Matrix (Fin m) (Fin n) ℝ} (hσ : 0 < gramMinEig A)
    (htend : Filter.Tendsto MBar Filter.atTop (nhds A)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K > (0 : ℕ), ∀ k > K,
      (1 - ε) * gramMinEig A ≤ gramMinEig (MBar k) ∧
        gramMinEig (MBar k) ≤ (1 + ε) * gramMinEig A ∧
        (1 - ε) * gramMinEig (MBar k) ≤ gramMinEig A ∧
        gramMinEig A ≤ (1 + ε) * gramMinEig (MBar k) := by
  let δ : ℝ := ε / 2; have hδ0 : 0 < δ := half_pos hε0; have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hsqrtσ : 0 < Real.sqrt (gramMinEig A) := Real.sqrt_pos.mpr hσ
  let η := min ((Real.sqrt (1 + δ) - 1) * Real.sqrt (gramMinEig A))
    ((1 - Real.sqrt (1 - δ)) * Real.sqrt (gramMinEig A))
  have h1d := Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ))
  have hη : 0 < η := lt_min (mul_pos (sub_pos.mpr h1d) hsqrtσ)
    (mul_pos (sub_pos.mpr ((Real.sqrt_lt_sqrt (by linarith : 0 ≤ 1 - δ)
      (by linarith : 1 - δ < 1)).trans_eq Real.sqrt_one)) hsqrtσ)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend η hη
  refine ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1), fun k hk ↦ ?_⟩
  have hnorm : ‖MBar k - A‖ < η := by
    simpa [dist_eq_norm] using hK₀ k ((le_max_left K₀ 1).trans hk.le)
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((abs_sqrt_gramMinEig_sub_le_norm A (MBar k)).trans hnorm.le)
  have hup_s : Real.sqrt (gramMinEig (MBar k)) ≤ Real.sqrt (1 + δ) * Real.sqrt (gramMinEig A) := by
    linarith [min_le_left ((Real.sqrt (1 + δ) - 1) * Real.sqrt (gramMinEig A))
        ((1 - Real.sqrt (1 - δ)) * Real.sqrt (gramMinEig A)),
      show (Real.sqrt (1 + δ) - 1) * Real.sqrt (gramMinEig A) + Real.sqrt (gramMinEig A) =
        Real.sqrt (1 + δ) * Real.sqrt (gramMinEig A) by ring]
  have hlo_s : Real.sqrt (1 - δ) * Real.sqrt (gramMinEig A) ≤ Real.sqrt (gramMinEig (MBar k)) := by
    linarith [min_le_right ((Real.sqrt (1 + δ) - 1) * Real.sqrt (gramMinEig A))
        ((1 - Real.sqrt (1 - δ)) * Real.sqrt (gramMinEig A)),
      show Real.sqrt (gramMinEig A) - (1 - Real.sqrt (1 - δ)) * Real.sqrt (gramMinEig A) =
        Real.sqrt (1 - δ) * Real.sqrt (gramMinEig A) by ring]
  have hup_δ : gramMinEig (MBar k) ≤ (1 + δ) * gramMinEig A := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hup_s
    rwa [Real.mul_self_sqrt (gramMinEig_nonneg _), mul_mul_mul_comm,
      Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hσ.le] at hsq
  have hlo_δ : (1 - δ) * gramMinEig A ≤ gramMinEig (MBar k) := by
    have hsq := mul_self_le_mul_self (by positivity) hlo_s
    rwa [Real.mul_self_sqrt (gramMinEig_nonneg _), mul_mul_mul_comm,
      Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hσ.le] at hsq
  dsimp only [δ] at hlo_δ hup_δ
  exact ⟨by nlinarith, by nlinarith,
    by nlinarith [mul_le_mul_of_nonneg_left hup_δ (by linarith : 0 ≤ 1 - ε)],
    by nlinarith [mul_le_mul_of_nonneg_left hlo_δ (by linarith : 0 ≤ 1 + ε)]⟩

/-! ### 2. Hessian Sandwich and Convexity of the Bounded-Hessian Proximal Generator -/

private lemma contDiff_boundedHessianPhi {n : ℕ} (γ : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ 2 h) : ContDiff ℝ 2 (boundedHessianPhi γ h) := by
  rw [show boundedHessianPhi γ h = (fun x ↦ (γ / 2) * ‖x‖ ^ 2) - h from
    funext fun x ↦ by simp [boundedHessianPhi_apply]]
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).sub hh

private lemma hasFDerivAt_scaled_half_norm_sq {n : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (γ / 2) * ‖y‖ ^ 2) ((γ • toDualCLM n) x) x := by
  refine ((hasFDerivAt_half_norm_sq x).const_mul γ).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp; ring) |>.congr_fderiv ?_; ext v; rfl

/-- Under `HasBoundedHessian γ h` in positive dimension, `0 ≤ γ`. -/
theorem nonneg_of_hasBoundedHessian {n : ℕ} [NeZero n] {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hbh : HasBoundedHessian γ h) : 0 ≤ γ := by
  obtain ⟨h1, h2⟩ := hasBoundedHessian_iff.mp hbh 0; let e : Fin n → ℝ := Pi.single 0 1
  have hsum := add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 e)
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h2).2 e)
  have heval : star e ⬝ᵥ ((Optimization.hessianMatrix h 0 + γ • 1) *ᵥ e) +
      star e ⬝ᵥ ((γ • 1 - Optimization.hessianMatrix h 0) *ᵥ e) = 2 * γ := by
    simp only [star_trivial, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, e, dotProduct_single_one, Pi.single_eq_same,
      mul_one]; ring
  linarith

/-- Gradient formula $\nabla \phi(x) = \gamma x - \nabla h(x)$ when $h$ is differentiable at $x$. -/
theorem gradient_boundedHessianPhi_eq {n : ℕ} (γ : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hh : DifferentiableAt ℝ h x) :
    gradient (boundedHessianPhi γ h) x = γ • x - gradient h x := by
  have hq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (γ / 2) * ‖y‖ ^ 2) (γ • x) x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add γ 0 x
  rw [show boundedHessianPhi γ h = (fun y ↦ (γ / 2) * ‖y‖ ^ 2) - h from
    funext fun y ↦ by simp [boundedHessianPhi_apply],
    TauCeti.gradient_sub hq.differentiableAt hh, hq.gradient]

/-- Hessian identity $\nabla^2 \phi(x) = \gamma I - \nabla^2 h(x)$ for $C^2$ functions $h$. -/
theorem hessianMatrix_boundedHessianPhi_eq {n : ℕ} (γ : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ 2 h) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (boundedHessianPhi γ h) x =
      γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Optimization.hessianMatrix h x := by
  let L := γ • toDualCLM n
  have hsub : boundedHessianPhi γ h = (fun z ↦ (γ / 2) * ‖z‖ ^ 2) - h :=
    funext fun z ↦ by simp [boundedHessianPhi_apply]
  have hfderiv : fderiv ℝ (boundedHessianPhi γ h) = fun y ↦ L y - fderiv ℝ h y := funext fun y ↦ by
    rw [hsub]; exact ((hasFDerivAt_scaled_half_norm_sq γ y).sub
      (hh.differentiable (by norm_num) y).hasFDerivAt).fderiv
  have hh2 := ((hh.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have hfderiv2 : fderiv ℝ (fderiv ℝ (boundedHessianPhi γ h)) x = L - fderiv ℝ (fderiv ℝ h) x := by
    rw [hfderiv]; exact (L.hasFDerivAt.sub hh2.hasFDerivAt).fderiv
  ext j k; rw [Optimization.hessianMatrix_apply, hfderiv2, Matrix.sub_apply,
    Optimization.hessianMatrix_apply]
  change γ * ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫_ℝ - _ = _
  simp [EuclideanSpace.inner_single_left, Matrix.one_apply]

/-- Positive-semidefinite Hessian sandwich $0 \preceq \nabla^2 \phi(x) \preceq 2\gamma I$. -/
theorem posSemidef_hessianMatrix_boundedHessianPhi {n : ℕ} {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 2 h) (hbh : HasBoundedHessian γ h)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Optimization.hessianMatrix (boundedHessianPhi γ h) x).PosSemidef ∧
      ((2 * γ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        Optimization.hessianMatrix (boundedHessianPhi γ h) x).PosSemidef := by
  rw [hessianMatrix_boundedHessianPhi_eq γ hh x]; obtain ⟨h1, h2⟩ := hasBoundedHessian_iff.mp hbh x
  have heq : (2 * γ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (γ • 1 - Optimization.hessianMatrix h x) =
      Optimization.hessianMatrix h x + γ • 1 := by ext j k; simp; ring
  exact ⟨h2, heq.symm ▸ h1⟩

/-- Global convexity of $\phi(x) = \frac{\gamma}{2}\|x\|^2 - h(x)$ under `HasBoundedHessian γ h`. -/
theorem convexOn_boundedHessianPhi {n : ℕ} {γ : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ 2 h) (hbh : HasBoundedHessian γ h) :
    ConvexOn ℝ Set.univ (boundedHessianPhi γ h) := by
  let φ := boundedHessianPhi γ h; have hφ_cd := contDiff_boundedHessianPhi γ hh
  rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hφ_cd.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt)]
  intro y _ x _; let v := y - x; let g : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x + t • v) v
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (v.ofLp ⬝ᵥ (Optimization.hessianMatrix φ (x + t • v) *ᵥ v.ofLp)) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hf2 := ((hφ_cd.contDiffAt (x := x + t • v)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
    simpa [g, Optimization.fderiv_fderiv_eq_dotProduct_mulVec] using
      (hf2.hasFDerivAt.comp_hasDerivAt t hline).clm_apply (hasDerivAt_const t v)
  have h01 := monotone_of_deriv_nonneg (fun t ↦ (hg_deriv t).differentiableAt) (fun t ↦ by
    rw [(hg_deriv t).deriv]
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_hessianMatrix_boundedHessianPhi hh hbh (x + t • v)).1).2 v.ofLp) zero_le_one
  have hg0 : g 0 = fderiv ℝ φ x v := by simp [g]
  have hg1 : g 1 = fderiv ℝ φ y v := by simp [g, v]
  rw [sub_apply]; linarith

/-! ### 3. Quadratic Simplification and Closed-Form Solution of the $x$-Update -/

/-- Exact quadratic Bregman-divergence expansion for $\phi = \mathrm{boundedHessianPhi}\,\gamma\,h$.
-/
theorem bregmanDivergence_boundedHessianPhi {n : ℕ} {γ : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {xCurr : EuclideanSpace ℝ (Fin n)} (hh : DifferentiableAt ℝ h xCurr)
    (x : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence (boundedHessianPhi γ h) x xCurr =
      (γ / 2) * ‖x - xCurr‖ ^ 2 - h x + h xCurr + ⟪gradient h xCurr, x - xCurr⟫_ℝ := by
  have heq : boundedHessianPhi γ h = fun z ↦ γ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) + (-1 : ℝ) * h z :=
    funext fun z ↦ by simp [boundedHessianPhi_apply]; ring
  have hbh : bregmanDivergence h x xCurr = h x - h xCurr - ⟪gradient h xCurr, x - xCurr⟫_ℝ := by
    simpa using (hasGradientAt_iff_hasFDerivAt_innerSL.mp hh.hasGradientAt).bregmanDivergence_eq x
  rw [heq, bregmanDivergence_linear_comb (hasFDerivAt_half_norm_sq xCurr).differentiableAt hh,
    bregmanDivergence_half_norm_sq, hbh]; ring

/-- Cancellation of $h(x)$ in $g^{t+1}(x)$ when $\phi = \mathrm{boundedHessianPhi}\,\gamma\,h$. -/
theorem xSubproblemObj_boundedHessianPhi_eq {n : ℕ} {γ : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n))
    (βCurr : ℝ) (hh : DifferentiableAt ℝ h xCurr) (x : EuclideanSpace ℝ (Fin n)) :
    xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr x =
      -⟪zCurr, MBarNext.toEuclideanLin x⟫_ℝ +
        (βCurr / 2) * ‖MBarNext.toEuclideanLin x - yNext‖ ^ 2 +
        (γ / 2) * ‖x - xCurr‖ ^ 2 + h xCurr + ⟪gradient h xCurr, x - xCurr⟫_ℝ := by
  rw [xSubproblemObj_def, bregmanDivergence_boundedHessianPhi hh x]; ring

/-- System matrix $A = \beta_t (\bar{M}^{t+1})^T \bar{M}^{t+1} + \gamma I$ of the $x$-update. -/
def boundedHessianXUpdateMatrix {n : ℕ} (βCurr γ : ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  βCurr • (MBarNextᵀ * MBarNext) + γ • (1 : Matrix (Fin n) (Fin n) ℝ)
theorem boundedHessianXUpdateMatrix_def {n : ℕ} (βCurr γ : ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) :
    boundedHessianXUpdateMatrix βCurr γ MBarNext =
      βCurr • (MBarNextᵀ * MBarNext) + γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- `boundedHessianXUpdateMatrix` is symmetric (`IsHermitian`). -/
theorem isHermitian_boundedHessianXUpdateMatrix {n : ℕ} (βCurr γ : ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) :
    (boundedHessianXUpdateMatrix βCurr γ MBarNext).IsHermitian := by
  rw [boundedHessianXUpdateMatrix_def]
  exact (isHermitian_smul_real βCurr
      (by simpa using Matrix.isHermitian_conjTranspose_mul_self MBarNext))
    |>.add (isHermitian_smul_real γ Matrix.isHermitian_one)

/-- When $\beta_t \ge 0$ and $\gamma > 0$, `boundedHessianXUpdateMatrix` is positive definite. -/
theorem posDef_boundedHessianXUpdateMatrix {n : ℕ} {βCurr γ : ℝ}
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (hβ : 0 ≤ βCurr) (hγ : 0 < γ) :
    (boundedHessianXUpdateMatrix βCurr γ MBarNext).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_boundedHessianXUpdateMatrix βCurr γ MBarNext, fun v hv ↦ ?_⟩
  rw [boundedHessianXUpdateMatrix_def]
  have hpsd : (MBarNextᵀ * MBarNext).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self MBarNext
  have hgram := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  have hone := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef)).2 hv
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hβ hgram) (mul_pos hγ hone)

private lemma inner_boundedHessianXUpdateMatrix {n : ℕ} (βCurr γ : ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (boundedHessianXUpdateMatrix βCurr γ MBarNext).toEuclideanLin v⟫_ℝ =
      βCurr * ‖MBarNext.toEuclideanLin v‖ ^ 2 + γ * ‖v‖ ^ 2 := by
  have hgram : ⟪v, (MBarNextᵀ * MBarNext).toEuclideanLin v⟫_ℝ =
      ‖MBarNext.toEuclideanLin v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa using (Matrix.inner_toEuclideanLin_toEuclideanLin MBarNext 1 v).symm
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v :=
    WithLp.ofLp_injective 2 (one_mulVec v.ofLp)
  rw [boundedHessianXUpdateMatrix_def, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, hone, inner_add_right, inner_smul_right,
    inner_smul_right, hgram, real_inner_self_eq_norm_sq]

/-- Quadratic form $g^{t+1}(x) = \frac{1}{2}\langle x, A x \rangle + \langle b, x \rangle + c$. -/
theorem xSubproblemObj_boundedHessianPhi_quadratic_eq {n : ℕ} {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ) (hh : DifferentiableAt ℝ h xCurr)
    (x : EuclideanSpace ℝ (Fin n)) :
    xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr x =
      (1 / 2 : ℝ) * ⟪x, (boundedHessianXUpdateMatrix βCurr γ MBarNext).toEuclideanLin x⟫_ℝ +
        ⟪gradient h xCurr - βCurr • MBarNextᵀ.toEuclideanLin yNext -
          MBarNextᵀ.toEuclideanLin zCurr - γ • xCurr, x⟫_ℝ +
        ((βCurr / 2) * ‖yNext‖ ^ 2 + (γ / 2) * ‖xCurr‖ ^ 2 + h xCurr -
          ⟪gradient h xCurr, xCurr⟫_ℝ) := by
  have hyx : ⟪MBarNext.toEuclideanLin x, yNext⟫_ℝ = ⟪MBarNextᵀ.toEuclideanLin yNext, x⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_eq_transpose]
  rw [xSubproblemObj_boundedHessianPhi_eq MBarNext yNext zCurr xCurr βCurr hh x,
    inner_boundedHessianXUpdateMatrix, norm_sub_sq_real (MBarNext.toEuclideanLin x) yNext,
    norm_sub_sq_real x xCurr, inner_toEuclideanLin_eq_transpose MBarNext zCurr x, hyx,
    real_inner_comm xCurr x]
  simp only [inner_sub_left, inner_smul_left, inner_sub_right, RCLike.conj_to_real]; ring

private lemma hasGradientAt_xSubproblemObj_boundedHessianPhi {n : ℕ} (γ : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ) (hh : DifferentiableAt ℝ h xCurr)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr)
      ((boundedHessianXUpdateMatrix βCurr γ MBarNext).toEuclideanLin x +
        (gradient h xCurr - βCurr • MBarNextᵀ.toEuclideanLin yNext -
          MBarNextᵀ.toEuclideanLin zCurr - γ • xCurr)) x := by
  let A := boundedHessianXUpdateMatrix βCurr γ MBarNext
  have hAsym : Aᵀ = A := by
    simpa [Matrix.IsHermitian] using isHermitian_boundedHessianXUpdateMatrix βCurr γ MBarNext
  have hA2 : (1 / 2 : ℝ) • A + ((1 / 2 : ℝ) • A)ᵀ = A := by
    rw [Matrix.transpose_smul, hAsym, ← add_smul]; norm_num
  rw [hasGradientAt_iff_hasFDerivAt_innerSL,
    show xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr =
      fun u ↦ ⟪u, ((1 / 2 : ℝ) • A).toEuclideanLin u⟫_ℝ +
        ⟪gradient h xCurr - βCurr • MBarNextᵀ.toEuclideanLin yNext -
          MBarNextᵀ.toEuclideanLin zCurr - γ • xCurr, u⟫_ℝ +
        ((βCurr / 2) * ‖yNext‖ ^ 2 + (γ / 2) * ‖xCurr‖ ^ 2 + h xCurr -
          ⟪gradient h xCurr, xCurr⟫_ℝ) from funext fun u ↦ by
      rw [xSubproblemObj_boundedHessianPhi_quadratic_eq MBarNext yNext zCurr xCurr βCurr hh u,
        map_smul, LinearMap.smul_apply, inner_smul_right]]
  simpa only [hA2] using hasFDerivAt_quadForm ((1 / 2 : ℝ) • A) _ _ x

private lemma hasGradientAt_self_xSubproblemObj {n : ℕ} (γ : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n))
    (βCurr : ℝ) (hh : DifferentiableAt ℝ h xCurr) (z : EuclideanSpace ℝ (Fin n)) :
    let g := xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr
    HasGradientAt g (gradient g z) z := by
  intro g
  have hg := hasGradientAt_xSubproblemObj_boundedHessianPhi γ MBarNext yNext zCurr xCurr βCurr hh z
  rwa [HasGradientAt.gradient hg]

private lemma contDiff_xSubproblemObj_boundedHessianPhi {n : ℕ} (γ : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ) (hh : DifferentiableAt ℝ h xCurr) :
    ContDiff ℝ 1 (xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (boundedHessianXUpdateMatrix βCurr γ MBarNext)
  rw [funext
    (xSubproblemObj_boundedHessianPhi_quadratic_eq (γ := γ) MBarNext yNext zCurr xCurr βCurr hh)]
  exact ((contDiff_const.mul (contDiff_id.inner ℝ L.contDiff)).add (innerSL ℝ _).contDiff).add
    contDiff_const

private lemma xSubproblemObj_boundedHessianPhi_taylor_eq {n : ℕ} (γ : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ) (hh : DifferentiableAt ℝ h xCurr)
    (x u : EuclideanSpace ℝ (Fin n)) :
    let g := xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr
    g u - g x - ⟪gradient g x, u - x⟫_ℝ =
      (1 / 2 : ℝ) *
        ⟪u - x, (boundedHessianXUpdateMatrix βCurr γ MBarNext).toEuclideanLin (u - x)⟫_ℝ := by
  intro g; let A := boundedHessianXUpdateMatrix βCurr γ MBarNext
  have hAsym : Aᵀ = A := by
    simpa [Matrix.IsHermitian] using isHermitian_boundedHessianXUpdateMatrix βCurr γ MBarNext
  dsimp only [g]; rw [HasGradientAt.gradient
      (hasGradientAt_xSubproblemObj_boundedHessianPhi γ MBarNext yNext zCurr xCurr βCurr hh x),
    xSubproblemObj_boundedHessianPhi_quadratic_eq MBarNext yNext zCurr xCurr βCurr hh u,
    xSubproblemObj_boundedHessianPhi_quadratic_eq MBarNext yNext zCurr xCurr βCurr hh x]
  change (1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ + _ + _ -
      ((1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ + _ + _) - ⟪A.toEuclideanLin x + _, u - x⟫_ℝ =
    (1 / 2 : ℝ) * ⟪u - x, A.toEuclideanLin (u - x)⟫_ℝ
  have hsym : ⟪x, A.toEuclideanLin u⟫_ℝ = ⟪u, A.toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_transpose, hAsym, real_inner_comm]
  simp only [map_sub, inner_sub_left, inner_sub_right, inner_add_left, hsym,
    real_inner_comm u (A.toEuclideanLin x), real_inner_comm x (A.toEuclideanLin x)]; ring

/-- Strong convexity of $g^{t+1}$, quadratic Taylor sandwich, and Lipschitz gradient. -/
theorem strongConvexOn_xSubproblemObj_boundedHessianPhi {n : ℕ} [NeZero n] {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) {βCurr : ℝ} (hh : DifferentiableAt ℝ h xCurr)
    (hγ : 0 ≤ γ) (hβ : 0 ≤ βCurr) :
    let g := xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr
    StrongConvexOn Set.univ (γ + βCurr * gramMinEig MBarNext) g ∧
      StrongConvexOn Set.univ γ g ∧ StrongConvexOn Set.univ (γ / 2) g ∧
      (∀ x u : EuclideanSpace ℝ (Fin n),
        ((γ + βCurr * gramMinEig MBarNext) / 2) * ‖u - x‖ ^ 2 ≤
            g u - g x - ⟪gradient g x, u - x⟫_ℝ ∧
          g u - g x - ⟪gradient g x, u - x⟫_ℝ ≤
            ((γ + βCurr * gramMaxEig MBarNext) / 2) * ‖u - x‖ ^ 2) ∧
      LipschitzWith ⟨γ + βCurr * gramMaxEig MBarNext,
        add_nonneg hγ (mul_nonneg hβ (by rw [gramMaxEig_eq_norm_sq]; positivity))⟩
        (gradient g) := by
  intro g
  have hsand : ∀ x u : EuclideanSpace ℝ (Fin n),
      ((γ + βCurr * gramMinEig MBarNext) / 2) * ‖u - x‖ ^ 2 ≤
          g u - g x - ⟪gradient g x, u - x⟫_ℝ ∧
        g u - g x - ⟪gradient g x, u - x⟫_ℝ ≤
          ((γ + βCurr * gramMaxEig MBarNext) / 2) * ‖u - x‖ ^ 2 := fun x u ↦ by
    have ht := xSubproblemObj_boundedHessianPhi_taylor_eq γ MBarNext yNext zCurr xCurr βCurr hh x u
    dsimp only at ht; rw [ht, inner_boundedHessianXUpdateMatrix]
    obtain ⟨hlo, hhi⟩ := gramMinEig_mul_norm_sq_le MBarNext (u - x)
    exact ⟨by nlinarith, by nlinarith⟩
  have hsc : StrongConvexOn Set.univ (γ + βCurr * gramMinEig MBarNext) g :=
    (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ fun z _ ↦
      hasGradientAt_self_xSubproblemObj γ MBarNext yNext zCurr xCurr βCurr hh z).mpr
      fun x _ u _ ↦ by linarith [(hsand x u).1]
  have hsc_γ : StrongConvexOn Set.univ γ g :=
    hsc.mono (by linarith [mul_nonneg hβ (gramMinEig_nonneg MBarNext)])
  refine ⟨hsc, hsc_γ, hsc_γ.mono (by linarith), hsand, LipschitzWith.of_dist_le_mul fun u x ↦ ?_⟩
  simp only [dist_eq_norm]; let A := boundedHessianXUpdateMatrix βCurr γ MBarNext
  have hdiff : gradient g u - gradient g x = A.toEuclideanLin (u - x) := by
    rw [HasGradientAt.gradient
        (hasGradientAt_xSubproblemObj_boundedHessianPhi γ MBarNext yNext zCurr xCurr βCurr hh u),
      HasGradientAt.gradient
        (hasGradientAt_xSubproblemObj_boundedHessianPhi γ MBarNext yNext zCurr xCurr βCurr hh x),
      add_sub_add_right_eq_sub, ← map_sub]
  have hA_psd : A.PosSemidef := posSemidef_of_inner_nonneg
    (isHermitian_boundedHessianXUpdateMatrix βCurr γ MBarNext) fun w ↦ by
      rw [inner_boundedHessianXUpdateMatrix]; positivity
  have hA_up :
      ((γ + βCurr * gramMaxEig MBarNext) • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef :=
    posSemidef_of_inner_nonneg ((isHermitian_smul_real _ Matrix.isHermitian_one).sub
      (isHermitian_boundedHessianXUpdateMatrix βCurr γ MBarNext)) fun w ↦ by
      rw [inner_smul_one_sub, inner_boundedHessianXUpdateMatrix]
      nlinarith [(gramMinEig_mul_norm_sq_le MBarNext w).2]
  rw [hdiff]; exact (norm_toEuclideanLin_le A (u - x)).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_of_posSemidef_sandwich hA_psd hA_up) (norm_nonneg _))

/-- Equivalence of the reduced quadratic objective in `IsBoundedHessianISADRun` with $g^{t+1}$. -/
theorem isMinOn_xSubproblemObj_boundedHessianPhi_iff {n : ℕ} {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (hh : DifferentiableAt ℝ h xCurr) :
    IsMinOn (xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr)
        Set.univ xNext ↔
      IsMinOn (fun x' ↦ -⟪zCurr, MBarNext.toEuclideanLin x'⟫_ℝ +
        (βCurr / 2) * ‖MBarNext.toEuclideanLin x' - yNext‖ ^ 2 +
        (γ / 2) * ‖x' - xCurr‖ ^ 2 + ⟪gradient h xCurr, x' - xCurr⟫_ℝ) Set.univ xNext := by
  simp only [isMinOn_iff, Set.mem_univ, forall_const,
    xSubproblemObj_boundedHessianPhi_eq MBarNext yNext zCurr xCurr βCurr hh]
  exact ⟨fun hmin x' ↦ by linarith [hmin x'], fun hmin x' ↦ by linarith [hmin x']⟩

/-- Criticality $x_{t+1} \in \mathrm{Crit}\,g^{t+1}$ iff $x_{t+1}$ minimizes $g^{t+1}$ globally. -/
theorem mem_criticalSetReal_xSubproblemObj_boundedHessianPhi_iff_isMinOn {n : ℕ} {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n)) {βCurr : ℝ}
    (hh : DifferentiableAt ℝ h xCurr) (hγ : 0 ≤ γ) (hβ : 0 ≤ βCurr) :
    xNext ∈ criticalSetReal
        (xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr) ↔
      IsMinOn (xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr)
        Set.univ xNext := by
  let g := xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr
  have hcd := contDiff_xSubproblemObj_boundedHessianPhi γ MBarNext yNext zCurr xCurr βCurr hh
  have hhg := hasGradientAt_self_xSubproblemObj γ MBarNext yNext zCurr xCurr βCurr hh
  have hg_conv : ConvexOn ℝ Set.univ g :=
    (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hhg z)).mpr fun x _ u _ ↦ by
      have ht :=
        xSubproblemObj_boundedHessianPhi_taylor_eq γ MBarNext yNext zCurr xCurr βCurr hh x u
      dsimp only at ht
      have hnn : 0 ≤ g u - g x - ⟪gradient g x, u - x⟫_ℝ := by
        rw [ht, inner_boundedHessianXUpdateMatrix]; positivity
      linarith
  rw [mem_criticalSetReal_iff_gradient_eq_zero hcd.contDiffAt,
    isMinOn_iff_gradient_eq_zero_of_convexOn hg_conv hhg]

/-- Closed-form characterization of the $x$-update when $\gamma > 0$ and $\beta_t \ge 0$. -/
theorem mem_criticalSetReal_xSubproblemObj_boundedHessianPhi_iff_eq {n : ℕ} {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n)) {βCurr : ℝ}
    (hh : DifferentiableAt ℝ h xCurr) (hγ : 0 < γ) (hβ : 0 ≤ βCurr) :
    xNext ∈ criticalSetReal
        (xSubproblemObj h (boundedHessianPhi γ h) MBarNext yNext zCurr xCurr βCurr) ↔
      xNext = (boundedHessianXUpdateMatrix βCurr γ MBarNext)⁻¹.toEuclideanLin
        (MBarNextᵀ.toEuclideanLin zCurr + βCurr • MBarNextᵀ.toEuclideanLin yNext +
          γ • xCurr - gradient h xCurr) := by
  let A := boundedHessianXUpdateMatrix βCurr γ MBarNext
  let rhsVec := MBarNextᵀ.toEuclideanLin zCurr + βCurr • MBarNextᵀ.toEuclideanLin yNext +
    γ • xCurr - gradient h xCurr
  have hcd := contDiff_xSubproblemObj_boundedHessianPhi γ MBarNext yNext zCurr xCurr βCurr hh
  have hgrad := HasGradientAt.gradient
    (hasGradientAt_xSubproblemObj_boundedHessianPhi γ MBarNext yNext zCurr xCurr βCurr hh xNext)
  have hA_det : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp
    (posDef_boundedHessianXUpdateMatrix MBarNext hβ hγ).isUnit).ne_zero
  rw [mem_criticalSetReal_iff_gradient_eq_zero hcd.contDiffAt, hgrad,
    show gradient h xCurr - βCurr • MBarNextᵀ.toEuclideanLin yNext -
      MBarNextᵀ.toEuclideanLin zCurr - γ • xCurr = -rhsVec by dsimp [rhsVec]; abel,
    add_neg_eq_zero, ← A.toEuclideanCLE_apply hA_det xNext]
  change (A.toEuclideanCLE hA_det) xNext = rhsVec ↔ xNext = A⁻¹.toEuclideanLin rhsVec
  rw [← A.toEuclideanCLE_symm_apply hA_det rhsVec]
  exact ⟨fun h ↦ by rw [← h, ContinuousLinearEquiv.symm_apply_apply],
    fun h ↦ by rw [h, ContinuousLinearEquiv.apply_symm_apply]⟩

/-- Positivity preservation of `apoBounded` when $\beta > 0$, $\gamma > 0$, and $\epsilon > 0$. -/
theorem apoBounded_pos {n : ℕ} [NeZero n] {β : ℝ} (MBar : Matrix (Fin n) (Fin n) ℝ)
    {γ ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) : 0 < apoBounded β MBar γ ε := by
  rw [apoBounded_def]; dsimp only; split_ifs with h0
  · exact hβ
  · exact hβ
  · have hσ : 0 < gramMinEig MBar := lt_of_le_of_ne (gramMinEig_nonneg MBar) (Ne.symm h0)
    have hlt := (Real.sqrt_sq hγ.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg γ)
        (by nlinarith [sq_pos_of_pos hγ] : γ ^ 2 < γ ^ 2 + (1 + ε) * 160 * γ ^ 2))
    exact div_pos (by linarith : 0 < -γ + Real.sqrt (γ ^ 2 + (1 + ε) * 160 * γ ^ 2)) (by positivity)

/-- Every iterate penalty $\beta_t$ along `IsBoundedHessianISADRun` is strictly positive. -/
theorem IsBoundedHessianISADRun.beta_pos {n : ℕ} [NeZero n] {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {γ ε : ℝ} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {β : ℕ → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)} (hγ : 0 < γ) (hε : 0 < ε)
    (hrun : IsBoundedHessianISADRun h P γ ε MBar β x y z) (t : ℕ) : 0 < β t := by
  rw [isBoundedHessianISADRun_def] at hrun
  induction t with
  | zero => exact hrun.1
  | succ t ih => rw [(hrun.2 t).2.2.2.2]; exact apoBounded_pos (MBar (t + 1)) ih hγ hε

/-- Every `IsBoundedHessianISADRun` trajectory is a valid `IsMetaISADRun` trajectory. -/
theorem IsBoundedHessianISADRun.isMetaISADRun {n : ℕ} [NeZero n] {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {γ ε : ℝ} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {β : ℕ → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 1 h) (hγ : 0 < γ)
    (hε : 0 < ε) (hrun : IsBoundedHessianISADRun h P γ ε MBar β x y z) :
    IsMetaISADRun h P (boundedHessianPhi γ h) MBar β x y z := by
  rw [isMetaISADRun_def]; intro t; have hβt : 0 < β t := hrun.beta_pos hγ hε t
  rw [isBoundedHessianISADRun_def] at hrun; obtain ⟨hy_top, hy_min, hx_min, hz_eq, -⟩ := hrun.2 t
  have hh_diff : DifferentiableAt ℝ h (x t) := hh.differentiable one_ne_zero (x t)
  rw [isMetaISADStep_def]; refine ⟨hβt, hy_top, hy_min, ?_, hz_eq⟩
  rwa [mem_criticalSetReal_xSubproblemObj_boundedHessianPhi_iff_isMinOn
    (MBar (t + 1)) (y (t + 1)) (z t) (x t) (x (t + 1)) hh_diff hγ.le hβt.le,
    isMinOn_xSubproblemObj_boundedHessianPhi_iff _ _ _ _ _ _ hh_diff]

/-! ### 4. Global and Empirical Lipschitz Constants of $\nabla \phi$ and $\nabla h + \nabla \phi$ -/

/-- Global $(2\gamma)$-Lipschitz bound of $\nabla \phi$. -/
theorem norm_gradient_boundedHessianPhi_sub_le {n : ℕ} {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 2 h) (hbh : HasBoundedHessian γ h)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (boundedHessianPhi γ h) u - gradient (boundedHessianPhi γ h) v‖ ≤
      2 * γ * ‖u - v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim u v]; simp
  · let : NeZero n := ⟨hn.ne'⟩
    have hγ0 : 0 ≤ γ := nonneg_of_hasBoundedHessian hbh
    let φ := boundedHessianPhi γ h; have hφ_cd := contDiff_boundedHessianPhi γ hh
    have hf2_diff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        DifferentiableAt ℝ (fderiv ℝ φ) z := fun z _ ↦
      ((hφ_cd.contDiffAt (x := z)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hf2_bound : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ 2 * γ := fun z _ ↦ by
      obtain ⟨hpsd, hup⟩ := posSemidef_hessianMatrix_boundedHessianPhi hh hbh z
      have hHnorm := opNorm_le_of_posSemidef_sandwich hpsd hup
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
      rw [Real.norm_eq_abs, Optimization.fderiv_fderiv_eq_dotProduct_mulVec,
        (Matrix.inner_toEuclideanCLM (Optimization.hessianMatrix φ z) p q).symm, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm p _).trans ((mul_le_mul_of_nonneg_left
        ((norm_toEuclideanLin_le _ q).trans (mul_le_mul_of_nonneg_right hHnorm (norm_nonneg q)))
        (norm_nonneg p)).trans_eq (by ring))
    have hfderiv_lip := Convex.norm_image_sub_le_of_norm_fderiv_le hf2_diff hf2_bound convex_univ
      (Set.mem_univ v) (Set.mem_univ u)
    have hgrad_norm : ‖gradient φ u - gradient φ v‖ = ‖fderiv ℝ φ u - fderiv ℝ φ v‖ := by
      change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ u) -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ v)‖ = _
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rwa [hgrad_norm]

/-- Global $\gamma$-Lipschitz bound of $\nabla h + \nabla \phi$. -/
theorem norm_gradient_add_boundedHessianPhi_sub_le {n : ℕ} {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 2 h) (hbh : HasBoundedHessian γ h)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖(gradient h u + gradient (boundedHessianPhi γ h) u) -
        (gradient h v + gradient (boundedHessianPhi γ h) v)‖ ≤ γ * ‖u - v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim u v]; simp
  · let : NeZero n := ⟨hn.ne'⟩; have hd : Differentiable ℝ h := hh.differentiable (by norm_num)
    rw [gradient_boundedHessianPhi_eq γ (hd u), gradient_boundedHessianPhi_eq γ (hd v),
      add_sub_cancel, add_sub_cancel, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (nonneg_of_hasBoundedHessian hbh)]

/-- Empirical Lipschitz bounds $L^e_{\nabla \phi} \le 2\gamma$ and
$L^e_{\nabla h + \nabla \phi} \le \gamma$. -/
theorem empiricalLipschitz_boundedHessianPhi_le {n : ℕ} [NeZero n] {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 2 h) (hbh : HasBoundedHessian γ h)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    empiricalLipschitz (gradient (boundedHessianPhi γ h)) x ≤ 2 * γ ∧
      empiricalLipschitz (fun u ↦ gradient h u + gradient (boundedHessianPhi γ h) u) x ≤ γ := by
  have hγ0 := nonneg_of_hasBoundedHessian hbh
  exact ⟨(eEmpiricalLipschitz_le_of_bound (by positivity) fun t ↦
      norm_gradient_boundedHessianPhi_sub_le hh hbh (x (t + 1)) (x t)).2,
    (eEmpiricalLipschitz_le_of_bound hγ0 fun t ↦
      norm_gradient_add_boundedHessianPhi_sub_le hh hbh (x (t + 1)) (x t)).2⟩

/-- Finiteness (`≠ ⊤`) of the extended empirical Lipschitz constants. -/
theorem eEmpiricalLipschitz_boundedHessianPhi_ne_top {n : ℕ} [NeZero n] {γ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 2 h) (hbh : HasBoundedHessian γ h)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    eEmpiricalLipschitz (gradient (boundedHessianPhi γ h)) x ≠ ⊤ ∧
      eEmpiricalLipschitz (fun u ↦ gradient h u + gradient (boundedHessianPhi γ h) u) x ≠ ⊤ := by
  have hγ0 := nonneg_of_hasBoundedHessian hbh
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eEmpiricalLipschitz_le_of_bound (by positivity)
      fun t ↦ norm_gradient_boundedHessianPhi_sub_le hh hbh (x (t + 1)) (x t)).1,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eEmpiricalLipschitz_le_of_bound hγ0
      fun t ↦ norm_gradient_add_boundedHessianPhi_sub_le hh hbh (x (t + 1)) (x t)).1⟩

/-! ### 5. Fulfillment of Adaptive Penalty Oracle Requirements by $\mathrm{APO}_{\mathrm{B}}$ -/

private lemma apoBounded_reset_eq {s γ ε : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hε : 0 < ε) :
    let β_new := (-γ + Real.sqrt (γ ^ 2 + (1 + ε) * 160 * γ ^ 2)) / (2 * s)
    s * β_new + γ = ((1 + ε) * (40 * γ ^ 2)) / (s * β_new) := by
  intro β_new
  have hu_eq : s * β_new = (-γ + Real.sqrt (γ ^ 2 + (1 + ε) * 160 * γ ^ 2)) / 2 := by
    dsimp [β_new]; field_simp [hs.ne']
  have hlt := (Real.sqrt_sq hγ.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg γ)
    (by nlinarith [sq_pos_of_pos hγ] : γ ^ 2 < γ ^ 2 + (1 + ε) * 160 * γ ^ 2))
  have hu_pos : 0 < s * β_new := by rw [hu_eq]; linarith
  have hsq : (2 * (s * β_new) + γ) ^ 2 = γ ^ 2 + (1 + ε) * 160 * γ ^ 2 := by
    rw [show 2 * (s * β_new) + γ = Real.sqrt (γ ^ 2 + (1 + ε) * 160 * γ ^ 2) by rw [hu_eq]; ring,
      Real.sq_sqrt (by positivity)]
  rw [eq_div_iff hu_pos.ne']; nlinarith

private lemma apoBounded_window_of_reset {σ s_a s_b β_star γ ε : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hε : 0 < ε) (hβ : 0 < β_star)
    (ha_lo : (1 - ε / (12 + 10 * ε)) * σ ≤ s_a) (ha_hi : s_a ≤ (1 + ε / (12 + 10 * ε)) * σ)
    (hb_lo : (1 - ε / (12 + 10 * ε)) * σ ≤ s_b) (hb_hi : s_b ≤ (1 + ε / (12 + 10 * ε)) * σ)
    (hreset : s_a * β_star + γ = ((1 + ε) * (40 * γ ^ 2)) / (s_a * β_star)) :
    ((1 + 0.5 * ε) * (40 * γ ^ 2)) / (s_b * β_star) < s_b * β_star + γ ∧
      s_b * β_star + γ < ((1 + 2 * ε) * (40 * γ ^ 2)) / (s_b * β_star) := by
  let ε' := ε / (12 + 10 * ε); have hd_pos : 0 < 12 + 10 * ε := by positivity
  have hε'0 : 0 < ε' := div_pos hε hd_pos
  have hε'10 : ε' < 1 / 10 := by dsimp [ε']; rw [div_lt_div_iff₀ hd_pos (by norm_num)]; linarith
  have hsaβ : 0 < s_a * β_star := mul_pos (lt_of_lt_of_le (mul_pos (by linarith) hσ) ha_lo) hβ
  have hsbβ : 0 < s_b * β_star := mul_pos (lt_of_lt_of_le (mul_pos (by linarith) hσ) hb_lo) hβ
  have hprod : s_a * β_star * (s_a * β_star + γ) = (1 + ε) * (40 * γ ^ 2) := by
    have h1 := congr_arg (fun t ↦ s_a * β_star * t) hreset; rwa [mul_div_cancel₀ _ hsaβ.ne'] at h1
  have hsq1 : (1 + ε') ^ 2 < 1 + 3 * ε' := by nlinarith [sq_pos_of_pos hε'0]
  have hsq2 : 1 - 2 * ε' < (1 - ε') ^ 2 := by nlinarith [sq_pos_of_pos hε'0]
  have hrel2 : (1 + ε') ^ 2 * (1 + 0.5 * ε) < (1 - ε') ^ 2 * (1 + ε) := by
    have : ε' * (5 + 3.5 * ε) < 0.5 * ε := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_lt_iff₀ hd_pos]; nlinarith
    nlinarith
  have hrel3 : (1 + ε') ^ 2 * (1 + ε) < (1 - ε') ^ 2 * (1 + 2 * ε) := by
    have : ε' * (5 + 7 * ε) < ε := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_lt_iff₀ hd_pos]; nlinarith
    nlinarith
  have hmono : ∀ {u v : ℝ}, 0 < u → 0 < v → (1 - ε') * u ≤ (1 + ε') * v →
      (1 - ε') ^ 2 * (u * (u + γ)) < (1 + ε') ^ 2 * (v * (v + γ)) := fun {u v} hu hv huv ↦ by
    have h1 : (1 - ε') * (u + γ) < (1 + ε') * (v + γ) := by nlinarith
    have h2 := (mul_le_mul_of_nonneg_right huv (mul_nonneg (by linarith : 0 ≤ 1 - ε')
      (add_pos hu hγ).le)).trans_lt
      (mul_lt_mul_of_pos_left h1 (mul_pos (by linarith : 0 < 1 + ε') hv))
    linarith [show (1 - ε') ^ 2 * (u * (u + γ)) = ((1 - ε') * u) * ((1 - ε') * (u + γ)) by ring,
      show (1 + ε') ^ 2 * (v * (v + γ)) = ((1 + ε') * v) * ((1 + ε') * (v + γ)) by ring]
  refine ⟨(div_lt_iff₀ hsbβ).mpr ?_, (lt_div_iff₀ hsbβ).mpr ?_⟩
  · have h5 : (1 + ε') ^ 2 * ((1 + 0.5 * ε) * (40 * γ ^ 2)) <
        (1 + ε') ^ 2 * ((s_b * β_star) * (s_b * β_star + γ)) :=
      (by ring : _ = ((1 + ε') ^ 2 * (1 + 0.5 * ε)) * (40 * γ ^ 2)).trans_lt
        ((mul_lt_mul_of_pos_right hrel2 (by positivity)).trans
          ((by rw [mul_assoc, ← hprod] :
              _ = (1 - ε') ^ 2 * (s_a * β_star * (s_a * β_star + γ))).trans_lt
            (hmono hsaβ hsbβ (by nlinarith))))
    linarith [lt_of_mul_lt_mul_left h5 (sq_nonneg (1 + ε'))]
  · have h5 : (1 - ε') ^ 2 * ((s_b * β_star) * (s_b * β_star + γ)) <
        (1 - ε') ^ 2 * ((1 + 2 * ε) * (40 * γ ^ 2)) :=
      (hmono hsbβ hsaβ (by nlinarith)).trans
        ((by rw [hprod]; ring : _ = ((1 + ε') ^ 2 * (1 + ε)) * (40 * γ ^ 2)).trans_lt
          ((mul_lt_mul_of_pos_right hrel3 (by positivity)).trans_eq (by ring)))
    linarith [lt_of_mul_lt_mul_left h5 (sq_nonneg (1 - ε'))]

/-- Pathwise fulfillment of `IsAdaptivePenaltySeq` by `ISAD - Bounded Hessian` whenever
$\bar{M}^t \to A$ with $\lambda_{\min}(A^T A) > 0$. -/
theorem boundedHessianISAD_isAdaptivePenaltySeq_of_tendsto {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal} {γ ε : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h) (hbh : HasBoundedHessian γ h)
    (hγ : 0 < γ) (hε : 0 < ε) (hσ : 0 < gramMinEig A)
    (htend : Filter.Tendsto MBar Filter.atTop (nhds A))
    (hrun : IsBoundedHessianISADRun h P γ ε MBar β x y z) :
    IsAdaptivePenaltySeq h (boundedHessianPhi γ h) (gramMinEig A) MBar β x y z := by
  let ε' := ε / (12 + 10 * ε); have hd_pos : 0 < 12 + 10 * ε := by positivity
  have hε'0 : 0 < ε' := div_pos hε hd_pos
  have hε'10 : ε' < 1 / 10 := by dsimp [ε']; rw [div_lt_div_iff₀ hd_pos (by norm_num)]; linarith
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := gramMinEig_eventually_sandwich_of_tendsto hσ htend hε'0 (by linarith)
  have hσ_pos_after : ∀ m > K₁, 0 < gramMinEig (MBar m) := fun m hm ↦
    lt_of_lt_of_le (mul_pos (by linarith) hσ) (hK₁ m hm).1
  have hβ_pos : ∀ t, 0 < β t := hrun.beta_pos hγ hε
  have hrun_step : ∀ t,
      IsMinOn (fun x' ↦ -⟪z t, (MBar (t + 1)).toEuclideanLin x'⟫_ℝ +
        (β t / 2) * ‖(MBar (t + 1)).toEuclideanLin x' - y (t + 1)‖ ^ 2 +
        (γ / 2) * ‖x' - x t‖ ^ 2 + ⟪gradient h (x t), x' - x t⟫_ℝ) Set.univ (x (t + 1)) ∧
      β (t + 1) = apoBounded (β t) (MBar (t + 1)) γ ε := by
    rw [isBoundedHessianISADRun_def] at hrun; exact fun t ↦ ⟨(hrun.2 t).2.2.1, (hrun.2 t).2.2.2.2⟩
  let winPred : ℕ → Prop := fun t ↦
    ((1 + 0.5 * ε) * (40 * γ ^ 2)) / (gramMinEig (MBar (t + 1)) * β t) <
      gramMinEig (MBar (t + 1)) * β t + γ ∧
    gramMinEig (MBar (t + 1)) * β t + γ <
      ((1 + 2 * ε) * (40 * γ ^ 2)) / (gramMinEig (MBar (t + 1)) * β t)
  have hkeep : ∀ t ≥ K₁, winPred t → β (t + 1) = β t := fun t ht hwt ↦ by
    have hstep := (hrun_step t).2; have hs0 := (hσ_pos_after (t + 1) (by omega)).ne'
    dsimp only [winPred] at hwt; simpa only [apoBounded_def, hs0, ↓reduceIte, hwt, and_self]
      using hstep
  have hex_stable : ∃ K_s ≥ K₁, (∀ k > K_s, β k = β K_s) ∧ ∀ k > K_s, winPred k := by
    by_cases hall : ∀ t ≥ K₁, winPred t
    · have hind : ∀ j : ℕ, β (K₁ + j) = β K₁ := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih => rw [← Nat.add_assoc, hkeep _ (by omega) (hall _ (by omega)), ih]
      refine ⟨K₁, le_rfl, fun k hk ↦ ?_, fun k hk ↦ hall k hk.le⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk.le
      exact hind j
    · push Not at hall; obtain ⟨t₀, ht₀_ge, hnot_win⟩ := hall
      have ht₀_gt : K₁ < t₀ + 1 := by omega
      have hs_t₀ : 0 < gramMinEig (MBar (t₀ + 1)) := hσ_pos_after (t₀ + 1) ht₀_gt
      have hβ_t₀ : β (t₀ + 1) =
          (-γ + Real.sqrt (γ ^ 2 + (1 + ε) * 160 * γ ^ 2)) / (2 * gramMinEig (MBar (t₀ + 1))) := by
        have hstep := (hrun_step t₀).2
        have hw' : ¬ (((1 + 0.5 * ε) * (40 * γ ^ 2)) / (gramMinEig (MBar (t₀ + 1)) * β t₀) <
            gramMinEig (MBar (t₀ + 1)) * β t₀ + γ ∧
          gramMinEig (MBar (t₀ + 1)) * β t₀ + γ <
            ((1 + 2 * ε) * (40 * γ ^ 2)) / (gramMinEig (MBar (t₀ + 1)) * β t₀)) := hnot_win
        simpa only [apoBounded_def, hs_t₀.ne', hw', ↓reduceIte] using hstep
      have hreset : gramMinEig (MBar (t₀ + 1)) * β (t₀ + 1) + γ =
          ((1 + ε) * (40 * γ ^ 2)) / (gramMinEig (MBar (t₀ + 1)) * β (t₀ + 1)) := by
        rw [hβ_t₀]; exact apoBounded_reset_eq hs_t₀ hγ hε
      have hind : ∀ j : ℕ, β (t₀ + 1 + j) = β (t₀ + 1) ∧ winPred (t₀ + 1 + j) := fun j ↦ by
        induction j with
        | zero => exact ⟨by simp, apoBounded_window_of_reset hσ hγ hε (hβ_pos (t₀ + 1))
            (hK₁ _ ht₀_gt).1 (hK₁ _ ht₀_gt).2.1 (hK₁ _ (by omega)).1 (hK₁ _ (by omega)).2.1 hreset⟩
        | succ j ih =>
          have hβeq : β (t₀ + 1 + (j + 1)) = β (t₀ + 1) := by
            rw [← Nat.add_assoc, hkeep _ (by omega) ih.2, ih.1]
          refine ⟨hβeq, ?_⟩; dsimp only [winPred]; rw [hβeq]
          exact apoBounded_window_of_reset hσ hγ hε (hβ_pos (t₀ + 1)) (hK₁ _ ht₀_gt).1
            (hK₁ _ ht₀_gt).2.1 (hK₁ _ (by omega)).1 (hK₁ _ (by omega)).2.1 hreset
      refine ⟨t₀ + 1, by omega, fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;>
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk.le
      · exact (hind j).1
      · exact (hind j).2
  obtain ⟨K_s, hKs_ge, hKs_stab, hKs_win⟩ := hex_stable
  let β_star := β K_s; have hβ_star_pos : 0 < β_star := hβ_pos K_s
  let ρ : ℝ := ((1 + 0.5 * ε) * (40 * γ ^ 2)) / ((1 + ε') * gramMinEig A * β_star)
  rw [isAdaptivePenaltySeq_iff]
  refine ⟨K_s, lt_of_lt_of_le hK₁_pos hKs_ge, ρ, by dsimp [ρ]; positivity, hKs_stab, ?_, ?_⟩
  · intro k hk; have hβk : β k = β_star := hKs_stab k hk; have hk1_gt : K₁ < k + 1 := by omega
    have hρ_le : ρ ≤ γ + β k * gramMinEig (MBar (k + 1)) := by
      have hw := (hKs_win k hk).1; rw [hβk] at hw ⊢
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 + 0.5 * ε) * (40 * γ ^ 2))
        (mul_pos (hσ_pos_after (k + 1) hk1_gt) hβ_star_pos)
        (mul_le_mul_of_nonneg_right (hK₁ (k + 1) hk1_gt).2.1 hβ_star_pos.le)
      dsimp only [ρ]; linarith [mul_comm β_star (gramMinEig (MBar (k + 1)))]
    let gk := xSubproblemObj h (boundedHessianPhi γ h) (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k)
    have hh_diff : DifferentiableAt ℝ h (x k) := hh.differentiable (by norm_num) (x k)
    have hg_min : IsMinOn gk Set.univ (x (k + 1)) :=
      (isMinOn_xSubproblemObj_boundedHessianPhi_iff _ _ _ _ _ _ hh_diff).mpr (hrun_step k).1
    have hsc := strongConvexOn_xSubproblemObj_boundedHessianPhi (MBar (k + 1)) (y (k + 1)) (z k)
      (x k) hh_diff hγ.le (hβ_pos k).le
    have hgrad0 : gradient gk (x (k + 1)) = 0 :=
      (isMinOn_iff_gradient_eq_zero_of_convexOn (strongConvexOn_zero.mp (hsc.2.1.mono hγ.le))
        (hasGradientAt_self_xSubproblemObj γ _ _ _ _ _ hh_diff) (x (k + 1))).mp hg_min
    have hlo := (hsc.2.2.2.1 (x (k + 1)) (x k)).1
    rw [hgrad0, inner_zero_left, sub_zero, norm_sub_rev (x k) (x (k + 1))] at hlo
    change gk (x (k + 1)) - gk (x k) ≤ -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2
    linarith [mul_le_mul_of_nonneg_right (by linarith : ρ / 2 ≤
      (γ + β k * gramMinEig (MBar (k + 1))) / 2) (sq_nonneg ‖x (k + 1) - x k‖)]
  · intro k hk; rw [hKs_stab k hk]
    obtain ⟨hlip_φ, hlip_sum⟩ := empiricalLipschitz_boundedHessianPhi_le hh hbh x
    have hnn1 :=
      empiricalLipschitz_nonneg (fun u ↦ gradient h u + gradient (boundedHessianPhi γ h) u) x
    have hnn2 := empiricalLipschitz_nonneg (gradient (boundedHessianPhi γ h)) x
    have hsum_sq :
        empiricalLipschitz (fun u ↦ gradient h u + gradient (boundedHessianPhi γ h) u) x ^ 2 +
          empiricalLipschitz (gradient (boundedHessianPhi γ h)) x ^ 2 ≤ 5 * γ ^ 2 := by nlinarith
    have h1 := (mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 8 / (β_star * gramMinEig A)))
      |>.trans_eq (by ring : _ = (40 * γ ^ 2) / (gramMinEig A * β_star))
    have hfactor : 1 < (1 + 0.5 * ε) / (1 + ε') := by
      rw [one_lt_div (by linarith)]
      have : ε' < 0.5 * ε := by dsimp [ε']; rw [div_lt_iff₀ hd_pos]; nlinarith
      linarith
    have hρ_eq : ρ = ((1 + 0.5 * ε) / (1 + ε')) * ((40 * γ ^ 2) / (gramMinEig A * β_star)) := by
      have h1pe : 1 + ε' ≠ 0 := by linarith
      dsimp [ρ]; field_simp [h1pe, hσ.ne', hβ_star_pos.ne']
    exact h1.trans_lt (hρ_eq ▸ lt_mul_of_one_lt_left (by positivity) hfactor)

/-- Almost-sure stochastic wrapper for `IsAdaptivePenaltySeq` under `HasFullRankExpectation`. -/
theorem boundedHessianISAD_isAdaptivePenaltySeq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {h : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {γ ε : ℝ} {M : Ω → Matrix (Fin n) (Fin n) ℝ} {MBar : Ω → ℕ → Matrix (Fin n) (Fin n) ℝ}
    {β : Ω → ℕ → ℝ} {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h)
    (hbh : HasBoundedHessian γ h) (hγ : 0 < γ) (hε : 0 < ε) (hrank : HasFullRankExpectation μ M)
    (htend : ∀ᵐ ω ∂μ, Filter.Tendsto (fun t ↦ MBar ω t) Filter.atTop (nhds (expectedMatrix μ M)))
    (hrun : ∀ᵐ ω ∂μ, IsBoundedHessianISADRun h P γ ε (MBar ω) (β ω) (x ω) (y ω) (z ω)) :
    ∀ᵐ ω ∂μ, IsAdaptivePenaltySeq h (boundedHessianPhi γ h) (gramMinEig (expectedMatrix μ M))
      (MBar ω) (β ω) (x ω) (y ω) (z ω) := by
  rw [hasFullRankExpectation_iff] at hrank
  filter_upwards [htend, hrun] with ω hω_tend hω_run
  exact boundedHessianISAD_isAdaptivePenaltySeq_of_tendsto hh hbh hγ hε hrank hω_tend hω_run

/-! ### 6. Bounded-Hessian Examples: Quadratic Functions and Binary Logistic Regression -/

/-- Quadratic objective $h(x) = \langle x, Q x \rangle + \langle b, x \rangle + c$. -/
def quadraticObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ + c
theorem quadraticObj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticObj Q b c x = ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ + c := by rfl
@[simp, grind =] theorem quadraticObj_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticObj Q b c x = ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ + c := by rfl

/-- Exact Hessian $\nabla^2 (x^T Q x + b^T x + c) = Q + Q^T$. -/
theorem hessianMatrix_quadraticObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (quadraticObj Q b c) x = Q + Qᵀ := by
  let LS := Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + Qᵀ); let D := (toDualCLM n).comp LS
  have hfderiv : fderiv ℝ (quadraticObj Q b c) = fun y ↦ D y + toDualCLM n b := by
    ext y v; rw [funext (quadraticObj_def Q b c), (hasFDerivAt_quadForm Q b c y).fderiv]
    simp only [D, add_apply, ContinuousLinearMap.comp_apply, toDualCLM,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    change ⟪(Q + Qᵀ).toEuclideanLin y + b, v⟫_ℝ = ⟪(Q + Qᵀ).toEuclideanLin y, v⟫_ℝ + ⟪b, v⟫_ℝ
    rw [inner_add_left]
  have hfderiv2 : fderiv ℝ (fderiv ℝ (quadraticObj Q b c)) x = D := by
    rw [hfderiv]; exact (D.hasFDerivAt.add_const (toDualCLM n b)).fderiv
  ext j k; rw [Optimization.hessianMatrix_apply, hfderiv2]
  change ⟪LS (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single k (1 : ℝ)⟫_ℝ = _
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]; simp [add_comm]

/-- Every quadratic objective $x^T Q x + b^T x + c$ satisfies `HasBoundedHessian ‖Q + Qᵀ‖`. -/
theorem hasBoundedHessian_quadraticObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) : HasBoundedHessian ‖Q + Qᵀ‖ (quadraticObj Q b c) := by
  rw [hasBoundedHessian_iff]; intro x; rw [hessianMatrix_quadraticObj]; let S := Q + Qᵀ
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp [S]; rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hquad_abs : ∀ w : EuclideanSpace ℝ (Fin n), |⟪w, S.toEuclideanLin w⟫_ℝ| ≤ ‖S‖ * ‖w‖ ^ 2 :=
    fun w ↦ by
      rw [← Real.norm_eq_abs]; exact (norm_inner_le_norm w _).trans
        ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le S w)
          (norm_nonneg w)).trans_eq (by ring))
  refine ⟨posSemidef_of_inner_nonneg (hS.add (isHermitian_smul_real ‖S‖ Matrix.isHermitian_one))
      fun w ↦ ?_,
    posSemidef_of_inner_nonneg ((isHermitian_smul_real ‖S‖ Matrix.isHermitian_one).sub hS)
      fun w ↦ ?_⟩
  · have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin w = w :=
      WithLp.ofLp_injective 2 (one_mulVec w.ofLp)
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hone, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]; linarith [(abs_le.mp (hquad_abs w)).1]
  · rw [inner_smul_one_sub]; linarith [(abs_le.mp (hquad_abs w)).2]

/-- Quadratic objective $x^T Q x + b^T x + c$ is $C^2$ (`ContDiff ℝ 2`). -/
theorem contDiff_two_quadraticObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) : ContDiff ℝ 2 (quadraticObj Q b c) := by
  rw [funext (quadraticObj_def Q b c)]
  let LQ := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  exact ((contDiff_id.inner ℝ LQ.contDiff).add (innerSL ℝ b).contDiff).add contDiff_const

/-- For any nonempty closed convex set $C$ in a real Hilbert space $H$, the gradient of
$\frac{1}{2} d_C(x)^2$ is $x - \Pi_C(x)$ (`[B17]` Example 5.5). -/
theorem gradient_halfInfDistSq_of_isClosed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (z : H) :
    gradient (VariationalAnalysis.halfInfDistSq C) z = z - Metric.nearestPointProj C z :=
  (VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex
    hC_ne hC_closed hC_conv z).gradient

/-- Sharp `[B17]` Example 5.5 gradient Lipschitz property: for any nonempty closed convex set
$C$ in a real Hilbert space $H$, $\nabla (\frac{1}{2} d_C^2) = \mathrm{id} - \Pi_C$ is
$1$-Lipschitz. -/
theorem lipschitzWith_one_gradient_halfInfDistSq_of_isClosed_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (gradient (VariationalAnalysis.halfInfDistSq C)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm,
    gradient_halfInfDistSq_of_isClosed_convex hC_ne hC_closed hC_conv]
  set px := Metric.nearestPointProj C x
  set py := Metric.nearestPointProj C y
  have hcx := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    hC_ne hC_closed hC_conv x
  have hcy := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    hC_ne hC_closed hC_conv y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 := hcx.2 py hcy.1
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 := hcy.2 px hcx.1
  have hmono : 0 ≤ ⟪(x - px) - (y - py), px - py⟫_ℝ := by
    rw [inner_sub_left]
    rw [show py - px = -(px - py) by abel, inner_neg_right] at h1
    linarith
  have hsq : ‖(x - px) - (y - py)‖ ^ 2 ≤ ‖(x - px) - (y - py)‖ * ‖x - y‖ := by
    calc ‖(x - px) - (y - py)‖ ^ 2
        = ⟪(x - px) - (y - py), (x - y) - (px - py)⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, show (x - px) - (y - py) = (x - y) - (px - py) by abel]
      _ = ⟪(x - px) - (y - py), x - y⟫_ℝ - ⟪(x - px) - (y - py), px - py⟫_ℝ :=
          inner_sub_right _ _ _
      _ ≤ ⟪(x - px) - (y - py), x - y⟫_ℝ := by linarith
      _ ≤ ‖(x - px) - (y - py)‖ * ‖x - y‖ := real_inner_le_norm _ _
  by_cases h0 : ‖(x - px) - (y - py)‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖(x - px) - (y - py)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- For any nonempty closed convex set $C$ in a real Hilbert space $H$, $\frac{1}{2} d_C^2$ is
continuously differentiable (`ContDiff ℝ 1`, `[B17]` Example 5.5). -/
theorem contDiff_one_halfInfDistSq_of_isClosed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    ContDiff ℝ 1 (VariationalAnalysis.halfInfDistSq C) := by
  rw [contDiff_one_iff_fderiv]
  have hhas : ∀ z : H, HasFDerivAt (VariationalAnalysis.halfInfDistSq C)
      (innerSL ℝ (gradient (VariationalAnalysis.halfInfDistSq C) z)) z := fun z ↦ by
    rw [gradient_halfInfDistSq_of_isClosed_convex hC_ne hC_closed hC_conv z]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex hC_ne hC_closed hC_conv z)
  refine ⟨fun z ↦ (hhas z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (VariationalAnalysis.halfInfDistSq C) =
      fun z ↦ innerSL ℝ (gradient (VariationalAnalysis.halfInfDistSq C) z) from
    funext fun z ↦ (hhas z).fderiv]
  exact (innerSL ℝ : H →L[ℝ] StrongDual ℝ H).continuous.comp
    (lipschitzWith_one_gradient_halfInfDistSq_of_isClosed_convex hC_ne hC_closed hC_conv).continuous

/-- Binary logistic regression likelihood $L(\theta)$ for observations $\{(y_i, x_i)\}_{i=1}^m$. -/
def logisticLikelihood {m n : ℕ} (yObs : Fin m → ℝ) (xObs : Fin m → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin m, Real.sigmoid ⟪xObs i, θ⟫_ℝ ^ yObs i * (1 - Real.sigmoid ⟪xObs i, θ⟫_ℝ) ^ (1 - yObs i)
theorem logisticLikelihood_def {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    logisticLikelihood yObs xObs θ = ∏ i : Fin m,
      Real.sigmoid ⟪xObs i, θ⟫_ℝ ^ yObs i * (1 - Real.sigmoid ⟪xObs i, θ⟫_ℝ) ^ (1 - yObs i) := by
  rfl

/-- Strict positivity $L(\theta) > 0$ of `logisticLikelihood` for all real labels $y_i$. -/
theorem logisticLikelihood_pos {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    0 < logisticLikelihood yObs xObs θ := by
  rw [logisticLikelihood_def]
  exact Finset.prod_pos fun i _ ↦ mul_pos (Real.rpow_pos_of_pos (Real.sigmoid_pos _) _)
    (Real.rpow_pos_of_pos (sub_pos.mpr (Real.sigmoid_lt_one _)) _)

/-- Binary logistic regression negative log-likelihood $l(\theta)$. -/
def logisticNegLogLikelihood {m n : ℕ} (yObs : Fin m → ℝ) (xObs : Fin m → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin m, (yObs i * Real.log (Real.exp ⟪xObs i, θ⟫_ℝ / (1 + Real.exp ⟪xObs i, θ⟫_ℝ)) +
    (1 - yObs i) * Real.log (1 / (1 + Real.exp ⟪xObs i, θ⟫_ℝ)))
theorem logisticNegLogLikelihood_def {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    logisticNegLogLikelihood yObs xObs θ = -∑ i : Fin m,
      (yObs i * Real.log (Real.exp ⟪xObs i, θ⟫_ℝ / (1 + Real.exp ⟪xObs i, θ⟫_ℝ)) +
        (1 - yObs i) * Real.log (1 / (1 + Real.exp ⟪xObs i, θ⟫_ℝ))) := by rfl

private lemma sigmoid_eq_exp_div (η : ℝ) :
    Real.sigmoid η = Real.exp η / (1 + Real.exp η) ∧ 1 - Real.sigmoid η = 1 / (1 + Real.exp η) := by
  have hexp : Real.exp η ≠ 0 := (Real.exp_pos η).ne'
  have h1pe : 1 + Real.exp η ≠ 0 := by positivity
  rw [Real.sigmoid_def, Real.exp_neg]
  constructor <;> · field_simp; ring

/-- Exact negative log-likelihood identity $l(\theta) = -\ln L(\theta)$ for all real labels. -/
theorem logisticNegLogLikelihood_eq_neg_log_logisticLikelihood {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    logisticNegLogLikelihood yObs xObs θ = -Real.log (logisticLikelihood yObs xObs θ) := by
  rw [logisticNegLogLikelihood_def, logisticLikelihood_def,
    Real.log_prod fun i _ ↦ (mul_pos (Real.rpow_pos_of_pos (Real.sigmoid_pos _) _)
      (Real.rpow_pos_of_pos (sub_pos.mpr (Real.sigmoid_lt_one _)) _)).ne']
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs1 := Real.sigmoid_pos ⟪xObs i, θ⟫_ℝ
  have hs2 := sub_pos.mpr (Real.sigmoid_lt_one ⟪xObs i, θ⟫_ℝ)
  rw [Real.log_mul (Real.rpow_pos_of_pos hs1 _).ne' (Real.rpow_pos_of_pos hs2 _).ne',
    Real.log_rpow hs1, Real.log_rpow hs2, (sigmoid_eq_exp_div ⟪xObs i, θ⟫_ℝ).2,
    (sigmoid_eq_exp_div ⟪xObs i, θ⟫_ℝ).1]

/-- Negative log-likelihood of a single Bernoulli observation with logit $\eta$. -/
def bernoulliNLL (y η : ℝ) : ℝ :=
  -(y * Real.log (Real.sigmoid η) + (1 - y) * Real.log (1 - Real.sigmoid η))

/-- Identification of `logisticNegLogLikelihood` with empirical `bernoulliNLL`. -/
theorem logisticNegLogLikelihood_eq_sum_bernoulliNLL {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    logisticNegLogLikelihood yObs xObs θ =
      ∑ i : Fin m, bernoulliNLL (yObs i) ⟪xObs i, θ⟫_ℝ := by
  rw [logisticNegLogLikelihood_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bernoulliNLL, (sigmoid_eq_exp_div ⟪xObs i, θ⟫_ℝ).2, (sigmoid_eq_exp_div ⟪xObs i, θ⟫_ℝ).1]

private lemma logisticNegLogLikelihood_eq_sum_log_one_add_exp {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    logisticNegLogLikelihood yObs xObs θ =
      ∑ i : Fin m, (-yObs i * ⟪xObs i, θ⟫_ℝ + Real.log (1 + Real.exp ⟪xObs i, θ⟫_ℝ)) := by
  rw [logisticNegLogLikelihood_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1pe : (0 : ℝ) < 1 + Real.exp ⟪xObs i, θ⟫_ℝ := by positivity
  rw [Real.log_div (Real.exp_pos _).ne' h1pe.ne', Real.log_exp,
    Real.log_div one_ne_zero h1pe.ne', Real.log_one, zero_sub]
  ring

private lemma hasGradientAt_logisticNegLogLikelihood {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (logisticNegLogLikelihood yObs xObs)
      (∑ i : Fin m, (Real.sigmoid ⟪xObs i, θ⟫_ℝ - yObs i) • xObs i) θ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL,
    funext (logisticNegLogLikelihood_eq_sum_log_one_add_exp yObs xObs)]
  have hterm : ∀ i : Fin m,
      HasFDerivAt (fun v ↦ -yObs i * ⟪xObs i, v⟫_ℝ + Real.log (1 + Real.exp ⟪xObs i, v⟫_ℝ))
        (innerSL ℝ ((Real.sigmoid ⟪xObs i, θ⟫_ℝ - yObs i) • xObs i)) θ := fun i ↦ by
    have h1 : HasFDerivAt (fun v ↦ -yObs i * ⟪xObs i, v⟫_ℝ)
        ((-yObs i) • innerSL ℝ (xObs i)) θ :=
      (innerSL ℝ (xObs i)).hasFDerivAt.const_mul (-yObs i)
    have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp ⟪xObs i, θ⟫_ℝ)
        ⟪xObs i, θ⟫_ℝ := by
      simpa using (Real.hasDerivAt_exp ⟪xObs i, θ⟫_ℝ).const_add 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
        (Real.exp ⟪xObs i, θ⟫_ℝ / (1 + Real.exp ⟪xObs i, θ⟫_ℝ)) ⟪xObs i, θ⟫_ℝ :=
      hexp.log (by positivity)
    have h2 : HasFDerivAt (fun v ↦ Real.log (1 + Real.exp ⟪xObs i, v⟫_ℝ))
        (Real.sigmoid ⟪xObs i, θ⟫_ℝ • innerSL ℝ (xObs i)) θ := by
      rw [(sigmoid_eq_exp_div ⟪xObs i, θ⟫_ℝ).1]
      exact hlog.comp_hasFDerivAt θ (innerSL ℝ (xObs i)).hasFDerivAt
    refine (h1.add h2).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    ring
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv ?_
  ext w
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, sum_inner]

private lemma gradient_logisticNegLogLikelihood {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    gradient (logisticNegLogLikelihood yObs xObs) θ =
      ∑ i : Fin m, (Real.sigmoid ⟪xObs i, θ⟫_ℝ - yObs i) • xObs i :=
  (hasGradientAt_logisticNegLogLikelihood yObs xObs θ).gradient

/-- Feature Gram matrix $\sum_{i=1}^m x_i x_i^T$ of logistic regression observations. -/
def logisticFeatureGram {m n : ℕ} (xObs : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin m, Matrix.vecMulVec (xObs i).ofLp (xObs i).ofLp
theorem logisticFeatureGram_def {m n : ℕ} (xObs : Fin m → EuclideanSpace ℝ (Fin n)) :
    logisticFeatureGram xObs = ∑ i : Fin m, Matrix.vecMulVec (xObs i).ofLp (xObs i).ofLp := by rfl

private lemma sum_smul_vecMulVec_quad {m n : ℕ} (c : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin m, c i • Matrix.vecMulVec (xObs i).ofLp (xObs i).ofLp).IsHermitian ∧
      ∀ v : Fin n → ℝ,
        v ⬝ᵥ ((∑ i : Fin m, c i • Matrix.vecMulVec (xObs i).ofLp (xObs i).ofLp) *ᵥ v) =
          ∑ i : Fin m, c i * (v ⬝ᵥ (xObs i).ofLp) ^ 2 := by
  refine ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ext j k; simp [Matrix.vecMulVec_apply, mul_comm],
    fun v ↦ ?_⟩
  have hsum : ∀ F : Fin m → Matrix (Fin n) (Fin n) ℝ,
      (∑ i : Fin m, F i) *ᵥ v = ∑ i : Fin m, F i *ᵥ v := fun F ↦ by
    ext j; simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  rw [hsum, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
  simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Symmetry (`IsHermitian`) of `logisticFeatureGram`. -/
theorem isHermitian_logisticFeatureGram {m n : ℕ} (xObs : Fin m → EuclideanSpace ℝ (Fin n)) :
    (logisticFeatureGram xObs).IsHermitian := by
  simpa [logisticFeatureGram_def] using (sum_smul_vecMulVec_quad (fun _ ↦ (1 : ℝ)) xObs).1

/-- Exact Hessian formula $\nabla^2 l(\theta) = \sum_{i=1}^m \sigma(\langle x_i, \theta\rangle)
(1 - \sigma(\langle x_i, \theta\rangle)) x_i x_i^T$ in `vecMulVec` and column-product form. -/
theorem hessianMatrix_logisticNegLogLikelihood {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (logisticNegLogLikelihood yObs xObs) θ =
        ∑ i : Fin m, (Real.sigmoid ⟪xObs i, θ⟫_ℝ * (1 - Real.sigmoid ⟪xObs i, θ⟫_ℝ)) •
          Matrix.vecMulVec (xObs i).ofLp (xObs i).ofLp ∧
      Optimization.hessianMatrix (logisticNegLogLikelihood yObs xObs) θ =
        ∑ i : Fin m, (Real.sigmoid ⟪xObs i, θ⟫_ℝ * (1 - Real.sigmoid ⟪xObs i, θ⟫_ℝ)) •
          (Matrix.replicateCol (Fin 1) (xObs i).ofLp *
            (Matrix.replicateCol (Fin 1) (xObs i).ofLp)ᵀ) := by
  have hvec : Optimization.hessianMatrix (logisticNegLogLikelihood yObs xObs) θ =
      ∑ i : Fin m, (Real.sigmoid ⟪xObs i, θ⟫_ℝ * (1 - Real.sigmoid ⟪xObs i, θ⟫_ℝ)) •
        Matrix.vecMulVec (xObs i).ofLp (xObs i).ofLp := by
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ ∑ i : Fin m, (Real.sigmoid ⟪xObs i, v⟫_ℝ - yObs i) • xObs i
    have hl_fderiv : fderiv ℝ (logisticNegLogLikelihood yObs xObs) = fun v ↦ toDualCLM n (g v) := by
      ext v w
      have hgrad := hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_logisticNegLogLikelihood yObs xObs v)
      rw [hgrad.fderiv]; rfl
    have hg_fderiv : HasFDerivAt g
        (∑ i : Fin m, ((Real.sigmoid ⟪xObs i, θ⟫_ℝ * (1 - Real.sigmoid ⟪xObs i, θ⟫_ℝ)) •
          innerSL ℝ (xObs i)).smulRight (xObs i)) θ :=
      HasFDerivAt.fun_sum fun i _ ↦
        (((Real.hasDerivAt_sigmoid ⟪xObs i, θ⟫_ℝ).sub_const (yObs i)).comp_hasFDerivAt θ
          (innerSL ℝ (xObs i)).hasFDerivAt).smul_const (xObs i)
    have hl_diff2 : DifferentiableAt ℝ (fderiv ℝ (logisticNegLogLikelihood yObs xObs)) θ := by
      rw [hl_fderiv]; exact (toDualCLM n).differentiableAt.comp θ hg_fderiv.differentiableAt
    ext j k
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hl_diff2 j k,
      funext (gradient_logisticNegLogLikelihood yObs xObs), hg_fderiv.fderiv,
      show ∀ u : EuclideanSpace ℝ (Fin n), u.ofLp k = ⟪EuclideanSpace.single k (1 : ℝ), u⟫_ℝ from
        fun u ↦ by simp [EuclideanSpace.inner_single_left]]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, inner_sum, inner_smul_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left, one_mul,
      RCLike.conj_to_real, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcol : ∀ v : Fin n → ℝ,
      Matrix.replicateCol (Fin 1) v * (Matrix.replicateCol (Fin 1) v)ᵀ = Matrix.vecMulVec v v :=
    fun v ↦ by ext j k; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  exact ⟨hvec, by simp_rw [hcol, hvec]⟩

/-- Positive-semidefinite Hessian sandwich
$0 \preceq \nabla^2 l(\theta) \preceq 0.25\,\lambda_{\max}\left(\sum_{i=1}^m x_i x_i^T\right) I$. -/
theorem posSemidef_hessianMatrix_logisticNegLogLikelihood {m n : ℕ} [NeZero n] (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin n)) :
    (Optimization.hessianMatrix (logisticNegLogLikelihood yObs xObs) θ).PosSemidef ∧
      ((0.25 * (isHermitian_logisticFeatureGram xObs).maxEigenvalue) •
          (1 : Matrix (Fin n) (Fin n) ℝ) -
        Optimization.hessianMatrix (logisticNegLogLikelihood yObs xObs) θ).PosSemidef := by
  let w : Fin m → ℝ := fun i ↦ Real.sigmoid ⟪xObs i, θ⟫_ℝ * (1 - Real.sigmoid ⟪xObs i, θ⟫_ℝ)
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦
    mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _))
  have hw_up : ∀ i, w i ≤ 0.25 := fun i ↦ by
    dsimp [w]; nlinarith [sq_nonneg (Real.sigmoid ⟪xObs i, θ⟫_ℝ - 0.5)]
  have hH_eq := (hessianMatrix_logisticNegLogLikelihood yObs xObs θ).1
  obtain ⟨hH_herm, hH_quad⟩ := sum_smul_vecMulVec_quad w xObs
  rw [← hH_eq] at hH_herm hH_quad
  have hS_quad : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (logisticFeatureGram xObs *ᵥ v) = ∑ i : Fin m, (v ⬝ᵥ (xObs i).ofLp) ^ 2 := fun v ↦ by
    simpa [logisticFeatureGram_def] using (sum_smul_vecMulVec_quad (fun _ ↦ (1 : ℝ)) xObs).2 v
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH_herm, fun v ↦ ?_⟩,
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_smul_real _ Matrix.isHermitian_one).sub hH_herm, fun v ↦ ?_⟩⟩
  · rw [star_trivial, hH_quad]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (sq_nonneg _)
  · have hsum_le : ∑ i : Fin m, w i * (v ⬝ᵥ (xObs i).ofLp) ^ 2 ≤
        0.25 * (v ⬝ᵥ (logisticFeatureGram xObs *ᵥ v)) := by
      rw [hS_quad, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_up i) (sq_nonneg _)
    have heig_le := (isHermitian_logisticFeatureGram xObs).dotProduct_le_maxEigenvalue_mul v
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hH_quad]; linarith

/-- Binary logistic regression satisfies `HasBoundedHessian` with constant
$0.25\,\lambda_{\max}\left(\sum_{i=1}^m x_i x_i^T\right)$. -/
theorem hasBoundedHessian_logisticNegLogLikelihood {m n : ℕ} [NeZero n] (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) :
    HasBoundedHessian (0.25 * (isHermitian_logisticFeatureGram xObs).maxEigenvalue)
      (logisticNegLogLikelihood yObs xObs) := by
  rw [hasBoundedHessian_iff]; intro θ
  obtain ⟨hpsd, hup⟩ := posSemidef_hessianMatrix_logisticNegLogLikelihood yObs xObs θ
  have hS_psd : (logisticFeatureGram xObs).PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_logisticFeatureGram xObs, fun v ↦ by
      have hv := (sum_smul_vecMulVec_quad (fun _ ↦ (1 : ℝ)) xObs).2 v
      simp only [one_smul, one_mul, ← logisticFeatureGram_def] at hv
      rw [star_trivial, hv]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hmax_nn := (norm_nonneg _).trans_eq hS_psd.l2_opNorm_eq_maxEigenvalue
  exact ⟨hpsd.add
    ((Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef).posSemidef.smul (by positivity)),
    hup⟩

/-- Binary logistic regression negative log-likelihood is $C^2$ (`ContDiff ℝ 2`). -/
theorem contDiff_two_logisticNegLogLikelihood {m n : ℕ} (yObs : Fin m → ℝ)
    (xObs : Fin m → EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (logisticNegLogLikelihood yObs xObs) := by
  rw [funext (logisticNegLogLikelihood_eq_sum_log_one_add_exp yObs xObs)]
  refine ContDiff.sum fun i _ ↦ (contDiff_const.mul (innerSL ℝ (xObs i)).contDiff).add ?_
  exact (contDiff_const.add (innerSL ℝ (xObs i)).contDiff.exp).log fun θ ↦ by positivity

end Papers.arxiv_2305_01055
