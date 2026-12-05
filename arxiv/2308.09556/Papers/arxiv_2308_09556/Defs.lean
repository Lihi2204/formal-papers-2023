module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, "A Principle for Global
   Optimization with Gradients", arXiv:2308.09556 (v1), https://arxiv.org/abs/2308.09556.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Core Definitions for Non-Local Gradient-Based Global Optimization

Core mathematical objects, operators, and problem formulations for Nils Müller,
*A Principle for Global Optimization with Gradients* (`arXiv:2308.09556v1`).

## Main declarations

* `Papers.arxiv_2308_09556.quadApprox`: the quadratic model
  $q_{A,b}(x) = \langle x, (A + A^\top) x \rangle + \langle b, x \rangle$, together with
  bridges to `Optimization.quadraticModel` and `Optimization.qpObj` and its gradient formula.
* `Papers.arxiv_2308_09556.IsQuadraticFun`: general real quadratic functions on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2308_09556.sampleGradMatrix`, `samplePointMatrix`, `colMean`,
  `replicateColMat`, `approxLeastSquaresObj`, `IsBestQuadApprox`, `IsNscSystem`,
  `IsLyapunovStepSystem`: empirical gradient-matching quantities and Lyapunov-type conditions.
* `Papers.arxiv_2308_09556.scaledMeasure`, `quadGradResidual`, `argminSet`,
  `GlivenkoCantelliAssump`: scaled sampling measures and population residual objectives.
* `Papers.arxiv_2308_09556.sigmaNorm`, `rastriginDisturbance`, `colsToMatrix`,
  `rastriginMinSep`: Rastrigin-type oscillatory disturbance model and covariance-weighted metric.
* `Papers.arxiv_2308_09556.vecAngle`, `exp1Objective`, `levyFun`, `salomonFun`, `rcigarFun`,
  `siamFun`, `exp2Linesearch`, `exp2Scaling`, `exp3Scaling`: Section 3 benchmark objectives and
  algorithm rules.

## Source correspondence

* `main.tex`:
  * Algorithm 1 (`main.tex:75-108`): `quadApprox`, `approxLeastSquaresObj`,
    `unscaledApproxLeastSquaresObj`, `IsBestQuadApprox`.
  * Theorem 2.1 (`main.tex:130-150`): `sampleGradMatrix`, `samplePointMatrix`, `colMean`,
    `replicateColMat`, `IsNscSystem`.
  * Corollary 2.1 (`main.tex:213-224`): `IsPosQuadratic`, `IsLyapunovStepSystem`.
  * Assumption 2.1 (`main.tex:267-273`): `scaledMeasure`, `quadGradResidual`,
    `GlivenkoCantelliAssump`.
  * Theorem 2.2 (`main.tex:275-292`): `IsQuadraticFun`, `argminSet`.
  * Theorem 2.3 (`main.tex:370-387`): `sigmaNorm`, `rastriginDisturbance`, `colsToMatrix`,
    `rastriginMinSep`.
  * Sections 3.1–3.3 (`main.tex:478-727`): `vecAngle`,
    `exp1Objective`, `levyFun`, `salomonFun`, `rcigarFun`, `siamFun`, `exp2Linesearch`,
    `exp2Scaling`, `exp3Scaling`.

## Formalization notes

Algorithm 1 line 3 (`main.tex:96`) omits the scaling factor $\sigma_t$ in
$\nabla q_{A,b}(z_j)$, whereas Theorem 2.1 defines $Z_{\cdot,j} := 2\sigma_t z_j$
and its proof (`main.tex:154`) evaluates $\nabla q_{A,b}(\sigma_t z_j)$. Both
`approxLeastSquaresObj` (the scaled objective) and `unscaledApproxLeastSquaresObj` (the
literal unscaled objective) are defined here so both can be studied rigorously.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2308_09556

/-! ### 1. Quadratic Approximants and Gradient Calculus -/

section QuadraticApprox

variable {n : ℕ}

/-- The non-local quadratic model $q_{A,b}(x) = \langle x, (A + A^\top) x \rangle + \langle b, x
\rangle$ from Algorithm 1. -/
noncomputable def quadApprox (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) x⟫_ℝ + ⟪b, x⟫_ℝ

lemma quadApprox_def (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    quadApprox A b x = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) x⟫_ℝ + ⟪b, x⟫_ℝ := rfl

@[simp, grind =]
lemma quadApprox_zero (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    quadApprox A b 0 = 0 := by
  simp [quadApprox_def]

/-- Bridge between `quadApprox A b` and `Optimization.quadraticModel` with curvature operator
`(2 : ℝ) • toEuclideanCLM (A + Aᵀ)`. -/
theorem quadApprox_eq_quadraticModel (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    quadApprox A b x =
      Optimization.quadraticModel 0 b ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ)) 0 x := by
  rw [quadApprox_def, Optimization.quadraticModel_def, sub_zero, zero_add,
    FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
  ring

/-- Bridge between `quadApprox A b` and `Optimization.qpObj` with Hessian `(2 : ℝ) • (A + Aᵀ)`. -/
theorem quadApprox_eq_qpObj (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    quadApprox A b x = Optimization.qpObj ((2 : ℝ) • (A + Aᵀ)) b.ofLp x.ofLp := by
  rw [quadApprox_def, Optimization.qpObj_def, Matrix.inner_toEuclideanCLM,
    PiLp.inner_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : b.ofLp ⬝ᵥ x.ofLp = ∑ i : Fin n, ⟪b i, x i⟫_ℝ := by
    simp only [dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hdot]
  ring

private lemma isSymm_add_transpose (A : Matrix (Fin n) (Fin n) ℝ) : (A + Aᵀ).IsSymm := by
  ext i j; simp [add_comm]

private lemma isSelfAdjoint_toEuclideanCLM_add_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    (((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro u v
  change ⟪(2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) u, v⟫_ℝ =
    ⟪u, (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) v⟫_ℝ
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  congr 1
  rw [real_inner_comm v, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  calc
    v.ofLp ⬝ᵥ ((A + Aᵀ) *ᵥ u.ofLp)
        = (v.ofLp ᵥ* (A + Aᵀ)) ⬝ᵥ u.ofLp := dotProduct_mulVec v.ofLp (A + Aᵀ) u.ofLp
    _ = ((A + Aᵀ)ᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by rw [← Matrix.mulVec_transpose]
    _ = ((A + Aᵀ) *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by rw [(isSymm_add_transpose A).eq]
    _ = u.ofLp ⬝ᵥ ((A + Aᵀ) *ᵥ v.ofLp) := dotProduct_comm _ _

/-- Exact Fréchet gradient of `quadApprox A b` at `x`:
$\nabla q_{A,b}(x) = 2(A + A^\top)x + b$. -/
theorem hasGradientAt_quadApprox (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadApprox A b)
      ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) x + b) x := by
  have hfn : quadApprox A b =
      Optimization.quadraticModel 0 b
        ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ)) 0 :=
    funext (quadApprox_eq_quadraticModel A b)
  have hg := Optimization.hasGradientAt_quadraticModel 0 b
    (isSelfAdjoint_toEuclideanCLM_add_transpose A) 0 x
  rw [sub_zero, FunLike.coe_smul, Pi.smul_apply, add_comm b] at hg
  rwa [hfn]

/-- Closed-form gradient $\nabla q_{A,b}(x) = 2(A + A^\top)x + b$. -/
@[simp, grind =]
theorem gradient_quadApprox (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadApprox A b) x = (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) x + b :=
  (hasGradientAt_quadApprox A b x).gradient

/-- Continuity of `quadApprox A b`. -/
@[fun_prop]
theorem continuous_quadApprox (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Continuous (quadApprox A b) := by
  have h : quadApprox A b = fun x ↦
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) x⟫_ℝ + ⟪b, x⟫_ℝ := rfl
  rw [h]
  fun_prop

end QuadraticApprox

/-! ### 2. General Quadratic Functions -/

section QuadraticFun

variable {n : ℕ}

/-- A function $q : \mathbb{R}^n \to \mathbb{R}$ is quadratic if
$q(x) = \langle x, A x \rangle + \langle b, x \rangle + c$ for some matrix $A$, vector $b$,
and scalar $c$. -/
def IsQuadraticFun (q : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
    ∀ x, q x = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ + ⟪b, x⟫_ℝ + c

lemma isQuadraticFun_def (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsQuadraticFun q =
      (∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        ∀ x, q x = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ + ⟪b, x⟫_ℝ + c) := rfl

lemma isQuadraticFun_iff (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsQuadraticFun q ↔
      ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        ∀ x, q x = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ + ⟪b, x⟫_ℝ + c := Iff.rfl

/-- Every `quadApprox A b` is a quadratic function. -/
theorem quadApprox_isQuadraticFun (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    IsQuadraticFun (quadApprox A b) :=
  ⟨A + Aᵀ, b, 0, fun x ↦ by simp [quadApprox_def]⟩

/-- The difference of two quadratic functions is quadratic. -/
theorem isQuadraticFun_sub {q₁ q₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq₁ : IsQuadraticFun q₁) (hq₂ : IsQuadraticFun q₂) :
    IsQuadraticFun (q₁ - q₂) := by
  rcases hq₁ with ⟨A₁, b₁, c₁, h₁⟩
  rcases hq₂ with ⟨A₂, b₂, c₂, h₂⟩
  refine ⟨A₁ - A₂, b₁ - b₂, c₁ - c₂, fun x ↦ ?_⟩
  simp only [Pi.sub_apply, h₁ x, h₂ x, map_sub, FunLike.coe_sub,
    inner_sub_right, inner_sub_left]
  ring

/-- Every quadratic function is differentiable everywhere, with affine gradient
$\nabla q(x) = (A + A^\top)x + b$. -/
theorem exists_affine_hasGradientAt_of_isQuadraticFun {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : IsQuadraticFun q) :
    ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (w : EuclideanSpace ℝ (Fin n)),
      (∀ x, HasGradientAt q (L x + w) x) ∧ Differentiable ℝ q := by
  rcases hq with ⟨A, b, c, h⟩
  let A' : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • A
  have hsym_id : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (A' + A'ᵀ) x⟫_ℝ =
        ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ := by
    intro x
    rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, Matrix.transpose_smul, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have htr : x.ofLp ⬝ᵥ (Aᵀ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
      calc
        x.ofLp ⬝ᵥ (Aᵀ *ᵥ x.ofLp)
            = (x.ofLp ᵥ* Aᵀ) ⬝ᵥ x.ofLp := dotProduct_mulVec _ _ _
        _ = (A *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := dotProduct_comm _ _
    rw [htr]
    ring
  have hfun : q = fun x ↦ quadApprox A' b x + c := by
    ext x; rw [h x, quadApprox_def, hsym_id x]
  refine ⟨(2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (A' + A'ᵀ), b, ?_, ?_⟩
  · intro x
    rw [hfun]
    have hg := hasGradientAt_quadApprox A' b x
    have hfd := hg.hasFDerivAt.add_const c
    simpa [hasGradientAt_iff_hasFDerivAt] using hfd
  · intro x
    rw [hfun]
    exact (hasGradientAt_quadApprox A' b x).differentiableAt.add_const c

/-- Every quadratic function is differentiable everywhere. -/
theorem differentiable_of_isQuadraticFun {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : IsQuadraticFun q) : Differentiable ℝ q :=
  (exists_affine_hasGradientAt_of_isQuadraticFun hq).choose_spec.choose_spec.2

/-- The gradient of any quadratic function is affine: $\nabla q(x) = L x + \nabla q(0)$. -/
theorem gradient_isAffine_of_isQuadraticFun {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : IsQuadraticFun q) :
    ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ x, gradient q x = L x + gradient q 0 := by
  obtain ⟨L, w, hg, _⟩ := exists_affine_hasGradientAt_of_isQuadraticFun hq
  refine ⟨L, fun x ↦ ?_⟩
  have h0 : gradient q 0 = w := by simpa using (hg 0).gradient
  rw [h0, (hg x).gradient]

end QuadraticFun

/-! ### 3. Empirical Sample Matrices and Non-Local Least-Squares Objective -/

section EmpiricalLeastSquares

variable {n k : ℕ}

/-- Gradient sample matrix $G \in \mathbb{R}^{n \times k}$ with $j$-th column
$\nabla f(x + \sigma z_j)$ (Theorem 2.1). -/
noncomputable def sampleGradMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin k) ℝ :=
  fun i j ↦ gradient f (x + σ • z j) i

lemma sampleGradMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n)) :
    sampleGradMatrix f x σ z = fun i j ↦ gradient f (x + σ • z j) i := rfl

@[simp, grind =]
lemma sampleGradMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin k) :
    sampleGradMatrix f x σ z i j = gradient f (x + σ • z j) i := rfl

/-- Scaled sample matrix $Z \in \mathbb{R}^{n \times k}$ with $j$-th column $2\sigma z_j$
(Theorem 2.1). -/
def samplePointMatrix (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin k) ℝ :=
  fun i j ↦ 2 * σ * z j i

lemma samplePointMatrix_def (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n)) :
    samplePointMatrix σ z = fun i j ↦ 2 * σ * z j i := rfl

@[simp, grind =]
lemma samplePointMatrix_apply (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin k) :
    samplePointMatrix σ z i j = 2 * σ * z j i := rfl

/-- Unscaled sample matrix $Z^{\mathrm{unscaled}} \in \mathbb{R}^{n \times k}$ with $j$-th column
$2 z_j$. -/
def unscaledPointMatrix (z : Fin k → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin k) ℝ :=
  fun i j ↦ 2 * z j i

lemma unscaledPointMatrix_def (z : Fin k → EuclideanSpace ℝ (Fin n)) :
    unscaledPointMatrix z = fun i j ↦ 2 * z j i := rfl

@[simp, grind =]
lemma unscaledPointMatrix_apply (z : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin k) :
    unscaledPointMatrix z i j = 2 * z j i := rfl

/-- Column mean $\frac{1}{k} \sum_{j=1}^k M_{\cdot, j}$ of an $n \times k$ matrix. -/
noncomputable def colMean (M : Matrix (Fin n) (Fin k) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (1 / (k : ℝ)) * ∑ j : Fin k, M i j

lemma colMean_def (M : Matrix (Fin n) (Fin k) ℝ) :
    colMean M = WithLp.toLp 2 fun i ↦ (1 / (k : ℝ)) * ∑ j : Fin k, M i j := rfl

@[simp, grind =]
lemma colMean_apply (M : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    colMean M i = (1 / (k : ℝ)) * ∑ j : Fin k, M i j := rfl

/-- Matrix whose every column equals `v`. -/
def replicateColMat (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin k) ℝ :=
  fun i _ ↦ v i

lemma replicateColMat_def (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    replicateColMat k v = fun i _ ↦ v i := rfl

@[simp, grind =]
lemma replicateColMat_apply (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin k) :
    replicateColMat k v i j = v i := rfl

/-- Scaled empirical gradient least-squares objective
$W(A, b) = \sum_{j=1}^k \|\nabla q_{A,b}(\sigma z_j) - \nabla f(x + \sigma z_j)\|^2$
from Theorem 2.1 (`main.tex:154`) and Assumption 2.1 (`main.tex:271`). -/
noncomputable def approxLeastSquaresObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin k, ‖gradient (quadApprox A b) (σ • z j) - gradient f (x + σ • z j)‖ ^ 2

lemma approxLeastSquaresObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    approxLeastSquaresObj f x σ z A b =
      ∑ j : Fin k, ‖gradient (quadApprox A b) (σ • z j) - gradient f (x + σ • z j)‖ ^ 2 := rfl

/-- Unscaled empirical gradient least-squares objective
$\sum_{j=1}^k \|\nabla q_{A,b}(z_j) - \nabla f(x + \sigma z_j)\|^2$ as literally printed in
Algorithm 1 line 3 (`main.tex:96`). -/
noncomputable def unscaledApproxLeastSquaresObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin k, ‖gradient (quadApprox A b) (z j) - gradient f (x + σ • z j)‖ ^ 2

lemma unscaledApproxLeastSquaresObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    unscaledApproxLeastSquaresObj f x σ z A b =
      ∑ j : Fin k, ‖gradient (quadApprox A b) (z j) - gradient f (x + σ • z j)‖ ^ 2 := rfl

/-- Predicate stating that `(A, b)` minimizes `approxLeastSquaresObj f x σ z` over all
$(A', b') \in \mathbb{R}^{n \times n} \times \mathbb{R}^n$. -/
def IsBestQuadApprox (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ A' b', approxLeastSquaresObj f x σ z A b ≤ approxLeastSquaresObj f x σ z A' b'

@[simp, grind =]
lemma isBestQuadApprox_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    IsBestQuadApprox f x σ z A b ↔
      ∀ A' b', approxLeastSquaresObj f x σ z A b ≤ approxLeastSquaresObj f x σ z A' b' :=
  Iff.rfl

/-- Predicate stating that `(A, b)` minimizes `unscaledApproxLeastSquaresObj f x σ z`. -/
def IsUnscaledBestQuadApprox (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ A' b', unscaledApproxLeastSquaresObj f x σ z A b ≤
    unscaledApproxLeastSquaresObj f x σ z A' b'

@[simp, grind =]
lemma isUnscaledBestQuadApprox_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (z : Fin k → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    IsUnscaledBestQuadApprox f x σ z A b ↔
      ∀ A' b', unscaledApproxLeastSquaresObj f x σ z A b ≤
        unscaledApproxLeastSquaresObj f x σ z A' b' :=
  Iff.rfl

/-- Necessary and sufficient matrix-vector system of Theorem 2.1 (`main.tex:135-138`)
for general sample matrix `Z` and gradient sample matrix `G`. -/
noncomputable def IsNscSystem (Z G : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) : Prop :=
  let zbar := colMean Z
  let gbar := colMean G
  let Zbar := replicateColMat k zbar
  let Gbar := replicateColMat k gbar
  (A + Aᵀ) * (Z - Zbar) * Zᵀ + Z * (Z - Zbar)ᵀ * (A + Aᵀ) =
      (G - Gbar) * Zᵀ + Z * (G - Gbar)ᵀ ∧
    b = gbar - Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) zbar

lemma isNscSystem_def (Z G : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    IsNscSystem Z G A b =
      ((A + Aᵀ) * (Z - replicateColMat k (colMean Z)) * Zᵀ +
          Z * (Z - replicateColMat k (colMean Z))ᵀ * (A + Aᵀ) =
        (G - replicateColMat k (colMean G)) * Zᵀ + Z * (G - replicateColMat k (colMean G))ᵀ ∧
        b = colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean Z)) := rfl

/-- Positive definiteness of a (possibly non-symmetric) square real matrix $M$:
$v^\top M v > 0$ for all $v \neq 0$. Equivalently, $(M + M^\top)$ is `Matrix.PosDef`. -/
def IsPosQuadratic (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)

@[simp, grind =]
lemma isPosQuadratic_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    IsPosQuadratic M ↔ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := Iff.rfl

/-- Every symmetric `Matrix.PosDef` matrix satisfies `IsPosQuadratic`. -/
theorem IsPosQuadratic.of_posDef {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    IsPosQuadratic M := fun _ hv ↦ by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv

/-- `IsPosQuadratic M` holds iff `M + Mᵀ` is `Matrix.PosDef`. -/
theorem isPosQuadratic_iff_add_transpose_posDef (M : Matrix (Fin n) (Fin n) ℝ) :
    IsPosQuadratic M ↔ (M + Mᵀ).PosDef := by
  have hsym : (M + Mᵀ).IsHermitian := by ext i j; simp [add_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨hsym, fun x hx ↦ ?_⟩, fun h x hx ↦ ?_⟩
  · have htr : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
      calc x ⬝ᵥ (Mᵀ *ᵥ x) = (x ᵥ* Mᵀ) ⬝ᵥ x := dotProduct_mulVec _ _ _
        _ = (M *ᵥ x) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = x ⬝ᵥ (M *ᵥ x) := dotProduct_comm _ _
    simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
    linarith [h x hx, htr]
  · have htr : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
      calc x ⬝ᵥ (Mᵀ *ᵥ x) = (x ᵥ* Mᵀ) ⬝ᵥ x := dotProduct_mulVec _ _ _
        _ = (M *ᵥ x) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = x ⬝ᵥ (M *ᵥ x) := dotProduct_comm _ _
    have hpos := h.2 hx
    simp only [star_trivial, Matrix.add_mulVec, dotProduct_add] at hpos
    linarith [htr]

/-- Lyapunov-type system from Corollary 2.1 (`main.tex:218-223`) for `Atilde` and
search direction `Δx`. -/
noncomputable def IsLyapunovStepSystem (Z G : Matrix (Fin n) (Fin k) ℝ)
    (Atilde : Matrix (Fin n) (Fin n) ℝ) (Δx : EuclideanSpace ℝ (Fin n)) : Prop :=
  let zbar := colMean Z
  let gbar := colMean G
  let Zbar := replicateColMat k zbar
  let Gbar := replicateColMat k gbar
  let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
  let b := gbar - Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) zbar
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Atilde + Atildeᵀ) Δx = -b ∧
    Atilde * ((Z - Zbar) * Zᵀ) + (Z * (Z - Zbar)ᵀ) * Atilde =
      (G - Gbar) * Zᵀ + Z * (G - Gbar)ᵀ

lemma isLyapunovStepSystem_def (Z G : Matrix (Fin n) (Fin k) ℝ)
    (Atilde : Matrix (Fin n) (Fin n) ℝ) (Δx : EuclideanSpace ℝ (Fin n)) :
    IsLyapunovStepSystem Z G Atilde Δx =
      (let A := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
      let b := colMean G - Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean Z)
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Atilde + Atildeᵀ) Δx = -b ∧
        Atilde * ((Z - replicateColMat k (colMean Z)) * Zᵀ) +
            (Z * (Z - replicateColMat k (colMean Z))ᵀ) * Atilde =
          (G - replicateColMat k (colMean G)) * Zᵀ +
            Z * (G - replicateColMat k (colMean G))ᵀ) := rfl

end EmpiricalLeastSquares

/-! ### 4. Scaled Probability Measures, Consistency, and Rastrigin Model -/

section ProbabilityAndRastrigin

variable {n m : ℕ}

/-- Pushforward measure $\Pr_\sigma := \Pr(\sigma^{-1} \cdot)$ obtained by scaling random vectors
by $\sigma$ (Assumption 2.1, Theorem 2.2). -/
noncomputable def scaledMeasure (σ : ℝ) (Pr : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  Pr.map (fun z : EuclideanSpace ℝ (Fin n) ↦ σ • z)

lemma scaledMeasure_def (σ : ℝ) (Pr : Measure (EuclideanSpace ℝ (Fin n))) :
    scaledMeasure σ Pr = Pr.map (fun z : EuclideanSpace ℝ (Fin n) ↦ σ • z) := rfl

lemma scaledMeasure_apply {σ : ℝ} {Pr : Measure (EuclideanSpace ℝ (Fin n))}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    scaledMeasure σ Pr s = Pr ((fun z : EuclideanSpace ℝ (Fin n) ↦ σ • z) ⁻¹' s) :=
  Measure.map_apply (measurable_const_smul σ) hs

instance instIsProbabilityMeasure_scaledMeasure (σ : ℝ)
    (Pr : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Pr] :
    IsProbabilityMeasure (scaledMeasure σ Pr) := by
  rw [scaledMeasure_def]
  infer_instance

/-- Population squared gradient residual
$\int_{\mathbb{R}^n} \|\nabla q(z) - \nabla f(z)\|^2 \, \Pr(\mathrm{d}z)$
from Theorems 2.2 and 2.3. -/
noncomputable def quadGradResidual (Pr : Measure (EuclideanSpace ℝ (Fin n)))
    (f q : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n), ‖gradient q z - gradient f z‖ ^ 2 ∂Pr

lemma quadGradResidual_def (Pr : Measure (EuclideanSpace ℝ (Fin n)))
    (f q : EuclideanSpace ℝ (Fin n) → ℝ) :
    quadGradResidual Pr f q =
      ∫ z : EuclideanSpace ℝ (Fin n), ‖gradient q z - gradient f z‖ ^ 2 ∂Pr := rfl

/-- Set of global minimizers of `J` on `S`. -/
def argminSet {α : Type*} (J : α → ℝ) (S : Set α) : Set α :=
  {x ∈ S | IsMinOn J S x}

@[simp, grind =]
lemma mem_argminSet_iff {α : Type*} {J : α → ℝ} {S : Set α} {x : α} :
    x ∈ argminSet J S ↔ x ∈ S ∧ IsMinOn J S x := Iff.rfl

/-- Glivenko-Cantelli empirical-to-population convergence in probability (Assumption 2.1,
`main.tex:267-273`). Directly matches the source statement, which is formulated pointwise in
`(A, b)` for an arbitrary probability measure `PrInf` on `(ℝⁿ)^ℕ` (covering both i.i.d. product
measures and deterministic sample sequences). As in the paper, Assumption 2.1 motivates studying
the population residual objective in Theorem 2.2 (`consistency_of_con`) rather than entering as a
hypothesis of Theorem 2.2. -/
def GlivenkoCantelliAssump (Pr : Measure (EuclideanSpace ℝ (Fin n)))
    (PrInf : Measure (ℕ → EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ∀ (σ : ℝ), 0 < σ → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
    TendstoInMeasure PrInf
      (fun k (ω : ℕ → EuclideanSpace ℝ (Fin n)) ↦
        (1 / ((k + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (k + 1),
            ‖gradient (quadApprox A b) (σ • ω j) - gradient f (σ • ω j)‖ ^ 2)
      atTop (fun _ ↦ quadGradResidual (scaledMeasure σ Pr) f (quadApprox A b))

lemma glivenkoCantelliAssump_iff (Pr : Measure (EuclideanSpace ℝ (Fin n)))
    (PrInf : Measure (ℕ → EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    GlivenkoCantelliAssump Pr PrInf f ↔
      ∀ (σ : ℝ), 0 < σ → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
        TendstoInMeasure PrInf
          (fun k (ω : ℕ → EuclideanSpace ℝ (Fin n)) ↦
            (1 / ((k + 1 : ℕ) : ℝ)) *
              ∑ j : Fin (k + 1),
                ‖gradient (quadApprox A b) (σ • ω j) - gradient f (σ • ω j)‖ ^ 2)
          atTop (fun _ ↦ quadGradResidual (scaledMeasure σ Pr) f (quadApprox A b)) :=
  Iff.rfl

/-- Covariance-weighted norm $\|v\|_C = \sqrt{v^\top C v}$ (Theorem 2.3, `main.tex:379`). -/
noncomputable def sigmaNorm (covMat : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (v.ofLp ⬝ᵥ (covMat *ᵥ v.ofLp))

lemma sigmaNorm_def (covMat : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    sigmaNorm covMat v = Real.sqrt (v.ofLp ⬝ᵥ (covMat *ᵥ v.ofLp)) := rfl

lemma sigmaNorm_nonneg (covMat : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sigmaNorm covMat v :=
  Real.sqrt_nonneg _

lemma sigmaNorm_sq {covMat : Matrix (Fin n) (Fin n) ℝ} (hC : covMat.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) :
    sigmaNorm covMat v ^ 2 = v.ofLp ⬝ᵥ (covMat *ᵥ v.ofLp) :=
  Real.sq_sqrt (by simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg v.ofLp)

/-- Rastrigin-type cosine superposition disturbance
$g(x) = \sum_{j=1}^m a_j \cos(\langle s_j, x \rangle + \psi_j)$ (Theorem 2.3,
`main.tex:375`). -/
noncomputable def rastriginDisturbance (a : EuclideanSpace ℝ (Fin m))
    (s : Fin m → EuclideanSpace ℝ (Fin n)) (ψ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin m, a j * Real.cos (⟪s j, x⟫_ℝ + ψ j)

lemma rastriginDisturbance_def (a : EuclideanSpace ℝ (Fin m))
    (s : Fin m → EuclideanSpace ℝ (Fin n)) (ψ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rastriginDisturbance a s ψ x = ∑ j : Fin m, a j * Real.cos (⟪s j, x⟫_ℝ + ψ j) := rfl

/-- Column matrix $S = (s_1, \dots, s_m) \in \mathbb{R}^{n \times m}$ whose $j$-th column is
$s_j$ (Theorem 2.3, `main.tex:382`). -/
def colsToMatrix (s : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ s j i

lemma colsToMatrix_def (s : Fin m → EuclideanSpace ℝ (Fin n)) :
    colsToMatrix s = fun i j ↦ s j i := rfl

@[simp, grind =]
lemma colsToMatrix_apply (s : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    colsToMatrix s i j = s j i := rfl

/-- Minimum pairwise separation
$\varepsilon = \min_{j \neq \ell} \min \{\|s_j + s_\ell\|_C, \|s_j - s_\ell\|_C\}$
for $m \ge 2$ (Theorem 2.3, `main.tex:379`). -/
noncomputable def rastriginMinSep (hm : 2 ≤ m) (covMat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  let offDiag : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hne : offDiag.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [offDiag, Fin.ext_iff]
  offDiag.inf' hne fun p ↦
    min (sigmaNorm covMat (s p.1 + s p.2)) (sigmaNorm covMat (s p.1 - s p.2))

theorem rastriginMinSep_nonneg (hm : 2 ≤ m) (covMat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ rastriginMinSep hm covMat s := by
  rw [rastriginMinSep]
  refine (Finset.le_inf'_iff _ _).mpr fun p _ ↦ le_min (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)

theorem rastriginMinSep_le (hm : 2 ≤ m) (covMat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin n)) {j ℓ : Fin m} (hjl : j ≠ ℓ) :
    rastriginMinSep hm covMat s ≤ sigmaNorm covMat (s j + s ℓ) ∧
      rastriginMinSep hm covMat s ≤ sigmaNorm covMat (s j - s ℓ) := by
  have hmem : (j, ℓ) ∈ (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2) := by
    simp [hjl]
  have hle := Finset.inf'_le (f := fun p : Fin m × Fin m ↦
    min (sigmaNorm covMat (s p.1 + s p.2)) (sigmaNorm covMat (s p.1 - s p.2))) hmem
  exact ⟨le_trans hle (min_le_left _ _), le_trans hle (min_le_right _ _)⟩

theorem lt_rastriginMinSep_iff (hm : 2 ≤ m) (covMat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin m → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ε < rastriginMinSep hm covMat s ↔
      ∀ j ℓ : Fin m, j ≠ ℓ →
        ε < sigmaNorm covMat (s j + s ℓ) ∧ ε < sigmaNorm covMat (s j - s ℓ) := by
  rw [rastriginMinSep, Finset.lt_inf'_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, Prod.forall]

end ProbabilityAndRastrigin

/-! ### 5. Section 3 Benchmark Functions and Experimental Operators -/

section Benchmarks

/-- Euclidean angle $\arccos(\langle u, v \rangle / (\|u\| \|v\|))$
(Figure 1, `main.tex:560`). -/
noncomputable def vecAngle {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.arccos (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖))

lemma vecAngle_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    vecAngle u v = Real.arccos (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) := rfl

/-- Experiment 1 objective (Section 3.1, `main.tex:483`): ill-conditioned quadratic on
$\mathbb{R}^{20}$ superimposed with high-frequency cosines ($a = 10$, $s = 20\pi$). -/
noncomputable def exp1Objective (x : EuclideanSpace ℝ (Fin 20)) : ℝ :=
  (∑ i : Fin 20, (1 + (i : ℝ) * (100 / 19)) * (x i) ^ 2) -
    ∑ i : Fin 20, 10 * Real.cos (20 * Real.pi * x i)

lemma exp1Objective_def (x : EuclideanSpace ℝ (Fin 20)) :
    exp1Objective x =
      (∑ i : Fin 20, (1 + (i : ℝ) * (100 / 19)) * (x i) ^ 2) -
        ∑ i : Fin 20, 10 * Real.cos (20 * Real.pi * x i) := rfl

/-- Levy benchmark function $f_{\mathrm{levy}}$ (Section 3.2, `main.tex:571-576`). -/
noncomputable def levyFun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let w : Fin n → ℝ := fun i ↦ 1 + (x i - 1) / 4
  if hn : 0 < n then
    let i0 : Fin n := ⟨0, hn⟩
    let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    Real.sin (Real.pi * w i0) ^ 2 +
      (w iLast - 1) ^ 2 * (1 + Real.sin (2 * Real.pi * w iLast) ^ 2) +
      ∑ i : Fin (n - 1),
        let j : Fin n := ⟨i.1, by omega⟩
        (w j - 1) ^ 2 * (1 + 10 * Real.sin (Real.pi * w j + 1) ^ 2)
  else 0

lemma levyFun_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    levyFun x =
      let w : Fin n → ℝ := fun i ↦ 1 + (x i - 1) / 4
      if hn : 0 < n then
        let i0 : Fin n := ⟨0, hn⟩
        let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        Real.sin (Real.pi * w i0) ^ 2 +
          (w iLast - 1) ^ 2 * (1 + Real.sin (2 * Real.pi * w iLast) ^ 2) +
          ∑ i : Fin (n - 1),
            let j : Fin n := ⟨i.1, by omega⟩
            (w j - 1) ^ 2 * (1 + 10 * Real.sin (Real.pi * w j + 1) ^ 2)
      else 0 := rfl

/-- Salomon benchmark function $f_{\mathrm{salomon}}(x) = 1 - \cos(12\pi\|x\|) + \frac{3}{5}\|x\|$
(Section 3.2, `main.tex:577`). -/
noncomputable def salomonFun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - Real.cos (12 * Real.pi * ‖x‖) + (3 / 5 : ℝ) * ‖x‖

lemma salomonFun_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    salomonFun x = 1 - Real.cos (12 * Real.pi * ‖x‖) + (3 / 5 : ℝ) * ‖x‖ := rfl

/-- Rastrigin-cigar benchmark function $f_{\mathrm{rcigar}}$ (Section 3.2,
`main.tex:579-580`), parameterized by the diagonal weights `d : Fin n → ℝ`. -/
noncomputable def rcigarFunWith {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (10 : ℝ) * n + (∑ i : Fin n, d i * (x i) ^ 2) -
    ∑ i : Fin n, 10 * Real.cos (20 * Real.pi * x i)

lemma rcigarFunWith_def {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rcigarFunWith d x =
      (10 : ℝ) * n + (∑ i : Fin n, d i * (x i) ^ 2) -
        ∑ i : Fin n, 10 * Real.cos (20 * Real.pi * x i) := rfl

/-- Rastrigin-cigar benchmark function with diagonal weights $d_i = 1 + i \cdot 100/(n-1)$
(`main.tex:579`). -/
noncomputable def rcigarFun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rcigarFunWith (fun i ↦ 1 + (i : ℝ) * (100 / ((n - 1 : ℕ) : ℝ))) x

lemma rcigarFun_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    rcigarFun x = rcigarFunWith (fun i ↦ 1 + (i : ℝ) * (100 / ((n - 1 : ℕ) : ℝ))) x := rfl

/-- SIAM 100-digit challenge Problem 4 objective $f_{\mathrm{siam}}$ (Section 3.3,
`main.tex:670-672`). -/
noncomputable def siamFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (Real.sin (50 * x 0)) + Real.sin (60 * Real.exp (x 1)) +
    Real.sin (70 * Real.sin (x 0)) + Real.sin (Real.sin (80 * x 1)) -
    Real.sin (10 * (x 0 + x 1)) + ((x 0) ^ 2 + (x 1) ^ 2) / 4

lemma siamFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    siamFun x =
      Real.exp (Real.sin (50 * x 0)) + Real.sin (60 * Real.exp (x 1)) +
        Real.sin (70 * Real.sin (x 0)) + Real.sin (Real.sin (80 * x 1)) -
        Real.sin (10 * (x 0 + x 1)) + ((x 0) ^ 2 + (x 1) ^ 2) / 4 := rfl

/-- Candidate set $\mathcal{A}(\Delta x_t, -b_t, x_t)$ in the Experiment 2 discrete line search
(`main.tex:604`). -/
noncomputable def exp2LineSearchCandidates {n : ℕ}
    (Δx negB x : EuclideanSpace ℝ (Fin n)) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (Finset.Icc (-10 : ℤ) 10).image (fun i ↦ x + ((6 / 5 : ℝ) ^ i) • Δx) ∪
    (Finset.Icc (-10 : ℤ) 10).image (fun i ↦ x + ((6 / 5 : ℝ) ^ i) • negB)

lemma exp2LineSearchCandidates_def {n : ℕ} (Δx negB x : EuclideanSpace ℝ (Fin n)) :
    exp2LineSearchCandidates Δx negB x =
      (Finset.Icc (-10 : ℤ) 10).image (fun i ↦ x + ((6 / 5 : ℝ) ^ i) • Δx) ∪
        (Finset.Icc (-10 : ℤ) 10).image (fun i ↦ x + ((6 / 5 : ℝ) ^ i) • negB) := rfl

@[simp, grind =]
lemma mem_exp2LineSearchCandidates_iff {n : ℕ}
    {Δx negB x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ exp2LineSearchCandidates Δx negB x ↔
      (∃ i ∈ Finset.Icc (-10 : ℤ) 10, x + ((6 / 5 : ℝ) ^ i) • Δx = y) ∨
        (∃ i ∈ Finset.Icc (-10 : ℤ) 10, x + ((6 / 5 : ℝ) ^ i) • negB = y) := by
  rw [exp2LineSearchCandidates_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]

lemma exp2LineSearchCandidates_nonempty {n : ℕ} (Δx negB x : EuclideanSpace ℝ (Fin n)) :
    (exp2LineSearchCandidates Δx negB x).Nonempty := by
  refine ⟨x + ((6 / 5 : ℝ) ^ (0 : ℤ)) • Δx, Finset.mem_union_left _ ?_⟩
  rw [Finset.mem_image]
  exact ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

/-- Experiment 2 discrete line search selecting an element of $\mathcal{A}(\Delta x_t, -b_t, x_t)$
minimizing `f` (`main.tex:602-604`). -/
noncomputable def exp2Linesearch {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δx negB x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (exp2LineSearchCandidates Δx negB x).exists_min_image f
    (exp2LineSearchCandidates_nonempty Δx negB x) |>.choose

lemma exp2Linesearch_mem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δx negB x : EuclideanSpace ℝ (Fin n)) :
    exp2Linesearch f Δx negB x ∈ exp2LineSearchCandidates Δx negB x := by
  rw [exp2Linesearch]
  exact ((exp2LineSearchCandidates Δx negB x).exists_min_image f
    (exp2LineSearchCandidates_nonempty Δx negB x)).choose_spec.1

lemma exp2Linesearch_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δx negB x y : EuclideanSpace ℝ (Fin n))
    (hy : y ∈ exp2LineSearchCandidates Δx negB x) :
    f (exp2Linesearch f Δx negB x) ≤ f y := by
  rw [exp2Linesearch]
  exact ((exp2LineSearchCandidates Δx negB x).exists_min_image f
    (exp2LineSearchCandidates_nonempty Δx negB x)).choose_spec.2 y hy

/-- Experiment 2 scaling adaptation rule (`main.tex:588-600`). For $\sigma_0 \ge 10^{-4}$ this
matches the recursive reset rule on `σₜ < 10⁻⁴`. -/
noncomputable def exp2Scaling {n : ℕ}
    (σ₀ σₜ : ℝ) (dx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let step : ℝ → ℝ := fun s ↦
    if ‖dx‖ < 1e-4 then s / 2 else if 2 * s < ‖dx‖ then ‖dx‖ / 2 else s
  if σₜ < 1e-4 then step σ₀ else step σₜ

lemma exp2Scaling_def {n : ℕ} (σ₀ σₜ : ℝ) (dx : EuclideanSpace ℝ (Fin n)) :
    exp2Scaling σ₀ σₜ dx =
      let step : ℝ → ℝ := fun s ↦
        if ‖dx‖ < 1e-4 then s / 2 else if 2 * s < ‖dx‖ then ‖dx‖ / 2 else s
      if σₜ < 1e-4 then step σ₀ else step σₜ := rfl

/-- Experiment 3 scaling adaptation rule (`main.tex:711-723`). For $\sigma_0 \ge 10^{-4}$ this
matches the recursive reset rule on `σₜ < 10⁻⁴`. -/
noncomputable def exp3Scaling {n : ℕ}
    (σ₀ σₜ : ℝ) (dx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let step : ℝ → ℝ := fun s ↦
    if ‖dx‖ < 1e-4 then 10 * s / 11 else if 2 * s < ‖dx‖ then 10 * ‖dx‖ / 11 else s
  if σₜ < 1e-4 then step σ₀ else step σₜ

lemma exp3Scaling_def {n : ℕ} (σ₀ σₜ : ℝ) (dx : EuclideanSpace ℝ (Fin n)) :
    exp3Scaling σ₀ σₜ dx =
      let step : ℝ → ℝ := fun s ↦
        if ‖dx‖ < 1e-4 then 10 * s / 11 else if 2 * s < ‖dx‖ then 10 * ‖dx‖ / 11 else s
      if σₜ < 1e-4 then step σ₀ else step σₜ := rfl

end Benchmarks

end Papers.arxiv_2308_09556
