module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litu Rout, Advait Parulekar, Constantine
   Caramanis, Sanjay Shakkottai, "A Theoretical Justification for Image Inpainting using
   Denoising Diffusion Probabilistic Models", arXiv:2302.01217 (v1),
   https://arxiv.org/abs/2302.01217v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Definitions and Problem Setup for DDPM Image Inpainting (`arXiv:2302.01217v1`)

This module formalizes the foundational objects, probability distributions, variance schedules,
standing assumptions, and resampling operators from Sections 2 and 3.1–3.2 of Rout, Parulekar,
Caramanis, and Shakkottai, *"A Theoretical Justification for Image Inpainting using Denoising
Diffusion Probabilistic Models"* (`arXiv:2302.01217v1`):

1. **Euclidean and Matrix Operator Setup**: Action of matrices on `EuclideanSpace ℝ (Fin d)`
   via `matVecMul` and continuous linear maps `matCLM`, equipped with the $L^2$ spectral operator
   norm (`Matrix.Norms.L2Operator`).
2. **Inpainting Mask Operators**: The diagonal mask matrix `maskDiag` ($\mathbf{D}(\mathbf{m})$),
   complementary mask `complMask` ($\mathbf{1} - \mathbf{m}$), binary mask predicate `IsBinaryMask`
   ($\mathbf{m} \in \{0, 1\}^d$), and the Hadamard inpainting combination `inpaintCombine`
   ($\mathbf{m} \odot \mathbf{x} + (\mathbf{1} - \mathbf{m}) \odot \mathbf{y}$).
3. **Standing Assumptions**:
   - `IsOrthonormalModel` ($\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, implying full column rank
     `rank A = k ≤ d` and injectivity of `matVecMul A`), together with the orthogonal
     projection matrix `projMatrix` ($\mathbf{A}\mathbf{A}^T$) and its idempotence, symmetry,
     positive semidefiniteness, and isometric action on the latent subspace.
   - `IsValidInpaintingMask` ($\mathbf{m} \in \{0, 1\}^d$ and
     $\lambda_{\max} = \|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\| < 1$).
   - `IsValidNoisyInpaintingMask` ($\mathbf{m} \in \{0, 1\}^d$ and
     $\hat{\lambda}_{\max} = \|(\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})
     \mathbf{D}(\mathbf{m})\| < 1$).
4. **DDPM Forward, Posterior, and Reverse Processes**:
   - Variance schedule step multipliers `alphaStep` ($\alpha_t = 1 - \beta_t$) and cumulative
     products `alphaBar` ($\bar{\alpha}_t = \prod_{s=1}^t \alpha_s$).
   - Forward step and marginal samples `forwardStepSample` and `forwardMarginalSample`, posterior
     mean `posteriorMean` ($\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t},
     \overrightarrow{\mathbf{x}_0})$), and posterior variance `posteriorVariance`
     ($\tilde{\beta}_t$).
   - Canonical Gaussian probability distributions on `EuclideanSpace ℝ (Fin d)`: the subspace data
     generating distribution `dataDistribution` ($q(\overrightarrow{\mathbf{x}_0})$), guarded
     forward transition kernel `forwardTransitionMeasure`, and guarded reverse transition kernel
     `reverseTransitionMeasure`, together with pushforward laws `forwardStepSample_law_eq` and
     `forwardMarginalSample_law_eq`.
5. **RePaint and RePaint$^+$ Resampling Operators**:
   - Optimal two-state DDPM weight matrix `optimalTwoStateWeights`
     ($\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$).
   - Single resampling update `repaintPlusStep` and $r$-step recursion `repaintPlusIter`,
     specialized to exact two-state RePaint$^+$ (`repaintPlusTwoState`), noisy-generator
     RePaint$^+$ (`repaintPlusNoisyTwoState`), baseline unaligned RePaint
     (`baselineRepaintStep`, `baselineRepaintTwoState`), and RePaint followed by an unaligned
     reverse step (`repaintPlusRevSDETwoState`).

## Main declarations

* `Papers.arxiv_2302_01217.matVecMul`
* `Papers.arxiv_2302_01217.matCLM`
* `Papers.arxiv_2302_01217.maskDiag`
* `Papers.arxiv_2302_01217.complMask`
* `Papers.arxiv_2302_01217.IsBinaryMask`
* `Papers.arxiv_2302_01217.inpaintCombine`
* `Papers.arxiv_2302_01217.IsOrthonormalModel`
* `Papers.arxiv_2302_01217.projMatrix`
* `Papers.arxiv_2302_01217.maskSpectralNorm`
* `Papers.arxiv_2302_01217.IsValidInpaintingMask`
* `Papers.arxiv_2302_01217.noisyMaskSpectralNorm`
* `Papers.arxiv_2302_01217.IsValidNoisyInpaintingMask`
* `Papers.arxiv_2302_01217.alphaStep`
* `Papers.arxiv_2302_01217.alphaBar`
* `Papers.arxiv_2302_01217.posteriorMean`
* `Papers.arxiv_2302_01217.posteriorVariance`
* `Papers.arxiv_2302_01217.dataSample`
* `Papers.arxiv_2302_01217.dataDistribution`
* `Papers.arxiv_2302_01217.forwardTransitionMeasure`
* `Papers.arxiv_2302_01217.reverseTransitionMeasure`
* `Papers.arxiv_2302_01217.forwardStepSample_law_eq`
* `Papers.arxiv_2302_01217.forwardMarginalSample_law_eq`
* `Papers.arxiv_2302_01217.optimalTwoStateWeights`
* `Papers.arxiv_2302_01217.repaintPlusStep`
* `Papers.arxiv_2302_01217.repaintPlusIter`
* `Papers.arxiv_2302_01217.repaintPlusTwoState`
* `Papers.arxiv_2302_01217.repaintPlusNoisyTwoState`
* `Papers.arxiv_2302_01217.baselineRepaintStep`
* `Papers.arxiv_2302_01217.baselineRepaintTwoState`
* `Papers.arxiv_2302_01217.repaintPlusRevSDETwoState`

## Source correspondence

* Section 2.2 (`subsec:ddpm`), Equations (`eq:forward`), (`eq:reverse`), (`eq:vlbo_kl`),
  (`eq:vlbo_mu`): `alphaStep`, `alphaBar`, `forwardStepSample`, `forwardMarginalSample`,
  `posteriorMean`, `posteriorVariance`, `posteriorMean_one`, `forwardTransitionMeasure`,
  `reverseTransitionMeasure`, `forwardStepSample_law_eq`, `forwardMarginalSample_law_eq`.
* Algorithm 2 (`alg:repaint-inference-special`): `repaintPlusStep`, `repaintPlusIter`,
  `repaintPlusTwoState`, `repaintPlusNoisyTwoState`, `baselineRepaintStep`,
  `baselineRepaintTwoState`, `repaintPlusRevSDETwoState`.
* Section 3.1 (`subsec:prob_setup`): `dataSample`, `dataDistribution`,
  `dataDistribution_eq_multivariateGaussian`.
* Section 3.2 (`subsec:main-d-dim`), Assumption 1 (`assm:ortho`): `IsOrthonormalModel`,
  `projMatrix`.
* Section 3.2 (`subsec:main-d-dim`), Assumption 2 (`assm:inpainting`): `maskDiag`, `complMask`,
  `IsBinaryMask`, `maskSpectralNorm`, `IsValidInpaintingMask`.
* Section 3.2.3 (`subsec:image-inpainting-with-noise`), Assumption 5 (`ass:noisy-gen-d-dim`):
  `noisyMaskSpectralNorm`, `IsValidNoisyInpaintingMask`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2302_01217

/-! ### Matrix Action on Euclidean Space and Spectral Norm -/

section MatrixEuclidean

variable {d k p : ℕ}

/-- Action of a real matrix `M : Matrix (Fin d) (Fin k) ℝ` on a Euclidean vector
`x : EuclideanSpace ℝ (Fin k)`, producing `toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin d)`. -/
def matVecMul (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin d) :=
  toLp 2 (M *ᵥ x.ofLp)

lemma matVecMul_def (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matVecMul M x = toLp 2 (M *ᵥ x.ofLp) := rfl

@[simp]
lemma ofLp_matVecMul (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    (matVecMul M x).ofLp = M *ᵥ x.ofLp := rfl

@[simp]
lemma matVecMul_apply (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) (i : Fin d) :
    (matVecMul M x).ofLp i = (M *ᵥ x.ofLp) i := rfl

@[simp]
lemma matVecMul_zero (M : Matrix (Fin d) (Fin k) ℝ) :
    matVecMul M (0 : EuclideanSpace ℝ (Fin k)) = 0 := by
  ext i
  simp [matVecMul]

@[simp]
lemma zero_matVecMul (x : EuclideanSpace ℝ (Fin k)) :
    matVecMul (0 : Matrix (Fin d) (Fin k) ℝ) x = 0 := by
  ext i
  simp [matVecMul]

@[simp]
lemma one_matVecMul (x : EuclideanSpace ℝ (Fin d)) :
    matVecMul (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  ext i
  simp [matVecMul]

@[simp]
lemma matVecMul_add (M : Matrix (Fin d) (Fin k) ℝ) (x y : EuclideanSpace ℝ (Fin k)) :
    matVecMul M (x + y) = matVecMul M x + matVecMul M y := by
  ext i
  simp [matVecMul, mulVec_add]

@[simp]
lemma add_matVecMul (M N : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matVecMul (M + N) x = matVecMul M x + matVecMul N x := by
  ext i
  simp [matVecMul, add_mulVec]

@[simp]
lemma matVecMul_sub (M : Matrix (Fin d) (Fin k) ℝ) (x y : EuclideanSpace ℝ (Fin k)) :
    matVecMul M (x - y) = matVecMul M x - matVecMul M y := by
  ext i
  simp [matVecMul, mulVec_sub]

@[simp]
lemma sub_matVecMul (M N : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matVecMul (M - N) x = matVecMul M x - matVecMul N x := by
  ext i
  simp [matVecMul, sub_mulVec]

@[simp]
lemma matVecMul_smul (M : Matrix (Fin d) (Fin k) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matVecMul M (c • x) = c • matVecMul M x := by
  ext i
  simp [matVecMul, mulVec_smul]

@[simp]
lemma smul_matVecMul (c : ℝ) (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matVecMul (c • M) x = c • matVecMul M x := by
  ext i
  simp [matVecMul, smul_mulVec]

@[simp]
lemma matVecMul_neg (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matVecMul M (-x) = -matVecMul M x := by
  ext i
  simp [matVecMul, mulVec_neg]

@[simp]
lemma neg_matVecMul (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matVecMul (-M) x = -matVecMul M x := by
  ext i
  simp [matVecMul, neg_mulVec]

@[simp]
lemma matVecMul_mul (M : Matrix (Fin d) (Fin k) ℝ) (N : Matrix (Fin k) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    matVecMul M (matVecMul N x) = matVecMul (M * N) x := by
  ext i
  simp [matVecMul]

/-- Continuous linear map on `EuclideanSpace` associated to a real matrix
`M : Matrix (Fin d) (Fin k) ℝ`. -/
noncomputable def matCLM (M : Matrix (Fin d) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin k)).trans
    LinearMap.toContinuousLinearMap M

@[simp]
lemma matCLM_apply (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matCLM M x = matVecMul M x := rfl

@[simp]
lemma norm_matCLM (M : Matrix (Fin d) (Fin k) ℝ) : ‖matCLM M‖ = ‖M‖ := rfl

lemma matVecMul_eq_toEuclideanCLM (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matVecMul M x = toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x := rfl

/-- The Euclidean norm of `matVecMul M x` is bounded by the $L^2$ spectral operator norm of `M`
times the Euclidean norm of `x`. -/
lemma norm_matVecMul_le (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    ‖matVecMul M x‖ ≤ ‖M‖ * ‖x‖ :=
  M.l2_opNorm_mulVec x

/-- Bound on the Euclidean norm of an iterated matrix power applied to a vector. -/
lemma norm_matVecMul_pow_le (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖matVecMul (M ^ r) x‖ ≤ ‖M‖ ^ r * ‖x‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← matVecMul_mul, pow_succ']
    calc
      ‖matVecMul M (matVecMul (M ^ r) x)‖ ≤ ‖M‖ * ‖matVecMul (M ^ r) x‖ :=
        norm_matVecMul_le M _
      _ ≤ ‖M‖ * (‖M‖ ^ r * ‖x‖) := by
        gcongr
      _ = ‖M‖ * ‖M‖ ^ r * ‖x‖ := by ring

/-- Inner product compatibility with `matVecMul` and matrix-vector product. -/
lemma inner_matVecMul_right (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) :
    ⟪x, matVecMul M y⟫ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, ofLp_matVecMul, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Adjoint relation `⟪matVecMul M x, y⟫ = ⟪x, matVecMul Mᵀ y⟫` on Euclidean space. -/
lemma inner_matVecMul_left (M : Matrix (Fin d) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin d)) :
    ⟪matVecMul M x, y⟫ = ⟪x, matVecMul Mᵀ y⟫ := by
  rw [real_inner_comm, inner_matVecMul_right, inner_matVecMul_right, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct_comm]

/-- The $L^2$ spectral operator norm of a real matrix transpose equals that of the matrix. -/
@[simp]
lemma norm_transpose (M : Matrix (Fin d) (Fin k) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa using M.l2_opNorm_conjTranspose

end MatrixEuclidean

/-! ### Inpainting Mask Operator and Hadamard Mask Combination -/

section MaskOperator

variable {d : ℕ}

/-- The diagonal matrix $\mathbf{D}(\mathbf{m}) \in \mathbb{R}^{d \times d}$ associated to an
inpainting mask vector $\mathbf{m} \in \mathbb{R}^d$. -/
def maskDiag (m : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal m

lemma maskDiag_def (m : Fin d → ℝ) : maskDiag m = Matrix.diagonal m := rfl

@[simp]
lemma maskDiag_apply_self (m : Fin d → ℝ) (i : Fin d) :
    maskDiag m i i = m i := by
  simp [maskDiag]

lemma maskDiag_apply_ne (m : Fin d → ℝ) {i j : Fin d} (h : i ≠ j) :
    maskDiag m i j = 0 := by
  simp [maskDiag, h]

@[simp]
lemma maskDiag_transpose (m : Fin d → ℝ) : (maskDiag m)ᵀ = maskDiag m := by
  simp [maskDiag]

@[simp]
lemma maskDiag_zero : maskDiag (0 : Fin d → ℝ) = 0 := by
  simp [maskDiag]

@[simp]
lemma maskDiag_one : maskDiag (1 : Fin d → ℝ) = 1 := by
  simp [maskDiag]

/-- The complementary mask $\mathbf{1} - \mathbf{m}$ indicating the known (unmasked) coordinates
of an image. -/
def complMask (m : Fin d → ℝ) : Fin d → ℝ :=
  1 - m

lemma complMask_def (m : Fin d → ℝ) : complMask m = 1 - m := rfl

@[simp]
lemma complMask_apply (m : Fin d → ℝ) (i : Fin d) :
    complMask m i = 1 - m i := rfl

/-- The diagonal mask matrix of the complementary mask satisfies
$\mathbf{D}(\mathbf{1} - \mathbf{m}) = \mathbf{I}_d - \mathbf{D}(\mathbf{m})$. -/
lemma maskDiag_complMask (m : Fin d → ℝ) :
    maskDiag (complMask m) = 1 - maskDiag m := by
  ext i j
  by_cases h : i = j <;> simp [maskDiag, complMask, h]

/-- The mask diagonal matrices sum to the identity:
$\mathbf{D}(\mathbf{m}) + \mathbf{D}(\mathbf{1} - \mathbf{m}) = \mathbf{I}_d$. -/
@[simp]
lemma maskDiag_add_maskDiag_complMask (m : Fin d → ℝ) :
    maskDiag m + maskDiag (complMask m) = 1 := by
  rw [maskDiag_complMask, add_sub_cancel]

/-- Predicate stating that an inpainting mask $\mathbf{m} \in \mathbb{R}^d$ is binary, taking
values in $\{0, 1\}^d$ (with $1$ indicating missing/masked coordinates and $0$ indicating known
coordinates). -/
def IsBinaryMask (m : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, m i = 0 ∨ m i = 1

@[simp]
lemma isBinaryMask_iff (m : Fin d → ℝ) :
    IsBinaryMask m ↔ ∀ i : Fin d, m i = 0 ∨ m i = 1 := Iff.rfl

lemma IsBinaryMask.compl {m : Fin d → ℝ} (hm : IsBinaryMask m) :
    IsBinaryMask (complMask m) := by
  intro i
  rcases hm i with h0 | h1
  · right; simp [complMask, h0]
  · left; simp [complMask, h1]

lemma IsBinaryMask.nonneg {m : Fin d → ℝ} (hm : IsBinaryMask m) (i : Fin d) :
    0 ≤ m i := by
  rcases hm i with h0 | h1
  · simp [h0]
  · simp [h1]

lemma IsBinaryMask.le_one {m : Fin d → ℝ} (hm : IsBinaryMask m) (i : Fin d) :
    m i ≤ 1 := by
  rcases hm i with h0 | h1
  · simp [h0]
  · simp [h1]

lemma IsBinaryMask.norm_entry_le_one {m : Fin d → ℝ} (hm : IsBinaryMask m) (i : Fin d) :
    ‖m i‖ ≤ 1 := by
  rcases hm i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a binary mask $\mathbf{m} \in \{0, 1\}^d$, the diagonal mask matrix is idempotent:
$\mathbf{D}(\mathbf{m})^2 = \mathbf{D}(\mathbf{m})$. -/
lemma IsBinaryMask.maskDiag_mul_self {m : Fin d → ℝ} (hm : IsBinaryMask m) :
    maskDiag m * maskDiag m = maskDiag m := by
  ext i j
  by_cases h : i = j
  · subst h
    rcases hm i with h0 | h1
    · simp [maskDiag, h0]
    · simp [maskDiag, h1]
  · simp [maskDiag, h]

/-- For a binary mask $\mathbf{m} \in \{0, 1\}^d$, the $L^2$ spectral operator norm of
$\mathbf{D}(\mathbf{m})$ is at most $1$. -/
lemma IsBinaryMask.norm_maskDiag_le_one {m : Fin d → ℝ} (hm : IsBinaryMask m) :
    ‖maskDiag m‖ ≤ 1 := by
  rw [maskDiag, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hm.norm_entry_le_one

/-- The inpainting combination operator
$\mathbf{m} \odot \mathbf{x}_{\mathrm{gen}} + (\mathbf{1} - \mathbf{m}) \odot
\mathbf{x}_{\mathrm{known}} = \mathbf{D}(\mathbf{m})\mathbf{x}_{\mathrm{gen}} +
\mathbf{D}(\mathbf{1} - \mathbf{m})\mathbf{x}_{\mathrm{known}}$ on `EuclideanSpace ℝ (Fin d)`. -/
def inpaintCombine (m : Fin d → ℝ) (xGen xKnown : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  matVecMul (maskDiag m) xGen + matVecMul (maskDiag (complMask m)) xKnown

lemma inpaintCombine_def (m : Fin d → ℝ) (xGen xKnown : EuclideanSpace ℝ (Fin d)) :
    inpaintCombine m xGen xKnown =
      matVecMul (maskDiag m) xGen + matVecMul (maskDiag (complMask m)) xKnown := rfl

/-- Coordinatewise evaluation of `inpaintCombine` agrees with the element-wise Hadamard formula
$\mathbf{m} \odot \mathbf{x}_{\mathrm{gen}} + (\mathbf{1} - \mathbf{m}) \odot
\mathbf{x}_{\mathrm{known}}$. -/
@[simp]
lemma inpaintCombine_apply (m : Fin d → ℝ) (xGen xKnown : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (inpaintCombine m xGen xKnown).ofLp i =
      m i * xGen.ofLp i + (1 - m i) * xKnown.ofLp i := by
  simp [inpaintCombine, maskDiag, complMask, mulVec_diagonal]

/-- Combining any vector with itself under an inpainting mask returns the vector unchanged. -/
@[simp]
lemma inpaintCombine_self (m : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inpaintCombine m x x = x := by
  rw [inpaintCombine, ← add_matVecMul, maskDiag_add_maskDiag_complMask, one_matVecMul]

/-- Difference between an inpainted combination and the true known image reduces to the masked
difference $\mathbf{D}(\mathbf{m})(\mathbf{x}_{\mathrm{gen}} - \mathbf{x}_{\mathrm{known}})$. -/
lemma inpaintCombine_sub_right (m : Fin d → ℝ)
    (xGen xKnown : EuclideanSpace ℝ (Fin d)) :
    inpaintCombine m xGen xKnown - xKnown = matVecMul (maskDiag m) (xGen - xKnown) := by
  calc
    inpaintCombine m xGen xKnown - xKnown
      = inpaintCombine m xGen xKnown - inpaintCombine m xKnown xKnown := by
        rw [inpaintCombine_self]
    _ = matVecMul (maskDiag m) (xGen - xKnown) := by
        simp [inpaintCombine, matVecMul_sub]

end MaskOperator

/-! ### Standing Assumptions on the Linear Subspace Model and Inpainting Mask -/

section Assumptions

variable {d k : ℕ}

/-- Standing assumption that the columns of the data-generating matrix
$\mathbf{A} \in \mathbb{R}^{d \times k}$ are orthonormal:
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$. -/
def IsOrthonormalModel (A : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  Aᵀ * A = 1

@[simp]
lemma isOrthonormalModel_iff (A : Matrix (Fin d) (Fin k) ℝ) :
    IsOrthonormalModel A ↔ Aᵀ * A = 1 := Iff.rfl

/-- The orthogonal projection matrix $\mathbf{A}\mathbf{A}^T \in \mathbb{R}^{d \times d}$ onto the
column space of $\mathbf{A}$. -/
def projMatrix (A : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A * Aᵀ

lemma projMatrix_def (A : Matrix (Fin d) (Fin k) ℝ) : projMatrix A = A * Aᵀ := rfl

@[simp]
lemma projMatrix_transpose (A : Matrix (Fin d) (Fin k) ℝ) :
    (projMatrix A)ᵀ = projMatrix A := by
  simp [projMatrix, transpose_mul]

/-- The matrix $\mathbf{A}\mathbf{A}^T$ is always positive semidefinite. -/
lemma projMatrix_posSemidef (A : Matrix (Fin d) (Fin k) ℝ) :
    (projMatrix A).PosSemidef := by
  rw [projMatrix_def]
  simpa using posSemidef_self_mul_conjTranspose A

lemma IsOrthonormalModel.transpose_mul_self {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : Aᵀ * A = 1 := hA

lemma IsOrthonormalModel.projMatrix_mul_right {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : projMatrix A * A = A := by
  rw [projMatrix, Matrix.mul_assoc, hA.transpose_mul_self, Matrix.mul_one]

lemma IsOrthonormalModel.transpose_mul_projMatrix {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : Aᵀ * projMatrix A = Aᵀ := by
  rw [projMatrix, ← Matrix.mul_assoc, hA.transpose_mul_self, Matrix.one_mul]

lemma IsOrthonormalModel.projMatrix_mul_self {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : projMatrix A * projMatrix A = projMatrix A := by
  rw [projMatrix, Matrix.mul_assoc A Aᵀ (A * Aᵀ), ← Matrix.mul_assoc Aᵀ A Aᵀ,
    hA.transpose_mul_self, Matrix.one_mul]

lemma IsOrthonormalModel.mul_transpose_mul_self {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ :=
  hA.projMatrix_mul_self

lemma IsOrthonormalModel.mul_transpose_mul {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : A * Aᵀ * A = A :=
  hA.projMatrix_mul_right

/-- Any positive power of the orthogonal projection matrix $\mathbf{A}\mathbf{A}^T$ under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ equals $\mathbf{A}\mathbf{A}^T$. -/
lemma IsOrthonormalModel.projMatrix_pow {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : ∀ {n : ℕ}, n ≠ 0 → (projMatrix A) ^ n = projMatrix A
  | 0, hn => (hn rfl).elim
  | 1, _ => pow_one (projMatrix A)
  | n + 2, _ => by
      rw [pow_succ (projMatrix A) (n + 1), hA.projMatrix_pow (Nat.succ_ne_zero n),
        hA.projMatrix_mul_self]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the map $z \mapsto \mathbf{A} z$ is an
isometry from `EuclideanSpace ℝ (Fin k)` into `EuclideanSpace ℝ (Fin d)`. -/
lemma IsOrthonormalModel.norm_matVecMul_eq {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (z : EuclideanSpace ℝ (Fin k)) :
    ‖matVecMul A z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matVecMul_left,
    matVecMul_mul, hA.transpose_mul_self, one_matVecMul]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, `matVecMul Aᵀ` is a left inverse of
`matVecMul A`. -/
lemma IsOrthonormalModel.leftInverse_matVecMul_transpose {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) :
    Function.LeftInverse (matVecMul Aᵀ) (matVecMul A) := by
  intro z
  rw [matVecMul_mul, hA.transpose_mul_self, one_matVecMul]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the map $z \mapsto \mathbf{A} z$ is injective
from `EuclideanSpace ℝ (Fin k)` into `EuclideanSpace ℝ (Fin d)`. -/
lemma IsOrthonormalModel.injective_matVecMul {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : Function.Injective (matVecMul A) :=
  hA.leftInverse_matVecMul_transpose.injective

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $\mathbf{A}$ has full column rank $k$. -/
lemma IsOrthonormalModel.rank_eq {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : A.rank = k := by
  rw [← Matrix.rank_transpose_mul_self, hA.transpose_mul_self, Matrix.rank_one, Fintype.card_fin]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the latent dimension $k$ cannot exceed the
ambient dimension $d$. -/
lemma IsOrthonormalModel.le_dim {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : k ≤ d := by
  rw [← hA.rank_eq]
  exact A.rank_le_height

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $\mathbf{A}\mathbf{A}^T$ fixes every point
$\mathbf{A} z$ in the data subspace. -/
lemma IsOrthonormalModel.matVecMul_projMatrix_matVecMul {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (z : EuclideanSpace ℝ (Fin k)) :
    matVecMul (projMatrix A) (matVecMul A z) = matVecMul A z := by
  rw [matVecMul_mul, hA.projMatrix_mul_right]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the $L^2$ spectral operator norm of
$\mathbf{A}$ is at most $1$. -/
lemma IsOrthonormalModel.norm_le_one {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : ‖A‖ ≤ 1 := by
  rw [← norm_matCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  simp [hA.norm_matVecMul_eq]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the $L^2$ spectral operator norm of
$\mathbf{A}\mathbf{A}^T$ is at most $1$. -/
lemma IsOrthonormalModel.norm_projMatrix_le_one {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) : ‖projMatrix A‖ ≤ 1 := by
  have h1 : ‖Aᵀ‖ = ‖A‖ := norm_transpose A
  calc
    ‖projMatrix A‖ = ‖A * Aᵀ‖ := rfl
    _ ≤ ‖A‖ * ‖Aᵀ‖ := l2_opNorm_mul A Aᵀ
    _ = ‖A‖ * ‖A‖ := by rw [h1]
    _ ≤ 1 * 1 := mul_le_mul hA.norm_le_one hA.norm_le_one (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- When $k > 0$ and $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the $L^2$ spectral operator norm of
$\mathbf{A}\mathbf{A}^T$ is exactly $1$. -/
lemma IsOrthonormalModel.norm_projMatrix_eq_one {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) [Nonempty (Fin k)] : ‖projMatrix A‖ = 1 := by
  refine le_antisymm hA.norm_projMatrix_le_one ?_
  inhabit (Fin k)
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single default (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hAe_norm : ‖matVecMul A e‖ = 1 := by rw [hA.norm_matVecMul_eq, he_norm]
  calc
    (1 : ℝ) = ‖matVecMul A e‖ := hAe_norm.symm
    _ = ‖matVecMul (projMatrix A) (matVecMul A e)‖ := by
      rw [hA.matVecMul_projMatrix_matVecMul]
    _ ≤ ‖projMatrix A‖ * ‖matVecMul A e‖ := norm_matVecMul_le (projMatrix A) (matVecMul A e)
    _ = ‖projMatrix A‖ := by rw [hAe_norm, mul_one]

/-- The Woodbury matrix inverse identity used in the DDPM normal equation: under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the matrix
$c \mathbf{A}\mathbf{A}^T + (1 - c) \mathbf{I}_d$ acts as the identity on the column space of
$\mathbf{A}$, and its explicit inverse for $c \ne 1$ is
$(1 - c)^{-1} (\mathbf{I}_d - c \mathbf{A}\mathbf{A}^T)$. -/
lemma IsOrthonormalModel.woodbury_mul_inv {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {c : ℝ} (hc : 1 - c ≠ 0) :
    (c • (A * Aᵀ) + (1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      ((1 - c)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℝ) - c • (A * Aᵀ))) = 1 := by
  have hP : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  calc
    (c • (A * Aᵀ) + (1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        ((1 - c)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℝ) - c • (A * Aᵀ)))
      = (1 - c)⁻¹ • ((c • (A * Aᵀ) + (1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) - c • (A * Aᵀ))) := by
        rw [Matrix.mul_smul]
    _ = (1 - c)⁻¹ • ((1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        congr 1
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_smul, hP]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = 1 := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Left inverse counterpart of `IsOrthonormalModel.woodbury_mul_inv`. -/
lemma IsOrthonormalModel.inv_mul_woodbury {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {c : ℝ} (hc : 1 - c ≠ 0) :
    ((1 - c)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℝ) - c • (A * Aᵀ))) *
      (c • (A * Aᵀ) + (1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
  have hP : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  calc
    ((1 - c)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℝ) - c • (A * Aᵀ))) *
        (c • (A * Aᵀ) + (1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ))
      = (1 - c)⁻¹ • (((1 : Matrix (Fin d) (Fin d) ℝ) - c • (A * Aᵀ)) *
          (c • (A * Aᵀ) + (1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
        rw [Matrix.smul_mul]
    _ = (1 - c)⁻¹ • ((1 - c) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        congr 1
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_smul, hP]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = 1 := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The spectral norm contraction factor
$\lambda_{\max} := \|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\|$ controlling the convergence
rate of two-state RePaint$^+$. -/
noncomputable def maskSpectralNorm (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ) : ℝ :=
  ‖A * Aᵀ * maskDiag m‖

lemma maskSpectralNorm_def (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ) :
    maskSpectralNorm A m = ‖A * Aᵀ * maskDiag m‖ := rfl

lemma maskSpectralNorm_nonneg (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ) :
    0 ≤ maskSpectralNorm A m :=
  norm_nonneg _

/-- Standing inpainting mask assumption: $\mathbf{m} \in \{0, 1\}^d$ is a binary mask and the
spectral norm $\lambda_{\max} = \|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\|$ is strictly
less than $1$. -/
structure IsValidInpaintingMask (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ) : Prop where
  /-- The mask vector takes values in $\{0, 1\}^d$. -/
  isBinary : IsBinaryMask m
  /-- The spectral norm $\lambda_{\max} = \|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\|$ is
  strictly less than $1$. -/
  spectralNorm_lt_one : maskSpectralNorm A m < 1

/-- The perturbed spectral norm contraction factor
$\hat{\lambda}_{\max} := \|(\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})
\mathbf{D}(\mathbf{m})\|$ for a noisy DDPM generator
$\hat{\boldsymbol{\theta}} = \boldsymbol{\theta}^* + \boldsymbol{\delta}\sqrt{1 - \beta}$. -/
noncomputable def noisyMaskSpectralNorm (A : Matrix (Fin d) (Fin k) ℝ)
    (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ) : ℝ :=
  ‖(A * Aᵀ + δ) * maskDiag m‖

lemma noisyMaskSpectralNorm_def (A : Matrix (Fin d) (Fin k) ℝ)
    (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ) :
    noisyMaskSpectralNorm A δ m = ‖(A * Aᵀ + δ) * maskDiag m‖ := rfl

lemma noisyMaskSpectralNorm_nonneg (A : Matrix (Fin d) (Fin k) ℝ)
    (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ) :
    0 ≤ noisyMaskSpectralNorm A δ m :=
  norm_nonneg _

@[simp]
lemma noisyMaskSpectralNorm_zero (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ) :
    noisyMaskSpectralNorm A 0 m = maskSpectralNorm A m := by
  simp [noisyMaskSpectralNorm, maskSpectralNorm]

/-- Standing noisy-generator inpainting assumption: $\mathbf{m} \in \{0, 1\}^d$ is a binary mask
and the perturbed spectral norm
$\hat{\lambda}_{\max} = \|(\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})
\mathbf{D}(\mathbf{m})\|$ is strictly less than $1$. -/
structure IsValidNoisyInpaintingMask (A : Matrix (Fin d) (Fin k) ℝ)
    (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ) : Prop where
  /-- The mask vector takes values in $\{0, 1\}^d$. -/
  isBinary : IsBinaryMask m
  /-- The perturbed spectral norm
  $\hat{\lambda}_{\max} = \|(\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})
  \mathbf{D}(\mathbf{m})\|$ is strictly less than $1$. -/
  spectralNorm_lt_one : noisyMaskSpectralNorm A δ m < 1

lemma IsValidInpaintingMask.toNoisyZero {A : Matrix (Fin d) (Fin k) ℝ} {m : Fin d → ℝ}
    (hm : IsValidInpaintingMask A m) : IsValidNoisyInpaintingMask A 0 m where
  isBinary := hm.isBinary
  spectralNorm_lt_one := by simpa using hm.spectralNorm_lt_one

end Assumptions

/-! ### DDPM Forward Process, Posterior Mean, and Gaussian Distributions -/

section DiffusionProcesses

variable {d k : ℕ}

/-- Single-step signal retention coefficient $\alpha_t := 1 - \beta_t$ for a variance schedule
$\{\beta_t\}_{t \ge 0}$. -/
def alphaStep (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 - β t

lemma alphaStep_def (β : ℕ → ℝ) (t : ℕ) : alphaStep β t = 1 - β t := rfl

/-- Cumulative signal retention product $\bar{\alpha}_t := \prod_{s=1}^t \alpha_s$ (with
$\bar{\alpha}_0 = 1$, matching $\prod_{s=0}^t \alpha_s$ when $\beta_0 = 0$). -/
def alphaBar (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.range t, alphaStep β (s + 1)

lemma alphaBar_def (β : ℕ → ℝ) (t : ℕ) :
    alphaBar β t = ∏ s ∈ Finset.range t, alphaStep β (s + 1) := rfl

@[simp]
lemma alphaBar_zero (β : ℕ → ℝ) : alphaBar β 0 = 1 := by
  simp [alphaBar]

@[simp]
lemma alphaBar_succ (β : ℕ → ℝ) (t : ℕ) :
    alphaBar β (t + 1) = alphaBar β t * alphaStep β (t + 1) := by
  simp [alphaBar, Finset.prod_range_succ]

lemma alphaBar_one (β : ℕ → ℝ) : alphaBar β 1 = 1 - β 1 := by
  simp [alphaStep]

/-- Forward diffusion step sample
$\overrightarrow{\mathbf{x}_t} = \sqrt{1 - \beta_t} \overrightarrow{\mathbf{x}_{t-1}} +
\sqrt{\beta_t} \boldsymbol{\epsilon}$. -/
noncomputable def forwardStepSample (β_t : ℝ)
    (xPrev ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (1 - β_t) • xPrev + Real.sqrt β_t • ε

lemma forwardStepSample_def (β_t : ℝ)
    (xPrev ε : EuclideanSpace ℝ (Fin d)) :
    forwardStepSample β_t xPrev ε =
      Real.sqrt (1 - β_t) • xPrev + Real.sqrt β_t • ε := rfl

/-- Closed-form intermediate forward diffusion sample
$\overrightarrow{\mathbf{x}_t} = \sqrt{\bar{\alpha}_t} \overrightarrow{\mathbf{x}_0} +
\sqrt{1 - \bar{\alpha}_t} \boldsymbol{\epsilon}$ at time step $t$. -/
noncomputable def forwardMarginalSample (β : ℕ → ℝ) (t : ℕ)
    (x0 ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (alphaBar β t) • x0 + Real.sqrt (1 - alphaBar β t) • ε

lemma forwardMarginalSample_def (β : ℕ → ℝ) (t : ℕ)
    (x0 ε : EuclideanSpace ℝ (Fin d)) :
    forwardMarginalSample β t x0 ε =
      Real.sqrt (alphaBar β t) • x0 + Real.sqrt (1 - alphaBar β t) • ε := rfl

@[simp]
lemma forwardMarginalSample_one (β : ℕ → ℝ) (x0 ε : EuclideanSpace ℝ (Fin d)) :
    forwardMarginalSample β 1 x0 ε = forwardStepSample (β 1) x0 ε := by
  simp [forwardMarginalSample, forwardStepSample, alphaStep]

/-- Forward posterior mean
$\tilde{\mu}_t(\overrightarrow{\mathbf{x}_t}, \overrightarrow{\mathbf{x}_0}) :=
\frac{\sqrt{\bar{\alpha}_{t-1}}\beta_t}{1 - \bar{\alpha}_t}\overrightarrow{\mathbf{x}_0} +
\frac{\sqrt{\alpha_t}(1 - \bar{\alpha}_{t-1})}{1 - \bar{\alpha}_t}\overrightarrow{\mathbf{x}_t}$
of $q(\overrightarrow{\mathbf{x}_{t-1}} \mid \overrightarrow{\mathbf{x}_t},
\overrightarrow{\mathbf{x}_0})$. -/
noncomputable def posteriorMean (β : ℕ → ℝ) (t : ℕ)
    (xt x0 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (alphaBar β (t - 1)) * β t / (1 - alphaBar β t)) • x0 +
    (Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t)) • xt

lemma posteriorMean_def (β : ℕ → ℝ) (t : ℕ)
    (xt x0 : EuclideanSpace ℝ (Fin d)) :
    posteriorMean β t xt x0 =
      (Real.sqrt (alphaBar β (t - 1)) * β t / (1 - alphaBar β t)) • x0 +
        (Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t)) • xt := rfl

/-- Forward posterior variance coefficient
$\tilde{\beta}_t := \frac{1 - \bar{\alpha}_{t-1}}{1 - \bar{\alpha}_t} \beta_t$ of
$q(\overrightarrow{\mathbf{x}_{t-1}} \mid \overrightarrow{\mathbf{x}_t},
\overrightarrow{\mathbf{x}_0})$. -/
noncomputable def posteriorVariance (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - alphaBar β (t - 1)) / (1 - alphaBar β t) * β t

lemma posteriorVariance_def (β : ℕ → ℝ) (t : ℕ) :
    posteriorVariance β t = (1 - alphaBar β (t - 1)) / (1 - alphaBar β t) * β t := rfl

/-- At step $t = 1$ with $\beta_1 \ne 0$, the forward posterior mean
$\tilde{\mu}_1(\overrightarrow{\mathbf{x}_1}, \overrightarrow{\mathbf{x}_0})$ simplifies identically
to $\overrightarrow{\mathbf{x}_0}$. -/
@[simp]
lemma posteriorMean_one (β : ℕ → ℝ) (hβ : β 1 ≠ 0)
    (x1 x0 : EuclideanSpace ℝ (Fin d)) :
    posteriorMean β 1 x1 x0 = x0 := by
  simp [posteriorMean, alphaStep, div_self hβ]

/-- When $\overrightarrow{\mathbf{x}_t} = \sqrt{\bar{\alpha}_t}\overrightarrow{\mathbf{x}_0} +
\sqrt{1 - \bar{\alpha}_t}\boldsymbol{\epsilon}$ with $0 \le \alpha_t$, $0 \le \bar{\alpha}_{t-1}$,
and $\bar{\alpha}_t < 1$, the posterior mean simplifies to
$\sqrt{\bar{\alpha}_{t-1}}\overrightarrow{\mathbf{x}_0} +
\frac{\sqrt{\alpha_t}(1 - \bar{\alpha}_{t-1})}{\sqrt{1 - \bar{\alpha}_t}}\boldsymbol{\epsilon}$. -/
lemma posteriorMean_forwardMarginalSample (β : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hα : 0 ≤ alphaStep β t) (hαBarPrev : 0 ≤ alphaBar β (t - 1))
    (hαBarLt : alphaBar β t < 1) (x0 ε : EuclideanSpace ℝ (Fin d)) :
    posteriorMean β t (forwardMarginalSample β t x0 ε) x0 =
      Real.sqrt (alphaBar β (t - 1)) • x0 +
        (Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) /
          Real.sqrt (1 - alphaBar β t)) • ε := by
  have hne : 1 - alphaBar β t ≠ 0 := sub_ne_zero.mpr hαBarLt.ne'
  have hpos : 0 ≤ 1 - alphaBar β t := sub_nonneg.mpr hαBarLt.le
  have ht_eq : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have hBar : alphaBar β t = alphaBar β (t - 1) * alphaStep β t := by
    conv_lhs => rw [← ht_eq, alphaBar_succ, ht_eq]
  have hSqrtBar : Real.sqrt (alphaBar β t) =
      Real.sqrt (alphaBar β (t - 1)) * Real.sqrt (alphaStep β t) := by
    rw [hBar, Real.sqrt_mul hαBarPrev]
  rw [posteriorMean, forwardMarginalSample, smul_add, smul_smul, smul_smul, ← add_assoc,
    ← add_smul]
  congr 1
  · congr 1
    rw [hSqrtBar]
    have hnum :
        Real.sqrt (alphaBar β (t - 1)) * β t +
          Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) *
            (Real.sqrt (alphaBar β (t - 1)) * Real.sqrt (alphaStep β t)) =
        Real.sqrt (alphaBar β (t - 1)) * (1 - alphaBar β t) := by
      calc
        Real.sqrt (alphaBar β (t - 1)) * β t +
            Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) *
              (Real.sqrt (alphaBar β (t - 1)) * Real.sqrt (alphaStep β t))
          = Real.sqrt (alphaBar β (t - 1)) *
              (β t + (Real.sqrt (alphaStep β t) * Real.sqrt (alphaStep β t)) *
                (1 - alphaBar β (t - 1))) := by ring
        _ = Real.sqrt (alphaBar β (t - 1)) *
              (β t + alphaStep β t * (1 - alphaBar β (t - 1))) := by
              rw [Real.mul_self_sqrt hα]
        _ = Real.sqrt (alphaBar β (t - 1)) * (1 - alphaBar β t) := by
              rw [hBar, alphaStep]
              ring
    calc
      Real.sqrt (alphaBar β (t - 1)) * β t / (1 - alphaBar β t) +
          Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t) *
            (Real.sqrt (alphaBar β (t - 1)) * Real.sqrt (alphaStep β t))
        = (Real.sqrt (alphaBar β (t - 1)) * β t +
            Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) *
              (Real.sqrt (alphaBar β (t - 1)) * Real.sqrt (alphaStep β t))) /
            (1 - alphaBar β t) := by ring
      _ = Real.sqrt (alphaBar β (t - 1)) * (1 - alphaBar β t) / (1 - alphaBar β t) := by
            rw [hnum]
      _ = Real.sqrt (alphaBar β (t - 1)) := mul_div_cancel_right₀ _ hne
  · congr 1
    have hsqrt_sq : Real.sqrt (1 - alphaBar β t) * Real.sqrt (1 - alphaBar β t) =
        1 - alphaBar β t := Real.mul_self_sqrt hpos
    calc
      Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t) *
          Real.sqrt (1 - alphaBar β t)
        = Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) * Real.sqrt (1 - alphaBar β t) /
            (Real.sqrt (1 - alphaBar β t) * Real.sqrt (1 - alphaBar β t)) := by
            rw [hsqrt_sq, div_mul_eq_mul_div]
      _ = Real.sqrt (alphaStep β t) * (1 - alphaBar β (t - 1)) /
            Real.sqrt (1 - alphaBar β t) := by
            rw [mul_div_mul_right _ _ (by
              intro h0
              apply hne
              rw [← hsqrt_sq, h0, mul_zero])]

/-- Sample $\overrightarrow{\mathbf{x}_0} = \mathbf{A} \mathbf{z}_0 \in \mathbb{R}^d$ generated from
a latent vector $\mathbf{z}_0 \in \mathbb{R}^k$ under the linear subspace model $\mathbf{A}$. -/
def dataSample (A : Matrix (Fin d) (Fin k) ℝ) (z0 : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin d) :=
  matVecMul A z0

@[simp]
lemma dataSample_def (A : Matrix (Fin d) (Fin k) ℝ) (z0 : EuclideanSpace ℝ (Fin k)) :
    dataSample A z0 = matVecMul A z0 := rfl

/-- The true data distribution $q(\overrightarrow{\mathbf{x}_0})$ on `EuclideanSpace ℝ (Fin d)`,
defined as the pushforward of the standard Gaussian measure $\mathcal{N}(\mathbf{0}, \mathbf{I}_k)$
on `EuclideanSpace ℝ (Fin k)` by $\mathbf{z}_0 \mapsto \mathbf{A}\mathbf{z}_0$. -/
noncomputable def dataDistribution (A : Matrix (Fin d) (Fin k) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin k))).map (matCLM A)

lemma dataDistribution_def (A : Matrix (Fin d) (Fin k) ℝ) :
    dataDistribution A = (stdGaussian (EuclideanSpace ℝ (Fin k))).map (matCLM A) := rfl

instance isGaussian_dataDistribution (A : Matrix (Fin d) (Fin k) ℝ) :
    IsGaussian (dataDistribution A) := by
  rw [dataDistribution]
  infer_instance

instance isProbabilityMeasure_dataDistribution (A : Matrix (Fin d) (Fin k) ℝ) :
    IsProbabilityMeasure (dataDistribution A) :=
  IsGaussian.toIsProbabilityMeasure (dataDistribution A)

@[simp]
lemma integral_id_dataDistribution (A : Matrix (Fin d) (Fin k) ℝ) :
    ∫ x, x ∂(dataDistribution A) = 0 := by
  rw [dataDistribution, ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
    integral_id_stdGaussian, map_zero]

lemma covarianceBilin_dataDistribution (A : Matrix (Fin d) (Fin k) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    covarianceBilin (dataDistribution A) x y = x.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ y.ofLp) := by
  rw [dataDistribution, covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply]
  have hAdj : ∀ u : EuclideanSpace ℝ (Fin d),
      (ContinuousLinearMap.adjoint (matCLM A)) u = matVecMul Aᵀ u := by
    intro u
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, matCLM_apply, inner_matVecMul_left]
  rw [hAdj x, hAdj y, inner_matVecMul_left, matVecMul_mul, transpose_transpose,
    inner_matVecMul_right]

/-- The pushforward data distribution $q(\overrightarrow{\mathbf{x}_0})$ of
$\overrightarrow{\mathbf{x}_0} = \mathbf{A}\mathbf{z}_0$ with
$\mathbf{z}_0 \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_k)$ coincides with the multivariate Gaussian
distribution $\mathcal{N}(\mathbf{0}, \mathbf{A}\mathbf{A}^T)$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem dataDistribution_eq_multivariateGaussian (A : Matrix (Fin d) (Fin k) ℝ) :
    dataDistribution A = multivariateGaussian 0 (A * Aᵀ) := by
  apply IsGaussian.ext
  · simp [id_eq]
  · ext x y
    rw [covarianceBilin_dataDistribution,
      covarianceBilin_multivariateGaussian
        ((projMatrix_def A) ▸ projMatrix_posSemidef A)]

/-- Forward conditional Gaussian kernel
$q(\overrightarrow{\mathbf{x}_t} \mid \overrightarrow{\mathbf{x}_{t-1}}) =
\mathcal{N}(\sqrt{1 - \beta_t}\overrightarrow{\mathbf{x}_{t-1}}, \beta_t \mathbf{I}_d)$. -/
noncomputable def forwardTransitionMeasure (β_t : ℝ)
    (xPrev : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (Real.sqrt (1 - β_t) • xPrev)
    (β_t • (1 : Matrix (Fin d) (Fin d) ℝ))

lemma forwardTransitionMeasure_def (β_t : ℝ) (xPrev : EuclideanSpace ℝ (Fin d)) :
    forwardTransitionMeasure β_t xPrev =
      multivariateGaussian (Real.sqrt (1 - β_t) • xPrev)
        (β_t • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

lemma isGaussian_forwardTransitionMeasure (β_t : ℝ) (xPrev : EuclideanSpace ℝ (Fin d)) :
    IsGaussian (forwardTransitionMeasure β_t xPrev) := by
  rw [forwardTransitionMeasure]
  exact isGaussian_multivariateGaussian

lemma integral_id_forwardTransitionMeasure (β_t : ℝ) (xPrev : EuclideanSpace ℝ (Fin d)) :
    ∫ x, x ∂(forwardTransitionMeasure β_t xPrev) = Real.sqrt (1 - β_t) • xPrev := by
  rw [forwardTransitionMeasure, integral_id_multivariateGaussian]

lemma covarianceBilin_forwardTransitionMeasure {β_t : ℝ} (hβ : 0 ≤ β_t)
    (xPrev x y : EuclideanSpace ℝ (Fin d)) :
    covarianceBilin (forwardTransitionMeasure β_t xPrev) x y = β_t * ⟪x, y⟫ := by
  have hS : (β_t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hβ
  rw [forwardTransitionMeasure, covarianceBilin_multivariateGaussian hS,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Pushforward of `stdGaussian` under an affine isotropic map
$\boldsymbol{\epsilon} \mapsto \boldsymbol{\mu}_0 + s \boldsymbol{\epsilon}$ equals
$\mathcal{N}(\boldsymbol{\mu}_0, s^2 \mathbf{I}_d)$. -/
theorem map_add_smul_stdGaussian (μ₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun ε ↦ μ₀ + s • ε) =
      multivariateGaussian μ₀ ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hfMeas : Measurable (fun ε : EuclideanSpace ℝ (Fin d) ↦ μ₀ + s • ε) := by fun_prop
  have hS : ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg s)
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_apply, integral_map hfMeas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hS]
  have hSplit :
      (fun ε : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (⟪μ₀ + s • ε, x⟫ * Complex.I)) =
      (fun ε ↦ Complex.exp (⟪μ₀, x⟫ * Complex.I) *
        Complex.exp (⟪ε, s • x⟫ * Complex.I)) := by
    ext ε
    rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hSplit, integral_const_mul]
  have hChar :
      (∫ ε : EuclideanSpace ℝ (Fin d), Complex.exp (⟪ε, s • x⟫ * Complex.I)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      Complex.exp (-(↑‖s • x‖ : ℂ) ^ 2 / 2) := by
    change charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (s • x) = _
    rw [charFun_stdGaussian]
  rw [hChar, ← Complex.exp_add]
  congr 1
  have hNormSq :
      (‖s • x‖ : ℝ) ^ 2 = x.ofLp ⬝ᵥ ((s ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x.ofLp) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [← Complex.ofReal_pow, hNormSq, real_inner_comm x μ₀]
  push_cast
  ring

/-- When $0 \le \beta_t$, the forward step sample `forwardStepSample β_t xPrev ε` with
$\boldsymbol{\epsilon} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ is distributed as
`forwardTransitionMeasure β_t xPrev`. -/
theorem forwardStepSample_law_eq {β_t : ℝ} (hβ : 0 ≤ β_t)
    (xPrev : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun ε ↦ forwardStepSample β_t xPrev ε) =
      forwardTransitionMeasure β_t xPrev := by
  simp_rw [forwardStepSample_def]
  rw [map_add_smul_stdGaussian, Real.sq_sqrt hβ, forwardTransitionMeasure_def]

lemma isProbabilityMeasure_forwardTransitionMeasure {β_t : ℝ} (hβ : 0 ≤ β_t)
    (xPrev : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (forwardTransitionMeasure β_t xPrev) := by
  have hMeas : Measurable (fun ε : EuclideanSpace ℝ (Fin d) ↦ forwardStepSample β_t xPrev ε) := by
    simp_rw [forwardStepSample_def]
    fun_prop
  rw [← forwardStepSample_law_eq hβ xPrev]
  exact ⟨by simp [Measure.map_apply hMeas MeasurableSet.univ]⟩

/-- When $\bar{\alpha}_t \le 1$, the forward marginal sample `forwardMarginalSample β t x0 ε` with
$\boldsymbol{\epsilon} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ is distributed as
$\mathcal{N}(\sqrt{\bar{\alpha}_t}\overrightarrow{\mathbf{x}_0},
(1 - \bar{\alpha}_t)\mathbf{I}_d)$. -/
theorem forwardMarginalSample_law_eq {β : ℕ → ℝ} {t : ℕ} (hBar : alphaBar β t ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun ε ↦ forwardMarginalSample β t x0 ε) =
      multivariateGaussian (Real.sqrt (alphaBar β t) • x0)
        ((1 - alphaBar β t) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  simp_rw [forwardMarginalSample_def]
  rw [map_add_smul_stdGaussian, Real.sq_sqrt (sub_nonneg.mpr hBar)]

/-- Degenerate zero-covariance multivariate Gaussian $\mathcal{N}(\boldsymbol{\mu}, \mathbf{0})$
coincides with the Dirac point mass $\delta_{\boldsymbol{\mu}}$. -/
lemma multivariateGaussian_zero_eq_dirac (μ : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian μ (0 : Matrix (Fin d) (Fin d) ℝ) = Measure.dirac μ := by
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_apply,
    integral_dirac' _ _ (Continuous.stronglyMeasurable (by continuity))]
  simp [real_inner_comm]

/-- Reverse conditional Gaussian kernel
$p_\theta(\overleftarrow{\mathbf{x}_{t-1}} \mid \overleftarrow{\mathbf{x}_t}) =
\mathcal{N}(\mu_\theta(\overleftarrow{\mathbf{x}_t}, t),
\Sigma_\theta(\overleftarrow{\mathbf{x}_t}, t))$. -/
noncomputable def reverseTransitionMeasure
    (μ_θ : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d))
    (Sigma_θ : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℕ) (xt : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (μ_θ xt t) (Sigma_θ xt t)

lemma reverseTransitionMeasure_def
    (μ_θ : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d))
    (Sigma_θ : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℕ) (xt : EuclideanSpace ℝ (Fin d)) :
    reverseTransitionMeasure μ_θ Sigma_θ t xt =
      multivariateGaussian (μ_θ xt t) (Sigma_θ xt t) := rfl

lemma isGaussian_reverseTransitionMeasure
    (μ_θ : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d))
    (Sigma_θ : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℕ) (xt : EuclideanSpace ℝ (Fin d)) :
    IsGaussian (reverseTransitionMeasure μ_θ Sigma_θ t xt) := by
  rw [reverseTransitionMeasure]
  exact isGaussian_multivariateGaussian

lemma isProbabilityMeasure_reverseTransitionMeasure
    (μ_θ : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d))
    (Sigma_θ : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℕ) (xt : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (reverseTransitionMeasure μ_θ Sigma_θ t xt) := by
  rw [reverseTransitionMeasure_def]
  infer_instance

lemma integral_id_reverseTransitionMeasure
    (μ_θ : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d))
    (Sigma_θ : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℕ) (xt : EuclideanSpace ℝ (Fin d)) :
    ∫ x, x ∂(reverseTransitionMeasure μ_θ Sigma_θ t xt) = μ_θ xt t := by
  rw [reverseTransitionMeasure, integral_id_multivariateGaussian]

lemma covarianceBilin_reverseTransitionMeasure
    {μ_θ : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d)}
    {Sigma_θ : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℕ} {xt : EuclideanSpace ℝ (Fin d)} (hSigma : (Sigma_θ xt t).PosSemidef)
    (x y : EuclideanSpace ℝ (Fin d)) :
    covarianceBilin (reverseTransitionMeasure μ_θ Sigma_θ t xt) x y =
      x.ofLp ⬝ᵥ (Sigma_θ xt t *ᵥ y.ofLp) := by
  rw [reverseTransitionMeasure, covarianceBilin_multivariateGaussian hSigma]

lemma charFun_reverseTransitionMeasure
    {μ_θ : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d)}
    {Sigma_θ : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {t : ℕ} {xt : EuclideanSpace ℝ (Fin d)} (hSigma : (Sigma_θ xt t).PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    charFun (reverseTransitionMeasure μ_θ Sigma_θ t xt) x =
      Complex.exp (↑(inner ℝ x (μ_θ xt t)) * Complex.I -
        ↑(x.ofLp ⬝ᵥ Sigma_θ xt t *ᵥ x.ofLp) / 2) := by
  rw [reverseTransitionMeasure_def, charFun_multivariateGaussian hSigma]

end DiffusionProcesses

/-! ### RePaint and RePaint$^+$ Resampling Operators -/

section ResamplingOperators

variable {d k : ℕ}

/-- The closed-form optimal two-state DDPM weight matrix
$\boldsymbol{\theta}^* = \sqrt{1 - \beta} \mathbf{A}\mathbf{A}^T \in \mathbb{R}^{d \times d}$. -/
noncomputable def optimalTwoStateWeights (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt (1 - β) • (A * Aᵀ)

lemma optimalTwoStateWeights_def (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) :
    optimalTwoStateWeights A β = Real.sqrt (1 - β) • (A * Aᵀ) := rfl

/-- Renormalizing `optimalTwoStateWeights A β` by $(\sqrt{1 - \beta})^{-1}$ for $\beta < 1$
recovers the orthogonal projection matrix $\mathbf{A}\mathbf{A}^T$. -/
lemma inv_sqrt_smul_optimalTwoStateWeights (A : Matrix (Fin d) (Fin k) ℝ) {β : ℝ}
    (hβ : β < 1) :
    (Real.sqrt (1 - β))⁻¹ • optimalTwoStateWeights A β = A * Aᵀ := by
  have hpos : 0 < 1 - β := sub_pos.mpr hβ
  rw [optimalTwoStateWeights, smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), one_smul]

/-- The $L^2$ spectral operator norm of
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ equals
$\sqrt{1 - \beta}\|\mathbf{A}\mathbf{A}^T\|$. -/
lemma norm_optimalTwoStateWeights (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) :
    ‖optimalTwoStateWeights A β‖ = Real.sqrt (1 - β) * ‖A * Aᵀ‖ := by
  rw [optimalTwoStateWeights, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- For $\beta < 1$, the ratio $\|\boldsymbol{\theta}^*\| / \sqrt{1 - \beta}$ equals
$\|\mathbf{A}\mathbf{A}^T\|$. -/
lemma norm_optimalTwoStateWeights_div_sqrt (A : Matrix (Fin d) (Fin k) ℝ) {β : ℝ}
    (hβ : β < 1) :
    ‖optimalTwoStateWeights A β‖ / Real.sqrt (1 - β) = ‖A * Aᵀ‖ := by
  have hpos : 0 < 1 - β := sub_pos.mpr hβ
  rw [norm_optimalTwoStateWeights A β,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr hpos)]

/-- One resampling step of RePaint$^+$ with aligned transition matrix $\mathbf{W}$:
$\mathbf{x}_{\mathrm{prev}} \mapsto \mathbf{W}(\mathbf{D}(\mathbf{m})\mathbf{x}_{\mathrm{prev}} +
\mathbf{D}(\mathbf{1} - \mathbf{m})\overrightarrow{\mathbf{x}_0})$. -/
def repaintPlusStep (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True xPrev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matVecMul W (inpaintCombine m xPrev x0True)

lemma repaintPlusStep_def (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True xPrev : EuclideanSpace ℝ (Fin d)) :
    repaintPlusStep W m x0True xPrev =
      matVecMul (W * maskDiag m) xPrev +
        matVecMul (W * maskDiag (complMask m)) x0True := by
  simp [repaintPlusStep, inpaintCombine, matVecMul_add, matVecMul_mul]

/-- The $r$-step resampling trajectory $\overleftarrow{\mathbf{x}_0^r}$ starting from an initial
aligned reverse sample $\overleftarrow{\mathbf{x}_0^0} = \mathbf{x}_{\mathrm{init}}$ and applying
`repaintPlusStep W m x0True` for $r$ rounds. -/
def repaintPlusIter (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True xInit : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xInit
  | r + 1 => repaintPlusStep W m x0True (repaintPlusIter W m x0True xInit r)

@[simp]
lemma repaintPlusIter_zero (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True xInit : EuclideanSpace ℝ (Fin d)) :
    repaintPlusIter W m x0True xInit 0 = xInit := rfl

@[simp]
lemma repaintPlusIter_succ (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True xInit : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusIter W m x0True xInit (r + 1) =
      repaintPlusStep W m x0True (repaintPlusIter W m x0True xInit r) := rfl

/-- The two-state RePaint$^+$ output $\overleftarrow{\mathbf{x}_0^r}$ after $r$ resampling rounds
using the exact aligned DDPM transition matrix
$\frac{1}{\sqrt{1 - \beta}}\boldsymbol{\theta}^* = \mathbf{A}\mathbf{A}^T$ and initialized at
$\overleftarrow{\mathbf{x}_0^0} = \mathbf{A}\mathbf{A}^T \overleftarrow{\mathbf{x}_1}$. -/
def repaintPlusTwoState (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  repaintPlusIter (A * Aᵀ) m x0True (matVecMul (A * Aᵀ) x1Rev) r

@[simp]
lemma repaintPlusTwoState_zero (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) :
    repaintPlusTwoState A m x0True x1Rev 0 = matVecMul (A * Aᵀ) x1Rev := rfl

@[simp]
lemma repaintPlusTwoState_succ (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusTwoState A m x0True x1Rev (r + 1) =
      matVecMul (A * Aᵀ)
        (inpaintCombine m (repaintPlusTwoState A m x0True x1Rev r) x0True) := rfl

/-- The two-state RePaint$^+$ output $\overleftarrow{\mathbf{x}_0^r}$ after $r$ resampling rounds
with a $\delta$-approximate DDPM generator
$\hat{\boldsymbol{\theta}} = \boldsymbol{\theta}^* + \boldsymbol{\delta}\sqrt{1 - \beta}$, whose
aligned transition matrix is
$\frac{1}{\sqrt{1 - \beta}}\hat{\boldsymbol{\theta}} = \mathbf{A}\mathbf{A}^T +
\boldsymbol{\delta}$ and initial aligned sample is
$\overleftarrow{\mathbf{x}_0^0} = (\mathbf{A}\mathbf{A}^T + \boldsymbol{\delta})
\overleftarrow{\mathbf{x}_1}$. -/
def repaintPlusNoisyTwoState (A : Matrix (Fin d) (Fin k) ℝ)
    (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  repaintPlusIter (A * Aᵀ + δ) m x0True (matVecMul (A * Aᵀ + δ) x1Rev) r

@[simp]
lemma repaintPlusNoisyTwoState_zero (A : Matrix (Fin d) (Fin k) ℝ)
    (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) :
    repaintPlusNoisyTwoState A δ m x0True x1Rev 0 = matVecMul (A * Aᵀ + δ) x1Rev := rfl

@[simp]
lemma repaintPlusNoisyTwoState_succ (A : Matrix (Fin d) (Fin k) ℝ)
    (δ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusNoisyTwoState A δ m x0True x1Rev (r + 1) =
      matVecMul (A * Aᵀ + δ)
        (inpaintCombine m (repaintPlusNoisyTwoState A δ m x0True x1Rev r) x0True) := rfl

@[simp]
lemma repaintPlusNoisyTwoState_zero_perturbation (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusNoisyTwoState A 0 m x0True x1Rev r =
      repaintPlusTwoState A m x0True x1Rev r := by
  simp [repaintPlusNoisyTwoState, repaintPlusTwoState]

/-- One resampling step of baseline unaligned RePaint (`alg:repaint-inference-special` without the
drift-alignment lines): applies the unaligned trained DDPM matrix
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ and projects back onto the
known coordinates via `inpaintCombine`:
$\mathbf{x}_{\mathrm{prev}} \mapsto \mathbf{D}(\mathbf{m})(\boldsymbol{\theta}^*
\mathbf{x}_{\mathrm{prev}}) + \mathbf{D}(\mathbf{1} - \mathbf{m})\overrightarrow{\mathbf{x}_0}$. -/
noncomputable def baselineRepaintStep (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) (m : Fin d → ℝ)
    (x0True xPrev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  inpaintCombine m (matVecMul (optimalTwoStateWeights A β) xPrev) x0True

lemma baselineRepaintStep_def (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) (m : Fin d → ℝ)
    (x0True xPrev : EuclideanSpace ℝ (Fin d)) :
    baselineRepaintStep A β m x0True xPrev =
      inpaintCombine m (matVecMul (optimalTwoStateWeights A β) xPrev) x0True := rfl

/-- The baseline unaligned RePaint output $\overleftarrow{\bar{\mathbf{x}}_0^r}$ after $r$
resampling rounds (`alg:repaint-inference-special` without drift alignment, terminating on
`inpaintCombine`; `fig:repaint`, `fig:repaintplus`, Table 1). -/
noncomputable def baselineRepaintTwoState (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ)
    (m : Fin d → ℝ) (x0True x1Rev : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x1Rev
  | r + 1 => baselineRepaintStep A β m x0True (baselineRepaintTwoState A β m x0True x1Rev r)

@[simp]
lemma baselineRepaintTwoState_zero (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) :
    baselineRepaintTwoState A β m x0True x1Rev 0 = x1Rev := rfl

@[simp]
lemma baselineRepaintTwoState_succ (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    baselineRepaintTwoState A β m x0True x1Rev (r + 1) =
      inpaintCombine m
        (matVecMul (optimalTwoStateWeights A β)
          (baselineRepaintTwoState A β m x0True x1Rev r))
        x0True := rfl

/-- The `RePaint+RevSDE` output (`fig:repaint-sde`, Section B.2 lines 3435–3445, Table 1) after
$r$ resampling rounds: applies baseline unaligned RePaint followed by one final unaligned DDPM
reverse projection $\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ without the
$1 / \sqrt{1 - \beta}$ alignment factor. -/
noncomputable def repaintPlusRevSDETwoState (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ)
    (m : Fin d → ℝ) (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  repaintPlusIter (optimalTwoStateWeights A β) m x0True
    (matVecMul (optimalTwoStateWeights A β) x1Rev) r

lemma repaintPlusRevSDETwoState_def (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ)
    (m : Fin d → ℝ) (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusRevSDETwoState A β m x0True x1Rev r =
      repaintPlusIter (optimalTwoStateWeights A β) m x0True
        (matVecMul (optimalTwoStateWeights A β) x1Rev) r := rfl

/-- `RePaint+RevSDE` equals applying one final unaligned reverse DDPM step
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ to the output of baseline
RePaint (`baselineRepaintTwoState`). -/
lemma repaintPlusRevSDETwoState_eq_optimalWeights_baselineRepaint
    (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) (m : Fin d → ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusRevSDETwoState A β m x0True x1Rev r =
      matVecMul (optimalTwoStateWeights A β)
        (baselineRepaintTwoState A β m x0True x1Rev r) := by
  induction r with
  | zero => simp [repaintPlusRevSDETwoState]
  | succ r ih =>
    rw [repaintPlusRevSDETwoState_def, repaintPlusIter_succ, repaintPlusStep,
      ← repaintPlusRevSDETwoState_def, ih, baselineRepaintTwoState_succ]

end ResamplingOperators

end Papers.arxiv_2302_01217

end
