module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Striegel, Göran Kauermann, Jonas
   Biehler, "Weighted high dimensional data reduction of finite Element Features -- An
   Application on High Pressure of an Abdominal Aortic Aneurysm", arXiv:2305.03732 (v1),
   https://arxiv.org/abs/2305.03732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Shared Definitions for Weighted High-Dimensional Finite-Element Reduction

Core definitions and unfolding APIs for `arXiv:2305.03732v1` (`paper_arxiv.tex`), reusing
`SimpleGraph.lapMatrix`, `SimpleGraph.dist`, `Matrix.IsOrthonormalCols`, and
`Matrix.multilinearContract`.
-/

public section

namespace Papers.arxiv_2305_03732

open Finset Matrix SimpleGraph

section KernelWeightsDefs

variable {ι V : Type*}

/-- Empirical high-stress exceedance frequency
`f(s_j) = |{k ∈ S_train : q < Y k j}| / |S_train|`. -/
noncomputable def exceedanceFrequency
    (S_train : Finset ι) (Y : ι → V → ℝ) (q : ℝ) (j : V) : ℝ :=
  ((S_train.filter fun k ↦ q < Y k j).card : ℝ) / (S_train.card : ℝ)

theorem exceedanceFrequency_def (S_train : Finset ι) (Y : ι → V → ℝ) (q : ℝ) (j : V) :
    exceedanceFrequency S_train Y q j =
      ((S_train.filter fun k ↦ q < Y k j).card : ℝ) / (S_train.card : ℝ) := by
  delta exceedanceFrequency; rfl

variable (G : SimpleGraph V)

/-- Gaussian graph-geodesic kernel `K_σ(i, j) = exp(-dist_G(i, j)^2 / (2 * σ^2))`. -/
noncomputable def gaussianGraphKernel (σ : ℝ) (i j : V) : ℝ :=
  Real.exp (-((G.dist i j : ℝ) ^ 2) / (2 * σ ^ 2))

theorem gaussianGraphKernel_def (σ : ℝ) (i j : V) :
    gaussianGraphKernel G σ i j = Real.exp (-((G.dist i j : ℝ) ^ 2) / (2 * σ ^ 2)) := by
  delta gaussianGraphKernel; rfl

variable [Fintype V]

/-- Row sum `∑ l : V, K_σ(i, l)` normalizing the Nadaraya–Watson kernel smoothing matrix. -/
noncomputable def kernelRowSum (σ : ℝ) (i : V) : ℝ :=
  ∑ l : V, gaussianGraphKernel G σ i l

theorem kernelRowSum_def (σ : ℝ) (i : V) :
    kernelRowSum G σ i = ∑ l : V, gaussianGraphKernel G σ i l := by
  delta kernelRowSum; rfl

/-- Nadaraya–Watson kernel smoothing matrix `S(σ²)` with entries `K_σ(i, l) / ∑ r, K_σ(i, r)`. -/
noncomputable def kernelSmoothingMatrix (σ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i l ↦ gaussianGraphKernel G σ i l / kernelRowSum G σ i

theorem kernelSmoothingMatrix_def (σ : ℝ) :
    kernelSmoothingMatrix G σ =
      Matrix.of fun i l ↦ gaussianGraphKernel G σ i l / kernelRowSum G σ i := by
  delta kernelSmoothingMatrix; rfl

@[simp, grind =]
theorem kernelSmoothingMatrix_apply (σ : ℝ) (i l : V) :
    kernelSmoothingMatrix G σ i l = gaussianGraphKernel G σ i l / kernelRowSum G σ i := by
  delta kernelSmoothingMatrix; rfl

/-- Smoothed weight vector `w = S(σ²) *ᵥ f`. -/
noncomputable def smoothedWeights (σ : ℝ) (f : V → ℝ) : V → ℝ :=
  kernelSmoothingMatrix G σ *ᵥ f

theorem smoothedWeights_def (σ : ℝ) (f : V → ℝ) :
    smoothedWeights G σ f = kernelSmoothingMatrix G σ *ᵥ f := by
  delta smoothedWeights; rfl

@[simp, grind =]
theorem smoothedWeights_apply (σ : ℝ) (f : V → ℝ) (i : V) :
    smoothedWeights G σ f i = ∑ l : V, kernelSmoothingMatrix G σ i l * f l := by
  delta smoothedWeights; rfl

/-- Probability-simplex normalization `w j / ∑ i, w i`. -/
noncomputable def normalizedWeights (w : V → ℝ) (j : V) : ℝ :=
  w j / ∑ i : V, w i

theorem normalizedWeights_def (w : V → ℝ) (j : V) :
    normalizedWeights w j = w j / ∑ i : V, w i := by
  delta normalizedWeights; rfl

@[simp, grind =]
theorem normalizedWeights_apply (w : V → ℝ) (j : V) :
    normalizedWeights w j = w j / ∑ i : V, w i := by
  delta normalizedWeights; rfl

end KernelWeightsDefs

section GMRFPrecisionDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Intrinsic GMRF precision matrix `Q = G.lapMatrix ℝ`. -/
def gmrfPrecisionMatrix : Matrix V V ℝ := G.lapMatrix ℝ

theorem gmrfPrecisionMatrix_def : gmrfPrecisionMatrix G = G.lapMatrix ℝ := by
  delta gmrfPrecisionMatrix; rfl

/-- Diagonally regularized GMRF precision matrix `Q̃ = Q + ε • I`. -/
def regPrecisionMatrix (ε : ℝ) : Matrix V V ℝ :=
  gmrfPrecisionMatrix G + ε • (1 : Matrix V V ℝ)

theorem regPrecisionMatrix_def (ε : ℝ) :
    regPrecisionMatrix G ε = gmrfPrecisionMatrix G + ε • (1 : Matrix V V ℝ) := by
  delta regPrecisionMatrix; rfl

/-- Regularized GMRF covariance matrix `Σ = (Q + ε • I)⁻¹`. -/
noncomputable def gmrfCovarianceMatrix (ε : ℝ) : Matrix V V ℝ :=
  (regPrecisionMatrix G ε)⁻¹

theorem gmrfCovarianceMatrix_def (ε : ℝ) :
    gmrfCovarianceMatrix G ε = (regPrecisionMatrix G ε)⁻¹ := by
  delta gmrfCovarianceMatrix; rfl

/-- Entrywise square root diagonal matrix `W^{1/2} = diagonal (fun i ↦ √(w i))`. -/
noncomputable def sqrtWeightDiagonal {W : Type*} [DecidableEq W] (w : W → ℝ) : Matrix W W ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (w i)

theorem sqrtWeightDiagonal_def {W : Type*} [DecidableEq W] (w : W → ℝ) :
    sqrtWeightDiagonal w = Matrix.diagonal fun i ↦ Real.sqrt (w i) := by
  delta sqrtWeightDiagonal; rfl

end GMRFPrecisionDefs

section WeightedBasisDefs

variable {V P : Type*}

/-- Rank-one outer product `b * bᵀ`. -/
def rankOneProj (b : V → ℝ) : Matrix V V ℝ := Matrix.vecMulVec b b

theorem rankOneProj_def (b : V → ℝ) : rankOneProj b = Matrix.vecMulVec b b := by
  delta rankOneProj; rfl

@[simp, grind =]
theorem rankOneProj_apply (b : V → ℝ) (i j : V) : rankOneProj b i j = b i * b j := by
  delta rankOneProj; rfl

/-- Append a new basis column `b` to `B : Matrix V P ℝ`. -/
def appendBasisCol (B : Matrix V P ℝ) (b : V → ℝ) : Matrix V (P ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (B i) (fun _ ↦ b i) j

theorem appendBasisCol_def (B : Matrix V P ℝ) (b : V → ℝ) :
    appendBasisCol B b = Matrix.of fun i j ↦ Sum.elim (B i) (fun _ ↦ b i) j := by
  delta appendBasisCol; rfl

@[simp, grind =]
theorem appendBasisCol_inl (B : Matrix V P ℝ) (b : V → ℝ) (i : V) (g : P) :
    appendBasisCol B b i (Sum.inl g) = B i g := by
  delta appendBasisCol; rfl

@[simp, grind =]
theorem appendBasisCol_inr (B : Matrix V P ℝ) (b : V → ℝ) (i : V) :
    appendBasisCol B b i (Sum.inr ()) = b i := by
  delta appendBasisCol; rfl

variable [Fintype V] [DecidableEq V]

/-- Residual covariance matrix `Σ̃(b) = (I - b bᵀ) * S * (I - b bᵀ)`. -/
def residualCov (S : Matrix V V ℝ) (b : V → ℝ) : Matrix V V ℝ :=
  (1 - rankOneProj b) * S * (1 - rankOneProj b)

theorem residualCov_def (S : Matrix V V ℝ) (b : V → ℝ) :
    residualCov S b = (1 - rankOneProj b) * S * (1 - rankOneProj b) := by
  delta residualCov; rfl

/-- Simplified weighted risk objective `R(b) = tr(W S) - 2 bᵀ W S b + (bᵀ W b)(bᵀ S b)`. -/
def weightedRiskObj (w : V → ℝ) (S : Matrix V V ℝ) (b : V → ℝ) : ℝ :=
  (Matrix.diagonal w * S).trace - 2 * (b ⬝ᵥ ((Matrix.diagonal w * S) *ᵥ b)) +
    (b ⬝ᵥ (Matrix.diagonal w *ᵥ b)) * (b ⬝ᵥ (S *ᵥ b))

theorem weightedRiskObj_def (w : V → ℝ) (S : Matrix V V ℝ) (b : V → ℝ) :
    weightedRiskObj w S b =
      (Matrix.diagonal w * S).trace - 2 * (b ⬝ᵥ ((Matrix.diagonal w * S) *ᵥ b)) +
        (b ⬝ᵥ (Matrix.diagonal w *ᵥ b)) * (b ⬝ᵥ (S *ᵥ b)) := by
  delta weightedRiskObj; rfl

/-- Closed-form gradient `∇R(b) = -2(W S + S W) b + 2(bᵀ S b) W b + 2(bᵀ W b) S b`. -/
def weightedRiskGrad (w : V → ℝ) (S : Matrix V V ℝ) (b : V → ℝ) : V → ℝ :=
  (-2 : ℝ) • ((Matrix.diagonal w * S + S * Matrix.diagonal w) *ᵥ b) +
    (2 * (b ⬝ᵥ (S *ᵥ b))) • (Matrix.diagonal w *ᵥ b) +
    (2 * (b ⬝ᵥ (Matrix.diagonal w *ᵥ b))) • (S *ᵥ b)

theorem weightedRiskGrad_def (w : V → ℝ) (S : Matrix V V ℝ) (b : V → ℝ) :
    weightedRiskGrad w S b =
      (-2 : ℝ) • ((Matrix.diagonal w * S + S * Matrix.diagonal w) *ᵥ b) +
        (2 * (b ⬝ᵥ (S *ᵥ b))) • (Matrix.diagonal w *ᵥ b) +
        (2 * (b ⬝ᵥ (Matrix.diagonal w *ᵥ b))) • (S *ᵥ b) := by
  delta weightedRiskGrad; rfl

/-- Closed-form Hessian matrix `H_R(b)`. -/
def weightedRiskHess (w : V → ℝ) (S : Matrix V V ℝ) (b : V → ℝ) : Matrix V V ℝ :=
  (-2 : ℝ) • (Matrix.diagonal w * S + S * Matrix.diagonal w) +
    (2 * (b ⬝ᵥ (S *ᵥ b))) • Matrix.diagonal w +
    (2 * (b ⬝ᵥ (Matrix.diagonal w *ᵥ b))) • S +
    (4 : ℝ) • (Matrix.diagonal w * rankOneProj b * S) +
    (4 : ℝ) • (S * rankOneProj b * Matrix.diagonal w)

theorem weightedRiskHess_def (w : V → ℝ) (S : Matrix V V ℝ) (b : V → ℝ) :
    weightedRiskHess w S b =
      (-2 : ℝ) • (Matrix.diagonal w * S + S * Matrix.diagonal w) +
        (2 * (b ⬝ᵥ (S *ᵥ b))) • Matrix.diagonal w +
        (2 * (b ⬝ᵥ (Matrix.diagonal w *ᵥ b))) • S +
        (4 : ℝ) • (Matrix.diagonal w * rankOneProj b * S) +
        (4 : ℝ) • (S * rankOneProj b * Matrix.diagonal w) := by
  delta weightedRiskHess; rfl

/-- Deflated covariance matrix `S_p = (I - B Bᵀ) * S * (I - B Bᵀ)`. -/
def deflatedCov [Fintype P] (S : Matrix V V ℝ) (B : Matrix V P ℝ) : Matrix V V ℝ :=
  (1 - B * Bᵀ) * S * (1 - B * Bᵀ)

theorem deflatedCov_def [Fintype P] (S : Matrix V V ℝ) (B : Matrix V P ℝ) :
    deflatedCov S B = (1 - B * Bᵀ) * S * (1 - B * Bᵀ) := by
  delta deflatedCov; rfl

/-- Step-`p` residual covariance `Σ̃_p(b) = (I - b bᵀ)(I - B Bᵀ) S (I - B Bᵀ)(I - b bᵀ)`. -/
def stepResidualCov [Fintype P] (S : Matrix V V ℝ) (B : Matrix V P ℝ) (b : V → ℝ) : Matrix V V ℝ :=
  (1 - rankOneProj b) * (1 - B * Bᵀ) * S * (1 - B * Bᵀ) * (1 - rankOneProj b)

theorem stepResidualCov_def [Fintype P] (S : Matrix V V ℝ) (B : Matrix V P ℝ) (b : V → ℝ) :
    stepResidualCov S B b =
      (1 - rankOneProj b) * (1 - B * Bᵀ) * S * (1 - B * Bᵀ) * (1 - rankOneProj b) := by
  delta stepResidualCov; rfl

/-- Multilinear 4-way form `Q(b₁, b₂, b₃, b₄)` associated with `R(b) - tr(W S)` on the sphere. -/
def weightedQuarticForm (w : V → ℝ) (S : Matrix V V ℝ) (b₁ b₂ b₃ b₄ : V → ℝ) : ℝ :=
  -2 * (b₁ ⬝ᵥ b₂) * (b₃ ⬝ᵥ ((Matrix.diagonal w * S) *ᵥ b₄)) +
    (b₁ ⬝ᵥ (Matrix.diagonal w *ᵥ b₂)) * (b₃ ⬝ᵥ (S *ᵥ b₄))

theorem weightedQuarticForm_def (w : V → ℝ) (S : Matrix V V ℝ) (b₁ b₂ b₃ b₄ : V → ℝ) :
    weightedQuarticForm w S b₁ b₂ b₃ b₄ =
      -2 * (b₁ ⬝ᵥ b₂) * (b₃ ⬝ᵥ ((Matrix.diagonal w * S) *ᵥ b₄)) +
        (b₁ ⬝ᵥ (Matrix.diagonal w *ᵥ b₂)) * (b₃ ⬝ᵥ (S *ᵥ b₄)) := by
  delta weightedQuarticForm; rfl

/-- Four-way tensor `T = -4 I ⊗ (W S + S W) - 4 (W S + S W) ⊗ I + 4 W ⊗ S + 4 S ⊗ W`. -/
def weightedRiskTensor (w : V → ℝ) (S : Matrix V V ℝ) (idx : Fin 4 → V) : ℝ :=
  let M := Matrix.diagonal w * S + S * Matrix.diagonal w;
  -4 * (1 : Matrix V V ℝ) (idx 0) (idx 1) * M (idx 2) (idx 3) -
    4 * M (idx 0) (idx 1) * (1 : Matrix V V ℝ) (idx 2) (idx 3) +
    4 * Matrix.diagonal w (idx 0) (idx 1) * S (idx 2) (idx 3) +
    4 * S (idx 0) (idx 1) * Matrix.diagonal w (idx 2) (idx 3)

theorem weightedRiskTensor_def (w : V → ℝ) (S : Matrix V V ℝ) (idx : Fin 4 → V) :
    weightedRiskTensor w S idx =
      (let M := Matrix.diagonal w * S + S * Matrix.diagonal w;
      -4 * (1 : Matrix V V ℝ) (idx 0) (idx 1) * M (idx 2) (idx 3) -
        4 * M (idx 0) (idx 1) * (1 : Matrix V V ℝ) (idx 2) (idx 3) +
        4 * Matrix.diagonal w (idx 0) (idx 1) * S (idx 2) (idx 3) +
        4 * S (idx 0) (idx 1) * Matrix.diagonal w (idx 2) (idx 3)) := by
  delta weightedRiskTensor; rfl

end WeightedBasisDefs

section MultifidelityDefs

/-- Theoretical weighted compression error ratio `r_comp = tr(W * S_p) / tr(W * S)`. -/
noncomputable def theoreticalErrorRatio {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (w : V → ℝ) (S : Matrix V V ℝ) (B : Matrix V P ℝ) : ℝ :=
  (Matrix.diagonal w * deflatedCov S B).trace / (Matrix.diagonal w * S).trace

theorem theoreticalErrorRatio_def {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (w : V → ℝ) (S : Matrix V V ℝ) (B : Matrix V P ℝ) :
    theoreticalErrorRatio w S B =
      (Matrix.diagonal w * deflatedCov S B).trace / (Matrix.diagonal w * S).trace := by
  delta theoreticalErrorRatio; rfl

/-- Contained information `i_c = 1 - r_comp`. -/
noncomputable def containedInformation {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (w : V → ℝ) (S : Matrix V V ℝ) (B : Matrix V P ℝ) : ℝ :=
  1 - theoreticalErrorRatio w S B

theorem containedInformation_def {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (w : V → ℝ) (S : Matrix V V ℝ) (B : Matrix V P ℝ) :
    containedInformation w S B = 1 - theoreticalErrorRatio w S B := by
  delta containedInformation; rfl

/-- Low-fidelity latent encoding `u_x = B_xᵀ *ᵥ x`. -/
def lowFidEncode {Vx Px : Type*} [Fintype Vx] (Bx : Matrix Vx Px ℝ) (x : Vx → ℝ) : Px → ℝ :=
  Bxᵀ *ᵥ x

theorem lowFidEncode_def {Vx Px : Type*} [Fintype Vx] (Bx : Matrix Vx Px ℝ) (x : Vx → ℝ) :
    lowFidEncode Bx x = Bxᵀ *ᵥ x := by
  delta lowFidEncode; rfl

/-- High-fidelity reconstruction `ỹ = B_y *ᵥ u_y`. -/
def highFidDecode {Vy Py : Type*} [Fintype Py] (By : Matrix Vy Py ℝ) (uy : Py → ℝ) : Vy → ℝ :=
  By *ᵥ uy

theorem highFidDecode_def {Vy Py : Type*} [Fintype Py] (By : Matrix Vy Py ℝ) (uy : Py → ℝ) :
    highFidDecode By uy = By *ᵥ uy := by
  delta highFidDecode; rfl

/-- Multi-fidelity low-to-high prediction map `ỹ = B_y *ᵥ reg(B_xᵀ *ᵥ x)`. -/
def multifidelityPredict {Vx Vy Px Py : Type*} [Fintype Vx] [Fintype Py]
    (Bx : Matrix Vx Px ℝ) (By : Matrix Vy Py ℝ)
    (reg : (Px → ℝ) → (Py → ℝ)) (x : Vx → ℝ) : Vy → ℝ :=
  highFidDecode By (reg (lowFidEncode Bx x))

theorem multifidelityPredict_def {Vx Vy Px Py : Type*} [Fintype Vx] [Fintype Py]
    (Bx : Matrix Vx Px ℝ) (By : Matrix Vy Py ℝ)
    (reg : (Px → ℝ) → (Py → ℝ)) (x : Vx → ℝ) :
    multifidelityPredict Bx By reg x = highFidDecode By (reg (lowFidEncode Bx x)) := by
  delta multifidelityPredict; rfl

/-- Orthogonal projection onto the column span of `B_y`: `ŷ = B_y *ᵥ (B_yᵀ *ᵥ y)`. -/
def orthProject {Vy Py : Type*} [Fintype Vy] [Fintype Py]
    (By : Matrix Vy Py ℝ) (y : Vy → ℝ) : Vy → ℝ :=
  By *ᵥ (Byᵀ *ᵥ y)

theorem orthProject_def {Vy Py : Type*} [Fintype Vy] [Fintype Py]
    (By : Matrix Vy Py ℝ) (y : Vy → ℝ) :
    orthProject By y = By *ᵥ (Byᵀ *ᵥ y) := by
  delta orthProject; rfl

/-- Test-set indices where high-fidelity stress at vertex `j` exceeds threshold `q`. -/
noncomputable def exceedanceSet {ι Vy : Type*} (S_test : Finset ι) (Y : ι → Vy → ℝ)
    (q : ℝ) (j : Vy) : Finset ι :=
  S_test.filter fun k ↦ q < Y k j

theorem exceedanceSet_def {ι Vy : Type*} (S_test : Finset ι) (Y : ι → Vy → ℝ)
    (q : ℝ) (j : Vy) :
    exceedanceSet S_test Y q j = S_test.filter fun k ↦ q < Y k j := by
  delta exceedanceSet; rfl

/-- Empirical mean squared error over high-stress exceedances `{k ∈ S_test : q < Y k j}`. -/
noncomputable def empiricalExceedanceMSE {ι Vy : Type*} (S_test : Finset ι)
    (Y Yhat : ι → Vy → ℝ) (q : ℝ) (j : Vy) : ℝ :=
  (∑ k ∈ exceedanceSet S_test Y q j, (Y k j - Yhat k j) ^ 2) /
    ((exceedanceSet S_test Y q j).card : ℝ)

theorem empiricalExceedanceMSE_def {ι Vy : Type*} (S_test : Finset ι)
    (Y Yhat : ι → Vy → ℝ) (q : ℝ) (j : Vy) :
    empiricalExceedanceMSE S_test Y Yhat q j =
      (∑ k ∈ exceedanceSet S_test Y q j, (Y k j - Yhat k j) ^ 2) /
        ((exceedanceSet S_test Y q j).card : ℝ) := by
  delta empiricalExceedanceMSE; rfl

/-- Empirical high-stress basis compression error `e_comp(s_j)`. -/
noncomputable def empiricalCompressionError {ι Vy Py : Type*} [Fintype Vy] [Fintype Py]
    (S_test : Finset ι) (Y : ι → Vy → ℝ) (By : Matrix Vy Py ℝ) (q : ℝ) (j : Vy) : ℝ :=
  empiricalExceedanceMSE S_test Y (fun k ↦ orthProject By (Y k)) q j

theorem empiricalCompressionError_def {ι Vy Py : Type*} [Fintype Vy] [Fintype Py]
    (S_test : Finset ι) (Y : ι → Vy → ℝ) (By : Matrix Vy Py ℝ) (q : ℝ) (j : Vy) :
    empiricalCompressionError S_test Y By q j =
      empiricalExceedanceMSE S_test Y (fun k ↦ orthProject By (Y k)) q j := by
  delta empiricalCompressionError; rfl

/-- Empirical high-stress multi-fidelity prediction error `e_pred(s_j)`. -/
noncomputable def empiricalPredictionError {ι Vx Vy Px Py : Type*} [Fintype Vx] [Fintype Py]
    (S_test : Finset ι) (X : ι → Vx → ℝ) (Y : ι → Vy → ℝ)
    (Bx : Matrix Vx Px ℝ) (By : Matrix Vy Py ℝ)
    (reg : (Px → ℝ) → (Py → ℝ)) (q : ℝ) (j : Vy) : ℝ :=
  empiricalExceedanceMSE S_test Y (fun k ↦ multifidelityPredict Bx By reg (X k)) q j

theorem empiricalPredictionError_def {ι Vx Vy Px Py : Type*} [Fintype Vx] [Fintype Py]
    (S_test : Finset ι) (X : ι → Vx → ℝ) (Y : ι → Vy → ℝ)
    (Bx : Matrix Vx Px ℝ) (By : Matrix Vy Py ℝ)
    (reg : (Px → ℝ) → (Py → ℝ)) (q : ℝ) (j : Vy) :
    empiricalPredictionError S_test X Y Bx By reg q j =
      empiricalExceedanceMSE S_test Y (fun k ↦ multifidelityPredict Bx By reg (X k)) q j := by
  delta empiricalPredictionError; rfl

end MultifidelityDefs

end Papers.arxiv_2305_03732
