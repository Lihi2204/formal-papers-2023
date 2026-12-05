module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Damadi, Golnaz Moharrer, Mostafa
   Cham, "The Backpropagation algorithm for a math student", arXiv:2301.09977 (v1),
   https://arxiv.org/abs/2301.09977v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.EuclideanJacobian
public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelStructure

/-!
# Jacobian Operator, Euclidean Gradient, Chain Rule, and Vectorization

This module recalls the differential operators, vectorization convention, and fundamental
chain-rule decomposition of `arXiv:2301.09977v1` directly from the canonical Euclidean Jacobian
API `CalculusMatrix.*` in `PaperLib.Analysis.Calculus.EuclideanJacobian` (built on
`CalculusMatrix.euclideanJacobianMat` from
`PaperLib.Analysis.Calculus.JacobianHessian.Matrices`):

1. **Coordinate embeddings (`euclidOfFun`, `scalarEmbed`)**: recalls
   `CalculusMatrix.euclidOfFun`, `CalculusMatrix.scalarEmbed`, and `CalculusMatrix.scalarEmbedCLM`
   between `Fin n → ℝ`, `ℝ`, and `EuclideanSpace ℝ (Fin n)`.
2. **Jacobian matrix (`def:jacobian`) and Euclidean gradient (`def:gradient`)**: recalls
   `CalculusMatrix.euclideanJacobianMat` together with its `HasFDerivAt` characterization,
   constant/linearity rules, and row-wise gradient identity.
3. **Scalar-valued gradient identity (Section 3 Lemma) and `eq:GradientJacobian`**: recalls
   `CalculusMatrix.gradient_eq_euclideanJacobianMat_transpose`,
   `CalculusMatrix.gradient_comp_eq_euclideanJacobianMat_transpose_mulVec`, and
   `CalculusMatrix.gradient_loss_act_preAct_eq`.
4. **Column-major matrix vectorization (`Section 2 Notation`)**: recalls
   `CalculusMatrix.packWeightBias`, `CalculusMatrix.unpackWeight`, and
   `CalculusMatrix.unpackBias` (built on `Matrix.vecFin` and `Matrix.unvecFin` from
   `PaperLib.NumericalAnalysis.LinearAlgebra.HankelStructure`) as `packParams`,
   `unpackWeight`, and `unpackBias`.

## Main declarations

- `Papers.arxiv_2301_09977.euclidOfFun`, `Papers.arxiv_2301_09977.scalarEmbed`,
  `Papers.arxiv_2301_09977.scalarEmbedCLM`: coordinate embeddings (`CalculusMatrix.*` recalls).
- `Papers.arxiv_2301_09977.hasFDerivAt_jacobian_eq`,
  `Papers.arxiv_2301_09977.jacobian_const`, `Papers.arxiv_2301_09977.jacobian_add`,
  `Papers.arxiv_2301_09977.jacobian_smul`: `HasFDerivAt` characterization and linearity rules
  for `CalculusMatrix.euclideanJacobianMat`.
- `Papers.arxiv_2301_09977.gradient_apply_eq_fderiv`,
  `Papers.arxiv_2301_09977.jacobian_row_eq_gradient`,
  `Papers.arxiv_2301_09977.jacobian_scalarEmbed_comp_apply`,
  `Papers.arxiv_2301_09977.gradient_eq_jacobian_transpose`,
  `Papers.arxiv_2301_09977.gradient_comp_eq_jacobian_transpose_mulVec_gradient`,
  `Papers.arxiv_2301_09977.gradient_loss_act_preAct_eq`: Euclidean gradient, scalar
  Jacobian-transpose lemma, and `eq:GradientJacobian` chain rule on
  `CalculusMatrix.euclideanJacobianMat`.
- `Papers.arxiv_2301_09977.packParams`, `Papers.arxiv_2301_09977.unpackWeight`,
  `Papers.arxiv_2301_09977.unpackBias`: parameter packing recalls for
  `CalculusMatrix.packWeightBias`, `CalculusMatrix.unpackWeight`, and
  `CalculusMatrix.unpackBias`.

## Source correspondence

From `IJCNN2023_conference.tex` (`arXiv:2301.09977v1`):

- Section 2 (`Notation`, lines 163–172): `Matrix.vecFin`, `Matrix.unvecFin`, `packParams`,
  `unpackWeight`, `unpackBias`.
- Appendix A (`\label{def:jacobian}`, `definitions/jacobian_definition.tex:1-51`):
  `CalculusMatrix.euclideanJacobianMat`, `hasFDerivAt_jacobian_eq`, `jacobian_row_eq_gradient`.
- Appendix A (`\label{def:gradient}`, `definitions/gradient_definition.tex:1-14`):
  `gradient_apply_eq_fderiv`.
- Section 3 Lemma (`Jacobian and gradient of a scalar-valued function`, lines 209–227):
  `gradient_eq_jacobian_transpose`.
- Section 3 (`\label{eq:GradientJacobian}`, lines 253–335):
  `gradient_comp_eq_jacobian_transpose_mulVec_gradient`, `gradient_loss_act_preAct_eq`.

## Source notes

- In `definitions/gradient_definition.tex:2`, the prose writes $f:\mathbb{R}\to\mathbb{R}$
  before taking $\nabla f : \mathbb{R}^n \to \mathbb{R}^n$; `gradient_apply_eq_fderiv` and
  `gradient_eq_jacobian_transpose` formalize the intended domain `EuclideanSpace ℝ (Fin n)`.
-/

public section

namespace Papers.arxiv_2301_09977

open scoped Gradient Matrix

/-! ### Coordinate Embeddings into `EuclideanSpace ℝ (Fin n)` -/

section Embeddings

/-- Lift a coordinate vector `v : Fin n → ℝ` into `EuclideanSpace ℝ (Fin n)`. -/
abbrev euclidOfFun {n : ℕ} (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  CalculusMatrix.euclidOfFun v

lemma euclidOfFun_def {n : ℕ} (v : Fin n → ℝ) :
    euclidOfFun v = WithLp.toLp 2 v :=
  CalculusMatrix.euclidOfFun_def v

lemma euclidOfFun_ofLp {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (euclidOfFun v).ofLp i = v i :=
  CalculusMatrix.euclidOfFun_ofLp v i

lemma euclidOfFun_injective {n : ℕ} {u v : Fin n → ℝ} :
    euclidOfFun u = euclidOfFun v ↔ u = v :=
  CalculusMatrix.euclidOfFun_injective

/-- Embed a scalar `r : ℝ` as a `1`-dimensional Euclidean vector in `EuclideanSpace ℝ (Fin 1)`. -/
abbrev scalarEmbed (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  CalculusMatrix.scalarEmbed r

lemma scalarEmbed_def (r : ℝ) :
    scalarEmbed r = euclidOfFun fun _ : Fin 1 ↦ r :=
  CalculusMatrix.scalarEmbed_def r

lemma scalarEmbed_ofLp (r : ℝ) (i : Fin 1) :
    (scalarEmbed r).ofLp i = r :=
  CalculusMatrix.scalarEmbed_ofLp r i

/-- `scalarEmbed` as a continuous linear map `ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
noncomputable abbrev scalarEmbedCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  CalculusMatrix.scalarEmbedCLM

lemma scalarEmbedCLM_apply (r : ℝ) : scalarEmbedCLM r = scalarEmbed r :=
  CalculusMatrix.scalarEmbedCLM_apply r

lemma hasFDerivAt_scalarEmbed (r : ℝ) :
    HasFDerivAt scalarEmbed scalarEmbedCLM r :=
  CalculusMatrix.hasFDerivAt_scalarEmbed r

lemma differentiable_scalarEmbed : Differentiable ℝ scalarEmbed :=
  CalculusMatrix.differentiable_scalarEmbed

end Embeddings

/-! ### Jacobian Matrix Calculus Rules (`def:jacobian`) -/

section Jacobian

/-- Characterizing `CalculusMatrix.euclideanJacobianMat f x` via an explicit `HasFDerivAt`
witness `df`. -/
theorem hasFDerivAt_jacobian_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : HasFDerivAt f df x) :
    CalculusMatrix.euclideanJacobianMat f x =
      Matrix.of fun i j ↦ (df (EuclideanSpace.single j 1)).ofLp i :=
  CalculusMatrix.hasFDerivAt_euclideanJacobianMat_eq hf

/-- The Euclidean Jacobian matrix of a constant map is zero. -/
theorem jacobian_const {m n : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    CalculusMatrix.euclideanJacobianMat (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 :=
  CalculusMatrix.euclideanJacobianMat_const c x

/-- Additivity of `CalculusMatrix.euclideanJacobianMat` for differentiable maps. -/
theorem jacobian_add {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    CalculusMatrix.euclideanJacobianMat (fun u ↦ f u + g u) x =
      CalculusMatrix.euclideanJacobianMat f x + CalculusMatrix.euclideanJacobianMat g x :=
  CalculusMatrix.euclideanJacobianMat_add hf hg

/-- Scalar-multiplication linearity of `CalculusMatrix.euclideanJacobianMat`. -/
theorem jacobian_smul {m n : ℕ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    CalculusMatrix.euclideanJacobianMat (fun u ↦ c • f u) x =
      c • CalculusMatrix.euclideanJacobianMat f x :=
  CalculusMatrix.euclideanJacobianMat_smul c f x

end Jacobian

/-! ### Euclidean Gradient, Scalar Lemma, and `eq:GradientJacobian` Chain Rule -/

section GradientChainRule

/-- Coordinate `j` of the Euclidean gradient `∇ f x` equals the partial derivative
`fderiv ℝ f x (EuclideanSpace.single j 1)`. -/
theorem gradient_apply_eq_fderiv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∇ f x).ofLp j = fderiv ℝ f x (EuclideanSpace.single j 1) :=
  CalculusMatrix.gradient_apply_eq_fderiv f x j

/-- Row `i` of `CalculusMatrix.euclideanJacobianMat f x` equals the transpose of the Euclidean
gradient of the `i`-th component function `u ↦ (f u).ofLp i`. -/
theorem jacobian_row_eq_gradient {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (i : Fin m) (j : Fin n) :
    CalculusMatrix.euclideanJacobianMat f x i j =
      (∇ (fun u ↦ (f u).ofLp i) x).ofLp j :=
  CalculusMatrix.euclideanJacobianMat_row_eq_gradient hf i j

/-- **Section 3 Lemma (Jacobian and gradient of a scalar-valued function)**: for a scalar-valued
function `f : EuclideanSpace ℝ (Fin n) → ℝ`, the `1 × n` Jacobian matrix
`CalculusMatrix.euclideanJacobianMat (scalarEmbed ∘ f) x` has `(0, j)` entry `(∇ f x).ofLp j`,
so `(∇ f x).ofLp` equals `(CalculusMatrix.euclideanJacobianMat (scalarEmbed ∘ f) x)ᵀ` applied
to `(fun _ : Fin 1 ↦ 1)`. -/
theorem jacobian_scalarEmbed_comp_apply {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    CalculusMatrix.euclideanJacobianMat (scalarEmbed ∘ f) x 0 j = (∇ f x).ofLp j :=
  CalculusMatrix.euclideanJacobianMat_scalarEmbed_comp_apply hf j

/-- Column-vector form of the Section 3 Lemma:
`∇_x f(x) = (J_x f(x))ᵀ` realized via `CalculusMatrix.euclideanJacobianMat` and
matrix-vector multiplication on `(fun _ : Fin 1 ↦ 1)`. -/
theorem gradient_eq_jacobian_transpose {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    (∇ f x).ofLp =
      (CalculusMatrix.euclideanJacobianMat (scalarEmbed ∘ f) x)ᵀ.mulVec
        (fun _ : Fin 1 ↦ 1) :=
  CalculusMatrix.gradient_eq_euclideanJacobianMat_transpose hf

/-- **Equation (`eq:GradientJacobian`)**: for a parameter-to-preactivation map
`z : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)` differentiable at `θ` and a
preactivation-to-loss map `loss : EuclideanSpace ℝ (Fin m) → ℝ` differentiable at `z θ`,
`∇_θ (loss ∘ z)(θ) = (J_θ z(θ))ᵀ *ᵥ ∇_z loss(z(θ))`. -/
theorem gradient_comp_eq_jacobian_transpose_mulVec_gradient {p m : ℕ}
    {loss : EuclideanSpace ℝ (Fin m) → ℝ}
    {z : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin p)}
    (hloss : DifferentiableAt ℝ loss (z θ)) (hz : DifferentiableAt ℝ z θ) :
    (∇ (fun t ↦ loss (z t)) θ).ofLp =
      (CalculusMatrix.euclideanJacobianMat z θ)ᵀ.mulVec (∇ loss (z θ)).ofLp :=
  CalculusMatrix.gradient_comp_eq_euclideanJacobianMat_transpose_mulVec hloss hz

/-- **Equation (`eq:GradientJacobian`, 3-factor form)**: for a loss `ℓ y` composed with an
output activation `fL` and preactivation `zL θ`,
`∇_θ ℓ(y, f^[L](z^[L](θ))) = (J_θ z^[L](θ))ᵀ *ᵥ ∇_{z^[L]} ℓ(y, f^[L](z^[L](θ)))`. -/
theorem gradient_loss_act_preAct_eq {m k dL p : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)}
    {fL : EuclideanSpace ℝ (Fin dL) → EuclideanSpace ℝ (Fin k)}
    {zL : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin dL)}
    {θ : EuclideanSpace ℝ (Fin p)}
    (hℓ : DifferentiableAt ℝ (ℓ y) (fL (zL θ)))
    (hfL : DifferentiableAt ℝ fL (zL θ))
    (hzL : DifferentiableAt ℝ zL θ) :
    (∇ (fun t ↦ ℓ y (fL (zL t))) θ).ofLp =
      (CalculusMatrix.euclideanJacobianMat zL θ)ᵀ.mulVec
        (∇ (fun u ↦ ℓ y (fL u)) (zL θ)).ofLp :=
  CalculusMatrix.gradient_loss_act_preAct_eq hℓ hfL hzL

end GradientChainRule

/-! ### Layer Parameter Packing (`Section 2 Notation`) -/

section Vectorization

/-- Pack a weight matrix `W : Matrix (Fin dIn) (Fin dOut) ℝ` and bias vector `b : Fin dOut → ℝ`
into a single parameter vector `θ = [Vec(W)ᵀ, bᵀ]ᵀ ∈ EuclideanSpace ℝ (Fin (dOut * dIn + dOut))`,
using canonical column-major vectorization `Matrix.vecFin`. -/
abbrev packParams {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    EuclideanSpace ℝ (Fin (dOut * dIn + dOut)) :=
  CalculusMatrix.packWeightBias W b

lemma packParams_def {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    packParams W b = euclidOfFun (Fin.append (Matrix.vecFin W) b) :=
  CalculusMatrix.packWeightBias_def W b

/-- Extract the weight matrix `W : Matrix (Fin dIn) (Fin dOut) ℝ` from a packed parameter vector
`θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))` via `Matrix.unvecFin`. -/
abbrev unpackWeight (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    Matrix (Fin dIn) (Fin dOut) ℝ :=
  CalculusMatrix.unpackWeight dIn dOut θ

lemma unpackWeight_def (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    unpackWeight dIn dOut θ =
      Matrix.unvecFin dIn dOut fun k : Fin (dOut * dIn) ↦ θ.ofLp (Fin.castAdd dOut k) :=
  CalculusMatrix.unpackWeight_def dIn dOut θ

/-- Extract the bias vector `b : Fin dOut → ℝ` from a packed parameter vector
`θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))`. -/
abbrev unpackBias (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    Fin dOut → ℝ :=
  CalculusMatrix.unpackBias dIn dOut θ

lemma unpackBias_def (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    unpackBias dIn dOut θ = fun i : Fin dOut ↦ θ.ofLp (Fin.natAdd (dOut * dIn) i) :=
  CalculusMatrix.unpackBias_def dIn dOut θ

lemma unpackWeight_packParams {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    unpackWeight dIn dOut (packParams W b) = W :=
  CalculusMatrix.unpackWeight_packWeightBias W b

lemma unpackBias_packParams {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    unpackBias dIn dOut (packParams W b) = b :=
  CalculusMatrix.unpackBias_packWeightBias W b

lemma packParams_unpack {dIn dOut : ℕ}
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    packParams (unpackWeight dIn dOut θ) (unpackBias dIn dOut θ) = θ :=
  CalculusMatrix.packWeightBias_unpack θ

end Vectorization

end Papers.arxiv_2301_09977
