module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v2), https://arxiv.org/abs/2310.12680v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.InnerProductSpace.WeightedProjection
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Multi-Head Self-Attention Optimization and Generalization

Core parameter spaces, matrix norms, single-head and multi-head softmax attention models,
logistic empirical and population risks, gradient-descent iterates, curvature envelopes, and
bounded-data / realizability / good-initialization predicates for `arXiv:2310.12680v2`.

## Main declarations

* `SingleHeadSpace`, `MultiHeadSpace`: Euclidean parameter spaces $\mathbb{R}^{dT + d^2}$ and
  $\mathbb{R}^{H(dT + d^2)}$ equipped with standard Euclidean/Frobenius inner products.
* `softmaxVec`, `softmaxJac`, `rowSoftmax`: Softmax vector map $\boldsymbol{\varphi}$, Jacobian
  matrix $\boldsymbol{\varphi}'$, and row-wise matrix softmax.
* `singleHeadAttn`, `multiHeadAttn`, `linearAttnModel`: Single-head attention model
  $\Phi(\mathbf{X}; \boldsymbol{\theta})$, multi-head model
  $\widetilde{\Phi}(\mathbf{X}; \widetilde{\boldsymbol{\theta}})$, and linear baseline
  $\Phi_{\mathrm{lin}}$.
* `logisticLoss`, `empiricalRisk`, `looEmpiricalRisk`, `testLoss`, `gdIterate`, `looGdIterate`:
  Logistic loss, empirical and leave-one-out risks, population risk, and GD trajectories.
* `beta1`, `beta2`, `beta3`, `alphaSmooth`, `rhoSmooth`, `tildeBeta1`, `tildeBeta2`, `tildeBeta3`:
  Self-boundedness, smoothness, and weak-convexity functions.
* `IsBoundedTokenPair`, `IsBoundedSampleSet`, `IsBoundedDistribution`, `IsNearInitRealizable`,
  `IsGoodInitialization`: Data boundedness, realizability, and good initialization conditions.

## Source correspondence

* `setup.tex`: Preliminaries, Eq. (`eq:single-head attn`),
  Eq. (`eq:SA model`), empirical/test risk, and gradient descent update.
* `model_gradient_bounds.tex`: Assumption (`ass:features`) and
  $\beta_1, \beta_2, \beta_3$ in Corollary (`coro:objective gradient/hessian_mainbody`).
* `general_train_gen_results.tex`: Assumption (`ass:NNR`) and
  Definition (`def:good init`).

## Formalization Notes

None in definitions; see companion proof modules and `README.md#formalization-notes` for statement
discrepancies.
-/

public section

namespace Papers.arxiv_2310_12680

open scoped BigOperators InnerProductSpace Matrix NNReal
open MeasureTheory

/-! ### 1. Matrix Rows, Columns, Norms, and Softmax Operators -/

/-- The $t$-th row of a token matrix $\mathbf{X} \in \mathbb{R}^{T \times d}$ viewed as a vector
in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def tokenRow {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (t : Fin T) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (X t)

lemma tokenRow_def {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (t : Fin T) :
    tokenRow X t = WithLp.toLp 2 (X t) := by rfl

@[simp]
lemma tokenRow_apply {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (t : Fin T) (j : Fin d) :
    (tokenRow X t).ofLp j = X t j := by rfl

/-- Frobenius inner product $\langle A, B \rangle_F = \sum_{i,j} A_{i,j} B_{i,j}$ of real
matrices. -/
def matFrobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

lemma matFrobInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matFrobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rfl

/-- Frobenius norm $\|A\|_F = \sqrt{\sum_{i,j} A_{i,j}^2}$ of a real matrix. -/
noncomputable def matFrobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2)

lemma matFrobNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matFrobNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by rfl

/-- Row-wise maximum Euclidean norm $\|\mathbf{A}\|_{2,\infty} = \max_{i} \|\mathbf{A}_{i,:}\|_2$.
Equals $0$ when $m = 0$. -/
noncomputable def matNormTwoInfty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun i : Fin m ↦ ‖tokenRow A i‖₊)

lemma matNormTwoInfty_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matNormTwoInfty A = NNReal.toReal (Finset.univ.sup fun i : Fin m ↦ ‖tokenRow A i‖₊) := by rfl

/-- Column-wise maximum Euclidean norm $\|\mathbf{A}\|_{1,2} = \max_{j} \|\mathbf{A}_{:,j}\|_2$. -/
noncomputable def matNormOneTwo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  matNormTwoInfty Aᵀ

lemma matNormOneTwo_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matNormOneTwo A = matNormTwoInfty Aᵀ := by rfl

/-- Maximum entrywise magnitude $\|\mathbf{A}\|_{1,\infty} = \max_j \|\mathbf{A}_{:,j}\|_\infty =
\max_{i,j} |A_{i,j}|$. Equals $0$ when $m = 0$ or $n = 0$. -/
noncomputable def matNormOneInfty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖₊)

lemma matNormOneInfty_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matNormOneInfty A =
      NNReal.toReal (Finset.univ.sup fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖₊) := by rfl

/-- Infinity norm $\|\mathbf{v}\|_\infty = \max_t |v_t|$ of a vector in $\mathbb{R}^T$. -/
noncomputable def vecNormInfty {T : ℕ} (v : Fin T → ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun t : Fin T ↦ ‖v t‖₊)

lemma vecNormInfty_def {T : ℕ} (v : Fin T → ℝ) :
    vecNormInfty v = NNReal.toReal (Finset.univ.sup fun t : Fin T ↦ ‖v t‖₊) := by rfl

/-- Softmax map $\boldsymbol{\varphi} : \mathbb{R}^T \to \mathbb{R}^T$ defined via
`Finset.univ.softmax`. -/
noncomputable def softmaxVec {T : ℕ} (v : Fin T → ℝ) : Fin T → ℝ :=
  Finset.univ.softmax v

lemma softmaxVec_def {T : ℕ} (v : Fin T → ℝ) :
    softmaxVec v = Finset.univ.softmax v := by rfl

@[simp]
lemma softmaxVec_apply {T : ℕ} (v : Fin T → ℝ) (t : Fin T) :
    softmaxVec v t = Real.exp (v t) / ∑ τ : Fin T, Real.exp (v τ) :=
  Finset.softmax_apply Finset.univ v t

/-- Softmax Jacobian matrix $\boldsymbol{\varphi}'(\mathbf{v}) =
\mathrm{diag}(\boldsymbol{\varphi}(\mathbf{v})) - \boldsymbol{\varphi}(\mathbf{v})
\boldsymbol{\varphi}(\mathbf{v})^\top \in \mathbb{R}^{T \times T}$. -/
noncomputable def softmaxJac {T : ℕ} (v : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal (softmaxVec v) - Matrix.vecMulVec (softmaxVec v) (softmaxVec v)

lemma softmaxJac_def {T : ℕ} (v : Fin T → ℝ) :
    softmaxJac v =
      Matrix.diagonal (softmaxVec v) - Matrix.vecMulVec (softmaxVec v) (softmaxVec v) := by rfl

@[simp]
lemma softmaxJac_apply {T : ℕ} (v : Fin T → ℝ) (t τ : Fin T) :
    softmaxJac v t τ =
      (if t = τ then softmaxVec v t else 0) - softmaxVec v t * softmaxVec v τ := by
  simp [softmaxJac, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Row-wise softmax of a matrix $\mathbf{G} \in \mathbb{R}^{T \times T}$. -/
noncomputable def rowSoftmax {T : ℕ} (G : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun t τ ↦ softmaxVec (G t) τ

lemma rowSoftmax_def {T : ℕ} (G : Matrix (Fin T) (Fin T) ℝ) :
    rowSoftmax G = Matrix.of fun t τ ↦ softmaxVec (G t) τ := by rfl

@[simp]
lemma rowSoftmax_apply {T : ℕ} (G : Matrix (Fin T) (Fin T) ℝ) (t τ : Fin T) :
    rowSoftmax G t τ = softmaxVec (G t) τ := by rfl

/-! ### 2. Single-Head and Multi-Head Parameter Spaces & Attention Models -/

/-- Index type `(Fin T × Fin d) ⊕ (Fin d × Fin d)` for single-head parameters
$\boldsymbol{\theta}_h = \mathrm{concat}(\mathbf{U}_h, \mathbf{W}_h) \in \mathbb{R}^{dT + d^2}$. -/
abbrev SingleHeadIdx (T d : ℕ) : Type := (Fin T × Fin d) ⊕ (Fin d × Fin d)

/-- Single-head parameter space $\mathbb{R}^{dT + d^2}$ with canonical Euclidean norm and inner
product. -/
abbrev SingleHeadSpace (T d : ℕ) : Type := EuclideanSpace ℝ (SingleHeadIdx T d)

/-- Multi-head parameter index `Fin H × SingleHeadIdx T d`. -/
abbrev MultiHeadIdx (H T d : ℕ) : Type := Fin H × SingleHeadIdx T d

/-- Multi-head parameter space $\mathbb{R}^{H(dT + d^2)}$ with canonical Euclidean norm and inner
product. -/
abbrev MultiHeadSpace (H T d : ℕ) : Type := EuclideanSpace ℝ (MultiHeadIdx H T d)

/-- Extract the linear projection matrix $\mathbf{U} \in \mathbb{R}^{T \times d}$ from single-head
parameters $\boldsymbol{\theta}$. -/
def projU {T d : ℕ} (θ : SingleHeadSpace T d) : Matrix (Fin T) (Fin d) ℝ :=
  Matrix.of fun t j ↦ θ.ofLp (Sum.inl (t, j))

lemma projU_def {T d : ℕ} (θ : SingleHeadSpace T d) :
    projU θ = Matrix.of fun t j ↦ θ.ofLp (Sum.inl (t, j)) := by rfl

@[simp]
lemma projU_apply {T d : ℕ} (θ : SingleHeadSpace T d) (t : Fin T) (j : Fin d) :
    projU θ t j = θ.ofLp (Sum.inl (t, j)) := by rfl

/-- Extract the key-query weight matrix $\mathbf{W} \in \mathbb{R}^{d \times d}$ from single-head
parameters $\boldsymbol{\theta}$. -/
def projW {T d : ℕ} (θ : SingleHeadSpace T d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ θ.ofLp (Sum.inr (i, j))

lemma projW_def {T d : ℕ} (θ : SingleHeadSpace T d) :
    projW θ = Matrix.of fun i j ↦ θ.ofLp (Sum.inr (i, j)) := by rfl

@[simp]
lemma projW_apply {T d : ℕ} (θ : SingleHeadSpace T d) (i j : Fin d) :
    projW θ i j = θ.ofLp (Sum.inr (i, j)) := by rfl

/-- Bundle $(\mathbf{U}, \mathbf{W}) \in \mathbb{R}^{T \times d} \times \mathbb{R}^{d \times d}$
into a single-head parameter vector $\boldsymbol{\theta} = \mathrm{concat}(\mathbf{U}, \mathbf{W})
\in \mathbb{R}^{dT + d^2}$. -/
noncomputable def mkHeadParam {T d : ℕ} (U : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : SingleHeadSpace T d :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl (t, j) => U t j
    | Sum.inr (i, j) => W i j

lemma mkHeadParam_def {T d : ℕ} (U : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    mkHeadParam U W = WithLp.toLp 2 fun idx ↦ match idx with
      | Sum.inl (t, j) => U t j
      | Sum.inr (i, j) => W i j := by rfl

@[simp]
lemma mkHeadParam_apply_inl {T d : ℕ} (U : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (t : Fin T) (j : Fin d) :
    (mkHeadParam U W).ofLp (Sum.inl (t, j)) = U t j := by rfl

@[simp]
lemma mkHeadParam_apply_inr {T d : ℕ} (U : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (mkHeadParam U W).ofLp (Sum.inr (i, j)) = W i j := by rfl

@[simp]
lemma projU_mkHeadParam {T d : ℕ} (U : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    projU (mkHeadParam U W) = U := by
  ext t j; rfl

@[simp]
lemma projW_mkHeadParam {T d : ℕ} (U : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    projW (mkHeadParam U W) = W := by
  ext i j; rfl

@[simp]
lemma mkHeadParam_projU_projW {T d : ℕ} (θ : SingleHeadSpace T d) :
    mkHeadParam (projU θ) (projW θ) = θ := by
  ext idx; rcases idx with ⟨t, j⟩ | ⟨i, j⟩ <;> rfl

@[simp]
lemma mkHeadParam_zero {T d : ℕ} : mkHeadParam (0 : Matrix (Fin T) (Fin d) ℝ) 0 = 0 := by
  ext idx; rcases idx with ⟨t, j⟩ | ⟨i, j⟩ <;> rfl

lemma inner_mkHeadParam {T d : ℕ} (U₁ U₂ : Matrix (Fin T) (Fin d) ℝ)
    (W₁ W₂ : Matrix (Fin d) (Fin d) ℝ) :
    ⟪mkHeadParam U₁ W₁, mkHeadParam U₂ W₂⟫_ℝ = matFrobInner U₁ U₂ + matFrobInner W₁ W₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, star_trivial, mkHeadParam, matFrobInner]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma matFrobNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matFrobNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [matFrobNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma norm_sq_mkHeadParam {T d : ℕ} (U : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖mkHeadParam U W‖ ^ 2 = matFrobNorm U ^ 2 + matFrobNorm W ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkHeadParam, matFrobNorm_sq, matFrobNorm_sq]
  simp only [matFrobInner_def, sq]

/-- Extract the $h$-th head parameter $\boldsymbol{\theta}_h \in \mathbb{R}^{dT + d^2}$ from a
multi-head parameter $\widetilde{\boldsymbol{\theta}} \in \mathbb{R}^{H(dT + d^2)}$. -/
noncomputable def headSlice {H T d : ℕ} (θ : MultiHeadSpace H T d) (h : Fin H) :
    SingleHeadSpace T d :=
  WithLp.toLp 2 fun idx ↦ θ.ofLp (h, idx)

lemma headSlice_def {H T d : ℕ} (θ : MultiHeadSpace H T d) (h : Fin H) :
    headSlice θ h = WithLp.toLp 2 fun idx ↦ θ.ofLp (h, idx) := by rfl

@[simp]
lemma headSlice_apply {H T d : ℕ} (θ : MultiHeadSpace H T d) (h : Fin H)
    (idx : SingleHeadIdx T d) :
    (headSlice θ h).ofLp idx = θ.ofLp (h, idx) := by rfl

/-- Concatenate $H$ single-head parameter vectors into a multi-head parameter vector
$\widetilde{\boldsymbol{\theta}} = \mathrm{concat}(\boldsymbol{\theta}_1, \dots,
\boldsymbol{\theta}_H)$. -/
noncomputable def concatHeads {H T d : ℕ} (θs : Fin H → SingleHeadSpace T d) :
    MultiHeadSpace H T d :=
  WithLp.toLp 2 fun p ↦ (θs p.1).ofLp p.2

lemma concatHeads_def {H T d : ℕ} (θs : Fin H → SingleHeadSpace T d) :
    concatHeads θs = WithLp.toLp 2 fun p ↦ (θs p.1).ofLp p.2 := by rfl

@[simp]
lemma headSlice_concatHeads {H T d : ℕ} (θs : Fin H → SingleHeadSpace T d) (h : Fin H) :
    headSlice (concatHeads θs) h = θs h := by
  ext idx; rfl

@[simp]
lemma concatHeads_headSlice {H T d : ℕ} (θ : MultiHeadSpace H T d) :
    concatHeads (headSlice θ) = θ := by
  ext ⟨h, idx⟩; rfl

@[simp]
lemma headSlice_zero {H T d : ℕ} (h : Fin H) :
    headSlice (0 : MultiHeadSpace H T d) h = 0 := by
  ext idx; rfl

lemma headSlice_add {H T d : ℕ} (θ₁ θ₂ : MultiHeadSpace H T d) (h : Fin H) :
    headSlice (θ₁ + θ₂) h = headSlice θ₁ h + headSlice θ₂ h := by
  ext idx; rfl

lemma headSlice_sub {H T d : ℕ} (θ₁ θ₂ : MultiHeadSpace H T d) (h : Fin H) :
    headSlice (θ₁ - θ₂) h = headSlice θ₁ h - headSlice θ₂ h := by
  ext idx; rfl

lemma headSlice_smul {H T d : ℕ} (c : ℝ) (θ : MultiHeadSpace H T d) (h : Fin H) :
    headSlice (c • θ) h = c • headSlice θ h := by
  ext idx; rfl

lemma inner_multiHead_eq_sum {H T d : ℕ} (θ₁ θ₂ : MultiHeadSpace H T d) :
    ⟪θ₁, θ₂⟫_ℝ = ∑ h : Fin H, ⟪headSlice θ₁ h, headSlice θ₂ h⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rfl

lemma norm_sq_multiHead_eq_sum {H T d : ℕ} (θ : MultiHeadSpace H T d) :
    ‖θ‖ ^ 2 = ∑ h : Fin H, ‖headSlice θ h‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_multiHead_eq_sum]

/-- Mixed $(2, \infty)$ head norm $\|\widetilde{\boldsymbol{\theta}}\|_{2,\infty} = \max_{h \in [H]}
\|\boldsymbol{\theta}_h\|_2$. -/
noncomputable def maxHeadNorm {H T d : ℕ} (θ : MultiHeadSpace H T d) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun h : Fin H ↦ ‖headSlice θ h‖₊)

lemma maxHeadNorm_def {H T d : ℕ} (θ : MultiHeadSpace H T d) :
    maxHeadNorm θ = NNReal.toReal (Finset.univ.sup fun h : Fin H ↦ ‖headSlice θ h‖₊) := by rfl

/-- Tighter headwise projection norm $\max_{h \in [H]} \|\mathbf{U}_h\|_F$ used in Appendix B. -/
noncomputable def maxHeadUNorm {H T d : ℕ} (θ : MultiHeadSpace H T d) : ℝ :=
  NNReal.toReal
    (Finset.univ.sup fun h : Fin H ↦ Real.toNNReal (matFrobNorm (projU (headSlice θ h))))

lemma maxHeadUNorm_def {H T d : ℕ} (θ : MultiHeadSpace H T d) :
    maxHeadUNorm θ = NNReal.toReal
      (Finset.univ.sup fun h : Fin H ↦ Real.toNNReal (matFrobNorm (projU (headSlice θ h)))) := by
  rfl

/-- Token-to-token single-head self-attention layer $\mathrm{ATTN}(\mathbf{X}; \mathbf{W}_Q,
\mathbf{W}_K, \mathbf{W}_V) = \boldsymbol{\varphi}(\mathbf{X} \mathbf{W}_Q \mathbf{W}_K^\top
\mathbf{X}^\top) \mathbf{X} \mathbf{W}_V \in \mathbb{R}^{T \times d_v}$. -/
noncomputable def attnLayer {T d dh dv : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (WQ WK : Matrix (Fin d) (Fin dh) ℝ) (WV : Matrix (Fin d) (Fin dv) ℝ) :
    Matrix (Fin T) (Fin dv) ℝ :=
  rowSoftmax (X * WQ * WKᵀ * Xᵀ) * X * WV

lemma attnLayer_def {T d dh dv : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (WQ WK : Matrix (Fin d) (Fin dh) ℝ) (WV : Matrix (Fin d) (Fin dv) ℝ) :
    attnLayer X WQ WK WV = rowSoftmax (X * WQ * WKᵀ * Xᵀ) * X * WV := by rfl

/-- Single-head scalar self-attention model $\Phi(\mathbf{X}; \boldsymbol{\theta}) =
\langle \mathbf{U}, \boldsymbol{\varphi}(\mathbf{X} \mathbf{W} \mathbf{X}^\top) \mathbf{X}
\rangle_F$ (`eq:single-head attn`). -/
noncomputable def singleHeadAttn {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) : ℝ :=
  matFrobInner (projU θ) (rowSoftmax (X * projW θ * Xᵀ) * X)

lemma singleHeadAttn_def {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (θ : SingleHeadSpace T d) :
    singleHeadAttn X θ = matFrobInner (projU θ) (rowSoftmax (X * projW θ * Xᵀ) * X) := by rfl

/-- Multi-head scalar self-attention model $\widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}}) = \frac{1}{\sqrt{H}} \sum_{h=1}^H \Phi(\mathbf{X};
\boldsymbol{\theta}_h)$ (`eq:SA model`). -/
noncomputable def multiHeadAttn {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : MultiHeadSpace H T d) : ℝ :=
  (Real.sqrt H)⁻¹ * ∑ h : Fin H, singleHeadAttn X (headSlice θ h)

lemma multiHeadAttn_def {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (θ : MultiHeadSpace H T d) :
    multiHeadAttn X θ = (Real.sqrt H)⁻¹ * ∑ h : Fin H, singleHeadAttn X (headSlice θ h) := by rfl

/-- Linear baseline classifier $\Phi_{\mathrm{lin}}(\mathbf{X}; \mathbf{U}) =
\langle \mathbf{U}, \mathbf{X} \rangle_F$ from Appendix G (`app:linear`). -/
def linearAttnModel {T d : ℕ} (X U : Matrix (Fin T) (Fin d) ℝ) : ℝ :=
  matFrobInner U X

lemma linearAttnModel_def {T d : ℕ} (X U : Matrix (Fin T) (Fin d) ℝ) :
    linearAttnModel X U = matFrobInner U X := by rfl

/-! ### 3. Logistic Loss, Empirical & Test Risks, GD Iterates, and Curvature Functions -/

/-- Logistic loss $\ell(z) = \log(1 + e^{-z})$. -/
noncomputable def logisticLoss (z : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-z))

lemma logisticLoss_def (z : ℝ) : logisticLoss z = Real.log (1 + Real.exp (-z)) := by rfl

/-- Individual sample logistic loss $\ell_i(\widetilde{\boldsymbol{\theta}}) =
\ell(y_i \widetilde{\Phi}(\mathbf{X}_i; \widetilde{\boldsymbol{\theta}}))$. -/
noncomputable def sampleLoss {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ)
    (θ : MultiHeadSpace H T d) : ℝ :=
  logisticLoss (y * multiHeadAttn X θ)

lemma sampleLoss_def {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ)
    (θ : MultiHeadSpace H T d) :
    sampleLoss X y θ = logisticLoss (y * multiHeadAttn X θ) := by rfl

/-- Empirical risk $\widehat{L}(\widetilde{\boldsymbol{\theta}}) = \frac{1}{n} \sum_{i=1}^n
\ell(y_i \widetilde{\Phi}(\mathbf{X}_i; \widetilde{\boldsymbol{\theta}}))$. -/
noncomputable def empiricalRisk {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ : MultiHeadSpace H T d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ

lemma empiricalRisk_def {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ : MultiHeadSpace H T d) :
    empiricalRisk S θ = (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ := by rfl

/-- Leave-one-out empirical risk $\widehat{L}^{\neg i}(\widetilde{\boldsymbol{\theta}}) =
\frac{1}{n} \sum_{j \ne i} \ell_j(\widetilde{\boldsymbol{\theta}})$ (`sec:generalization`). -/
noncomputable def looEmpiricalRisk {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (θ : MultiHeadSpace H T d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ

lemma looEmpiricalRisk_def {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (θ : MultiHeadSpace H T d) :
    looEmpiricalRisk S i θ =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, sampleLoss (S j).1 (S j).2 θ := by rfl

/-- Population test risk $L(\widetilde{\boldsymbol{\theta}}) =
\mathbb{E}_{(\mathbf{X}, y) \sim \mathcal{D}}[\ell(y \widetilde{\Phi}(\mathbf{X};
\widetilde{\boldsymbol{\theta}}))]$. -/
noncomputable def testLoss {H T d : ℕ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) (θ : MultiHeadSpace H T d) : ℝ :=
  ∫ z, sampleLoss z.1 z.2 θ ∂D

lemma testLoss_def {H T d : ℕ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) (θ : MultiHeadSpace H T d) :
    testLoss D θ = ∫ z, sampleLoss z.1 z.2 θ ∂D := by rfl

/-- Standard gradient-descent trajectory $\widetilde{\boldsymbol{\theta}}^{(k+1)} =
\widetilde{\boldsymbol{\theta}}^{(k)} -
\eta \nabla \widehat{L}(\widetilde{\boldsymbol{\theta}}^{(k)})$ starting from $\theta_0$. -/
noncomputable def gdIterate {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (η : ℝ) (θ₀ : MultiHeadSpace H T d) :
    ℕ → MultiHeadSpace H T d
  | 0 => θ₀
  | k + 1 =>
      let θk := gdIterate S η θ₀ k
      θk - η • gradient (empiricalRisk S) θk

@[simp]
lemma gdIterate_zero {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (η : ℝ) (θ₀ : MultiHeadSpace H T d) :
    gdIterate S η θ₀ 0 = θ₀ := by rfl

@[simp]
lemma gdIterate_succ {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (η : ℝ) (θ₀ : MultiHeadSpace H T d) (k : ℕ) :
    gdIterate S η θ₀ (k + 1) =
      gdIterate S η θ₀ k - η • gradient (empiricalRisk S) (gdIterate S η θ₀ k) := by rfl

/-- Leave-one-out gradient-descent trajectory $\boldsymbol{\theta}_{k+1}^{\neg i} =
\boldsymbol{\theta}_k^{\neg i} - \eta \nabla \widehat{L}^{\neg i}(\boldsymbol{\theta}_k^{\neg i})$
starting from $\theta_0$. -/
noncomputable def looGdIterate {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (η : ℝ)
    (θ₀ : MultiHeadSpace H T d) : ℕ → MultiHeadSpace H T d
  | 0 => θ₀
  | k + 1 =>
      let θk := looGdIterate S i η θ₀ k
      θk - η • gradient (looEmpiricalRisk S i) θk

@[simp]
lemma looGdIterate_zero {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (η : ℝ)
    (θ₀ : MultiHeadSpace H T d) :
    looGdIterate S i η θ₀ 0 = θ₀ := by rfl

@[simp]
lemma looGdIterate_succ {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n) (η : ℝ)
    (θ₀ : MultiHeadSpace H T d) (k : ℕ) :
    looGdIterate S i η θ₀ (k + 1) =
      looGdIterate S i η θ₀ k - η • gradient (looEmpiricalRisk S i) (looGdIterate S i η θ₀ k) := by
  rfl

/-- Minimum eigenvalue $\lambda_{\min}(\nabla^2 f(x))$ of the Hessian operator on a real Hilbert
space $E$, defined via `ContinuousLinearMap.subspaceMinEigenvalue` on `⊤`. -/
noncomputable def minHessianEigenval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) : ℝ :=
  ContinuousLinearMap.subspaceMinEigenvalue (TauCeti.hessianOperator f x) ⊤

lemma minHessianEigenval_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) :
    minHessianEigenval f x =
      ContinuousLinearMap.subspaceMinEigenvalue (TauCeti.hessianOperator f x) ⊤ := by rfl

/-- Gradient self-boundedness factor $\beta_1(\widetilde{\boldsymbol{\theta}}) = \sqrt{T} R
(2 R^2 \|\widetilde{\boldsymbol{\theta}}\|_{2,\infty} + 1)$ from Corollary 1
(`coro:objective gradient/hessian_mainbody`). -/
noncomputable def beta1 {H T d : ℕ} (R : ℝ) (θ : MultiHeadSpace H T d) : ℝ :=
  Real.sqrt T * R * (2 * R ^ 2 * maxHeadNorm θ + 1)

lemma beta1_def {H T d : ℕ} (R : ℝ) (θ : MultiHeadSpace H T d) :
    beta1 R θ = Real.sqrt T * R * (2 * R ^ 2 * maxHeadNorm θ + 1) := by rfl

/-- Weak-convexity numerator $\beta_3(\widetilde{\boldsymbol{\theta}}) = 2 d \sqrt{T d} R^3
(3 \sqrt{d} R^2 \|\widetilde{\boldsymbol{\theta}}\|_{2,\infty} + 1)$ from Corollary 1
(`coro:objective gradient/hessian_mainbody`). -/
noncomputable def beta3 {H T d : ℕ} (R : ℝ) (θ : MultiHeadSpace H T d) : ℝ :=
  2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
    (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1)

lemma beta3_def {H T d : ℕ} (R : ℝ) (θ : MultiHeadSpace H T d) :
    beta3 R θ = 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ + 1) := by rfl

/-- Hessian spectral-norm bound $\beta_2(\widetilde{\boldsymbol{\theta}}) =
\frac{1}{\sqrt{H}} \beta_3(\widetilde{\boldsymbol{\theta}}) + \frac{1}{4}
\beta_1(\widetilde{\boldsymbol{\theta}})^2$ (`coro:objective gradient/hessian_mainbody`). -/
noncomputable def beta2 {H T d : ℕ} (R : ℝ) (θ : MultiHeadSpace H T d) : ℝ :=
  (Real.sqrt H)⁻¹ * beta3 R θ + (1 / 4 : ℝ) * beta1 R θ ^ 2

lemma beta2_def {H T d : ℕ} (R : ℝ) (θ : MultiHeadSpace H T d) :
    beta2 R θ = (Real.sqrt H)⁻¹ * beta3 R θ + (1 / 4 : ℝ) * beta1 R θ ^ 2 := by rfl

/-- Auxiliary factor $\alpha(M) = 3 d \sqrt{d} R^2 [3 \sqrt{T} R^3 M + 2 \sqrt{T} R]$ parameterizing
$\alpha(\boldsymbol{\theta})$ (at $M = 3 \|\boldsymbol{\theta} - \boldsymbol{\theta}_0\| +
\|\boldsymbol{\theta}\|_{2,\infty}$) and $\alpha(K)$ (`thm:train appendix`, `coro:train interpol`,
`cor:general with good appendix`). -/
noncomputable def alphaFactor (T d : ℕ) (R M : ℝ) : ℝ :=
  3 * (d : ℝ) * Real.sqrt d * R ^ 2 *
    (3 * Real.sqrt T * R ^ 3 * M + 2 * Real.sqrt T * R)

lemma alphaFactor_def (T d : ℕ) (R M : ℝ) :
    alphaFactor T d R M =
      3 * (d : ℝ) * Real.sqrt d * R ^ 2 *
        (3 * Real.sqrt T * R ^ 3 * M + 2 * Real.sqrt T * R) := by rfl

/-- Smoothness parameter $\rho(M) = (\frac{2 d \sqrt{T d} R^3}{\sqrt{H}} + \frac{T R^2}{4})
\alpha(M)^2$ (`thm:train appendix`, `coro:train interpol`, `cor:general with good appendix`). -/
noncomputable def rhoFactor (H T d : ℕ) (R M : ℝ) : ℝ :=
  (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H +
    (T : ℝ) * R ^ 2 / 4) * alphaFactor T d R M ^ 2

lemma rhoFactor_def (H T d : ℕ) (R M : ℝ) :
    rhoFactor H T d R M =
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H +
        (T : ℝ) * R ^ 2 / 4) * alphaFactor T d R M ^ 2 := by rfl

/-- Parameter-indexed smoothness factor $\alpha(\boldsymbol{\theta})$ from Theorem 1
(`thm:train appendix`). -/
noncomputable def alphaSmooth {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) : ℝ :=
  alphaFactor T d R (3 * ‖θ - θ₀‖ + maxHeadNorm θ)

lemma alphaSmooth_def {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) :
    alphaSmooth R θ₀ θ = alphaFactor T d R (3 * ‖θ - θ₀‖ + maxHeadNorm θ) := by rfl

/-- Parameter-indexed smoothness bound $\rho(\boldsymbol{\theta})$ from Theorem 1
(`thm:train appendix`). -/
noncomputable def rhoSmooth {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) : ℝ :=
  rhoFactor H T d R (3 * ‖θ - θ₀‖ + maxHeadNorm θ)

lemma rhoSmooth_def {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) :
    rhoSmooth R θ₀ θ = rhoFactor H T d R (3 * ‖θ - θ₀‖ + maxHeadNorm θ) := by rfl

/-- Trajectory-uniform gradient bound $\tilde{\beta}_1(\boldsymbol{\theta})$ from Appendix D
(`generalization_analysis.tex`). -/
noncomputable def tildeBeta1 {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) : ℝ :=
  Real.sqrt T * R * (2 * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1)

lemma tildeBeta1_def {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) :
    tildeBeta1 R θ₀ θ =
      Real.sqrt T * R * (2 * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) := by rfl

/-- Trajectory-uniform weak-convexity factor $\tilde{\beta}_3(\boldsymbol{\theta})$ from Appendix D
(`generalization_analysis.tex`). -/
noncomputable def tildeBeta3 {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) : ℝ :=
  2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
    (3 * Real.sqrt d * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1)

lemma tildeBeta3_def {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) :
    tildeBeta3 R θ₀ θ =
      2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) := by rfl

/-- Trajectory-uniform smoothness bound $\tilde{\beta}_2(\boldsymbol{\theta})$ from Appendix D
(`generalization_analysis.tex`). -/
noncomputable def tildeBeta2 {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) : ℝ :=
  (Real.sqrt H)⁻¹ * tildeBeta3 R θ₀ θ + (1 / 4 : ℝ) * tildeBeta1 R θ₀ θ ^ 2

lemma tildeBeta2_def {H T d : ℕ} (R : ℝ) (θ₀ θ : MultiHeadSpace H T d) :
    tildeBeta2 R θ₀ θ =
      (Real.sqrt H)⁻¹ * tildeBeta3 R θ₀ θ + (1 / 4 : ℝ) * tildeBeta1 R θ₀ θ ^ 2 := by rfl

/-! ### 4. Bounded Data, Realizability, and Good Initialization Conditions -/

/-- Bounded-data condition on a single token-label pair $(\mathbf{X}, y)$ (`ass:features`):
$y \in \{\pm 1\}$, $R \ge 1$, and $\|\mathbf{x}_t\|_2 \le R$ for all $t \in [T]$. -/
def IsBoundedTokenPair {T d : ℕ} (R : ℝ) (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ) : Prop :=
  (y = 1 ∨ y = -1) ∧ 1 ≤ R ∧ ∀ t : Fin T, ‖tokenRow X t‖ ≤ R

@[simp]
lemma isBoundedTokenPair_iff {T d : ℕ} {R : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ} :
    IsBoundedTokenPair R X y ↔ (y = 1 ∨ y = -1) ∧ 1 ≤ R ∧ ∀ t : Fin T, ‖tokenRow X t‖ ≤ R := by
  rfl

/-- Bounded-data condition across an $n$-sample dataset (`ass:features`). -/
def IsBoundedSampleSet {n T d : ℕ} (R : ℝ)
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) : Prop :=
  1 ≤ R ∧ ∀ i : Fin n, IsBoundedTokenPair R (S i).1 (S i).2

@[simp]
lemma isBoundedSampleSet_iff {n T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} :
    IsBoundedSampleSet R S ↔ 1 ≤ R ∧ ∀ i : Fin n, IsBoundedTokenPair R (S i).1 (S i).2 := by
  rfl

/-- Almost-sure bounded-data condition on a data distribution $\mathcal{D}$ (`ass:features`). -/
def IsBoundedDistribution {T d : ℕ} (R : ℝ)
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) : Prop :=
  1 ≤ R ∧ ∀ᵐ z ∂D, IsBoundedTokenPair R z.1 z.2

@[simp]
lemma isBoundedDistribution_iff {T d : ℕ} {R : ℝ}
    {D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)} :
    IsBoundedDistribution R D ↔ 1 ≤ R ∧ ∀ᵐ z ∂D, IsBoundedTokenPair R z.1 z.2 := by rfl

/-- Realizability condition (`ass:NNR`): non-increasing functions $g_0, g : \mathbb{R}_+ \to
\mathbb{R}_+$ such that for every $\varepsilon > 0$ there exist parameters $\theta_\varepsilon$
with $\widehat{L}(\theta_\varepsilon) \le \varepsilon$, $\|\theta_\varepsilon - \theta_0\| \le
g_0(\varepsilon)$, and $\|\theta_\varepsilon\|_{2,\infty} \le g(\varepsilon)$. -/
def IsNearInitRealizable {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ₀ : MultiHeadSpace H T d)
    (g₀ g : ℝ → ℝ) : Prop :=
  AntitoneOn g₀ (Set.Ioi 0) ∧ AntitoneOn g (Set.Ioi 0) ∧
    (∀ ε > 0, 0 ≤ g₀ ε ∧ 0 ≤ g ε) ∧
    ∀ ε > 0, ∃ θ : MultiHeadSpace H T d,
      empiricalRisk S θ ≤ ε ∧ ‖θ - θ₀‖ ≤ g₀ ε ∧ maxHeadNorm θ ≤ g ε

@[simp]
lemma isNearInitRealizable_iff {n H T d : ℕ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} {θ₀ : MultiHeadSpace H T d}
    {g₀ g : ℝ → ℝ} :
    IsNearInitRealizable S θ₀ g₀ g ↔
      AntitoneOn g₀ (Set.Ioi 0) ∧ AntitoneOn g (Set.Ioi 0) ∧
        (∀ ε > 0, 0 ≤ g₀ ε ∧ 0 ≤ g ε) ∧
        ∀ ε > 0, ∃ θ : MultiHeadSpace H T d,
          empiricalRisk S θ ≤ ε ∧ ‖θ - θ₀‖ ≤ g₀ ε ∧ maxHeadNorm θ ≤ g ε := by rfl

/-- Good initialization condition (`def:good init`) with parameters $(B_2, B_\Phi, \gamma)$:
(P1) headwise norm bound $B_2 \ge 1$, (P2) model output bound $B_\Phi \ge 1$, and (P3) NTK
separability with margin $\gamma > 0$ and separator $\|\widetilde{\boldsymbol{\theta}}_\star\| =
\sqrt{2}$. -/
def IsGoodInitialization {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (θ₀ : MultiHeadSpace H T d)
    (B₂ BΦ γ : ℝ) : Prop :=
  (1 ≤ B₂ ∧ ∀ h : Fin H, ‖headSlice θ₀ h‖ ≤ B₂) ∧
    (1 ≤ BΦ ∧ ∀ i : Fin n, |multiHeadAttn (S i).1 θ₀| ≤ BΦ) ∧
    (0 < γ ∧ ∃ θStar : MultiHeadSpace H T d, ‖θStar‖ = Real.sqrt 2 ∧
      ∀ i : Fin n, γ ≤ (S i).2 * ⟪gradient (fun θ ↦ multiHeadAttn (S i).1 θ) θ₀, θStar⟫_ℝ)

@[simp]
lemma isGoodInitialization_iff {n H T d : ℕ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} {θ₀ : MultiHeadSpace H T d}
    {B₂ BΦ γ : ℝ} :
    IsGoodInitialization S θ₀ B₂ BΦ γ ↔
      (1 ≤ B₂ ∧ ∀ h : Fin H, ‖headSlice θ₀ h‖ ≤ B₂) ∧
        (1 ≤ BΦ ∧ ∀ i : Fin n, |multiHeadAttn (S i).1 θ₀| ≤ BΦ) ∧
        (0 < γ ∧ ∃ θStar : MultiHeadSpace H T d, ‖θStar‖ = Real.sqrt 2 ∧
          ∀ i : Fin n, γ ≤ (S i).2 * ⟪gradient (fun θ ↦ multiHeadAttn (S i).1 θ) θ₀, θStar⟫_ℝ) := by
  rfl

end Papers.arxiv_2310_12680
