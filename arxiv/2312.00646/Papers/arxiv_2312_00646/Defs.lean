module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Problem Formulation and Standing Regularity Constants

Core block Euclidean spaces, linear plant output partitioning, time-varying feedback optimization
problem, Assumptions 1--3, and canonical smoothness and error-bound constants
for distributed asynchronous discrete-time feedback optimization (`arXiv:2312.00646v1`, Section 3
and Section 5).

## Main declarations

- `Papers.arxiv_2312_00646.AgentInputSpace`, `Papers.arxiv_2312_00646.InputSpace`,
  `Papers.arxiv_2312_00646.AgentOutputSpace`, `Papers.arxiv_2312_00646.OutputSpace`,
  `Papers.arxiv_2312_00646.JointSpace`: canonical Euclidean block input, output, and stacked
  input-output spaces (`PiLp 2` and `WithLp 2`).
- `Papers.arxiv_2312_00646.colBlock`, `Papers.arxiv_2312_00646.rowBlock`: column-block $C_i$
  and row-block $C_{i*}$ decompositions of the plant output operator $C$.
- `Papers.arxiv_2312_00646.FeedbackProblem`: time-varying constrained feedback optimization
  problem.
- `Papers.arxiv_2312_00646.FeedbackProblem.HasConvexObjectives`,
  `Papers.arxiv_2312_00646.FeedbackProblem.HasConvexObjectivesInf`,
  `Papers.arxiv_2312_00646.FeedbackProblem.HasPolyhedralConstraints`,
  `Papers.arxiv_2312_00646.FeedbackProblem.HasBoundedTimeVariation`,
  `Papers.arxiv_2312_00646.FeedbackProblem.HasBoundedTimeVariationInf`: Assumptions 1--3.
- `Papers.arxiv_2312_00646.FeedbackProblem.Lx`, `Papers.arxiv_2312_00646.FeedbackProblem.Ly`,
  `Papers.arxiv_2312_00646.FeedbackProblem.Mx`, `Papers.arxiv_2312_00646.FeedbackProblem.My`,
  `Papers.arxiv_2312_00646.FeedbackProblem.LJ`, `Papers.arxiv_2312_00646.FeedbackProblem.Lt`,
  `Papers.arxiv_2312_00646.FeedbackProblem.KConst`,
  `Papers.arxiv_2312_00646.FeedbackProblem.errBoundLam`: canonical smoothness, gradient, and
  error-bound constants on compact $\mathcal{X}$ and $\mathcal{Y}$.

## Source correspondence

- `3-Problem.tex`
- `4-Update.tex`
- `5-Convergence.tex` (lines 5--35)
- `arXiv:2312.00646v1`
-/

public section

open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Block Euclidean Spaces and Matrix Partitioning -/

section Spaces

/-- Agent $i$'s local input block space $\mathbb{R}^{n_i}$ with the Euclidean $L^2$ norm. -/
abbrev AgentInputSpace {N : ℕ} (nBlock : Fin N → ℕ) (i : Fin N) : Type :=
  EuclideanSpace ℝ (Fin (nBlock i))

/-- Aggregated network input space $\mathbb{R}^n = \bigoplus_{i=1}^N \mathbb{R}^{n_i}$ equipped
with the Euclidean $L^2$ inner product (`PiLp 2`). -/
abbrev InputSpace {N : ℕ} (nBlock : Fin N → ℕ) : Type :=
  PiLp 2 (AgentInputSpace nBlock)

/-- Agent $i$'s local output block space $\mathbb{R}^{m_i}$ with the Euclidean $L^2$ norm. -/
abbrev AgentOutputSpace {N : ℕ} (mBlock : Fin N → ℕ) (i : Fin N) : Type :=
  EuclideanSpace ℝ (Fin (mBlock i))

/-- Aggregated network output space $\mathbb{R}^m = \bigoplus_{i=1}^N \mathbb{R}^{m_i}$ equipped
with the Euclidean $L^2$ inner product (`PiLp 2`). -/
abbrev OutputSpace {N : ℕ} (mBlock : Fin N → ℕ) : Type :=
  PiLp 2 (AgentOutputSpace mBlock)

/-- Stacked input-output space $\mathbb{R}^{n + m}$ equipped with the Euclidean $L^2$ norm
$\lVert (x, y) \rVert = \sqrt{\lVert x \rVert^2 + \lVert y \rVert^2}$. -/
abbrev JointSpace {N : ℕ} (nBlock mBlock : Fin N → ℕ) : Type :=
  WithLp 2 (InputSpace nBlock × OutputSpace mBlock)

/-- Total input dimension $n = \sum_{i=1}^N n_i$. -/
def totalInputDim {N : ℕ} (nBlock : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, nBlock i

theorem totalInputDim_def {N : ℕ} (nBlock : Fin N → ℕ) :
    totalInputDim nBlock = ∑ i : Fin N, nBlock i := by rfl

/-- Total output dimension $m = \sum_{i=1}^N m_i$. -/
def totalOutputDim {N : ℕ} (mBlock : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, mBlock i

theorem totalOutputDim_def {N : ℕ} (mBlock : Fin N → ℕ) :
    totalOutputDim mBlock = ∑ i : Fin N, mBlock i := by rfl

/-- Stacking map $(x, y) \mapsto (x, y) \in \mathbb{R}^{n + m}$ into `JointSpace`. -/
def jointPair {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (x : InputSpace nBlock) (y : OutputSpace mBlock) : JointSpace nBlock mBlock :=
  WithLp.toLp 2 (x, y)

theorem jointPair_def {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (x : InputSpace nBlock) (y : OutputSpace mBlock) :
    jointPair x y = WithLp.toLp 2 (x, y) := by rfl

@[simp]
theorem norm_jointPair_sq {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (x : InputSpace nBlock) (y : OutputSpace mBlock) :
    ‖jointPair x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [jointPair_def]
  exact WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, y))

@[simp]
theorem norm_jointPair_sub_sq {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (x₁ x₂ : InputSpace nBlock) (y₁ y₂ : OutputSpace mBlock) :
    ‖jointPair x₁ y₁ - jointPair x₂ y₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
  rw [jointPair_def, jointPair_def]
  exact WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂))

/-- Coordinate block projection $\pi_i : \mathbb{R}^n \to \mathbb{R}^{n_i}$. -/
noncomputable def inputProj {N : ℕ} (nBlock : Fin N → ℕ) (i : Fin N) :
    InputSpace nBlock →L[ℝ] AgentInputSpace nBlock i :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (AgentInputSpace nBlock) i

theorem inputProj_def {N : ℕ} (nBlock : Fin N → ℕ) (i : Fin N) :
    inputProj nBlock i = PiLp.proj (p := 2) (𝕜 := ℝ) (AgentInputSpace nBlock) i := by rfl

@[simp]
theorem inputProj_apply {N : ℕ} {nBlock : Fin N → ℕ} (i : Fin N) (x : InputSpace nBlock) :
    inputProj nBlock i x = x i := by rfl

/-- Isometric block inclusion $\iota_i : \mathbb{R}^{n_i} \to \mathbb{R}^n$, defined as the
Hilbert adjoint of `inputProj`. -/
noncomputable def inputIncl {N : ℕ} (nBlock : Fin N → ℕ) (i : Fin N) :
    AgentInputSpace nBlock i →L[ℝ] InputSpace nBlock :=
  ContinuousLinearMap.adjoint (inputProj nBlock i)

theorem inputIncl_def {N : ℕ} (nBlock : Fin N → ℕ) (i : Fin N) :
    inputIncl nBlock i = ContinuousLinearMap.adjoint (inputProj nBlock i) := by rfl

@[simp]
theorem inputIncl_eq_single {N : ℕ} {nBlock : Fin N → ℕ} (i : Fin N)
    (v : AgentInputSpace nBlock i) :
    inputIncl nBlock i v = PiLp.single 2 i v := by
  apply ext_inner_right ℝ
  intro x
  rw [inputIncl_def, ContinuousLinearMap.adjoint_inner_left, inputProj_apply,
    PiLp.inner_apply (x := PiLp.single 2 i v) (y := x)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Coordinate block projection $\pi^{\mathrm{out}}_i : \mathbb{R}^m \to \mathbb{R}^{m_i}$. -/
noncomputable def outputProj {N : ℕ} (mBlock : Fin N → ℕ) (i : Fin N) :
    OutputSpace mBlock →L[ℝ] AgentOutputSpace mBlock i :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (AgentOutputSpace mBlock) i

theorem outputProj_def {N : ℕ} (mBlock : Fin N → ℕ) (i : Fin N) :
    outputProj mBlock i = PiLp.proj (p := 2) (𝕜 := ℝ) (AgentOutputSpace mBlock) i := by rfl

@[simp]
theorem outputProj_apply {N : ℕ} {mBlock : Fin N → ℕ} (i : Fin N) (y : OutputSpace mBlock) :
    outputProj mBlock i y = y i := by rfl

/-- Column-block operator $C_i \in \mathbb{R}^{m \times n_i}$ of $C \in \mathbb{R}^{m \times n}$,
acting on agent $i$'s input block. -/
noncomputable def colBlock {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) :
    AgentInputSpace nBlock i →L[ℝ] OutputSpace mBlock :=
  C.comp (inputIncl nBlock i)

theorem colBlock_def {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) :
    colBlock C i = C.comp (inputIncl nBlock i) := by rfl

@[simp]
theorem colBlock_apply {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) (v : AgentInputSpace nBlock i) :
    colBlock C i v = C (PiLp.single 2 i v) := by
  rw [colBlock_def, ContinuousLinearMap.comp_apply, inputIncl_eq_single]

@[simp]
theorem adjoint_colBlock_apply {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) (w : OutputSpace mBlock) :
    ContinuousLinearMap.adjoint (colBlock C i) w = (ContinuousLinearMap.adjoint C w) i := by
  rw [colBlock_def, ContinuousLinearMap.adjoint_comp, inputIncl_def,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply, inputProj_apply]

/-- Row-block operator $C_{i*} \in \mathbb{R}^{m_i \times n}$ of $C \in \mathbb{R}^{m \times n}$,
extracting agent $i$'s measured output block. -/
noncomputable def rowBlock {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) :
    InputSpace nBlock →L[ℝ] AgentOutputSpace mBlock i :=
  (outputProj mBlock i).comp C

theorem rowBlock_def {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) :
    rowBlock C i = (outputProj mBlock i).comp C := by rfl

@[simp]
theorem rowBlock_apply {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) (x : InputSpace nBlock) :
    rowBlock C i x = (C x) i := by rfl

theorem norm_inputProj_le_one {N : ℕ} (nBlock : Fin N → ℕ) (i : Fin N) :
    ‖inputProj nBlock i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, inputProj_apply]
  have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) x]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i), norm_nonneg x]

theorem norm_outputProj_le_one {N : ℕ} (mBlock : Fin N → ℕ) (i : Fin N) :
    ‖outputProj mBlock i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, outputProj_apply]
  have hsq : ‖y i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentOutputSpace mBlock) y]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (y i), norm_nonneg y]

theorem norm_colBlock_le {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) :
    ‖colBlock C i‖ ≤ ‖C‖ := by
  rw [colBlock_def]
  calc ‖C.comp (inputIncl nBlock i)‖
      ≤ ‖C‖ * ‖inputIncl nBlock i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖C‖ * ‖inputProj nBlock i‖ := by
        rw [inputIncl_def, ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖C‖ * 1 := mul_le_mul_of_nonneg_left (norm_inputProj_le_one nBlock i) (norm_nonneg C)
    _ = ‖C‖ := mul_one _

theorem norm_rowBlock_le {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (i : Fin N) :
    ‖rowBlock C i‖ ≤ ‖C‖ := by
  rw [rowBlock_def]
  calc ‖(outputProj mBlock i).comp C‖
      ≤ ‖outputProj mBlock i‖ * ‖C‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖C‖ := mul_le_mul_of_nonneg_right (norm_outputProj_le_one mBlock i) (norm_nonneg C)
    _ = ‖C‖ := one_mul _

theorem sum_colBlock_eq {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (C : InputSpace nBlock →L[ℝ] OutputSpace mBlock) (x : InputSpace nBlock) :
    ∑ i : Fin N, colBlock C i (x i) = C x := by
  have hx : ∑ i : Fin N, (PiLp.single 2 i (x i) : InputSpace nBlock) = x := by
    refine PiLp.ext fun j ↦ ?_
    simp [Finset.sum_apply]
  simp_rw [colBlock_apply, ← map_sum, hx]

end Spaces

/-! ### Problem 1 and Standing Assumptions 1--3 -/

/-- Aggregated multi-agent time-varying feedback optimization problem:
minimize $J(x, y; t_\ell) = f(x; t_\ell) + g(y; t_\ell)$ over $x \in \mathcal{X}$ subject to the
linear input-output relation $y = C x$. -/
structure FeedbackProblem (N : ℕ) (nBlock mBlock : Fin N → ℕ) where
  /-- Time-varying input cost function $f(\cdot; t_\ell) : \mathbb{R}^n \to \mathbb{R}$. -/
  f : ℕ → InputSpace nBlock → ℝ
  /-- Time-varying output cost function $g(\cdot; t_\ell) : \mathbb{R}^m \to \mathbb{R}$. -/
  g : ℕ → OutputSpace mBlock → ℝ
  /-- Linear plant input-output operator $C \in \mathbb{R}^{m \times n}$. -/
  C : InputSpace nBlock →L[ℝ] OutputSpace mBlock
  /-- Per-agent feasible input sets $\mathcal{X}_i \subseteq \mathbb{R}^{n_i}$. -/
  xBlock : ∀ i : Fin N, Set (AgentInputSpace nBlock i)
  /-- Discrete objective-change timestamps $t_\ell \in \mathbb{R}$. -/
  t : ℕ → ℝ

namespace FeedbackProblem

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

/-- Product constraint set $\mathcal{X} = \mathcal{X}_1 \times \dots \times \mathcal{X}_N$. -/
def xSet (P : FeedbackProblem N nBlock mBlock) : Set (InputSpace nBlock) :=
  Optimization.productSet P.xBlock

theorem xSet_def (P : FeedbackProblem N nBlock mBlock) :
    P.xSet = Optimization.productSet P.xBlock := by rfl

@[simp]
theorem mem_xSet_iff (P : FeedbackProblem N nBlock mBlock) {x : InputSpace nBlock} :
    x ∈ P.xSet ↔ ∀ i : Fin N, x i ∈ P.xBlock i := by
  rw [xSet_def, Optimization.mem_productSet_iff]

/-- Reachable output set $\mathcal{Y} = \{y = C x : x \in \mathcal{X}\}$. -/
def ySet (P : FeedbackProblem N nBlock mBlock) : Set (OutputSpace mBlock) :=
  P.C '' P.xSet

theorem ySet_def (P : FeedbackProblem N nBlock mBlock) :
    P.ySet = P.C '' P.xSet := by rfl

@[simp]
theorem mem_ySet_iff (P : FeedbackProblem N nBlock mBlock) {y : OutputSpace mBlock} :
    y ∈ P.ySet ↔ ∃ x ∈ P.xSet, P.C x = y := by rfl

/-- Compact convex block-output hull $\widehat{\mathcal{Y}} = \prod_{j=1}^N C_{j*}(\mathcal{X})$
containing both $\mathcal{Y}$ and all asynchronously assembled onboard output vectors $y^i(k)$. -/
def yBox (P : FeedbackProblem N nBlock mBlock) : Set (OutputSpace mBlock) :=
  Optimization.productSet fun j : Fin N ↦ (fun x ↦ (P.C x) j) '' P.xSet

theorem yBox_def (P : FeedbackProblem N nBlock mBlock) :
    P.yBox = Optimization.productSet fun j : Fin N ↦ (fun x ↦ (P.C x) j) '' P.xSet := by rfl

@[simp]
theorem mem_yBox_iff (P : FeedbackProblem N nBlock mBlock) {y : OutputSpace mBlock} :
    y ∈ P.yBox ↔ ∀ j : Fin N, ∃ x ∈ P.xSet, (P.C x) j = y j := by
  rw [yBox_def, Optimization.mem_productSet_iff]
  rfl

theorem ySet_subset_yBox (P : FeedbackProblem N nBlock mBlock) : P.ySet ⊆ P.yBox := by
  intro y hy
  rw [mem_ySet_iff] at hy
  rcases hy with ⟨x, hx, rfl⟩
  rw [mem_yBox_iff]
  exact fun j ↦ ⟨x, hx, rfl⟩

/-- Joint objective $J(x, y; t_\ell) = f(x; t_\ell) + g(y; t_\ell)$. -/
def obj (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) : ℝ :=
  P.f ℓ x + P.g ℓ y

theorem obj_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) :
    P.obj ℓ x y = P.f ℓ x + P.g ℓ y := by rfl

/-- Reduced input objective $\tilde{J}(x; t_\ell) = f(x; t_\ell) + g(C x; t_\ell)$. -/
def reducedObj (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (x : InputSpace nBlock) : ℝ :=
  P.f ℓ x + P.g ℓ (P.C x)

theorem reducedObj_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (x : InputSpace nBlock) :
    P.reducedObj ℓ x = P.f ℓ x + P.g ℓ (P.C x) := by rfl

@[simp]
theorem obj_apply_C (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (x : InputSpace nBlock) :
    P.obj ℓ x (P.C x) = P.reducedObj ℓ x := by rfl

/-- Feedback gradient operator $\nabla_x J(x, y; t_\ell) = \nabla_x f(x; t_\ell) +
C^T \nabla_y g(y; t_\ell)$ evaluated at input $x$ and measured output $y$. -/
noncomputable def feedbackGrad (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) : InputSpace nBlock :=
  gradient (P.f ℓ) x + ContinuousLinearMap.adjoint P.C (gradient (P.g ℓ) y)

theorem feedbackGrad_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) :
    P.feedbackGrad ℓ x y =
      gradient (P.f ℓ) x + ContinuousLinearMap.adjoint P.C (gradient (P.g ℓ) y) := by rfl

/-- Agent $i$'s block feedback gradient $\nabla_{x_i} J(x, y; t_\ell) =
\nabla_{x_i} f(x; t_\ell) + C_i^T \nabla_y g(y; t_\ell)$. -/
noncomputable def blockFeedbackGrad (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (i : Fin N)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) : AgentInputSpace nBlock i :=
  (gradient (P.f ℓ) x) i + ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) y)

theorem blockFeedbackGrad_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (i : Fin N)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) :
    P.blockFeedbackGrad ℓ i x y =
      (gradient (P.f ℓ) x) i +
        ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) y) := by rfl

@[simp]
theorem feedbackGrad_apply (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (i : Fin N)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) :
    P.feedbackGrad ℓ x y i = P.blockFeedbackGrad ℓ i x y := by
  rw [feedbackGrad_def, blockFeedbackGrad_def, PiLp.add_apply, adjoint_colBlock_apply]

/-- Agent $i$'s projected-gradient update map $\zeta_i(x, y) =
\Pi_{\mathcal{X}_i}[x_i - \gamma_\ell \nabla_{x_i} J(x, y; t_\ell)]$ (`\eqref{eq:zetai}`). -/
noncomputable def localUpdateMap (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (γ : ℝ)
    (i : Fin N) (x : InputSpace nBlock) (y : OutputSpace mBlock) : AgentInputSpace nBlock i :=
  Optimization.metricProj (P.xBlock i) (x i - γ • P.blockFeedbackGrad ℓ i x y)

theorem localUpdateMap_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (γ : ℝ)
    (i : Fin N) (x : InputSpace nBlock) (y : OutputSpace mBlock) :
    P.localUpdateMap ℓ γ i x y =
      Optimization.metricProj (P.xBlock i) (x i - γ • P.blockFeedbackGrad ℓ i x y) := by rfl

/-- Centralized projected-gradient step $\bar{a} = \Pi_{\mathcal{X}}[x - \gamma_\ell
\nabla_x J(x, y; t_\ell)]$. -/
noncomputable def centralUpdateMap (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (γ : ℝ)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) : InputSpace nBlock :=
  Optimization.metricProj P.xSet (x - γ • P.feedbackGrad ℓ x y)

theorem centralUpdateMap_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) (γ : ℝ)
    (x : InputSpace nBlock) (y : OutputSpace mBlock) :
    P.centralUpdateMap ℓ γ x y =
      Optimization.metricProj P.xSet (x - γ • P.feedbackGrad ℓ x y) := by rfl

/-- Constrained minimizer $x^*(t_\ell) \in \mathcal{X}$ of $f(x; t_\ell) + g(C x; t_\ell)$ over
$x \in \mathcal{X}$ (`\eqref{eq:solution}`), selected canonically when a minimizer exists. -/
noncomputable def xStar (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : InputSpace nBlock :=
  @dite (InputSpace nBlock) (∃ x ∈ P.xSet, IsMinOn (P.reducedObj ℓ) P.xSet x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem xStar_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.xStar ℓ =
      @dite (InputSpace nBlock) (∃ x ∈ P.xSet, IsMinOn (P.reducedObj ℓ) P.xSet x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Optimal output $y^*(t_\ell) = C x^*(t_\ell)$ (`\eqref{eq:solution}`). -/
noncomputable def yStar (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : OutputSpace mBlock :=
  P.C (P.xStar ℓ)

theorem yStar_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.yStar ℓ = P.C (P.xStar ℓ) := by rfl

/-- **Assumption 1** (`\label{ass:convex}`, finite horizon $\mathcal{T} = \{t_0, \dots, t_T\}$):
for each $\ell \le T$, $f(\cdot; t_\ell)$ and $g(\cdot; t_\ell)$ are $C^2$ and $p$-strongly convex
with $p > 0$. -/
def HasConvexObjectives (P : FeedbackProblem N nBlock mBlock) (T : ℕ) (p : ℝ) : Prop :=
  0 < p ∧ ∀ ℓ ≤ T, ContDiff ℝ 2 (P.f ℓ) ∧ ContDiff ℝ 2 (P.g ℓ) ∧
    StrongConvexOn Set.univ p (P.f ℓ) ∧ StrongConvexOn Set.univ p (P.g ℓ)

theorem hasConvexObjectives_def (P : FeedbackProblem N nBlock mBlock) (T : ℕ) (p : ℝ) :
    P.HasConvexObjectives T p ↔
      0 < p ∧ ∀ ℓ ≤ T, ContDiff ℝ 2 (P.f ℓ) ∧ ContDiff ℝ 2 (P.g ℓ) ∧
        StrongConvexOn Set.univ p (P.f ℓ) ∧ StrongConvexOn Set.univ p (P.g ℓ) := by rfl

/-- **Assumption 1** (`\label{ass:convex}`, unbounded horizon $\ell \in \mathbb{N}_0$):
for every $\ell \ge 0$, $f(\cdot; t_\ell)$ and $g(\cdot; t_\ell)$ are $C^2$ and $p$-strongly
convex with $p > 0$. -/
def HasConvexObjectivesInf (P : FeedbackProblem N nBlock mBlock) (p : ℝ) : Prop :=
  0 < p ∧ ∀ ℓ : ℕ, ContDiff ℝ 2 (P.f ℓ) ∧ ContDiff ℝ 2 (P.g ℓ) ∧
    StrongConvexOn Set.univ p (P.f ℓ) ∧ StrongConvexOn Set.univ p (P.g ℓ)

theorem hasConvexObjectivesInf_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) :
    P.HasConvexObjectivesInf p ↔
      0 < p ∧ ∀ ℓ : ℕ, ContDiff ℝ 2 (P.f ℓ) ∧ ContDiff ℝ 2 (P.g ℓ) ∧
        StrongConvexOn Set.univ p (P.f ℓ) ∧ StrongConvexOn Set.univ p (P.g ℓ) := by rfl

theorem HasConvexObjectivesInf.toFinite {P : FeedbackProblem N nBlock mBlock} {p : ℝ}
    (h : P.HasConvexObjectivesInf p) (T : ℕ) : P.HasConvexObjectives T p := by
  exact ⟨h.1, fun ℓ _ ↦ h.2 ℓ⟩

/-- **Assumption 2**: $N \ge 1$, $n_i \ge 1$, $m_i \ge 1$, each
$\mathcal{X}_i \subseteq \mathbb{R}^{n_i}$ is nonempty, compact, and polyhedral, and
$\mathcal{X}$ has positive diameter (`P.xSet.Nontrivial`). -/
def HasPolyhedralConstraints (P : FeedbackProblem N nBlock mBlock) : Prop :=
  0 < N ∧ (∀ i : Fin N, 0 < nBlock i) ∧ (∀ i : Fin N, 0 < mBlock i) ∧
    (∀ i : Fin N, (P.xBlock i).Nonempty ∧ IsCompact (P.xBlock i) ∧
      TauCeti.IsConvexPolyhedron (P.xBlock i)) ∧
    P.xSet.Nontrivial

theorem hasPolyhedralConstraints_def (P : FeedbackProblem N nBlock mBlock) :
    P.HasPolyhedralConstraints ↔
      0 < N ∧ (∀ i : Fin N, 0 < nBlock i) ∧ (∀ i : Fin N, 0 < mBlock i) ∧
        (∀ i : Fin N, (P.xBlock i).Nonempty ∧ IsCompact (P.xBlock i) ∧
          TauCeti.IsConvexPolyhedron (P.xBlock i)) ∧
        P.xSet.Nontrivial := by rfl

/-- **Assumption 3** (`\label{ass:time2}`, finite horizon $\mathcal{T} = \{t_0, \dots, t_T\}$):
bounded minimizer drift $\sigma_{\ell+1}$, Lipschitz-in-time variation $L_t$, and bounded sampling
interval $\Delta$. -/
def HasBoundedTimeVariation (P : FeedbackProblem N nBlock mBlock) (T : ℕ)
    (LtTime Δ : ℝ) (σ : ℕ → ℝ) : Prop :=
  0 < LtTime ∧ 0 < Δ ∧ (∀ ℓ ≤ T, 0 < σ ℓ) ∧
    ∀ ℓ < T,
      ‖P.xStar (ℓ + 1) - P.xStar ℓ‖ ≤ σ (ℓ + 1) ∧
      (∀ x ∈ P.xSet, ∀ y ∈ P.ySet,
        |P.obj (ℓ + 1) x y - P.obj ℓ x y| ≤ LtTime * |P.t (ℓ + 1) - P.t ℓ|) ∧
      |P.t (ℓ + 1) - P.t ℓ| ≤ Δ

theorem hasBoundedTimeVariation_def (P : FeedbackProblem N nBlock mBlock) (T : ℕ)
    (LtTime Δ : ℝ) (σ : ℕ → ℝ) :
    P.HasBoundedTimeVariation T LtTime Δ σ ↔
      0 < LtTime ∧ 0 < Δ ∧ (∀ ℓ ≤ T, 0 < σ ℓ) ∧
        ∀ ℓ < T,
          ‖P.xStar (ℓ + 1) - P.xStar ℓ‖ ≤ σ (ℓ + 1) ∧
          (∀ x ∈ P.xSet, ∀ y ∈ P.ySet,
            |P.obj (ℓ + 1) x y - P.obj ℓ x y| ≤ LtTime * |P.t (ℓ + 1) - P.t ℓ|) ∧
          |P.t (ℓ + 1) - P.t ℓ| ≤ Δ := by rfl

/-- **Assumption 3** (`\label{ass:time2}`, unbounded horizon $\ell \in \mathbb{N}_0$). -/
def HasBoundedTimeVariationInf (P : FeedbackProblem N nBlock mBlock)
    (LtTime Δ : ℝ) (σ : ℕ → ℝ) : Prop :=
  0 < LtTime ∧ 0 < Δ ∧ (∀ ℓ : ℕ, 0 < σ ℓ) ∧
    ∀ ℓ : ℕ,
      ‖P.xStar (ℓ + 1) - P.xStar ℓ‖ ≤ σ (ℓ + 1) ∧
      (∀ x ∈ P.xSet, ∀ y ∈ P.ySet,
        |P.obj (ℓ + 1) x y - P.obj ℓ x y| ≤ LtTime * |P.t (ℓ + 1) - P.t ℓ|) ∧
      |P.t (ℓ + 1) - P.t ℓ| ≤ Δ

theorem hasBoundedTimeVariationInf_def (P : FeedbackProblem N nBlock mBlock)
    (LtTime Δ : ℝ) (σ : ℕ → ℝ) :
    P.HasBoundedTimeVariationInf LtTime Δ σ ↔
      0 < LtTime ∧ 0 < Δ ∧ (∀ ℓ : ℕ, 0 < σ ℓ) ∧
        ∀ ℓ : ℕ,
          ‖P.xStar (ℓ + 1) - P.xStar ℓ‖ ≤ σ (ℓ + 1) ∧
          (∀ x ∈ P.xSet, ∀ y ∈ P.ySet,
            |P.obj (ℓ + 1) x y - P.obj ℓ x y| ≤ LtTime * |P.t (ℓ + 1) - P.t ℓ|) ∧
          |P.t (ℓ + 1) - P.t ℓ| ≤ Δ := by rfl

theorem HasBoundedTimeVariationInf.toFinite {P : FeedbackProblem N nBlock mBlock}
    {LtTime Δ : ℝ} {σ : ℕ → ℝ} (h : P.HasBoundedTimeVariationInf LtTime Δ σ) (T : ℕ) :
    P.HasBoundedTimeVariation T LtTime Δ σ := by
  exact ⟨h.1, h.2.1, fun ℓ _ ↦ h.2.2.1 ℓ, fun ℓ _ ↦ h.2.2.2 ℓ⟩

/-! ### Canonical Smoothness and Error-Bound Constants on Compact $\mathcal{X}, \mathcal{Y}$ -/

/-- Upper bound $L_{x,\ell} = \sup_{x \in \mathcal{X}} \lVert \nabla_x^2 f(x; t_\ell) \rVert$ on
the Hessian operator norm of $f(\cdot; t_\ell)$ over $\mathcal{X}$, serving as the Lipschitz
constant of $\nabla_x f(\cdot; t_\ell)$ on $\mathcal{X}$. -/
noncomputable def Lx (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : ℝ :=
  sSup ((fun x ↦ ‖fderiv ℝ (gradient (P.f ℓ)) x‖) '' P.xSet)

theorem Lx_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.Lx ℓ = sSup ((fun x ↦ ‖fderiv ℝ (gradient (P.f ℓ)) x‖) '' P.xSet) := by rfl

/-- Upper bound $L_{y,\ell} = \sup_{y \in \widehat{\mathcal{Y}}}
\lVert \nabla_y^2 g(y; t_\ell) \rVert$ on the Hessian operator norm of $g(\cdot; t_\ell)$ over
$\widehat{\mathcal{Y}} \supseteq \mathcal{Y}$, serving as the Lipschitz constant of
$\nabla_y g(\cdot; t_\ell)$ across both true and asynchronously assembled output vectors. -/
noncomputable def Ly (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : ℝ :=
  sSup ((fun y ↦ ‖fderiv ℝ (gradient (P.g ℓ)) y‖) '' P.yBox)

theorem Ly_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.Ly ℓ = sSup ((fun y ↦ ‖fderiv ℝ (gradient (P.g ℓ)) y‖) '' P.yBox) := by rfl

/-- Strictly positive upper bound $M_{x,\ell} > 0$ on $\lVert \nabla_x f(x; t_\ell) \rVert$ over
$x \in \mathcal{X}$ (`\eqref{eq:gradbound}`). -/
noncomputable def Mx (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : ℝ :=
  max (P.Lx ℓ) (sSup ((fun x ↦ ‖gradient (P.f ℓ) x‖) '' P.xSet))

theorem Mx_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.Mx ℓ = max (P.Lx ℓ) (sSup ((fun x ↦ ‖gradient (P.f ℓ) x‖) '' P.xSet)) := by rfl

/-- Strictly positive upper bound $M_{y,\ell} > 0$ on $\lVert \nabla_y g(y; t_\ell) \rVert$ over
$y \in \widehat{\mathcal{Y}} \supseteq \mathcal{Y}$ (`\eqref{eq:gradbound}`). -/
noncomputable def My (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : ℝ :=
  max (P.Ly ℓ) (sSup ((fun y ↦ ‖gradient (P.g ℓ) y‖) '' P.yBox))

theorem My_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.My ℓ = max (P.Ly ℓ) (sSup ((fun y ↦ ‖gradient (P.g ℓ) y‖) '' P.yBox)) := by rfl

/-- Lipschitz constant $L_{J,\ell} = \sqrt{M_{x,\ell}^2 + M_{y,\ell}^2} > 0$ of $J(\cdot, \cdot;
t_\ell)$ on $\mathcal{X} \times \mathcal{Y}$ with respect to the Euclidean stacked norm. -/
noncomputable def LJ (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : ℝ :=
  Real.sqrt (P.Mx ℓ ^ 2 + P.My ℓ ^ 2)

theorem LJ_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.LJ ℓ = Real.sqrt (P.Mx ℓ ^ 2 + P.My ℓ ^ 2) := by rfl

/-- Lipschitz constant $L_\ell = \sqrt{L_{x,\ell}^2 + (\lVert C \rVert L_{y,\ell})^2} > 0$ of
$\nabla_x J(\cdot, \cdot; t_\ell)$ on $\mathcal{X} \times \mathcal{Y}$ with respect to the
Euclidean stacked norm. -/
noncomputable def Lt (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : ℝ :=
  Real.sqrt (P.Lx ℓ ^ 2 + (‖P.C‖ * P.Ly ℓ) ^ 2)

theorem Lt_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.Lt ℓ = Real.sqrt (P.Lx ℓ ^ 2 + (‖P.C‖ * P.Ly ℓ) ^ 2) := by rfl

/-- Composite reduced-gradient smoothness constant
$K_\ell = L_{x,\ell} + L_{y,\ell}\lVert C\rVert^2$ from Lemma 8. -/
noncomputable def KConst (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) : ℝ :=
  P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2

theorem KConst_def (P : FeedbackProblem N nBlock mBlock) (ℓ : ℕ) :
    P.KConst ℓ = P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2 := by rfl

/-- Error-bound constant $\lambda = (K_\ell + 1) / p > 0$ for $\tilde{J}(\cdot; t_\ell)$ under
$p$-strong convexity. -/
noncomputable def errBoundLam (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (ℓ : ℕ) : ℝ :=
  (P.KConst ℓ + 1) / p

theorem errBoundLam_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (ℓ : ℕ) :
    P.errBoundLam p ℓ = (P.KConst ℓ + 1) / p := by rfl

end FeedbackProblem

end Papers.arxiv_2312_00646
