module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Gao, Yunfei Qu, Chunfeng Cui, Deren
   Han, "Improving the generalization via coupled tensor norm regularization", arXiv:2302.11780
   (v1), https://arxiv.org/abs/2302.11780v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coupled Tensor Norm Regularization, Concatenation Subdifferentials, and Smoothness

This module formalizes the tensor preliminaries, overlapped coupled tensor-matrix norm,
epigraphical Clarke regularity and finite-sum subdifferential calculus, empirical classification
risk with mode-1 coupled nuclear regularization, the subdifferential and nonsmoothness theory of
the horizontal matrix concatenation function, and the convexity/smoothness versus
nonconvexity/nonsmoothness analysis of the coupled regularizer from Sections 2 and 3 (up to
Subsection 3.1) of Ying Gao, Yunfei Qu, Chunfeng Cui, and Deren Han, *"Improving the
generalization via coupled tensor norm regularization"*, `arXiv:2302.11780v1`. All declarations
in this module are proved in Lean with standard Lean axioms.

## Main declarations

- `multilinearRank`, `modeUnfold_tuckerDecomp_eval`, `rank_modeUnfold_tuckerDecomp_eval_le`,
  `multilinearRank_le_dim`, `multilinearRank_le_cpRank`, `coupledTensorNorm`,
  `coupledTensorNorm_eq_zero_iff`, `convexOn_coupledTensorNorm`: tensor unfoldings & coupled norm.
- `IsClarkeRegularFunAt`, `isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff`,
  `isClarkeRegularFunAt_coe_of_isProxRegularAt`, `isClarkeRegularFunAt_coe_sum`,
  `clarkeSubdiff_sum_eq_of_isClarkeRegularFunAt`, `limitingSubdiff_sum_eq_of_isClarkeRegularFunAt`,
  `innerLimitingSubdiff_sum_eq_of_isClarkeRegularFunAt`: Clarke regularity & finite-sum rules.
- `empiricalLoss`, `concatNuclearFun`, `concatNuclearSubdiff`, `coupledReg`, `regularizedModelObj`,
  `coupledTensorNorm_zero_mode_eq`, `isMinOn_coupledTensorNorm_iff_regularizedModelObj`: model.
- `fromCols_eq_mul_add`, `not_exists_seminorm_eq_concatNuclearFun`, `convexOn_concatNuclearFun`,
  `mem_concatNuclearSubdiff_iff_exists_witness`,
  `not_differentiableAt_concatNuclearFun_zero_of_rank_lt`: concatenation subdifferential theory.
- `convexOn_coupledReg_of_affineMap`, `convexOn_coupledReg_of_linearMap`,
  `thm32_hasGradientAt_coupledReg_mul`, `thm32_differentiable_coupledReg_mul`,
  `thm32_hasGradientAt_coupledReg_mulTranspose`, `thm32_differentiable_coupledReg_mulTranspose`,
  `erratum_thm32ii_counterexample`, `relu`, `reluTwoLayerFeature`,
  `not_convexOn_coupledReg_reluTwoLayerFeature`,
  `exists_not_differentiableAt_coupledReg_reluTwoLayerFeature`: regularizer smoothness & ReLU.

## Source correspondence

- **Section 2**: `multilinearRank`,
  `modeUnfold_tuckerDecomp_eval`, `coupledTensorNorm`, `IsClarkeRegularFunAt`,
  `clarkeSubdiff_sum_eq_of_isClarkeRegularFunAt`, `limitingSubdiff_sum_eq_of_isClarkeRegularFunAt`.
- **Section 3**: `empiricalLoss`,
  `coupledTensorNorm_zero_mode_eq`, `coupledReg`, `regularizedModelObj`,
  `isMinOn_coupledTensorNorm_iff_regularizedModelObj`.
- **Theorems 3.1 & 3.2**: `mem_concatNuclearSubdiff_iff_exists_witness`,
  `not_differentiableAt_concatNuclearFun_zero_of_rank_lt`, `thm32_hasGradientAt_coupledReg_mul`,
  `thm32_hasGradientAt_coupledReg_mulTranspose`, `erratum_thm32ii_counterexample`,
  `not_convexOn_coupledReg_reluTwoLayerFeature`,
  `exists_not_differentiableAt_coupledReg_reluTwoLayerFeature`.

## Formalization Notes

- **Section 3, Theorem 3.2(ii) (`arXiv:2302.11780v1`, `Manuscript.tex`, lines 419–420)**:
  Theorem 3.2(ii) asserts without qualification that whenever $f_\theta(\mathcal{X})$ is nonconvex
  and nonsmooth in $\theta$, $R(\theta) = \|X_{(1)}, f_\theta(\mathcal{X})\|_*$ is nonconvex and
  nonsmooth. Right-orthogonal invariance of the concatenated nuclear norm allows rotational
  symmetries to cancel both properties: for $X_{(1)} = I_2$ and
  $f_t = \begin{pmatrix} |t|\cos t & |t|\sin t \\ 0 & 0 \end{pmatrix}$, $f$ is not differentiable
  at $0$ and its $(0, 0)$ entry is neither convex nor concave on $\mathbb{R}$, whereas
  $R(t) = \sqrt{1 + t^2} + 1$ is globally convex and $C^\infty$ smooth
  (`erratum_thm32ii_counterexample`). On genuine two-layer ReLU networks (`reluTwoLayerFeature`),
  $R(\theta)$ is nonconvex (`not_convexOn_coupledReg_reluTwoLayerFeature`) and fails to be
  everywhere differentiable (`exists_not_differentiableAt_coupledReg_reluTwoLayerFeature`).
-/

@[expose] public section
namespace Papers.arxiv_2302_11780
open Filter Set
open scoped Matrix Topology Pointwise InnerProductSpace

/-! ### 1. Mode Unfoldings, Multilinear Rank, and Overlapped Coupled Tensor Norm -/
section CoupledTensorNorm
/-- Multilinear rank tuple `(R₁, …, R_d)` of an order-`d` real tensor `𝒳`. -/
noncomputable def multilinearRank {d : ℕ} {I : Fin d → ℕ}
    (𝒳 : ((k : Fin d) → Fin (I k)) → ℝ) : Fin d → ℕ := fun k ↦ (Matrix.modeUnfold k 𝒳).rank
/-- Definitional expansion of `multilinearRank`. -/
theorem multilinearRank_def {d : ℕ} {I : Fin d → ℕ} (𝒳 : ((k : Fin d) → Fin (I k)) → ℝ) :
    multilinearRank 𝒳 = fun k ↦ (Matrix.modeUnfold k 𝒳).rank := rfl
/-- Evaluation of `multilinearRank` at mode `k`. -/
@[simp, grind =] theorem multilinearRank_apply {d : ℕ} {I : Fin d → ℕ}
    (𝒳 : ((k : Fin d) → Fin (I k)) → ℝ) (k : Fin d) :
    multilinearRank 𝒳 k = (Matrix.modeUnfold k 𝒳).rank := rfl
/-- The multilinear rank of `0` vanishes in every mode. -/
@[grind =] theorem multilinearRank_zero {d : ℕ} {I : Fin d → ℕ} (k : Fin d) :
    multilinearRank (0 : ((j : Fin d) → Fin (I j)) → ℝ) k = 0 := by
  have h0 : Matrix.modeUnfold k (0 : ((j : Fin d) → Fin (I j)) → ℝ) = 0 := by ext _ _; rfl
  rw [multilinearRank_apply, h0, Matrix.rank_zero]
/-- Mode-`k` unfolding identity for a bundled Tucker decomposition `T`. -/
theorem modeUnfold_tuckerDecomp_eval {d : ℕ} {I r : Fin d → ℕ}
    (T : Matrix.TuckerDecomp d I r ℝ) (k : Fin d) :
    Matrix.modeUnfold k T.eval = T.factors k * Matrix.modeUnfold k T.core *
      (Matrix.modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ T.factors j.1))ᵀ :=
  Matrix.modeUnfold_multilinearContract k T.factors T.core
/-- Each mode-`k` multilinear rank of `T.eval` is bounded by the Tucker core size `r k`. -/
theorem rank_modeUnfold_tuckerDecomp_eval_le {d : ℕ} {I r : Fin d → ℕ}
    (T : Matrix.TuckerDecomp d I r ℝ) (k : Fin d) : multilinearRank T.eval k ≤ r k := by
  rw [multilinearRank_apply, modeUnfold_tuckerDecomp_eval, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left (T.factors k) _).trans
    ((T.factors k).rank_le_card_width.trans_eq (Fintype.card_fin (r k)))
/-- Mode-`k` multilinear rank is bounded by the mode dimension `I k`. -/
theorem multilinearRank_le_dim {d : ℕ} {I : Fin d → ℕ}
    (𝒳 : ((k : Fin d) → Fin (I k)) → ℝ) (k : Fin d) : multilinearRank 𝒳 k ≤ I k :=
  (Matrix.modeUnfold k 𝒳).rank_le_card_height.trans_eq (Fintype.card_fin (I k))
/-- Mode-`k` multilinear rank is bounded above by `Matrix.cpRank 𝒳`. -/
theorem multilinearRank_le_cpRank {d : ℕ} {I : Fin d → ℕ}
    (𝒳 : ((k : Fin d) → Fin (I k)) → ℝ) (k : Fin d) : multilinearRank 𝒳 k ≤ Matrix.cpRank 𝒳 :=
  Matrix.rank_modeUnfold_le_cpRank k 𝒳
/-- Overlapped coupled tensor-matrix norm `‖𝒳, A‖_c` coupling `𝒳` and `A` along mode `k`. -/
noncomputable def coupledTensorNorm {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J]
    [DecidableEq J] (k : Fin d) (𝒳 : ((j : Fin d) → Fin (I j)) → ℝ)
    (A : Matrix (Fin (I k)) J ℝ) : ℝ :=
  Matrix.nuclearNorm (Matrix.fromCols (Matrix.modeUnfold k 𝒳) A) +
    ∑ i ∈ Finset.univ.erase k, Matrix.nuclearNorm (Matrix.modeUnfold i 𝒳)
/-- Definitional expansion of `coupledTensorNorm`. -/
theorem coupledTensorNorm_def {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (k : Fin d) (𝒳 : ((j : Fin d) → Fin (I j)) → ℝ) (A : Matrix (Fin (I k)) J ℝ) :
    coupledTensorNorm k 𝒳 A = Matrix.nuclearNorm (Matrix.fromCols (Matrix.modeUnfold k 𝒳) A) +
      ∑ i ∈ Finset.univ.erase k, Matrix.nuclearNorm (Matrix.modeUnfold i 𝒳) := rfl
private lemma modeUnfold_zero_eq {d : ℕ} {I : Fin d → ℕ} (i : Fin d) :
    Matrix.modeUnfold i (0 : ((j : Fin d) → Fin (I j)) → ℝ) = 0 := by ext _ _; rfl
private lemma modeUnfold_neg_eq {d : ℕ} {I : Fin d → ℕ} (i : Fin d)
    (𝒳 : ((j : Fin d) → Fin (I j)) → ℝ) :
    Matrix.modeUnfold i (-𝒳) = -Matrix.modeUnfold i 𝒳 := by ext _ _; rfl
private lemma modeUnfold_smul_eq {d : ℕ} {I : Fin d → ℕ} (i : Fin d) (c : ℝ)
    (𝒳 : ((j : Fin d) → Fin (I j)) → ℝ) :
    Matrix.modeUnfold i (c • 𝒳) = c • Matrix.modeUnfold i 𝒳 := by ext _ _; rfl
private lemma modeUnfold_add_eq {d : ℕ} {I : Fin d → ℕ} (i : Fin d)
    (𝒳₁ 𝒳₂ : ((j : Fin d) → Fin (I j)) → ℝ) :
    Matrix.modeUnfold i (𝒳₁ + 𝒳₂) = Matrix.modeUnfold i 𝒳₁ + Matrix.modeUnfold i 𝒳₂ := by
  ext _ _; rfl
private lemma fromCols_zero_eq {m n₁ n₂ : Type*} :
    Matrix.fromCols (0 : Matrix m n₁ ℝ) (0 : Matrix m n₂ ℝ) = 0 := by ext _ (_ | _) <;> rfl
private lemma fromCols_neg_eq {m n₁ n₂ : Type*} (M : Matrix m n₁ ℝ) (N : Matrix m n₂ ℝ) :
    Matrix.fromCols (-M) (-N) = -Matrix.fromCols M N := by ext _ (_ | _) <;> rfl
private lemma fromCols_smul_eq {m n₁ n₂ : Type*} (c : ℝ) (M : Matrix m n₁ ℝ) (N : Matrix m n₂ ℝ) :
    Matrix.fromCols (c • M) (c • N) = c • Matrix.fromCols M N := by ext _ (_ | _) <;> rfl
private lemma fromCols_add_eq {m n₁ n₂ : Type*} (M₁ M₂ : Matrix m n₁ ℝ) (N₁ N₂ : Matrix m n₂ ℝ) :
    Matrix.fromCols (M₁ + M₂) (N₁ + N₂) = Matrix.fromCols M₁ N₁ + Matrix.fromCols M₂ N₂ := by
  ext _ (_ | _) <;> rfl
/-- Evaluating `coupledTensorNorm` on `(0, 0)` yields `0`. -/
@[simp, grind =] theorem coupledTensorNorm_zero {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J]
    [DecidableEq J] (k : Fin d) :
    coupledTensorNorm k (0 : ((j : Fin d) → Fin (I j)) → ℝ) (0 : Matrix (Fin (I k)) J ℝ) = 0 := by
  rw [coupledTensorNorm_def, modeUnfold_zero_eq, fromCols_zero_eq, Matrix.nuclearNorm_zero,
    zero_add]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [modeUnfold_zero_eq, Matrix.nuclearNorm_zero]
/-- Symmetry under joint negation. -/
@[simp, grind =] theorem coupledTensorNorm_neg {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J]
    [DecidableEq J] (k : Fin d) (𝒳 : ((j : Fin d) → Fin (I j)) → ℝ) (A : Matrix (Fin (I k)) J ℝ) :
    coupledTensorNorm k (-𝒳) (-A) = coupledTensorNorm k 𝒳 A := by
  rw [coupledTensorNorm_def, coupledTensorNorm_def, modeUnfold_neg_eq, fromCols_neg_eq,
    Matrix.nuclearNorm_neg]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [modeUnfold_neg_eq, Matrix.nuclearNorm_neg]
/-- Absolute homogeneity of `coupledTensorNorm` under joint scalar multiplication. -/
theorem coupledTensorNorm_smul {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (k : Fin d) (c : ℝ) (𝒳 : ((j : Fin d) → Fin (I j)) → ℝ) (A : Matrix (Fin (I k)) J ℝ) :
    coupledTensorNorm k (c • 𝒳) (c • A) = |c| * coupledTensorNorm k 𝒳 A := by
  rw [coupledTensorNorm_def, coupledTensorNorm_def, modeUnfold_smul_eq, fromCols_smul_eq,
    Matrix.nuclearNorm_smul, mul_add, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [modeUnfold_smul_eq, Matrix.nuclearNorm_smul]
/-- Nonnegativity of `coupledTensorNorm`. -/
theorem coupledTensorNorm_nonneg {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (k : Fin d) (𝒳 : ((j : Fin d) → Fin (I j)) → ℝ) (A : Matrix (Fin (I k)) J ℝ) :
    0 ≤ coupledTensorNorm k 𝒳 A :=
  add_nonneg (Matrix.nuclearNorm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Matrix.nuclearNorm_nonneg _)
/-- Subadditivity of `coupledTensorNorm` on the product space. -/
theorem coupledTensorNorm_add_le {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (k : Fin d) (𝒳₁ 𝒳₂ : ((j : Fin d) → Fin (I j)) → ℝ) (A₁ A₂ : Matrix (Fin (I k)) J ℝ) :
    coupledTensorNorm k (𝒳₁ + 𝒳₂) (A₁ + A₂) ≤
      coupledTensorNorm k 𝒳₁ A₁ + coupledTensorNorm k 𝒳₂ A₂ := by
  rw [coupledTensorNorm_def, coupledTensorNorm_def, coupledTensorNorm_def,
    modeUnfold_add_eq, fromCols_add_eq]
  have h1 := Matrix.nuclearNorm_add_le
    (Matrix.fromCols (Matrix.modeUnfold k 𝒳₁) A₁) (Matrix.fromCols (Matrix.modeUnfold k 𝒳₂) A₂)
  have h2 : ∑ i ∈ Finset.univ.erase k, Matrix.nuclearNorm (Matrix.modeUnfold i (𝒳₁ + 𝒳₂)) ≤
      (∑ i ∈ Finset.univ.erase k, Matrix.nuclearNorm (Matrix.modeUnfold i 𝒳₁)) +
        ∑ i ∈ Finset.univ.erase k, Matrix.nuclearNorm (Matrix.modeUnfold i 𝒳₂) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ by rw [modeUnfold_add_eq]; exact Matrix.nuclearNorm_add_le _ _
  linarith
/-- Definiteness of `coupledTensorNorm`: `coupledTensorNorm k 𝒳 A = 0 ↔ 𝒳 = 0 ∧ A = 0`. -/
@[simp] theorem coupledTensorNorm_eq_zero_iff {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J]
    [DecidableEq J] (k : Fin d) {𝒳 : ((j : Fin d) → Fin (I j)) → ℝ}
    {A : Matrix (Fin (I k)) J ℝ} : coupledTensorNorm k 𝒳 A = 0 ↔ 𝒳 = 0 ∧ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h𝒳, hA⟩ ↦ by rw [h𝒳, hA, coupledTensorNorm_zero]⟩
  rw [coupledTensorNorm_def] at h0
  have hfirst_nn := Matrix.nuclearNorm_nonneg (Matrix.fromCols (Matrix.modeUnfold k 𝒳) A)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase k, Matrix.nuclearNorm (Matrix.modeUnfold i 𝒳) :=
    Finset.sum_nonneg fun _ _ ↦ Matrix.nuclearNorm_nonneg _
  have hfc : Matrix.fromCols (Matrix.modeUnfold k 𝒳) A = 0 :=
    Matrix.nuclearNorm_eq_zero_iff.mp (by linarith)
  refine ⟨funext fun idx ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · let rest : (j : {j : Fin d // j ≠ k}) → Fin (I j) := fun j ↦ idx j.1
    have hval := congrFun (congrFun hfc (idx k)) (Sum.inl rest)
    simp only [Matrix.fromCols_apply_inl, Matrix.modeUnfold_apply, Matrix.zero_apply] at hval
    have hidx : (fun j : Fin d ↦ if h : j = k then h ▸ idx k else rest ⟨j, h⟩) = idx :=
      funext fun j ↦ by
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj, rest]
    rwa [hidx] at hval
  · simpa only [Matrix.fromCols_apply_inr, Matrix.zero_apply] using
      congrFun (congrFun hfc i) (Sum.inr j)
/-- Joint convexity of `(𝒳, A) ↦ coupledTensorNorm k 𝒳 A` on the product space. -/
theorem convexOn_coupledTensorNorm {d : ℕ} {I : Fin d → ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (k : Fin d) :
    ConvexOn ℝ (Set.univ : Set ((((j : Fin d) → Fin (I j)) → ℝ) × Matrix (Fin (I k)) J ℝ))
      (fun p ↦ coupledTensorNorm k p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb _ ↦ ?_⟩
  calc coupledTensorNorm k (a • p.1 + b • q.1) (a • p.2 + b • q.2)
      ≤ coupledTensorNorm k (a • p.1) (a • p.2) + coupledTensorNorm k (b • q.1) (b • q.2) :=
        coupledTensorNorm_add_le k _ _ _ _
    _ = a * coupledTensorNorm k p.1 p.2 + b * coupledTensorNorm k q.1 q.2 := by
        rw [coupledTensorNorm_smul, coupledTensorNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
end CoupledTensorNorm

/-! ### 2. Epigraphical Clarke Regularity and Finite-Sum Subdifferential Calculus -/
section VariationalRegularity
/-- Epigraphical Clarke regularity of `f : E → EReal` at `x`: `f x` is finite and
`VariationalAnalysis.epigraph f` is normally regular at `(x, (f x).toReal)`. -/
def IsClarkeRegularFunAt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Prop :=
  f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
    VariationalAnalysis.IsNormallyRegularAt (VariationalAnalysis.epigraph f) (x, (f x).toReal)
/-- Definitional expansion of `IsClarkeRegularFunAt`. -/
theorem isClarkeRegularFunAt_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : IsClarkeRegularFunAt f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      VariationalAnalysis.IsNormallyRegularAt
        (VariationalAnalysis.epigraph f) (x, (f x).toReal) := Iff.rfl
/-- Logical characterization of `IsClarkeRegularFunAt`. -/
@[simp, grind =] theorem isClarkeRegularFunAt_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} : IsClarkeRegularFunAt f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      VariationalAnalysis.IsNormallyRegularAt
        (VariationalAnalysis.epigraph f) (x, (f x).toReal) := Iff.rfl
/-- Under `IsClarkeRegularFunAt f x`, `limitingSubdiff f x = frechetSubdiff f x`. -/
theorem IsClarkeRegularFunAt.limitingSubdiff_eq_frechetSubdiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
    (hf : IsClarkeRegularFunAt f x) :
    VariationalAnalysis.limitingSubdiff f x = VariationalAnalysis.frechetSubdiff f x := by
  rcases hf with ⟨hbot, htop, _, hcone⟩
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  ext ξ; rw [VariationalAnalysis.mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hfx,
    VariationalAnalysis.mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfx,
    hcone, VariationalAnalysis.epigraph_def]
/-- Under `IsClarkeRegularFunAt f x`, `erealClarkeSubdiff f x = frechetSubdiff f x`. -/
theorem IsClarkeRegularFunAt.erealClarkeSubdiff_eq_frechetSubdiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
    (hf : IsClarkeRegularFunAt f x) :
    VariationalAnalysis.erealClarkeSubdiff f x = VariationalAnalysis.frechetSubdiff f x := by
  rcases hf with ⟨hbot, htop, _, hcone⟩
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  ext ξ; rw [VariationalAnalysis.mem_erealClarkeSubdiff_iff, hcone,
    (VariationalAnalysis.convex_frechetNormalCone _ _).convexHull_eq,
    (VariationalAnalysis.isClosed_frechetNormalCone _ _).closure_eq,
    VariationalAnalysis.mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfx,
    VariationalAnalysis.epigraph_def]; simp [hbot, htop]
/-- Every finite convex function `g : E → ℝ` on a real normed space is epigraphically Clarke
regular at every `x : E`. -/
theorem isClarkeRegularFunAt_coe_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (x : E) :
    IsClarkeRegularFunAt (fun y ↦ (g y : EReal)) x := by
  have hepi_conv : Convex ℝ (VariationalAnalysis.epigraph (fun y ↦ (g y : EReal))) := by
    intro p hp q hq a b ha hb hab
    simp only [VariationalAnalysis.mem_epigraph_iff, EReal.coe_le_coe_iff] at hp hq ⊢
    exact (by simpa [smul_eq_mul] using hg.2 (mem_univ p.1) (mem_univ q.1) ha hb hab :
      g (a • p.1 + b • q.1) ≤ a * g p.1 + b * g q.1).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, hepi_conv.isNormallyRegularAt (by simp)⟩
private lemma epigraph_snd_nonpos_of_mem_limitingNormalCone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {p : E × ℝ}
    {Φ : (E × ℝ) →L[ℝ] ℝ}
    (hΦ : Φ ∈ VariationalAnalysis.limitingNormalCone (VariationalAnalysis.epigraph f) p) :
    Φ (0, 1) ≤ 0 := by
  rcases hΦ with ⟨u, η, hmem, _, hη⟩
  refine le_of_tendsto'
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.tendsto Φ).comp hη) fun n ↦ ?_
  have hn := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.mp (hmem n)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := hn.2 ε hε
  let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
  have hsub : ((u n).1, (u n).2 + t) - u n = t • ((0 : E), (1 : ℝ)) := by ext <;> simp
  have hnorm : ‖((u n).1, (u n).2 + t) - u n‖ = t := by
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, Prod.norm_def]; simp
  have hineq := hball ((u n).1, (u n).2 + t)
    (hn.1.trans (EReal.coe_le_coe_iff.mpr (by linarith))) (hnorm.symm ▸ half_lt_self hδ)
  rw [hnorm, hsub, (η n).map_smul, smul_eq_mul] at hineq
  have hle : η n (0, 1) ≤ ε := (mul_le_mul_iff_right₀ ht).mp (by linarith)
  change η n (0, 1) ≤ 0 + ε; linarith
/-- On a finite-dimensional real Hilbert space, a locally Lipschitz `g : H → ℝ` is epigraphically
Clarke regular at `x` iff `frechetSubdiff (g · : EReal) x = clarkeSubdiff g x`. -/
theorem isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → ℝ} {x : H} (hg : VariationalAnalysis.IsLocallyLipschitzAt g x) :
    IsClarkeRegularFunAt (fun y ↦ (g y : EReal)) x ↔
      VariationalAnalysis.frechetSubdiff (fun y ↦ (g y : EReal)) x =
        VariationalAnalysis.clarkeSubdiff g x := by
  let f : H → EReal := fun y ↦ (g y : EReal)
  refine ⟨fun hreg ↦ by
    rw [← hreg.erealClarkeSubdiff_eq_frechetSubdiff,
      VariationalAnalysis.erealClarkeSubdiff_coe_eq_clarkeSubdiff hg], fun heq ↦ ?_⟩
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ⟨by simp, Subset.antisymm ?_
    (VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone _ _)⟩⟩
  intro Φ hΦ
  rcases eq_or_lt_of_le (epigraph_snd_nonpos_of_mem_limitingNormalCone hΦ) with hsnd0 | hsnd_neg
  · have hΦ_decomp : Φ = (Φ.comp (.inl ℝ H ℝ)).comp (.fst ℝ H ℝ) :=
      ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
        have hvt : (v, t) = (v, 0) + t • ((0 : H), (1 : ℝ)) := by ext <;> simp
        change Φ (v, t) = Φ (v, 0)
        rw [hvt, Φ.map_add, Φ.map_smul, smul_eq_mul, hsnd0, mul_zero, add_zero]
    have hhor : Φ.comp (.inl ℝ H ℝ) ∈ VariationalAnalysis.horizonSubdiff f x := by
      rw [← VariationalAnalysis.mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone
        hg.isLocallyLowerSemicontinuousAt_coe, ← hΦ_decomp]; exact hΦ
    rw [VariationalAnalysis.horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hg,
      Set.mem_singleton_iff] at hhor
    rw [hΦ_decomp, hhor, ContinuousLinearMap.zero_comp]
    exact VariationalAnalysis.zero_mem_frechetNormalCone_iff.mpr (by simp)
  · let c : ℝ := -(Φ (0, 1)); have hc : 0 < c := neg_pos.mpr hsnd_neg
    let ξ : H →L[ℝ] ℝ := c⁻¹ • Φ.comp (.inl ℝ H ℝ)
    have hΦ_eq : c⁻¹ • Φ = VariationalAnalysis.epigraphLinear ξ :=
      ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
        have hvt : (v, t) = (v, 0) + t • ((0 : H), (1 : ℝ)) := by ext <;> simp
        simp only [smul_apply, VariationalAnalysis.epigraphLinear_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul, ξ]
        rw [hvt, Φ.map_add, Φ.map_smul, smul_eq_mul, show Φ (0, 1) = -c by simp [c]]
        field_simp [hc.ne']; ring
    have hfx : f x = (g x : EReal) := rfl
    have hξ_lim : ξ ∈ VariationalAnalysis.limitingSubdiff f x := by
      rw [VariationalAnalysis.mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hfx,
        ← hΦ_eq]
      exact VariationalAnalysis.smul_mem_limitingNormalCone (inv_nonneg.mpr hc.le)
        (by simpa [f] using hΦ)
    have hξ_cl : ξ ∈ VariationalAnalysis.clarkeSubdiff g x := by
      rw [VariationalAnalysis.clarkeSubdiff_eq_convexHull_limitingSubdiff hg]
      exact subset_convexHull ℝ _ hξ_lim
    have hepi :=
      (VariationalAnalysis.mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hfx).mp
        (heq ▸ hξ_cl)
    rw [← VariationalAnalysis.epigraph_def f] at hepi
    have hscale := VariationalAnalysis.smul_mem_frechetNormalCone hc.le hepi
    rw [← hΦ_eq, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hscale
    simpa [f] using hscale
private lemma innerSL_toDual_symm_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [show innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) =
    InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm ξ) from by ext _; rfl,
    LinearIsometryEquiv.apply_symm_apply]
/-- Every locally Lipschitz prox-regular function on a finite-dimensional real Hilbert space is
epigraphically Clarke regular. -/
theorem isClarkeRegularFunAt_coe_of_isProxRegularAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → ℝ} {x : H} (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g x)
    (hg_prox : VariationalAnalysis.IsProxRegularAt (fun y ↦ (g y : EReal)) x) :
    IsClarkeRegularFunAt (fun y ↦ (g y : EReal)) x := by
  rw [isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff hg_lip]
  have hprimal : VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (g y : EReal)) x =
      VariationalAnalysis.clarkeGradSubdiff g x := by
    rw [← hg_prox.innerLimitingSubdiff_eq_innerFrechetSubdiff,
      hg_prox.innerLimitingSubdiff_eq_clarkeGradSubdiff hg_lip]
  ext ξ
  simpa only [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_clarkeGradSubdiff_iff, innerSL_toDual_symm_eq] using
    Set.ext_iff.mp hprimal ((InnerProductSpace.toDual ℝ H).symm ξ)
private lemma clarkeSubdiff_add_subset_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f₁ f₂ : H → ℝ} {x : H} (hf₁ : VariationalAnalysis.IsLocallyLipschitzAt f₁ x)
    (hf₂ : VariationalAnalysis.IsLocallyLipschitzAt f₂ x) :
    VariationalAnalysis.clarkeSubdiff (f₁ + f₂) x ⊆
      VariationalAnalysis.clarkeSubdiff f₁ x + VariationalAnalysis.clarkeSubdiff f₂ x := by
  intro ξ hξ; let v := (InnerProductSpace.toDual ℝ H).symm ξ
  have hv : v ∈ VariationalAnalysis.clarkeGradSubdiff (f₁ + f₂) x := by
    simpa [VariationalAnalysis.mem_clarkeGradSubdiff_iff, v, innerSL_toDual_symm_eq] using hξ
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := VariationalAnalysis.clarkeGradSubdiff_add_subset hf₁ hf₂ hv
  refine ⟨innerSL ℝ v₁, hv₁, innerSL ℝ v₂, hv₂, ?_⟩; change innerSL ℝ v₁ + innerSL ℝ v₂ = ξ
  rw [← map_add (innerSL ℝ), show v₁ + v₂ = v from hv_eq, innerSL_toDual_symm_eq]
private lemma isLocallyLipschitzAt_sum_finset {E ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  | insert a t ha ih =>
    exact (show (fun y ↦ ∑ i ∈ insert a t, f i y) = f a + fun y ↦ ∑ i ∈ t, f i y from
      funext fun _ ↦ Finset.sum_insert ha) ▸ (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Subadditivity of `clarkeSubdiff` over finite sums of locally Lipschitz functions. -/
theorem clarkeSubdiff_sum_subset
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (s : Finset ι) {f : ι → H → ℝ} {x : H}
    (hf : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x) :
    VariationalAnalysis.clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x ⊆
      ∑ i ∈ s, VariationalAnalysis.clarkeSubdiff (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : H ↦ (0 : ℝ)) = (0 : H → ℝ) from rfl]
  | insert a t ha ih =>
    have ht_lip : ∀ i ∈ t, VariationalAnalysis.IsLocallyLipschitzAt (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    intro ξ hξ
    have hξ' : ξ ∈ VariationalAnalysis.clarkeSubdiff (f a + fun y ↦ ∑ i ∈ t, f i y) x := by
      simpa [show (fun y ↦ ∑ i ∈ insert a t, f i y) = f a + fun y ↦ ∑ i ∈ t, f i y from
        funext fun _ ↦ Finset.sum_insert ha] using hξ
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩ := clarkeSubdiff_add_subset_hilbert
      (hf a (Finset.mem_insert_self a t)) (isLocallyLipschitzAt_sum_finset t ht_lip) hξ'
    rw [Finset.sum_insert ha]; exact Set.add_mem_add hξ₁ (ih ht_lip hξ₂)
private lemma sum_frechetSubdiff_coe_subset
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E) :
    ∑ i ∈ s, VariationalAnalysis.frechetSubdiff (fun y ↦ (f i y : EReal)) x ⊆
      VariationalAnalysis.frechetSubdiff (fun y ↦ ((∑ i ∈ s, f i y : ℝ) : EReal)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ξ hξ; rw [Finset.sum_empty, Set.mem_zero] at hξ; subst hξ
    rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
    exact fun _ _ ↦ Eventually.of_forall fun _ ↦ by
      simp only [Finset.sum_empty, zero_apply, add_zero, zero_sub, Left.neg_nonpos_iff]
      positivity
  | insert a t ha ih =>
    intro ξ hξ; rw [Finset.sum_insert ha] at hξ
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩ := Set.mem_add.mp hξ
    rw [show (fun y ↦ ((∑ i ∈ insert a t, f i y : ℝ) : EReal)) =
      (fun y ↦ (f a y : EReal)) + fun y ↦ ((∑ i ∈ t, f i y : ℝ) : EReal) from
      funext fun _ ↦ by simp [Finset.sum_insert ha]]
    exact VariationalAnalysis.add_mem_frechetSubdiff
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hξ₁ (ih hξ₂)
/-- Exact Fréchet–Clarke sum rule on a real Hilbert space when each summand satisfies
`frechetSubdiff = clarkeSubdiff`. -/
theorem frechetSubdiff_sum_eq_clarkeSubdiff_sum
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (s : Finset ι) {f : ι → H → ℝ} {x : H}
    (hf_lip : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x)
    (hf_reg : ∀ i ∈ s, VariationalAnalysis.frechetSubdiff (fun y ↦ (f i y : EReal)) x =
      VariationalAnalysis.clarkeSubdiff (f i) x) :
    VariationalAnalysis.frechetSubdiff (fun y ↦ ((∑ i ∈ s, f i y : ℝ) : EReal)) x =
        VariationalAnalysis.clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x ∧
      VariationalAnalysis.clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x =
        ∑ i ∈ s, VariationalAnalysis.clarkeSubdiff (f i) x := by
  have h₁ : ∑ i ∈ s, VariationalAnalysis.clarkeSubdiff (f i) x ⊆
      VariationalAnalysis.frechetSubdiff (fun y ↦ ((∑ i ∈ s, f i y : ℝ) : EReal)) x :=
    (Finset.sum_congr rfl fun i hi ↦ (hf_reg i hi).symm) ▸ sum_frechetSubdiff_coe_subset s f x
  have h₂ := VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x
  have h₃ := clarkeSubdiff_sum_subset s hf_lip
  exact ⟨Subset.antisymm h₂ (h₃.trans h₁), Subset.antisymm h₃ (h₁.trans h₂)⟩
/-- Preservation of epigraphical Clarke regularity under finite sums of locally Lipschitz functions
on a finite-dimensional real Hilbert space. -/
theorem isClarkeRegularFunAt_coe_sum
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (s : Finset ι) {f : ι → H → ℝ} {x : H}
    (hf_lip : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x)
    (hf_reg : ∀ i ∈ s, IsClarkeRegularFunAt (fun y ↦ (f i y : EReal)) x) :
    IsClarkeRegularFunAt (fun y ↦ ((∑ i ∈ s, f i y : ℝ) : EReal)) x := by
  rw [isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff
    (isLocallyLipschitzAt_sum_finset s hf_lip)]
  exact (frechetSubdiff_sum_eq_clarkeSubdiff_sum s hf_lip fun i hi ↦
    (isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff (hf_lip i hi)).mp
      (hf_reg i hi)).1
/-- Exact Clarke subdifferential sum equality `∂(∑ i ∈ s, f i)(x) = ∑ i ∈ s, ∂(f i)(x)`. -/
theorem clarkeSubdiff_sum_eq_of_isClarkeRegularFunAt
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (s : Finset ι) {f : ι → H → ℝ} {x : H}
    (hf_lip : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x)
    (hf_reg : ∀ i ∈ s, IsClarkeRegularFunAt (fun y ↦ (f i y : EReal)) x) :
    VariationalAnalysis.clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, VariationalAnalysis.clarkeSubdiff (f i) x :=
  (frechetSubdiff_sum_eq_clarkeSubdiff_sum s hf_lip fun i hi ↦
    (isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff (hf_lip i hi)).mp
      (hf_reg i hi)).2
/-- Exact Mordukhovich limiting subdifferential sum equality on a finite-dimensional Hilbert space.
-/
theorem limitingSubdiff_sum_eq_of_isClarkeRegularFunAt
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (s : Finset ι) {f : ι → H → ℝ} {x : H}
    (hf_lip : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x)
    (hf_reg : ∀ i ∈ s, IsClarkeRegularFunAt (fun y ↦ (f i y : EReal)) x) :
    VariationalAnalysis.limitingSubdiff (fun y ↦ ((∑ i ∈ s, f i y : ℝ) : EReal)) x =
      ∑ i ∈ s, VariationalAnalysis.limitingSubdiff (fun y ↦ (f i y : EReal)) x := by
  have hsum_reg := isClarkeRegularFunAt_coe_sum s hf_lip hf_reg
  rw [hsum_reg.limitingSubdiff_eq_frechetSubdiff,
    (isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff
      (isLocallyLipschitzAt_sum_finset s hf_lip)).mp hsum_reg,
    clarkeSubdiff_sum_eq_of_isClarkeRegularFunAt s hf_lip hf_reg]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(hf_reg i hi).limitingSubdiff_eq_frechetSubdiff,
    (isClarkeRegularFunAt_coe_iff_frechetSubdiff_eq_clarkeSubdiff (hf_lip i hi)).mp (hf_reg i hi)]
/-- Exact Riesz-identified primal limiting subdifferential sum equality. -/
theorem innerLimitingSubdiff_sum_eq_of_isClarkeRegularFunAt
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (s : Finset ι) {f : ι → H → ℝ} {x : H}
    (hf_lip : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x)
    (hf_reg : ∀ i ∈ s, IsClarkeRegularFunAt (fun y ↦ (f i y : EReal)) x) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ ((∑ i ∈ s, f i y : ℝ) : EReal)) x =
      ∑ i ∈ s, VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f i y : EReal)) x := by
  classical
  let Φ := InnerProductSpace.toDual ℝ H
  have hpre_sum : ∀ (t : Finset ι) (A : ι → Set (H →L[ℝ] ℝ)),
      (innerSL ℝ) ⁻¹' (∑ i ∈ t, A i) = ∑ i ∈ t, (innerSL ℝ) ⁻¹' A i := fun t A ↦ by
    induction t using Finset.induction_on with
    | empty =>
      ext g; simp only [Finset.sum_empty, Set.mem_preimage, Set.mem_zero]
      exact ⟨fun h ↦ by simpa [innerSL_apply_apply] using DFunLike.congr_fun h g,
        fun h ↦ by simp [h]⟩
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; ext g
      simp only [Set.mem_preimage, Set.mem_add]
      refine ⟨fun ⟨ξ₁, hξ₁, ξ₂, hξ₂, heq⟩ ↦ ?_, fun ⟨g₁, hg₁, g₂, hg₂, heq⟩ ↦ ?_⟩
      · have hv₁ : Φ.symm ξ₁ ∈ (innerSL ℝ) ⁻¹' A a := by
          change innerSL ℝ (Φ.symm ξ₁) ∈ A a; rwa [innerSL_toDual_symm_eq]
        have hv₂_pre : Φ.symm ξ₂ ∈ (innerSL ℝ) ⁻¹' (∑ i ∈ t, A i) := by
          change innerSL ℝ (Φ.symm ξ₂) ∈ ∑ i ∈ t, A i; rwa [innerSL_toDual_symm_eq]
        refine ⟨Φ.symm ξ₁, hv₁, Φ.symm ξ₂, (Set.ext_iff.mp ih _).mp hv₂_pre, Φ.injective ?_⟩
        rw [map_add, Φ.apply_symm_apply, Φ.apply_symm_apply]; exact heq.trans (by ext _; rfl)
      · subst heq
        exact ⟨innerSL ℝ g₁, hg₁, innerSL ℝ g₂, (Set.ext_iff.mp ih _).mpr hg₂,
          (map_add (innerSL ℝ) g₁ g₂).symm⟩
  change (innerSL ℝ) ⁻¹' VariationalAnalysis.limitingSubdiff _ x =
    ∑ i ∈ s, (innerSL ℝ) ⁻¹' VariationalAnalysis.limitingSubdiff _ x
  rw [limitingSubdiff_sum_eq_of_isClarkeRegularFunAt s hf_lip hf_reg, hpre_sum]
end VariationalRegularity

/-! ### 3. Empirical Loss, Matrix Concatenation Function, and Regularized Model -/
section RegularizedModel
/-- Empirical classification risk `(1 / n) * ∑ i : Fin n, loss (model θ (samples i)) (labels i)`. -/
noncomputable def empiricalLoss {Θ X Y F : Type*} {n : ℕ} (samples : Fin n → X)
    (labels : Fin n → Y) (loss : F → Y → ℝ) (model : Θ → X → F) (θ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, loss (model θ (samples i)) (labels i)
/-- Definitional expansion of `empiricalLoss`. -/
theorem empiricalLoss_def {Θ X Y F : Type*} {n : ℕ} (samples : Fin n → X)
    (labels : Fin n → Y) (loss : F → Y → ℝ) (model : Θ → X → F) (θ : Θ) :
    empiricalLoss samples labels loss model θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, loss (model θ (samples i)) (labels i) := rfl
/-- Nonnegativity of `empiricalLoss` from nonnegative per-sample losses. -/
theorem empiricalLoss_nonneg {Θ X Y F : Type*} {n : ℕ} {samples : Fin n → X}
    {labels : Fin n → Y} {loss : F → Y → ℝ} {model : Θ → X → F} {θ : Θ}
    (hloss : ∀ i : Fin n, 0 ≤ loss (model θ (samples i)) (labels i)) :
    0 ≤ empiricalLoss samples labels loss model θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hloss i)
/-- Convexity of `empiricalLoss` whenever each per-sample composed loss is convex on `s`. -/
theorem convexOn_empiricalLoss {Θ X Y F : Type*} [AddCommMonoid Θ] [Module ℝ Θ] {n : ℕ}
    {s : Set Θ} (hs : Convex ℝ s) (samples : Fin n → X) (labels : Fin n → Y)
    (loss : F → Y → ℝ) (model : Θ → X → F)
    (hconv : ∀ i : Fin n, ConvexOn ℝ s (fun θ ↦ loss (model θ (samples i)) (labels i))) :
    ConvexOn ℝ s (empiricalLoss samples labels loss model) :=
  (show ConvexOn ℝ s (fun θ ↦ ∑ i : Fin n, loss (model θ (samples i)) (labels i)) from
    ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦ by
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (hconv i).2 hx hy ha hb hab⟩).smul
    (inv_nonneg.mpr (Nat.cast_nonneg n))
/-- Horizontal matrix concatenation nuclear function `g(ξ) = ‖[X, ξ]‖_*`. -/
noncomputable def concatNuclearFun {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (ξ : Matrix n c ℝ) : ℝ :=
  Matrix.nuclearNorm (Matrix.fromCols X ξ)
/-- Definitional expansion of `concatNuclearFun`. -/
theorem concatNuclearFun_def {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (ξ : Matrix n c ℝ) :
    concatNuclearFun X ξ = Matrix.nuclearNorm (Matrix.fromCols X ξ) := rfl
/-- Convex subdifferential of `concatNuclearFun X` at `ξ` with respect to `Matrix.frobeniusBilin`.
-/
noncomputable def concatNuclearSubdiff {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (ξ : Matrix n c ℝ) : Set (Matrix n c ℝ) :=
  TauCeti.subdifferential (Matrix.frobeniusBilin n c)
    (fun Z ↦ (concatNuclearFun X Z : EReal)) ξ
/-- Definitional expansion of `concatNuclearSubdiff`. -/
theorem concatNuclearSubdiff_def {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (ξ : Matrix n c ℝ) :
    concatNuclearSubdiff X ξ = TauCeti.subdifferential (Matrix.frobeniusBilin n c)
      (fun Z ↦ (concatNuclearFun X Z : EReal)) ξ := rfl
/-- Subgradient inequality characterization of `concatNuclearSubdiff X ξ`. -/
theorem mem_concatNuclearSubdiff_iff {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {X : Matrix n m ℝ} {ξ G : Matrix n c ℝ} :
    G ∈ concatNuclearSubdiff X ξ ↔ ∀ Z : Matrix n c ℝ,
      concatNuclearFun X ξ + Matrix.frobeniusBilin n c G (Z - ξ) ≤ concatNuclearFun X Z := by
  rw [concatNuclearSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun _ ↦ by rw [Matrix.frobeniusBilin_symm]
/-- Data-dependent coupled nuclear regularizer `R(θ) = ‖[X₁, f θ]‖_*`. -/
noncomputable def coupledReg {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ) (θ : Θ) : ℝ :=
  concatNuclearFun X₁ (f θ)
/-- Definitional expansion of `coupledReg`. -/
theorem coupledReg_def {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ) (θ : Θ) :
    coupledReg X₁ f θ = concatNuclearFun X₁ (f θ) := rfl
/-- Nonnegativity of `coupledReg`. -/
theorem coupledReg_nonneg {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ) (θ : Θ) :
    0 ≤ coupledReg X₁ f θ := Matrix.nuclearNorm_nonneg _
/-- Coupled-norm regularized classification objective `L(θ) + lam * R(θ)`. -/
noncomputable def regularizedModelObj {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam : ℝ) (θ : Θ) : ℝ := L θ + lam * coupledReg X₁ f θ
/-- Definitional expansion of `regularizedModelObj`. -/
theorem regularizedModelObj_def {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (L : Θ → ℝ) (X₁ : Matrix n m ℝ) (f : Θ → Matrix n c ℝ)
    (lam : ℝ) (θ : Θ) : regularizedModelObj L X₁ f lam θ = L θ + lam * coupledReg X₁ f θ := rfl
/-- Nonnegativity of `regularizedModelObj` when `0 ≤ L θ` and `0 ≤ lam`. -/
theorem regularizedModelObj_nonneg {Θ n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {L : Θ → ℝ} {X₁ : Matrix n m ℝ} {f : Θ → Matrix n c ℝ}
    {lam : ℝ} {θ : Θ} (hL : 0 ≤ L θ) (hlam : 0 ≤ lam) :
    0 ≤ regularizedModelObj L X₁ f lam θ :=
  add_nonneg hL (mul_nonneg hlam (coupledReg_nonneg X₁ f θ))
/-- Mode-1 (`0 : Fin (d + 1)`) decomposition of `coupledTensorNorm` into `coupledReg` plus the
`θ`-independent sum of higher-mode unfolding nuclear norms. -/
theorem coupledTensorNorm_zero_mode_eq {Θ : Type*} {d : ℕ} {I : Fin (d + 1) → ℕ} {c : Type*}
    [Fintype c] [DecidableEq c] (𝒳 : ((j : Fin (d + 1)) → Fin (I j)) → ℝ)
    (f : Θ → Matrix (Fin (I 0)) c ℝ) (θ : Θ) :
    coupledTensorNorm (0 : Fin (d + 1)) 𝒳 (f θ) =
      coupledReg (Matrix.modeUnfold (0 : Fin (d + 1)) 𝒳) f θ +
        ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)),
          Matrix.nuclearNorm (Matrix.modeUnfold i 𝒳) := rfl
/-- Dropping the `θ`-independent higher-mode nuclear-norm sum preserves exact minimizers `IsMinOn`.
-/
theorem isMinOn_coupledTensorNorm_iff_regularizedModelObj {Θ : Type*} {d : ℕ}
    {I : Fin (d + 1) → ℕ} {c : Type*} [Fintype c] [DecidableEq c]
    (L : Θ → ℝ) (𝒳 : ((j : Fin (d + 1)) → Fin (I j)) → ℝ)
    (f : Θ → Matrix (Fin (I 0)) c ℝ) (lam : ℝ) (S : Set Θ) (θ₀ : Θ) :
    IsMinOn (fun θ ↦ L θ + lam * coupledTensorNorm (0 : Fin (d + 1)) 𝒳 (f θ)) S θ₀ ↔
      IsMinOn (regularizedModelObj L (Matrix.modeUnfold (0 : Fin (d + 1)) 𝒳) f lam) S θ₀ := by
  have hshift : ∀ θ, L θ + lam * coupledTensorNorm (0 : Fin (d + 1)) 𝒳 (f θ) =
      regularizedModelObj L (Matrix.modeUnfold (0 : Fin (d + 1)) 𝒳) f lam θ +
        lam * ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)),
          Matrix.nuclearNorm (Matrix.modeUnfold i 𝒳) := fun θ ↦ by
    rw [coupledTensorNorm_zero_mode_eq, regularizedModelObj_def]; ring
  simp only [IsMinOn, IsMinFilter, eventually_principal, hshift, add_le_add_iff_right]
end RegularizedModel

/-! ### 4. Properties and Subdifferential of the Matrix Concatenation Function -/
section ConcatNuclearTheory
/-- Affine decomposition `fromCols X ξ = ξ * fromCols 0 1 + fromCols X 0`. -/
theorem fromCols_eq_mul_add {n m c : Type*} [Fintype c] [DecidableEq c]
    (X : Matrix n m ℝ) (ξ : Matrix n c ℝ) :
    Matrix.fromCols X ξ = ξ * Matrix.fromCols (0 : Matrix c m ℝ) (1 : Matrix c c ℝ) +
      Matrix.fromCols X (0 : Matrix n c ℝ) := by ext _ (_ | _) <;> simp
/-- When `X = 0`, `concatNuclearFun 0 ξ = Matrix.nuclearNorm ξ`. -/
@[simp, grind =] theorem concatNuclearFun_zero_left {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (ξ : Matrix n c ℝ) :
    concatNuclearFun (0 : Matrix n m ℝ) ξ = Matrix.nuclearNorm ξ := by
  let V : Matrix (m ⊕ c) c ℝ := (Matrix.fromCols (0 : Matrix c m ℝ) (1 : Matrix c c ℝ))ᵀ
  have hV : Vᵀ * V = 1 := by
    ext _ _; simp [V, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hfac : Matrix.fromCols (0 : Matrix n m ℝ) ξ = ξ * Vᵀ := by
    rw [fromCols_eq_mul_add (0 : Matrix n m ℝ) ξ, fromCols_zero_eq, add_zero]; simp [V]
  rw [concatNuclearFun_def, hfac]
  exact Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hV ξ
/-- Evaluating `concatNuclearFun X` at `0` yields `Matrix.nuclearNorm X`. -/
@[simp, grind =] theorem concatNuclearFun_zero_right {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    concatNuclearFun X (0 : Matrix n c ℝ) = Matrix.nuclearNorm X := by
  let V : Matrix (m ⊕ c) m ℝ := (Matrix.fromCols (1 : Matrix m m ℝ) (0 : Matrix m c ℝ))ᵀ
  have hV : Vᵀ * V = 1 := by
    ext _ _; simp [V, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hfac : Matrix.fromCols X (0 : Matrix n c ℝ) = X * Vᵀ := by ext _ (_ | _) <;> simp [V]
  rw [concatNuclearFun_def, hfac]
  exact Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hV X
/-- `concatNuclearFun X 0 ≠ 0` if and only if `X ≠ 0`. -/
theorem concatNuclearFun_zero_ne_zero_iff {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    concatNuclearFun X (0 : Matrix n c ℝ) ≠ 0 ↔ X ≠ 0 := by
  rw [concatNuclearFun_zero_right, ne_eq, Matrix.nuclearNorm_eq_zero_iff]
/-- Whenever `X ≠ 0`, `concatNuclearFun X` cannot equal any real seminorm on `Matrix n c ℝ`. -/
theorem not_exists_seminorm_eq_concatNuclearFun {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] {X : Matrix n m ℝ} (hX : X ≠ 0) :
    ¬ ∃ p : Seminorm ℝ (Matrix n c ℝ), (p : Matrix n c ℝ → ℝ) = concatNuclearFun X := by
  rintro ⟨p, hp⟩
  exact (concatNuclearFun_zero_ne_zero_iff (c := c) X).mpr hX (hp ▸ map_zero p)
/-- Nonnegativity of `concatNuclearFun X ξ`. -/
theorem concatNuclearFun_nonneg {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (ξ : Matrix n c ℝ) :
    0 ≤ concatNuclearFun X ξ := Matrix.nuclearNorm_nonneg _
/-- Convexity of `concatNuclearFun X` on `Matrix n c ℝ`. -/
theorem convexOn_concatNuclearFun {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    ConvexOn ℝ (Set.univ : Set (Matrix n c ℝ)) (concatNuclearFun X) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : Matrix.fromCols X (a • ξ₁ + b • ξ₂) =
      a • Matrix.fromCols X ξ₁ + b • Matrix.fromCols X ξ₂ := by
    ext i (j | k)
    · simp only [Matrix.fromCols_apply_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc X i j = (a + b) * X i j := by rw [hab, one_mul]
        _ = a * X i j + b * X i j := add_mul a b (X i j)
    · rfl
  rw [concatNuclearFun_def, hcomb]
  exact Matrix.convexOn_nuclearNorm.2 (mem_univ _) (mem_univ _) ha hb hab
/-- Nuclear-norm Lipschitz bound `|concatNuclearFun X ξ₁ - concatNuclearFun X ξ₂| ≤ ‖ξ₁ - ξ₂‖_*`.
-/
theorem abs_concatNuclearFun_sub_le {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (ξ₁ ξ₂ : Matrix n c ℝ) :
    |concatNuclearFun X ξ₁ - concatNuclearFun X ξ₂| ≤ Matrix.nuclearNorm (ξ₁ - ξ₂) := by
  have hsub : Matrix.fromCols X ξ₁ - Matrix.fromCols X ξ₂ =
      Matrix.fromCols (0 : Matrix n m ℝ) (ξ₁ - ξ₂) := by ext _ (_ | _) <;> simp
  calc |concatNuclearFun X ξ₁ - concatNuclearFun X ξ₂|
      ≤ Matrix.nuclearNorm (Matrix.fromCols X ξ₁ - Matrix.fromCols X ξ₂) :=
        Matrix.abs_nuclearNorm_sub_nuclearNorm_le _ _
    _ = concatNuclearFun (0 : Matrix n m ℝ) (ξ₁ - ξ₂) := by rw [hsub, concatNuclearFun_def]
    _ = Matrix.nuclearNorm (ξ₁ - ξ₂) := concatNuclearFun_zero_left (ξ₁ - ξ₂)
/-- Continuity of `concatNuclearFun X` on `Matrix n c ℝ`. -/
theorem continuous_concatNuclearFun {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    Continuous (concatNuclearFun (c := c) X) := by
  refine Matrix.continuous_nuclearNorm.comp (continuous_matrix fun i q ↦ ?_)
  cases q with
  | inl _ => exact continuous_const
  | inr k => exact (continuous_apply k).comp (continuous_apply i)
open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `concatNuclearFun X` is epigraphically Clarke regular. -/
theorem isClarkeRegularFunAt_concatNuclearFun {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (ξ : Matrix n c ℝ) :
    IsClarkeRegularFunAt (fun Z ↦ (concatNuclearFun X Z : EReal)) ξ :=
  isClarkeRegularFunAt_coe_of_convexOn (convexOn_concatNuclearFun X) ξ
/-- Euclidean operator norm characterization of `Matrix.IsNuclearSubgradWitness`. -/
theorem isNuclearSubgradWitness_iff_toEuclideanLin
    {n q r : Type*} [Fintype n] [Fintype q] [DecidableEq q]
    (U : Matrix n r ℝ) (V : Matrix q r ℝ) (Z : Matrix n q ℝ) :
    Matrix.IsNuclearSubgradWitness U V Z ↔
      Uᵀ * Z = 0 ∧ Z * V = 0 ∧ ‖(Matrix.toEuclideanLin Z).toContinuousLinearMap‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.isNuclearSubgradWitness_iff, Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
private lemma frobeniusBilin_single_right {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ) (i : p) (j : q) :
    Matrix.frobeniusBilin p q M (Matrix.single i j (1 : ℝ)) = M i j := by
  simp only [Matrix.frobeniusBilin_apply]; rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro j' _ hj'; simp [Matrix.single, hj'.symm]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  · intro i' _ hi'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.single, hi'.symm]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
private lemma linearMap_apply_eq_frobeniusBilin_single {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (φ : Matrix p q ℝ →ₗ[ℝ] ℝ) (W : Matrix p q ℝ) :
    φ W = Matrix.frobeniusBilin p q (Matrix.of fun i j ↦ φ (Matrix.single i j 1)) W := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single W]
  simp only [map_sum, Matrix.frobeniusBilin_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Matrix.single i j (W i j) = W i j • Matrix.single i j (1 : ℝ) by
    ext _ _; simp [Matrix.single], map_smul, smul_eq_mul, mul_comm]
private lemma strictEpigraph_nuclearNorm_convex {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] : Convex ℝ {w : Matrix p q ℝ × ℝ | Matrix.nuclearNorm w.1 < w.2} := by
  intro x hx y hy a b ha hb hab
  change Matrix.nuclearNorm x.1 < x.2 at hx; change Matrix.nuclearNorm y.1 < y.2 at hy
  change Matrix.nuclearNorm (a • x.1 + b • y.1) < a * x.2 + b * y.2
  have hle : Matrix.nuclearNorm (a • x.1 + b • y.1) ≤
      a * Matrix.nuclearNorm x.1 + b * Matrix.nuclearNorm y.1 :=
    Matrix.convexOn_nuclearNorm.2 (mem_univ x.1) (mem_univ y.1) ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; linarith
  · nlinarith
private lemma exists_mem_nuclearNormSubdiff_of_linear_pullback
    {Θ n m c : Type*} [AddCommGroup Θ] [Module ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {X : Matrix n m ℝ} (A : Θ →ₗ[ℝ] Matrix n c ℝ)
    {θ₀ : Θ} {ℓ : Θ →ₗ[ℝ] ℝ}
    (hsub : ∀ θ : Θ, concatNuclearFun X (A θ₀) + ℓ (θ - θ₀) ≤ concatNuclearFun X (A θ)) :
    ∃ H ∈ Matrix.nuclearNormSubdiff (Matrix.fromCols X (A θ₀)),
      ∀ Δ : Θ, ℓ Δ = Matrix.frobeniusBilin n c (H.submatrix id Sum.inr) (A Δ) := by
  classical
  let W₀ : Matrix n (m ⊕ c) ℝ := Matrix.fromCols X (A θ₀)
  let r₀ : ℝ := concatNuclearFun X (A θ₀)
  let s : Set (Matrix n (m ⊕ c) ℝ × ℝ) := {w | Matrix.nuclearNorm w.1 < w.2}
  let t : Set (Matrix n (m ⊕ c) ℝ × ℝ) :=
    Set.range fun Δ : Θ ↦ (Matrix.fromCols X (A θ₀ + A Δ), r₀ + ℓ Δ)
  have hs_open : IsOpen s :=
    isOpen_lt (Matrix.continuous_nuclearNorm.comp continuous_fst) continuous_snd
  have ht_conv : Convex ℝ t := by
    rintro _ ⟨Δ₁, rfl⟩ _ ⟨Δ₂, rfl⟩ a b ha hb hab
    refine ⟨a • Δ₁ + b • Δ₂, Prod.ext ?_ ?_⟩
    · ext i (j | k)
      · change X i j = a * X i j + b * X i j; rw [← add_mul, hab, one_mul]
      · change (A θ₀ + A (a • Δ₁ + b • Δ₂)) i k = a * (A θ₀ + A Δ₁) i k + b * (A θ₀ + A Δ₂) i k
        rw [map_add, map_smul, map_smul]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc A θ₀ i k + (a * A Δ₁ i k + b * A Δ₂ i k)
            = (a + b) * A θ₀ i k + (a * A Δ₁ i k + b * A Δ₂ i k) := by rw [hab, one_mul]
          _ = a * (A θ₀ i k + A Δ₁ i k) + b * (A θ₀ i k + A Δ₂ i k) := by ring
    · change r₀ + ℓ (a • Δ₁ + b • Δ₂) = a * (r₀ + ℓ Δ₁) + b * (r₀ + ℓ Δ₂)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc r₀ + (a * ℓ Δ₁ + b * ℓ Δ₂) = (a + b) * r₀ + (a * ℓ Δ₁ + b * ℓ Δ₂) := by rw [hab, one_mul]
        _ = a * (r₀ + ℓ Δ₁) + b * (r₀ + ℓ Δ₂) := by ring
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]; rintro _ hw ⟨Δ, rfl⟩
    have hineq := hsub (θ₀ + Δ); rw [add_sub_cancel_left, map_add] at hineq; exact hw.not_ge hineq
  obtain ⟨Λ, u, hΛs, hΛt⟩ :=
    geometric_hahn_banach_open strictEpigraph_nuclearNorm_convex hs_open ht_conv hdisj
  have hu_le_W₀ : u ≤ Λ (W₀, r₀) := by simpa [W₀, r₀] using hΛt (W₀, r₀) ⟨0, by simp [W₀, r₀]⟩
  have hW₀_lt_u : ∀ δ > (0 : ℝ), Λ (W₀, r₀) + δ * Λ (0, 1) < u := fun δ hδ ↦ by
    have hmem : (W₀, r₀ + δ) ∈ s := by
      change Matrix.nuclearNorm W₀ < Matrix.nuclearNorm W₀ + δ; linarith
    have hlt := hΛs _ hmem
    rwa [show (W₀, r₀ + δ) = (W₀, r₀) + δ • ((0 : Matrix n (m ⊕ c) ℝ), (1 : ℝ)) from
      Prod.ext (by simp) (by simp), Λ.map_add, Λ.map_smul, smul_eq_mul] at hlt
  let α : ℝ := -(Λ (0, 1))
  have hα_pos : 0 < α := neg_pos.mpr (by linarith [hW₀_lt_u 1 zero_lt_one])
  have hW₀_eq_u : Λ (W₀, r₀) = u := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hu_le_W₀
    have hlt := hW₀_lt_u (ε / α) (div_pos hε hα_pos)
    have hmul : (ε / α) * Λ (0, 1) = -ε := by
      rw [show Λ (0, 1) = -α by simp [α]]; field_simp [hα_pos.ne']
    linarith
  let φ : Matrix n (m ⊕ c) ℝ →ₗ[ℝ] ℝ :=
    α⁻¹ • (Λ.toLinearMap.comp (LinearMap.inl ℝ (Matrix n (m ⊕ c) ℝ) ℝ))
  let H : Matrix n (m ⊕ c) ℝ := Matrix.of fun i j ↦ φ (Matrix.single i j 1)
  have hφ_eq : ∀ W : Matrix n (m ⊕ c) ℝ, φ W = Matrix.frobeniusBilin n (m ⊕ c) H W :=
    linearMap_apply_eq_frobeniusBilin_single φ
  have hΛ_decomp : ∀ (W : Matrix n (m ⊕ c) ℝ) (r : ℝ), Λ (W, r) = α * (φ W - r) := fun W r ↦ by
    have hφW : α * φ W = Λ (W, 0) := by
      simp only [φ, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul]; field_simp [hα_pos.ne']
    rw [show (W, r) = (W, 0) + r • ((0 : Matrix n (m ⊕ c) ℝ), (1 : ℝ)) from
      Prod.ext (by simp) (by simp), Λ.map_add, Λ.map_smul, smul_eq_mul, ← hφW,
      show Λ (0, 1) = -α by simp [α]]; ring
  refine ⟨H, ?_, fun Δ ↦ ?_⟩
  · rw [Matrix.nuclearNormSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
    intro W; rw [Matrix.frobeniusBilin_symm, ← hφ_eq]
    change r₀ + φ (W - W₀) ≤ Matrix.nuclearNorm W
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hmem : (W, Matrix.nuclearNorm W + δ) ∈ s := by change _ < _; linarith
    have hlt := (hΛs _ hmem).trans_eq hW₀_eq_u.symm
    rw [hΛ_decomp, hΛ_decomp] at hlt
    linarith [(mul_lt_mul_iff_right₀ hα_pos).mp hlt, map_sub φ W W₀]
  · have hle : ∀ Δ' : Θ, ℓ Δ' ≤ φ (Matrix.fromCols (0 : Matrix n m ℝ) (A Δ')) := fun Δ' ↦ by
      have hmem_t : (W₀ + Matrix.fromCols (0 : Matrix n m ℝ) (A Δ'), r₀ + ℓ Δ') ∈ t :=
        ⟨Δ', Prod.ext (by ext _ (_ | _) <;> simp [W₀]) rfl⟩
      have hge := hW₀_eq_u.le.trans (hΛt _ hmem_t)
      rw [hΛ_decomp, hΛ_decomp, map_add] at hge; linarith [(mul_le_mul_iff_right₀ hα_pos).mp hge]
    have hneg := hle (-Δ)
    rw [map_neg, map_neg, show Matrix.fromCols (0 : Matrix n m ℝ) (-A Δ) =
      -Matrix.fromCols (0 : Matrix n m ℝ) (A Δ) from by ext _ (_ | _) <;> simp, map_neg] at hneg
    rw [show ℓ Δ = φ (Matrix.fromCols (0 : Matrix n m ℝ) (A Δ)) by linarith [hle Δ], hφ_eq]
    simp [Matrix.frobeniusBilin_apply, Fintype.sum_sum_type]
/-- Moreau–Rockafellar projection rule for `concatNuclearSubdiff`. -/
theorem mem_concatNuclearSubdiff_iff_exists_mem_nuclearNormSubdiff
    {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {X : Matrix n m ℝ} {ξ G : Matrix n c ℝ} :
    G ∈ concatNuclearSubdiff X ξ ↔
      ∃ H ∈ Matrix.nuclearNormSubdiff (Matrix.fromCols X ξ), G = H.submatrix id Sum.inr := by
  refine ⟨fun hG ↦ ?_, ?_⟩
  · obtain ⟨H, hH, hlin⟩ := exists_mem_nuclearNormSubdiff_of_linear_pullback
      LinearMap.id (θ₀ := ξ) (ℓ := Matrix.frobeniusBilin n c G) (mem_concatNuclearSubdiff_iff.mp hG)
    refine ⟨H, hH, Matrix.ext fun i k ↦ ?_⟩
    classical
    simpa only [LinearMap.id_apply, frobeniusBilin_single_right] using
      hlin (Matrix.single i k (1 : ℝ))
  · rintro ⟨H, hH, hGH⟩; subst hGH; rw [mem_concatNuclearSubdiff_iff]; intro Z
    have hZ := (TauCeti.mem_subdifferential_coe_iff
      (Matrix.frobeniusBilin n (m ⊕ c)) Matrix.nuclearNorm).mp hH (Matrix.fromCols X Z)
    have hpair : Matrix.frobeniusBilin n (m ⊕ c)
        (Matrix.fromCols X Z - Matrix.fromCols X ξ) H =
        Matrix.frobeniusBilin n c (H.submatrix id Sum.inr) (Z - ξ) := by
      simp only [Matrix.frobeniusBilin_apply, Fintype.sum_sum_type, Matrix.sub_apply,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, sub_self, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.submatrix_apply, id_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rwa [hpair] at hZ
/-- Exact subdifferential formula for `concatNuclearFun X` at `ξ` given any positive compact SVD
`Matrix.fromCols X ξ = U * Matrix.diagonal σ * Vᵀ`. -/
theorem mem_concatNuclearSubdiff_iff_exists_witness
    {n m c r : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    [Fintype r] [DecidableEq r] {X : Matrix n m ℝ} {ξ G : Matrix n c ℝ}
    {U : Matrix n r ℝ} {V : Matrix (m ⊕ c) r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hSVD : Matrix.fromCols X ξ = U * Matrix.diagonal σ * Vᵀ) :
    G ∈ concatNuclearSubdiff X ξ ↔
      ∃ Z : Matrix n (m ⊕ c) ℝ, Matrix.IsNuclearSubgradWitness U V Z ∧
        G = U * (V.submatrix Sum.inr id)ᵀ + Z.submatrix id Sum.inr := by
  rw [mem_concatNuclearSubdiff_iff_exists_mem_nuclearNormSubdiff]
  have hsubmat : ∀ Z : Matrix n (m ⊕ c) ℝ, (U * Vᵀ + Z).submatrix id Sum.inr =
      U * (V.submatrix Sum.inr id)ᵀ + Z.submatrix id Sum.inr := fun Z ↦ by
    ext _ _; simp [Matrix.mul_apply]
  constructor
  · rintro ⟨H, hH, hGH⟩
    obtain ⟨Z, hHZ, hZ⟩ := (Matrix.mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hSVD).mp hH
    exact ⟨Z, hZ, hGH.trans (hHZ ▸ hsubmat Z)⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact ⟨U * Vᵀ + Z,
      (Matrix.mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hSVD).mpr ⟨Z, rfl, hZ⟩,
      (hsubmat Z).symm⟩
open scoped Matrix.Norms.Frobenius in
/-- Rank-deficient nonsmoothness: whenever `c` is nonempty and `X.rank < Fintype.card n`,
`concatNuclearFun X` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_concatNuclearFun_zero_of_rank_lt
    {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    [Nonempty c] (X : Matrix n m ℝ) (hrank : X.rank < Fintype.card n) :
    ¬ DifferentiableAt ℝ (concatNuclearFun (c := c) X) 0 := by
  let e : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n := (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm
  let S : Submodule ℝ (EuclideanSpace ℝ n) :=
    Submodule.map e.toLinearMap (LinearMap.range X.mulVecLin)
  have hfinS : Module.finrank ℝ S = X.rank :=
    LinearEquiv.finrank_map_eq e (LinearMap.range X.mulVecLin)
  have hfin_tot := Submodule.finrank_add_finrank_orthogonal S
  rw [finrank_euclideanSpace, hfinS] at hfin_tot
  have hpos_orth : 0 < Module.finrank ℝ Sᗮ := by omega
  obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ Sᗮ, u ≠ 0 := by
    by_contra! hall
    have : Subsingleton Sᗮ :=
      subsingleton_iff.mpr fun a b ↦ Subtype.ext (by rw [hall a a.2, hall b b.2])
    rw [Module.finrank_zero_of_subsingleton] at hpos_orth; omega
  let u₀ : EuclideanSpace ℝ n := ‖u‖⁻¹ • u
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hu₀_orth : ∀ j : m, ∑ i : n, u₀.ofLp i * X i j = 0 := fun j ↦ by
    have hvS : e (X *ᵥ Pi.single j 1) ∈ S := ⟨X *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩, rfl⟩
    have h0 := (Submodule.mem_orthogonal S u₀).mp (Sᗮ.smul_mem ‖u‖⁻¹ hu_mem) _ hvS
    rw [PiLp.inner_apply] at h0
    have hcol : ∀ i : n, (e (X *ᵥ Pi.single j 1)).ofLp i = X i j := fun i ↦ by
      change (X *ᵥ Pi.single j 1) i = X i j; rw [Matrix.mulVec_single_one, Matrix.col_apply]
    simpa only [RCLike.inner_apply, conj_trivial, hcol, mul_comm] using h0
  obtain ⟨k₀⟩ := ‹Nonempty c›
  let Δ : Matrix n c ℝ := Matrix.of fun i k ↦ if k = k₀ then u₀.ofLp i else 0
  obtain ⟨U₁, V₁, σ₁, hU₁, hV₁, hσ₁, hX_svd⟩ := Matrix.exists_compactSVD_pos X
  have hU₁_u₀ : ∀ l : Fin X.rank, ∑ i : n, U₁ i l * u₀.ofLp i = 0 := fun l ↦ by
    have hXV₁ : X * V₁ = U₁ * Matrix.diagonal σ₁ :=
      (congrArg (· * V₁) hX_svd).trans (by rw [Matrix.mul_assoc, hV₁, Matrix.mul_one])
    have hsum : (∑ i : n, U₁ i l * u₀.ofLp i) * σ₁ l =
        ∑ j : m, (∑ i : n, u₀.ofLp i * X i j) * V₁ j l := by
      calc (∑ i : n, U₁ i l * u₀.ofLp i) * σ₁ l
          = ∑ i : n, (U₁ * Matrix.diagonal σ₁) i l * u₀.ofLp i := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_diagonal]; ring
        _ = ∑ i : n, (X * V₁) i l * u₀.ofLp i := by rw [hXV₁]
        _ = ∑ j : m, (∑ i : n, u₀.ofLp i * X i j) * V₁ j l := by
              simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h0 : (∑ i : n, U₁ i l * u₀.ofLp i) * σ₁ l = 0 := by
      rw [hsum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hu₀_orth j, zero_mul]
    exact (mul_eq_zero.mp h0).resolve_right (hσ₁ l).ne'
  have hray : ∀ t : ℝ, concatNuclearFun X (t • Δ) = Matrix.nuclearNorm X + |t| := fun t ↦ by
    let s : ℝ := if 0 ≤ t then 1 else -1
    have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_abs : |t| * s = t := by
      dsimp [s]; split_ifs with ht
      · rw [abs_of_nonneg ht, mul_one]
      · rw [abs_of_neg (not_le.mp ht)]; ring
    let U : Matrix n (Fin X.rank ⊕ Unit) ℝ :=
      Matrix.of fun i p ↦ match p with | .inl l => U₁ i l | .inr () => u₀.ofLp i
    let V : Matrix (m ⊕ c) (Fin X.rank ⊕ Unit) ℝ :=
      Matrix.of fun q p ↦ match q, p with
        | .inl j, .inl l => V₁ j l | .inr k, .inr () => if k = k₀ then s else 0 | _, _ => 0
    let σ : Fin X.rank ⊕ Unit → ℝ := Sum.elim σ₁ (fun _ ↦ |t|)
    have hU : Uᵀ * U = 1 := by
      ext (l₁ | ⟨⟩) (l₂ | ⟨⟩)
      · simpa [U, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU₁ l₁) l₂
      · simpa [U, Matrix.mul_apply] using hU₁_u₀ l₁
      · simpa [U, Matrix.mul_apply, mul_comm] using hU₁_u₀ l₂
      · have h1 : ⟪u₀, u₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
        rw [PiLp.inner_apply] at h1
        have hsq : ∑ i : n, u₀.ofLp i * u₀.ofLp i = 1 :=
          by simpa only [RCLike.inner_apply, conj_trivial] using h1
        simpa [U, Matrix.mul_apply] using hsq
    have hV : Vᵀ * V = 1 := by
      ext (l₁ | ⟨⟩) (l₂ | ⟨⟩)
      · simpa [V, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
          congrFun (congrFun hV₁ l₁) l₂
      · simp [V, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [V, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [V, Matrix.mul_apply, Fintype.sum_sum_type, hs_sq]
    have hfac : Matrix.fromCols X (t • Δ) = U * Matrix.diagonal σ * Vᵀ := by
      ext i (j | k)
      · conv_lhs => rw [Matrix.fromCols_apply_inl, hX_svd]
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
          U, V, σ, Matrix.of_apply, Sum.elim_inl, Finset.sum_const_zero, add_zero]
      · simp only [Matrix.fromCols_apply_inr, Matrix.smul_apply, smul_eq_mul, Δ,
          Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, U, V, σ,
          Matrix.of_apply, Finset.sum_const_zero, zero_add, Finset.univ_unique,
          Finset.sum_singleton, PUnit.default_eq_unit, Sum.elim_inr]
        split_ifs
        · calc t * u₀.ofLp i = |t| * s * u₀.ofLp i := by rw [hs_abs]
            _ = u₀.ofLp i * |t| * s := by ring
        · ring
    have hnnX : Matrix.nuclearNorm X = ∑ l : Fin X.rank, σ₁ l := by
      conv_lhs => rw [hX_svd]
      exact Matrix.nuclearNorm_of_svd hU₁ hV₁ (fun l ↦ (hσ₁ l).le)
    rw [concatNuclearFun_def, hfac,
      Matrix.nuclearNorm_of_svd hU hV
        (fun p ↦ by cases p <;> [exact (hσ₁ _).le; exact abs_nonneg t]),
      Fintype.sum_sum_type, hnnX]; simp [σ]
  intro hdiff
  have hdiff' : DifferentiableAt ℝ (concatNuclearFun (c := c) X) ((0 : ℝ) • Δ) :=
    (zero_smul ℝ Δ).symm ▸ hdiff
  have hcomp := hdiff'.comp (0 : ℝ) (differentiableAt_id.smul_const Δ)
  change DifferentiableAt ℝ (fun t : ℝ ↦ concatNuclearFun X (t • Δ)) 0 at hcomp
  simp_rw [hray] at hcomp
  exact not_differentiableAt_abs_zero (by simpa using hcomp.sub_const (Matrix.nuclearNorm X))
end ConcatNuclearTheory

/-! ### 5. Regularizer Convexity, Smoothness, Counterexample, and Two-Layer ReLU -/
section CoupledRegularizerAnalysis
/-- When `f : Θ →ᵃ[ℝ] Matrix n c ℝ` is affine, `coupledReg X₁ f` is convex on `Set.univ`. -/
theorem convexOn_coupledReg_of_affineMap {Θ n m c : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (X₁ : Matrix n m ℝ) (f : Θ →ᵃ[ℝ] Matrix n c ℝ) :
    ConvexOn ℝ (Set.univ : Set Θ) (coupledReg X₁ f) :=
  (convexOn_concatNuclearFun X₁).comp_affineMap f
/-- When `f : Θ →ₗ[ℝ] Matrix n c ℝ` is linear, `coupledReg X₁ f` is convex on `Set.univ`. -/
theorem convexOn_coupledReg_of_linearMap {Θ n m c : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (X₁ : Matrix n m ℝ) (f : Θ →ₗ[ℝ] Matrix n c ℝ) :
    ConvexOn ℝ (Set.univ : Set Θ) (coupledReg X₁ f) :=
  convexOn_coupledReg_of_affineMap X₁ f.toAffineMap
private lemma hasFDerivAt_of_convexOn_continuous_unique_subgrad
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → ℝ} {x : E} {ξ₀ : E →L[ℝ] ℝ} (hconv : ConvexOn ℝ Set.univ R) (hcont : Continuous R)
    (huniq : ∀ ξ : E →L[ℝ] ℝ, (∀ y : E, R x + ξ (y - x) ≤ R y) → ξ = ξ₀) :
    HasFDerivAt R ξ₀ x := by
  have hlip_x : VariationalAnalysis.IsLocallyLipschitzAt R x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont.continuousAt
  have hclarke_eq : VariationalAnalysis.clarkeSubdiff R x = {ξ₀} := by
    rw [VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hconv hcont.continuousAt]
    obtain ⟨ξ₁, hξ₁⟩ := hlip_x.nonempty_clarkeSubdiff
    rw [VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hconv
      hcont.continuousAt] at hξ₁
    have hmem_iff : ∀ ξ : E →L[ℝ] ℝ, ξ ∈ TauCeti.subdifferential
        (VariationalAnalysis.evalPairing E) (fun z ↦ (R z : EReal)) x ↔
        ∀ y : E, R x + ξ (y - x) ≤ R y := fun _ ↦ by rw [TauCeti.mem_subdifferential_coe_iff]; rfl
    rw [huniq ξ₁ ((hmem_iff ξ₁).mp hξ₁)] at hξ₁
    exact Subset.antisymm (fun ξ hξ ↦ Set.mem_singleton_iff.mpr (huniq ξ ((hmem_iff ξ).mp hξ)))
      (Set.singleton_subset_iff.mpr hξ₁)
  have ⟨K, hK_nn, U, hU, hlipU⟩ := hlip_x
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 hU
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  by_contra hnot; rw [Asymptotics.isLittleO_iff] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hseq : ∀ k : ℕ, ∃ d : E, ‖d‖ < min r₀ ((1 : ℝ) / ((k : ℝ) + 1)) ∧
      ε * ‖d‖ < ‖R (x + d) - R x - ξ₀ d‖ := fun k ↦ by
    have hpos : 0 < min r₀ ((1 : ℝ) / ((k : ℝ) + 1)) := lt_min hr₀ (by positivity)
    obtain ⟨d, hd_ge, hd_ball⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds (0 : E) hpos)).exists
    rw [dist_zero_right] at hd_ball
    refine ⟨d, hd_ball, ?_⟩
    have hd_ne : d ≠ 0 := by rintro rfl; simp at hd_ge
    linarith [hd_ge, mul_pos hε (norm_pos_iff.mpr hd_ne)]
  choose d hd_norm hd_err using hseq
  have hd_ne : ∀ k : ℕ, x ≠ x + d k := fun k heq ↦ by
    have := hd_err k; simp [show d k = 0 by simpa using heq.symm] at this
  have hseg_ball : ∀ (k : ℕ) {z : E}, z ∈ segment ℝ x (x + d k) → z ∈ Metric.ball x r₀ :=
    fun k z hz ↦ by
      rw [segment_eq_image'] at hz; obtain ⟨s, hs, rfl⟩ := hz
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
        ((hd_norm k).trans_le (min_le_left _ _))
  have hseg : ∀ k : ℕ, ∃ z ∈ openSegment ℝ x (x + d k), ∃ ξ ∈ VariationalAnalysis.clarkeSubdiff R z,
      R (x + d k) - R x = ξ (x + d k - x) := fun k ↦
    VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq (hd_ne k) fun z hz ↦
      ⟨K, hK_nn, Metric.ball x r₀, Metric.isOpen_ball.mem_nhds (hseg_ball k hz),
        fun y hy w hw ↦ hlipU y (hball₀ hy) w (hball₀ hw)⟩
  choose z hz_seg ξ hξ_mem hξ_eq using hseg
  have hξ_bd : ∀ k : ℕ, ξ k ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) K := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact VariationalAnalysis.IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeSubdiff
      ⟨hK_nn, Metric.ball x r₀, Metric.isOpen_ball.mem_nhds
        (hseg_ball k (openSegment_subset_segment ℝ x (x + d k) (hz_seg k))),
        fun y hy w hw ↦ hlipU y (hball₀ hy) w (hball₀ hw)⟩ (hξ_mem k)
  obtain ⟨ξStar, _, φ, hφ, hξ_lim⟩ :=
    (isCompact_closedBall (0 : E →L[ℝ] ℝ) K).tendsto_subseq hξ_bd
  have hz_lim : Tendsto (fun k : ℕ ↦ z (φ k)) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    have hz := openSegment_subset_segment ℝ x (x + d (φ k)) (hz_seg (φ k))
    rw [segment_eq_image'] at hz; obtain ⟨s, hs, hseq_z⟩ := hz
    rw [dist_eq_norm, ← hseq_z, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.1]
    have hφk : N ≤ φ k := hk.trans (hφ.id_le k)
    calc s * ‖d (φ k)‖ ≤ ‖d (φ k)‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
      _ < (1 : ℝ) / ((φ k : ℝ) + 1) := (hd_norm (φ k)).trans_le (min_le_right _ _)
      _ ≤ (1 : ℝ) / ((N : ℝ) + 1) := by gcongr
      _ < δ := hN
  have hξStar : ξStar = ξ₀ := by
    have hmem := VariationalAnalysis.mem_clarkeSubdiff_of_tendsto hlip_x hz_lim
      (fun k ↦ hξ_mem (φ k)) hξ_lim
    rwa [hclarke_eq, Set.mem_singleton_iff] at hmem
  rw [hξStar] at hξ_lim
  obtain ⟨k, hk⟩ := (hξ_lim.eventually (Metric.ball_mem_nhds ξ₀ hε)).exists
  have hdist : ‖ξ (φ k) - ξ₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hk
  have herr := hd_err (φ k); rw [hξ_eq (φ k), add_sub_cancel_left, ← sub_apply] at herr
  linarith [((ξ (φ k) - ξ₀).le_opNorm (d (φ k))).trans
    (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _))]
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_hasFDerivAt_iff_hasGradientAt {p q : Type*} [Fintype p] [Fintype q]
    (R : Matrix p q ℝ → ℝ) (G₀ X : Matrix p q ℝ) :
    HasFDerivAt R (LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin p q G₀)) X ↔
      HasGradientAt R G₀ X := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  have h2 := @hasFDerivAt_iff_isLittleO ℝ _ (Matrix p q ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ R
    ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) X
  have heq : ∀ M : Matrix p q ℝ, R M - R X -
      (LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin p q G₀)) (M - X) =
      R M - R X - ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) (M - X) := fun M ↦ by
    change R M - R X - Matrix.frobeniusBilin p q G₀ (M - X) = _
    simp only [InnerProductSpace.toDual_apply_apply, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobeniusBilin_apply]
  exact ⟨fun h ↦ h2.mpr (h.isLittleO.congr_left heq),
    fun h ↦ hasFDerivAt_iff_isLittleO.mpr ((h2.mp h).congr_left fun M ↦ (heq M).symm)⟩
open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius gradient of `M ↦ coupledReg X₁ (fun M ↦ X₁ * M) M` at `θ` from any positive
compact SVD `fromCols X₁ (X₁ * θ) = U * diagonal σ * Vᵀ`. -/
theorem thm32_hasGradientAt_coupledReg_mul
    {n m c r : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    [Fintype r] [DecidableEq r] {X₁ : Matrix n m ℝ} {θ : Matrix m c ℝ}
    {U : Matrix n r ℝ} {V : Matrix (m ⊕ c) r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hSVD : Matrix.fromCols X₁ (X₁ * θ) = U * Matrix.diagonal σ * Vᵀ) :
    HasGradientAt (coupledReg X₁ (fun M : Matrix m c ℝ ↦ X₁ * M))
      (V.submatrix Sum.inl id * Matrix.diagonal σ * (V.submatrix Sum.inr id)ᵀ) θ := by
  classical
  rw [← frobenius_hasFDerivAt_iff_hasGradientAt]
  let A : Matrix m c ℝ →ₗ[ℝ] Matrix n c ℝ :=
    { toFun := fun M ↦ X₁ * M, map_add' := fun _ _ ↦ Matrix.mul_add X₁ _ _,
      map_smul' := fun _ _ ↦ Matrix.mul_smul X₁ _ _ }
  have hcont : Continuous (coupledReg X₁ A) :=
    (continuous_concatNuclearFun X₁).comp (continuous_const.matrix_mul continuous_id)
  refine hasFDerivAt_of_convexOn_continuous_unique_subgrad
    (convexOn_coupledReg_of_linearMap X₁ A) hcont fun ξ hξ ↦ ?_
  let D : Matrix m c ℝ := Matrix.of fun j k ↦ ξ (Matrix.single j k 1)
  have hξ_eq : ∀ Δ : Matrix m c ℝ, ξ Δ = Matrix.frobeniusBilin m c D Δ :=
    linearMap_apply_eq_frobeniusBilin_single ξ.toLinearMap
  have hsub : ∀ M : Matrix m c ℝ,
      concatNuclearFun X₁ (A θ) + Matrix.frobeniusBilin m c D (M - θ) ≤ concatNuclearFun X₁ (A M) :=
    fun M ↦ by rw [← hξ_eq (M - θ)]; exact hξ M
  obtain ⟨H, hH, hlin⟩ := exists_mem_nuclearNormSubdiff_of_linear_pullback A hsub
  obtain ⟨Z, rfl, hUZ, _, _⟩ :=
    (Matrix.mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hSVD).mp hH
  let V₁ : Matrix m r ℝ := V.submatrix Sum.inl id
  let V₂ : Matrix c r ℝ := V.submatrix Sum.inr id
  let Z₂ : Matrix n c ℝ := Z.submatrix id Sum.inr
  have hX₁_t : X₁ᵀ = V₁ * Matrix.diagonal σ * Uᵀ := by
    have hX₁ : X₁ = U * Matrix.diagonal σ * V₁ᵀ :=
      Matrix.ext fun i j ↦ by simpa [V₁, Matrix.mul_apply] using congrFun (congrFun hSVD i) (.inl j)
    rw [hX₁, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hD_eq : D = X₁ᵀ * (U * V₂ᵀ + Z₂) := by
    have hG_eq : (U * Vᵀ + Z).submatrix id Sum.inr = U * V₂ᵀ + Z₂ := by
      ext _ _; simp [V₂, Z₂, Matrix.mul_apply]
    ext j k; have hval := hlin (Matrix.single j k (1 : ℝ))
    rw [hG_eq, frobeniusBilin_single_right, LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hpair_rhs : Matrix.frobeniusBilin n c (U * V₂ᵀ + Z₂) (X₁ * Matrix.single j k (1 : ℝ)) =
        (X₁ᵀ * (U * V₂ᵀ + Z₂)) j k := by
      have hcol : ∀ i : n, ∀ k' : c,
          (X₁ * Matrix.single j k (1 : ℝ)) i k' = if k' = k then X₁ i j else 0 := fun i k' ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · by_cases hk' : k' = k
          · subst hk'; simp [Matrix.single]
          · simp [Matrix.single, Ne.symm hk', hk']
        · intro j' _ hj'; simp [Matrix.single, Ne.symm hj']
        · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
      simp only [Matrix.frobeniusBilin_apply, hcol, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact hval.trans hpair_rhs
  have hUZ₂ : Uᵀ * Z₂ = 0 :=
    Matrix.ext fun l k ↦ by simpa [Z₂, Matrix.mul_apply] using congrFun (congrFun hUZ l) (.inr k)
  have hDG₀ : D = V₁ * Matrix.diagonal σ * V₂ᵀ := by
    rw [hD_eq, hX₁_t, Matrix.mul_add, ← Matrix.mul_assoc (V₁ * Matrix.diagonal σ * Uᵀ) U V₂ᵀ,
      Matrix.mul_assoc (V₁ * Matrix.diagonal σ) Uᵀ U, hU, Matrix.mul_one,
      Matrix.mul_assoc (V₁ * Matrix.diagonal σ) Uᵀ Z₂, hUZ₂, Matrix.mul_zero, add_zero]
  ext Δ; rw [hξ_eq Δ, hDG₀]; rfl
open scoped Matrix.Norms.Frobenius in
/-- Differentiability of `M ↦ coupledReg X₁ (fun M ↦ X₁ * M) M` everywhere on `Matrix m c ℝ`. -/
theorem thm32_differentiable_coupledReg_mul
    {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (X₁ : Matrix n m ℝ) : Differentiable ℝ (coupledReg X₁ (fun M : Matrix m c ℝ ↦ X₁ * M)) :=
  fun θ ↦ by
    obtain ⟨_, _, _, hU, hV, hσ, hSVD⟩ := Matrix.exists_compactSVD_pos (Matrix.fromCols X₁ (X₁ * θ))
    exact ((frobenius_hasFDerivAt_iff_hasGradientAt _ _ θ).mpr
      (thm32_hasGradientAt_coupledReg_mul hU hV hσ hSVD)).differentiableAt
open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius gradient of `W ↦ coupledReg X₁ (fun W ↦ X₁ * Wᵀ) W` at `W` from any positive
compact SVD `fromCols X₁ (X₁ * Wᵀ) = U * diagonal σ * Vᵀ`. -/
theorem thm32_hasGradientAt_coupledReg_mulTranspose
    {n m c r : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    [Fintype r] [DecidableEq r] {X₁ : Matrix n m ℝ} {W : Matrix c m ℝ}
    {U : Matrix n r ℝ} {V : Matrix (m ⊕ c) r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hSVD : Matrix.fromCols X₁ (X₁ * Wᵀ) = U * Matrix.diagonal σ * Vᵀ) :
    HasGradientAt (coupledReg X₁ (fun M : Matrix c m ℝ ↦ X₁ * Mᵀ))
      (V.submatrix Sum.inr id * Matrix.diagonal σ * (V.submatrix Sum.inl id)ᵀ) W := by
  classical
  have hgrad_mul := thm32_hasGradientAt_coupledReg_mul hU hV hσ hSVD
  rw [hasGradientAt_iff_hasFDerivAt] at hgrad_mul ⊢
  have hlo := (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix m c ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _).mp hgrad_mul
  refine (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix c m ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _).mpr ?_
  rw [Asymptotics.isLittleO_iff] at hlo ⊢; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlo hε)
  have hnorm_tr : ∀ M : Matrix c m ℝ, ‖Mᵀ‖ = ‖M‖ := fun M ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
    simp only [Matrix.frobeniusBilin_apply, Matrix.transpose_apply]; exact Finset.sum_comm
  filter_upwards [Metric.ball_mem_nhds W hδ] with M hM
  have hMt : Mᵀ ∈ Metric.ball Wᵀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Matrix.transpose_sub, hnorm_tr]
    simpa [Metric.mem_ball, dist_eq_norm] using hM
  have hbd : ‖coupledReg X₁ (fun X ↦ X₁ * X) Mᵀ - coupledReg X₁ (fun X ↦ X₁ * X) Wᵀ -
      (InnerProductSpace.toDual ℝ (Matrix m c ℝ)
        (V.submatrix Sum.inl id * Matrix.diagonal σ * (V.submatrix Sum.inr id)ᵀ)) (Mᵀ - Wᵀ)‖ ≤
      ε * ‖Mᵀ - Wᵀ‖ := hball hMt
  rw [← Matrix.transpose_sub, hnorm_tr] at hbd
  refine (le_of_eq ?_).trans hbd; congr 1
  simp only [InnerProductSpace.toDual_apply_apply, Matrix.frobenius_real_inner_eq_sum_mul]; congr 1
  rw [show V.submatrix Sum.inr id * Matrix.diagonal σ * (V.submatrix Sum.inl id)ᵀ =
      (V.submatrix Sum.inl id * Matrix.diagonal σ * (V.submatrix Sum.inr id)ᵀ)ᵀ by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc], Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl
open scoped Matrix.Norms.Frobenius in
/-- Differentiability of `W ↦ coupledReg X₁ (fun W ↦ X₁ * Wᵀ) W` everywhere on `Matrix c m ℝ`. -/
theorem thm32_differentiable_coupledReg_mulTranspose
    {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (X₁ : Matrix n m ℝ) : Differentiable ℝ (coupledReg X₁ (fun W : Matrix c m ℝ ↦ X₁ * Wᵀ)) :=
  fun W ↦ by
    obtain ⟨_, _, _, hU, hV, hσ, hSVD⟩ :=
      Matrix.exists_compactSVD_pos (Matrix.fromCols X₁ (X₁ * Wᵀ))
    exact ((frobenius_hasFDerivAt_iff_hasGradientAt _ _ W).mpr
      (thm32_hasGradientAt_coupledReg_mulTranspose hU hV hσ hSVD)).differentiableAt
private lemma nuclearNorm_fromCols_one_rowZero (a b : ℝ) :
    Matrix.nuclearNorm (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of ![![a, b], ![0, 0]])) = Real.sqrt (1 + a ^ 2 + b ^ 2) + 1 := by
  let s₀ : ℝ := Real.sqrt (1 + a ^ 2 + b ^ 2)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hs₀_sq : s₀ * s₀ = 1 + a ^ 2 + b ^ 2 := Real.mul_self_sqrt (by positivity)
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1; let σ : Fin 2 → ℝ := ![s₀, 1]
  let V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
    Matrix.fromRows (Matrix.of ![![s₀⁻¹, 0], ![0, 1]])
      (Matrix.of ![![s₀⁻¹ * a, 0], ![s₀⁻¹ * b, 0]])
  have hU : Uᵀ * U = 1 := by simp [U]
  have hV : Vᵀ * V = 1 := by
    apply Matrix.ext; rw [Fin.forall_fin_two]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.isValue, Matrix.one_apply_eq, V, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show s₀⁻¹ * s₀⁻¹ + 0 * 0 + (s₀⁻¹ * a * (s₀⁻¹ * a) + s₀⁻¹ * b * (s₀⁻¹ * b)) =
        (s₀ * s₀)⁻¹ * (1 + a ^ 2 + b ^ 2) by ring, hs₀_sq, inv_mul_cancel₀ (by positivity)]
    all_goals simp [V, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hfac : Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![a, b], ![0, 0]]) =
      U * Matrix.diagonal σ * Vᵀ := by
    apply Matrix.ext; rw [Fin.forall_fin_two]
    have hsum : ∀ i : Fin 2,
        (∀ q : Fin 2 ⊕ Fin 2, Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (Matrix.of ![![a, b], ![0, 0]]) i q = (U * Matrix.diagonal σ * Vᵀ) i q) ↔
        (∀ j : Fin 2, Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (Matrix.of ![![a, b], ![0, 0]]) i (.inl j) = (U * Matrix.diagonal σ * Vᵀ) i (.inl j)) ∧
        (∀ k : Fin 2, Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (Matrix.of ![![a, b], ![0, 0]]) i (.inr k) = (U * Matrix.diagonal σ * Vᵀ) i (.inr k)) :=
      fun _ ↦ Sum.forall
    rw [hsum 0, hsum 1]
    refine ⟨⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩,
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩ <;>
      simp [U, V, σ, Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc, mul_inv_cancel₀ hs₀_pos.ne']
  rw [hfac, Matrix.nuclearNorm_of_svd hU hV
    (Fin.forall_fin_two.mpr ⟨hs₀_pos.le, zero_le_one⟩), Fin.sum_univ_two]; rfl
open scoped Matrix.Norms.Frobenius in
/-- Counterexample to the unqualified universal reading of the nonsmoothness/nonconvexity claim on
the coupled regularizer: for `X₁ = 1` on `Fin 2 × Fin 2` and
`f t = ![![|t| * cos t, |t| * sin t], ![0, 0]]`, `f` is not differentiable at `0` and its `(0, 0)`
entry is neither convex nor concave on `ℝ`, yet `coupledReg X₁ f t = √(1 + t²) + 1` is globally
convex and `C^∞` smooth on `ℝ`. -/
theorem erratum_thm32ii_counterexample :
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ Matrix.of ![![|t| * Real.cos t, |t| * Real.sin t], ![0, 0]]
    ¬ DifferentiableAt ℝ f 0 ∧ ¬ ConvexOn ℝ Set.univ (fun t ↦ f t 0 0) ∧
      ¬ ConcaveOn ℝ Set.univ (fun t ↦ f t 0 0) ∧
      (∀ t : ℝ, coupledReg X₁ f t = Real.sqrt (1 + t ^ 2) + 1) ∧
      ConvexOn ℝ Set.univ (coupledReg X₁ f) ∧ ContDiff ℝ (⊤ : ℕ∞) (coupledReg X₁ f) := by
  intro X₁ f
  have hformula : ∀ t : ℝ, coupledReg X₁ f t = Real.sqrt (1 + t ^ 2) + 1 := fun t ↦ by
    rw [coupledReg_def, concatNuclearFun_def,
      nuclearNorm_fromCols_one_rowZero (|t| * Real.cos t) (|t| * Real.sin t)]; congr 2
    rw [add_assoc, show (|t| * Real.cos t) ^ 2 + (|t| * Real.sin t) ^ 2 =
      |t| ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one, sq_abs]
  refine ⟨?_, ?_, ?_, hformula, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    have hf_lo := hL.isLittleO; let c₀ : ℝ := (L (1 : ℝ)) 0 0
    have hf00 : HasDerivAt (fun t : ℝ ↦ |t| * Real.cos t) c₀ 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
      filter_upwards [hf_lo.bound hε] with t ht
      simp only [zero_add, sub_zero, abs_zero, zero_mul, smul_eq_mul, Real.norm_eq_abs] at ht ⊢
      have hf0 : f 0 = 0 := by
        apply Matrix.ext; rw [Fin.forall_fin_two]
        exact ⟨Fin.forall_fin_two.mpr ⟨by simp [f], by simp [f]⟩,
          Fin.forall_fin_two.mpr ⟨by simp [f], by simp [f]⟩⟩
      have hlin : L t 0 0 = t * c₀ := by
        simpa [smul_eq_mul, c₀] using congrFun (congrFun (L.map_smul t (1 : ℝ)) 0) 0
      have hentry : abs (|t| * Real.cos t - t * c₀) ≤ ‖f t - f 0 - L t‖ := by
        rw [hf0, sub_zero]
        have hsq := Matrix.frobeniusBilin_self_eq_norm_sq (f t - L t)
        simp only [Matrix.frobeniusBilin_apply, Fin.sum_univ_two, Fin.isValue,
          Matrix.sub_apply] at hsq
        have h00 : (f t 0 0 - L t 0 0) ^ 2 ≤ ‖f t - L t‖ ^ 2 := by
          rw [← hsq]; nlinarith [sq_nonneg (f t 0 1 - L t 0 1),
            sq_nonneg (f t 1 0 - L t 1 0), sq_nonneg (f t 1 1 - L t 1 1)]
        simpa only [f, Matrix.of_apply, Matrix.cons_val_zero, hlin] using
          (sq_le_sq.mp h00).trans_eq (abs_of_nonneg (norm_nonneg _))
      exact hentry.trans ht
    have hcos0 : Real.cos (0 : ℝ) ≠ 0 := by simp
    have hprod := hf00.differentiableAt.mul ((Real.differentiableAt_cos (x := 0)).inv hcos0)
    have hev : (fun t : ℝ ↦ (|t| * Real.cos t) * (Real.cos t)⁻¹) =ᶠ[𝓝 0] abs := by
      filter_upwards [(Real.continuous_cos.tendsto 0).eventually
        (isOpen_ne.mem_nhds hcos0)] with t ht using mul_inv_cancel_right₀ ht |t|
    exact not_differentiableAt_abs_zero (hprod.congr_of_eventuallyEq hev.symm)
  · intro hconv
    have hineq := hconv.2 (mem_univ (-Real.pi)) (mem_univ Real.pi)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, abs_neg,
      abs_of_pos Real.pi_pos, Real.cos_neg, Real.cos_pi] at hineq
    rw [show (1 / 2 : ℝ) * -Real.pi + (1 / 2 : ℝ) * Real.pi = 0 by ring,
      abs_zero, zero_mul] at hineq; linarith [Real.pi_pos]
  · intro hconc
    have hineq := hconc.2 (mem_univ (-(2 * Real.pi))) (mem_univ (2 * Real.pi))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, abs_neg,
      abs_of_pos (mul_pos two_pos Real.pi_pos), Real.cos_neg, Real.cos_two_pi] at hineq
    rw [show (1 / 2 : ℝ) * -(2 * Real.pi) + (1 / 2 : ℝ) * (2 * Real.pi) = 0 by ring,
      abs_zero, zero_mul] at hineq; linarith [Real.pi_pos]
  · rw [show coupledReg X₁ f = fun t : ℝ ↦ Real.sqrt (1 + t ^ 2) + 1 from funext hformula]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    let u : ℝ := Real.sqrt (1 + x ^ 2); let v : ℝ := Real.sqrt (1 + y ^ 2)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _; have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hv_sq : v ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have huv : 1 + x * y ≤ u * v := by
      by_cases h1xy : 1 + x * y ≤ 0
      · exact h1xy.trans (mul_nonneg hu_nn hv_nn)
      · push Not at h1xy; refine le_of_sq_le_sq ?_ (mul_nonneg hu_nn hv_nn)
        nlinarith [sq_nonneg (x - y), mul_pow u v 2]
    have hcomb_sq : 1 + (a * x + b * y) ^ 2 ≤ (a * u + b * v) ^ 2 := by
      calc 1 + (a * x + b * y) ^ 2 = (a + b) ^ 2 + (a * x + b * y) ^ 2 := by rw [hab, one_pow]
        _ = a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2 + 2 * a * b * (1 + x * y) := by rw [hu_sq, hv_sq]; ring
        _ ≤ a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2 + 2 * a * b * (u * v) := by nlinarith [mul_nonneg ha hb]
        _ = (a * u + b * v) ^ 2 := by ring
    have hsqrt := Real.sqrt_le_iff.mpr ⟨by positivity, hcomb_sq⟩
    change Real.sqrt (1 + (a * x + b * y) ^ 2) + 1 ≤ a * (u + 1) + b * (v + 1); linarith
  · rw [show coupledReg X₁ f = fun t : ℝ ↦ Real.sqrt (1 + t ^ 2) + 1 from funext hformula]
    exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ ↦ by positivity).add contDiff_const
/-- Scalar rectified linear unit activation `relu(x) = max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0
/-- Definitional expansion of `relu`. -/
theorem relu_def (x : ℝ) : relu x = max x 0 := rfl
/-- On `[0, ∞)`, `relu x = x`. -/
@[simp, grind =] theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx
/-- On `(-∞, 0]`, `relu x = 0`. -/
@[simp, grind =] theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx
/-- `relu 0 = 0`. -/
@[grind =] theorem relu_zero : relu 0 = 0 := max_self 0
/-- Nonnegativity of `relu x`. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0
/-- Two-layer ReLU neural-network output feature matrix `f_θ(X) ∈ ℝ^{n × c}`. -/
def reluTwoLayerFeature {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ : Matrix (Fin h) (Fin m) ℝ × (Fin h → ℝ) × Matrix (Fin c) (Fin h) ℝ) :
    Matrix (Fin n) (Fin c) ℝ :=
  Matrix.of fun i k ↦ ∑ l : Fin h, relu (∑ j : Fin m, X i j * θ.1 l j + θ.2.1 l) * θ.2.2 k l
/-- Definitional expansion of `reluTwoLayerFeature`. -/
theorem reluTwoLayerFeature_def {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ : Matrix (Fin h) (Fin m) ℝ × (Fin h → ℝ) × Matrix (Fin c) (Fin h) ℝ) :
    reluTwoLayerFeature X θ = Matrix.of fun i k ↦
      ∑ l : Fin h, relu (∑ j : Fin m, X i j * θ.1 l j + θ.2.1 l) * θ.2.2 k l := rfl
/-- Entrywise evaluation of `reluTwoLayerFeature`. -/
@[simp, grind =] theorem reluTwoLayerFeature_apply {n m h c : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (θ : Matrix (Fin h) (Fin m) ℝ × (Fin h → ℝ) × Matrix (Fin c) (Fin h) ℝ)
    (i : Fin n) (k : Fin c) : reluTwoLayerFeature X θ i k =
      ∑ l : Fin h, relu (∑ j : Fin m, X i j * θ.1 l j + θ.2.1 l) * θ.2.2 k l := rfl
/-- Nonconvexity of `coupledReg` on a genuine `2 × 2` two-layer ReLU neural network. -/
theorem not_convexOn_coupledReg_reluTwoLayerFeature :
    ¬ ConvexOn ℝ Set.univ (coupledReg (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (reluTwoLayerFeature (h := 2) (c := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1; intro hconv
  let θA : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ := ((4 : ℝ) • I₂, 0, 0)
  let θB : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ := (0, 0, (4 : ℝ) • I₂)
  have hFA : reluTwoLayerFeature (h := 2) (c := 2) I₂ θA = 0 := by ext _ _; simp [θA]
  have hFB : reluTwoLayerFeature (h := 2) (c := 2) I₂ θB = 0 := by ext _ _; simp [θB]
  have hnn1 : Matrix.nuclearNorm I₂ = 2 := by
    rw [show I₂ = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) by
      ext _ _; simp [I₂, Matrix.one_apply, Matrix.diagonal], Matrix.nuclearNorm_diagonal]; norm_num
  have hRA : coupledReg I₂ (reluTwoLayerFeature (h := 2) (c := 2) I₂) θA = 2 := by
    rw [coupledReg_def, hFA, concatNuclearFun_zero_right, hnn1]
  have hRB : coupledReg I₂ (reluTwoLayerFeature (h := 2) (c := 2) I₂) θB = 2 := by
    rw [coupledReg_def, hFB, concatNuclearFun_zero_right, hnn1]
  let θM := (1 / 2 : ℝ) • θA + (1 / 2 : ℝ) • θB
  have hFM : reluTwoLayerFeature (h := 2) (c := 2) I₂ θM = (4 : ℝ) • I₂ := by
    apply Matrix.ext; rw [Fin.forall_fin_two]
    exact ⟨Fin.forall_fin_two.mpr
        ⟨by norm_num [I₂, θM, θA, θB, reluTwoLayerFeature_apply, Fin.sum_univ_two, relu],
         by norm_num [I₂, θM, θA, θB, reluTwoLayerFeature_apply, Fin.sum_univ_two, relu]⟩,
      Fin.forall_fin_two.mpr
        ⟨by norm_num [I₂, θM, θA, θB, reluTwoLayerFeature_apply, Fin.sum_univ_two, relu],
         by norm_num [I₂, θM, θA, θB, reluTwoLayerFeature_apply, Fin.sum_univ_two, relu]⟩⟩
  have hRM_gt : 2 < coupledReg I₂ (reluTwoLayerFeature (h := 2) (c := 2) I₂) θM := by
    open scoped Matrix.Norms.Frobenius in
    have hle := Matrix.frobenius_norm_le_nuclearNorm (Matrix.fromCols I₂ ((4 : ℝ) • I₂))
    have hsq := Matrix.frobeniusBilin_self_eq_norm_sq (Matrix.fromCols I₂ ((4 : ℝ) • I₂))
    have hval : Matrix.frobeniusBilin (Fin 2) (Fin 2 ⊕ Fin 2)
        (Matrix.fromCols I₂ ((4 : ℝ) • I₂)) (Matrix.fromCols I₂ ((4 : ℝ) • I₂)) = 34 := by
      norm_num [I₂, Matrix.frobeniusBilin_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    rw [hval] at hsq; rw [coupledReg_def, hFM, concatNuclearFun_def]
    nlinarith [norm_nonneg (Matrix.fromCols I₂ ((4 : ℝ) • I₂))]
  have hineq := hconv.2 (mem_univ θA) (mem_univ θB)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change coupledReg I₂ (reluTwoLayerFeature (h := 2) (c := 2) I₂) θM ≤ _ at hineq
  rw [hRA, hRB] at hineq; simp only [smul_eq_mul] at hineq; linarith
open scoped Matrix.Norms.Frobenius in
/-- Nonsmoothness of `coupledReg` on a genuine `2 × 2` two-layer ReLU neural network. -/
theorem exists_not_differentiableAt_coupledReg_reluTwoLayerFeature :
    ∃ θ₀ : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ,
      ¬ DifferentiableAt ℝ (coupledReg (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (reluTwoLayerFeature (h := 2) (c := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ))) θ₀ := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1; let b₀ : Fin 2 → ℝ := ![-1, 0]
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 0]]
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  let θ₀ : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ := (W₁, b₀, W₂)
  refine ⟨θ₀, fun hdiff ↦ ?_⟩
  let v : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ := (0, ![1, 0], 0)
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ θ₀ + t • v
  have hγ_diff : DifferentiableAt ℝ γ 0 := (differentiableAt_id.smul_const v).const_add θ₀
  have hγ0 : γ 0 = θ₀ := by simp [γ]
  let φ : ℝ → ℝ := fun t ↦ coupledReg I₂ (reluTwoLayerFeature (h := 2) (c := 2) I₂) (γ t)
  have hφ_diff : DifferentiableAt ℝ φ 0 :=
    (show DifferentiableAt ℝ (coupledReg I₂ (reluTwoLayerFeature (h := 2) (c := 2) I₂)) (γ 0) from
      hγ0.symm ▸ hdiff).comp (0 : ℝ) hγ_diff
  have hφ_formula : ∀ t < (2 : ℝ), φ t = Real.sqrt (1 + (relu t + 1) ^ 2) + 1 := fun t ht ↦ by
    have hγ1 : (γ t).1 = W₁ := by simp [γ, θ₀, v]
    have hγb : (γ t).2.1 = ![-1 + t, 0] := by
      rw [funext_iff, Fin.forall_fin_two]; exact ⟨by simp [γ, θ₀, v, b₀], by simp [γ, θ₀, v, b₀]⟩
    have hγ2 : (γ t).2.2 = W₂ := by simp [γ, θ₀, v]
    have hF : reluTwoLayerFeature (h := 2) (c := 2) I₂ (γ t) =
        Matrix.of ![![relu t + 1, 0], ![0, 0]] := by
      apply Matrix.ext; rw [Fin.forall_fin_two]
      refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp [reluTwoLayerFeature_apply, hγ1, hγb, hγ2, I₂, W₁, W₂, Fin.sum_univ_two]
      · simp [reluTwoLayerFeature_apply, hγ1, hγb, hγ2, I₂, W₁, W₂, Fin.sum_univ_two]
      · simp only [reluTwoLayerFeature_apply, hγ1, hγb, hγ2, I₂, W₁, W₂, Fin.sum_univ_two]
        have heval : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * W₁ 0 0 +
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * W₁ 0 1 + (-1 + t) = t - 2 := by simp [W₁]; ring
        have heval2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * W₁ 1 0 +
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * W₁ 1 1 + (![-1 + t, 0] : Fin 2 → ℝ) 1 = 0 := by
          simp [W₁]
        rw [show (![-1 + t, 0] : Fin 2 → ℝ) 0 = -1 + t from rfl, heval, heval2,
          relu_of_nonpos (by linarith), relu_zero]; simp
      · simp [reluTwoLayerFeature_apply, hγ1, hγb, hγ2, I₂, W₁, W₂, Fin.sum_univ_two]
    change coupledReg I₂ (reluTwoLayerFeature (h := 2) (c := 2) I₂) (γ t) = _
    rw [coupledReg_def, hF, concatNuclearFun_def,
      nuclearNorm_fromCols_one_rowZero (relu t + 1) 0]; simp
  have hφ0 : φ 0 = Real.sqrt 2 + 1 := by rw [hφ_formula 0 two_pos, relu_zero]; norm_num
  have hpos0 : (φ 0 - 1) * (φ 0 - 1) - 1 ≠ 0 := by
    rw [hφ0, add_sub_cancel_right, Real.mul_self_sqrt zero_le_two]; norm_num
  let ψ : ℝ → ℝ := fun y ↦ Real.sqrt ((y - 1) * (y - 1) - 1) - 1
  have hsub1 : DifferentiableAt ℝ (fun y : ℝ ↦ y - 1) (φ 0) := differentiableAt_id.sub_const (1 : ℝ)
  have hψ_diff : DifferentiableAt ℝ ψ (φ 0) :=
    (((hsub1.mul hsub1).sub_const (1 : ℝ)).sqrt hpos0).sub_const (1 : ℝ)
  have hev_relu : (ψ ∘ φ) =ᶠ[𝓝 0] relu := by
    filter_upwards [Iio_mem_nhds two_pos] with t ht
    simp only [Function.comp_apply, ψ, hφ_formula t ht, add_sub_cancel_right]
    rw [Real.mul_self_sqrt (by positivity), add_sub_cancel_left,
      Real.sqrt_sq (by linarith [relu_nonneg t]), add_sub_cancel_right]
  have hrelu_diff := (hψ_diff.comp 0 hφ_diff).congr_of_eventuallyEq hev_relu.symm
  have habs_eq : (abs : ℝ → ℝ) = fun t ↦ 2 * relu t - t := by
    ext t; rcases le_total 0 t with ht | ht <;>
      [rw [abs_of_nonneg ht, relu_of_nonneg ht]; rw [abs_of_nonpos ht, relu_of_nonpos ht]] <;> ring
  have hnot_abs := not_differentiableAt_abs_zero; rw [habs_eq] at hnot_abs
  exact hnot_abs ((hrelu_diff.const_mul 2).sub differentiableAt_id)
end CoupledRegularizerAnalysis
end Papers.arxiv_2302_11780
