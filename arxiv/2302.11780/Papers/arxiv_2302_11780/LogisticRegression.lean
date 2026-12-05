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
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Papers.arxiv_2302_11780.LipschitzGrad

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Sequences

/-!
# Coupled-Norm Regularized Multinomial Logistic Regression and Wolfe Gradient Descent

This module formalizes the multinomial logistic regression (MLR) classification model with coupled
nuclear norm regularization, its exact smoothness and unconditional global Lipschitz gradient
bounds, the sign-erratum counterexample on the printed gradient iteration, and the repaired
unconditional Wolfe–Powell gradient-descent global convergence theory from Subsection 3.1 of
Ying Gao, Yunfei Qu, Chunfeng Cui, and Deren Han, *"Improving the generalization via coupled
tensor norm regularization"*, `arXiv:2302.11780v1`. All declarations in this module are proved in
Lean with standard Lean axioms.

## Main declarations

- **Softmax probabilities, cross-entropy loss, and coupled-norm MLR objective**:
  `mlrProb`, `mlrProb_def`, `mlrProb_apply`, `mlrProb_eq_div`, `mlrProb_nonneg`, `mlrProb_pos`,
  `mlrProb_le_one`, `sum_mlrProb_eq_one`, `isSimplexWeightOn_mlrProb`, `IsOneHot`, `isOneHot_def`,
  `isOneHot_iff`, `isOneHot_single`, `IsOneHot.isSimplexWeightOn`, `crossEntropyLoss`,
  `crossEntropyLoss_def`, `crossEntropyLoss_single_eq_neg_log_mlrProb`, `crossEntropyLoss_nonneg`,
  `convexOn_crossEntropyLoss`, `mlrLoss`, `mlrLoss_def`, `mlrLoss_eq_neg_inv_card_sum`,
  `mlrLoss_eq_empiricalLoss`, `mlrObjective`, `mlrObjective_def`, `mlrObjective_eq_add`,
  `mlrLoss_nonneg`, `mlrObjective_nonneg`, `convexOn_mlrLoss`, `convexOn_mlrObjective`.
- **Exact gradients, smoothness, and unconditional global Lipschitz gradient bounds**:
  `mlrLossGrad`, `mlrLossGrad_def`, `mlrLossGrad_apply`, `mlrObjectiveGrad`,
  `mlrObjectiveGrad_def`, `coupledRegMulTransposeGrad_zero`, `contDiff_mlrLoss`,
  `hasGradientAt_mlrLoss`, `norm_mlrLossGrad_sub_le`, `hasLipschitzGrad_mlrLoss`,
  `hasGradientAt_mlrObjective`, `gradient_mlrObjective_eq`, `contDiff_one_mlrObjective`,
  `norm_mlrObjectiveGrad_sub_le`, `hasLipschitzGrad_mlrObjective`,
  `not_forall_singularValues_mul_transpose_ne_zero`.
- **Ascent-sign counterexample on the printed iteration**:
  `strictIncrease_of_ascent_step`, `not_armijo_of_ascent_step`,
  `erratum_gdl_plus_sign_counterexample`.
- **Wolfe–Powell gradient descent existence, global convergence, and small-sample witness**:
  `IsWolfeGDIterates`, `isWolfeGDIterates_def`, `isWolfeGDIterates_iff`,
  `IsStrongWolfeGDIterates`, `isStrongWolfeGDIterates_def`, `isStrongWolfeGDIterates_iff`,
  `IsStrongWolfeGDIterates.isWolfeGDIterates`, `exists_wolfeGDIterates_mlrObjective`,
  `mlrObjective_wolfe_convergence`, `exists_smallSample_mlr_wolfe_clusterPt_minimizer`.

## Source correspondence

- **Subsection 3.1, Softmax, Cross-Entropy, and Regularized MLR Model (,
  `Manuscript.tex` lines 439–460)**:
  `mlrProb`, `IsOneHot`, `crossEntropyLoss`, `mlrLoss`, `mlrLoss_eq_neg_inv_card_sum`,
  `mlrLoss_eq_empiricalLoss`, `mlrObjective`, `mlrObjective_eq_add`, `mlrLoss_nonneg`,
  `mlrObjective_nonneg`, `convexOn_mlrLoss`, `convexOn_mlrObjective`.
- **Subsection 3.1, Lemma 3.1 (, `Manuscript.tex` lines 465–509)**:
  `mlrLossGrad`, `mlrObjectiveGrad`, `contDiff_mlrLoss`, `hasGradientAt_mlrLoss`,
  `norm_mlrLossGrad_sub_le`, `hasGradientAt_mlrObjective`, `gradient_mlrObjective_eq`,
  `contDiff_one_mlrObjective`, `norm_mlrObjectiveGrad_sub_le`, `hasLipschitzGrad_mlrObjective`,
  `not_forall_singularValues_mul_transpose_ne_zero`.
- **Subsection 3.1, Algorithm & Theorem 3.3 (`Manuscript.tex` lines 515–534)**:
  `strictIncrease_of_ascent_step`, `erratum_gdl_plus_sign_counterexample`, `IsWolfeGDIterates`,
  `IsStrongWolfeGDIterates`, `exists_wolfeGDIterates_mlrObjective`,
  `mlrObjective_wolfe_convergence`, `exists_smallSample_mlr_wolfe_clusterPt_minimizer`.

## Formalization Notes

- **Subsection 3.1, Lemma 3.1(ii) & Theorem 3.3 singular-value hypothesis (`arXiv:2302.11780v1`,
  `Manuscript.tex`, lines 469, 500, 527)**:
  Lemma 3.1(ii) and Theorem 3.3 assume that all singular values of $X W^\top$ are nonzero for all
  $W$, which fails at the paper's own initialization $W^0 = 0$ (`Manuscript.tex` line 893) whenever
  $n, c \ge 1$ (`not_forall_singularValues_mul_transpose_ne_zero`). Both global Lipschitz
  continuity of $\nabla G$ (`hasLipschitzGrad_mlrObjective`) and Theorem 3.3
  (`mlrObjective_wolfe_convergence`) hold unconditionally without any singular-value hypothesis.
- **Subsection 3.1, Equation `\eqref{GDL}` (`arXiv:2302.11780v1`, `Manuscript.tex`, line 518)**:
  Equation `\eqref{GDL}` prints $W^{k+1} = W^k + \alpha_k \nabla G(W^k)$ with a $+$ sign while the
  surrounding text and proof of Theorem 3.3 describe gradient descent with Wolfe–Powell sufficient
  decrease (`\cite{more1994line}`). For any positive step $\alpha_k > 0$ at a nonstationary iterate
  of a convex differentiable objective, the $+$ update strictly increases $G$ and violates Armijo
  decrease (`strictIncrease_of_ascent_step`, `not_armijo_of_ascent_step`), and on the concrete
  one-hot $2 \times 2$ MLR instance with $X = I_2$, $Y = I_2$, $\lambda = 1$, $W^0 = 0$, and
  $\alpha_k = 1$, the literal $+$ sequence strictly increases $G(W^k)$ at every step with
  $\|W^k\|_F \to +\infty$ and admits no accumulation point (`erratum_gdl_plus_sign_counterexample`).
  Replacing $+$ by $-$ restores existence and global convergence (`IsWolfeGDIterates`,
  `exists_wolfeGDIterates_mlrObjective`, `mlrObjective_wolfe_convergence`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11780

open Filter Matrix Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Softmax Probabilities, Cross-Entropy Sample Loss, and Coupled-Norm MLR Objective -/

section MLRObjective

/-- Softmax class-`k` probability `exp(W k ⬝ᵥ x) / ∑ j, exp(W j ⬝ᵥ x)` for feature vector `x`
under weight matrix `W : Matrix c m ℝ`. -/
noncomputable def mlrProb {m c : Type*} [Fintype m] [Fintype c] (x : m → ℝ)
    (W : Matrix c m ℝ) (k : c) : ℝ :=
  Finset.univ.softmax (fun j : c ↦ W j ⬝ᵥ x) k

/-- Function-level definitional expansion of `mlrProb`. -/
theorem mlrProb_def {m c : Type*} [Fintype m] [Fintype c] (x : m → ℝ) (W : Matrix c m ℝ) :
    mlrProb x W = Finset.univ.softmax (fun j : c ↦ W j ⬝ᵥ x) := rfl

/-- Pointwise evaluation of `mlrProb` via `Finset.softmax`. -/
@[simp, grind =]
theorem mlrProb_apply {m c : Type*} [Fintype m] [Fintype c] (x : m → ℝ) (W : Matrix c m ℝ)
    (k : c) :
    mlrProb x W k = Finset.univ.softmax (fun j : c ↦ W j ⬝ᵥ x) k := rfl

/-- Explicit exponential-ratio expansion of `mlrProb x W k`. -/
theorem mlrProb_eq_div {m c : Type*} [Fintype m] [Fintype c] (x : m → ℝ) (W : Matrix c m ℝ)
    (k : c) :
    mlrProb x W k = Real.exp (W k ⬝ᵥ x) / ∑ j : c, Real.exp (W j ⬝ᵥ x) := rfl

/-- Nonnegativity of `mlrProb`. -/
theorem mlrProb_nonneg {m c : Type*} [Fintype m] [Fintype c] (x : m → ℝ) (W : Matrix c m ℝ)
    (k : c) :
    0 ≤ mlrProb x W k :=
  Finset.univ.softmax_nonneg _ k

/-- Strict positivity of `mlrProb` when the class index type `c` is nonempty. -/
theorem mlrProb_pos {m c : Type*} [Fintype m] [Fintype c] [Nonempty c] (x : m → ℝ)
    (W : Matrix c m ℝ) (k : c) :
    0 < mlrProb x W k :=
  Finset.softmax_pos Finset.univ_nonempty _ k

/-- Upper bound `mlrProb x W k ≤ 1` for every class `k`. -/
theorem mlrProb_le_one {m c : Type*} [Fintype m] [Fintype c] (x : m → ℝ) (W : Matrix c m ℝ)
    (k : c) :
    mlrProb x W k ≤ 1 :=
  Finset.softmax_le_one _ (Finset.mem_univ k)

/-- Normalization `∑ k : c, mlrProb x W k = 1` over a nonempty class type `c`. -/
theorem sum_mlrProb_eq_one {m c : Type*} [Fintype m] [Fintype c] [Nonempty c] (x : m → ℝ)
    (W : Matrix c m ℝ) :
    ∑ k : c, mlrProb x W k = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- On a nonempty class type `c`, `mlrProb x W` is a probability simplex weight on `Finset.univ`.
-/
theorem isSimplexWeightOn_mlrProb {m c : Type*} [Fintype m] [Fintype c] [Nonempty c]
    (x : m → ℝ) (W : Matrix c m ℝ) :
    Finset.univ.IsSimplexWeightOn (mlrProb x W) :=
  Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _

/-- Predicate asserting that `y : c → ℝ` is a one-hot class indicator vector `Pi.single k 1`. -/
def IsOneHot {c : Type*} [DecidableEq c] (y : c → ℝ) : Prop :=
  ∃ k : c, y = Pi.single k 1

/-- Definitional expansion of `IsOneHot`. -/
theorem isOneHot_def {c : Type*} [DecidableEq c] (y : c → ℝ) :
    IsOneHot y = (∃ k : c, y = Pi.single k 1) := rfl

/-- Characterization of `IsOneHot`. -/
@[simp, grind =]
theorem isOneHot_iff {c : Type*} [DecidableEq c] {y : c → ℝ} :
    IsOneHot y ↔ ∃ k : c, y = Pi.single k 1 := Iff.rfl

/-- Every standard basis vector `Pi.single k 1` satisfies `IsOneHot`. -/
theorem isOneHot_single {c : Type*} [DecidableEq c] (k : c) :
    IsOneHot (Pi.single k (1 : ℝ)) := ⟨k, rfl⟩

/-- Any type supporting a one-hot vector is nonempty. -/
theorem IsOneHot.nonempty {c : Type*} [DecidableEq c] {y : c → ℝ} (hy : IsOneHot y) :
    Nonempty c :=
  let ⟨k, _⟩ := hy; ⟨k⟩

/-- Every one-hot label vector on a finite class type is a probability simplex weight on
`Finset.univ`. -/
theorem IsOneHot.isSimplexWeightOn {c : Type*} [Fintype c] [DecidableEq c] {y : c → ℝ}
    (hy : IsOneHot y) :
    Finset.univ.IsSimplexWeightOn y := by
  rcases hy with ⟨k, rfl⟩
  refine ⟨fun j _ ↦ ?_, by simp⟩
  by_cases hjk : j = k <;> simp [hjk]

/-- Per-sample multinomial cross-entropy loss `-(y ⬝ᵥ z) + log(∑ j, exp(z j))` for logit vector
`z : c → ℝ` and target distribution `y : c → ℝ`. -/
noncomputable def crossEntropyLoss {c : Type*} [Fintype c] (z y : c → ℝ) : ℝ :=
  -(y ⬝ᵥ z) + Finset.univ.logSumExp z

/-- Definitional expansion of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {c : Type*} [Fintype c] (z y : c → ℝ) :
    crossEntropyLoss z y = -(y ⬝ᵥ z) + Finset.univ.logSumExp z := rfl

/-- For a one-hot target `Pi.single k 1`, `crossEntropyLoss` on linear logits `j ↦ W j ⬝ᵥ x`
equals the negative log-likelihood `-Real.log (mlrProb x W k)`. -/
theorem crossEntropyLoss_single_eq_neg_log_mlrProb {m c : Type*} [Fintype m] [Fintype c]
    [DecidableEq c] (x : m → ℝ) (W : Matrix c m ℝ) (k : c) :
    crossEntropyLoss (fun j : c ↦ W j ⬝ᵥ x) (Pi.single k 1) = -Real.log (mlrProb x W k) := by
  have hne : (Finset.univ : Finset c).Nonempty := ⟨k, Finset.mem_univ k⟩
  rw [crossEntropyLoss_def, mlrProb_apply, Finset.log_softmax hne (fun j : c ↦ W j ⬝ᵥ x) k,
    single_dotProduct, one_mul]
  ring

/-- Nonnegativity of `crossEntropyLoss z y` whenever `y` is a probability simplex weight on
`Finset.univ` (which includes all one-hot targets via `IsOneHot.isSimplexWeightOn`). -/
theorem crossEntropyLoss_nonneg {c : Type*} [Fintype c] (z : c → ℝ) {y : c → ℝ}
    (hy : Finset.univ.IsSimplexWeightOn y) :
    0 ≤ crossEntropyLoss z y := by
  rw [crossEntropyLoss_def]
  have hle : y ⬝ᵥ z ≤ Finset.univ.logSumExp z := by
    calc y ⬝ᵥ z = ∑ j : c, y j * z j := rfl
      _ ≤ ∑ j : c, y j * Finset.univ.logSumExp z :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (Finset.le_logSumExp z hj) (hy.1 j hj)
      _ = (∑ j : c, y j) * Finset.univ.logSumExp z := (Finset.sum_mul _ _ _).symm
      _ = Finset.univ.logSumExp z := by rw [hy.2, one_mul]
  linarith

/-- Convexity of `z ↦ crossEntropyLoss z y` on `Set.univ` when `c` is nonempty. -/
theorem convexOn_crossEntropyLoss {c : Type*} [Fintype c] [Nonempty c] (y : c → ℝ) :
    ConvexOn ℝ Set.univ (fun z : c → ℝ ↦ crossEntropyLoss z y) := by
  let linY : (c → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ -(y ⬝ᵥ z)
      map_add' := fun z₁ z₂ ↦ by rw [dotProduct_add, neg_add]
      map_smul' := fun r z ↦ by simp [dotProduct_smul] }
  have hlin : ConvexOn ℝ Set.univ linY :=
    (convexOn_id (s := (Set.univ : Set ℝ)) convex_univ).comp_linearMap linY
  exact hlin.add (Finset.convexOn_univ_logSumExp Finset.univ_nonempty)

/-- Empirical multinomial logistic regression cross-entropy risk
`(|n|)⁻¹ * ∑ i : n, crossEntropyLoss (fun j ↦ (X * Wᵀ) i j) (Y i)` over sample matrix
`X : Matrix n m ℝ` and label matrix `Y : Matrix n c ℝ`. -/
noncomputable def mlrLoss {n m c : Type*} [Fintype n] [Fintype m] [Fintype c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (W : Matrix c m ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ *
    ∑ i : n, crossEntropyLoss (fun j : c ↦ (X * Wᵀ) i j) (Y i)

/-- Definitional expansion of `mlrLoss`. -/
theorem mlrLoss_def {n m c : Type*} [Fintype n] [Fintype m] [Fintype c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (W : Matrix c m ℝ) :
    mlrLoss X Y W = (Fintype.card n : ℝ)⁻¹ *
      ∑ i : n, crossEntropyLoss (fun j : c ↦ (X * Wᵀ) i j) (Y i) := rfl

private lemma mul_transpose_eq_dotProduct {n m c : Type*} [Fintype m]
    (X : Matrix n m ℝ) (W : Matrix c m ℝ) (i : n) (j : c) :
    (X * Wᵀ) i j = W j ⬝ᵥ X i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mul_comm]

/-- Equivalence of `mlrLoss` with the negative log-likelihood sum formula
`-(1 / |n|) * ∑ i, ((∑ j, Y i j * (W j ⬝ᵥ X i)) - Real.log (∑ j, Real.exp (W j ⬝ᵥ X i)))`. -/
theorem mlrLoss_eq_neg_inv_card_sum {n m c : Type*} [Fintype n] [Fintype m] [Fintype c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (W : Matrix c m ℝ) :
    mlrLoss X Y W = -(1 / (Fintype.card n : ℝ)) *
      ∑ i : n, ((∑ j : c, Y i j * (W j ⬝ᵥ X i)) -
        Real.log (∑ j : c, Real.exp (W j ⬝ᵥ X i))) := by
  rw [mlrLoss_def, one_div, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [crossEntropyLoss_def, Finset.logSumExp_def, dotProduct,
    mul_transpose_eq_dotProduct]
  ring

/-- Bridge identifying `mlrLoss` on `Fin n` with the general `empiricalLoss` functional evaluated
on linear predictor `W ↦ (x ↦ W *ᵥ x)` and sample loss `crossEntropyLoss`. -/
theorem mlrLoss_eq_empiricalLoss {n : ℕ} {m c : Type*} [Fintype m] [Fintype c]
    (X : Matrix (Fin n) m ℝ) (Y : Matrix (Fin n) c ℝ) (W : Matrix c m ℝ) :
    mlrLoss X Y W =
      empiricalLoss (fun i ↦ X i) (fun i ↦ Y i) crossEntropyLoss (fun M x ↦ M *ᵥ x) W := by
  rw [mlrLoss_def, empiricalLoss_def, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; ext j
  exact mul_transpose_eq_dotProduct X W i j

/-- Coupled nuclear-norm regularized multinomial logistic regression objective
`G(W) = mlrLoss X Y W + lam * ‖[X, X * Wᵀ]‖_*`, defined as an instance of `regularizedModelObj`.
-/
noncomputable def mlrObjective {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (lam : ℝ)
    (W : Matrix c m ℝ) : ℝ :=
  regularizedModelObj (mlrLoss X Y) X (fun W ↦ X * Wᵀ) lam W

/-- Definitional expansion of `mlrObjective`. -/
theorem mlrObjective_def {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (lam : ℝ)
    (W : Matrix c m ℝ) :
    mlrObjective X Y lam W = regularizedModelObj (mlrLoss X Y) X (fun W ↦ X * Wᵀ) lam W := rfl

/-- Additive expansion `mlrObjective X Y lam W = mlrLoss X Y W + lam * concatNuclearFun X (X * Wᵀ)`.
-/
theorem mlrObjective_eq_add {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (lam : ℝ)
    (W : Matrix c m ℝ) :
    mlrObjective X Y lam W = mlrLoss X Y W + lam * concatNuclearFun X (X * Wᵀ) := rfl

/-- Nonnegativity of `mlrLoss X Y W` whenever each row `Y i` is a probability simplex weight on
`Finset.univ`. -/
theorem mlrLoss_nonneg {n m c : Type*} [Fintype n] [Fintype m] [Fintype c]
    (X : Matrix n m ℝ) {Y : Matrix n c ℝ}
    (hY : ∀ i : n, Finset.univ.IsSimplexWeightOn (Y i)) (W : Matrix c m ℝ) :
    0 ≤ mlrLoss X Y W :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ crossEntropyLoss_nonneg _ (hY i))

/-- Nonnegativity of `mlrObjective X Y lam W` whenever each row `Y i` is a probability simplex
weight on `Finset.univ` and `0 ≤ lam`. -/
theorem mlrObjective_nonneg {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) {Y : Matrix n c ℝ}
    (hY : ∀ i : n, Finset.univ.IsSimplexWeightOn (Y i)) {lam : ℝ} (hlam : 0 ≤ lam)
    (W : Matrix c m ℝ) :
    0 ≤ mlrObjective X Y lam W :=
  regularizedModelObj_nonneg (mlrLoss_nonneg X hY W) hlam

/-- Global convexity of `mlrLoss X Y` on `Set.univ` when `c` is nonempty. -/
theorem convexOn_mlrLoss {n m c : Type*} [Fintype n] [Fintype m] [Fintype c] [Nonempty c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) :
    ConvexOn ℝ Set.univ (mlrLoss X Y) := by
  have hrow : ∀ i : n, ConvexOn ℝ Set.univ
      (fun W : Matrix c m ℝ ↦ crossEntropyLoss (fun j : c ↦ (X * Wᵀ) i j) (Y i)) := fun i ↦ by
    let rowLin : Matrix c m ℝ →ₗ[ℝ] (c → ℝ) :=
      { toFun := fun W j ↦ (X * Wᵀ) i j
        map_add' := fun W₁ W₂ ↦ by ext j; simp [Matrix.transpose_add, Matrix.mul_add]
        map_smul' := fun r W ↦ by ext j; simp [Matrix.transpose_smul, Matrix.mul_smul] }
    exact (convexOn_crossEntropyLoss (Y i)).comp_linearMap rowLin
  have hsum : ConvexOn ℝ Set.univ
      (fun W : Matrix c m ℝ ↦ ∑ i : n, crossEntropyLoss (fun j : c ↦ (X * Wᵀ) i j) (Y i)) :=
    ⟨convex_univ, fun W₁ h₁ W₂ h₂ a b ha hb hab ↦ by
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (hrow i).2 h₁ h₂ ha hb hab⟩
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Global convexity of `mlrObjective X Y lam` on `Set.univ` when `c` is nonempty and `0 ≤ lam`.
-/
theorem convexOn_mlrObjective {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (mlrObjective X Y lam) := by
  let mulTrLin : Matrix c m ℝ →ₗ[ℝ] Matrix n c ℝ :=
    { toFun := fun W ↦ X * Wᵀ
      map_add' := fun W₁ W₂ ↦ by rw [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun r W ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul]; rfl }
  have hreg : ConvexOn ℝ Set.univ (fun W : Matrix c m ℝ ↦ lam * coupledReg X mulTrLin W) :=
    (convexOn_coupledReg_of_linearMap X mulTrLin).smul hlam
  exact (convexOn_mlrLoss X Y).add hreg

end MLRObjective

/-! ### 2. Exact Gradients, Smoothness, and Global Lipschitz Gradient Bounds -/

section MLRSmoothness

/-- Exact Frobenius gradient `(1 / |n|) • ((P(W) - Y)ᵀ * X)` of `mlrLoss X Y` at `W`, where
`P(W) i j = softmax(k ↦ (X * Wᵀ) i k) j`. -/
noncomputable def mlrLossGrad {n m c : Type*} [Fintype n] [Fintype m] [Fintype c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (W : Matrix c m ℝ) : Matrix c m ℝ :=
  (Fintype.card n : ℝ)⁻¹ •
    ((Matrix.of fun i j ↦ Finset.univ.softmax (fun k : c ↦ (X * Wᵀ) i k) j) - Y)ᵀ * X

/-- Definitional expansion of `mlrLossGrad`. -/
theorem mlrLossGrad_def {n m c : Type*} [Fintype n] [Fintype m] [Fintype c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (W : Matrix c m ℝ) :
    mlrLossGrad X Y W = (Fintype.card n : ℝ)⁻¹ •
      ((Matrix.of fun i j ↦ Finset.univ.softmax (fun k : c ↦ (X * Wᵀ) i k) j) - Y)ᵀ * X := rfl

/-- Entrywise expansion of `mlrLossGrad` in terms of `mlrProb`. -/
theorem mlrLossGrad_apply {n m c : Type*} [Fintype n] [Fintype m] [Fintype c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (W : Matrix c m ℝ) (j : c) (l : m) :
    mlrLossGrad X Y W j l =
      (Fintype.card n : ℝ)⁻¹ * ∑ i : n, (mlrProb (X i) W j - Y i j) * X i l := by
  rw [mlrLossGrad_def, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
    mlrProb_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; congr 1; ext k
  simp [dotProduct, mul_comm]

/-- Exact Frobenius gradient `mlrLossGrad X Y W + lam • coupledRegMulTransposeGrad X W` of the
coupled-norm regularized MLR objective `mlrObjective X Y lam`. -/
noncomputable def mlrObjectiveGrad {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (lam : ℝ)
    (W : Matrix c m ℝ) : Matrix c m ℝ :=
  mlrLossGrad X Y W + lam • coupledRegMulTransposeGrad X W

/-- Definitional expansion of `mlrObjectiveGrad`. -/
theorem mlrObjectiveGrad_def {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (lam : ℝ)
    (W : Matrix c m ℝ) :
    mlrObjectiveGrad X Y lam W = mlrLossGrad X Y W + lam • coupledRegMulTransposeGrad X W := rfl

/-- At `W = 0`, the coupled regularizer gradient `coupledRegMulTransposeGrad X 0` vanishes
identically for every feature matrix `X : Matrix n m ℝ`. -/
theorem coupledRegMulTransposeGrad_zero {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] (X : Matrix n m ℝ) :
    coupledRegMulTransposeGrad X (0 : Matrix c m ℝ) = 0 := by
  classical
  obtain ⟨U₁, V₁, σ₁, hU₁, hV₁, hσ₁, hX⟩ := Matrix.exists_compactSVD_pos X
  let V : Matrix (m ⊕ c) (Fin X.rank) ℝ := Matrix.fromRows V₁ 0
  have hV : Vᵀ * V = 1 := by
    ext a b
    simpa [V, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hV₁ a) b
  have hSVD : Matrix.fromCols X (X * (0 : Matrix c m ℝ)ᵀ) = U₁ * Matrix.diagonal σ₁ * Vᵀ := by
    ext i (j | k)
    · simpa [V, Matrix.mul_apply] using congrFun (congrFun hX i) j
    · simp [V, Matrix.mul_apply]
  rw [coupledRegMulTransposeGrad_eq_of_svd hU₁ hV hσ₁ hSVD]
  have hV₂ : V.submatrix Sum.inr id = 0 := by ext _ _; rfl
  rw [hV₂, Matrix.zero_mul, Matrix.zero_mul]

open scoped Matrix.Norms.Frobenius in
private noncomputable def entryCLM {p q : Type*} (j : p) (l : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M j l
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply l).comp (continuous_apply j) }

open scoped Matrix.Norms.Frobenius in
private lemma entryCLM_apply {p q : Type*} (j : p) (l : q)
    (M : Matrix p q ℝ) : entryCLM j l M = M j l := rfl

open scoped Matrix.Norms.Frobenius in
private noncomputable def logitCLM {n m c : Type*} [Fintype m]
    (X : Matrix n m ℝ) (i : n) (j : c) : Matrix c m ℝ →L[ℝ] ℝ :=
  ∑ l : m, X i l • entryCLM j l

open scoped Matrix.Norms.Frobenius in
private lemma logitCLM_apply {n m c : Type*} [Fintype m]
    (X : Matrix n m ℝ) (i : n) (j : c) (W : Matrix c m ℝ) :
    logitCLM X i j W = (X * Wᵀ) i j := by
  simp [logitCLM, sum_apply, smul_apply, entryCLM_apply, Matrix.mul_apply]

/-- Global `C^∞` smoothness (`ContDiff ℝ ⊤`) of `mlrLoss X Y` on `Matrix c m ℝ` equipped with the
Frobenius norm when `c` is nonempty. -/
theorem contDiff_mlrLoss {n m c : Type*} [Fintype n] [Fintype m] [Fintype c] [Nonempty c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ (⊤ : ℕ∞) (mlrLoss X Y) := by
  open scoped Matrix.Norms.Frobenius in
  have hfn : mlrLoss X Y = fun W : Matrix c m ℝ ↦
      (Fintype.card n : ℝ)⁻¹ * ∑ i : n,
        (-(∑ j : c, Y i j * logitCLM X i j W) +
          Real.log (∑ j : c, Real.exp (logitCLM X i j W))) := by
    ext W
    simp only [mlrLoss_def, crossEntropyLoss_def, Finset.logSumExp_def, dotProduct,
      logitCLM_apply]
  rw [hfn]
  refine contDiff_const.mul <| ContDiff.sum fun i _ ↦ ?_
  have hlin : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Matrix c m ℝ ↦ -(∑ j : c, Y i j * logitCLM X i j W)) :=
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (logitCLM X i j).contDiff).neg
  have hexp : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Matrix c m ℝ ↦ ∑ j : c, Real.exp (logitCLM X i j W)) :=
    ContDiff.sum fun j _ ↦ (logitCLM X i j).contDiff.exp
  exact hlin.add (hexp.log fun W ↦
    (Finset.sum_exp_pos Finset.univ_nonempty fun j ↦ logitCLM X i j W).ne')

open scoped Matrix.Norms.Frobenius in
private lemma frobeniusBilin_hasFDerivAt_iff_hasGradientAt {p q : Type*} [Fintype p] [Fintype q]
    (R : Matrix p q ℝ → ℝ) (G₀ W : Matrix p q ℝ) :
    HasFDerivAt R (LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin p q G₀)) W ↔
      HasGradientAt R G₀ W := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h2 := @hasFDerivAt_iff_isLittleO ℝ _ (Matrix p q ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ R
    ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) W
  have heq : ∀ M : Matrix p q ℝ,
      R M - R W - (LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin p q G₀)) (M - W) =
      R M - R W - ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) (M - W) := fun M ↦ by
    change R M - R W - Matrix.frobeniusBilin p q G₀ (M - W) = _
    simp only [InnerProductSpace.toDual_apply_apply, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobeniusBilin_apply]
  exact ⟨fun h ↦ h2.mpr (h.isLittleO.congr_left heq),
    fun h ↦ hasFDerivAt_iff_isLittleO.mpr ((h2.mp h).congr_left fun M ↦ (heq M).symm)⟩

/-- At every `W : Matrix c m ℝ`, `mlrLoss X Y` has Frobenius gradient `mlrLossGrad X Y W` when `c`
is nonempty. -/
theorem hasGradientAt_mlrLoss {n m c : Type*} [Fintype n] [Fintype m] [Fintype c] [Nonempty c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (W : Matrix c m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    HasGradientAt (mlrLoss X Y) (mlrLossGrad X Y W) W := by
  open scoped Matrix.Norms.Frobenius in
  rw [← frobeniusBilin_hasFDerivAt_iff_hasGradientAt]
  have hrow : ∀ i : n, HasFDerivAt
      (fun M : Matrix c m ℝ ↦ crossEntropyLoss (fun j : c ↦ (X * Mᵀ) i j) (Y i))
      (∑ j : c, (Finset.univ.softmax (fun k : c ↦ (X * Wᵀ) i k) j - Y i j) • logitCLM X i j)
      W := fun i ↦ by
    have hdot := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset c)) ↦
      ((logitCLM X i j).hasFDerivAt (x := W)).const_mul (-Y i j)
    have hexp := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset c)) ↦
      ((logitCLM X i j).hasFDerivAt (x := W)).exp
    have hpos : 0 < ∑ j : c, Real.exp (logitCLM X i j W) :=
      Finset.sum_exp_pos Finset.univ_nonempty _
    have hlse := hexp.log hpos.ne'
    have hfn_ce : (fun M : Matrix c m ℝ ↦
        (∑ j : c, (-Y i j) * logitCLM X i j M) +
          Real.log (∑ j : c, Real.exp (logitCLM X i j M))) =
        fun M : Matrix c m ℝ ↦ crossEntropyLoss (fun j : c ↦ (X * Mᵀ) i j) (Y i) := by
      ext M
      simp only [crossEntropyLoss_def, Finset.logSumExp_def, dotProduct, logitCLM_apply,
        neg_mul, Finset.sum_neg_distrib]
    have hcomb := hdot.fun_add hlse
    rw [hfn_ce] at hcomb
    refine hcomb.congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
    change (∑ j : c, (-Y i j) • logitCLM X i j +
        (∑ j : c, Real.exp (logitCLM X i j W))⁻¹ •
          ∑ j : c, Real.exp (logitCLM X i j W) • logitCLM X i j) Δ =
      (∑ j : c, (Finset.univ.softmax (fun k : c ↦ (X * Wᵀ) i k) j - Y i j) • logitCLM X i j) Δ
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, Finset.softmax_apply,
      logitCLM_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum : HasFDerivAt (mlrLoss X Y)
      ((Fintype.card n : ℝ)⁻¹ • ∑ i : n,
        ∑ j : c, (Finset.univ.softmax (fun k : c ↦ (X * Wᵀ) i k) j - Y i j) • logitCLM X i j)
      W :=
    (HasFDerivAt.fun_sum fun i _ ↦ hrow i).const_mul (Fintype.card n : ℝ)⁻¹
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  change ((Fintype.card n : ℝ)⁻¹ • ∑ i : n,
      ∑ j : c, (Finset.univ.softmax (fun k : c ↦ (X * Wᵀ) i k) j - Y i j) • logitCLM X i j) Δ =
    Matrix.frobeniusBilin c m (mlrLossGrad X Y W) Δ
  simp only [smul_apply, sum_apply, smul_eq_mul, logitCLM, entryCLM_apply,
    Matrix.frobeniusBilin_apply, mlrLossGrad_apply, mlrProb_apply, mul_transpose_eq_dotProduct]
  calc (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : c,
        (Finset.univ.softmax (fun k : c ↦ W k ⬝ᵥ X i) j - Y i j) * ∑ l : m, X i l * Δ j l
      = ∑ i : n, ∑ j : c, ∑ l : m,
          (Fintype.card n : ℝ)⁻¹ *
            ((Finset.univ.softmax (fun k : c ↦ W k ⬝ᵥ X i) j - Y i j) * X i l) * Δ j l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ j : c, ∑ i : n, ∑ l : m,
          (Fintype.card n : ℝ)⁻¹ *
            ((Finset.univ.softmax (fun k : c ↦ W k ⬝ᵥ X i) j - Y i j) * X i l) * Δ j l :=
        Finset.sum_comm
    _ = ∑ j : c, ∑ l : m,
          ((Fintype.card n : ℝ)⁻¹ *
            ∑ i : n, (Finset.univ.softmax (fun k : c ↦ W k ⬝ᵥ X i) j - Y i j) * X i l) * Δ j l := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

private lemma sum_softmax_sub_sq_le {c : Type*} [Fintype c] [Nonempty c] (z₁ z₂ : c → ℝ) :
    ∑ j : c, (Finset.univ.softmax z₁ j - Finset.univ.softmax z₂ j) ^ 2 ≤
      ∑ j : c, (z₁ j - z₂ j) ^ 2 := by
  let u : c → ℝ := fun j ↦ z₁ j - z₂ j
  let v : c → ℝ := fun j ↦ Finset.univ.softmax z₁ j - Finset.univ.softmax z₂ j
  let zSeg : ℝ → c → ℝ := fun t j ↦ z₂ j + t * u j
  let pSeg : ℝ → c → ℝ := fun t ↦ Finset.univ.softmax (zSeg t)
  let φ : ℝ → ℝ := fun t ↦ ∑ j : c, v j * pSeg t j
  let φ' : ℝ → ℝ := fun t ↦
    ∑ j : c, v j * (pSeg t j * (u j - ∑ k : c, pSeg t k * u k))
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hexp : ∀ k : c, HasDerivAt (fun s : ℝ ↦ Real.exp (zSeg s k))
        (Real.exp (zSeg t k) * u k) t := fun k ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ zSeg s k) (u k) t := by
        have hm : HasDerivAt (fun s : ℝ ↦ s * u k) (1 * u k) t := (hasDerivAt_id t).mul_const (u k)
        rw [one_mul] at hm
        exact hm.const_add (z₂ k)
      exact hlin.exp
    have hsum_exp : HasDerivAt (fun s : ℝ ↦ ∑ k : c, Real.exp (zSeg s k))
        (∑ k : c, Real.exp (zSeg t k) * u k) t :=
      HasDerivAt.fun_sum fun k _ ↦ hexp k
    have hS_pos : 0 < ∑ k : c, Real.exp (zSeg t k) :=
      Finset.sum_exp_pos Finset.univ_nonempty (zSeg t)
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hquot : HasDerivAt (fun s : ℝ ↦ pSeg s j)
        (pSeg t j * (u j - ∑ k : c, pSeg t k * u k)) t := by
      have hdiv := (hexp j).div hsum_exp hS_pos.ne'
      refine hdiv.congr_deriv ?_
      simp only [pSeg, Finset.softmax_apply]
      set S : ℝ := ∑ k : c, Real.exp (zSeg t k)
      have hrew : ∑ k : c, Real.exp (zSeg t k) / S * u k =
          (∑ k : c, Real.exp (zSeg t k) * u k) / S := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew]
      field_simp [hS_pos.ne']
    exact hquot.const_mul (v j)
  have hdiff : Differentiable ℝ φ := fun t ↦ (hderiv t).differentiableAt
  obtain ⟨ξ, _, hslope⟩ := exists_deriv_eq_slope φ zero_lt_one hdiff.continuous.continuousOn
    (fun t _ ↦ (hdiff t).differentiableWithinAt)
  rw [(hderiv ξ).deriv, sub_zero, div_one] at hslope
  have hφ10 : φ 1 - φ 0 = ∑ j : c, v j ^ 2 := by
    have hz1 : zSeg 1 = z₁ := by ext j; simp [zSeg, u]
    have hz0 : zSeg 0 = z₂ := by ext j; simp [zSeg]
    simp only [φ, pSeg, hz1, hz0, ← Finset.sum_sub_distrib, ← mul_sub, v, sq]
  let w : c → ℝ := fun j ↦ pSeg ξ j * (u j - ∑ k : c, pSeg ξ k * u k)
  have hcs : φ' ξ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖ := by
    have hin : φ' ξ = ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫ := by
      rw [PiLp.inner_apply]; simp [φ', w, mul_comm]
    rw [hin]; exact real_inner_le_norm _ _
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : c, v j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
  have hw_sq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ ∑ j : c, u j ^ 2 := by
    have hw1 : ‖WithLp.toLp 2 w‖ ^ 2 = ∑ j : c, w j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
    rw [hw1]
    set m_u : ℝ := ∑ k : c, pSeg ξ k * u k
    have hp_nn : ∀ j : c, 0 ≤ pSeg ξ j := fun j ↦ Finset.univ.softmax_nonneg _ j
    have hp_le1 : ∀ j : c, pSeg ξ j ≤ 1 := fun j ↦ Finset.softmax_le_one _ (Finset.mem_univ j)
    have hp_sum : ∑ j : c, pSeg ξ j = 1 := Finset.sum_softmax Finset.univ_nonempty _
    have hstep1 : ∑ j : c, w j ^ 2 ≤ ∑ j : c, pSeg ξ j * (u j - m_u) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp [w]
      have hp2 : pSeg ξ j ^ 2 ≤ pSeg ξ j := by nlinarith [hp_nn j, hp_le1 j]
      calc (pSeg ξ j * (u j - m_u)) ^ 2 = pSeg ξ j ^ 2 * (u j - m_u) ^ 2 := by ring
        _ ≤ pSeg ξ j * (u j - m_u) ^ 2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
    have hstep2 : ∑ j : c, pSeg ξ j * (u j - m_u) ^ 2 =
        (∑ j : c, pSeg ξ j * u j ^ 2) - m_u ^ 2 := by
      have hexp_j : ∀ j : c, pSeg ξ j * (u j - m_u) ^ 2 =
          pSeg ξ j * u j ^ 2 - 2 * m_u * (pSeg ξ j * u j) + m_u ^ 2 * pSeg ξ j := fun _ ↦ by ring
      simp_rw [hexp_j, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
      change (∑ x : c, pSeg ξ x * u x ^ 2) - 2 * m_u * m_u + m_u ^ 2 * 1 = _
      ring
    have hstep3 : ∑ j : c, pSeg ξ j * u j ^ 2 ≤ ∑ j : c, u j ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp_le1 j) (sq_nonneg (u j))
    linarith [hstep1, hstep2, hstep3, sq_nonneg m_u]
  have hv_le_w : ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 w‖ := by
    have hineq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖ := by
      linarith [hv_sq, hφ10, hslope, hcs]
    by_cases hv0 : ‖WithLp.toLp 2 v‖ = 0
    · rw [hv0]; exact norm_nonneg _
    · have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      nlinarith
  calc ∑ j : c, v j ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := hv_sq.symm
    _ ≤ ‖WithLp.toLp 2 w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le_w 2
    _ ≤ ∑ j : c, u j ^ 2 := hw_sq

/-- Global Frobenius-norm Lipschitz bound on `mlrLossGrad X Y`: for any `W₁ W₂ : Matrix c m ℝ`,
`‖mlrLossGrad X Y W₁ - mlrLossGrad X Y W₂‖_F ≤ ((|n|)⁻¹ * ‖X‖_F ^ 2) * ‖W₁ - W₂‖_F`. -/
theorem norm_mlrLossGrad_sub_le {n m c : Type*} [Fintype n] [Fintype m] [Fintype c] [Nonempty c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (W₁ W₂ : Matrix c m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖mlrLossGrad X Y W₁ - mlrLossGrad X Y W₂‖ ≤
      ((Fintype.card n : ℝ)⁻¹ * ‖X‖ ^ 2) * ‖W₁ - W₂‖ := by
  open scoped Matrix.Norms.Frobenius in
  let P : Matrix c m ℝ → Matrix n c ℝ :=
    fun W ↦ Matrix.of fun i j ↦ Finset.univ.softmax (fun k : c ↦ (X * Wᵀ) i k) j
  have hdiff_eq : mlrLossGrad X Y W₁ - mlrLossGrad X Y W₂ =
      (Fintype.card n : ℝ)⁻¹ • (((P W₁ - P W₂)ᵀ) * X) := by
    rw [mlrLossGrad_def, mlrLossGrad_def, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
      ← Matrix.sub_mul, ← Matrix.transpose_sub]
    congr 3; ext i j; simp [P]
  have hP_le : ‖P W₁ - P W₂‖ ≤ ‖X * (W₁ - W₂)ᵀ‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
    simp only [Matrix.frobeniusBilin_apply, ← sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow := sum_softmax_sub_sq_le (fun k : c ↦ (X * W₁ᵀ) i k) (fun k : c ↦ (X * W₂ᵀ) i k)
    have hsub_tr : ∀ k : c, (X * (W₁ - W₂)ᵀ) i k = (X * W₁ᵀ) i k - (X * W₂ᵀ) i k := fun k ↦ by
      rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_apply]
    simpa only [P, Matrix.sub_apply, Matrix.of_apply, hsub_tr] using hrow
  have hXW_le : ‖X * (W₁ - W₂)ᵀ‖ ≤ ‖X‖ * ‖W₁ - W₂‖ := by
    calc ‖X * (W₁ - W₂)ᵀ‖ ≤ ‖X‖ * ‖(W₁ - W₂)ᵀ‖ := Matrix.frobenius_norm_mul X (W₁ - W₂)ᵀ
      _ = ‖X‖ * ‖W₁ - W₂‖ := by rw [Matrix.frobenius_norm_transpose]
  have hmul_le : ‖(P W₁ - P W₂)ᵀ * X‖ ≤ ‖X‖ ^ 2 * ‖W₁ - W₂‖ := by
    calc ‖(P W₁ - P W₂)ᵀ * X‖ ≤ ‖(P W₁ - P W₂)ᵀ‖ * ‖X‖ := Matrix.frobenius_norm_mul _ X
      _ = ‖P W₁ - P W₂‖ * ‖X‖ := by rw [Matrix.frobenius_norm_transpose]
      _ ≤ (‖X‖ * ‖W₁ - W₂‖) * ‖X‖ :=
          mul_le_mul_of_nonneg_right (hP_le.trans hXW_le) (norm_nonneg X)
      _ = ‖X‖ ^ 2 * ‖W₁ - W₂‖ := by ring
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr (Nat.cast_nonneg _))

open scoped Matrix.Norms.Frobenius in
private lemma hasLipschitzGrad_of_hasGradientAt_and_lip {p q : Type*} [Fintype p] [Fintype q]
    {L : ℝ} {f : Matrix p q ℝ → ℝ} {g : Matrix p q ℝ → Matrix p q ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ M : Matrix p q ℝ, HasGradientAt f (g M) M)
    (hlip : ∀ M₁ M₂ : Matrix p q ℝ, ‖g M₁ - g M₂‖ ≤ L * ‖M₁ - M₂‖) :
    TauCeti.HasLipschitzGrad L f g := by
  refine (@TauCeti.hasLipschitzGrad_iff (Matrix p q ℝ) _
      Matrix.frobeniusInnerProductSpace L f g).mpr ⟨hL, fun M ↦ ?_, hlip⟩
  have hg := hasGradientAt_iff_hasFDerivAt.mp (hgrad M)
  have h1 := @hasFDerivAt_iff_isLittleO ℝ _ (Matrix p q ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ f
    ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) (g M)) M
  have h2 := @hasFDerivAt_iff_isLittleO ℝ _ (Matrix p q ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ f
    ((@innerSL ℝ (Matrix p q ℝ) _ _ Matrix.frobeniusInnerProductSpace) (g M)) M
  exact h2.mpr ((h1.mp hg).congr_left fun _ ↦ rfl)

/-- Coordinate-free `HasLipschitzGrad` packaging for `mlrLoss X Y` on `Matrix c m ℝ`. -/
theorem hasLipschitzGrad_mlrLoss {n m c : Type*} [Fintype n] [Fintype m] [Fintype c] [Nonempty c]
    (X : Matrix n m ℝ) (Y : Matrix n c ℝ) :
    open scoped Matrix.Norms.Frobenius in
    TauCeti.HasLipschitzGrad ((Fintype.card n : ℝ)⁻¹ * ‖X‖ ^ 2)
      (mlrLoss X Y) (mlrLossGrad X Y) := by
  open scoped Matrix.Norms.Frobenius in
  exact hasLipschitzGrad_of_hasGradientAt_and_lip
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
    (hasGradientAt_mlrLoss X Y) (norm_mlrLossGrad_sub_le X Y)

/-- Unconditional Frobenius gradient `HasGradientAt (mlrObjective X Y lam)
(mlrObjectiveGrad X Y lam W) W` at every `W : Matrix c m ℝ` (requiring no singular-value condition
on `X * Wᵀ`). -/
theorem hasGradientAt_mlrObjective {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (lam : ℝ)
    (W : Matrix c m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    HasGradientAt (mlrObjective X Y lam) (mlrObjectiveGrad X Y lam W) W := by
  open scoped Matrix.Norms.Frobenius in
  rw [← frobeniusBilin_hasFDerivAt_iff_hasGradientAt]
  have hloss := (frobeniusBilin_hasFDerivAt_iff_hasGradientAt _ _ W).mpr
    (hasGradientAt_mlrLoss X Y W)
  have hreg := ((frobeniusBilin_hasFDerivAt_iff_hasGradientAt _ _ W).mpr
    (hasGradientAt_coupledReg_mulTranspose (c := c) X W)).const_mul lam
  refine (hloss.add hreg).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  change Matrix.frobeniusBilin c m (mlrLossGrad X Y W) Δ +
      lam * Matrix.frobeniusBilin c m (coupledRegMulTransposeGrad X W) Δ =
    Matrix.frobeniusBilin c m (mlrObjectiveGrad X Y lam W) Δ
  simp [mlrObjectiveGrad_def, map_add, map_smul, smul_eq_mul]

/-- Identification `gradient (mlrObjective X Y lam) W = mlrObjectiveGrad X Y lam W` under the
Frobenius inner product on `Matrix c m ℝ`. -/
theorem gradient_mlrObjective_eq {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (lam : ℝ)
    (W : Matrix c m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    gradient (mlrObjective X Y lam) W = mlrObjectiveGrad X Y lam W := by
  open scoped Matrix.Norms.Frobenius in
  exact (hasGradientAt_mlrObjective X Y lam W).gradient

/-- Unconditional global `C^1` smoothness (`ContDiff ℝ 1`) of `mlrObjective X Y lam` on
`Matrix c m ℝ`. -/
theorem contDiff_one_mlrObjective {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ) (lam : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ 1 (mlrObjective X Y lam) := by
  open scoped Matrix.Norms.Frobenius in
  exact ((contDiff_mlrLoss X Y).of_le (by decide)).add
    (contDiff_const.mul (contDiff_one_coupledReg_mulTranspose (c := c) X))

/-- Unconditional global Lipschitz bound on `mlrObjectiveGrad X Y lam` for `0 ≤ lam` (requiring no
singular-value condition on `X * Wᵀ`). -/
theorem norm_mlrObjectiveGrad_sub_le {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (W₁ W₂ : Matrix c m ℝ) :
    let L_reg : ℝ := (open scoped Matrix.Norms.L2Operator in ‖X‖)
    open scoped Matrix.Norms.Frobenius in
    ‖mlrObjectiveGrad X Y lam W₁ - mlrObjectiveGrad X Y lam W₂‖ ≤
      ((Fintype.card n : ℝ)⁻¹ * ‖X‖ ^ 2 + lam * L_reg) * ‖W₁ - W₂‖ := by
  intro L_reg
  have hreg_lip := norm_coupledRegMulTransposeGrad_sub_le X W₁ W₂
  open scoped Matrix.Norms.Frobenius in
  have hsub : mlrObjectiveGrad X Y lam W₁ - mlrObjectiveGrad X Y lam W₂ =
      (mlrLossGrad X Y W₁ - mlrLossGrad X Y W₂) +
        lam • (coupledRegMulTransposeGrad X W₁ - coupledRegMulTransposeGrad X W₂) := by
    simp only [mlrObjectiveGrad_def, smul_sub]
    abel
  rw [hsub]
  have h1 := norm_mlrLossGrad_sub_le X Y W₁ W₂
  have h2 : ‖lam • (coupledRegMulTransposeGrad X W₁ - coupledRegMulTransposeGrad X W₂)‖ ≤
      (lam * L_reg) * ‖W₁ - W₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg hlam, mul_assoc]
    exact mul_le_mul_of_nonneg_left hreg_lip hlam
  calc ‖(mlrLossGrad X Y W₁ - mlrLossGrad X Y W₂) +
          lam • (coupledRegMulTransposeGrad X W₁ - coupledRegMulTransposeGrad X W₂)‖
      ≤ ‖mlrLossGrad X Y W₁ - mlrLossGrad X Y W₂‖ +
          ‖lam • (coupledRegMulTransposeGrad X W₁ - coupledRegMulTransposeGrad X W₂)‖ :=
        norm_add_le _ _
    _ ≤ ((Fintype.card n : ℝ)⁻¹ * ‖X‖ ^ 2) * ‖W₁ - W₂‖ + (lam * L_reg) * ‖W₁ - W₂‖ :=
        add_le_add h1 h2
    _ = ((Fintype.card n : ℝ)⁻¹ * ‖X‖ ^ 2 + lam * L_reg) * ‖W₁ - W₂‖ := by ring

/-- Unconditional coordinate-free `HasLipschitzGrad` packaging for `mlrObjective X Y lam` on
`Matrix c m ℝ` for `0 ≤ lam`, without any singular-value condition on `X * Wᵀ`. -/
theorem hasLipschitzGrad_mlrObjective {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) (Y : Matrix n c ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let L_reg : ℝ := (open scoped Matrix.Norms.L2Operator in ‖X‖)
    open scoped Matrix.Norms.Frobenius in
    TauCeti.HasLipschitzGrad ((Fintype.card n : ℝ)⁻¹ * ‖X‖ ^ 2 + lam * L_reg)
      (mlrObjective X Y lam) (mlrObjectiveGrad X Y lam) := by
  intro L_reg
  have hL_reg : 0 ≤ L_reg := by
    dsimp [L_reg]; open scoped Matrix.Norms.L2Operator in exact norm_nonneg X
  open scoped Matrix.Norms.Frobenius in
  exact hasLipschitzGrad_of_hasGradientAt_and_lip
    (add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
      (mul_nonneg hlam hL_reg))
    (hasGradientAt_mlrObjective X Y lam) (norm_mlrObjectiveGrad_sub_le X Y hlam)

/-- Whenever `n` and `c` are nonempty, at `W = 0` (`X * 0ᵀ = 0`), the leading singular value
`(Matrix.toEuclideanLin (X * 0ᵀ)).singularValues 0` is `0`, refuting any global `∀ W` nonzero
singular-value condition across `Matrix c m ℝ`. -/
theorem not_forall_singularValues_mul_transpose_ne_zero {n m c : Type*} [Fintype n] [Nonempty n]
    [Fintype m] [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) :
    (Matrix.toEuclideanLin (X * (0 : Matrix c m ℝ)ᵀ)).singularValues 0 = 0 ∧
      ¬ ∀ W : Matrix c m ℝ, ∀ k < min (Fintype.card n) (Fintype.card c),
        (Matrix.toEuclideanLin (X * Wᵀ)).singularValues k ≠ 0 := by
  have h0 : (Matrix.toEuclideanLin (X * (0 : Matrix c m ℝ)ᵀ)).singularValues 0 = 0 := by
    simp [Matrix.transpose_zero]
  refine ⟨h0, fun hall ↦ ?_⟩
  have hlt : 0 < min (Fintype.card n) (Fintype.card c) :=
    lt_min Fintype.card_pos Fintype.card_pos
  exact hall 0 0 hlt h0

end MLRSmoothness

/-! ### 3. Counterexample on the `+` Sign in the Printed Gradient Update -/

private def hilbertSMul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (x : H) : H := r • x

open scoped Matrix.Norms.Frobenius in
private lemma hilbertSMul_matrix_eq {p q : Type*} [Fintype p] [Fintype q]
    (r : ℝ) (A : Matrix p q ℝ) :
    hilbertSMul r A = r • A := by
  have hin : ∀ B : Matrix p q ℝ, ⟪hilbertSMul r A - r • A, B⟫ = 0 := fun B ↦ by
    have h1 : ⟪hilbertSMul r A, B⟫ = r * ⟪A, B⟫ := by
      simpa [hilbertSMul] using (inner_smul_left (𝕜 := ℝ) A B r)
    have h2 : ⟪r • A, B⟫ = r * ⟪A, B⟫ := by
      simpa using Matrix.frobenius_inner_smul_left r A B
    rw [inner_sub_left, h1, h2, sub_self]
  have h0 := hin (hilbertSMul r A - r • A)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  exact sub_eq_zero.mp h0

section AscentSignCounterexample

private lemma matrix_supporting_hyperplane {c m : Type*} [Fintype c] [Fintype m]
    {G : Matrix c m ℝ → ℝ} {W g : Matrix c m ℝ}
    (hconv : ConvexOn ℝ Set.univ G)
    (hgrad : open scoped Matrix.Norms.Frobenius in HasGradientAt G g W)
    (M : Matrix c m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    G W + ⟪g, M - W⟫ ≤ G M := by
  open scoped Matrix.Norms.Frobenius in
  have hfd : HasFDerivAt G (LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin c m g)) W :=
    (frobeniusBilin_hasFDerivAt_iff_hasGradientAt G g W).mpr hgrad
  have hline : HasDerivAt (fun t : ℝ ↦ W + t • (M - W)) (M - W) 0 := by
    have hm : HasDerivAt (fun t : ℝ ↦ t • (M - W)) ((1 : ℝ) • (M - W)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (M - W)
    rw [one_smul] at hm
    exact hm.const_add W
  have hfd0 : HasFDerivAt G (LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin c m g))
      (W + (0 : ℝ) • (M - W)) := by simpa only [zero_smul, add_zero] using hfd
  have hcomp := hfd0.comp_hasDerivAt 0 hline
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (G (W + t • (M - W)) - G W) ≤ G M - G W := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : W + t • (M - W) = (1 - t) • W + t • M := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hc := hconv.2 (mem_univ W) (mem_univ M) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [hcomb, inv_mul_eq_div]
    simp only [smul_eq_mul] at hc
    rw [div_le_iff₀ ht.1]
    linarith
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (W + t • (M - W)) - G W)) (𝓝[>] 0)
      (𝓝 ((LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin c m g)) (M - W))) :=
    hcomp.tendsto_slope_zero_right.congr fun t ↦ by simp [Function.comp_apply, smul_eq_mul]
  have hlim : (LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin c m g)) (M - W) ≤
      G M - G W := le_of_tendsto htend hslope_le
  change Matrix.frobeniusBilin c m g (M - W) ≤ G M - G W at hlim
  rw [Matrix.frobeniusBilin_apply, ← Matrix.frobenius_real_inner_eq_sum_mul] at hlim
  linarith

/-- Moving along `+α • g` (`α > 0`, `g ≠ 0`) for any convex function `G : Matrix c m ℝ → ℝ` with
Frobenius gradient `g` at `W` strictly increases `G` by at least `α * ‖g‖_F ^ 2 > 0`. -/
theorem strictIncrease_of_ascent_step {c m : Type*} [Fintype c] [Fintype m]
    {G : Matrix c m ℝ → ℝ} {W g : Matrix c m ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ G)
    (hgrad : open scoped Matrix.Norms.Frobenius in HasGradientAt G g W)
    (hg : g ≠ 0) (hα : 0 < α) :
    G W < G (W + α • g) := by
  open scoped Matrix.Norms.Frobenius in
  have hsupp := matrix_supporting_hyperplane hconv hgrad (W + α • g)
  have hin : ⟪g, (W + α • g) - W⟫ = α * ‖g‖ ^ 2 := by
    rw [add_sub_cancel_left, real_inner_comm, Matrix.frobenius_inner_smul_left, starRingEnd_apply,
      star_trivial, real_inner_self_eq_norm_sq]
  rw [hin] at hsupp
  have hpos : 0 < α * ‖g‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hg))
  linarith

/-- No positive step length `α > 0` along the ascent direction `+g` (`g ≠ 0`) of a convex
differentiable objective `G` can satisfy the Armijo sufficient-decrease inequality
`G (W + α • g) ≤ G W - c₁ * α * ‖g‖_F ^ 2` for `0 ≤ c₁`. -/
theorem not_armijo_of_ascent_step {c m : Type*} [Fintype c] [Fintype m]
    {G : Matrix c m ℝ → ℝ} {W g : Matrix c m ℝ} {α c₁ : ℝ}
    (hconv : ConvexOn ℝ Set.univ G)
    (hgrad : open scoped Matrix.Norms.Frobenius in HasGradientAt G g W)
    (hg : g ≠ 0) (hα : 0 < α) (hc₁ : 0 ≤ c₁) :
    open scoped Matrix.Norms.Frobenius in
    ¬ (G (W + α • g) ≤ G W - c₁ * α * ‖g‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  intro harm
  have hlt := strictIncrease_of_ascent_step hconv hgrad hg hα
  have hnn : 0 ≤ c₁ * α * ‖g‖ ^ 2 := mul_nonneg (mul_nonneg hc₁ hα.le) (sq_nonneg _)
  linarith

private lemma ascent_iterates_diverge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℝ} {G : H → ℝ} {g : H → H} {W : ℕ → H}
    (hsmooth : TauCeti.HasLipschitzGrad L G g)
    (hsupp : ∀ x y : H, G x + ⟪g x, y - x⟫ ≤ G y)
    (hg0 : g 0 ≠ 0) (hW0 : W 0 = 0) (hstep : ∀ k : ℕ, W (k + 1) = W k + g (W k)) :
    (∀ k : ℕ, G (W k) < G (W (k + 1))) ∧
      (∀ k : ℕ, ¬ IsMinOn G Set.univ (W k)) ∧
      Tendsto (fun k ↦ ‖W k‖) atTop atTop ∧
      (∀ W_star : H, ¬ MapClusterPt W_star atTop W) := by
  have hinc_step : ∀ x : H, g x ≠ 0 → G x < G (x + g x) := fun x hx ↦ by
    have hs := hsupp x (x + g x)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hs
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]
  have hind : ∀ k : ℕ, G (W 0) ≤ G (W k) ∧ g (W k) ≠ 0 ∧ G (W k) < G (W (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have hgW0 : g (W 0) ≠ 0 := by rwa [hW0]
      exact ⟨le_rfl, hgW0, hstep 0 ▸ hinc_step (W 0) hgW0⟩
    | succ k ih =>
      have hlt_succ : G (W 0) < G (W (k + 1)) := ih.1.trans_lt ih.2.2
      have hg_succ : g (W (k + 1)) ≠ 0 := fun hz ↦ by
        have hs := hsupp (W (k + 1)) (W 0)
        rw [hz, inner_zero_left, add_zero] at hs
        linarith
      exact ⟨hlt_succ.le, hg_succ, hstep (k + 1) ▸ hinc_step (W (k + 1)) hg_succ⟩
  have hstrict : ∀ k : ℕ, G (W k) < G (W (k + 1)) := fun k ↦ (hind k).2.2
  have hmono : StrictMono (fun k ↦ G (W k)) := strictMono_nat_of_lt_succ hstrict
  have hnot_min : ∀ k : ℕ, ¬ IsMinOn G Set.univ (W k) := fun k hmin ↦
    (hind k).2.1 (hsmooth.grad_eq_zero_of_isMin hmin)
  let δ : ℝ := G (W 1) - G (W 0)
  have hδ_pos : 0 < δ := sub_pos.mpr (hstrict 0)
  have hnorm_growth : ∀ m : ℕ, 2 * (m : ℝ) * δ ≤ ‖W (m + 1)‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hG_ge : G (W 1) ≤ G (W (m + 1)) := hmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
      have hs := hsupp (W (m + 1)) 0
      rw [zero_sub, inner_neg_right, ← hW0] at hs
      have hinner_ge : δ ≤ ⟪W (m + 1), g (W (m + 1))⟫ := by
        rw [real_inner_comm]
        dsimp [δ]
        linarith
      have hsq_exp : ‖W (m + 2)‖ ^ 2 =
          ‖W (m + 1)‖ ^ 2 + 2 * ⟪W (m + 1), g (W (m + 1))⟫ + ‖g (W (m + 1))‖ ^ 2 := by
        rw [hstep (m + 1), norm_add_sq_real]
      have hg_sq : 0 ≤ ‖g (W (m + 1))‖ ^ 2 := sq_nonneg _
      push_cast
      linarith
  have htend_norm : Tendsto (fun k ↦ ‖W k‖) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    let B₀ : ℝ := max B 0
    obtain ⟨N, hN⟩ := exists_nat_gt (B₀ ^ 2 / (2 * δ))
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hmN : N ≤ m := by omega
    have hsq_ge : B₀ ^ 2 ≤ ‖W (m + 1)‖ ^ 2 := by
      have h1 : B₀ ^ 2 < 2 * (N : ℝ) * δ := by
        have := (div_lt_iff₀ (mul_pos two_pos hδ_pos)).mp hN
        linarith
      have h2 : 2 * (N : ℝ) * δ ≤ 2 * (m : ℝ) * δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmN) two_pos.le) hδ_pos.le
      linarith [hnorm_growth m]
    have hB₀_le : B₀ ≤ ‖W (m + 1)‖ := by
      nlinarith [norm_nonneg (W (m + 1)), le_max_right B 0]
    exact (le_max_left B 0).trans hB₀_le
  have hno_cluster : ∀ W_star : H, ¬ MapClusterPt W_star atTop W := by
    intro W_star hacc
    have h1 : Tendsto (fun x : H ↦ ‖x‖) (𝓝 W_star ⊓ Filter.map W atTop) (𝓝 ‖W_star‖) :=
      continuous_norm.continuousAt.tendsto.mono_left inf_le_left
    have h2 : Tendsto (fun x : H ↦ ‖x‖) (𝓝 W_star ⊓ Filter.map W atTop) atTop :=
      ((Filter.tendsto_map'_iff (f := fun x : H ↦ ‖x‖) (g := W)).mpr htend_norm).mono_left
        inf_le_right
    have hev1 := h1.eventually (gt_mem_nhds (by linarith : ‖W_star‖ < ‖W_star‖ + 1))
    have hev2 := h2.eventually (Filter.eventually_gt_atTop (‖W_star‖ + 1))
    have hbot : ∀ᶠ _ : H in 𝓝 W_star ⊓ Filter.map W atTop, False :=
      (hev1.and hev2).mono fun _ ⟨hx1, hx2⟩ ↦ by linarith
    exact hacc.ne (Filter.eventually_false_iff_eq_bot.mp hbot)
  exact ⟨hstrict, hnot_min, htend_norm, hno_cluster⟩

/-- Concrete `2 × 2` counterexample to the literal `+` sign in `W (k + 1) = W k + α k • ∇G(W k)`:
on `X = 1`, one-hot `Y = 1`, `lam = 1`, initialized at `W 0 = 0` with `α k = 1`, the objective
`mlrObjective X Y 1 (W k)` is strictly increasing at every step, no iterate is a global minimizer,
`‖W k‖_F → +∞`, and the iterate sequence has no accumulation points. -/
theorem erratum_gdl_plus_sign_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ Nat.rec 0 (fun _ M ↦ M + (1 : ℝ) • mlrObjectiveGrad X Y 1 M) k
    open scoped Matrix.Norms.Frobenius in
    (∀ i : Fin 2, IsOneHot (Y i)) ∧
      W 0 = 0 ∧
      (∀ k : ℕ, W (k + 1) = W k + (1 : ℝ) • mlrObjectiveGrad X Y 1 (W k)) ∧
      (∀ k : ℕ, mlrObjective X Y 1 (W k) < mlrObjective X Y 1 (W (k + 1))) ∧
      (∀ k : ℕ, ¬ IsMinOn (mlrObjective X Y 1) Set.univ (W k)) ∧
      Tendsto (fun k ↦ ‖W k‖) atTop atTop ∧
      (∀ W_star : Matrix (Fin 2) (Fin 2) ℝ, ¬ MapClusterPt W_star atTop W) := by
  intro X Y W
  open scoped Matrix.Norms.Frobenius in
  have hY_oh : ∀ i : Fin 2, IsOneHot (Y i) := fun i ↦ by
    refine ⟨i, funext fun j ↦ ?_⟩
    simp [Y, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hconv : ConvexOn ℝ Set.univ (mlrObjective X Y 1) := convexOn_mlrObjective X Y zero_le_one
  have hsupp : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      mlrObjective X Y 1 A + ⟪mlrObjectiveGrad X Y 1 A, B - A⟫ ≤ mlrObjective X Y 1 B :=
    fun A B ↦ matrix_supporting_hyperplane hconv (hasGradientAt_mlrObjective X Y 1 A) B
  have hg0_ne : mlrObjectiveGrad X Y 1 0 ≠ 0 := by
    intro h0
    have hentry := congrFun (congrFun h0 0) 0
    rw [mlrObjectiveGrad_def, coupledRegMulTransposeGrad_zero, smul_zero, add_zero,
      mlrLossGrad_apply] at hentry
    have hp00 : mlrProb (X 0) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 = (2 : ℝ)⁻¹ := by
      have hsm := Finset.softmax_const (s := (Finset.univ : Finset (Fin 2)))
        Finset.univ_nonempty 0 (0 : Fin 2)
      rw [Finset.card_univ, Fintype.card_fin] at hsm
      simpa [mlrProb_apply] using hsm
    rw [Fin.sum_univ_two, Fintype.card_fin, hp00] at hentry
    simp only [X, Y, Matrix.one_apply, Fin.isValue, ↓reduceIte, mul_one,
      Matrix.zero_apply] at hentry
    norm_num at hentry
  have hstep1 : ∀ k : ℕ, W (k + 1) = W k + mlrObjectiveGrad X Y 1 (W k) := fun k ↦ by
    change W k + (1 : ℝ) • mlrObjectiveGrad X Y 1 (W k) = W k + mlrObjectiveGrad X Y 1 (W k)
    rw [one_smul]
  obtain ⟨hstrict, hnot_min, htend_norm, hno_cluster⟩ :=
    ascent_iterates_diverge (hasLipschitzGrad_mlrObjective X Y zero_le_one) hsupp hg0_ne rfl hstep1
  exact ⟨hY_oh, rfl, fun _ ↦ rfl, hstrict, hnot_min, htend_norm, hno_cluster⟩

end AscentSignCounterexample

/-! ### 4. Repaired Wolfe–Powell Gradient Descent & Unconditional Global Convergence -/

section WolfeConvergence

/-- Predicate characterizing a weak Wolfe–Powell gradient-descent sequence
`W (k + 1) = W k - α k • gradient G (W k)` on a real Hilbert space `H` with line-search parameters
`0 < c₁ < c₂ < 1` (halting with `α k = 0` whenever `gradient G (W k) = 0`). -/
def IsWolfeGDIterates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H → ℝ) (c₁ c₂ : ℝ) (W : ℕ → H) (α : ℕ → ℝ) : Prop :=
  0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
    (∀ k, W (k + 1) = W k - α k • gradient G (W k)) ∧
    (∀ k, gradient G (W k) ≠ 0 →
      Optimization.SatisfiesWeakWolfe (fun t ↦ G (W k - t • gradient G (W k))) c₁ c₂ (α k)) ∧
    (∀ k, gradient G (W k) = 0 → α k = 0)

/-- Definitional expansion of `IsWolfeGDIterates`. -/
theorem isWolfeGDIterates_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H → ℝ) (c₁ c₂ : ℝ) (W : ℕ → H) (α : ℕ → ℝ) :
    IsWolfeGDIterates G c₁ c₂ W α =
      (0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
        (∀ k, W (k + 1) = W k - α k • gradient G (W k)) ∧
        (∀ k, gradient G (W k) ≠ 0 →
          Optimization.SatisfiesWeakWolfe (fun t ↦ G (W k - t • gradient G (W k))) c₁ c₂ (α k)) ∧
        (∀ k, gradient G (W k) = 0 → α k = 0)) := rfl

/-- Unfolding equivalence for `IsWolfeGDIterates`. -/
@[simp, grind =]
theorem isWolfeGDIterates_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G : H → ℝ} {c₁ c₂ : ℝ} {W : ℕ → H} {α : ℕ → ℝ} :
    IsWolfeGDIterates G c₁ c₂ W α ↔
      0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
        (∀ k, W (k + 1) = W k - α k • gradient G (W k)) ∧
        (∀ k, gradient G (W k) ≠ 0 →
          Optimization.SatisfiesWeakWolfe (fun t ↦ G (W k - t • gradient G (W k))) c₁ c₂ (α k)) ∧
        (∀ k, gradient G (W k) = 0 → α k = 0) := Iff.rfl

/-- Strong Wolfe–Powell counterpart of `IsWolfeGDIterates`, imposing
`Optimization.SatisfiesStrongWolfe` along each nonstationary steepest-descent ray. -/
def IsStrongWolfeGDIterates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H → ℝ) (c₁ c₂ : ℝ) (W : ℕ → H) (α : ℕ → ℝ) : Prop :=
  0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
    (∀ k, W (k + 1) = W k - α k • gradient G (W k)) ∧
    (∀ k, gradient G (W k) ≠ 0 →
      Optimization.SatisfiesStrongWolfe (fun t ↦ G (W k - t • gradient G (W k))) c₁ c₂ (α k)) ∧
    (∀ k, gradient G (W k) = 0 → α k = 0)

/-- Definitional expansion of `IsStrongWolfeGDIterates`. -/
theorem isStrongWolfeGDIterates_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H → ℝ) (c₁ c₂ : ℝ) (W : ℕ → H) (α : ℕ → ℝ) :
    IsStrongWolfeGDIterates G c₁ c₂ W α =
      (0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
        (∀ k, W (k + 1) = W k - α k • gradient G (W k)) ∧
        (∀ k, gradient G (W k) ≠ 0 →
          Optimization.SatisfiesStrongWolfe
            (fun t ↦ G (W k - t • gradient G (W k))) c₁ c₂ (α k)) ∧
        (∀ k, gradient G (W k) = 0 → α k = 0)) := rfl

/-- Unfolding equivalence for `IsStrongWolfeGDIterates`. -/
@[simp, grind =]
theorem isStrongWolfeGDIterates_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G : H → ℝ} {c₁ c₂ : ℝ} {W : ℕ → H} {α : ℕ → ℝ} :
    IsStrongWolfeGDIterates G c₁ c₂ W α ↔
      0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
        (∀ k, W (k + 1) = W k - α k • gradient G (W k)) ∧
        (∀ k, gradient G (W k) ≠ 0 →
          Optimization.SatisfiesStrongWolfe
            (fun t ↦ G (W k - t • gradient G (W k))) c₁ c₂ (α k)) ∧
        (∀ k, gradient G (W k) = 0 → α k = 0) := Iff.rfl

private lemma deriv_steepest_ray_zero_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → ℝ} {x : H}
    (hdiff : DifferentiableAt ℝ G x) :
    deriv (fun t : ℝ ↦ G (x - t • gradient G x)) 0 = -‖gradient G x‖ ^ 2 := by
  have heq : (fun t : ℝ ↦ G (x - t • gradient G x)) =
      fun t : ℝ ↦ G (x + t • (-gradient G x)) := by
    ext t; rw [smul_neg, ← sub_eq_add_neg]
  rw [heq]
  have hd := Optimization.hasDerivAt_line_eq_inner_gradient
    (x := x) (d := -gradient G x) (t := 0) (by simpa using hdiff)
  rw [zero_smul, add_zero, inner_neg_right, real_inner_self_eq_norm_sq] at hd
  exact hd.deriv

/-- Every strong Wolfe–Powell gradient-descent sequence on a differentiable objective `G` also
satisfies the weak Wolfe–Powell conditions `IsWolfeGDIterates`. -/
theorem IsStrongWolfeGDIterates.isWolfeGDIterates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → ℝ} {c₁ c₂ : ℝ} {W : ℕ → H} {α : ℕ → ℝ}
    (hsw : IsStrongWolfeGDIterates G c₁ c₂ W α) (hdiff : Differentiable ℝ G) :
    IsWolfeGDIterates G c₁ c₂ W α := by
  rcases hsw with ⟨hc₁, hc₁₂, hc₂, hstep, hwolfe, hzero⟩
  refine ⟨hc₁, hc₁₂, hc₂, hstep, fun k hne ↦ ?_, hzero⟩
  refine (hwolfe k hne).satisfiesWeakWolfe ?_
  rw [deriv_steepest_ray_zero_eq (hdiff (W k))]
  linarith [sq_nonneg ‖gradient G (W k)‖]

private lemma antitone_of_isWolfeGDIterates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → ℝ} {c₁ c₂ : ℝ} {W : ℕ → H} {α : ℕ → ℝ}
    (hw : IsWolfeGDIterates G c₁ c₂ W α) (hdiff : Differentiable ℝ G) :
    Antitone (fun k ↦ G (W k)) := by
  rcases hw with ⟨hc₁, _, _, hstep, hwolfe, hzero⟩
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hg0 : gradient G (W k) = 0
  · rw [hstep k, hzero k hg0, zero_smul, sub_zero]
  · have harm := (hwolfe k hg0).satisfiesArmijo
    have hd0 : deriv (fun t : ℝ ↦ G (W k - t • gradient G (W k))) 0 ≤ 0 := by
      rw [deriv_steepest_ray_zero_eq (hdiff (W k))]
      linarith [sq_nonneg ‖gradient G (W k)‖]
    have hle := harm.le_zero hc₁.le hd0
    simpa [← hstep k] using hle

private lemma exists_wolfeGDIterates_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → ℝ} {g : H → H} {c₁ c₂ : ℝ}
    (hgrad : ∀ x : H, HasGradientAt G (g x) x) (hnn : ∀ x : H, 0 ≤ G x)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (W₀ : H) :
    ∃ (W : ℕ → H) (α : ℕ → ℝ), W 0 = W₀ ∧ IsWolfeGDIterates G c₁ c₂ W α := by
  classical
  have hdiff : Differentiable ℝ G := fun x ↦ (hgrad x).differentiableAt
  have hex_step : ∀ x : H, gradient G x ≠ 0 →
      ∃ α > 0, Optimization.SatisfiesStrongWolfe
        (fun t : ℝ ↦ G (x - t • gradient G x)) c₁ c₂ α := by
    intro x hne
    have hbdd : BddBelow ((fun t : ℝ ↦ G (x + t • (-gradient G x))) '' Set.Ici 0) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact hnn _⟩
    have hdesc : fderiv ℝ G x (-gradient G x) < 0 := by
      have hg := (hdiff x).hasGradientAt.hasFDerivAt
      rw [hg.fderiv, InnerProductSpace.toDual_apply_apply, inner_neg_right,
        real_inner_self_eq_norm_sq]
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]
    obtain ⟨α, hα_pos, hsw⟩ := Optimization.exists_satisfiesStrongWolfe_line_of_bddBelow
      hdiff hbdd hdesc hc₁ (hc₁₂.trans hc₂) hc₁₂.le
    have hfn : (fun t : ℝ ↦ G (x + t • (-gradient G x))) =
        fun t : ℝ ↦ G (x - t • gradient G x) := by
      ext t; rw [smul_neg, ← sub_eq_add_neg]
    exact ⟨α, hα_pos, hfn ▸ hsw⟩
  let stepAlpha : H → ℝ :=
    fun x ↦ if h : gradient G x = 0 then 0 else Classical.choose (hex_step x h)
  let W : ℕ → H := fun k ↦ Nat.rec W₀ (fun _ x ↦ x - stepAlpha x • gradient G x) k
  let α : ℕ → ℝ := fun k ↦ stepAlpha (W k)
  have hsw : IsStrongWolfeGDIterates G c₁ c₂ W α := by
    refine ⟨hc₁, hc₁₂, hc₂, fun _ ↦ rfl, fun k hne ↦ ?_, fun k hz ↦ ?_⟩
    · dsimp [α, stepAlpha]
      split_ifs with h0
      · exact False.elim (hne h0)
      · exact (Classical.choose_spec (hex_step (W k) h0)).2
    · dsimp [α, stepAlpha]
      split_ifs
      rfl
  exact ⟨W, α, rfl, hsw.isWolfeGDIterates hdiff⟩

private lemma wolfe_convergence_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L₀ c₁ c₂ : ℝ} {G : H → ℝ} {g : H → H}
    {W : ℕ → H} {α : ℕ → ℝ}
    (hgrad : ∀ x : H, HasGradientAt G (g x) x)
    (hsmooth : TauCeti.HasLipschitzGrad L₀ G g)
    (hsupp : ∀ x y : H, G x + ⟪g x, y - x⟫ ≤ G y)
    (hnn : ∀ x : H, 0 ≤ G x)
    (hwolfe : IsWolfeGDIterates G c₁ c₂ W α) :
    Tendsto (fun k ↦ ‖g (W k)‖) atTop (𝓝 0) ∧
      ((∃ k, g (W k) = 0) ∨ Tendsto (fun k ↦ ‖g (W k)‖) atTop (𝓝 0)) ∧
      (∀ W_star : H, MapClusterPt W_star atTop W → IsMinOn G Set.univ W_star) := by
  have hgrad_eq : ∀ x : H, gradient G x = g x := fun x ↦ (hgrad x).gradient
  have hdiff : Differentiable ℝ G := fun x ↦ (hgrad x).differentiableAt
  rcases hwolfe with ⟨hc₁, _, hc₂, hstep, hww, hzero⟩
  have htend_norm : Tendsto (fun k ↦ ‖g (W k)‖) atTop (𝓝 0) := by
    by_cases hstat : ∃ k, g (W k) = 0
    · obtain ⟨k₀, hk₀⟩ := hstat
      have hconst : ∀ m : ℕ, W (k₀ + m) = W k₀ := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          have hg_m : gradient G (W (k₀ + m)) = 0 := by rw [ihm, hgrad_eq, hk₀]
          rw [← Nat.add_assoc, hstep (k₀ + m), hzero (k₀ + m) hg_m, zero_smul, sub_zero, ihm]
      have hev : (fun k ↦ ‖g (W k)‖) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
        have hwk : W k = W k₀ := by
          simpa only [Nat.add_sub_of_le hk] using hconst (k - k₀)
        simp [hwk, hk₀]
      exact tendsto_const_nhds.congr' hev.symm
    · push Not at hstat
      let d : ℕ → H := fun k ↦ -gradient G (W k)
      let L : ℝ := max L₀ 1
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
      have hstep_d : ∀ k, W (k + 1) = W k + α k • d k := fun k ↦ by
        simp only [d, smul_neg, ← sub_eq_add_neg, hstep k]
      have hww_k : ∀ k, 0 < α k ∧
          G (W (k + 1)) ≤ G (W k) + c₁ * α k * ⟪gradient G (W k), d k⟫ ∧
          c₂ * ⟪gradient G (W k), d k⟫ ≤ ⟪gradient G (W (k + 1)), d k⟫ := fun k ↦ by
        have hne : gradient G (W k) ≠ 0 := by rw [hgrad_eq]; exact hstat k
        have hw := hww k hne
        have hfn : (fun t : ℝ ↦ G (W k - t • gradient G (W k))) =
            fun t : ℝ ↦ G (W k + t • d k) := by
          ext t; simp [d, smul_neg, ← sub_eq_add_neg]
        rw [hfn, Optimization.satisfiesWeakWolfe_line_iff (hdiff (W k))
          (hdiff (W k + α k • d k)), ← hstep_d k] at hw
        exact hw
      have hdesc : ∀ k, ⟪gradient G (W k), d k⟫ < 0 := fun k ↦ by
        simp only [d, inner_neg_right, real_inner_self_eq_norm_sq, hgrad_eq]
        linarith [sq_pos_of_pos (norm_pos_iff.mpr (hstat k))]
      have hlip : ∀ k, ‖gradient G (W (k + 1)) - gradient G (W k)‖ ≤
          L * ‖W (k + 1) - W k‖ := fun k ↦ by
        rw [hgrad_eq, hgrad_eq]
        exact (hsmooth.lipschitz (W (k + 1)) (W k)).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₀ 1) (norm_nonneg _))
      have hbdd : BddBelow (G '' Set.range W) :=
        ⟨0, by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact hnn (W k)⟩
      have hzout := Optimization.tendsto_sq_div_norm_sq_zero_of_weakWolfe hc₁ hc₂ hL_pos
        hstep_d (fun k ↦ (hww_k k).1) hdesc (fun k ↦ (hww_k k).2.1) (fun k ↦ (hww_k k).2.2)
        hlip hbdd
      have hsq_eq : (fun k ↦ ⟪gradient G (W k), d k⟫ ^ 2 / ‖d k‖ ^ 2) =
          fun k ↦ ‖g (W k)‖ ^ 2 := by
        ext k
        simp only [d, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, hgrad_eq]
        have hnz : ‖g (W k)‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (hstat k))).ne'
        field_simp [hnz]
      rw [hsq_eq] at hzout
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hzout
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (g (W k)))
  refine ⟨htend_norm, Or.inr htend_norm, fun W_star hacc ↦ ?_⟩
  have hcont_norm : Continuous (fun x : H ↦ ‖g x‖) := hsmooth.continuous_grad.norm
  have h1 : Tendsto (fun x : H ↦ ‖g x‖)
      (𝓝 W_star ⊓ Filter.map W atTop) (𝓝 ‖g W_star‖) :=
    hcont_norm.continuousAt.tendsto.mono_left inf_le_left
  have h2 : Tendsto (fun x : H ↦ ‖g x‖)
      (𝓝 W_star ⊓ Filter.map W atTop) (𝓝 0) :=
    ((Filter.tendsto_map'_iff (f := fun x : H ↦ ‖g x‖) (g := W)).mpr htend_norm).mono_left
      inf_le_right
  have hg_star : g W_star = 0 := norm_eq_zero.mp (@tendsto_nhds_unique _ _ _ _ _
    (𝓝 W_star ⊓ Filter.map W atTop) _ _ hacc h1 h2)
  intro x _
  change G W_star ≤ G x
  have hs := hsupp W_star x
  simpa only [hg_star, inner_zero_left, add_zero] using hs

/-- Unconditional existence of weak (and strong) Wolfe–Powell gradient-descent iterates for
`mlrObjective X Y lam` from any initialization `W₀ : Matrix c m ℝ`, whenever `c` is nonempty,
each label row `Y i` lies in the probability simplex, `0 ≤ lam`, and `0 < c₁ < c₂ < 1`. -/
theorem exists_wolfeGDIterates_mlrObjective {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] [Nonempty c]
    (X : Matrix n m ℝ) {Y : Matrix n c ℝ}
    (hY : ∀ i : n, Finset.univ.IsSimplexWeightOn (Y i))
    {lam c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (W₀ : Matrix c m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ∃ (W : ℕ → Matrix c m ℝ) (α : ℕ → ℝ),
      W 0 = W₀ ∧ IsWolfeGDIterates (mlrObjective X Y lam) c₁ c₂ W α := by
  open scoped Matrix.Norms.Frobenius in
  exact exists_wolfeGDIterates_of_nonneg (hasGradientAt_mlrObjective X Y lam)
    (mlrObjective_nonneg X hY hlam) hc₁ hc₁₂ hc₂ W₀

/-- Unconditional global convergence of Wolfe–Powell gradient descent on the coupled-norm
regularized MLR objective `mlrObjective X Y lam` (with zero singular-value hypothesis on
`X * Wᵀ`): for every sequence `(W, α)` satisfying `IsWolfeGDIterates (mlrObjective X Y lam) c₁ c₂
W α`,
1. `‖mlrObjectiveGrad X Y lam (W k)‖_F → 0` as `k → ∞` (hence either `mlrObjectiveGrad X Y lam
   (W k) = 0` at some finite `k` or `‖mlrObjectiveGrad X Y lam (W k)‖_F → 0`), and
2. every accumulation point `W_star` (`MapClusterPt W_star atTop W`) is a global minimizer of
   `mlrObjective X Y lam` on `Matrix c m ℝ`. -/
theorem mlrObjective_wolfe_convergence {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) {Y : Matrix n c ℝ}
    (hY : ∀ i : n, Finset.univ.IsSimplexWeightOn (Y i)) {lam c₁ c₂ : ℝ} (hlam : 0 ≤ lam)
    {W : ℕ → Matrix c m ℝ} {α : ℕ → ℝ}
    (hwolfe : open scoped Matrix.Norms.Frobenius in
      IsWolfeGDIterates (mlrObjective X Y lam) c₁ c₂ W α) :
    open scoped Matrix.Norms.Frobenius in
    Tendsto (fun k ↦ ‖mlrObjectiveGrad X Y lam (W k)‖) atTop (𝓝 0) ∧
      ((∃ k, mlrObjectiveGrad X Y lam (W k) = 0) ∨
        Tendsto (fun k ↦ ‖mlrObjectiveGrad X Y lam (W k)‖) atTop (𝓝 0)) ∧
      (∀ W_star : Matrix c m ℝ, MapClusterPt W_star atTop W →
        IsMinOn (mlrObjective X Y lam) Set.univ W_star) := by
  open scoped Matrix.Norms.Frobenius in
  have hconv : ConvexOn ℝ Set.univ (mlrObjective X Y lam) := convexOn_mlrObjective X Y hlam
  exact wolfe_convergence_hilbert (hasGradientAt_mlrObjective X Y lam)
    (hasLipschitzGrad_mlrObjective X Y hlam)
    (fun A B ↦ matrix_supporting_hyperplane hconv (hasGradientAt_mlrObjective X Y lam A) B)
    (mlrObjective_nonneg X hY hlam) hwolfe

/-- Concrete small-sample (`n = 2 < m = 3`, `c = 2`) intended-domain non-vacuity witness: for
`X = ![![2, 0, 0], ![0, 2, 0]]`, one-hot labels `Y = ![![1, 0], ![0, 1]]`, `lam = 1`, `c₁ = 1 / 4`,
`c₂ = 3 / 4`, and initialization `W₀ = 0`, there exist a Wolfe–Powell gradient-descent sequence
`(W, α)` and a cluster point `W_star` such that `W 0 = 0`, `IsWolfeGDIterates` holds,
`MapClusterPt W_star atTop W`, and `W_star` is a global minimizer of `mlrObjective X Y 1`. -/
theorem exists_smallSample_mlr_wolfe_clusterPt_minimizer :
    let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![0, 2, 0]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    open scoped Matrix.Norms.Frobenius in
    Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
      (∀ i : Fin 2, IsOneHot (Y i)) ∧
      ∃ (W : ℕ → Matrix (Fin 2) (Fin 3) ℝ) (α : ℕ → ℝ) (W_star : Matrix (Fin 2) (Fin 3) ℝ),
        W 0 = 0 ∧
        IsWolfeGDIterates (mlrObjective X Y 1) (1 / 4) (3 / 4) W α ∧
        MapClusterPt W_star atTop W ∧
        IsMinOn (mlrObjective X Y 1) Set.univ W_star := by
  intro X Y
  open scoped Matrix.Norms.Frobenius in
  have hcard : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
  have hY_oh : ∀ i : Fin 2, IsOneHot (Y i) := fun i ↦ by
    fin_cases i
    · refine ⟨0, funext fun j ↦ ?_⟩; fin_cases j <;> simp [Y]
    · refine ⟨1, funext fun j ↦ ?_⟩; fin_cases j <;> simp [Y]
  have hY_simp : ∀ i : Fin 2, Finset.univ.IsSimplexWeightOn (Y i) :=
    fun i ↦ (hY_oh i).isSimplexWeightOn
  obtain ⟨W, α, hW0, hwolfe⟩ := exists_wolfeGDIterates_mlrObjective X hY_simp
    (lam := 1) (c₁ := 1 / 4) (c₂ := 3 / 4) zero_le_one (by norm_num) (by norm_num) (by norm_num) 0
  have hX_col2 : ∀ r : Fin 2, X r 2 = 0 := fun r ↦ by fin_cases r <;> rfl
  have hgrad_col2 : ∀ (M : Matrix (Fin 2) (Fin 3) ℝ) (i : Fin 2),
      mlrObjectiveGrad X Y 1 M i 2 = 0 := fun M i ↦ by
    have hloss2 : mlrLossGrad X Y M i 2 = 0 := by
      rw [mlrLossGrad_apply]
      simp [hX_col2]
    have hreg2 : coupledRegMulTransposeGrad X M i 2 = 0 := by
      let E : Matrix (Fin 2) (Fin 3) ℝ := Matrix.single i 2 1
      let R : Matrix (Fin 2) (Fin 3) ℝ → ℝ := coupledReg X (fun N ↦ X * Nᵀ)
      have hXE : X * Eᵀ = 0 := by
        ext r k
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        simp [E, Matrix.single, hX_col2 r]
      have hconst_ray : ∀ t : ℝ, R (M + t • E) = R M := fun t ↦ by
        simp only [R, coupledReg_def]
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.mul_smul,
          hXE, smul_zero, add_zero]
      have hfd0 : HasFDerivAt R
          (LinearMap.toContinuousLinearMap
            (Matrix.frobeniusBilin (Fin 2) (Fin 3) (coupledRegMulTransposeGrad X M)))
          (M + (0 : ℝ) • E) := by
        simpa only [zero_smul, add_zero] using
          (frobeniusBilin_hasFDerivAt_iff_hasGradientAt R _ M).mpr
            (hasGradientAt_coupledReg_mulTranspose X M)
      have hline : HasDerivAt (fun t : ℝ ↦ M + t • E) E 0 := by
        have hm : HasDerivAt (fun t : ℝ ↦ t • E) ((1 : ℝ) • E) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const E
        rw [one_smul] at hm
        exact hm.const_add M
      have hcomp := hfd0.comp_hasDerivAt 0 hline
      have htend1 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0)
          (𝓝 ((LinearMap.toContinuousLinearMap
            (Matrix.frobeniusBilin (Fin 2) (Fin 3) (coupledRegMulTransposeGrad X M))) E)) :=
        hcomp.tendsto_slope_zero_right.congr fun t ↦ by simp [Function.comp_apply, hconst_ray]
      have hin0 : Matrix.frobeniusBilin (Fin 2) (Fin 3) (coupledRegMulTransposeGrad X M) E = 0 :=
        tendsto_nhds_unique htend1 tendsto_const_nhds
      rw [Matrix.frobeniusBilin_apply] at hin0
      have hentry : (∑ a : Fin 2, ∑ b : Fin 3,
          coupledRegMulTransposeGrad X M a b * E a b) =
          coupledRegMulTransposeGrad X M i 2 := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single (2 : Fin 3)]
          · simp [E, Matrix.single]
          · intro b _ hb; simp [E, Matrix.single, hb.symm]
          · exact fun h ↦ False.elim (h (Finset.mem_univ _))
        · intro a _ ha
          exact Finset.sum_eq_zero fun b _ ↦ by simp [E, Matrix.single, ha.symm]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      exact hentry ▸ hin0
    simp [mlrObjectiveGrad_def, hloss2, hreg2]
  have hW_col2 : ∀ (k : ℕ) (i : Fin 2), W k i 2 = 0 := by
    intro k
    induction k with
    | zero => intro i; rw [hW0]; rfl
    | succ k ih =>
      intro i
      have hstep_k : W (k + 1) =
          W k - hilbertSMul (α k) (gradient (mlrObjective X Y 1) (W k)) := hwolfe.2.2.2.1 k
      rw [gradient_mlrObjective_eq, hilbertSMul_matrix_eq] at hstep_k
      rw [hstep_k, Matrix.sub_apply, Matrix.smul_apply, ih i, hgrad_col2 (W k) i, smul_zero,
        sub_zero]
  have hanti : Antitone (fun k ↦ mlrObjective X Y 1 (W k)) :=
    antitone_of_isWolfeGDIterates hwolfe fun M ↦
      (hasGradientAt_mlrObjective X Y 1 M).differentiableAt
  let B : ℝ := mlrObjective X Y 1 0
  have hB_nn : 0 ≤ B := mlrObjective_nonneg X hY_simp zero_le_one 0
  have hentry_bd : ∀ (k : ℕ) (i : Fin 2) (j : Fin 3), |W k i j| ≤ B := fun k i j ↦ by
    have hGk : mlrObjective X Y 1 (W k) ≤ B := by
      simpa only [hW0, B] using hanti (Nat.zero_le k)
    have hreg_le : concatNuclearFun X (X * (W k)ᵀ) ≤ B := by
      linarith [mlrLoss_nonneg X hY_simp (W k), mlrObjective_eq_add X Y 1 (W k)]
    have hfrob_le : ‖Matrix.fromCols X (X * (W k)ᵀ)‖ ≤ B :=
      (Matrix.frobenius_norm_le_nuclearNorm _).trans hreg_le
    have hdiag : ∀ (r : Fin 2) (cIdx : Fin 3),
        (X * (W k)ᵀ) r i = 2 * W k i cIdx → |W k i cIdx| ≤ B := fun r cIdx hrc ↦ by
      have hle := (Matrix.norm_apply_le_frobenius_norm
        (Matrix.fromCols X (X * (W k)ᵀ)) r (Sum.inr i)).trans hfrob_le
      rw [Matrix.fromCols_apply_inr, Real.norm_eq_abs, hrc, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
      linarith [abs_nonneg (W k i cIdx)]
    fin_cases j
    · exact hdiag 0 0 (by rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [X])
    · exact hdiag 1 1 (by rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [X])
    · change |W k i 2| ≤ B; rw [hW_col2 k i, abs_zero]; exact hB_nn
  have hW_ball : ∀ k : ℕ, W k ∈ Metric.closedBall (0 : Matrix (Fin 2) (Fin 3) ℝ) (3 * B) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    have hterm : ∀ (i : Fin 2) (j : Fin 3), W k i j * W k i j ≤ B ^ 2 := fun i j ↦ by
      have habs := hentry_bd k i j
      have hsq : W k i j * W k i j = |W k i j| ^ 2 := by rw [sq_abs]; ring
      rw [hsq]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum6 : (∑ i : Fin 2, ∑ j : Fin 3, W k i j * W k i j) ≤ 6 * B ^ 2 := by
      calc (∑ i : Fin 2, ∑ j : Fin 3, W k i j * W k i j)
          ≤ ∑ _i : Fin 2, ∑ _j : Fin 3, B ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = 6 * B ^ 2 := by simp; ring
    nlinarith [sq_nonneg B]
  obtain ⟨W_star, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin 2) (Fin 3) ℝ) (3 * B)).tendsto_subseq hW_ball
  have hacc : MapClusterPt W_star atTop W :=
    Filter.neBot_of_le (le_inf hφ_lim (Filter.tendsto_map.comp hφ_mono.tendsto_atTop))
  have hmin := (mlrObjective_wolfe_convergence X hY_simp zero_le_one hwolfe).2.2 W_star hacc
  exact ⟨hcard, hY_oh, W, α, W_star, hW0, hwolfe, hacc, hmin⟩

end WolfeConvergence

end Papers.arxiv_2302_11780
