module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Vito Difonzo, Luciano Lopez, Sabrina
   Francesca Pellegrino, "Physics Informed Neural Networks for an Inverse Problem in Peridynamic
   Models", arXiv:2312.11316, https://arxiv.org/abs/2312.11316. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2312_11316.PeridynamicModel
public import Papers.arxiv_2312_11316.RbfNetwork

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss Functionals, Kernel Regularization, and Quadratic Learning Rate Scheduler

This module formalizes the physics-informed inverse loss functionals, architectural kernel
symmetry vanishing, global optimality of exact symmetric peridynamic wave solutions,
$\ell_1 / \ell_2$ kernel weight regularization, and quadratic epoch learning rate scheduler for the
RBF-iPINN method of Difonzo, Lopez, and Pellegrino (`arXiv:2312.11316`).

## Main declarations

- **Loss weights and peridynamic wave residuals**: `RbfIpinnLossWeights`,
  `RbfIpinnLossWeights.IsNonneg`, `RbfIpinnLossWeights.IsPos`, `peridynamicWaveResidual`,
  `peridynamicWaveResidual_eq_zero_of_solution`.
- **Discrete loss components and composite RBF-iPINN loss**: `pdeLoss`, `dataLossL2`,
  `dataLossSup`, `kernelSymLoss`, `solSymLoss`, `totalIpinnLoss`, together with their
  nonnegativity (`pdeLoss_nonneg`, `dataLossL2_nonneg`, `dataLossSup_nonneg`,
  `kernelSymLoss_nonneg`, `solSymLoss_nonneg`, `totalIpinnLoss_nonneg`) and exact-zero
  characterizations (`pdeLoss_eq_zero_iff`, `dataLossL2_eq_zero_iff`, `dataLossSup_eq_zero_iff`,
  `kernelSymLoss_eq_zero_iff`, `solSymLoss_eq_zero_iff`, `totalIpinnLoss_eq_zero_iff`).
- **Architectural symmetry loss vanishing and global optimality**:
  `kernelSymLoss_evalKernel_zero_bias`, `kernelSymLoss_evalKernel_paired_centers`,
  `kernelSymLoss_paperDefaultRbfIpinn`, `totalIpinnLoss_eq_zero_of_exact`,
  `isMinOn_totalIpinnLoss_of_exact`, and the bridge `dataLossL2_sq_eq_card_mul_dataLoss` to
  `NeuralNetwork.dataLoss`.
- **Kernel $\ell_1 / \ell_2$ weight regularizer**: `affineLayerL1Norm`, `affineLayerL2NormSq`,
  `annChainL1Norm`, `annChainL2NormSq`, `kernelL1L2Reg`, `sec3KernelReg`, `ex3KernelReg`,
  `kernelL1L2Reg_nonneg`, and `kernelL1L2Reg_eq_zero_iff`.
- **Quadratic learning rate scheduler**: `quadLearningRate`, `defaultQuadLearningRate`,
  `ex3QuadLearningRate`, `quadLearningRate_zero`, `quadLearningRate_self`,
  `quadLearningRate_mem_Icc`, `quadLearningRate_pos`, `quadLearningRate_strictAnti`,
  `quadLearningRate_step_diff`, `defaultQuadLearningRate_bounds`,
  `defaultQuadLearningRate_strictAnti`, `ex3QuadLearningRate_bounds`,
  `ex3QuadLearningRate_strictAnti`.

## Source correspondence

Formalized from `peridynamicPinn.tex` (`arXiv:2312.11316v1`):

- Section 2.1, Eq. (2.2), and Section 3.3, Eqs. (3.3), (3.3a), (3.3b), (3.3c), (3.4):
  `RbfIpinnLossWeights`, `peridynamicWaveResidual`, `pdeLoss`, `dataLossL2`, `kernelSymLoss`,
  `solSymLoss`, `totalIpinnLoss`, architectural symmetry loss vanishing, and global optimality
  (`isMinOn_totalIpinnLoss_of_exact`).
- Section 3.2 (`l1_l2` kernel regularizer with weights $l_1 = l_2 = 0.01$):
  `affineLayerL1Norm`, `affineLayerL2NormSq`, `annChainL1Norm`, `annChainL2NormSq`,
  `kernelL1L2Reg`, `sec3KernelReg`.
- Section 3.4, Eq. (3.5): `quadLearningRate`,
  `defaultQuadLearningRate`, `quadLearningRate_zero`, `quadLearningRate_self`,
  `quadLearningRate_mem_Icc`, `quadLearningRate_pos`, `quadLearningRate_strictAnti`,
  `quadLearningRate_step_diff`, `defaultQuadLearningRate_bounds`,
  `defaultQuadLearningRate_strictAnti`.
- Section 4, Example 4.3 (`l1_l2` weights $0.01$ and $0.1$, sup-norm data loss in
  Eq. (3.3b), and Eq. (3.5) scheduler with $\alpha_0 = 10^{-3}$):
  `dataLossSup`, `ex3KernelReg`, `ex3QuadLearningRate`, `ex3QuadLearningRate_bounds`,
  `ex3QuadLearningRate_strictAnti`.

## Formalization notes

None for Sections 3.2–3.4 and Example 4.3 (`peridynamicWaveResidual` uses the sign-repaired wave
equation `IsPeridynamicWaveSolution` from `Papers.arxiv-2312.11316.PeridynamicModel`).
-/

public section

namespace Papers.arxiv_2312_11316

/-! ### Loss Weights, Residuals, and Composite RBF-iPINN Loss -/

section LossWeightsAndResiduals

/-- Nonnegative scalar weights `(w_pde, w_data, w_sym)` combining the PDE residual, data-fitting,
and symmetry loss terms in the composite RBF-iPINN objective. -/
@[ext]
structure RbfIpinnLossWeights where
  /-- Weight multiplying the physics residual loss. -/
  pdeWeight : ℝ
  /-- Weight multiplying the observational data loss. -/
  dataWeight : ℝ
  /-- Weight multiplying the kernel symmetry loss. -/
  symWeight : ℝ

namespace RbfIpinnLossWeights

/-- Predicate asserting that all three composite loss weights are nonnegative. -/
@[expose] def IsNonneg (w : RbfIpinnLossWeights) : Prop :=
  0 ≤ w.pdeWeight ∧ 0 ≤ w.dataWeight ∧ 0 ≤ w.symWeight

lemma isNonneg_def (w : RbfIpinnLossWeights) :
    w.IsNonneg ↔ 0 ≤ w.pdeWeight ∧ 0 ≤ w.dataWeight ∧ 0 ≤ w.symWeight :=
  by rfl

@[simp, grind =]
lemma isNonneg_iff (w : RbfIpinnLossWeights) :
    w.IsNonneg ↔ 0 ≤ w.pdeWeight ∧ 0 ≤ w.dataWeight ∧ 0 ≤ w.symWeight :=
  by rfl

/-- Predicate asserting that all three composite loss weights are strictly positive. -/
@[expose] def IsPos (w : RbfIpinnLossWeights) : Prop :=
  0 < w.pdeWeight ∧ 0 < w.dataWeight ∧ 0 < w.symWeight

lemma isPos_def (w : RbfIpinnLossWeights) :
    w.IsPos ↔ 0 < w.pdeWeight ∧ 0 < w.dataWeight ∧ 0 < w.symWeight :=
  by rfl

@[simp, grind =]
lemma isPos_iff (w : RbfIpinnLossWeights) :
    w.IsPos ↔ 0 < w.pdeWeight ∧ 0 < w.dataWeight ∧ 0 < w.symWeight :=
  by rfl

/-- Strictly positive loss weights are in particular nonnegative. -/
theorem IsPos.isNonneg {w : RbfIpinnLossWeights} (hw : w.IsPos) : w.IsNonneg :=
  ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩

end RbfIpinnLossWeights

/-- Pointwise peridynamic wave equation residual
`∂_{tt} θ(x, t) + peridynamicOp C (θ · t) x = ∂_{tt} θ(x, t) - ∫ y, C |x - y| * (θ y t - θ x t)`.
-/
@[expose] noncomputable def peridynamicWaveResidual (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv 2 (fun τ ↦ θ x τ) t + peridynamicOp C (fun y ↦ θ y t) x

lemma peridynamicWaveResidual_def (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    peridynamicWaveResidual C θ x t =
      iteratedDeriv 2 (fun τ ↦ θ x τ) t + peridynamicOp C (fun y ↦ θ y t) x :=
  rfl

@[simp, grind =]
lemma peridynamicWaveResidual_apply (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    peridynamicWaveResidual C θ x t =
      iteratedDeriv 2 (fun τ ↦ θ x τ) t + peridynamicOp C (fun y ↦ θ y t) x :=
  rfl

/-- Pointwise vanishing of `peridynamicWaveResidual` is equivalent to the wave equation identity
`∂_{tt} θ(x, t) = -peridynamicOp C (θ · t) x`. -/
theorem peridynamicWaveResidual_eq_zero_iff (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    peridynamicWaveResidual C θ x t = 0 ↔
      iteratedDeriv 2 (fun τ ↦ θ x τ) t = -peridynamicOp C (fun y ↦ θ y t) x :=
  add_eq_zero_iff_eq_neg

/-- Any solution `θ` of the peridynamic wave equation `IsPeridynamicWaveSolution C θ` has
identically zero `peridynamicWaveResidual` everywhere. -/
theorem peridynamicWaveResidual_eq_zero_of_solution {C : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}
    (hθ : IsPeridynamicWaveSolution C θ) (x t : ℝ) :
    peridynamicWaveResidual C θ x t = 0 :=
  (peridynamicWaveResidual_eq_zero_iff C θ x t).mpr (hθ.2 x t)

/-- Discrete `ℓ₂` PDE residual loss `√(∑ i, (peridynamicWaveResidual C θ x_i t_i)^2)` on `n`
collocation points. -/
@[expose] noncomputable def pdeLoss {n : ℕ} (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (pts : Fin n → ℝ × ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (peridynamicWaveResidual C θ (pts i).1 (pts i).2) ^ 2)

lemma pdeLoss_def {n : ℕ} (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (pts : Fin n → ℝ × ℝ) :
    pdeLoss C θ pts =
      Real.sqrt (∑ i : Fin n, (peridynamicWaveResidual C θ (pts i).1 (pts i).2) ^ 2) :=
  rfl

/-- Discrete `ℓ₂` observational data-fitting loss `√(∑ i, (θ(x_i, t_i) - θ*(x_i, t_i))^2)` on
`m` sample points. -/
@[expose] noncomputable def dataLossL2 {m : ℕ} (θ θStar : ℝ → ℝ → ℝ) (pts : Fin m → ℝ × ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, (θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2) ^ 2)

lemma dataLossL2_def {m : ℕ} (θ θStar : ℝ → ℝ → ℝ) (pts : Fin m → ℝ × ℝ) :
    dataLossL2 θ θStar pts =
      Real.sqrt (∑ i : Fin m, (θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2) ^ 2) :=
  rfl

/-- Discrete `ℓ_∞` (supremum) observational data-fitting loss
`max_i |θ(x_i, t_i) - θ*(x_i, t_i)|` on a nonempty grid of `m` sample points. -/
@[expose] noncomputable def dataLossSup {m : ℕ} [NeZero m] (θ θStar : ℝ → ℝ → ℝ)
    (pts : Fin m → ℝ × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m ↦ |θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2|)

lemma dataLossSup_def {m : ℕ} [NeZero m] (θ θStar : ℝ → ℝ → ℝ) (pts : Fin m → ℝ × ℝ) :
    dataLossSup θ θStar pts =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ |θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2|) :=
  rfl

/-- Discrete `ℓ₁` spatial kernel symmetry loss `∑ i, |C(x_i) - C(-x_i)|` on `p` spatial
points. -/
@[expose] noncomputable def kernelSymLoss {p : ℕ} (C : ℝ → ℝ) (xPts : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, |C (xPts i) - C (-xPts i)|

lemma kernelSymLoss_def {p : ℕ} (C : ℝ → ℝ) (xPts : Fin p → ℝ) :
    kernelSymLoss C xPts = ∑ i : Fin p, |C (xPts i) - C (-xPts i)| :=
  rfl

/-- Discrete `ℓ₁` spatial reflection symmetry loss `∑ i, |θ(x_i, t_i) - θ(-x_i, t_i)|` for the
displacement field on `q` spacetime points. -/
@[expose] noncomputable def solSymLoss {q : ℕ} (θ : ℝ → ℝ → ℝ) (pts : Fin q → ℝ × ℝ) : ℝ :=
  ∑ i : Fin q, |θ (pts i).1 (pts i).2 - θ (-(pts i).1) (pts i).2|

lemma solSymLoss_def {q : ℕ} (θ : ℝ → ℝ → ℝ) (pts : Fin q → ℝ × ℝ) :
    solSymLoss θ pts = ∑ i : Fin q, |θ (pts i).1 (pts i).2 - θ (-(pts i).1) (pts i).2| :=
  rfl

/-- Composite weighted RBF-iPINN loss functional
`w.pdeWeight * pdeLoss + w.dataWeight * dataLossL2 + w.symWeight * kernelSymLoss`. -/
@[expose] noncomputable def totalIpinnLoss {n m p : ℕ} (w : RbfIpinnLossWeights)
    (C : ℝ → ℝ) (θ θStar : ℝ → ℝ → ℝ)
    (pdePts : Fin n → ℝ × ℝ) (dataPts : Fin m → ℝ × ℝ) (symPts : Fin p → ℝ) : ℝ :=
  w.pdeWeight * pdeLoss C θ pdePts +
    w.dataWeight * dataLossL2 θ θStar dataPts +
    w.symWeight * kernelSymLoss C symPts

lemma totalIpinnLoss_def {n m p : ℕ} (w : RbfIpinnLossWeights)
    (C : ℝ → ℝ) (θ θStar : ℝ → ℝ → ℝ)
    (pdePts : Fin n → ℝ × ℝ) (dataPts : Fin m → ℝ × ℝ) (symPts : Fin p → ℝ) :
    totalIpinnLoss w C θ θStar pdePts dataPts symPts =
      w.pdeWeight * pdeLoss C θ pdePts +
        w.dataWeight * dataLossL2 θ θStar dataPts +
        w.symWeight * kernelSymLoss C symPts :=
  rfl

/-! #### Nonnegativity and Zero-Loss Characterizations -/

/-- `pdeLoss` is always nonnegative. -/
theorem pdeLoss_nonneg {n : ℕ} (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (pts : Fin n → ℝ × ℝ) :
    0 ≤ pdeLoss C θ pts :=
  Real.sqrt_nonneg _

/-- `dataLossL2` is always nonnegative. -/
theorem dataLossL2_nonneg {m : ℕ} (θ θStar : ℝ → ℝ → ℝ) (pts : Fin m → ℝ × ℝ) :
    0 ≤ dataLossL2 θ θStar pts :=
  Real.sqrt_nonneg _

/-- `dataLossSup` is always nonnegative on nonempty grids. -/
theorem dataLossSup_nonneg {m : ℕ} [NeZero m] (θ θStar : ℝ → ℝ → ℝ) (pts : Fin m → ℝ × ℝ) :
    0 ≤ dataLossSup θ θStar pts := by
  obtain ⟨i₀⟩ := Finset.univ_nonempty (α := Fin m)
  rw [dataLossSup_def]
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i : Fin m ↦ |θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2|)
      (Finset.mem_univ i₀))

/-- `kernelSymLoss` is always nonnegative. -/
theorem kernelSymLoss_nonneg {p : ℕ} (C : ℝ → ℝ) (xPts : Fin p → ℝ) :
    0 ≤ kernelSymLoss C xPts :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `solSymLoss` is always nonnegative. -/
theorem solSymLoss_nonneg {q : ℕ} (θ : ℝ → ℝ → ℝ) (pts : Fin q → ℝ × ℝ) :
    0 ≤ solSymLoss θ pts :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `totalIpinnLoss` is nonnegative whenever all three weights are nonnegative. -/
theorem totalIpinnLoss_nonneg {n m p : ℕ} {w : RbfIpinnLossWeights} (hw : w.IsNonneg)
    (C : ℝ → ℝ) (θ θStar : ℝ → ℝ → ℝ)
    (pdePts : Fin n → ℝ × ℝ) (dataPts : Fin m → ℝ × ℝ) (symPts : Fin p → ℝ) :
    0 ≤ totalIpinnLoss w C θ θStar pdePts dataPts symPts :=
  add_nonneg
    (add_nonneg (mul_nonneg hw.1 (pdeLoss_nonneg C θ pdePts))
      (mul_nonneg hw.2.1 (dataLossL2_nonneg θ θStar dataPts)))
    (mul_nonneg hw.2.2 (kernelSymLoss_nonneg C symPts))

/-- `pdeLoss` vanishes if and only if the peridynamic wave residual vanishes at every collocation
point. -/
theorem pdeLoss_eq_zero_iff {n : ℕ} (C : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (pts : Fin n → ℝ × ℝ) :
    pdeLoss C θ pts = 0 ↔
      ∀ i : Fin n, peridynamicWaveResidual C θ (pts i).1 (pts i).2 = 0 := by
  rw [pdeLoss_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

/-- `dataLossL2` vanishes if and only if `θ` matches `θStar` at every observation point. -/
theorem dataLossL2_eq_zero_iff {m : ℕ} (θ θStar : ℝ → ℝ → ℝ) (pts : Fin m → ℝ × ℝ) :
    dataLossL2 θ θStar pts = 0 ↔
      ∀ i : Fin m, θ (pts i).1 (pts i).2 = θStar (pts i).1 (pts i).2 := by
  rw [dataLossL2_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- `dataLossSup` vanishes if and only if `θ` matches `θStar` at every observation point. -/
theorem dataLossSup_eq_zero_iff {m : ℕ} [NeZero m] (θ θStar : ℝ → ℝ → ℝ)
    (pts : Fin m → ℝ × ℝ) :
    dataLossSup θ θStar pts = 0 ↔
      ∀ i : Fin m, θ (pts i).1 (pts i).2 = θStar (pts i).1 (pts i).2 := by
  constructor
  · intro h i
    have hle : |θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2| ≤ dataLossSup θ θStar pts := by
      rw [dataLossSup_def]
      exact Finset.le_sup'
        (fun j : Fin m ↦ |θ (pts j).1 (pts j).2 - θStar (pts j).1 (pts j).2|)
        (Finset.mem_univ i)
    rw [h] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · intro h
    refine le_antisymm ?_ (dataLossSup_nonneg θ θStar pts)
    rw [dataLossSup_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    simp [h i]

/-- `kernelSymLoss` vanishes if and only if `C(x_i) = C(-x_i)` at every spatial symmetry point.
-/
theorem kernelSymLoss_eq_zero_iff {p : ℕ} (C : ℝ → ℝ) (xPts : Fin p → ℝ) :
    kernelSymLoss C xPts = 0 ↔ ∀ i : Fin p, C (xPts i) = C (-xPts i) := by
  rw [kernelSymLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero]

/-- `solSymLoss` vanishes if and only if `θ(x_i, t_i) = θ(-x_i, t_i)` at every symmetry point. -/
theorem solSymLoss_eq_zero_iff {q : ℕ} (θ : ℝ → ℝ → ℝ) (pts : Fin q → ℝ × ℝ) :
    solSymLoss θ pts = 0 ↔ ∀ i : Fin q, θ (pts i).1 (pts i).2 = θ (-(pts i).1) (pts i).2 := by
  rw [solSymLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero]

/-- With strictly positive weights `w.IsPos`, `totalIpinnLoss` vanishes if and only if the PDE
residual, data mismatch, and kernel symmetry mismatch vanish at all respective sample points. -/
theorem totalIpinnLoss_eq_zero_iff {n m p : ℕ} {w : RbfIpinnLossWeights} (hw : w.IsPos)
    (C : ℝ → ℝ) (θ θStar : ℝ → ℝ → ℝ)
    (pdePts : Fin n → ℝ × ℝ) (dataPts : Fin m → ℝ × ℝ) (symPts : Fin p → ℝ) :
    totalIpinnLoss w C θ θStar pdePts dataPts symPts = 0 ↔
      (∀ i : Fin n, peridynamicWaveResidual C θ (pdePts i).1 (pdePts i).2 = 0) ∧
      (∀ j : Fin m, θ (dataPts j).1 (dataPts j).2 = θStar (dataPts j).1 (dataPts j).2) ∧
      (∀ k : Fin p, C (symPts k) = C (-symPts k)) := by
  rw [totalIpinnLoss_def,
    add_eq_zero_iff_of_nonneg
      (add_nonneg (mul_nonneg hw.1.le (pdeLoss_nonneg C θ pdePts))
        (mul_nonneg hw.2.1.le (dataLossL2_nonneg θ θStar dataPts)))
      (mul_nonneg hw.2.2.le (kernelSymLoss_nonneg C symPts)),
    add_eq_zero_iff_of_nonneg (mul_nonneg hw.1.le (pdeLoss_nonneg C θ pdePts))
      (mul_nonneg hw.2.1.le (dataLossL2_nonneg θ θStar dataPts)),
    mul_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right hw.1.ne', or_iff_right hw.2.1.ne', or_iff_right hw.2.2.ne',
    pdeLoss_eq_zero_iff, dataLossL2_eq_zero_iff, kernelSymLoss_eq_zero_iff, and_assoc]

/-! #### Architectural Symmetry Loss Vanishing and Global Optimality -/

/-- Any even kernel `C` incurs zero `kernelSymLoss` on every finite spatial grid. -/
theorem kernelSymLoss_eq_zero_of_even {p : ℕ} {C : ℝ → ℝ} (hC : IsEvenKernel C)
    (xPts : Fin p → ℝ) :
    kernelSymLoss C xPts = 0 :=
  (kernelSymLoss_eq_zero_iff C xPts).mpr fun i ↦ (hC (xPts i)).symm

/-- When `σRbf` is even and the RBF layer bias vanishes, `net.evalKernel σRbf` incurs zero
`kernelSymLoss` on every finite spatial grid. -/
theorem kernelSymLoss_evalKernel_zero_bias {p : ℕ} (net : RbfIpinnNet) {σRbf : ℝ → ℝ}
    (hσ : Function.Even σRbf) (hb : net.kernelBranch.rbfLayer.bias = 0)
    (xPts : Fin p → ℝ) :
    kernelSymLoss (net.evalKernel σRbf) xPts = 0 := by
  have heven : IsEvenKernel (net.evalKernel σRbf) := by
    rw [isEvenKernel_iff]
    intro x
    rw [RbfIpinnNet.evalKernel_eq]
    exact net.kernelBranch.eval_even_of_zero_bias hσ hb x
  exact kernelSymLoss_eq_zero_of_even heven xPts

/-- When the RBF layer consists of paired neurons `(2j, 2j+1)` with opposite input weights,
matched biases, and equal readout weights into the first ReLU layer, `net.evalKernel σRbf` incurs
zero `kernelSymLoss` on every finite spatial grid. -/
theorem kernelSymLoss_evalKernel_paired_centers {p : ℕ} (net : RbfIpinnNet) (σRbf : ℝ → ℝ)
    {k : ℕ} (hw : net.kernelBranch.width = 2 * k)
    (hw_opp : ∀ j : Fin k,
      net.kernelBranch.rbfLayer.weight ⟨2 * j.val + 1, by omega⟩ 0 =
        -net.kernelBranch.rbfLayer.weight ⟨2 * j.val, by omega⟩ 0)
    (hb_eq : ∀ j : Fin k,
      net.kernelBranch.rbfLayer.bias ⟨2 * j.val, by omega⟩ =
        net.kernelBranch.rbfLayer.bias ⟨2 * j.val + 1, by omega⟩)
    (hrelu_pair : ∀ (i : Fin (net.kernelBranch.reluChain.dimAt 1)) (j : Fin k),
      (net.kernelBranch.reluChain.layerAt 0).weight i
          ((⟨2 * j.val, by omega⟩ : Fin net.kernelBranch.width).cast rfl) =
        (net.kernelBranch.reluChain.layerAt 0).weight i
          ((⟨2 * j.val + 1, by omega⟩ : Fin net.kernelBranch.width).cast rfl))
    (xPts : Fin p → ℝ) :
    kernelSymLoss (net.evalKernel σRbf) xPts = 0 := by
  have heven : IsEvenKernel (net.evalKernel σRbf) := by
    rw [isEvenKernel_iff]
    intro x
    rw [RbfIpinnNet.evalKernel_eq]
    exact net.kernelBranch.eval_even_of_paired_centers σRbf hw hw_opp hb_eq hrelu_pair x
  exact kernelSymLoss_eq_zero_of_even heven xPts

/-- When `σRbf` is radial about `μ` and paired RBF neurons `(2j, 2j+1)` have equal input weights,
biases summing to `2 * μ`, and equal readout weights into the first ReLU layer,
`net.evalKernel σRbf` incurs zero `kernelSymLoss` on every finite spatial grid. -/
theorem kernelSymLoss_evalKernel_radial_paired_biases {p : ℕ} (net : RbfIpinnNet)
    {σRbf : ℝ → ℝ} {μ : ℝ} (hσ : IsRadialAbout σRbf μ)
    {k : ℕ} (hw : net.kernelBranch.width = 2 * k)
    (hw_eq : ∀ j : Fin k,
      net.kernelBranch.rbfLayer.weight ⟨2 * j.val + 1, by omega⟩ 0 =
        net.kernelBranch.rbfLayer.weight ⟨2 * j.val, by omega⟩ 0)
    (hb_symm : ∀ j : Fin k,
      net.kernelBranch.rbfLayer.bias ⟨2 * j.val, by omega⟩ +
        net.kernelBranch.rbfLayer.bias ⟨2 * j.val + 1, by omega⟩ = 2 * μ)
    (hrelu_pair : ∀ (i : Fin (net.kernelBranch.reluChain.dimAt 1)) (j : Fin k),
      (net.kernelBranch.reluChain.layerAt 0).weight i
          ((⟨2 * j.val, by omega⟩ : Fin net.kernelBranch.width).cast rfl) =
        (net.kernelBranch.reluChain.layerAt 0).weight i
          ((⟨2 * j.val + 1, by omega⟩ : Fin net.kernelBranch.width).cast rfl))
    (xPts : Fin p → ℝ) :
    kernelSymLoss (net.evalKernel σRbf) xPts = 0 := by
  have heven : IsEvenKernel (net.evalKernel σRbf) := by
    rw [isEvenKernel_iff]
    intro x
    rw [RbfIpinnNet.evalKernel_eq]
    exact net.kernelBranch.eval_even_of_radial_paired_biases hσ hw hw_eq hb_symm hrelu_pair x
  exact kernelSymLoss_eq_zero_of_even heven xPts

/-- The canonical network witness `paperDefaultRbfIpinn` incurs identically zero `kernelSymLoss`
for every RBF activation `σRbf` and every spatial grid `xPts`. -/
theorem kernelSymLoss_paperDefaultRbfIpinn {p : ℕ} (σRbf : ℝ → ℝ) (xPts : Fin p → ℝ) :
    kernelSymLoss (paperDefaultRbfIpinn.evalKernel σRbf) xPts = 0 :=
  kernelSymLoss_eq_zero_of_even
    ((isEvenKernel_iff _).mpr (paperDefaultRbfIpinn_evalKernel_even σRbf)) xPts

/-- Any exact peridynamic wave solution `(C, θ)` with an even kernel `C` that matches `θStar` at all
observation points achieves zero `totalIpinnLoss`. -/
theorem totalIpinnLoss_eq_zero_of_exact {n m p : ℕ} (w : RbfIpinnLossWeights)
    {C : ℝ → ℝ} {θ θStar : ℝ → ℝ → ℝ}
    (hSol : IsPeridynamicWaveSolution C θ) (hEven : IsEvenKernel C)
    (pdePts : Fin n → ℝ × ℝ) (dataPts : Fin m → ℝ × ℝ) (symPts : Fin p → ℝ)
    (hData : ∀ i : Fin m, θ (dataPts i).1 (dataPts i).2 = θStar (dataPts i).1 (dataPts i).2) :
    totalIpinnLoss w C θ θStar pdePts dataPts symPts = 0 := by
  have hpde : pdeLoss C θ pdePts = 0 :=
    (pdeLoss_eq_zero_iff C θ pdePts).mpr fun i ↦
      peridynamicWaveResidual_eq_zero_of_solution hSol (pdePts i).1 (pdePts i).2
  have hdat : dataLossL2 θ θStar dataPts = 0 :=
    (dataLossL2_eq_zero_iff θ θStar dataPts).mpr hData
  have hsym : kernelSymLoss C symPts = 0 :=
    kernelSymLoss_eq_zero_of_even hEven symPts
  have h1 : w.pdeWeight * pdeLoss C θ pdePts = 0 := by rw [hpde, mul_zero]
  have h2 : w.dataWeight * dataLossL2 θ θStar dataPts = 0 := by rw [hdat, mul_zero]
  have h3 : w.symWeight * kernelSymLoss C symPts = 0 := by rw [hsym, mul_zero]
  rw [totalIpinnLoss_def, h1, h2, h3, add_zero, add_zero]

/-- Global optimality (`IsMinOn ... Set.univ`) of exact symmetric peridynamic wave solutions:
under nonnegative weights `w.IsNonneg`, any exact symmetric solution `(C, θ)` fitting all data
points globally minimizes `totalIpinnLoss` over all `(C', θ')`. -/
theorem isMinOn_totalIpinnLoss_of_exact {n m p : ℕ} {w : RbfIpinnLossWeights} (hw : w.IsNonneg)
    {C : ℝ → ℝ} {θ θStar : ℝ → ℝ → ℝ}
    (hSol : IsPeridynamicWaveSolution C θ) (hEven : IsEvenKernel C)
    (pdePts : Fin n → ℝ × ℝ) (dataPts : Fin m → ℝ × ℝ) (symPts : Fin p → ℝ)
    (hData : ∀ i : Fin m, θ (dataPts i).1 (dataPts i).2 = θStar (dataPts i).1 (dataPts i).2) :
    IsMinOn
      (fun pair : (ℝ → ℝ) × (ℝ → ℝ → ℝ) ↦
        totalIpinnLoss w pair.1 pair.2 θStar pdePts dataPts symPts)
      Set.univ (C, θ) := by
  intro pair _
  change totalIpinnLoss w C θ θStar pdePts dataPts symPts ≤
    totalIpinnLoss w pair.1 pair.2 θStar pdePts dataPts symPts
  rw [totalIpinnLoss_eq_zero_of_exact w hSol hEven pdePts dataPts symPts hData]
  exact totalIpinnLoss_nonneg hw pair.1 pair.2 θStar pdePts dataPts symPts

/-! #### Bridge to Mean-Squared PINN Data Loss and Supremum Norm Bounds -/

/-- Squared `dataLossL2` equals the sample count `m` times `NeuralNetwork.dataLoss` evaluated on
the uncurried field `Function.uncurry θ`. -/
theorem dataLossL2_sq_eq_card_mul_dataLoss {m : ℕ} (θ θStar : ℝ → ℝ → ℝ)
    (pts : Fin m → ℝ × ℝ) :
    dataLossL2 θ θStar pts ^ 2 =
      (m : ℝ) * NeuralNetwork.dataLoss pts (fun i ↦ θStar (pts i).1 (pts i).2)
        (Function.uncurry θ) := by
  rw [dataLossL2_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    NeuralNetwork.dataLoss_def, Fintype.card_fin]
  have hsum :
      (∑ i : Fin m, ‖Function.uncurry θ (pts i) - θStar (pts i).1 (pts i).2‖ ^ 2) =
        ∑ i : Fin m, (θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]

/-- On any nonempty observation grid, `dataLossSup` is bounded above by `dataLossL2`. -/
theorem dataLossSup_le_dataLossL2 {m : ℕ} [NeZero m] (θ θStar : ℝ → ℝ → ℝ)
    (pts : Fin m → ℝ × ℝ) :
    dataLossSup θ θStar pts ≤ dataLossL2 θ θStar pts := by
  rw [dataLossSup_def, dataLossL2_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ (pts j).1 (pts j).2 - θStar (pts j).1 (pts j).2))
      (Finset.mem_univ i))

/-- On any nonempty observation grid of size `m`, `dataLossL2` is bounded above by
`√m * dataLossSup`. -/
theorem dataLossL2_le_sqrt_card_mul_dataLossSup {m : ℕ} [NeZero m] (θ θStar : ℝ → ℝ → ℝ)
    (pts : Fin m → ℝ × ℝ) :
    dataLossL2 θ θStar pts ≤ Real.sqrt m * dataLossSup θ θStar pts := by
  rw [dataLossL2_def]
  have hle : ∀ i : Fin m,
      (θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2) ^ 2 ≤
        dataLossSup θ θStar pts ^ 2 := by
    intro i
    rw [← sq_abs]
    refine sq_le_sq'
      (by linarith [abs_nonneg (θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2),
        dataLossSup_nonneg θ θStar pts]) ?_
    rw [dataLossSup_def]
    exact Finset.le_sup'
      (fun j : Fin m ↦ |θ (pts j).1 (pts j).2 - θStar (pts j).1 (pts j).2|)
      (Finset.mem_univ i)
  have hsum :
      (∑ i : Fin m, (θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2) ^ 2) ≤
        (m : ℝ) * dataLossSup θ θStar pts ^ 2 := by
    calc (∑ i : Fin m, (θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2) ^ 2)
        ≤ ∑ _i : Fin m, dataLossSup θ θStar pts ^ 2 := Finset.sum_le_sum fun i _ ↦ hle i
      _ = (m : ℝ) * dataLossSup θ θStar pts ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin m, (θ (pts i).1 (pts i).2 - θStar (pts i).1 (pts i).2) ^ 2)
      ≤ Real.sqrt ((m : ℝ) * dataLossSup θ θStar pts ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt m * Real.sqrt (dataLossSup θ θStar pts ^ 2) :=
      Real.sqrt_mul (Nat.cast_nonneg m) _
    _ = Real.sqrt m * dataLossSup θ θStar pts := by
      rw [Real.sqrt_sq (dataLossSup_nonneg θ θStar pts)]

end LossWeightsAndResiduals

/-! ### Kernel $\ell_1 / \ell_2$ Weight Regularizer -/

section KernelRegularizer

/-- Sum of absolute values (`ℓ₁` weight norm) of all entries in `L.weight`. -/
@[expose] def affineLayerL1Norm {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, |L.weight i j|

lemma affineLayerL1Norm_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerL1Norm L = ∑ i : Fin n, ∑ j : Fin m, |L.weight i j| :=
  rfl

/-- Sum of squared entries (`ℓ₂²` weight norm) of all entries in `L.weight`. -/
@[expose] def affineLayerL2NormSq {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, (L.weight i j) ^ 2

lemma affineLayerL2NormSq_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerL2NormSq L = ∑ i : Fin n, ∑ j : Fin m, (L.weight i j) ^ 2 :=
  rfl

/-- `affineLayerL1Norm` is always nonnegative. -/
theorem affineLayerL1Norm_nonneg {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    0 ≤ affineLayerL1Norm L :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `affineLayerL2NormSq` is always nonnegative. -/
theorem affineLayerL2NormSq_nonneg {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    0 ≤ affineLayerL2NormSq L :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `affineLayerL1Norm L` vanishes if and only if `L.weight = 0`. -/
theorem affineLayerL1Norm_eq_zero_iff {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerL1Norm L = 0 ↔ L.weight = 0 := by
  rw [affineLayerL1Norm_def,
    Finset.sum_eq_zero_iff_of_nonneg (f := fun i : Fin n ↦ ∑ j : Fin m, |L.weight i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin m, |L.weight i j'| = 0 := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (f := fun j' : Fin m ↦ |L.weight i j'|)
      (fun _ _ ↦ abs_nonneg _)] at hi
    exact abs_eq_zero.mp (hi j (Finset.mem_univ j))
  · intro hw i _
    simp [hw]

/-- `affineLayerL2NormSq L` vanishes if and only if `L.weight = 0`. -/
theorem affineLayerL2NormSq_eq_zero_iff {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerL2NormSq L = 0 ↔ L.weight = 0 := by
  rw [affineLayerL2NormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (f := fun i : Fin n ↦ ∑ j : Fin m, (L.weight i j) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin m, (L.weight i j') ^ 2 = 0 := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (f := fun j' : Fin m ↦ (L.weight i j') ^ 2)
      (fun _ _ ↦ sq_nonneg _)] at hi
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  · intro hw i _
    simp [hw]

/-- Total `ℓ₁` weight norm summed across all affine layers in an `ANNChain`. -/
@[expose] def annChainL1Norm : {m n : ℕ} → NeuralNetwork.ANNChain m n → ℝ
  | _, _, .single L => affineLayerL1Norm L
  | _, _, .cons head tail => affineLayerL1Norm head + annChainL1Norm tail

@[simp, grind =]
lemma annChainL1Norm_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    annChainL1Norm (NeuralNetwork.ANNChain.single L) = affineLayerL1Norm L :=
  rfl

@[simp, grind =]
lemma annChainL1Norm_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    annChainL1Norm (NeuralNetwork.ANNChain.cons head tail) =
      affineLayerL1Norm head + annChainL1Norm tail :=
  rfl

/-- Total squared `ℓ₂` weight norm summed across all affine layers in an `ANNChain`. -/
@[expose] def annChainL2NormSq : {m n : ℕ} → NeuralNetwork.ANNChain m n → ℝ
  | _, _, .single L => affineLayerL2NormSq L
  | _, _, .cons head tail => affineLayerL2NormSq head + annChainL2NormSq tail

@[simp, grind =]
lemma annChainL2NormSq_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    annChainL2NormSq (NeuralNetwork.ANNChain.single L) = affineLayerL2NormSq L :=
  rfl

@[simp, grind =]
lemma annChainL2NormSq_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    annChainL2NormSq (NeuralNetwork.ANNChain.cons head tail) =
      affineLayerL2NormSq head + annChainL2NormSq tail :=
  rfl

/-- `annChainL1Norm` is always nonnegative. -/
theorem annChainL1Norm_nonneg {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    0 ≤ annChainL1Norm c := by
  induction c with
  | single L => exact affineLayerL1Norm_nonneg L
  | cons head _ ih => exact add_nonneg (affineLayerL1Norm_nonneg head) ih

/-- `annChainL2NormSq` is always nonnegative. -/
theorem annChainL2NormSq_nonneg {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    0 ≤ annChainL2NormSq c := by
  induction c with
  | single L => exact affineLayerL2NormSq_nonneg L
  | cons head _ ih => exact add_nonneg (affineLayerL2NormSq_nonneg head) ih

/-- `annChainL1Norm c` vanishes if and only if every layer in `c` has zero weight matrix. -/
theorem annChainL1Norm_eq_zero_iff {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    annChainL1Norm c = 0 ↔ ∀ k : Fin c.length, (c.layerAt k).weight = 0 := by
  induction c with
  | single L =>
    rw [annChainL1Norm_single, affineLayerL1Norm_eq_zero_iff]
    simp [Fin.forall_fin_one]
    rfl
  | cons head tail ih =>
    rw [annChainL1Norm_cons,
      add_eq_zero_iff_of_nonneg (affineLayerL1Norm_nonneg head) (annChainL1Norm_nonneg tail),
      affineLayerL1Norm_eq_zero_iff, ih]
    simp [Fin.forall_fin_succ]
    rfl

/-- `annChainL2NormSq c` vanishes if and only if every layer in `c` has zero weight matrix. -/
theorem annChainL2NormSq_eq_zero_iff {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    annChainL2NormSq c = 0 ↔ ∀ k : Fin c.length, (c.layerAt k).weight = 0 := by
  induction c with
  | single L =>
    rw [annChainL2NormSq_single, affineLayerL2NormSq_eq_zero_iff]
    simp [Fin.forall_fin_one]
    rfl
  | cons head tail ih =>
    rw [annChainL2NormSq_cons,
      add_eq_zero_iff_of_nonneg (affineLayerL2NormSq_nonneg head) (annChainL2NormSq_nonneg tail),
      affineLayerL2NormSq_eq_zero_iff, ih]
    simp [Fin.forall_fin_succ]
    rfl

/-- Combined `ℓ₁ / ℓ₂` weight regularizer applied to all layers of the spatial kernel branch
`net.kernelBranch` with regularization weights `l₁` and `l₂`. -/
@[expose] def kernelL1L2Reg (l₁ l₂ : ℝ) (net : RbfIpinnNet) : ℝ :=
  l₁ * (affineLayerL1Norm net.kernelBranch.rbfLayer + annChainL1Norm net.kernelBranch.reluChain) +
    l₂ * (affineLayerL2NormSq net.kernelBranch.rbfLayer +
      annChainL2NormSq net.kernelBranch.reluChain)

lemma kernelL1L2Reg_def (l₁ l₂ : ℝ) (net : RbfIpinnNet) :
    kernelL1L2Reg l₁ l₂ net =
      l₁ * (affineLayerL1Norm net.kernelBranch.rbfLayer +
          annChainL1Norm net.kernelBranch.reluChain) +
        l₂ * (affineLayerL2NormSq net.kernelBranch.rbfLayer +
          annChainL2NormSq net.kernelBranch.reluChain) :=
  rfl

/-- Baseline `ℓ₁ / ℓ₂` kernel branch weight regularizer with `l₁ = 1 / 100` and `l₂ = 1 / 100`. -/
@[expose] noncomputable def sec3KernelReg (net : RbfIpinnNet) : ℝ :=
  kernelL1L2Reg (1 / 100) (1 / 100) net

lemma sec3KernelReg_def (net : RbfIpinnNet) :
    sec3KernelReg net = kernelL1L2Reg (1 / 100) (1 / 100) net :=
  rfl

/-- Tuned Gaussian-kernel `ℓ₁ / ℓ₂` weight regularizer with `l₁ = 1 / 100` and `l₂ = 1 / 10`. -/
@[expose] noncomputable def ex3KernelReg (net : RbfIpinnNet) : ℝ :=
  kernelL1L2Reg (1 / 100) (1 / 10) net

lemma ex3KernelReg_def (net : RbfIpinnNet) :
    ex3KernelReg net = kernelL1L2Reg (1 / 100) (1 / 10) net :=
  rfl

/-- `kernelL1L2Reg` is nonnegative whenever `0 ≤ l₁` and `0 ≤ l₂`. -/
theorem kernelL1L2Reg_nonneg {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (net : RbfIpinnNet) :
    0 ≤ kernelL1L2Reg l₁ l₂ net :=
  add_nonneg
    (mul_nonneg hl₁
      (add_nonneg (affineLayerL1Norm_nonneg net.kernelBranch.rbfLayer)
        (annChainL1Norm_nonneg net.kernelBranch.reluChain)))
    (mul_nonneg hl₂
      (add_nonneg (affineLayerL2NormSq_nonneg net.kernelBranch.rbfLayer)
        (annChainL2NormSq_nonneg net.kernelBranch.reluChain)))

/-- For strictly positive regularization weights `0 < l₁` and `0 < l₂`, `kernelL1L2Reg l₁ l₂ net`
vanishes if and only if every weight matrix in `net.kernelBranch` is zero. -/
theorem kernelL1L2Reg_eq_zero_iff {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (net : RbfIpinnNet) :
    kernelL1L2Reg l₁ l₂ net = 0 ↔
      net.kernelBranch.rbfLayer.weight = 0 ∧
        ∀ k : Fin net.kernelBranch.reluChain.length,
          (net.kernelBranch.reluChain.layerAt k).weight = 0 := by
  have h1_nn : 0 ≤ affineLayerL1Norm net.kernelBranch.rbfLayer +
      annChainL1Norm net.kernelBranch.reluChain :=
    add_nonneg (affineLayerL1Norm_nonneg _) (annChainL1Norm_nonneg _)
  have h2_nn : 0 ≤ affineLayerL2NormSq net.kernelBranch.rbfLayer +
      annChainL2NormSq net.kernelBranch.reluChain :=
    add_nonneg (affineLayerL2NormSq_nonneg _) (annChainL2NormSq_nonneg _)
  rw [kernelL1L2Reg_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hl₁.le h1_nn) (mul_nonneg hl₂.le h2_nn),
    mul_eq_zero, mul_eq_zero, or_iff_right hl₁.ne', or_iff_right hl₂.ne',
    add_eq_zero_iff_of_nonneg (affineLayerL1Norm_nonneg _) (annChainL1Norm_nonneg _),
    add_eq_zero_iff_of_nonneg (affineLayerL2NormSq_nonneg _) (annChainL2NormSq_nonneg _),
    affineLayerL1Norm_eq_zero_iff, annChainL1Norm_eq_zero_iff,
    affineLayerL2NormSq_eq_zero_iff, annChainL2NormSq_eq_zero_iff, and_self]

/-- `sec3KernelReg` is nonnegative for every `RbfIpinnNet`. -/
theorem sec3KernelReg_nonneg (net : RbfIpinnNet) : 0 ≤ sec3KernelReg net :=
  kernelL1L2Reg_nonneg (by norm_num) (by norm_num) net

/-- `ex3KernelReg` is nonnegative for every `RbfIpinnNet`. -/
theorem ex3KernelReg_nonneg (net : RbfIpinnNet) : 0 ≤ ex3KernelReg net :=
  kernelL1L2Reg_nonneg (by norm_num) (by norm_num) net

/-- Whenever `0 < l₁`, `0 ≤ l₂`, and some RBF layer weight entry is nonzero, `kernelL1L2Reg` is
strictly positive. -/
theorem kernelL1L2Reg_pos_of_rbfWeight_ne_zero {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂)
    {net : RbfIpinnNet} {i : Fin net.kernelBranch.width} {j : Fin 1}
    (hij : net.kernelBranch.rbfLayer.weight i j ≠ 0) :
    0 < kernelL1L2Reg l₁ l₂ net := by
  have hpos_l1 : 0 < affineLayerL1Norm net.kernelBranch.rbfLayer := by
    rw [affineLayerL1Norm_def]
    refine lt_of_lt_of_le (abs_pos.mpr hij) ?_
    refine le_trans
      (Finset.single_le_sum (f := fun j' : Fin 1 ↦ |net.kernelBranch.rbfLayer.weight i j'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) ?_
    exact Finset.single_le_sum
      (f := fun i' : Fin net.kernelBranch.width ↦
        ∑ j' : Fin 1, |net.kernelBranch.rbfLayer.weight i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h1 : 0 < l₁ * (affineLayerL1Norm net.kernelBranch.rbfLayer +
      annChainL1Norm net.kernelBranch.reluChain) :=
    mul_pos hl₁ (add_pos_of_pos_of_nonneg hpos_l1 (annChainL1Norm_nonneg _))
  have h2 : 0 ≤ l₂ * (affineLayerL2NormSq net.kernelBranch.rbfLayer +
      annChainL2NormSq net.kernelBranch.reluChain) :=
    mul_nonneg hl₂ (add_nonneg (affineLayerL2NormSq_nonneg _) (annChainL2NormSq_nonneg _))
  rw [kernelL1L2Reg_def]
  linarith

end KernelRegularizer

/-! ### Quadratic Learning Rate Scheduler -/

section QuadraticScheduler

/-- Quadratic epoch learning rate scheduler interpolating between initial rate `α₀` and final
rate `α₁` over `N` epochs: `α_i = (1 - (i / N)^2) * α₀ + (i / N)^2 * α₁`. -/
@[expose] noncomputable def quadLearningRate (α₀ α₁ : ℝ) (N i : ℕ) : ℝ :=
  (1 - ((i : ℝ) / (N : ℝ)) ^ 2) * α₀ + ((i : ℝ) / (N : ℝ)) ^ 2 * α₁

lemma quadLearningRate_def (α₀ α₁ : ℝ) (N i : ℕ) :
    quadLearningRate α₀ α₁ N i =
      (1 - ((i : ℝ) / (N : ℝ)) ^ 2) * α₀ + ((i : ℝ) / (N : ℝ)) ^ 2 * α₁ :=
  rfl

@[simp, grind =]
lemma quadLearningRate_apply (α₀ α₁ : ℝ) (N i : ℕ) :
    quadLearningRate α₀ α₁ N i =
      (1 - ((i : ℝ) / (N : ℝ)) ^ 2) * α₀ + ((i : ℝ) / (N : ℝ)) ^ 2 * α₁ :=
  rfl

/-- Default quadratic learning rate scheduler with `α₀ = 10⁻⁴` and `α₁ = 0.7 * 10⁻⁴`. -/
@[expose] noncomputable def defaultQuadLearningRate (N i : ℕ) : ℝ :=
  quadLearningRate (1e-4) (0.7 * 1e-4) N i

lemma defaultQuadLearningRate_def (N i : ℕ) :
    defaultQuadLearningRate N i = quadLearningRate (1e-4) (0.7 * 1e-4) N i :=
  rfl

@[simp, grind =]
lemma defaultQuadLearningRate_apply (N i : ℕ) :
    defaultQuadLearningRate N i = quadLearningRate (1e-4) (0.7 * 1e-4) N i :=
  rfl

/-- Faster-descent quadratic learning rate scheduler with `α₀ = 10⁻³` and `α₁ = 0.7 * 10⁻³`. -/
@[expose] noncomputable def ex3QuadLearningRate (N i : ℕ) : ℝ :=
  quadLearningRate (1e-3) (0.7 * 1e-3) N i

lemma ex3QuadLearningRate_def (N i : ℕ) :
    ex3QuadLearningRate N i = quadLearningRate (1e-3) (0.7 * 1e-3) N i :=
  rfl

@[simp, grind =]
lemma ex3QuadLearningRate_apply (N i : ℕ) :
    ex3QuadLearningRate N i = quadLearningRate (1e-3) (0.7 * 1e-3) N i :=
  rfl

/-- At epoch `0`, `quadLearningRate α₀ α₁ N 0` equals the initial learning rate `α₀`. -/
@[grind =]
theorem quadLearningRate_zero (α₀ α₁ : ℝ) (N : ℕ) :
    quadLearningRate α₀ α₁ N 0 = α₀ := by
  simp [quadLearningRate_apply]

/-- At the final epoch `N ≠ 0`, `quadLearningRate α₀ α₁ N N` equals the terminal learning rate
`α₁`. -/
@[grind =]
theorem quadLearningRate_self (α₀ α₁ : ℝ) {N : ℕ} (hN : N ≠ 0) :
    quadLearningRate α₀ α₁ N N = α₁ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [quadLearningRate_apply, div_self hN']
  ring

private lemma ratio_sq_nonneg_and_le_one {N i : ℕ} (hi : i ≤ N) :
    0 ≤ ((i : ℝ) / (N : ℝ)) ^ 2 ∧ ((i : ℝ) / (N : ℝ)) ^ 2 ≤ 1 := by
  have h0 : 0 ≤ (i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N)
  have h1 : (i : ℝ) / (N : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr hi) (Nat.cast_nonneg N)
  refine ⟨sq_nonneg _, ?_⟩
  nlinarith

/-- Whenever `α₁ ≤ α₀` and `i ≤ N`, `quadLearningRate α₀ α₁ N i` lies in `[α₁, α₀]`. -/
theorem quadLearningRate_mem_Icc {α₀ α₁ : ℝ} (hα : α₁ ≤ α₀) {N i : ℕ} (hi : i ≤ N) :
    quadLearningRate α₀ α₁ N i ∈ Set.Icc α₁ α₀ := by
  obtain ⟨hs0, hs1⟩ := ratio_sq_nonneg_and_le_one hi
  rw [Set.mem_Icc, quadLearningRate_apply]
  have hdiff : 0 ≤ α₀ - α₁ := sub_nonneg.mpr hα
  constructor
  · have hmul : 0 ≤ (1 - ((i : ℝ) / (N : ℝ)) ^ 2) * (α₀ - α₁) :=
      mul_nonneg (sub_nonneg.mpr hs1) hdiff
    linarith
  · have hmul : 0 ≤ ((i : ℝ) / (N : ℝ)) ^ 2 * (α₀ - α₁) :=
      mul_nonneg hs0 hdiff
    linarith

/-- Whenever both `α₀ > 0` and `α₁ > 0`, `quadLearningRate α₀ α₁ N i` is strictly positive for
every epoch `i ≤ N`. -/
theorem quadLearningRate_pos {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    {N i : ℕ} (hi : i ≤ N) :
    0 < quadLearningRate α₀ α₁ N i := by
  obtain ⟨hs0, hs1⟩ := ratio_sq_nonneg_and_le_one hi
  rw [quadLearningRate_apply]
  have hmin_pos : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have h1 : (1 - ((i : ℝ) / (N : ℝ)) ^ 2) * min α₀ α₁ ≤
      (1 - ((i : ℝ) / (N : ℝ)) ^ 2) * α₀ :=
    mul_le_mul_of_nonneg_left (min_le_left α₀ α₁) (sub_nonneg.mpr hs1)
  have h2 : ((i : ℝ) / (N : ℝ)) ^ 2 * min α₀ α₁ ≤ ((i : ℝ) / (N : ℝ)) ^ 2 * α₁ :=
    mul_le_mul_of_nonneg_left (min_le_right α₀ α₁) hs0
  linarith

/-- Whenever `α₁ < α₀`, the quadratic learning rate `i ↦ quadLearningRate α₀ α₁ N i` is
strictly decreasing on `0 ≤ i ≤ N`. -/
theorem quadLearningRate_strictAnti {α₀ α₁ : ℝ} (hα : α₁ < α₀) (N : ℕ) :
    StrictAntiOn (quadLearningRate α₀ α₁ N) (Set.Iic N) := by
  intro i _ j hj hij
  rw [Set.mem_Iic] at hj
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hdiv_lt : (i : ℝ) / (N : ℝ) < (j : ℝ) / (N : ℝ) :=
    div_lt_div_of_pos_right hij_real hN_pos
  have hdiv_nonneg : 0 ≤ (i : ℝ) / (N : ℝ) := div_nonneg hi_nonneg hN_pos.le
  have hsq_lt : ((i : ℝ) / (N : ℝ)) ^ 2 < ((j : ℝ) / (N : ℝ)) ^ 2 :=
    sq_lt_sq' (by linarith) hdiv_lt
  have hdiff_pos : 0 < (α₀ - α₁) * (((j : ℝ) / (N : ℝ)) ^ 2 - ((i : ℝ) / (N : ℝ)) ^ 2) :=
    mul_pos (sub_pos.mpr hα) (sub_pos.mpr hsq_lt)
  rw [quadLearningRate_apply, quadLearningRate_apply]
  linarith

/-- Exact single-epoch decrement identity:
`quadLearningRate α₀ α₁ N i - quadLearningRate α₀ α₁ N (i + 1) = ((2 * i + 1) / N^2) * (α₀ - α₁)`.
-/
theorem quadLearningRate_step_diff (α₀ α₁ : ℝ) (N i : ℕ) :
    quadLearningRate α₀ α₁ N i - quadLearningRate α₀ α₁ N (i + 1) =
      (2 * (i : ℝ) + 1) / (N : ℝ) ^ 2 * (α₀ - α₁) := by
  rw [quadLearningRate_apply, quadLearningRate_apply]
  push_cast
  ring

/-- For every epoch `i ≤ N`, `defaultQuadLearningRate N i` lies in `[0.7 * 10⁻⁴, 10⁻⁴]`. -/
theorem defaultQuadLearningRate_bounds {N i : ℕ} (hi : i ≤ N) :
    defaultQuadLearningRate N i ∈ Set.Icc (0.7 * 1e-4 : ℝ) 1e-4 :=
  quadLearningRate_mem_Icc (by norm_num) hi

/-- `defaultQuadLearningRate N` is strictly decreasing on `0 ≤ i ≤ N`. -/
theorem defaultQuadLearningRate_strictAnti (N : ℕ) :
    StrictAntiOn (defaultQuadLearningRate N) (Set.Iic N) :=
  quadLearningRate_strictAnti (by norm_num) N

/-- For every epoch `i ≤ N`, `ex3QuadLearningRate N i` lies in `[0.7 * 10⁻³, 10⁻³]`. -/
theorem ex3QuadLearningRate_bounds {N i : ℕ} (hi : i ≤ N) :
    ex3QuadLearningRate N i ∈ Set.Icc (0.7 * 1e-3 : ℝ) 1e-3 :=
  quadLearningRate_mem_Icc (by norm_num) hi

/-- `ex3QuadLearningRate N` is strictly decreasing on `0 ≤ i ≤ N`. -/
theorem ex3QuadLearningRate_strictAnti (N : ℕ) :
    StrictAntiOn (ex3QuadLearningRate N) (Set.Iic N) :=
  quadLearningRate_strictAnti (by norm_num) N

end QuadraticScheduler

end Papers.arxiv_2312_11316
