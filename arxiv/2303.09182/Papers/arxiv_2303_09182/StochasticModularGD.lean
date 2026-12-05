module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Lazzaretti, Zeljko Kereta, Luca
   Calatroni, Claudio Estatico, "Stochastic gradient descent for linear inverse problems in
   variable exponent Lebesgue spaces", arXiv:2303.09182, https://arxiv.org/abs/2303.09182.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_09182.BanachDuality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sections 4 & 5: Banach-Space Stochastic Gradient Descent, Theorem 4.1, and Step-Size Schedules

This module formalizes the Banach-space stochastic gradient descent framework, its almost-sure and
expectation convergence theory (Theorem 4.1), and the decaying step-size schedules of Algorithm 2
and Section 5 of Lazzaretti, Kereta, Estatico, and Calatroni (`arXiv:2303.09182v1`) under
standard Lean axioms:

* **Partitioned Forward Model & Separable Power Objectives**: `PartitionedLinearProblem X Y N_s`,
  `solutionSet`, `maxOpNorm`, `blockPowerObj`, `totalPowerObj`, Asplund subdifferential
  representation, and `adjointRange`.
* **Banach-Space Stochastic Gradient Descent (Equation (11))**: `banachSGDStep`, `banachSGDIter`,
  fixed points on `\mathcal{X}_{\min}`, and dual range invariance of
  `\overline{\mathrm{range}(A^*)}`.
* **Dual `p^*`-Smoothness & Theorem 4.1**: dual `p^*`-smoothness derived directly from
  `IsPConvexWith X p c_p`, almost-sure convergence (`banachSGD_ae_exists_tendsto_mem_solutionSet`,
  `banachSGD_ae_tendsto_infDist_zero`) under `\sum_k \mu_k = +∞`, `\sum_k \mu_k^{p^*} < +∞`, and
  i.i.d. uniform block sampling, and mean convergence
  (`banachSGD_tendsto_expectation_norm_and_dual_zero`) to the minimum-norm solution `x^\dag`
  under `J_X^p(x_0) ∈ \overline{\mathrm{range}(A^*)}`.
* **Algorithm 2 & Section 5 Step-Size Schedule**: Theorem 4.1 verification for `alg2StepSize`
  (defined in `Defs.lean`) and a genuine stochastic 2-block Kaczmarz non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with the infinite product uniform probability measure.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09182

open Set Filter Topology BigOperators MeasureTheory ProbabilityTheory
open PaperLib.NormedSpace NormedSpace

/-! ### Partitioned Forward Model and Separable Sum Objectives -/

/-- A partitioned linear inverse problem with `N_s` data blocks, consisting of bounded linear
block operators `A_i : X →L[ℝ] Y` and block observations `y_i ∈ Y` for `i ∈ {1, …, N_s}`. -/
structure PartitionedLinearProblem (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (N_s : ℕ) where
  /-- The block forward operators `A_1, …, A_{N_s} ∈ ℒ(X; Y)`. -/
  A : Fin N_s → (X →L[ℝ] Y)
  /-- The partitioned block observations `y_1, …, y_{N_s} ∈ Y`. -/
  y : Fin N_s → Y

namespace PartitionedLinearProblem
variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {N_s : ℕ}

/-- The set `\mathcal{X}_{\min}` of common exact solutions `{x ∈ X | ∀ i, A_i x = y_i}`. -/
def solutionSet (prob : PartitionedLinearProblem X Y N_s) : Set X :=
  {x : X | ∀ i : Fin N_s, prob.A i x = prob.y i}
theorem solutionSet_def (prob : PartitionedLinearProblem X Y N_s) :
    prob.solutionSet = {x : X | ∀ i : Fin N_s, prob.A i x = prob.y i} := by rfl
@[simp] theorem mem_solutionSet_iff (prob : PartitionedLinearProblem X Y N_s) (x : X) :
    x ∈ prob.solutionSet ↔ ∀ i : Fin N_s, prob.A i x = prob.y i := by rfl

/-- The maximum block operator norm `L_{\max} := \max_{1 ≤ i ≤ N_s} ‖A_i‖`. -/
def maxOpNorm [NeZero N_s] (prob : PartitionedLinearProblem X Y N_s) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N_s ↦ ‖prob.A i‖)
theorem maxOpNorm_def [NeZero N_s] (prob : PartitionedLinearProblem X Y N_s) :
    prob.maxOpNorm = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N_s ↦ ‖prob.A i‖) := by rfl
theorem norm_block_le_maxOpNorm [NeZero N_s] (prob : PartitionedLinearProblem X Y N_s)
    (i : Fin N_s) : ‖prob.A i‖ ≤ prob.maxOpNorm :=
  Finset.le_sup' (fun j : Fin N_s ↦ ‖prob.A j‖) (Finset.mem_univ i)
theorem maxOpNorm_nonneg [NeZero N_s] (prob : PartitionedLinearProblem X Y N_s) :
    0 ≤ prob.maxOpNorm := le_trans (norm_nonneg (prob.A 0)) (prob.norm_block_le_maxOpNorm 0)

/-- The `i`-th separable `q`-power block objective `f_i(x) := \frac{1}{q} ‖A_i x - y_i‖_Y^q`. -/
def blockPowerObj (prob : PartitionedLinearProblem X Y N_s) (q : ℝ) (i : Fin N_s) (x : X) : ℝ :=
  (1 / q) * ‖prob.A i x - prob.y i‖ ^ q
@[simp] theorem blockPowerObj_apply (prob : PartitionedLinearProblem X Y N_s) (q : ℝ)
    (i : Fin N_s) (x : X) : prob.blockPowerObj q i x = (1 / q) * ‖prob.A i x - prob.y i‖ ^ q := by
  rfl
theorem blockPowerObj_eq_powerDiscrepancyObjective (prob : PartitionedLinearProblem X Y N_s)
    (q : ℝ) (i : Fin N_s) (x : X) :
    prob.blockPowerObj q i x = powerDiscrepancyObjective (prob.A i) (prob.y i) q x := by
  rw [blockPowerObj_apply, powerDiscrepancyObjective_apply]
theorem blockPowerObj_nonneg (prob : PartitionedLinearProblem X Y N_s) {q : ℝ} (hq : 0 ≤ q)
    (i : Fin N_s) (x : X) : 0 ≤ prob.blockPowerObj q i x :=
  mul_nonneg (one_div_nonneg.2 hq) (Real.rpow_nonneg (norm_nonneg _) q)
theorem blockPowerObj_eq_zero_of_mem_solutionSet (prob : PartitionedLinearProblem X Y N_s)
    {q : ℝ} (hq : 0 < q) {x : X} (hx : x ∈ prob.solutionSet) (i : Fin N_s) :
    prob.blockPowerObj q i x = 0 := by
  rw [blockPowerObj_apply, hx i, sub_self, norm_zero, Real.zero_rpow hq.ne', mul_zero]

/-- The separable total `q`-power objective `f(x) := \sum_{i=1}^{N_s} f_i(x)`. -/
def totalPowerObj (prob : PartitionedLinearProblem X Y N_s) (q : ℝ) (x : X) : ℝ :=
  ∑ i : Fin N_s, prob.blockPowerObj q i x
@[simp] theorem totalPowerObj_apply (prob : PartitionedLinearProblem X Y N_s) (q : ℝ) (x : X) :
    prob.totalPowerObj q x = ∑ i : Fin N_s, prob.blockPowerObj q i x := by rfl
theorem totalPowerObj_nonneg (prob : PartitionedLinearProblem X Y N_s) {q : ℝ} (hq : 0 ≤ q)
    (x : X) : 0 ≤ prob.totalPowerObj q x :=
  Finset.sum_nonneg fun i _ ↦ prob.blockPowerObj_nonneg hq i x
theorem totalPowerObj_eq_zero_of_mem_solutionSet (prob : PartitionedLinearProblem X Y N_s)
    {q : ℝ} (hq : 0 < q) {x : X} (hx : x ∈ prob.solutionSet) : prob.totalPowerObj q x = 0 := by
  rw [totalPowerObj_apply]
  exact Finset.sum_eq_zero fun i _ ↦ prob.blockPowerObj_eq_zero_of_mem_solutionSet hq hx i

/-- Subdifferential decomposition: for `q > 1` and `y^* ∈ J_Y^q(A_i x - y_i)`,
`A_i^* y^* ∈ \partial f_i(x)`. -/
theorem comp_mem_subdifferential_blockPowerObj (prob : PartitionedLinearProblem X Y N_s)
    {q : ℝ} (hq : 1 < q) (i : Fin N_s) (x : X) {yStar : StrongDual ℝ Y}
    (hyStar : yStar ∈ dualitySetP q (prob.A i x - prob.y i)) :
    yStar.comp (prob.A i) ∈ TauCeti.subdifferential (dualEvalPairing X)
      (fun z : X ↦ ((prob.blockPowerObj q i z : ℝ) : EReal)) x := by
  have h_asplund := hyStar
  rw [asplund_dualitySetP_eq_subdifferential hq (prob.A i x - prob.y i),
    TauCeti.mem_subdifferential_coe_iff] at h_asplund
  rw [TauCeti.mem_subdifferential_coe_iff]; intro z
  have hz := h_asplund (prob.A i z - prob.y i)
  simp only [dualEvalPairing_apply, normPowerPotential_apply] at hz
  simp only [dualEvalPairing_apply, ContinuousLinearMap.comp_apply, blockPowerObj_apply]
  rwa [show prob.A i z - prob.y i - (prob.A i x - prob.y i) = prob.A i (z - x) by
    rw [map_sub]; abel] at hz

/-- On a smooth measurement space `Y` with `q > 1`, `A_i^* J_Y^q(A_i x - y_i) ∈ \partial f_i(x)`. -/
theorem comp_dualityMapP_mem_subdifferential_blockPowerObj [IsSmoothNorm Y]
    (prob : PartitionedLinearProblem X Y N_s) {q : ℝ} (hq : 1 < q) (i : Fin N_s) (x : X) :
    (dualityMapP q (prob.A i x - prob.y i)).comp (prob.A i) ∈
      TauCeti.subdifferential (dualEvalPairing X)
        (fun z : X ↦ ((prob.blockPowerObj q i z : ℝ) : EReal)) x :=
  prob.comp_mem_subdifferential_blockPowerObj hq i x
    (dualityMapP_mem_dualitySetP hq (prob.A i x - prob.y i))

/-- The combined adjoint linear map `(y_1^*, …, y_{N_s}^*) ↦ \sum_{i=1}^{N_s} A_i^* y_i^*`. -/
def adjointSumLM (prob : PartitionedLinearProblem X Y N_s) :
    (Fin N_s → StrongDual ℝ Y) →ₗ[ℝ] StrongDual ℝ X where
  toFun yStar := ∑ i : Fin N_s, (yStar i).comp (prob.A i)
  map_add' _ _ := by simp only [Pi.add_apply, ContinuousLinearMap.add_comp, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, ContinuousLinearMap.smul_comp, Finset.smul_sum, RingHom.id_apply]
@[simp] theorem adjointSumLM_apply (prob : PartitionedLinearProblem X Y N_s)
    (yStar : Fin N_s → StrongDual ℝ Y) :
    prob.adjointSumLM yStar = ∑ i : Fin N_s, (yStar i).comp (prob.A i) := by rfl

/-- The range `\mathrm{range}(A^*)` of the partitioned adjoint operator in `X^*`. -/
def adjointRange (prob : PartitionedLinearProblem X Y N_s) : Set (StrongDual ℝ X) :=
  Set.range (fun yStar : Fin N_s → StrongDual ℝ Y ↦ ∑ i : Fin N_s, (yStar i).comp (prob.A i))
theorem adjointRange_def (prob : PartitionedLinearProblem X Y N_s) :
    prob.adjointRange = Set.range (fun yStar : Fin N_s → StrongDual ℝ Y ↦
      ∑ i : Fin N_s, (yStar i).comp (prob.A i)) := by rfl
theorem adjointRange_eq_range_adjointSumLM (prob : PartitionedLinearProblem X Y N_s) :
    prob.adjointRange = (LinearMap.range prob.adjointSumLM : Set (StrongDual ℝ X)) := by rfl
theorem comp_mem_adjointRange (prob : PartitionedLinearProblem X Y N_s) (i : Fin N_s)
    (w : StrongDual ℝ Y) : w.comp (prob.A i) ∈ prob.adjointRange := by
  classical
  refine ⟨Pi.single i w, ?_⟩
  dsimp only; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
end PartitionedLinearProblem

/-! ### Banach-Space Stochastic Gradient Descent (Equation (11)) -/

private lemma sub_smul_comp_mem_closure_adjointRange {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N_s : ℕ} (prob : PartitionedLinearProblem X Y N_s) (i : Fin N_s) (μ : ℝ)
    {f : StrongDual ℝ X} (hf : f ∈ closure prob.adjointRange) (w : StrongDual ℝ Y) :
    f - μ • w.comp (prob.A i) ∈ closure prob.adjointRange := by
  let S : Submodule ℝ (StrongDual ℝ X) := (LinearMap.range prob.adjointSumLM).topologicalClosure
  have hS : (S : Set (StrongDual ℝ X)) = closure prob.adjointRange := by
    rw [prob.adjointRange_eq_range_adjointSumLM]; rfl
  change _ ∈ (S : Set (StrongDual ℝ X))
  have hfS : f ∈ S := by change f ∈ (S : Set (StrongDual ℝ X)); rwa [hS]
  have hgradS : w.comp (prob.A i) ∈ S := by
    change _ ∈ (S : Set (StrongDual ℝ X)); rw [hS]
    exact subset_closure (prob.comp_mem_adjointRange i w)
  exact S.sub_mem hfS (S.smul_mem μ hgradS)

section BanachSGDBasic

variable {X Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [IsSmoothNorm X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y] {N_s : ℕ}

/-- One step of Banach-space SGD (Equation (11)):
`x^{k+1} = J_{X^*}^{p^*}(J_X^p(x^k) - μ_{k+1} A_{i_k}^* J_Y^q(A_{i_k} x^k - y_{i_k}))`. -/
def banachSGDStep (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (i : Fin N_s) (μ : ℝ) (x : X) : X :=
  dualLandweberStep (dualityMapP p) (dualityMapPInv p) (dualityMapP q) (prob.A i) (prob.y i) μ x
theorem banachSGDStep_def (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (i : Fin N_s) (μ : ℝ) (x : X) : banachSGDStep p q prob i μ x =
      dualLandweberStep (dualityMapP p) (dualityMapPInv p) (dualityMapP q)
        (prob.A i) (prob.y i) μ x := by rfl
@[simp] theorem banachSGDStep_apply (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (i : Fin N_s) (μ : ℝ) (x : X) : banachSGDStep p q prob i μ x =
      dualityMapPInv p (dualityMapP p x -
        μ • (dualityMapP q (prob.A i x - prob.y i)).comp (prob.A i)) := by
  rw [banachSGDStep_def, dualLandweberStep_apply]

/-- The stochastic sequence of Banach SGD iterates `(x^k(ω))_{k ∈ ℕ}` (Equation (11)). -/
def banachSGDIter (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (x₀ : X) (μ : ℕ → ℝ) (idx : ℕ → Ω → Fin N_s) : ℕ → Ω → X
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦
      banachSGDStep p q prob (idx k ω) (μ (k + 1)) (banachSGDIter p q prob x₀ μ idx k ω)
@[simp] theorem banachSGDIter_zero (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (x₀ : X) (μ : ℕ → ℝ) (idx : ℕ → Ω → Fin N_s) (ω : Ω) :
    banachSGDIter p q prob x₀ μ idx 0 ω = x₀ := by rfl
@[simp] theorem banachSGDIter_succ (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (x₀ : X) (μ : ℕ → ℝ) (idx : ℕ → Ω → Fin N_s) (k : ℕ) (ω : Ω) :
    banachSGDIter p q prob x₀ μ idx (k + 1) ω =
      banachSGDStep p q prob (idx k ω) (μ (k + 1)) (banachSGDIter p q prob x₀ μ idx k ω) := by rfl

/-- Every exact solution `xStar ∈ prob.solutionSet` is a fixed point of `banachSGDStep`. -/
theorem banachSGDStep_eq_self_of_mem_solutionSet [StrictConvexSpace ℝ X] {p : ℝ} (hp : 1 < p)
    (q : ℝ) (prob : PartitionedLinearProblem X Y N_s) (i : Fin N_s) (μ : ℝ)
    {xStar : X} (hxStar : xStar ∈ prob.solutionSet) : banachSGDStep p q prob i μ xStar = xStar := by
  rw [banachSGDStep_def]
  refine dualLandweberStep_eq_self_of_grad_eq_zero hp (dualityMapP q) (prob.A i) (prob.y i) μ _ ?_
  rw [hxStar i, sub_self, dualityMapP_zero, ContinuousLinearMap.zero_comp]

/-- If `x₀ ∈ prob.solutionSet`, `banachSGDIter` remains at `x₀` for all `k` and `ω`. -/
theorem banachSGDIter_eq_of_mem_solutionSet [StrictConvexSpace ℝ X] {p : ℝ} (hp : 1 < p)
    (q : ℝ) (prob : PartitionedLinearProblem X Y N_s) {x₀ : X} (hx₀ : x₀ ∈ prob.solutionSet)
    (μ : ℕ → ℝ) (idx : ℕ → Ω → Fin N_s) (k : ℕ) (ω : Ω) :
    banachSGDIter p q prob x₀ μ idx k ω = x₀ := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [banachSGDIter_succ, ih, banachSGDStep_eq_self_of_mem_solutionSet hp q prob _ _ hx₀]

/-- Dual range invariance of one Banach SGD step under reflexivity. -/
theorem dualityMapP_banachSGDStep_mem_closure_adjointRange [StrictConvexSpace ℝ X]
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ X))
    {p : ℝ} (hp : 1 < p) (q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (i : Fin N_s) (μ : ℝ) {x : X} (hx : dualityMapP p x ∈ closure prob.adjointRange) :
    dualityMapP p (banachSGDStep p q prob i μ x) ∈ closure prob.adjointRange := by
  rw [banachSGDStep_apply, dualityMapP_dualityMapPInv h_refl hp]
  exact sub_smul_comp_mem_closure_adjointRange prob i μ hx _

/-- Dual range invariance of Banach SGD iterates under reflexivity. -/
theorem dualityMapP_banachSGDIter_mem_closure_adjointRange [StrictConvexSpace ℝ X]
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ X))
    {p : ℝ} (hp : 1 < p) (q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    {x₀ : X} (hx₀ : dualityMapP p x₀ ∈ closure prob.adjointRange)
    (μ : ℕ → ℝ) (idx : ℕ → Ω → Fin N_s) (k : ℕ) (ω : Ω) :
    dualityMapP p (banachSGDIter p q prob x₀ μ idx k ω) ∈ closure prob.adjointRange := by
  induction k with
  | zero => exact hx₀
  | succ _ ih => exact dualityMapP_banachSGDStep_mem_closure_adjointRange h_refl hp q prob _ _ ih

/-- Uniformly convex dual range invariance for one Banach SGD step (no reflexivity binder). -/
theorem dualityMapP_banachSGDStep_mem_closure_adjointRange_of_uniformConvex
    [CompleteSpace X] [UniformConvexSpace X] {p : ℝ} (hp : 1 < p) (q : ℝ)
    (prob : PartitionedLinearProblem X Y N_s) (i : Fin N_s) (μ : ℝ) {x : X}
    (hx : dualityMapP p x ∈ closure prob.adjointRange) :
    dualityMapP p (banachSGDStep p q prob i μ x) ∈ closure prob.adjointRange := by
  rw [banachSGDStep_apply, dualityMapP_dualityMapPInv_of_uniformConvex hp]
  exact sub_smul_comp_mem_closure_adjointRange prob i μ hx _

/-- Uniformly convex dual range invariance for all Banach SGD iterates. -/
theorem dualityMapP_banachSGDIter_mem_closure_adjointRange_of_uniformConvex
    [CompleteSpace X] [UniformConvexSpace X] {p : ℝ} (hp : 1 < p) (q : ℝ)
    (prob : PartitionedLinearProblem X Y N_s)
    {x₀ : X} (hx₀ : dualityMapP p x₀ ∈ closure prob.adjointRange)
    (μ : ℕ → ℝ) (idx : ℕ → Ω → Fin N_s) (k : ℕ) (ω : Ω) :
    dualityMapP p (banachSGDIter p q prob x₀ μ idx k ω) ∈ closure prob.adjointRange := by
  induction k with
  | zero => exact hx₀
  | succ _ ih =>
    exact dualityMapP_banachSGDStep_mem_closure_adjointRange_of_uniformConvex hp q _ _ _ ih
end BanachSGDBasic

/-- Dual norm bound `‖A_i^* J_Y^q(A_i u - y_i)‖_{X^*} ≤ L_{\max} ‖A_i u - y_i‖_Y^{q - 1}`. -/
theorem norm_comp_dualityMapP_le {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y] {N_s : ℕ} [NeZero N_s]
    {q : ℝ} (hq : 1 < q) (prob : PartitionedLinearProblem X Y N_s) (i : Fin N_s) (u : X) :
    ‖(dualityMapP q (prob.A i u - prob.y i)).comp (prob.A i)‖ ≤
      prob.maxOpNorm * ‖prob.A i u - prob.y i‖ ^ (q - 1) :=
  calc
    ‖(dualityMapP q (prob.A i u - prob.y i)).comp (prob.A i)‖
      ≤ ‖dualityMapP q (prob.A i u - prob.y i)‖ * ‖prob.A i‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖prob.A i‖ * ‖prob.A i u - prob.y i‖ ^ (q - 1) := by rw [norm_dualityMapP hq, mul_comm]
    _ ≤ prob.maxOpNorm * ‖prob.A i u - prob.y i‖ ^ (q - 1) :=
        mul_le_mul_of_nonneg_right (prob.norm_block_le_maxOpNorm i)
          (Real.rpow_nonneg (norm_nonneg _) _)

/-- For `p > 1` and `μ ≥ 0`,
`‖μ A_i^* J_Y^p(A_i u - y_i)‖_{X^*}^{p^*} ≤ μ^{p^*} L_{\max}^{p^*} ‖A_i u - y_i‖_Y^p`. -/
theorem norm_smul_comp_dualityMapP_rpow_conjExponent_le {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y]
    {N_s : ℕ} [NeZero N_s] {p : ℝ} (hp : 1 < p) (prob : PartitionedLinearProblem X Y N_s)
    (i : Fin N_s) {μ : ℝ} (hμ : 0 ≤ μ) (u : X) :
    ‖μ • (dualityMapP p (prob.A i u - prob.y i)).comp (prob.A i)‖ ^ conjExponent p ≤
      μ ^ conjExponent p * prob.maxOpNorm ^ conjExponent p * ‖prob.A i u - prob.y i‖ ^ p := by
  have hnorm_le : ‖μ • (dualityMapP p (prob.A i u - prob.y i)).comp (prob.A i)‖ ≤
      μ * (prob.maxOpNorm * ‖prob.A i u - prob.y i‖ ^ (p - 1)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left (norm_comp_dualityMapP_le hp prob i u) hμ
  have hexp : (p - 1) * conjExponent p = p := by
    rw [conjExponent_def, mul_div_cancel₀ _ (sub_pos.2 hp).ne']
  refine (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (conjExponent_pos hp).le).trans_eq ?_
  rw [Real.mul_rpow hμ (mul_nonneg prob.maxOpNorm_nonneg (Real.rpow_nonneg (norm_nonneg _) _)),
    Real.mul_rpow prob.maxOpNorm_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), hexp, mul_assoc]

/-! ### Dual `p^*`-Smoothness Derived from `p`-Convexity and One-Step Descent -/

/-- Dual `p^*`-smoothness derived from `p`-convexity (Xu–Roach duality inequality):
`Δ_p(u, J_{X^*}^{p^*}(J_X^p(u) - ξ)) ≤ (c_p^{-(p^* - 1)} / p^*) ‖ξ‖_{X^*}^{p^*}`. -/
theorem bregmanDist_dualityMapPInv_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [IsSmoothNorm X] {p c_p : ℝ} (hp : 1 < p)
    (hconv : IsPConvexWith X p c_p) (u : X) (ξ : StrongDual ℝ X) :
    bregmanDist p u (dualityMapPInv p (dualityMapP p u - ξ)) ≤
      (c_p ^ (-(conjExponent p - 1)) / conjExponent p) * ‖ξ‖ ^ conjExponent p := by
  have : UniformConvexSpace X := hconv.uniformConvexSpace hp
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < conjExponent p := conjExponent_pos hp
  have hc_pos : 0 < c_p := (isPConvexWith_iff.mp hconv).1
  set G : ℝ := c_p ^ (-(conjExponent p - 1))
  have hG_pos : 0 < G := Real.rpow_pos_of_pos hc_pos _
  set v : X := dualityMapPInv p (dualityMapP p u - ξ)
  have hv_dual : dualityMapP p v = dualityMapP p u - ξ :=
    dualityMapP_dualityMapPInv_of_uniformConvex hp _
  have hsum_breg : bregmanDist p u v + bregmanDist p v u ≤ ‖ξ‖ * ‖u - v‖ := by
    rw [← dualityMapP_sub_apply_sub p u v, hv_dual, sub_sub_cancel]
    exact le_of_abs_le (ξ.le_opNorm (u - v))
  have hge_vu : (c_p / p) * ‖u - v‖ ^ p ≤ bregmanDist p v u := by
    simpa only [norm_sub_rev] using hconv.bregmanDist_ge hp v u
  have hyoung := Real.geom_mean_le_arith_mean2_weighted
    (one_div_nonneg.2 hp_pos.le) (one_div_nonneg.2 hq_pos.le)
    (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg (u - v)) p))
    (mul_nonneg hG_pos.le (Real.rpow_nonneg (norm_nonneg ξ) (conjExponent p)))
    (one_div_add_one_div_conjExponent hp)
  have hcG : c_p ^ (1 / p) * G ^ (1 / conjExponent p) = 1 := by
    dsimp [G]; rw [← Real.rpow_mul hc_pos.le, ← Real.rpow_add hc_pos]
    have hexp : 1 / p + -(conjExponent p - 1) * (1 / conjExponent p) = 0 := by
      have h1 := one_div_add_one_div_conjExponent hp
      field_simp [hp_pos.ne', hq_pos.ne'] at h1 ⊢; linarith
    rw [hexp, Real.rpow_zero]
  have hprod_eq :
      (c_p * ‖u - v‖ ^ p) ^ (1 / p) * (G * ‖ξ‖ ^ conjExponent p) ^ (1 / conjExponent p) =
        ‖ξ‖ * ‖u - v‖ := by
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
      Real.mul_rpow hG_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    calc
      c_p ^ (1 / p) * ‖u - v‖ * (G ^ (1 / conjExponent p) * ‖ξ‖)
        = (c_p ^ (1 / p) * G ^ (1 / conjExponent p)) * (‖ξ‖ * ‖u - v‖) := by ring
      _ = ‖ξ‖ * ‖u - v‖ := by rw [hcG, one_mul]
  have hrhs_eq :
      1 / p * (c_p * ‖u - v‖ ^ p) + 1 / conjExponent p * (G * ‖ξ‖ ^ conjExponent p) =
        (c_p / p) * ‖u - v‖ ^ p + (G / conjExponent p) * ‖ξ‖ ^ conjExponent p := by ring
  rw [hprod_eq, hrhs_eq] at hyoung; linarith

/-- One-step deterministic Bregman descent inequality for Banach SGD. -/
theorem bregmanDist_banachSGDStep_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [IsSmoothNorm X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [IsSmoothNorm Y] {N_s : ℕ} [NeZero N_s] {p c_p : ℝ} (hp : 1 < p)
    (hconv : IsPConvexWith X p c_p) (prob : PartitionedLinearProblem X Y N_s)
    {xStar : X} (hxStar : xStar ∈ prob.solutionSet) (i : Fin N_s) {μ : ℝ} (hμ : 0 ≤ μ)
    (x : X) :
    bregmanDist p xStar (banachSGDStep p p prob i μ x) ≤
      bregmanDist p xStar x -
        μ * (1 - (c_p ^ (-(conjExponent p - 1)) / conjExponent p) *
          prob.maxOpNorm ^ conjExponent p * μ ^ (conjExponent p - 1)) *
          ‖prob.A i x - prob.y i‖ ^ p := by
  have : UniformConvexSpace X := hconv.uniformConvexSpace hp
  have hq_pos : 0 < conjExponent p := conjExponent_pos hp
  have hc_pos : 0 < c_p := (isPConvexWith_iff.mp hconv).1
  set G : ℝ := c_p ^ (-(conjExponent p - 1))
  have hG_pos : 0 < G := Real.rpow_pos_of_pos hc_pos _
  set ξ : StrongDual ℝ X := μ • (dualityMapP p (prob.A i x - prob.y i)).comp (prob.A i)
  set x' : X := banachSGDStep p p prob i μ x
  have h3 := bregmanDist_three_point p xStar x x'
  have hx'_dual : dualityMapP p x' = dualityMapP p x - ξ := by
    dsimp [x', ξ]; rw [banachSGDStep_apply, dualityMapP_dualityMapPInv_of_uniformConvex hp]
  have hdiff : (dualityMapP p x - dualityMapP p x') (x - xStar) =
      μ * ‖prob.A i x - prob.y i‖ ^ p := by
    rw [hx'_dual, sub_sub_cancel]; dsimp [ξ]
    rw [smul_apply, ContinuousLinearMap.comp_apply, map_sub, hxStar i, smul_eq_mul,
      dualityMapP_apply_self hp (prob.A i x - prob.y i)]
  have hstep : bregmanDist p x x' ≤
      (G / conjExponent p) * μ ^ conjExponent p * prob.maxOpNorm ^ conjExponent p *
        ‖prob.A i x - prob.y i‖ ^ p :=
    calc
      bregmanDist p x x' ≤ (G / conjExponent p) * ‖ξ‖ ^ conjExponent p := by
          dsimp [x', ξ]; rw [banachSGDStep_apply]
          exact bregmanDist_dualityMapPInv_sub_le hp hconv x _
      _ ≤ (G / conjExponent p) * (μ ^ conjExponent p * prob.maxOpNorm ^ conjExponent p *
            ‖prob.A i x - prob.y i‖ ^ p) :=
          mul_le_mul_of_nonneg_left
            (norm_smul_comp_dualityMapP_rpow_conjExponent_le hp prob i hμ x)
            (div_nonneg hG_pos.le hq_pos.le)
      _ = _ := by ring
  have hμ_split : μ ^ conjExponent p = μ * μ ^ (conjExponent p - 1) := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · rw [Real.zero_rpow hq_pos.ne', zero_mul]
    · conv_lhs => rw [show conjExponent p = 1 + (conjExponent p - 1) by ring]
      rw [Real.rpow_add hμ_pos, Real.rpow_one]
  rw [hμ_split] at hstep
  have hring :
      (G / conjExponent p) * (μ * μ ^ (conjExponent p - 1)) * prob.maxOpNorm ^ conjExponent p *
          ‖prob.A i x - prob.y i‖ ^ p =
        μ * ((G / conjExponent p) * prob.maxOpNorm ^ conjExponent p * μ ^ (conjExponent p - 1)) *
          ‖prob.A i x - prob.y i‖ ^ p := by ring
  rw [hring] at hstep; linarith

/-- Norm-to-norm continuity of the `p`-duality map `J_X^p : X → X^*` on a uniformly smooth Banach
space `X` for `1 < p`. -/
theorem continuous_dualityMapP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [IsUniformlySmooth X] {p : ℝ} (hp : 1 < p) :
    Continuous (dualityMapP (E := X) p) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx; rw [Metric.continuousAt_iff]
    intro ε hε
    have hp1_pos : 0 < p - 1 := sub_pos.2 hp
    refine ⟨ε ^ (1 / (p - 1)), Real.rpow_pos_of_pos hε _, fun y hy ↦ ?_⟩
    rw [dualityMapP_zero, dist_zero_right, norm_dualityMapP hp y]
    rw [dist_zero_right] at hy
    calc
      ‖y‖ ^ (p - 1) < (ε ^ (1 / (p - 1))) ^ (p - 1) :=
        Real.rpow_lt_rpow (norm_nonneg y) hy hp1_pos
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
  · rw [show dualityMapP (E := X) p =
      fun y : X ↦ ‖y‖ ^ (p - 2) • dualityMap ℝ y from funext (dualityMapP_def p)]
    exact (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))).smul
      continuous_dualityMap.continuousAt

/-! ### Finite-History Representation and I.I.D. Uniform Expectation Identity -/

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section BanachSGDPath
variable {X Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [IsSmoothNorm X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y] {N_s : ℕ}

/-- Deterministic path representation of the `k`-th Banach SGD iterate from a finite block
history `π : Fin k → Fin N_s`. -/
def banachSGDPath (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (x₀ : X) (μ : ℕ → ℝ) : (k : ℕ) → (Fin k → Fin N_s) → X
  | 0, _ => x₀
  | k + 1, π => banachSGDStep p q prob (π ⟨k, Nat.lt_succ_self k⟩) (μ (k + 1))
      (banachSGDPath p q prob x₀ μ k (fun j ↦ π j.castSucc))

@[simp] theorem banachSGDPath_zero (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (x₀ : X) (μ : ℕ → ℝ) (π : Fin 0 → Fin N_s) :
    banachSGDPath p q prob x₀ μ 0 π = x₀ := by rfl

@[simp] theorem banachSGDPath_succ (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (x₀ : X) (μ : ℕ → ℝ) (k : ℕ) (π : Fin (k + 1) → Fin N_s) :
    banachSGDPath p q prob x₀ μ (k + 1) π =
      banachSGDStep p q prob (π ⟨k, Nat.lt_succ_self k⟩) (μ (k + 1))
        (banachSGDPath p q prob x₀ μ k (fun j ↦ π j.castSucc)) := by rfl

/-- The stochastic iterate `banachSGDIter p q prob x₀ μ idx k ω` depends only on the finite
sampling history `fun j : Fin k ↦ idx j.1 ω`. -/
theorem banachSGDIter_eq_banachSGDPath (p q : ℝ) (prob : PartitionedLinearProblem X Y N_s)
    (x₀ : X) (μ : ℕ → ℝ) (idx : ℕ → Ω → Fin N_s) (k : ℕ) (ω : Ω) :
    banachSGDIter p q prob x₀ μ idx k ω =
      banachSGDPath p q prob x₀ μ k (fun j : Fin k ↦ idx j.1 ω) := by
  induction k with
  | zero => rfl
  | succ m ih => rw [banachSGDIter_succ, banachSGDPath_succ, ih]; rfl
end BanachSGDPath

private lemma comp_hist_eq_sum_indicator {Ω : Type*} {N_s k : ℕ} (hist : Ω → Fin k → Fin N_s)
    (G : (Fin k → Fin N_s) → ℝ) :
    (fun ω ↦ G (hist ω)) =
      fun ω ↦ ∑ π : Fin k → Fin N_s, (hist ⁻¹' {π}).indicator (fun _ ↦ G π) ω := by
  ext ω; classical
  rw [Finset.sum_eq_single (hist ω)]
  · simp
  · intro π _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

section FiniteHist
variable {Ω : Type*} [MeasurableSpace Ω] {N_s : ℕ}

private lemma measurable_hist {idx : ℕ → Ω → Fin N_s} (h_meas : ∀ k, Measurable (idx k)) (k : ℕ) :
    Measurable (fun ω (j : Fin k) ↦ idx j.1 ω) := measurable_pi_iff.mpr fun j ↦ h_meas j.1

private lemma measurableSet_singleton_fin_pi {k : ℕ} (π : Fin k → Fin N_s) :
    MeasurableSet ({π} : Set (Fin k → Fin N_s)) := by
  rw [show ({π} : Set (Fin k → Fin N_s)) = Set.univ.pi (fun j ↦ {π j}) by ext f; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (π j)

private lemma integrable_comp_hist (P : Measure Ω) [IsFiniteMeasure P]
    {idx : ℕ → Ω → Fin N_s} (h_meas : ∀ k, Measurable (idx k))
    (k : ℕ) (G : (Fin k → Fin N_s) → ℝ) :
    Integrable (fun ω ↦ G (fun j : Fin k ↦ idx j.1 ω)) P := by
  rw [comp_hist_eq_sum_indicator (fun ω (j : Fin k) ↦ idx j.1 ω) G]
  exact integrable_finset_sum_real Finset.univ fun π _ ↦
    (integrable_const (G π)).indicator
      (measurable_hist h_meas k (measurableSet_singleton_fin_pi π))

private lemma integral_comp_hist_eq_sum (P : Measure Ω) [IsFiniteMeasure P]
    {idx : ℕ → Ω → Fin N_s} (h_meas : ∀ k, Measurable (idx k))
    (k : ℕ) (G : (Fin k → Fin N_s) → ℝ) :
    (∫ ω, G (fun j : Fin k ↦ idx j.1 ω) ∂P) =
      ∑ π : Fin k → Fin N_s, P.real ((fun ω (j : Fin k) ↦ idx j.1 ω) ⁻¹' {π}) * G π := by
  have hhist := measurable_hist h_meas k
  rw [comp_hist_eq_sum_indicator (fun ω (j : Fin k) ↦ idx j.1 ω) G, integral_finset_sum_real]
  · refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [integral_indicator_const _ (hhist (measurableSet_singleton_fin_pi π)), smul_eq_mul]
  · exact fun π _ ↦ (integrable_const (G π)).indicator (hhist (measurableSet_singleton_fin_pi π))

private lemma integrable_comp_hist_idx (P : Measure Ω) [IsFiniteMeasure P]
    {idx : ℕ → Ω → Fin N_s} (h_meas : ∀ k, Measurable (idx k))
    (k : ℕ) (F : (Fin k → Fin N_s) → Fin N_s → ℝ) :
    Integrable (fun ω ↦ F (fun j : Fin k ↦ idx j.1 ω) (idx k ω)) P :=
  integrable_comp_hist P h_meas (k + 1)
    (fun π ↦ F (fun j : Fin k ↦ π j.castSucc) (π ⟨k, Nat.lt_succ_self k⟩))

private lemma integral_comp_hist_idx_eq_avg (P : Measure Ω) [IsProbabilityMeasure P]
    {idx : ℕ → Ω → Fin N_s} (h_meas : ∀ k, Measurable (idx k)) (h_indep : iIndepFun idx P)
    (h_unif : ∀ k (i : Fin N_s), P (idx k ⁻¹' {i}) = (N_s : ENNReal)⁻¹)
    (k : ℕ) (F : (Fin k → Fin N_s) → Fin N_s → ℝ) :
    (∫ ω, F (fun j : Fin k ↦ idx j.1 ω) (idx k ω) ∂P) =
      (N_s : ℝ)⁻¹ * ∑ i : Fin N_s, ∫ ω, F (fun j : Fin k ↦ idx j.1 ω) i ∂P := by
  let hist : Ω → Fin k → Fin N_s := fun ω j ↦ idx j.1 ω
  have hhist := measurable_hist h_meas k
  have hindFun : IndepFun hist (idx k) P :=
    (h_indep.indepFun_finset (Finset.range k) {k}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) h_meas).comp
      (measurable_pi_iff.mpr fun j : Fin k ↦ measurable_pi_apply
        (⟨j.1, Finset.mem_range.mpr j.2⟩ : Finset.range k))
      (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ)))
  have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp hindFun
  have hsum_eq : (fun ω ↦ F (hist ω) (idx k ω)) = fun ω ↦ ∑ i : Fin N_s,
      ∑ π : Fin k → Fin N_s, ((hist ⁻¹' {π}) ∩ (idx k ⁻¹' {i})).indicator (fun _ ↦ F π i) ω := by
    ext ω; classical
    rw [Finset.sum_eq_single (idx k ω)]
    · rw [Finset.sum_eq_single (hist ω)]
      · simp
      · intro π _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro i _ hne
      exact Finset.sum_eq_zero fun π _ ↦ by simp [Set.indicator_of_notMem, Ne.symm hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hint : ∀ i π,
      Integrable (((hist ⁻¹' {π}) ∩ (idx k ⁻¹' {i})).indicator (fun _ ↦ F π i)) P := fun i π ↦
    (integrable_const (F π i)).indicator
      ((hhist (measurableSet_singleton_fin_pi π)).inter (h_meas k (measurableSet_singleton i)))
  rw [hsum_eq, integral_finset_sum_real Finset.univ (fun i _ ↦
    integrable_finset_sum_real Finset.univ (fun π _ ↦ hint i π))]
  have hterm : ∀ i : Fin N_s,
      (∫ ω, (∑ π : Fin k → Fin N_s,
        ((hist ⁻¹' {π}) ∩ (idx k ⁻¹' {i})).indicator (fun _ ↦ F π i) ω) ∂P) =
      (N_s : ℝ)⁻¹ * ∫ ω, F (hist ω) i ∂P := by
    intro i
    rw [integral_finset_sum_real Finset.univ (fun π _ ↦ hint i π),
      integral_comp_hist_eq_sum P h_meas k (fun π ↦ F π i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [integral_indicator_const _ ((hhist (measurableSet_singleton_fin_pi π)).inter
      (h_meas k (measurableSet_singleton i))), smul_eq_mul]
    have hreal : P.real (hist ⁻¹' {π} ∩ idx k ⁻¹' {i}) = P.real (hist ⁻¹' {π}) * (N_s : ℝ)⁻¹ := by
      rw [Measure.real, hind {π} {i} (measurableSet_singleton_fin_pi π)
        (measurableSet_singleton i), h_unif k i, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Measure.real]
    rw [hreal]; ring
  simp_rw [hterm]; rw [← Finset.mul_sum]
end FiniteHist

/-! ### Theorem 4.1: Almost-Sure and Expectation Convergence of Banach SGD -/

private lemma exists_stepSize_threshold {p c_p L : ℝ} (hp : 1 < p)
    {μ : ℕ → ℝ} (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hμ_sum : Summable (fun k ↦ (μ k) ^ conjExponent p)) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      (c_p ^ (-(conjExponent p - 1)) / conjExponent p) * L ^ conjExponent p *
        (μ (k + 1)) ^ (conjExponent p - 1) ≤ 1 / 2 := by
  have hq_pos : 0 < conjExponent p := conjExponent_pos hp
  have hq1_pos : 0 < conjExponent p - 1 := sub_pos.2 (one_lt_conjExponent hp)
  have hμ_zero : Tendsto μ atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ (1 / conjExponent p)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.2 hq_pos.le)
    have hc := (hcont.tendsto 0).comp hμ_sum.tendsto_atTop_zero
    simp only [Function.comp_def, Real.zero_rpow (one_div_pos.2 hq_pos).ne'] at hc
    exact hc.congr fun k ↦ by
      rw [← Real.rpow_mul (hμ_nonneg k), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hpow_zero : Tendsto (fun k ↦ (μ (k + 1)) ^ (conjExponent p - 1)) atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ (conjExponent p - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hq1_pos.le
    have hc := (hcont.tendsto 0).comp (hμ_zero.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Real.zero_rpow hq1_pos.ne'] using hc
  have hscaled : Tendsto (fun k ↦
      (c_p ^ (-(conjExponent p - 1)) / conjExponent p) * L ^ conjExponent p *
        (μ (k + 1)) ^ (conjExponent p - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      hpow_zero.const_mul ((c_p ^ (-(conjExponent p - 1)) / conjExponent p) * L ^ conjExponent p)
  obtain ⟨K₀, hK₀⟩ :=
    (hscaled.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  exact ⟨K₀, fun k hk ↦ (hK₀ k hk).le⟩

private lemma bregmanDist_banachSGDIter_succ_add_le {X Y Ω : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [IsSmoothNorm X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] [IsSmoothNorm Y] {N_s : ℕ} [NeZero N_s] {p c_p : ℝ} (hp : 1 < p)
    (hconv : IsPConvexWith X p c_p) (prob : PartitionedLinearProblem X Y N_s)
    {xStar : X} (hxStar : xStar ∈ prob.solutionSet) (x₀ : X) {μ : ℕ → ℝ}
    (hμ_nonneg : ∀ k, 0 ≤ μ k) (idx : ℕ → Ω → Fin N_s) {k : ℕ}
    (hcap : (c_p ^ (-(conjExponent p - 1)) / conjExponent p) *
      prob.maxOpNorm ^ conjExponent p * (μ (k + 1)) ^ (conjExponent p - 1) ≤ 1 / 2) (ω : Ω) :
    bregmanDist p xStar (banachSGDIter p p prob x₀ μ idx (k + 1) ω) +
      (1 / 2) * μ (k + 1) *
        ‖prob.A (idx k ω) (banachSGDIter p p prob x₀ μ idx k ω) - prob.y (idx k ω)‖ ^ p ≤
      bregmanDist p xStar (banachSGDIter p p prob x₀ μ idx k ω) := by
  rw [banachSGDIter_succ]
  set u := banachSGDIter p p prob x₀ μ idx k ω
  set c : ℝ := (c_p ^ (-(conjExponent p - 1)) / conjExponent p) *
    prob.maxOpNorm ^ conjExponent p * (μ (k + 1)) ^ (conjExponent p - 1)
  have hle := bregmanDist_banachSGDStep_le hp hconv prob hxStar (idx k ω) (hμ_nonneg (k + 1)) u
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - c by linarith) (hμ_nonneg (k + 1)))
    (Real.rpow_nonneg (norm_nonneg (prob.A (idx k ω) u - prob.y (idx k ω))) p)
  linarith

private lemma abs_dualityMapP_sub_apply_le {X Y Ω : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [IsSmoothNorm X] [UniformConvexSpace X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y]
    {N_s : ℕ} {p : ℝ} (hp : 1 < p) (prob : PartitionedLinearProblem X Y N_s)
    {xStar : X} (hxStar : xStar ∈ prob.solutionSet) (x₀ : X) {μ : ℕ → ℝ}
    (hμ_nonneg : ∀ k, 0 ≤ μ k) (idx : ℕ → Ω → Fin N_s) (ω : Ω) {a b : ℕ} (hab : a ≤ b) (v : X)
    (hmin : ∀ j ∈ Finset.Ico a b,
      (∑ i : Fin N_s, ‖prob.A i v - prob.y i‖ ^ p) ≤
        ∑ i : Fin N_s, ‖prob.A i (banachSGDIter p p prob x₀ μ idx j ω) - prob.y i‖ ^ p) :
    |(dualityMapP p (banachSGDIter p p prob x₀ μ idx b ω) -
        dualityMapP p (banachSGDIter p p prob x₀ μ idx a ω)) (v - xStar)| ≤
      ∑ j ∈ Finset.Ico a b, μ (j + 1) * ∑ i : Fin N_s,
        ‖prob.A i (banachSGDIter p p prob x₀ μ idx j ω) - prob.y i‖ ^ p := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  let u : ℕ → X := fun k ↦ banachSGDIter p p prob x₀ μ idx k ω
  let R : X → ℝ := fun z ↦ ∑ i : Fin N_s, ‖prob.A i z - prob.y i‖ ^ p
  have htel : ∀ m, a ≤ m →
      (dualityMapP p (u m) - dualityMapP p (u a)) (v - xStar) =
        - ∑ j ∈ Finset.Ico a m, μ (j + 1) *
          dualityMapP p (prob.A (idx j ω) (u j) - prob.y (idx j ω))
            (prob.A (idx j ω) v - prob.y (idx j ω)) := by
    intro m ham
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hstep : dualityMapP p (u (m + 1)) - dualityMapP p (u m) =
          -(μ (m + 1) • (dualityMapP p
            (prob.A (idx m ω) (u m) - prob.y (idx m ω))).comp (prob.A (idx m ω))) := by
        change dualityMapP p (banachSGDStep p p prob (idx m ω) (μ (m + 1)) (u m)) -
          dualityMapP p (u m) = _
        rw [banachSGDStep_apply, dualityMapP_dualityMapPInv_of_uniformConvex hp]; abel
      have hsplit : (dualityMapP p (u (m + 1)) - dualityMapP p (u a)) (v - xStar) =
          (dualityMapP p (u (m + 1)) - dualityMapP p (u m)) (v - xStar) +
          (dualityMapP p (u m) - dualityMapP p (u a)) (v - xStar) := by simp
      rw [hsplit, hstep, ih, Finset.sum_Ico_succ_top hm]
      simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, hxStar (idx m ω),
        smul_eq_mul]
      ring
  rw [htel b hab, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hμ_nonneg (j + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (hμ_nonneg (j + 1))
  set i : Fin N_s := idx j ω
  have h1 : |dualityMapP p (prob.A i (u j) - prob.y i) (prob.A i v - prob.y i)| ≤
      ‖prob.A i (u j) - prob.y i‖ ^ (p - 1) * ‖prob.A i v - prob.y i‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [norm_dualityMapP hp])
  have hR_nn : 0 ≤ R (u j) := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hle_uj : ‖prob.A i (u j) - prob.y i‖ ^ p ≤ R (u j) :=
    Finset.single_le_sum (f := fun l : Fin N_s ↦ ‖prob.A l (u j) - prob.y l‖ ^ p)
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ i)
  have hle_v : ‖prob.A i v - prob.y i‖ ^ p ≤ R (u j) :=
    (Finset.single_le_sum (f := fun l : Fin N_s ↦ ‖prob.A l v - prob.y l‖ ^ p)
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ i)).trans (hmin j hj)
  have hfac1 : ‖prob.A i (u j) - prob.y i‖ ^ (p - 1) ≤ (R (u j)) ^ ((p - 1) / p) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hle_uj
      (div_nonneg (sub_nonneg.2 hp.le) hp_pos.le)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne'] at hpow
  have hfac2 : ‖prob.A i v - prob.y i‖ ≤ (R (u j)) ^ (1 / p) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hle_v
      (one_div_nonneg.2 hp_pos.le)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
  have hprod_R : (R (u j)) ^ ((p - 1) / p) * (R (u j)) ^ (1 / p) = R (u j) := by
    rcases eq_or_lt_of_le hR_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (div_pos (sub_pos.2 hp) hp_pos).ne', zero_mul]
    · rw [← Real.rpow_add hpos,
        show (p - 1) / p + 1 / p = 1 by field_simp [hp_pos.ne']; ring, Real.rpow_one]
  exact h1.trans ((mul_le_mul hfac1 hfac2 (norm_nonneg _) (Real.rpow_nonneg hR_nn _)).trans_eq
    hprod_R)

private lemma exists_tendsto_mem_solutionSet_of_summable_path {X Y Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y]
    {N_s : ℕ} {p c_p : ℝ} (hp : 1 < p) (hconv : IsPConvexWith X p c_p)
    (prob : PartitionedLinearProblem X Y N_s) {xStar : X} (hxStar : xStar ∈ prob.solutionSet)
    (x₀ : X) {μ : ℕ → ℝ} (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_div : ¬ Summable μ)
    (idx : ℕ → Ω → Fin N_s) (ω : Ω) {K₀ : ℕ}
    (hmono : ∀ k ≥ K₀,
      bregmanDist p xStar (banachSGDIter p p prob x₀ μ idx (k + 1) ω) ≤
        bregmanDist p xStar (banachSGDIter p p prob x₀ μ idx k ω))
    (hsum_ω : Summable (fun k ↦ μ (k + 1) *
      ∑ i : Fin N_s, ‖prob.A i (banachSGDIter p p prob x₀ μ idx k ω) - prob.y i‖ ^ p)) :
    ∃ xBar ∈ prob.solutionSet,
      Tendsto (fun k ↦ banachSGDIter p p prob x₀ μ idx k ω) atTop (𝓝 xBar) := by
  have : UniformConvexSpace X := hconv.uniformConvexSpace hp
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hc_pos : 0 < c_p := (isPConvexWith_iff.mp hconv).1
  let u : ℕ → X := fun k ↦ banachSGDIter p p prob x₀ μ idx k ω
  let R : X → ℝ := fun z ↦ ∑ i : Fin N_s, ‖prob.A i z - prob.y i‖ ^ p
  let a : ℕ → ℝ := fun k ↦ μ (k + 1) * R (u k)
  have hsum_a : Summable a := hsum_ω
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg (hμ_nonneg (k + 1)) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have hanti : Antitone (fun m ↦ bregmanDist p xStar (u (K₀ + m))) :=
    antitone_nat_of_succ_le fun m ↦ hmono (K₀ + m) (Nat.le_add_right K₀ m)
  have hbdd : BddBelow (Set.range (fun m ↦ bregmanDist p xStar (u (K₀ + m)))) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact bregmanDist_nonneg hp xStar _⟩
  set d : ℝ := ⨅ m, bregmanDist p xStar (u (K₀ + m))
  have hd_tend : Tendsto (fun k ↦ bregmanDist p xStar (u k)) atTop (𝓝 d) :=
    (tendsto_add_atTop_iff_nat K₀).mp
      (by simpa only [Nat.add_comm] using tendsto_atTop_ciInf hanti hbdd)
  have hd_le : ∀ k ≥ K₀, d ≤ bregmanDist p xStar (u k) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact ciInf_le hbdd m
  have hmono_le : ∀ {m l : ℕ}, K₀ ≤ m → m ≤ l →
      bregmanDist p xStar (u l) ≤ bregmanDist p xStar (u m) := by
    intro m l hm hml
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hml
    simpa only [Nat.add_assoc] using hanti (Nat.le_add_right m' d')
  let tail : ℕ → ℝ := fun n ↦ (∑' j, a j) - ∑ j ∈ Finset.range n, a j
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' j, a j)).sub hsum_a.hasSum.tendsto_sum_nat
  have hIco_le : ∀ {n l : ℕ}, n ≤ l → (∑ j ∈ Finset.Ico n l, a j) ≤ tail n := by
    intro n l hnl
    rw [show (∑ j ∈ Finset.Ico n l, a j) =
      (∑ j ∈ Finset.range l, a j) - ∑ j ∈ Finset.range n, a j by
        rw [← Finset.sum_range_add_sum_Ico a hnl]; ring]
    exact sub_le_sub_right (hsum_a.sum_le_tsum (Finset.range l) fun j _ ↦ ha_nn j) _
  let E : ℕ → ℝ := fun n ↦ (bregmanDist p xStar (u n) - d) + tail n
  have hE_tend : Tendsto E atTop (𝓝 0) := by
    simpa only [sub_self, add_zero] using (hd_tend.sub (tendsto_const_nhds (x := d))).add htail_tend
  have hbound_tend : Tendsto (fun n ↦ 2 * ((p / c_p) * E n) ^ (1 / p)) atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ (1 / p)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.2 hp_pos.le)
    have hmul : Tendsto (fun n ↦ (p / c_p) * E n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hE_tend.const_mul (p / c_p)
    have hrpow : Tendsto (fun n ↦ ((p / c_p) * E n) ^ (1 / p)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.2 hp_pos).ne'] using
        (hcont.tendsto 0).comp hmul
    simpa only [mul_zero] using hrpow.const_mul 2
  have hdist_le : ∀ {n l : ℕ}, K₀ ≤ n → n ≤ l →
      dist (u n) (u l) ≤ 2 * ((p / c_p) * E n) ^ (1 / p) := by
    intro n l hn hnl
    obtain ⟨jStar, hjStar_mem, hjStar_min⟩ :=
      Finset.exists_min_image (Finset.Icc n l) (fun j ↦ R (u j)) ⟨n, Finset.left_mem_Icc.mpr hnl⟩
    have hnj : n ≤ jStar := (Finset.mem_Icc.mp hjStar_mem).1
    have hjl : jStar ≤ l := (Finset.mem_Icc.mp hjStar_mem).2
    have hbreg_jn : bregmanDist p (u jStar) (u n) ≤ E n := by
      have h3 := bregmanDist_three_point p xStar (u jStar) (u n)
      have habs := abs_dualityMapP_sub_apply_le hp prob hxStar x₀ hμ_nonneg idx ω hnj (u jStar)
        fun j hj ↦ hjStar_min j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
          (Finset.mem_Ico.mp hj).2.le.trans hjl⟩)
      have hsum_le : (∑ j ∈ Finset.Ico n jStar, a j) ≤ tail n :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hjl)
          fun j _ _ ↦ ha_nn j).trans (hIco_le hnl)
      have hle_abs :=
        le_abs_self ((dualityMapP p (u jStar) - dualityMapP p (u n)) (u jStar - xStar))
      have hd_j := hd_le jStar (hn.trans hnj)
      dsimp [E]; linarith
    have hbreg_jl : bregmanDist p (u jStar) (u l) ≤ E n := by
      have h3 := bregmanDist_three_point p xStar (u jStar) (u l)
      have habs := abs_dualityMapP_sub_apply_le hp prob hxStar x₀ hμ_nonneg idx ω hjl (u jStar)
        fun j hj ↦ hjStar_min j (Finset.mem_Icc.mpr ⟨hnj.trans (Finset.mem_Ico.mp hj).1,
          (Finset.mem_Ico.mp hj).2.le⟩)
      have hsum_le : (∑ j ∈ Finset.Ico jStar l, a j) ≤ tail n :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hnj)
          fun j _ _ ↦ ha_nn j).trans (hIco_le hnl)
      have hneg_le : (dualityMapP p (u jStar) - dualityMapP p (u l)) (u jStar - xStar) ≤
          |(dualityMapP p (u l) - dualityMapP p (u jStar)) (u jStar - xStar)| := by
        rw [show (dualityMapP p (u jStar) - dualityMapP p (u l)) (u jStar - xStar) =
          -((dualityMapP p (u l) - dualityMapP p (u jStar)) (u jStar - xStar)) by simp]
        exact neg_le_abs _
      have hmono_jl := hmono_le (hn.trans hnj) hjl
      have hd_n := hd_le n hn
      dsimp [E]; linarith
    have hnorm_of_breg : ∀ {z : X}, bregmanDist p (u jStar) z ≤ E n →
        ‖u jStar - z‖ ≤ ((p / c_p) * E n) ^ (1 / p) := by
      intro z hz
      have hpow : ‖u jStar - z‖ ^ p ≤ (p / c_p) * E n := by
        have hmul := mul_le_mul_of_nonneg_left ((hconv.bregmanDist_ge hp (u jStar) z).trans hz)
          (div_nonneg hp_pos.le hc_pos.le)
        rwa [show (p / c_p) * (c_p / p * ‖u jStar - z‖ ^ p) = ‖u jStar - z‖ ^ p by
          field_simp [hp_pos.ne', hc_pos.ne']] at hmul
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow
        (one_div_nonneg.2 hp_pos.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    rw [dist_eq_norm]
    calc ‖u n - u l‖ = ‖(u n - u jStar) + (u jStar - u l)‖ := by abel_nf
      _ ≤ ‖u jStar - u n‖ + ‖u jStar - u l‖ := by rw [← norm_sub_rev (u n)]; exact norm_add_le _ _
      _ ≤ 2 * ((p / c_p) * E n) ^ (1 / p) := by
          linarith [hnorm_of_breg hbreg_jn, hnorm_of_breg hbreg_jl]
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := (hbound_tend.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max K₀ N₁, fun m hm l hl ↦ ?_⟩
    rcases le_total m l with hml | hlm
    · exact (hdist_le (le_of_max_le_left hm) hml).trans_lt (hN₁ m (le_of_max_le_right hm))
    · rw [dist_comm]
      exact (hdist_le (le_of_max_le_left hl) hlm).trans_lt (hN₁ l (le_of_max_le_right hl))
  obtain ⟨xBar, hxBar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hR_cont : Continuous R := continuous_finset_sum_real Finset.univ fun i _ ↦
    (((prob.A i).continuous.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hR_zero : R xBar = 0 := by
    by_contra hne
    have hR_pos : 0 < R xBar := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Ne.symm hne)
    obtain ⟨N, hN⟩ := (((hR_cont.tendsto xBar).comp hxBar).eventually
      (Ioi_mem_nhds (half_lt_self hR_pos))).exists_forall_of_atTop
    have hμ_shift : Summable (fun k ↦ (R xBar / 2) * μ (k + N + 1)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (half_pos hR_pos).le (hμ_nonneg _)) (fun k ↦ ?_)
        ((summable_nat_add_iff (f := fun k ↦ μ (k + 1) * R (u k)) N).mpr hsum_a)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left N k)).le (hμ_nonneg _)
    exact hμ_div ((summable_nat_add_iff (N + 1)).mp (by
      simpa only [inv_mul_cancel_left₀ (half_pos hR_pos).ne', Nat.add_assoc] using
        hμ_shift.mul_left (R xBar / 2)⁻¹))
  refine ⟨xBar, fun i ↦ ?_, hxBar⟩
  have hi0 : ‖prob.A i xBar - prob.y i‖ ^ p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p).mp hR_zero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp hi0))

/-- **Theorem 4.1, Part 1 (Almost-Sure Convergence to an Exact Solution)**:
Under `1 < p`, `IsPConvexWith X p c_p`, nonempty `prob.solutionSet`, `\mu_k \ge 0`,
`\sum_k \mu_k = +∞`, `\sum_k \mu_k^{p^*} < +∞`, and i.i.d. uniform block sampling on `Fin N_s`,
`P`-almost surely `banachSGDIter p p prob x₀ μ idx k ω` converges in norm to some exact solution
`xBar ∈ prob.solutionSet`. -/
theorem banachSGD_ae_exists_tendsto_mem_solutionSet
    {X Y Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N_s : ℕ} [NeZero N_s]
    {p c_p : ℝ} (hp : 1 < p) (hconv : IsPConvexWith X p c_p)
    (prob : PartitionedLinearProblem X Y N_s) (hsol : prob.solutionSet.Nonempty)
    (x₀ : X) {μ : ℕ → ℝ} (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hμ_div : ¬ Summable μ) (hμ_sum : Summable (fun k ↦ (μ k) ^ conjExponent p))
    {idx : ℕ → Ω → Fin N_s} (h_meas : ∀ k, Measurable (idx k))
    (h_indep : iIndepFun idx P)
    (h_unif : ∀ k (i : Fin N_s), P (idx k ⁻¹' {i}) = (N_s : ENNReal)⁻¹) :
    ∀ᵐ ω ∂P, ∃ xBar ∈ prob.solutionSet,
      Tendsto (fun k ↦ banachSGDIter p p prob x₀ μ idx k ω) atTop (𝓝 xBar) := by
  obtain ⟨xStar, hxStar⟩ := hsol
  have hNs_pos : 0 < (N_s : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_s)
  obtain ⟨K₀, hK₀⟩ :=
    exists_stepSize_threshold hp hμ_nonneg hμ_sum (c_p := c_p) (L := prob.maxOpNorm)
  let x : ℕ → Ω → X := banachSGDIter p p prob x₀ μ idx
  let R : X → ℝ := fun z ↦ ∑ i : Fin N_s, ‖prob.A i z - prob.y i‖ ^ p
  have hstep_det : ∀ k ≥ K₀, ∀ ω, bregmanDist p xStar (x (k + 1) ω) +
      (1 / 2) * μ (k + 1) * ‖prob.A (idx k ω) (x k ω) - prob.y (idx k ω)‖ ^ p ≤
      bregmanDist p xStar (x k ω) := fun k hk ω ↦
    bregmanDist_banachSGDIter_succ_add_le hp hconv prob hxStar x₀ hμ_nonneg idx (hK₀ k hk) ω
  have hmono_det : ∀ k ≥ K₀, ∀ ω,
      bregmanDist p xStar (x (k + 1) ω) ≤ bregmanDist p xStar (x k ω) := fun k hk ω ↦ by
    have hnn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hμ_nonneg (k + 1)))
      (Real.rpow_nonneg (norm_nonneg (prob.A (idx k ω) (x k ω) - prob.y (idx k ω))) p)
    linarith [hstep_det k hk ω]
  have hV_int : ∀ k, Integrable (fun ω ↦ bregmanDist p xStar (x k ω)) P := fun k ↦ by
    simpa only [x, banachSGDIter_eq_banachSGDPath] using integrable_comp_hist P h_meas k
      (fun π ↦ bregmanDist p xStar (banachSGDPath p p prob x₀ μ k π))
  have hR_int : ∀ k, Integrable (fun ω ↦ μ (k + 1) * R (x k ω)) P := fun k ↦ by
    simpa only [x, banachSGDIter_eq_banachSGDPath] using integrable_comp_hist P h_meas k
      (fun π ↦ μ (k + 1) * R (banachSGDPath p p prob x₀ μ k π))
  have hexp_desc : ∀ k ≥ K₀, ((2 * (N_s : ℝ))⁻¹) * (∫ ω, μ (k + 1) * R (x k ω) ∂P) ≤
      (∫ ω, bregmanDist p xStar (x k ω) ∂P) - (∫ ω, bregmanDist p xStar (x (k + 1) ω) ∂P) := by
    intro k hk
    have hterm_int : Integrable (fun ω ↦ (1 / 2) * μ (k + 1) *
        ‖prob.A (idx k ω) (x k ω) - prob.y (idx k ω)‖ ^ p) P := by
      simpa only [x, banachSGDIter_eq_banachSGDPath] using integrable_comp_hist_idx P h_meas k
        (fun π i ↦ (1 / 2) * μ (k + 1) *
          ‖prob.A i (banachSGDPath p p prob x₀ μ k π) - prob.y i‖ ^ p)
    have hint_le : (∫ ω, bregmanDist p xStar (x (k + 1) ω) ∂P) +
        (∫ ω, (1 / 2) * μ (k + 1) * ‖prob.A (idx k ω) (x k ω) - prob.y (idx k ω)‖ ^ p ∂P) ≤
        ∫ ω, bregmanDist p xStar (x k ω) ∂P := by
      rw [← integral_add (hV_int (k + 1)) hterm_int]
      exact integral_mono ((hV_int (k + 1)).add hterm_int) (hV_int k) (hstep_det k hk)
    have havg : (∫ ω, (1 / 2) * μ (k + 1) * ‖prob.A (idx k ω) (x k ω) - prob.y (idx k ω)‖ ^ p ∂P) =
        ((2 * (N_s : ℝ))⁻¹) * (∫ ω, μ (k + 1) * R (x k ω) ∂P) := by
      have h1 := integral_comp_hist_idx_eq_avg P h_meas h_indep h_unif k (fun π i ↦
        (1 / 2) * μ (k + 1) * ‖prob.A i (banachSGDPath p p prob x₀ μ k π) - prob.y i‖ ^ p)
      simp only [← banachSGDIter_eq_banachSGDPath] at h1
      change (∫ ω, (1 / 2) * μ (k + 1) *
          ‖prob.A (idx k ω) (x k ω) - prob.y (idx k ω)‖ ^ p ∂P) = _
      rw [h1, ← integral_finset_sum_real Finset.univ fun i _ ↦ by
        simpa only [banachSGDIter_eq_banachSGDPath] using integrable_comp_hist P h_meas k
          (fun π ↦ (1 / 2) * μ (k + 1) *
            ‖prob.A i (banachSGDPath p p prob x₀ μ k π) - prob.y i‖ ^ p)]
      have hpull : (fun ω ↦ ∑ i : Fin N_s, (1 / 2) * μ (k + 1) *
            ‖prob.A i (banachSGDIter p p prob x₀ μ idx k ω) - prob.y i‖ ^ p) =
          fun ω ↦ (1 / 2) * (μ (k + 1) * R (x k ω)) := by
        ext ω; dsimp [x, R]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, integral_const_mul]; ring
    linarith
  have hsum_int_shift : Summable (fun j ↦ ((2 * (N_s : ℝ))⁻¹) *
      ∫ ω, μ (K₀ + j + 1) * R (x (K₀ + j) ω) ∂P) := by
    refine summable_of_sum_range_le (c := ∫ ω, bregmanDist p xStar (x K₀ ω) ∂P)
      (fun j ↦ mul_nonneg (inv_nonneg.2 (by positivity))
        (integral_nonneg fun ω ↦ mul_nonneg (hμ_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p))) fun n ↦ ?_
    have htel : (∑ j ∈ Finset.range n, ((∫ ω, bregmanDist p xStar (x (K₀ + j) ω) ∂P) -
        (∫ ω, bregmanDist p xStar (x (K₀ + j + 1) ω) ∂P))) =
        (∫ ω, bregmanDist p xStar (x K₀ ω) ∂P) - (∫ ω, bregmanDist p xStar (x (K₀ + n) ω) ∂P) := by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring
    have hle1 := (Finset.sum_le_sum fun j _ ↦
      hexp_desc (K₀ + j) (Nat.le_add_right K₀ j)).trans_eq htel
    have hV_nn : 0 ≤ ∫ ω, bregmanDist p xStar (x (K₀ + n) ω) ∂P :=
      integral_nonneg fun ω ↦ bregmanDist_nonneg hp xStar _
    linarith
  have hsum_int : Summable (fun k ↦ ∫ ω, μ (k + 1) * R (x k ω) ∂P) := by
    refine (summable_nat_add_iff K₀).mp ((hsum_int_shift.mul_left (2 * (N_s : ℝ))).congr fun j ↦ ?_)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * (N_s : ℝ)) ≠ 0), one_mul]
    simp only [Nat.add_comm K₀ j]
  filter_upwards [ae_summable_of_nonneg_of_summable_integral hR_int
    (fun k ↦ Eventually.of_forall fun ω ↦ mul_nonneg (hμ_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)) hsum_int] with ω hsum_ω
  exact exists_tendsto_mem_solutionSet_of_summable_path hp hconv prob hxStar x₀ hμ_nonneg
    hμ_div idx ω (fun k hk ↦ hmono_det k hk ω) hsum_ω

/-- **Theorem 4.1, Part 1**:
`\mathbb{P}(\lim_{k → ∞} \inf_{\tilde{x} ∈ \mathcal{X}_{\min}} ‖x^k - \tilde{x}‖_X = 0) = 1`. -/
theorem banachSGD_ae_tendsto_infDist_zero
    {X Y Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [IsSmoothNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N_s : ℕ} [NeZero N_s]
    {p c_p : ℝ} (hp : 1 < p) (hconv : IsPConvexWith X p c_p)
    (prob : PartitionedLinearProblem X Y N_s) (hsol : prob.solutionSet.Nonempty)
    (x₀ : X) {μ : ℕ → ℝ} (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hμ_div : ¬ Summable μ) (hμ_sum : Summable (fun k ↦ (μ k) ^ conjExponent p))
    {idx : ℕ → Ω → Fin N_s} (h_meas : ∀ k, Measurable (idx k))
    (h_indep : iIndepFun idx P)
    (h_unif : ∀ k (i : Fin N_s), P (idx k ⁻¹' {i}) = (N_s : ENNReal)⁻¹) :
    P {ω | Tendsto
      (fun k ↦ Metric.infDist (banachSGDIter p p prob x₀ μ idx k ω) prob.solutionSet)
      atTop (𝓝 0)} = 1 := by
  set S : Set Ω := {ω | Tendsto
    (fun k ↦ Metric.infDist (banachSGDIter p p prob x₀ μ idx k ω) prob.solutionSet) atTop (𝓝 0)}
  have hQ : ∀ᵐ ω ∂P, ω ∈ S := by
    filter_upwards [banachSGD_ae_exists_tendsto_mem_solutionSet P hp hconv prob hsol x₀
      hμ_nonneg hμ_div hμ_sum h_meas h_indep h_unif] with ω ⟨xBar, hxBar_mem, hxBar_tend⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_dist_tendsto_zero.mp hxBar_tend)
      (fun _ ↦ Metric.infDist_nonneg) fun k ↦ Metric.infDist_le_dist_of_mem hxBar_mem
  refine le_antisymm prob_le_one ?_
  calc (1 : ENNReal) = P Set.univ := measure_univ.symm
    _ = P (S ∪ Sᶜ) := by rw [Set.union_compl_self]
    _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
    _ = P S := by rw [show P Sᶜ = 0 from mem_ae_iff.mp hQ, add_zero]

private lemma eq_minNorm_solution_of_dualityMapP_mem_closure_adjointRange {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [IsSmoothNorm X] [StrictConvexSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N_s : ℕ} {p : ℝ} (hp : 1 < p) (prob : PartitionedLinearProblem X Y N_s)
    {xDag xBar : X} (hxDag : xDag ∈ prob.solutionSet) (hxBar : xBar ∈ prob.solutionSet)
    (hxDag_min : ∀ u ∈ prob.solutionSet, ‖xDag‖ ≤ ‖u‖)
    (hBar_range : dualityMapP p xBar ∈ closure prob.adjointRange) :
    xBar = xDag := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hvanish : ∀ f ∈ closure prob.adjointRange, f (xBar - xDag) = 0 := by
    have hclosed : IsClosed {f : StrongDual ℝ X | f (xBar - xDag) = 0} :=
      isClosed_eq (ContinuousLinearMap.apply ℝ ℝ (xBar - xDag)).continuous continuous_const
    have hsub : prob.adjointRange ⊆ {f : StrongDual ℝ X | f (xBar - xDag) = 0} := by
      rintro _ ⟨yStar, rfl⟩
      simp only [Set.mem_ofPred_eq, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_sub, hxBar i, hxDag i, sub_self, map_zero]
    exact fun f hf ↦ closure_minimal hsub hclosed hf
  have hBar_zero : dualityMapP p xBar (xBar - xDag) = 0 := hvanish _ hBar_range
  have hDag_zero : dualityMapP p xDag (xBar - xDag) = 0 := by
    let g : ℝ → ℝ := fun t ↦ ‖xDag + t • (xBar - xDag)‖ ^ p / p
    have hmin : IsLocalMin g 0 := Eventually.of_forall fun t ↦ by
      have hmem : xDag + t • (xBar - xDag) ∈ prob.solutionSet := fun i ↦ by
        rw [map_add, map_smul, map_sub, hxDag i, hxBar i, sub_self, smul_zero, add_zero]
      dsimp [g]; rw [zero_smul, add_zero]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hxDag_min _ hmem) hp_pos.le) hp_pos.le
    exact hmin.hasDerivAt_eq_zero (hasDerivAt_norm_rpow_div_add_smul hp xDag _)
  by_contra hne
  have hstrict := dualityMapP_strictMono hp hne
  rw [sub_apply, hBar_zero, hDag_zero, sub_self] at hstrict
  exact lt_irrefl 0 hstrict

/-- **Theorem 4.1, Part 2**:
Under uniform smoothness, completeness, `IsPConvexWith X p c_p`, minimum-norm solution `xDag`,
`J_X^p(x_0) ∈ \overline{\mathrm{range}(A^*)}`, `\sum_k \mu_k = +∞`, `\sum_k \mu_k^{p^*} < +∞`,
and i.i.d. uniform block sampling, `\lim_{k → ∞} \mathbb{E}[‖x^k - x^\dag‖_X] = 0` and
`\lim_{k → ∞} \mathbb{E}[‖J_X^p(x^k) - J_X^p(x^\dag)‖_{X^*}^{p^*}] = 0`. -/
theorem banachSGD_tendsto_expectation_norm_and_dual_zero
    {X Y Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N_s : ℕ} [NeZero N_s]
    {p c_p : ℝ} (hp : 1 < p) (hconv : IsPConvexWith X p c_p)
    (prob : PartitionedLinearProblem X Y N_s)
    {xDag : X} (hxDag : xDag ∈ prob.solutionSet)
    (hxDag_min : ∀ u ∈ prob.solutionSet, ‖xDag‖ ≤ ‖u‖)
    {x₀ : X} (h_range : dualityMapP p x₀ ∈ closure prob.adjointRange)
    {μ : ℕ → ℝ} (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hμ_div : ¬ Summable μ) (hμ_sum : Summable (fun k ↦ (μ k) ^ conjExponent p))
    {idx : ℕ → Ω → Fin N_s} (h_meas : ∀ k, Measurable (idx k))
    (h_indep : iIndepFun idx P)
    (h_unif : ∀ k (i : Fin N_s), P (idx k ⁻¹' {i}) = (N_s : ENNReal)⁻¹) :
    Tendsto (fun k ↦ ∫ ω, ‖banachSGDIter p p prob x₀ μ idx k ω - xDag‖ ∂P) atTop (𝓝 0) ∧
    Tendsto (fun k ↦
      ∫ ω, ‖dualityMapP p (banachSGDIter p p prob x₀ μ idx k ω) -
        dualityMapP p xDag‖ ^ conjExponent p ∂P) atTop (𝓝 0) := by
  have : UniformConvexSpace X := hconv.uniformConvexSpace hp
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < conjExponent p := conjExponent_pos hp
  have hc_pos : 0 < c_p := (isPConvexWith_iff.mp hconv).1
  let x : ℕ → Ω → X := banachSGDIter p p prob x₀ μ idx
  have h_inv := dualityMapP_banachSGDIter_mem_closure_adjointRange_of_uniformConvex
    hp p prob h_range μ idx
  have hae_xDag : ∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (𝓝 xDag) := by
    filter_upwards [banachSGD_ae_exists_tendsto_mem_solutionSet P hp hconv prob ⟨xDag, hxDag⟩
      x₀ hμ_nonneg hμ_div hμ_sum h_meas h_indep h_unif] with ω ⟨xBar, hxBar_mem, hxBar_tend⟩
    have hBar_range : dualityMapP p xBar ∈ closure prob.adjointRange :=
      isClosed_closure.mem_of_tendsto (((continuous_dualityMapP hp).tendsto xBar).comp hxBar_tend)
        (Eventually.of_forall fun k ↦ h_inv k ω)
    rwa [← eq_minNorm_solution_of_dualityMapP_mem_closure_adjointRange hp prob hxDag hxBar_mem
      hxDag_min hBar_range]
  obtain ⟨K₀, hK₀⟩ :=
    exists_stepSize_threshold hp hμ_nonneg hμ_sum (c_p := c_p) (L := prob.maxOpNorm)
  have hle_K₀ : ∀ k ≥ K₀, ∀ ω, bregmanDist p xDag (x k ω) ≤ bregmanDist p xDag (x K₀ ω) := by
    intro k hk ω
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hstep := bregmanDist_banachSGDIter_succ_add_le hp hconv prob hxDag x₀ hμ_nonneg idx
        (hK₀ m hm) ω
      have hnn : 0 ≤ (1 / 2 : ℝ) * μ (m + 1) *
          ‖prob.A (idx m ω) (x m ω) - prob.y (idx m ω)‖ ^ p :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hμ_nonneg (m + 1)))
          (Real.rpow_nonneg (norm_nonneg _) p)
      exact (show bregmanDist p xDag (x (m + 1) ω) ≤ bregmanDist p xDag (x m ω) by
        linarith).trans ih
  set M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun π : Fin K₀ → Fin N_s ↦ bregmanDist p xDag (banachSGDPath p p prob x₀ μ K₀ π))
  set M_init : ℝ := (Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K₀)⟩
    (fun k ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun π : Fin k → Fin N_s ↦ ‖banachSGDPath p p prob x₀ μ k π - xDag‖))
  set C₁ : ℝ := max M_init (((p / c_p) * M₀) ^ (1 / p))
  have hC₁_bound : ∀ k ω, ‖x k ω - xDag‖ ≤ C₁ := by
    intro k ω
    by_cases hk : k ≤ K₀
    · refine le_trans ?_ (le_max_left _ _)
      change ‖banachSGDIter p p prob x₀ μ idx k ω - xDag‖ ≤ _
      rw [banachSGDIter_eq_banachSGDPath]
      exact (Finset.le_sup' (fun π : Fin k → Fin N_s ↦
        ‖banachSGDPath p p prob x₀ μ k π - xDag‖) (Finset.mem_univ _)).trans
        (Finset.le_sup' (f := fun j ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun π : Fin j → Fin N_s ↦ ‖banachSGDPath p p prob x₀ μ j π - xDag‖))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    · refine le_trans ?_ (le_max_right _ _)
      have hbreg_le : bregmanDist p xDag (x k ω) ≤ M₀ := by
        refine (hle_K₀ k (le_of_not_ge hk) ω).trans ?_
        change bregmanDist p xDag (banachSGDIter p p prob x₀ μ idx K₀ ω) ≤ M₀
        rw [banachSGDIter_eq_banachSGDPath]
        exact Finset.le_sup' (fun π : Fin K₀ → Fin N_s ↦
          bregmanDist p xDag (banachSGDPath p p prob x₀ μ K₀ π)) (Finset.mem_univ _)
      have hge := hconv.bregmanDist_ge hp xDag (x k ω)
      rw [norm_sub_rev] at hge
      have hpow : ‖x k ω - xDag‖ ^ p ≤ (p / c_p) * M₀ := by
        have hmul := mul_le_mul_of_nonneg_left (hge.trans hbreg_le) (div_nonneg hp_pos.le hc_pos.le)
        rwa [show (p / c_p) * (c_p / p * ‖x k ω - xDag‖ ^ p) = ‖x k ω - xDag‖ ^ p by
          field_simp [hp_pos.ne', hc_pos.ne']] at hmul
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow
        (one_div_nonneg.2 hp_pos.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
  set C₂ : ℝ := ((C₁ + ‖xDag‖) ^ (p - 1) + ‖xDag‖ ^ (p - 1)) ^ conjExponent p
  have hC₂_bound : ∀ k ω,
      ‖dualityMapP p (x k ω) - dualityMapP p xDag‖ ^ conjExponent p ≤ C₂ := by
    intro k ω
    have hnorm_x : ‖x k ω‖ ≤ C₁ + ‖xDag‖ := by
      have htri : ‖x k ω‖ ≤ ‖x k ω - xDag‖ + ‖xDag‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x k ω - xDag) xDag
      linarith [hC₁_bound k ω]
    have hdual_le : ‖dualityMapP p (x k ω) - dualityMapP p xDag‖ ≤
        (C₁ + ‖xDag‖) ^ (p - 1) + ‖xDag‖ ^ (p - 1) := by
      have h1 := norm_sub_le (dualityMapP p (x k ω)) (dualityMapP p xDag)
      rw [norm_dualityMapP hp, norm_dualityMapP hp] at h1
      linarith [Real.rpow_le_rpow (norm_nonneg _) hnorm_x (sub_nonneg.2 hp.le)]
    exact Real.rpow_le_rpow (norm_nonneg _) hdual_le hq_pos.le
  constructor
  · have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ C₁)
      (F := fun k ω ↦ ‖x k ω - xDag‖) (f := fun _ ↦ (0 : ℝ))
      (fun k ↦ by
        simpa only [x, banachSGDIter_eq_banachSGDPath] using (integrable_comp_hist P h_meas k
          (fun π ↦ ‖banachSGDPath p p prob x₀ μ k π - xDag‖)).aestronglyMeasurable)
      (integrable_const C₁)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hC₁_bound k ω)
      (by
        filter_upwards [hae_xDag] with ω hω
        simpa only [sub_self, norm_zero] using (hω.sub (tendsto_const_nhds (x := xDag))).norm)
    simpa only [integral_zero] using hlim
  · have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ C₂)
      (F := fun k ω ↦ ‖dualityMapP p (x k ω) - dualityMapP p xDag‖ ^ conjExponent p)
      (f := fun _ ↦ (0 : ℝ))
      (fun k ↦ by
        simpa only [x, banachSGDIter_eq_banachSGDPath] using (integrable_comp_hist P h_meas k
          (fun π ↦ ‖dualityMapP p (banachSGDPath p p prob x₀ μ k π) -
            dualityMapP p xDag‖ ^ conjExponent p)).aestronglyMeasurable)
      (integrable_const C₂)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hC₂_bound k ω)
      (by
        filter_upwards [hae_xDag] with ω hω
        have hJ := ((continuous_dualityMapP hp).tendsto xDag).comp hω
        have hnorm : Tendsto (fun k ↦ ‖dualityMapP p (x k ω) - dualityMapP p xDag‖)
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, sub_self, norm_zero] using
            (hJ.sub (tendsto_const_nhds (x := dualityMapP p xDag))).norm
        have hcont : Continuous (fun t : ℝ ↦ t ^ conjExponent p) :=
          continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le
        simpa only [Function.comp_def, Real.zero_rpow hq_pos.ne'] using
          (hcont.tendsto 0).comp hnorm)
    simpa only [integral_zero] using hlim

/-! ### Algorithm 2 & Section 5 Decaying Step-Size Schedule -/

theorem alg2StepSize_zero (μ₀ η : ℝ) (N_s : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    alg2StepSize μ₀ η N_s γ 0 = μ₀ := by
  rw [alg2StepSize_apply, Nat.cast_zero, zero_div, Real.zero_rpow hγ.ne', mul_zero, add_zero,
    div_one]
theorem alg2StepSize_pos {μ₀ η : ℝ} (hμ₀ : 0 < μ₀) (hη : 0 ≤ η) (N_s : ℕ) (γ : ℝ) (k : ℕ) :
    0 < alg2StepSize μ₀ η N_s γ k := by
  rw [alg2StepSize_apply]
  exact div_pos hμ₀ (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hη (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N_s)) γ)))
theorem alg2StepSize_nonneg {μ₀ η : ℝ} (hμ₀ : 0 ≤ μ₀) (hη : 0 ≤ η) (N_s : ℕ) (γ : ℝ) (k : ℕ) :
    0 ≤ alg2StepSize μ₀ η N_s γ k := by
  rw [alg2StepSize_apply]
  exact div_nonneg hμ₀ (add_nonneg zero_le_one
    (mul_nonneg hη (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N_s)) γ)))
theorem alg2StepSize_le_init {μ₀ η : ℝ} (hμ₀ : 0 ≤ μ₀) (hη : 0 ≤ η) (N_s : ℕ) (γ : ℝ) (k : ℕ) :
    alg2StepSize μ₀ η N_s γ k ≤ μ₀ := by
  rw [alg2StepSize_apply]
  exact div_le_self hμ₀ (le_add_of_nonneg_right
    (mul_nonneg hη (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N_s)) γ)))
theorem alg2StepSize_antitone {μ₀ η : ℝ} (hμ₀ : 0 ≤ μ₀) (hη : 0 ≤ η) (N_s : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) : Antitone (alg2StepSize μ₀ η N_s γ) := by
  intro k₁ k₂ hk; rw [alg2StepSize_apply, alg2StepSize_apply]
  have hbase₁ : 0 ≤ (k₁ : ℝ) / (N_s : ℝ) := div_nonneg (Nat.cast_nonneg k₁) (Nat.cast_nonneg N_s)
  have hrpow := Real.rpow_le_rpow hbase₁
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg N_s)) hγ
  have hdenom₁ : 0 < 1 + η * ((k₁ : ℝ) / (N_s : ℝ)) ^ γ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hη (Real.rpow_nonneg hbase₁ γ))
  exact div_le_div_of_nonneg_left hμ₀ hdenom₁ (by linarith [mul_le_mul_of_nonneg_left hrpow hη])
theorem alg2StepSize_tendsto_zero (μ₀ : ℝ) {η : ℝ} (hη : 0 < η) {N_s : ℕ} (hNs : 0 < N_s)
    {γ : ℝ} (hγ : 0 < γ) : Tendsto (alg2StepSize μ₀ η N_s γ) atTop (𝓝 0) := by
  have hdenom_top : Tendsto (fun k : ℕ ↦ 1 + η * ((k : ℝ) / (N_s : ℝ)) ^ γ) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Filter.Tendsto.const_mul_atTop hη
      ((tendsto_rpow_atTop hγ).comp (tendsto_natCast_atTop_atTop.atTop_div_const
        (Nat.cast_pos.mpr hNs))))
  have hmul_zero :
      Tendsto (fun k : ℕ ↦ μ₀ * (1 + η * ((k : ℝ) / (N_s : ℝ)) ^ γ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hdenom_top).const_mul μ₀
  exact hmul_zero.congr fun k ↦ by rw [alg2StepSize_apply]; exact (div_eq_mul_inv μ₀ _).symm

/-- First step-size hypothesis of Theorem 4.1 for Algorithm 2: `\sum_{k=0}^∞ \mu_k = +∞`. -/
theorem not_summable_alg2StepSize {μ₀ η : ℝ} (hμ₀ : 0 < μ₀) (hη : 0 < η)
    {N_s : ℕ} (hNs : 0 < N_s) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ¬ Summable (alg2StepSize μ₀ η N_s γ) := by
  intro hsum
  have hNs_one : (1 : ℝ) ≤ (N_s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hNs
  have hc_pos : 0 < μ₀ / (1 + η) := div_pos hμ₀ (by linarith)
  refine (mt (fun h ↦ (summable_polyStepSize_iff hc_pos one_pos).mp h) (lt_irrefl 1)) ?_
  refine Summable.of_nonneg_of_le (polyStepSize_nonneg hc_pos.le one_pos) (fun k ↦ ?_) hsum
  rw [polyStepSize_apply, Real.rpow_one, alg2StepSize_apply]
  have hk1_ge_one : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv_le : (k : ℝ) / (N_s : ℝ) ≤ (k : ℝ) + 1 := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg k) zero_lt_one hNs_one; linarith
  have hrpow_le : ((k : ℝ) / (N_s : ℝ)) ^ γ ≤ (k : ℝ) + 1 := calc
    ((k : ℝ) / (N_s : ℝ)) ^ γ ≤ ((k : ℝ) + 1) ^ γ :=
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N_s)) hdiv_le hγ0.le
    _ ≤ ((k : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1_ge_one hγ1
    _ = (k : ℝ) + 1 := Real.rpow_one _
  have hdenom_pos : 0 < 1 + η * ((k : ℝ) / (N_s : ℝ)) ^ γ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hη.le
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N_s)) γ))
  rw [div_div]; exact div_le_div_of_nonneg_left hμ₀.le hdenom_pos (by nlinarith)

/-- Second step-size hypothesis of Theorem 4.1 for Algorithm 2: `\sum_{k=0}^∞ \mu_k^{p^*} < +∞`. -/
theorem summable_rpow_alg2StepSize {μ₀ η : ℝ} (hμ₀ : 0 < μ₀) (hη : 0 < η)
    {N_s : ℕ} (hNs : 0 < N_s) {p γ : ℝ} (hp : 1 < p) (hγ : 1 / conjExponent p < γ) :
    Summable (fun k : ℕ ↦ (alg2StepSize μ₀ η N_s γ k) ^ conjExponent p) := by
  have hq_pos : 0 < conjExponent p := conjExponent_pos hp
  have hNs_pos : 0 < (N_s : ℝ) := Nat.cast_pos.mpr hNs
  have hNs_rpow_pos : 0 < (N_s : ℝ) ^ γ := Real.rpow_pos_of_pos hNs_pos γ
  set C : ℝ := (μ₀ * (N_s : ℝ) ^ γ / η) ^ conjExponent p
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos (mul_pos hμ₀ hNs_rpow_pos) hη) _
  have hpoly_sum : Summable (polyStepSize C 1 (γ * conjExponent p)) :=
    (summable_polyStepSize_iff hC_pos one_pos).mpr ((div_lt_iff₀ hq_pos).mp hγ)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (alg2StepSize_nonneg hμ₀.le hη.le N_s γ (k + 1)) _)
    (fun k ↦ ?_) hpoly_sum
  rw [polyStepSize_apply]
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  have hstep_le : alg2StepSize μ₀ η N_s γ (k + 1) ≤
      (μ₀ * (N_s : ℝ) ^ γ / η) / ((k : ℝ) + 1) ^ γ := by
    rw [alg2StepSize_apply, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      Real.div_rpow hk1_pos.le hNs_pos.le]
    have hterm_pos : 0 < η * (((k : ℝ) + 1) ^ γ / (N_s : ℝ) ^ γ) :=
      mul_pos hη (div_pos (Real.rpow_pos_of_pos hk1_pos γ) hNs_rpow_pos)
    refine (div_le_div_of_nonneg_left hμ₀.le hterm_pos
      (le_add_of_nonneg_left zero_le_one)).trans_eq ?_
    field_simp [hη.ne', hNs_rpow_pos.ne', (Real.rpow_pos_of_pos hk1_pos γ).ne']
  refine (Real.rpow_le_rpow (alg2StepSize_nonneg hμ₀.le hη.le N_s γ (k + 1)) hstep_le
    hq_pos.le).trans_eq ?_
  rw [Real.div_rpow (div_nonneg (mul_nonneg hμ₀.le hNs_rpow_pos.le) hη.le)
    (Real.rpow_nonneg hk1_pos.le γ), ← Real.rpow_mul hk1_pos.le]

/-- Uniform step-size cap for `alg2StepSize` in Theorem 4.1, Part 2. -/
theorem alg2StepSize_rpow_conjExponent_sub_one_le {μ₀ η L : ℝ} (hμ₀ : 0 < μ₀) (hη : 0 ≤ η)
    (hL : 0 < L) (N_s : ℕ) (γ : ℝ) {p : ℝ} (hp : 1 < p) (k : ℕ) :
    (alg2StepSize μ₀ η N_s γ k) ^ (conjExponent p - 1) ≤
      (μ₀ ^ (conjExponent p - 1) * L ^ conjExponent p) / L ^ conjExponent p := by
  rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hL (conjExponent p)).ne']
  exact Real.rpow_le_rpow (alg2StepSize_nonneg hμ₀.le hη N_s γ k)
    (alg2StepSize_le_init hμ₀.le hη N_s γ k) (sub_pos.2 (one_lt_conjExponent hp)).le

/-- Joint step-size theorem verifying all Theorem 4.1 step-size hypotheses for Algorithm 2. -/
theorem alg2StepSize_satisfies_thm41_conditions {μ₀ η : ℝ} (hμ₀ : 0 < μ₀) (hη : 0 < η)
    {N_s : ℕ} (hNs : 0 < N_s) {p γ : ℝ} (hp : 1 < p)
    (hγ_low : 1 / conjExponent p < γ) (hγ_high : γ ≤ 1) :
    (∀ k, 0 < alg2StepSize μ₀ η N_s γ k) ∧
      ¬ Summable (alg2StepSize μ₀ η N_s γ) ∧
      Summable (fun k : ℕ ↦ (alg2StepSize μ₀ η N_s γ k) ^ conjExponent p) :=
  ⟨alg2StepSize_pos hμ₀ hη.le N_s γ,
    not_summable_alg2StepSize hμ₀ hη hNs (lt_trans (one_div_pos.2 (conjExponent_pos hp)) hγ_low)
      hγ_high,
    summable_rpow_alg2StepSize hμ₀ hη hNs hp hγ_low⟩

/-- Section 5 Footnote 1 exponent rule: `\gamma = (p - 1) / p + \varepsilon` (`0 < ε ≤ 1 / p`)
satisfies all Theorem 4.1 step-size hypotheses. -/
theorem alg2StepSize_footnote1_satisfies_thm41_conditions {μ₀ η : ℝ} (hμ₀ : 0 < μ₀) (hη : 0 < η)
    {N_s : ℕ} (hNs : 0 < N_s) {p ε : ℝ} (hp : 1 < p) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / p) :
    (∀ k, 0 < alg2StepSize μ₀ η N_s ((p - 1) / p + ε) k) ∧
      ¬ Summable (alg2StepSize μ₀ η N_s ((p - 1) / p + ε)) ∧
      Summable (fun k : ℕ ↦ (alg2StepSize μ₀ η N_s ((p - 1) / p + ε) k) ^ conjExponent p) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hγ_low : 1 / conjExponent p < (p - 1) / p + ε := by
    rw [conjExponent_def, one_div_div]; linarith
  have hγ_high : (p - 1) / p + ε ≤ 1 := by
    have hsum1 : (p - 1) / p + 1 / p = 1 := by field_simp [hp_pos.ne']; ring
    linarith
  exact alg2StepSize_satisfies_thm41_conditions hμ₀ hη hNs hp hγ_low hγ_high

/-! ### Genuine Stochastic 2-Block Kaczmarz Non-Vacuity Witness for Theorem 4.1 -/

/-- Rank-1 coordinate projection `x ↦ e_i (x_i)` on `EuclideanSpace ℝ (Fin 2)` for `i ∈ Fin 2`. -/
def kaczmarz2Proj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ EuclideanSpace.single i (x.ofLp i)
      map_add' := fun x y ↦ by ext j; simp [PiLp.single_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by ext j; simp [PiLp.single_apply] }

@[simp] theorem kaczmarz2Proj_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    kaczmarz2Proj i x = EuclideanSpace.single i (x.ofLp i) := by rfl

theorem norm_kaczmarz2Proj (i : Fin 2) : ‖kaczmarz2Proj i‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [kaczmarz2Proj_apply, one_mul, PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) i (x.ofLp i)]
    exact PiLp.norm_apply_le x i
  · have hunit : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    have hle := (kaczmarz2Proj i).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    have hfix : kaczmarz2Proj i (EuclideanSpace.single i (1 : ℝ)) =
        EuclideanSpace.single i (1 : ℝ) := by ext j; simp [kaczmarz2Proj_apply, PiLp.single_apply]
    rw [hfix, hunit, mul_one] at hle; exact hle

/-- Concrete 2-block Kaczmarz problem on `EuclideanSpace ℝ (Fin 2)` with two distinct rank-1
projection blocks `A_0(x_0, x_1) = (x_0, 0)`, `A_1(x_0, x_1) = (0, x_1)`, and `y_0 = y_1 = 0`. -/
def kaczmarz2Problem :
    PartitionedLinearProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 where
  A := kaczmarz2Proj
  y := fun _ ↦ 0

/-- The two block forward operators of `kaczmarz2Problem` are genuinely distinct. -/
theorem kaczmarz2Problem_A_zero_ne_one : kaczmarz2Problem.A 0 ≠ kaczmarz2Problem.A 1 := by
  intro heq
  have h0 := congr_arg (fun L ↦ (L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).ofLp 0) heq
  simp [kaczmarz2Problem, kaczmarz2Proj_apply] at h0

@[simp] theorem kaczmarz2Problem_solutionSet :
    kaczmarz2Problem.solutionSet = {(0 : EuclideanSpace ℝ (Fin 2))} := by
  ext x; simp only [PartitionedLinearProblem.mem_solutionSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hx; ext j
    have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp j) (hx j)
    simpa [kaczmarz2Problem, kaczmarz2Proj_apply, PiLp.single_apply] using hj
  · rintro rfl i; ext j; simp [kaczmarz2Problem, kaczmarz2Proj_apply, PiLp.single_apply]

@[simp] theorem kaczmarz2Problem_maxOpNorm : kaczmarz2Problem.maxOpNorm = 1 := by
  rw [PartitionedLinearProblem.maxOpNorm_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (norm_kaczmarz2Proj i).le)
    ((norm_kaczmarz2Proj 0).symm.le.trans
      (Finset.le_sup' (fun i : Fin 2 ↦ ‖kaczmarz2Problem.A i‖) (Finset.mem_univ 0)))

/-- Uniform probability measure on `Fin 2`. -/
def kaczmarz2Uniform : Measure (Fin 2) := (2 : ENNReal)⁻¹ • Measure.count

/-- Infinite product probability measure on `ℕ → Fin 2` modelling i.i.d. uniform block sampling. -/
def kaczmarz2ProbMeasure : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ kaczmarz2Uniform

private lemma isProbabilityMeasure_kaczmarz2Uniform : IsProbabilityMeasure kaczmarz2Uniform :=
  ⟨by rw [kaczmarz2Uniform, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Genuine stochastic 2-block Kaczmarz non-vacuity witness for Theorem 4.1 on
`EuclideanSpace ℝ (Fin 2)` with `p = 2`, two distinct rank-1 projection blocks, i.i.d. uniform
`Measure.infinitePi` sampling on `ℕ → Fin 2`, non-solution `x₀ = (1, 1)`, and `alg2StepSize`. -/
theorem nonvacuity_kaczmarz2_banachSGD_thm41 :
    let H := EuclideanSpace ℝ (Fin 2)
    let x₀ : H := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let μ := alg2StepSize (1 / 2) 1 2 (3 / 4)
    let idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    kaczmarz2Problem.A 0 ≠ kaczmarz2Problem.A 1 ∧
      (0 : H) ∈ kaczmarz2Problem.solutionSet ∧
      x₀ ∉ kaczmarz2Problem.solutionSet ∧
      kaczmarz2Problem.maxOpNorm = 1 ∧
      IsProbabilityMeasure kaczmarz2ProbMeasure ∧
      iIndepFun idx kaczmarz2ProbMeasure ∧
      (∀ k i, kaczmarz2ProbMeasure (idx k ⁻¹' {i}) = (2 : ENNReal)⁻¹) ∧
      kaczmarz2ProbMeasure {ω | Tendsto
        (fun k ↦ Metric.infDist
          (banachSGDIter 2 2 kaczmarz2Problem x₀ μ idx k ω) kaczmarz2Problem.solutionSet)
        atTop (𝓝 0)} = 1 ∧
      Tendsto (fun k ↦ ∫ ω,
        ‖banachSGDIter 2 2 kaczmarz2Problem x₀ μ idx k ω - (0 : H)‖ ∂kaczmarz2ProbMeasure)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω,
        ‖dualityMapP 2 (banachSGDIter 2 2 kaczmarz2Problem x₀ μ idx k ω) -
          dualityMapP 2 (0 : H)‖ ^ conjExponent 2 ∂kaczmarz2ProbMeasure)
        atTop (𝓝 0) := by
  dsimp only
  have : IsProbabilityMeasure kaczmarz2Uniform := isProbabilityMeasure_kaczmarz2Uniform
  have hP : IsProbabilityMeasure kaczmarz2ProbMeasure := by
    dsimp [kaczmarz2ProbMeasure]; infer_instance
  let H := EuclideanSpace ℝ (Fin 2)
  set x₀ : H := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  set μ := alg2StepSize (1 / 2) 1 2 (3 / 4)
  set idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  have h_meas : ∀ k, Measurable (idx k) := fun k ↦ measurable_pi_apply k
  have h_indep : iIndepFun idx kaczmarz2ProbMeasure :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ kaczmarz2Uniform)
  have h_unif : ∀ k (i : Fin 2), kaczmarz2ProbMeasure (idx k ⁻¹' {i}) = (2 : ENNReal)⁻¹ := by
    intro k i
    have hpre : idx k ⁻¹' {i} = Set.pi ({k} : Finset ℕ) fun _ ↦ ({i} : Set (Fin 2)) := by
      ext ω; simp [idx]
    rw [hpre, kaczmarz2ProbMeasure, Measure.infinitePi_pi (fun _ : ℕ ↦ kaczmarz2Uniform)
      (fun _ _ ↦ measurableSet_singleton i), Finset.prod_singleton, kaczmarz2Uniform, smul_apply,
      smul_eq_mul, Measure.count_singleton, mul_one]
  have hconj2 : conjExponent 2 = 2 := by rw [conjExponent_def]; norm_num
  have hstep := alg2StepSize_satisfies_thm41_conditions
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one two_pos one_lt_two
    (γ := 3 / 4) (by rw [hconj2]; norm_num) (by norm_num)
  have hx₀_not : x₀ ∉ kaczmarz2Problem.solutionSet := by
    rw [kaczmarz2Problem_solutionSet, Set.mem_singleton_iff]
    intro heq; have h0 := congr_arg (fun v : H ↦ v.ofLp 0) heq
    dsimp [x₀] at h0; rw [PiLp.add_apply] at h0; simp at h0
  have hxDag : (0 : H) ∈ kaczmarz2Problem.solutionSet := by simp
  have hxDag_min : ∀ u ∈ kaczmarz2Problem.solutionSet, ‖(0 : H)‖ ≤ ‖u‖ := fun u _ ↦ by simp
  have h_range : dualityMapP 2 x₀ ∈ closure kaczmarz2Problem.adjointRange := by
    apply subset_closure; refine ⟨fun _ ↦ dualityMapP 2 x₀, ?_⟩
    ext v; dsimp only
    rw [Fin.sum_univ_two, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← map_add]
    congr 1; ext j; rw [PiLp.add_apply]
    fin_cases j <;> simp [kaczmarz2Problem, kaczmarz2Proj_apply]
  have hae := banachSGD_ae_tendsto_infDist_zero kaczmarz2ProbMeasure one_lt_two
    InnerProductSpace.isPConvexWith_two_one kaczmarz2Problem ⟨0, hxDag⟩ x₀
    (fun k ↦ (hstep.1 k).le) hstep.2.1 hstep.2.2 h_meas h_indep h_unif
  have hexp := banachSGD_tendsto_expectation_norm_and_dual_zero kaczmarz2ProbMeasure one_lt_two
    InnerProductSpace.isPConvexWith_two_one kaczmarz2Problem hxDag hxDag_min h_range
    (fun k ↦ (hstep.1 k).le) hstep.2.1 hstep.2.2 h_meas h_indep h_unif
  exact ⟨kaczmarz2Problem_A_zero_ne_one, hxDag, hx₀_not, kaczmarz2Problem_maxOpNorm,
    hP, h_indep, h_unif, hae, hexp.1, hexp.2⟩

end Papers.arxiv_2303_09182

end
