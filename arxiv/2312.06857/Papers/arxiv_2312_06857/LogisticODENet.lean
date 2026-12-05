module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sigmoid and Hyperbolic-Tangent Networks as Decoupled ODE Systems

This module formalizes Appendix A together with
the hyperbolic-tangent (`Real.tanh`) ODE extension remark in Appendix B of `arXiv:2312.06857v1`:

1. **Initial-state to bias bijection and logistic IVPs**: `logisticBias`, `logisticBiasEquiv`,
   `IsScalarLogisticSol`, `IsLogisticODESystemSol`, compact-interval uniqueness
   (`eq_sigmoid_of_hasDerivWithinAt_Icc`), and global existence and uniqueness (`∃!`).
2. **Readout equivalence and universal approximation**:
   `logisticODEReadout_eq_realize`, density in `C(Set.Icc (0 : ℝ) T, ℝ)`
   (`dense_logisticODEReadout_Icc`), and uniform approximation on `[0, T]`.
3. **Hyperbolic-tangent (`Real.tanh`) decoupled Riccati ODE equivalence**: `tanhBias`,
   `tanhBiasEquiv`, `IsScalarTanhODESol`, `IsTanhODESystemSol`, `tanhODEReadout`,
   `tanhODEReadout_eq_realize`, `logisticODEReadout_eq_tanhODEReadout`, and
   `exists_isTanhODESystemSol_approx_Icc`.

## Main declarations

* `Papers.arxiv_2312_06857.logisticBias`, `Papers.arxiv_2312_06857.logisticBiasEquiv`,
  `Papers.arxiv_2312_06857.IsScalarLogisticSol`,
  `Papers.arxiv_2312_06857.IsLogisticODESystemSol`
* `Papers.arxiv_2312_06857.logisticODEReadout`,
  `Papers.arxiv_2312_06857.dense_logisticODEReadout_Icc`,
  `Papers.arxiv_2312_06857.exists_logisticODEReadout_approx_Icc`,
  `Papers.arxiv_2312_06857.exists_isLogisticODESystemSol_approx_Icc`
* `Papers.arxiv_2312_06857.tanhBias`, `Papers.arxiv_2312_06857.tanhBiasEquiv`,
  `Papers.arxiv_2312_06857.IsScalarTanhODESol`, `Papers.arxiv_2312_06857.IsTanhODESystemSol`,
  `Papers.arxiv_2312_06857.tanhODEReadout`, `Papers.arxiv_2312_06857.tanhODEReadout_eq_realize`,
  `Papers.arxiv_2312_06857.exists_isTanhODESystemSol_approx_Icc`

## Source correspondence

From `main.tex` (`arXiv:2312.06857v1`):

* Appendix A,
  `\eqref{eq:reference_net}`--`\eqref{eq:equivalent_odes_3}`: `logisticBias`,
  `sigmoid_logisticBias`, `logisticBias_sigmoid`, `logisticBiasEquiv`, `IsScalarLogisticSol`,
  `isScalarLogisticSol_iff`, `eq_sigmoid_of_hasDerivWithinAt_Icc`, `IsLogisticODESystemSol`,
  `isLogisticODESystemSol_iff`, `existsUnique_isLogisticODESystemSol`, `logisticODEReadout`,
  `logisticODEReadout_eq_realize`, `sum_mul_eq_logisticODEReadout_of_sol`.
* Appendix A, `\label{thm:neural_network:dynamic}`: `dense_logisticODEReadout_Icc`,
  `exists_logisticODEReadout_approx_Icc`, `exists_isLogisticODESystemSol_approx_Icc`.
* Appendix B, Remark on networks with other activation functions (`\tanh`): `tanhBias`,
  `tanh_tanhBias`, `tanhBias_tanh`, `tanhBiasEquiv`, `IsScalarTanhODESol`, `isScalarTanhODESol_iff`,
  `IsTanhODESystemSol`, `isTanhODESystemSol_iff`, `existsUnique_isTanhODESystemSol`,
  `tanhODEReadout`, `tanhODEReadout_eq_realize`, `logisticODEReadout_eq_tanhODEReadout`,
  `exists_isTanhODESystemSol_approx_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06857

open NeuralNetwork

/-- Bijective bias map `b = -log (x₀⁻¹ - 1)` translating an initial state `x₀ ∈ (0, 1)` of a
logistic differential equation into the hidden bias of a `Real.sigmoid` unit. -/
noncomputable def logisticBias (x₀ : ℝ) : ℝ :=
  -Real.log (x₀⁻¹ - 1)

lemma logisticBias_def (x₀ : ℝ) : logisticBias x₀ = -Real.log (x₀⁻¹ - 1) := by rfl

/-- Evaluating `Real.sigmoid` at `logisticBias x₀` recovers `x₀` for every `x₀ ∈ (0, 1)`. -/
@[simp, grind =]
theorem sigmoid_logisticBias {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sigmoid (logisticBias x₀) = x₀ := by
  have hsub : 0 < x₀⁻¹ - 1 := sub_pos.mpr (one_lt_inv_iff₀.mpr ⟨hx₀.1, hx₀.2⟩)
  rw [logisticBias_def, Real.sigmoid_def, neg_neg, Real.exp_log hsub, add_sub_cancel, inv_inv]

/-- `logisticBias` is a left inverse of `Real.sigmoid` on all of `ℝ`. -/
@[simp, grind =]
theorem logisticBias_sigmoid (b : ℝ) : logisticBias (Real.sigmoid b) = b := by
  rw [logisticBias_def, Real.sigmoid_def, inv_inv, add_sub_cancel_left, Real.log_exp, neg_neg]

/-- Bundled bijection `(0, 1) ≃ ℝ` between logistic ODE initial states and hidden sigmoid biases. -/
noncomputable def logisticBiasEquiv : Set.Ioo (0 : ℝ) 1 ≃ ℝ where
  toFun x₀ := logisticBias x₀.1
  invFun b := ⟨Real.sigmoid b, Real.sigmoid_pos b, Real.sigmoid_lt_one b⟩
  left_inv x₀ := Subtype.ext (sigmoid_logisticBias x₀.2)
  right_inv b := logisticBias_sigmoid b

@[simp, grind =]
lemma logisticBiasEquiv_apply (x₀ : Set.Ioo (0 : ℝ) 1) :
    logisticBiasEquiv x₀ = logisticBias x₀.1 := by rfl

@[simp, grind =]
lemma logisticBiasEquiv_symm_apply (b : ℝ) :
    logisticBiasEquiv.symm b = ⟨Real.sigmoid b, Real.sigmoid_pos b, Real.sigmoid_lt_one b⟩ := by rfl

/-- Predicate stating that `x : ℝ → ℝ` solves the scalar logistic initial value problem
`x(0) = x₀`, `x'(t) = w * x(t) * (1 - x(t))` for all `t ∈ ℝ`. -/
def IsScalarLogisticSol (w x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (w * x t * (1 - x t)) t

lemma isScalarLogisticSol_def (w x₀ : ℝ) (x : ℝ → ℝ) :
    IsScalarLogisticSol w x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (w * x t * (1 - x t)) t := Iff.rfl

@[simp, grind =]
lemma isScalarLogisticSol_iff_def {w x₀ : ℝ} {x : ℝ → ℝ} :
    IsScalarLogisticSol w x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (w * x t * (1 - x t)) t := Iff.rfl

private lemma hasDerivAt_sigmoid_affine (w b t : ℝ) :
    HasDerivAt (fun s ↦ Real.sigmoid (w * s + b))
      (w * Real.sigmoid (w * t + b) * (1 - Real.sigmoid (w * t + b))) t := by
  have hlin : HasDerivAt (fun s ↦ w * s + b) w t := by
    simpa using ((hasDerivAt_id t).const_mul w).add_const b
  convert (Real.hasDerivAt_sigmoid (w * t + b)).comp t hlin using 1
  · rfl
  · ring

/-- Compact-interval uniqueness for the scalar logistic initial value problem on `[0, T]`
(`0 ≤ T`): any trajectory `x` satisfying `x 0 = x₀` (`x₀ ∈ (0, 1)`) and
`HasDerivWithinAt x (w * x t * (1 - x t)) (Set.Icc 0 T) t` on `[0, T]` coincides with
`t ↦ Real.sigmoid (w * t + logisticBias x₀)` throughout `[0, T]`. -/
theorem eq_sigmoid_of_hasDerivWithinAt_Icc {w x₀ T : ℝ} (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ → ℝ} (hx0 : x 0 = x₀)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (w * x t * (1 - x t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, x t = Real.sigmoid (w * t + logisticBias x₀) := by
  let y : ℝ → ℝ := fun t ↦ Real.sigmoid (w * t + logisticBias x₀)
  have hy0 : y 0 = x₀ := by simp [y, sigmoid_logisticBias hx₀]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (w * y t * (1 - y t)) t :=
    hasDerivAt_sigmoid_affine w (logisticBias x₀)
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt).continuousOn
  let u : ℝ → ℝ := fun t ↦ x t - y t
  let a : ℝ → ℝ := fun t ↦ w * (1 - x t - y t)
  have ha_cont : ContinuousOn a (Set.Icc 0 T) :=
    continuousOn_const.mul ((continuousOn_const.sub hx_cont).sub hy_cont)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
  let E : ℝ → ℝ := fun t ↦ u t ^ 2 * Real.exp (-2 * K * t)
  have hE_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt E (2 * (a t - K) * u t ^ 2 * Real.exp (-2 * K * t)) (Set.Icc 0 T) t := by
    intro t ht
    have hu_d : HasDerivWithinAt u (a t * u t) (Set.Icc 0 T) t := by
      convert (hderiv t ht).sub (hy_deriv t).hasDerivWithinAt using 1
      dsimp [a, u]
      ring
    have hu2_d : HasDerivWithinAt (fun s ↦ u s ^ 2) (2 * a t * u t ^ 2) (Set.Icc 0 T) t := by
      convert hu_d.pow 2 using 1
      ring
    have hexp_d : HasDerivWithinAt (fun s ↦ Real.exp (-2 * K * s))
        (-2 * K * Real.exp (-2 * K * t)) (Set.Icc 0 T) t := by
      have hlin : HasDerivAt (fun s ↦ -2 * K * s) (-2 * K) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * K)
      convert ((Real.hasDerivAt_exp (-2 * K * t)).comp t hlin).hasDerivWithinAt using 1
      · rfl
      · ring
    convert hu2_d.mul hexp_d using 1
    ring
  have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
    fun t ht ↦ (hE_deriv t ht).continuousWithinAt
  have hE_anti : AntitoneOn E (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hE_cont
      (fun t ht ↦ (hE_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have ha_le : a t ≤ K := (le_abs_self (a t)).trans
      (by simpa [Real.norm_eq_abs] using hK t (interior_subset ht))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg (u t)))
      (Real.exp_pos _).le
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hEt_le : E t ≤ E 0 := hE_anti h0_mem ht ht.1
  have hE0 : E 0 = 0 := by simp [E, u, hx0, hy0]
  have hEt_nonneg : 0 ≤ E t := mul_nonneg (sq_nonneg (u t)) (Real.exp_pos _).le
  have hEq0 : E t = 0 := le_antisymm (hEt_le.trans_eq hE0) hEt_nonneg
  have hu2_zero : u t ^ 2 = 0 :=
    (mul_eq_zero.mp hEq0).resolve_right (Real.exp_pos _).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu2_zero)

/-- Existence and global uniqueness for the scalar logistic initial value problem: for any
`w : ℝ` and `x₀ ∈ (0, 1)`, `x` solves `IsScalarLogisticSol w x₀ x` if and only if
`x t = Real.sigmoid (w * t + logisticBias x₀)` for all `t : ℝ`. -/
theorem isScalarLogisticSol_iff {w x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ → ℝ} :
    IsScalarLogisticSol w x₀ x ↔
      ∀ t : ℝ, x t = Real.sigmoid (w * t + logisticBias x₀) := by
  constructor
  · rintro ⟨hx0, hderiv⟩ t
    rcases le_or_gt 0 t with ht | ht
    · exact eq_sigmoid_of_hasDerivWithinAt_Icc ht hx₀ hx0
        (fun s _ ↦ (hderiv s).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    · have hneg_pos : 0 ≤ -t := by linarith
      have hneg_deriv : ∀ s ∈ Set.Icc 0 (-t),
          HasDerivWithinAt (fun r ↦ x (-r)) ((-w) * x (-s) * (1 - x (-s))) (Set.Icc 0 (-t)) s := by
        intro s _
        have hd := (hderiv (-s)).comp s (hasDerivAt_neg s)
        convert hd.hasDerivWithinAt using 1
        · rfl
        · ring
      have hval := eq_sigmoid_of_hasDerivWithinAt_Icc hneg_pos hx₀
        (by simpa using hx0) hneg_deriv (-t) ⟨hneg_pos, le_rfl⟩
      simpa [mul_neg, neg_mul] using hval
  · intro hx
    rw [funext hx]
    refine ⟨by simp [sigmoid_logisticBias hx₀], ?_⟩
    intro t
    exact hasDerivAt_sigmoid_affine w (logisticBias x₀) t

/-- Predicate stating that `x : ℝ → Fin N₁ → ℝ` solves the decoupled `N₁`-dimensional logistic ODE
system `x_j(0) = x₀ j`, `x_j'(t) = W₁ j * x_j(t) * (1 - x_j(t))`. -/
def IsLogisticODESystemSol {N₁ : ℕ} (W₁ x₀ : Fin N₁ → ℝ) (x : ℝ → Fin N₁ → ℝ) : Prop :=
  (∀ j, x 0 j = x₀ j) ∧ ∀ j t, HasDerivAt (fun s ↦ x s j) (W₁ j * x t j * (1 - x t j)) t

lemma isLogisticODESystemSol_def {N₁ : ℕ} (W₁ x₀ : Fin N₁ → ℝ) (x : ℝ → Fin N₁ → ℝ) :
    IsLogisticODESystemSol W₁ x₀ x ↔
      (∀ j, x 0 j = x₀ j) ∧
        ∀ j t, HasDerivAt (fun s ↦ x s j) (W₁ j * x t j * (1 - x t j)) t := Iff.rfl

/-- Componentwise equivalence between `IsLogisticODESystemSol` and `N₁` decoupled instances of
`IsScalarLogisticSol`. -/
@[simp, grind =]
theorem isLogisticODESystemSol_iff_scalar {N₁ : ℕ} {W₁ x₀ : Fin N₁ → ℝ}
    {x : ℝ → Fin N₁ → ℝ} :
    IsLogisticODESystemSol W₁ x₀ x ↔
      ∀ j : Fin N₁, IsScalarLogisticSol (W₁ j) (x₀ j) (fun t ↦ x t j) := by
  rw [isLogisticODESystemSol_def, ← forall_and]
  rfl

/-- Global existence and uniqueness for the decoupled `N₁`-dimensional logistic ODE system when
`∀ j, x₀ j ∈ (0, 1)`. -/
theorem isLogisticODESystemSol_iff {N₁ : ℕ} {W₁ x₀ : Fin N₁ → ℝ}
    (hx₀ : ∀ j, x₀ j ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ → Fin N₁ → ℝ} :
    IsLogisticODESystemSol W₁ x₀ x ↔
      ∀ (t : ℝ) (j : Fin N₁), x t j = Real.sigmoid (W₁ j * t + logisticBias (x₀ j)) := by
  rw [isLogisticODESystemSol_iff_scalar]
  refine ⟨fun h t j ↦ (isScalarLogisticSol_iff (hx₀ j)).mp (h j) t,
    fun h j ↦ (isScalarLogisticSol_iff (hx₀ j)).mpr fun t ↦ h t j⟩

/-- Unique solvability (`∃!`) of the decoupled `N₁`-dimensional logistic ODE system for any initial
vector `x₀ : Fin N₁ → ℝ` in `(0, 1)^{N₁}`. -/
theorem existsUnique_isLogisticODESystemSol {N₁ : ℕ} (W₁ : Fin N₁ → ℝ) {x₀ : Fin N₁ → ℝ}
    (hx₀ : ∀ j, x₀ j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! x : ℝ → Fin N₁ → ℝ, IsLogisticODESystemSol W₁ x₀ x := by
  refine ⟨fun t j ↦ Real.sigmoid (W₁ j * t + logisticBias (x₀ j)),
    (isLogisticODESystemSol_iff hx₀).mpr fun _ _ ↦ rfl, ?_⟩
  intro y hy
  ext t j
  exact (isLogisticODESystemSol_iff hx₀).mp hy t j

/-- Closed-form linear readout `y(t, W₂, W₁, b₂, b₁) = ∑ j, W₂ j * sigmoid (W₁ j * t + b₁ j) + b₂`
of the decoupled logistic ODE system. -/
noncomputable def logisticODEReadout {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin N₁, W₂ j * Real.sigmoid (W₁ j * t + b₁ j) + b₂

lemma logisticODEReadout_def {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) (t : ℝ) :
    logisticODEReadout W₂ W₁ b₂ b₁ t =
      ∑ j : Fin N₁, W₂ j * Real.sigmoid (W₁ j * t + b₁ j) + b₂ := by rfl

/-- Exact coincidence between `logisticODEReadout` and the `Real.sigmoid` realization of the
canonical two-layer feedforward network `ANN.singleHiddenLayer1D`. -/
@[grind =]
theorem logisticODEReadout_eq_realize {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) (t : ℝ) :
    logisticODEReadout W₂ W₁ b₂ b₁ t =
      (ANN.singleHiddenLayer1D W₁ b₁ W₂ b₂).realize Real.sigmoid (fun _ ↦ t) 0 := by
  rw [logisticODEReadout_def, ANN.realize_singleHiddenLayer1D]

/-- For every solution `x` of `IsLogisticODESystemSol W₁ x₀ x` with `∀ j, x₀ j ∈ (0, 1)`, the
linear ODE readout `∑ j, W₂ j * x t j + b₂` equals `logisticODEReadout` with hidden biases
`fun j ↦ logisticBias (x₀ j)`. -/
theorem sum_mul_eq_logisticODEReadout_of_sol {N₁ : ℕ} {W₂ W₁ x₀ : Fin N₁ → ℝ} (b₂ : ℝ)
    {x : ℝ → Fin N₁ → ℝ} (hx₀ : ∀ j, x₀ j ∈ Set.Ioo (0 : ℝ) 1)
    (hx : IsLogisticODESystemSol W₁ x₀ x) (t : ℝ) :
    ∑ j : Fin N₁, W₂ j * x t j + b₂ =
      logisticODEReadout W₂ W₁ b₂ (fun j ↦ logisticBias (x₀ j)) t := by
  rw [logisticODEReadout_def]
  refine congrArg (· + b₂) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [(isLogisticODESystemSol_iff hx₀).mp hx t j]

/-- `logisticODEReadout` is continuous on `ℝ` for all parameter vectors. -/
theorem continuous_logisticODEReadout {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) :
    Continuous (logisticODEReadout W₂ W₁ b₂ b₁) := by
  rw [funext (logisticODEReadout_eq_realize W₂ W₁ b₂ b₁)]
  have hnet := (ANN.singleHiddenLayer1D W₁ b₁ W₂ b₂).continuous_realize continuous_sigmoid
  exact (continuous_apply 0).comp (hnet.comp (continuous_pi fun _ ↦ continuous_id))

/-- **Topological Universal Approximation for Logistic ODE Readouts**: for every `0 < T`, the
family of logistic ODE readouts is dense in `C(Set.Icc (0 : ℝ) T, ℝ)` with respect to the uniform
supremum topology. -/
theorem dense_logisticODEReadout_Icc {T : ℝ} (hT : 0 < T) :
    Dense { g : C(Set.Icc (0 : ℝ) T, ℝ) |
      ∃ (N₁ : ℕ) (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ) (b₁ : Fin N₁ → ℝ),
        ∀ t : Set.Icc (0 : ℝ) T, g t = logisticODEReadout W₂ W₁ b₂ b₁ t.1 } := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.mpr hT.le⟩⟩
  rw [Metric.dense_iff]
  intro f ε hε
  let fExt : ℝ → ℝ := fun s ↦ f (Set.projIcc 0 T hT.le s)
  have hfExt : ContinuousOn fExt (Set.Icc 0 T) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨N₁, W₁, b₁, W₂, b₂, happrox⟩ :=
    exists_singleHiddenLayer1D_sigmoid_approx_Icc hfExt hε
  let g : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ logisticODEReadout W₂ W₁ b₂ b₁ t.1,
      (continuous_logisticODEReadout W₂ W₁ b₂ b₁).comp continuous_subtype_val⟩
  refine ⟨g, ?_, N₁, W₂, W₁, b₂, b₁, fun _ ↦ rfl⟩
  rw [Metric.mem_ball, ContinuousMap.dist_lt_iff_of_nonempty]
  intro t
  rw [Real.dist_eq]
  change |logisticODEReadout W₂ W₁ b₂ b₁ t.1 - f t| < ε
  have hf_eq : fExt t.1 = f t := by
    dsimp [fExt]
    rw [Set.projIcc_of_mem hT.le t.2]
  rw [← hf_eq, logisticODEReadout_eq_realize]
  exact happrox t.1 t.2

/-- **Pointwise Uniform Approximation on `[0, T]` by Logistic ODE Readouts**: for any `0 < T`, any
`f : ℝ → ℝ` continuous on `Set.Icc 0 T`, and any `0 < ε`, there exist `N₁`, `W₁`, `W₂`, `b₂`, `b₁`
such that `|f t - logisticODEReadout W₂ W₁ b₂ b₁ t| < ε` for all `t ∈ Set.Icc 0 T`. -/
theorem exists_logisticODEReadout_approx_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ : ℕ) (W₁ W₂ : Fin N₁ → ℝ) (b₂ : ℝ) (b₁ : Fin N₁ → ℝ),
      ∀ t ∈ Set.Icc 0 T, |f t - logisticODEReadout W₂ W₁ b₂ b₁ t| < ε := by
  let fRestr : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t ↦ f t.1, hf.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  obtain ⟨g, hdist, N₁, W₂, W₁, b₂, b₁, hg⟩ :=
    Metric.dense_iff.mp (dense_logisticODEReadout_Icc hT) fRestr ε hε
  rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hε] at hdist
  refine ⟨N₁, W₁, W₂, b₂, b₁, fun t ht ↦ ?_⟩
  have ht_dist := hdist ⟨t, ht⟩
  rw [Real.dist_eq, hg ⟨t, ht⟩, abs_sub_comm] at ht_dist
  exact ht_dist

/-- **Uniform Approximation on `[0, T]` by Trajectories of Decoupled Logistic ODE Systems**: for
any `0 < T`, any `f : ℝ → ℝ` continuous on `Set.Icc 0 T`, and any `0 < ε`, there exist a dimension
`N₁`, weights `W₁, W₂ : Fin N₁ → ℝ`, initial states `x₀ : Fin N₁ → ℝ` in `(0, 1)`, readout bias
`b₂ : ℝ`, and the unique ODE trajectory `x` solving `IsLogisticODESystemSol W₁ x₀ x` such that
`|f t - (∑ j, W₂ j * x t j + b₂)| < ε` for all `t ∈ Set.Icc 0 T`. -/
theorem exists_isLogisticODESystemSol_approx_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ : ℕ) (W₁ W₂ x₀ : Fin N₁ → ℝ) (b₂ : ℝ) (x : ℝ → Fin N₁ → ℝ),
      (∀ j, x₀ j ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsLogisticODESystemSol W₁ x₀ x ∧
      ∀ t ∈ Set.Icc 0 T, |f t - (∑ j : Fin N₁, W₂ j * x t j + b₂)| < ε := by
  obtain ⟨N₁, W₁, W₂, b₂, b₁, happrox⟩ := exists_logisticODEReadout_approx_Icc hT hf hε
  let x₀ : Fin N₁ → ℝ := fun j ↦ Real.sigmoid (b₁ j)
  have hx₀ : ∀ j, x₀ j ∈ Set.Ioo (0 : ℝ) 1 :=
    fun j ↦ ⟨Real.sigmoid_pos (b₁ j), Real.sigmoid_lt_one (b₁ j)⟩
  let x : ℝ → Fin N₁ → ℝ := fun t j ↦ Real.sigmoid (W₁ j * t + b₁ j)
  have hx_sol : IsLogisticODESystemSol W₁ x₀ x := by
    rw [isLogisticODESystemSol_iff hx₀]
    intro t j
    simp [x, x₀, logisticBias_sigmoid]
  refine ⟨N₁, W₁, W₂, x₀, b₂, x, hx₀, hx_sol, fun t ht ↦ ?_⟩
  rw [sum_mul_eq_logisticODEReadout_of_sol b₂ hx₀ hx_sol t]
  have hb : (fun j ↦ logisticBias (x₀ j)) = b₁ := funext fun j ↦ logisticBias_sigmoid (b₁ j)
  rw [hb]
  exact happrox t ht

/-! ### Hyperbolic-Tangent Networks as Decoupled Riccati ODE Systems -/

private lemma tanh_eq_two_mul_sigmoid (x : ℝ) : Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  have h := (Real.sigmoidWindow_apply_self_eq_tanh (2 * x)).symm.trans
    (Real.sigmoidWindow_apply_self (2 * x))
  rwa [mul_div_cancel_left₀ x two_ne_zero] at h

private lemma tanh_mem_Ioo (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [tanh_eq_two_mul_sigmoid]
  exact ⟨by linarith [Real.sigmoid_pos (2 * x)], by linarith [Real.sigmoid_lt_one (2 * x)]⟩

/-- Bijective inverse hyperbolic tangent bias map `b = (1 / 2) * log ((1 + z₀) / (1 - z₀))`
translating an initial state `z₀ ∈ (-1, 1)` of `z' = w * (1 - z ^ 2)` into a `Real.tanh` bias. -/
noncomputable def tanhBias (z₀ : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log ((1 + z₀) / (1 - z₀))

lemma tanhBias_def (z₀ : ℝ) : tanhBias z₀ = (1 / 2 : ℝ) * Real.log ((1 + z₀) / (1 - z₀)) := by rfl

private lemma logisticBias_half_one_add {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    logisticBias ((1 + z₀) / 2) = 2 * tanhBias z₀ := by
  have h1 : 0 < 1 + z₀ := by linarith [hz₀.1]
  have h2 : 0 < 1 - z₀ := by linarith [hz₀.2]
  have hratio : ((1 + z₀) / 2)⁻¹ - 1 = ((1 + z₀) / (1 - z₀))⁻¹ := by
    field_simp [h1.ne', h2.ne']; ring
  rw [logisticBias_def, hratio, Real.log_inv, tanhBias_def]; ring

/-- Evaluating `Real.tanh` at `tanhBias z₀` recovers `z₀` for every `z₀ ∈ (-1, 1)`. -/
@[simp, grind =]
theorem tanh_tanhBias {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.tanh (tanhBias z₀) = z₀ := by
  have hmem : (1 + z₀) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
  rw [tanh_eq_two_mul_sigmoid, ← logisticBias_half_one_add hz₀, sigmoid_logisticBias hmem]; ring

/-- `tanhBias` is a left inverse of `Real.tanh` on all of `ℝ`. -/
@[simp, grind =]
theorem tanhBias_tanh (b : ℝ) : tanhBias (Real.tanh b) = b := by
  have h1 : (1 + Real.tanh b) / 2 = Real.sigmoid (2 * b) := by rw [tanh_eq_two_mul_sigmoid]; ring
  have h2 := logisticBias_half_one_add (tanh_mem_Ioo b)
  rw [h1, logisticBias_sigmoid] at h2; linarith

/-- Bundled bijection `(-1, 1) ≃ ℝ` between `tanh` Riccati initial states and hidden biases. -/
noncomputable def tanhBiasEquiv : Set.Ioo (-1 : ℝ) 1 ≃ ℝ where
  toFun z₀ := tanhBias z₀.1
  invFun b := ⟨Real.tanh b, tanh_mem_Ioo b⟩
  left_inv z₀ := Subtype.ext (tanh_tanhBias z₀.2)
  right_inv b := tanhBias_tanh b

@[simp, grind =] lemma tanhBiasEquiv_apply (z₀ : Set.Ioo (-1 : ℝ) 1) :
    tanhBiasEquiv z₀ = tanhBias z₀.1 := by rfl
@[simp, grind =] lemma coe_tanhBiasEquiv_symm (b : ℝ) :
    (tanhBiasEquiv.symm b : ℝ) = Real.tanh b := by rfl

/-- Predicate stating that `z : ℝ → ℝ` solves `z(0) = z₀`, `z'(t) = w * (1 - z(t) ^ 2)` on `ℝ`. -/
def IsScalarTanhODESol (w z₀ : ℝ) (z : ℝ → ℝ) : Prop :=
  z 0 = z₀ ∧ ∀ t : ℝ, HasDerivAt z (w * (1 - z t ^ 2)) t

@[simp, grind =] lemma isScalarTanhODESol_iff_def {w z₀ : ℝ} {z : ℝ → ℝ} :
    IsScalarTanhODESol w z₀ z ↔ z 0 = z₀ ∧ ∀ t : ℝ, HasDerivAt z (w * (1 - z t ^ 2)) t := by rfl

private lemma isScalarTanhODESol_iff_logistic {w z₀ : ℝ} {z : ℝ → ℝ} :
    IsScalarTanhODESol w z₀ z ↔
      IsScalarLogisticSol (2 * w) ((1 + z₀) / 2) (fun t ↦ (1 + z t) / 2) := by
  rw [isScalarTanhODESol_iff_def, isScalarLogisticSol_def]
  refine ⟨fun ⟨hz0, hderiv⟩ ↦ ⟨by rw [hz0], fun t ↦ ?_⟩,
    fun ⟨hx0, hderiv⟩ ↦ ⟨by linarith, fun t ↦ ?_⟩⟩
  · convert ((hderiv t).const_add 1).div_const 2 using 1; ring
  · have hz_eq : z = fun s ↦ 2 * ((1 + z s) / 2) - 1 := by ext s; ring
    rw [hz_eq]; convert ((hderiv t).const_mul 2).sub_const 1 using 1; ring

/-- Existence and global uniqueness for the scalar `tanh` Riccati initial value problem on `ℝ`. -/
theorem isScalarTanhODESol_iff {w z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioo (-1 : ℝ) 1) {z : ℝ → ℝ} :
    IsScalarTanhODESol w z₀ z ↔ ∀ t : ℝ, z t = Real.tanh (w * t + tanhBias z₀) := by
  have hmem : (1 + z₀) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
  rw [isScalarTanhODESol_iff_logistic, isScalarLogisticSol_iff hmem, logisticBias_half_one_add hz₀]
  refine forall_congr' fun t ↦ ?_
  rw [tanh_eq_two_mul_sigmoid, show 2 * (w * t + tanhBias z₀) = 2 * w * t + 2 * tanhBias z₀ by ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Predicate stating that `z : ℝ → Fin N₁ → ℝ` solves the decoupled `N₁`-dimensional `tanh` Riccati
ODE system `z_j(0) = z₀ j`, `z_j'(t) = W₁ j * (1 - z_j(t) ^ 2)`. -/
def IsTanhODESystemSol {N₁ : ℕ} (W₁ z₀ : Fin N₁ → ℝ) (z : ℝ → Fin N₁ → ℝ) : Prop :=
  (∀ j, z 0 j = z₀ j) ∧ ∀ j t, HasDerivAt (fun s ↦ z s j) (W₁ j * (1 - z t j ^ 2)) t

lemma isTanhODESystemSol_def {N₁ : ℕ} (W₁ z₀ : Fin N₁ → ℝ) (z : ℝ → Fin N₁ → ℝ) :
    IsTanhODESystemSol W₁ z₀ z ↔
      (∀ j, z 0 j = z₀ j) ∧ ∀ j t, HasDerivAt (fun s ↦ z s j) (W₁ j * (1 - z t j ^ 2)) t := by rfl

/-- Componentwise equivalence between `IsTanhODESystemSol` and `N₁` scalar Riccati IVPs. -/
@[simp, grind =] theorem isTanhODESystemSol_iff_scalar {N₁ : ℕ} {W₁ z₀ : Fin N₁ → ℝ}
    {z : ℝ → Fin N₁ → ℝ} : IsTanhODESystemSol W₁ z₀ z ↔
      ∀ j : Fin N₁, IsScalarTanhODESol (W₁ j) (z₀ j) (fun t ↦ z t j) := by
  rw [isTanhODESystemSol_def, ← forall_and]; rfl

/-- Global existence and uniqueness for the decoupled `N₁`-dimensional `tanh` Riccati ODE system
when `∀ j, z₀ j ∈ (-1, 1)`. -/
theorem isTanhODESystemSol_iff {N₁ : ℕ} {W₁ z₀ : Fin N₁ → ℝ}
    (hz₀ : ∀ j, z₀ j ∈ Set.Ioo (-1 : ℝ) 1) {z : ℝ → Fin N₁ → ℝ} :
    IsTanhODESystemSol W₁ z₀ z ↔
      ∀ (t : ℝ) (j : Fin N₁), z t j = Real.tanh (W₁ j * t + tanhBias (z₀ j)) := by
  rw [isTanhODESystemSol_iff_scalar]
  exact ⟨fun h t j ↦ (isScalarTanhODESol_iff (hz₀ j)).mp (h j) t,
    fun h j ↦ (isScalarTanhODESol_iff (hz₀ j)).mpr fun t ↦ h t j⟩

/-- Unique solvability (`∃!`) of the decoupled `N₁`-dimensional `tanh` Riccati ODE system. -/
theorem existsUnique_isTanhODESystemSol {N₁ : ℕ} (W₁ : Fin N₁ → ℝ) {z₀ : Fin N₁ → ℝ}
    (hz₀ : ∀ j, z₀ j ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃! z : ℝ → Fin N₁ → ℝ, IsTanhODESystemSol W₁ z₀ z :=
  ⟨fun t j ↦ Real.tanh (W₁ j * t + tanhBias (z₀ j)),
    (isTanhODESystemSol_iff hz₀).mpr fun _ _ ↦ rfl,
    fun _ hy ↦ funext₂ fun t j ↦ (isTanhODESystemSol_iff hz₀).mp hy t j⟩

/-- Closed-form linear readout `∑ j, W₂ j * tanh (W₁ j * t + b₁ j) + b₂` of the `tanh` ODE. -/
noncomputable def tanhODEReadout {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin N₁, W₂ j * Real.tanh (W₁ j * t + b₁ j) + b₂

lemma tanhODEReadout_def {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ) (b₁ : Fin N₁ → ℝ) (t : ℝ) :
    tanhODEReadout W₂ W₁ b₂ b₁ t = ∑ j : Fin N₁, W₂ j * Real.tanh (W₁ j * t + b₁ j) + b₂ := by rfl

/-- Exact coincidence between `tanhODEReadout` and the `Real.tanh` realization of
`ANN.singleHiddenLayer1D`. -/
@[grind =] theorem tanhODEReadout_eq_realize {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) (t : ℝ) : tanhODEReadout W₂ W₁ b₂ b₁ t =
      (ANN.singleHiddenLayer1D W₁ b₁ W₂ b₂).realize Real.tanh (fun _ ↦ t) 0 := by
  rw [tanhODEReadout_def, ANN.realize_singleHiddenLayer1D]

/-- Exact affine reparameterization rewriting every width-`N₁` `logisticODEReadout` as a width-`N₁`
`tanhODEReadout`. -/
theorem logisticODEReadout_eq_tanhODEReadout {N₁ : ℕ} (W₂ W₁ : Fin N₁ → ℝ) (b₂ : ℝ)
    (b₁ : Fin N₁ → ℝ) (t : ℝ) : logisticODEReadout W₂ W₁ b₂ b₁ t =
      tanhODEReadout (fun j ↦ W₂ j / 2) (fun j ↦ W₁ j / 2)
        (b₂ + ∑ j : Fin N₁, W₂ j / 2) (fun j ↦ b₁ j / 2) t := by
  rw [logisticODEReadout_def, tanhODEReadout_def,
    show ∑ j : Fin N₁, W₂ j / 2 * Real.tanh (W₁ j / 2 * t + b₁ j / 2) +
        (b₂ + ∑ j : Fin N₁, W₂ j / 2) =
      (∑ j : Fin N₁, W₂ j / 2 * Real.tanh (W₁ j / 2 * t + b₁ j / 2) +
        ∑ j : Fin N₁, W₂ j / 2) + b₂ by ring, ← Finset.sum_add_distrib]
  refine congrArg (· + b₂) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [tanh_eq_two_mul_sigmoid, show 2 * (W₁ j / 2 * t + b₁ j / 2) = W₁ j * t + b₁ j by ring]; ring

/-- **Uniform Approximation on `[0, T]` by Trajectories of Decoupled `tanh` Riccati ODE Systems**:
for any `0 < T`, any `f : ℝ → ℝ` continuous on `Set.Icc 0 T`, and any `0 < ε`, there exist `N₁`,
`W₁, W₂ : Fin N₁ → ℝ`, initial states `z₀ : Fin N₁ → ℝ` in `(-1, 1)`, `b₂ : ℝ`, and the unique ODE
trajectory `z` solving `IsTanhODESystemSol W₁ z₀ z` uniformly within `ε` of `f` on `[0, T]`. -/
theorem exists_isTanhODESystemSol_approx_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ : ℕ) (W₁ W₂ z₀ : Fin N₁ → ℝ) (b₂ : ℝ) (z : ℝ → Fin N₁ → ℝ),
      (∀ j, z₀ j ∈ Set.Ioo (-1 : ℝ) 1) ∧ IsTanhODESystemSol W₁ z₀ z ∧
      ∀ t ∈ Set.Icc 0 T, |f t - (∑ j : Fin N₁, W₂ j * z t j + b₂)| < ε := by
  obtain ⟨N₁, W₁, W₂, b₂, b₁, happrox⟩ := exists_logisticODEReadout_approx_Icc hT hf hε
  let z₀ : Fin N₁ → ℝ := fun j ↦ Real.tanh (b₁ j / 2)
  have hz₀ : ∀ j, z₀ j ∈ Set.Ioo (-1 : ℝ) 1 := fun j ↦ tanh_mem_Ioo (b₁ j / 2)
  let z : ℝ → Fin N₁ → ℝ := fun t j ↦ Real.tanh (W₁ j / 2 * t + b₁ j / 2)
  have hz_sol : IsTanhODESystemSol (fun j ↦ W₁ j / 2) z₀ z :=
    (isTanhODESystemSol_iff hz₀).mpr fun t j ↦ by simp [z, z₀, tanhBias_tanh]
  refine ⟨N₁, fun j ↦ W₁ j / 2, fun j ↦ W₂ j / 2, z₀, b₂ + ∑ j : Fin N₁, W₂ j / 2,
    z, hz₀, hz_sol, fun t ht ↦ ?_⟩
  have hsum : ∑ j : Fin N₁, W₂ j / 2 * z t j + (b₂ + ∑ j : Fin N₁, W₂ j / 2) =
      logisticODEReadout W₂ W₁ b₂ b₁ t := by
    rw [logisticODEReadout_eq_tanhODEReadout, tanhODEReadout_def]
  rw [hsum]; exact happrox t ht

end Papers.arxiv_2312_06857
