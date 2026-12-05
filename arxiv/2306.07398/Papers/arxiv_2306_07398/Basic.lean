/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alyaseen, Nikolay Atanasov, Jorge
   Cortes, "Continuity and Boundedness of Minimum-Norm CBF-Safe Controllers", arXiv:2306.07398v1,
   https://arxiv.org/abs/2306.07398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.RegularLevelSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Control Barrier Functions and Minimum-Norm Safe Controllers (Section 2)

Foundational definitions and Section 2 results for nonlinear control-affine systems
$\dot{x} = f(x) + G(x) u$ over an open domain $\mathcal{X} \subseteq \mathbb{R}^n$ with
$u \in \mathbb{R}^m$, Control Barrier Functions (CBFs), strong vs. weak CBFs, the minimum-norm
safe feedback controller $u^*(x)$, non-existence of bounded or continuous safe controllers when
$u^*$ is unbounded, the quadratic-program (QP) safety filter equivalence for a nominal controller
$u_{\mathrm{nom}}$, and closed-loop forward invariance under safe controllers
(`arXiv:2306.07398v1`, Section 2).

## Main declarations

* `Papers.arxiv_2306_07398.IsExtendedClassKOn`, `Papers.arxiv_2306_07398.IsExtendedClassK`:
  extended class-$\kappa$ functions on a set `s ⊆ ℝ` with `0 ∈ interior s` and on all of `ℝ`.
* `Papers.arxiv_2306_07398.controlAffineVec`, `Papers.arxiv_2306_07398.cbfSafeSet`,
  `Papers.arxiv_2306_07398.gradG`, `Papers.arxiv_2306_07398.cbfDriftMargin`,
  `Papers.arxiv_2306_07398.cbfInputSet`: control-affine vector field, nonnegative superlevel set
  $\mathcal{C}$, Lie-derivative input covector $(\nabla h(x) G(x))^T \in \mathbb{R}^m$, drift
  margin $\nabla h(x) f(x) + \alpha(h(x))$, and admissible CBF input set $K_{\mathrm{cbf}}(x)$.
* `Papers.arxiv_2306_07398.IsCBFOn`, `Papers.arxiv_2306_07398.IsStrongCBFWith`,
  `Papers.arxiv_2306_07398.IsStrongCBF`, `Papers.arxiv_2306_07398.IsWeakCBF`: CBF, strong CBF,
  and weak CBF predicates together with `IsCBFOn` projection lemmas.
* `Papers.arxiv_2306_07398.zeroControlSet`, `Papers.arxiv_2306_07398.nonzeroControlSet`,
  `Papers.arxiv_2306_07398.minNormSafeController`: partition
  $\mathcal{D} = \mathcal{D}_+ \sqcup \mathcal{D}_-$ and closed-form minimum-norm safe controller
  $u^*$, together with feasibility, exact norm formula, optimality, uniqueness, and non-existence
  of bounded or continuous safe controllers when $u^*$ is unbounded
  (`Papers.arxiv_2306_07398.not_isBounded_safe_controller_of_unbounded_minNorm`,
  `Papers.arxiv_2306_07398.not_exists_continuousOn_safe_controller_of_unbounded_minNorm`).
* `Papers.arxiv_2306_07398.nominalShiftedDrift`, `Papers.arxiv_2306_07398.qpSafetyFilter`,
  `Papers.arxiv_2306_07398.isMinOn_norm_sub_sq_qpSafetyFilter`,
  `Papers.arxiv_2306_07398.eq_qpSafetyFilter_of_norm_sub_sq_le`: nominal-controller QP safety
  filter reduction via the change of variables $u' = u - u_{\mathrm{nom}}(x)$.
* `Papers.arxiv_2306_07398.cbfDiscontSetAlpha`, `Papers.arxiv_2306_07398.cbfDiscontSet`:
  potential discontinuity sets $\mathcal{Z}_{h, \alpha}$ and $\mathcal{Z}_h$.
* `Papers.arxiv_2306_07398.cbf_forward_invariant_of_locallyLipschitz`,
  `Papers.arxiv_2306_07398.cbf_forward_invariant_of_isCBFOn`: forward invariance of
  $\mathcal{C}$ for closed-loop trajectories under a safe controller with the negative-sign
  extended class-$\kappa$ condition on $\mathcal{D}$ (no Lipschitzness of $\alpha$ required).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.07398v1`, Section 2):
* `\label{eq:mimoSystem}`: `Papers.arxiv_2306_07398.controlAffineVec`.
* `\label{def:CBFs}`, `\label{eq:cbfConditionD}`: `Papers.arxiv_2306_07398.IsExtendedClassKOn`,
  `Papers.arxiv_2306_07398.IsExtendedClassK`, `Papers.arxiv_2306_07398.cbfSafeSet`,
  `Papers.arxiv_2306_07398.cbfInputSet`, `Papers.arxiv_2306_07398.IsCBFOn`,
  `Papers.arxiv_2306_07398.IsStrongCBFWith`, `Papers.arxiv_2306_07398.IsStrongCBF`,
  `Papers.arxiv_2306_07398.IsWeakCBF`.
* Section 2 forward-invariance theorem (`[ADA-SC-ME-GN-KS-PT:19, Thm. 2]`, `main.tex:435-440`):
  `Papers.arxiv_2306_07398.cbf_forward_invariant_of_locallyLipschitz`,
  `Papers.arxiv_2306_07398.cbf_forward_invariant_of_isCBFOn`.
* `\label{pr:boundednessProb}` motivation (`main.tex:467-470`):
  `Papers.arxiv_2306_07398.norm_minNormSafeController_le_of_mem`,
  `Papers.arxiv_2306_07398.not_isBounded_safe_controller_of_unbounded_minNorm`,
  `Papers.arxiv_2306_07398.not_exists_continuousOn_safe_controller_of_unbounded_minNorm`.
* Section 2 QP safety filter reduction (`main.tex:477-482`):
  `Papers.arxiv_2306_07398.nominalShiftedDrift`, `Papers.arxiv_2306_07398.qpSafetyFilter`,
  `Papers.arxiv_2306_07398.sub_mem_cbfInputSet_nominalShiftedDrift_iff`,
  `Papers.arxiv_2306_07398.qpSafetyFilter_mem`,
  `Papers.arxiv_2306_07398.isMinOn_norm_sub_sq_qpSafetyFilter`,
  `Papers.arxiv_2306_07398.eq_qpSafetyFilter_of_norm_sub_sq_le`.
* `\label{eq:min-norm-piecewise}` and `\label{eq:minnorm}`:
  `Papers.arxiv_2306_07398.zeroControlSet`, `Papers.arxiv_2306_07398.nonzeroControlSet`,
  `Papers.arxiv_2306_07398.minNormSafeController`,
  `Papers.arxiv_2306_07398.minNormSafeController_mem`,
  `Papers.arxiv_2306_07398.isMinOn_norm_sq_minNormSafeController`,
  `Papers.arxiv_2306_07398.eq_minNormSafeController_of_norm_sq_le`.
* `\label{eq:Z}` and Section 4 discontinuity sets: `Papers.arxiv_2306_07398.cbfDiscontSetAlpha`,
  `Papers.arxiv_2306_07398.cbfDiscontSet`.

## Formalization Notes

None in Section 2 definitions and closed-form controller characterizations.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Extended class-κ functions -/

section ExtendedClassK

/-- An extended class-$\kappa$ function on `s ⊆ ℝ` (with `0 ∈ interior s`): continuous and
strictly increasing on `s`, vanishing at `0`. -/
def IsExtendedClassKOn (s : Set ℝ) (α : ℝ → ℝ) : Prop :=
  (0 : ℝ) ∈ interior s ∧ ContinuousOn α s ∧ StrictMonoOn α s ∧ α 0 = 0

/-- A globally defined extended class-$\kappa$ function `α : ℝ → ℝ`. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ StrictMono α ∧ α 0 = 0

/-- Definitional unfolding of `IsExtendedClassKOn`. -/
theorem isExtendedClassKOn_def (s : Set ℝ) (α : ℝ → ℝ) :
    IsExtendedClassKOn s α =
      ((0 : ℝ) ∈ interior s ∧ ContinuousOn α s ∧ StrictMonoOn α s ∧ α 0 = 0) := by
  rfl

/-- Equivalence characterization of `IsExtendedClassKOn`. -/
@[simp, grind =]
theorem isExtendedClassKOn_iff (s : Set ℝ) (α : ℝ → ℝ) :
    IsExtendedClassKOn s α ↔
      (0 : ℝ) ∈ interior s ∧ ContinuousOn α s ∧ StrictMonoOn α s ∧ α 0 = 0 := by
  rfl

/-- Definitional unfolding of `IsExtendedClassK`. -/
theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α = (Continuous α ∧ StrictMono α ∧ α 0 = 0) := by
  rfl

/-- Equivalence characterization of `IsExtendedClassK`. -/
@[simp, grind =]
theorem isExtendedClassK_iff (α : ℝ → ℝ) :
    IsExtendedClassK α ↔ Continuous α ∧ StrictMono α ∧ α 0 = 0 := by
  rfl

/-- Global extended class-$\kappa$ functions coincide with `IsExtendedClassKOn Set.univ`. -/
theorem isExtendedClassK_iff_on_univ (α : ℝ → ℝ) :
    IsExtendedClassK α ↔ IsExtendedClassKOn Set.univ α := by
  simp [isExtendedClassK_iff, isExtendedClassKOn_iff, continuousOn_univ, strictMonoOn_univ]

namespace IsExtendedClassKOn

variable {s : Set ℝ} {α : ℝ → ℝ}

/-- For an extended class-$\kappa$ function on `s`, `0` lies in `interior s`. -/
theorem zero_mem_interior (h : IsExtendedClassKOn s α) : (0 : ℝ) ∈ interior s := h.1

/-- For an extended class-$\kappa$ function on `s`, `0` belongs to `s`. -/
theorem zero_mem (h : IsExtendedClassKOn s α) : (0 : ℝ) ∈ s := interior_subset h.1

/-- Continuity of an extended class-$\kappa$ function on its domain `s`. -/
theorem continuousOn (h : IsExtendedClassKOn s α) : ContinuousOn α s := h.2.1

/-- Continuity at `0` of an extended class-$\kappa$ function on `s`. -/
theorem continuousAt_zero (h : IsExtendedClassKOn s α) : ContinuousAt α 0 :=
  h.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp h.zero_mem_interior)

/-- Strict monotonicity of an extended class-$\kappa$ function on `s`. -/
theorem strictMonoOn (h : IsExtendedClassKOn s α) : StrictMonoOn α s := h.2.2.1

/-- An extended class-$\kappa$ function vanishes at `0`. -/
theorem map_zero (h : IsExtendedClassKOn s α) : α 0 = 0 := h.2.2.2

/-- Nonnegativity of `α r` for `0 ≤ r` in `s`. -/
theorem nonneg_of_nonneg (h : IsExtendedClassKOn s α) {r : ℝ} (hr : r ∈ s) (hr0 : 0 ≤ r) :
    0 ≤ α r := by
  rcases eq_or_lt_of_le hr0 with rfl | hpos
  · exact h.map_zero.ge
  · rw [← h.map_zero]
    exact (h.strictMonoOn h.zero_mem hr hpos).le

/-- Strict positivity of `α r` for `0 < r` in `s`. -/
theorem pos_of_pos (h : IsExtendedClassKOn s α) {r : ℝ} (hr : r ∈ s) (hr0 : 0 < r) :
    0 < α r := by
  rw [← h.map_zero]
  exact h.strictMonoOn h.zero_mem hr hr0

/-- Strict negativity of `α r` for `r < 0` in `s`. -/
theorem neg_of_neg (h : IsExtendedClassKOn s α) {r : ℝ} (hr : r ∈ s) (hr0 : r < 0) :
    α r < 0 := by
  rw [← h.map_zero]
  exact h.strictMonoOn hr h.zero_mem hr0

end IsExtendedClassKOn

/-- The identity map is a global extended class-$\kappa$ function. -/
theorem isExtendedClassK_id : IsExtendedClassK id :=
  ⟨continuous_id, strictMono_id, rfl⟩

/-- The identity map is extended class-$\kappa$ on any set containing `0` in its interior. -/
theorem isExtendedClassKOn_id {s : Set ℝ} (hs : (0 : ℝ) ∈ interior s) : IsExtendedClassKOn s id :=
  ⟨hs, continuousOn_id, strictMonoOn_id, rfl⟩

end ExtendedClassK

/-! ### 2. Control-affine systems, CBFs, and the min-norm controller -/

section ControlBarrierDefs

variable {n m : ℕ}

/-- Control-affine vector field $\dot{x} = f(x) + G(x) u$ with column fields `g : Fin m → ...`. -/
def controlAffineVec (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  f x + ∑ i : Fin m, u i • g i x

/-- Definitional unfolding of `controlAffineVec`. -/
theorem controlAffineVec_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    controlAffineVec f g u x = f x + ∑ i : Fin m, u i • g i x := by
  rfl

/-- Evaluation lemma for `controlAffineVec`. -/
@[simp, grind =]
theorem controlAffineVec_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    controlAffineVec f g u x = f x + ∑ i : Fin m, u i • g i x := by
  rfl

/-- The nonnegative superlevel set $\mathcal{C} = \{x \in \mathcal{X} \mid h(x) \ge 0\}$. -/
def cbfSafeSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | 0 ≤ h x}

/-- Definitional unfolding of `cbfSafeSet`. -/
theorem cbfSafeSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    cbfSafeSet X h = {x ∈ X | 0 ≤ h x} := by
  rfl

/-- Membership characterization for `cbfSafeSet`. -/
@[simp, grind =]
theorem mem_cbfSafeSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cbfSafeSet X h ↔ x ∈ X ∧ 0 ≤ h x := by
  rfl

/-- The transposed Lie-derivative covector $(\nabla h(x) G(x))^T \in \mathbb{R}^m$, whose
`i`-th component equals `⟪gradient h x, g i x⟫_ℝ`. -/
def gradG (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ ⟪gradient h x, g i x⟫_ℝ

/-- Definitional unfolding of `gradG`. -/
theorem gradG_def (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradG g h x = WithLp.toLp 2 fun i ↦ ⟪gradient h x, g i x⟫_ℝ := by
  rfl

/-- Coordinate evaluation of `gradG`. -/
@[simp, grind =]
theorem gradG_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    gradG g h x i = ⟪gradient h x, g i x⟫_ℝ := by
  rfl

/-- The inner product of `gradG g h x` with an input `u` equals
`⟪gradient h x, ∑ i, u i • g i x⟫_ℝ`. -/
theorem inner_gradG_eq (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    ⟪gradG g h x, u⟫_ℝ = ⟪gradient h x, ∑ i : Fin m, u i • g i x⟫_ℝ := by
  rw [PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradG_apply, real_inner_smul_right, RCLike.inner_apply, conj_trivial]

/-- Squared Euclidean norm of `gradG g h x`. -/
theorem norm_sq_gradG (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradG g h x‖ ^ 2 = ∑ i : Fin m, ⟪gradient h x, g i x⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradG_apply, Real.norm_eq_abs, sq_abs]

/-- Vanishing characterization for `gradG g h x`. -/
@[simp, grind =]
theorem gradG_eq_zero_iff {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    gradG g h x = 0 ↔ ∀ i : Fin m, ⟪gradient h x, g i x⟫_ℝ = 0 := by
  rw [PiLp.ext_iff]
  simp only [gradG_apply, PiLp.zero_apply]

/-- Drift CBF margin $N(x) = \nabla h(x) f(x) + \alpha(h(x))$. -/
def cbfDriftMargin (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gradient h x, f x⟫_ℝ + α (h x)

/-- Definitional unfolding of `cbfDriftMargin`. -/
theorem cbfDriftMargin_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cbfDriftMargin f h α x = ⟪gradient h x, f x⟫_ℝ + α (h x) := by
  rfl

/-- Evaluation lemma for `cbfDriftMargin`. -/
@[simp, grind =]
theorem cbfDriftMargin_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cbfDriftMargin f h α x = ⟪gradient h x, f x⟫_ℝ + α (h x) := by
  rfl

/-- Admissible CBF control input set $K_{\mathrm{cbf}}(x)$ at state `x`. -/
def cbfInputSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | 0 ≤ cbfDriftMargin f h α x + ⟪gradG g h x, u⟫_ℝ}

/-- Definitional unfolding of `cbfInputSet`. -/
theorem cbfInputSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cbfInputSet f g h α x = {u | 0 ≤ cbfDriftMargin f h α x + ⟪gradG g h x, u⟫_ℝ} := by
  rfl

/-- Membership characterization of `cbfInputSet`. -/
@[simp, grind =]
theorem mem_cbfInputSet_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cbfInputSet f g h α x ↔ 0 ≤ cbfDriftMargin f h α x + ⟪gradG g h x, u⟫_ℝ := by
  rfl

/-- Closed-loop Lie derivative identity:
`⟪gradient h x, controlAffineVec f g u x⟫_ℝ + α (h x)` equals
`cbfDriftMargin f h α x + ⟪gradG g h x, u⟫_ℝ`. -/
theorem inner_gradient_controlAffineVec_add
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient h x, controlAffineVec f g u x⟫_ℝ + α (h x) =
      cbfDriftMargin f h α x + ⟪gradG g h x, u⟫_ℝ := by
  rw [controlAffineVec_apply, inner_add_right, inner_gradG_eq, cbfDriftMargin_apply]
  ring

/-- Control Barrier Function predicate: `h ∈ C¹(X)` is a CBF for `(f, g)` on `X` with extended
class-$\kappa$ function `α : s → ℝ` and domain `D` (`C ⊆ D ⊆ X`) if `∇ h(x) ≠ 0` on `∂ C` and
`K_cbf(x)` is nonempty for all `x ∈ D`. -/
def IsCBFOn (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set ℝ) (α : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen X ∧
    LocallyLipschitzOn X f ∧
    (∀ i, LocallyLipschitzOn X (g i)) ∧
    ContDiffOn ℝ 1 h X ∧
    IsExtendedClassKOn s α ∧
    cbfSafeSet X h ⊆ D ∧
    D ⊆ X ∧
    (∀ x ∈ D, h x ∈ s) ∧
    (∀ x ∈ frontier (cbfSafeSet X h), gradient h x ≠ 0) ∧
    ∀ x ∈ D, (cbfInputSet f g h α x).Nonempty

/-- Definitional unfolding of `IsCBFOn`. -/
theorem isCBFOn_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set ℝ) (α : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsCBFOn X f g h s α D =
      (IsOpen X ∧
        LocallyLipschitzOn X f ∧
        (∀ i, LocallyLipschitzOn X (g i)) ∧
        ContDiffOn ℝ 1 h X ∧
        IsExtendedClassKOn s α ∧
        cbfSafeSet X h ⊆ D ∧
        D ⊆ X ∧
        (∀ x ∈ D, h x ∈ s) ∧
        (∀ x ∈ frontier (cbfSafeSet X h), gradient h x ≠ 0) ∧
        ∀ x ∈ D, (cbfInputSet f g h α x).Nonempty) := by
  rfl

/-- Equivalence characterization of `IsCBFOn`. -/
@[simp, grind =]
theorem isCBFOn_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))} :
    IsCBFOn X f g h s α D ↔
      IsOpen X ∧
        LocallyLipschitzOn X f ∧
        (∀ i, LocallyLipschitzOn X (g i)) ∧
        ContDiffOn ℝ 1 h X ∧
        IsExtendedClassKOn s α ∧
        cbfSafeSet X h ⊆ D ∧
        D ⊆ X ∧
        (∀ x ∈ D, h x ∈ s) ∧
        (∀ x ∈ frontier (cbfSafeSet X h), gradient h x ≠ 0) ∧
        ∀ x ∈ D, (cbfInputSet f g h α x).Nonempty := by
  rfl

namespace IsCBFOn

variable {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}

/-- The state-space domain `X` of a CBF is open. -/
theorem isOpen_domain (hcbf : IsCBFOn X f g h s α D) : IsOpen X := hcbf.1

/-- The drift vector field `f` of a CBF is locally Lipschitz on `X`. -/
theorem locallyLipschitzOn_drift (hcbf : IsCBFOn X f g h s α D) : LocallyLipschitzOn X f :=
  hcbf.2.1

/-- Each input vector field column `g i` of a CBF is locally Lipschitz on `X`. -/
theorem locallyLipschitzOn_input (hcbf : IsCBFOn X f g h s α D) (i : Fin m) :
    LocallyLipschitzOn X (g i) :=
  hcbf.2.2.1 i

/-- A CBF `h` is continuously differentiable (`C¹`) on `X`. -/
theorem contDiffOn (hcbf : IsCBFOn X f g h s α D) : ContDiffOn ℝ 1 h X :=
  hcbf.2.2.2.1

/-- The comparison function `α` of a CBF is an extended class-$\kappa$ function on `s`. -/
theorem isExtendedClassKOn (hcbf : IsCBFOn X f g h s α D) : IsExtendedClassKOn s α :=
  hcbf.2.2.2.2.1

/-- The safe set `cbfSafeSet X h` is contained in the validation domain `D`. -/
theorem cbfSafeSet_subset (hcbf : IsCBFOn X f g h s α D) : cbfSafeSet X h ⊆ D :=
  hcbf.2.2.2.2.2.1

/-- The validation domain `D` is contained in `X`. -/
theorem subset_domain (hcbf : IsCBFOn X f g h s α D) : D ⊆ X :=
  hcbf.2.2.2.2.2.2.1

/-- The barrier function `h` maps `D` into the domain `s` of `α`. -/
theorem mapsTo_extendedDomain (hcbf : IsCBFOn X f g h s α D) : MapsTo h D s :=
  hcbf.2.2.2.2.2.2.2.1

/-- The gradient `gradient h` does not vanish on `frontier (cbfSafeSet X h)`. -/
theorem gradient_ne_zero_of_mem_frontier (hcbf : IsCBFOn X f g h s α D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (cbfSafeSet X h)) :
    gradient h x ≠ 0 :=
  hcbf.2.2.2.2.2.2.2.2.1 x hx

/-- The admissible control input set `cbfInputSet f g h α x` is nonempty for every `x ∈ D`. -/
theorem nonempty_cbfInputSet (hcbf : IsCBFOn X f g h s α D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    (cbfInputSet f g h α x).Nonempty :=
  hcbf.2.2.2.2.2.2.2.2.2 x hx

end IsCBFOn

/-- `h` is a strong CBF for `(f, g, α)` on `X` if it admits an open domain `D` validating the CBF
condition. -/
def IsStrongCBFWith (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set ℝ) (α : ℝ → ℝ) : Prop :=
  ∃ D, IsOpen D ∧ IsCBFOn X f g h s α D

/-- Definitional unfolding of `IsStrongCBFWith`. -/
theorem isStrongCBFWith_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set ℝ) (α : ℝ → ℝ) :
    IsStrongCBFWith X f g h s α = ∃ D, IsOpen D ∧ IsCBFOn X f g h s α D := by
  rfl

/-- Equivalence characterization of `IsStrongCBFWith`. -/
@[simp, grind =]
theorem isStrongCBFWith_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ} :
    IsStrongCBFWith X f g h s α ↔ ∃ D, IsOpen D ∧ IsCBFOn X f g h s α D := by
  rfl

/-- `h` is a strong CBF on `X` if it admits an extended class-$\kappa$ function `α` on some
neighborhood `s` of `0` and an open set `D` validating the CBF condition. -/
def IsStrongCBF (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ s α D, IsOpen D ∧ IsCBFOn X f g h s α D

/-- Definitional unfolding of `IsStrongCBF`. -/
theorem isStrongCBF_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStrongCBF X f g h = ∃ s α D, IsOpen D ∧ IsCBFOn X f g h s α D := by
  rfl

/-- Equivalence characterization of `IsStrongCBF`. -/
@[simp, grind =]
theorem isStrongCBF_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrongCBF X f g h ↔ ∃ s α D, IsOpen D ∧ IsCBFOn X f g h s α D := by
  rfl

/-- `h` is a weak CBF on `X` if it is a CBF (admits some `(s, α, D)`) that is not a strong CBF. -/
def IsWeakCBF (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∃ s α D, IsCBFOn X f g h s α D) ∧ ¬ IsStrongCBF X f g h

/-- Definitional unfolding of `IsWeakCBF`. -/
theorem isWeakCBF_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeakCBF X f g h = ((∃ s α D, IsCBFOn X f g h s α D) ∧ ¬ IsStrongCBF X f g h) := by
  rfl

/-- Equivalence characterization of `IsWeakCBF`. -/
@[simp, grind =]
theorem isWeakCBF_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeakCBF X f g h ↔ (∃ s α D, IsCBFOn X f g h s α D) ∧ ¬ IsStrongCBF X f g h := by
  rfl

/-- The zero-control subset $\mathcal{D}_+ = \{x \in \mathcal{D} \mid N(x) \ge 0\}$. -/
def zeroControlSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ D | 0 ≤ cbfDriftMargin f h α x}

/-- The active-control subset $\mathcal{D}_- = \{x \in \mathcal{D} \mid N(x) < 0\}$. -/
def nonzeroControlSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ D | cbfDriftMargin f h α x < 0}

/-- The minimum-norm safe feedback controller
$u^*(x) = \arg\min_{u \in K_{\mathrm{cbf}}(x)} \|u\|^2$. -/
def minNormSafeController (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  minNormHalfSpace (gradG g h x) (cbfDriftMargin f h α x)

/-- Potential discontinuity set $\mathcal{Z}_{h, \alpha} \subseteq \mathcal{C}$ where both the
drift margin and control gain vanish. -/
def cbfDiscontSetAlpha (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ cbfSafeSet X h | cbfDriftMargin f h α x = 0 ∧ gradG g h x = 0}

/-- Intrinsic safe-set discontinuity locus
$\mathcal{Z}_h = \{x \in \partial \mathcal{C} \mid \nabla h(x) f(x) = 0 \land
\nabla h(x) G(x) = 0\}$. -/
def cbfDiscontSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ frontier (cbfSafeSet X h) | ⟪gradient h x, f x⟫_ℝ = 0 ∧ gradG g h x = 0}

/-- Definitional unfolding of `zeroControlSet`. -/
theorem zeroControlSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    zeroControlSet f h α D = {x ∈ D | 0 ≤ cbfDriftMargin f h α x} := by
  rfl

/-- Definitional unfolding of `nonzeroControlSet`. -/
theorem nonzeroControlSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    nonzeroControlSet f h α D = {x ∈ D | cbfDriftMargin f h α x < 0} := by
  rfl

/-- Definitional unfolding of `minNormSafeController`. -/
theorem minNormSafeController_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    minNormSafeController f g h α x = minNormHalfSpace (gradG g h x) (cbfDriftMargin f h α x) := by
  rfl

/-- Definitional unfolding of `cbfDiscontSetAlpha`. -/
theorem cbfDiscontSetAlpha_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) :
    cbfDiscontSetAlpha X f g h α =
      {x ∈ cbfSafeSet X h | cbfDriftMargin f h α x = 0 ∧ gradG g h x = 0} := by
  rfl

/-- Definitional unfolding of `cbfDiscontSet`. -/
theorem cbfDiscontSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    cbfDiscontSet X f g h =
      {x ∈ frontier (cbfSafeSet X h) | ⟪gradient h x, f x⟫_ℝ = 0 ∧ gradG g h x = 0} := by
  rfl

@[simp, grind =]
theorem mem_zeroControlSet_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroControlSet f h α D ↔ x ∈ D ∧ 0 ≤ cbfDriftMargin f h α x := by
  rfl

@[simp, grind =]
theorem mem_nonzeroControlSet_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonzeroControlSet f h α D ↔ x ∈ D ∧ cbfDriftMargin f h α x < 0 := by
  rfl

@[simp, grind =]
theorem mem_cbfDiscontSetAlpha_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cbfDiscontSetAlpha X f g h α ↔
      x ∈ cbfSafeSet X h ∧ cbfDriftMargin f h α x = 0 ∧ gradG g h x = 0 := by
  rfl

@[simp, grind =]
theorem mem_cbfDiscontSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cbfDiscontSet X f g h ↔
      x ∈ frontier (cbfSafeSet X h) ∧ ⟪gradient h x, f x⟫_ℝ = 0 ∧ gradG g h x = 0 := by
  rfl

end ControlBarrierDefs

/-! ### 3. Superlevel geometry, closed-form optimality, and QP safety filters -/

section BasicProperties

variable {n m : ℕ}

section SuperlevelLocal

variable {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ}

/-- If `X` is open, `x ∈ X`, `h` is continuous at `x`, and `0 < h x`, then `x` lies in the
interior of `cbfSafeSet X h`. -/
theorem mem_interior_cbfSafeSet_of_pos (hX : IsOpen X) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    (hcont : ContinuousAt h x) (hpos : 0 < h x) : x ∈ interior (cbfSafeSet X h) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hX.mem_nhds hx, hcont.eventually (Ioi_mem_nhds hpos)] with y hyX hypos
  exact mem_cbfSafeSet_iff.mpr ⟨hyX, hypos.le⟩

/-- If `x ∈ X ∩ frontier (cbfSafeSet X h)` and `h` is continuous at `x`, then `h x = 0`. -/
theorem apply_eq_zero_of_mem_frontier_cbfSafeSet (hX : IsOpen X) {x : EuclideanSpace ℝ (Fin n)}
    (hxX : x ∈ X) (hxfr : x ∈ frontier (cbfSafeSet X h)) (hcont : ContinuousAt h x) :
    h x = 0 := by
  have hxfr' : x ∈ frontier {y | 0 ≤ h y} := by
    refine ⟨?_, ?_⟩
    · rw [mem_closure_iff_nhds]
      intro U hU
      have hUX : U ∩ X ∈ 𝓝 x := inter_mem hU (hX.mem_nhds hxX)
      obtain ⟨y, hyUX, hyC⟩ := mem_closure_iff_nhds.mp hxfr.1 (U ∩ X) hUX
      exact ⟨y, hyUX.1, (mem_cbfSafeSet_iff.mp hyC).2⟩
    · intro hxint
      apply hxfr.2
      rw [mem_interior_iff_mem_nhds] at hxint ⊢
      filter_upwards [hX.mem_nhds hxX, hxint] with y hyX hyge
      exact mem_cbfSafeSet_iff.mpr ⟨hyX, hyge⟩
  exact apply_eq_zero_of_mem_frontier_superlevel hcont hxfr'

/-- If `h` has nonzero gradient at `x ∈ X` with `h x = 0`, then
`x ∈ frontier (cbfSafeSet X h)`. -/
theorem mem_frontier_cbfSafeSet_of_gradient_ne_zero
    {x : EuclideanSpace ℝ (Fin n)} (hxX : x ∈ X) (hdiff : DifferentiableAt ℝ h x)
    (hzero : h x = 0) (hg : gradient h x ≠ 0) : x ∈ frontier (cbfSafeSet X h) := by
  have hL : fderiv ℝ h x ≠ 0 := by
    intro h0
    apply hg
    rw [gradient, h0, map_zero]
  have hfr' := mem_frontier_superlevel_of_fderiv_ne_zero hdiff.hasFDerivAt hzero hL
  refine ⟨subset_closure (mem_cbfSafeSet_iff.mpr ⟨hxX, hzero.ge⟩), fun hxint ↦ hfr'.2 ?_⟩
  rw [mem_interior_iff_mem_nhds] at hxint ⊢
  filter_upwards [hxint] with y hy
  exact (mem_cbfSafeSet_iff.mp hy).2

/-- If `x ∈ interior (cbfSafeSet X h)` and `h x = 0`, then `gradient h x = 0`. -/
theorem gradient_eq_zero_of_mem_interior_cbfSafeSet_of_eq_zero
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior (cbfSafeSet X h)) (hzero : h x = 0) :
    gradient h x = 0 := by
  have hxint' : x ∈ interior {y | 0 ≤ h y} := by
    rw [mem_interior_iff_mem_nhds] at hx ⊢
    filter_upwards [hx] with y hy
    exact (mem_cbfSafeSet_iff.mp hy).2
  have hf := fderiv_eq_zero_of_mem_interior_superlevel_of_eq_zero hxint' hzero
  rw [gradient, hf, map_zero]

/-- On a closed (in particular compact) safe set `C = cbfSafeSet X h ⊆ X`, every boundary point
belongs to `C` and hence to `X`. -/
theorem frontier_cbfSafeSet_subset_of_isClosed (hclosed : IsClosed (cbfSafeSet X h)) :
    frontier (cbfSafeSet X h) ⊆ cbfSafeSet X h :=
  hclosed.frontier_subset

end SuperlevelLocal

section MinNormAPI

variable {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}
  {D : Set (EuclideanSpace ℝ (Fin n))}

/-- When the drift margin is nonnegative, `minNormSafeController` evaluates to `0`. -/
@[grind =]
theorem minNormSafeController_of_nonneg {x : EuclideanSpace ℝ (Fin n)}
    (hx : 0 ≤ cbfDriftMargin f h α x) :
    minNormSafeController f g h α x = 0 := by
  rw [minNormSafeController_def]
  exact minNormHalfSpace_of_nonneg (gradG g h x) hx

/-- When the drift margin is strictly negative, `minNormSafeController` equals the explicit
normalized Lie-derivative covector. -/
@[grind =]
theorem minNormSafeController_of_neg {x : EuclideanSpace ℝ (Fin n)}
    (hx : cbfDriftMargin f h α x < 0) :
    minNormSafeController f g h α x =
      (-(cbfDriftMargin f h α x / ‖gradG g h x‖ ^ 2)) • gradG g h x := by
  rw [minNormSafeController_def]
  exact minNormHalfSpace_of_neg (gradG g h x) hx

/-- On `nonzeroControlSet`, the CBF feasibility condition forces `gradG g h x ≠ 0`. -/
theorem gradG_ne_zero_of_mem_nonzeroControlSet (hcbf : IsCBFOn X f g h s α D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonzeroControlSet f h α D) :
    gradG g h x ≠ 0 := by
  obtain ⟨u, hu⟩ := hcbf.nonempty_cbfInputSet (mem_nonzeroControlSet_iff.mp hx).1
  intro hzero
  rw [mem_cbfInputSet_iff, hzero, inner_zero_left, add_zero] at hu
  linarith [(mem_nonzeroControlSet_iff.mp hx).2]

/-- Partition of `D` into `D₊` and `D₋`. -/
theorem zeroControlSet_union_nonzeroControlSet :
    zeroControlSet f h α D ∪ nonzeroControlSet f h α D = D := by
  ext x
  simp only [mem_union, mem_zeroControlSet_iff, mem_nonzeroControlSet_iff]
  constructor
  · rintro (h1 | h2)
    · exact h1.1
    · exact h2.1
  · intro hx
    rcases le_or_gt 0 (cbfDriftMargin f h α x) with hge | hlt
    · exact Or.inl ⟨hx, hge⟩
    · exact Or.inr ⟨hx, hlt⟩

/-- Disjointness of `D₊` and `D₋`. -/
theorem disjoint_zeroControlSet_nonzeroControlSet :
    Disjoint (zeroControlSet f h α D) (nonzeroControlSet f h α D) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  linarith [(mem_zeroControlSet_iff.mp h1).2, (mem_nonzeroControlSet_iff.mp h2).2]

/-- Feasibility of `minNormSafeController` at every `x ∈ D` for a CBF. -/
theorem minNormSafeController_mem (hcbf : IsCBFOn X f g h s α D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    minNormSafeController f g h α x ∈ cbfInputSet f g h α x := by
  rw [minNormSafeController_def, mem_cbfInputSet_iff]
  refine minNormHalfSpace_mem ?_
  by_cases hnonneg : 0 ≤ cbfDriftMargin f h α x
  · exact Or.inl hnonneg
  · exact Or.inr (gradG_ne_zero_of_mem_nonzeroControlSet hcbf
      (mem_nonzeroControlSet_iff.mpr ⟨hx, not_le.mp hnonneg⟩))

/-- Norm formula for `minNormSafeController` on `D₋`. -/
theorem norm_minNormSafeController_of_neg (hcbf : IsCBFOn X f g h s α D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonzeroControlSet f h α D) :
    ‖minNormSafeController f g h α x‖ = -cbfDriftMargin f h α x / ‖gradG g h x‖ := by
  rw [minNormSafeController_def]
  exact norm_minNormHalfSpace_of_neg (mem_nonzeroControlSet_iff.mp hx).2
    (gradG_ne_zero_of_mem_nonzeroControlSet hcbf hx)

/-- Pointwise norm lower bound: every admissible input `u ∈ cbfInputSet f g h α x` satisfies
`‖minNormSafeController f g h α x‖ ≤ ‖u‖`. -/
theorem norm_minNormSafeController_le_of_mem {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ cbfInputSet f g h α x) :
    ‖minNormSafeController f g h α x‖ ≤ ‖u‖ := by
  rw [minNormSafeController_def]
  exact norm_minNormHalfSpace_le (mem_cbfInputSet_iff.mp hu)

/-- Optimality: `minNormSafeController` minimizes `‖u‖ ^ 2` over `K_cbf(x)`. -/
theorem isMinOn_norm_sq_minNormSafeController (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ 2) (cbfInputSet f g h α x)
      (minNormSafeController f g h α x) := by
  rw [minNormSafeController_def, cbfInputSet_def]
  exact isMinOn_norm_sq_minNormHalfSpace (gradG g h x) (cbfDriftMargin f h α x)

/-- Optimality: `minNormSafeController` minimizes `‖u‖` over `K_cbf(x)`. -/
theorem isMinOn_norm_minNormSafeController (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn norm (cbfInputSet f g h α x) (minNormSafeController f g h α x) := by
  rw [minNormSafeController_def, cbfInputSet_def]
  exact isMinOn_norm_minNormHalfSpace (gradG g h x) (cbfDriftMargin f h α x)

/-- Uniqueness: any `u ∈ K_cbf(x)` with `‖u‖ ^ 2 ≤ ‖u^*(x)‖ ^ 2` equals `u^*(x)`. -/
theorem eq_minNormSafeController_of_norm_sq_le {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ cbfInputSet f g h α x)
    (hle : ‖u‖ ^ 2 ≤ ‖minNormSafeController f g h α x‖ ^ 2) :
    u = minNormSafeController f g h α x := by
  rw [minNormSafeController_def] at hle ⊢
  exact eq_minNormHalfSpace_of_norm_le (mem_cbfInputSet_iff.mp hu)
    (le_of_sq_le_sq hle (norm_nonneg _))

/-- If `minNormSafeController` is unbounded on a set `S`, then no safe feedback controller
`uSafe` satisfying `uSafe x ∈ cbfInputSet f g h α x` on `S` is bounded on `S`. -/
theorem not_isBounded_safe_controller_of_unbounded_minNorm
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {uSafe : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (huSafe : ∀ x ∈ S, uSafe x ∈ cbfInputSet f g h α x)
    (hunbdd : ¬ IsBounded (minNormSafeController f g h α '' S)) :
    ¬ IsBounded (uSafe '' S) := by
  intro hbdd
  apply hunbdd
  rw [isBounded_iff_forall_norm_le] at hbdd ⊢
  obtain ⟨R, hR⟩ := hbdd
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hxS, rfl⟩
  exact (norm_minNormSafeController_le_of_mem (huSafe x hxS)).trans
    (hR (uSafe x) (mem_image_of_mem uSafe hxS))

/-- On a compact safe set `C = cbfSafeSet X h`, if `minNormSafeController` is unbounded on `C`,
then there does not exist any feedback controller `uSafe` that is continuous on `C` and satisfies
`uSafe x ∈ cbfInputSet f g h α x` for all `x ∈ C`. -/
theorem not_exists_continuousOn_safe_controller_of_unbounded_minNorm
    (hcomp : IsCompact (cbfSafeSet X h))
    (hunbdd : ¬ IsBounded (minNormSafeController f g h α '' cbfSafeSet X h)) :
    ¬ ∃ uSafe : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        ContinuousOn uSafe (cbfSafeSet X h) ∧
        ∀ x ∈ cbfSafeSet X h, uSafe x ∈ cbfInputSet f g h α x := by
  rintro ⟨uSafe, hcont, huSafe⟩
  exact not_isBounded_safe_controller_of_unbounded_minNorm huSafe hunbdd
    (hcomp.image_of_continuousOn hcont).isBounded

end MinNormAPI

section QPSafetyFilter

variable {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}
  {D : Set (EuclideanSpace ℝ (Fin n))}

/-- Nominal-shifted drift vector field $f_{\mathrm{nom}}(x) = f(x) + G(x) u_{\mathrm{nom}}(x)$
induced by the change of control variables $u' = u - u_{\mathrm{nom}}(x)$. -/
def nominalShiftedDrift (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  controlAffineVec f g (uNom x) x

/-- Definitional unfolding of `nominalShiftedDrift`. -/
theorem nominalShiftedDrift_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nominalShiftedDrift f g uNom x = controlAffineVec f g (uNom x) x := by
  rfl

/-- Evaluation lemma for `nominalShiftedDrift`. -/
@[simp, grind =]
theorem nominalShiftedDrift_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nominalShiftedDrift f g uNom x = controlAffineVec f g (uNom x) x := by
  rfl

/-- Quadratic-program (QP) safety filter minimizing `‖u - uNom x‖ ^ 2` over `cbfInputSet f g h α x`
via the change of variables `u' = u - uNom x`. -/
def qpSafetyFilter (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  uNom x + minNormSafeController (nominalShiftedDrift f g uNom) g h α x

/-- Definitional unfolding of `qpSafetyFilter`. -/
theorem qpSafetyFilter_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    qpSafetyFilter f g h α uNom x =
      uNom x + minNormSafeController (nominalShiftedDrift f g uNom) g h α x := by
  rfl

/-- Change-of-variables identity for the drift margin under $f_{\mathrm{nom}}(x) = f(x) + G(x)
u_{\mathrm{nom}}(x)$. -/
theorem cbfDriftMargin_nominalShiftedDrift
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    cbfDriftMargin (nominalShiftedDrift f g uNom) h α x =
      cbfDriftMargin f h α x + ⟪gradG g h x, uNom x⟫_ℝ := by
  rw [cbfDriftMargin_apply, nominalShiftedDrift_apply]
  exact inner_gradient_controlAffineVec_add f g h α (uNom x) x

/-- Change-of-variables equivalence for admissible CBF inputs: `u` satisfies the CBF inequality for
`(f, g)` iff `u' = u - uNom x` satisfies the CBF inequality for `(nominalShiftedDrift f g uNom, g)`.
-/
theorem sub_mem_cbfInputSet_nominalShiftedDrift_iff
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u - uNom x ∈ cbfInputSet (nominalShiftedDrift f g uNom) g h α x ↔
      u ∈ cbfInputSet f g h α x := by
  rw [mem_cbfInputSet_iff, mem_cbfInputSet_iff, cbfDriftMargin_nominalShiftedDrift,
    inner_sub_right]
  constructor <;> intro h0 <;> linarith

/-- Feasibility of the QP safety filter `qpSafetyFilter f g h α uNom x` at every `x ∈ D`. -/
theorem qpSafetyFilter_mem (hcbf : IsCBFOn X f g h s α D)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    qpSafetyFilter f g h α uNom x ∈ cbfInputSet f g h α x := by
  rw [← sub_mem_cbfInputSet_nominalShiftedDrift_iff, qpSafetyFilter_def, add_sub_cancel_left,
    minNormSafeController_def, mem_cbfInputSet_iff]
  refine minNormHalfSpace_mem ?_
  by_cases hnonneg : 0 ≤ cbfDriftMargin (nominalShiftedDrift f g uNom) h α x
  · exact Or.inl hnonneg
  · refine Or.inr ?_
    obtain ⟨u, hu⟩ := hcbf.nonempty_cbfInputSet hx
    have hu' := sub_mem_cbfInputSet_nominalShiftedDrift_iff (uNom := uNom).mpr hu
    intro hzero
    rw [mem_cbfInputSet_iff, hzero, inner_zero_left, add_zero] at hu'
    exact hnonneg hu'

/-- Optimality of the QP safety filter: `qpSafetyFilter f g h α uNom x` minimizes the squared
deviation `‖u - uNom x‖ ^ 2` over `cbfInputSet f g h α x`. -/
theorem isMinOn_norm_sub_sq_qpSafetyFilter
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u - uNom x‖ ^ 2) (cbfInputSet f g h α x)
      (qpSafetyFilter f g h α uNom x) := by
  intro u hu
  have hu' : u - uNom x ∈ cbfInputSet (nominalShiftedDrift f g uNom) g h α x :=
    sub_mem_cbfInputSet_nominalShiftedDrift_iff.mpr hu
  have hmin := isMinOn_norm_sq_minNormSafeController (f := nominalShiftedDrift f g uNom)
    (g := g) (h := h) (α := α) x hu'
  simpa [qpSafetyFilter_def, add_sub_cancel_left] using hmin

/-- Uniqueness of the QP safety filter: any `u ∈ cbfInputSet f g h α x` with squared deviation at
most that of `qpSafetyFilter f g h α uNom x` equals `qpSafetyFilter f g h α uNom x`. -/
theorem eq_qpSafetyFilter_of_norm_sub_sq_le
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ cbfInputSet f g h α x)
    (hle : ‖u - uNom x‖ ^ 2 ≤ ‖qpSafetyFilter f g h α uNom x - uNom x‖ ^ 2) :
    u = qpSafetyFilter f g h α uNom x := by
  have hu' : u - uNom x ∈ cbfInputSet (nominalShiftedDrift f g uNom) g h α x :=
    sub_mem_cbfInputSet_nominalShiftedDrift_iff.mpr hu
  rw [qpSafetyFilter_def, add_sub_cancel_left] at hle
  have heq := eq_minNormSafeController_of_norm_sq_le hu' hle
  rw [qpSafetyFilter_def, ← heq, add_sub_cancel]

end QPSafetyFilter

/-! ### 4. Closed-loop forward invariance under safe controllers -/

section ForwardInvariance

variable {n m : ℕ}

/-- **CBF Safety and Forward-Invariance Theorem**: if `h` is differentiable on an open set `X`,
`α` satisfies the negative-sign property `h y < 0 → α (h y) < 0` on `D` (`D ⊆ X`), `uBar`
satisfies the CBF condition `uBar y ∈ cbfInputSet f g h α y` on `D`, and `x : ℝ → ℝ^n` is a
forward trajectory of the closed-loop system $\dot{x} = f(x) + G(x) \bar u(x)$ staying in `D` on
`[0, ∞)` with `x 0 ∈ cbfSafeSet X h`, then `x t ∈ cbfSafeSet X h` for all `t ≥ 0` (by the mean
value theorem, requiring no Lipschitz hypothesis on `α`). -/
theorem cbf_forward_invariant_of_locallyLipschitz
    {X D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hX : IsOpen X) (hDX : D ⊆ X)
    (hdiff : DifferentiableOn ℝ h X)
    (hα_neg : ∀ y ∈ D, h y < 0 → α (h y) < 0)
    (huBar : ∀ y ∈ D, uBar y ∈ cbfInputSet f g h α y)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ cbfSafeSet X h)
    (hxD : ∀ t : ℝ, 0 ≤ t → x t ∈ D)
    (hxODE : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt x (controlAffineVec f g (uBar (x t)) (x t)) (Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → x t ∈ cbfSafeSet X h := by
  intro T hT
  refine mem_cbfSafeSet_iff.mpr ⟨hDX (hxD T hT), ?_⟩
  by_contra hneg
  have hnegT : h (x T) < 0 := not_le.mp hneg
  have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦ (hxODE t ht).continuousWithinAt
  have hhx_cont : ContinuousOn (h ∘ x) (Ici 0) :=
    (hdiff.continuousOn).comp hx_cont fun t ht ↦ hDX (hxD t ht)
  let S : Set ℝ := {t ∈ Icc 0 T | 0 ≤ h (x t)}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hT⟩, (mem_cbfSafeSet_iff.mp hx0).2⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S :=
    (hhx_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun hEq ↦ by
    linarith [hEq ▸ ht₀_mem.2, hnegT]
  have hh_lt : ∀ t ∈ Ioc t₀ T, h (x t) < 0 := fun t ht ↦ by_contra fun hge ↦ by
    have hmemS : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hge⟩
    exact not_lt_of_ge (le_csSup hS_bdd hmemS) ht.1
  have ht₀_zero : h (x t₀) = 0 := by
    refine le_antisymm ?_ ht₀_mem.2
    have hne : (𝓝[Ioc t₀ T] t₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]
      infer_instance
    refine le_of_tendsto
      ((hhx_cont t₀ ht₀_mem.1.1).mono fun (t : ℝ) (ht : t ∈ Ioc t₀ T) ↦
        ht₀_mem.1.1.trans ht.1.le) ?_
    exact eventually_nhdsWithin_of_forall fun t ht ↦ (hh_lt t ht).le
  have hhx_cont_Icc : ContinuousOn (h ∘ x) (Icc t₀ T) :=
    hhx_cont.mono fun t ht ↦ ht₀_mem.1.1.trans ht.1
  let d : ℝ → ℝ := fun t ↦ ⟪gradient h (x t), controlAffineVec f g (uBar (x t)) (x t)⟫_ℝ
  have hhx_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt (h ∘ x) (d t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt ht₀_mem.1.1 ht.1
    have hx_diff : DifferentiableAt ℝ h (x t) :=
      (hdiff (x t) (hDX (hxD t ht0.le))).differentiableAt (hX.mem_nhds (hDX (hxD t ht0.le)))
    have hx_deriv : HasDerivAt x (controlAffineVec f g (uBar (x t)) (x t)) t :=
      (hxODE t ht0.le).hasDerivAt (Ici_mem_nhds ht0)
    have hcomp := hx_diff.hasFDerivAt.comp_hasDerivAt t hx_deriv
    rwa [← inner_gradient_left] at hcomp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (h ∘ x) d ht₀_lt hhx_cont_Icc hhx_deriv
  have hc_pos : 0 ≤ c := ht₀_mem.1.1.trans hc.1.le
  have hc_neg : h (x c) < 0 := hh_lt c ⟨hc.1, hc.2.le⟩
  have hαc : α (h (x c)) < 0 := hα_neg (x c) (hxD c hc_pos) hc_neg
  have hcbf_c := huBar (x c) (hxD c hc_pos)
  rw [mem_cbfInputSet_iff, ← inner_gradient_controlAffineVec_add] at hcbf_c
  have hdc_pos : 0 < d c := by
    dsimp only [d]
    linarith
  have hnum_pos : 0 < (h ∘ x) T - (h ∘ x) t₀ :=
    (div_pos_iff_of_pos_right (sub_pos.mpr ht₀_lt)).mp (hslope ▸ hdc_pos)
  simp only [Function.comp_apply, ht₀_zero, sub_zero] at hnum_pos
  linarith

/-- **CBF Safety and Forward-Invariance Theorem** specialized to an `IsCBFOn` witness: any
forward closed-loop trajectory `x` starting in `cbfSafeSet X h` and staying in `D` under a safe
feedback `uBar y ∈ cbfInputSet f g h α y` remains in `cbfSafeSet X h` for all `t ≥ 0`. -/
theorem cbf_forward_invariant_of_isCBFOn
    {X D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hcbf : IsCBFOn X f g h s α D)
    (huBar : ∀ y ∈ D, uBar y ∈ cbfInputSet f g h α y)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ cbfSafeSet X h)
    (hxD : ∀ t : ℝ, 0 ≤ t → x t ∈ D)
    (hxODE : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt x (controlAffineVec f g (uBar (x t)) (x t)) (Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → x t ∈ cbfSafeSet X h :=
  cbf_forward_invariant_of_locallyLipschitz hcbf.isOpen_domain hcbf.subset_domain
    (hcbf.contDiffOn.differentiableOn one_ne_zero)
    (fun _ hy hh ↦ hcbf.isExtendedClassKOn.neg_of_neg (hcbf.mapsTo_extendedDomain hy) hh)
    huBar hx0 hxD hxODE

end ForwardInvariance

end BasicProperties

end Papers.arxiv_2306_07398

end
