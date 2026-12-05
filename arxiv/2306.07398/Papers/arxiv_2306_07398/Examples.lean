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

public import Papers.arxiv_2306_07398.Discontinuity

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Double-Integrator Weak CBF Examples and Strong-CBF Witness

Formalization of the Section 3 double-integrator weak Control Barrier Function (CBF) examples from
`arXiv:2306.07398v1`, together with a positive 2D nonlinear strong-CBF witness jointly
instantiating the continuity, local Lipschitzness, and boundedness criteria on compact safe sets.

Both double-integrator examples study the unit-disk barrier $h(x) = 1 - \|x\|^2$ on $\mathbb{R}^2$
under the drift vector field $f(x) = (x_2, 0)$ with single-input vector fields $G_1(x) = (0, 1)$
and $G_2(x) = (0, x_2^2)$:

1. Under $G_1(x) = (0, 1)$, $h$ is a weak CBF on $\mathbb{R}^2$ (valid on $\mathcal{D} =
   \mathcal{C}$ for every extended class-$\kappa$ function $\alpha$ defined on $[0, 1]$, but on no
   open superset of $\mathcal{C}$), with boundary and potential discontinuity loci
   $\mathcal{Z}_h = \mathcal{Z}_{h,\alpha} = \{(\pm 1, 0)\}$. For $\alpha = \mathrm{id}$, the
   minimum-norm safe controller $u_1^*$ is continuous on $\mathcal{C} \setminus \{(\pm 1, 0)\}$,
   satisfies $\lim_{x \to (1, 0),\, x \in \mathcal{D}_+} u_1^*(x) = 0$ and
   $\limsup_{x \to (1, 0),\, x \in \mathcal{D}_-} \|u_1^*(x)\| = 1$, and is therefore discontinuous
   at $(1, 0)$ yet uniformly bounded on $\mathcal{C}$ with $\|u_1^*(x)\| \le 1$.
2. Under $G_2(x) = (0, x_2^2)$, $h$ is again a weak CBF with the same discontinuity loci
   $\mathcal{Z}_h = \mathcal{Z}_{h,\alpha} = \{(\pm 1, 0)\}$, and $u_2^*$ is continuous on
   $\mathcal{C} \setminus \{(\pm 1, 0)\}$ for $\alpha = \mathrm{id}$. However,
   $\lim_{x \to (1, 0),\, x \in \mathcal{D}_+} u_2^*(x) = 0$ whereas
   $\limsup_{x \to (1, 0),\, x \in \mathcal{D}_-} \|u_2^*(x)\| = +\infty$ (witnessed along
   $\gamma_-(t) = (1 - t^2, t) \in \mathcal{D}_-$ as $t \to 0^+$), so $u_2^*$ is neither continuous
   nor bounded on $\mathcal{C}$.
3. Under dissipative drift $f(x) = -x$ with $G_1(x) = (0, 1)$, $h(x) = 1 - \|x\|^2$, and
   $\alpha = \mathrm{id}$, $h$ is a strong CBF on $\mathbb{R}^2$ with
   $\mathcal{Z}_{h,\mathrm{id}} = \emptyset$, jointly instantiating
   `Papers.arxiv_2306_07398.locallyLipschitzOn_minNormSafeController_of_discontSetAlpha_empty`
   and `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_of_isCompact`.

## Main declarations

* `Papers.arxiv_2306_07398.doubleIntDrift`, `Papers.arxiv_2306_07398.doubleIntInput₁`,
  `Papers.arxiv_2306_07398.doubleIntInput₂`, `Papers.arxiv_2306_07398.unitDiskBarrier`,
  `Papers.arxiv_2306_07398.doubleIntDrift_def`, `Papers.arxiv_2306_07398.doubleIntInput₁_def`,
  `Papers.arxiv_2306_07398.doubleIntInput₂_def`, `Papers.arxiv_2306_07398.unitDiskBarrier_def`,
  `Papers.arxiv_2306_07398.contDiff_unitDiskBarrier`,
  `Papers.arxiv_2306_07398.gradient_unitDiskBarrier`,
  `Papers.arxiv_2306_07398.cbfSafeSet_unitDiskBarrier_eq_closedBall`: double-integrator dynamics,
  unit-disk barrier, smoothness, gradient, safe-set geometry, and Lie-derivative APIs.
* `Papers.arxiv_2306_07398.isCBFOn_doubleInt₁`, `Papers.arxiv_2306_07398.isWeakCBF_doubleInt₁`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_doubleInt₁`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_doubleInt₁_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_doubleInt₁_id`,
  `Papers.arxiv_2306_07398.norm_minNormSafeController_doubleInt₁_of_neg`,
  `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_doubleInt₁_sdiff`,
  `Papers.arxiv_2306_07398.norm_minNormSafeController_doubleInt₁_le_one`,
  `Papers.arxiv_2306_07398.tendsto_minNormSafeController_doubleInt₁_nhdsWithin_zeroSet`,
  `Papers.arxiv_2306_07398.limsup_norm_minNormSafeController_doubleInt₁_nhdsWithin_nonzeroSet`,
  `Papers.arxiv_2306_07398.not_continuousOn_minNormSafeController_doubleInt₁`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_doubleInt₁`: weak CBF with
  bounded discontinuous minimum-norm safe controller.
* `Papers.arxiv_2306_07398.isCBFOn_doubleInt₂`, `Papers.arxiv_2306_07398.isWeakCBF_doubleInt₂`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_doubleInt₂`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_doubleInt₂_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_doubleInt₂_id`,
  `Papers.arxiv_2306_07398.norm_minNormSafeController_doubleInt₂_of_neg`,
  `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_doubleInt₂_sdiff`,
  `Papers.arxiv_2306_07398.tendsto_minNormSafeController_doubleInt₂_nhdsWithin_zeroSet`,
  `Papers.arxiv_2306_07398.limsup_norm_minNormSafeController_doubleInt₂_nhdsWithin_nonzeroSet`,
  `Papers.arxiv_2306_07398.not_isBounded_image_minNormSafeController_doubleInt₂`,
  `Papers.arxiv_2306_07398.not_continuousOn_minNormSafeController_doubleInt₂`: weak CBF with
  unbounded discontinuous minimum-norm safe controller.
* `Papers.arxiv_2306_07398.strongCBF_unitDisk_witness`: positive 2D strong-CBF witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.07398v1`, Section 3):
* `\label{ex:doubleIntegrator1}` (`main.tex:716-766`):
  `Papers.arxiv_2306_07398.doubleIntDrift`, `Papers.arxiv_2306_07398.doubleIntInput₁`,
  `Papers.arxiv_2306_07398.unitDiskBarrier`, `Papers.arxiv_2306_07398.isCBFOn_doubleInt₁`,
  `Papers.arxiv_2306_07398.isWeakCBF_doubleInt₁`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_doubleInt₁`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_doubleInt₁_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_doubleInt₁_id`,
  `Papers.arxiv_2306_07398.minNormSafeController_doubleInt₁_of_mem_zeroControlSet`,
  `Papers.arxiv_2306_07398.norm_minNormSafeController_doubleInt₁_of_neg`,
  `Papers.arxiv_2306_07398.norm_minNormSafeController_doubleInt₁_of_neg_of_pos`,
  `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_doubleInt₁_sdiff`,
  `Papers.arxiv_2306_07398.tendsto_minNormSafeController_doubleInt₁_along_zeroSet`,
  `Papers.arxiv_2306_07398.tendsto_norm_minNormSafeController_doubleInt₁_along_nonzeroSet`,
  `Papers.arxiv_2306_07398.norm_minNormSafeController_doubleInt₁_le_one`,
  `Papers.arxiv_2306_07398.tendsto_minNormSafeController_doubleInt₁_nhdsWithin_zeroSet`,
  `Papers.arxiv_2306_07398.limsup_norm_minNormSafeController_doubleInt₁_nhdsWithin_nonzeroSet`,
  `Papers.arxiv_2306_07398.not_continuousOn_minNormSafeController_doubleInt₁`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_doubleInt₁`.
* `\label{ex:unboundedEg}` (`main.tex:773-793`):
  `Papers.arxiv_2306_07398.doubleIntInput₂`, `Papers.arxiv_2306_07398.isCBFOn_doubleInt₂`,
  `Papers.arxiv_2306_07398.isWeakCBF_doubleInt₂`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_doubleInt₂`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_doubleInt₂_eq`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_doubleInt₂_id`,
  `Papers.arxiv_2306_07398.minNormSafeController_doubleInt₂_of_mem_zeroControlSet`,
  `Papers.arxiv_2306_07398.norm_minNormSafeController_doubleInt₂_of_neg`,
  `Papers.arxiv_2306_07398.norm_minNormSafeController_doubleInt₂_of_neg_of_pos`,
  `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_doubleInt₂_sdiff`,
  `Papers.arxiv_2306_07398.tendsto_minNormSafeController_doubleInt₂_along_zeroSet`,
  `Papers.arxiv_2306_07398.tendsto_norm_minNormSafeController_doubleInt₂_atTop`,
  `Papers.arxiv_2306_07398.tendsto_minNormSafeController_doubleInt₂_nhdsWithin_zeroSet`,
  `Papers.arxiv_2306_07398.limsup_norm_minNormSafeController_doubleInt₂_nhdsWithin_nonzeroSet`,
  `Papers.arxiv_2306_07398.not_isBounded_image_minNormSafeController_doubleInt₂`,
  `Papers.arxiv_2306_07398.not_continuousOn_minNormSafeController_doubleInt₂`.

## Formalization Notes

Two minor notational slips in Section 3 of `arXiv:2306.07398v1` (`main.tex:752-765`, `781-785`):
* On $\mathcal{D}_-$, the displayed norm formulas omit absolute values on $x_2$ in the denominators
  ($2 x_2$ and $2 x_2^3$ instead of $|2 x_2|$ and $2 |x_2|^3$, matching when $x_2 > 0$). Both the
  general absolute-value form and the $x_2 > 0$ specialization are proved below.
* In `\label{ex:doubleIntegrator1}` (`main.tex:762`), the limit value `$= 1$` after
  `$\limsup_{x \to (1, 0), x \in \mathcal{D}_-} |u_1^*(x)|$` is omitted in the compiled text;
  `Papers.arxiv_2306_07398.limsup_norm_minNormSafeController_doubleInt₁_nhdsWithin_nonzeroSet`
  establishes that this limit superior equals `1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace Topology

/-! ### 1. Double-integrator systems and unit-disk barrier -/

section DoubleIntegratorDefs

/-- Double-integrator drift vector field `f(x) = (x₂, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def doubleIntDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 1) • EuclideanSpace.single 0 (1 : ℝ)

/-- Constant single-input vector field `G₁(x) = (0, 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def doubleIntInput₁ : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ EuclideanSpace.single 1 (1 : ℝ)

/-- Degenerate single-input vector field `G₂(x) = (0, x₂²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def doubleIntInput₂ : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ x ↦ (x 1) ^ 2 • EuclideanSpace.single 1 (1 : ℝ)

/-- Unit-disk barrier function `h(x) = 1 - ‖x‖² = 1 - x₁² - x₂²` on `EuclideanSpace ℝ (Fin 2)`. -/
def unitDiskBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ‖x‖ ^ 2

/-- Definitional unfolding of `doubleIntDrift`. -/
theorem doubleIntDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntDrift x = (x 1) • EuclideanSpace.single 0 (1 : ℝ) := by rfl

/-- First coordinate of `doubleIntDrift`. -/
@[simp, grind =]
theorem doubleIntDrift_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntDrift x 0 = x 1 := by simp [doubleIntDrift]

/-- Second coordinate of `doubleIntDrift`. -/
@[simp, grind =]
theorem doubleIntDrift_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntDrift x 1 = 0 := by simp [doubleIntDrift]

/-- Definitional unfolding of `doubleIntInput₁`. -/
theorem doubleIntInput₁_def (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntInput₁ i x = EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- Evaluation of `doubleIntInput₁`. -/
@[simp, grind =]
theorem doubleIntInput₁_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntInput₁ i x = EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- First coordinate of `doubleIntInput₁`. -/
@[grind =]
theorem doubleIntInput₁_apply_zero (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntInput₁ i x 0 = 0 := by simp [doubleIntInput₁]

/-- Second coordinate of `doubleIntInput₁`. -/
@[grind =]
theorem doubleIntInput₁_apply_one (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntInput₁ i x 1 = 1 := by simp [doubleIntInput₁]

/-- Definitional unfolding of `doubleIntInput₂`. -/
theorem doubleIntInput₂_def (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntInput₂ i x = (x 1) ^ 2 • EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- Evaluation of `doubleIntInput₂`. -/
@[simp, grind =]
theorem doubleIntInput₂_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntInput₂ i x = (x 1) ^ 2 • EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- First coordinate of `doubleIntInput₂`. -/
@[grind =]
theorem doubleIntInput₂_apply_zero (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntInput₂ i x 0 = 0 := by simp [doubleIntInput₂]

/-- Second coordinate of `doubleIntInput₂`. -/
@[grind =]
theorem doubleIntInput₂_apply_one (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleIntInput₂ i x 1 = (x 1) ^ 2 := by simp [doubleIntInput₂]

/-- Definitional unfolding of `unitDiskBarrier`. -/
theorem unitDiskBarrier_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskBarrier x = 1 - ‖x‖ ^ 2 := by rfl

/-- Evaluation of `unitDiskBarrier`. -/
@[simp, grind =]
theorem unitDiskBarrier_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskBarrier x = 1 - ‖x‖ ^ 2 := by rfl

private lemma norm_sq_eucl2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

/-- Coordinate formula `h(x) = 1 - x₁² - x₂²` for `unitDiskBarrier`. -/
theorem unitDiskBarrier_eq_sub_sq (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskBarrier x = 1 - (x 0) ^ 2 - (x 1) ^ 2 := by
  rw [unitDiskBarrier_apply, norm_sq_eucl2]; ring

/-- The unit-disk barrier `unitDiskBarrier` is smooth of arbitrary order `k` on `ℝ²`. -/
theorem contDiff_unitDiskBarrier {k : WithTop ℕ∞} : ContDiff ℝ k unitDiskBarrier := by
  have hfn : unitDiskBarrier = fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ := by
    ext z; rw [unitDiskBarrier_apply, real_inner_self_eq_norm_sq]
  rw [hfn]; exact contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)

/-- The gradient of `unitDiskBarrier` at `x` is `(-2 : ℝ) • x`. -/
@[simp, grind =]
theorem gradient_unitDiskBarrier (x : EuclideanSpace ℝ (Fin 2)) :
    gradient unitDiskBarrier x = (-2 : ℝ) • x := by
  have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).neg.const_add (1 : ℝ)
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) + (-fun t ↦ ⟪id t, id t⟫_ℝ) y) =
      unitDiskBarrier := by ext z; simp [unitDiskBarrier_apply, sub_eq_add_neg]
  have hlin : -((fderivInnerCLM ℝ (x, x)).comp ((ContinuousLinearMap.id ℝ _).prod
      (ContinuousLinearMap.id ℝ _))) = (-2 : ℝ) • innerSL ℝ x := by
    ext v
    simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v x]; ring
  rw [hfn, id_eq, hlin] at h1
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) ((-2 : ℝ) • x) =
      (-2 : ℝ) • innerSL ℝ x := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ h1)).gradient

/-- The safe set of `unitDiskBarrier` on `Set.univ` is the closed unit disk `closedBall 0 1`. -/
theorem cbfSafeSet_unitDiskBarrier_eq_closedBall :
    cbfSafeSet Set.univ unitDiskBarrier = Metric.closedBall 0 1 := by
  ext z
  rw [mem_cbfSafeSet_iff, mem_closedBall_zero_iff]
  simp only [mem_univ, true_and, unitDiskBarrier_apply, sub_nonneg]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩

/-- The safe set of `unitDiskBarrier` on `Set.univ` is compact. -/
theorem isCompact_cbfSafeSet_unitDiskBarrier :
    IsCompact (cbfSafeSet Set.univ unitDiskBarrier) := by
  rw [cbfSafeSet_unitDiskBarrier_eq_closedBall]; exact isCompact_closedBall 0 1

/-- The boundary of the safe set of `unitDiskBarrier` on `Set.univ` is the unit circle
`sphere 0 1`. -/
theorem frontier_cbfSafeSet_unitDiskBarrier :
    frontier (cbfSafeSet Set.univ unitDiskBarrier) = Metric.sphere 0 1 := by
  rw [cbfSafeSet_unitDiskBarrier_eq_closedBall, frontier_closedBall' 0 1]

/-- Lie-derivative input covector `gradG` for `doubleIntInput₁` and `unitDiskBarrier`. -/
theorem gradG_doubleIntInput₁ (x : EuclideanSpace ℝ (Fin 2)) :
    gradG doubleIntInput₁ unitDiskBarrier x = (-2 * x 1) • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  rw [Subsingleton.elim i 0, gradG_apply, gradient_unitDiskBarrier, doubleIntInput₁_apply,
    real_inner_smul_left, EuclideanSpace.inner_single_right]
  simp

/-- Coordinate evaluation of `gradG` for `doubleIntInput₁` and `unitDiskBarrier`. -/
@[grind =]
theorem gradG_doubleIntInput₁_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    gradG doubleIntInput₁ unitDiskBarrier x i = -2 * x 1 := by
  rw [gradG_doubleIntInput₁, Subsingleton.elim i 0]; simp

/-- Lie-derivative input covector `gradG` for `doubleIntInput₂` and `unitDiskBarrier`. -/
theorem gradG_doubleIntInput₂ (x : EuclideanSpace ℝ (Fin 2)) :
    gradG doubleIntInput₂ unitDiskBarrier x =
      (-2 * (x 1) ^ 3) • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  rw [Subsingleton.elim i 0, gradG_apply, gradient_unitDiskBarrier, doubleIntInput₂_apply,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, mul_one, PiLp.smul_apply, PiLp.single_apply, ite_true,
    smul_eq_mul]
  ring

/-- Coordinate evaluation of `gradG` for `doubleIntInput₂` and `unitDiskBarrier`. -/
@[grind =]
theorem gradG_doubleIntInput₂_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    gradG doubleIntInput₂ unitDiskBarrier x i = -2 * (x 1) ^ 3 := by
  rw [gradG_doubleIntInput₂, Subsingleton.elim i 0]; simp

/-- Drift CBF margin for `doubleIntDrift` and `unitDiskBarrier`. -/
@[grind =]
theorem cbfDriftMargin_doubleInt (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cbfDriftMargin doubleIntDrift unitDiskBarrier α x =
      -2 * x 0 * x 1 + α (unitDiskBarrier x) := by
  rw [cbfDriftMargin_apply, gradient_unitDiskBarrier, doubleIntDrift_def, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real]; ring

end DoubleIntegratorDefs

/-! ### Private regularity, boundary, curve, and filter helper lemmas -/

section SharedHelpers

private lemma locallyLipschitzOn_doubleIntDrift : LocallyLipschitzOn Set.univ doubleIntDrift := by
  rw [locallyLipschitzOn_univ]
  have hcd : ContDiff ℝ 1 doubleIntDrift := by
    rw [show doubleIntDrift = fun x ↦ (x 1) • EuclideanSpace.single 0 (1 : ℝ) from
      funext doubleIntDrift_def]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const
  exact hcd.locallyLipschitz

private lemma locallyLipschitzOn_doubleIntInput₁ (i : Fin 1) :
    LocallyLipschitzOn Set.univ (doubleIntInput₁ i) := by
  rw [show doubleIntInput₁ i = fun _ ↦ EuclideanSpace.single 1 (1 : ℝ) from
    funext (doubleIntInput₁_def i)]
  exact (LipschitzWith.const (EuclideanSpace.single 1 (1 : ℝ))).locallyLipschitz.locallyLipschitzOn

private lemma locallyLipschitzOn_doubleIntInput₂ (i : Fin 1) :
    LocallyLipschitzOn Set.univ (doubleIntInput₂ i) := by
  rw [locallyLipschitzOn_univ]
  have hcd : ContDiff ℝ 1 (doubleIntInput₂ i) := by
    rw [show doubleIntInput₂ i = fun x ↦ (x 1) ^ 2 • EuclideanSpace.single 1 (1 : ℝ) from
      funext (doubleIntInput₂_def i)]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2).smul contDiff_const
  exact hcd.locallyLipschitz

private lemma gradient_ne_zero_on_frontier_unitDiskBarrier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (cbfSafeSet Set.univ unitDiskBarrier)) :
    gradient unitDiskBarrier x ≠ 0 := by
  rw [frontier_cbfSafeSet_unitDiskBarrier, mem_sphere_zero_iff_norm] at hx
  rw [gradient_unitDiskBarrier]
  refine smul_ne_zero (by norm_num) fun hx0 ↦ ?_
  rw [hx0, norm_zero] at hx; norm_num at hx

private lemma unitDiskBarrier_mem_Icc_of_mem_cbfSafeSet {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ cbfSafeSet Set.univ unitDiskBarrier) : unitDiskBarrier x ∈ Icc (0 : ℝ) 1 :=
  ⟨(mem_cbfSafeSet_iff.mp hx).2, by rw [unitDiskBarrier_apply]; linarith [sq_nonneg ‖x‖]⟩

private lemma cbfInputSet_nonempty_of_nonneg_or_gradG_ne_zero
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hor : 0 ≤ cbfDriftMargin f h α x ∨ gradG g h x ≠ 0) : (cbfInputSet f g h α x).Nonempty :=
  ⟨minNormHalfSpace (gradG g h x) (cbfDriftMargin f h α x),
    mem_cbfInputSet_iff.mpr (minNormHalfSpace_mem hor)⟩

private lemma gradG_doubleIntInput₁_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    gradG doubleIntInput₁ unitDiskBarrier x = 0 ↔ x 1 = 0 := by
  rw [gradG_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun hx1 i ↦ by rw [← gradG_apply, gradG_doubleIntInput₁_apply, hx1]; ring⟩
  have hi := h0 0; rw [← gradG_apply, gradG_doubleIntInput₁_apply] at hi; linarith

private lemma gradG_doubleIntInput₂_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    gradG doubleIntInput₂ unitDiskBarrier x = 0 ↔ x 1 = 0 := by
  rw [gradG_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun hx1 i ↦ by rw [← gradG_apply, gradG_doubleIntInput₂_apply, hx1]; ring⟩
  have hi := h0 0; rw [← gradG_apply, gradG_doubleIntInput₂_apply] at hi
  by_contra hx1; exact mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) (pow_ne_zero 3 hx1) hi

private lemma not_isStrongCBF_doubleInt
    {g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hvan : ∀ x : EuclideanSpace ℝ (Fin 2), x 1 = 0 → gradG g unitDiskBarrier x = 0) :
    ¬ IsStrongCBF Set.univ doubleIntDrift g unitDiskBarrier := by
  rw [isStrongCBF_iff]
  rintro ⟨s, α, D, hD_open, hcbf⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_D : e₀ ∈ D := hcbf.cbfSafeSet_subset (by rw [mem_cbfSafeSet_iff]; simp [e₀])
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hD_open e₀ he₀_D
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  let xBar : EuclideanSpace ℝ (Fin 2) := (1 + ε) • e₀
  have hxBar_D : xBar ∈ D := hball <| by
    rw [Metric.mem_ball, dist_eq_norm,
      show xBar - e₀ = ε • e₀ by dsimp only [xBar]; rw [add_smul, one_smul, add_sub_cancel_left],
      norm_smul, Real.norm_of_nonneg hε_pos.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
    dsimp only [ε]; linarith
  have hxBar1 : xBar 1 = 0 := by simp [xBar, e₀]
  have hh_neg : unitDiskBarrier xBar < 0 := by
    rw [unitDiskBarrier_eq_sub_sq, show xBar 0 = 1 + ε by simp [xBar, e₀], hxBar1]
    nlinarith [hε_pos]
  have hα_neg := hcbf.isExtendedClassKOn.neg_of_neg (hcbf.mapsTo_extendedDomain hxBar_D) hh_neg
  have hmargin_nn := cbfDriftMargin_nonneg_of_gradG_eq_zero hcbf hxBar_D (hvan xBar hxBar1)
  rw [cbfDriftMargin_doubleInt, hxBar1] at hmargin_nn; linarith

private lemma eq_single_or_neg_single_of_norm_eq_one_and_coord1_eq_zero
    {x : EuclideanSpace ℝ (Fin 2)} (hnorm : ‖x‖ = 1) (hx1 : x 1 = 0) :
    x = EuclideanSpace.single 0 (1 : ℝ) ∨ x = (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
  have hsq : (x 0) ^ 2 = 1 := by
    have h2 : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by rw [← norm_sq_eucl2, hnorm, one_pow]
    rw [hx1] at h2; linarith
  rcases sq_eq_one_iff.mp hsq with hx0 | hx0
  · left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; ext i; fin_cases i <;> simp [hx0, hx1]

private lemma cbfDiscontSet_doubleInt_eq
    {g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg_iff : ∀ x : EuclideanSpace ℝ (Fin 2), gradG g unitDiskBarrier x = 0 ↔ x 1 = 0) :
    cbfDiscontSet Set.univ doubleIntDrift g unitDiskBarrier =
      {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := by
  ext x
  rw [mem_cbfDiscontSet_iff, frontier_cbfSafeSet_unitDiskBarrier, mem_sphere_zero_iff_norm,
    hg_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hnorm, _, hx1⟩ ↦
    eq_single_or_neg_single_of_norm_eq_one_and_coord1_eq_zero hnorm hx1, ?_⟩
  rintro (rfl | rfl) <;>
    exact ⟨by simp, by rw [gradient_unitDiskBarrier, doubleIntDrift_def]; simp, by simp⟩

private lemma cbfDiscontSetAlpha_doubleInt_eq
    {g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg_iff : ∀ x : EuclideanSpace ℝ (Fin 2), gradG g unitDiskBarrier x = 0 ↔ x 1 = 0)
    {s : Set ℝ} {α : ℝ → ℝ} (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) :
    cbfDiscontSetAlpha Set.univ doubleIntDrift g unitDiskBarrier α =
      {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := by
  ext x
  rw [mem_cbfDiscontSetAlpha_iff, cbfDriftMargin_doubleInt, hg_iff,
    mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hxC, hmargin, hx1⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [hx1, mul_zero, zero_add] at hmargin
    have hh0 : unitDiskBarrier x = 0 := by
      refine le_antisymm ?_ (mem_cbfSafeSet_iff.mp hxC).2
      by_contra hgt; push Not at hgt
      linarith [hα.pos_of_pos (hs (unitDiskBarrier_mem_Icc_of_mem_cbfSafeSet hxC)) hgt]
    rw [unitDiskBarrier_apply, sub_eq_zero] at hh0
    exact eq_single_or_neg_single_of_norm_eq_one_and_coord1_eq_zero
      (by nlinarith [norm_nonneg x]) hx1
  · rcases hx with rfl | rfl <;>
      exact ⟨mem_cbfSafeSet_iff.mpr ⟨trivial, by simp⟩, by simp [hα.map_zero], by simp⟩

private def doubleIntZeroCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • EuclideanSpace.single 0 (1 : ℝ)

private def doubleIntNegCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t ^ 2) • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ)

private lemma doubleIntZeroCurve_mem_zeroControlSet {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    doubleIntZeroCurve t ∈ zeroControlSet doubleIntDrift unitDiskBarrier id
      (cbfSafeSet Set.univ unitDiskBarrier) := by
  have h1 : doubleIntZeroCurve t 1 = 0 := by simp [doubleIntZeroCurve]
  have hh_nn : 0 ≤ unitDiskBarrier (doubleIntZeroCurve t) := by
    rw [unitDiskBarrier_eq_sub_sq, show doubleIntZeroCurve t 0 = 1 - t by simp [doubleIntZeroCurve],
      h1]
    nlinarith [ht.1, ht.2]
  exact mem_zeroControlSet_iff.mpr ⟨mem_cbfSafeSet_iff.mpr ⟨trivial, hh_nn⟩,
    by rw [cbfDriftMargin_doubleInt, h1, id_eq]; linarith⟩

private lemma tendsto_doubleIntZeroCurve :
    Tendsto doubleIntZeroCurve (𝓝[>] 0) (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) := by
  have hcont : Continuous doubleIntZeroCurve :=
    (continuous_const.sub continuous_id).smul continuous_const
  simpa [doubleIntZeroCurve] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_doubleIntZeroCurve_nhdsWithin :
    Tendsto doubleIntZeroCurve (𝓝[>] 0)
      (𝓝[zeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
        (EuclideanSpace.single 0 (1 : ℝ))) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_doubleIntZeroCurve <| by
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact eventually_nhdsWithin_of_forall fun _ ht ↦
      doubleIntZeroCurve_mem_zeroControlSet ⟨ht.1.le, ht.2.le⟩

private lemma neBot_nhdsWithin_zeroControlSet_doubleInt :
    (𝓝[zeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
      (EuclideanSpace.single 0 (1 : ℝ))).NeBot :=
  tendsto_doubleIntZeroCurve_nhdsWithin.neBot

private lemma doubleIntNegCurve_mem_nonzeroControlSet {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    doubleIntNegCurve t ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier id
      (cbfSafeSet Set.univ unitDiskBarrier) := by
  have h0 : doubleIntNegCurve t 0 = 1 - t ^ 2 := by simp [doubleIntNegCurve]
  have h1 : doubleIntNegCurve t 1 = t := by simp [doubleIntNegCurve]
  have hh_eq : unitDiskBarrier (doubleIntNegCurve t) = t ^ 2 * (1 - t ^ 2) := by
    rw [unitDiskBarrier_eq_sub_sq, h0, h1]; ring
  refine mem_nonzeroControlSet_iff.mpr ⟨mem_cbfSafeSet_iff.mpr
    ⟨trivial, hh_eq ▸ mul_nonneg (sq_nonneg t) (by nlinarith [ht.1, ht.2])⟩, ?_⟩
  rw [cbfDriftMargin_doubleInt, id_eq, hh_eq, h0, h1,
    show -2 * (1 - t ^ 2) * t + t ^ 2 * (1 - t ^ 2) = -t * (2 - t - 2 * t ^ 2 + t ^ 3) by ring]
  have hpoly : 1 < 2 - t - 2 * t ^ 2 + t ^ 3 := by
    have hpow : 0 < t ^ 3 := pow_pos ht.1 3; nlinarith [ht.1, ht.2, sq_nonneg t]
  nlinarith [ht.1]

private lemma tendsto_doubleIntNegCurve :
    Tendsto doubleIntNegCurve (𝓝[>] 0) (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) := by
  have hcont : Continuous doubleIntNegCurve :=
    ((continuous_const.sub (continuous_pow 2)).smul continuous_const).add
      (continuous_id.smul continuous_const)
  simpa [doubleIntNegCurve] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_doubleIntNegCurve_nhdsWithin :
    Tendsto doubleIntNegCurve (𝓝[>] 0)
      (𝓝[nonzeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
        (EuclideanSpace.single 0 (1 : ℝ))) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_doubleIntNegCurve <| by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    exact eventually_nhdsWithin_of_forall fun _ ht ↦ doubleIntNegCurve_mem_nonzeroControlSet ht

private lemma neBot_nhdsWithin_nonzeroControlSet_doubleInt :
    (𝓝[nonzeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
      (EuclideanSpace.single 0 (1 : ℝ))).NeBot :=
  tendsto_doubleIntNegCurve_nhdsWithin.neBot

private lemma isCBFOn_doubleInt_of_gradG_eq_zero_iff
    {g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg_lip : ∀ i, LocallyLipschitzOn Set.univ (g i))
    (hg_iff : ∀ x : EuclideanSpace ℝ (Fin 2), gradG g unitDiskBarrier x = 0 ↔ x 1 = 0)
    {s : Set ℝ} {α : ℝ → ℝ} (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) :
    IsCBFOn Set.univ doubleIntDrift g unitDiskBarrier s α
      (cbfSafeSet Set.univ unitDiskBarrier) := by
  rw [isCBFOn_iff]
  refine ⟨isOpen_univ, locallyLipschitzOn_doubleIntDrift, hg_lip,
    contDiff_unitDiskBarrier.contDiffOn, hα, Subset.rfl, subset_univ _,
    fun x hx ↦ hs (unitDiskBarrier_mem_Icc_of_mem_cbfSafeSet hx),
    fun x hx ↦ gradient_ne_zero_on_frontier_unitDiskBarrier hx, fun x hx ↦ ?_⟩
  refine cbfInputSet_nonempty_of_nonneg_or_gradG_ne_zero ?_
  by_cases hx1 : x 1 = 0
  · left; rw [cbfDriftMargin_doubleInt, hx1, mul_zero, zero_add]
    exact hα.nonneg_of_nonneg (hs (unitDiskBarrier_mem_Icc_of_mem_cbfSafeSet hx))
      (mem_cbfSafeSet_iff.mp hx).2
  · exact Or.inr (mt (hg_iff x).mp hx1)

private lemma tendsto_minNormSafeController_doubleInt_along_zeroSet
    (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • EuclideanSpace.single 0 (1 : ℝ)
    (∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ zeroControlSet doubleIntDrift unitDiskBarrier id
        (cbfSafeSet Set.univ unitDiskBarrier) ∧
      minNormSafeController doubleIntDrift g unitDiskBarrier id (γ t) = 0) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) ∧
      Tendsto (fun t ↦ minNormSafeController doubleIntDrift g unitDiskBarrier id
        (γ t)) (𝓝[>] 0) (𝓝 0) := by
  intro γ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ zeroControlSet doubleIntDrift unitDiskBarrier id
        (cbfSafeSet Set.univ unitDiskBarrier) ∧
      minNormSafeController doubleIntDrift g unitDiskBarrier id (γ t) = 0 :=
    fun t ht ↦
      have hz := doubleIntZeroCurve_mem_zeroControlSet ht
      ⟨hz, minNormSafeController_of_nonneg (mem_zeroControlSet_iff.mp hz).2⟩
  refine ⟨hmem, tendsto_doubleIntZeroCurve, tendsto_const_nhds.congr' ?_⟩
  rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  exact eventually_nhdsWithin_of_forall fun t ht ↦ (hmem t ⟨ht.1.le, ht.2.le⟩).2.symm

private lemma tendsto_minNormSafeController_doubleInt_nhdsWithin_zeroSet
    (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (𝓝[zeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
      (EuclideanSpace.single 0 (1 : ℝ))).NeBot ∧
    Tendsto (minNormSafeController doubleIntDrift g unitDiskBarrier id)
      (𝓝[zeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
        (EuclideanSpace.single 0 (1 : ℝ))) (𝓝 0) :=
  ⟨neBot_nhdsWithin_zeroControlSet_doubleInt,
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun _ hx ↦
      (minNormSafeController_of_nonneg (mem_zeroControlSet_iff.mp hx).2).symm⟩

end SharedHelpers

/-! ### 2. Weak CBF with bounded discontinuous min-norm controller -/

section BoundedWeakCBFExample

/-- `unitDiskBarrier` is a CBF on `cbfSafeSet Set.univ unitDiskBarrier` for
`(doubleIntDrift, doubleIntInput₁)` with any extended class-$\kappa$ function `α` on
`s ⊇ [0, 1]`. -/
theorem isCBFOn_doubleInt₁ {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) :
    IsCBFOn Set.univ doubleIntDrift doubleIntInput₁ unitDiskBarrier s α
      (cbfSafeSet Set.univ unitDiskBarrier) := by
  exact isCBFOn_doubleInt_of_gradG_eq_zero_iff locallyLipschitzOn_doubleIntInput₁
    gradG_doubleIntInput₁_eq_zero_iff hα hs

/-- `unitDiskBarrier` is a weak CBF for `(doubleIntDrift, doubleIntInput₁)` on `Set.univ`,
witnessed by `(1 + ε, 0)` for arbitrarily small `ε > 0`. -/
theorem isWeakCBF_doubleInt₁ :
    IsWeakCBF Set.univ doubleIntDrift doubleIntInput₁ unitDiskBarrier := by
  rw [isWeakCBF_iff]
  exact ⟨⟨Set.univ, id, cbfSafeSet Set.univ unitDiskBarrier,
    isCBFOn_doubleInt₁ (isExtendedClassKOn_id (by simp)) (subset_univ _)⟩,
    not_isStrongCBF_doubleInt fun x hx1 ↦ (gradG_doubleIntInput₁_eq_zero_iff x).mpr hx1⟩

/-- The intrinsic boundary discontinuity locus `cbfDiscontSet` of
`(doubleIntDrift, doubleIntInput₁, unitDiskBarrier)` on `Set.univ` is `{(1, 0), (-1, 0)}`. -/
theorem cbfDiscontSet_doubleInt₁ :
    cbfDiscontSet Set.univ doubleIntDrift doubleIntInput₁ unitDiskBarrier =
      {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := by
  exact cbfDiscontSet_doubleInt_eq gradG_doubleIntInput₁_eq_zero_iff

/-- For every extended class-$\kappa$ function `α` on `s ⊇ [0, 1]`, the potential discontinuity
locus `cbfDiscontSetAlpha` of `(doubleIntDrift, doubleIntInput₁, unitDiskBarrier)` is
`{(1, 0), (-1, 0)}`. -/
theorem cbfDiscontSetAlpha_doubleInt₁_eq {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) :
    cbfDiscontSetAlpha Set.univ doubleIntDrift doubleIntInput₁ unitDiskBarrier α =
      {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := by
  exact cbfDiscontSetAlpha_doubleInt_eq gradG_doubleIntInput₁_eq_zero_iff hα hs

/-- For `α = id`, the potential discontinuity locus `cbfDiscontSetAlpha` of
`(doubleIntDrift, doubleIntInput₁, unitDiskBarrier)` is `{(1, 0), (-1, 0)}`. -/
theorem cbfDiscontSetAlpha_doubleInt₁_id :
    cbfDiscontSetAlpha Set.univ doubleIntDrift doubleIntInput₁ unitDiskBarrier id =
      {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := by
  exact cbfDiscontSetAlpha_doubleInt₁_eq (isExtendedClassKOn_id (by simp)) (subset_univ _)

/-- On the zero-control set `zeroControlSet`, the minimum-norm safe controller for
`(doubleIntDrift, doubleIntInput₁, unitDiskBarrier)` vanishes identically. -/
theorem minNormSafeController_doubleInt₁_of_mem_zeroControlSet {α : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ zeroControlSet doubleIntDrift unitDiskBarrier α
      (cbfSafeSet Set.univ unitDiskBarrier)) :
    minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier α x = 0 := by
  exact minNormSafeController_of_nonneg (mem_zeroControlSet_iff.mp hx).2

/-- Exact norm formula for the minimum-norm safe controller of
`(doubleIntDrift, doubleIntInput₁, unitDiskBarrier)` on `nonzeroControlSet`. -/
theorem norm_minNormSafeController_doubleInt₁_of_neg {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier α
      (cbfSafeSet Set.univ unitDiskBarrier)) :
    ‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier α x‖ =
      (2 * x 0 * x 1 - α (unitDiskBarrier x)) / |2 * x 1| := by
  rw [norm_minNormSafeController_of_neg (isCBFOn_doubleInt₁ hα hs) hx,
    cbfDriftMargin_doubleInt, gradG_doubleIntInput₁, norm_smul, Real.norm_eq_abs,
    show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp, mul_one,
    show -2 * x 1 = -(2 * x 1) by ring, abs_neg]
  ring

/-- Specialization of `norm_minNormSafeController_doubleInt₁_of_neg` when `0 < x 1`. -/
theorem norm_minNormSafeController_doubleInt₁_of_neg_of_pos {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier α
      (cbfSafeSet Set.univ unitDiskBarrier)) (hx1 : 0 < x 1) :
    ‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier α x‖ =
      (2 * x 0 * x 1 - α (unitDiskBarrier x)) / (2 * x 1) := by
  rw [norm_minNormSafeController_doubleInt₁_of_neg hα hs hx, abs_of_pos (by linarith)]

/-- For `α = id`, the minimum-norm safe controller for `(doubleIntDrift, doubleIntInput₁)` is
continuous on `cbfSafeSet Set.univ unitDiskBarrier \ {(1, 0), (-1, 0)}`. -/
theorem continuousOn_minNormSafeController_doubleInt₁_sdiff :
    ContinuousOn (minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id)
      (cbfSafeSet Set.univ unitDiskBarrier \
        {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)}) := by
  rw [← cbfDiscontSetAlpha_doubleInt₁_id]
  exact continuousOn_minNormSafeController_sdiff_discontSetAlpha
    (isCBFOn_doubleInt₁ (isExtendedClassKOn_id (by simp)) (subset_univ _))

/-- Along `γ₊(t) = (1 - t, 0)` in `zeroControlSet`, the minimum-norm safe controller for
`(doubleIntDrift, doubleIntInput₁)` with `α = id` vanishes identically and converges to `0` as
`t → 0⁺`. -/
theorem tendsto_minNormSafeController_doubleInt₁_along_zeroSet :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • EuclideanSpace.single 0 (1 : ℝ)
    (∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ zeroControlSet doubleIntDrift unitDiskBarrier id
        (cbfSafeSet Set.univ unitDiskBarrier) ∧
      minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id (γ t) = 0) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) ∧
      Tendsto (fun t ↦ minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id
        (γ t)) (𝓝[>] 0) (𝓝 0) := by
  exact tendsto_minNormSafeController_doubleInt_along_zeroSet doubleIntInput₁

/-- Along `γ₋(t) = (1 - t², t)` in `nonzeroControlSet` (`0 < t < 1 / 2`), `γ₋(t) → (1, 0)` and the
norm of the minimum-norm safe controller for `(doubleIntDrift, doubleIntInput₁)` with `α = id`
converges to `1` as `t → 0⁺`. -/
theorem tendsto_norm_minNormSafeController_doubleInt₁_along_nonzeroSet :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (1 - t ^ 2) • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ)
    (∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      γ t ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier id
        (cbfSafeSet Set.univ unitDiskBarrier)) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) ∧
      Tendsto (fun t ↦ ‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id
        (γ t)‖) (𝓝[>] 0) (𝓝 1) := by
  intro γ
  have hmem : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), γ t ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier id
      (cbfSafeSet Set.univ unitDiskBarrier) := fun _ ht ↦ doubleIntNegCurve_mem_nonzeroControlSet ht
  have hlim : Tendsto (fun t : ℝ ↦ 1 - t / 2 - t ^ 2 + t ^ 3 / 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ 1 - t / 2 - t ^ 2 + t ^ 3 / 2) := by continuity
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨hmem, tendsto_doubleIntNegCurve, hlim.congr' ?_⟩
  rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
  refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
  dsimp only
  have h1 : γ t 1 = t := by simp [γ]
  rw [norm_minNormSafeController_doubleInt₁_of_neg_of_pos
    (isExtendedClassKOn_id (by simp)) (subset_univ _) (hmem t ht) (h1.symm ▸ ht.1),
    id_eq, unitDiskBarrier_eq_sub_sq, show γ t 0 = 1 - t ^ 2 by simp [γ], h1]
  have ht_ne : t ≠ 0 := ht.1.ne'; field_simp [ht_ne]; ring

/-- Uniform unit norm bound for the minimum-norm safe controller of
`(doubleIntDrift, doubleIntInput₁, unitDiskBarrier)` under any extended class-$\kappa$ function `α`
on `s ⊇ [0, 1]`. -/
theorem norm_minNormSafeController_doubleInt₁_le_one_of_isExtendedClassKOn
    {s : Set ℝ} {α : ℝ → ℝ} (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cbfSafeSet Set.univ unitDiskBarrier) :
    ‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier α x‖ ≤ 1 := by
  rcases le_or_gt 0 (cbfDriftMargin doubleIntDrift unitDiskBarrier α x) with hnn | hneg
  · rw [minNormSafeController_of_nonneg hnn, norm_zero]; exact zero_le_one
  · rw [norm_minNormSafeController_doubleInt₁_of_neg hα hs
      (mem_nonzeroControlSet_iff.mpr ⟨hx, hneg⟩)]
    have hx_nn : 0 ≤ unitDiskBarrier x := (mem_cbfSafeSet_iff.mp hx).2
    have hα_nn := hα.nonneg_of_nonneg (hs (unitDiskBarrier_mem_Icc_of_mem_cbfSafeSet hx)) hx_nn
    have hx1_ne : x 1 ≠ 0 := fun hx1 ↦ by
      rw [cbfDriftMargin_doubleInt, hx1, mul_zero, zero_add] at hneg; linarith
    rw [div_le_one (abs_pos.mpr (mul_ne_zero (by norm_num) hx1_ne))]
    have hx0_abs : |x 0| ≤ 1 := by
      have h0 := hx_nn; rw [unitDiskBarrier_apply, norm_sq_eucl2] at h0
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩
    have hprod : 2 * x 0 * x 1 ≤ |2 * x 1| := by
      calc 2 * x 0 * x 1 = x 0 * (2 * x 1) := by ring
        _ ≤ |x 0 * (2 * x 1)| := le_abs_self _
        _ = |x 0| * |2 * x 1| := abs_mul _ _
        _ ≤ 1 * |2 * x 1| := mul_le_mul_of_nonneg_right hx0_abs (abs_nonneg _)
        _ = |2 * x 1| := one_mul _
    linarith

/-- For `α = id`, the minimum-norm safe controller for `(doubleIntDrift, doubleIntInput₁)` has norm
at most `1` everywhere on `cbfSafeSet Set.univ unitDiskBarrier`. -/
theorem norm_minNormSafeController_doubleInt₁_le_one :
    ∀ x ∈ cbfSafeSet Set.univ unitDiskBarrier,
      ‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id x‖ ≤ 1 := by
  exact fun _ hx ↦ norm_minNormSafeController_doubleInt₁_le_one_of_isExtendedClassKOn
    (isExtendedClassKOn_id (by simp)) (subset_univ _) hx

/-- Full neighborhood-within-`zeroControlSet` limit at `(1, 0)` for
`(doubleIntDrift, doubleIntInput₁)` with `α = id`: the restricted filter at `(1, 0)` is nontrivial
and the minimum-norm safe controller converges to `0`. -/
theorem tendsto_minNormSafeController_doubleInt₁_nhdsWithin_zeroSet :
    (𝓝[zeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
      (EuclideanSpace.single 0 (1 : ℝ))).NeBot ∧
    Tendsto (minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id)
      (𝓝[zeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
        (EuclideanSpace.single 0 (1 : ℝ))) (𝓝 0) := by
  exact tendsto_minNormSafeController_doubleInt_nhdsWithin_zeroSet doubleIntInput₁

/-- Full neighborhood-within-`nonzeroControlSet` limit superior at `(1, 0)` for
`(doubleIntDrift, doubleIntInput₁)` with `α = id`: the restricted filter at `(1, 0)` is nontrivial
and the `EReal`-valued limit superior of the controller norm equals `1`. -/
theorem limsup_norm_minNormSafeController_doubleInt₁_nhdsWithin_nonzeroSet :
    (𝓝[nonzeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
      (EuclideanSpace.single 0 (1 : ℝ))).NeBot ∧
    Filter.limsup
      (fun x ↦
        (‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id x‖ : EReal))
      (𝓝[nonzeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
        (EuclideanSpace.single 0 (1 : ℝ))) = 1 := by
  refine ⟨neBot_nhdsWithin_nonzeroControlSet_doubleInt, le_antisymm ?_ ?_⟩
  · refine Filter.limsup_le_of_le (h := eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    exact mod_cast norm_minNormSafeController_doubleInt₁_le_one x
      (mem_nonzeroControlSet_iff.mp hx).1
  · obtain ⟨_, _, hnorm_tend⟩ := tendsto_norm_minNormSafeController_doubleInt₁_along_nonzeroSet
    have hcomp_tend : Tendsto
        ((fun x ↦ (‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id x‖ :
          EReal)) ∘ doubleIntNegCurve) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hnorm_tend
    have hcomp_limsup : Filter.limsup
        ((fun x ↦ (‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id x‖ :
          EReal)) ∘ doubleIntNegCurve) (𝓝[>] (0 : ℝ)) = 1 := by
      simpa using hcomp_tend.limsup_eq
    exact hcomp_limsup ▸ tendsto_doubleIntNegCurve_nhdsWithin.limsup_comp_le_limsup

/-- For `α = id`, the minimum-norm safe controller for `(doubleIntDrift, doubleIntInput₁)` is
discontinuous on `cbfSafeSet Set.univ unitDiskBarrier` at `(1, 0)`. -/
theorem not_continuousOn_minNormSafeController_doubleInt₁ :
    ¬ ContinuousOn (minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id)
      (cbfSafeSet Set.univ unitDiskBarrier) := by
  intro hcont
  obtain ⟨hγ_mem, hγ_tend, hnorm_tend⟩ :=
    tendsto_norm_minNormSafeController_doubleInt₁_along_nonzeroSet
  let xBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hxBar_mem : xBar ∈ cbfSafeSet Set.univ unitDiskBarrier := by
    rw [mem_cbfSafeSet_iff]; simp [xBar]
  have hu_xBar :
      minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id xBar = 0 :=
    minNormSafeController_of_nonneg (by rw [cbfDriftMargin_doubleInt]; simp [xBar])
  have hγ_within : Tendsto doubleIntNegCurve (𝓝[>] 0)
      (𝓝[cbfSafeSet Set.univ unitDiskBarrier] xBar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tend <| by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
      exact eventually_nhdsWithin_of_forall fun t ht ↦
        (mem_nonzeroControlSet_iff.mp (hγ_mem t ht)).1
  have hnorm0 : Tendsto (fun t ↦
      ‖minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id
        (doubleIntNegCurve t)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, hu_xBar] using ((hcont xBar hxBar_mem).norm).tendsto.comp hγ_within
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hnorm_tend hnorm0
  norm_num at h10

/-- For `α = id`, the image of `cbfSafeSet Set.univ unitDiskBarrier` under the discontinuous
minimum-norm safe controller for `(doubleIntDrift, doubleIntInput₁)` is bounded. -/
theorem isBounded_image_minNormSafeController_doubleInt₁ :
    IsBounded
      (minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier id ''
        cbfSafeSet Set.univ unitDiskBarrier) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨1, fun _ ⟨x, hx, hEq⟩ ↦
    hEq ▸ mem_closedBall_zero_iff.mpr (norm_minNormSafeController_doubleInt₁_le_one x hx)⟩

end BoundedWeakCBFExample

/-! ### 3. Weak CBF with unbounded discontinuous min-norm controller -/

section UnboundedWeakCBFExample

/-- `unitDiskBarrier` is a CBF on `cbfSafeSet Set.univ unitDiskBarrier` for
`(doubleIntDrift, doubleIntInput₂)` with any extended class-$\kappa$ function `α` on
`s ⊇ [0, 1]`. -/
theorem isCBFOn_doubleInt₂ {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) :
    IsCBFOn Set.univ doubleIntDrift doubleIntInput₂ unitDiskBarrier s α
      (cbfSafeSet Set.univ unitDiskBarrier) := by
  exact isCBFOn_doubleInt_of_gradG_eq_zero_iff locallyLipschitzOn_doubleIntInput₂
    gradG_doubleIntInput₂_eq_zero_iff hα hs

/-- `unitDiskBarrier` is a weak CBF for `(doubleIntDrift, doubleIntInput₂)` on `Set.univ`. -/
theorem isWeakCBF_doubleInt₂ :
    IsWeakCBF Set.univ doubleIntDrift doubleIntInput₂ unitDiskBarrier := by
  rw [isWeakCBF_iff]
  exact ⟨⟨Set.univ, id, cbfSafeSet Set.univ unitDiskBarrier,
    isCBFOn_doubleInt₂ (isExtendedClassKOn_id (by simp)) (subset_univ _)⟩,
    not_isStrongCBF_doubleInt fun x hx1 ↦ (gradG_doubleIntInput₂_eq_zero_iff x).mpr hx1⟩

/-- The intrinsic boundary discontinuity locus `cbfDiscontSet` of
`(doubleIntDrift, doubleIntInput₂, unitDiskBarrier)` on `Set.univ` is `{(1, 0), (-1, 0)}`. -/
theorem cbfDiscontSet_doubleInt₂ :
    cbfDiscontSet Set.univ doubleIntDrift doubleIntInput₂ unitDiskBarrier =
      {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := by
  exact cbfDiscontSet_doubleInt_eq gradG_doubleIntInput₂_eq_zero_iff

/-- For every extended class-$\kappa$ function `α` on `s ⊇ [0, 1]`, the potential discontinuity
locus `cbfDiscontSetAlpha` of `(doubleIntDrift, doubleIntInput₂, unitDiskBarrier)` is
`{(1, 0), (-1, 0)}`. -/
theorem cbfDiscontSetAlpha_doubleInt₂_eq {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) :
    cbfDiscontSetAlpha Set.univ doubleIntDrift doubleIntInput₂ unitDiskBarrier α =
      {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := by
  exact cbfDiscontSetAlpha_doubleInt_eq gradG_doubleIntInput₂_eq_zero_iff hα hs

/-- For `α = id`, the potential discontinuity locus `cbfDiscontSetAlpha` of
`(doubleIntDrift, doubleIntInput₂, unitDiskBarrier)` is `{(1, 0), (-1, 0)}`. -/
theorem cbfDiscontSetAlpha_doubleInt₂_id :
    cbfDiscontSetAlpha Set.univ doubleIntDrift doubleIntInput₂ unitDiskBarrier id =
      {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := by
  exact cbfDiscontSetAlpha_doubleInt₂_eq (isExtendedClassKOn_id (by simp)) (subset_univ _)

/-- On the zero-control set `zeroControlSet`, the minimum-norm safe controller for
`(doubleIntDrift, doubleIntInput₂, unitDiskBarrier)` vanishes identically. -/
theorem minNormSafeController_doubleInt₂_of_mem_zeroControlSet {α : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ zeroControlSet doubleIntDrift unitDiskBarrier α
      (cbfSafeSet Set.univ unitDiskBarrier)) :
    minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier α x = 0 := by
  exact minNormSafeController_of_nonneg (mem_zeroControlSet_iff.mp hx).2

/-- Exact norm formula for the minimum-norm safe controller of
`(doubleIntDrift, doubleIntInput₂, unitDiskBarrier)` on `nonzeroControlSet`. -/
theorem norm_minNormSafeController_doubleInt₂_of_neg {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier α
      (cbfSafeSet Set.univ unitDiskBarrier)) :
    ‖minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier α x‖ =
      (2 * x 0 * x 1 - α (unitDiskBarrier x)) / (2 * |x 1| ^ 3) := by
  rw [norm_minNormSafeController_of_neg (isCBFOn_doubleInt₂ hα hs) hx,
    cbfDriftMargin_doubleInt, gradG_doubleIntInput₂, norm_smul, Real.norm_eq_abs,
    show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp, mul_one,
    abs_mul, abs_pow, show |(-2 : ℝ)| = 2 by norm_num]
  ring

/-- Specialization of `norm_minNormSafeController_doubleInt₂_of_neg` when `0 < x 1`. -/
theorem norm_minNormSafeController_doubleInt₂_of_neg_of_pos {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier α
      (cbfSafeSet Set.univ unitDiskBarrier)) (hx1 : 0 < x 1) :
    ‖minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier α x‖ =
      (2 * x 0 * x 1 - α (unitDiskBarrier x)) / (2 * (x 1) ^ 3) := by
  rw [norm_minNormSafeController_doubleInt₂_of_neg hα hs hx, abs_of_pos hx1]

/-- For `α = id`, the minimum-norm safe controller for `(doubleIntDrift, doubleIntInput₂)` is
continuous on `cbfSafeSet Set.univ unitDiskBarrier \ {(1, 0), (-1, 0)}`. -/
theorem continuousOn_minNormSafeController_doubleInt₂_sdiff :
    ContinuousOn (minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id)
      (cbfSafeSet Set.univ unitDiskBarrier \
        {EuclideanSpace.single 0 (1 : ℝ), (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)}) := by
  rw [← cbfDiscontSetAlpha_doubleInt₂_id]
  exact continuousOn_minNormSafeController_sdiff_discontSetAlpha
    (isCBFOn_doubleInt₂ (isExtendedClassKOn_id (by simp)) (subset_univ _))

/-- Along `γ₊(t) = (1 - t, 0)` in `zeroControlSet`, the minimum-norm safe controller for
`(doubleIntDrift, doubleIntInput₂)` with `α = id` vanishes identically and converges to `0` as
`t → 0⁺`. -/
theorem tendsto_minNormSafeController_doubleInt₂_along_zeroSet :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • EuclideanSpace.single 0 (1 : ℝ)
    (∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ zeroControlSet doubleIntDrift unitDiskBarrier id
        (cbfSafeSet Set.univ unitDiskBarrier) ∧
      minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id (γ t) = 0) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) ∧
      Tendsto (fun t ↦ minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id
        (γ t)) (𝓝[>] 0) (𝓝 0) := by
  exact tendsto_minNormSafeController_doubleInt_along_zeroSet doubleIntInput₂

/-- Along `γ₋(t) = (1 - t², t)` in `nonzeroControlSet` (`0 < t < 1 / 2`), `γ₋(t) → (1, 0)` and the
norm of the minimum-norm safe controller for `(doubleIntDrift, doubleIntInput₂)` with `α = id`
diverges to `+∞` as `t → 0⁺`. -/
theorem tendsto_norm_minNormSafeController_doubleInt₂_atTop :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (1 - t ^ 2) • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ)
    (∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      γ t ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier id
        (cbfSafeSet Set.univ unitDiskBarrier)) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) ∧
      Tendsto (fun t ↦ ‖minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id
        (γ t)‖) (𝓝[>] 0) atTop := by
  intro γ
  have hmem : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), γ t ∈ nonzeroControlSet doubleIntDrift unitDiskBarrier id
      (cbfSafeSet Set.univ unitDiskBarrier) := fun _ ht ↦ doubleIntNegCurve_mem_nonzeroControlSet ht
  have hden_tend : Tendsto (fun t : ℝ ↦ 2 * t ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc : Continuous (fun t : ℝ ↦ 2 * t ^ 2) := by continuity
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
        mul_pos (by norm_num) (sq_pos_of_pos ht))
  refine ⟨hmem, tendsto_doubleIntNegCurve,
    tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_inv_nhdsGT_zero.comp hden_tend)⟩
  rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
  refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
  dsimp only
  have h1 : γ t 1 = t := by simp [γ]
  rw [norm_minNormSafeController_doubleInt₂_of_neg_of_pos
    (isExtendedClassKOn_id (by simp)) (subset_univ _) (hmem t ht) (h1.symm ▸ ht.1),
    id_eq, unitDiskBarrier_eq_sub_sq, show γ t 0 = 1 - t ^ 2 by simp [γ], h1]
  have ht_pos : 0 < t := ht.1
  have hEq : (2 * (1 - t ^ 2) * t - (1 - (1 - t ^ 2) ^ 2 - t ^ 2)) / (2 * t ^ 3) =
      (2 - t - 2 * t ^ 2 + t ^ 3) / (2 * t ^ 2) := by
    have ht_ne : t ≠ 0 := ht_pos.ne'; field_simp [ht_ne]; ring
  rw [hEq, Function.comp_apply, inv_eq_one_div]
  have hpoly : 1 ≤ 2 - t - 2 * t ^ 2 + t ^ 3 := by
    have hpow : 0 < t ^ 3 := pow_pos ht_pos 3; nlinarith [ht.1, ht.2, sq_nonneg t]
  exact div_le_div_of_nonneg_right hpoly (by positivity)

/-- Full neighborhood-within-`zeroControlSet` limit at `(1, 0)` for
`(doubleIntDrift, doubleIntInput₂)` with `α = id`: the restricted filter at `(1, 0)` is nontrivial
and the minimum-norm safe controller converges to `0`. -/
theorem tendsto_minNormSafeController_doubleInt₂_nhdsWithin_zeroSet :
    (𝓝[zeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
      (EuclideanSpace.single 0 (1 : ℝ))).NeBot ∧
    Tendsto (minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id)
      (𝓝[zeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
        (EuclideanSpace.single 0 (1 : ℝ))) (𝓝 0) := by
  exact tendsto_minNormSafeController_doubleInt_nhdsWithin_zeroSet doubleIntInput₂

/-- Full neighborhood-within-`nonzeroControlSet` limit superior at `(1, 0)` for
`(doubleIntDrift, doubleIntInput₂)` with `α = id`: the restricted filter at `(1, 0)` is nontrivial
and the `EReal`-valued limit superior of the controller norm equals `⊤`. -/
theorem limsup_norm_minNormSafeController_doubleInt₂_nhdsWithin_nonzeroSet :
    (𝓝[nonzeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
      (EuclideanSpace.single 0 (1 : ℝ))).NeBot ∧
    Filter.limsup
      (fun x ↦
        (‖minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id x‖ : EReal))
      (𝓝[nonzeroControlSet doubleIntDrift unitDiskBarrier id (cbfSafeSet Set.univ unitDiskBarrier)]
        (EuclideanSpace.single 0 (1 : ℝ))) = ⊤ := by
  refine ⟨neBot_nhdsWithin_nonzeroControlSet_doubleInt, eq_top_iff.mpr ?_⟩
  obtain ⟨_, _, hnorm_top⟩ := tendsto_norm_minNormSafeController_doubleInt₂_atTop
  have hcomp_tend : Tendsto
      ((fun x ↦ (‖minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id x‖ :
        EReal)) ∘ doubleIntNegCurve) (𝓝[>] (0 : ℝ)) (𝓝 (⊤ : EReal)) :=
    EReal.tendsto_coe_nhds_top_iff.mpr hnorm_top
  have hcomp_limsup : Filter.limsup
      ((fun x ↦ (‖minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id x‖ :
        EReal)) ∘ doubleIntNegCurve) (𝓝[>] (0 : ℝ)) = ⊤ :=
    hcomp_tend.limsup_eq
  exact hcomp_limsup ▸ tendsto_doubleIntNegCurve_nhdsWithin.limsup_comp_le_limsup

/-- For `α = id`, the image of `cbfSafeSet Set.univ unitDiskBarrier` under the minimum-norm safe
controller for `(doubleIntDrift, doubleIntInput₂)` is unbounded. -/
theorem not_isBounded_image_minNormSafeController_doubleInt₂ :
    ¬ IsBounded
      (minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id ''
        cbfSafeSet Set.univ unitDiskBarrier) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  rintro ⟨M, hM⟩
  obtain ⟨hγ_mem, _, hnorm_top⟩ := tendsto_norm_minNormSafeController_doubleInt₂_atTop
  obtain ⟨t, ht, hgt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    (hnorm_top.eventually (Ioi_mem_atTop M))).exists
  have hle := mem_closedBall_zero_iff.mp
    (hM ⟨doubleIntNegCurve t, (mem_nonzeroControlSet_iff.mp (hγ_mem t ht)).1, rfl⟩)
  change M < ‖minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id
    (doubleIntNegCurve t)‖ at hgt
  linarith

/-- For `α = id`, the minimum-norm safe controller for `(doubleIntDrift, doubleIntInput₂)` is
discontinuous on `cbfSafeSet Set.univ unitDiskBarrier`. -/
theorem not_continuousOn_minNormSafeController_doubleInt₂ :
    ¬ ContinuousOn (minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier id)
      (cbfSafeSet Set.univ unitDiskBarrier) := by
  intro hcont
  exact not_isBounded_image_minNormSafeController_doubleInt₂
    (isCompact_cbfSafeSet_unitDiskBarrier.image_of_continuousOn hcont).isBounded

end UnboundedWeakCBFExample

/-! ### 4. Positive 2D strong-CBF witness -/

section PositiveStrongCBFWitness

/-- On `EuclideanSpace ℝ (Fin 2)` with dissipative drift `f(x) = -x`, rank-deficient input field
`doubleIntInput₁` (`G₁(x) = (0, 1)`), unit-disk barrier `unitDiskBarrier` (`h(x) = 1 - ‖x‖²`), and
`α = id`, the drift margin satisfies `⟪∇h(x), f(x)⟫ + h(x) = 1 + ‖x‖² ≥ 1 > 0` everywhere on `ℝ²`.
Consequently `unitDiskBarrier` is a strong CBF on `Set.univ` with empty discontinuity locus
`cbfDiscontSetAlpha = ∅`, and its minimum-norm safe controller is locally Lipschitz and bounded on
the closed unit disk. -/
theorem strongCBF_unitDisk_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
    IsCBFOn Set.univ f doubleIntInput₁ unitDiskBarrier Set.univ id Set.univ ∧
      IsStrongCBF Set.univ f doubleIntInput₁ unitDiskBarrier ∧
      cbfDiscontSetAlpha Set.univ f doubleIntInput₁ unitDiskBarrier id = ∅ ∧
      LocallyLipschitzOn (cbfSafeSet Set.univ unitDiskBarrier)
        (minNormSafeController f doubleIntInput₁ unitDiskBarrier id) ∧
      IsBounded
        (minNormSafeController f doubleIntInput₁ unitDiskBarrier id ''
          cbfSafeSet Set.univ unitDiskBarrier) := by
  intro f
  have hmargin_pos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < cbfDriftMargin f unitDiskBarrier id x := by
    intro x
    have hval : cbfDriftMargin f unitDiskBarrier id x = 1 + ‖x‖ ^ 2 := by
      rw [cbfDriftMargin_apply, gradient_unitDiskBarrier, unitDiskBarrier_apply, id_eq]
      simp only [f, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    rw [hval]; positivity
  have hf_lip : LocallyLipschitzOn Set.univ f :=
    (-ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 2))).lipschitzWith.locallyLipschitz.locallyLipschitzOn
  have hcbf : IsCBFOn Set.univ f doubleIntInput₁ unitDiskBarrier Set.univ id Set.univ :=
    isCBFOn_iff.mpr
      ⟨isOpen_univ, hf_lip, locallyLipschitzOn_doubleIntInput₁, contDiff_unitDiskBarrier.contDiffOn,
        isExtendedClassKOn_id (by simp), subset_univ _, Subset.rfl, fun _ _ ↦ trivial,
        fun x hx ↦ gradient_ne_zero_on_frontier_unitDiskBarrier hx,
        fun x _ ↦ cbfInputSet_nonempty_of_nonneg_or_gradG_ne_zero (Or.inl (hmargin_pos x).le)⟩
  have hempty : cbfDiscontSetAlpha Set.univ f doubleIntInput₁ unitDiskBarrier id = ∅ :=
    (cbfDiscontSetAlpha_eq_empty_iff hcbf).mpr fun x _ _ ↦ hmargin_pos x
  have hgrad_lip : LocallyLipschitzOn Set.univ (gradient unitDiskBarrier) := by
    have hEq : gradient unitDiskBarrier =
        ⇑((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by ext x i; simp
    rw [hEq]
    exact ((-2 : ℝ) • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 2))).lipschitzWith.locallyLipschitz.locallyLipschitzOn
  exact ⟨hcbf, isStrongCBF_iff.mpr ⟨Set.univ, id, Set.univ, isOpen_univ, hcbf⟩, hempty,
    locallyLipschitzOn_minNormSafeController_of_discontSetAlpha_empty hcbf hgrad_lip
      LipschitzWith.id.locallyLipschitz.locallyLipschitzOn fun x _ _ ↦ hmargin_pos x,
    isBounded_image_minNormSafeController_of_isCompact hcbf
      isCompact_cbfSafeSet_unitDiskBarrier hempty⟩

end PositiveStrongCBFWitness

end Papers.arxiv_2306_07398

end
