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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2306_07398.Appendix
public import Papers.arxiv_2306_07398.Continuity

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Non-Lipschitz Data and Pointwise Appendix Hypotheses

Concrete counterexamples on `EuclideanSpace ℝ (Fin 1)` accompanying
`README.md#formalization-notes`:

1. Non-Lipschitz `α` refuting local Lipschitzness of `u*` under the standing hypotheses of
   `\label{lem:LghNeq0}` (`main.tex:596-602`, where `u*` is continuous on `[-1, 1]` via
   `continuousOn_minNormSafeController_of_frontier_pos`, yet fails `LocallyLipschitzOn` near
   `x₀ = 1`).
2. A locally Lipschitz input field `g₀` on `EuclideanSpace ℝ (Fin 1)` differentiable at
   `x̄ = (1)` satisfying every pointwise `DifferentiableAt` hypothesis of Theorem 5.1 and
   `\label{lem:halfThm1}` (`main.tex:1189-1242, 1789-1797`) with `IsCBFOn`, `v = (-1)`,
   `v^T β_f(x̄) = -2 ≤ 0`, and `‖u*(x̄ + t v)‖ → +∞`, yet oscillating with `1 / t` sawtooth
   corners so that at every `t ∈ (0, 1 / 8)` where `s ↦ ‖gradG g h (x̄ + s • v)‖` is
   differentiable, its derivative has absolute value `≥ 1 / 2`, admitting no sequence `t_k → 0⁺`
   with `(d/dt) ‖gradG‖|_{t_k} → 0`.

## Main declarations

* `Papers.arxiv_2306_07398.counterexample_lem_LghNeq0_non_lipschitz_alpha`: smooth `f`, `g`, `h`
  on `EuclideanSpace ℝ (Fin 1)` with `Z_{h, α} = ∅` and continuous `u*` on `C = [-1, 1]`, where
  `α(r) = √r` for `r ≥ 0` causes `u*` to fail `LocallyLipschitzOn` at `x = 1`.
* `Papers.arxiv_2306_07398.counterexample_lem_halfThm1`: locally Lipschitz `g₀` differentiable at
  `x̄ = (1)` satisfying all CBF and pointwise differentiability hypotheses of `\label{lem:halfThm1}`
  with `limsup_{t → 0⁺} ‖u*(x̄ + t v)‖ = ⊤`, yet refuting existence of any sequence `t_k → 0⁺`
  along which `s ↦ ‖gradG g h (x̄ + s • v)‖` is differentiable with derivative converging to `0`.

## Source correspondence

Corresponds to statement discrepancies documented for `main.tex`
(`arXiv:2306.07398v1`):
* `\label{lem:LghNeq0}` (`main.tex:596-602`, repaired by adding `LocallyLipschitzOn` hypotheses on
  `gradient h` and `α`): `Papers.arxiv_2306_07398.counterexample_lem_LghNeq0_non_lipschitz_alpha`.
* `\label{lem:halfThm1}` (`main.tex:1789-1797`, repaired in
  `Papers.arxiv_2306_07398.exists_seq_deriv_norm_gradG_tendsto_zero` using `ContDiffAt ℝ 1` on
  `g i`): `Papers.arxiv_2306_07398.counterexample_lem_halfThm1`.

## Formalization Notes

Provides the compiling Euclidean counterexamples accompanying Items 2 and 6 of
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Non-Lipschitz extended class-$\kappa$ function in Lemma 3.2 -/

section NonLipschitzAlpha

private lemma norm_sq_fin1_ea (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma gradient_barrier_1d (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - (z 0) ^ 2) x = (-2 : ℝ) • x := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - (z 0) ^ 2) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ := by
    ext z
    rw [real_inner_self_eq_norm_sq, norm_sq_fin1_ea]
  have hderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ)
      ((-2 : ℝ) • innerSL ℝ x) x := by
    have h0 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).neg.const_add (1 : ℝ)
    have hfn0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) + (-fun t ↦ ⟪id t, id t⟫_ℝ) y) =
        fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ := by
      ext z
      simp [sub_eq_add_neg]
    have hlin0 : -((fderivInnerCLM ℝ (id x, id x)).comp ((ContinuousLinearMap.id ℝ _).prod
        (ContinuousLinearMap.id ℝ _))) = (-2 : ℝ) • innerSL ℝ x := by
      ext v
      simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, FunLike.coe_smul,
        Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm v x]
      ring
    rwa [hfn0, hlin0] at h0
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - (z 0) ^ 2)
      ((-2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hfn]
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) ((-2 : ℝ) • x) =
        (-2 : ℝ) • innerSL ℝ x := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rwa [hdual]
  exact hgrad.gradient

private lemma locallyLipschitzOn_univ_of_contDiff_ea {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} (hφ : ContDiff ℝ 1 φ) : LocallyLipschitzOn Set.univ φ :=
  locallyLipschitzOn_univ.mpr hφ.locallyLipschitz

/-- On `EuclideanSpace ℝ (Fin 1)` with `h(x) = 1 - x₀²`, `f(x) = x₀ e₀`, `g₀(x) = e₀`, and
`α(r) = √r` for `r ≥ 0`, `h` is a smooth strong CBF on `D = Set.univ` with compact safe set
`C = [-1, 1]`, `gradG g h x ≠ 0` on `∂C` and `cbfDiscontSetAlpha Set.univ f g h α = ∅`, so `u*`
is continuous on `C`, yet `u*` fails `LocallyLipschitzOn C` near `x₀ = 1` because `u*(1) = 1`
whereas at `x = 1 - t` (`0 < t < 1 / 4`), `u*(1 - t) = 1 - t - √(2t - t²) / (2(1 - t))`, so
`‖u*(1 - t) - u*(1)‖ ≥ √t / 2` dominates any linear bound `K t`. -/
theorem counterexample_lem_LghNeq0_non_lipschitz_alpha :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (x 0) • EuclideanSpace.single 0 (1 : ℝ)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
    let α : ℝ → ℝ := fun r ↦ if 0 ≤ r then Real.sqrt r else r
    IsCBFOn Set.univ f g h Set.univ α Set.univ ∧
      IsCompact (cbfSafeSet Set.univ h) ∧
      ContDiffOn ℝ 2 h Set.univ ∧
      LocallyLipschitzOn Set.univ (gradient h) ∧
      (∀ x ∈ frontier (cbfSafeSet Set.univ h), gradG g h x ≠ 0) ∧
      cbfDiscontSetAlpha Set.univ f g h α = ∅ ∧
      ContinuousOn (minNormSafeController f g h α) (cbfSafeSet Set.univ h) ∧
      ¬ LocallyLipschitzOn (cbfSafeSet Set.univ h) (minNormSafeController f g h α) := by
  intro f g h α
  have hh_eq : h = fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ := by
    ext z
    rw [real_inner_self_eq_norm_sq, norm_sq_fin1_ea]
  have hh_cd : ContDiff ℝ 2 h := hh_eq ▸ contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
  have hh_c1 : ContDiffOn ℝ 1 h Set.univ := (hh_cd.of_le (by norm_num)).contDiffOn
  have hf_cd : ContDiff ℝ 1 f :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.smul contDiff_const
  have hC_eq : cbfSafeSet Set.univ h = Metric.closedBall 0 1 := by
    ext x
    rw [mem_cbfSafeSet_iff, Metric.mem_closedBall, dist_zero_right]
    simp only [mem_univ, true_and, h, ← norm_sq_fin1_ea, sub_nonneg]
    exact ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩
  have hcomp : IsCompact (cbfSafeSet Set.univ h) := hC_eq ▸ isCompact_closedBall 0 1
  have hgrad_lip : LocallyLipschitzOn Set.univ (gradient h) := by
    have hEq : gradient h =
        ⇑((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
      ext x i
      rw [gradient_barrier_1d]
      simp
    rw [hEq]
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    exact locallyLipschitzOn_univ.mpr L.lipschitzWith.locallyLipschitz
  have hα_ext : IsExtendedClassKOn Set.univ α := by
    have hcont_α : Continuous α := by
      have h1 : ContinuousOn α (Ici (0 : ℝ)) := by
        refine Real.continuous_sqrt.continuousOn.congr fun r (hr : 0 ≤ r) ↦ ?_
        simp [α, hr]
      have h2 : ContinuousOn α (Iic (0 : ℝ)) := by
        refine continuous_id.continuousOn.congr fun r (hr : r ≤ 0) ↦ ?_
        rcases eq_or_lt_of_le hr with rfl | hlt
        · simp [α]
        · simp [α, not_le.mpr hlt]
      have hU : Ici (0 : ℝ) ∪ Iic (0 : ℝ) = Set.univ := by
        ext r
        simp only [mem_union, mem_Ici, mem_Iic, mem_univ, iff_true]
        exact le_total 0 r
      rw [← continuousOn_univ, ← hU]
      exact h1.union_of_isClosed h2 isClosed_Ici isClosed_Iic
    rw [isExtendedClassKOn_iff]
    refine ⟨by simp, hcont_α.continuousOn, ?_, by simp [α]⟩
    rintro x - y - hxy
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · simp only [α, hx, hy, ↓reduceIte]
      exact Real.sqrt_lt_sqrt hx hxy
    · linarith
    · have hsy : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
      simp only [α, not_le.mpr hx, hy, ↓reduceIte]
      linarith
    · simp only [α, not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
      exact hxy
  have hgradG_eval : ∀ x : EuclideanSpace ℝ (Fin 1), gradG g h x 0 = -2 * x 0 := fun x ↦ by
    rw [gradG_apply, gradient_barrier_1d, real_inner_smul_left]
    simp [g, EuclideanSpace.inner_single_right]
  have hmargin_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      cbfDriftMargin f h α x = -2 * (x 0) ^ 2 + α (1 - (x 0) ^ 2) := fun x ↦ by
    rw [cbfDriftMargin_apply, gradient_barrier_1d, real_inner_smul_left]
    simp only [f, h, real_inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    ring
  have hreg : ∀ x ∈ frontier (cbfSafeSet Set.univ h), gradient h x ≠ 0 := by
    intro x hx hzero
    rw [hC_eq, frontier_closedBall' 0 1, mem_sphere_zero_iff_norm] at hx
    have hsq : (x 0) ^ 2 = 1 := by rw [← norm_sq_fin1_ea, hx, one_pow]
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hzero
    rw [gradient_barrier_1d] at h0
    simp only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> linarith
  have hcbf : IsCBFOn Set.univ f g h Set.univ α Set.univ := by
    refine isCBFOn_iff.mpr ⟨isOpen_univ, locallyLipschitzOn_univ_of_contDiff_ea hf_cd,
      fun _ ↦ locallyLipschitzOn_univ_of_contDiff_ea contDiff_const, hh_c1, hα_ext,
      subset_univ _, Subset.rfl, fun _ _ ↦ trivial, hreg, fun x _ ↦ ?_⟩
    by_cases hx0 : x 0 = 0
    · refine ⟨0, mem_cbfInputSet_iff.mpr ?_⟩
      have hG0 : gradG g h x = 0 := by
        ext i
        rw [Subsingleton.elim i 0, hgradG_eval, hx0]
        simp
      rw [hG0, inner_zero_left, add_zero, hmargin_eval, hx0]
      simp [α]
    · have hne : gradG g h x ≠ 0 := fun hg ↦ by
        have h0 : gradG g h x 0 = 0 := by rw [hg]; simp
        rw [hgradG_eval] at h0
        exact hx0 (by linarith)
      exact ⟨minNormHalfSpace (gradG g h x) (cbfDriftMargin f h α x),
        mem_cbfInputSet_iff.mpr (minNormHalfSpace_mem (Or.inr hne))⟩
  have hgradG_fr : ∀ x ∈ frontier (cbfSafeSet Set.univ h), gradG g h x ≠ 0 := fun x hx hzero ↦ by
    rw [hC_eq, frontier_closedBall' 0 1, mem_sphere_zero_iff_norm] at hx
    have hsq : (x 0) ^ 2 = 1 := by rw [← norm_sq_fin1_ea, hx, one_pow]
    have h0 : gradG g h x 0 = 0 := by rw [hzero]; simp
    rw [hgradG_eval] at h0
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> linarith
  have hZ_empty : cbfDiscontSetAlpha Set.univ f g h α = ∅ := by
    ext x
    simp only [mem_cbfDiscontSetAlpha_iff, mem_empty_iff_false, iff_false]
    rintro ⟨_, hN0, hG0⟩
    have hx0 : x 0 = 0 := by
      have h0 : gradG g h x 0 = 0 := by rw [hG0]; simp
      rw [hgradG_eval] at h0
      linarith
    rw [hmargin_eval, hx0] at hN0
    norm_num [α] at hN0
  have hcont : ContinuousOn (minNormSafeController f g h α) (cbfSafeSet Set.univ h) :=
    continuousOn_minNormSafeController_of_discontSetAlpha_empty hcbf hZ_empty
  have hnot_lip : ¬ LocallyLipschitzOn (cbfSafeSet Set.univ h) (minNormSafeController f g h α) := by
    intro hlip
    let xBar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have hxBar_C : xBar ∈ cbfSafeSet Set.univ h := by
      rw [mem_cbfSafeSet_iff]; simp [h, xBar]
    obtain ⟨K, U, hU, hK⟩ := hlip hxBar_C
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let Ck : ℝ := (K : ℝ) + 2
    let t : ℝ := min (1 / 8) (min (δ / 2) (1 / (8 * Ck ^ 2)))
    have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ_pos) (by positivity))
    have ht_lt_8 : t ≤ 1 / 8 := min_le_left _ _
    have ht_lt_δ : t < δ :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ_pos)
    have ht_le_K : t ≤ 1 / (8 * Ck ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    let x : EuclideanSpace ℝ (Fin 1) := (1 - t) • EuclideanSpace.single 0 (1 : ℝ)
    have hx0 : x 0 = 1 - t := by simp [x]
    have hxC : x ∈ cbfSafeSet Set.univ h := by
      rw [mem_cbfSafeSet_iff]
      refine ⟨trivial, ?_⟩
      dsimp only [h]
      rw [hx0]
      nlinarith [ht_pos, ht_lt_8]
    have hsub : x - xBar = (-t) • EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      rw [Fin.eq_zero i]
      simp [x, xBar, sub_eq_add_neg]
    have hdist : dist x xBar = t := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
        show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp, mul_one]
    have hxU : x ∈ U := hδ ⟨by rw [Metric.mem_ball, hdist]; exact ht_lt_δ, hxC⟩
    have hxBar_U : xBar ∈ U := hδ ⟨Metric.mem_ball_self hδ_pos, hxBar_C⟩
    have hu_xBar : minNormSafeController f g h α xBar 0 = -1 := by
      have hN : cbfDriftMargin f h α xBar = -2 := by
        rw [hmargin_eval]; simp [xBar, α]
      have hN_neg : cbfDriftMargin f h α xBar < 0 := by linarith
      have hG_eq : gradG g h xBar = (-2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
        ext i; rw [Subsingleton.elim i 0, hgradG_eval]; simp [xBar]
      have hG_sq : ‖gradG g h xBar‖ ^ 2 = 4 := by
        rw [norm_sq_fin1_ea, hgradG_eval]; simp [xBar]; norm_num
      rw [minNormSafeController_of_neg hN_neg, hN, hG_sq, hG_eq]
      simp
      norm_num
    have hu_x : minNormSafeController f g h α x 0 =
        -((2 * (1 - t) ^ 2 - Real.sqrt (2 * t - t ^ 2)) / (2 * (1 - t))) := by
      have hsr_lt : Real.sqrt (2 * t - t ^ 2) < 2 * (1 - t) ^ 2 := by
        have hsq : 2 * t - t ^ 2 < (2 * (1 - t) ^ 2) ^ 2 := by nlinarith [ht_pos, ht_lt_8]
        exact (Real.sqrt_lt' (by nlinarith [ht_pos, ht_lt_8])).mpr hsq
      have hN : cbfDriftMargin f h α x = -(2 * (1 - t) ^ 2 - Real.sqrt (2 * t - t ^ 2)) := by
        rw [hmargin_eval, hx0]
        have hsub1 : 1 - (1 - t) ^ 2 = 2 * t - t ^ 2 := by ring
        rw [hsub1]
        have hnn2 : 0 ≤ 2 * t - t ^ 2 := by nlinarith [ht_pos, ht_lt_8]
        simp only [α, hnn2, ↓reduceIte]
        ring
      have hN_neg : cbfDriftMargin f h α x < 0 := by linarith
      have hG_eq : gradG g h x = (-2 * (1 - t)) • EuclideanSpace.single 0 (1 : ℝ) := by
        ext i; rw [Subsingleton.elim i 0, hgradG_eval, hx0]; simp
      have hG_sq : ‖gradG g h x‖ ^ 2 = 4 * (1 - t) ^ 2 := by
        rw [norm_sq_fin1_ea, hgradG_eval, hx0]; ring
      rw [minNormSafeController_of_neg hN_neg, hN, hG_sq, hG_eq]
      simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
      have h1t : 1 - t ≠ 0 := by linarith
      field_simp [h1t]
      ring
    have hdiff_coord : minNormSafeController f g h α x 0 - minNormSafeController f g h α xBar 0 =
        Real.sqrt (2 * t - t ^ 2) / (2 * (1 - t)) + t := by
      rw [hu_x, hu_xBar]
      have h1t : 1 - t ≠ 0 := by linarith
      field_simp [h1t]
      ring
    have hnorm_ge : Real.sqrt t / 2 ≤
        dist (minNormSafeController f g h α x) (minNormSafeController f g h α xBar) := by
      have hle_coord : |minNormSafeController f g h α x 0 - minNormSafeController f g h α xBar 0| ≤
          ‖minNormSafeController f g h α x - minNormSafeController f g h α xBar‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (minNormSafeController f g h α x -
          minNormSafeController f g h α xBar) 0
      rw [dist_eq_norm]
      refine le_trans ?_ hle_coord
      have hdiff_nn : 0 ≤ minNormSafeController f g h α x 0 -
          minNormSafeController f g h α xBar 0 := by
        rw [hdiff_coord]
        exact add_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith)) ht_pos.le
      rw [abs_of_nonneg hdiff_nn, hdiff_coord]
      have hsr_ge : Real.sqrt t ≤ Real.sqrt (2 * t - t ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [ht_pos, ht_lt_8])
      have hden_le : 2 * (1 - t) ≤ 2 := by linarith
      have hdiv_ge : Real.sqrt t / 2 ≤ Real.sqrt (2 * t - t ^ 2) / (2 * (1 - t)) := by
        refine div_le_div₀ (Real.sqrt_nonneg _) hsr_ge (by linarith) hden_le
      linarith
    have hlip_ineq := hK.dist_le_mul x hxU xBar hxBar_U
    rw [hdist] at hlip_ineq
    have hsr_le : Real.sqrt t < 2 * Ck * t := by
      have h1 : Real.sqrt t ≤ 2 * (K : ℝ) * t := by linarith
      have h2 : 2 * (K : ℝ) * t < 2 * Ck * t := by
        refine mul_lt_mul_of_pos_right ?_ ht_pos
        dsimp only [Ck]
        linarith
      exact lt_of_le_of_lt h1 h2
    have hsq_lt : t < (2 * Ck * t) ^ 2 := by
      have h := mul_self_lt_mul_self (Real.sqrt_nonneg t) hsr_le
      rwa [Real.mul_self_sqrt ht_pos.le, ← sq] at h
    have h8C : 8 * Ck ^ 2 * t ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left ht_le_K (by positivity : 0 ≤ 8 * Ck ^ 2)
      have hne : 8 * Ck ^ 2 ≠ 0 := by positivity
      rwa [mul_one_div_cancel hne] at h
    nlinarith [ht_pos, show (2 * Ck * t) ^ 2 = (4 * Ck ^ 2 * t) * t by ring]
  exact ⟨hcbf, hcomp, hh_cd.contDiffOn, hgrad_lip, hgradG_fr, hZ_empty, hcont, hnot_lip⟩

end NonLipschitzAlpha

/-! ### 2. Sawtooth counterexample for pointwise differentiability in Lemma A.3 -/

section SawtoothHalfThm1

private def sawDist (u : ℝ) : ℝ := Metric.infDist u (Set.range (Int.cast : ℤ → ℝ))

private lemma sawDist_nonneg (u : ℝ) : 0 ≤ sawDist u := Metric.infDist_nonneg

private lemma sawDist_le_half (u : ℝ) : sawDist u ≤ 1 / 2 := by
  let k : ℤ := round u
  have hk : |u - k| ≤ 1 / 2 := abs_sub_round u
  have hmem : (k : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨k, rfl⟩
  have hle : sawDist u ≤ dist u (k : ℝ) := Metric.infDist_le_dist_of_mem hmem
  rw [Real.dist_eq] at hle
  exact hle.trans hk

private lemma sawDist_lipschitz : LipschitzWith 1 sawDist := by
  intro x y
  simpa [sawDist, edist_dist] using
    (Metric.lipschitz_infDist_pt (Set.range (Int.cast : ℤ → ℝ)) x y)

private lemma sawBump_nonneg (f_s : ℝ → ℝ)
    (hf : f_s = fun t ↦ if 0 < t then t ^ 2 * sawDist (1 / t) else 0) (t : ℝ) : 0 ≤ f_s t := by
  subst hf
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    exact mul_nonneg (sq_nonneg t) (sawDist_nonneg (1 / t))
  · simp [ht]

private lemma sawBump_le_half_sq (t : ℝ) :
    (if 0 < t then t ^ 2 * sawDist (1 / t) else 0) ≤ t ^ 2 / 2 := by
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    calc
      t ^ 2 * sawDist (1 / t) ≤ t ^ 2 * (1 / 2) :=
        mul_le_mul_of_nonneg_left (sawDist_le_half _) (sq_nonneg t)
      _ = t ^ 2 / 2 := by ring
  · simp only [ht, ↓reduceIte]
    exact div_nonneg (sq_nonneg t) (by norm_num)

private lemma sawBump_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ ↦ if 0 < t then t ^ 2 * sawDist (1 / t) else 0) 0 0 := by
  let sb : ℝ → ℝ := fun t ↦ if 0 < t then t ^ 2 * sawDist (1 / t) else 0
  change HasDerivAt sb 0 0
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun t : ℝ ↦ |t| / 2) (fun t ↦ ?_) ?_
  · by_cases ht0 : t = 0
    · simp [ht0, sb]
    · have hsb0 : sb 0 = 0 := by simp [sb]
      have hsb_nn : 0 ≤ sb t := sawBump_nonneg sb rfl t
      have hnorm : ‖t⁻¹ • (sb (0 + t) - sb 0)‖ = sb t / |t| := by
        rw [zero_add, hsb0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_nonneg hsb_nn, inv_mul_eq_div]
      rw [hnorm, div_le_div_iff₀ (abs_pos.mpr ht0) (by norm_num)]
      have hsq : sb t ≤ |t| ^ 2 / 2 := by simpa [sb, sq_abs] using sawBump_le_half_sq t
      nlinarith [abs_pos.mpr ht0]
  · have hc : ContinuousAt (fun t : ℝ ↦ |t| / 2) 0 := (continuous_abs.div_const 2).continuousAt
    have h0 : |0| / (2 : ℝ) = 0 := by simp
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds

private lemma sawBump_lip_bound {s t R : ℝ} (hs : 0 < s) (hst : s ≤ t) (htR : t ≤ R) :
    |(if 0 < t then t ^ 2 * sawDist (1 / t) else 0) -
      (if 0 < s then s ^ 2 * sawDist (1 / s) else 0)| ≤ (R + 1) * |t - s| := by
  simp only [hs, hs.trans_le hst, ↓reduceIte]
  have hd_le : |sawDist (1 / t) - sawDist (1 / s)| ≤ |1 / t - 1 / s| := by
    have h := sawDist_lipschitz.dist_le_mul (1 / t) (1 / s)
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using h
  have hinv : |1 / t - 1 / s| = (t - s) / (t * s) := by
    have hEq : 1 / t - 1 / s = -((t - s) / (t * s)) := by
      field_simp [hs.ne', (hs.trans_le hst).ne']
      ring
    rw [hEq, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) (mul_pos (hs.trans_le hst) hs).le)]
  have hsplit : t ^ 2 * sawDist (1 / t) - s ^ 2 * sawDist (1 / s) =
      (t ^ 2 - s ^ 2) * sawDist (1 / t) + s ^ 2 * (sawDist (1 / t) - sawDist (1 / s)) := by ring
  rw [hsplit]
  have h1 : |(t ^ 2 - s ^ 2) * sawDist (1 / t) + s ^ 2 * (sawDist (1 / t) - sawDist (1 / s))| ≤
      (t + s) * (t - s) * sawDist (1 / t) + s ^ 2 * |sawDist (1 / t) - sawDist (1 / s)| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sawDist_nonneg _), abs_of_nonneg (sq_nonneg s),
      show t ^ 2 - s ^ 2 = (t + s) * (t - s) by ring,
      abs_of_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hst))]
  have h2 : (t + s) * (t - s) * sawDist (1 / t) ≤ (2 * R) * (t - s) * (1 / 2) := by
    have hts : t + s ≤ 2 * R := by linarith
    have hs1 : 0 ≤ t + s := by linarith
    have hs2 : 0 ≤ t - s := sub_nonneg.mpr hst
    exact mul_le_mul (mul_le_mul_of_nonneg_right hts hs2) (sawDist_le_half _)
      (sawDist_nonneg _) (mul_nonneg (by linarith) hs2)
  have h3 : s ^ 2 * |sawDist (1 / t) - sawDist (1 / s)| ≤ s ^ 2 * ((t - s) / (t * s)) :=
    mul_le_mul_of_nonneg_left (hd_le.trans hinv.le) (sq_nonneg s)
  have h4 : s ^ 2 * ((t - s) / (t * s)) ≤ 1 * (t - s) := by
    have hst_ne : s ≠ 0 := hs.ne'
    have htt_ne : t ≠ 0 := (hs.trans_le hst).ne'
    have hEq : s ^ 2 * ((t - s) / (t * s)) = (s / t) * (t - s) := by
      field_simp [hst_ne, htt_ne]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right ((div_le_one (hs.trans_le hst)).mpr hst)
      (sub_nonneg.mpr hst)
  have h5 : (2 * R) * (t - s) * (1 / 2) + 1 * (t - s) = (R + 1) * |t - s| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    ring
  linarith [h1, h2, h3, h4, h5]

private lemma sawBump_lip_pair {y z R : ℝ} (hR : 0 ≤ R + 1) (hy_le : y ≤ z)
    (_hyR : |y| ≤ R) (hzR : |z| ≤ R) :
    |(if 0 < y then y ^ 2 * sawDist (1 / y) else 0) -
      (if 0 < z then z ^ 2 * sawDist (1 / z) else 0)| ≤ (R + 1) * |y - z| := by
  let sb : ℝ → ℝ := fun t ↦ if 0 < t then t ^ 2 * sawDist (1 / t) else 0
  change |sb y - sb z| ≤ (R + 1) * |y - z|
  rcases lt_or_ge 0 y with hy_pos | hy_np
  · rw [abs_sub_comm (sb y), abs_sub_comm y z]
    exact sawBump_lip_bound hy_pos hy_le (le_trans (le_abs_self z) hzR)
  · rcases lt_or_ge 0 z with hz_pos | hz_np
    · have hzb : sb z ≤ z ^ 2 / 2 := sawBump_le_half_sq z
      have hsy : sb y = 0 := by simp [sb, not_lt.mpr hy_np]
      have hzR' : z ≤ R := le_trans (le_abs_self z) hzR
      have hsb_nn : 0 ≤ sb z := sawBump_nonneg sb rfl z
      rw [hsy, zero_sub, abs_neg, abs_of_nonneg hsb_nn, abs_sub_comm y z,
        abs_of_nonneg (sub_nonneg.mpr hy_le)]
      nlinarith [hz_pos, hy_np, hzR', hzb]
    · have hsy : sb y = 0 := by simp [sb, not_lt.mpr hy_np]
      have hsz : sb z = 0 := by simp [sb, not_lt.mpr hz_np]
      rw [hsy, hsz, sub_zero, abs_zero]
      exact mul_nonneg hR (abs_nonneg _)

private lemma locallyLipschitz_sawBump :
    LocallyLipschitz (fun t : ℝ ↦ if 0 < t then t ^ 2 * sawDist (1 / t) else 0) := by
  let sb : ℝ → ℝ := fun t ↦ if 0 < t then t ^ 2 * sawDist (1 / t) else 0
  change LocallyLipschitz sb
  intro x
  let R : ℝ := max (|x| + 1) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : ℝ≥0 := ⟨R + 1, by positivity⟩
  refine ⟨K, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  intro y hy z hz
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have hy_abs : |y| ≤ R := by
    have h1 := Metric.mem_ball.mp hy
    rw [Real.dist_eq] at h1
    exact le_trans (by linarith [abs_sub_abs_le_abs_sub y x]) (le_max_left _ _)
  have hz_abs : |z| ≤ R := by
    have h1 := Metric.mem_ball.mp hz
    rw [Real.dist_eq] at h1
    exact le_trans (by linarith [abs_sub_abs_le_abs_sub z x]) (le_max_left _ _)
  have h_nn : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hmul_eq : (K : ENNReal) * ENNReal.ofReal |y - z| = ENNReal.ofReal ((K : ℝ) * |y - z|) := by
    rw [ENNReal.ofReal_mul h_nn]
    simp [ENNReal.ofReal_coe_nnreal]
  rw [hmul_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK : (K : ℝ) = R + 1 := rfl
  rw [hK]
  rcases le_total y z with hyz | hzy
  · exact sawBump_lip_pair (by positivity) hyz hy_abs hz_abs
  · rw [abs_sub_comm (sb y), abs_sub_comm y z]
    exact sawBump_lip_pair (by positivity) hzy hz_abs hy_abs

private lemma tendsto_add_nhdsGT_nhdsNE (u : ℝ) :
    Tendsto (fun t : ℝ ↦ u + t) (𝓝[>] 0) (𝓝[≠] u) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have hc : ContinuousAt (fun t : ℝ ↦ u + t) 0 := continuousAt_const.add continuousAt_id
      have h0 : u + (0 : ℝ) = u := add_zero u
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ne_of_gt (by linarith)

private lemma tendsto_sub_nhdsGT_nhdsNE (u : ℝ) :
    Tendsto (fun t : ℝ ↦ u - t) (𝓝[>] 0) (𝓝[≠] u) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have hc : ContinuousAt (fun t : ℝ ↦ u - t) 0 := continuousAt_const.sub continuousAt_id
      have h0 : u - (0 : ℝ) = u := sub_zero u
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ne_of_lt (by linarith)

private lemma sawDist_not_differentiableAt_int (k : ℤ) : ¬ DifferentiableAt ℝ sawDist (k : ℝ) := by
  intro hd
  have hdr := hd.hasDerivAt
  let d : ℝ := deriv sawDist (k : ℝ)
  change HasDerivAt sawDist d (k : ℝ) at hdr
  have hsl := hasDerivAt_iff_tendsto_slope.mp hdr
  have hr : Tendsto (fun t : ℝ ↦ slope sawDist (k : ℝ) ((k : ℝ) + t)) (𝓝[>] 0) (𝓝 d) :=
    hsl.comp (tendsto_add_nhdsGT_nhdsNE (k : ℝ))
  have hl : Tendsto (fun t : ℝ ↦ slope sawDist (k : ℝ) ((k : ℝ) - t)) (𝓝[>] 0) (𝓝 d) :=
    hsl.comp (tendsto_sub_nhdsGT_nhdsNE (k : ℝ))
  have hk0 : sawDist (k : ℝ) = 0 := by
    refine le_antisymm ?_ (sawDist_nonneg _)
    have hmem : (k : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨k, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_self _)
  have hslope_pos : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), sawDist (k + t) = t := fun t ht ↦ by
    refine le_antisymm ?_ ?_
    · have hmem : (k : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨k, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht.1]
    · have hne : (Set.range (Int.cast : ℤ → ℝ)).Nonempty := ⟨(k : ℝ), ⟨k, rfl⟩⟩
      rw [sawDist, Metric.le_infDist hne]
      rintro _ ⟨m, rfl⟩
      rw [Real.dist_eq]
      rcases le_or_gt m k with hmk | hkm
      · have hm : (m : ℝ) ≤ k := Int.cast_le.mpr hmk
        have hnn : 0 ≤ (k : ℝ) + t - m := by linarith [ht.1]
        rw [abs_of_nonneg hnn]
        linarith [ht.1]
      · have hm : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hkm
        have hnp : (k : ℝ) + t - m ≤ 0 := by linarith [ht.2]
        rw [abs_of_nonpos hnp]
        linarith [ht.2]
  have hslope_neg : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), sawDist (k - t) = t := fun t ht ↦ by
    refine le_antisymm ?_ ?_
    · have hmem : (k : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨k, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht.1]
    · have hne : (Set.range (Int.cast : ℤ → ℝ)).Nonempty := ⟨(k : ℝ), ⟨k, rfl⟩⟩
      rw [sawDist, Metric.le_infDist hne]
      rintro _ ⟨m, rfl⟩
      rw [Real.dist_eq]
      rcases lt_or_ge m k with hmk | hkm
      · have hm : (m : ℝ) ≤ k - 1 := by exact_mod_cast Int.le_sub_one_of_lt hmk
        have hnn : 0 ≤ (k : ℝ) - t - m := by linarith [ht.2]
        rw [abs_of_nonneg hnn]
        linarith [ht.2]
      · have hm : (k : ℝ) ≤ m := Int.cast_le.mpr hkm
        have hnp : (k : ℝ) - t - m ≤ 0 := by linarith [ht.1]
        rw [abs_of_nonpos hnp]
        linarith [ht.1]
  have hr1 : Tendsto (fun t : ℝ ↦ slope sawDist (k : ℝ) ((k : ℝ) + t)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [slope_def_field, add_sub_cancel_left, hk0, sub_zero, hslope_pos t ht, div_self ht.1.ne']
  have hl1 : Tendsto (fun t : ℝ ↦ slope sawDist (k : ℝ) ((k : ℝ) - t)) (𝓝[>] 0) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [slope_def_field, sub_sub_cancel_left, hk0, sub_zero, hslope_neg t ht,
      div_neg, div_self ht.1.ne']
  have hd1 := tendsto_nhds_unique hr hr1
  have hd2 := tendsto_nhds_unique hl hl1
  linarith

private lemma sawDist_not_differentiableAt_half (k : ℤ) :
    ¬ DifferentiableAt ℝ sawDist ((k : ℝ) + 1 / 2) := by
  intro hd
  have hdr := hd.hasDerivAt
  let u : ℝ := (k : ℝ) + 1 / 2
  let d : ℝ := deriv sawDist u
  change HasDerivAt sawDist d u at hdr
  have hsl := hasDerivAt_iff_tendsto_slope.mp hdr
  have hne : (Set.range (Int.cast : ℤ → ℝ)).Nonempty := ⟨(k : ℝ), ⟨k, rfl⟩⟩
  have hu_eq : sawDist u = 1 / 2 := by
    refine le_antisymm (sawDist_le_half u) ?_
    rw [sawDist, Metric.le_infDist hne]
    rintro _ ⟨m, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt m k with hmk | hkm
    · have hm : (m : ℝ) ≤ k := Int.cast_le.mpr hmk
      have hnn : 0 ≤ u - m := by dsimp only [u]; linarith
      rw [abs_of_nonneg hnn]
      dsimp only [u]; linarith
    · have hm : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hkm
      have hnp : u - m ≤ 0 := by dsimp only [u]; linarith
      rw [abs_of_nonpos hnp]
      dsimp only [u]; linarith
  have hsr : Tendsto (fun t : ℝ ↦ slope sawDist u (u + t)) (𝓝[>] 0) (𝓝 d) :=
    hsl.comp (tendsto_add_nhdsGT_nhdsNE u)
  have hsr_neg : Tendsto (fun t : ℝ ↦ slope sawDist u (u + t)) (𝓝[>] 0) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    have hut_eq : sawDist (u + t) = 1 / 2 - t := by
      refine le_antisymm ?_ ?_
      · have hmem : ((k + 1 : ℤ) : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨k + 1, rfl⟩
        refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
        push_cast
        have hnp : u + t - ((k : ℝ) + 1) ≤ 0 := by
          dsimp only [u]; linarith [ht.1, ht.2]
        rw [Real.dist_eq, abs_of_nonpos hnp]
        dsimp only [u]; ring
      · rw [sawDist, Metric.le_infDist hne]
        rintro _ ⟨m, rfl⟩
        rw [Real.dist_eq]
        rcases le_or_gt m k with hmk | hkm
        · have hm : (m : ℝ) ≤ k := Int.cast_le.mpr hmk
          have hnn : 0 ≤ u + t - m := by dsimp only [u]; linarith [ht.1]
          rw [abs_of_nonneg hnn]
          dsimp only [u]; linarith [ht.1]
        · have hm : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hkm
          have hnp : u + t - m ≤ 0 := by dsimp only [u]; linarith [ht.2]
          rw [abs_of_nonpos hnp]
          dsimp only [u]; linarith [ht.2]
    rw [slope_def_field, add_sub_cancel_left, hu_eq, hut_eq]
    have ht_ne : t ≠ 0 := ht.1.ne'
    field_simp [ht_ne]; ring
  have hsl_pos : Tendsto (fun t : ℝ ↦ slope sawDist u (u - t)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    have hut_eq : sawDist (u - t) = 1 / 2 - t := by
      refine le_antisymm ?_ ?_
      · have hmem : (k : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨k, rfl⟩
        refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
        have hnn : 0 ≤ u - t - k := by dsimp only [u]; linarith [ht.2]
        rw [Real.dist_eq, abs_of_nonneg hnn]
        dsimp only [u]; ring
      · rw [sawDist, Metric.le_infDist hne]
        rintro _ ⟨m, rfl⟩
        rw [Real.dist_eq]
        rcases le_or_gt m k with hmk | hkm
        · have hm : (m : ℝ) ≤ k := Int.cast_le.mpr hmk
          have hnn : 0 ≤ u - t - m := by dsimp only [u]; linarith [ht.2]
          rw [abs_of_nonneg hnn]
          dsimp only [u]; linarith
        · have hm : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hkm
          have hnp : u - t - m ≤ 0 := by dsimp only [u]; linarith [ht.1]
          rw [abs_of_nonpos hnp]
          dsimp only [u]; linarith [ht.1]
    rw [slope_def_field, sub_sub_cancel_left, hu_eq, hut_eq]
    have ht_ne : t ≠ 0 := ht.1.ne'
    field_simp [ht_ne]; ring
  have hsl_d : Tendsto (fun t : ℝ ↦ slope sawDist u (u - t)) (𝓝[>] 0) (𝓝 d) :=
    hsl.comp (tendsto_sub_nhdsGT_nhdsNE u)
  have hd1 := tendsto_nhds_unique hsr hsr_neg
  have hd2 := tendsto_nhds_unique hsl_d hsl_pos
  linarith

private lemma sawDist_deriv_abs_eq_one {u d : ℝ} (hd : HasDerivAt sawDist d u) : |d| = 1 := by
  let k : ℤ := round u
  have hk_le : |u - k| ≤ 1 / 2 := abs_sub_round u
  have hk_ne : u ≠ k := fun hEq ↦ sawDist_not_differentiableAt_int k (hEq ▸ hd.differentiableAt)
  have hne : (Set.range (Int.cast : ℤ → ℝ)).Nonempty := ⟨(k : ℝ), ⟨k, rfl⟩⟩
  by_cases hhalf : |u - k| = 1 / 2
  · have hpos_half : u - k = 1 / 2 ∨ u - k = -(1 / 2) := abs_eq (by positivity) |>.mp hhalf
    rcases hpos_half with hplus | hminus
    · exact False.elim (sawDist_not_differentiableAt_half k (by
        have hEq : u = (k : ℝ) + 1 / 2 := by linarith
        exact hEq ▸ hd.differentiableAt))
    · exact False.elim (sawDist_not_differentiableAt_half (k - 1) (by
        have hEq : u = ((k - 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
        exact hEq ▸ hd.differentiableAt))
  · have hstrict : |u - k| < 1 / 2 := lt_of_le_of_ne hk_le hhalf
    let ε : ℝ := min (|u - k|) (1 / 2 - |u - k|)
    have hε_pos : 0 < ε := lt_min (abs_pos.mpr (sub_ne_zero.mpr hk_ne)) (sub_pos.mpr hstrict)
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hk_ne) with hneg | hpos
    · have hEq : ∀ᶠ z in 𝓝 u, sawDist z = (k : ℝ) - z := by
        filter_upwards [Metric.ball_mem_nhds u hε_pos] with z hz
        rw [Metric.mem_ball, Real.dist_eq] at hz
        have hz_lt : z < k := by
          linarith [abs_lt.mp (hz.trans_le (min_le_left _ _)), abs_of_neg hneg]
        have hz_gt : k - 1 / 2 < z := by
          linarith [abs_lt.mp (hz.trans_le (min_le_right _ _)), abs_of_neg hneg]
        refine le_antisymm ?_ ?_
        · have hmem : (k : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨k, rfl⟩
          refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
          rw [Real.dist_eq, abs_of_nonpos (sub_neg.mpr hz_lt).le]
          ring
        · rw [sawDist, Metric.le_infDist hne]
          rintro _ ⟨m, rfl⟩
          rw [Real.dist_eq]
          rcases le_or_gt m (k - 1) with hmk | hkm
          · have hm : (m : ℝ) ≤ k - 1 := by exact_mod_cast hmk
            have hnn : 0 ≤ z - m := by linarith
            rw [abs_of_nonneg hnn]; linarith
          · have hm : (k : ℝ) ≤ m := by exact_mod_cast Int.le_of_sub_one_lt hkm
            have hnp : z - m ≤ 0 := by linarith
            rw [abs_of_nonpos hnp]; linarith
      have hd_neg : HasDerivAt (fun z : ℝ ↦ (k : ℝ) - z) (-1) u := by
        have h := (hasDerivAt_const u (k : ℝ)).sub (hasDerivAt_id u)
        have hfn : ((fun _ : ℝ ↦ (k : ℝ)) - id) = fun z ↦ (k : ℝ) - z := rfl
        rw [hfn] at h
        exact h.congr_deriv (by norm_num)
      have hEq_d := (hd.congr_of_eventuallyEq (EventuallyEq.symm hEq)).unique hd_neg
      rw [hEq_d]
      norm_num
    · have hEq : ∀ᶠ z in 𝓝 u, sawDist z = z - (k : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds u hε_pos] with z hz
        rw [Metric.mem_ball, Real.dist_eq] at hz
        have hz_gt : (k : ℝ) < z := by
          linarith [abs_lt.mp (hz.trans_le (min_le_left _ _)), abs_of_pos hpos]
        have hz_lt : z < k + 1 / 2 := by
          linarith [abs_lt.mp (hz.trans_le (min_le_right _ _)), abs_of_pos hpos]
        refine le_antisymm ?_ ?_
        · have hmem : (k : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨k, rfl⟩
          refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
        · rw [sawDist, Metric.le_infDist hne]
          rintro _ ⟨m, rfl⟩
          rw [Real.dist_eq]
          rcases le_or_gt m k with hmk | hkm
          · have hm : (m : ℝ) ≤ k := Int.cast_le.mpr hmk
            have hnn : 0 ≤ z - m := by linarith
            rw [abs_of_nonneg hnn]; linarith
          · have hm : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hkm
            have hnp : z - m ≤ 0 := by linarith
            rw [abs_of_nonpos hnp]; linarith
      have hd_pos : HasDerivAt (fun z : ℝ ↦ z - (k : ℝ)) 1 u := by
        have h := (hasDerivAt_id u).sub (hasDerivAt_const u (k : ℝ))
        have hfn : (id - fun _ : ℝ ↦ (k : ℝ)) = fun z ↦ z - (k : ℝ) := rfl
        rw [hfn] at h
        exact h.congr_deriv (by norm_num)
      have hEq_d := (hd.congr_of_eventuallyEq (EventuallyEq.symm hEq)).unique hd_pos
      rw [hEq_d]
      norm_num

/-- Counterexample showing that pointwise `DifferentiableAt` on `g` in `\label{lem:halfThm1}`
(`main.tex:1789-1797`) does not guarantee existence of a sequence `t_k → 0⁺` along which
`s ↦ ‖gradG g h (x̄ + s • v)‖` is differentiable with derivative tending to `0`: on `ℝ¹`, the
locally Lipschitz field `g₀(x) = ((1 - x₀)² + (1 - x₀)² dist(1 / (1 - x₀), ℤ)) e₀` (extended by
`0` at `x₀ ≥ 1`) is differentiable at `x̄ = (1)` and satisfies all CBF and ray blow-up hypotheses
with `v = (-1)` and `v^T β_f(x̄) = -2 ≤ 0`, yet wherever `s ↦ ‖gradG g h (x̄ + s • v)‖` is
differentiable near `0`, `|d/ds ‖gradG‖| ≥ 1 / 2`. -/
theorem counterexample_lem_halfThm1 :
    let saw : ℝ → ℝ := fun t ↦
      if 0 < t then t ^ 2 * Metric.infDist (1 / t) (Set.range (Int.cast : ℤ → ℝ)) else 0
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (2 * (1 - x 0)) • EuclideanSpace.single 0 (1 : ℝ)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ ((1 - x 0) ^ 2 + saw (1 - x 0)) • EuclideanSpace.single 0 (1 : ℝ)
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
    let xBar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin 1) := (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    IsCBFOn Set.univ f g h Set.univ id (cbfSafeSet Set.univ h) ∧
      IsCompact (cbfSafeSet Set.univ h) ∧
      ContDiffOn ℝ 2 h Set.univ ∧
      DifferentiableAt ℝ f xBar ∧
      (∀ i, DifferentiableAt ℝ (g i) xBar) ∧
      DifferentiableAt ℝ (id : ℝ → ℝ) 0 ∧
      xBar ∈ cbfDiscontSet Set.univ f g h ∧
      ⟪cbfBetaDrift f h id xBar, v⟫_ℝ ≤ 0 ∧
      Filter.limsup
        (fun t : ℝ ↦ (‖minNormSafeController f g h id (xBar + t • v)‖ : EReal))
        (𝓝[>] 0) = ⊤ ∧
      ¬ ∃ tSeq : ℕ → ℝ,
        (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧
        (∀ k, xBar + tSeq k • v ∈ nonzeroControlSet f h id (cbfSafeSet Set.univ h)) ∧
        (∃ dSeq : ℕ → ℝ,
          (∀ k, HasDerivAt (fun s : ℝ ↦ ‖gradG g h (xBar + s • v)‖) (dSeq k) (tSeq k)) ∧
          Tendsto dSeq atTop (𝓝 0)) := by
  intro saw f g h xBar v
  have hsaw_eq : saw = fun t : ℝ ↦ if 0 < t then t ^ 2 * sawDist (1 / t) else 0 := rfl
  have hh_eq : h = fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ := by
    ext z
    rw [real_inner_self_eq_norm_sq, norm_sq_fin1_ea]
  have hh_cd : ContDiff ℝ 2 h := hh_eq ▸ contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
  have hh_c1 : ContDiffOn ℝ 1 h Set.univ := (hh_cd.of_le (by norm_num)).contDiffOn
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf_cd : ContDiff ℝ 1 f :=
    ((contDiff_const.mul (contDiff_const.sub p0.contDiff))).smul contDiff_const
  have hg_lip : ∀ i : Fin 1, LocallyLipschitzOn Set.univ (g i) := by
    intro _
    have hcomp_lip : LocallyLipschitz fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((1 - x 0) ^ 2 + saw (1 - x 0)) := by
      have h1 : LocallyLipschitz (fun t : ℝ ↦ t ^ 2 + saw t) :=
        ((contDiff_id (𝕜 := ℝ)).pow 2).locallyLipschitz.add locallyLipschitz_sawBump
      have h2 : LocallyLipschitz (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - x 0) :=
        (contDiff_const.sub p0.contDiff).locallyLipschitz
      exact h1.comp h2
    let e0CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))
    have hsm : LocallyLipschitz (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((1 - x 0) ^ 2 + saw (1 - x 0)) • (EuclideanSpace.single 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin 1))) :=
      e0CLM.lipschitzWith.locallyLipschitz.comp hcomp_lip
    exact hsm.locallyLipschitzOn
  have hC_eq : cbfSafeSet Set.univ h = Metric.closedBall 0 1 := by
    ext x
    rw [mem_cbfSafeSet_iff, Metric.mem_closedBall, dist_zero_right]
    simp only [mem_univ, true_and, h, ← norm_sq_fin1_ea, sub_nonneg]
    exact ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩
  have hcomp : IsCompact (cbfSafeSet Set.univ h) := hC_eq ▸ isCompact_closedBall 0 1
  have hreg : ∀ x ∈ frontier (cbfSafeSet Set.univ h), gradient h x ≠ 0 := by
    intro x hx hzero
    rw [hC_eq, frontier_closedBall' 0 1, mem_sphere_zero_iff_norm] at hx
    have hsq : (x 0) ^ 2 = 1 := by rw [← norm_sq_fin1_ea, hx, one_pow]
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hzero
    rw [gradient_barrier_1d] at h0
    simp only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> linarith
  have hgradG_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradG g h x 0 = -2 * x 0 * ((1 - x 0) ^ 2 + saw (1 - x 0)) := fun x ↦ by
    rw [gradG_apply, gradient_barrier_1d, real_inner_smul_left]
    simp only [g, real_inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    ring
  have hmargin_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      cbfDriftMargin f h id x = 1 - 4 * x 0 + 3 * (x 0) ^ 2 := fun x ↦ by
    rw [cbfDriftMargin_apply, gradient_barrier_1d, real_inner_smul_left]
    simp only [f, h, id_eq, real_inner_smul_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real]
    ring
  have hcbf : IsCBFOn Set.univ f g h Set.univ id (cbfSafeSet Set.univ h) := by
    refine isCBFOn_iff.mpr ⟨isOpen_univ, locallyLipschitzOn_univ_of_contDiff_ea hf_cd,
      hg_lip, hh_c1, isExtendedClassKOn_id (by simp), Subset.rfl, subset_univ _,
      fun _ _ ↦ trivial, hreg, fun x _ ↦ ?_⟩
    by_cases hx0 : x 0 = 0 ∨ x 0 = 1
    · refine ⟨0, mem_cbfInputSet_iff.mpr ?_⟩
      have hG0 : gradG g h x = 0 := by
        ext i
        rw [Subsingleton.elim i 0, hgradG_eval]
        rcases hx0 with h0x | h0x <;> simp [h0x, saw]
      rw [hG0, inner_zero_left, add_zero, hmargin_eval]
      rcases hx0 with h0x | h0x
      · rw [h0x]; norm_num
      · rw [h0x]; norm_num
    · push Not at hx0
      have hpos : 0 < (1 - x 0) ^ 2 + saw (1 - x 0) := by
        have h1 : 0 < (1 - x 0) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hx0.2.symm)
        have h2 : 0 ≤ saw (1 - x 0) := sawBump_nonneg saw rfl _
        linarith
      have hne : gradG g h x ≠ 0 := fun hg ↦ by
        have h0 : gradG g h x 0 = 0 := by rw [hg]; simp
        rw [hgradG_eval] at h0
        exact mul_ne_zero (mul_ne_zero (by norm_num) hx0.1) hpos.ne' h0
      exact ⟨minNormHalfSpace (gradG g h x) (cbfDriftMargin f h id x),
        mem_cbfInputSet_iff.mpr (minNormHalfSpace_mem (Or.inr hne))⟩
  have hg_diff : ∀ i : Fin 1, DifferentiableAt ℝ (g i) xBar := fun i ↦ by
    have hcomp_fd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((1 - x 0) ^ 2 + saw (1 - x 0))) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) xBar := by
      have h10 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - x 0) (-p0) xBar := by
        have h := (hasFDerivAt_const (1 : ℝ) xBar).sub p0.hasFDerivAt
        have hfn : ((fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) - ⇑p0) = fun x ↦ 1 - x 0 := rfl
        rw [hfn] at h
        simpa only [zero_sub] using h
      have hzero_val : (1 : ℝ) - xBar 0 = 0 := by simp [xBar]
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 ((1 : ℝ) - xBar 0) := by
        rw [hzero_val]
        exact (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
      have hsaw : HasDerivAt saw 0 ((1 : ℝ) - xBar 0) := by
        rw [hzero_val, hsaw_eq]
        exact sawBump_hasDerivAt_zero
      have hsum : HasDerivAt (fun t : ℝ ↦ t ^ 2 + saw t) 0 ((1 : ℝ) - xBar 0) := by
        have h := hsq.add hsaw
        have hfn : ((fun t : ℝ ↦ t ^ 2) + saw) = fun t ↦ t ^ 2 + saw t := rfl
        rw [hfn, add_zero] at h
        exact h
      have hcomp := hsum.comp_hasFDerivAt xBar h10
      rw [zero_smul] at hcomp
      exact hcomp
    have hEq : g i = fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((1 - x 0) ^ 2 + saw (1 - x 0)) • EuclideanSpace.single 0 (1 : ℝ) := rfl
    rw [hEq]
    exact (hcomp_fd.smul_const (EuclideanSpace.single 0 (1 : ℝ))).differentiableAt
  have hxBar_Z : xBar ∈ cbfDiscontSet Set.univ f g h := by
    rw [mem_cbfDiscontSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hC_eq, frontier_closedBall' 0 1, mem_sphere_zero_iff_norm]
      simp [xBar]
    · rw [gradient_barrier_1d, real_inner_smul_left]
      simp [xBar, f]
    · ext i
      rw [Subsingleton.elim i 0, hgradG_eval]
      simp [xBar, saw]
  have hβf_le : ⟪cbfBetaDrift f h id xBar, v⟫_ℝ ≤ 0 := by
    have hγ_deriv : HasDerivAt (fun t : ℝ ↦ xBar + t • v) v 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xBar
    have hγ0 : xBar + (0 : ℝ) • v = xBar := by simp
    have hN_fd : HasFDerivAt (cbfDriftMargin f h id)
        (innerSL ℝ (cbfBetaDrift f h id xBar)) (xBar + (0 : ℝ) • v) := by
      rw [hγ0]
      exact hasFDerivAt_cbfDriftMargin isOpen_univ (mem_univ xBar) hh_cd.contDiffOn
        (hf_cd.differentiable one_ne_zero xBar) differentiableAt_id
    have hd1 := hN_fd.comp_hasDerivAt 0 hγ_deriv
    have hfn : (cbfDriftMargin f h id ∘ fun t : ℝ ↦ xBar + t • v) =
        fun t : ℝ ↦ -2 * t + 3 * t ^ 2 := by
      ext t
      rw [Function.comp_apply, hmargin_eval]
      have hxt : (xBar + t • v) 0 = 1 - t := by simp [xBar, v, sub_eq_add_neg]
      rw [hxt]
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ -2 * t + 3 * t ^ 2) (-2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
      have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) 0 0 := by
        have h := (hasDerivAt_pow 2 (0 : ℝ)).const_mul 3
        exact h.congr_deriv (by norm_num)
      have h := h1.add h2
      have hfn2 : ((fun t : ℝ ↦ -2 * t) + fun t : ℝ ↦ 3 * t ^ 2) =
          fun t : ℝ ↦ -2 * t + 3 * t ^ 2 := rfl
      rw [hfn2] at h
      exact h.congr_deriv (by norm_num)
    rw [hfn] at hd1
    have hEq := hd1.unique hd2
    simp only [innerSL_apply_apply] at hEq
    linarith
  have hlim_top : Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h id (xBar + t • v)‖ : EReal))
      (𝓝[>] 0) = ⊤ := by
    have hlb : Tendsto (fun t : ℝ ↦ (2 - 3 * t) / (3 * t)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun t : ℝ ↦ (2 - 3 * t) / 3) (𝓝[>] 0) (𝓝 (2 / 3)) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (2 - 3 * t) / 3) 0 := by fun_prop
        have h0 : ((2 - 3 * (0 : ℝ)) / 3) = 2 / 3 := by norm_num
        exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
      have hprod := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3) h1
        tendsto_inv_nhdsGT_zero
      refine hprod.congr fun t ↦ by ring
    have htop_e : Tendsto (fun t : ℝ ↦ ((2 - 3 * t) / (3 * t) : EReal)) (𝓝[>] 0) (𝓝 ⊤) :=
      EReal.tendsto_coe_nhds_top_iff.mpr hlb
    have hlim_eq : Filter.limsup
        (fun t : ℝ ↦ ((2 - 3 * t) / (3 * t) : EReal)) (𝓝[>] 0) = ⊤ := htop_e.limsup_eq
    refine eq_top_iff.mpr (hlim_eq ▸ Filter.limsup_le_limsup ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    refine EReal.coe_le_coe_iff.mpr ?_
    have hxt : (xBar + t • v) 0 = 1 - t := by simp [xBar, v, sub_eq_add_neg]
    have hxC : xBar + t • v ∈ cbfSafeSet Set.univ h := by
      rw [mem_cbfSafeSet_iff]
      refine ⟨trivial, ?_⟩
      dsimp only [h]
      rw [hxt]
      nlinarith [ht.1, ht.2]
    have hN : cbfDriftMargin f h id (xBar + t • v) = -t * (2 - 3 * t) := by
      rw [hmargin_eval, hxt]
      ring
    have hN_neg : cbfDriftMargin f h id (xBar + t • v) < 0 := by
      rw [hN]
      nlinarith [ht.1, ht.2]
    have hG_pos : 0 < ‖gradG g h (xBar + t • v)‖ := by
      have h1 : 0 < t ^ 2 + saw t := by
        have := sawBump_nonneg saw rfl t
        nlinarith [sq_pos_of_pos ht.1]
      have hval : gradG g h (xBar + t • v) 0 = -2 * (1 - t) * (t ^ 2 + saw t) := by
        rw [hgradG_eval, hxt, sub_sub_cancel]
      have hne : gradG g h (xBar + t • v) ≠ 0 := fun hg ↦ by
        have h0 : gradG g h (xBar + t • v) 0 = 0 := by rw [hg]; simp
        rw [hval] at h0
        nlinarith [ht.2, h1]
      exact norm_pos_iff.mpr hne
    have hG_norm : ‖gradG g h (xBar + t • v)‖ = 2 * (1 - t) * (t ^ 2 + saw t) := by
      have hval : gradG g h (xBar + t • v) 0 = -2 * (1 - t) * (t ^ 2 + saw t) := by
        rw [hgradG_eval, hxt, sub_sub_cancel]
      have hsq : ‖gradG g h (xBar + t • v)‖ ^ 2 = (2 * (1 - t) * (t ^ 2 + saw t)) ^ 2 := by
        rw [norm_sq_fin1_ea, hval]
        ring
      have hnn : 0 ≤ 2 * (1 - t) * (t ^ 2 + saw t) := by
        have := sawBump_nonneg saw rfl t
        nlinarith [ht.1, ht.2]
      nlinarith [norm_nonneg (gradG g h (xBar + t • v))]
    have hG_le : ‖gradG g h (xBar + t • v)‖ ≤ 3 * t ^ 2 := by
      rw [hG_norm]
      have hsb : saw t ≤ t ^ 2 / 2 := by simpa [hsaw_eq] using sawBump_le_half_sq t
      nlinarith [ht.1, ht.2]
    rw [norm_minNormSafeController_of_neg hcbf (mem_nonzeroControlSet_iff.mpr ⟨hxC, hN_neg⟩), hN]
    have hnum_eq : -(-t * (2 - 3 * t)) = t * (2 - 3 * t) := by ring
    rw [hnum_eq]
    calc
      (2 - 3 * t) / (3 * t) = (t * (2 - 3 * t)) / (3 * t ^ 2) := by
        have ht_ne : t ≠ 0 := ht.1.ne'
        field_simp [ht_ne]
      _ ≤ (t * (2 - 3 * t)) / ‖gradG g h (xBar + t • v)‖ := by
        exact div_le_div_of_nonneg_left (by nlinarith [ht.1, ht.2]) hG_pos hG_le
  have hno_seq : ¬ ∃ tSeq : ℕ → ℝ,
      (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧
      (∀ k, xBar + tSeq k • v ∈ nonzeroControlSet f h id (cbfSafeSet Set.univ h)) ∧
      (∃ dSeq : ℕ → ℝ,
        (∀ k, HasDerivAt (fun s : ℝ ↦ ‖gradG g h (xBar + s • v)‖) (dSeq k) (tSeq k)) ∧
        Tendsto dSeq atTop (𝓝 0)) := by
    rintro ⟨tSeq, ht_pos, ht_zero, _, dSeq, hd_deriv, hd_zero⟩
    have hev : ∀ᶠ k in atTop, tSeq k < 1 / 8 ∧ |dSeq k| < 1 / 2 :=
      (ht_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
        (hd_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) |>.mono
          fun k hk ↦ by simpa [Real.dist_eq] using hk)
    obtain ⟨k, hk_lt, hk_d⟩ := hev.exists
    let t : ℝ := tSeq k
    let d : ℝ := dSeq k
    have ht0 : 0 < t := ht_pos k
    have ht8 : t < 1 / 8 := hk_lt
    have hderiv_G : HasDerivAt (fun s : ℝ ↦ ‖gradG g h (xBar + s • v)‖) d t := hd_deriv k
    let G0 : ℝ → ℝ := fun s ↦ 2 * (1 - s) * (s ^ 2 + saw s)
    have hEq_G : ∀ᶠ s in 𝓝 t, G0 s = ‖gradG g h (xBar + s • v)‖ := by
      filter_upwards [Ioo_mem_nhds ht0 (by linarith : t < 1)] with s hs
      have hxs : (xBar + s • v) 0 = 1 - s := by simp [xBar, v, sub_eq_add_neg]
      have hval : gradG g h (xBar + s • v) 0 = -2 * (1 - s) * (s ^ 2 + saw s) := by
        rw [hgradG_eval, hxs, sub_sub_cancel]
      have hsq : ‖gradG g h (xBar + s • v)‖ ^ 2 = (G0 s) ^ 2 := by
        rw [norm_sq_fin1_ea, hval]
        dsimp only [G0]
        ring
      have hnn : 0 ≤ G0 s := by
        have := sawBump_nonneg saw rfl s
        dsimp only [G0]
        nlinarith [hs.1, hs.2]
      nlinarith [norm_nonneg (gradG g h (xBar + s • v))]
    have hG0_deriv : HasDerivAt G0 d t := hderiv_G.congr_of_eventuallyEq hEq_G
    have hpoly_deriv : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) * s ^ 2)
        (4 * t - 6 * t ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t := by
        have hs := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hfn1 : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun s ↦ 1 - s := rfl
        rw [hfn1] at hs
        exact (hs.const_mul 2).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h := h1.mul h2
      have hfn2 : ((fun s : ℝ ↦ 2 * (1 - s)) * fun s : ℝ ↦ s ^ 2) =
          fun s : ℝ ↦ 2 * (1 - s) * s ^ 2 := rfl
      rw [hfn2] at h
      exact h.congr_deriv (by ring)
    have hrem_deriv : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) * saw s)
        (d - (4 * t - 6 * t ^ 2)) t := by
      have hsub := hG0_deriv.sub hpoly_deriv
      have hfn : (G0 - fun s : ℝ ↦ 2 * (1 - s) * s ^ 2) =
          fun s : ℝ ↦ 2 * (1 - s) * saw s := by
        ext s
        dsimp only [G0, Pi.sub_def]
        ring
      rw [hfn] at hsub
      exact hsub
    have hdiv_deriv : HasDerivAt (fun s : ℝ ↦ saw s)
        (((d - (4 * t - 6 * t ^ 2)) - (-2) * saw t) / (2 * (1 - t))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t := by
        have hs := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hfn1 : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun s ↦ 1 - s := rfl
        rw [hfn1] at hs
        exact (hs.const_mul 2).congr_deriv (by norm_num)
      have hquot := HasDerivAt.div hrem_deriv h1 (by linarith)
      have hEq_div : ∀ᶠ s in 𝓝 t,
          saw s = ((fun s : ℝ ↦ 2 * (1 - s) * saw s) / fun s : ℝ ↦ 2 * (1 - s)) s := by
        filter_upwards [Ioo_mem_nhds ht0 (by linarith : t < 1)] with s hs
        simp only [Pi.div_def]
        have hne : 2 * (1 - s) ≠ 0 := by linarith [hs.2]
        exact (mul_div_cancel_left₀ (saw s) hne).symm
      have hq := hquot.congr_of_eventuallyEq hEq_div
      refine hq.congr_deriv ?_
      have h2t : 2 * (1 - t) ≠ 0 := by linarith
      field_simp [h2t]
    let ds : ℝ := ((d - (4 * t - 6 * t ^ 2)) - (-2) * saw t) / (2 * (1 - t))
    have hdiv_sawDist : HasDerivAt (fun s : ℝ ↦ sawDist (1 / s))
        ((ds - 2 * t * sawDist (1 / t)) / t ^ 2) t := by
      have htsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h_eq_sq : ∀ᶠ s in 𝓝 t, s ^ 2 * sawDist (1 / s) = saw s := by
        filter_upwards [Ioi_mem_nhds ht0] with s (hs : 0 < s)
        simp [hsaw_eq, hs]
      have hprod_d : HasDerivAt (fun s : ℝ ↦ s ^ 2 * sawDist (1 / s)) ds t :=
        hdiv_deriv.congr_of_eventuallyEq h_eq_sq
      have hquot := HasDerivAt.div hprod_d htsq (pow_ne_zero 2 ht0.ne')
      have hEq_div : ∀ᶠ s in 𝓝 t,
          sawDist (1 / s) =
            ((fun s : ℝ ↦ s ^ 2 * sawDist (1 / s)) / fun s : ℝ ↦ s ^ 2) s := by
        filter_upwards [Ioi_mem_nhds ht0] with s (hs : 0 < s)
        simp only [Pi.div_def]
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
        field_simp [hs2]
      have hq := hquot.congr_of_eventuallyEq hEq_div
      refine hq.congr_deriv ?_
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
      field_simp [ht2]
    let du : ℝ := (ds - 2 * t * sawDist (1 / t)) / t ^ 2
    have hcomp_sawDist : HasDerivAt sawDist (-t ^ 2 * du) (1 / t) := by
      have hinv : HasDerivAt (fun u : ℝ ↦ 1 / u) (-t ^ 2) (1 / t) := by
        have h := hasDerivAt_inv (one_div_ne_zero ht0.ne')
        have hfn : (Inv.inv : ℝ → ℝ) = fun u ↦ 1 / u := funext fun u ↦ (one_div u).symm
        rw [hfn] at h
        refine h.congr_deriv ?_
        have ht_ne : t ≠ 0 := ht0.ne'
        field_simp [ht_ne]
      have ht_inv : 1 / (1 / t) = t := one_div_one_div t
      have hdiv_sawDist' : HasDerivAt (fun s : ℝ ↦ sawDist (1 / s)) du (1 / (1 / t)) := by
        rwa [ht_inv]
      have hc := hdiv_sawDist'.comp (1 / t) hinv
      have hfn_c : ((fun s : ℝ ↦ sawDist (1 / s)) ∘ fun u : ℝ ↦ 1 / u) = sawDist := by
        ext u
        simp
      rw [hfn_c] at hc
      refine hc.congr_deriv ?_
      ring
    have hdu_abs : |-t ^ 2 * du| = 1 := sawDist_deriv_abs_eq_one hcomp_sawDist
    have hsimp : -t ^ 2 * du = 2 * t * sawDist (1 / t) - ds := by
      dsimp only [du]
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
      field_simp [ht2]
      ring
    rw [hsimp] at hdu_abs
    have hsaw_t : saw t = t ^ 2 * sawDist (1 / t) := by simp [hsaw_eq, ht0]
    have hsaw_t_le : saw t ≤ t ^ 2 / 2 := by simpa [hsaw_eq] using sawBump_le_half_sq t
    have hsd_le : sawDist (1 / t) ≤ 1 / 2 := sawDist_le_half _
    have hds_eq : ds * (2 * (1 - t)) = d - (4 * t - 6 * t ^ 2) + 2 * saw t := by
      dsimp only [ds]
      have h2t : 1 - t ≠ 0 := by linarith
      field_simp [h2t]
      ring
    have hds_bound : |ds| * (2 * (1 - t)) ≤ |d| + 4 * t + 6 * t ^ 2 + t ^ 2 := by
      rw [← abs_of_pos (show 0 < 2 * (1 - t) by linarith), ← abs_mul, hds_eq]
      have h1 : |d - (4 * t - 6 * t ^ 2) + 2 * saw t| ≤
          |d - (4 * t - 6 * t ^ 2)| + |2 * saw t| := abs_add_le _ _
      have h2 : |d - (4 * t - 6 * t ^ 2)| ≤ |d| + |4 * t - 6 * t ^ 2| := by
        simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le d 0 (4 * t - 6 * t ^ 2)
      have h3 : |4 * t - 6 * t ^ 2| ≤ |4 * t| + |6 * t ^ 2| := by
        have := abs_sub_le (4 * t) 0 (6 * t ^ 2)
        simpa [sub_zero, zero_sub, abs_neg] using this
      have h4t : |4 * t| = 4 * t := abs_of_pos (by positivity)
      have h6t : |6 * t ^ 2| = 6 * t ^ 2 := abs_of_pos (by positivity)
      have h4 : |2 * saw t| ≤ t ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sawBump_nonneg saw rfl t)]
        linarith
      linarith [h1, h2, h3, h4t, h6t, h4]
    have hds_half : |ds| < 3 / 4 := by
      have h2t_ge : 7 / 4 ≤ 2 * (1 - t) := by linarith
      have hnum_lt : |d| + 4 * t + 6 * t ^ 2 + t ^ 2 < 21 / 16 := by
        nlinarith [hk_d, ht0, ht8]
      nlinarith [abs_nonneg ds]
    have h1_lt : |2 * t * sawDist (1 / t) - ds| ≤ 2 * t * (1 / 2) + |ds| := by
      have h1 : |2 * t * sawDist (1 / t) - ds| ≤ |2 * t * sawDist (1 / t)| + |ds| := by
        simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le (2 * t * sawDist (1 / t)) 0 ds
      have h2 : |2 * t * sawDist (1 / t)| ≤ 2 * t * (1 / 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht0,
          abs_of_nonneg (sawDist_nonneg _)]
        nlinarith [ht0]
      linarith
    linarith [hdu_abs, h1_lt, hds_half, ht8]
  exact ⟨hcbf, hcomp, hh_cd.contDiffOn, (hf_cd.differentiable one_ne_zero) xBar, hg_diff,
    differentiableAt_id, hxBar_Z, hβf_le, hlim_top, hno_seq⟩

end SawtoothHalfThm1

end Papers.arxiv_2306_07398

end
