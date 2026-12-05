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

public import PaperLib.Analysis.Calculus.GeneralizedLHopital
public import Papers.arxiv_2306_07398.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2306.07398v1`

This module formalizes concrete counterexamples on canonical finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin d)` (`d ∈ {1, 2}`) illustrating five statement discrepancies in
`arXiv:2306.07398v1`, while satisfying all standing and local smoothness, compactness, regularity,
and Control Barrier Function hypotheses:

1. A strong CBF on `ℝ²` (`D = Set.univ`, `α = id`) with compact unit-disk safe set whose
   minimum-norm safe controller `u*` is discontinuous on the safe set because `K_cbf(x)` fails
   lower hemicontinuity at a boundary point where `∇h(x) G(x) = 0` and `N(x) = 0`.
2. A smooth strong CBF on `ℝ¹` (`D = Set.univ`, `α = id`) with compact safe set `[-1, 1]` whose
   control gain `∇h(x) G(x)` never vanishes on `∂C` (so `Z_h = ∅`), yet has an interior zero of
   both `N` and `∇h G` at `x = 1 / 2 ∈ (-1, 1)` causing `u*` to blow up on `C`.
3. A smooth strong CBF `h(x) = x₀² (1 - x₀²)` on `ℝ¹` with compact safe set `[-1, 1]` and regular
   boundary `∂C = {-1, 1}` that vanishes tangentially at `0 ∈ interior C`, placing `0 ∈ Z_{h, α}`
   outside `∂C` for every extended class-$\kappa$ function `α`.
4. A smooth CBF on the closed unit disk in `ℝ²` where the linearized directional test at
   `x̄ = (1, 0) ∈ Z_h` admits a tangential solution `v = (0, 1)` with `c₁ = 0` and `c₂ = -2 < 0`,
   yet the straight ray `x̄ + t • v` leaves both the safe set `C` and the feasible domain
   `{y | K_cbf(y) ≠ ∅}` for every `t > 0`.
5. Smooth functions `f(t) = 1` and `g(t) = t` on `(0, 1)` with `g ≠ 0`, `g' ≠ 0`, and `g(t) → 0⁺`
   for which `limsup (f / g) = ⊤ > 0 = limsup (f' / g')` when the indeterminate-form hypothesis
   `f(t) → 0` is omitted.

## Main declarations

* `Papers.arxiv_2306_07398.counterexample_lem_strongImpliesBounded`: strong CBF on `ℝ²` with
  compact safe set whose minimum-norm safe controller is discontinuous at `(1, 0)`.
* `Papers.arxiv_2306_07398.counterexample_lem_LghNeq0_and_cor_boundedness`: smooth strong CBF on
  `ℝ¹` with compact safe set and `gradG ≠ 0` on `∂C` (`cbfDiscontSet = ∅`) whose minimum-norm safe
  controller is unbounded on `C`.
* `Papers.arxiv_2306_07398.counterexample_lem_ZinBoundary`: smooth strong CBF on `ℝ¹` with
  compact safe set for which `0 ∈ interior C` belongs to `cbfDiscontSetAlpha` for every extended
  class-$\kappa$ function `α`.
* `Papers.arxiv_2306_07398.counterexample_thm_mimoBoundedness_ray_c1_zero`: smooth CBF on the
  unit disk in `ℝ²` whose tangential linear-test solution (`c₁ = 0`, `c₂ = -2 < 0`) yields an
  infeasible straight ray `x̄ + t • v` (`K_cbf = ∅`, outside `C`) for all `t > 0`.
* `Papers.arxiv_2306_07398.counterexample_lem_genLhopital`: witness on `(0, 1)` refuting the
  generalized L'Hôpital inequality when `f(t) → 0` is omitted.

## Source correspondence

Corresponds to statement discrepancies documented for `main.tex`
(`arXiv:2306.07398v1`):
* `\label{lem:strongImpliesBounded}` (`main.tex:554-558`):
  `Papers.arxiv_2306_07398.counterexample_lem_strongImpliesBounded`.
* `\label{lem:LghNeq0}` (`main.tex:596-602`) and Section 5 Corollary (`main.tex:1534-1538`):
  `Papers.arxiv_2306_07398.counterexample_lem_LghNeq0_and_cor_boundedness`.
* `\label{lem:ZinBoundary}` (`main.tex:1003-1013`):
  `Papers.arxiv_2306_07398.counterexample_lem_ZinBoundary`.
* `\label{thm:mimoBoundedness}`(i) (`main.tex:1233-1236`):
  `Papers.arxiv_2306_07398.counterexample_thm_mimoBoundedness_ray_c1_zero`.
* `\label{lem:genLhopital}` (`main.tex:1771-1784`):
  `Papers.arxiv_2306_07398.counterexample_lem_genLhopital`.

## Formalization Notes

Provides the compiling Euclidean counterexamples accompanying `README.md#formalization-notes`
for the five statement discrepancies in `arXiv:2306.07398v1`:
* `\label{lem:strongImpliesBounded}` (`main.tex:554-558`): strong CBFs with compact safe sets need
  not admit continuous minimum-norm safe controllers
  (`Papers.arxiv_2306_07398.counterexample_lem_strongImpliesBounded`).
* `\label{lem:LghNeq0}` (`main.tex:596-602`) and Section 5 Corollary (`main.tex:1534-1538`):
  nonvanishing boundary control gain (`Z_h = ∅`) alone does not prevent interior blow-up of `u*`
  at interior zeros of `h`
  (`Papers.arxiv_2306_07398.counterexample_lem_LghNeq0_and_cor_boundedness`).
* `\label{lem:ZinBoundary}` (`main.tex:1003-1013`): `Z_{h, α} ⊆ ∂C` fails without excluding
  interior zeros of `h` (`Papers.arxiv_2306_07398.counterexample_lem_ZinBoundary`).
* `\label{thm:mimoBoundedness}`(i) (`main.tex:1233-1236`): when `c₁ = 0` and `c₂ < 0` in the
  linearized directional test, straight rays `x̄ + t • v` can leave both `C` and the feasible locus
  `{y | K_cbf(y) ≠ ∅}`
  (`Papers.arxiv_2306_07398.counterexample_thm_mimoBoundedness_ray_c1_zero`).
* `\label{lem:genLhopital}` (`main.tex:1771-1784`): generalized L'Hôpital's upper inequality fails
  without the indeterminate-form hypothesis `f(t) → 0`
  (`Papers.arxiv_2306_07398.counterexample_lem_genLhopital`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter HasDerivAt InnerProductSpace Metric Set
open scoped InnerProductSpace Topology

/-! ### Private Euclidean and unit-ball helper lemmas -/

section Helpers

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma hasFDerivAt_norm_sq_eucl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, z⟫_ℝ)
      ((fderivInnerCLM ℝ (x, x)).comp ((ContinuousLinearMap.id ℝ _).prod
        (ContinuousLinearMap.id ℝ _))) x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have hfn : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, z⟫_ℝ) := by
    ext z
    exact (real_inner_self_eq_norm_sq z).symm
  have hlin : ((fderivInnerCLM ℝ (x, x)).comp ((ContinuousLinearMap.id ℝ _).prod
      (ContinuousLinearMap.id ℝ _))) = (2 : ℝ) • innerSL ℝ x := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, FunLike.coe_smul,
      Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v x]
    ring
  rw [hfn, ← hlin]
  exact h1

private lemma hasFDerivAt_unitDiskCBF {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_norm_sq_eucl x).neg.const_add (1 : ℝ)
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) + (-fun z ↦ ‖z‖ ^ 2) y) =
      (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2) := by
    ext z
    simp [sub_eq_add_neg]
  have hlin : -((2 : ℝ) • innerSL ℝ x) = (-2 : ℝ) • innerSL ℝ x := by
    ext v
    simp
  rwa [hfn, hlin] at h

private lemma gradient_unitDiskCBF {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2) x = (-2 : ℝ) • x := by
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ((-2 : ℝ) • x) =
      (-2 : ℝ) • innerSL ℝ x := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2)
      ((-2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact hasFDerivAt_unitDiskCBF x
  exact hgrad.gradient

private lemma contDiff_unitDiskCBF {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2) := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ) := by
    ext z
    rw [real_inner_self_eq_norm_sq]
  rw [hfn]
  exact contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)

private lemma cbfSafeSet_unitDiskCBF_eq_closedBall {n : ℕ} :
    cbfSafeSet Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2) =
      Metric.closedBall 0 1 := by
  ext z
  rw [mem_cbfSafeSet_iff, mem_closedBall_zero_iff]
  simp only [mem_univ, true_and, sub_nonneg]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩

private lemma isCompact_cbfSafeSet_unitDiskCBF {n : ℕ} :
    IsCompact (cbfSafeSet Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2)) := by
  rw [cbfSafeSet_unitDiskCBF_eq_closedBall]
  exact isCompact_closedBall 0 1

private lemma frontier_cbfSafeSet_unitDiskCBF {n : ℕ} [NeZero n] :
    frontier (cbfSafeSet Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2)) =
      Metric.sphere 0 1 := by
  rw [cbfSafeSet_unitDiskCBF_eq_closedBall, frontier_closedBall' 0 1]

private lemma gradient_ne_zero_on_frontier_unitDiskCBF {n : ℕ} [NeZero n]
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (cbfSafeSet Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2))) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2) x ≠ 0 := by
  rw [frontier_cbfSafeSet_unitDiskCBF, mem_sphere_zero_iff_norm] at hx
  rw [gradient_unitDiskCBF]
  refine smul_ne_zero (by norm_num) ?_
  intro hx0
  rw [hx0, norm_zero] at hx
  norm_num at hx

private lemma cbfInputSet_nonempty_of_nonneg_or_gradG_ne_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hor : 0 ≤ cbfDriftMargin f h α x ∨ gradG g h x ≠ 0) :
    (cbfInputSet f g h α x).Nonempty :=
  ⟨minNormHalfSpace (gradG g h x) (cbfDriftMargin f h α x),
    mem_cbfInputSet_iff.mpr (minNormHalfSpace_mem hor)⟩

private lemma contDiff_proj {n : ℕ} {k : WithTop ℕ∞} (i : Fin n) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma locallyLipschitzOn_univ_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) : LocallyLipschitzOn Set.univ f :=
  locallyLipschitzOn_univ.mpr hf.locallyLipschitz

end Helpers

/-! ### 1. Counterexample: Strong CBF with discontinuous min-norm controller -/

/-- On `EuclideanSpace ℝ (Fin 2)` with `f(x) = (1 - x₀ + x₁) e₀`, `g₀(x) = e₁`,
`h(x) = 1 - ‖x‖²`, `α = id`, and open domain `D = Set.univ`, `h` is a strong CBF with compact
unit-disk safe set `C`, yet the minimum-norm safe controller `u*` is discontinuous on `C`: at
`x̄ = (1, 0) ∈ C` we have `u*(x̄) = 0`, whereas along the interior safe curve
`γ(t) = (1 - t², t)` (`0 < t < 1 / 2`) we have `γ(t) → x̄` and `u*(γ(t)) → -e₀ ≠ 0`. -/
theorem counterexample_lem_strongImpliesBounded :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (1 - x 0 + x 1) • EuclideanSpace.single 0 (1 : ℝ)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ EuclideanSpace.single 1 (1 : ℝ)
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let xBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (1 - t ^ 2) • EuclideanSpace.single 0 (1 : ℝ) +
        t • EuclideanSpace.single 1 (1 : ℝ)
    let uLim : EuclideanSpace ℝ (Fin 1) := (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    IsCBFOn Set.univ f g h Set.univ id Set.univ ∧
      IsStrongCBF Set.univ f g h ∧
      IsCompact (cbfSafeSet Set.univ h) ∧
      xBar ∈ cbfSafeSet Set.univ h ∧
      minNormSafeController f g h id xBar = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) (1 / 2), γ t ∈ cbfSafeSet Set.univ h) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 xBar) ∧
      Tendsto (fun t ↦ minNormSafeController f g h id (γ t)) (𝓝[>] 0) (𝓝 uLim) ∧
      uLim ≠ 0 ∧
      ¬ ContinuousOn (minNormSafeController f g h id) (cbfSafeSet Set.univ h) := by
  intro f g h xBar γ uLim
  have hf_cd : ContDiff ℝ 1 f :=
    ((contDiff_const.sub (contDiff_proj 0)).add (contDiff_proj 1)).smul contDiff_const
  have hgradG_eval : ∀ x : EuclideanSpace ℝ (Fin 2), gradG g h x 0 = -2 * x 1 := fun x ↦ by
    rw [gradG_apply, gradient_unitDiskCBF]
    simp [g, EuclideanSpace.inner_single_right]
  have hmargin_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      cbfDriftMargin f h id x = (1 - x 0) ^ 2 - 2 * x 0 * x 1 - (x 1) ^ 2 := fun x ↦ by
    rw [cbfDriftMargin_apply, gradient_unitDiskCBF, real_inner_smul_left]
    simp only [f, h, id_eq, real_inner_smul_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, norm_sq_fin2]
    ring
  have hcbf : IsCBFOn Set.univ f g h Set.univ id Set.univ := by
    refine isCBFOn_iff.mpr ⟨isOpen_univ, locallyLipschitzOn_univ_of_contDiff hf_cd,
      fun _ ↦ locallyLipschitzOn_univ_of_contDiff contDiff_const,
      contDiff_unitDiskCBF.contDiffOn, isExtendedClassKOn_id (by simp),
      subset_univ _, Subset.rfl, fun _ _ ↦ trivial,
      fun x hx ↦ gradient_ne_zero_on_frontier_unitDiskCBF hx, fun x _ ↦ ?_⟩
    refine cbfInputSet_nonempty_of_nonneg_or_gradG_ne_zero ?_
    by_cases hx1 : x 1 = 0
    · left
      rw [hmargin_eval, hx1]
      nlinarith [sq_nonneg (1 - x 0)]
    · right
      intro hzero
      have h0 : gradG g h x 0 = 0 := by rw [hzero]; simp
      rw [hgradG_eval] at h0
      exact hx1 (by linarith)
  have hstrong : IsStrongCBF Set.univ f g h :=
    isStrongCBF_iff.mpr ⟨Set.univ, id, Set.univ, isOpen_univ, hcbf⟩
  have hcomp : IsCompact (cbfSafeSet Set.univ h) := isCompact_cbfSafeSet_unitDiskCBF
  have hxBar_mem : xBar ∈ cbfSafeSet Set.univ h := by
    rw [mem_cbfSafeSet_iff]
    simp [h, xBar]
  have hu_xBar : minNormSafeController f g h id xBar = 0 := by
    refine minNormSafeController_of_nonneg ?_
    rw [hmargin_eval]
    simp [xBar]
  have hγ_coord0 : ∀ t : ℝ, γ t 0 = 1 - t ^ 2 := fun t ↦ by simp [γ]
  have hγ_coord1 : ∀ t : ℝ, γ t 1 = t := fun t ↦ by simp [γ]
  have hγ_mem : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), γ t ∈ cbfSafeSet Set.univ h := fun t ht ↦ by
    rw [mem_cbfSafeSet_iff]
    refine ⟨trivial, ?_⟩
    dsimp only [h]
    rw [norm_sq_fin2, hγ_coord0, hγ_coord1]
    have hfac : 1 - ((1 - t ^ 2) ^ 2 + t ^ 2) = t ^ 2 * (1 - t ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg t) (by nlinarith [ht.1, ht.2])
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 xBar) := by
    have hcont : Continuous γ :=
      ((continuous_const.sub (continuous_pow 2)).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : γ 0 = xBar := by simp [γ, xBar]
    exact (h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hu_γ_eq : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      minNormSafeController f g h id (γ t) =
        ((-2 - t + 2 * t ^ 2 + t ^ 3) / 2) • EuclideanSpace.single 0 (1 : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < 1 / 2 := ht.2
    have hN : cbfDriftMargin f h id (γ t) = t * (-2 - t + 2 * t ^ 2 + t ^ 3) := by
      rw [hmargin_eval, hγ_coord0, hγ_coord1]
      ring
    have hN_neg : cbfDriftMargin f h id (γ t) < 0 := by
      rw [hN]
      have hpoly : -2 - t + 2 * t ^ 2 + t ^ 3 < 0 := by
        nlinarith [sq_nonneg t]
      exact mul_neg_of_pos_of_neg ht_pos hpoly
    have hgG : gradG g h (γ t) = (-2 * t) • EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      rw [Subsingleton.elim i 0, hgradG_eval, hγ_coord1]
      simp
    have hgG_sq : ‖gradG g h (γ t)‖ ^ 2 = 4 * t ^ 2 := by
      rw [norm_sq_fin1, hgradG_eval, hγ_coord1]
      ring
    rw [minNormSafeController_of_neg hN_neg, hN, hgG_sq, hgG, smul_smul]
    congr 1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    field_simp [ht_ne]
    ring
  have hu_tend : Tendsto (fun t ↦ minNormSafeController f g h id (γ t)) (𝓝[>] 0) (𝓝 uLim) := by
    have hscalar : Tendsto (fun t : ℝ ↦ (-2 - t + 2 * t ^ 2 + t ^ 3) / 2) (𝓝 0) (𝓝 (-1)) := by
      have hc : Continuous (fun t : ℝ ↦ (-2 - t + 2 * t ^ 2 + t ^ 3) / 2) := by continuity
      simpa using hc.tendsto 0
    have hsmul : Tendsto
        (fun t : ℝ ↦
          ((-2 - t + 2 * t ^ 2 + t ^ 3) / 2) •
            (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
        (𝓝[>] 0) (𝓝 uLim) :=
      (hscalar.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds
    refine hsmul.congr' ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    exact eventually_nhdsWithin_of_forall fun t ht ↦ (hu_γ_eq t ht).symm
  have hne_lim : uLim ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [uLim] at hval
  have hnot_cont : ¬ ContinuousOn (minNormSafeController f g h id) (cbfSafeSet Set.univ h) := by
    intro hcont
    have hγ_within : Tendsto γ (𝓝[>] 0) (𝓝[cbfSafeSet Set.univ h] xBar) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_tend ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
      exact eventually_nhdsWithin_of_forall hγ_mem
    have hlim0 : Tendsto (fun t ↦ minNormSafeController f g h id (γ t)) (𝓝[>] 0) (𝓝 0) := by
      rw [← hu_xBar]
      exact (hcont xBar hxBar_mem).tendsto.comp hγ_within
    exact hne_lim (tendsto_nhds_unique hu_tend hlim0)
  exact ⟨hcbf, hstrong, hcomp, hxBar_mem, hu_xBar, hγ_mem, hγ_tend, hu_tend, hne_lim, hnot_cont⟩

/-! ### 2. Counterexample: Nonvanishing boundary control gain with interior blow-up -/

/-- On `EuclideanSpace ℝ (Fin 1)` with `f(x) = (3 / 4) e₀`, `g₀(x) = (x₀ - 1 / 2)² e₀`,
`h(x) = 1 - x₀²`, `α = id`, and `D = Set.univ`, all smoothness and strong CBF hypotheses hold on
the compact safe set `C = [-1, 1]` and `gradG g h x ≠ 0` at every boundary point `x ∈ ∂C`
(so `cbfDiscontSet Set.univ f g h = ∅`), yet `minNormSafeController f g h id` is unbounded (and
hence neither continuous nor locally Lipschitz) on `C` as `x₀ → (1 / 2)⁺`. -/
theorem counterexample_lem_LghNeq0_and_cor_boundedness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ (x 0 - 1 / 2) ^ 2 • EuclideanSpace.single 0 (1 : ℝ)
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
    IsCBFOn Set.univ f g h Set.univ id Set.univ ∧
      IsStrongCBF Set.univ f g h ∧
      IsCompact (cbfSafeSet Set.univ h) ∧
      ContDiffOn ℝ 2 h Set.univ ∧
      Differentiable ℝ f ∧
      (∀ i, Differentiable ℝ (g i)) ∧
      DifferentiableAt ℝ (id : ℝ → ℝ) 0 ∧
      (∀ x ∈ frontier (cbfSafeSet Set.univ h), gradG g h x ≠ 0) ∧
      cbfDiscontSet Set.univ f g h = ∅ ∧
      ¬ IsBounded (minNormSafeController f g h id '' cbfSafeSet Set.univ h) ∧
      ¬ ContinuousOn (minNormSafeController f g h id) (cbfSafeSet Set.univ h) ∧
      ¬ LocallyLipschitzOn (cbfSafeSet Set.univ h) (minNormSafeController f g h id) := by
  intro f g h
  have hh_eq : h = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖x‖ ^ 2 := by
    ext x
    simp [h, norm_sq_fin1]
  have hg_cd : ∀ i : Fin 1, ContDiff ℝ 1 (g i) := fun _ ↦
    (((contDiff_proj 0).sub contDiff_const).pow 2).smul contDiff_const
  have hgradG_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradG g h x 0 = -2 * x 0 * (x 0 - 1 / 2) ^ 2 := fun x ↦ by
    rw [gradG_apply, hh_eq, gradient_unitDiskCBF, real_inner_smul_left]
    simp only [g, real_inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    ring
  have hmargin_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      cbfDriftMargin f h id x = -(x 0 - 1 / 2) * (x 0 + 2) := fun x ↦ by
    rw [cbfDriftMargin_apply, hh_eq, gradient_unitDiskCBF, real_inner_smul_left]
    simp only [f, id_eq, real_inner_smul_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, norm_sq_fin1]
    ring
  have hcbf : IsCBFOn Set.univ f g h Set.univ id Set.univ := by
    refine isCBFOn_iff.mpr ⟨isOpen_univ, locallyLipschitzOn_univ_of_contDiff contDiff_const,
      fun i ↦ locallyLipschitzOn_univ_of_contDiff (hg_cd i),
      hh_eq ▸ contDiff_unitDiskCBF.contDiffOn, isExtendedClassKOn_id (by simp),
      subset_univ _, Subset.rfl, fun _ _ ↦ trivial,
      fun x hx ↦ by
        rw [hh_eq] at hx ⊢
        exact gradient_ne_zero_on_frontier_unitDiskCBF hx,
      fun x _ ↦ ?_⟩
    refine cbfInputSet_nonempty_of_nonneg_or_gradG_ne_zero ?_
    by_cases hprod : x 0 = 0 ∨ x 0 = 1 / 2
    · left
      rw [hmargin_eval]
      rcases hprod with hx0 | hx0 <;> rw [hx0] <;> norm_num
    · right
      push Not at hprod
      intro hzero
      have h0 : gradG g h x 0 = 0 := by rw [hzero]; simp
      rw [hgradG_eval] at h0
      have h1 : -2 * x 0 ≠ 0 := mul_ne_zero (by norm_num) hprod.1
      have h2 : (x 0 - 1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hprod.2)
      exact mul_ne_zero h1 h2 h0
  have hstrong : IsStrongCBF Set.univ f g h :=
    isStrongCBF_iff.mpr ⟨Set.univ, id, Set.univ, isOpen_univ, hcbf⟩
  have hcomp : IsCompact (cbfSafeSet Set.univ h) := hh_eq ▸ isCompact_cbfSafeSet_unitDiskCBF
  have hh_c2 : ContDiffOn ℝ 2 h Set.univ := hh_eq ▸ contDiff_unitDiskCBF.contDiffOn
  have hf_diff : Differentiable ℝ f := differentiable_const _
  have hg_diff : ∀ i : Fin 1, Differentiable ℝ (g i) :=
    fun i ↦ (hg_cd i).differentiable one_ne_zero
  have hgradG_fr : ∀ x ∈ frontier (cbfSafeSet Set.univ h), gradG g h x ≠ 0 := by
    intro x hx hzero
    rw [hh_eq, frontier_cbfSafeSet_unitDiskCBF, mem_sphere_zero_iff_norm] at hx
    have hx_sq : (x 0) ^ 2 = 1 := by
      rw [← norm_sq_fin1, hx, one_pow]
    have h0 : gradG g h x 0 = 0 := by rw [hzero]; simp
    rw [hgradG_eval] at h0
    rcases sq_eq_one_iff.mp hx_sq with hx1 | hx1 <;> rw [hx1] at h0 <;> norm_num at h0
  have hZ_empty : cbfDiscontSet Set.univ f g h = ∅ := by
    ext x
    simp only [mem_cbfDiscontSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hxfr, _, hg0⟩
    exact hgradG_fr x hxfr hg0
  have hnot_bdd :
      ¬ IsBounded (minNormSafeController f g h id '' cbfSafeSet Set.univ h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    rintro ⟨M, hM⟩
    let B : ℝ := max M 1 + 1
    have hB_pos : 0 < B := by positivity
    let ε : ℝ := min (1 / 2) (1 / B)
    have hε_pos : 0 < ε := lt_min (by norm_num) (one_div_pos.mpr hB_pos)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_inv : ε ≤ 1 / B := min_le_right _ _
    let x : EuclideanSpace ℝ (Fin 1) := (1 / 2 + ε) • EuclideanSpace.single 0 (1 : ℝ)
    have hx0 : x 0 = 1 / 2 + ε := by simp [x]
    have hxC : x ∈ cbfSafeSet Set.univ h := by
      rw [mem_cbfSafeSet_iff]
      refine ⟨trivial, ?_⟩
      dsimp only [h]
      rw [hx0]
      nlinarith [hε_pos, hε_le_half]
    have hN : cbfDriftMargin f h id x = -ε * (5 / 2 + ε) := by
      rw [hmargin_eval, hx0]
      ring
    have hN_neg : cbfDriftMargin f h id x < 0 := by
      rw [hN]
      nlinarith [hε_pos]
    have hgG_norm : ‖gradG g h x‖ = (1 + 2 * ε) * ε ^ 2 := by
      have hsq : ‖gradG g h x‖ ^ 2 = ((1 + 2 * ε) * ε ^ 2) ^ 2 := by
        rw [norm_sq_fin1, hgradG_eval, hx0]
        ring
      have hnn : 0 ≤ (1 + 2 * ε) * ε ^ 2 := by positivity
      nlinarith [norm_nonneg (gradG g h x)]
    have hu_norm : ‖minNormSafeController f g h id x‖ =
        (5 / 2 + ε) / ((1 + 2 * ε) * ε) := by
      have hmem_neg : x ∈ nonzeroControlSet f h id Set.univ :=
        mem_nonzeroControlSet_iff.mpr ⟨trivial, hN_neg⟩
      rw [norm_minNormSafeController_of_neg hcbf hmem_neg, hN, hgG_norm]
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have h12_ne : 1 + 2 * ε ≠ 0 := by positivity
      field_simp [hε_ne, h12_ne]
    have hu_le_M : ‖minNormSafeController f g h id x‖ ≤ M := by
      have hmem_ball := hM ⟨x, hxC, rfl⟩
      rwa [mem_closedBall_zero_iff] at hmem_ball
    have hden_pos : 0 < (1 + 2 * ε) * ε := by positivity
    have hgt_B : B < ‖minNormSafeController f g h id x‖ := by
      rw [hu_norm, lt_div_iff₀ hden_pos]
      have hBε : B * ε ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hε_le_inv hB_pos.le
        rwa [mul_one_div_cancel hB_pos.ne'] at this
      have hmul_le : B * ((1 + 2 * ε) * ε) ≤ 2 := by
        have h1 : 1 + 2 * ε ≤ 2 := by linarith
        have h2 : B * ((1 + 2 * ε) * ε) = (1 + 2 * ε) * (B * ε) := by ring
        rw [h2]
        nlinarith [hB_pos, hε_pos]
      linarith
    have hM_lt_B : M < B := by
      dsimp only [B]
      linarith [le_max_left M 1]
    linarith
  have hnot_cont : ¬ ContinuousOn (minNormSafeController f g h id) (cbfSafeSet Set.univ h) :=
    fun hcont ↦ hnot_bdd (hcomp.image_of_continuousOn hcont).isBounded
  have hnot_lip : ¬ LocallyLipschitzOn (cbfSafeSet Set.univ h) (minNormSafeController f g h id) :=
    fun hlip ↦ hnot_cont hlip.continuousOn
  exact ⟨hcbf, hstrong, hcomp, hh_c2, hf_diff, hg_diff, differentiableAt_id, hgradG_fr,
    hZ_empty, hnot_bdd, hnot_cont, hnot_lip⟩

/-! ### 3. Counterexample: Interior tangential zero of a valid CBF -/

/-- On `EuclideanSpace ℝ (Fin 1)` with `f = 0`, `g₀(x) = e₀`, and `h(x) = x₀² (1 - x₀²)`, `h` is a
strong CBF with compact safe set `C = [-1, 1]` and nonvanishing gradient on `∂C = {-1, 1}`, yet
`0 ∈ interior C` (so `0 ∉ ∂C`) satisfies `h(0) = 0` and `∇h(0) = 0`, placing
`0 ∈ cbfDiscontSetAlpha Set.univ f g h α` for every `α` with `α 0 = 0` (and hence for every
extended class-$\kappa$ function `α`). -/
theorem counterexample_lem_ZinBoundary :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2 * (1 - (x 0) ^ 2)
    IsCBFOn Set.univ f g h Set.univ id Set.univ ∧
      IsStrongCBF Set.univ f g h ∧
      IsCompact (cbfSafeSet Set.univ h) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (cbfSafeSet Set.univ h) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ frontier (cbfSafeSet Set.univ h) ∧
      (∀ α : ℝ → ℝ, α 0 = 0 →
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ cbfDiscontSetAlpha Set.univ f g h α) ∧
      (∀ (s : Set ℝ) (α : ℝ → ℝ), IsExtendedClassKOn s α →
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ cbfDiscontSetAlpha Set.univ f g h α ∧
          ¬ cbfDiscontSetAlpha Set.univ f g h α ⊆ frontier (cbfSafeSet Set.univ h)) := by
  intro f g h
  have hC_eq : cbfSafeSet Set.univ h = Metric.closedBall 0 1 := by
    ext x
    rw [mem_cbfSafeSet_iff, mem_closedBall_zero_iff]
    simp only [mem_univ, true_and, h]
    have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 := norm_sq_fin1 x
    constructor
    · intro hge
      by_contra hgt
      push Not at hgt
      have hsq_gt : 1 < (x 0) ^ 2 := by nlinarith [norm_nonneg x]
      have hprod_neg : (x 0) ^ 2 * (1 - (x 0) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · intro hle
      have hsq_le : (x 0) ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      exact mul_nonneg (sq_nonneg _) (by linarith)
  have hh_cd : ContDiff ℝ 1 h :=
    ((contDiff_proj 0).pow 2).mul (contDiff_const.sub ((contDiff_proj 0).pow 2))
  have hh_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient h x = (2 * x 0 * (1 - 2 * (x 0) ^ 2)) • EuclideanSpace.single 0 (1 : ℝ) := by
    intro x
    have hprod := (hasFDerivAt_norm_sq_eucl x).mul (hasFDerivAt_unitDiskCBF x)
    have hfn : ((fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) *
        fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖z‖ ^ 2) = h := by
      ext z
      simp [h, norm_sq_fin1]
    rw [hfn] at hprod
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
        ((2 * x 0 * (1 - 2 * (x 0) ^ 2)) • EuclideanSpace.single 0 (1 : ℝ)) =
        ‖x‖ ^ 2 • (-2 : ℝ) • innerSL ℝ x + (1 - ‖x‖ ^ 2) • (2 : ℝ) • innerSL ℝ x := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, add_apply,
        FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, norm_sq_fin1]
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      ring
    have hgrad : HasGradientAt h
        ((2 * x 0 * (1 - 2 * (x 0) ^ 2)) • EuclideanSpace.single 0 (1 : ℝ)) x := by
      rw [hasGradientAt_iff_hasFDerivAt, hdual]
      exact hprod
    exact hgrad.gradient
  have hgradG_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradG g h x 0 = 2 * x 0 * (1 - 2 * (x 0) ^ 2) := fun x ↦ by
    rw [gradG_apply, hh_grad]
    simp [g, EuclideanSpace.inner_single_right]
  have hcbf : IsCBFOn Set.univ f g h Set.univ id Set.univ := by
    refine isCBFOn_iff.mpr ⟨isOpen_univ, locallyLipschitzOn_univ_of_contDiff contDiff_const,
      fun _ ↦ locallyLipschitzOn_univ_of_contDiff contDiff_const,
      hh_cd.contDiffOn, isExtendedClassKOn_id (by simp),
      subset_univ _, Subset.rfl, fun _ _ ↦ trivial, ?_, ?_⟩
    · intro x hx hzero
      rw [hC_eq, frontier_closedBall' 0 1, mem_sphere_zero_iff_norm] at hx
      have hx_sq : (x 0) ^ 2 = 1 := by rw [← norm_sq_fin1, hx, one_pow]
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
      rw [hh_grad] at h0
      simp only [PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply, ite_true,
        smul_eq_mul, mul_one, hx_sq] at h0
      rcases sq_eq_one_iff.mp hx_sq with hx1 | hx1 <;> rw [hx1] at h0 <;> norm_num at h0
    · intro x _
      refine cbfInputSet_nonempty_of_nonneg_or_gradG_ne_zero ?_
      by_cases hcrit : x 0 = 0 ∨ 1 - 2 * (x 0) ^ 2 = 0
      · left
        rw [cbfDriftMargin_apply]
        simp only [f, h, id_eq, inner_zero_right, zero_add]
        rcases hcrit with hx0 | hx2
        · simp [hx0]
        · have hsq : (x 0) ^ 2 = 1 / 2 := by linarith
          rw [hsq]
          norm_num
      · right
        push Not at hcrit
        intro hzero
        have h0 : gradG g h x 0 = 0 := by rw [hzero]; simp
        rw [hgradG_eval] at h0
        have h1 : 2 * x 0 ≠ 0 := mul_ne_zero (by norm_num) hcrit.1
        exact mul_ne_zero h1 hcrit.2 h0
  have hstrong : IsStrongCBF Set.univ f g h :=
    isStrongCBF_iff.mpr ⟨Set.univ, id, Set.univ, isOpen_univ, hcbf⟩
  have hcomp : IsCompact (cbfSafeSet Set.univ h) := by
    rw [hC_eq]
    exact isCompact_closedBall 0 1
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (cbfSafeSet Set.univ h) := by
    rw [hC_eq, interior_closedBall' 0 1]
    exact mem_ball_self zero_lt_one
  have h0_not_fr : (0 : EuclideanSpace ℝ (Fin 1)) ∉ frontier (cbfSafeSet Set.univ h) :=
    fun hfr ↦ hfr.2 h0_int
  have h0_Zalpha : ∀ α : ℝ → ℝ, α 0 = 0 →
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ cbfDiscontSetAlpha Set.univ f g h α := by
    intro α hα0
    rw [mem_cbfDiscontSetAlpha_iff]
    refine ⟨interior_subset h0_int, ?_, ?_⟩
    · rw [cbfDriftMargin_apply]
      have hh0 : h 0 = 0 := by simp [h]
      simp [f, hh0, hα0]
    · rw [gradG_eq_zero_iff]
      intro i
      rw [Subsingleton.elim i 0]
      have h0 : gradG g h 0 0 = 0 := by rw [hgradG_eval]; simp
      rwa [gradG_apply] at h0
  refine ⟨hcbf, hstrong, hcomp, h0_int, h0_not_fr, h0_Zalpha, fun s α hα ↦ ?_⟩
  have hmem := h0_Zalpha α hα.map_zero
  exact ⟨hmem, fun hsub ↦ h0_not_fr (hsub hmem)⟩

/-! ### 4. Counterexample: Infeasible tangential ray for `c₁ = 0` in the linear test -/

/-- On `EuclideanSpace ℝ (Fin 2)` with `f(x) = x₁ e₀`, `g₀(x) = (1 - x₀)² e₁`, `h(x) = 1 - ‖x‖²`,
`α = id`, and `D = cbfSafeSet Set.univ h`, all smoothness and CBF hypotheses hold on the compact
unit disk `C`, `x̄ = (1, 0) ∈ cbfDiscontSet Set.univ f g h`, and `v = (0, 1)` solves the linearized
test with `c₁ = ⟪gradient h x̄, v⟫ = 0`, `c₂ = fderiv ℝ (cbfDriftMargin f h id) x̄ v = -2 < 0`,
and `fderiv ℝ (fun y ↦ gradG g h y 0) x̄ v = 0`, yet for every `t > 0` the straight ray point
`x̄ + t • v = (1, t)` lies outside `C` and has empty admissible control set `K_cbf(x̄ + t • v) = ∅`.
-/
theorem counterexample_thm_mimoBoundedness_ray_c1_zero :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (x 1) • EuclideanSpace.single 0 (1 : ℝ)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ (1 - x 0) ^ 2 • EuclideanSpace.single 1 (1 : ℝ)
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let xBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    IsCBFOn Set.univ f g h Set.univ id (cbfSafeSet Set.univ h) ∧
      IsCompact (cbfSafeSet Set.univ h) ∧
      ContDiffOn ℝ 2 h Set.univ ∧
      Differentiable ℝ f ∧
      (∀ i, Differentiable ℝ (g i)) ∧
      DifferentiableAt ℝ (id : ℝ → ℝ) 0 ∧
      xBar ∈ cbfDiscontSet Set.univ f g h ∧
      ⟪gradient h xBar, v⟫_ℝ = 0 ∧
      fderiv ℝ (cbfDriftMargin f h id) xBar v = -2 ∧
      fderiv ℝ (fun y ↦ gradG g h y 0) xBar v = 0 ∧
      (∀ t : ℝ, 0 < t →
        xBar + t • v ∉ cbfSafeSet Set.univ h ∧
          cbfInputSet f g h id (xBar + t • v) = ∅) := by
  intro f g h xBar v
  have hf_cd : ContDiff ℝ 1 f := (contDiff_proj 1).smul contDiff_const
  have hg_cd : ∀ i : Fin 1, ContDiff ℝ 1 (g i) := fun _ ↦
    (((contDiff_const.sub (contDiff_proj 0)).pow 2)).smul contDiff_const
  have hgradG_eval : ∀ y : EuclideanSpace ℝ (Fin 2),
      gradG g h y 0 = -2 * y 1 * (1 - y 0) ^ 2 := fun y ↦ by
    rw [gradG_apply, gradient_unitDiskCBF, real_inner_smul_left]
    simp only [g, real_inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    ring
  have hmargin_eval : ∀ y : EuclideanSpace ℝ (Fin 2),
      cbfDriftMargin f h id y = 1 - (y 0 + y 1) ^ 2 := fun y ↦ by
    rw [cbfDriftMargin_apply, gradient_unitDiskCBF, real_inner_smul_left]
    simp only [f, h, id_eq, real_inner_smul_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, norm_sq_fin2]
    ring
  have hcbf : IsCBFOn Set.univ f g h Set.univ id (cbfSafeSet Set.univ h) := by
    refine isCBFOn_iff.mpr ⟨isOpen_univ, locallyLipschitzOn_univ_of_contDiff hf_cd,
      fun i ↦ locallyLipschitzOn_univ_of_contDiff (hg_cd i),
      contDiff_unitDiskCBF.contDiffOn, isExtendedClassKOn_id (by simp),
      Subset.rfl, subset_univ _, fun _ _ ↦ trivial,
      fun x hx ↦ gradient_ne_zero_on_frontier_unitDiskCBF hx, fun x hxC ↦ ?_⟩
    rw [mem_cbfSafeSet_iff] at hxC
    have hx_norm : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - ‖x‖ ^ 2 := hxC.2
      rw [norm_sq_fin2] at h0
      linarith
    refine cbfInputSet_nonempty_of_nonneg_or_gradG_ne_zero ?_
    by_cases hzero_case : x 1 = 0 ∨ x 0 = 1
    · left
      rw [hmargin_eval]
      rcases hzero_case with hx1 | hx0
      · rw [hx1, add_zero]
        nlinarith [sq_nonneg (x 1)]
      · have hx1_zero : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
        rw [hx0, hx1_zero]
        norm_num
    · right
      push Not at hzero_case
      intro hg0
      have h0 : gradG g h x 0 = 0 := by rw [hg0]; simp
      rw [hgradG_eval] at h0
      have h1 : -2 * x 1 ≠ 0 := mul_ne_zero (by norm_num) hzero_case.1
      have h2 : (1 - x 0) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hzero_case.2.symm)
      exact mul_ne_zero h1 h2 h0
  have hxBar_Z : xBar ∈ cbfDiscontSet Set.univ f g h := by
    rw [mem_cbfDiscontSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [frontier_cbfSafeSet_unitDiskCBF, mem_sphere_zero_iff_norm]
      simp [xBar]
    · rw [gradient_unitDiskCBF]
      simp [f, xBar]
    · rw [gradG_eq_zero_iff]
      intro i
      rw [Subsingleton.elim i 0]
      have h0 : gradG g h xBar 0 = 0 := by rw [hgradG_eval]; simp [xBar]
      rwa [gradG_apply] at h0
  have hc1 : ⟪gradient h xBar, v⟫_ℝ = 0 := by
    rw [gradient_unitDiskCBF]
    simp [xBar, v, EuclideanSpace.inner_single_right]
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hc2 : fderiv ℝ (cbfDriftMargin f h id) xBar v = -2 := by
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1) (L0 + L1) xBar :=
      L0.hasFDerivAt.add L1.hasFDerivAt
    have hsq := hsum.mul hsum
    have hsub := (hasFDerivAt_const (1 : ℝ) xBar).sub hsq
    have hfn : ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) -
        ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1) *
          fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1)) = cbfDriftMargin f h id := by
      ext y
      rw [hmargin_eval]
      simp [sq]
    rw [hfn] at hsub
    rw [hsub.fderiv]
    simp only [Fin.isValue, PiLp.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true,
      PiLp.single_eq_of_ne, add_zero, smul_add, one_smul, zero_sub, neg_add_rev, add_apply,
      neg_apply, PiLp.proj_apply, zero_ne_one, neg_zero, xBar, L0, L1, v]
    ring
  have hc3 : fderiv ℝ (fun y ↦ gradG g h y 0) xBar v = 0 := by
    have hφ := (hasFDerivAt_const (-2 : ℝ) xBar).mul L1.hasFDerivAt
    have hsub0 := (hasFDerivAt_const (1 : ℝ) xBar).sub L0.hasFDerivAt
    have hψ := hsub0.mul hsub0
    have hmul := hφ.mul hψ
    have hfn : (((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ)) * L1) *
        (((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) - L0) *
          ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) - L0))) =
        fun y ↦ gradG g h y 0 := by
      ext y
      rw [hgradG_eval]
      simp [L0, L1, sq]
    rw [hfn] at hmul
    rw [hmul.fderiv]
    simp [L0, L1, xBar, v]
  have hray : ∀ t : ℝ, 0 < t →
      xBar + t • v ∉ cbfSafeSet Set.univ h ∧
        cbfInputSet f g h id (xBar + t • v) = ∅ := by
    intro t ht
    have hy0 : (xBar + t • v) 0 = 1 := by simp [xBar, v]
    have hy1 : (xBar + t • v) 1 = t := by simp [xBar, v]
    constructor
    · rw [mem_cbfSafeSet_iff]
      rintro ⟨_, hge⟩
      dsimp only [h] at hge
      rw [norm_sq_fin2, hy0, hy1] at hge
      nlinarith [sq_pos_of_pos ht]
    · ext u
      simp only [mem_cbfInputSet_iff, mem_empty_iff_false, iff_false]
      have hg0 : gradG g h (xBar + t • v) = 0 := by
        rw [gradG_eq_zero_iff]
        intro i
        rw [Subsingleton.elim i 0]
        have h0 : gradG g h (xBar + t • v) 0 = 0 := by
          rw [hgradG_eval, hy0]
          ring
        rwa [gradG_apply] at h0
      rw [hg0, inner_zero_left, add_zero, hmargin_eval, hy0, hy1]
      nlinarith [ht, sq_pos_of_pos ht]
  exact ⟨hcbf, isCompact_cbfSafeSet_unitDiskCBF, contDiff_unitDiskCBF.contDiffOn,
    hf_cd.differentiable one_ne_zero, fun i ↦ (hg_cd i).differentiable one_ne_zero,
    differentiableAt_id, hxBar_Z, hc1, hc2, hc3, hray⟩

/-! ### 5. Counterexample: Generalized L'Hôpital without `f(t) → 0` -/

/-- On `(0, 1)`, the `C¹` functions `f(t) = 1` and `g(t) = t` have derivatives `f'(t) = 0` and
`g'(t) = 1`, satisfy `g(t) ≠ 0` and `g'(t) ≠ 0` on `(0, 1)` as well as `g(t) → 0` as `t → 0⁺`, yet
`limsup (f / g) = ⊤` while `limsup (f' / g') = 0`, violating `limsup (f / g) ≤ limsup (f' / g')`
when the hypothesis `f(t) → 0` is omitted. -/
theorem counterexample_lem_genLhopital :
    let f : ℝ → ℝ := fun _ ↦ 1
    let f' : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun t ↦ t
    let g' : ℝ → ℝ := fun _ ↦ 1
    ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 g (Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, g t ≠ 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, g' t ≠ 0) ∧
      Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] 0) = ⊤ ∧
      Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] 0) = 0 ∧
      ¬ (Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] 0) ≤
          Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] 0)) := by
  intro f f' g g'
  obtain ⟨hff', hgg', hg'_ne, hga, htop, hzero⟩ :=
    lhopital_zero_right_sharpness_drop_numerator_tendsto
  refine ⟨contDiffOn_const, contDiffOn_id, hff', hgg', fun t ht ↦ ht.1.ne', hg'_ne, hga, htop,
    hzero, ?_⟩
  rw [htop, hzero]
  exact not_le.mpr (EReal.coe_lt_top 0)

end Papers.arxiv_2306_07398

end
