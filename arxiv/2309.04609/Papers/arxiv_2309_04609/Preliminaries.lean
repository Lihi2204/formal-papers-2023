/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Migorski, JC. Yao, SD. Zeng, "A class of
   elliptic quasi-variational-hemivariational inequalities with applications", arXiv:2309.04609,
   https://arxiv.org/abs/2309.04609, DOI: https://doi.org/10.1016/j.cam.2022.114871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Analysis.Variational.PseudomonotoneInequality
public import TauCeti.Analysis.Normed.Operator.Compact.Basic

import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Preliminaries, Compact Operator Weak-to-Strong Continuity, and First-Kind VIs

Paper-level preliminary lemmas and Section 2–3 results for *A Class of Elliptic
Quasi--Variational--Hemivariational Inequalities with Applications*
(`main.tex`, `arXiv:2309.04609v1`):

1. **Quadratic bounds and radial retraction**: elementary quadratic inequality, positive-leading
quadratic root bound, and norm-continuity of the
   radial retraction `radialRetract R`.
2. **Compact operators and Clarke subgradients**: weak-to-strong sequential continuity of compact
   operators and their dual precomposition adjoints, weak-star compactness of
   `TauCeti.clarkeSubdiff`, and norm-to-weak sequential closedness of `TauCeti.clarkeSubdiff`.
3. **Section 3 variational inequality results**: coercivity of strongly monotone operators, unique
   solvability, Minty equivalence, and Mosco perturbation
   strong convergence.

## Main declarations

* `Papers.arxiv_2309_04609.elementary_quadratic_sq_le`,
  `Papers.arxiv_2309_04609.quadratic_bound_le_of_pos`,
  `Papers.arxiv_2309_04609.radialRetract`,
  `Papers.arxiv_2309_04609.norm_radialRetract_le`,
  `Papers.arxiv_2309_04609.continuous_radialRetract`.
* `Papers.arxiv_2309_04609.tendsto_of_isCompactOperator_of_tendsto_toWeakSpace`,
  `Papers.arxiv_2309_04609.tendsto_precomp_of_isCompactOperator_of_tendsto_toWeakSpace`,
  `Papers.arxiv_2309_04609.isCompact_toWeakDual_clarkeSubdiff`,
  `Papers.arxiv_2309_04609.mem_clarkeSubdiff_of_tendsto_norm_of_tendsto_toWeakSpace`.
* `Papers.arxiv_2309_04609.isCoerciveDualOp_of_isStronglyMonotoneDualOp`,
  `Papers.arxiv_2309_04609.existsUnique_firstKindVISol`,
  `Papers.arxiv_2309_04609.firstKindVISol_iff_minty`,
  `Papers.arxiv_2309_04609.existsUnique_and_tendsto_firstKindVISol`.

## Source correspondence

* `main.tex` (`arXiv:2309.04609v1`), Section 2 (`\label{DefMosco}`, lines 265–405) and Section 3
  (`\label{Lemma1}`, lines 409–766).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_04609

/-! ### Quadratic bounds and radial retraction -/

section QuadraticAndRetract

/-- Elementary quadratic inequality (`\label{elementary}`, line 622):
`x ^ 2 ≤ δ₁ * x + δ₂` implies `x ^ 2 ≤ δ₁ ^ 2 + 2 * δ₂`. -/
theorem elementary_quadratic_sq_le {δ₁ δ₂ x : ℝ} (h : x ^ 2 ≤ δ₁ * x + δ₂) :
    x ^ 2 ≤ δ₁ ^ 2 + 2 * δ₂ := by
  nlinarith [sq_nonneg (x - δ₁)]

/-- If `0 < a`, `0 ≤ x`, and `a * x ^ 2 ≤ b * x + c`, then `x ≤ max 1 ((max b 0 + max c 0) / a)`. -/
theorem quadratic_bound_le_of_pos {a b c x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (h : a * x ^ 2 ≤ b * x + c) : x ≤ max 1 ((max b 0 + max c 0) / a) := by
  set δ₁ : ℝ := max b 0 / a
  set δ₂ : ℝ := max c 0 / a
  have hδ₁ : 0 ≤ δ₁ := div_nonneg (le_max_right b 0) ha.le
  have hδ₂ : 0 ≤ δ₂ := div_nonneg (le_max_right c 0) ha.le
  have hsq : x ^ 2 ≤ δ₁ * x + δ₂ := by
    have h1 : b * x + c ≤ max b 0 * x + max c 0 :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left b 0) hx) (le_max_left c 0)
    have hdiv : x ^ 2 ≤ (max b 0 * x + max c 0) / a :=
      (le_div_iff₀ ha).2 (mul_comm a (x ^ 2) ▸ h.trans h1)
    rwa [add_div, mul_div_right_comm] at hdiv
  rcases le_or_gt x 1 with hx1 | hx1
  · exact hx1.trans (le_max_left _ _)
  · have hmul : x * x ≤ (δ₁ + δ₂) * x := by nlinarith
    have hle : x ≤ δ₁ + δ₂ := le_of_mul_le_mul_right hmul (zero_lt_one.trans hx1)
    have hsum : δ₁ + δ₂ = (max b 0 + max c 0) / a := (add_div (max b 0) (max c 0) a).symm
    exact (hle.trans_eq hsum).trans (le_max_right _ _)

/-- Radial retraction `P_R : X → X` onto the closed ball of radius `R` around `0`. -/
def radialRetract {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (R : ℝ) (z : X) : X :=
  if ‖z‖ ≤ R then z else (R / ‖z‖) • z

theorem radialRetract_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ) (z : X) :
    radialRetract R z = if ‖z‖ ≤ R then z else (R / ‖z‖) • z := rfl

@[simp]
theorem radialRetract_of_norm_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} {z : X} (hz : ‖z‖ ≤ R) : radialRetract R z = z := by
  simp [radialRetract_def, hz]

theorem norm_radialRetract_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 ≤ R) (z : X) : ‖radialRetract R z‖ ≤ R := by
  rw [radialRetract_def]
  split_ifs with hz
  · exact hz
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR (lt_of_not_ge hz)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']

theorem continuous_radialRetract {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 ≤ R) : Continuous (radialRetract R : X → X) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hzero : (radialRetract (0 : ℝ) : X → X) = fun _ ↦ 0 := by
      ext z; simp [radialRetract_def]
    rw [hzero]; exact continuous_const
  · have hfun : (radialRetract R : X → X) = fun z ↦ (R / max R ‖z‖) • z := by
      ext z; rw [radialRetract_def]
      split_ifs with hz
      · rw [max_eq_left hz, div_self hR_pos.ne', one_smul]
      · rw [max_eq_right (le_of_not_ge hz)]
    rw [hfun]
    have hden_ne : ∀ z : X, max R ‖z‖ ≠ 0 := fun z ↦ (hR_pos.trans_le (le_max_left R ‖z‖)).ne'
    exact (continuous_const.div (continuous_const.max continuous_norm) hden_ne).smul continuous_id

end QuadraticAndRetract

/-! ### Compact operators and Clarke subgradient sequential properties -/

section CompactAndClarke

/-- A compact linear operator maps weakly convergent sequences to norm-convergent sequences. -/
theorem tendsto_of_isCompactOperator_of_tendsto_toWeakSpace {V X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : V →L[ℝ] X} (hM : IsCompactOperator M) {u : ℕ → V} {u₀ : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V u₀))) :
    Tendsto (fun n ↦ M (u n)) atTop (𝓝 (M u₀)) := by
  have hubdd : IsBounded (range u) := hu.isBounded_range_of_toWeakSpace
  obtain ⟨K, hK_cpt, hK_sub⟩ := hM.image_subset_compact_of_bounded (f := M.toLinearMap) hubdd
  have hw_lim : Tendsto (fun n ↦ toWeakSpace ℝ X (M (u n))) atTop (𝓝 (toWeakSpace ℝ X (M u₀))) :=
    ((WeakSpace.map M).continuous.tendsto (toWeakSpace ℝ V u₀)).comp hu
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, _, ψ, hψ, hy⟩ := hK_cpt.tendsto_subseq fun k ↦
    hK_sub ⟨u (ns k), mem_range_self (ns k), rfl⟩
  have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (M (u (ns (ψ k))))) atTop
      (𝓝 (toWeakSpace ℝ X y)) :=
    ((toWeakSpaceCLM ℝ X).continuous.tendsto y).comp hy
  have hy_eq : toWeakSpace ℝ X y = toWeakSpace ℝ X (M u₀) :=
    tendsto_nhds_unique hy_weak (hw_lim.comp (hns.comp hψ.tendsto_atTop))
  exact ⟨ψ, (toWeakSpace ℝ X).injective hy_eq ▸ hy⟩

/-- The dual precomposition adjoint of a compact operator maps weakly convergent sequences in
`StrongDual ℝ X` to norm-convergent sequences in `StrongDual ℝ V`. -/
theorem tendsto_precomp_of_isCompactOperator_of_tendsto_toWeakSpace {V X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : V →L[ℝ] X} (hM : IsCompactOperator M)
    {w : ℕ → StrongDual ℝ X} {w₀ : StrongDual ℝ X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (w n)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) w₀))) :
    Tendsto (fun n ↦ M.precomp ℝ (w n)) atTop (𝓝 (M.precomp ℝ w₀)) :=
  tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hM.precomp hw

/-- For a locally Lipschitz functional `j : X → ℝ`, `TauCeti.clarkeSubdiff j x` is weak-star
compact in `WeakDual ℝ X`. -/
theorem isCompact_toWeakDual_clarkeSubdiff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {j : X → ℝ} (hj : LocallyLipschitz j) (x : X) :
    IsCompact (WeakDual.toStrongDual ⁻¹' TauCeti.clarkeSubdiff j x : Set (WeakDual ℝ X)) := by
  obtain ⟨K, U, hU, hlip⟩ := hj x
  have hsub : (WeakDual.toStrongDual ⁻¹' TauCeti.clarkeSubdiff j x : Set (WeakDual ℝ X)) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) K := by
    intro φ hφ
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith hU hlip hφ
  have hclosed : IsClosed
      (WeakDual.toStrongDual ⁻¹' TauCeti.clarkeSubdiff j x : Set (WeakDual ℝ X)) := by
    have heq : (WeakDual.toStrongDual ⁻¹' TauCeti.clarkeSubdiff j x : Set (WeakDual ℝ X)) =
        ⋂ v : X, {φ : WeakDual ℝ X | φ v ≤ TauCeti.clarkeDirDeriv j x v} := by
      ext φ; simp [TauCeti.mem_clarkeSubdiff_iff]
    rw [heq]
    exact isClosed_iInter fun v ↦
      isClosed_le (WeakDual.eval_continuous v) continuous_const
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) K).of_isClosed_subset hclosed hsub

/-- Norm-to-weak sequential closedness of `TauCeti.clarkeSubdiff j` for locally Lipschitz `j`. -/
theorem mem_clarkeSubdiff_of_tendsto_norm_of_tendsto_toWeakSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {j : X → ℝ} (hj : LocallyLipschitz j)
    {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀))
    {ζ : ℕ → StrongDual ℝ X} {ζ₀ : StrongDual ℝ X}
    (hζ : ∀ n, ζ n ∈ TauCeti.clarkeSubdiff j (x n))
    (hζ_weak : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (ζ n)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) ζ₀))) :
    ζ₀ ∈ TauCeti.clarkeSubdiff j x₀ := by
  intro v
  have hpair : Tendsto (fun n ↦ (x n, v)) atTop (𝓝 (x₀, v)) := hx.prodMk_nhds tendsto_const_nhds
  have heval : Tendsto (fun n ↦ ζ n v) atTop (𝓝 (ζ₀ v)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ X)).flip
      (NormedSpace.inclusionInDoubleDual ℝ X v)).tendsto _).comp hζ_weak
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hUSC' := TauCeti.upperSemicontinuousOn_clarkeDirDeriv isOpen_univ hj.locallyLipschitzOn
    (x₀, v) (mk_mem_prod (mem_univ x₀) (mem_univ v))
    (TauCeti.clarkeDirDeriv j x₀ v + ε / 2) (lt_add_of_pos_right _ (half_pos hε))
  rw [univ_prod_univ, nhdsWithin_univ] at hUSC'
  have hev_usc : ∀ᶠ n in atTop,
      TauCeti.clarkeDirDeriv j (x n) v < TauCeti.clarkeDirDeriv j x₀ v + ε / 2 := hpair hUSC'
  have hev_eval := heval.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hε)))
  obtain ⟨n, hn1, hn2⟩ := (hev_usc.and hev_eval).exists
  have hle : ζ n v ≤ TauCeti.clarkeDirDeriv j (x n) v := hζ n v
  linarith

end CompactAndClarke

/-! ### Section 3 variational inequality theorems -/

section Section3VI

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Strong monotonicity with `m > 0` implies coercivity (`\label{Lemma1}`, lines 458–464). -/
theorem isCoerciveDualOp_of_isStronglyMonotoneDualOp {m : ℝ} {A : Y → StrongDual ℝ Y}
    (hsm : Variational.IsStronglyMonotoneDualOp m A) (hm : 0 < m) :
    Variational.IsCoerciveDualOp A :=
  hsm.isCoerciveDualOp hm

/-- Unique solvability of first-kind elliptic variational inequalities. -/
theorem existsUnique_firstKindVISol
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {E : Set Y} (hE_ne : E.Nonempty) (hE_closed : IsClosed E) (hE_conv : Convex ℝ E)
    {A : Y → StrongDual ℝ Y} (hA : Variational.IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : Variational.IsStronglyMonotoneDualOp m A) (hm : 0 < m)
    {φ : Y → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    (g : StrongDual ℝ Y) :
    ∃! u : Y, Variational.IsFirstKindVISol E A φ g u :=
  Variational.existsUnique_isFirstKindVISol hY hE_ne hE_closed hE_conv hA hsm hm hφ_conv hφ_lsc g

/-- Minty equivalence for first-kind variational inequalities. -/
theorem firstKindVISol_iff_minty {E : Set Y} (hE : Convex ℝ E)
    {A : Y → StrongDual ℝ Y} (hmono : Variational.IsMonotoneDualOp A)
    (hhemi : Variational.IsHemicontinuousDualOp A)
    {φ : Y → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (g : StrongDual ℝ Y) (u : Y) :
    Variational.IsFirstKindVISol E A φ g u ↔ Variational.IsMintyFirstKindVISol E A φ g u :=
  ⟨fun hu ↦ hu.isMintyFirstKindVISol hmono, fun hu ↦ hu.isFirstKindVISol hE hhemi hφ⟩

/-- Mosco perturbation strong convergence for first-kind variational inequalities. -/
theorem existsUnique_and_tendsto_firstKindVISol
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {E : ℕ → Set Y} (hE_ne : ∀ n, (E n).Nonempty) (hE_closed : ∀ n, IsClosed (E n))
    (hE_conv : ∀ n, Convex ℝ (E n))
    {E₀ : Set Y} (hE₀_ne : E₀.Nonempty) (hE₀_closed : IsClosed E₀) (hE₀_conv : Convex ℝ E₀)
    (hMosco : Variational.SetTendstoMosco E E₀)
    {A : Y → StrongDual ℝ Y} (hA : Variational.IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : Variational.IsStronglyMonotoneDualOp m A) (hm : 0 < m)
    {φ : Y → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {g : ℕ → StrongDual ℝ Y} {g₀ : StrongDual ℝ Y} (hg : Tendsto g atTop (𝓝 g₀)) :
    (∀ n, ∃! u, Variational.IsFirstKindVISol (E n) A φ (g n) u) ∧
      ∃! u₀, Variational.IsFirstKindVISol E₀ A φ g₀ u₀ ∧
        ∀ u : ℕ → Y, (∀ n, Variational.IsFirstKindVISol (E n) A φ (g n) (u n)) →
          Tendsto u atTop (𝓝 u₀) :=
  Variational.existsUnique_and_tendsto_isFirstKindVISol_of_setTendstoMosco
    hY hE_ne hE_closed hE_conv hE₀_ne hE₀_closed hE₀_conv hMosco hA hsm hm hφ_conv hφ_lsc hg

end Section3VI

end Papers.arxiv_2309_04609
