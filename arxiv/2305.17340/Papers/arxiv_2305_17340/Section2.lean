module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Convex-Concave Saddle-Point Problems", arXiv:2305.17340,
   https://arxiv.org/abs/2305.17340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2305_17340.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Saddle-Point Characterizations and Partial Primal-Dual Gaps (`arXiv:2305.17340`, Section 2)

This module formalizes Section 2 of Hui Ouyang's *Alternating Proximity Mapping Method for
Convex-Concave Saddle-Point Problems* (`arXiv:2305.17340`), covering the three-way saddle-point
equivalence (`fact:saddlepoint`) and its bilinear-coupled specialization, the motivating toy
example `f(x, y) = x^2 - y^2` (`example:toy:x2-y2`), weak sequential cluster points in Hilbert
direct sums (`lemma:clustersaddletkxy`), and partial primal-dual gap criteria
(`lemma:partialprimaldual`).

## Main declarations

* `Papers.arxiv_2305_17340.fact_saddlepoint_iff_sub_nonpos`,
  `Papers.arxiv_2305_17340.fact_saddlepoint_iff_zero_mem_subdiff`,
  `Papers.arxiv_2305_17340.fact_saddlepoint_tfae`.
* `Papers.arxiv_2305_17340.isBilinearSaddlePoint_iff_sub_nonpos`,
  `Papers.arxiv_2305_17340.isBilinearSaddlePoint_iff_mem_subdifferential`,
  `Papers.arxiv_2305_17340.isBilinearSaddlePoint_tfae`.
* `Papers.arxiv_2305_17340.toy_partialGap_eq_zero`,
  `Papers.arxiv_2305_17340.toy_isSaddlePoint_zero_not_one`.
* `Papers.arxiv_2305_17340.tendsto_toWeakSpace_prodL2_iff`,
  `Papers.arxiv_2305_17340.exists_isWeakSeqClusterPoint_of_bdd`,
  `Papers.arxiv_2305_17340.isSaddlePoint_of_isWeakSeqClusterPoint_of_limsup_nonpos`,
  `Papers.arxiv_2305_17340.exists_isWeakSeqClusterPoint_and_isSaddlePoint_of_limsup_nonpos`.
* `Papers.arxiv_2305_17340.partialGap_nonneg_of_isSaddlePoint`,
  `Papers.arxiv_2305_17340.isSaddlePoint_of_mem_interior_of_partialGap_eq_zero`,
  `Papers.arxiv_2305_17340.isSaddlePoint_of_isWeakSeqClusterPoint_of_partialGap_le`.

## Source correspondence

* `ccspp_proximity.tex`: `\label{fact:saddlepoint}`, `\label{lemma:partialprimaldual}`.

## Formalization Notes

* None in Section 2; `isSaddlePoint_of_isWeakSeqClusterPoint_of_partialGap_le` relaxes
  `limsup t_k = 0` to `limsup t_k ≤ 0` in `EReal`.
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17340

/-! ### Saddle-point characterizations (Fact 2.1 and bilinear specialization) -/

section SaddlePointEquiv

/-- Equivalence between `IsSaddlePoint f X Y xBar yBar` and the global difference inequality
`∀ x ∈ X, ∀ y ∈ Y, f xBar y - f x yBar ≤ 0` (`\label{fact:saddlepoint}` (1) ↔ (2)). -/
theorem fact_saddlepoint_iff_sub_nonpos {H₁ H₂ : Type*} {X : Set H₁} {Y : Set H₂}
    {f : H₁ → H₂ → ℝ} {xBar : H₁} {yBar : H₂} (hxBar : xBar ∈ X) (hyBar : yBar ∈ Y) :
    IsSaddlePoint f X Y xBar yBar ↔ ∀ x ∈ X, ∀ y ∈ Y, f xBar y - f x yBar ≤ 0 := by
  rw [isSaddlePoint_iff]
  constructor
  · intro h x hx y hy; linarith [h.2.2 x hx y hy]
  · intro h; exact ⟨hxBar, hyBar, fun x hx y hy ↦ ⟨by linarith [h xBar hxBar y hy],
      by linarith [h x hx yBar hyBar]⟩⟩

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Equivalence between `IsSaddlePoint f X Y xBar yBar` and zero subgradients of `f + ι_X` and
`-f + ι_Y` (`\label{fact:saddlepoint}` (1) ↔ (3)). -/
theorem fact_saddlepoint_iff_zero_mem_subdiff {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {xBar : H₁} {yBar : H₂} (hxBar : xBar ∈ X) (hyBar : yBar ∈ Y) :
    IsSaddlePoint f X Y xBar yBar ↔
      (0 : H₁) ∈ TauCeti.subdifferential (innerₗ H₁)
          (fun x ↦ (f x yBar : EReal) + TauCeti.erealIndicator X x) xBar ∧
        (0 : H₂) ∈ TauCeti.subdifferential (innerₗ H₂)
          (fun y ↦ -(f xBar y : EReal) + TauCeti.erealIndicator Y y) yBar := by
  simp only [TauCeti.mem_subdifferential_iff, TauCeti.erealIndicator_of_mem hxBar,
    TauCeti.erealIndicator_of_mem hyBar, add_zero, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, ← EReal.coe_neg, not_false_eq_true, true_and,
    innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, isSaddlePoint_iff]
  constructor
  · intro hs
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · by_cases hx : x ∈ X
      · simp only [TauCeti.erealIndicator_of_mem hx, add_zero, EReal.coe_le_coe_iff]
        exact (hs.2.2 x hx yBar hyBar).2
      · simp [TauCeti.erealIndicator_of_notMem hx, EReal.coe_add_top (f x yBar)]
    · by_cases hy : y ∈ Y
      · simp only [TauCeti.erealIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff,
          neg_le_neg_iff]
        exact (hs.2.2 xBar hxBar y hy).1
      · simp [TauCeti.erealIndicator_of_notMem hy]
  · intro ⟨h1, h2⟩
    refine ⟨hxBar, hyBar, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
    · have h2y := h2 y
      simp only [TauCeti.erealIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff,
        neg_le_neg_iff] at h2y
      exact h2y
    · have h1x := h1 x
      simp only [TauCeti.erealIndicator_of_mem hx, add_zero, EReal.coe_le_coe_iff] at h1x
      exact h1x

/-- **Fact 2.1**: three-way equivalence between saddle points,
difference inequalities, and `0 ∈ ∂_x (f + ι_X)(x̄, ȳ)` and `0 ∈ ∂_y (-f + ι_Y)(x̄, ȳ)`. -/
theorem fact_saddlepoint_tfae (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ)
    {xBar : H₁} {yBar : H₂} (hxBar : xBar ∈ X) (hyBar : yBar ∈ Y) :
    List.TFAE [
      IsSaddlePoint f X Y xBar yBar,
      ∀ x ∈ X, ∀ y ∈ Y, f xBar y - f x yBar ≤ 0,
      (0 : H₁) ∈ TauCeti.subdifferential (innerₗ H₁)
          (fun x ↦ (f x yBar : EReal) + TauCeti.erealIndicator X x) xBar ∧
        (0 : H₂) ∈ TauCeti.subdifferential (innerₗ H₂)
          (fun y ↦ -(f xBar y : EReal) + TauCeti.erealIndicator Y y) yBar
    ] := by
  refine List.tfae_of_forall (b := IsSaddlePoint f X Y xBar yBar) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (fact_saddlepoint_iff_sub_nonpos hxBar hyBar).symm
  · exact (fact_saddlepoint_iff_zero_mem_subdiff hxBar hyBar).symm

/-- Equivalence between `IsBilinearSaddlePoint` and difference inequalities. -/
theorem isBilinearSaddlePoint_iff_sub_nonpos (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {h : H₂ → EReal} (hg_bot : ∀ x, g x ≠ ⊥) (hh_bot : ∀ y, h y ≠ ⊥)
    (X : Set H₁) (Y : Set H₂) {xStar : H₁} {yStar : H₂} :
    IsBilinearSaddlePoint K g h X Y xStar yStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧ g xStar ≠ ⊤ ∧ h yStar ≠ ⊤ ∧
        ∀ x ∈ X, g x ≠ ⊤ → ∀ y ∈ Y, h y ≠ ⊤ →
          fBilinear K g h xStar y - fBilinear K g h x yStar ≤ 0 := by
  rw [isBilinearSaddlePoint_iff]
  constructor
  · intro ⟨hx, hy, hgT, _, hhT, _, hineq⟩
    exact ⟨hx, hy, hgT, hhT, fun x hxx hxg y hyy hyh ↦ by linarith [hineq x hxx hxg y hyy hyh]⟩
  · intro ⟨hx, hy, hgT, hhT, hdiff⟩
    refine ⟨hx, hy, hgT, hg_bot xStar, hhT, hh_bot yStar, fun x hxx hxg y hyy hyh ↦ ?_⟩
    exact ⟨by linarith [hdiff xStar hx hgT y hyy hyh],
           by linarith [hdiff x hxx hxg yStar hy hhT]⟩

/-- Equivalence between `IsBilinearSaddlePoint` and primal-dual subdifferential inclusions. -/
theorem isBilinearSaddlePoint_iff_mem_subdifferential [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {h : H₂ → EReal}
    (hg_bot : ∀ x, g x ≠ ⊥) (hh_bot : ∀ y, h y ≠ ⊥)
    (X : Set H₁) (Y : Set H₂) {xStar : H₁} {yStar : H₂} :
    IsBilinearSaddlePoint K g h X Y xStar yStar ↔
      (-K.adjoint yStar) ∈
          TauCeti.subdifferential (innerₗ H₁) (g + TauCeti.erealIndicator X) xStar ∧
        (K xStar) ∈ TauCeti.subdifferential (innerₗ H₂) (h + TauCeti.erealIndicator Y) yStar := by
  have hgI_bot : ∀ z, (g + TauCeti.erealIndicator X) z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.mpr ⟨hg_bot z, TauCeti.erealIndicator_ne_bot X z⟩
  have hhI_bot : ∀ w, (h + TauCeti.erealIndicator Y) w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.mpr ⟨hh_bot w, TauCeti.erealIndicator_ne_bot Y w⟩
  rw [isBilinearSaddlePoint_iff]
  constructor
  · intro ⟨hx, hy, hgT, _, hhT, _, hineq⟩
    have hgI_top : (g + TauCeti.erealIndicator X) xStar ≠ ⊤ := by
      simp only [Pi.add_apply, TauCeti.erealIndicator_of_mem hx, add_zero]; exact hgT
    have hhI_top : (h + TauCeti.erealIndicator Y) yStar ≠ ⊤ := by
      simp only [Pi.add_apply, TauCeti.erealIndicator_of_mem hy, add_zero]; exact hhT
    refine ⟨(TauCeti.mem_subdifferential_iff_forall_toReal_add_le
        (innerₗ H₁) hgI_bot hgI_top).mpr fun x hxx ↦ ?_,
      (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
        (innerₗ H₂) hhI_bot hhI_top).mpr fun y hyy ↦ ?_⟩
    · have hxX : x ∈ X := by
        by_contra hnot
        exact hxx (by simp [TauCeti.erealIndicator_of_notMem hnot,
          EReal.add_top_of_ne_bot (hg_bot x)])
      have hx_top : g x ≠ ⊤ := by
        intro hgt; exact hxx (by simp [TauCeti.erealIndicator_of_mem hxX, hgt])
      have hle := (hineq x hxX hx_top yStar hy hhT).2
      simp only [Pi.add_apply, TauCeti.erealIndicator_of_mem hx,
        TauCeti.erealIndicator_of_mem hxX, add_zero, fBilinear_apply, innerₗ_apply_apply,
        inner_neg_right, K.adjoint_inner_right, K.map_sub, inner_sub_left] at hle ⊢
      linarith
    · have hyY : y ∈ Y := by
        by_contra hnot
        exact hyy (by simp [TauCeti.erealIndicator_of_notMem hnot,
          EReal.add_top_of_ne_bot (hh_bot y)])
      have hy_top : h y ≠ ⊤ := by
        intro hht; exact hyy (by simp [TauCeti.erealIndicator_of_mem hyY, hht])
      have hle := (hineq xStar hx hgT y hyY hy_top).1
      simp only [Pi.add_apply, TauCeti.erealIndicator_of_mem hy,
        TauCeti.erealIndicator_of_mem hyY, add_zero, fBilinear_apply, innerₗ_apply_apply,
        real_inner_comm (K xStar), inner_sub_right] at hle ⊢
      linarith
  · intro ⟨hsub_x, hsub_y⟩
    have hxI_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hsub_x
    have hyI_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hsub_y
    have hx : xStar ∈ X := by
      by_contra hnot
      exact hxI_top (by simp [TauCeti.erealIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (hg_bot xStar)])
    have hy : yStar ∈ Y := by
      by_contra hnot
      exact hyI_top (by simp [TauCeti.erealIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (hh_bot yStar)])
    have hgT : g xStar ≠ ⊤ := by
      intro hgt; exact hxI_top (by simp [TauCeti.erealIndicator_of_mem hx, hgt])
    have hhT : h yStar ≠ ⊤ := by
      intro hht; exact hyI_top (by simp [TauCeti.erealIndicator_of_mem hy, hht])
    refine ⟨hx, hy, hgT, hg_bot xStar, hhT, hh_bot yStar, fun x hxx hxg y hyy hyh ↦ ⟨?_, ?_⟩⟩
    · have hyI_top' : (h + TauCeti.erealIndicator Y) y ≠ ⊤ := by
        simpa [Pi.add_apply, TauCeti.erealIndicator_of_mem hyy] using hyh
      have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hsub_y hyI_top'
      simp only [Pi.add_apply, TauCeti.erealIndicator_of_mem hy,
        TauCeti.erealIndicator_of_mem hyy, add_zero, innerₗ_apply_apply,
        real_inner_comm (K xStar), inner_sub_right, fBilinear_apply] at hle ⊢
      linarith
    · have hxI_top' : (g + TauCeti.erealIndicator X) x ≠ ⊤ := by
        simpa [Pi.add_apply, TauCeti.erealIndicator_of_mem hxx] using hxg
      have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hsub_x hxI_top'
      simp only [Pi.add_apply, TauCeti.erealIndicator_of_mem hx,
        TauCeti.erealIndicator_of_mem hxx, add_zero, innerₗ_apply_apply, inner_neg_right,
        K.adjoint_inner_right, K.map_sub, inner_sub_left, fBilinear_apply] at hle ⊢
      linarith

/-- Bilinear saddle-point characterization (`\label{fact:saddlepoint}` adapted to
`f(x, y) = ⟪K x, y⟫ + g(x) - h(y)` with `g : H₁ → EReal`, `h : H₂ → EReal`). -/
theorem isBilinearSaddlePoint_tfae [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {h : H₂ → EReal}
    (hg_bot : ∀ x, g x ≠ ⊥) (hh_bot : ∀ y, h y ≠ ⊥)
    (X : Set H₁) (Y : Set H₂) {xStar : H₁} {yStar : H₂} :
    List.TFAE [
      IsBilinearSaddlePoint K g h X Y xStar yStar,
      xStar ∈ X ∧ yStar ∈ Y ∧ g xStar ≠ ⊤ ∧ h yStar ≠ ⊤ ∧
        ∀ x ∈ X, g x ≠ ⊤ → ∀ y ∈ Y, h y ≠ ⊤ →
          fBilinear K g h xStar y - fBilinear K g h x yStar ≤ 0,
      (-K.adjoint yStar) ∈
          TauCeti.subdifferential (innerₗ H₁) (g + TauCeti.erealIndicator X) xStar ∧
        (K xStar) ∈ TauCeti.subdifferential (innerₗ H₂) (h + TauCeti.erealIndicator Y) yStar
    ] := by
  refine List.tfae_of_forall (b := IsBilinearSaddlePoint K g h X Y xStar yStar) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isBilinearSaddlePoint_iff_sub_nonpos K hg_bot hh_bot X Y).symm
  · exact (isBilinearSaddlePoint_iff_mem_subdifferential K hg_bot hh_bot X Y).symm

end SaddlePointEquiv

/-! ### Example 2.2 (`example:toy:x2-y2`): $f(x, y) = x^2 - y^2$ -/

section ToyExample

private lemma iSup_Icc_neg_sq :
    (⨆ y' ∈ Set.Icc (-1 : ℝ) 1, (((0 : ℝ) ^ 2 - y' ^ 2 : ℝ) : EReal)) = 0 := by
  refine le_antisymm (iSup₂_le fun y' _ ↦ EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg y'])) ?_
  exact le_iSup₂_of_le (0 : ℝ) ⟨by norm_num, by norm_num⟩ (by norm_num)

private lemma iInf_Icc_sq :
    (⨅ x' ∈ Set.Icc (-1 : ℝ) 1, ((x' ^ 2 - (0 : ℝ) ^ 2 : ℝ) : EReal)) = 0 := by
  refine le_antisymm ?_ (le_iInf₂ fun x' _ ↦ EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg x']))
  exact iInf₂_le_of_le (0 : ℝ) ⟨by norm_num, by norm_num⟩ (by norm_num)

private lemma iSup_Icc_one_sub_sq :
    (⨆ y' ∈ Set.Icc (1 : ℝ) 2, (((1 : ℝ) ^ 2 - y' ^ 2 : ℝ) : EReal)) = 0 := by
  refine le_antisymm (iSup₂_le fun y' hy' ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · nlinarith [hy'.1]
  · exact le_iSup₂_of_le (1 : ℝ) ⟨by norm_num, by norm_num⟩ (by norm_num)

private lemma iInf_Icc_sq_sub_one :
    (⨅ x' ∈ Set.Icc (1 : ℝ) 2, ((x' ^ 2 - (1 : ℝ) ^ 2 : ℝ) : EReal)) = 0 := by
  refine le_antisymm ?_ (le_iInf₂ fun x' hx' ↦ EReal.coe_le_coe_iff.mpr ?_)
  · exact iInf₂_le_of_le (1 : ℝ) ⟨by norm_num, by norm_num⟩ (by norm_num)
  · nlinarith [hx'.1]

/-- **Example 2.2(i)**: for $f(x, y) = x^2 - y^2$, the partial
primal-dual gap vanishes at $(0, 0)$ on $[-1, 1]^2$ and at $(1, 1)$ on $[1, 2]^2$. -/
theorem toy_partialGap_eq_zero :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 - y ^ 2
    partialGap f (Set.Icc (-1) 1) (Set.Icc (-1) 1) 0 0 = 0 ∧
      partialGap f (Set.Icc 1 2) (Set.Icc 1 2) 1 1 = 0 := by
  intro f
  refine ⟨?_, ?_⟩
  · simp only [partialGap_apply, f, iSup_Icc_neg_sq, iInf_Icc_sq, sub_zero]
  · simp only [partialGap_apply, f, iSup_Icc_one_sub_sq, iInf_Icc_sq_sub_one, sub_zero]

/-- **Example 2.2(ii)**: for $f(x, y) = x^2 - y^2$ on
$\mathbb{R} \times \mathbb{R}$, $(0, 0)$ is a saddle point while $(1, 1)$ is not. -/
theorem toy_isSaddlePoint_zero_not_one :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 - y ^ 2
    IsSaddlePoint f Set.univ Set.univ 0 0 ∧ ¬ IsSaddlePoint f Set.univ Set.univ 1 1 := by
  intro f
  rw [isSaddlePoint_iff, isSaddlePoint_iff]
  refine ⟨⟨mem_univ 0, mem_univ 0, fun x _ y _ ↦ ⟨?_, ?_⟩⟩, fun h ↦ ?_⟩
  · dsimp only [f]; nlinarith [sq_nonneg y]
  · dsimp only [f]; nlinarith [sq_nonneg x]
  · have h1 := (h.2.2 1 (mem_univ 1) 0 (mem_univ 0)).1
    dsimp only [f] at h1
    linarith

end ToyExample

/-! ### Weak sequential cluster points and Lemma 2.3 / Lemma 2.4 -/

section WeakClusterAndGap

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Product weak convergence characterization in the Hilbert direct sum `WithLp 2 (H₁ × H₂)`
equals coordinatewise weak convergence in `H₁` and `H₂`. -/
theorem tendsto_toWeakSpace_prodL2_iff {α : Type*} {l : Filter α}
    {xSeq : α → H₁} {ySeq : α → H₂} {xBar : H₁} {yBar : H₂} :
    Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (xSeq n, ySeq n)))
        l (𝓝 (toWeakSpace ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (xBar, yBar)))) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ H₁ (xSeq n)) l (𝓝 (toWeakSpace ℝ H₁ xBar)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H₂ (ySeq n)) l (𝓝 (toWeakSpace ℝ H₂ yBar)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h
    refine ⟨fun f₁ ↦ ?_, fun f₂ ↦ ?_⟩
    · let a₁ : H₁ := (InnerProductSpace.toDual ℝ H₁).symm f₁
      let F : StrongDual ℝ (WithLp 2 (H₁ × H₂)) :=
        InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (a₁, (0 : H₂)))
      have hev : (fun n ↦ F (WithLp.toLp 2 (xSeq n, ySeq n))) = fun n ↦ f₁ (xSeq n) := by
        ext n
        simp only [F, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
          inner_zero_left, add_zero, a₁, InnerProductSpace.toDual_symm_apply]
      have hlim : F (WithLp.toLp 2 (xBar, yBar)) = f₁ xBar := by
        simp only [F, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
          inner_zero_left, add_zero, a₁, InnerProductSpace.toDual_symm_apply]
      have hF := h F
      rwa [hev, hlim] at hF
    · let a₂ : H₂ := (InnerProductSpace.toDual ℝ H₂).symm f₂
      let F : StrongDual ℝ (WithLp 2 (H₁ × H₂)) :=
        InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 ((0 : H₁), a₂))
      have hev : (fun n ↦ F (WithLp.toLp 2 (xSeq n, ySeq n))) = fun n ↦ f₂ (ySeq n) := by
        ext n
        simp only [F, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
          inner_zero_left, zero_add, a₂, InnerProductSpace.toDual_symm_apply]
      have hlim : F (WithLp.toLp 2 (xBar, yBar)) = f₂ yBar := by
        simp only [F, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
          inner_zero_left, zero_add, a₂, InnerProductSpace.toDual_symm_apply]
      have hF := h F
      rwa [hev, hlim] at hF
  · rintro ⟨hx, hy⟩ F
    let z := (InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))).symm F
    let f₁ : StrongDual ℝ H₁ := InnerProductSpace.toDual ℝ H₁ z.ofLp.1
    let f₂ : StrongDual ℝ H₂ := InnerProductSpace.toDual ℝ H₂ z.ofLp.2
    have hsum := (hx f₁).add (hy f₂)
    have hrew (u : H₁) (v : H₂) :
        f₁ u + f₂ v = F (WithLp.toLp 2 (u, v)) := by
      simp only [f₁, f₂, InnerProductSpace.toDual_apply_apply,
        show F (WithLp.toLp 2 (u, v)) =
          ⟪z, WithLp.toLp 2 (u, v)⟫_ℝ from (InnerProductSpace.toDual_symm_apply).symm,
        WithLp.prod_inner_apply]
    simpa only [hrew] using hsum

/-- Any bounded sequence `(xSeq, ySeq)` in `H₁ × H₂` admits at least one weak sequential
cluster point `(xBar, yBar)` (via weak compactness of bounded subsets in the Hilbert direct sum
`WithLp 2 (H₁ × H₂)`). -/
theorem exists_isWeakSeqClusterPoint_of_bdd {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hx_bdd : IsBounded (range xSeq)) (hy_bdd : IsBounded (range ySeq)) :
    ∃ xBar yBar, IsWeakSeqClusterPoint xSeq ySeq xBar yBar := by
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨Ry, hRy⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  let zSeq : ℕ → WithLp 2 (H₁ × H₂) := fun n ↦ WithLp.toLp 2 (xSeq n, ySeq n)
  have hz_bdd : IsBounded (range zSeq) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max Rx 0 + max Ry 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hx_le : ‖xSeq n‖ ≤ max Rx 0 := (hRx (xSeq n) (mem_range_self n)).trans (le_max_left Rx 0)
    have hy_le : ‖ySeq n‖ ≤ max Ry 0 := (hRy (ySeq n) (mem_range_self n)).trans (le_max_left Ry 0)
    have hsq : ‖zSeq n‖ ^ 2 ≤ (max Rx 0 + max Ry 0) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hfst : (zSeq n).fst = xSeq n := rfl
      have hsnd : (zSeq n).snd = ySeq n := rfl
      rw [hfst, hsnd]
      nlinarith [norm_nonneg (xSeq n), norm_nonneg (ySeq n), le_max_right Rx 0, le_max_right Ry 0]
    nlinarith [norm_nonneg (zSeq n), le_max_right Rx 0, le_max_right Ry 0]
  obtain ⟨zBar, φ, hφ, hz_lim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hz_bdd)
    (fun n ↦ mem_range_self n)
  refine ⟨zBar.ofLp.1, zBar.ofLp.2, isWeakSeqClusterPoint_iff.mpr ⟨φ, hφ, ?_⟩⟩
  have hzu : WithLp.toLp 2 (zBar.ofLp.1, zBar.ofLp.2) = zBar := rfl
  exact tendsto_toWeakSpace_prodL2_iff.mp (by simpa only [zSeq, hzu] using hz_lim)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Lemma 2.3 (cluster-point conclusion)**:
if `xSeq ⊆ X` and `ySeq ⊆ Y`, `f(·, y)` is convex/lsc on `X`, `-f(x, ·)` is convex/lsc on `Y`,
and `limsup_k (f(x^k, y) - f(x, y^k)) ≤ 0` in `EReal` for every `(x, y) ∈ X × Y`, then every
weak sequential cluster point `(xBar, yBar)` is a saddle point of `f`. -/
theorem isSaddlePoint_of_isWeakSeqClusterPoint_of_limsup_nonpos {X : Set H₁} {Y : Set H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f : H₁ → H₂ → ℝ}
    (hf_x : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y) ∧ LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hf_y : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y) ∧ LowerSemicontinuousOn (fun y ↦ -f x y) Y)
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} (hx_mem : ∀ n, xSeq n ∈ X) (hy_mem : ∀ n, ySeq n ∈ Y)
    (hlim : ∀ x ∈ X, ∀ y ∈ Y,
      Filter.limsup (fun k ↦ ((f (xSeq k) y - f x (ySeq k) : ℝ) : EReal)) atTop ≤ 0)
    {xBar : H₁} {yBar : H₂} (hclust : IsWeakSeqClusterPoint xSeq ySeq xBar yBar) :
    IsSaddlePoint f X Y xBar yBar := by
  obtain ⟨φ, hφ_mono, hx_weak, hy_weak⟩ := isWeakSeqClusterPoint_iff.mp hclust
  have hxBar : xBar ∈ X := (TauCeti.isWeakSeqClosed_iff.mp
    (hX_closed.isWeakSeqClosed_of_convex hX_conv)) (fun i ↦ hx_mem (φ i)) hx_weak
  have hyBar : yBar ∈ Y := (TauCeti.isWeakSeqClosed_iff.mp
    (hY_closed.isWeakSeqClosed_of_convex hY_conv)) (fun i ↦ hy_mem (φ i)) hy_weak
  refine (fact_saddlepoint_iff_sub_nonpos hxBar hyBar).mpr fun x hx y hy ↦ ?_
  have h1 := (TauCeti.isWeakSeqLowerSemicontinuousOn_iff.mp
    ((hf_x y hy).1.isWeakSeqLowerSemicontinuousOn_coe hX_closed (hf_x y hy).2))
    hxBar (fun i ↦ hx_mem (φ i)) hx_weak
  have hconv_neg : ConvexOn ℝ Y (fun y' ↦ -f x y') := (hf_y x hx).1.neg
  have h2 := (TauCeti.isWeakSeqLowerSemicontinuousOn_iff.mp
    (hconv_neg.isWeakSeqLowerSemicontinuousOn_coe hY_closed (hf_y x hx).2))
    hyBar (fun i ↦ hy_mem (φ i)) hy_weak
  have hadd : ((f xBar y - f x yBar : ℝ) : EReal) ≤
      liminf (fun i ↦ ((f (xSeq (φ i)) y - f x (ySeq (φ i)) : ℝ) : EReal)) atTop := by
    have hsub := (add_le_add h1 h2).trans EReal.le_liminf_add
    have hfun :
        ((fun i ↦ (f (xSeq (φ i)) y : EReal)) +
          fun i ↦ ((-f x (ySeq (φ i)) : ℝ) : EReal)) =
          fun i ↦ ((f (xSeq (φ i)) y - f x (ySeq (φ i)) : ℝ) : EReal) := by
      ext i
      rw [Pi.add_apply, ← EReal.coe_add, sub_eq_add_neg]
    rw [← EReal.coe_add, ← sub_eq_add_neg, hfun] at hsub
    exact hsub
  have hsub_le : liminf (fun i ↦ ((f (xSeq (φ i)) y - f x (ySeq (φ i)) : ℝ) : EReal)) atTop ≤
      limsup (fun i ↦ ((f (xSeq (φ i)) y - f x (ySeq (φ i)) : ℝ) : EReal)) atTop :=
    liminf_le_limsup
  have hsub_limsup :
      limsup (fun i ↦ ((f (xSeq (φ i)) y - f x (ySeq (φ i)) : ℝ) : EReal)) atTop ≤
        limsup (fun k ↦ ((f (xSeq k) y - f x (ySeq k) : ℝ) : EReal)) atTop :=
    (hφ_mono.tendsto_atTop).limsup_comp_le_limsup
      (u := fun k ↦ ((f (xSeq k) y - f x (ySeq k) : ℝ) : EReal))
      ⟨⊥, fun _ _ ↦ bot_le⟩ ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
  have hcomb : ((f xBar y - f x yBar : ℝ) : EReal) ≤ 0 := by
    calc ((f xBar y - f x yBar : ℝ) : EReal)
        ≤ liminf (fun i ↦ ((f (xSeq (φ i)) y - f x (ySeq (φ i)) : ℝ) : EReal)) atTop := hadd
      _ ≤ limsup (fun i ↦ ((f (xSeq (φ i)) y - f x (ySeq (φ i)) : ℝ) : EReal)) atTop := hsub_le
      _ ≤ limsup (fun k ↦ ((f (xSeq k) y - f x (ySeq k) : ℝ) : EReal)) atTop := hsub_limsup
      _ ≤ 0 := hlim x hx y hy
  exact EReal.coe_le_coe_iff.mp (hcomb.trans_eq EReal.coe_zero.symm)

/-- Bounded-real-`limsup` specialization of `Lemma 2.3`. -/
theorem exists_isWeakSeqClusterPoint_and_isSaddlePoint_of_limsup_nonpos
    {X : Set H₁} {Y : Set H₂} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f : H₁ → H₂ → ℝ}
    (hf_x : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y) ∧ LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hf_y : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y) ∧ LowerSemicontinuousOn (fun y ↦ -f x y) Y)
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} (hx_mem : ∀ n, xSeq n ∈ X) (hy_mem : ∀ n, ySeq n ∈ Y)
    (hx_bdd : IsBounded (range xSeq)) (hy_bdd : IsBounded (range ySeq))
    (hlim : ∀ x ∈ X, ∀ y ∈ Y,
      Filter.limsup (fun k ↦ ((f (xSeq k) y - f x (ySeq k) : ℝ) : EReal)) atTop ≤ 0) :
    (∃ xBar yBar, IsWeakSeqClusterPoint xSeq ySeq xBar yBar) ∧
      ∀ xBar yBar, IsWeakSeqClusterPoint xSeq ySeq xBar yBar → IsSaddlePoint f X Y xBar yBar :=
  ⟨exists_isWeakSeqClusterPoint_of_bdd hx_bdd hy_bdd,
    fun _ _ hc ↦ isSaddlePoint_of_isWeakSeqClusterPoint_of_limsup_nonpos
      hX_closed hX_conv hY_closed hY_conv hf_x hf_y hx_mem hy_mem hlim hc⟩

omit [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] in
/-- **Lemma 2.4(i)**: if a saddle point `(xStar, yStar)`
of `f` on `X × Y` belongs to `B₁ × B₂`, then `0 ≤ G^f_{B₁ × B₂}(x, y)` for all `(x, y) ∈ X × Y`
and `G^f_{B₁ × B₂}(xStar, yStar) = 0`. -/
theorem partialGap_nonneg_of_isSaddlePoint {X : Set H₁} {Y : Set H₂}
    {B₁ : Set H₁} {B₂ : Set H₂} (hB₁ : B₁ ⊆ X) (hB₂ : B₂ ⊆ Y)
    {f : H₁ → H₂ → ℝ} {xStar : H₁} {yStar : H₂}
    (hsad : IsSaddlePoint f X Y xStar yStar) (hxB : xStar ∈ B₁) (hyB : yStar ∈ B₂) :
    (∀ x ∈ X, ∀ y ∈ Y, 0 ≤ partialGap f B₁ B₂ x y) ∧
      partialGap f B₁ B₂ xStar yStar = 0 := by
  rw [isSaddlePoint_iff] at hsad
  refine ⟨fun x hx y hy ↦ ?_, ?_⟩
  · rw [partialGap_apply]
    have hsup : (f x yStar : EReal) ≤ ⨆ y' ∈ B₂, (f x y' : EReal) :=
      le_iSup₂ (f := fun y' _ ↦ (f x y' : EReal)) yStar hyB
    have hinf : (⨅ x' ∈ B₁, (f x' y : EReal)) ≤ (f xStar y : EReal) :=
      iInf₂_le (f := fun x' _ ↦ (f x' y : EReal)) xStar hxB
    have hdiff_nn : (0 : EReal) ≤ (f x yStar : EReal) - (f xStar y : EReal) := by
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith [(hsad.2.2 x hx y hy).1, (hsad.2.2 x hx y hy).2]
    refine hdiff_nn.trans ?_
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add hsup (EReal.neg_le_neg_iff.mpr hinf)
  · have hsup_eq : (⨆ y' ∈ B₂, (f xStar y' : EReal)) = (f xStar yStar : EReal) :=
      le_antisymm (iSup₂_le fun y' hy' ↦
        EReal.coe_le_coe_iff.mpr (hsad.2.2 xStar hsad.1 y' (hB₂ hy')).1)
        (le_iSup₂ (f := fun y' _ ↦ (f xStar y' : EReal)) yStar hyB)
    have hinf_eq : (⨅ x' ∈ B₁, (f x' yStar : EReal)) = (f xStar yStar : EReal) :=
      le_antisymm (iInf₂_le (f := fun x' _ ↦ (f x' yStar : EReal)) xStar hxB)
        (le_iInf₂ fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hsad.2.2 x' (hB₁ hx') yStar hsad.2.1).2)
    rw [partialGap_apply, hsup_eq, hinf_eq, ← EReal.coe_sub, sub_self, EReal.coe_zero]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Lemma 2.4(ii)**: if `(xBar, yBar) ∈
int(B₁) × int(B₂)` satisfies `G^f_{B₁ × B₂}(xBar, yBar) = 0`, with `f(xBar, ·)` concave on `Y`
and `f(·, yBar)` convex on `X`, then `(xBar, yBar)` is a saddle point of `f` on `X × Y`. -/
theorem isSaddlePoint_of_mem_interior_of_partialGap_eq_zero {X : Set H₁} {Y : Set H₂}
    {B₁ : Set H₁} {B₂ : Set H₂} (hB₁ : B₁ ⊆ X) (hB₂ : B₂ ⊆ Y)
    {f : H₁ → H₂ → ℝ} {xBar : H₁} {yBar : H₂}
    (hx_int : xBar ∈ interior B₁) (hy_int : yBar ∈ interior B₂)
    (hf_x : ConvexOn ℝ X (fun x ↦ f x yBar)) (hf_y : ConcaveOn ℝ Y (fun y ↦ f xBar y))
    (hgap : partialGap f B₁ B₂ xBar yBar = 0) :
    IsSaddlePoint f X Y xBar yBar := by
  have hxB : xBar ∈ B₁ := interior_subset hx_int
  have hyB : yBar ∈ B₂ := interior_subset hy_int
  have hxX : xBar ∈ X := hB₁ hxB
  have hyY : yBar ∈ Y := hB₂ hyB
  set S : EReal := ⨆ y' ∈ B₂, (f xBar y' : EReal)
  set I : EReal := ⨅ x' ∈ B₁, (f x' yBar : EReal)
  have hS_ge : (f xBar yBar : EReal) ≤ S :=
    le_iSup₂ (f := fun y' _ ↦ (f xBar y' : EReal)) yBar hyB
  have hI_le : I ≤ (f xBar yBar : EReal) :=
    iInf₂_le (f := fun x' _ ↦ (f x' yBar : EReal)) xBar hxB
  have hS_bot : S ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hS_ge
  have hI_top : I ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hI_le
  have hSI : S - I = 0 := by simpa only [partialGap_apply] using hgap
  have hS_top : S ≠ ⊤ := fun hSt ↦ by
    rw [hSt] at hSI
    rcases eq_or_ne I ⊥ with hIb | hIb
    · rw [hIb] at hSI; simp at hSI
    · have hneg : (-I : EReal) ≠ ⊥ := by simp [hI_top]
      rw [sub_eq_add_neg, EReal.top_add_of_ne_bot hneg] at hSI
      exact EReal.top_ne_zero hSI
  have hI_bot : I ≠ ⊥ := fun hIb ↦ by
    rw [hIb] at hSI
    rw [sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot hS_bot] at hSI
    exact EReal.top_ne_zero hSI
  have hS_eq_I : S.toReal = I.toReal := by
    have hcoe : ((S.toReal - I.toReal : ℝ) : EReal) = 0 := by
      rw [EReal.coe_sub, EReal.coe_toReal hS_top hS_bot, EReal.coe_toReal hI_top hI_bot, hSI]
    exact sub_eq_zero.mp (EReal.coe_eq_zero.mp hcoe)
  have hS_eq_f : S.toReal = f xBar yBar := by
    have h1 := EReal.toReal_le_toReal hS_ge (EReal.coe_ne_bot _) hS_top
    have h2 := EReal.toReal_le_toReal hI_le hI_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at h1 h2
    linarith
  have hI_eq_f : I.toReal = f xBar yBar := hS_eq_I.symm.trans hS_eq_f
  refine isSaddlePoint_iff.mpr ⟨hxX, hyY, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · have ht1 : Tendsto (fun ε : ℝ ↦ yBar + ε • (y - yBar)) (𝓝 (0 : ℝ)) (𝓝 yBar) := by
      simpa only [id_eq, zero_smul, add_zero] using
        (tendsto_const_nhds (x := yBar)).add
          (((continuous_id : Continuous (fun ε : ℝ ↦ ε)).tendsto (0 : ℝ)).smul_const (y - yBar))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ht1 (isOpen_interior.mem_nhds hy_int))
    set ε : ℝ := min (1 / 2) (δ / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ)
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hyεB : yBar + ε • (y - yBar) ∈ B₂ := interior_subset <| hball <| by
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hε0.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hconv_pt : yBar + ε • (y - yBar) = (1 - ε) • yBar + ε • y := by module
    have hconc := hf_y.2 hyY hy (sub_nonneg.mpr hε1) hε0.le (sub_add_cancel 1 ε)
    rw [← hconv_pt] at hconc
    have hle_S : (f xBar (yBar + ε • (y - yBar)) : EReal) ≤ S :=
      le_iSup₂ (f := fun y' _ ↦ (f xBar y' : EReal)) (yBar + ε • (y - yBar)) hyεB
    have hle_S_real := EReal.toReal_le_toReal hle_S (EReal.coe_ne_bot _) hS_top
    rw [EReal.toReal_coe, hS_eq_f] at hle_S_real
    simp only [smul_eq_mul] at hconc
    nlinarith
  · have ht1 : Tendsto (fun ε : ℝ ↦ xBar + ε • (x - xBar)) (𝓝 (0 : ℝ)) (𝓝 xBar) := by
      simpa only [id_eq, zero_smul, add_zero] using
        (tendsto_const_nhds (x := xBar)).add
          (((continuous_id : Continuous (fun ε : ℝ ↦ ε)).tendsto (0 : ℝ)).smul_const (x - xBar))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ht1 (isOpen_interior.mem_nhds hx_int))
    set ε : ℝ := min (1 / 2) (δ / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ)
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hxεB : xBar + ε • (x - xBar) ∈ B₁ := interior_subset <| hball <| by
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hε0.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hconv_pt : xBar + ε • (x - xBar) = (1 - ε) • xBar + ε • x := by module
    have hconv := hf_x.2 hxX hx (sub_nonneg.mpr hε1) hε0.le (sub_add_cancel 1 ε)
    rw [← hconv_pt] at hconv
    have hI_le_pt : I ≤ (f (xBar + ε • (x - xBar)) yBar : EReal) :=
      iInf₂_le (f := fun x' _ ↦ (f x' yBar : EReal)) (xBar + ε • (x - xBar)) hxεB
    have hI_le_real := EReal.toReal_le_toReal hI_le_pt hI_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe, hI_eq_f] at hI_le_real
    simp only [smul_eq_mul] at hconv
    nlinarith

/-- **Lemma 2.4(iii)**: if `(xSeq, ySeq)` is a
bounded sequence in `X × Y` satisfying `G^f_{X × Y}(x^k, y^k) ≤ t_k` eventually with
`limsup t_k ≤ 0` in `EReal`, then `(xSeq, ySeq)` has a weak sequential cluster point and every
weak sequential cluster point is a saddle point of `f`. -/
theorem isSaddlePoint_of_isWeakSeqClusterPoint_of_partialGap_le {X : Set H₁} {Y : Set H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f : H₁ → H₂ → ℝ}
    (hf_x : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y) ∧ LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hf_y : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y) ∧ LowerSemicontinuousOn (fun y ↦ -f x y) Y)
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} (hx_mem : ∀ n, xSeq n ∈ X) (hy_mem : ∀ n, ySeq n ∈ Y)
    (hx_bdd : IsBounded (range xSeq)) (hy_bdd : IsBounded (range ySeq))
    {t : ℕ → ℝ} (hgap : ∀ᶠ k in atTop, partialGap f X Y (xSeq k) (ySeq k) ≤ (t k : EReal))
    (ht : Filter.limsup (fun k ↦ (t k : EReal)) atTop ≤ 0) :
    (∃ xBar yBar, IsWeakSeqClusterPoint xSeq ySeq xBar yBar) ∧
      ∀ xBar yBar, IsWeakSeqClusterPoint xSeq ySeq xBar yBar → IsSaddlePoint f X Y xBar yBar := by
  refine exists_isWeakSeqClusterPoint_and_isSaddlePoint_of_limsup_nonpos
    hX_closed hX_conv hY_closed hY_conv hf_x hf_y hx_mem hy_mem hx_bdd hy_bdd fun x hx y hy ↦ ?_
  refine (limsup_le_limsup ?_).trans ht
  filter_upwards [hgap] with k hk
  have hsup : (f (xSeq k) y : EReal) ≤ ⨆ y' ∈ Y, (f (xSeq k) y' : EReal) :=
    le_iSup₂ (f := fun y' _ ↦ (f (xSeq k) y' : EReal)) y hy
  have hinf : (⨅ x' ∈ X, (f x' (ySeq k) : EReal)) ≤ (f x (ySeq k) : EReal) :=
    iInf₂_le (f := fun x' _ ↦ (f x' (ySeq k) : EReal)) x hx
  have hdiff : ((f (xSeq k) y - f x (ySeq k) : ℝ) : EReal) ≤
      partialGap f X Y (xSeq k) (ySeq k) := by
    rw [partialGap_apply, EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add hsup (EReal.neg_le_neg_iff.mpr hinf)
  exact hdiff.trans hk

end WeakClusterAndGap

end Papers.arxiv_2305_17340
