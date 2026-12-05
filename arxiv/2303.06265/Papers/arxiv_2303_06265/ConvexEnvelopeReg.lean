module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v1 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2303_06265.Defs

import PaperLib.Analysis.Convex.SemiconvexSmooth
import PaperLib.Geometry.Convex.Epigraph.Recession
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convex Envelope Regularity, Coercivity, and Annulus Barriers (`arXiv:2303.06265v1`)

This file establishes four foundational analytic and geometric ingredients for Section 7 of
Azagra–Cappello–Hajłasz (`arXiv:2303.06265v1`):

1. **Convex-envelope regularity**: preservation of local quadratic symmetric second-difference
   bounds under taking the convex envelope of a continuous coercive function on $\mathbb{R}^n$,
   and the resulting $C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ regularity.
2. **Essential coercivity and line-free epigraphs**: equivalence between essential coercivity of a
   convex function $f : \mathbb{R}^n \to \mathbb{R}$ and the absence of affine lines in its
   epigraph (equivalently, its graph).
3. **Line-rigidity under finite-measure perturbation**: if the graph of a convex function $f$ on
   an open convex set $U \subseteq \mathbb{R}^n$ contains a line and another convex function $g$ on
   $U$ differs from $f$ on a set of finite Lebesgue measure, then $f = g$ on $U$.
4. **Smooth convex radial annulus barriers**: explicit $C^\infty$ convex barrier functions
   $\theta_k : (k - 2, k + 1) \to [0, \infty)$ vanishing precisely on $[k - 1, k]$ and blowing up
   at both endpoints.

## Main declarations

* `Papers.arxiv_2303_06265.convexEnvelope_eq_sInf_fin`: finite convex-combination infimum formula
  for `Papers.arxiv_2303_06265.convexEnvelope` of any function bounded below.
* `Papers.arxiv_2303_06265.isC11LocOn_convexEnvelope_and_second_diff`: preservation of local
  symmetric second-difference bounds and $C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ regularity of the
  convex envelope of a continuous coercive function.
* `Papers.arxiv_2303_06265.containsLine_epigraphOn_iff_containsLine_graphOn`: equivalence between
  the epigraph and the graph of a globally convex function containing an affine line.
* `Papers.arxiv_2303_06265.isEssentiallyCoercive_iff_not_containsLine_epigraph`: equivalence
  between essential coercivity of a convex function on $\mathbb{R}^n$ and its epigraph containing no
  line.
* `Papers.arxiv_2303_06265.eq_zero_of_convexOn_of_volume_ne_zero_lt_top`: one-dimensional rigidity
  of convex functions vanishing outside a set of finite Lebesgue measure.
* `Papers.arxiv_2303_06265.eqOn_of_containsLine_graphOn_of_volume_lt_top`: $n$-dimensional
  line-rigidity on an open convex set $U \subseteq \mathbb{R}^n$ under finite-measure perturbation.
* `Papers.arxiv_2303_06265.unitBarrier`, `Papers.arxiv_2303_06265.unitBarrier_def`,
  `Papers.arxiv_2303_06265.contDiffOn_unitBarrier`,
  `Papers.arxiv_2303_06265.convexOn_unitBarrier`,
  `Papers.arxiv_2303_06265.unitBarrier_nonneg`,
  `Papers.arxiv_2303_06265.unitBarrier_eq_zero_iff`,
  `Papers.arxiv_2303_06265.tendsto_unitBarrier_nhdsLT_one`: one-sided smooth convex barrier on
  $(-\infty, 1)$.
* `Papers.arxiv_2303_06265.annulusBarrier`, `Papers.arxiv_2303_06265.annulusBarrier_def`,
  `Papers.arxiv_2303_06265.contDiffOn_annulusBarrier`,
  `Papers.arxiv_2303_06265.convexOn_annulusBarrier`,
  `Papers.arxiv_2303_06265.annulusBarrier_nonneg`,
  `Papers.arxiv_2303_06265.annulusBarrier_eq_zero_iff`,
  `Papers.arxiv_2303_06265.tendsto_annulusBarrier_left`,
  `Papers.arxiv_2303_06265.tendsto_annulusBarrier_right`: smooth convex annulus barrier on
  $(k - 2, k + 1)$.

## Source correspondence

Formalized from `main.tex` (`arXiv:2303.06265v1`):
* Lemma `\label{regularity of convex envelope}` (Section 7, lines 840–855):
  `Papers.arxiv_2303_06265.isC11LocOn_convexEnvelope_and_second_diff`.
* Essential coercivity equivalence (Section 1, line 261):
  `Papers.arxiv_2303_06265.containsLine_epigraphOn_iff_containsLine_graphOn`,
  `Papers.arxiv_2303_06265.isEssentiallyCoercive_iff_not_containsLine_epigraph`.
* Line-rigidity for `(1) ⇒ (2)` in `\label{global theorem}` and
  `\label{global theorem for arbitrary U}` (Section 7, lines 833–834, 997):
  `Papers.arxiv_2303_06265.eq_zero_of_convexOn_of_volume_ne_zero_lt_top`,
  `Papers.arxiv_2303_06265.eqOn_of_containsLine_graphOn_of_volume_lt_top`.
* Smooth convex annulus barriers $\theta_k$ (Section 7, lines 862–867):
  `Papers.arxiv_2303_06265.unitBarrier`, `Papers.arxiv_2303_06265.annulusBarrier`,
  `Papers.arxiv_2303_06265.contDiffOn_annulusBarrier`,
  `Papers.arxiv_2303_06265.convexOn_annulusBarrier`,
  `Papers.arxiv_2303_06265.annulusBarrier_nonneg`,
  `Papers.arxiv_2303_06265.annulusBarrier_eq_zero_iff`,
  `Papers.arxiv_2303_06265.tendsto_annulusBarrier_left`,
  `Papers.arxiv_2303_06265.tendsto_annulusBarrier_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Convex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### 1. Convex Envelope Regularity -/

section ConvexEnvelopeRegularity

private def convexCombValues {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → ℝ) (x : E) : Set ℝ :=
  {y : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (z : Fin k → E),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = x ∧ ∑ i, w i * φ (z i) = y}

private lemma convexCombValues_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E → ℝ) (x : E) : (convexCombValues φ x).Nonempty :=
  ⟨φ x, 1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ zero_le_one,
    by rw [Fin.sum_univ_one], by rw [Fin.sum_univ_one, one_smul],
    by rw [Fin.sum_univ_one, one_mul]⟩

private lemma convexCombValues_bddBelow {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → ℝ} (hbdd : BddBelow (Set.range φ)) (x : E) : BddBelow (convexCombValues φ x) := by
  rcases hbdd with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rintro _ ⟨k, w, z, hw, hw1, -, rfl⟩
  calc
    m = (∑ i : Fin k, w i) * m := by rw [hw1, one_mul]
    _ = ∑ i : Fin k, w i * m := Finset.sum_mul ..
    _ ≤ ∑ i : Fin k, w i * φ (z i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm ⟨z i, rfl⟩) (hw i)

private lemma convexOn_sInf_convexCombValues {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → ℝ} (hbdd : BddBelow (Set.range φ)) :
    ConvexOn ℝ Set.univ (fun u ↦ sInf (convexCombValues φ u)) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨k₁, w₁, z₁, hw₁, hw₁1, hz₁, rfl⟩, hy₁⟩ :=
    exists_lt_of_csInf_lt (convexCombValues_nonempty φ u₁) (lt_add_of_pos_right _ hε)
  obtain ⟨_, ⟨k₂, w₂, z₂, hw₂, hw₂1, hz₂, rfl⟩, hy₂⟩ :=
    exists_lt_of_csInf_lt (convexCombValues_nonempty φ u₂) (lt_add_of_pos_right _ hε)
  let w : Fin (k₁ + k₂) → ℝ := Fin.append (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
  let z : Fin (k₁ + k₂) → E := Fin.append z₁ z₂
  have hmem : a * (∑ i, w₁ i * φ (z₁ i)) + b * (∑ j, w₂ j * φ (z₂ j)) ∈
      convexCombValues φ (a • u₁ + b • u₂) := by
    refine ⟨k₁ + k₂, w, z, fun i ↦ ?_, ?_, ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
      · rw [show w (Fin.castAdd k₂ i) = a * w₁ i from Fin.append_left _ _ i]
        exact mul_nonneg ha (hw₁ i)
      · rw [show w (Fin.natAdd k₁ j) = b * w₂ j from Fin.append_right _ _ j]
        exact mul_nonneg hb (hw₂ j)
    · rw [Fin.sum_univ_add]
      simp only [w, Fin.append_left, Fin.append_right, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
    · rw [Fin.sum_univ_add]
      simp only [w, z, Fin.append_left, Fin.append_right, mul_smul, ← Finset.smul_sum, hz₁, hz₂]
    · rw [Fin.sum_univ_add]
      simp only [w, z, Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]
  calc
    sInf (convexCombValues φ (a • u₁ + b • u₂))
      ≤ a * (∑ i, w₁ i * φ (z₁ i)) + b * (∑ j, w₂ j * φ (z₂ j)) :=
        csInf_le (convexCombValues_bddBelow hbdd _) hmem
    _ ≤ a * (sInf (convexCombValues φ u₁) + ε) + b * (sInf (convexCombValues φ u₂) + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁.le ha) (mul_le_mul_of_nonneg_left hy₂.le hb)
    _ = a * sInf (convexCombValues φ u₁) + b * sInf (convexCombValues φ u₂) + (a + b) * ε := by
        ring
    _ = a * sInf (convexCombValues φ u₁) + b * sInf (convexCombValues φ u₂) + ε := by
        rw [hab, one_mul]

/-- Finite convex-combination representation of `Papers.arxiv_2303_06265.convexEnvelope`: for any
function `φ : E → ℝ` bounded below on a real vector space `E`, `convexEnvelope φ x` equals the
infimum of finite convex combinations `∑ i, w i * φ (z i)` with `∑ i, w i • z i = x`. -/
theorem convexEnvelope_eq_sInf_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → ℝ} (hbdd : BddBelow (Set.range φ)) (x : E) :
    convexEnvelope φ x =
      sInf {y : ℝ | ∃ (k : ℕ) (w : Fin k → ℝ) (z : Fin k → E),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = x ∧ ∑ i, w i * φ (z i) = y} := by
  change convexEnvelope φ x = sInf (convexCombValues φ x)
  have hG_le : ∀ u : E, sInf (convexCombValues φ u) ≤ φ u := fun u ↦
    csInf_le (convexCombValues_bddBelow hbdd u)
      ⟨1, fun _ ↦ 1, fun _ ↦ u, fun _ ↦ zero_le_one, by rw [Fin.sum_univ_one],
        by rw [Fin.sum_univ_one, one_smul], by rw [Fin.sum_univ_one, one_mul]⟩
  refine le_antisymm ?_ (le_convexEnvelope (convexOn_sInf_convexCombValues hbdd) hG_le x)
  have hF_conv : ConvexOn ℝ Set.univ (convexEnvelope φ) := convexOn_convexEnvelope hbdd
  refine le_csInf (convexCombValues_nonempty φ x) ?_
  rintro _ ⟨k, w, z, hw, hw1, hzx, rfl⟩
  calc
    convexEnvelope φ x = convexEnvelope φ (∑ i : Fin k, w i • z i) := by rw [hzx]
    _ ≤ ∑ i : Fin k, w i * convexEnvelope φ (z i) := by
      simpa only [smul_eq_mul] using
        hF_conv.map_sum_le (fun i _ ↦ hw i) hw1 (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ i : Fin k, w i * φ (z i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (convexEnvelope_le_of_bddBelow hbdd (z i)) (hw i)

private lemma exists_global_lower_bound_of_tendsto_cocompact {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {φ : E → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : Tendsto φ (cocompact E) atTop) :
    ∃ m : ℝ, ∀ z : E, m ≤ φ z := by
  obtain ⟨R, hR⟩ := tendsto_cocompact_iff_norm_atTop.mp hφ_coerc (φ 0)
  have h0mem : (0 : E) ∈ closedBall (0 : E) (max R 0) := by simp
  obtain ⟨x_min, -, hx_min⟩ :=
    (isCompact_closedBall (0 : E) (max R 0)).exists_isMinOn ⟨0, h0mem⟩ hφ_cont.continuousOn
  refine ⟨φ x_min, fun z ↦ ?_⟩
  by_cases hz : ‖z‖ ≤ max R 0
  · exact hx_min (mem_closedBall_zero_iff.mpr hz)
  · push Not at hz
    exact (hx_min h0mem).trans (hR z ((le_max_left R 0).trans hz.le))

private lemma symm_second_diff_convexEnvelope {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : Tendsto φ (cocompact _) atTop)
    (hφ_diff : ∀ R > 0, ∃ C > 0, ∀ x ∈ ball 0 R, ∀ h ∈ ball 0 R,
      φ (x + h) + φ (x - h) - 2 * φ x ≤ C * ‖h‖ ^ 2) :
    ∀ R > 0, ∃ C' > 0, ∀ x ∈ ball 0 R, ∀ h ∈ ball 0 R,
      convexEnvelope φ (x + h) + convexEnvelope φ (x - h) - 2 * convexEnvelope φ x ≤
        C' * ‖h‖ ^ 2 := by
  classical
  obtain ⟨m, hm⟩ := exists_global_lower_bound_of_tendsto_cocompact hφ_cont hφ_coerc
  have hbdd : BddBelow (Set.range φ) := ⟨m, Set.forall_mem_range.mpr hm⟩
  have hF_conv : ConvexOn ℝ Set.univ (convexEnvelope φ) := convexOn_convexEnvelope hbdd
  have hF_le : ∀ z, convexEnvelope φ z ≤ φ z := convexEnvelope_le_of_bddBelow hbdd
  intro R hR
  obtain ⟨x_max, -, hx_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMaxOn
      ⟨0, mem_closedBall_self hR.le⟩ hφ_cont.continuousOn
  let M₀ : ℝ := φ x_max
  let M : ℝ := M₀ + 1
  have hMm_pos : 0 < M - m := by linarith [hm x_max]
  obtain ⟨R₀, hR₀⟩ := tendsto_cocompact_iff_norm_atTop.mp hφ_coerc (m + 2 * (M - m) + 1)
  let R₁ : ℝ := max R₀ (R + 1)
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (by linarith) (le_max_right R₀ (R + 1))
  let R₂ : ℝ := max R₁ (2 * R)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hφ_diff R₂ (lt_of_lt_of_le hR₁_pos (le_max_left _ _))
  refine ⟨2 * C₂, by positivity, fun x hx h hh ↦ ?_⟩
  have hx_norm : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hh_norm : ‖h‖ < R := mem_ball_zero_iff.mp hh
  have hFx_le : convexEnvelope φ x ≤ M₀ :=
    (hF_le x).trans (hx_max (mem_closedBall_zero_iff.mpr hx_norm.le))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min (δ / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hδ) zero_lt_one
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  have h2ε_le : 2 * ε ≤ δ := by linarith [min_le_left (δ / 2) 1]
  have hS_eq : convexEnvelope φ x = sInf (convexCombValues φ x) :=
    convexEnvelope_eq_sInf_fin hbdd x
  have hS_ne : (convexCombValues φ x).Nonempty :=
    ⟨φ x, 1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ zero_le_one, by simp, by simp, by simp⟩
  obtain ⟨_, ⟨k, w, z, hw, hw1, hzx, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt hS_ne (show sInf (convexCombValues φ x) < convexEnvelope φ x + ε by
      rw [← hS_eq]; linarith)
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ ‖z i‖ < R₁
  let J : Finset (Fin k) := Finset.univ.filter fun i ↦ ¬ ‖z i‖ < R₁
  have hIJ_sum : ∑ i ∈ I, w i + ∑ i ∈ J, w i = 1 := by
    rw [← hw1]; exact Finset.sum_filter_add_sum_filter_not Finset.univ _ w
  have hJ_bound : (∑ i ∈ J, w i) * (2 * (M - m) + 1) ≤ M - m := by
    calc
      (∑ i ∈ J, w i) * (2 * (M - m) + 1)
        = ∑ i ∈ J, w i * (2 * (M - m) + 1) := Finset.sum_mul ..
      _ ≤ ∑ i ∈ J, w i * (φ (z i) - m) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
        have hzi : R₁ ≤ ‖z i‖ := le_of_not_gt (Finset.mem_filter.mp hi).2
        linarith [hR₀ (z i) ((le_max_left R₀ (R + 1)).trans hzi)]
      _ ≤ ∑ i : Fin k, w i * (φ (z i) - m) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hw i) (sub_nonneg.mpr (hm (z i)))
      _ = (∑ i : Fin k, w i * φ (z i)) - (∑ i : Fin k, w i) * m := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (∑ i : Fin k, w i * φ (z i)) - m := by rw [hw1, one_mul]
      _ ≤ M - m := by linarith
  have hJ_lt : ∑ i ∈ J, w i < 1 / 2 := by nlinarith
  let Λ : ℝ := ∑ i ∈ I, w i
  have hΛ_gt : 1 / 2 < Λ := by dsimp [Λ]; linarith
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ_inv_lt : Λ⁻¹ < 2 := (inv_lt_comm₀ hΛ_pos two_pos).mpr (by rwa [← one_div])
  let hv : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ if i ∈ I then Λ⁻¹ • h else 0
  have hsum_hv : ∑ i : Fin k, w i • hv i = h := by
    have hite : ∀ i : Fin k, w i • hv i = if i ∈ I then (w i * Λ⁻¹) • h else 0 := fun i ↦ by
      by_cases hi : i ∈ I <;> simp [hv, hi, mul_smul]
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sum_smul, ← Finset.sum_mul]
    change (Λ * Λ⁻¹) • h = h
    rw [mul_inv_cancel₀ hΛ_pos.ne', one_smul]
  have hF_plus : convexEnvelope φ (x + h) ≤ ∑ i : Fin k, w i * φ (z i + hv i) := by
    have hsum : ∑ i : Fin k, w i • (z i + hv i) = x + h := by
      simp only [smul_add, Finset.sum_add_distrib, hzx, hsum_hv]
    rw [← hsum]
    exact (hF_conv.map_sum_le (fun i _ ↦ hw i) hw1 (fun _ _ ↦ mem_univ _)).trans
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hF_le _) (hw i))
  have hF_minus : convexEnvelope φ (x - h) ≤ ∑ i : Fin k, w i * φ (z i - hv i) := by
    have hsum : ∑ i : Fin k, w i • (z i - hv i) = x - h := by
      simp only [smul_sub, Finset.sum_sub_distrib, hzx, hsum_hv]
    rw [← hsum]
    exact (hF_conv.map_sum_le (fun i _ ↦ hw i) hw1 (fun _ _ ↦ mem_univ _)).trans
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hF_le _) (hw i))
  have hterm_le : ∀ i : Fin k,
      w i * (φ (z i + hv i) + φ (z i - hv i) - 2 * φ (z i)) ≤
        if i ∈ I then w i * (C₂ * (Λ⁻¹ * ‖h‖) ^ 2) else 0 := fun i ↦ by
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      have hzi_ball : z i ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₂ :=
        mem_ball_zero_iff.mpr ((Finset.mem_filter.mp hi).2.trans_le (le_max_left _ _))
      have hhvi_norm : ‖hv i‖ = Λ⁻¹ * ‖h‖ := by
        rw [show hv i = Λ⁻¹ • h by simp [hv, hi], norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hΛ_pos)]
      have hhvi_ball : hv i ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₂ := by
        rw [mem_ball_zero_iff, hhvi_norm]
        calc
          Λ⁻¹ * ‖h‖ ≤ 2 * ‖h‖ := mul_le_mul_of_nonneg_right hΛ_inv_lt.le (norm_nonneg h)
          _ < 2 * R := by linarith
          _ ≤ R₂ := le_max_right _ _
      have hstep := hC₂ (z i) hzi_ball (hv i) hhvi_ball
      rw [hhvi_norm] at hstep
      exact mul_le_mul_of_nonneg_left hstep (hw i)
    · simp only [hv, hi, ↓reduceIte, add_zero, sub_zero]; linarith
  have hsum_bound :
      ∑ i : Fin k, w i * (φ (z i + hv i) + φ (z i - hv i) - 2 * φ (z i)) ≤
        2 * C₂ * ‖h‖ ^ 2 := by
    calc
      ∑ i : Fin k, w i * (φ (z i + hv i) + φ (z i - hv i) - 2 * φ (z i))
        ≤ ∑ i : Fin k, (if i ∈ I then w i * (C₂ * (Λ⁻¹ * ‖h‖) ^ 2) else 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ∑ i ∈ I, w i * (C₂ * (Λ⁻¹ * ‖h‖) ^ 2) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
      _ = Λ * (C₂ * (Λ⁻¹ * ‖h‖) ^ 2) := by rw [← Finset.sum_mul]
      _ = Λ⁻¹ * C₂ * ‖h‖ ^ 2 := by field_simp [hΛ_pos.ne']
      _ ≤ 2 * C₂ * ‖h‖ ^ 2 := by nlinarith [mul_nonneg hC₂_pos.le (sq_nonneg ‖h‖)]
  have hsum_alg :
      ∑ i : Fin k, w i * (φ (z i + hv i) + φ (z i - hv i) - 2 * φ (z i)) =
        (∑ i : Fin k, w i * φ (z i + hv i)) + (∑ i : Fin k, w i * φ (z i - hv i)) -
          2 * ∑ i : Fin k, w i * φ (z i) := by
    have h2 : ∀ i : Fin k, w i * (2 * φ (z i)) = 2 * (w i * φ (z i)) := fun i ↦ by ring
    simp only [mul_sub, mul_add, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  linarith

private lemma isC11LocOn_of_convexOn_and_symm_second_diff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ R > 0, ∃ C' > 0, ∀ x ∈ ball 0 R, ∀ h ∈ ball 0 R,
      F (x + h) + F (x - h) - 2 * F x ≤ C' * ‖h‖ ^ 2) :
    IsC11LocOn Set.univ F := by
  have hF_cont : Continuous F := continuousOn_univ.mp (hF_conv.continuousOn isOpen_univ)
  have hloc : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∃ L : ℝ≥0,
      (∀ x ∈ ball x₀ 1, DifferentiableAt ℝ F x) ∧
      LipschitzOnWith L (fderiv ℝ F) (ball x₀ 1) := by
    intro x₀
    let R : ℝ := ‖x₀‖ + 5
    obtain ⟨C', hC'_pos, hC'⟩ := hF_diff R (by positivity)
    have hconc : ConvexOn ℝ (closedBall x₀ (2 * 1)) (fun x ↦ (C' / 2) * ‖x‖ ^ 2 - F x) := by
      refine convexOn_half_norm_sq_sub_of_symm_second_diff (convex_closedBall x₀ (2 * 1))
        hF_cont.continuousOn fun x h hx hplus _ ↦ ?_
      have hx_dist : ‖x - x₀‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
      have hplus_dist : ‖x + h - x₀‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hplus
      have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_ball_zero_iff]
        have := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at this; linarith
      have hh_ball : h ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_ball_zero_iff]
        have := norm_sub_le (x + h - x₀) (x - x₀)
        rw [show (x + h - x₀) - (x - x₀) = h by abel] at this
        linarith [norm_nonneg x₀]
      exact hC' x hx_ball h hh_ball
    have hconv0 : ConvexOn ℝ (closedBall x₀ (2 * 1)) (fun x ↦ F x + ((0 : ℝ) / 2) * ‖x‖ ^ 2) := by
      simpa using hF_conv.subset (subset_univ _) (convex_closedBall x₀ (2 * 1))
    obtain ⟨g, hgrad, hLip_g⟩ := exists_lipschitzOnWith_gradient_on_closedBall
      zero_lt_one le_rfl hC'_pos.le hF_cont.continuousOn hconv0 hconc
    refine ⟨⟨2 * 0 + 4 * C', by positivity⟩, fun x hx ↦
      (hgrad x (ball_subset_closedBall hx)).hasFDerivAt.differentiableAt, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hfx : fderiv ℝ F x = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g x) :=
      (hgrad x (ball_subset_closedBall hx)).hasFDerivAt.fderiv
    have hfy : fderiv ℝ F y = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (g y) :=
      (hgrad y (ball_subset_closedBall hy)).hasFDerivAt.fderiv
    rw [hfx, hfy, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).isometry.dist_eq]
    exact hLip_g.dist_le_mul x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
  have hF_diff_all : Differentiable ℝ F := fun x₀ ↦ by
    obtain ⟨_, hdiff, _⟩ := hloc x₀; exact hdiff x₀ (mem_ball_self zero_lt_one)
  have hF_fd_cont : Continuous (fderiv ℝ F) := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    obtain ⟨_, _, hLip⟩ := hloc x₀
    exact hLip.continuousOn.continuousAt (ball_mem_nhds x₀ zero_lt_one)
  refine ⟨isOpen_univ, (contDiff_one_iff_fderiv.mpr ⟨hF_diff_all, hF_fd_cont⟩).contDiffOn,
    fun x₀ _ ↦ ?_⟩
  obtain ⟨L, _, hLip⟩ := hloc x₀
  exact ⟨1, zero_lt_one, subset_univ _, L, hLip⟩

/-- **Regularity of the convex envelope**: if `φ : ℝⁿ → ℝ` is continuous, coercive, and satisfies
a local quadratic symmetric second-difference upper bound, then `convexEnvelope φ` satisfies a
local quadratic symmetric second-difference upper bound and is of class
$C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$. -/
theorem isC11LocOn_convexEnvelope_and_second_diff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : Filter.Tendsto φ (Filter.cocompact _) Filter.atTop)
    (hφ_diff : ∀ R > 0, ∃ C > 0, ∀ x ∈ Metric.ball 0 R, ∀ h ∈ Metric.ball 0 R,
      φ (x + h) + φ (x - h) - 2 * φ x ≤ C * ‖h‖ ^ 2) :
    (∀ R > 0, ∃ C' > 0, ∀ x ∈ Metric.ball 0 R, ∀ h ∈ Metric.ball 0 R,
      convexEnvelope φ (x + h) + convexEnvelope φ (x - h) - 2 * convexEnvelope φ x ≤
        C' * ‖h‖ ^ 2) ∧
    IsC11LocOn Set.univ (convexEnvelope φ) := by
  obtain ⟨m, hm⟩ := exists_global_lower_bound_of_tendsto_cocompact hφ_cont hφ_coerc
  have hF_conv : ConvexOn ℝ Set.univ (convexEnvelope φ) :=
    convexOn_convexEnvelope ⟨m, Set.forall_mem_range.mpr hm⟩
  have hF_diff := symm_second_diff_convexEnvelope hφ_cont hφ_coerc hφ_diff
  exact ⟨hF_diff, isC11LocOn_of_convexOn_and_symm_second_diff hF_conv hF_diff⟩

end ConvexEnvelopeRegularity

/-! ### 2. Essential Coercivity and Line-Free Epigraphs -/

section EssentialCoercivityAndLines

private lemma eq_const_of_convexOn_univ_of_bddAbove {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {M : ℝ} (hM : ∀ t : ℝ, φ t ≤ M) (t₁ t₂ : ℝ) : φ t₁ = φ t₂ := by
  have hle : ∀ a b : ℝ, φ a ≤ φ b := fun a b ↦ by
    by_contra hlt; push Not at hlt
    have hdiff_pos : 0 < φ a - φ b := sub_pos.mpr hlt
    let s : ℝ := max 1 ((M - φ b) / (φ a - φ b) + 1)
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1s_pos : 0 < 1 + s := by linarith
    have hcvx := hφ.2 (mem_univ b) (mem_univ (a + s * (a - b)))
      (div_nonneg hs_pos.le h1s_pos.le) (div_nonneg zero_le_one h1s_pos.le)
      (by field_simp [h1s_pos.ne']; ring)
    simp only [smul_eq_mul] at hcvx
    rw [show (s / (1 + s)) * b + (1 / (1 + s)) * (a + s * (a - b)) = a by
      field_simp [h1s_pos.ne']; ring] at hcvx
    have hstep : φ a ≤ (s / (1 + s)) * φ b + (1 / (1 + s)) * M :=
      hcvx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM _)
        (div_nonneg zero_le_one h1s_pos.le)))
    have hmul : (1 + s) * φ a ≤ s * φ b + M := by
      have := mul_le_mul_of_nonneg_left hstep h1s_pos.le
      have h1 : (1 + s) * ((s / (1 + s)) * φ b + (1 / (1 + s)) * M) = s * φ b + M := by
        field_simp [h1s_pos.ne']
      linarith
    have hlt2 : M - φ b < s * (φ a - φ b) :=
      (div_lt_iff₀ hdiff_pos).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    linarith
  exact le_antisymm (hle t₁ t₂) (hle t₂ t₁)

/-- For a globally convex function `f : E → ℝ` on a real vector space `E`, its epigraph contains an
affine line if and only if its graph contains an affine line. -/
theorem containsLine_epigraphOn_iff_containsLine_graphOn
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ContainsLine (epigraphOn Set.univ f) ↔ ContainsLine (graphOn Set.univ f) := by
  constructor
  · rintro ⟨p₀, w, hw, hline⟩
    let x₀ : E := p₀.fst; let y₀ : ℝ := p₀.snd; let v : E := w.fst; let a : ℝ := w.snd
    have hle : ∀ t : ℝ, f (x₀ + t • v) ≤ y₀ + t * a := fun t ↦ by
      simpa [x₀, y₀, v, a, smul_eq_mul] using (hline t).2
    let φ : ℝ → ℝ := fun t ↦ f (x₀ + t • v) - (y₀ + t * a)
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ c d hc hd hcd ↦ ?_⟩
      have hx : x₀ + (c * t₁ + d * t₂) • v = c • (x₀ + t₁ • v) + d • (x₀ + t₂ • v) := by
        calc
          x₀ + (c * t₁ + d * t₂) • v = (c + d) • x₀ + (c * t₁ + d * t₂) • v := by
            rw [hcd, one_smul]
          _ = c • (x₀ + t₁ • v) + d • (x₀ + t₂ • v) := by module
      have hf' := hf.2 (mem_univ (x₀ + t₁ • v)) (mem_univ (x₀ + t₂ • v)) hc hd hcd
      simp only [smul_eq_mul] at hf' ⊢
      dsimp [φ]; rw [hx]
      have hlin : y₀ + (c * t₁ + d * t₂) * a = c * (y₀ + t₁ * a) + d * (y₀ + t₂ * a) := by
        calc
          y₀ + (c * t₁ + d * t₂) * a = (c + d) * y₀ + (c * t₁ + d * t₂) * a := by
            rw [hcd, one_mul]
          _ = c * (y₀ + t₁ * a) + d * (y₀ + t₂ * a) := by ring
      linarith
    have hφ_const : ∀ t : ℝ, φ t = φ 0 := fun t ↦
      eq_const_of_convexOn_univ_of_bddAbove hφ_conv (fun s ↦ sub_nonpos.mpr (hle s)) t 0
    refine ⟨WithLp.toLp 2 (x₀, f x₀), w, hw, fun t ↦ ⟨mem_univ _, ?_⟩⟩
    have ht := hφ_const t
    simp only [φ, zero_smul, add_zero, zero_mul] at ht
    change f x₀ + t * a = f (x₀ + t • v)
    linarith
  · rintro ⟨p₀, w, hw, hline⟩
    exact ⟨p₀, w, hw, fun t ↦ graphOn_subset_epigraphOn Set.univ f (hline t)⟩

private lemma not_containsLine_epigraph_of_isEssentiallyCoercive {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsEssentiallyCoercive f) :
    ¬ ContainsLine (epigraphOn Set.univ f) := by
  rintro ⟨p₀, w, hw, hline⟩
  rcases hf with ⟨ℓ, hℓ⟩
  let x₀ := p₀.fst; let y₀ := p₀.snd; let v := w.fst; let a := w.snd
  have hle : ∀ t : ℝ, f (x₀ + t • v) ≤ y₀ + t * a := fun t ↦ by
    simpa [x₀, y₀, v, a, smul_eq_mul] using (hline t).2
  have hv_ne : v ≠ 0 := by
    intro hv0
    have ha_ne : a ≠ 0 := fun ha0 ↦ hw (WithLp.ofLp_injective 2 (Prod.ext hv0 ha0))
    have hbad := hle ((f x₀ - y₀ - 1) / a)
    rw [hv0, smul_zero, add_zero, div_mul_cancel₀ _ ha_ne] at hbad; linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let s : ℝ := if a - ℓ v ≤ 0 then 1 else -1
  have hs_abs : |s| = 1 := by by_cases h : a - ℓ v ≤ 0 <;> simp [s, h]
  have hs_mul : s * (a - ℓ v) ≤ 0 := by
    by_cases h : a - ℓ v ≤ 0
    · simp [s, h]
    · push Not at h; simp only [s, not_le.mpr h, ↓reduceIte]; linarith
  obtain ⟨R, hR⟩ := tendsto_cocompact_iff_norm_atTop.mp hℓ (y₀ - ℓ x₀ + 1)
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖v‖
  have ht_nonneg : 0 ≤ t := div_nonneg (by linarith [le_max_right R 0, norm_nonneg x₀]) hv_pos.le
  let z := x₀ + (t * s) • v
  have hz_norm : R ≤ ‖z‖ := by
    have h1 : ‖(t * s) • v‖ - ‖x₀‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le ((t * s) • v) (-x₀)
      rw [sub_neg_eq_add, add_comm, norm_neg] at this; exact this
    have hts : ‖(t * s) • v‖ = max R 0 + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nonneg, hs_abs, mul_one,
        div_mul_cancel₀ _ hv_pos.ne']
    linarith [le_max_left R 0]
  have hlow : y₀ - ℓ x₀ + 1 ≤ f z - ℓ z := hR z hz_norm
  have hhigh : f z - ℓ z ≤ y₀ - ℓ x₀ := by
    have hz_le := hle (t * s)
    have hℓz : ℓ z = ℓ x₀ + (t * s) * ℓ v := by simp [z, map_add, map_smul, smul_eq_mul]
    have hts_nonpos : (t * s) * (a - ℓ v) ≤ 0 := by
      rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos ht_nonneg hs_mul
    linarith
  linarith

private lemma isClosed_recessionCone_of_isClosed {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set F} (hK : IsClosed K) :
    IsClosed (Set.recessionCone ℝ K : Set F) := by
  have hEq : (Set.recessionCone ℝ K : Set F) =
      ⋂ (p : F) (_ : p ∈ K) (t : ℝ) (_ : 0 ≤ t), {w : F | p + t • w ∈ K} := by
    ext w; simp only [SetLike.mem_coe, Set.mem_recessionCone, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hEq]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun t ↦
    isClosed_iInter fun _ ↦ hK.preimage (continuous_const.add (continuous_const.smul continuous_id))

private lemma isEssentiallyCoercive_of_not_containsLine_epigraph {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hnotline : ¬ ContainsLine (epigraphOn Set.univ f)) :
    IsEssentiallyCoercive f := by
  have hf_cont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  set K : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := epigraphOn Set.univ f
  have hK_closed : IsClosed K := isClosed_epigraphOn_univ hf_cont
  have hK_conv : Convex ℝ K := convex_epigraphOn hf
  set C : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    (Set.recessionCone ℝ K : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
  let e_vert : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (0, 1)
  have he_mem : e_vert ∈ C := Set.mem_recessionCone.mpr fun p hp t ht ↦ by
    refine ⟨mem_univ _, ?_⟩
    change f (p.fst + t • (0 : EuclideanSpace ℝ (Fin n))) ≤ p.snd + t * 1
    rw [smul_zero, add_zero, mul_one]
    exact hp.2.trans (le_add_of_nonneg_right ht)
  have he_ne : e_vert ≠ 0 := fun h0 ↦ by
    have : (e_vert.snd : ℝ) = 0 := by rw [h0]; rfl
    norm_num [e_vert] at this
  have hC_ne : C ≠ {0} := fun h0 ↦ he_ne (by simpa [h0] using he_mem)
  have hC_pointed : C ∩ -C = {0} := by
    refine subset_antisymm ?_ (Set.singleton_subset_iff.mpr ?_)
    · rintro w ⟨hw, hnw⟩
      rw [Set.mem_singleton_iff]; by_contra hw0; apply hnotline
      have hw_lin : w ∈ linealitySpace K := mem_linealitySpace.mpr ⟨hw, hnw⟩
      exact ⟨WithLp.toLp 2 (0, f 0), w, hw0,
        mem_linealitySpace_iff_forall.mp hw_lin _ ⟨mem_univ _, le_rfl⟩⟩
    · refine ⟨(Set.recessionCone ℝ K).zero_mem, ?_⟩
      change -(0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) ∈ Set.recessionCone ℝ K
      rw [neg_zero]; exact (Set.recessionCone ℝ K).zero_mem
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb _ ↦
    (Set.recessionCone ℝ K).add_mem (PointedCone.smul_mem _ ha hx) (PointedCone.smul_mem _ hb hy)
  obtain ⟨n₀, -, hn₀_pos⟩ :=
    exists_mem_intrinsicInterior_inter_intrinsicInterior_dualCone
      (⊤ : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
      (isClosed_recessionCone_of_isClosed hK_closed) hC_conv
      (fun _ _ ↦ trivial) (fun c hc t ht ↦ PointedCone.smul_mem (Set.recessionCone ℝ K) ht hc)
      hC_ne hC_pointed
  let v₀ : EuclideanSpace ℝ (Fin n) := n₀.fst
  let c₀ : ℝ := n₀.snd
  have hc₀_pos : 0 < c₀ := by
    have h := hn₀_pos e_vert he_mem he_ne
    rw [WithLp.prod_inner_apply] at h; simpa [e_vert, c₀] using h
  let ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := -(c₀⁻¹) • (innerSL ℝ v₀).toLinearMap
  refine ⟨ℓ, ?_⟩
  rw [tendsto_cocompact_iff_norm_atTop]
  by_contra hnot; push Not at hnot; rcases hnot with ⟨M, hM⟩
  choose x hx_norm hx_lt using fun k : ℕ ↦ hM ((k : ℝ) + 1)
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (0, f 0)
  have hp₀ : p₀ ∈ K := ⟨mem_univ _, le_rfl⟩
  let p : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := fun k ↦ WithLp.toLp 2 (x k, f (x k))
  have hnorm_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖p k - p₀‖ := fun k ↦ by
    have hsq : ‖p k - p₀‖ ^ 2 = ‖x k‖ ^ 2 + ‖f (x k) - f 0‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p, p₀]
    exact (hx_norm k).trans
      (by nlinarith [sq_nonneg ‖f (x k) - f 0‖, norm_nonneg (x k), norm_nonneg (p k - p₀)])
  let u : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := fun k ↦ ‖p k - p₀‖⁻¹ • (p k - p₀)
  have hu_sphere : ∀ k : ℕ, u k ∈ sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) 1 :=
    fun k ↦ by
      have hpos : 0 < ‖p k - p₀‖ := lt_of_lt_of_le (by positivity) (hnorm_ge k)
      rw [mem_sphere, dist_zero_right]; dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨w, hwSphere, φ_sub, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) 1).isSeqCompact hu_sphere
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hwSphere
  have hw_rec : w ∈ C := by
    refine mem_recessionCone_of_ray_mem hK_conv hK_closed hp₀ fun t ht ↦ ?_
    refine hK_closed.mem_of_tendsto (tendsto_const_nhds.add (hφ_tend.const_smul t)) ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil t)] with k hk
    have htk : t ≤ ‖p (φ_sub k) - p₀‖ := by
      have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
      have h2 : (Nat.ceil t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h3 : (k : ℝ) ≤ (φ_sub k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      linarith [hnorm_ge (φ_sub k)]
    have hpos : 0 < ‖p (φ_sub k) - p₀‖ := lt_of_lt_of_le (by positivity) (hnorm_ge (φ_sub k))
    let α : ℝ := t / ‖p (φ_sub k) - p₀‖
    change p₀ + t • u (φ_sub k) ∈ K
    rw [show p₀ + t • u (φ_sub k) = (1 - α) • p₀ + α • p (φ_sub k) by
      dsimp [u, α]; rw [smul_smul, div_eq_mul_inv]; module]
    exact hK_conv hp₀ ⟨mem_univ _, le_rfl⟩ (by linarith [(div_le_one hpos).mpr htk])
      (div_nonneg ht hpos.le) (by ring)
  have hpos_inner : 0 < ⟪n₀, w⟫_ℝ := hn₀_pos w hw_rec hw_ne
  let B : ℝ := max (c₀ * (M - f 0)) 0
  have hinner_le : ∀ k : ℕ, ⟪n₀, u (φ_sub k)⟫_ℝ ≤ B / ((k : ℝ) + 1) := fun k ↦ by
    have hpos : 0 < ‖p (φ_sub k) - p₀‖ := lt_of_lt_of_le (by positivity) (hnorm_ge (φ_sub k))
    have hinner_pk : ⟪n₀, p (φ_sub k) - p₀⟫_ℝ =
        c₀ * (f (x (φ_sub k)) - ℓ (x (φ_sub k)) - f 0) := by
      rw [WithLp.prod_inner_apply]
      have hsub1 : (WithLp.ofLp (p (φ_sub k) - p₀)).1 = x (φ_sub k) := by simp [p, p₀]
      have hsub2 : (WithLp.ofLp (p (φ_sub k) - p₀)).2 = f (x (φ_sub k)) - f 0 := by simp [p, p₀]
      rw [hsub1, hsub2, real_inner_eq_re_inner]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real, ℓ, v₀, c₀,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        smul_eq_mul, neg_mul, sub_neg_eq_add]
      change ⟪n₀.fst, x (φ_sub k)⟫_ℝ + (f (x (φ_sub k)) - f 0) * n₀.snd =
        n₀.snd * (f (x (φ_sub k)) + n₀.snd⁻¹ * ⟪n₀.fst, x (φ_sub k)⟫_ℝ - f 0)
      have hc0 : n₀.snd ≠ 0 := hc₀_pos.ne'
      field_simp [hc0]
      ring
    have hbound : ⟪n₀, p (φ_sub k) - p₀⟫_ℝ ≤ B := by
      rw [hinner_pk]
      exact (mul_le_mul_of_nonneg_left (by linarith [hx_lt (φ_sub k)]) hc₀_pos.le).trans
        (le_max_left _ _)
    rw [show ⟪n₀, u (φ_sub k)⟫_ℝ = ⟪n₀, p (φ_sub k) - p₀⟫_ℝ / ‖p (φ_sub k) - p₀‖ by
      change ⟪n₀, ‖p (φ_sub k) - p₀‖⁻¹ • (p (φ_sub k) - p₀)⟫_ℝ = _
      rw [real_inner_smul_right, div_eq_inv_mul]]
    have hk1 : (k : ℝ) + 1 ≤ ‖p (φ_sub k) - p₀‖ := by
      have h3 : (k : ℝ) ≤ (φ_sub k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      linarith [hnorm_ge (φ_sub k)]
    exact (div_le_div_of_nonneg_right hbound hpos.le).trans
      (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hk1)
  have htend_rhs : Tendsto (fun k : ℕ ↦ B / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hle0 : ⟪n₀, w⟫_ℝ ≤ 0 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.inner hφ_tend) htend_rhs
      (Eventually.of_forall hinner_le)
  linarith

/-- **Essential coercivity vs. line-free epigraph**: a convex function `f : ℝⁿ → ℝ` is essentially
coercive if and only if its epigraph in `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)` contains no
affine line. -/
theorem isEssentiallyCoercive_iff_not_containsLine_epigraph {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsEssentiallyCoercive f ↔ ¬ ContainsLine (epigraphOn Set.univ f) :=
  ⟨not_containsLine_epigraph_of_isEssentiallyCoercive,
    isEssentiallyCoercive_of_not_containsLine_epigraph hf⟩

end EssentialCoercivityAndLines

/-! ### 3. Line-Rigidity for Convex Functions Differing on Finite Measure -/

section LineRigidity

/-- One-dimensional rigidity of convex functions: if `f : ℝ → ℝ` is convex on `ℝ` and the set
`{t : ℝ | f t ≠ 0}` has finite Lebesgue measure, then `f` is identically zero. -/
theorem eq_zero_of_convexOn_of_volume_ne_zero_lt_top {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hmeas : volume {t : ℝ | f t ≠ 0} < ⊤) : ∀ t : ℝ, f t = 0 := by
  have hex_gt : ∀ a : ℝ, ∃ t : ℝ, a < t ∧ f t = 0 := fun a ↦ by
    by_contra h; push Not at h
    have hinf : volume (Set.Ioi a) ≤ volume {t : ℝ | f t ≠ 0} := measure_mono fun t ht ↦ h t ht
    rw [Real.volume_Ioi] at hinf; exact not_lt_of_ge hinf hmeas
  have hex_lt : ∀ a : ℝ, ∃ t : ℝ, t < a ∧ f t = 0 := fun a ↦ by
    by_contra h; push Not at h
    have hinf : volume (Set.Iio a) ≤ volume {t : ℝ | f t ≠ 0} := measure_mono fun t ht ↦ h t ht
    rw [Real.volume_Iio] at hinf; exact not_lt_of_ge hinf hmeas
  intro t₀
  rcases lt_trichotomy (f t₀) 0 with hneg | hzero | hpos
  · obtain ⟨t₂, ht₀₂, hft₂⟩ := hex_gt t₀
    have hsub : Set.Ioi t₂ ⊆ {t : ℝ | f t ≠ 0} := fun t ht ↦ by
      have ht' : t₂ < t := Set.mem_Ioi.mp ht
      have ht₀t : 0 < t - t₀ := by linarith
      let a : ℝ := (t - t₂) / (t - t₀)
      let b : ℝ := (t₂ - t₀) / (t - t₀)
      have hb_pos : 0 < b := div_pos (sub_pos.mpr ht₀₂) ht₀t
      have hcvx := hf.2 (mem_univ t₀) (mem_univ t) (div_nonneg (sub_nonneg.mpr ht'.le) ht₀t.le)
        hb_pos.le (by dsimp [b]; field_simp [ht₀t.ne']; ring)
      simp only [smul_eq_mul] at hcvx
      rw [show (t - t₂) / (t - t₀) * t₀ + b * t = t₂ by dsimp [b]; field_simp [ht₀t.ne']; ring,
        hft₂] at hcvx
      have hbf_pos : 0 < b * f t := by
        have ha_pos : 0 < (t - t₂) / (t - t₀) := div_pos (sub_pos.mpr ht') ht₀t
        nlinarith
      exact (pos_of_mul_pos_right hbf_pos hb_pos.le).ne'
    have hinf : volume (Set.Ioi t₂) ≤ volume {t : ℝ | f t ≠ 0} := measure_mono hsub
    rw [Real.volume_Ioi] at hinf; exact absurd hmeas (not_lt_of_ge hinf)
  · exact hzero
  · obtain ⟨t₁, ht₁₀, hft₁⟩ := hex_lt t₀
    obtain ⟨t₂, ht₀₂, hft₂⟩ := hex_gt t₀
    have ht₁₂ : 0 < t₂ - t₁ := by linarith
    have hcvx := hf.2 (mem_univ t₁) (mem_univ t₂) (div_nonneg (sub_nonneg.mpr ht₀₂.le) ht₁₂.le)
      (div_nonneg (sub_nonneg.mpr ht₁₀.le) ht₁₂.le) (by field_simp [ht₁₂.ne']; ring)
    simp only [smul_eq_mul] at hcvx
    rw [show (t₂ - t₀) / (t₂ - t₁) * t₁ + (t₀ - t₁) / (t₂ - t₁) * t₂ = t₀ by
      field_simp [ht₁₂.ne']; ring, hft₁, hft₂] at hcvx
    linarith

private lemma line_translation_mem_and_affine {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f)
    {x₀ v : EuclideanSpace ℝ (Fin n)} {y₀ a : ℝ}
    (hline_U : ∀ s : ℝ, x₀ + s • v ∈ U)
    (hline_f : ∀ s : ℝ, f (x₀ + s • v) = y₀ + s * a) :
    (∀ x ∈ U, ∀ t : ℝ, x + t • v ∈ U) ∧
    (∀ x ∈ U, ∀ t : ℝ, f (x + t • v) = f x + t * a) := by
  have hf_cont : ContinuousOn f U := hf.continuousOn hU_open
  have hmem_and_le : ∀ x ∈ U, ∀ t : ℝ, x + t • v ∈ U ∧ f (x + t • v) ≤ f x + t * a := by
    intro x hx t
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun ε ↦ x + (ε / (1 - ε)) • (x - x₀)
    have hz_tend : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hfrac : Tendsto (fun ε : ℝ ↦ ε / (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ ↦ ε / (1 - ε)) (𝓝 (0 : ℝ)) (𝓝 (0 / (1 - 0))) :=
          tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
        simpa using h1.mono_left nhdsWithin_le_nhds
      simpa [z] using tendsto_const_nhds.add (hfrac.smul_const (x - x₀))
    have hev_U : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ U := hz_tend.eventually (hU_open.mem_nhds hx)
    have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hcomb_eq : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (1 - ε) • z ε + ε • (x₀ + (t / ε) • v) = x + t • v := fun ε hε0 hε1 ↦ by
      dsimp [z]
      rw [smul_add, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ (sub_ne_zero.mpr hε1.ne'), mul_div_cancel₀ _ hε0.ne',
        sub_smul, one_smul, smul_sub]
      abel
    have hxt_mem : x + t • v ∈ U := by
      obtain ⟨ε, hεU, hεIoo⟩ := (hev_U.and hev_Ioo).exists
      rw [← hcomb_eq ε hεIoo.1 hεIoo.2]
      exact hU_conv hεU (hline_U (t / ε)) (sub_nonneg.mpr hεIoo.2.le) hεIoo.1.le
        (sub_add_cancel 1 ε)
    refine ⟨hxt_mem, ?_⟩
    have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        f (x + t • v) ≤ (1 - ε) * f (z ε) + ε * y₀ + t * a := by
      filter_upwards [hev_U, hev_Ioo] with ε hεU hεIoo
      have hcvx := hf.2 hεU (hline_U (t / ε)) (sub_nonneg.mpr hεIoo.2.le) hεIoo.1.le
        (sub_add_cancel 1 ε)
      simp only [smul_eq_mul] at hcvx
      rw [hcomb_eq ε hεIoo.1 hεIoo.2, hline_f (t / ε)] at hcvx
      have hε_cancel : ε * (y₀ + t / ε * a) = ε * y₀ + t * a := by field_simp [hεIoo.1.ne']
      linarith
    have hf_z_tend : Tendsto (fun ε ↦ f (z ε)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
      (hf_cont.continuousAt (hU_open.mem_nhds hx)).tendsto.comp hz_tend
    have hrhs_tend : Tendsto (fun ε : ℝ ↦ (1 - ε) * f (z ε) + ε * y₀ + t * a)
        (𝓝[>] (0 : ℝ)) (𝓝 (f x + t * a)) := by
      have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hε0).mul hf_z_tend).add
        (hε0.mul (tendsto_const_nhds (x := y₀)))).add (tendsto_const_nhds (x := t * a))
    exact ge_of_tendsto hrhs_tend hev_le
  refine ⟨fun x hx t ↦ (hmem_and_le x hx t).1, fun x hx t ↦ ?_⟩
  have h1 := (hmem_and_le x hx t).2
  have h2 := (hmem_and_le (x + t • v) (hmem_and_le x hx t).1 (-t)).2
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h2
  linarith

private noncomputable def orthogonalSplitEquiv {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) :
    WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ (Submodule.span ℝ {u})ᗮ)) × ℝ) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {u}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Lᗮ
  let b := (stdOrthonormalBasis ℝ W).repr.symm
  exact
    { toFun := fun p ↦ (b p.fst : EuclideanSpace ℝ (Fin n)) + p.snd • u
      invFun := fun x ↦ WithLp.toLp 2 (b.symm (W.orthogonalProjectionOnto x), ⟪u, x⟫_ℝ)
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, smul_smul]
      left_inv := fun p ↦ by
        have hmem_W : (b p.fst : EuclideanSpace ℝ (Fin n)) ∈ W := (b p.fst).2
        have hmem_L : p.snd • u ∈ L := Submodule.smul_mem L p.snd (Submodule.subset_span rfl)
        have horth_uw : ⟪u, (b p.fst : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal L _).mp hmem_W u (Submodule.subset_span rfl)
        have hproj : W.orthogonalProjectionOnto
            ((b p.fst : EuclideanSpace ℝ (Fin n)) + p.snd • u) = b p.fst := by
          apply Subtype.ext
          rw [Submodule.coe_orthogonalProjectionOnto_apply]
          exact Submodule.eq_starProjection_of_mem_orthogonal' hmem_W
            (L.le_orthogonal_orthogonal hmem_L) rfl
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · simp [hproj]
        · simp [inner_add_right, inner_smul_right, horth_uw, hu]
      right_inv := fun x ↦ by
        have hsub_W : x - ⟪u, x⟫_ℝ • u ∈ W := by
          rw [Submodule.mem_orthogonal]
          intro z hz
          rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
          rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
          simp
        have hproj : (W.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) =
            x - ⟪u, x⟫_ℝ • u := by
          rw [Submodule.coe_orthogonalProjectionOnto_apply]
          exact Submodule.eq_starProjection_of_mem_orthogonal' hsub_W
            (L.le_orthogonal_orthogonal
              (Submodule.smul_mem L _ (Submodule.subset_span rfl))) (by abel)
        simp [hproj]
      norm_map' := fun p ↦ by
        change ‖(b p.fst : EuclideanSpace ℝ (Fin n)) + p.snd • u‖ = ‖p‖
        have hmem_W : (b p.fst : EuclideanSpace ℝ (Fin n)) ∈ W := (b p.fst).2
        have horth : ⟪(b p.fst : EuclideanSpace ℝ (Fin n)), p.snd • u⟫_ℝ = 0 := by
          rw [inner_smul_right, real_inner_comm,
            (Submodule.mem_orthogonal L _).mp hmem_W u (Submodule.subset_span rfl), mul_zero]
        have hbnorm : ‖(b p.fst : EuclideanSpace ℝ (Fin n))‖ = ‖p.fst‖ := by
          change ‖b p.fst‖ = ‖p.fst‖; exact b.norm_map p.fst
        have hsq : ‖(b p.fst : EuclideanSpace ℝ (Fin n)) + p.snd • u‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hu, mul_one,
            hbnorm, WithLp.prod_norm_sq_eq_of_L2]
        nlinarith [norm_nonneg ((b p.fst : EuclideanSpace ℝ (Fin n)) + p.snd • u), norm_nonneg p] }

/-- **Line-rigidity for convex functions on open convex domains**: if `U ⊆ ℝⁿ` is open and convex,
`f` and `g` are convex on `U`, `graphOn U f` contains an affine line, and `{x ∈ U | f x ≠ g x}`
has finite Lebesgue measure, then `f` and `g` coincide everywhere on `U`. -/
theorem eqOn_of_containsLine_graphOn_of_volume_lt_top {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f) (hg : ConvexOn ℝ U g)
    (hline : ContainsLine (graphOn U f))
    (hmeas : volume {x ∈ U | f x ≠ g x} < ⊤) :
    Set.EqOn f g U := by
  rcases hline with ⟨p₀, w, hw, hline⟩
  let x₀ := p₀.fst; let y₀ := p₀.snd; let v := w.fst; let a := w.snd
  have hline_U : ∀ s : ℝ, x₀ + s • v ∈ U := fun s ↦ (hline s).1
  have hline_f : ∀ s : ℝ, f (x₀ + s • v) = y₀ + s * a := fun s ↦ by
    simpa [x₀, y₀, v, a, smul_eq_mul] using (hline s).2.symm
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := hline_f 0; have h1 := hline_f 1
    rw [hv0, smul_zero, add_zero] at h0 h1
    have ha0 : a = 0 := by linarith
    exact hw (WithLp.ofLp_injective 2 (Prod.ext hv0 ha0))
  have ⟨hU_trans, hf_trans⟩ :=
    line_translation_mem_and_affine hU_open hU_conv hf hline_U hline_f
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  let a' : ℝ := ‖v‖⁻¹ * a
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hU_u : ∀ x ∈ U, ∀ t : ℝ, x + t • u ∈ U := fun x hx t ↦ by
    simpa [u, smul_smul] using hU_trans x hx (t * ‖v‖⁻¹)
  have hf_u : ∀ x ∈ U, ∀ t : ℝ, f (x + t • u) = f x + t * a' := fun x hx t ↦ by
    simpa [u, a', smul_smul, mul_assoc] using hf_trans x hx (t * ‖v‖⁻¹)
  let e := orthogonalSplitEquiv hu_norm
  let Φ := (MeasurableEquiv.toLp 2
    (EuclideanSpace ℝ (Fin (Module.finrank ℝ (Submodule.span ℝ {u})ᗮ)) × ℝ)).trans
    e.toMeasurableEquiv
  have hΦ_cont : Continuous Φ :=
    e.continuous.comp (WithLp.homeomorphProd 2 _ ℝ).symm.continuous
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    e.measurePreserving.comp (WithLp.volume_preserving_toLp _ ℝ)
  have hΦ_shift : ∀ w' (t₁ t₂ : ℝ), Φ (w', t₂) = Φ (w', t₁) + (t₂ - t₁) • u := fun w' t₁ t₂ ↦ by
    change ((stdOrthonormalBasis ℝ (Submodule.span ℝ {u})ᗮ).repr.symm w' :
        EuclideanSpace ℝ (Fin n)) + t₂ • u =
      (((stdOrthonormalBasis ℝ (Submodule.span ℝ {u})ᗮ).repr.symm w' :
        EuclideanSpace ℝ (Fin n)) + t₁ • u) + (t₂ - t₁) • u
    rw [sub_smul]; abel
  let D : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | f x ≠ g x}
  have hf_cont : ContinuousOn f U := hf.continuousOn hU_open
  have hg_cont : ContinuousOn g U := hg.continuousOn hU_open
  have hD_open : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont_sub : ContinuousAt (fun y ↦ f y - g y) x :=
      (hf_cont.continuousAt (hU_open.mem_nhds hx.1)).sub
        (hg_cont.continuousAt (hU_open.mem_nhds hx.1))
    have hnhds : {y | f y - g y ≠ 0} ∈ 𝓝 x :=
      hcont_sub.preimage_mem_nhds
        ((isOpen_ne.preimage continuous_id).mem_nhds (sub_ne_zero.mpr hx.2))
    exact Filter.mem_of_superset (Filter.inter_mem (hU_open.mem_nhds hx.1) hnhds)
      fun y ⟨hyU, hyne⟩ ↦ ⟨hyU, sub_ne_zero.mp hyne⟩
  intro x₁ hx₁; by_contra hne₁
  let S := Φ ⁻¹' D
  have hS_open : IsOpen S := hD_open.preimage hΦ_cont
  let wt₁ := Φ.symm x₁
  have hwt₁_mem : wt₁ ∈ S := by
    change Φ (Φ.symm x₁) ∈ D; rw [MeasurableEquiv.apply_symm_apply]; exact ⟨hx₁, hne₁⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS_open wt₁ hwt₁_mem
  have hslice_top : ∀ w' ∈ ball wt₁.1 r, volume (Prod.mk w' ⁻¹' S) = ⊤ := by
    intro w' hw'
    have hpt_S : (w', wt₁.2) ∈ S := by
      apply hr_sub
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact mem_ball.mp hw'
    have hpt_U : Φ (w', wt₁.2) ∈ U := hpt_S.1
    have hpt_ne : f (Φ (w', wt₁.2)) ≠ g (Φ (w', wt₁.2)) := hpt_S.2
    have hall_U : ∀ t : ℝ, Φ (w', t) ∈ U := fun t ↦ by
      rw [hΦ_shift w' wt₁.2 t]; exact hU_u _ hpt_U (t - wt₁.2)
    let h_w : ℝ → ℝ := fun t ↦ g (Φ (w', t)) - f (Φ (w', t))
    have hh_conv : ConvexOn ℝ Set.univ h_w := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ c d hc hd hcd ↦ ?_⟩
      have haff : Φ (w', c * t₁ + d * t₂) = c • Φ (w', t₁) + d • Φ (w', t₂) := by
        have h1 := hΦ_shift w' 0 (c * t₁ + d * t₂)
        have h2 := hΦ_shift w' 0 t₁
        have h3 := hΦ_shift w' 0 t₂
        simp only [sub_zero] at h1 h2 h3
        rw [h1, h2, h3]
        calc
          Φ (w', 0) + (c * t₁ + d * t₂) • u
            = (c + d) • Φ (w', 0) + (c * t₁ + d * t₂) • u := by rw [hcd, one_smul]
          _ = c • (Φ (w', 0) + t₁ • u) + d • (Φ (w', 0) + t₂ • u) := by module
      have hg' := hg.2 (hall_U t₁) (hall_U t₂) hc hd hcd
      have hf_line : ∀ s : ℝ, f (Φ (w', s)) = f (Φ (w', wt₁.2)) + (s - wt₁.2) * a' := fun s ↦ by
        rw [hΦ_shift w' wt₁.2 s, hf_u _ hpt_U (s - wt₁.2)]
      simp only [smul_eq_mul] at hg' ⊢
      dsimp [h_w]
      rw [hf_line (c * t₁ + d * t₂), hf_line t₁, hf_line t₂, haff]
      have hlin : f (Φ (w', wt₁.2)) + (c * t₁ + d * t₂ - wt₁.2) * a' =
          c * (f (Φ (w', wt₁.2)) + (t₁ - wt₁.2) * a') +
            d * (f (Φ (w', wt₁.2)) + (t₂ - wt₁.2) * a') := by
        calc
          f (Φ (w', wt₁.2)) + (c * t₁ + d * t₂ - wt₁.2) * a'
            = (c + d) * f (Φ (w', wt₁.2)) + (c * t₁ + d * t₂ - (c + d) * wt₁.2) * a' := by
              rw [hcd, one_mul, one_mul]
          _ = c * (f (Φ (w', wt₁.2)) + (t₁ - wt₁.2) * a') +
                d * (f (Φ (w', wt₁.2)) + (t₂ - wt₁.2) * a') := by ring
      linarith
    have hslice_eq : Prod.mk w' ⁻¹' S = {t : ℝ | h_w t ≠ 0} := by
      ext t
      simp only [Set.mem_preimage, S, D, Set.mem_ofPred_eq, hall_U t, true_and, h_w, sub_ne_zero]
      exact ne_comm
    rw [hslice_eq]
    by_contra hne_top
    have hzero :=
      eq_zero_of_convexOn_of_volume_ne_zero_lt_top hh_conv (lt_top_iff_ne_top.mpr hne_top) wt₁.2
    exact hpt_ne (sub_eq_zero.mp hzero).symm
  have hvol_S : volume S = volume D :=
    hΦ_mp.measure_preimage hD_open.measurableSet.nullMeasurableSet
  have hball_pos : 0 < volume (ball wt₁.1 r) :=
    isOpen_ball.measure_pos volume ⟨wt₁.1, mem_ball_self hr_pos⟩
  have htop_le : (⊤ : ENNReal) ≤ volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_open.measurableSet]
    calc
      (⊤ : ENNReal) = ⊤ * volume (ball wt₁.1 r) := (ENNReal.top_mul hball_pos.ne').symm
      _ = ∫⁻ _w' in ball wt₁.1 r, (⊤ : ENNReal) ∂volume := (setLIntegral_const _ _).symm
      _ = ∫⁻ w' in ball wt₁.1 r, volume (Prod.mk w' ⁻¹' S) ∂volume :=
          setLIntegral_congr_fun measurableSet_ball fun w' hw' ↦ (hslice_top w' hw').symm
      _ ≤ ∫⁻ w', volume (Prod.mk w' ⁻¹' S) ∂volume := setLIntegral_le_lintegral _ _
  rw [hvol_S] at htop_le
  exact not_lt_of_ge htop_le hmeas

end LineRigidity

/-! ### 4. Smooth Convex Radial Annulus Barriers -/

section AnnulusBarrier

private noncomputable def unitBarrierKernel (s : ℝ) : ℝ :=
  expNegInvGlue s / (1 - s) ^ 2

private lemma contDiffOn_unitBarrierKernel :
    ContDiffOn ℝ (⊤ : ℕ∞) unitBarrierKernel (Set.Iio 1) := by
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ expNegInvGlue s / (1 - s) ^ 2) (Set.Iio 1)
  refine expNegInvGlue.contDiff.contDiffOn.div
    ((contDiffOn_const.sub contDiffOn_id).pow 2) fun s hs ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hs))

private lemma continuousOn_unitBarrierKernel : ContinuousOn unitBarrierKernel (Set.Iio 1) :=
  contDiffOn_unitBarrierKernel.continuousOn

private lemma unitBarrierKernel_nonneg (s : ℝ) : 0 ≤ unitBarrierKernel s :=
  div_nonneg (expNegInvGlue.nonneg s) (sq_nonneg _)

private lemma unitBarrierKernel_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    unitBarrierKernel s = 0 := by
  simp [unitBarrierKernel, expNegInvGlue.zero_of_nonpos hs]

private lemma unitBarrierKernel_pos_of_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < unitBarrierKernel s :=
  div_pos (expNegInvGlue.pos_of_pos hs0) (sq_pos_of_pos (sub_pos.mpr hs1))

private lemma monotoneOn_unitBarrierKernel : MonotoneOn unitBarrierKernel (Set.Iio 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  dsimp [unitBarrierKernel]
  have h1 : 0 < 1 - s₂ := sub_pos.mpr hs₂
  have h2 : 1 - s₂ ≤ 1 - s₁ := by linarith
  have hsq_pos : 0 < (1 - s₂) ^ 2 := sq_pos_of_pos h1
  have hsq_le : (1 - s₂) ^ 2 ≤ (1 - s₁) ^ 2 := by nlinarith
  exact (div_le_div_of_nonneg_right (expNegInvGlue.monotone hle) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (expNegInvGlue.nonneg s₂) hsq_pos hsq_le)

private lemma intervalIntegrable_unitBarrierKernel {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    IntervalIntegrable unitBarrierKernel volume a b :=
  ContinuousOn.intervalIntegrable (continuousOn_unitBarrierKernel.mono fun _ hs ↦
    lt_of_le_of_lt hs.2 (max_lt ha hb))

/-- One-sided smooth convex barrier on $(-\infty, 1)$ defined by
`∫ s in (0 : ℝ)..u, expNegInvGlue s / (1 - s) ^ 2`. It is $C^\infty$ and convex on $(-\infty, 1)$,
vanishes precisely on $(-\infty, 0]$, is strictly positive on $(0, 1)$, and diverges to $+\infty$
as $u \to 1^-$. -/
noncomputable def unitBarrier (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, expNegInvGlue s / (1 - s) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2303_06265.unitBarrier`. -/
theorem unitBarrier_def (u : ℝ) :
    unitBarrier u = ∫ s in (0 : ℝ)..u, expNegInvGlue s / (1 - s) ^ 2 := by
  rw [unitBarrier]

private lemma hasDerivAt_unitBarrier {u : ℝ} (hu : u < 1) :
    HasDerivAt unitBarrier (unitBarrierKernel u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_unitBarrierKernel zero_lt_one hu)
    (continuousOn_unitBarrierKernel.stronglyMeasurableAtFilter isOpen_Iio u hu)
    (continuousOn_unitBarrierKernel.continuousAt (isOpen_Iio.mem_nhds hu))

/-- `Papers.arxiv_2303_06265.unitBarrier` is $C^\infty$ on $(-\infty, 1)$. -/
theorem contDiffOn_unitBarrier : ContDiffOn ℝ (⊤ : ℕ∞) unitBarrier (Set.Iio 1) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio]
  exact ⟨fun u hu ↦ (hasDerivAt_unitBarrier hu).differentiableAt.differentiableWithinAt,
    contDiffOn_unitBarrierKernel.congr fun u hu ↦ (hasDerivAt_unitBarrier hu).deriv⟩

/-- `Papers.arxiv_2303_06265.unitBarrier` is convex on $(-\infty, 1)$. -/
theorem convexOn_unitBarrier : ConvexOn ℝ (Set.Iio 1) unitBarrier := by
  refine MonotoneOn.convexOn_of_deriv (convex_Iio 1) contDiffOn_unitBarrier.continuousOn
    (by
      rw [isOpen_Iio.interior_eq]
      exact fun u hu ↦ (hasDerivAt_unitBarrier hu).differentiableAt.differentiableWithinAt) ?_
  rw [isOpen_Iio.interior_eq]
  intro s₁ hs₁ s₂ hs₂ hle
  rw [(hasDerivAt_unitBarrier hs₁).deriv, (hasDerivAt_unitBarrier hs₂).deriv]
  exact monotoneOn_unitBarrierKernel hs₁ hs₂ hle

/-- `Papers.arxiv_2303_06265.unitBarrier` vanishes on $(-\infty, 0]$. -/
theorem unitBarrier_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : unitBarrier u = 0 := by
  rw [unitBarrier_def]
  have hcongr : ∫ s in (0 : ℝ)..u, unitBarrierKernel s = ∫ _s in (0 : ℝ)..u, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_ge hu] at hs
    exact unitBarrierKernel_eq_zero_of_nonpos hs.2
  change ∫ s in (0 : ℝ)..u, unitBarrierKernel s = 0
  rw [hcongr, intervalIntegral.integral_zero]

/-- `Papers.arxiv_2303_06265.unitBarrier` is strictly positive on $(0, 1)$. -/
theorem unitBarrier_pos_of_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < unitBarrier u := by
  rw [unitBarrier_def]
  change 0 < ∫ s in (0 : ℝ)..u, unitBarrierKernel s
  refine intervalIntegral.integral_pos hu0
    (continuousOn_unitBarrierKernel.mono fun _ hs ↦ lt_of_le_of_lt hs.2 hu1)
    (fun s _ ↦ unitBarrierKernel_nonneg s)
    ⟨u / 2, ⟨by linarith, by linarith⟩, unitBarrierKernel_pos_of_pos (half_pos hu0) (by linarith)⟩

/-- `Papers.arxiv_2303_06265.unitBarrier` is nonnegative on $(-\infty, 1)$. -/
theorem unitBarrier_nonneg {u : ℝ} (hu : u < 1) : 0 ≤ unitBarrier u := by
  rcases le_or_gt u 0 with h | h
  · rw [unitBarrier_eq_zero_of_nonpos h]
  · exact (unitBarrier_pos_of_pos h hu).le

/-- On $(-\infty, 1)$, `Papers.arxiv_2303_06265.unitBarrier u = 0` if and only if `u ≤ 0`. -/
theorem unitBarrier_eq_zero_iff {u : ℝ} (hu : u < 1) : unitBarrier u = 0 ↔ u ≤ 0 := by
  constructor
  · intro h0; by_contra hpos; push Not at hpos
    exact (unitBarrier_pos_of_pos hpos hu).ne' h0
  · exact unitBarrier_eq_zero_of_nonpos

/-- `Papers.arxiv_2303_06265.unitBarrier` diverges to $+\infty$ as $u \to 1^-$. -/
theorem tendsto_unitBarrier_nhdsLT_one : Tendsto unitBarrier (𝓝[<] (1 : ℝ)) atTop := by
  let c : ℝ := expNegInvGlue (1 / 2)
  have hc_pos : 0 < c := expNegInvGlue.pos_of_pos (by norm_num)
  have hlower : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1, c / (1 - u) - 2 * c ≤ unitBarrier u := by
    intro u hu
    have hsplit : unitBarrier u =
        (∫ s in (0 : ℝ)..(1 / 2 : ℝ), unitBarrierKernel s) +
          ∫ s in (1 / 2 : ℝ)..u, unitBarrierKernel s := by
      rw [unitBarrier_def]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_unitBarrierKernel zero_lt_one (by norm_num))
        (intervalIntegrable_unitBarrierKernel (by norm_num) hu.2)).symm
    have hfirst_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2 : ℝ), unitBarrierKernel s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ unitBarrierKernel_nonneg s
    have hconst_int : IntervalIntegrable (fun s : ℝ ↦ c / (1 - s) ^ 2) volume (1 / 2 : ℝ) u := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hu.1.le]
      exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun s hs ↦
        pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hs.2 hu.2)))
    have hmono_int : ∫ s in (1 / 2 : ℝ)..u, c / (1 - s) ^ 2 ≤
        ∫ s in (1 / 2 : ℝ)..u, unitBarrierKernel s := by
      refine intervalIntegral.integral_mono_on hu.1.le hconst_int
        (intervalIntegrable_unitBarrierKernel (by norm_num) hu.2) fun s hs ↦
          div_le_div_of_nonneg_right (expNegInvGlue.monotone hs.1) (sq_nonneg _)
    have hftc : ∫ s in (1 / 2 : ℝ)..u, c / (1 - s) ^ 2 = c / (1 - u) - 2 * c := by
      have hderiv : ∀ s ∈ uIcc (1 / 2 : ℝ) u,
          HasDerivAt (fun t : ℝ ↦ c / (1 - t)) (c / (1 - s) ^ 2) s := fun s hs ↦ by
        rw [uIcc_of_le hu.1.le] at hs
        have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hs.2 hu.2))
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        have hdiv : HasDerivAt (fun t : ℝ ↦ c / (1 - t))
            ((0 * (1 - s) - c * (-1)) / (1 - s) ^ 2) s :=
          HasDerivAt.div (hasDerivAt_const s c) hsub h1s
        convert hdiv using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hconst_int]; ring
    linarith
  have htend_lb : Tendsto (fun u : ℝ ↦ c / (1 - u) - 2 * c) (𝓝[<] (1 : ℝ)) atTop := by
    have h1u : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        simpa using h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_pos.mpr hu
    have hdiv : Tendsto (fun u : ℝ ↦ c * (1 - u)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      Tendsto.const_mul_atTop hc_pos (tendsto_inv_nhdsGT_zero.comp h1u)
    simpa only [div_eq_mul_inv, sub_eq_add_neg] using
      hdiv.atTop_add (tendsto_const_nhds (x := -(2 * c)))
  refine tendsto_atTop_mono' (𝓝[<] (1 : ℝ)) ?_ htend_lb
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
  exact hlower u hu

/-- Smooth convex radial annulus barrier $\theta_k$ on $(k - 2, k + 1)$, vanishing precisely on
$[k - 1, k]$ and diverging to $+\infty$ at both endpoints $k - 2$ and $k + 1$. -/
noncomputable def annulusBarrier (k : ℕ) (t : ℝ) : ℝ :=
  unitBarrier (((k : ℝ) - 1) - t) + unitBarrier (t - (k : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2303_06265.annulusBarrier`. -/
theorem annulusBarrier_def (k : ℕ) (t : ℝ) :
    annulusBarrier k t = unitBarrier (((k : ℝ) - 1) - t) + unitBarrier (t - (k : ℝ)) := by
  rw [annulusBarrier]

/-- `Papers.arxiv_2303_06265.annulusBarrier k` is $C^\infty$ on $(k - 2, k + 1)$. -/
theorem contDiffOn_annulusBarrier (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (annulusBarrier k) (Set.Ioo ((k : ℝ) - 2) ((k : ℝ) + 1)) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ unitBarrier (((k : ℝ) - 1) - t))
      (Set.Ioo ((k : ℝ) - 2) ((k : ℝ) + 1)) :=
    contDiffOn_unitBarrier.comp (contDiffOn_const.sub contDiffOn_id)
      fun _ ht ↦ by simp only [Set.mem_Iio]; linarith [ht.1]
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ unitBarrier (t - (k : ℝ)))
      (Set.Ioo ((k : ℝ) - 2) ((k : ℝ) + 1)) :=
    contDiffOn_unitBarrier.comp (contDiffOn_id.sub contDiffOn_const)
      fun _ ht ↦ by simp only [Set.mem_Iio]; linarith [ht.2]
  exact (h1.add h2).congr fun t _ ↦ annulusBarrier_def k t

/-- `Papers.arxiv_2303_06265.annulusBarrier k` is convex on $(k - 2, k + 1)$. -/
theorem convexOn_annulusBarrier (k : ℕ) :
    ConvexOn ℝ (Set.Ioo ((k : ℝ) - 2) ((k : ℝ) + 1)) (annulusBarrier k) := by
  have h1 : ConvexOn ℝ (Set.Ioo ((k : ℝ) - 2) ((k : ℝ) + 1))
      (fun t : ℝ ↦ unitBarrier (((k : ℝ) - 1) - t)) := by
    refine ⟨convex_Ioo _ _, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have heq : (k : ℝ) - 1 - (a * t₁ + b * t₂) =
        a * ((k : ℝ) - 1 - t₁) + b * ((k : ℝ) - 1 - t₂) := by
      calc
        (k : ℝ) - 1 - (a * t₁ + b * t₂) = (a + b) * ((k : ℝ) - 1) - (a * t₁ + b * t₂) := by
          rw [hab, one_mul]
        _ = a * ((k : ℝ) - 1 - t₁) + b * ((k : ℝ) - 1 - t₂) := by ring
    simp only [smul_eq_mul]; rw [heq]
    exact convexOn_unitBarrier.2 (by simp only [Set.mem_Iio]; linarith [ht₁.1])
      (by simp only [Set.mem_Iio]; linarith [ht₂.1]) ha hb hab
  have h2 : ConvexOn ℝ (Set.Ioo ((k : ℝ) - 2) ((k : ℝ) + 1))
      (fun t : ℝ ↦ unitBarrier (t - (k : ℝ))) := by
    refine ⟨convex_Ioo _ _, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have heq : (a * t₁ + b * t₂) - (k : ℝ) = a * (t₁ - (k : ℝ)) + b * (t₂ - (k : ℝ)) := by
      calc
        (a * t₁ + b * t₂) - (k : ℝ) = (a * t₁ + b * t₂) - (a + b) * (k : ℝ) := by
          rw [hab, one_mul]
        _ = a * (t₁ - (k : ℝ)) + b * (t₂ - (k : ℝ)) := by ring
    simp only [smul_eq_mul]; rw [heq]
    exact convexOn_unitBarrier.2 (by simp only [Set.mem_Iio]; linarith [ht₁.2])
      (by simp only [Set.mem_Iio]; linarith [ht₂.2]) ha hb hab
  convert h1.add h2 using 1
  ext t; exact annulusBarrier_def k t

/-- `Papers.arxiv_2303_06265.annulusBarrier k` is nonnegative on $(k - 2, k + 1)$. -/
theorem annulusBarrier_nonneg {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo ((k : ℝ) - 2) ((k : ℝ) + 1)) :
    0 ≤ annulusBarrier k t := by
  rw [annulusBarrier_def]
  exact add_nonneg (unitBarrier_nonneg (by linarith [ht.1]))
    (unitBarrier_nonneg (by linarith [ht.2]))

/-- On $(k - 2, k + 1)$, `Papers.arxiv_2303_06265.annulusBarrier k t = 0` if and only if
`k - 1 ≤ t ≤ k`. -/
theorem annulusBarrier_eq_zero_iff {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo ((k : ℝ) - 2) ((k : ℝ) + 1)) :
    annulusBarrier k t = 0 ↔ (k : ℝ) - 1 ≤ t ∧ t ≤ (k : ℝ) := by
  rw [annulusBarrier_def]
  have h1_lt : ((k : ℝ) - 1) - t < 1 := by linarith [ht.1]
  have h2_lt : t - (k : ℝ) < 1 := by linarith [ht.2]
  rw [add_eq_zero_iff_of_nonneg (unitBarrier_nonneg h1_lt) (unitBarrier_nonneg h2_lt),
    unitBarrier_eq_zero_iff h1_lt, unitBarrier_eq_zero_iff h2_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- `Papers.arxiv_2303_06265.annulusBarrier k` diverges to $+\infty$ as $t \to (k - 2)^+$. -/
theorem tendsto_annulusBarrier_left (k : ℕ) :
    Tendsto (annulusBarrier k) (𝓝[>] ((k : ℝ) - 2)) atTop := by
  have haff : Tendsto (fun t : ℝ ↦ ((k : ℝ) - 1) - t) (𝓝[>] ((k : ℝ) - 2)) (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ ↦ ((k : ℝ) - 1) - t) (𝓝 ((k : ℝ) - 2))
          (𝓝 (((k : ℝ) - 1) - ((k : ℝ) - 2))) :=
        tendsto_const_nhds.sub tendsto_id
      simpa [show ((k : ℝ) - 1) - ((k : ℝ) - 2) = 1 by ring] using
        h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change ((k : ℝ) - 1) - t < 1; linarith [show (k : ℝ) - 2 < t from ht]
  refine tendsto_atTop_mono' (𝓝[>] ((k : ℝ) - 2)) ?_
    (tendsto_unitBarrier_nhdsLT_one.comp haff)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (k : ℝ) - 2 < (k : ℝ) + 1)] with t ht
  rw [annulusBarrier_def]
  exact le_add_of_nonneg_right (unitBarrier_nonneg (by linarith [ht.2]))

/-- `Papers.arxiv_2303_06265.annulusBarrier k` diverges to $+\infty$ as $t \to (k + 1)^-$. -/
theorem tendsto_annulusBarrier_right (k : ℕ) :
    Tendsto (annulusBarrier k) (𝓝[<] ((k : ℝ) + 1)) atTop := by
  have haff : Tendsto (fun t : ℝ ↦ t - (k : ℝ)) (𝓝[<] ((k : ℝ) + 1)) (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ ↦ t - (k : ℝ)) (𝓝 ((k : ℝ) + 1))
          (𝓝 (((k : ℝ) + 1) - (k : ℝ))) :=
        tendsto_id.sub tendsto_const_nhds
      simpa [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring] using
        h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t - (k : ℝ) < 1; linarith [show t < (k : ℝ) + 1 from ht]
  refine tendsto_atTop_mono' (𝓝[<] ((k : ℝ) + 1)) ?_
    (tendsto_unitBarrier_nhdsLT_one.comp haff)
  filter_upwards [Ioo_mem_nhdsLT (by linarith : (k : ℝ) - 2 < (k : ℝ) + 1)] with t ht
  rw [annulusBarrier_def]
  exact le_add_of_nonneg_left (unitBarrier_nonneg (by linarith [ht.1]))

end AnnulusBarrier

end Papers.arxiv_2303_06265
