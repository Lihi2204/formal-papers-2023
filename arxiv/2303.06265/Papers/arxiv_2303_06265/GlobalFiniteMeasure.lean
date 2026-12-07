module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v2 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2303_06265.Defs

import Papers.arxiv_2303_06265.BodyApprox
import Papers.arxiv_2303_06265.Extension

/-!
# Global $C^{1,1}$ Approximation of Convex Functions on Finite-Measure Sets (`arXiv:2303.06265v2`)

This module formalizes the proof of Theorem `\label{T2}` from Section 6 of Daniel Azagra,
Anthony Cappello, and Piotr Hajłasz, *A geometric approach to second-order differentiability of
convex functions* (`arXiv:2303.06265v2`). Every convex function `f : ℝⁿ → ℝ` can be approximated
in the Lusin sense on any measurable set `A ⊆ ℝⁿ` of finite Lebesgue measure by a globally convex
$C^{1,1}(\mathbb{R}^n)$ function `g`, so that `volume {x ∈ A | f x ≠ g x} < ENNReal.ofReal ε`.

## Main declarations

- `Papers.arxiv_2303_06265.exists_convex_isC11On_univ_volume_inter_lt`: global
  $C^{1,1}(\mathbb{R}^n)$ convex Lusin approximation of a convex function on a measurable
  finite-measure subset of `ℝⁿ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`):
- Theorem `\label{T2}` (Section 1, lines 226–232; proof in Section 6, lines 817–828):
  `Papers.arxiv_2303_06265.exists_convex_isC11On_univ_volume_inter_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

/-- Global $C^{1,1}(\mathbb{R}^n)$ convex Lusin approximation on finite-measure sets: for every
convex function `f : EuclideanSpace ℝ (Fin n) → ℝ`, every measurable set `A` of finite Lebesgue
measure, and every `ε > 0`, there exists a globally convex function `g` of class `IsC11On Set.univ`
such that `volume {x ∈ A | f x ≠ g x} < ENNReal.ofReal ε`. -/
theorem exists_convex_isC11On_univ_volume_inter_lt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A) (hA_fin : volume A < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ g ∧ IsC11On Set.univ g ∧
      volume {x ∈ A | f x ≠ g x} < ENNReal.ofReal ε := by
  let s : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ A \ Metric.closedBall 0 (k + 1 : ℝ)
  have hs_meas : ∀ k : ℕ, NullMeasurableSet (s k) volume := fun k ↦
    (hA_meas.diff Metric.isClosed_closedBall.measurableSet).nullMeasurableSet
  have hs_anti : Antitone s := fun _ _ hij ↦
    Set.sdiff_subset_sdiff_right <|
      Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hs_fin : ∃ k : ℕ, volume (s k) ≠ ⊤ :=
    ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hA_fin).ne⟩
  have hs_iInter : ⋂ k : ℕ, s k = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, s, Set.mem_sdiff,
      not_and, not_not]
    refine ⟨⌈‖x‖⌉₊, fun _ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (Nat.le_ceil ‖x‖).trans (by linarith)
  have htend : Tendsto (fun k : ℕ ↦ volume (s k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hs_iInter, measure_empty] using
      MeasureTheory.tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
  have hev : ∀ᶠ k : ℕ in atTop, volume (s k) < ENNReal.ofReal (ε / 2) :=
    htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
  obtain ⟨k, hk⟩ := hev.exists
  let R : ℝ := (k : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hvol_out : volume (A \ Metric.closedBall 0 R) < ENNReal.ofReal (ε / 2) := hk
  obtain ⟨g₀, hg₀_conv, hg₀_c11, -, hg₀_vol⟩ :=
    exists_convex_isC11On_ball_ge_and_volume_lt hf (show 0 < 2 * R by positivity) (half_pos hε)
  obtain ⟨g, hg_conv, hg_c11, hg_eq⟩ :=
    exists_convex_isC11On_univ_eqOn_closedBall hR_pos (by linarith) hg₀_conv hg₀_c11.isC11LocOn
  have hsub : {x ∈ A | f x ≠ g x} ⊆
      (A \ Metric.closedBall 0 R) ∪ {x ∈ Metric.ball 0 (2 * R) | f x ≠ g₀ x} := by
    intro x ⟨hxA, hxne⟩
    by_cases hxR : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · right
      refine ⟨Metric.closedBall_subset_ball (by linarith) hxR, ?_⟩
      rwa [← hg_eq x hxR]
    · exact Or.inl ⟨hxA, hxR⟩
  have hvol : volume {x ∈ A | f x ≠ g x} < ENNReal.ofReal ε := by
    calc
      volume {x ∈ A | f x ≠ g x}
        ≤ volume ((A \ Metric.closedBall 0 R) ∪ {x ∈ Metric.ball 0 (2 * R) | f x ≠ g₀ x}) :=
          measure_mono hsub
      _ ≤ volume (A \ Metric.closedBall 0 R) + volume {x ∈ Metric.ball 0 (2 * R) | f x ≠ g₀ x} :=
          measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hvol_out hg₀_vol
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact ⟨g, hg_conv, hg_c11, hvol⟩

end Papers.arxiv_2303_06265
