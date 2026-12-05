module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10604.OperatorSetup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tensor-Product Damped Sine Wave Packets on 3D Coordinate Boxes

This module constructs the 1D damped sine test factors and 3D tensor-product wave packets
underlying Lemma 2.3 and Lemma 2.4 (`\label{lem23}` and `\label{lem24}`) of Ivana Pultarova,
*Generalized spectrum of second order differential operators: 3D problems* (`arXiv:2306.10604`).

We define compactly supported 1D cutoff factors `cutIcc`, trigonometric wave functions
`boxSin1D` and `dampedSin1D`, 1D integration-by-parts antiderivatives, and measure-preserving
3D Fubini coordinate equivalences `coordEquiv3`.

## Main declarations

* `Papers.«arxiv-2306.10604».cutIcc`, `Papers.«arxiv-2306.10604».boxSin1D`,
  `Papers.«arxiv-2306.10604».dampedSin1D`: compactly supported 1D trigonometric wave factors.
* `Papers.«arxiv-2306.10604».coordEquiv3`, `Papers.«arxiv-2306.10604».integral_euclid3_separable`:
  measure-preserving coordinate splitting and Fubini factorization on `ℝ³`.

## Source correspondence

* `main.tex` lines 310–359 (`\label{lem23}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal

/-! ### 1D Cutoffs, Trigonometric Factors, and Exact Integrals -/

/-- Extend `g : ℝ → ℝ` by zero outside the closed interval `[0, a]`. -/
@[expose]
def cutIcc (a : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Icc 0 a then g t else 0

theorem cutIcc_apply (a : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    cutIcc a g t = if t ∈ Icc 0 a then g t else 0 := by unfold cutIcc; rfl

theorem cutIcc_of_mem {a t : ℝ} (ht : t ∈ Icc 0 a) (g : ℝ → ℝ) : cutIcc a g t = g t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem cutIcc_of_not_mem (a : ℝ) (g : ℝ → ℝ) {t : ℝ} (ht : t ∉ Icc 0 a) :
    cutIcc a g t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

theorem sub_notMem_Icc_of_notMem {x c a : ℝ} (h : x ∉ Icc c (c + a)) :
    x - c ∉ Icc 0 a := fun ht ↦ h ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem cutIcc_zero {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    cutIcc a g 0 = 0 := by rw [cutIcc_of_mem (left_mem_Icc.mpr ha), hg0]

theorem cutIcc_right {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ} (hga : g a = 0) :
    cutIcc a g a = 0 := by rw [cutIcc_of_mem (right_mem_Icc.mpr ha), hga]

theorem continuous_cutIcc {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : g 0 = 0) (hga : g a = 0) : Continuous (cutIcc a g) := by
  refine hg.if (fun t ht ↦ ?_) continuous_const
  change t ∈ frontier (Icc 0 a) at ht
  by_cases ha : 0 ≤ a
  · rw [frontier_Icc ha] at ht; rcases ht with rfl | rfl <;> assumption
  · simp [Icc_eq_empty ha] at ht

theorem measurable_cutIcc {a : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (cutIcc a g) := by
  have heq : cutIcc a g = (Icc 0 a).indicator g := by ext t; simp [cutIcc, indicator]
  rw [heq]; exact hg.indicator measurableSet_Icc

theorem abs_cutIcc_le {a : ℝ} {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ t ∈ Icc 0 a, |g t| ≤ C) (t : ℝ) : |cutIcc a g t| ≤ C := by
  by_cases ht : t ∈ Icc 0 a
  · rw [cutIcc_of_mem ht]; exact hg t ht
  · rw [cutIcc_of_not_mem a g ht, abs_zero]; exact hC

theorem abs_add_mul_le {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |a * b + c * d| ≤ a * |b| + c * |d| :=
  (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc])

theorem nat_mul_pi_mul_div_self {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    (k : ℝ) * Real.pi * a / a = (k : ℝ) * Real.pi := by field_simp [ha]

theorem lipschitzWith_cutIcc {a : ℝ} {L : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith L g) (hg0 : g 0 = 0) (hga : g a = 0) :
    LipschitzWith L (cutIcc a g) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have hb : ∀ u ∈ Icc 0 a, ∀ v ∉ Icc 0 a, dist (g u) 0 ≤ (L : ℝ) * dist u v := by
    intro u hu v hv
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv0 | hva
    · have hd : dist u 0 ≤ dist u v := by
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hu.1,
          abs_of_nonneg (by linarith [hu.1] : 0 ≤ u - v)]
        linarith [hu.1]
      calc dist (g u) 0 = dist (g u) (g 0) := by rw [hg0]
        _ ≤ (L : ℝ) * dist u 0 := hg.dist_le_mul u 0
        _ ≤ (L : ℝ) * dist u v := mul_le_mul_of_nonneg_left hd L.2
    · have hd : dist u a ≤ dist u v := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2),
          abs_of_nonpos (by linarith [hu.2] : u - v ≤ 0)]
        linarith [hu.2]
      calc dist (g u) 0 = dist (g u) (g a) := by rw [hga]
        _ ≤ (L : ℝ) * dist u a := hg.dist_le_mul u a
        _ ≤ (L : ℝ) * dist u v := mul_le_mul_of_nonneg_left hd L.2
  by_cases hs : s ∈ Icc 0 a <;> by_cases ht : t ∈ Icc 0 a
  · simpa [cutIcc, hs, ht] using hg.dist_le_mul s t
  · simpa [cutIcc, hs, ht] using hb s hs t ht
  · simpa [cutIcc, hs, ht, dist_comm] using hb t ht s hs
  · rw [cutIcc_of_not_mem a g hs, cutIcc_of_not_mem a g ht, dist_self]
    exact mul_nonneg L.2 dist_nonneg

theorem hasDerivAt_cutIcc_of_mem_Ioo {a t d : ℝ} {g : ℝ → ℝ}
    (hg : HasDerivAt g d t) (ht : t ∈ Ioo 0 a) : HasDerivAt (cutIcc a g) d t := by
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact cutIcc_of_mem (Ioo_subset_Icc_self hs) g

theorem hasDerivAt_cutIcc {a : ℝ} (ha : 0 < a) {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg0 : g 0 = 0) (hga : g a = 0) (hg'0 : g' 0 = 0) (hg'a : g' a = 0) (t : ℝ) :
    HasDerivAt (cutIcc a g) (cutIcc a g' t) t := by
  by_cases ht_oo : t ∈ Ioo 0 a
  · rw [cutIcc_of_mem (Ioo_subset_Icc_self ht_oo)]
    exact hasDerivAt_cutIcc_of_mem_Ioo (hg t) ht_oo
  · by_cases ht0 : t = 0
    · rw [ht0, cutIcc_zero ha.le hg'0]
      have hl : HasDerivWithinAt (cutIcc a g) 0 (Iic 0) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
          (fun s hs ↦ by
            rcases eq_or_lt_of_le hs with rfl | h
            · exact cutIcc_zero ha.le hg0
            · exact cutIcc_of_not_mem a g (by simp [h])) (cutIcc_zero ha.le hg0)
      have hr : HasDerivWithinAt (cutIcc a g) 0 (Ici 0) 0 := by
        have hev : cutIcc a g =ᶠ[nhdsWithin 0 (Ici 0)] g := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha), self_mem_nhdsWithin] with s h1 h2
          exact cutIcc_of_mem ⟨h2, h1.le⟩ g
        exact ((hg 0).hasDerivWithinAt.congr_of_eventuallyEq hev
          ((cutIcc_zero ha.le hg0).trans hg0.symm)).congr_deriv hg'0
      simpa [Iic_union_Ici] using hl.union hr
    · by_cases hta : t = a
      · rw [hta, cutIcc_right ha.le hg'a]
        have hl : HasDerivWithinAt (cutIcc a g) 0 (Iic a) a := by
          have hev : cutIcc a g =ᶠ[nhdsWithin a (Iic a)] g := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha), self_mem_nhdsWithin] with s h1 h2
            exact cutIcc_of_mem ⟨h1.le, h2⟩ g
          exact ((hg a).hasDerivWithinAt.congr_of_eventuallyEq hev
            ((cutIcc_right ha.le hga).trans hga.symm)).congr_deriv hg'a
        have hr : HasDerivWithinAt (cutIcc a g) 0 (Ici a) a :=
          (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt.congr
            (fun s hs ↦ by
              rcases eq_or_lt_of_le hs with rfl | h
              · exact cutIcc_right ha.le hga
              · exact cutIcc_of_not_mem a g (by simp [h])) (cutIcc_right ha.le hga)
        simpa [Iic_union_Ici] using hl.union hr
      · have hnot : t ∉ Icc 0 a := fun h ↦ by
          rcases eq_or_lt_of_le h.1 with rfl | h1; · exact ht0 rfl
          rcases eq_or_lt_of_le h.2 with rfl | h2; · exact hta rfl
          exact ht_oo ⟨h1, h2⟩
        rw [cutIcc_of_not_mem a g' hnot]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with s hs
        exact cutIcc_of_not_mem a g hs

theorem integral_cutIcc_mul_deriv {a : ℝ} (ha : 0 < a) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 a)) (hf0 : f 0 = 0) (hfa : f a = 0)
    (hf_deriv : ∀ t ∈ Ioo 0 a, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume 0 a)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t) (hψ'_cont : Continuous ψ') :
    ∫ t in (0 : ℝ)..a, f t * ψ' t = - ∫ t in (0 : ℝ)..a, f' t * ψ t := by
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦ (hψ t).continuousAt
  have hint1 : IntervalIntegrable (fun t ↦ f' t * ψ t) volume 0 a := by
    simpa only [mul_comm] using hf'_int.continuousOn_mul hψ_cont.continuousOn
  have hint2 : IntervalIntegrable (fun t ↦ f t * ψ' t) volume 0 a := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ha.le]; exact hf_cont.mul hψ'_cont.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le
    (hf_cont.mul hψ_cont.continuousOn) (fun t ht ↦ (hf_deriv t ht).mul (hψ t)) (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  simp only [Pi.mul_apply, hfa, hf0, zero_mul, sub_self] at hftc
  linarith

private theorem hasDerivAt_linear_angle (c a t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * Real.pi * u / a) (c * Real.pi / a) t := by
  simpa using ((hasDerivAt_id t).const_mul (c * Real.pi)).div_const a

/-- Compactly supported 1D sine mode `sin(q π t / a)` on `[0, a]`. -/
@[expose]
def boxSin1D (a : ℝ) (q : ℕ) : ℝ → ℝ :=
  cutIcc a (fun t ↦ Real.sin ((q : ℝ) * Real.pi * t / a))

theorem boxSin1D_apply (a : ℝ) (q : ℕ) (t : ℝ) :
    boxSin1D a q t = cutIcc a (fun s ↦ Real.sin ((q : ℝ) * Real.pi * s / a)) t := by
  unfold boxSin1D; rfl

/-- Derivative `(q π / a) cos(q π t / a)` of `boxSin1D` on `[0, a]`. -/
@[expose]
def boxSinDeriv1D (a : ℝ) (q : ℕ) : ℝ → ℝ :=
  cutIcc a (fun t ↦ ((q : ℝ) * Real.pi / a) * Real.cos ((q : ℝ) * Real.pi * t / a))

theorem boxSinDeriv1D_apply (a : ℝ) (q : ℕ) (t : ℝ) :
    boxSinDeriv1D a q t =
      cutIcc a (fun s ↦ ((q : ℝ) * Real.pi / a) * Real.cos ((q : ℝ) * Real.pi * s / a)) t := by
  unfold boxSinDeriv1D; rfl

/-- Damped 1D sine mode `sin(π t / a) sin((n + 1) π t / a)` on `[0, a]`. -/
@[expose]
def dampedSin1D (a : ℝ) (n : ℕ) : ℝ → ℝ :=
  cutIcc a (fun t ↦ Real.sin (Real.pi * t / a) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a))

theorem dampedSin1D_apply (a : ℝ) (n : ℕ) (t : ℝ) :
    dampedSin1D a n t =
      cutIcc a (fun s ↦
        Real.sin (Real.pi * s / a) * Real.sin ((n + 1 : ℝ) * Real.pi * s / a)) t := by
  unfold dampedSin1D; rfl

/-- First derivative of `dampedSin1D a n` on `[0, a]`. -/
@[expose]
def dampedSinDeriv1D (a : ℝ) (n : ℕ) : ℝ → ℝ :=
  cutIcc a (fun t ↦
    (Real.pi / a) * Real.cos (Real.pi * t / a) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a) +
      ((n + 1 : ℝ) * Real.pi / a) * Real.sin (Real.pi * t / a) *
        Real.cos ((n + 1 : ℝ) * Real.pi * t / a))

theorem dampedSinDeriv1D_apply (a : ℝ) (n : ℕ) (t : ℝ) :
    dampedSinDeriv1D a n t =
      cutIcc a (fun s ↦
        (Real.pi / a) * Real.cos (Real.pi * s / a) * Real.sin ((n + 1 : ℝ) * Real.pi * s / a) +
          ((n + 1 : ℝ) * Real.pi / a) * Real.sin (Real.pi * s / a) *
            Real.cos ((n + 1 : ℝ) * Real.pi * s / a)) t := by unfold dampedSinDeriv1D; rfl

/-- Second derivative of `dampedSin1D a n` on `(0, a)`, extended by zero outside `[0, a]`. -/
@[expose]
def dampedSinSecondDeriv1D (a : ℝ) (n : ℕ) : ℝ → ℝ :=
  cutIcc a (fun t ↦
    -((n + 1 : ℝ) * Real.pi / a) ^ 2 *
        (Real.sin (Real.pi * t / a) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a)) -
      (Real.pi / a) ^ 2 *
        (Real.sin (Real.pi * t / a) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a)) +
      2 * (Real.pi / a) * ((n + 1 : ℝ) * Real.pi / a) *
        (Real.cos (Real.pi * t / a) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a)))

theorem dampedSinSecondDeriv1D_apply (a : ℝ) (n : ℕ) (t : ℝ) :
    dampedSinSecondDeriv1D a n t =
      cutIcc a (fun s ↦ -((n + 1 : ℝ) * Real.pi / a) ^ 2 *
            (Real.sin (Real.pi * s / a) * Real.sin ((n + 1 : ℝ) * Real.pi * s / a)) -
          (Real.pi / a) ^ 2 *
            (Real.sin (Real.pi * s / a) * Real.sin ((n + 1 : ℝ) * Real.pi * s / a)) +
          2 * (Real.pi / a) * ((n + 1 : ℝ) * Real.pi / a) *
            (Real.cos (Real.pi * s / a) * Real.cos ((n + 1 : ℝ) * Real.pi * s / a))) t := by
  unfold dampedSinSecondDeriv1D; rfl

/-- Cosine product `cos(π t / a) cos((n + 1) π t / a)` supported on `[0, a]`. -/
@[expose]
def dampedCosProd1D (a : ℝ) (n : ℕ) : ℝ → ℝ :=
  cutIcc a (fun t ↦ Real.cos (Real.pi * t / a) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a))

theorem dampedCosProd1D_apply (a : ℝ) (n : ℕ) (t : ℝ) :
    dampedCosProd1D a n t =
      cutIcc a (fun s ↦
        Real.cos (Real.pi * s / a) * Real.cos ((n + 1 : ℝ) * Real.pi * s / a)) t := by
  unfold dampedCosProd1D; rfl

/-- Zero-boundary antiderivative on `[0, a]` for integration by parts against `dampedSin1D`. -/
@[expose]
def dampedTrigAntideriv1D (s a : ℝ) (n : ℕ) : ℝ → ℝ :=
  cutIcc a (fun t ↦
    (a / (2 * (n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * Real.pi * t / a) +
      s * (a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi)) *
        Real.sin (((n + 2 : ℕ) : ℝ) * Real.pi * t / a))

theorem dampedTrigAntideriv1D_apply (s a : ℝ) (n : ℕ) (t : ℝ) :
    dampedTrigAntideriv1D s a n t =
      cutIcc a (fun u ↦ (a / (2 * (n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * Real.pi * u / a) +
          s * (a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi)) *
            Real.sin (((n + 2 : ℕ) : ℝ) * Real.pi * u / a)) t := by
  unfold dampedTrigAntideriv1D; rfl

theorem abs_boxSin1D_le_one (a : ℝ) (q : ℕ) (t : ℝ) : |boxSin1D a q t| ≤ 1 :=
  abs_cutIcc_le zero_le_one (fun _ _ ↦ Real.abs_sin_le_one _) t

theorem abs_dampedSin1D_le_one (a : ℝ) (n : ℕ) (t : ℝ) : |dampedSin1D a n t| ≤ 1 :=
  abs_cutIcc_le zero_le_one (fun u _ ↦ by
    rw [abs_mul]; nlinarith [Real.abs_sin_le_one (Real.pi * u / a),
      Real.abs_sin_le_one ((n + 1 : ℝ) * Real.pi * u / a),
      abs_nonneg (Real.sin (Real.pi * u / a)),
      abs_nonneg (Real.sin ((n + 1 : ℝ) * Real.pi * u / a))]) t

theorem abs_dampedCosProd1D_le_one (a : ℝ) (n : ℕ) (t : ℝ) :
    |dampedCosProd1D a n t| ≤ 1 :=
  abs_cutIcc_le zero_le_one (fun u _ ↦ by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one (Real.pi * u / a),
      Real.abs_cos_le_one ((n + 1 : ℝ) * Real.pi * u / a),
      abs_nonneg (Real.cos (Real.pi * u / a)),
      abs_nonneg (Real.cos ((n + 1 : ℝ) * Real.pi * u / a))]) t

theorem lipschitzWith_boxSin1D {a : ℝ} (ha : 0 < a) (q : ℕ) :
    LipschitzWith ⟨(q : ℝ) * Real.pi / a, by positivity⟩ (boxSin1D a q) := by
  let L : ℝ≥0 := ⟨(q : ℝ) * Real.pi / a, by positivity⟩
  have hg_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin ((q : ℝ) * Real.pi * s / a))
      (((q : ℝ) * Real.pi / a) * Real.cos ((q : ℝ) * Real.pi * t / a)) t := fun t ↦
    ((Real.hasDerivAt_sin _).comp t (hasDerivAt_linear_angle q a t)).congr_deriv (mul_comm _ _)
  refine lipschitzWith_cutIcc
    (lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hg_d t).differentiableAt) fun t ↦ ?_)
    (by simp) (by simp [nat_mul_pi_mul_div_self ha.ne' q, Real.sin_nat_mul_pi])
  rw [(hg_d t).deriv]; change ‖((q : ℝ) * Real.pi / a) * Real.cos _‖ ≤ (L : ℝ)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg L.2]
  exact mul_le_of_le_one_right L.2 (Real.abs_cos_le_one _)

theorem dampedSin_end_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.sin (Real.pi * a / a) * Real.sin ((n + 1 : ℝ) * Real.pi * a / a) = 0 ∧
      (Real.pi / a) * Real.cos (Real.pi * a / a) * Real.sin ((n + 1 : ℝ) * Real.pi * a / a) +
        ((n + 1 : ℝ) * Real.pi / a) * Real.sin (Real.pi * a / a) *
          Real.cos ((n + 1 : ℝ) * Real.pi * a / a) = 0 := by
  have h1 : Real.pi * a / a = Real.pi := by field_simp [ha.ne']
  have h2 : (n + 1 : ℝ) * Real.pi * a / a = ((n + 1 : ℕ) : ℝ) * Real.pi := by
    simpa [Nat.cast_add] using nat_mul_pi_mul_div_self ha.ne' (n + 1)
  rw [h1, h2, Real.sin_pi, Real.sin_nat_mul_pi]; simp

theorem hasDerivAt_dampedSin1D {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    HasDerivAt (dampedSin1D a n) (dampedSinDeriv1D a n t) t := by
  refine hasDerivAt_cutIcc ha (fun s ↦ ?_) (by simp) (dampedSin_end_zero ha n).1
    (by simp) (dampedSin_end_zero ha n).2 t
  have h1 := (Real.hasDerivAt_sin (Real.pi * s / a)).comp s
    (by simpa using hasDerivAt_linear_angle 1 a s)
  have h2 := (Real.hasDerivAt_sin ((n + 1 : ℝ) * Real.pi * s / a)).comp s
    (hasDerivAt_linear_angle (n + 1) a s)
  exact (h1.mul h2).congr_deriv (by simp only [Function.comp_apply]; ring)

theorem lipschitzWith_dampedSin1D {a : ℝ} (ha : 0 < a) (n : ℕ) :
    LipschitzWith ⟨(Real.pi / a) + ((n + 1 : ℝ) * Real.pi / a), by positivity⟩
      (dampedSin1D a n) := by
  let L : ℝ≥0 := ⟨(Real.pi / a) + ((n + 1 : ℝ) * Real.pi / a), by positivity⟩
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_dampedSin1D ha n t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_dampedSin1D ha n t).deriv]
  change ‖dampedSinDeriv1D a n t‖ ≤ (L : ℝ)
  rw [Real.norm_eq_abs]
  refine abs_cutIcc_le L.2 (fun u _ ↦ ?_) t
  simp_rw [mul_assoc]
  refine (abs_add_mul_le (by positivity : 0 ≤ Real.pi / a)
    (by positivity : 0 ≤ (n + 1 : ℝ) * Real.pi / a)).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |Real.cos (Real.pi * u / a)| * |Real.sin ((n + 1 : ℝ) * Real.pi * u / a)| ≤ 1 := by
    nlinarith [Real.abs_cos_le_one (Real.pi * u / a),
      Real.abs_sin_le_one ((n + 1 : ℝ) * Real.pi * u / a),
      abs_nonneg (Real.cos (Real.pi * u / a)),
      abs_nonneg (Real.sin ((n + 1 : ℝ) * Real.pi * u / a))]
  have h2 : |Real.sin (Real.pi * u / a)| * |Real.cos ((n + 1 : ℝ) * Real.pi * u / a)| ≤ 1 := by
    nlinarith [Real.abs_sin_le_one (Real.pi * u / a),
      Real.abs_cos_le_one ((n + 1 : ℝ) * Real.pi * u / a),
      abs_nonneg (Real.sin (Real.pi * u / a)),
      abs_nonneg (Real.cos ((n + 1 : ℝ) * Real.pi * u / a))]
  simp_rw [mul_assoc] at h1 h2
  nlinarith [show (0 : ℝ) ≤ Real.pi / a by positivity,
    show (0 : ℝ) ≤ (n + 1 : ℝ) * Real.pi / a by positivity]

theorem continuous_dampedSinDeriv1D {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Continuous (dampedSinDeriv1D a n) :=
  continuous_cutIcc (by fun_prop) (by simp) (dampedSin_end_zero ha n).2

theorem hasDerivAt_dampedSinDeriv1D_of_mem_Ioo (a : ℝ) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo 0 a) :
    HasDerivAt (dampedSinDeriv1D a n) (dampedSinSecondDeriv1D a n t) t := by
  dsimp only [dampedSinDeriv1D, dampedSinSecondDeriv1D]
  rw [cutIcc_of_mem (Ioo_subset_Icc_self ht)]
  have h1 := by simpa using hasDerivAt_linear_angle 1 a t
  have h2 := hasDerivAt_linear_angle (n + 1) a t
  have hs1 := (Real.hasDerivAt_sin (Real.pi * t / a)).comp t h1
  have hc1 := (Real.hasDerivAt_cos (Real.pi * t / a)).comp t h1
  have hs2 := (Real.hasDerivAt_sin ((n + 1 : ℝ) * Real.pi * t / a)).comp t h2
  have hc2 := (Real.hasDerivAt_cos ((n + 1 : ℝ) * Real.pi * t / a)).comp t h2
  exact hasDerivAt_cutIcc_of_mem_Ioo
    ((((hc1.const_mul (Real.pi / a)).mul hs2).add
      ((hs1.const_mul ((n + 1 : ℝ) * Real.pi / a)).mul hc2)).congr_deriv
      (by simp only [Function.comp_apply]; ring)) ht

theorem continuous_dampedTrigAntideriv1D {s a : ℝ} (ha : 0 < a) (n : ℕ) :
    Continuous (dampedTrigAntideriv1D s a n) :=
  continuous_cutIcc (by fun_prop) (by simp) (by
    rw [nat_mul_pi_mul_div_self ha.ne' n, nat_mul_pi_mul_div_self ha.ne' (n + 2),
      Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]; ring)

theorem hasDerivAt_dampedTrigAntideriv1D_of_mem_Ioo {s a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Ioo 0 a) :
    HasDerivAt (dampedTrigAntideriv1D s a n)
      ((1 / 2 : ℝ) * Real.cos ((n : ℝ) * Real.pi * t / a) +
        (s / 2) * Real.cos (((n + 2 : ℕ) : ℝ) * Real.pi * t / a)) t := by
  dsimp only [dampedTrigAntideriv1D]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd1 := ((Real.hasDerivAt_sin ((n : ℝ) * Real.pi * t / a)).comp t
    (hasDerivAt_linear_angle n a t)).const_mul (a / (2 * (n : ℝ) * Real.pi))
  have hd2 := ((Real.hasDerivAt_sin (((n + 2 : ℕ) : ℝ) * Real.pi * t / a)).comp t
    (hasDerivAt_linear_angle (n + 2 : ℕ) a t)).const_mul
      (s * (a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi)))
  exact hasDerivAt_cutIcc_of_mem_Ioo
    ((hd1.add hd2).congr_deriv (by
      field_simp [ha.ne', hn_pos.ne', hn2, Real.pi_ne_zero])) ht

theorem abs_dampedTrigAntideriv1D_le {s a : ℝ} (ha : 0 < a) (hs : |s| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    |dampedTrigAntideriv1D s a n t| ≤ a / ((n : ℝ) * Real.pi) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine abs_cutIcc_le (by positivity) (fun u _ ↦ ?_) t
  have hc1 : 0 < a / (2 * (n : ℝ) * Real.pi) := by positivity
  have hc2 : 0 < a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi) := by positivity
  have htri : |(a / (2 * (n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * Real.pi * u / a) +
      s * (a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi)) *
        Real.sin (((n + 2 : ℕ) : ℝ) * Real.pi * u / a)| ≤
      a / (2 * (n : ℝ) * Real.pi) + a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc1, abs_of_pos hc2]
    have h1 := mul_le_of_le_one_right hc1.le (Real.abs_sin_le_one ((n : ℝ) * Real.pi * u / a))
    have h2 : |s| * (a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi)) *
        |Real.sin (((n + 2 : ℕ) : ℝ) * Real.pi * u / a)| ≤
        a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi) := by
      nlinarith [Real.abs_sin_le_one (((n + 2 : ℕ) : ℝ) * Real.pi * u / a),
        abs_nonneg s, abs_nonneg (Real.sin (((n + 2 : ℕ) : ℝ) * Real.pi * u / a)),
        show (0 : ℝ) ≤ |s| * (a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi)) by positivity]
    linarith
  have hle : a / (2 * ((n + 2 : ℕ) : ℝ) * Real.pi) ≤ a / (2 * (n : ℝ) * Real.pi) := by
    gcongr; linarith
  linarith [show a / (2 * (n : ℝ) * Real.pi) + a / (2 * (n : ℝ) * Real.pi) =
    a / ((n : ℝ) * Real.pi) by ring]

theorem integral_cos_mul_eq_zero {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..a, Real.cos ((k : ℝ) * Real.pi * t / a) = 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let F : ℝ → ℝ := fun t ↦ (a / ((k : ℝ) * Real.pi)) * Real.sin ((k : ℝ) * Real.pi * t / a)
  have hF : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt F (Real.cos ((k : ℝ) * Real.pi * t / a)) t := fun t _ ↦ by
    refine (((Real.hasDerivAt_sin _).comp t (hasDerivAt_linear_angle k a t)).const_mul
      (a / ((k : ℝ) * Real.pi))).congr_deriv ?_
    field_simp [ha.ne', hk_pos.ne', Real.pi_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous _).intervalIntegrable 0 a)]
  simp [F, nat_mul_pi_mul_div_self ha.ne' k, Real.sin_nat_mul_pi]

theorem integral_cos_sq_mul_eq {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..a, Real.cos ((k : ℝ) * Real.pi * t / a) ^ 2 = a / 2 := by
  have hcongr : ∀ t : ℝ, Real.cos ((k : ℝ) * Real.pi * t / a) ^ 2 =
      (1 + Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * t / a)) / 2 := fun t ↦ by
    have h2 : ((2 * k : ℕ) : ℝ) * Real.pi * t / a = 2 * ((k : ℝ) * Real.pi * t / a) := by
      push_cast; ring
    rw [h2, Real.cos_two_mul]; ring
  simp_rw [hcongr]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable 0 a),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_cos_mul_eq_zero ha (by omega : 1 ≤ 2 * k), add_zero]

theorem integral_sin_sq_mul_eq {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..a, Real.sin ((k : ℝ) * Real.pi * t / a) ^ 2 = a / 2 := by
  have hcongr : ∀ t : ℝ, Real.sin ((k : ℝ) * Real.pi * t / a) ^ 2 =
      1 - Real.cos ((k : ℝ) * Real.pi * t / a) ^ 2 := fun t ↦ by
    linarith [Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi * t / a)]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable 0 a),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_cos_sq_mul_eq ha hk]
  ring

theorem integral_dampedSin1D_sq {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..a, dampedSin1D a n t ^ 2 = a / 4 := by
  have hcongr : EqOn (fun t ↦ dampedSin1D a n t ^ 2)
      (fun t ↦ (Real.cos ((n : ℝ) * Real.pi * t / a) ^ 2 +
        Real.cos (((n + 2 : ℕ) : ℝ) * Real.pi * t / a) ^ 2 -
        Real.cos ((2 : ℕ) * Real.pi * t / a) -
        Real.cos (((2 * (n + 1) : ℕ) : ℝ) * Real.pi * t / a)) / 4) (uIcc 0 a) := by
    intro t ht; rw [uIcc_of_le ha.le] at ht; dsimp only [dampedSin1D]; rw [cutIcc_of_mem ht]
    set α := Real.pi * t / a; set β := (n + 1 : ℝ) * Real.pi * t / a
    have hsin : Real.sin α * Real.sin β = (Real.cos (β - α) - Real.cos (β + α)) / 2 := by
      rw [Real.cos_sub, Real.cos_add]; ring
    have hcos : 2 * Real.cos (β - α) * Real.cos (β + α) =
        Real.cos (2 * α) + Real.cos (2 * β) := by
      have h1 := Real.cos_sub (β + α) (β - α); have h2 := Real.cos_add (β + α) (β - α)
      have e1 : β + α - (β - α) = 2 * α := by ring
      have e2 : β + α + (β - α) = 2 * β := by ring
      rw [e1] at h1; rw [e2] at h2; linarith
    have ha1 : β - α = (n : ℝ) * Real.pi * t / a := by simp only [α, β]; ring
    have ha2 : β + α = ((n + 2 : ℕ) : ℝ) * Real.pi * t / a := by
      simp only [α, β]; push_cast; ring
    have ha3 : 2 * α = ((2 : ℕ) : ℝ) * Real.pi * t / a := by simp only [α]; push_cast; ring
    have ha4 : 2 * β = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi * t / a := by
      simp only [β]; push_cast; ring
    rw [hsin, ← ha1, ← ha2, ← ha3, ← ha4]; linear_combination -hcos / 4
  have hi : ∀ k : ℕ, IntervalIntegrable (fun t ↦ Real.cos ((k : ℝ) * Real.pi * t / a)) volume 0 a :=
    fun k ↦ (by fun_prop : Continuous _).intervalIntegrable 0 a
  have hisq : ∀ k : ℕ,
      IntervalIntegrable (fun t ↦ Real.cos ((k : ℝ) * Real.pi * t / a) ^ 2) volume 0 a :=
    fun k ↦ (by fun_prop : Continuous _).intervalIntegrable 0 a
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (((hisq n).add (hisq (n + 2))).sub (hi 2)) (hi (2 * (n + 1))),
    intervalIntegral.integral_sub ((hisq n).add (hisq (n + 2))) (hi 2),
    intervalIntegral.integral_add (hisq n) (hisq (n + 2)),
    integral_cos_sq_mul_eq ha hn, integral_cos_sq_mul_eq ha (by omega : 1 ≤ n + 2),
    integral_cos_mul_eq_zero ha (by omega : 1 ≤ 2),
    integral_cos_mul_eq_zero ha (by omega : 1 ≤ 2 * (n + 1))]
  ring

theorem integral_sin_mul_cos_sq {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..a,
      (Real.sin (Real.pi * t / a) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a)) ^ 2 = a / 4 := by
  have hcongr : ∀ t : ℝ,
      (Real.sin (Real.pi * t / a) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a)) ^ 2 =
      (Real.sin (((n + 2 : ℕ) : ℝ) * Real.pi * t / a) ^ 2 +
        Real.sin ((n : ℝ) * Real.pi * t / a) ^ 2 -
        Real.cos ((2 : ℕ) * Real.pi * t / a) +
        Real.cos (((2 * (n + 1) : ℕ) : ℝ) * Real.pi * t / a)) / 4 := by
    intro t; set α := Real.pi * t / a; set β := (n + 1 : ℝ) * Real.pi * t / a
    have hsc : Real.sin α * Real.cos β = (Real.sin (β + α) - Real.sin (β - α)) / 2 := by
      have h1 := Real.sin_add β α; have h2 := Real.sin_sub β α; linarith
    have hss : 2 * Real.sin (β + α) * Real.sin (β - α) =
        Real.cos (2 * α) - Real.cos (2 * β) := by
      have h1 := Real.cos_sub (β + α) (β - α); have h2 := Real.cos_add (β + α) (β - α)
      have e1 : β + α - (β - α) = 2 * α := by ring
      have e2 : β + α + (β - α) = 2 * β := by ring
      rw [e1] at h1; rw [e2] at h2; linarith
    have ha1 : β - α = (n : ℝ) * Real.pi * t / a := by simp only [α, β]; ring
    have ha2 : β + α = ((n + 2 : ℕ) : ℝ) * Real.pi * t / a := by
      simp only [α, β]; push_cast; ring
    have ha3 : 2 * α = ((2 : ℕ) : ℝ) * Real.pi * t / a := by simp only [α]; push_cast; ring
    have ha4 : 2 * β = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi * t / a := by
      simp only [β]; push_cast; ring
    rw [hsc, ← ha1, ← ha2, ← ha3, ← ha4]; linear_combination -hss / 4
  have hi : ∀ k : ℕ, IntervalIntegrable (fun t ↦ Real.cos ((k : ℝ) * Real.pi * t / a)) volume 0 a :=
    fun k ↦ (by fun_prop : Continuous _).intervalIntegrable 0 a
  have hisq : ∀ k : ℕ,
      IntervalIntegrable (fun t ↦ Real.sin ((k : ℝ) * Real.pi * t / a) ^ 2) volume 0 a :=
    fun k ↦ (by fun_prop : Continuous _).intervalIntegrable 0 a
  simp_rw [hcongr]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (((hisq (n + 2)).add (hisq n)).sub (hi 2)) (hi (2 * (n + 1))),
    intervalIntegral.integral_sub ((hisq (n + 2)).add (hisq n)) (hi 2),
    intervalIntegral.integral_add (hisq (n + 2)) (hisq n),
    integral_sin_sq_mul_eq ha (by omega : 1 ≤ n + 2), integral_sin_sq_mul_eq ha hn,
    integral_cos_mul_eq_zero ha (by omega : 1 ≤ 2),
    integral_cos_mul_eq_zero ha (by omega : 1 ≤ 2 * (n + 1))]
  ring

theorem integral_dampedSinDeriv1D_div_sq_lower {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 3 ≤ n) :
    Real.pi ^ 2 / (16 * a) ≤
      ∫ t in (0 : ℝ)..a, (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2 := by
  let A : ℝ → ℝ := fun t ↦
    (Real.pi / a) * Real.sin (Real.pi * t / a) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a)
  let B : ℝ → ℝ := fun t ↦
    (Real.pi / ((n + 1 : ℝ) * a)) *
      Real.cos (Real.pi * t / a) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a)
  have hpoint : ∀ t ∈ Icc (0 : ℝ) a,
      (1 / 2 : ℝ) * A t ^ 2 - B t ^ 2 ≤ (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2 := by
    intro t ht
    have hsum : dampedSinDeriv1D a n t / (n + 1 : ℝ) = A t + B t := by
      dsimp only [dampedSinDeriv1D]; rw [cutIcc_of_mem ht]; simp only [A, B]
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hn1, ha.ne']; ring
    rw [hsum]; nlinarith [sq_nonneg (A t + 2 * B t)]
  have hA_int : ∫ t in (0 : ℝ)..a, A t ^ 2 = Real.pi ^ 2 / (4 * a) := by
    have hA_eq : ∀ t : ℝ, A t ^ 2 = (Real.pi / a) ^ 2 *
        (Real.sin (Real.pi * t / a) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a)) ^ 2 := fun t ↦ by
      simp only [A]; ring
    simp_rw [hA_eq]
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos_sq ha (by omega : 1 ≤ n)]
    field_simp [ha.ne']
  have hB_int : ∫ t in (0 : ℝ)..a, B t ^ 2 ≤ Real.pi ^ 2 / (16 * a) := by
    have hB_le : ∀ t ∈ Icc (0 : ℝ) a, B t ^ 2 ≤ (Real.pi / (4 * a)) ^ 2 := fun t _ ↦ by
      have habs : |B t| ≤ Real.pi / (4 * a) := by
        simp only [B]
        have hc : 0 < Real.pi / ((n + 1 : ℝ) * a) := by positivity
        have hn4 : (4 : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
        calc
          |Real.pi / ((n + 1 : ℝ) * a) * Real.cos (Real.pi * t / a) *
              Real.sin ((n + 1 : ℝ) * Real.pi * t / a)|
            = Real.pi / ((n + 1 : ℝ) * a) * |Real.cos (Real.pi * t / a)| *
                |Real.sin ((n + 1 : ℝ) * Real.pi * t / a)| := by
              rw [abs_mul, abs_mul, abs_of_pos hc]
          _ ≤ Real.pi / ((n + 1 : ℝ) * a) * 1 * 1 := by
              gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
          _ ≤ Real.pi / (4 * a) := by rw [mul_one, mul_one]; gcongr
      calc B t ^ 2 = |B t| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.pi / (4 * a)) ^ 2 := by gcongr
    calc
      ∫ t in (0 : ℝ)..a, B t ^ 2 ≤ ∫ _ in (0 : ℝ)..a, (Real.pi / (4 * a)) ^ 2 :=
        intervalIntegral.integral_mono_on ha.le
          ((by unfold B; fun_prop : Continuous B).pow 2 |>.intervalIntegrable 0 a)
          intervalIntegrable_const hB_le
      _ = Real.pi ^ 2 / (16 * a) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [ha.ne']; ring
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t ↦ (1 / 2 : ℝ) * A t ^ 2 - B t ^ 2)
    (g := fun t ↦ (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2) ha.le
    ((by unfold A B; fun_prop : Continuous _).intervalIntegrable 0 a)
    (((continuous_dampedSinDeriv1D ha n).div_const _).pow 2 |>.intervalIntegrable 0 a) hpoint
  rw [intervalIntegral.integral_sub
      ((by unfold A; fun_prop : Continuous _).intervalIntegrable 0 a)
      ((by unfold B; fun_prop : Continuous _).intervalIntegrable 0 a),
    intervalIntegral.integral_const_mul, hA_int] at hmono
  linarith [show 1 / 2 * (Real.pi ^ 2 / (4 * a)) - Real.pi ^ 2 / (16 * a) =
    Real.pi ^ 2 / (16 * a) by ring]

theorem integral_dampedSinDeriv1D_div_sq_upper {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ t in (0 : ℝ)..a, (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2 ≤
      4 * Real.pi ^ 2 / a := by
  have hle : ∀ t ∈ Icc (0 : ℝ) a,
      (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2 ≤ (2 * Real.pi / a) ^ 2 := by
    intro t ht
    have habs : |dampedSinDeriv1D a n t / (n + 1 : ℝ)| ≤ 2 * Real.pi / a := by
      dsimp only [dampedSinDeriv1D]
      rw [cutIcc_of_mem ht, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
      have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnum : |(Real.pi / a) * Real.cos (Real.pi * t / a) *
            Real.sin ((n + 1 : ℝ) * Real.pi * t / a) +
          ((n + 1 : ℝ) * Real.pi / a) * Real.sin (Real.pi * t / a) *
            Real.cos ((n + 1 : ℝ) * Real.pi * t / a)| ≤ (n + 1 : ℝ) * (2 * Real.pi / a) := by
        simp_rw [mul_assoc]
        refine (abs_add_mul_le (by positivity : 0 ≤ Real.pi / a)
          (by positivity : 0 ≤ (n + 1 : ℝ) * Real.pi / a)).trans ?_
        rw [abs_mul, abs_mul]
        have h1 :
            |Real.cos (Real.pi * t / a)| * |Real.sin ((n + 1 : ℝ) * Real.pi * t / a)| ≤ 1 := by
          nlinarith [Real.abs_cos_le_one (Real.pi * t / a),
            Real.abs_sin_le_one ((n + 1 : ℝ) * Real.pi * t / a),
            abs_nonneg (Real.cos (Real.pi * t / a)),
            abs_nonneg (Real.sin ((n + 1 : ℝ) * Real.pi * t / a))]
        have h2 :
            |Real.sin (Real.pi * t / a)| * |Real.cos ((n + 1 : ℝ) * Real.pi * t / a)| ≤ 1 := by
          nlinarith [Real.abs_sin_le_one (Real.pi * t / a),
            Real.abs_cos_le_one ((n + 1 : ℝ) * Real.pi * t / a),
            abs_nonneg (Real.sin (Real.pi * t / a)),
            abs_nonneg (Real.cos ((n + 1 : ℝ) * Real.pi * t / a))]
        simp_rw [mul_assoc] at h1 h2
        calc
          Real.pi / a *
              (|Real.cos (Real.pi * t / a)| * |Real.sin ((n + 1 : ℝ) * (Real.pi * t) / a)|) +
            (n + 1 : ℝ) * Real.pi / a *
              (|Real.sin (Real.pi * t / a)| * |Real.cos ((n + 1 : ℝ) * (Real.pi * t) / a)|)
            ≤ Real.pi / a * 1 + (n + 1 : ℝ) * Real.pi / a * 1 := by gcongr
          _ ≤ (n + 1 : ℝ) * Real.pi / a + (n + 1 : ℝ) * Real.pi / a := by
              rw [mul_one, mul_one]
              gcongr
              nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
          _ = (n + 1 : ℝ) * (2 * Real.pi / a) := by ring
      calc _ ≤ ((n + 1 : ℝ) * (2 * Real.pi / a)) / (n + 1 : ℝ) := by gcongr
        _ = 2 * Real.pi / a := mul_div_cancel_left₀ _ (by positivity)
    calc (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2
        = |dampedSinDeriv1D a n t / (n + 1 : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * Real.pi / a) ^ 2 := by gcongr
  calc
    ∫ t in (0 : ℝ)..a, (dampedSinDeriv1D a n t / (n + 1 : ℝ)) ^ 2 ≤
        ∫ _ in (0 : ℝ)..a, (2 * Real.pi / a) ^ 2 :=
      intervalIntegral.integral_mono_on ha.le
        (((continuous_dampedSinDeriv1D ha n).div_const _).pow 2 |>.intervalIntegrable 0 a)
        intervalIntegrable_const hle
    _ = 4 * Real.pi ^ 2 / a := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [ha.ne']; ring

theorem integral_dampedSinDeriv1D_mul_deriv {a : ℝ} (ha : 0 < a) (n : ℕ)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t) (hψ'_cont : Continuous ψ') :
    ∫ t in (0 : ℝ)..a, dampedSinDeriv1D a n t * ψ' t =
      - ∫ t in (0 : ℝ)..a, dampedSinSecondDeriv1D a n t * ψ t := by
  refine integral_cutIcc_mul_deriv ha (continuous_dampedSinDeriv1D ha n).continuousOn
    (cutIcc_zero ha.le (by simp)) (cutIcc_right ha.le (dampedSin_end_zero ha n).2)
    (fun _ ht ↦ hasDerivAt_dampedSinDeriv1D_of_mem_Ioo a n ht) ?_ hψ hψ'_cont
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ha.le]
  refine (by fun_prop : Continuous fun t ↦
    -((n + 1 : ℝ) * Real.pi / a) ^ 2 *
        (Real.sin (Real.pi * t / a) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a)) -
      (Real.pi / a) ^ 2 *
        (Real.sin (Real.pi * t / a) * Real.sin ((n + 1 : ℝ) * Real.pi * t / a)) +
      2 * (Real.pi / a) * ((n + 1 : ℝ) * Real.pi / a) *
        (Real.cos (Real.pi * t / a) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a))).continuousOn.congr
    fun t ht ↦ ?_
  dsimp only [dampedSinSecondDeriv1D]; exact cutIcc_of_mem ht _

theorem integral_dampedTrig_mul {s a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} (hg_int : IntervalIntegrable g volume 0 a)
    (hg_eq : ∀ t ∈ Ioo 0 a,
      (1 / 2 : ℝ) * Real.cos ((n : ℝ) * Real.pi * t / a) +
        (s / 2) * Real.cos (((n + 2 : ℕ) : ℝ) * Real.pi * t / a) = g t)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t) (hψ'_cont : Continuous ψ') :
    ∫ t in (0 : ℝ)..a, g t * ψ t =
      - ∫ t in (0 : ℝ)..a, dampedTrigAntideriv1D s a n t * ψ' t := by
  have h := integral_cutIcc_mul_deriv ha
    (continuous_dampedTrigAntideriv1D (s := s) ha n).continuousOn
    (cutIcc_zero ha.le (by simp))
    (cutIcc_right ha.le (by
      rw [nat_mul_pi_mul_div_self ha.ne' n, nat_mul_pi_mul_div_self ha.ne' (n + 2),
        Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]; ring))
    (fun t ht ↦ (hasDerivAt_dampedTrigAntideriv1D_of_mem_Ioo ha hn ht).congr_deriv (hg_eq t ht))
    hg_int hψ hψ'_cont
  linarith

theorem integral_dampedSin1D_mul {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t) (hψ'_cont : Continuous ψ') :
    ∫ t in (0 : ℝ)..a, dampedSin1D a n t * ψ t =
      - ∫ t in (0 : ℝ)..a, dampedTrigAntideriv1D (-1) a n t * ψ' t := by
  refine integral_dampedTrig_mul ha hn
    ((lipschitzWith_dampedSin1D ha n).continuous.intervalIntegrable 0 a)
    (fun t ht ↦ ?_) hψ hψ'_cont
  dsimp only [dampedSin1D]; rw [cutIcc_of_mem (Ioo_subset_Icc_self ht) _]
  have hsub : (n : ℝ) * Real.pi * t / a = (n + 1 : ℝ) * Real.pi * t / a - Real.pi * t / a := by ring
  have hadd : ((n + 2 : ℕ) : ℝ) * Real.pi * t / a =
      (n + 1 : ℝ) * Real.pi * t / a + Real.pi * t / a := by push_cast; ring
  rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring

theorem integral_dampedCosProd1D_mul {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t) (hψ'_cont : Continuous ψ') :
    ∫ t in (0 : ℝ)..a, dampedCosProd1D a n t * ψ t =
      - ∫ t in (0 : ℝ)..a, dampedTrigAntideriv1D 1 a n t * ψ' t := by
  refine integral_dampedTrig_mul ha hn ?_ (fun t ht ↦ ?_) hψ hψ'_cont
  · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ha.le]
    refine (by fun_prop : Continuous fun t ↦
      Real.cos (Real.pi * t / a) * Real.cos ((n + 1 : ℝ) * Real.pi * t / a)).continuousOn.congr
      fun t ht ↦ ?_
    dsimp only [dampedCosProd1D]; exact cutIcc_of_mem ht _
  · dsimp only [dampedCosProd1D]; rw [cutIcc_of_mem (Ioo_subset_Icc_self ht) _]
    have hsub : (n : ℝ) * Real.pi * t / a =
        (n + 1 : ℝ) * Real.pi * t / a - Real.pi * t / a := by ring
    have hadd : ((n + 2 : ℕ) : ℝ) * Real.pi * t / a =
        (n + 1 : ℝ) * Real.pi * t / a + Real.pi * t / a := by push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring

theorem dampedSinSecondDeriv1D_decomp (a : ℝ) (n : ℕ) (t : ℝ) :
    dampedSinSecondDeriv1D a n t =
      -((n + 1 : ℝ) * Real.pi / a) ^ 2 * dampedSin1D a n t -
        (Real.pi / a) ^ 2 * dampedSin1D a n t +
        2 * (Real.pi / a) * ((n + 1 : ℝ) * Real.pi / a) * dampedCosProd1D a n t := by
  by_cases ht : t ∈ Icc 0 a <;>
    simp only [dampedSinSecondDeriv1D, dampedSin1D, dampedCosProd1D, cutIcc, ht, ↓reduceIte]; ring

/-! ### 3D Coordinate Equivalence and Fubini Integration -/

/-- Unique coordinate index in `Fin 3` distinct from `j` and `m`. -/
@[expose]
def thirdCoord (j m : Fin 3) : Fin 3 :=
  if j ≠ 0 ∧ m ≠ 0 then 0 else if j ≠ 1 ∧ m ≠ 1 then 1 else 2

theorem thirdCoord_ne_left {j m : Fin 3} (hjm : j ≠ m) : thirdCoord j m ≠ j := by
  fin_cases j <;> fin_cases m <;> simp_all [thirdCoord]

theorem thirdCoord_ne_right {j m : Fin 3} (hjm : j ≠ m) : thirdCoord j m ≠ m := by
  fin_cases j <;> fin_cases m <;> simp_all [thirdCoord]

theorem fin3_eq_or_eq_or_eq {j m l : Fin 3}
    (hjm : j ≠ m) (hlj : l ≠ j) (hlm : l ≠ m) (i : Fin 3) : i = j ∨ i = m ∨ i = l := by
  fin_cases j <;> fin_cases m <;> fin_cases l <;> fin_cases i <;> simp_all

/-- Relative index of `i₂` in `Fin 2` after removing `i₁` from `Fin 3`. -/
@[expose]
def secondIdx (i₁ i₂ : Fin 3) : Fin 2 :=
  if h : i₂.1 < i₁.1 then ⟨i₂.1, by omega⟩
  else ⟨i₂.1 - 1, by have := i₁.2; have := i₂.2; omega⟩

/-- Measure-preserving coordinate splitting `ℝ³ ≃ᵐ ℝ × (ℝ × ℝ)` along `(i₁, i₂, i₃)`. -/
def coordEquiv3 (i₁ i₂ : Fin 3) : Euclid3 ≃ᵐ (ℝ × (ℝ × ℝ)) :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i₁)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) (secondIdx i₁ i₂)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ))))))

theorem measurePreserving_coordEquiv3 (i₁ i₂ : Fin 3) :
    MeasurePreserving (coordEquiv3 i₁ i₂) volume volume := by
  unfold coordEquiv3
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i₁)).trans ?_
  refine (MeasurePreserving.id volume).prod ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) (secondIdx i₁ i₂)).trans ?_
  exact (MeasurePreserving.id volume).prod (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ))

theorem coordEquiv3_apply {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (x : Euclid3) :
    coordEquiv3 i₁ i₂ x = (x i₁, (x i₂, x i₃)) := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> first | contradiction | rfl

theorem coordEquiv3_symm_apply_fst {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (t₁ t₂ t₃ : ℝ) :
    (coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃)) i₁ = t₁ := by
  have h := congrArg Prod.fst ((coordEquiv3 i₁ i₂).apply_symm_apply (t₁, (t₂, t₃)))
  rwa [coordEquiv3_apply h12 h13 h23] at h

theorem coordEquiv3_symm_apply_snd {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (t₁ t₂ t₃ : ℝ) :
    (coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃)) i₂ = t₂ := by
  have h := congrArg (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1)
    ((coordEquiv3 i₁ i₂).apply_symm_apply (t₁, (t₂, t₃)))
  rwa [coordEquiv3_apply h12 h13 h23] at h

theorem coordEquiv3_symm_apply_thd {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (t₁ t₂ t₃ : ℝ) :
    (coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃)) i₃ = t₃ := by
  have h := congrArg (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2)
    ((coordEquiv3 i₁ i₂).apply_symm_apply (t₁, (t₂, t₃)))
  rwa [coordEquiv3_apply h12 h13 h23] at h

theorem integral_euclid3_eq (i₁ i₂ : Fin 3) {f : Euclid3 → ℝ} (hf : Integrable f volume) :
    ∫ x : Euclid3, f x =
      ∫ t₁ : ℝ, ∫ t₂ : ℝ, ∫ t₃ : ℝ, f ((coordEquiv3 i₁ i₂).symm (t₁, (t₂, t₃))) := by
  let e := coordEquiv3 i₁ i₂
  have hmp := measurePreserving_coordEquiv3 i₁ i₂
  have hint_prod : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ f (e.symm p))
      (volume.prod (volume.prod volume)) := by
    rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
    exact (hmp.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hf
  rw [← (hmp.symm e).integral_comp' f, Measure.volume_eq_prod, Measure.volume_eq_prod,
    integral_prod _ hint_prod]
  refine integral_congr_ae ?_
  filter_upwards [hint_prod.prod_right_ae] with t₁ ht₁; exact integral_prod _ ht₁

theorem integrable_euclid3_separable {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {f₁ f₂ f₃ : ℝ → ℝ} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (hf₃ : Integrable f₃ volume) :
    Integrable (fun x : Euclid3 ↦ f₁ (x i₁) * f₂ (x i₂) * f₃ (x i₃)) volume := by
  let e := coordEquiv3 i₁ i₂
  rw [← ((measurePreserving_coordEquiv3 i₁ i₂).symm e).integrable_comp_emb
    e.symm.measurableEmbedding, Measure.volume_eq_prod, Measure.volume_eq_prod]
  refine (hf₁.mul_prod (hf₂.mul_prod hf₃)).congr (Filter.Eventually.of_forall fun ⟨t₁, t₂, t₃⟩ ↦ ?_)
  dsimp only [Function.comp_apply, e]
  rw [coordEquiv3_symm_apply_fst h12 h13 h23, coordEquiv3_symm_apply_snd h12 h13 h23,
    coordEquiv3_symm_apply_thd h12 h13 h23]; ring

theorem integral_euclid3_separable {i₁ i₂ i₃ : Fin 3}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (f₁ f₂ f₃ : ℝ → ℝ) :
    ∫ x : Euclid3, f₁ (x i₁) * f₂ (x i₂) * f₃ (x i₃) =
      (∫ t : ℝ, f₁ t) * (∫ t : ℝ, f₂ t) * (∫ t : ℝ, f₃ t) := by
  let e := coordEquiv3 i₁ i₂
  rw [← ((measurePreserving_coordEquiv3 i₁ i₂).symm e).integral_comp'
    (fun x ↦ f₁ (x i₁) * f₂ (x i₂) * f₃ (x i₃)), Measure.volume_eq_prod, Measure.volume_eq_prod]
  have hcongr : (fun p : ℝ × (ℝ × ℝ) ↦
      f₁ ((e.symm p) i₁) * f₂ ((e.symm p) i₂) * f₃ ((e.symm p) i₃)) =
      fun p : ℝ × (ℝ × ℝ) ↦ f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2) := by
    ext ⟨t₁, t₂, t₃⟩; dsimp only [e]
    rw [coordEquiv3_symm_apply_fst h12 h13 h23, coordEquiv3_symm_apply_snd h12 h13 h23,
      coordEquiv3_symm_apply_thd h12 h13 h23]; ring
  rw [hcongr, integral_prod_mul f₁ (fun q : ℝ × ℝ ↦ f₂ q.1 * f₃ q.2),
    integral_prod_mul f₂ f₃, mul_assoc]

theorem integrable_cutIcc {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (cutIcc a g) volume := by
  have heq : cutIcc a g = (Icc 0 a).indicator g := by ext u; simp [cutIcc, indicator]
  rw [heq, integrable_indicator_iff measurableSet_Icc]; exact hg.integrableOn_Icc

theorem integrable_cutIcc_sub (c : ℝ) {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t : ℝ ↦ cutIcc a g (t - c)) volume :=
  ((measurePreserving_sub_right volume c).integrable_comp_emb
    (Homeomorph.subRight c).measurableEmbedding).mpr (integrable_cutIcc hg)

theorem integral_shift_cutIcc {a : ℝ} (ha : 0 < a) (c : ℝ) (g : ℝ → ℝ) :
    ∫ t : ℝ, cutIcc a g (t - c) = ∫ u in (0 : ℝ)..a, g u := by
  have heq : (fun t : ℝ ↦ cutIcc a g (t - c)) =
      (Icc c (c + a)).indicator (fun t ↦ g (t - c)) := by
    ext t; simp only [cutIcc, indicator, mem_Icc]
    split_ifs with h1 h2
    · rfl
    · exfalso; apply h2; constructor <;> linarith
    · exfalso; apply h1; constructor <;> linarith
    · rfl
  rw [heq, integral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : c ≤ c + a),
    intervalIntegral.integral_comp_sub_right (f := g) c, sub_self, add_sub_cancel_left]


end Papers.arxiv_2306_10604

end
