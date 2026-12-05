module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniya Burtseva, Lech Maligranda, "A new
   result on boundedness of the Riesz potential in central Morrey-Orlicz spaces",
   arXiv:2302.09538, https://arxiv.org/abs/2302.09538. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction
public import Papers.arxiv_2302_09538.WeakAndLemmaOne

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Properties of Central Morrey–Orlicz Spaces: Nontriviality and Embeddings

This module formalizes the structural properties of central Morrey–Orlicz spaces `M^{Φ, λ}(0)`
(formalized in Lean with standard Lean axioms):

## Main declarations

* **Nontriviality**: `shiftedUnitBallIndicator`, `memCentralMorreyOrlicz_shiftedUnitBallIndicator`,
  `proposition1`, and `proposition1_norm`, proving that for `n ≥ 1`, `M^{Φ, λ}(0) ≠ {0}` if and
  only if `0 ≤ λ`.
* **Classical central Morrey embeddings**: `classical_centralMorrey_ballENorm_le`,
  `classical_centralMorreyOrliczENorm_le`, `classical_centralMorrey_embedding`,
  `classical_centralMorrey_embedding_lt_one`, and `classical_centralMorrey_embedding_one_lt`.
* **Inclusion characterization for central Morrey–Orlicz spaces**: `EmbeddingCondI`,
  `EmbeddingCondII`, `proposition2_bounded`, `proposition2`, `embeddingCondI_power`,
  `embeddingCondII_power`, `not_embeddingCondI_power_of_lt`, and
  `proposition2_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (Proposition 1 /
`\label{nontrivial}`, classical central Morrey embedding `(4)`, and Proposition 2).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section BallVolumeHelpers

private lemma ball_volume_eq_ofReal {n : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      ENNReal.ofReal
        (r ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by
  have h1_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hhaar :=
    Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 hr
  rw [finrank_euclideanSpace_fin] at hhaar
  conv_lhs =>
    rw [hhaar, ← ENNReal.ofReal_toReal h1_top, ← ENNReal.ofReal_mul (pow_nonneg hr.le n)]

private lemma ball_volume_toReal_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne

private lemma exists_ball_volume_eq {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    ∃ r : ℝ, 0 < r ∧
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) = ENNReal.ofReal v := by
  set v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hv₁ : 0 < v₁ := ball_volume_toReal_pos zero_lt_one
  set r : ℝ := (v / v₁) ^ (1 / (n : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hv hv₁) _
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨r, hr, ?_⟩
  rw [ball_volume_eq_ofReal hr]
  have hrn : r ^ n = v / v₁ := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hv hv₁).le,
      one_div_mul_cancel hn_ne, Real.rpow_one]
  rw [hrn, div_mul_cancel₀ v hv₁.ne']

private lemma isYoungFunction_ofRealYoung' (Φ : MusielakOrliczSeq.OrliczFun) :
    IsYoungFunction (ofRealYoung Φ) := by
  simpa [ofRealYoung_def] using Φ.isYoungFunction

end BallVolumeHelpers

section PropositionOne

/-- Indicator of the unit ball centered at `(R, 0, ..., 0)` in `EuclideanSpace ℝ (Fin n)`
for `n ≥ 1`. -/
def shiftedUnitBallIndicator (n : ℕ) (hn : 0 < n) (R : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  (Metric.ball (EuclideanSpace.single ⟨0, hn⟩ R) 1).indicator (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `shiftedUnitBallIndicator`. -/
theorem shiftedUnitBallIndicator_def (n : ℕ) (hn : 0 < n) (R : ℝ) :
    shiftedUnitBallIndicator n hn R =
      (Metric.ball (EuclideanSpace.single ⟨0, hn⟩ R) 1).indicator (fun _ ↦ (1 : ℝ)) := rfl

/-- Pointwise evaluation of `shiftedUnitBallIndicator`. -/
@[simp, grind =]
theorem shiftedUnitBallIndicator_apply (n : ℕ) (hn : 0 < n) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    shiftedUnitBallIndicator n hn R x =
      (Metric.ball (EuclideanSpace.single ⟨0, hn⟩ R) 1).indicator (fun _ ↦ (1 : ℝ)) x := rfl

private lemma norm_euclideanSpace_single_zero {n : ℕ} (hn : 0 < n) (R : ℝ) :
    ‖(EuclideanSpace.single (⟨0, hn⟩ : Fin n) R : EuclideanSpace ℝ (Fin n))‖ = |R| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

private lemma ball_inter_shiftedUnitBall_eq_empty {n : ℕ} (hn : 0 < n) {R r : ℝ}
    (hR : 1 < R) (hr : r ≤ R - 1) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
      Metric.ball (EuclideanSpace.single ⟨0, hn⟩ R) 1 = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_empty_iff_false, iff_false,
    not_and, not_lt]
  intro hx1
  have hnorm :
      ‖(EuclideanSpace.single (⟨0, hn⟩ : Fin n) R : EuclideanSpace ℝ (Fin n))‖ = R := by
    rw [norm_euclideanSpace_single_zero, abs_of_pos (zero_lt_one.trans hR)]
  calc (1 : ℝ) ≤ R - r := by linarith
    _ ≤ R - ‖x‖ := by linarith
    _ = ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) R‖ - ‖x‖ := by rw [hnorm]
    _ ≤ ‖x - EuclideanSpace.single (⟨0, hn⟩ : Fin n) R‖ := by
      have h := norm_sub_norm_le (EuclideanSpace.single (⟨0, hn⟩ : Fin n) R) x
      rw [norm_sub_rev] at h
      exact h
    _ = dist x (EuclideanSpace.single ⟨0, hn⟩ R) := (dist_eq_norm _ _).symm

private lemma ball_inter_shiftedUnitBall_nonempty {n : ℕ} (hn : 0 < n) {R r : ℝ}
    (hR : 1 < R) (hr : R - 1 < r) :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩
      Metric.ball (EuclideanSpace.single ⟨0, hn⟩ R) 1).Nonempty := by
  set x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ R
  have hx₀ : ‖x₀‖ = R := by
    rw [norm_euclideanSpace_single_zero, abs_of_pos (zero_lt_one.trans hR)]
  rcases lt_or_ge R r with hRr | hrR
  · refine ⟨x₀, mem_ball_zero_iff.2 (hx₀ ▸ hRr), mem_ball_self zero_lt_one⟩
  · set θ : ℝ := (r + R - 1) / (2 * R)
    have hR0 : 0 < R := zero_lt_one.trans hR
    have hθ0 : 0 < θ := div_pos (by linarith) (by positivity)
    have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    refine ⟨θ • x₀, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hθ0.le, hx₀]
      dsimp [θ]
      rw [div_mul_eq_mul_div, show 2 * R = R * 2 by ring, ← div_div,
        mul_div_cancel_right₀ _ hR0.ne']
      linarith
    · rw [mem_ball, dist_eq_norm, show θ • x₀ - x₀ = (θ - 1) • x₀ by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hθ1), hx₀]
      dsimp [θ]
      have heq : -((r + R - 1) / (2 * R) - 1) * R = (R - r + 1) / 2 := by
        field_simp [hR0.ne']
        ring
      rw [heq]
      linarith

/-- For `n ≥ 1`, `λ ≥ 0`, and `R > 1`, `shiftedUnitBallIndicator n hn R` belongs to
`M^{Φ, λ}(0)` for every Young function `Φ`. -/
theorem memCentralMorreyOrlicz_shiftedUnitBallIndicator {n : ℕ} (hn : 0 < n)
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 1 < R) :
    MemCentralMorreyOrlicz Φ lam (shiftedUnitBallIndicator n hn R) := by
  set x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ R
  set B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ 1
  have hloc : LocallyIntegrable (shiftedUnitBallIndicator n hn R) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_ball
  refine ⟨hloc, ?_⟩
  set w₀ : ℝ≥0∞ :=
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1)) ^ lam / volume B₁
  have hR1 : 0 < R - 1 := sub_pos.2 hR
  have hV_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1)) :=
    Metric.measure_ball_pos volume 0 hR1
  have hV_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1)) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hB₁_pos : 0 < volume B₁ := Metric.measure_ball_pos volume x₀ zero_lt_one
  have hB₁_top : volume B₁ ≠ ∞ := measure_ball_lt_top.ne
  have hw₀_pos : 0 < w₀ :=
    ENNReal.div_pos (ENNReal.rpow_pos hV_pos hV_top).ne' hB₁_top
  have hy_pos : 0 < youngInv Φ w₀ := youngInv_pos_of_pos hΦ hw₀_pos
  have hy_inv_lt : (youngInv Φ w₀)⁻¹ < ∞ := ENNReal.inv_lt_top.2 hy_pos
  refine lt_of_le_of_lt (centralMorreyOrliczENorm_le_iff.2 fun r hr ↦ ?_) hy_inv_lt
  rcases le_or_gt r (R - 1) with hr_le | hr_gt
  · have hae : shiftedUnitBallIndicator n hn R =ᵐ[volume.restrict (Metric.ball 0 r)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx_not : x ∉ B₁ := by
        intro hxB
        have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ B₁ := ⟨hx, hxB⟩
        rw [ball_inter_shiftedUnitBall_eq_empty hn hR hr_le] at hmem
        exact hmem
      dsimp only [B₁, x₀] at hx_not
      simp [shiftedUnitBallIndicator_apply, hx_not]
    rw [centralMorreyBallENorm_congr_ae hae, centralMorreyBallENorm_zero_of_map_zero hΦ.map_zero]
    exact zero_le
  · have hinter_pos :
        0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ B₁) :=
      (isOpen_ball.inter isOpen_ball).measure_pos volume
        (ball_inter_shiftedUnitBall_nonempty hn hR hr_gt)
    rw [shiftedUnitBallIndicator_def,
      centralMorreyBallENorm_indicator_one hΦ lam hr measurableSet_ball.nullMeasurableSet
        hinter_pos]
    refine ENNReal.inv_le_inv.2 (monotone_youngInv Φ ?_)
    have hnum : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1)) ^ lam ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ lam :=
      ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball hr_gt.le)) hlam
    have hden : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ B₁) ≤ volume B₁ :=
      measure_mono inter_subset_right
    exact (ENNReal.div_le_div_right hnum _).trans (ENNReal.div_le_div_left hden _)

/-- Nontriviality characterization of central Morrey–Orlicz spaces (`n ≥ 1`):
`M^{Φ, λ}(0)` contains a function not almost everywhere equal to `0` if and only if `0 ≤ λ`. -/
theorem proposition1 {n : ℕ} (hn : 0 < n) (Φ : MusielakOrliczSeq.OrliczFun) (lam : ℝ) :
    (∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Φ) lam f ∧ ¬ f =ᵐ[volume] 0) ↔ 0 ≤ lam := by
  constructor
  · rintro ⟨f, hf, hne⟩
    by_contra hlam
    push Not at hlam
    have hΦ := (isYoungFunction_ofRealYoung' Φ)
    have hnorm0 : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≠ 0 := by
      intro h0
      rw [centralMorreyOrliczENorm_eq_zero_iff hΦ hf.aestronglyMeasurable] at h0
      exact hne (h0.mono fun x hx ↦ by simpa using hx)
    have hnorm_top : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≠ ∞ := hf.2.ne
    set c : ℝ≥0 := (centralMorreyOrliczENorm (ofRealYoung Φ) lam f).toNNReal
    have hc0 : 0 < c := ENNReal.toNNReal_pos hnorm0 hnorm_top
    have hc_eq : (c : ℝ≥0∞) = centralMorreyOrliczENorm (ofRealYoung Φ) lam f :=
      ENNReal.coe_toNNReal hnorm_top
    have hf_ball_zero : ∀ k : ℕ,
        f =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))] 0 := by
      intro k
      set t₀ : ℝ := (k : ℝ) + 1
      have ht₀ : 0 < t₀ := by positivity
      have hint_le : ∀ r : ℝ, t₀ < r →
          ∫⁻ x in Metric.ball 0 t₀, ofRealYoung Φ (‖f x‖₊ / c) ≤
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ lam := by
        intro r hr
        have hball : centralMorreyBallENorm (ofRealYoung Φ) lam r f ≤ (c : ℝ≥0∞) :=
          (centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Φ) lam
            (ht₀.trans hr) f).trans_eq hc_eq.symm
        have hmod := (centralMorreyBallENorm_le_coe_iff hΦ hf.aestronglyMeasurable.restrict
          hc0).1 hball
        have hV_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
          Metric.measure_ball_pos volume 0 (ht₀.trans hr)
        have hV_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ∞ :=
          measure_ball_lt_top.ne
        rw [ENNReal.rpow_neg] at hmod
        have hinv := (ENNReal.inv_mul_le_iff
          (ENNReal.rpow_pos hV_pos hV_top).ne'
          (ENNReal.rpow_ne_top_of_ne_zero hV_pos.ne' hV_top)).1 hmod
        rw [mul_one] at hinv
        exact (lintegral_mono_set (Metric.ball_subset_ball hr.le)).trans hinv
      have htend :
          Tendsto (fun r : ℝ ↦ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ lam)
            atTop (𝓝 0) := by
        set v₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
        have hv₁ : 0 < v₁ := ball_volume_toReal_pos zero_lt_one
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hnlam : n * lam < 0 := mul_neg_of_pos_of_neg hn_pos hlam
        have hreal : Tendsto (fun r : ℝ ↦ (r ^ n * v₁) ^ lam) atTop (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ ↦ r ^ ((n : ℝ) * lam) * v₁ ^ lam) atTop
              (𝓝 (0 * v₁ ^ lam)) := by
            simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.2 hnlam)).mul_const
              (v₁ ^ lam)
          rw [zero_mul] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with r hr
          rw [Real.mul_rpow (pow_nonneg hr.le n) hv₁.le, ← Real.rpow_natCast r n,
            ← Real.rpow_mul hr.le]
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.tendsto_ofReal hreal).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with r hr
        rw [ball_volume_eq_ofReal hr, ENNReal.ofReal_rpow_of_pos
          (mul_pos (pow_pos hr n) hv₁)]
      have hint0 : ∫⁻ x in Metric.ball 0 t₀, ofRealYoung Φ (‖f x‖₊ / c) = 0 :=
        nonpos_iff_eq_zero.1
          (le_of_tendsto_of_tendsto tendsto_const_nhds htend (eventually_gt_atTop t₀ |>.mono
            fun r hr ↦ hint_le r hr))
      have hmeas : AEMeasurable (fun x ↦ ofRealYoung Φ (‖f x‖₊ / c))
          (volume.restrict (Metric.ball 0 t₀)) :=
        (isYoungFunction_ofRealYoung' Φ).measurable.comp_aemeasurable
          (hf.aestronglyMeasurable.restrict.nnNorm.aemeasurable.div_const c)
      have hae0 := (lintegral_eq_zero_iff' hmeas).1 hint0
      filter_upwards [hae0] with x hx
      have hx' : Φ ((‖f x‖₊ / c : ℝ≥0) : ℝ) = 0 := by
        simp only [ofRealYoung_apply, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
        exact le_antisymm hx (Φ.nonneg (NNReal.coe_nonneg _))
      have hdiv0 : ((‖f x‖₊ / c : ℝ≥0) : ℝ) = 0 :=
        (Φ.eq_zero_iff (NNReal.coe_nonneg _)).1 hx'
      rw [NNReal.coe_div, div_eq_zero_iff] at hdiv0
      rcases hdiv0 with hfx | hc_eq0
      · simpa using hfx
      · exact absurd (NNReal.coe_eq_zero.1 hc_eq0) hc0.ne'
    have hUnion :
        (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 (hk.trans (by linarith))⟩
    have hnull : volume {x | f x ≠ 0} = 0 := by
      have hsub : {x | f x ≠ 0} ⊆ ⋃ k : ℕ, Metric.ball 0 ((k : ℝ) + 1) ∩ {x | f x ≠ 0} :=
        fun x hx ↦ by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hUnion ▸ mem_univ x)
          exact mem_iUnion.2 ⟨k, hk, hx⟩
      refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_))
      refine (tsum_eq_zero_iff.2 fun k ↦ ?_).le
      rw [inter_comm, ← Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet]
      exact ae_iff.1 (hf_ball_zero k)
    exact hne (ae_iff.2 hnull)
  · intro hlam
    refine ⟨shiftedUnitBallIndicator n hn 2,
      memCentralMorreyOrlicz_shiftedUnitBallIndicator hn (isYoungFunction_ofRealYoung' Φ)
        hlam one_lt_two, ?_⟩
    intro hae
    have hpos :
        0 < volume (Metric.ball (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (2 : ℝ) :
          EuclideanSpace ℝ (Fin n)) 1) :=
      Metric.measure_ball_pos volume _ zero_lt_one
    have hnull :
        volume (Metric.ball (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (2 : ℝ) :
          EuclideanSpace ℝ (Fin n)) 1) = 0 := by
      refine nonpos_iff_eq_zero.1 ((measure_mono fun x hx ↦ ?_).trans_eq (ae_iff.1 hae))
      change shiftedUnitBallIndicator n hn 2 x ≠ 0
      simp [shiftedUnitBallIndicator_apply, hx]
    exact hpos.ne' hnull

/-- Seminorm-based nontriviality characterization of central Morrey–Orlicz spaces (`n ≥ 1`):
`M^{Φ, λ}(0)` contains an element with nonzero seminorm if and only if `0 ≤ λ`. -/
theorem proposition1_norm {n : ℕ} (hn : 0 < n) (Φ : MusielakOrliczSeq.OrliczFun) (lam : ℝ) :
    (∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Φ) lam f ∧
          centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≠ 0) ↔ 0 ≤ lam := by
  rw [← proposition1 hn Φ lam]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  rw [not_iff_not,
    centralMorreyOrliczENorm_eq_zero_iff (isYoungFunction_ofRealYoung' Φ) hf.aestronglyMeasurable]
  exact ⟨fun hae ↦ hae.mono fun _ hx ↦ by simpa using hx,
    fun hae ↦ hae.mono fun _ hx ↦ by simp [hx]⟩

end PropositionOne

section ClassicalEmbedding

/-- Classical central Morrey ball seminorm embedding: for `1 ≤ p ≤ q` and
`(1 - λ) / p = (1 - μ) / q`, `‖f‖_{p, λ, B_r} ≤ ‖f‖_{q, μ, B_r}`. -/
theorem classical_centralMorrey_ballENorm_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) {lam mu : ℝ}
    (hrel : (1 - lam) / p = (1 - mu) / q) {r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r))) :
    centralMorreyBallENorm (powerYoung p) lam r f ≤
      centralMorreyBallENorm (powerYoung q) mu r f := by
  rcases le_or_gt r 0 with hr | hr
  · simp [hr]
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hq0 : 0 < q := hp0.trans_le hpq
    have hq1 : 1 ≤ q := hp.trans hpq
    rw [centralMorreyBallENorm_powerYoung hp lam r hf,
      centralMorreyBallENorm_powerYoung hq1 mu r hf]
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.ofReal_le_ofReal hpq) hf
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal hq0.le] at hholder
    set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
    have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
    have hV_top : V < ∞ := measure_ball_lt_top
    have hexp : -lam / p + (1 / p - 1 / q) = -mu / q := by
      calc -lam / p + (1 / p - 1 / q) = (1 - lam) / p - 1 / q := by ring
        _ = (1 - mu) / q - 1 / q := by rw [hrel]
        _ = -mu / q := by ring
    calc V ^ (-lam / p) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 r))
        ≤ V ^ (-lam / p) *
            (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 r)) *
              V ^ (1 / p - 1 / q)) :=
          mul_le_mul_of_nonneg_left hholder zero_le
      _ = eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 r)) *
            (V ^ (-lam / p) * V ^ (1 / p - 1 / q)) := by ring
      _ = eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 r)) *
            V ^ (-lam / p + (1 / p - 1 / q)) := by
          rw [← ENNReal.rpow_add _ _ hV_pos.ne' hV_top.ne]
      _ = V ^ (-mu / q) * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 r)) := by
          rw [hexp, mul_comm]

/-- Global seminorm inequality for the classical central Morrey embedding: for `1 ≤ p ≤ q` and
`(1 - λ) / p = (1 - μ) / q`, `‖f‖_{M^{p, λ}(0)} ≤ ‖f‖_{M^{q, μ}(0)}`. -/
theorem classical_centralMorreyOrliczENorm_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) {lam mu : ℝ}
    (hrel : (1 - lam) / p = (1 - mu) / q) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f volume) :
    centralMorreyOrliczENorm (powerYoung p) lam f ≤
      centralMorreyOrliczENorm (powerYoung q) mu f :=
  iSup₂_mono fun _ _ ↦ classical_centralMorrey_ballENorm_le hp hpq hrel hf.restrict

/-- Classical central Morrey space embedding `M^{q, μ}(0) ↪ M^{p, λ}(0)` with embedding
constant `1` when `1 ≤ p ≤ q` and `(1 - λ) / p = (1 - μ) / q`. -/
theorem classical_centralMorrey_embedding {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) {lam mu : ℝ}
    (hrel : (1 - lam) / p = (1 - mu) / q) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemCentralMorreyOrlicz (powerYoung q) mu f) :
    MemCentralMorreyOrlicz (powerYoung p) lam f ∧
      centralMorreyOrliczENorm (powerYoung p) lam f ≤
        centralMorreyOrliczENorm (powerYoung q) mu f := by
  have hle := classical_centralMorreyOrliczENorm_le hp hpq hrel hf.aestronglyMeasurable
  exact ⟨⟨hf.locallyIntegrable, hle.trans_lt hf.centralMorreyOrliczENorm_lt_top⟩, hle⟩

/-- Classical central Morrey embedding in the sub-unit regime `0 ≤ μ < λ < 1`, where
`(1 - λ) / p = (1 - μ) / q` automatically implies `p < q`. -/
theorem classical_centralMorrey_embedding_lt_one {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) {lam mu : ℝ} (hmu_lt : mu < lam) (hlam1 : lam < 1)
    (hrel : (1 - lam) / p = (1 - mu) / q) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemCentralMorreyOrlicz (powerYoung q) mu f) :
    MemCentralMorreyOrlicz (powerYoung p) lam f ∧
      centralMorreyOrliczENorm (powerYoung p) lam f ≤
        centralMorreyOrliczENorm (powerYoung q) mu f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  have hdiff : 1 - lam < 1 - mu := sub_lt_sub_left hmu_lt 1
  have hpq : p ≤ q := by
    have hmul : (1 - lam) * q = (1 - mu) * p := (div_eq_div_iff hp0.ne' hq.ne').1 hrel
    have hlt : (1 - lam) * p < (1 - lam) * q := by
      rw [hmul]
      exact mul_lt_mul_of_pos_right hdiff hp0
    exact (lt_of_mul_lt_mul_left hlt h1lam.le).le
  exact classical_centralMorrey_embedding hp hpq hrel hf

/-- Classical central Morrey embedding in the super-unit regime `1 < λ < μ`, where
`(1 - λ) / p = (1 - μ) / q` again implies `p < q`. -/
theorem classical_centralMorrey_embedding_one_lt {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) {lam mu : ℝ} (hlam1 : 1 < lam) (hlam_mu : lam < mu)
    (hrel : (1 - lam) / p = (1 - mu) / q) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemCentralMorreyOrlicz (powerYoung q) mu f) :
    MemCentralMorreyOrlicz (powerYoung p) lam f ∧
      centralMorreyOrliczENorm (powerYoung p) lam f ≤
        centralMorreyOrliczENorm (powerYoung q) mu f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hlam1_pos : 0 < lam - 1 := sub_pos.2 hlam1
  have hdiff : lam - 1 < mu - 1 := sub_lt_sub_right hlam_mu 1
  have hrel' : (lam - 1) / p = (mu - 1) / q := by
    calc (lam - 1) / p = -((1 - lam) / p) := by ring
      _ = -((1 - mu) / q) := by rw [hrel]
      _ = (mu - 1) / q := by ring
  have hpq : p ≤ q := by
    have hmul : (lam - 1) * q = (mu - 1) * p := (div_eq_div_iff hp0.ne' hq.ne').1 hrel'
    have hlt : (lam - 1) * p < (lam - 1) * q := by
      rw [hmul]
      exact mul_lt_mul_of_pos_right hdiff hp0
    exact (lt_of_mul_lt_mul_left hlt hlam1_pos.le).le
  exact classical_centralMorrey_embedding hp hpq hrel hf

end ClassicalEmbedding

section PropositionTwo

/-- First condition for the inclusion `M^{Ψ, μ}(0) ↪ M^{Φ, λ}(0)`:
there exists `A₁ > 0` such that `Φ(u / A₁) ≤ Ψ(u) ^ ((λ - 1) / (μ - 1))` for all `u > 0`. -/
def EmbeddingCondI (Φ Ψ : MusielakOrliczSeq.OrliczFun) (lam mu : ℝ) : Prop :=
  ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ u : ℝ, 0 < u → Φ (u / A₁) ≤ (Ψ u) ^ ((lam - 1) / (mu - 1))

/-- Definitional unfolding of `EmbeddingCondI`. -/
theorem embeddingCondI_def (Φ Ψ : MusielakOrliczSeq.OrliczFun) (lam mu : ℝ) :
    EmbeddingCondI Φ Ψ lam mu =
      (∃ A₁ : ℝ, 0 < A₁ ∧ ∀ u : ℝ, 0 < u → Φ (u / A₁) ≤ (Ψ u) ^ ((lam - 1) / (mu - 1))) :=
  rfl

/-- Simp/grind characterization of `EmbeddingCondI`. -/
@[simp, grind =]
theorem embeddingCondI_iff {Φ Ψ : MusielakOrliczSeq.OrliczFun} {lam mu : ℝ} :
    EmbeddingCondI Φ Ψ lam mu ↔
      ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ u : ℝ, 0 < u → Φ (u / A₁) ≤ (Ψ u) ^ ((lam - 1) / (mu - 1)) :=
  Iff.rfl

/-- Second condition for the inclusion `M^{Ψ, μ}(0) ↪ M^{Φ, λ}(0)`:
there exists `A₂ > 0` such that `Φ(u / A₂) ≤ Ψ(u) * r ^ (λ - μ)` for all `u, r > 0`
satisfying `Ψ⁻¹(r ^ (μ - 1)) < u`. -/
def EmbeddingCondII (Φ Ψ : MusielakOrliczSeq.OrliczFun) (lam mu : ℝ) : Prop :=
  ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ u r : ℝ, 0 < u → 0 < r → Ψ.inv (r ^ (mu - 1)) < u →
    Φ (u / A₂) ≤ Ψ u * r ^ (lam - mu)

/-- Definitional unfolding of `EmbeddingCondII`. -/
theorem embeddingCondII_def (Φ Ψ : MusielakOrliczSeq.OrliczFun) (lam mu : ℝ) :
    EmbeddingCondII Φ Ψ lam mu =
      (∃ A₂ : ℝ, 0 < A₂ ∧ ∀ u r : ℝ, 0 < u → 0 < r → Ψ.inv (r ^ (mu - 1)) < u →
        Φ (u / A₂) ≤ Ψ u * r ^ (lam - mu)) := rfl

/-- Simp/grind characterization of `EmbeddingCondII`. -/
@[simp, grind =]
theorem embeddingCondII_iff {Φ Ψ : MusielakOrliczSeq.OrliczFun} {lam mu : ℝ} :
    EmbeddingCondII Φ Ψ lam mu ↔
      ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ u r : ℝ, 0 < u → 0 < r → Ψ.inv (r ^ (mu - 1)) < u →
        Φ (u / A₂) ≤ Ψ u * r ^ (lam - mu) := Iff.rfl

private lemma exists_pos_and_coe_le_young' {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    ∃ x₂ r : ℝ≥0, 0 < x₂ ∧ 0 < r ∧ (r : ℝ≥0∞) ≤ Φ x₂ := by
  obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
  have hx₂_pos : 0 < x₂ := by
    by_contra! hle
    exact lt_irrefl 0 ((nonpos_iff_eq_zero.1 hle ▸ hΦ.map_zero) ▸ hx₂)
  rcases eq_or_ne (Φ x₂) ∞ with htop | hfin
  · exact ⟨x₂, 1, hx₂_pos, zero_lt_one, htop ▸ le_top⟩
  · lift Φ x₂ to ℝ≥0 using hfin with r hr
    exact ⟨x₂, r, hx₂_pos, ENNReal.coe_pos.1 hx₂, hr.le⟩

/-- Any a.e. strongly measurable function with finite `centralMorreyOrliczENorm` is locally
integrable. -/
private lemma locallyIntegrable_of_centralMorreyOrliczENorm_lt_top_aux {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (lam : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_meas : AEStronglyMeasurable g volume)
    (hg_fin : centralMorreyOrliczENorm Φ lam g < ∞) :
    LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max 1 R₀
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hKR : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    hKR₀.trans (Metric.ball_subset_ball (le_max_right 1 R₀))
  have hball_lt : centralMorreyBallENorm Φ lam R g < ∞ :=
    (centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ lam hR0 g).trans_lt hg_fin
  lift centralMorreyBallENorm Φ lam R g to ℝ≥0 using hball_lt.ne with c hc
  set c' : ℝ≥0 := max 1 c
  have hc'0 : 0 < c' := zero_lt_one.trans_le (le_max_left 1 c)
  have hmod :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ^ (-lam) *
        ∫⁻ x in Metric.ball 0 R, Φ (‖g x‖₊ / c') ≤ 1 :=
    (centralMorreyBallENorm_le_coe_iff hΦ hg_meas.restrict hc'0).1
      (hc.symm.le.trans (ENNReal.coe_le_coe.2 (le_max_right 1 c)))
  set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
  have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hR0
  have hV_top : V ≠ ∞ := measure_ball_lt_top.ne
  have hint_lt : ∫⁻ x in Metric.ball 0 R, Φ (‖g x‖₊ / c') < ∞ := by
    rw [ENNReal.rpow_neg] at hmod
    have h1 := (ENNReal.inv_mul_le_iff (ENNReal.rpow_pos hV_pos hV_top).ne'
      (ENNReal.rpow_ne_top_of_ne_zero hV_pos.ne' hV_top)).1 hmod
    rw [mul_one] at h1
    exact h1.trans_lt (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero hV_pos.ne' hV_top))
  obtain ⟨x₂, r₀, hx₂_pos, hr₀_pos, hr₀_le⟩ := exists_pos_and_coe_le_young' hΦ
  have hpt : ∀ x, ‖g x‖ₑ ≤ (c' : ℝ≥0∞) * (((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) * Φ (‖g x‖₊ / c') +
      (x₂ : ℝ≥0∞)) := fun x ↦ by
    have hdiv : ((‖g x‖₊ / c' : ℝ≥0) : ℝ≥0∞) ≤
        ((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) * Φ (‖g x‖₊ / c') + (x₂ : ℝ≥0∞) := by
      rcases le_total (‖g x‖₊ / c') x₂ with hle | hge
      · exact (ENNReal.coe_le_coe.2 hle).trans le_add_self
      · have hy0 : 0 < ‖g x‖₊ / c' := hx₂_pos.trans_le hge
        have hsc : Φ x₂ ≤ ((x₂ / (‖g x‖₊ / c') : ℝ≥0) : ℝ≥0∞) * Φ (‖g x‖₊ / c') := by
          simpa [div_mul_cancel₀ x₂ hy0.ne'] using
            hΦ.map_mul_le (div_le_one_of_le₀ hge hy0.le) (‖g x‖₊ / c')
        have h2 : ((‖g x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) * (r₀ : ℝ≥0∞) ≤
            ((‖g x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) *
              (((x₂ / (‖g x‖₊ / c') : ℝ≥0) : ℝ≥0∞) * Φ (‖g x‖₊ / c')) :=
          mul_le_mul_of_nonneg_left (hr₀_le.trans hsc) zero_le
        have hcancel : (‖g x‖₊ / c' / x₂ : ℝ≥0) * (x₂ / (‖g x‖₊ / c')) = 1 := by
          rw [div_mul_div_cancel₀ hx₂_pos.ne', div_self hy0.ne']
        rw [← ENNReal.coe_mul, ← mul_assoc, ← ENNReal.coe_mul, hcancel, ENNReal.coe_one,
          one_mul] at h2
        have h3 : ((‖g x‖₊ / c' : ℝ≥0) : ℝ≥0∞) ≤
            ((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) * (((‖g x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) *
              (r₀ : ℝ≥0∞)) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
            show x₂ / r₀ * (‖g x‖₊ / c' / x₂) * r₀ = ‖g x‖₊ / c' by
              field_simp [hx₂_pos.ne', hr₀_pos.ne']]
        exact (h3.trans (mul_le_mul_of_nonneg_left h2 zero_le)).trans le_self_add
    calc ‖g x‖ₑ = (c' : ℝ≥0∞) * ((‖g x‖₊ / c' : ℝ≥0) : ℝ≥0∞) := by
          rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, mul_div_cancel₀ _ hc'0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiv zero_le
  refine IntegrableOn.mono_set ?_ hKR
  refine ⟨hg_meas.restrict, ?_⟩
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hint_lt,
      ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top⟩)

private lemma embeddingCond_sufficiency {n : ℕ} (Φ Ψ : MusielakOrliczSeq.OrliczFun)
    {lam mu : ℝ} (hlam1 : lam < 1) (hmu1 : mu < 1)
    (hI : EmbeddingCondI Φ Ψ lam mu) (hII : EmbeddingCondII Φ Ψ lam mu) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Ψ) mu f →
        MemCentralMorreyOrlicz (ofRealYoung Φ) lam f ∧
          centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤
            (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Ψ) mu f := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := hI
  obtain ⟨A₂, hA₂0, hA₂⟩ := hII
  set A : ℝ := max A₁ A₂
  have hA0 : 0 < A := lt_of_lt_of_le hA₁0 (le_max_left A₁ A₂)
  set C : ℝ≥0 := ⟨2 * A, by positivity⟩
  have hC0 : 0 < C := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * A)
  refine ⟨C, hC0, fun f hf ↦ ?_⟩
  rcases eq_or_ne (centralMorreyOrliczENorm (ofRealYoung Ψ) mu f) 0 with h0 | h0
  · have hae : ∀ᵐ x ∂volume, ‖f x‖ = 0 :=
      (centralMorreyOrliczENorm_eq_zero_iff (isYoungFunction_ofRealYoung' Ψ)
        hf.aestronglyMeasurable).1 h0
    have hΦ0 : centralMorreyOrliczENorm (ofRealYoung Φ) lam f = 0 :=
      (centralMorreyOrliczENorm_eq_zero_iff (isYoungFunction_ofRealYoung' Φ)
        hf.aestronglyMeasurable).2 hae
    exact ⟨⟨hf.locallyIntegrable, by rw [hΦ0]; exact ENNReal.zero_lt_top⟩,
      by rw [hΦ0, h0, mul_zero]⟩
  · have hM_top : centralMorreyOrliczENorm (ofRealYoung Ψ) mu f ≠ ∞ := hf.2.ne
    set M : ℝ≥0 := (centralMorreyOrliczENorm (ofRealYoung Ψ) mu f).toNNReal
    have hM0 : 0 < M := ENNReal.toNNReal_pos h0 hM_top
    have hM_eq : (M : ℝ≥0∞) = centralMorreyOrliczENorm (ofRealYoung Ψ) mu f :=
      ENNReal.coe_toNNReal hM_top
    have hnorm_le : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤ (C : ℝ≥0∞) * (M : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, centralMorreyOrliczENorm_le_iff]
      intro r hr
      rw [centralMorreyBallENorm_le_coe_iff (isYoungFunction_ofRealYoung' Φ)
        hf.aestronglyMeasurable.restrict (mul_pos hC0 hM0)]
      set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
      set t : ℝ := V.toReal
      have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
      have hV_top : V ≠ ∞ := measure_ball_lt_top.ne
      have ht0 : 0 < t := ENNReal.toReal_pos hV_pos.ne' hV_top
      have hV_eq : V = ENNReal.ofReal t := (ENNReal.ofReal_toReal hV_top).symm
      have hΨ_mod : V ^ (-mu) * ∫⁻ x in Metric.ball 0 r, ofRealYoung Ψ (‖f x‖₊ / M) ≤ 1 :=
        (centralMorreyBallENorm_le_coe_iff (isYoungFunction_ofRealYoung' Ψ)
          hf.aestronglyMeasurable.restrict hM0).1
          ((centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Ψ) mu hr
            f).trans_eq hM_eq.symm)
      have hexp_pos : 0 < (lam - 1) / (mu - 1) :=
        div_pos_of_neg_of_neg (sub_neg.2 hlam1) (sub_neg.2 hmu1)
      have hpt_real : ∀ x : EuclideanSpace ℝ (Fin n),
          Φ (‖f x‖ / ((2 * A) * (M : ℝ))) ≤
            (1 / 2 : ℝ) * (Ψ (‖f x‖ / (M : ℝ)) * t ^ (lam - mu) + t ^ (lam - 1)) := by
        intro x
        set u : ℝ := ‖f x‖ / (M : ℝ)
        have hu0 : 0 ≤ u := div_nonneg (norm_nonneg _) M.coe_nonneg
        have hhalf : Φ (‖f x‖ / ((2 * A) * (M : ℝ))) ≤ (1 / 2 : ℝ) * Φ (u / A) := by
          rw [show ‖f x‖ / ((2 * A) * (M : ℝ)) = (1 / 2 : ℝ) * (u / A) by
            dsimp [u]; field_simp [hA0.ne', (NNReal.coe_pos.2 hM0).ne']]
          exact Φ.map_mul_le (by norm_num) (by norm_num) (div_nonneg hu0 hA0.le)
        refine hhalf.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        by_cases hsplit : t ^ (mu - 1) < Ψ u
        · have hu_pos : 0 < u := by
            by_contra hu_le
            have hu_eq : u = 0 := le_antisymm (not_lt.1 hu_le) hu0
            rw [hu_eq, Ψ.map_zero] at hsplit
            exact (Real.rpow_pos_of_pos ht0 _).not_gt hsplit
          have hinv_lt : Ψ.inv (t ^ (mu - 1)) < u := by
            by_contra hle
            push Not at hle
            have hΨ_le := Ψ.monotoneOn hu0 (Ψ.inv_nonneg _) hle
            rw [Ψ.apply_inv (Real.rpow_nonneg ht0.le _)] at hΨ_le
            exact hsplit.not_ge hΨ_le
          have hA2_le := Φ.monotoneOn (div_nonneg hu0 hA0.le) (div_nonneg hu0 hA₂0.le)
            (div_le_div_of_nonneg_left hu0 hA₂0 (le_max_right A₁ A₂))
          exact (hA2_le.trans (hA₂ u t hu_pos ht0 hinv_lt)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg ht0.le _))
        · push Not at hsplit
          have hΦA1 : Φ (u / A₁) ≤ t ^ (lam - 1) := by
            have h1 : Φ (u / A₁) ≤ (Ψ u) ^ ((lam - 1) / (mu - 1)) := by
              rcases eq_or_lt_of_le hu0 with hu_eq0 | hu_pos
              · rw [← hu_eq0, zero_div, Φ.map_zero, Ψ.map_zero,
                  Real.zero_rpow hexp_pos.ne']
              · exact hA₁ u hu_pos
            have h2 : (Ψ u) ^ ((lam - 1) / (mu - 1)) ≤
                (t ^ (mu - 1)) ^ ((lam - 1) / (mu - 1)) :=
              Real.rpow_le_rpow (Ψ.nonneg hu0) hsplit hexp_pos.le
            have h3 : (t ^ (mu - 1)) ^ ((lam - 1) / (mu - 1)) = t ^ (lam - 1) := by
              rw [← Real.rpow_mul ht0.le, mul_div_cancel₀ _ (sub_ne_zero.2 hmu1.ne)]
            exact h1.trans (h2.trans_eq h3)
          have hA1_le : Φ (u / A) ≤ Φ (u / A₁) :=
            Φ.monotoneOn (div_nonneg hu0 hA0.le) (div_nonneg hu0 hA₁0.le)
              (div_le_div_of_nonneg_left hu0 hA₁0 (le_max_left A₁ A₂))
          exact (hA1_le.trans hΦA1).trans
            (le_add_of_nonneg_left (mul_nonneg (Ψ.nonneg hu0) (Real.rpow_nonneg ht0.le _)))
      have hpt_ennreal : ∀ x : EuclideanSpace ℝ (Fin n),
          ofRealYoung Φ (‖f x‖₊ / (C * M)) ≤
            ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
              (ofRealYoung Ψ (‖f x‖₊ / M) * ENNReal.ofReal (t ^ (lam - mu)) +
                ENNReal.ofReal (t ^ (lam - 1))) := by
        intro x
        have hC_real : (C : ℝ) = 2 * A := rfl
        have h1 : ofRealYoung Φ (‖f x‖₊ / (C * M)) =
            ENNReal.ofReal (Φ (‖f x‖ / ((2 * A) * (M : ℝ)))) := by
          simp [ofRealYoung_apply, hC_real]
        have h2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
            (ofRealYoung Ψ (‖f x‖₊ / M) * ENNReal.ofReal (t ^ (lam - mu)) +
              ENNReal.ofReal (t ^ (lam - 1))) =
            ENNReal.ofReal
              ((1 / 2 : ℝ) * (Ψ (‖f x‖ / (M : ℝ)) * t ^ (lam - mu) + t ^ (lam - 1))) := by
          have hnn1 : 0 ≤ Ψ (‖f x‖ / (M : ℝ)) * t ^ (lam - mu) :=
            mul_nonneg (Ψ.nonneg (div_nonneg (norm_nonneg _) M.coe_nonneg))
              (Real.rpow_nonneg ht0.le _)
          have hnn2 : 0 ≤ t ^ (lam - 1) := Real.rpow_nonneg ht0.le _
          rw [ofRealYoung_apply, NNReal.coe_div, coe_nnNorm,
            ← ENNReal.ofReal_mul (Ψ.nonneg (div_nonneg (norm_nonneg _) M.coe_nonneg)),
            ← ENNReal.ofReal_add hnn1 hnn2,
            ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ≥0))]
          simp
        rw [h1, h2]
        exact ENNReal.ofReal_le_ofReal (hpt_real x)
      have hint_mono :
          ∫⁻ x in Metric.ball 0 r, ofRealYoung Φ (‖f x‖₊ / (C * M)) ≤
            ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
              (ENNReal.ofReal (t ^ (lam - mu)) *
                  (∫⁻ x in Metric.ball 0 r, ofRealYoung Ψ (‖f x‖₊ / M)) +
                ENNReal.ofReal (t ^ (lam - 1)) * V) := by
        refine (lintegral_mono hpt_ennreal).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_add_right _ measurable_const,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, Measure.restrict_apply_univ,
          mul_comm (∫⁻ x in Metric.ball 0 r, ofRealYoung Ψ (‖f x‖₊ / M))]
      have hV_lam_neg : V ^ (-lam) = ENNReal.ofReal (t ^ (-lam)) := by
        rw [hV_eq, ENNReal.ofReal_rpow_of_pos ht0]
      have hV_mu_neg : V ^ (-mu) = ENNReal.ofReal (t ^ (-mu)) := by
        rw [hV_eq, ENNReal.ofReal_rpow_of_pos ht0]
      have hterm1 : V ^ (-lam) *
          (ENNReal.ofReal (t ^ (lam - mu)) *
            ∫⁻ x in Metric.ball 0 r, ofRealYoung Ψ (‖f x‖₊ / M)) ≤ 1 := by
        have hmul : ENNReal.ofReal (t ^ (-lam)) * ENNReal.ofReal (t ^ (lam - mu)) =
            ENNReal.ofReal (t ^ (-mu)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
            ← Real.rpow_add ht0, show -lam + (lam - mu) = -mu by ring]
        rw [← mul_assoc, hV_lam_neg, hmul, ← hV_mu_neg]
        exact hΨ_mod
      have hterm2 : V ^ (-lam) * (ENNReal.ofReal (t ^ (lam - 1)) * V) = 1 := by
        have ht1 : t ^ (-lam) * (t ^ (lam - 1) * t) = 1 := by
          rw [← mul_assoc, ← Real.rpow_add ht0, show -lam + (lam - 1) = -1 by ring,
            Real.rpow_neg_one, inv_mul_cancel₀ ht0.ne']
        rw [hV_lam_neg, hV_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), ht1, ENNReal.ofReal_one]
      calc V ^ (-lam) * ∫⁻ x in Metric.ball 0 r, ofRealYoung Φ (‖f x‖₊ / (C * M))
          ≤ V ^ (-lam) * (((1 / 2 : ℝ≥0) : ℝ≥0∞) *
              (ENNReal.ofReal (t ^ (lam - mu)) *
                  (∫⁻ x in Metric.ball 0 r, ofRealYoung Ψ (‖f x‖₊ / M)) +
                ENNReal.ofReal (t ^ (lam - 1)) * V)) :=
            mul_le_mul_of_nonneg_left hint_mono zero_le
        _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
              (V ^ (-lam) * (ENNReal.ofReal (t ^ (lam - mu)) *
                  ∫⁻ x in Metric.ball 0 r, ofRealYoung Ψ (‖f x‖₊ / M)) +
                V ^ (-lam) * (ENNReal.ofReal (t ^ (lam - 1)) * V)) := by ring
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (1 + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2.le) zero_le
        _ = 1 := by
            have hhalf : ((1 / 2 : ℝ≥0) * (1 + 1) : ℝ≥0) = 1 := by norm_num
            rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_mul, hhalf]
    rw [← hM_eq]
    exact ⟨⟨hf.locallyIntegrable, hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ENNReal.coe_lt_top)⟩, hnorm_le⟩

private lemma embeddingCondI_necessity {n : ℕ} (hn : 0 < n)
    (Φ Ψ : MusielakOrliczSeq.OrliczFun) {lam mu : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
    {C : ℝ≥0} (hC0 : 0 < C)
    (hbound : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Ψ) mu f →
        MemCentralMorreyOrlicz (ofRealYoung Φ) lam f ∧
          centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤
            (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Ψ) mu f) :
    EmbeddingCondI Φ Ψ lam mu := by
  refine ⟨(C : ℝ), NNReal.coe_pos.2 hC0, fun u hu ↦ ?_⟩
  set u' : ℝ := u / (C : ℝ)
  have hu' : 0 < u' := div_pos hu (NNReal.coe_pos.2 hC0)
  have hΦu' : 0 < Φ u' := Φ.pos_of_pos hu'
  set v : ℝ := (Φ u') ^ (1 / (lam - 1))
  have hv : 0 < v := Real.rpow_pos_of_pos hΦu' _
  obtain ⟨t, ht0, ht_vol⟩ := exists_ball_volume_eq hn hv
  set f : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t).indicator (fun _ ↦ (1 : ℝ))
  have hf_loc : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_ball
  have hf_Ψ_norm :
      centralMorreyOrliczENorm (ofRealYoung Ψ) mu f =
        (ENNReal.ofReal (Ψ.inv (v ^ (mu - 1))))⁻¹ := by
    rw [lemma1_iii_global (isYoungFunction_ofRealYoung' Ψ) hmu0 hmu1.le ht0, ht_vol,
      ENNReal.ofReal_rpow_of_pos hv, youngInv_ofRealYoung]
  have hΨinv_pos : 0 < Ψ.inv (v ^ (mu - 1)) :=
    Ψ.inv_pos_of_pos (Real.rpow_pos_of_pos hv _)
  have hf_mem : MemCentralMorreyOrlicz (ofRealYoung Ψ) mu f := by
    refine ⟨hf_loc, ?_⟩
    rw [hf_Ψ_norm]
    exact ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hΨinv_pos)
  have hf_Φ_norm :
      centralMorreyOrliczENorm (ofRealYoung Φ) lam f = (ENNReal.ofReal u')⁻¹ := by
    rw [lemma1_iii_global (isYoungFunction_ofRealYoung' Φ) hlam0 hlam1.le ht0, ht_vol,
      ENNReal.ofReal_rpow_of_pos hv, youngInv_ofRealYoung]
    have hv_pow : v ^ (lam - 1) = Φ u' := by
      dsimp [v]
      rw [← Real.rpow_mul hΦu'.le, one_div_mul_cancel (sub_ne_zero.2 hlam1.ne), Real.rpow_one]
    rw [hv_pow, Φ.inv_apply hu'.le]
  have hle := (hbound f hf_mem).2
  rw [hf_Φ_norm, hf_Ψ_norm] at hle
  have h1 : ENNReal.ofReal (Ψ.inv (v ^ (mu - 1))) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal u' := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle (zero_le : 0 ≤ ENNReal.ofReal (Ψ.inv (v ^ (mu - 1)))))
      (zero_le : 0 ≤ ENNReal.ofReal u')
    have hl : ENNReal.ofReal u' * ((ENNReal.ofReal u')⁻¹ *
        ENNReal.ofReal (Ψ.inv (v ^ (mu - 1)))) =
        ENNReal.ofReal (Ψ.inv (v ^ (mu - 1))) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hu').ne' ENNReal.ofReal_ne_top,
        one_mul]
    have hr : ENNReal.ofReal u' *
        (((C : ℝ≥0∞) * (ENNReal.ofReal (Ψ.inv (v ^ (mu - 1))))⁻¹) *
          ENNReal.ofReal (Ψ.inv (v ^ (mu - 1)))) =
        (C : ℝ≥0∞) * ENNReal.ofReal u' := by
      rw [mul_assoc (C : ℝ≥0∞),
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hΨinv_pos).ne' ENNReal.ofReal_ne_top,
        mul_one, mul_comm]
    rwa [hl, hr] at hmul
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hu'.le)] at h1
  have h2 : v ^ (mu - 1) ≤ Ψ u := by
    have hmono := Ψ.monotoneOn (Ψ.inv_nonneg _) (mul_nonneg C.coe_nonneg hu'.le) h1
    rw [Ψ.apply_inv (Real.rpow_nonneg hv.le _)] at hmono
    simpa [u', mul_div_cancel₀ u (NNReal.coe_pos.2 hC0).ne'] using hmono
  have hv_mu : v ^ (mu - 1) = (Φ u') ^ ((mu - 1) / (lam - 1)) := by
    dsimp [v]
    rw [← Real.rpow_mul hΦu'.le, one_div_mul_eq_div]
  rw [hv_mu] at h2
  have hexp_pos : 0 < (lam - 1) / (mu - 1) :=
    div_pos_of_neg_of_neg (sub_neg.2 hlam1) (sub_neg.2 hmu1)
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (Φ.nonneg hu'.le) _) h2 hexp_pos.le
  have hexp_eq : (mu - 1) / (lam - 1) * ((lam - 1) / (mu - 1)) = 1 := by
    field_simp [sub_ne_zero.2 hlam1.ne, sub_ne_zero.2 hmu1.ne]
  rw [← Real.rpow_mul (Φ.nonneg hu'.le), hexp_eq, Real.rpow_one] at h3
  exact h3

private lemma embeddingCondII_necessity {n : ℕ} (hn : 0 < n)
    (Φ Ψ : MusielakOrliczSeq.OrliczFun) {lam mu : ℝ}
    (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) {C : ℝ≥0} (hC0 : 0 < C)
    (hbound : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Ψ) mu f →
        MemCentralMorreyOrlicz (ofRealYoung Φ) lam f ∧
          centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤
            (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Ψ) mu f) :
    EmbeddingCondII Φ Ψ lam mu := by
  refine ⟨(C : ℝ), NNReal.coe_pos.2 hC0, fun u r hu hr hinv ↦ ?_⟩
  have hΨu_gt : r ^ (mu - 1) < Ψ u := by
    have hlt := Ψ.strictMonoOn (Ψ.inv_nonneg _) hu.le hinv
    rwa [Ψ.apply_inv (Real.rpow_nonneg hr.le _)] at hlt
  have hΨu_pos : 0 < Ψ u := Ψ.pos_of_pos hu
  set b : ℝ := r ^ mu / Ψ u
  have hb_pos : 0 < b := div_pos (Real.rpow_pos_of_pos hr _) hΨu_pos
  have hb_lt_r : b < r := by
    dsimp [b]
    rw [div_lt_iff₀ hΨu_pos]
    have hr_eq : r ^ mu = r * r ^ (mu - 1) := by
      rw [show r * r ^ (mu - 1) = r ^ (1 : ℝ) * r ^ (mu - 1) by simp, ← Real.rpow_add hr]
      congr 1; ring
    calc r ^ mu = r * r ^ (mu - 1) := hr_eq
      _ < r * Ψ u := mul_lt_mul_of_pos_left hΨu_gt hr
  set a : ℝ := r - b
  have ha_pos : 0 < a := sub_pos.2 hb_lt_r
  have ha_lt_r : a < r := sub_lt_self r hb_pos
  obtain ⟨R, hR0, hR_vol⟩ := exists_ball_volume_eq hn hr
  obtain ⟨R₁, hR₁0, hR₁_vol⟩ := exists_ball_volume_eq hn ha_pos
  have hR₁_lt_R : R₁ < R := by
    by_contra hle
    push Not at hle
    have hvol_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁) :=
      measure_mono (Metric.ball_subset_ball hle)
    rw [hR_vol, hR₁_vol, ENNReal.ofReal_le_ofReal_iff ha_pos.le] at hvol_le
    exact ha_lt_r.not_ge hvol_le
  set E : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball 0 R \ Metric.ball 0 R₁
  have hE_meas : MeasurableSet E := measurableSet_ball.diff measurableSet_ball
  set f : EuclideanSpace ℝ (Fin n) → ℝ := E.indicator (fun _ ↦ u)
  have hf_loc : LocallyIntegrable f volume :=
    (locallyIntegrable_const u).indicator hE_meas
  have hE_vol : volume E = ENNReal.ofReal b := by
    rw [measure_sdiff (Metric.ball_subset_ball hR₁_lt_R.le) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, hR_vol, hR₁_vol, ← ENNReal.ofReal_sub _ ha_pos.le]
    simp [a]
  have hmod_formula : ∀ (Θ : MusielakOrliczSeq.OrliczFun) {c : ℝ≥0} (s : ℝ), 0 < c →
      ∫⁻ x in Metric.ball 0 s, ofRealYoung Θ (‖f x‖₊ / c) =
        ENNReal.ofReal (Θ (u / c)) * volume (Metric.ball 0 s ∩ E) := by
    intro Θ c s hc
    have hpt : (fun x ↦ ofRealYoung Θ (‖f x‖₊ / c)) =
        E.indicator (fun _ ↦ ENNReal.ofReal (Θ (u / c))) := by
      ext x
      by_cases hx : x ∈ E
      · have hnorm : ((‖f x‖₊ / c : ℝ≥0) : ℝ) = u / c := by
          simp [f, hx, Real.norm_of_nonneg hu.le]
        simp [hx, ofRealYoung_apply, hnorm]
      · simp [hx, f, ofRealYoung_apply, Θ.map_zero]
    rw [hpt, lintegral_indicator hE_meas, setLIntegral_const,
      Measure.restrict_apply' measurableSet_ball, inter_comm]
  have hf_norm_le_one : centralMorreyOrliczENorm (ofRealYoung Ψ) mu f ≤ 1 := by
    rw [centralMorreyOrliczENorm_le_iff]
    intro s hs
    rw [centralMorreyBallENorm_le_one_iff (isYoungFunction_ofRealYoung' Ψ)
      hf_loc.aestronglyMeasurable.restrict]
    have hmod_s := hmod_formula Ψ s zero_lt_one
    simp only [NNReal.coe_one, div_one] at hmod_s
    have hmod_s' : ∫⁻ x in Metric.ball 0 s, ofRealYoung Ψ ‖f x‖₊ =
        ENNReal.ofReal (Ψ u) * volume (Metric.ball 0 s ∩ E) := by
      simpa using hmod_s
    rw [hmod_s']
    rcases le_or_gt s R₁ with hs_le | hs_gt
    · have hinter : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s ∩ E = ∅ := by
        ext x
        simp only [E, mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and,
          not_not]
        intro hxs _
        exact Metric.ball_subset_ball hs_le hxs
      simp [hinter]
    · rcases le_or_gt s R with hs_le_R | hs_gt_R
      · have hinter : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s ∩ E =
            Metric.ball 0 s \ Metric.ball 0 R₁ := by
          ext x
          simp only [E, mem_inter_iff, Set.mem_sdiff]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h3⟩ ↦ ⟨h1, Metric.ball_subset_ball hs_le_R h1, h3⟩⟩
        set x : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s)).toReal
        have hx0 : 0 < x := ball_volume_toReal_pos hs
        have hx_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s) = ENNReal.ofReal x :=
          (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
        have ha_le_x : a ≤ x := by
          rw [← ENNReal.ofReal_le_ofReal_iff hx0.le, ← hR₁_vol, ← hx_vol]
          exact measure_mono (Metric.ball_subset_ball hs_gt.le)
        have hx_le_r : x ≤ r := by
          rw [← ENNReal.ofReal_le_ofReal_iff hr.le, ← hR_vol, ← hx_vol]
          exact measure_mono (Metric.ball_subset_ball hs_le_R)
        have hinter_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s ∩ E) =
            ENNReal.ofReal (x - a) := by
          rw [hinter, measure_sdiff (Metric.ball_subset_ball hs_gt.le)
            measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
            hx_vol, hR₁_vol, ENNReal.ofReal_sub _ ha_pos.le]
        rw [hx_vol, hinter_vol, ENNReal.ofReal_rpow_of_pos hx0,
          ← ENNReal.ofReal_mul hΨu_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _),
          ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
        have hstep1 : x ^ (-mu) * (x - a) ≤ r ^ (-mu) * (r - a) := by
          have h1 : x ^ (1 - mu) ≤ r ^ (1 - mu) :=
            Real.rpow_le_rpow hx0.le hx_le_r (sub_nonneg.2 hmu1.le)
          have h2 : a * r ^ (-mu) ≤ a * x ^ (-mu) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hx0 hx_le_r (neg_nonpos.2 hmu0)) ha_pos.le
          have hx_eq : x ^ (-mu) * (x - a) = x ^ (1 - mu) - a * x ^ (-mu) := by
            have hx1 : x ^ (-mu) * x = x ^ (1 - mu) := by
              rw [mul_comm, show x * x ^ (-mu) = x ^ (1 : ℝ) * x ^ (-mu) by simp,
                ← Real.rpow_add hx0, sub_eq_add_neg]
            rw [mul_sub, hx1, mul_comm (x ^ (-mu)) a]
          have hr_eq : r ^ (-mu) * (r - a) = r ^ (1 - mu) - a * r ^ (-mu) := by
            have hr1 : r ^ (-mu) * r = r ^ (1 - mu) := by
              rw [mul_comm, show r * r ^ (-mu) = r ^ (1 : ℝ) * r ^ (-mu) by simp,
                ← Real.rpow_add hr, sub_eq_add_neg]
            rw [mul_sub, hr1, mul_comm (r ^ (-mu)) a]
          rw [hx_eq, hr_eq]
          linarith
        calc x ^ (-mu) * (Ψ u * (x - a)) = (x ^ (-mu) * (x - a)) * Ψ u := by ring
          _ ≤ (r ^ (-mu) * (r - a)) * Ψ u := mul_le_mul_of_nonneg_right hstep1 hΨu_pos.le
          _ = r ^ (-mu) * (Ψ u * b) := by dsimp [a]; ring
          _ = 1 := by
            dsimp [b]
            rw [mul_div_cancel₀ _ hΨu_pos.ne', ← Real.rpow_add hr, neg_add_cancel,
              Real.rpow_zero]
      · have hinter : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s ∩ E = E :=
          inter_eq_right.2 (Set.sdiff_subset.trans (Metric.ball_subset_ball hs_gt_R.le))
        set x : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s)).toReal
        have hx0 : 0 < x := ball_volume_toReal_pos hs
        have hx_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s) = ENNReal.ofReal x :=
          (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
        have hr_le_x : r ≤ x := by
          rw [← ENNReal.ofReal_le_ofReal_iff hx0.le, ← hR_vol, ← hx_vol]
          exact measure_mono (Metric.ball_subset_ball hs_gt_R.le)
        rw [hinter, hE_vol, hx_vol, ENNReal.ofReal_rpow_of_pos hx0,
          ← ENNReal.ofReal_mul hΨu_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _),
          ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
        have hx_ant : x ^ (-mu) ≤ r ^ (-mu) :=
          Real.rpow_le_rpow_of_nonpos hr hr_le_x (neg_nonpos.2 hmu0)
        calc x ^ (-mu) * (Ψ u * b) ≤ r ^ (-mu) * (Ψ u * b) :=
              mul_le_mul_of_nonneg_right hx_ant (mul_nonneg hΨu_pos.le hb_pos.le)
          _ = 1 := by
              dsimp [b]
              rw [mul_div_cancel₀ _ hΨu_pos.ne', ← Real.rpow_add hr, neg_add_cancel,
                Real.rpow_zero]
  have hf_mem : MemCentralMorreyOrlicz (ofRealYoung Ψ) mu f :=
    ⟨hf_loc, hf_norm_le_one.trans_lt ENNReal.one_lt_top⟩
  have hΦ_norm : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤ (C : ℝ≥0∞) :=
    (hbound f hf_mem).2.trans ((mul_le_mul_of_nonneg_left hf_norm_le_one zero_le).trans_eq
      (mul_one _))
  have hball_R := (centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Φ) lam hR0
    f).trans hΦ_norm
  have hmod_R := (centralMorreyBallENorm_le_coe_iff (isYoungFunction_ofRealYoung' Φ)
    hf_loc.aestronglyMeasurable.restrict hC0).1 hball_R
  have hinter_R : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ E = E :=
    inter_eq_right.2 Set.sdiff_subset
  rw [hmod_formula Φ R hC0, hinter_R, hE_vol, hR_vol,
    ENNReal.ofReal_rpow_of_pos hr,
    ← ENNReal.ofReal_mul (Φ.nonneg (div_nonneg hu.le C.coe_nonneg)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hmod_R
  have hpos_prod : 0 < r ^ (-lam) * r ^ mu / Ψ u :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _)) hΨu_pos
  have hrearr : Φ (u / C) * (r ^ (-lam) * r ^ mu / Ψ u) ≤ 1 := by
    dsimp [b] at hmod_R
    convert hmod_R using 1
    ring
  have hle_div : Φ (u / C) ≤ 1 / (r ^ (-lam) * r ^ mu / Ψ u) := (le_div_iff₀ hpos_prod).2 hrearr
  refine hle_div.trans_eq ?_
  rw [one_div_div, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le,
    ← Real.rpow_add hr, neg_neg, ← sub_eq_add_neg, mul_comm (Ψ u)]

/-- Bounded inclusion characterization for central Morrey–Orlicz spaces (`0 ≤ λ, μ < 1`,
`n ≥ 1`): there exists a bounded embedding `M^{Ψ, μ}(0) ↪ M^{Φ, λ}(0)` if and only if
`EmbeddingCondI Φ Ψ lam mu ∧ EmbeddingCondII Φ Ψ lam mu`. -/
theorem proposition2_bounded {n : ℕ} (hn : 0 < n)
    (Φ Ψ : MusielakOrliczSeq.OrliczFun) {lam mu : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) :
    (∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Ψ) mu f →
          MemCentralMorreyOrlicz (ofRealYoung Φ) lam f ∧
            centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤
              (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Ψ) mu f) ↔
      EmbeddingCondI Φ Ψ lam mu ∧ EmbeddingCondII Φ Ψ lam mu :=
  ⟨fun ⟨_, hC0, hbound⟩ ↦
    ⟨embeddingCondI_necessity hn Φ Ψ hlam0 hlam1 hmu0 hmu1 hC0 hbound,
      embeddingCondII_necessity hn Φ Ψ hmu0 hmu1 hC0 hbound⟩,
    fun ⟨hI, hII⟩ ↦ embeddingCond_sufficiency Φ Ψ hlam1 hmu1 hI hII⟩

/-- Inclusion characterization for central Morrey–Orlicz spaces (`0 ≤ λ, μ < 1`, `n ≥ 1`):
`M^{Ψ, μ}(0) ⊆ M^{Φ, λ}(0)` if and only if
`EmbeddingCondI Φ Ψ lam mu ∧ EmbeddingCondII Φ Ψ lam mu`. -/
theorem proposition2 {n : ℕ} (hn : 0 < n)
    (Φ Ψ : MusielakOrliczSeq.OrliczFun) {lam mu : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Ψ) mu f →
          MemCentralMorreyOrlicz (ofRealYoung Φ) lam f) ↔
      EmbeddingCondI Φ Ψ lam mu ∧ EmbeddingCondII Φ Ψ lam mu := by
  refine ⟨fun hinc ↦ ?_, fun hcond f hf ↦
    ((proposition2_bounded hn Φ Ψ hlam0 hlam1 hmu0 hmu1).2 hcond).choose_spec.2 f hf |>.1⟩
  rw [← proposition2_bounded hn Φ Ψ hlam0 hlam1 hmu0 hmu1]
  by_contra hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Ψ) mu g ∧
        ((4 ^ k : ℝ≥0) : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Ψ) mu g <
          centralMorreyOrliczENorm (ofRealYoung Φ) lam g := by
    intro k
    have hk_pos : (0 : ℝ≥0) < 4 ^ k := pow_pos (by norm_num) k
    obtain ⟨g, hg_mem, hg_not⟩ := hnot (4 ^ k) hk_pos
    exact ⟨g, hg_mem, hg_not (hinc g hg_mem)⟩
  choose g hg_mem hg_big using hex
  have hg_pos : ∀ k : ℕ, 0 < centralMorreyOrliczENorm (ofRealYoung Ψ) mu (g k) := by
    intro k
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have hae : ∀ᵐ x ∂volume, ‖g k x‖ = 0 :=
      (centralMorreyOrliczENorm_eq_zero_iff (isYoungFunction_ofRealYoung' Ψ)
        (hg_mem k).aestronglyMeasurable).1 h0
    have hΦ0 : centralMorreyOrliczENorm (ofRealYoung Φ) lam (g k) = 0 :=
      (centralMorreyOrliczENorm_eq_zero_iff (isYoungFunction_ofRealYoung' Φ)
        (hg_mem k).aestronglyMeasurable).2 hae
    have hlt := hg_big k
    rw [hΦ0] at hlt
    exact (not_lt_of_ge zero_le) hlt
  set c : ℕ → ℝ≥0 := fun k ↦ (centralMorreyOrliczENorm (ofRealYoung Ψ) mu (g k)).toNNReal
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦
    ENNReal.toNNReal_pos (hg_pos k).ne' (hg_mem k).2.ne
  have hc_eq : ∀ k : ℕ, (c k : ℝ≥0∞) = centralMorreyOrliczENorm (ofRealYoung Ψ) mu (g k) :=
    fun k ↦ ENNReal.coe_toNNReal (hg_mem k).2.ne
  set f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ |(c k : ℝ)⁻¹ * g k x|
  have hf_nn : ∀ k x, 0 ≤ f k x := fun k x ↦ abs_nonneg _
  have hf_meas : ∀ k, AEStronglyMeasurable (f k) volume := fun k ↦ by
    simpa [f, Real.norm_eq_abs] using ((hg_mem k).aestronglyMeasurable.const_mul (c k : ℝ)⁻¹).norm
  have hf_nnnorm : ∀ k x, ‖f k x‖₊ = ‖(c k : ℝ)⁻¹ • g k x‖₊ := fun k x ↦ by
    ext
    simp [f, Real.norm_eq_abs]
  have hf_Ψ_norm : ∀ k, centralMorreyOrliczENorm (ofRealYoung Ψ) mu (f k) = 1 := fun k ↦ by
    rw [centralMorreyOrliczENorm_congr_nnnorm_ae (ae_of_all volume (hf_nnnorm k))]
    change centralMorreyOrliczENorm (ofRealYoung Ψ) mu (((c k : ℝ)⁻¹) • g k) = 1
    rw [centralMorreyOrliczENorm_const_smul (isYoungFunction_ofRealYoung' Ψ), ← hc_eq k,
      Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 (NNReal.coe_pos.2 (hc_pos k))),
      ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 (hc_pos k)), ENNReal.ofReal_coe_nnreal,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (hc_pos k).ne') ENNReal.coe_ne_top]
  have hf_Φ_big : ∀ k, ((4 ^ k : ℝ≥0) : ℝ≥0∞) <
      centralMorreyOrliczENorm (ofRealYoung Φ) lam (f k) := fun k ↦ by
    rw [centralMorreyOrliczENorm_congr_nnnorm_ae (ae_of_all volume (hf_nnnorm k))]
    change ((4 ^ k : ℝ≥0) : ℝ≥0∞) <
      centralMorreyOrliczENorm (ofRealYoung Φ) lam (((c k : ℝ)⁻¹) • g k)
    rw [centralMorreyOrliczENorm_const_smul (isYoungFunction_ofRealYoung' Φ),
      Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 (NNReal.coe_pos.2 (hc_pos k))),
      ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 (hc_pos k)), ENNReal.ofReal_coe_nnreal]
    by_contra hle
    push Not at hle
    have hmul := mul_le_mul_of_nonneg_right hle (zero_le : 0 ≤ (c k : ℝ≥0∞))
    rw [mul_comm ((c k : ℝ≥0∞)⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (hc_pos k).ne') ENNReal.coe_ne_top,
      mul_one, hc_eq k] at hmul
    exact (hg_big k).not_ge hmul
  have htsum_half : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) = 2 := by
    have h2 : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ k) = 2 := by
      simpa [one_div] using tsum_geometric_two
    have hs : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) := by
      simpa [one_div] using summable_geometric_two
    have hof := ENNReal.ofReal_tsum_of_nonneg (f := fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k)
      (fun k ↦ by positivity) hs
    rw [h2, ENNReal.ofReal_ofNat] at hof
    refine (tsum_congr fun k ↦ ?_).trans hof.symm
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  have hae_summable_enorm :
      ∀ᵐ x ∂volume, ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ < ∞ := by
    have hball_ae : ∀ m : ℕ,
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))),
          ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ < ∞ := by
      intro m
      have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      let K : ℝ≥0∞ :=
        2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) ^ mu *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) ^ (1 - mu) *
            youngInv (ofRealYoung Ψ)
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) ^ (mu - 1)))
      have hB_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) :=
        Metric.measure_ball_pos volume 0 hr
      have hB_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) < ∞ :=
        measure_ball_lt_top
      have hK_lt : K < ∞ := by
        have hy_lt := youngInv_lt_top_of_ne_top (isYoungFunction_ofRealYoung' Ψ)
          (ENNReal.rpow_ne_top_of_ne_zero (y := mu - 1) hB_pos.ne' hB_top.ne)
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
            (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero (y := mu) hB_pos.ne' hB_top.ne)))
          (ENNReal.mul_lt_top
            (lt_top_iff_ne_top.2
              (ENNReal.rpow_ne_top_of_ne_zero (y := 1 - mu) hB_pos.ne' hB_top.ne)) hy_lt)
      have hk_int : ∀ k : ℕ,
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1), ‖f k x‖ₑ ≤ K := by
        intro k
        have hg_meas :
            AEStronglyMeasurable
              ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)).indicator
                (fun _ ↦ (1 : ℝ)))
              (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))) :=
          aestronglyMeasurable_const.indicator measurableSet_ball
        have hholder := lemma1_i (isYoungFunction_ofRealYoung' Ψ) mu hr (hf_meas k).restrict
          hg_meas
        have hlhs :
            ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1), ‖f k x‖ₑ =
              ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1),
                ‖f k x‖ₑ *
                  ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)).indicator
                    (fun _ ↦ (1 : ℝ)) x‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
          simp [hx]
        rw [hlhs]
        refine hholder.trans ?_
        have h1 :
            centralMorreyBallENorm (ofRealYoung Ψ) mu ((m : ℝ) + 1) (f k) ≤ 1 :=
          (centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Ψ) mu hr
            (f k)).trans_eq (hf_Ψ_norm k)
        have h2 := lemma1_ii_self (n := n) (isYoungFunction_ofRealYoung' Ψ) mu hr
        calc 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) ^ mu *
              centralMorreyBallENorm (ofRealYoung Ψ) mu ((m : ℝ) + 1) (f k) *
              centralMorreyBallENorm (youngComplement (ofRealYoung Ψ)) mu ((m : ℝ) + 1)
                ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)).indicator
                  (fun _ ↦ (1 : ℝ)))
            ≤ 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) ^ mu * 1 *
                (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) ^ (1 - mu) *
                  youngInv (ofRealYoung Ψ)
                    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) ^
                      (mu - 1))) :=
                mul_le_mul' (mul_le_mul_of_nonneg_left h1 zero_le) h2
          _ = K := by rw [mul_one]
      have hmeas_term : ∀ k : ℕ,
          AEMeasurable (fun x ↦ (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ)
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))) :=
        fun k ↦ (hf_meas k).restrict.eNorm.const_mul _
      have hmeas_tsum :
          AEMeasurable (fun x ↦ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ)
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))) := by
        simp_rw [tsum_eq_iSup_sum]
        exact AEMeasurable.iSup fun s ↦ Finset.aemeasurable_fun_sum s fun i _ ↦ hmeas_term i
      have hint_tsum :
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1),
            (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ) < ∞ := by
        rw [lintegral_tsum hmeas_term]
        have hterm_le : ∀ k : ℕ,
            ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1),
              (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ ≤ (2⁻¹ : ℝ≥0∞) ^ k * K := fun k ↦ by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp))]
          exact mul_le_mul_of_nonneg_left (hk_int k) zero_le
        calc (∑' k : ℕ,
              ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1),
                (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ)
            ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * K := tsum_le_tsum hterm_le
          _ = (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) * K := ENNReal.tsum_mul_right
          _ = 2 * K := by rw [htsum_half]
          _ < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hK_lt
      exact ae_lt_top' hmeas_tsum hint_tsum.ne
    have hUnion :
        (⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨m, mem_ball_zero_iff.2 (hm.trans (by linarith))⟩
    have hnull : volume {x | ¬ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ < ∞} = 0 := by
      have hsub : {x | ¬ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ < ∞} ⊆
          ⋃ m : ℕ, Metric.ball 0 ((m : ℝ) + 1) ∩
            {x | ¬ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ < ∞} := fun x hx ↦ by
        obtain ⟨m, hm⟩ := mem_iUnion.1 (hUnion ▸ mem_univ x)
        exact mem_iUnion.2 ⟨m, hm, hx⟩
      refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_))
      refine (tsum_eq_zero_iff.2 fun m ↦ ?_).le
      rw [inter_comm, ← Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet]
      exact ae_iff.1 (hball_ae m)
    exact ae_iff.2 hnull
  have hae_summable : ∀ᵐ x ∂volume, Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * f k x) := by
    filter_upwards [hae_summable_enorm] with x hx
    have hle : (∑' k : ℕ, ‖(2 : ℝ)⁻¹ ^ k * f k x‖ₑ) ≤
        ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * ‖f k x‖ₑ := by
      refine tsum_le_tsum fun k ↦ ?_
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    have hx' : (∑' k : ℕ, ‖(2 : ℝ)⁻¹ ^ k * f k x‖ₑ) ≠ ∞ := (hle.trans_lt hx).ne
    have hsum := tsum_eNorm_ne_top_iff_summable_norm.1 hx'
    refine hsum.congr fun k ↦ ?_
    exact Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn k x))
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k * f k x
  set F_part : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun N x ↦ ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k * f k x
  have hF_part_meas : ∀ N : ℕ, AEStronglyMeasurable (F_part N) volume := fun N ↦ by
    have hsum := Finset.aestronglyMeasurable_sum (Finset.range N)
      fun k _ ↦ (hf_meas k).const_mul ((2 : ℝ)⁻¹ ^ k)
    refine hsum.congr (ae_of_all volume fun x ↦ ?_)
    simp [F_part]
  have hF_tendsto : ∀ᵐ x ∂volume, Tendsto (fun N : ℕ ↦ F_part N x) atTop (𝓝 (F x)) :=
    hae_summable.mono fun x hx ↦ hx.hasSum.tendsto_sum_nat
  have hF_meas : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_part_meas hF_tendsto
  have hF_part_norm : ∀ N : ℕ, centralMorreyOrliczENorm (ofRealYoung Ψ) mu (F_part N) ≤ 2 := by
    intro N
    have hsum_le : centralMorreyOrliczENorm (ofRealYoung Ψ) mu (F_part N) ≤
        ∑ k ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ k := by
      induction N with
      | zero =>
          change centralMorreyOrliczENorm (ofRealYoung Ψ) mu 0 ≤ _
          rw [centralMorreyOrliczENorm_zero_of_map_zero (isYoungFunction_ofRealYoung' Ψ).map_zero]
          exact zero_le
      | succ N ih =>
          have hsplit : F_part (N + 1) = F_part N + fun x ↦ (2 : ℝ)⁻¹ ^ N * f N x := by
            ext x
            simp [F_part, Finset.sum_range_succ]
          rw [hsplit, Finset.sum_range_succ]
          refine (centralMorreyOrliczENorm_add_le (isYoungFunction_ofRealYoung' Ψ)
            (hF_part_meas N) ((hf_meas N).const_mul _)).trans ?_
          have hterm : centralMorreyOrliczENorm (ofRealYoung Ψ) mu
              (fun x ↦ (2 : ℝ)⁻¹ ^ N * f N x) = (2⁻¹ : ℝ≥0∞) ^ N := by
            change centralMorreyOrliczENorm (ofRealYoung Ψ) mu (((2 : ℝ)⁻¹ ^ N) • f N) = _
            rw [centralMorreyOrliczENorm_const_smul (isYoungFunction_ofRealYoung' Ψ), hf_Ψ_norm N,
              mul_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
              ENNReal.ofReal_ofNat]
          rw [hterm]
          exact add_le_add ih le_rfl
    exact hsum_le.trans ((sum_le_tsum (Finset.range N)).trans_eq htsum_half)
  have hF_Ψ_norm : centralMorreyOrliczENorm (ofRealYoung Ψ) mu F ≤ 2 := by
    rw [centralMorreyOrliczENorm_le_iff]
    intro r hr
    change centralMorreyBallENorm (ofRealYoung Ψ) mu r F ≤ ((2 : ℝ≥0) : ℝ≥0∞)
    rw [centralMorreyBallENorm_le_coe_iff (isYoungFunction_ofRealYoung' Ψ) hF_meas.restrict
      (by norm_num)]
    set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
    have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
    have hV_top : V ≠ ∞ := measure_ball_lt_top.ne
    have hpart_int : ∀ N : ℕ,
        ∫⁻ x in Metric.ball 0 r, ofRealYoung Ψ (‖F_part N x‖₊ / 2) ≤ V ^ mu := by
      intro N
      have hball : centralMorreyBallENorm (ofRealYoung Ψ) mu r (F_part N) ≤ ((2 : ℝ≥0) : ℝ≥0∞) :=
        (centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Ψ) mu hr
          (F_part N)).trans (hF_part_norm N)
      have hmod := (centralMorreyBallENorm_le_coe_iff (isYoungFunction_ofRealYoung' Ψ)
        (hF_part_meas N).restrict (by norm_num)).1 hball
      rw [ENNReal.rpow_neg] at hmod
      have hinv := (ENNReal.inv_mul_le_iff (ENNReal.rpow_pos hV_pos hV_top).ne'
        (ENNReal.rpow_ne_top_of_ne_zero hV_pos.ne' hV_top)).1 hmod
      simpa using hinv
    have hcont : Continuous (fun y : ℝ ↦ ofRealYoung Ψ (‖y‖₊ / 2)) := by
      have h1 : (fun y : ℝ ↦ ofRealYoung Ψ (‖y‖₊ / 2)) =
          fun y : ℝ ↦ ENNReal.ofReal (Ψ (|y| / 2)) := by
        ext y
        simp [ofRealYoung_apply]
      rw [h1]
      exact ENNReal.continuous_ofReal.comp
        (Ψ.continuousOn.comp_continuous (continuous_abs.div_const 2)
          fun _ ↦ mem_Ici.2 (by positivity))
    have hae_liminf :
        (fun x ↦ ofRealYoung Ψ (‖F x‖₊ / 2)) =ᵐ[volume.restrict (Metric.ball 0 r)]
          fun x ↦ atTop.liminf (fun N : ℕ ↦ ofRealYoung Ψ (‖F_part N x‖₊ / 2)) := by
      filter_upwards [ae_restrict_of_ae hF_tendsto] with x hx
      exact ((hcont.continuousAt.tendsto.comp hx).liminf_eq).symm
    have hFatou : ∫⁻ x in Metric.ball 0 r, ofRealYoung Ψ (‖F x‖₊ / 2) ≤ V ^ mu := by
      rw [lintegral_congr_ae hae_liminf]
      refine (lintegral_liminf_le' fun N ↦ ?_).trans ?_
      · exact (isYoungFunction_ofRealYoung' Ψ).measurable.comp_aemeasurable
          ((hF_part_meas N).restrict.nnNorm.aemeasurable.div_const 2)
      · exact liminf_le_of_frequently_le' (Frequently.of_forall hpart_int)
    rw [ENNReal.rpow_neg]
    exact (ENNReal.inv_mul_le_iff (ENNReal.rpow_pos hV_pos hV_top).ne'
      (ENNReal.rpow_ne_top_of_ne_zero hV_pos.ne' hV_top)).2 (by simpa using hFatou)
  have hF_loc : LocallyIntegrable F volume :=
    locallyIntegrable_of_centralMorreyOrliczENorm_lt_top_aux (isYoungFunction_ofRealYoung' Ψ) mu
      hF_meas (hF_Ψ_norm.trans_lt ENNReal.ofNat_lt_top)
  have hF_mem : MemCentralMorreyOrlicz (ofRealYoung Ψ) mu F :=
    ⟨hF_loc, hF_Ψ_norm.trans_lt ENNReal.ofNat_lt_top⟩
  have hF_Φ_fin : centralMorreyOrliczENorm (ofRealYoung Φ) lam F < ∞ := (hinc F hF_mem).2
  have hlow : ∀ k : ℕ, ((2 : ℝ≥0) ^ k : ℝ≥0∞) ≤
      centralMorreyOrliczENorm (ofRealYoung Φ) lam F := by
    intro k
    have hae_le : ∀ᵐ x ∂volume, ‖((2 : ℝ)⁻¹ ^ k) • f k x‖₊ ≤ ‖F x‖₊ := by
      filter_upwards [hae_summable] with x hx
      have hterm_le : (2 : ℝ)⁻¹ ^ k * f k x ≤ F x :=
        hx.le_tsum k fun j _ ↦ mul_nonneg (by positivity) (hf_nn j x)
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn k x)),
        Real.norm_of_nonneg (tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hf_nn j x))]
      exact hterm_le
    have hmono : centralMorreyOrliczENorm (ofRealYoung Φ) lam (((2 : ℝ)⁻¹ ^ k) • f k) ≤
        centralMorreyOrliczENorm (ofRealYoung Φ) lam F :=
      centralMorreyOrliczENorm_mono_ae (lam := lam)
        (isYoungFunction_ofRealYoung' Φ).monotone hae_le
    rw [centralMorreyOrliczENorm_const_smul (isYoungFunction_ofRealYoung' Φ),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat] at hmono
    have hpow_le : ((2 : ℝ≥0) ^ k : ℝ≥0∞) ≤
        (2⁻¹ : ℝ≥0∞) ^ k * centralMorreyOrliczENorm (ofRealYoung Φ) lam (f k) := by
      have h4 : ((4 ^ k : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k := by
        push_cast
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow]
      have h4_le : ((2 : ℝ≥0) ^ k : ℝ≥0∞) =
          (2⁻¹ : ℝ≥0∞) ^ k * ((4 ^ k : ℝ≥0) : ℝ≥0∞) := by
        rw [h4, ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_pow, one_mul]
        norm_cast
      exact h4_le.trans_le (mul_le_mul_of_nonneg_left (hf_Φ_big k).le zero_le)
    exact hpow_le.trans hmono
  lift centralMorreyOrliczENorm (ofRealYoung Φ) lam F to ℝ≥0 using hF_Φ_fin.ne with M hM
  set k : ℕ := ⌊(M : ℝ)⌋₊ + 1
  have hM_lt : (M : ℝ) < (2 : ℝ) ^ k := by
    have h1 : (M : ℝ) < (k : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one (M : ℝ)
    have h2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact h1.trans_le (by exact_mod_cast h2)
  have hM_le := hlow k
  rw [← ENNReal.coe_pow, ENNReal.coe_le_coe] at hM_le
  have hM_le' : (2 : ℝ) ^ k ≤ (M : ℝ) := by
    exact_mod_cast hM_le
  exact hM_lt.not_ge hM_le'

/-- Non-vacuity witness: power Orlicz functions `Φ(u) = u ^ p` and `Ψ(u) = u ^ q` with
`1 ≤ p ≤ q`, `0 ≤ μ < λ < 1`, and `(1 - λ) / p = (1 - μ) / q` satisfy `EmbeddingCondI`. -/
theorem embeddingCondI_power {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {lam mu : ℝ}
    (hmu1 : mu < 1) (hrel : (1 - lam) / p = (1 - mu) / q) :
    EmbeddingCondI (MusielakOrliczSeq.OrliczFun.power p hp)
      (MusielakOrliczSeq.OrliczFun.power q hq) lam mu := by
  refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hexp : q * ((lam - 1) / (mu - 1)) = p := by
    have hrel' : (lam - 1) / p = (mu - 1) / q := by
      calc (lam - 1) / p = -((1 - lam) / p) := by ring
        _ = -((1 - mu) / q) := by rw [hrel]
        _ = (mu - 1) / q := by ring
    have hmul : (lam - 1) * q = (mu - 1) * p := (div_eq_div_iff hp0.ne' hq0.ne').1 hrel'
    rw [mul_div_assoc', mul_comm q (lam - 1), hmul,
      mul_div_cancel_left₀ _ (sub_ne_zero.2 hmu1.ne)]
  simp only [MusielakOrliczSeq.OrliczFun.power_apply, div_one, ← Real.rpow_mul hu.le, hexp,
    le_refl]

/-- Non-vacuity witness: power Orlicz functions `Φ(u) = u ^ p` and `Ψ(u) = u ^ q` with
`1 ≤ p ≤ q`, `0 ≤ μ < λ < 1`, and `(1 - λ) / p = (1 - μ) / q` satisfy `EmbeddingCondII`. -/
theorem embeddingCondII_power {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    {lam mu : ℝ} (hrel : (1 - lam) / p = (1 - mu) / q) :
    EmbeddingCondII (MusielakOrliczSeq.OrliczFun.power p hp)
      (MusielakOrliczSeq.OrliczFun.power q hq) lam mu := by
  refine ⟨1, zero_lt_one, fun u r hu hr hinv ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [MusielakOrliczSeq.OrliczFun.inv_power q hq (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le] at hinv
  have hpq_le : p - q ≤ 0 := sub_nonpos.2 hpq
  have h1 : u ^ (p - q) ≤ (r ^ ((mu - 1) * (1 / q))) ^ (p - q) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) hinv.le hpq_le
  have hexp : (mu - 1) * (1 / q) * (p - q) = lam - mu := by
    have hrel' : (lam - 1) / p = (mu - 1) / q := by
      calc (lam - 1) / p = -((1 - lam) / p) := by ring
        _ = -((1 - mu) / q) := by rw [hrel]
        _ = (mu - 1) / q := by ring
    have hmul : (lam - 1) * q = (mu - 1) * p := (div_eq_div_iff hp0.ne' hq0.ne').1 hrel'
    calc (mu - 1) * (1 / q) * (p - q) = ((mu - 1) * p - (mu - 1) * q) / q := by ring
      _ = ((lam - 1) * q - (mu - 1) * q) / q := by rw [← hmul]
      _ = lam - mu := by field_simp [hq0.ne']; ring
  rw [← Real.rpow_mul hr.le, hexp] at h1
  have huq_pos : 0 < u ^ q := Real.rpow_pos_of_pos hu q
  calc MusielakOrliczSeq.OrliczFun.power p hp (u / 1) = u ^ p := by simp
    _ = u ^ (p - q) * u ^ q := by rw [← Real.rpow_add hu, sub_add_cancel]
    _ ≤ r ^ (lam - mu) * u ^ q := mul_le_mul_of_nonneg_right h1 huq_pos.le
    _ = MusielakOrliczSeq.OrliczFun.power q hq u * r ^ (lam - mu) := by simp [mul_comm]

/-- Negative witness: `EmbeddingCondI` fails for equal exponents when `λ < μ < 1`. -/
theorem not_embeddingCondI_power_of_lt {p : ℝ} (hp : 1 ≤ p) {lam mu : ℝ}
    (hmu1 : mu < 1) (hlt : lam < mu) :
    ¬ EmbeddingCondI (MusielakOrliczSeq.OrliczFun.power p hp)
      (MusielakOrliczSeq.OrliczFun.power p hp) lam mu := by
  rintro ⟨A₁, hA₁0, hA₁⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have he : 1 < (lam - 1) / (mu - 1) := by
    have h1 : 0 < 1 - mu := sub_pos.2 hmu1
    have hquot : (lam - 1) / (mu - 1) = (1 - lam) / (1 - mu) := by
      field_simp [sub_ne_zero.2 hmu1.ne, h1.ne']
      ring
    rw [hquot, one_lt_div h1]
    linarith
  have he' : 0 < p * ((lam - 1) / (mu - 1) - 1) := mul_pos hp0 (sub_pos.2 he)
  have hAp : 0 < A₁ ^ p := Real.rpow_pos_of_pos hA₁0 p
  set u : ℝ := (1 / (2 * A₁ ^ p)) ^ (1 / (p * ((lam - 1) / (mu - 1) - 1)))
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have h1 := hA₁ u hu0
  simp only [MusielakOrliczSeq.OrliczFun.power_apply, Real.div_rpow hu0.le hA₁0.le,
    ← Real.rpow_mul hu0.le] at h1
  have hpow : u ^ (p * ((lam - 1) / (mu - 1) - 1)) = 1 / (2 * A₁ ^ p) := by
    dsimp [u]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he'.ne', Real.rpow_one]
  have hsplit : u ^ (p * ((lam - 1) / (mu - 1))) =
      u ^ p * u ^ (p * ((lam - 1) / (mu - 1) - 1)) := by
    rw [← Real.rpow_add hu0]
    congr 1; ring
  rw [hsplit, hpow] at h1
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu0 p
  have hdiv : 1 / A₁ ^ p ≤ 1 / (2 * A₁ ^ p) := by
    have h1' : u ^ p * (1 / A₁ ^ p) ≤ u ^ p * (1 / (2 * A₁ ^ p)) := by
      simpa [div_eq_mul_inv] using h1
    exact le_of_mul_le_mul_left h1' hup
  linarith [show 1 / (2 * A₁ ^ p) < 1 / A₁ ^ p from by
    rw [div_lt_div_iff₀ (by positivity) hAp]; linarith]

/-- Concrete non-vacuity witness for Proposition 2 at `n = 2`, `p = 2`, `q = 4`, `λ = 1 / 2`,
and `μ = 0`: `Φ(u) = u ^ 2` and `Ψ(u) = u ^ 4` satisfy `EmbeddingCondI` and `EmbeddingCondII`,
and both the bounded embedding (`proposition2_bounded`) and set inclusion (`proposition2`)
from `M^{Ψ, 0}(0)` to `M^{Φ, 1/2}(0)` hold. -/
theorem proposition2_nonvacuity_witness :
    let Φ := MusielakOrliczSeq.OrliczFun.power 2 (by norm_num)
    let Ψ := MusielakOrliczSeq.OrliczFun.power 4 (by norm_num)
    (0 < (2 : ℕ) ∧ (1 : ℝ) ≤ 2 ∧ (1 : ℝ) ≤ 4 ∧ (2 : ℝ) ≤ 4 ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
      (1 - (1 / 2 : ℝ)) / 2 = (1 - 0) / 4) ∧
      EmbeddingCondI Φ Ψ (1 / 2) 0 ∧
      EmbeddingCondII Φ Ψ (1 / 2) 0 ∧
      (∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Ψ) 0 f →
          MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 2) f ∧
            centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 2) f ≤
              (C : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Ψ) 0 f) ∧
      (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Ψ) 0 f →
          MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 2) f) := by
  intro Φ Ψ
  have hI : EmbeddingCondI Φ Ψ (1 / 2) 0 :=
    embeddingCondI_power (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hII : EmbeddingCondII Φ Ψ (1 / 2) 0 :=
    embeddingCondII_power (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbd := (proposition2_bounded (n := 2) (by norm_num) Φ Ψ (lam := 1 / 2) (mu := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 ⟨hI, hII⟩
  have hinc := (proposition2 (n := 2) (by norm_num) Φ Ψ (lam := 1 / 2) (mu := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 ⟨hI, hII⟩
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩, hI, hII, hbd, hinc⟩

end PropositionTwo

end Papers.arxiv_2302_09538
