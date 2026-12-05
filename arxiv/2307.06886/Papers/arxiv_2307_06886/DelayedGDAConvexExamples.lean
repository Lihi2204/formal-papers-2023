module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Aritra Mitra, Hamed Hassani,
   "Min-Max Optimization under Delays", arXiv:2307.06886 (v3), https://arxiv.org/abs/2307.06886.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06886.DelayedGDAConvex
public import Papers.arxiv_2307_06886.Setup
public import PaperLib.Optimization.Minimax.StrongSaddle
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed Gradient Descent-Ascent (Convex–Concave): Counterexample and Witness

Companion witness module to `Papers.arxiv_2307_06886.DelayedGDAConvex` for Section IV
(`MainV2.tex` lines 409–618) of Adibi, Mitra, and Hassani, *Min-Max Optimization under Delays*
(`arXiv:2307.06886v3`).

## Main declarations

- `dgda_lemma5_counterexample`: explicit two-dimensional smooth convex–concave counterexample
  demonstrating that the factor `Real.sqrt 2` in `dgda_lemma5` cannot be omitted.
- `dgda_theorem2_intended_domain_witness`: non-degenerate two-dimensional smooth convex–concave
  saddle-point problem jointly satisfying all hypotheses of `dgda_theorem2`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2307_06886

private def ramp100 (t : ℝ) : ℝ := max 0 (min 100 (t - 1))

private def clamp1 (t : ℝ) : ℝ := max (-1) (min 1 t)

private def uDeriv (t : ℝ) : ℝ :=
  1 - (1 / 100) * (ramp100 t + ramp100 (-t))

private def h2Deriv (t : ℝ) : ℝ :=
  (51 / 100) * (ramp100 t - ramp100 (-t))

private def h1Deriv (t : ℝ) : ℝ :=
  h2Deriv t + clamp1 t

private def uFn (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, uDeriv s

private def h1Fn (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, h1Deriv s

private def h2Fn (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, h2Deriv s

private lemma continuous_ramp100 : Continuous ramp100 :=
  Continuous.max continuous_const
    (Continuous.min continuous_const (continuous_id.sub continuous_const))

private lemma continuous_clamp1 : Continuous clamp1 :=
  Continuous.max continuous_const (Continuous.min continuous_const continuous_id)

private lemma continuous_uDeriv : Continuous uDeriv :=
  continuous_const.sub
    (continuous_const.mul (continuous_ramp100.add (continuous_ramp100.comp continuous_neg)))

private lemma continuous_h2Deriv : Continuous h2Deriv :=
  continuous_const.mul (continuous_ramp100.sub (continuous_ramp100.comp continuous_neg))

private lemma continuous_h1Deriv : Continuous h1Deriv :=
  continuous_h2Deriv.add continuous_clamp1

private lemma ramp100_bounds (t : ℝ) : 0 ≤ ramp100 t ∧ ramp100 t ≤ 100 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma ramp100_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : ramp100 t = 0 :=
  max_eq_left (le_trans (min_le_right _ _) (by linarith))

private lemma ramp100_sum_le (t : ℝ) :
    0 ≤ ramp100 t + ramp100 (-t) ∧ ramp100 t + ramp100 (-t) ≤ 100 := by
  rcases le_total 0 t with ht | ht
  · have h0 : ramp100 (-t) = 0 := ramp100_eq_zero_of_le_one (by linarith)
    rw [h0, add_zero]; exact ramp100_bounds t
  · have h0 : ramp100 t = 0 := ramp100_eq_zero_of_le_one (by linarith)
    rw [h0, zero_add]; exact ramp100_bounds (-t)

private lemma uDeriv_bounds (t : ℝ) : 0 ≤ uDeriv t ∧ uDeriv t ≤ 1 := by
  have h := ramp100_sum_le t; dsimp only [uDeriv]; constructor <;> linarith

private lemma h2Deriv_abs_le (t : ℝ) : |h2Deriv t| ≤ 51 := by
  have h1 := ramp100_bounds t; have h2 := ramp100_bounds (-t)
  dsimp only [h2Deriv]; rw [abs_le]; constructor <;> linarith

private lemma clamp1_abs_le (t : ℝ) : |clamp1 t| ≤ 1 := by
  dsimp only [clamp1]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma h1Deriv_abs_le (t : ℝ) : |h1Deriv t| ≤ 52 := by
  dsimp only [h1Deriv]
  linarith [abs_add_le (h2Deriv t) (clamp1 t), h2Deriv_abs_le t, clamp1_abs_le t]

private lemma uDeriv_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : uDeriv t = 1 := by
  rw [abs_le] at ht; dsimp only [uDeriv]
  rw [ramp100_eq_zero_of_le_one ht.2, ramp100_eq_zero_of_le_one (by linarith)]; ring

private lemma h2Deriv_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : h2Deriv t = 0 := by
  rw [abs_le] at ht; dsimp only [h2Deriv]
  rw [ramp100_eq_zero_of_le_one ht.2, ramp100_eq_zero_of_le_one (by linarith)]; ring

private lemma h1Deriv_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : h1Deriv t = t := by
  have h2 := h2Deriv_of_abs_le_one ht; rw [abs_le] at ht
  dsimp only [h1Deriv, clamp1]; rw [h2, zero_add, min_eq_right ht.2, max_eq_right ht.1]

private lemma ramp100_mono_lip {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ramp100 b - ramp100 a ∧ ramp100 b - ramp100 a ≤ b - a := by
  dsimp only [ramp100]
  have hmin : min 100 (a - 1) ≤ min 100 (b - 1) := min_le_min_left 100 (by linarith)
  refine ⟨by linarith [max_le_max_left (0 : ℝ) hmin], ?_⟩
  have hmin_sub : min 100 (b - 1) - min 100 (a - 1) ≤ b - a := by
    rcases le_total 100 (b - 1) with hb | hb <;> rcases le_total 100 (a - 1) with ha | ha
    · rw [min_eq_left hb, min_eq_left ha]; linarith
    · rw [min_eq_left hb, min_eq_right ha]; linarith
    · rw [min_eq_right hb, min_eq_left ha]; linarith
    · rw [min_eq_right hb, min_eq_right ha]; linarith
  rcases le_total 0 (min 100 (b - 1)) with hb | hb <;>
    rcases le_total 0 (min 100 (a - 1)) with ha | ha
  · rw [max_eq_right hb, max_eq_right ha]; exact hmin_sub
  · rw [max_eq_right hb, max_eq_left ha]; linarith
  · rw [max_eq_left hb, max_eq_right ha]; linarith
  · rw [max_eq_left hb, max_eq_left ha]; linarith

private lemma h2_comb_mono_lip {c : ℝ} (hc : |c| ≤ 51) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ (h2Deriv b + c * uDeriv b) - (h2Deriv a + c * uDeriv a) ∧
      (h2Deriv b + c * uDeriv b) - (h2Deriv a + c * uDeriv a) ≤ (102 / 100) * (b - a) := by
  rw [abs_le] at hc
  have hid : ∀ t : ℝ, h2Deriv t + c * uDeriv t =
      c + ((51 - c) / 100) * ramp100 t - ((51 + c) / 100) * ramp100 (-t) := by
    intro t; dsimp only [h2Deriv, uDeriv]; ring
  rw [hid b, hid a, show (c + ((51 - c) / 100) * ramp100 b - ((51 + c) / 100) * ramp100 (-b)) -
    (c + ((51 - c) / 100) * ramp100 a - ((51 + c) / 100) * ramp100 (-a)) =
    ((51 - c) / 100) * (ramp100 b - ramp100 a) +
      ((51 + c) / 100) * (ramp100 (-a) - ramp100 (-b)) by ring]
  have hr1 := ramp100_mono_lip hab
  have hr2 := ramp100_mono_lip (neg_le_neg hab)
  have hc1 : 0 ≤ (51 - c) / 100 := by linarith
  have hc2 : 0 ≤ (51 + c) / 100 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma h1_comb_mono_lip {c : ℝ} (hc : |c| ≤ 51) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ (h1Deriv b + c * uDeriv b) - (h1Deriv a + c * uDeriv a) ∧
      (h1Deriv b + c * uDeriv b) - (h1Deriv a + c * uDeriv a) ≤ (102 / 100) * (b - a) := by
  let F : ℝ → ℝ := fun t ↦ h1Deriv t + c * uDeriv t
  change 0 ≤ F b - F a ∧ F b - F a ≤ (102 / 100) * (b - a)
  have h_left : ∀ x y, x ≤ y → y ≤ -1 → 0 ≤ F y - F x ∧ F y - F x ≤ (102 / 100) * (y - x) := by
    intro x y hxy hy
    have hcx : clamp1 x = -1 := by
      dsimp only [clamp1]; rw [min_eq_right (by linarith), max_eq_left (le_trans hxy hy)]
    have hcy : clamp1 y = -1 := by
      dsimp only [clamp1]; rw [min_eq_right (by linarith), max_eq_left hy]
    rw [show F y - F x = (h2Deriv y + c * uDeriv y) - (h2Deriv x + c * uDeriv x) by
      dsimp only [F, h1Deriv]; rw [hcx, hcy]; ring]
    exact h2_comb_mono_lip hc hxy
  have h_mid : ∀ x y, -1 ≤ x → x ≤ y → y ≤ 1 →
      0 ≤ F y - F x ∧ F y - F x ≤ (102 / 100) * (y - x) := by
    intro x y hx hxy hy
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx, le_trans hxy hy⟩
    have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨le_trans hx hxy, hy⟩
    dsimp only [F]
    rw [h1Deriv_of_abs_le_one hy_abs, uDeriv_of_abs_le_one hy_abs,
      h1Deriv_of_abs_le_one hx_abs, uDeriv_of_abs_le_one hx_abs]
    constructor <;> linarith
  have h_right : ∀ x y, 1 ≤ x → x ≤ y → 0 ≤ F y - F x ∧ F y - F x ≤ (102 / 100) * (y - x) := by
    intro x y hx hxy
    have hcx : clamp1 x = 1 := by
      dsimp only [clamp1]; rw [min_eq_left hx, max_eq_right (by norm_num)]
    have hcy : clamp1 y = 1 := by
      dsimp only [clamp1]; rw [min_eq_left (le_trans hx hxy), max_eq_right (by norm_num)]
    rw [show F y - F x = (h2Deriv y + c * uDeriv y) - (h2Deriv x + c * uDeriv x) by
      dsimp only [F, h1Deriv]; rw [hcx, hcy]; ring]
    exact h2_comb_mono_lip hc hxy
  rcases le_total a (-1) with ha | ha <;> rcases le_total b 1 with hb | hb
  · rcases le_total b (-1) with hb' | hb'
    · exact h_left a b hab hb'
    · have p1 := h_left a (-1) ha le_rfl; have p2 := h_mid (-1) b le_rfl hb' hb
      constructor <;> linarith
  · have p1 := h_left a (-1) ha le_rfl; have p2 := h_mid (-1) 1 le_rfl (by norm_num) le_rfl
    have p3 := h_right 1 b le_rfl hb; constructor <;> linarith
  · exact h_mid a b ha hab hb
  · rcases le_total a 1 with ha' | ha'
    · have p1 := h_mid a 1 ha ha' le_rfl; have p2 := h_right 1 b le_rfl hb
      constructor <;> linarith
    · exact h_right a b ha' hab

private lemma comb_lipschitz {F : ℝ → ℝ} {L : ℝ}
    (hmono : ∀ {a b : ℝ}, a ≤ b → 0 ≤ F b - F a ∧ F b - F a ≤ L * (b - a)) (a b : ℝ) :
    |F a - F b| ≤ L * |a - b| := by
  rcases le_total a b with hab | hba
  · have h := hmono hab
    rw [abs_sub_comm, abs_of_nonneg h.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h.2
  · have h := hmono hba
    rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h.2

private lemma h1_comb_lipschitz {c : ℝ} (hc : |c| ≤ 51) (a b : ℝ) :
    |(h1Deriv a + c * uDeriv a) - (h1Deriv b + c * uDeriv b)| ≤ (102 / 100) * |a - b| :=
  comb_lipschitz (h1_comb_mono_lip hc) a b

private lemma h2_comb_lipschitz {c : ℝ} (hc : |c| ≤ 51) (a b : ℝ) :
    |(h2Deriv a + c * uDeriv a) - (h2Deriv b + c * uDeriv b)| ≤ (102 / 100) * |a - b| :=
  comb_lipschitz (h2_comb_mono_lip hc) a b

private lemma hasDerivAt_integral_of_cont {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma hasDerivAt_uFn (t : ℝ) : HasDerivAt uFn (uDeriv t) t :=
  hasDerivAt_integral_of_cont continuous_uDeriv t

private lemma hasDerivAt_h1Fn (t : ℝ) : HasDerivAt h1Fn (h1Deriv t) t :=
  hasDerivAt_integral_of_cont continuous_h1Deriv t

private lemma hasDerivAt_h2Fn (t : ℝ) : HasDerivAt h2Fn (h2Deriv t) t :=
  hasDerivAt_integral_of_cont continuous_h2Deriv t

private lemma uFn_zero : uFn 0 = 0 := intervalIntegral.integral_same

private lemma h1Fn_zero : h1Fn 0 = 0 := intervalIntegral.integral_same

private lemma h2Fn_zero : h2Fn 0 = 0 := intervalIntegral.integral_same

private lemma mem_uIcc_abs_le_one {t s : ℝ} (ht : |t| ≤ 1) (hs : s ∈ Set.uIcc 0 t) : |s| ≤ 1 := by
  have ht' := abs_le.mp ht
  rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma uFn_eq_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : uFn t = t := by
  dsimp only [uFn]
  have hcongr : ∫ s in (0 : ℝ)..t, uDeriv s = ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ uDeriv_of_abs_le_one (mem_uIcc_abs_le_one ht hs)
  rw [hcongr]
  simp

private lemma h1Fn_eq_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : h1Fn t = t ^ 2 / 2 := by
  dsimp only [h1Fn]
  have hcongr : ∫ s in (0 : ℝ)..t, h1Deriv s = ∫ s in (0 : ℝ)..t, s :=
    intervalIntegral.integral_congr fun s hs ↦ h1Deriv_of_abs_le_one (mem_uIcc_abs_le_one ht hs)
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s _ ↦
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
  rw [hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 t)]
  ring

private lemma uFn_lipschitz (a b : ℝ) : |uFn a - uFn b| ≤ |a - b| := by
  have hlt : ∀ x y : ℝ, x < y → 0 ≤ uFn y - uFn x ∧ uFn y - uFn x ≤ y - x := by
    intro x y hxy
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope uFn uDeriv hxy
      (fun s _ ↦ (hasDerivAt_uFn s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hasDerivAt_uFn s)
    have hsub : uFn y - uFn x = uDeriv c * (y - x) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    have hb := uDeriv_bounds c
    have hyx : 0 < y - x := sub_pos.mpr hxy
    rw [hsub]
    exact ⟨mul_nonneg hb.1 hyx.le, by nlinarith⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := hlt a b hab
    rw [abs_sub_comm, abs_of_nonneg h.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab.le)]
    exact h.2
  · simp
  · have h := hlt b a hba
    rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hba.le)]
    exact h.2

private lemma uFn_neg (t : ℝ) : uFn (-t) = -uFn t := by
  let g : ℝ → ℝ := fun s ↦ uFn s + uFn (-s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h2 : HasDerivAt (fun x ↦ uFn (-x)) (uDeriv (-s) * (-1)) s :=
      (hasDerivAt_uFn (-s)).comp s (hasDerivAt_neg s)
    refine ((hasDerivAt_uFn s).add h2).congr_deriv ?_
    dsimp only [uDeriv]; rw [neg_neg]; ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  dsimp only [g] at hconst
  rw [neg_zero, uFn_zero, add_zero] at hconst
  linarith

private lemma uFn_abs_le (t : ℝ) : |uFn t| ≤ 51 := by
  have hmono : Monotone uFn :=
    monotone_of_hasDerivAt_nonneg hasDerivAt_uFn (fun s ↦ (uDeriv_bounds s).1)
  have h101 : uFn 101 = 51 := by
    dsimp only [uFn]
    have hsplit : ∫ s in (0 : ℝ)..101, uDeriv s =
        (∫ s in (0 : ℝ)..1, uDeriv s) + (∫ s in (1 : ℝ)..101, uDeriv s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (continuous_uDeriv.intervalIntegrable 0 1)
        (continuous_uDeriv.intervalIntegrable 1 101)).symm
    have hfirst : ∫ s in (0 : ℝ)..1, uDeriv s = 1 := by
      have : uFn 1 = 1 := uFn_eq_of_abs_le_one (by norm_num)
      simpa [uFn] using this
    have hcongr : ∫ s in (1 : ℝ)..101, uDeriv s = ∫ s in (1 : ℝ)..101, (101 - s) / 100 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      have h1 : ramp100 s = s - 1 := by
        dsimp only [ramp100]
        rw [min_eq_right (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
      have h2 : ramp100 (-s) = 0 := ramp100_eq_zero_of_le_one (by linarith [hs.1])
      dsimp only [uDeriv]; rw [h1, h2]; ring
    have hprim : ∀ s ∈ Set.uIcc (1 : ℝ) 101,
        HasDerivAt (fun x : ℝ ↦ x - (x - 1) ^ 2 / 200) ((101 - s) / 100) s := by
      intro s _
      have hd1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := (hasDerivAt_id s).sub_const 1
      refine ((hasDerivAt_id s).sub ((hd1.pow 2).div_const 200)).congr_deriv ?_
      norm_num; ring
    have hcont : Continuous (fun x : ℝ ↦ (101 - x) / 100) :=
      (continuous_const.sub continuous_id).div_const 100
    rw [hsplit, hfirst, hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable 1 101)]
    norm_num
  have hnonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ uFn s ∧ uFn s ≤ 51 := by
    intro s hs
    refine ⟨by simpa [uFn_zero] using hmono hs, ?_⟩
    by_cases hs101 : s ≤ 101
    · linarith [hmono hs101, h101]
    · push Not at hs101
      dsimp only [uFn]
      have hsplit : ∫ x in (0 : ℝ)..s, uDeriv x =
          (∫ x in (0 : ℝ)..101, uDeriv x) + (∫ x in (101 : ℝ)..s, uDeriv x) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (continuous_uDeriv.intervalIntegrable 0 101)
          (continuous_uDeriv.intervalIntegrable 101 s)).symm
      have htail : ∫ x in (101 : ℝ)..s, uDeriv x = ∫ _x in (101 : ℝ)..s, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hs101.le] at hx
        have h1 : ramp100 x = 100 := by
          dsimp only [ramp100]; rw [min_eq_left (by linarith [hx.1]), max_eq_right (by norm_num)]
        have h2 : ramp100 (-x) = 0 := ramp100_eq_zero_of_le_one (by linarith [hx.1])
        dsimp only [uDeriv]; rw [h1, h2]; ring
      have hfirst : ∫ x in (0 : ℝ)..101, uDeriv x = 51 := h101
      rw [hsplit, hfirst, htail]; simp
  rcases le_total 0 t with ht | ht
  · exact abs_le.mpr ⟨by linarith [(hnonneg t ht).1], (hnonneg t ht).2⟩
  · have h := hnonneg (-t) (by linarith)
    rw [uFn_neg] at h
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma h1Fn_neg (t : ℝ) : h1Fn (-t) = h1Fn t := by
  let g : ℝ → ℝ := fun s ↦ h1Fn s - h1Fn (-s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h2 : HasDerivAt (fun x ↦ h1Fn (-x)) (h1Deriv (-s) * (-1)) s :=
      (hasDerivAt_h1Fn (-s)).comp s (hasDerivAt_neg s)
    refine ((hasDerivAt_h1Fn s).sub h2).congr_deriv ?_
    have hclamp : max (-1 : ℝ) (min 1 (-s)) = -max (-1) (min 1 s) := by
      rcases le_total s (-1) with hs1 | hs1 <;> rcases le_total s 1 with hs2 | hs2
      · have h1 : min (1 : ℝ) (-s) = 1 := min_eq_left (by linarith)
        have h2 : min (1 : ℝ) s = s := min_eq_right hs2
        have h3 : max (-1 : ℝ) s = -1 := max_eq_left hs1
        rw [h1, h2, h3, max_eq_right (by norm_num)]; norm_num
      · linarith
      · have h1 : min (1 : ℝ) (-s) = -s := min_eq_right (by linarith)
        have h2 : max (-1 : ℝ) (-s) = -s := max_eq_right (by linarith)
        have h3 : min (1 : ℝ) s = s := min_eq_right hs2
        have h4 : max (-1 : ℝ) s = s := max_eq_right hs1
        rw [h1, h2, h3, h4]
      · have h1 : min (1 : ℝ) (-s) = -s := min_eq_right (by linarith)
        have h2 : max (-1 : ℝ) (-s) = -1 := max_eq_left (by linarith)
        have h3 : min (1 : ℝ) s = 1 := min_eq_left hs2
        rw [h1, h2, h3, max_eq_right (by norm_num)]
    dsimp only [h1Deriv, h2Deriv, clamp1]
    rw [neg_neg, hclamp]
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  dsimp only [g] at hconst
  rw [neg_zero, h1Fn_zero, sub_zero] at hconst
  linarith

private lemma h1Fn_ge_min_sq (t : ℝ) : (min |t| 1) ^ 2 / 2 ≤ h1Fn t := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → (min s 1) ^ 2 / 2 ≤ h1Fn s := by
    intro s hs
    let m := min s 1
    have hm0 : 0 ≤ m := le_min hs (by norm_num)
    have hms : m ≤ s := min_le_left _ _
    have hsplit : h1Fn s = h1Fn m + ∫ x in m..s, h1Deriv x := by
      dsimp only [h1Fn]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (continuous_h1Deriv.intervalIntegrable 0 m)
        (continuous_h1Deriv.intervalIntegrable m s)).symm
    have hm_val : h1Fn m = m ^ 2 / 2 :=
      h1Fn_eq_of_abs_le_one (abs_le.mpr ⟨by linarith, min_le_right _ _⟩)
    have htail : 0 ≤ ∫ x in m..s, h1Deriv x := by
      refine intervalIntegral.integral_nonneg hms fun x hx ↦ ?_
      have hmono := (h1_comb_mono_lip (c := 0) (by norm_num) (le_trans hm0 hx.1)).1
      have h0 : h1Deriv 0 = 0 := by simpa using h1Deriv_of_abs_le_one (by norm_num : |(0 : ℝ)| ≤ 1)
      linarith
    linarith
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hnonneg t ht
  · rw [abs_of_nonpos ht, ← h1Fn_neg t]; exact hnonneg (-t) (by linarith)

private lemma convexOn_comb_of_mono {f d : ℝ → ℝ} (c : ℝ)
    (hd : ∀ t, HasDerivAt f (d t) t)
    (hmono : ∀ {a b : ℝ}, a ≤ b → 0 ≤ (d b + c * uDeriv b) - (d a + c * uDeriv a)) :
    ConvexOn ℝ Set.univ (fun t ↦ f t + c * uFn t) := by
  have hdc : ∀ t, HasDerivAt (fun s ↦ f s + c * uFn s) (d t + c * uDeriv t) t :=
    fun t ↦ (hd t).add ((hasDerivAt_uFn t).const_mul c)
  refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hdc t).differentiableAt) ?_
  rw [show deriv (fun s ↦ f s + c * uFn s) = fun t ↦ d t + c * uDeriv t from
    funext fun t ↦ (hdc t).deriv]
  exact fun a b hab ↦ sub_nonneg.mp (hmono hab)

private lemma convexOn_h1_comb {c : ℝ} (hc : |c| ≤ 51) :
    ConvexOn ℝ Set.univ (fun t ↦ h1Fn t + c * uFn t) :=
  convexOn_comb_of_mono c hasDerivAt_h1Fn (fun hab ↦ (h1_comb_mono_lip hc hab).1)

private lemma convexOn_h2_comb {c : ℝ} (hc : |c| ≤ 51) :
    ConvexOn ℝ Set.univ (fun t ↦ h2Fn t + c * uFn t) :=
  convexOn_comb_of_mono c hasDerivAt_h2Fn (fun hab ↦ (h2_comb_mono_lip hc hab).1)

private lemma deriv_u_term_abs_le {d s c a B : ℝ} (hd : |d| ≤ B) (hs : |s| ≤ 1) (hc : |c| ≤ 51) :
    |d + s * uDeriv a * c| ≤ B + 51 := by
  have h1 := abs_le.mp hd
  have hud := uDeriv_bounds a
  have hmul : |s * uDeriv a * c| ≤ 51 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hud.1]
    have hsu : |s| * uDeriv a ≤ 1 := by nlinarith [abs_nonneg s]
    nlinarith [abs_nonneg c]
  have hm := abs_le.mp hmul
  rw [abs_le]; constructor <;> linarith

private lemma h1_u_term_abs_le {s c a : ℝ} (hs : |s| ≤ 1) (hc : |c| ≤ 51) :
    |h1Deriv a + s * uDeriv a * c| ≤ 103 := by
  linarith [deriv_u_term_abs_le (a := a) (h1Deriv_abs_le a) hs hc]

private lemma h2_u_term_abs_le {s c a : ℝ} (hs : |s| ≤ 1) (hc : |c| ≤ 51) :
    |h2Deriv a + s * uDeriv a * c| ≤ 102 := by
  linarith [deriv_u_term_abs_le (a := a) (h2Deriv_abs_le a) hs hc]

private lemma deriv_u_sub_lip {d : ℝ → ℝ}
    (hlip : ∀ {c : ℝ}, |c| ≤ 51 → ∀ a b,
      |(d a + c * uDeriv a) - (d b + c * uDeriv b)| ≤ (102 / 100) * |a - b|)
    {s x₁ x₂ y₁ y₂ : ℝ} (hs : |s| ≤ 1) :
    |(d x₁ + s * uDeriv x₁ * uFn y₁) - (d x₂ + s * uDeriv x₂ * uFn y₂)| ≤
      (102 / 100) * |x₁ - x₂| + |y₁ - y₂| := by
  have hsplit : (d x₁ + s * uDeriv x₁ * uFn y₁) - (d x₂ + s * uDeriv x₂ * uFn y₂) =
      ((d x₁ + (s * uFn y₁) * uDeriv x₁) - (d x₂ + (s * uFn y₁) * uDeriv x₂)) +
        (s * uDeriv x₂) * (uFn y₁ - uFn y₂) := by ring
  rw [hsplit]
  have hsc : |s * uFn y₁| ≤ 51 := by
    rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (uFn y₁), uFn_abs_le y₁]
  have ha := hlip hsc x₁ x₂
  have hb : |(s * uDeriv x₂) * (uFn y₁ - uFn y₂)| ≤ |y₁ - y₂| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (uDeriv_bounds x₂).1]
    have hsu : |s| * uDeriv x₂ ≤ 1 := by nlinarith [abs_nonneg s, (uDeriv_bounds x₂).2]
    nlinarith [abs_nonneg (uFn y₁ - uFn y₂), uFn_lipschitz y₁ y₂]
  linarith [abs_add_le
    ((d x₁ + (s * uFn y₁) * uDeriv x₁) - (d x₂ + (s * uFn y₁) * uDeriv x₂))
    ((s * uDeriv x₂) * (uFn y₁ - uFn y₂))]

private lemma h1_u_sub_lip {s x₁ x₂ y₁ y₂ : ℝ} (hs : |s| ≤ 1) :
    |(h1Deriv x₁ + s * uDeriv x₁ * uFn y₁) - (h1Deriv x₂ + s * uDeriv x₂ * uFn y₂)| ≤
      (102 / 100) * |x₁ - x₂| + |y₁ - y₂| :=
  deriv_u_sub_lip (fun hc ↦ h1_comb_lipschitz hc) hs

private lemma h2_u_sub_lip {s x₁ x₂ y₁ y₂ : ℝ} (hs : |s| ≤ 1) :
    |(h2Deriv x₁ + s * uDeriv x₁ * uFn y₁) - (h2Deriv x₂ + s * uDeriv x₂ * uFn y₂)| ≤
      (102 / 100) * |x₁ - x₂| + |y₁ - y₂| :=
  deriv_u_sub_lip (fun hc ↦ h2_comb_lipschitz hc) hs

private lemma h1_u_add_lip (x₁ x₂ y₁ y₂ : ℝ) :
    |(h1Deriv x₁ + uDeriv x₁ * uFn y₁) - (h1Deriv x₂ + uDeriv x₂ * uFn y₂)| ≤
      (102 / 100) * |x₁ - x₂| + |y₁ - y₂| := by
  simpa only [one_mul] using h1_u_sub_lip (s := 1) (x₁ := x₁) (x₂ := x₂)
    (y₁ := y₁) (y₂ := y₂) (by norm_num)

private lemma h1_u_minus_lip (x₁ x₂ y₁ y₂ : ℝ) :
    |(h1Deriv x₁ - uDeriv x₁ * uFn y₁) - (h1Deriv x₂ - uDeriv x₂ * uFn y₂)| ≤
      (102 / 100) * |x₁ - x₂| + |y₁ - y₂| := by
  have heq : (h1Deriv x₁ - uDeriv x₁ * uFn y₁) - (h1Deriv x₂ - uDeriv x₂ * uFn y₂) =
      (h1Deriv x₁ + (-1) * uDeriv x₁ * uFn y₁) -
        (h1Deriv x₂ + (-1) * uDeriv x₂ * uFn y₂) := by ring
  rw [heq]; exact h1_u_sub_lip (by norm_num)

private lemma euclid2_norm_sq (v : Euclid 2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

private lemma euclid2_inner (u v : Euclid 2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma euclid2_single_apply (a b : ℝ) :
    (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a +
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b) 0 = a ∧
    (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a +
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b) 1 = b := by
  constructor <;> simp [EuclideanSpace.single]

private lemma euclid2_single_norm_le {a b B : ℝ} (A₁ A₂ : ℝ) (hB : 0 ≤ B)
    (ha : |a| ≤ A₁) (hb : |b| ≤ A₂) (hsq : A₁ ^ 2 + A₂ ^ 2 ≤ B ^ 2) :
    ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a +
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b‖ ≤ B := by
  have hc := euclid2_single_apply a b
  have hnorm_sq : ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a +
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b‖ ^ 2 ≤ B ^ 2 := by
    rw [euclid2_norm_sq, hc.1, hc.2]
    have ha2 : a ^ 2 ≤ A₁ ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : b ^ 2 ≤ A₂ ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    linarith
  exact le_of_sq_le_sq hnorm_sq hB

private lemma euclid2_single_sub_norm_le {a₁ a₂ b₁ b₂ L : ℝ} (c₀ c₁ : ℝ) {x y : Euclid 2}
    (hL : 1 ≤ L) (hc : c₀ ^ 2 + c₁ ^ 2 = ‖y‖ ^ 2)
    (ha : |a₁ - a₂| ≤ L * |x 0| + |c₀|) (hb : |b₁ - b₂| ≤ L * |x 1| + |c₁|) :
    ‖(EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a₁ +
        EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b₁) -
      (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a₂ +
        EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b₂)‖ ≤ L * (‖x‖ + ‖y‖) := by
  set u := (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a₁ +
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b₁) -
    (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) a₂ +
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) b₂)
  have hc1 := euclid2_single_apply a₁ b₁; have hc2 := euclid2_single_apply a₂ b₂
  have hu0 : |u 0| ≤ L * |x 0| + |c₀| := by
    dsimp only [u]; rw [PiLp.sub_apply, hc1.1, hc2.1]; exact ha
  have hu1 : |u 1| ≤ L * |x 1| + |c₁| := by
    dsimp only [u]; rw [PiLp.sub_apply, hc1.2, hc2.2]; exact hb
  have hrhs_nonneg : 0 ≤ L * ‖x‖ + ‖y‖ := by positivity
  have hcs : |x 0| * |c₀| + |x 1| * |c₁| ≤ ‖x‖ * ‖y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, euclid2_norm_sq x, ← hc, ← sq_abs (x 0), ← sq_abs (x 1),
      ← sq_abs c₀, ← sq_abs c₁]
    nlinarith [sq_nonneg (|x 0| * |c₁| - |x 1| * |c₀|)]
  have hsq : ‖u‖ ^ 2 ≤ (L * ‖x‖ + ‖y‖) ^ 2 := by
    have h0sq : (u 0) ^ 2 ≤ (L * |x 0| + |c₀|) ^ 2 := by
      rw [← sq_abs (u 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hu0 2
    have h1sq : (u 1) ^ 2 ≤ (L * |x 1| + |c₁|) ^ 2 := by
      rw [← sq_abs (u 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
    have h2L : 2 * L * (|x 0| * |c₀| + |x 1| * |c₁|) ≤ 2 * L * (‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    calc ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := euclid2_norm_sq u
      _ ≤ (L * |x 0| + |c₀|) ^ 2 + (L * |x 1| + |c₁|) ^ 2 := add_le_add h0sq h1sq
      _ = L ^ 2 * (|x 0| ^ 2 + |x 1| ^ 2) +
            2 * L * (|x 0| * |c₀| + |x 1| * |c₁|) + (|c₀| ^ 2 + |c₁| ^ 2) := by ring
      _ ≤ L ^ 2 * ‖x‖ ^ 2 + 2 * L * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 := by
          rw [euclid2_norm_sq x, sq_abs, sq_abs, sq_abs, sq_abs, hc]; linarith
      _ = (L * ‖x‖ + ‖y‖) ^ 2 := by ring
  have hle1 : ‖u‖ ≤ L * ‖x‖ + ‖y‖ := le_of_sq_le_sq hsq hrhs_nonneg
  nlinarith [norm_nonneg y]

private lemma hasDerivAt_h1_aff_u (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ h1Fn s + (a * s + b * uFn s)) (a + h1Deriv t + b * uDeriv t) t := by
  refine ((hasDerivAt_h1Fn t).add
    (((hasDerivAt_id t).const_mul a).add ((hasDerivAt_uFn t).const_mul b))).congr_deriv ?_
  simp; ring

private lemma hasDerivAt_h2_aff_u (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ h2Fn s + (a * s + b * uFn s)) (a + h2Deriv t + b * uDeriv t) t := by
  refine ((hasDerivAt_h2Fn t).add
    (((hasDerivAt_id t).const_mul a).add ((hasDerivAt_uFn t).const_mul b))).congr_deriv ?_
  simp; ring

private lemma hasFDerivAt_euclid2_sep {g₀ g₁ d₀ d₁ : ℝ → ℝ}
    (hg₀ : ∀ t, HasDerivAt g₀ (d₀ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (d₁ t) t)
    (c : ℝ) (x : Euclid 2) :
    HasFDerivAt (fun x' : Euclid 2 ↦ g₀ (x' 0) + g₁ (x' 1) + c)
      (innerSL ℝ (EuclideanSpace.single 0 (d₀ (x 0)) +
        EuclideanSpace.single 1 (d₁ (x 1)))) x := by
  let p₀ : Euclid 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : Euclid 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  refine ((((hg₀ (p₀ x)).hasFDerivAt.comp x p₀.hasFDerivAt).add
    ((hg₁ (p₁ x)).hasFDerivAt.comp x p₁.hasFDerivAt)).add
    (hasFDerivAt_const c x)).congr_fderiv ?_
  ext w; simp [p₀, p₁, innerSL_apply_apply, EuclideanSpace.inner_single_left, mul_comm]

private lemma hasFDerivAt_euclid2_neg_sep {g₀ g₁ d₀ d₁ : ℝ → ℝ}
    (hg₀ : ∀ t, HasDerivAt g₀ (d₀ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (d₁ t) t)
    (c : ℝ) (y : Euclid 2) :
    HasFDerivAt (fun y' : Euclid 2 ↦ -(g₀ (y' 0) + g₁ (y' 1)) + c)
      (innerSL ℝ (EuclideanSpace.single 0 (-d₀ (y 0)) +
        EuclideanSpace.single 1 (-d₁ (y 1)))) y := by
  have hbase := (hasFDerivAt_euclid2_sep hg₀ hg₁ 0 y).neg.add (hasFDerivAt_const c y)
  rw [show (-(fun y' : Euclid 2 ↦ g₀ (y' 0) + g₁ (y' 1) + 0) + fun _ ↦ c) =
    (fun y' : Euclid 2 ↦ -(g₀ (y' 0) + g₁ (y' 1)) + c) by ext y'; simp] at hbase
  refine hbase.congr_fderiv ?_
  ext w; simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]; ring

private lemma convexOn_euclid2_coord {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (i : Fin 2) :
    ConvexOn ℝ Set.univ (fun x' : Euclid 2 ↦ g (x' i)) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ hg.2 trivial trivial ha hb hab⟩

private lemma convexOn_euclid2_sep {g₀ g₁ : ℝ → ℝ}
    (hg₀ : ConvexOn ℝ Set.univ g₀) (hg₁ : ConvexOn ℝ Set.univ g₁) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x' : Euclid 2 ↦ g₀ (x' 0) + g₁ (x' 1) + c) :=
  ((convexOn_euclid2_coord hg₀ 0).add (convexOn_euclid2_coord hg₁ 1)).add
    (convexOn_const c convex_univ)

private lemma concaveOn_euclid2_neg_sep {g₀ g₁ : ℝ → ℝ}
    (hg₀ : ConvexOn ℝ Set.univ g₀) (hg₁ : ConvexOn ℝ Set.univ g₁) (c : ℝ) :
    ConcaveOn ℝ Set.univ (fun y' : Euclid 2 ↦ -(g₀ (y' 0) + g₁ (y' 1)) + c) :=
  ((convexOn_euclid2_coord hg₀ 0).add (convexOn_euclid2_coord hg₁ 1)).neg.add
    (concaveOn_const c convex_univ)

private lemma convexOn_h1_aff_u (a : ℝ) {c : ℝ} (hc : |c| ≤ 51) :
    ConvexOn ℝ Set.univ (fun t ↦ (h1Fn t + c * uFn t) + a * t) :=
  (convexOn_h1_comb hc).add ((LinearMap.mul ℝ ℝ a).convexOn convex_univ)

private lemma convexOn_h2_aff_u (a : ℝ) {c : ℝ} (hc : |c| ≤ 51) :
    ConvexOn ℝ Set.univ (fun t ↦ (h2Fn t + c * uFn t) + a * t) :=
  (convexOn_h2_comb hc).add ((LinearMap.mul ℝ ℝ a).convexOn convex_univ)

/-- Explicit two-dimensional smooth convex-concave counterexample demonstrating that the delay
error bound cannot omit the `Real.sqrt 2` factor. -/
theorem dgda_lemma5_counterexample :
    ∃ (f : Euclid 2 → Euclid 2 → ℝ) (gx gy : Euclid 2 → Euclid 2 → Euclid 2),
      let G : ℝ := 10152
      let L : ℝ := 102 / 100
      let τ : ℕ → ℕ := fun k ↦ if k ≤ 1 then 0 else 1
      let τ_max : ℕ := 1
      let α : ℝ := 1 / 10000
      HasPartialGrads f gx gy ∧
        IsConvexConcave f ∧
        SatisfiesAssumption1 gx gy G ∧
        SatisfiesAssumption2 gx gy L ∧
        IsBoundedDelaySeq τ τ_max ∧
        0 < α ∧
        2 * α * L * G * (τ_max : ℝ) < ‖dgdaErr gx gy α τ 0 2‖ := by
  let g : ℝ := 10000
  let f : Euclid 2 → Euclid 2 → ℝ := fun x y ↦
    -g * x 0 + g * y 1 + h1Fn (x 0) + h1Fn (x 1) - h1Fn (y 0) - h2Fn (y 1) +
      uFn (x 0) * uFn (y 1) - uFn (x 1) * uFn (y 0)
  let gx : Euclid 2 → Euclid 2 → Euclid 2 := fun x y ↦
    EuclideanSpace.single 0 (-g + h1Deriv (x 0) + uDeriv (x 0) * uFn (y 1)) +
      EuclideanSpace.single 1 (h1Deriv (x 1) - uDeriv (x 1) * uFn (y 0))
  let gy : Euclid 2 → Euclid 2 → Euclid 2 := fun x y ↦
    EuclideanSpace.single 0 (-h1Deriv (y 0) - uFn (x 1) * uDeriv (y 0)) +
      EuclideanSpace.single 1 (g - h2Deriv (y 1) + uFn (x 0) * uDeriv (y 1))
  refine ⟨f, gx, gy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasPartialGrads_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have heq : (fun x' : Euclid 2 ↦ f x' y) =
          (fun x' : Euclid 2 ↦ (h1Fn (x' 0) + (-g * x' 0 + uFn (y 1) * uFn (x' 0))) +
            (h1Fn (x' 1) + (0 * x' 1 + (-uFn (y 0)) * uFn (x' 1))) +
            (g * y 1 - h1Fn (y 0) - h2Fn (y 1))) := by
        ext x'; dsimp only [f]; ring
      rw [heq]
      refine (hasFDerivAt_euclid2_sep (hasDerivAt_h1_aff_u (-g) (uFn (y 1)))
        (hasDerivAt_h1_aff_u 0 (-uFn (y 0))) _ x).congr_fderiv ?_
      ext w; simp [gx, innerSL_apply_apply, EuclideanSpace.inner_single_left]; ring
    · have heq : (fun y' : Euclid 2 ↦ f x y') =
          (fun y' : Euclid 2 ↦ -((h1Fn (y' 0) + (0 * y' 0 + uFn (x 1) * uFn (y' 0))) +
            (h2Fn (y' 1) + ((-g) * y' 1 + (-uFn (x 0)) * uFn (y' 1)))) +
            (-g * x 0 + h1Fn (x 0) + h1Fn (x 1))) := by
        ext y'; dsimp only [f]; ring
      rw [heq]
      refine (hasFDerivAt_euclid2_neg_sep (hasDerivAt_h1_aff_u 0 (uFn (x 1)))
        (hasDerivAt_h2_aff_u (-g) (-uFn (x 0)))
        (-g * x 0 + h1Fn (x 0) + h1Fn (x 1)) y).congr_fderiv ?_
      ext w; simp [gy, innerSL_apply_apply, EuclideanSpace.inner_single_left]; ring
  · rw [isConvexConcave_iff]
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · have h1 := convexOn_h1_comb (c := -uFn (y 0)) (by rw [abs_neg]; exact uFn_abs_le (y 0))
      have heq : (fun x' : Euclid 2 ↦ f x' y) =
          (fun x' : Euclid 2 ↦ ((h1Fn (x' 0) + uFn (y 1) * uFn (x' 0)) + (-g) * x' 0) +
            (h1Fn (x' 1) + (-uFn (y 0)) * uFn (x' 1)) +
            (g * y 1 - h1Fn (y 0) - h2Fn (y 1))) := by
        ext x'; dsimp only [f]; ring
      rw [heq]; exact convexOn_euclid2_sep (convexOn_h1_aff_u (-g) (uFn_abs_le (y 1))) h1 _
    · have h1' := convexOn_h2_aff_u (-g) (c := -uFn (x 0)) (by rw [abs_neg]; exact uFn_abs_le (x 0))
      have heq : (fun y' : Euclid 2 ↦ f x y') =
          (fun y' : Euclid 2 ↦ -((h1Fn (y' 0) + uFn (x 1) * uFn (y' 0)) +
            ((h2Fn (y' 1) + (-uFn (x 0)) * uFn (y' 1)) + (-g) * y' 1)) +
            (-g * x 0 + h1Fn (x 0) + h1Fn (x 1))) := by
        ext y'; dsimp only [f]; ring
      rw [heq]; exact concaveOn_euclid2_neg_sep (convexOn_h1_comb (uFn_abs_le (x 1))) h1' _
  · rw [satisfiesAssumption1_iff]
    refine ⟨by norm_num, fun x y ↦ ⟨?_, ?_⟩⟩
    · refine euclid2_single_norm_le 10103 103 (by norm_num) ?_ ?_ (by norm_num)
      · have hb := abs_le.mp
          (h1_u_term_abs_le (s := 1) (by norm_num) (uFn_abs_le (y 1)) (a := x 0))
        rw [abs_le]; dsimp only [g]; constructor <;> linarith
      · have hb := h1_u_term_abs_le (s := -1) (by norm_num) (uFn_abs_le (y 0)) (a := x 1)
        simpa [sub_eq_add_neg, neg_mul] using hb
    · refine euclid2_single_norm_le 103 10102 (by norm_num) ?_ ?_ (by norm_num)
      · have hb := h1_u_term_abs_le (s := 1) (by norm_num) (uFn_abs_le (x 1)) (a := y 0)
        rw [show -h1Deriv (y 0) - uFn (x 1) * uDeriv (y 0) =
          -(h1Deriv (y 0) + 1 * uDeriv (y 0) * uFn (x 1)) by ring, abs_neg]; exact hb
      · have hb := abs_le.mp
          (h2_u_term_abs_le (s := -1) (by norm_num) (uFn_abs_le (x 0)) (a := y 1))
        rw [show g - h2Deriv (y 1) + uFn (x 0) * uDeriv (y 1) =
          g - (h2Deriv (y 1) + (-1) * uDeriv (y 1) * uFn (x 0)) by ring, abs_le]
        dsimp only [g]; constructor <;> linarith
  · rw [satisfiesAssumption2_iff]
    refine ⟨by norm_num, fun x₁ x₂ y₁ y₂ ↦ ⟨?_, ?_⟩⟩
    · refine euclid2_single_sub_norm_le ((y₁ - y₂) 1) ((y₁ - y₂) 0) (by norm_num)
        (by rw [euclid2_norm_sq (y₁ - y₂)]; exact add_comm _ _) ?_ ?_
      · rw [show (-g + h1Deriv (x₁ 0) + uDeriv (x₁ 0) * uFn (y₁ 1)) -
            (-g + h1Deriv (x₂ 0) + uDeriv (x₂ 0) * uFn (y₂ 1)) =
            (h1Deriv (x₁ 0) + uDeriv (x₁ 0) * uFn (y₁ 1)) -
              (h1Deriv (x₂ 0) + uDeriv (x₂ 0) * uFn (y₂ 1)) by ring,
          PiLp.sub_apply, PiLp.sub_apply]
        exact h1_u_add_lip _ _ _ _
      · rw [PiLp.sub_apply, PiLp.sub_apply]; exact h1_u_minus_lip _ _ _ _
    · have hsym := euclid2_single_sub_norm_le ((x₁ - x₂) 1) ((x₁ - x₂) 0) (L := 102 / 100)
        (x := y₁ - y₂) (y := x₁ - x₂)
        (a₁ := -h1Deriv (y₁ 0) - uFn (x₁ 1) * uDeriv (y₁ 0))
        (a₂ := -h1Deriv (y₂ 0) - uFn (x₂ 1) * uDeriv (y₂ 0))
        (b₁ := g - h2Deriv (y₁ 1) + uFn (x₁ 0) * uDeriv (y₁ 1))
        (b₂ := g - h2Deriv (y₂ 1) + uFn (x₂ 0) * uDeriv (y₂ 1))
        (by norm_num) (by rw [euclid2_norm_sq (x₁ - x₂)]; exact add_comm _ _) ?_ ?_
      · linarith
      · rw [show (-h1Deriv (y₁ 0) - uFn (x₁ 1) * uDeriv (y₁ 0)) -
            (-h1Deriv (y₂ 0) - uFn (x₂ 1) * uDeriv (y₂ 0)) =
            -((h1Deriv (y₁ 0) + uDeriv (y₁ 0) * uFn (x₁ 1)) -
              (h1Deriv (y₂ 0) + uDeriv (y₂ 0) * uFn (x₂ 1))) by ring,
          abs_neg, PiLp.sub_apply, PiLp.sub_apply]
        exact h1_u_add_lip _ _ _ _
      · rw [show (g - h2Deriv (y₁ 1) + uFn (x₁ 0) * uDeriv (y₁ 1)) -
            (g - h2Deriv (y₂ 1) + uFn (x₂ 0) * uDeriv (y₂ 1)) =
            -((h2Deriv (y₁ 1) + (-1) * uDeriv (y₁ 1) * uFn (x₁ 0)) -
              (h2Deriv (y₂ 1) + (-1) * uDeriv (y₂ 1) * uFn (x₂ 0))) by ring,
          abs_neg, PiLp.sub_apply, PiLp.sub_apply]
        exact h2_u_sub_lip (by norm_num)
  · refine ⟨by norm_num, fun k _ ↦ ?_⟩
    dsimp only; split_ifs <;> norm_num
  · norm_num
  · have hu0 : uFn 0 = 0 := uFn_zero
    have hu1 : uFn 1 = 1 := uFn_eq_of_abs_le_one (by norm_num)
    have hud0 : uDeriv 0 = 1 := uDeriv_of_abs_le_one (by norm_num)
    have hud1 : uDeriv 1 = 1 := uDeriv_of_abs_le_one (by norm_num)
    have hh1d0 : h1Deriv 0 = 0 := by simpa using h1Deriv_of_abs_le_one (by norm_num)
    have hh1d1 : h1Deriv 1 = 1 := by simpa using h1Deriv_of_abs_le_one (by norm_num)
    have hh2d1 : h2Deriv 1 = 0 := h2Deriv_of_abs_le_one (by norm_num)
    have hphi0 : saddleOp gx gy 0 =
        mkJoint (EuclideanSpace.single 0 (-10000)) (EuclideanSpace.single 1 (-10000)) := by
      change mkJoint (gx (jointX 0) (jointY 0)) (-gy (jointX 0) (jointY 0)) = _
      rw [show jointX (0 : JointEuclid 2 2) = 0 from rfl,
        show jointY (0 : JointEuclid 2 2) = 0 from rfl,
        show gx 0 0 = EuclideanSpace.single 0 (-10000) by
          dsimp only [gx, g]; rw [show (0 : Euclid 2) 0 = 0 from rfl,
            show (0 : Euclid 2) 1 = 0 from rfl, hh1d0, hud0, hu0]; simp,
        show gy 0 0 = EuclideanSpace.single 1 10000 by
          dsimp only [gy, g]; rw [show (0 : Euclid 2) 0 = 0 from rfl,
            show (0 : Euclid 2) 1 = 0 from rfl, hh1d0, h2Deriv_of_abs_le_one (by norm_num),
            hud0, hu0]; simp]
      congr 1; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    let x₂ : Euclid 2 := EuclideanSpace.single 0 1
    let y₂ : Euclid 2 := EuclideanSpace.single 1 1
    let τ₀ : ℕ → ℕ := fun k ↦ if k ≤ 1 then 0 else 1
    let α₀ : ℝ := 1 / 10000
    change 2 * α₀ * (102 / 100) * 10152 * ((1 : ℕ) : ℝ) < ‖dgdaErr gx gy α₀ τ₀ 0 2‖
    have hz1 : dgdaSeq gx gy α₀ τ₀ 0 1 = 0 := dgdaSeq_of_le_one (le_rfl : (1 : ℤ) ≤ 1)
    have hz2 : dgdaSeq gx gy α₀ τ₀ 0 2 = mkJoint x₂ y₂ := by
      have hstep := dgdaSeq_succ gx gy α₀ τ₀ 0 (le_rfl : 1 ≤ 1)
      have hdel1 : dgdaSeq gx gy α₀ τ₀ 0 ((1 : ℕ) - (τ₀ 1 : ℤ)) = 0 := by simpa [τ₀] using hz1
      rw [show (2 : ℤ) = (1 : ℕ) + 1 by norm_num, hstep, hdel1, hphi0]
      simp only [Nat.cast_one, hz1, zero_sub]
      change mkJoint (-(α₀ • EuclideanSpace.single 0 (-10000)))
        (-(α₀ • EuclideanSpace.single 1 (-10000))) = mkJoint x₂ y₂
      congr 1
      · ext i; fin_cases i <;> simp [α₀, x₂, EuclideanSpace.single]
      · ext i; fin_cases i <;> simp [α₀, y₂, EuclideanSpace.single]
    have hx₂ : x₂ 0 = 1 ∧ x₂ 1 = 0 ∧ y₂ 0 = 0 ∧ y₂ 1 = 1 := by simp [x₂, y₂, EuclideanSpace.single]
    have hphi2 : saddleOp gx gy (mkJoint x₂ y₂) =
        mkJoint (EuclideanSpace.single 0 (-9998)) (EuclideanSpace.single 1 (-10001)) := by
      change mkJoint (gx x₂ y₂) (-gy x₂ y₂) = _
      rw [show gx x₂ y₂ = EuclideanSpace.single 0 (-9998) by
          dsimp only [gx, g]; rw [hx₂.1, hx₂.2.1, hx₂.2.2.1, hx₂.2.2.2,
            hh1d1, hh1d0, hud1, hud0, hu1, hu0]; norm_num,
        show gy x₂ y₂ = EuclideanSpace.single 1 10001 by
          dsimp only [gy, g]; rw [hx₂.1, hx₂.2.1, hx₂.2.2.1, hx₂.2.2.2,
            hh1d0, hh2d1, hud0, hud1, hu0, hu1]; norm_num]
      congr 1; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have herr : dgdaErr gx gy α₀ τ₀ 0 2 =
        mkJoint (EuclideanSpace.single 0 2) (EuclideanSpace.single 1 (-1)) := by
      change saddleOp gx gy (dgdaSeq gx gy α₀ τ₀ 0 ((2 : ℕ) : ℤ)) -
        saddleOp gx gy (dgdaSeq gx gy α₀ τ₀ 0 (((2 : ℕ) : ℤ) - (τ₀ 2 : ℤ))) = _
      rw [show dgdaSeq gx gy α₀ τ₀ 0 ((2 : ℕ) : ℤ) = mkJoint x₂ y₂ from hz2,
        show dgdaSeq gx gy α₀ τ₀ 0 (((2 : ℕ) : ℤ) - (τ₀ 2 : ℤ)) = 0 by simpa [τ₀] using hz1,
        hphi2, hphi0]
      change mkJoint (EuclideanSpace.single 0 (-9998) - EuclideanSpace.single 0 (-10000))
        (EuclideanSpace.single 1 (-10001) - EuclideanSpace.single 1 (-10000)) = _
      congr 1
      · ext i; fin_cases i; · simp [EuclideanSpace.single]; norm_num
        · simp [EuclideanSpace.single]
      · ext i; fin_cases i; · simp [EuclideanSpace.single]
        · simp [EuclideanSpace.single]; norm_num
    have herr_sq : ‖dgdaErr gx gy α₀ τ₀ 0 2‖ ^ 2 = 5 := by
      rw [herr, norm_mkJoint_sq, euclid2_norm_sq, euclid2_norm_sq]
      simp [EuclideanSpace.single]; norm_num
    have hlt_sq : (2 * α₀ * (102 / 100) * 10152 * ((1 : ℕ) : ℝ)) ^ 2 <
        ‖dgdaErr gx gy α₀ τ₀ 0 2‖ ^ 2 := by rw [herr_sq]; dsimp only [α₀]; norm_num
    nlinarith [norm_nonneg (dgdaErr gx gy α₀ τ₀ 0 2)]

/-- Concrete non-degenerate two-dimensional smooth convex-concave min-max problem on `ℝ² × ℝ²`
with unique saddle point `(0, 0)` jointly satisfying all hypotheses and the ergodic restricted
duality-gap bound of `dgda_theorem2`. -/
theorem dgda_theorem2_intended_domain_witness :
    ∃ (f : Euclid 2 → Euclid 2 → ℝ) (gx gy : Euclid 2 → Euclid 2 → Euclid 2)
      (G L α : ℝ) (τ : ℕ → ℕ) (τ_max T : ℕ) (z₁ : JointEuclid 2 2)
      (xStar yStar : Euclid 2),
      let zStar := mkJoint xStar yStar
      let B := max (‖z₁ - zStar‖ ^ 2) G
      let H_set : Set (JointEuclid 2 2) := {z | ‖z - zStar‖ ^ 2 ≤ 10 * B}
      let xBar := (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, jointX (dgdaSeq gx gy α τ z₁ (k : ℤ))
      let yBar := (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, jointY (dgdaSeq gx gy α τ z₁ (k : ℤ))
      HasPartialGrads f gx gy ∧
        IsConvexConcave f ∧
        SatisfiesAssumption1 gx gy G ∧
        SatisfiesAssumption2 gx gy L ∧
        IsBoundedDelaySeq τ τ_max ∧
        _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar ∧
        (∀ x' y', _root_.IsSaddlePointOn Set.univ Set.univ f x' y' → x' = xStar ∧ y' = yStar) ∧
        (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
          f x y = (1 / 2) * ‖x‖ ^ 2 - (1 / 2) * ‖y‖ ^ 2 + ⟪x, y⟫_ℝ) ∧
        1 ≤ T ∧
        z₁ ≠ mkJoint xStar yStar ∧
        α = 1 / (2 * Real.sqrt (L * G * (τ_max : ℝ) * (T : ℝ))) ∧
        sSup ((fun y ↦ f xBar y) '' {y | mkJoint xBar y ∈ H_set}) -
          sInf ((fun x ↦ f x yBar) '' {x | mkJoint x yBar ∈ H_set}) ≤
            44 * B * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) := by
  let f : Euclid 2 → Euclid 2 → ℝ := fun x y ↦
    h1Fn (x 0) + h1Fn (x 1) - h1Fn (y 0) - h1Fn (y 1) +
      uFn (x 0) * uFn (y 0) + uFn (x 1) * uFn (y 1)
  let gx : Euclid 2 → Euclid 2 → Euclid 2 := fun x y ↦
    EuclideanSpace.single 0 (h1Deriv (x 0) + uDeriv (x 0) * uFn (y 0)) +
      EuclideanSpace.single 1 (h1Deriv (x 1) + uDeriv (x 1) * uFn (y 1))
  let gy : Euclid 2 → Euclid 2 → Euclid 2 := fun x y ↦
    EuclideanSpace.single 0 (-h1Deriv (y 0) + uFn (x 0) * uDeriv (y 0)) +
      EuclideanSpace.single 1 (-h1Deriv (y 1) + uFn (x 1) * uDeriv (y 1))
  let z₁ : JointEuclid 2 2 := mkJoint (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hgrad : HasPartialGrads f gx gy := by
    rw [hasPartialGrads_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [show (fun x' : Euclid 2 ↦ f x' y) = fun x' ↦
          (h1Fn (x' 0) + (0 * x' 0 + uFn (y 0) * uFn (x' 0))) +
            (h1Fn (x' 1) + (0 * x' 1 + uFn (y 1) * uFn (x' 1))) + (-h1Fn (y 0) - h1Fn (y 1)) by
          ext x'; dsimp only [f]; ring]
      refine (hasFDerivAt_euclid2_sep (hasDerivAt_h1_aff_u 0 (uFn (y 0)))
        (hasDerivAt_h1_aff_u 0 (uFn (y 1))) _ x).congr_fderiv ?_
      ext w; simp [gx, innerSL_apply_apply, EuclideanSpace.inner_single_left]; ring
    · rw [show (fun y' : Euclid 2 ↦ f x y') = fun y' ↦
          -((h1Fn (y' 0) + (0 * y' 0 + (-uFn (x 0)) * uFn (y' 0))) +
            (h1Fn (y' 1) + (0 * y' 1 + (-uFn (x 1)) * uFn (y' 1)))) +
            (h1Fn (x 0) + h1Fn (x 1)) by ext y'; dsimp only [f]; ring]
      refine (hasFDerivAt_euclid2_neg_sep (hasDerivAt_h1_aff_u 0 (-uFn (x 0)))
        (hasDerivAt_h1_aff_u 0 (-uFn (x 1))) (h1Fn (x 0) + h1Fn (x 1)) y).congr_fderiv ?_
      ext w; simp [gy, innerSL_apply_apply, EuclideanSpace.inner_single_left]; ring
  have hcc : IsConvexConcave f := by
    rw [isConvexConcave_iff]
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [show (fun x' : Euclid 2 ↦ f x' y) = fun x' ↦
          (h1Fn (x' 0) + uFn (y 0) * uFn (x' 0)) + (h1Fn (x' 1) + uFn (y 1) * uFn (x' 1)) +
            (-h1Fn (y 0) - h1Fn (y 1)) by ext x'; dsimp only [f]; ring]
      exact convexOn_euclid2_sep
        (convexOn_h1_comb (uFn_abs_le (y 0))) (convexOn_h1_comb (uFn_abs_le (y 1))) _
    · rw [show (fun y' : Euclid 2 ↦ f x y') = fun y' ↦
          -((h1Fn (y' 0) + (-uFn (x 0)) * uFn (y' 0)) +
            (h1Fn (y' 1) + (-uFn (x 1)) * uFn (y' 1))) + (h1Fn (x 0) + h1Fn (x 1)) by
          ext y'; dsimp only [f]; ring]
      exact concaveOn_euclid2_neg_sep
        (convexOn_h1_comb (c := -uFn (x 0)) (by rw [abs_neg]; exact uFn_abs_le (x 0)))
        (convexOn_h1_comb (c := -uFn (x 1)) (by rw [abs_neg]; exact uFn_abs_le (x 1))) _
  have hG : SatisfiesAssumption1 gx gy 150 := by
    rw [satisfiesAssumption1_iff]
    refine ⟨by norm_num, fun x y ↦ ⟨?_, ?_⟩⟩
    · refine euclid2_single_norm_le 103 103 (by norm_num) ?_ ?_ (by norm_num)
      · simpa only [one_mul] using h1_u_term_abs_le (s := 1) (by norm_num) (uFn_abs_le (y 0))
      · simpa only [one_mul] using h1_u_term_abs_le (s := 1) (by norm_num) (uFn_abs_le (y 1))
    · refine euclid2_single_norm_le 103 103 (by norm_num) ?_ ?_ (by norm_num)
      · rw [show -h1Deriv (y 0) + uFn (x 0) * uDeriv (y 0) =
          -(h1Deriv (y 0) + (-1) * uDeriv (y 0) * uFn (x 0)) by ring, abs_neg]
        exact h1_u_term_abs_le (s := -1) (by norm_num) (uFn_abs_le (x 0))
      · rw [show -h1Deriv (y 1) + uFn (x 1) * uDeriv (y 1) =
          -(h1Deriv (y 1) + (-1) * uDeriv (y 1) * uFn (x 1)) by ring, abs_neg]
        exact h1_u_term_abs_le (s := -1) (by norm_num) (uFn_abs_le (x 1))
  have hL : SatisfiesAssumption2 gx gy (102 / 100) := by
    rw [satisfiesAssumption2_iff]
    refine ⟨by norm_num, fun x₁ x₂ y₁ y₂ ↦ ⟨?_, ?_⟩⟩
    · refine euclid2_single_sub_norm_le ((y₁ - y₂) 0) ((y₁ - y₂) 1) (by norm_num)
        (euclid2_norm_sq (y₁ - y₂)).symm
        (by rw [PiLp.sub_apply, PiLp.sub_apply]; exact h1_u_add_lip _ _ _ _)
        (by rw [PiLp.sub_apply, PiLp.sub_apply]; exact h1_u_add_lip _ _ _ _)
    · have hsym := euclid2_single_sub_norm_le ((x₁ - x₂) 0) ((x₁ - x₂) 1) (L := 102 / 100)
        (x := y₁ - y₂) (y := x₁ - x₂)
        (a₁ := -h1Deriv (y₁ 0) + uFn (x₁ 0) * uDeriv (y₁ 0))
        (a₂ := -h1Deriv (y₂ 0) + uFn (x₂ 0) * uDeriv (y₂ 0))
        (b₁ := -h1Deriv (y₁ 1) + uFn (x₁ 1) * uDeriv (y₁ 1))
        (b₂ := -h1Deriv (y₂ 1) + uFn (x₂ 1) * uDeriv (y₂ 1))
        (by norm_num) (euclid2_norm_sq (x₁ - x₂)).symm
        (by rw [show (-h1Deriv (y₁ 0) + uFn (x₁ 0) * uDeriv (y₁ 0)) -
              (-h1Deriv (y₂ 0) + uFn (x₂ 0) * uDeriv (y₂ 0)) =
              -((h1Deriv (y₁ 0) - uDeriv (y₁ 0) * uFn (x₁ 0)) -
                (h1Deriv (y₂ 0) - uDeriv (y₂ 0) * uFn (x₂ 0))) by ring,
            abs_neg, PiLp.sub_apply, PiLp.sub_apply]; exact h1_u_minus_lip _ _ _ _)
        (by rw [show (-h1Deriv (y₁ 1) + uFn (x₁ 1) * uDeriv (y₁ 1)) -
              (-h1Deriv (y₂ 1) + uFn (x₂ 1) * uDeriv (y₂ 1)) =
              -((h1Deriv (y₁ 1) - uDeriv (y₁ 1) * uFn (x₁ 1)) -
                (h1Deriv (y₂ 1) - uDeriv (y₂ 1) * uFn (x₂ 1))) by ring,
            abs_neg, PiLp.sub_apply, PiLp.sub_apply]; exact h1_u_minus_lip _ _ _ _)
      linarith
  have hτ : IsBoundedDelaySeq (fun _ ↦ 1) 1 := ⟨le_rfl, fun _ _ ↦ le_rfl⟩
  have hsp : _root_.IsSaddlePointOn Set.univ Set.univ f 0 0 := by
    intro x _ y _
    have hh1_nn : ∀ t : ℝ, 0 ≤ h1Fn t := fun t ↦ le_trans (by positivity) (h1Fn_ge_min_sq t)
    rw [show f x 0 = h1Fn (x 0) + h1Fn (x 1) by dsimp only [f]; simp [h1Fn_zero, uFn_zero],
      show f 0 y = -(h1Fn (y 0) + h1Fn (y 1)) by dsimp only [f]; simp [h1Fn_zero, uFn_zero]; ring]
    linarith [hh1_nn (y 0), hh1_nn (y 1), hh1_nn (x 0), hh1_nn (x 1)]
  refine ⟨f, gx, gy, 150, 102 / 100,
    1 / (2 * Real.sqrt ((102 / 100) * 150 * (1 : ℕ) * (1 : ℕ))), fun _ ↦ 1, 1, 1, z₁, 0, 0,
    hgrad, hcc, hG, hL, hτ, hsp, ?_, ?_, le_rfl, ?_, rfl,
    dgda_theorem2 hgrad hcc hG hL hτ hsp le_rfl rfl⟩
  · intro x' y' hsp'
    have h1 := hsp' x' (Set.mem_univ _) 0 (Set.mem_univ _)
    have h2 := hsp' 0 (Set.mem_univ _) y' (Set.mem_univ _)
    rw [show f x' 0 = h1Fn (x' 0) + h1Fn (x' 1) by dsimp only [f]; simp [h1Fn_zero, uFn_zero]] at h1
    rw [show f 0 y' = -(h1Fn (y' 0) + h1Fn (y' 1)) by
      dsimp only [f]; simp [h1Fn_zero, uFn_zero]; ring] at h2
    have hh1_nn : ∀ t : ℝ, 0 ≤ h1Fn t := fun t ↦ le_trans (by positivity) (h1Fn_ge_min_sq t)
    have hnn : 0 ≤ h1Fn (x' 0) ∧ 0 ≤ h1Fn (x' 1) ∧ 0 ≤ h1Fn (y' 0) ∧ 0 ≤ h1Fn (y' 1) :=
      ⟨hh1_nn _, hh1_nn _, hh1_nn _, hh1_nn _⟩
    have hzero : ∀ t : ℝ, h1Fn t = 0 → t = 0 := fun t ht ↦ by
      by_contra hne
      linarith [h1Fn_ge_min_sq t,
        sq_pos_of_pos (lt_min (abs_pos.mpr hne) (by norm_num : (0 : ℝ) < 1))]
    have hx'0 : x' 0 = 0 := hzero _ (by linarith); have hx'1 : x' 1 = 0 := hzero _ (by linarith)
    have hy'0 : y' 0 = 0 := hzero _ (by linarith); have hy'1 : y' 1 = 0 := hzero _ (by linarith)
    exact ⟨by ext i; fin_cases i <;> simp [hx'0, hx'1], by ext i; fin_cases i <;> simp [hy'0, hy'1]⟩
  · intro x y hx hy
    have hcoord : ∀ v : Euclid 2, ‖v‖ ≤ 1 → |v 0| ≤ 1 ∧ |v 1| ≤ 1 := fun v hv ↦ by
      have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := by
        rw [← euclid2_norm_sq v]; nlinarith [norm_nonneg v]
      exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (v 1)]) (by norm_num)),
        abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (v 0)]) (by norm_num))⟩
    have hx' := hcoord x hx; have hy' := hcoord y hy
    dsimp only [f]
    rw [h1Fn_eq_of_abs_le_one hx'.1, h1Fn_eq_of_abs_le_one hx'.2,
      h1Fn_eq_of_abs_le_one hy'.1, h1Fn_eq_of_abs_le_one hy'.2,
      uFn_eq_of_abs_le_one hx'.1, uFn_eq_of_abs_le_one hx'.2,
      uFn_eq_of_abs_le_one hy'.1, uFn_eq_of_abs_le_one hy'.2,
      euclid2_norm_sq x, euclid2_norm_sq y, euclid2_inner x y]; ring
  · intro h_eq
    have h0 : jointX z₁ 0 = jointX (mkJoint (0 : Euclid 2) (0 : Euclid 2)) 0 := by rw [h_eq]
    dsimp only [z₁] at h0; simp [EuclideanSpace.single] at h0

end Papers.arxiv_2307_06886
