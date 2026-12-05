module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Yannick
   Sire, "Nonlocal degenerate Isaacs operators: H&ouml;lder regularity", arXiv:2310.11111,
   https://arxiv.org/abs/2310.11111, DOI: https://doi.org/10.4310/mrl.260112002107. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Critical Fractional Threshold Integral for Nonlocal Isaacs Operators

Establishes the logarithmic threshold function `hFunc c s`, its integrability, continuity, and
differential inequality on `[1/2, 1]`, closed-form evaluations at `s = 1` and `s = 1/2`, strict
monotonicity of `s ↦ s * hFunc c s` for `c ∈ (1, 2]`, and the unique threshold root
`thresholdS0 ∈ (1/2, 1)`.

## Main declarations

* `hFunc`, `hFunc_def`, `integrableOn_hFunc_first`, `integrableOn_hFunc_second`,
  `continuousOn_hFunc`, `hasDerivAt_hFunc`, `strictAntiOn_mul_hFunc`, `hFunc_one_eq`,
  `hFunc_half_eq`, `hFunc_one_neg`, `hFunc_half_pos`, `existsUnique_root_hFunc`, `thresholdS0`,
  `thresholdS0_mem_Ioo`, `hFunc_two_thresholdS0`, `hFunc_two_pos`, `hFunc_two_neg`.

## Source correspondence

* `main.tex`: Section 2.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_11111

/-! ### Elementary Inequalities, Integrability & Improper FTC Helpers -/

private lemma log_le_rpow_div {x p : ℝ} (hx : 0 < x) (hp : 0 < p) : Real.log x ≤ x ^ p / p := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  rw [Real.log_rpow hx] at h; rw [le_div_iff₀ hp]; linarith

private lemma abs_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.log (1 - t)| ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith)), neg_le]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have h2 : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]; nlinarith
  linarith

private lemma integrableOn_Ioo_rpow {a p : ℝ} (ha : 0 < a) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioo 0 a) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integrableOn_Ioo_abs_log_one_sub {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ |Real.log (|1 - t|)|) (Ioo a b) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t)) volume a b := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1 - a) (b := 1 - b)).comp_sub_left 1
  have h2 : IntegrableOn (fun t : ℝ ↦ ‖Real.log (1 - t)‖) (Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1).norm
  exact h2.congr_fun (fun t _ ↦ by dsimp only; rw [Real.norm_eq_abs, Real.log_abs])
    measurableSet_Ioo

private lemma integrableOn_Ioo_split {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b) (hbc : b < c)
    (h1 : IntegrableOn f (Ioo a b)) (h2 : IntegrableOn f (Ioo b c)) : IntegrableOn f (Ioo a c) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at h1 h2 ⊢
  exact (Ioc_union_Ioc_eq_Ioc hab.le hbc.le) ▸ h1.union h2

private lemma setIntegral_Ioo_split {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b) (hbc : b < c)
    (h1 : IntegrableOn f (Ioo a b)) (h2 : IntegrableOn f (Ioo b c)) :
    ∫ t in Ioo a c, f t = (∫ t in Ioo a b, f t) + ∫ t in Ioo b c, f t := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at h1 h2
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hab.le hbc.le]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2

private lemma integrableOn_Ioi_split {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (h1 : IntegrableOn f (Ioo a b)) (h2 : IntegrableOn f (Ioi b)) : IntegrableOn f (Ioi a) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at h1
  exact (Ioc_union_Ioi_eq_Ioi hab.le) ▸ h1.union h2

private lemma setIntegral_Ioi_split {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (h1 : IntegrableOn f (Ioo a b)) (h2 : IntegrableOn f (Ioi b)) :
    ∫ t in Ioi a, f t = (∫ t in Ioo a b, f t) + ∫ t in Ioi b, f t := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at h1
  rw [← integral_Ioc_eq_integral_Ioo (x := a) (y := b), ← Ioc_union_Ioi_eq_Ioi hab.le]
  exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2

private lemma integrableOn_Ioi_log_pow_mul_rpow {c p : ℝ} (hc : 1 < c) (hp : p < -1) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.log (1 + t) ^ k * t ^ p) (Ioi c) := by
  set q : ℝ := (-1 - p) / (2 * (k + 1 : ℝ)) with hq_def
  have hq : 0 < q := by rw [hq_def]; positivity
  have hpq : p + k * q < -1 := by
    have hk : (k : ℝ) / (k + 1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hm : (k : ℝ) * q = ((k : ℝ) / (k + 1 : ℝ)) * ((-1 - p) / 2) := by rw [hq_def]; field_simp
    nlinarith
  have hdom := (integrableOn_Ioi_rpow_of_lt hpq (zero_lt_one.trans hc)).const_mul ((2 ^ q / q) ^ k)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans (hc.trans ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) k)
    (Real.rpow_nonneg ht0.le _))]
  have hlog : Real.log (1 + t) ≤ (2 ^ q / q) * t ^ q := by
    have h1 := (log_le_rpow_div (by linarith : 0 < 1 + t) hq).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith)
        (by linarith [hc.trans ht] : 1 + t ≤ 2 * t) hq.le) hq.le)
    rw [Real.mul_rpow (by norm_num) ht0.le] at h1
    linarith [show 2 ^ q * t ^ q / q = 2 ^ q / q * t ^ q by ring]
  calc Real.log (1 + t) ^ k * t ^ p ≤ ((2 ^ q / q) * t ^ q) ^ k * t ^ p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog k)
          (Real.rpow_nonneg ht0.le _)
    _ = (2 ^ q / q) ^ k * t ^ (p + k * q) := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ q), ← Real.rpow_mul ht0.le, mul_comm q,
          Real.rpow_add ht0]; ring

private lemma integrableOn_Ioi_one_add_sq_rpow_mul_log_div {r p : ℝ} (hr : 0 ≤ r)
    (h2r : 2 * r + 1 < p) (hp3 : p < 3) :
    IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ r * Real.log (1 + u ^ 2) / u ^ p) (Ioi 0) := by
  refine integrableOn_Ioi_split zero_lt_one ?_ ?_
  · refine ((integrableOn_Ioo_rpow zero_lt_one (p := 2 - p) (by linarith)).const_mul
      ((2 : ℝ) ^ r)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.log_nonneg (by nlinarith))) (Real.rpow_nonneg hu.1.le _))]
    have h1 := Real.rpow_le_rpow (by positivity) (by nlinarith [hu.1, hu.2] : 1 + u ^ 2 ≤ 2) hr
    have h2 : Real.log (1 + u ^ 2) ≤ u ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2)]
    calc (1 + u ^ 2) ^ r * Real.log (1 + u ^ 2) / u ^ p ≤ 2 ^ r * u ^ 2 / u ^ p :=
          div_le_div_of_nonneg_right (mul_le_mul h1 h2 (Real.log_nonneg (by nlinarith))
            (by positivity)) (Real.rpow_nonneg hu.1.le _)
      _ = 2 ^ r * u ^ (2 - p) := by rw [Real.rpow_sub hu.1, Real.rpow_two]; ring
  · set q : ℝ := (p - 2 * r - 1) / 4 with hq_def
    have hq : 0 < q := by rw [hq_def]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt (a := 2 * r + 2 * q - p) (by rw [hq_def]; linarith)
      zero_lt_one).const_mul (2 ^ (r + q) / q)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.log_nonneg (by nlinarith))) (Real.rpow_nonneg hu0.le _))]
    have hpow : ∀ t : ℝ, 0 ≤ t → (1 + u ^ 2) ^ t ≤ 2 ^ t * u ^ (2 * t) := fun t ht ↦ calc
      (1 + u ^ 2) ^ t ≤ (2 * u ^ 2) ^ t :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [hu.out]) ht
      _ = 2 ^ t * u ^ (2 * t) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg u), ← Real.rpow_natCast,
            ← Real.rpow_mul hu0.le]; norm_num
    have hlog := (log_le_rpow_div (by positivity : 0 < 1 + u ^ 2) hq).trans
      (div_le_div_of_nonneg_right (hpow q hq.le) hq.le)
    calc (1 + u ^ 2) ^ r * Real.log (1 + u ^ 2) / u ^ p
        ≤ (2 ^ r * u ^ (2 * r)) * (2 ^ q * u ^ (2 * q) / q) / u ^ p :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hpow r hr) hlog (Real.log_nonneg (by nlinarith)) (by positivity))
            (Real.rpow_nonneg hu0.le _)
      _ = (2 ^ (r + q) / q) * u ^ (2 * r + 2 * q - p) := by
          rw [Real.rpow_add two_pos, Real.rpow_sub hu0, Real.rpow_add hu0]; ring

private lemma integral_Ioo_of_hasDerivAt_of_tendsto {a b fa fb : ℝ} {f f' : ℝ → ℝ} (hab : a < b)
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hint : IntegrableOn f' (Ioo a b))
    (ha : Tendsto f (𝓝[>] a) (𝓝 fa)) (hb : Tendsto f (𝓝[<] b) (𝓝 fb)) :
    ∫ x in Ioo a b, f' x = fb - fa := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hint) ha hb

private lemma integral_Ioo_split_at {a b c fa fb fc : ℝ} {f f' : ℝ → ℝ}
    (hab : a < b) (hbc : b < c) (hderiv : ∀ x ∈ Ioo a c, x ≠ b → HasDerivAt f (f' x) x)
    (hint : IntegrableOn f' (Ioo a c)) (ha : Tendsto f (𝓝[>] a) (𝓝 fa))
    (hb : Tendsto f (𝓝[≠] b) (𝓝 fb)) (hc : Tendsto f (𝓝[<] c) (𝓝 fc)) :
    ∫ x in Ioo a c, f' x = fc - fa := by
  have h1 := integral_Ioo_of_hasDerivAt_of_tendsto hab
    (fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans hbc⟩ hx.2.ne)
    (hint.mono_set (Ioo_subset_Ioo_right hbc.le)) ha
    (hb.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx))
  have h2 := integral_Ioo_of_hasDerivAt_of_tendsto hbc
    (fun x hx ↦ hderiv x ⟨hab.trans hx.1, hx.2⟩ hx.1.ne')
    (hint.mono_set (Ioo_subset_Ioo_left hab.le))
    (hb.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)) hc
  rw [setIntegral_Ioo_split hab hbc (hint.mono_set (Ioo_subset_Ioo_right hbc.le))
    (hint.mono_set (Ioo_subset_Ioo_left hab.le)), h1, h2]; ring

private lemma integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT {a fa fb : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (hint : IntegrableOn f' (Ioi a))
    (ha : Tendsto f (𝓝[>] a) (𝓝 fa)) (hb : Tendsto f atTop (𝓝 fb)) :
    ∫ x in Ioi a, f' x = fb - fa := by
  have hab : a < a + 1 := lt_add_one a
  have h1 : IntegrableOn f' (Ioo a (a + 1)) := hint.mono_set Ioo_subset_Ioi_self
  have h2 : IntegrableOn f' (Ioi (a + 1)) := hint.mono_set (Ioi_subset_Ioi hab.le)
  rw [setIntegral_Ioi_split hab h1 h2,
    integral_Ioo_of_hasDerivAt_of_tendsto hab (fun x hx ↦ hderiv x hx.1) h1 ha
      ((hderiv (a + 1) hab).continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx ↦ hderiv x (lt_of_lt_of_le hab hx)) h2 hb]
  ring

private lemma tendsto_log_mul_rpow_atTop {p : ℝ} (hp : p < 0) :
    Tendsto (fun t : ℝ ↦ Real.log t * t ^ p) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop (neg_pos.mpr hp)).tendsto_div_nhds_zero).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, div_inv_eq_mul]

private lemma tendsto_log_one_add_mul_rpow_atTop {p : ℝ} (hp : p < 0) :
    Tendsto (fun t : ℝ ↦ Real.log (1 + t) * t ^ p) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.log (2 * t) * t ^ p) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith))
      (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
      (Real.rpow_nonneg (by linarith) _)
  · have h1 : Tendsto (fun t : ℝ ↦ Real.log 2 * t ^ p + Real.log t * t ^ p) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr hp)).const_mul (Real.log 2)).add
        (tendsto_log_mul_rpow_atTop hp)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_mul two_ne_zero ht.ne', add_mul]

private lemma tendsto_sub_one_mul_log_abs_one_sub :
    Tendsto (fun x : ℝ ↦ (x - 1) * Real.log (|1 - x|)) (𝓝[≠] 1) (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ Real.log u * u) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero one_pos
  have habs : Tendsto (fun x : ℝ ↦ |1 - x|) (𝓝[≠] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc' : ContinuousAt (fun x : ℝ ↦ |1 - x|) 1 := by fun_prop
      simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 1)
      exact abs_pos.mpr (sub_ne_zero.mpr hx.symm)
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ |Real.log (|1 - x|) * (|1 - x|)|) ?_
    (by simpa using (h0.comp habs).abs)
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_sub_comm, mul_comm]

private lemma setIntegral_pos_of_pos_on_Ioi {a : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi a)) (hf_pos : ∀ x ∈ Ioi a, 0 < f x) : 0 < ∫ x in Ioi a, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hf_pos x hx).le) hf_int]
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono fun x hx ↦ ⟨(hf_pos x hx).ne', hx⟩)

private lemma setIntegral_pos_of_pos_on_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf_int : IntegrableOn f (Ioo a b)) (hf_pos : ∀ x ∈ Ioo a b, 0 < f x) :
    0 < ∫ x in Ioo a b, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hf_pos x hx).le) hf_int]
  refine lt_of_lt_of_le ?_ (measure_mono fun x hx ↦ ⟨(hf_pos x hx).ne', hx⟩)
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma integral_Ioo_comp_sq {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    ∫ τ in Ioo (0 : ℝ) (a ^ 2), g τ = ∫ u in Ioo (0 : ℝ) a, 2 * u * g (u ^ 2) := by
  have him : (fun u : ℝ ↦ u ^ 2) '' Ioo 0 a = Ioo 0 (a ^ 2) := by
    ext τ; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨u, ⟨hu0, hua⟩, h⟩ ↦ h ▸ ⟨sq_pos_of_pos hu0, by nlinarith⟩,
      fun ⟨h0, ha'⟩ ↦ ⟨Real.sqrt τ, ⟨Real.sqrt_pos.mpr h0, by
        have := Real.sqrt_lt_sqrt h0.le ha'; rwa [Real.sqrt_sq ha.le] at this⟩,
        Real.sq_sqrt h0.le⟩⟩
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt)
    (fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1])]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [smul_eq_mul, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one,
    abs_of_pos (mul_pos two_pos hu.1)]

private lemma integral_Ioi_comp_sq {a : ℝ} (ha : 0 ≤ a) (g : ℝ → ℝ) :
    ∫ τ in Ioi (a ^ 2), g τ = ∫ u in Ioi a, 2 * u * g (u ^ 2) := by
  have him : (fun u : ℝ ↦ u ^ 2) '' Ioi a = Ioi (a ^ 2) := by
    ext τ; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hua, h⟩ ↦ h ▸ by nlinarith, fun ha' ↦ ⟨Real.sqrt τ, by
      have := Real.sqrt_lt_sqrt (sq_nonneg a) ha'; rwa [Real.sqrt_sq ha] at this,
      Real.sq_sqrt ((sq_nonneg a).trans ha'.le)⟩⟩
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt)
    (fun x hx y hy hxy ↦ by nlinarith [ha.trans hx.out.le, ha.trans hy.out.le])]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [smul_eq_mul, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one,
    abs_of_pos (mul_pos two_pos (lt_of_le_of_lt ha hu))]

/-! ### Pillar 1: The Logarithmic Threshold Function `hFunc` -/

/-- The logarithmic kernel integral
`h_c(s) = ∫_{0}^{c} log |1 - τ²| / τ^{1 + s} dτ + ∫_{c}^{∞} log (1 + τ) / τ^{1 + s} dτ`
determining the critical fractional order `s₀(c) ∈ (1/2, 1)`. -/
noncomputable def hFunc (c s : ℝ) : ℝ :=
  (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + s)) +
    ∫ τ in Ioi c, Real.log (1 + τ) / τ ^ (1 + s)

/-- Definitional unfolding lemma for `hFunc`. -/
theorem hFunc_def (c s : ℝ) :
    hFunc c s =
      (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + s)) +
        ∫ τ in Ioi c, Real.log (1 + τ) / τ ^ (1 + s) := by
  rfl

private lemma integrableOn_log_abs_one_sub_sq_div_sq {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun τ : ℝ ↦ |Real.log (|1 - τ ^ 2|)| / τ ^ 2) (Ioo 0 c) := by
  refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) ?_ ?_
  · refine (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)),
      abs_of_pos (by nlinarith [hτ.1, hτ.2] : 0 < 1 - τ ^ 2), div_le_iff₀ (sq_pos_of_pos hτ.1)]
    exact abs_log_one_sub_le (sq_nonneg τ) (by nlinarith [hτ.1, hτ.2])
  · have hdom := ((integrableOn_Ioo_abs_log_one_sub (a := 1 / 2) (b := c) (by linarith)).add
      (integrableOn_const (C := Real.log (1 + c)) (hs := measure_Ioo_lt_top.ne))).const_mul 4
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    have hae : ∀ᵐ τ ∂volume.restrict (Ioo (1 / 2 : ℝ) c), τ ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with τ hτ hne
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)),
      show |1 - τ ^ 2| = |1 - τ| * (1 + τ) by
        rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring, abs_mul,
          abs_of_pos (by linarith [hτ.1] : 0 < 1 + τ)],
      Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm)) (by linarith [hτ.1])]
    have habs : |Real.log (|1 - τ|) + Real.log (1 + τ)| ≤
        |Real.log (|1 - τ|)| + Real.log (1 + c) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith [hτ.1]))]
        exact Real.log_le_log (by linarith [hτ.1]) (by linarith [hτ.2])))
    calc |Real.log (|1 - τ|) + Real.log (1 + τ)| / τ ^ 2
        ≤ (|Real.log (|1 - τ|)| + Real.log (1 + c)) / (1 / 4) :=
          div_le_div₀ (add_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith)))
            habs (by norm_num) (by nlinarith [hτ.1])
      _ = 4 * (|Real.log (|1 - τ|)| + Real.log (1 + c)) := by ring

private lemma integrableOn_log_abs_one_sub_sq_mul_log_div_sq {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun τ : ℝ ↦ |Real.log (|1 - τ ^ 2|) * Real.log τ| / τ ^ 2) (Ioo 0 c) := by
  refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) ?_ ?_
  · have hlog0 : IntegrableOn (fun τ : ℝ ↦ 2 * ‖Real.log τ‖) (Ioo (0 : ℝ) (1 / 2)) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
        (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1 / 2))).norm.const_mul 2
    have hlog : IntegrableOn (fun τ : ℝ ↦ 2 * |Real.log τ|) (Ioo (0 : ℝ) (1 / 2)) :=
      hlog0.congr_fun (fun τ _ ↦ by dsimp only; rw [Real.norm_eq_abs]) measurableSet_Ioo
    refine hlog.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)), abs_mul,
      abs_of_pos (by nlinarith [hτ.1, hτ.2] : 0 < 1 - τ ^ 2), div_le_iff₀ (sq_pos_of_pos hτ.1)]
    nlinarith [abs_log_one_sub_le (sq_nonneg τ) (by nlinarith [hτ.1, hτ.2]),
      abs_nonneg (Real.log τ)]
  · let M : ℝ := max (Real.log 2) (Real.log c)
    refine (((integrableOn_log_abs_one_sub_sq_div_sq hc).mono_set
      (Ioo_subset_Ioo (by norm_num) le_rfl)).const_mul M).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)), abs_mul]
    have hlogτ : |Real.log τ| ≤ M := abs_le.mpr ⟨by
      have := Real.log_le_log (by norm_num) (by linarith [hτ.1] : (2 : ℝ)⁻¹ ≤ τ)
      rw [Real.log_inv] at this; linarith [le_max_left (Real.log 2) (Real.log c)],
      (Real.log_le_log (by linarith [hτ.1]) hτ.2.le).trans (le_max_right _ _)⟩
    calc |Real.log (|1 - τ ^ 2|)| * |Real.log τ| / τ ^ 2
        ≤ |Real.log (|1 - τ ^ 2|)| * M / τ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogτ (abs_nonneg _)) (sq_nonneg _)
      _ = M * (|Real.log (|1 - τ ^ 2|)| / τ ^ 2) := by ring

private lemma hFunc_first_bound {c s τ : ℝ} (hc : 1 < c) (hs : s ∈ Icc (1 / 2 : ℝ) 1)
    (hτ : τ ∈ Ioo 0 c) :
    ‖Real.log (|1 - τ ^ 2|) / τ ^ (1 + s)‖ ≤
      max (c ^ 2) 1 * (|Real.log (|1 - τ ^ 2|)| / τ ^ 2) := by
  have hinv : (τ ^ (1 + s))⁻¹ ≤ max (c ^ 2) 1 / τ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hτ.1), inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hτ.1 _)]
    rcases le_or_gt τ 1 with h1 | h1
    · have h2 : τ ^ 2 ≤ τ ^ (1 + s) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hτ.1 h1 (by linarith [hs.2] : 1 + s ≤ 2)
      nlinarith [le_max_right (c ^ 2) 1, Real.rpow_nonneg hτ.1.le (1 + s)]
    · have h2 : (1 : ℝ) ≤ τ ^ (1 + s) := Real.one_le_rpow h1.le (by linarith [hs.1])
      have h3 : τ ^ 2 ≤ max (c ^ 2) 1 := (by nlinarith [hτ.2, h1] : τ ^ 2 ≤ c ^ 2).trans
        (le_max_left _ _)
      nlinarith [Real.rpow_nonneg hτ.1.le (1 + s)]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _), div_eq_mul_inv]
  have := mul_le_mul_of_nonneg_left hinv (abs_nonneg (Real.log (|1 - τ ^ 2|)))
  linarith [show |Real.log (|1 - τ ^ 2|)| * (max (c ^ 2) 1 / τ ^ 2) =
    max (c ^ 2) 1 * (|Real.log (|1 - τ ^ 2|)| / τ ^ 2) by ring]

private lemma hFunc_second_bound {c s τ : ℝ} (hc : 1 < c) (hs : s ∈ Icc (1 / 2 : ℝ) 1)
    (hτ : τ ∈ Ioi c) :
    ‖Real.log (1 + τ) / τ ^ (1 + s)‖ ≤ Real.log (1 + τ) * τ ^ (-(3 / 2 : ℝ)) := by
  have hτ1 : 1 < τ := hc.trans hτ
  have hτ0 : 0 < τ := zero_lt_one.trans hτ1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith))
    (Real.rpow_nonneg hτ0.le _)), div_eq_mul_inv, ← Real.rpow_neg hτ0.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hτ1.le (by linarith [hs.1])) (Real.log_nonneg (by linarith))

/-- Integrability of the first term in `hFunc c s` on `(0, c)` for `c > 1` and `s ∈ [1/2, 1]`. -/
theorem integrableOn_hFunc_first {c s : ℝ} (hc : 1 < c) (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ ↦ Real.log |1 - τ ^ 2| / τ ^ (1 + s)) (Ioo 0 c) :=
  ((integrableOn_log_abs_one_sub_sq_div_sq hc).const_mul (max (c ^ 2) 1)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hτ ↦ hFunc_first_bound hc hs hτ)

/-- Integrability of the second term in `hFunc c s` on `(c, ∞)` for `c > 1` and `s ∈ [1/2, 1]`. -/
theorem integrableOn_hFunc_second {c s : ℝ} (hc : 1 < c) (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ ↦ Real.log (1 + τ) / τ ^ (1 + s)) (Ioi c) := by
  have hdom : IntegrableOn (fun τ : ℝ ↦ Real.log (1 + τ) * τ ^ (-(3 / 2 : ℝ))) (Ioi c) := by
    simpa only [pow_one] using integrableOn_Ioi_log_pow_mul_rpow hc (p := -(3 / 2 : ℝ))
      (by norm_num) 1
  exact hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hτ ↦ hFunc_second_bound hc hs hτ)

/-- Continuity of `hFunc c` on `[1/2, 1]` for every `c > 1`. -/
theorem continuousOn_hFunc {c : ℝ} (hc : 1 < c) :
    ContinuousOn (hFunc c) (Icc (1 / 2 : ℝ) 1) := by
  have h1 : ContinuousOn (fun s ↦ ∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + s))
      (Icc (1 / 2 : ℝ) 1) :=
    continuousOn_of_dominated
      (bound := fun τ ↦ max (c ^ 2) 1 * (|Real.log (|1 - τ ^ 2|)| / τ ^ 2))
      (fun s hs ↦ (integrableOn_hFunc_first hc hs).aestronglyMeasurable)
      (fun s hs ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun _ hτ ↦ hFunc_first_bound hc hs hτ)
      ((integrableOn_log_abs_one_sub_sq_div_sq hc).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
        continuousOn_const.div (continuousOn_const.rpow (continuousOn_const.add continuousOn_id)
          fun _ _ ↦ Or.inl hτ.1.ne') fun _ _ ↦ (Real.rpow_pos_of_pos hτ.1 _).ne')
  have h2 : ContinuousOn (fun s ↦ ∫ τ in Ioi c, Real.log (1 + τ) / τ ^ (1 + s))
      (Icc (1 / 2 : ℝ) 1) := by
    have hdom : IntegrableOn (fun τ : ℝ ↦ Real.log (1 + τ) * τ ^ (-(3 / 2 : ℝ))) (Ioi c) := by
      simpa only [pow_one] using integrableOn_Ioi_log_pow_mul_rpow hc (p := -(3 / 2 : ℝ))
        (by norm_num) 1
    exact continuousOn_of_dominated (bound := fun τ ↦ Real.log (1 + τ) * τ ^ (-(3 / 2 : ℝ)))
      (fun s hs ↦ (integrableOn_hFunc_second hc hs).aestronglyMeasurable)
      (fun s hs ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun _ hτ ↦
        hFunc_second_bound hc hs hτ)
      hdom (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
        continuousOn_const.div (continuousOn_const.rpow (continuousOn_const.add continuousOn_id)
          fun _ _ ↦ Or.inl (zero_lt_one.trans (hc.trans hτ)).ne')
          fun _ _ ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans (hc.trans hτ)) _).ne')
  exact h1.add h2

private lemma integrableOn_hFunc_ibp_first {c s : ℝ} (hc : 1 < c) (hs : s ∈ Ioo (1 / 2 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2)) (Ioo 0 c) := by
  refine integrableOn_Ioo_split zero_lt_one hc ?_ ?_
  · refine (integrableOn_Ioo_rpow zero_lt_one (p := -s) (by linarith [hs.2])).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hden : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
      abs_of_pos hden, abs_of_nonpos (Real.log_nonpos hτ.1.le hτ.2.le)]
    have hlog : -Real.log τ ≤ (1 - τ) / τ := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hτ.1)
      rw [Real.log_inv] at h; linarith [show τ⁻¹ - 1 = (1 - τ) / τ by field_simp [hτ.1.ne']]
    have hdiv : -Real.log τ / (1 - τ ^ 2) ≤ 1 / τ := by
      rw [div_le_div_iff₀ hden hτ.1]
      calc -Real.log τ * τ ≤ (1 - τ) / τ * τ := mul_le_mul_of_nonneg_right hlog hτ.1.le
        _ = 1 - τ := div_mul_cancel₀ _ hτ.1.ne'
        _ ≤ 1 * (1 - τ ^ 2) := by nlinarith [hτ.1, hτ.2]
    calc τ ^ (1 - s) * -Real.log τ / (1 - τ ^ 2) = τ ^ (1 - s) * (-Real.log τ / (1 - τ ^ 2)) := by
          ring
      _ ≤ τ ^ (1 - s) * (1 / τ) := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hτ.1.le _)
      _ = τ ^ (-s) := by rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hτ.1]; ring_nf
  · refine (integrableOn_const (C := c ^ (1 - s)) (hs := measure_Ioo_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτ0 : 0 < τ := zero_lt_one.trans hτ.1
    have hden : 0 < τ ^ 2 - 1 := by nlinarith [hτ.1]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ0 _),
      abs_of_nonneg (Real.log_nonneg hτ.1.le),
      show |1 - τ ^ 2| = τ ^ 2 - 1 by rw [abs_sub_comm, abs_of_pos hden]]
    have hdiv : Real.log τ / (τ ^ 2 - 1) ≤ 1 := by
      rw [div_le_one hden]; linarith [Real.log_le_sub_one_of_pos hτ0, hτ.1, sq_nonneg (τ - 1)]
    calc τ ^ (1 - s) * Real.log τ / (τ ^ 2 - 1) = τ ^ (1 - s) * (Real.log τ / (τ ^ 2 - 1)) := by
          ring
      _ ≤ τ ^ (1 - s) * 1 := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hτ0.le _)
      _ ≤ c ^ (1 - s) := by
          rw [mul_one]; exact Real.rpow_le_rpow hτ0.le hτ.2.le (by linarith [hs.2])

private lemma integrableOn_hFunc_ibp_second {c s : ℝ} (hc : 1 < c) (hs : s ∈ Ioo (1 / 2 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ ↦ Real.log τ / ((1 + τ) * τ ^ s)) (Ioi c) := by
  have hdom : IntegrableOn (fun τ : ℝ ↦ Real.log (1 + τ) * τ ^ (-(1 + s))) (Ioi c) := by
    simpa only [pow_one] using integrableOn_Ioi_log_pow_mul_rpow hc (p := -(1 + s))
      (by linarith [hs.1]) 1
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hτ1 : 1 < τ := hc.trans hτ
  have hτ0 : 0 < τ := zero_lt_one.trans hτ1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hτ1.le) (by positivity))]
  have h1 : τ ^ (1 + s) ≤ (1 + τ) * τ ^ s := by
    rw [Real.rpow_add hτ0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hτ0.le _)
  calc Real.log τ / ((1 + τ) * τ ^ s) ≤ Real.log (1 + τ) / τ ^ (1 + s) :=
        div_le_div₀ (Real.log_nonneg (by linarith)) (Real.log_le_log hτ0 (by linarith))
          (Real.rpow_pos_of_pos hτ0 _) h1
    _ = Real.log (1 + τ) * τ ^ (-(1 + s)) := by rw [div_eq_mul_inv, Real.rpow_neg hτ0.le]

private lemma hasDerivAt_hFunc_raw {c s : ℝ} (hc : 1 < c) (hs : s ∈ Ioo (1 / 2 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ ↦ -(Real.log |1 - τ ^ 2| * Real.log τ / τ ^ (1 + s))) (Ioo 0 c) ∧
    IntegrableOn (fun τ : ℝ ↦ -(Real.log (1 + τ) * Real.log τ / τ ^ (1 + s))) (Ioi c) ∧
    HasDerivAt (hFunc c)
      ((∫ τ in Ioo (0 : ℝ) c, -(Real.log |1 - τ ^ 2| * Real.log τ / τ ^ (1 + s))) +
        ∫ τ in Ioi c, -(Real.log (1 + τ) * Real.log τ / τ ^ (1 + s))) s := by
  have hmem : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
  have hd_rpow : ∀ {τ x : ℝ}, 0 < τ →
      HasDerivAt (fun u : ℝ ↦ (τ ^ (1 + u))⁻¹) (-(Real.log τ / τ ^ (1 + x))) x := by
    intro τ x hτ
    have hneg : HasDerivAt (fun u : ℝ ↦ -(1 + u)) (-1) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).fun_neg
    have heq : (fun u : ℝ ↦ (τ ^ (1 + u))⁻¹) = fun u : ℝ ↦ τ ^ (-(1 + u)) := by
      ext u; exact (Real.rpow_neg hτ.le (1 + u)).symm
    rw [heq]; convert hneg.const_rpow hτ using 1; rw [Real.rpow_neg hτ.le]; ring
  have hfirst := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) c))
    (F := fun u τ ↦ Real.log |1 - τ ^ 2| / τ ^ (1 + u))
    (F' := fun u τ ↦ -(Real.log |1 - τ ^ 2| * Real.log τ / τ ^ (1 + u)))
    (bound := fun τ ↦ max (c ^ 2) 1 * (|Real.log (|1 - τ ^ 2|) * Real.log τ| / τ ^ 2)) hmem
    (Eventually.mono hmem fun u hu ↦
      (integrableOn_hFunc_first hc ⟨hu.1.le, hu.2.le⟩).aestronglyMeasurable)
    (integrableOn_hFunc_first hc ⟨hs.1.le, hs.2.le⟩)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ u hu
      have hb := hFunc_first_bound hc ⟨hu.1.le, hu.2.le⟩ hτ
      simp only [Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)] at hb ⊢
      have := mul_le_mul_of_nonneg_right hb (abs_nonneg (Real.log τ))
      linarith [show |Real.log (|1 - τ ^ 2|)| / τ ^ (1 + u) * |Real.log τ| =
        |Real.log (|1 - τ ^ 2|)| * |Real.log τ| / τ ^ (1 + u) by ring,
        show max (c ^ 2) 1 * (|Real.log (|1 - τ ^ 2|)| / τ ^ 2) * |Real.log τ| =
        max (c ^ 2) 1 * (|Real.log (|1 - τ ^ 2|)| * |Real.log τ| / τ ^ 2) by ring])
    ((integrableOn_log_abs_one_sub_sq_mul_log_div_sq hc).const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ u _
      convert (hd_rpow hτ.1 (x := u)).const_mul (Real.log |1 - τ ^ 2|) using 1
      · ext v; ring
      · ring)
  have hsecond := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi c))
    (F := fun u τ ↦ Real.log (1 + τ) / τ ^ (1 + u))
    (F' := fun u τ ↦ -(Real.log (1 + τ) * Real.log τ / τ ^ (1 + u)))
    (bound := fun τ ↦ Real.log (1 + τ) ^ 2 * τ ^ (-(3 / 2 : ℝ))) hmem
    (Eventually.mono hmem fun u hu ↦
      (integrableOn_hFunc_second hc ⟨hu.1.le, hu.2.le⟩).aestronglyMeasurable)
    (integrableOn_hFunc_second hc ⟨hs.1.le, hs.2.le⟩)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ u hu
      have hτ1 : 1 < τ := hc.trans hτ
      have hτ0 : 0 < τ := zero_lt_one.trans hτ1
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg
        (mul_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg hτ1.le))
        (Real.rpow_nonneg hτ0.le _)), div_eq_mul_inv, ← Real.rpow_neg hτ0.le, sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.log_le_log hτ0 (by linarith))
        (Real.log_nonneg (by linarith)))
        (Real.rpow_le_rpow_of_exponent_le hτ1.le (by linarith [hu.1]))
        (Real.rpow_nonneg hτ0.le _)
        (mul_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))))
    (integrableOn_Ioi_log_pow_mul_rpow hc (p := -(3 / 2 : ℝ)) (by norm_num) 2)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ u _
      convert (hd_rpow (zero_lt_one.trans (hc.trans hτ)) (x := u)).const_mul
        (Real.log (1 + τ)) using 1
      · ext v; ring
      · ring)
  exact ⟨hfirst.1, hsecond.1, hfirst.2.add hsecond.2⟩

private lemma hasDerivAt_log_div_rpow {s τ : ℝ} (hs : s ≠ 0) (hτ : 0 < τ) :
    HasDerivAt (fun x : ℝ ↦ Real.log x / (s * x ^ s))
      (1 / (s * τ ^ (1 + s)) - Real.log τ / τ ^ (1 + s)) τ := by
  have hd2 : HasDerivAt (fun x : ℝ ↦ s * x ^ s) (s * (s * τ ^ (s - 1))) τ := by
    simpa [one_mul] using ((hasDerivAt_id' τ).rpow_const (p := s) (Or.inl hτ.ne')).const_mul s
  convert (Real.hasDerivAt_log hτ.ne').fun_div hd2
    (mul_ne_zero hs (Real.rpow_pos_of_pos hτ s).ne') using 1
  rw [Real.rpow_add hτ, Real.rpow_one, Real.rpow_sub hτ, Real.rpow_one]
  have hτ' : τ ≠ 0 := hτ.ne'
  have hpow : τ ^ s ≠ 0 := (Real.rpow_pos_of_pos hτ s).ne'
  field_simp

private lemma hFunc_ibp_Ioo {c s : ℝ} (hc : 1 < c) (hs : s ∈ Ioo (1 / 2 : ℝ) 1)
    (hd1_int : IntegrableOn (fun τ : ℝ ↦ -(Real.log |1 - τ ^ 2| * Real.log τ / τ ^ (1 + s)))
      (Ioo 0 c)) :
    -(2 / s) * (∫ τ in Ioo (0 : ℝ) c, τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2)) +
      (1 / s) * (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + s)) +
      (∫ τ in Ioo (0 : ℝ) c, -(Real.log |1 - τ ^ 2| * Real.log τ / τ ^ (1 + s))) =
      Real.log |1 - c ^ 2| * (Real.log c / (s * c ^ s)) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hf1_int := integrableOn_hFunc_first hc ⟨hs.1.le, hs.2.le⟩
  have hibp1_int := integrableOn_hFunc_ibp_first hc hs
  let F₁ : ℝ → ℝ := fun τ ↦ Real.log |1 - τ ^ 2| * (Real.log τ / (s * τ ^ s))
  let F₁' : ℝ → ℝ := fun τ ↦ (-(2 / s) * (τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2)) +
    (1 / s) * (Real.log |1 - τ ^ 2| / τ ^ (1 + s))) +
    -(Real.log |1 - τ ^ 2| * Real.log τ / τ ^ (1 + s))
  have hF₁_int : IntegrableOn F₁' (Ioo (0 : ℝ) c) :=
    ((hibp1_int.const_mul (-(2 / s))).fun_add (hf1_int.const_mul (1 / s))).fun_add hd1_int
  have hF₁_deriv : ∀ τ ∈ Ioo (0 : ℝ) c, τ ≠ 1 → HasDerivAt F₁ (F₁' τ) τ := fun τ hτ hne ↦ by
    have h1 : 1 - τ ^ 2 ≠ 0 := fun h0 ↦ hne (by nlinarith [hτ.1])
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log |1 - x ^ 2|) ((-2 * τ) / (1 - τ ^ 2)) τ := by
      have heq : (fun x : ℝ ↦ Real.log |1 - x ^ 2|) = fun x : ℝ ↦ Real.log (1 - x ^ 2) := by
        ext x; exact Real.log_abs _
      rw [heq]; simpa [mul_comm] using ((hasDerivAt_pow 2 τ).const_sub 1).log h1
    convert hd_log.fun_mul (hasDerivAt_log_div_rpow hs0.ne' hτ.1) using 1
    dsimp [F₁']; rw [Real.rpow_sub hτ.1, Real.rpow_one]
    have hpow0 : τ ^ s ≠ 0 := (Real.rpow_pos_of_pos hτ.1 s).ne'
    have hpow1 : τ ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hτ.1 _).ne'
    field_simp; ring
  have hF₁_zero : Tendsto F₁ (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun τ : ℝ ↦ (2 / s) * (|Real.log τ| * τ ^ (2 - s))) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (by nlinarith [hτ.1, hτ.2] : 0 < 1 - τ ^ 2),
        abs_of_pos (mul_pos hs0 (Real.rpow_pos_of_pos hτ.1 s))]
      calc |Real.log (1 - τ ^ 2)| * (|Real.log τ| / (s * τ ^ s))
          ≤ (2 * τ ^ 2) * (|Real.log τ| / (s * τ ^ s)) :=
            mul_le_mul_of_nonneg_right
              (abs_log_one_sub_le (sq_nonneg τ) (by nlinarith [hτ.1, hτ.2]))
              (div_nonneg (abs_nonneg _) (mul_nonneg hs0.le (Real.rpow_nonneg hτ.1.le _)))
        _ = (2 / s) * (|Real.log τ| * τ ^ (2 - s)) := by
            rw [Real.rpow_sub hτ.1, Real.rpow_two]; ring
    · have ht := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 2 - s)
        (by linarith [hs.2])).abs).const_mul (2 / s)
      rw [abs_zero, mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  have hF₁_one : Tendsto F₁ (𝓝[≠] 1) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun τ : ℝ ↦ (2 / (s * (1 / 2 : ℝ) ^ s)) *
      (|(τ - 1) * Real.log (|1 - τ|)| + |(τ - 1) * Real.log (1 + τ)|)) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2)), self_mem_nhdsWithin] with τ hτ hne
      have hne' : τ ≠ 1 := hne
      have hτ0 : 0 < τ := by linarith [hτ.1]
      have hlogτ : |Real.log τ| ≤ 2 * |τ - 1| := by
        rcases le_or_gt τ 1 with hle | hgt
        · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - τ)]
          have h := abs_log_one_sub_le (t := 1 - τ) (by linarith) (by linarith [hτ.1])
          rwa [sub_sub_cancel] at h
        · rw [abs_of_nonneg (Real.log_nonneg hgt.le), abs_of_pos (by linarith)]
          linarith [Real.log_le_sub_one_of_pos hτ0]
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (mul_pos hs0 (Real.rpow_pos_of_pos hτ0 s)),
        show |1 - τ ^ 2| = |1 - τ| * (1 + τ) by
          rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring, abs_mul,
            abs_of_pos (by linarith : 0 < 1 + τ)],
        Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr hne'.symm)) (by linarith)]
      have htri : |Real.log (|1 - τ|) + Real.log (1 + τ)| * |τ - 1| ≤
          |(τ - 1) * Real.log (|1 - τ|)| + |(τ - 1) * Real.log (1 + τ)| := by
        rw [abs_mul, abs_mul]
        nlinarith [abs_add_le (Real.log (|1 - τ|)) (Real.log (1 + τ)), abs_nonneg (τ - 1)]
      calc |Real.log (|1 - τ|) + Real.log (1 + τ)| * (|Real.log τ| / (s * τ ^ s))
          ≤ |Real.log (|1 - τ|) + Real.log (1 + τ)| * (2 * |τ - 1| / (s * (1 / 2 : ℝ) ^ s)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hlogτ (by positivity)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hτ.1.le hs0.le) hs0.le))
              (abs_nonneg _)
        _ ≤ (2 / (s * (1 / 2 : ℝ) ^ s)) *
            (|(τ - 1) * Real.log (|1 - τ|)| + |(τ - 1) * Real.log (1 + τ)|) := by
            nlinarith [show |Real.log (|1 - τ|) + Real.log (1 + τ)| *
              (2 * |τ - 1| / (s * (1 / 2 : ℝ) ^ s)) = (2 / (s * (1 / 2 : ℝ) ^ s)) *
              (|Real.log (|1 - τ|) + Real.log (1 + τ)| * |τ - 1|) by ring,
              show (0 : ℝ) ≤ 2 / (s * (1 / 2 : ℝ) ^ s) by positivity]
    · have hplus : Tendsto (fun τ : ℝ ↦ |(τ - 1) * Real.log (1 + τ)|) (𝓝[≠] 1) (𝓝 0) := by
        have hc' : ContinuousAt (fun τ : ℝ ↦ |(τ - 1) * Real.log (1 + τ)|) 1 :=
          ((continuousAt_id.sub continuousAt_const).mul
            ((continuousAt_const.add continuousAt_id).log (by norm_num))).abs
        simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_sub_one_mul_log_abs_one_sub.abs.add hplus).const_mul
        (2 / (s * (1 / 2 : ℝ) ^ s))
  have hF₁_c : Tendsto F₁ (𝓝[<] c) (𝓝 (F₁ c)) := by
    have hc0 : 0 < c := zero_lt_one.trans hc
    exact ((((continuousAt_const.sub (continuousAt_id.pow 2)).abs).log
      (abs_ne_zero.mpr (by dsimp; nlinarith))).mul ((continuousAt_id.log hc0.ne').div
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hc0.ne')))
      (mul_ne_zero hs0.ne' (Real.rpow_pos_of_pos hc0 s).ne'))).tendsto.mono_left nhdsWithin_le_nhds
  have hI0c : ∫ τ in Ioo (0 : ℝ) c, F₁' τ = Real.log |1 - c ^ 2| * (Real.log c / (s * c ^ s)) := by
    simpa [F₁] using integral_Ioo_split_at zero_lt_one hc hF₁_deriv hF₁_int hF₁_zero hF₁_one hF₁_c
  rw [← hI0c]; dsimp only [F₁']
  rw [integral_add ((hibp1_int.const_mul _).fun_add (hf1_int.const_mul _)) hd1_int,
    integral_add (hibp1_int.const_mul _) (hf1_int.const_mul _),
    integral_const_mul, integral_const_mul]

/-- Differential identity for `hFunc c` on `(1/2, 1)` obtained by differentiation under the
integral sign and integration by parts. -/
theorem hasDerivAt_hFunc {c s : ℝ} (hc : 1 < c) (hs : s ∈ Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt (hFunc c)
      (-(1 / s) * hFunc c s +
        (1 / s) * (c ^ (-s) * Real.log c * Real.log (c - 1) +
          2 * (∫ τ in Ioo (0 : ℝ) c, τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2)) -
          ∫ τ in Ioi c, Real.log τ / ((1 + τ) * τ ^ s))) s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have ⟨hd1_int, hd2_int, hraw⟩ := hasDerivAt_hFunc_raw hc hs
  have hf2_int := integrableOn_hFunc_second hc ⟨hs.1.le, hs.2.le⟩
  have hibp2_int := integrableOn_hFunc_ibp_second hc hs
  have hI0c := hFunc_ibp_Ioo hc hs hd1_int
  let F₃ : ℝ → ℝ := fun τ ↦ Real.log (1 + τ) * (Real.log τ / (s * τ ^ s))
  let F₃' : ℝ → ℝ := fun τ ↦ ((1 / s) * (Real.log τ / ((1 + τ) * τ ^ s)) +
    (1 / s) * (Real.log (1 + τ) / τ ^ (1 + s))) + -(Real.log (1 + τ) * Real.log τ / τ ^ (1 + s))
  have hF₃_int : IntegrableOn F₃' (Ioi c) :=
    ((hibp2_int.const_mul (1 / s)).fun_add (hf2_int.const_mul (1 / s))).fun_add hd2_int
  have hF₃_deriv : ∀ τ ∈ Ici c, HasDerivAt F₃ (F₃' τ) τ := fun τ hτ ↦ by
    have hτ0 : 0 < τ := zero_lt_one.trans (lt_of_lt_of_le hc hτ)
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + τ)) τ := by
      simpa using ((hasDerivAt_id' τ).const_add 1).log (by linarith)
    convert hd_log.fun_mul (hasDerivAt_log_div_rpow hs0.ne' hτ0) using 1
    dsimp [F₃']; have h1 : 1 + τ ≠ 0 := by linarith
    have hpow0 : τ ^ s ≠ 0 := (Real.rpow_pos_of_pos hτ0 s).ne'
    have hpow1 : τ ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hτ0 _).ne'
    field_simp; ring
  have hF₃_top : Tendsto F₃ atTop (𝓝 0) := by
    have hprod := (((tendsto_log_one_add_mul_rpow_atTop (p := -(s / 2)) (by linarith)).mul
      (tendsto_log_mul_rpow_atTop (p := -(s / 2)) (by linarith))).const_mul (1 / s))
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hpow : τ ^ (-(s / 2)) * τ ^ (-(s / 2)) = (τ ^ s)⁻¹ := by
      rw [← Real.rpow_add hτ, show -(s / 2) + -(s / 2) = -s by ring, Real.rpow_neg hτ.le]
    dsimp [F₃]
    calc (1 / s) * ((Real.log (1 + τ) * τ ^ (-(s / 2))) * (Real.log τ * τ ^ (-(s / 2))))
        = Real.log (1 + τ) * Real.log τ * (τ ^ (-(s / 2)) * τ ^ (-(s / 2))) / s := by ring
      _ = Real.log (1 + τ) * (Real.log τ / (s * τ ^ s)) := by rw [hpow]; ring
  have hIc : (1 / s) * (∫ τ in Ioi c, Real.log τ / ((1 + τ) * τ ^ s)) +
      (1 / s) * (∫ τ in Ioi c, Real.log (1 + τ) / τ ^ (1 + s)) +
      (∫ τ in Ioi c, -(Real.log (1 + τ) * Real.log τ / τ ^ (1 + s))) = -F₃ c := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hF₃_deriv hF₃_int hF₃_top
    rw [zero_sub] at h; rw [← h]; dsimp only [F₃']
    rw [integral_add ((hibp2_int.const_mul _).fun_add (hf2_int.const_mul _)) hd2_int,
      integral_add (hibp2_int.const_mul _) (hf2_int.const_mul _),
      integral_const_mul, integral_const_mul]
  have hbdry : Real.log |1 - c ^ 2| * (Real.log c / (s * c ^ s)) - F₃ c =
      (1 / s) * (c ^ (-s) * Real.log c * Real.log (c - 1)) := by
    dsimp [F₃]
    rw [show |1 - c ^ 2| = (c - 1) * (1 + c) by
      rw [abs_sub_comm, abs_of_pos (by nlinarith)]; ring,
      Real.log_mul (by linarith) (by linarith), Real.rpow_neg (by linarith)]
    ring
  refine hraw.congr_deriv ?_; rw [hFunc_def]
  have hsum : (∫ τ in Ioo (0 : ℝ) c, -(Real.log |1 - τ ^ 2| * Real.log τ / τ ^ (1 + s))) +
      ∫ τ in Ioi c, -(Real.log (1 + τ) * Real.log τ / τ ^ (1 + s)) =
      (Real.log |1 - c ^ 2| * (Real.log c / (s * c ^ s)) - F₃ c) +
      (2 / s) * (∫ τ in Ioo (0 : ℝ) c, τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2)) -
      (1 / s) * (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + s)) -
      (1 / s) * (∫ τ in Ioi c, Real.log τ / ((1 + τ) * τ ^ s)) -
      (1 / s) * (∫ τ in Ioi c, Real.log (1 + τ) / τ ^ (1 + s)) := by linarith [hI0c, hIc]
  rw [hsum, hbdry]; ring

/-- For every `c ∈ (1, 2]`, the map `s ↦ s * hFunc c s` is strictly decreasing on `[1/2, 1]`. -/
theorem strictAntiOn_mul_hFunc {c : ℝ} (hc : c ∈ Ioc (1 : ℝ) 2) :
    StrictAntiOn (fun s ↦ s * hFunc c s) (Icc (1 / 2 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2 : ℝ) 1)
    (continuousOn_id.fun_mul (continuousOn_hFunc hc.1)) ?_
  intro s hs; rw [interior_Icc] at hs
  have hs0 : 0 < s := by linarith [hs.1]
  have hd : HasDerivAt (fun x ↦ x * hFunc c x)
      (c ^ (-s) * Real.log c * Real.log (c - 1) +
        2 * (∫ τ in Ioo (0 : ℝ) c, τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2)) -
        ∫ τ in Ioi c, Real.log τ / ((1 + τ) * τ ^ s)) s := by
    convert (hasDerivAt_id' s).fun_mul (hasDerivAt_hFunc hc.1 hs) using 1
    field_simp [hs0.ne']; ring
  rw [hd.deriv]
  have ht1 : c ^ (-s) * Real.log c * Real.log (c - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_nonneg (by linarith [hc.1]) _) (Real.log_nonneg hc.1.le))
      (Real.log_nonpos (by linarith [hc.1]) (by linarith [hc.2]))
  have ht2 : ∫ τ in Ioo (0 : ℝ) c, τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2) < 0 := by
    have hibp := integrableOn_hFunc_ibp_first hc.1 hs
    rw [setIntegral_Ioo_split zero_lt_one hc.1 (hibp.mono_set (Ioo_subset_Ioo_right hc.1.le))
      (hibp.mono_set (Ioo_subset_Ioo_left zero_le_one))]
    have ha : 0 < ∫ τ in Ioo (0 : ℝ) 1, -(τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2)) :=
      setIntegral_pos_of_pos_on_Ioo zero_lt_one (hibp.mono_set (Ioo_subset_Ioo_right hc.1.le)).neg
        fun τ hτ ↦ neg_pos.mpr (div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hτ.1 _) (Real.log_neg hτ.1 hτ.2))
          (by nlinarith [hτ.1, hτ.2]))
    have hb : 0 < ∫ τ in Ioo (1 : ℝ) c, -(τ ^ (1 - s) * Real.log τ / (1 - τ ^ 2)) :=
      setIntegral_pos_of_pos_on_Ioo hc.1 (hibp.mono_set (Ioo_subset_Ioo_left zero_le_one)).neg
        fun τ hτ ↦ neg_pos.mpr (div_neg_of_pos_of_neg
          (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hτ.1) _) (Real.log_pos hτ.1))
          (by nlinarith [hτ.1]))
    rw [integral_neg] at ha hb; linarith
  have ht3 : 0 < ∫ τ in Ioi c, Real.log τ / ((1 + τ) * τ ^ s) :=
    setIntegral_pos_of_pos_on_Ioi (integrableOn_hFunc_ibp_second hc.1 hs) fun τ hτ ↦
      div_pos (Real.log_pos (hc.1.trans hτ))
        (mul_pos (by linarith [hc.1, hτ.out]) (Real.rpow_pos_of_pos (by linarith [hc.1, hτ.out]) _))
  linarith

private lemma hasDerivAt_sub_one_div {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y - 1) / y) (1 / x ^ 2) x := by
  convert ((hasDerivAt_id' x).sub_const 1).fun_div (hasDerivAt_id' x) hx using 1; field_simp; ring

private lemma hasDerivAt_add_one_div {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y + 1) / y) (-1 / x ^ 2) x := by
  convert ((hasDerivAt_id' x).add_const 1).fun_div (hasDerivAt_id' x) hx using 1; field_simp; ring

private lemma integral_log_abs_one_sub_sq_div_sq {a : ℝ} (ha : 1 < a) :
    ∫ τ in Ioo (0 : ℝ) a, Real.log |1 - τ ^ 2| / τ ^ 2 =
      (a - 1) / a * Real.log (a - 1) - (a + 1) / a * Real.log (1 + a) := by
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.log |1 - τ ^ 2| / τ ^ 2) (Ioo 0 a) :=
    (integrableOn_hFunc_first ha ⟨by norm_num, le_rfl⟩).congr_fun
      (fun τ _ ↦ by dsimp only; rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two])
      measurableSet_Ioo
  let F : ℝ → ℝ := fun τ ↦ (τ - 1) / τ * Real.log |1 - τ| - (τ + 1) / τ * Real.log (1 + τ)
  have hF_deriv : ∀ τ ∈ Ioo (0 : ℝ) a, τ ≠ 1 → HasDerivAt F (Real.log |1 - τ ^ 2| / τ ^ 2) τ := by
    intro τ hτ hne
    have h1p : 0 < 1 + τ := by linarith [hτ.1]
    have h1m : 1 - τ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log |1 - x|) (-1 / (1 - τ)) τ := by
      have heq : (fun x : ℝ ↦ Real.log |1 - x|) = fun x : ℝ ↦ Real.log (1 - x) := by
        ext x; exact Real.log_abs _
      rw [heq]; simpa using ((hasDerivAt_id' τ).const_sub 1).log h1m
    have hd4 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + τ)) τ := by
      simpa using ((hasDerivAt_id' τ).const_add 1).log h1p.ne'
    convert ((hasDerivAt_sub_one_div hτ.1.ne').fun_mul hd2).sub
      ((hasDerivAt_add_one_div hτ.1.ne').fun_mul hd4) using 1
    rw [show |1 - τ ^ 2| = |1 - τ| * (1 + τ) by
      rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring, abs_mul, abs_of_pos h1p],
      Real.log_mul (abs_ne_zero.mpr h1m) h1p.ne']
    have h1p' : 1 + τ ≠ 0 := h1p.ne'
    have hτ0 : τ ≠ 0 := hτ.1.ne'
    field_simp; ring
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlim1 : Tendsto (fun τ : ℝ ↦ Real.log (1 - τ) - Real.log (1 + τ)) (𝓝[>] 0) (𝓝 0) := by
      have hc' : ContinuousAt (fun τ : ℝ ↦ Real.log (1 - τ) - Real.log (1 + τ)) 0 :=
        ((continuousAt_const.sub continuousAt_id).log (by norm_num)).sub
          ((continuousAt_const.add continuousAt_id).log (by norm_num))
      simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun τ : ℝ ↦ Real.log (1 - τ ^ 2) / τ) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun τ : ℝ ↦ 2 * τ) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with τ hτ
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hτ.1, div_le_iff₀ hτ.1]
        linarith [abs_log_one_sub_le (sq_nonneg τ) (by nlinarith [hτ.1, hτ.2])]
      · have hc' : ContinuousAt (fun τ : ℝ ↦ 2 * τ) 0 := by fun_prop
        simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := hlim1.sub hlim2; rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    have hτ0 : τ ≠ 0 := hτ.1.ne'; dsimp [F]
    rw [abs_of_pos (by linarith [hτ.2]), show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring,
      Real.log_mul (by linarith [hτ.2]) (by linarith [hτ.1])]
    field_simp; ring
  have hF_one : Tendsto F (𝓝[≠] 1) (𝓝 (-(2 * Real.log 2))) := by
    have hinv : Tendsto (fun τ : ℝ ↦ τ⁻¹) (𝓝[≠] 1) (𝓝 1) := by
      have hc' : ContinuousAt (fun τ : ℝ ↦ τ⁻¹) 1 :=
        continuousAt_id.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
      simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun τ : ℝ ↦ (τ - 1) / τ * Real.log |1 - τ|) (𝓝[≠] 1) (𝓝 0) := by
      have h := tendsto_sub_one_mul_log_abs_one_sub.mul hinv; rw [zero_mul] at h
      exact h.congr fun τ ↦ by ring
    have h2 : Tendsto (fun τ : ℝ ↦ (τ + 1) / τ * Real.log (1 + τ)) (𝓝[≠] 1)
        (𝓝 (2 * Real.log 2)) := by
      have hc' : ContinuousAt (fun τ : ℝ ↦ (τ + 1) / τ * Real.log (1 + τ)) 1 :=
        ((continuousAt_id.add continuousAt_const).div continuousAt_id one_ne_zero).mul
          ((continuousAt_const.add continuousAt_id).log (by norm_num))
      simpa [show (1 + 1 : ℝ) = 2 by norm_num] using hc'.tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using h1.sub h2
  have hF_a : Tendsto F (𝓝[<] a) (𝓝 (F a)) :=
    ((((continuousAt_id.sub continuousAt_const).div continuousAt_id (by dsimp; linarith)).mul
      ((continuousAt_const.sub continuousAt_id).abs.log
        (abs_ne_zero.mpr (by dsimp; linarith)))).sub
    (((continuousAt_id.add continuousAt_const).div continuousAt_id (by dsimp; linarith)).mul
      ((continuousAt_const.add continuousAt_id).log (by dsimp; linarith)))).tendsto.mono_left
        nhdsWithin_le_nhds
  rw [integral_Ioo_split_at zero_lt_one ha hF_deriv hint hF_zero hF_one hF_a]
  dsimp [F]; rw [abs_sub_comm, abs_of_pos (by linarith : 0 < a - 1), sub_zero]

/-- Closed-form evaluation of `hFunc c 1` for every `c > 1`. -/
theorem hFunc_one_eq {c : ℝ} (hc : 1 < c) :
    hFunc c 1 = (c - 1) / c * Real.log (c - 1) - Real.log c := by
  rw [hFunc_def]
  have h1 : ∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + (1 : ℝ)) =
      (c - 1) / c * Real.log (c - 1) - (c + 1) / c * Real.log (1 + c) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two]]
    exact integral_log_abs_one_sub_sq_div_sq hc
  have h2 : ∫ τ in Ioi c, Real.log (1 + τ) / τ ^ (1 + (1 : ℝ)) =
      (c + 1) / c * Real.log (1 + c) - Real.log c := by
    let G : ℝ → ℝ := fun τ ↦ Real.log τ - (τ + 1) / τ * Real.log (1 + τ)
    have hG_deriv : ∀ τ ∈ Ici c, HasDerivAt G (Real.log (1 + τ) / τ ^ (1 + (1 : ℝ))) τ := by
      intro τ hτ
      have hτ0 : 0 < τ := zero_lt_one.trans (lt_of_lt_of_le hc hτ)
      have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + τ)) τ := by
        simpa using ((hasDerivAt_id' τ).const_add 1).log (by linarith)
      convert (Real.hasDerivAt_log hτ0.ne').sub
        ((hasDerivAt_add_one_div hτ0.ne').fun_mul hd3) using 1
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two]
      have h1p : 1 + τ ≠ 0 := by linarith
      have hτ' : τ ≠ 0 := hτ0.ne'
      field_simp; ring
    have hG_top : Tendsto G atTop (𝓝 0) := by
      have h1' : Tendsto (fun τ : ℝ ↦ -Real.log (1 + τ⁻¹)) atTop (𝓝 0) := by
        have hc' : ContinuousAt (fun x : ℝ ↦ -Real.log (1 + x)) 0 :=
          ((continuousAt_const.add continuousAt_id).log (by norm_num)).neg
        simpa [Function.comp_def] using hc'.tendsto.comp tendsto_inv_atTop_zero
      have hsub := h1'.sub (tendsto_log_one_add_mul_rpow_atTop (p := -1) (by norm_num))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      dsimp [G]; rw [Real.rpow_neg_one, show 1 + τ⁻¹ = (1 + τ) / τ by field_simp; ring,
        Real.log_div (by linarith) hτ.ne']; field_simp; ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv
      (integrableOn_hFunc_second hc ⟨by norm_num, le_rfl⟩) hG_top]
    dsimp [G]; ring
  linarith

private lemma integral_log_one_add_sq_div_sq :
    ∫ u in Ioi (0 : ℝ), Real.log (1 + u ^ 2) / u ^ 2 = Real.pi := by
  let H : ℝ → ℝ := fun u ↦ -Real.log (1 + u ^ 2) / u + 2 * Real.arctan u
  have hH_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt H (Real.log (1 + u ^ 2) / u ^ 2) u := by
    intro u hu
    have h1 : 0 < 1 + u ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ -Real.log (1 + x ^ 2)) (-(2 * u / (1 + u ^ 2))) u := by
      simpa [mul_comm] using (((hasDerivAt_pow 2 u).const_add 1).log h1.ne').fun_neg
    convert (hd1.fun_div (hasDerivAt_id' u) hu.out.ne').add
      ((Real.hasDerivAt_arctan u).const_mul 2) using 1
    have h1' : 1 + u ^ 2 ≠ 0 := h1.ne'
    have hu0 : u ≠ 0 := hu.out.ne'
    field_simp; ring
  have hH_int : IntegrableOn (fun u : ℝ ↦ Real.log (1 + u ^ 2) / u ^ 2) (Ioi 0) := by
    simpa [Real.rpow_two] using
      integrableOn_Ioi_one_add_sq_rpow_mul_log_div (r := 0) (p := 2) le_rfl (by norm_num)
        (by norm_num)
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ -Real.log (1 + u ^ 2) / u) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u : ℝ ↦ u) ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Real.log_nonneg (by nlinarith)),
        abs_of_pos hu, div_le_iff₀ hu]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2)]
    have hc' : ContinuousAt (fun u : ℝ ↦ 2 * Real.arctan u) 0 := by fun_prop
    simpa [H] using h1.add (by simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds)
  have hH_top : Tendsto H atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun u : ℝ ↦ -Real.log (1 + u ^ 2) / u) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u : ℝ ↦ 2 * (Real.log (1 + u) * u ^ (-1 : ℝ))) ?_
        (by simpa using (tendsto_log_one_add_mul_rpow_atTop (p := -1) (by norm_num)).const_mul 2)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Real.log_nonneg (by nlinarith)),
        abs_of_pos hu, Real.rpow_neg_one, ← div_eq_mul_inv]
      have hlog : Real.log (1 + u ^ 2) ≤ 2 * Real.log (1 + u) := by
        have := Real.log_le_log (by positivity) (by nlinarith : 1 + u ^ 2 ≤ (1 + u) ^ 2)
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      calc Real.log (1 + u ^ 2) / u ≤ 2 * Real.log (1 + u) / u :=
            div_le_div_of_nonneg_right hlog hu.le
        _ = 2 * (Real.log (1 + u) / u) := by ring
    simpa [H] using h1.add (by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT hH_deriv hH_int hH_zero hH_top

/-- Closed-form evaluation of `(1/2) * hFunc c (1/2)` for every `c > 1`. -/
theorem hFunc_half_eq {c : ℝ} (hc : 1 < c) :
    (1 / 2 : ℝ) * hFunc c (1 / 2) =
      Real.pi + (Real.sqrt c - 1) / Real.sqrt c * Real.log (Real.sqrt c - 1) -
        (Real.sqrt c + 1) / Real.sqrt c * Real.log (Real.sqrt c + 1) := by
  let a : ℝ := Real.sqrt c
  have hc0 : 0 < c := zero_lt_one.trans hc
  have ha1 : 1 < a := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hc
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc0.le
  have hpow3 : ∀ u > (0 : ℝ), (u ^ 2) ^ (1 + (1 / 2 : ℝ)) = u ^ 3 := fun u hu ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le,
      show (2 : ℕ) * (1 + (1 / 2 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hsub1 : ∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + (1 / 2 : ℝ)) =
      2 * ∫ u in Ioo (0 : ℝ) a, Real.log |1 - u ^ 4| / u ^ 2 := by
    rw [← ha2, integral_Ioo_comp_sq ha0, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hpow3 u hu.1, show (u ^ 2) ^ 2 = u ^ 4 by ring]; field_simp [hu.1.ne']
  have hsub2 : ∫ τ in Ioi c, Real.log (1 + τ) / τ ^ (1 + (1 / 2 : ℝ)) =
      2 * ∫ u in Ioi a, Real.log (1 + u ^ 2) / u ^ 2 := by
    rw [← ha2, integral_Ioi_comp_sq ha0.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [hpow3 u (ha0.trans hu)]; field_simp [(ha0.trans hu).ne']
  have hint_log2 : IntegrableOn (fun u : ℝ ↦ Real.log |1 - u ^ 2| / u ^ 2) (Ioo 0 a) :=
    (integrableOn_hFunc_first ha1 ⟨by norm_num, le_rfl⟩).congr_fun
      (fun u _ ↦ by dsimp only; rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two])
      measurableSet_Ioo
  have hint_plus : IntegrableOn (fun u : ℝ ↦ Real.log (1 + u ^ 2) / u ^ 2) (Ioi 0) := by
    simpa [Real.rpow_two] using
      integrableOn_Ioi_one_add_sq_rpow_mul_log_div (r := 0) (p := 2) le_rfl (by norm_num)
        (by norm_num)
  have hsplit_log4 : ∫ u in Ioo (0 : ℝ) a, Real.log |1 - u ^ 4| / u ^ 2 =
      (∫ u in Ioo (0 : ℝ) a, Real.log |1 - u ^ 2| / u ^ 2) +
        ∫ u in Ioo (0 : ℝ) a, Real.log (1 + u ^ 2) / u ^ 2 := by
    rw [← integral_add hint_log2 (hint_plus.mono_set Ioo_subset_Ioi_self)]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)] with u hne hu
    have h1m : 1 - u ^ 2 ≠ 0 := fun h0 ↦ hne (by nlinarith [hu.1])
    have hpos : 0 < 1 + u ^ 2 := by positivity
    rw [show |1 - u ^ 4| = |1 - u ^ 2| * (1 + u ^ 2) by
      rw [show 1 - u ^ 4 = (1 - u ^ 2) * (1 + u ^ 2) by ring, abs_mul, abs_of_pos hpos],
      Real.log_mul (abs_ne_zero.mpr h1m) hpos.ne', add_div]
  have hcomb : (∫ u in Ioo (0 : ℝ) a, Real.log (1 + u ^ 2) / u ^ 2) +
      ∫ u in Ioi a, Real.log (1 + u ^ 2) / u ^ 2 = Real.pi := by
    rw [← setIntegral_Ioi_split ha0 (hint_plus.mono_set Ioo_subset_Ioi_self)
      (hint_plus.mono_set (Ioi_subset_Ioi ha0.le))]
    exact integral_log_one_add_sq_div_sq
  rw [hFunc_def, hsub1, hsub2, hsplit_log4]
  have h1 := integral_log_abs_one_sub_sq_div_sq ha1; rw [add_comm (1 : ℝ) a] at h1; linarith

/-- For every `c ∈ (1, 2]`, `hFunc c 1 < 0`. -/
theorem hFunc_one_neg {c : ℝ} (hc : c ∈ Ioc (1 : ℝ) 2) : hFunc c 1 < 0 := by
  rw [hFunc_one_eq hc.1]
  have h1 : (c - 1) / c * Real.log (c - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith [hc.1]) (by linarith [hc.1]))
      (Real.log_nonpos (by linarith [hc.1]) (by linarith [hc.2]))
  linarith [Real.log_pos hc.1]

/-- For every `c ∈ (1, 2]`, `0 < hFunc c (1 / 2)`. -/
theorem hFunc_half_pos {c : ℝ} (hc : c ∈ Ioc (1 : ℝ) 2) : 0 < hFunc c (1 / 2) := by
  suffices h : 0 < (1 / 2 : ℝ) * hFunc c (1 / 2) by linarith
  rw [hFunc_half_eq hc.1]
  set a : ℝ := Real.sqrt c
  have ha1 : 1 < a := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hc.1
  have ha2 : a ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hc.2
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hterm1 : -(1 / 2 : ℝ) ≤ (a - 1) / a * Real.log (a - 1) := by
    have hx : 0 < a - 1 := by linarith
    have hs : 0 < Real.sqrt (a - 1) := Real.sqrt_pos.mpr hx
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv, Real.log_sqrt hx.le] at hlog
    have h1 : -(1 / 2 : ℝ) ≤ (a - 1) * Real.log (a - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg two_pos.le hx.le)
      have hinv : (a - 1) * (Real.sqrt (a - 1))⁻¹ = Real.sqrt (a - 1) := by
        field_simp [hs.ne']; exact (Real.sq_sqrt hx.le).symm
      have hmul2 : -((a - 1) * Real.log (a - 1)) ≤ 2 * Real.sqrt (a - 1) - 2 * (a - 1) := by
        linarith [show 2 * (a - 1) * -(Real.log (a - 1) / 2) =
            -((a - 1) * Real.log (a - 1)) by ring,
          show 2 * (a - 1) * ((Real.sqrt (a - 1))⁻¹ - 1) =
            2 * ((a - 1) * (Real.sqrt (a - 1))⁻¹) - 2 * (a - 1) by ring]
      nlinarith [sq_nonneg (2 * Real.sqrt (a - 1) - 1), Real.sq_sqrt hx.le]
    have hdiv : -(1 / 2 : ℝ) / a ≤ (a - 1) / a * Real.log (a - 1) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 (by linarith)
    have h3 : -(1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) / a := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have hterm2 : (a + 1) / a * Real.log (a + 1) < 2 := by
    have h1 : (a + 1) / a < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have h2 : Real.log (a + 1) < 1 := calc
      Real.log (a + 1) < Real.log (Real.exp 1) :=
        Real.log_lt_log (by linarith) (by linarith [Real.exp_one_gt_d9])
      _ = 1 := Real.log_exp 1
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ a + 1),
      div_nonneg (by linarith : 0 ≤ a + 1) (by linarith : 0 ≤ a)]
  linarith [Real.pi_gt_three]

/-- For every `c ∈ (1, 2]`, `hFunc c` has a unique zero `s₀ ∈ (1/2, 1)`, is strictly positive on
`[1/2, s₀)`, and is strictly negative on `(s₀, 1]`. -/
theorem existsUnique_root_hFunc {c : ℝ} (hc : c ∈ Ioc (1 : ℝ) 2) :
    ∃! s₀, s₀ ∈ Ioo (1 / 2 : ℝ) 1 ∧ (∀ s ∈ Ico (1 / 2 : ℝ) s₀, 0 < hFunc c s) ∧
      hFunc c s₀ = 0 ∧ (∀ s ∈ Ioc s₀ 1, hFunc c s < 0) := by
  let F : ℝ → ℝ := fun s ↦ s * hFunc c s
  have hF_anti := strictAntiOn_mul_hFunc hc
  have hF_half : 0 < F (1 / 2) := mul_pos (by norm_num) (hFunc_half_pos hc)
  have hF_one : F 1 < 0 := by simpa [F] using hFunc_one_neg hc
  obtain ⟨s₀, hs₀_mem, hFs₀⟩ := intermediate_value_Icc' (f := F) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (continuousOn_id.fun_mul (continuousOn_hFunc hc.1)) ⟨hF_one.le, hF_half.le⟩
  have hs₀_pos : 0 < s₀ := by linarith [hs₀_mem.1]
  have hh₀ : hFunc c s₀ = 0 := (mul_eq_zero.mp hFs₀).resolve_left hs₀_pos.ne'
  refine ⟨s₀, ⟨⟨lt_of_le_of_ne hs₀_mem.1 fun h ↦ by rw [← h] at hFs₀; linarith,
    lt_of_le_of_ne hs₀_mem.2 fun h ↦ by rw [h] at hFs₀; linarith⟩, ?_, hh₀, ?_⟩, ?_⟩
  · intro s hs
    have hgt : F s₀ < F s := hF_anti ⟨hs.1, hs.2.le.trans hs₀_mem.2⟩ hs₀_mem hs.2
    rw [hFs₀] at hgt; exact pos_of_mul_pos_right hgt (by linarith [hs.1])
  · intro s hs
    have hlt : F s < F s₀ := hF_anti hs₀_mem ⟨hs₀_mem.1.trans hs.1.le, hs.2⟩ hs.1
    rw [hFs₀] at hlt; exact neg_of_mul_neg_right hlt (hs₀_pos.trans hs.1).le
  · rintro s₁ ⟨hs₁_mem, _, hh₁, _⟩
    have hFs₁ : F s₁ = 0 := by simp [F, hh₁]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : F s₀ < F s₁ := hF_anti ⟨hs₁_mem.1.le, hs₁_mem.2.le⟩ hs₀_mem hlt; linarith
    · have : F s₁ < F s₀ := hF_anti hs₀_mem ⟨hs₁_mem.1.le, hs₁_mem.2.le⟩ hgt; linarith

/-- The canonical threshold fractional order `s₀ ∈ (1/2, 1)` defined as the unique zero of
`hFunc 2`. -/
noncomputable def thresholdS0 : ℝ :=
  (existsUnique_root_hFunc (c := 2) ⟨by norm_num, le_rfl⟩).choose

/-- `thresholdS0` lies strictly between `1/2` and `1`. -/
theorem thresholdS0_mem_Ioo : thresholdS0 ∈ Ioo (1 / 2 : ℝ) 1 :=
  (existsUnique_root_hFunc (c := 2) ⟨by norm_num, le_rfl⟩).choose_spec.1.1

/-- `hFunc 2` vanishes at `thresholdS0`. -/
theorem hFunc_two_thresholdS0 : hFunc 2 thresholdS0 = 0 :=
  (existsUnique_root_hFunc (c := 2) ⟨by norm_num, le_rfl⟩).choose_spec.1.2.2.1

/-- `hFunc 2` is strictly positive on `[1/2, thresholdS0)`. -/
theorem hFunc_two_pos {s : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) thresholdS0) : 0 < hFunc 2 s :=
  (existsUnique_root_hFunc (c := 2) ⟨by norm_num, le_rfl⟩).choose_spec.1.2.1 s hs

/-- `hFunc 2` is strictly negative on `(thresholdS0, 1]`. -/
theorem hFunc_two_neg {s : ℝ} (hs : s ∈ Ioc thresholdS0 1) : hFunc 2 s < 0 :=
  (existsUnique_root_hFunc (c := 2) ⟨by norm_num, le_rfl⟩).choose_spec.1.2.2.2 s hs

end Papers.arxiv_2310_11111
