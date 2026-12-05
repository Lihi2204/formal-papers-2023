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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2310_11111.ThresholdIntegral

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Interior Regularity Sign Function and Hölder Exponent

Establishes integrability of the interior regularity sign function `interiorSignFunc s c α`,
positivity of its second integral, its right-derivative limit
`interiorSignFunc s c α / α → (1/2) * hFunc (c^2) s` and right-hand limit
`interiorSignFunc s c α → 0` as `α → 0⁺`, its exact evaluation and positivity at `α = 1`,
existence of negative values for `s ∈ (thresholdS0, 1)`, and the canonical Hölder exponent
`holderExpOf s ∈ (0, s)`.

## Main declarations

* `interiorSignFunc`, `interiorSignFunc_def`, `integrableOn_interiorSignFunc_first`,
  `integrableOn_interiorSignFunc_second`, `integral_interiorSignFunc_second_pos`,
  `tendsto_interiorSignFunc_div_alpha`, `tendsto_interiorSignFunc_zero`,
  `interiorSignFunc_one_eq`, `interiorSignFunc_one_gt_two_mul_integral`,
  `interiorSignFunc_one_pos`, `interiorSignFunc_one_ne_two_mul_integral_sqrt_two`,
  `exists_alpha_interiorSignFunc_neg`, `holderExpOf`, `holderExpOf_pos`, `holderExpOf_lt_s`,
  `holderExpOf_lt_one`, `interiorSignFunc_holderExpOf_neg`.

## Source correspondence

* `main.tex`: Section 3.

## Formalization Notes

* In `arXiv:2310.11111`, Section 3, `\label{eq28}` (`main.tex:595`), the identity
  $g_c(1) = 2 \int_0^{+\infty} \frac{\sqrt{1 + \tau^2} - 1}{\tau^{1 + 2s}}\,d\tau > 0$ omits the
  contribution of the first integral on $(1, c)$ when $c > 1$: while $|1 + \tau| + |1 - \tau| - 2$
  vanishes on $(0, 1)$, it equals $2(\tau - 1) > 0$ on $(1, c)$ (`interiorSignFunc_one_eq`,
  `interiorSignFunc_one_gt_two_mul_integral`, and the concrete counterexample
  `interiorSignFunc_one_ne_two_mul_integral_sqrt_two` at the standing parameter $c = \sqrt{2}$).
  Because this additional integral is strictly positive for $c > 1$, the positivity conclusion
  $g_c(1) > 0$ (`interiorSignFunc_one_pos`) remains valid without affecting any downstream proof.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_11111

/-! ### Elementary Inequalities, Integrability & Change-of-Variable Helpers -/

private lemma exp_sub_one_le_mul_exp {y : ℝ} : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma one_sub_exp_neg_le {y : ℝ} : 1 - Real.exp (-y) ≤ y := by
  linarith [Real.add_one_le_exp (-y)]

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

private lemma abs_rpow_symm_second_diff_le {α t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |(1 + t) ^ α + (1 - t) ^ α - 2| ≤
      |α * (α - 1)| * (max 1 ((3 / 2 : ℝ) ^ (α - 2)) + max 1 ((1 / 2 : ℝ) ^ (α - 2))) * t ^ 2 := by
  set M : ℝ := |α * (α - 1)| * (max 1 ((3 / 2 : ℝ) ^ (α - 2)) + max 1 ((1 / 2 : ℝ) ^ (α - 2)))
  let g : ℝ → ℝ := fun u ↦ (1 + u) ^ α + (1 - u) ^ α - 2
  let g' : ℝ → ℝ := fun u ↦ α * ((1 + u) ^ (α - 1) - (1 - u) ^ (α - 1))
  let g'' : ℝ → ℝ := fun u ↦ α * (α - 1) * ((1 + u) ^ (α - 2) + (1 - u) ^ (α - 2))
  have hdp : ∀ p u, u ∈ Icc (0 : ℝ) (1 / 2) →
      HasDerivAt (fun x ↦ (1 + x) ^ p) (p * (1 + u) ^ (p - 1)) u := fun p u hu ↦ by
    simpa [mul_comm] using ((hasDerivAt_id' u).const_add 1).rpow_const (p := p)
      (Or.inl (by linarith [hu.1]))
  have hdm : ∀ p u, u ∈ Icc (0 : ℝ) (1 / 2) →
      HasDerivAt (fun x ↦ (1 - x) ^ p) (-(p * (1 - u) ^ (p - 1))) u := fun p u hu ↦ by
    have hs : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by simpa using (hasDerivAt_id' u).const_sub 1
    convert hs.rpow_const (p := p) (Or.inl (by linarith [hu.2])) using 1; ring
  have hg1 : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' u) u := fun u hu ↦ by
    convert ((hdp α u hu).fun_add (hdm α u hu)).sub_const 2 using 1; dsimp [g']; ring
  have hg2 : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g' (g'' u) u := fun u hu ↦ by
    convert ((hdp (α - 1) u hu).fun_sub (hdm (α - 1) u hu)).const_mul α using 1
    dsimp [g'']; rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hg''_le : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ‖g'' u‖ ≤ M := fun u hu ↦ by
    rw [Real.norm_eq_abs]; dsimp only [g'']
    rw [abs_mul, abs_of_nonneg (add_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)
      (Real.rpow_nonneg (by linarith [hu.2]) _))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hb1 : (1 + u) ^ (α - 2) ≤ max 1 ((3 / 2 : ℝ) ^ (α - 2)) := (le_or_gt 0 (α - 2)).elim
      (fun hp ↦ (Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) hp).trans
        (le_max_right _ _))
      (fun hp ↦ (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) hp.le).trans
        (le_max_left _ _))
    have hb2 : (1 - u) ^ (α - 2) ≤ max 1 ((1 / 2 : ℝ) ^ (α - 2)) := (le_or_gt 0 (α - 2)).elim
      (fun hp ↦ (Real.rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) hp).trans
        (le_max_left _ _))
      (fun hp ↦ (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2]) hp.le).trans
        (le_max_right _ _))
    linarith
  have hg'_le : ∀ u ∈ Icc (0 : ℝ) t, ‖g' u‖ ≤ M * t := fun u hu ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
      (fun x hx ↦ (hg2 x hx).hasDerivWithinAt) hg''_le (convex_Icc 0 (1 / 2))
      ⟨le_rfl, by norm_num⟩ ⟨hu.1, hu.2.trans ht1⟩
    simp only [show g' 0 = 0 by simp [g'], sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (s := Icc 0 t)
    (fun x hx ↦ (hg1 x ⟨hx.1, hx.2.trans ht1⟩).hasDerivWithinAt) hg'_le (convex_Icc 0 t)
    ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩
  simp only [show g 0 = 0 by simp [g]; norm_num, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg ht0] at h
  simpa [g, M, sq, mul_assoc] using h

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

private lemma tendsto_rpow_sub_one_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α : ℝ ↦ (x ^ α - 1) / α) (𝓝[>] 0) (𝓝 (Real.log x)) := by
  have hd : HasDerivAt (fun α : ℝ ↦ x ^ α) (Real.log x) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_rpow hx
  simpa [Real.rpow_zero, div_eq_inv_mul] using hd.tendsto_slope_zero_right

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

private lemma integrableOn_log_abs_one_sub_sq_div_sq_mid {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun τ : ℝ ↦ |Real.log (|1 - τ ^ 2|)| / τ ^ 2) (Ioo (1 / 2) c) := by
  have hdom := ((integrableOn_Ioo_abs_log_one_sub (a := 1 / 2) (b := c) (by linarith)).add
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

/-! ### Interior Sign Function `interiorSignFunc` and Hölder Exponent `holderExpOf` -/

/-- The interior regularity sign function
`g_c(α) = ∫_{0}^{c} (|1 + τ|^α + |1 - τ|^α - 2) / τ^{1 + 2s} dτ
  + 2 ∫_{0}^{∞} ((1 + τ²)^{α/2} - 1) / τ^{1 + 2s} dτ`. -/
noncomputable def interiorSignFunc (s c α : ℝ) : ℝ :=
  (∫ τ in Ioo (0 : ℝ) c, (|1 + τ| ^ α + |1 - τ| ^ α - 2) / τ ^ (1 + 2 * s)) +
    2 * ∫ τ in Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (α / 2) - 1) / τ ^ (1 + 2 * s)

/-- Definitional unfolding lemma for `interiorSignFunc`. -/
theorem interiorSignFunc_def (s c α : ℝ) :
    interiorSignFunc s c α =
      (∫ τ in Ioo (0 : ℝ) c, (|1 + τ| ^ α + |1 - τ| ^ α - 2) / τ ^ (1 + 2 * s)) +
        2 * ∫ τ in Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (α / 2) - 1) / τ ^ (1 + 2 * s) := by
  rfl

private lemma abs_rpow_sub_one_div_le {x α b : ℝ} (hx : 0 < x) (hα0 : 0 < α) (hαb : α ≤ b) :
    |(x ^ α - 1) / α| ≤ max 1 (x ^ b) * |Real.log x| := by
  rw [abs_div, abs_of_pos hα0, div_le_iff₀ hα0]
  have hxα : x ^ α = Real.exp (α * Real.log x) := by rw [Real.rpow_def_of_pos hx, mul_comm]
  rw [hxα]
  rcases le_or_gt 1 x with hx1 | hx1
  · have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h1 : Real.exp (α * Real.log x) - 1 ≤ α * Real.log x * Real.exp (α * Real.log x) :=
      exp_sub_one_le_mul_exp
    have h2 : Real.exp (α * Real.log x) ≤ x ^ b := by
      rw [← hxα]; exact Real.rpow_le_rpow_of_exponent_le hx1 hαb
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα0.le hlog))),
      abs_of_nonneg hlog]
    calc Real.exp (α * Real.log x) - 1
        ≤ α * Real.log x * Real.exp (α * Real.log x) := h1
      _ ≤ α * Real.log x * max 1 (x ^ b) :=
          mul_le_mul_of_nonneg_left (h2.trans (le_max_right _ _)) (mul_nonneg hα0.le hlog)
      _ = max 1 (x ^ b) * Real.log x * α := by ring
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1.le
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      hα0.le hlog))), neg_sub, abs_of_nonpos hlog]
    have h1 : 1 - Real.exp (-(α * (-Real.log x))) ≤ α * (-Real.log x) := one_sub_exp_neg_le
    rw [show -(α * -Real.log x) = α * Real.log x by ring] at h1
    nlinarith [le_max_left (1 : ℝ) (x ^ b), mul_nonneg hα0.le (neg_nonneg.mpr hlog)]

private lemma abs_symm_rpow_div_alpha_le {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |((1 + t) ^ α + (1 - t) ^ α - 2) / α| ≤ 12 * t ^ 2 := by
  rw [abs_div, abs_of_pos hα0, div_le_iff₀ hα0]
  have h := abs_rpow_symm_second_diff_le (α := α) ht0 ht1
  have h1 : |α * (α - 1)| ≤ α := by
    rw [abs_mul, abs_of_pos hα0, abs_of_nonpos (by linarith)]
    nlinarith
  have h2 : max 1 ((3 / 2 : ℝ) ^ (α - 2)) ≤ 1 :=
    max_le le_rfl (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have h3 : max 1 ((1 / 2 : ℝ) ^ (α - 2)) ≤ 4 := by
    refine max_le (by norm_num) ?_
    calc (1 / 2 : ℝ) ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hM : |α * (α - 1)| * (max 1 ((3 / 2 : ℝ) ^ (α - 2)) + max 1 ((1 / 2 : ℝ) ^ (α - 2))) ≤
      5 * α := by nlinarith [abs_nonneg (α * (α - 1))]
  nlinarith [sq_nonneg t]

/-- Integrability of the first term in `interiorSignFunc s c α` on `(0, c)` for `s ∈ (0, 1)`,
`c > 0`, and `α > 0`. -/
theorem integrableOn_interiorSignFunc_first {s c α : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hc : 0 < c) (hα0 : 0 < α) :
    IntegrableOn (fun τ : ℝ ↦ (|1 + τ| ^ α + |1 - τ| ^ α - 2) / τ ^ (1 + 2 * s)) (Ioo 0 c) := by
  set a : ℝ := min c (1 / 2)
  have ha0 : 0 < a := lt_min hc (by norm_num)
  have hleft : IntegrableOn (fun τ : ℝ ↦ (|1 + τ| ^ α + |1 - τ| ^ α - 2) / τ ^ (1 + 2 * s))
      (Ioo 0 a) := by
    let M : ℝ := |α * (α - 1)| * (max 1 ((3 / 2 : ℝ) ^ (α - 2)) + max 1 ((1 / 2 : ℝ) ^ (α - 2)))
    refine ((integrableOn_Ioo_rpow ha0 (p := 1 - 2 * s) (by linarith)).const_mul M).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτh : τ ≤ 1 / 2 := hτ.2.le.trans (min_le_right _ _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
      abs_of_pos (by linarith [hτ.1] : 0 < 1 + τ), abs_of_pos (by linarith : 0 < 1 - τ)]
    calc |(1 + τ) ^ α + (1 - τ) ^ α - 2| / τ ^ (1 + 2 * s) ≤ M * τ ^ 2 / τ ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (abs_rpow_symm_second_diff_le hτ.1.le hτh)
            (Real.rpow_nonneg hτ.1.le _)
      _ = M * τ ^ (1 - 2 * s) := by
          rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hτ.1]; ring_nf
  rcases le_or_gt c (1 / 2) with hle | hgt
  · have ha_eq : a = c := min_eq_left hle
    rwa [ha_eq] at hleft
  · have ha_eq : a = 1 / 2 := min_eq_right hgt.le
    rw [ha_eq] at hleft
    refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) hgt hleft ?_
    have hcont : ContinuousOn
        (fun τ : ℝ ↦ (|1 + τ| ^ α + |1 - τ| ^ α - 2) / τ ^ (1 + 2 * s)) (Icc (1 / 2 : ℝ) c) :=
      (((ContinuousOn.add (((continuousOn_const.add continuousOn_id).abs).rpow_const fun _ _ ↦
        Or.inr hα0.le) (((continuousOn_const.sub continuousOn_id).abs).rpow_const fun _ _ ↦
        Or.inr hα0.le)).sub continuousOn_const).div
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by dsimp; linarith [hx.1]))
        fun x hx ↦ (Real.rpow_pos_of_pos (by linarith [hx.1]) _).ne')
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Integrability of the second term in `interiorSignFunc s c α` on `(0, ∞)` for `s ∈ (0, 1)` and
`α ∈ (0, 2s)`. -/
theorem integrableOn_interiorSignFunc_second {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hα0 : 0 < α) (hα2s : α < 2 * s) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (α / 2) - 1) / τ ^ (1 + 2 * s)) (Ioi 0) := by
  have hs_pos : 0 < 1 + 2 * s := by linarith
  have hdom : IntegrableOn (fun τ : ℝ ↦ (α / 2) * ((1 + τ ^ 2) ^ (α / 2) *
      Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s))) (Ioi 0) :=
    (integrableOn_Ioi_one_add_sq_rpow_mul_log_div (r := α / 2) (p := 1 + 2 * s)
      (by linarith) (by linarith) (by linarith [hs_pos])).const_mul (α / 2)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  have h1 : 1 ≤ 1 + τ ^ 2 := by nlinarith
  have hle := abs_rpow_sub_one_div_le (x := 1 + τ ^ 2) (α := α / 2) (b := α / 2)
    (by positivity) (by linarith) le_rfl
  rw [abs_div, abs_of_pos (by linarith : 0 < α / 2), div_le_iff₀ (by linarith : 0 < α / 2),
    max_eq_right (Real.one_le_rpow h1 (by linarith)), abs_of_nonneg (Real.log_nonneg h1)] at hle
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  calc |(1 + τ ^ 2) ^ (α / 2) - 1| / τ ^ (1 + 2 * s)
      ≤ (1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2) * (α / 2) / τ ^ (1 + 2 * s) :=
        div_le_div_of_nonneg_right hle (Real.rpow_nonneg hτ.le _)
    _ = (α / 2) * ((1 + τ ^ 2) ^ (α / 2) * Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)) := by ring

/-- For `s ∈ (0, 1)` and `α ∈ (0, 2s)`, the second integral in `interiorSignFunc` is strictly
positive. -/
theorem integral_interiorSignFunc_second_pos {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hα0 : 0 < α) (hα2s : α < 2 * s) :
    0 < ∫ τ in Ioi (0 : ℝ), ((1 + τ ^ 2) ^ (α / 2) - 1) / τ ^ (1 + 2 * s) :=
  setIntegral_pos_of_pos_on_Ioi (integrableOn_interiorSignFunc_second hs0 hs1 hα0 hα2s)
    fun τ (hτ : 0 < τ) ↦ div_pos
      (sub_pos.mpr (Real.one_lt_rpow (by nlinarith [sq_pos_of_pos hτ]) (half_pos hα0)))
      (Real.rpow_pos_of_pos hτ _)

/-- Right-derivative limit at `α = 0⁺`: `interiorSignFunc s c α / α → (1/2) * hFunc (c^2) s`
for `s ∈ (1/2, 1)` and `c > 1`. -/
theorem tendsto_interiorSignFunc_div_alpha {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 1 < c) :
    Tendsto (fun α : ℝ ↦ interiorSignFunc s c α / α) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * hFunc (c ^ 2) s)) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hcsq : 1 < c ^ 2 := by nlinarith
  -- Term 1 DCT on (0, c)
  have hlim1 : Tendsto (fun α : ℝ ↦
      ∫ τ in Ioo (0 : ℝ) c, ((|1 + τ| ^ α + |1 - τ| ^ α - 2) / α) / τ ^ (1 + 2 * s))
      (𝓝[>] 0) (𝓝 (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s))) := by
    let g1 : ℝ → ℝ := fun τ ↦ if τ ≤ 1 / 2 then 12 * τ ^ (1 - 2 * s)
      else ((1 + c) ^ (1 / 2 : ℝ) * Real.log (1 + c) + max 1 (c ^ (1 / 2 : ℝ)) *
        |Real.log (|1 - τ|)|) / (1 / 2 : ℝ) ^ (1 + 2 * s)
    have hg1_int : IntegrableOn g1 (Ioo (0 : ℝ) c) := by
      refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) ?_ ?_
      · have h0 : IntegrableOn (fun τ : ℝ ↦ 12 * τ ^ (1 - 2 * s)) (Ioo (0 : ℝ) (1 / 2)) :=
          (integrableOn_Ioo_rpow (by norm_num : (0 : ℝ) < 1 / 2) (p := 1 - 2 * s)
            (by linarith [hs.2])).const_mul 12
        exact h0.congr_fun (fun τ hτ ↦ by simp only [g1, hτ.2.le, ↓reduceIte]) measurableSet_Ioo
      · have hdom : IntegrableOn (fun τ : ℝ ↦ ((1 + c) ^ (1 / 2 : ℝ) * Real.log (1 + c) +
            max 1 (c ^ (1 / 2 : ℝ)) * |Real.log (|1 - τ|)|) / (1 / 2 : ℝ) ^ (1 + 2 * s))
            (Ioo (1 / 2) c) :=
          ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).fun_add
            ((integrableOn_Ioo_abs_log_one_sub (by linarith)).const_mul _)).div_const _
        exact hdom.congr_fun (fun τ hτ ↦ by simp only [g1, not_le.mpr hτ.1, ↓reduceIte])
          measurableSet_Ioo
    refine tendsto_integral_filter_of_dominated_convergence g1
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_ hg1_int ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
      have hae : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) c), τ ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with τ hτ hne
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
      dsimp only [g1]
      split_ifs with hle
      · rw [abs_of_pos (by linarith [hτ.1] : 0 < 1 + τ), abs_of_pos (by linarith : 0 < 1 - τ)]
        calc |((1 + τ) ^ α + (1 - τ) ^ α - 2) / α| / τ ^ (1 + 2 * s)
            ≤ 12 * τ ^ 2 / τ ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right (abs_symm_rpow_div_alpha_le hα.1 hα.2.le hτ.1.le hle)
                (Real.rpow_nonneg hτ.1.le _)
          _ = 12 * τ ^ (1 - 2 * s) := by
              rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hτ.1]; ring_nf
      · push Not at hle
        have h1m : 0 < |1 - τ| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
        have h1p : 0 < 1 + τ := by linarith [hτ.1]
        have hba := abs_rpow_sub_one_div_le h1p hα.1 hα.2.le
        have hbb := abs_rpow_sub_one_div_le h1m hα.1 hα.2.le
        have h1a : max 1 ((1 + τ) ^ (1 / 2 : ℝ)) * |Real.log (1 + τ)| ≤
            (1 + c) ^ (1 / 2 : ℝ) * Real.log (1 + c) := by
          rw [max_eq_right (Real.one_le_rpow (by linarith [hτ.1]) (by norm_num)),
            abs_of_nonneg (Real.log_nonneg (by linarith [hτ.1]))]
          exact mul_le_mul
            (Real.rpow_le_rpow (by linarith [hτ.1]) (by linarith [hτ.2]) (by norm_num))
            (Real.log_le_log h1p (by linarith [hτ.2])) (Real.log_nonneg (by linarith [hτ.1]))
            (by positivity)
        have h1b : max 1 (|1 - τ| ^ (1 / 2 : ℝ)) ≤ max 1 (c ^ (1 / 2 : ℝ)) :=
          max_le_max le_rfl (Real.rpow_le_rpow (abs_nonneg _) (by
            rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]) (by norm_num))
        have hnum : |(|1 + τ| ^ α + |1 - τ| ^ α - 2) / α| ≤
            (1 + c) ^ (1 / 2 : ℝ) * Real.log (1 + c) +
              max 1 (c ^ (1 / 2 : ℝ)) * |Real.log (|1 - τ|)| := by
          rw [abs_of_pos h1p, show ((1 + τ) ^ α + |1 - τ| ^ α - 2) / α =
            ((1 + τ) ^ α - 1) / α + (|1 - τ| ^ α - 1) / α by ring]
          exact (abs_add_le _ _).trans (add_le_add (hba.trans h1a)
            (hbb.trans (mul_le_mul_of_nonneg_right h1b (abs_nonneg _))))
        exact div_le_div₀ (add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
          (mul_nonneg (by positivity) (abs_nonneg _))) hnum (by positivity)
          (Real.rpow_le_rpow (by norm_num) hle.le (by linarith))
    · have hae : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) c), τ ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with τ hτ hne
      have h1p : 0 < 1 + τ := by linarith [hτ.1]
      have h1m : 0 < |1 - τ| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hlim := ((tendsto_rpow_sub_one_div h1p).add (tendsto_rpow_sub_one_div h1m)).div_const
        (τ ^ (1 + 2 * s))
      rw [← Real.log_mul h1p.ne' h1m.ne', show (1 + τ) * |1 - τ| = |1 - τ ^ 2| by
        rw [show 1 - τ ^ 2 = (1 + τ) * (1 - τ) by ring, abs_mul, abs_of_pos h1p]] at hlim
      exact hlim.congr fun α ↦ by rw [abs_of_pos h1p]; ring
  -- Term 2 DCT on (0, ∞)
  have hlim2 : Tendsto (fun α : ℝ ↦
      ∫ τ in Ioi (0 : ℝ), (((1 + τ ^ 2) ^ (α / 2) - 1) / α) / τ ^ (1 + 2 * s))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ∫ τ in Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s))) := by
    rw [← integral_const_mul]
    have hg2_int : IntegrableOn (fun τ : ℝ ↦ (1 / 2 : ℝ) * ((1 + τ ^ 2) ^ (1 / 4 : ℝ) *
        Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s))) (Ioi 0) :=
      (integrableOn_Ioi_one_add_sq_rpow_mul_log_div (r := 1 / 4) (p := 1 + 2 * s)
        (by norm_num) (by linarith [hs.1]) (by linarith [hs.2])).const_mul _
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_ hg2_int ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have h1 : 1 ≤ 1 + τ ^ 2 := by nlinarith
      have hle := abs_rpow_sub_one_div_le (x := 1 + τ ^ 2) (α := α / 2) (b := 1 / 4)
        (by positivity) (by linarith [hα.1]) (by linarith [hα.2])
      rw [max_eq_right (Real.one_le_rpow h1 (by norm_num)),
        abs_of_nonneg (Real.log_nonneg h1)] at hle
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ _),
        show ((1 + τ ^ 2) ^ (α / 2) - 1) / α = (1 / 2 : ℝ) * (((1 + τ ^ 2) ^ (α / 2) - 1) / (α / 2))
          by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |((1 + τ ^ 2) ^ (α / 2) - 1) / (α / 2)| / τ ^ (1 + 2 * s)
          ≤ (1 / 2 : ℝ) * ((1 + τ ^ 2) ^ (1 / 4 : ℝ) * Real.log (1 + τ ^ 2)) / τ ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num))
              (Real.rpow_nonneg hτ.le _)
        _ = (1 / 2 : ℝ) * ((1 + τ ^ 2) ^ (1 / 4 : ℝ) * Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)) := by
            ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
      have hcomp : Tendsto (fun α : ℝ ↦ α / 2) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          have hc' : ContinuousAt (fun α : ℝ ↦ α / 2) 0 := by fun_prop
          simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α); exact half_pos hα⟩
      have h := (((tendsto_rpow_sub_one_div (by positivity : 0 < 1 + τ ^ 2)).comp hcomp).const_mul
        (1 / 2 : ℝ)).div_const (τ ^ (1 + 2 * s))
      rw [mul_div_assoc] at h
      exact h.congr fun α ↦ by simp only [Function.comp_def]; ring
  -- Identify limit with (1/2) * hFunc (c^2) s via u = τ^2
  have hcomb : (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s)) +
      ∫ τ in Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s) =
      (1 / 2 : ℝ) * hFunc (c ^ 2) s := by
    have hpow : ∀ τ > (0 : ℝ), 2 * τ / (τ ^ 2) ^ (1 + s) = 2 / τ ^ (1 + 2 * s) := fun τ hτ ↦ by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ.le,
        show (2 : ℕ) * (1 + s) = 1 + (1 + 2 * s) by push_cast; ring,
        Real.rpow_add hτ, Real.rpow_one]
      field_simp [hτ.ne', (Real.rpow_pos_of_pos hτ _).ne']
    have hsub1 : ∫ t in Ioo (0 : ℝ) (c ^ 2), Real.log |1 - t ^ 2| / t ^ (1 + s) =
        2 * ∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 4| / τ ^ (1 + 2 * s) := by
      rw [integral_Ioo_comp_sq hc0, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [show (τ ^ 2) ^ 2 = τ ^ 4 by ring,
        show 2 * τ * (Real.log |1 - τ ^ 4| / (τ ^ 2) ^ (1 + s)) =
          (2 * τ / (τ ^ 2) ^ (1 + s)) * Real.log |1 - τ ^ 4| by ring, hpow τ hτ.1]; ring
    have hsub2 : ∫ t in Ioi (c ^ 2), Real.log (1 + t) / t ^ (1 + s) =
        2 * ∫ τ in Ioi c, Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s) := by
      rw [integral_Ioi_comp_sq hc0.le, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      rw [show 2 * τ * (Real.log (1 + τ ^ 2) / (τ ^ 2) ^ (1 + s)) =
          (2 * τ / (τ ^ 2) ^ (1 + s)) * Real.log (1 + τ ^ 2) by ring, hpow τ (hc0.trans hτ)]; ring
    have hint_plus : IntegrableOn (fun τ : ℝ ↦ Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)) (Ioi 0) := by
      simpa using integrableOn_Ioi_one_add_sq_rpow_mul_log_div (r := 0) (p := 1 + 2 * s)
        le_rfl (by linarith [hs.1]) (by linarith [hs.2])
    have hint_minus :
        IntegrableOn (fun τ : ℝ ↦ Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s)) (Ioo 0 c) := by
      refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) ?_ ?_
      · refine ((integrableOn_Ioo_rpow (by norm_num : (0 : ℝ) < 1 / 2) (p := 1 - 2 * s)
          (by linarith [hs.2])).const_mul 2).mono'
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
          abs_of_pos (by nlinarith [hτ.1, hτ.2] : 0 < 1 - τ ^ 2)]
        calc |Real.log (1 - τ ^ 2)| / τ ^ (1 + 2 * s) ≤ 2 * τ ^ 2 / τ ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right
                (abs_log_one_sub_le (sq_nonneg τ) (by nlinarith [hτ.1, hτ.2]))
                (Real.rpow_nonneg hτ.1.le _)
          _ = 2 * τ ^ (1 - 2 * s) := by
              rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hτ.1]; ring_nf
      · refine ((integrableOn_log_abs_one_sub_sq_div_sq_mid hc).const_mul
          (c ^ 2 / (1 / 2 : ℝ) ^ (1 + 2 * s))).mono'
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hτ.1]) _)]
        have h1 : (1 / 2 : ℝ) ^ (1 + 2 * s) ≤ τ ^ (1 + 2 * s) :=
          Real.rpow_le_rpow (by norm_num) hτ.1.le (by linarith)
        have h2 : τ ^ 2 ≤ c ^ 2 := by nlinarith [hτ.1, hτ.2]
        have h3 : 1 / τ ^ (1 + 2 * s) ≤ c ^ 2 / (1 / 2 : ℝ) ^ (1 + 2 * s) / τ ^ 2 := by
          rw [div_div, div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [hτ.1]) _)
            (mul_pos (by positivity) (sq_pos_of_pos (by linarith [hτ.1]))), one_mul]
          calc (1 / 2 : ℝ) ^ (1 + 2 * s) * τ ^ 2 ≤ τ ^ (1 + 2 * s) * c ^ 2 :=
                mul_le_mul h1 h2 (sq_nonneg τ) (Real.rpow_nonneg (by linarith [hτ.1]) _)
            _ = c ^ 2 * τ ^ (1 + 2 * s) := mul_comm _ _
        have hm := mul_le_mul_of_nonneg_left h3 (abs_nonneg (Real.log (|1 - τ ^ 2|)))
        linarith [show |Real.log (|1 - τ ^ 2|)| * (1 / τ ^ (1 + 2 * s)) =
            |Real.log (|1 - τ ^ 2|)| / τ ^ (1 + 2 * s) by ring,
          show |Real.log (|1 - τ ^ 2|)| * (c ^ 2 / (1 / 2 : ℝ) ^ (1 + 2 * s) / τ ^ 2) =
            c ^ 2 / (1 / 2 : ℝ) ^ (1 + 2 * s) * (|Real.log (|1 - τ ^ 2|)| / τ ^ 2) by ring]
    have hsplit_log4 : ∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 4| / τ ^ (1 + 2 * s) =
        (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s)) +
          ∫ τ in Ioo (0 : ℝ) c, Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s) := by
      rw [← integral_add hint_minus (hint_plus.mono_set Ioo_subset_Ioi_self)]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)] with τ hne hτ
      have h1m : 1 - τ ^ 2 ≠ 0 := fun h0 ↦ hne (by nlinarith [hτ.1])
      have hpos : 0 < 1 + τ ^ 2 := by positivity
      rw [show |1 - τ ^ 4| = |1 - τ ^ 2| * (1 + τ ^ 2) by
        rw [show 1 - τ ^ 4 = (1 - τ ^ 2) * (1 + τ ^ 2) by ring, abs_mul, abs_of_pos hpos],
        Real.log_mul (abs_ne_zero.mpr h1m) hpos.ne', add_div]
    have hsplit_plus := setIntegral_Ioi_split hc0 (hint_plus.mono_set Ioo_subset_Ioi_self)
      (hint_plus.mono_set (Ioi_subset_Ioi hc0.le))
    rw [hFunc_def, hsub1, hsub2, hsplit_log4]; linarith [hsplit_plus]
  have htot := hlim1.add (hlim2.const_mul 2)
  rw [show (∫ τ in Ioo (0 : ℝ) c, Real.log |1 - τ ^ 2| / τ ^ (1 + 2 * s)) +
      2 * ((1 / 2 : ℝ) * ∫ τ in Ioi (0 : ℝ), Real.log (1 + τ ^ 2) / τ ^ (1 + 2 * s)) =
      (1 / 2 : ℝ) * hFunc (c ^ 2) s by linarith [hcomb]] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  rw [interiorSignFunc_def, add_div, mul_div_assoc, ← integral_div, ← integral_div]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  · congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Right-hand limit at `α = 0⁺`: `interiorSignFunc s c α → 0` as `α → 0⁺` for `s ∈ (1/2, 1)`
and `c > 1`. -/
theorem tendsto_interiorSignFunc_zero {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 1 < c) :
    Tendsto (interiorSignFunc s c) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul := (tendsto_interiorSignFunc_div_alpha hs hc).mul hid
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  exact div_mul_cancel₀ _ hα.ne'

/-- Exact evaluation of `interiorSignFunc s c 1` for `s ∈ (1/2, 1)` and `c > 1`, including the
positive contribution on `(1, c)` from `|1 + τ| + |1 - τ| - 2 = 2 * (τ - 1)`. -/
theorem interiorSignFunc_one_eq {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 1 < c) :
    interiorSignFunc s c 1 =
      (∫ τ in Ioo 1 c, 2 * (τ - 1) / τ ^ (1 + 2 * s)) +
        2 * ∫ τ in Ioi (0 : ℝ), (Real.sqrt (1 + τ ^ 2) - 1) / τ ^ (1 + 2 * s) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hint1 := integrableOn_interiorSignFunc_first (α := 1) hs0 hs.2 (zero_lt_one.trans hc)
    zero_lt_one
  rw [interiorSignFunc_def,
    setIntegral_Ioo_split zero_lt_one hc (hint1.mono_set (Ioo_subset_Ioo_right hc.le))
      (hint1.mono_set (Ioo_subset_Ioo_left zero_le_one))]
  have h01 : ∫ τ in Ioo (0 : ℝ) 1,
      (|1 + τ| ^ (1 : ℝ) + |1 - τ| ^ (1 : ℝ) - 2) / τ ^ (1 + 2 * s) = 0 := by
    have heq : EqOn (fun τ : ℝ ↦ (|1 + τ| ^ (1 : ℝ) + |1 - τ| ^ (1 : ℝ) - 2) / τ ^ (1 + 2 * s))
        (fun _ ↦ 0) (Ioo 0 1) := fun τ hτ ↦ by
      dsimp only
      rw [Real.rpow_one, Real.rpow_one, abs_of_pos (by linarith [hτ.1]),
        abs_of_pos (by linarith [hτ.2])]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_zero]
  have h1c : ∫ τ in Ioo 1 c,
      (|1 + τ| ^ (1 : ℝ) + |1 - τ| ^ (1 : ℝ) - 2) / τ ^ (1 + 2 * s) =
      ∫ τ in Ioo 1 c, 2 * (τ - 1) / τ ^ (1 + 2 * s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [Real.rpow_one, Real.rpow_one, abs_of_pos (by linarith [hτ.1]),
      abs_sub_comm, abs_of_pos (by linarith [hτ.1])]
    ring
  have hsecond : ∫ τ in Ioi (0 : ℝ), ((1 + τ ^ 2) ^ ((1 : ℝ) / 2) - 1) / τ ^ (1 + 2 * s) =
      ∫ τ in Ioi (0 : ℝ), (Real.sqrt (1 + τ ^ 2) - 1) / τ ^ (1 + 2 * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [← Real.sqrt_eq_rpow]
  rw [h01, zero_add, h1c, hsecond]

/-- For `s ∈ (1/2, 1)` and `c > 1`, `interiorSignFunc s c 1` strictly exceeds
`2 * ∫ τ in Ioi 0, (√(1 + τ²) - 1) / τ^{1 + 2s}`. -/
theorem interiorSignFunc_one_gt_two_mul_integral {s c : ℝ}
    (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 1 < c) :
    2 * (∫ τ in Ioi (0 : ℝ), (Real.sqrt (1 + τ ^ 2) - 1) / τ ^ (1 + 2 * s)) <
      interiorSignFunc s c 1 := by
  rw [interiorSignFunc_one_eq hs hc]
  have hint : IntegrableOn (fun τ : ℝ ↦ 2 * (τ - 1) / τ ^ (1 + 2 * s)) (Ioo 1 c) := by
    have h1 := (integrableOn_interiorSignFunc_first (α := 1) (by linarith [hs.1]) hs.2
      (zero_lt_one.trans hc) zero_lt_one).mono_set (Ioo_subset_Ioo_left zero_le_one)
    refine h1.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [Real.rpow_one, Real.rpow_one, abs_of_pos (by linarith [hτ.1]),
      abs_sub_comm, abs_of_pos (by linarith [hτ.1])]
    ring
  have hpos : 0 < ∫ τ in Ioo 1 c, 2 * (τ - 1) / τ ^ (1 + 2 * s) :=
    setIntegral_pos_of_pos_on_Ioo hc hint fun τ hτ ↦
      div_pos (by linarith [hτ.1]) (Real.rpow_pos_of_pos (zero_lt_one.trans hτ.1) _)
  linarith

/-- For `s ∈ (1/2, 1)` and `c > 1`, `0 < interiorSignFunc s c 1`. -/
theorem interiorSignFunc_one_pos {s c : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hc : 1 < c) :
    0 < interiorSignFunc s c 1 := by
  have hgt := interiorSignFunc_one_gt_two_mul_integral hs hc
  have hpos : 0 < ∫ τ in Ioi (0 : ℝ), (Real.sqrt (1 + τ ^ 2) - 1) / τ ^ (1 + 2 * s) := by
    have h := integral_interiorSignFunc_second_pos (α := 1) (by linarith [hs.1]) hs.2
      zero_lt_one (by linarith [hs.1])
    have heq : ∫ τ in Ioi (0 : ℝ), ((1 + τ ^ 2) ^ ((1 : ℝ) / 2) - 1) / τ ^ (1 + 2 * s) =
        ∫ τ in Ioi (0 : ℝ), (Real.sqrt (1 + τ ^ 2) - 1) / τ ^ (1 + 2 * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [← Real.sqrt_eq_rpow]
    rwa [heq] at h
  linarith

/-- Concrete counterexample at the standing parameter `c = √2`: for every `s ∈ (1/2, 1)`,
`interiorSignFunc s √2 1` is strictly unequal to
`2 * ∫ τ in Ioi 0, (√(1 + τ²) - 1) / τ^{1 + 2s}`. -/
theorem interiorSignFunc_one_ne_two_mul_integral_sqrt_two :
    ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      interiorSignFunc s (Real.sqrt 2) 1 ≠
        2 * ∫ τ in Ioi (0 : ℝ), (Real.sqrt (1 + τ ^ 2) - 1) / τ ^ (1 + 2 * s) := by
  intro s hs
  have hc : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact (interiorSignFunc_one_gt_two_mul_integral hs hc).ne'

/-- For every `s ∈ (thresholdS0, 1)`, there exists `α ∈ (0, s)` with
`interiorSignFunc s (Real.sqrt 2) α < 0`. -/
theorem exists_alpha_interiorSignFunc_neg {s : ℝ} (hs0 : thresholdS0 < s) (hs1 : s < 1) :
    ∃ α ∈ Ioo (0 : ℝ) s, interiorSignFunc s (Real.sqrt 2) α < 0 := by
  have hs_mem : s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨thresholdS0_mem_Ioo.1.trans hs0, hs1⟩
  have hlim := tendsto_interiorSignFunc_div_alpha hs_mem
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  rw [Real.sq_sqrt (by norm_num)] at hlim
  have hneg : (1 / 2 : ℝ) * hFunc 2 s < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (hFunc_two_neg ⟨hs0, hs1.le⟩)
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), interiorSignFunc s (Real.sqrt 2) α / α < 0 :=
    hlim.eventually (gt_mem_nhds hneg)
  have hmem : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioo (0 : ℝ) s := Ioo_mem_nhdsGT (by linarith [hs_mem.1])
  obtain ⟨α, hα_mem, hα_neg⟩ := (hmem.and hev).exists
  exact ⟨α, hα_mem, by nlinarith [(div_lt_iff₀ hα_mem.1).mp hα_neg]⟩

/-- Canonical Hölder exponent `α(s) ∈ (0, s)` witnessing `interiorSignFunc s √2 α < 0` for
`s ∈ (thresholdS0, 1)`, defaulting to `1/2` outside `(thresholdS0, 1)`. -/
noncomputable def holderExpOf (s : ℝ) : ℝ :=
  if h : thresholdS0 < s ∧ s < 1 then (exists_alpha_interiorSignFunc_neg h.1 h.2).choose else 1 / 2

/-- For `s ∈ (thresholdS0, 1)`, `0 < holderExpOf s`. -/
theorem holderExpOf_pos {s : ℝ} (hs0 : thresholdS0 < s) (hs1 : s < 1) : 0 < holderExpOf s := by
  have h : thresholdS0 < s ∧ s < 1 := ⟨hs0, hs1⟩
  simp only [holderExpOf, h, and_self, ↓reduceDIte]
  exact (exists_alpha_interiorSignFunc_neg hs0 hs1).choose_spec.1.1

/-- For `s ∈ (thresholdS0, 1)`, `holderExpOf s < s`. -/
theorem holderExpOf_lt_s {s : ℝ} (hs0 : thresholdS0 < s) (hs1 : s < 1) : holderExpOf s < s := by
  have h : thresholdS0 < s ∧ s < 1 := ⟨hs0, hs1⟩
  simp only [holderExpOf, h, and_self, ↓reduceDIte]
  exact (exists_alpha_interiorSignFunc_neg hs0 hs1).choose_spec.1.2

/-- For `s ∈ (thresholdS0, 1)`, `holderExpOf s < 1`. -/
theorem holderExpOf_lt_one {s : ℝ} (hs0 : thresholdS0 < s) (hs1 : s < 1) : holderExpOf s < 1 :=
  (holderExpOf_lt_s hs0 hs1).trans hs1

/-- For `s ∈ (thresholdS0, 1)`, `interiorSignFunc s (Real.sqrt 2) (holderExpOf s) < 0`. -/
theorem interiorSignFunc_holderExpOf_neg {s : ℝ} (hs0 : thresholdS0 < s) (hs1 : s < 1) :
    interiorSignFunc s (Real.sqrt 2) (holderExpOf s) < 0 := by
  have h : thresholdS0 < s ∧ s < 1 := ⟨hs0, hs1⟩
  simp only [holderExpOf, h, and_self, ↓reduceDIte]
  exact (exists_alpha_interiorSignFunc_neg hs0 hs1).choose_spec.2

end Papers.arxiv_2310_11111
