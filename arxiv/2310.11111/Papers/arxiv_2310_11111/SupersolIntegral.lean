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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Radial Supersolution Kernel Integral

Establishes integrability of the radial supersolution kernel integral `supersolIntegral s ε` and
the existence of strictly negative values `supersolIntegral s ε < 0` for small `ε ∈ (0, 1)` when
`s ∈ (0, 1)`.

## Main declarations

* `supersolIntegral`, `supersolIntegral_def`, `integrableOn_supersolIntegral_first`,
  `integrableOn_supersolIntegral_second`, `exists_eps_supersolIntegral_neg`.

## Source correspondence

* `main.tex`: Section 5 (lines 859–864).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_11111

/-! ### Elementary Inequalities, Integrability & Improper FTC Helpers -/

private lemma exp_sub_one_le_mul_exp {y : ℝ} : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma one_sub_exp_neg_le {y : ℝ} : 1 - Real.exp (-y) ≤ y := by
  linarith [Real.add_one_le_exp (-y)]

private lemma abs_rpow_sub_one_div_le {x α b : ℝ} (hx : 0 < x) (hα0 : 0 < α) (hαb : α ≤ b) :
    |(x ^ α - 1) / α| ≤ max 1 (x ^ b) * |Real.log x| := by
  rw [abs_div, abs_of_pos hα0, div_le_iff₀ hα0]
  have hxα : x ^ α = Real.exp (α * Real.log x) := by rw [Real.rpow_def_of_pos hx, mul_comm]
  rw [hxα]
  rcases le_or_gt 1 x with hx1 | hx1
  · have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h2 : Real.exp (α * Real.log x) ≤ x ^ b := by
      rw [← hxα]; exact Real.rpow_le_rpow_of_exponent_le hx1 hαb
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα0.le hlog))),
      abs_of_nonneg hlog]
    calc Real.exp (α * Real.log x) - 1
        ≤ α * Real.log x * Real.exp (α * Real.log x) := exp_sub_one_le_mul_exp
      _ ≤ α * Real.log x * max 1 (x ^ b) :=
          mul_le_mul_of_nonneg_left (h2.trans (le_max_right _ _)) (mul_nonneg hα0.le hlog)
      _ = max 1 (x ^ b) * Real.log x * α := by ring
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1.le
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      hα0.le hlog))), neg_sub, abs_of_nonpos hlog]
    have h1 : 1 - Real.exp (-(α * (-Real.log x))) ≤ α * (-Real.log x) := one_sub_exp_neg_le
    rw [show -(α * -Real.log x) = α * Real.log x by ring] at h1
    nlinarith [le_max_left (1 : ℝ) (x ^ b), mul_nonneg hα0.le (neg_nonneg.mpr hlog)]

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

private lemma integrableOn_Ioo_abs_one_sub_rpow {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ |1 - t| ^ p) (Ioo (1 / 2) 2) := by
  refine integrableOn_Ioo_split (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two ?_ ?_
  · have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ p) volume (1 / 2) 1 := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1 / 2) (b := 0) hp).comp_sub_left 1
      norm_num at h; exact h
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h1).congr_fun
      (fun t ht ↦ by dsimp only; rw [abs_of_pos (by linarith [ht.2])]) measurableSet_Ioo
  · have h2 : IntervalIntegrable (fun t : ℝ ↦ (t - 1) ^ p) volume 1 2 := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp).comp_sub_right 1
      norm_num at h; exact h
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le one_le_two).mp h2).congr_fun
      (fun t ht ↦ by dsimp only; rw [abs_sub_comm, abs_of_pos (by linarith [ht.1])])
      measurableSet_Ioo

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

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [Real.zero_rpow hp.ne'] using h

private lemma tendsto_rpow_sub_one_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α : ℝ ↦ (x ^ α - 1) / α) (𝓝[>] 0) (𝓝 (Real.log x)) := by
  have hd : HasDerivAt (fun α : ℝ ↦ x ^ α) (Real.log x) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_rpow hx
  simpa [Real.rpow_zero, div_eq_inv_mul] using hd.tendsto_slope_zero_right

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

/-! ### Radial Supersolution Integral `supersolIntegral` -/

/-- The radial supersolution kernel integral
`c(ε) = ∫_{0}^{∞} ((1 + t)^{-ε} + |1 - t|^{-ε} - 2) / t^{1 + 2s} dt
  + 2 ∫_{0}^{∞} ((1 + t²)^{-ε/2} - 1) / t^{1 + 2s} dt`. -/
noncomputable def supersolIntegral (s ε : ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) +
    2 * ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)

/-- Definitional unfolding lemma for `supersolIntegral`. -/
theorem supersolIntegral_def (s ε : ℝ) :
    supersolIntegral s ε =
      (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) +
        2 * ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s) := by
  rfl

/-- Integrability of the first term in `supersolIntegral s ε` on `(0, ∞)` for `s, ε ∈ (0, 1)`. -/
theorem integrableOn_supersolIntegral_first {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    IntegrableOn (fun t : ℝ ↦ ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s)) (Ioi 0) := by
  refine integrableOn_Ioi_split (by norm_num : (0 : ℝ) < 1 / 2) ?_
    (integrableOn_Ioi_split (by norm_num : (1 / 2 : ℝ) < 2) ?_ ?_)
  · set M : ℝ := |(-ε) * (-ε - 1)| *
      (max 1 ((3 / 2 : ℝ) ^ (-ε - 2)) + max 1 ((1 / 2 : ℝ) ^ (-ε - 2)))
    refine ((integrableOn_Ioo_rpow (by norm_num : (0 : ℝ) < 1 / 2) (p := 1 - 2 * s)
      (by linarith)).const_mul M).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
      abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
    calc |(1 + t) ^ (-ε) + (1 - t) ^ (-ε) - 2| / t ^ (1 + 2 * s) ≤ M * t ^ 2 / t ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (abs_rpow_symm_second_diff_le ht.1.le ht.2.le)
            (Real.rpow_nonneg ht.1.le _)
      _ = M * t ^ (1 - 2 * s) := by
          rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub ht.1]; ring_nf
  · have hdom : IntegrableOn (fun t : ℝ ↦ (3 + |1 - t| ^ (-ε)) / (1 / 2 : ℝ) ^ (1 + 2 * s))
        (Ioo (1 / 2) 2) :=
      ((integrableOn_const (C := (3 : ℝ)) (hs := measure_Ioo_lt_top.ne)).fun_add
        (integrableOn_Ioo_abs_one_sub_rpow (p := -ε) (by linarith))).div_const _
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)]
    have h1 : (1 + t) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
    have hnum : |(1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2| ≤ 3 + |1 - t| ^ (-ε) := by
      have hp1 : 0 ≤ (1 + t) ^ (-ε) := Real.rpow_nonneg (by linarith [ht.1]) _
      have hp2 : 0 ≤ |1 - t| ^ (-ε) := Real.rpow_nonneg (abs_nonneg _) _
      rw [abs_le]; constructor <;> linarith
    exact div_le_div₀ (by positivity) hnum (by positivity)
      (Real.rpow_le_rpow (by norm_num) ht.1.le (by linarith))
  · have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / t ^ (1 + 2 * s))
        (volume.restrict (Ioi 2)) :=
      Measurable.aestronglyMeasurable <|
        ((((measurable_const.add measurable_id).pow_const (-ε)).add
          ((measurable_const.sub measurable_id).norm.pow_const (-ε))).sub
          measurable_const).div (measurable_id.pow_const (1 + 2 * s))
    refine ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith) two_pos).const_mul
      4).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _), div_eq_mul_inv,
      ← Real.rpow_neg ht0.le]
    have h1 : (1 + t) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h2 : |1 - t| ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith) (by linarith)
    have hnum : |(1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2| ≤ 4 := by
      have hp1 : 0 ≤ (1 + t) ^ (-ε) := Real.rpow_nonneg (by linarith) _
      have hp2 : 0 ≤ |1 - t| ^ (-ε) := Real.rpow_nonneg (abs_nonneg _) _
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg ht0.le _)

/-- Integrability of the second term in `supersolIntegral s ε` on `(0, ∞)` for `s ∈ (0, 1)` and
`ε > 0`. -/
theorem integrableOn_supersolIntegral_second {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ ((1 + t ^ 2) ^ (-ε / 2) - 1) / t ^ (1 + 2 * s)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (ε / 2) * (Real.log (1 + t ^ 2) / t ^ (1 + 2 * s)))
      (Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ (ε / 2) *
        ((1 + t ^ 2) ^ (0 : ℝ) * Real.log (1 + t ^ 2) / t ^ (1 + 2 * s))) (Ioi 0) :=
      (integrableOn_Ioi_one_add_sq_rpow_mul_log_div (r := 0) (p := 1 + 2 * s) le_rfl
        (by linarith) (by linarith)).const_mul (ε / 2)
    exact h0.congr_fun (fun t _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul]) measurableSet_Ioi
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _),
    abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))),
    neg_sub, show (1 + t ^ 2) ^ (-ε / 2) = Real.exp (-((ε / 2) * Real.log (1 + t ^ 2))) by
      rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring]
  calc (1 - Real.exp (-((ε / 2) * Real.log (1 + t ^ 2)))) / t ^ (1 + 2 * s)
      ≤ ((ε / 2) * Real.log (1 + t ^ 2)) / t ^ (1 + 2 * s) :=
        div_le_div_of_nonneg_right one_sub_exp_neg_le (Real.rpow_nonneg ht.le _)
    _ = (ε / 2) * (Real.log (1 + t ^ 2) / t ^ (1 + 2 * s)) := by ring

private lemma integral_Ioo_log_abs_one_sub_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < ∫ w in Ioi (0 : ℝ), Real.log |1 - w| / w ^ (1 + p) := by
  -- Integrability on (0, 1) and (1, ∞)
  have hI01_int : IntegrableOn (fun v : ℝ ↦ Real.log (1 - v) / v ^ (1 + p)) (Ioo 0 1) := by
    refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ?_ ?_
    · refine ((integrableOn_Ioo_rpow (by norm_num : (0 : ℝ) < 1 / 2) (p := -p)
        (by linarith)).const_mul 2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hv.1 _)]
      calc |Real.log (1 - v)| / v ^ (1 + p) ≤ 2 * v / v ^ (1 + p) :=
            div_le_div_of_nonneg_right (abs_log_one_sub_le hv.1.le hv.2.le)
              (Real.rpow_nonneg hv.1.le _)
        _ = 2 * v ^ (-p) := by
            rw [Real.rpow_add hv.1, Real.rpow_one, Real.rpow_neg hv.1.le]
            field_simp [hv.1.ne']
    · refine ((integrableOn_Ioo_abs_log_one_sub (a := 1 / 2) (b := 1) (by norm_num)).div_const
        ((1 / 2 : ℝ) ^ (1 + p))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hv.1]) _),
        abs_of_pos (by linarith [hv.2] : 0 < 1 - v)]
      exact div_le_div₀ (abs_nonneg _) le_rfl (by positivity)
        (Real.rpow_le_rpow (by norm_num) hv.1.le (by linarith))
  have hlogv_int : IntegrableOn (fun v : ℝ ↦ (-Real.log v) * v ^ (p - 1)) (Ioo 0 1) := by
    refine ((integrableOn_Ioo_rpow zero_lt_one (p := p / 2 - 1) (by linarith)).const_mul
      (2 / p)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hv.1.le
      hv.2.le)) (Real.rpow_nonneg hv.1.le _))]
    have hlog := log_le_rpow_div (inv_pos.mpr hv.1) (by linarith : 0 < p / 2)
    rw [Real.log_inv, Real.inv_rpow hv.1.le, ← Real.rpow_neg hv.1.le] at hlog
    calc (-Real.log v) * v ^ (p - 1) ≤ (v ^ (-(p / 2)) / (p / 2)) * v ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hv.1.le _)
      _ = (2 / p) * v ^ (p / 2 - 1) := by
          rw [show (v ^ (-(p / 2)) / (p / 2)) * v ^ (p - 1) =
            (2 / p) * (v ^ (-(p / 2)) * v ^ (p - 1)) by ring, ← Real.rpow_add hv.1]; ring_nf
  have hlog1v_int : IntegrableOn (fun v : ℝ ↦ Real.log (1 - v) * v ^ (p - 1)) (Ioo 0 1) := by
    refine integrableOn_Ioo_split (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ?_ ?_
    · refine ((integrableOn_Ioo_rpow (by norm_num : (0 : ℝ) < 1 / 2) (p := p)
        (by linarith)).const_mul 2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv.1 _)]
      calc |Real.log (1 - v)| * v ^ (p - 1) ≤ 2 * v * v ^ (p - 1) :=
            mul_le_mul_of_nonneg_right (abs_log_one_sub_le hv.1.le hv.2.le)
              (Real.rpow_nonneg hv.1.le _)
        _ = 2 * v ^ p := by rw [Real.rpow_sub hv.1, Real.rpow_one]; field_simp [hv.1.ne']
    · refine ((integrableOn_Ioo_abs_log_one_sub (a := 1 / 2) (b := 1) (by norm_num)).const_mul
        ((1 / 2 : ℝ) ^ (p - 1))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hv.1]) _),
        abs_of_pos (by linarith [hv.2] : 0 < 1 - v), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num) hv.1.le
        (by linarith)) (abs_nonneg _)
  -- Substitute w = 1/v on (1, ∞)
  have hinv_sub : ∫ w in Ioi (1 : ℝ), Real.log |1 - w| / w ^ (1 + p) =
      ∫ v in Ioo (0 : ℝ) 1, ((-Real.log v) * v ^ (p - 1) + Real.log (1 - v) * v ^ (p - 1)) := by
    have him : (fun v : ℝ ↦ v⁻¹) '' Ioo 0 1 = Ioi 1 := by
      ext w; simp only [mem_image, mem_Ioo, mem_Ioi]; constructor
      · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩; exact (one_lt_inv₀ hv0).mpr hv1
      · intro hw; exact ⟨w⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hw), inv_lt_one_of_one_lt₀ hw⟩,
          inv_inv w⟩
    have hd : ∀ v ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(v ^ 2)⁻¹) (Ioo 0 1) v := fun v hv ↦
      (hasDerivAt_inv hv.1.ne').hasDerivWithinAt
    rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
      (fun x _ y _ h ↦ inv_injective h)]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hv.1)),
      abs_sub_comm, abs_of_pos (sub_pos.mpr ((one_lt_inv₀ hv.1).mpr hv.2)),
      show v⁻¹ - 1 = (1 - v) / v by field_simp [hv.1.ne'],
      Real.log_div (by linarith [hv.2]) hv.1.ne', Real.inv_rpow hv.1.le, div_inv_eq_mul]
    have hpow : (v ^ 2)⁻¹ * v ^ (1 + p) = v ^ (p - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_neg hv.1.le, ← Real.rpow_add hv.1]; congr 1; ring
    calc (v ^ 2)⁻¹ * ((Real.log (1 - v) - Real.log v) * v ^ (1 + p))
        = (Real.log (1 - v) - Real.log v) * ((v ^ 2)⁻¹ * v ^ (1 + p)) := by ring
      _ = (-Real.log v) * v ^ (p - 1) + Real.log (1 - v) * v ^ (p - 1) := by rw [hpow]; ring
  -- Evaluate ∫₀¹ (-log v) * v^(p - 1) dv = 1 / p² via FTC
  have hlog_eval : ∫ v in Ioo (0 : ℝ) 1, (-Real.log v) * v ^ (p - 1) = 1 / p ^ 2 := by
    let F : ℝ → ℝ := fun v ↦ v ^ p * (1 / p ^ 2 - Real.log v / p)
    have hF_d : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt F ((-Real.log v) * v ^ (p - 1)) v := fun v hv ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * v ^ (p - 1)) v := by
        simpa [one_mul] using (hasDerivAt_id' v).rpow_const (p := p) (Or.inl hv.1.ne')
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 / p ^ 2 - Real.log x / p) (-(v⁻¹ / p)) v := by
        convert ((Real.hasDerivAt_log hv.1.ne').div_const p).const_sub (1 / p ^ 2) using 1
      convert hd1.fun_mul hd2 using 1
      rw [Real.rpow_sub hv.1, Real.rpow_one]
      have hv' : v ≠ 0 := hv.1.ne'; have hp' : p ≠ 0 := hp0.ne'; field_simp; ring
    have hF_0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have h1 := (tendsto_rpow_nhdsGT_zero hp0).mul_const (1 / p ^ 2)
      have h2 := (tendsto_log_mul_rpow_nhdsGT_zero hp0).div_const p
      rw [zero_mul] at h1; rw [zero_div] at h2
      have hsub := h1.sub h2; rw [sub_zero] at hsub
      exact hsub.congr fun v ↦ by dsimp [F]; ring
    have hF_1 : Tendsto F (𝓝[<] 1) (𝓝 (1 / p ^ 2)) := by
      have hc' : ContinuousAt F 1 :=
        (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul
          (continuousAt_const.sub ((continuousAt_id.log one_ne_zero).div_const p))
      simpa [F, Real.one_rpow, Real.log_one] using hc'.tendsto.mono_left nhdsWithin_le_nhds
    simpa using integral_Ioo_of_hasDerivAt_of_tendsto zero_lt_one hF_d hlogv_int hF_0 hF_1
  -- Bound ∫₀¹ (-log(1 - v)) * (v^(-1-p) + v^(p-1)) dv ≤ 4 via partial sums + DCT
  have hsum_bd : ∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) * (v ^ (-1 - p) + v ^ (p - 1)) ≤ 4 := by
    let S : ℕ → ℝ → ℝ := fun N v ↦ (∑ k ∈ Finset.range N, v ^ (k + 1) / (k + 1 : ℝ)) *
      (v ^ (-1 - p) + v ^ (p - 1))
    have hS_le : ∀ N, ∀ v ∈ Ioo (0 : ℝ) 1,
        0 ≤ S N v ∧ S N v ≤ (-Real.log (1 - v)) * (v ^ (-1 - p) + v ^ (p - 1)) := by
      intro N v hv
      have hneg := Real.hasSum_pow_div_log_of_abs_lt_one (x := v)
        (by rw [abs_of_pos hv.1]; exact hv.2)
      have hle : ∑ k ∈ Finset.range N, v ^ (k + 1) / (k + 1 : ℝ) ≤ -Real.log (1 - v) := by
        refine ge_of_tendsto hneg.tendsto_sum_nat ((eventually_ge_atTop N).mono fun M hMN ↦ ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
          fun k _ _ ↦ div_nonneg (pow_nonneg hv.1.le _) (by positivity)
      have hnonneg : 0 ≤ ∑ k ∈ Finset.range N, v ^ (k + 1) / (k + 1 : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hv.1.le _) (by positivity)
      have hwt : 0 ≤ v ^ (-1 - p) + v ^ (p - 1) :=
        add_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg hv.1.le _)
      exact ⟨mul_nonneg hnonneg hwt, mul_le_mul_of_nonneg_right hle hwt⟩
    have hdom_int : IntegrableOn (fun v : ℝ ↦ (-Real.log (1 - v)) * (v ^ (-1 - p) + v ^ (p - 1)))
        (Ioo 0 1) := by
      have h1 : IntegrableOn (fun v : ℝ ↦ -(Real.log (1 - v) / v ^ (1 + p))) (Ioo 0 1) :=
        hI01_int.fun_neg
      have h2 : IntegrableOn (fun v : ℝ ↦ -(Real.log (1 - v) * v ^ (p - 1))) (Ioo 0 1) :=
        hlog1v_int.fun_neg
      exact (h1.fun_add h2).congr_fun (fun v hv ↦ by
        dsimp only; rw [div_eq_mul_inv, ← Real.rpow_neg hv.1.le,
          show -(1 + p) = -1 - p by ring]; ring) measurableSet_Ioo
    have hS_lim : Tendsto (fun N ↦ ∫ v in Ioo (0 : ℝ) 1, S N v) atTop
        (𝓝 (∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) * (v ^ (-1 - p) + v ^ (p - 1)))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun v ↦ (-Real.log (1 - v)) * (v ^ (-1 - p) + v ^ (p - 1)))
        (fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) hdom_int ?_ ?_
      · intro N
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        rw [Real.norm_eq_abs, abs_of_nonneg (hS_le N v hv).1]
        exact (hS_le N v hv).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact (Real.hasSum_pow_div_log_of_abs_lt_one (x := v)
          (by rw [abs_of_pos hv.1]; exact hv.2)).tendsto_sum_nat.mul_const _
    refine le_of_tendsto hS_lim (Eventually.of_forall fun N ↦ ?_)
    have hrpow_eval : ∀ r : ℝ, -1 < r → ∫ v in Ioo (0 : ℝ) 1, v ^ r = 1 / (r + 1) := fun r hr ↦ by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    have hterm_int : ∀ k : ℕ, IntegrableOn
        (fun v : ℝ ↦ (v ^ (k + 1) / (k + 1 : ℝ)) * (v ^ (-1 - p) + v ^ (p - 1))) (Ioo 0 1) := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ha := integrableOn_Ioo_rpow zero_lt_one (p := (k : ℝ) - p) (by linarith)
      have hb := integrableOn_Ioo_rpow zero_lt_one (p := (k : ℝ) + p) (by linarith)
      have hdiv : IntegrableOn (fun v : ℝ ↦ (v ^ ((k : ℝ) - p) + v ^ ((k : ℝ) + p)) / (k + 1 : ℝ))
          (Ioo 0 1) := (ha.fun_add hb).div_const (k + 1 : ℝ)
      exact hdiv.congr_fun (fun v hv ↦ by
        dsimp only
        have h1 : v ^ (k + 1) * v ^ (-1 - p) = v ^ ((k : ℝ) - p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hv.1]; push_cast; congr 1; ring
        have h2 : v ^ (k + 1) * v ^ (p - 1) = v ^ ((k : ℝ) + p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hv.1]; push_cast; congr 1; ring
        rw [div_mul_eq_mul_div, mul_add, h1, h2]) measurableSet_Ioo
    have hS_eq : ∀ n : ℕ, ∫ v in Ioo (0 : ℝ) 1, S n v =
        ∑ k ∈ Finset.range n, 2 / (((k + 1 : ℝ)) ^ 2 - p ^ 2) := by
      intro n; induction n with
      | zero => simp [S]
      | succ n ih =>
        have hS_int : IntegrableOn (S n) (Ioo 0 1) := by
          refine hdom_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          rw [Real.norm_eq_abs, abs_of_nonneg (hS_le n v hv).1]; exact (hS_le n v hv).2
        have hsplit : ∫ v in Ioo (0 : ℝ) 1, S (n + 1) v =
            (∫ v in Ioo (0 : ℝ) 1, S n v) +
              ∫ v in Ioo (0 : ℝ) 1,
                (v ^ (n + 1) / (n + 1 : ℝ)) * (v ^ (-1 - p) + v ^ (p - 1)) := by
          rw [← integral_add hS_int (hterm_int n)]
          exact setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by
            dsimp [S]; rw [Finset.sum_range_succ, add_mul]
        rw [hsplit, ih, Finset.sum_range_succ]
        congr 1
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have ha := integrableOn_Ioo_rpow zero_lt_one (p := (n : ℝ) - p) (by linarith)
        have hb := integrableOn_Ioo_rpow zero_lt_one (p := (n : ℝ) + p) (by linarith)
        have h1 : ∫ v in Ioo (0 : ℝ) 1,
              (v ^ (n + 1) / (n + 1 : ℝ)) * (v ^ (-1 - p) + v ^ (p - 1)) =
            ((∫ v in Ioo (0 : ℝ) 1, v ^ ((n : ℝ) - p)) +
              ∫ v in Ioo (0 : ℝ) 1, v ^ ((n : ℝ) + p)) / (n + 1 : ℝ) := by
          rw [← integral_add ha hb, ← integral_div]
          refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
          have hp1 : v ^ (n + 1) * v ^ (-1 - p) = v ^ ((n : ℝ) - p) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hv.1]; push_cast; congr 1; ring
          have hp2 : v ^ (n + 1) * v ^ (p - 1) = v ^ ((n : ℝ) + p) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hv.1]; push_cast; congr 1; ring
          rw [div_mul_eq_mul_div, mul_add, hp1, hp2]
        rw [h1, hrpow_eval ((n : ℝ) - p) (by linarith), hrpow_eval ((n : ℝ) + p) (by linarith)]
        have h1' : (n : ℝ) + 1 ≠ 0 := by positivity
        have h2' : (n : ℝ) - p + 1 ≠ 0 := by linarith
        have h3' : (n : ℝ) + p + 1 ≠ 0 := by linarith
        have h4' : ((n : ℝ) + 1) ^ 2 - p ^ 2 ≠ 0 := by nlinarith
        field_simp; ring
    rw [hS_eq N]
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n,
        2 * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 3 / 2)) = 4 - 2 / ((n : ℝ) + 1 / 2) := by
      intro n; induction n with
      | zero => simp; norm_num
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hle_sum : ∑ k ∈ Finset.range N, 2 / (((k + 1 : ℝ)) ^ 2 - p ^ 2) ≤
        ∑ k ∈ Finset.range N, 2 * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 3 / 2)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have heq : 2 * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 3 / 2)) =
          2 / (((k + 1 : ℝ)) ^ 2 - (1 / 2 : ℝ) ^ 2) := by
        have h1 : (k : ℝ) + 1 / 2 ≠ 0 := by linarith
        have h2 : (k : ℝ) + 3 / 2 ≠ 0 := by linarith
        rw [div_sub_div _ _ h1 h2, ← mul_div_assoc]
        congr 1 <;> ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
    have hpos_rem : 0 < 2 / ((N : ℝ) + 1 / 2) := div_pos two_pos (by positivity)
    linarith [htele N]
  -- Combine (0, 1) and (1, ∞) into J(p) > 0
  have hI01_abs : IntegrableOn (fun w : ℝ ↦ Real.log |1 - w| / w ^ (1 + p)) (Ioo 0 1) :=
    hI01_int.congr_fun (fun w hw ↦ by dsimp only; rw [abs_of_pos (by linarith [hw.2])])
      measurableSet_Ioo
  have hI1inf_int : IntegrableOn (fun w : ℝ ↦ Real.log |1 - w| / w ^ (1 + p)) (Ioi 1) := by
    refine ((integrableOn_Ioo_abs_log_one_sub (a := 1) (b := 2) one_le_two).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hw.1) _)]
        exact div_le_self (abs_nonneg _) (Real.one_le_rpow hw.1.le (by linarith))) |>
      fun h12 ↦ integrableOn_Ioi_split one_lt_two h12 ?_)
    have hdom : IntegrableOn (fun w : ℝ ↦ Real.log (1 + w) * w ^ (-(1 + p))) (Ioi 2) := by
      simpa only [pow_one] using integrableOn_Ioi_log_pow_mul_rpow one_lt_two (by linarith) 1
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 2 < w)
    have hw0 : 0 < w := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hw0 _), div_eq_mul_inv,
      ← Real.rpow_neg hw0.le, abs_sub_comm, abs_of_pos (by linarith : 0 < w - 1),
      abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
      (Real.rpow_nonneg hw0.le _)
  rw [setIntegral_Ioi_split zero_lt_one hI01_abs hI1inf_int, hinv_sub,
    integral_add hlogv_int hlog1v_int, hlog_eval]
  have hcomb_neg : (∫ w in Ioo (0 : ℝ) 1, Real.log |1 - w| / w ^ (1 + p)) +
      ∫ v in Ioo (0 : ℝ) 1, Real.log (1 - v) * v ^ (p - 1) =
      -(∫ v in Ioo (0 : ℝ) 1, (-Real.log (1 - v)) * (v ^ (-1 - p) + v ^ (p - 1))) := by
    rw [← integral_neg, ← integral_add hI01_abs hlog1v_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [abs_of_pos (by linarith [hv.2]), div_eq_mul_inv, ← Real.rpow_neg hv.1.le,
      show -(1 + p) = -1 - p by ring]; ring
  have hgt4 : (4 : ℝ) < 1 / p ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hp0)]; nlinarith
  linarith [hcomb_neg, hsum_bd]

/-- For every `s ∈ (0, 1)`, there exists `ε ∈ (0, 1)` such that `supersolIntegral s ε < 0`. -/
theorem exists_eps_supersolIntegral_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, supersolIntegral s ε < 0 := by
  -- Step 1: DCT limit of supersolIntegral s ε / ε as ε → 0⁺
  have hbound_symm : ∀ {ε t : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 ≤ t → t ≤ 1 / 2 →
      |((1 + t) ^ (-ε) + (1 - t) ^ (-ε) - 2) / ε| ≤ 20 * t ^ 2 := by
    intro ε t hε0 hε1 ht0 ht1
    rw [abs_div, abs_of_pos hε0, div_le_iff₀ hε0]
    have h := abs_rpow_symm_second_diff_le (α := -ε) ht0 ht1
    have h1 : |(-ε) * (-ε - 1)| ≤ (3 / 2 : ℝ) * ε := by
      rw [abs_mul, abs_neg, abs_of_pos hε0, abs_of_nonpos (by linarith)]; nlinarith
    have h2 : max 1 ((3 / 2 : ℝ) ^ (-ε - 2)) ≤ 1 :=
      max_le le_rfl (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    have h3 : max 1 ((1 / 2 : ℝ) ^ (-ε - 2)) ≤ 8 := by
      refine max_le (by norm_num) ?_
      calc (1 / 2 : ℝ) ^ (-ε - 2) ≤ (1 / 2 : ℝ) ^ (-3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 8 := by norm_num
    have hM : |(-ε) * (-ε - 1)| *
        (max 1 ((3 / 2 : ℝ) ^ (-ε - 2)) + max 1 ((1 / 2 : ℝ) ^ (-ε - 2))) ≤ 14 * ε := by
      nlinarith [abs_nonneg ((-ε) * (-ε - 1))]
    nlinarith [sq_nonneg t]
  have hbound_neg : ∀ {x ε : ℝ}, 0 < x → 0 < ε → ε ≤ 1 / 2 →
      |(x ^ (-ε) - 1) / ε| ≤ max 1 (x ^ (-(1 / 2 : ℝ))) * |Real.log x| := by
    intro x ε hx hε0 hε1
    have h := abs_rpow_sub_one_div_le (x := x⁻¹) (inv_pos.mpr hx) hε0 hε1
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      Real.log_inv, abs_neg] at h
    exact h
  have hlim1 : Tendsto (fun ε : ℝ ↦
      ∫ t in Ioi (0 : ℝ), (((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / ε) / t ^ (1 + 2 * s))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), -(Real.log |1 - t ^ 2| / t ^ (1 + 2 * s)))) := by
    let g1 : ℝ → ℝ := fun t ↦
      if t ≤ 1 / 2 then 20 * t ^ (1 - 2 * s)
      else if t ≤ 2 then
        (Real.log 3 + |1 - t| ^ (-(1 / 2 : ℝ)) * |Real.log (|1 - t|)|) / (1 / 2 : ℝ) ^ (1 + 2 * s)
      else 2 * (Real.log (1 + t) * t ^ (-(1 + 2 * s)))
    have hg1_int : IntegrableOn g1 (Ioi (0 : ℝ)) := by
      refine integrableOn_Ioi_split (by norm_num : (0 : ℝ) < 1 / 2) ?_
        (integrableOn_Ioi_split (by norm_num : (1 / 2 : ℝ) < 2) ?_ ?_)
      · have h0 : IntegrableOn (fun t : ℝ ↦ 20 * t ^ (1 - 2 * s)) (Ioo (0 : ℝ) (1 / 2)) :=
          (integrableOn_Ioo_rpow (by norm_num : (0 : ℝ) < 1 / 2) (p := 1 - 2 * s)
            (by linarith)).const_mul 20
        exact h0.congr_fun (fun t ht ↦ by simp only [g1, ht.2.le, ↓reduceIte]) measurableSet_Ioo
      · have hmid : IntegrableOn (fun t : ℝ ↦ |1 - t| ^ (-(1 / 2 : ℝ)) * |Real.log (|1 - t|)|)
            (Ioo (1 / 2) 2) := by
          refine ((integrableOn_Ioo_abs_one_sub_rpow (p := -(3 / 4 : ℝ)) (by norm_num)).const_mul
            4).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          have hae : ∀ᵐ t ∂volume.restrict (Ioo (1 / 2 : ℝ) 2), t ≠ 1 := by
            rw [ae_restrict_iff' measurableSet_Ioo]
            exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with t ht hne
          have h1m : 0 < |1 - t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
          have hle1 : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (Real.rpow_nonneg h1m.le _) (abs_nonneg _)),
            abs_of_nonpos (Real.log_nonpos h1m.le hle1)]
          have hlog := log_le_rpow_div (inv_pos.mpr h1m) (by norm_num : (0 : ℝ) < 1 / 4)
          rw [Real.log_inv, Real.inv_rpow h1m.le, ← Real.rpow_neg h1m.le] at hlog
          calc |1 - t| ^ (-(1 / 2 : ℝ)) * -Real.log (|1 - t|)
              ≤ |1 - t| ^ (-(1 / 2 : ℝ)) * (|1 - t| ^ (-(1 / 4 : ℝ)) / (1 / 4)) :=
                mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg h1m.le _)
            _ = 4 * |1 - t| ^ (-(3 / 4 : ℝ)) := by
                rw [show |1 - t| ^ (-(1 / 2 : ℝ)) * (|1 - t| ^ (-(1 / 4 : ℝ)) / (1 / 4)) =
                  4 * (|1 - t| ^ (-(1 / 2 : ℝ)) * |1 - t| ^ (-(1 / 4 : ℝ))) by ring,
                  ← Real.rpow_add h1m]; norm_num
        have hdom : IntegrableOn (fun t : ℝ ↦ (Real.log 3 +
            |1 - t| ^ (-(1 / 2 : ℝ)) * |Real.log (|1 - t|)|) / (1 / 2 : ℝ) ^ (1 + 2 * s))
            (Ioo (1 / 2) 2) :=
          ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).fun_add hmid).div_const _
        exact hdom.congr_fun (fun t ht ↦ by
          simp only [g1, not_le.mpr ht.1, ht.2.le, ↓reduceIte]) measurableSet_Ioo
      · have h0 : IntegrableOn (fun t : ℝ ↦ 2 * (Real.log (1 + t) ^ 1 * t ^ (-(1 + 2 * s))))
            (Ioi 2) :=
          (integrableOn_Ioi_log_pow_mul_rpow one_lt_two (p := -(1 + 2 * s))
            (by linarith) 1).const_mul 2
        have hdom : IntegrableOn (fun t : ℝ ↦ 2 * (Real.log (1 + t) * t ^ (-(1 + 2 * s))))
            (Ioi 2) := h0.congr_fun (fun t _ ↦ by dsimp only; rw [pow_one]) measurableSet_Ioi
        exact hdom.congr_fun (fun t (ht : 2 < t) ↦ by
          have h1 : ¬t ≤ 1 / 2 := by linarith
          have h2 : ¬t ≤ 2 := by linarith
          simp only [g1, h1, h2, ↓reduceIte]) measurableSet_Ioi
    refine tendsto_integral_filter_of_dominated_convergence g1
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_ hg1_int ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with t (ht : 0 < t) hne
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      dsimp only [g1]
      split_ifs with h1 h2
      · rw [abs_of_pos (by linarith : 0 < 1 - t)]
        calc |((1 + t) ^ (-ε) + (1 - t) ^ (-ε) - 2) / ε| / t ^ (1 + 2 * s)
            ≤ 20 * t ^ 2 / t ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right (hbound_symm hε.1 hε.2.le ht.le h1)
                (Real.rpow_nonneg ht.le _)
          _ = 20 * t ^ (1 - 2 * s) := by
              rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub ht]; ring_nf
      · push Not at h1
        have h1m : 0 < |1 - t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
        have hle1 : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have ha := hbound_neg (by linarith : 0 < 1 + t) hε.1 hε.2.le
        have hb := hbound_neg h1m hε.1 hε.2.le
        rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)),
          one_mul, abs_of_nonneg (Real.log_nonneg (by linarith))] at ha
        have h1m_ge : 1 ≤ |1 - t| ^ (-(1 / 2 : ℝ)) := by
          have := Real.rpow_le_rpow_of_nonpos h1m hle1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rwa [Real.one_rpow] at this
        rw [max_eq_right h1m_ge] at hb
        have hnum : |((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / ε| ≤
            Real.log 3 + |1 - t| ^ (-(1 / 2 : ℝ)) * |Real.log (|1 - t|)| := by
          rw [show ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / ε =
            ((1 + t) ^ (-ε) - 1) / ε + (|1 - t| ^ (-ε) - 1) / ε by ring]
          exact (abs_add_le _ _).trans (add_le_add (ha.trans (Real.log_le_log (by linarith)
            (by linarith))) hb)
        exact div_le_div₀ (add_nonneg (Real.log_nonneg (by norm_num))
          (mul_nonneg (Real.rpow_nonneg h1m.le _) (abs_nonneg _))) hnum (by positivity)
          (Real.rpow_le_rpow (by norm_num) h1.le (by linarith))
      · push Not at h1 h2
        have h1m : 1 ≤ |1 - t| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        have ha := hbound_neg (by linarith : 0 < 1 + t) hε.1 hε.2.le
        have hb := hbound_neg (zero_lt_one.trans_le h1m) hε.1 hε.2.le
        rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)),
          one_mul, abs_of_nonneg (Real.log_nonneg (by linarith))] at ha
        rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos h1m (by norm_num)),
          one_mul, abs_of_nonneg (Real.log_nonneg h1m)] at hb
        have hnum : |((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / ε| ≤ 2 * Real.log (1 + t) := by
          rw [show ((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / ε =
            ((1 + t) ^ (-ε) - 1) / ε + (|1 - t| ^ (-ε) - 1) / ε by ring]
          have hlog_le : Real.log |1 - t| ≤ Real.log (1 + t) := by
            refine Real.log_le_log (zero_lt_one.trans_le h1m) ?_
            rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
          linarith [abs_add_le (((1 + t) ^ (-ε) - 1) / ε) ((|1 - t| ^ (-ε) - 1) / ε)]
        calc |((1 + t) ^ (-ε) + |1 - t| ^ (-ε) - 2) / ε| / t ^ (1 + 2 * s)
            ≤ 2 * Real.log (1 + t) / t ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right hnum (Real.rpow_nonneg ht.le _)
          _ = 2 * (Real.log (1 + t) * t ^ (-(1 + 2 * s))) := by
              rw [div_eq_mul_inv, Real.rpow_neg ht.le]; ring
    · have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)).mono fun _ h _ ↦ h
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with t (ht : 0 < t) hne
      have h1p : 0 < 1 + t := by linarith
      have h1m : 0 < |1 - t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hneg_lim : ∀ {x : ℝ}, 0 < x →
          Tendsto (fun ε : ℝ ↦ (x ^ (-ε) - 1) / ε) (𝓝[>] 0) (𝓝 (-Real.log x)) := fun hx ↦ by
        have h := tendsto_rpow_sub_one_div (inv_pos.mpr hx)
        rw [Real.log_inv] at h
        exact h.congr fun ε ↦ by rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
      have hsum := ((hneg_lim h1p).add (hneg_lim h1m)).div_const (t ^ (1 + 2 * s))
      rw [show (-Real.log (1 + t) + -Real.log |1 - t|) / t ^ (1 + 2 * s) =
        -(Real.log |1 - t ^ 2| / t ^ (1 + 2 * s)) by
          rw [show |1 - t ^ 2| = (1 + t) * |1 - t| by
            rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, abs_mul, abs_of_pos h1p],
            Real.log_mul h1p.ne' h1m.ne']; ring] at hsum
      exact hsum.congr fun ε ↦ by ring
  have hlim2 : Tendsto (fun ε : ℝ ↦
      ∫ t in Ioi (0 : ℝ), (((1 + t ^ 2) ^ (-ε / 2) - 1) / ε) / t ^ (1 + 2 * s))
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), -((1 / 2 : ℝ) * (Real.log (1 + t ^ 2) / t ^ (1 + 2 * s))))) := by
    have hg2_int : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log (1 + t ^ 2) / t ^ (1 + 2 * s)))
        (Ioi 0) := by
      have h0 : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) *
          ((1 + t ^ 2) ^ (0 : ℝ) * Real.log (1 + t ^ 2) / t ^ (1 + 2 * s))) (Ioi 0) :=
        (integrableOn_Ioi_one_add_sq_rpow_mul_log_div (r := 0) (p := 1 + 2 * s)
          le_rfl (by linarith) (by linarith)).const_mul (1 / 2 : ℝ)
      exact h0.congr_fun (fun t _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul]) measurableSet_Ioi
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_ hg2_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _), abs_div,
        abs_of_pos hε, abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos h1
          (by linarith))), neg_sub,
        show (1 + t ^ 2) ^ (-ε / 2) = Real.exp (-((ε / 2) * Real.log (1 + t ^ 2))) by
          rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring]
      have hle : (1 - Real.exp (-((ε / 2) * Real.log (1 + t ^ 2)))) / ε ≤
          (1 / 2 : ℝ) * Real.log (1 + t ^ 2) := by
        rw [div_le_iff₀ hε]
        linarith [one_sub_exp_neg_le (y := (ε / 2) * Real.log (1 + t ^ 2))]
      calc (1 - Real.exp (-((ε / 2) * Real.log (1 + t ^ 2)))) / ε / t ^ (1 + 2 * s)
          ≤ (1 / 2 : ℝ) * Real.log (1 + t ^ 2) / t ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right hle (Real.rpow_nonneg ht.le _)
        _ = (1 / 2 : ℝ) * (Real.log (1 + t ^ 2) / t ^ (1 + 2 * s)) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hcomp : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          have hc' : ContinuousAt (fun ε : ℝ ↦ ε / 2) 0 := by fun_prop
          simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact half_pos hε⟩
      have h := (((tendsto_rpow_sub_one_div (inv_pos.mpr (by positivity : 0 < 1 + t ^ 2))).comp
        hcomp).const_mul (1 / 2 : ℝ)).div_const (t ^ (1 + 2 * s))
      rw [Real.log_inv] at h
      have h' : Tendsto (fun ε : ℝ ↦ (((1 + t ^ 2) ^ (-ε / 2) - 1) / ε) / t ^ (1 + 2 * s))
          (𝓝[>] 0) (𝓝 (1 / 2 * -Real.log (1 + t ^ 2) / t ^ (1 + 2 * s))) :=
        h.congr fun ε ↦ by
          simp only [Function.comp_def, Real.inv_rpow (by positivity : 0 ≤ 1 + t ^ 2),
            ← Real.rpow_neg (by positivity : 0 ≤ 1 + t ^ 2), show -(ε / 2) = -ε / 2 by ring]
          ring
      simpa [mul_div_assoc, neg_div, mul_neg] using h'
  -- Step 2: Combine limit with substitution w = t^4 to get -(1/4) * J(s/2) < 0
  have hlim_tot : Tendsto (fun ε : ℝ ↦ supersolIntegral s ε / ε) (𝓝[>] 0)
      (𝓝 (-(1 / 4 : ℝ) * ∫ w in Ioi (0 : ℝ), Real.log |1 - w| / w ^ (1 + s / 2))) := by
    have hint_t2 : IntegrableOn (fun t : ℝ ↦ Real.log |1 - t ^ 2| / t ^ (1 + 2 * s)) (Ioi 0) := by
      refine integrableOn_Ioi_split (by norm_num : (0 : ℝ) < 1 / 2) ?_
        (integrableOn_Ioi_split (by norm_num : (1 / 2 : ℝ) < 2) ?_ ?_)
      · refine ((integrableOn_Ioo_rpow (by norm_num : (0 : ℝ) < 1 / 2) (p := 1 - 2 * s)
          (by linarith)).const_mul 2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
          abs_of_pos (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2)]
        calc |Real.log (1 - t ^ 2)| / t ^ (1 + 2 * s) ≤ 2 * t ^ 2 / t ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right
                (abs_log_one_sub_le (sq_nonneg t) (by nlinarith [ht.1, ht.2]))
                (Real.rpow_nonneg ht.1.le _)
          _ = 2 * t ^ (1 - 2 * s) := by
              rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub ht.1]; ring_nf
      · refine ((integrableOn_log_abs_one_sub_sq_div_sq_mid one_lt_two).const_mul
          (4 / (1 / 2 : ℝ) ^ (1 + 2 * s))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _)]
        have h1 : (1 / 2 : ℝ) ^ (1 + 2 * s) ≤ t ^ (1 + 2 * s) :=
          Real.rpow_le_rpow (by norm_num) ht.1.le (by linarith)
        have h2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
        have h3 : 1 / t ^ (1 + 2 * s) ≤ 4 / (1 / 2 : ℝ) ^ (1 + 2 * s) / t ^ 2 := by
          rw [div_div, div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
            (mul_pos (by positivity) (sq_pos_of_pos (by linarith [ht.1]))), one_mul]
          calc (1 / 2 : ℝ) ^ (1 + 2 * s) * t ^ 2 ≤ t ^ (1 + 2 * s) * 4 :=
                mul_le_mul h1 h2 (sq_nonneg t) (Real.rpow_nonneg (by linarith [ht.1]) _)
            _ = 4 * t ^ (1 + 2 * s) := mul_comm _ _
        have hm := mul_le_mul_of_nonneg_left h3 (abs_nonneg (Real.log (|1 - t ^ 2|)))
        linarith [show |Real.log (|1 - t ^ 2|)| * (1 / t ^ (1 + 2 * s)) =
            |Real.log (|1 - t ^ 2|)| / t ^ (1 + 2 * s) by ring,
          show |Real.log (|1 - t ^ 2|)| * (4 / (1 / 2 : ℝ) ^ (1 + 2 * s) / t ^ 2) =
            4 / (1 / 2 : ℝ) ^ (1 + 2 * s) * (|Real.log (|1 - t ^ 2|)| / t ^ 2) by ring]
      · have h0 : IntegrableOn (fun t : ℝ ↦ 2 * (Real.log (1 + t) ^ 1 * t ^ (-(1 + 2 * s))))
            (Ioi 2) :=
          (integrableOn_Ioi_log_pow_mul_rpow one_lt_two (p := -(1 + 2 * s))
            (by linarith) 1).const_mul 2
        have hdom : IntegrableOn (fun t : ℝ ↦ 2 * (Real.log (1 + t) * t ^ (-(1 + 2 * s))))
            (Ioi 2) := h0.congr_fun (fun t _ ↦ by dsimp only; rw [pow_one]) measurableSet_Ioi
        refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
        have ht0 : 0 < t := by linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _), div_eq_mul_inv,
          ← Real.rpow_neg ht0.le, abs_sub_comm, abs_of_pos (by nlinarith : 0 < t ^ 2 - 1),
          abs_of_nonneg (Real.log_nonneg (by nlinarith))]
        have hlog : Real.log (t ^ 2 - 1) ≤ 2 * Real.log (1 + t) := by
          have := Real.log_le_log (by nlinarith) (by nlinarith : t ^ 2 - 1 ≤ (1 + t) ^ 2)
          rwa [Real.log_pow, Nat.cast_ofNat] at this
        calc Real.log (t ^ 2 - 1) * t ^ (-(1 + 2 * s))
            ≤ 2 * Real.log (1 + t) * t ^ (-(1 + 2 * s)) :=
              mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg ht0.le _)
          _ = 2 * (Real.log (1 + t) * t ^ (-(1 + 2 * s))) := by ring
    have hint_plus : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t ^ 2) / t ^ (1 + 2 * s)) (Ioi 0) := by
      simpa using integrableOn_Ioi_one_add_sq_rpow_mul_log_div (r := 0) (p := 1 + 2 * s)
        le_rfl (by linarith) (by linarith)
    have hsub4 : ∫ w in Ioi (0 : ℝ), Real.log |1 - w| / w ^ (1 + s / 2) =
        4 * ∫ t in Ioi (0 : ℝ), Real.log |1 - t ^ 4| / t ^ (1 + 2 * s) := by
      have him : (fun t : ℝ ↦ t ^ 4) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext w; simp only [mem_image, mem_Ioi]; constructor
        · rintro ⟨t, ht, rfl⟩; positivity
        · intro hw
          refine ⟨w ^ ((4 : ℝ)⁻¹), Real.rpow_pos_of_pos hw _, ?_⟩
          rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
      nth_rw 1 [← him]
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t _ ↦ (hasDerivAt_pow 4 t).hasDerivWithinAt)
        (fun x hx y hy hxy ↦ (pow_left_inj₀ hx.out.le hy.out.le (by norm_num)).mp hxy),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [smul_eq_mul, Nat.cast_ofNat, show 4 - 1 = 3 from rfl,
        abs_of_pos (mul_pos (by norm_num) (pow_pos ht 3)),
        ← Real.rpow_natCast t 4, ← Real.rpow_mul ht.le,
        show (4 : ℕ) * (1 + s / 2) = 3 + (1 + 2 * s) by push_cast; ring,
        Real.rpow_add ht, show t ^ (3 : ℝ) = t ^ (3 : ℕ) by exact Real.rpow_natCast t 3]
      field_simp [(pow_pos ht 3).ne', (Real.rpow_pos_of_pos ht _).ne']
    have hlog4 : ∫ t in Ioi (0 : ℝ), Real.log |1 - t ^ 4| / t ^ (1 + 2 * s) =
        (∫ t in Ioi (0 : ℝ), Real.log |1 - t ^ 2| / t ^ (1 + 2 * s)) +
          ∫ t in Ioi (0 : ℝ), Real.log (1 + t ^ 2) / t ^ (1 + 2 * s) := by
      rw [← integral_add hint_t2 hint_plus]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)] with t hne (ht : 0 < t)
      have h1m : 1 - t ^ 2 ≠ 0 := fun h0 ↦ hne (by nlinarith)
      have hpos : 0 < 1 + t ^ 2 := by positivity
      rw [show |1 - t ^ 4| = |1 - t ^ 2| * (1 + t ^ 2) by
        rw [show 1 - t ^ 4 = (1 - t ^ 2) * (1 + t ^ 2) by ring, abs_mul, abs_of_pos hpos],
        Real.log_mul (abs_ne_zero.mpr h1m) hpos.ne', add_div]
    have htot := hlim1.add (hlim2.const_mul 2)
    have hval : (∫ t in Ioi (0 : ℝ), -(Real.log |1 - t ^ 2| / t ^ (1 + 2 * s))) +
        2 * ∫ t in Ioi (0 : ℝ), -((1 / 2 : ℝ) * (Real.log (1 + t ^ 2) / t ^ (1 + 2 * s))) =
        -(1 / 4 : ℝ) * ∫ w in Ioi (0 : ℝ), Real.log |1 - w| / w ^ (1 + s / 2) := by
      rw [integral_neg, integral_neg, integral_const_mul, hsub4, hlog4]; ring
    rw [hval] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [supersolIntegral_def, add_div, mul_div_assoc, ← integral_div, ← integral_div]
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    · congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hneg : -(1 / 4 : ℝ) * ∫ w in Ioi (0 : ℝ), Real.log |1 - w| / w ^ (1 + s / 2) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num)
      (integral_Ioo_log_abs_one_sub_pos (by linarith) (by linarith))
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨ε, hε_mem, hε_neg⟩ := (hmem.and (hlim_tot.eventually (gt_mem_nhds hneg))).exists
  exact ⟨ε, hε_mem, by nlinarith [(div_lt_iff₀ hε_mem.1).mp hε_neg]⟩

end Papers.arxiv_2310_11111
