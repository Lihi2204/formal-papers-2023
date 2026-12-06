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
# One-Dimensional Fractional Barrier Integral

Establishes the one-dimensional fractional barrier integral `barrierIntegral1D s α` with its
integrability, integration-by-parts identity, and exact sign trichotomy across `α < s`, `α = s`,
and `s < α < 2s` for `s ∈ (0, 1)`.

## Main declarations

* `barrierIntegral1D`, `barrierIntegral1D_def`, `integrableOn_barrierIntegral1D`,
  `barrierIntegral1D_eq`, `barrierIntegral1D_neg`, `barrierIntegral1D_eq_zero`,
  `barrierIntegral1D_pos`.

## Source correspondence

* `main.tex`: Section 2.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_11111

/-! ### Elementary Inequalities, Integrability & Improper FTC Helpers -/

private lemma one_add_rpow_le_Icc {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ p ≤ max 1 ((2 : ℝ) ^ p) :=
  (le_or_gt 0 p).elim
    (fun hp ↦ (Real.rpow_le_rpow (by linarith) (by linarith) hp).trans (le_max_right _ _))
    (fun hp ↦ (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hp.le).trans (le_max_left _ _))

private lemma one_add_rpow_le_Ioi {t p : ℝ} (ht : 1 ≤ t) :
    (1 + t) ^ p ≤ max 1 ((2 : ℝ) ^ p) * t ^ p := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rcases le_or_gt 0 p with hp | hp
  · calc (1 + t) ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * t ^ p := Real.mul_rpow (by norm_num) ht0.le
      _ ≤ max 1 (2 ^ p) * t ^ p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _)
  · calc (1 + t) ^ p ≤ t ^ p := Real.rpow_le_rpow_of_nonpos ht0 (by linarith) hp.le
      _ = 1 * t ^ p := (one_mul _).symm
      _ ≤ max 1 (2 ^ p) * t ^ p :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _)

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

private lemma ibp_rpow_div_Ioo {a b p : ℝ} {g g' : ℝ → ℝ} (hab : a < b) (ha : 0 < a) (hp : 0 < p)
    (hcont : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hint : IntegrableOn (fun x : ℝ ↦ g' x / x ^ p) (Ioo a b)) :
    ∫ x in Ioo a b, g x / x ^ (1 + p) =
      g a / (p * a ^ p) - g b / (p * b ^ p) + (1 / p) * ∫ x in Ioo a b, g' x / x ^ p := by
  let F : ℝ → ℝ := fun x ↦ -(g x / (p * x ^ p))
  have hF_cont : ContinuousOn F (Icc a b) :=
    (hcont.div (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
      Or.inl (ha.trans_le hx.1).ne'))
      fun x hx ↦ mul_ne_zero hp.ne' (Real.rpow_pos_of_pos (ha.trans_le hx.1) _).ne').neg
  have hF_d : ∀ x ∈ Ioo a b, HasDerivAt F (g x / x ^ (1 + p) - (1 / p) * (g' x / x ^ p)) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    have hden : HasDerivAt (fun y : ℝ ↦ p * y ^ p) (p * (p * x ^ (p - 1))) x := by
      simpa [one_mul] using ((hasDerivAt_id' x).rpow_const (p := p) (Or.inl hx0.ne')).const_mul p
    convert ((hd x hx).fun_div hden (mul_ne_zero hp.ne'
      (Real.rpow_pos_of_pos hx0 _).ne')).fun_neg using 1
    rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_sub hx0, Real.rpow_one]
    have hx' : x ≠ 0 := hx0.ne'
    have hpow : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hp' : p ≠ 0 := hp.ne'
    field_simp; ring
  have hint_g : IntegrableOn (fun x : ℝ ↦ g x / x ^ (1 + p)) (Ioo a b) :=
    (hcont.div (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha.trans_le hx.1).ne')
      fun x hx ↦ (Real.rpow_pos_of_pos (ha.trans_le hx.1) _).ne').integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont hF_d
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      (hint_g.fun_sub (hint.const_mul (1 / p))))
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_sub hint_g (hint.const_mul _), integral_const_mul] at h
  dsimp [F] at h; linarith

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [Real.zero_rpow hp.ne'] using h

private lemma tendsto_setIntegral_Ioo_inv {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ τ in Ioo ε ε⁻¹, f τ) (𝓝[>] 0) (𝓝 (∫ τ in Ioi (0 : ℝ), f τ)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ τ in Ioi (0 : ℝ), (Ioo ε ε⁻¹).indicator f τ) (𝓝[>] 0)
      (𝓝 (∫ τ in Ioi (0 : ℝ), f τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖f τ‖)
      (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioo)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun τ ↦ norm_indicator_le_norm_self _ _)
      hf.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hτ (inv_pos.mpr hτ))] with ε hε
    exact (indicator_of_mem (mem_Ioo.mpr ⟨hε.2.trans_le (min_le_left _ _),
      (lt_inv_comm₀ hε.1 hτ).mp (hε.2.trans_le (min_le_right _ _))⟩) f).symm
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_eq_right hε.le]

private lemma tendsto_setIntegral_Ioi_atTop {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1)) :
    Tendsto (fun R : ℝ ↦ ∫ τ in Ioi R, f τ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ ↦ ∫ τ in Ioi (1 : ℝ), (Ioi R).indicator f τ) atTop (𝓝 0) := by
    rw [← integral_zero (ℝ) (ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖f τ‖)
      (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun τ ↦ norm_indicator_le_norm_self _ _)
      hf.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop τ] with R hR
    exact (indicator_of_notMem (not_lt.mpr hR.le) f).symm
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR]

private lemma setIntegral_pos_of_pos_on_Ioi {a : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi a)) (hf_pos : ∀ x ∈ Ioi a, 0 < f x) : 0 < ∫ x in Ioi a, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hf_pos x hx).le) hf_int]
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono fun x hx ↦ ⟨(hf_pos x hx).ne', hx⟩)

/-! ### The One-Dimensional Barrier Integral `barrierIntegral1D` -/

/-- The one-dimensional fractional barrier integral
`l(α) = ∫_{0}^{∞} ((1 + τ)^α + (1 - τ)_+^α - 2) / τ^{1 + 2s} dτ`. -/
noncomputable def barrierIntegral1D (s α : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), ((1 + τ) ^ α + (max (1 - τ) 0) ^ α - 2) / τ ^ (1 + 2 * s)

/-- Definitional unfolding lemma for `barrierIntegral1D`. -/
theorem barrierIntegral1D_def (s α : ℝ) :
    barrierIntegral1D s α =
      ∫ τ in Ioi (0 : ℝ), ((1 + τ) ^ α + (max (1 - τ) 0) ^ α - 2) / τ ^ (1 + 2 * s) := by
  rfl

/-- Integrability of the integrand of `barrierIntegral1D s α` on `(0, ∞)` for `s ∈ (0, 1)` and
`α ∈ (0, 2s)`. -/
theorem integrableOn_barrierIntegral1D {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hα0 : 0 < α) (hα2s : α < 2 * s) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ) ^ α + (max (1 - τ) 0) ^ α - 2) / τ ^ (1 + 2 * s))
      (Ioi 0) := by
  refine integrableOn_Ioi_split (by norm_num : (0 : ℝ) < 1 / 2) ?_
    (integrableOn_Ioi_split (by norm_num : (1 / 2 : ℝ) < 2) ?_ ?_)
  · set M : ℝ := |α * (α - 1)| * (max 1 ((3 / 2 : ℝ) ^ (α - 2)) + max 1 ((1 / 2 : ℝ) ^ (α - 2)))
    refine ((integrableOn_Ioo_rpow (by norm_num : (0 : ℝ) < 1 / 2) (p := 1 - 2 * s)
      (by linarith)).const_mul M).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
      max_eq_left (by linarith [hτ.2])]
    calc |(1 + τ) ^ α + (1 - τ) ^ α - 2| / τ ^ (1 + 2 * s) ≤ M * τ ^ 2 / τ ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (abs_rpow_symm_second_diff_le hτ.1.le hτ.2.le)
            (Real.rpow_nonneg hτ.1.le _)
      _ = M * τ ^ (1 - 2 * s) := by
          rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hτ.1]; ring_nf
  · refine (((ContinuousOn.add ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [hx.1]))
      ((Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ max (1 - x) 0)).rpow_const
        fun _ _ ↦ Or.inr hα0.le)).sub continuousOn_const).div
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by dsimp; linarith [hx.1]))
      fun x hx ↦ (Real.rpow_pos_of_pos (by dsimp; linarith [hx.1]) _).ne').integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · have hdom : IntegrableOn (fun τ : ℝ ↦ 2 ^ α * τ ^ (α - 1 - 2 * s) + 2 * τ ^ (-(1 + 2 * s)))
        (Ioi 2) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) two_pos).const_mul (2 ^ α)).fun_add
        ((integrableOn_Ioi_rpow_of_lt (by linarith) two_pos).const_mul 2)
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 2 < τ)
    have hτ0 : 0 < τ := by linarith
    rw [Real.norm_eq_abs, max_eq_right (by linarith : 1 - τ ≤ 0), Real.zero_rpow hα0.ne', add_zero,
      abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
    have h1 : |(1 + τ) ^ α - 2| ≤ 2 ^ α * τ ^ α + 2 := by
      have hle : (1 + τ) ^ α ≤ 2 ^ α * τ ^ α := by
        rw [← Real.mul_rpow (by norm_num) hτ0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hα0.le
      have hpos : 0 ≤ (1 + τ) ^ α := Real.rpow_nonneg (by linarith) _
      rw [abs_le]; constructor <;> linarith
    calc |(1 + τ) ^ α - 2| / τ ^ (1 + 2 * s) ≤ (2 ^ α * τ ^ α + 2) / τ ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hτ0.le _)
      _ = 2 ^ α * τ ^ (α - 1 - 2 * s) + 2 * τ ^ (-(1 + 2 * s)) := by
          rw [add_div, mul_div_assoc, ← Real.rpow_sub hτ0, div_eq_mul_inv, ← Real.rpow_neg hτ0.le]
          ring_nf

private lemma integrableOn_barrierIntegral1D_rhs {s α : ℝ} (hs1 : s < 1)
    (hα0 : 0 < α) (hα2s : α < 2 * s) :
    IntegrableOn (fun τ : ℝ ↦ ((1 + τ) ^ (α - 1) - (1 + τ) ^ (2 * s - α - 1)) / τ ^ (2 * s))
      (Ioi 0) := by
  refine integrableOn_Ioi_split zero_lt_one ?_ ?_
  · let f : ℝ → ℝ := fun u ↦ (1 + u) ^ (α - 1) - (1 + u) ^ (2 * s - α - 1)
    let M : ℝ := |α - 1| * max 1 ((2 : ℝ) ^ (α - 2)) +
      |2 * s - α - 1| * max 1 ((2 : ℝ) ^ (2 * s - α - 2))
    refine ((integrableOn_Ioo_rpow zero_lt_one (p := 1 - 2 * s) (by linarith)).const_mul M).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f
        ((α - 1) * (1 + u) ^ (α - 2) - (2 * s - α - 1) * (1 + u) ^ (2 * s - α - 2)) u := by
      intro u hu
      have hd : ∀ p : ℝ, HasDerivAt (fun x ↦ (1 + x) ^ p) (p * (1 + u) ^ (p - 1)) u := fun p ↦ by
        simpa [mul_comm] using ((hasDerivAt_id' u).const_add 1).rpow_const (p := p)
          (Or.inl (by linarith [hu.1]))
      convert (hd (α - 1)).fun_sub (hd (2 * s - α - 1)) using 1; ring_nf
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
      (fun u hu ↦ (hderiv u hu).hasDerivWithinAt) (C := M) (fun u hu ↦ by
        rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)]
          exact mul_le_mul_of_nonneg_left (one_add_rpow_le_Icc hu.1 hu.2) (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)]
          exact mul_le_mul_of_nonneg_left (one_add_rpow_le_Icc hu.1 hu.2) (abs_nonneg _))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨hτ.1.le, hτ.2.le⟩
    simp only [show f 0 = 0 by simp [f], sub_zero, Real.norm_eq_abs, abs_of_nonneg hτ.1.le] at hbd
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
    calc |f τ| / τ ^ (2 * s) ≤ M * τ / τ ^ (2 * s) :=
          div_le_div_of_nonneg_right hbd (Real.rpow_nonneg hτ.1.le _)
      _ = M * τ ^ (1 - 2 * s) := by rw [mul_div_assoc, Real.rpow_sub hτ.1, Real.rpow_one]
  · let C₁ : ℝ := max 1 ((2 : ℝ) ^ (α - 1))
    let C₂ : ℝ := max 1 ((2 : ℝ) ^ (2 * s - α - 1))
    have hdom : IntegrableOn (fun τ : ℝ ↦ C₁ * τ ^ (α - 1 - 2 * s) + C₂ * τ ^ (-α - 1)) (Ioi 1) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C₁).fun_add
        ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C₂)
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 1 < τ)
    have hτ0 : 0 < τ := zero_lt_one.trans hτ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
    have habs : |(1 + τ) ^ (α - 1) - (1 + τ) ^ (2 * s - α - 1)| ≤
        C₁ * τ ^ (α - 1) + C₂ * τ ^ (2 * s - α - 1) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact add_le_add (one_add_rpow_le_Ioi hτ.le) (one_add_rpow_le_Ioi hτ.le)
    calc |(1 + τ) ^ (α - 1) - (1 + τ) ^ (2 * s - α - 1)| / τ ^ (2 * s)
        ≤ (C₁ * τ ^ (α - 1) + C₂ * τ ^ (2 * s - α - 1)) / τ ^ (2 * s) :=
          div_le_div_of_nonneg_right habs (Real.rpow_nonneg hτ0.le _)
      _ = C₁ * τ ^ (α - 1 - 2 * s) + C₂ * τ ^ (-α - 1) := by
          rw [add_div, mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hτ0, ← Real.rpow_sub hτ0]
          ring_nf

/-- Integration-by-parts identity for the one-dimensional fractional barrier integral
`barrierIntegral1D s α` for `s ∈ (0, 1)` and `α ∈ (0, 2s)`. -/
theorem barrierIntegral1D_eq {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hα0 : 0 < α) (hα2s : α < 2 * s) :
    barrierIntegral1D s α =
      (α / (2 * s)) *
        ∫ τ in Ioi (0 : ℝ), ((1 + τ) ^ (α - 1) - (1 + τ) ^ (2 * s - α - 1)) / τ ^ (2 * s) := by
  have hf_int := integrableOn_barrierIntegral1D hs0 hs1 hα0 hα2s
  have hq_int := integrableOn_barrierIntegral1D_rhs hs1 hα0 hα2s
  have htail_int : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s)) (Ioi 1) := by
    let C : ℝ := max 1 ((2 : ℝ) ^ (2 * s - α - 1))
    refine ((integrableOn_Ioi_rpow_of_lt (a := -α - 1) (by linarith) zero_lt_one).const_mul C).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg ht0.le _))]
    calc (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s) ≤ C * t ^ (2 * s - α - 1) / t ^ (2 * s) :=
          div_le_div_of_nonneg_right (one_add_rpow_le_Ioi ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * t ^ (-α - 1) := by rw [mul_div_assoc, ← Real.rpow_sub ht0]; ring_nf
  have hcont_div : ∀ {a b p q : ℝ}, 0 < a → a ≤ b →
      IntegrableOn (fun t : ℝ ↦ (1 + t) ^ p / t ^ q) (Ioo a b) := fun ha _ ↦
    ((((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [ha.trans_le hx.1])).div
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by dsimp; linarith [ha.trans_le hx.1]))
      fun x hx ↦ (Real.rpow_pos_of_pos (by dsimp; linarith [ha.trans_le hx.1])
        _).ne')).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      ∫ τ in Ioo ε ε⁻¹, ((1 + τ) ^ α + (max (1 - τ) 0) ^ α - 2) / τ ^ (1 + 2 * s) =
        ((1 + ε) ^ α + (1 - ε) ^ α - 2) / (2 * s * ε ^ (2 * s)) +
        (2 - (1 + ε⁻¹) ^ α) / (2 * s * (ε⁻¹) ^ (2 * s)) +
        (α / (2 * s)) *
          ((∫ t in Ioo ε ε⁻¹, ((1 + t) ^ (α - 1) - (1 + t) ^ (2 * s - α - 1)) / t ^ (2 * s)) +
           (∫ t in Ioo ε (ε / (1 - ε)), (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s)) -
           ∫ t in Ioi ε⁻¹, (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s)) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1; have hε1 : ε < 1 := by linarith [hε.2]
    have h1inv : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
    have hε_lt : ε < ε / (1 - ε) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
    have hdiv_lt1 : ε / (1 - ε) < 1 := by rw [div_lt_one (by linarith)]; linarith [hε.2]
    have h2s : 0 < 2 * s := by linarith
    have hint1b := hcont_div (p := α - 1) (q := 2 * s) hε0 (hε1.trans h1inv).le
    have hint_mid := hcont_div (p := 2 * s - α - 1) (q := 2 * s) hε0 (hε1.trans h1inv).le
    have hI1 := ibp_rpow_div_Ioo (g := fun x ↦ (1 + x) ^ α - 1)
      (g' := fun x ↦ α * (1 + x) ^ (α - 1)) (hε1.trans h1inv) hε0 h2s
      (((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by dsimp; linarith [hε0.trans_le hx.1])).sub continuousOn_const)
      (fun x hx ↦ by simpa [mul_comm] using (((hasDerivAt_id' x).const_add 1).rpow_const (p := α)
        (Or.inl (by linarith [hε0.trans hx.1]))).sub_const 1)
      (by have h : IntegrableOn (fun x : ℝ ↦ α * ((1 + x) ^ (α - 1) / x ^ (2 * s))) (Ioo ε ε⁻¹) :=
            hint1b.const_mul α
          exact h.congr_fun (fun x _ ↦ by dsimp only; ring) measurableSet_Ioo)
    have hint2b : IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) / τ ^ (2 * s)) (Ioo ε 1) := by
      have h1 : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ (α - 1)) volume ε 1 := by
        simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 1 - ε) (b := 0)
          (by linarith : -1 < α - 1)).comp_sub_left 1
      refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hε1.le).mp h1).const_mul
        (ε ^ (-(2 * s)))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hτ0 : 0 < τ := hε0.trans hτ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hτ.2]) _)
        (Real.rpow_nonneg hτ0.le _)), div_eq_mul_inv, mul_comm, ← Real.rpow_neg hτ0.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hε0 hτ.1.le (by linarith))
        (Real.rpow_nonneg (by linarith [hτ.2]) _)
    have hI2 := ibp_rpow_div_Ioo (g := fun x ↦ (1 - x) ^ α - 1)
      (g' := fun x ↦ -(α * (1 - x) ^ (α - 1))) hε1 hε0 h2s
      (((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα0.le).sub
        continuousOn_const)
      (fun x hx ↦ by
        have hs : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
          simpa using (hasDerivAt_id' x).const_sub 1
        convert (hs.rpow_const (p := α) (Or.inl (by linarith [hx.2]))).sub_const 1 using 1; ring)
      (by have h : IntegrableOn (fun x : ℝ ↦ -(α * ((1 - x) ^ (α - 1) / x ^ (2 * s)))) (Ioo ε 1) :=
            (hint2b.const_mul α).fun_neg
          exact h.congr_fun (fun x _ ↦ by dsimp only; ring) measurableSet_Ioo)
    have hI3 := ibp_rpow_div_Ioo (g := fun _ ↦ (-1 : ℝ)) (g' := fun _ ↦ (0 : ℝ)) h1inv zero_lt_one
      h2s continuousOn_const (fun x _ ↦ hasDerivAt_const x _) (by simp)
    have hint1a : IntegrableOn (fun τ : ℝ ↦ ((1 + τ) ^ α - 1) / τ ^ (1 + 2 * s)) (Ioo ε ε⁻¹) :=
      ((((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by dsimp; linarith [hε0.trans_le hx.1])).sub continuousOn_const).div
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by dsimp; linarith [hε0.trans_le hx.1]))
        fun x hx ↦ (Real.rpow_pos_of_pos (by dsimp; linarith [hε0.trans_le hx.1])
          _).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint2a : IntegrableOn (fun τ : ℝ ↦ ((1 - τ) ^ α - 1) / τ ^ (1 + 2 * s)) (Ioo ε 1) :=
      ((((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα0.le).sub
        continuousOn_const).div (continuousOn_id.rpow_const fun x hx ↦
          Or.inl (by dsimp; linarith [hε0.trans_le hx.1]))
        fun x hx ↦ (Real.rpow_pos_of_pos (by dsimp; linarith [hε0.trans_le hx.1])
          _).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint3 : IntegrableOn (fun τ : ℝ ↦ (-1 : ℝ) / τ ^ (1 + 2 * s)) (Ioo 1 ε⁻¹) :=
      (continuousOn_const.div (continuousOn_id.rpow_const fun x hx ↦
        Or.inl (by dsimp; linarith [hx.1])) fun x hx ↦
        (Real.rpow_pos_of_pos (by dsimp; linarith [hx.1]) _).ne').integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hcomb : ∫ τ in Ioo ε ε⁻¹,
          ((1 + τ) ^ α + (max (1 - τ) 0) ^ α - 2) / τ ^ (1 + 2 * s) =
        (∫ τ in Ioo ε ε⁻¹, ((1 + τ) ^ α - 1) / τ ^ (1 + 2 * s)) +
        (∫ τ in Ioo ε 1, ((1 - τ) ^ α - 1) / τ ^ (1 + 2 * s)) +
        ∫ τ in Ioo (1 : ℝ) ε⁻¹, (-1 : ℝ) / τ ^ (1 + 2 * s) := by
      rw [setIntegral_Ioo_split hε1 h1inv (hf_int.mono_set (Ioo_subset_Ioi_self.trans
        (Ioi_subset_Ioi hε0.le))) (hf_int.mono_set (Ioo_subset_Ioi_self.trans
        (Ioi_subset_Ioi zero_le_one))),
        setIntegral_Ioo_split hε1 h1inv (hint1a.mono_set (Ioo_subset_Ioo_right h1inv.le))
          (hint1a.mono_set (Ioo_subset_Ioo_left hε1.le))]
      have ha : ∫ τ in Ioo ε 1, ((1 + τ) ^ α + (max (1 - τ) 0) ^ α - 2) / τ ^ (1 + 2 * s) =
          (∫ τ in Ioo ε 1, ((1 + τ) ^ α - 1) / τ ^ (1 + 2 * s)) +
          ∫ τ in Ioo ε 1, ((1 - τ) ^ α - 1) / τ ^ (1 + 2 * s) := by
        rw [← integral_add (hint1a.mono_set (Ioo_subset_Ioo_right h1inv.le)) hint2a]
        exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [max_eq_left (by linarith [hτ.2])]; ring
      have hb : ∫ τ in Ioo (1 : ℝ) ε⁻¹, ((1 + τ) ^ α + (max (1 - τ) 0) ^ α - 2) / τ ^ (1 + 2 * s) =
          (∫ τ in Ioo (1 : ℝ) ε⁻¹, ((1 + τ) ^ α - 1) / τ ^ (1 + 2 * s)) +
          ∫ τ in Ioo (1 : ℝ) ε⁻¹, (-1 : ℝ) / τ ^ (1 + 2 * s) := by
        rw [← integral_add (hint1a.mono_set (Ioo_subset_Ioo_left hε1.le)) hint3]
        exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [max_eq_right (by linarith [hτ.1]), Real.zero_rpow hα0.ne']; ring
      linarith
    have hsub : ∫ τ in Ioo ε 1, (1 - τ) ^ (α - 1) / τ ^ (2 * s) =
        ∫ t in Ioi (ε / (1 - ε)), (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s) := by
      have him : (fun t : ℝ ↦ t / (1 + t)) '' Ioi (ε / (1 - ε)) = Ioo ε 1 := by
        ext τ; simp only [mem_image, mem_Ioi, mem_Ioo]; constructor
        · rintro ⟨t, ht, rfl⟩
          have ht0 : 0 < t := (div_pos hε0 (by linarith)).trans ht
          have ht' : ε < t * (1 - ε) := (div_lt_iff₀ (by linarith : 0 < 1 - ε)).mp ht
          exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
            (div_lt_one (by linarith)).mpr (by linarith)⟩
        · intro ⟨hετ, hτ1⟩
          refine ⟨τ / (1 - τ), (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith), ?_⟩
          have h1m : 1 - τ ≠ 0 := by linarith
          field_simp; ring
      have hφ_d : ∀ t ∈ Ioi (ε / (1 - ε)),
          HasDerivWithinAt (fun x : ℝ ↦ x / (1 + x)) (1 / (1 + t) ^ 2) (Ioi (ε / (1 - ε))) t := by
        intro t ht
        have ht0 : 0 < t := (div_pos hε0 (by linarith)).trans ht
        have h1 : 1 + t ≠ 0 := by linarith
        refine HasDerivAt.hasDerivWithinAt ?_
        convert (hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_add 1) h1 using 1; ring
      rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_d
        (fun x hx y hy hxy ↦ by
          have hx0 : 0 < x := (div_pos hε0 (by linarith)).trans hx
          have hy0 : 0 < y := (div_pos hε0 (by linarith)).trans hy
          linarith [(div_eq_div_iff (by linarith) (by linarith)).mp hxy])]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := (div_pos hε0 (by linarith)).trans ht
      have h1p : 0 < 1 + t := by linarith
      rw [smul_eq_mul, abs_of_pos (div_pos one_pos (sq_pos_of_pos h1p)),
        show 1 - t / (1 + t) = (1 + t)⁻¹ by field_simp [h1p.ne']; ring,
        Real.inv_rpow h1p.le, Real.div_rpow ht0.le h1p.le, ← Real.rpow_two,
        show (1 + t) ^ (2 * s - α - 1) =
          (1 + t) ^ (2 * s) / ((1 + t) ^ (2 : ℝ) * (1 + t) ^ (α - 1)) by
            rw [← Real.rpow_add h1p, ← Real.rpow_sub h1p]; congr 1; ring]
      have hp1 : (1 + t) ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1p _).ne'
      have hp2 : (1 + t) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos h1p _).ne'
      have hp3 : t ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
      field_simp
    have hrearr : (∫ t in Ioo ε ε⁻¹, (1 + t) ^ (α - 1) / t ^ (2 * s)) -
          ∫ t in Ioi (ε / (1 - ε)), (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s) =
        (∫ t in Ioo ε ε⁻¹, ((1 + t) ^ (α - 1) - (1 + t) ^ (2 * s - α - 1)) / t ^ (2 * s)) +
        (∫ t in Ioo ε (ε / (1 - ε)), (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s)) -
        ∫ t in Ioi ε⁻¹, (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s) := by
      rw [setIntegral_Ioi_split (hdiv_lt1.trans h1inv)
        (hint_mid.mono_set (Ioo_subset_Ioo_left hε_lt.le))
        (htail_int.mono_set (Ioi_subset_Ioi h1inv.le))]
      have hsm := setIntegral_Ioo_split hε_lt (hdiv_lt1.trans h1inv)
        (hint_mid.mono_set (Ioo_subset_Ioo_right (hdiv_lt1.trans h1inv).le))
        (hint_mid.mono_set (Ioo_subset_Ioo_left hε_lt.le))
      have hsq : ∫ t in Ioo ε ε⁻¹,
            ((1 + t) ^ (α - 1) - (1 + t) ^ (2 * s - α - 1)) / t ^ (2 * s) =
          (∫ t in Ioo ε ε⁻¹, (1 + t) ^ (α - 1) / t ^ (2 * s)) -
          ∫ t in Ioo ε ε⁻¹, (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s) := by
        rw [← integral_sub hint1b hint_mid]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ sub_div _ _ _
      linarith
    simp only [mul_div_assoc, neg_div, integral_const_mul, integral_neg, sub_self,
      Real.zero_rpow hα0.ne', Real.one_rpow, mul_one, zero_div, integral_zero, mul_zero,
      add_zero] at hI1 hI2 hI3
    rw [hcomb, hI1, hI2, hsub, show ∫ τ in Ioo (1 : ℝ) ε⁻¹, (-1 : ℝ) / τ ^ (1 + 2 * s) =
      -(∫ τ in Ioo (1 : ℝ) ε⁻¹, 1 / τ ^ (1 + 2 * s)) by
        rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring, hI3]
    rw [← hrearr]; ring
  have hlim_b1 : Tendsto
      (fun ε : ℝ ↦ ((1 + ε) ^ α + (1 - ε) ^ α - 2) / (2 * s * ε ^ (2 * s))) (𝓝[>] 0) (𝓝 0) := by
    let M : ℝ := |α * (α - 1)| * (max 1 ((3 / 2 : ℝ) ^ (α - 2)) + max 1 ((1 / 2 : ℝ) ^ (α - 2)))
    refine squeeze_zero_norm' (a := fun ε : ℝ ↦ (M / (2 * s)) * ε ^ (2 - 2 * s)) ?_
      (by simpa using (tendsto_rpow_nhdsGT_zero (p := 2 - 2 * s)
        (by linarith)).const_mul (M / (2 * s)))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hε.1 _))]
    calc |(1 + ε) ^ α + (1 - ε) ^ α - 2| / (2 * s * ε ^ (2 * s))
        ≤ M * ε ^ 2 / (2 * s * ε ^ (2 * s)) :=
          div_le_div_of_nonneg_right (abs_rpow_symm_second_diff_le hε.1.le hε.2.le)
            (mul_nonneg (by linarith) (Real.rpow_nonneg hε.1.le _))
      _ = (M / (2 * s)) * ε ^ (2 - 2 * s) := by rw [Real.rpow_sub hε.1, Real.rpow_two]; ring
  have hlim_b2 : Tendsto
      (fun ε : ℝ ↦ (2 - (1 + ε⁻¹) ^ α) / (2 * s * (ε⁻¹) ^ (2 * s))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (2 * ε ^ (2 * s) - ε ^ (2 * s - α) * (1 + ε) ^ α) / (2 * s))
        (𝓝[>] 0) (𝓝 0) := by
      have ha := (tendsto_rpow_nhdsGT_zero (p := 2 * s) (by linarith)).const_mul 2
      have h2' : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ α) (𝓝[>] 0) (𝓝 1) := by
        have hc' : ContinuousAt (fun ε : ℝ ↦ (1 + ε) ^ α) 0 :=
          (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
        simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
      have hb := (tendsto_rpow_nhdsGT_zero (p := 2 * s - α) (by linarith)).mul h2'
      simpa using (ha.sub hb).div_const (2 * s)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.inv_rpow hε.le, show 1 + ε⁻¹ = (1 + ε) / ε by field_simp [hε.ne']; ring,
      Real.div_rpow (by linarith) hε.le, Real.rpow_sub hε]
    have hp1 : ε ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have hp2 : ε ^ α ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have hs' : s ≠ 0 := hs0.ne'; field_simp
  have hlim_slice : Tendsto
      (fun ε : ℝ ↦ ∫ t in Ioo ε (ε / (1 - ε)), (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s))
      (𝓝[>] 0) (𝓝 0) := by
    let C : ℝ := max 1 ((2 : ℝ) ^ (2 * s - α - 1))
    refine squeeze_zero_norm' (a := fun ε : ℝ ↦ 2 * C * ε ^ (2 - 2 * s)) ?_
      (by simpa using (tendsto_rpow_nhdsGT_zero (p := 2 - 2 * s) (by linarith)).const_mul (2 * C))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε_lt : ε < ε / (1 - ε) := by rw [lt_div_iff₀ (by linarith [hε.2])]; nlinarith [hε.1]
    have hdiv_lt1 : ε / (1 - ε) < 1 := by rw [div_lt_one (by linarith [hε.2])]; linarith [hε.2]
    have hbd : ∀ t ∈ Ioo ε (ε / (1 - ε)),
        ‖(1 + t) ^ (2 * s - α - 1) / t ^ (2 * s)‖ ≤ C * ε ^ (-(2 * s)) := fun t ht ↦ by
      have ht0 : 0 < t := hε.1.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg ht0.le _)), div_eq_mul_inv, ← Real.rpow_neg ht0.le]
      exact mul_le_mul (one_add_rpow_le_Icc ht0.le (ht.2.trans hdiv_lt1).le)
        (Real.rpow_le_rpow_of_nonpos hε.1 ht.1.le (by linarith)) (Real.rpow_nonneg ht0.le _)
        (by positivity)
    have hint_le := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top hbd
    rw [Real.volume_real_Ioo_of_le hε_lt.le] at hint_le
    have hlen : ε / (1 - ε) - ε ≤ 2 * ε ^ 2 := by
      have h1m : 0 < 1 - ε := by linarith [hε.2]
      rw [show ε / (1 - ε) - ε = ε ^ 2 / (1 - ε) by field_simp [h1m.ne']; ring, div_le_iff₀ h1m]
      nlinarith [hε.2, sq_nonneg ε]
    calc ‖∫ t in Ioo ε (ε / (1 - ε)), (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s)‖
        ≤ C * ε ^ (-(2 * s)) * (ε / (1 - ε) - ε) := hint_le
      _ ≤ C * ε ^ (-(2 * s)) * (2 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hlen
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hε.1.le _))
      _ = 2 * C * ε ^ (2 - 2 * s) := by
          rw [Real.rpow_sub hε.1, Real.rpow_two, Real.rpow_neg hε.1.le]; ring
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
        ((1 + ε) ^ α + (1 - ε) ^ α - 2) / (2 * s * ε ^ (2 * s)) +
        (2 - (1 + ε⁻¹) ^ α) / (2 * s * (ε⁻¹) ^ (2 * s)) +
        (α / (2 * s)) *
          ((∫ t in Ioo ε ε⁻¹, ((1 + t) ^ (α - 1) - (1 + t) ^ (2 * s - α - 1)) / t ^ (2 * s)) +
           (∫ t in Ioo ε (ε / (1 - ε)), (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s)) -
           ∫ t in Ioi ε⁻¹, (1 + t) ^ (2 * s - α - 1) / t ^ (2 * s)))
      (𝓝[>] 0)
      (𝓝 ((α / (2 * s)) *
        ∫ t in Ioi (0 : ℝ), ((1 + t) ^ (α - 1) - (1 + t) ^ (2 * s - α - 1)) / t ^ (2 * s))) := by
    have htail := (tendsto_setIntegral_Ioi_atTop htail_int).comp tendsto_inv_nhdsGT_zero
    simpa using (hlim_b1.add hlim_b2).add
      ((((tendsto_setIntegral_Ioo_inv hq_int).add hlim_slice).sub htail).const_mul (α / (2 * s)))
  rw [barrierIntegral1D_def]
  exact tendsto_nhds_unique (tendsto_setIntegral_Ioo_inv hf_int)
    (hlim_rhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact (hstep ε hε).symm))

/-- For `s ∈ (0, 1)` and `0 < α < s`, `barrierIntegral1D s α < 0`. -/
theorem barrierIntegral1D_neg {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hα0 : 0 < α) (hαs : α < s) : barrierIntegral1D s α < 0 := by
  rw [barrierIntegral1D_eq hs0 hs1 hα0 (by linarith)]
  have hpos : 0 < ∫ τ in Ioi (0 : ℝ),
      -(((1 + τ) ^ (α - 1) - (1 + τ) ^ (2 * s - α - 1)) / τ ^ (2 * s)) :=
    setIntegral_pos_of_pos_on_Ioi (integrableOn_barrierIntegral1D_rhs hs1 hα0 (by linarith)).fun_neg
      fun τ (hτ : 0 < τ) ↦ by
        rw [neg_pos]; exact div_neg_of_neg_of_pos
          (sub_neg.mpr (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)))
          (Real.rpow_pos_of_pos hτ _)
  rw [integral_neg] at hpos
  exact mul_neg_of_pos_of_neg (div_pos hα0 (by linarith)) (by linarith)

/-- For `s ∈ (0, 1)`, `barrierIntegral1D s s = 0`. -/
theorem barrierIntegral1D_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    barrierIntegral1D s s = 0 := by
  rw [barrierIntegral1D_eq hs0 hs1 hs0 (by linarith)]
  have hzero : (fun τ : ℝ ↦ ((1 + τ) ^ (s - 1) - (1 + τ) ^ (2 * s - s - 1)) / τ ^ (2 * s)) =
      fun _ ↦ (0 : ℝ) := by ext τ; rw [show 2 * s - s - 1 = s - 1 by ring, sub_self, zero_div]
  rw [hzero, integral_zero, mul_zero]

/-- For `s ∈ (0, 1)` and `s < α < 2s`, `0 < barrierIntegral1D s α`. -/
theorem barrierIntegral1D_pos {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsα : s < α) (hα2s : α < 2 * s) : 0 < barrierIntegral1D s α := by
  rw [barrierIntegral1D_eq hs0 hs1 (hs0.trans hsα) hα2s]
  refine mul_pos (div_pos (hs0.trans hsα) (by linarith)) ?_
  refine setIntegral_pos_of_pos_on_Ioi
    (integrableOn_barrierIntegral1D_rhs hs1 (hs0.trans hsα) hα2s) fun τ (hτ : 0 < τ) ↦ ?_
  exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)))
    (Real.rpow_pos_of_pos hτ _)

end Papers.arxiv_2310_11111
