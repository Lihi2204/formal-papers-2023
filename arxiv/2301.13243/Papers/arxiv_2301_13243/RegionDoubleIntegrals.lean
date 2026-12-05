module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ahmadi Almasi, Hamid Jafarkhani,
   "Reconfigurable Intelligent Surface-Aided NOMA with Limited Feedback", arXiv:2301.13243 (v1),
   https://arxiv.org/abs/2301.13243. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13243.IntegralBounds
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional-on-$\eta$ Double-Integral Bounds and Beta Moments

This module formalizes the conditional-on-$\eta$ region double-integral SNR loss bounds
across Super Regions II and III and the Beta-distribution moments for the RVQ gain ratio
$\eta$ in Section IV.B–C and Appendices A–C of Almasi and Jafarkhani (`arXiv:2301.13243v1`).

## Main declarations

* `Papers.arxiv_2301_13243.regionIIA_double_integral_le`,
  `Papers.arxiv_2301_13243.regionIIB_double_integral_le`,
  `Papers.arxiv_2301_13243.regionIIC_double_integral_le`,
  `Papers.arxiv_2301_13243.regionIID_double_integral_le`: conditional-on-$\eta$
  double-integral upper bounds across Subregions II.A–II.D.
* `Papers.arxiv_2301_13243.regionIIIA_double_integral_le`,
  `Papers.arxiv_2301_13243.regionIIIB_double_integral_le`,
  `Papers.arxiv_2301_13243.regionIIIC_double_integral_h2_le`,
  `Papers.arxiv_2301_13243.regionIIIC_double_integral_le`: conditional-on-$\eta$
  double-integral upper bounds across Subregions III.A–III.C.
* `Papers.arxiv_2301_13243.integrable_inv_sqrt_betaMeasure`,
  `Papers.arxiv_2301_13243.integral_inv_sqrt_betaMeasure`,
  `Papers.arxiv_2301_13243.integrable_one_sub_div_sqrt_betaMeasure`,
  `Papers.arxiv_2301_13243.integral_one_sub_div_sqrt_betaMeasure`,
  `Papers.arxiv_2301_13243.integrable_one_sub_mul_sqrt_betaMeasure`,
  `Papers.arxiv_2301_13243.integral_one_sub_mul_sqrt_betaMeasure`: integrability and exact
  expectations of $1/\sqrt{\eta}$, $(1-\eta)/\sqrt{\eta}$, and $(1-\eta)\sqrt{\eta}$ under
  $\mathrm{Beta}(r_1, r_2)$.

## Source correspondence

* `main.tex` (Section IV.B–C, lines 265–291; Appendices A–C,
  lines 361–464): `\label{eq_XIIB_new}`, `\label{eq:eta_beta}`.

## Formalization Notes

1. In Lemma 2 and Appendix C of `arXiv:2301.13243v1`, evaluating
   $L_1 \int_{D/\eta}^\infty f_{H_2}(H_2)\,dH_2$ yields `constC12Repaired` rather than
   `constC12Paper` (differing by $\frac{3 N C_2}{4}$, strictly smaller when $3 N C_2 < 4$), and
   each upper-tail incomplete gamma integral retains the full polynomial $\sum_{k=0}^m u_0^k / k!$.
2. In Lemma 1 and Appendix A of `arXiv:2301.13243v1`, integrating $\delta \frac{H_2}{H_1} f_{H_1}$
   over $(\delta, D]$ yields $\frac{1}{L_1} \mathrm{E}_1(\delta / L_1)$, giving
   $\frac{C_5}{L_1} \delta \sqrt{(2^B - 1)\delta}\,\mathrm{E}_1(\delta / L_1)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_13243

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology

/-! ### Conditional-on-$\eta$ Double-Integral SNR Bounds -/

private lemma le_two_pow_sub_one_mul {B : ℕ} (hB : 1 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    δ ≤ (((2 : ℝ) ^ B) - 1) * δ := by
  have : (2 : ℝ) ≤ (2 : ℝ) ^ B := (pow_one 2).symm.trans_le (pow_le_pow_right₀ (by norm_num) hB)
  nlinarith

private lemma exp_sub_exp_mem_unit {L1 a b : ℝ} (hL1 : 0 < L1) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ Real.exp (-a / L1) - Real.exp (-b / L1) ∧ Real.exp (-a / L1) - Real.exp (-b / L1) ≤ 1 := by
  have hle1 : Real.exp (-a / L1) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha) hL1.le)
  have hle2 : Real.exp (-b / L1) ≤ Real.exp (-a / L1) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg hab) hL1.le)
  exact ⟨sub_nonneg.2 hle2, by linarith [Real.exp_nonneg (-b / L1)]⟩

private lemma integral_Ioc_inv_mul_exp_pdf_le {L1 δ D : ℝ} (hL1 : 0 < L1) (hδ : 0 < δ) :
    ∫ h1 in Set.Ioc δ D, (1 / h1) * ((1 / L1) * Real.exp (-h1 / L1)) ≤
      (1 / L1) * Real.expIntegralE1 (δ / L1) := by
  have hsub : Set.Ioc δ D ⊆ Set.Ioi δ := fun _ hh1 ↦ hh1.1
  refine (setIntegral_mono_set (integrableOn_inv_mul_exp_pdf hδ hL1) ?_
    (Eventually.of_forall hsub)).trans_eq (integral_Ioi_inv_mul_exp_pdf hδ hL1)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h1 (hh1 : δ < h1)
  have hh1_pos : 0 < h1 := hδ.trans hh1; positivity

private lemma integrableOn_mul_bounded {g w : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : IntegrableOn g s) (hw_meas : Measurable w) (hw_bound : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1) :
    IntegrableOn (fun x : ℝ ↦ g x * w x) s := by
  refine Integrable.mono hg (hg.aestronglyMeasurable.mul hw_meas.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bound x hx).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw_bound x hx).2

private lemma integral_le_of_eq_mul_exp {L1 : ℝ} (hL1 : 0 < L1) {s : Set ℝ} (hs : MeasurableSet s)
    (hs_nn : ∀ x ∈ s, 0 ≤ x) {F G : ℝ → ℝ} (hG_int : IntegrableOn G s)
    (hG_nn : ∀ x ∈ s, 0 ≤ G x) (heq : ∀ x ∈ s, F x = G x * Real.exp (-x / L1)) :
    ∫ x in s, F x ≤ ∫ x in s, G x := by
  have hb : ∀ x ∈ s, 0 ≤ Real.exp (-x / L1) ∧ Real.exp (-x / L1) ≤ 1 := fun x hx ↦
    ⟨Real.exp_nonneg _,
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hs_nn x hx)) hL1.le)⟩
  refine (setIntegral_mono_on ((integrableOn_mul_bounded hs hG_int (by fun_prop) hb).congr_fun
      (fun x hx ↦ (heq x hx).symm) hs) hG_int hs fun x hx ↦ ?_)
  · rw [heq x hx]; exact mul_le_of_le_one_right (hG_nn x hx) (hb x hx).2

private lemma integral_Ioc_h2_f1_f2_eq (L1 : ℝ) (N : ℕ) (L2 Lg a b h2 : ℝ) :
    (∫ h1 in Set.Ioc a b, h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
      (h2 * risMaxGainPDF N L2 Lg h2) * ∫ h1 in Set.Ioc a b, (1 / L1) * Real.exp (-h1 / L1) := by
  rw [show (fun h1 : ℝ ↦ h2 * ((1 / L1) * Real.exp (-h1 / L1)) * risMaxGainPDF N L2 Lg h2) =
      fun h1 : ℝ ↦ (h2 * risMaxGainPDF N L2 Lg h2) * ((1 / L1) * Real.exp (-h1 / L1)) by
    funext h1; ring, integral_const_mul]

private lemma integral_Ioc_double_exp_le {L1 c d : ℝ} (hL1 : 0 < L1)
    {f2 bound a b : ℝ → ℝ} (hg : IntegrableOn (fun h2 : ℝ ↦ h2 * f2 h2) (Set.Ioc c d))
    (hb_int : IntegrableOn bound (Set.Ioc c d)) (ha_m : Measurable a) (hb_m : Measurable b)
    (hab : ∀ h2 ∈ Set.Ioc c d, 0 ≤ a h2 ∧ a h2 ≤ b h2)
    (hinner : ∀ h2 ∈ Set.Ioc c d,
      (∫ h1 in Set.Ioc (a h2) (b h2), h2 * ((1 / L1) * Real.exp (-h1 / L1)) * f2 h2) ≤ bound h2) :
    ∫ h2 in Set.Ioc c d,
      (∫ h1 in Set.Ioc (a h2) (b h2), h2 * ((1 / L1) * Real.exp (-h1 / L1)) * f2 h2) ≤
        ∫ h2 in Set.Ioc c d, bound h2 := by
  have heq : ∀ h2 ∈ Set.Ioc c d,
      (∫ h1 in Set.Ioc (a h2) (b h2), h2 * ((1 / L1) * Real.exp (-h1 / L1)) * f2 h2) =
        (h2 * f2 h2) * (Real.exp (-a h2 / L1) - Real.exp (-b h2 / L1)) := fun h2 hh2 ↦ by
    rw [show (fun h1 : ℝ ↦ h2 * ((1 / L1) * Real.exp (-h1 / L1)) * f2 h2) =
        fun h1 : ℝ ↦ (h2 * f2 h2) * ((1 / L1) * Real.exp (-h1 / L1)) by funext h1; ring,
      integral_const_mul, integral_Ioc_exp_pdf hL1 (hab h2 hh2).1 (hab h2 hh2).2]
  exact setIntegral_mono_on ((integrableOn_mul_bounded measurableSet_Ioc hg (by fun_prop)
      (fun h2 hh2 ↦ exp_sub_exp_mem_unit hL1 (hab h2 hh2).1 (hab h2 hh2).2)).congr_fun
      (fun h2 hh2 ↦ (heq h2 hh2).symm) measurableSet_Ioc) hb_int measurableSet_Ioc hinner

private lemma integrableOn_Ioc_risMaxGainPDF_pow {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg a b : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    IntegrableOn (fun h : ℝ ↦ h ^ p * risMaxGainPDF N L2 Lg h) (Set.Ioc a b) :=
  IntegrableOn.congr_fun
    ((integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg hb (p := (p : ℤ))
      (by omega)).mono_set fun _ hh ↦ ⟨ha.trans_lt hh.1, hh.2⟩)
    (fun _ _ ↦ by rw [zpow_natCast]) measurableSet_Ioc

private lemma integrableOn_Ioc_id_mul_risMaxGainPDF {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntegrableOn (fun h : ℝ ↦ h * risMaxGainPDF N L2 Lg h) (Set.Ioc a b) := by
  simpa using integrableOn_Ioc_risMaxGainPDF_pow hN hNeven hL2 hLg ha hb 1

private lemma integral_Ioc_risMaxGainPDF_le_of_nonneg {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg a b : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℤ} (hp : 2 ≤ 3 * (N : ℤ) + 4 * p) :
    ∫ h in Set.Ioc a b, h ^ p * risMaxGainPDF N L2 Lg h ≤
      (risConstC1 N * risScaleC2 L2 Lg ^ (2 * p - 1) /
          (2 : ℝ) ^ (((3 * (N : ℤ) + 4 * p - 2) / 2).toNat)) *
        ((((3 * (N : ℤ) + 4 * p - 2) / 2).toNat.factorial : ℝ)) * Real.sqrt b := by
  refine (setIntegral_mono_set (s := Set.Ioc a b) (t := Set.Ioc 0 b)
    (integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg hb hp) ?_
    (Eventually.of_forall fun _ hh ↦ ⟨ha.trans_lt hh.1, hh.2⟩)).trans
    (integral_Ioc_zpow_mul_risMaxGainPDF_le hN hNeven hL2 hLg hb hp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  exact mul_nonneg (zpow_nonneg hh.1.le p) (risMaxGainPDF_nonneg N hL2 hLg h)

private lemma integral_Ioc_pow_mul_risMaxGainPDF_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg a b : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    ∫ h in Set.Ioc a b, h ^ p * risMaxGainPDF N L2 Lg h ≤
      (risConstC1 N * risScaleC2 L2 Lg ^ (2 * (p : ℤ) - 1) /
          (2 : ℝ) ^ ((3 * N + 4 * p - 2) / 2)) *
        (((3 * N + 4 * p - 2) / 2).factorial : ℝ) * Real.sqrt b := by
  have hm : ((3 * (N : ℤ) + 4 * (p : ℤ) - 2) / 2).toNat = (3 * N + 4 * p - 2) / 2 := by
    obtain ⟨M, rfl⟩ := hNeven; omega
  have h :=
    integral_Ioc_risMaxGainPDF_le_of_nonneg hN hNeven hL2 hLg ha hb (p := (p : ℤ)) (by omega)
  rw [hm] at h
  rwa [show (fun h : ℝ ↦ h ^ p * risMaxGainPDF N L2 Lg h) =
    fun h : ℝ ↦ h ^ (p : ℤ) * risMaxGainPDF N L2 Lg h by funext x; rw [zpow_natCast]]

private lemma integral_Ioc_id_mul_risMaxGainPDF_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg a b : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ h in Set.Ioc a b, h * risMaxGainPDF N L2 Lg h ≤ constC5' N L2 Lg * Real.sqrt b := by
  obtain ⟨M, rfl⟩ := hNeven
  have h := integral_Ioc_pow_mul_risMaxGainPDF_le hN ⟨M, rfl⟩ hL2 hLg ha hb 1
  simp only [pow_one, Nat.cast_one, mul_one, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one,
    show (3 * (M + M) + 4 - 2) / 2 = (3 * (M + M) + 2) / 2 by omega] at h
  rwa [← constC5'_def] at h

private lemma integral_Ioc_inv_mul_risMaxGainPDF_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg a b : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ h in Set.Ioc a b, h⁻¹ * risMaxGainPDF N L2 Lg h ≤
      (risConstC1 N / ((2 : ℝ) ^ ((3 * N - 6) / 2) * risScaleC2 L2 Lg ^ 3)) *
        (((3 * N - 6) / 2).factorial : ℝ) * Real.sqrt b := by
  have h := integral_Ioc_risMaxGainPDF_le_of_nonneg hN hNeven hL2 hLg ha hb (p := -1) (by omega)
  rw [show ((3 * (N : ℤ) + 4 * (-1 : ℤ) - 2) / 2).toNat = (3 * N - 6) / 2 by
      obtain ⟨M, rfl⟩ := hNeven; omega,
    show risScaleC2 L2 Lg ^ (2 * (-1 : ℤ) - 1) = (risScaleC2 L2 Lg ^ 3)⁻¹ by
      rw [show 2 * (-1 : ℤ) - 1 = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast],
    show (fun h : ℝ ↦ h⁻¹ * risMaxGainPDF N L2 Lg h) =
      fun h : ℝ ↦ h ^ (-1 : ℤ) * risMaxGainPDF N L2 Lg h by funext x; rw [zpow_neg_one]] at *
  exact h.trans_eq (by ring)

private lemma integral_Ioi_risMaxGainPDF_mono_div {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg D η : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hD : 0 < D) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (p : ℕ) :
    ∫ h in Set.Ioi (D / η), h ^ p * risMaxGainPDF N L2 Lg h ≤
      ∫ h in Set.Ioi D, h ^ p * risMaxGainPDF N L2 Lg h := by
  refine setIntegral_mono_set (s := Set.Ioi (D / η)) (t := Set.Ioi D)
    (integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg hD p) ?_
    (Eventually.of_forall (Set.Ioi_subset_Ioi (by rw [le_div_iff₀ hη0]; nlinarith)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h (hh : D < h)
  exact mul_nonneg (pow_nonneg (hD.trans hh).le p) (risMaxGainPDF_nonneg N hL2 hLg h)

private lemma integral_Ioi_div_id_mul_risMaxGainPDF_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg D η : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hD : 0 < D) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∫ h2 in Set.Ioi (D / η), h2 * risMaxGainPDF N L2 Lg h2 ≤
      constC11 N L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
        ∑ k ∈ Finset.range ((3 * N + 4) / 2),
          (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  have hm := (integral_Ioi_risMaxGainPDF_mono_div hN hNeven hL2 hLg hD hη0 hη1 1).trans
    (integral_Ioi_pow_mul_risMaxGainPDF_le hN hNeven hL2 hLg hD 1)
  rw [show (3 * N + 4 * 1) / 2 = (3 * N + 4) / 2 by ring_nf,
    show (3 * N + 4 * 1 - 2) / 2 = (3 * N + 2) / 2 by obtain ⟨M, rfl⟩ := hNeven; omega] at hm
  have hC1 := risConstC1_pos (by omega : 1 ≤ N); have hC2 := risScaleC2_pos hL2 hLg
  have hfac : (((3 * N + 2) / 2).factorial : ℝ) ≤ (((3 * N + 4) / 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hsum_nn : 0 ≤ Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
      ∑ k ∈ Finset.range ((3 * N + 4) / 2),
        (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) :=
    mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun k _ ↦ by positivity)
  refine (setIntegral_congr_fun measurableSet_Ioi fun h2 _ ↦ ?_).trans_le (hm.trans ?_)
  · rw [pow_one]
  · rw [constC11_def]; gcongr

private lemma integral_Ioc_prod_lt_eq {N : ℕ} {L2 Lg δ D η : ℝ} (hη0 : 0 < η)
    (g : ℝ → ℝ) {h1 : ℝ} (hh1 : h1 ∈ Set.Ioc δ D) :
    (∫ h2 : ℝ, ({p : ℝ × ℝ | p.1 < η * p.2} : Set (ℝ × ℝ)).indicator
        (fun p : ℝ × ℝ ↦ g p.1 * (p.2 * risMaxGainPDF N L2 Lg p.2)) (h1, h2)
      ∂(volume.restrict (Set.Ioc (δ / η) (D / η)))) =
      ∫ h2 in Set.Ioc (h1 / η) (D / η), g h1 * (h2 * risMaxGainPDF N L2 Lg h2) := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1; funext h2; simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq]
  have hδη : δ / η < h1 / η := div_lt_div_of_pos_right hh1.1 hη0
  by_cases hlt : h1 < η * h2
  · simp only [hlt, (div_lt_iff₀' hη0).2 hlt, hδη.trans ((div_lt_iff₀' hη0).2 hlt), true_and,
      ↓reduceIte]
  · simp only [hlt, show ¬(h1 / η < h2) from fun h ↦ hlt ((div_lt_iff₀' hη0).1 h), false_and,
      ↓reduceIte, ite_self]

private lemma integrableOn_Ioc_prod_lt {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg δ D η : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hδ : 0 < δ) (hδD : δ ≤ D) (hη0 : 0 < η)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc δ D)) :
    IntegrableOn (fun h1 : ℝ ↦
      ∫ h2 in Set.Ioc (h1 / η) (D / η), g h1 * (h2 * risMaxGainPDF N L2 Lg h2)) (Set.Ioc δ D) :=
  IntegrableOn.congr_fun (((hg.mul_prod (integrableOn_Ioc_id_mul_risMaxGainPDF hN hNeven hL2 hLg
      (δ / η) (D / η) (by positivity) (div_nonneg (hδ.trans_le hδD).le hη0.le))).indicator
      (measurableSet_lt measurable_fst (measurable_snd.const_mul η))).integral_prod_left)
    (fun _ hh1 ↦ integral_Ioc_prod_lt_eq hη0 g hh1) measurableSet_Ioc

/-- Region II.A conditional-on-$\eta$ double-integral upper bound. -/
theorem regionIIA_double_integral_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    ∫ h2 in Set.Ioc (δ / η) (D / η), ∫ h1 in Set.Ioi h2,
      ((1 - η) * h1 + δ * (h1 / h2)) * f1 h1 * f2 h2
      ≤ constC6' N L1 L2 Lg * ((1 - η) / Real.sqrt η) * Real.sqrt D +
          constC9' N L1 L2 Lg * (1 / Real.sqrt η) * (δ * Real.sqrt D) := by
  intro D f1 f2
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul hB hδ)
  have h1η : 0 ≤ 1 - η := sub_nonneg.2 hη1
  have hinner_eq : ∀ h2 ∈ Set.Ioc (δ / η) (D / η),
      (∫ h1 in Set.Ioi h2, ((1 - η) * h1 + δ * (h1 / h2)) * f1 h1 * f2 h2) =
        ((1 - η) * (h2 * f2 h2) + (1 - η) * L1 * f2 h2 +
          (δ * f2 h2 + δ * L1 * (h2⁻¹ * f2 h2))) * Real.exp (-h2 / L1) := by
    intro h2 hh2
    have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
    rw [show (fun h1 : ℝ ↦ ((1 - η) * h1 + δ * (h1 / h2)) * f1 h1 * f2 h2) =
        fun h1 : ℝ ↦ ((1 - η + δ / h2) * f2 h2) * (h1 * f1 h1) by funext h1; ring,
      integral_const_mul, integral_Ioi_mul_exp_pdf hL1 hh2_pos.le]
    field_simp [hh2_pos.ne']
  have hδη0 : 0 ≤ δ / η := by positivity
  have hDη0 : 0 ≤ D / η := by positivity
  have hf2_1 := integrableOn_Ioc_id_mul_risMaxGainPDF hN hNeven hL2 hLg (δ / η) (D / η) hδη0 hDη0
  have hf2_0 : IntegrableOn f2 (Set.Ioc (δ / η) (D / η)) := by
    simpa using integrableOn_Ioc_risMaxGainPDF_pow hN hNeven hL2 hLg hδη0 hDη0 0
  have hf2_m1 : IntegrableOn (fun h2 : ℝ ↦ h2⁻¹ * f2 h2) (Set.Ioc (δ / η) (D / η)) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg hDη0 (p := -1)
        (by omega)).mono_set fun _ hh ↦ ⟨hδη0.trans_lt hh.1, hh.2⟩)
      (fun _ _ ↦ by rw [zpow_neg_one]) measurableSet_Ioc
  let g12 : ℝ → ℝ := fun h2 ↦ (1 - η) * (h2 * f2 h2) + (1 - η) * L1 * f2 h2
  let g34 : ℝ → ℝ := fun h2 ↦ δ * f2 h2 + δ * L1 * (h2⁻¹ * f2 h2)
  have h12 : IntegrableOn g12 (Set.Ioc (δ / η) (D / η)) :=
    (hf2_1.const_mul (1 - η)).add (hf2_0.const_mul ((1 - η) * L1))
  have h34 : IntegrableOn g34 (Set.Ioc (δ / η) (D / η)) :=
    (hf2_0.const_mul δ).add (hf2_m1.const_mul (δ * L1))
  have houter : (∫ h2 in Set.Ioc (δ / η) (D / η), ∫ h1 in Set.Ioi h2,
      ((1 - η) * h1 + δ * (h1 / h2)) * f1 h1 * f2 h2) ≤
      ∫ h2 in Set.Ioc (δ / η) (D / η), (g12 + g34) h2 :=
    integral_le_of_eq_mul_exp hL1 measurableSet_Ioc
      (fun _ hh2 ↦ ((div_pos hδ hη0).trans hh2.1).le) (h12.add h34)
      (fun h2 hh2 ↦ by
        have : 0 < h2 := (div_pos hδ hη0).trans hh2.1
        have : 0 ≤ f2 h2 := risMaxGainPDF_nonneg N hL2 hLg h2
        dsimp only [g12, g34]; simp only [Pi.add_apply]; positivity) hinner_eq
  have hlin : (∫ h2 in Set.Ioc (δ / η) (D / η), (g12 + g34) h2) =
      (1 - η) * (∫ h2 in Set.Ioc (δ / η) (D / η), h2 * f2 h2) +
        (1 - η) * L1 * (∫ h2 in Set.Ioc (δ / η) (D / η), f2 h2) +
        (δ * (∫ h2 in Set.Ioc (δ / η) (D / η), f2 h2) +
          δ * L1 * (∫ h2 in Set.Ioc (δ / η) (D / η), h2⁻¹ * f2 h2)) := by
    change (∫ h2 in Set.Ioc (δ / η) (D / η), g12 h2 + g34 h2) = _
    rw [integral_add h12 h34,
      integral_add (hf2_1.const_mul (1 - η)) (hf2_0.const_mul ((1 - η) * L1)),
      integral_add (hf2_0.const_mul δ) (hf2_m1.const_mul (δ * L1)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hlin] at houter
  have hb1 := integral_Ioc_id_mul_risMaxGainPDF_le hN hNeven hL2 hLg hδη0 hDη0
  have hb0 : ∫ h in Set.Ioc (δ / η) (D / η), f2 h ≤
      (risConstC1 N / ((2 : ℝ) ^ ((3 * N - 2) / 2) * risScaleC2 L2 Lg)) *
        (((3 * N - 2) / 2).factorial : ℝ) * Real.sqrt (D / η) := by
    have h := integral_Ioc_pow_mul_risMaxGainPDF_le hN hNeven hL2 hLg hδη0 hDη0 0
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_sub, zpow_neg_one, add_zero] at h
    exact h.trans_eq (by ring)
  have hbm1 := integral_Ioc_inv_mul_risMaxGainPDF_le hN hNeven hL2 hLg hδη0 hDη0
  have hsqrt : Real.sqrt (D / η) = Real.sqrt D / Real.sqrt η := Real.sqrt_div hD_pos.le η
  have hterm1 : (1 - η) * (∫ h2 in Set.Ioc (δ / η) (D / η), h2 * f2 h2) +
      (1 - η) * L1 * (∫ h2 in Set.Ioc (δ / η) (D / η), f2 h2) ≤
      constC6' N L1 L2 Lg * ((1 - η) / Real.sqrt η) * Real.sqrt D :=
    (add_le_add (mul_le_mul_of_nonneg_left hb1 h1η)
      (mul_le_mul_of_nonneg_left hb0 (by positivity))).trans_eq
      (by rw [hsqrt, constC6'_def, constC5'_def]; ring)
  have hterm2 : δ * (∫ h2 in Set.Ioc (δ / η) (D / η), f2 h2) +
      δ * L1 * (∫ h2 in Set.Ioc (δ / η) (D / η), h2⁻¹ * f2 h2) ≤
      constC9' N L1 L2 Lg * (1 / Real.sqrt η) * (δ * Real.sqrt D) :=
    (add_le_add (mul_le_mul_of_nonneg_left hb0 hδ.le)
      (mul_le_mul_of_nonneg_left hbm1 (by positivity))).trans_eq (by rw [hsqrt, constC9'_def]; ring)
  linarith

/-- Region II.B conditional-on-$\eta$ double-integral upper bound. -/
theorem regionIIB_double_integral_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    ∫ h2 in Set.Ioc (δ / η) (D / η), ∫ h1 in Set.Ioc (η * h2) h2,
      h2 * f1 h1 * f2 h2
      ≤ constC7' N L1 L2 Lg * ((1 - η) / Real.sqrt η) * Real.sqrt D := by
  intro D f1 f2
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul hB hδ)
  have h1η : 0 ≤ 1 - η := sub_nonneg.2 hη1
  have hδη0 : 0 ≤ δ / η := by positivity
  have hDη0 : 0 ≤ D / η := by positivity
  have hinner_le : ∀ h2 ∈ Set.Ioc (δ / η) (D / η),
      (∫ h1 in Set.Ioc (η * h2) h2, h2 * f1 h1 * f2 h2) ≤ ((1 - η) / L1) * (h2 ^ 2 * f2 h2) := by
    intro h2 hh2
    have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
    rw [integral_Ioc_h2_f1_f2_eq]
    have hcoeff_nn : 0 ≤ h2 * f2 h2 := mul_nonneg hh2_pos.le (risMaxGainPDF_nonneg N hL2 hLg h2)
    have hf1_le := integral_Ioc_exp_pdf_le_div hL1 (by positivity : 0 ≤ η * h2)
      (mul_le_of_le_one_left hh2_pos.le hη1)
    exact (mul_le_mul_of_nonneg_left hf1_le hcoeff_nn).trans_eq (by ring)
  refine (integral_Ioc_double_exp_le hL1
    (integrableOn_Ioc_id_mul_risMaxGainPDF hN hNeven hL2 hLg (δ / η) (D / η) hδη0 hDη0)
    ((integrableOn_Ioc_risMaxGainPDF_pow hN hNeven hL2 hLg hδη0 hDη0 2).const_mul ((1 - η) / L1))
    (by fun_prop) measurable_id (fun h2 hh2 ↦ by
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      exact ⟨mul_nonneg hη0.le hh2_pos.le, mul_le_of_le_one_left hh2_pos.le hη1⟩)
    hinner_le).trans ?_
  rw [integral_const_mul]
  have hb2 := integral_Ioc_pow_mul_risMaxGainPDF_le hN hNeven hL2 hLg hδη0 hDη0 2
  rw [show (2 * ((2 : ℕ) : ℤ) - 1) = (3 : ℕ) by norm_num, zpow_natCast,
    show (3 * N + 4 * 2 - 2) / 2 = (3 * N + 6) / 2 by omega] at hb2
  refine (mul_le_mul_of_nonneg_left hb2 (by positivity)).trans_eq ?_
  rw [Real.sqrt_div hD_pos.le η, constC7'_def]; ring

/-- Region II.C conditional-on-$\eta$ double-integral upper bound. -/
theorem regionIIC_double_integral_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) (hη0 : 0 < η) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    (∫ h2 in Set.Ioc (δ / η) (2 * δ / η), ∫ h1 in Set.Ioc δ (η * h2),
      h2 * f1 h1 * f2 h2) +
    (∫ h2 in Set.Ioc (2 * δ / η) (D / η), ∫ h1 in Set.Ioc (η * h2 - δ) (η * h2),
      h2 * f1 h1 * f2 h2)
      ≤ constC10' N L1 L2 Lg * (1 / Real.sqrt η) * (δ * Real.sqrt D) +
          constC5' N L2 Lg * (1 / Real.sqrt η) * Real.sqrt (2 * δ) := by
  intro D f1 f2
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul hB hδ)
  have hδη0 : 0 ≤ δ / η := by positivity
  have h2δη0 : 0 ≤ 2 * δ / η := by positivity
  have hDη0 : 0 ≤ D / η := by positivity
  have hinner1 : ∀ h2 ∈ Set.Ioc (δ / η) (2 * δ / η),
      (∫ h1 in Set.Ioc δ (η * h2), h2 * f1 h1 * f2 h2) ≤ h2 * f2 h2 := by
    intro h2 hh2
    have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
    rw [integral_Ioc_h2_f1_f2_eq]
    simpa [f2] using mul_le_mul_of_nonneg_left
      (integral_Ioc_exp_pdf_le_one hL1 hδ.le ((div_lt_iff₀' hη0).1 hh2.1).le)
      (mul_nonneg hh2_pos.le (risMaxGainPDF_nonneg N hL2 hLg h2))
  have hinner2 : ∀ h2 ∈ Set.Ioc (2 * δ / η) (D / η),
      (∫ h1 in Set.Ioc (η * h2 - δ) (η * h2), h2 * f1 h1 * f2 h2) ≤ (δ / L1) * (h2 * f2 h2) := by
    intro h2 hh2
    have hh2_pos : 0 < h2 := (div_pos (by positivity) hη0).trans hh2.1
    have h2δ : 2 * δ < η * h2 := (div_lt_iff₀' hη0).1 hh2.1
    rw [integral_Ioc_h2_f1_f2_eq]
    have hcoeff_nn : 0 ≤ h2 * f2 h2 := mul_nonneg hh2_pos.le (risMaxGainPDF_nonneg N hL2 hLg h2)
    have hf1_le := integral_Ioc_exp_pdf_le_div hL1 (by linarith : 0 ≤ η * h2 - δ)
      (by linarith : η * h2 - δ ≤ η * h2)
    exact (mul_le_mul_of_nonneg_left hf1_le hcoeff_nn).trans_eq (by ring)
  have hf2_1a :=
    integrableOn_Ioc_id_mul_risMaxGainPDF hN hNeven hL2 hLg (δ / η) (2 * δ / η) hδη0 h2δη0
  have hf2_1b :=
    integrableOn_Ioc_id_mul_risMaxGainPDF hN hNeven hL2 hLg (2 * δ / η) (D / η) h2δη0 hDη0
  have h1_le : (∫ h2 in Set.Ioc (δ / η) (2 * δ / η),
      ∫ h1 in Set.Ioc δ (η * h2), h2 * f1 h1 * f2 h2) ≤
      constC5' N L2 Lg * (1 / Real.sqrt η) * Real.sqrt (2 * δ) := by
    refine ((integral_Ioc_double_exp_le hL1 hf2_1a hf2_1a measurable_const (by fun_prop)
        (fun h2 hh2 ↦ ⟨hδ.le, ((div_lt_iff₀' hη0).1 hh2.1).le⟩) hinner1).trans
      (integral_Ioc_id_mul_risMaxGainPDF_le hN hNeven hL2 hLg hδη0 h2δη0)).trans_eq ?_
    rw [Real.sqrt_div (by positivity : 0 ≤ 2 * δ) η]; ring
  have h2_le : (∫ h2 in Set.Ioc (2 * δ / η) (D / η),
      ∫ h1 in Set.Ioc (η * h2 - δ) (η * h2), h2 * f1 h1 * f2 h2) ≤
      constC10' N L1 L2 Lg * (1 / Real.sqrt η) * (δ * Real.sqrt D) := by
    refine (integral_Ioc_double_exp_le hL1 hf2_1b (hf2_1b.const_mul (δ / L1))
      (by fun_prop) (by fun_prop)
      (fun h2 hh2 ↦ by have h2δ := (div_lt_iff₀' hη0).1 hh2.1; exact ⟨by linarith, by linarith⟩)
      hinner2).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (integral_Ioc_id_mul_risMaxGainPDF_le hN hNeven hL2 hLg h2δη0 hDη0)
      (by positivity)).trans_eq ?_
    rw [Real.sqrt_div hD_pos.le η, constC10'_def, constC5'_def]; ring
  linarith

/-- Region II.D conditional-on-$\eta$ double-integral upper bound. -/
theorem regionIID_double_integral_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    ∫ h1 in Set.Ioc δ D, ∫ h2 in Set.Ioc (h1 / η) (D / η),
      ((1 - η) * h2 + δ * (h2 / h1)) * f1 h1 * f2 h2
      ≤ constC7' N L1 L2 Lg * ((1 - η) * Real.sqrt η) * Real.sqrt D +
          (constC5' N L2 Lg / L1) * (1 / Real.sqrt η) *
            (δ * Real.sqrt D * Real.expIntegralE1 (δ / L1)) := by
  intro D f1 f2
  have hδD : δ ≤ D := le_two_pow_sub_one_mul hB hδ
  have hD_pos : 0 < D := hδ.trans_le hδD
  have h1η : 0 ≤ 1 - η := sub_nonneg.2 hη1
  have hδη0 : 0 ≤ δ / η := by positivity
  have hDη0 : 0 ≤ D / η := by positivity
  let μ1 : Measure ℝ := volume.restrict (Set.Ioc δ D)
  let μ2 : Measure ℝ := volume.restrict (Set.Ioc (δ / η) (D / η))
  have hf1_int : Integrable f1 μ1 := integrableOn_exp_pdf_Ioc L1 δ D
  have hf2_int : Integrable (fun h2 : ℝ ↦ h2 * f2 h2) μ2 :=
    integrableOn_Ioc_id_mul_risMaxGainPDF hN hNeven hL2 hLg (δ / η) (D / η) hδη0 hDη0
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < η * p.2}
  let F : ℝ × ℝ → ℝ := S.indicator (fun p : ℝ × ℝ ↦ f1 p.1 * (p.2 * f2 p.2))
  have hF_int : Integrable F (μ1.prod μ2) := (hf1_int.mul_prod hf2_int).indicator
    (measurableSet_lt measurable_fst (measurable_snd.const_mul η))
  have ht1_int : IntegrableOn (fun h1 : ℝ ↦
      ∫ h2 in Set.Ioc (h1 / η) (D / η), ((1 - η) * h2) * f1 h1 * f2 h2) (Set.Ioc δ D) :=
    (integrableOn_Ioc_prod_lt hN hNeven hL2 hLg hδ hδD hη0 (hf1_int.const_mul (1 - η))).congr_fun
      (fun h1 _ ↦ setIntegral_congr_fun measurableSet_Ioc fun h2 _ ↦ by ring) measurableSet_Ioc
  have ht1_le : (∫ h1 in Set.Ioc δ D,
      ∫ h2 in Set.Ioc (h1 / η) (D / η), ((1 - η) * h2) * f1 h1 * f2 h2) ≤
      constC7' N L1 L2 Lg * ((1 - η) * Real.sqrt η) * Real.sqrt D := by
    have hrew_lhs : (∫ h1 in Set.Ioc δ D,
        ∫ h2 in Set.Ioc (h1 / η) (D / η), ((1 - η) * h2) * f1 h1 * f2 h2) =
        (1 - η) * ∫ h1 : ℝ, (∫ h2 : ℝ, F (h1, h2) ∂μ2) ∂μ1 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun h1 hh1 ↦ ?_
      rw [integral_Ioc_prod_lt_eq hη0 f1 hh1, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun h2 _ ↦ by ring
    rw [hrew_lhs, integral_integral_swap (f := fun h1 h2 ↦ F (h1, h2)) hF_int]
    have hinner_rhs : ∀ h2 ∈ Set.Ioc (δ / η) (D / η),
        (∫ h1 : ℝ, F (h1, h2) ∂μ1) ≤ (η / L1) * (h2 ^ 2 * f2 h2) := by
      intro h2 hh2
      have hh2_pos : 0 < h2 := (div_pos hδ hη0).trans hh2.1
      have heq_Ioo : (∫ h1 : ℝ, F (h1, h2) ∂μ1) =
          ∫ h1 in Set.Ioo δ (η * h2), f1 h1 * (h2 * f2 h2) := by
        change (∫ h1 in Set.Ioc δ D, F (h1, h2)) = _
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
        congr 1; funext h1; dsimp only [F, S]
        simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioo, Set.mem_ofPred_eq]
        by_cases hlt : h1 < η * h2
        · simp only [hlt, hlt.le.trans ((le_div_iff₀' hη0).1 hh2.2), and_true, ↓reduceIte]
        · simp only [hlt, and_false, ↓reduceIte, ite_self]
      rw [heq_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const]
      have hf1_le' : (∫ h1 in Set.Ioc δ (η * h2), f1 h1) ≤ η * h2 / L1 :=
        (integral_Ioc_exp_pdf_le_div hL1 hδ.le ((div_lt_iff₀' hη0).1 hh2.1).le).trans
          (div_le_div_of_nonneg_right (by linarith) hL1.le)
      exact (mul_le_mul_of_nonneg_right hf1_le'
        (mul_nonneg hh2_pos.le (risMaxGainPDF_nonneg N hL2 hLg h2))).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on hF_int.integral_prod_right
      ((integrableOn_Ioc_risMaxGainPDF_pow hN hNeven hL2 hLg hδη0 hDη0 2).const_mul (η / L1))
      measurableSet_Ioc hinner_rhs) h1η).trans ?_
    rw [integral_const_mul]
    have hb2 := integral_Ioc_pow_mul_risMaxGainPDF_le hN hNeven hL2 hLg hδη0 hDη0 2
    rw [show (2 * ((2 : ℕ) : ℤ) - 1) = (3 : ℕ) by norm_num, zpow_natCast,
      show (3 * N + 4 * 2 - 2) / 2 = (3 * N + 6) / 2 by omega] at hb2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 (by positivity))
      h1η).trans_eq ?_
    have hsqrt_η : η / Real.sqrt η = Real.sqrt η := by
      rw [div_eq_iff (Real.sqrt_pos.2 hη0).ne', Real.mul_self_sqrt hη0.le]
    rw [Real.sqrt_div hD_pos.le η, constC7'_def,
      show (1 - η) * ((η / L1) *
          ((risConstC1 N * risScaleC2 L2 Lg ^ 3 / (2 : ℝ) ^ ((3 * N + 6) / 2)) *
            (((3 * N + 6) / 2).factorial : ℝ) * (Real.sqrt D / Real.sqrt η))) =
        ((risConstC1 N * risScaleC2 L2 Lg ^ 3 / ((2 : ℝ) ^ ((3 * N + 6) / 2) * L1)) *
          (((3 * N + 6) / 2).factorial : ℝ)) *
          ((1 - η) * (η / Real.sqrt η)) * Real.sqrt D by ring, hsqrt_η]
  have hinv_int_Ioc : IntegrableOn (fun h1 : ℝ ↦ (1 / h1) * f1 h1) (Set.Ioc δ D) := by
    have hcont : ContinuousOn (fun h1 : ℝ ↦ (1 / h1) * f1 h1) (Set.uIcc δ D) := by
      rw [Set.uIcc_of_le hδD]
      exact (continuousOn_const.div continuousOn_id
        fun x (hx : x ∈ Set.Icc δ D) ↦ (hδ.trans_le hx.1).ne').mul
        (by dsimp only [f1]; fun_prop : Continuous f1).continuousOn
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδD).1 hcont.intervalIntegrable
  have ht2_int : IntegrableOn (fun h1 : ℝ ↦
      ∫ h2 in Set.Ioc (h1 / η) (D / η), (δ * (h2 / h1)) * f1 h1 * f2 h2) (Set.Ioc δ D) :=
    (integrableOn_Ioc_prod_lt hN hNeven hL2 hLg hδ hδD hη0
      (hinv_int_Ioc.const_mul δ)).congr_fun
      (fun h1 _ ↦ setIntegral_congr_fun measurableSet_Ioc fun h2 _ ↦ by ring) measurableSet_Ioc
  have hsplit_outer : (∫ h1 in Set.Ioc δ D, ∫ h2 in Set.Ioc (h1 / η) (D / η),
      ((1 - η) * h2 + δ * (h2 / h1)) * f1 h1 * f2 h2) =
      (∫ h1 in Set.Ioc δ D, ∫ h2 in Set.Ioc (h1 / η) (D / η), ((1 - η) * h2) * f1 h1 * f2 h2) +
      (∫ h1 in Set.Ioc δ D, ∫ h2 in Set.Ioc (h1 / η) (D / η), (δ * (h2 / h1)) * f1 h1 * f2 h2) := by
    rw [← integral_add ht1_int ht2_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun h1 hh1 ↦ ?_
    have hf2_sub := integrableOn_Ioc_id_mul_risMaxGainPDF hN hNeven hL2 hLg
      (h1 / η) (D / η) (div_nonneg (hδ.trans hh1.1).le hη0.le) hDη0
    rw [← integral_add
      (IntegrableOn.congr_fun (f := fun h2 : ℝ ↦ ((1 - η) * f1 h1) * (h2 * f2 h2))
        (hf2_sub.const_mul ((1 - η) * f1 h1)) (fun h2 _ ↦ by ring) measurableSet_Ioc)
      (IntegrableOn.congr_fun (f := fun h2 : ℝ ↦ ((δ / h1) * f1 h1) * (h2 * f2 h2))
        (hf2_sub.const_mul ((δ / h1) * f1 h1)) (fun h2 _ ↦ by ring) measurableSet_Ioc)]
    exact setIntegral_congr_fun measurableSet_Ioc fun h2 _ ↦ by ring
  have ht2_le : (∫ h1 in Set.Ioc δ D,
      ∫ h2 in Set.Ioc (h1 / η) (D / η), (δ * (h2 / h1)) * f1 h1 * f2 h2) ≤
      (constC5' N L2 Lg / L1) * (1 / Real.sqrt η) *
        (δ * Real.sqrt D * Real.expIntegralE1 (δ / L1)) := by
    refine (setIntegral_mono_on ht2_int
      (hinv_int_Ioc.const_mul (constC5' N L2 Lg * Real.sqrt (D / η) * δ))
      measurableSet_Ioc fun h1 hh1 ↦ ?_).trans ?_
    · have hh1_pos : 0 < h1 := hδ.trans hh1.1
      rw [show (fun h2 : ℝ ↦ (δ * (h2 / h1)) * f1 h1 * f2 h2) =
          fun h2 : ℝ ↦ (δ * ((1 / h1) * f1 h1)) * (h2 * f2 h2) by funext h2; ring,
        integral_const_mul]
      have hf1_nn : 0 ≤ f1 h1 := by dsimp only [f1]; positivity
      exact (mul_le_mul_of_nonneg_left
        (integral_Ioc_id_mul_risMaxGainPDF_le hN hNeven hL2 hLg (by positivity) hDη0)
        (by positivity)).trans_eq (by ring)
    · rw [integral_const_mul]
      have hC5_nn : 0 ≤ constC5' N L2 Lg * Real.sqrt (D / η) * δ :=
        mul_nonneg (mul_nonneg (constC5'_pos (by omega) hL2 hLg).le (Real.sqrt_nonneg _)) hδ.le
      refine (mul_le_mul_of_nonneg_left (integral_Ioc_inv_mul_exp_pdf_le hL1 hδ) hC5_nn).trans_eq ?_
      rw [Real.sqrt_div hD_pos.le η]; ring
  rw [hsplit_outer]; exact add_le_add ht1_le ht2_le

/-- Region III.A conditional-on-$\eta$ double-integral upper bound. -/
theorem regionIIIA_double_integral_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    ∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioi h2, h1 * f1 h1 * f2 h2
      ≤ constC11 N L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
            ∑ k ∈ Finset.range ((3 * N + 4) / 2),
              (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) +
          constC12Repaired N L1 L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
            ∑ k ∈ Finset.range (3 * N / 2),
              (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  intro D f1 f2
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul hB hδ)
  have hf2_1 := integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg (div_pos hD_pos hη0) 1
  have hf2_0 := integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg (div_pos hD_pos hη0) 0
  have houter : (∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioi h2, h1 * f1 h1 * f2 h2) ≤
      ∫ h2 in Set.Ioi (D / η), ((fun h ↦ h ^ 1 * f2 h) + fun h ↦ L1 * (h ^ 0 * f2 h)) h2 :=
    integral_le_of_eq_mul_exp hL1 measurableSet_Ioi
      (fun _ (hh2 : D / η < _) ↦ ((div_pos hD_pos hη0).trans hh2).le)
      (hf2_1.add (hf2_0.const_mul L1))
      (fun h2 (hh2 : D / η < h2) ↦ by
        have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
        have hf2_nn : 0 ≤ f2 h2 := risMaxGainPDF_nonneg N hL2 hLg h2
        simp only [Pi.add_apply]; positivity)
      (fun h2 (hh2 : D / η < h2) ↦ by
        have hh2_pos : 0 < h2 := (div_pos hD_pos hη0).trans hh2
        simp only [Pi.add_apply]
        rw [show (fun h1 : ℝ ↦ h1 * f1 h1 * f2 h2) = fun h1 : ℝ ↦ f2 h2 * (h1 * f1 h1) by
            funext h1; ring,
          integral_const_mul, integral_Ioi_mul_exp_pdf hL1 hh2_pos.le]; ring)
  change _ ≤ ∫ h2 in Set.Ioi (D / η), (h2 ^ 1 * f2 h2 + L1 * (h2 ^ 0 * f2 h2)) at houter
  rw [integral_add hf2_1 (hf2_0.const_mul L1), integral_const_mul] at houter
  have hm1 := (setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by
    rw [pow_one] : ∀ h ∈ Set.Ioi (D / η), h ^ 1 * f2 h = h * f2 h)).trans_le
    (integral_Ioi_div_id_mul_risMaxGainPDF_le hN hNeven hL2 hLg hD_pos hη0 hη1)
  have hm0 := (integral_Ioi_risMaxGainPDF_mono_div hN hNeven hL2 hLg hD_pos hη0 hη1 0).trans
    (integral_Ioi_pow_mul_risMaxGainPDF_le hN hNeven hL2 hLg hD_pos 0)
  refine houter.trans (add_le_add hm1 ((mul_le_mul_of_nonneg_left hm0 hL1.le).trans_eq ?_))
  rw [show (3 * N + 4 * 0) / 2 = 3 * N / 2 by ring_nf,
    show (3 * N + 4 * 0 - 2) / 2 = (3 * N - 2) / 2 by ring_nf, constC12Repaired_def]
  simp only [mul_zero, pow_zero, mul_one]; ring

/-- Region III.B conditional-on-$\eta$ double-integral upper bound. -/
theorem regionIIIB_double_integral_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    ∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioc D h2, h2 * f1 h1 * f2 h2
      ≤ constC11 N L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range ((3 * N + 4) / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  intro D f1 f2
  have hD_pos : 0 < D := hδ.trans_le (le_two_pow_sub_one_mul hB hδ)
  have hD_le : D ≤ D / η := by rw [le_div_iff₀ hη0]; nlinarith
  have hinner_eq : ∀ h2 ∈ Set.Ioi (D / η), (∫ h1 in Set.Ioc D h2, h2 * f1 h1 * f2 h2) =
      (h2 * f2 h2) * (Real.exp (-D / L1) - Real.exp (-h2 / L1)) := fun h2 (hh2 : D / η < h2) ↦ by
    rw [integral_Ioc_h2_f1_f2_eq, integral_Ioc_exp_pdf hL1 hD_pos.le (hD_le.trans hh2.le)]
  have hf2_1 : IntegrableOn (fun h2 : ℝ ↦ h2 * f2 h2) (Set.Ioi (D / η)) := by
    simpa using integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg (div_pos hD_pos hη0) 1
  refine (setIntegral_mono_on ((integrableOn_mul_bounded measurableSet_Ioi hf2_1 (by fun_prop)
    fun h2 (hh2 : D / η < h2) ↦ exp_sub_exp_mem_unit hL1 hD_pos.le (hD_le.trans hh2.le)).congr_fun
    (fun h2 hh2 ↦ (hinner_eq h2 hh2).symm) measurableSet_Ioi) hf2_1 measurableSet_Ioi
    fun h2 (hh2 : D / η < h2) ↦ by
      rw [hinner_eq h2 hh2]
      exact mul_le_of_le_one_right (mul_nonneg ((div_pos hD_pos hη0).trans hh2).le
        (risMaxGainPDF_nonneg N hL2 hLg h2))
        (exp_sub_exp_mem_unit hL1 hD_pos.le (hD_le.trans hh2.le)).2).trans
    (integral_Ioi_div_id_mul_risMaxGainPDF_le hN hNeven hL2 hLg hD_pos hη0 hη1)

private lemma integral_Ioi_Ioc_mul_f1_f2_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ D η M : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) (hδD : δ ≤ D) (hη0 : 0 < η) (hη1 : η ≤ 1) (hM : 0 ≤ M)
    (g : ℝ → ℝ) (hg_int : IntegrableOn g (Set.Ioc δ D)) (hg_le : ∀ h1 ∈ Set.Ioc δ D, g h1 ≤ M) :
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    ∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioc δ D, (g h1 * h2) * f1 h1 * f2 h2
      ≤ M * (constC11 N L2 Lg / L1) * D * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range ((3 * N + 4) / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  intro f1 f2
  have hD_pos : 0 < D := hδ.trans_le hδD
  set c : ℝ := ∫ h1 in Set.Ioc δ D, g h1 * f1 h1
  have hrhs_eq : (∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioc δ D, (g h1 * h2) * f1 h1 * f2 h2) =
      c * ∫ h2 in Set.Ioi (D / η), h2 * f2 h2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun h2 _ ↦ ?_
    rw [show (fun h1 : ℝ ↦ (g h1 * h2) * f1 h1 * f2 h2) =
        fun h1 : ℝ ↦ (h2 * f2 h2) * (g h1 * f1 h1) by funext h1; ring,
      integral_const_mul, mul_comm]
  have hgf1_int : IntegrableOn (fun h1 : ℝ ↦ g h1 * f1 h1) (Set.Ioc δ D) := by
    have hf1_cont : Continuous f1 := by dsimp only [f1]; fun_prop
    refine (hg_int.norm.const_mul (1 / L1)).mono'
      (hg_int.aestronglyMeasurable.mul hf1_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h1 hh1
    have hexp : Real.exp (-h1 / L1) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hδ.trans hh1.1).le) hL1.le)
    rw [show f1 h1 = (1 / L1) * Real.exp (-h1 / L1) from rfl, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 / L1) * Real.exp (-h1 / L1)), mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hexp) (abs_nonneg _)
  have hc_le : c ≤ M * (D / L1) := by
    refine (setIntegral_mono_on hgf1_int ((integrableOn_exp_pdf_Ioc L1 δ D).const_mul M)
      measurableSet_Ioc fun h1 hh1 ↦
        mul_le_mul_of_nonneg_right (hg_le h1 hh1) (by dsimp only [f1]; positivity)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_Ioc_exp_pdf_le_div hL1 hδ.le hδD).trans
      (div_le_div_of_nonneg_right (by linarith) hL1.le)) hM
  rw [hrhs_eq]
  exact (mul_le_mul hc_le
    (integral_Ioi_div_id_mul_risMaxGainPDF_le hN hNeven hL2 hLg hD_pos hη0 hη1)
    (setIntegral_nonneg measurableSet_Ioi fun h2 (hh2 : D / η < h2) ↦
      mul_nonneg ((div_pos hD_pos hη0).trans hh2).le (risMaxGainPDF_nonneg N hL2 hLg h2))
    (by positivity)).trans_eq (by ring)

/-- Region III.C conditional-on-$\eta$ double-integral upper bound for the $H_2$ integrand. -/
theorem regionIIIC_double_integral_h2_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    ∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioc δ D, h2 * f1 h1 * f2 h2
      ≤ (constC11 N L2 Lg / L1) * D * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range ((3 * N + 4) / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  intro D f1 f2
  simpa only [one_mul] using integral_Ioi_Ioc_mul_f1_f2_le hN hNeven hL1 hL2 hLg hδ
    (le_two_pow_sub_one_mul hB hδ) hη0 hη1 zero_le_one (fun _ ↦ 1)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun _ _ ↦ le_rfl)

/-- Region III.C conditional-on-$\eta$ double-integral upper bound. -/
theorem regionIIIC_double_integral_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg δ η : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
    let f1 : ℝ → ℝ := fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)
    let f2 : ℝ → ℝ := risMaxGainPDF N L2 Lg
    ∫ h2 in Set.Ioi (D / η), ∫ h1 in Set.Ioc δ D,
      ((1 - η) * h2 + δ * (h2 / h1)) * f1 h1 * f2 h2
      ≤ 2 * (constC11 N L2 Lg / L1) * D * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range ((3 * N + 4) / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  intro D f1 f2
  have hδD : δ ≤ D := le_two_pow_sub_one_mul hB hδ
  have hcont : ContinuousOn (fun h1 : ℝ ↦ (1 - η) + δ * (1 / h1)) (Set.uIcc δ D) := by
    rw [Set.uIcc_of_le hδD]
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.div
      continuousOn_id fun x (hx : x ∈ Set.Icc δ D) ↦ (hδ.trans_le hx.1).ne'))
  refine (setIntegral_congr_fun measurableSet_Ioi fun h2 _ ↦
    setIntegral_congr_fun measurableSet_Ioc fun h1 _ ↦ by ring).trans_le
    (integral_Ioi_Ioc_mul_f1_f2_le hN hNeven hL1 hL2 hLg hδ hδD hη0 hη1
      (by norm_num : (0 : ℝ) ≤ 2) (fun h1 : ℝ ↦ (1 - η) + δ * (1 / h1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδD).1 hcont.intervalIntegrable)
      fun h1 hh1 ↦ by
        have hdiv : δ * (1 / h1) ≤ 1 := by
          rw [mul_one_div, div_le_one (hδ.trans hh1.1)]; exact hh1.1.le
        linarith)

/-! ### Beta-Distribution Moments for RVQ Gain Ratio $\eta$ -/

private lemma ae_eq_inv_sqrt_beta (r1 r2 : ℝ) :
    (fun x : ℝ ↦ 1 / Real.sqrt x) =ᶠ[ae (betaMeasure r1 r2)]
      fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (0 : ℝ) := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure r1 r2] with x hx
  rw [Real.rpow_zero, mul_one, Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow, one_div]

private lemma ae_eq_one_sub_div_sqrt_beta (r1 r2 : ℝ) :
    (fun x : ℝ ↦ (1 - x) / Real.sqrt x) =ᶠ[ae (betaMeasure r1 r2)]
      fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (1 : ℝ) := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure r1 r2] with x hx
  rw [Real.rpow_one, Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]

private lemma ae_eq_one_sub_mul_sqrt_beta (r1 r2 : ℝ) :
    (fun x : ℝ ↦ (1 - x) * Real.sqrt x) =ᶠ[ae (betaMeasure r1 r2)]
      fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * (1 - x) ^ (1 : ℝ) := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure r1 r2] with x _
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]

private lemma beta_rpow_spec {r1 r2 q s : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hq : -r1 < q) (hs : -r2 < s) {f : ℝ → ℝ}
    (hfg : f =ᶠ[ae (betaMeasure r1 r2)] fun x : ℝ ↦ x ^ q * (1 - x) ^ s) :
    Integrable f (betaMeasure r1 r2) ∧ ∫ x : ℝ, f x ∂(betaMeasure r1 r2) =
      ProbabilityTheory.beta (r1 + q) (r2 + s) / ProbabilityTheory.beta r1 r2 :=
  ⟨((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hr1 hr2).2
    ⟨by linarith, by linarith⟩).congr hfg.symm, by rw [integral_congr_ae hfg,
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hr1 hr2
        (by linarith) (by linarith)]⟩

/-- Integrability of $\eta \mapsto 1 / \sqrt{\eta}$ under $\mathrm{Beta}(r_1, r_2)$. -/
theorem integrable_inv_sqrt_betaMeasure {r1 r2 : ℝ} (hr1 : 1 / 2 < r1) (hr2 : 0 < r2) :
    Integrable (fun x : ℝ ↦ 1 / Real.sqrt x) (betaMeasure r1 r2) :=
  (beta_rpow_spec (by linarith) hr2 (by linarith) (by linarith) (ae_eq_inv_sqrt_beta r1 r2)).1

/-- Expectation
$\mathbb{E}[1 / \sqrt{\eta}] = \mathrm{B}(r_1 - 1/2, r_2) / \mathrm{B}(r_1, r_2)$. -/
theorem integral_inv_sqrt_betaMeasure {r1 r2 : ℝ} (hr1 : 1 / 2 < r1) (hr2 : 0 < r2) :
    ∫ x : ℝ, (1 / Real.sqrt x) ∂(betaMeasure r1 r2) =
      ProbabilityTheory.beta (r1 - 1 / 2) r2 / ProbabilityTheory.beta r1 r2 := by
  rw [(beta_rpow_spec (by linarith) hr2 (by linarith) (by linarith) (ae_eq_inv_sqrt_beta r1 r2)).2]
  ring_nf

/-- Integrability of $\eta \mapsto (1 - \eta) / \sqrt{\eta}$ under $\mathrm{Beta}(r_1, r_2)$. -/
theorem integrable_one_sub_div_sqrt_betaMeasure {r1 r2 : ℝ} (hr1 : 1 / 2 < r1) (hr2 : 0 < r2) :
    Integrable (fun x : ℝ ↦ (1 - x) / Real.sqrt x) (betaMeasure r1 r2) :=
  (beta_rpow_spec (by linarith) hr2 (by linarith) (by linarith)
    (ae_eq_one_sub_div_sqrt_beta r1 r2)).1

/-- Expectation
$\mathbb{E}[(1 - \eta) / \sqrt{\eta}] = \mathrm{B}(r_1 - 1/2, r_2 + 1) / \mathrm{B}(r_1, r_2)$. -/
theorem integral_one_sub_div_sqrt_betaMeasure {r1 r2 : ℝ} (hr1 : 1 / 2 < r1) (hr2 : 0 < r2) :
    ∫ x : ℝ, ((1 - x) / Real.sqrt x) ∂(betaMeasure r1 r2) =
      ProbabilityTheory.beta (r1 - 1 / 2) (r2 + 1) / ProbabilityTheory.beta r1 r2 := by
  rw [(beta_rpow_spec (by linarith) hr2 (by linarith) (by linarith)
    (ae_eq_one_sub_div_sqrt_beta r1 r2)).2]; ring_nf

/-- Integrability of $\eta \mapsto (1 - \eta) \sqrt{\eta}$ under $\mathrm{Beta}(r_1, r_2)$. -/
theorem integrable_one_sub_mul_sqrt_betaMeasure {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) :
    Integrable (fun x : ℝ ↦ (1 - x) * Real.sqrt x) (betaMeasure r1 r2) :=
  (beta_rpow_spec hr1 hr2 (by linarith) (by linarith) (ae_eq_one_sub_mul_sqrt_beta r1 r2)).1

/-- Expectation
$\mathbb{E}[(1 - \eta) \sqrt{\eta}] = \mathrm{B}(r_1 + 1/2, r_2 + 1) / \mathrm{B}(r_1, r_2)$. -/
theorem integral_one_sub_mul_sqrt_betaMeasure {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) :
    ∫ x : ℝ, ((1 - x) * Real.sqrt x) ∂(betaMeasure r1 r2) =
      ProbabilityTheory.beta (r1 + 1 / 2) (r2 + 1) / ProbabilityTheory.beta r1 r2 :=
  (beta_rpow_spec hr1 hr2 (by linarith) (by linarith) (ae_eq_one_sub_mul_sqrt_beta r1 r2)).2

end Papers.arxiv_2301_13243
