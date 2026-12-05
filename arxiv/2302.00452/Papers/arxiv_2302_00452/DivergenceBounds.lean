/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Ding, "f-Betas and Portfolio
   Optimization with f-Divergence induced Risk Measures", arXiv:2302.00452 (v1),
   https://arxiv.org/abs/2302.00452. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00452.DivergenceEVaR
public import PaperLib.InformationTheory.Renyi.Hellinger

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Table 1 $f$-Divergence Bridges and Section 5 Hellinger--TV--KL--Amari Bounds

This module bridges all eight divergence families of Section 2 Table 1 (`tvGen`, `klGen`,
`revKlGen`, `pearsonChiSqGen`, `neymanChiSqGen`, `hellingerTableGen`, `jensenShannonGen`,
`alphaDivGen`) via `ProbabilityTheory.discreteFDiv` to canonical `InformationTheory` divergences
(`InformationTheory.fDiv`, `klDiv`, `chiSqDiv`, `MeasureTheory.tvDist`, `ehellingerSq`,
`hellingerIntegral`), proves the Table 1 Row 7 factor-of-2 witness, and formalizes the Section 5
Hellinger--TV--KL inequality chain (`\eqref{h2}`--`\eqref{kld}`), Amari $\alpha$-divergence
identities (`\eqref{alphaD}`), and exact empirical squared Hellinger range `[0, 1 - √(1/T)]` of
Rui Ding, *"f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures"*
(`arXiv:2302.00452v1`).

## Main declarations

* `Papers.arxiv_2302_00452.discreteFDiv_tvGen_eq_tvDist`, `discreteFDiv_klGen_eq_klDiv`,
  `discreteFDiv_revKlGen_eq_klDiv`, `discreteFDiv_pearsonChiSqGen_eq_chiSqDiv`,
  `discreteFDiv_neymanChiSqGen_eq_chiSqDiv`,
  `discreteFDiv_hellingerTableGen_eq_two_mul_ehellingerSq`,
  `discreteFDiv_jensenShannonGen_eq_klDiv_midpoint`, `jensenShannonGen_table1_factor_discrepancy`,
  `discreteFDiv_alphaDivGen_swap`, and `discreteFDiv_alphaDivGen_eq_one_sub_hellingerIntegral`.
* `Papers.arxiv_2302_00452.discreteFDiv_hellingerHalfGen_eq_ehellingerSq`,
  `Papers.arxiv_2302_00452.section5_hellinger_tv_kl_bounds`,
  `Papers.arxiv_2302_00452.alphaDivGen_two_eq_half_pearsonChiSq`,
  `Papers.arxiv_2302_00452.alphaDivGen_neg_one_eq_half_neymanChiSq`,
  `Papers.arxiv_2302_00452.discreteFDiv_alphaDivGen_two_eq_half_chiSqDiv`,
  `Papers.arxiv_2302_00452.discreteFDiv_alphaDivGen_neg_one_eq_half_chiSqDiv`,
  `Papers.arxiv_2302_00452.discreteFDiv_alphaDiv_amari_eq_of_lt_one`,
  `Papers.arxiv_2302_00452.discreteFDiv_alphaDiv_amari_eq_of_ne`,
  `Papers.arxiv_2302_00452.discreteFDiv_alphaDiv_amari_eq`,
  `Papers.arxiv_2302_00452.discreteFDiv_alphaDiv_half_eq_four_mul_hellinger`,
  `Papers.arxiv_2302_00452.empirical_hellingerSq_mem_Icc`, and
  `Papers.arxiv_2302_00452.empirical_hellingerSq_dirac`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_00452

private lemma coe_finset_sum_ereal {Ω : Type*} (s : Finset Ω) (g : Ω → ℝ) :
    (∑ ω ∈ s, (g ω : EReal)) = ((∑ ω ∈ s, g ω : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih => rw [Finset.sum_insert hau, Finset.sum_insert hau, ih, EReal.coe_add]

private lemma finset_sum_ereal_ne_bot {Ω : Type*} (s : Finset Ω) (g : Ω → EReal)
    (hg : ∀ ω ∈ s, g ω ≠ ⊥) : (∑ ω ∈ s, g ω) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
      rw [Finset.sum_insert hau]
      exact EReal.add_ne_bot_iff.mpr
        ⟨hg a (Finset.mem_insert_self a u),
          ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)⟩

private lemma finset_sum_ereal_eq_top_of_mem {Ω : Type*} (s : Finset Ω) (g : Ω → EReal)
    (hg : ∀ ω ∈ s, g ω ≠ ⊥) {ω₀ : Ω} (hω₀ : ω₀ ∈ s) (htop : g ω₀ = ⊤) :
    ∑ ω ∈ s, g ω = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s g hω₀, htop]
  exact EReal.top_add_of_ne_bot
    (finset_sum_ereal_ne_bot _ _ fun x hx ↦ hg x (Finset.mem_of_mem_erase hx))

private lemma convexOn_Ioi_abs_sub_one_div_two :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
    rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  linarith

private lemma convexOn_Ioi_sqrt_sub_one_sq :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (Real.sqrt t - 1) ^ 2) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hx0 : 0 ≤ x := le_of_lt hx
  have hy0 : 0 ≤ y := le_of_lt hy
  have hconc : u * Real.sqrt x + v * Real.sqrt y ≤ Real.sqrt (u * x + v * y) := by
    have hsq : u * x + v * y - (u * Real.sqrt x + v * Real.sqrt y) ^ 2 =
        u * v * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      calc u * x + v * y - (u * Real.sqrt x + v * Real.sqrt y) ^ 2
          = u * Real.sqrt x ^ 2 + v * Real.sqrt y ^ 2 -
              (u * Real.sqrt x + v * Real.sqrt y) ^ 2 := by
            rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
        _ = (u + v) * (u * Real.sqrt x ^ 2 + v * Real.sqrt y ^ 2) -
              (u * Real.sqrt x + v * Real.sqrt y) ^ 2 := by rw [huv, one_mul]
        _ = u * v * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
    have hle : (u * Real.sqrt x + v * Real.sqrt y) ^ 2 ≤ u * x + v * y := by
      have hnn := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (Real.sqrt x - Real.sqrt y))
      linarith
    exact Real.le_sqrt_of_sq_le hle
  simp only [smul_eq_mul] at hconc ⊢
  have hexp {z : ℝ} (hz : 0 ≤ z) : (Real.sqrt z - 1) ^ 2 = z - 2 * Real.sqrt z + 1 := by
    rw [sub_sq, Real.sq_sqrt hz]; ring
  rw [hexp (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)), hexp hx0, hexp hy0]
  linarith

private lemma convexOn_Ioi_sub_one_sq :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
  simp only [smul_eq_mul] at h ⊢
  rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h

/-! ### Section 2 Table 1: Bridges to `InformationTheory.fDiv` and Canonical Divergences -/

/-- Exact equality between `tvGen` and `fDivExtension (fun t ↦ |t - 1| / 2)`. -/
theorem tvGen_eq_fDivExtension :
    tvGen = fDivExtension (fun t ↦ |t - 1| / 2) := by
  funext z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [tvGen_apply, ite_eq_left hz, fDivExtension_of_neg _ hz]
  · rw [tvGen_apply, ite_eq_right (lt_irrefl _), fDivExtension_zero, fDivAtZero_def]
    have hcont : Continuous (fun t : ℝ ↦ ((|t - 1| / 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have htend :
        Tendsto (fun t : ℝ ↦ ((|t - 1| / 2 : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 (((|0 - 1| / 2 : ℝ) : EReal))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.limUnder_eq.symm
  · rw [tvGen_apply, ite_eq_right hz.not_gt, fDivExtension_of_pos _ hz]

/-- Unconditional bridge between `discreteFDiv tvGen q p` and `InformationTheory.fDiv`. -/
theorem discreteFDiv_tvGen_eq_fDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv tvGen q p =
      ((InformationTheory.fDiv (fun t : ℝ ↦ |t - 1| / 2)
        hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  rw [tvGen_eq_fDivExtension]
  exact discreteFDiv_fDivExtension_eq hq hp convexOn_Ioi_abs_sub_one_div_two (by norm_num)

/-- Under support containment (`hq.toPMF.toMeasure ≪ hp.toPMF.toMeasure`), `discreteFDiv tvGen q p`
equals half the total variation distance `tvDist / 2`. -/
theorem discreteFDiv_tvGen_eq_tvDist {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hac : ∀ ω, p ω = 0 → q ω = 0) :
    discreteFDiv tvGen q p =
      ((MeasureTheory.tvDist hq.toPMF.toMeasure hp.toPMF.toMeasure / 2 : ℝ) : EReal) := by
  rw [discreteFDiv_tvGen_eq_fDiv hq hp,
    InformationTheory.fDiv_abs_sub_one_div_two ((toPMF_toMeasure_ac_iff hq hp).mpr hac),
    EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg MeasureTheory.tvDist_nonneg (by norm_num))]

/-- Unconditional bridge between `discreteFDiv klGen q p` and `InformationTheory.klDiv`. -/
theorem discreteFDiv_klGen_eq_klDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv klGen q p =
      ((InformationTheory.klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  rw [klGen_eq_fDivExtension, discreteFDiv_fDivExtension_eq hq hp hconv (by simp),
    InformationTheory.fDiv_mul_log]

/-- Exact equality between `revKlGen` and `fDivExtension (fun t ↦ -Real.log t)`. -/
theorem revKlGen_eq_fDivExtension :
    revKlGen = fDivExtension (fun t ↦ -Real.log t) := by
  funext z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [revKlGen_apply, ite_eq_left hz.le, fDivExtension_of_neg _ hz]
  · rw [revKlGen_apply, ite_eq_left le_rfl, fDivExtension_zero]
    exact InformationTheory.exists_bool_fDiv_neg_log_eq_top.2.2.1.symm
  · rw [revKlGen_apply, ite_eq_right (not_le.mpr hz), fDivExtension_of_pos _ hz]

/-- Unconditional bridge between `discreteFDiv revKlGen q p` and `InformationTheory.fDiv`. -/
theorem discreteFDiv_revKlGen_eq_fDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv revKlGen q p =
      ((InformationTheory.fDiv (fun t : ℝ ↦ -Real.log t)
        hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  rw [revKlGen_eq_fDivExtension]
  exact discreteFDiv_fDivExtension_eq hq hp strictConcaveOn_log_Ioi.concaveOn.neg (by simp)

/-- Under support containment `Q ≪ P` (`∀ ω, p ω = 0 → q ω = 0`), `discreteFDiv revKlGen q p`
coincides with the reversed KL divergence `InformationTheory.klDiv P Q` (which is `⊤` whenever
`¬ P ≪ Q`). -/
theorem discreteFDiv_revKlGen_eq_klDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hac : ∀ ω, p ω = 0 → q ω = 0) :
    discreteFDiv revKlGen q p =
      ((InformationTheory.klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  by_cases hpq : ∀ ω, q ω = 0 → p ω = 0
  · rw [← discreteFDiv_klGen_eq_klDiv hp hq, discreteFDiv_of_ac revKlGen hac,
      discreteFDiv_of_ac klGen hpq]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hp0 : p ω = 0
    · have hq0 : q ω = 0 := hac ω hp0
      simp [hp0, hq0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      have hq0 : q ω ≠ 0 := fun h ↦ hp0 (hpq ω h)
      have hq_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)
      have hqp_pos : 0 < q ω / p ω := div_pos hq_pos hp_pos
      have hpq_nn : ¬ p ω / q ω < 0 := not_lt.mpr (div_nonneg hp_pos.le hq_pos.le)
      simp only [hp0, hq0, ↓reduceIte, revKlGen_apply, klGen_apply, not_le.mpr hqp_pos, hpq_nn,
        ← EReal.coe_mul]
      congr 1
      rw [← Real.log_inv, inv_div]
      field_simp [hq_pos.ne']
  · obtain ⟨ω₀, hne⟩ := not_forall.mp hpq
    rw [not_imp] at hne
    obtain ⟨hq0, hp0⟩ := hne
    have hnot_ac : ¬ hp.toPMF.toMeasure ≪ hq.toPMF.toMeasure := fun h ↦
      hp0 ((toPMF_toMeasure_ac_iff hp hq).mp h ω₀ hq0)
    rw [InformationTheory.klDiv_of_not_ac hnot_ac, EReal.coe_ennreal_top,
      discreteFDiv_of_ac revKlGen hac]
    refine finset_sum_ereal_eq_top_of_mem Finset.univ _ (fun ω _ ↦ ?_) (Finset.mem_univ ω₀) ?_
    · by_cases hpw : p ω = 0
      · simp [hpw]
      · simp only [hpw, ↓reduceIte, revKlGen_apply]
        by_cases hqw : q ω / p ω ≤ 0
        · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hpw)
          simp [hqw, EReal.coe_mul_top_of_pos hp_pos]
        · simp [hqw, ← EReal.coe_mul]
    · have hp_pos : 0 < p ω₀ := lt_of_le_of_ne (hp.nonneg ω₀) (Ne.symm hp0)
      simp [hp0, hq0, revKlGen_apply, EReal.coe_mul_top_of_pos hp_pos]

/-- Exact equality between `pearsonChiSqGen` and `fDivExtension (fun t ↦ (t - 1) ^ 2)`. -/
theorem pearsonChiSqGen_eq_fDivExtension :
    pearsonChiSqGen = fDivExtension (fun t ↦ (t - 1) ^ 2) := by
  funext z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [pearsonChiSqGen_apply, ite_eq_left hz, fDivExtension_of_neg _ hz]
  · rw [pearsonChiSqGen_apply, ite_eq_right (lt_irrefl _), fDivExtension_zero, fDivAtZero_def]
    have hcont : Continuous (fun t : ℝ ↦ (((t - 1) ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have htend :
        Tendsto (fun t : ℝ ↦ (((t - 1) ^ 2 : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 ((((0 - 1) ^ 2 : ℝ) : EReal))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.limUnder_eq.symm
  · rw [pearsonChiSqGen_apply, ite_eq_right hz.not_gt, fDivExtension_of_pos _ hz]

/-- Unconditional bridge between `discreteFDiv pearsonChiSqGen q p` and
`InformationTheory.chiSqDiv`. -/
theorem discreteFDiv_pearsonChiSqGen_eq_chiSqDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv pearsonChiSqGen q p =
      ((InformationTheory.chiSqDiv hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  rw [pearsonChiSqGen_eq_fDivExtension,
    discreteFDiv_fDivExtension_eq hq hp convexOn_Ioi_sub_one_sq (by norm_num),
    InformationTheory.fDiv_sub_one_sq]

/-- Convexity of the Neyman $\chi^2$ generator $t \mapsto (t - 1)^2 / t$ on `(0, ∞)`. -/
theorem convexOn_neymanChiSq :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2 / t) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hz_pos : 0 < a * x + b * y := add_pos (mul_pos ha_pos hx_pos) (mul_pos hb_pos hy_pos)
  have hid (t : ℝ) (ht : t ≠ 0) : (t - 1) ^ 2 / t = t - 2 + t⁻¹ := by field_simp [ht]; ring
  rw [hid _ hz_pos.ne', hid _ hx_pos.ne', hid _ hy_pos.ne']
  have hinv_le : (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div,
      ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one,
      div_add_div _ _ hx_pos.ne' hy_pos.ne',
      div_le_div_iff₀ hz_pos (mul_pos hx_pos hy_pos)]
    have hxy := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
    have hdiff : (a * y + b * x) * (a * x + b * y) - 1 * (x * y) = a * b * (x - y) ^ 2 := by
      calc (a * y + b * x) * (a * x + b * y) - 1 * (x * y)
          = (a * y + b * x) * (a * x + b * y) - (a + b) ^ 2 * (x * y) := by rw [hab]; ring
        _ = a * b * (x - y) ^ 2 := by ring
    linarith
  linarith

/-- Exact equality between `neymanChiSqGen` and `fDivExtension (fun t ↦ (t - 1) ^ 2 / t)`. -/
theorem neymanChiSqGen_eq_fDivExtension :
    neymanChiSqGen = fDivExtension (fun t ↦ (t - 1) ^ 2 / t) := by
  funext z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [neymanChiSqGen_apply, ite_eq_left hz.le, fDivExtension_of_neg _ hz]
  · rw [neymanChiSqGen_apply, ite_eq_left le_rfl, fDivExtension_zero]
    have hcont : Continuous (fun t : ℝ ↦ (t - 1) ^ 2) := by fun_prop
    have h1 : Tendsto (fun t : ℝ ↦ (t - 1) ^ 2) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have htop : Tendsto (fun t : ℝ ↦ (t - 1) ^ 2 / t) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using h1.pos_mul_atTop zero_lt_one tendsto_inv_nhdsGT_zero
    exact (tendsto_nhds_unique (tendsto_fDivAtZero convexOn_neymanChiSq)
      (EReal.tendsto_coe_atTop.comp htop)).symm
  · rw [neymanChiSqGen_apply, ite_eq_right (not_le.mpr hz), fDivExtension_of_pos _ hz]

/-- Unconditional bridge between `discreteFDiv neymanChiSqGen q p` and `InformationTheory.fDiv`. -/
theorem discreteFDiv_neymanChiSqGen_eq_fDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv neymanChiSqGen q p =
      ((InformationTheory.fDiv (fun t : ℝ ↦ (t - 1) ^ 2 / t)
        hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  rw [neymanChiSqGen_eq_fDivExtension]
  exact discreteFDiv_fDivExtension_eq hq hp convexOn_neymanChiSq (by norm_num)

/-- Under support containment `Q ≪ P` (`∀ ω, p ω = 0 → q ω = 0`), `discreteFDiv neymanChiSqGen
q p` coincides with the reversed Pearson $\chi^2$-divergence `chiSqDiv P Q`. -/
theorem discreteFDiv_neymanChiSqGen_eq_chiSqDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hac : ∀ ω, p ω = 0 → q ω = 0) :
    discreteFDiv neymanChiSqGen q p =
      ((InformationTheory.chiSqDiv hp.toPMF.toMeasure hq.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  by_cases hpq : ∀ ω, q ω = 0 → p ω = 0
  · rw [← discreteFDiv_pearsonChiSqGen_eq_chiSqDiv hp hq, discreteFDiv_of_ac neymanChiSqGen hac,
      discreteFDiv_of_ac pearsonChiSqGen hpq]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hp0 : p ω = 0
    · have hq0 : q ω = 0 := hac ω hp0
      simp [hp0, hq0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      have hq0 : q ω ≠ 0 := fun h ↦ hp0 (hpq ω h)
      have hq_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)
      have hqp_pos : 0 < q ω / p ω := div_pos hq_pos hp_pos
      have hpq_nn : ¬ p ω / q ω < 0 := not_lt.mpr (div_nonneg hp_pos.le hq_pos.le)
      simp only [hp0, hq0, ↓reduceIte, neymanChiSqGen_apply, pearsonChiSqGen_apply,
        not_le.mpr hqp_pos, hpq_nn, ← EReal.coe_mul]
      congr 1
      field_simp [hp_pos.ne', hq_pos.ne']
      ring
  · obtain ⟨ω₀, hne⟩ := not_forall.mp hpq
    rw [not_imp] at hne
    obtain ⟨hq0, hp0⟩ := hne
    have hnot_ac : ¬ hp.toPMF.toMeasure ≪ hq.toPMF.toMeasure := fun h ↦
      hp0 ((toPMF_toMeasure_ac_iff hp hq).mp h ω₀ hq0)
    rw [InformationTheory.chiSqDiv_of_not_ac hnot_ac, EReal.coe_ennreal_top,
      discreteFDiv_of_ac neymanChiSqGen hac]
    refine finset_sum_ereal_eq_top_of_mem Finset.univ _ (fun ω _ ↦ ?_) (Finset.mem_univ ω₀) ?_
    · by_cases hpw : p ω = 0
      · simp [hpw]
      · simp only [hpw, ↓reduceIte, neymanChiSqGen_apply]
        by_cases hqw : q ω / p ω ≤ 0
        · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hpw)
          simp [hqw, EReal.coe_mul_top_of_pos hp_pos]
        · simp [hqw, ← EReal.coe_mul]
    · have hp_pos : 0 < p ω₀ := lt_of_le_of_ne (hp.nonneg ω₀) (Ne.symm hp0)
      simp [hp0, hq0, neymanChiSqGen_apply, EReal.coe_mul_top_of_pos hp_pos]

/-- Exact equality between `hellingerTableGen` and
`fDivExtension (fun t ↦ (Real.sqrt t - 1) ^ 2)`. -/
theorem hellingerTableGen_eq_fDivExtension :
    hellingerTableGen = fDivExtension (fun t ↦ (Real.sqrt t - 1) ^ 2) := by
  funext z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [hellingerTableGen_apply, ite_eq_left hz, fDivExtension_of_neg _ hz]
  · rw [hellingerTableGen_apply, ite_eq_right (lt_irrefl _), fDivExtension_zero, fDivAtZero_def]
    have hcont : Continuous (fun t : ℝ ↦ (((Real.sqrt t - 1) ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have htend :
        Tendsto (fun t : ℝ ↦ (((Real.sqrt t - 1) ^ 2 : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 ((((Real.sqrt 0 - 1) ^ 2 : ℝ) : EReal))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.limUnder_eq.symm
  · rw [hellingerTableGen_apply, ite_eq_right hz.not_gt, fDivExtension_of_pos _ hz]

/-- Unconditional bridge between `discreteFDiv hellingerTableGen q p` and
`InformationTheory.fDiv`. -/
theorem discreteFDiv_hellingerTableGen_eq_fDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv hellingerTableGen q p =
      ((InformationTheory.fDiv (fun t : ℝ ↦ (Real.sqrt t - 1) ^ 2)
        hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  rw [hellingerTableGen_eq_fDivExtension]
  exact discreteFDiv_fDivExtension_eq hq hp convexOn_Ioi_sqrt_sub_one_sq (by simp)

/-- Under support containment (`Q ≪ P`), `discreteFDiv hellingerTableGen q p` equals twice the
normalized `ehellingerSq` (and `ENNReal.ofReal (hellingerSq ...)`). -/
theorem discreteFDiv_hellingerTableGen_eq_two_mul_ehellingerSq {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : ∀ ω, p ω = 0 → q ω = 0) :
    discreteFDiv hellingerTableGen q p =
      (2 : EReal) * ((InformationTheory.ehellingerSq hq.toPMF.toMeasure hp.toPMF.toMeasure :
        ℝ≥0∞) : EReal) := by
  rw [discreteFDiv_hellingerTableGen_eq_fDiv hq hp,
    InformationTheory.fDiv_sqrt_sub_one_sq ((toPMF_toMeasure_ac_iff hq hp).mpr hac),
    ← InformationTheory.two_mul_ehellingerSq_eq_ofReal_hellingerSq,
    EReal.coe_ennreal_mul]
  rfl

/-- Exact factor-2 identity relating `hellingerTableGen` and `hellingerHalfGen` unconditionally. -/
theorem discreteFDiv_hellingerTableGen_eq_two_mul_half {Ω : Type*} [Fintype Ω]
    {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv hellingerTableGen q p = (2 : EReal) * discreteFDiv hellingerHalfGen q p := by
  by_cases hac : ∀ ω, p ω = 0 → q ω = 0
  · rw [discreteFDiv_of_ac _ hac, discreteFDiv_of_ac _ hac]
    have hnn_all : ∀ ω ∈ (Finset.univ : Finset Ω),
        (0 : EReal) ≤ if p ω = 0 then (0 : EReal)
          else (p ω : EReal) * hellingerHalfGen (q ω / p ω) := fun ω _ ↦ by
      by_cases hp0 : p ω = 0
      · simp [hp0]
      · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
        have hnn : ¬ q ω / p ω < 0 := not_lt.mpr (div_nonneg (hq.nonneg ω) hp_pos.le)
        simp only [hp0, ↓reduceIte, hellingerHalfGen_apply, hnn, ← EReal.coe_mul,
          EReal.coe_nonneg]
        exact mul_nonneg hp_pos.le (div_nonneg (sq_nonneg _) (by norm_num))
    have hmul : ∀ (s : Finset Ω) (g : Ω → EReal), (∀ ω ∈ s, 0 ≤ g ω) →
        (2 : EReal) * ∑ ω ∈ s, g ω = ∑ ω ∈ s, (2 : EReal) * g ω := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a u hau ih =>
          rw [Finset.sum_insert hau, EReal.left_distrib_of_nonneg
            (hg a (Finset.mem_insert_self a u))
            (Finset.sum_nonneg fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)),
            Finset.sum_insert hau, ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)]
    rw [hmul Finset.univ _ hnn_all]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      have hnn : ¬ q ω / p ω < 0 := not_lt.mpr (div_nonneg (hq.nonneg ω) hp_pos.le)
      simp only [hp0, ↓reduceIte, hellingerHalfGen_apply, hellingerTableGen_apply, hnn]
      rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      ring
  · rw [discreteFDiv_of_not_ac _ hac, discreteFDiv_of_not_ac _ hac,
      show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, EReal.coe_mul_top_of_pos (by norm_num)]

/-- Convexity of the Jensen--Shannon generator $t \mapsto -(t + 1)\log\frac{1+t}{2} + t\log t$
on `(0, ∞)`. -/
theorem convexOn_jensenShannon :
    ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ -(t + 1) * Real.log ((1 + t) / 2) + t * Real.log t) := by
  let f : ℝ → ℝ := fun t ↦ -(t + 1) * Real.log ((1 + t) / 2) + t * Real.log t
  let f' : ℝ → ℝ := fun t ↦ Real.log t - Real.log ((1 + t) / 2)
  let f'' : ℝ → ℝ := fun t ↦ t⁻¹ - (1 + t)⁻¹
  refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Ioi (0 : ℝ)) (convex_Ioi 0)
    (f := f) (f' := f') (f'' := f'') ?_ ?_ ?_ ?_
  · intro x hx
    have hx1 : (1 + x) / 2 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hlin : Continuous (fun t : ℝ ↦ (1 + t) / 2) := by fun_prop
    have hc_lin : ContinuousAt (fun t : ℝ ↦ (1 + t) / 2) x := hlin.continuousAt
    have hneg : Continuous (fun t : ℝ ↦ -(t + 1)) := by fun_prop
    have hlog : ContinuousAt (fun t : ℝ ↦ Real.log ((1 + t) / 2)) x :=
      ContinuousAt.comp (g := Real.log) (f := fun t : ℝ ↦ (1 + t) / 2) (x := x)
        (Real.continuousAt_log hx1) hc_lin
    have hm_log : ContinuousAt (fun t : ℝ ↦ t * Real.log t) x :=
      Real.continuous_mul_log.continuousAt
    exact ((hneg.continuousAt.mul hlog).add hm_log).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hx1_pos : 0 < (1 + x) / 2 := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-(1 + 0)) x :=
      ((hasDerivAt_id x).add (hasDerivAt_const x 1)).neg
    have hin : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) ((0 + 1) / 2) x :=
      ((hasDerivAt_const x 1).add (hasDerivAt_id x)).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / 2))
        (((0 + 1) / 2) / ((1 + x) / 2)) x :=
      hin.log hx1_pos.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
    have hcomb := (h1.mul h2).add h3
    have hdeq :
        -(1 + 0) * Real.log ((1 + x) / 2) + -(x + 1) * (((0 + 1) / 2) / ((1 + x) / 2)) +
          (1 * Real.log x + x * x⁻¹) = f' x := by
      dsimp [f']; field_simp [hx_pos.ne', show (1 + x : ℝ) ≠ 0 by linarith]; ring
    exact (hdeq ▸ hcomb).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hx1_pos : 0 < (1 + x) / 2 := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log t) (x⁻¹) x := Real.hasDerivAt_log hx_pos.ne'
    have hin : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) ((0 + 1) / 2) x :=
      ((hasDerivAt_const x 1).add (hasDerivAt_id x)).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / 2))
        (((0 + 1) / 2) / ((1 + x) / 2)) x :=
      hin.log hx1_pos.ne'
    have hdeq : x⁻¹ - ((0 + 1) / 2) / ((1 + x) / 2) = f'' x := by
      dsimp [f'']; field_simp [show (1 + x : ℝ) ≠ 0 by linarith]; ring
    exact (hdeq ▸ (h1.sub h2)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hle : (1 + x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos (by linarith)
    dsimp [f'']
    linarith

/-- Exact equality between `jensenShannonGen` and
`fDivExtension (fun t ↦ -(t + 1) * Real.log ((1 + t) / 2) + t * Real.log t)`. -/
theorem jensenShannonGen_eq_fDivExtension :
    jensenShannonGen =
      fDivExtension (fun t ↦ -(t + 1) * Real.log ((1 + t) / 2) + t * Real.log t) := by
  funext z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [jensenShannonGen_apply, ite_eq_left hz, fDivExtension_of_neg _ hz]
  · rw [jensenShannonGen_apply, ite_eq_right (lt_irrefl _), fDivExtension_zero, fDivAtZero_def]
    have hcont1 : ContinuousAt (fun t : ℝ ↦ -(t + 1) * Real.log ((1 + t) / 2)) 0 := by
      refine ContinuousAt.mul ((continuousAt_id.add continuousAt_const).neg) ?_
      exact (Real.continuousAt_log (by norm_num)).comp
        ((continuousAt_const.add continuousAt_id).div_const 2)
    have hcont : ContinuousAt
        (fun t : ℝ ↦ ((-(t + 1) * Real.log ((1 + t) / 2) + t * Real.log t : ℝ) : EReal)) 0 :=
      continuous_coe_real_ereal.continuousAt.comp (hcont1.add Real.continuous_mul_log.continuousAt)
    have htend :
        Tendsto (fun t : ℝ ↦
            ((-(t + 1) * Real.log ((1 + t) / 2) + t * Real.log t : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 (((-(0 + 1) * Real.log ((1 + 0) / 2) + 0 * Real.log 0 : ℝ) : EReal))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.limUnder_eq.symm
  · rw [jensenShannonGen_apply, ite_eq_right hz.not_gt, fDivExtension_of_pos _ hz]

/-- Unconditional bridge between `discreteFDiv jensenShannonGen q p` and
`InformationTheory.fDiv`. -/
theorem discreteFDiv_jensenShannonGen_eq_fDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv jensenShannonGen q p =
      ((InformationTheory.fDiv
        (fun t : ℝ ↦ -(t + 1) * Real.log ((1 + t) / 2) + t * Real.log t)
        hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  rw [jensenShannonGen_eq_fDivExtension]
  exact discreteFDiv_fDivExtension_eq hq hp convexOn_jensenShannon (by simp)

/-- Under support containment `Q ≪ P` (`∀ ω, p ω = 0 → q ω = 0`), `discreteFDiv jensenShannonGen
q p` equals the sum of KL divergences `klDiv Q M + klDiv P M` to the midpoint distribution
`m ω = (q ω + p ω) / 2` (twice the normalized factor `1/2` in Table 1 Col 2). -/
theorem discreteFDiv_jensenShannonGen_eq_klDiv_midpoint {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : ∀ ω, p ω = 0 → q ω = 0) :
    let m : Ω → ℝ := fun ω ↦ (q ω + p ω) / 2
    ∃ hm : IsProbDist m,
      discreteFDiv jensenShannonGen q p =
        ((InformationTheory.klDiv hq.toPMF.toMeasure hm.toPMF.toMeasure +
          InformationTheory.klDiv hp.toPMF.toMeasure hm.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  intro m
  have hm : IsProbDist m :=
    ⟨fun ω ↦ div_nonneg (add_nonneg (hq.nonneg ω) (hp.nonneg ω)) (by norm_num), by
      dsimp [m]; rw [← Finset.sum_div, Finset.sum_add_distrib, hq.sum_eq_one, hp.sum_eq_one]
      norm_num⟩
  refine ⟨hm, ?_⟩
  have hqm : ∀ ω, m ω = 0 → q ω = 0 := fun ω h ↦ by
    have hq0 := hq.nonneg ω; have hp0 := hp.nonneg ω; dsimp [m] at h; linarith
  have hpm : ∀ ω, m ω = 0 → p ω = 0 := fun ω h ↦ by
    have hq0 := hq.nonneg ω; have hp0 := hp.nonneg ω; dsimp [m] at h; linarith
  rw [EReal.coe_ennreal_add, ← discreteFDiv_klGen_eq_klDiv hq hm,
    ← discreteFDiv_klGen_eq_klDiv hp hm, discreteFDiv_of_ac jensenShannonGen hac,
    discreteFDiv_of_ac klGen hqm, discreteFDiv_of_ac klGen hpm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hp0 : p ω = 0
  · have hq0 : q ω = 0 := hac ω hp0
    have hm0 : m ω = 0 := by simp [m, hp0, hq0]
    simp [hp0, hm0]
  · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
    have hq_nn : 0 ≤ q ω := hq.nonneg ω
    have hm_pos : 0 < m ω := by dsimp [m]; linarith
    have hm0 : m ω ≠ 0 := hm_pos.ne'
    have hdiv1 : ¬ q ω / p ω < 0 := not_lt.mpr (div_nonneg hq_nn hp_pos.le)
    have hdiv2 : ¬ q ω / m ω < 0 := not_lt.mpr (div_nonneg hq_nn hm_pos.le)
    have hdiv3 : ¬ p ω / m ω < 0 := not_lt.mpr (div_nonneg hp_pos.le hm_pos.le)
    simp only [hp0, hm0, ↓reduceIte, jensenShannonGen_apply, klGen_apply, hdiv1, hdiv2, hdiv3,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rcases hq_nn.eq_or_lt with hq0 | hq_pos
    · simp only [← hq0, m, zero_div, zero_add, zero_mul, add_zero, mul_zero]
      have hpm2 : p ω / (p ω / 2) = 2 := by field_simp [hp_pos.ne']
      rw [hpm2]
      norm_num
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    · have h1m : (1 + q ω / p ω) / 2 = m ω / p ω := by
        dsimp [m]; field_simp [hp_pos.ne']; ring
      rw [h1m, Real.log_div hm_pos.ne' hp_pos.ne', Real.log_div hq_pos.ne' hp_pos.ne',
        Real.log_div hq_pos.ne' hm_pos.ne', Real.log_div hp_pos.ne' hm_pos.ne']
      field_simp [hp_pos.ne']
      ring

/-- **Table 1 Row 7 Factor-of-2 Witness**: on `Bool` with $p = (1/2, 1/2)$ and $q = (1, 0)$,
`discreteFDiv jensenShannonGen q p = klDiv Q M + klDiv P M = (3/2) log (4/3)`, strictly twice the
$1/2$-normalized formula written in Table 1 Col 2. -/
theorem jensenShannonGen_table1_factor_discrepancy :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let q : Bool → ℝ := fun b ↦ if b then 1 else 0
    let m : Bool → ℝ := fun b ↦ (q b + p b) / 2
    ∃ (hq : IsProbDist q) (hp : IsProbDist p) (hm : IsProbDist m),
      discreteFDiv jensenShannonGen q p = ((3 / 2 * Real.log (4 / 3) : ℝ) : EReal) ∧
      discreteFDiv jensenShannonGen q p =
        ((InformationTheory.klDiv hq.toPMF.toMeasure hm.toPMF.toMeasure +
          InformationTheory.klDiv hp.toPMF.toMeasure hm.toPMF.toMeasure : ℝ≥0∞) : EReal) ∧
      discreteFDiv jensenShannonGen q p ≠
        ((((InformationTheory.klDiv hq.toPMF.toMeasure hm.toPMF.toMeasure +
          InformationTheory.klDiv hp.toPMF.toMeasure hm.toPMF.toMeasure).toReal / 2 : ℝ)) :
            EReal) := by
  let p : Bool → ℝ := fun _ ↦ 1 / 2
  let q : Bool → ℝ := fun b ↦ if b then 1 else 0
  let m : Bool → ℝ := fun b ↦ (q b + p b) / 2
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hq : IsProbDist q := ⟨fun b ↦ by cases b <;> simp [q], by simp [q]⟩
  have hac : ∀ b : Bool, p b = 0 → q b = 0 := fun _ h ↦ by simp [p] at h
  obtain ⟨hm, hkl⟩ := discreteFDiv_jensenShannonGen_eq_klDiv_midpoint hq hp hac
  have hval : discreteFDiv jensenShannonGen q p = ((3 / 2 * Real.log (4 / 3) : ℝ) : EReal) := by
    rw [discreteFDiv_of_ac jensenShannonGen hac, Fintype.sum_bool]
    simp only [p, q, jensenShannonGen_apply]
    norm_num
    simp only [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
      Real.log_div (by norm_num) (by norm_num)]
    have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Nat.cast_ofNat]
    linarith
  refine ⟨hq, hp, hm, hval, hkl, ?_⟩
  intro hhalf
  have hfin : InformationTheory.klDiv hq.toPMF.toMeasure hm.toPMF.toMeasure +
      InformationTheory.klDiv hp.toPMF.toMeasure hm.toPMF.toMeasure ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hkl
    rw [hkl] at hval
    exact EReal.top_ne_coe _ hval
  have htoReal : (InformationTheory.klDiv hq.toPMF.toMeasure hm.toPMF.toMeasure +
      InformationTheory.klDiv hp.toPMF.toMeasure hm.toPMF.toMeasure).toReal =
      3 / 2 * Real.log (4 / 3) := by
    have hcoe : ((InformationTheory.klDiv hq.toPMF.toMeasure hm.toPMF.toMeasure +
        InformationTheory.klDiv hp.toPMF.toMeasure hm.toPMF.toMeasure : ℝ≥0∞) : EReal) =
        ((3 / 2 * Real.log (4 / 3) : ℝ) : EReal) := hkl.symm.trans hval
    have := congrArg EReal.toReal hcoe
    rwa [EReal.toReal_coe_ennreal, EReal.toReal_coe] at this
  rw [hval, htoReal, EReal.coe_eq_coe_iff] at hhalf
  have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  linarith

/-- Convexity of the $\alpha$-divergence generator
$t \mapsto (t^\alpha - 1 - \alpha(t - 1)) / (\alpha(\alpha - 1))$ on `(0, ∞)` for
$\alpha \notin \{0, 1\}$. -/
theorem convexOn_alphaDiv {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t ^ α - 1 - α * (t - 1)) / (α * (α - 1))) := by
  let f : ℝ → ℝ := fun t ↦ (t ^ α - 1 - α * (t - 1)) / (α * (α - 1))
  let f' : ℝ → ℝ := fun t ↦ (t ^ (α - 1) - 1) / (α - 1)
  let f'' : ℝ → ℝ := fun t ↦ t ^ (α - 2)
  have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Ioi (0 : ℝ)) (convex_Ioi 0)
    (f := f) (f' := f') (f'' := f'') ?_ ?_ ?_ ?_
  · intro x hx
    have hx_ne : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have hr := Real.continuousAt_rpow_const x α (Or.inl hx_ne)
    exact ((((hr.sub continuousAt_const).sub
      ((continuousAt_id.sub continuousAt_const).const_mul α)).div_const _)).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hpow := Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')
    have hnum := (hpow.sub (hasDerivAt_const x 1)).sub
      (((hasDerivAt_id x).sub (hasDerivAt_const x 1)).const_mul α)
    have hdiv := hnum.div_const (α * (α - 1))
    have hdeq : (α * x ^ (α - 1) - 0 - α * (1 - 0)) / (α * (α - 1)) = f' x := by
      dsimp [f']; field_simp [hα0, hα1_ne]; ring
    exact (hdeq ▸ hdiv).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hpow := Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')
    have hdiv := (hpow.sub (hasDerivAt_const x 1)).div_const (α - 1)
    have hdeq : ((α - 1) * x ^ (α - 1 - 1) - 0) / (α - 1) = f'' x := by
      dsimp [f'']
      rw [show α - 1 - 1 = α - 2 by ring]
      field_simp [hα1_ne]
      ring
    exact (hdeq ▸ hdiv).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact Real.rpow_nonneg hx.le _

/-- Exact equality between `alphaDivGen α` and
`fDivExtension (fun t ↦ (t ^ α - 1 - α * (t - 1)) / (α * (α - 1)))` for `α ∉ {0, 1}`. -/
theorem alphaDivGen_eq_fDivExtension {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    alphaDivGen α = fDivExtension (fun t ↦ (t ^ α - 1 - α * (t - 1)) / (α * (α - 1))) := by
  have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  funext z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [alphaDivGen_apply, ite_eq_left hz, fDivExtension_of_neg _ hz]
  · rw [alphaDivGen_apply, ite_eq_right (lt_irrefl _), ite_eq_left rfl, fDivExtension_zero]
    rcases lt_or_gt_of_ne hα0 with hα_neg | hα_pos
    · rw [ite_eq_right hα_neg.not_gt]
      have hden : 0 < α * (α - 1) := mul_pos_of_neg_of_neg hα_neg (by linarith)
      have hneg_pos : 0 < -α := neg_pos.mpr hα_neg
      have hpow0 : Tendsto (fun t : ℝ ↦ t ^ (-α)) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_nhdsWithin_of_forall fun t ht ↦ Real.rpow_pos_of_pos ht (-α))
        have hc0 : ContinuousAt (fun t : ℝ ↦ t ^ (-α)) 0 :=
          (Real.continuous_rpow_const hneg_pos.le).continuousAt
        simpa [Real.zero_rpow hneg_pos.ne'] using hc0.tendsto.mono_left nhdsWithin_le_nhds
      have hpow_top : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) atTop := by
        have ht := tendsto_inv_nhdsGT_zero.comp hpow0
        refine ht.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        simp only [Function.comp_apply, Real.rpow_neg ht.le, inv_inv]
      have hlin : Tendsto (fun t : ℝ ↦ -1 - α * (t - 1)) (𝓝[>] 0) (𝓝 (-1 + α)) := by
        have hc : Continuous (fun t : ℝ ↦ -1 - α * (t - 1)) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hnum_top : Tendsto (fun t : ℝ ↦ t ^ α - 1 - α * (t - 1)) (𝓝[>] 0) atTop := by
        simpa only [sub_eq_add_neg, add_assoc] using hpow_top.atTop_add hlin
      have hfrac_top : Tendsto (fun t : ℝ ↦ (t ^ α - 1 - α * (t - 1)) / (α * (α - 1)))
          (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using hnum_top.atTop_mul_const (inv_pos.mpr hden)
      exact (tendsto_nhds_unique (tendsto_fDivAtZero (convexOn_alphaDiv hα0 hα1))
        (EReal.tendsto_coe_atTop.comp hfrac_top)).symm
    · rw [ite_eq_left hα_pos, fDivAtZero_def]
      have hcont : Continuous
          (fun t : ℝ ↦ (((t ^ α - 1 - α * (t - 1)) / (α * (α - 1)) : ℝ) : EReal)) := by
        refine continuous_coe_real_ereal.comp ?_
        exact (((Real.continuous_rpow_const hα_pos.le).sub continuous_const).sub
          ((continuous_id.sub continuous_const).const_mul α)).div_const _
      have htend :
          Tendsto
            (fun t : ℝ ↦ (((t ^ α - 1 - α * (t - 1)) / (α * (α - 1)) : ℝ) : EReal))
            (𝓝[>] 0)
            (𝓝 (((((0 : ℝ) ^ α - 1 - α * (0 - 1)) / (α * (α - 1)) : ℝ) : EReal))) :=
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hval : ((0 : ℝ) ^ α - 1 - α * (0 - 1)) / (α * (α - 1)) = 1 / α := by
        rw [Real.zero_rpow hα0]; field_simp [hα0, hα1_ne]; ring
      rw [← hval]
      exact htend.limUnder_eq.symm
  · rw [alphaDivGen_apply, ite_eq_right hz.not_gt, ite_eq_right hz.ne', fDivExtension_of_pos _ hz]

/-- Unconditional bridge between `discreteFDiv (alphaDivGen α) q p` and
`InformationTheory.fDiv` for `α ∉ {0, 1}`. -/
theorem discreteFDiv_alphaDivGen_eq_fDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {q p : Ω → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv (alphaDivGen α) q p =
      ((InformationTheory.fDiv
        (fun t : ℝ ↦ (t ^ α - 1 - α * (t - 1)) / (α * (α - 1)))
        hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  have hf1 : ((1 : ℝ) ^ α - 1 - α * (1 - 1)) / (α * (α - 1)) = 0 := by simp
  rw [alphaDivGen_eq_fDivExtension hα0 hα1]
  exact discreteFDiv_fDivExtension_eq hq hp (convexOn_alphaDiv hα0 hα1) hf1

/-- Argument-swap duality for Table 1 Row 8 $\alpha$-divergences: under mutual support equivalence
`∀ ω, p ω = 0 ↔ q ω = 0`, `discreteFDiv (alphaDivGen α) q p = discreteFDiv (alphaDivGen (1 - α))
p q` for all `α ∉ {0, 1}`. -/
theorem discreteFDiv_alphaDivGen_swap {Ω : Type*} [Fintype Ω] {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) (hpq : ∀ ω, p ω = 0 ↔ q ω = 0) :
    discreteFDiv (alphaDivGen α) q p = discreteFDiv (alphaDivGen (1 - α)) p q := by
  have hac1 : ∀ ω, p ω = 0 → q ω = 0 := fun ω h ↦ (hpq ω).mp h
  have hac2 : ∀ ω, q ω = 0 → p ω = 0 := fun ω h ↦ (hpq ω).mpr h
  rw [discreteFDiv_of_ac _ hac1, discreteFDiv_of_ac _ hac2]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hp0 : p ω = 0
  · have hq0 : q ω = 0 := (hpq ω).mp hp0
    simp [hp0, hq0]
  · have hq0 : q ω ≠ 0 := fun h ↦ hp0 ((hpq ω).mpr h)
    have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
    have hq_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)
    have h1 : 0 < q ω / p ω := div_pos hq_pos hp_pos
    have h2 : 0 < p ω / q ω := div_pos hp_pos hq_pos
    simp only [hp0, hq0, ↓reduceIte, alphaDivGen_apply, h1.not_gt, h1.ne', h2.not_gt, h2.ne',
      ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    have hden : (1 - α) * ((1 - α) - 1) = α * (α - 1) := by ring
    have hpow : p ω * (q ω / p ω) ^ α = q ω * (p ω / q ω) ^ (1 - α) := by
      rw [Real.div_rpow hq_pos.le hp_pos.le, Real.div_rpow hp_pos.le hq_pos.le,
        Real.rpow_sub hp_pos, Real.rpow_sub hq_pos, Real.rpow_one, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hp_pos α).ne', (Real.rpow_pos_of_pos hq_pos α).ne']
    rw [hden]
    calc p ω * (((q ω / p ω) ^ α - 1 - α * (q ω / p ω - 1)) / (α * (α - 1)))
        = (p ω * (q ω / p ω) ^ α - p ω - α * (q ω - p ω)) / (α * (α - 1)) := by
          field_simp [hp_pos.ne']
      _ = (q ω * (p ω / q ω) ^ (1 - α) - q ω - (1 - α) * (p ω - q ω)) / (α * (α - 1)) := by
          rw [hpow]; ring_nf
      _ = q ω * (((p ω / q ω) ^ (1 - α) - 1 - (1 - α) * (p ω / q ω - 1)) /
            (α * (α - 1))) := by
          field_simp [hq_pos.ne']

/-- Exact bridge between `discreteFDiv (alphaDivGen α) q p` and
`InformationTheory.hellingerIntegral` for `α ∈ (0, 1)` under support containment `Q ≪ P`. -/
theorem discreteFDiv_alphaDivGen_eq_one_sub_hellingerIntegral {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) (hac : ∀ ω, p ω = 0 → q ω = 0) :
    discreteFDiv (alphaDivGen α) q p =
      (((1 - (InformationTheory.hellingerIntegral α
        hq.toPMF.toMeasure hp.toPMF.toMeasure).toReal) / (α * (1 - α)) : ℝ) : EReal) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hhell : InformationTheory.hellingerIntegral α hq.toPMF.toMeasure hp.toPMF.toMeasure =
      ENNReal.ofReal (∑ ω : Ω, q ω ^ α * p ω ^ (1 - α)) := by
    rw [InformationTheory.hellingerIntegral_fintype _ hα0 hα1,
      ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
        mul_nonneg (Real.rpow_nonneg (hq.nonneg ω) _) (Real.rpow_nonneg (hp.nonneg ω) _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
      hq.toPMF_apply, hp.toPMF_apply,
      ENNReal.ofReal_mul (Real.rpow_nonneg (hq.nonneg ω) _),
      ENNReal.ofReal_rpow_of_nonneg (hq.nonneg ω) hα0.le,
      ENNReal.ofReal_rpow_of_nonneg (hp.nonneg ω) h1α.le]
  rw [hhell, ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω _ ↦
    mul_nonneg (Real.rpow_nonneg (hq.nonneg ω) _) (Real.rpow_nonneg (hp.nonneg ω) _)),
    discreteFDiv_of_ac (alphaDivGen α) hac]
  have hterm (ω : Ω) :
      (if p ω = 0 then (0 : EReal) else (p ω : EReal) * alphaDivGen α (q ω / p ω)) =
        (((p ω * (1 - α) + q ω * α - q ω ^ α * p ω ^ (1 - α)) /
          (α * (1 - α)) : ℝ) : EReal) := by
    by_cases hp0 : p ω = 0
    · have hq0 : q ω = 0 := hac ω hp0
      simp [hp0, hq0, Real.zero_rpow hα0.ne', Real.zero_rpow h1α.ne']
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      rcases (hq.nonneg ω).eq_or_lt with hq0 | hq_pos
      · rw [← hq0, zero_div]
        simp only [hp0, ↓reduceIte, alphaDivGen_apply, lt_irrefl, hα0,
          Real.zero_rpow hα0.ne', ← EReal.coe_mul, EReal.coe_eq_coe_iff]
        field_simp [hα0.ne', h1α.ne']
        ring
      · have hdiv_pos : 0 < q ω / p ω := div_pos hq_pos hp_pos
        simp only [hp0, ↓reduceIte, alphaDivGen_apply, hdiv_pos.not_gt, hdiv_pos.ne',
          ← EReal.coe_mul, EReal.coe_eq_coe_iff]
        rw [Real.div_rpow hq_pos.le hp_pos.le, Real.rpow_sub hp_pos, Real.rpow_one]
        have hpa : p ω ^ α ≠ 0 := (Real.rpow_pos_of_pos hp_pos α).ne'
        rw [show α * (α - 1) = -(α * (1 - α)) by ring]
        field_simp [hα0.ne', h1α.ne', hp_pos.ne', hpa]
        ring
  simp_rw [hterm]
  rw [coe_finset_sum_ereal, EReal.coe_eq_coe_iff, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp.sum_eq_one, hq.sum_eq_one]
  ring

/-! ### Section 5 Eqs. \eqref{h2}--\eqref{alphaD} & L399: Hellinger Bounds & Empirical Range -/

/-- Exact bridge between discrete Hellinger divergence `discreteFDiv hellingerHalfGen q p` and
`InformationTheory.ehellingerSq`. -/
theorem discreteFDiv_hellingerHalfGen_eq_ehellingerSq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hac : ∀ ω, p ω = 0 → q ω = 0) :
    discreteFDiv hellingerHalfGen q p =
      ((InformationTheory.ehellingerSq hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  have h1 : (1 : ℝ≥0∞) =
      InformationTheory.ehellingerSq hq.toPMF.toMeasure hp.toPMF.toMeasure +
      InformationTheory.ehellingerAffinity hq.toPMF.toMeasure hp.toPMF.toMeasure :=
    (InformationTheory.ehellingerSq_add_ehellingerAffinity
      (μ := hq.toPMF.toMeasure) (ν := hp.toPMF.toMeasure)).symm
  have haff : InformationTheory.ehellingerAffinity hq.toPMF.toMeasure hp.toPMF.toMeasure =
      ENNReal.ofReal (∑ ω : Ω, Real.sqrt (q ω) * Real.sqrt (p ω)) := by
    rw [InformationTheory.ehellingerAffinity_def,
      InformationTheory.hellingerIntegral_fintype _ (by norm_num) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), hq.toPMF_apply,
      hp.toPMF_apply, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ENNReal.ofReal_mul (Real.rpow_nonneg (hq.nonneg ω) _),
      ENNReal.ofReal_rpow_of_nonneg (hq.nonneg ω) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (hp.nonneg ω) (by positivity)]
  have haff_le : ∑ ω : Ω, Real.sqrt (q ω) * Real.sqrt (p ω) ≤ 1 := by
    have hsum : (∑ ω : Ω, Real.sqrt (q ω) * Real.sqrt (p ω)) ≤
        ∑ ω : Ω, (q ω + p ω) / 2 := by
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hsq := sq_nonneg (Real.sqrt (q ω) - Real.sqrt (p ω))
      rw [sub_sq, Real.sq_sqrt (hq.nonneg ω), Real.sq_sqrt (hp.nonneg ω)] at hsq
      linarith
    rw [← Finset.sum_div, Finset.sum_add_distrib, hq.sum_eq_one, hp.sum_eq_one] at hsum
    linarith
  have haff_nn : 0 ≤ ∑ ω : Ω, Real.sqrt (q ω) * Real.sqrt (p ω) :=
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have heh_eq : InformationTheory.ehellingerSq hq.toPMF.toMeasure hp.toPMF.toMeasure =
      ENNReal.ofReal (1 - ∑ ω : Ω, Real.sqrt (q ω) * Real.sqrt (p ω)) := by
    have hsub : InformationTheory.ehellingerSq hq.toPMF.toMeasure hp.toPMF.toMeasure =
        1 - InformationTheory.ehellingerAffinity hq.toPMF.toMeasure hp.toPMF.toMeasure :=
      ENNReal.eq_sub_of_add_eq (by rw [haff]; exact ENNReal.ofReal_ne_top) h1.symm
    rw [hsub, haff, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ haff_nn]
  rw [heh_eq, EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.mpr haff_le),
    discreteFDiv_of_ac _ hac]
  have hterm (ω : Ω) :
      (if p ω = 0 then (0 : EReal) else (p ω : EReal) * hellingerHalfGen (q ω / p ω)) =
      (((q ω / 2 + p ω / 2 - Real.sqrt (q ω) * Real.sqrt (p ω)) : ℝ) : EReal) := by
    by_cases hp0 : p ω = 0
    · simp only [hp0, ↓reduceIte, hac ω hp0, Real.sqrt_zero, mul_zero, zero_div, add_zero,
        sub_zero, EReal.coe_zero]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      have hdiv_nn : 0 ≤ q ω / p ω := div_nonneg (hq.nonneg ω) hp_pos.le
      simp only [hp0, ↓reduceIte, hellingerHalfGen_apply, not_lt.mpr hdiv_nn, ← EReal.coe_mul]
      congr 1
      have hsqrt_div : Real.sqrt (q ω / p ω) = Real.sqrt (q ω) / Real.sqrt (p ω) :=
        Real.sqrt_div (hq.nonneg ω) (p ω)
      rw [hsqrt_div]
      have hsp_pos : 0 < Real.sqrt (p ω) := Real.sqrt_pos.mpr hp_pos
      have hsqq : Real.sqrt (q ω) ^ 2 = q ω := Real.sq_sqrt (hq.nonneg ω)
      have hsqp : Real.sqrt (p ω) ^ 2 = p ω := Real.sq_sqrt hp_pos.le
      field_simp [hsp_pos.ne']
      nlinarith [hsqq, hsqp]
  simp_rw [hterm]
  rw [coe_finset_sum_ereal, EReal.coe_eq_coe_iff, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, hq.sum_eq_one, hp.sum_eq_one]
  ring

/-- **Hellinger--Total-Variation--KL Inequality Chain**: for any probability measures $P, Q$,
writing $H^2(P, Q) = \mathrm{toReal}(\mathrm{ehellingerSq}\,P\,Q)$ and
$D_{\mathrm{TV}}(P, Q) = \frac{1}{2}\,\mathrm{toReal}(\mathrm{etvDist}\,P\,Q)$, one has
$H^2(P, Q) \le D_{\mathrm{TV}}(P, Q) \le \sqrt{2}\,H(P, Q)$ and
$2 H^2(P, Q) \le D_{\mathrm{KL}}(P \,\|\, Q)$. -/
theorem section5_hellinger_tv_kl_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let H2 := (InformationTheory.ehellingerSq P Q).toReal
    let DTV := (MeasureTheory.etvDist P Q).toReal / 2
    H2 ≤ DTV ∧
      DTV ≤ Real.sqrt 2 * Real.sqrt H2 ∧
      ENNReal.ofReal (2 * H2) ≤ InformationTheory.klDiv P Q := by
  intro H2 DTV
  have h2_lt : InformationTheory.ehellingerSq P Q < ∞ := by
    have hle : InformationTheory.ehellingerSq P Q ≤ 1 := by
      have h := InformationTheory.ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q)
      exact le_self_add.trans_eq h
    exact hle.trans_lt ENNReal.one_lt_top
  have hetv_lt : MeasureTheory.etvDist P Q < ∞ := by
    have hsq := InformationTheory.etvDist_sq_le_eight_mul_ehellingerSq (μ := P) (ν := Q)
    by_contra htop
    have htop' : MeasureTheory.etvDist P Q = ∞ := top_unique (not_lt.mp htop)
    rw [htop', ENNReal.top_pow two_ne_zero] at hsq
    have hfin : 8 * InformationTheory.ehellingerSq P Q < ∞ :=
      ENNReal.mul_lt_top (by norm_num) h2_lt
    exact (not_le_of_gt hfin) hsq
  have hle1 := InformationTheory.two_mul_ehellingerSq_le_etvDist (μ := P) (ν := Q)
  have hle2 := InformationTheory.etvDist_sq_le_eight_mul_ehellingerSq (μ := P) (ν := Q)
  have htr1 : 2 * H2 ≤ 2 * DTV := by
    have h := ENNReal.toReal_mono hetv_lt.ne hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
    dsimp [H2, DTV] at h ⊢
    linarith
  have htr2 : (2 * DTV) ^ 2 ≤ 8 * H2 := by
    have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) h2_lt).ne hle2
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
    dsimp [H2, DTV] at h ⊢
    linarith
  have hH2_nn : 0 ≤ H2 := ENNReal.toReal_nonneg
  have hDTV_nn : 0 ≤ DTV := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  refine ⟨by linarith, ?_, ?_⟩
  · have hsq_le : DTV ^ 2 ≤ (Real.sqrt 2 * Real.sqrt H2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hH2_nn]
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt 2 * Real.sqrt H2 := by positivity
    nlinarith [sq_nonneg (DTV - Real.sqrt 2 * Real.sqrt H2)]
  · have heq : ENNReal.ofReal (2 * H2) = ENNReal.ofReal (InformationTheory.hellingerSq P Q) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal h2_lt.ne,
        InformationTheory.two_mul_ehellingerSq_eq_ofReal_hellingerSq]
    rw [heq]
    exact InformationTheory.ofReal_hellingerSq_le_klDiv P Q

/-- At $\alpha = 2$, `alphaDivGen 2` is exactly one half of `pearsonChiSqGen`. -/
theorem alphaDivGen_two_eq_half_pearsonChiSq (u : ℝ) :
    alphaDivGen 2 u = ((1 / 2 : ℝ) : EReal) * pearsonChiSqGen u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp only [alphaDivGen_apply, pearsonChiSqGen_apply, hu, ↓reduceIte,
      EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · simp only [alphaDivGen_apply, pearsonChiSqGen_apply, lt_irrefl, ↓reduceIte,
      show (0 : ℝ) < 2 by norm_num, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    ring
  · simp only [alphaDivGen_apply, pearsonChiSqGen_apply, not_lt.mpr hu.le, hu.ne', ↓reduceIte,
      ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    norm_num
    ring

/-- At $\alpha = -1$, `alphaDivGen (-1)` is exactly one half of `neymanChiSqGen`. -/
theorem alphaDivGen_neg_one_eq_half_neymanChiSq (u : ℝ) :
    alphaDivGen (-1) u = ((1 / 2 : ℝ) : EReal) * neymanChiSqGen u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp only [alphaDivGen_apply, neymanChiSqGen_apply, hu, hu.le, ↓reduceIte,
      EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · simp only [alphaDivGen_apply, neymanChiSqGen_apply, lt_irrefl, le_refl, ↓reduceIte,
      not_lt.mpr (by norm_num : (-1 : ℝ) ≤ 0),
      EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · simp only [alphaDivGen_apply, neymanChiSqGen_apply, not_lt.mpr hu.le, not_le.mpr hu, hu.ne',
      ↓reduceIte, ← EReal.coe_mul, EReal.coe_eq_coe_iff, Real.rpow_neg_one]
    field_simp [hu.ne']
    ring

private lemma discreteFDiv_pos_mul {Ω : Type*} [Fintype Ω] {c : ℝ} (hc : 0 < c)
    {φ : ℝ → EReal} (hφ : ∀ u, 0 ≤ φ u) (q : Ω → ℝ) {p : Ω → ℝ} (hp : IsProbDist p) :
    discreteFDiv (fun u ↦ (c : EReal) * φ u) q p = (c : EReal) * discreteFDiv φ q p := by
  by_cases hac : ∀ ω, p ω = 0 → q ω = 0
  · rw [discreteFDiv_of_ac _ hac, discreteFDiv_of_ac _ hac]
    have hnn_all : ∀ ω ∈ (Finset.univ : Finset Ω),
        (0 : EReal) ≤ if p ω = 0 then (0 : EReal) else (p ω : EReal) * φ (q ω / p ω) :=
      fun ω _ ↦ by
        by_cases hp0 : p ω = 0
        · simp [hp0]
        · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
          simp only [hp0, ↓reduceIte]
          rcases eq_or_ne (φ (q ω / p ω)) ⊤ with htop | hntop
          · simp [htop, EReal.coe_mul_top_of_pos hp_pos]
          · have hnbot : φ (q ω / p ω) ≠ ⊥ :=
              (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hφ _)).ne'
            rw [← EReal.coe_toReal hntop hnbot, ← EReal.coe_mul, EReal.coe_nonneg]
            exact mul_nonneg hp_pos.le (EReal.toReal_nonneg (hφ _))
    have hmul : ∀ (s : Finset Ω) (g : Ω → EReal), (∀ ω ∈ s, 0 ≤ g ω) →
        (c : EReal) * ∑ ω ∈ s, g ω = ∑ ω ∈ s, (c : EReal) * g ω := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a u hau ih =>
          rw [Finset.sum_insert hau, EReal.left_distrib_of_nonneg
            (hg a (Finset.mem_insert_self a u))
            (Finset.sum_nonneg fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)),
            Finset.sum_insert hau, ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)]
    rw [hmul Finset.univ _ hnn_all]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      simp only [hp0, ↓reduceIte]
      rcases eq_or_ne (φ (q ω / p ω)) ⊤ with htop | hntop
      · simp [htop, EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hp_pos]
      · have hnbot : φ (q ω / p ω) ≠ ⊥ :=
          (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hφ _)).ne'
        rw [← EReal.coe_toReal hntop hnbot, ← EReal.coe_mul, ← EReal.coe_mul,
          ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
        ring
  · rw [discreteFDiv_of_not_ac _ hac, discreteFDiv_of_not_ac _ hac,
      EReal.coe_mul_top_of_pos hc]

/-- At $\alpha = 2$ (equivalently Amari parameter $-1$), `discreteFDiv (alphaDivGen 2) q p` equals
half the Pearson $\chi^2$-divergence `chiSqDiv Q P`. -/
theorem discreteFDiv_alphaDivGen_two_eq_half_chiSqDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q) (hp : IsProbDist p) :
    discreteFDiv (alphaDivGen 2) q p =
      ((1 / 2 : ℝ) : EReal) *
        ((InformationTheory.chiSqDiv hq.toPMF.toMeasure hp.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  have hfun : alphaDivGen 2 = fun u ↦ ((1 / 2 : ℝ) : EReal) * pearsonChiSqGen u :=
    funext alphaDivGen_two_eq_half_pearsonChiSq
  have hnn : ∀ u : ℝ, 0 ≤ pearsonChiSqGen u := fun u ↦ by
    by_cases hu : u < 0
    · simp [pearsonChiSqGen_apply, hu]
    · simp only [pearsonChiSqGen_apply, hu, ↓reduceIte, EReal.coe_nonneg]
      exact sq_nonneg _
  rw [hfun, discreteFDiv_pos_mul (by norm_num) hnn q hp,
    discreteFDiv_pearsonChiSqGen_eq_chiSqDiv hq hp]

/-- At $\alpha = -1$ (equivalently Amari parameter $2$), `discreteFDiv (alphaDivGen (-1)) q p`
equals half the reversed Pearson $\chi^2$-divergence `chiSqDiv P Q` under `Q ≪ P`. -/
theorem discreteFDiv_alphaDivGen_neg_one_eq_half_chiSqDiv {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {q p : Ω → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : ∀ ω, p ω = 0 → q ω = 0) :
    discreteFDiv (alphaDivGen (-1)) q p =
      ((1 / 2 : ℝ) : EReal) *
        ((InformationTheory.chiSqDiv hp.toPMF.toMeasure hq.toPMF.toMeasure : ℝ≥0∞) : EReal) := by
  have hfun : alphaDivGen (-1) = fun u ↦ ((1 / 2 : ℝ) : EReal) * neymanChiSqGen u :=
    funext alphaDivGen_neg_one_eq_half_neymanChiSq
  have hnn : ∀ u : ℝ, 0 ≤ neymanChiSqGen u := fun u ↦ by
    by_cases hu : u ≤ 0
    · simp [neymanChiSqGen_apply, hu]
    · simp only [neymanChiSqGen_apply, hu, ↓reduceIte, EReal.coe_nonneg]
      exact div_nonneg (sq_nonneg _) (not_le.mp hu).le
  rw [hfun, discreteFDiv_pos_mul (by norm_num) hnn q hp,
    discreteFDiv_neymanChiSqGen_eq_chiSqDiv hq hp hac]

/-- **Amari $\alpha$-Divergence Formula ($\alpha < 1$, $\alpha \ne 0$)**: for $\alpha < 1$ with
$\alpha \ne 0$ (covering $\alpha \in (0, 1)$ as well as Pearson $\chi^2$ at $\alpha = -1$) and
$p, q \in \Delta(\Omega)$ with $p > 0$ everywhere, `discreteFDiv (alphaDivGen (1 - α)) q p` equals
$\frac{1}{\alpha(1 - \alpha)}(1 - \sum_\omega (q_\omega / p_\omega)^{1 - \alpha} p_\omega) =
\frac{1}{\alpha} + \frac{1}{1 - \alpha} - \frac{1}{\alpha(1 - \alpha)} \sum_\omega
(q_\omega / p_\omega)^{1 - \alpha} p_\omega$. -/
theorem discreteFDiv_alphaDiv_amari_eq_of_lt_one {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_pos : ∀ ω, 0 < p ω)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α < 1) :
    discreteFDiv (alphaDivGen (1 - α)) q p =
      ((1 / (α * (1 - α)) * (1 - ∑ ω : Ω, (q ω / p ω) ^ (1 - α) * p ω) : ℝ) : EReal) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
  rw [discreteFDiv_of_pos _ q hp_pos]
  have hterm (ω : Ω) :
      (p ω : EReal) * alphaDivGen (1 - α) (q ω / p ω) =
        (((p ω * (1 + (1 - α) * (q ω / p ω - 1) - (q ω / p ω) ^ (1 - α))) /
          (α * (1 - α)) : ℝ) : EReal) := by
    have hq_nn : 0 ≤ q ω := hq.nonneg ω
    rcases hq_nn.eq_or_lt with hq0 | hq_pos
    · rw [← hq0, zero_div]
      simp only [alphaDivGen_apply, lt_irrefl, ↓reduceIte, h1α_pos, Real.zero_rpow h1α_ne,
        ← EReal.coe_mul]
      congr 1
      field_simp [hα0, h1α_ne]
      ring
    · have hdiv_pos : 0 < q ω / p ω := div_pos hq_pos (hp_pos ω)
      simp only [alphaDivGen_apply, not_lt.mpr hdiv_pos.le, hdiv_pos.ne', ↓reduceIte,
        ← EReal.coe_mul]
      congr 1
      have hneg_a : (1 - α) - 1 = -α := by ring
      rw [hneg_a]
      field_simp [hα0, h1α_ne]
      ring
  simp_rw [hterm]
  rw [coe_finset_sum_ereal, EReal.coe_eq_coe_iff, ← Finset.sum_div]
  have hnum : (∑ ω : Ω, p ω * (1 + (1 - α) * (q ω / p ω - 1) - (q ω / p ω) ^ (1 - α))) =
      1 - ∑ ω : Ω, (q ω / p ω) ^ (1 - α) * p ω := by
    have heq_term (ω : Ω) :
        p ω * (1 + (1 - α) * (q ω / p ω - 1) - (q ω / p ω) ^ (1 - α)) =
          α * p ω + (1 - α) * q ω - (q ω / p ω) ^ (1 - α) * p ω := by
      have hp_ne := (hp_pos ω).ne'
      field_simp [hp_ne]; ring
    simp_rw [heq_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.sum_eq_one, hq.sum_eq_one]
    ring
  rw [hnum]
  ring

/-- **Amari $\alpha$-Divergence Formula ($\alpha \notin \{0, 1\}$)**: for every $\alpha \notin
\{0, 1\}$ (covering all $\alpha < 1$ and $\alpha > 1$, including Neyman $\chi^2$ at $\alpha = 2$)
and strictly positive $p, q \in \Delta(\Omega)$, `discreteFDiv (alphaDivGen (1 - α)) q p` equals
$\frac{1}{\alpha} + \frac{1}{1 - \alpha} - \frac{1}{\alpha(1 - \alpha)} \sum_\omega
(q_\omega / p_\omega)^{1 - \alpha} p_\omega$. -/
theorem discreteFDiv_alphaDiv_amari_eq_of_ne {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_pos : ∀ ω, 0 < p ω) (hq_pos : ∀ ω, 0 < q ω)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    discreteFDiv (alphaDivGen (1 - α)) q p =
      ((1 / α + 1 / (1 - α) -
        1 / (α * (1 - α)) * ∑ ω : Ω, (q ω / p ω) ^ (1 - α) * p ω : ℝ) : EReal) := by
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  rw [discreteFDiv_of_pos _ q hp_pos]
  have hterm (ω : Ω) :
      (p ω : EReal) * alphaDivGen (1 - α) (q ω / p ω) =
        (((p ω * (1 + (1 - α) * (q ω / p ω - 1) - (q ω / p ω) ^ (1 - α))) /
          (α * (1 - α)) : ℝ) : EReal) := by
    have hdiv_pos : 0 < q ω / p ω := div_pos (hq_pos ω) (hp_pos ω)
    simp only [alphaDivGen_apply, not_lt.mpr hdiv_pos.le, hdiv_pos.ne', ↓reduceIte,
      ← EReal.coe_mul]
    congr 1
    have hneg_a : (1 - α) - 1 = -α := by ring
    rw [hneg_a]
    field_simp [hα0, h1α_ne]
    ring
  simp_rw [hterm]
  rw [coe_finset_sum_ereal, EReal.coe_eq_coe_iff, ← Finset.sum_div]
  have hnum : (∑ ω : Ω, p ω * (1 + (1 - α) * (q ω / p ω - 1) - (q ω / p ω) ^ (1 - α))) =
      1 - ∑ ω : Ω, (q ω / p ω) ^ (1 - α) * p ω := by
    have heq_term (ω : Ω) :
        p ω * (1 + (1 - α) * (q ω / p ω - 1) - (q ω / p ω) ^ (1 - α)) =
          α * p ω + (1 - α) * q ω - (q ω / p ω) ^ (1 - α) * p ω := by
      have hp_ne := (hp_pos ω).ne'
      field_simp [hp_ne]; ring
    simp_rw [heq_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.sum_eq_one, hq.sum_eq_one]
    ring
  rw [hnum]
  field_simp [hα0, h1α_ne]
  ring

/-- **Amari $\alpha$-Divergence Formula**: for $\alpha \in (0, 1)$ and probability distributions
$p, q \in \Delta(\Omega)$ with $p > 0$ everywhere, `discreteFDiv (alphaDivGen (1 - α)) q p` equals
$\frac{1}{\alpha(1 - \alpha)}(1 - \sum_\omega (q_\omega / p_\omega)^{1 - \alpha} p_\omega)$. -/
theorem discreteFDiv_alphaDiv_amari_eq {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_pos : ∀ ω, 0 < p ω)
    {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) :
    discreteFDiv (alphaDivGen (1 - α)) q p =
      ((1 / (α * (1 - α)) * (1 - ∑ ω : Ω, (q ω / p ω) ^ (1 - α) * p ω) : ℝ) : EReal) :=
  discreteFDiv_alphaDiv_amari_eq_of_lt_one hp hq hp_pos _hα0.ne' hα1

/-- At $\alpha = 1/2$, Amari $\alpha$-divergence `discreteFDiv (alphaDivGen (1 / 2)) q p` equals
`4 * discreteFDiv hellingerHalfGen q p`. -/
theorem discreteFDiv_alphaDiv_half_eq_four_mul_hellinger {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_pos : ∀ ω, 0 < p ω) :
    discreteFDiv (alphaDivGen (1 / 2)) q p =
      (4 : EReal) * discreteFDiv hellingerHalfGen q p := by
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hamari := discreteFDiv_alphaDiv_amari_eq hp hq hp_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [h12] at hamari
  rw [hamari, discreteFDiv_of_pos hellingerHalfGen q hp_pos]
  have hterm (ω : Ω) : (p ω : EReal) * hellingerHalfGen (q ω / p ω) =
      ((p ω * ((Real.sqrt (q ω / p ω) - 1) ^ 2 / 2) : ℝ) : EReal) := by
    have hdiv_nn : ¬ q ω / p ω < 0 := not_lt.mpr (div_nonneg (hq.nonneg ω) (hp_pos ω).le)
    simp [hellingerHalfGen_apply, hdiv_nn, ← EReal.coe_mul]
  simp_rw [hterm]
  rw [coe_finset_sum_ereal, show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_mul,
    EReal.coe_eq_coe_iff]
  have hsum_h : (∑ ω : Ω, p ω * ((Real.sqrt (q ω / p ω) - 1) ^ 2 / 2)) =
      (1 / 2) * (∑ ω : Ω, q ω + ∑ ω : Ω, p ω -
        2 * ∑ ω : Ω, (q ω / p ω) ^ (1 / 2 : ℝ) * p ω) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hp_ne := (hp_pos ω).ne'
    have hdiv_nn : 0 ≤ q ω / p ω := div_nonneg (hq.nonneg ω) (hp_pos ω).le
    rw [← Real.sqrt_eq_rpow]
    have hsq := Real.sq_sqrt hdiv_nn
    have hmul : Real.sqrt (q ω / p ω) ^ 2 * p ω = q ω := by
      rw [hsq, div_mul_cancel₀ _ hp_ne]
    nlinarith
  rw [hsum_h, hq.sum_eq_one, hp.sum_eq_one]
  ring

/-- **Empirical Squared Hellinger Range**: for a historic path of length $T > 0$ with uniform
nominal distribution $\bar{p}_t = 1/T$, the squared Hellinger distance $D_{H^2}(q \,\|\, \bar{p})$
of any perturbation probability vector $q \in \Delta(\mathrm{Fin}\,T)$ lies in
$[0, 1 - \sqrt{1/T}]$. -/
theorem empirical_hellingerSq_mem_Icc {T : ℕ} (hT : 0 < T) {q : Fin T → ℝ} (hq : IsProbDist q) :
    ∃ d : ℝ, discreteFDiv hellingerHalfGen q (uniformDist (Fin T)) = (d : EReal) ∧
      d ∈ Set.Icc 0 (1 - Real.sqrt (1 / (T : ℝ))) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hunif_pos : ∀ t : Fin T, 0 < uniformDist (Fin T) t := fun _ ↦ by
    simp [uniformDist_apply, hT_pos]
  rw [discreteFDiv_of_pos hellingerHalfGen q hunif_pos]
  set d := ∑ t : Fin T, (T : ℝ)⁻¹ * ((Real.sqrt (q t / (T : ℝ)⁻¹) - 1) ^ 2 / 2)
  refine ⟨d, ?_, ?_, ?_⟩
  · have hterm (t : Fin T) :
        (uniformDist (Fin T) t : EReal) *
          hellingerHalfGen (q t / uniformDist (Fin T) t) =
        (((T : ℝ)⁻¹ * ((Real.sqrt (q t / (T : ℝ)⁻¹) - 1) ^ 2 / 2) : ℝ) : EReal) := by
      have hu : uniformDist (Fin T) t = (T : ℝ)⁻¹ := by simp [uniformDist_apply]
      rw [hu, hellingerHalfGen_apply]
      have hnn : ¬ q t / (T : ℝ)⁻¹ < 0 := not_lt.mpr (div_nonneg (hq.nonneg t) (by positivity))
      rw [ite_eq_right hnn, ← EReal.coe_mul]
    simp_rw [hterm]
    exact coe_finset_sum_ereal Finset.univ _
  · exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity) (div_nonneg (sq_nonneg _)
      (by norm_num))
  · have hd_eq : d = 1 - Real.sqrt (1 / (T : ℝ)) * ∑ t : Fin T, Real.sqrt (q t) := by
      dsimp [d]
      have hstep (t : Fin T) :
          (T : ℝ)⁻¹ * ((Real.sqrt (q t / (T : ℝ)⁻¹) - 1) ^ 2 / 2) =
            q t / 2 + (T : ℝ)⁻¹ / 2 - Real.sqrt (1 / (T : ℝ)) * Real.sqrt (q t) := by
        have hq_nn := hq.nonneg t
        have hdiv_eq : q t / (T : ℝ)⁻¹ = (T : ℝ) * q t := by field_simp [hT_ne]
        rw [hdiv_eq]
        have hsq_prod : Real.sqrt ((T : ℝ) * q t) ^ 2 = (T : ℝ) * q t :=
          Real.sq_sqrt (mul_nonneg hT_pos.le hq_nn)
        have hsqrt_mul : (T : ℝ)⁻¹ * Real.sqrt ((T : ℝ) * q t) =
            Real.sqrt (1 / (T : ℝ)) * Real.sqrt (q t) := by
          rw [Real.sqrt_mul hT_pos.le, one_div, Real.sqrt_inv]
          have hT_sq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
          field_simp [hT_ne, (Real.sqrt_pos.mpr hT_pos).ne']
          rw [hT_sq]
        calc (T : ℝ)⁻¹ * ((Real.sqrt ((T : ℝ) * q t) - 1) ^ 2 / 2)
            = (T : ℝ)⁻¹ * (Real.sqrt ((T : ℝ) * q t) ^ 2) / 2 + (T : ℝ)⁻¹ / 2 -
                (T : ℝ)⁻¹ * Real.sqrt ((T : ℝ) * q t) := by ring
          _ = q t / 2 + (T : ℝ)⁻¹ / 2 - Real.sqrt (1 / (T : ℝ)) * Real.sqrt (q t) := by
                rw [hsq_prod, hsqrt_mul, inv_mul_cancel_left₀ hT_ne]
      simp_rw [hstep]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hq.sum_eq_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
        mul_inv_cancel₀ hT_ne, ← Finset.mul_sum]
      ring
    rw [hd_eq]
    have hsum_ge_one : 1 ≤ ∑ t : Fin T, Real.sqrt (q t) := by
      rw [← hq.sum_eq_one]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hq_nn := hq.nonneg t
      have hq_le1 : q t ≤ 1 := hq.le_one t
      have hsq_le : q t ^ 2 ≤ q t := by nlinarith
      simpa only [Real.sqrt_sq hq_nn] using Real.sqrt_le_sqrt hsq_le
    have hroot_nn : 0 ≤ Real.sqrt (1 / (T : ℝ)) := Real.sqrt_nonneg _
    nlinarith

/-- Attainment of the upper endpoint $1 - \sqrt{1/T}$ of `empirical_hellingerSq_mem_Icc` at any
Dirac point mass $q = \mathbf{e}_{t_0}$. -/
theorem empirical_hellingerSq_dirac {T : ℕ} (hT : 0 < T) (t₀ : Fin T) :
    discreteFDiv hellingerHalfGen (fun t ↦ if t = t₀ then (1 : ℝ) else 0)
      (uniformDist (Fin T)) = ((1 - Real.sqrt (1 / (T : ℝ)) : ℝ) : EReal) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hunif_pos : ∀ t : Fin T, 0 < uniformDist (Fin T) t := fun _ ↦ by
    simp [uniformDist_apply, hT_pos]
  rw [discreteFDiv_of_pos hellingerHalfGen _ hunif_pos]
  have hterm (t : Fin T) :
      (uniformDist (Fin T) t : EReal) *
        hellingerHalfGen ((if t = t₀ then (1 : ℝ) else 0) / uniformDist (Fin T) t) =
      ((if t = t₀ then (T : ℝ)⁻¹ * ((Real.sqrt T - 1) ^ 2 / 2)
        else (T : ℝ)⁻¹ / 2 : ℝ) : EReal) := by
    have hu : uniformDist (Fin T) t = (T : ℝ)⁻¹ := by simp [uniformDist_apply]
    rw [hu]
    by_cases ht : t = t₀
    · rw [ite_eq_left ht, ite_eq_left ht, hellingerHalfGen_apply]
      have hdiv : (1 : ℝ) / (T : ℝ)⁻¹ = (T : ℝ) := by field_simp [hT_ne]
      rw [hdiv, ite_eq_right (not_lt.mpr hT_pos.le), ← EReal.coe_mul]
    · rw [ite_eq_right ht, ite_eq_right ht, zero_div, hellingerHalfGen_apply,
        ite_eq_right (lt_irrefl _), ← EReal.coe_mul]
      congr 1; norm_num; ring
  simp_rw [hterm]
  rw [coe_finset_sum_ereal, EReal.coe_eq_coe_iff]
  have hsplit (t : Fin T) :
      (if t = t₀ then (T : ℝ)⁻¹ * ((Real.sqrt T - 1) ^ 2 / 2) else (T : ℝ)⁻¹ / 2) =
        (T : ℝ)⁻¹ / 2 + if t = t₀ then 1 / 2 - (T : ℝ)⁻¹ * Real.sqrt T else 0 := by
    by_cases ht : t = t₀
    · simp only [ht, ↓reduceIte]
      have hsq := Real.sq_sqrt hT_pos.le
      calc (T : ℝ)⁻¹ * ((Real.sqrt T - 1) ^ 2 / 2)
          = (T : ℝ)⁻¹ * (Real.sqrt T ^ 2) / 2 + (T : ℝ)⁻¹ / 2 - (T : ℝ)⁻¹ * Real.sqrt T := by ring
        _ = (T : ℝ)⁻¹ / 2 + (1 / 2 - (T : ℝ)⁻¹ * Real.sqrt T) := by
              rw [hsq, inv_mul_cancel₀ hT_ne]; ring
    · simp [ht]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_div_assoc, mul_inv_cancel₀ hT_ne, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ t₀), Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hT_sq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
  field_simp [hT_ne, (Real.sqrt_pos.mpr hT_pos).ne']
  nlinarith [hT_sq]

end Papers.arxiv_2302_00452
