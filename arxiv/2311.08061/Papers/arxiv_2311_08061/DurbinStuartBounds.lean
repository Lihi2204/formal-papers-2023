module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import Papers.arxiv_2311_08061.RankCorrelationBounds

import PaperLib.Statistics.Dependence.Copula.Basic

/-!
# Durbin--Stuart Universal Inequalities Between Spearman's Rho and Kendall's Tau

This module formalizes Durbin and Stuart's universal inequalities (`\label{eq5.4}`,
Durbin & Stuart 1951; cited in Section 5, line 1046 of Saha and Kayal, `arXiv:2311.08061v1`),
proving `(1 + τ)^2 / 2 ≤ 1 + ρ` and `(1 - τ)^2 / 2 ≤ 1 - ρ` for every bivariate probability
measure `π` with atom-free marginals (`durbinStuart_ineq`) and for every copula `C`
(`Copula.durbinStuart_ineq`).

## Main declarations

* `Papers.«arxiv-2311.08061».durbinStuart_ineq`,
  `Papers.«arxiv-2311.08061».Copula.durbinStuart_ineq`: Durbin--Stuart's universal inequalities
  `(1 ± τ)^2 / 2 ≤ 1 ± ρ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

private lemma sq_integral_le_integral_sq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    {f : ℝ × ℝ → ℝ} (hf : Integrable (fun z ↦ (f z) ^ 2) π) (hf1 : Integrable f π) :
    (∫ z, f z ∂π) ^ 2 ≤ ∫ z, (f z) ^ 2 ∂π := by
  let m : ℝ := ∫ z, f z ∂π
  have h1 : Integrable (fun z ↦ (2 * m) * f z) π := hf1.const_mul (2 * m)
  have h2 : Integrable (fun _ : ℝ × ℝ ↦ m ^ 2) π := integrable_const (m ^ 2)
  have hnonneg : 0 ≤ ∫ z, (f z - m) ^ 2 ∂π := integral_nonneg fun z ↦ sq_nonneg (f z - m)
  have hexp : (fun z : ℝ × ℝ ↦ (f z - m) ^ 2) =
      fun z : ℝ × ℝ ↦ ((f z) ^ 2 - (2 * m) * f z) + m ^ 2 := by ext z; ring
  have hadd : (∫ z : ℝ × ℝ, (((f z) ^ 2 - (2 * m) * f z) + m ^ 2) ∂π) =
      (∫ z : ℝ × ℝ, ((f z) ^ 2 - (2 * m) * f z) ∂π) + ∫ _ : ℝ × ℝ, m ^ 2 ∂π :=
    integral_add (hf.sub h1) h2
  have hsub : (∫ z : ℝ × ℝ, ((f z) ^ 2 - (2 * m) * f z) ∂π) =
      (∫ z : ℝ × ℝ, (f z) ^ 2 ∂π) - ∫ z : ℝ × ℝ, (2 * m) * f z ∂π :=
    integral_sub hf h1
  rw [hexp, hadd, hsub, integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ z, (f z) ^ 2 ∂π) - (2 * m) * m + m ^ 2 at hnonneg
  dsimp only [m] at hnonneg
  linarith

private lemma two_path_le_three_span {u₁ u₂ u₃ v₁ v₂ v₃ : ℝ}
    (h12 : u₁ < u₂) (h23 : u₂ < u₃) :
    (if (u₁ - u₂) * (v₁ - v₂) < 0 then (1 : ℝ) else 0) *
        (if (u₁ - u₃) * (v₁ - v₃) < 0 then 1 else 0) +
      (if (u₂ - u₁) * (v₂ - v₁) < 0 then 1 else 0) *
        (if (u₂ - u₃) * (v₂ - v₃) < 0 then 1 else 0) +
      (if (u₃ - u₁) * (v₃ - v₁) < 0 then 1 else 0) *
        (if (u₃ - u₂) * (v₃ - v₂) < 0 then 1 else 0) ≤
      3 * (if v₃ < v₁ then 1 else 0) := by
  have h13 : u₁ < u₃ := h12.trans h23
  have hd12 : (u₁ - u₂) * (v₁ - v₂) < 0 ↔ v₂ < v₁ :=
    ⟨fun h ↦ sub_pos.mp (pos_of_mul_neg_right h (sub_neg.mpr h12).le),
     fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h12) (sub_pos.mpr h)⟩
  have hd21 : (u₂ - u₁) * (v₂ - v₁) < 0 ↔ v₂ < v₁ :=
    ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h (sub_pos.mpr h12).le),
     fun h ↦ mul_neg_of_pos_of_neg (sub_pos.mpr h12) (sub_neg.mpr h)⟩
  have hd23 : (u₂ - u₃) * (v₂ - v₃) < 0 ↔ v₃ < v₂ :=
    ⟨fun h ↦ sub_pos.mp (pos_of_mul_neg_right h (sub_neg.mpr h23).le),
     fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h23) (sub_pos.mpr h)⟩
  have hd32 : (u₃ - u₂) * (v₃ - v₂) < 0 ↔ v₃ < v₂ :=
    ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h (sub_pos.mpr h23).le),
     fun h ↦ mul_neg_of_pos_of_neg (sub_pos.mpr h23) (sub_neg.mpr h)⟩
  have hd13 : (u₁ - u₃) * (v₁ - v₃) < 0 ↔ v₃ < v₁ :=
    ⟨fun h ↦ sub_pos.mp (pos_of_mul_neg_right h (sub_neg.mpr h13).le),
     fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h13) (sub_pos.mpr h)⟩
  have hd31 : (u₃ - u₁) * (v₃ - v₁) < 0 ↔ v₃ < v₁ :=
    ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h (sub_pos.mpr h13).le),
     fun h ↦ mul_neg_of_pos_of_neg (sub_pos.mpr h13) (sub_neg.mpr h)⟩
  simp only [hd12, hd21, hd23, hd32, hd13, hd31]
  by_cases ha : v₂ < v₁ <;> by_cases hb : v₃ < v₂ <;> by_cases hc : v₃ < v₁
  · simp [ha, hb, hc]; norm_num
  · exact absurd (hb.trans ha) hc
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]

private lemma durbinStuart_pointwise {z₁ z₂ z₃ : ℝ × ℝ}
    (hne12 : z₁.1 ≠ z₂.1) (hne13 : z₁.1 ≠ z₃.1) (hne23 : z₂.1 ≠ z₃.1) :
    let d : ℝ × ℝ → ℝ × ℝ → ℝ := fun a b ↦ if (a.1 - b.1) * (a.2 - b.2) < 0 then 1 else 0
    let L : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
      fun a b c ↦ if a.1 < b.1 ∧ b.1 < c.1 ∧ c.2 < a.2 then 1 else 0
    d z₁ z₂ * d z₁ z₃ + d z₂ z₁ * d z₂ z₃ + d z₃ z₁ * d z₃ z₂ ≤
      3 * (L z₁ z₂ z₃ + L z₁ z₃ z₂ + L z₂ z₁ z₃ + L z₂ z₃ z₁ + L z₃ z₁ z₂ + L z₃ z₂ z₁) := by
  intro d L
  have hsymm : ∀ a b, d a b = d b a := fun a b ↦ by
    dsimp only [d]
    have hmul : (a.1 - b.1) * (a.2 - b.2) = (b.1 - a.1) * (b.2 - a.2) := by ring
    rw [hmul]
  have hord : ∀ {a b c : ℝ × ℝ}, a.1 < b.1 → b.1 < c.1 →
      d a b * d a c + d b a * d b c + d c a * d c b ≤
        3 * (L a b c + L a c b + L b a c + L b c a + L c a b + L c b a) := by
    intro a b c hab hbc
    have hac : a.1 < c.1 := hab.trans hbc
    have hL1 : L a b c = if c.2 < a.2 then 1 else 0 := by
      dsimp only [L]; simp [hab, hbc]
    have hL2 : L a c b = 0 := by dsimp only [L]; simp [hbc.not_gt]
    have hL3 : L b a c = 0 := by dsimp only [L]; simp [hab.not_gt]
    have hL4 : L b c a = 0 := by dsimp only [L]; simp [hac.not_gt]
    have hL5 : L c a b = 0 := by dsimp only [L]; simp [hac.not_gt]
    have hL6 : L c b a = 0 := by dsimp only [L]; simp [hbc.not_gt]
    rw [hL1, hL2, hL3, hL4, hL5, hL6, add_zero, add_zero, add_zero, add_zero, add_zero]
    exact two_path_le_three_span hab hbc
  rcases lt_or_gt_of_ne hne12 with h12 | h21
  · rcases lt_or_gt_of_ne hne23 with h23 | h32
    · exact hord h12 h23
    · rcases lt_or_gt_of_ne hne13 with h13 | h31
      · have h := hord h13 h32
        linarith [hsymm z₂ z₃, hsymm z₃ z₂]
      · have h := hord h31 h12
        linarith [hsymm z₁ z₃, hsymm z₂ z₃]
  · rcases lt_or_gt_of_ne hne13 with h13 | h31
    · have h := hord h21 h13
      linarith [hsymm z₁ z₂]
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · have h := hord h23 h31
        linarith [hsymm z₁ z₂, hsymm z₁ z₃]
      · have h := hord h32 h21
        linarith [hsymm z₁ z₂, hsymm z₁ z₃, hsymm z₂ z₃]

private lemma durbinStuart_lower_copula (C : Copula) :
    (1 - kendallTau C.measure) ^ 2 / 2 ≤ 1 - C.spearmanRho := by
  let μ : Measure (ℝ × ℝ) := C.measure
  have hcdf_fst : ∀ z : ℝ × ℝ, z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
      cdf μ.fst z.1 = z.1 := fun z hz ↦ by
    rw [C.fst_measure, cdf_unitUniformMeasure, min_eq_left hz.1.2, max_eq_right hz.1.1]
  have hcdf_snd : ∀ z : ℝ × ℝ, z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
      cdf μ.snd z.2 = z.2 := fun z hz ↦ by
    rw [C.snd_measure, cdf_unitUniformMeasure, min_eq_left hz.2.2, max_eq_right hz.2.1]
  -- 1. Discordance indicator D and degree h(z) = ∫ D(z, w) dμ(w)
  let D : ℝ × ℝ → ℝ × ℝ → ℝ := fun a b ↦ if (a.1 - b.1) * (a.2 - b.2) < 0 then 1 else 0
  have hD_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ D p.1 p.2) :=
    Measurable.ite
      (measurableSet_lt
        (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).mul
          ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
        measurable_const)
      measurable_const measurable_const
  have hD_bdd : ∀ a b, ‖D a b‖ ≤ 1 := fun a b ↦ by
    dsimp only [D]; split_ifs <;> norm_num
  have hD_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ D p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hD_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ hD_bdd p.1 p.2)
  have hD_eval : (∫ p, D p.1 p.2 ∂(μ.prod μ)) = (1 - kendallTau μ) / 2 := by
    have hdiag1 : (μ.prod μ) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} = 0 := by
      have hs1 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)
      rw [Measure.prod_apply hs1]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z₁ ↦ ?_)
      have hpre : Prod.mk z₁ ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} =
          Prod.fst ⁻¹' {z₁.1} := by ext z₂; simp [eq_comm]
      dsimp only [Pi.zero_apply]
      rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton z₁.1)]
      exact measure_singleton (μ := μ.fst) z₁.1
    have hdiag2 : (μ.prod μ) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} = 0 := by
      have hs2 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} :=
        measurableSet_eq_fun (measurable_snd.comp measurable_fst)
          (measurable_snd.comp measurable_snd)
      rw [Measure.prod_apply hs2]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z₁ ↦ ?_)
      have hpre : Prod.mk z₁ ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} =
          Prod.snd ⁻¹' {z₁.2} := by ext z₂; simp [eq_comm]
      dsimp only [Pi.zero_apply]
      rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton z₁.2)]
      exact measure_singleton (μ := μ.snd) z₁.2
    have hae : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ D p.1 p.2) =ᵐ[μ.prod μ]
        fun p ↦ (1 - concordanceKernel p.1 p.2) / 2 := by
      have hne1 : ∀ᵐ p ∂(μ.prod μ), p.1.1 ≠ p.2.1 :=
        compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hdiag1)
      have hne2 : ∀ᵐ p ∂(μ.prod μ), p.1.2 ≠ p.2.2 :=
        compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hdiag2)
      filter_upwards [hne1, hne2] with p hp1 hp2
      rw [concordanceKernel_def]
      have hprod_ne : (p.1.1 - p.2.1) * (p.1.2 - p.2.2) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hp1) (sub_ne_zero.mpr hp2)
      dsimp only [D]
      rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
      · rw [ite_eq_left hlt, Real.sign_of_neg hlt]; norm_num
      · rw [ite_eq_right (not_lt.mpr hgt.le), Real.sign_of_pos hgt]; norm_num
    rw [integral_congr_ae hae, integral_div,
      integral_sub (integrable_const 1) (integrable_concordanceKernel μ),
      integral_const, probReal_univ, one_smul, ← kendallTau_eq_integral μ]
  let h : ℝ × ℝ → ℝ := fun z ↦ ∫ w, D z w ∂μ
  have hh_meas : StronglyMeasurable h :=
    hD_meas.stronglyMeasurable.integral_prod_right'
  have hh_bdd : ∀ z, ‖h z‖ ≤ 1 := fun z ↦ by
    dsimp only [h]
    calc ‖∫ w, D z w ∂μ‖ ≤ ∫ w, ‖D z w‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ :=
        integral_mono
          ((Integrable.of_bound
            (hD_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun w ↦ hD_bdd z w)).norm)
          (integrable_const 1) fun w ↦ hD_bdd z w
      _ = 1 := by simp
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hh_bdd)
  have hh2_int : Integrable (fun z ↦ (h z) ^ 2) μ :=
    Integrable.of_bound (hh_meas.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb := hh_bdd z; rw [Real.norm_eq_abs] at hb
        nlinarith [abs_nonneg (h z), sq_abs (h z)])
  have hh_mean : (∫ z, h z ∂μ) = (1 - kendallTau μ) / 2 := by
    dsimp only [h]
    rw [← integral_prod _ hD_int, hD_eval]
  -- 2. Coordinate-swap Fubini helpers on P₃ = μ × (μ × μ)
  let P₃ : Measure ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) := μ.prod (μ.prod μ)
  have hswap12_int : ∀ {G : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ},
      Measurable G → (∀ t, ‖G t‖ ≤ 1) →
      (∫ t, G (t.2.1, (t.1, t.2.2)) ∂P₃) = ∫ t, G t ∂P₃ := fun {G} hGm hGb ↦ by
    have hm1 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ G (t.2.1, (t.1, t.2.2))) :=
      hGm.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have hi1 : Integrable (fun t ↦ G (t.2.1, (t.1, t.2.2))) P₃ :=
      Integrable.of_bound hm1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ hGb _)
    have hi2 : Integrable G P₃ :=
      Integrable.of_bound hGm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hGb)
    dsimp only [P₃]
    rw [MeasureTheory.integral_prod _ hi1, MeasureTheory.integral_prod _ hi2]
    have hinner1 : ∀ x : ℝ × ℝ,
        (∫ p : (ℝ × ℝ) × (ℝ × ℝ), G (p.1, (x, p.2)) ∂(μ.prod μ)) =
          ∫ y, ∫ z, G (y, (x, z)) ∂μ ∂μ := fun x ↦
      MeasureTheory.integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ G (p.1, (x, p.2)))
        (Integrable.of_bound
          (hGm.comp
            (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun p ↦ hGb _))
    have hinner2 : ∀ y : ℝ × ℝ,
        (∫ p : (ℝ × ℝ) × (ℝ × ℝ), G (y, (p.1, p.2)) ∂(μ.prod μ)) =
          ∫ x, ∫ z, G (y, (x, z)) ∂μ ∂μ := fun y ↦
      MeasureTheory.integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ G (y, (p.1, p.2)))
        (Integrable.of_bound
          (hGm.comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun p ↦ hGb _))
    simp_rw [hinner1, hinner2]
    have hm_uncurry :
        Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ G (q.1.2, (q.1.1, q.2))) :=
      hGm.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hint_uncurry : Integrable
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ z, G (p.2, (p.1, z)) ∂μ) (μ.prod μ) := by
      refine Integrable.of_bound
        hm_uncurry.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun p ↦ ?_)
      calc ‖∫ z, G (p.2, (p.1, z)) ∂μ‖ ≤ ∫ z, ‖G (p.2, (p.1, z))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ :=
            integral_mono
              ((Integrable.of_bound
                (hGm.comp
                  (measurable_const.prodMk
                    (measurable_const.prodMk measurable_id))).aestronglyMeasurable
                1 (Filter.Eventually.of_forall fun z ↦ hGb _)).norm)
              (integrable_const 1) fun z ↦ hGb _
        _ = 1 := by simp
    exact MeasureTheory.integral_integral_swap hint_uncurry
  have hswap23_int : ∀ {G : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ},
      Measurable G → (∀ t, ‖G t‖ ≤ 1) →
      (∫ t, G (t.1, (t.2.2, t.2.1)) ∂P₃) = ∫ t, G t ∂P₃ := fun {G} hGm hGb ↦ by
    have hm1 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ G (t.1, (t.2.2, t.2.1))) :=
      hGm.comp (measurable_fst.prodMk
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
    have hi1 : Integrable (fun t ↦ G (t.1, (t.2.2, t.2.1))) P₃ :=
      Integrable.of_bound hm1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ hGb _)
    have hi2 : Integrable G P₃ :=
      Integrable.of_bound hGm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hGb)
    dsimp only [P₃]
    rw [MeasureTheory.integral_prod _ hi1, MeasureTheory.integral_prod _ hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    exact (integral_congr_ae (μ := μ.prod μ)
        (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ G (x, p.2, p.1))
        (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ G (x, MeasurableEquiv.prodComm p))
        (Filter.Eventually.of_forall fun _ ↦ rfl)).trans
      ((MeasurableEquiv.prodComm.measurableEmbedding.integral_map (μ := μ.prod μ)
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ G (x, p))).symm.trans
        (congrArg (integral (f := fun y : (ℝ × ℝ) × (ℝ × ℝ) ↦ G (x, y)))
          (Measure.measurePreserving_swap (μ := μ) (ν := μ)).map_eq))
  -- 3. Span kernel L on P₃ and its expectation (1 - ρ) / 12
  let L : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
    fun a b c ↦ if a.1 < b.1 ∧ b.1 < c.1 ∧ c.2 < a.2 then 1 else 0
  have hL_meas : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      L t.1 t.2.1 t.2.2) := by
    have m1 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ t.1.1) :=
      measurable_fst.comp measurable_fst
    have m2 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ t.2.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    have m3 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ t.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have n1 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ t.1.2) :=
      measurable_snd.comp measurable_fst
    have n3 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ t.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact Measurable.ite
      ((measurableSet_lt m1 m2).inter ((measurableSet_lt m2 m3).inter (measurableSet_lt n3 n1)))
      measurable_const measurable_const
  have hL_bdd : ∀ t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)), ‖L t.1 t.2.1 t.2.2‖ ≤ 1 := fun t ↦ by
    dsimp only [L]; split_ifs <;> norm_num
  have hL_eval : (∫ t, L t.1 t.2.1 t.2.2 ∂P₃) = (1 - C.spearmanRho) / 12 := by
    rw [← hswap12_int hL_meas hL_bdd]
    have hL_mid_meas : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.1 t.1 t.2.2) :=
      hL_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have hL_mid_int : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.1 t.1 t.2.2) P₃ :=
      Integrable.of_bound hL_mid_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t ↦ by simpa using hL_bdd (t.2.1, (t.1, t.2.2)))
    dsimp only [P₃]
    rw [MeasureTheory.integral_prod_symm _ hL_mid_int]
    have hinner : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
        p.1 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
        p.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
        (∫ b, L p.1 b p.2 ∂μ) = if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then p.2.1 - p.1.1 else 0 := by
      intro p hp1 hp2
      by_cases hcond : p.1.1 < p.2.1 ∧ p.2.2 < p.1.2
      · rw [ite_eq_left hcond]
        have hind : (fun b : ℝ × ℝ ↦ L p.1 b p.2) =
            (Prod.fst ⁻¹' Set.Ioo p.1.1 p.2.1).indicator 1 := by
          ext b; dsimp only [L]
          by_cases hb : p.1.1 < b.1 ∧ b.1 < p.2.1
          · have h3 : p.1.1 < b.1 ∧ b.1 < p.2.1 ∧ p.2.2 < p.1.2 := ⟨hb.1, hb.2, hcond.2⟩
            rw [ite_eq_left h3, Set.indicator_of_mem hb, Pi.one_apply]
          · have h3 : ¬(p.1.1 < b.1 ∧ b.1 < p.2.1 ∧ p.2.2 < p.1.2) :=
              fun ⟨h1, h2, _⟩ ↦ hb ⟨h1, h2⟩
            rw [ite_eq_right h3, Set.indicator_of_notMem hb]
        have hsub_icc : Set.Ioo p.1.1 p.2.1 ⊆ Set.Icc (0 : ℝ) 1 :=
          Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hp1.1.1 hp2.1.2)
        rw [hind, integral_indicator_one (measurableSet_Ioo.preimage measurable_fst),
          ← map_measureReal_apply measurable_fst measurableSet_Ioo]
        change μ.fst.real (Set.Ioo p.1.1 p.2.1) = p.2.1 - p.1.1
        rw [C.fst_measure, unitUniformMeasure_def, measureReal_def,
          Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr hsub_icc, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hcond.1.le)]
      · rw [ite_eq_right hcond]
        have hzero : (fun b : ℝ × ℝ ↦ L p.1 b p.2) = 0 := by
          ext b; dsimp only [L, Pi.zero_apply]
          exact ite_eq_right fun ⟨h1, h2, h3⟩ ↦ hcond ⟨h1.trans h2, h3⟩
        rw [hzero]
        exact integral_zero (ℝ × ℝ) ℝ
    have hae_sq : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod μ),
        p.1 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
        p.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      have hS_meas : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        measurableSet_Icc.prod measurableSet_Icc
      have h1 : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod μ),
          p.1 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        have hpre : {p : (ℝ × ℝ) × (ℝ × ℝ) | ¬p.1 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1} =
            Prod.fst ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := rfl
        rw [hpre, ← Measure.map_apply measurable_fst hS_meas.compl]
        change (μ.prod μ).fst (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0
        rw [Measure.fst_prod]
        dsimp only [μ]
        exact ae_iff.mp C.ae_mem_Icc_measure
      have h2 : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod μ),
          p.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        have hpre : {p : (ℝ × ℝ) × (ℝ × ℝ) | ¬p.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1} =
            Prod.snd ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := rfl
        rw [hpre, ← Measure.map_apply measurable_snd hS_meas.compl]
        change (μ.prod μ).snd (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0
        rw [Measure.snd_prod]
        dsimp only [μ]
        exact ae_iff.mp C.ae_mem_Icc_measure
      exact h1.and h2
    have hcongr1 : (∫ p, (∫ b, L p.1 b p.2 ∂μ) ∂(μ.prod μ)) =
        ∫ p, (if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then p.2.1 - p.1.1 else 0) ∂(μ.prod μ) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_sq] with p ⟨hp1, hp2⟩
      exact hinner p hp1 hp2
    rw [hcongr1]
    let E_inv : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 < p.2.1 ∧ p.2.2 < p.1.2}
    have hE_meas : MeasurableSet E_inv :=
      (measurableSet_lt (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd)
          (measurable_snd.comp measurable_fst))
    have hc1_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ E_inv.indicator (fun q ↦ q.2.1) p)
        (μ.prod μ) := by
      refine (Integrable.of_bound
        (measurable_fst.comp measurable_snd).aestronglyMeasurable 1 ?_).indicator hE_meas
      filter_upwards [hae_sq] with p ⟨_, hp2⟩
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg hp2.1.1]
      exact hp2.1.2
    have ha1_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ E_inv.indicator (fun q ↦ q.1.1) p)
        (μ.prod μ) := by
      refine (Integrable.of_bound
        (measurable_fst.comp measurable_fst).aestronglyMeasurable 1 ?_).indicator hE_meas
      filter_upwards [hae_sq] with p ⟨hp1, _⟩
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg hp1.1.1]
      exact hp1.1.2
    have hsplit_K : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then p.2.1 - p.1.1 else 0) =
        fun p ↦ E_inv.indicator (fun q ↦ q.2.1) p - E_inv.indicator (fun q ↦ q.1.1) p := by
      ext p; dsimp only [E_inv]
      by_cases hp : p.1.1 < p.2.1 ∧ p.2.2 < p.1.2
      · rw [ite_eq_left hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      · rw [ite_eq_right hp, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, sub_zero]
    rw [hsplit_K, integral_sub hc1_int ha1_int,
      MeasureTheory.integral_prod_symm _ hc1_int,
      MeasureTheory.integral_prod _ ha1_int]
    have hslice_L : ∀ z : ℝ × ℝ,
        (∫ a, E_inv.indicator (fun q ↦ q.2.1) (a, z) ∂μ) =
          z.1 * μ.real {a : ℝ × ℝ | a.1 < z.1 ∧ z.2 < a.2} := fun z ↦ by
      have hfn : (fun a : ℝ × ℝ ↦ E_inv.indicator (fun q ↦ q.2.1) (a, z)) =
          fun a ↦ z.1 * (({w : ℝ × ℝ | w.1 < z.1} ∩ {w : ℝ × ℝ | z.2 < w.2}).indicator 1 a) := by
        ext a; dsimp only [E_inv, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases ha : a.1 < z.1 ∧ z.2 < a.2
        · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, mul_zero]
      rw [hfn, integral_const_mul,
        integral_indicator_one ((measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd))]
      rfl
    have hslice_R : ∀ z : ℝ × ℝ,
        (∫ c, E_inv.indicator (fun q ↦ q.1.1) (z, c) ∂μ) =
          z.1 * μ.real {c : ℝ × ℝ | z.1 < c.1 ∧ c.2 < z.2} := fun z ↦ by
      have hfn : (fun c : ℝ × ℝ ↦ E_inv.indicator (fun q ↦ q.1.1) (z, c)) =
          fun c ↦ z.1 * (({w : ℝ × ℝ | z.1 < w.1} ∩ {w : ℝ × ℝ | w.2 < z.2}).indicator 1 c) := by
        ext c; dsimp only [E_inv, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hc : z.1 < c.1 ∧ c.2 < z.2
        · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc, mul_zero]
      rw [hfn, integral_const_mul,
        integral_indicator_one ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_snd measurable_const))]
      rfl
    simp_rw [hslice_L, hslice_R]
    have hdiff_LR : ∀ z : ℝ × ℝ, z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
        μ.real {w : ℝ × ℝ | w.1 < z.1 ∧ z.2 < w.2} -
          μ.real {w : ℝ × ℝ | z.1 < w.1 ∧ w.2 < z.2} = z.1 - z.2 := fun z hz ↦ by
      have hmr_eq : ∀ {A B : Set (ℝ × ℝ)}, A ⊆ B → μ (B \ A) = 0 → μ.real A = μ.real B :=
        fun hAB hnull ↦
          measureReal_eq_measureReal_of_null_sdiff hAB
            (by rw [measureReal_eq_zero_iff]; exact hnull)
      have hnull1 : μ {w : ℝ × ℝ | w.1 = z.1} = 0 := by
        have hpre : {w : ℝ × ℝ | w.1 = z.1} = Prod.fst ⁻¹' {z.1} := rfl
        rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton z.1)]
        exact measure_singleton (μ := μ.fst) z.1
      have hnull2 : μ {w : ℝ × ℝ | w.2 = z.2} = 0 := by
        have hpre : {w : ℝ × ℝ | w.2 = z.2} = Prod.snd ⁻¹' {z.2} := rfl
        rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton z.2)]
        exact measure_singleton (μ := μ.snd) z.2
      let LL : Set (ℝ × ℝ) := {w | w.1 ≤ z.1 ∧ w.2 ≤ z.2}
      let SL : Set (ℝ × ℝ) := {w | w.1 < z.1 ∧ z.2 < w.2}
      let SR : Set (ℝ × ℝ) := {w | z.1 < w.1 ∧ w.2 < z.2}
      have hSL_meas : MeasurableSet SL :=
        (measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd)
      have hSR_meas : MeasurableSet SR :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_snd measurable_const)
      have h1 : μ.real LL + μ.real SL = z.1 := by
        rw [← measureReal_union (μ := μ) (s₁ := LL) (s₂ := SL)
          (disjoint_left.mpr fun w hw1 hw2 ↦ hw2.2.not_ge hw1.2) hSL_meas]
        have hsub : LL ∪ SL ⊆ {w : ℝ × ℝ | w.1 ≤ z.1} := by
          rintro w (hw | hw) <;> [exact hw.1; exact hw.1.le]
        have hsdiff : ({w : ℝ × ℝ | w.1 ≤ z.1} \ (LL ∪ SL)) ⊆ {w : ℝ × ℝ | w.1 = z.1} := by
          intro w ⟨hw1, hnot⟩
          rcases le_or_gt w.2 z.2 with hw2 | hw2
          · exact False.elim (hnot (Or.inl ⟨hw1, hw2⟩))
          · exact le_antisymm hw1 (not_lt.mp fun hlt ↦ hnot (Or.inr ⟨hlt, hw2⟩))
        rw [hmr_eq hsub (measure_mono_null hsdiff hnull1)]
        have hfst_eq : μ.real {w : ℝ × ℝ | w.1 ≤ z.1} = cdf μ.fst z.1 := by
          rw [cdf_eq_real]
          change μ.real (Prod.fst ⁻¹' Set.Iic z.1) = _
          rw [← map_measureReal_apply measurable_fst measurableSet_Iic]
          rfl
        rw [hfst_eq, hcdf_fst z hz]
      have h2 : μ.real LL + μ.real SR = z.2 := by
        rw [← measureReal_union (μ := μ) (s₁ := LL) (s₂ := SR)
          (disjoint_left.mpr fun w hw1 hw2 ↦ hw2.1.not_ge hw1.1) hSR_meas]
        have hsub : LL ∪ SR ⊆ {w : ℝ × ℝ | w.2 ≤ z.2} := by
          rintro w (hw | hw) <;> [exact hw.2; exact hw.2.le]
        have hsdiff : ({w : ℝ × ℝ | w.2 ≤ z.2} \ (LL ∪ SR)) ⊆ {w : ℝ × ℝ | w.2 = z.2} := by
          intro w ⟨hw2, hnot⟩
          rcases le_or_gt w.1 z.1 with hw1 | hw1
          · exact False.elim (hnot (Or.inl ⟨hw1, hw2⟩))
          · exact le_antisymm hw2 (not_lt.mp fun hlt ↦ hnot (Or.inr ⟨hw1, hlt⟩))
        rw [hmr_eq hsub (measure_mono_null hsdiff hnull2)]
        have hsnd_eq : μ.real {w : ℝ × ℝ | w.2 ≤ z.2} = cdf μ.snd z.2 := by
          rw [cdf_eq_real]
          change μ.real (Prod.snd ⁻¹' Set.Iic z.2) = _
          rw [← map_measureReal_apply measurable_snd measurableSet_Iic]
          rfl
        rw [hsnd_eq, hcdf_snd z hz]
      dsimp only [SL, SR] at h1 h2
      linarith
    have hint_diff :
        (∫ z, z.1 * μ.real {w : ℝ × ℝ | w.1 < z.1 ∧ z.2 < w.2} ∂μ) -
          (∫ z, z.1 * μ.real {w : ℝ × ℝ | z.1 < w.1 ∧ w.2 < z.2} ∂μ) =
        ∫ z, z.1 * (z.1 - z.2) ∂μ := by
      have hi1 :
          Integrable (fun z : ℝ × ℝ ↦ z.1 * μ.real {w : ℝ × ℝ | w.1 < z.1 ∧ z.2 < w.2}) μ := by
        have hswap : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
            E_inv.indicator (fun q ↦ q.2.1) (p.2, p.1)) (μ.prod μ) :=
          (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_emb
            MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hc1_int
        simpa only [hslice_L] using hswap.integral_prod_left
      have hi2 :
          Integrable (fun z : ℝ × ℝ ↦ z.1 * μ.real {w : ℝ × ℝ | z.1 < w.1 ∧ w.2 < z.2}) μ := by
        simpa only [hslice_R] using ha1_int.integral_prod_left
      rw [← integral_sub hi1 hi2]
      change (∫ z : ℝ × ℝ,
          (z.1 * μ.real {w : ℝ × ℝ | w.1 < z.1 ∧ z.2 < w.2} -
            z.1 * μ.real {w : ℝ × ℝ | z.1 < w.1 ∧ w.2 < z.2}) ∂μ) = _
      refine integral_congr_ae ?_
      filter_upwards [C.ae_mem_Icc_measure] with z hz
      rw [← mul_sub, hdiff_LR z hz]
    rw [hint_diff]
    have hdiff_sq := integral_diff_cdf_sq μ
    rw [C.sklarCopula_measure] at hdiff_sq
    have hcdf_sq : (∫ z, (cdf μ.snd z.2 - cdf μ.fst z.1) ^ 2 ∂μ) =
        ∫ z, (z.2 - z.1) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [C.ae_mem_Icc_measure] with z hz
      rw [hcdf_fst z hz, hcdf_snd z hz]
    rw [hcdf_sq] at hdiff_sq
    have hz1_sq : (∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ) = 1 / 3 := by
      have hc1 : (∫ z : ℝ × ℝ, (cdf μ.fst z.1) ^ 2 ∂μ) = 1 / 3 := by
        rw [integral_poly_cdf_fst μ (fun t : ℝ ↦ t ^ 2) (by fun_prop), integral_pow]; norm_num
      have heq1 : (∫ z : ℝ × ℝ, (cdf μ.fst z.1) ^ 2 ∂μ) = ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [C.ae_mem_Icc_measure] with z hz
        rw [hcdf_fst z hz]
      linarith
    have hz2_sq : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ) = 1 / 3 := by
      have hc2 : (∫ z : ℝ × ℝ, (cdf μ.snd z.2) ^ 2 ∂μ) = 1 / 3 := by
        rw [integral_poly_cdf_snd μ (fun t : ℝ ↦ t ^ 2) (by fun_prop), integral_pow]; norm_num
      have heq2 : (∫ z : ℝ × ℝ, (cdf μ.snd z.2) ^ 2 ∂μ) = ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [C.ae_mem_Icc_measure] with z hz
        rw [hcdf_snd z hz]
      linarith
    have hint_z12 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ := by
      refine Integrable.of_bound (measurable_fst.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [C.ae_mem_Icc_measure] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hz.1.1, hz.1.2]
    have hint_z22 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ := by
      refine Integrable.of_bound (measurable_snd.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [C.ae_mem_Icc_measure] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hz.2.1, hz.2.2]
    have hint_prod : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ := by
      refine Integrable.of_bound (measurable_fst.mul measurable_snd).aestronglyMeasurable 1 ?_
      filter_upwards [C.ae_mem_Icc_measure] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1.1 hz.2.1)]
      nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    have hexp1 : (∫ z : ℝ × ℝ, z.1 * (z.1 - z.2) ∂μ) =
        (∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ) - ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ := by
      have hf : (fun z : ℝ × ℝ ↦ z.1 * (z.1 - z.2)) = fun z ↦ z.1 ^ 2 - z.1 * z.2 := by
        ext z; ring
      rw [hf]
      exact integral_sub hint_z12 hint_prod
    have hexp2 : (∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 ∂μ) =
        ((∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ) + ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ) -
          2 * ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ := by
      have hf : (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2) =
          fun z ↦ (z.2 ^ 2 + z.1 ^ 2) - 2 * (z.1 * z.2) := by ext z; ring
      rw [hf]
      have hsub := integral_sub (hint_z22.add hint_z12) (hint_prod.const_mul 2)
      have hadd := integral_add hint_z22 hint_z12
      change (∫ z : ℝ × ℝ, ((z.2 ^ 2 + z.1 ^ 2) - 2 * (z.1 * z.2)) ∂μ) = _
      change (∫ z : ℝ × ℝ, ((z.2 ^ 2 + z.1 ^ 2) - 2 * (z.1 * z.2)) ∂μ) =
        (∫ z : ℝ × ℝ, (z.2 ^ 2 + z.1 ^ 2) ∂μ) - ∫ z : ℝ × ℝ, 2 * (z.1 * z.2) ∂μ at hsub
      change (∫ z : ℝ × ℝ, (z.2 ^ 2 + z.1 ^ 2) ∂μ) =
        (∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ) + ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ at hadd
      rw [hsub, hadd, integral_const_mul]
    linarith
  -- 4. Integrate the 3-point inequality over P₃ = μ.prod (μ.prod μ)
  let Psi : ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ :=
    fun t ↦ D t.1 t.2.1 * D t.1 t.2.2 + D t.2.1 t.1 * D t.2.1 t.2.2 +
      D t.2.2 t.1 * D t.2.2 t.2.1
  let Phi : ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ :=
    fun t ↦ L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1 + L t.2.1 t.1 t.2.2 +
      L t.2.1 t.2.2 t.1 + L t.2.2 t.1 t.2.1 + L t.2.2 t.2.1 t.1
  have hPsi1_meas : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      D t.1 t.2.1 * D t.1 t.2.2) :=
    (hD_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hD_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hPsi1_bdd : ∀ t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)),
      ‖D t.1 t.2.1 * D t.1 t.2.2‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have b1 := hD_bdd t.1 t.2.1; have b2 := hD_bdd t.1 t.2.2
    rw [Real.norm_eq_abs] at b1 b2
    nlinarith [abs_nonneg (D t.1 t.2.1), abs_nonneg (D t.1 t.2.2)]
  have hPsi1_int : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      D t.1 t.2.1 * D t.1 t.2.2) P₃ :=
    Integrable.of_bound hPsi1_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hPsi1_bdd)
  have hPsi1_val : (∫ t, D t.1 t.2.1 * D t.1 t.2.2 ∂P₃) = ∫ z, (h z) ^ 2 ∂μ := by
    dsimp only [P₃]
    rw [MeasureTheory.integral_prod _ hPsi1_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hmul := integral_prod_mul (μ := μ) (ν := μ) (fun w₁ ↦ D z w₁) (fun w₂ ↦ D z w₂)
    change (∫ p : (ℝ × ℝ) × (ℝ × ℝ), D z p.1 * D z p.2 ∂(μ.prod μ)) = _
    rw [hmul]
    dsimp only [h]; ring
  have hPsi2_meas : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      D t.2.1 t.1 * D t.2.1 t.2.2) :=
    hPsi1_meas.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hPsi3_meas : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      D t.2.2 t.1 * D t.2.2 t.2.1) :=
    hPsi2_meas.comp (measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
  have hPsi2_int : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      D t.2.1 t.1 * D t.2.1 t.2.2) P₃ :=
    Integrable.of_bound hPsi2_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ hPsi1_bdd (t.2.1, (t.1, t.2.2)))
  have hPsi3_int : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
      D t.2.2 t.1 * D t.2.2 t.2.1) P₃ :=
    Integrable.of_bound hPsi3_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ hPsi1_bdd (t.2.2, (t.1, t.2.1)))
  have hPsi_int : Integrable Psi P₃ := (hPsi1_int.add hPsi2_int).add hPsi3_int
  have hPsi_val : (∫ t, Psi t ∂P₃) = 3 * ∫ z, (h z) ^ 2 ∂μ := by
    have ha1 := integral_add (hPsi1_int.add hPsi2_int) hPsi3_int
    have ha2 := integral_add hPsi1_int hPsi2_int
    change (∫ t, Psi t ∂P₃) =
      (∫ t, (D t.1 t.2.1 * D t.1 t.2.2 + D t.2.1 t.1 * D t.2.1 t.2.2) ∂P₃) +
        ∫ t, D t.2.2 t.1 * D t.2.2 t.2.1 ∂P₃ at ha1
    change (∫ t, (D t.1 t.2.1 * D t.1 t.2.2 + D t.2.1 t.1 * D t.2.1 t.2.2) ∂P₃) =
      (∫ t, D t.1 t.2.1 * D t.1 t.2.2 ∂P₃) + ∫ t, D t.2.1 t.1 * D t.2.1 t.2.2 ∂P₃ at ha2
    have hv2 : (∫ t, D t.2.1 t.1 * D t.2.1 t.2.2 ∂P₃) = ∫ z, (h z) ^ 2 ∂μ :=
      (hswap12_int hPsi1_meas hPsi1_bdd).trans hPsi1_val
    have hv3 : (∫ t, D t.2.2 t.1 * D t.2.2 t.2.1 ∂P₃) = ∫ z, (h z) ^ 2 ∂μ :=
      (hswap23_int hPsi2_meas (fun t ↦ hPsi1_bdd (t.2.1, (t.1, t.2.2)))).trans hv2
    rw [ha1, ha2, hPsi1_val, hv2, hv3]; ring
  have hm_132 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.1 t.2.2 t.2.1) :=
    hL_meas.comp (measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
  have hm_213 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.1 t.1 t.2.2) :=
    hL_meas.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hm_231 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.1 t.2.2 t.1) :=
    hL_meas.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hm_312 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.2 t.1 t.2.1) :=
    hL_meas.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hm_321 : Measurable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.2 t.2.1 t.1) :=
    hL_meas.comp ((measurable_snd.comp measurable_snd).prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
  have hL0_int : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.1 t.2.1 t.2.2) P₃ :=
    Integrable.of_bound hL_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hL_bdd)
  have hi_132 : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.1 t.2.2 t.2.1) P₃ :=
    Integrable.of_bound hm_132.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ hL_bdd (t.1, (t.2.2, t.2.1)))
  have hi_213 : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.1 t.1 t.2.2) P₃ :=
    Integrable.of_bound hm_213.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ hL_bdd (t.2.1, (t.1, t.2.2)))
  have hi_231 : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.1 t.2.2 t.1) P₃ :=
    Integrable.of_bound hm_231.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ hL_bdd (t.2.1, (t.2.2, t.1)))
  have hi_312 : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.2 t.1 t.2.1) P₃ :=
    Integrable.of_bound hm_312.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ hL_bdd (t.2.2, (t.1, t.2.1)))
  have hi_321 : Integrable (fun t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦ L t.2.2 t.2.1 t.1) P₃ :=
    Integrable.of_bound hm_321.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ hL_bdd (t.2.2, (t.2.1, t.1)))
  have hPhi_int : Integrable Phi P₃ :=
    ((((hL0_int.add hi_132).add hi_213).add hi_231).add hi_312).add hi_321
  have hPhi_val : (∫ t, Phi t ∂P₃) = (1 - C.spearmanRho) / 2 := by
    have v132 : (∫ t, L t.1 t.2.2 t.2.1 ∂P₃) = (1 - C.spearmanRho) / 12 :=
      (hswap23_int hL_meas hL_bdd).trans hL_eval
    have v213 : (∫ t, L t.2.1 t.1 t.2.2 ∂P₃) = (1 - C.spearmanRho) / 12 :=
      (hswap12_int hL_meas hL_bdd).trans hL_eval
    have v231 : (∫ t, L t.2.1 t.2.2 t.1 ∂P₃) = (1 - C.spearmanRho) / 12 :=
      (hswap12_int hm_132 (fun t ↦ hL_bdd (t.1, (t.2.2, t.2.1)))).trans v132
    have v312 : (∫ t, L t.2.2 t.1 t.2.1 ∂P₃) = (1 - C.spearmanRho) / 12 :=
      (hswap23_int hm_213 (fun t ↦ hL_bdd (t.2.1, (t.1, t.2.2)))).trans v213
    have v321 : (∫ t, L t.2.2 t.2.1 t.1 ∂P₃) = (1 - C.spearmanRho) / 12 :=
      (hswap12_int hm_321 (fun t ↦ hL_bdd (t.2.2, (t.2.1, t.1)))).symm.trans v312
    have hb5 := integral_add ((((hL0_int.add hi_132).add hi_213).add hi_231).add hi_312) hi_321
    have hb4 := integral_add (((hL0_int.add hi_132).add hi_213).add hi_231) hi_312
    have hb3 := integral_add ((hL0_int.add hi_132).add hi_213) hi_231
    have hb2 := integral_add (hL0_int.add hi_132) hi_213
    have hb1 := integral_add hL0_int hi_132
    change (∫ t, Phi t ∂P₃) =
      (∫ t, (L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1 + L t.2.1 t.1 t.2.2 +
        L t.2.1 t.2.2 t.1 + L t.2.2 t.1 t.2.1) ∂P₃) + ∫ t, L t.2.2 t.2.1 t.1 ∂P₃ at hb5
    change (∫ t, (L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1 + L t.2.1 t.1 t.2.2 +
        L t.2.1 t.2.2 t.1 + L t.2.2 t.1 t.2.1) ∂P₃) =
      (∫ t, (L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1 + L t.2.1 t.1 t.2.2 +
        L t.2.1 t.2.2 t.1) ∂P₃) + ∫ t, L t.2.2 t.1 t.2.1 ∂P₃ at hb4
    change (∫ t, (L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1 + L t.2.1 t.1 t.2.2 +
        L t.2.1 t.2.2 t.1) ∂P₃) =
      (∫ t, (L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1 + L t.2.1 t.1 t.2.2) ∂P₃) +
        ∫ t, L t.2.1 t.2.2 t.1 ∂P₃ at hb3
    change (∫ t, (L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1 + L t.2.1 t.1 t.2.2) ∂P₃) =
      (∫ t, (L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1) ∂P₃) + ∫ t, L t.2.1 t.1 t.2.2 ∂P₃ at hb2
    change (∫ t, (L t.1 t.2.1 t.2.2 + L t.1 t.2.2 t.2.1) ∂P₃) =
      (∫ t, L t.1 t.2.1 t.2.2 ∂P₃) + ∫ t, L t.1 t.2.2 t.2.1 ∂P₃ at hb1
    rw [hb5, hb4, hb3, hb2, hb1, hL_eval, v132, v213, v231, v312, v321]; ring
  -- Nullness of coordinate-tie hyperplanes in P₃
  have hs_pair : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)
  have hpair_null : (μ.prod μ) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} = 0 := by
    rw [Measure.prod_apply hs_pair]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z₁ ↦ ?_)
    have hpre : Prod.mk z₁ ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} =
        Prod.fst ⁻¹' {z₁.1} := by ext z₂; simp [eq_comm]
    dsimp only [Pi.zero_apply]
    rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton z₁.1)]
    exact measure_singleton (μ := μ.fst) z₁.1
  have hne23 : ∀ᵐ t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ∂P₃, t.2.1.1 ≠ t.2.2.1 := by
    rw [ae_iff]
    have hpre : {t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) | ¬t.2.1.1 ≠ t.2.2.1} =
        Prod.snd ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} := by ext t; simp
    rw [hpre, ← Measure.map_apply measurable_snd hs_pair]
    change (μ.prod (μ.prod μ)).snd {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} = 0
    rw [Measure.snd_prod]
    exact hpair_null
  have hne12 : ∀ᵐ t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ∂P₃, t.1.1 ≠ t.2.1.1 := by
    rw [ae_iff]
    have hs12 : MeasurableSet {t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) | ¬t.1.1 ≠ t.2.1.1} :=
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_fst.comp (measurable_fst.comp measurable_snd))).compl.compl
    dsimp only [P₃]
    rw [Measure.prod_apply hs12]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z₁ ↦ ?_)
    have hpre : Prod.mk z₁ ⁻¹' {t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) | ¬t.1.1 ≠ t.2.1.1} =
        (Prod.fst ∘ Prod.fst) ⁻¹' {z₁.1} := by ext q; simp [eq_comm]
    dsimp only [Pi.zero_apply]
    rw [hpre,
      ← Measure.map_apply (measurable_fst.comp measurable_fst) (measurableSet_singleton z₁.1),
      ← Measure.map_map measurable_fst measurable_fst]
    change (((μ.prod μ).fst).fst) {z₁.1} = 0
    rw [Measure.fst_prod]
    exact measure_singleton (μ := μ.fst) z₁.1
  have hne13 : ∀ᵐ t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ∂P₃, t.1.1 ≠ t.2.2.1 := by
    rw [ae_iff]
    have hs13 : MeasurableSet {t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) | ¬t.1.1 ≠ t.2.2.1} :=
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).compl.compl
    dsimp only [P₃]
    rw [Measure.prod_apply hs13]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z₁ ↦ ?_)
    have hpre : Prod.mk z₁ ⁻¹' {t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) | ¬t.1.1 ≠ t.2.2.1} =
        (Prod.fst ∘ Prod.snd) ⁻¹' {z₁.1} := by ext q; simp [eq_comm]
    dsimp only [Pi.zero_apply]
    rw [hpre,
      ← Measure.map_apply (measurable_fst.comp measurable_snd) (measurableSet_singleton z₁.1),
      ← Measure.map_map measurable_fst measurable_snd]
    change (((μ.prod μ).snd).fst) {z₁.1} = 0
    rw [Measure.snd_prod]
    exact measure_singleton (μ := μ.fst) z₁.1
  have hae_le : Psi ≤ᵐ[P₃] fun t ↦ 3 * Phi t := by
    filter_upwards [hne12, hne13, hne23] with t h12 h13 h23
    exact durbinStuart_pointwise h12 h13 h23
  have hint_le : (∫ t, Psi t ∂P₃) ≤ ∫ t, 3 * Phi t ∂P₃ :=
    integral_mono_ae hPsi_int (hPhi_int.const_mul 3) hae_le
  rw [hPsi_val, integral_const_mul, hPhi_val] at hint_le
  have hcs := sq_integral_le_integral_sq μ hh2_int hh_int
  rw [hh_mean] at hcs
  linarith

private lemma durbinStuart_lower (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (1 - kendallTau π) ^ 2 / 2 ≤ 1 - (sklarCopula π).spearmanRho := by
  have htau : kendallTau π = kendallTau (sklarCopula π).measure :=
    eq_kendallTau_of_sklarCopula_eq (sklarCopula π).sklarCopula_measure.symm
  rw [htau]
  exact durbinStuart_lower_copula (sklarCopula π)

/-- **Durbin--Stuart universal inequalities** (`\label{eq5.4}`, Durbin & Stuart 1951):
for any bivariate probability measure `π` with atom-free marginals, Spearman's `ρ` and
Kendall's `τ` satisfy `(1 + τ)^2 / 2 ≤ 1 + ρ` and `(1 - τ)^2 / 2 ≤ 1 - ρ`. -/
theorem durbinStuart_ineq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (1 + kendallTau π) ^ 2 / 2 ≤ 1 + (sklarCopula π).spearmanRho ∧
      (1 - kendallTau π) ^ 2 / 2 ≤ 1 - (sklarCopula π).spearmanRho := by
  refine ⟨?_, durbinStuart_lower π⟩
  let σ : Measure (ℝ × ℝ) := π.map (Prod.map id Neg.neg)
  have hanti : StrictAnti (Neg.neg : ℝ → ℝ) := fun _ _ h ↦ neg_lt_neg h
  have _ : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap measurable_neg).aemeasurable).mpr
      inferInstance
  let _ : NullSingletonClass σ.fst :=
    nullSingletonClass_fst_map_prodMap π measurable_id Function.injective_id measurable_neg
  let _ : NullSingletonClass σ.snd :=
    nullSingletonClass_snd_map_prodMap π measurable_id measurable_neg neg_injective
  have hlb := durbinStuart_lower σ
  have hsk : sklarCopula σ = Copula.flipSnd (sklarCopula π) :=
    sklarCopula_map_prodMap_of_strictMono_strictAnti π strictMono_id hanti
  have htau : kendallTau σ = -kendallTau π :=
    kendallTau_map_prodMap_of_strictMono_strictAnti π strictMono_id hanti
  rw [hsk, spearmanRho_flipSnd, htau] at hlb
  linarith


namespace Copula

/-- **Durbin--Stuart universal inequalities for a copula** (`\label{eq5.4}`):
`(1 + kendallTau C.measure)^2 / 2 ≤ 1 + C.spearmanRho` and
`(1 - kendallTau C.measure)^2 / 2 ≤ 1 - C.spearmanRho`. -/
theorem durbinStuart_ineq (C : Copula) :
    (1 + kendallTau C.measure) ^ 2 / 2 ≤ 1 + C.spearmanRho ∧
      (1 - kendallTau C.measure) ^ 2 / 2 ≤ 1 - C.spearmanRho := by
  have h := Papers.arxiv_2311_08061.durbinStuart_ineq C.measure
  rwa [C.sklarCopula_measure] at h

end Copula

end Papers.arxiv_2311_08061

end

end
