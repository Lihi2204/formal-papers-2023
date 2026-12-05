module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.InfoProjectionDual

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimal Betting Fractions, Honda–Takemura FOC, and Local Linearization (arXiv:2310.01547)

Formalizes boundary attainment, optimal betting fractions, first-order optimality conditions,
and local linearization near the mean from Shekhar and Ramdas (2023):
- Closed-interval dual representations `klInfPlusUnit_eq_sSup_dualPayoff_Icc` and
  `klInfMinusUnit_eq_sSup_dualPayoff_Icc` when `P {1} = 0` or `P {0} = 0`.
- Optimal betting fractions `optBetPlus` and `optBetMinus` (`eq:lambda-def-dual`), attainment of
  `klInfPlusUnit` / `klInfMinusUnit`, and the Honda–Takemura first-order optimality conditions
  (`optBetPlus_foc_of_mem_Ioo`, `optBetPlus_foc_le_boundary`, `optBetMinus_foc_of_mem_Ioo`).
- Continuity of `optBetPlus` and `optBetMinus` at the mean `μ = ∫ x, x ∂P` when `0 < Var[id; P]`,
  and the two-sided local Taylor linearization bounds of Lemma 6 (`lemma:small-lambda-star`).
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2310_01547

/-! ### Private Measure, Variance, and Algebraic Helpers -/

private lemma integrable_id_Icc {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) : Integrable id Q := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hQ] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

private lemma integral_mem_Icc {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) : ∫ x, x ∂Q ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg_of_ae (hQ.mono fun _ hx ↦ hx.1), ?_⟩
  calc ∫ x, x ∂Q ≤ ∫ _x, (1 : ℝ) ∂Q :=
        integral_mono_ae (integrable_id_Icc hQ) (integrable_const 1) (hQ.mono fun _ hx ↦ hx.2)
    _ = 1 := by simp

private lemma memLp_id_two_Icc {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) : MemLp id 2 P := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hP] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

private lemma measurable_one_sub : Measurable (fun t : ℝ ↦ 1 - t) :=
  measurable_const.sub measurable_id

private lemma isProb_map_one_sub (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) :=
  ⟨by rw [Measure.map_apply measurable_one_sub MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma ae_Icc_map_one_sub {P : Measure ℝ} (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂P.map (fun t : ℝ ↦ 1 - t), x ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_map_iff measurable_one_sub.aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [hP] with x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma integral_map_one_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, x ∂P.map (fun t : ℝ ↦ 1 - t) = 1 - ∫ x, x ∂P := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_Icc hP
  have h := integral_map (μ := P) (φ := fun t : ℝ ↦ 1 - t) (f := fun x : ℝ ↦ x)
    measurable_one_sub.aemeasurable aestronglyMeasurable_id
  rw [h, integral_sub (integrable_const 1) hid, integral_const, probReal_univ, smul_eq_mul,
    mul_one]

private lemma variance_map_one_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    Var[id; P.map (fun t : ℝ ↦ 1 - t)] = Var[id; P] := by
  let P' := P.map (fun t : ℝ ↦ 1 - t)
  have _ : IsProbabilityMeasure P' := isProb_map_one_sub P
  have h1 := InformationTheory.integral_sub_sq_eq_variance_add_sq
    (memLp_id_two_Icc hP) (∫ x, x ∂P)
  have h2 := InformationTheory.integral_sub_sq_eq_variance_add_sq
    (memLp_id_two_Icc (ae_Icc_map_one_sub hP)) (∫ x, x ∂P')
  rw [sub_self, sq, mul_zero, add_zero] at h1 h2
  have hmap : ∫ x, (x - ∫ y, y ∂P') ^ 2 ∂P' = ∫ t, (t - ∫ y, y ∂P) ^ 2 ∂P := by
    rw [integral_map measurable_one_sub.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), integral_map_one_sub hP]
    congr 1; ext t; ring
  have hv1 : ∫ x, (x - ∫ y, y ∂P) ^ 2 ∂P = Var[id; P] := by simpa [id] using h1
  have hv2 : ∫ x, (x - ∫ y, y ∂P') ^ 2 ∂P' = Var[id; P'] := by simpa [id] using h2
  change Var[id; P'] = Var[id; P]; rw [← hv2, ← hv1, hmap]

private lemma integral_lt_one_of_var_pos {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P]) :
    ∫ x, x ∂P < 1 := by
  by_contra hge; push Not at hge
  have hμ : ∫ x, x ∂P = 1 := le_antisymm (integral_mem_Icc hP).2 hge
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_Icc hP
  have h1 : Integrable (fun x : ℝ ↦ 1 - x) P := (integrable_const 1).sub hid
  have hint0 : ∫ x, (1 - x) ∂P = 0 := by
    rw [integral_sub (integrable_const 1) hid, integral_const, probReal_univ, smul_eq_mul,
      mul_one, hμ, sub_self]
  have hae0 : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[P] fun x ↦ 1 - x :=
    (integral_eq_iff_of_ae_le (integrable_const (0 : ℝ)) h1
      (hP.mono fun _ hx ↦ sub_nonneg.mpr hx.2)).mp (by simp [hint0])
  have hsq0 : (fun x : ℝ ↦ (x - 1) ^ 2) =ᵐ[P] fun _ ↦ 0 :=
    hae0.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [show x - 1 = -(1 - x) by ring, ← hx]; norm_num
  have hsq : ∫ x, (x - 1) ^ 2 ∂P = 0 := (integral_congr_ae hsq0).trans (by simp)
  have hv := InformationTheory.integral_sub_sq_eq_variance_add_sq (memLp_id_two_Icc hP) 1
  rw [hμ, sub_self, sq, mul_zero, add_zero, hsq] at hv
  change (0 : ℝ) = Var[id; P] at hv; linarith

private lemma inv_one_add_eq {u : ℝ} (hu : 1 + u ≠ 0) :
    (1 + u)⁻¹ = 1 - u + u ^ 2 / (1 + u) := by
  field_simp [hu]; ring

private lemma sub_abs_le_one {x m : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    |x - m| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1, hm.2], by linarith [hx.2, hm.1]⟩

private lemma sub_abs_le_abs_add_one {x m : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - m| ≤ |m| + 1 :=
  (abs_sub x m).trans (by rw [abs_of_nonneg hx.1]; linarith [hx.2])

private lemma sq_sub_integrable_Icc {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (m : ℝ) :
    Integrable (fun x : ℝ ↦ (x - m) ^ 2) P := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) ((|m| + 1) ^ 2) ?_
  filter_upwards [hP] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (sub_abs_le_abs_add_one hx) 2

private lemma integral_affine_add_sq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (m a b : ℝ) :
    Integrable (fun x : ℝ ↦ 1 + a * (x - m) + b * (x - m) ^ 2) P ∧
      ∫ x, (1 + a * (x - m) + b * (x - m) ^ 2) ∂P =
        1 + a * (∫ x, x ∂P - m) + b * (Var[id; P] + (∫ x, x ∂P - m) ^ 2) := by
  have hpx : Integrable (fun x : ℝ ↦ x) P := integrable_id_Icc hP
  have ha : Integrable (fun x : ℝ ↦ a * (x - m)) P := (hpx.sub (integrable_const m)).const_mul a
  have h1 : Integrable (fun x : ℝ ↦ 1 + a * (x - m)) P := (integrable_const 1).add ha
  have h2 : Integrable (fun x : ℝ ↦ b * (x - m) ^ 2) P := (sq_sub_integrable_Icc hP m).const_mul b
  refine ⟨h1.add h2, ?_⟩
  have hsq := InformationTheory.integral_sub_sq_eq_variance_add_sq (memLp_id_two_Icc hP) m
  have hsq' : ∫ x, (x - m) ^ 2 ∂P = Var[id; P] + (∫ x, x ∂P - m) ^ 2 := by simpa [id] using hsq
  rw [integral_add h1 h2, integral_add (integrable_const 1) ha,
    integral_const_mul, integral_const_mul, integral_sub hpx (integrable_const m),
    integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul,
    hsq']

/-! ### 1. Boundary Dual Attainment, Optimal Betting Fractions, and Honda–Takemura FOC -/

section OptimalBetting

private noncomputable def boundaryLamSeq (m : ℝ) (n : ℕ) : ℝ :=
  -(1 - 1 / ((n : ℝ) + 2)) / (1 - m)

private lemma boundaryLamSeq_mem {m : ℝ} (hm : m < 1) (n : ℕ) :
    boundaryLamSeq m n ∈ Set.Ioo (-(1 - m)⁻¹) 0 := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hfrac : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨?_, div_neg_of_neg_of_pos (by linarith) h1m⟩
  calc -(1 - m)⁻¹ = (-1) / (1 - m) := by rw [neg_div, one_div]
    _ < -(1 - 1 / ((n : ℝ) + 2)) / (1 - m) :=
      div_lt_div_of_pos_right (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]) h1m

private lemma boundaryLamSeq_tendsto (m : ℝ) :
    Tendsto (boundaryLamSeq m) atTop (𝓝 (-(1 - m)⁻¹)) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ -(1 - 1 / ((n : ℝ) + 2)) / (1 - m)) atTop
      (𝓝 (-(1 - 0) / (1 - m))) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).neg).div_const (1 - m)
  rw [sub_zero, neg_div, one_div] at hlim
  exact hlim

private lemma dualPayoffObj_boundary_tendsto {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Ico (0 : ℝ) 1) {m : ℝ} (hm : m < 1)
    (hint : Integrable (fun x : ℝ ↦ Real.log (1 + -(1 - m)⁻¹ * (x - m))) P) :
    Tendsto (fun n ↦ dualPayoffObj P m (boundaryLamSeq m n)) atTop
      (𝓝 (dualPayoffObj P m (-(1 - m)⁻¹))) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  set M := max (1 : ℝ) (1 - m)⁻¹
  have hM1 : 1 ≤ M := le_max_left 1 (1 - m)⁻¹
  let B : ℝ → ℝ := fun x ↦ |Real.log (1 + -(1 - m)⁻¹ * (x - m))| + Real.log M
  simp only [dualPayoffObj_def]
  refine tendsto_integral_of_dominated_convergence B
    (fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) (hint.abs.add (integrable_const _))
    (fun n ↦ ?_) ?_
  · filter_upwards [hP] with x hx
    have hlam := boundaryLamSeq_mem hm n
    have hpos := one_add_mul_sub_pos hm ⟨hlam.1, hlam.2.le⟩ ⟨hx.1, hx.2.le⟩
    have hlim_pos : 0 < 1 + -(1 - m)⁻¹ * (x - m) := by
      have heq : 1 + -(1 - m)⁻¹ * (x - m) = (1 - x) / (1 - m) := by field_simp [h1m.ne']; ring
      rw [heq]; exact div_pos (sub_pos.mpr hx.2) h1m
    have hup : 1 + boundaryLamSeq m n * (x - m) ≤ M := by
      have h0 : 1 + boundaryLamSeq m n * (x - m) ≤ 1 + boundaryLamSeq m n * (0 - m) := by
        nlinarith [hx.1, hlam.2]
      by_cases hm0 : 0 ≤ m
      · have h2 : 1 + (1 - m)⁻¹ * m = (1 - m)⁻¹ := by field_simp [h1m.ne']; ring
        exact (h0.trans (by nlinarith [hlam.1])).trans
          ((le_of_eq h2).trans (le_max_right 1 (1 - m)⁻¹))
      · push Not at hm0
        exact (h0.trans (by nlinarith [hlam.2])).trans hM1
    have hlog_up := Real.log_le_log hpos hup
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
    rw [Real.norm_eq_abs, abs_le]
    rcases le_total x m with hxm | hmx
    · have hlog0 := Real.log_nonneg (by nlinarith [hlam.2] : 1 ≤ 1 + boundaryLamSeq m n * (x - m))
      exact ⟨by dsimp [B]; linarith [abs_nonneg (Real.log (1 + -(1 - m)⁻¹ * (x - m)))],
        by dsimp [B]; linarith [abs_nonneg (Real.log (1 + -(1 - m)⁻¹ * (x - m)))]⟩
    · have hlog_lo := Real.log_le_log hlim_pos (by nlinarith [hlam.1] :
        1 + -(1 - m)⁻¹ * (x - m) ≤ 1 + boundaryLamSeq m n * (x - m))
      exact ⟨by dsimp [B]; linarith [neg_abs_le (Real.log (1 + -(1 - m)⁻¹ * (x - m)))],
        by dsimp [B]; linarith [abs_nonneg (Real.log (1 + -(1 - m)⁻¹ * (x - m)))]⟩
  · filter_upwards [hP] with x hx
    have hlim_pos : 0 < 1 + -(1 - m)⁻¹ * (x - m) := by
      have heq : 1 + -(1 - m)⁻¹ * (x - m) = (1 - x) / (1 - m) := by field_simp [h1m.ne']; ring
      rw [heq]; exact div_pos (sub_pos.mpr hx.2) h1m
    exact (Real.continuousAt_log hlim_pos.ne').tendsto.comp
      (tendsto_const_nhds.add ((boundaryLamSeq_tendsto m).mul_const (x - m)))

private lemma dualPayoffObj_boundary_le_klInfPlusUnit {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Ico (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    dualPayoffObj P m (-(1 - m)⁻¹) ≤ klInfPlusUnit P m := by
  by_cases hint : Integrable (fun x : ℝ ↦ Real.log (1 + -(1 - m)⁻¹ * (x - m))) P
  · exact le_of_tendsto (dualPayoffObj_boundary_tendsto hP hm hint) (Eventually.of_forall fun n ↦
      dualPayoffObj_le_klInfPlusUnit (hP.mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩) hm
        ⟨(boundaryLamSeq_mem hm n).1, (boundaryLamSeq_mem hm n).2.le⟩)
  · rw [dualPayoffObj_def, integral_undef hint]; exact klInfPlusUnit_nonneg P m

/-- Paper's right-sided dual representation over `Set.Icc (-(1 - m)⁻¹) 0` when `P {1} = 0`
(`∀ᵐ x ∂P, x ∈ Set.Ico 0 1`). -/
theorem klInfPlusUnit_eq_sSup_dualPayoff_Icc {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Ico (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    klInfPlusUnit P m = sSup (dualPayoffObj P m '' Set.Icc (-(1 - m)⁻¹) 0) := by
  have hPIcc : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1 := hP.mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hleft := dualPayoffObj_boundary_le_klInfPlusUnit hP hm
  rw [klInfPlusUnit_eq_sSup_dualPayoff hPIcc hm]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, ⟨by rw [neg_lt_zero, inv_pos]; linarith, le_rfl⟩,
        dualPayoffObj_zero P m⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact le_csSup ⟨klInfPlusUnit P m, fun _ ⟨t, ht, heq⟩ ↦ heq ▸
      (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ hleft)
        (fun h ↦ dualPayoffObj_le_klInfPlusUnit hPIcc hm ⟨h, ht.2⟩)⟩
      ⟨lam, ⟨hlam.1.le, hlam.2⟩, rfl⟩
  · refine csSup_le ⟨0, 0, ⟨by rw [neg_nonpos, inv_nonneg]; linarith, le_rfl⟩,
        dualPayoffObj_zero P m⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact (eq_or_lt_of_le hlam.1).elim
      (fun h ↦ h ▸ (klInfPlusUnit_eq_sSup_dualPayoff hPIcc hm).symm ▸ hleft)
      (fun h ↦ le_csSup ⟨klInfPlusUnit P m, fun _ ⟨t, ht, heq⟩ ↦
        heq ▸ dualPayoffObj_le_klInfPlusUnit hPIcc hm ht⟩ ⟨lam, ⟨h, hlam.2⟩, rfl⟩)

/-- Paper's left-sided dual representation over `Set.Icc 0 m⁻¹` when `P {0} = 0`
(`∀ᵐ x ∂P, x ∈ Set.Ioc 0 1`). -/
theorem klInfMinusUnit_eq_sSup_dualPayoff_Icc {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Ioc (0 : ℝ) 1) {m : ℝ} (hm : 0 < m) :
    klInfMinusUnit P m = sSup (dualPayoffObj P m '' Set.Icc 0 m⁻¹) := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  have hP' : ∀ᵐ x ∂P.map (fun t : ℝ ↦ 1 - t), x ∈ Set.Ico (0 : ℝ) 1 :=
    (ae_map_iff measurable_one_sub.aemeasurable measurableSet_Ico).mpr
      (hP.mono fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub,
    klInfPlusUnit_eq_sSup_dualPayoff_Icc hP' (by linarith)]
  congr 1; ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨-t, ⟨by linarith [ht.2], by rw [show 1 - (1 - m) = m by ring] at ht; linarith [ht.1]⟩,
      ?_⟩
    rw [← dualPayoffObj_map_one_sub P m (-t), neg_neg]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨-lam, ⟨by rw [show 1 - (1 - m) = m by ring]; exact neg_le_neg hlam.2,
      neg_nonpos.mpr hlam.1⟩, dualPayoffObj_map_one_sub P m lam⟩

private lemma ae_Ico_of_forall_inv_le_one {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1)
    (hle : ∀ lam ∈ Set.Ioo (-(1 - m)⁻¹) 0, ∫ x, (1 + lam * (x - m))⁻¹ ∂P ≤ 1) :
    ∀ᵐ x ∂P, x ∈ Set.Ico (0 : ℝ) 1 := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hp1_zero : P {1} = 0 := by
    by_contra hne
    have hpos : 0 < P.real {1} := ENNReal.toReal_pos hne (measure_ne_top P _)
    set δ := min (P.real {1} / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    set lam := -(1 - δ) / (1 - m)
    have hlam_mem : lam ∈ Set.Ioo (-(1 - m)⁻¹) 0 := by
      refine ⟨?_, div_neg_of_neg_of_pos (by linarith [min_le_right (P.real {1} / 2) (1 / 2)]) h1m⟩
      calc -(1 - m)⁻¹ = (-1) / (1 - m) := by rw [neg_div, one_div]
        _ < -(1 - δ) / (1 - m) := div_lt_div_of_pos_right (by linarith) h1m
    have hval1 : 1 + lam * (1 - m) = δ := by dsimp [lam]; field_simp [h1m.ne']; ring
    have hind : P.real {1} * δ⁻¹ ≤ ∫ x, (1 + lam * (x - m))⁻¹ ∂P := by
      have hsub := integral_mono_ae
        ((integrable_const (δ⁻¹)).indicator (measurableSet_singleton 1))
        (integrable_inv_one_add hP hm ⟨hlam_mem.1, hlam_mem.2.le⟩)
        (hP.mono fun x hx ↦ by
          by_cases h1 : x ∈ ({1} : Set ℝ)
          · rw [Set.indicator_of_mem h1, Set.mem_singleton_iff.mp h1]; dsimp only; rw [hval1]
          · rw [Set.indicator_of_notMem h1]
            exact inv_nonneg.mpr (one_add_mul_sub_pos hm ⟨hlam_mem.1, hlam_mem.2.le⟩ hx).le)
      rwa [integral_indicator_const _ (measurableSet_singleton 1), smul_eq_mul] at hsub
    have hgt1 : 1 < P.real {1} * δ⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div hδ0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    linarith [hle lam hlam_mem]
  have hne1 : ∀ᵐ x ∂P, x ≠ 1 := by simpa [ae_iff] using hp1_zero
  filter_upwards [hP, hne1] with x hx h1; exact ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩

private noncomputable def boundaryInvFn (m x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then (1 - m) / (1 - x) else 1

private lemma boundary_inv_lintegral_le_one {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1)
    (hp_Ico : ∀ᵐ x ∂P, x ∈ Set.Ico (0 : ℝ) 1)
    (hle : ∀ lam ∈ Set.Ioo (-(1 - m)⁻¹) 0, ∫ x, (1 + lam * (x - m))⁻¹ ∂P ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (boundaryInvFn m x) ∂P ≤ 1 ∧
      Integrable (boundaryInvFn m) P ∧
      Integrable (fun x : ℝ ↦ Real.log (1 + -(1 - m)⁻¹ * (x - m))) P := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hg_meas : Measurable (boundaryInvFn m) :=
    Measurable.ite measurableSet_Ico (by fun_prop) measurable_const
  have hg_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, boundaryInvFn m x = (1 - m) / (1 - x) :=
    fun _ hx ↦ ite_eq_left hx
  have hg_pos : ∀ x, 0 < boundaryInvFn m x := fun x ↦ by
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · rw [hg_eq x hx]; exact div_pos h1m (sub_pos.mpr hx.2)
    · simp [boundaryInvFn, hx]
  have hfn_lim : ∀ᵐ x ∂P, Tendsto (fun n ↦ ENNReal.ofReal (1 + boundaryLamSeq m n * (x - m))⁻¹)
      atTop (𝓝 (ENNReal.ofReal (boundaryInvFn m x))) := by
    filter_upwards [hp_Ico] with x hx
    have hlim_den : Tendsto (fun n ↦ 1 + boundaryLamSeq m n * (x - m)) atTop
        (𝓝 ((1 - x) / (1 - m))) := by
      have h :=
        (tendsto_const_nhds (x := (1 : ℝ))).add ((boundaryLamSeq_tendsto m).mul_const (x - m))
      have heq : (1 : ℝ) + -(1 - m)⁻¹ * (x - m) = (1 - x) / (1 - m) := by
        field_simp [h1m.ne']; ring
      rwa [heq] at h
    have hinv_eq : ((1 - x) / (1 - m))⁻¹ = boundaryInvFn m x := by rw [hg_eq x hx, inv_div]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (hinv_eq ▸ hlim_den.inv₀ (div_pos (sub_pos.mpr hx.2) h1m).ne')
  have hlint : ∫⁻ x, ENNReal.ofReal (boundaryInvFn m x) ∂P ≤ 1 := by
    calc ∫⁻ x, ENNReal.ofReal (boundaryInvFn m x) ∂P
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (1 + boundaryLamSeq m n * (x - m))⁻¹) atTop ∂P :=
          lintegral_congr_ae (hfn_lim.mono fun _ hx ↦ hx.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (1 + boundaryLamSeq m n * (x - m))⁻¹ ∂P) atTop :=
          lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
      _ ≤ liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          have hmem : boundaryLamSeq m n ∈ Set.Ioc (-(1 - m)⁻¹) 0 :=
            ⟨(boundaryLamSeq_mem hm n).1, (boundaryLamSeq_mem hm n).2.le⟩
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add hP hm hmem)
            (hP.mono fun x hx ↦ inv_nonneg.mpr (one_add_mul_sub_pos hm hmem hx).le),
            ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hle (boundaryLamSeq m n) (boundaryLamSeq_mem hm n))
      _ = 1 := liminf_const 1
  have hg_int : Integrable (boundaryInvFn m) P := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun x ↦ ‖boundaryInvFn m x‖ₑ) = fun x ↦ ENNReal.ofReal (boundaryInvFn m x) := by
      ext x; rw [Real.eNorm_eq_ofReal (hg_pos x).le]
    rw [heq]; exact hlint.trans_lt ENNReal.one_lt_top
  have hlog_int : Integrable (fun x : ℝ ↦ Real.log (1 + -(1 - m)⁻¹ * (x - m))) P := by
    set M := max (1 : ℝ) (1 - m)⁻¹
    refine Integrable.mono' (hg_int.add (integrable_const (Real.log M)))
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hp_Ico] with x hx
    have heq : 1 + -(1 - m)⁻¹ * (x - m) = (1 - x) / (1 - m) := by field_simp [h1m.ne']; ring
    have hu : 0 < (1 - x) / (1 - m) := div_pos (sub_pos.mpr hx.2) h1m
    have hlo : -boundaryInvFn m x ≤ Real.log ((1 - x) / (1 - m)) := by
      rw [hg_eq x hx, ← inv_div]; linarith [Real.one_sub_inv_le_log_of_pos hu]
    have hhi : (1 - x) / (1 - m) ≤ M :=
      (div_le_div_of_nonneg_right (by linarith [hx.1] : 1 - x ≤ 1) h1m.le).trans
        ((one_div (1 - m)).symm ▸ le_max_right 1 (1 - m)⁻¹)
    have hlog_hi := Real.log_le_log hu hhi
    rw [heq, Real.norm_eq_abs, abs_le, Pi.add_apply]
    exact ⟨by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 - m)⁻¹)],
      by linarith [(hg_pos x).le]⟩
  exact ⟨hlint, hg_int, hlog_int⟩

private lemma dualPayoffObj_boundary_eq_of_forall_le_one {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1)
    (hle : ∀ lam ∈ Set.Ioo (-(1 - m)⁻¹) 0, ∫ x, (1 + lam * (x - m))⁻¹ ∂P ≤ 1) :
    dualPayoffObj P m (-(1 - m)⁻¹) = klInfPlusUnit P m := by
  have hp_Ico := ae_Ico_of_forall_inv_le_one hP hm hle
  obtain ⟨_, _, hlog_int⟩ := boundary_inv_lintegral_le_one hP hm hp_Ico hle
  have htend := dualPayoffObj_boundary_tendsto hp_Ico hm hlog_int
  refine le_antisymm (dualPayoffObj_boundary_le_klInfPlusUnit hp_Ico hm) ?_
  rw [klInfPlusUnit_eq_sSup_dualPayoff hP hm]
  refine csSup_le ⟨0, 0, ⟨by rw [neg_lt_zero, inv_pos]; linarith, le_rfl⟩,
    dualPayoffObj_zero P m⟩ ?_
  rintro _ ⟨lam, hlam_mem, rfl⟩
  obtain ⟨N, hN⟩ :=
    ((boundaryLamSeq_tendsto m).eventually (eventually_lt_nhds hlam_mem.1)).exists_forall_of_atTop
  refine ge_of_tendsto htend (eventually_ge_atTop N |>.mono fun n hn ↦ ?_)
  have hsub := dualPayoffObj_sub_le_mul hP hm hlam_mem (boundaryLamSeq_mem hm n)
  have hmul_nonpos : (lam - boundaryLamSeq m n) / boundaryLamSeq m n *
      (1 - ∫ x, (1 + boundaryLamSeq m n * (x - m))⁻¹ ∂P) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hN n hn).le)
      (boundaryLamSeq_mem hm n).2.le) (sub_nonneg.mpr (hle _ (boundaryLamSeq_mem hm n)))
  linarith

/-- Right-sided optimal betting fraction `λ_+^*(m)` maximizing `dualPayoffObj P m` over
`[-(1 - m)⁻¹, 0]` (`eq:lambda-def-dual`). -/
noncomputable def optBetPlus (P : Measure ℝ) (m : ℝ) : ℝ := by
  classical
  exact if ∫ x, x ∂P < m ∧ m < 1 then
    if h : ∃ lam ∈ Set.Ioo (-(1 - m)⁻¹) 0, dualPayoffObj P m lam = klInfPlusUnit P m
    then h.choose else -(1 - m)⁻¹
  else 0

lemma optBetPlus_def (P : Measure ℝ) (m : ℝ) :
    optBetPlus P m = by
      classical
      exact if ∫ x, x ∂P < m ∧ m < 1 then
        if h : ∃ lam ∈ Set.Ioo (-(1 - m)⁻¹) 0, dualPayoffObj P m lam = klInfPlusUnit P m
        then h.choose else -(1 - m)⁻¹
      else 0 := by rfl

/-- Left-sided optimal betting fraction `λ_-^*(m)` maximizing `dualPayoffObj P m` over
`[0, m⁻¹]` (`eq:lambda-def-dual`), defined via `1 - ·` reflection symmetry. -/
noncomputable def optBetMinus (P : Measure ℝ) (m : ℝ) : ℝ :=
  -optBetPlus (P.map (fun t : ℝ ↦ 1 - t)) (1 - m)

lemma optBetMinus_def (P : Measure ℝ) (m : ℝ) :
    optBetMinus P m = -optBetPlus (P.map (fun t : ℝ ↦ 1 - t)) (1 - m) := by rfl

lemma optBetPlus_mem_Icc (P : Measure ℝ) {m : ℝ} (hm : m < 1) :
    optBetPlus P m ∈ Set.Icc (-(1 - m)⁻¹) 0 := by
  classical
  rw [optBetPlus_def]
  have hneg : -(1 - m)⁻¹ ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr (sub_pos.mpr hm).le)
  split_ifs with h1 h2
  · exact ⟨h2.choose_spec.1.1.le, h2.choose_spec.1.2.le⟩
  · exact ⟨le_rfl, hneg⟩
  · exact ⟨hneg, le_rfl⟩

lemma optBetPlus_nonpos (P : Measure ℝ) {m : ℝ} (hm : m < 1) : optBetPlus P m ≤ 0 :=
  (optBetPlus_mem_Icc P hm).2

lemma optBetPlus_eq_zero_of_le_integral (P : Measure ℝ) {m : ℝ} (hm : m ≤ ∫ x, x ∂P) :
    optBetPlus P m = 0 := by
  classical
  rw [optBetPlus_def, ite_eq_right (fun h ↦ not_lt_of_ge hm h.1)]

lemma optBetPlus_neg_of_integral_lt (P : Measure ℝ) {m : ℝ} (hμm : ∫ x, x ∂P < m) (hm : m < 1) :
    optBetPlus P m < 0 := by
  classical
  rw [optBetPlus_def, ite_eq_left ⟨hμm, hm⟩]
  split_ifs with h2
  · exact h2.choose_spec.1.2
  · rw [neg_lt_zero, inv_pos]; exact sub_pos.mpr hm

lemma optBetPlus_mem_Ioo_of_exists_root {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hμm : ∫ x, x ∂P < m) (hm : m < 1)
    (hlam : lam ∈ Set.Ioo (-(1 - m)⁻¹) 0) (hroot : ∫ x, (1 + lam * (x - m))⁻¹ ∂P = 1) :
    optBetPlus P m ∈ Set.Ioo (-(1 - m)⁻¹) 0 ∧ optBetPlus P m = lam := by
  classical
  have heq := dualPayoffObj_eq_klInfPlusUnit_of_root hP hm hlam hroot
  have hex : ∃ t ∈ Set.Ioo (-(1 - m)⁻¹) 0, dualPayoffObj P m t = klInfPlusUnit P m :=
    ⟨lam, hlam, heq⟩
  have hopt : optBetPlus P m = hex.choose := by
    rw [optBetPlus_def, ite_eq_left ⟨hμm, hm⟩, dite_eq_left hex]
  have hmem := hex.choose_spec.1
  exact ⟨hopt ▸ hmem, hopt.trans (eq_of_dualPayoffObj_eq_of_root hP hμm hm
    ⟨hmem.1, hmem.2.le⟩ hlam hroot (hex.choose_spec.2.trans heq.symm))⟩

/-- Attainment of `klInfPlusUnit` by `optBetPlus`. -/
theorem dualPayoffObj_optBetPlus_eq_klInfPlusUnit {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    dualPayoffObj P m (optBetPlus P m) = klInfPlusUnit P m := by
  classical
  by_cases hμm : ∫ x, x ∂P < m
  · rw [optBetPlus_def, ite_eq_left ⟨hμm, hm⟩]
    split_ifs with h2
    · exact h2.choose_spec.2
    · refine dualPayoffObj_boundary_eq_of_forall_le_one hP hm fun lam hlam ↦ ?_
      by_contra hgt; push Not at hgt
      obtain ⟨lamStar, hlamStar, hroot⟩ := exists_root_of_inv_gt_one hP hμm hm hlam hgt
      have hIoo : lamStar ∈ Set.Ioo (-(1 - m)⁻¹) 0 := ⟨hlam.1.trans hlamStar.1, hlamStar.2⟩
      exact h2 ⟨lamStar, hIoo, dualPayoffObj_eq_klInfPlusUnit_of_root hP hm hIoo hroot⟩
  · push Not at hμm
    rw [optBetPlus_eq_zero_of_le_integral P hμm, dualPayoffObj_zero,
      klInfPlusUnit_eq_zero_of_le_integral hP hμm]

/-- Interior first-order optimality condition: whenever `m ∈ (∫ x, x ∂P, 1)` and
`optBetPlus P m ∈ (-(1 - m)⁻¹, 0)`, we have `∫ x, (1 + optBetPlus P m * (x - m))⁻¹ ∂P = 1`. -/
theorem optBetPlus_foc_of_mem_Ioo {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (_hμm : ∫ x, x ∂P < m) (hm : m < 1)
    (hmem : optBetPlus P m ∈ Set.Ioo (-(1 - m)⁻¹) 0) :
    ∫ x, (1 + optBetPlus P m * (x - m))⁻¹ ∂P = 1 := by
  have hatt := dualPayoffObj_optBetPlus_eq_klInfPlusUnit hP hm
  have hmax : IsLocalMax (dualPayoffObj P m) (optBetPlus P m) :=
    IsMaxOn.isLocalMax (s := Set.Ioo (-(1 - m)⁻¹) 0)
      (fun t ht ↦ (dualPayoffObj_le_klInfPlusUnit hP hm ⟨ht.1, ht.2.le⟩).trans_eq hatt.symm)
      (Ioo_mem_nhds hmem.1 hmem.2)
  have hderiv0 := hmax.hasDerivAt_eq_zero (hasDerivAt_dualPayoffObj hP hm hmem).2
  have hmul := mul_deriv_dualPayoffObj hP hm hmem
  rw [hderiv0, mul_zero] at hmul; linarith

lemma optBetPlus_mem_Ioo_of_abs_lt_one {P : Measure ℝ}
    {m : ℝ} (hμm : ∫ x, x ∂P < m) (hm : m < 1) (h0 : 0 ≤ ∫ x, x ∂P)
    (hlt : |optBetPlus P m| < 1) :
    optBetPlus P m ∈ Set.Ioo (-(1 - m)⁻¹) 0 := by
  have hinv : 1 < (1 - m)⁻¹ := (one_lt_inv₀ (sub_pos.mpr hm)).mpr (by linarith)
  exact ⟨by linarith [(abs_lt.mp hlt).1], optBetPlus_neg_of_integral_lt P hμm hm⟩

/-- Honda–Takemura first-order optimality condition on
`[∫ x, x ∂P, 1 - ((∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P)⁻¹).toReal]` for `m < 1`. -/
theorem optBetPlus_foc_le_boundary {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hμm : ∫ x, x ∂P ≤ m) (hm : m < 1)
    (hbd : m ≤ 1 - ((∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P)⁻¹).toReal) :
    ∫ x, (1 + optBetPlus P m * (x - m))⁻¹ ∂P = 1 := by
  rcases eq_or_lt_of_le hμm with rfl | hlt
  · rw [optBetPlus_eq_zero_of_le_integral P le_rfl]; simp
  · by_cases hex : ∃ lam ∈ Set.Ioo (-(1 - m)⁻¹) 0, 1 < ∫ x, (1 + lam * (x - m))⁻¹ ∂P
    · obtain ⟨lam₁, hlam₁, hgt₁⟩ := hex
      obtain ⟨lamStar, hlamStar, hroot⟩ := exists_root_of_inv_gt_one hP hlt hm hlam₁ hgt₁
      have hIoo : lamStar ∈ Set.Ioo (-(1 - m)⁻¹) 0 := ⟨hlam₁.1.trans hlamStar.1, hlamStar.2⟩
      rw [(optBetPlus_mem_Ioo_of_exists_root hP hlt hm hIoo hroot).2]; exact hroot
    · push Not at hex
      by_cases hmem : optBetPlus P m ∈ Set.Ioo (-(1 - m)⁻¹) 0
      · exact optBetPlus_foc_of_mem_Ioo hP hlt hm hmem
      · have hlam_eq : optBetPlus P m = -(1 - m)⁻¹ :=
          le_antisymm
            (le_of_not_gt fun hlt' ↦ hmem ⟨hlt', optBetPlus_neg_of_integral_lt P hlt hm⟩)
            (optBetPlus_mem_Icc P hm).1
        have h1m : 0 < 1 - m := sub_pos.mpr hm
        have hp_Ico := ae_Ico_of_forall_inv_le_one hP hm hex
        obtain ⟨hlint_le, hg_int, _⟩ := boundary_inv_lintegral_le_one hP hm hp_Ico hex
        have hg_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, boundaryInvFn m x = (1 - m) / (1 - x) :=
          fun _ hx ↦ ite_eq_left hx
        have hg_pos : ∀ x, 0 < boundaryInvFn m x := fun x ↦ by
          by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
          · rw [hg_eq x hx]; exact div_pos h1m (sub_pos.mpr hx.2)
          · simp [boundaryInvFn, hx]
        have hlint_eq : ENNReal.ofReal (1 - m) * ∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P =
            ∫⁻ x, ENNReal.ofReal (boundaryInvFn m x) ∂P := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae (hp_Ico.mono fun x hx ↦ ?_)
          dsimp only; rw [hg_eq x hx, div_eq_mul_inv, ENNReal.ofReal_mul h1m.le,
            ENNReal.ofReal_inv_of_pos (sub_pos.mpr hx.2)]
        have hI_ne_top : ∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P ≠ ⊤ := fun htop ↦ by
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1m).ne'] at hlint_eq
          exact not_le_of_gt ENNReal.one_lt_top (hlint_eq.trans_le hlint_le)
        have hI_ge_one : 1 ≤ ∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P := by
          calc (1 : ℝ≥0∞) = ∫⁻ _x, (1 : ℝ≥0∞) ∂P := by simp
            _ ≤ ∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P := lintegral_mono_ae
                (hp_Ico.mono fun x hx ↦ by
                  rw [ENNReal.one_le_inv]; exact ENNReal.ofReal_le_one.mpr (by linarith [hx.1]))
        have hI_pos : 0 < (∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P).toReal :=
          ENNReal.toReal_pos (one_pos.trans_le hI_ge_one).ne' hI_ne_top
        have h1m_le : 1 ≤ (1 - m) * (∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P).toReal := by
          rw [ENNReal.toReal_inv] at hbd
          have : (∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂P).toReal⁻¹ ≤ 1 - m := by linarith
          rwa [← div_le_iff₀ hI_pos, one_div]
        have hlint_ge : 1 ≤ ∫⁻ x, ENNReal.ofReal (boundaryInvFn m x) ∂P := by
          rw [← hlint_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hI_ne_top,
            ← ENNReal.ofReal_mul h1m.le]
          exact ENNReal.ofReal_le_ofReal h1m_le
        have hg_int_eq : ∫ x, boundaryInvFn m x ∂P = 1 := by
          have h := ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x ↦ (hg_pos x).le)
          rw [le_antisymm hlint_le hlint_ge, ← ENNReal.ofReal_one] at h
          exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (hg_pos x).le)
            zero_le_one).mp h
        rw [hlam_eq]
        refine (integral_congr_ae (hp_Ico.mono fun x hx ↦ ?_)).trans hg_int_eq
        rw [hg_eq x hx]; field_simp [h1m.ne', (sub_pos.mpr hx.2).ne']; ring

lemma optBetMinus_mem_Icc (P : Measure ℝ) {m : ℝ} (hm : 0 < m) :
    optBetMinus P m ∈ Set.Icc 0 m⁻¹ := by
  have h := optBetPlus_mem_Icc (P.map (fun t : ℝ ↦ 1 - t)) (m := 1 - m) (by linarith)
  rw [show 1 - (1 - m) = m by ring] at h
  rw [optBetMinus_def]; exact ⟨neg_nonneg.mpr h.2, by linarith [h.1]⟩

lemma optBetMinus_nonneg (P : Measure ℝ) {m : ℝ} (hm : 0 < m) : 0 ≤ optBetMinus P m :=
  (optBetMinus_mem_Icc P hm).1

lemma optBetMinus_eq_zero_of_integral_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : ∫ x, x ∂P ≤ m) :
    optBetMinus P m = 0 := by
  rw [optBetMinus_def, optBetPlus_eq_zero_of_le_integral _
    (by rw [integral_map_one_sub hP]; linarith), neg_zero]

lemma optBetMinus_pos_of_lt_integral {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm0 : 0 < m) (hmμ : m < ∫ x, x ∂P) :
    0 < optBetMinus P m := by
  rw [optBetMinus_def, neg_pos]
  exact optBetPlus_neg_of_integral_lt _ (by rw [integral_map_one_sub hP]; linarith) (by linarith)

/-- Attainment of `klInfMinusUnit` by `optBetMinus`. -/
theorem dualPayoffObj_optBetMinus_eq_klInfMinusUnit {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : 0 < m) :
    dualPayoffObj P m (optBetMinus P m) = klInfMinusUnit P m := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  rw [optBetMinus_def, klInfMinusUnit_eq_klInfPlusUnit_map_one_sub, ← dualPayoffObj_map_one_sub,
    neg_neg]
  exact dualPayoffObj_optBetPlus_eq_klInfPlusUnit (ae_Icc_map_one_sub hP) (by linarith)

/-- Interior first-order optimality condition for `optBetMinus`. -/
theorem optBetMinus_foc_of_mem_Ioo {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm0 : 0 < m) (hmμ : m < ∫ x, x ∂P)
    (hmem : optBetMinus P m ∈ Set.Ioo 0 m⁻¹) :
    ∫ x, (1 + optBetMinus P m * (x - m))⁻¹ ∂P = 1 := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  have hmem' : optBetPlus (P.map (fun t : ℝ ↦ 1 - t)) (1 - m) ∈ Set.Ioo (-(1 - (1 - m))⁻¹) 0 := by
    rw [optBetMinus_def] at hmem; rw [show 1 - (1 - m) = m by ring]
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have h := optBetPlus_foc_of_mem_Ioo (ae_Icc_map_one_sub hP)
    (by rw [integral_map_one_sub hP]; linarith) (by linarith) hmem'
  rw [integral_map measurable_one_sub.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))] at h
  rw [← h, optBetMinus_def]
  congr 1; ext x; congr 1; congr 1; ring

end OptimalBetting

/-! ### 2. Continuity Near the Mean and Lemma 6 (`lemma:small-lambda-star`) -/

section LocalLinearization

private lemma optBetPlus_abs_lt_of_bound {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {η : ℝ} (hη0 : 0 < η)
    (_hη1 : η ≤ 1 / 2) {m : ℝ} (hm_lo : ∫ x, x ∂P ≤ m) (hm_hi : m < 1)
    (hgap : m - ∫ x, x ∂P < η / (1 + η) * Var[id; P]) :
    |optBetPlus P m| ≤ η := by
  rcases eq_or_lt_of_le hm_lo with rfl | hlt
  · rw [optBetPlus_eq_zero_of_le_integral P le_rfl, abs_zero]; exact hη0.le
  · have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
    have hm0 : 0 < m := (integral_mem_Icc hP).1.trans_lt hlt
    have hη_lt_inv : η < (1 - m)⁻¹ :=
      lt_of_le_of_lt (by linarith) ((one_lt_inv₀ h1m).mpr (by linarith))
    have hlam_mem : -η ∈ Set.Ioo (-(1 - m)⁻¹) 0 := ⟨by linarith, by linarith⟩
    have hinv_gt : 1 < ∫ x, (1 + (-η) * (x - m))⁻¹ ∂P := by
      have hpoint : ∀ᵐ x ∂P, 1 + η * (x - m) + η ^ 2 / (1 + η) * (x - m) ^ 2 ≤
          (1 + (-η) * (x - m))⁻¹ := by
        filter_upwards [hP] with x hx
        have hxm := sub_abs_le_one hx ⟨hm0.le, hm_hi.le⟩
        have hprod : |(-η) * (x - m)| ≤ η := by
          rw [abs_mul, abs_neg, abs_of_pos hη0]; exact mul_le_of_le_one_right hη0.le hxm
        have hpos : 0 < 1 + (-η) * (x - m) := by linarith [(abs_le.mp hprod).1]
        rw [inv_one_add_eq hpos.ne']
        have hdiv : η ^ 2 / (1 + η) * (x - m) ^ 2 ≤
            ((-η) * (x - m)) ^ 2 / (1 + (-η) * (x - m)) := by
          rw [div_mul_eq_mul_div, mul_pow, neg_sq]
          exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg η) (sq_nonneg _)) hpos
            (by linarith [(abs_le.mp hprod).2])
        linarith
      obtain ⟨hlhs_int, hlhs_val⟩ := integral_affine_add_sq hP m η (η ^ 2 / (1 + η))
      have hint_le := integral_mono_ae hlhs_int
        (integrable_inv_one_add hP hm_hi ⟨hlam_mem.1, hlam_mem.2.le⟩) hpoint
      rw [hlhs_val] at hint_le
      have h1_lt : 1 < 1 + η * (∫ x, x ∂P - m) + η ^ 2 / (1 + η) * Var[id; P] := by
        have hpos2 : 0 < η * (η / (1 + η) * Var[id; P] - (m - ∫ x, x ∂P)) :=
          mul_pos hη0 (sub_pos.mpr hgap)
        linarith [show η * (∫ x, x ∂P - m) + η ^ 2 / (1 + η) * Var[id; P] =
          η * (η / (1 + η) * Var[id; P] - (m - ∫ x, x ∂P)) by ring]
      have hsq_nn : 0 ≤ η ^ 2 / (1 + η) * (∫ x, x ∂P - m) ^ 2 := by positivity
      linarith
    obtain ⟨lamStar, hlamStar, hroot⟩ := exists_root_of_inv_gt_one hP hlt hm_hi hlam_mem hinv_gt
    have hIoo : lamStar ∈ Set.Ioo (-(1 - m)⁻¹) 0 := ⟨hlam_mem.1.trans hlamStar.1, hlamStar.2⟩
    rw [(optBetPlus_mem_Ioo_of_exists_root hP hlt hm_hi hIoo hroot).2, abs_of_neg hlamStar.2]
    linarith [hlamStar.1]

/-- Right-sided continuity of `optBetPlus P` at `μ = ∫ x, x ∂P` when `0 < Var[id; P]`. -/
theorem tendsto_optBetPlus_nhdsWithin_Ioi {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P]) :
    Tendsto (optBetPlus P) (𝓝[>] (∫ x, x ∂P)) (𝓝 0) := by
  have hμ1 := integral_lt_one_of_var_pos hP hvar
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  set η := min (δ / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  refine ⟨min (1 - ∫ x, x ∂P) (η / (1 + η) * Var[id; P]),
    lt_min (sub_pos.mpr hμ1) (by positivity), fun m hm_gt hm_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hm_gt)] at hm_dist
  rw [Real.dist_eq, sub_zero]
  exact (optBetPlus_abs_lt_of_bound hP hη0 (min_le_right _ _) hm_gt.le
    (by linarith [min_le_left (1 - ∫ x, x ∂P) (η / (1 + η) * Var[id; P])])
    (hm_dist.trans_le (min_le_right _ _))).trans_lt
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))

/-- Continuity within `[μ, ∞)` of `optBetPlus P` at `μ = ∫ x, x ∂P` when `0 < Var[id; P]`. -/
theorem continuousWithinAt_optBetPlus_integral {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P]) :
    ContinuousWithinAt (optBetPlus P) (Set.Ici (∫ x, x ∂P)) (∫ x, x ∂P) := by
  rw [Metric.continuousWithinAt_iff, optBetPlus_eq_zero_of_le_integral P le_rfl]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_optBetPlus_nhdsWithin_Ioi hP hvar) ε hε
  refine ⟨δ, hδ, fun m hm hdist ↦ ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hm) with rfl | hlt
  · simpa [optBetPlus_eq_zero_of_le_integral P le_rfl] using hε
  · exact hball hlt hdist

/-- Existence of a right neighborhood `[μ, μ + ε]` inside `[0, 1)` on which
`|optBetPlus P m| ≤ δ`. -/
theorem exists_pos_forall_abs_optBetPlus_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∫ x, x ∂P + ε < 1 ∧
      ∀ m ∈ Set.Icc (∫ x, x ∂P) (∫ x, x ∂P + ε), |optBetPlus P m| ≤ δ := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_optBetPlus_integral hP hvar) δ hδ
  have hμ1 := integral_lt_one_of_var_pos hP hvar
  set ε := min ((1 - ∫ x, x ∂P) / 2) (r / 2)
  refine ⟨ε, lt_min (by linarith) (by linarith),
    by linarith [min_le_left ((1 - ∫ x, x ∂P) / 2) (r / 2)], fun m hm ↦ ?_⟩
  have hdist : dist m (∫ x, x ∂P) < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm.1)]
    linarith [hm.2, min_le_right ((1 - ∫ x, x ∂P) / 2) (r / 2)]
  have hlt := hball hm.1 hdist
  rw [optBetPlus_eq_zero_of_le_integral P le_rfl, Real.dist_eq, sub_zero] at hlt
  exact hlt.le

/-- Left-sided continuity of `optBetMinus P` at `μ = ∫ x, x ∂P` when `0 < Var[id; P]`. -/
theorem tendsto_optBetMinus_nhdsWithin_Iio {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P]) :
    Tendsto (optBetMinus P) (𝓝[<] (∫ x, x ∂P)) (𝓝 0) := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  have hvar' : 0 < Var[id; P.map (fun t : ℝ ↦ 1 - t)] := (variance_map_one_sub hP).symm ▸ hvar
  have htend := (tendsto_optBetPlus_nhdsWithin_Ioi (ae_Icc_map_one_sub hP) hvar').neg
  rw [neg_zero, integral_map_one_sub hP] at htend
  have hmap : Tendsto (fun m : ℝ ↦ 1 - m) (𝓝[<] (∫ x, x ∂P)) (𝓝[>] (1 - ∫ x, x ∂P)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.sub continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hm ↦
          show 1 - ∫ x, x ∂P < 1 - _ by linarith [Set.mem_Iio.mp hm]⟩
  exact (htend.comp hmap).congr fun _ ↦ rfl

/-- Existence of a left neighborhood `[μ - ε, μ]` inside `(0, 1]` on which
`|optBetMinus P m| ≤ δ`. -/
theorem exists_pos_forall_abs_optBetMinus_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hvar : 0 < Var[id; P]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, 0 < ∫ x, x ∂P - ε ∧
      ∀ m ∈ Set.Icc (∫ x, x ∂P - ε) (∫ x, x ∂P), |optBetMinus P m| ≤ δ := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  have hvar' : 0 < Var[id; P.map (fun t : ℝ ↦ 1 - t)] := (variance_map_one_sub hP).symm ▸ hvar
  obtain ⟨ε, hε, hlt1, hbd⟩ :=
    exists_pos_forall_abs_optBetPlus_le (ae_Icc_map_one_sub hP) hvar' hδ
  rw [integral_map_one_sub hP] at hlt1 hbd
  refine ⟨ε, hε, by linarith, fun m hm ↦ ?_⟩
  rw [optBetMinus_def, abs_neg]
  exact hbd (1 - m) ⟨by linarith [hm.2], by linarith [hm.1]⟩

/-- Sharp local linearization bounds for `optBetPlus` (factors `1 - δ` and `1 + δ`). -/
theorem abs_optBetPlus_bounds_sharp {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {δ m : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm : m ∈ Set.Ioo (∫ x, x ∂P) 1) (hlam : |optBetPlus P m| ≤ δ) :
    |∫ x, x ∂P - m| * (1 - δ) / (Var[id; P] + (∫ x, x ∂P - m) ^ 2) ≤ |optBetPlus P m| ∧
      |optBetPlus P m| ≤ |∫ x, x ∂P - m| * (1 + δ) / (Var[id; P] + (∫ x, x ∂P - m) ^ 2) := by
  have hμ := integral_mem_Icc hP
  have hmem := optBetPlus_mem_Ioo_of_abs_lt_one hm.1 hm.2 hμ.1 (hlam.trans_lt hδ.2)
  have hfoc := optBetPlus_foc_of_mem_Ioo hP hm.1 hm.2 hmem
  set lam := optBetPlus P m
  set Δ := ∫ x, x ∂P - m
  have hδ1 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hδ2 : 0 < 1 + δ := by linarith [hδ.1]
  have hprod : ∀ x ∈ Set.Icc (0 : ℝ) 1, |lam * (x - m)| ≤ δ := fun x hx ↦ by
    rw [abs_mul]; exact (mul_le_mul hlam (sub_abs_le_one hx ⟨hμ.1.trans hm.1.le, hm.2.le⟩)
      (abs_nonneg _) hδ.1.le).trans_eq (mul_one δ)
  have hpoint_lo : ∀ᵐ x ∂P, 1 + (-lam) * (x - m) + lam ^ 2 / (1 + δ) * (x - m) ^ 2 ≤
      (1 + lam * (x - m))⁻¹ := by
    filter_upwards [hP] with x hx
    have hbounds := abs_le.mp (hprod x hx)
    have hpos : 0 < 1 + lam * (x - m) := by linarith
    rw [inv_one_add_eq hpos.ne', show 1 - lam * (x - m) = 1 + (-lam) * (x - m) by ring,
      add_le_add_iff_left, div_mul_eq_mul_div, mul_pow]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg lam) (sq_nonneg _)) hpos (by linarith)
  have hpoint_hi : ∀ᵐ x ∂P, (1 + lam * (x - m))⁻¹ ≤
      1 + (-lam) * (x - m) + lam ^ 2 / (1 - δ) * (x - m) ^ 2 := by
    filter_upwards [hP] with x hx
    have hbounds := abs_le.mp (hprod x hx)
    have hpos : 0 < 1 + lam * (x - m) := by linarith
    rw [inv_one_add_eq hpos.ne', show 1 - lam * (x - m) = 1 + (-lam) * (x - m) by ring,
      add_le_add_iff_left, div_mul_eq_mul_div, mul_pow]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg lam) (sq_nonneg _)) hδ1 (by linarith)
  have hinv_int := integrable_inv_one_add hP hm.2 ⟨hmem.1, hmem.2.le⟩
  obtain ⟨hi_lo, hv_lo⟩ := integral_affine_add_sq hP m (-lam) (lam ^ 2 / (1 + δ))
  obtain ⟨hi_hi, hv_hi⟩ := integral_affine_add_sq hP m (-lam) (lam ^ 2 / (1 - δ))
  have hint_lo := integral_mono_ae hi_lo hinv_int hpoint_lo
  have hint_hi := integral_mono_ae hinv_int hi_hi hpoint_hi
  rw [hfoc, hv_lo] at hint_lo; rw [hfoc, hv_hi] at hint_hi
  rw [show ∫ x, x ∂P - m = Δ by rfl] at hint_lo hint_hi
  have hlam_abs : |lam| = -lam := abs_of_neg hmem.2
  have hΔ_abs : |Δ| = -Δ := abs_of_neg (sub_neg.mpr hm.1)
  have hlam_sq : lam ^ 2 = |lam| ^ 2 := by rw [hlam_abs]; ring
  have hlam_Δ : (-lam) * Δ = -(|lam| * |Δ|) := by rw [hlam_abs, hΔ_abs]; ring
  have hden_pos : 0 < Var[id; P] + Δ ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg id P) (sq_pos_iff.mpr (sub_neg.mpr hm.1).ne)
  have hlam_pos : 0 < |lam| := by rw [hlam_abs]; exact neg_pos.mpr hmem.2
  rw [hlam_sq, hlam_Δ] at hint_lo hint_hi
  have hprod_lo : |lam| * (|lam| / (1 + δ) * (Var[id; P] + Δ ^ 2)) ≤ |lam| * |Δ| := by
    linarith [show |lam| * (|lam| / (1 + δ) * (Var[id; P] + Δ ^ 2)) =
      |lam| ^ 2 / (1 + δ) * (Var[id; P] + Δ ^ 2) by ring]
  have hcancel_lo : |lam| / (1 + δ) * (Var[id; P] + Δ ^ 2) ≤ |Δ| :=
    le_of_mul_le_mul_left hprod_lo hlam_pos
  have hprod_hi : |lam| * |Δ| ≤ |lam| * (|lam| / (1 - δ) * (Var[id; P] + Δ ^ 2)) := by
    linarith [show |lam| * (|lam| / (1 - δ) * (Var[id; P] + Δ ^ 2)) =
      |lam| ^ 2 / (1 - δ) * (Var[id; P] + Δ ^ 2) by ring]
  have hcancel_hi : |Δ| ≤ |lam| / (1 - δ) * (Var[id; P] + Δ ^ 2) :=
    le_of_mul_le_mul_left hprod_hi hlam_pos
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hden_pos]
    calc |Δ| * (1 - δ) ≤ (|lam| / (1 - δ) * (Var[id; P] + Δ ^ 2)) * (1 - δ) :=
          mul_le_mul_of_nonneg_right hcancel_hi hδ1.le
      _ = |lam| * (Var[id; P] + Δ ^ 2) := by field_simp [hδ1.ne']
  · rw [le_div_iff₀ hden_pos]
    calc |lam| * (Var[id; P] + Δ ^ 2) =
          (|lam| / (1 + δ) * (Var[id; P] + Δ ^ 2)) * (1 + δ) := by field_simp [hδ2.ne']
      _ ≤ |Δ| * (1 + δ) := mul_le_mul_of_nonneg_right hcancel_lo hδ2.le

/-- **Lemma 6** (`lemma:small-lambda-star`, right-sided): for `δ ∈ (0, 1)` (in particular
`δ ∈ (0, 0.1]`) and `m ∈ (μ, 1)` with `|optBetPlus P m| ≤ δ`, we have
`|Δ_m| (1 - δ)^2 / (σ^2 + Δ_m^2) ≤ |optBetPlus P m| ≤ |Δ_m| (1 + δ)^2 / (σ^2 + Δ_m^2)`. -/
theorem lemma_small_lambda_star_plus {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {δ m : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm : m ∈ Set.Ioo (∫ x, x ∂P) 1) (hlam : |optBetPlus P m| ≤ δ) :
    |∫ x, x ∂P - m| * (1 - δ) ^ 2 / (Var[id; P] + (∫ x, x ∂P - m) ^ 2) ≤ |optBetPlus P m| ∧
      |optBetPlus P m| ≤
        |∫ x, x ∂P - m| * (1 + δ) ^ 2 / (Var[id; P] + (∫ x, x ∂P - m) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := abs_optBetPlus_bounds_sharp hP hδ hm hlam
  have hden : 0 < Var[id; P] + (∫ x, x ∂P - m) ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg id P) (sq_pos_iff.mpr (by linarith [hm.1]))
  refine ⟨le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [hδ.1, hδ.2]) (abs_nonneg _)) hden.le) hlo,
    hhi.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [hδ.1]) (abs_nonneg _)) hden.le)⟩

/-- **Lemma 6** (`lemma:small-lambda-star`, left-sided): for `δ ∈ (0, 1)` and `m ∈ (0, μ)` with
`|optBetMinus P m| ≤ δ`, we have
`|Δ_m| (1 - δ)^2 / (σ^2 + Δ_m^2) ≤ |optBetMinus P m| ≤ |Δ_m| (1 + δ)^2 / (σ^2 + Δ_m^2)`. -/
theorem lemma_small_lambda_star_minus {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {δ m : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm : m ∈ Set.Ioo (0 : ℝ) (∫ x, x ∂P)) (hlam : |optBetMinus P m| ≤ δ) :
    |∫ x, x ∂P - m| * (1 - δ) ^ 2 / (Var[id; P] + (∫ x, x ∂P - m) ^ 2) ≤ |optBetMinus P m| ∧
      |optBetMinus P m| ≤
        |∫ x, x ∂P - m| * (1 + δ) ^ 2 / (Var[id; P] + (∫ x, x ∂P - m) ^ 2) := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  have hm' : 1 - m ∈ Set.Ioo (∫ x, x ∂P.map (fun t : ℝ ↦ 1 - t)) 1 := by
    rw [integral_map_one_sub hP]; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hlam' : |optBetPlus (P.map (fun t : ℝ ↦ 1 - t)) (1 - m)| ≤ δ := by
    rwa [optBetMinus_def, abs_neg] at hlam
  have h := lemma_small_lambda_star_plus (ae_Icc_map_one_sub hP) hδ hm' hlam'
  rw [integral_map_one_sub hP, variance_map_one_sub hP] at h
  have hsub : 1 - ∫ x, x ∂P - (1 - m) = -(∫ x, x ∂P - m) := by ring
  have hopt : |optBetPlus (P.map (fun t : ℝ ↦ 1 - t)) (1 - m)| = |optBetMinus P m| := by
    rw [optBetMinus_def, abs_neg]
  rw [hsub, abs_neg, neg_sq, hopt] at h
  exact h

end LocalLinearization

end Papers.arxiv_2310_01547
