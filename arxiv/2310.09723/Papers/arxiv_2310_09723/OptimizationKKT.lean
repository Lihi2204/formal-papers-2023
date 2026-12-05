module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A generalization of
   the achievable rate of a MISO system using Bode-Fano wideband matching theory",
   arXiv:2310.09723 (v1), https://arxiv.org/abs/2310.09723v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2310_09723.OptimizationDefs
public import Papers.arxiv_2310_09723.OptimizationConvexity

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bode-Fano KKT Necessity, Sufficiency, Positive Multiplier, and Uniqueness

Karush-Kuhn-Tucker optimality conditions (`Theorem 1` / Appendix C) for the Bode-Fano achievable
rate maximization problem, strictly positive Lagrange multiplier existence, sufficiency of the
waterfilling KKT equations, and a.e. uniqueness of optimal transmission profiles.

## Main declarations

* `BodeFanoProblem.theorem_1_kkt_necessity`: necessity of primal feasibility, dual nonnegativity,
  complementary slackness, and frequency-domain waterfilling stationarity.
* `BodeFanoProblem.exists_pos_multiplier_of_isLagrangianSaddleOn`,
  `BodeFanoProblem.theorem_1_pos_multiplier`: existence of at least one strictly positive Lagrange
  multiplier `0 < μStar i`.
* `BodeFanoProblem.theorem_1_kkt_sufficiency`: global optimality from waterfilling KKT conditions.
* `BodeFanoProblem.isOptimal_ae_eq`: a.e. uniqueness of optimal transmission where `0 < snrIdeal`.

## Source correspondence

Read against `main_Nitish_TWC_preprint.tex` (`arXiv:2310.09723v1`), Section 3.3, Theorem
`\label{thm: t and mu}` (`(21a)`–`(21c)`), and Appendix C.
-/

public section
noncomputable section

namespace Papers.arxiv_2310_09723

open MeasureTheory Set Filter Topology BigOperators

private lemma strictConcave_logb_one_add_mul {S x y : ℝ} (hS : 0 < S) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hne : x ≠ y) :
    (1 / 2 : ℝ) * Real.logb 2 (1 + S * x) + (1 / 2 : ℝ) * Real.logb 2 (1 + S * y) <
      Real.logb 2 (1 + S * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y)) := by
  have hx1 : 0 < 1 + S * x := by positivity
  have hy1 : 0 < 1 + S * y := by positivity
  have hxy : 1 + S * x ≠ 1 + S * y := fun h ↦ hne (mul_left_cancel₀ hS.ne' (by linarith))
  have hconv := strictConcaveOn_log_Ioi.2 hx1 hy1 hxy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) * (1 + S * x) + (1 / 2 : ℝ) * (1 + S * y) =
      1 + S * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) := by ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [smul_eq_mul] at hconv
  rw [heq] at hconv
  have hdiv := div_lt_div_of_pos_right hconv hlog2
  simp only [Real.logb]
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  exact hdiv

private lemma integrableOn_weighted_log_of_admissible {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hfMin : 0 ≤ P.fMin) (μ : Fin N_BF → ℝ) {U : ℝ → ℝ} (hU : U ∈ P.admissibleSet) :
    IntegrableOn (fun f ↦ (∑ i, μ i * P.xiBF i f) * Real.log (1 / (1 - U f)))
      (Set.Icc P.fMin P.fMax) := by
  have hU_u := P.mem_admissibleSet_iff.mp hU
  have hint : ∀ i, IntegrableOn (fun f ↦ μ i * (P.xiBF i f * Real.log (1 / (1 - U f))))
      (Set.Icc P.fMin P.fMax) := fun i ↦ by
    rw [IntegrableOn, ← P.restrict_Ioi_inter_Icc_eq hfMin]
    exact ((hU_u.2.2.2.2 i).mono_set inter_subset_left).const_mul (μ i)
  have hsum : IntegrableOn
      (fun f ↦ ∑ i, μ i * (P.xiBF i f * Real.log (1 / (1 - U f))))
      (Set.Icc P.fMin P.fMax) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint i
  refine hsum.congr_fun (fun f _ ↦ ?_) measurableSet_Icc
  simp [Finset.sum_mul, mul_assoc]

private lemma sum_mul_bodeFanoConstraint_eq {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hfMin : 0 ≤ P.fMin) (μ : Fin N_BF → ℝ) {U : ℝ → ℝ} (hU : U ∈ P.admissibleSet) :
    ∑ i, μ i * (P.bodeFanoIntegral U i - P.bBF i) =
      (∫ f in Set.Icc P.fMin P.fMax,
        (∑ i, μ i * P.xiBF i f) * Real.log (1 / (1 - U f))) - ∑ i, μ i * P.bBF i := by
  have hU_u := P.mem_admissibleSet_iff.mp hU
  have hint : ∀ i, IntegrableOn (fun f ↦ μ i * (P.xiBF i f * Real.log (1 / (1 - U f))))
      (Set.Icc P.fMin P.fMax) := fun i ↦ by
    rw [IntegrableOn, ← P.restrict_Ioi_inter_Icc_eq hfMin]
    exact ((hU_u.2.2.2.2 i).mono_set inter_subset_left).const_mul (μ i)
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  have h_int_sum : ∑ i, μ i * P.bodeFanoIntegral U i =
      ∫ f in Set.Icc P.fMin P.fMax,
        ∑ i, μ i * (P.xiBF i f * Real.log (1 / (1 - U f))) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [P.bodeFanoIntegral_eq_Icc hfMin hU i, integral_const_mul]
  rw [h_int_sum]
  refine setIntegral_congr_fun measurableSet_Icc fun f _ ↦ ?_
  simp [Finset.sum_mul, mul_assoc]

private lemma kkt_conditions_of_isLagrangianSaddleOn {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hfMin : 0 ≤ P.fMin) (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f)
    (hxi_int : ∀ i, IntegrableOn (P.xiBF i) (Set.Icc P.fMin P.fMax))
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    {TStar : ℝ → ℝ} {μStar : Fin N_BF → ℝ}
    (hsad : TauCeti.IsLagrangianSaddleOn P.admissibleSet (fun T ↦ -P.achievableRate T)
      (fun i T ↦ P.bodeFanoConstraint T i) TStar μStar) :
    (∀ i, 0 ≤ μStar i) ∧
      (∀ i, P.bodeFanoConstraint TStar i ≤ 0) ∧
      (∀ i, μStar i * P.bodeFanoConstraint TStar i = 0) ∧
      (∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)),
        0 < ∑ i, μStar i * P.xiBF i f → TStar f = P.optimalTransmission μStar f) := by
  obtain ⟨hfeas, hμ_nn, hcompl, hlag_min⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  rw [TauCeti.mem_ineqFeasibleSet_iff] at hfeas
  refine ⟨hμ_nn, hfeas.2, hcompl, ?_⟩
  let M : ℝ → ℝ := fun f ↦ ∑ i, μStar i * P.xiBF i f
  have hS_aem : AEMeasurable P.snrIdeal (volume.restrict (Set.Icc P.fMin P.fMax)) :=
    P.aemeasurable_snrIdeal_of_integrableOn hsnr_nn hsnr_int
  have hM_int : IntegrableOn M (Set.Icc P.fMin P.fMax) :=
    integrable_finsetSum _ fun i _ ↦ (hxi_int i).const_mul (μStar i)
  have hM_aem : AEMeasurable M (volume.restrict (Set.Icc P.fMin P.fMax)) :=
    hM_int.aestronglyMeasurable.aemeasurable
  let S_m : ℝ → ℝ := hS_aem.mk P.snrIdeal
  let M_m : ℝ → ℝ := hM_aem.mk M
  have hS_ae : P.snrIdeal =ᵐ[volume.restrict (Set.Icc P.fMin P.fMax)] S_m := hS_aem.ae_eq_mk
  have hM_ae : M =ᵐ[volume.restrict (Set.Icc P.fMin P.fMax)] M_m := hM_aem.ae_eq_mk
  have hTStar_adm : TStar ∈ P.admissibleSet := hfeas.1
  have hTStar_u := P.mem_admissibleSet_iff.mp hTStar_adm
  have h_slice : ∀ n : ℕ, ∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)),
      0 < M f → TStar f ≤ 1 - (1 : ℝ) / (n + 2) →
        waterfillingCoeff (P.snrIdeal f) (M f) ≤ 1 - (1 : ℝ) / (n + 2) →
        TStar f = waterfillingCoeff (P.snrIdeal f) (M f) := by
    intro n
    let δ : ℝ := (1 : ℝ) / (n + 2)
    have hδ_pos : 0 < δ := by positivity
    let Tn : ℝ → ℝ := fun f ↦
      if f ∈ Set.Icc P.fMin P.fMax ∧ 0 < M_m f ∧ TStar f ≤ 1 - δ ∧
          waterfillingCoeff (S_m f) (M_m f) ≤ 1 - δ then
        waterfillingCoeff (S_m f) (M_m f)
      else TStar f
    have hwf_meas : Measurable (fun f ↦ waterfillingCoeff (S_m f) (M_m f)) := by
      have hmS : Measurable S_m := hS_aem.measurable_mk
      have hmM : Measurable M_m := hM_aem.measurable_mk
      simp only [waterfillingCoeff_def]
      refine Measurable.ite (hmS measurableSet_Iic) measurable_const ?_
      exact measurable_const.max
        ((measurable_const.sub ((hmM.const_mul _).div hmS)).div
          (measurable_const.add (hmM.const_mul _)))
    have hcond_meas : MeasurableSet {f | f ∈ Set.Icc P.fMin P.fMax ∧ 0 < M_m f ∧
        TStar f ≤ 1 - δ ∧ waterfillingCoeff (S_m f) (M_m f) ≤ 1 - δ} :=
      measurableSet_Icc.inter ((hM_aem.measurable_mk measurableSet_Ioi).inter
        ((hTStar_u.1 measurableSet_Iic).inter (hwf_meas measurableSet_Iic)))
    have hTn_meas : Measurable Tn := Measurable.ite hcond_meas hwf_meas hTStar_u.1
    have hTn_adm : Tn ∈ P.admissibleSet := by
      refine P.mem_admissibleSet_iff.mpr ⟨hTn_meas, fun f ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_,
        fun i ↦ ?_⟩
      · dsimp only [Tn]
        split_ifs
        · exact waterfillingCoeff_nonneg _ _
        · exact hTStar_u.2.1 f
      · dsimp only [Tn]
        split_ifs with h
        · exact h.2.2.2.trans_lt (by linarith)
        · exact hTStar_u.2.2.1 f
      · dsimp only [Tn]
        simp only [hf, false_and, ↓reduceIte]
        exact hTStar_u.2.2.2.1 f hf
      · let gn : ℝ → ℝ := fun f ↦ P.xiBF i f * Real.log (1 / (1 - Tn f))
        let gStar : ℝ → ℝ := fun f ↦ P.xiBF i f * Real.log (1 / (1 - TStar f))
        let bound : ℝ → ℝ := fun f ↦
          gStar f + (Set.Icc P.fMin P.fMax).indicator (fun x ↦ P.xiBF i x * Real.log (1 / δ)) f
        have hgn_aem : AEStronglyMeasurable gn (volume.restrict (Set.Ioi 0)) := by
          have h_in : AEStronglyMeasurable gn
              (volume.restrict (Set.Ioi 0 ∩ Set.Icc P.fMin P.fMax)) := by
            have hxi_i : AEStronglyMeasurable (P.xiBF i)
                (volume.restrict (Set.Ioi 0 ∩ Set.Icc P.fMin P.fMax)) :=
              (hxi_int i).aestronglyMeasurable.mono_measure
                (Measure.restrict_mono inter_subset_right le_rfl)
            have hlog_m : Measurable (fun f ↦ Real.log (1 / (1 - Tn f))) :=
              Real.measurable_log.comp (measurable_const.div (measurable_const.sub hTn_meas))
            exact (hxi_i.aemeasurable.mul hlog_m.aemeasurable).aestronglyMeasurable
          have h_out : AEStronglyMeasurable gn
              (volume.restrict (Set.Ioi 0 \ Set.Icc P.fMin P.fMax)) := by
            refine aestronglyMeasurable_zero.congr ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioi.diff measurableSet_Icc)] with f hf
            have h0 : Tn f = 0 := by
              dsimp only [Tn]
              simp only [hf.2, false_and, ↓reduceIte]
              exact hTStar_u.2.2.2.1 f hf.2
            simp [gn, h0]
          have hdecomp : volume.restrict (Set.Ioi (0 : ℝ)) =
              volume.restrict (Set.Ioi 0 ∩ Set.Icc P.fMin P.fMax) +
              volume.restrict (Set.Ioi 0 \ Set.Icc P.fMin P.fMax) := by
            rw [← Measure.restrict_union]
            · congr 1
              ext x
              simp
            · exact disjoint_sdiff_self_right.mono_left inter_subset_right
            · exact measurableSet_Ioi.diff measurableSet_Icc
          rw [hdecomp]
          exact h_in.add_measure h_out
        have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
          refine (hTStar_u.2.2.2.2 i).add ?_
          rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
            Measure.restrict_restrict measurableSet_Icc, inter_comm]
          exact IntegrableOn.mono_set ((hxi_int i).mul_const (Real.log (1 / δ))) inter_subset_right
        refine hbound_int.mono' hgn_aem ?_
        filter_upwards with f
        have hTn_nn : 0 ≤ Tn f := by
          dsimp only [Tn]; split_ifs; exacts [waterfillingCoeff_nonneg _ _, hTStar_u.2.1 f]
        have hTn_lt1 : Tn f < 1 := by
          dsimp only [Tn]
          split_ifs with h
          · exact h.2.2.2.trans_lt (by linarith)
          · exact hTStar_u.2.2.1 f
        have hgn_nn : 0 ≤ gn f := mul_nonneg (hxi_nn i f)
          (Real.log_nonneg (one_le_one_div (by linarith) (by linarith)))
        have hgStar_nn : 0 ≤ gStar f := mul_nonneg (hxi_nn i f)
          (Real.log_nonneg (one_le_one_div (by linarith [hTStar_u.2.2.1 f])
            (by linarith [hTStar_u.2.1 f])))
        rw [Real.norm_of_nonneg hgn_nn]
        dsimp only [gn, bound, Tn]
        split_ifs with h
        · have hlog_le : Real.log (1 / (1 - waterfillingCoeff (S_m f) (M_m f))) ≤
              Real.log (1 / δ) :=
            Real.log_le_log (one_div_pos.mpr (by linarith [h.2.2.2]))
              (one_div_le_one_div_of_le hδ_pos (by linarith [h.2.2.2]))
          have h1 : P.xiBF i f * Real.log (1 / (1 - waterfillingCoeff (S_m f) (M_m f))) ≤
              P.xiBF i f * Real.log (1 / δ) := mul_le_mul_of_nonneg_left hlog_le (hxi_nn i f)
          rw [Set.indicator_of_mem h.1]
          linarith
        · have hind_nn : 0 ≤ (Set.Icc P.fMin P.fMax).indicator
              (fun x ↦ P.xiBF i x * Real.log (1 / δ)) f := by
            by_cases hf : f ∈ Set.Icc P.fMin P.fMax
            · rw [Set.indicator_of_mem hf]
              have hδ1 : 1 ≤ 1 / δ := by
                have hle1 : δ ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
                exact (one_le_div hδ_pos).mpr hle1
              exact mul_nonneg (hxi_nn i f) (Real.log_nonneg hδ1)
            · rw [Set.indicator_of_notMem hf]
          linarith
    have hlag := hlag_min Tn hTn_adm
    simp only [TauCeti.ineqLagrangian_def, BodeFanoProblem.bodeFanoConstraint_def] at hlag
    rw [sum_mul_bodeFanoConstraint_eq P hfMin μStar hTStar_adm,
      sum_mul_bodeFanoConstraint_eq P hfMin μStar hTn_adm] at hlag
    have hRStar_int := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hTStar_adm
    have hRn_int := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hTn_adm
    have hMStar_int : IntegrableOn (fun f ↦ M f * Real.log (1 / (1 - TStar f)))
        (Set.Icc P.fMin P.fMax) :=
      integrableOn_weighted_log_of_admissible P hfMin μStar hTStar_adm
    have hMn_int : IntegrableOn (fun f ↦ M f * Real.log (1 / (1 - Tn f)))
        (Set.Icc P.fMin P.fMax) :=
      integrableOn_weighted_log_of_admissible P hfMin μStar hTn_adm
    let Φ : ℝ → ℝ → ℝ := fun f t ↦
      Real.logb 2 (1 + P.snrIdeal f * t) - M f * Real.log (1 / (1 - t))
    have hdiff_le : ∫ f in Set.Icc P.fMin P.fMax, (Φ f (Tn f) - Φ f (TStar f)) ≤ 0 := by
      have hsub : ∫ f in Set.Icc P.fMin P.fMax, (Φ f (Tn f) - Φ f (TStar f)) =
          (∫ f in Set.Icc P.fMin P.fMax, Φ f (Tn f)) -
            (∫ f in Set.Icc P.fMin P.fMax, Φ f (TStar f)) := by
        simpa only [Φ, Pi.sub_apply] using
          integral_sub (hRn_int.sub hMn_int) (hRStar_int.sub hMStar_int)
      have hsub1 : ∫ f in Set.Icc P.fMin P.fMax, Φ f (Tn f) =
          P.achievableRate Tn -
            ∫ f in Set.Icc P.fMin P.fMax, M f * Real.log (1 / (1 - Tn f)) := by
        simpa only [Φ, Pi.sub_apply, BodeFanoProblem.achievableRate_def] using
          integral_sub hRn_int hMn_int
      have hsub2 : ∫ f in Set.Icc P.fMin P.fMax, Φ f (TStar f) =
          P.achievableRate TStar -
            ∫ f in Set.Icc P.fMin P.fMax, M f * Real.log (1 / (1 - TStar f)) := by
        simpa only [Φ, Pi.sub_apply, BodeFanoProblem.achievableRate_def] using
          integral_sub hRStar_int hMStar_int
      rw [hsub, hsub1, hsub2]
      linarith
    have h_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Icc P.fMin P.fMax)]
        (fun f ↦ Φ f (Tn f) - Φ f (TStar f)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hS_ae, hM_ae] with f hf hSf hMf
      dsimp only [Tn]
      split_ifs with h
      · rw [← hSf, ← hMf]
        exact sub_nonneg.mpr (pointwise_lagrangian_max (hsnr_nn f hf) (by linarith [h.2.1])
          (Or.inl (by linarith [h.2.1])) ⟨hTStar_u.2.1 f, hTStar_u.2.2.1 f⟩)
      · simp only [Φ, Pi.zero_apply, sub_self, le_refl]
    have h_int_eq0 : ∫ f in Set.Icc P.fMin P.fMax, (Φ f (Tn f) - Φ f (TStar f)) = 0 :=
      le_antisymm hdiff_le (integral_nonneg_of_ae h_ae_nn)
    have h_ae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae h_ae_nn
      ((hRn_int.sub hMn_int).sub (hRStar_int.sub hMStar_int))).mp h_int_eq0
    filter_upwards [ae_restrict_mem measurableSet_Icc, hS_ae, hM_ae, h_ae_zero]
      with f hf hSf hMf h0 hM_pos hT_le hwf_le
    by_contra hne
    have hcond : f ∈ Set.Icc P.fMin P.fMax ∧ 0 < M_m f ∧ TStar f ≤ 1 - δ ∧
        waterfillingCoeff (S_m f) (M_m f) ≤ 1 - δ :=
      ⟨hf, hMf ▸ hM_pos, hT_le, hSf ▸ hMf ▸ hwf_le⟩
    have hTn_eq : Tn f = waterfillingCoeff (P.snrIdeal f) (M f) := by
      dsimp only [Tn]
      split_ifs
      rw [← hSf, ← hMf]
    have hlt := pointwise_lagrangian_strict_max (hsnr_nn f hf) hM_pos
      ⟨hTStar_u.2.1 f, hTStar_u.2.2.1 f⟩ hne
    have h0' : Φ f (Tn f) - Φ f (TStar f) = 0 := h0
    rw [hTn_eq] at h0'
    dsimp only [Φ] at h0' hlt
    linarith
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_all_iff.mpr h_slice]
    with f hf h_all hM_pos
  have hwf_lt1 : waterfillingCoeff (P.snrIdeal f) (M f) < 1 := waterfillingCoeff_lt_one hM_pos
  have hT_lt1 : TStar f < 1 := hTStar_u.2.2.1 f
  have hgap : 0 < min (1 - TStar f) (1 - waterfillingCoeff (P.snrIdeal f) (M f)) :=
    lt_min (sub_pos.mpr hT_lt1) (sub_pos.mpr hwf_lt1)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
  have hinv_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hle1 : TStar f ≤ 1 - (1 : ℝ) / (n + 2) := by
    have : (1 : ℝ) / (n + 2) < 1 - TStar f :=
      lt_of_le_of_lt (by simpa using hinv_le) (lt_of_lt_of_le hn (min_le_left _ _))
    linarith
  have hle2 : waterfillingCoeff (P.snrIdeal f) (M f) ≤ 1 - (1 : ℝ) / (n + 2) := by
    have : (1 : ℝ) / (n + 2) < 1 - waterfillingCoeff (P.snrIdeal f) (M f) :=
      lt_of_le_of_lt (by simpa using hinv_le) (lt_of_lt_of_le hn (min_le_right _ _))
    linarith
  rw [BodeFanoProblem.optimalTransmission_of_mem _ hf]
  exact h_all n hM_pos hle1 hle2

/-- **Theorem 1 Necessity:** Any optimal transmission coefficient
admits dual multipliers `μStar ≥ 0` satisfying primal feasibility `(21c)`, complementary
slackness `(21b)`, and the frequency-domain waterfilling stationarity equation `(21a)`. -/
theorem BodeFanoProblem.theorem_1_kkt_necessity {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hfMin : 0 ≤ P.fMin) (hb_pos : ∀ i, 0 < P.bBF i) (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f)
    (hxi_int : ∀ i, IntegrableOn (P.xiBF i) (Set.Icc P.fMin P.fMax))
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    {TStar : ℝ → ℝ} (hopt : P.IsOptimal TStar) :
    ∃ μStar : Fin N_BF → ℝ, (∀ i, 0 ≤ μStar i) ∧
      (∀ i, P.bodeFanoConstraint TStar i ≤ 0) ∧
      (∀ i, μStar i * P.bodeFanoConstraint TStar i = 0) ∧
      (∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)),
        0 < ∑ i, μStar i * P.xiBF i f → TStar f = P.optimalTransmission μStar f) := by
  obtain ⟨μStar, hsad⟩ := P.exists_isLagrangianSaddleOn hb_pos hxi_nn hsnr_nn hsnr_int hopt
  exact ⟨μStar,
    kkt_conditions_of_isLagrangianSaddleOn P hfMin hxi_nn hxi_int hsnr_nn hsnr_int hsad⟩

/-- At least one Lagrange multiplier `μStar i` is strictly positive whenever the ideal lossless
SNR and some Bode-Fano weight `xiBF i₀` overlap on a set of positive measure in `[fMin, fMax]`. -/
theorem BodeFanoProblem.exists_pos_multiplier_of_isLagrangianSaddleOn {N_BF : ℕ}
    (P : BodeFanoProblem N_BF) (hxi_int : ∀ i, IntegrableOn (P.xiBF i) (Set.Icc P.fMin P.fMax))
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    (hpos : ∃ i₀ : Fin N_BF,
      0 < ∫ f in Set.Icc P.fMin P.fMax, if 0 < P.snrIdeal f then P.xiBF i₀ f else 0)
    {TStar : ℝ → ℝ} {μStar : Fin N_BF → ℝ}
    (hsad : TauCeti.IsLagrangianSaddleOn P.admissibleSet (fun T ↦ -P.achievableRate T)
      (fun i T ↦ P.bodeFanoConstraint T i) TStar μStar) :
    ∃ i : Fin N_BF, 0 < μStar i := by
  by_contra! hall
  obtain ⟨hTStar_feas, hμ_nn, _, hlag_min⟩ :=
    TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  rw [TauCeti.mem_ineqFeasibleSet_iff] at hTStar_feas
  have hTStar : TStar ∈ P.admissibleSet := hTStar_feas.1
  have hμ0 : μStar = 0 := funext fun i ↦ le_antisymm (hall i) (hμ_nn i)
  have h_le_ideal : ∀ T ∈ P.admissibleSet, P.achievableRate T ≤ P.achievableRate TStar := by
    intro T hT
    have h := hlag_min T hT
    simp only [hμ0, TauCeti.ineqLagrangian_zero_right] at h
    linarith
  let Tseq : ℕ → ℝ → ℝ := fun n f ↦
    if f ∈ Set.Icc P.fMin P.fMax then 1 - (1 : ℝ) / ((n : ℝ) + 2) else 0
  have hTseq_adm : ∀ n : ℕ, Tseq n ∈ P.admissibleSet := by
    intro n
    let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 2)
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
    refine P.mem_admissibleSet_iff.mpr
      ⟨Measurable.ite measurableSet_Icc measurable_const measurable_const, fun f ↦ ?_,
      fun f ↦ ?_, fun f hf ↦ by simp only [Tseq, hf, ↓reduceIte], fun i ↦ ?_⟩
    · dsimp only [Tseq]; split_ifs <;> linarith
    · dsimp only [Tseq]; split_ifs <;> linarith
    · have heq : (fun f ↦ P.xiBF i f * Real.log (1 / (1 - Tseq n f))) =
          (Set.Icc P.fMin P.fMax).indicator (fun f ↦ P.xiBF i f * Real.log (1 / ε)) := by
        ext f
        by_cases hf : f ∈ Set.Icc P.fMin P.fMax
        · simp only [Set.indicator_of_mem hf, Tseq, hf, ↓reduceIte, ε]
          congr 2
          ring
        · simp only [Set.indicator_of_notMem hf, Tseq, hf, ↓reduceIte, sub_zero, div_one,
            Real.log_one, mul_zero]
      rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Icc, inter_comm]
      exact IntegrableOn.mono_set ((hxi_int i).mul_const (Real.log (1 / ε))) inter_subset_right
  have h_tendsto : Tendsto (fun n : ℕ ↦ P.achievableRate (Tseq n)) atTop
      (𝓝 (∫ f in Set.Icc P.fMin P.fMax, Real.logb 2 (1 + P.snrIdeal f))) := by
    let F : ℕ → ℝ → ℝ := fun n f ↦ Real.logb 2 (1 + P.snrIdeal f * Tseq n f)
    simp only [BodeFanoProblem.achievableRate_def]
    refine tendsto_integral_of_dominated_convergence
      (fun f ↦ Real.logb 2 (1 + P.snrIdeal f))
      (fun n ↦
        (P.integrableOn_logb_of_admissible hsnr_nn hsnr_int (hTseq_adm n)).aestronglyMeasurable)
      hsnr_int (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with f hf
      have hS : 0 ≤ P.snrIdeal f := hsnr_nn f hf
      have hTseq_u := P.mem_admissibleSet_iff.mp (hTseq_adm n)
      have hnn := hTseq_u.2.1 f
      have hlt1 := hTseq_u.2.2.1 f
      have hlog_nn : 0 ≤ F n f := Real.logb_nonneg one_lt_two (by nlinarith)
      rw [Real.norm_of_nonneg hlog_nn]
      exact Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith [hlt1.le])
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with f hf
      have h_eps : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h_eq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
              fun n : ℕ ↦ 1 / ((↑(n + 1) : ℝ) + 1) := by
            ext n; push_cast; ring
          rw [h_eq]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h_inner : Tendsto (fun n : ℕ ↦ 1 + P.snrIdeal f * Tseq n f) atTop
          (𝓝 (1 + P.snrIdeal f)) := by
        have h_eq : (fun n : ℕ ↦ 1 + P.snrIdeal f * Tseq n f) =
            fun n : ℕ ↦ 1 + P.snrIdeal f * (1 - 1 / ((n : ℝ) + 2)) := by
          ext n; simp only [Tseq, hf, ↓reduceIte]
        rw [h_eq]
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h_eps)
      have hpos_lim : 0 < 1 + P.snrIdeal f := by linarith [hsnr_nn f hf]
      exact ((Real.continuousAt_log hpos_lim.ne').div_const (Real.log 2)).tendsto.comp h_inner
  have hid_le : ∫ f in Set.Icc P.fMin P.fMax, Real.logb 2 (1 + P.snrIdeal f) ≤
      P.achievableRate TStar :=
    le_of_tendsto h_tendsto (Eventually.of_forall fun n ↦ h_le_ideal (Tseq n) (hTseq_adm n))
  have hlt := P.achievableRate_lt_ideal hsnr_nn hsnr_int hpos hTStar
  linarith

/-- Combined Theorem 1 KKT necessity with strictly positive multiplier witness
(Appendix C, lines 2152–2153). -/
theorem BodeFanoProblem.theorem_1_pos_multiplier {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hfMin : 0 ≤ P.fMin) (hb_pos : ∀ i, 0 < P.bBF i) (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f)
    (hxi_int : ∀ i, IntegrableOn (P.xiBF i) (Set.Icc P.fMin P.fMax))
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    (hpos : ∃ i₀ : Fin N_BF,
      0 < ∫ f in Set.Icc P.fMin P.fMax, if 0 < P.snrIdeal f then P.xiBF i₀ f else 0)
    {TStar : ℝ → ℝ} (hopt : P.IsOptimal TStar) :
    ∃ μStar : Fin N_BF → ℝ, (∀ i, 0 ≤ μStar i) ∧ (∃ i, 0 < μStar i) ∧
      (∀ i, P.bodeFanoConstraint TStar i ≤ 0) ∧
      (∀ i, μStar i * P.bodeFanoConstraint TStar i = 0) ∧
      (∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)),
        0 < ∑ i, μStar i * P.xiBF i f → TStar f = P.optimalTransmission μStar f) := by
  obtain ⟨μStar, hsad⟩ := P.exists_isLagrangianSaddleOn hb_pos hxi_nn hsnr_nn hsnr_int hopt
  have hpos_mu := P.exists_pos_multiplier_of_isLagrangianSaddleOn hxi_int hsnr_nn hsnr_int hpos hsad
  obtain ⟨h1, h2, h3, h4⟩ :=
    kkt_conditions_of_isLagrangianSaddleOn P hfMin hxi_nn hxi_int hsnr_nn hsnr_int hsad
  exact ⟨μStar, h1, hpos_mu, h2, h3, h4⟩

/-- **Theorem 1 Sufficiency:** Any admissible `TStar` satisfying primal
feasibility, dual nonnegativity, complementary slackness, and a.e. in-band waterfilling
stationarity is globally optimal. -/
theorem BodeFanoProblem.theorem_1_kkt_sufficiency {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hfMin : 0 ≤ P.fMin) (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f)
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    {TStar : ℝ → ℝ} {μStar : Fin N_BF → ℝ}
    (hT_adm : TStar ∈ P.admissibleSet) (hμ_nn : ∀ i, 0 ≤ μStar i)
    (hfeas : ∀ i, P.bodeFanoConstraint TStar i ≤ 0)
    (hcompl : ∀ i, μStar i * P.bodeFanoConstraint TStar i = 0)
    (hstat : ∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)),
      TStar f = P.optimalTransmission μStar f) :
    P.IsOptimal TStar := by
  have hTStar_u := P.mem_admissibleSet_iff.mp hT_adm
  have hsad : TauCeti.IsLagrangianSaddleOn P.admissibleSet (fun T ↦ -P.achievableRate T)
      (fun i T ↦ P.bodeFanoConstraint T i) TStar μStar := by
    refine TauCeti.isLagrangianSaddleOn_iff_feasible_compl.2
      ⟨TauCeti.mem_ineqFeasibleSet_iff.2 ⟨hT_adm, hfeas⟩, hμ_nn, hcompl, fun T hT ↦ ?_⟩
    have hT_u := P.mem_admissibleSet_iff.mp hT
    let M : ℝ → ℝ := fun f ↦ ∑ i, μStar i * P.xiBF i f
    have hRStar_int := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hT_adm
    have hRT_int := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hT
    have hMStar_int : IntegrableOn (fun f ↦ M f * Real.log (1 / (1 - TStar f)))
        (Set.Icc P.fMin P.fMax) :=
      integrableOn_weighted_log_of_admissible P hfMin μStar hT_adm
    have hMT_int : IntegrableOn (fun f ↦ M f * Real.log (1 / (1 - T f)))
        (Set.Icc P.fMin P.fMax) :=
      integrableOn_weighted_log_of_admissible P hfMin μStar hT
    have h_ae_le : ∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)),
        Real.logb 2 (1 + P.snrIdeal f * T f) - M f * Real.log (1 / (1 - T f)) ≤
          Real.logb 2 (1 + P.snrIdeal f * TStar f) - M f * Real.log (1 / (1 - TStar f)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hstat] with f hf hTStar_eq
      have hM_nn : 0 ≤ M f := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (hxi_nn i f)
      have hS_nn : 0 ≤ P.snrIdeal f := hsnr_nn f hf
      have hwf_eq : TStar f = waterfillingCoeff (P.snrIdeal f) (M f) := by
        simpa [BodeFanoProblem.optimalTransmission_of_mem _ hf, M] using hTStar_eq
      have hMS : 0 < M f ∨ P.snrIdeal f ≤ 0 := by
        by_cases hMpos : 0 < M f
        · exact Or.inl hMpos
        · right
          have hM0 : M f = 0 := le_antisymm (not_lt.mp hMpos) hM_nn
          by_contra! hSpos
          have hwf1 : waterfillingCoeff (P.snrIdeal f) (M f) = 1 := by
            simp [waterfillingCoeff_of_pos hSpos, hM0]
          have h1 := hTStar_u.2.2.1 f
          linarith [hwf_eq, hwf1]
      rw [hwf_eq]
      exact pointwise_lagrangian_max hS_nn hM_nn hMS ⟨hT_u.2.1 f, hT_u.2.2.1 f⟩
    have hint_le := integral_mono_ae (hRT_int.sub hMT_int) (hRStar_int.sub hMStar_int) h_ae_le
    have hsubT : ∫ f in Set.Icc P.fMin P.fMax,
        (Real.logb 2 (1 + P.snrIdeal f * T f) - M f * Real.log (1 / (1 - T f))) =
        P.achievableRate T - ∫ f in Set.Icc P.fMin P.fMax, M f * Real.log (1 / (1 - T f)) := by
      simpa only [Pi.sub_apply, BodeFanoProblem.achievableRate_def] using
        integral_sub hRT_int hMT_int
    have hsubS : ∫ f in Set.Icc P.fMin P.fMax,
        (Real.logb 2 (1 + P.snrIdeal f * TStar f) - M f * Real.log (1 / (1 - TStar f))) =
        P.achievableRate TStar -
          ∫ f in Set.Icc P.fMin P.fMax, M f * Real.log (1 / (1 - TStar f)) := by
      simpa only [Pi.sub_apply, BodeFanoProblem.achievableRate_def] using
        integral_sub hRStar_int hMStar_int
    simp only [Pi.sub_apply] at hint_le
    rw [hsubT, hsubS] at hint_le
    simp only [TauCeti.ineqLagrangian_def, BodeFanoProblem.bodeFanoConstraint_def]
    rw [sum_mul_bodeFanoConstraint_eq P hfMin μStar hT_adm,
      sum_mul_bodeFanoConstraint_eq P hfMin μStar hT]
    linarith
  have hmin := TauCeti.isMinOn_of_isLagrangianSaddleOn hsad
  exact (P.isOptimal_iff_isMinOn).2 ⟨(P.isFeasible_iff).2 ⟨hT_adm, hfeas⟩, hmin⟩

/-- **A.e. uniqueness of optimal transmission:** Any two optimal policies agree a.e. on the
region of `[fMin, fMax]` where `0 < snrIdeal f`. -/
theorem BodeFanoProblem.isOptimal_ae_eq {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (hxi_nn : ∀ i f, 0 ≤ P.xiBF i f)
    (hsnr_nn : ∀ f ∈ Set.Icc P.fMin P.fMax, 0 ≤ P.snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax))
    {T₁ T₂ : ℝ → ℝ} (hopt₁ : P.IsOptimal T₁) (hopt₂ : P.IsOptimal T₂) :
    ∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)), 0 < P.snrIdeal f → T₁ f = T₂ f := by
  obtain ⟨h1_feas, h1_max⟩ := (P.isOptimal_def T₁).mp hopt₁
  obtain ⟨h2_feas, h2_max⟩ := (P.isOptimal_def T₂).mp hopt₂
  have h1_feas' : T₁ ∈ TauCeti.ineqFeasibleSet P.admissibleSet
      (fun i T ↦ P.bodeFanoConstraint T i) := (P.isFeasible_def T₁).mp h1_feas
  have h2_feas' : T₂ ∈ TauCeti.ineqFeasibleSet P.admissibleSet
      (fun i T ↦ P.bodeFanoConstraint T i) := (P.isFeasible_def T₂).mp h2_feas
  let Tmid : ℝ → ℝ := (1 / 2 : ℝ) • T₁ + (1 / 2 : ℝ) • T₂
  have hconv_feas : Convex ℝ
      (TauCeti.ineqFeasibleSet P.admissibleSet (fun i T ↦ P.bodeFanoConstraint T i)) :=
    TauCeti.convex_ineqFeasibleSet (P.convex_admissibleSet hxi_nn)
      (fun i ↦ P.convexOn_bodeFanoConstraint hxi_nn i)
  have hmid_feas : P.IsFeasible Tmid := (P.isFeasible_def Tmid).mpr
    (hconv_feas h1_feas' h2_feas' (by norm_num) (by norm_num) (by norm_num))
  have h1_adm : T₁ ∈ P.admissibleSet := ((P.isFeasible_iff).mp h1_feas).1
  have h2_adm : T₂ ∈ P.admissibleSet := ((P.isFeasible_iff).mp h2_feas).1
  have hmid_adm : Tmid ∈ P.admissibleSet := ((P.isFeasible_iff).mp hmid_feas).1
  have h1_u := P.mem_admissibleSet_iff.mp h1_adm
  have h2_u := P.mem_admissibleSet_iff.mp h2_adm
  have hR_eq : P.achievableRate T₁ = P.achievableRate T₂ :=
    le_antisymm (h2_max T₁ h1_feas) (h1_max T₂ h2_feas)
  have hR_mid : P.achievableRate Tmid ≤
      (1 / 2 : ℝ) * P.achievableRate T₁ + (1 / 2 : ℝ) * P.achievableRate T₂ := by
    have h1 := h1_max Tmid hmid_feas
    linarith
  have hi1 := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int h1_adm
  have hi2 := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int h2_adm
  have him := P.integrableOn_logb_of_admissible hsnr_nn hsnr_int hmid_adm
  let Δ : ℝ → ℝ := fun f ↦
    Real.logb 2 (1 + P.snrIdeal f * Tmid f) -
      ((1 / 2 : ℝ) * Real.logb 2 (1 + P.snrIdeal f * T₁ f) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + P.snrIdeal f * T₂ f))
  have hΔ_int : IntegrableOn Δ (Set.Icc P.fMin P.fMax) :=
    him.sub ((hi1.const_mul (1 / 2)).add (hi2.const_mul (1 / 2)))
  have hΔ_le0 : ∫ f in Set.Icc P.fMin P.fMax, Δ f ≤ 0 := by
    have hsub : ∫ f in Set.Icc P.fMin P.fMax, Δ f =
        (∫ f in Set.Icc P.fMin P.fMax, Real.logb 2 (1 + P.snrIdeal f * Tmid f)) -
          ∫ f in Set.Icc P.fMin P.fMax,
            ((1 / 2 : ℝ) * Real.logb 2 (1 + P.snrIdeal f * T₁ f) +
              (1 / 2 : ℝ) * Real.logb 2 (1 + P.snrIdeal f * T₂ f)) := by
      simpa [Δ, Pi.sub_apply] using
        integral_sub him ((hi1.const_mul (1 / 2)).add (hi2.const_mul (1 / 2)))
    rw [hsub, integral_add (hi1.const_mul (1 / 2)) (hi2.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
    simp only [BodeFanoProblem.achievableRate_def] at hR_mid
    linarith
  have hΔ_nn : 0 ≤ᵐ[volume.restrict (Set.Icc P.fMin P.fMax)] Δ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with f hf
    have hconv := (convexOn_neg_logb_one_add_mul (hsnr_nn f hf)).2 (mem_Ici.mpr (h1_u.2.1 f))
      (mem_Ici.mpr (h2_u.2.1 f)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    change 0 ≤ Real.logb 2 (1 + P.snrIdeal f * ((1 / 2 : ℝ) * T₁ f + (1 / 2 : ℝ) * T₂ f)) -
      ((1 / 2 : ℝ) * Real.logb 2 (1 + P.snrIdeal f * T₁ f) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + P.snrIdeal f * T₂ f))
    linarith
  have hΔ_zero := (setIntegral_eq_zero_iff_of_nonneg_ae hΔ_nn hΔ_int).mp
    (le_antisymm hΔ_le0 (integral_nonneg_of_ae hΔ_nn))
  filter_upwards [hΔ_zero] with f hf0 hS_pos
  by_contra hne
  have hlt := strictConcave_logb_one_add_mul hS_pos (h1_u.2.1 f) (h2_u.2.1 f) hne
  have h0 : Δ f = 0 := hf0
  dsimp only [Δ, Tmid, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  linarith

end Papers.arxiv_2310_09723
