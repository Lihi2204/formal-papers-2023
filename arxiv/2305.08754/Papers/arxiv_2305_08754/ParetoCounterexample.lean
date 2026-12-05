module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "On the
   Stability of Approximate Message Passing with Independent Measurement Ensembles",
   arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2305_08754.AMPAlgorithm
public import Papers.arxiv_2305_08754.ControlledFunctions
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.MeasurementMatrix
public import Papers.arxiv_2305_08754.Theorem1Refutations
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Density

/-!
# Smooth Controlled Pareto Counterexample to Literal Theorem 1

This module proves `theorem1_pareto_smooth_controlled_counterexample`, refuting literal
Theorem 1 (`MainResult.tex` lines 157–220) for `arXiv:2305.08754v4` under
standard Lean axioms. Using symmetric Pareto entries ($\alpha = 5 / 4 >
1$, mean `0`, variance `1`, finite $(2 + 2\alpha) = 9 / 2$-th moment) and the smooth
(`ContDiff ℝ ⊤`) controlled function $\phi_b(b, w) = \exp((1 + b^2)^{3/4})$, the AMP empirical
averages at $t = 0$ of $\phi_b(\mathbf{u}_i^0)$, $(m_i^0)^2$, and
$(m_{\perp, i}^0)^{2 + 2\alpha'}$ diverge almost surely along a subsequence, simultaneously refuting
literal Theorem 1(d) (`b:b`), Theorem 1(c) (`eq:h2`), and Theorem 1(b) (`eq:alphaM`).
-/

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure rademacherMeasure_eq rademacherMeasure_singleton
  integral_rademacherMeasure integrable_rademacherMeasure integral_id_rademacherMeasure
  integral_withDensity_ofReal integrable_withDensity_ofReal_iff)
open scoped ENNReal Matrix NNReal Topology

public section

private noncomputable def paretoDensity (x : ℝ) : ℝ := 5 * x ^ (-6 : ℝ)

private noncomputable def paretoBase : Measure ℝ :=
  (volume.restrict (Ioi (1 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (paretoDensity x))

private noncomputable def paretoSym : Measure ℝ :=
  (paretoBase.prod rademacherMeasure).map (fun p : ℝ × ℝ ↦ Real.sqrt (3 / 5) * p.2 * p.1)

private lemma paretoDensity_meas : Measurable paretoDensity :=
  measurable_const.mul (measurable_id.pow_const (-6 : ℝ))

private lemma paretoDensity_nonneg :
    0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] paretoDensity :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ (hx : 1 < _) ↦
    mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hx.le) _)

private instance instIsProbabilityMeasure_paretoBase : IsProbabilityMeasure paretoBase := ⟨by
  simp only [paretoBase, paretoDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) zero_lt_one).const_mul 5)
      paretoDensity_nonneg,
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) zero_lt_one]
  norm_num⟩

private instance instIsProbabilityMeasure_paretoSym : IsProbabilityMeasure paretoSym :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma paretoSym_moments :
    measureMean paretoSym = 0 ∧ measureVariance paretoSym = 1 ∧
      Integrable (fun x : ℝ ↦ |x| ^ (2 + 2 * (5 / 4 : ℝ))) paretoSym ∧
      ∫ x : ℝ, |x| ^ (2 + 2 * (5 / 4 : ℝ)) ∂paretoSym ≤ 10 := by
  let f (p : ℝ × ℝ) : ℝ := Real.sqrt (3 / 5) * p.2 * p.1
  have hfm : Measurable f := by fun_prop
  have hm0 : measureMean paretoSym = 0 := by
    rw [measureMean_def, paretoSym, show (fun x : ℝ ↦ x) = id from rfl,
      integral_map hfm.aemeasurable aestronglyMeasurable_id,
      show (fun p : ℝ × ℝ ↦ id (f p)) = fun p ↦ (Real.sqrt (3 / 5) * p.1) * p.2 by
        ext; dsimp [f]; ring,
      integral_prod_mul (fun x : ℝ ↦ Real.sqrt (3 / 5) * x) (fun y : ℝ ↦ y),
      integral_id_rademacherMeasure, mul_zero]
  have hvar : measureVariance paretoSym = 1 := by
    rw [measureVariance_def, hm0, paretoSym, integral_map hfm.aemeasurable (by fun_prop),
      show (fun p : ℝ × ℝ ↦ (f p - 0) ^ 2) = fun p ↦ ((3 / 5 : ℝ) * p.1 ^ 2) * p.2 ^ 2 by
        ext; dsimp [f]; rw [sub_zero, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
      integral_prod_mul (fun x : ℝ ↦ (3 / 5 : ℝ) * x ^ 2) (fun y : ℝ ↦ y ^ 2),
      show ∫ x : ℝ, x ^ 2 ∂rademacherMeasure = 1 by simp, mul_one,
      paretoBase, integral_withDensity_ofReal paretoDensity_meas.aemeasurable paretoDensity_nonneg,
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ by
        simp only [smul_eq_mul, paretoDensity]
        rw [show 5 * x ^ (-6 : ℝ) * ((3 / 5 : ℝ) * x ^ 2) =
            (3 : ℝ) * (x ^ (-6 : ℝ) * x ^ (2 : ℝ)) by rw [Real.rpow_two]; ring,
          ← Real.rpow_add (zero_lt_one.trans hx), show (-6 : ℝ) + 2 = -4 by norm_num],
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one]
    norm_num
  have hexp : 2 + 2 * (5 / 4 : ℝ) = 9 / 2 := by norm_num
  let c9 := (Real.sqrt (3 / 5)) ^ (9 / 2 : ℝ)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |f p| ^ (9 / 2 : ℝ))
      (paretoBase.prod rademacherMeasure) := by
    have h1 : Integrable (fun x : ℝ ↦ c9 * |x| ^ (9 / 2 : ℝ)) paretoBase := by
      have hint_base : Integrable (fun x : ℝ ↦ 5 * x ^ (-3 / 2 : ℝ))
          (volume.restrict (Ioi (1 : ℝ))) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul 5
      have hcongr : Integrable (fun x : ℝ ↦ paretoDensity x * |x| ^ (9 / 2 : ℝ))
          (volume.restrict (Ioi (1 : ℝ))) := by
        refine hint_base.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 1 < x) ↦ ?_)
        dsimp only [paretoDensity]
        rw [abs_of_pos (zero_lt_one.trans hx), mul_assoc, ← Real.rpow_add (zero_lt_one.trans hx),
          show (-6 : ℝ) + 9 / 2 = -3 / 2 by norm_num]
      rw [paretoBase, integrable_withDensity_ofReal_iff
        paretoDensity_meas.aemeasurable paretoDensity_nonneg]
      simp only [smul_eq_mul]
      exact (hcongr.const_mul c9).congr (ae_of_all _ fun x ↦ by ring)
    have h2 : Integrable (fun y : ℝ ↦ |y| ^ (9 / 2 : ℝ)) rademacherMeasure :=
      integrable_rademacherMeasure _
    refine (h1.mul_prod h2).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [f, c9]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_rpow (by positivity) (abs_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
    ring
  have hint_sym : Integrable (fun x : ℝ ↦ |x| ^ (2 + 2 * (5 / 4 : ℝ))) paretoSym := by
    rw [hexp, paretoSym, integrable_map_measure (by fun_prop) hfm.aemeasurable]
    exact hint_prod
  have hval : ∫ x : ℝ, |x| ^ (2 + 2 * (5 / 4 : ℝ)) ∂paretoSym ≤ 10 := by
    rw [hexp, paretoSym, integral_map hfm.aemeasurable (by fun_prop)]
    have heq_f : (fun p : ℝ × ℝ ↦ |f p| ^ (9 / 2 : ℝ)) =
        fun p ↦ (c9 * |p.1| ^ (9 / 2 : ℝ)) * |p.2| ^ (9 / 2 : ℝ) := by
      ext p; dsimp only [f, c9]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
      ring
    rw [heq_f, integral_prod_mul (fun x : ℝ ↦ c9 * |x| ^ (9 / 2 : ℝ))
      (fun y : ℝ ↦ |y| ^ (9 / 2 : ℝ)), integral_rademacherMeasure]
    have hrad : (1 / 2 : ℝ) • |(-1 : ℝ)| ^ (9 / 2 : ℝ) +
        (1 / 2 : ℝ) • |(1 : ℝ)| ^ (9 / 2 : ℝ) = 1 := by
      simp only [smul_eq_mul, abs_neg, abs_one, Real.one_rpow, mul_one]; norm_num
    rw [hrad, mul_one, paretoBase, integral_withDensity_ofReal paretoDensity_meas.aemeasurable
      paretoDensity_nonneg, setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ by
        simp only [smul_eq_mul, paretoDensity]
        rw [abs_of_pos (zero_lt_one.trans hx), show 5 * x ^ (-6 : ℝ) * (c9 * x ^ (9 / 2 : ℝ)) =
          (5 * c9) * (x ^ (-6 : ℝ) * x ^ (9 / 2 : ℝ)) by ring,
          ← Real.rpow_add (zero_lt_one.trans hx), show (-6 : ℝ) + 9 / 2 = -3 / 2 by norm_num],
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one]
    have hc9 : c9 ≤ 1 := Real.rpow_le_one (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr (by norm_num)) (by norm_num)
    rw [Real.one_rpow]
    nlinarith
  exact ⟨hm0, hvar, hint_sym, hval⟩

private lemma paretoSym_tail_eq {u : ℝ} (hu : 1 ≤ u) :
    paretoSym.real {x : ℝ | u < |x|} = (Real.sqrt (3 / 5) / u) ^ (5 : ℕ) := by
  let c : ℝ := Real.sqrt (3 / 5)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_lt : c < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h1_lt_uc : 1 < u / c := (one_lt_div hc_pos).mpr (hc_lt.trans_le hu)
  let f (p : ℝ × ℝ) : ℝ := c * p.2 * p.1
  have hfm : Measurable f := by fun_prop
  have hs_meas : MeasurableSet {x : ℝ | u < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hbase_le1 : paretoBase (Iic 1) = 0 := by
    rw [paretoBase, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hempty : Iic (1 : ℝ) ∩ Ioi (1 : ℝ) = ∅ := by ext x; simp
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  have hrad_pm : rademacherMeasure ({-1, 1}ᶜ : Set ℝ) = 0 := by
    rw [rademacherMeasure_eq]
    simp [Set.mem_compl_iff]
  let G : Set (ℝ × ℝ) := Ioi (1 : ℝ) ×ˢ ({-1, 1} : Set ℝ)
  have hGc : (paretoBase.prod rademacherMeasure) Gᶜ = 0 := by
    have hsub : Gᶜ ⊆ (Iic (1 : ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({-1, 1}ᶜ : Set ℝ)) := by
      intro p hp
      simp only [G, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi, not_and_or, not_lt,
        Set.mem_union, Set.mem_univ, and_true, true_and] at hp ⊢
      exact hp
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hbase_le1, zero_mul]
    · rw [Measure.prod_prod, hrad_pm, mul_zero]
  have hinter_eq : (f ⁻¹' {x : ℝ | u < |x|}) ∩ G = Ioi (u / c) ×ˢ ({-1, 1} : Set ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, G, Set.mem_prod,
      Set.mem_Ioi, Set.mem_insert_iff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨hgt, hx1, hy⟩
      refine ⟨?_, hy⟩
      have hy1 : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
      have hx0 : 0 < x := zero_lt_one.trans hx1
      rw [abs_mul, abs_mul, abs_of_pos hc_pos, hy1, mul_one, abs_of_pos hx0] at hgt
      exact (div_lt_iff₀' hc_pos).mpr hgt
    · rintro ⟨hxuc, hy⟩
      have hx1 : 1 < x := h1_lt_uc.trans hxuc
      have hy1 : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
      refine ⟨?_, hx1, hy⟩
      rw [abs_mul, abs_mul, abs_of_pos hc_pos, hy1, mul_one, abs_of_pos (zero_lt_one.trans hx1)]
      exact (div_lt_iff₀' hc_pos).mp hxuc
  have hmeas_eq : (paretoBase.prod rademacherMeasure) (f ⁻¹' {x : ℝ | u < |x|}) =
      (paretoBase.prod rademacherMeasure) (Ioi (u / c) ×ˢ ({-1, 1} : Set ℝ)) := by
    have hmG : MeasurableSet G := measurableSet_Ioi.prod (by measurability)
    rw [← hinter_eq]
    refine (measure_inter_add_sdiff (f ⁻¹' {x : ℝ | u < |x|}) hmG).symm.trans ?_
    have h0 : (paretoBase.prod rademacherMeasure) (f ⁻¹' {x : ℝ | u < |x|} \ G) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl _ _) hGc
    rw [h0, add_zero]
  have hbase_tail : paretoBase (Ioi (u / c)) = ENNReal.ofReal ((c / u) ^ (5 : ℕ)) := by
    simp only [paretoBase, paretoDensity, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      show Ioi (u / c) ∩ Ioi (1 : ℝ) = Ioi (u / c) from
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi h1_lt_uc.le)]
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1)
          (zero_lt_one.trans h1_lt_uc)).const_mul 5)
        (paretoDensity_nonneg.filter_mono
          (MeasureTheory.ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi h1_lt_uc.le) le_rfl))),
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1)
        (zero_lt_one.trans h1_lt_uc)]
    congr 1
    have hrpow : (u / c) ^ (-6 + 1 : ℝ) = (c / u) ^ (5 : ℕ) := by
      rw [show (-6 + 1 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, ← inv_pow, inv_div]
    rw [hrpow]; ring
  have hrad_one : rademacherMeasure ({-1, 1} : Set ℝ) = 1 := by
    have h0 := measure_compl (by measurability : MeasurableSet ({-1, 1} : Set ℝ))
      (measure_ne_top rademacherMeasure _)
    rw [hrad_pm, measure_univ] at h0
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h0.symm)
  rw [measureReal_def, paretoSym, Measure.map_apply hfm hs_meas, hmeas_eq,
    Measure.prod_prod, hbase_tail, hrad_one, mul_one, ENNReal.toReal_ofReal (by positivity)]

private lemma paretoSym_tail_ge {u : ℝ} (hu : 1 ≤ u) :
    (1 / 5 : ℝ) * u ^ (-5 : ℝ) ≤ paretoSym.real {x : ℝ | u < |x|} := by
  have hu0 : 0 ≤ u := by linarith
  rw [paretoSym_tail_eq hu, div_pow, ← Real.rpow_natCast u 5,
    div_eq_mul_inv (Real.sqrt (3 / 5) ^ (5 : ℕ)), ← Real.rpow_neg hu0]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu0 _)
  have hcsq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hclt : (3 / 5 : ℝ) ≤ Real.sqrt (3 / 5) := Real.le_sqrt_of_sq_le (by norm_num)
  have hc5 : (Real.sqrt (3 / 5)) ^ 5 = (3 / 5 : ℝ) ^ 2 * Real.sqrt (3 / 5) := by
    calc (Real.sqrt (3 / 5)) ^ 5 = (Real.sqrt (3 / 5) ^ 2) ^ 2 * Real.sqrt (3 / 5) := by ring
      _ = (3 / 5 : ℝ) ^ 2 * Real.sqrt (3 / 5) := by rw [hcsq]
  rw [hc5]
  nlinarith

private lemma paretoSym_tail_le {u : ℝ} (hu : 1 ≤ u) :
    paretoSym.real {x : ℝ | u < |x|} ≤ u ^ (-5 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  rw [paretoSym_tail_eq hu, div_pow, div_eq_mul_inv, ← Real.rpow_natCast u 5,
    ← Real.rpow_neg hu0]
  have hc1 : Real.sqrt (3 / 5) ^ 5 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (by norm_num))
  simpa using mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hu0 (-5 : ℝ))

private noncomputable def phi1 (b : ℝ) : ℝ := Real.exp ((1 + b ^ 2) ^ (3 / 4 : ℝ))

private lemma contDiff_phi1 : ContDiff ℝ ⊤ phi1 := by
  have hbase : ContDiff ℝ ⊤ (fun b : ℝ ↦ (1 + b ^ 2 : ℝ)) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hpow : ContDiff ℝ ⊤ (fun b : ℝ ↦ (1 + b ^ 2 : ℝ) ^ (3 / 4 : ℝ)) :=
    hbase.rpow contDiff_const (fun b ↦ by positivity)
  exact hpow.exp

private lemma isControlledFunction_phi2 :
    IsControlledFunction (fun u : Fin 2 → ℝ ↦ phi1 (u 0)) := by
  have hexp_lt : Real.exp 1 < 4 := by
    have h1 := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hpos : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
      rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
      exact (inv_lt_comm₀ hpos zero_lt_two).mpr (by linarith)
    calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
      _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
      _ < 2 * 2 := mul_lt_mul' h2.le h2 (Real.exp_pos _).le zero_lt_two
      _ = 4 := by norm_num
  refine ⟨4, by norm_num, 1, zero_lt_one, 3 / 2, by norm_num, by norm_num, fun u ↦ ?_⟩
  dsimp only [phi1]
  rw [abs_of_pos (Real.exp_pos _), one_mul]
  have hrpow_bd : (1 + (u 0) ^ 2) ^ (3 / 4 : ℝ) ≤ 1 + (vecL2Norm u) ^ (3 / 2 : ℝ) := by
    have hadd := Real.rpow_add_le_add_rpow zero_le_one (sq_nonneg (u 0))
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rw [Real.one_rpow] at hadd
    have hsq : ((u 0) ^ 2) ^ (3 / 4 : ℝ) = |u 0| ^ (3 / 2 : ℝ) := by
      rw [← sq_abs (u 0), ← Real.rpow_natCast |u 0| 2, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    have hnorm : |u 0| ^ (3 / 2 : ℝ) ≤ (vecL2Norm u) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_vecL2Norm u 0) (by norm_num)
    linarith
  calc Real.exp ((1 + (u 0) ^ 2) ^ (3 / 4 : ℝ))
      ≤ Real.exp (1 + (vecL2Norm u) ^ (3 / 2 : ℝ)) := Real.exp_le_exp.mpr hrpow_bd
    _ = Real.exp 1 * Real.exp ((vecL2Norm u) ^ (3 / 2 : ℝ)) := Real.exp_add _ _
    _ ≤ 4 * Real.exp ((vecL2Norm u) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_lt.le (Real.exp_pos _).le

private lemma exp_rpow_le_phi1 {T b : ℝ} (hT : 0 ≤ T) (hb : T ≤ |b|) :
    Real.exp (T ^ (3 / 2 : ℝ)) ≤ phi1 b := by
  refine Real.exp_le_exp.mpr ?_
  have hsq : T ^ 2 ≤ 1 + b ^ 2 := by
    have h1 : T ^ 2 ≤ |b| ^ 2 := pow_le_pow_left₀ hT hb 2
    rw [sq_abs] at h1; linarith
  have hpow_eq : T ^ (3 / 2 : ℝ) = (T ^ 2) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT]; norm_num
  rw [hpow_eq]
  exact Real.rpow_le_rpow (sq_nonneg T) hsq (by norm_num)

private lemma bonferroni_union_ge {Ω α : Type*} [DecidableEq α] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset α) (E : α → Set Ω)
    (hE : ∀ a, MeasurableSet (E a)) :
    ∑ j ∈ S, μ.real (E j) ≤
      μ.real (⋃ j ∈ S, E j) + ∑ j ∈ S, ∑ k ∈ S.erase j, μ.real (E j ∩ E k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hadd := measureReal_union_add_inter (μ := μ) (s := ⋃ j ∈ S, E j) (hE a)
      (measure_ne_top μ _) (measure_ne_top μ _)
    have hinter_le : μ.real ((⋃ j ∈ S, E j) ∩ E a) ≤ ∑ k ∈ S, μ.real (E a ∩ E k) := by
      rw [Set.iUnion₂_inter]
      simpa only [Set.inter_comm] using measureReal_biUnion_finset_le S (fun k ↦ E k ∩ E a)
    have hpair_sub : ∑ k ∈ S, μ.real (E a ∩ E k) +
        ∑ j ∈ S, ∑ k ∈ S.erase j, μ.real (E j ∩ E k) ≤
        ∑ j ∈ insert a S, ∑ k ∈ (insert a S).erase j, μ.real (E j ∩ E k) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      exact add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
          simp only [Finset.mem_erase, Finset.mem_insert] at hk ⊢
          exact ⟨hk.1, Or.inr hk.2⟩) (fun _ _ _ ↦ ENNReal.toReal_nonneg))
    have hU_ins : (⋃ j ∈ insert a S, E j) = (⋃ j ∈ S, E j) ∪ E a := by
      ext ω; simp [or_comm]
    rw [Finset.sum_insert ha, hU_ins]
    linarith

private lemma row_tail_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {X : Fin m → Ω → ℝ}
    (hXm : ∀ j, Measurable (X j)) (hInd : iIndepFun X P)
    (hLaw : ∀ j, HasLaw (X j) paretoSym P) {T : ℝ} (hT : 2 ≤ T) :
    let U : ℝ := Real.sqrt m * T
    let R : Set Ω := {ω | ∃ j : Fin m, 2 * U < |X j ω| ∧
      |∑ k ∈ Finset.univ.erase j, X k ω| < U}
    (1 / 640 : ℝ) * ((m : ℝ) ^ (-3 / 2 : ℝ) * T ^ (-5 : ℝ)) ≤ P.real R := by
  intro U R
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_ge : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hU_pos : 0 < U := mul_pos (Real.sqrt_pos.mpr hm_pos) (by linarith)
  have h2U_ge : 1 ≤ 2 * U := by nlinarith
  let E (j : Fin m) : Set Ω :=
    {ω | 2 * U < |X j ω|} ∩ {ω | |∑ k ∈ Finset.univ.erase j, X k ω| < U}
  have hR_eq : R = ⋃ j : Fin m, E j := by
    ext ω; simp [R, E]
  have hE_meas (j : Fin m) : MeasurableSet (E j) :=
    ((measurableSet_lt measurable_const (continuous_abs.measurable.comp (hXm j)))).inter
      (measurableSet_lt (continuous_abs.measurable.comp
        (Finset.measurable_fun_sum _ fun k _ ↦ hXm k)) measurable_const)
  let p₀ : ℝ := paretoSym.real {x : ℝ | 2 * U < |x|}
  have hp₀_eq (j : Fin m) : P.real {ω | 2 * U < |X j ω|} = p₀ := by
    have heq : P.map (X j) = paretoSym := (hLaw j).map_eq
    have hs : MeasurableSet {x : ℝ | 2 * U < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    dsimp only [p₀]
    rw [measureReal_def, measureReal_def, ← heq, Measure.map_apply (hXm j) hs]
    rfl
  have hp₀_ge : (1 / 160 : ℝ) * ((m : ℝ) ^ (-5 / 2 : ℝ) * T ^ (-5 : ℝ)) ≤ p₀ := by
    have htail := paretoSym_tail_ge h2U_ge
    have h2U_neg5 :
        (2 * U) ^ (-5 : ℝ) = (1 / 32 : ℝ) * ((m : ℝ) ^ (-5 / 2 : ℝ) * T ^ (-5 : ℝ)) := by
      rw [show (2 * U : ℝ) = (2 * T) * Real.sqrt m by dsimp [U]; ring,
        Real.mul_rpow (by linarith) (Real.sqrt_nonneg _),
        Real.mul_rpow zero_le_two (by linarith), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hm_pos.le]
      norm_num [show (2 : ℝ) ^ (-5 : ℝ) = 1 / 32 by norm_num]
      ring
    rw [h2U_neg5] at htail
    linarith
  have hp₀_le : p₀ ≤ (1 / 1024 : ℝ) * (m : ℝ) ^ (-5 / 2 : ℝ) := by
    have htail := paretoSym_tail_le h2U_ge
    have h4sqrt_le : 4 * Real.sqrt m ≤ 2 * U := by dsimp [U]; nlinarith [Real.sqrt_nonneg m]
    have hpow_le : (2 * U) ^ (-5 : ℝ) ≤ (4 * Real.sqrt m) ^ (-5 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) h4sqrt_le (by norm_num))
    have h4s_eq : (4 * Real.sqrt m) ^ (-5 : ℝ) = (1 / 1024 : ℝ) * (m : ℝ) ^ (-5 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hm_pos.le]
      norm_num [show (4 : ℝ) ^ (-5 : ℝ) = 1 / 1024 by norm_num]
    linarith
  have hX_int2 (j : Fin m) : Integrable (fun ω ↦ (X j ω) ^ 2) P := by
    have hmp : MeasurePreserving (X j) P paretoSym := ⟨hXm j, (hLaw j).map_eq⟩
    refine hmp.integrable_comp_of_integrable (g := fun x : ℝ ↦ x ^ 2) ?_
    have h92 := paretoSym_moments.2.2.1
    have hdom : Integrable (fun x : ℝ ↦ 1 + |x| ^ (2 + 2 * (5 / 4 : ℝ))) paretoSym :=
      (integrable_const 1).add h92
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs x]
    rcases le_or_gt |x| 1 with h | h
    · have h1 : |x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
      linarith [Real.rpow_nonneg (abs_nonneg x) (2 + 2 * (5 / 4 : ℝ))]
    · have hle : |x| ^ (2 : ℝ) ≤ |x| ^ (2 + 2 * (5 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
      rw [Real.rpow_two] at hle
      linarith
  have hX_mean0 (j : Fin m) : ∫ ω, X j ω ∂P = 0 := by
    calc ∫ ω, X j ω ∂P = ∫ x : ℝ, x ∂(P.map (X j)) :=
          (integral_map (hXm j).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x : ℝ, x ∂paretoSym := by rw [(hLaw j).map_eq]
      _ = 0 := paretoSym_moments.1
  have hX_sq1 (j : Fin m) : ∫ ω, (X j ω) ^ 2 ∂P = 1 := by
    have hv := paretoSym_moments.2.1
    rw [measureVariance_def, paretoSym_moments.1] at hv
    simp only [sub_zero] at hv
    calc ∫ ω, (X j ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(P.map (X j)) :=
          (integral_map (hXm j).aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ^ 2 ∂paretoSym := by rw [(hLaw j).map_eq]
      _ = 1 := hv
  have hX_prod_int (k l : Fin m) : Integrable (fun ω ↦ X k ω * X l ω) P := by
    have hkl_dom : Integrable (fun ω ↦ (X k ω) ^ 2 + (X l ω) ^ 2) P :=
      (hX_int2 k).add (hX_int2 l)
    refine hkl_dom.mono' ((hXm k).mul (hXm l)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|X k ω| - |X l ω|), sq_abs (X k ω), sq_abs (X l ω)]
  have hE_ge (j : Fin m) : (1 / 2 : ℝ) * p₀ ≤ P.real (E j) := by
    let S_j (ω : Ω) : ℝ := ∑ k ∈ Finset.univ.erase j, X k ω
    have hSm : Measurable S_j := Finset.measurable_fun_sum _ fun k _ ↦ hXm k
    have hind := hInd.indepFun_finsetSum_of_notMem hXm (Finset.notMem_erase j Finset.univ)
    have hmeas_ind := hind.measure_inter_preimage_eq_mul {x : ℝ | |x| < U} {x : ℝ | 2 * U < |x|}
      (measurableSet_lt continuous_abs.measurable measurable_const)
      (measurableSet_lt measurable_const continuous_abs.measurable)
    have hE_eq : E j = (∑ k ∈ Finset.univ.erase j, X k) ⁻¹' {x | |x| < U} ∩
        X j ⁻¹' {x | 2 * U < |x|} := by
      ext ω; simp [E, Finset.sum_apply]; tauto
    have hP_inter : P.real (E j) = P.real {ω | 2 * U < |X j ω|} * P.real {ω | |S_j ω| < U} := by
      rw [hE_eq, measureReal_def, hmeas_ind, ENNReal.toReal_mul, mul_comm,
        ← measureReal_def, ← measureReal_def]
      congr 1
      congr 1
      ext ω
      simp [S_j, Finset.sum_apply]
    have hS_sq_int : Integrable (fun ω ↦ (S_j ω) ^ 2) P := by
      have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j,
          X k ω * X l ω) P :=
        integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hX_prod_int k l
      refine hsum_int.congr (ae_of_all _ fun ω ↦ ?_)
      simp only [S_j, sq, Finset.sum_mul_sum]
    have hS_sq_val : ∫ ω, (S_j ω) ^ 2 ∂P ≤ m := by
      have hexp : (fun ω ↦ (S_j ω) ^ 2) = fun ω ↦
          ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase j, X k ω * X l ω := by
        ext ω; simp only [S_j, sq, Finset.sum_mul_sum]
      rw [hexp, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hX_prod_int k l]
      have hrow (k : Fin m) (hk : k ∈ Finset.univ.erase j) :
          ∫ ω, ∑ l ∈ Finset.univ.erase j, X k ω * X l ω ∂P = 1 := by
        rw [integral_finsetSum _ fun l _ ↦ hX_prod_int k l]
        have hterm (l : Fin m) : ∫ ω, X k ω * X l ω ∂P = if l = k then 1 else 0 := by
          by_cases hkl : k = l
          · subst hkl; simp [← sq, hX_sq1 k]
          · simp only [Ne.symm hkl, ↓reduceIte]
            rw [(hInd.indepFun hkl).integral_fun_mul_eq_mul_integral
              (hXm k).aestronglyMeasurable (hXm l).aestronglyMeasurable,
              hX_mean0 k, hX_mean0 l, mul_zero]
        simp_rw [hterm, Finset.sum_ite_eq']
        rw [ite_eq_left_iff]
        exact fun hnk ↦ absurd hk hnk
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le m 1
    have hchev : P.real {ω | U ≤ |S_j ω|} ≤ 1 / 4 := by
      have hge := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg (S_j ω))
        hS_sq_int (U ^ 2)
      have hset : {ω | U ≤ |S_j ω|} = {ω | U ^ 2 ≤ (S_j ω) ^ 2} := by
        ext ω; simp only [Set.mem_ofPred_eq, ← sq_abs (S_j ω)]
        exact (sq_le_sq₀ hU_pos.le (abs_nonneg _)).symm
      rw [hset]
      have hU2 : 4 * (m : ℝ) ≤ U ^ 2 := by
        dsimp [U]; rw [mul_pow, Real.sq_sqrt hm_pos.le]
        nlinarith [sq_nonneg (T - 2)]
      have hposU2 : 0 < U ^ 2 := sq_pos_of_pos hU_pos
      have hle_m : U ^ 2 * P.real {ω | U ^ 2 ≤ (S_j ω) ^ 2} ≤ m := hge.trans hS_sq_val
      have h1 : P.real {ω | U ^ 2 ≤ (S_j ω) ^ 2} ≤ (m : ℝ) / U ^ 2 :=
        (le_div_iff₀' hposU2).mpr hle_m
      have h2 : (m : ℝ) / U ^ 2 ≤ (m : ℝ) / (4 * (m : ℝ)) :=
        div_le_div_of_nonneg_left hm_pos.le (by positivity) hU2
      have h3 : (m : ℝ) / (4 * (m : ℝ)) = 1 / 4 := by field_simp [hm_pos.ne']
      linarith
    have hcompl : P.real {ω | |S_j ω| < U} = 1 - P.real {ω | U ≤ |S_j ω|} := by
      have h_eq : {ω | |S_j ω| < U} = ({ω | U ≤ |S_j ω|} : Set Ω)ᶜ := by
        ext ω; simp [not_le]
      have hmSj : MeasurableSet {ω | U ≤ |S_j ω|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp hSm)
      rw [h_eq, measureReal_compl hmSj, probReal_univ]
    rw [hP_inter, hp₀_eq j, hcompl]
    have hge12 : (1 / 2 : ℝ) ≤ 1 - P.real {ω | U ≤ |S_j ω|} := by linarith
    rw [mul_comm p₀]
    exact mul_le_mul_of_nonneg_right hge12 ENNReal.toReal_nonneg
  have hinter_le (j k : Fin m) (hkj : k ≠ j) : P.real (E j ∩ E k) ≤ p₀ ^ 2 := by
    have hsub : E j ∩ E k ⊆ {ω | 2 * U < |X j ω|} ∩ {ω | 2 * U < |X k ω|} :=
      fun ω ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1⟩
    have hmono := measureReal_mono hsub (measure_ne_top P _)
    have hind := (hInd.indepFun hkj.symm).measure_inter_preimage_eq_mul
      {x : ℝ | 2 * U < |x|} {x : ℝ | 2 * U < |x|}
      (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurableSet_lt measurable_const continuous_abs.measurable)
    have hp_eq : P.real ({ω | 2 * U < |X j ω|} ∩ {ω | 2 * U < |X k ω|}) = p₀ ^ 2 := by
      have hset : {ω | 2 * U < |X j ω|} ∩ {ω | 2 * U < |X k ω|} =
          X j ⁻¹' {x | 2 * U < |x|} ∩ X k ⁻¹' {x | 2 * U < |x|} := rfl
      rw [measureReal_def, hset, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      change P.real {ω | 2 * U < |X j ω|} * P.real {ω | 2 * U < |X k ω|} = p₀ ^ 2
      rw [hp₀_eq j, hp₀_eq k, sq]
    exact hmono.trans_eq hp_eq
  have hbonf := bonferroni_union_ge P Finset.univ E hE_meas
  have hsum1 : (m : ℝ) * ((1 / 2 : ℝ) * p₀) ≤ ∑ j : Fin m, P.real (E j) := by
    calc (m : ℝ) * ((1 / 2 : ℝ) * p₀) = ∑ _j : Fin m, (1 / 2 : ℝ) * p₀ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin m, P.real (E j) := Finset.sum_le_sum fun j _ ↦ hE_ge j
  have hsum2 : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, P.real (E j ∩ E k) ≤
      (m : ℝ) ^ 2 * p₀ ^ 2 := by
    calc ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, P.real (E j ∩ E k)
        ≤ ∑ j : Fin m, ∑ _k ∈ Finset.univ.erase j, p₀ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦
            hinter_le j k (Finset.ne_of_mem_erase hk)
      _ ≤ ∑ _j : Fin m, (m : ℝ) * p₀ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast (Finset.card_erase_le.trans (by simp))
      _ = (m : ℝ) ^ 2 * p₀ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmp_le : (m : ℝ) * p₀ ≤ 1 / 4 := by
    have h1 : (m : ℝ) * (m : ℝ) ^ (-5 / 2 : ℝ) ≤ 1 := by
      have heq : (m : ℝ) * (m : ℝ) ^ (-5 / 2 : ℝ) = (m : ℝ) ^ (-3 / 2 : ℝ) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_pos]; norm_num
      rw [heq]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by norm_num)
    calc (m : ℝ) * p₀ ≤ (m : ℝ) * ((1 / 1024 : ℝ) * (m : ℝ) ^ (-5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp₀_le hm_pos.le
      _ = (1 / 1024 : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-5 / 2 : ℝ)) := by ring
      _ ≤ (1 / 1024 : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  have hR_ge : ((m : ℝ) * p₀) / 4 ≤ P.real R := by
    rw [hR_eq]
    have hU_eq : (⋃ j ∈ (Finset.univ : Finset (Fin m)), E j) = ⋃ j : Fin m, E j := by
      ext ω; simp
    rw [hU_eq] at hbonf
    have hdiff : (m : ℝ) * p₀ * (1 / 2 - (m : ℝ) * p₀) ≤
        P.real (⋃ j : Fin m, E j) := by linarith
    have h4 : ((m : ℝ) * p₀) / 4 ≤ (m : ℝ) * p₀ * (1 / 2 - (m : ℝ) * p₀) := by
      have hnn : 0 ≤ (m : ℝ) * p₀ := mul_nonneg hm_pos.le ENNReal.toReal_nonneg
      nlinarith
    exact h4.trans hdiff
  have hfinal : (1 / 640 : ℝ) * ((m : ℝ) ^ (-3 / 2 : ℝ) * T ^ (-5 : ℝ)) ≤ ((m : ℝ) * p₀) / 4 := by
    have heq : (m : ℝ) * ((m : ℝ) ^ (-5 / 2 : ℝ) * T ^ (-5 : ℝ)) =
        (m : ℝ) ^ (-3 / 2 : ℝ) * T ^ (-5 : ℝ) := by
      rw [← mul_assoc]
      congr 1
      conv_lhs => enter [1]; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]; norm_num
    have h1 : (m : ℝ) * ((1 / 160 : ℝ) * ((m : ℝ) ^ (-5 / 2 : ℝ) * T ^ (-5 : ℝ))) / 4 =
        (1 / 640 : ℝ) * ((m : ℝ) ^ (-3 / 2 : ℝ) * T ^ (-5 : ℝ)) := by
      rw [← heq]; ring
    rw [← h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp₀_ge hm_pos.le) (by norm_num)
  exact hfinal.trans hR_ge

private lemma one_sub_pow_ge_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (m : ℝ) * p / (1 + (m : ℝ) * p) ≤ 1 - (1 - p) ^ m := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hp_eq : p = 1
  · subst hp_eq
    rw [sub_self, zero_pow hm, sub_zero, mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hp_lt : p < 1 := lt_of_le_of_ne hp1 hp_eq
  have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
  have hinv_ge : 1 + p ≤ (1 - p)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1p]
    nlinarith [sq_nonneg p]
  have hpow_ge : 1 + (m : ℝ) * p ≤ ((1 - p) ^ m)⁻¹ := by
    calc 1 + (m : ℝ) * p ≤ (1 + p) ^ m := one_add_mul_le_pow (by linarith) m
      _ ≤ ((1 - p)⁻¹) ^ m := pow_le_pow_left₀ (by linarith) hinv_ge m
      _ = ((1 - p) ^ m)⁻¹ := by rw [inv_pow]
  have hpow_le : (1 - p) ^ m ≤ (1 + (m : ℝ) * p)⁻¹ :=
    (le_inv_comm₀ (pow_pos h1p m) (by positivity)).mpr hpow_ge
  have hsub : 1 - (1 + (m : ℝ) * p)⁻¹ ≤ 1 - (1 - p) ^ m := sub_le_sub_left hpow_le 1
  have heq : (m : ℝ) * p / (1 + (m : ℝ) * p) = 1 - (1 + (m : ℝ) * p)⁻¹ := by
    have hpos : (1 + (m : ℝ) * p) ≠ 0 := by positivity
    field_simp [hpos]; ring
  exact heq ▸ hsub

private noncomputable def paretoMatMeasure (N : ℕ) :
    Measure (Fin (N + 1) × Fin (N + 1) → ℝ) :=
  Measure.pi fun _ : Fin (N + 1) × Fin (N + 1) ↦ paretoSym

private instance instIsProbabilityMeasure_paretoMatMeasure (N : ℕ) :
    IsProbabilityMeasure (paretoMatMeasure N) := by
  dsimp [paretoMatMeasure]; infer_instance

private abbrev paretoOmegaA : Type := (N : ℕ) → (Fin (N + 1) × Fin (N + 1) → ℝ)

private noncomputable def paretoPA : Measure paretoOmegaA := Measure.infinitePi paretoMatMeasure

private instance instIsProbabilityMeasure_paretoPA : IsProbabilityMeasure paretoPA := by
  dsimp [paretoPA]; infer_instance

private noncomputable def paretoT (N : ℕ) : ℝ := (2 * Real.log (N + 2 : ℝ)) ^ (2 / 3 : ℝ)

private def paretoRMat (N : ℕ) : Set (Fin (N + 1) × Fin (N + 1) → ℝ) :=
  {x | ∃ i : Fin (N + 1),
    paretoT N ≤ |(Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), x (i, j)|}

private def paretoEvA (N : ℕ) : Set paretoOmegaA := (fun ω₁ : paretoOmegaA ↦ ω₁ N) ⁻¹' paretoRMat N

private lemma paretoT_ge_two {N : ℕ} (hN6 : 6 ≤ N) : 2 ≤ paretoT N := by
  have hexp32 : Real.exp (3 / 2 : ℝ) < 8 := by
    have h1 := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hpos : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
      rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
      exact (inv_lt_comm₀ hpos zero_lt_two).mpr (by linarith)
    calc Real.exp (3 / 2 : ℝ) = Real.exp (((3 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by norm_num
      _ = (Real.exp (1 / 2 : ℝ)) ^ 3 := by rw [Real.exp_nat_mul]
      _ < 2 ^ 3 := pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by norm_num)
      _ = 8 := by norm_num
  have hlog_ge : (3 / 2 : ℝ) < Real.log (N + 2 : ℝ) := by
    refine (Real.lt_log_iff_exp_lt (by positivity)).mpr ?_
    have hN8 : (8 : ℝ) ≤ (N + 2 : ℝ) := by exact_mod_cast Nat.add_le_add_right hN6 2
    linarith
  have h3_le : (3 : ℝ) ≤ 2 * Real.log (N + 2 : ℝ) := by linarith
  have h2_eq : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast 2 3,
      ← Real.rpow_mul zero_le_two]
    norm_num
  have h9_le : (8 : ℝ) ^ (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (3 : ℝ) ^ (2 / 3 : ℝ) = ((3 : ℝ) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) by
      rw [← Real.rpow_natCast 3 2, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3_rpow : (3 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * Real.log (N + 2 : ℝ)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h3_le (by norm_num)
  rw [paretoT]
  exact h2_eq.trans_le (h9_le.trans h3_rpow)

private lemma paretoRMat_meas (N : ℕ) : MeasurableSet (paretoRMat N) := by
  have hrow_m (i : Fin (N + 1)) : Measurable (fun x : Fin (N + 1) × Fin (N + 1) → ℝ ↦
      |(Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), x (i, j)|) :=
    continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦
      measurable_pi_apply (i, j)))
  have heq : paretoRMat N = ⋃ i : Fin (N + 1), {x | paretoT N ≤
      |(Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), x (i, j)|} := by
    ext x; simp [paretoRMat]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_le measurable_const (hrow_m i)

private lemma paretoMatMeasure_isIndep (N : ℕ) :
    IsIndependentMeasurementMatrix (paretoMatMeasure N) (5 / 4 : ℝ) 10
      (fun x i j ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * x (i, j)) := by
  have hm_eq0 := paretoSym_moments.1
  have hvar_eq1 := paretoSym_moments.2.1
  have hint92 := paretoSym_moments.2.2.1
  have hmom10 := paretoSym_moments.2.2.2
  have hint (p : Fin (N + 1) × Fin (N + 1)) (ψ : ℝ → ℝ)
      (hψ : AEStronglyMeasurable ψ paretoSym) :
      ∫ x, ψ (x p) ∂(paretoMatMeasure N) = ∫ z, ψ z ∂paretoSym := by
    have hmp_p : MeasurePreserving (Function.eval p) (paretoMatMeasure N) paretoSym :=
      measurePreserving_eval (fun _ : Fin (N + 1) × Fin (N + 1) ↦ paretoSym) p
    calc ∫ x, ψ (x p) ∂(paretoMatMeasure N)
        = ∫ z, ψ z ∂((paretoMatMeasure N).map (Function.eval p)) :=
          (integral_map (measurable_pi_apply p).aemeasurable (hmp_p.map_eq.symm ▸ hψ)).symm
      _ = ∫ z, ψ z ∂paretoSym := by rw [hmp_p.map_eq]
  have hvar_int : ∫ x : ℝ, x ^ 2 ∂paretoSym = 1 := by
    simpa only [measureVariance_def, hm_eq0, sub_zero] using hvar_eq1
  refine isIndependentMeasurementMatrix_of_scaled (paretoMatMeasure N) (Nat.succ_pos N)
    (fun x i j ↦ x (i, j)) (fun _ _ ↦ (measurable_pi_apply _).aestronglyMeasurable)
    (iIndepFun_pi (X := fun _ z ↦ z) fun _ ↦ aemeasurable_id)
    (fun i j ↦ (hint (i, j) _ aestronglyMeasurable_id).trans hm_eq0)
    (fun i j ↦ (hint (i, j) _ (continuous_pow 2).aestronglyMeasurable).trans hvar_int)
    (fun i j ↦ ⟨(measurePreserving_eval (fun _ : Fin (N + 1) × Fin (N + 1) ↦ paretoSym)
      (i, j)).integrable_comp_of_integrable hint92,
      (hint (i, j) _ hint92.aestronglyMeasurable).le.trans hmom10⟩)

private lemma paretoEvA_measureReal_ge {N : ℕ} (hN6 : 6 ≤ N) :
    ((1 / 2 : ℝ) * (1 / 640) * (1 / 59049)) * (N + 2 : ℝ)⁻¹ ≤
      paretoPA.real (paretoEvA N) := by
  let c_ev : ℝ := (1 / 2 : ℝ) * (1 / 640) * (1 / 59049)
  have hmpN := measurePreserving_eval_infinitePi paretoMatMeasure N
  have hPA_eq : paretoPA.real (paretoEvA N) = (paretoMatMeasure N).real (paretoRMat N) := by
    rw [measureReal_def, measureReal_def, paretoPA, paretoEvA,
      hmpN.measure_preimage (paretoRMat_meas N).nullMeasurableSet]
  rw [hPA_eq]
  let U : ℝ := Real.sqrt ((N + 1 : ℕ) : ℝ) * paretoT N
  let RowSet : Set (Fin (N + 1) → ℝ) := {r | ∃ j : Fin (N + 1),
    2 * U < |r j| ∧ |∑ k ∈ Finset.univ.erase j, r k| < U}
  let RowEv (i : Fin (N + 1)) : Set (Fin (N + 1) × Fin (N + 1) → ℝ) :=
    (fun x j ↦ x (i, j)) ⁻¹' RowSet
  have hRowSet_meas : MeasurableSet RowSet := by
    have heq : RowSet = ⋃ j : Fin (N + 1),
        ({r : Fin (N + 1) → ℝ | 2 * U < |r j|} ∩
         {r : Fin (N + 1) → ℝ | |∑ k ∈ Finset.univ.erase j, r k| < U}) := by
      ext r; simp [RowSet]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_pi_apply j))).inter
        (measurableSet_lt (continuous_abs.measurable.comp
          (Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k)) measurable_const)
  have hRowEv_sub : ⋃ i : Fin (N + 1), RowEv i ⊆ paretoRMat N := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, j, hj1, hj2⟩
    refine ⟨i, ?_⟩
    have hsqrt_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have htri : U < |∑ k : Fin (N + 1), x (i, k)| := by
      have hsplit : ∑ k : Fin (N + 1), x (i, k) =
          x (i, j) + ∑ k ∈ Finset.univ.erase j, x (i, k) :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ x (i, k)) (Finset.mem_univ j)).symm
      rw [hsplit]
      have hsub := abs_sub_abs_le_abs_sub (x (i, j)) (-(∑ k ∈ Finset.univ.erase j, x (i, k)))
      rw [sub_neg_eq_add, abs_neg] at hsub
      linarith
    have hmul : paretoT N ≤ |(Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), x (i, j)| :=
      calc paretoT N
          = (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * U := by
            dsimp [U]; rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
        _ ≤ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * |∑ k : Fin (N + 1), x (i, k)| :=
            mul_le_mul_of_nonneg_left htri.le (inv_nonneg.mpr hsqrt_pos.le)
        _ = |(Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∑ k : Fin (N + 1), x (i, k)| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    exact hmul
  have hrow_ge (i : Fin (N + 1)) :
      (1 / 640 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ)) ≤
        (paretoMatMeasure N).real (RowEv i) := by
    have hInd_row : iIndepFun (fun j : Fin (N + 1) ↦ fun x : Fin (N + 1) × Fin (N + 1) → ℝ ↦
        x (i, j)) (paretoMatMeasure N) :=
      (iIndepFun_pi (X := fun (_ : Fin (N + 1) × Fin (N + 1)) z ↦ z)
        fun _ ↦ aemeasurable_id).precomp (g := fun j : Fin (N + 1) ↦ (i, j))
        (fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2)
    have hLaw_row (j : Fin (N + 1)) :
        HasLaw (fun x : Fin (N + 1) × Fin (N + 1) → ℝ ↦ x (i, j)) paretoSym (paretoMatMeasure N) :=
      ⟨(measurable_pi_apply (i, j)).aemeasurable,
        (measurePreserving_eval (fun _ : Fin (N + 1) × Fin (N + 1) ↦ paretoSym) (i, j)).map_eq⟩
    exact row_tail_lower (Nat.succ_pos N) (fun j ↦ measurable_pi_apply (i, j))
      hInd_row hLaw_row (paretoT_ge_two hN6)
  have hRowsInd : iIndepFun (fun i : Fin (N + 1) ↦ fun x : Fin (N + 1) × Fin (N + 1) → ℝ ↦
      fun j : Fin (N + 1) ↦ x (i, j)) (paretoMatMeasure N) := by
    have hrow_scale := (iIndepFun_matrix_rows_ref (paretoMatMeasure_isIndep N)).comp
      (fun _ (r : Fin (N + 1) → ℝ) j ↦ Real.sqrt ((N + 1 : ℕ) : ℝ) * r j)
      (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_const.mul (measurable_pi_apply _))
    have hsqrt_ne : Real.sqrt ((N + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hrow_scale.congr fun i ↦ .of_forall fun x ↦ funext fun j ↦ by
      dsimp only [Function.comp_apply]
      exact mul_inv_cancel_left₀ hsqrt_ne _
  let p_row : ℝ := (1 / 640 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ))
  have hp_row_nn : 0 ≤ p_row := by
    have hT_nn : 0 ≤ paretoT N := Real.rpow_nonneg (mul_nonneg zero_le_two
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2)))) _
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hT_nn _))
  have hp_row_le1 : p_row ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hT1 : 1 ≤ paretoT N := one_le_two.trans (paretoT_ge_two hN6)
    have h1 : ((N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have h2 : (paretoT N) ^ (-5 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
    have hT_nn : 0 ≤ paretoT N := Real.rpow_nonneg (mul_nonneg zero_le_two
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2)))) _
    have h12 : ((N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ) ≤ 1 :=
      calc ((N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ)
          ≤ 1 * (paretoT N) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT_nn _)
        _ ≤ 1 := by linarith
    dsimp [p_row]; linarith
  have hUnion_meas : MeasurableSet (⋃ i : Fin (N + 1), RowEv i) :=
    MeasurableSet.iUnion fun _ ↦ hRowSet_meas.preimage (measurable_pi_iff.mpr fun _ ↦
      measurable_pi_apply _)
  have hUnion_eq : (paretoMatMeasure N).real (⋃ i : Fin (N + 1), RowEv i) =
      1 - ∏ i : Fin (N + 1), (1 - (paretoMatMeasure N).real (RowEv i)) := by
    have hIndCompl := iIndepFun.iIndepSet_preimage hRowsInd (fun _ ↦ hRowSet_meas.compl)
    have hcompl_eq : (⋃ i : Fin (N + 1), RowEv i)ᶜ =
        ⋂ i ∈ (Finset.univ : Finset (Fin (N + 1))),
          ((fun x j ↦ x (i, j)) ⁻¹' RowSetᶜ) := by
      ext x; simp [RowEv]
    have hprod := hIndCompl.meas_biInter (Finset.univ : Finset (Fin (N + 1)))
    rw [← hcompl_eq] at hprod
    have hreal : (paretoMatMeasure N).real (⋃ i : Fin (N + 1), RowEv i)ᶜ =
        ∏ i : Fin (N + 1), (paretoMatMeasure N).real ((fun x j ↦ x (i, j)) ⁻¹' RowSetᶜ) := by
      rw [measureReal_def, hprod, ENNReal.toReal_prod]
      rfl
    have hlhs : (paretoMatMeasure N).real (⋃ i : Fin (N + 1), RowEv i)ᶜ =
        1 - (paretoMatMeasure N).real (⋃ i : Fin (N + 1), RowEv i) := by
      rw [measureReal_compl hUnion_meas, probReal_univ]
    have hrhs (i : Fin (N + 1)) :
        (paretoMatMeasure N).real ((fun x j ↦ x (i, j)) ⁻¹' RowSetᶜ) =
          1 - (paretoMatMeasure N).real (RowEv i) := by
      have hm : MeasurableSet (RowEv i) :=
        hRowSet_meas.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      rw [show (fun x j ↦ x (i, j)) ⁻¹' RowSetᶜ = (RowEv i)ᶜ from rfl,
        measureReal_compl hm, probReal_univ]
    simp_rw [hrhs] at hreal
    linarith
  have hprod_le : ∏ i : Fin (N + 1), (1 - (paretoMatMeasure N).real (RowEv i)) ≤
      (1 - p_row) ^ (N + 1) := by
    calc ∏ i : Fin (N + 1), (1 - (paretoMatMeasure N).real (RowEv i))
        ≤ ∏ _i : Fin (N + 1), (1 - p_row) :=
          Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr measureReal_le_one)
            (fun i _ ↦ sub_le_sub_left (hrow_ge i) 1)
      _ = (1 - p_row) ^ (N + 1) := by simp
  have hUnion_ge : ((N + 1 : ℕ) : ℝ) * p_row / (1 + ((N + 1 : ℕ) : ℝ) * p_row) ≤
      (paretoMatMeasure N).real (⋃ i : Fin (N + 1), RowEv i) := by
    have h1 := one_sub_pow_ge_div hp_row_nn hp_row_le1 (N + 1)
    linarith
  have hT_up : paretoT N ≤ 9 * (N + 2 : ℝ) ^ (1 / 16 : ℝ) := by
    have hlog_bd := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (N + 2 : ℝ))
      (by norm_num : (0 : ℝ) < 3 / 32)
    have h2log : 2 * Real.log (N + 2 : ℝ) ≤ (27 : ℝ) * (N + 2 : ℝ) ^ (3 / 32 : ℝ) := by
      have hpow_nn : 0 ≤ (N + 2 : ℝ) ^ (3 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
      linarith
    have hr : paretoT N ≤ ((27 : ℝ) * (N + 2 : ℝ) ^ (3 / 32 : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg zero_le_two (Real.log_nonneg (by
        exact_mod_cast (by omega : 1 ≤ N + 2)))) h2log (by norm_num)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), show (3 / 32 : ℝ) * (2 / 3) = 1 / 16 by norm_num,
      show (27 : ℝ) ^ (2 / 3 : ℝ) = ((3 : ℝ) ^ (3 : ℕ)) ^ (2 / 3 : ℝ) by norm_num,
      ← Real.rpow_natCast 3 3, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hr
    norm_num at hr; exact hr
  have hT_inv : (1 / 59049 : ℝ) * (N + 2 : ℝ) ^ (-5 / 16 : ℝ) ≤ (paretoT N) ^ (-5 : ℝ) := by
    have hT_pos : 0 < paretoT N := lt_of_lt_of_le (by norm_num) (paretoT_ge_two hN6)
    have hpow_le : (paretoT N) ^ (5 : ℝ) ≤ (9 * (N + 2 : ℝ) ^ (1 / 16 : ℝ)) ^ (5 : ℝ) :=
      Real.rpow_le_rpow hT_pos.le hT_up (by norm_num)
    have h95 : (9 : ℝ) ^ (5 : ℝ) = 59049 := by norm_num
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), show (1 / 16 : ℝ) * 5 = 5 / 16 by norm_num,
      h95] at hpow_le
    rw [show (-5 : ℝ) = -(5 : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
      show (-5 / 16 : ℝ) = -(5 / 16 : ℝ) by norm_num,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ N + 2)]
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hT_pos (5 : ℝ)) hpow_le
    have h59 : (59049 * (N + 2 : ℝ) ^ (5 / 16 : ℝ))⁻¹ =
        (1 / 59049 : ℝ) * ((N + 2 : ℝ) ^ (5 / 16 : ℝ))⁻¹ := by
      rw [mul_inv, one_div]
    linarith [hinv, h59]
  have hNp_ge : ((N + 2 : ℝ) ^ (-1 / 2 : ℝ)) ≤ ((N + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    push_cast; linarith
  have hprod_Np : ((N + 1 : ℕ) : ℝ) * p_row =
      (1 / 640 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ)) := by
    dsimp [p_row]
    rw [← mul_assoc]
    have hpow1 : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) =
        ((N + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one ((N + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc ((N + 1 : ℕ) : ℝ) * (1 / 640) *
          (((N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ))
        = (1 / 640 : ℝ) * ((((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) *
            (paretoT N) ^ (-5 : ℝ)) := by ring
      _ = (1 / 640 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ)) := by
          rw [hpow1]
  let d_N : ℝ := (1 / 640 : ℝ) * (1 / 59049) * (N + 2 : ℝ)⁻¹
  have hd_pos : 0 ≤ d_N := by positivity
  have hd_le1 : d_N ≤ 1 := by
    have hN2 : (1 : ℝ) ≤ N + 2 := by linarith
    have hinv1 : (N + 2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN2
    dsimp [d_N]; nlinarith
  have hd_le_Np : d_N ≤ ((N + 1 : ℕ) : ℝ) * p_row := by
    have hcomb : (N + 2 : ℝ)⁻¹ ≤ (N + 2 : ℝ) ^ (-1 / 2 : ℝ) * (N + 2 : ℝ) ^ (-5 / 16 : ℝ) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_neg_one (N + 2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1 : (1 / 59049 : ℝ) * (N + 2 : ℝ)⁻¹ ≤
        ((N + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ) := by
      calc (1 / 59049 : ℝ) * (N + 2 : ℝ)⁻¹
          ≤ (1 / 59049 : ℝ) * ((N + 2 : ℝ) ^ (-1 / 2 : ℝ) * (N + 2 : ℝ) ^ (-5 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hcomb (by norm_num)
        _ = (N + 2 : ℝ) ^ (-1 / 2 : ℝ) * ((1 / 59049 : ℝ) * (N + 2 : ℝ) ^ (-5 / 16 : ℝ)) := by
            ring
        _ ≤ ((N + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) * (paretoT N) ^ (-5 : ℝ) :=
            mul_le_mul hNp_ge hT_inv (by positivity) (Real.rpow_nonneg (by positivity) _)
    rw [hprod_Np]
    dsimp [d_N]
    nlinarith
  have hmon : d_N / (1 + d_N) ≤ ((N + 1 : ℕ) : ℝ) * p_row / (1 + ((N + 1 : ℕ) : ℝ) * p_row) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hhalf : c_ev * (N + 2 : ℝ)⁻¹ ≤ d_N / (1 + d_N) := by
    have heq : c_ev * (N + 2 : ℝ)⁻¹ = d_N / 2 := by dsimp [c_ev, d_N]; ring
    rw [heq, div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hmono_R : (paretoMatMeasure N).real (⋃ i : Fin (N + 1), RowEv i) ≤
      (paretoMatMeasure N).real (paretoRMat N) :=
    measureReal_mono hRowEv_sub (measure_ne_top (paretoMatMeasure N) _)
  dsimp only [c_ev] at hhalf
  linarith

private lemma paretoEvA_ae_frequently :
    ∀ᵐ ω₁ ∂paretoPA, ∃ᶠ (N : ℕ) in atTop, ω₁ ∈ paretoEvA N := by
  let c_ev : ℝ := (1 / 2 : ℝ) * (1 / 640) * (1 / 59049)
  have hc_ev_pos : 0 < c_ev := by norm_num [c_ev]
  have hIndA : iIndepFun (fun (N : ℕ) (ω₁ : paretoOmegaA) ↦ ω₁ N) paretoPA :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hIndEv : iIndepSet paretoEvA paretoPA :=
    iIndepFun.iIndepSet_preimage hIndA paretoRMat_meas
  have hEvA_meas (N : ℕ) : MeasurableSet (paretoEvA N) :=
    (paretoRMat_meas N).preimage (measurable_pi_apply N)
  have htop : ∑' N : ℕ, paretoPA (paretoEvA N) = ⊤ := by
    by_contra hne
    have hsum_le : ∀ S : Finset ℕ,
        ∑ N ∈ S, paretoPA.real (paretoEvA N) ≤ (∑' N : ℕ, paretoPA (paretoEvA N)).toReal := by
      intro S
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum (fun N _ ↦ measure_ne_top paretoPA _)]
      exact ENNReal.toReal_mono hne (sum_le_tsum S)
    have hsum : Summable (fun N : ℕ ↦ paretoPA.real (paretoEvA N)) :=
      summable_of_sum_le (fun _ ↦ ENNReal.toReal_nonneg) hsum_le
    have hsum6 : Summable (fun k : ℕ ↦ paretoPA.real (paretoEvA (k + 6))) :=
      (summable_nat_add_iff 6).mpr hsum
    have hsum_inv8 : Summable (fun k : ℕ ↦ ((k + 8 : ℕ) : ℝ)⁻¹) := by
      have hmul : Summable (fun k : ℕ ↦ c_ev * ((k + 8 : ℕ) : ℝ)⁻¹) := by
        refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum6
        rw [show ((k + 8 : ℕ) : ℝ) = ((k + 6 : ℕ) : ℝ) + 2 by push_cast; ring]
        exact paretoEvA_measureReal_ge (by omega)
      exact (summable_mul_left_iff hc_ev_pos.ne').mp hmul
    have hsum_inv : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := (summable_nat_add_iff 8).mp hsum_inv8
    exact Real.not_summable_natCast_inv hsum_inv
  have hlim1 : paretoPA (Filter.limsup paretoEvA atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hEvA_meas hIndEv htop
  have hlim_meas : MeasurableSet (Filter.limsup paretoEvA atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ hEvA_meas _
  have hc0 : paretoPA (Filter.limsup paretoEvA atTop)ᶜ = 0 := by
    rw [measure_compl hlim_meas (measure_ne_top paretoPA _), hlim1, measure_univ, tsub_self]
  have hae : ∀ᵐ ω₁ ∂paretoPA, ω₁ ∈ Filter.limsup paretoEvA atTop := by
    rw [ae_iff]; exact hc0
  refine hae.mono fun ω₁ hω₁ ↦ Filter.frequently_atTop.mpr fun n ↦ ?_
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω₁
  rcases Set.mem_iUnion.mp ((Set.mem_iInter.mp hω₁) n) with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hm with ⟨hnm, hmem⟩
  exact ⟨m, hnm, hmem⟩

private lemma pareto_step_lower {N : ℕ} (ω₁ : paretoOmegaA)
    (x₀N wN : Fin (N + 1) → ℝ) (hN : ω₁ ∈ paretoEvA N) :
    let A_mat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      fun i j ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ω₁ N (i, j)
    let f : ℕ → ℝ → ℝ → ℝ := fun _ h x ↦ h + x
    let g : ℕ → ℝ → ℝ → ℝ := fun _ b _ ↦ phi1 b
    ((N + 2 : ℕ) : ℝ) ≤ (N + 1 : ℝ)⁻¹ * ∑ i : Fin (N + 1),
      phi1 (ampVecU 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i 0) ∧
    ((N + 2 : ℕ) : ℝ) ≤ vecInner
      (ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0)
      (ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0) ∧
    ∀ α' : ℝ, 1 < α' → ((N + 2 : ℕ) : ℝ) ≤ (N + 1 : ℝ)⁻¹ * vecLpSum (2 + 2 * α')
      (projPerp (ampMatM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0)
        (ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0)) := by
  intro A_mat f g
  rcases hN with ⟨i₀, hi₀⟩
  change paretoT N ≤ |(Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), ω₁ N (i₀, j)| at hi₀
  have hb_eq : ampB 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀ =
      (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), ω₁ N (i₀, j) := by
    rw [ampB_zero]
    simp only [Matrix.mulVec, dotProduct, A_mat, mul_one, Finset.mul_sum]
  have hT_nn : 0 ≤ paretoT N := Real.rpow_nonneg (mul_nonneg zero_le_two
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2)))) _
  have hphi_i0 : ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤
      phi1 (ampB 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀) := by
    have hexp_eq : Real.exp ((paretoT N) ^ (3 / 2 : ℝ)) = ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
      have hlog_nn : 0 ≤ 2 * Real.log (N + 2 : ℝ) := mul_nonneg zero_le_two
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2)))
      rw [show (paretoT N) ^ (3 / 2 : ℝ) = ((2 * Real.log (N + 2 : ℝ)) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
        from rfl, ← Real.rpow_mul hlog_nn, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
        Real.rpow_one, mul_comm (2 : ℝ), ← Real.rpow_natCast ((N + 2 : ℕ) : ℝ) 2,
        Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
      norm_cast
    rw [← hexp_eq]
    exact exp_rpow_le_phi1 hT_nn (hb_eq ▸ hi₀)
  have hN2_ge1 : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 2)
  have hdiv_ge : ((N + 2 : ℕ) : ℝ) ≤ (N + 1 : ℝ)⁻¹ * ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
    have hNp : (0 : ℝ) < N + 1 := by positivity
    have hle : (N + 1 : ℝ) * ((N + 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
      have h12 : (N + 1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
      rw [sq]; exact mul_le_mul_of_nonneg_right h12 (by positivity)
    rw [inv_mul_eq_div, le_div_iff₀' hNp]
    exact hle
  have hphi_ge1 (i : Fin (N + 1)) :
      0 ≤ phi1 (ampVecU 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i 0) := (Real.exp_pos _).le
  have h1 : ((N + 2 : ℕ) : ℝ) ≤ (N + 1 : ℝ)⁻¹ * ∑ i : Fin (N + 1),
      phi1 (ampVecU 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i 0) := by
    have hterm : ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        phi1 (ampVecU 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀ 0) := by
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, ampVecU_castSucc, Fin.val_zero]
      exact hphi_i0
    have hsum := Finset.single_le_sum (fun i _ ↦ hphi_ge1 i) (Finset.mem_univ i₀)
    exact hdiv_ge.trans (mul_le_mul_of_nonneg_left (hterm.trans hsum) (by positivity))
  have h2 : ((N + 2 : ℕ) : ℝ) ≤ vecInner
      (ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0)
      (ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0) := by
    rw [vecInner_def]
    have hsum : (phi1 (ampB 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀)) ^ 2 ≤
        ∑ i : Fin (N + 1), ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i *
          ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i := by
      have hs := Finset.single_le_sum (fun i _ ↦ mul_self_nonneg
        (ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i)) (Finset.mem_univ i₀)
      rw [ampM_apply, ← sq] at hs
      exact hs
    have hsq : ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        (phi1 (ampB 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀)) ^ 2 := by
      have h1_le : 1 ≤ ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by nlinarith [hN2_ge1]
      nlinarith [hphi_i0]
    have hdiv_ge' : (N + 2 : ℝ) ≤ (N + 1 : ℝ)⁻¹ * ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
      calc (N + 2 : ℝ) = ((N + 2 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ _ := hdiv_ge
    push_cast
    exact hdiv_ge'.trans (mul_le_mul_of_nonneg_left (hsq.trans hsum) (by positivity))
  refine ⟨h1, h2, fun α' hα' ↦ ?_⟩
  rw [projPerp_zero_cols, vecLpSum_def]
  have hsum : |ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀| ^ (2 + 2 * α') ≤
      ∑ i : Fin (N + 1), |ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i| ^ (2 + 2 * α') :=
    Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)
  have hrpow_ge : ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤
      |ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀| ^ (2 + 2 * α') := by
    have h1_le : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by nlinarith [hN2_ge1]
    have habs : ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        |ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀| := by
      rw [ampM_apply]; dsimp only [g, phi1]; rw [abs_of_pos (Real.exp_pos _)]; exact hphi_i0
    have hp1 : 1 ≤ 2 + 2 * α' := by linarith
    calc ((N + 2 : ℕ) : ℝ) ^ (2 : ℕ) = (((N + 2 : ℕ) : ℝ) ^ (2 : ℕ)) ^ (1 : ℝ) :=
          (Real.rpow_one _).symm
      _ ≤ (((N + 2 : ℕ) : ℝ) ^ (2 : ℕ)) ^ (2 + 2 * α') :=
          Real.rpow_le_rpow_of_exponent_le h1_le hp1
      _ ≤ |ampM 1 A_mat (fun _ ↦ 1) x₀N wN f g 0 i₀| ^ (2 + 2 * α') :=
          Real.rpow_le_rpow (by positivity) habs (by linarith)
  exact hdiv_ge.trans (mul_le_mul_of_nonneg_left (hrpow_ge.trans hsum) (by positivity))

/-- Counterexample 2 refuting literal Theorem 1(b), (c), and (d) (`MainResult.tex:178-220`) even for
a $C^\infty$-smooth controlled function $\phi_b(b, w) = \exp((1 + b^2)^{3/4})$ under ALL Sections
I–III standing hypotheses with i.i.d. symmetric Pareto entries ($\alpha = 5 / 4 > 1$, mean `0`,
variance `1`, finite $(2 + 2\alpha) = 9 / 2$-th moment): at $t = 0$, the AMP empirical average of
$\phi_b(\mathbf{u}_i^0)$ and of $(m_i^0)^2$ and $(m_{\perp, i}^0)^{2 + 2\alpha'}$ diverge along an
almost-sure subsequence. -/
theorem theorem1_pareto_smooth_controlled_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n N_dim : ℕ → ℕ) (ρ α M σ₀ C_q : ℝ)
      (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
      (q₀ : (N : ℕ) → Fin (N_dim N) → ℝ)
      (x₀ : (N : ℕ) → Ω → Fin (N_dim N) → ℝ)
      (w : (N : ℕ) → Ω → Fin (n N) → ℝ)
      (f g : ℕ → ℝ → ℝ → ℝ) (μ_X0 μ_W : Measure ℝ)
      (φ_b : (Fin 2 → ℝ) → ℝ),
      0 < ρ ∧ 1 < α ∧ 0 < σ₀ ∧ Tendsto n atTop atTop ∧ Tendsto N_dim atTop atTop ∧
      (∀ N, 0 < n N ∧ 0 < N_dim N ∧ (n N : ℝ) / (N_dim N : ℝ) = ρ) ∧
      (∀ N, IsIndependentMeasurementMatrix P α M (A N)) ∧
      Tendsto (fun N ↦ vecSecondMoment (q₀ N) / ρ) atTop (𝓝 (σ₀ ^ 2)) ∧
      (∀ N, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q) ∧
      IsProbabilityMeasure μ_X0 ∧ IsProbabilityMeasure μ_W ∧
      measureMean μ_X0 = 0 ∧ measureVariance μ_X0 = 1 ∧
      measureMean μ_W = 0 ∧ measureVariance μ_W = 1 ∧
      (∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
        Integrable (fun x ↦ ψ ![x]) μ_X0 ∧ Integrable (fun y ↦ ψ ![y]) μ_W) ∧
      (∀ N, iIndepFun (fun j ω ↦ x₀ N ω j) P ∧
        ∀ j, HasLaw (fun ω ↦ x₀ N ω j) μ_X0 P) ∧
      (∀ N, iIndepFun (fun i ω ↦ w N ω i) P ∧
        ∀ i, HasLaw (fun ω ↦ w N ω i) μ_W P) ∧
      (∀ N, IndepFun (A N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧ IndepFun (x₀ N) (w N) P) ∧
      (∀ t : ℕ, (∀ y, Differentiable ℝ (fun z ↦ f t z y)) ∧
        (∀ y, Differentiable ℝ (fun z ↦ g t z y)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ f t (p 0) (p 1)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ g t (p 0) (p 1))) ∧
      (∀ t : ℕ, 0 < seSigma σ₀ ρ μ_X0 μ_W f g t ∧ 0 < seTau σ₀ ρ μ_X0 μ_W f g t) ∧
      ContDiff ℝ ⊤ φ_b ∧ IsControlledFunction φ_b ∧
      (∀ᵐ ω ∂P,
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (x₀ N ω))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_X0))) ∧
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N ω))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_W))) ∧
        (∃ᶠ (N : ℕ) in atTop, ((N + 2 : ℕ) : ℝ) ≤ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
          φ_b (ampVecU ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i)) ∧
        (¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
          φ_b (ampVecU ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i)) atTop (𝓝 L)) ∧
        (¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ vecInner
          (ampM ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0)
          (ampM ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0)) atTop (𝓝 L)) ∧
        (∀ α' : ℝ, 1 < α' → ¬ ∃ C : ℝ, ∀ᶠ (N : ℕ) in atTop,
          (n N : ℝ)⁻¹ * vecLpSum (2 + 2 * α')
            (projPerp (ampMatM ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0)
              (ampM ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0)) ≤ C)) := by
  classical
  have : IsProbabilityMeasure radXWP := isProbabilityMeasure_radXWP
  let Ω : Type := paretoOmegaA × RadXWOmega
  let P : Measure Ω := paretoPA.prod radXWP
  let A (N : ℕ) (ω : Ω) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    fun i j ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ω.1 N (i, j)
  let q₀ (N : ℕ) : Fin (N + 1) → ℝ := fun _ ↦ 1
  let x₀ (N : ℕ) (ω : Ω) : Fin (N + 1) → ℝ := (ω.2 N).1
  let w (N : ℕ) (ω : Ω) : Fin (N + 1) → ℝ := (ω.2 N).2
  let f (_ : ℕ) (h x : ℝ) : ℝ := h + x
  let g (_ : ℕ) (b _ : ℝ) : ℝ := phi1 b
  let φ_b : (Fin 2 → ℝ) → ℝ := fun u ↦ phi1 (u 0)
  have hA (N : ℕ) : IsIndependentMeasurementMatrix P (5 / 4 : ℝ) 10 (A N) := by
    have hmp : MeasurePreserving (fun ω : Ω ↦ ω.1 N) P (paretoMatMeasure N) :=
      (measurePreserving_eval_infinitePi paretoMatMeasure N).comp
        (measurePreserving_fst (ν := radXWP))
    exact isIndependentMeasurementMatrix_comp_measurePreserving (paretoMatMeasure_isIndep N)
      (fun i j ↦ measurable_const.mul (measurable_pi_apply (i, j))) hmp
  have hxw := prod_radXW_props (P₀ := paretoPA)
  have hind_mut (N : ℕ) :
      IndepFun (A N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧ IndepFun (x₀ N) (w N) P := by
    have hBm : Measurable (fun (z : paretoOmegaA) (i j : Fin (N + 1)) ↦
        (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * z N (i, j)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply N))
    exact prod_radXW_indepFun N hBm
  have hg_meas : Measurable (fun p : Fin 2 → ℝ ↦ g 0 (p 0) (p 1)) :=
    contDiff_phi1.continuous.measurable.comp (measurable_pi_apply 0)
  have hphi1_ge1 (b : ℝ) : 1 ≤ phi1 b := Real.one_le_exp (Real.rpow_nonneg (by positivity) _)
  have htau_ge1 (t : ℕ) : 1 ≤ seTau 1 1 rademacherMeasure rademacherMeasure f g t := by
    let c := seSigma 1 1 rademacherMeasure rademacherMeasure f g t
    have hint : Integrable (fun p : ℝ × ℝ ↦ (g t (c * p.1) p.2) ^ 2)
        ((gaussianReal 0 1).prod rademacherMeasure) :=
      integrable_sq_scale_gaussianReal_prod isControlledFunction_phi2 hg_meas c
        fun ψ _ _ ↦ integrable_rademacherMeasure _
    have h1_le : (1 : ℝ) ≤ seTauSq 1 1 rademacherMeasure rademacherMeasure f g t := by
      rw [seTauSq_def]
      calc (1 : ℝ) = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂((gaussianReal 0 1).prod rademacherMeasure) := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ q : ℝ × ℝ, (g t (c * q.1) q.2) ^ 2 ∂((gaussianReal 0 1).prod rademacherMeasure) :=
            integral_mono (integrable_const _) hint fun q ↦ by
              dsimp only [g]; nlinarith [hphi1_ge1 (c * q.1)]
    rw [seTau_def]; exact Real.one_le_sqrt.mpr h1_le
  have hsigma_ge1 (t : ℕ) : 1 ≤ seSigma 1 1 rademacherMeasure rademacherMeasure f g t := by
    cases t with
    | zero => rw [seSigma_zero]
    | succ k =>
      rw [seSigma_succ, seSigmaSq_succ, div_one,
        integral_sq_add_rademacher (seTau 1 1 rademacherMeasure rademacherMeasure f g k)]
      have hsq := sq_nonneg (seTau 1 1 rademacherMeasure rademacherMeasure f g k)
      exact Real.one_le_sqrt.mpr (by linarith)
  have hn_top : Tendsto (fun N : ℕ ↦ N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hvar_rad : measureVariance rademacherMeasure = 1 := by
    rw [measureVariance_def, measureMean_def, integral_id_rademacherMeasure]
    simp only [sub_zero, integral_rademacherMeasure]; norm_num
  have hφ_smooth : ContDiff ℝ ⊤ φ_b :=
    contDiff_phi1.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff
  have hg_diff : ∀ (_ : ℕ) (_ : ℝ), Differentiable ℝ (fun z : ℝ ↦ phi1 z) :=
    fun _ _ ↦ contDiff_phi1.differentiable (by simp)
  have hlim_ae : ∀ᵐ ω ∂P, ∃ᶠ (N : ℕ) in atTop, ω.1 ∈ paretoEvA N :=
    (measurePreserving_fst (μ := paretoPA) (ν := radXWP)).quasiMeasurePreserving.ae
      paretoEvA_ae_frequently
  refine ⟨Ω, inferInstance, P, inferInstance, fun N ↦ N + 1, fun N ↦ N + 1, 1, 5 / 4, 10, 1, 1,
    A, q₀, x₀, w, f, g, rademacherMeasure, rademacherMeasure, φ_b, one_pos, by norm_num, one_pos,
    hn_top, hn_top, fun N ↦ ⟨Nat.succ_pos N, Nat.succ_pos N, div_self (by positivity)⟩, hA,
    ?_, fun N ↦ ?_, inferInstance, inferInstance, integral_id_rademacherMeasure, hvar_rad,
    integral_id_rademacherMeasure, hvar_rad,
    fun ψ _ _ ↦ ⟨integrable_rademacherMeasure _, integrable_rademacherMeasure _⟩,
    fun N ↦ ⟨hxw.1 N, hxw.2.1 N⟩, fun N ↦ ⟨hxw.2.2.1 N, hxw.2.2.2.1 N⟩, hind_mut,
    fun _ ↦ ⟨fun y ↦ differentiable_id.add_const y, fun _ ↦ hg_diff 0 0,
      (isControlledFunction_apply 0).add (isControlledFunction_apply 1),
      isControlledFunction_phi2⟩,
    fun t ↦ ⟨by linarith [hsigma_ge1 t], by linarith [htau_ge1 t]⟩,
    hφ_smooth, isControlledFunction_phi2, ?_⟩
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    have hNp : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [q₀, vecSecondMoment_def, div_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ hNp).symm
  · have hNp : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [q₀, vecLpSum_def, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ hNp).le
  · filter_upwards [hxw.2.2.2.2, hlim_ae] with ω ⟨_, _, _, hedx, hedw⟩ hfreq
    have hnot_lim (s : ℕ → ℝ) (hs : ∃ᶠ (N : ℕ) in atTop, ((N + 2 : ℕ) : ℝ) ≤ s N) :
        ¬ ∃ L : ℝ, Tendsto s atTop (𝓝 L) := by
      rintro ⟨L, hL⟩
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hL).2 (L + 1) (lt_add_one L))
      obtain ⟨N, hN_ge, hN_le⟩ := hs.forall_exists_of_atTop (max M (Nat.ceil (max L 0) + 1))
      have hNM : M ≤ N := (le_max_left _ _).trans hN_ge
      have hNL : L + 1 < ((N + 2 : ℕ) : ℝ) := by
        have h1 : (Nat.ceil (max L 0) + 1 : ℕ) ≤ N := (le_max_right _ _).trans hN_ge
        have h2 : max L 0 ≤ (Nat.ceil (max L 0) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (max L 0) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        have h4 : L ≤ max L 0 := le_max_left L 0
        push_cast; linarith
      linarith [hM N hNM, hN_le]
    have hfreq1 : ∃ᶠ (N : ℕ) in atTop, ((N + 2 : ℕ) : ℝ) ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
          φ_b (ampVecU 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i) := by
      dsimp only [φ_b, A, q₀, f, g]
      exact hfreq.mono fun N hN ↦ by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (pareto_step_lower ω.1 (x₀ N ω) (w N ω) hN).1
    have hfreq2 : ∃ᶠ (N : ℕ) in atTop, ((N + 2 : ℕ) : ℝ) ≤
        vecInner (ampM 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0)
          (ampM 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0) := by
      dsimp only [A, q₀, f, g]
      exact hfreq.mono fun N hN ↦ (pareto_step_lower ω.1 (x₀ N ω) (w N ω) hN).2.1
    refine ⟨hedx, hedw, hfreq1, hnot_lim _ hfreq1, hnot_lim _ hfreq2, fun α' hα' ⟨C, hC⟩ ↦ ?_⟩
    rw [eventually_atTop] at hC
    rcases hC with ⟨M, hM⟩
    obtain ⟨N, hN_ge, hN_ev⟩ := hfreq.forall_exists_of_atTop (max M (Nat.ceil (max C 0) + 1))
    have hbd := (pareto_step_lower ω.1 (x₀ N ω) (w N ω) hN_ev).2.2 α' hα'
    have hNC : C < ((N + 2 : ℕ) : ℝ) := by
      have h1 : (Nat.ceil (max C 0) + 1 : ℕ) ≤ N := (le_max_right _ _).trans hN_ge
      have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max C 0) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      have h4 : C ≤ max C 0 := le_max_left C 0
      push_cast; linarith
    have hCN := hM N ((le_max_left _ _).trans hN_ge)
    dsimp only [A, q₀, f, g] at hCN
    push_cast at hCN hbd hNC
    linarith

end

end Papers.arxiv_2305_08754
