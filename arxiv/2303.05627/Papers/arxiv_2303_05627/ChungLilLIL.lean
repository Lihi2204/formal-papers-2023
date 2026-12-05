module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_05627.Estimators

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Concentration.DkwQuantile
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Marginal Chung-Style Uniform Law of the Iterated Logarithm

This module establishes the almost sure marginal uniform Chung-style law of the iterated logarithm
(`ae_eventually_sup_abs_marginalEmpCdf_sub_le`) via a countable-rational first-hit
Ottaviani–Skorokhod inequality, the distribution-free Dvoretzky–Kiefer–Wolfowitz bound on dyadic
blocks `2^k`, and the first Borel–Cantelli lemma.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2303_05627

private lemma measurable_sum_Iic_sub {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    {s : Finset ℕ} (hmem : ∀ i ∈ s, Measurable (Y i)) (t c : ℝ) :
    Measurable (fun ω ↦ ∑ i ∈ s, ((Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - c)) :=
  Finset.measurable_sum s fun i hi ↦
    ((measurable_const.indicator measurableSet_Iic).comp (hmem i hi)).sub measurable_const

private lemma measurableSet_ottaviani_H {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    {r : ℕ} (hmem : ∀ i < r, Measurable (Y i)) (c_cdf : ℝ → ℝ) (q₀ : ℚ) (α : ℝ) :
    MeasurableSet {ω : Ω |
      (∀ r' ∈ Finset.Ico 1 r, ∀ q' : ℚ, |∑ i ∈ Finset.range r',
        ((Set.Iic (q' : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q')| ≤ 2 * α) ∧
      (∀ q' : ℚ, Encodable.encode q' < Encodable.encode q₀ → |∑ i ∈ Finset.range r,
        ((Set.Iic (q' : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q')| ≤ 2 * α) ∧
      2 * α < |∑ i ∈ Finset.range r,
        ((Set.Iic (q₀ : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q₀)|} := by
  have hm {r' : ℕ} (hr' : r' ≤ r) (q' : ℚ) :
      Measurable (fun ω ↦ |∑ i ∈ Finset.range r',
        ((Set.Iic (q' : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q')|) :=
    continuous_abs.measurable.comp (measurable_sum_Iic_sub
      (fun i hi ↦ hmem i (lt_of_lt_of_le (Finset.mem_range.mp hi) hr')) _ _)
  have h1 : MeasurableSet {ω : Ω | ∀ r' ∈ Finset.Ico 1 r, ∀ q' : ℚ,
      |∑ i ∈ Finset.range r',
        ((Set.Iic (q' : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q')| ≤ 2 * α} := by
    rw [show {ω : Ω | ∀ r' ∈ Finset.Ico 1 r, ∀ q' : ℚ, |∑ i ∈ Finset.range r',
          ((Set.Iic (q' : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q')| ≤ 2 * α} =
        ⋂ r' : ↥(Finset.Ico 1 r), ⋂ q' : ℚ, {ω : Ω | |∑ i ∈ Finset.range r'.1,
          ((Set.Iic (q' : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q')| ≤ 2 * α} by
      ext; simp]
    exact MeasurableSet.iInter fun r' ↦ MeasurableSet.iInter fun q' ↦
      measurableSet_le (hm (Finset.mem_Ico.mp r'.2).2.le q') measurable_const
  have h2 : MeasurableSet {ω : Ω | ∀ q' : ℚ,
      Encodable.encode q' < Encodable.encode q₀ → |∑ i ∈ Finset.range r,
        ((Set.Iic (q' : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q')| ≤ 2 * α} := by
    rw [show {ω : Ω | ∀ q' : ℚ, Encodable.encode q' < Encodable.encode q₀ →
          |∑ i ∈ Finset.range r,
            ((Set.Iic (q' : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q')| ≤ 2 * α} =
        ⋂ q' : {q' : ℚ // Encodable.encode q' < Encodable.encode q₀},
          {ω : Ω | |∑ i ∈ Finset.range r,
            ((Set.Iic (q'.1 : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q'.1)| ≤ 2 * α} by
      ext; simp]
    exact MeasurableSet.iInter fun q' ↦ measurableSet_le (hm le_rfl q'.1) measurable_const
  convert (h1.inter h2).inter
    (measurableSet_lt (measurable_const (a := 2 * α)) (hm le_rfl q₀)) using 1
  ext; simp [and_assoc]

private lemma measurableSet_ottaviani_B {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    {r N : ℕ} (hmem : ∀ i ∈ Finset.Ico r N, Measurable (Y i)) (c_cdf : ℝ → ℝ) (q₀ : ℚ)
    (α : ℝ) :
    MeasurableSet {ω : Ω | |∑ i ∈ Finset.Ico r N,
      ((Set.Iic (q₀ : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) - c_cdf q₀)| < α} :=
  measurableSet_lt (continuous_abs.measurable.comp (measurable_sum_Iic_sub hmem _ _))
    measurable_const

private theorem ottaviani_empCdf_prefix_rat
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : ProbabilityTheory.iIndepFun Y μ) {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hY_map : ∀ i, μ.map (Y i) = Q) {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (hNα : (N : ℝ) ≤ 2 * α ^ 2) :
    μ.real {ω : Ω | ∃ r ∈ Finset.Icc 1 N, ∃ t : ℝ, 2 * α <
      |∑ i ∈ Finset.range r,
        ((Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - ProbabilityTheory.cdf Q t)|} ≤
      2 * μ.real {ω : Ω | α ≤ (N : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦ Y i ω) :
          Measure ℝ) Q} := by
  classical
  have hN : 1 ≤ N := NeZero.pos N
  let Z (t : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
    (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - ProbabilityTheory.cdf Q t
  let S (r : ℕ) (ω : Ω) (t : ℝ) : ℝ := ∑ i ∈ Finset.range r, Z t i ω
  let emp (r : ℕ) (hr : 1 ≤ r) (ω : Ω) : Measure ℝ :=
    let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin r ↦ Y i ω) : Measure ℝ)
  have hS_eq {r : ℕ} (hr : 1 ≤ r) (ω : Ω) (t : ℝ) :
      |S r ω t| =
        (r : ℝ) * |ProbabilityTheory.cdf (emp r hr ω) t - ProbabilityTheory.cdf Q t| := by
    let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hcdf : ProbabilityTheory.cdf (emp r hr ω) t =
        (r : ℝ)⁻¹ * ∑ i ∈ Finset.range r, (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) := by
      dsimp only [emp]
      rw [← ProbabilityTheory.empiricalCdfOfFintype_def,
        ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω))]
    rw [← abs_of_pos hr_pos, ← abs_mul, hcdf]
    congr 1; simp only [S, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
  let E_all : Set Ω := {ω : Ω | ∃ r ∈ Finset.Icc 1 N, ∃ t : ℝ, 2 * α < |S r ω t|}
  let E_rat : Set Ω := {ω : Ω | ∃ r ∈ Finset.Icc 1 N, ∃ q : ℚ, 2 * α < |S r ω q|}
  have hE_eq : E_all = E_rat := by
    ext ω; constructor
    · rintro ⟨r, hr, t, ht⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hks : 2 * α < (r : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist (emp r hr1 ω) Q :=
        ht.trans_le (hS_eq hr1 ω t ▸ mul_le_mul_of_nonneg_left
          (ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _) hr_pos.le)
      rw [ProbabilityTheory.kolmogorovSmirnovDist_eq_sSup_rat] at hks
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ :=
        exists_lt_of_lt_csSup (Set.range_nonempty _) ((div_lt_iff₀' hr_pos).mpr hks)
      exact ⟨r, hr, q, (hS_eq hr1 ω q).symm ▸ (div_lt_iff₀' hr_pos).mp hq⟩
    · rintro ⟨r, hr, q, hq⟩; exact ⟨r, hr, (q : ℝ), hq⟩
  let ι : Type := ↥(Finset.Icc 1 N) × ℚ
  let H (p : ι) : Set Ω := {ω : Ω |
    (∀ r' ∈ Finset.Ico 1 p.1.1, ∀ q' : ℚ, |S r' ω q'| ≤ 2 * α) ∧
    (∀ q' : ℚ, Encodable.encode q' < Encodable.encode p.2 → |S p.1.1 ω q'| ≤ 2 * α) ∧
    2 * α < |S p.1.1 ω p.2|}
  let B (p : ι) : Set Ω := {ω : Ω | |S N ω p.2 - S p.1.1 ω p.2| < α}
  have hZ_meas (t : ℝ) (i : ℕ) : Measurable (Z t i) :=
    ((measurable_const.indicator measurableSet_Iic).comp (hY_meas i)).sub measurable_const
  have hZ_bd (t : ℝ) (i : ℕ) (ω : Ω) : |Z t i ω| ≤ 1 := by
    have h0 : 0 ≤ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) := by
      by_cases h : Y i ω ≤ t <;> simp [h]
    have h1 : (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) ≤ 1 := by
      by_cases h : Y i ω ≤ t <;> simp [h]
    exact abs_sub_le_iff.mpr
      ⟨by linarith [ProbabilityTheory.cdf_nonneg Q t],
       by linarith [ProbabilityTheory.cdf_le_one Q t]⟩
  have hZ_memLp (t : ℝ) (i : ℕ) : MemLp (Z t i) 2 μ :=
    MemLp.of_bound (hZ_meas t i).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hZ_bd t i ω)
  have hint1 (t : ℝ) (i : ℕ) :
      Integrable (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω)) μ := by
    have hpre : (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω)) =
        (Y i ⁻¹' Set.Iic t).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : Y i ω ≤ t <;> simp [h]
    rw [hpre]; exact (integrable_const (1 : ℝ)).indicator ((hY_meas i) measurableSet_Iic)
  have hI_int (t : ℝ) (i : ℕ) :
      ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) ∂μ = ProbabilityTheory.cdf Q t := by
    have hpre : (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω)) =
        (Y i ⁻¹' Set.Iic t).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : Y i ω ≤ t <;> simp [h]
    rw [hpre, integral_indicator_one ((hY_meas i) measurableSet_Iic),
      ← map_measureReal_apply (hY_meas i) measurableSet_Iic, hY_map i,
      ProbabilityTheory.cdf_eq_real]
  have hZ_mean (t : ℝ) (i : ℕ) : ∫ ω, Z t i ω ∂μ = 0 := by
    rw [show Z t i = fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) -
          ProbabilityTheory.cdf Q t from rfl,
      integral_sub (hint1 t i) (integrable_const _), hI_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul, sub_self]
  have hZ_sq (t : ℝ) (i : ℕ) : ∫ ω, ‖Z t i ω‖ ^ 2 ∂μ ≤ 1 / 4 := by
    have hsq (ω : Ω) : ‖Z t i ω‖ ^ 2 = (1 - 2 * ProbabilityTheory.cdf Q t) *
        (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) + ProbabilityTheory.cdf Q t ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [Z]
      by_cases h : Y i ω ≤ t
      · simp [h]; ring
      · simp [h]
    simp_rw [hsq]
    rw [integral_add ((hint1 t i).const_mul _) (integrable_const _), integral_const_mul, hI_int,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    linarith [sq_nonneg (ProbabilityTheory.cdf Q t - 1 / 2)]
  have hB_ge (p : ι) : ENNReal.ofReal (1 / 2) ≤ μ (B p) := by
    let r : ℕ := p.1.1
    have hrN : r ≤ N := (Finset.mem_Icc.mp p.1.2).2
    have hdiff_eq (ω : Ω) : S N ω p.2 - S r ω p.2 = ∑ i ∈ Finset.Ico r N, Z (p.2 : ℝ) i ω := by
      dsimp only [S]; rw [← Finset.sum_range_add_sum_Ico _ hrN, add_sub_cancel_left]
    have hsum_memLp : MemLp (fun ω ↦ ∑ i ∈ Finset.Ico r N, Z (p.2 : ℝ) i ω) 2 μ :=
      memLp_finsetSum (Finset.Ico r N) fun i _ ↦ hZ_memLp p.2 i
    have h_ortho : ∫ ω, ‖∑ i ∈ Finset.Ico r N, Z (p.2 : ℝ) i ω‖ ^ 2 ∂μ =
        ∑ i ∈ Finset.Ico r N, ∫ ω, ‖Z (p.2 : ℝ) i ω‖ ^ 2 ∂μ :=
      TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (fun i _ ↦ hZ_memLp p.2 i)
        (fun i _ ↦ hZ_mean p.2 i) fun i _ j _ hij ↦
          (hY_indep.indepFun hij).comp
            ((measurable_const.indicator measurableSet_Iic).sub measurable_const)
            ((measurable_const.indicator measurableSet_Iic).sub measurable_const)
    have hvar_le : ∫ ω, ‖S N ω p.2 - S r ω p.2‖ ^ 2 ∂μ ≤ (N : ℝ) / 4 := by
      simp_rw [hdiff_eq, h_ortho]
      calc ∑ i ∈ Finset.Ico r N, ∫ ω, ‖Z (p.2 : ℝ) i ω‖ ^ 2 ∂μ
          ≤ ∑ _i ∈ Finset.Ico r N, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hZ_sq p.2 i
        _ = ((Finset.Ico r N).card : ℝ) * (1 / 4 : ℝ) := by simp
        _ ≤ (N : ℝ) * (1 / 4 : ℝ) := by
            gcongr; exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico r N).card ≤ N)
        _ = (N : ℝ) / 4 := by ring
    have hcheb : μ (B p)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
      have hcompl : (B p)ᶜ = {ω : Ω | α ≤ ‖S N ω p.2 - S r ω p.2‖} := by
        ext ω; simp [B, r, Real.norm_eq_abs]
      rw [hcompl]
      have hint_sq : Integrable (fun ω ↦ ‖S N ω p.2 - S r ω p.2‖ ^ 2) μ := by
        simpa only [hdiff_eq, Real.norm_eq_abs, sq_abs] using hsum_memLp.integrable_sq
      refine (TauCeti.meas_ge_le_integral_norm_sq_div_sq hint_sq hα).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_iff₀ (sq_pos_of_pos hα)]
      calc ∫ ω, ‖S N ω p.2 - S r ω p.2‖ ^ 2 ∂μ ≤ (N : ℝ) / 4 := hvar_le
        _ ≤ (1 / 2) * α ^ 2 := by linarith
    have hB_meas : MeasurableSet (B p) :=
      measurableSet_lt (continuous_abs.measurable.comp ((Finset.measurable_sum _ fun i _ ↦
        hZ_meas p.2 i).sub (Finset.measurable_sum _ fun i _ ↦ hZ_meas p.2 i))) measurable_const
    have hreal : 1 / 2 ≤ μ.real (B p) := by
      have hc := probReal_compl_eq_one_sub hB_meas (μ := μ)
      have hcr : μ.real (B p)ᶜ ≤ 1 / 2 := by
        simpa [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      linarith
    rw [← ofReal_measureReal (μ := μ) (s := B p)]; exact ENNReal.ofReal_le_ofReal hreal
  have hH_disj : Pairwise (Function.onFun Disjoint H) := by
    intro p₁ p₂ hne
    rcases lt_trichotomy p₁.1.1 p₂.1.1 with hr | hr | hr
    · refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
      have hr1 : p₁.1.1 ∈ Finset.Ico 1 p₂.1.1 :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp p₁.1.2).1, hr⟩
      exact not_lt_of_ge (h₂.1 p₁.1.1 hr1 p₁.2) h₁.2.2
    · have hq_ne : p₁.2 ≠ p₂.2 := fun hq ↦ hne (Prod.ext (Subtype.ext hr) hq)
      rcases lt_or_gt_of_ne (Encodable.encode_injective.ne hq_ne) with hlt | hgt
      · refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
        exact not_lt_of_ge (hr ▸ h₂.2.1 p₁.2 hlt) h₁.2.2
      · refine Set.disjoint_right.mpr fun ω h₂ h₁ ↦ ?_
        exact not_lt_of_ge (hr ▸ h₁.2.1 p₂.2 hgt) h₂.2.2
    · refine Set.disjoint_right.mpr fun ω h₂ h₁ ↦ ?_
      have hr2 : p₂.1.1 ∈ Finset.Ico 1 p₁.1.1 :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp p₂.1.2).1, hr⟩
      exact not_lt_of_ge (h₁.1 p₂.1.1 hr2 p₂.2) h₂.2.2
  have hH_union : (⋃ p : ι, H p) = E_rat := by
    ext ω; constructor
    · rintro ⟨_, ⟨⟨p, rfl⟩, hp⟩⟩; exact ⟨p.1.1, p.1.2, p.2, hp.2.2⟩
    · rintro ⟨r, hr, q, hq⟩
      have hex_r : ∃ r' : ℕ, 1 ≤ r' ∧ r' ≤ N ∧ ∃ q' : ℚ, 2 * α < |S r' ω q'| :=
        ⟨r, (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2, q, hq⟩
      let r₀ : ℕ := Nat.find hex_r
      have hr₀_spec := Nat.find_spec hex_r
      have hex_k : ∃ k : ℕ, ∃ q' : ℚ, Encodable.encode q' = k ∧ 2 * α < |S r₀ ω q'| := by
        obtain ⟨q', hq'⟩ := hr₀_spec.2.2; exact ⟨Encodable.encode q', q', rfl, hq'⟩
      obtain ⟨q₀, hq₀_enc, hq₀_gt⟩ := Nat.find_spec hex_k
      refine Set.mem_iUnion.mpr ⟨(⟨r₀, Finset.mem_Icc.mpr ⟨hr₀_spec.1, hr₀_spec.2.1⟩⟩, q₀),
        fun r' hr' q' ↦ ?_, fun q' hlt ↦ ?_, hq₀_gt⟩
      · by_contra! hlt
        exact Nat.find_min hex_r (Finset.mem_Ico.mp hr').2
          ⟨(Finset.mem_Ico.mp hr').1, (Finset.mem_Ico.mp hr').2.le.trans hr₀_spec.2.1, q', hlt⟩
      · by_contra! hgt
        exact Nat.find_min hex_k (hq₀_enc ▸ hlt) ⟨q', rfl, hgt⟩
  have hH_meas_block (p : ι) :
      @MeasurableSet Ω (TauCeti.Probability.blockSigma Y {i | i < p.1.1}) (H p) :=
    @measurableSet_ottaviani_H Ω (TauCeti.Probability.blockSigma Y {i | i < p.1.1}) Y p.1.1
      (fun _ hi ↦ TauCeti.Probability.measurable_blockSigma_of_mem hi)
      (ProbabilityTheory.cdf Q) p.2 α
  have hB_meas_block (p : ι) :
      @MeasurableSet Ω (TauCeti.Probability.blockSigma Y {i | p.1.1 ≤ i}) (B p) := by
    have hrN : p.1.1 ≤ N := (Finset.mem_Icc.mp p.1.2).2
    have hBeq : B p = {ω : Ω | |∑ i ∈ Finset.Ico p.1.1 N,
        ((Set.Iic (p.2 : ℝ)).indicator (1 : ℝ → ℝ) (Y i ω) -
          ProbabilityTheory.cdf Q p.2)| < α} := by
      ext ω; simp only [B, Set.mem_ofPred_eq, S, Z, ← Finset.sum_range_add_sum_Ico _ hrN,
        add_sub_cancel_left]
    rw [hBeq]
    exact @measurableSet_ottaviani_B Ω (TauCeti.Probability.blockSigma Y {i | p.1.1 ≤ i})
      Y p.1.1 N (fun _ hi ↦ TauCeti.Probability.measurable_blockSigma_of_mem
        (Finset.mem_Ico.mp hi).1) (ProbabilityTheory.cdf Q) p.2 α
  have hH_meas (p : ι) : MeasurableSet (H p) :=
    TauCeti.Probability.blockSigma_le {i | i < p.1.1} (fun i _ ↦ hY_meas i) _ (hH_meas_block p)
  have hB_meas (p : ι) : MeasurableSet (B p) :=
    TauCeti.Probability.blockSigma_le {i | p.1.1 ≤ i} (fun i _ ↦ hY_meas i) _ (hB_meas_block p)
  have h_indep_HB (p : ι) : μ (H p ∩ B p) = μ (H p) * μ (B p) := by
    have hdisj : Disjoint {i : ℕ | i < p.1.1} {i : ℕ | p.1.1 ≤ i} :=
      Set.disjoint_left.mpr fun _ hi1 hi2 ↦
        not_le_of_gt (Set.mem_ofPred_eq.mp hi1) (Set.mem_ofPred_eq.mp hi2)
    exact ((TauCeti.Probability.indep_blockSigma_of_disjoint hY_indep hY_meas
      hdisj).indepSet_of_measurableSet (hH_meas_block p) (hB_meas_block p)).measure_inter_eq_mul
  have h_sub : (⋃ p : ι, H p ∩ B p) ⊆
      {ω : Ω | α ≤ (N : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist (emp N hN ω) Q} := by
    rintro ω hω
    obtain ⟨p, hpH, hpB⟩ := Set.mem_iUnion.mp hω
    have hN_abs : α < |S N ω p.2| := by
      have h1 := hpH.2.2; have h2 : |S N ω p.2 - S p.1.1 ω p.2| < α := hpB
      linarith [abs_sub_abs_le_abs_sub (S p.1.1 ω p.2) (S N ω p.2),
        abs_sub_comm (S p.1.1 ω p.2) (S N ω p.2)]
    rw [hS_eq hN ω p.2] at hN_abs
    exact hN_abs.le.trans (mul_le_mul_of_nonneg_left
      (ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _) (Nat.cast_nonneg N))
  have h_enn : ENNReal.ofReal (1 / 2) * μ E_all ≤
      μ {ω : Ω | α ≤ (N : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist (emp N hN ω) Q} := by
    calc ENNReal.ofReal (1 / 2) * μ E_all
        = ENNReal.ofReal (1 / 2) * ∑' p : ι, μ (H p) := by
          rw [hE_eq, ← hH_union, measure_iUnion hH_disj hH_meas]
      _ = ∑' p : ι, ENNReal.ofReal (1 / 2) * μ (H p) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' p : ι, μ (B p) * μ (H p) :=
          tsum_le_tsum fun p ↦ mul_le_mul_of_nonneg_right (hB_ge p) bot_le
      _ = ∑' p : ι, μ (H p ∩ B p) := tsum_congr fun p ↦ by rw [h_indep_HB p, mul_comm]
      _ = μ (⋃ p : ι, H p ∩ B p) :=
          (measure_iUnion (fun _ _ hne ↦ (hH_disj hne).mono inter_subset_left inter_subset_left)
            fun p ↦ (hH_meas p).inter (hB_meas p)).symm
      _ ≤ μ {ω : Ω | α ≤ (N : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist (emp N hN ω) Q} :=
          measure_mono h_sub
  have h_real := ENNReal.toReal_mono (measure_ne_top μ _) h_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def,
    ← measureReal_def] at h_real
  linarith

private theorem summable_dkw_dyadic :
    Summable (fun k : ℕ ↦ 2 * ProbabilityTheory.dkwConst *
      (Real.log 2) ^ (-(75 / 32 : ℝ)) * (k : ℝ) ^ (-(75 / 32 : ℝ))) := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 75 / 32)).mul_left
    (2 * ProbabilityTheory.dkwConst * (Real.log 2) ^ (-(75 / 32 : ℝ)))
  exact h.congr fun k ↦ by rw [Real.rpow_neg (Nat.cast_nonneg k)]

/-- **Marginal Chung-style uniform law of the iterated logarithm**: for i.i.d. random vectors
`X : ℕ → Ω → Fin d → ℝ` and coordinate `m : Fin d`, almost surely eventually
`sup_{t ∈ ℝ} |F_{mn}(t) - F_m(t)| ≤ C * √(log log n / n)`. -/
theorem ae_eventually_sup_abs_marginalEmpCdf_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (m : Fin d) {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, μ.map (X i) = μ.map (X 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ t : ℝ,
      |marginalEmpCdf n (fun i ↦ X i ω) m t -
        ProbabilityTheory.cdf (μ.map (fun ω' ↦ X 0 ω' m)) t| ≤
        C * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  classical
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω m
  let Q : Measure ℝ := μ.map (Y 0)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (measurable_pi_apply m).comp (hX_meas i)
  have hY_indep : ProbabilityTheory.iIndepFun Y μ :=
    hX_indep.comp (fun _ u ↦ u m) fun _ ↦ measurable_pi_apply m
  have hY_map : ∀ i, μ.map (Y i) = Q := fun i ↦ by
    dsimp only [Q, Y]
    rw [show (fun ω ↦ X i ω m) = (fun f : Fin d → ℝ ↦ f m) ∘ X i from rfl,
      show (fun ω ↦ X 0 ω m) = (fun f : Fin d → ℝ ↦ f m) ∘ X 0 from rfl,
      ← Measure.map_map (measurable_pi_apply m) (hX_meas i), hX_ident i,
      Measure.map_map (measurable_pi_apply m) (hX_meas 0)]
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hY_meas 0).aemeasurable).mpr inferInstance
  let α : ℕ → ℝ := fun k ↦
    10 * Real.sqrt ((2 ^ k : ℝ) * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)))
  let E : ℕ → Set Ω := fun k ↦
    {ω : Ω | ∃ r ∈ Finset.Icc 1 (2 ^ k), ∃ t : ℝ, 2 * α k <
      |∑ i ∈ Finset.range r,
        ((Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - ProbabilityTheory.cdf Q t)|}
  have hE_le : ∀ k ≥ 4, μ.real (E k) ≤ 2 * ProbabilityTheory.dkwConst *
      (Real.log 2) ^ (-(75 / 32 : ℝ)) * (k : ℝ) ^ (-(75 / 32 : ℝ)) := by
    intro k hk
    have h2k_16 : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hll_gt : 1 < Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) :=
      ProbabilityTheory.one_lt_log_log_of_sixteen_le h2k_16
    have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
    have hα_pos : 0 < α k := by
      dsimp only [α]
      exact mul_pos (by norm_num)
        (Real.sqrt_pos.mpr (mul_pos (by positivity) (lt_trans zero_lt_one hll_gt)))
    have hα_sq : α k ^ 2 = 100 * (2 ^ k : ℝ) * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) := by
      dsimp only [α]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
      norm_num; ring
    have hNα : ((2 ^ k : ℕ) : ℝ) ≤ 2 * α k ^ 2 := by
      push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    let _ : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
    have h_ott := ottaviani_empCdf_prefix_rat hY_meas hY_indep hY_map hα_pos hNα
    have h_dkw := ProbabilityTheory.measureReal_kolmogorovSmirnovDist_iid_ge_le
      (κ := Fin (2 ^ k)) (X := fun (i : Fin (2 ^ k)) ↦ Y i)
      (hY_indep.precomp Fin.val_injective) (fun i ↦ hY_meas i) (fun i ↦ hY_map i)
      (ε := α k / ((2 ^ k : ℕ) : ℝ)) (div_nonneg hα_pos.le h2k_pos.le)
    rw [Fintype.card_fin] at h_dkw
    have hset_eq : {ω : Ω | α k ≤ ((2 ^ k : ℕ) : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (2 ^ k) ↦ Y i ω) : Measure ℝ)
        Q} = {ω : Ω | α k / ((2 ^ k : ℕ) : ℝ) ≤ ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (2 ^ k) ↦ Y i ω) : Measure ℝ)
        Q} := by
      ext ω; simp only [Set.mem_ofPred_eq, div_le_iff₀' h2k_pos]
    have h_exp : Real.exp (-ProbabilityTheory.dkwRate * ((2 ^ k : ℕ) : ℝ) *
        (α k / ((2 ^ k : ℕ) : ℝ)) ^ 2) =
        (Real.log 2) ^ (-(75 / 32 : ℝ)) * (k : ℝ) ^ (-(75 / 32 : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have harg : -ProbabilityTheory.dkwRate * ((2 ^ k : ℕ) : ℝ) * (α k / ((2 ^ k : ℕ) : ℝ)) ^ 2 =
          -(75 / 32 : ℝ) * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) := by
        rw [ProbabilityTheory.dkwRate_def, div_pow, hα_sq]
        push_cast; field_simp; ring
      have hlog2k : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_pow]
      have hlog2k_pos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by rw [hlog2k]; positivity
      rw [harg, mul_comm (-(75 / 32 : ℝ)) _, ← Real.rpow_def_of_pos hlog2k_pos, hlog2k,
        Real.mul_rpow hk_pos.le hlog2_pos.le, mul_comm]
    calc μ.real (E k)
        ≤ 2 * μ.real {ω : Ω | α k ≤ ((2 ^ k : ℕ) : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (2 ^ k) ↦ Y i ω) :
              Measure ℝ) Q} := h_ott
      _ ≤ 2 * (ProbabilityTheory.dkwConst * Real.exp (-ProbabilityTheory.dkwRate *
            ((2 ^ k : ℕ) : ℝ) * (α k / ((2 ^ k : ℕ) : ℝ)) ^ 2)) := by
          rw [hset_eq]; exact mul_le_mul_of_nonneg_left h_dkw (by norm_num)
      _ = 2 * ProbabilityTheory.dkwConst *
            (Real.log 2) ^ (-(75 / 32 : ℝ)) * (k : ℝ) ^ (-(75 / 32 : ℝ)) := by
          rw [h_exp]; ring
  have hsum_E : Summable (fun k ↦ μ.real (E k)) :=
    (summable_nat_add_iff 4).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hE_le (k + 4) (Nat.le_add_left 4 k))
      (summable_dkw_dyadic.comp_injective (add_left_injective 4)))
  have hne_top : (∑' k, μ (E k)) ≠ ∞ := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (E k))) = fun k ↦ μ (E k) :=
      funext fun _ ↦ ofReal_measureReal
    simpa only [h_eq] using hsum_E.tsum_ofReal_ne_top
  refine ⟨40, by norm_num, ?_⟩
  filter_upwards [ae_eventually_notMem hne_top] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨max (2 ^ K) 16, fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hnK : 2 ^ K ≤ n := (le_max_left _ _).trans hn
  have hex : ∃ k : ℕ, n ≤ 2 ^ k := ⟨n, (Nat.lt_pow_self (by norm_num : 1 < 2)).le⟩
  let k : ℕ := Nat.find hex
  have hk_spec : n ≤ 2 ^ k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have : k = 0 := by omega
    rw [this, pow_zero] at hk_spec; omega
  have hpred_lt : 2 ^ (k - 1) < n :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one))
  have hKk : K ≤ k := by
    by_contra hlt
    have hklt : k < K := not_le.mp hlt
    have : n ≤ 2 ^ (K - 1) := hk_spec.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : K ≤ K - 1 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hnK.trans this)
    omega
  have hn_2k : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
    have hpred_le : (2 ^ (k - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpred_lt.le
    calc (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hpred_le (by norm_num)
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have : 2 ^ k ≤ 8 :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 3)).trans (by norm_num)
    omega
  have hlog2k_le : Real.log ((2 ^ k : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hk_nat : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
      have hk4r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2pred_pos : (0 : ℝ) < (2 ^ (k - 1) : ℕ) := by positivity
    calc Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by push_cast; rw [Real.log_pow]
      _ ≤ 2 * ((k - 1 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hk_nat hlog2_pos.le
      _ = 2 * Real.log ((2 ^ (k - 1) : ℕ) : ℝ) := by push_cast; rw [Real.log_pow]; ring
      _ ≤ 2 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left
          (Real.log_le_log h2pred_pos (by exact_mod_cast hpred_lt.le)) (by norm_num)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hll_2k_le : Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    have h2k_gt3 : (3 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ 2 ^ k from by
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))
    have hlog2k_pos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hlog2_lt_one : Real.log 2 < 1 := by
      have : Real.log 2 < Real.log (Real.exp 1) :=
        Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp (one_ne_zero)])
      rwa [Real.log_exp] at this
    calc Real.log (Real.log ((2 ^ k : ℕ) : ℝ))
        ≤ Real.log (2 * Real.log (n : ℝ)) := Real.log_le_log hlog2k_pos hlog2k_le
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) := Real.log_mul (by norm_num) hlog_n_pos.ne'
      _ ≤ 2 * Real.log (Real.log (n : ℝ)) := by
          linarith [ProbabilityTheory.one_lt_log_log_of_sixteen_le hn16]
  have hnotE := hK k hKk
  simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnotE
  intro t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_le : |∑ i ∈ Finset.range n,
      ((Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - ProbabilityTheory.cdf Q t)| ≤ 2 * α k :=
    hnotE n (Finset.mem_Icc.mpr ⟨by omega, hk_spec⟩) t
  have hmarg : |marginalEmpCdf n (fun i ↦ X i ω) m t - ProbabilityTheory.cdf Q t| =
      |∑ i ∈ Finset.range n,
        ((Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - ProbabilityTheory.cdf Q t)| / (n : ℝ) := by
    rw [marginalEmpCdf_apply, Fin.sum_univ_eq_sum_range (fun i ↦
      (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω m))]
    have hsub : ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - ProbabilityTheory.cdf Q t) =
        (∑ i ∈ Finset.range n,
          ((Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - ProbabilityTheory.cdf Q t)) / (n : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [show (fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω m)) =
        fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) from rfl, hsub, abs_div,
      abs_of_pos hn_pos]
  have h_prod : ((2 : ℝ) ^ k) * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) ≤
      4 * ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have h1 : 0 ≤ Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) :=
      (ProbabilityTheory.one_lt_log_log_of_sixteen_le (by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4)).le.trans' (by norm_num)
    calc ((2 : ℝ) ^ k) * Real.log (Real.log ((2 ^ k : ℕ) : ℝ))
        ≤ (2 * (n : ℝ)) * (2 * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul hn_2k hll_2k_le h1 (by positivity)
      _ = 4 * ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
  calc |marginalEmpCdf n (fun i ↦ X i ω) m t - ProbabilityTheory.cdf Q t|
      = |∑ i ∈ Finset.range n,
          ((Set.Iic t).indicator (1 : ℝ → ℝ) (Y i ω) - ProbabilityTheory.cdf Q t)| / (n : ℝ) :=
        hmarg
    _ ≤ (2 * α k) / (n : ℝ) := div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = 20 * Real.sqrt (((2 : ℝ) ^ k) * Real.log (Real.log ((2 ^ k : ℕ) : ℝ))) / (n : ℝ) := by
        dsimp only [α]; push_cast; ring
    _ ≤ 20 * Real.sqrt (4 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) / (n : ℝ) := by
        gcongr
    _ = 40 * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), h4]; ring
    _ = 40 * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
        rw [ProbabilityTheory.sqrt_mul_log_log_div_eq (by omega)]

end Papers.arxiv_2303_05627
