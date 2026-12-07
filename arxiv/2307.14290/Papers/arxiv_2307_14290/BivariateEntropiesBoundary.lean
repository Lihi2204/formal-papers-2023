module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14290.BivariateEntropies

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Interior-Margin Necessity for Bivariate Differentiability (Proposition 6.2)

Constructs a bivariate probability measure supported on `(0, +∞) × (0, 1)` showing that
pointwise boundary membership `(0, 1) ∈ bivariateCigfDomain μ` does not guarantee
differentiability of `β ↦ bivariateCigf μ 0 β` at `β = 1` or the derivative identity of
Proposition 6.2 (`paper_arXiv.tex:1661`), justifying the open
left-margin hypothesis `(0, 1 - ε) ∈ bivariateCigfDomain μ` in `BivariateEntropies.lean`.

## Main declarations

- `Papers.arxiv_2307_14290.erratum_prop62_boundary_not_differentiable`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Interior-margin necessity for Proposition 6.2 -/

section Prop62BoundaryCounterexample

private lemma integrableOn_survivalFun_of_ae_Ioo' {μ : Measure ℝ}
    {r : ℝ} (hs : supportInterval μ =ᵐ[volume] Set.Ioo (0 : ℝ) r) :
    IntegrableOn (survivalFun μ) (supportInterval μ) := by
  have hfin : volume (supportInterval μ) ≠ ⊤ := by
    rw [measure_congr hs]
    exact measure_Ioo_lt_top.ne
  refine (integrableOn_const (C := 1) hfin).mono'
    (measurable_survivalFun μ).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x _
  rw [Real.norm_of_nonneg (survivalFun_nonneg μ x)]
  exact survivalFun_le_one μ x

private lemma integrableOn_survivalFun_mul_log_of_ae_Ioo' {μ : Measure ℝ}
    {r : ℝ} (hs : supportInterval μ =ᵐ[volume] Set.Ioo (0 : ℝ) r) :
    IntegrableOn (fun x ↦ survivalFun μ x * Real.log (survivalFun μ x)) (supportInterval μ) := by
  have hfin : volume (supportInterval μ) ≠ ⊤ := by
    rw [measure_congr hs]
    exact measure_Ioo_lt_top.ne
  refine (integrableOn_const (C := 1) hfin).mono'
    (((measurable_survivalFun μ).mul (measurable_survivalFun μ).log).aestronglyMeasurable).restrict
      ?_
  filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
  have hsf := survivalFun_mem_Ioo_of_mem_supportInterval hx
  have hle : -(survivalFun μ x * Real.log (survivalFun μ x)) ≤ 1 := by
    rw [← neg_mul]
    exact (Real.negMulLog_le_one_sub_self hsf.1.le).trans (by linarith [hsf.1])
  rw [Real.norm_eq_abs, abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hsf.1.le (Real.log_neg hsf.1 hsf.2).le)]
  exact hle

private lemma exp_one_gt_one : (1 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private noncomputable def prop62TailZeroSurv (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else Real.exp 1 / ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ 3)

private lemma prop62TailZeroSurv_lt_one_of_pos {x : ℝ} (hx : 0 < x) :
    Real.exp 1 / ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ 3) < 1 := by
  have hxe : Real.exp 1 < x + Real.exp 1 := lt_add_of_pos_left _ hx
  have hl : 1 < Real.log (x + Real.exp 1) :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hxe)
  rw [div_lt_one (mul_pos ((Real.exp_pos 1).trans hxe) (pow_pos (zero_lt_one.trans hl) 3))]
  exact (mul_lt_mul'' hxe (pow_lt_pow_left₀ hl zero_le_one (by norm_num))
    (Real.exp_pos 1).le (by positivity)).trans_eq' (by ring)

private noncomputable def prop62TailZeroStieltjes : StieltjesFunction ℝ where
  toFun x := 1 - prop62TailZeroSurv x
  mono' x y hxy := sub_le_sub_left (by
    rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt y 0 with hy | hy
    · simp only [prop62TailZeroSurv, hx, hy, ↓reduceIte, le_rfl]
    · simp only [prop62TailZeroSurv, hx, hy.not_ge, ↓reduceIte]
      exact (prop62TailZeroSurv_lt_one_of_pos hy).le
    · exact absurd (hxy.trans hy) hx.not_ge
    · simp only [prop62TailZeroSurv, hx.not_ge, hy.not_ge, ↓reduceIte]
      have hx0 : 0 < x + Real.exp 1 := add_pos hx (Real.exp_pos 1)
      have hl : 0 < Real.log (x + Real.exp 1) :=
        Real.log_pos (exp_one_gt_one.trans (lt_add_of_pos_left _ hx))
      exact div_le_div_of_nonneg_left (Real.exp_pos 1).le (mul_pos hx0 (pow_pos hl 3))
        (mul_le_mul (add_le_add_left hxy (Real.exp 1)) (pow_le_pow_left₀ hl.le
          (Real.log_le_log hx0 (add_le_add_left hxy (Real.exp 1))) 3) (pow_nonneg hl.le 3)
          (hx0.trans_le (add_le_add_left hxy (Real.exp 1))).le)) 1
  right_continuous' _ := Continuous.continuousWithinAt <| continuous_const.sub <|
    continuous_if_le continuous_id continuous_const continuousOn_const
      (ContinuousOn.div continuousOn_const ((continuousOn_id.add continuousOn_const).mul
        (((continuousOn_id.add continuousOn_const).log fun x hx ↦
          ((Real.exp_pos 1).trans_le (le_add_of_nonneg_left hx)).ne').pow 3)) fun x hx ↦
        let hx1 : 1 < x + Real.exp 1 := exp_one_gt_one.trans_le (le_add_of_nonneg_left hx)
        mul_ne_zero (zero_lt_one.trans hx1).ne' (pow_ne_zero 3 (Real.log_pos hx1).ne'))
      fun x hx ↦ by rw [hx, zero_add, Real.log_exp]; simp [(Real.exp_pos 1).ne']

private lemma prop62TailZeroStieltjes_tendsto :
    Tendsto prop62TailZeroStieltjes atBot (𝓝 0) ∧
      Tendsto prop62TailZeroStieltjes atTop (𝓝 1) := by
  have hadd : Tendsto (fun x : ℝ ↦ x + Real.exp 1) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := Real.exp 1))
  have hbot : Tendsto prop62TailZeroStieltjes atBot (𝓝 0) := by
    have hsurv : Tendsto prop62TailZeroSurv atBot (𝓝 1) :=
      tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun x hx ↦ by
        simp [prop62TailZeroSurv, hx])
    simpa [prop62TailZeroStieltjes] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsurv
  have htop : Tendsto prop62TailZeroStieltjes atTop (𝓝 1) := by
    have hden : Tendsto (fun x : ℝ ↦ (x + Real.exp 1) * Real.log (x + Real.exp 1) ^ 3)
        atTop atTop :=
      hadd.atTop_mul_atTop₀ ((Filter.tendsto_pow_atTop (by decide)).comp
        (Real.tendsto_log_atTop.comp hadd))
    have hsurv : Tendsto prop62TailZeroSurv atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := Real.exp 1)).div_atTop hden).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          simp [prop62TailZeroSurv, hx.not_ge])
    simpa [prop62TailZeroStieltjes] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsurv
  exact ⟨hbot, htop⟩

private noncomputable def prop62TailZeroMeasure : Measure ℝ := prop62TailZeroStieltjes.measure

private instance instIsProbabilityMeasureProp62TailZeroMeasure :
    IsProbabilityMeasure prop62TailZeroMeasure := ⟨by
  rw [prop62TailZeroMeasure, prop62TailZeroStieltjes.measure_univ
    prop62TailZeroStieltjes_tendsto.1 prop62TailZeroStieltjes_tendsto.2, sub_zero,
    ENNReal.ofReal_one]⟩

private lemma survivalFun_prop62TailZeroMeasure (x : ℝ) :
    survivalFun prop62TailZeroMeasure x =
      if x ≤ 0 then 1 else Real.exp 1 / ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ 3) := by
  rw [survivalFun_def, prop62TailZeroMeasure, ProbabilityTheory.cdf_measure_stieltjesFunction _
    prop62TailZeroStieltjes_tendsto.1 prop62TailZeroStieltjes_tendsto.2]
  change 1 - (1 - prop62TailZeroSurv x) = _; dsimp [prop62TailZeroSurv]; split_ifs <;> ring

private lemma supportInterval_prop62TailZeroMeasure :
    supportInterval prop62TailZeroMeasure = Set.Ioi 0 := by
  ext x
  simp only [mem_supportInterval_iff, show cdf prop62TailZeroMeasure x =
      1 - survivalFun prop62TailZeroMeasure x from by rw [survivalFun_def]; ring,
    survivalFun_prop62TailZeroMeasure, Set.mem_Ioi]
  split_ifs with hx
  · simp [not_lt.mpr hx]
  · have hx' : 0 < x := not_le.mp hx
    simp [hx', sub_pos.mpr (prop62TailZeroSurv_lt_one_of_pos hx'), div_pos (Real.exp_pos 1)
      (mul_pos (add_pos hx' (Real.exp_pos 1))
        (pow_pos (Real.log_pos (exp_one_gt_one.trans (lt_add_of_pos_left _ hx'))) 3))]

private lemma integrableOn_inv_add_exp_mul_log_pow (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ (m + 2))⁻¹)
        (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ),
        ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ (m + 2))⁻¹ = ((m : ℝ) + 1)⁻¹ := by
  let g : ℝ → ℝ := fun x ↦ -(((m : ℝ) + 1) * Real.log (x + Real.exp 1) ^ (m + 1))⁻¹
  have hgd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ (m + 2))⁻¹ x := fun x hx ↦ by
    have hx0 : 0 < x + Real.exp 1 := add_pos_of_nonneg_of_pos hx (Real.exp_pos 1)
    have hlx : Real.log (x + Real.exp 1) ≠ 0 :=
      (Real.log_pos (exp_one_gt_one.trans_le (le_add_of_nonneg_left hx))).ne'
    have hd := ((hasDerivAt_pow (m + 1) (Real.log (x + Real.exp 1))).comp x
      ((Real.hasDerivAt_log hx0.ne').comp x
        ((hasDerivAt_id x).add_const _))).const_mul ((m : ℝ) + 1)
    refine (hasDerivAt_inv (mul_ne_zero (by positivity)
      (pow_ne_zero _ hlx))).comp x hd |>.neg.congr_deriv ?_
    have hpow : (Real.log (x + Real.exp 1) ^ (m + 1)) ^ 2 =
        Real.log (x + Real.exp 1) ^ m * Real.log (x + Real.exp 1) ^ (m + 2) := by
      rw [← pow_mul, ← pow_add, show (m + 1) * 2 = m + (m + 2) by ring]
    push_cast; rw [mul_pow, hpow]; field_simp [hx0.ne', hlx]
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 ≤ ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ (m + 2))⁻¹ := fun x hx ↦
    inv_nonneg.mpr (mul_nonneg (add_pos hx (Real.exp_pos 1)).le
      (pow_nonneg (Real.log_pos (exp_one_gt_one.trans (lt_add_of_pos_left _ hx))).le _))
  have hgt_inner : Tendsto (fun x : ℝ ↦ ((m : ℝ) + 1) * Real.log (x + Real.exp 1) ^ (m + 1))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      ((Filter.tendsto_pow_atTop (Nat.succ_ne_zero m)).comp
        (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)))
  have hgt : Tendsto g atTop (𝓝 0) := by
    simpa [g, neg_zero] using hgt_inner.inv_tendsto_atTop.neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hgd hnn hgt,
    (integral_Ioi_of_hasDerivAt_of_nonneg' hgd hnn hgt).trans (by simp [g, Real.log_exp])⟩

private lemma cigf_prop62TailZeroMeasure_zero_one_and_mem :
    ((0 : ℝ), (1 : ℝ)) ∈ cigfDomain prop62TailZeroMeasure ∧
      cigf prop62TailZeroMeasure 0 1 = Real.exp 1 / 2 := by
  have hf := integrableOn_inv_add_exp_mul_log_pow 1
  have heq : EqOn
      (fun x ↦ cdf prop62TailZeroMeasure x ^ (0 : ℝ) *
        survivalFun prop62TailZeroMeasure x ^ (1 : ℝ))
      (fun x ↦ Real.exp 1 * ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ (1 + 2))⁻¹)
      (Set.Ioi 0) := fun x hx ↦ by
    dsimp only; rw [Real.rpow_zero, one_mul, Real.rpow_one, survivalFun_prop62TailZeroMeasure,
      ite_eq_right (not_le.mpr hx), div_eq_mul_inv]
  exact ⟨mem_cigfDomain_iff.mpr (supportInterval_prop62TailZeroMeasure ▸
    MeasureTheory.IntegrableOn.congr_fun (hf.1.const_mul (Real.exp 1))
      heq.symm measurableSet_Ioi), by
    rw [cigf_def, supportInterval_prop62TailZeroMeasure,
      setIntegral_congr_fun measurableSet_Ioi heq,
      integral_const_mul, hf.2]; norm_num; ring⟩

private lemma prop62TailZeroMeasure_cre_facts :
    IntegrableOn (fun x ↦ survivalFun prop62TailZeroMeasure x *
        Real.log (survivalFun prop62TailZeroMeasure x)) (Set.Ioi 0) ∧
      0 < InformationTheory.cumulativeResidualEntropy prop62TailZeroMeasure := by
  have hint : IntegrableOn (fun x ↦ survivalFun prop62TailZeroMeasure x *
      Real.log (survivalFun prop62TailZeroMeasure x)) (Set.Ioi 0) := by
    refine ((integrableOn_inv_add_exp_mul_log_pow 0).1.const_mul (4 * Real.exp 1)).mono'
      ((measurable_survivalFun prop62TailZeroMeasure).mul
        (measurable_survivalFun prop62TailZeroMeasure).log).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval
      (supportInterval_prop62TailZeroMeasure ▸ hx)
    have hx0 : 0 < x + Real.exp 1 := add_pos hx (Real.exp_pos 1)
    have hlx : 0 < Real.log (x + Real.exp 1) :=
      Real.log_pos (exp_one_gt_one.trans (lt_add_of_pos_left _ hx))
    have hs_eq : survivalFun prop62TailZeroMeasure x =
        Real.exp 1 / ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ 3) := by
      rw [survivalFun_prop62TailZeroMeasure, ite_eq_right (not_le.mpr hx)]
    rw [Real.norm_eq_abs, abs_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hs.1.le (Real.log_neg hs.1 hs.2).le), ← mul_neg]
    have hlog_bd : -Real.log (survivalFun prop62TailZeroMeasure x) ≤
        4 * Real.log (x + Real.exp 1) := by
      rw [hs_eq, Real.log_div (Real.exp_pos 1).ne' (mul_ne_zero hx0.ne' (pow_ne_zero 3 hlx.ne')),
        Real.log_exp, Real.log_mul hx0.ne' (pow_ne_zero 3 hlx.ne'), Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos hlx]
    calc survivalFun prop62TailZeroMeasure x * (-Real.log (survivalFun prop62TailZeroMeasure x))
        ≤ survivalFun prop62TailZeroMeasure x * (4 * Real.log (x + Real.exp 1)) :=
          mul_le_mul_of_nonneg_left hlog_bd hs.1.le
      _ = 4 * Real.exp 1 * ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ (0 + 2))⁻¹ := by
          rw [hs_eq, zero_add]; field_simp [hx0.ne', hlx.ne']
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < survivalFun prop62TailZeroMeasure x *
      (-Real.log (survivalFun prop62TailZeroMeasure x)) := fun x hx ↦
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval
      (supportInterval_prop62TailZeroMeasure ▸ hx)
    mul_pos hs.1 (neg_pos.mpr (Real.log_neg hs.1 hs.2))
  refine ⟨hint, ?_⟩
  rw [← genCumResEntropy_one, genCumResEntropy_def, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, supportInterval_prop62TailZeroMeasure]
  simp only [pow_one]
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    fun x hx ↦ (hpos x hx).le) (by simpa [mul_neg] using hint.neg),
    Set.inter_eq_right.mpr fun x hx ↦ (hpos x hx).ne', Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private lemma not_mem_cigfDomain_prop62TailZeroMeasure_of_lt_one {β : ℝ} (hβ : β < 1) :
    ((0 : ℝ), β) ∉ cigfDomain prop62TailZeroMeasure := by
  rw [mem_cigfDomain_iff, supportInterval_prop62TailZeroMeasure]
  intro hint
  rcases le_or_gt β 0 with hβ0 | hβ_pos
  · have h_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) :=
      hint.mono' aestronglyMeasurable_const (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hs := survivalFun_mem_Ioo_of_mem_supportInterval
          (supportInterval_prop62TailZeroMeasure ▸ hx)
        rw [norm_one, Real.rpow_zero, one_mul]
        exact (Real.rpow_zero _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le hβ0))
    simp [Real.volume_Ioi] at h_one
  · let δ : ℝ := (1 - β) / (3 * β)
    have hδ : 0 < δ := by positivity
    let c : ℝ := Real.exp 1 ^ β / δ⁻¹ ^ (3 * β)
    have hc : 0 < c := by positivity
    have hinv : IntegrableOn (fun x : ℝ ↦ (x + Real.exp 1)⁻¹) (Set.Ioi 0) := by
      have hcinv : IntegrableOn (fun x : ℝ ↦ c * (x + Real.exp 1)⁻¹) (Set.Ioi 0) := by
        refine hint.mono'
          ((measurable_id.add_const (Real.exp 1)).inv.const_mul c).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x + Real.exp 1 := add_pos hx (Real.exp_pos 1)
        have hlx : 0 < Real.log (x + Real.exp 1) :=
          Real.log_pos (exp_one_gt_one.trans (lt_add_of_pos_left _ hx))
        have hlog_le : Real.log (x + Real.exp 1) ≤ δ⁻¹ * (x + Real.exp 1) ^ δ :=
          (le_inv_mul_iff₀ hδ).mpr (by
            linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ),
              Real.log_rpow hx0 δ])
        have hpow_le : Real.log (x + Real.exp 1) ^ (3 * β) ≤
            δ⁻¹ ^ (3 * β) * (x + Real.exp 1) ^ (1 - β) := by
          refine (Real.rpow_le_rpow hlx.le hlog_le (by positivity)).trans_eq ?_
          rw [Real.mul_rpow (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg hx0.le δ),
            ← Real.rpow_mul hx0.le, show δ * (3 * β) = 1 - β by dsimp [δ]; field_simp]
        have hden : (x + Real.exp 1) ^ β * Real.log (x + Real.exp 1) ^ (3 * β) ≤
            δ⁻¹ ^ (3 * β) * (x + Real.exp 1) := by
          calc (x + Real.exp 1) ^ β * Real.log (x + Real.exp 1) ^ (3 * β)
              ≤ (x + Real.exp 1) ^ β * (δ⁻¹ ^ (3 * β) * (x + Real.exp 1) ^ (1 - β)) := by
                gcongr
            _ = δ⁻¹ ^ (3 * β) * (x + Real.exp 1) := by
                rw [mul_left_comm, ← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
        rw [Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hx0.le)), Real.rpow_zero,
          one_mul, survivalFun_prop62TailZeroMeasure, ite_eq_right (not_le.mpr hx),
          Real.div_rpow (Real.exp_pos 1).le (by positivity),
          Real.mul_rpow hx0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hlx.le,
          Nat.cast_ofNat]
        calc c * (x + Real.exp 1)⁻¹ = Real.exp 1 ^ β / (δ⁻¹ ^ (3 * β) * (x + Real.exp 1)) := by
              dsimp [c]; field_simp [hx0.ne']
          _ ≤ Real.exp 1 ^ β /
                ((x + Real.exp 1) ^ β * Real.log (x + Real.exp 1) ^ (3 * β)) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (Real.exp_pos 1).le _)
                (mul_pos (Real.rpow_pos_of_pos hx0 β) (Real.rpow_pos_of_pos hlx (3 * β))) hden
      exact MeasureTheory.IntegrableOn.congr_fun (MeasureTheory.Integrable.const_mul hcinv c⁻¹)
        (fun x _ ↦ by simp [hc.ne']) measurableSet_Ioi
    exact not_tendsto_nhds_of_tendsto_atTop
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)) _
      (tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun x hx ↦
        ((Real.hasDerivAt_log (add_pos hx (Real.exp_pos 1)).ne').comp x
          ((hasDerivAt_id x).add_const _)).congr_deriv (by simp)) hinv)

/-- Pointwise membership `((0 : ℝ), (1 : ℝ)) ∈ bivariateCigfDomain μ` on `(0, +∞) × (0, 1)` does
NOT imply differentiability of `β ↦ bivariateCigf μ 0 β` at `β = 1`, nor
`jointCumResEntropy μ = -deriv (fun β ↦ bivariateCigf μ 0 β) 1` (justifying Proposition 6.2). -/
theorem erratum_prop62_boundary_not_differentiable :
    ∃ μ : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧
      bivariateSupportDomain μ = Set.Ioi 0 ×ˢ Set.Ioo 0 1 ∧
      ((0 : ℝ), (1 : ℝ)) ∈ bivariateCigfDomain μ ∧
      0 < jointCumResEntropy μ ∧
      ¬ DifferentiableAt ℝ (fun β ↦ bivariateCigf μ 0 β) 1 ∧
      jointCumResEntropy μ ≠ -deriv (fun β ↦ bivariateCigf μ 0 β) 1 := by
  let μ₁ := prop62TailZeroMeasure
  let μ₂ := TauCeti.Probability.uniformMeasure 0 1
  let μ := μ₁.prod μ₂
  have hsupp₂ : supportInterval μ₂ = Set.Ioo 0 1 := by
    ext x; simp only [μ₂, mem_supportInterval_iff, survivalFun_def,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one, Set.mem_Ioo]
    split_ifs with h0 h1 <;> [simp [h0]; simp [h1];
      exact ⟨fun _ ↦ ⟨not_le.mp h0, not_le.mp h1⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  have hs₂ : supportInterval μ₂ =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by rw [hsupp₂]
  have hmem₂ : ((0 : ℝ), (1 : ℝ)) ∈ cigfDomain μ₂ := mem_cigfDomain_iff.mpr
    ((integrableOn_survivalFun_of_ae_Ioo' hs₂).congr_fun
      (fun _ _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul, Real.rpow_one])
      (measurableSet_supportInterval μ₂))
  have hk₂ : 0 < cumResInfoGen μ₂ 1 := by
    rw [cumResInfoGen_def]
    exact cigf_pos_of_nondegenerate ⟨1 / 2, by rw [hsupp₂]; norm_num⟩ hmem₂
  have hcre_pos : 0 < jointCumResEntropy μ := by
    rw [jointCumResEntropy_prod μ₁ μ₂
      ((mem_cigfDomain_iff.mp cigf_prop62TailZeroMeasure_zero_one_and_mem.1).congr_fun
        (fun _ _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul, Real.rpow_one])
        (measurableSet_supportInterval μ₁))
      (integrableOn_survivalFun_of_ae_Ioo' hs₂)
      (supportInterval_prop62TailZeroMeasure ▸ prop62TailZeroMeasure_cre_facts.1)
      (integrableOn_survivalFun_mul_log_of_ae_Ioo' hs₂)]
    exact add_pos_of_pos_of_nonneg (mul_pos hk₂ prop62TailZeroMeasure_cre_facts.2)
      (mul_nonneg (cumResInfoGen_nonneg μ₁ 1)
        (InformationTheory.cumulativeResidualEntropy_nonneg μ₂))
  have hnd : ¬ DifferentiableAt ℝ (fun β ↦ bivariateCigf μ 0 β) 1 := fun hdiff ↦ by
    have hcigf_pos : 0 < bivariateCigf μ 0 1 := by
      dsimp only [μ]
      rw [bivariateCigf_prod, cigf_prop62TailZeroMeasure_zero_one_and_mem.2, ← cumResInfoGen_def]
      exact mul_pos (div_pos (Real.exp_pos 1) two_pos) hk₂
    have ht_zero : Tendsto (fun β ↦ bivariateCigf μ 0 β) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun β hβ ↦ by
        dsimp only [μ]
        rw [bivariateCigf_prod, cigf_def, integral_undef (fun h ↦
          not_mem_cigfDomain_prop62TailZeroMeasure_of_lt_one hβ (mem_cigfDomain_iff.mpr h)),
          zero_mul])
    exact hcigf_pos.ne'.symm (tendsto_nhds_unique ht_zero
      (hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  refine ⟨μ, inferInstance, by rw [bivariateSupportDomain_prod,
      supportInterval_prop62TailZeroMeasure, hsupp₂],
    mem_bivariateCigfDomain_prod cigf_prop62TailZeroMeasure_zero_one_and_mem.1 hmem₂,
    hcre_pos, hnd, by rw [deriv_zero_of_not_differentiableAt hnd, neg_zero]; exact hcre_pos.ne'⟩

end Prop62BoundaryCounterexample

end Papers.arxiv_2307_14290
