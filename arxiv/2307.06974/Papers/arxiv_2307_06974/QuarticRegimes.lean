module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Juan M. Restrepo, Valerio
   Lucarini, David Weston, "Probabilistic Measures for Biological Adaptation and Resilience",
   arXiv:2307.06974 (v3), https://arxiv.org/abs/2307.06974, DOI:
   https://doi.org/10.1103/PhysRevE.109.024413. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06974.QuarticExample

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2307_06974.LinearResponse

/-!
# Figure 1 Stationary Mean Inequalities and Adaptation Regimes (`arXiv:2307.06974v3`)

Formalizes Eq. (4.6) and adaptation-resilience regime consequences for the quartic Langevin
diffusion at Figure 1
parameters $\sigma = \sqrt{2}$, $\epsilon_0 = 1.2$, $\epsilon_1 = 0.8$, $\alpha_0 = (0.56, 1.12)$,
and $\alpha_1 = (0.63, 1.07)$. Unconditional under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_06974.figure1_stationaryMean_inequalities`: proves Eq. (4.6)
  ($\bar{S}_{\epsilon_1,\alpha_0} < \bar{S}_{\epsilon_0,\alpha_0}$ and
  $\bar{S}_{\epsilon_1,\alpha_0} < \bar{S}_{\epsilon_1,\alpha_1}$) for all $c \in \mathbb{R}$.
* `Papers.arxiv_2307_06974.figure1_resilienceAdaptation_regimes`: sign/magnitude regimes of
  $R_\tau$ (`resilienceAdaptation_mem_Ioo_iff`, `one_lt_resilienceAdaptation_iff`) at Figure 1.

## Source correspondence (`resilience.tex`, `arXiv:2307.06974v3`)

* `\label{eq:SbIneq}` (lines 443–445, `\label{fig:example}` line 424):
  `figure1_stationaryMean_inequalities`.
* `\label{def:Rtau}` (lines 210–215, 443–446): `figure1_resilienceAdaptation_regimes`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06974

section MeanReductionAndTails

private def fin1Equiv : StateSpace 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_fin1Equiv : MeasurePreserving fin1Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private noncomputable def integrand1D (α₁ α₂ ε c₀ t : ℝ) : ℝ :=
  Real.exp (-(quarticPotentialScalar α₁ α₂ ε 0 t + (t + 1 / 2) ^ 2)) -
    c₀ * Real.exp (-quarticPotentialScalar α₁ α₂ ε 0 t)

private lemma integrand1D_eq_sub_mul (α₁ α₂ ε c₀ t : ℝ) :
    integrand1D α₁ α₂ ε c₀ t =
      (Real.exp (-((t + 1 / 2) ^ 2)) - c₀) * Real.exp (-quarticPotentialScalar α₁ α₂ ε 0 t) := by
  dsimp only [integrand1D]; rw [sub_mul, ← Real.exp_add]; congr 2; ring

private lemma integrable_integrand1D {α₁ : ℝ} (hα₁ : 0 < α₁) (α₂ ε c₀ : ℝ) :
    Integrable (integrand1D α₁ α₂ ε c₀) volume := by
  let ε' : StressorSpace 1 := WithLp.toLp 2 (fun _ ↦ ε)
  let α' : AdaptationSpace 2 := WithLp.toLp 2 ![α₁, α₂]
  have hα'₀ : 0 < α' 0 := by simpa [α'] using hα₁
  have hint := integrable_quarticGibbsUnnorm (Real.sqrt_ne_zero'.mpr zero_lt_two) ε' hα'₀ 0
  rw [← (measurePreserving_fin1Equiv.symm.integrable_comp_emb
    fin1Equiv.symm.measurableEmbedding)] at hint
  have hexp : Integrable (fun t : ℝ ↦ Real.exp (-quarticPotentialScalar α₁ α₂ ε 0 t)) volume := by
    refine hint.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    have h2 : -(2 / (Real.sqrt 2) ^ 2 : ℝ) = -1 := by norm_num [Real.sq_sqrt zero_le_two]
    have hc : (fin1Equiv.symm t) 0 = t := by simp [fin1Equiv]
    simp only [Function.comp_def, quarticGibbsUnnorm_apply, quarticPotential_apply, hc, h2,
      neg_one_mul]; rfl
  have hcont : Continuous (integrand1D α₁ α₂ ε c₀) := by
    unfold integrand1D; simp only [quarticPotentialScalar_apply]; fun_prop
  refine (hexp.const_mul (1 + |c₀|)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [integrand1D_eq_sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
    (Real.exp_pos _).le
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

private lemma stationaryMean_sub_const_eq
    (ε : StressorSpace 1) {α : AdaptationSpace 2} (hα₀ : 0 < α 0) (c c₀ : ℝ) :
    stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε α c) exampleSuccess - c₀ =
      (quarticPartitionFunction (Real.sqrt 2) ε α 0)⁻¹ *
        ∫ t : ℝ, integrand1D (α 0) (α 1) (ε 0) c₀ t := by
  have hσ : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have h2 : -(2 / (Real.sqrt 2) ^ 2 : ℝ) = -1 := by norm_num [Real.sq_sqrt zero_le_two]
  rw [quarticStationaryDensity_indep_const hσ ε hα₀ c 0]
  have hp_one := integral_quarticStationaryDensity_eq_one hσ ε hα₀ 0
  have hSp := integrable_exampleSuccess_mul_quarticStationaryDensity hσ ε hα₀ 0
  have hp : Integrable (quarticStationaryDensity (Real.sqrt 2) ε α 0) volume :=
    ((integrable_quarticGibbsUnnorm hσ ε hα₀ 0).const_mul _).congr
      (Filter.Eventually.of_forall fun x ↦ (quarticStationaryDensity_apply ..).symm)
  have hmean : (∫ x : StateSpace 1,
      exampleSuccess x * quarticStationaryDensity (Real.sqrt 2) ε α 0 x) - c₀ =
      (quarticPartitionFunction (Real.sqrt 2) ε α 0)⁻¹ * ∫ x : StateSpace 1,
        (exampleSuccess x - c₀) * quarticGibbsUnnorm (Real.sqrt 2) ε α 0 x := by
    conv_lhs => rw [show c₀ = ∫ x : StateSpace 1, c₀ *
      quarticStationaryDensity (Real.sqrt 2) ε α 0 x by rw [integral_const_mul, hp_one, mul_one]]
    rw [← integral_sub hSp (hp.const_mul c₀), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [quarticStationaryDensity_apply]; ring)
  rw [stationaryMean_apply, hmean, ← measurePreserving_fin1Equiv.symm.integral_comp']
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    have hc : (fin1Equiv.symm t) 0 = t := by simp [fin1Equiv]
    dsimp only [Function.comp_def]
    rw [exampleSuccess_apply, quarticGibbsUnnorm_apply, quarticPotential_apply, hc, h2, neg_one_mul,
      integrand1D_eq_sub_mul])

private lemma exp_neg_one_le : Real.exp (-1 : ℝ) ≤ 2 / 5 := by
  have hb := Real.exp_bound (x := (-1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num at hb; linarith [(abs_sub_le_iff.mp hb).1]

private lemma exp_neg_fifteen_le : Real.exp (-15 : ℝ) ≤ 1 / 10000 := by
  rw [show (-15 : ℝ) = (15 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le 15).trans (by norm_num)

private lemma abs_integral_sub_Icc_le {α₁ α₂ ε c₀ : ℝ}
    (hα₁ : 0.56 ≤ α₁) (hα₂1 : 1.07 ≤ α₂) (hα₂2 : α₂ ≤ 1.12)
    (hε1 : 0.8 ≤ ε) (hε2 : ε ≤ 1.2) (hc0 : 0 ≤ c₀) (hc1 : c₀ ≤ 1) :
    |(∫ t : ℝ, integrand1D α₁ α₂ ε c₀ t) -
        (∫ t in (-2 : ℝ)..3, integrand1D α₁ α₂ ε c₀ t)| ≤ 1 / 5000 := by
  have hf_int := integrable_integrand1D (by linarith : 0 < α₁) α₂ ε c₀
  have hcompl : (Set.Ioc (-2 : ℝ) 3)ᶜ = Set.Iic (-2 : ℝ) ∪ Set.Ioi (3 : ℝ) := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    by_cases h1 : -2 < t <;> by_cases h2 : t ≤ 3 <;> simp [h1, h2, not_le.mp, not_lt.mp]
  have hadd := integral_add_compl (s := Set.Ioc (-2 : ℝ) 3) measurableSet_Ioc hf_int
  rw [hcompl, setIntegral_union (Set.Iic_disjoint_Ioi (by norm_num)) measurableSet_Ioi
    hf_int.integrableOn hf_int.integrableOn,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 3)] at hadd
  rw [← hadd, add_sub_cancel_left]
  have hpt : ∀ t : ℝ,
      |integrand1D α₁ α₂ ε c₀ t| ≤ Real.exp (-quarticPotentialScalar α₁ α₂ ε 0 t) := fun t ↦ by
    rw [integrand1D_eq_sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hS1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (t + 1 / 2)))
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_le.mpr ⟨by linarith [(Real.exp_pos (-((t + 1 / 2) ^ 2))).le], by linarith⟩)
  have hleft : |∫ t in Set.Iic (-2 : ℝ), integrand1D α₁ α₂ ε c₀ t| ≤ 1 / 10000 := by
    have hpre : Neg.neg ⁻¹' Set.Ici (2 : ℝ) = Set.Iic (-2 : ℝ) := by ext t; simp
    have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ici (2 : ℝ))
      (f := fun u : ℝ ↦ Real.exp (-13) * Real.exp (-u))).mpr
      (((integrableOn_exp_neg_Ioi 2).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul _)
    rw [hpre] at hneg
    have hle : |∫ t in Set.Iic (-2 : ℝ), integrand1D α₁ α₂ ε c₀ t| ≤
        ∫ t in Set.Iic (-2 : ℝ), Real.exp (-13) * Real.exp t := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hf_int.norm.integrableOn
        (hneg.congr (Filter.Eventually.of_forall fun t ↦ by simp)) measurableSet_Iic fun t ht ↦ ?_)
      rw [Real.norm_eq_abs]; refine (hpt t).trans ?_
      rw [show Real.exp (-13) * Real.exp t = Real.exp (-(15 + (-t - 2))) by
        rw [← Real.exp_add]; congr 1; ring, Real.exp_le_exp]
      set s : ℝ := -t - 2; have hs : 0 ≤ s := by linarith [Set.mem_Iic.mp ht]
      have hid : quarticPotentialScalar α₁ α₂ ε 0 (-(s + 2)) - (15 + s) =
          α₁ * s ^ 4 + (8 * α₁ + α₂) * s ^ 3 + (24 * α₁ + 6 * α₂) * s ^ 2 +
            (32 * α₁ + 12 * α₂ - ε - 1) * s + (16 * α₁ + 8 * α₂ - 2 * ε - 15) := by
        simp only [quarticPotentialScalar_apply]; ring
      rw [show t = -(s + 2) by dsimp only [s]; ring]
      nlinarith [sq_nonneg s, sq_nonneg (s ^ 2), mul_nonneg hs (sq_nonneg s)]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun u : ℝ ↦ Real.exp (-13) * Real.exp (-u)) (Set.Ici (2 : ℝ))
    rw [hpre] at hcomp; simp only [neg_neg] at hcomp
    rw [hcomp, integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_neg_Ioi,
      ← Real.exp_add] at hle; norm_num at hle; linarith [exp_neg_fifteen_le]
  have hright : |∫ t in Set.Ioi (3 : ℝ), integrand1D α₁ α₂ ε c₀ t| ≤ 1 / 10000 := by
    have hle : |∫ t in Set.Ioi (3 : ℝ), integrand1D α₁ α₂ ε c₀ t| ≤
        ∫ t in Set.Ioi (3 : ℝ), Real.exp (-12) * Real.exp (-t) := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hf_int.norm.integrableOn
        ((integrableOn_exp_neg_Ioi 3).const_mul _) measurableSet_Ioi fun t ht ↦ ?_)
      rw [Real.norm_eq_abs]; refine (hpt t).trans ?_
      rw [show Real.exp (-12) * Real.exp (-t) = Real.exp (-(15 + (t - 3))) by
        rw [← Real.exp_add]; congr 1; ring, Real.exp_le_exp]
      set s : ℝ := t - 3; have hs : 0 ≤ s := by linarith [Set.mem_Ioi.mp ht]
      have hid : quarticPotentialScalar α₁ α₂ ε 0 (s + 3) - (15 + s) =
          α₁ * s ^ 4 + (12 * α₁ - α₂) * s ^ 3 + (54 * α₁ - 9 * α₂) * s ^ 2 +
            (108 * α₁ - 27 * α₂ + ε - 1) * s + (81 * α₁ - 27 * α₂ + 3 * ε - 15) := by
        simp only [quarticPotentialScalar_apply]; ring
      rw [show t = s + 3 by dsimp only [s]; ring]
      nlinarith [sq_nonneg s, sq_nonneg (s ^ 2), mul_nonneg hs (sq_nonneg s)]
    rw [integral_const_mul, integral_exp_neg_Ioi, ← Real.exp_add] at hle
    norm_num at hle; linarith [exp_neg_fifteen_le]
  exact (abs_add_le _ _).trans (by linarith [hleft, hright])

end MeanReductionAndTails

section MidpointQuadrature

private lemma ibp_twice_linear {f f' f'' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Set.Icc a b)) :
    ∫ x in a..b, f x = (f b * (b - c) - f a * (a - c)) -
      (f' b * ((b - c) ^ 2 / 2) - f' a * ((a - c) ^ 2 / 2)) +
      ∫ x in a..b, f'' x * ((x - c) ^ 2 / 2) := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hf'_cont : ContinuousOn f' (Set.Icc a b) :=
    fun x hx ↦ (hf'' x hx).continuousAt.continuousWithinAt
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x hx ↦ hf' x (hu ▸ hx))
    (fun x _ ↦ (hasDerivAt_id x).sub_const c) (hu ▸ hf'_cont).intervalIntegrable
    continuousOn_const.intervalIntegrable
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x hx ↦ hf'' x (hu ▸ hx))
    (fun x _ ↦ ((((hasDerivAt_id x).sub_const c).pow 2).div_const 2).congr_deriv (by
      simp only [Nat.cast_ofNat, id_eq]; ring))
    (hu ▸ hf''_cont).intervalIntegrable (continuous_sub_right c).continuousOn.intervalIntegrable
  simp only [Pi.pow_apply, id_eq, mul_one] at h1 h2; linarith

private lemma abs_integral_mul_sq_half_le {f'' : ℝ → ℝ} {a b c M₂ : ℝ}
    (hab : a ≤ b) (hf''_cont : ContinuousOn f'' (Set.Icc a b))
    (hf''_bdd : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M₂) :
    |∫ x in a..b, f'' x * ((x - c) ^ 2 / 2)| ≤ M₂ * ((b - c) ^ 3 / 6 - (a - c) ^ 3 / 6) := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hsq_cont : Continuous (fun x : ℝ ↦ (x - c) ^ 2 / 2) := by fun_prop
  have habs_int : IntervalIntegrable (fun x : ℝ ↦ |f'' x * ((x - c) ^ 2 / 2)|) volume a b :=
    (hu ▸ (hf''_cont.mul hsq_cont.continuousOn).abs).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab habs_int
    (continuous_const.mul hsq_cont).continuousOn.intervalIntegrable fun x hx ↦ by
      have hsq : 0 ≤ (x - c) ^ 2 / 2 := by positivity
      rw [abs_mul, abs_of_nonneg hsq]; exact mul_le_mul_of_nonneg_right (hf''_bdd x hx) hsq
  have heval : ∫ x in a..b, M₂ * ((x - c) ^ 2 / 2) = M₂ * ((b - c) ^ 3 / 6 - (a - c) ^ 3 / 6) := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ (x - c) ^ 3 / 6)
      (fun x _ ↦ ((((hasDerivAt_id x).sub_const c).pow 3).div_const 6).congr_deriv (by
        simp only [Nat.cast_ofNat, id_eq]; ring)) hsq_cont.continuousOn.intervalIntegrable
  exact (intervalIntegral.abs_integral_le_integral_abs hab).trans (hmono.trans_eq heval)

private lemma abs_integral_sub_midpoint_le {f f' f'' : ℝ → ℝ} {m δ M₂ : ℝ}
    (hδ : 0 ≤ δ) (hf' : ∀ x ∈ Set.Icc (m - δ) (m + δ), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc (m - δ) (m + δ), HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Set.Icc (m - δ) (m + δ)))
    (hf''_bdd : ∀ x ∈ Set.Icc (m - δ) (m + δ), |f'' x| ≤ M₂) :
    |(∫ x in (m - δ)..(m + δ), f x) - 2 * δ * f m| ≤ M₂ * (2 * δ) ^ 3 / 24 := by
  have hm1 : m - δ ≤ m := by linarith
  have hm2 : m ≤ m + δ := by linarith
  have hsub1 : Set.Icc (m - δ) m ⊆ Set.Icc (m - δ) (m + δ) := Set.Icc_subset_Icc_right hm2
  have hsub2 : Set.Icc m (m + δ) ⊆ Set.Icc (m - δ) (m + δ) := Set.Icc_subset_Icc_left hm1
  have hf_cont : ContinuousOn f (Set.Icc (m - δ) (m + δ)) :=
    fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt
  have hibp1 := ibp_twice_linear (c := m - δ) hm1 (fun x hx ↦ hf' x (hsub1 hx))
    (fun x hx ↦ hf'' x (hsub1 hx)) (hf''_cont.mono hsub1)
  have hibp2 := ibp_twice_linear (c := m + δ) hm2 (fun x hx ↦ hf' x (hsub2 hx))
    (fun x hx ↦ hf'' x (hsub2 hx)) (hf''_cont.mono hsub2)
  have hrem1 : |∫ x in (m - δ)..m, f'' x * ((x - (m - δ)) ^ 2 / 2)| ≤ M₂ * δ ^ 3 / 6 :=
    (abs_integral_mul_sq_half_le (c := m - δ) hm1 (hf''_cont.mono hsub1)
      (fun x hx ↦ hf''_bdd x (hsub1 hx))).trans_eq (by ring)
  have hrem2 : |∫ x in m..(m + δ), f'' x * ((x - (m + δ)) ^ 2 / 2)| ≤ M₂ * δ ^ 3 / 6 :=
    (abs_integral_mul_sq_half_le (c := m + δ) hm2 (hf''_cont.mono hsub2)
      (fun x hx ↦ hf''_bdd x (hsub2 hx))).trans_eq (by ring)
  have hI1 : IntervalIntegrable f volume (m - δ) m :=
    (Set.uIcc_of_le hm1 ▸ hf_cont.mono hsub1).intervalIntegrable
  have hI2 : IntervalIntegrable f volume m (m + δ) :=
    (Set.uIcc_of_le hm2 ▸ hf_cont.mono hsub2).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hibp1, hibp2,
    show (f m * (m - (m - δ)) - f (m - δ) * (m - δ - (m - δ)) -
        (f' m * ((m - (m - δ)) ^ 2 / 2) - f' (m - δ) * ((m - δ - (m - δ)) ^ 2 / 2)) +
        ∫ x in (m - δ)..m, f'' x * ((x - (m - δ)) ^ 2 / 2)) +
        (f (m + δ) * (m + δ - (m + δ)) - f m * (m - (m + δ)) -
        (f' (m + δ) * ((m + δ - (m + δ)) ^ 2 / 2) - f' m * ((m - (m + δ)) ^ 2 / 2)) +
        ∫ x in m..(m + δ), f'' x * ((x - (m + δ)) ^ 2 / 2)) - 2 * δ * f m =
        (∫ x in (m - δ)..m, f'' x * ((x - (m - δ)) ^ 2 / 2)) +
        ∫ x in m..(m + δ), f'' x * ((x - (m + δ)) ^ 2 / 2) by ring]
  exact (abs_add_le _ _).trans (by
    linarith [show M₂ * δ ^ 3 / 6 + M₂ * δ ^ 3 / 6 = M₂ * (2 * δ) ^ 3 / 24 by ring])

private lemma integral_neg2_to_3_eq_sum_60 (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x in (-2 : ℝ)..3, f x = ∑ i ∈ Finset.range 60, ∫ x in
      (-2 + (2 * (i : ℝ) + 1) / 24 - 1 / 24)..(-2 + (2 * (i : ℝ) + 1) / 24 + 1 / 24), f x := by
  have hsplit : ∀ n : ℕ, ∫ x in (-2 : ℝ)..(-2 + (n : ℝ) / 12), f x =
      ∑ i ∈ Finset.range n, ∫ x in (-2 + (i : ℝ) / 12)..(-2 + ((i : ℝ) + 1) / 12), f x := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]; push_cast
      exact (intervalIntegral.integral_add_adjacent_intervals
        hf.continuousOn.intervalIntegrable hf.continuousOn.intervalIntegrable).symm
  have h60 := hsplit 60; norm_num at h60; rw [h60]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1 <;> ring

end MidpointQuadrature

section RationalExpAndQuadratureVerification

private def floorDivQ (k : ℕ) (q : ℚ) : ℚ := ((k * q).floor : ℚ) / k
private def ceilDivQ (k : ℕ) (q : ℚ) : ℚ := ((k * q).ceil : ℚ) / k
private def taylorExp6Q (x : ℚ) : ℚ :=
  1 + x * (1 + x * (1 / 2 + x * (1 / 6 + x * (1 / 24 + x / 120))))
private def expErr6Q (x : ℚ) : ℚ := x ^ 6 * 7 / 4320
private def expLoQ (u : ℚ) : ℚ :=
  if u < -8 ∨ 8 < u then 0
  else (max 0 (floorDivQ 65536 (taylorExp6Q (max (-8) (floorDivQ 1024 u) / 8) -
    expErr6Q (max (-8) (floorDivQ 1024 u) / 8)))) ^ 8
private def expHiQ (u : ℚ) : ℚ :=
  if u ≤ -8 then (2 / 5 : ℚ) ^ 8
  else (max 0 (ceilDivQ 65536 (taylorExp6Q (min 8 (ceilDivQ 1024 u) / 8) +
    expErr6Q (min 8 (ceilDivQ 1024 u) / 8)))) ^ 8

private lemma floorDivQ_le {k : ℕ} (hk : 0 < k) (q : ℚ) : floorDivQ k q ≤ q := by
  rw [floorDivQ, div_le_iff₀ (Nat.cast_pos.mpr hk)]
  linarith [show ((k * q).floor : ℚ) ≤ k * q from by exact_mod_cast Rat.floor_le (k * q)]

private lemma le_ceilDivQ {k : ℕ} (hk : 0 < k) (q : ℚ) : q ≤ ceilDivQ k q := by
  rw [ceilDivQ, le_div_iff₀ (Nat.cast_pos.mpr hk)]
  linarith [show k * q ≤ ((k * q).ceil : ℚ) from by exact_mod_cast Rat.le_ceil (x := k * q)]

private lemma exp_bound_6 {x : ℚ} (hx : |x| ≤ 1) :
    ((taylorExp6Q x - expErr6Q x : ℚ) : ℝ) ≤ Real.exp (x : ℝ) ∧
      Real.exp (x : ℝ) ≤ ((taylorExp6Q x + expErr6Q x : ℚ) : ℝ) := by
  have hb := Real.exp_bound (x := (x : ℝ)) (by exact_mod_cast hx) (n := 6) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 6, (x : ℝ) ^ m / (m.factorial : ℝ) =
      ((taylorExp6Q x : ℚ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, taylorExp6Q,
      Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]; norm_num; ring
  have herr : |(x : ℝ)| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * (6 : ℕ))) =
      ((expErr6Q x : ℚ) : ℝ) := by
    rw [show |(x : ℝ)| ^ 6 = (x : ℝ) ^ 6 by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]; ring]
    simp only [expErr6Q, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]; norm_num; ring
  rw [hsum, herr] at hb; have hpair := abs_sub_le_iff.mp hb
  push_cast; exact ⟨by linarith [hpair.2], by linarith [hpair.1]⟩

private lemma expLoQ_le_exp (u : ℚ) : (expLoQ u : ℝ) ≤ Real.exp (u : ℝ) := by
  simp only [expLoQ]; split_ifs with h
  · simp only [Rat.cast_zero]; exact (Real.exp_pos _).le
  · push Not at h; set u₀ : ℚ := max (-8) (floorDivQ 1024 u)
    have hu₀_le : u₀ ≤ u := max_le h.1 (floorDivQ_le (by norm_num) u)
    have hlow := (exp_bound_6 (x := u₀ / 8)
      (abs_le.mpr ⟨by linarith [le_max_left (-8) (floorDivQ 1024 u)],
        by linarith [hu₀_le.trans h.2]⟩)).1
    set y : ℚ := taylorExp6Q (u₀ / 8) - expErr6Q (u₀ / 8)
    have hexp_mono : Real.exp ((u₀ / 8 : ℚ) : ℝ) ≤ Real.exp ((u : ℝ) / 8) :=
      Real.exp_le_exp.mpr (by
        push_cast; exact div_le_div_of_nonneg_right (by exact_mod_cast hu₀_le) (by norm_num))
    have hfl : (floorDivQ 65536 y : ℝ) ≤ y := by exact_mod_cast floorDivQ_le (by norm_num) y
    have hr : ((max 0 (floorDivQ 65536 y) : ℚ) : ℝ) ≤ Real.exp ((u : ℝ) / 8) := by
      push_cast; exact max_le (Real.exp_pos _).le (hfl.trans (hlow.trans hexp_mono))
    rw [show Real.exp (u : ℝ) = (Real.exp ((u : ℝ) / 8)) ^ 8 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    simpa only [Rat.cast_pow] using
      pow_le_pow_left₀ (by exact_mod_cast le_max_left (0 : ℚ) _) hr 8

private lemma exp_le_expHiQ {u : ℚ} (hu : u ≤ 8) : Real.exp (u : ℝ) ≤ (expHiQ u : ℝ) := by
  simp only [expHiQ]; split_ifs with h
  · have h8 : Real.exp (u : ℝ) ≤ Real.exp (-8 : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast h)
    have hpow : Real.exp (-8 : ℝ) = (Real.exp (-1 : ℝ)) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    refine h8.trans (hpow ▸ ?_)
    push_cast; exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le 8
  · push Not at h; set u₁ : ℚ := min 8 (ceilDivQ 1024 u)
    have hu₁_ge : u ≤ u₁ := le_min hu (le_ceilDivQ (by norm_num) u)
    have hup := (exp_bound_6 (x := u₁ / 8) (abs_le.mpr
      ⟨by linarith [(le_of_lt h).trans hu₁_ge],
       by linarith [min_le_left (8 : ℚ) (ceilDivQ 1024 u)]⟩)).2
    set z : ℚ := taylorExp6Q (u₁ / 8) + expErr6Q (u₁ / 8)
    have hexp_mono : Real.exp ((u : ℝ) / 8) ≤ Real.exp ((u₁ / 8 : ℚ) : ℝ) :=
      Real.exp_le_exp.mpr (by
        push_cast; exact div_le_div_of_nonneg_right (by exact_mod_cast hu₁_ge) (by norm_num))
    have hz : (z : ℝ) ≤ ceilDivQ 65536 z := by exact_mod_cast le_ceilDivQ (by norm_num) z
    have hr : Real.exp ((u : ℝ) / 8) ≤ ((max 0 (ceilDivQ 65536 z) : ℚ) : ℝ) := by
      push_cast; exact (hexp_mono.trans hup).trans (hz.trans (le_max_right _ _))
    rw [show Real.exp (u : ℝ) = (Real.exp ((u : ℝ) / 8)) ^ 8 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    simpa only [Rat.cast_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hr 8

private lemma abs_sub_mid_le_of_deriv_le {g g' : ℝ → ℝ} {m δ C : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hb : ∀ x ∈ Set.Icc (m - δ) (m + δ), |g' x| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc (m - δ) (m + δ)) : |g t - g m| ≤ C * δ := by
  have hm : m ∈ Set.Icc (m - δ) (m + δ) := ⟨by linarith, by linarith⟩
  have h1 := (convex_Icc (m - δ) (m + δ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hg x).differentiableAt)
    (fun x hx ↦ by simpa [(hg x).deriv] using hb x hx) hm ht
  exact h1.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) ((abs_nonneg _).trans (hb m hm)))

private def midQ (i : ℕ) : ℚ := -2 + (2 * (i : ℚ) + 1) / 24
private def phiQ (α₁ α₂ ε k t : ℚ) : ℚ := α₁ * t ^ 4 - α₂ * t ^ 3 + ε * t + k * (t + 1 / 2) ^ 2
private def phiDQ (α₁ α₂ ε k t : ℚ) : ℚ :=
  4 * α₁ * t ^ 3 - 3 * α₂ * t ^ 2 + ε + 2 * k * (t + 1 / 2)
private def phiDDQ (α₁ α₂ k t : ℚ) : ℚ := 12 * α₁ * t ^ 2 - 6 * α₂ * t + 2 * k
private def cellRadQ (i : ℕ) : ℚ := max |midQ i - 1 / 24| |midQ i + 1 / 24|
private def cellB2Q (α₁ α₂ k : ℚ) (i : ℕ) : ℚ :=
  |phiDDQ α₁ α₂ k (midQ i)| + (1 / 24) * (24 * α₁ * cellRadQ i + 6 * α₂)
private def cellB1Q (α₁ α₂ ε k : ℚ) (i : ℕ) : ℚ :=
  |phiDQ α₁ α₂ ε k (midQ i)| + (1 / 24) * cellB2Q α₁ α₂ k i
private def cellUQ (α₁ α₂ ε k : ℚ) (i : ℕ) : ℚ :=
  -(phiQ α₁ α₂ ε k (midQ i) - (1 / 24) * cellB1Q α₁ α₂ ε k i)
private def cellM2Q (α₁ α₂ ε c₀ : ℚ) (i : ℕ) : ℚ :=
  (cellB1Q α₁ α₂ ε 1 i ^ 2 + cellB2Q α₁ α₂ 1 i) * expHiQ (cellUQ α₁ α₂ ε 1 i) +
    c₀ * (cellB1Q α₁ α₂ ε 0 i ^ 2 + cellB2Q α₁ α₂ 0 i) * expHiQ (cellUQ α₁ α₂ ε 0 i)
private def sumLoQ (α₁ α₂ ε c₀ : ℚ) : ℚ := ∑ i : Fin 60, (1 / 12 : ℚ) *
  (expLoQ (-phiQ α₁ α₂ ε 1 (midQ i)) - c₀ * expHiQ (-phiQ α₁ α₂ ε 0 (midQ i)))
private def sumHiQ (α₁ α₂ ε c₀ : ℚ) : ℚ := ∑ i : Fin 60, (1 / 12 : ℚ) *
  (expHiQ (-phiQ α₁ α₂ ε 1 (midQ i)) - c₀ * expLoQ (-phiQ α₁ α₂ ε 0 (midQ i)))
private def errSumQ (α₁ α₂ ε c₀ : ℚ) : ℚ :=
  ∑ i : Fin 60, cellM2Q α₁ α₂ ε c₀ i * (1 / 12 : ℚ) ^ 3 / 24

private lemma cert_00 :
    (∀ i : Fin 60, cellUQ (14 / 25) (28 / 25) (6 / 5) 0 i ≤ 8 ∧
      cellUQ (14 / 25) (28 / 25) (6 / 5) 1 i ≤ 8) ∧
    (1 / 5000 : ℚ) < sumLoQ (14 / 25) (28 / 25) (6 / 5) (11 / 20) -
      errSumQ (14 / 25) (28 / 25) (6 / 5) (11 / 20) := by decide +kernel
private lemma cert_10 :
    (∀ i : Fin 60, cellUQ (14 / 25) (28 / 25) (4 / 5) 0 i ≤ 8 ∧
      cellUQ (14 / 25) (28 / 25) (4 / 5) 1 i ≤ 8) ∧
    sumHiQ (14 / 25) (28 / 25) (4 / 5) (11 / 20) +
      errSumQ (14 / 25) (28 / 25) (4 / 5) (11 / 20) < -(1 / 5000 : ℚ) := by decide +kernel
private lemma cert_11 :
    (∀ i : Fin 60, cellUQ (63 / 100) (107 / 100) (4 / 5) 0 i ≤ 8 ∧
      cellUQ (63 / 100) (107 / 100) (4 / 5) 1 i ≤ 8) ∧
    (1 / 5000 : ℚ) < sumLoQ (63 / 100) (107 / 100) (4 / 5) (11 / 20) -
      errSumQ (63 / 100) (107 / 100) (4 / 5) (11 / 20) := by decide +kernel

private noncomputable def phiR (α₁ α₂ ε k t : ℝ) : ℝ :=
  quarticPotentialScalar α₁ α₂ ε 0 t + k * (t + 1 / 2) ^ 2
private noncomputable def phiDR (α₁ α₂ ε k t : ℝ) : ℝ :=
  4 * α₁ * t ^ 3 - 3 * α₂ * t ^ 2 + ε + 2 * k * (t + 1 / 2)
private noncomputable def phiDDR (α₁ α₂ k t : ℝ) : ℝ := 12 * α₁ * t ^ 2 - 6 * α₂ * t + 2 * k
private noncomputable def integrand1D_d1 (α₁ α₂ ε c₀ t : ℝ) : ℝ :=
  -phiDR α₁ α₂ ε 1 t * Real.exp (-phiR α₁ α₂ ε 1 t) -
    c₀ * (-phiDR α₁ α₂ ε 0 t * Real.exp (-phiR α₁ α₂ ε 0 t))
private noncomputable def integrand1D_d2 (α₁ α₂ ε c₀ t : ℝ) : ℝ :=
  (phiDR α₁ α₂ ε 1 t ^ 2 - phiDDR α₁ α₂ 1 t) * Real.exp (-phiR α₁ α₂ ε 1 t) -
    c₀ * ((phiDR α₁ α₂ ε 0 t ^ 2 - phiDDR α₁ α₂ 0 t) * Real.exp (-phiR α₁ α₂ ε 0 t))

private lemma hasDerivAt_phiR (α₁ α₂ ε k t : ℝ) :
    HasDerivAt (phiR α₁ α₂ ε k) (phiDR α₁ α₂ ε k t) t := by
  have hS : HasDerivAt (fun x : ℝ ↦ k * (x + 1 / 2) ^ 2) (2 * k * (t + 1 / 2)) t :=
    ((((hasDerivAt_id t).add_const (1 / 2 : ℝ)).pow 2).const_mul k).congr_deriv (by
      simp only [Nat.cast_ofNat, id_eq]; ring)
  exact ((hasDerivAt_quarticPotentialScalar α₁ α₂ ε 0 t).add hS).congr_deriv (by simp only [phiDR])

private lemma hasDerivAt_phiDR (α₁ α₂ ε k t : ℝ) :
    HasDerivAt (phiDR α₁ α₂ ε k) (phiDDR α₁ α₂ k t) t := by
  have hVp : HasDerivAt (fun x : ℝ ↦ 4 * α₁ * x ^ 3 - 3 * α₂ * x ^ 2 + ε)
      (12 * α₁ * t ^ 2 - 6 * α₂ * t) t :=
    ((((hasDerivAt_pow 3 t).const_mul (4 * α₁)).sub
      ((hasDerivAt_pow 2 t).const_mul (3 * α₂))).add (hasDerivAt_const t ε)).congr_deriv (by
      simp only [Nat.cast_ofNat]; ring)
  exact (hVp.add (((hasDerivAt_id t).add_const (1 / 2 : ℝ)).const_mul (2 * k))).congr_deriv (by
    simp only [phiDDR]; ring)

private lemma hasDerivAt_integrand1D (α₁ α₂ ε c₀ t : ℝ) :
    HasDerivAt (integrand1D α₁ α₂ ε c₀) (integrand1D_d1 α₁ α₂ ε c₀ t) t := by
  rw [show integrand1D α₁ α₂ ε c₀ = fun x ↦
      Real.exp (-phiR α₁ α₂ ε 1 x) - c₀ * Real.exp (-phiR α₁ α₂ ε 0 x) by
    ext x; simp only [integrand1D, phiR, one_mul, zero_mul, add_zero]]
  refine (((hasDerivAt_phiR α₁ α₂ ε 1 t).neg.exp).sub
    (((hasDerivAt_phiR α₁ α₂ ε 0 t).neg.exp).const_mul c₀)).congr_deriv ?_
  simp only [Pi.neg_apply, integrand1D_d1]; ring

private lemma hasDerivAt_integrand1D_d1 (α₁ α₂ ε c₀ t : ℝ) :
    HasDerivAt (integrand1D_d1 α₁ α₂ ε c₀) (integrand1D_d2 α₁ α₂ ε c₀ t) t := by
  have h1 := (hasDerivAt_phiDR α₁ α₂ ε 1 t).neg.mul (hasDerivAt_phiR α₁ α₂ ε 1 t).neg.exp
  have h2 :=
    ((hasDerivAt_phiDR α₁ α₂ ε 0 t).neg.mul (hasDerivAt_phiR α₁ α₂ ε 0 t).neg.exp).const_mul c₀
  refine (h1.sub h2).congr_deriv ?_; simp only [Pi.neg_apply, integrand1D_d2]; ring

private lemma phi_term_d2_bound {α₁ α₂ ε k : ℚ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (i : Fin 60)
    (hU : cellUQ α₁ α₂ ε k i ≤ 8)
    {t : ℝ} (ht : t ∈ Set.Icc ((midQ i : ℝ) - 1 / 24) ((midQ i : ℝ) + 1 / 24)) :
    |(phiDR α₁ α₂ ε k t ^ 2 - phiDDR α₁ α₂ k t) * Real.exp (-phiR α₁ α₂ ε k t)| ≤
      ((cellB1Q α₁ α₂ ε k i : ℝ) ^ 2 + (cellB2Q α₁ α₂ k i : ℝ)) *
        (expHiQ (cellUQ α₁ α₂ ε k i) : ℝ) := by
  set m : ℝ := (midQ i : ℝ); set δ : ℝ := 1 / 24
  have hδ : (0 : ℝ) ≤ δ := by norm_num
  have hα₁R : (0 : ℝ) ≤ α₁ := by exact_mod_cast hα₁
  have hα₂R : (0 : ℝ) ≤ α₂ := by exact_mod_cast hα₂
  have hrad : ∀ x ∈ Set.Icc (m - δ) (m + δ), |x| ≤ (cellRadQ i : ℝ) := fun x hx ↦ by
    have h1 : |m - δ| ≤ (cellRadQ i : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr (le_max_left |midQ i - 1 / 24| |midQ i + 1 / 24|)
      dsimp only [m, δ, cellRadQ]; push_cast at h ⊢; exact h
    have h2 : |m + δ| ≤ (cellRadQ i : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr (le_max_right |midQ i - 1 / 24| |midQ i + 1 / 24|)
      dsimp only [m, δ, cellRadQ]; push_cast at h ⊢; exact h
    exact abs_le.mpr ⟨by linarith [neg_abs_le (m - δ), hx.1, h1],
      by linarith [le_abs_self (m + δ), hx.2, h2]⟩
  have hdd_deriv : ∀ x, HasDerivAt (phiDDR (α₁ : ℝ) (α₂ : ℝ) (k : ℝ))
      (24 * (α₁ : ℝ) * x - 6 * (α₂ : ℝ)) x := fun x ↦ by
    unfold phiDDR
    exact ((((hasDerivAt_pow 2 x).const_mul (12 * (α₁ : ℝ))).sub
      ((hasDerivAt_id x).const_mul (6 * (α₂ : ℝ)))).add (hasDerivAt_const x _)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hddd_bdd : ∀ x ∈ Set.Icc (m - δ) (m + δ),
      |24 * (α₁ : ℝ) * x - 6 * (α₂ : ℝ)| ≤ 24 * (α₁ : ℝ) * (cellRadQ i : ℝ) + 6 * (α₂ : ℝ) :=
    fun x hx ↦ (abs_sub _ _).trans (by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg hα₁R, abs_of_nonneg hα₂R]
      exact add_le_add (mul_le_mul_of_nonneg_left (hrad x hx) (by positivity)) le_rfl)
  have hB2 : ∀ x ∈ Set.Icc (m - δ) (m + δ),
      |phiDDR (α₁ : ℝ) (α₂ : ℝ) (k : ℝ) x| ≤ (cellB2Q α₁ α₂ k i : ℝ) := fun x hx ↦ by
    have hcast : (cellB2Q α₁ α₂ k i : ℝ) = |phiDDR (α₁ : ℝ) (α₂ : ℝ) (k : ℝ) m| +
        (24 * (α₁ : ℝ) * (cellRadQ i : ℝ) + 6 * (α₂ : ℝ)) * δ := by
      simp only [cellB2Q, phiDDQ, phiDDR, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_sub,
        Rat.cast_ofNat, Rat.cast_pow, m, δ]; ring
    linarith [abs_sub_mid_le_of_deriv_le hδ hdd_deriv hddd_bdd hx,
      abs_sub_abs_le_abs_sub (phiDDR (α₁ : ℝ) (α₂ : ℝ) (k : ℝ) x)
        (phiDDR (α₁ : ℝ) (α₂ : ℝ) (k : ℝ) m)]
  have hB1 : ∀ x ∈ Set.Icc (m - δ) (m + δ),
      |phiDR (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (k : ℝ) x| ≤ (cellB1Q α₁ α₂ ε k i : ℝ) := fun x hx ↦ by
    have hcast : (cellB1Q α₁ α₂ ε k i : ℝ) =
        |phiDR (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (k : ℝ) m| + (cellB2Q α₁ α₂ k i : ℝ) * δ := by
      simp only [cellB1Q, phiDQ, phiDR, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_sub,
        Rat.cast_ofNat, Rat.cast_pow, Rat.cast_div, Rat.cast_one, m, δ]; ring
    linarith [abs_sub_mid_le_of_deriv_le hδ (hasDerivAt_phiDR (α₁ : ℝ) α₂ ε k) hB2 hx,
      abs_sub_abs_le_abs_sub (phiDR (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (k : ℝ) x)
        (phiDR (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (k : ℝ) m)]
  have hexp : Real.exp (-phiR (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (k : ℝ) t) ≤
      (expHiQ (cellUQ α₁ α₂ ε k i) : ℝ) := by
    have hdiff := abs_sub_mid_le_of_deriv_le hδ (hasDerivAt_phiR (α₁ : ℝ) α₂ ε k) hB1 ht
    have hcast : (cellUQ α₁ α₂ ε k i : ℝ) =
        -(phiR (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (k : ℝ) m - (cellB1Q α₁ α₂ ε k i : ℝ) * δ) := by
      simp only [cellUQ, phiQ, phiR, quarticPotentialScalar_apply, Rat.cast_neg, Rat.cast_sub,
        Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one,
        m, δ]; ring
    exact (Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp hdiff).2])).trans (exp_le_expHiQ hU)
  have hB2_nn : (0 : ℝ) ≤ (cellB2Q α₁ α₂ k i : ℝ) := (abs_nonneg _).trans (hB2 t ht)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsq : phiDR (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (k : ℝ) t ^ 2 ≤ (cellB1Q α₁ α₂ ε k i : ℝ) ^ 2 :=
    sq_abs (phiDR (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (k : ℝ) t) ▸
      pow_le_pow_left₀ (abs_nonneg _) (hB1 t ht) 2
  refine mul_le_mul ((abs_sub _ _).trans ?_) hexp (Real.exp_pos _).le (by positivity)
  rw [abs_of_nonneg (sq_nonneg _)]; exact add_le_add hsq (hB2 t ht)

private lemma integral_integrand1D_Icc_bounds {α₁ α₂ ε c₀ : ℚ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hc0 : 0 ≤ c₀)
    (hcell : ∀ i : Fin 60, cellUQ α₁ α₂ ε 0 i ≤ 8 ∧ cellUQ α₁ α₂ ε 1 i ≤ 8) :
    ((sumLoQ α₁ α₂ ε c₀ - errSumQ α₁ α₂ ε c₀ : ℚ) : ℝ) ≤
      ∫ t in (-2 : ℝ)..3, integrand1D (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (c₀ : ℝ) t ∧
    ∫ t in (-2 : ℝ)..3, integrand1D (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (c₀ : ℝ) t ≤
      ((sumHiQ α₁ α₂ ε c₀ + errSumQ α₁ α₂ ε c₀ : ℚ) : ℝ) := by
  set f := integrand1D (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (c₀ : ℝ)
  set f' := integrand1D_d1 (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (c₀ : ℝ)
  set f'' := integrand1D_d2 (α₁ : ℝ) (α₂ : ℝ) (ε : ℝ) (c₀ : ℝ)
  have hf_cont : Continuous f := by
    dsimp only [f]; unfold integrand1D; simp only [quarticPotentialScalar_apply]; fun_prop
  have hf''_cont : Continuous f'' := by
    dsimp only [f'']; unfold integrand1D_d2 phiDR phiDDR phiR
    simp only [quarticPotentialScalar_apply]; fun_prop
  have hc0R : (0 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc0
  have hd2_bdd : ∀ i : Fin 60, ∀ t ∈ Set.Icc ((midQ i : ℝ) - 1 / 24) ((midQ i : ℝ) + 1 / 24),
      |f'' t| ≤ (cellM2Q α₁ α₂ ε c₀ i : ℝ) := fun i t ht ↦ by
    have h1 := phi_term_d2_bound hα₁ hα₂ i (hcell i).2 ht
    have h0 := phi_term_d2_bound hα₁ hα₂ i (hcell i).1 ht
    rw [show (cellM2Q α₁ α₂ ε c₀ i : ℝ) = ((cellB1Q α₁ α₂ ε 1 i : ℝ) ^ 2 +
        (cellB2Q α₁ α₂ 1 i : ℝ)) * (expHiQ (cellUQ α₁ α₂ ε 1 i) : ℝ) + (c₀ : ℝ) *
        (((cellB1Q α₁ α₂ ε 0 i : ℝ) ^ 2 + (cellB2Q α₁ α₂ 0 i : ℝ)) *
          (expHiQ (cellUQ α₁ α₂ ε 0 i) : ℝ)) by
      simp only [cellM2Q, Rat.cast_add, Rat.cast_mul, Rat.cast_pow]; ring]
    dsimp only [f'', integrand1D_d2]; push_cast at h0 h1
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_nonneg hc0R]; exact mul_le_mul_of_nonneg_left h0 hc0R
  rw [integral_neg2_to_3_eq_sum_60 f hf_cont, ← Fin.sum_univ_eq_sum_range]
  have hcell_quad : ∀ i : Fin 60, |(∫ x in (-2 + (2 * ((i : ℕ) : ℝ) + 1) / 24 - 1 / 24)..
      (-2 + (2 * ((i : ℕ) : ℝ) + 1) / 24 + 1 / 24), f x) - (1 / 12 : ℝ) * f (midQ i)| ≤
      (cellM2Q α₁ α₂ ε c₀ i : ℝ) * (1 / 12 : ℝ) ^ 3 / 24 := fun i ↦ by
    have hm : -2 + (2 * ((i : ℕ) : ℝ) + 1) / 24 = (midQ i : ℝ) := by
      simp only [midQ, Rat.cast_add, Rat.cast_neg, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_ofNat, Rat.cast_one]
    have hq := abs_integral_sub_midpoint_le (f := f) (f' := f') (f'' := f'') (m := (midQ i : ℝ))
      (δ := 1 / 24) (M₂ := (cellM2Q α₁ α₂ ε c₀ i : ℝ)) (by norm_num)
      (fun x _ ↦ hasDerivAt_integrand1D _ _ _ _ x) (fun x _ ↦ hasDerivAt_integrand1D_d1 _ _ _ _ x)
      hf''_cont.continuousOn (hd2_bdd i)
    rw [show (2 * (1 / 24 : ℝ)) = 1 / 12 by norm_num] at hq; simpa only [hm] using hq
  have hmid_bounds : ∀ i : Fin 60,
      (1 / 12 : ℝ) * ((expLoQ (-phiQ α₁ α₂ ε 1 (midQ i)) : ℝ) -
          (c₀ : ℝ) * (expHiQ (-phiQ α₁ α₂ ε 0 (midQ i)) : ℝ)) ≤ (1 / 12 : ℝ) * f (midQ i) ∧
      (1 / 12 : ℝ) * f (midQ i) ≤ (1 / 12 : ℝ) * ((expHiQ (-phiQ α₁ α₂ ε 1 (midQ i)) : ℝ) -
          (c₀ : ℝ) * (expLoQ (-phiQ α₁ α₂ ε 0 (midQ i)) : ℝ)) := fun i ↦ by
    have hB2_nn : ∀ k, 0 ≤ cellB2Q α₁ α₂ k i := fun k ↦ by
      have : 0 ≤ cellRadQ i := le_max_of_le_left (abs_nonneg _); unfold cellB2Q; positivity
    have hp_le : ∀ k, -phiQ α₁ α₂ ε k (midQ i) ≤ cellUQ α₁ α₂ ε k i := fun k ↦ by
      have := hB2_nn k; unfold cellUQ cellB1Q
      linarith [abs_nonneg (phiDQ α₁ α₂ ε k (midQ i))]
    have hf_eq : f (midQ i) = Real.exp ((-phiQ α₁ α₂ ε 1 (midQ i) : ℚ) : ℝ) -
        (c₀ : ℝ) * Real.exp ((-phiQ α₁ α₂ ε 0 (midQ i) : ℚ) : ℝ) := by
      simp only [f, integrand1D, phiQ, quarticPotentialScalar_apply, Rat.cast_neg, Rat.cast_add,
        Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one,
        Rat.cast_zero]; ring_nf
    rw [hf_eq]
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub (expLoQ_le_exp _)
      (mul_le_mul_of_nonneg_left (exp_le_expHiQ ((hp_le 0).trans (hcell i).1)) hc0R))
      (by norm_num), mul_le_mul_of_nonneg_left (sub_le_sub
      (exp_le_expHiQ ((hp_le 1).trans (hcell i).2))
      (mul_le_mul_of_nonneg_left (expLoQ_le_exp _) hc0R)) (by norm_num)⟩
  have hsum_err : |(∑ i : Fin 60, ∫ x in (-2 + (2 * ((i : ℕ) : ℝ) + 1) / 24 - 1 / 24)..
      (-2 + (2 * ((i : ℕ) : ℝ) + 1) / 24 + 1 / 24), f x) -
      ∑ i : Fin 60, (1 / 12 : ℝ) * f (midQ i)| ≤ (errSumQ α₁ α₂ ε c₀ : ℝ) := by
    rw [← Finset.sum_sub_distrib, show (errSumQ α₁ α₂ ε c₀ : ℝ) = ∑ i : Fin 60,
      (cellM2Q α₁ α₂ ε c₀ i : ℝ) * (1 / 12 : ℝ) ^ 3 / 24 by
      simp only [errSumQ, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_one,
        Rat.cast_ofNat]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hcell_quad i)
  have hsum_lo : (sumLoQ α₁ α₂ ε c₀ : ℝ) ≤ ∑ i : Fin 60, (1 / 12 : ℝ) * f (midQ i) := by
    simp only [sumLoQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_sub]; exact Finset.sum_le_sum fun i _ ↦ (hmid_bounds i).1
  have hsum_hi : ∑ i : Fin 60, (1 / 12 : ℝ) * f (midQ i) ≤ (sumHiQ α₁ α₂ ε c₀ : ℝ) := by
    simp only [sumHiQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_sub]; exact Finset.sum_le_sum fun i _ ↦ (hmid_bounds i).2
  have hpair := abs_le.mp hsum_err; push_cast; exact ⟨by linarith, by linarith⟩

end RationalExpAndQuadratureVerification

section Figure1MainTheorems

private lemma figure1_stationaryMean_bounds
    (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ)
    {α₁ α₂ εq : ℚ} (hα₁q : 0.56 ≤ (α₁ : ℝ)) (hα₂1q : 1.07 ≤ (α₂ : ℝ))
    (hα₂2q : (α₂ : ℝ) ≤ 1.12) (hε1q : 0.8 ≤ (εq : ℝ)) (hε2q : (εq : ℝ) ≤ 1.2)
    (hα₀ : α 0 = α₁) (hα₁ : α 1 = α₂) (hε : ε 0 = εq)
    (hcell : ∀ i : Fin 60, cellUQ α₁ α₂ εq 0 i ≤ 8 ∧ cellUQ α₁ α₂ εq 1 i ≤ 8) :
    (((1 / 5000 : ℚ) < sumLoQ α₁ α₂ εq (11 / 20) - errSumQ α₁ α₂ εq (11 / 20)) →
      (11 / 20 : ℝ) < stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε α c)
        exampleSuccess) ∧
    ((sumHiQ α₁ α₂ εq (11 / 20) + errSumQ α₁ α₂ εq (11 / 20) < -(1 / 5000 : ℚ)) →
      stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε α c) exampleSuccess <
        (11 / 20 : ℝ)) := by
  have hα_pos : 0 < α 0 := by linarith
  have hZ := quarticPartitionFunction_pos (Real.sqrt_ne_zero'.mpr zero_lt_two) ε hα_pos 0
  have hsub := stationaryMean_sub_const_eq ε hα_pos c (11 / 20)
  have htail := abs_le.mp (abs_integral_sub_Icc_le hα₁q hα₂1q hα₂2q hε1q hε2q
    (by norm_num : (0 : ℝ) ≤ 11 / 20) (by norm_num : (11 / 20 : ℝ) ≤ 1))
  have hmid := integral_integrand1D_Icc_bounds (Rat.cast_nonneg.mp (show (0 : ℝ) ≤ α₁ by linarith))
    (Rat.cast_nonneg.mp (show (0 : ℝ) ≤ α₂ by linarith)) (c₀ := 11 / 20) (by norm_num) hcell
  rw [show ((11 / 20 : ℚ) : ℝ) = (11 / 20 : ℝ) by norm_num] at hmid
  refine ⟨fun hcert ↦ ?_, fun hcert ↦ ?_⟩
  · have hcertR : (1 / 5000 : ℝ) <
        ((sumLoQ α₁ α₂ εq (11 / 20) - errSumQ α₁ α₂ εq (11 / 20) : ℚ) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Rat.cast_lt (K := ℝ).mpr hcert
    have hint_pos : 0 < ∫ t : ℝ, integrand1D (α 0) (α 1) (ε 0) (11 / 20) t := by
      rw [hα₀, hα₁, hε]; linarith
    linarith [mul_pos (inv_pos.mpr hZ) hint_pos]
  · have hcertR : ((sumHiQ α₁ α₂ εq (11 / 20) +
        errSumQ α₁ α₂ εq (11 / 20) : ℚ) : ℝ) < -(1 / 5000 : ℝ) := by
      simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        Rat.cast_lt (K := ℝ).mpr hcert
    have hint_neg : ∫ t : ℝ, integrand1D (α 0) (α 1) (ε 0) (11 / 20) t < 0 := by
      rw [hα₀, hα₁, hε]; linarith
    linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hZ) hint_neg]

/-- **Figure 1 stationary mean inequalities (`\label{eq:SbIneq}`, Eq. (4.6))**:
for Figure 1 parameters ($\sigma = \sqrt{2}$, $\epsilon_0 = 1.2$, $\epsilon_1 = 0.8$,
$\alpha_0 = (0.56, 1.12)$, $\alpha_1 = (0.63, 1.07)$) and any shift constant $c \in \mathbb{R}$,
$\bar{S}_{\epsilon_1,\alpha_0} < \bar{S}_{\epsilon_0,\alpha_0}$ and
$\bar{S}_{\epsilon_1,\alpha_0} < \bar{S}_{\epsilon_1,\alpha_1}$. -/
theorem figure1_stationaryMean_inequalities
    (ε₀ ε₁ : StressorSpace 1) (α₀ α₁ : AdaptationSpace 2) (c : ℝ)
    (hε₀ : ε₀ 0 = 1.2) (hε₁ : ε₁ 0 = 0.8)
    (hα₀0 : α₀ 0 = 0.56) (hα₀1 : α₀ 1 = 1.12)
    (hα₁0 : α₁ 0 = 0.63) (hα₁1 : α₁ 1 = 1.07) :
    stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε₁ α₀ c) exampleSuccess <
      stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε₀ α₀ c) exampleSuccess ∧
    stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε₁ α₀ c) exampleSuccess <
      stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε₁ α₁ c) exampleSuccess := by
  have h00 := (figure1_stationaryMean_bounds ε₀ α₀ c (α₁ := 14 / 25) (α₂ := 28 / 25) (εq := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hα₀0]) (by norm_num [hα₀1]) (by norm_num [hε₀]) cert_00.1).1 cert_00.2
  have h10 := (figure1_stationaryMean_bounds ε₁ α₀ c (α₁ := 14 / 25) (α₂ := 28 / 25) (εq := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hα₀0]) (by norm_num [hα₀1]) (by norm_num [hε₁]) cert_10.1).2 cert_10.2
  have h11 := (figure1_stationaryMean_bounds ε₁ α₁ c (α₁ := 63 / 100) (α₂ := 107 / 100)
    (εq := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hα₁0]) (by norm_num [hα₁1]) (by norm_num [hε₁]) cert_11.1).1 cert_11.2
  exact ⟨h10.trans h00, h10.trans h11⟩

/-- **Adaptation-resilience regime characterization for Figure 1**:
combining `figure1_stationaryMean_inequalities` with `resilienceAdaptation_mem_Ioo_iff` and
`one_lt_resilienceAdaptation_iff` in the overshoot ($\bar{S}^\tau_{\epsilon_1,\alpha_0} <
\bar{S}_{\epsilon_1,\alpha_0}$) and monotone ($\bar{S}_{\epsilon_1,\alpha_0} <
\bar{S}^\tau_{\epsilon_1,\alpha_0} < \bar{S}_{\epsilon_1,\alpha_1} <
\bar{S}_{\epsilon_0,\alpha_0}$) regimes. -/
theorem figure1_resilienceAdaptation_regimes
    (ε₀ ε₁ : StressorSpace 1) (α₀ α₁ : AdaptationSpace 2) (c Stau : ℝ)
    (hε₀ : ε₀ 0 = 1.2) (hε₁ : ε₁ 0 = 0.8)
    (hα₀0 : α₀ 0 = 0.56) (hα₀1 : α₀ 1 = 1.12)
    (hα₁0 : α₁ 0 = 0.63) (hα₁1 : α₁ 1 = 1.07) :
    let S00 := stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε₀ α₀ c) exampleSuccess
    let S10 := stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε₁ α₀ c) exampleSuccess
    let S11 := stationaryMean (quarticStationaryDensity (Real.sqrt 2) ε₁ α₁ c) exampleSuccess
    (Stau < S10 →
      0 < resilienceAdaptation S00 S11 Stau ∧
        (((0 < resilienceAdaptation S00 S11 Stau ∧
            resilienceAdaptation S00 S11 Stau < 1) ↔ S11 < S00) ∧
          (1 < resilienceAdaptation S00 S11 Stau ↔ S00 < S11))) ∧
    (S10 < Stau ∧ Stau < S11 ∧ S11 < S00 →
      0 < resilienceAdaptation S00 S11 Stau ∧ resilienceAdaptation S00 S11 Stau < 1) := by
  intro S00 S10 S11
  obtain ⟨h10_00, h10_11⟩ :=
    figure1_stationaryMean_inequalities ε₀ ε₁ α₀ α₁ c hε₀ hε₁ hα₀0 hα₀1 hα₁0 hα₁1
  refine ⟨fun htau ↦ ?_, fun ⟨_, htau_11, h11_00⟩ ↦
    (resilienceAdaptation_mem_Ioo_iff (htau_11.trans h11_00)).mpr ⟨htau_11, h11_00⟩⟩
  have hdetr : Stau < S00 := htau.trans h10_00
  have h11 : Stau < S11 := htau.trans h10_11
  refine ⟨?_, ?_, one_lt_resilienceAdaptation_iff hdetr⟩
  · rw [resilienceAdaptation_apply]; exact div_pos (sub_pos.mpr h11) (sub_pos.mpr hdetr)
  · rw [resilienceAdaptation_mem_Ioo_iff hdetr]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h11, h⟩⟩

end Figure1MainTheorems

end Papers.arxiv_2307_06974
