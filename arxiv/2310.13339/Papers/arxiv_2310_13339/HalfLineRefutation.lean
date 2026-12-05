module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Sirio Legramanti,
   "Bootstrap-based tests for the total time on test and the excess wealth orders",
   arXiv:2310.13339, https://arxiv.org/abs/2310.13339, DOI:
   https://doi.org/10.1016/j.jspi.2025.106315. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13339.DipDistribution
public import Papers.arxiv_2310_13339.TransformsAndOrders
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Smooth Half-Line Counterexample Refuting Theorem 1, Corollary 1, and Corollary 2

Proves that `dipMeasure` (`dipDensity`), despite satisfying `SatisfiesAss1HalfLine`, refutes
Theorem 1, Corollary 1, and Corollary 2 via (A) limiting-formula variance blowup and Gaussian
continuous-path impossibility, and (B) direct finite-sample `¬ TendstoInDistribution`.
All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Papers.arxiv_2310_13339 unitInterval ENNReal NNReal Topology

/-! ### Part (A): Limiting Formula Core Integrability and Variance Blowup -/

private abbrev IsStdBridge {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (B₁ : ℝ → Ω' → ℝ) : Prop :=
  (∀ ω, ContinuousOn (fun y ↦ B₁ y ω) (Set.Icc 0 1)) ∧
  (∀ y ∈ Set.Icc (0 : ℝ) 1, Integrable (B₁ y) P') ∧
  (∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ ω, B₁ y ω ∂P' = 0) ∧
  (∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    Integrable (fun ω ↦ B₁ y ω * B₁ z ω) P' ∧ cov[B₁ y, B₁ z; P'] = min y z - y * z)

private lemma aestronglyMeasurable_prod_of_continuousOn {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {B₁ : ℝ → Ω' → ℝ}
    (hcont : ∀ ω, ContinuousOn (fun y ↦ B₁ y ω) (Set.Icc 0 1))
    (hm : ∀ y ∈ Set.Icc (0 : ℝ) 1, AEStronglyMeasurable (B₁ y) P') :
    AEStronglyMeasurable (Function.uncurry B₁)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod P') := by
  refine (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
    measurable_fst).aestronglyMeasurable.apply_of_forall_of_continuousAt
    (fun y : I ↦ (hm y.1 y.2).comp_snd) (ae_of_all _ fun p ↦
      (continuousOn_iff_continuous_domRestrict.mp (hcont p.2)).continuousAt)).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with p hp
  change B₁ (max 0 (min 1 p.1)) p.2 = B₁ p.1 p.2; rw [min_eq_right hp.2.le, max_eq_right hp.1.le]

private lemma bridge_memLp_and_integral_sq {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {B₁ : ℝ → Ω' → ℝ}
    (hb : IsStdBridge P' B₁) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (B₁ y) 2 P' ∧ ∫ ω, B₁ y ω ^ 2 ∂P' = y * (1 - y) := by
  refine ⟨(memLp_two_iff_integrable_sq (hb.2.1 y hy).aestronglyMeasurable).mpr
    (by simpa only [sq] using (hb.2.2.2 y hy y hy).1), ?_⟩
  rw [← variance_of_integral_eq_zero (hb.2.1 y hy).aemeasurable (hb.2.2.1 y hy),
    ← covariance_self (hb.2.1 y hy).aemeasurable, (hb.2.2.2 y hy y hy).2, min_self]; ring

private noncomputable def dipMaj (y : ℝ) : ℝ := Real.sqrt (1 - y) / dipQuantileDensity y

private lemma dipQuantileSlice_lintegral_sq {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {B₁ : ℝ → Ω' → ℝ}
    (hb : IsStdBridge P' B₁) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    MemLp (fun ω ↦ B₁ y ω / dipQuantileDensity y) 2 P' ∧
      (∫⁻ ω, ‖B₁ y ω / dipQuantileDensity y‖ₑ ^ (2 : ℝ) ∂P') ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal (dipMaj y) := by
  obtain ⟨hLp, hsq⟩ := bridge_memLp_and_integral_sq hb ⟨hy.1.le, hy.2.le⟩
  have hdiv : MemLp (fun ω ↦ B₁ y ω / dipQuantileDensity y) 2 P' := by
    simpa only [div_eq_inv_mul] using hLp.const_mul _
  have h2 : ∫⁻ ω, ‖B₁ y ω / dipQuantileDensity y‖ₑ ^ (2 : ℝ) ∂P' ≤
      ENNReal.ofReal (dipMaj y ^ 2) := by
    rw [lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two, sq_abs], ← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq hdiv.aestronglyMeasurable).mp hdiv)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [div_pow, integral_div, hsq, dipMaj, Real.sq_sqrt (sub_nonneg.mpr hy.2.le)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sub_nonneg.mpr hy.2.le) hy.2.le)
      (sq_nonneg _)
  refine ⟨hdiv, (ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq ?_⟩
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow, dipMaj, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _)
      (dipQuantileDensity_pos y).le)]

private lemma integrable_dipMul_of_memLp {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hb : IsStdBridge P' B₁) {S : Set ℝ} (hS : MeasurableSet S) (hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1)
    {U : Ω' → ℝ} (hU : MemLp U 2 P') :
    Integrable (fun p : ℝ × Ω' ↦ U p.2 * (B₁ p.1 p.2 / dipQuantileDensity p.1))
      ((volume.restrict S).prod P') := by
  have hsm : AEStronglyMeasurable (fun p : ℝ × Ω' ↦ U p.2 * (B₁ p.1 p.2 / dipQuantileDensity p.1))
      ((volume.restrict S).prod P') := hU.aestronglyMeasurable.comp_snd.mul
    ((((aestronglyMeasurable_prod_of_continuousOn hb.1 fun y hy ↦
      (hb.2.1 y hy).aestronglyMeasurable).mono_measure
        (Measure.prod_mono (Measure.restrict_mono hS_sub le_rfl) le_rfl)).mul
      (measurable_dipQuantileDensity.comp measurable_fst).inv.aestronglyMeasurable).congr
        (ae_of_all _ fun p ↦ (div_eq_mul_inv _ _).symm))
  refine ⟨hsm, ?_⟩
  change ∫⁻ p, ‖U p.2 * (B₁ p.1 p.2 / dipQuantileDensity p.1)‖ₑ ∂((volume.restrict S).prod P') < ∞
  rw [lintegral_prod _ hsm.eNorm]
  have hmaj : ∀ᵐ y ∂volume.restrict S, ∫⁻ ω, ‖U ω * (B₁ y ω / dipQuantileDensity y)‖ₑ ∂P' ≤
      eLpNorm U 2 P' * ENNReal.ofReal (dipMaj y) :=
    ae_restrict_of_forall_mem hS fun y hy ↦ by
      obtain ⟨hhy_Lp, hhy_e⟩ := dipQuantileSlice_lintegral_sq hb (hS_sub hy)
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq P' Real.HolderConjugate.two_two
        hU.aestronglyMeasurable.eNorm hhy_Lp.aestronglyMeasurable.eNorm
      have hUn : (∫⁻ ω, ‖U ω‖ₑ ^ (2 : ℝ) ∂P') ^ (1 / (2 : ℝ)) = eLpNorm U 2 P' := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hU.aestronglyMeasurable, ENNReal.toReal_ofNat]
      exact (lintegral_congr fun ω ↦ eNorm_mul (U ω) _).le.trans
        ((hUn ▸ hh).trans (mul_le_mul' le_rfl (by simpa only [one_div] using hhy_e)))
  refine (lintegral_mono_ae hmaj).trans_lt ?_; dsimp only [dipMaj]
  have hfm : Measurable fun x : ℝ ↦
      ENNReal.ofReal (Real.sqrt (1 - x) / dipQuantileDensity x) :=
    ((continuous_const.sub continuous_id).sqrt.measurable.div
      measurable_dipQuantileDensity).ennreal_ofReal
  rw [lintegral_const_mul _ hfm]
  exact ENNReal.mul_lt_top hU.eLpNorm_lt_top ((lintegral_mono' (Measure.restrict_mono hS_sub le_rfl)
    le_rfl).trans_lt (lintegral_sqrt_one_sub_div_dipQuantileDensity.trans_lt ENNReal.ofReal_lt_top))

private lemma limitIntegral_memLp_and_var {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hb : IsStdBridge P' B₁) {S : Set ℝ} (hS : MeasurableSet S) (hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1) :
    MemLp (fun ω ↦ ∫ y in S, B₁ y ω / dipQuantileDensity y) 2 P' ∧
      (∫ ω, (∫ y in S, B₁ y ω / dipQuantileDensity y) ∂P' = 0) ∧
      Var[fun ω ↦ ∫ y in S, B₁ y ω / dipQuantileDensity y; P'] ≤ 8 / dipNormConst := by
  set μS : Measure ℝ := volume.restrict S
  have hint_prod : Integrable (fun p : ℝ × Ω' ↦ B₁ p.1 p.2 / dipQuantileDensity p.1) (μS.prod P') :=
    (integrable_dipMul_of_memLp hb hS hS_sub (memLp_const (1 : ℝ))).congr
      (ae_of_all _ fun _ ↦ one_mul _)
  have hf_ae : AEMeasurable (Function.uncurry fun ω y ↦ ‖B₁ y ω / dipQuantileDensity y‖ₑ)
      (P'.prod μS) := hint_prod.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
    (Measure.measurePreserving_swap (μ := P') (ν := μS)).quasiMeasurePreserving
  have hsq_bound : ∫⁻ ω, (∫⁻ y, ‖B₁ y ω / dipQuantileDensity y‖ₑ ∂μS) ^ 2 ∂P' ≤
      ENNReal.ofReal (8 / dipNormConst) := by
    have hpow := ENNReal.rpow_le_rpow ((TauCeti.lintegral_Lp_lintegral_le hf_ae
      (by norm_num : (1 : ℝ) ≤ 2)).trans ((lintegral_mono_ae (ae_restrict_of_forall_mem hS
        fun y hy ↦ (dipQuantileSlice_lintegral_sq hb (hS_sub hy)).2)).trans
        ((lintegral_mono' (Measure.restrict_mono hS_sub le_rfl) le_rfl).trans
          lintegral_sqrt_one_sub_div_dipQuantileDensity))) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
      Real.sq_sqrt (div_nonneg (by norm_num) dipNormConst_pos.le)] at hpow
    simpa only [ENNReal.rpow_two] using hpow.trans_eq (by congr 1; ring)
  have hmemLp : MemLp (fun ω ↦ ∫ y in S, B₁ y ω / dipQuantileDensity y) 2 P' :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hint_prod.integral_prod_right.aestronglyMeasurable).mpr (by
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
        exact (lintegral_mono fun ω ↦ pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2
          ).trans_lt (hsq_bound.trans_lt ENNReal.ofReal_lt_top))
  have hint0 : ∫ ω, (∫ y in S, B₁ y ω / dipQuantileDensity y) ∂P' = 0 := by
    rw [integral_integral_swap (f := fun ω y ↦ B₁ y ω / dipQuantileDensity y) hint_prod.swap]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [integral_div, hb.2.2.1 y ⟨(hS_sub hy).1.le, (hS_sub hy).2.le⟩, zero_div]
  refine ⟨hmemLp, hint0, ?_⟩
  rw [variance_of_integral_eq_zero hmemLp.aestronglyMeasurable.aemeasurable hint0,
    ← ENNReal.ofReal_le_ofReal_iff (div_nonneg (by norm_num) dipNormConst_pos.le),
    ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq
      hmemLp.aestronglyMeasurable).mp hmemLp) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact (lintegral_mono fun ω ↦ by
    rw [← sq_abs (∫ y in S, B₁ y ω / dipQuantileDensity y), ENNReal.ofReal_pow (abs_nonneg _),
      ← Real.eNorm_eq_ofReal_abs]; exact pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2
    ).trans hsq_bound

private lemma cov_mul_setIntegral_eq {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hb : IsStdBridge P' B₁) {S : Set ℝ} (hS : MeasurableSet S) (hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1)
    {U : Ω' → ℝ} (hU_Lp : MemLp U 2 P') (hU_mean : ∫ ω, U ω ∂P' = 0) :
    cov[U, fun ω ↦ ∫ y in S, B₁ y ω / dipQuantileDensity y; P'] =
      ∫ y in S, (dipQuantileDensity y)⁻¹ * cov[U, B₁ y; P'] := by
  obtain ⟨hS_Lp, hS_mean, _⟩ := limitIntegral_memLp_and_var hb hS hS_sub
  rw [covariance_eq_sub hU_Lp hS_Lp, hU_mean, hS_mean, mul_zero, sub_zero]; simp only [Pi.mul_apply]
  rw [show (fun ω ↦ U ω * (∫ y in S, B₁ y ω / dipQuantileDensity y)) =
        fun ω ↦ ∫ y in S, U ω * (B₁ y ω / dipQuantileDensity y) from
      funext fun ω ↦ (integral_const_mul _ _).symm,
    integral_integral_swap (f := fun ω y ↦ U ω * (B₁ y ω / dipQuantileDensity y))
      (integrable_dipMul_of_memLp hb hS hS_sub hU_Lp).swap]
  refine setIntegral_congr_fun hS fun y hy ↦ ?_
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨(hS_sub hy).1.le, (hS_sub hy).2.le⟩
  rw [covariance_eq_sub hU_Lp (bridge_memLp_and_integral_sq hb hyIcc).1,
    hU_mean, hb.2.2.1 y hyIcc, mul_zero, sub_zero, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [div_eq_mul_inv]; ring)

private lemma variance_add_ge_half_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {A R : Ω' → ℝ}
    (hA : MemLp A 2 P') (hA0 : ∫ ω, A ω ∂P' = 0) (hR : MemLp R 2 P') (hR0 : ∫ ω, R ω ∂P' = 0) :
    (1 / 2 : ℝ) * Var[A; P'] - Var[R; P'] ≤ Var[fun ω ↦ A ω + R ω; P'] := by
  have hAR : MemLp (fun ω ↦ A ω + R ω) 2 P' := hA.add hR
  have hAR0 : ∫ ω, (A ω + R ω) ∂P' = 0 := by
    rw [integral_add (hA.integrable one_le_two) (hR.integrable one_le_two), hA0, hR0, add_zero]
  rw [variance_of_integral_eq_zero hA.aestronglyMeasurable.aemeasurable hA0,
    variance_of_integral_eq_zero hR.aestronglyMeasurable.aemeasurable hR0,
    variance_of_integral_eq_zero hAR.aestronglyMeasurable.aemeasurable hAR0]
  have hA2 := (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mp hA
  have hR2 := (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mp hR
  have hAR2 := (memLp_two_iff_integrable_sq hAR.aestronglyMeasurable).mp hAR
  have hle := integral_mono hA2 ((hAR2.add hR2).const_mul 2) fun ω ↦ by
    change A ω ^ 2 ≤ 2 * ((A ω + R ω) ^ 2 + R ω ^ 2); nlinarith [sq_nonneg (A ω + 2 * R ω)]
  simp only [Pi.add_apply] at hle; rw [integral_const_mul, integral_add hAR2 hR2] at hle; linarith

private lemma dip_point_stats {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {B₁ : ℝ → Ω' → ℝ}
    (hb : IsStdBridge P' B₁) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    MemLp (fun ω ↦ c * B₁ y ω) 2 P' ∧ (∫ ω, c * B₁ y ω ∂P' = 0) ∧
      Var[fun ω ↦ c * B₁ y ω; P'] = c ^ 2 * (y * (1 - y)) := by
  obtain ⟨hLp, hsq⟩ := bridge_memLp_and_integral_sq hb hy
  refine ⟨hLp.const_mul c, by rw [integral_const_mul, hb.2.2.1 y hy, mul_zero], ?_⟩
  rw [variance_const_mul,
    variance_of_integral_eq_zero (hb.2.1 y hy).aemeasurable (hb.2.2.1 y hy), hsq]

/-- For any centered process `B₁` on `[0, 1]` with Brownian-bridge covariance `min y z - y * z`
and continuous sample paths, the limiting TTT variance at `p_k = cdf dipMeasure k` is bounded
below by `p_k * (1 - p_k)^3 / dipDensity(k)^2`. -/
theorem variance_limitTttIntegrand_dipMeasure_ge {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hcont : ∀ ω, ContinuousOn (fun y ↦ B₁ y ω) (Set.Icc 0 1))
    (hint : ∀ y ∈ Set.Icc (0 : ℝ) 1, Integrable (B₁ y) P')
    (hmean : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ ω, B₁ y ω ∂P' = 0)
    (hcov : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ B₁ y ω * B₁ z ω) P' ∧ cov[B₁ y, B₁ z; P'] = min y z - y * z)
    {k : ℕ} (hk : 1 ≤ k) :
    cdf dipMeasure (k : ℝ) * (1 - cdf dipMeasure (k : ℝ)) ^ 3 / dipDensity (k : ℝ) ^ 2 ≤
      Var[fun ω ↦ limitTttIntegrand dipMeasure dipDensity (fun y ↦ B₁ y ω)
        (cdf dipMeasure (k : ℝ)); P'] := by
  let hb : IsStdBridge P' B₁ := ⟨hcont, hint, hmean, hcov⟩
  let p : ℝ := cdf dipMeasure (k : ℝ); have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp0 := cdf_dipMeasure_pos hk_pos; have hp1 := cdf_dipMeasure_lt_one (k : ℝ)
  let c : ℝ := (1 - p) / dipDensity (k : ℝ); let T₁ : Ω' → ℝ := fun ω ↦ c * B₁ p ω
  let T₂ : Ω' → ℝ := fun ω ↦ ∫ y in Set.Ioo (0 : ℝ) p, B₁ y ω / dipQuantileDensity y
  obtain ⟨hT₁_Lp, hT₁_mean, hT₁_var⟩ := dip_point_stats hb ⟨hp0.le, hp1.le⟩ c
  obtain ⟨hT₂_Lp, _, _⟩ :=
    limitIntegral_memLp_and_var hb measurableSet_Ioo (Set.Ioo_subset_Ioo_right hp1.le)
  rw [show (fun ω ↦ limitTttIntegrand dipMeasure dipDensity (fun y ↦ B₁ y ω) p) =
      fun ω ↦ T₁ ω + T₂ ω from funext fun ω ↦ by
    rw [limitTttIntegrand_def, quantile_cdf_dipMeasure hk_pos]; simp [← dipQuantileDensity_def,
      T₁, T₂, c]; ring, variance_fun_add hT₁_Lp hT₂_Lp]
  have hcross : 0 ≤ cov[T₁, T₂; P'] := by
    rw [cov_mul_setIntegral_eq hb measurableSet_Ioo (Set.Ioo_subset_Ioo_right hp1.le)
      hT₁_Lp hT₁_mean]
    refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_
    rw [show cov[T₁, B₁ y; P'] = c * cov[B₁ p, B₁ y; P'] from covariance_const_mul_left c,
      (hcov p ⟨hp0.le, hp1.le⟩ y ⟨hy.1.le, (hy.2.trans hp1).le⟩).2, min_eq_right hy.2.le]
    exact mul_nonneg (inv_nonneg.mpr (dipQuantileDensity_pos y).le) (mul_nonneg
      (div_nonneg (sub_nonneg.mpr hp1.le) (dipDensity_pos _).le) (by nlinarith [hy.1, hp1]))
  have hT₁_var' : Var[T₁; P'] = p * (1 - p) ^ 3 / dipDensity (k : ℝ) ^ 2 := by
    rw [hT₁_var]; dsimp [c]; ring
  linarith [variance_nonneg T₂ P', hT₁_var']

/-- The limiting TTT variance diverges to `+∞` along `p_k = cdf dipMeasure k`. -/
theorem tendsto_variance_limitTttIntegrand_dipMeasure_atTop {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hcont : ∀ ω, ContinuousOn (fun y ↦ B₁ y ω) (Set.Icc 0 1))
    (hint : ∀ y ∈ Set.Icc (0 : ℝ) 1, Integrable (B₁ y) P')
    (hmean : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ ω, B₁ y ω ∂P' = 0)
    (hcov : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ B₁ y ω * B₁ z ω) P' ∧ cov[B₁ y, B₁ z; P'] = min y z - y * z) :
    Tendsto (fun k : ℕ ↦ Var[fun ω ↦ limitTttIntegrand dipMeasure dipDensity
      (fun y ↦ B₁ y ω) (cdf dipMeasure (k : ℝ)); P']) atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun _ hk ↦
    variance_limitTttIntegrand_dipMeasure_ge hcont hint hmean hcov hk⟩) tendsto_dipRatio_atTop

/-- The limiting excess wealth variance at `p_k = cdf dipMeasure k` is bounded below by
`(1/2) * p_k * (1 - p_k)^3 / dipDensity(k)^2 - 8 / dipNormConst`. -/
theorem variance_limitEwIntegrand_dipMeasure_ge {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hcont : ∀ ω, ContinuousOn (fun y ↦ B₁ y ω) (Set.Icc 0 1))
    (hint : ∀ y ∈ Set.Icc (0 : ℝ) 1, Integrable (B₁ y) P')
    (hmean : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ ω, B₁ y ω ∂P' = 0)
    (hcov : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ B₁ y ω * B₁ z ω) P' ∧ cov[B₁ y, B₁ z; P'] = min y z - y * z)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * (cdf dipMeasure (k : ℝ) * (1 - cdf dipMeasure (k : ℝ)) ^ 3 /
        dipDensity (k : ℝ) ^ 2) - 8 / dipNormConst ≤
      Var[fun ω ↦ limitEwIntegrand dipMeasure dipDensity (fun y ↦ B₁ y ω)
        (cdf dipMeasure (k : ℝ)); P'] := by
  let hb : IsStdBridge P' B₁ := ⟨hcont, hint, hmean, hcov⟩
  let p : ℝ := cdf dipMeasure (k : ℝ); have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp0 := cdf_dipMeasure_pos hk_pos; have hp1 := cdf_dipMeasure_lt_one (k : ℝ)
  let A : Ω' → ℝ := fun ω ↦ -((1 - p) / dipDensity (k : ℝ)) * B₁ p ω
  let T₃ : Ω' → ℝ := fun ω ↦ ∫ y in Set.Ioo p (1 : ℝ), B₁ y ω / dipQuantileDensity y
  obtain ⟨hA_Lp, hA_mean, hA_var⟩ := dip_point_stats hb ⟨hp0.le, hp1.le⟩ _
  obtain ⟨hT₃_Lp, hT₃_mean, hT₃_var⟩ :=
    limitIntegral_memLp_and_var hb measurableSet_Ioo (Set.Ioo_subset_Ioo_left hp0.le)
  have hA_var' : Var[A; P'] = p * (1 - p) ^ 3 / dipDensity (k : ℝ) ^ 2 := by rw [hA_var]; ring
  rw [show (fun ω ↦ limitEwIntegrand dipMeasure dipDensity (fun y ↦ B₁ y ω) p) =
      fun ω ↦ A ω + T₃ ω from funext fun ω ↦ by
    rw [limitEwIntegrand_def, quantile_cdf_dipMeasure hk_pos]; simp [← dipQuantileDensity_def,
      A, T₃]; ring]
  linarith [variance_add_ge_half_sub hA_Lp hA_mean hT₃_Lp hT₃_mean, hA_var', hT₃_var]

/-- The limiting excess wealth variance diverges to `+∞` along `p_k = cdf dipMeasure k`. -/
theorem tendsto_variance_limitEwIntegrand_dipMeasure_atTop {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hcont : ∀ ω, ContinuousOn (fun y ↦ B₁ y ω) (Set.Icc 0 1))
    (hint : ∀ y ∈ Set.Icc (0 : ℝ) 1, Integrable (B₁ y) P')
    (hmean : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ ω, B₁ y ω ∂P' = 0)
    (hcov : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ B₁ y ω * B₁ z ω) P' ∧ cov[B₁ y, B₁ z; P'] = min y z - y * z) :
    Tendsto (fun k : ℕ ↦ Var[fun ω ↦ limitEwIntegrand dipMeasure dipDensity
      (fun y ↦ B₁ y ω) (cdf dipMeasure (k : ℝ)); P']) atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun _ hk ↦
    variance_limitEwIntegrand_dipMeasure_ge hcont hint hmean hcov hk⟩)
    ((tendsto_dipRatio_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add
      tendsto_const_nhds)

/-! ### Part (A): Gaussian Continuous-Path Impossibility -/

private lemma exists_norm_ball_gt {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [Norm β] (f : α → β) {r : ℝ} (hr : r < 1) :
    ∃ M : ℕ, ENNReal.ofReal r < μ {x | ‖f x‖ ≤ (M : ℝ)} := by
  have hu : (⋃ M : ℕ, {x | ‖f x‖ ≤ (M : ℝ)}) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (exists_nat_ge ‖f x‖)
  have ht : Tendsto (fun M : ℕ ↦ μ {x | ‖f x‖ ≤ (M : ℝ)}) atTop (𝓝 1) :=
    (tendsto_measure_iUnion_atTop (s := fun M : ℕ ↦ {x | ‖f x‖ ≤ (M : ℝ)})
      fun _ _ h _ (hx : ‖_‖ ≤ _) ↦ le_trans hx (Nat.cast_le.mpr h)).trans_eq
      (by rw [hu, measure_univ])
  exact (ht.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.mpr hr))).exists

private lemma gaussianReal_zero_Icc_le {v : ℝ≥0} (hv : 0 < (v : ℝ)) {M : ℝ} (hM : 0 ≤ M) :
    gaussianReal 0 v (Set.Icc (-M) M) ≤ ENNReal.ofReal (2 * M / Real.sqrt (2 * Real.pi * v)) := by
  rw [gaussianReal_apply_eq_integral 0 (NNReal.coe_ne_zero.mp hv.ne')]
  have hmono : ∫ x in Set.Icc (-M) M, gaussianPDFReal 0 v x ≤
      ∫ _ in Set.Icc (-M) M, (Real.sqrt (2 * Real.pi * v))⁻¹ :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦ by
      rw [gaussianPDFReal_def]; exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity))
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
  refine ENNReal.ofReal_le_ofReal (hmono.trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring

private lemma not_exists_continuousMap_oneSample {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hgauss : IsGaussianProcess (fun y : I ↦ fun ω ↦ B₁ y ω) P')
    (hb : IsStdBridge P' B₁) {s : ℝ} (hs : s ^ 2 = 1)
    {R : ℕ → Ω' → ℝ} (hR : ∀ k ≥ 1, MemLp (R k) 2 P' ∧ (∫ ω, R k ω ∂P' = 0) ∧
      Var[R k; P'] ≤ 8 / dipNormConst) (L : ℕ → Ω' → ℝ)
    (hL : ∀ k ≥ 1, ∀ ω, L k ω =
      s * ((1 - cdf dipMeasure (k : ℝ)) / dipDensity (k : ℝ)) *
        B₁ (cdf dipMeasure (k : ℝ)) ω + R k ω) :
    ¬ ∃ Z : Ω' → C(I, ℝ), AEMeasurable Z P' ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ᵐ ω ∂P', Z ω ⟨cdf dipMeasure (k : ℝ), cdf_nonneg _ _, cdf_le_one _ _⟩ = L k ω := by
  rintro ⟨Z, _, hZ_eq⟩
  obtain ⟨M, hM⟩ := exists_norm_ball_gt (μ := P') Z (r := 3 / 4) (by norm_num)
  let C : ℝ := 8 / dipNormConst; let K : ℝ := 2 * Real.sqrt C + 1
  have hC : 0 ≤ C := div_nonneg (by norm_num) dipNormConst_pos.le
  have hK_pos : 0 < K := by positivity
  have hK_sq : 4 * C ≤ K ^ 2 := by nlinarith [Real.sqrt_nonneg C, Real.sq_sqrt hC]
  let A : ℕ → Ω' → ℝ := fun k ω ↦
    (s * ((1 - cdf dipMeasure (k : ℝ)) / dipDensity (k : ℝ))) * B₁ (cdf dipMeasure (k : ℝ)) ω
  have hA_prob (k : ℕ) (hk : 1 ≤ k) :
      ENNReal.ofReal (1 / 2) < P' {ω | |A k ω| ≤ (M : ℝ) + K} := by
    have hcheb := meas_ge_le_variance_div_sq (hR k hk).1 hK_pos
    simp only [(hR k hk).2.1, sub_zero] at hcheb
    have hR_le : P' {ω | K ≤ |R k ω|} ≤ ENNReal.ofReal (1 / 4) := hcheb.trans
      (ENNReal.ofReal_le_ofReal (by
        rw [div_le_div_iff₀ (pow_pos hK_pos 2) (by norm_num)]; linarith [(hR k hk).2.2]))
    have hmono' : P' {ω | ‖Z ω‖ ≤ (M : ℝ)} ≤
        P' ({ω | |A k ω| ≤ (M : ℝ) + K} ∪ {ω | K ≤ |R k ω|}) :=
      measure_mono_ae ((hZ_eq k hk).mono fun ω hω hZ_le ↦ by
        by_cases hRb : K ≤ |R k ω|
        · exact Or.inr hRb
        · refine Or.inl ?_
          have hZ_pt : |A k ω + R k ω| ≤ (M : ℝ) := by
            rw [show A k ω + R k ω = L k ω from (hL k hk ω).symm, ← hω]
            exact (ContinuousMap.norm_coe_le_norm (Z ω) _).trans hZ_le
          have htri := abs_add_le (A k ω + R k ω) (-R k ω)
          simp only [add_neg_cancel_right, abs_neg] at htri
          change |A k ω| ≤ (M : ℝ) + K; linarith [not_le.mp hRb])
    by_contra hnot
    exact (lt_of_lt_of_le (lt_of_lt_of_le hM (hmono'.trans (measure_union_le _ _)))
      ((add_le_add (not_lt.mp hnot) hR_le).trans_eq
        (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))).false
  have hA_v : Tendsto (fun k ↦ Var[A k; P']) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun k _ ↦ by
      have hst := (dip_point_stats hb ⟨cdf_nonneg dipMeasure (k : ℝ), cdf_le_one dipMeasure (k : ℝ)⟩
        (s * ((1 - cdf dipMeasure (k : ℝ)) / dipDensity (k : ℝ)))).2.2
      dsimp only; rw [show A k = _ from rfl, hst, mul_pow, hs, one_mul, div_pow]
      exact le_of_eq (by ring)⟩) tendsto_dipRatio_atTop
  have htend_A : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (2 * ((M : ℝ) + K) / Real.sqrt (2 * Real.pi * Var[A k; P'])))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (hA_v.const_mul_atTop (by positivity))))
  obtain ⟨k, ⟨hk1, hk_lt⟩, hk_v⟩ := ((eventually_atTop.mpr ⟨1, fun _ hk ↦ hk⟩).and
    (htend_A.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))))
    |>.and (hA_v.eventually_gt_atTop 0)).exists
  have hA_g : HasGaussianLaw (A k) P' := (hgauss.smul fun _ ↦
    s * ((1 - cdf dipMeasure (k : ℝ)) / dipDensity (k : ℝ))).hasGaussianLaw_eval
      ⟨cdf dipMeasure (k : ℝ), cdf_nonneg _ _, cdf_le_one _ _⟩
  have hmap : P' {ω | |A k ω| ≤ (M : ℝ) + K} =
      gaussianReal 0 Var[A k; P'].toNNReal (Set.Icc (-((M : ℝ) + K)) ((M : ℝ) + K)) := by
    have hg := hA_g.map_eq_gaussianReal
    rw [(dip_point_stats hb ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ _).2.1] at hg
    rw [← hg, Measure.map_apply_of_aemeasurable hA_g.aemeasurable measurableSet_Icc]
    congr 1; ext ω; simp [abs_le]
  have hle_g := gaussianReal_zero_Icc_le (v := Var[A k; P'].toNNReal) (M := (M : ℝ) + K)
    (by simpa [Real.coe_toNNReal _ hk_v.le] using hk_v) (by positivity)
  rw [Real.coe_toNNReal _ hk_v.le] at hle_g
  exact ((hA_prob k hk1).trans_le (hmap ▸ hle_g)).not_gt hk_lt

/-- When `B₁` is a continuous-path Gaussian bridge on `[0, 1]`, no `C([0, 1], ℝ)`-valued random
element `Z` can match `limitTttIntegrand dipMeasure dipDensity B₁ p_k` a.s. for all `k ≥ 1`. -/
theorem not_exists_continuousMap_matching_limitTttIntegrand {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hgauss : IsGaussianProcess (fun y : I ↦ fun ω ↦ B₁ y ω) P')
    (hcont : ∀ ω, ContinuousOn (fun y ↦ B₁ y ω) (Set.Icc 0 1))
    (hint : ∀ y ∈ Set.Icc (0 : ℝ) 1, Integrable (B₁ y) P')
    (hmean : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ ω, B₁ y ω ∂P' = 0)
    (hcov : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ B₁ y ω * B₁ z ω) P' ∧ cov[B₁ y, B₁ z; P'] = min y z - y * z) :
    ¬ ∃ Z : Ω' → C(I, ℝ), AEMeasurable Z P' ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ᵐ ω ∂P', Z ω ⟨cdf dipMeasure (k : ℝ), cdf_nonneg _ _, cdf_le_one _ _⟩ =
        limitTttIntegrand dipMeasure dipDensity (fun y ↦ B₁ y ω) (cdf dipMeasure (k : ℝ)) :=
  not_exists_continuousMap_oneSample hgauss ⟨hcont, hint, hmean, hcov⟩ (one_pow 2)
    (fun _ _ ↦ limitIntegral_memLp_and_var ⟨hcont, hint, hmean, hcov⟩ measurableSet_Ioo
      (Set.Ioo_subset_Ioo_right (cdf_le_one _ _))) _ fun k hk ω ↦ by
      rw [limitTttIntegrand_def, quantile_cdf_dipMeasure (by exact_mod_cast hk)]
      simp only [← dipQuantileDensity_def]; ring

/-- When `B₁` is a continuous-path Gaussian bridge on `[0, 1]`, no `C([0, 1], ℝ)`-valued random
element `Z` can match `limitEwIntegrand dipMeasure dipDensity B₁ p_k` a.s. for all `k ≥ 1`. -/
theorem not_exists_continuousMap_matching_limitEwIntegrand {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B₁ : ℝ → Ω' → ℝ}
    (hgauss : IsGaussianProcess (fun y : I ↦ fun ω ↦ B₁ y ω) P')
    (hcont : ∀ ω, ContinuousOn (fun y ↦ B₁ y ω) (Set.Icc 0 1))
    (hint : ∀ y ∈ Set.Icc (0 : ℝ) 1, Integrable (B₁ y) P')
    (hmean : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ ω, B₁ y ω ∂P' = 0)
    (hcov : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ B₁ y ω * B₁ z ω) P' ∧ cov[B₁ y, B₁ z; P'] = min y z - y * z) :
    ¬ ∃ Z : Ω' → C(I, ℝ), AEMeasurable Z P' ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ᵐ ω ∂P', Z ω ⟨cdf dipMeasure (k : ℝ), cdf_nonneg _ _, cdf_le_one _ _⟩ =
        limitEwIntegrand dipMeasure dipDensity (fun y ↦ B₁ y ω) (cdf dipMeasure (k : ℝ)) :=
  not_exists_continuousMap_oneSample hgauss ⟨hcont, hint, hmean, hcov⟩ (s := -1) (by norm_num)
    (fun _ _ ↦ limitIntegral_memLp_and_var ⟨hcont, hint, hmean, hcov⟩ measurableSet_Ioo
      (Set.Ioo_subset_Ioo_left (cdf_nonneg _ _))) _ fun k hk ω ↦ by
      rw [limitEwIntegrand_def, quantile_cdf_dipMeasure (by exact_mod_cast hk)]
      simp only [← dipQuantileDensity_def]; ring

/-! ### Part (B): Direct Finite-Sample Non-Convergence (`¬ TendstoInDistribution`) -/

/-- Infinite i.i.d. product law `dipMeasure^ℕ` on `ℕ → ℝ`. -/
noncomputable def dipSeqLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ dipMeasure

theorem dipSeqLaw_def : dipSeqLaw = Measure.infinitePi fun _ : ℕ ↦ dipMeasure := by rfl

local instance instIsProbabilityMeasureDipSeqLaw : IsProbabilityMeasure dipSeqLaw := by
  rw [dipSeqLaw_def]; infer_instance

private lemma dipSeqLaw_mp (i : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) dipSeqLaw dipMeasure := by
  rw [dipSeqLaw_def]; exact measurePreserving_eval_infinitePi _ i

/-- Continuous TTT transform `T_{dipMeasure} ∈ C([0, 1], ℝ)`. -/
noncomputable def dipTttMap : C(I, ℝ) :=
  tttContinuousMap dipMeasure_Iio_zero integrable_id_dipMeasure
    strictMonoOn_cdf_dipMeasure_preimage fun _ hx ↦ cdf_dipMeasure_pos hx

@[simp] theorem dipTttMap_apply (p : I) : dipTttMap p = tttTransform dipMeasure p := by
  simp [dipTttMap]

/-- Continuous scaled TTT transform `S_{dipMeasure} ∈ C([0, 1], ℝ)`. -/
noncomputable def dipScaledTttMap : C(I, ℝ) :=
  scaledTttContinuousMap dipMeasure_Iio_zero integrable_id_dipMeasure
    strictMonoOn_cdf_dipMeasure_preimage (fun _ hx ↦ cdf_dipMeasure_pos hx)
    integral_id_dipMeasure_pos

@[simp] theorem dipScaledTttMap_apply (p : I) :
    dipScaledTttMap p = scaledTttTransform dipMeasure p := by simp [dipScaledTttMap]

private lemma not_tendstoInDistribution_of_unbounded_eval {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Xn : ∀ n, Ω n → C(I, ℝ)} {Z : Ω' → C(I, ℝ)}
    (hunb : ∀ M : ℕ, ∃ (p : I) (N₀ : ℕ), ∀ n ≥ N₀,
      ENNReal.ofReal (1 / 1024) ≤ μ n {ω | (M : ℝ) + 1 ≤ |Xn n ω p|}) :
    ¬ TendstoInDistribution Xn atTop Z μ μ' := by
  intro hT; let ν : Measure C(I, ℝ) := μ'.map Z
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable_limit).mpr inferInstance
  obtain ⟨M, hM⟩ :=
    exists_norm_ball_gt (μ := ν) (fun γ : C(I, ℝ) ↦ γ) (r := 1023 / 1024) (by norm_num)
  obtain ⟨p, N₀, hp⟩ := hunb M; let K : Set C(I, ℝ) := {γ : C(I, ℝ) | (M : ℝ) + 1 ≤ |γ p|}
  have hK_closed : IsClosed K := isClosed_le continuous_const (continuous_eval_const p).abs
  have hsub : K ⊆ {γ : C(I, ℝ) | ‖γ‖ ≤ (M : ℝ)}ᶜ := fun γ (hγ : (M : ℝ) + 1 ≤ |γ p|)
      (hle : ‖γ‖ ≤ (M : ℝ)) ↦ by
    have h1 := ContinuousMap.norm_coe_le_norm γ p
    rw [Real.norm_eq_abs] at h1
    linarith
  have hK_lt : ν K < ENNReal.ofReal (1 / 1024) := (measure_mono hsub).trans_lt (by
    rw [measure_compl (isClosed_le continuous_norm continuous_const).measurableSet
      (measure_ne_top ν _), measure_univ,
      ENNReal.sub_lt_iff_lt_right (measure_ne_top ν _)
        ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)]
    have hlt := ENNReal.add_lt_add_left (a := ENNReal.ofReal (1 / 1024)) ENNReal.ofReal_ne_top hM
    rwa [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 1024 + 1023 / 1024 : ℝ) = 1 by norm_num, ENNReal.ofReal_one] at hlt)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hT.tendsto hK_closed
  have hfreq : ∃ᶠ n in atTop, ENNReal.ofReal (1 / 1024) ≤ (μ n).map (Xn n) K := by
    refine (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩).frequently
    rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n) hK_closed.measurableSet]
    exact hp n hn
  exact ((Filter.le_limsup_of_frequently_le hfreq).trans hlim).not_gt hK_lt

private lemma totalTimeOnTest_eq_sum_min {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n) (x : Fin n → ℝ) :
    totalTimeOnTest m x =
      ∑ j : Fin n, min (x j) (TauCeti.orderStatistic ⟨m - 1, by omega⟩ x) := by
  rw [totalTimeOnTest_of_mem hm₁ hm₂]; let q := TauCeti.orderStatistic ⟨m - 1, by omega⟩ x
  have hmono : Monotone (fun i : Fin n ↦ TauCeti.orderStatistic i x) := fun _ _ h ↦ by
    simp_rw [TauCeti.orderStatistic_def]; exact Tuple.monotone_sort x h
  let e : Fin m ↪ Fin n := ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hs : (Finset.univ.filter fun i : Fin n ↦ i.1 < m) = Finset.univ.map e := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [show ∑ j : Fin n, min (x j) q = ∑ i : Fin n, min (TauCeti.orderStatistic i x) q from by
    simp_rw [TauCeti.orderStatistic_def]; exact (Equiv.sum_comp (Tuple.sort x) _).symm,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (·.1 < m)]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < m)
  simp only [hs, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hpart
  congr 1
  · rw [Finset.sum_congr rfl fun i hi ↦ min_eq_left (hmono (Fin.mk_le_mk.mpr (by
      have := (Finset.mem_filter.mp hi).2; omega))), hs, Finset.sum_map]; rfl
  · rw [Finset.sum_congr rfl fun i hi ↦ min_eq_right (hmono (Fin.mk_le_mk.mpr (by
      have := (Finset.mem_filter.mp hi).2; omega))), Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < m).card = n - m by omega]

private lemma empTttReal_convex_bound {n : ℕ} (x : Fin n → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hm2 : 2 ≤ Nat.floor ((n : ℝ) * p)) :
    let m := Nat.floor ((n : ℝ) * p)
    m + 1 ≤ n ∧
      (∀ B, empTttGrid x m ≤ B → empTttGrid x (m + 1) ≤ B → empTttReal x p ≤ B) ∧
      (∀ L, L ≤ empTttGrid x m → L ≤ empTttGrid x (m + 1) → L ≤ empTttReal x p) := by
  let m := Nat.floor ((n : ℝ) * p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    simp [m, le_antisymm (not_lt.mp hle) (Nat.cast_nonneg n)] at h2; norm_num at h2
  have hm_lt : m < n := by
    exact_mod_cast ((Nat.floor_le (by positivity)).trans_lt (mul_lt_of_lt_one_right hn_pos hp1))
  let t : ℝ := (n : ℝ) * p - (m : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [Nat.lt_floor_add_one ((n : ℝ) * p)]
  refine ⟨by omega, fun B h1 h2 ↦ ?_, fun L h1 h2 ↦ ?_⟩ <;>
    · rw [empTttReal_def]; simp [show n ≠ 0 by omega, not_le.mpr hp0, not_le.mpr hp1]; nlinarith

private lemma empTttReal_le_of_lt_card {n : ℕ} (x : Fin n → ℝ) {p k : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hm2 : 2 ≤ Nat.floor ((n : ℝ) * p))
    (hcard : Nat.floor ((n : ℝ) * p) < (Finset.univ.filter fun i : Fin n ↦ x i ≤ k).card) :
    empTttReal x p ≤ (∑ i : Fin n, min (x i) k) / (n : ℝ) := by
  let m := Nat.floor ((n : ℝ) * p)
  obtain ⟨hm1_le, hU, _⟩ := empTttReal_convex_bound x hp0 hp1 hm2
  have hq2 : TauCeti.orderStatistic ⟨m, by omega⟩ x ≤ k :=
    (TauCeti.orderStatistic_le_iff ⟨m, by omega⟩ x k).mpr hcard
  have hq1 : TauCeti.orderStatistic ⟨m - 1, by omega⟩ x ≤ k := by
    simp_rw [TauCeti.orderStatistic_def] at hq2 ⊢
    exact (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega))).trans hq2
  have hstep (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
      (hqj : TauCeti.orderStatistic ⟨j - 1, by omega⟩ x ≤ k) :
      empTttGrid x j ≤ (∑ i : Fin n, min (x i) k) / (n : ℝ) := by
    rw [empTttGrid_of_le hj1 hjn, totalTimeOnTest_eq_sum_min hj1 hjn]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦ min_le_min_left _ hqj)
      (Nat.cast_nonneg n)
  exact hU _ (hstep m (by omega) (by omega) hq1) (hstep (m + 1) (by omega) hm1_le hq2)

private lemma empTttReal_ge_of_card_le {n : ℕ} (x : Fin n → ℝ) {p k u : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hm2 : 2 ≤ Nat.floor ((n : ℝ) * p))
    (hcard : (Finset.univ.filter fun i : Fin n ↦ x i ≤ k + u).card ≤
      Nat.floor ((n : ℝ) * p) - 1) :
    ((∑ i : Fin n, min (x i) k) / (n : ℝ)) + (1 - p) * u ≤ empTttReal x p := by
  let m := Nat.floor ((n : ℝ) * p)
  obtain ⟨hm1_le, _, hL⟩ := empTttReal_convex_bound x hp0 hp1 hm2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : k + u ≤ TauCeti.orderStatistic ⟨m - 1, by omega⟩ x := by
    by_contra hlt
    have hlt_m : (Finset.univ.filter fun i : Fin n ↦ x i ≤ k + u).card < m :=
      Nat.lt_of_le_pred (by omega) hcard
    have hge := (TauCeti.orderStatistic_le_iff ⟨m - 1, by omega⟩ x (k + u)).mp (not_le.mp hlt).le
    dsimp only [m] at hlt_m hge; omega
  have hq2 : k + u ≤ TauCeti.orderStatistic ⟨m, by omega⟩ x := by
    simp_rw [TauCeti.orderStatistic_def] at hq1 ⊢
    exact hq1.trans (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega)))
  have hgt_card : (n : ℝ) * (1 - p) ≤
      ((Finset.univ.filter fun j : Fin n ↦ k + u < x j).card : ℝ) := by
    have hcnt_le : ((Finset.univ.filter fun j : Fin n ↦ x j ≤ k + u).card : ℝ) ≤ (n : ℝ) * p :=
      (Nat.cast_le.mpr (hcard.trans (Nat.sub_le m 1))).trans (Nat.floor_le (by positivity))
    have hpart_nat : (Finset.univ.filter fun j : Fin n ↦ x j ≤ k + u).card +
        (Finset.univ.filter fun j : Fin n ↦ k + u < x j).card = n := by
      simpa [not_le, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun j : Fin n ↦ x j ≤ k + u)
    have hpart : ((Finset.univ.filter fun j : Fin n ↦ x j ≤ k + u).card : ℝ) +
        ((Finset.univ.filter fun j : Fin n ↦ k + u < x j).card : ℝ) = n := by
      exact_mod_cast hpart_nat
    linarith
  have hgrid (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
      (hq : k + u ≤ TauCeti.orderStatistic ⟨j - 1, by omega⟩ x) :
      ((∑ i : Fin n, min (x i) k) / (n : ℝ)) + (1 - p) * u ≤ empTttGrid x j := by
    rw [empTttGrid_of_le hj1 hjn, totalTimeOnTest_eq_sum_min hj1 hjn, le_div_iff₀ hn_pos,
      add_mul, div_mul_cancel₀ _ hn_pos.ne']
    have hsum : (∑ i : Fin n, min (x i) k) +
        ((Finset.univ.filter fun i : Fin n ↦ k + u < x i).card : ℝ) * u ≤
        ∑ i : Fin n, min (x i) (TauCeti.orderStatistic ⟨j - 1, by omega⟩ x) := by
      rw [show ((Finset.univ.filter fun i : Fin n ↦ k + u < x i).card : ℝ) * u =
          ∑ i : Fin n, if k + u < x i then u else 0 by simp [Finset.sum_ite, nsmul_eq_mul],
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hgt
      · exact le_min (by linarith [min_le_right (x i) k]) (by linarith [min_le_right (x i) k, hq])
      · exact le_min (by linarith [min_le_left (x i) k]) (by linarith [min_le_right (x i) k, hq])
    nlinarith [hgt_card]
  exact hL _ (hgrid m (by omega) (by omega) hq1) (hgrid (m + 1) (by omega) hm1_le hq2)

private lemma gaussianReal_zero_Ioo_ge {v : ℝ≥0} (hv : 0 < (v : ℝ)) {a b : ℝ}
    (ha_le : -Real.sqrt v ≤ a) (hb_le : b ≤ Real.sqrt v) (hba : b - a = Real.sqrt v / 2) :
    ENNReal.ofReal (1 / 16) < gaussianReal 0 v (Set.Ioo a b) := by
  rw [gaussianReal_apply_eq_integral 0 (NNReal.coe_ne_zero.mp hv.ne')]
  have hpi : Real.sqrt (2 * Real.pi * v) ≤ 3 * Real.sqrt v := by
    rw [show 3 * Real.sqrt v = Real.sqrt (9 * v) from by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four, hv])
  have hcon := setIntegral_mono_on
    (integrableOn_const (C := (3 * Real.sqrt v)⁻¹ * (1 / 2)) (hs := measure_Ioo_lt_top.ne))
    (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Ioo fun x hx ↦ by
    have hx2 : x ^ 2 ≤ (v : ℝ) :=
      (sq_le_sq' (ha_le.trans hx.1.le) (hx.2.le.trans hb_le)).trans_eq (Real.sq_sqrt hv.le)
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-x ^ 2 / (2 * v)) :=
      (by norm_num : (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1).trans_le ((Real.add_one_le_exp _).trans
        (Real.exp_le_exp.mpr (by
          rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith)))
    rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero]
    exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hpi) hexp (by norm_num)
      (inv_nonneg.mpr (by positivity))
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.sqrt_nonneg v]),
    hba] at hcon
  have hint : (1 / 12 : ℝ) ≤ ∫ x in Set.Ioo a b, gaussianPDFReal 0 v x :=
    (by field_simp [(Real.sqrt_pos.mpr hv).ne']; norm_num :
      (1 / 12 : ℝ) = (Real.sqrt v / 2) * ((3 * Real.sqrt v)⁻¹ * (1 / 2))).trans_le hcon
  exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)).trans_le
    (ENNReal.ofReal_le_ofReal hint)

private lemma dipSeqLaw_sampleMean_dev_le {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_Lp : MemLp g 2 dipMeasure) {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∫ x, g x ^ 2 ∂dipMeasure ≤ C₂) {n : ℕ} (hn : 1 ≤ n) :
    dipSeqLaw {ω : ℕ → ℝ | 16 * Real.sqrt C₂ ≤
        |Real.sqrt (n : ℝ) * ((∑ i : Fin n, g (ω i)) / (n : ℝ) - ∫ x, g x ∂dipMeasure)|} ≤
      ENNReal.ofReal (1 / 256) := by
  let μg : ℝ := ∫ x, g x ∂dipMeasure; let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ g (ω i)
  have hY_Lp (i) : MemLp (Y i) 2 dipSeqLaw := hg_Lp.comp_measurePreserving (dipSeqLaw_mp i)
  have hY_mean (i) : ∫ ω, Y i ω ∂dipSeqLaw = μg :=
    (dipSeqLaw_mp i).hasLaw.integral_comp hg_Lp.aestronglyMeasurable
  have hY_var (i) : Var[Y i; dipSeqLaw] ≤ C₂ := by
    dsimp only [Y]; rw [(dipSeqLaw_mp i).variance_fun_comp hg_Lp.aestronglyMeasurable.aemeasurable]
    exact (variance_le_expectation_sq hg_Lp.aestronglyMeasurable).trans hC₂
  have h_indep : iIndepFun Y dipSeqLaw := by
    rw [dipSeqLaw_def]; exact iIndepFun_infinitePi fun _ ↦ hg_meas
  let Sn : (ℕ → ℝ) → ℝ := fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Y i ω
  have hSn_Lp : MemLp Sn 2 dipSeqLaw := by
    rw [show Sn = (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, Y i from funext fun ω ↦ by
      simp [Sn, Finset.sum_apply]]
    exact (memLp_finsetSum' (Finset.range n) fun i _ ↦ hY_Lp i).const_smul _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hSn_mean : ∫ ω, Sn ω ∂dipSeqLaw = Real.sqrt (n : ℝ) * μg := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hY_Lp i).integrable one_le_two]
    simp_rw [hY_mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]
  have hSn_var : Var[Sn; dipSeqLaw] ≤ C₂ := by
    rw [show Sn = fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i) ω from
        funext fun ω ↦ by simp [Sn, Finset.sum_apply],
      variance_const_mul, inv_pow, Real.sq_sqrt hn_pos.le,
      IndepFun.variance_sum (fun i _ ↦ hY_Lp i) (fun _ _ _ _ hij ↦ h_indep.indepFun hij)]
    have hsum_le : ∑ i ∈ Finset.range n, Var[Y i; dipSeqLaw] ≤ (n : ℝ) * C₂ :=
      (Finset.sum_le_sum fun i _ ↦ hY_var i).trans_eq (by simp [nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  have hcheb := meas_ge_le_variance_div_sq hSn_Lp (by positivity : 0 < 16 * Real.sqrt C₂)
  simp_rw [hSn_mean, show ∀ ω, Sn ω - Real.sqrt (n : ℝ) * μg = Real.sqrt (n : ℝ) *
      ((∑ i : Fin n, g (ω i)) / n - μg) from fun ω ↦ by
    dsimp [Sn, Y]; rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ g (ω i)) n]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring]
    at hcheb
  exact hcheb.trans (ENNReal.ofReal_le_ofReal (by
    rw [mul_pow, Real.sq_sqrt hC₂_pos.le, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hSn_var]))

private lemma dipSeqLaw_clt_Ioo_ge (k : ℕ) (hk : 1 ≤ k) {a b : ℝ}
    (ha_le : -Real.sqrt (cdf dipMeasure k * (1 - cdf dipMeasure k)) ≤ a)
    (hb_le : b ≤ Real.sqrt (cdf dipMeasure k * (1 - cdf dipMeasure k)))
    (hba : b - a = Real.sqrt (cdf dipMeasure k * (1 - cdf dipMeasure k)) / 2) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / 16) ≤ dipSeqLaw
      {ω : ℕ → ℝ | (Real.sqrt (n : ℝ))⁻¹ *
        ((∑ i : Fin n, if ω i ≤ (k : ℝ) then (1 : ℝ) else 0) -
          (n : ℝ) * cdf dipMeasure (k : ℝ)) ∈ Set.Ioo a b} := by
  let p : ℝ := cdf dipMeasure (k : ℝ); have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp0 := cdf_dipMeasure_pos hk_pos; have hp1 := cdf_dipMeasure_lt_one (k : ℝ)
  let ind : ℝ → ℝ := (Set.Iic (k : ℝ)).indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Iic
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ind (ω i)
  have hZ_meas (i) : Measurable (Z i) := hind_meas.comp (measurable_pi_apply i)
  have hZ_Lp : MemLp (Z 0) 2 dipSeqLaw := MemLp.of_bound (hZ_meas 0).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by dsimp [Z, ind]; simp [Set.indicator]; split_ifs <;> norm_num)
  have hZ_indep : iIndepFun Z dipSeqLaw := by
    rw [dipSeqLaw_def]; exact iIndepFun_infinitePi (X := fun _ ↦ _) fun _ ↦ hind_meas
  have hZ_ident (i) : IdentDistrib (Z i) (Z 0) dipSeqLaw dipSeqLaw :=
    ⟨(hZ_meas i).aemeasurable, (hZ_meas 0).aemeasurable, by
      change dipSeqLaw.map (ind ∘ fun ω ↦ ω i) = dipSeqLaw.map (ind ∘ fun ω ↦ ω 0)
      rw [← Measure.map_map hind_meas (dipSeqLaw_mp i).measurable, (dipSeqLaw_mp i).map_eq,
        ← Measure.map_map hind_meas (dipSeqLaw_mp 0).measurable, (dipSeqLaw_mp 0).map_eq]⟩
  have hZ_mean : ∫ ω, Z 0 ω ∂dipSeqLaw = p := by
    rw [show Z 0 = ind ∘ (fun ω ↦ ω 0) from rfl,
      (dipSeqLaw_mp 0).hasLaw.integral_comp hind_meas.aestronglyMeasurable,
      integral_indicator_one measurableSet_Iic]
    dsimp only [p]; rw [cdf_eq_real]
  have hZ_var : Var[Z 0; dipSeqLaw] = p * (1 - p) := by
    rw [variance_eq_sub hZ_Lp, hZ_mean,
      show Z 0 ^ 2 = Z 0 from funext fun ω ↦ by
        dsimp [Z, ind]; by_cases h : ω 0 ≤ (k : ℝ) <;> simp [h], hZ_mean]; ring
  let v : ℝ≥0 := ⟨p * (1 - p), mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)⟩
  have hv_pos : 0 < (v : ℝ) := mul_pos hp0 (sub_pos.mpr hp1)
  have hY : HasLaw id (gaussianReal 0 Var[Z 0; dipSeqLaw].toNNReal) (gaussianReal 0 v) := by
    rw [hZ_var, show (p * (1 - p)).toNNReal = v from by ext; exact Real.coe_toNNReal _ hv_pos.le]
    exact HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hZ_Lp hZ_indep hZ_ident
  have hlt_liminf : ENNReal.ofReal (1 / 16) < atTop.liminf fun n : ℕ ↦
      (dipSeqLaw.map fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
        (∑ i ∈ Finset.range n, Z i ω - (n : ℝ) * ∫ ω', Z 0 ω' ∂dipSeqLaw)) (Set.Ioo a b) :=
    (gaussianReal_zero_Ioo_ge hv_pos ha_le hb_le hba).trans_le (by
      simpa [Measure.map_id] using ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        hclt.tendsto (isOpen_Ioo : IsOpen (Set.Ioo a b)))
  refine (Filter.eventually_lt_of_lt_liminf hlt_liminf).mono fun n hn ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) isOpen_Ioo.measurableSet] at hn
  refine hn.le.trans_eq (congrArg dipSeqLaw (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]; rw [hZ_mean]
  simp only [Z, ind, Set.indicator_apply, Pi.one_apply, Set.mem_Iic,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if ω i ≤ (k : ℝ) then (1 : ℝ) else 0) n]; rfl

private lemma measure_diff_ge {α : Type*} [MeasurableSpace α] (μ : Measure α) (A B : Set α)
    (hA : ENNReal.ofReal (1 / 16) ≤ μ A) (hB : μ B ≤ ENNReal.ofReal (1 / 32)) :
    ENNReal.ofReal (1 / 32) ≤ μ (A \ B) := by
  have hsum : ENNReal.ofReal (1 / 32) + ENNReal.ofReal (1 / 32) = ENNReal.ofReal (1 / 16) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hle : ENNReal.ofReal (1 / 32) + ENNReal.ofReal (1 / 32) ≤
      μ (A \ B) + ENNReal.ofReal (1 / 32) := by
    rw [hsum]
    have hsub : A ⊆ (A \ B) ∪ B := fun x hx ↦
      (em (x ∈ B)).elim (fun hxB ↦ Or.inr hxB) fun hxB ↦ Or.inl ⟨hx, hxB⟩
    exact (hA.trans (measure_mono hsub)).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl hB))
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hle

private lemma dipSeqLaw_two_events (k : ℕ) (hk : 1 ≤ k) :
    let p := cdf dipMeasure (k : ℝ); let C₂ := (∫ x : ℝ, x ^ 2 ∂dipMeasure) + 1
    let Bk := (1 - p) * Real.sqrt (p * (1 - p)) / (512 * dipDensity (k : ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (1 / 32) ≤ dipSeqLaw {ω : ℕ → ℝ |
        Real.sqrt (n : ℝ) * (empTttReal (fun i : Fin n ↦ ω i) p - tttTransform dipMeasure p) ≤
          16 * Real.sqrt C₂ ∧
        |Real.sqrt (n : ℝ) * ((∑ i : Fin n, ω i) / (n : ℝ) - ∫ x, x ∂dipMeasure)| ≤
          16 * Real.sqrt C₂} ∧
      ENNReal.ofReal (1 / 32) ≤ dipSeqLaw {ω : ℕ → ℝ |
        Bk - 16 * Real.sqrt C₂ ≤
          Real.sqrt (n : ℝ) * (empTttReal (fun i : Fin n ↦ ω i) p - tttTransform dipMeasure p) ∧
        |Real.sqrt (n : ℝ) * ((∑ i : Fin n, ω i) / (n : ℝ) - ∫ x, x ∂dipMeasure)| ≤
          16 * Real.sqrt C₂} := by
  let p := cdf dipMeasure (k : ℝ); let C₂ := (∫ x : ℝ, x ^ 2 ∂dipMeasure) + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp0 := cdf_dipMeasure_pos hk_pos; have hp1 := cdf_dipMeasure_lt_one (k : ℝ)
  have hC₂_pos : 0 < C₂ := by
    linarith [integral_nonneg (μ := dipMeasure) (f := fun x : ℝ ↦ x ^ 2) fun _ ↦ sq_nonneg _]
  let v : ℝ := p * (1 - p); have hv_pos : 0 < v := mul_pos hp0 (sub_pos.mpr hp1)
  have hclt_hi := dipSeqLaw_clt_Ioo_ge k hk (a := Real.sqrt v / 2) (b := Real.sqrt v)
    (by linarith [Real.sqrt_nonneg v]) le_rfl (by ring)
  have hclt_lo := dipSeqLaw_clt_Ioo_ge k hk (a := -Real.sqrt v) (b := -Real.sqrt v / 2)
    le_rfl (by linarith [Real.sqrt_nonneg v]) (by ring)
  let u_fn : ℕ → ℝ := fun n ↦ Real.sqrt v / (512 * dipDensity (k : ℝ) * Real.sqrt (n : ℝ))
  have hu_tend : Tendsto u_fn atTop (𝓝[>] 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (Real.sqrt v / (512 * dipDensity (k : ℝ))) *
        (1 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
        (Real.sqrt v / (512 * dipDensity (k : ℝ)))
    refine tendsto_nhdsWithin_iff.mpr
      ⟨ht.congr fun n ↦ by dsimp [u_fn]; ring,
        eventually_atTop.mpr ⟨1, fun n hn ↦ div_pos (Real.sqrt_pos.mpr hv_pos)
          (mul_pos (mul_pos (by norm_num) (dipDensity_pos _))
            (Real.sqrt_pos.mpr (by exact_mod_cast hn)))⟩⟩
  obtain ⟨N₀, hN₀⟩ := ((hclt_hi.and hclt_lo).and
    (hu_tend.eventually (eventually_dipMeasure_Ioc_le k)) |>.and
    (eventually_atTop.mpr ⟨Nat.ceil (64 / v) + Nat.ceil (2 / p) + 1, fun _ h ↦ h⟩)
    ).exists_forall_of_atTop
  refine ⟨N₀, fun n hn ↦ ?_⟩; obtain ⟨⟨⟨hhi, hlo⟩, hioc⟩, hn_big⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hm2 : 2 ≤ Nat.floor ((n : ℝ) * p) := Nat.le_floor <|
    (by rw [div_mul_cancel₀ _ hp0.ne'] : (2 : ℝ) = (2 / p) * p).trans_le (mul_le_mul_of_nonneg_right
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / p) ≤ n))) hp0.le)
  have hnv : 8 ≤ Real.sqrt ((n : ℝ) * v) := Real.le_sqrt_of_sq_le <|
    (by rw [div_mul_cancel₀ _ hv_pos.ne']; norm_num : (8 : ℝ) ^ 2 = (64 / v) * v).trans_le
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : Nat.ceil (64 / v) ≤ n))) hv_pos.le)
  have hg_min_Lp : MemLp (fun x : ℝ ↦ min x (k : ℝ)) 2 dipMeasure :=
    memLp_id_two_dipMeasure.mono' (continuous_id.min continuous_const).aestronglyMeasurable
      (ae_nonneg_dipMeasure.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (le_min hx (Nat.cast_nonneg k))]; exact min_le_left x _)
  have hg_min_C₂ : ∫ x : ℝ, min x (k : ℝ) ^ 2 ∂dipMeasure ≤ C₂ := by
    have hle := integral_mono_ae ((memLp_two_iff_integrable_sq hg_min_Lp.aestronglyMeasurable).mp
      hg_min_Lp) (integrable_pow_dipMeasure 2) (ae_nonneg_dipMeasure.mono fun x hx ↦
        sq_le_sq' (by linarith [le_min hx (Nat.cast_nonneg k)]) (min_le_left x _))
    dsimp [C₂]; linarith
  have hbad_id := dipSeqLaw_sampleMean_dev_le measurable_id memLp_id_two_dipMeasure hC₂_pos
    (by dsimp [C₂]; linarith) hn1
  have hbad_min := dipSeqLaw_sampleMean_dev_le (continuous_id.min continuous_const).measurable
    hg_min_Lp hC₂_pos hg_min_C₂ hn1
  have hT_eq : tttTransform dipMeasure p = ∫ x : ℝ, min x (k : ℝ) ∂dipMeasure := by
    rw [tttTransform_eq_integral_min dipMeasure_Iio_zero ⟨hp0, hp1⟩, quantile_cdf_dipMeasure hk_pos]
  let B_id : Set (ℕ → ℝ) := {ω | 16 * Real.sqrt C₂ ≤
    |Real.sqrt (n : ℝ) * ((∑ i : Fin n, ω i) / (n : ℝ) - ∫ x, x ∂dipMeasure)|}
  let B_min : Set (ℕ → ℝ) := {ω | 16 * Real.sqrt C₂ ≤
    |Real.sqrt (n : ℝ) * ((∑ i : Fin n, min (ω i) (k : ℝ)) / (n : ℝ) - tttTransform dipMeasure p)|}
  have hB_min_le : dipSeqLaw B_min ≤ ENNReal.ofReal (1 / 256) := by
    simpa only [B_min, hT_eq, id_eq] using hbad_min
  constructor
  · have hbad12 : dipSeqLaw (B_id ∪ B_min) ≤ ENNReal.ofReal (1 / 32) :=
      (measure_union_le _ _).trans ((add_le_add hbad_id hB_min_le).trans (by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)))
    refine (measure_diff_ge dipSeqLaw _ (B_id ∪ B_min) hhi hbad12).trans
      (measure_mono fun ω hω ↦ ?_)
    have hnot_min : ω ∉ B_min := fun h ↦ hω.2 (Or.inr h)
    refine ⟨?_, (not_le.mp (fun h ↦ hω.2 (Or.inl h))).le⟩
    have hcnt : Nat.floor ((n : ℝ) * p) <
        (Finset.univ.filter fun i : Fin n ↦ ω i ≤ (k : ℝ)).card := by
      have hgt := (lt_inv_mul_iff₀ hsqrt_n).mp hω.1.1
      have hsum_eq : (∑ i : Fin n, if ω i ≤ (k : ℝ) then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i : Fin n ↦ ω i ≤ (k : ℝ)).card : ℝ) := by
        simp [Finset.sum_boole]
      have hs_pos : 0 < Real.sqrt (n : ℝ) * (Real.sqrt v / 2) := by positivity
      exact (Nat.cast_lt (α := ℝ)).mp (by linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * p)])
    have hemp := empTttReal_le_of_lt_card (fun i : Fin n ↦ ω i) hp0 hp1 hm2 hcnt
    change ¬ (16 * Real.sqrt C₂ ≤ _) at hnot_min
    have hmin_lt : Real.sqrt (n : ℝ) * ((∑ i : Fin n, min (ω i) (k : ℝ)) / (n : ℝ) -
        tttTransform dipMeasure p) ≤ 16 * Real.sqrt C₂ :=
      (not_le.mp hnot_min).le.trans' (le_abs_self _)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hemp _) hsqrt_n.le).trans hmin_lt
  · let u := u_fn n; have hu_pos : 0 < u := div_pos (Real.sqrt_pos.mpr hv_pos)
      (mul_pos (mul_pos (by norm_num) (dipDensity_pos _)) hsqrt_n)
    let g_ioc : ℝ → ℝ := (Set.Ioc (k : ℝ) ((k : ℝ) + u)).indicator 1
    have hg_int (i : Fin n) : Integrable (fun ω : ℕ → ℝ ↦ g_ioc (ω i)) dipSeqLaw :=
      Integrable.of_bound ((measurable_const.indicator measurableSet_Ioc).comp
        (measurable_pi_apply (i : ℕ))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by simp only [g_ioc, Set.indicator_apply]; split_ifs <;> norm_num)
    let f_ioc : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ i : Fin n, g_ioc (ω i)
    have hf_exp : ∫ ω, f_ioc ω ∂dipSeqLaw ≤ Real.sqrt ((n : ℝ) * v) / 256 := by
      have hterm (i : Fin n) :
          ∫ ω, g_ioc (ω i) ∂dipSeqLaw = dipMeasure.real (Set.Ioc (k : ℝ) ((k : ℝ) + u)) := by
        have hg_sm : AEStronglyMeasurable g_ioc dipMeasure :=
          (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
        change ∫ ω : ℕ → ℝ, (g_ioc ∘ fun ω ↦ ω ↑i) ω ∂dipSeqLaw = _
        rw [(dipSeqLaw_mp i).hasLaw.integral_comp hg_sm]
        dsimp only [g_ioc]; rw [integral_indicator_one measurableSet_Ioc]
      rw [integral_finsetSum _ fun i _ ↦ hg_int i]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left hioc hn_pos.le).trans_eq ?_
      rw [Real.sqrt_mul hn_pos.le]; dsimp [u, u_fn]
      field_simp [(dipDensity_pos _).ne', hsqrt_n.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    let B_ioc : Set (ℕ → ℝ) := {ω | Real.sqrt ((n : ℝ) * v) / 4 ≤ f_ioc ω}
    have hB_ioc_le : dipSeqLaw B_ioc ≤ ENNReal.ofReal (1 / 64) := by
      have hmark := mul_meas_ge_le_integral_of_nonneg (μ := dipSeqLaw) (f := f_ioc)
        (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (integrable_finsetSum Finset.univ fun i _ ↦ hg_int i) (Real.sqrt ((n : ℝ) * v) / 4)
      have hsv_pos : 0 < Real.sqrt ((n : ℝ) * v) := by positivity
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (by nlinarith [hmark.trans hf_exp])
    have hbad123 : dipSeqLaw (B_id ∪ B_min ∪ B_ioc) ≤ ENNReal.ofReal (1 / 32) :=
      (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
        (add_le_add hbad_id hB_min_le)) hB_ioc_le).trans (by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)))
    refine (measure_diff_ge dipSeqLaw _ (B_id ∪ B_min ∪ B_ioc) hlo hbad123).trans
      (measure_mono fun ω hω ↦ ?_)
    have hnot_min : ω ∉ B_min := fun h ↦ hω.2 (Or.inl (Or.inr h))
    refine ⟨?_, (not_le.mp (fun h ↦ hω.2 (Or.inl (Or.inl h)))).le⟩
    have hsum1 : (∑ i : Fin n, if ω i ≤ (k : ℝ) then (1 : ℝ) else 0) <
        (n : ℝ) * p - Real.sqrt ((n : ℝ) * v) / 2 := by
      have hlt := (inv_mul_lt_iff₀ hsqrt_n).mp hω.1.2; rw [Real.sqrt_mul hn_pos.le]; linarith
    have hsum2 : f_ioc ω < Real.sqrt ((n : ℝ) * v) / 4 := not_le.mp fun h ↦ hω.2 (Or.inr h)
    have hcnt_u : (Finset.univ.filter fun i : Fin n ↦ ω i ≤ (k : ℝ) + u).card ≤
        Nat.floor ((n : ℝ) * p) - 1 := by
      have hsplit : ((Finset.univ.filter fun i : Fin n ↦ ω i ≤ (k : ℝ) + u).card : ℝ) =
          (∑ i : Fin n, if ω i ≤ (k : ℝ) then (1 : ℝ) else 0) + f_ioc ω := by
        simp only [f_ioc, g_ioc, ← Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum,
          Set.indicator_apply, Pi.one_apply, Set.mem_Ioc]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : ω i ≤ (k : ℝ) <;> by_cases h2 : ω i ≤ (k : ℝ) + u <;> simp [h1, h2]; linarith
      have hm1_nat : (Finset.univ.filter fun i : Fin n ↦ ω i ≤ (k : ℝ) + u).card <
          Nat.floor ((n : ℝ) * p) :=
        (Nat.cast_lt (α := ℝ)).mp (by linarith [Nat.lt_floor_add_one ((n : ℝ) * p)])
      omega
    have hemp := empTttReal_ge_of_card_le (fun i : Fin n ↦ ω i) hp0 hp1 hu_pos.le hm2 hcnt_u
    change ¬ (16 * Real.sqrt C₂ ≤ _) at hnot_min
    have hmin_ge : -16 * Real.sqrt C₂ ≤ Real.sqrt (n : ℝ) *
        ((∑ i : Fin n, min (ω i) (k : ℝ)) / (n : ℝ) - tttTransform dipMeasure p) := by
      linarith [(abs_lt.mp (not_le.mp hnot_min)).1]
    have hprod_u : Real.sqrt (n : ℝ) * ((1 - p) * u) =
        (1 - p) * Real.sqrt v / (512 * dipDensity (k : ℝ)) := by
      dsimp [u, u_fn]; field_simp [hsqrt_n.ne', (dipDensity_pos _).ne']
    have heq_mul := mul_le_mul_of_nonneg_left (sub_le_sub_right hemp (tttTransform dipMeasure p))
      hsqrt_n.le
    linarith [show Real.sqrt (n : ℝ) * (((∑ i : Fin n, min (ω i) (k : ℝ)) / (n : ℝ) +
        (1 - p) * u) - tttTransform dipMeasure p) =
      Real.sqrt (n : ℝ) * ((∑ i : Fin n, min (ω i) (k : ℝ)) / (n : ℝ) -
        tttTransform dipMeasure p) + Real.sqrt (n : ℝ) * ((1 - p) * u) by ring]

private lemma tendsto_bk_atTop :
    Tendsto (fun k : ℕ ↦ (1 - cdf dipMeasure (k : ℝ)) *
      Real.sqrt (cdf dipMeasure (k : ℝ) * (1 - cdf dipMeasure (k : ℝ))) /
      (512 * dipDensity (k : ℝ))) atTop atTop := by
  have hsq (k : ℕ) (hk : 1 ≤ k) :
      (cdf dipMeasure (k : ℝ) * (1 - cdf dipMeasure (k : ℝ)) ^ 3 / dipDensity (k : ℝ) ^ 2) /
          512 ^ 2 =
        ((1 - cdf dipMeasure (k : ℝ)) * Real.sqrt (cdf dipMeasure (k : ℝ) *
          (1 - cdf dipMeasure (k : ℝ))) / (512 * dipDensity (k : ℝ))) ^ 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (cdf_dipMeasure_pos hk_pos).le
      (sub_nonneg.mpr (cdf_dipMeasure_lt_one _).le)), mul_pow]; ring
  have hsq_tend := (Tendsto.atTop_div_const (by positivity : (0 : ℝ) < 512 ^ 2)
    tendsto_dipRatio_atTop).congr' (eventually_atTop.mpr ⟨1, hsq⟩)
  refine (Real.tendsto_sqrt_atTop.comp hsq_tend).congr' (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
  exact Real.sqrt_sq (div_nonneg (mul_nonneg (sub_nonneg.mpr (cdf_le_one _ _))
    (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) (dipDensity_pos _).le))

private lemma empTttTransform_one_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    empTttTransform x 1 = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [empTttTransform_apply, Set.Icc.coe_one, empTttReal_def]
  simp [show n ≠ 0 by omega, show ¬ (1 : ℝ) ≤ 0 by norm_num, empTttGrid_self hn]

private lemma sqrt_resampleRate_self {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (resampleRate n n) = Real.sqrt (n : ℝ) / Real.sqrt 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [resampleRate_def, show ((n : ℝ) * (n : ℝ)) / ((n : ℝ) + (n : ℝ)) = (n : ℝ) / 2 by
    field_simp [hn_pos.ne']; ring, Real.sqrt_div hn_pos.le]

/-- Unscaled variant of Corollary 1's refutation: for `F = dipMeasure`, `t_n^F = √n (T_{F_n} - T_F)`
fails to converge in distribution in `C([0, 1], ℝ)` to any limit `Z`. -/
theorem cor_1_unscaled_refuted_ass1HalfLine {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦
          Real.sqrt (n : ℝ) • (empTttTransform (fun i : Fin n ↦ ω i) - dipTttMap))
        atTop Z (fun _ ↦ dipSeqLaw) P' := by
  refine not_tendstoInDistribution_of_unbounded_eval fun M ↦ ?_
  let C₂ : ℝ := (∫ x : ℝ, x ^ 2 ∂dipMeasure) + 1
  obtain ⟨k, hk1, hkB⟩ := (eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩ |>.and
    (tendsto_bk_atTop.eventually_ge_atTop ((M : ℝ) + 1 + 16 * Real.sqrt C₂))).exists
  obtain ⟨N₀, hN₀⟩ := dipSeqLaw_two_events k hk1
  refine ⟨⟨cdf dipMeasure (k : ℝ), cdf_nonneg _ _, cdf_le_one _ _⟩, N₀, fun n hn ↦ ?_⟩
  refine ((ENNReal.ofReal_le_ofReal (by norm_num)).trans (hN₀ n hn).2).trans
    (measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
    empTttTransform_apply, dipTttMap_apply]
  exact (by linarith [hω.1] : (M : ℝ) + 1 ≤ _).trans (le_abs_self _)

/-- **Refutation of Corollary 1 under `SatisfiesAss1HalfLine`** (`s_n^F = √n (S_{F_n} - S_F)`):
for `F = dipMeasure`, `s_n^F` fails to converge in distribution in `C([0, 1], ℝ)` to any `Z`. -/
theorem cor_1_refuted_ass1HalfLine {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦
          Real.sqrt (n : ℝ) • (empScaledTtt (fun i : Fin n ↦ ω i) - dipScaledTttMap))
        atTop Z (fun _ ↦ dipSeqLaw) P' := by
  refine not_tendstoInDistribution_of_unbounded_eval fun M ↦ ?_
  let μ : ℝ := ∫ x : ℝ, x ∂dipMeasure; let C₂ : ℝ := (∫ x : ℝ, x ^ 2 ∂dipMeasure) + 1
  have hμ_pos : 0 < μ := integral_id_dipMeasure_pos
  obtain ⟨k, hk1, hkB⟩ := (eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩ |>.and
    (tendsto_bk_atTop.eventually_ge_atTop (2 * μ * ((M : ℝ) + 1) + 32 * Real.sqrt C₂))).exists
  obtain ⟨N₀, hN₀⟩ := dipSeqLaw_two_events k hk1
  refine ⟨⟨cdf dipMeasure (k : ℝ), cdf_nonneg _ _, cdf_le_one _ _⟩,
    max N₀ (max 1 (Nat.ceil (1024 * C₂ / μ ^ 2))), fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnc : Nat.ceil (1024 * C₂ / μ ^ 2) ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  refine ((ENNReal.ofReal_le_ofReal (by norm_num)).trans (hN₀ n hn0).2).trans
    (measure_mono fun ω hω ↦ ?_)
  let xbar := (∑ i : Fin n, ω i) / (n : ℝ)
  have hsqrt_ge : 16 * Real.sqrt C₂ ≤ (μ / 2) * Real.sqrt (n : ℝ) := by
    have hC2_nn : 0 ≤ C₂ := by
      linarith [integral_nonneg (μ := dipMeasure) (f := fun x : ℝ ↦ x ^ 2) fun _ ↦ sq_nonneg _]
    have hceil : 1024 * C₂ / μ ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
    have hsq : (16 * Real.sqrt C₂) ^ 2 ≤ ((μ / 2) * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC2_nn, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg (μ / 2))
      have hid : 1024 * C₂ / μ ^ 2 * (μ / 2) ^ 2 = 256 * C₂ := by field_simp [hμ_pos.ne']; ring
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hxbar_diff : |xbar - μ| ≤ μ / 2 := by
    have hmul := hω.2; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hmul
    exact le_of_mul_le_mul_left (hmul.trans (hsqrt_ge.trans_eq (mul_comm _ _)))
      (Real.sqrt_pos.mpr (by exact_mod_cast hn1))
  have hxbar_pos : 0 < xbar := by linarith [(abs_le.mp hxbar_diff).1, hμ_pos]
  have hxbar_le : xbar ≤ 2 * μ := by linarith [(abs_le.mp hxbar_diff).2, hμ_pos]
  let p := cdf dipMeasure (k : ℝ)
  have hs_bd : 0 ≤ scaledTttTransform dipMeasure p ∧ scaledTttTransform dipMeasure p ≤ 1 := by
    rw [scaledTttTransform_def]
    exact ⟨div_nonneg (tttTransform_nonneg dipMeasure_Iio_zero p) hμ_pos.le,
      (div_le_one hμ_pos).mpr
        (tttTransform_le_integral dipMeasure_Iio_zero integrable_id_dipMeasure p)⟩
  have hid : Real.sqrt (n : ℝ) * (xbar⁻¹ * empTttReal (fun i : Fin n ↦ ω i) p -
      scaledTttTransform dipMeasure p) =
      (Real.sqrt (n : ℝ) * (empTttReal (fun i : Fin n ↦ ω i) p - tttTransform dipMeasure p) -
        scaledTttTransform dipMeasure p * (Real.sqrt (n : ℝ) * (xbar - μ))) / xbar := by
    rw [scaledTttTransform_def, show ∫ x : ℝ, x ∂dipMeasure = μ from rfl]
    field_simp [hxbar_pos.ne', hμ_pos.ne']; ring
  have hnum : 2 * μ * ((M : ℝ) + 1) ≤
      Real.sqrt (n : ℝ) * (empTttReal (fun i : Fin n ↦ ω i) p - tttTransform dipMeasure p) -
        scaledTttTransform dipMeasure p * (Real.sqrt (n : ℝ) * (xbar - μ)) := by
    have hterm2 := (mul_le_mul_of_nonneg_left (le_abs_self _) hs_bd.1).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hs_bd.2).trans hω.2)
    linarith [hω.1]
  simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
    empScaledTtt_apply, dipScaledTttMap_apply]
  rw [empTttTransform_one_eq hn1, empTttTransform_apply]; dsimp only; rw [hid]
  exact ((le_div_iff₀ hxbar_pos).mpr
    (by nlinarith [hxbar_le, hnum, show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity])).trans (le_abs_self _)

private lemma prod_of_ge_1_32 {μ : Measure (ℕ → ℝ)} [SFinite μ] {A B : Set (ℕ → ℝ)}
    (hA : ENNReal.ofReal (1 / 32) ≤ μ A) (hB : ENNReal.ofReal (1 / 32) ≤ μ B) :
    ENNReal.ofReal (1 / 1024) ≤ (μ.prod μ) (A ×ˢ B) := by
  rw [Measure.prod_prod, show ENNReal.ofReal (1 / 1024) =
    ENNReal.ofReal (1 / 32) * ENNReal.ofReal (1 / 32) by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num]
  exact mul_le_mul' hA hB

/-- **Refutation of Theorem 1 under `SatisfiesAss1HalfLine`**: for `F = G = dipMeasure` under
independent sampling with `n = m`, `Δ_{n,n}^{ttt}` fails to converge in distribution in
`C([0, 1], ℝ)` to any limit `Z`. -/
theorem thm_1_refuted_ass1HalfLine {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) ↦
          Real.sqrt (resampleRate n n) •
            empDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i))
        atTop Z (fun _ ↦ dipSeqLaw.prod dipSeqLaw) P' := by
  refine not_tendstoInDistribution_of_unbounded_eval fun M ↦ ?_
  let C₂ : ℝ := (∫ x : ℝ, x ^ 2 ∂dipMeasure) + 1
  obtain ⟨k, hk1, hkB⟩ := (eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩ |>.and
    (tendsto_bk_atTop.eventually_ge_atTop (Real.sqrt 2 * ((M : ℝ) + 1) + 32 * Real.sqrt C₂))).exists
  obtain ⟨N₀, hN₀⟩ := dipSeqLaw_two_events k hk1
  refine ⟨⟨cdf dipMeasure (k : ℝ), cdf_nonneg _ _, cdf_le_one _ _⟩, max N₀ 1, fun n hn ↦ ?_⟩
  refine (prod_of_ge_1_32 (hN₀ n ((le_max_left N₀ 1).trans hn)).1
    (hN₀ n ((le_max_left N₀ 1).trans hn)).2).trans (measure_mono ?_)
  rintro ⟨ω₁, ω₂⟩ ⟨h₁, h₂⟩
  simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul, empDelta_apply,
    empTttTransform_apply, sqrt_resampleRate_self ((le_max_right N₀ 1).trans hn),
    div_mul_eq_mul_div, mul_sub]
  rw [← sub_div]
  have hdiff : ((M : ℝ) + 1) * Real.sqrt 2 ≤
      Real.sqrt (n : ℝ) * empTttReal (fun i : Fin n ↦ ω₂ i) (cdf dipMeasure k) -
        Real.sqrt (n : ℝ) * empTttReal (fun i : Fin n ↦ ω₁ i) (cdf dipMeasure k) := by
    linarith [h₁.1, h₂.1]
  exact ((le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mpr hdiff).trans
    (le_abs_self _)

/-- **Refutation of Corollary 2 under `SatisfiesAss1HalfLine`**: for `F = G = dipMeasure` under
independent sampling with `n = m`, `Δ_{n,n}^{ew}` fails to converge in distribution in
`C([0, 1], ℝ)` to any limit `Z`. -/
theorem cor_2_refuted_ass1HalfLine {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) ↦
          Real.sqrt (resampleRate n n) •
            empEwDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i))
        atTop Z (fun _ ↦ dipSeqLaw.prod dipSeqLaw) P' := by
  refine not_tendstoInDistribution_of_unbounded_eval fun M ↦ ?_
  let C₂ : ℝ := (∫ x : ℝ, x ^ 2 ∂dipMeasure) + 1
  obtain ⟨k, hk1, hkB⟩ := (eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩ |>.and
    (tendsto_bk_atTop.eventually_ge_atTop (Real.sqrt 2 * ((M : ℝ) + 1) + 64 * Real.sqrt C₂))).exists
  obtain ⟨N₀, hN₀⟩ := dipSeqLaw_two_events k hk1
  refine ⟨⟨cdf dipMeasure (k : ℝ), cdf_nonneg _ _, cdf_le_one _ _⟩, max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  refine (prod_of_ge_1_32 (hN₀ n ((le_max_left N₀ 1).trans hn)).1
    (hN₀ n ((le_max_left N₀ 1).trans hn)).2).trans (measure_mono ?_)
  rintro ⟨ω₁, ω₂⟩ ⟨h₁, h₂⟩
  simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul, empEwDelta_apply,
    empExcessWealth_apply, empTttTransform_one_eq hn1, empTttTransform_apply,
    sqrt_resampleRate_self hn1, div_mul_eq_mul_div]
  let diff := Real.sqrt (n : ℝ) * (((∑ i : Fin n, ω₂ i) / (n : ℝ) -
      empTttReal (fun i : Fin n ↦ ω₂ i) (cdf dipMeasure k)) -
    ((∑ i : Fin n, ω₁ i) / (n : ℝ) - empTttReal (fun i : Fin n ↦ ω₁ i) (cdf dipMeasure k)))
  have hdiff_le : diff ≤ -(Real.sqrt 2 * ((M : ℝ) + 1)) := by
    have hx1 := (abs_le.mp h₁.2).1; have hx2 := (abs_le.mp h₂.2).2
    dsimp [diff]; linarith [h₁.1, h₂.1]
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mpr
    (by linarith [neg_le_abs diff])

end Papers.arxiv_2310_13339
