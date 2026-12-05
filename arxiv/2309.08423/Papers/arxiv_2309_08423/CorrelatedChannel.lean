module

public import PaperLib.Probability.Distributions.GammaMomentMatching
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2309_08423.ExactOutage
public import TauCeti.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.Probability.Distributions.Gamma.CharFun
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.Distributions.Nakagami.Moments
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.CharFun
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José~David~Vega-Sánchez,
   Luis~Urquiza-Aguiar, Martha Cecilia Paredes Paredes, Diana~Pamela~Moya~Osorio, "A Simple
   Method for the Performance Analysis of Fluid Antenna Systems under Correlated Nakagami-$m$
   Fading", arXiv:2309.08423 (v1), https://arxiv.org/abs/2309.08423. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.08423/README.md.
-/

/-!
# Joint Correlated Nakagami-$m$ FAS Channel Measure (`arXiv:2309.08423v1`)

This module constructs the genuine joint probability distribution of the $N$-port correlated
Nakagami-$m$ fluid antenna channel (`fasEnvelopeMeasure` on `Fin N → ℝ` and `fasChannelMeasure`
on `Fin N → ℂ`, following `\cite[Eq.~(10)]{Tlebaldiyeva1}` and Section III Eq. (4)):
1. The reference port $R_1$ is distributed as `TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)`.
2. Conditionally on $R_1 = r_1$, the secondary port envelopes $R_k$ ($2 \le k \le N$) are
   conditionally independent scaled square-root noncentral $\chi^2_{2m}$ random variables
   (`portCondEnvMeasure`) with conditional CDF
   $1 - Q_m(\sqrt{2 m \mu_k^2 r_1^2 / (\Omega_1^2 (1 - \mu_k^2))}, \sqrt{2 m x^2 /
   (\Omega_k^2 (1 - \mu_k^2))})$.
3. Proves that the outage probability $\mathbb{P}(\gamma \le \gamma_{\mathrm{th}})$ under
   `fasChannelMeasure` equals `exactOutageProb` (Eq. (4)), deriving `[0, 1]` bounds, threshold/SNR
   monotonicity, and the Appendix A CDF scaling identity $F_{g_{\mathrm{FAS}}}(x) =
   P_{\mathrm{out}}(x \overline{\gamma})$.
4. Proves via characteristic functions that every port marginal $R_k$ is genuinely
   `nakagamiMeasure m ((Ω (k.val + 1)) ^ 2)`, every port power gain $g_k = |h_k|^2$ is
   `gammaMeasure m (m / (Ω (k.val + 1)) ^ 2)`, and the reference-port power correlation ratio
   equals $\mu_k^2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2309_08423

/-! ### Joint Correlated Nakagami-$m$ Envelope and Channel Measures -/

/-- Conditional scale factor $\frac{\Omega_k^2 (1 - \mu_k^2)}{2 m}$ converting a noncentral
chi-squared variable $U_k \sim \chi'^2_{2m}(\lambda_k(r_1))$ into the secondary-port channel
power gain $g_k = R_k^2$. -/
def portScaleCoeff (m : ℝ) (Ω μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Ω k) ^ 2 * (1 - (μ k) ^ 2) / (2 * m)

theorem portScaleCoeff_def (m : ℝ) (Ω μ : ℕ → ℝ) (k : ℕ) :
    portScaleCoeff m Ω μ k = (Ω k) ^ 2 * (1 - (μ k) ^ 2) / (2 * m) := by
  unfold portScaleCoeff
  rfl

theorem portScaleCoeff_pos {m : ℝ} {Ω μ : ℕ → ℝ} {k : ℕ}
    (hm : 0 < m) (hΩk : 0 < Ω k) (hμk : (μ k) ^ 2 < 1) :
    0 < portScaleCoeff m Ω μ k := by
  rw [portScaleCoeff_def]
  exact div_pos (mul_pos (sq_pos_of_pos hΩk) (sub_pos.mpr hμk)) (by linarith)

/-- Conditional noncentrality parameter
$\lambda_k(r_1) = \frac{2 m \mu_k^2 r_1^2}{\Omega_1^2 (1 - \mu_k^2)}$ of port $k$ given
reference-port envelope $R_1 = r_1$. -/
def portNoncentrality (m : ℝ) (Ω μ : ℕ → ℝ) (k : ℕ) (r₁ : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))

theorem portNoncentrality_def (m : ℝ) (Ω μ : ℕ → ℝ) (k : ℕ) (r₁ : ℝ) :
    portNoncentrality m Ω μ k r₁ =
      Real.toNNReal (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))) := by
  unfold portNoncentrality
  rfl

/-- Conditional envelope distribution of port `k : Fin N` given reference-port envelope `r₁`
(`k = 0` is deterministically `r₁`; `k ≠ 0` is the scaled square-root noncentral $\chi^2_{2m}$
law corresponding to `\cite[Eq.~(10)]{Tlebaldiyeva1}`). -/
def portCondEnvMeasure (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (r₁ : ℝ) (k : Fin N) : Measure ℝ :=
  if k.val = 0 then
    Measure.dirac r₁
  else
    (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
      (portNoncentrality m Ω μ (k.val + 1) r₁)).map
        (fun u ↦ Real.sqrt (portScaleCoeff m Ω μ (k.val + 1) * u))

theorem portCondEnvMeasure_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (r₁ : ℝ) (k : Fin N) :
    portCondEnvMeasure N m Ω μ r₁ k =
      if k.val = 0 then
        Measure.dirac r₁
      else
        (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
          (portNoncentrality m Ω μ (k.val + 1) r₁)).map
            (fun u ↦ Real.sqrt (portScaleCoeff m Ω μ (k.val + 1) * u)) := by
  unfold portCondEnvMeasure
  rfl

/-- Joint probability measure of the $N$-port correlated Nakagami-$m$ fading envelopes
$(R_0, \dots, R_{N-1})$ on `Fin N → ℝ`. -/
def fasEnvelopeMeasure (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) : Measure (Fin N → ℝ) :=
  (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).bind
    (fun r₁ ↦ Measure.pi (portCondEnvMeasure N m Ω μ r₁))

theorem fasEnvelopeMeasure_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) :
    fasEnvelopeMeasure N m Ω μ =
      (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).bind
        (fun r₁ ↦ Measure.pi (portCondEnvMeasure N m Ω μ r₁)) := by
  unfold fasEnvelopeMeasure
  rfl

/-- Joint probability measure of the $N$-port correlated Nakagami-$m$ complex baseband channel
gains $h = (h_0, \dots, h_{N-1})$ on `Fin N → ℂ`, obtained by embedding the joint envelopes
into `ℂ`. -/
def fasChannelMeasure (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) : Measure (Fin N → ℂ) :=
  (fasEnvelopeMeasure N m Ω μ).map (fun r k ↦ (r k : ℂ))

theorem fasChannelMeasure_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) :
    fasChannelMeasure N m Ω μ =
      (fasEnvelopeMeasure N m Ω μ).map (fun r k ↦ (r k : ℂ)) := by
  unfold fasChannelMeasure
  rfl

theorem measurable_portCondEnvMeasure (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (k : Fin N) :
    Measurable (fun r₁ : ℝ ↦ portCondEnvMeasure N m Ω μ r₁ k) := by
  simp_rw [portCondEnvMeasure_def]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte]
    exact Measure.measurable_dirac
  · simp only [hk, ↓reduceIte]
    have hmeas_l : Measurable (fun r₁ : ℝ ↦ portNoncentrality m Ω μ (k.val + 1) r₁) := by
      rw [show (fun r₁ : ℝ ↦ portNoncentrality m Ω μ (k.val + 1) r₁) =
          fun r₁ : ℝ ↦ Real.toNNReal (2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 /
            ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2))) from rfl]
      fun_prop
    have hmeas_nc :
        Measurable (fun r₁ : ℝ ↦
          TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
            (portNoncentrality m Ω μ (k.val + 1) r₁)) :=
      TauCeti.Probability.measurable_noncentralChiSquaredMeasure.comp
        (measurable_const.prodMk hmeas_l)
    exact (Measure.measurable_map _ (by fun_prop)).comp hmeas_nc

theorem isProbabilityMeasure_portCondEnvMeasure {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (Ω μ : ℕ → ℝ) (r₁ : ℝ) (k : Fin N) :
    IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ k) := by
  rw [portCondEnvMeasure_def]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte]
    infer_instance
  · simp only [hk, ↓reduceIte]
    have : IsProbabilityMeasure
        (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
          (portNoncentrality m Ω μ (k.val + 1) r₁)) :=
      TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by linarith) _
    exact (Measure.isProbabilityMeasure_map_iff (by
      fun_prop : Measurable fun u : ℝ ↦
        Real.sqrt (portScaleCoeff m Ω μ (k.val + 1) * u)).aemeasurable).mpr inferInstance

theorem measurable_pi_portCondEnvMeasure {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (Ω μ : ℕ → ℝ) :
    Measurable (fun r₁ : ℝ ↦ Measure.pi (portCondEnvMeasure N m Ω μ r₁)) := by
  have : ∀ r₁ (k : Fin N), IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ k) :=
    fun r₁ k ↦ isProbabilityMeasure_portCondEnvMeasure hm Ω μ r₁ k
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (generateFrom_pi).symm
    isPiSystem_pi ?_
  rintro s ⟨t, ht_mem, rfl⟩
  have ht : ∀ k : Fin N, MeasurableSet (t k) := fun k ↦ by
    simpa using ht_mem k (Set.mem_univ k)
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod Finset.univ fun k _ ↦
    (Measure.measurable_coe (ht k)).comp (measurable_portCondEnvMeasure N m Ω μ k)

theorem isProbabilityMeasure_fasEnvelopeMeasure {N : ℕ} {m : ℝ} (hm : 0 < m)
    {Ω : ℕ → ℝ} (hΩ₁ : 0 < Ω 1) (μ : ℕ → ℝ) :
    IsProbabilityMeasure (fasEnvelopeMeasure N m Ω μ) := by
  have := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm (sq_pos_of_pos hΩ₁)
  have : ∀ r₁ (k : Fin N), IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ k) :=
    fun r₁ k ↦ isProbabilityMeasure_portCondEnvMeasure hm.le Ω μ r₁ k
  refine ⟨?_⟩
  rw [fasEnvelopeMeasure_def, Measure.bind_apply MeasurableSet.univ
    (measurable_pi_portCondEnvMeasure (N := N) hm.le Ω μ).aemeasurable]
  simp [measure_univ]

theorem isProbabilityMeasure_fasChannelMeasure {N : ℕ} {m : ℝ} (hm : 0 < m)
    {Ω : ℕ → ℝ} (hΩ₁ : 0 < Ω 1) (μ : ℕ → ℝ) :
    IsProbabilityMeasure (fasChannelMeasure N m Ω μ) := by
  have := isProbabilityMeasure_fasEnvelopeMeasure (N := N) hm hΩ₁ μ
  rw [fasChannelMeasure_def]
  have hmeas_emb : Measurable (fun r : Fin N → ℝ ↦ fun k : Fin N ↦ (r k : ℂ)) :=
    Measurable.of_eval fun k ↦
      Continuous.measurable (Complex.continuous_ofReal.comp (continuous_apply k))
  exact (Measure.isProbabilityMeasure_map_iff hmeas_emb.aemeasurable).mpr inferInstance

theorem ae_pos_fasEnvelopeMeasure {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hm : 0 < m)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) :
    ∀ᵐ r ∂fasEnvelopeMeasure N m Ω μ, ∀ k : Fin N, 0 < r k := by
  rw [fasEnvelopeMeasure_def, ae_iff]
  have hmeas_pi := measurable_pi_portCondEnvMeasure (N := N) hm.le Ω μ
  have hset :
      {r : Fin N → ℝ | ¬ ∀ k : Fin N, 0 < r k} = ⋃ k : Fin N, {r : Fin N → ℝ | r k ≤ 0} := by
    ext r
    simp [not_forall]
  have hmeas_union : MeasurableSet (⋃ k : Fin N, {r : Fin N → ℝ | r k ≤ 0}) :=
    MeasurableSet.iUnion fun k ↦ measurableSet_le (measurable_pi_apply k) measurable_const
  rw [hset, Measure.bind_apply hmeas_union hmeas_pi.aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m ((Ω 1) ^ 2)] with r₁ (hr₁ : 0 < r₁)
  have : ∀ k : Fin N, IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ k) :=
    fun k ↦ isProbabilityMeasure_portCondEnvMeasure hm.le Ω μ r₁ k
  refine measure_iUnion_null fun k ↦ ?_
  have hk_eval :
      (Measure.pi (portCondEnvMeasure N m Ω μ r₁)) {r : Fin N → ℝ | r k ≤ 0} =
        portCondEnvMeasure N m Ω μ r₁ k {x : ℝ | x ≤ 0} := by
    have hmp := MeasureTheory.measurePreserving_eval (portCondEnvMeasure N m Ω μ r₁) k
    have hpre : Function.eval k ⁻¹' {x : ℝ | x ≤ 0} = {r : Fin N → ℝ | r k ≤ 0} := rfl
    have hnull : NullMeasurableSet {x : ℝ | x ≤ 0} (portCondEnvMeasure N m Ω μ r₁ k) :=
      (measurableSet_le measurable_id measurable_const).nullMeasurableSet
    rw [← hpre, ← hmp.measure_preimage hnull]
  rw [hk_eval, portCondEnvMeasure_def]
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte]
    have hle0 : MeasurableSet {x : ℝ | x ≤ 0} := measurableSet_le measurable_id measurable_const
    rw [Measure.dirac_apply' r₁ hle0, Set.indicator_of_notMem (not_le.mpr hr₁)]
  · simp only [hk0, ↓reduceIte]
    have hk_mem : k.val + 1 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
    have hc_pos : 0 < portScaleCoeff m Ω μ (k.val + 1) :=
      portScaleCoeff_pos hm (hΩ _ hk_mem) (hμ _ hk_mem)
    have hmeas_sqrt : Measurable (fun u : ℝ ↦ Real.sqrt (portScaleCoeff m Ω μ (k.val + 1) * u)) :=
      Continuous.measurable (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    rw [show ({x : ℝ | x ≤ 0} : Set ℝ) = Set.Iic 0 from rfl,
      Measure.map_apply hmeas_sqrt measurableSet_Iic]
    have hpre_eq :
        ((fun u : ℝ ↦ Real.sqrt (portScaleCoeff m Ω μ (k.val + 1) * u)) ⁻¹' Set.Iic 0) =
          {u : ℝ | ¬ 0 < Real.sqrt (portScaleCoeff m Ω μ (k.val + 1) * u)} := by
      ext u
      exact not_lt.symm
    rw [hpre_eq, ← ae_iff]
    filter_upwards [TauCeti.Probability.ae_pos_noncentralChiSquaredMeasure
      (by linarith : 0 < 2 * m) (portNoncentrality m Ω μ (k.val + 1) r₁)] with u (hu : 0 < u)
    exact Real.sqrt_pos.mpr (mul_pos hc_pos hu)

/-! ### Connection Between Joint Channel Measure and Equation (4) -/

/-- Conditional outage probability at port `k ≠ 0` given `r₁` equals `1 - marcumQ`. -/
private theorem portCondEnvMeasure_real_sq_le {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    {x : ℝ} (hx : 0 ≤ x) (r₁ : ℝ) {k : Fin N} (hk0 : k.val ≠ 0) :
    (portCondEnvMeasure N m Ω μ r₁ k).real {u : ℝ | u ^ 2 ≤ x} =
      1 - marcumQ m
        (Real.sqrt (2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 /
          ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2))))
        (Real.sqrt (2 * m * x / ((Ω (k.val + 1)) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)))) := by
  have hk_mem : k.val + 1 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
  have hc_pos : 0 < portScaleCoeff m Ω μ (k.val + 1) :=
    portScaleCoeff_pos hm (hΩ _ hk_mem) (hμ _ hk_mem)
  let c : ℝ := portScaleCoeff m Ω μ (k.val + 1)
  let l : ℝ≥0 := portNoncentrality m Ω μ (k.val + 1) r₁
  let ν := TauCeti.Probability.noncentralChiSquaredMeasure (2 * m) l
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by linarith) l
  rw [portCondEnvMeasure_def, ite_eq_right hk0]
  have hmeas_set : MeasurableSet {u : ℝ | u ^ 2 ≤ x} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [measureReal_def, Measure.map_apply (by fun_prop) hmeas_set, ← measureReal_def]
  have hpre :
      ((fun u : ℝ ↦ Real.sqrt (c * u)) ⁻¹' {u : ℝ | u ^ 2 ≤ x}) =ᵐ[ν] Iic (x / c) := by
    filter_upwards [TauCeti.Probability.ae_nonneg_noncentralChiSquaredMeasure (2 * m) l] with u hu
    change (Real.sqrt (c * u)) ^ 2 ≤ x ↔ u ≤ x / c
    rw [Real.sq_sqrt (mul_nonneg hc_pos.le hu), mul_comm c u, ← le_div_iff₀ hc_pos]
  rw [measureReal_congr hpre, ← ProbabilityTheory.cdf_eq_real]
  let a : ℝ := Real.sqrt (2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 /
    ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)))
  let b : ℝ := Real.sqrt (2 * m * x / ((Ω (k.val + 1)) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)))
  have ha_sq : Real.toNNReal (a ^ 2) = l := by
    dsimp [a, l, portNoncentrality]
    have ha_nonneg :
        0 ≤ 2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 /
          ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)) :=
      div_nonneg (by positivity)
        (mul_pos (sq_pos_of_pos hΩ₁) (sub_pos.mpr (hμ _ hk_mem))).le
    rw [Real.sq_sqrt ha_nonneg]
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hb_sq : b ^ 2 = x / c := by
    dsimp [b, c, portScaleCoeff]
    have hnonneg :
        0 ≤ 2 * m * x / ((Ω (k.val + 1)) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)) :=
      div_nonneg (by positivity)
        (mul_pos (sq_pos_of_pos (hΩ _ hk_mem)) (sub_pos.mpr (hμ _ hk_mem))).le
    rw [Real.sq_sqrt hnonneg]
    have hm_ne : m ≠ 0 := hm.ne'
    have hΩ_ne : Ω (k.val + 1) ≠ 0 := (hΩ _ hk_mem).ne'
    have hμ_ne : 1 - (μ (k.val + 1)) ^ 2 ≠ 0 := (sub_pos.mpr (hμ _ hk_mem)).ne'
    field_simp
  have hcdf := (one_sub_marcumQ_eq_cdf m a hb_nonneg).symm
  dsimp [a, b] at hcdf
  rw [hb_sq, ha_sq] at hcdf
  exact hcdf

/-- **Exact Outage Probability Law Identity (Equation (4))**:
For every $N$-port correlated Nakagami-$m$ FAS configuration ($N \ge 1$, $m > 0$, $\Omega_k > 0$,
$\mu_k^2 < 1$, $P > 0$, $N_0 > 0$, $\gamma_{\mathrm{th}} \ge 0$), the probability of the outage
event $\{\gamma \le \gamma_{\mathrm{th}}\}$ under `fasChannelMeasure N m Ω μ` equals
`exactOutageProb N m Ω μ γ_th (avgTransmitSNR P N₀)`. -/
theorem fasChannelMeasure_real_outage_eq_exactOutageProb
    {N : ℕ} [NeZero N] {m : ℝ} {Ω μ : ℕ → ℝ} {P N₀ γ_th : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hP : 0 < P) (hN₀ : 0 < N₀) (hγ_th : 0 ≤ γ_th) :
    (fasChannelMeasure N m Ω μ).real
        {h : Fin N → ℂ | fasReceivedSNR P N₀ (portChannelGain h) ≤ γ_th} =
      exactOutageProb N m Ω μ γ_th (avgTransmitSNR P N₀) := by
  have hγ : 0 < avgTransmitSNR P N₀ := avgTransmitSNR_pos hP hN₀
  have hx : 0 ≤ γ_th / avgTransmitSNR P N₀ := div_nonneg hγ_th hγ.le
  have := isProbabilityMeasure_fasEnvelopeMeasure (N := N) hm hΩ₁ μ
  have := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm (sq_pos_of_pos hΩ₁)
  have : ∀ r₁ (k : Fin N), IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ k) :=
    fun r₁ k ↦ isProbabilityMeasure_portCondEnvMeasure hm.le Ω μ r₁ k
  have hmeas_emb : Measurable (fun r : Fin N → ℝ ↦ fun k : Fin N ↦ (r k : ℂ)) :=
    Measurable.of_eval fun k ↦
      Continuous.measurable (Complex.continuous_ofReal.comp (continuous_apply k))
  have hmeas_event :
      MeasurableSet {h : Fin N → ℂ | fasReceivedSNR P N₀ (portChannelGain h) ≤ γ_th} := by
    have hset :
        {h : Fin N → ℂ | fasReceivedSNR P N₀ (portChannelGain h) ≤ γ_th} =
          ⋂ k : Fin N, {h : Fin N → ℂ | ‖h k‖ ^ 2 ≤ γ_th / avgTransmitSNR P N₀} := by
      ext h
      simp [fasReceivedSNR_le_iff_forall_port hγ, portChannelGain_def]
    rw [hset]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_le (by fun_prop) measurable_const
  rw [fasChannelMeasure_def, measureReal_def, Measure.map_apply hmeas_emb hmeas_event,
    ← measureReal_def]
  have hpre_eq :
      ((fun r : Fin N → ℝ ↦ fun k : Fin N ↦ (r k : ℂ)) ⁻¹'
          {h : Fin N → ℂ | fasReceivedSNR P N₀ (portChannelGain h) ≤ γ_th}) =
        Set.pi Set.univ (fun _ : Fin N ↦ {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀}) := by
    ext r
    simp [fasReceivedSNR_le_iff_forall_port hγ, portChannelGain_def]
  rw [hpre_eq, fasEnvelopeMeasure_def]
  have hmeas_rect :
      MeasurableSet
        (Set.pi Set.univ (fun _ : Fin N ↦ {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀})) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_le (by fun_prop) measurable_const
  have hbind :
      ((TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).bind
          (fun r₁ ↦ Measure.pi (portCondEnvMeasure N m Ω μ r₁))).real
          (Set.pi Set.univ (fun _ : Fin N ↦ {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀})) =
        ∫ r₁ : ℝ,
          (Measure.pi (portCondEnvMeasure N m Ω μ r₁)).real
            (Set.pi Set.univ (fun _ : Fin N ↦ {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀}))
          ∂TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2) := by
    refine Measure.bind_apply_real
      (measurable_pi_portCondEnvMeasure (N := N) hm.le Ω μ).aemeasurable
      hmeas_rect (Filter.Eventually.of_forall fun r₁ ↦ ?_)
    have : ∀ k : Fin N, IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ k) :=
      fun k ↦ isProbabilityMeasure_portCondEnvMeasure hm.le Ω μ r₁ k
    exact measure_ne_top _ _
  rw [hbind]
  have hcond_congr :
      (fun r₁ : ℝ ↦
        (Measure.pi (portCondEnvMeasure N m Ω μ r₁)).real
          (Set.pi Set.univ (fun _ : Fin N ↦ {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀}))) =ᵐ[
            TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)]
        fun r₁ : ℝ ↦
          Set.indicator (Set.Ioc 0 (Real.sqrt (γ_th / avgTransmitSNR P N₀)))
            (fun r₁ : ℝ ↦
              ∏ k ∈ Finset.Icc 2 N,
                (1 - marcumQ m
                  (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
                  (Real.sqrt (2 * m * γ_th /
                    ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * avgTransmitSNR P N₀)))))
            r₁ := by
    filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m ((Ω 1) ^ 2)] with r₁ (hr₁ : 0 < r₁)
    have : ∀ k : Fin N, IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ k) :=
      fun k ↦ isProbabilityMeasure_portCondEnvMeasure hm.le Ω μ r₁ k
    rw [measureReal_def, Measure.pi_pi]
    have htoReal :
        (∏ k : Fin N,
          portCondEnvMeasure N m Ω μ r₁ k {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀}).toReal =
          ∏ k : Fin N,
            (portCondEnvMeasure N m Ω μ r₁ k).real
              {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀} := by
      simp [measureReal_def, ENNReal.toReal_prod]
    rw [htoReal, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ (0 : Fin N))]
    have hset_u : MeasurableSet {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀} :=
      measurableSet_le (by fun_prop) measurable_const
    have h0 :
        (portCondEnvMeasure N m Ω μ r₁ 0).real {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀} =
          if r₁ ≤ Real.sqrt (γ_th / avgTransmitSNR P N₀) then 1 else 0 := by
      rw [portCondEnvMeasure_def]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte,
        measureReal_def, Measure.dirac_apply' r₁ hset_u]
      have hiff :
          r₁ ^ 2 ≤ γ_th / avgTransmitSNR P N₀ ↔ r₁ ≤ Real.sqrt (γ_th / avgTransmitSNR P N₀) :=
        (Real.le_sqrt hr₁.le hx).symm
      by_cases hle : r₁ ≤ Real.sqrt (γ_th / avgTransmitSNR P N₀)
      · rw [ite_eq_left hle, Set.indicator_of_mem (hiff.mpr hle)]
        simp
      · rw [ite_eq_right hle, Set.indicator_of_notMem (mt hiff.mp hle)]
        simp
    have hprod_bij :
        (∏ k ∈ Finset.univ \ {(0 : Fin N)},
          (portCondEnvMeasure N m Ω μ r₁ k).real {u : ℝ | u ^ 2 ≤ γ_th / avgTransmitSNR P N₀}) =
          ∏ k ∈ Finset.Icc 2 N,
            (1 - marcumQ m
              (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
              (Real.sqrt (2 * m * γ_th /
                ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * avgTransmitSNR P N₀)))) := by
      refine Finset.prod_bij (fun k _ ↦ k.val + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hk
        have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        exact Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
      · intro k₁ _ k₂ _ h
        exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff,
            Fin.coe_ofNat_eq_mod, Nat.zero_mod, true_and]
          omega
        · dsimp
          omega
      · intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hk
        have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        have hk_mem : k.val + 1 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
        have hden1 : avgTransmitSNR P N₀ ≠ 0 := hγ.ne'
        have hden2 : Ω (k.val + 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2) ≠ 0 :=
          (mul_pos (sq_pos_of_pos (hΩ _ hk_mem)) (sub_pos.mpr (hμ _ hk_mem))).ne'
        rw [portCondEnvMeasure_real_sq_le hm hΩ₁ hΩ hμ hx r₁ hk0]
        congr 3
        field_simp
    rw [h0, hprod_bij]
    have hr₁_mem :
        (r₁ ≤ Real.sqrt (γ_th / avgTransmitSNR P N₀)) ↔
          r₁ ∈ Set.Ioc 0 (Real.sqrt (γ_th / avgTransmitSNR P N₀)) := by
      simp [hr₁]
    by_cases hle : r₁ ≤ Real.sqrt (γ_th / avgTransmitSNR P N₀)
    · rw [ite_eq_left hle, one_mul, Set.indicator_of_mem (hr₁_mem.mp hle)]
    · rw [ite_eq_right hle, zero_mul, Set.indicator_of_notMem (mt hr₁_mem.mpr hle)]
  rw [integral_congr_ae hcond_congr, TauCeti.Probability.nakagamiMeasure_eq_withDensity]
  have hpdf :
      TauCeti.Probability.nakagamiPDF m ((Ω 1) ^ 2) =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.nakagamiPDFReal m ((Ω 1) ^ 2) x) :=
    funext fun x ↦ TauCeti.Probability.nakagamiPDF_eq_ofReal m ((Ω 1) ^ 2) x
  rw [hpdf, TauCeti.Probability.integral_withDensity_ofReal
    (TauCeti.Probability.measurable_nakagamiPDFReal m ((Ω 1) ^ 2)).aemeasurable
    (Filter.Eventually.of_forall (TauCeti.Probability.nakagamiPDFReal_nonneg m ((Ω 1) ^ 2)))]
  have hind_mul :
      (fun r₁ : ℝ ↦
        TauCeti.Probability.nakagamiPDFReal m ((Ω 1) ^ 2) r₁ •
          Set.indicator (Set.Ioc 0 (Real.sqrt (γ_th / avgTransmitSNR P N₀)))
            (fun r₁ : ℝ ↦
              ∏ k ∈ Finset.Icc 2 N,
                (1 - marcumQ m
                  (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
                  (Real.sqrt (2 * m * γ_th /
                    ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * avgTransmitSNR P N₀)))))
            r₁) =
        Set.indicator (Set.Ioc 0 (Real.sqrt (γ_th / avgTransmitSNR P N₀)))
          (fun r₁ : ℝ ↦
            TauCeti.Probability.nakagamiPDFReal m ((Ω 1) ^ 2) r₁ *
              ∏ k ∈ Finset.Icc 2 N,
                (1 - marcumQ m
                  (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
                  (Real.sqrt (2 * m * γ_th /
                    ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * avgTransmitSNR P N₀))))) := by
    ext r₁
    simp only [smul_eq_mul]
    by_cases hr₁ : r₁ ∈ Set.Ioc 0 (Real.sqrt (γ_th / avgTransmitSNR P N₀))
    · rw [Set.indicator_of_mem hr₁, Set.indicator_of_mem hr₁]
    · rw [Set.indicator_of_notMem hr₁, Set.indicator_of_notMem hr₁, mul_zero]
  rw [hind_mul]
  let R : ℝ := Real.sqrt (γ_th / avgTransmitSNR P N₀)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hset_int :
      (∫ r₁ : ℝ,
        Set.indicator (Set.Ioc 0 R)
          (fun r₁ : ℝ ↦
            TauCeti.Probability.nakagamiPDFReal m ((Ω 1) ^ 2) r₁ *
              ∏ k ∈ Finset.Icc 2 N,
                (1 - marcumQ m
                  (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
                  (Real.sqrt (2 * m * γ_th /
                    ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * avgTransmitSNR P N₀))))) r₁) =
        ∫ r₁ in (0 : ℝ)..R,
          TauCeti.Probability.nakagamiPDFReal m ((Ω 1) ^ 2) r₁ *
            ∏ k ∈ Finset.Icc 2 N,
              (1 - marcumQ m
                (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
                (Real.sqrt (2 * m * γ_th /
                  ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * avgTransmitSNR P N₀)))) := by
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hR]
  rw [hset_int, exactOutageProb_def]
  have hint :=
    intervalIntegrable_exactOutageProb_integrand N hm Ω μ γ_th (avgTransmitSNR P N₀) R hR
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r₁ hr₁ ↦ ?_)
  rw [uIoc_of_le hR] at hr₁
  rw [← mul_assoc, exactOutageProb_weight_eq_nakagamiPDFReal hm hΩ₁ hr₁.1]

theorem exactOutageProb_nonneg
    {N : ℕ} [NeZero N] {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    0 ≤ exactOutageProb N m Ω μ γ_th γ_bar := by
  have hfav : avgTransmitSNR γ_bar 1 = γ_bar := by simp [avgTransmitSNR_def]
  rw [← hfav, ← fasChannelMeasure_real_outage_eq_exactOutageProb hm hΩ₁ hΩ hμ hγ_bar one_pos hγ_th]
  exact measureReal_nonneg

theorem exactOutageProb_le_one
    {N : ℕ} [NeZero N] {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    exactOutageProb N m Ω μ γ_th γ_bar ≤ 1 := by
  have := isProbabilityMeasure_fasChannelMeasure (N := N) hm hΩ₁ μ
  have hfav : avgTransmitSNR γ_bar 1 = γ_bar := by simp [avgTransmitSNR_def]
  rw [← hfav, ← fasChannelMeasure_real_outage_eq_exactOutageProb hm hΩ₁ hΩ hμ hγ_bar one_pos hγ_th]
  exact measureReal_le_one

theorem monotoneOn_exactOutageProb_threshold
    {N : ℕ} [NeZero N] {m : ℝ} {Ω μ : ℕ → ℝ} {γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_bar : 0 < γ_bar) :
    MonotoneOn (fun γ_th : ℝ ↦ exactOutageProb N m Ω μ γ_th γ_bar) (Ici 0) := by
  intro u (hu : 0 ≤ u) v (hv : 0 ≤ v) huv
  have := isProbabilityMeasure_fasChannelMeasure (N := N) hm hΩ₁ μ
  have hfav : avgTransmitSNR γ_bar 1 = γ_bar := by simp [avgTransmitSNR_def]
  dsimp only
  rw [← hfav,
    ← fasChannelMeasure_real_outage_eq_exactOutageProb hm hΩ₁ hΩ hμ hγ_bar one_pos hu,
    ← fasChannelMeasure_real_outage_eq_exactOutageProb hm hΩ₁ hΩ hμ hγ_bar one_pos hv]
  exact measureReal_mono fun h (hh : fasReceivedSNR γ_bar 1 (portChannelGain h) ≤ u) ↦ hh.trans huv

theorem antitoneOn_exactOutageProb_avgSNR
    {N : ℕ} [NeZero N] {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) :
    AntitoneOn (fun γ_bar : ℝ ↦ exactOutageProb N m Ω μ γ_th γ_bar) (Ioi 0) := by
  intro u (hu : 0 < u) v (hv : 0 < v) huv
  have := isProbabilityMeasure_fasChannelMeasure (N := N) hm hΩ₁ μ
  have hfav_u : avgTransmitSNR u 1 = u := by simp [avgTransmitSNR_def]
  have hfav_v : avgTransmitSNR v 1 = v := by simp [avgTransmitSNR_def]
  dsimp only
  rw [← hfav_u, ← hfav_v,
    ← fasChannelMeasure_real_outage_eq_exactOutageProb hm hΩ₁ hΩ hμ hu one_pos hγ_th,
    ← fasChannelMeasure_real_outage_eq_exactOutageProb hm hΩ₁ hΩ hμ hv one_pos hγ_th]
  refine measureReal_mono fun h hh ↦ ?_
  change fasReceivedSNR v 1 (portChannelGain h) ≤ γ_th at hh
  change fasReceivedSNR u 1 (portChannelGain h) ≤ γ_th
  rw [fasReceivedSNR_le_iff (by rw [hfav_v]; exact hv)] at hh
  rw [fasReceivedSNR_le_iff (by rw [hfav_u]; exact hu), hfav_u]
  rw [hfav_v] at hh
  have hdiv_le : γ_th / v ≤ γ_th / u := by
    rcases eq_or_lt_of_le hγ_th with rfl | hpos
    · simp
    · exact (div_le_div_iff_of_pos_left hpos hv hu).mpr huv
  exact hh.trans hdiv_le

/-- **Appendix A CDF Scaling Identity (line 439)**:
Under the joint correlated Nakagami-$m$ FAS channel measure, the cumulative distribution function of
the FAS channel gain $g_{\mathrm{FAS}}$ at $x \ge 0$ equals $P_{\mathrm{out}}(x \overline{\gamma})$
for any average transmit SNR $\overline{\gamma} > 0$. -/
theorem cdf_fasChannelGain_eq_exactOutageProb
    {N : ℕ} [NeZero N] {m : ℝ} {Ω μ : ℕ → ℝ} {x γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hx : 0 ≤ x) (hγ_bar : 0 < γ_bar) :
    cdf ((fasChannelMeasure N m Ω μ).map (fun h ↦ fasChannelGain (portChannelGain h))) x =
      exactOutageProb N m Ω μ (x * γ_bar) γ_bar := by
  have := isProbabilityMeasure_fasChannelMeasure (N := N) hm hΩ₁ μ
  have hmeas_g : Measurable (fun h : Fin N → ℂ ↦ fasChannelGain (portChannelGain h)) := by
    simp_rw [fasChannelGain_def, portChannelGain_def]
    have hsup : Measurable (Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
        (fun (k : Fin N) (h : Fin N → ℂ) ↦ |‖h k‖ ^ 2|)) :=
      Finset.measurable_sup' Finset.univ_nonempty fun k _ ↦ by fun_prop
    convert hsup using 1
    ext h
    simp [Finset.sup'_apply]
  have : IsProbabilityMeasure
      ((fasChannelMeasure N m Ω μ).map (fun h ↦ fasChannelGain (portChannelGain h))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_g.aemeasurable).mpr inferInstance
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    Measure.map_apply hmeas_g measurableSet_Iic, ← measureReal_def]
  have hfav : avgTransmitSNR γ_bar 1 = γ_bar := by simp [avgTransmitSNR_def]
  have hex :
      exactOutageProb N m Ω μ (x * γ_bar) γ_bar =
        exactOutageProb N m Ω μ (x * γ_bar) (avgTransmitSNR γ_bar 1) := by
    rw [hfav]
  rw [hex, ← fasChannelMeasure_real_outage_eq_exactOutageProb hm hΩ₁ hΩ hμ hγ_bar one_pos
      (mul_nonneg hx hγ_bar.le)]
  congr 1
  ext h
  simp [fasReceivedSNR_le_iff (by rw [hfav]; exact hγ_bar),
    mul_div_cancel_right₀ _ hγ_bar.ne']

/-! ### Exact Nakagami-$m$ / Gamma Marginals and Reference-Port Power Covariance -/

/-- Exact marginal law of the squared envelope `r k ^ 2` (channel power gain `g_k`) at every port
`k : Fin N` under `fasEnvelopeMeasure`. -/
theorem fasEnvelopeMeasure_map_sq_eval
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (k : Fin N) :
    (fasEnvelopeMeasure N m Ω μ).map (fun r : Fin N → ℝ ↦ r k ^ 2) =
      gammaMeasure m (m / (Ω (k.val + 1)) ^ 2) := by
  have := isProbabilityMeasure_fasEnvelopeMeasure (N := N) hm hΩ₁ μ
  have := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm (sq_pos_of_pos hΩ₁)
  have : ∀ r₁ (j : Fin N), IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ j) :=
    fun r₁ j ↦ isProbabilityMeasure_portCondEnvMeasure hm.le Ω μ r₁ j
  have hmeas_sq : Measurable (fun r : Fin N → ℝ ↦ r k ^ 2) := by fun_prop
  have hΩk : 0 < Ω (k.val + 1) := by
    by_cases hk0 : k.val = 0
    · simpa [hk0] using hΩ₁
    · exact hΩ (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)
  have : IsProbabilityMeasure (gammaMeasure m (m / (Ω (k.val + 1)) ^ 2)) :=
    isProbabilityMeasure_gammaMeasure hm (div_pos hm (sq_pos_of_pos hΩk))
  have hmap_eval :
      (fasEnvelopeMeasure N m Ω μ).map (fun r : Fin N → ℝ ↦ r k) =
        (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).bind
          (fun r₁ ↦ portCondEnvMeasure N m Ω μ r₁ k) := by
    rw [fasEnvelopeMeasure_def, Measure.map_bind
      (measurable_pi_portCondEnvMeasure hm.le Ω μ).aemeasurable
      (measurable_pi_apply k).aemeasurable]
    refine Measure.bind_congr_right (Filter.Eventually.of_forall fun r₁ ↦ ?_)
    exact (MeasureTheory.measurePreserving_eval (portCondEnvMeasure N m Ω μ r₁) k).map_eq
  have hmap_comp :
      (fasEnvelopeMeasure N m Ω μ).map (fun r : Fin N → ℝ ↦ r k ^ 2) =
        ((fasEnvelopeMeasure N m Ω μ).map (fun r : Fin N → ℝ ↦ r k)).map (fun u : ℝ ↦ u ^ 2) :=
    (Measure.map_map (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2) (measurable_pi_apply k)).symm
  rw [hmap_comp, hmap_eval]
  by_cases hk0 : k.val = 0
  · simp_rw [portCondEnvMeasure_def, hk0]
    simp only [↓reduceIte]
    have hbind_dirac :
        ((TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).bind Measure.dirac) =
          TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2) := Measure.bind_dirac
    rw [hbind_dirac, TauCeti.Probability.nakagamiMeasure_map_sq hm (sq_pos_of_pos hΩ₁),
      zero_add]
  · have hk_mem : k.val + 1 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
    have hc_pos : 0 < portScaleCoeff m Ω μ (k.val + 1) :=
      portScaleCoeff_pos hm (hΩ _ hk_mem) (hμ _ hk_mem)
    let c : ℝ := portScaleCoeff m Ω μ (k.val + 1)
    let ν := (fasEnvelopeMeasure N m Ω μ).map (fun r : Fin N → ℝ ↦ r k ^ 2)
    have hLHS_bind :
        (((TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).bind
            (fun r₁ ↦ portCondEnvMeasure N m Ω μ r₁ k)).map (fun u : ℝ ↦ u ^ 2)) =
          (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).bind
            (fun r₁ ↦ (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
              (portNoncentrality m Ω μ (k.val + 1) r₁)).map (fun u : ℝ ↦ c * u)) := by
      have hmeas_k := measurable_portCondEnvMeasure N m Ω μ k
      have hmeas_bind :
          Measurable (fun r₁ : ℝ ↦ portCondEnvMeasure N m Ω μ r₁ k) := hmeas_k
      rw [Measure.map_bind hmeas_bind.aemeasurable
        (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2).aemeasurable]
      refine Measure.bind_congr_right (Filter.Eventually.of_forall fun r₁ ↦ ?_)
      dsimp only
      rw [portCondEnvMeasure_def, ite_eq_right hk0, Measure.map_map (by fun_prop) (by fun_prop)]
      refine Measure.map_congr ?_
      filter_upwards [TauCeti.Probability.ae_nonneg_noncentralChiSquaredMeasure (2 * m)
        (portNoncentrality m Ω μ (k.val + 1) r₁)] with u hu
      exact Real.sq_sqrt (mul_nonneg hc_pos.le hu)
    rw [hLHS_bind]
    have : IsProbabilityMeasure
        ((TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).bind
          (fun r₁ ↦ (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
            (portNoncentrality m Ω μ (k.val + 1) r₁)).map (fun u : ℝ ↦ c * u))) := by
      rw [← hLHS_bind, ← hmap_eval, ← hmap_comp]
      exact (Measure.isProbabilityMeasure_map_iff hmeas_sq.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun (funext fun t : ℝ ↦ ?_)
    have hK_meas :
        AEMeasurable
          (fun r₁ : ℝ ↦ (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
            (portNoncentrality m Ω μ (k.val + 1) r₁)).map (fun u : ℝ ↦ c * u))
          (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)) := by
      have hmeas_l : Measurable (fun r₁ : ℝ ↦ portNoncentrality m Ω μ (k.val + 1) r₁) := by
        rw [show (fun r₁ : ℝ ↦ portNoncentrality m Ω μ (k.val + 1) r₁) =
            fun r₁ : ℝ ↦ Real.toNNReal (2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 /
              ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2))) from rfl]
        fun_prop
      exact ((Measure.measurable_map (fun u : ℝ ↦ c * u) (by fun_prop)).comp
        (TauCeti.Probability.measurable_noncentralChiSquaredMeasure.comp
          (measurable_const.prodMk hmeas_l))).aemeasurable
    rw [Measure.charFun_bind _ hK_meas]
    have hcf_inner :
        (fun r₁ : ℝ ↦
          charFun ((TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
            (portNoncentrality m Ω μ (k.val + 1) r₁)).map (fun u : ℝ ↦ c * u)) t) =
          fun r₁ : ℝ ↦
            (1 - 2 * Complex.I * ((c * t : ℝ) : ℂ)) ^ (-(m : ℂ)) *
              Complex.exp
                ((((portNoncentrality m Ω μ (k.val + 1) r₁ : ℝ) : ℂ) *
                  Complex.I * ((c * t : ℝ) : ℂ)) / (1 - 2 * Complex.I * ((c * t : ℝ) : ℂ))) := by
      ext r₁
      rw [show (fun u : ℝ ↦ c * u) = (c * ·) from rfl, charFun_map_mul,
        TauCeti.Probability.charFun_noncentralChiSquaredMeasure (by linarith)]
      congr 2
      push_cast
      ring
    rw [hcf_inner, integral_const_mul]
    let d : ℝ := (μ (k.val + 1)) ^ 2 * (Ω (k.val + 1)) ^ 2 / (Ω 1) ^ 2
    let w : ℂ := 1 - 2 * Complex.I * ((c * t : ℝ) : ℂ)
    let z : ℂ := ((d * t : ℝ) : ℂ) * Complex.I / w
    have hw_re : w.re = 1 := by
      dsimp [w]
      simp
    have hw_ne : w ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      rw [hw_re] at this
      norm_num at this
    have hz_nonpos : z.re ≤ 0 := by
      let s : ℝ := 2 * (c * t)
      have hw_eq : w = (1 : ℂ) - (s : ℂ) * Complex.I := by
        dsimp [w, s]
        push_cast
        ring
      have hdiv :
          z = (((-(d * t * s) : ℝ) : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I) /
            ((1 + s ^ 2 : ℝ) : ℂ) := by
        dsimp [z]
        rw [hw_eq]
        have hden : ((1 : ℂ) - (s : ℂ) * Complex.I) * ((1 : ℂ) + (s : ℂ) * Complex.I) =
            ((1 + s ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
        have h1s_ne : (1 : ℂ) + (s : ℂ) * Complex.I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h
          simp at this
        calc
          ((d * t : ℝ) : ℂ) * Complex.I / ((1 : ℂ) - (s : ℂ) * Complex.I)
            = (((d * t : ℝ) : ℂ) * Complex.I * ((1 : ℂ) + (s : ℂ) * Complex.I)) /
                (((1 : ℂ) - (s : ℂ) * Complex.I) * ((1 : ℂ) + (s : ℂ) * Complex.I)) :=
              (mul_div_mul_right _ _ h1s_ne).symm
          _ = (((-(d * t * s) : ℝ) : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I) /
                ((1 + s ^ 2 : ℝ) : ℂ) := by
              rw [hden]
              congr 1
              push_cast
              ring_nf
              rw [Complex.I_sq]
              ring
      have hre : z.re = -(d * t * s) / (1 + s ^ 2) := by
        rw [hdiv, Complex.div_ofReal_re]
        simp
      rw [hre]
      have hnum_nonneg : 0 ≤ d * t * s := by
        dsimp [d, s, c, portScaleCoeff]
        have hprod :
            ((μ (k.val + 1)) ^ 2 * (Ω (k.val + 1)) ^ 2 / (Ω 1) ^ 2) * t *
              (2 * ((Ω (k.val + 1)) ^ 2 * (1 - (μ (k.val + 1)) ^ 2) / (2 * m) * t)) =
            ((μ (k.val + 1)) ^ 2 * (1 - (μ (k.val + 1)) ^ 2) * (Ω (k.val + 1)) ^ 4 /
              (m * (Ω 1) ^ 2)) * t ^ 2 := by
          ring
        rw [hprod]
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
          (sub_pos.mpr (hμ _ hk_mem)).le) (by positivity)) (by positivity)) (sq_nonneg t)
      have hden_pos : 0 < 1 + s ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum_nonneg) hden_pos.le
    have hint_eq :
        (fun r₁ : ℝ ↦
          Complex.exp
            ((((portNoncentrality m Ω μ (k.val + 1) r₁ : ℝ) : ℂ) *
              Complex.I * ((c * t : ℝ) : ℂ)) / w)) =
          fun r₁ : ℝ ↦ Complex.exp (z * ((r₁ ^ 2 : ℝ) : ℂ)) := by
      ext r₁
      congr 1
      have hnn :
          0 ≤ 2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)) :=
        div_nonneg (by positivity)
          (mul_pos (sq_pos_of_pos hΩ₁) (sub_pos.mpr (hμ _ hk_mem))).le
      have hl_val :
          (portNoncentrality m Ω μ (k.val + 1) r₁ : ℝ) =
            2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)) := by
        rw [portNoncentrality_def, Real.coe_toNNReal _ hnn]
      have hl_prod :
          (portNoncentrality m Ω μ (k.val + 1) r₁ : ℝ) * (c * t) = d * t * r₁ ^ 2 := by
        rw [hl_val]
        dsimp [c, d, portScaleCoeff]
        have hm_ne : m ≠ 0 := hm.ne'
        have hΩ1_ne : Ω 1 ≠ 0 := hΩ₁.ne'
        have hμ_ne : 1 - (μ (k.val + 1)) ^ 2 ≠ 0 := (sub_pos.mpr (hμ _ hk_mem)).ne'
        field_simp
      dsimp [z]
      rw [show (((portNoncentrality m Ω μ (k.val + 1) r₁ : ℝ) : ℂ) * Complex.I *
            ((c * t : ℝ) : ℂ)) / w =
          (((portNoncentrality m Ω μ (k.val + 1) r₁ : ℝ) * (c * t) : ℝ) : ℂ) *
            Complex.I / w by push_cast; ring,
        hl_prod]
      push_cast
      ring
    rw [hint_eq]
    have hmap_sq_int :
        (∫ r₁ : ℝ, Complex.exp (z * ((r₁ ^ 2 : ℝ) : ℂ))
          ∂TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)) =
          ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂gammaMeasure m (m / (Ω 1) ^ 2) := by
      rw [← TauCeti.Probability.nakagamiMeasure_map_sq hm (sq_pos_of_pos hΩ₁)]
      have hsq_meas :
          AEMeasurable (fun r₁ : ℝ ↦ r₁ ^ 2)
            (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)) :=
        (by fun_prop : Measurable fun r₁ : ℝ ↦ r₁ ^ 2).aemeasurable
      have hexp_aesm :
          AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)))
            ((TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)).map (fun r₁ : ℝ ↦ r₁ ^ 2)) :=
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (z * (x : ℂ))).aestronglyMeasurable
      exact (integral_map hsq_meas hexp_aesm).symm
    rw [hmap_sq_int]
    have hmΩ1 : 0 < m / (Ω 1) ^ 2 := div_pos hm (sq_pos_of_pos hΩ₁)
    have hz_lt : z.re < m / (Ω 1) ^ 2 := hz_nonpos.trans_lt hmΩ1
    have hmgf :
        (∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂gammaMeasure m (m / (Ω 1) ^ 2)) =
          (1 - z / ((m / (Ω 1) ^ 2 : ℝ) : ℂ)) ^ (-(m : ℂ)) := by
      simpa [ProbabilityTheory.complexMGF] using
        TauCeti.Probability.complexMGF_id_gammaMeasure hm hmΩ1 hz_lt
    rw [hmgf]
    let y : ℂ := 1 - z / ((m / (Ω 1) ^ 2 : ℝ) : ℂ)
    have hy_re : 0 < y.re := by
      have hdiv_re : (z / ((m / (Ω 1) ^ 2 : ℝ) : ℂ)).re = z.re / (m / (Ω 1) ^ 2) :=
        Complex.div_ofReal_re z (m / (Ω 1) ^ 2)
      have hle0 : (z / ((m / (Ω 1) ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
        rw [hdiv_re]
        exact div_nonpos_of_nonpos_of_nonneg hz_nonpos hmΩ1.le
      dsimp [y]
      linarith
    have hw_pos_re : 0 < w.re := by
      rw [hw_re]
      exact zero_lt_one
    rw [← TauCeti.mul_cpow_of_re_pos hw_pos_re hy_re (-(m : ℂ))]
    have hprod_id :
        w * y = 1 - Complex.I * (t : ℂ) / ((m / (Ω (k.val + 1)) ^ 2 : ℝ) : ℂ) := by
      let Ωk : ℝ := Ω (k.val + 1)
      let μk : ℝ := μ (k.val + 1)
      change (1 - 2 * Complex.I * ((Ωk ^ 2 * (1 - μk ^ 2) / (2 * m) * t : ℝ) : ℂ)) *
          (1 - (((μk ^ 2 * Ωk ^ 2 / (Ω 1) ^ 2 * t : ℝ) : ℂ) * Complex.I /
            (1 - 2 * Complex.I * ((Ωk ^ 2 * (1 - μk ^ 2) / (2 * m) * t : ℝ) : ℂ))) /
            ((m / (Ω 1) ^ 2 : ℝ) : ℂ)) =
        1 - Complex.I * (t : ℂ) / ((m / Ωk ^ 2 : ℝ) : ℂ)
      have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have hΩ1_ne : ((Ω 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ₁.ne'
      have hΩk_ne : (Ωk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΩ _ hk_mem).ne'
      have hμ_ne : (1 : ℂ) - (μk : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (sub_pos.mpr (hμ _ hk_mem)).ne'
      have hw_ne' :
          (1 : ℂ) - 2 * Complex.I * ((Ωk ^ 2 * (1 - μk ^ 2) / (2 * m) * t : ℝ) : ℂ) ≠ 0 := hw_ne
      calc
        (1 - 2 * Complex.I * ((Ωk ^ 2 * (1 - μk ^ 2) / (2 * m) * t : ℝ) : ℂ)) *
            (1 - (((μk ^ 2 * Ωk ^ 2 / (Ω 1) ^ 2 * t : ℝ) : ℂ) * Complex.I /
              (1 - 2 * Complex.I * ((Ωk ^ 2 * (1 - μk ^ 2) / (2 * m) * t : ℝ) : ℂ))) /
              ((m / (Ω 1) ^ 2 : ℝ) : ℂ))
          = (1 - 2 * Complex.I * ((Ωk ^ 2 * (1 - μk ^ 2) / (2 * m) * t : ℝ) : ℂ)) -
              (((μk ^ 2 * Ωk ^ 2 / (Ω 1) ^ 2 * t : ℝ) : ℂ) * Complex.I) /
                ((m / (Ω 1) ^ 2 : ℝ) : ℂ) := by
            rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel₀ _ hw_ne']
        _ = 1 - Complex.I * (t : ℂ) / ((m / Ωk ^ 2 : ℝ) : ℂ) := by
            push_cast
            field_simp [hm_ne, hΩ1_ne, hΩk_ne, hμ_ne]
            ring
    rw [hprod_id, TauCeti.Probability.charFun_gammaMeasure hm (div_pos hm (sq_pos_of_pos hΩk))]

/-- Exact marginal law of the port envelope `r k` at every port `k : Fin N` under
`fasEnvelopeMeasure`: each port marginally follows `nakagamiMeasure m ((Ω (k.val + 1)) ^ 2)`. -/
theorem fasEnvelopeMeasure_map_eval
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (k : Fin N) :
    (fasEnvelopeMeasure N m Ω μ).map (fun r : Fin N → ℝ ↦ r k) =
      TauCeti.Probability.nakagamiMeasure m ((Ω (k.val + 1)) ^ 2) := by
  have := isProbabilityMeasure_fasEnvelopeMeasure (N := N) hm hΩ₁ μ
  have hΩk : 0 < Ω (k.val + 1) := by
    by_cases hk0 : k.val = 0
    · simpa [hk0] using hΩ₁
    · exact hΩ (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)
  have hsq :
      (fasEnvelopeMeasure N m Ω μ).map (fun r : Fin N → ℝ ↦ Real.sqrt (r k ^ 2)) =
        ((fasEnvelopeMeasure N m Ω μ).map (fun r : Fin N → ℝ ↦ r k ^ 2)).map Real.sqrt :=
    (Measure.map_map (by fun_prop : Measurable Real.sqrt) (by fun_prop)).symm
  have hae :
      (fun r : Fin N → ℝ ↦ Real.sqrt (r k ^ 2)) =ᵐ[fasEnvelopeMeasure N m Ω μ]
        fun r : Fin N → ℝ ↦ r k := by
    filter_upwards [ae_pos_fasEnvelopeMeasure hm hΩ hμ] with r hr
    exact Real.sqrt_sq (hr k).le
  rw [← Measure.map_congr hae, hsq, fasEnvelopeMeasure_map_sq_eval hm hΩ₁ hΩ hμ k,
    ← TauCeti.Probability.nakagamiMeasure_of_pos hm (sq_pos_of_pos hΩk)]

/-- Exact marginal law of the port channel power gain `portChannelGain h k = ‖h k‖ ^ 2` at every
port `k : Fin N` under `fasChannelMeasure`. -/
theorem fasChannelMeasure_map_portChannelGain
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (k : Fin N) :
    (fasChannelMeasure N m Ω μ).map (fun h : Fin N → ℂ ↦ portChannelGain h k) =
      gammaMeasure m (m / (Ω (k.val + 1)) ^ 2) := by
  have hmeas_emb : Measurable (fun r : Fin N → ℝ ↦ fun j : Fin N ↦ (r j : ℂ)) :=
    Measurable.of_eval fun j ↦
      Continuous.measurable (Complex.continuous_ofReal.comp (continuous_apply j))
  have hmeas_g : Measurable (fun h : Fin N → ℂ ↦ portChannelGain h k) := by
    simp_rw [portChannelGain_def]
    fun_prop
  rw [fasChannelMeasure_def, Measure.map_map hmeas_g hmeas_emb]
  have hcomp :
      (fun r : Fin N → ℝ ↦ portChannelGain (fun j : Fin N ↦ (r j : ℂ)) k) =
        fun r : Fin N → ℝ ↦ r k ^ 2 := by
    ext r
    simp [portChannelGain_def]
  dsimp only [Function.comp_def]
  rw [hcomp]
  exact fasEnvelopeMeasure_map_sq_eval hm hΩ₁ hΩ hμ k

private theorem integral_rpow_four_nakagamiMeasure {m Ω₁ : ℝ} (hm : 0 < m) (hΩ₁ : 0 < Ω₁) :
    ∫ r₁ : ℝ, r₁ ^ 4 ∂TauCeti.Probability.nakagamiMeasure m (Ω₁ ^ 2) =
      Ω₁ ^ 4 * (m + 1) / m := by
  have hΩ₁_sq : 0 < Ω₁ ^ 2 := sq_pos_of_pos hΩ₁
  rw [TauCeti.Probability.integral_pow_nakagamiMeasure hm hΩ₁_sq 4]
  have hG2 : Real.Gamma (m + ((4 : ℕ) : ℝ) / 2) = (m + 1) * m * Real.Gamma m := by
    have h42 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [h42, show m + 2 = (m + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hm.ne']
    ring
  rw [hG2]
  have hpow : (Ω₁ ^ 2 / m) ^ (((4 : ℕ) : ℝ) / 2) = Ω₁ ^ 4 / m ^ 2 := by
    have h42 : ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
    rw [h42, Real.rpow_natCast]
    ring
  rw [hpow]
  have hm_ne : m ≠ 0 := hm.ne'
  have hG_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  field_simp

/-- Exact cross-moment and covariance of the reference-port power gain `g₀ = |h₀|^2` and secondary
port power gain `g_k = |h_k|^2` (`k ≠ 0`), proving that `(μ (k.val + 1)) ^ 2` equals the exact
power correlation coefficient between ports `0` and `k`. -/
theorem fasChannelMeasure_covariance_portChannelGain_zero
    {N : ℕ} [NeZero N] {m : ℝ} {Ω μ : ℕ → ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    {k : Fin N} (hk0 : k.val ≠ 0) :
    cov[fun h : Fin N → ℂ ↦ portChannelGain h 0,
        fun h : Fin N → ℂ ↦ portChannelGain h k; fasChannelMeasure N m Ω μ] =
      (μ (k.val + 1)) ^ 2 * ((Ω 1) ^ 2 * (Ω (k.val + 1)) ^ 2 / m) ∧
    cov[fun h : Fin N → ℂ ↦ portChannelGain h 0,
        fun h : Fin N → ℂ ↦ portChannelGain h k; fasChannelMeasure N m Ω μ] /
      Real.sqrt
        (Var[fun h : Fin N → ℂ ↦ portChannelGain h 0; fasChannelMeasure N m Ω μ] *
          Var[fun h : Fin N → ℂ ↦ portChannelGain h k; fasChannelMeasure N m Ω μ]) =
      (μ (k.val + 1)) ^ 2 := by
  have hk_mem : k.val + 1 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩
  have hΩk : 0 < Ω (k.val + 1) := hΩ _ hk_mem
  have hc_pos : 0 < portScaleCoeff m Ω μ (k.val + 1) := portScaleCoeff_pos hm hΩk (hμ _ hk_mem)
  have := isProbabilityMeasure_fasEnvelopeMeasure (N := N) hm hΩ₁ μ
  have := isProbabilityMeasure_fasChannelMeasure (N := N) hm hΩ₁ μ
  have := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm (sq_pos_of_pos hΩ₁)
  have : ∀ r₁ (j : Fin N), IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ j) :=
    fun r₁ j ↦ isProbabilityMeasure_portCondEnvMeasure hm.le Ω μ r₁ j
  have hmem_port : ∀ j : Fin N,
      MemLp (fun h : Fin N → ℂ ↦ portChannelGain h j) 2 (fasChannelMeasure N m Ω μ) := by
    intro j
    have hΩj : 0 < Ω (j.val + 1) := by
      by_cases hj0 : j.val = 0
      · simpa [hj0] using hΩ₁
      · exact hΩ (j.val + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
    have hmeas_g : Measurable (fun h : Fin N → ℂ ↦ portChannelGain h j) := by
      simp_rw [portChannelGain_def]
      fun_prop
    have hgamma_mem :
        MemLp id 2 ((fasChannelMeasure N m Ω μ).map (fun h : Fin N → ℂ ↦ portChannelGain h j)) := by
      rw [fasChannelMeasure_map_portChannelGain hm hΩ₁ hΩ hμ j]
      have heq :
          gammaMeasure m (m / (Ω (j.val + 1)) ^ 2) =
            gammaScaleMeasure m ((Ω (j.val + 1)) ^ 2 / m) := by
        rw [gammaScaleMeasure_def, inv_div]
      rw [heq]
      exact memLp_id_gammaScaleMeasure hm (div_pos (sq_pos_of_pos hΩj) hm)
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas_g.aemeasurable).mp hgamma_mem
  have hmem0 := hmem_port 0
  have hmemk := hmem_port k
  have hint_port : ∀ j : Fin N,
      ∫ h : Fin N → ℂ, portChannelGain h j ∂fasChannelMeasure N m Ω μ = (Ω (j.val + 1)) ^ 2 := by
    intro j
    have hΩj : 0 < Ω (j.val + 1) := by
      by_cases hj0 : j.val = 0
      · simpa [hj0] using hΩ₁
      · exact hΩ (j.val + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
    have hmeas_g : Measurable (fun h : Fin N → ℂ ↦ portChannelGain h j) := by
      simp_rw [portChannelGain_def]
      fun_prop
    have hmap_int :
        (∫ h : Fin N → ℂ, portChannelGain h j ∂fasChannelMeasure N m Ω μ) =
          ∫ x : ℝ, x ∂((fasChannelMeasure N m Ω μ).map
            (fun h : Fin N → ℂ ↦ portChannelGain h j)) :=
      (integral_map hmeas_g.aemeasurable aestronglyMeasurable_id).symm
    rw [hmap_int, fasChannelMeasure_map_portChannelGain hm hΩ₁ hΩ hμ j,
      show gammaMeasure m (m / (Ω (j.val + 1)) ^ 2) =
        gammaScaleMeasure m ((Ω (j.val + 1)) ^ 2 / m) by rw [gammaScaleMeasure_def, inv_div],
      integral_id_gammaScaleMeasure hm (div_pos (sq_pos_of_pos hΩj) hm)]
    have hm_ne : m ≠ 0 := hm.ne'
    field_simp
  have hvar_port : ∀ j : Fin N,
      Var[fun h : Fin N → ℂ ↦ portChannelGain h j; fasChannelMeasure N m Ω μ] =
        (Ω (j.val + 1)) ^ 4 / m := by
    intro j
    have hΩj : 0 < Ω (j.val + 1) := by
      by_cases hj0 : j.val = 0
      · simpa [hj0] using hΩ₁
      · exact hΩ (j.val + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
    have hmeas_g : Measurable (fun h : Fin N → ℂ ↦ portChannelGain h j) := by
      simp_rw [portChannelGain_def]
      fun_prop
    have hmap_var :
        Var[fun h : Fin N → ℂ ↦ portChannelGain h j; fasChannelMeasure N m Ω μ] =
          Var[id; (fasChannelMeasure N m Ω μ).map (fun h : Fin N → ℂ ↦ portChannelGain h j)] :=
      (variance_map aemeasurable_id hmeas_g.aemeasurable).symm
    rw [hmap_var, fasChannelMeasure_map_portChannelGain hm hΩ₁ hΩ hμ j,
      show gammaMeasure m (m / (Ω (j.val + 1)) ^ 2) =
        gammaScaleMeasure m ((Ω (j.val + 1)) ^ 2 / m) by rw [gammaScaleMeasure_def, inv_div],
      variance_id_gammaScaleMeasure hm (div_pos (sq_pos_of_pos hΩj) hm)]
    have hm_ne : m ≠ 0 := hm.ne'
    field_simp
  have hmeas_emb : Measurable (fun r : Fin N → ℝ ↦ fun j : Fin N ↦ (r j : ℂ)) :=
    Measurable.of_eval fun j ↦
      Continuous.measurable (Complex.continuous_ofReal.comp (continuous_apply j))
  have hint_prod_int : Integrable
      (fun h : Fin N → ℂ ↦ portChannelGain h 0 * portChannelGain h k)
      (fasChannelMeasure N m Ω μ) := hmem0.integrable_mul hmemk
  have hint_prod :
      (∫ h : Fin N → ℂ, portChannelGain h 0 * portChannelGain h k ∂fasChannelMeasure N m Ω μ) =
        (Ω 1) ^ 2 * (Ω (k.val + 1)) ^ 2 +
          (μ (k.val + 1)) ^ 2 * ((Ω 1) ^ 2 * (Ω (k.val + 1)) ^ 2 / m) := by
    have hmap_prod :
        (∫ h : Fin N → ℂ, portChannelGain h 0 * portChannelGain h k ∂fasChannelMeasure N m Ω μ) =
          ∫ r : Fin N → ℝ, r 0 ^ 2 * r k ^ 2 ∂fasEnvelopeMeasure N m Ω μ := by
      have hmeas_p :
          AEStronglyMeasurable (fun h : Fin N → ℂ ↦ portChannelGain h 0 * portChannelGain h k)
            (fasChannelMeasure N m Ω μ) := by
        have h : Measurable (fun h : Fin N → ℂ ↦ portChannelGain h 0 * portChannelGain h k) := by
          simp_rw [portChannelGain_def]
          fun_prop
        exact h.aestronglyMeasurable
      rw [fasChannelMeasure_def] at hmeas_p ⊢
      rw [integral_map hmeas_emb.aemeasurable hmeas_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      simp [portChannelGain_def]
    have hint_env :
        Integrable (fun r : Fin N → ℝ ↦ r 0 ^ 2 * r k ^ 2) (fasEnvelopeMeasure N m Ω μ) := by
      rw [fasChannelMeasure_def] at hint_prod_int
      have haesm :
          AEStronglyMeasurable (fun h : Fin N → ℂ ↦ portChannelGain h 0 * portChannelGain h k)
            ((fasEnvelopeMeasure N m Ω μ).map (fun r j ↦ (r j : ℂ))) := by
        have h : Measurable (fun h : Fin N → ℂ ↦ portChannelGain h 0 * portChannelGain h k) := by
          simp_rw [portChannelGain_def]
          fun_prop
        exact h.aestronglyMeasurable
      have h1 := (integrable_map_measure haesm hmeas_emb.aemeasurable).mp hint_prod_int
      have h1' :
          Integrable (fun r : Fin N → ℝ ↦ r 0 ^ 2 * r k ^ 2) (fasEnvelopeMeasure N m Ω μ) := by
        simpa [Function.comp_def, portChannelGain_def, Complex.norm_real, sq_abs] using h1
      exact h1'
    rw [hmap_prod, fasEnvelopeMeasure_def,
      Measure.integral_bind (measurable_pi_portCondEnvMeasure hm.le Ω μ).aemeasurable hint_env]
    have hinner : ∀ r₁ : ℝ,
        (∫ r : Fin N → ℝ, r 0 ^ 2 * r k ^ 2 ∂Measure.pi (portCondEnvMeasure N m Ω μ r₁)) =
          r₁ ^ 2 *
            ((Ω (k.val + 1)) ^ 2 * (1 - (μ (k.val + 1)) ^ 2) +
              (μ (k.val + 1)) ^ 2 * (Ω (k.val + 1)) ^ 2 / (Ω 1) ^ 2 * r₁ ^ 2) := by
      intro r₁
      have : ∀ j : Fin N, IsProbabilityMeasure (portCondEnvMeasure N m Ω μ r₁ j) :=
        fun j ↦ isProbabilityMeasure_portCondEnvMeasure hm.le Ω μ r₁ j
      have hmp0 := MeasureTheory.measurePreserving_eval (portCondEnvMeasure N m Ω μ r₁) 0
      have hmpk := MeasureTheory.measurePreserving_eval (portCondEnvMeasure N m Ω μ r₁) k
      have hae0 : (fun r : Fin N → ℝ ↦ r 0) =ᵐ[Measure.pi (portCondEnvMeasure N m Ω μ r₁)]
          fun _ ↦ r₁ := by
        change ∀ᵐ r ∂Measure.pi (portCondEnvMeasure N m Ω μ r₁), r 0 = r₁
        rw [ae_iff]
        have hnull : NullMeasurableSet {x : ℝ | x ≠ r₁} (portCondEnvMeasure N m Ω μ r₁ 0) :=
          (measurableSet_singleton r₁).compl.nullMeasurableSet
        change (Measure.pi (portCondEnvMeasure N m Ω μ r₁))
            (Function.eval (0 : Fin N) ⁻¹' {x : ℝ | x ≠ r₁}) = 0
        rw [hmp0.measure_preimage hnull, portCondEnvMeasure_def]
        simp
      have hcongr_ae :
          (fun r : Fin N → ℝ ↦ r 0 ^ 2 * r k ^ 2) =ᵐ[Measure.pi (portCondEnvMeasure N m Ω μ r₁)]
            fun r : Fin N → ℝ ↦ r₁ ^ 2 * r k ^ 2 := by
        filter_upwards [hae0] with r hr
        rw [hr]
      rw [integral_congr_ae hcongr_ae, integral_const_mul]
      have hmk :
          (∫ r : Fin N → ℝ, r k ^ 2 ∂Measure.pi (portCondEnvMeasure N m Ω μ r₁)) =
            ∫ u : ℝ, u ^ 2 ∂portCondEnvMeasure N m Ω μ r₁ k :=
        (integral_map hmpk.aemeasurable
          (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2).aestronglyMeasurable).symm.trans (by
          rw [hmpk.map_eq])
      rw [hmk, portCondEnvMeasure_def, ite_eq_right hk0]
      let l : ℝ≥0 := portNoncentrality m Ω μ (k.val + 1) r₁
      have hnc :
          (∫ u : ℝ, (Real.sqrt (portScaleCoeff m Ω μ (k.val + 1) * u)) ^ 2
            ∂TauCeti.Probability.noncentralChiSquaredMeasure (2 * m) l) =
            portScaleCoeff m Ω μ (k.val + 1) * (2 * m + (l : ℝ)) := by
        have hae_nc :
            (fun u : ℝ ↦ (Real.sqrt (portScaleCoeff m Ω μ (k.val + 1) * u)) ^ 2) =ᵐ[
              TauCeti.Probability.noncentralChiSquaredMeasure (2 * m) l]
              fun u : ℝ ↦ portScaleCoeff m Ω μ (k.val + 1) * u := by
          filter_upwards [TauCeti.Probability.ae_nonneg_noncentralChiSquaredMeasure (2 * m) l]
            with u hu
          exact Real.sq_sqrt (mul_nonneg hc_pos.le hu)
        rw [integral_congr_ae hae_nc, integral_const_mul,
          TauCeti.Probability.integral_id_noncentralChiSquaredMeasure (by linarith)]
      rw [integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable (fun u : ℝ ↦ u ^ 2) _),
        hnc]
      congr 1
      have hnn :
          0 ≤ 2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)) :=
        div_nonneg (by positivity)
          (mul_pos (sq_pos_of_pos hΩ₁) (sub_pos.mpr (hμ _ hk_mem))).le
      have hl_val : (l : ℝ) =
          2 * m * (μ (k.val + 1)) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)) := by
        dsimp [l, portNoncentrality]
        exact Real.coe_toNNReal _ hnn
      rw [hl_val, portScaleCoeff_def]
      have hm_ne : m ≠ 0 := hm.ne'
      have hΩ1_ne : Ω 1 ≠ 0 := hΩ₁.ne'
      have hμ_ne : 1 - (μ (k.val + 1)) ^ 2 ≠ 0 := (sub_pos.mpr (hμ _ hk_mem)).ne'
      field_simp
    simp_rw [hinner]
    let A : ℝ := (Ω (k.val + 1)) ^ 2 * (1 - (μ (k.val + 1)) ^ 2)
    let B : ℝ := (μ (k.val + 1)) ^ 2 * (Ω (k.val + 1)) ^ 2 / (Ω 1) ^ 2
    have hsplit :
        (fun r₁ : ℝ ↦ r₁ ^ 2 * (A + B * r₁ ^ 2)) = fun r₁ : ℝ ↦ A * r₁ ^ 2 + B * r₁ ^ 4 := by
      ext r₁
      ring
    have hint2 : Integrable (fun r₁ : ℝ ↦ A * r₁ ^ 2)
        (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)) :=
      (TauCeti.Probability.integrable_pow_nakagamiMeasure m ((Ω 1) ^ 2) 2).const_mul A
    have hint4 : Integrable (fun r₁ : ℝ ↦ B * r₁ ^ 4)
        (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)) :=
      (TauCeti.Probability.integrable_pow_nakagamiMeasure m ((Ω 1) ^ 2) 4).const_mul B
    rw [hsplit, integral_add hint2 hint4, integral_const_mul, integral_const_mul,
      TauCeti.Probability.integral_sq_nakagamiMeasure hm (sq_pos_of_pos hΩ₁),
      integral_rpow_four_nakagamiMeasure hm hΩ₁]
    dsimp [A, B]
    have hm_ne : m ≠ 0 := hm.ne'
    have hΩ1_ne : Ω 1 ≠ 0 := hΩ₁.ne'
    field_simp
    ring
  have hcov :
      cov[fun h : Fin N → ℂ ↦ portChannelGain h 0,
          fun h : Fin N → ℂ ↦ portChannelGain h k; fasChannelMeasure N m Ω μ] =
        (μ (k.val + 1)) ^ 2 * ((Ω 1) ^ 2 * (Ω (k.val + 1)) ^ 2 / m) := by
    rw [ProbabilityTheory.covariance_eq_sub hmem0 hmemk]
    change
        (∫ h : Fin N → ℂ, portChannelGain h 0 * portChannelGain h k
          ∂fasChannelMeasure N m Ω μ) -
        (∫ h : Fin N → ℂ, portChannelGain h 0 ∂fasChannelMeasure N m Ω μ) *
          (∫ h : Fin N → ℂ, portChannelGain h k ∂fasChannelMeasure N m Ω μ) = _
    rw [hint_prod, hint_port 0, hint_port k]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
    ring
  refine ⟨hcov, ?_⟩
  rw [hcov, hvar_port 0, hvar_port k]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
  have hsq_eq :
      (Ω 1) ^ 4 / m * ((Ω (k.val + 1)) ^ 4 / m) =
        ((Ω 1) ^ 2 * (Ω (k.val + 1)) ^ 2 / m) ^ 2 := by
    ring
  rw [hsq_eq, Real.sqrt_sq (by positivity)]
  have hm_ne : m ≠ 0 := hm.ne'
  have hΩ1_ne : Ω 1 ≠ 0 := hΩ₁.ne'
  have hΩk_ne : Ω (k.val + 1) ≠ 0 := hΩk.ne'
  field_simp

end Papers.arxiv_2309_08423
