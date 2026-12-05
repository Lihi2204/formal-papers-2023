module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Nikolaos Pappas, Tony Q. S.
   Quek, Martin Haenggi, "Analysis of the Age of Information in Age-Threshold Slotted ALOHA",
   arXiv:2306.09787 (v1), https://arxiv.org/abs/2306.09787. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09787.GilPelaez
public import Papers.arxiv_2306_09787.PoissonMoments
public import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# SINR Meta Distribution, Theorem 1, and Corollary 1 in Age-Threshold Slotted ALOHA

Formalizes Section III-B (Theorem 1, SINR meta distribution, and Corollary 1 including extreme
regimes `A = 0` and `A \gg 1`) and Appendix C (Eqs. 43–46) of Howard H. Yang, Nikolaos Pappas,
Tony Q. S. Quek, and Martin Haenggi, *Analysis of the Age of Information in Age-Threshold Slotted
ALOHA*, `arXiv:2306.09787v1`, using only standard Lean axioms.

## Source correspondence (`WiOpt.2023-v1.tex`, `arXiv:2306.09787v1`)

- Section III-B, Theorem 1 (`\label{thm:CDF_ServRt}`, Eq. 12 `\label{equ:Meta_Grl}`, Eq. 13)
  and Appendix C (`\label{apx:CDF_ServRt}`, Eqs. 43–46 `\label{equ:MY_moment}`):
  `poisson_pgfl_laplaceFunctional`,
  `serviceRateMoment_eq_of_radial_integral`, `serviceRateCDFRHS`, `sinrMetaDistribution`,
  `theorem1_serviceRateCDF_eq_gilPelaez`, `theorem1_tendsto_symm_markedPPPServiceRate`,
  `theorem1_markedPPPServiceRate_cdf_midpoint`, `theorem1_markedPPPServiceRate_cdf`, and
  `theorem1_ge_cdf_ne_gilPelaezLimit`.
- Section III-B, Corollary 1 (Eqs. 14–19 `\label{equ:CovProb}`): `interferenceLimitedSuccessProb`,
  `corollary1_covProb_from_first_moment`, `conditionalActiveProb_sub_tangent_eq`,
  `conditionalActiveProb_ge_tangent`, `convexOn_Ici_conditionalActiveProb`,
  `corollary1_jensen_activeProb_ge`, `corollary1_covProb_le_jensen_approx`,
  `covProb_zero_threshold`, `covProb_large_threshold_fixedPoint_iff`,
  `corollary1_markedPPP_covProb_tendsto`, `corollary1_markedPPP_covProb_le_jensen`,
  `corollary1_markedPPP_covProb_zero_threshold`, and `exists_metaDistribution_witness`.

## Formalization note

In Eq. (12), the first line prints `F(u) = \mathbb{P}(\mu_0^\Phi \ge u)`
while calling `F(u)` the cumulative distribution function (CDF) of `\mu_0^\Phi`; line 382
("The CCDF of `\mu_0^\Phi`, `1 - F(u)`, is commonly known as the SINR meta distribution") and
Appendix C Eq. (46) (`F(u) = \mathbb{P}(\mu_0^\Phi < u)`) confirm that `F(u)` is the strict CDF
`\mathbb{P}(\mu_0^\Phi < u)`. `theorem1_ge_cdf_ne_gilPelaezLimit` proves a concrete counterexample
showing that `\mathbb{P}(\mu_0^\Phi \ge u) = 0 \ne 1` while the symmetric Gil-Pelaez limit is `1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_09787

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Section III-B & Appendix C: Theorem 1 Analytical Framework (Eqs. 12–13, 43–46) -/

/-- Probability generating functional (Laplace functional) of a homogeneous Poisson point process
`Λ.poissonLaw`: `\mathbb{E}[\exp(-\int f \, d\Phi)] = \exp(-\int (1 - e^{-f(x)}) \, d\Lambda(x))`
used in step `(a)` of Appendix C (Eq. 43). -/
theorem poisson_pgfl_laplaceFunctional {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {f : X → ℝ≥0∞} (hf : Measurable f) :
    Λ.poissonLaw.laplaceFunctional id f =
      ENNReal.expNeg (∫⁻ x, (1 - ENNReal.expNeg (f x)) ∂Λ) :=
  Measure.laplaceFunctional_poissonLaw Λ hf

/-- Appendix C Eq. (45): the radial-integral expression for the `m`-th
moment `\mathbb{E}[(\mu_0^\Phi)^m]` equals the closed-form Beta/reflection formula
`serviceRateMoment lam r α θ ρ A η F m`. -/
theorem serviceRateMoment_eq_of_radial_integral (lam r : ℝ) {α : ℝ} (hα : 2 < α)
    (θ ρ A η : ℝ) (F : Measure ℝ) (m : ℕ) :
    Real.exp (-(m : ℝ) * θ * r ^ α / ρ -
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) *
        ∑ k ∈ Finset.Icc 1 m,
          (m.choose k : ℝ) * ((-1 : ℝ) ^ (k + 1) *
            ∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-(k : ℝ))) *
            activeProbMoment A η F k) =
      serviceRateMoment lam r α θ ρ A η F m := by
  have hsum : (∑ k ∈ Finset.Icc 1 m,
      (m.choose k : ℝ) * ((-1 : ℝ) ^ (k + 1) *
        ∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-(k : ℝ))) *
        activeProbMoment A η F k) =
    omegaDelta (pathLossRatio α) * ∑ k ∈ Finset.Icc 1 m,
      (m.choose k : ℝ) * Ring.choose (pathLossRatio α - 1) (k - 1) *
        activeProbMoment A η F k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [radial_beta_integral_eq_choose_mul_omegaDelta hα (Finset.mem_Icc.mp hk).1]
    ring
  rw [serviceRateMoment_def, hsum, ← mul_assoc]

/-- Right-hand side of the fixed-point functional equation for the service-rate CDF `F(u)` in
**Theorem 1** (`\label{thm:CDF_ServRt}`, Eq. 12 `\label{equ:Meta_Grl}`, Eq. 13 `\Omega_\delta`):
`\frac{1}{2} - \int_0^\infty \mathrm{Im}\left\{\exp\left(-j\omega \log u - j\omega \frac{\theta
r^\alpha}{\rho} - \lambda \pi r^2 \theta^\delta \Omega_\delta \sum_{k=1}^\infty \binom{j\omega}{k}
\binom{\delta - 1}{k - 1} \int_0^1 \frac{\eta^k dF(s)}{(1 + A \eta s)^k}\right)\right\}
\frac{d\omega}{\pi \omega}`. -/
def serviceRateCDFRHS (lam r α θ ρ A η : ℝ) (F : Measure ℝ) (u : ℝ) : ℝ :=
  1 / 2 - ∫ ω in Ioi (0 : ℝ),
    (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ) -
      Complex.I * (ω : ℂ) * ((θ * r ^ α / ρ : ℝ) : ℂ) -
      ((lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
        ∑' n : ℕ, Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
          ((Ring.choose (pathLossRatio α - 1) n * activeProbMoment A η F (n + 1) : ℝ) : ℂ))).im /
      (Real.pi * ω)

/-- Unfolding identity for `serviceRateCDFRHS`. -/
theorem serviceRateCDFRHS_def (lam r α θ ρ A η : ℝ) (F : Measure ℝ) (u : ℝ) :
    serviceRateCDFRHS lam r α θ ρ A η F u =
      1 / 2 - ∫ ω in Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ) -
          Complex.I * (ω : ℂ) * ((θ * r ^ α / ρ : ℝ) : ℂ) -
          ((lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) *
            omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
            ∑' n : ℕ, Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
              ((Ring.choose (pathLossRatio α - 1) n *
                activeProbMoment A η F (n + 1) : ℝ) : ℂ))).im / (Real.pi * ω) := by rfl

/-- The SINR meta distribution `\bar{F}(u) = 1 - F(u)`, quantifying the fraction of links in the
network achieving SINR above `\theta` with conditional probability at least `u`
(Section III-B, line 382). -/
def sinrMetaDistribution (F_cdf : ℝ → ℝ) (u : ℝ) : ℝ :=
  1 - F_cdf u

/-- Unfolding identity for `sinrMetaDistribution`. -/
theorem sinrMetaDistribution_def (F_cdf : ℝ → ℝ) (u : ℝ) :
    sinrMetaDistribution F_cdf u = 1 - F_cdf u := by rfl

/-- **Theorem 1** (`\label{thm:CDF_ServRt}`, Eq. 12 `\label{equ:Meta_Grl}`, proved via Appendix C
Eqs. 45–46): substituting `serviceRateImagMoment` (`\mathbb{E}[(\mu_0^\Phi)^{j\omega}]`) into the
Gil-Pelaez inversion integral yields `serviceRateCDFRHS lam r α θ ρ A η F u`. -/
theorem theorem1_serviceRateCDF_eq_gilPelaez (lam r α θ ρ A η : ℝ) (F : Measure ℝ) (u : ℝ) :
    1 / 2 - (1 / Real.pi) * ∫ ω in Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
          serviceRateImagMoment lam r α θ ρ A η F ω).im / ω =
      serviceRateCDFRHS lam r α θ ρ A η F u := by
  rw [serviceRateCDFRHS_def, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
  rw [serviceRateImagMoment_def, ← Complex.exp_add]
  have harg : -Complex.I * (ω : ℂ) * (Real.log u : ℂ) +
      (-(Complex.I * (ω : ℂ)) * ((θ * r ^ α / ρ : ℝ) : ℂ) -
        ((lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
          ∑' n : ℕ, Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
            ((Ring.choose (pathLossRatio α - 1) n * activeProbMoment A η F (n + 1) : ℝ) : ℂ)) =
      -Complex.I * (ω : ℂ) * (Real.log u : ℂ) -
        Complex.I * (ω : ℂ) * ((θ * r ^ α / ρ : ℝ) : ℂ) -
        ((lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
          ∑' n : ℕ, Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
            ((Ring.choose (pathLossRatio α - 1) n * activeProbMoment A η F (n + 1) : ℝ) : ℂ) := by
    ring
  rw [harg]
  ring

/-! ### 2. Genuine Marked-PPP Theorem 1 (Eqs. 12 & 46) and Eq. (12) Formalization Note -/

private lemma sigmaFinite_ofReal_smul_volume_meta (lam : ℝ) :
    SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨⟨{ set := spanningSets volume
      set_mem := fun _ ↦ mem_univ _
      finite := fun n ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top volume n)
      spanning := iUnion_spanningSets volume }⟩⟩

private lemma measurable_conditionalActiveProb_meta (A η : ℝ) :
    Measurable (conditionalActiveProb A η) := by
  rw [show conditionalActiveProb A η = fun s ↦ η / (1 + A * η * s) from
    funext (conditionalActiveProb_def A η)]
  exact measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))

private lemma ae_pos_markedPPPServiceRate_of_ae_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hF_le : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ 1)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    ∀ᵐ ω ∂P, 0 < markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) := by
  let _ := sigmaFinite_ofReal_smul_volume_meta lam
  let a := conditionalActiveProb A η
  have ha_meas : Measurable a := measurable_conditionalActiveProb_meta A η
  have hC_lt := lintegral_neg_log_interfererFactor_lt_top_of_le_one hα hθ hr zero_le_one le_rfl
  let C : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin 2),
    ENNReal.ofReal (-Real.log (interfererFactor θ r α 1 x))
  have hnorm_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, ‖x‖ ≠ 0 := by
    rw [ae_iff, show {x : EuclideanSpace ℝ (Fin 2) | ¬ ‖x‖ ≠ 0} = {0} from by ext; simp,
      measure_singleton]
  have hfin : ∫⁻ p : EuclideanSpace ℝ (Fin 2) × ℝ, attenuationKernel θ r α a p
      ∂((ENNReal.ofReal lam • volume).prod F) < ⊤ := by
    rw [lintegral_prod_symm _ (measurable_attenuationKernel θ r α ha_meas).aemeasurable]
    have hinner : ∀ᵐ s ∂F,
        (∫⁻ x, attenuationKernel θ r α a (x, s) ∂(ENNReal.ofReal lam • volume)) ≤
          ENNReal.ofReal lam * C := by
      filter_upwards [hF_le] with s ⟨_, hs1⟩
      rw [lintegral_smul_measure, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
      filter_upwards [hnorm_ae] with x hx
      have hpos1 := interfererFactor_pos (α := α) hθ hr le_rfl hx
      have hle : interfererFactor θ r α 1 x ≤ interfererFactor θ r α (a s) x := by
        simp only [interfererFactor_def]
        have hden : 0 < 1 + ‖x‖ ^ α / (θ * r ^ α) := by positivity
        gcongr
      rw [attenuationKernel_def]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hpos1 hle))
    calc
      ∫⁻ s, (∫⁻ x, attenuationKernel θ r α a (x, s) ∂(ENNReal.ofReal lam • volume)) ∂F
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal lam * C ∂F := lintegral_mono_ae hinner
      _ = ENNReal.ofReal lam * C := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_lt
  filter_upwards [hM.ae_lintegral_lt_top (measurable_attenuationKernel θ r α ha_meas) hfin]
    with ω hω
  exact (markedPPPServiceRate_pos_iff θ r α ρ a (M ω)).mpr hω.ne

private lemma cpow_I_mul_im_div_eq {lam r α θ ρ A η : ℝ} (F : Measure ℝ) {u : ℝ} (hu : 0 < u)
    (ω : ℝ) :
    ((u : ℂ) ^ (-Complex.I * (ω : ℂ)) * serviceRateImagMoment lam r α θ ρ A η F ω).im / ω =
      (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
        serviceRateImagMoment lam r α θ ρ A η F ω).im / ω := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le]
  congr 4; ring

/-- **Theorem 1, Symmetric Gil-Pelaez Limit** (`\label{thm:CDF_ServRt}`, Eqs. 12 & 46):
for a marked homogeneous Poisson point process `M` with intensity
`(ENNReal.ofReal lam • volume).prod F` and `a_0^\Phi(s) \le c < 1` almost surely under `F`, the
symmetric Gil-Pelaez truncation of `Z(\omega) = \mu_0^\Phi(\omega)` converges unconditionally
(for every `u > 0`, with no `Ioi 0` integrability assumption) to `(P(Z < u) + P(Z \le u)) / 2`. -/
theorem theorem1_tendsto_symm_markedPPPServiceRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) {c : ℝ} (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    {u : ℝ} (hu : 0 < u) :
    let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
    Tendsto
      (fun R : ℝ ↦
        1 / 2 - (1 / Real.pi) * ∫ ω in Ioo (1 / R) R,
          (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
            serviceRateImagMoment lam r α θ ρ A η F ω).im / ω)
      atTop
      (𝓝 ((P.real {ω | Z ω < u} + P.real {ω | Z ω ≤ u}) / 2)) := by
  intro Z
  let _ := hM.isProbabilityMeasure
  have hZ_meas : Measurable Z :=
    (measurable_markedPPPServiceRate θ r α ρ (measurable_conditionalActiveProb_meta A η)).comp
      hM.measurable
  have hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω := ae_pos_markedPPPServiceRate_of_ae_le_one hr hα hθ
    (hFc.mono fun _ ⟨hs0, hsc⟩ ↦ ⟨hs0, hsc.trans hc1.le⟩) hM
  refine (tendsto_gilPelaez_symm_posRV hZ_meas hZ_pos hu).congr fun R ↦ ?_
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioo fun ω _ ↦ ?_
  rw [integral_markedPPPServiceRate_cpow_I_mul hlam hr hα hθ hA hη0 hc1 hFc hM ω,
    cpow_I_mul_im_div_eq F hu ω]

/-- Specialization of `theorem1_tendsto_symm_markedPPPServiceRate` for `\eta < 1`. -/
theorem theorem1_tendsto_symm_markedPPPServiceRate_of_eta_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    {u : ℝ} (hu : 0 < u) :
    let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
    Tendsto
      (fun R : ℝ ↦
        1 / 2 - (1 / Real.pi) * ∫ ω in Ioo (1 / R) R,
          (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
            serviceRateImagMoment lam r α θ ρ A η F ω).im / ω)
      atTop
      (𝓝 ((P.real {ω | Z ω < u} + P.real {ω | Z ω ≤ u}) / 2)) :=
  theorem1_tendsto_symm_markedPPPServiceRate hlam hr hα hθ hA hη0 hη1
    (hF_nn.mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0 hs⟩) hM hu

/-- **Theorem 1, Midpoint Form** (`\label{thm:CDF_ServRt}`, Eqs. 12 & 46): under `Ioi 0`
integrability of the Gil-Pelaez integrand, the midpoint `(P(Z < u) + P(Z \le u)) / 2` of the
marked-PPP service rate `Z` equals `serviceRateCDFRHS lam r α θ ρ A η F u`. -/
theorem theorem1_markedPPPServiceRate_cdf_midpoint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) {c : ℝ} (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    {u : ℝ} (hu : 0 < u)
    (hInt : IntegrableOn
      (fun ω : ℝ ↦
        (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
          serviceRateImagMoment lam r α θ ρ A η F ω).im / ω)
      (Ioi (0 : ℝ)) volume) :
    let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
    (P.real {ω | Z ω < u} + P.real {ω | Z ω ≤ u}) / 2 =
      serviceRateCDFRHS lam r α θ ρ A η F u := by
  intro Z
  let _ := hM.isProbabilityMeasure
  have hZ_meas : Measurable Z :=
    (measurable_markedPPPServiceRate θ r α ρ (measurable_conditionalActiveProb_meta A η)).comp
      hM.measurable
  have hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω := ae_pos_markedPPPServiceRate_of_ae_le_one hr hα hθ
    (hFc.mono fun _ ⟨hs0, hsc⟩ ↦ ⟨hs0, hsc.trans hc1.le⟩) hM
  have hEq :
      (fun ω : ℝ ↦
        ((u : ℂ) ^ (-Complex.I * (ω : ℂ)) *
          ∫ ω', ((Z ω' : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) ∂P).im / ω) =
        fun ω : ℝ ↦
          (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
            serviceRateImagMoment lam r α θ ρ A η F ω).im / ω := funext fun ω ↦ by
    rw [integral_markedPPPServiceRate_cpow_I_mul hlam hr hα hθ hA hη0 hc1 hFc hM ω,
      cpow_I_mul_im_div_eq F hu ω]
  have hgp := gilPelaez_posRV_eq_midpoint hZ_meas hZ_pos hu (hEq ▸ hInt)
  rw [hEq, theorem1_serviceRateCDF_eq_gilPelaez] at hgp
  exact hgp.symm

/-- **Theorem 1** (`\label{thm:CDF_ServRt}`, Eq. 12 `\label{equ:Meta_Grl}` & Appendix C Eq. 46):
at any continuity point `P {ω | Z ω = u} = 0` (`u > 0`) under `Ioi 0` integrability, the CDF
`P.real {ω | Z ω < u}` and SINR meta distribution `\bar{F}(u) = 1 - P.real {ω | Z ω < u}`
satisfy the fixed-point equation of Theorem 1. -/
theorem theorem1_markedPPPServiceRate_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) {c : ℝ} (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    {u : ℝ} (hu : 0 < u)
    (hzero : P {ω | markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) = u} = 0)
    (hInt : IntegrableOn
      (fun ω : ℝ ↦
        (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
          serviceRateImagMoment lam r α θ ρ A η F ω).im / ω)
      (Ioi (0 : ℝ)) volume) :
    let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
    P.real {ω | Z ω < u} = serviceRateCDFRHS lam r α θ ρ A η F u ∧
      sinrMetaDistribution (fun v ↦ P.real {ω | Z ω < v}) u =
        1 - serviceRateCDFRHS lam r α θ ρ A η F u := by
  intro Z
  let _ := hM.isProbabilityMeasure
  have hmid := theorem1_markedPPPServiceRate_cdf_midpoint (ρ := ρ) hlam hr hα hθ hA hη0 hc1 hFc hM
    hu hInt
  dsimp only at hmid
  have hZ_meas : Measurable Z :=
    (measurable_markedPPPServiceRate θ r α ρ (measurable_conditionalActiveProb_meta A η)).comp
      hM.measurable
  have hle_eq : P.real {ω | Z ω ≤ u} = P.real {ω | Z ω < u} := by
    have hdisj : Disjoint {ω | Z ω < u} {ω | Z ω = u} :=
      Set.disjoint_left.mpr fun ω hlt heq ↦ ne_of_lt hlt heq
    have hunion : {ω | Z ω ≤ u} = {ω | Z ω < u} ∪ {ω | Z ω = u} := by
      ext ω; exact le_iff_lt_or_eq (a := Z ω) (b := u)
    have hmeq : MeasurableSet {ω | Z ω = u} := hZ_meas (measurableSet_singleton u)
    have hzero' : P.real {ω | Z ω = u} = 0 := by
      rw [measureReal_def, show P {ω | Z ω = u} = 0 from hzero, ENNReal.toReal_zero]
    rw [hunion, measureReal_union hdisj hmeq, hzero', add_zero]
  have hlt : P.real {ω | Z ω < u} = serviceRateCDFRHS lam r α θ ρ A η F u := by
    rw [hle_eq] at hmid; linarith
  exact ⟨hlt, by rw [sinrMetaDistribution_def, hlt]⟩

/-- Specialization of `theorem1_markedPPPServiceRate_cdf` for `\eta < 1`. -/
theorem theorem1_markedPPPServiceRate_cdf_of_eta_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    {u : ℝ} (hu : 0 < u)
    (hzero : P {ω | markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) = u} = 0)
    (hInt : IntegrableOn
      (fun ω : ℝ ↦
        (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
          serviceRateImagMoment lam r α θ ρ A η F ω).im / ω)
      (Ioi (0 : ℝ)) volume) :
    let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
    P.real {ω | Z ω < u} = serviceRateCDFRHS lam r α θ ρ A η F u ∧
      sinrMetaDistribution (fun v ↦ P.real {ω | Z ω < v}) u =
        1 - serviceRateCDFRHS lam r α θ ρ A η F u :=
  theorem1_markedPPPServiceRate_cdf hlam hr hα hθ hA hη0 hη1
    (hF_nn.mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0 hs⟩) hM hu hzero hInt

/-- Fixed-point **Theorem 1** (`\label{thm:CDF_ServRt}`, Eqs. 12 & 46): when the marked-PPP
service rate `Z` is self-consistent (`HasLaw Z F P`), `F` automatically has nonnegative support
(`∀ᵐ s ∂F, 0 ≤ s`), so `F.real (Iio u) = serviceRateCDFRHS lam r α θ ρ A η F u`. -/
theorem theorem1_markedPPPServiceRate_cdf_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    (hLaw : HasLaw (fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)) F P)
    {u : ℝ} (hu : 0 < u) (hzero : F {u} = 0)
    (hInt : IntegrableOn
      (fun ω : ℝ ↦
        (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
          serviceRateImagMoment lam r α θ ρ A η F ω).im / ω)
      (Ioi (0 : ℝ)) volume) :
    F.real (Iio u) = serviceRateCDFRHS lam r α θ ρ A η F u ∧
      sinrMetaDistribution (fun v ↦ F.real (Iio v)) u =
        1 - serviceRateCDFRHS lam r α θ ρ A η F u := by
  let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
  have hF_nn' : ∀ᵐ s ∂F, 0 ≤ s := by
    rw [← hLaw.map_eq, ae_map_iff hLaw.aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall fun ω ↦ markedPPPServiceRate_nonneg _ _ _ _ _ _
  have hzero_P : P {ω | Z ω = u} = 0 := by
    rw [hLaw.measure_eq (measurableSet_singleton u)]
    exact hzero
  have hmain := theorem1_markedPPPServiceRate_cdf_of_eta_lt_one hlam hr hα hθ hA hη0 hη1
    hF_nn' hM hu hzero_P hInt
  have hFu : F.real (Iio u) = P.real {ω | Z ω < u} :=
    (hLaw.measureReal_eq measurableSet_Iio).symm
  have hsinr : sinrMetaDistribution (fun v ↦ F.real (Iio v)) u =
      sinrMetaDistribution (fun v ↦ P.real {ω | Z ω < v}) u := by
    simp only [sinrMetaDistribution_def, hFu]
  exact ⟨hFu ▸ hmain.1, hsinr ▸ hmain.2⟩

/-- Counterexample on `exists_markedPPP_witness` (`\lambda = 1, r = 1, \alpha = 4, \theta = 1,
\rho = 1, A = 1, \eta = 1/2, F = \delta_{1/2}, u = 1`): almost surely `Z(\omega) \le \exp(-1) < 1`,
so `P.real {ω | 1 ≤ Z ω} = 0`, whereas the symmetric Gil-Pelaez limit of Eq. (12)/(46) equals
`(P(Z < 1) + P(Z \le 1)) / 2 = 1`, proving `P.real {ω | 1 ≤ Z ω} ≠ 1`. -/
theorem theorem1_ge_cdf_ne_gilPelaezLimit :
    let lam : ℝ := 1
    let r : ℝ := 1
    let α : ℝ := 4
    let θ : ℝ := 1
    let ρ : ℝ := 1
    let A : ℝ := 1
    let η : ℝ := 1 / 2
    let F : Measure ℝ := Measure.dirac (1 / 2)
    let u : ℝ := 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F) ∧
      P.real {ω | u ≤ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)} = 0 ∧
      Tendsto
        (fun R : ℝ ↦
          1 / 2 - (1 / Real.pi) * ∫ ω in Ioo (1 / R) R,
            (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log u : ℂ)) *
              serviceRateImagMoment lam r α θ ρ A η F ω).im / ω)
        atTop (𝓝 1) ∧
      P.real {ω | u ≤ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)} ≠ 1 := by
  intro lam r α θ ρ A η F u
  have _ : IsProbabilityMeasure F := Measure.dirac.isProbabilityMeasure
  obtain ⟨Ω, _, P, _, M, hM⟩ := exists_markedPPP_witness lam F
  let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := by
    rw [show F = Measure.dirac (1 / 2) from rfl, ae_dirac_eq, Filter.eventually_pure]
    norm_num
  have hlim := theorem1_tendsto_symm_markedPPPServiceRate_of_eta_lt_one (lam := lam) (r := r)
    (α := α) (θ := θ) (ρ := ρ) (A := A) (η := η) (F := F) (u := u)
    zero_le_one zero_lt_one (by norm_num) zero_lt_one zero_le_one
    (by norm_num) (by norm_num) hF_nn hM zero_lt_one
  dsimp only at hlim
  have hZ_lt : ∀ ω, Z ω < u := fun ω ↦ by
    have hle := markedPPPServiceRate_le_exp θ r α ρ (conditionalActiveProb A η) (M ω)
    have hexp : Real.exp (-(θ * r ^ α / ρ)) < 1 := by
      rw [Real.exp_lt_one_iff]; simp [θ, r, α, ρ]
    exact lt_of_le_of_lt hle hexp
  have hP_lt1 : P.real {ω | Z ω < u} = 1 := by
    rw [show {ω | Z ω < u} = univ from Set.eq_univ_of_forall hZ_lt, probReal_univ]
  have hP_le1 : P.real {ω | Z ω ≤ u} = 1 := by
    rw [show {ω | Z ω ≤ u} = univ from Set.eq_univ_of_forall fun ω ↦ (hZ_lt ω).le, probReal_univ]
  have hP_ge0 : P.real {ω | u ≤ Z ω} = 0 := by
    rw [show {ω | u ≤ Z ω} =
      ∅ from Set.eq_empty_of_forall_notMem fun ω h ↦ not_le_of_gt (hZ_lt ω) h,
      measureReal_empty]
  rw [hP_lt1, hP_le1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at hlim
  exact ⟨Ω, inferInstance, P, inferInstance, M, hM, hP_ge0, hlim, by rw [hP_ge0]; norm_num⟩

/-! ### 3. Section III-B: Corollary 1 (Transmission Success Probability & Extreme Regimes) -/

/-- The interference-limited transmission success probability `P_s(\theta) = \exp(-\lambda \pi r^2
\theta^\delta \varphi \Omega_\delta)` (Corollary 1, Eq. 14 `\label{equ:CovProb}`). -/
def interferenceLimitedSuccessProb (lam r α θ φ : ℝ) : ℝ :=
  Real.exp (-lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * φ * omegaDelta (pathLossRatio α))

/-- Unfolding identity for `interferenceLimitedSuccessProb`. -/
theorem interferenceLimitedSuccessProb_def (lam r α θ φ : ℝ) :
    interferenceLimitedSuccessProb lam r α θ φ =
      Real.exp (-lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * φ *
        omegaDelta (pathLossRatio α)) := by rfl

/-- **Corollary 1, Eq. (14)**: assigning `m = 1` in Eq. (45)
(`serviceRateMoment`) and taking the interference-limited limit `\rho \to \infty` (`1/\rho \to 0`)
yields `P_s(\theta) = \exp(-\lambda \pi r^2 \theta^\delta \varphi \Omega_\delta)` where
`\varphi = \int_0^1 \frac{\eta dF(u)}{1 + A \eta u}` (Eq. 16 `\label{equ:AveActProb}`). -/
theorem corollary1_covProb_from_first_moment (lam r α θ A η : ℝ) (F : Measure ℝ) :
    Tendsto (fun ρ : ℝ ↦ serviceRateMoment lam r α θ ρ A η F 1) atTop
      (𝓝 (interferenceLimitedSuccessProb lam r α θ (unconditionedActiveProb A η F))) := by
  have h1 : ∀ ρ : ℝ, serviceRateMoment lam r α θ ρ A η F 1 =
      Real.exp (-(1 : ℝ) * θ * r ^ α / ρ -
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) *
          unconditionedActiveProb A η F * omegaDelta (pathLossRatio α)) := fun ρ ↦ by
    rw [serviceRateMoment_one]; congr 1; ring
  simp_rw [h1, interferenceLimitedSuccessProb_def]
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  have hzero : Tendsto (fun ρ : ℝ ↦ -(1 : ℝ) * θ * r ^ α / ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using hzero.sub tendsto_const_nhds

/-- Pointwise tangent-line identity proving convexity of `u \mapsto \frac{\eta}{1 + A \eta u}` on
`[0, \infty)`. -/
theorem conditionalActiveProb_sub_tangent_eq {A η u m : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hu : 0 ≤ u) (hm : 0 ≤ m) :
    conditionalActiveProb A η u -
      (conditionalActiveProb A η m - A * η ^ 2 / (1 + A * η * m) ^ 2 * (u - m)) =
      A ^ 2 * η ^ 3 * (u - m) ^ 2 / ((1 + A * η * u) * (1 + A * η * m) ^ 2) := by
  simp only [conditionalActiveProb_def]
  have hdu : 1 + A * η * u ≠ 0 := by positivity
  have hdm : 1 + A * η * m ≠ 0 := by positivity
  field_simp [hdu, hdm]; ring

/-- Tangent-line lower bound for `u \mapsto \frac{\eta}{1 + A \eta u}` on `[0, \infty)`. -/
theorem conditionalActiveProb_ge_tangent {A η u m : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hu : 0 ≤ u) (hm : 0 ≤ m) :
    conditionalActiveProb A η m - A * η ^ 2 / (1 + A * η * m) ^ 2 * (u - m) ≤
      conditionalActiveProb A η u := by
  rw [← sub_nonneg, conditionalActiveProb_sub_tangent_eq hA hη hu hm]; positivity

/-- The conditional active probability map `u \mapsto \frac{\eta}{1 + A \eta u}` is convex on
`[0, \infty)` for `A \ge 0` and `\eta \ge 0`. -/
theorem convexOn_Ici_conditionalActiveProb {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) :
    ConvexOn ℝ (Ici (0 : ℝ)) (conditionalActiveProb A η) := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hu0 : 0 ≤ u := hu
  have hv0 : 0 ≤ v := hv
  have hdu : 0 < 1 + A * η * u := by positivity
  have hdv : 0 < 1 + A * η * v := by positivity
  have hduv : 0 < 1 + A * η * (a * u + b * v) := by positivity
  have hdiff : a • conditionalActiveProb A η u + b • conditionalActiveProb A η v -
      conditionalActiveProb A η (a • u + b • v) =
      a * b * A ^ 2 * η ^ 3 * (u - v) ^ 2 /
        ((1 + A * η * u) * (1 + A * η * v) * (1 + A * η * (a * u + b * v))) := by
    simp only [conditionalActiveProb_def, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    field_simp [hdu.ne', hdv.ne', hduv.ne']; subst hb_eq; ring
  rw [← sub_nonneg, hdiff]; positivity

/-- **Corollary 1 Jensen Inequality for Active Probability** (lines 391, 400):
`\varphi = \int \frac{\eta}{1 + A \eta u} \, dF(u) \ge \frac{\eta}{1 + A \eta P_s}`. -/
theorem corollary1_jensen_activeProb_ge {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_nonneg : ∀ᵐ u ∂F, 0 ≤ u)
    (hint_id : Integrable (fun u : ℝ ↦ u) F)
    (hint_act : Integrable (conditionalActiveProb A η) F) :
    conditionalActiveProb A η (∫ u, u ∂F) ≤ unconditionedActiveProb A η F := by
  set m := ∫ u, u ∂F
  have hm : 0 ≤ m := integral_nonneg_of_ae hF_nonneg
  let c := A * η ^ 2 / (1 + A * η * m) ^ 2
  have hmono : (∫ u, (conditionalActiveProb A η m - c * (u - m)) ∂F) ≤
      ∫ u, conditionalActiveProb A η u ∂F := by
    refine integral_mono_ae
      ((integrable_const _).sub ((hint_id.sub (integrable_const m)).const_mul c)) hint_act ?_
    filter_upwards [hF_nonneg] with u hu
    exact conditionalActiveProb_ge_tangent hA hη hu hm
  have hlin : (∫ u, (conditionalActiveProb A η m - c * (u - m)) ∂F) =
      conditionalActiveProb A η m := by
    rw [integral_sub (f := fun _ : ℝ ↦ conditionalActiveProb A η m)
        (g := fun u : ℝ ↦ c * (u - m))
        (integrable_const _) ((hint_id.sub (integrable_const m)).const_mul c),
      integral_const, integral_const_mul,
      integral_sub (f := fun u : ℝ ↦ u) (g := fun _ : ℝ ↦ m) hint_id (integrable_const m),
      integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
    change conditionalActiveProb A η m - c * (m - m) = conditionalActiveProb A η m
    ring
  rw [hlin] at hmono
  rwa [unconditionedActiveProb_def]

/-- **Corollary 1, Eq. (15)**: Jensen upper bound on the
interference-limited transmission success probability. -/
theorem corollary1_covProb_le_jensen_approx {lam r α θ A η : ℝ}
    (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hα : 2 < α) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_nonneg : ∀ᵐ u ∂F, 0 ≤ u)
    (hint_id : Integrable (fun u : ℝ ↦ u) F)
    (hint_act : Integrable (conditionalActiveProb A η) F) :
    interferenceLimitedSuccessProb lam r α θ (unconditionedActiveProb A η F) ≤
      Real.exp (-(lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η *
        omegaDelta (pathLossRatio α)) / (1 + A * η * (∫ u, u ∂F))) := by
  rw [interferenceLimitedSuccessProb_def]
  apply Real.exp_le_exp.mpr
  have hjensen := corollary1_jensen_activeProb_ge hA hη F hF_nonneg hint_id hint_act
  have hC : 0 ≤ lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) := by
    have hω : 0 < omegaDelta (pathLossRatio α) :=
      omegaDelta_pos (pathLossRatio_pos (by linarith)) (pathLossRatio_lt_one hα)
    have hθp : 0 ≤ θ ^ (pathLossRatio α) := Real.rpow_nonneg hθ _
    positivity
  have hmul := mul_le_mul_of_nonneg_left hjensen hC
  simp only [conditionalActiveProb_def] at hmul
  have h_lhs : -lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * unconditionedActiveProb A η F *
      omegaDelta (pathLossRatio α) =
      -(lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * omegaDelta (pathLossRatio α) *
        unconditionedActiveProb A η F) := by ring
  have h_rhs : -(lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * η *
      omegaDelta (pathLossRatio α)) / (1 + A * η * ∫ u, u ∂F) =
      -(lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * omegaDelta (pathLossRatio α) *
        (η / (1 + A * η * ∫ u, u ∂F))) := by ring
  rw [h_lhs, h_rhs]
  exact neg_le_neg hmul

/-- Extreme regime `A = 0` following Corollary 1 (Eq. 17, line 405): when the age threshold is
zero, `\varphi = \eta` and `P_s(\theta) = \exp(-\lambda \pi r^2 \theta^\delta \eta \Omega_\delta)`,
recovering conventional slotted ALOHA. -/
theorem covProb_zero_threshold (lam r α θ η : ℝ) (F : Measure ℝ) [IsProbabilityMeasure F] :
    interferenceLimitedSuccessProb lam r α θ (unconditionedActiveProb 0 η F) =
      Real.exp (-lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η *
        omegaDelta (pathLossRatio α)) := by
  rw [unconditionedActiveProb_zero_threshold, interferenceLimitedSuccessProb_def]

/-- Extreme regime `A \gg 1` following Corollary 1 (Eqs. 18–19, lines 408–416): for `P_s \ne 0`,
the linearized fixed-point equation
`\frac{1}{P_s(\theta)} = 1 + \frac{\lambda \pi r^2 \theta^\delta \eta \Omega_\delta}{P_s(\theta) +
A \eta P_s(\theta)}` is equivalent to
`P_s(\theta) = 1 - \frac{\lambda \pi r^2 \theta^\delta \eta \Omega_\delta}{1 + A \eta}`. -/
theorem covProb_large_threshold_fixedPoint_iff {lam r α θ A η Ps : ℝ}
    (hPs : Ps ≠ 0) :
    1 / Ps = 1 + (lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η *
        omegaDelta (pathLossRatio α)) / (Ps + A * η * Ps) ↔
      Ps = 1 - (lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η *
        omegaDelta (pathLossRatio α)) / (1 + A * η) := by
  have hden : Ps + A * η * Ps = Ps * (1 + A * η) := by ring
  rw [hden]
  constructor <;> intro h
  · have hmul := congrArg (fun z ↦ z * Ps) h
    have hsimp : (1 + (lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * η *
        omegaDelta (pathLossRatio α)) / (Ps * (1 + A * η))) * Ps =
        Ps + (lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * η *
          omegaDelta (pathLossRatio α)) / (1 + A * η) := by
      field_simp [hPs]
    rw [one_div_mul_cancel hPs, hsimp] at hmul; linarith
  · rw [eq_sub_iff_add_eq] at h
    have hdiv := congrArg (fun z ↦ z / Ps) h.symm
    rw [hdiv]; field_simp [hPs]

/-- Genuine Marked-PPP **Corollary 1, Eq. (14)**: the expected marked-PPP
service rate `\int \mu_0^\Phi(\omega)\, dP(\omega)` converges in the interference-limited regime
`\rho \to \infty` (`1/\rho \to 0`) to
`interferenceLimitedSuccessProb lam r α θ (unconditionedActiveProb A η F)`. -/
theorem corollary1_markedPPP_covProb_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    Tendsto
      (fun ρ : ℝ ↦
        ∫ ω, markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) ∂P)
      atTop
      (𝓝 (interferenceLimitedSuccessProb lam r α θ (unconditionedActiveProb A η F))) := by
  refine (corollary1_covProb_from_first_moment lam r α θ A η F).congr' ?_
  filter_upwards with ρ
  have hm := integral_markedPPPServiceRate_pow_eq_serviceRateMoment (ρ := ρ) hlam hr hα hθ hA hη0
    hη1 hF_nn hM 1
  simpa only [pow_one] using hm.symm

/-- Genuine Marked-PPP **Corollary 1, Eq. (15)**: the expected
marked-PPP service rate is bounded above by the thermal-noise factor times the Jensen approximation
bound. -/
theorem corollary1_markedPPP_covProb_le_jensen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hint_id : Integrable (fun u : ℝ ↦ u) F)
    (hint_act : Integrable (conditionalActiveProb A η) F)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    ∫ ω, markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) ∂P ≤
      Real.exp (-(θ * r ^ α / ρ)) *
        Real.exp (-(lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η *
          omegaDelta (pathLossRatio α)) / (1 + A * η * (∫ u, u ∂F))) := by
  have h1 := integral_markedPPPServiceRate_pow_eq_serviceRateMoment (ρ := ρ) hlam hr hα hθ hA hη0
    hη1 hF_nn hM 1
  simp only [pow_one] at h1
  rw [h1, serviceRateMoment_one]
  have hj := corollary1_covProb_le_jensen_approx (r := r) hlam hθ.le hα hA hη0 F hF_nn hint_id
    hint_act
  rw [interferenceLimitedSuccessProb_def] at hj
  have h_arg : -θ * r ^ α / ρ -
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
        unconditionedActiveProb A η F =
      -(θ * r ^ α / ρ) +
        -lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * unconditionedActiveProb A η F *
          omegaDelta (pathLossRatio α) := by ring
  rw [h_arg, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le

/-- Genuine Marked-PPP **Corollary 1, Eq. (17)**: when `A = 0` (conventional slotted ALOHA), the
expected marked-PPP service rate converges as `\rho \to \infty` to
`\exp(-\lambda \pi r^2 \theta^\delta \eta \Omega_\delta)`. -/
theorem corollary1_markedPPP_covProb_zero_threshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    Tendsto
      (fun ρ : ℝ ↦
        ∫ ω, markedPPPServiceRate θ r α ρ (conditionalActiveProb 0 η) (M ω) ∂P)
      atTop
      (𝓝 (Real.exp (-lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η *
        omegaDelta (pathLossRatio α)))) := by
  have hlim := corollary1_markedPPP_covProb_tendsto hlam hr hα hθ le_rfl hη0 hη1 hF_nn hM
  rwa [covProb_zero_threshold] at hlim

/-- Joint non-vacuity witness for Theorem 1 and Corollary 1 at the concrete Section IV benchmark
parameters (`r = 5/2, \lambda = 5/100, \alpha = 19/5, \theta = 1, \rho = 10, A = 5, \eta = 3/10`)
with `F = \delta_{1/2}`: constructs `(Ω, P, M)` via `exists_markedPPP_witness` and verifies
almost-sure positivity, non-constancy, Theorem 1 symmetric Gil-Pelaez convergence, exact first
moment, Corollary 1 convergence, and the finite-`ρ` Jensen upper bound. -/
theorem exists_metaDistribution_witness :
    let r : ℝ := 5 / 2
    let lam : ℝ := 5 / 100
    let α : ℝ := 19 / 5
    let θ : ℝ := 1
    let ρ : ℝ := 10
    let A : ℝ := 5
    let η : ℝ := 3 / 10
    let F : Measure ℝ := Measure.dirac (1 / 2)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
      IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F) ∧
      (∀ᵐ ω ∂P, 0 < Z ω) ∧
      (¬ ∃ c : ℝ, Z =ᵐ[P] fun _ ↦ c) ∧
      Tendsto
        (fun R : ℝ ↦
          1 / 2 - (1 / Real.pi) * ∫ ω in Ioo (1 / R) R,
            (Complex.exp (-Complex.I * (ω : ℂ) * (Real.log (1 / 2) : ℂ)) *
              serviceRateImagMoment lam r α θ ρ A η F ω).im / ω)
        atTop
        (𝓝 ((P.real {ω | Z ω < 1 / 2} + P.real {ω | Z ω ≤ 1 / 2}) / 2)) ∧
      (∫ ω, Z ω ∂P = serviceRateMoment lam r α θ ρ A η F 1) ∧
      Tendsto
        (fun ρ' : ℝ ↦
          ∫ ω, markedPPPServiceRate θ r α ρ' (conditionalActiveProb A η) (M ω) ∂P)
        atTop
        (𝓝 (interferenceLimitedSuccessProb lam r α θ (unconditionedActiveProb A η F))) ∧
      (∫ ω, Z ω ∂P ≤
        Real.exp (-(θ * r ^ α / ρ)) *
          Real.exp (-(lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η *
            omegaDelta (pathLossRatio α)) / (1 + A * η * (∫ u, u ∂F)))) := by
  intro r lam α θ ρ A η F
  have _ : IsProbabilityMeasure F := Measure.dirac.isProbabilityMeasure
  obtain ⟨Ω, _, P, _, M, hM⟩ := exists_markedPPP_witness lam F
  have hF_Icc : ∀ᵐ s ∂F, s ∈ Icc (0 : ℝ) 1 := by
    rw [show F = Measure.dirac (1 / 2) from rfl, ae_dirac_eq, Filter.eventually_pure]; norm_num
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := hF_Icc.mono fun _ h ↦ h.1
  have hint_id : Integrable (fun u : ℝ ↦ u) F := integrable_dirac (by simp)
  have hint_act : Integrable (conditionalActiveProb A η) F := integrable_dirac (by simp)
  have hpos := ae_pos_markedPPPServiceRate (ρ := ρ)
    (by norm_num : 0 < r) (by norm_num : 2 < α) (by norm_num : 0 < θ) (by norm_num : 0 ≤ A)
    (by norm_num : 0 ≤ η) (by norm_num : η ≤ 1) hF_nn hM
  have hnonconst := not_ae_eq_const_markedPPPServiceRate (ρ := ρ) (by norm_num : 0 < lam)
    (by norm_num : 0 < r) (by norm_num : 2 < α) (by norm_num : 0 < θ)
    (by norm_num : 0 ≤ A) (by norm_num : 0 < η) (by norm_num : η ≤ 1) hF_Icc hM
  have hthm1 := theorem1_tendsto_symm_markedPPPServiceRate_of_eta_lt_one (ρ := ρ)
    (by norm_num : 0 ≤ lam) (by norm_num : 0 < r) (by norm_num : 2 < α) (by norm_num : 0 < θ)
    (by norm_num : 0 ≤ A) (by norm_num : 0 ≤ η) (by norm_num : η < 1)
    hF_nn hM (by norm_num : (0 : ℝ) < 1 / 2)
  have hm1 := integral_markedPPPServiceRate_pow_eq_serviceRateMoment (ρ := ρ)
    (by norm_num : 0 ≤ lam) (by norm_num : 0 < r) (by norm_num : 2 < α) (by norm_num : 0 < θ)
    (by norm_num : 0 ≤ A) (by norm_num : 0 ≤ η) (by norm_num : η ≤ 1) hF_nn hM 1
  simp only [pow_one] at hm1
  have hcor1 := corollary1_markedPPP_covProb_tendsto (by norm_num : 0 ≤ lam)
    (by norm_num : 0 < r) (by norm_num : 2 < α) (by norm_num : 0 < θ) (by norm_num : 0 ≤ A)
    (by norm_num : 0 ≤ η) (by norm_num : η ≤ 1) hF_nn hM
  have hj := corollary1_markedPPP_covProb_le_jensen (ρ := ρ) (by norm_num : 0 ≤ lam)
    (by norm_num : 0 < r) (by norm_num : 2 < α) (by norm_num : 0 < θ) (by norm_num : 0 ≤ A)
    (by norm_num : 0 ≤ η) (by norm_num : η ≤ 1) hF_nn hint_id hint_act hM
  exact ⟨Ω, inferInstance, P, inferInstance, M, hM, hpos, hnonconst, hthm1, hm1, hcor1, hj⟩

end Papers.arxiv_2306_09787
