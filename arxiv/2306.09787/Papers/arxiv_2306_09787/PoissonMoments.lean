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

public import Papers.arxiv_2306_09787.RadialIntegrals
public import Papers.arxiv_2306_09787.RenewalAoI
public import PaperLib.Probability.RandomMeasure.PoissonExponentialFunctional
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.Construction
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Marked-PPP Service-Rate Moments in Age-Threshold Slotted ALOHA

Formalizes the marked homogeneous Poisson point process (PPP) moment calculations for the
conditional transmission success probability `\mu_0^\Phi` (`markedPPPServiceRate`) in Howard H.
Yang, Nikolaos Pappas, Tony Q. S. Quek, and Martin Haenggi, *Analysis of the Age of Information in
Age-Threshold Slotted ALOHA*, `arXiv:2306.09787v1`, using only standard Lean axioms.

## Source correspondence (`WiOpt.2023-v1.tex`, `arXiv:2306.09787v1`)

- Section III-B, Theorem 1 (Eq. 12 `\label{equ:Meta_Grl}`) and Corollary 1 (Eq. 14
  `\label{equ:CovProb}`): `serviceRateImagMoment`, `serviceRateMoment_one`.
- Appendix C (`\label{apx:CDF_ServRt}`, Eqs. 43–45 `\label{equ:MY_moment}`): `activeProbMoment`,
  `serviceRateMoment`, `exactNegMomentFactor`,
  `ae_pos_markedPPPServiceRate`, `integral_markedPPPServiceRate_pow_eq_serviceRateMoment`,
  `serviceRateMoment_two_gt_sq_one`, `not_ae_eq_const_markedPPPServiceRate`,
  `integral_markedPPPServiceRate_cpow_I_mul`, `integrable_inv_markedPPPServiceRate`,
  `integral_inv_markedPPPServiceRate`, and `exists_markedPPP_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_09787

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Active-Probability Moments and Closed-Form Service-Rate Moments -/

/-- `k`-th moment `Q_1 = \int \left(\frac{\eta}{1 + A\eta s}\right)^k dF(s)` (Appendix C,
Eq. 44). -/
def activeProbMoment (A η : ℝ) (F : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ s, (conditionalActiveProb A η s) ^ k ∂F

/-- Unfolding identity for `activeProbMoment`. -/
theorem activeProbMoment_def (A η : ℝ) (F : Measure ℝ) (k : ℕ) :
    activeProbMoment A η F k = ∫ s, (conditionalActiveProb A η s) ^ k ∂F := by rfl

/-- Explicit rational integrand form `\int \frac{\eta^k}{(1 + A \eta s)^k} \, dF(s)` of Eq. (44). -/
theorem activeProbMoment_eq_integral_div_pow (A η : ℝ) (F : Measure ℝ) (k : ℕ) :
    activeProbMoment A η F k = ∫ s, η ^ k / (1 + A * η * s) ^ k ∂F := by
  simp only [activeProbMoment_def, conditionalActiveProb_def, div_pow]

/-- At `k = 1`, `activeProbMoment` equals `unconditionedActiveProb` (Eqs. 11 and 16). -/
@[simp]
theorem activeProbMoment_one (A η : ℝ) (F : Measure ℝ) :
    activeProbMoment A η F 1 = unconditionedActiveProb A η F := by
  simp [activeProbMoment_def, unconditionedActiveProb_def]

/-- Nonnegativity of `activeProbMoment` for `A \ge 0`, `\eta \ge 0`, and `0 \le s` a.e. -/
theorem activeProbMoment_nonneg {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    {F : Measure ℝ} (hF : ∀ᵐ s ∂F, 0 ≤ s) (k : ℕ) :
    0 ≤ activeProbMoment A η F k :=
  integral_nonneg_of_ae (hF.mono fun _ hs ↦ pow_nonneg (conditionalActiveProb_nonneg hA hη hs) k)

private lemma measurable_conditionalActiveProb (A η : ℝ) :
    Measurable (conditionalActiveProb A η) := by
  rw [show conditionalActiveProb A η = fun s ↦ η / (1 + A * η * s) from
    funext (conditionalActiveProb_def A η)]
  exact measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))

private lemma integrable_conditionalActiveProb_pow {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF : ∀ᵐ s ∂F, 0 ≤ s) (k : ℕ) :
    Integrable (fun s ↦ (conditionalActiveProb A η s) ^ k) F := by
  refine Integrable.of_bound
    ((measurable_conditionalActiveProb A η).pow_const k).aestronglyMeasurable (η ^ k) ?_
  filter_upwards [hF] with s hs
  have h0 := conditionalActiveProb_nonneg hA hη hs
  rw [Real.norm_of_nonneg (pow_nonneg h0 k)]
  exact pow_le_pow_left₀ h0 (conditionalActiveProb_le_eta hA hη hs) k

/-- Upper bound `activeProbMoment A η F k \le \eta^k` for `A \ge 0`, `\eta \ge 0`, and `0 \le s`
a.e. under a probability measure `F`. -/
theorem activeProbMoment_le_pow {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF : ∀ᵐ s ∂F, 0 ≤ s) (k : ℕ) :
    activeProbMoment A η F k ≤ η ^ k := by
  rw [activeProbMoment_def]
  have hmono := integral_mono_ae (integrable_conditionalActiveProb_pow hA hη hF k)
    (integrable_const (η ^ k)) (hF.mono fun _ hs ↦
      pow_le_pow_left₀ (conditionalActiveProb_nonneg hA hη hs)
        (conditionalActiveProb_le_eta hA hη hs) k)
  simpa [probReal_univ] using hmono

/-- Closed-form `m`-th moment `\mathbb{E}[(\mu_0^\Phi)^m]` for `m : \mathbb{N}` (Appendix C,
Eq. 45). -/
def serviceRateMoment (lam r α θ ρ A η : ℝ) (F : Measure ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) * θ * r ^ α / ρ -
    lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
      ∑ k ∈ Finset.Icc 1 m,
        (m.choose k : ℝ) * Ring.choose (pathLossRatio α - 1) (k - 1) *
          activeProbMoment A η F k)

/-- Unfolding identity for `serviceRateMoment`. -/
theorem serviceRateMoment_def (lam r α θ ρ A η : ℝ) (F : Measure ℝ) (m : ℕ) :
    serviceRateMoment lam r α θ ρ A η F m =
      Real.exp (-(m : ℝ) * θ * r ^ α / ρ -
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
          ∑ k ∈ Finset.Icc 1 m,
            (m.choose k : ℝ) * Ring.choose (pathLossRatio α - 1) (k - 1) *
              activeProbMoment A η F k) := by rfl

/-- At `m = 0`, `serviceRateMoment` equals `1`. -/
@[simp]
theorem serviceRateMoment_zero (lam r α θ ρ A η : ℝ) (F : Measure ℝ) :
    serviceRateMoment lam r α θ ρ A η F 0 = 1 := by simp [serviceRateMoment_def]

/-- Strict positivity of `serviceRateMoment`. -/
theorem serviceRateMoment_pos (lam r α θ ρ A η : ℝ) (F : Measure ℝ) (m : ℕ) :
    0 < serviceRateMoment lam r α θ ρ A η F m := Real.exp_pos _

/-- First moment `serviceRateMoment lam r α θ ρ A η F 1` expressed via
`unconditionedActiveProb A η F` (Corollary 1, Eq. 14). -/
theorem serviceRateMoment_one (lam r α θ ρ A η : ℝ) (F : Measure ℝ) :
    serviceRateMoment lam r α θ ρ A η F 1 =
      Real.exp (-θ * r ^ α / ρ -
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
          unconditionedActiveProb A η F) := by
  simp only [serviceRateMoment_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one, Nat.sub_self, Ring.choose_zero_right, mul_one, activeProbMoment_one]
  congr 1; ring

/-- Complex moment of imaginary order `\mathbb{E}[(\mu_0^\Phi)^{i\omega}]` obtained by
substituting `m = i\omega` in Eq. (45) (Theorem 1, Eq. 12 `\label{equ:Meta_Grl}`). -/
def serviceRateImagMoment (lam r α θ ρ A η : ℝ) (F : Measure ℝ) (ω : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (ω : ℂ)) * ((θ * r ^ α / ρ : ℝ) : ℂ) -
    ((lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
      ∑' n : ℕ, Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
        ((Ring.choose (pathLossRatio α - 1) n * activeProbMoment A η F (n + 1) : ℝ) : ℂ))

/-- Unfolding identity for `serviceRateImagMoment`. -/
theorem serviceRateImagMoment_def (lam r α θ ρ A η : ℝ) (F : Measure ℝ) (ω : ℝ) :
    serviceRateImagMoment lam r α θ ρ A η F ω =
      Complex.exp (-(Complex.I * (ω : ℂ)) * ((θ * r ^ α / ρ : ℝ) : ℂ) -
        ((lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) *
          omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
          ∑' n : ℕ, Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
            ((Ring.choose (pathLossRatio α - 1) n * activeProbMoment A η F (n + 1) : ℝ) : ℂ)) := by
  rfl

/-- At `\omega = 0`, `serviceRateImagMoment` equals `1`. -/
@[simp]
theorem serviceRateImagMoment_zero (lam r α θ ρ A η : ℝ) (F : Measure ℝ) :
    serviceRateImagMoment lam r α θ ρ A η F 0 = 1 := by
  simp [serviceRateImagMoment_def, Ring.choose_zero_succ]

/-- Negative-moment active-probability factor `\int \frac{a(s)}{(1 - a(s))^{1 - \delta}} \, dF(s)`
appearing in `\mathbb{E}[(\mu_0^\Phi)^{-1}]` from Appendix C Eqs. (43)–(45). -/
def exactNegMomentFactor (A η δ : ℝ) (F : Measure ℝ) : ℝ :=
  ∫ s, conditionalActiveProb A η s / (1 - conditionalActiveProb A η s) ^ (1 - δ) ∂F

/-- Unfolding identity for `exactNegMomentFactor`. -/
theorem exactNegMomentFactor_def (A η δ : ℝ) (F : Measure ℝ) :
    exactNegMomentFactor A η δ F =
      ∫ s, conditionalActiveProb A η s / (1 - conditionalActiveProb A η s) ^ (1 - δ) ∂F := by rfl

/-! ### 2. Marked-PPP Product Measure Helpers and Almost-Sure Positivity -/

private lemma sigmaFinite_ofReal_smul_volume (lam : ℝ) :
    SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨⟨{ set := spanningSets volume
      set_mem := fun _ ↦ mem_univ _
      finite := fun n ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top volume n)
      spanning := iUnion_spanningSets volume }⟩⟩

private lemma ae_norm_ne_zero_volume :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, ‖x‖ ≠ 0 := by
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin 2) | ¬ ‖x‖ ≠ 0} =
    {0} from by ext; simp [norm_eq_zero],
    measure_singleton]

private lemma ae_prod_marked (lam : ℝ) {F : Measure ℝ} {P_mark : ℝ → Prop}
    (hF : ∀ᵐ s ∂F, P_mark s) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × ℝ ∂((ENNReal.ofReal lam • volume).prod F),
      ‖p.1‖ ≠ 0 ∧ P_mark p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_smul_measure ae_norm_ne_zero_volume _)).and
    (Measure.quasiMeasurePreserving_snd.ae hF)

private lemma lintegral_attenuationKernel_lt_top
    {lam r α θ : ℝ} (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    {a : ℝ → ℝ} (ha_meas : Measurable a)
    {F : Measure ℝ} [IsProbabilityMeasure F]
    (ha_bounds : ∀ᵐ s ∂F, 0 ≤ a s ∧ a s ≤ 1) :
    ∫⁻ p : EuclideanSpace ℝ (Fin 2) × ℝ, attenuationKernel θ r α a p
      ∂((ENNReal.ofReal lam • volume).prod F) < ⊤ := by
  let _ := sigmaFinite_ofReal_smul_volume lam
  let C : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin 2),
    ENNReal.ofReal (-Real.log (interfererFactor θ r α 1 x))
  have hC_lt := lintegral_neg_log_interfererFactor_lt_top_of_le_one hα hθ hr zero_le_one le_rfl
  rw [lintegral_prod_symm _ (measurable_attenuationKernel θ r α ha_meas).aemeasurable]
  have hinner : ∀ᵐ s ∂F,
      (∫⁻ x, attenuationKernel θ r α a (x, s) ∂(ENNReal.ofReal lam • volume)) ≤
        ENNReal.ofReal lam * C := by
    filter_upwards [ha_bounds] with s ⟨_, hs1⟩
    rw [lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
    filter_upwards [ae_norm_ne_zero_volume] with x hx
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

private lemma attenuationKernel_eq_of_bounds {θ r α : ℝ} (hθ : 0 < θ) (hr : 0 < r)
    {a : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≠ 0) {s : ℝ}
    (ha0 : 0 ≤ a s) (ha1 : a s ≤ 1) :
    let z := interfererFactor θ r α (a s) x
    0 < z ∧ z ≤ 1 ∧ (attenuationKernel θ r α a (x, s)).toReal = -Real.log z ∧
      (ENNReal.expNeg (attenuationKernel θ r α a (x, s)) : ℝ≥0∞) = ENNReal.ofReal z := by
  intro z
  have hz_pos := interfererFactor_pos (α := α) hθ hr ha1 hx
  have hz_le := interfererFactor_le_one (α := α) hθ hr ha0 x
  have hlog_nn : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz_pos.le hz_le)
  refine ⟨hz_pos, hz_le, by rw [attenuationKernel_def, ENNReal.toReal_ofReal hlog_nn], ?_⟩
  rw [attenuationKernel_def, ENNReal.ofReal_eq_coe_nnreal hlog_nn, ENNReal.expNeg_coe,
    NNReal.coe_mk, neg_neg, Real.exp_log hz_pos, ENNReal.ofReal]

private lemma markedPPPServiceRate_eq_exp_of_lt_top {θ r α ρ : ℝ} {a : ℝ → ℝ}
    {ξ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hlt : ∫⁻ p, attenuationKernel θ r α a p ∂ξ < ⊤) :
    markedPPPServiceRate θ r α ρ a ξ =
      Real.exp (-(θ * r ^ α / ρ + (∫⁻ p, attenuationKernel θ r α a p ∂ξ).toReal)) := by
  set L := ∫⁻ p, attenuationKernel θ r α a p ∂ξ
  have hexp : (ENNReal.expNeg L : ℝ≥0∞).toReal = Real.exp (-L.toReal) := by
    rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg,
      ENNReal.expNeg_coe]
    simp only [ENNReal.coe_toReal, NNReal.coe_mk, Real.coe_toNNReal _ (Real.exp_pos _).le]
  rw [markedPPPServiceRate_def, hexp, ← Real.exp_add]; congr 1; ring

/-- Almost-sure positivity of `markedPPPServiceRate` under a marked homogeneous PPP
`IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)`. -/
theorem ae_pos_markedPPPServiceRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    ∀ᵐ ω ∂P, 0 < markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) := by
  have hfin := lintegral_attenuationKernel_lt_top (lam := lam) hr hα hθ
    (measurable_conditionalActiveProb A η) (hF_nn.mono fun _ hs ↦
      ⟨conditionalActiveProb_nonneg hA hη0 hs, (conditionalActiveProb_le_eta hA hη0 hs).trans hη1⟩)
  filter_upwards [hM.ae_lintegral_lt_top
    (measurable_attenuationKernel θ r α (measurable_conditionalActiveProb A η)) hfin] with ω hω
  exact (markedPPPServiceRate_pos_iff θ r α ρ (conditionalActiveProb A η) (M ω)).mpr hω.ne

/-! ### 3. Exact `m`-th Moment (`m : ℕ`) and Strict Variance Positivity -/

/-- **Appendix C (Eqs. 43–45) & Corollary 1 (Eq. 14)**: exact `m`-th moment of the marked-PPP
service rate `markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)` under
`IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)`. -/
theorem integral_markedPPPServiceRate_pow_eq_serviceRateMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    (m : ℕ) :
    ∫ ω, (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)) ^ m ∂P =
      serviceRateMoment lam r α θ ρ A η F m := by
  let _ := sigmaFinite_ofReal_smul_volume lam
  let _ := hM.isProbabilityMeasure
  let a := conditionalActiveProb A η
  let K := attenuationKernel θ r α a
  let Λ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := (ENNReal.ofReal lam • volume).prod F
  have ha_meas : Measurable a := measurable_conditionalActiveProb A η
  have hK_meas : Measurable K := measurable_attenuationKernel θ r α ha_meas
  have hmK_meas : Measurable ((m : ℝ≥0∞) • K) := hK_meas.const_smul (m : ℝ≥0∞)
  have hpow_eq : ∀ ω, (markedPPPServiceRate θ r α ρ a (M ω)) ^ m =
      Real.exp (-(m : ℝ) * θ * r ^ α / ρ) *
        ((ENNReal.expNeg (∫⁻ p, ((m : ℝ≥0∞) • K) p ∂(M ω)) : ℝ≥0∞).toReal) := fun ω ↦ by
    rw [markedPPPServiceRate_def, mul_pow, ← Real.exp_nat_mul,
      show (m : ℝ) * -(θ * r ^ α / ρ) = -(m : ℝ) * θ * r ^ α / ρ by ring]
    congr 1
    have hlint_mul : ∫⁻ p, ((m : ℝ≥0∞) • K) p ∂(M ω) = (∫⁻ p, K p ∂(M ω)) * (m : ℝ≥0∞) := by
      simp_rw [Pi.smul_apply, smul_eq_mul]; rw [lintegral_const_mul _ hK_meas, mul_comm]
    change (((ENNReal.expNeg (∫⁻ p, K p ∂M ω) : ℝ≥0∞)).toReal) ^ m = _
    rw [hlint_mul, ENNReal.expNeg_mul_natCast, ENNReal.coe_toReal, ENNReal.coe_toReal,
      NNReal.coe_pow]
  have hmeas_exp : Measurable (fun ω ↦
      (ENNReal.expNeg (∫⁻ p, ((m : ℝ≥0∞) • K) p ∂(M ω)) : ℝ≥0∞).toReal) :=
    ENNReal.measurable_toReal.comp (measurable_coe_nnreal_ennreal.comp
      (ENNReal.continuous_expNeg.measurable.comp
        ((Measure.measurable_lintegral hmK_meas).comp hM.measurable)))
  have hl_toReal :
      (∫ ω, (ENNReal.expNeg (∫⁻ p, ((m : ℝ≥0∞) • K) p ∂(M ω)) : ℝ≥0∞).toReal ∂P) =
        (P.laplaceFunctional M ((m : ℝ≥0∞) • K)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
        ENNReal.toReal_nonneg) hmeas_exp.aestronglyMeasurable, Measure.laplaceFunctional_def]
    exact congrArg ENNReal.toReal (lintegral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      ENNReal.ofReal_toReal ENNReal.coe_ne_top))
  rw [show (fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) ^ m) =
      fun ω ↦ Real.exp (-(m : ℝ) * θ * r ^ α / ρ) *
        ((ENNReal.expNeg (∫⁻ p, ((m : ℝ≥0∞) • K) p ∂(M ω)) : ℝ≥0∞).toReal) from funext hpow_eq,
    integral_const_mul, hl_toReal, hM.laplaceFunctional_eq_expNeg hmK_meas]
  have hΛ_congr : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      1 - (ENNReal.expNeg (((m : ℝ≥0∞) • K) p) : ℝ≥0∞)) =ᵐ[Λ]
      fun p ↦ ENNReal.ofReal (1 - (interfererFactor θ r α (a p.2) p.1) ^ m) := by
    filter_upwards [ae_prod_marked lam hF_nn] with p ⟨hx, hs⟩
    obtain ⟨hz_pos, _, _, hexp⟩ := attenuationKernel_eq_of_bounds (α := α) hθ hr hx
      (conditionalActiveProb_nonneg hA hη0 hs) ((conditionalActiveProb_le_eta hA hη0 hs).trans hη1)
    rw [show ((m : ℝ≥0∞) • K) p = K p * (m : ℝ≥0∞) from mul_comm _ _, ENNReal.expNeg_mul_natCast,
      ENNReal.coe_pow,
      show ((K p).expNeg : ℝ≥0∞) = (attenuationKernel θ r α a (p.1, p.2)).expNeg from rfl,
      hexp, ← ENNReal.ofReal_pow hz_pos.le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (pow_nonneg hz_pos.le m)]
  let I : ℝ := lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
    ∑ k ∈ Finset.Icc 1 m,
      (m.choose k : ℝ) * Ring.choose (pathLossRatio α - 1) (k - 1) * activeProbMoment A η F k
  let g : ℝ → ℝ := fun s ↦
    lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
      ∑ k ∈ Finset.Icc 1 m,
        (m.choose k : ℝ) * Ring.choose (pathLossRatio α - 1) (k - 1) * (a s) ^ k
  have hm_ofReal : AEMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ENNReal.ofReal (1 - (interfererFactor θ r α (a p.2) p.1) ^ m)) Λ := by
    have hfac : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        interfererFactor θ r α (a p.2) p.1) := by
      simp only [interfererFactor_def]
      exact measurable_const.sub ((ha_meas.comp measurable_snd).div (measurable_const.add
        (((continuous_norm.measurable.comp measurable_fst).pow_const α).div_const (θ * r ^ α))))
    exact (ENNReal.measurable_ofReal.comp (measurable_const.sub (hfac.pow_const m))).aemeasurable
  have hinner : ∀ᵐ s ∂F,
      (∫⁻ x, ENNReal.ofReal (1 - (interfererFactor θ r α (a s) x) ^ m)
        ∂(ENNReal.ofReal lam • volume)) = ENNReal.ofReal (g s) ∧ 0 ≤ g s := by
    filter_upwards [hF_nn] with s hs
    have hnn_x : 0 ≤ᵐ[volume] fun x ↦ 1 - (interfererFactor θ r α (a s) x) ^ m :=
      ae_norm_ne_zero_volume.mono fun _ hx ↦ sub_nonneg.mpr (pow_le_one₀
        (interfererFactor_pos (α := α) hθ hr
          ((conditionalActiveProb_le_eta hA hη0 hs).trans hη1) hx).le
        (interfererFactor_le_one (α := α) hθ hr (conditionalActiveProb_nonneg hA hη0 hs) _))
    have hgs_eq : g s =
        lam * ∫ x : EuclideanSpace ℝ (Fin 2), 1 - (interfererFactor θ r α (a s) x) ^ m := by
      rw [integral_one_sub_interfererFactor_pow hα hθ hr (a s) m]; simp only [g]; ring
    refine ⟨?_, hgs_eq ▸ mul_nonneg hlam (integral_nonneg_of_ae hnn_x)⟩
    rw [lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_one_sub_interfererFactor_pow hα hθ hr (a s) m) hnn_x,
      ← ENNReal.ofReal_mul hlam, ← hgs_eq]
  have hg_int : Integrable g F :=
    (integrable_finsetSum _ fun k _ ↦
      (integrable_conditionalActiveProb_pow hA hη0 hF_nn k).const_mul _).const_mul _
  have hg_eq_I : ∫ s, g s ∂F = I := by
    simp only [g, I]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
      (integrable_conditionalActiveProb_pow hA hη0 hF_nn k).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, activeProbMoment_def]
  have hI_nn : 0 ≤ I := hg_eq_I ▸ integral_nonneg_of_ae (hinner.mono fun _ h ↦ h.2)
  have hlint_prod :
      ∫⁻ p, ENNReal.ofReal (1 - (interfererFactor θ r α (a p.2) p.1) ^ m) ∂Λ =
        ENNReal.ofReal I := by
    rw [lintegral_prod_symm _ hm_ofReal, lintegral_congr_ae (hinner.mono fun _ h ↦ h.1),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (hinner.mono fun _ h ↦ h.2), hg_eq_I]
  rw [lintegral_congr_ae hΛ_congr, hlint_prod, ENNReal.ofReal_eq_coe_nnreal hI_nn,
    ENNReal.expNeg_coe, ENNReal.coe_toReal, NNReal.coe_mk,
    Real.coe_toNNReal _ (Real.exp_pos (-I)).le, ← Real.exp_add, serviceRateMoment_def,
    ← sub_eq_add_neg]

/-- Strict inequality `(serviceRateMoment ... 1)^2 < serviceRateMoment ... 2` (positive service-rate
variance) whenever `\lambda > 0`, `r > 0`, `\alpha > 2`, `\theta > 0`, `A \ge 0`, `\eta > 0`,
and `F` is concentrated a.e. on `[0, 1]`. -/
theorem serviceRateMoment_two_gt_sq_one
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 < lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 < η)
    (hF_Icc : ∀ᵐ s ∂F, s ∈ Icc (0 : ℝ) 1) :
    (serviceRateMoment lam r α θ ρ A η F 1) ^ 2 < serviceRateMoment lam r α θ ρ A η F 2 := by
  set δ := pathLossRatio α
  have hδ1 : δ < 1 := pathLossRatio_lt_one hα
  have hω : 0 < omegaDelta δ := omegaDelta_pos (pathLossRatio_pos (by linarith)) hδ1
  have hC : 0 < lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ := by
    have hθp : 0 < θ ^ δ := Real.rpow_pos_of_pos hθ δ
    positivity
  have hM2_pos : 0 < activeProbMoment A η F 2 := by
    have hlow : 0 < (η / (1 + A * η)) ^ 2 := by
      have : 0 < 1 + A * η := by positivity
      positivity
    have hle_ae : ∀ᵐ s ∂F, (η / (1 + A * η)) ^ 2 ≤ (conditionalActiveProb A η s) ^ 2 := by
      filter_upwards [hF_Icc] with s ⟨hs0, hs1⟩
      have hden : 0 < 1 + A * η * s := by positivity
      have hden_le : 1 + A * η * s ≤ 1 + A * η := by
        linarith [mul_le_mul_of_nonneg_left hs1 (mul_nonneg hA hη0.le)]
      exact pow_le_pow_left₀ (by positivity)
        (by rw [conditionalActiveProb_def]; exact div_le_div_of_nonneg_left hη0.le hden hden_le) 2
    have hmono := integral_mono_ae (integrable_const ((η / (1 + A * η)) ^ 2))
      (integrable_conditionalActiveProb_pow hA hη0.le (hF_Icc.mono fun _ h ↦ h.1) 2) hle_ae
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    exact lt_of_lt_of_le hlow hmono
  rw [serviceRateMoment_def, serviceRateMoment_def, ← Real.exp_nat_mul]
  apply Real.exp_lt_exp.mpr
  rw [Finset.Icc_self, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_singleton,
    Finset.sum_pair (by decide)]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, Ring.choose_zero_right,
    Ring.choose_one_right, show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat,
    show (2 - 1 : ℕ) = 1 by decide, one_mul]
  rw [← sub_pos]
  convert mul_pos (mul_pos hC (by linarith : 0 < 1 - δ)) hM2_pos using 1
  ring

/-- Almost-sure non-degeneracy: `markedPPPServiceRate` is not a.e. constant under a marked PPP
with `\lambda > 0`, `r > 0`, `\alpha > 2`, `\theta > 0`, `A \ge 0`, `\eta \in (0, 1]`,
and `F` supported a.e. on `[0, 1]`. -/
theorem not_ae_eq_const_markedPPPServiceRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 < lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hF_Icc : ∀ᵐ s ∂F, s ∈ Icc (0 : ℝ) 1)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    ¬ ∃ c : ℝ,
      (fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)) =ᵐ[P] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  let _ := hM.isProbabilityMeasure
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := hF_Icc.mono fun _ hs ↦ hs.1
  have hm1 : c = serviceRateMoment lam r α θ ρ A η F 1 := by
    have h1 := integral_markedPPPServiceRate_pow_eq_serviceRateMoment (ρ := ρ) hlam.le hr hα hθ hA
      hη0.le hη1 hF_nn hM 1
    simp only [pow_one] at h1
    rwa [integral_congr_ae hc, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have hm2 : c ^ 2 = serviceRateMoment lam r α θ ρ A η F 2 := by
    have h2 := integral_markedPPPServiceRate_pow_eq_serviceRateMoment (ρ := ρ) hlam.le hr hα hθ hA
      hη0.le hη1 hF_nn hM 2
    have hc2 : (fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) ^ 2) =ᵐ[P]
        fun _ ↦ c ^ 2 := hc.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
    rwa [integral_congr_ae hc2, integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
  have hgt := serviceRateMoment_two_gt_sq_one (ρ := ρ) hlam hr hα hθ hA hη0 hF_Icc
  rw [← hm1, ← hm2] at hgt
  exact lt_irrefl (c ^ 2) hgt

/-! ### 4. Exact Imaginary-Order Moment (`m = i\omega`) and Negative Moment (`m = -1`) -/

private lemma norm_one_sub_cexp_neg_I_mul_le (t u : ℝ) (hu : 0 ≤ u) :
    ‖(1 : ℂ) - Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))‖ ≤ |t| * u := by
  rw [show -Complex.I * (t : ℂ) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  have hsq : ‖(1 : ℂ) - Complex.exp ((-(t * u) : ℝ) * Complex.I)‖ ^ 2 ≤ (|t| * u) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, sub_neg_eq_add,
      zero_add]
    have h1 := Real.cos_two_mul (t * u / 2)
    have hsc1 := Real.sin_sq_add_cos_sq (t * u / 2)
    have hsc2 := Real.sin_sq_add_cos_sq (t * u)
    rw [show 2 * (t * u / 2) = t * u by ring] at h1
    have hsin2 : Real.sin (t * u / 2) ^ 2 ≤ (t * u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (t * u / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    rw [show (|t| * u) ^ 2 = 4 * (t * u / 2) ^ 2 by rw [mul_pow, sq_abs]; ring]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp ((-(t * u) : ℝ) * Complex.I)),
    mul_nonneg (abs_nonneg t) hu]

private lemma multichoose_succ_eq (r : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * Ring.multichoose r (k + 1) = (r + (k : ℝ)) * Ring.multichoose r k := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (k + 1)
  have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r k
  rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
    Polynomial.smeval_X, Polynomial.smeval_natCast, ← h0, Nat.factorial_succ] at h1
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (by linarith)

private lemma summable_multichoose_mul_pow (r : ℝ) (hr : 0 ≤ r) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    Summable fun n : ℕ ↦ Ring.multichoose r (n + 1) * c ^ (n + 1) := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · simp [summable_zero]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [summable_zero]
  have hm_pos : ∀ k : ℕ, 0 < Ring.multichoose r k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact pos_of_mul_pos_right ((multichoose_succ_eq r k).symm ▸ mul_pos (by positivity) ih)
        (by positivity : (0 : ℝ) ≤ k + 1)
  let f : ℕ → ℝ := fun n ↦ Ring.multichoose r (n + 1) * c ^ (n + 1)
  have hf_pos : ∀ n : ℕ, 0 < f n := fun n ↦ mul_pos (hm_pos (n + 1)) (pow_pos hc_pos (n + 1))
  refine summable_of_ratio_test_tendsto_lt_one hc1
    (Filter.Eventually.of_forall fun n ↦ (hf_pos n).ne') ?_
  have hrat : (fun n : ℕ ↦ ‖f (n + 1)‖ / ‖f n‖) =
      fun n : ℕ ↦ ((r + 1) / ((n : ℝ) + 2) + (1 - 2 / ((n : ℝ) + 2))) * c := by
    ext n
    rw [Real.norm_of_nonneg (hf_pos (n + 1)).le, Real.norm_of_nonneg (hf_pos n).le]
    have hrec := multichoose_succ_eq r (n + 1)
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hmc : Ring.multichoose r (n + 2) =
        ((r + (n : ℝ) + 1) / ((n : ℝ) + 2)) * Ring.multichoose r (n + 1) := by
      rw [div_mul_eq_mul_div, eq_div_iff hn2, mul_comm]; push_cast at hrec ⊢; linarith
    dsimp only [f]; rw [hmc, pow_succ c (n + 1)]
    field_simp [(hm_pos (n + 1)).ne', (pow_pos hc_pos (n + 1)).ne', hn2]; ring
  rw [hrat]
  have hadd2 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa using (((tendsto_const_nhds (x := r + 1)).div_atTop hadd2).add
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hadd2))).mul_const c

/-- **Appendix C (Eq. 45) & Theorem 1 (Eq. 12)**: exact imaginary-order moment
`\mathbb{E}[(\mu_0^\Phi)^{it}] = \mathrm{serviceRateImagMoment}\,\lambda\,r\,\alpha\,\theta\,
\rho\,A\,\eta\,F\,t` when `a_0^\Phi(s) \le c < 1` almost surely under `F`. -/
theorem integral_markedPPPServiceRate_cpow_I_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη : 0 ≤ η) {c : ℝ} (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    (t : ℝ) :
    ∫ ω, ((markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) : ℝ) : ℂ) ^
        (Complex.I * (t : ℂ)) ∂P =
      serviceRateImagMoment lam r α θ ρ A η F t := by
  let _ := sigmaFinite_ofReal_smul_volume lam
  let a := conditionalActiveProb A η
  let K := attenuationKernel θ r α a
  let Λ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := (ENNReal.ofReal lam • volume).prod F
  have ha_meas : Measurable a := measurable_conditionalActiveProb A η
  have hK_meas : Measurable K := measurable_attenuationKernel θ r α ha_meas
  obtain ⟨s₀, hs₀0, hs₀c⟩ := hFc.exists
  have hc0 : 0 ≤ c := (conditionalActiveProb_nonneg hA hη hs₀0).trans hs₀c
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := hFc.mono fun _ h ↦ h.1
  have hK_fin : ∫⁻ p, K p ∂Λ < ⊤ := lintegral_attenuationKernel_lt_top hr hα hθ ha_meas
    (hFc.mono fun _ ⟨hs0, hsc⟩ ↦ ⟨conditionalActiveProb_nonneg hA hη hs0, hsc.trans hc1.le⟩)
  have hcpow_ae :
      (fun ω ↦ ((markedPPPServiceRate θ r α ρ a (M ω) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) =ᵐ[P]
        fun ω ↦ Complex.exp (-(Complex.I * (t : ℂ)) * ((θ * r ^ α / ρ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * ((∫⁻ p, K p ∂(M ω)).toReal : ℂ)) := by
    filter_upwards [hM.ae_lintegral_lt_top hK_meas hK_fin] with ω hω
    rw [markedPPPServiceRate_eq_exp_of_lt_top hω]
    have hpos : 0 < Real.exp (-(θ * r ^ α / ρ + (∫⁻ p, K p ∂(M ω)).toReal)) := Real.exp_pos _
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, Real.log_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [integral_congr_ae hcpow_ae, integral_const_mul,
    hM.integral_cexp_neg_I_mul_lintegral hK_meas hK_fin t]
  let Φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℂ :=
    fun p ↦ (1 : ℂ) - Complex.exp (-Complex.I * (t : ℂ) * ((K p).toReal : ℂ))
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ :=
    fun x s ↦ (1 : ℂ) - ((interfererFactor θ r α (a s) x : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))
  have hΦ_int : Integrable Φ Λ :=
    ((integrable_toReal_of_lintegral_ne_top hK_meas.aemeasurable hK_fin.ne).const_mul |t|).mono'
      (measurable_const.sub (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp hK_meas.ennreal_toReal)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦
        norm_one_sub_cexp_neg_I_mul_le t (K p).toReal ENNReal.toReal_nonneg)
  have hΦ_eq_Ψ : Φ =ᵐ[Λ] fun p ↦ Ψ p.1 p.2 := by
    filter_upwards [ae_prod_marked lam hFc] with p ⟨hx, hs0, hsc⟩
    obtain ⟨hz_pos, _, htoReal, _⟩ := attenuationKernel_eq_of_bounds (α := α) hθ hr hx
      (conditionalActiveProb_nonneg hA hη hs0) (hsc.trans hc1.le)
    simp only [Φ, Ψ]
    rw [htoReal, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz_pos.ne'),
      ← Complex.ofReal_log hz_pos.le]
    congr 2; push_cast; ring
  have hΛ_eval : ∫ p, Φ p ∂Λ =
      ((lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
        ∑' n : ℕ, Ring.choose (Complex.I * (t : ℂ)) (n + 1) *
          ((Ring.choose (pathLossRatio α - 1) n * activeProbMoment A η F (n + 1) : ℝ) : ℂ) := by
    rw [integral_congr_ae hΦ_eq_Ψ, integral_prod_symm _ (hΦ_int.congr hΦ_eq_Ψ)]
    have hinner : ∀ᵐ s ∂F,
        (∫ x, Ψ x s ∂(ENNReal.ofReal lam • volume)) =
          ((lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
            ∑' n : ℕ, Ring.choose (Complex.I * (t : ℂ)) (n + 1) *
              ((Ring.choose (pathLossRatio α - 1) n * (a s) ^ (n + 1) : ℝ) : ℂ) := by
      filter_upwards [hFc] with s ⟨hs0, hsc⟩
      rw [integral_smul_measure, ENNReal.toReal_ofReal hlam, Complex.real_smul,
        integral_one_sub_interfererFactor_cpow_I_mul hα hθ hr
          (conditionalActiveProb_nonneg hA hη hs0) (hsc.trans_lt hc1) t, ← mul_assoc]
      congr 1; push_cast; ring
    rw [integral_congr_ae hinner, integral_const_mul]
    congr 1
    let G : ℕ → ℝ → ℂ := fun n s ↦
      Ring.choose (Complex.I * (t : ℂ)) (n + 1) *
        ((Ring.choose (pathLossRatio α - 1) n * (a s) ^ (n + 1) : ℝ) : ℂ)
    have hG_bound : ∀ n : ℕ, ∀ᵐ s ∂F,
        ‖G n s‖ ≤ Ring.multichoose |t| (n + 1) * c ^ (n + 1) := fun n ↦ by
      filter_upwards [hFc] with s ⟨hs0, hsc⟩
      exact (norm_imagMoment_term_le hα (conditionalActiveProb_nonneg hA hη hs0) t n).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (conditionalActiveProb_nonneg hA hη hs0)
          hsc (n + 1)) ((norm_nonneg _).trans (norm_choose_I_mul_le t (n + 1))))
    have hG_int : ∀ n : ℕ, Integrable (G n) F := fun n ↦
      Integrable.of_bound (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (ha_meas.pow_const (n + 1))))).aestronglyMeasurable
        (Ring.multichoose |t| (n + 1) * c ^ (n + 1)) (hG_bound n)
    have hG_sum : Summable (fun n : ℕ ↦ ∫ s, ‖G n s‖ ∂F) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (summable_multichoose_mul_pow |t| (abs_nonneg t) hc0 hc1)
      simpa [probReal_univ] using integral_mono_ae (hG_int n).norm (integrable_const _)
        (hG_bound n)
    rw [← integral_tsum_of_summable_integral_norm hG_int hG_sum]
    refine tsum_congr fun n ↦ ?_
    rw [show (fun s ↦ G n s) = fun s ↦
        (Ring.choose (Complex.I * (t : ℂ)) (n + 1) *
          ((Ring.choose (pathLossRatio α - 1) n : ℝ) : ℂ)) *
          Complex.ofRealCLM (conditionalActiveProb A η s ^ (n + 1)) from
        funext fun s ↦ by
          simp only [G, Complex.ofRealCLM_apply]; dsimp only [a]; push_cast; ring,
      integral_const_mul,
      Complex.ofRealCLM.integral_comp_comm
        (integrable_conditionalActiveProb_pow hA hη hF_nn (n + 1))]
    change _ * ((activeProbMoment A η F (n + 1) : ℝ) : ℂ) = _
    push_cast; ring
  rw [hΛ_eval, ← Complex.exp_add, serviceRateImagMoment_def]
  congr 1

/-- Specialization of `integral_markedPPPServiceRate_cpow_I_mul` for `\eta < 1`. -/
theorem integral_markedPPPServiceRate_cpow_I_mul_of_eta_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    (t : ℝ) :
    ∫ ω, ((markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω) : ℝ) : ℂ) ^
        (Complex.I * (t : ℂ)) ∂P =
      serviceRateImagMoment lam r α θ ρ A η F t :=
  integral_markedPPPServiceRate_cpow_I_mul hlam hr hα hθ hA hη0 hη1
    (hF_nn.mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0 hs⟩) hM t

private lemma ae_exp_sub_one_attenuationKernel_eq
    {lam r α θ A η c : ℝ} {F : Measure ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hA : 0 ≤ A) (hη : 0 ≤ η) (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c) :
    (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.exp (attenuationKernel θ r α (conditionalActiveProb A η) p).toReal -
        1) =ᵐ[(ENNReal.ofReal
        lam • volume).prod F]
      fun p ↦ (interfererFactor θ r α (conditionalActiveProb A η p.2) p.1)⁻¹ - 1 := by
  filter_upwards [ae_prod_marked lam hFc] with p ⟨hx, hs0, hsc⟩
  obtain ⟨hz_pos, _, htoReal, _⟩ := attenuationKernel_eq_of_bounds (α := α) hθ hr hx
    (conditionalActiveProb_nonneg hA hη hs0) (hsc.trans hc1.le)
  rw [htoReal, Real.exp_neg, Real.exp_log hz_pos]

private lemma integrable_exp_sub_one_attenuationKernel
    {lam r α θ A η c : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη : 0 ≤ η) (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.exp (attenuationKernel θ r α (conditionalActiveProb A η) p).toReal - 1)
      ((ENNReal.ofReal lam • volume).prod F) := by
  let _ := sigmaFinite_ofReal_smul_volume lam
  let a := conditionalActiveProb A η
  let Λ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := (ENNReal.ofReal lam • volume).prod F
  have hg_meas : Measurable (fun p ↦ Real.exp (attenuationKernel θ r α a p).toReal - 1) :=
    (Real.continuous_exp.measurable.comp (measurable_attenuationKernel θ r α
      (measurable_conditionalActiveProb A η)).ennreal_toReal).sub measurable_const
  obtain ⟨s₀, hs₀0, hs₀c⟩ := hFc.exists
  have hc0 : 0 ≤ c := (conditionalActiveProb_nonneg hA hη hs₀0).trans hs₀c
  have h1c : 0 < 1 - c := by linarith
  have hδ1 : pathLossRatio α < 1 := pathLossRatio_lt_one hα
  have hω : 0 < omegaDelta (pathLossRatio α) :=
    omegaDelta_pos (pathLossRatio_pos (by linarith)) hδ1
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ENNReal.ofReal (Real.exp (attenuationKernel θ r α a p).toReal - 1)) =ᵐ[Λ]
      fun p ↦ ENNReal.ofReal ((interfererFactor θ r α (a p.2) p.1)⁻¹ - 1) :=
    (ae_exp_sub_one_attenuationKernel_eq (α := α) hr hθ hA hη hc1 hFc).mono fun _ h ↦
      congrArg ENNReal.ofReal h
  let C : ℝ := lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
    (c / (1 - c) ^ (1 - pathLossRatio α))
  have hinner : ∀ᵐ s ∂F,
      (∫⁻ x, ENNReal.ofReal ((interfererFactor θ r α (a s) x)⁻¹ - 1)
        ∂(ENNReal.ofReal lam • volume)) ≤ ENNReal.ofReal C := by
    filter_upwards [hFc] with s ⟨hs0, hsc⟩
    have ha0 : 0 ≤ a s := conditionalActiveProb_nonneg hA hη hs0
    have ha1 : a s < 1 := hsc.trans_lt hc1
    have hnn_x : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin 2) ↦
        (interfererFactor θ r α (a s) x)⁻¹ - 1 :=
      ae_norm_ne_zero_volume.mono fun _ hx ↦ sub_nonneg.mpr
        ((one_le_inv₀ (interfererFactor_pos (α := α) hθ hr ha1.le hx)).mpr
          (interfererFactor_le_one (α := α) hθ hr ha0 _))
    rw [lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_interfererFactor_sub_one hα hθ hr ha1)
        hnn_x,
      integral_inv_interfererFactor_sub_one hα hθ hr ha1, ← ENNReal.ofReal_mul hlam]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfac_le := div_le_div₀ hc0 hsc (Real.rpow_pos_of_pos h1c _)
      (Real.rpow_le_rpow h1c.le (by linarith) (by linarith) :
        (1 - c) ^ (1 - pathLossRatio α) ≤ (1 - a s) ^ (1 - pathLossRatio α))
    have hpref_nn : 0 ≤
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) := by
      have : 0 < θ ^ (pathLossRatio α) := Real.rpow_pos_of_pos hθ _
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hfac_le hpref_nn]
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
    sub_nonneg.mpr (Real.one_le_exp ENNReal.toReal_nonneg)),
    lintegral_congr_ae hcongr,
    lintegral_prod_symm _ ((ENNReal.measurable_ofReal.comp hg_meas).aemeasurable.congr hcongr)]
  calc
    ∫⁻ s, (∫⁻ x, ENNReal.ofReal ((interfererFactor θ r α (a s) x)⁻¹ - 1)
        ∂(ENNReal.ofReal lam • volume)) ∂F
      ≤ ∫⁻ _ : ℝ, ENNReal.ofReal C ∂F := lintegral_mono_ae hinner
    _ = ENNReal.ofReal C := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma inv_markedPPPServiceRate_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {θ r α ρ : ℝ} {a : ℝ → ℝ}
    (hlt : ∀ᵐ ω ∂P, ∫⁻ p, attenuationKernel θ r α a p ∂(M ω) < ⊤) :
    (fun ω ↦ (markedPPPServiceRate θ r α ρ a (M ω))⁻¹) =ᵐ[P]
      fun ω ↦ Real.exp (θ * r ^ α / ρ) *
        Real.exp (∫⁻ p, attenuationKernel θ r α a p ∂(M ω)).toReal := by
  filter_upwards [hlt] with ω hω
  rw [markedPPPServiceRate_eq_exp_of_lt_top hω, neg_add, Real.exp_add, mul_inv,
    ← Real.exp_neg, ← Real.exp_neg, neg_neg, neg_neg]

/-- Integrability of `(markedPPPServiceRate ... (M ω))⁻¹` (`m = -1` moment) when
`a_0^\Phi(s) \le c < 1` almost surely under `F`. -/
theorem integrable_inv_markedPPPServiceRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη : 0 ≤ η) {c : ℝ} (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    Integrable (fun ω ↦ (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω))⁻¹) P := by
  let _ := sigmaFinite_ofReal_smul_volume lam
  let K := attenuationKernel θ r α (conditionalActiveProb A η)
  have hK_meas : Measurable K :=
    measurable_attenuationKernel θ r α (measurable_conditionalActiveProb A η)
  have hK_fin : ∫⁻ p, K p ∂((ENNReal.ofReal lam • volume).prod F) < ⊤ :=
    lintegral_attenuationKernel_lt_top hr hα hθ (measurable_conditionalActiveProb A η)
      (hFc.mono fun _ ⟨hs0, hsc⟩ ↦ ⟨conditionalActiveProb_nonneg hA hη hs0, hsc.trans hc1.le⟩)
  have hint_exp := hM.integrable_exp_lintegral hK_meas
    (Filter.Eventually.of_forall fun p ↦ by simp [K, attenuationKernel_def])
    (integrable_exp_sub_one_attenuationKernel hlam hr hα hθ hA hη hc1 hFc)
  exact (hint_exp.const_mul (Real.exp (θ * r ^ α / ρ))).congr
    (inv_markedPPPServiceRate_ae (hM.ae_lintegral_lt_top hK_meas hK_fin)).symm

/-- Exact negative moment (`m = -1`):
`\mathbb{E}[(\mu_0^\Phi)^{-1}] = \exp\left(\frac{\theta r^\alpha}{\rho} + \lambda \pi r^2
\theta^\delta \Omega_\delta \int \frac{a(s)}{(1 - a(s))^{1 - \delta}} \, dF(s)\right)`
when `a_0^\Phi(s) \le c < 1` almost surely under `F`. -/
theorem integral_inv_markedPPPServiceRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη : 0 ≤ η) {c : ℝ} (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    ∫ ω, (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω))⁻¹ ∂P =
      Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
          exactNegMomentFactor A η (pathLossRatio α) F) := by
  let _ := sigmaFinite_ofReal_smul_volume lam
  let a := conditionalActiveProb A η
  let K := attenuationKernel θ r α a
  let Λ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := (ENNReal.ofReal lam • volume).prod F
  have hK_meas : Measurable K :=
    measurable_attenuationKernel θ r α (measurable_conditionalActiveProb A η)
  have hK_fin : ∫⁻ p, K p ∂Λ < ⊤ := lintegral_attenuationKernel_lt_top hr hα hθ
    (measurable_conditionalActiveProb A η)
    (hFc.mono fun _ ⟨hs0, hsc⟩ ↦ ⟨conditionalActiveProb_nonneg hA hη hs0, hsc.trans hc1.le⟩)
  have hint_g : Integrable (fun p ↦ Real.exp (K p).toReal - 1) Λ :=
    integrable_exp_sub_one_attenuationKernel hlam hr hα hθ hA hη hc1 hFc
  have hcongr := ae_exp_sub_one_attenuationKernel_eq (lam := lam) (α := α) hr hθ hA hη hc1 hFc
  have hinner : ∀ᵐ s ∂F,
      (∫ x, ((interfererFactor θ r α (a s) x)⁻¹ - 1) ∂(ENNReal.ofReal lam • volume)) =
        (lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α)) *
          (a s / (1 - a s) ^ (1 - pathLossRatio α)) := by
    filter_upwards [hFc] with s ⟨_, hsc⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal hlam, smul_eq_mul,
      integral_inv_interfererFactor_sub_one hα hθ hr (hsc.trans_lt hc1)]
    ring
  have hΛ_eq : ∫ p, (Real.exp (K p).toReal - 1) ∂Λ =
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
        exactNegMomentFactor A η (pathLossRatio α) F := by
    rw [integral_congr_ae hcongr, integral_prod_symm _ (hint_g.congr hcongr),
      integral_congr_ae hinner, integral_const_mul, exactNegMomentFactor_def]
  rw [integral_congr_ae (inv_markedPPPServiceRate_ae (hM.ae_lintegral_lt_top hK_meas hK_fin)),
    integral_const_mul,
    hM.integral_exp_lintegral hK_meas
      (Filter.Eventually.of_forall fun p ↦ by simp [K, attenuationKernel_def]) hint_g,
    hΛ_eq, ← Real.exp_add]

/-- Specialization of `integrable_inv_markedPPPServiceRate` for `\eta < 1`. -/
theorem integrable_inv_markedPPPServiceRate_of_eta_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    Integrable (fun ω ↦ (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω))⁻¹) P :=
  integrable_inv_markedPPPServiceRate hlam hr hα hθ hA hη0 hη1
    (hF_nn.mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0 hs⟩) hM

/-- Specialization of `integral_inv_markedPPPServiceRate` for `\eta < 1`. -/
theorem integral_inv_markedPPPServiceRate_of_eta_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    ∫ ω, (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω))⁻¹ ∂P =
      Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
          exactNegMomentFactor A η (pathLossRatio α) F) :=
  integral_inv_markedPPPServiceRate hlam hr hα hθ hA hη0 hη1
    (hF_nn.mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0 hs⟩) hM

/-! ### 5. Concrete `Measure.poissonLaw` Non-Vacuity Witness -/

/-- Concrete joint witness constructing a probability space `(Ω, P)` and marked homogeneous PPP
`M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)` with intensity
`(ENNReal.ofReal lam • volume).prod F` via `Measure.poissonLaw` for any `lam : ℝ` and `F`. -/
theorem exists_markedPPP_witness (lam : ℝ) (F : Measure ℝ)
    [IsProbabilityMeasure F] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F) := by
  let _ := sigmaFinite_ofReal_smul_volume lam
  exact ⟨Measure (EuclideanSpace ℝ (Fin 2) × ℝ), inferInstance,
    ((ENNReal.ofReal lam • volume).prod F).poissonLaw, inferInstance, id,
    Measure.isPoissonRandomMeasure_poissonLaw ((ENNReal.ofReal lam • volume).prod F)⟩

end Papers.arxiv_2306_09787
