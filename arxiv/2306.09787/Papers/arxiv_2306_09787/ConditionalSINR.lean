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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Conditional SINR, Lemma 2, and Marked-PPP Service Rate Carrier

Formalizes Section III-A (SINR and Conditional Transmission Success Probability), Section III-B
Lemma 2 (conditional transmission success probability product representation under Rayleigh fading
and independent Bernoulli interferer activity), its countable-network limit, concrete finite and
countable product probability space non-vacuity witnesses, and the marked-PPP log-attenuation kernel
and service-rate carrier for Howard H. Yang, Nikolaos Pappas, Tony Q. S. Quek, and Martin Haenggi,
*Analysis of the Age of Information in Age-Threshold Slotted ALOHA*, `arXiv:2306.09787v1`, using
only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09787.typicalSINR`, `Papers.arxiv_2306_09787.condTxSuccessProb`,
  `Papers.arxiv_2306_09787.interfererFactor`,
  `Papers.arxiv_2306_09787.condSuccessProbProduct`.
- `Papers.arxiv_2306_09787.rayleigh_survival_given_interference`,
  `Papers.arxiv_2306_09787.single_interferer_laplace_factor`,
  `Papers.arxiv_2306_09787.integral_exp_neg_single_interferer`.
- `Papers.arxiv_2306_09787.lemma2_condSuccessProb_of_indep`,
  `Papers.arxiv_2306_09787.lemma2_condSuccessProb`,
  `Papers.arxiv_2306_09787.lemma2_condSuccessProb_infinite`,
  `Papers.arxiv_2306_09787.exists_lemma2_witness`,
  `Papers.arxiv_2306_09787.exists_lemma2_infinite_witness`.
- `Papers.arxiv_2306_09787.attenuationKernel`, `Papers.arxiv_2306_09787.markedPPPServiceRate`,
  `Papers.arxiv_2306_09787.measurable_attenuationKernel`,
  `Papers.arxiv_2306_09787.measurable_markedPPPServiceRate`,
  `Papers.arxiv_2306_09787.markedPPPServiceRate_finset_sum_dirac`,
  `Papers.arxiv_2306_09787.lintegral_attenuationKernel_sum_dirac`,
  `Papers.arxiv_2306_09787.markedPPPServiceRate_sum_dirac`,
  `Papers.arxiv_2306_09787.markedPPPServiceRate_sum_dirac_eq_condTxSuccessProb`.

## Source correspondence

- `WiOpt.2023-v1.tex` (`arXiv:2306.09787v1`):
  - Section III-A, Eqs. (6)–(7): `typicalSINR`,
    `condTxSuccessProb`.
  - Section III-B, Lemma 2 (`\label{lma:Cnd_SucProb}`, Eq. (9) `\label{equ:mu_0Phi}`):
    `interfererFactor`, `condSuccessProbProduct`, `rayleigh_survival_given_interference`,
    `single_interferer_laplace_factor`, `integral_exp_neg_single_interferer`,
    `lemma2_condSuccessProb_of_indep`, `lemma2_condSuccessProb`,
    `lemma2_condSuccessProb_infinite`, `exists_lemma2_witness`, `exists_lemma2_infinite_witness`.
  - Marked-PPP service-rate carrier for `\mu_0^\Phi`: `attenuationKernel`, `markedPPPServiceRate`,
    `markedPPPServiceRate_finset_sum_dirac`, `lintegral_attenuationKernel_sum_dirac`,
    `markedPPPServiceRate_sum_dirac`, `markedPPPServiceRate_sum_dirac_eq_condTxSuccessProb`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_09787

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. SINR and Conditional Transmission Success Probability -/

/-- The SINR received at the typical destination at the origin from a source at distance `r` with
Rayleigh fading `H_{00}`, path-loss exponent `\alpha`, SNR `\rho`, and co-channel interferers
`j \in S` at locations `X_j \in \mathbb{R}^2` with fading `H_j` and activity `\nu_j`. -/
def typicalSINR {ι : Type*} (S : Finset ι) (r α ρ H₀₀ : ℝ) (H ν : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  H₀₀ * r ^ (-α) / ((∑ j ∈ S, H j * ν j * ‖X j‖ ^ (-α)) + 1 / ρ)

/-- Unfolding identity for `typicalSINR`. -/
theorem typicalSINR_def {ι : Type*} (S : Finset ι) (r α ρ H₀₀ : ℝ) (H ν : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 2)) :
    typicalSINR S r α ρ H₀₀ H ν X =
      H₀₀ * r ^ (-α) / ((∑ j ∈ S, H j * ν j * ‖X j‖ ^ (-α)) + 1 / ρ) := by rfl

/-- In the noise-limited regime with zero interferers, `typicalSINR` reduces to
`\rho H_{00} r^{-\alpha}`. -/
@[simp]
theorem typicalSINR_empty {ι : Type*} (r α ρ H₀₀ : ℝ) (H ν : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 2)) :
    typicalSINR (∅ : Finset ι) r α ρ H₀₀ H ν X = ρ * H₀₀ * r ^ (-α) := by
  simp only [typicalSINR_def, Finset.sum_empty, zero_add, one_div, div_inv_eq_mul]
  ring

/-- The conditional transmission success probability `\mu_0^\Phi = \mathbb{P}(\mathrm{SINR}_0 >
\theta \mid \Phi)` at decoding threshold `\theta`. -/
def condTxSuccessProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (SINR₀ : Ω → ℝ) (θ : ℝ) : ℝ :=
  P.real {ω | θ < SINR₀ ω}

/-- Unfolding identity for `condTxSuccessProb`. -/
theorem condTxSuccessProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (SINR₀ : Ω → ℝ) (θ : ℝ) :
    condTxSuccessProb P SINR₀ θ = P.real {ω | θ < SINR₀ ω} := by rfl

/-- Single-interferer Laplace factor `1 - \frac{a}{1 + \|x\|^\alpha / (\theta r^\alpha)}`. -/
def interfererFactor (θ r α a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - a / (1 + ‖x‖ ^ α / (θ * r ^ α))

/-- Unfolding identity for `interfererFactor`. -/
theorem interfererFactor_def (θ r α a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    interfererFactor θ r α a x = 1 - a / (1 + ‖x‖ ^ α / (θ * r ^ α)) := by rfl

/-- An inactive interferer (`a = 0`) contributes a factor of `1`. -/
@[simp]
theorem interfererFactor_zero_active (θ r α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    interfererFactor θ r α 0 x = 1 := by
  simp [interfererFactor_def]

/-- For a nonzero interferer location and activity probability `a \le 1`, the single-interferer
Laplace factor is strictly positive. -/
theorem interfererFactor_pos {θ r α a : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ha1 : a ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≠ 0) :
    0 < interfererFactor θ r α a x := by
  rw [interfererFactor_def, sub_pos]
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
  have hterm : 0 < ‖x‖ ^ α / (θ * r ^ α) :=
    div_pos (Real.rpow_pos_of_pos hx_pos α) (mul_pos hθ (Real.rpow_pos_of_pos hr α))
  rw [div_lt_one (by linarith)]
  linarith

/-- For nonnegative activity probability `a \ge 0`, the single-interferer Laplace factor is at
most `1`. -/
theorem interfererFactor_le_one {θ r α a : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ha0 : 0 ≤ a)
    (x : EuclideanSpace ℝ (Fin 2)) :
    interfererFactor θ r α a x ≤ 1 := by
  rw [interfererFactor_def, sub_le_self_iff]
  have hdiv : 0 ≤ ‖x‖ ^ α / (θ * r ^ α) :=
    div_nonneg (Real.rpow_nonneg (norm_nonneg x) α) (mul_pos hθ (Real.rpow_pos_of_pos hr α)).le
  exact div_nonneg ha0 (by linarith)

/-- Conditional transmission success probability product formula
`e^{-\theta r^\alpha / \rho} \prod_{i \in S} \left(1 - \frac{a_i}{1 + \|X_i\|^\alpha /
(\theta r^\alpha)}\right)`. -/
def condSuccessProbProduct {ι : Type*} (S : Finset ι) (θ r α ρ : ℝ) (a : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(θ * r ^ α / ρ)) * ∏ i ∈ S, interfererFactor θ r α (a i) (X i)

/-- Unfolding identity for `condSuccessProbProduct`. -/
theorem condSuccessProbProduct_def {ι : Type*} (S : Finset ι) (θ r α ρ : ℝ) (a : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 2)) :
    condSuccessProbProduct S θ r α ρ a X =
      Real.exp (-(θ * r ^ α / ρ)) * ∏ i ∈ S, interfererFactor θ r α (a i) (X i) := by rfl

/-- With no interferers, `condSuccessProbProduct` equals `\exp(-\theta r^\alpha / \rho)`. -/
@[simp]
theorem condSuccessProbProduct_empty {ι : Type*} (θ r α ρ : ℝ) (a : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 2)) :
    condSuccessProbProduct (∅ : Finset ι) θ r α ρ a X = Real.exp (-(θ * r ^ α / ρ)) := by
  simp [condSuccessProbProduct_def]

/-! ### 2. Rayleigh Survival and Single-Interferer Laplace Factor -/

/-- Conditional on total co-channel interference `I \ge 0`, the probability that the desired link
with Rayleigh fading `H_{00} \sim \mathrm{Exp}(1)` achieves SINR above `\theta` equals
`\exp(-\theta r^\alpha / \rho) \exp(-\theta r^\alpha I)`. -/
theorem rayleigh_survival_given_interference {r α ρ θ I : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hθ : 0 ≤ θ) (hI : 0 ≤ I) :
    (expMeasure 1).real {h : ℝ | θ < h * r ^ (-α) / (I + 1 / ρ)} =
      Real.exp (-(θ * r ^ α / ρ)) * Real.exp (-(θ * r ^ α * I)) := by
  have hden : 0 < I + 1 / ρ := by positivity
  have hr_neg : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr (-α)
  have hr_inv : (r ^ (-α))⁻¹ = r ^ α := by rw [Real.rpow_neg hr.le, inv_inv]
  have hset : {h : ℝ | θ < h * r ^ (-α) / (I + 1 / ρ)} = Ioi (θ * r ^ α * (I + 1 / ρ)) := by
    ext h
    simp only [mem_ofPred_eq, mem_Ioi]
    rw [lt_div_iff₀ hden, ← div_lt_iff₀ hr_neg, div_eq_mul_inv, hr_inv]
    ring_nf
  have hnonneg : 0 ≤ θ * r ^ α * (I + 1 / ρ) := by positivity
  rw [hset, measureReal_Ioi_expMeasure one_pos, ite_eq_left_iff.mpr (fun h ↦ (h hnonneg).elim),
    one_mul, ← Real.exp_add]
  congr 1; ring

/-- For a single interferer at location `x \in \mathbb{R}^2 \setminus \{0\}` with Rayleigh fading
`H \sim \mathrm{Exp}(1)` and independent Bernoulli activity indicator `\nu \sim \mathrm{Ber}(a)`,
the iterated Laplace integral equals `interfererFactor θ r α a x`. -/
theorem single_interferer_laplace_factor {θ r α : ℝ} (hθ : 0 < θ) (hr : 0 < r)
    (a : unitInterval) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≠ 0) :
    (∫ ν : ℝ, (∫ h : ℝ, Real.exp (-(θ * r ^ α * ‖x‖ ^ (-α) * ν) * h) ∂(expMeasure 1))
      ∂(bernoulliMeasure (1 : ℝ) 0 a)) =
      interfererFactor θ r α (a : ℝ) x := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
  have hr_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hxn_pos : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hx_pos α
  have hxneg_pos : 0 < ‖x‖ ^ (-α) := Real.rpow_pos_of_pos hx_pos (-α)
  rw [integral_bernoulliMeasure (1 : ℝ) 0 a]
  simp only [smul_eq_mul, mul_one, mul_zero, neg_zero, zero_mul, Real.exp_zero,
    integral_const, probReal_univ]
  have ht_lt : -(θ * r ^ α * ‖x‖ ^ (-α)) < 1 := by
    have : 0 < θ * r ^ α * ‖x‖ ^ (-α) := by positivity
    linarith
  have hmgf := mgf_id_expMeasure one_pos (t := -(θ * r ^ α * ‖x‖ ^ (-α))) ht_lt
  simp only [mgf, id] at hmgf
  rw [hmgf, interfererFactor_def, Real.rpow_neg (norm_nonneg x)]
  have h1 : 1 - -(θ * r ^ α * (‖x‖ ^ α)⁻¹) ≠ 0 := by
    have : 0 < θ * r ^ α * (‖x‖ ^ α)⁻¹ := by positivity
    linarith
  have h2 : 1 + ‖x‖ ^ α / (θ * r ^ α) ≠ 0 := by positivity
  have h3 : ‖x‖ ^ α + θ * r ^ α ≠ 0 := by positivity
  field_simp [hθ.ne', hr_pos.ne', hxn_pos.ne', h1, h2, h3]
  ring

private theorem ae_nonneg_bernoulliMeasure (a : unitInterval) :
    ∀ᵐ ν : ℝ ∂bernoulliMeasure (1 : ℝ) 0 a, 0 ≤ ν := by
  rw [ae_iff]
  have hcompl : {ν : ℝ | ¬ (0 ≤ ν)} = (Ici (0 : ℝ))ᶜ := rfl
  rw [hcompl, prob_compl_eq_zero_iff measurableSet_Ici]
  exact bernoulliMeasure_apply_of_mem_of_mem a measurableSet_Ici zero_le_one le_rfl

private theorem ae_nonneg_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Ω → ℝ} {a : unitInterval} (hν : HasLaw ν (bernoulliMeasure (1 : ℝ) 0 a) P) :
    ∀ᵐ ω ∂P, 0 ≤ ν ω :=
  (ae_map_iff hν.aemeasurable measurableSet_Ici).1 (hν.map_eq ▸ ae_nonneg_bernoulliMeasure a)

/-- On a probability space `(Ω, P)`, if `H \sim \mathrm{Exp}(1)` and `\nu \sim \mathrm{Ber}(a)`
are independent, then `\mathbb{E}[\exp(-\theta r^\alpha \|x\|^{-\alpha} H \nu)]` equals
`interfererFactor θ r α a x`. -/
theorem integral_exp_neg_single_interferer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ r α : ℝ} (hθ : 0 < θ) (hr : 0 < r)
    (a : unitInterval) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≠ 0)
    {H ν : Ω → ℝ} (hH : HasLaw H (expMeasure 1) P)
    (hν : HasLaw ν (bernoulliMeasure (1 : ℝ) 0 a) P) (hind : IndepFun H ν P) :
    ∫ ω, Real.exp (-(θ * r ^ α * ‖x‖ ^ (-α) * H ω * ν ω)) ∂P =
      interfererFactor θ r α (a : ℝ) x := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hpair : HasLaw (fun ω ↦ (H ω, ν ω))
      ((expMeasure 1).prod (bernoulliMeasure (1 : ℝ) 0 a)) P :=
    hind.hasLaw_prod hH hν
  let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(θ * r ^ α * ‖x‖ ^ (-α) * p.1 * p.2))
  have hf_cont : Continuous f := by fun_prop
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(expMeasure 1).prod (bernoulliMeasure (1 : ℝ) 0 a), 0 ≤ p.1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 1)).mono fun _ hx ↦ hx.le
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(expMeasure 1).prod (bernoulliMeasure (1 : ℝ) 0 a), 0 ≤ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_bernoulliMeasure a)
  have hf_int : Integrable f ((expMeasure 1).prod (bernoulliMeasure (1 : ℝ) 0 a)) := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable 1 ?_
    filter_upwards [h1, h2] with p hp1 hp2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hc : 0 ≤ θ * r ^ α * ‖x‖ ^ (-α) :=
      mul_nonneg (mul_nonneg hθ.le (Real.rpow_pos_of_pos hr α).le)
        (Real.rpow_pos_of_pos hx_pos (-α)).le
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hc hp1) hp2)
  calc
    ∫ ω, Real.exp (-(θ * r ^ α * ‖x‖ ^ (-α) * H ω * ν ω)) ∂P
      = ∫ p, f p ∂((expMeasure 1).prod (bernoulliMeasure (1 : ℝ) 0 a)) :=
        hpair.integral_comp hf_cont.aestronglyMeasurable
    _ = ∫ ν₀ : ℝ, (∫ h : ℝ, f (h, ν₀) ∂(expMeasure 1)) ∂(bernoulliMeasure (1 : ℝ) 0 a) :=
      integral_prod_symm f hf_int
    _ = ∫ ν₀ : ℝ, (∫ h : ℝ, Real.exp (-(θ * r ^ α * ‖x‖ ^ (-α) * ν₀) * h) ∂(expMeasure 1))
          ∂(bernoulliMeasure (1 : ℝ) 0 a) := by
      congr 1; ext ν₀; congr 1; ext h; simp only [f]; congr 1; ring
    _ = interfererFactor θ r α (a : ℝ) x := single_interferer_laplace_factor hθ hr a hx

/-! ### 3. Finite and Countable-Interferer Lemma 2, and Non-Vacuity Witness -/

private theorem measureReal_exp_ge_mul_add_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h₀ I : Ω → ℝ}
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hI_meas : AEMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I)
    (hind : IndepFun h₀ I P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P.real {ω | a * (I ω + b) ≤ h₀ ω} =
      Real.exp (-(a * b)) * ∫ ω, Real.exp (-(a * I ω)) ∂P := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ := hh₀.isProbabilityMeasure
  let h₀' := hh₀.aemeasurable.mk h₀
  let I' := hI_meas.mk I
  have hh₀' : Measurable h₀' := hh₀.aemeasurable.measurable_mk
  have hI' : Measurable I' := hI_meas.measurable_mk
  have hh₀_ae : h₀ =ᵐ[P] h₀' := hh₀.aemeasurable.ae_eq_mk
  have hI_ae : I =ᵐ[P] I' := hI_meas.ae_eq_mk
  let μI : Measure ℝ := P.map I'
  have _ : IsProbabilityMeasure μI :=
    (Measure.isProbabilityMeasure_map_iff hI'.aemeasurable).mpr inferInstance
  have hpair : HasLaw (fun ω ↦ (h₀' ω, I' ω)) ((expMeasure 1).prod μI) P :=
    (hind.congr hh₀_ae hI_ae).hasLaw_prod (hh₀.congr hh₀_ae.symm) (hasLaw_map hI'.aemeasurable)
  have hset_ae :
      ({ω | a * (I ω + b) ≤ h₀ ω} : Set Ω) =ᵐ[P] {ω | a * (I' ω + b) ≤ h₀' ω} := by
    filter_upwards [hh₀_ae, hI_ae] with ω h0 h1
    rw [h0, h1]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | a * (p.2 + b) ≤ p.1}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_const.mul (measurable_snd.add measurable_const)) measurable_fst
  have hP_eq : P {ω | a * (I' ω + b) ≤ h₀' ω} = ((expMeasure 1).prod μI) S := by
    have hpre : (fun ω ↦ (h₀' ω, I' ω)) ⁻¹' S = {ω | a * (I' ω + b) ≤ h₀' ω} := rfl
    rw [← hpre, ← Measure.map_apply (hh₀'.prodMk hI') hS, hpair.map_eq]
  have hIci_Ioi : ∀ c : ℝ, (expMeasure 1) (Ici c) = (expMeasure 1) (Ioi c) := fun c ↦ by
    refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
    have hsub : Ici c ⊆ ({c} : Set ℝ) ∪ Ioi c := fun x hx ↦
      (lt_or_eq_of_le hx).elim Or.inr (fun h ↦ Or.inl h.symm)
    calc
      (expMeasure 1) (Ici c) ≤ (expMeasure 1) (({c} : Set ℝ) ∪ Ioi c) := measure_mono hsub
      _ ≤ (expMeasure 1) {c} + (expMeasure 1) (Ioi c) := measure_union_le _ _
      _ = (expMeasure 1) (Ioi c) := by rw [measure_singleton, zero_add]
  have hμI_nn : ∀ᵐ y ∂μI, 0 ≤ y := by
    have hI'_nn : 0 ≤ᵐ[P] I' := by
      filter_upwards [hI_nn, hI_ae] with ω hnn heq
      exact heq ▸ hnn
    exact (ae_map_iff hI'.aemeasurable measurableSet_Ici).2 hI'_nn
  have hprod_eq : ((expMeasure 1).prod μI) S =
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * (y + b)))) ∂μI := by
    rw [Measure.prod_apply_symm hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hμI_nn] with y hy
    have hpre_y : (fun x : ℝ ↦ (x, y)) ⁻¹' S = Ici (a * (y + b)) := rfl
    have hnn : 0 ≤ a * (y + b) := mul_nonneg ha (add_nonneg hy hb)
    rw [hpre_y, hIci_Ioi, measure_Ioi_expMeasure one_pos,
      ite_eq_left_iff.mpr (fun h ↦ (h hnn).elim), one_mul]
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(a * (y + b)))
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g μI := by
    refine Integrable.of_bound hg_cont.aestronglyMeasurable 1 ?_
    filter_upwards [hμI_nn] with y hy
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ha (add_nonneg hy hb))
  have hg_nn : 0 ≤ᵐ[μI] g := Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have hint_eq : ∫ y, g y ∂μI = Real.exp (-(a * b)) * ∫ ω, Real.exp (-(a * I ω)) ∂P := by
    calc
      ∫ y, g y ∂μI = ∫ ω, g (I' ω) ∂P :=
        ((hasLaw_map hI'.aemeasurable).integral_comp hg_cont.aestronglyMeasurable).symm
      _ = ∫ ω, Real.exp (-(a * b)) * Real.exp (-(a * I' ω)) ∂P := by
        congr 1; ext ω; simp only [g, ← Real.exp_add]; congr 1; ring
      _ = Real.exp (-(a * b)) * ∫ ω, Real.exp (-(a * I' ω)) ∂P := integral_const_mul _ _
      _ = Real.exp (-(a * b)) * ∫ ω, Real.exp (-(a * I ω)) ∂P := by
        congr 1
        exact integral_congr_ae (hI_ae.symm.mono fun ω h ↦ by simp only [h])
  rw [measureReal_congr hset_ae, measureReal_def, hP_eq, hprod_eq,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le), hint_eq]

private theorem integral_exp_neg_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Y : ι → Ω → ℝ} (hind : iIndepFun Y P)
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (s : ℝ) :
    ∫ ω, Real.exp (-(s * ∑ i : ι, Y i ω)) ∂P = ∏ i : ι, ∫ ω, Real.exp (-(s * Y i ω)) ∂P := by
  have hprod : (fun ω ↦ Real.exp (-(s * ∑ i : ι, Y i ω))) =
      fun ω ↦ ∏ i : ι, Real.exp (-(s * Y i ω)) := by
    ext ω
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hprod]
  exact hind.integral_fun_prod_comp hY_meas
    fun _ ↦ (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(s * y))).aestronglyMeasurable

private theorem measureReal_exp_gt_mul_add_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h₀ I : Ω → ℝ}
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hI_meas : AEMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I)
    (hind : IndepFun h₀ I P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P.real {ω | a * (I ω + b) < h₀ ω} =
      Real.exp (-(a * b)) * ∫ ω, Real.exp (-(a * I ω)) ∂P := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ := hh₀.isProbabilityMeasure
  let h₀' := hh₀.aemeasurable.mk h₀
  let I' := hI_meas.mk I
  have hh₀' : Measurable h₀' := hh₀.aemeasurable.measurable_mk
  have hI' : Measurable I' := hI_meas.measurable_mk
  have hh₀_ae : h₀ =ᵐ[P] h₀' := hh₀.aemeasurable.ae_eq_mk
  have hI_ae : I =ᵐ[P] I' := hI_meas.ae_eq_mk
  let μI : Measure ℝ := P.map I'
  have _ : IsProbabilityMeasure μI :=
    (Measure.isProbabilityMeasure_map_iff hI'.aemeasurable).mpr inferInstance
  have hpair : HasLaw (fun ω ↦ (h₀' ω, I' ω)) ((expMeasure 1).prod μI) P :=
    (hind.congr hh₀_ae hI_ae).hasLaw_prod (hh₀.congr hh₀_ae.symm) (hasLaw_map hI'.aemeasurable)
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = a * (p.2 + b)}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun measurable_fst (measurable_const.mul (measurable_snd.add measurable_const))
  have hD_zero : ((expMeasure 1).prod μI) D = 0 := by
    rw [Measure.prod_apply_symm hD]
    have hsec : ∀ y : ℝ, (expMeasure 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' D) = 0 := fun y ↦ by
      have : (fun x : ℝ ↦ (x, y)) ⁻¹' D = {a * (y + b)} := rfl
      rw [this, measure_singleton]
    simp [hsec]
  have hdiag_zero : P {ω | h₀' ω = a * (I' ω + b)} = 0 := by
    have hpre : (fun ω ↦ (h₀' ω, I' ω)) ⁻¹' D = {ω | h₀' ω = a * (I' ω + b)} := rfl
    rw [← hpre, ← Measure.map_apply (hh₀'.prodMk hI') hD, hpair.map_eq, hD_zero]
  have hae_ne : ∀ᵐ ω ∂P, h₀ ω ≠ a * (I ω + b) := by
    have hae' : ∀ᵐ ω ∂P, h₀' ω ≠ a * (I' ω + b) := by
      rw [ae_iff]; simpa only [not_not] using hdiag_zero
    filter_upwards [hae', hh₀_ae, hI_ae] with ω hne h0 h1
    rwa [h0, h1]
  have hset_ae :
      ({ω | a * (I ω + b) < h₀ ω} : Set Ω) =ᵐ[P] {ω | a * (I ω + b) ≤ h₀ ω} := by
    filter_upwards [hae_ne] with ω hne
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (Ne.symm hne)⟩
  rw [measureReal_congr hset_ae]
  exact measureReal_exp_ge_mul_add_of_indepFun hh₀ hI_meas hI_nn hind ha hb

private theorem integral_exp_neg_finset_interference {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : Finset ι) {θ r α : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (a : ι → unitInterval)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (hX : ∀ i ∈ S, ‖X i‖ ≠ 0)
    {H ν : ι → Ω → ℝ} (hH : ∀ i ∈ S, HasLaw (H i) (expMeasure 1) P)
    (hν : ∀ i ∈ S, HasLaw (ν i) (bernoulliMeasure (1 : ℝ) 0 (a i)) P)
    (hHν_indep : ∀ i ∈ S, IndepFun (H i) (ν i) P)
    (hI_indep : iIndepFun (fun i : S ↦ fun ω ↦ H i.1 ω * ν i.1 ω * ‖X i.1‖ ^ (-α)) P) :
    ∫ ω, Real.exp (-(θ * r ^ α * ∑ i ∈ S, H i ω * ν i ω * ‖X i‖ ^ (-α))) ∂P =
      ∏ i ∈ S, interfererFactor θ r α (a i : ℝ) (X i) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)
  have hY_meas : ∀ i ∈ S, AEMeasurable (Y i) P := fun i hi ↦
    ((hH i hi).aemeasurable.mul (hν i hi).aemeasurable).mul aemeasurable_const
  have hsum_coe : (fun ω ↦ Real.exp (-(θ * r ^ α * ∑ i ∈ S, Y i ω))) =
      fun ω ↦ Real.exp (-(θ * r ^ α * ∑ i : S, Y i.1 ω)) := by
    ext ω; congr 3; exact (Finset.sum_coe_sort S fun i ↦ Y i ω).symm
  rw [hsum_coe,
    integral_exp_neg_sum_of_iIndepFun hI_indep (fun i ↦ hY_meas i.1 i.2) (θ * r ^ α),
    ← Finset.prod_coe_sort S (fun i ↦ interfererFactor θ r α (a i : ℝ) (X i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hrewrite : (fun ω ↦ Real.exp (-(θ * r ^ α * Y i.1 ω))) =
      fun ω ↦ Real.exp (-(θ * r ^ α * ‖X i.1‖ ^ (-α) * H i.1 ω * ν i.1 ω)) := by
    ext ω; congr 1; simp only [Y]; ring
  rw [hrewrite]
  exact integral_exp_neg_single_interferer hθ hr (a i.1) (hX i.1 i.2)
    (hH i.1 i.2) (hν i.1 i.2) (hHν_indep i.1 i.2)

private theorem condTxSuccessProb_exp_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ r α ρ : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hρ : 0 < ρ) {H₀₀ I : Ω → ℝ}
    (hH₀₀ : HasLaw H₀₀ (expMeasure 1) P) (hI_meas : AEMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I)
    (hind : IndepFun H₀₀ I P) :
    condTxSuccessProb P (fun ω ↦ H₀₀ ω * r ^ (-α) / (I ω + 1 / ρ)) θ =
      Real.exp (-(θ * r ^ α / ρ)) * ∫ ω, Real.exp (-(θ * r ^ α * I ω)) ∂P := by
  have hr_neg : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr (-α)
  have hr_inv : (r ^ (-α))⁻¹ = r ^ α := by rw [Real.rpow_neg hr.le, inv_inv]
  have ha_nn : 0 ≤ θ * r ^ α := mul_nonneg hθ.le (Real.rpow_pos_of_pos hr α).le
  have hset_ae :
      ({ω | θ < H₀₀ ω * r ^ (-α) / (I ω + 1 / ρ)} : Set Ω) =ᵐ[P]
        {ω | θ * r ^ α * (I ω + 1 / ρ) < H₀₀ ω} := by
    filter_upwards [hI_nn] with ω (hIω : 0 ≤ I ω)
    have hden : 0 < I ω + 1 / ρ := by positivity
    rw [lt_div_iff₀ hden, ← div_lt_iff₀ hr_neg, div_eq_mul_inv, hr_inv]
    constructor <;> intro h <;> linarith
  rw [condTxSuccessProb_def, measureReal_congr hset_ae,
    measureReal_exp_gt_mul_add_of_indepFun hH₀₀ hI_meas hI_nn hind ha_nn (by positivity)]
  congr 2; ring

/-- Finite-interferer conditional transmission success probability identity: for independent
Rayleigh fading `H_{00}, H_i \sim \mathrm{Exp}(1)` and independent Bernoulli interferer activity
`\nu_i \sim \mathrm{Ber}(a_i)`, the conditional transmission success probability equals
`condSuccessProbProduct`. -/
theorem lemma2_condSuccessProb_of_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Finset ι) {θ r α ρ : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (hρ : 0 < ρ)
    (a : ι → unitInterval) (X : ι → EuclideanSpace ℝ (Fin 2)) (hX : ∀ i ∈ S, ‖X i‖ ≠ 0)
    {H₀₀ : Ω → ℝ} {H ν : ι → Ω → ℝ}
    (hH₀₀ : HasLaw H₀₀ (expMeasure 1) P)
    (hH : ∀ i ∈ S, HasLaw (H i) (expMeasure 1) P)
    (hν : ∀ i ∈ S, HasLaw (ν i) (bernoulliMeasure (1 : ℝ) 0 (a i)) P)
    (hHν_indep : ∀ i ∈ S, IndepFun (H i) (ν i) P)
    (hI_indep : iIndepFun (fun i : S ↦ fun ω ↦ H i.1 ω * ν i.1 ω * ‖X i.1‖ ^ (-α)) P)
    (h0_indep : IndepFun H₀₀ (fun ω ↦ ∑ i ∈ S, H i ω * ν i ω * ‖X i‖ ^ (-α)) P) :
    condTxSuccessProb P
      (fun ω ↦ typicalSINR S r α ρ (H₀₀ ω) (fun i ↦ H i ω) (fun i ↦ ν i ω) X) θ =
      condSuccessProbProduct S θ r α ρ (fun i ↦ (a i : ℝ)) X := by
  let Y : ι → Ω → ℝ := fun i ω ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)
  have hY_meas : ∀ i ∈ S, AEMeasurable (Y i) P := fun i hi ↦
    ((hH i hi).aemeasurable.mul (hν i hi).aemeasurable).mul aemeasurable_const
  have hY_nn : ∀ i ∈ S, 0 ≤ᵐ[P] Y i := fun i hi ↦ by
    filter_upwards [ae_pos_of_hasLaw_expMeasure (hH i hi),
      ae_nonneg_of_hasLaw_bernoulli (hν i hi)] with ω hHpos hνnn
    exact mul_nonneg (mul_nonneg hHpos.le hνnn) (Real.rpow_nonneg (norm_nonneg (X i)) (-α))
  have hI_meas : AEMeasurable (fun ω ↦ ∑ i ∈ S, Y i ω) P :=
    Finset.aemeasurable_fun_sum S fun i hi ↦ hY_meas i hi
  have hI_nn : 0 ≤ᵐ[P] (fun ω ↦ ∑ i ∈ S, Y i ω) :=
    ((ae_ball_iff S.countable_toSet).2 hY_nn).mono fun _ hω ↦ Finset.sum_nonneg hω
  simp_rw [typicalSINR_def]
  rw [condTxSuccessProb_exp_div hθ hr hρ hH₀₀ hI_meas hI_nn h0_indep,
    integral_exp_neg_finset_interference S hθ hr a X hX hH hν hHν_indep hI_indep,
    condSuccessProbProduct_def]

/-- Product of the thermal-noise survival factor and individual interferer Laplace integrals
equals `condSuccessProbProduct`. -/
theorem lemma2_condSuccessProb {ι : Type*} (S : Finset ι) {θ r α ρ : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (hρ : 0 < ρ) (a : ι → unitInterval)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (hX : ∀ i ∈ S, ‖X i‖ ≠ 0) :
    (expMeasure 1).real {h : ℝ | θ < h * r ^ (-α) / (0 + 1 / ρ)} *
      (∏ i ∈ S, ∫ ν : ℝ, (∫ h : ℝ, Real.exp (-(θ * r ^ α * ‖X i‖ ^ (-α) * ν) * h)
        ∂(expMeasure 1)) ∂(bernoulliMeasure (1 : ℝ) 0 (a i))) =
      condSuccessProbProduct S θ r α ρ (fun i ↦ (a i : ℝ)) X := by
  rw [rayleigh_survival_given_interference hr hρ hθ.le le_rfl, mul_zero, neg_zero, Real.exp_zero,
    mul_one, condSuccessProbProduct_def]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ single_interferer_laplace_factor hθ hr (a i) (hX i hi)

/-- Countable-interferer conditional transmission success probability identity: the finite products
`condSuccessProbProduct (Finset.range N)` converge to the conditional transmission success
probability with infinite interferer series `\sum'_{i=0}^\infty H_i \nu_i \|X_i\|^{-\alpha}`. -/
theorem lemma2_condSuccessProb_infinite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ r α ρ : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (hρ : 0 < ρ)
    (a : ℕ → unitInterval) (X : ℕ → EuclideanSpace ℝ (Fin 2)) (hX : ∀ i, ‖X i‖ ≠ 0)
    {H₀₀ : Ω → ℝ} {H ν : ℕ → Ω → ℝ}
    (hH₀₀ : HasLaw H₀₀ (expMeasure 1) P)
    (hH : ∀ i, HasLaw (H i) (expMeasure 1) P)
    (hν : ∀ i, HasLaw (ν i) (bernoulliMeasure (1 : ℝ) 0 (a i)) P)
    (hHν_indep : ∀ i, IndepFun (H i) (ν i) P)
    (hI_indep : iIndepFun (fun i : ℕ ↦ fun ω ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)) P)
    (h0_indep : IndepFun H₀₀ (fun ω ↦ ∑' i, H i ω * ν i ω * ‖X i‖ ^ (-α)) P)
    (hsummable : ∀ᵐ ω ∂P, Summable fun i ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)) :
    Tendsto
      (fun N : ℕ ↦ condSuccessProbProduct (Finset.range N) θ r α ρ (fun i ↦ (a i : ℝ)) X)
      atTop
      (𝓝 (condTxSuccessProb P
        (fun ω ↦ H₀₀ ω * r ^ (-α) /
          ((∑' i, H i ω * ν i ω * ‖X i‖ ^ (-α)) + 1 / ρ)) θ)) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)
  let I : Ω → ℝ := fun ω ↦ ∑' i, Y i ω
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦
    ((hH i).aemeasurable.mul (hν i).aemeasurable).mul aemeasurable_const
  have hY_all_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ Y i ω := ae_all_iff.2 fun i ↦ by
    filter_upwards [ae_pos_of_hasLaw_expMeasure (hH i),
      ae_nonneg_of_hasLaw_bernoulli (hν i)] with ω hHpos hνnn
    exact mul_nonneg (mul_nonneg hHpos.le hνnn) (Real.rpow_nonneg (norm_nonneg (X i)) (-α))
  have hI_meas : AEMeasurable I P := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun N ω ↦ ∑ i ∈ Finset.range N, Y i ω)
      (fun N ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ hY_meas i) ?_
    filter_upwards [hsummable] with ω hω using hω.hasSum.tendsto_sum_nat
  have hI_nn : 0 ≤ᵐ[P] I := hY_all_nn.mono fun _ hω ↦ tsum_nonneg hω
  have ha_nn : 0 ≤ θ * r ^ α := mul_nonneg hθ.le (Real.rpow_pos_of_pos hr α).le
  have hterm_eq : ∀ N : ℕ,
      condSuccessProbProduct (Finset.range N) θ r α ρ (fun i ↦ (a i : ℝ)) X =
        Real.exp (-(θ * r ^ α / ρ)) *
          ∫ ω, Real.exp (-(θ * r ^ α * ∑ i ∈ Finset.range N, Y i ω)) ∂P := fun N ↦ by
    rw [condSuccessProbProduct_def,
      ← integral_exp_neg_finset_interference (Finset.range N) hθ hr a X (fun i _ ↦ hX i)
        (fun i _ ↦ hH i) (fun i _ ↦ hν i) (fun i _ ↦ hHν_indep i)
        (hI_indep.precomp Subtype.val_injective)]
  rw [condTxSuccessProb_exp_div hθ hr hρ hH₀₀ hI_meas hI_nn h0_indep]
  simp_rw [hterm_eq]
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(θ * r ^ α * y)))
      |>.aestronglyMeasurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum _ fun i _ ↦ hY_meas i))
    (integrable_const (1 : ℝ)) ?_ ?_)
  · intro N
    filter_upwards [hY_all_nn] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ha_nn (Finset.sum_nonneg fun i _ ↦ hω i))
  · filter_upwards [hsummable] with ω hω
    have hcont : Continuous (fun y : ℝ ↦ Real.exp (-(θ * r ^ α * y))) := by fun_prop
    exact (hcont.tendsto (I ω)).comp hω.hasSum.tendsto_sum_nat

private theorem indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  rw [Measure.map_id', (measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]

private theorem indepFun_comp_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : Ω → Ω'} {f₁ : Ω' → α} {f₂ : Ω' → β}
    (hmp : MeasurePreserving g P Q) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hind : IndepFun f₁ f₂ Q) :
    IndepFun (f₁ ∘ g) (f₂ ∘ g) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf₁.comp hmp.measurable).aemeasurable
    (hf₂.comp hmp.measurable).aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable] at hind
  have h1 : P.map (fun ω ↦ ((f₁ ∘ g) ω, (f₂ ∘ g) ω)) = Q.map (fun x ↦ (f₁ x, f₂ x)) := by
    change P.map ((fun x ↦ (f₁ x, f₂ x)) ∘ g) = _
    rw [← Measure.map_map (hf₁.prodMk hf₂) hmp.measurable, hmp.map_eq]
  have h2 : P.map (f₁ ∘ g) = Q.map f₁ := by
    rw [← Measure.map_map hf₁ hmp.measurable, hmp.map_eq]
  have h3 : P.map (f₂ ∘ g) = Q.map f₂ := by
    rw [← Measure.map_map hf₂ hmp.measurable, hmp.map_eq]
  rw [h1, h2, h3, hind]

private theorem iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : Ω → Ω'} {f : ∀ i, Ω' → β i}
    (hmp : MeasurePreserving g P Q) (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f Q) :
    iIndepFun (fun i ↦ f i ∘ g) P := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ (hf i).comp hmp.measurable]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hf] at hind
  have hL : P.map (fun ω i ↦ (f i ∘ g) ω) = Q.map (fun x i ↦ f i x) := by
    change P.map ((fun x i ↦ f i x) ∘ g) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hf) hmp.measurable, hmp.map_eq]
  have hR : (fun i ↦ P.map (f i ∘ g)) = fun i ↦ Q.map (f i) := by
    ext i : 1; rw [← Measure.map_map (hf i) hmp.measurable, hmp.map_eq]
  rw [hL, hR, hind]

/-- Concrete joint non-vacuity witness for `lemma2_condSuccessProb_of_indep`: constructs an
explicit product probability space `Ω = ℝ × (Fin 2 → ℝ × ℝ)` with `S = Finset.univ : Finset
(Fin 2)`, `r = 5/2`, `α = 19/5`, `θ = 1`, `ρ = 10`, and constant active probability `a = 3/10`
satisfying all hypotheses simultaneously. -/
theorem exists_lemma2_witness :
    let S : Finset (Fin 2) := Finset.univ
    let r : ℝ := 5 / 2
    let α : ℝ := 19 / 5
    let θ : ℝ := 1
    let ρ : ℝ := 10
    let a : Fin 2 → unitInterval := fun _ ↦ ⟨3 / 10, by norm_num, by norm_num⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (H₀₀ : Ω → ℝ) (H ν : Fin 2 → Ω → ℝ),
      0 < θ ∧ 0 < r ∧ 0 < ρ ∧ (∀ i ∈ S, ‖X i‖ ≠ 0) ∧
      HasLaw H₀₀ (expMeasure 1) P ∧
      (∀ i ∈ S, HasLaw (H i) (expMeasure 1) P) ∧
      (∀ i ∈ S, HasLaw (ν i) (bernoulliMeasure (1 : ℝ) 0 (a i)) P) ∧
      (∀ i ∈ S, IndepFun (H i) (ν i) P) ∧
      iIndepFun (fun i : S ↦ fun ω ↦ H i.1 ω * ν i.1 ω * ‖X i.1‖ ^ (-α)) P ∧
      IndepFun H₀₀ (fun ω ↦ ∑ i ∈ S, H i ω * ν i ω * ‖X i‖ ^ (-α)) P := by
  intro S r α θ ρ a
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let a₀ : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
  let μpair : Measure (ℝ × ℝ) := (expMeasure 1).prod (bernoulliMeasure (1 : ℝ) 0 a₀)
  let μpi : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ : Fin 2 ↦ μpair
  let P : Measure (ℝ × (Fin 2 → ℝ × ℝ)) := (expMeasure 1).prod μpi
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ PiLp.single 2 i (1 : ℝ)
  let H₀₀ : ℝ × (Fin 2 → ℝ × ℝ) → ℝ := Prod.fst
  let H : Fin 2 → ℝ × (Fin 2 → ℝ × ℝ) → ℝ := fun i ω ↦ (ω.2 i).1
  let ν : Fin 2 → ℝ × (Fin 2 → ℝ × ℝ) → ℝ := fun i ω ↦ (ω.2 i).2
  have hmp_snd : MeasurePreserving Prod.snd P μpi := measurePreserving_snd
  have hmp_coord : ∀ i : Fin 2, MeasurePreserving (fun ω : ℝ × (Fin 2 → ℝ × ℝ) ↦ ω.2 i) P μpair :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ μpair) i).comp hmp_snd
  refine ⟨ℝ × (Fin 2 → ℝ × ℝ), inferInstance, P, inferInstance, X, H₀₀, H, ν,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; simp [X, PiLp.norm_single]
  · exact ⟨measurable_fst.aemeasurable,
      (measurePreserving_fst (μ := expMeasure 1) (ν := μpi)).map_eq⟩
  · intro i _
    have hmp : MeasurePreserving (H i) P (expMeasure 1) :=
      measurePreserving_fst.comp (hmp_coord i)
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  · intro i _
    have hmp : MeasurePreserving (ν i) P (bernoulliMeasure (1 : ℝ) 0 a₀) :=
      measurePreserving_snd.comp (hmp_coord i)
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  · intro i _
    exact indepFun_comp_measurePreserving (hmp_coord i) measurable_fst measurable_snd
      (indepFun_fst_snd_prod (expMeasure 1) (bernoulliMeasure (1 : ℝ) 0 a₀))
  · have hind_pi : iIndepFun (fun i : Fin 2 ↦ fun z : Fin 2 → ℝ × ℝ ↦
        (z i).1 * (z i).2 * ‖X i‖ ^ (-α)) μpi :=
      iIndepFun_pi (μ := fun _ : Fin 2 ↦ μpair)
        (X := fun i (p : ℝ × ℝ) ↦ p.1 * p.2 * ‖X i‖ ^ (-α)) fun i ↦
          ((measurable_fst.mul measurable_snd).mul measurable_const).aemeasurable
    have hind_P : iIndepFun (fun i : Fin 2 ↦ fun ω : ℝ × (Fin 2 → ℝ × ℝ) ↦
        H i ω * ν i ω * ‖X i‖ ^ (-α)) P :=
      iIndepFun_comp_measurePreserving hmp_snd
        (fun i ↦ ((measurable_fst.comp (measurable_pi_apply i)).mul
          (measurable_snd.comp (measurable_pi_apply i))).mul measurable_const) hind_pi
    exact hind_P.precomp Subtype.val_injective
  · have hg : Measurable (fun z : Fin 2 → ℝ × ℝ ↦ ∑ i ∈ S, (z i).1 * (z i).2 * ‖X i‖ ^ (-α)) :=
      Finset.measurable_sum S fun i _ ↦
        ((measurable_fst.comp (measurable_pi_apply i)).mul
          (measurable_snd.comp (measurable_pi_apply i))).mul measurable_const
    exact (indepFun_fst_snd_prod (expMeasure 1) μpi).comp measurable_id hg

/-- Concrete joint non-vacuity witness for `lemma2_condSuccessProb_infinite`: constructs an
explicit countable product probability space `Ω = ℝ × (ℕ → ℝ × ℝ)` via `Measure.infinitePi`
with `X i = PiLp.single 2 0 ((i : ℝ) + 1)`, `r = 5/2`, `α = 4`, `θ = 1`, `ρ = 10`, and
constant active probability `a = 3/10`, proving a.s. summability of the interference series via
Tonelli's theorem and satisfying all hypotheses simultaneously. -/
theorem exists_lemma2_infinite_witness :
    let r : ℝ := 5 / 2
    let α : ℝ := 4
    let θ : ℝ := 1
    let ρ : ℝ := 10
    let a : ℕ → unitInterval := fun _ ↦ ⟨3 / 10, by norm_num, by norm_num⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → EuclideanSpace ℝ (Fin 2))
      (H₀₀ : Ω → ℝ) (H ν : ℕ → Ω → ℝ),
      0 < θ ∧ 0 < r ∧ 0 < ρ ∧ (∀ i, ‖X i‖ ≠ 0) ∧
      HasLaw H₀₀ (expMeasure 1) P ∧
      (∀ i, HasLaw (H i) (expMeasure 1) P) ∧
      (∀ i, HasLaw (ν i) (bernoulliMeasure (1 : ℝ) 0 (a i)) P) ∧
      (∀ i, IndepFun (H i) (ν i) P) ∧
      iIndepFun (fun i : ℕ ↦ fun ω ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)) P ∧
      IndepFun H₀₀ (fun ω ↦ ∑' i, H i ω * ν i ω * ‖X i‖ ^ (-α)) P ∧
      (∀ᵐ ω ∂P, Summable fun i ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)) := by
  intro r α θ ρ a
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let a₀ : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
  let μpair : Measure (ℝ × ℝ) := (expMeasure 1).prod (bernoulliMeasure (1 : ℝ) 0 a₀)
  let μpi : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μpair
  let P : Measure (ℝ × (ℕ → ℝ × ℝ)) := (expMeasure 1).prod μpi
  let X : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ PiLp.single 2 0 ((i : ℝ) + 1)
  let H₀₀ : ℝ × (ℕ → ℝ × ℝ) → ℝ := Prod.fst
  let H : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω.2 i).1
  let ν : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω.2 i).2
  have hX_norm : ∀ i : ℕ, ‖X i‖ = (i : ℝ) + 1 := fun i ↦ by
    simp only [X, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hmp_snd : MeasurePreserving Prod.snd P μpi := measurePreserving_snd
  have hmp_coord : ∀ i : ℕ,
      MeasurePreserving (fun ω : ℝ × (ℕ → ℝ × ℝ) ↦ ω.2 i) P μpair :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μpair) i).comp hmp_snd
  have hpair_lint :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 * p.2) ∂μpair = ENNReal.ofReal (a₀ : ℝ) := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂μpair, 0 ≤ p.1 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 1)).mono fun _ hx ↦ hx.le
    have h2 : ∀ᵐ p : ℝ × ℝ ∂μpair, 0 ≤ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_bernoulliMeasure a₀)
    have hcongr : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * p.2)) =ᵐ[μpair]
        fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * ENNReal.ofReal p.2 := by
      filter_upwards [h1, h2] with p hp1 _
      exact ENNReal.ofReal_mul hp1
    rw [lintegral_congr_ae hcongr,
      MeasureTheory.lintegral_prod_mul ENNReal.measurable_ofReal.aemeasurable
        ENNReal.measurable_ofReal.aemeasurable]
    have hE_exp : ∫⁻ x : ℝ, ENNReal.ofReal x ∂expMeasure 1 = 1 := by
      have hint : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
        simpa only [pow_one] using integrable_pow_expMeasure one_pos 1
      have hnn : 0 ≤ᵐ[expMeasure 1] fun x : ℝ ↦ x :=
        (ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_id_expMeasure one_pos,
        inv_one, ENNReal.ofReal_one]
    have hE_ber : ∫⁻ y : ℝ, ENNReal.ofReal y ∂bernoulliMeasure (1 : ℝ) 0 a₀ =
        ENNReal.ofReal (a₀ : ℝ) := by
      rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, lintegral_dirac' _ ENNReal.measurable_ofReal,
        lintegral_dirac' _ ENNReal.measurable_ofReal]
      simp only [ENNReal.ofReal_one, ENNReal.ofReal_zero, smul_zero, add_zero, ENNReal.smul_def,
        smul_eq_mul, mul_one, ENNReal.ofReal_eq_coe_nnreal a₀.2.1]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (unitInterval.coe_toNNReal a₀))
    rw [hE_exp, hE_ber, one_mul]
  have hsum_rpow : Summable fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-4 : ℝ) := by
    have h := (Real.summable_nat_pow_inv (p := 4)).2 (by norm_num : 1 < (4 : ℕ))
    have h' := (summable_nat_add_iff 1).2 h
    refine h'.congr fun i ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
    norm_cast
  have hpi_summable : ∀ᵐ z : ℕ → ℝ × ℝ ∂μpi,
      Summable fun i : ℕ ↦ (z i).1 * (z i).2 * ‖X i‖ ^ (-α) := by
    let Ypi : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i z ↦ (z i).1 * (z i).2 * ‖X i‖ ^ (-α)
    have hY_meas : ∀ i : ℕ, Measurable (fun z : ℕ → ℝ × ℝ ↦ ENNReal.ofReal (Ypi i z)) := fun i ↦
      ENNReal.measurable_ofReal.comp
        (((measurable_fst.comp (measurable_pi_apply i)).mul
          (measurable_snd.comp (measurable_pi_apply i))).mul measurable_const)
    have hY_nn : ∀ᵐ z : ℕ → ℝ × ℝ ∂μpi, ∀ i : ℕ, 0 ≤ Ypi i z := ae_all_iff.2 fun i ↦ by
      have hp1 : ∀ᵐ p : ℝ × ℝ ∂μpair, 0 ≤ p.1 :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 1)).mono fun _ hx ↦ hx.le
      have hp2 : ∀ᵐ p : ℝ × ℝ ∂μpair, 0 ≤ p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_bernoulliMeasure a₀)
      have hcoord_nn : ∀ᵐ p : ℝ × ℝ ∂μpair, 0 ≤ p.1 * p.2 * ‖X i‖ ^ (-α) := by
        filter_upwards [hp1, hp2] with p h1 h2
        exact mul_nonneg (mul_nonneg h1 h2) (Real.rpow_nonneg (norm_nonneg (X i)) (-α))
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μpair) i).quasiMeasurePreserving.ae
        hcoord_nn
    have hlint_term : ∀ i : ℕ,
        ∫⁻ z, ENNReal.ofReal (Ypi i z) ∂μpi =
          ENNReal.ofReal (a₀ : ℝ) * ENNReal.ofReal (((i : ℝ) + 1) ^ (-4 : ℝ)) := fun i ↦ by
      have hf : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * p.2 * ‖X i‖ ^ (-α))) :=
        ENNReal.measurable_ofReal.comp ((measurable_fst.mul measurable_snd).mul measurable_const)
      change ∫⁻ z,
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * p.2 * ‖X i‖ ^ (-α))) (Function.eval i z) ∂μpi =
        _
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μpair) i).lintegral_comp hf]
      have hcongr : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * p.2 * ‖X i‖ ^ (-α))) =
          fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * p.2) * ENNReal.ofReal (‖X i‖ ^ (-α)) := by
        ext p
        rw [mul_comm (p.1 * p.2) _,
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg (X i)) (-α)), mul_comm]
      rw [hcongr, lintegral_mul_const _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 * p.2)), hpair_lint, hX_norm i]
    have hlint_sum : ∫⁻ z, ∑' i : ℕ, ENNReal.ofReal (Ypi i z) ∂μpi ≠ ⊤ := by
      rw [lintegral_tsum fun i ↦ (hY_meas i).aemeasurable]
      simp_rw [hlint_term]
      rw [ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (by positivity) _) hsum_rpow,
        ← ENNReal.ofReal_mul a₀.2.1]
      exact ENNReal.ofReal_ne_top
    have hsum_meas : Measurable (fun z : ℕ → ℝ × ℝ ↦ ∑' i : ℕ, ENNReal.ofReal (Ypi i z)) := by
      simp_rw [tsum_eq_iSup_sum]
      exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hY_meas i
    have hlt_top : ∀ᵐ z ∂μpi, (∑' i : ℕ, ENNReal.ofReal (Ypi i z)) < ⊤ :=
      ae_lt_top hsum_meas hlint_sum
    filter_upwards [hY_nn, hlt_top] with z hnn htop
    let f : ℕ → ℝ≥0 := fun i ↦ ⟨Ypi i z, hnn i⟩
    have hcoe : (∑' i : ℕ, (f i : ℝ≥0∞)) ≠ ⊤ := by
      have hfun : (fun i : ℕ ↦ (f i : ℝ≥0∞)) = fun i : ℕ ↦ ENNReal.ofReal (Ypi i z) := by
        funext i
        exact (ENNReal.ofReal_eq_coe_nnreal (hnn i)).symm
      rw [hfun]
      exact htop.ne
    exact NNReal.summable_coe.mpr ((ENNReal.tsum_coe_ne_top_iff_summable (f := f)).mp hcoe)
  have hsummable : ∀ᵐ ω ∂P, Summable fun i ↦ H i ω * ν i ω * ‖X i‖ ^ (-α) :=
    hmp_snd.quasiMeasurePreserving.ae hpi_summable
  refine ⟨ℝ × (ℕ → ℝ × ℝ), inferInstance, P, inferInstance, X, H₀₀, H, ν,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsummable⟩
  · intro i
    rw [hX_norm i]
    positivity
  · exact ⟨measurable_fst.aemeasurable,
      (measurePreserving_fst (μ := expMeasure 1) (ν := μpi)).map_eq⟩
  · intro i
    have hmp : MeasurePreserving (H i) P (expMeasure 1) :=
      measurePreserving_fst.comp (hmp_coord i)
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  · intro i
    have hmp : MeasurePreserving (ν i) P (bernoulliMeasure (1 : ℝ) 0 a₀) :=
      measurePreserving_snd.comp (hmp_coord i)
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  · intro i
    exact indepFun_comp_measurePreserving (hmp_coord i) measurable_fst measurable_snd
      (indepFun_fst_snd_prod (expMeasure 1) (bernoulliMeasure (1 : ℝ) 0 a₀))
  · have hind_pi : iIndepFun (fun i : ℕ ↦ fun z : ℕ → ℝ × ℝ ↦
        (z i).1 * (z i).2 * ‖X i‖ ^ (-α)) μpi :=
      iIndepFun_infinitePi (Ω := fun _ : ℕ ↦ ℝ × ℝ) (𝓧 := fun _ : ℕ ↦ ℝ)
        (P := fun _ : ℕ ↦ μpair) (X := fun i (p : ℝ × ℝ) ↦ p.1 * p.2 * ‖X i‖ ^ (-α)) fun i ↦
          (measurable_fst.mul measurable_snd).mul measurable_const
    exact iIndepFun_comp_measurePreserving hmp_snd
      (fun i ↦ ((measurable_fst.comp (measurable_pi_apply i)).mul
        (measurable_snd.comp (measurable_pi_apply i))).mul measurable_const) hind_pi
  · let g : (ℕ → ℝ × ℝ) → ℝ := fun z ↦ ∑' i : ℕ, (z i).1 * (z i).2 * ‖X i‖ ^ (-α)
    have hg : AEMeasurable g μpi := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop
        (f := fun N z ↦ ∑ i ∈ Finset.range N, (z i).1 * (z i).2 * ‖X i‖ ^ (-α))
        (fun N ↦ (Finset.measurable_sum _ fun i _ ↦
          ((measurable_fst.comp (measurable_pi_apply i)).mul
            (measurable_snd.comp (measurable_pi_apply i))).mul measurable_const).aemeasurable) ?_
      filter_upwards [hpi_summable] with z hz using hz.hasSum.tendsto_sum_nat
    exact (indepFun_fst_snd_prod (expMeasure 1) μpi).comp₀ measurable_fst.aemeasurable
      measurable_snd.aemeasurable aemeasurable_id (hmp_snd.map_eq.symm ▸ hg)

/-! ### 4. Marked-PPP Log-Attenuation Kernel and Service Rate Carrier -/

/-- Log-attenuation kernel `p = (x, \mu) \mapsto -\log(\mathrm{interfererFactor}(\theta, r, \alpha,
a(\mu), x))` valued in `[0, \infty]` for a marked planar point configuration. -/
def attenuationKernel (θ r α : ℝ) (a : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (-Real.log (interfererFactor θ r α (a p.2) p.1))

/-- Unfolding identity for `attenuationKernel`. -/
theorem attenuationKernel_def (θ r α : ℝ) (a : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    attenuationKernel θ r α a p =
      ENNReal.ofReal (-Real.log (interfererFactor θ r α (a p.2) p.1)) := by rfl

/-- Service-rate carrier on a marked point configuration `\xi` on `\mathbb{R}^2 \times \mathbb{R}`:
`\exp(-\theta r^\alpha / \rho) \exp\left(-\int \mathrm{attenuationKernel}\, d\xi\right)`. -/
def markedPPPServiceRate (θ r α ρ : ℝ) (a : ℝ → ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ :=
  Real.exp (-(θ * r ^ α / ρ)) *
    (ENNReal.expNeg (∫⁻ p, attenuationKernel θ r α a p ∂ξ) : ℝ≥0∞).toReal

/-- Unfolding identity for `markedPPPServiceRate`. -/
theorem markedPPPServiceRate_def (θ r α ρ : ℝ) (a : ℝ → ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    markedPPPServiceRate θ r α ρ a ξ =
      Real.exp (-(θ * r ^ α / ρ)) *
        (ENNReal.expNeg (∫⁻ p, attenuationKernel θ r α a p ∂ξ) : ℝ≥0∞).toReal := by rfl

/-- Measurability of `attenuationKernel θ r α a` when the active-probability map `a` is
measurable. -/
@[fun_prop]
theorem measurable_attenuationKernel (θ r α : ℝ) {a : ℝ → ℝ} (ha : Measurable a) :
    Measurable (attenuationKernel θ r α a) := by
  have hfac : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      interfererFactor θ r α (a p.2) p.1) := by
    simp only [interfererFactor_def]
    have hnorm : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖) :=
      continuous_norm.measurable.comp measurable_fst
    exact measurable_const.sub ((ha.comp measurable_snd).div
      (measurable_const.add ((hnorm.pow_const α).div_const (θ * r ^ α))))
  exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp hfac).neg

/-- Measurability of `markedPPPServiceRate θ r α ρ a` as a function of the marked configuration
measure `\xi` when `a` is measurable. -/
@[fun_prop]
theorem measurable_markedPPPServiceRate (θ r α ρ : ℝ) {a : ℝ → ℝ} (ha : Measurable a) :
    Measurable (markedPPPServiceRate θ r α ρ a) := by
  have hlint : Measurable (fun ξ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      ∫⁻ p, attenuationKernel θ r α a p ∂ξ) :=
    Measure.measurable_lintegral (measurable_attenuationKernel θ r α ha)
  have hexp : Measurable (fun ξ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      (ENNReal.expNeg (∫⁻ p, attenuationKernel θ r α a p ∂ξ) : ℝ≥0∞).toReal) :=
    ENNReal.measurable_toReal.comp
      (measurable_coe_nnreal_ennreal.comp (ENNReal.continuous_expNeg.measurable.comp hlint))
  exact measurable_const.mul hexp

/-- The marked-PPP service rate is always nonnegative. -/
theorem markedPPPServiceRate_nonneg (θ r α ρ : ℝ) (a : ℝ → ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    0 ≤ markedPPPServiceRate θ r α ρ a ξ := by
  rw [markedPPPServiceRate_def]
  exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- The marked-PPP service rate is always bounded above by the thermal-noise survival factor
`\exp(-\theta r^\alpha / \rho)`. -/
theorem markedPPPServiceRate_le_exp (θ r α ρ : ℝ) (a : ℝ → ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    markedPPPServiceRate θ r α ρ a ξ ≤ Real.exp (-(θ * r ^ α / ρ)) := by
  rw [markedPPPServiceRate_def]
  have hle : (ENNReal.expNeg (∫⁻ p, attenuationKernel θ r α a p ∂ξ) : ℝ≥0∞).toReal ≤ 1 := by
    rw [ENNReal.coe_toReal]
    exact_mod_cast ENNReal.expNeg_le_one _
  calc
    Real.exp (-(θ * r ^ α / ρ)) *
        (ENNReal.expNeg (∫⁻ p, attenuationKernel θ r α a p ∂ξ) : ℝ≥0∞).toReal
      ≤ Real.exp (-(θ * r ^ α / ρ)) * 1 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-(θ * r ^ α / ρ)) := mul_one _

/-- The marked-PPP service rate is strictly positive if and only if the integrated log-attenuation
is finite. -/
theorem markedPPPServiceRate_pos_iff (θ r α ρ : ℝ) (a : ℝ → ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    0 < markedPPPServiceRate θ r α ρ a ξ ↔
      ∫⁻ p, attenuationKernel θ r α a p ∂ξ ≠ ⊤ := by
  rw [markedPPPServiceRate_def, mul_pos_iff_of_pos_left (Real.exp_pos _), ENNReal.coe_toReal,
    NNReal.coe_pos, pos_iff_ne_zero, ne_eq, ENNReal.expNeg_eq_zero_iff]

private theorem lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ S, ν i) = ∑ i ∈ S, ∫⁻ x, f x ∂(ν i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, lintegral_add_measure, ih]

/-- Exact compatibility with Lemma 2: on a finite atomic configuration
`\xi = \sum_{i \in S} \delta_{(X_i, \mu_i)}`, `markedPPPServiceRate` equals
`condSuccessProbProduct`. -/
theorem markedPPPServiceRate_finset_sum_dirac {ι : Type*} (S : Finset ι) {θ r α ρ : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (a : ℝ → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (hX : ∀ i ∈ S, ‖X i‖ ≠ 0)
    (μ : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a (μ i) ∧ a (μ i) ≤ 1) :
    markedPPPServiceRate θ r α ρ a (∑ i ∈ S, Measure.dirac (X i, μ i)) =
      condSuccessProbProduct S θ r α ρ (fun i ↦ a (μ i)) X := by
  rw [markedPPPServiceRate_def, condSuccessProbProduct_def]
  congr 1
  rw [lintegral_finset_sum_measure]
  simp_rw [lintegral_dirac]
  rw [ENNReal.expNeg_sum, ENNReal.coe_toReal, NNReal.coe_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpos : 0 < interfererFactor θ r α (a (μ i)) (X i) :=
    interfererFactor_pos hθ hr (ha i hi).2 (hX i hi)
  have hle : interfererFactor θ r α (a (μ i)) (X i) ≤ 1 :=
    interfererFactor_le_one hθ hr (ha i hi).1 (X i)
  have hnn : 0 ≤ -Real.log (interfererFactor θ r α (a (μ i)) (X i)) :=
    neg_nonneg.mpr (Real.log_nonpos hpos.le hle)
  rw [attenuationKernel_def, ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.expNeg_coe]
  simp only [Real.coe_toNNReal', NNReal.coe_mk, neg_neg, Real.exp_log hpos]
  exact max_eq_left hpos.le

/-- Countable additivity of the marked-PPP log-attenuation integral over atomic configurations
`\xi = \sum_i \delta_{(X_i, \mu_i)}`. -/
theorem lintegral_attenuationKernel_sum_dirac {ι : Type*} (θ r α : ℝ) (a : ℝ → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (μ : ι → ℝ) :
    ∫⁻ p, attenuationKernel θ r α a p ∂(Measure.sum fun i ↦ Measure.dirac (X i, μ i)) =
      ∑' i, attenuationKernel θ r α a (X i, μ i) := by
  rw [lintegral_sum_measure]
  simp_rw [lintegral_dirac]

/-- Countable-interferer compatibility with Lemma 2: on a countable atomic marked point process
configuration `\xi = \sum_{i=0}^\infty \delta_{(X_i, \mu_i)}`, the finite-network products
`condSuccessProbProduct (Finset.range N)` converge to `markedPPPServiceRate`. -/
theorem markedPPPServiceRate_sum_dirac {θ r α ρ : ℝ} (hθ : 0 < θ) (hr : 0 < r) (a : ℝ → ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin 2)) (hX : ∀ i, ‖X i‖ ≠ 0)
    (μ : ℕ → ℝ) (ha : ∀ i, 0 ≤ a (μ i) ∧ a (μ i) ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ condSuccessProbProduct (Finset.range N) θ r α ρ (fun i ↦ a (μ i)) X)
      atTop
      (𝓝 (markedPPPServiceRate θ r α ρ a
        (Measure.sum fun i : ℕ ↦ Measure.dirac (X i, μ i)))) := by
  have hterm : ∀ N : ℕ,
      condSuccessProbProduct (Finset.range N) θ r α ρ (fun i ↦ a (μ i)) X =
        Real.exp (-(θ * r ^ α / ρ)) *
          ((ENNReal.expNeg (∑ i ∈ Finset.range N, attenuationKernel θ r α a (X i, μ i)) :
            ℝ≥0) : ℝ) := fun N ↦ by
    rw [← markedPPPServiceRate_finset_sum_dirac (Finset.range N) hθ hr a X
        (fun i _ ↦ hX i) μ (fun i _ ↦ ha i),
      markedPPPServiceRate_def, lintegral_finset_sum_measure]
    simp_rw [lintegral_dirac, ENNReal.coe_toReal]
  have hsum :
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, attenuationKernel θ r α a (X i, μ i))
        atTop (𝓝 (∑' i : ℕ, attenuationKernel θ r α a (X i, μ i))) :=
    CompleteLattice.summable.hasSum.tendsto_sum_nat
  have hexp :
      Tendsto
        (fun N : ℕ ↦
          ((ENNReal.expNeg (∑ i ∈ Finset.range N, attenuationKernel θ r α a (X i, μ i)) :
            ℝ≥0) : ℝ))
        atTop
        (𝓝 ((ENNReal.expNeg (∑' i : ℕ, attenuationKernel θ r α a (X i, μ i)) : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp hsum
  have hlim := hexp.const_mul (Real.exp (-(θ * r ^ α / ρ)))
  simp_rw [← hterm] at hlim
  rwa [← lintegral_attenuationKernel_sum_dirac θ r α a X μ, ← ENNReal.coe_toReal,
    ← markedPPPServiceRate_def] at hlim

/-- Countable-interferer Lemma 2 equality for `markedPPPServiceRate`: when `a (\mu_i) = a_{ui}(i)`
under the hypotheses of `lemma2_condSuccessProb_infinite`, `markedPPPServiceRate` equals the
infinite-interferer conditional transmission success probability `condTxSuccessProb`. -/
theorem markedPPPServiceRate_sum_dirac_eq_condTxSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ r α ρ : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (hρ : 0 < ρ)
    (a : ℝ → ℝ) (a_ui : ℕ → unitInterval)
    (X : ℕ → EuclideanSpace ℝ (Fin 2)) (hX : ∀ i, ‖X i‖ ≠ 0)
    (μ : ℕ → ℝ) (ha_eq : ∀ i, a (μ i) = (a_ui i : ℝ))
    {H₀₀ : Ω → ℝ} {H ν : ℕ → Ω → ℝ}
    (hH₀₀ : HasLaw H₀₀ (expMeasure 1) P)
    (hH : ∀ i, HasLaw (H i) (expMeasure 1) P)
    (hν : ∀ i, HasLaw (ν i) (bernoulliMeasure (1 : ℝ) 0 (a_ui i)) P)
    (hHν_indep : ∀ i, IndepFun (H i) (ν i) P)
    (hI_indep : iIndepFun (fun i : ℕ ↦ fun ω ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)) P)
    (h0_indep : IndepFun H₀₀ (fun ω ↦ ∑' i, H i ω * ν i ω * ‖X i‖ ^ (-α)) P)
    (hsummable : ∀ᵐ ω ∂P, Summable fun i ↦ H i ω * ν i ω * ‖X i‖ ^ (-α)) :
    markedPPPServiceRate θ r α ρ a (Measure.sum fun i : ℕ ↦ Measure.dirac (X i, μ i)) =
      condTxSuccessProb P
        (fun ω ↦ H₀₀ ω * r ^ (-α) /
          ((∑' i, H i ω * ν i ω * ‖X i‖ ^ (-α)) + 1 / ρ)) θ := by
  have ha : ∀ i, 0 ≤ a (μ i) ∧ a (μ i) ≤ 1 := fun i ↦ by
    rw [ha_eq i]
    exact ⟨(a_ui i).2.1, (a_ui i).2.2⟩
  have h1 := markedPPPServiceRate_sum_dirac hθ hr (α := α) (ρ := ρ) a X hX μ ha
  have h1' :
      Tendsto
        (fun N : ℕ ↦ condSuccessProbProduct (Finset.range N) θ r α ρ (fun i ↦ (a_ui i : ℝ)) X)
        atTop
        (𝓝 (markedPPPServiceRate θ r α ρ a
          (Measure.sum fun i : ℕ ↦ Measure.dirac (X i, μ i)))) := by
    simpa only [ha_eq] using h1
  have h2 := lemma2_condSuccessProb_infinite hθ hr hρ a_ui X hX hH₀₀ hH hν hHν_indep hI_indep
    h0_indep hsummable
  exact tendsto_nhds_unique h1' h2

end Papers.arxiv_2306_09787
