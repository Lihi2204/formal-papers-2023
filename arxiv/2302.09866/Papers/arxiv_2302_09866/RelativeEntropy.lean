module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubgaussianProduct
public import PaperLib.Probability.InteractingParticleSystem.LatticeFlow.Basic
public import Papers.arxiv_2302_09866.Model

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Relative Entropy Production, Current Decomposition, and Mesoscopic Box Averages

This module formalizes Section 4.1 (up to and including Lemma 4.6) of Barret and Torri
(`arXiv:2302.09866v4`) under standard Lean axioms: centered occupation and creation-rate
fluctuations with Hoeffding sub-Gaussian MGF bounds under product Bernoulli profiles, explicit
adjoint formulas for the Kawasaki and Glauber–Schelling generators, differentiation of product
Bernoulli singleton weights, the Yau relative entropy inequality and current decomposition into
the discrete PDE residual and fluctuation sums $V, V^+, V^-$, mesoscopic left/right box means
and their discrete convolution identity, reusable chromatic torus cylinder-independence and
variational entropy-concentration inequalities, and the mesoscopic average estimate for
$V^{+,\ell}$.

## Main declarations

- **Centered fluctuations**: `bernoulliVar`, `omegaSite`, `omegaPlusSite`, `thetaPlusSite`,
  `integral_omegaSite_eq_zero`, `integral_omegaPlusSite_eq_zero`,
  `integral_thetaPlusSite_eq_zero`, `hasSubgaussianMGF_thetaPlusSite`,
  `hasSubgaussianMGF_omegaPlusSite`, `hasSubgaussianMGF_omegaPlusSite_of_mem_Icc`,
  `hasSubgaussianMGF_omegaSite`, `hasSubgaussianMGF_omegaSite_of_mem_Icc`.
- **Adjoints and log-density derivative**: `jumpAdjointOp_kawasakiRate_const_one`,
  `jumpAdjointOp_glauberRate_const_one`, `hasDerivAt_bernoulliProdProfile_real_singleton`,
  `hasDerivAt_log_bernoulliProdProfile_real_singleton`.
- **Current and Yau inequality**: `schellingCurrent`, `schellingVPlus`, `schellingVMinus`,
  `schellingVKawasaki`, `schellingVMinus_eq_neg_schellingVPlus_flipConfig`, `schellingCurrent_eq`,
  `schellingCurrent_eq_of_discretePDE`, `hasDerivAt_klDiv_schellingLaw_le_full`,
  `hasDerivAt_klDiv_schellingLaw_le`, `deriv_klDiv_schellingLaw_le`.
- **Chromatic entropy-concentration and mesoscopic averages**: `intToTorus`, `torusBall`,
  `iIndepFun_bernoulliProdProfile_of_disjoint_hasCylinderSupport`,
  `hasSubgaussianMGF_sum_latticeBlock_sub_torusBall`,
  `hasSubgaussianMGF_sum_latticeBlock_add_torusBall`,
  `integral_sum_mul_le_of_torusBall_hasCylinderSupport`,
  `sum_integral_mul_le_of_torusBall_hasCylinderSupport`, `leftBoxMean`, `rightBoxMean`,
  `schellingVPlusAvg`, `sum_leftBoxMean_mul_rightBoxMean`,
  `schellingVPlusAvg_eq_sum_boxUniformConv`, `integral_schellingVPlusAvg_mul_le_max`,
  `integral_schellingVPlusAvg_mul_le`.

## Source correspondence

Corresponds to `schelling_arxiv_jan2024.tex`:
- `\label{eq:notations}`, lines 899–904, `\label{lem:hoeff}`: `bernoulliVar`, `omegaSite`,
  `omegaPlusSite`, `thetaPlusSite`, `hasSubgaussianMGF_thetaPlusSite`,
  `hasSubgaussianMGF_omegaPlusSite`, `hasSubgaussianMGF_omegaSite`.
- `\label{pro:YauInequality}`, `\label{eq:adjK}`, `\label{eq:adjG}`, `\label{eq:delta_psi}`:
  `jumpAdjointOp_kawasakiRate_const_one`, `jumpAdjointOp_glauberRate_const_one`,
  `hasDerivAt_bernoulliProdProfile_real_singleton`, `hasDerivAt_klDiv_schellingLaw_le`.
- Proposition 4.4 (`\label{eq:defV^+}`, `\label{eq:defV^-}`, `\label{eq:defV}`, `\label{eq:V-}`):
  `schellingVPlus`, `schellingVMinus`, `schellingVKawasaki`, `schellingCurrent_eq`,
  `schellingCurrent_eq_of_discretePDE`, `schellingVMinus_eq_neg_schellingVPlus_flipConfig`.
- Lines 953–978 and Lemma `\label{lem:avg}` (`\label{eq:VBell}`): `leftBoxMean`, `rightBoxMean`,
  `schellingVPlusAvg`, `schellingVPlusAvg_eq_sum_boxUniformConv`,
  `integral_schellingVPlusAvg_mul_le_max`, `integral_schellingVPlusAvg_mul_le`.
-/

@[expose] public section

namespace Papers.arxiv_2302_09866

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Centered occupation and rate fluctuations and Hoeffding sub-Gaussian bounds -/

section CenteredFluctuations

/-- Single-site Bernoulli variance $\chi(p) = p(1 - p)$. -/
def bernoulliVar (p : ℝ) : ℝ := p * (1 - p)
theorem bernoulliVar_def (p : ℝ) : bernoulliVar p = p * (1 - p) := rfl
@[simp, grind =] theorem bernoulliVar_one_sub (p : ℝ) :
    bernoulliVar (1 - p) = bernoulliVar p := by simp only [bernoulliVar_def]; ring
theorem bernoulliVar_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < bernoulliVar p :=
  mul_pos hp0 (sub_pos.mpr hp1)
theorem bernoulliVar_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) : 0 ≤ bernoulliVar p :=
  mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
theorem bernoulliVar_le_quarter (p : ℝ) : bernoulliVar p ≤ 1 / 4 := by
  rw [bernoulliVar_def]; nlinarith [sq_nonneg (p - 1 / 2)]
theorem mul_one_sub_le_bernoulliVar {p ε : ℝ} (hp : p ∈ Set.Icc ε (1 - ε)) :
    ε * (1 - ε) ≤ bernoulliVar p := by
  rw [bernoulliVar_def]
  nlinarith [hp.1, hp.2, mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
theorem half_le_bernoulliVar_of_mem_Icc {p ε : ℝ} (hε0 : 0 ≤ ε)
    (hp : p ∈ Set.Icc ε (1 - ε)) : ε / 2 ≤ bernoulliVar p := by
  have hε : ε ≤ 1 / 2 := by linarith [hp.1, hp.2]
  nlinarith [mul_one_sub_le_bernoulliVar hp]

variable {d N : ℕ}

/-- Variance-normalized centered occupation variable $\omega_i = (\eta_i - u_i) / \chi(u_i)$. -/
noncomputable def omegaSite (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : ℝ := (occInd (η i) - u i) / bernoulliVar (u i)
theorem omegaSite_def (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    omegaSite u i η = (occInd (η i) - u i) / bernoulliVar (u i) := rfl

/-- Creation-normalized centered occupation variable $\omega_i^+ = (\eta_i - u_i) / u_i$. -/
noncomputable def omegaPlusSite (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : ℝ := (occInd (η i) - u i) / u i
theorem omegaPlusSite_def (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : omegaPlusSite u i η = (occInd (η i) - u i) / u i := rfl

/-- Centered creation-rate fluctuation $\theta_i^+ = c_i^+(\eta) - c_i^+(u)$. -/
noncomputable def thetaPlusSite (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  cPlusConfig V T i η - cPlusProfile V T i u
theorem thetaPlusSite_def (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    thetaPlusSite V T u i η = cPlusConfig V T i η - cPlusProfile V T i u := rfl

theorem omegaPlusSite_eq_one_sub_mul_omegaSite {u : (Fin d → ZMod N) → ℝ}
    {i : Fin d → ZMod N} (hu1 : u i ≠ 1) (η : (Fin d → ZMod N) → Bool) :
    omegaPlusSite u i η = (1 - u i) * omegaSite u i η := by
  have hsub : 1 - u i ≠ 0 := sub_ne_zero.mpr hu1.symm
  rw [omegaPlusSite_def, omegaSite_def, bernoulliVar_def]; field_simp [hsub]

theorem omegaSite_of_true {u : (Fin d → ZMod N) → ℝ} {i : Fin d → ZMod N}
    {η : (Fin d → ZMod N) → Bool} (hη : η i = true) (hu1 : u i ≠ 1) :
    omegaSite u i η = 1 / u i := by
  have hsub : 1 - u i ≠ 0 := sub_ne_zero.mpr hu1.symm
  rw [omegaSite_def, bernoulliVar_def, hη, occInd_true]; field_simp [hsub]

theorem omegaSite_of_false {u : (Fin d → ZMod N) → ℝ} {i : Fin d → ZMod N}
    {η : (Fin d → ZMod N) → Bool} (hη : η i = false) (hu0 : u i ≠ 0) :
    omegaSite u i η = -1 / (1 - u i) := by
  rw [omegaSite_def, bernoulliVar_def, hη, occInd_false]; field_simp [hu0]; ring

theorem omegaSite_flipConfig (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    omegaSite (fun j ↦ 1 - u j) i (flipConfig η) = -omegaSite u i η := by
  rw [omegaSite_def, omegaSite_def, bernoulliVar_one_sub, flipConfig_apply]
  cases η i <;> simp <;> ring

theorem hasCylinderSupport_omegaSite (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    HasCylinderSupport {i} (omegaSite u i) := fun _ _ h ↦ by
  rw [omegaSite_def, omegaSite_def, h i (Finset.mem_singleton_self i)]
theorem hasCylinderSupport_omegaPlusSite (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    HasCylinderSupport {i} (omegaPlusSite u i) := fun _ _ h ↦ by
  rw [omegaPlusSite_def, omegaPlusSite_def, h i (Finset.mem_singleton_self i)]
theorem hasCylinderSupport_thetaPlusSite (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    HasCylinderSupport (V.image (fun j ↦ i + j)) (thetaPlusSite V T u i) :=
  (hasCylinderSupport_cPlusConfig V T i).sub (hasCylinderSupport_const _ _)

theorem thetaPlusSite_mem_Icc_shifted (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    thetaPlusSite V T u i η ∈ Set.Icc (-cPlusProfile V T i u) (1 - cPlusProfile V T i u) := by
  rw [thetaPlusSite_def]
  exact ⟨by linarith [cPlusConfig_nonneg V T i η], by linarith [cPlusConfig_le_one V T i η]⟩

theorem thetaPlusSite_mem_Icc (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    thetaPlusSite V T u i η ∈ Set.Icc (-1) 1 := by
  have h := thetaPlusSite_mem_Icc_shifted V T u i η
  exact ⟨by linarith [h.1, cPlusProfile_le_one V T i u],
    by linarith [h.2, cPlusProfile_nonneg V T i u]⟩

theorem integral_thetaPlusSite_eq_zero (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    ∫ η, thetaPlusSite V T u i η ∂bernoulliProdProfile u = 0 := by
  simp_rw [thetaPlusSite_def]
  rw [integral_sub ((hasCylinderSupport_cPlusConfig V T i).integrable _) (integrable_const _),
    ← cPlusProfile_def, integral_const, probReal_univ, one_smul, sub_self]

theorem hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hX : HasSubgaussianMGF X c₁ μ) (hc : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := hX.integrable_exp_mul
  mgf_le t := (hX.mgf_le t).trans <| Real.exp_le_exp.mpr <| by
    have hc' : (c₁ : ℝ) ≤ (c₂ : ℝ) := hc; gcongr

theorem hasSubgaussianMGF_thetaPlusSite (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    HasSubgaussianMGF (thetaPlusSite V T u i) (1 / 4) (bernoulliProdProfile u) := by
  have hb : ∀ᵐ η ∂bernoulliProdProfile u, cPlusConfig V T i η ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun η ↦ ⟨cPlusConfig_nonneg V T i η, cPlusConfig_le_one V T i η⟩
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := bernoulliProdProfile u)
    (hasCylinderSupport_cPlusConfig V T i).measurable.aemeasurable hb
  have hparam : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by ext; simp; norm_num
  rw [hparam] at hsg
  exact hsg.congr (Filter.Eventually.of_forall fun η ↦ by
    rw [thetaPlusSite_def, cPlusProfile_def])

private lemma integral_occInd_bernoulliProdProfile {u : (Fin d → ZMod N) → ℝ}
    {i : Fin d → ZMod N} (hu : u i ∈ Set.Icc 0 1) :
    ∫ η, occInd (η i) ∂bernoulliProdProfile u = u i := by
  have hm : MeasurableSet {η : (Fin d → ZMod N) → Bool | η i = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply i)
  have heq : (fun η : (Fin d → ZMod N) → Bool ↦ occInd (η i)) = {η | η i = true}.indicator 1 := by
    ext η; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]; cases η i <;> simp
  rw [heq, integral_indicator_one hm, bernoulliProdProfile_def,
    bernoulliProdMeasure_real_eval_true, Set.coe_projIcc, min_eq_right hu.2, max_eq_right hu.1]

private lemma integral_occInd_sub_eq_zero {u : (Fin d → ZMod N) → ℝ}
    {i : Fin d → ZMod N} (hu : u i ∈ Set.Icc 0 1) :
    ∫ η, (occInd (η i) - u i) ∂bernoulliProdProfile u = 0 := by
  have hcs : HasCylinderSupport {i} (fun η : (Fin d → ZMod N) → Bool ↦ occInd (η i)) :=
    fun _ _ h ↦ by simp [h i (Finset.mem_singleton_self i)]
  rw [integral_sub (hcs.integrable _) (integrable_const _),
    integral_occInd_bernoulliProdProfile hu, integral_const, probReal_univ, one_smul, sub_self]

private lemma hasSubgaussianMGF_occInd_sub_div {u : (Fin d → ZMod N) → ℝ}
    {i : Fin d → ZMod N} (hu : u i ∈ Set.Icc 0 1) {s : ℝ} (hs : 0 < s) :
    HasSubgaussianMGF (fun η ↦ (occInd (η i) - u i) / s)
      (1 / (4 * Real.toNNReal s ^ 2)) (bernoulliProdProfile u) := by
  have hm : AEMeasurable (fun η : (Fin d → ZMod N) → Bool ↦ occInd (η i))
      (bernoulliProdProfile u) :=
    ((measurable_of_countable occInd).comp (measurable_pi_apply i)).aemeasurable
  have hb : ∀ᵐ η ∂bernoulliProdProfile u, occInd (η i) ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun η ↦ ⟨occInd_nonneg (η i), occInd_le_one (η i)⟩
  have hsg0 := hasSubgaussianMGF_of_mem_Icc (μ := bernoulliProdProfile u) hm hb
  have hp0 : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by ext; simp; norm_num
  rw [hp0, integral_occInd_bernoulliProdProfile hu] at hsg0
  have hsg := hsg0.const_mul_nnnorm s⁻¹
  have hparam : ‖s⁻¹‖₊ ^ 2 * (1 / 4 : ℝ≥0) = 1 / (4 * Real.toNNReal s ^ 2) := by
    rw [← NNReal.coe_inj]; push_cast
    rw [Real.coe_toNNReal _ hs.le, norm_inv, Real.norm_eq_abs, abs_of_pos hs]; ring
  rw [hparam] at hsg
  exact hsg.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [inv_mul_eq_div])

theorem integral_omegaPlusSite_eq_zero {u : (Fin d → ZMod N) → ℝ} {i : Fin d → ZMod N}
    (hu : u i ∈ Set.Icc 0 1) : ∫ η, omegaPlusSite u i η ∂bernoulliProdProfile u = 0 := by
  simp_rw [omegaPlusSite_def, div_eq_mul_inv]
  rw [integral_mul_const, integral_occInd_sub_eq_zero hu, zero_mul]

theorem integral_omegaSite_eq_zero {u : (Fin d → ZMod N) → ℝ} {i : Fin d → ZMod N}
    (hu : u i ∈ Set.Icc 0 1) : ∫ η, omegaSite u i η ∂bernoulliProdProfile u = 0 := by
  simp_rw [omegaSite_def, div_eq_mul_inv]
  rw [integral_mul_const, integral_occInd_sub_eq_zero hu, zero_mul]

theorem hasSubgaussianMGF_omegaPlusSite {u : (Fin d → ZMod N) → ℝ} {i : Fin d → ZMod N}
    (hu0 : 0 < u i) (hu1 : u i ≤ 1) :
    HasSubgaussianMGF (omegaPlusSite u i) (1 / (4 * Real.toNNReal (u i) ^ 2))
      (bernoulliProdProfile u) := hasSubgaussianMGF_occInd_sub_div ⟨hu0.le, hu1⟩ hu0

theorem hasSubgaussianMGF_omegaPlusSite_of_mem_Icc {u : (Fin d → ZMod N) → ℝ}
    {i : Fin d → ZMod N} {ε : ℝ} (hε : 0 < ε) (hu : u i ∈ Set.Icc ε (1 - ε)) :
    HasSubgaussianMGF (omegaPlusSite u i) (1 / (4 * Real.toNNReal ε ^ 2))
      (bernoulliProdProfile u) := by
  have hu0 : 0 < u i := hε.trans_le hu.1
  refine hasSubgaussianMGF_mono (hasSubgaussianMGF_omegaPlusSite hu0 (by linarith [hu.2, hε])) ?_
  rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ hu0.le, Real.coe_toNNReal _ hε.le]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hu.1])

theorem hasSubgaussianMGF_omegaSite {u : (Fin d → ZMod N) → ℝ} {i : Fin d → ZMod N}
    (hu : u i ∈ Set.Ioo 0 1) :
    HasSubgaussianMGF (omegaSite u i) (1 / (4 * Real.toNNReal (bernoulliVar (u i)) ^ 2))
      (bernoulliProdProfile u) :=
  hasSubgaussianMGF_occInd_sub_div ⟨hu.1.le, hu.2.le⟩ (bernoulliVar_pos hu.1 hu.2)

theorem hasSubgaussianMGF_omegaSite_of_mem_Icc {u : (Fin d → ZMod N) → ℝ}
    {i : Fin d → ZMod N} {ε : ℝ} (hε : 0 < ε) (hu : u i ∈ Set.Icc ε (1 - ε)) :
    HasSubgaussianMGF (omegaSite u i) (1 / Real.toNNReal ε ^ 2) (bernoulliProdProfile u) := by
  have hu' : u i ∈ Set.Ioo 0 1 := ⟨hε.trans_le hu.1, by linarith [hu.2, hε]⟩
  have hχ0 : 0 ≤ bernoulliVar (u i) := (bernoulliVar_pos hu'.1 hu'.2).le
  refine hasSubgaussianMGF_mono (hasSubgaussianMGF_omegaSite hu') ?_
  rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ hχ0, Real.coe_toNNReal _ hε.le]
  have hχ : ε / 2 ≤ bernoulliVar (u i) := half_le_bernoulliVar_of_mem_Icc hε.le hu
  exact one_div_le_one_div_of_le (sq_pos_of_pos hε) (by nlinarith)

end CenteredFluctuations

/-! ### 2. Kawasaki and Glauber adjoints and time derivative of product Bernoulli weights -/

section AdjointsAndTimeDeriv

variable {d N : ℕ} [NeZero N]

theorem bernoulliProdProfile_real_singleton_eq {u : (Fin d → ZMod N) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc 0 1) (η : (Fin d → ZMod N) → Bool) :
    (bernoulliProdProfile u).real {η} =
      ∏ i : Fin d → ZMod N, if η i then u i else 1 - u i := by
  rw [bernoulliProdProfile_def, bernoulliProdMeasure_real_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Set.coe_projIcc, min_eq_right (hu i).2, max_eq_right (hu i).1]

theorem bernoulliProdProfile_real_singleton_pos {u : (Fin d → ZMod N) → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo 0 1) (η : (Fin d → ZMod N) → Bool) :
    0 < (bernoulliProdProfile u).real {η} := by
  rw [bernoulliProdProfile_real_singleton_eq fun i ↦ ⟨(hu i).1.le, (hu i).2.le⟩]
  exact Finset.prod_pos fun i _ ↦ by split_ifs <;> linarith [(hu i).1, (hu i).2]

private lemma jumpAdjointOp_const_one_eq_div {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {ν : Measure S} [IsFiniteMeasure ν]
    (hν : ∀ x : S, 0 < ν.real {x}) (q : S → S → ℝ) (x : S) :
    jumpAdjointOp ν q (fun _ ↦ 1) x =
      (∑ y : S, ν.real {y} * jumpGenerator q (Set.indicator {x} (fun _ ↦ (1 : ℝ))) y) /
        ν.real {x} := by
  have hadj := integral_mul_jumpGenerator_eq_integral_jumpAdjointOp_mul
    hν q (fun _ ↦ 1) (Set.indicator {x} (fun _ ↦ (1 : ℝ)))
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite] at hadj
  simp only [smul_eq_mul, one_mul] at hadj
  have hrhs : ∑ y : S, ν.real {y} * (jumpAdjointOp ν q (fun _ ↦ 1) y *
      Set.indicator {x} (fun _ ↦ (1 : ℝ)) y) = ν.real {x} * jumpAdjointOp ν q (fun _ ↦ 1) x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ x) hm
  rw [hrhs] at hadj
  rw [hadj, mul_div_cancel_left₀ _ (hν x).ne']

private lemma sum_mul_indicator_invol_sub {S : Type*} [Fintype S]
    (w : S → ℝ) {τ : S → S} (hτ : Function.Involutive τ) (η : S) :
    ∑ ξ : S, w ξ * (Set.indicator {η} (fun _ ↦ (1 : ℝ)) (τ ξ) -
      Set.indicator {η} (fun _ ↦ (1 : ℝ)) ξ) = w (τ η) - w η := by
  classical
  simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  have h1 : ∑ ξ : S, w ξ * Set.indicator {η} (fun _ ↦ (1 : ℝ)) (τ ξ) = w (τ η) :=
    Finset.sum_eq_single (τ η) (fun ξ _ hne ↦ by
      have hne' : τ ξ ≠ η := fun h ↦ hne (by rw [← h, hτ ξ]); simp [hne'])
      (fun hm ↦ absurd (Finset.mem_univ _) hm) |>.trans (by simp [hτ η])
  have h2 : ∑ ξ : S, w ξ * Set.indicator {η} (fun _ ↦ (1 : ℝ)) ξ = w η :=
    Finset.sum_eq_single η (fun ξ _ hne ↦ by simp [hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm) |>.trans (by simp)
  rw [h1, h2]

private lemma bernoulliProdProfile_flipAt_div {u : (Fin d → ZMod N) → ℝ}
    (hu : ∀ j, u j ∈ Set.Ioo 0 1) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    (bernoulliProdProfile u).real {flipAt i η} / (bernoulliProdProfile u).real {η} =
      (if !η i then u i else 1 - u i) / (if η i then u i else 1 - u i) := by
  classical
  have hu' : ∀ j, u j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hu j).1.le, (hu j).2.le⟩
  rw [bernoulliProdProfile_real_singleton_eq hu', bernoulliProdProfile_real_singleton_eq hu']
  let g : (Fin d → ZMod N) → Bool → ℝ := fun j b ↦ if b then u j else 1 - u j
  change (∏ j, g j (flipAt i η j)) / (∏ j, g j (η j)) = g i (!η i) / g i (η i)
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (flipAt i η j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (η j)) (Finset.mem_univ i), flipAt_same]
  have herase : (∏ j ∈ Finset.univ.erase i, g j (flipAt i η j)) =
      ∏ j ∈ Finset.univ.erase i, g j (η j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [flipAt_of_ne η (Finset.mem_erase.mp hj).1]
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, g j (η j) :=
    Finset.prod_pos fun j _ ↦ by dsimp [g]; split_ifs <;> linarith [(hu j).1, (hu j).2]
  rw [herase, mul_div_mul_right _ _ hpos.ne']

private lemma bernoulliProdProfile_swapCoord_div_sub_one {u : (Fin d → ZMod N) → ℝ}
    (hu : ∀ j, u j ∈ Set.Ioo 0 1) (i j : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    (bernoulliProdProfile u).real {swapCoord i j η} / (bernoulliProdProfile u).real {η} - 1 =
      -(u i - u j) ^ 2 * omegaSite u j η * omegaSite u i η +
        (u j - u i) * (omegaSite u i η - omegaSite u j η) := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [swapCoord_self, div_self (bernoulliProdProfile_real_singleton_pos hu η).ne']; ring
  · have hu' : ∀ m, u m ∈ Set.Icc 0 1 := fun m ↦ ⟨(hu m).1.le, (hu m).2.le⟩
    rw [bernoulliProdProfile_real_singleton_eq hu', bernoulliProdProfile_real_singleton_eq hu']
    let g : (Fin d → ZMod N) → Bool → ℝ := fun m b ↦ if b then u m else 1 - u m
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hprod : ∀ ξ : (Fin d → ZMod N) → Bool, (∏ m : Fin d → ZMod N, g m (ξ m)) =
        (g i (ξ i) * g j (ξ j)) * ∏ m ∈ (Finset.univ.erase i).erase j, g m (ξ m) := fun ξ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ g m (ξ m)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun m ↦ g m (ξ m)) hj_mem, mul_assoc]
    change (∏ m, g m (swapCoord i j η m)) / (∏ m, g m (η m)) - 1 = _
    rw [hprod (swapCoord i j η), hprod η, swapCoord_left, swapCoord_right]
    have herase : (∏ m ∈ (Finset.univ.erase i).erase j, g m (swapCoord i j η m)) =
        ∏ m ∈ (Finset.univ.erase i).erase j, g m (η m) :=
      Finset.prod_congr rfl fun m hm ↦ by
        rcases Finset.mem_erase.mp hm with ⟨hmj, hmi'⟩
        rw [swapCoord_of_ne η (Finset.mem_erase.mp hmi').1 hmj]
    have hpos : 0 < ∏ m ∈ (Finset.univ.erase i).erase j, g m (η m) :=
      Finset.prod_pos fun m _ ↦ by dsimp [g]; split_ifs <;> linarith [(hu m).1, (hu m).2]
    rw [herase, mul_div_mul_right _ _ hpos.ne']
    have hui0 : u i ≠ 0 := (hu i).1.ne'
    have hui1 : 1 - u i ≠ 0 := (sub_pos.mpr (hu i).2).ne'
    have huj0 : u j ≠ 0 := (hu j).1.ne'
    have huj1 : 1 - u j ≠ 0 := (sub_pos.mpr (hu j).2).ne'
    rw [omegaSite_def, omegaSite_def, bernoulliVar_def, bernoulliVar_def]
    cases η i <;> cases η j <;>
      simp only [g, occInd_true, occInd_false, ↓reduceIte, Bool.false_eq_true] <;>
      field_simp [hui0, hui1, huj0, huj1] <;> ring

theorem jumpAdjointOp_kawasakiRate_const_one {u : (Fin d → ZMod N) → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo 0 1) (η : (Fin d → ZMod N) → Bool) :
    jumpAdjointOp (bernoulliProdProfile u) kawasakiRate (fun _ ↦ 1) η =
      -(1 / 2 : ℝ) * (∑ i : Fin d → ZMod N, ∑ k : Fin d,
          ((u i - u (i + Pi.single k 1)) ^ 2 *
              omegaSite u (i + Pi.single k 1) η * omegaSite u i η +
            (u i - u (i - Pi.single k 1)) ^ 2 *
              omegaSite u (i - Pi.single k 1) η * omegaSite u i η)) +
        ∑ i : Fin d → ZMod N,
          (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) *
            omegaSite u i η := by
  set ν := bernoulliProdProfile u
  have hν : ∀ ξ, 0 < ν.real {ξ} := bernoulliProdProfile_real_singleton_pos hu
  rw [jumpAdjointOp_const_one_eq_div hν]
  conv_lhs => simp only [jumpGenerator_kawasakiRate, Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum_ik :
      (∑ i : Fin d → ZMod N, ∑ ξ : (Fin d → ZMod N) → Bool, ∑ k : Fin d,
        ν.real {ξ} * (Set.indicator {η} (fun _ ↦ (1 : ℝ)) (swapCoord i (i + Pi.single k 1) ξ) -
          Set.indicator {η} (fun _ ↦ (1 : ℝ)) ξ)) / ν.real {η} =
      ∑ i : Fin d → ZMod N, ∑ k : Fin d,
        (ν.real {swapCoord i (i + Pi.single k 1) η} / ν.real {η} - 1) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [sum_mul_indicator_invol_sub (fun ξ ↦ ν.real {ξ})
        (swapCoord_swapCoord i (i + Pi.single k 1)) η, sub_div, div_self (hν η).ne']
  rw [hsum_ik]; dsimp only [ν]
  conv_lhs => simp only [bernoulliProdProfile_swapCoord_div_sub_one hu]; rw [Finset.sum_comm]
  have hquad : ∀ k : Fin d,
      ∑ i : Fin d → ZMod N,
        (u i - u (i - Pi.single k 1)) ^ 2 * omegaSite u (i - Pi.single k 1) η * omegaSite u i η =
      ∑ i : Fin d → ZMod N,
        (u i - u (i + Pi.single k 1)) ^ 2 * omegaSite u (i + Pi.single k 1) η * omegaSite u i η :=
    fun k ↦ (Fintype.sum_equiv (Equiv.addRight (Pi.single k (1 : ZMod N))) _ _ fun i ↦ by
      dsimp only [Equiv.coe_addRight]; rw [add_sub_cancel_right]; ring).symm
  have hlin : ∀ k : Fin d,
      ∑ i : Fin d → ZMod N,
        (u (i + Pi.single k 1) - u i) * (omegaSite u i η - omegaSite u (i + Pi.single k 1) η) =
      ∑ i : Fin d → ZMod N,
        (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i) * omegaSite u i η := fun k ↦ by
    have hshift :
        ∑ i : Fin d → ZMod N, (u (i + Pi.single k 1) - u i) * omegaSite u (i + Pi.single k 1) η =
        ∑ i : Fin d → ZMod N, (u i - u (i - Pi.single k 1)) * omegaSite u i η :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single k (1 : ZMod N))) _ _ fun i ↦ by
        dsimp only [Equiv.coe_addRight]; rw [add_sub_cancel_right]
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  conv_lhs => simp only [Finset.sum_add_distrib]
  congr 1
  · symm; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_add_distrib, hquad k]
    have hneg : ∀ i : Fin d → ZMod N,
        -(u i - u (i + Pi.single k 1)) ^ 2 * omegaSite u (i + Pi.single k 1) η * omegaSite u i η =
          -((u i - u (i + Pi.single k 1)) ^ 2 *
            omegaSite u (i + Pi.single k 1) η * omegaSite u i η) := fun _ ↦ by ring
    simp_rw [hneg, Finset.sum_neg_distrib]; ring
  · simp_rw [hlin, Finset.sum_mul]; exact Finset.sum_comm

theorem jumpAdjointOp_glauberRate_const_one {V : Finset (Fin d → ZMod N)}
    (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty) (T β : ℝ)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo 0 1)
    (η : (Fin d → ZMod N) → Bool) :
    jumpAdjointOp (bernoulliProdProfile u) (glauberRate V T β) (fun _ ↦ 1) η =
      ∑ i : Fin d → ZMod N,
        (cPlusConfig V T i η * (1 - u i) - cMinusConfig V T i η * u i +
          β * (1 - 2 * u i)) * omegaSite u i η := by
  set ν := bernoulliProdProfile u
  have hν : ∀ ξ, 0 < ν.real {ξ} := bernoulliProdProfile_real_singleton_pos hu
  rw [jumpAdjointOp_const_one_eq_div hν]
  simp_rw [jumpGenerator_glauberRate, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv :
      (∑ ξ : (Fin d → ZMod N) → Bool,
        ν.real {ξ} * ((cFlipConfig V T i ξ + β) *
          (Set.indicator {η} (fun _ ↦ (1 : ℝ)) (flipAt i ξ) -
            Set.indicator {η} (fun _ ↦ (1 : ℝ)) ξ))) / ν.real {η} =
      (cFlipConfig V T i (flipAt i η) + β) * (ν.real {flipAt i η} / ν.real {η}) -
        (cFlipConfig V T i η + β) := by
    simp_rw [← mul_assoc]
    rw [sum_mul_indicator_invol_sub (fun ξ ↦ ν.real {ξ} * (cFlipConfig V T i ξ + β))
      (flipAt_flipAt i) η, sub_div, mul_div_cancel_left₀ _ (hν η).ne']; ring
  rw [hinv, bernoulliProdProfile_flipAt_div hu i η]
  have hagree : ∀ x ∈ V.image (fun j ↦ i + j), flipAt i η x = η x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact flipAt_of_ne η fun heq ↦
      h0 ((by rw [← add_sub_cancel_left i j, heq, sub_self] : j = 0) ▸ hj)
  rw [cFlipConfig_eq hV T i (flipAt i η), cFlipConfig_eq hV T i η,
    hasCylinderSupport_cPlusConfig V T i hagree, hasCylinderSupport_cMinusConfig V T i hagree,
    flipAt_same, omegaSite_def, bernoulliVar_def]
  have hui0 : u i ≠ 0 := (hu i).1.ne'
  have hui1 : 1 - u i ≠ 0 := (sub_pos.mpr (hu i).2).ne'
  cases η i <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
    occInd_true, occInd_false, vacInd_true, vacInd_false] <;>
    field_simp [hui0, hui1] <;> ring

private lemma hasDerivAt_finset_prod_div {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (g' : ι → ℝ) (t : ℝ) (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) t)
    (hne : ∀ i ∈ s, g i t ≠ 0) :
    HasDerivAt (fun r ↦ ∏ i ∈ s, g i r) ((∏ i ∈ s, g i t) * ∑ i ∈ s, g' i / g i t) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a s ha ih =>
    have hga := hg a (Finset.mem_insert_self a s)
    have hna := hne a (Finset.mem_insert_self a s)
    have hgs := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
    have hmul : HasDerivAt (fun r ↦ ∏ i ∈ insert a s, g i r)
        (g' a * (∏ i ∈ s, g i t) + g a t * ((∏ i ∈ s, g i t) * ∑ i ∈ s, g' i / g i t)) t :=
      (hga.mul hgs).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by simp [Finset.prod_insert ha])
    refine hmul.congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]; field_simp [hna]

theorem hasDerivAt_bernoulliProdProfile_real_singleton
    {u : ℝ → (Fin d → ZMod N) → ℝ} {u' : (Fin d → ZMod N) → ℝ} {t : ℝ}
    (hu : ∀ i, u t i ∈ Set.Ioo 0 1) (hu' : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t)
    (η : (Fin d → ZMod N) → Bool) :
    HasDerivAt (fun s ↦ (bernoulliProdProfile (u s)).real {η})
      ((bernoulliProdProfile (u t)).real {η} *
        ∑ i : Fin d → ZMod N, u' i * omegaSite (u t) i η) t := by
  let g : (Fin d → ZMod N) → ℝ → ℝ := fun i s ↦ if η i then u s i else 1 - u s i
  let g' : (Fin d → ZMod N) → ℝ := fun i ↦ if η i then u' i else -u' i
  have hev : ∀ᶠ s in 𝓝 t, ∀ i, u s i ∈ Set.Ioo 0 1 :=
    Filter.eventually_all.mpr fun i ↦
      (hu' i).continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioo (hu i))
  have heq : (fun s ↦ (bernoulliProdProfile (u s)).real {η}) =ᶠ[𝓝 t]
      fun s ↦ ∏ i : Fin d → ZMod N, g i s := by
    filter_upwards [hev] with s hs
    exact bernoulliProdProfile_real_singleton_eq (fun i ↦ ⟨(hs i).1.le, (hs i).2.le⟩) η
  have hg_deriv : ∀ i ∈ (Finset.univ : Finset (Fin d → ZMod N)),
      HasDerivAt (g i) (g' i) t := fun i _ ↦ by
    dsimp only [g, g']; split_ifs
    · exact hu' i
    · exact (hu' i).const_sub 1
  have hg_ne : ∀ i ∈ (Finset.univ : Finset (Fin d → ZMod N)), g i t ≠ 0 := fun i _ ↦ by
    dsimp only [g]; split_ifs <;> linarith [(hu i).1, (hu i).2]
  refine ((hasDerivAt_finset_prod_div Finset.univ g g' t hg_deriv hg_ne).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [← bernoulliProdProfile_real_singleton_eq (fun i ↦ ⟨(hu i).1.le, (hu i).2.le⟩) η]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui0 : u t i ≠ 0 := (hu i).1.ne'
  have hui1 : 1 - u t i ≠ 0 := (sub_pos.mpr (hu i).2).ne'
  dsimp only [g, g']; rw [omegaSite_def, bernoulliVar_def]
  cases η i <;> simp only [↓reduceIte, Bool.false_eq_true, occInd_true, occInd_false] <;>
    field_simp [hui0, hui1]; ring

theorem hasDerivAt_log_bernoulliProdProfile_real_singleton
    {u : ℝ → (Fin d → ZMod N) → ℝ} {u' : (Fin d → ZMod N) → ℝ} {t : ℝ}
    (hu : ∀ i, u t i ∈ Set.Ioo 0 1) (hu' : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t)
    (η : (Fin d → ZMod N) → Bool) :
    HasDerivAt (fun s ↦ Real.log ((bernoulliProdProfile (u s)).real {η}))
      (∑ i : Fin d → ZMod N, u' i * omegaSite (u t) i η) t := by
  have hpos := bernoulliProdProfile_real_singleton_pos hu η
  exact ((hasDerivAt_bernoulliProdProfile_real_singleton hu hu' η).log hpos.ne').congr_deriv
    (mul_div_cancel_left₀ _ hpos.ne')

end AdjointsAndTimeDeriv

/-! ### 3. Current $\mathcal{J}_t$, fluctuation sums $V^+, V^-, V$, and Yau's inequality -/

section CurrentAndYau

variable {d N : ℕ}

/-- Creation fluctuation sum
$V^+(u, \eta) = \sum_{i} (c_i^+(\eta) - c_i^+(u))(1 - u_i)\omega_i$. -/
noncomputable def schellingVPlus [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  ∑ i : Fin d → ZMod N, (cPlusConfig V T i η - cPlusProfile V T i u) * (1 - u i) * omegaSite u i η
theorem schellingVPlus_def [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVPlus V T u η =
      ∑ i : Fin d → ZMod N,
        (cPlusConfig V T i η - cPlusProfile V T i u) * (1 - u i) * omegaSite u i η := rfl

/-- Annihilation fluctuation sum
$V^-(u, \eta) = \sum_{i} (c_i^-(\eta) - c_i^-(u)) u_i \omega_i$. -/
noncomputable def schellingVMinus [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  ∑ i : Fin d → ZMod N, (cMinusConfig V T i η - cMinusProfile V T i u) * u i * omegaSite u i η
theorem schellingVMinus_def [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVMinus V T u η =
      ∑ i : Fin d → ZMod N,
        (cMinusConfig V T i η - cMinusProfile V T i u) * u i * omegaSite u i η := rfl

/-- Kawasaki quadratic fluctuation sum
$V(u, \eta) = \alpha N^2 \sum_{i, k} ((u_i - u_{i + e_k})^2 \omega_{i + e_k} \omega_i +
(u_i - u_{i - e_k})^2 \omega_{i - e_k} \omega_i)$. -/
noncomputable def schellingVKawasaki [NeZero N] (α : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  α * (N : ℝ) ^ 2 * ∑ i : Fin d → ZMod N, ∑ k : Fin d,
    ((u i - u (i + Pi.single k 1)) ^ 2 * omegaSite u (i + Pi.single k 1) η * omegaSite u i η +
      (u i - u (i - Pi.single k 1)) ^ 2 * omegaSite u (i - Pi.single k 1) η * omegaSite u i η)
theorem schellingVKawasaki_def [NeZero N] (α : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVKawasaki α u η = α * (N : ℝ) ^ 2 * ∑ i : Fin d → ZMod N, ∑ k : Fin d,
      ((u i - u (i + Pi.single k 1)) ^ 2 * omegaSite u (i + Pi.single k 1) η * omegaSite u i η +
        (u i - u (i - Pi.single k 1)) ^ 2 *
          omegaSite u (i - Pi.single k 1) η * omegaSite u i η) := rfl

theorem schellingVKawasaki_eq_two_mul [NeZero N] (α : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVKawasaki α u η = 2 * α * (N : ℝ) ^ 2 * ∑ i : Fin d → ZMod N, ∑ k : Fin d,
      (u i - u (i + Pi.single k 1)) ^ 2 *
        omegaSite u (i + Pi.single k 1) η * omegaSite u i η := by
  have hshift : ∀ k : Fin d,
      ∑ i : Fin d → ZMod N,
        (u i - u (i - Pi.single k 1)) ^ 2 * omegaSite u (i - Pi.single k 1) η * omegaSite u i η =
      ∑ i : Fin d → ZMod N,
        (u i - u (i + Pi.single k 1)) ^ 2 * omegaSite u (i + Pi.single k 1) η * omegaSite u i η :=
    fun k ↦ (Fintype.sum_equiv (Equiv.addRight (Pi.single k (1 : ZMod N))) _ _ fun i ↦ by
      dsimp only [Equiv.coe_addRight]; rw [add_sub_cancel_right]; ring).symm
  rw [schellingVKawasaki_def]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  have hsum :
      (∑ k : Fin d, ∑ i : Fin d → ZMod N,
        ((u i - u (i + Pi.single k 1)) ^ 2 * omegaSite u (i + Pi.single k 1) η * omegaSite u i η +
          (u i - u (i - Pi.single k 1)) ^ 2 *
            omegaSite u (i - Pi.single k 1) η * omegaSite u i η)) =
      2 * ∑ k : Fin d, ∑ i : Fin d → ZMod N,
        (u i - u (i + Pi.single k 1)) ^ 2 *
          omegaSite u (i + Pi.single k 1) η * omegaSite u i η := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_add_distrib, hshift k]; ring
  rw [hsum]; ring

theorem schellingVPlus_eq_sum_thetaPlusSite_mul_omegaPlusSite [NeZero N]
    (V : Finset (Fin d → ZMod N)) (T : ℝ) {u : (Fin d → ZMod N) → ℝ}
    (hu1 : ∀ i, u i ≠ 1) (η : (Fin d → ZMod N) → Bool) :
    schellingVPlus V T u η =
      ∑ i : Fin d → ZMod N, thetaPlusSite V T u i η * omegaPlusSite u i η := by
  rw [schellingVPlus_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [thetaPlusSite_def, omegaPlusSite_eq_one_sub_mul_omegaSite (hu1 i) η, mul_assoc]

theorem schellingVMinus_eq_neg_schellingVPlus_flipConfig [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVMinus V T u η = -schellingVPlus V T (fun i ↦ 1 - u i) (flipConfig η) := by
  rw [schellingVMinus_def, schellingVPlus_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [cPlusConfig_flipConfig hV, cPlusProfile_one_sub hV, omegaSite_flipConfig]; ring

/-- Relative-entropy current
$\mathcal{J}_t(\eta) = (\mathcal{L}_N^{*, \nu_u} \mathbf{1})(\eta) - \sum_i u'_i \omega_i$. -/
noncomputable def schellingCurrent [NeZero N] (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u u' : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  jumpAdjointOp (bernoulliProdProfile u) (schellingRate V T α β) (fun _ ↦ 1) η -
    ∑ i : Fin d → ZMod N, u' i * omegaSite u i η
theorem schellingCurrent_def [NeZero N] (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u u' : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingCurrent V T α β u u' η =
      jumpAdjointOp (bernoulliProdProfile u) (schellingRate V T α β) (fun _ ↦ 1) η -
        ∑ i : Fin d → ZMod N, u' i * omegaSite u i η := rfl

theorem schellingCurrent_eq [NeZero N] {V : Finset (Fin d → ZMod N)}
    (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty) (T α β : ℝ)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo 0 1)
    (u' : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingCurrent V T α β u u' η =
      (∑ i : Fin d → ZMod N,
        (-u' i + 2 * α * (N : ℝ) ^ 2 *
            (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) +
          β * (1 - 2 * u i) + schellingDrift V T i u) * omegaSite u i η) -
        schellingVKawasaki α u η + schellingVPlus V T u η - schellingVMinus V T u η := by
  have hadj : jumpAdjointOp (bernoulliProdProfile u) (schellingRate V T α β) (fun _ ↦ 1) η =
      jumpAdjointOp (bernoulliProdProfile u) (glauberRate V T β) (fun _ ↦ 1) η +
        2 * α * (N : ℝ) ^ 2 *
          jumpAdjointOp (bernoulliProdProfile u) kawasakiRate (fun _ ↦ 1) η := by
    rw [schellingRate_eq_add_smul, jumpAdjointOp_add_left, jumpAdjointOp_smul_left]; rfl
  rw [schellingCurrent_def, hadj, jumpAdjointOp_glauberRate_const_one h0 hV T β hu η,
    jumpAdjointOp_kawasakiRate_const_one hu η, schellingVKawasaki_def,
    schellingVPlus_def, schellingVMinus_def]
  simp_rw [fun i ↦ schellingDrift_eq_of_mem_Icc V T i ⟨(hu i).1.le, (hu i).2.le⟩]
  set S_quad := ∑ i : Fin d → ZMod N, ∑ k : Fin d,
    ((u i - u (i + Pi.single k 1)) ^ 2 * omegaSite u (i + Pi.single k 1) η * omegaSite u i η +
      (u i - u (i - Pi.single k 1)) ^ 2 * omegaSite u (i - Pi.single k 1) η * omegaSite u i η)
  set Δu : (Fin d → ZMod N) → ℝ :=
    fun i ↦ ∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)
  have h2α : 2 * α * (N : ℝ) ^ 2 *
      (-(1 / 2 : ℝ) * S_quad + ∑ i : Fin d → ZMod N, Δu i * omegaSite u i η) =
      -(α * (N : ℝ) ^ 2 * S_quad) +
        ∑ i : Fin d → ZMod N, 2 * α * (N : ℝ) ^ 2 * (Δu i * omegaSite u i η) := by
    rw [← Finset.mul_sum]; ring
  rw [h2α]
  have hsum_eq :
      (∑ i : Fin d → ZMod N,
        (cPlusConfig V T i η * (1 - u i) - cMinusConfig V T i η * u i +
          β * (1 - 2 * u i)) * omegaSite u i η) +
      (∑ i : Fin d → ZMod N, 2 * α * (N : ℝ) ^ 2 * (Δu i * omegaSite u i η)) -
      (∑ i : Fin d → ZMod N, u' i * omegaSite u i η) =
      (∑ i : Fin d → ZMod N, (-u' i + 2 * α * (N : ℝ) ^ 2 * Δu i + β * (1 - 2 * u i) +
        (cPlusProfile V T i u * (1 - u i) - cMinusProfile V T i u * u i)) * omegaSite u i η) +
      (∑ i : Fin d → ZMod N,
        (cPlusConfig V T i η - cPlusProfile V T i u) * (1 - u i) * omegaSite u i η) -
      (∑ i : Fin d → ZMod N,
        (cMinusConfig V T i η - cMinusProfile V T i u) * u i * omegaSite u i η) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hsum_eq]

theorem schellingCurrent_eq_of_discretePDE [NeZero N] {V : Finset (Fin d → ZMod N)}
    (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty) (T α β : ℝ)
    {u u' : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo 0 1)
    (hpde : ∀ i, u' i = 2 * α * (N : ℝ) ^ 2 *
      (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) +
      β * (1 - 2 * u i) + schellingDrift V T i u)
    (η : (Fin d → ZMod N) → Bool) :
    schellingCurrent V T α β u u' η =
      -schellingVKawasaki α u η + schellingVPlus V T u η - schellingVMinus V T u η := by
  rw [schellingCurrent_eq h0 hV T α β hu u' η,
    Finset.sum_eq_zero fun i _ ↦ by rw [hpde i]; ring, zero_sub]

theorem withDensity_schellingLaw_eq [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsProbabilityMeasure μ₀]
    {t : ℝ} (ht : 0 ≤ t) {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo 0 1) :
    let f : ((Fin d → ZMod N) → Bool) → ℝ :=
      fun η ↦ (schellingLaw V T α β μ₀ t).real {η} / (bernoulliProdProfile u).real {η}
    (∀ η, 0 ≤ f η) ∧ (∫ η, f η ∂bernoulliProdProfile u = 1) ∧
      (bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)) =
        schellingLaw V T α β μ₀ t := by
  intro f; set ν := bernoulliProdProfile u; set μ := schellingLaw V T α β μ₀ t
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_schellingLaw V T hα hβ ht
  have hν : ∀ η, 0 < ν.real {η} := bernoulliProdProfile_real_singleton_pos hu
  have hf0 : ∀ η, 0 ≤ f η := fun η ↦ div_nonneg measureReal_nonneg (hν η).le
  have hf1 : ∫ η, f η ∂ν = 1 := by
    rw [integral_fintype Integrable.of_finite]
    change ∑ η, ν.real {η} * (μ.real {η} / ν.real {η}) = 1
    simp_rw [mul_div_cancel₀ _ (hν _).ne']; simp
  refine ⟨hf0, hf1, Measure.ext_of_singleton fun η ↦ ?_⟩
  rw [withDensity_apply _ (measurableSet_singleton η), lintegral_singleton,
    ← ENNReal.ofReal_toReal (measure_ne_top ν {η}),
    ← ENNReal.ofReal_toReal (measure_ne_top μ {η}), ← ENNReal.ofReal_mul (hf0 η)]
  exact congrArg ENNReal.ofReal (div_mul_cancel₀ (μ.real {η}) (hν η).ne')

theorem hasDerivAt_klDiv_schellingLaw_le_full [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsProbabilityMeasure μ₀]
    {u : ℝ → (Fin d → ZMod N) → ℝ} {u' : (Fin d → ZMod N) → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : ∀ i, u t i ∈ Set.Ioo 0 1) (hu' : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t) :
    let f : ((Fin d → ZMod N) → Bool) → ℝ :=
      fun η ↦ (schellingLaw V T α β μ₀ t).real {η} / (bernoulliProdProfile (u t)).real {η}
    ∃ D : ℝ, HasDerivAt (fun s ↦ (InformationTheory.klDiv
        (schellingLaw V T α β μ₀ s) (bernoulliProdProfile (u s))).toReal) D t ∧
      D ≤ -∫ η, rateCarreDuChamp (schellingRate V T α β) (fun ξ ↦ Real.sqrt (f ξ)) η
            ∂bernoulliProdProfile (u t) +
          ∫ η, f η * schellingCurrent V T α β (u t) u' η ∂bernoulliProdProfile (u t) := by
  intro f; have hν_pos := bernoulliProdProfile_real_singleton_pos hu
  obtain ⟨D, hD, hle⟩ := hasDerivAt_toReal_klDiv_jumpLaw_le
    (hasNonnegOffDiag_schellingRate V T hα hβ.le) (fun _ ↦ inferInstance) ht
    (jumpLawDensity_schellingRate_pos V T hα hβ μ₀ ht) hν_pos
    (hasDerivAt_bernoulliProdProfile_real_singleton hu hu')
  refine ⟨D, hD, hle.trans_eq ?_⟩
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only [f]
  rw [schellingLaw_def, schellingCurrent_def, mul_div_cancel_left₀ _ (hν_pos η).ne']

theorem hasDerivAt_klDiv_schellingLaw_le [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsProbabilityMeasure μ₀]
    {u : ℝ → (Fin d → ZMod N) → ℝ} {u' : (Fin d → ZMod N) → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : ∀ i, u t i ∈ Set.Ioo 0 1) (hu' : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t) :
    let f : ((Fin d → ZMod N) → Bool) → ℝ :=
      fun η ↦ (schellingLaw V T α β μ₀ t).real {η} / (bernoulliProdProfile (u t)).real {η}
    ∃ D : ℝ, HasDerivAt (fun s ↦ (InformationTheory.klDiv
        (schellingLaw V T α β μ₀ s) (bernoulliProdProfile (u s))).toReal) D t ∧
      D ≤ -2 * α * (N : ℝ) ^ 2 *
            ∫ η, rateCarreDuChamp kawasakiRate (fun ξ ↦ Real.sqrt (f ξ)) η
              ∂bernoulliProdProfile (u t) +
          ∫ η, f η * schellingCurrent V T α β (u t) u' η ∂bernoulliProdProfile (u t) := by
  intro f
  obtain ⟨D, hD, hle⟩ := hasDerivAt_klDiv_schellingLaw_le_full V T hα hβ μ₀ ht hu hu'
  have hkaw : 2 * α * (N : ℝ) ^ 2 *
      ∫ η, rateCarreDuChamp kawasakiRate (fun ξ ↦ Real.sqrt (f ξ)) η ∂bernoulliProdProfile (u t) ≤
      ∫ η, rateCarreDuChamp (schellingRate V T α β) (fun ξ ↦ Real.sqrt (f ξ)) η
        ∂bernoulliProdProfile (u t) := by
    rw [← integral_const_mul]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun η ↦
      le_rateCarreDuChamp_schellingRate V T α hβ.le (fun ξ ↦ Real.sqrt (f ξ)) η
  exact ⟨D, hD, by linarith⟩

theorem deriv_klDiv_schellingLaw_le [NeZero N] (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsProbabilityMeasure μ₀]
    {u : ℝ → (Fin d → ZMod N) → ℝ} {u' : (Fin d → ZMod N) → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : ∀ i, u t i ∈ Set.Ioo 0 1) (hu' : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t) :
    let f : ((Fin d → ZMod N) → Bool) → ℝ :=
      fun η ↦ (schellingLaw V T α β μ₀ t).real {η} / (bernoulliProdProfile (u t)).real {η}
    deriv (fun s ↦ (InformationTheory.klDiv
        (schellingLaw V T α β μ₀ s) (bernoulliProdProfile (u s))).toReal) t ≤
      -2 * α * (N : ℝ) ^ 2 *
          ∫ η, rateCarreDuChamp kawasakiRate (fun ξ ↦ Real.sqrt (f ξ)) η
            ∂bernoulliProdProfile (u t) +
        ∫ η, f η * schellingCurrent V T α β (u t) u' η ∂bernoulliProdProfile (u t) := by
  intro f
  obtain ⟨D, hD, hle⟩ := hasDerivAt_klDiv_schellingLaw_le V T hα hβ μ₀ ht hu hu'
  rwa [hD.deriv]

end CurrentAndYau

/-! ### 4. Torus cylinder independence, chromatic entropy-concentration, and box averages -/

section MesoscopicAverages

/-- Coordinatewise integer-to-torus projection $\mathbb{Z}^d \to (\mathbb{Z}/N\mathbb{Z})^d$. -/
def intToTorus {d N : ℕ} (z : Fin d → ℤ) : Fin d → ZMod N := fun m ↦ (z m : ZMod N)
theorem intToTorus_def {d N : ℕ} (z : Fin d → ℤ) :
    intToTorus (N := N) z = fun m ↦ (z m : ZMod N) := rfl
@[simp, grind =] theorem intToTorus_apply {d N : ℕ} (z : Fin d → ℤ) (m : Fin d) :
    intToTorus (N := N) z m = (z m : ZMod N) := rfl
@[simp, grind =] theorem intToTorus_zero {d N : ℕ} :
    intToTorus (0 : Fin d → ℤ) = (0 : Fin d → ZMod N) := by ext m; simp
@[simp, grind =] theorem intToTorus_add {d N : ℕ} (x y : Fin d → ℤ) :
    intToTorus (N := N) (x + y) = intToTorus x + intToTorus y := by ext m; simp
@[simp, grind =] theorem intToTorus_neg {d N : ℕ} (x : Fin d → ℤ) :
    intToTorus (N := N) (-x) = -intToTorus x := by ext m; simp
@[simp, grind =] theorem intToTorus_sub {d N : ℕ} (x y : Fin d → ℤ) :
    intToTorus (N := N) (x - y) = intToTorus x - intToTorus y := by ext m; simp
@[simp] theorem intToTorus_latticeBasis {d N : ℕ} (k : Fin d) :
    intToTorus (N := N) (latticeBasis k) = Pi.single k 1 := by
  ext m; simp [latticeBasis_apply, Pi.single_apply]

/-- Closed discrete torus $\ell^\infty$-ball of radius $R$ centered at $i$. -/
def torusBall {d N : ℕ} [NeZero N] (i : Fin d → ZMod N) (R : ℕ) : Finset (Fin d → ZMod N) :=
  Finset.univ.filter fun x ↦ ∀ m : Fin d, ((x - i) m).valMinAbs.natAbs ≤ R
theorem torusBall_def {d N : ℕ} [NeZero N] (i : Fin d → ZMod N) (R : ℕ) :
    torusBall i R =
      Finset.univ.filter fun x ↦ ∀ m : Fin d, ((x - i) m).valMinAbs.natAbs ≤ R := rfl
@[simp, grind =] theorem mem_torusBall {d N : ℕ} [NeZero N] {i x : Fin d → ZMod N} {R : ℕ} :
    x ∈ torusBall i R ↔ ∀ m : Fin d, ((x - i) m).valMinAbs.natAbs ≤ R := by simp [torusBall_def]
theorem self_mem_torusBall {d N : ℕ} [NeZero N] (i : Fin d → ZMod N) (R : ℕ) :
    i ∈ torusBall i R := by rw [mem_torusBall]; intro m; simp [ZMod.valMinAbs_zero]
theorem torusBall_mono {d N : ℕ} [NeZero N] (i : Fin d → ZMod N) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    torusBall i R₁ ⊆ torusBall i R₂ := fun _ hx ↦
  mem_torusBall.mpr fun m ↦ (mem_torusBall.mp hx m).trans h
theorem image_add_subset_torusBall_torusBoxRadius {d N : ℕ} [NeZero N]
    (V : Finset (Fin d → ZMod N)) (i : Fin d → ZMod N) :
    V.image (fun s ↦ i + s) ⊆ torusBall i (torusBoxRadius V) := fun x hx ↦ by
  rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
  exact mem_torusBall.mpr fun m ↦ by simpa using natAbs_valMinAbs_le_torusBoxRadius hs m
theorem one_le_torusBoxRadius {d N : ℕ} {V : Finset (Fin d → ZMod N)}
    (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty) : 1 ≤ torusBoxRadius V := by
  obtain ⟨s, hs⟩ := hV
  obtain ⟨m, hm⟩ := Function.ne_iff.mp (fun heq : s = 0 ↦ h0 (heq ▸ hs))
  exact (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr
    (mt (ZMod.valMinAbs_eq_zero (s m)).mp hm))).trans (natAbs_valMinAbs_le_torusBoxRadius hs m)

private lemma natAbs_valMinAbs_intCast_le {N : ℕ} [NeZero N] (z : ℤ) :
    ((z : ZMod N)).valMinAbs.natAbs ≤ z.natAbs := by
  have hnat : ∀ a : ℕ, ((a : ZMod N)).valMinAbs.natAbs ≤ a := fun a ↦ by
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast N a]
    exact (Nat.min_le_left _ _).trans (Nat.mod_le a N)
  rcases Int.eq_nat_or_neg z with ⟨a, rfl | rfl⟩
  · simpa using hnat a
  · rw [Int.cast_neg, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg]; simpa using hnat a

theorem torusBall_add_intToTorus_subset {d N : ℕ} [NeZero N] (i : Fin d → ZMod N)
    {z : Fin d → ℤ} {R L : ℕ} (hz : ∀ m : Fin d, (z m).natAbs ≤ L) :
    torusBall (i + intToTorus z) R ⊆ torusBall i (R + L) := fun x hx ↦ by
  rw [mem_torusBall] at hx ⊢; intro m
  have hsplit : (x - i) m = (x - (i + intToTorus (N := N) z)) m + (z m : ZMod N) := by
    simp only [Pi.sub_apply, Pi.add_apply, intToTorus_apply]; ring
  rw [hsplit]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (hx m) ((natAbs_valMinAbs_intCast_le (z m)).trans (hz m))))

theorem disjoint_torusBall_of_lt_natAbs_valMinAbs {d N : ℕ} [NeZero N]
    {i j : Fin d → ZMod N} {R : ℕ} (h : ∃ m : Fin d, 2 * R < ((i - j) m).valMinAbs.natAbs) :
    Disjoint (torusBall i R) (torusBall j R) := by
  rw [Finset.disjoint_left]; intro x hxi hxj; rcases h with ⟨m, hm⟩
  have h1 := mem_torusBall.mp hxi m; have h2 := mem_torusBall.mp hxj m
  have heq : (i - j) m = (x - j) m + -((x - i) m) := by simp only [Pi.sub_apply]; ring
  have htri := (ZMod.natAbs_valMinAbs_add_le ((x - j) m) (-((x - i) m))).trans
    (Int.natAbs_add_le _ _)
  rw [← heq, ZMod.natAbs_valMinAbs_neg] at htri; omega

theorem iIndepFun_bernoulliProdProfile_of_disjoint_hasCylinderSupport {Λ ι : Type*}
    (u : Λ → ℝ) {S : ι → Finset Λ} {g : ι → (Λ → Bool) → ℝ}
    (hcs : ∀ a : ι, HasCylinderSupport (S a) (g a))
    (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b)) :
    iIndepFun g (bernoulliProdMeasure fun k : Λ ↦ Set.projIcc 0 1 zero_le_one (u k)) := by
  classical
  set p : Λ → unitInterval := fun k ↦ Set.projIcc 0 1 zero_le_one (u k)
  have hind_coord := iIndepFun_eval_bernoulliProdMeasure p
  have hind_block : iIndepFun (fun (a : ι) (η : Λ → Bool) ↦ (S a).restrict η)
      (bernoulliProdMeasure p) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro F sets hsets
    induction F using Finset.induction with
    | empty => simp
    | @insert a₀ F' ha₀ ih =>
      have hdisj_u : Disjoint (S a₀) (F'.biUnion S) := by
        rw [Finset.disjoint_biUnion_right]; exact fun b hb ↦ hdisj fun h ↦ ha₀ (h ▸ hb)
      have hind2 := hind_coord.indepFun_finset (S a₀) (F'.biUnion S) hdisj_u measurable_pi_apply
      let Φ : (F'.biUnion S → Bool) → (∀ b : F', S b.1 → Bool) :=
        fun w b k ↦ w ⟨k.1, Finset.mem_biUnion.mpr ⟨b.1, b.2, k.2⟩⟩
      have hΦ : Measurable Φ :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      let E : Set (∀ b : F', S b.1 → Bool) := Set.univ.pi fun b : F' ↦ sets b.1
      have hmul := (hind2.comp measurable_id hΦ).measure_inter_preimage_eq_mul (sets a₀) E
        (hsets a₀ (Finset.mem_insert_self a₀ F'))
        (.univ_pi fun b ↦ hsets b.1 (Finset.mem_insert_of_mem b.2))
      have hpre : (Φ ∘ fun (η : Λ → Bool) (k : F'.biUnion S) ↦ η k.1) ⁻¹' E =
          ⋂ b ∈ F', (S b).restrict ⁻¹' sets b := by ext η; simp [E, Φ]; rfl
      change bernoulliProdMeasure p (⋂ a ∈ insert a₀ F', (S a).restrict ⁻¹' sets a) = _
      rw [Function.id_comp] at hmul
      change bernoulliProdMeasure p ((S a₀).restrict ⁻¹' sets a₀ ∩ _) =
        bernoulliProdMeasure p ((S a₀).restrict ⁻¹' sets a₀) * _ at hmul
      rw [hpre] at hmul; rw [Finset.set_biInter_insert, hmul, Finset.prod_insert ha₀,
        ih (fun b hb ↦ hsets b (Finset.mem_insert_of_mem hb))]
  choose F hF using fun a ↦ (hasCylinderSupport_iff_exists_comp_restrict (S a) (g a)).mp (hcs a)
  exact (hind_block.comp F fun a ↦ measurable_of_finite (F a)).congr
    fun a ↦ Filter.Eventually.of_forall fun η ↦ congrFun (hF a).symm η

theorem iIndepFun_torus_of_disjoint_hasCylinderSupport {d N : ℕ} {ι : Type*}
    (u : (Fin d → ZMod N) → ℝ) {S : ι → Finset (Fin d → ZMod N)}
    {g : ι → ((Fin d → ZMod N) → Bool) → ℝ} (hcs : ∀ a : ι, HasCylinderSupport (S a) (g a))
    (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b)) : iIndepFun g (bernoulliProdProfile u) :=
  iIndepFun_bernoulliProdProfile_of_disjoint_hasCylinderSupport u hcs hdisj

private lemma natAbs_valMinAbs_sub_ge_of_mod_eq {N L M : ℕ} [NeZero N] (hM : 1 ≤ M)
    (hLN : M + L ≤ N + 1) {a b : ℤ} (ha0 : 0 ≤ a) (haL : a < (L : ℤ))
    (hb0 : 0 ≤ b) (hbL : b < (L : ℤ)) (hab : a ≠ b) (hmod : a % (M : ℤ) = b % (M : ℤ)) :
    M ≤ ((a : ZMod N) - (b : ZMod N)).valMinAbs.natAbs := by
  have hsymm : ∀ {x y : ℤ}, 0 ≤ x → x < (L : ℤ) → 0 ≤ y → y < (L : ℤ) → x < y →
      x % (M : ℤ) = y % (M : ℤ) → M ≤ ((y : ZMod N) - (x : ZMod N)).valMinAbs.natAbs := by
    intro x y hx0 _ _ hyL hxy hm
    let k : ℕ := (y - x).toNat
    have hk_eq : ((k : ℕ) : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
    have hdvd : (M : ℤ) ∣ (y - x) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm.symm)
    have hMk : M ≤ k := Nat.le_of_dvd (by omega) (by rw [← Int.ofNat_dvd, hk_eq]; exact hdvd)
    have hcast : (y : ZMod N) - (x : ZMod N) = (k : ZMod N) := by
      have : ((k : ℤ) : ZMod N) = (y : ZMod N) - (x : ZMod N) := by rw [hk_eq, Int.cast_sub]
      simpa using this.symm
    rw [hcast, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast N k, Nat.mod_eq_of_lt (by omega)]
    exact le_min hMk (by omega)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hneg : (a : ZMod N) - (b : ZMod N) = -((b : ZMod N) - (a : ZMod N)) := by ring
    rw [hneg, ZMod.natAbs_valMinAbs_neg]; exact hsymm ha0 haL hb0 hbL hlt hmod
  · exact hsymm hb0 hbL ha0 haL hgt hmod.symm

private lemma hasSubgaussianMGF_sum_latticeBlock_torusBall_aux {d N L R : ℕ} [NeZero N]
    (hLN : 2 * R + L ≤ N) (u : (Fin d → ZMod N) → ℝ) (ctr : (Fin d → ℤ) → (Fin d → ZMod N))
    (hctr : ∀ j₁ j₂ : Fin d → ℤ, ∀ m : Fin d, ((ctr j₁ - ctr j₂) m).valMinAbs.natAbs =
      ((j₁ m : ZMod N) - (j₂ m : ZMod N)).valMinAbs.natAbs)
    (α : (Fin d → ℤ) → ℝ) {Y : (Fin d → ℤ) → ((Fin d → ZMod N) → Bool) → ℝ} {c : ℝ≥0}
    (hcs : ∀ j ∈ latticeBlock d L, HasCylinderSupport (torusBall (ctr j) R) (Y j))
    (hY : ∀ j ∈ latticeBlock d L, HasSubgaussianMGF (Y j) c (bernoulliProdProfile u)) :
    HasSubgaussianMGF (fun η ↦ ∑ j ∈ latticeBlock d L, α j * Y j η)
      ((((2 * R + 1) ^ d : ℕ) : ℝ≥0) * ∑ j ∈ latticeBlock d L, ‖α j‖₊ ^ 2 * c)
      (bernoulliProdProfile u) := by
  let M : ℕ := 2 * R + 1
  let color : (Fin d → ℤ) → (Fin d → ℤ) := fun j m ↦ j m % (M : ℤ)
  have hcol : ∀ j ∈ latticeBlock d L, color j ∈ latticeBlock d M := fun j _ ↦
    mem_latticeBlock.mpr fun m ↦ ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hind : ∀ k ∈ latticeBlock d M,
      iIndepFun (fun j : {j : Fin d → ℤ // j ∈ latticeBlock d L ∧ color j = k} ↦ Y j.1)
        (bernoulliProdProfile u) := fun k _ ↦ by
    refine iIndepFun_torus_of_disjoint_hasCylinderSupport u
      (fun j ↦ hcs j.1 j.2.1) fun j₁ j₂ hne ↦ ?_
    obtain ⟨m, hm⟩ := Function.ne_iff.mp (fun h : j₁.1 = j₂.1 ↦ hne (Subtype.ext h))
    have hj1 := mem_latticeBlock.mp j₁.2.1 m; have hj2 := mem_latticeBlock.mp j₂.2.1 m
    have hdist := natAbs_valMinAbs_sub_ge_of_mod_eq (by omega : 1 ≤ M) (by omega : M + L ≤ N + 1)
      hj1.1 hj1.2 hj2.1 hj2.2 hm (congrFun (j₁.2.2.trans j₂.2.2.symm) m)
    exact disjoint_torusBall_of_lt_natAbs_valMinAbs ⟨m, by rw [hctr]; omega⟩
  have hsg := HasSubgaussianMGF.sum_mul_of_chromatic_iIndepFun hcol α (c := fun _ ↦ c) hY hind
  rwa [card_latticeBlock d M] at hsg

theorem hasSubgaussianMGF_sum_latticeBlock_sub_torusBall {d N L R : ℕ} [NeZero N]
    (hLN : 2 * R + L ≤ N) (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N)
    (α : (Fin d → ℤ) → ℝ) {Y : (Fin d → ℤ) → ((Fin d → ZMod N) → Bool) → ℝ} {c : ℝ≥0}
    (hcs : ∀ j ∈ latticeBlock d L, HasCylinderSupport (torusBall (i - intToTorus j) R) (Y j))
    (hY : ∀ j ∈ latticeBlock d L, HasSubgaussianMGF (Y j) c (bernoulliProdProfile u)) :
    HasSubgaussianMGF (fun η ↦ ∑ j ∈ latticeBlock d L, α j * Y j η)
      ((((2 * R + 1) ^ d : ℕ) : ℝ≥0) * ∑ j ∈ latticeBlock d L, ‖α j‖₊ ^ 2 * c)
      (bernoulliProdProfile u) :=
  hasSubgaussianMGF_sum_latticeBlock_torusBall_aux hLN u (fun j ↦ i - intToTorus (N := N) j)
    (fun j₁ j₂ m ↦ by
      have h : ((i - intToTorus (N := N) j₁ - (i - intToTorus (N := N) j₂)) m) =
          -((j₁ m : ZMod N) - (j₂ m : ZMod N)) := by
        simp only [Pi.sub_apply, intToTorus_apply]; ring
      rw [h, ZMod.natAbs_valMinAbs_neg]) α hcs hY

theorem hasSubgaussianMGF_sum_latticeBlock_add_torusBall {d N L R : ℕ} [NeZero N]
    (hLN : 2 * R + L ≤ N) (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) (α : (Fin d → ℤ) → ℝ)
    {Y : (Fin d → ℤ) → ((Fin d → ZMod N) → Bool) → ℝ} {c : ℝ≥0}
    (hcs : ∀ j ∈ latticeBlock d L, HasCylinderSupport (torusBall (i + intToTorus j) R) (Y j))
    (hY : ∀ j ∈ latticeBlock d L, HasSubgaussianMGF (Y j) c (bernoulliProdProfile u)) :
    HasSubgaussianMGF (fun η ↦ ∑ j ∈ latticeBlock d L, α j * Y j η)
      ((((2 * R + 1) ^ d : ℕ) : ℝ≥0) * ∑ j ∈ latticeBlock d L, ‖α j‖₊ ^ 2 * c)
      (bernoulliProdProfile u) :=
  hasSubgaussianMGF_sum_latticeBlock_torusBall_aux hLN u (fun j ↦ i + intToTorus (N := N) j)
    (fun j₁ j₂ m ↦ congrArg (fun x : ZMod N ↦ x.valMinAbs.natAbs)
      (by simp only [Pi.sub_apply, Pi.add_apply, intToTorus_apply]; ring)) α hcs hY

theorem integral_mul_le_klDiv_add_log_exp {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsProbabilityMeasure ν] {f : S → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x ∂ν = 1) {γ : ℝ} (hγ : 0 < γ) (Z : S → ℝ) :
    ∫ x, Z x * f x ∂ν ≤
      γ⁻¹ * ((InformationTheory.klDiv (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) ν).toReal +
        Real.log (∫ x, Real.exp (γ * Z x) ∂ν)) := by
  cases nonempty_fintype S
  set μ := ν.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hfev : ∀ᵐ x ∂ν, 0 ≤ f x := Filter.Eventually.of_forall hf0
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite hfev, hf1, ENNReal.ofReal_one]⟩
  have hkl_ne_top : InformationTheory.klDiv μ ν ≠ ∞ :=
    InformationTheory.klDiv_ne_top (withDensity_absolutelyContinuous ν _) Integrable.of_finite
  have hle := (ENNReal.ofReal_le_iff_le_toReal hkl_ne_top).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (μ := μ) (ν := ν) (f := fun x ↦ γ * Z x) Integrable.of_finite Integrable.of_finite)
  let f_nn : S → ℝ≥0 := fun x ↦ Real.toNNReal (f x)
  have hμ_eq : μ = ν.withDensity (fun x ↦ (f_nn x : ℝ≥0∞)) := rfl
  have hint_eq : ∫ x, (γ * Z x) ∂μ = γ * ∫ x, Z x * f x ∂ν := by
    rw [hμ_eq, integral_withDensity_eq_integral_smul (measurable_of_countable f_nn),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [NNReal.smul_def, Real.coe_toNNReal (f x) (hf0 x)]; ring
  rw [hint_eq] at hle
  exact (le_inv_mul_iff₀ hγ).mpr (by linarith)

private def torusHalfModColor {N : ℕ} (M : ℕ) [NeZero M] (x : ZMod N) : Bool × Fin M :=
  (decide (2 * x.val < N), ⟨x.val % M, Nat.mod_lt _ (NeZero.pos M)⟩)

private lemma natAbs_valMinAbs_sub_ge_of_torusHalfModColor_eq {N M : ℕ} [NeZero N] [NeZero M]
    {x y : ZMod N} (hxy : x ≠ y) (hcol : torusHalfModColor M x = torusHalfModColor M y) :
    M ≤ (x - y).valMinAbs.natAbs := by
  have hval_ne : x.val ≠ y.val := fun h ↦ hxy (ZMod.val_injective N h)
  have hdec : decide (2 * x.val < N) = decide (2 * y.val < N) := congrArg Prod.fst hcol
  have hmod : x.val % M = y.val % M := Fin.mk.inj (congrArg Prod.snd hcol)
  have haux : ∀ {a b : ZMod N}, a.val < b.val →
      decide (2 * a.val < N) = decide (2 * b.val < N) → a.val % M = b.val % M →
      M ≤ (b - a).valMinAbs.natAbs := by
    intro a b hab hdec' hmod'
    let k : ℕ := b.val - a.val
    have hMk : M ≤ k :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hab) ((Nat.modEq_iff_dvd' hab.le).mp hmod')
    have hbN : b.val < N := b.val_lt
    have h2k : 2 * k < N := by
      by_cases h2b : 2 * b.val < N
      · omega
      · have h2a : ¬ (2 * a.val < N) := fun h2a ↦ by simp [h2a, h2b] at hdec'
        omega
    have hcast : b - a = (k : ZMod N) := by
      have h1 : ((a.val : ZMod N)) + (k : ZMod N) = (b.val : ZMod N) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hab.le]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
      exact sub_eq_of_eq_add' h1.symm
    rw [hcast, ZMod.valMinAbs_natCast_of_le_half (by omega : k ≤ N / 2)]; exact hMk
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have h := haux hlt hdec hmod
    have hneg : x - y = -(y - x) := by ring
    rwa [hneg, ZMod.natAbs_valMinAbs_neg]
  · exact haux hgt hdec.symm hmod.symm

theorem integral_sum_mul_le_of_torusBall_hasCylinderSupport {d N : ℕ} [NeZero N] (R : ℕ)
    (u : (Fin d → ZMod N) → ℝ) {Z : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ}
    (hZ : ∀ i, HasCylinderSupport (torusBall i R) (Z i))
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η)
    (hf1 : ∫ η, f η ∂bernoulliProdProfile u = 1) {γ : ℝ} (hγ : 0 < γ) :
    ∫ η, (∑ i : Fin d → ZMod N, Z i η) * f η ∂bernoulliProdProfile u ≤
      γ⁻¹ * (((4 * R + 2 : ℕ) : ℝ) ^ d *
          (InformationTheory.klDiv
            ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
            (bernoulliProdProfile u)).toReal +
        ∑ i : Fin d → ZMod N, Real.log (∫ η, Real.exp (γ * Z i η) ∂bernoulliProdProfile u)) := by
  classical
  set ν := bernoulliProdProfile u
  set H := (InformationTheory.klDiv (ν.withDensity (fun η ↦ ENNReal.ofReal (f η))) ν).toReal
  let M : ℕ := 2 * R + 1
  have : NeZero M := ⟨by omega⟩
  let col : (Fin d → ZMod N) → (Fin d → Bool × Fin M) := fun i m ↦ torusHalfModColor M (i m)
  let cls : (Fin d → Bool × Fin M) → Finset (Fin d → ZMod N) :=
    fun c ↦ Finset.univ.filter fun i ↦ col i = c
  have hpart : ∀ η, (∑ i : Fin d → ZMod N, Z i η) * f η =
      ∑ c : Fin d → Bool × Fin M, (∑ i ∈ cls c, Z i η) * f η := fun η ↦ by
    rw [← Finset.sum_mul, ← Finset.sum_fiberwise Finset.univ col (fun i ↦ Z i η)]
  simp_rw [hpart]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hcls_le : ∀ c : Fin d → Bool × Fin M,
      ∫ η, (∑ i ∈ cls c, Z i η) * f η ∂ν ≤
        γ⁻¹ * (H + ∑ i ∈ cls c, Real.log (∫ η, Real.exp (γ * Z i η) ∂ν)) := fun c ↦ by
    have hdv := integral_mul_le_klDiv_add_log_exp ν hf0 hf1 hγ (fun η ↦ ∑ i ∈ cls c, Z i η)
    have hind : iIndepFun (fun (i : cls c) η ↦ Z i.1 η) ν := by
      refine iIndepFun_torus_of_disjoint_hasCylinderSupport u (fun i ↦ hZ i.1) fun i j hne ↦ ?_
      obtain ⟨m, hm⟩ := Function.ne_iff.mp (fun h : i.1 = j.1 ↦ hne (Subtype.ext h))
      have hcm : torusHalfModColor M (i.1 m) = torusHalfModColor M (j.1 m) :=
        congrFun ((Finset.mem_filter.mp i.2).2.trans (Finset.mem_filter.mp j.2).2.symm) m
      have hdist := natAbs_valMinAbs_sub_ge_of_torusHalfModColor_eq hm hcm
      have hsub : ((i.1 - j.1) m) = i.1 m - j.1 m := rfl
      exact disjoint_torusBall_of_lt_natAbs_valMinAbs ⟨m, by rw [hsub]; omega⟩
    have hexp_prod : ∫ η, Real.exp (γ * ∑ i ∈ cls c, Z i η) ∂ν =
        ∏ i ∈ cls c, ∫ η, Real.exp (γ * Z i η) ∂ν := by
      have h1 : ∀ η, Real.exp (γ * ∑ i ∈ cls c, Z i η) =
          ∏ i : cls c, Real.exp (γ * Z i.1 η) := fun η ↦ by
        rw [Finset.mul_sum, Real.exp_sum,
          ← Finset.prod_coe_sort (cls c) (fun i ↦ Real.exp (γ * Z i η))]
      simp_rw [h1]
      rw [hind.integral_fun_prod_comp (f := fun _ x ↦ Real.exp (γ * x))
        (fun i ↦ (hZ i.1).measurable.aemeasurable)
        (fun _ ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
          |>.aestronglyMeasurable)]
      exact Finset.prod_coe_sort (cls c) (fun i ↦ ∫ η, Real.exp (γ * Z i η) ∂ν)
    have hexp_pos : ∀ i : Fin d → ZMod N, 0 < ∫ η, Real.exp (γ * Z i η) ∂ν := fun i ↦ by
      obtain ⟨B, _, hB⟩ := (hZ i).exists_abs_le
      have hlo : ∀ η, Real.exp (-|γ| * B) ≤ Real.exp (γ * Z i η) := fun η ↦
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left (hB η) (abs_nonneg γ)
          linarith [neg_abs_le (γ * Z i η), abs_mul γ (Z i η)])
      calc (0 : ℝ) < Real.exp (-|γ| * B) := Real.exp_pos _
        _ = ∫ _η, Real.exp (-|γ| * B) ∂ν := by simp
        _ ≤ ∫ η, Real.exp (γ * Z i η) ∂ν :=
            integral_mono (integrable_const _) Integrable.of_finite hlo
    rwa [hexp_prod, Real.log_prod fun i _ ↦ (hexp_pos i).ne'] at hdv
  calc ∑ c : Fin d → Bool × Fin M, ∫ η, (∑ i ∈ cls c, Z i η) * f η ∂ν
      ≤ ∑ c : Fin d → Bool × Fin M,
          γ⁻¹ * (H + ∑ i ∈ cls c, Real.log (∫ η, Real.exp (γ * Z i η) ∂ν)) :=
        Finset.sum_le_sum fun c _ ↦ hcls_le c
    _ = γ⁻¹ * ((∑ _c : Fin d → Bool × Fin M, H) +
          ∑ c : Fin d → Bool × Fin M, ∑ i ∈ cls c, Real.log (∫ η, Real.exp (γ * Z i η) ∂ν)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = γ⁻¹ * (((4 * R + 2 : ℕ) : ℝ) ^ d * H +
          ∑ i : Fin d → ZMod N, Real.log (∫ η, Real.exp (γ * Z i η) ∂ν)) := by
        rw [Finset.sum_fiberwise Finset.univ col]
        have hcard : Fintype.card (Fin d → Bool × Fin M) = (4 * R + 2) ^ d := by
          simp [Fintype.card_pi, Fintype.card_prod, M]; congr 1; omega
        simp [Finset.sum_const, Finset.card_univ, hcard]

theorem sum_integral_mul_le_of_torusBall_hasCylinderSupport {d N : ℕ} [NeZero N] (R : ℕ)
    (u : (Fin d → ZMod N) → ℝ) {Z : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ}
    (hZ : ∀ i, HasCylinderSupport (torusBall i R) (Z i))
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η)
    (hf1 : ∫ η, f η ∂bernoulliProdProfile u = 1) {γ B : ℝ} (hγ : 0 < γ)
    (hmgf : ∀ i, Real.log (∫ η, Real.exp (γ * Z i η) ∂bernoulliProdProfile u) ≤ B) :
    ∑ i : Fin d → ZMod N, ∫ η, Z i η * f η ∂bernoulliProdProfile u ≤
      γ⁻¹ * (((4 * R + 2 : ℕ) : ℝ) ^ d *
          (InformationTheory.klDiv
            ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
            (bernoulliProdProfile u)).toReal + (N : ℝ) ^ d * B) := by
  rw [← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (Finset.sum_mul _ _ _).symm)]
  refine (integral_sum_mul_le_of_torusBall_hasCylinderSupport R u hZ hf0 hf1 hγ).trans ?_
  gcongr
  exact (Finset.sum_le_sum fun i _ ↦ hmgf i).trans_eq
    (by simp [Finset.sum_const, Finset.card_univ])

/-- Backward mesoscopic box average
$\overleftarrow{\phi}_i = \ell^{-d} \sum_{j \in \Lambda_\ell} \phi(i - j)$ on the torus. -/
noncomputable def leftBoxMean {d N : ℕ} (ℓ : ℕ) (ϕ : (Fin d → ZMod N) → ℝ)
    (i : Fin d → ZMod N) : ℝ := ((ℓ : ℝ) ^ d)⁻¹ * ∑ j ∈ latticeBlock d ℓ, ϕ (i - intToTorus j)
theorem leftBoxMean_def {d N : ℕ} (ℓ : ℕ) (ϕ : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    leftBoxMean ℓ ϕ i = ((ℓ : ℝ) ^ d)⁻¹ * ∑ j ∈ latticeBlock d ℓ, ϕ (i - intToTorus j) := rfl

/-- Forward mesoscopic box average
$\overrightarrow{\psi}_i = \ell^{-d} \sum_{j \in \Lambda_\ell} \psi(i + j)$ on the torus. -/
noncomputable def rightBoxMean {d N : ℕ} (ℓ : ℕ) (ψ : (Fin d → ZMod N) → ℝ)
    (i : Fin d → ZMod N) : ℝ := ((ℓ : ℝ) ^ d)⁻¹ * ∑ j ∈ latticeBlock d ℓ, ψ (i + intToTorus j)
theorem rightBoxMean_def {d N : ℕ} (ℓ : ℕ) (ψ : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    rightBoxMean ℓ ψ i = ((ℓ : ℝ) ^ d)⁻¹ * ∑ j ∈ latticeBlock d ℓ, ψ (i + intToTorus j) := rfl

/-- Mesoscopically averaged creation fluctuation sum
$V^{+,\ell}(u, \eta) = \sum_{i} \overleftarrow{\theta^+}_i \overrightarrow{\omega^+}_i$. -/
noncomputable def schellingVPlusAvg {d N : ℕ} [NeZero N] (V : Finset (Fin d → ZMod N))
    (T : ℝ) (ℓ : ℕ) (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) : ℝ :=
  ∑ i : Fin d → ZMod N,
    leftBoxMean ℓ (fun k ↦ thetaPlusSite V T u k η) i *
      rightBoxMean ℓ (fun k ↦ omegaPlusSite u k η) i
theorem schellingVPlusAvg_def {d N : ℕ} [NeZero N] (V : Finset (Fin d → ZMod N))
    (T : ℝ) (ℓ : ℕ) (u : (Fin d → ZMod N) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    schellingVPlusAvg V T ℓ u η = ∑ i : Fin d → ZMod N,
      leftBoxMean ℓ (fun k ↦ thetaPlusSite V T u k η) i *
        rightBoxMean ℓ (fun k ↦ omegaPlusSite u k η) i := rfl

theorem sum_leftBoxMean_mul_rightBoxMean {d N ℓ : ℕ} [NeZero N]
    (ϕ ψ : (Fin d → ZMod N) → ℝ) :
    ∑ x : Fin d → ZMod N, leftBoxMean ℓ ϕ x * rightBoxMean ℓ ψ x =
      ∑ i : Fin d → ZMod N, ∑ z ∈ latticeBlock d (2 * ℓ - 1),
        ϕ i * ψ (i + intToTorus z) * boxUniformConv d ℓ z := by
  classical
  have h1 : ∑ x : Fin d → ZMod N, leftBoxMean ℓ ϕ x * rightBoxMean ℓ ψ x =
      ∑ y ∈ latticeBlock d ℓ, ∑ x : Fin d → ZMod N, ∑ w ∈ latticeBlock d ℓ,
        ϕ (x - intToTorus y) * ψ (x + intToTorus w) * (boxUniform d ℓ y * boxUniform d ℓ w) := by
    conv_lhs =>
      arg 2; ext x
      rw [leftBoxMean_def, rightBoxMean_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw ↦ by rw [boxUniform_of_mem hy, boxUniform_of_mem hw]; ring
  have h2 : ∀ y ∈ latticeBlock d ℓ,
      (∑ x : Fin d → ZMod N, ∑ w ∈ latticeBlock d ℓ,
        ϕ (x - intToTorus y) * ψ (x + intToTorus w) * (boxUniform d ℓ y * boxUniform d ℓ w)) =
      ∑ i : Fin d → ZMod N, ∑ w ∈ latticeBlock d ℓ,
        ϕ i * ψ (i + intToTorus (y + w)) * (boxUniform d ℓ y * boxUniform d ℓ w) := fun y _ ↦
    (Fintype.sum_equiv (Equiv.addRight (intToTorus (N := N) y))
      (fun i : Fin d → ZMod N ↦ ∑ w ∈ latticeBlock d ℓ,
        ϕ i * ψ (i + intToTorus (y + w)) * (boxUniform d ℓ y * boxUniform d ℓ w))
      (fun x : Fin d → ZMod N ↦ ∑ w ∈ latticeBlock d ℓ,
        ϕ (x - intToTorus y) * ψ (x + intToTorus w) * (boxUniform d ℓ y * boxUniform d ℓ w))
      fun i ↦ Finset.sum_congr rfl fun w _ ↦ by
        dsimp only [Equiv.coe_addRight]
        rw [add_sub_cancel_right, intToTorus_add, add_assoc]).symm
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [boxUniformConv_def, Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hbij : ∑ w ∈ latticeBlock d ℓ,
        ϕ i * ψ (i + intToTorus (y + w)) * (boxUniform d ℓ y * boxUniform d ℓ w) =
      ∑ z ∈ (latticeBlock d ℓ).image (fun w ↦ w + y),
        ϕ i * ψ (i + intToTorus z) * (boxUniform d ℓ y * boxUniform d ℓ (z - y)) := by
    rw [Finset.sum_image fun a _ b _ hab ↦ add_right_cancel hab]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [add_comm y w]
  rw [hbij]
  refine Finset.sum_subset (image_add_latticeBlock_subset hy) fun z _ hz ↦ ?_
  have hzy : z - y ∉ latticeBlock d ℓ := fun hmem ↦
    hz (Finset.mem_image.mpr ⟨z - y, hmem, sub_add_cancel z y⟩)
  rw [boxUniform_of_not_mem hzy, mul_zero, mul_zero]

theorem schellingVPlusAvg_eq_sum_boxUniformConv {d N ℓ : ℕ} [NeZero N]
    (V : Finset (Fin d → ZMod N)) (T : ℝ) (u : (Fin d → ZMod N) → ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    schellingVPlusAvg V T ℓ u η = ∑ i : Fin d → ZMod N, ∑ z ∈ latticeBlock d (2 * ℓ - 1),
      thetaPlusSite V T u i η * omegaPlusSite u (i + intToTorus z) η * boxUniformConv d ℓ z :=
  sum_leftBoxMean_mul_rightBoxMean
    (fun k ↦ thetaPlusSite V T u k η) (fun k ↦ omegaPlusSite u k η)

theorem integral_schellingVPlusAvg_mul_le_max {d N ℓ : ℕ} [NeZero d] [NeZero N]
    (V : Finset (Fin d → ZMod N)) (T : ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (hrℓ : torusBoxRadius V < ℓ) (hN : 2 * torusBoxRadius V + ℓ ≤ N)
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η)
    (hf1 : ∫ η, f η ∂bernoulliProdProfile u = 1) :
    ∫ η, schellingVPlusAvg V T ℓ u η * f η ∂bernoulliProdProfile u ≤
      (20 : ℝ) ^ d * ε⁻¹ * ((max 1 (torusBoxRadius V) : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
        ((InformationTheory.klDiv
          ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
          (bernoulliProdProfile u)).toReal + ((N : ℝ) ^ d) / ((ℓ : ℝ) ^ d)) := by
  set r := torusBoxRadius V
  set r' : ℕ := max 1 r
  have hr'1 : 1 ≤ r' := le_max_left 1 r
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) ^ d := by positivity
  have hr'_pos : (0 : ℝ) < (r' : ℝ) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hr'1) _
  let X : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ :=
    fun i η ↦ leftBoxMean ℓ (fun k ↦ thetaPlusSite V T u k η) i
  let Y : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ :=
    fun i η ↦ rightBoxMean ℓ (fun k ↦ omegaPlusSite u k η) i
  let cX : ℝ≥0 := (((2 * r + 1) ^ d : ℕ) : ℝ≥0) *
    ∑ _j ∈ latticeBlock d ℓ, ‖((ℓ : ℝ) ^ d)⁻¹‖₊ ^ 2 * (1 / 4)
  let cY : ℝ≥0 := (((2 * 0 + 1) ^ d : ℕ) : ℝ≥0) *
    ∑ _j ∈ latticeBlock d ℓ, ‖((ℓ : ℝ) ^ d)⁻¹‖₊ ^ 2 * (1 / (4 * Real.toNNReal ε ^ 2))
  have hX_sg : ∀ i, HasSubgaussianMGF (X i) cX (bernoulliProdProfile u) := fun i ↦
    (hasSubgaussianMGF_sum_latticeBlock_sub_torusBall (L := ℓ) (R := r) hN u i
      (fun _ ↦ ((ℓ : ℝ) ^ d)⁻¹) (Y := fun j η ↦ thetaPlusSite V T u (i - intToTorus j) η)
      (fun j _ ↦ (hasCylinderSupport_thetaPlusSite V T u (i - intToTorus j)).mono
        (image_add_subset_torusBall_torusBoxRadius V (i - intToTorus j)))
      (fun j _ ↦ hasSubgaussianMGF_thetaPlusSite V T u (i - intToTorus j))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [X, leftBoxMean_def, Finset.mul_sum])
  have hY_sg : ∀ i, HasSubgaussianMGF (Y i) cY (bernoulliProdProfile u) := fun i ↦
    (hasSubgaussianMGF_sum_latticeBlock_add_torusBall (L := ℓ) (R := 0)
      (by omega : 2 * 0 + ℓ ≤ N) u i (fun _ ↦ ((ℓ : ℝ) ^ d)⁻¹)
      (Y := fun j η ↦ omegaPlusSite u (i + intToTorus j) η)
      (fun j _ ↦ (hasCylinderSupport_omegaPlusSite u (i + intToTorus j)).mono
        (Finset.singleton_subset_iff.mpr (self_mem_torusBall _ 0)))
      (fun j _ ↦ hasSubgaussianMGF_omegaPlusSite_of_mem_Icc hε (hu (i + intToTorus j)))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Y, rightBoxMean_def, Finset.mul_sum])
  have hZ_cs : ∀ i, HasCylinderSupport (torusBall i (r + ℓ)) (fun η ↦ X i η * Y i η) := fun i ↦ by
    have hX_cs : HasCylinderSupport (torusBall i (r + ℓ)) (X i) := fun η₁ η₂ h ↦ by
      simp only [X, leftBoxMean_def]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : ∀ m : Fin d, ((-j) m).natAbs ≤ ℓ := fun m ↦ by
        have := mem_latticeBlock.mp hj m; simp only [Pi.neg_apply, Int.natAbs_neg]; omega
      have hsub : torusBall (i - intToTorus j) r ⊆ torusBall i (r + ℓ) := by
        rw [sub_eq_add_neg, ← intToTorus_neg]; exact torusBall_add_intToTorus_subset i hj_le
      exact hasCylinderSupport_thetaPlusSite V T u (i - intToTorus j) fun x hx ↦
        h x (hsub (image_add_subset_torusBall_torusBoxRadius V _ hx))
    have hY_cs : HasCylinderSupport (torusBall i (r + ℓ)) (Y i) := fun η₁ η₂ h ↦ by
      simp only [Y, rightBoxMean_def]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : ∀ m : Fin d, (j m).natAbs ≤ ℓ := fun m ↦ by
        have := mem_latticeBlock.mp hj m; omega
      have hsub := torusBall_mono i (by omega : 0 + ℓ ≤ r + ℓ)
        (torusBall_add_intToTorus_subset i (R := 0) hj_le (self_mem_torusBall _ 0))
      exact hasCylinderSupport_omegaPlusSite u (i + intToTorus j) fun x hx ↦
        h x (Finset.mem_singleton.mp hx ▸ hsub)
    exact hX_cs.mul hY_cs
  let γ : ℝ := ε * (ℓ : ℝ) ^ d / ((2 : ℝ) ^ d * (r' : ℝ) ^ ((d : ℝ) / 2))
  have hγ : 0 < γ := by positivity
  have hcard := card_latticeBlock d ℓ
  have hcX_le : (cX : ℝ) ≤ (4 : ℝ) ^ d * (r' : ℝ) ^ d / (4 * (ℓ : ℝ) ^ d) := by
    have hcX_eq : (cX : ℝ) = ((2 * r + 1 : ℕ) : ℝ) ^ d / (4 * (ℓ : ℝ) ^ d) := by
      dsimp only [cX]; push_cast
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, norm_inv, Real.norm_eq_abs,
        abs_of_pos hℓ_pos]; field_simp [hℓ_pos.ne']
    have hrr' : r ≤ r' := le_max_right 1 r
    have h2r : ((2 * r + 1 : ℕ) : ℝ) ≤ 4 * (r' : ℝ) := by
      exact_mod_cast (by omega : 2 * r + 1 ≤ 4 * r')
    rw [hcX_eq]
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) h2r d).trans_eq (mul_pow _ _ _)) (by positivity)
  have hcY_eq : (cY : ℝ) = 1 / (4 * ε ^ 2 * (ℓ : ℝ) ^ d) := by
    dsimp only [cY]; push_cast
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, one_pow, one_mul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hℓ_pos, Real.coe_toNNReal _ hε.le]
    field_simp [hℓ_pos.ne', hε.ne']
  have hγ_prod : 4 * |γ| * Real.sqrt ((cX : ℝ) * (cY : ℝ)) ≤ 1 := by
    rw [abs_of_pos hγ]
    have hr'_sq : ((r' : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (r' : ℝ) ^ d := by
      rw [← Real.rpow_natCast ((r' : ℝ) ^ ((d : ℝ) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg r')]; norm_num
    have h4 : (4 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
    have hprod_le : (cX : ℝ) * (cY : ℝ) ≤
        ((2 : ℝ) ^ d * (r' : ℝ) ^ ((d : ℝ) / 2) / (4 * ε * (ℓ : ℝ) ^ d)) ^ 2 :=
      (mul_le_mul_of_nonneg_right hcX_le (NNReal.coe_nonneg _)).trans_eq <| by
        rw [hcY_eq, div_pow, mul_pow, hr'_sq, h4]; field_simp [hℓ_pos.ne', hε.ne']
    have hsqrt_le := Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩
    calc 4 * γ * Real.sqrt ((cX : ℝ) * (cY : ℝ))
        ≤ 4 * γ * ((2 : ℝ) ^ d * (r' : ℝ) ^ ((d : ℝ) / 2) / (4 * ε * (ℓ : ℝ) ^ d)) := by gcongr
      _ = 1 := by dsimp [γ]; field_simp [hℓ_pos.ne', hε.ne', hr'_pos.ne']
  have hmgf : ∀ i,
      Real.log (∫ η, Real.exp (γ * (X i η * Y i η)) ∂bernoulliProdProfile u) ≤ Real.log 3 :=
    fun i ↦ (hX_sg i).log_integral_exp_mul_mul_le (hY_sg i) hγ_prod
  have hmain := integral_sum_mul_le_of_torusBall_hasCylinderSupport (r + ℓ) u hZ_cs hf0 hf1 hγ
  have hsum_log : ∑ i : Fin d → ZMod N,
      Real.log (∫ η, Real.exp (γ * (X i η * Y i η)) ∂bernoulliProdProfile u) ≤
        (N : ℝ) ^ d * Real.log 3 :=
    (Finset.sum_le_sum fun i _ ↦ hmgf i).trans_eq (by simp [Finset.sum_const, Finset.card_univ])
  set H := (InformationTheory.klDiv
    ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
    (bernoulliProdProfile u)).toReal
  have hH_nn : 0 ≤ H := ENNReal.toReal_nonneg
  have hle4 : ((4 * (r + ℓ) + 2 : ℕ) : ℝ) ≤ 10 * (ℓ : ℝ) := by
    exact_mod_cast (by omega : 4 * (r + ℓ) + 2 ≤ 10 * ℓ)
  have h4rℓ : ((4 * (r + ℓ) + 2 : ℕ) : ℝ) ^ d ≤ (10 : ℝ) ^ d * (ℓ : ℝ) ^ d :=
    (pow_le_pow_left₀ (by positivity) hle4 d).trans_eq (mul_pow _ _ _)
  have hlog3 : Real.log 3 ≤ (10 : ℝ) ^ d := by
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hd1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hγ_inv : γ⁻¹ = (2 : ℝ) ^ d * ε⁻¹ * (r' : ℝ) ^ ((d : ℝ) / 2) / (ℓ : ℝ) ^ d := by
    dsimp [γ]; field_simp [hℓ_pos.ne', hε.ne', hr'_pos.ne']
  have h20 : (2 : ℝ) ^ d * (10 : ℝ) ^ d = (20 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  calc ∫ η, schellingVPlusAvg V T ℓ u η * f η ∂bernoulliProdProfile u
      = ∫ η, (∑ i : Fin d → ZMod N, X i η * Y i η) * f η ∂bernoulliProdProfile u := rfl
    _ ≤ γ⁻¹ * (((4 * (r + ℓ) + 2 : ℕ) : ℝ) ^ d * H + (N : ℝ) ^ d * Real.log 3) :=
        hmain.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hγ.le))
    _ ≤ γ⁻¹ * ((10 : ℝ) ^ d * (ℓ : ℝ) ^ d * H + (N : ℝ) ^ d * (10 : ℝ) ^ d) := by gcongr
    _ = (20 : ℝ) ^ d * ε⁻¹ * (r' : ℝ) ^ ((d : ℝ) / 2) * (H + (N : ℝ) ^ d / (ℓ : ℝ) ^ d) := by
        rw [hγ_inv, ← h20]; field_simp [hℓ_pos.ne', hε.ne']

theorem integral_schellingVPlusAvg_mul_le {d N ℓ : ℕ} [NeZero d] [NeZero N]
    {V : Finset (Fin d → ZMod N)} (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty)
    (T : ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc ε (1 - ε))
    (hrℓ : torusBoxRadius V < ℓ) (hN : 2 * torusBoxRadius V + ℓ ≤ N)
    {f : ((Fin d → ZMod N) → Bool) → ℝ} (hf0 : ∀ η, 0 ≤ f η)
    (hf1 : ∫ η, f η ∂bernoulliProdProfile u = 1) :
    ∫ η, schellingVPlusAvg V T ℓ u η * f η ∂bernoulliProdProfile u ≤
      (20 : ℝ) ^ d * ε⁻¹ * (torusBoxRadius V : ℝ) ^ ((d : ℝ) / 2) *
        ((InformationTheory.klDiv
          ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
          (bernoulliProdProfile u)).toReal + ((N : ℝ) ^ d) / ((ℓ : ℝ) ^ d)) := by
  have hmax : ((max 1 (torusBoxRadius V) : ℕ) : ℝ) = (torusBoxRadius V : ℝ) := by
    exact_mod_cast max_eq_right (one_le_torusBoxRadius h0 hV)
  rw [← hmax]; exact integral_schellingVPlusAvg_mul_le_max V T hε hu hrℓ hN hf0 hf1

theorem exists_integral_schellingVPlusAvg_mul_le (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ {N ℓ : ℕ} [NeZero N] {V : Finset (Fin d → ZMod N)}
      (_ : (0 : Fin d → ZMod N) ∉ V) (_ : V.Nonempty) (T : ℝ) {ε : ℝ} (_ : 0 < ε)
      {u : (Fin d → ZMod N) → ℝ} (_ : ∀ i, u i ∈ Set.Icc ε (1 - ε))
      (_ : torusBoxRadius V < ℓ) (_ : 2 * (torusBoxRadius V + 2 * ℓ) < N)
      {f : ((Fin d → ZMod N) → Bool) → ℝ} (_ : ∀ η, 0 ≤ f η)
      (_ : ∫ η, f η ∂bernoulliProdProfile u = 1),
      ∫ η, schellingVPlusAvg V T ℓ u η * f η ∂bernoulliProdProfile u ≤
        C * ε⁻¹ * (torusBoxRadius V : ℝ) ^ ((d : ℝ) / 2) *
          ((InformationTheory.klDiv
            ((bernoulliProdProfile u).withDensity (fun η ↦ ENNReal.ofReal (f η)))
            (bernoulliProdProfile u)).toReal + ((N : ℝ) ^ d) / ((ℓ : ℝ) ^ d)) := by
  refine ⟨(20 : ℝ) ^ d, by positivity, ?_⟩
  intro N ℓ _ V h0 hV T ε hε u hu hrℓ hN f hf0 hf1
  exact integral_schellingVPlusAvg_mul_le h0 hV T hε hu hrℓ (by omega) hf0 hf1

end MesoscopicAverages

end Papers.arxiv_2302_09866
