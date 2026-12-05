module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v1, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.NonCheapLowMarginHighGamma
public import Papers.arxiv_2312_17131.ReinsuranceGamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Low-`\gamma` Thresholds, Auxiliary Integrals, and Free-Boundary Roots

This module formalizes the low-`\gamma` auxiliary gamma-integral functions (`\alpha_\gamma`,
`H_\beta`, `c_{3,1}`, `\bar{f}_\beta`, `\bar{g}`, `\underbar{b}`, `f_2`, `f_3`, `f_4`), Lemma
3.12 (`l4`), Remark 3.13 (`rem3_13`, defining `\gamma_2 \in (0, \gamma_1)`), and the unique
parameter roots `M_2` (`\eqref{e11}`) and `M_\gamma` (`\eqref{eqM1}`) of Subsection 3.1.2
(`\eta < \mu < 2\eta`) of Kelbert, Moreno-Franco, and Pogorelov, *Optimal Risk Policies and
Periodic Dividend Strategies for an Insurance Company* (`arXiv:2312.17131v1`), under standard Lean
axioms.

## Main declarations

* `alphaGamma`, `lowMarginHFunc`, `c31Coeff`, `fBarGeneral`, `fBarFunc`, `gBarFunc`,
  `bUnderbarThreshold`, `holdsE12`: auxiliary integrals and thresholds
  `\eqref{e5.1}`–`\eqref{e12}`.
* `f2Func`, `f3Func`, `f4Func`, `l4`, `gamma2Threshold`, `rem3_13`: monotonicity, boundary limits,
  and unique crossing threshold `\gamma_2 \in (0, \gamma_1)` (Lemma 3.12 and Remark 3.13).
* `lowMarginM2`, `lowMarginM2_spec`, `lowMarginZeroBarrierM`, `lowMarginZeroBarrierM_spec`: unique
  roots `M_2 \in [0, \underbar{b})` (`\eqref{e11}`) and `M_\gamma \in [0, \ln \alpha_\gamma)`
  (`\eqref{eqM1}`).

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: lines 626–755
  (`\eqref{e5.1}`–`\eqref{e12.4}`, `\eqref{eqM1}`, Lemma `\ref{l4}`, Remark `\ref{rem3.13}`) and
  Appendix `\ref{proof3}` (lines 1492–1585, 1608–1612).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2312_17131

/-! ### Part 1: Auxiliary Functions `\alpha_\gamma`, `H_\beta`, `c_{3,1}`, `\bar{f}_\beta`,
`\bar{g}`, and `\eqref{e12}` -/

/-- Auxiliary threshold `\alpha_\gamma = ((\gamma + \delta)/\gamma)(1 + \mu / (\sigma^2
\lambda_\gamma))` (`\eqref{eq5.3}`, `\eqref{e12.1}`). -/
def alphaGamma (δ σ μ η γ : ℝ) : ℝ :=
  ((γ + δ) / γ) * (1 + μ / (σ ^ 2 * lambdaGamma δ σ η γ))
/-- Definitional unfolding lemma for `alphaGamma`. -/
theorem alphaGamma_def : alphaGamma = fun δ σ μ η γ ↦
    ((γ + δ) / γ) * (1 + μ / (σ ^ 2 * lambdaGamma δ σ η γ)) := by rfl
@[simp, grind =] theorem alphaGamma_apply (δ σ μ η γ : ℝ) : alphaGamma δ σ μ η γ =
    ((γ + δ) / γ) * (1 + μ / (σ ^ 2 * lambdaGamma δ σ η γ)) := by rfl
/-- Rationalized representation of `\alpha_\gamma` (`\eqref{e12.1}`). -/
theorem alphaGamma_eq {δ σ μ η γ : ℝ} (_hδ : 0 < δ) (hσ : 0 < σ) (_hη : 0 ≤ η) :
    alphaGamma δ σ μ η γ =
      ((γ + δ) / γ) * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))) := by
  rw [alphaGamma_apply, lambdaGamma_def]
  have hprod : σ ^ 2 * ((-η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) / σ ^ 2) =
      -(η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) := by field_simp [hσ.ne']; ring
  rw [hprod, div_neg, ← sub_eq_add_neg]
/-- Strict positivity of `\alpha_\gamma` for `0 < \mu < 2\eta` and `\gamma > 0`. -/
theorem alphaGamma_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hμ2η : μ < 2 * η)
    (hγ : 0 < γ) : 0 < alphaGamma δ σ μ η γ := by
  rw [alphaGamma_eq hδ hσ hη.le]
  have hS : η < Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)) := by
    calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
      _ < Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)) :=
        Real.sqrt_lt_sqrt (sq_nonneg η) (by linarith [show 0 < 2 * σ ^ 2 * (δ + γ) by positivity])
  have hsub : 0 < 1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  positivity
/-- Boundary evaluation `\alpha_{\gamma_1} = 1`. -/
theorem alphaGamma_gamma1Threshold {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) : alphaGamma δ σ μ η (gamma1Threshold δ σ μ η) = 1 := by
  rw [alphaGamma_apply, lambdaGamma_gamma1Threshold hδ.le hσ hη.le hμ, gamma1Threshold_apply]
  have hne1 : η * μ + δ * σ ^ 2 ≠ 0 := by positivity
  have hne2 : 2 * δ * σ ^ 2 / μ + 2 * η - μ ≠ 0 := by
    linarith [show 0 < 2 * δ * σ ^ 2 / μ by positivity]
  have h1 : 1 + μ / (σ ^ 2 * (-2 * (η * μ + δ * σ ^ 2) / (μ * σ ^ 2))) =
      (2 * δ * σ ^ 2 + μ * (2 * η - μ)) / (2 * (η * μ + δ * σ ^ 2)) := by
    field_simp [hσ.ne', hμ.ne', hne1]; ring
  have h2 : (δ / μ * (2 * δ * σ ^ 2 / μ + 2 * η - μ) + δ) /
      (δ / μ * (2 * δ * σ ^ 2 / μ + 2 * η - μ)) =
      (2 * (η * μ + δ * σ ^ 2)) / (2 * δ * σ ^ 2 + μ * (2 * η - μ)) := by
    have hnum : δ / μ * (2 * δ * σ ^ 2 / μ + 2 * η - μ) + δ =
        2 * δ * (η * μ + δ * σ ^ 2) / μ ^ 2 := by field_simp [hμ.ne']; ring
    have hden : δ / μ * (2 * δ * σ ^ 2 / μ + 2 * η - μ) =
        δ * (2 * δ * σ ^ 2 + μ * (2 * η - μ)) / μ ^ 2 := by field_simp [hμ.ne']; ring
    rw [hnum, hden]; field_simp [hδ.ne', hμ.ne']
  have hne4 : 2 * δ * σ ^ 2 + μ * (2 * η - μ) ≠ 0 := by
    have : 0 < 2 * δ * σ ^ 2 := by positivity
    have : 0 < μ * (2 * η - μ) := mul_pos hμ (sub_pos.mpr hμ2η)
    linarith
  rw [h1, h2]; field_simp [hne1, hne4]

/-- Auxiliary integral `H_\beta(z) = \int_{e^{-\beta}}^z y^{-2} g(y)^{-1} dy` (`\eqref{e5.1}`). -/
def lowMarginHFunc (δ σ μ γ β z : ℝ) : ℝ :=
  ∫ y in Real.exp (-β)..z, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)
/-- Definitional unfolding lemma for `lowMarginHFunc`. -/
theorem lowMarginHFunc_def : lowMarginHFunc = fun δ σ μ γ β z ↦
    ∫ y in Real.exp (-β)..z, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y) := by rfl
@[simp, grind =] theorem lowMarginHFunc_apply (δ σ μ γ β z : ℝ) : lowMarginHFunc δ σ μ γ β z =
    ∫ y in Real.exp (-β)..z, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y) := by rfl
/-- Value of `lowMarginHFunc` at its lower limit `e^{-\beta}`. -/
theorem lowMarginHFunc_self (δ σ μ γ β : ℝ) :
    lowMarginHFunc δ σ μ γ β (Real.exp (-β)) = 0 := by
  rw [lowMarginHFunc_apply, intervalIntegral.integral_same]
private lemma uIcc_subset_Ioi_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.uIcc a b ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1
private lemma continuousOn_inv_sq_mul_gammaPdf {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) :
    ContinuousOn (fun y : ℝ ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) (Set.Ioi 0) :=
  continuousOn_const.div ((continuousOn_pow 2).mul (continuousOn_reinsuranceGammaPdf δ σ μ γ))
    fun _ hy ↦ mul_ne_zero (pow_ne_zero 2 (Set.mem_Ioi.mp hy).ne')
      (reinsuranceGammaPdf_pos hδ hσ hμ hγ hy).ne'
/-- Derivative of `z \mapsto H_\beta(z)` on `(0, \infty)`. -/
theorem hasDerivAt_lowMarginHFunc {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (β : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (lowMarginHFunc δ σ μ γ β) (1 / (z ^ 2 * reinsuranceGammaPdf δ σ μ γ z)) z := by
  have hc := continuousOn_inv_sq_mul_gammaPdf hδ hσ hμ hγ
  have hmeas : StronglyMeasurableAtFilter
      (fun y : ℝ ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) (𝓝 z) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx ↦ hc.continuousAt (isOpen_Ioi.mem_nhds hx)) z hz
  have hint : IntervalIntegrable (fun y : ℝ ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
      volume (Real.exp (-β)) z :=
    (hc.mono (uIcc_subset_Ioi_of_pos (Real.exp_pos _) hz)).intervalIntegrable
  simpa only [lowMarginHFunc_def] using
    intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hc.continuousAt (isOpen_Ioi.mem_nhds hz))
/-- Derivative of `\beta \mapsto H_\beta(z)` at fixed `z > 0`. -/
theorem hasDerivAt_lowMarginHFunc_beta {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) {z : ℝ} (hz : 0 < z) (β : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lowMarginHFunc δ σ μ γ t z)
      (Real.exp β / reinsuranceGammaPdf δ σ μ γ (Real.exp (-β))) β := by
  let q : ℝ → ℝ := fun u ↦ ∫ y in z..u, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)
  have h_eq : (fun t : ℝ ↦ lowMarginHFunc δ σ μ γ t z) = fun t : ℝ ↦ -q (Real.exp (-t)) := by
    refine funext fun t ↦ ?_; rw [lowMarginHFunc_apply]
    dsimp only [q]; rw [intervalIntegral.integral_symm]
  have hc := continuousOn_inv_sq_mul_gammaPdf hδ hσ hμ hγ
  set u := Real.exp (-β); have hu : 0 < u := Real.exp_pos (-β)
  have hq : HasDerivAt q (1 / (u ^ 2 * reinsuranceGammaPdf δ σ μ γ u)) u :=
    intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (uIcc_subset_Ioi_of_pos hz hu)).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun x hx ↦ hc.continuousAt (isOpen_Ioi.mem_nhds hx)) u hu)
      (hc.continuousAt (isOpen_Ioi.mem_nhds hu))
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-u) β := by
    simpa [u, mul_comm] using (hasDerivAt_id' β).neg.exp
  rw [h_eq]; refine (hq.comp β hexp).neg.congr_deriv ?_
  have hpdf_ne := (reinsuranceGammaPdf_pos hδ hσ hμ hγ hu).ne'
  have hexp_inv : Real.exp β = u⁻¹ := by dsimp only [u]; rw [Real.exp_neg, inv_inv]
  rw [hexp_inv]; field_simp [hu.ne', hpdf_ne]

/-- Smooth-fit coefficient `c_{3,1}(\beta)` (`\eqref{eq5.3}`). -/
def c31Coeff (δ σ μ η γ β : ℝ) : ℝ :=
  σ ^ 2 / (μ * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
    etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β (alphaGamma δ σ μ η γ)
/-- Definitional unfolding lemma for `c31Coeff`. -/
theorem c31Coeff_def : c31Coeff = fun δ σ μ η γ β ↦
    σ ^ 2 / (μ * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
      etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β (alphaGamma δ σ μ η γ) := by rfl
@[simp, grind =] theorem c31Coeff_apply (δ σ μ η γ β : ℝ) : c31Coeff δ σ μ η γ β =
    σ ^ 2 / (μ * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
      etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β (alphaGamma δ σ μ η γ) := by rfl
/-- Derivative of `\beta \mapsto c_{3,1}(\beta)`. -/
theorem hasDerivAt_c31Coeff {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β : ℝ) :
    HasDerivAt (c31Coeff δ σ μ η γ)
      (etaBar σ μ * (μ - η) * Real.exp β / reinsuranceGammaPdf δ σ μ γ (Real.exp (-β))) β := by
  have hμ := hη.trans hημ; have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  rw [show c31Coeff δ σ μ η γ = _ from funext (c31Coeff_apply δ σ μ η γ)]
  refine (((hasDerivAt_lowMarginHFunc_beta hδ hσ hμ hγ hα β).const_mul
    (etaBar σ μ * (μ - η))).const_add _).congr_deriv ?_; ring

/-- General CDF/coordinate integral `\bar{f}_{\beta, k_3}(z)` sharing the form of `\eqref{e5.2}`
and `\bar{f}_{-M_\gamma}`. -/
def fBarGeneral (δ σ μ η γ β k3 z : ℝ) : ℝ :=
  ∫ y in Real.exp (-β)..z, (k3 * reinsuranceGammaPdf δ σ μ γ y -
    etaBar σ μ * (μ - η) * reinsuranceGammaPdf δ σ μ γ y * lowMarginHFunc δ σ μ γ β y)
/-- Definitional unfolding lemma for `fBarGeneral`. -/
theorem fBarGeneral_def : fBarGeneral = fun δ σ μ η γ β k3 z ↦
    ∫ y in Real.exp (-β)..z, (k3 * reinsuranceGammaPdf δ σ μ γ y -
      etaBar σ μ * (μ - η) * reinsuranceGammaPdf δ σ μ γ y * lowMarginHFunc δ σ μ γ β y) := by rfl
@[simp, grind =] theorem fBarGeneral_apply (δ σ μ η γ β k3 z : ℝ) :
    fBarGeneral δ σ μ η γ β k3 z = ∫ y in Real.exp (-β)..z, (k3 * reinsuranceGammaPdf δ σ μ γ y -
      etaBar σ μ * (μ - η) * reinsuranceGammaPdf δ σ μ γ y *
        lowMarginHFunc δ σ μ γ β y) := by rfl
/-- Value of `fBarGeneral` at its lower limit `e^{-\beta}`. -/
theorem fBarGeneral_self (δ σ μ η γ β k3 : ℝ) :
    fBarGeneral δ σ μ η γ β k3 (Real.exp (-β)) = 0 := by
  rw [fBarGeneral_apply, intervalIntegral.integral_same]
/-- Derivative of `z \mapsto \bar{f}_{\beta, k_3}(z)` on `(0, \infty)`. -/
theorem hasDerivAt_fBarGeneral {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (β k3 : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fBarGeneral δ σ μ η γ β k3)
      (reinsuranceGammaPdf δ σ μ γ z *
        (k3 - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β z)) z := by
  let fn : ℝ → ℝ := fun y ↦ k3 * reinsuranceGammaPdf δ σ μ γ y -
    etaBar σ μ * (μ - η) * reinsuranceGammaPdf δ σ μ γ y * lowMarginHFunc δ σ μ γ β y
  have hcont : ContinuousOn fn (Set.Ioi 0) := by
    have hg := continuousOn_reinsuranceGammaPdf δ σ μ γ
    have hH : ContinuousOn (lowMarginHFunc δ σ μ γ β) (Set.Ioi 0) := fun t ht ↦
      (hasDerivAt_lowMarginHFunc hδ hσ hμ hγ β ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul hg).sub ((continuousOn_const.mul hg).mul hH)
  have hhint : IntervalIntegrable fn volume (Real.exp (-β)) z :=
    (hcont.mono (uIcc_subset_Ioi_of_pos (Real.exp_pos _) hz)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter fn (𝓝 z) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx ↦ hcont.continuousAt (isOpen_Ioi.mem_nhds hx)) z hz
  have hd := intervalIntegral.integral_hasDerivAt_right hhint hmeas
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hz))
  rw [fBarGeneral_def]; refine hd.congr_deriv ?_; dsimp only [fn]; ring
/-- Equivalence between `fBarGeneral` and the integrated-by-parts CDF representation
`\eqref{e5.2}` on `(0, \infty)`. -/
theorem fBarGeneral_eq_cdf_form {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (β k3 : ℝ) {z : ℝ} (hz : 0 < z) :
    fBarGeneral δ σ μ η γ β k3 z =
      k3 * (reinsuranceGammaCdf δ σ μ γ z - reinsuranceGammaCdf δ σ μ γ (Real.exp (-β))) -
        etaBar σ μ * (μ - η) *
          (reinsuranceGammaCdf δ σ μ γ z * lowMarginHFunc δ σ μ γ β z -
            ∫ y in Real.exp (-β)..z,
              reinsuranceGammaCdf δ σ μ γ y / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) := by
  let R : ℝ → ℝ := fun t ↦
    k3 * (reinsuranceGammaCdf δ σ μ γ t - reinsuranceGammaCdf δ σ μ γ (Real.exp (-β))) -
      etaBar σ μ * (μ - η) *
        (reinsuranceGammaCdf δ σ μ γ t * lowMarginHFunc δ σ μ γ β t -
          ∫ y in Real.exp (-β)..t,
            reinsuranceGammaCdf δ σ μ γ y / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
  let D : ℝ → ℝ := fun t ↦ fBarGeneral δ σ μ η γ β k3 t - R t
  have hcont_quot : ContinuousOn
      (fun y ↦ reinsuranceGammaCdf δ σ μ γ y / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
      (Set.Ioi 0) :=
    ((continuous_reinsuranceGammaCdf δ σ μ γ).continuousOn.mul
      (continuousOn_inv_sq_mul_gammaPdf hδ hσ hμ hγ)).congr fun y _ ↦ by
      simp only [Pi.mul_apply]; ring
  have hD_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt D 0 t := fun t ht ↦ by
    have h1 := hasDerivAt_fBarGeneral (η := η) hδ hσ hμ hγ β k3 ht
    have hG := hasDerivAt_reinsuranceGammaCdf hδ hσ hμ hγ ht
    have hH := hasDerivAt_lowMarginHFunc hδ hσ hμ hγ β ht
    have hQ : HasDerivAt (fun x ↦ ∫ y in Real.exp (-β)..x,
        reinsuranceGammaCdf δ σ μ γ y / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
        (reinsuranceGammaCdf δ σ μ γ t / (t ^ 2 * reinsuranceGammaPdf δ σ μ γ t)) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hcont_quot.mono (uIcc_subset_Ioi_of_pos (Real.exp_pos _) ht)).intervalIntegrable)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
          (fun x hx ↦ hcont_quot.continuousAt (isOpen_Ioi.mem_nhds hx)) t ht)
        (hcont_quot.continuousAt (isOpen_Ioi.mem_nhds ht))
    have hR : HasDerivAt R (reinsuranceGammaPdf δ σ μ γ t *
        (k3 - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β t)) t := by
      have hterm1 := (hG.sub_const (reinsuranceGammaCdf δ σ μ γ (Real.exp (-β)))).const_mul k3
      have hterm2 := ((hG.mul hH).sub hQ).const_mul (etaBar σ μ * (μ - η))
      refine (hterm1.sub hterm2).congr_deriv ?_
      have hcancel :
          reinsuranceGammaCdf δ σ μ γ t * (1 / (t ^ 2 * reinsuranceGammaPdf δ σ μ γ t)) -
            reinsuranceGammaCdf δ σ μ γ t / (t ^ 2 * reinsuranceGammaPdf δ σ μ γ t) = 0 := by
        ring
      linear_combination (-(etaBar σ μ * (μ - η))) * hcancel
    exact (h1.sub hR).congr_deriv (sub_self _)
  have hD_const : D z = D (Real.exp (-β)) := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hD_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [((hD_deriv t ht).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (isOpen_Ioi.uniqueDiffWithinAt ht)]
      simp)
    hz (Real.exp_pos (-β))
  have hD0 : D (Real.exp (-β)) = 0 := by
    dsimp only [D, R]; rw [fBarGeneral_self, lowMarginHFunc_self, intervalIntegral.integral_same]
    ring
  linarith [hD_const, hD0]

/-- Coordinate map `\bar{f}_\beta(z)` specialized to `k_3 = c_{3,1}(\beta)` (`\eqref{e5.2}`). -/
def fBarFunc (δ σ μ η γ β z : ℝ) : ℝ := fBarGeneral δ σ μ η γ β (c31Coeff δ σ μ η γ β) z
/-- Definitional unfolding lemma for `fBarFunc`. -/
theorem fBarFunc_def : fBarFunc = fun δ σ μ η γ β z ↦
    fBarGeneral δ σ μ η γ β (c31Coeff δ σ μ η γ β) z := by rfl
@[simp, grind =] theorem fBarFunc_apply (δ σ μ η γ β z : ℝ) :
    fBarFunc δ σ μ η γ β z = fBarGeneral δ σ μ η γ β (c31Coeff δ σ μ η γ β) z := by rfl

/-- Threshold function `\bar{g}(\beta)` in `\eqref{e5.6}`. -/
def gBarFunc (δ σ μ η γ β : ℝ) : ℝ :=
  (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
      c31Coeff δ σ μ η γ β +
    Real.log ((1 / (δ * etaBar σ μ)) *
      ((Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
        c31Coeff δ σ μ η γ β - 1))
/-- Definitional unfolding lemma for `gBarFunc`. -/
theorem gBarFunc_def : gBarFunc = fun δ σ μ η γ β ↦
    (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
        c31Coeff δ σ μ η γ β +
      Real.log ((1 / (δ * etaBar σ μ)) *
        ((Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
          c31Coeff δ σ μ η γ β - 1)) := by rfl
@[simp, grind =] theorem gBarFunc_apply (δ σ μ η γ β : ℝ) : gBarFunc δ σ μ η γ β =
    (Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
        c31Coeff δ σ μ η γ β +
      Real.log ((1 / (δ * etaBar σ μ)) *
        ((Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) / c21Coeff δ σ μ η) *
          c31Coeff δ σ μ η γ β - 1)) := by rfl

/-- Zero-crossing threshold `\underbar{b} = \inf\{\beta > 0 : \bar{g}(\beta) < 0\}` (line 650). -/
def bUnderbarThreshold (δ σ μ η γ : ℝ) : ℝ := sInf {β : ℝ | 0 < β ∧ gBarFunc δ σ μ η γ β < 0}
/-- Definitional unfolding lemma for `bUnderbarThreshold`. -/
theorem bUnderbarThreshold_def : bUnderbarThreshold =
    fun δ σ μ η γ ↦ sInf {β : ℝ | 0 < β ∧ gBarFunc δ σ μ η γ β < 0} := by rfl

/-- Threshold functions `f_2(\gamma) = \alpha_\gamma`, `f_3(\gamma)`, and `f_4(\gamma)` in
`\eqref{e12.1}`. -/
def f2Func (δ σ μ η γ : ℝ) : ℝ := alphaGamma δ σ μ η γ
/-- Definitional unfolding lemma for `f2Func`. -/
theorem f2Func_def : f2Func = fun δ σ μ η γ ↦ alphaGamma δ σ μ η γ := by rfl
@[simp, grind =] theorem f2Func_apply (δ σ μ η γ : ℝ) :
    f2Func δ σ μ η γ = alphaGamma δ σ μ η γ := by rfl
/-- Rationalized representation of `f_2(\gamma)` (`\eqref{e12.1}`). -/
theorem f2Func_eq {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 ≤ η) :
    f2Func δ σ μ η γ =
      ((γ + δ) / γ) * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))) :=
  alphaGamma_eq hδ hσ hη

/-- Auxiliary function `f_3(\gamma)` in `\eqref{e12.1}`. -/
def f3Func (δ σ μ η γ : ℝ) : ℝ :=
  σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
      (μ * (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1)) +
    etaBar σ μ * (μ - η) * ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
      Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)
/-- Definitional unfolding lemma for `f3Func`. -/
theorem f3Func_def : f3Func = fun δ σ μ η γ ↦
    σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
        (μ * (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1)) +
      etaBar σ μ * (μ - η) * ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
        Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2) := by rfl
@[simp, grind =] theorem f3Func_apply (δ σ μ η γ : ℝ) : f3Func δ σ μ η γ =
    σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
        (μ * (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1)) +
      etaBar σ μ * (μ - η) * ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
        Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2) := by rfl

/-- Auxiliary function `f_4(\gamma) = \bar{\eta}(\mu - \eta) e^{\bar{\eta}\gamma}`
(`\eqref{e12.1}`). -/
def f4Func (σ μ η γ : ℝ) : ℝ := etaBar σ μ * (μ - η) * Real.exp (etaBar σ μ * γ)
/-- Definitional unfolding lemma for `f4Func`. -/
theorem f4Func_def :
    f4Func = fun σ μ η γ ↦ etaBar σ μ * (μ - η) * Real.exp (etaBar σ μ * γ) := by rfl
@[simp, grind =] theorem f4Func_apply (σ μ η γ : ℝ) :
    f4Func σ μ η γ = etaBar σ μ * (μ - η) * Real.exp (etaBar σ μ * γ) := by rfl

/-- Condition `\eqref{e12}` asserting `M_\gamma > 0`, i.e., `f_4(\gamma) < f_3(\gamma)`. -/
def holdsE12 (δ σ μ η γ : ℝ) : Prop := f4Func σ μ η γ < f3Func δ σ μ η γ
/-- Definitional unfolding lemma for `holdsE12`. -/
theorem holdsE12_def : holdsE12 = fun δ σ μ η γ ↦ f4Func σ μ η γ < f3Func δ σ μ η γ := by rfl
@[simp] theorem holdsE12_iff_f4_lt_f3 (δ σ μ η γ : ℝ) :
    holdsE12 δ σ μ η γ ↔ f4Func σ μ η γ < f3Func δ σ μ η γ := by rfl

private lemma gammaPdf_ratio_one {δ σ μ γ y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (hy : 0 < y) :
    reinsuranceGammaPdf δ σ μ γ 1 / reinsuranceGammaPdf δ σ μ γ y =
      Real.exp (etaBar σ μ * γ * (y - 1)) / y ^ (etaBar σ μ * (δ + γ)) := by
  rw [reinsuranceGammaPdf_eq_of_pos zero_lt_one, reinsuranceGammaPdf_eq_of_pos hy]
  set K := (reinsuranceGammaRate σ μ γ) ^ (reinsuranceGammaShape δ σ μ γ) /
      Real.Gamma (reinsuranceGammaShape δ σ μ γ)
  have hs : 0 < reinsuranceGammaShape δ σ μ γ :=
    zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ)
  have hr := reinsuranceGammaRate_pos hσ hμ hγ
  have hK : K ≠ 0 := div_ne_zero (Real.rpow_pos_of_pos hr _).ne' (Real.Gamma_pos_of_pos hs).ne'
  have hpow : y ^ (etaBar σ μ * (δ + γ)) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  rw [Real.one_rpow, mul_one, mul_one]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hK hpow) (Real.exp_ne_zero _)) hpow]
  have hexp' : Real.exp (-(γ * etaBar σ μ * 1)) =
      Real.exp (etaBar σ μ * γ * (y - 1)) * Real.exp (-(γ * etaBar σ μ * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_one] at hexp'
  rw [hexp']; ring

private lemma f6_zero_eq {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) :
    (Real.exp 0 * reinsuranceGammaPdf δ σ μ γ (Real.exp 0) / c21Coeff δ σ μ η) *
        c31Coeff δ σ μ η γ 0 =
      (1 + δ * etaBar σ μ) * (f3Func δ σ μ η γ / f4Func σ μ η γ) := by
  have hμ := hη.trans hημ; have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hgα_ne := (reinsuranceGammaPdf_pos hδ hσ hμ hγ hα).ne'
  have h1δ : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  have hratio_α : reinsuranceGammaPdf δ σ μ γ 1 /
      (alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) =
      Real.exp (-etaBar σ μ * γ) * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
        (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1) := by
    have hr := gammaPdf_ratio_one hδ hσ hμ hγ hα
    have hpow : alphaGamma δ σ μ η γ * (alphaGamma δ σ μ η γ) ^ (etaBar σ μ * (δ + γ)) =
        (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1) := by
      rw [f2Func_apply, Real.rpow_add hα, Real.rpow_one]; ring
    have hexp : Real.exp (etaBar σ μ * γ * (alphaGamma δ σ μ η γ - 1)) =
        Real.exp (-etaBar σ μ * γ) * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) := by
      rw [f2Func_apply, ← Real.exp_add]; congr 1; ring
    calc reinsuranceGammaPdf δ σ μ γ 1 /
          (alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ))
        = (reinsuranceGammaPdf δ σ μ γ 1 / reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) /
            alphaGamma δ σ μ η γ := by ring
      _ = (Real.exp (etaBar σ μ * γ * (alphaGamma δ σ μ η γ - 1)) /
            (alphaGamma δ σ μ η γ) ^ (etaBar σ μ * (δ + γ))) / alphaGamma δ σ μ η γ := by rw [hr]
      _ = Real.exp (-etaBar σ μ * γ) * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
            (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1) := by
          rw [hexp, div_div, mul_comm ((alphaGamma δ σ μ η γ) ^ (etaBar σ μ * (δ + γ))), hpow]
  have hint_eq : reinsuranceGammaPdf δ σ μ γ 1 * lowMarginHFunc δ σ μ γ 0 (alphaGamma δ σ μ η γ) =
      Real.exp (-etaBar σ μ * γ) * ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
        Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2) := by
    rw [lowMarginHFunc_apply, neg_zero, Real.exp_zero, f2Func_apply,
      ← intervalIntegral.integral_const_mul]
    conv_rhs => rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (E := ℝ) fun y hy ↦ ?_
    have hy_pos : 0 < y := (uIcc_subset_Ioi_of_pos zero_lt_one hα) hy
    have hr := gammaPdf_ratio_one hδ hσ hμ hγ hy_pos
    have hpow : y ^ 2 * y ^ (etaBar σ μ * (δ + γ)) = y ^ (etaBar σ μ * (δ + γ) + 2) := by
      rw [Real.rpow_add hy_pos, Real.rpow_two]; ring
    have hexp : Real.exp (etaBar σ μ * γ * (y - 1)) =
        Real.exp (-etaBar σ μ * γ) * Real.exp (etaBar σ μ * γ * y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc reinsuranceGammaPdf δ σ μ γ 1 * (1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
        = (reinsuranceGammaPdf δ σ μ γ 1 / reinsuranceGammaPdf δ σ μ γ y) / y ^ 2 := by ring
      _ = (Real.exp (etaBar σ μ * γ * (y - 1)) / y ^ (etaBar σ μ * (δ + γ))) / y ^ 2 := by
          rw [hr]
      _ = Real.exp (-etaBar σ μ * γ) *
            (Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)) := by
          rw [hexp, div_div, mul_comm (y ^ (etaBar σ μ * (δ + γ))), hpow]; ring
  rw [Real.exp_zero, one_mul, c31Coeff_apply, c21Coeff_apply, f4Func_apply, f3Func_apply]
  have hsplit : (reinsuranceGammaPdf δ σ μ γ 1 / (etaBar σ μ * (μ - η) / (1 + δ * etaBar σ μ))) *
      (σ ^ 2 / (μ * alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ)) +
        etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ 0 (alphaGamma δ σ μ η γ)) =
      (1 + δ * etaBar σ μ) * ((σ ^ 2 / (μ * etaBar σ μ * (μ - η))) *
          (reinsuranceGammaPdf δ σ μ γ 1 /
            (alphaGamma δ σ μ η γ * reinsuranceGammaPdf δ σ μ γ (alphaGamma δ σ μ η γ))) +
        reinsuranceGammaPdf δ σ μ γ 1 * lowMarginHFunc δ σ μ γ 0 (alphaGamma δ σ μ η γ)) := by
    field_simp [hηb.ne', hsub.ne', h1δ, hμ.ne', hα.ne', hgα_ne]
  rw [hsplit, hratio_α, hint_eq]
  have hexp_ne : Real.exp (etaBar σ μ * γ) ≠ 0 := Real.exp_ne_zero _
  have hexp_inv : Real.exp (-etaBar σ μ * γ) = (Real.exp (etaBar σ μ * γ))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp_inv]; field_simp [hηb.ne', hsub.ne', hexp_ne, hμ.ne']

/-- Exact domain equivalence for `\eqref{e12}`: when `f_6(0) > 1` (so the logarithm in
`\bar{g}(0)` is evaluated at a positive argument), `\eqref{e12}` holds if and only if
`\bar{g}(0) > 1 + \delta \bar{\eta}` (line 650). -/
theorem holdsE12_iff_gBar_zero {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hf6_gt1 : 1 < (reinsuranceGammaPdf δ σ μ γ 1 / c21Coeff δ σ μ η) * c31Coeff δ σ μ η γ 0) :
    holdsE12 δ σ μ η γ ↔ 1 + δ * etaBar σ μ < gBarFunc δ σ μ η γ 0 := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ
  have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have hf4 : 0 < f4Func σ μ η γ := by rw [f4Func_apply]; have := sub_pos.mpr hημ; positivity
  set f60 := (Real.exp (-0) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-0)) / c21Coeff δ σ μ η) *
      c31Coeff δ σ μ η γ 0
  have hf60_gt1 : 1 < f60 := by
    dsimp only [f60]; simpa [neg_zero, Real.exp_zero] using hf6_gt1
  have hf60_eq : f60 = (1 + δ * etaBar σ μ) * (f3Func δ σ μ η γ / f4Func σ μ η γ) := by
    dsimp only [f60]; rw [neg_zero]; exact f6_zero_eq hδ hσ hη hημ hμ2η hγ
  have hgBar0 : gBarFunc δ σ μ η γ 0 = f60 + Real.log ((1 / (δ * etaBar σ μ)) * (f60 - 1)) := by
    rw [gBarFunc_apply]
  rw [holdsE12_iff_f4_lt_f3, hgBar0]
  constructor
  · intro hlt
    have hgt1 : 1 < f3Func δ σ μ η γ / f4Func σ μ η γ := (one_lt_div hf4).mpr hlt
    have hf60_gt : 1 + δ * etaBar σ μ < f60 := by
      rw [hf60_eq]; exact lt_mul_of_one_lt_right h1δ hgt1
    have harg_gt : 1 < (1 / (δ * etaBar σ μ)) * (f60 - 1) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ (mul_pos hδ hηb)]; linarith
    linarith [Real.log_pos harg_gt]
  · intro hgt
    have hf60_gt : 1 + δ * etaBar σ μ < f60 := by
      by_contra hle; push Not at hle
      have harg_pos : 0 < (1 / (δ * etaBar σ μ)) * (f60 - 1) :=
        mul_pos (one_div_pos.mpr (mul_pos hδ hηb)) (sub_pos.mpr hf60_gt1)
      have harg_le1 : (1 / (δ * etaBar σ μ)) * (f60 - 1) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (mul_pos hδ hηb)]; linarith
      linarith [Real.log_nonpos harg_pos.le harg_le1]
    rw [hf60_eq, lt_mul_iff_one_lt_right h1δ, one_lt_div hf4] at hf60_gt
    exact hf60_gt

/-- Forward implication from `\eqref{e12}` to `1 + \delta \bar{\eta} < \bar{g}(0)`. -/
theorem one_add_delta_etaBar_lt_gBar_zero_of_holdsE12 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hE12 : holdsE12 δ σ μ η γ) : 1 + δ * etaBar σ μ < gBarFunc δ σ μ η γ 0 := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ
  have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have hf4 : 0 < f4Func σ μ η γ := by rw [f4Func_apply]; have := sub_pos.mpr hημ; positivity
  have hf6_eq : (reinsuranceGammaPdf δ σ μ γ 1 / c21Coeff δ σ μ η) * c31Coeff δ σ μ η γ 0 =
      (1 + δ * etaBar σ μ) * (f3Func δ σ μ η γ / f4Func σ μ η γ) := by
    simpa [Real.exp_zero] using f6_zero_eq hδ hσ hη hημ hμ2η hγ
  have hgt1 : 1 < f3Func δ σ μ η γ / f4Func σ μ η γ :=
    (one_lt_div hf4).mpr ((holdsE12_iff_f4_lt_f3 δ σ μ η γ).mp hE12)
  have hf6_gt1 : 1 < (reinsuranceGammaPdf δ σ μ γ 1 / c21Coeff δ σ μ η) * c31Coeff δ σ μ η γ 0 := by
    rw [hf6_eq]
    exact lt_trans (lt_add_of_pos_right 1 (mul_pos hδ hηb)) (lt_mul_of_one_lt_right h1δ hgt1)
  exact (holdsE12_iff_gBar_zero hδ hσ hη hημ hμ2η hγ hf6_gt1).mp hE12

/-! ### Part 2: Lemma 3.12 (`l4`), Threshold `\gamma_2`, and Remark 3.13 (`rem3_13`) -/

private noncomputable def discSqrt (σ η δ γ : ℝ) : ℝ :=
  Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))
private lemma eta_lt_discSqrt {δ σ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) :
    η < discSqrt σ η δ γ := by
  calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
    _ < discSqrt σ η δ γ :=
      Real.sqrt_lt_sqrt (sq_nonneg η) (by linarith [show 0 < 2 * σ ^ 2 * (δ + γ) by positivity])
private lemma hasDerivAt_discSqrt {δ σ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hγ : 0 < γ) : HasDerivAt (discSqrt σ η δ) (σ ^ 2 / discSqrt σ η δ γ) γ := by
  have hpos : 0 < η ^ 2 + 2 * σ ^ 2 * (δ + γ) := by positivity
  have hd := (((hasDerivAt_id' γ).const_add δ).const_mul (2 * σ ^ 2)).const_add (η ^ 2)
  refine (hd.sqrt hpos.ne').congr_deriv ?_
  dsimp only [discSqrt]; field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma hasDerivAt_f2Func {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) :
    HasDerivAt (f2Func δ σ μ η)
      ((f2Func δ σ μ η γ / (γ * discSqrt σ η δ γ)) *
        (μ * σ ^ 2 * γ / ((discSqrt σ η δ γ + η) * (discSqrt σ η δ γ + η - μ)) -
          δ * discSqrt σ η δ γ / (γ + δ))) γ := by
  have hS := eta_lt_discSqrt hδ hσ hη hγ
  have hS_pos : 0 < discSqrt σ η δ γ := hη.trans hS
  have hden1 : η + discSqrt σ η δ γ ≠ 0 := by linarith
  have hden1' : discSqrt σ η δ γ + η ≠ 0 := by linarith
  have hden2 : discSqrt σ η δ γ + η - μ ≠ 0 := by linarith
  have h_eq : f2Func δ σ μ η = fun t ↦ ((t + δ) / t) * (1 - μ / (η + discSqrt σ η δ t)) :=
    funext fun _ ↦ f2Func_eq hδ hσ hη.le
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + δ) / t) (-δ / γ ^ 2) γ := by
    refine (((hasDerivAt_id' γ).add_const δ).div (hasDerivAt_id' γ) hγ.ne').congr_deriv ?_
    field_simp [hγ.ne']; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - μ / (η + discSqrt σ η δ t))
      (μ * (σ ^ 2 / discSqrt σ η δ γ) / (η + discSqrt σ η δ γ) ^ 2) γ := by
    have hd := (((hasDerivAt_discSqrt hδ hσ hη hγ).const_add η).inv hden1).const_mul μ
    refine ((hasDerivAt_const γ (1 : ℝ)).sub hd).congr_deriv ?_
    simp only [div_eq_mul_inv]; ring
  rw [h_eq]; refine (h1.mul h2).congr_deriv ?_
  rw [← h_eq, f2Func_eq hδ hσ hη.le]
  set S := discSqrt σ η δ γ
  have hS_def : √(η ^ 2 + 2 * σ ^ 2 * (δ + γ)) = S := rfl
  rw [hS_def]
  have hsub : 1 - μ / (η + S) = (S + η - μ) / (η + S) := by field_simp [hden1]; ring
  rw [hsub]
  have h_prod : (-δ / γ ^ 2) * ((S + η - μ) / (η + S)) +
      ((γ + δ) / γ) * (μ * (σ ^ 2 / S) / (η + S) ^ 2) =
      (((γ + δ) / γ) * ((S + η - μ) / (η + S)) / (γ * S)) *
        (μ * σ ^ 2 * γ / ((S + η) * (S + η - μ)) - δ * S / (γ + δ)) := by
    field_simp [hγ.ne', hS_pos.ne', hden1, hden1', hden2, (add_pos hγ hδ).ne']; ring
  exact h_prod

private lemma f2Func_deriv_neg {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hγ1 : γ ≤ gamma1Threshold δ σ μ η) :
    μ * σ ^ 2 * γ / ((discSqrt σ η δ γ + η) * (discSqrt σ η δ γ + η - μ)) <
      δ * discSqrt σ η δ γ / (γ + δ) := by
  set γ₁ := gamma1Threshold δ σ μ η
  have hγ1_pos : 0 < γ₁ := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hS_pos : 0 < discSqrt σ η δ γ := hη.trans (eta_lt_discSqrt hδ hσ hη hγ)
  have hS1_pos : 0 < discSqrt σ η δ γ₁ := hη.trans (eta_lt_discSqrt hδ hσ hη hγ1_pos)
  have hA_mono : μ * σ ^ 2 * γ / ((discSqrt σ η δ γ + η) * (discSqrt σ η δ γ + η - μ)) ≤
      μ * σ ^ 2 * γ₁ / ((discSqrt σ η δ γ₁ + η) * (discSqrt σ η δ γ₁ + η - μ)) := by
    have hSdiv : discSqrt σ η δ γ₁ / γ₁ ≤ discSqrt σ η δ γ / γ := by
      have hsq : (discSqrt σ η δ γ₁ / γ₁) ^ 2 ≤ (discSqrt σ η δ γ / γ) ^ 2 := by
        dsimp only [discSqrt]
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hs : ∀ t : ℝ, t ≠ 0 → (η ^ 2 + 2 * σ ^ 2 * (δ + t)) / t ^ 2 =
            (η ^ 2 + 2 * σ ^ 2 * δ) / t ^ 2 + 2 * σ ^ 2 / t := fun t ht ↦ by
          field_simp [ht]; ring
        rw [hs γ₁ hγ1_pos.ne', hs γ hγ.ne']
        exact add_le_add
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hγ) (by nlinarith))
          (div_le_div_of_nonneg_left (by positivity) hγ hγ1)
      nlinarith [div_nonneg hS_pos.le hγ.le, div_nonneg hS1_pos.le hγ1_pos.le]
    have hSsq : (discSqrt σ η δ γ) ^ 2 = η ^ 2 + 2 * σ ^ 2 * (δ + γ) := Real.sq_sqrt (by positivity)
    have hS1sq : (discSqrt σ η δ γ₁) ^ 2 = η ^ 2 + 2 * σ ^ 2 * (δ + γ₁) :=
      Real.sq_sqrt (by positivity)
    have hid : ∀ t S : ℝ, S ^ 2 = η ^ 2 + 2 * σ ^ 2 * (δ + t) → t ≠ 0 →
        (S + η) * (S + η - μ) / t =
          2 * σ ^ 2 + (2 * σ ^ 2 * δ + η * (2 * η - μ)) / t + (2 * η - μ) * (S / t) :=
      fun t S hSt ht ↦ by field_simp [ht]; linear_combination hSt
    have hdiv : (discSqrt σ η δ γ₁ + η) * (discSqrt σ η δ γ₁ + η - μ) / γ₁ ≤
        (discSqrt σ η δ γ + η) * (discSqrt σ η δ γ + η - μ) / γ := by
      rw [hid γ₁ _ hS1sq hγ1_pos.ne', hid γ _ hSsq hγ.ne']
      have h1 := div_le_div_of_nonneg_left (a := 2 * σ ^ 2 * δ + η * (2 * η - μ))
        (by have := sub_pos.mpr hμ2η; positivity) hγ hγ1
      have h2 := mul_le_mul_of_nonneg_left hSdiv (sub_pos.mpr hμ2η).le
      linarith
    have hrew : ∀ t S : ℝ, t ≠ 0 → (S + η) * (S + η - μ) ≠ 0 →
        μ * σ ^ 2 * t / ((S + η) * (S + η - μ)) = μ * σ ^ 2 / ((S + η) * (S + η - μ) / t) :=
      fun t S ht hden ↦ by field_simp [ht, hden]
    have hSn : η < discSqrt σ η δ γ := eta_lt_discSqrt hδ hσ hη hγ
    have hS1n : η < discSqrt σ η δ γ₁ := eta_lt_discSqrt hδ hσ hη hγ1_pos
    rw [hrew γ _ hγ.ne' (by nlinarith), hrew γ₁ _ hγ1_pos.ne' (by nlinarith)]
    exact div_le_div_of_nonneg_left (by positivity)
      (div_pos (mul_pos (by linarith) (by linarith)) hγ1_pos) hdiv
  have hB_anti : δ * discSqrt σ η δ γ₁ / (γ₁ + δ) ≤ δ * discSqrt σ η δ γ / (γ + δ) := by
    have hsq : (δ * discSqrt σ η δ γ₁ / (γ₁ + δ)) ^ 2 ≤ (δ * discSqrt σ η δ γ / (γ + δ)) ^ 2 := by
      dsimp only [discSqrt]
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      have hs : ∀ t : ℝ, t + δ ≠ 0 → δ ^ 2 * (η ^ 2 + 2 * σ ^ 2 * (δ + t)) / (t + δ) ^ 2 =
          δ ^ 2 * η ^ 2 / (t + δ) ^ 2 + 2 * δ ^ 2 * σ ^ 2 / (t + δ) := fun t hne ↦ by
        field_simp [hne]; ring
      rw [hs γ₁ (add_pos hγ1_pos hδ).ne', hs γ (add_pos hγ hδ).ne']
      exact add_le_add
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (add_pos hγ hδ)) (by nlinarith))
        (div_le_div_of_nonneg_left (by positivity) (add_pos hγ hδ) (by linarith))
    nlinarith [div_nonneg (mul_nonneg hδ.le hS_pos.le) (add_pos hγ hδ).le,
      div_nonneg (mul_nonneg hδ.le hS1_pos.le) (add_pos hγ1_pos hδ).le]
  have h1_lt : μ * σ ^ 2 * γ₁ / ((discSqrt σ η δ γ₁ + η) * (discSqrt σ η δ γ₁ + η - μ)) <
      δ * discSqrt σ η δ γ₁ / (γ₁ + δ) := by
    have hS1_val : discSqrt σ η δ γ₁ = η + 2 * δ * σ ^ 2 / μ :=
      sqrt_disc_gamma1Threshold hδ.le hη.le hμ
    have hS1_alt : discSqrt σ η δ γ₁ = μ * (γ₁ + δ) / δ - η := by
      rw [hS1_val]; dsimp only [γ₁]; rw [gamma1Threshold_apply]; field_simp [hδ.ne', hμ.ne']; ring
    have hd1 : discSqrt σ η δ γ₁ + η = μ * (γ₁ + δ) / δ := by linarith
    have hd2 : discSqrt σ η δ γ₁ + η - μ = μ * γ₁ / δ := by rw [hd1]; field_simp [hδ.ne']; ring
    rw [hd2, hd1, hS1_val, show μ * σ ^ 2 * γ₁ / (μ * (γ₁ + δ) / δ * (μ * γ₁ / δ)) =
        (σ ^ 2 * δ ^ 2 / μ) / (γ₁ + δ) by
      field_simp [hδ.ne', hμ.ne', hγ1_pos.ne', (add_pos hγ1_pos hδ).ne']]
    refine div_lt_div_of_pos_right ?_ (add_pos hγ1_pos hδ)
    have hnum_eq : δ * (η + 2 * δ * σ ^ 2 / μ) =
        σ ^ 2 * δ ^ 2 / μ + (δ * η + δ ^ 2 * σ ^ 2 / μ) := by ring
    rw [hnum_eq]; linarith [show 0 < δ * η + δ ^ 2 * σ ^ 2 / μ by positivity]
  linarith

private lemma strictAntiOn_f2Func {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) :
    StrictAntiOn (f2Func δ σ μ η) (Set.Ioc 0 (gamma1Threshold δ σ μ η)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 _) (fun γ hγ ↦
    (hasDerivAt_f2Func hδ hσ hη hμ2η hγ.1).continuousAt.continuousWithinAt) fun γ hγ ↦ ?_
  rw [interior_Ioc] at hγ; rw [(hasDerivAt_f2Func hδ hσ hη hμ2η hγ.1).deriv]
  have hS := eta_lt_discSqrt hδ hσ hη hγ.1
  have hS_eq : Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)) = discSqrt σ η δ γ := rfl
  have hf2_pos : 0 < f2Func δ σ μ η γ := by
    rw [f2Func_eq hδ hσ hη.le, hS_eq]
    exact mul_pos (div_pos (add_pos hγ.1 hδ) hγ.1)
      (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))
  exact mul_neg_of_pos_of_neg (div_pos hf2_pos (mul_pos hγ.1 (hη.trans hS)))
    (sub_neg.mpr (f2Func_deriv_neg hδ hσ hη hμ hμ2η hγ.1 hγ.2.le))

private lemma one_lt_f2Func {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioo 0 (gamma1Threshold δ σ μ η)) :
    1 < f2Func δ σ μ η γ := by
  have h1 := strictAntiOn_f2Func hδ hσ hη hμ hμ2η ⟨hγ.1, hγ.2.le⟩
    ⟨gamma1Threshold_pos hδ hσ hμ hμ2η, le_rfl⟩ hγ.2
  rwa [f2Func_apply, alphaGamma_gamma1Threshold hδ hσ hη hμ hμ2η] at h1

private lemma tendsto_mul_f2Func_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    Tendsto (fun γ ↦ γ * f2Func δ σ μ η γ) (𝓝[>] 0)
      (𝓝 (δ * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ))))) := by
  let L : ℝ → ℝ := fun γ ↦ (γ + δ) * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))))
  have hS0 : 0 < Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) := Real.sqrt_pos.mpr (by positivity)
  have hL_cont : ContinuousAt L 0 := (continuousAt_id.add continuousAt_const).mul
    (continuousAt_const.sub (continuousAt_const.div (continuousAt_const.add
      (ContinuousAt.sqrt (continuousAt_const.add (continuousAt_const.mul
        (continuousAt_const.add continuousAt_id))))) (by simp; linarith)))
  have hL0 : L 0 = δ * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ))) := by
    dsimp only [L]; simp
  have hev : (fun γ ↦ γ * f2Func δ σ μ η γ) =ᶠ[𝓝[>] 0] L := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [f2Func_eq hδ hσ hη.le]; dsimp only [L]; field_simp [(Set.mem_Ioi.mp hγ).ne']
  rw [← hL0]; exact (hL_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

private lemma tendsto_f2Func_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ2η : μ < 2 * η) : Tendsto (f2Func δ σ μ η) (𝓝[>] 0) atTop := by
  have hη_lt : η < Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) := by
    calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
      _ < Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) :=
        Real.sqrt_lt_sqrt (sq_nonneg η) (by linarith [show 0 < 2 * σ ^ 2 * δ by positivity])
  have hL_pos : 0 < δ * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ))) :=
    mul_pos hδ (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))
  refine ((tendsto_mul_f2Func_zero hδ hσ hη).pos_mul_atTop hL_pos tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  field_simp [(Set.mem_Ioi.mp hγ).ne']

private lemma tendsto_f2Func_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) :
    Tendsto (f2Func δ σ μ η) (𝓝[<] (gamma1Threshold δ σ μ η)) (𝓝 1) := by
  have hc := (hasDerivAt_f2Func hδ hσ hη hμ2η (gamma1Threshold_pos hδ hσ hμ hμ2η)).continuousAt
  rw [← alphaGamma_gamma1Threshold hδ hσ hη hμ hμ2η]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private noncomputable def phiFunc (δ σ μ η γ : ℝ) : ℝ :=
  Real.exp (-etaBar σ μ * γ) * f3Func δ σ μ η γ

private noncomputable def phiKernel (σ μ δ γ y : ℝ) : ℝ :=
  Real.exp (etaBar σ μ * γ * (y - 1) - (etaBar σ μ * (δ + γ) + 2) * Real.log y)

private lemma phiKernel_eq {σ μ δ γ y : ℝ} (hy : 0 < y) :
    phiKernel σ μ δ γ y =
      Real.exp (etaBar σ μ * γ * (y - 1)) / y ^ (etaBar σ μ * (δ + γ) + 2) := by
  dsimp only [phiKernel]
  rw [Real.exp_sub, Real.rpow_def_of_pos hy, mul_comm (etaBar σ μ * (δ + γ) + 2)]

private lemma phiFunc_eq {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hμ : 0 < μ)
    (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioo 0 (gamma1Threshold δ σ μ η)) :
    phiFunc δ σ μ η γ =
      (σ ^ 2 / μ) * Real.exp (etaBar σ μ * γ * (f2Func δ σ μ η γ - 1) -
          (etaBar σ μ * (δ + γ) + 1) * Real.log (f2Func δ σ μ η γ)) +
        etaBar σ μ * (μ - η) * ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ), phiKernel σ μ δ γ y := by
  have hf2_pos : 0 < f2Func δ σ μ η γ := zero_lt_one.trans (one_lt_f2Func hδ hσ hη hμ hμ2η hγ)
  have hexp_mul : ∀ t : ℝ, Real.exp (-etaBar σ μ * γ) * Real.exp (etaBar σ μ * γ * t) =
      Real.exp (etaBar σ μ * γ * (t - 1)) := fun t ↦ by rw [← Real.exp_add]; congr 1; ring
  dsimp only [phiFunc]; rw [f3Func_apply, mul_add]; congr 1
  · rw [Real.rpow_def_of_pos hf2_pos, Real.exp_sub,
      mul_comm (Real.log (f2Func δ σ μ η γ)) (etaBar σ μ * (δ + γ) + 1)]
    have hexp_f2 := hexp_mul (f2Func δ σ μ η γ)
    calc Real.exp (-etaBar σ μ * γ) *
          (σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
            (μ * Real.exp ((etaBar σ μ * (δ + γ) + 1) * Real.log (f2Func δ σ μ η γ))))
        = (σ ^ 2 / μ) *
            ((Real.exp (-etaBar σ μ * γ) * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ)) /
              Real.exp ((etaBar σ μ * (δ + γ) + 1) * Real.log (f2Func δ σ μ η γ))) := by ring
      _ = (σ ^ 2 / μ) * (Real.exp (etaBar σ μ * γ * (f2Func δ σ μ η γ - 1)) /
            Real.exp ((etaBar σ μ * (δ + γ) + 1) * Real.log (f2Func δ σ μ η γ))) := by
          rw [hexp_f2]
  · rw [← mul_assoc (Real.exp (-etaBar σ μ * γ)), mul_comm (Real.exp (-etaBar σ μ * γ)),
      mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [phiKernel_eq ((uIcc_subset_Ioi_of_pos zero_lt_one hf2_pos) hy), ← hexp_mul]; ring

private lemma hasDerivAt_phiKernel {σ μ δ γ y : ℝ} :
    HasDerivAt (fun t : ℝ ↦ phiKernel σ μ δ t y)
      (phiKernel σ μ δ γ y * (etaBar σ μ * (y - 1 - Real.log y))) γ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ etaBar σ μ * t * (y - 1)) (etaBar σ μ * (y - 1)) γ := by
    simpa [mul_assoc] using ((hasDerivAt_id' γ).const_mul (etaBar σ μ)).mul_const (y - 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ (etaBar σ μ * (δ + t) + 2) * Real.log y)
      (etaBar σ μ * Real.log y) γ :=
    (((((hasDerivAt_id' γ).const_add δ).const_mul (etaBar σ μ)).add_const 2).congr_deriv
      (by ring)).mul_const (Real.log y)
  exact ((h1.sub h2).congr_deriv (by ring)).exp

private lemma hasDerivAt_phiKernel_integral {δ σ μ η γ₀ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hμ : 0 < μ) (hμ2η : μ < 2 * η)
    (hγ₀ : γ₀ ∈ Set.Ioo 0 (gamma1Threshold δ σ μ η)) :
    HasDerivAt (fun γ ↦ ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ), phiKernel σ μ δ γ y)
      ((∫ y in (1 : ℝ)..(f2Func δ σ μ η γ₀),
        phiKernel σ μ δ γ₀ y * (etaBar σ μ * (y - 1 - Real.log y))) +
        phiKernel σ μ δ γ₀ (f2Func δ σ μ η γ₀) * deriv (f2Func δ σ μ η) γ₀) γ₀ := by
  set a := γ₀ / 2; set b := (γ₀ + gamma1Threshold δ σ μ η) / 2
  set M := f2Func δ σ μ η a
  have ha_pos : 0 < a := half_pos hγ₀.1
  have hab : a < b := by dsimp only [a, b]; linarith [hγ₀.1, hγ₀.2]
  have hb1 : b < gamma1Threshold δ σ μ η := by dsimp only [b]; linarith [hγ₀.2]
  have hγ₀_mem : γ₀ ∈ Set.Ioo a b :=
    ⟨by dsimp only [a]; linarith [hγ₀.1], by dsimp only [b]; linarith [hγ₀.2]⟩
  have hM_ge : ∀ γ ∈ Set.Icc a b, 1 ≤ f2Func δ σ μ η γ ∧ f2Func δ σ μ η γ ≤ M := fun γ hγ ↦
    ⟨(one_lt_f2Func hδ hσ hη hμ hμ2η ⟨ha_pos.trans_le hγ.1, hγ.2.trans_lt hb1⟩).le,
      (strictAntiOn_f2Func hδ hσ hη hμ hμ2η).antitoneOn
        ⟨ha_pos, (hab.trans hb1).le⟩ ⟨ha_pos.trans_le hγ.1, (hγ.2.trans_lt hb1).le⟩ hγ.1⟩
  have hM_gt1 : 1 ≤ M := (hM_ge γ₀ ⟨hγ₀_mem.1.le, hγ₀_mem.2.le⟩).1.trans
    (hM_ge γ₀ ⟨hγ₀_mem.1.le, hγ₀_mem.2.le⟩).2
  let D1 : ℝ → ℝ → ℝ := fun γ y ↦ phiKernel σ μ δ γ y * (etaBar σ μ * (y - 1 - Real.log y))
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ phiKernel σ μ δ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (1 : ℝ) M) :=
    ContinuousOn.rexp (ContinuousOn.sub (by fun_prop)
      ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ etaBar σ μ * (δ + p.1) + 2) _).mul
        (ContinuousOn.log continuousOn_snd fun _ hp ↦ (zero_lt_one.trans_le hp.2.1).ne')))
  have hD1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ D1 p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (1 : ℝ) M) :=
    hK_cont.mul ((ContinuousOn.sub (by fun_prop)
      (ContinuousOn.log (continuousOn_snd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) _)
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc a b ×ˢ Set.Icc (1 : ℝ) M) ↦
          (zero_lt_one.trans_le hp.2.1).ne')).const_mul _)
  obtain ⟨p₁, _, hD1_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(γ₀, 1), ⟨hγ₀_mem.1.le, hγ₀_mem.2.le⟩, ⟨le_rfl, hM_gt1⟩⟩ hD1_cont.norm
  set C1 := ‖D1 p₁.1 p₁.2‖
  have hint_phi : ∀ γ ∈ Set.Icc a b, ∀ u v : ℝ, u ∈ Set.Icc 1 M → v ∈ Set.Icc 1 M →
      IntervalIntegrable (fun y ↦ phiKernel σ μ δ γ y) volume u v := fun γ hγ u v hu hv ↦
    (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨hγ, Set.uIcc_subset_Icc hu hv hy⟩).intervalIntegrable
  have hδ_pos : 0 < min (γ₀ - a) (b - γ₀) :=
    lt_min (sub_pos.mpr hγ₀_mem.1) (sub_pos.mpr hγ₀_mem.2)
  let J : ℝ → ℝ := fun γ ↦ ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ₀), phiKernel σ μ δ γ y
  have hf2₀ := hM_ge γ₀ ⟨hγ₀_mem.1.le, hγ₀_mem.2.le⟩
  have hJ_deriv : HasDerivAt J (∫ y in (1 : ℝ)..(f2Func δ σ μ η γ₀), D1 γ₀ y) γ₀ := by
    have hF_meas : ∀ᶠ γ in 𝓝 γ₀, AEStronglyMeasurable (fun y ↦ phiKernel σ μ δ γ y)
        (volume.restrict (Set.uIoc 1 (f2Func δ σ μ η γ₀))) := by
      filter_upwards [Ioo_mem_nhds hγ₀_mem.1 hγ₀_mem.2] with γ hγ
      exact ((hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦
        ⟨⟨hγ.1.le, hγ.2.le⟩, Set.uIcc_subset_Icc ⟨le_rfl, hM_gt1⟩ hf2₀ hy⟩).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    have hF'_meas : AEStronglyMeasurable (fun y ↦ D1 γ₀ y)
        (volume.restrict (Set.uIoc 1 (f2Func δ σ μ η γ₀))) :=
      ((hD1_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦
        ⟨⟨hγ₀_mem.1.le, hγ₀_mem.2.le⟩, Set.uIcc_subset_Icc ⟨le_rfl, hM_gt1⟩ hf2₀ hy⟩).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ C1) (s := Set.Icc a b) (Icc_mem_nhds hγ₀_mem.1 hγ₀_mem.2) hF_meas
      (hint_phi γ₀ ⟨hγ₀_mem.1.le, hγ₀_mem.2.le⟩ 1 (f2Func δ σ μ η γ₀) ⟨le_rfl, hM_gt1⟩ hf2₀)
      hF'_meas (.of_forall fun y hy γ hγ ↦ ?_) (intervalIntegrable_const (c := C1))
      (.of_forall fun y _ γ _ ↦ hasDerivAt_phiKernel)).2
    exact isMaxOn_iff.mp hD1_max (γ, y) (Set.mk_mem_prod hγ
      (Set.uIcc_subset_Icc ⟨le_rfl, hM_gt1⟩ hf2₀ (Set.uIoc_subset_uIcc hy)))
  let T : ℝ → ℝ := fun γ ↦ ∫ y in (f2Func δ σ μ η γ₀)..(f2Func δ σ μ η γ), phiKernel σ μ δ γ₀ y
  have hf2_deriv := hasDerivAt_f2Func hδ hσ hη hμ2η hγ₀.1
  have hf2_deriv' : HasDerivAt (f2Func δ σ μ η) (deriv (f2Func δ σ μ η) γ₀) γ₀ := by
    rw [hf2_deriv.deriv]; exact hf2_deriv
  have hT_deriv : HasDerivAt T
      (phiKernel σ μ δ γ₀ (f2Func δ σ μ η γ₀) * deriv (f2Func δ σ μ η) γ₀) γ₀ := by
    let Q : ℝ → ℝ := fun u ↦ ∫ y in (f2Func δ σ μ η γ₀)..u, phiKernel σ μ δ γ₀ y
    have hK_Ioi : ContinuousOn (fun y ↦ phiKernel σ μ δ γ₀ y) (Set.Ioi 0) :=
      ContinuousOn.rexp (ContinuousOn.sub (by fun_prop)
        ((ContinuousOn.log continuousOn_id fun _ hy ↦ (Set.mem_Ioi.mp hy).ne').const_mul _))
    have hf2₀_pos : 0 < f2Func δ σ μ η γ₀ := zero_lt_one.trans (one_lt_f2Func hδ hσ hη hμ hμ2η hγ₀)
    have hQ := intervalIntegral.integral_hasDerivAt_right
      ((hK_Ioi.mono (uIcc_subset_Ioi_of_pos hf2₀_pos hf2₀_pos)).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun x hx ↦ hK_Ioi.continuousAt (isOpen_Ioi.mem_nhds hx)) _ hf2₀_pos)
      (hK_Ioi.continuousAt (isOpen_Ioi.mem_nhds hf2₀_pos))
    exact (hQ.comp γ₀ hf2_deriv').congr_deriv (by ring)
  let R : ℝ → ℝ := fun γ ↦ ∫ y in (f2Func δ σ μ η γ₀)..(f2Func δ σ μ η γ),
      (phiKernel σ μ δ γ y - phiKernel σ μ δ γ₀ y)
  have hR_deriv : HasDerivAt R 0 γ₀ := by
    rw [hasDerivAt_iff_isLittleO]; refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    obtain ⟨L, hL_pos, hL_lip⟩ : ∃ L : ℝ, 0 < L ∧ ∀ᶠ γ in 𝓝 γ₀,
        |f2Func δ σ μ η γ - f2Func δ σ μ η γ₀| ≤ L * |γ - γ₀| := by
      refine ⟨|deriv (f2Func δ σ μ η) γ₀| + 1, by positivity, ?_⟩
      filter_upwards [(hasDerivAt_iff_isLittleO.mp hf2_deriv').bound one_pos] with γ hγ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, one_mul] at hγ
      have htri := abs_add_le
        (f2Func δ σ μ η γ - f2Func δ σ μ η γ₀ - (γ - γ₀) * deriv (f2Func δ σ μ η) γ₀)
        ((γ - γ₀) * deriv (f2Func δ σ μ η) γ₀)
      rw [sub_add_cancel, abs_mul] at htri; nlinarith
    have hr_pos : 0 < ε / ((C1 + 1) * L) :=
      div_pos hε (mul_pos (by linarith [norm_nonneg (D1 p₁.1 p₁.2)]) hL_pos)
    filter_upwards [Metric.ball_mem_nhds γ₀ (lt_min hδ_pos hr_pos), hL_lip] with γ hγ_b hγ_lip
    rw [Metric.mem_ball, Real.dist_eq] at hγ_b
    have h1 : |γ - γ₀| ≤ min (γ₀ - a) (b - γ₀) := hγ_b.le.trans (min_le_left _ _)
    have hγ_mem : γ ∈ Set.Icc a b :=
      ⟨by linarith [neg_abs_le (γ - γ₀), min_le_left (γ₀ - a) (b - γ₀)],
        by linarith [le_abs_self (γ - γ₀), min_le_right (γ₀ - a) (b - γ₀)]⟩
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C1 * |γ - γ₀|)
      fun y hy ↦ Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t ↦ phiKernel σ μ δ t y) (f' := fun t ↦ D1 t y)
        (fun _ _ ↦ hasDerivAt_phiKernel.hasDerivWithinAt)
        (fun ξ hξ ↦ isMaxOn_iff.mp hD1_max (ξ, y) (Set.mk_mem_prod hξ
          (Set.uIcc_subset_Icc hf2₀ (hM_ge γ hγ_mem) (Set.uIoc_subset_uIcc hy))))
        (convex_Icc a b) ⟨hγ₀_mem.1.le, hγ₀_mem.2.le⟩ hγ_mem
    have hR0 : R γ₀ = 0 := by dsimp only [R]; rw [intervalIntegral.integral_same]
    rw [hR0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at hnorm
    calc |R γ| ≤ C1 * |γ - γ₀| * |f2Func δ σ μ η γ - f2Func δ σ μ η γ₀| := hnorm
      _ ≤ (C1 + 1) * |γ - γ₀| * (L * |γ - γ₀|) :=
          mul_le_mul (by linarith [abs_nonneg (γ - γ₀)]) hγ_lip (abs_nonneg _) (by positivity)
      _ = (C1 + 1) * L * |γ - γ₀| * |γ - γ₀| := by ring
      _ ≤ (C1 + 1) * L * (ε / ((C1 + 1) * L)) * |γ - γ₀| := by
          gcongr; exact hγ_b.le.trans (min_le_right _ _)
      _ = ε * |γ - γ₀| := by
        have hne : (C1 + 1) * L ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hne]
  have hsum_eq : (fun γ ↦ ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ), phiKernel σ μ δ γ y) =ᶠ[𝓝 γ₀]
      fun γ ↦ J γ + T γ + R γ := by
    filter_upwards [Ioo_mem_nhds hγ₀_mem.1 hγ₀_mem.2] with γ hγ
    have hγ_mem : γ ∈ Set.Icc a b := ⟨hγ.1.le, hγ.2.le⟩
    dsimp only [J, T, R]
    rw [intervalIntegral.integral_sub (hint_phi γ hγ_mem _ _ hf2₀ (hM_ge γ hγ_mem))
      (hint_phi γ₀ ⟨hγ₀_mem.1.le, hγ₀_mem.2.le⟩ _ _ hf2₀ (hM_ge γ hγ_mem)), add_assoc,
      add_sub_cancel, intervalIntegral.integral_add_adjacent_intervals
        (hint_phi γ hγ_mem 1 _ ⟨le_rfl, hM_gt1⟩ hf2₀)
        (hint_phi γ hγ_mem _ _ hf2₀ (hM_ge γ hγ_mem))]
  exact (((hJ_deriv.add hT_deriv).add hR_deriv).congr_deriv (by ring)).congr_of_eventuallyEq hsum_eq

private lemma phiFunc_deriv_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioo 0 (gamma1Threshold δ σ μ η)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (phiFunc δ σ μ η) d γ := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hf2 : 1 < f2Func δ σ μ η γ := one_lt_f2Func hδ hσ hη hμ hμ2η hγ
  have hf2_pos : 0 < f2Func δ σ μ η γ := zero_lt_one.trans hf2
  have hf2_deriv := hasDerivAt_f2Func hδ hσ hη hμ2η hγ.1
  have hf2_deriv' : HasDerivAt (f2Func δ σ μ η) (deriv (f2Func δ σ μ η) γ) γ := by
    rw [hf2_deriv.deriv]; exact hf2_deriv
  have hf2_d_neg : deriv (f2Func δ σ μ η) γ < 0 := by
    rw [hf2_deriv.deriv]
    exact mul_neg_of_pos_of_neg
      (div_pos hf2_pos (mul_pos hγ.1 (hη.trans (eta_lt_discSqrt hδ hσ hη hγ.1))))
      (sub_neg.mpr (f2Func_deriv_neg hδ hσ hη hμ hμ2η hγ.1 hγ.2.le))
  set E := Real.exp (etaBar σ μ * γ * (f2Func δ σ μ η γ - 1) -
      (etaBar σ μ * (δ + γ) + 1) * Real.log (f2Func δ σ μ η γ))
  have hK_eq : phiKernel σ μ δ γ (f2Func δ σ μ η γ) = E / f2Func δ σ μ η γ := by
    dsimp only [phiKernel, E]
    rw [show etaBar σ μ * γ * (f2Func δ σ μ η γ - 1) -
        (etaBar σ μ * (δ + γ) + 2) * Real.log (f2Func δ σ μ η γ) =
        (etaBar σ μ * γ * (f2Func δ σ μ η γ - 1) -
          (etaBar σ μ * (δ + γ) + 1) * Real.log (f2Func δ σ μ η γ)) -
          Real.log (f2Func δ σ μ η γ) by ring, Real.exp_sub, Real.exp_log hf2_pos]
  have hE_deriv : HasDerivAt
      (fun t ↦ Real.exp (etaBar σ μ * t * (f2Func δ σ μ η t - 1) -
        (etaBar σ μ * (δ + t) + 1) * Real.log (f2Func δ σ μ η t)))
      (E * (etaBar σ μ * (f2Func δ σ μ η γ - 1 - Real.log (f2Func δ σ μ η γ)) +
        (etaBar σ μ * γ * f2Func δ σ μ η γ - etaBar σ μ * (δ + γ) - 1) *
          (deriv (f2Func δ σ μ η) γ / f2Func δ σ μ η γ))) γ := by
    have ha := ((hasDerivAt_id' γ).const_mul (etaBar σ μ)).mul (hf2_deriv'.sub_const 1)
    have hb1 : HasDerivAt (fun t : ℝ ↦ etaBar σ μ * (δ + t) + 1) (etaBar σ μ) γ :=
      ((((hasDerivAt_id' γ).const_add δ).const_mul (etaBar σ μ)).add_const 1).congr_deriv (by ring)
    refine (ha.sub (hb1.mul (hf2_deriv'.log hf2_pos.ne'))).exp.congr_deriv ?_
    change E * _ = _; field_simp [hf2_pos.ne']; ring
  have hphi_eq : phiFunc δ σ μ η =ᶠ[𝓝 γ] fun t ↦
      (σ ^ 2 / μ) * Real.exp (etaBar σ μ * t * (f2Func δ σ μ η t - 1) -
        (etaBar σ μ * (δ + t) + 1) * Real.log (f2Func δ σ μ η t)) +
      etaBar σ μ * (μ - η) * ∫ y in (1 : ℝ)..(f2Func δ σ μ η t), phiKernel σ μ δ t y := by
    filter_upwards [Ioo_mem_nhds hγ.1 hγ.2] with t ht; exact phiFunc_eq hδ hσ hη hμ hμ2η ht
  have htotal := (hE_deriv.const_mul (σ ^ 2 / μ)).add
    ((hasDerivAt_phiKernel_integral hδ hσ hη hμ hμ2η hγ).const_mul (etaBar σ μ * (μ - η)))
  set I := ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ), phiKernel σ μ δ γ y * (y - 1 - Real.log y)
  set C := (σ ^ 2 / μ) * (etaBar σ μ * γ * f2Func δ σ μ η γ - etaBar σ μ * (δ + γ) - 1) +
      etaBar σ μ * (μ - η)
  set t1 := etaBar σ μ ^ 2 * (μ - η) * I
  set t2 := E * ((σ ^ 2 / μ) * etaBar σ μ * (f2Func δ σ μ η γ - 1 - Real.log (f2Func δ σ μ η γ)) +
      C * (deriv (f2Func δ σ μ η) γ / f2Func δ σ μ η γ))
  have hC_neg : C < 0 := by
    have hlam_neg := lambdaGamma_neg hδ.le hσ hη hγ.1
    have h1 : etaBar σ μ * (γ * f2Func δ σ μ η γ - (δ + γ)) =
        2 * (γ + δ) / (μ * lambdaGamma δ σ η γ) := by
      rw [f2Func_apply, alphaGamma_apply, etaBar_def]
      field_simp [hγ.1.ne', hσ.ne', hμ.ne', hlam_neg.ne]; ring
    have h1_neg : etaBar σ μ * (γ * f2Func δ σ μ η γ - (δ + γ)) < 0 := by
      rw [h1]
      exact div_neg_of_pos_of_neg (by linarith [hγ.1, hδ]) (mul_neg_of_pos_of_neg hμ hlam_neg)
    have h2 : -(σ ^ 2 / μ) + etaBar σ μ * (μ - η) = -(etaBar σ μ / 2) * (2 * η - μ) := by
      rw [etaBar_def]; field_simp [hμ.ne']; ring
    have h2_neg : -(σ ^ 2 / μ) + etaBar σ μ * (μ - η) < 0 := by
      rw [h2]; have := sub_pos.mpr hμ2η; nlinarith
    dsimp only [C]
    rw [show (σ ^ 2 / μ) * (etaBar σ μ * γ * f2Func δ σ μ η γ - etaBar σ μ * (δ + γ) - 1) +
        etaBar σ μ * (μ - η) = (σ ^ 2 / μ) * (etaBar σ μ * (γ * f2Func δ σ μ η γ - (δ + γ))) +
          (-(σ ^ 2 / μ) + etaBar σ μ * (μ - η)) by ring]
    linarith [mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos hσ) hμ) h1_neg]
  have hlog_pos : ∀ {y : ℝ}, 1 < y → 0 < y - 1 - Real.log y := fun hy ↦ by
    linarith [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hy) hy.ne']
  have hterm1_nn : 0 ≤ t1 := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hf2.le fun y hy ↦ ?_)
    rcases eq_or_lt_of_le hy.1 with rfl | hy1; · simp
    · exact mul_nonneg (Real.exp_pos _).le (hlog_pos hy1).le
  have hterm2_pos : 0 < t2 :=
    mul_pos (Real.exp_pos _) (add_pos (mul_pos (by positivity) (hlog_pos hf2))
      (mul_pos_of_neg_of_neg hC_neg (div_neg_of_neg_of_pos hf2_d_neg hf2_pos)))
  refine ⟨t1 + t2, add_pos_of_nonneg_of_pos hterm1_nn hterm2_pos,
    (htotal.congr_deriv ?_).congr_of_eventuallyEq hphi_eq⟩
  have hint_mul : etaBar σ μ * (μ - η) * ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
        phiKernel σ μ δ γ y * (etaBar σ μ * (y - 1 - Real.log y)) = t1 := by
    dsimp only [t1, I]; rw [← intervalIntegral.integral_const_mul]
    conv_rhs => rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hK_eq, mul_add (etaBar σ μ * (μ - η)), hint_mul]; dsimp only [t2, C]; ring

private lemma strictMonoOn_phiFunc {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    StrictMonoOn (phiFunc δ σ μ η) (Set.Ioo 0 (gamma1Threshold δ σ μ η)) := by
  have hcont : ContinuousOn (phiFunc δ σ μ η) (Set.Ioo 0 (gamma1Threshold δ σ μ η)) := fun γ hγ ↦
    let ⟨_, _, hd⟩ := phiFunc_deriv_pos hδ hσ hη hημ hμ2η hγ; hd.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 _) hcont fun γ hγ ↦ ?_
  rw [interior_Ioo] at hγ
  obtain ⟨d, hd_pos, hd⟩ := phiFunc_deriv_pos hδ hσ hη hημ hμ2η hγ; rwa [hd.deriv]

private lemma strictMonoOn_f3Func {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    StrictMonoOn (f3Func δ σ μ η) (Set.Ioo 0 (gamma1Threshold δ σ μ η)) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hphi_mono := strictMonoOn_phiFunc hδ hσ hη hημ hμ2η
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hf3_eq : ∀ γ : ℝ, f3Func δ σ μ η γ = Real.exp (etaBar σ μ * γ) * phiFunc δ σ μ η γ :=
    fun γ ↦ by dsimp only [phiFunc]; rw [← mul_assoc, ← Real.exp_add]; simp
  have hphi_pos : ∀ γ ∈ Set.Ioo 0 (gamma1Threshold δ σ μ η), 0 < phiFunc δ σ μ η γ := fun γ hγ ↦ by
    have hf2 := one_lt_f2Func hδ hσ hη hμ hμ2η hγ
    rw [phiFunc_eq hδ hσ hη hμ hμ2η hγ]
    have hint_nn := intervalIntegral.integral_nonneg (μ := volume)
      (f := fun y ↦ phiKernel σ μ δ γ y) hf2.le fun y _ ↦ (Real.exp_pos _).le
    have ht1 : 0 < (σ ^ 2 / μ) * Real.exp (etaBar σ μ * γ * (f2Func δ σ μ η γ - 1) -
        (etaBar σ μ * (δ + γ) + 1) * Real.log (f2Func δ σ μ η γ)) :=
      mul_pos (div_pos (sq_pos_of_pos hσ) hμ) (Real.exp_pos _)
    linarith [mul_nonneg (mul_pos hηb hsub).le hint_nn]
  rw [hf3_eq γ₁, hf3_eq γ₂]
  exact mul_lt_mul'' (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hηb))
    (hphi_mono hγ₁ hγ₂ hlt) (Real.exp_pos _).le (hphi_pos γ₁ hγ₁).le

private lemma tendsto_f3Func_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (f3Func δ σ μ η) (𝓝[<] (gamma1Threshold δ σ μ η))
      (𝓝 (σ ^ 2 * Real.exp (etaBar σ μ * gamma1Threshold δ σ μ η) / μ)) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; set γ₁ := gamma1Threshold δ σ μ η
  have hγ1 := gamma1Threshold_pos hδ hσ hμ hμ2η; have hf2 := tendsto_f2Func_gamma1 hδ hσ hη hμ hμ2η
  have hnum : Tendsto (fun γ : ℝ ↦ σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ))
      (𝓝[<] γ₁) (𝓝 (σ ^ 2 * Real.exp (etaBar σ μ * γ₁))) := by
    have harg := ((tendsto_const_nhds (x := etaBar σ μ)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds)).mul hf2
    rw [mul_one] at harg
    exact (tendsto_const_nhds (x := σ ^ 2)).mul (Real.continuous_exp.continuousAt.tendsto.comp harg)
  have hpow : Tendsto (fun γ : ℝ ↦ (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1))
      (𝓝[<] γ₁) (𝓝 1) := by
    have hexp : Tendsto (fun γ : ℝ ↦ etaBar σ μ * (δ + γ) + 1) (𝓝[<] γ₁)
        (𝓝 (etaBar σ μ * (δ + γ₁) + 1)) :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)).add
        tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    have hr := hf2.rpow hexp (Or.inl one_ne_zero); rwa [Real.one_rpow] at hr
  have hterm1 : Tendsto (fun γ : ℝ ↦ σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
      (μ * (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1))) (𝓝[<] γ₁)
      (𝓝 (σ ^ 2 * Real.exp (etaBar σ μ * γ₁) / μ)) := by
    have hden := (tendsto_const_nhds (x := μ)).mul hpow; rw [mul_one] at hden
    exact hnum.div hden hμ.ne'
  have hint0 : Tendsto (fun γ : ℝ ↦ ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
      Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)) (𝓝[<] γ₁) (𝓝 0) := by
    set C := Real.exp (etaBar σ μ * γ₁ * 2)
    have hbd : ∀ᶠ γ in 𝓝[<] γ₁, ‖∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
        Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)‖ ≤
        C * (f2Func δ σ μ η γ - 1) := by
      filter_upwards [hf2 (Iio_mem_nhds one_lt_two), Ioo_mem_nhdsLT hγ1] with γ h2 hγm
      have hf2_gt1 := one_lt_f2Func hδ hσ hη hμ hμ2η hγm
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun y hy ↦ by
        rw [Set.uIoc_of_le hf2_gt1.le] at hy
        have hy_gt1 : 1 ≤ y := hy.1.le; have hy_pos : 0 < y := zero_lt_one.trans_le hy_gt1
        have h1 : γ * y ≤ γ₁ * 2 := mul_le_mul hγm.2.le (hy.2.trans h2.le) hy_pos.le hγ1.le
        have hnum_le : Real.exp (etaBar σ μ * γ * y) ≤ C := Real.exp_le_exp.mpr
          (by rw [mul_assoc, mul_assoc (etaBar σ μ)]; exact mul_le_mul_of_nonneg_left h1 hηb.le)
        have hden_ge : 1 ≤ y ^ (etaBar σ μ * (δ + γ) + 2) :=
          Real.one_le_rpow hy_gt1 (by linarith [mul_pos hηb (add_pos hδ hγm.1)])
        have hpow_pos : 0 < y ^ (etaBar σ μ * (δ + γ) + 2) := Real.rpow_pos_of_pos hy_pos _
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hpow_pos.le)]
        exact div_le_of_le_mul₀ hpow_pos.le (Real.exp_pos _).le
          (hnum_le.trans (le_mul_of_one_le_right (Real.exp_pos _).le hden_ge))
      rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hf2_gt1)] at hnorm
    have hzero : Tendsto (fun γ ↦ C * (f2Func δ σ μ η γ - 1)) (𝓝[<] γ₁) (𝓝 0) := by
      have hs := hf2.sub_const 1; rw [sub_self] at hs
      have hm := (tendsto_const_nhds (x := C)).mul hs; rwa [mul_zero] at hm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hzero (.of_forall fun _ ↦ norm_nonneg _) hbd)
  have hlim := hterm1.add ((tendsto_const_nhds (x := etaBar σ μ * (μ - η))).mul hint0)
  rw [show f3Func δ σ μ η = _ from funext (f3Func_apply δ σ μ η)]; rwa [mul_zero, add_zero] at hlim

private lemma intervalIntegrable_f3Kernel {σ μ δ γ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ Real.exp (etaBar σ μ * γ * y) /
      y ^ (etaBar σ μ * (δ + γ) + 2)) volume a b := by
  have hs : ∀ y ∈ Set.uIcc a b, 0 < y := fun y hy ↦ ha.trans_le (Set.uIcc_of_le hab ▸ hy).1
  exact ContinuousOn.intervalIntegrable (ContinuousOn.div (ContinuousOn.rexp (by fun_prop))
    (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (hs y hy).ne')
    fun y hy ↦ (Real.rpow_pos_of_pos (hs y hy) _).ne')

private lemma tendsto_f3Func_zero_fixed {σ μ δ R : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hR : 1 < R) :
    Tendsto (fun γ : ℝ ↦ ∫ y in (1 : ℝ)..R,
      Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2))
      (𝓝[>] 0) (𝓝 ((1 - R ^ (-(etaBar σ μ * δ + 1))) / (etaBar σ μ * δ + 1))) := by
  have hηb := etaBar_pos hσ hμ; have hp0 : 0 < etaBar σ μ * δ + 1 := by positivity
  have hR_pos : 0 < R := zero_lt_one.trans hR
  let J0 : ℝ → ℝ := fun γ ↦ ∫ y in (1 : ℝ)..R, y ^ (-(etaBar σ μ * (δ + γ) + 2))
  have hJ0_eq : ∀ γ > 0, J0 γ =
      (1 - R ^ (-(etaBar σ μ * (δ + γ) + 1))) / (etaBar σ μ * (δ + γ) + 1) := fun γ hγ ↦ by
    dsimp only [J0]
    rw [integral_rpow (Or.inr ⟨by linarith [mul_pos hηb (add_pos hδ hγ)], by simp [hR.le]⟩),
      Real.one_rpow]
    set e := etaBar σ μ * (δ + γ) + 1
    rw [show -(etaBar σ μ * (δ + γ) + 2) + 1 = -e by dsimp only [e]; ring]
    field_simp [(by dsimp only [e]; positivity : e ≠ 0)]; ring
  have hJ0_tend : Tendsto J0 (𝓝[>] 0)
      (𝓝 ((1 - R ^ (-(etaBar σ μ * δ + 1))) / (etaBar σ μ * δ + 1))) := by
    let G0 : ℝ → ℝ := fun γ ↦
        (1 - R ^ (-(etaBar σ μ * (δ + γ) + 1))) / (etaBar σ μ * (δ + γ) + 1)
    have hpow_c : ContinuousAt (fun γ : ℝ ↦ R ^ (-(etaBar σ μ * (δ + γ) + 1))) 0 :=
      ContinuousAt.rpow continuousAt_const
        ((((continuousAt_id.const_add δ).const_mul _).add_const 1).neg) (Or.inl hR_pos.ne')
    have hG0_cont : ContinuousAt G0 0 :=
      (continuousAt_const.sub hpow_c).div (by fun_prop) (by simp [hp0.ne'])
    have hG00 : G0 0 = (1 - R ^ (-(etaBar σ μ * δ + 1))) / (etaBar σ μ * δ + 1) := by
      dsimp only [G0]; simp
    rw [← hG00]
    exact (hG0_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun γ hγ ↦ (hJ0_eq γ hγ).symm)
  have hJ0_err : Tendsto (fun γ ↦ (Real.exp (etaBar σ μ * γ * R) - 1) * J0 γ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun γ : ℝ ↦ Real.exp (etaBar σ μ * γ * R) - 1) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun γ : ℝ ↦ Real.exp (etaBar σ μ * γ * R) - 1) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hm := h1.mul hJ0_tend; rwa [zero_mul] at hm
  rw [Metric.tendsto_nhds] at hJ0_tend hJ0_err ⊢; intro η' hη'
  filter_upwards [hJ0_tend (ε := η' / 2) (half_pos hη'),
    hJ0_err (ε := η' / 2) (half_pos hη'), self_mem_nhdsWithin] with γ hJ1 hJ2 hγ_pos
  have hint_ker := intervalIntegrable_f3Kernel (σ := σ) (μ := μ) (δ := δ) (γ := γ)
    zero_lt_one hR.le
  have hint_J0 : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(etaBar σ μ * (δ + γ) + 2))) volume 1 R :=
    (continuousOn_id.rpow_const fun y hy ↦
      Or.inl (zero_lt_one.trans_le (Set.uIcc_of_le hR.le ▸ hy).1).ne').intervalIntegrable
  have hlow : J0 γ ≤ ∫ y in (1 : ℝ)..R,
      Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2) := by
    refine intervalIntegral.integral_mono_on hR.le hint_J0 hint_ker fun y hy ↦ ?_
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    rw [Real.rpow_neg hy_pos.le, div_eq_mul_inv (Real.exp _)]
    exact le_mul_of_one_le_left (inv_nonneg.mpr (Real.rpow_nonneg hy_pos.le _))
      (Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hηb.le (Set.mem_Ioi.mp hγ_pos).le)
        hy_pos.le))
  have hhigh : ∫ y in (1 : ℝ)..R,
      Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2) ≤
      Real.exp (etaBar σ μ * γ * R) * J0 γ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hR.le hint_ker (hint_J0.const_mul _) fun y hy ↦ ?_
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    rw [Real.rpow_neg hy_pos.le, div_eq_mul_inv, mul_comm (Real.exp (etaBar σ μ * γ * R)),
      mul_comm (Real.exp (etaBar σ μ * γ * y))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hηb.le (Set.mem_Ioi.mp hγ_pos).le)))
      (inv_nonneg.mpr (Real.rpow_nonneg hy_pos.le _))
  rw [Real.dist_eq] at hJ1 hJ2 ⊢; rw [sub_zero] at hJ2
  have hdiff_le : |(∫ y in (1 : ℝ)..R, Real.exp (etaBar σ μ * γ * y) /
      y ^ (etaBar σ μ * (δ + γ) + 2)) - J0 γ| ≤
      |(Real.exp (etaBar σ μ * γ * R) - 1) * J0 γ| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]; exact (by linarith : _ ≤ _).trans (le_abs_self _)
  calc |(∫ y in (1 : ℝ)..R, Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)) -
        (1 - R ^ (-(etaBar σ μ * δ + 1))) / (etaBar σ μ * δ + 1)|
      ≤ |(∫ y in (1 : ℝ)..R, Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)) -
          J0 γ| +
        |J0 γ - (1 - R ^ (-(etaBar σ μ * δ + 1))) / (etaBar σ μ * δ + 1)| := abs_sub_le _ _ _
    _ < η' / 2 + η' / 2 := add_lt_add (hdiff_le.trans_lt hJ2) hJ1
    _ = η' := add_halves η'

private lemma tendsto_f3Func_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (f3Func δ σ μ η) (𝓝[>] 0) (𝓝 (etaBar σ μ * (μ - η) / (etaBar σ μ * δ + 1))) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ
  have hp0 : 0 < etaBar σ μ * δ + 1 := by positivity
  set L₀ := δ * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)))
  have hL₀_tend := tendsto_mul_f2Func_zero (μ := μ) hδ hσ hη
  have hf2_top := tendsto_f2Func_zero hδ hσ hη hμ2η
  have hterm1 : Tendsto (fun γ : ℝ ↦ σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ) /
      (μ * (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1))) (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun γ : ℝ ↦ σ ^ 2 * Real.exp (etaBar σ μ * γ * f2Func δ σ μ η γ))
        (𝓝[>] 0) (𝓝 (σ ^ 2 * Real.exp (etaBar σ μ * L₀))) :=
      (tendsto_const_nhds (x := σ ^ 2)).mul (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := etaBar σ μ)).mul hL₀_tend |>.congr fun γ ↦ by ring))
    have hpow_top : Tendsto (fun γ : ℝ ↦ (f2Func δ σ μ η γ) ^ (etaBar σ μ * (δ + γ) + 1))
        (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop hp0).comp hf2_top)
      filter_upwards [hf2_top (Ici_mem_atTop 1), self_mem_nhdsWithin] with γ hγ1 hγ_pos
      exact Real.rpow_le_rpow_of_exponent_le hγ1 (by nlinarith [Set.mem_Ioi.mp hγ_pos])
    exact hnum.div_atTop (hpow_top.const_mul_atTop hμ)
  have hint_lim : Tendsto (fun γ : ℝ ↦ ∫ y in (1 : ℝ)..(f2Func δ σ μ η γ),
      Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2))
      (𝓝[>] 0) (𝓝 (1 / (etaBar σ μ * δ + 1))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set B := Real.exp (etaBar σ μ * (L₀ + 1))
    have hR_tend :
        Tendsto (fun R : ℝ ↦ (B + 1) * R ^ (-(etaBar σ μ * δ + 1)) / (etaBar σ μ * δ + 1))
          atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := B + 1)).mul (tendsto_rpow_neg_atTop hp0)).div_const _
    obtain ⟨R₀, hR₀⟩ :=
      eventually_atTop.mp (hR_tend (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)))
    set R := max R₀ 2; have hR_gt1 : 1 < R := by linarith [le_max_right R₀ 2]
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
    have hR_tail := hR₀ R (le_max_left _ _); dsimp only at hR_tail
    have hrp_pos := Real.rpow_pos_of_pos hR_pos (-(etaBar σ μ * δ + 1))
    have htail1 : B * R ^ (-(etaBar σ μ * δ + 1)) / (etaBar σ μ * δ + 1) < ε / 4 :=
      lt_trans (by gcongr; linarith) hR_tail
    have htail2 : R ^ (-(etaBar σ μ * δ + 1)) / (etaBar σ μ * δ + 1) < ε / 4 := by
      have hB1 : (1 : ℝ) ≤ B + 1 := by linarith [Real.exp_pos (etaBar σ μ * (L₀ + 1))]
      have hle : 1 * R ^ (-(etaBar σ μ * δ + 1)) / (etaBar σ μ * δ + 1) ≤
          (B + 1) * R ^ (-(etaBar σ μ * δ + 1)) / (etaBar σ μ * δ + 1) := by gcongr
      rw [one_mul] at hle; exact hle.trans_lt hR_tail
    have hev_fix :=
      Metric.tendsto_nhds.mp (tendsto_f3Func_zero_fixed hδ hσ hμ hR_gt1) (ε / 4) (by linarith)
    filter_upwards [hev_fix, hf2_top (Ioi_mem_atTop R), hL₀_tend (Iio_mem_nhds (lt_add_one L₀)),
      self_mem_nhdsWithin] with γ hfix hf2R hmul hγ_pos
    have hR_f2 : R ≤ f2Func δ σ μ η γ := hf2R.le
    have hint1 := intervalIntegrable_f3Kernel (σ := σ) (μ := μ) (δ := δ) (γ := γ)
      zero_lt_one hR_gt1.le
    have hint2 := intervalIntegrable_f3Kernel (σ := σ) (μ := μ) (δ := δ) (γ := γ) hR_pos hR_f2
    have htail_bd : |∫ y in R..(f2Func δ σ μ η γ),
        Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)| < ε / 4 := by
      have hint_dom : IntervalIntegrable (fun y ↦ B * y ^ (-(etaBar σ μ * δ + 2)))
          volume R (f2Func δ σ μ η γ) :=
        ((continuousOn_id.rpow_const fun y hy ↦ Or.inl
          (hR_pos.trans_le (Set.uIcc_of_le hR_f2 ▸ hy).1).ne').const_mul B).intervalIntegrable
      have hnn : 0 ≤ ∫ y in R..(f2Func δ σ μ η γ),
          Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2) :=
        intervalIntegral.integral_nonneg hR_f2 fun y hy ↦
          div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hR_pos.le.trans hy.1) _)
      have hle1 : ∫ y in R..(f2Func δ σ μ η γ),
          Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2) ≤
          ∫ y in R..(f2Func δ σ μ η γ), B * y ^ (-(etaBar σ μ * δ + 2)) := by
        refine intervalIntegral.integral_mono_on hR_f2 hint2 hint_dom fun y hy ↦ ?_
        have hy_gt1 : 1 ≤ y := hR_gt1.le.trans hy.1
        have hy_pos : 0 < y := zero_lt_one.trans_le hy_gt1
        have hgy : γ * y ≤ L₀ + 1 :=
          (mul_le_mul_of_nonneg_left hy.2 (Set.mem_Ioi.mp hγ_pos).le).trans hmul.le
        have hnum : Real.exp (etaBar σ μ * γ * y) ≤ B := by
          dsimp only [B]; rw [mul_assoc]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgy hηb.le)
        rw [Real.rpow_neg hy_pos.le, ← one_div, mul_one_div]
        exact div_le_div₀ (Real.exp_pos _).le hnum (Real.rpow_pos_of_pos hy_pos _)
          (Real.rpow_le_rpow_of_exponent_le hy_gt1
            (by linarith [mul_pos hηb (Set.mem_Ioi.mp hγ_pos)]))
      have hcalc : ∫ y in R..(f2Func δ σ μ η γ), B * y ^ (-(etaBar σ μ * δ + 2)) =
          B * (R ^ (-(etaBar σ μ * δ + 1)) - (f2Func δ σ μ η γ) ^ (-(etaBar σ μ * δ + 1))) /
            (etaBar σ μ * δ + 1) := by
        have hnot : (0 : ℝ) ∉ Set.uIcc R (f2Func δ σ μ η γ) := fun h0 ↦ by
          rw [Set.uIcc_of_le hR_f2] at h0; linarith [h0.1]
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by linarith [mul_pos hηb hδ], hnot⟩)]
        set e0 := etaBar σ μ * δ + 1
        rw [show -(etaBar σ μ * δ + 2) + 1 = -e0 by dsimp only [e0]; ring]
        field_simp [(by dsimp only [e0]; positivity : e0 ≠ 0)]; ring
      have hle2 : B * (R ^ (-(etaBar σ μ * δ + 1)) - (f2Func δ σ μ η γ) ^ (-(etaBar σ μ * δ + 1))) /
            (etaBar σ μ * δ + 1) ≤ B * R ^ (-(etaBar σ μ * δ + 1)) / (etaBar σ μ * δ + 1) := by
        have := Real.rpow_nonneg (hR_pos.le.trans hR_f2) (-(etaBar σ μ * δ + 1)); gcongr; linarith
      rw [abs_of_nonneg hnn]; linarith
    rw [Real.dist_eq] at hfix ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have habs_lim : |(1 - R ^ (-(etaBar σ μ * δ + 1))) / (etaBar σ μ * δ + 1) -
        1 / (etaBar σ μ * δ + 1)| < ε / 4 := by
      rwa [show (1 - R ^ (-(etaBar σ μ * δ + 1))) / (etaBar σ μ * δ + 1) -
            1 / (etaBar σ μ * δ + 1) =
          -(R ^ (-(etaBar σ μ * δ + 1)) / (etaBar σ μ * δ + 1)) by ring,
        abs_neg, abs_of_pos (div_pos hrp_pos hp0)]
    set I₁ := ∫ y in (1 : ℝ)..R, Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)
    set I₂ := ∫ y in R..(f2Func δ σ μ η γ),
        Real.exp (etaBar σ μ * γ * y) / y ^ (etaBar σ μ * (δ + γ) + 2)
    set M₁ := (1 - R ^ (-(etaBar σ μ * δ + 1))) / (etaBar σ μ * δ + 1)
    set M₂ := 1 / (etaBar σ μ * δ + 1)
    have htri := abs_add_le (I₁ - M₂) I₂
    have htri2 := abs_sub_le I₁ M₁ M₂
    rw [show I₁ - M₂ + I₂ = I₁ + I₂ - M₂ by ring] at htri; linarith
  have hlim := hterm1.add ((tendsto_const_nhds (x := etaBar σ μ * (μ - η))).mul hint_lim)
  rw [show f3Func δ σ μ η = _ from funext (f3Func_apply δ σ μ η)]
  simpa only [zero_add, mul_one_div] using hlim

/-- **Lemma 3.12 (`l4`)**: For `\eta < \mu < 2\eta`, on `(0, \gamma_1)`: (i) `f_2` is strictly
decreasing from `\infty` at `0+` to `1` at `\gamma_1-`, and (ii) `f_3` and `f_4` are strictly
increasing with `f_3(0+) = \bar{\eta}(\mu - \eta) / (\bar{\eta}\delta + 1)`, `f_3(\gamma_1-) =
(\sigma^2 / \mu) e^{\bar{\eta}\gamma_1}`, `f_4(0+) = \bar{\eta}(\mu - \eta)`, and
`f_4(\gamma_1-) = \bar{\eta}(\mu - \eta) e^{\bar{\eta}\gamma_1}`. -/
theorem l4 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) :
    let γ₁ := gamma1Threshold δ σ μ η
    StrictAntiOn (f2Func δ σ μ η) (Set.Ioo 0 γ₁) ∧
      Tendsto (f2Func δ σ μ η) (𝓝[>] 0) atTop ∧
      Tendsto (f2Func δ σ μ η) (𝓝[<] γ₁) (𝓝 1) ∧
      StrictMonoOn (f3Func δ σ μ η) (Set.Ioo 0 γ₁) ∧
      StrictMono (f4Func σ μ η) ∧
      Tendsto (f3Func δ σ μ η) (𝓝[>] 0)
        (𝓝 (etaBar σ μ * (μ - η) / (etaBar σ μ * δ + 1))) ∧
      Tendsto (f3Func δ σ μ η) (𝓝[<] γ₁)
        (𝓝 (σ ^ 2 * Real.exp (etaBar σ μ * γ₁) / μ)) ∧
      Tendsto (f4Func σ μ η) (𝓝[>] 0) (𝓝 (etaBar σ μ * (μ - η))) ∧
      Tendsto (f4Func σ μ η) (𝓝[<] γ₁)
        (𝓝 (etaBar σ μ * (μ - η) * Real.exp (etaBar σ μ * γ₁))) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  have hf4_mono : StrictMono (f4Func σ μ η) := fun _ _ hxy ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hηb)) (mul_pos hηb hsub)
  have hf4_cont : Continuous (f4Func σ μ η) := by
    rw [show f4Func σ μ η = _ from funext (f4Func_apply σ μ η)]; fun_prop
  refine ⟨(strictAntiOn_f2Func hδ hσ hη hμ hμ2η).mono Set.Ioo_subset_Ioc_self,
    tendsto_f2Func_zero hδ hσ hη hμ2η, tendsto_f2Func_gamma1 hδ hσ hη hμ hμ2η,
    strictMonoOn_f3Func hδ hσ hη hημ hμ2η, hf4_mono,
    tendsto_f3Func_zero hδ hσ hη hημ hμ2η, tendsto_f3Func_gamma1 hδ hσ hη hημ hμ2η,
    ?_, hf4_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  rw [show etaBar σ μ * (μ - η) = f4Func σ μ η 0 by
    rw [f4Func_apply, mul_zero, Real.exp_zero, mul_one]]
  exact hf4_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Critical crossing threshold `\gamma_2 \in (0, \gamma_1)` satisfying `f_3(\gamma_2) =
f_4(\gamma_2)` (`\eqref{e12.4}`, Remark 3.13). -/
def gamma2Threshold (δ σ μ η : ℝ) : ℝ :=
  Classical.epsilon (fun γ : ℝ ↦
    γ ∈ Set.Ioo 0 (gamma1Threshold δ σ μ η) ∧ f3Func δ σ μ η γ = f4Func σ μ η γ)
/-- Definitional unfolding lemma for `gamma2Threshold`. -/
theorem gamma2Threshold_def : gamma2Threshold = fun δ σ μ η ↦
    Classical.epsilon (fun γ : ℝ ↦
      γ ∈ Set.Ioo 0 (gamma1Threshold δ σ μ η) ∧ f3Func δ σ μ η γ = f4Func σ μ η γ) := by rfl

/-- **Remark 3.13 (`rem3_13`)**: For `\eta < \mu < 2\eta`, there exists a unique `\gamma_2 \in
(0, \gamma_1)` (`gamma2Threshold`) with `f_3(\gamma_2) = f_4(\gamma_2)`, `f_3(\gamma) <
f_4(\gamma)` on `(0, \gamma_2)`, and `\eqref{e12}` (`f_4(\gamma) < f_3(\gamma)` and `\bar{g}(0) >
1 + \delta\bar{\eta}`) on `(\gamma_2, \gamma_1)`. -/
theorem rem3_13 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) :
    let γ₁ := gamma1Threshold δ σ μ η; let γ₂ := gamma2Threshold δ σ μ η
    γ₂ ∈ Set.Ioo 0 γ₁ ∧ f3Func δ σ μ η γ₂ = f4Func σ μ η γ₂ ∧
      (∀ γ ∈ Set.Ioo 0 γ₁, f3Func δ σ μ η γ = f4Func σ μ η γ → γ = γ₂) ∧
      (∀ γ ∈ Set.Ioo 0 γ₂, f3Func δ σ μ η γ < f4Func σ μ η γ) ∧
      (∀ γ ∈ Set.Ioo γ₂ γ₁, holdsE12 δ σ μ η γ ∧ 1 + δ * etaBar σ μ < gBarFunc δ σ μ η γ 0) := by
  dsimp only
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hsub : 0 < μ - η := sub_pos.mpr hημ
  set γ₁ := gamma1Threshold δ σ μ η; have hγ1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  obtain ⟨_, _, _, _, _, hf3_0, hf3_1, _, _⟩ := l4 hδ hσ hη hημ hμ2η
  have hphi_mono := strictMonoOn_phiFunc hδ hσ hη hημ hμ2η
  have hphi_cont : ContinuousOn (phiFunc δ σ μ η) (Set.Ioo 0 γ₁) := fun γ hγ ↦
    let ⟨_, _, hd⟩ := phiFunc_deriv_pos hδ hσ hη hημ hμ2η hγ; hd.continuousAt.continuousWithinAt
  have hphi_0 : Tendsto (phiFunc δ σ μ η) (𝓝[>] 0)
      (𝓝 (etaBar σ μ * (μ - η) / (etaBar σ μ * δ + 1))) := by
    have hc : ContinuousAt (fun γ : ℝ ↦ Real.exp (-etaBar σ μ * γ)) 0 := by fun_prop
    have hc_tend : Tendsto (fun γ : ℝ ↦ Real.exp (-etaBar σ μ * γ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hc_tend.mul hf3_0
    rwa [one_mul] at hmul
  have hphi_1 : Tendsto (phiFunc δ σ μ η) (𝓝[<] γ₁) (𝓝 (σ ^ 2 / μ)) := by
    have hc : ContinuousAt (fun γ : ℝ ↦ Real.exp (-etaBar σ μ * γ)) γ₁ := by fun_prop
    have hval : Real.exp (-etaBar σ μ * γ₁) * (σ ^ 2 * Real.exp (etaBar σ μ * γ₁) / μ) =
        σ ^ 2 / μ := by
      have h1 : Real.exp (-etaBar σ μ * γ₁) * Real.exp (etaBar σ μ * γ₁) = 1 := by
        rw [← Real.exp_add]; simp
      calc _ = (σ ^ 2 / μ) * (Real.exp (-etaBar σ μ * γ₁) * Real.exp (etaBar σ μ * γ₁)) := by ring
        _ = σ ^ 2 / μ := by rw [h1, mul_one]
    have hmul := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul hf3_1; rwa [hval] at hmul
  set c := etaBar σ μ * (μ - η)
  have hlow_lt : etaBar σ μ * (μ - η) / (etaBar σ μ * δ + 1) < c := by
    rw [div_lt_iff₀ (by positivity)]
    exact lt_mul_of_one_lt_right (mul_pos hηb hsub) (by linarith [mul_pos hηb hδ])
  have hhigh_gt : c < σ ^ 2 / μ := by
    dsimp only [c]; rw [etaBar_def]
    have h1 : -(σ ^ 2 / μ) + (2 * σ ^ 2 / μ ^ 2) * (μ - η) = -(σ ^ 2 / μ ^ 2) * (2 * η - μ) := by
      field_simp [hμ.ne']; ring
    have := sub_pos.mpr hμ2η; nlinarith [div_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hμ)]
  have hdiff : ∀ γ : ℝ, f3Func δ σ μ η γ - f4Func σ μ η γ =
      Real.exp (etaBar σ μ * γ) * (phiFunc δ σ μ η γ - c) := fun γ ↦ by
    dsimp only [phiFunc, c]; rw [f4Func_apply, mul_sub]
    have h1 : Real.exp (etaBar σ μ * γ) * (Real.exp (-etaBar σ μ * γ) * f3Func δ σ μ η γ) =
        f3Func δ σ μ η γ := by rw [← mul_assoc, ← Real.exp_add]; simp
    linarith
  have hiff : ∀ γ : ℝ, f3Func δ σ μ η γ = f4Func σ μ η γ ↔ phiFunc δ σ μ η γ = c := fun γ ↦ by
    rw [← sub_eq_zero, hdiff γ, mul_eq_zero, or_iff_right (Real.exp_ne_zero _), sub_eq_zero]
  have hiff_lt : ∀ γ : ℝ, f3Func δ σ μ η γ < f4Func σ μ η γ ↔ phiFunc δ σ μ η γ < c := fun γ ↦ by
    rw [← sub_neg, hdiff γ, mul_neg_iff, or_iff_left (by simp [(Real.exp_pos _).le]),
      and_iff_right (Real.exp_pos _), sub_neg]
  have hiff_gt : ∀ γ : ℝ, f4Func σ μ η γ < f3Func δ σ μ η γ ↔ c < phiFunc δ σ μ η γ := fun γ ↦ by
    rw [← sub_pos, hdiff γ, mul_pos_iff_of_pos_left (Real.exp_pos _), sub_pos]
  have hex_uniq : ∃! γ : ℝ, γ ∈ Set.Ioo 0 γ₁ ∧ f3Func δ σ μ η γ = f4Func σ μ η γ := by
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hphi_0 (Iio_mem_nhds hlow_lt)))
    set a := min (r₁ / 2) (γ₁ / 4)
    have ha_pos : 0 < a := lt_min (half_pos hr₁_pos) (by positivity)
    have ha_lt : phiFunc δ σ μ η a < c := hr₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)) ha_pos
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hphi_1 (Ioi_mem_nhds hhigh_gt)))
    set b := max (γ₁ - r₂ / 2) (3 * γ₁ / 4)
    have hb_lt : b < γ₁ := max_lt (by linarith) (by linarith)
    have hab : a ≤ b := by
      have := min_le_right (r₁ / 2) (γ₁ / 4); have := le_max_right (γ₁ - r₂ / 2) (3 * γ₁ / 4)
      linarith
    have hb_gt : c < phiFunc δ σ μ η b := hr₂ (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_left (γ₁ - r₂ / 2) (3 * γ₁ / 4)]) hb_lt
    have hIcc : Set.Icc a b ⊆ Set.Ioo 0 γ₁ := fun _ ht ↦ ⟨ha_pos.trans_le ht.1, ht.2.trans_lt hb_lt⟩
    obtain ⟨γs, hγs_mem, hγs_eq⟩ :=
      intermediate_value_Icc hab (hphi_cont.mono hIcc) ⟨ha_lt.le, hb_gt.le⟩
    exact ⟨γs, ⟨hIcc hγs_mem, (hiff γs).mpr hγs_eq⟩, fun γ' ⟨hγ'_mem, hγ'_eq⟩ ↦
      hphi_mono.injOn hγ'_mem (hIcc hγs_mem) (((hiff γ').mp hγ'_eq).trans hγs_eq.symm)⟩
  obtain ⟨γ₂_ex, hγ₂_ex, huniq⟩ := hex_uniq
  have hspec := Classical.epsilon_spec (p := fun γ : ℝ ↦
    γ ∈ Set.Ioo 0 γ₁ ∧ f3Func δ σ μ η γ = f4Func σ μ η γ) ⟨γ₂_ex, hγ₂_ex⟩
  set γ₂ := gamma2Threshold δ σ μ η
  have hphi_γ₂ : phiFunc δ σ μ η γ₂ = c := (hiff γ₂).mp hspec.2
  refine ⟨hspec.1, hspec.2, fun γ hγ hfeq ↦ (huniq γ ⟨hγ, hfeq⟩).trans (huniq γ₂ hspec).symm,
    fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · have hγ_mem : γ ∈ Set.Ioo 0 γ₁ := ⟨hγ.1, hγ.2.trans hspec.1.2⟩
    exact (hiff_lt γ).mpr (by rw [← hphi_γ₂]; exact hphi_mono hγ_mem hspec.1 hγ.2)
  · have hγ_mem : γ ∈ Set.Ioo 0 γ₁ := ⟨hspec.1.1.trans hγ.1, hγ.2⟩
    have hE12 : holdsE12 δ σ μ η γ := (holdsE12_iff_f4_lt_f3 δ σ μ η γ).mpr
      ((hiff_gt γ).mpr (by rw [← hphi_γ₂]; exact hphi_mono hspec.1 hγ_mem hγ.1))
    exact ⟨hE12, one_add_delta_etaBar_lt_gBar_zero_of_holdsE12 hδ hσ hη hημ hμ2η hγ_mem.1 hE12⟩

end Papers.arxiv_2312_17131

end

