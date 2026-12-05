module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import Papers.arxiv_2305_09954.MessageDerivations
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Mean-Field Hyperparameter and Noise-Precision Message Factorizations (`arXiv:2305.09954`)

Completes the mean-field (MF) message passing and belief factorization derivations in Sections
III-C.3 and III-C.4 of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui Song, and Chongwen
Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with Partially Uni-Directional
Message Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0):

* Logarithmic integrability `integrable_log_gammaMeasure` under `ProbabilityTheory.gammaMeasure`.
* Belief factorization at channel precision variable node $\gamma_k$ (`\eqref{b_gamma}`, both
  unnormalized kernel form valid for $\eta \ge 0$ including $\eta = 0$ and normalized Gamma PDF
  proportionality for $\eta > 0$).
* Backward MF message $I^t_{f^{m,k}_h \to h^m_k}(h^m_k) \propto \mathcal{CN}(h^m_k; 0,
  \hat{\gamma}_k^{-1})$ (`\eqref{FH_B}`).
* Forward MF message $I^t_{f^k_\gamma \to \epsilon}(\epsilon)$ (lines 363–368), exact product belief
  at shape node $\epsilon$ across $K$ users (lines 370–375), and backward MF message
  $I^t_{f^k_\gamma \to \gamma_k}(\gamma_k) \propto \mathrm{Gam}(\gamma_k; \hat{\epsilon}, \eta)$
  (`\eqref{FN_gamma_B}`) together with a concrete instantiation on
  `TauCeti.Probability.uniformMeasure`.
* Backward MF message $I^t_{f^{m,k}_{y(l)} \to z^{m,k}_l}(z^{m,k}_l) \propto
  \mathcal{CN}(z^{m,k}_l; y^m_k(l), \hat{\lambda}_k^{-1})$ (lines 388–393, `\eqref{Z_F}`) and Gamma
  belief factorization at $\lambda_k$ (`\eqref{B_Lambda}`, lines 423–428).

## Main declarations

* `Papers.arxiv_2305_09954.integrable_log_gammaMeasure`: integrability of `Real.log` under
  `ProbabilityTheory.gammaMeasure a r` for `0 < a` and `0 < r`.
* `Papers.arxiv_2305_09954.belief_gamma_unnorm_eq`,
  `Papers.arxiv_2305_09954.belief_gamma_factorization_eq`: belief $b^t(\gamma_k)$ kernel and
  Gamma density factorizations (Eq. `\eqref{b_gamma}`).
* `Papers.arxiv_2305_09954.mf_fh_to_h_eq`,
  `Papers.arxiv_2305_09954.mf_fh_to_h_proportional`: backward MF message from $f^{m,k}_h$ to
  $h^m_k$ (Eq. `\eqref{FH_B}`).
* `Papers.arxiv_2305_09954.mf_fgamma_to_eps_eq`,
  `Papers.arxiv_2305_09954.belief_eps_prod_eq`: forward MF message from $f^k_\gamma$ to
  $\epsilon$ and $K$-user product at $\epsilon$ (lines 363–375).
* `Papers.arxiv_2305_09954.mf_fgamma_to_gamma_eq`,
  `Papers.arxiv_2305_09954.mf_fgamma_to_gamma_uniform_eq`: backward MF message from $f^k_\gamma$
  to $\gamma_k$ (Eq. `\eqref{FN_gamma_B}`) and concrete `uniformMeasure` instantiation.
* `Papers.arxiv_2305_09954.mf_fy_to_z_eq`,
  `Papers.arxiv_2305_09954.mf_fy_to_z_proportional`: backward MF message from $f^{m,k}_{y(l)}$ to
  $z^{m,k}_l$ (lines 388–393, `\eqref{Z_F}`).
* `Papers.arxiv_2305_09954.belief_lam_unnorm_eq`,
  `Papers.arxiv_2305_09954.belief_lam_factorization_eq`: Gamma belief factorization at noise
  precision node $\lambda_k$ (Eq. `\eqref{B_Lambda}`).

## Source correspondence

* `WCL.tex` (`arXiv:2305.09954v1`):
  * Section III-C.3 (lines 341–382, Eq. `\eqref{b_gamma}`, `\eqref{FH_B}`, `\eqref{FN_gamma_B}`):
    `integrable_log_gammaMeasure`, `belief_gamma_unnorm_eq`, `belief_gamma_factorization_eq`,
    `mf_fh_to_h_eq`, `mf_fh_to_h_proportional`, `mf_fgamma_to_eps_eq`, `belief_eps_prod_eq`,
    `mf_fgamma_to_gamma_eq`, `mf_fgamma_to_gamma_uniform_eq`.
  * Section III-C.4 (lines 387–399, 422–428, Eq. `\eqref{Z_F}`, `\eqref{B_Lambda}`):
    `mf_fy_to_z_eq`, `mf_fy_to_z_proportional`, `belief_lam_unnorm_eq`,
    `belief_lam_factorization_eq`.

## Formalization Notes

See `Papers/arxiv_2305_09954/Errata.lean` for the printed exponent factorization discrepancy in the
unnumbered display equation for $b^t(\epsilon)$ on line 373 (where $(\epsilon - 1)$ was factored
outside $-\eta \hat{\gamma}_k$).
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Logarithmic Integrability under `gammaMeasure` -/

/-- `Real.log` is integrable with respect to `ProbabilityTheory.gammaMeasure a r` for `0 < a` and
`0 < r`. -/
theorem integrable_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable Real.log (ProbabilityTheory.gammaMeasure a r) := by
  have hint1 : Integrable (fun x : ℝ ↦ x ^ (-a / 2)) (ProbabilityTheory.gammaMeasure a r) :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha hr (-a / 2)).mpr (by linarith)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) (ProbabilityTheory.gammaMeasure a r) :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha hr 1).mpr (by linarith)
  have hdom : Integrable (fun x : ℝ ↦ (2 / a) * x ^ (-a / 2) + x ^ (1 : ℝ))
      (ProbabilityTheory.gammaMeasure a r) :=
    (hint1.const_mul (2 / a)).add hint2
  refine Integrable.mono' hdom Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
  have hpow1_nonneg : 0 ≤ (2 / a) * x ^ (-a / 2) :=
    mul_nonneg (div_nonneg zero_le_two ha.le) (Real.rpow_nonneg hx.le _)
  have hpow2_nonneg : 0 ≤ x ^ (1 : ℝ) := Real.rpow_nonneg hx.le _
  rcases le_or_gt 1 x with hx1 | hx1
  · have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hlog0]
    have hle : Real.log x ≤ x ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      linarith [Real.log_le_sub_one_of_pos hx]
    linarith
  · have hlog0 : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1.le
    rw [Real.norm_of_nonpos hlog0]
    have hrpow_pos : 0 < x ^ (-a / 2) := Real.rpow_pos_of_pos hx _
    have hlog_rpow : (-a / 2) * Real.log x ≤ x ^ (-a / 2) - 1 := by
      rw [← Real.log_rpow hx]
      exact Real.log_le_sub_one_of_pos hrpow_pos
    have hbound : -Real.log x ≤ (2 / a) * x ^ (-a / 2) := by
      have hmul : (2 / a) * ((-a / 2) * Real.log x) ≤ (2 / a) * x ^ (-a / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_two ha.le)
      have hcancel : (2 / a) * ((-a / 2) * Real.log x) = -Real.log x := by
        have ha0 : a ≠ 0 := ha.ne'
        field_simp
      rwa [hcancel] at hmul
    exact le_add_of_le_of_nonneg hbound hpow2_nonneg

/-! ### 2. Hyperparameter Belief and Mean-Field Messages (`\eqref{b_gamma}`, `\eqref{FH_B}`,
`\eqref{FN_gamma_B}`) -/

/-- Unnormalized kernel identity for the channel-precision belief $b^t(\gamma_k)$ across $M$
antennas (Eq. `\eqref{b_gamma}`, lines 342–347 of `WCL.tex`), valid for all $\eta \in \mathbb{R}$
including the common SBL choice $\eta = 0$ (line 352). -/
theorem belief_gamma_unnorm_eq {M : ℕ} (epsHat eta : ℝ)
    (muH : Fin M → ℂ) {vH : Fin M → ℝ} (hv : ∀ m, 0 < vH m)
    {γ : ℝ} (hγ : 0 < γ) :
    (γ ^ (epsHat - 1) * Real.exp (-(eta * γ))) *
        (∏ m : Fin M,
          Real.exp (∫ h : ℂ, cnormalPDF (muH m) (vH m) h * Real.log (fnPriorH h γ))) =
      (1 / Real.pi ^ M) *
        (γ ^ (epsHat + (M : ℝ) - 1) *
          Real.exp (-γ * (eta + ∑ m : Fin M, (Complex.normSq (muH m) + vH m)))) := by
  have hprod : (∏ m : Fin M,
      Real.exp (∫ h : ℂ, cnormalPDF (muH m) (vH m) h * Real.log (fnPriorH h γ))) =
      (γ ^ M / Real.pi ^ M) *
        Real.exp (-γ * ∑ m : Fin M, (Complex.normSq (muH m) + vH m)) := by
    simp_rw [mf_fh_to_gamma_eq _ (hv _) hγ]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_div_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum]
  rw [hprod]
  have hpow : γ ^ (epsHat - 1) * γ ^ M = γ ^ (epsHat + (M : ℝ) - 1) := by
    rw [← Real.rpow_natCast γ M, ← Real.rpow_add hγ]
    congr 1
    ring
  have hexp : Real.exp (-(eta * γ)) *
      Real.exp (-γ * ∑ m : Fin M, (Complex.normSq (muH m) + vH m)) =
      Real.exp (-γ * (eta + ∑ m : Fin M, (Complex.normSq (muH m) + vH m))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (γ ^ (epsHat - 1) * Real.exp (-(eta * γ))) *
        ((γ ^ M / Real.pi ^ M) *
          Real.exp (-γ * ∑ m : Fin M, (Complex.normSq (muH m) + vH m))) =
      (1 / Real.pi ^ M) *
        ((γ ^ (epsHat - 1) * γ ^ M) *
          (Real.exp (-(eta * γ)) *
            Real.exp (-γ * ∑ m : Fin M, (Complex.normSq (muH m) + vH m)))) := by ring
    _ = (1 / Real.pi ^ M) *
        (γ ^ (epsHat + (M : ℝ) - 1) *
          Real.exp (-γ * (eta + ∑ m : Fin M, (Complex.normSq (muH m) + vH m)))) := by
      rw [hpow, hexp]

/-- Normalized Gamma density factorization for the channel-precision belief $b^t(\gamma_k)$ when
`0 < epsHat` and `0 < eta` (Eq. `\eqref{b_gamma}`, lines 342–348 of `WCL.tex`). -/
theorem belief_gamma_factorization_eq {M : ℕ} {epsHat eta : ℝ}
    (heps : 0 < epsHat) (heta : 0 < eta)
    (muH : Fin M → ℂ) {vH : Fin M → ℝ} (hv : ∀ m, 0 < vH m) :
    let rate := eta + ∑ m : Fin M, (Complex.normSq (muH m) + vH m)
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ →
      gammaPDFReal epsHat eta γ *
        (∏ m : Fin M,
          Real.exp (∫ h : ℂ, cnormalPDF (muH m) (vH m) h * Real.log (fnPriorH h γ))) =
        C * gammaPDFReal (epsHat + M) rate γ := by
  intro rate
  have ha' : 0 < epsHat + (M : ℝ) := add_pos_of_pos_of_nonneg heps (Nat.cast_nonneg M)
  have hrate : 0 < rate := add_pos_of_pos_of_nonneg heta
    (Finset.sum_nonneg fun m _ ↦ add_nonneg (Complex.normSq_nonneg _) (hv m).le)
  have hc1 : 0 < eta ^ epsHat / Real.Gamma epsHat :=
    div_pos (Real.rpow_pos_of_pos heta _) (Real.Gamma_pos_of_pos heps)
  have hc2 : 0 < rate ^ (epsHat + (M : ℝ)) / Real.Gamma (epsHat + (M : ℝ)) :=
    div_pos (Real.rpow_pos_of_pos hrate _) (Real.Gamma_pos_of_pos ha')
  refine ⟨(eta ^ epsHat / Real.Gamma epsHat) /
    (Real.pi ^ M * (rate ^ (epsHat + (M : ℝ)) / Real.Gamma (epsHat + (M : ℝ)))),
    by positivity, fun γ hγ ↦ ?_⟩
  rw [gammaPDFReal_eq hγ, gammaPDFReal_eq hγ]
  have hunnorm : (γ ^ (epsHat - 1) * Real.exp (-(eta * γ))) *
      (∏ m : Fin M,
        Real.exp (∫ h : ℂ, cnormalPDF (muH m) (vH m) h * Real.log (fnPriorH h γ))) =
      (1 / Real.pi ^ M) *
        (γ ^ (epsHat + (M : ℝ) - 1) * Real.exp (-(rate * γ))) := by
    have h0 := belief_gamma_unnorm_eq epsHat eta muH hv hγ
    have hexp_comm : -γ * rate = -(rate * γ) := by ring
    dsimp only [rate] at hexp_comm
    rwa [hexp_comm] at h0
  have hmul : (eta ^ epsHat / Real.Gamma epsHat * γ ^ (epsHat - 1) * Real.exp (-(eta * γ))) *
      (∏ m : Fin M,
        Real.exp (∫ h : ℂ, cnormalPDF (muH m) (vH m) h * Real.log (fnPriorH h γ))) =
      (eta ^ epsHat / Real.Gamma epsHat) *
        ((γ ^ (epsHat - 1) * Real.exp (-(eta * γ))) *
          (∏ m : Fin M,
            Real.exp (∫ h : ℂ, cnormalPDF (muH m) (vH m) h * Real.log (fnPriorH h γ)))) := by
    ring
  rw [hmul, hunnorm]
  have hrpow0 : rate ^ (epsHat + (M : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hrate _).ne'
  have hgam0 : Real.Gamma (epsHat + (M : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
  have hpi : Real.pi ^ M ≠ 0 := pow_ne_zero M Real.pi_ne_zero
  field_simp

/-- Closed-form mean-field backward message from channel prior factor node $f^{m,k}_h$ to channel
variable node $h^m_k$ under a Gamma belief `gammaMeasure a r` with posterior mean
$\hat{\gamma}_k = a / r$ (Eq. `\eqref{FH_B}`, lines 355–360 of `WCL.tex`). -/
theorem mf_fh_to_h_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : ℂ) :
    Real.exp (∫ γ : ℝ, Real.log (fnPriorH h γ) ∂ProbabilityTheory.gammaMeasure a r) =
      (Real.exp (∫ γ : ℝ, Real.log γ ∂ProbabilityTheory.gammaMeasure a r) / (a / r)) *
        cnormalPDF 0 (a / r)⁻¹ h := by
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure a r) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  have hae : (fun γ : ℝ ↦ Real.log (fnPriorH h γ)) =ᵐ[ProbabilityTheory.gammaMeasure a r]
      fun γ : ℝ ↦ (Real.log γ - Real.log Real.pi) - Complex.normSq h * γ := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with γ hγ
    rw [fnPriorH_def, cnormalPDF_eq (inv_pos.mpr hγ) h]
    have hdiv : Real.exp (-Complex.normSq (h - 0) / γ⁻¹) / (Real.pi * γ⁻¹) =
        (γ / Real.pi) * Real.exp (-(Complex.normSq h * γ)) := by
      have hγ0 : γ ≠ 0 := hγ.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      simp only [sub_zero, div_inv_eq_mul]
      field_simp
    rw [hdiv, Real.log_mul (div_pos hγ Real.pi_pos).ne' (Real.exp_pos _).ne',
      Real.log_div hγ.ne' Real.pi_ne_zero, Real.log_exp]
    ring
  rw [integral_congr_ae hae]
  have hint_log := integrable_log_gammaMeasure ha hr
  have hint_id : Integrable (fun γ : ℝ ↦ γ) (ProbabilityTheory.gammaMeasure a r) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  rw [integral_sub (f := fun γ ↦ Real.log γ - Real.log Real.pi)
      (g := fun γ ↦ Complex.normSq h * γ)
      (hint_log.sub (integrable_const _)) (hint_id.const_mul _),
    integral_sub (f := Real.log) (g := fun _ ↦ Real.log Real.pi)
      hint_log (integrable_const _),
    integral_const, integral_const_mul,
    TauCeti.Probability.integral_id_gammaMeasure ha hr]
  simp only [probReal_univ, one_smul]
  have har : 0 < a / r := div_pos ha hr
  rw [cnormalPDF_eq (inv_pos.mpr har) h]
  simp only [sub_zero, div_inv_eq_mul]
  have hexp : Real.exp (∫ x : ℝ, Real.log x ∂ProbabilityTheory.gammaMeasure a r -
      Real.log Real.pi - Complex.normSq h * (a / r)) =
      (Real.exp (∫ x : ℝ, Real.log x ∂ProbabilityTheory.gammaMeasure a r) / Real.pi) *
        Real.exp (-Complex.normSq h * (a / r)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg,
      Real.exp_log Real.pi_pos, ← div_eq_mul_inv, neg_mul]
  rw [hexp]
  have har0 : a / r ≠ 0 := har.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Proportionality form of the backward MF message $I^t_{f^{m,k}_h \to h^m_k}(h^m_k) \propto
\mathcal{CN}(h^m_k; 0, \hat{\gamma}_k^{-1})$ (Eq. `\eqref{FH_B}`, lines 355–360 of `WCL.tex`). -/
theorem mf_fh_to_h_proportional {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
      Real.exp (∫ γ : ℝ, Real.log (fnPriorH h γ) ∂ProbabilityTheory.gammaMeasure a r) =
        C * cnormalPDF 0 (a / r)⁻¹ h := by
  refine ⟨Real.exp (∫ γ : ℝ, Real.log γ ∂ProbabilityTheory.gammaMeasure a r) / (a / r),
    div_pos (Real.exp_pos _) (div_pos ha hr), mf_fh_to_h_eq ha hr⟩

/-- Closed-form mean-field forward message from Gamma prior factor node $f^k_\gamma$ to shape
variable node $\epsilon$ under `gammaMeasure a r` (`WCL.tex`, Section III-C.3, unnumbered display
equation on lines 363–368). -/
theorem mf_fgamma_to_eps_eq {a r eps eta : ℝ}
    (ha : 0 < a) (hr : 0 < r) (heps : 0 < eps) (heta : 0 < eta) :
    Real.exp (∫ γ : ℝ, Real.log (fnPriorGamma γ eps eta)
        ∂ProbabilityTheory.gammaMeasure a r) =
      (eta ^ eps / Real.Gamma eps) *
        Real.exp ((eps - 1) * (∫ γ : ℝ, Real.log γ ∂ProbabilityTheory.gammaMeasure a r) -
          eta * (a / r)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure a r) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  have hc_pos : 0 < eta ^ eps / Real.Gamma eps :=
    div_pos (Real.rpow_pos_of_pos heta _) (Real.Gamma_pos_of_pos heps)
  have hae : (fun γ : ℝ ↦ Real.log (fnPriorGamma γ eps eta)) =ᵐ[ProbabilityTheory.gammaMeasure a r]
      fun γ : ℝ ↦ (Real.log (eta ^ eps / Real.Gamma eps) + (eps - 1) * Real.log γ) -
        eta * γ := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with γ hγ
    rw [fnPriorGamma_def, gammaPDFReal_eq hγ,
      Real.log_mul (mul_pos hc_pos (Real.rpow_pos_of_pos hγ _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hγ _).ne',
      Real.log_rpow hγ, Real.log_exp]
    ring
  rw [integral_congr_ae hae]
  have hint_log := integrable_log_gammaMeasure ha hr
  have hint_id : Integrable (fun γ : ℝ ↦ γ) (ProbabilityTheory.gammaMeasure a r) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  rw [integral_sub
      (f := fun γ ↦ Real.log (eta ^ eps / Real.Gamma eps) + (eps - 1) * Real.log γ)
      (g := fun γ ↦ eta * γ)
      ((integrable_const _).add (hint_log.const_mul _)) (hint_id.const_mul _),
    integral_add (f := fun _ ↦ Real.log (eta ^ eps / Real.Gamma eps))
      (g := fun γ ↦ (eps - 1) * Real.log γ)
      (integrable_const _) (hint_log.const_mul _),
    integral_const, integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_id_gammaMeasure ha hr]
  simp only [probReal_univ, one_smul]
  rw [add_sub_assoc, Real.exp_add, Real.exp_log hc_pos]

/-- Exact $K$-user product of the incoming mean-field messages at shape variable node $\epsilon$
(`WCL.tex`, Section III-C.3, lines 370–375; see `Errata.lean` for the printed $(\epsilon - 1)$
factorization discrepancy on line 373). -/
theorem belief_eps_prod_eq {K : ℕ} {a r : Fin K → ℝ}
    (ha : ∀ k, 0 < a k) (hr : ∀ k, 0 < r k)
    {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    (∏ k : Fin K,
      Real.exp (∫ γ : ℝ, Real.log (fnPriorGamma γ eps eta)
        ∂ProbabilityTheory.gammaMeasure (a k) (r k))) =
      (eta ^ eps / Real.Gamma eps) ^ K *
        Real.exp
          ((eps - 1) *
            (∑ k : Fin K, ∫ γ : ℝ, Real.log γ
              ∂ProbabilityTheory.gammaMeasure (a k) (r k)) -
            ∑ k : Fin K, eta * (a k / r k)) := by
  simp_rw [mf_fgamma_to_eps_eq (ha _) (hr _) heps heta]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Backward mean-field message from Gamma prior factor node $f^k_\gamma$ to precision variable
node $\gamma_k$ under any probability belief `μ` on `(0, ∞)` with integrable mean and log-Gamma
moment: $I^t_{f^k_\gamma \to \gamma_k}(\gamma_k) \propto \mathrm{Gam}(\gamma_k; \hat{\epsilon},
\eta)$ with $\hat{\epsilon} = \mathbb{E}_\mu[\epsilon] > 0$ (Eq. `\eqref{FN_gamma_B}`, lines
377–382 of `WCL.tex`). -/
theorem mf_fgamma_to_gamma_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ eps ∂μ, 0 < eps)
    (heps_int : Integrable (fun eps : ℝ ↦ eps) μ)
    (hlogGamma_int : Integrable (fun eps : ℝ ↦ Real.log (Real.Gamma eps)) μ)
    {eta : ℝ} (heta : 0 < eta) :
    let epsHat := ∫ eps : ℝ, eps ∂μ
    0 < epsHat ∧
      ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ →
        Real.exp (∫ eps : ℝ, Real.log (fnPriorGamma γ eps eta) ∂μ) =
          C * gammaPDFReal epsHat eta γ := by
  intro epsHat
  have hepsHat_pos : 0 < epsHat := by
    dsimp only [epsHat]
    rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) heps_int]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun eps : ℝ ↦ eps) := fun x hx ↦
      (show (0 : ℝ) < x from hx).ne'
    have hmeas1 : μ (Set.Ioi (0 : ℝ)) = 1 := by
      have hc : μ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
        rw [ae_iff] at hpos
        simpa [Set.compl_def] using hpos
      have hu := measure_add_measure_compl (μ := μ) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      rw [hc, add_zero, measure_univ] at hu
      exact hu
    exact lt_of_lt_of_le zero_lt_one (hmeas1 ▸ measure_mono hsub)
  refine ⟨hepsHat_pos,
    Real.Gamma epsHat * Real.exp (-(∫ eps : ℝ, Real.log (Real.Gamma eps) ∂μ)),
    mul_pos (Real.Gamma_pos_of_pos hepsHat_pos) (Real.exp_pos _), fun γ hγ ↦ ?_⟩
  have hae : (fun eps : ℝ ↦ Real.log (fnPriorGamma γ eps eta)) =ᵐ[μ]
      fun eps : ℝ ↦ ((Real.log eta + Real.log γ) * eps - Real.log (Real.Gamma eps)) -
        (Real.log γ + eta * γ) := by
    filter_upwards [hpos] with eps heps
    have hc_pos : 0 < eta ^ eps / Real.Gamma eps :=
      div_pos (Real.rpow_pos_of_pos heta _) (Real.Gamma_pos_of_pos heps)
    rw [fnPriorGamma_def, gammaPDFReal_eq hγ,
      Real.log_mul (mul_pos hc_pos (Real.rpow_pos_of_pos hγ _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hγ _).ne',
      Real.log_div (Real.rpow_pos_of_pos heta _).ne' (Real.Gamma_pos_of_pos heps).ne',
      Real.log_rpow heta, Real.log_rpow hγ, Real.log_exp]
    ring
  rw [integral_congr_ae hae,
    integral_sub
      (f := fun eps ↦ (Real.log eta + Real.log γ) * eps - Real.log (Real.Gamma eps))
      (g := fun _ ↦ Real.log γ + eta * γ)
      ((heps_int.const_mul _).sub hlogGamma_int) (integrable_const _),
    integral_sub (f := fun eps ↦ (Real.log eta + Real.log γ) * eps)
      (g := fun eps ↦ Real.log (Real.Gamma eps))
      (heps_int.const_mul _) hlogGamma_int,
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  rw [gammaPDFReal_eq hγ]
  have hexp_eta : eta ^ epsHat = Real.exp (epsHat * Real.log eta) := by
    rw [Real.rpow_def_of_pos heta, mul_comm]
  have hexp_gam : γ ^ (epsHat - 1) = Real.exp ((epsHat - 1) * Real.log γ) := by
    rw [Real.rpow_def_of_pos hγ, mul_comm]
  rw [hexp_eta, hexp_gam]
  have hGammaNe : Real.Gamma epsHat ≠ 0 := (Real.Gamma_pos_of_pos hepsHat_pos).ne'
  have hprod : (Real.Gamma epsHat * Real.exp (-∫ eps : ℝ, Real.log (Real.Gamma eps) ∂μ)) *
      (Real.exp (epsHat * Real.log eta) / Real.Gamma epsHat *
        Real.exp ((epsHat - 1) * Real.log γ) * Real.exp (-(eta * γ))) =
      Real.exp (-∫ eps : ℝ, Real.log (Real.Gamma eps) ∂μ) *
        Real.exp (epsHat * Real.log eta) *
        Real.exp ((epsHat - 1) * Real.log γ) *
        Real.exp (-(eta * γ)) := by
    field_simp
  rw [hprod, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  dsimp only [epsHat]
  ring

/-- Concrete instantiation of `mf_fgamma_to_gamma_eq` (`\eqref{FN_gamma_B}`) on
`TauCeti.Probability.uniformMeasure a b` (`0 < a < b`), yielding $\hat{\epsilon} = (a + b) / 2$
with all integrability hypotheses discharged unconditionally. -/
theorem mf_fgamma_to_gamma_uniform_eq {a b eta : ℝ}
    (ha : 0 < a) (hab : a < b) (heta : 0 < eta) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ →
      Real.exp (∫ eps : ℝ, Real.log (fnPriorGamma γ eps eta)
          ∂TauCeti.Probability.uniformMeasure a b) =
        C * gammaPDFReal ((a + b) / 2) eta γ := by
  let μ := TauCeti.Probability.uniformMeasure a b
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hpos : ∀ᵐ eps ∂μ, 0 < eps := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := a) (b := b)] with eps heps
    exact lt_trans ha heps.1
  have heps_int : Integrable (fun eps : ℝ ↦ eps) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      ((continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self)
  have hcont_Gamma : ContinuousOn Real.Gamma (Set.Icc a b) := by
    have hinv : ContinuousOn (fun eps : ℝ ↦ ((Real.Gamma eps)⁻¹)⁻¹) (Set.Icc a b) :=
      Real.continuous_inv_Gamma.continuousOn.inv₀ fun eps heps ↦
        inv_ne_zero (Real.Gamma_pos_of_pos (lt_of_lt_of_le ha heps.1)).ne'
    simpa only [inv_inv] using hinv
  have hcont_logGamma : ContinuousOn (fun eps : ℝ ↦ Real.log (Real.Gamma eps)) (Set.Icc a b) :=
    hcont_Gamma.log fun eps heps ↦ (Real.Gamma_pos_of_pos (lt_of_lt_of_le ha heps.1)).ne'
  have hlogGamma_int : Integrable (fun eps : ℝ ↦ Real.log (Real.Gamma eps)) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      ((hcont_logGamma.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self)
  obtain ⟨_, C, hC, hEq⟩ := mf_fgamma_to_gamma_eq μ hpos heps_int hlogGamma_int heta
  rw [TauCeti.Probability.integral_id_uniformMeasure hab] at hEq
  exact ⟨C, hC, hEq⟩

/-! ### 3. Observation-Node Backward MF Message, Pass-Through `\eqref{Z_F}`, and `\eqref{B_Lambda}`
-/

/-- Closed-form mean-field backward message from observation factor node $f^{m,k}_{y(l)}$ to
noiseless signal variable node $z^{m,k}_l$ under `gammaMeasure a r` (`WCL.tex`, Section III-C.4,
lines 388–393). -/
theorem mf_fy_to_z_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y z : ℂ) :
    Real.exp (∫ lam : ℝ, Real.log (fnObs y z lam) ∂ProbabilityTheory.gammaMeasure a r) =
      (Real.exp (∫ lam : ℝ, Real.log lam ∂ProbabilityTheory.gammaMeasure a r) / (a / r)) *
        cnormalPDF y (a / r)⁻¹ z := by
  have hae : (fun lam : ℝ ↦ Real.log (fnObs y z lam)) =ᵐ[ProbabilityTheory.gammaMeasure a r]
      fun lam : ℝ ↦ Real.log (fnPriorH (z - y) lam) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with lam hlam
    have hlamInv : 0 < lam⁻¹ := inv_pos.mpr hlam
    rw [fnObs_def, fnPriorH_def, cnormalPDF_eq hlamInv y, cnormalPDF_eq hlamInv (z - y)]
    have hns : Complex.normSq (y - z) = Complex.normSq (z - y - 0) := by
      simp only [sub_zero, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    rw [hns]
  rw [integral_congr_ae hae, mf_fh_to_h_eq ha hr (z - y)]
  have harInv : 0 < (a / r)⁻¹ := inv_pos.mpr (div_pos ha hr)
  rw [cnormalPDF_eq harInv (z - y), cnormalPDF_eq harInv z, sub_zero]

/-- Proportionality form of $I^t_{f^{m,k}_{y(l)} \to z^{m,k}_l}(z^{m,k}_l) \propto
\mathcal{CN}(z^{m,k}_l; y^m_k(l), \hat{\lambda}_k^{-1})$ (`WCL.tex`, Section III-C.4, lines
388–393). -/
theorem mf_fy_to_z_proportional {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      Real.exp (∫ lam : ℝ, Real.log (fnObs y z lam) ∂ProbabilityTheory.gammaMeasure a r) =
        C * cnormalPDF y (a / r)⁻¹ z :=
  ⟨Real.exp (∫ lam : ℝ, Real.log lam ∂ProbabilityTheory.gammaMeasure a r) / (a / r),
    div_pos (Real.exp_pos _) (div_pos ha hr), mf_fy_to_z_eq ha hr y⟩

/-- Unnormalized power-exponential identity for the noise-precision belief $b^t(\lambda_k)$ across
$M$ antennas and $L_p$ pilot symbols (Eq. `\eqref{B_Lambda}`, lines 423–428 of `WCL.tex`). -/
theorem belief_lam_unnorm_eq {M L_p : ℕ}
    (y muZ : Fin M → Fin L_p → ℂ) {vZ : Fin M → Fin L_p → ℝ} (hv : ∀ m l, 0 < vZ m l)
    {lam : ℝ} (hlam : 0 < lam) :
    fnLambda lam *
        (∏ m : Fin M, ∏ l : Fin L_p,
          Real.exp (∫ z : ℂ, cnormalPDF (muZ m l) (vZ m l) z * Real.log (fnObs (y m l) z lam))) =
      (1 / Real.pi ^ (M * L_p)) *
        (lam ^ (((M * L_p : ℕ) : ℝ) - 1) *
          Real.exp
            (-lam * ∑ m : Fin M, ∑ l : Fin L_p, (Complex.normSq (y m l - muZ m l) + vZ m l))) := by
  have hinner : ∀ m : Fin M,
      (∏ l : Fin L_p,
        Real.exp (∫ z : ℂ, cnormalPDF (muZ m l) (vZ m l) z * Real.log (fnObs (y m l) z lam))) =
      (lam ^ L_p / Real.pi ^ L_p) *
        Real.exp (-lam * ∑ l : Fin L_p, (Complex.normSq (y m l - muZ m l) + vZ m l)) := by
    intro m
    simp_rw [mf_fy_to_lam_eq (y m _) (muZ m _) (hv m _) hlam]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_div_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum]
  simp_rw [hinner]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_div_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← pow_mul, mul_comm L_p M, ← Finset.mul_sum, fnLambda_def]
  have hpow : lam⁻¹ * lam ^ (M * L_p) = lam ^ (((M * L_p : ℕ) : ℝ) - 1) := by
    rw [← Real.rpow_neg_one lam, ← Real.rpow_natCast lam (M * L_p), ← Real.rpow_add hlam]
    congr 1
    ring
  calc
    lam⁻¹ * ((lam ^ (M * L_p) / Real.pi ^ (M * L_p)) *
        Real.exp (-lam * ∑ m : Fin M, ∑ l : Fin L_p,
          (Complex.normSq (y m l - muZ m l) + vZ m l))) =
      (1 / Real.pi ^ (M * L_p)) * ((lam⁻¹ * lam ^ (M * L_p)) *
        Real.exp (-lam * ∑ m : Fin M, ∑ l : Fin L_p,
          (Complex.normSq (y m l - muZ m l) + vZ m l))) := by ring
    _ = (1 / Real.pi ^ (M * L_p)) *
        (lam ^ (((M * L_p : ℕ) : ℝ) - 1) *
          Real.exp (-lam * ∑ m : Fin M, ∑ l : Fin L_p,
            (Complex.normSq (y m l - muZ m l) + vZ m l))) := by rw [hpow]

/-- Normalized Gamma density factorization for the noise-precision belief $b^t(\lambda_k)$ for
`0 < M` and `0 < L_p` (Eq. `\eqref{B_Lambda}`, lines 423–428 of `WCL.tex`). -/
theorem belief_lam_factorization_eq {M L_p : ℕ} (hM : 0 < M) (hL : 0 < L_p)
    (y muZ : Fin M → Fin L_p → ℂ) {vZ : Fin M → Fin L_p → ℝ} (hv : ∀ m l, 0 < vZ m l) :
    let shape := ((M * L_p : ℕ) : ℝ)
    let rate := ∑ m : Fin M, ∑ l : Fin L_p, (Complex.normSq (y m l - muZ m l) + vZ m l)
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam →
      fnLambda lam *
        (∏ m : Fin M, ∏ l : Fin L_p,
          Real.exp (∫ z : ℂ, cnormalPDF (muZ m l) (vZ m l) z * Real.log (fnObs (y m l) z lam))) =
        C * gammaPDFReal shape rate lam := by
  intro shape rate
  have hshape : 0 < shape := Nat.cast_pos.mpr (Nat.mul_pos hM hL)
  have hrate : 0 < rate := by
    refine Finset.sum_pos' (fun m _ ↦ Finset.sum_nonneg fun l _ ↦ ?_)
      ⟨⟨0, hM⟩, Finset.mem_univ _, Finset.sum_pos' (fun l _ ↦ ?_)
        ⟨⟨0, hL⟩, Finset.mem_univ _, ?_⟩⟩
    · exact add_nonneg (Complex.normSq_nonneg _) (hv m l).le
    · exact add_nonneg (Complex.normSq_nonneg _) (hv ⟨0, hM⟩ l).le
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (hv ⟨0, hM⟩ ⟨0, hL⟩)
  have hc : 0 < rate ^ shape / Real.Gamma shape :=
    div_pos (Real.rpow_pos_of_pos hrate _) (Real.Gamma_pos_of_pos hshape)
  refine ⟨1 / (Real.pi ^ (M * L_p) * (rate ^ shape / Real.Gamma shape)),
    by positivity, fun lam hlam ↦ ?_⟩
  have hunnorm : fnLambda lam *
      (∏ m : Fin M, ∏ l : Fin L_p,
        Real.exp (∫ z : ℂ, cnormalPDF (muZ m l) (vZ m l) z * Real.log (fnObs (y m l) z lam))) =
      (1 / Real.pi ^ (M * L_p)) *
        (lam ^ (shape - 1) * Real.exp (-(rate * lam))) := by
    have h0 := belief_lam_unnorm_eq y muZ hv hlam
    have hexp_comm : -lam * rate = -(rate * lam) := by ring
    dsimp only [shape, rate] at hexp_comm ⊢
    rwa [hexp_comm] at h0
  rw [hunnorm, gammaPDFReal_eq hlam]
  have hrpow0 : rate ^ shape ≠ 0 := (Real.rpow_pos_of_pos hrate _).ne'
  have hgam0 : Real.Gamma shape ≠ 0 := (Real.Gamma_pos_of_pos hshape).ne'
  have hpi : Real.pi ^ (M * L_p) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  field_simp

end Papers.arxiv_2305_09954
