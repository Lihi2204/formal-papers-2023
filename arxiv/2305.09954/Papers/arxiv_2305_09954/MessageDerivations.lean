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

public import Papers.arxiv_2305_09954.FactorGraph
public import Papers.arxiv_2305_09954.MessageRules

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Analytical Message Factorizations and Mean-Field Derivations (`arXiv:2305.09954`)

Formalizes the exact Gaussian product and cavity factorizations, mean-field exponential-log
message integrals, Gamma posterior expectation updates, and Jensen-inequality nonnegativity of the
empirical shape parameter $\hat{\epsilon}$ from Section III-C of Zhaoji Zhang, Yuhao Chi, Qinghua
Guo, Ying Li, Guanghui Song, and Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver
Design with Partially Uni-Directional Message Passing and Interference Suppression Analysis"*,
`arXiv:2305.09954v1` (`WCL.tex`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2305_09954.cnormalPDF_prod_prior_eq`: exact Gaussian factorization of the
  marginal channel belief $b^t(h^m_k)$ with parameters `beliefHVar`/`beliefHMean` from
  `MessageRules.lean` (Eq. `\eqref{belief}`, `\eqref{belief_muv}`).
* `Papers.arxiv_2305_09954.cavityFinsetVar_pos`,
  `Papers.arxiv_2305_09954.cnormalPDF_cavity_finset_eq`,
  `Papers.arxiv_2305_09954.cnormalPDF_bwd_self_cavity_eq`,
  `Papers.arxiv_2305_09954.cnormalPDF_bwd_dir_cavity_lt_eq`,
  `Papers.arxiv_2305_09954.cnormalPDF_bwd_dir_cavity_gt_eq`,
  `Papers.arxiv_2305_09954.bwdHToDeltaVar_pos`,
  `Papers.arxiv_2305_09954.cnormalPDF_bwd_cavity_eq`: strict positivity of the cavity variance
  and exact Gaussian cavity factorizations for single-index (`\eqref{VN_h_B1}`), directional
  two-symbol (`\eqref{VN_h_B2}`), unified three-symbol (`\eqref{VN_h_B3}`, repaired
  `\eqref{VN_h_B3_muv}`), and arbitrary subset exclusion windows.
* `Papers.arxiv_2305_09954.beliefZVar_pos`, `Papers.arxiv_2305_09954.cnormalPDF_beliefZ_eq`:
  strict positivity of `beliefZVar` and Gaussian belief factorization at $z^{m,k}_l$
  (Eq. `\eqref{beliefZ}`, `\eqref{beliefZ_muv}`).
* `Papers.arxiv_2305_09954.mf_fh_to_gamma_eq`,
  `Papers.arxiv_2305_09954.integral_id_belief_gamma_eq`: mean-field exponential-log forward
  message from $f^{m,k}_h$ to $\gamma_k$ (Eq. `\eqref{FN_fh_F}`) and Gamma posterior mean
  (Eq. `\eqref{Gam_up}`).
* `Papers.arxiv_2305_09954.epsHatUpdate_log_diff_nonneg`,
  `Papers.arxiv_2305_09954.epsHatUpdate_log_diff_eq_zero_iff`,
  `Papers.arxiv_2305_09954.epsHatUpdate_eq_zero_of_const`,
  `Papers.arxiv_2305_09954.epsHatUpdate_pos_of_ne`: Jensen-inequality nonnegativity of the
  radicand in $\hat{\epsilon}$ (`\eqref{eps_up}`), vanishing iff $\hat{\gamma}$ is constant, and
  strict positivity whenever two entries of $\hat{\gamma}$ differ (`beliefHVar_pos` and
  `epsHatUpdate_nonneg` are exported from `MessageRules.lean`).
* `Papers.arxiv_2305_09954.mf_fy_to_lam_eq`,
  `Papers.arxiv_2305_09954.integral_id_belief_lam_eq`: repaired mean-field exponential-log
  forward message from $f^{m,k}_{y(l)}$ to $\lambda_k$ and Gamma posterior mean
  (Eq. `\eqref{E_Lambda}`).
* `Papers.arxiv_2305_09954.messageDerivations_concrete_witness`: unconditional concrete witness
  exercising the Gaussian belief, cavity, mean-field, Gamma posterior mean, and empirical shape
  theorems on non-degenerate parameters.

## Source correspondence

* `WCL.tex` (`arXiv:2305.09954v1`):
  * Section III-C.2 (lines 291–333, Eq. `\eqref{belief}`, `\eqref{belief_muv}`, `\eqref{VN_h_B1}`,
    `\eqref{VN_h_B2}`, `\eqref{VN_h_B3}`, `\eqref{VN_h_B3_muv}`): `cnormalPDF_prod_prior_eq`,
    `cavityFinsetVar_pos`, `cnormalPDF_cavity_finset_eq`, `cnormalPDF_bwd_self_cavity_eq`,
    `cnormalPDF_bwd_dir_cavity_lt_eq`, `cnormalPDF_bwd_dir_cavity_gt_eq`, `bwdHToDeltaVar_pos`,
    `cnormalPDF_bwd_cavity_eq`.
  * Section III-C.3 (lines 334–386, Eq. `\eqref{FN_fh_F}`, `\eqref{Gam_up}`, `\eqref{eps_up}`):
    `mf_fh_to_gamma_eq`, `integral_id_belief_gamma_eq`, `epsHatUpdate_log_diff_nonneg`,
    `epsHatUpdate_log_diff_eq_zero_iff`, `epsHatUpdate_eq_zero_of_const`,
    `epsHatUpdate_pos_of_ne`.
  * Section III-C.4 (lines 400–432, Eq. `\eqref{beliefZ}`, `\eqref{beliefZ_muv}`,
    `\eqref{B_Lambda}`, `\eqref{E_Lambda}`): `beliefZVar_pos`, `cnormalPDF_beliefZ_eq`,
    `mf_fy_to_lam_eq`, `integral_id_belief_lam_eq`.

## Formalization Notes

See `Papers/arxiv_2305_09954/Errata.lean` for the repaired backward cavity mean
(`\eqref{VN_h_B3_muv}`, line 330) and the repaired mean-field forward message at
$f^{m,k}_{y(l)}$ (line 419).
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

private lemma mpNormSq_sub_expand (h μ : ℂ) :
    Complex.normSq (h - μ) =
      Complex.normSq h - 2 * (h.re * μ.re + h.im * μ.im) + Complex.normSq μ := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private lemma mpSum_neg_normSq_div {ι : Type*} (S : Finset ι)
    (h : ℂ) (μ : ι → ℂ) (v : ι → ℝ) :
    (∑ ζ ∈ S, -Complex.normSq (h - μ ζ) / v ζ) =
      -(Complex.normSq h * ∑ ζ ∈ S, (v ζ)⁻¹) +
        2 * (h.re * ∑ ζ ∈ S, (μ ζ).re / v ζ + h.im * ∑ ζ ∈ S, (μ ζ).im / v ζ) -
        ∑ ζ ∈ S, Complex.normSq (μ ζ) / v ζ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.sum_insert ha, Finset.sum_insert ha, mpNormSq_sub_expand]
    ring

private lemma cnormalPDF_eq_const_mul_of_exp (f : ℂ → ℝ) (A B : ℝ) (hA : 0 < A)
    (μ : ℂ) {v : ℝ} (hv : 0 < v)
    (hf : ∀ h : ℂ, f h = A * Real.exp (B + (-Complex.normSq (h - μ) / v))) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ, f h = C * cnormalPDF μ v h := by
  refine ⟨A * (Real.pi * v) * Real.exp B, by positivity, fun h ↦ ?_⟩
  rw [hf h, cnormalPDF_eq hv h, Real.exp_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hv0 : v ≠ 0 := hv.ne'
  field_simp

/-- Exact Gaussian factorization of the marginal channel belief $b^t(h^m_k)$ as the product of the
channel prior potential `fnPriorH` and the $L_p$ incoming forward messages from
$f^{m,k}_{\delta(l)}$ (Eq. `\eqref{belief}`). -/
theorem cnormalPDF_prod_prior_eq {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    (muFwd : Fin L_p → ℂ) {vFwd : Fin L_p → ℝ} (hv : ∀ l, 0 < vFwd l) :
    let vH := beliefHVar vFwd gammaHat
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
      fnPriorH h gammaHat * ∏ l : Fin L_p, cnormalPDF (muFwd l) (vFwd l) h =
        C * cnormalPDF (beliefHMean vH muFwd vFwd) vH h := by
  intro vH
  set muH := beliefHMean vH muFwd vFwd
  have hvH : 0 < vH := beliefHVar_pos hgamma hv
  have hgamInv : 0 < gammaHat⁻¹ := inv_pos.mpr hgamma
  have hprodPos : 0 < ∏ l : Fin L_p, (Real.pi * vFwd l) :=
    Finset.prod_pos fun l _ ↦ mul_pos Real.pi_pos (hv l)
  set A : ℝ := ((Real.pi * gammaHat⁻¹) * ∏ l : Fin L_p, (Real.pi * vFwd l))⁻¹
  set B : ℝ := Complex.normSq muH / vH - ∑ l : Fin L_p, Complex.normSq (muFwd l) / vFwd l
  refine cnormalPDF_eq_const_mul_of_exp _ A B (by positivity) muH hvH fun h ↦ ?_
  rw [fnPriorH_def, cnormalPDF_eq hgamInv h]
  have hprodEq : (∏ l : Fin L_p, cnormalPDF (muFwd l) (vFwd l) h) =
      Real.exp (∑ l : Fin L_p, -Complex.normSq (h - muFwd l) / vFwd l) /
        ∏ l : Fin L_p, (Real.pi * vFwd l) := by
    rw [Finset.prod_congr rfl (fun l _ ↦ cnormalPDF_eq (hv l) h),
      Finset.prod_div_distrib, ← Real.exp_sum]
  rw [hprodEq]
  have hvHInv : vH⁻¹ = ∑ l : Fin L_p, (vFwd l)⁻¹ + gammaHat := by
    dsimp only [vH]
    rw [beliefHVar_def, inv_inv]
  have hmuHDiv : muH / (vH : ℂ) = ∑ l : Fin L_p, muFwd l / (vFwd l : ℂ) := by
    dsimp only [muH]
    rw [beliefHMean_def, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hvH.ne')]
  have hre : ∑ l : Fin L_p, (muFwd l).re / vFwd l = muH.re / vH := by
    have h0 := congrArg Complex.re hmuHDiv
    simp only [Complex.div_ofReal_re, Complex.re_sum] at h0
    exact h0.symm
  have him : ∑ l : Fin L_p, (muFwd l).im / vFwd l = muH.im / vH := by
    have h0 := congrArg Complex.im hmuHDiv
    simp only [Complex.div_ofReal_im, Complex.im_sum] at h0
    exact h0.symm
  have hexp : -Complex.normSq (h - 0) / gammaHat⁻¹ +
      ∑ l : Fin L_p, -Complex.normSq (h - muFwd l) / vFwd l =
      B + (-Complex.normSq (h - muH) / vH) := by
    rw [mpSum_neg_normSq_div, hre, him, mpNormSq_sub_expand h muH]
    simp only [sub_zero, B, div_eq_mul_inv, inv_inv]
    rw [hvHInv]
    ring
  calc
    (Real.exp (-Complex.normSq (h - 0) / gammaHat⁻¹) / (Real.pi * gammaHat⁻¹)) *
        (Real.exp (∑ l : Fin L_p, -Complex.normSq (h - muFwd l) / vFwd l) /
          ∏ l : Fin L_p, (Real.pi * vFwd l)) =
      A * (Real.exp (-Complex.normSq (h - 0) / gammaHat⁻¹) *
        Real.exp (∑ l : Fin L_p, -Complex.normSq (h - muFwd l) / vFwd l)) := by
      dsimp only [A]
      ring
    _ = A * Real.exp (B + (-Complex.normSq (h - muH) / vH)) := by
      rw [← Real.exp_add, hexp]

/-- Strict positivity of `cavityFinsetVar` for any exclusion subset `S : Finset (Fin L_p)`. -/
theorem cavityFinsetVar_pos {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    {vFwd : Fin L_p → ℝ} (hv : ∀ ζ, 0 < vFwd ζ) (S : Finset (Fin L_p)) :
    0 < cavityFinsetVar (beliefHVar vFwd gammaHat) vFwd S := by
  rw [cavityFinsetVar_def, beliefHVar_def, inv_inv]
  have hle : ∑ ζ ∈ S, (vFwd ζ)⁻¹ ≤ ∑ ζ : Fin L_p, (vFwd ζ)⁻¹ :=
    Finset.sum_le_univ_sum_of_nonneg fun ζ ↦ inv_nonneg.mpr (hv ζ).le
  exact inv_pos.mpr (by linarith)

/-- Exact Gaussian cavity factorization for any exclusion subset `S : Finset (Fin L_p)` of incoming
forward messages at variable node $h^m_k$. -/
theorem cnormalPDF_cavity_finset_eq {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    (muFwd : Fin L_p → ℂ) {vFwd : Fin L_p → ℝ} (hv : ∀ ζ, 0 < vFwd ζ)
    (S : Finset (Fin L_p)) :
    let vH := beliefHVar vFwd gammaHat
    let muH := beliefHMean vH muFwd vFwd
    let vCav := cavityFinsetVar vH vFwd S
    let muCav := cavityFinsetMean vCav vH muH muFwd vFwd S
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
      cnormalPDF muH vH h / (∏ ζ ∈ S, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
        C * cnormalPDF muCav vCav h := by
  intro vH muH vCav muCav
  have hvH : 0 < vH := beliefHVar_pos hgamma hv
  have hvCav : 0 < vCav := cavityFinsetVar_pos hgamma hv S
  have hprodPos : 0 < ∏ ζ ∈ S, (Real.pi * vFwd ζ) :=
    Finset.prod_pos fun ζ _ ↦ mul_pos Real.pi_pos (hv ζ)
  set A : ℝ := (∏ ζ ∈ S, (Real.pi * vFwd ζ)) / (Real.pi * vH)
  set B : ℝ := Complex.normSq muCav / vCav - Complex.normSq muH / vH +
    ∑ ζ ∈ S, Complex.normSq (muFwd ζ) / vFwd ζ
  refine cnormalPDF_eq_const_mul_of_exp _ A B (by positivity) muCav hvCav fun h ↦ ?_
  rw [cnormalPDF_eq hvH h]
  have hprodEq : (∏ ζ ∈ S, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
      Real.exp (∑ ζ ∈ S, -Complex.normSq (h - muFwd ζ) / vFwd ζ) /
        ∏ ζ ∈ S, (Real.pi * vFwd ζ) := by
    rw [Finset.prod_congr rfl (fun ζ _ ↦ cnormalPDF_eq (hv ζ) h),
      Finset.prod_div_distrib, ← Real.exp_sum]
  rw [hprodEq]
  have hsumInv : ∑ ζ ∈ S, (vFwd ζ)⁻¹ = vH⁻¹ - vCav⁻¹ := by
    have hvcav : vCav⁻¹ = vH⁻¹ - ∑ ζ ∈ S, (vFwd ζ)⁻¹ := by
      dsimp only [vCav]
      rw [cavityFinsetVar_def, inv_inv]
    linarith
  have hmuCavDiv : muCav / (vCav : ℂ) =
      muH / (vH : ℂ) - ∑ ζ ∈ S, muFwd ζ / (vFwd ζ : ℂ) := by
    dsimp only [muCav]
    rw [cavityFinsetMean_def, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hvCav.ne')]
  have hre : ∑ ζ ∈ S, (muFwd ζ).re / vFwd ζ =
      muH.re / vH - muCav.re / vCav := by
    have h0 := congrArg Complex.re hmuCavDiv
    simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.re_sum] at h0
    linarith
  have him : ∑ ζ ∈ S, (muFwd ζ).im / vFwd ζ =
      muH.im / vH - muCav.im / vCav := by
    have h0 := congrArg Complex.im hmuCavDiv
    simp only [Complex.div_ofReal_im, Complex.sub_im, Complex.im_sum] at h0
    linarith
  have hexp : -Complex.normSq (h - muH) / vH -
      ∑ ζ ∈ S, -Complex.normSq (h - muFwd ζ) / vFwd ζ =
      B + (-Complex.normSq (h - muCav) / vCav) := by
    rw [mpSum_neg_normSq_div, hsumInv, hre, him, mpNormSq_sub_expand h muH,
      mpNormSq_sub_expand h muCav]
    simp only [B, div_eq_mul_inv]
    ring
  calc
    (Real.exp (-Complex.normSq (h - muH) / vH) / (Real.pi * vH)) /
        (Real.exp (∑ ζ ∈ S, -Complex.normSq (h - muFwd ζ) / vFwd ζ) /
          ∏ ζ ∈ S, (Real.pi * vFwd ζ)) =
      A * (Real.exp (-Complex.normSq (h - muH) / vH) /
        Real.exp (∑ ζ ∈ S, -Complex.normSq (h - muFwd ζ) / vFwd ζ)) := by
      dsimp only [A]
      field_simp
    _ = A * Real.exp (B + (-Complex.normSq (h - muCav) / vCav)) := by
      rw [← Real.exp_sub, hexp]

/-- Exact Gaussian cavity factorization for the same-filter backward message
$I^t_{h^m_k \to f^{m,k}_{\delta(l)}}(h^m_k) \propto b^t(h^m_k) /
I^t_{f^{m,k}_{\delta(l)} \to h^m_k}$ (Eq. `\eqref{VN_h_B1}`). -/
theorem cnormalPDF_bwd_self_cavity_eq {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    (muFwd : Fin L_p → ℂ) {vFwd : Fin L_p → ℝ} (hv : ∀ ζ, 0 < vFwd ζ) (l : Fin L_p) :
    let vH := beliefHVar vFwd gammaHat
    let muH := beliefHMean vH muFwd vFwd
    let vCav := cavityFinsetVar vH vFwd {l}
    let muCav := cavityFinsetMean vCav vH muH muFwd vFwd {l}
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
      cnormalPDF muH vH h / cnormalPDF (muFwd l) (vFwd l) h =
        C * cnormalPDF muCav vCav h := by
  simpa using cnormalPDF_cavity_finset_eq hgamma muFwd hv {l}

/-- Exact Gaussian cavity factorization for the earlier-user directional backward message
$I^t_{h^m_k \to f^{m,k'}_{\delta(l)}}(h^m_k)$ ($k' < k$) excluding `bwdHalfExclWindowLt L_p l`
(Eq. `\eqref{VN_h_B2}`). -/
theorem cnormalPDF_bwd_dir_cavity_lt_eq {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    (muFwd : Fin L_p → ℂ) {vFwd : Fin L_p → ℝ} (hv : ∀ ζ, 0 < vFwd ζ) (l : Fin L_p) :
    let vH := beliefHVar vFwd gammaHat
    let muH := beliefHMean vH muFwd vFwd
    let S := bwdHalfExclWindowLt L_p l
    let vCav := cavityFinsetVar vH vFwd S
    let muCav := cavityFinsetMean vCav vH muH muFwd vFwd S
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
      cnormalPDF muH vH h / (∏ ζ ∈ S, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
        C * cnormalPDF muCav vCav h :=
  cnormalPDF_cavity_finset_eq hgamma muFwd hv (bwdHalfExclWindowLt L_p l)

/-- Exact Gaussian cavity factorization for the later-user directional backward message
$I^t_{h^m_k \to f^{m,k'}_{\delta(l)}}(h^m_k)$ ($k' > k$) excluding `bwdHalfExclWindowGt L_p l`
(Eq. `\eqref{VN_h_B2}`). -/
theorem cnormalPDF_bwd_dir_cavity_gt_eq {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    (muFwd : Fin L_p → ℂ) {vFwd : Fin L_p → ℝ} (hv : ∀ ζ, 0 < vFwd ζ) (l : Fin L_p) :
    let vH := beliefHVar vFwd gammaHat
    let muH := beliefHMean vH muFwd vFwd
    let S := bwdHalfExclWindowGt L_p l
    let vCav := cavityFinsetVar vH vFwd S
    let muCav := cavityFinsetMean vCav vH muH muFwd vFwd S
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
      cnormalPDF muH vH h / (∏ ζ ∈ S, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
        C * cnormalPDF muCav vCav h :=
  cnormalPDF_cavity_finset_eq hgamma muFwd hv (bwdHalfExclWindowGt L_p l)

/-- Strict positivity of the backward cavity variance `bwdHToDeltaVar` for every pilot index
`l : Fin L_p`, including boundary indices `l = 0` and `l = L_p - 1`. -/
theorem bwdHToDeltaVar_pos {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    {vFwd : Fin L_p → ℝ} (hv : ∀ ζ, 0 < vFwd ζ) (l : Fin L_p) :
    0 < bwdHToDeltaVar (beliefHVar vFwd gammaHat) vFwd l :=
  cavityFinsetVar_pos hgamma hv (pudExclWindow L_p l)

/-- Exact Gaussian cavity factorization for the backward message from channel variable node
$h^m_k$ to equality factor node $f^{m,k'}_{\delta(l)}$, valid for all pilot indices `l : Fin L_p`
including boundary indices `l = 0` and `l = L_p - 1` (Eq. `\eqref{VN_h_B3}`). -/
theorem cnormalPDF_bwd_cavity_eq {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    (muFwd : Fin L_p → ℂ) {vFwd : Fin L_p → ℝ} (hv : ∀ ζ, 0 < vFwd ζ) (l : Fin L_p) :
    let vH := beliefHVar vFwd gammaHat
    let muH := beliefHMean vH muFwd vFwd
    let vBwd := bwdHToDeltaVar vH vFwd l
    let muBwd := bwdHToDeltaMean vBwd vH muH muFwd vFwd l
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
      cnormalPDF muH vH h /
        (∏ ζ ∈ pudExclWindow L_p l, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
      C * cnormalPDF muBwd vBwd h :=
  cnormalPDF_cavity_finset_eq hgamma muFwd hv (pudExclWindow L_p l)

/-- Strict positivity of the marginal output belief variance `beliefZVar` under positive incoming
variance and positive noise precision (Eq. `\eqref{beliefZ_muv}`). -/
theorem beliefZVar_pos {vDeltaToZ lamHat : ℝ} (hv : 0 < vDeltaToZ) (hlam : 0 < lamHat) :
    0 < beliefZVar vDeltaToZ lamHat := by
  rw [beliefZVar_def]
  exact inv_pos.mpr (add_pos (inv_pos.mpr hv) hlam)

/-- Exact Gaussian factorization of the marginal belief $b^t(z^{m,k}_l)$ as the product of the
observation potential `fnObs` and the incoming message from $f^{m,k}_{\delta(l)}$
(Eq. `\eqref{beliefZ}`, `\eqref{beliefZ_muv}`). -/
theorem cnormalPDF_beliefZ_eq (y : ℂ) {lamHat : ℝ} (hlam : 0 < lamHat)
    (muDeltaToZ : ℂ) {vDeltaToZ : ℝ} (hv : 0 < vDeltaToZ) :
    let vZ := beliefZVar vDeltaToZ lamHat
    let muZ := beliefZMean vZ y lamHat (muDeltaToZ, vDeltaToZ)
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      fnObs y z lamHat * cnormalPDF muDeltaToZ vDeltaToZ z = C * cnormalPDF muZ vZ z := by
  intro vZ muZ
  have hvZ : 0 < vZ := beliefZVar_pos hv hlam
  have hlamInv : 0 < lamHat⁻¹ := inv_pos.mpr hlam
  set A : ℝ := ((Real.pi * lamHat⁻¹) * (Real.pi * vDeltaToZ))⁻¹
  set B : ℝ := Complex.normSq muZ / vZ - Complex.normSq y * lamHat -
    Complex.normSq muDeltaToZ / vDeltaToZ
  refine cnormalPDF_eq_const_mul_of_exp _ A B (by positivity) muZ hvZ fun z ↦ ?_
  rw [fnObs_def, cnormalPDF_eq hlamInv y, cnormalPDF_eq hv z]
  have hvZInv : vZ⁻¹ = vDeltaToZ⁻¹ + lamHat := by
    dsimp only [vZ]
    rw [beliefZVar_def, inv_inv]
  have hmuZDiv : muZ / (vZ : ℂ) = y * (lamHat : ℂ) + muDeltaToZ / (vDeltaToZ : ℂ) := by
    dsimp only [muZ]
    rw [beliefZMean_def, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hvZ.ne')]
  have hre : muZ.re / vZ = y.re * lamHat + muDeltaToZ.re / vDeltaToZ := by
    have h0 := congrArg Complex.re hmuZDiv
    simp only [Complex.div_ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at h0
    exact h0
  have him : muZ.im / vZ = y.im * lamHat + muDeltaToZ.im / vDeltaToZ := by
    have h0 := congrArg Complex.im hmuZDiv
    simp only [Complex.div_ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add] at h0
    exact h0
  have hnsRev : Complex.normSq (y - z) = Complex.normSq (z - y) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hexp : -Complex.normSq (y - z) / lamHat⁻¹ + -Complex.normSq (z - muDeltaToZ) / vDeltaToZ =
      B + (-Complex.normSq (z - muZ) / vZ) := by
    rw [hnsRev, mpNormSq_sub_expand z y, mpNormSq_sub_expand z muDeltaToZ,
      mpNormSq_sub_expand z muZ]
    have h1 : muZ.re * vZ⁻¹ = y.re * lamHat + muDeltaToZ.re * vDeltaToZ⁻¹ := by
      simpa only [div_eq_mul_inv] using hre
    have h2 : muZ.im * vZ⁻¹ = y.im * lamHat + muDeltaToZ.im * vDeltaToZ⁻¹ := by
      simpa only [div_eq_mul_inv] using him
    simp only [B, div_eq_mul_inv, inv_inv]
    linear_combination Complex.normSq z * hvZInv - 2 * z.re * h1 - 2 * z.im * h2
  calc
    (Real.exp (-Complex.normSq (y - z) / lamHat⁻¹) / (Real.pi * lamHat⁻¹)) *
        (Real.exp (-Complex.normSq (z - muDeltaToZ) / vDeltaToZ) / (Real.pi * vDeltaToZ)) =
      A * (Real.exp (-Complex.normSq (y - z) / lamHat⁻¹) *
        Real.exp (-Complex.normSq (z - muDeltaToZ) / vDeltaToZ)) := by
      dsimp only [A]
      ring
    _ = A * Real.exp (B + (-Complex.normSq (z - muZ) / vZ)) := by
      rw [← Real.exp_add, hexp]

private lemma gaussianPDFReal_eq_cnormalPDF (μ : ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    cnormalPDF μ v z =
      ProbabilityTheory.gaussianPDFReal μ.re ⟨v / 2, by positivity⟩ z.re *
        ProbabilityTheory.gaussianPDFReal μ.im ⟨v / 2, by positivity⟩ z.im := by
  let v2 : NNReal := ⟨v / 2, by positivity⟩
  change cnormalPDF μ v z =
    ProbabilityTheory.gaussianPDFReal μ.re v2 z.re *
      ProbabilityTheory.gaussianPDFReal μ.im v2 z.im
  rw [cnormalPDF_eq hv z, ProbabilityTheory.gaussianPDFReal_def,
    ProbabilityTheory.gaussianPDFReal_def]
  have hv2Coe : (v2 : ℝ) = v / 2 := rfl
  rw [hv2Coe, show 2 * (v / 2) = v by ring, show 2 * Real.pi * (v / 2) = Real.pi * v by ring]
  have hsq : (√(Real.pi * v))⁻¹ * (√(Real.pi * v))⁻¹ = (Real.pi * v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hns : Complex.normSq (z - μ) = (z.re - μ.re) ^ 2 + (z.im - μ.im) ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hexp : Real.exp (-((z.re - μ.re) ^ 2 + (z.im - μ.im) ^ 2) / v) =
      Real.exp (-(z.re - μ.re) ^ 2 / v) * Real.exp (-(z.im - μ.im) ^ 2 / v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [hns, div_eq_mul_inv, ← hsq, hexp]
  ring

private lemma mpIntegrable_gaussianPDFReal_mul_sub_sq (m c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal m v x * (x - c) ^ 2) volume := by
  have hint : Integrable (fun x : ℝ ↦ (x - c) ^ 2) (gaussianReal m v) :=
    ((memLp_id_gaussianReal (μ := m) (v := v) 2).sub (memLp_const c)).integrable_sq
  rw [gaussianReal_of_var_ne_zero m hv,
    integrable_withDensity_iff (measurable_gaussianPDF m v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint
  simpa [mul_comm] using hint

private lemma mpIntegral_gaussianPDFReal_mul_sub_sq (m c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal m v x * (x - c) ^ 2 =
      (c - m) ^ 2 + (v : ℝ) := by
  simp_rw [← smul_eq_mul (a := ProbabilityTheory.gaussianPDFReal m v _)]
  rw [← integral_gaussianReal_eq_integral_smul hv]
  have hint1 : Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable (by simp)
  have hintSub : Integrable (fun x : ℝ ↦ x - m) (gaussianReal m v) :=
    hint1.sub (integrable_const m)
  have hintSq : Integrable (fun x : ℝ ↦ (x - m) ^ 2) (gaussianReal m v) :=
    ((memLp_id_gaussianReal (μ := m) (v := v) 2).sub (memLp_const m)).integrable_sq
  have hvar : ∫ x, (x - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := by
    have hv0 := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv0
    simpa [integral_id_gaussianReal] using hv0
  have hmean0 : ∫ x, (x - m) ∂(gaussianReal m v) = 0 := by
    rw [integral_sub hint1 (integrable_const m), integral_id_gaussianReal, integral_const]
    simp
  have hexpand : (fun x : ℝ ↦ (x - c) ^ 2) =
      fun x : ℝ ↦ ((x - m) ^ 2 + 2 * (m - c) * (x - m)) + (m - c) ^ 2 := by
    ext x
    ring
  rw [hexpand,
    integral_add (f := fun x ↦ (x - m) ^ 2 + 2 * (m - c) * (x - m))
      (g := ((fun _ ↦ (m - c) ^ 2) : ℝ → ℝ))
      (hintSq.add (hintSub.const_mul _)) (integrable_const _),
    integral_add (f := fun x ↦ (x - m) ^ 2) (g := fun x ↦ 2 * (m - c) * (x - m))
      hintSq (hintSub.const_mul _),
    integral_const_mul, hvar, hmean0, integral_const]
  simp [Measure.real]
  ring

private lemma exp_integral_cnormalPDF_mul_log_cnormalPDF
    (μ₁ μ₂ : ℂ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Real.exp (∫ x : ℂ, cnormalPDF μ₁ v₁ x * Real.log (cnormalPDF μ₂ v₂ x)) =
      (1 / (Real.pi * v₂)) * Real.exp (-(Complex.normSq (μ₁ - μ₂) + v₁) / v₂) := by
  have hlog : ∀ x : ℂ, Real.log (cnormalPDF μ₂ v₂ x) =
      Real.log (1 / (Real.pi * v₂)) - ((x.re - μ₂.re) ^ 2 + (x.im - μ₂.im) ^ 2) / v₂ := by
    intro x
    rw [cnormalPDF_eq hv₂ x]
    have hdiv : Real.exp (-Complex.normSq (x - μ₂) / v₂) / (Real.pi * v₂) =
        (1 / (Real.pi * v₂)) * Real.exp (-Complex.normSq (x - μ₂) / v₂) := by
      ring
    rw [hdiv, Real.log_mul (one_div_pos.mpr (mul_pos Real.pi_pos hv₂)).ne'
      (Real.exp_pos _).ne', Real.log_exp]
    have hns : Complex.normSq (x - μ₂) = (x.re - μ₂.re) ^ 2 + (x.im - μ₂.im) ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    rw [hns]
    ring
  let v2 : NNReal := ⟨v₁ / 2, by positivity⟩
  have hv2 : v2 ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact (half_pos hv₁).ne'
  let g₁ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal μ₁.re v2
  let g₂ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal μ₁.im v2
  let f₁ : ℝ × ℝ → ℝ := fun p ↦ Real.log (1 / (Real.pi * v₂)) * (g₁ p.1 * g₂ p.2)
  let f₂ : ℝ × ℝ → ℝ := fun p ↦ v₂⁻¹ * ((g₁ p.1 * (p.1 - μ₂.re) ^ 2) * g₂ p.2)
  let f₃ : ℝ × ℝ → ℝ := fun p ↦ v₂⁻¹ * (g₁ p.1 * (g₂ p.2 * (p.2 - μ₂.im) ^ 2))
  have hg₁ : Integrable g₁ := ProbabilityTheory.integrable_gaussianPDFReal μ₁.re v2
  have hg₂ : Integrable g₂ := ProbabilityTheory.integrable_gaussianPDFReal μ₁.im v2
  have hg₁Sq : Integrable (fun u : ℝ ↦ g₁ u * (u - μ₂.re) ^ 2) :=
    mpIntegrable_gaussianPDFReal_mul_sub_sq μ₁.re μ₂.re hv2
  have hg₂Sq : Integrable (fun w : ℝ ↦ g₂ w * (w - μ₂.im) ^ 2) :=
    mpIntegrable_gaussianPDFReal_mul_sub_sq μ₁.im μ₂.im hv2
  have hintProd :
      ∫ x : ℂ, cnormalPDF μ₁ v₁ x * Real.log (cnormalPDF μ₂ v₂ x) =
        Real.log (1 / (Real.pi * v₂)) - (Complex.normSq (μ₁ - μ₂) + v₁) / v₂ := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← hmp.integral_comp'
      (fun x : ℂ ↦ cnormalPDF μ₁ v₁ x * Real.log (cnormalPDF μ₂ v₂ x))]
    have hfun : (fun p : ℝ × ℝ ↦
        cnormalPDF μ₁ v₁ (Complex.measurableEquivRealProd.symm p) *
          Real.log (cnormalPDF μ₂ v₂ (Complex.measurableEquivRealProd.symm p))) =
        fun p : ℝ × ℝ ↦ (f₁ p - f₂ p) - f₃ p := by
      ext p
      have hre : (Complex.measurableEquivRealProd.symm p).re = p.1 := by simp
      have him : (Complex.measurableEquivRealProd.symm p).im = p.2 := by simp
      rw [gaussianPDFReal_eq_cnormalPDF μ₁ hv₁, hlog, hre, him]
      change (g₁ p.1 * g₂ p.2) *
          (Real.log (1 / (Real.pi * v₂)) - ((p.1 - μ₂.re) ^ 2 + (p.2 - μ₂.im) ^ 2) / v₂) = _
      ring
    rw [hfun, Measure.volume_eq_prod]
    have hi1 : Integrable f₁ (volume.prod volume) := (hg₁.mul_prod hg₂).const_mul _
    have hi2 : Integrable f₂ (volume.prod volume) := (hg₁Sq.mul_prod hg₂).const_mul _
    have hi3 : Integrable f₃ (volume.prod volume) := (hg₁.mul_prod hg₂Sq).const_mul _
    rw [integral_sub (f := fun p ↦ f₁ p - f₂ p) (g := f₃) (hi1.sub hi2) hi3,
      integral_sub (f := f₁) (g := f₂) hi1 hi2]
    simp only [f₁, f₂, f₃, integral_const_mul]
    rw [integral_prod_mul (f := g₁) (g := g₂),
      integral_prod_mul (f := fun u ↦ g₁ u * (u - μ₂.re) ^ 2) (g := g₂),
      integral_prod_mul (f := g₁) (g := fun w ↦ g₂ w * (w - μ₂.im) ^ 2),
      ProbabilityTheory.integral_gaussianPDFReal_eq_one μ₁.re hv2,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one μ₁.im hv2,
      mpIntegral_gaussianPDFReal_mul_sub_sq μ₁.re μ₂.re hv2,
      mpIntegral_gaussianPDFReal_mul_sub_sq μ₁.im μ₂.im hv2]
    have hns : Complex.normSq (μ₁ - μ₂) = (μ₁.re - μ₂.re) ^ 2 + (μ₁.im - μ₂.im) ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    have hv2Coe : (v2 : ℝ) = v₁ / 2 := rfl
    rw [hv2Coe, hns]
    ring
  rw [hintProd, sub_eq_add_neg, Real.exp_add,
    Real.exp_log (one_div_pos.mpr (mul_pos Real.pi_pos hv₂)), neg_div]

/-- Mean-field exponential-log forward message from channel prior factor node $f^{m,k}_h$ to
precision variable node $\gamma_k$ (Eq. `\eqref{FN_fh_F}`). -/
theorem mf_fh_to_gamma_eq (μ : ℂ) {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) :
    Real.exp (∫ h : ℂ, cnormalPDF μ v h * Real.log (fnPriorH h γ)) =
      (γ / Real.pi) * Real.exp (-γ * (Complex.normSq μ + v)) := by
  simp_rw [fnPriorH_def]
  rw [exp_integral_cnormalPDF_mul_log_cnormalPDF μ 0 hv (inv_pos.mpr hγ), sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne'
  congr 1
  · field_simp
  · congr 1
    field_simp

/-- Posterior mean of the Gamma belief $b^t(\gamma_k)$ equals `gammaHatUpdate`
(Eq. `\eqref{Gam_up}`). -/
theorem integral_id_belief_gamma_eq {M : ℕ} {epsHat eta : ℝ}
    (muH : Fin M → ℂ) {vH : Fin M → ℝ}
    (ha : 0 < epsHat + M)
    (hr : 0 < eta + ∑ m : Fin M, (Complex.normSq (muH m) + vH m)) :
    ∫ γ : ℝ, γ ∂ProbabilityTheory.gammaMeasure (epsHat + M)
        (eta + ∑ m : Fin M, (Complex.normSq (muH m) + vH m)) =
      gammaHatUpdate epsHat eta muH vH := by
  rw [TauCeti.Probability.integral_id_gammaMeasure ha hr, gammaHatUpdate_def]

/-- Nonnegativity of the log-arithmetic-mean minus arithmetic-mean-of-logs difference inside
`epsHatUpdate` for positive `K` and positive `gammaHat`, via concavity of `Real.log` and
Jensen's inequality. -/
theorem epsHatUpdate_log_diff_nonneg {K : ℕ} (hK : 0 < K)
    {gammaHat : Fin K → ℝ} (hγ : ∀ k, 0 < gammaHat k) :
    0 ≤ Real.log ((∑ k : Fin K, gammaHat k) / K) -
      (∑ k : Fin K, Real.log (gammaHat k)) / K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ (K : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hKpos.le
  have hw1 : ∑ _k ∈ (Finset.univ : Finset (Fin K)), (K : ℝ)⁻¹ = 1 := by
    simp [hKpos.ne']
  have hmem : ∀ k ∈ (Finset.univ : Finset (Fin K)), gammaHat k ∈ Set.Ioi (0 : ℝ) :=
    fun k _ ↦ hγ k
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw0 hw1 hmem
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
  linarith

/-- Equality characterization for the log-mean difference inside `epsHatUpdate`: the difference
vanishes if and only if all `gammaHat k` are equal. -/
theorem epsHatUpdate_log_diff_eq_zero_iff {K : ℕ} (hK : 0 < K)
    {gammaHat : Fin K → ℝ} (hγ : ∀ k, 0 < gammaHat k) :
    Real.log ((∑ k : Fin K, gammaHat k) / K) -
        (∑ k : Fin K, Real.log (gammaHat k)) / K = 0 ↔
      ∀ k₁ k₂ : Fin K, gammaHat k₁ = gammaHat k₂ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hwpos : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < (K : ℝ)⁻¹ :=
    fun _ _ ↦ inv_pos.mpr hKpos
  have hw1 : ∑ _k ∈ (Finset.univ : Finset (Fin K)), (K : ℝ)⁻¹ = 1 := by
    simp [hKpos.ne']
  have hmem : ∀ k ∈ (Finset.univ : Finset (Fin K)), gammaHat k ∈ Set.Ioi (0 : ℝ) :=
    fun k _ ↦ hγ k
  have hij := strictConcaveOn_log_Ioi.map_sum_eq_iff_of_pos hwpos hw1 hmem
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div, Finset.mem_univ,
    forall_true_left] at hij
  rw [sub_eq_zero]
  exact hij

/-- Vanishing of `epsHatUpdate gammaHat` when all `gammaHat k` are equal and positive. -/
theorem epsHatUpdate_eq_zero_of_const {K : ℕ} (hK : 0 < K)
    {gammaHat : Fin K → ℝ} (hγ : ∀ k, 0 < gammaHat k)
    (hconst : ∀ k₁ k₂ : Fin K, gammaHat k₁ = gammaHat k₂) :
    epsHatUpdate gammaHat = 0 := by
  rw [epsHatUpdate_def, (epsHatUpdate_log_diff_eq_zero_iff hK hγ).mpr hconst,
    Real.sqrt_zero, mul_zero]

/-- Strict positivity of `epsHatUpdate gammaHat` when all `gammaHat k` are positive and at least
two entries differ. -/
theorem epsHatUpdate_pos_of_ne {K : ℕ} {gammaHat : Fin K → ℝ}
    (hγ : ∀ k, 0 < gammaHat k) {k₁ k₂ : Fin K} (hne : gammaHat k₁ ≠ gammaHat k₂) :
    0 < epsHatUpdate gammaHat := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) k₁.isLt
  have hnn := epsHatUpdate_log_diff_nonneg hK hγ
  have hne0 : Real.log ((∑ k : Fin K, gammaHat k) / K) -
      (∑ k : Fin K, Real.log (gammaHat k)) / K ≠ 0 :=
    fun h0 ↦ hne ((epsHatUpdate_log_diff_eq_zero_iff hK hγ).mp h0 k₁ k₂)
  have hpos : 0 < Real.log ((∑ k : Fin K, gammaHat k) / K) -
      (∑ k : Fin K, Real.log (gammaHat k)) / K :=
    lt_of_le_of_ne hnn hne0.symm
  rw [epsHatUpdate_def]
  positivity

/-- Mean-field exponential-log forward message from observation likelihood factor node
$f^{m,k}_{y(l)}$ to noise precision variable node $\lambda_k$. -/
theorem mf_fy_to_lam_eq (y μZ : ℂ) {vZ lam : ℝ} (hv : 0 < vZ) (hlam : 0 < lam) :
    Real.exp (∫ z : ℂ, cnormalPDF μZ vZ z * Real.log (fnObs y z lam)) =
      (lam / Real.pi) * Real.exp (-lam * (Complex.normSq (y - μZ) + vZ)) := by
  have hlamInv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hsymm : ∀ z : ℂ, fnObs y z lam = cnormalPDF y lam⁻¹ z := by
    intro z
    rw [fnObs_def, cnormalPDF_eq hlamInv y, cnormalPDF_eq hlamInv z]
    have hns : Complex.normSq (y - z) = Complex.normSq (z - y) := by
      simp [Complex.normSq_apply]
      ring
    rw [hns]
  simp_rw [hsymm]
  rw [exp_integral_cnormalPDF_mul_log_cnormalPDF μZ y hv hlamInv]
  have hns : Complex.normSq (μZ - y) = Complex.normSq (y - μZ) := by
    simp [Complex.normSq_apply]
    ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlam0 : lam ≠ 0 := hlam.ne'
  rw [hns]
  congr 1
  · field_simp
  · congr 1
    field_simp

/-- Posterior mean of the Gamma belief $b^t(\lambda_k)$ equals `lambdaHatUpdate`
(Eq. `\eqref{E_Lambda}`). -/
theorem integral_id_belief_lam_eq {M L_p : ℕ}
    (y muZ : Fin M → Fin L_p → ℂ) {vZ : Fin M → Fin L_p → ℝ}
    (ha : 0 < ((M * L_p : ℕ) : ℝ))
    (hr : 0 < ∑ m : Fin M, ∑ l : Fin L_p, (Complex.normSq (y m l - muZ m l) + vZ m l)) :
    ∫ lam : ℝ, lam ∂ProbabilityTheory.gammaMeasure ((M * L_p : ℕ) : ℝ)
        (∑ m : Fin M, ∑ l : Fin L_p, (Complex.normSq (y m l - muZ m l) + vZ m l)) =
      lambdaHatUpdate y muZ vZ := by
  rw [TauCeti.Probability.integral_id_gammaMeasure ha hr, lambdaHatUpdate_def]

/-- Unconditional concrete non-degenerate witness (`L_p = 4`, interior pilot `l = 1`, `M = 2`,
`K = 2`) exercising the Gaussian channel belief and three-symbol cavity factorizations, output
belief factorization, mean-field forward messages to `γ` and `λ`, Gamma posterior expectation
updates (including SBL `η = 0`), and strict positivity of `epsHatUpdate` on distinct precisions. -/
theorem messageDerivations_concrete_witness :
    let muFwd : Fin 4 → ℂ := ![1, Complex.I, 2 + Complex.I, 3]
    let vFwd : Fin 4 → ℝ := ![1, 2, 1, 2]
    let vH := beliefHVar vFwd 2
    let muH := beliefHMean vH muFwd vFwd
    let vBwd := bwdHToDeltaVar vH vFwd 1
    let muBwd := bwdHToDeltaMean vBwd vH muH muFwd vFwd 1
    let vZ := beliefZVar 1 3
    let muZ := beliefZMean vZ (1 + Complex.I) 3 (2, 1)
    let muHVec : Fin 2 → ℂ := ![1, Complex.I]
    let vHVec : Fin 2 → ℝ := ![1, 2]
    let yGrid : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
    let muZGrid : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 0
    let vZGrid : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    0 < vH ∧
      (∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
        fnPriorH h 2 * ∏ l : Fin 4, cnormalPDF (muFwd l) (vFwd l) h =
          C * cnormalPDF muH vH h) ∧
      0 < vBwd ∧
      (∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
        cnormalPDF muH vH h / (∏ ζ ∈ pudExclWindow 4 1, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
          C * cnormalPDF muBwd vBwd h) ∧
      0 < vZ ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
        fnObs (1 + Complex.I) z 3 * cnormalPDF 2 1 z = C * cnormalPDF muZ vZ z) ∧
      Real.exp (∫ h : ℂ, cnormalPDF (1 + Complex.I) 1 h * Real.log (fnPriorH h 2)) =
        (2 / Real.pi) * Real.exp (-2 * (Complex.normSq (1 + Complex.I) + 1)) ∧
      Real.exp (∫ z : ℂ, cnormalPDF 2 1 z * Real.log (fnObs (1 + Complex.I) z 3)) =
        (3 / Real.pi) * Real.exp (-3 * (Complex.normSq (1 + Complex.I - 2) + 1)) ∧
      0 < epsHatUpdate (![1, 4] : Fin 2 → ℝ) ∧
      (∫ γ : ℝ, γ ∂ProbabilityTheory.gammaMeasure (1 + (2 : ℕ))
          (0 + ∑ m : Fin 2, (Complex.normSq (muHVec m) + vHVec m)) =
        gammaHatUpdate 1 0 muHVec vHVec) ∧
      (∫ lam : ℝ, lam ∂ProbabilityTheory.gammaMeasure ((2 * 2 : ℕ) : ℝ)
          (∑ m : Fin 2, ∑ l : Fin 2,
            (Complex.normSq (yGrid m l - muZGrid m l) + vZGrid m l)) =
        lambdaHatUpdate yGrid muZGrid vZGrid) := by
  intro muFwd vFwd vH muH vBwd muBwd vZ muZ muHVec vHVec yGrid muZGrid vZGrid
  have hvFwd : ∀ l : Fin 4, 0 < vFwd l := fun l ↦ by
    fin_cases l <;> simp [vFwd]
  have hgamVec : ∀ k : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) k := fun k ↦ by
    fin_cases k <;> simp
  have hrateGam : 0 < 0 + ∑ m : Fin 2, (Complex.normSq (muHVec m) + vHVec m) := by
    simp [Fin.sum_univ_two, muHVec, vHVec, Complex.normSq_apply]
    norm_num
  have hrateLam : 0 < ∑ m : Fin 2, ∑ l : Fin 2,
      (Complex.normSq (yGrid m l - muZGrid m l) + vZGrid m l) := by
    simp [yGrid, muZGrid, vZGrid, Complex.normSq_apply]
  exact ⟨beliefHVar_pos (by norm_num) hvFwd,
    cnormalPDF_prod_prior_eq (by norm_num) muFwd hvFwd,
    bwdHToDeltaVar_pos (by norm_num) hvFwd 1,
    cnormalPDF_bwd_cavity_eq (by norm_num) muFwd hvFwd 1,
    beliefZVar_pos one_pos (by norm_num),
    cnormalPDF_beliefZ_eq (1 + Complex.I) (by norm_num) 2 one_pos,
    mf_fh_to_gamma_eq (1 + Complex.I) one_pos (by norm_num),
    mf_fy_to_lam_eq (1 + Complex.I) 2 one_pos (by norm_num),
    epsHatUpdate_pos_of_ne hgamVec (k₁ := 0) (k₂ := 1) (by norm_num),
    integral_id_belief_gamma_eq muHVec (by norm_num) hrateGam,
    integral_id_belief_lam_eq yGrid muZGrid (by norm_num) hrateLam⟩

end Papers.arxiv_2305_09954
