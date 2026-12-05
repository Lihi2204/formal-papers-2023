module

/- Source paper attribution (adapted work):
   Authors: Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker,
   Abbas Kareem Wanas, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, and Dumitru Baleanu.
   Title: "Some m-Fold Symmetric Bi-Univalent Function Classes and Their Associated
   Taylor-Maclaurin Coefficient Bounds", arXiv:2304.11571 (v1, 2023-04-23),
   https://arxiv.org/abs/2304.11571v1.
   Copyright © 2023 Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker,
   Abbas Kareem Wanas, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, and Dumitru Baleanu.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0 §5).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adaptation does not imply endorsement by the original authors. -/

public import PaperLib.Analysis.Complex.BiUnivalent.MFold
public import Papers.arxiv_2304_11571.Ruscheweyh

/-!
# The Real-Part Bi-Univalent Class $\Theta_{\Sigma_m}(\tau, \lambda, \gamma, \delta; \beta)$

This module formalizes Section 3 and the real-part specializations of Section 4 of Srivastava,
Sabir, Eker, Wanas, Mohammed, Chorfi, and Baleanu, *Some $m$-Fold Symmetric Bi-Univalent Function
Classes and Their Associated Taylor-Maclaurin Coefficient Bounds* (`arXiv:2304.11571v1`), covering
(1) the affine Carathéodory real-part inequality, `IsInThetaBiUnivalent`, inversion closure under
`Complex.biUnivalentInv`, existential inverse-pair characterization, and $\delta = 0$, $\gamma = 0$,
$\lambda = 1$, $\tau = 1$, $m = 1$ class reductions; (2) the $m$-fold symmetric Carathéodory
companions `thetaCaratheodory` for $f$ and $f^{-1}$ and the coefficient identities relating
$a_{m+1}$, $a_{2m+1}$ to $p_m$, $p_{2m}$, $q_m$, $q_{2m}$; (3) general and sixteen specialized
bounds on $|a_{m+1}|$, $|a_{2m+1}|$, $|a_2|$, and $|a_3|$ together with strict improvement
inequalities; and (4) nontrivial $m$-fold binomial witnesses across all valid parameters, an
explicit $m = 2$ witness, and a proper-subclass separation witness in $\Sigma_2$.

## Main declarations

- `Papers.arxiv_2304_11571.re_add_one_sub_mul`,
  `Papers.arxiv_2304_11571.lt_re_add_one_sub_mul_of_isNormalizedCaratheodory`,
  `Papers.arxiv_2304_11571.IsInThetaBiUnivalent`,
  `Papers.arxiv_2304_11571.IsInThetaBiUnivalent.biUnivalentInv`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_iff_exists_inverse`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_id`.
- `Papers.arxiv_2304_11571.isInThetaBiUnivalent_zero_iff`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_zero_zero_iff`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_one_zero_zero_iff`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_one_one_zero_zero_iff`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_one_left_iff`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_one_left_zero_iff`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_one_left_one_zero_zero_iff`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_one_left_one_one_zero_zero_iff`.
- `Papers.arxiv_2304_11571.thetaCaratheodory`,
  `IsInThetaBiUnivalent.isMFoldSymmetricCaratheodory_thetaCaratheodory`,
  `IsInThetaBiUnivalent.isMFoldSymmetricCaratheodory_thetaCaratheodory_inv`.
- `Papers.arxiv_2304_11571.norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent`,
  `Papers.arxiv_2304_11571.two_mul_add_one_bound_lt_sq_sum_bound`,
  `Papers.arxiv_2304_11571.two_mul_add_one_zero_bound_lt_sq_sum_bound`,
  `Papers.arxiv_2304_11571.add_one_min_bound_lt_sqrt_bound`,
  `Papers.arxiv_2304_11571.add_one_zero_min_bound_lt_sqrt_bound`,
  `Papers.arxiv_2304_11571.two_mul_add_one_zero_lt_sq_sum`,
  `Papers.arxiv_2304_11571.add_one_zero_zero_min_bound_lt_sqrt_bound`,
  `Papers.arxiv_2304_11571.two_mul_add_one_zero_zero_lt_sq_sum`,
  `Papers.arxiv_2304_11571.add_one_one_zero_zero_min_bound_lt_sqrt_bound`,
  `Papers.arxiv_2304_11571.two_mul_add_one_one_zero_zero_lt_sq_sum`,
  `Papers.arxiv_2304_11571.add_one_one_one_zero_zero_min_bound_lt_sqrt_bound`,
  `Papers.arxiv_2304_11571.two_mul_add_one_one_one_zero_zero_lt_sq_sum`,
  `Papers.arxiv_2304_11571.two_one_zero_min_bound_lt_sqrt_bound`,
  `Papers.arxiv_2304_11571.three_one_zero_lt_sq_sum`,
  `Papers.arxiv_2304_11571.two_one_one_zero_zero_min_bound_lt_sqrt_bound`,
  `Papers.arxiv_2304_11571.three_one_one_zero_zero_lt_sq_sum`,
  `Papers.arxiv_2304_11571.three_bound_lt_quadratic_bound`,
  `Papers.arxiv_2304_11571.two_min_bound_lt_sqrt_bound`,
  `Papers.arxiv_2304_11571.isInThetaBiUnivalent_biUnivalentGeom_one`,
  `Papers.arxiv_2304_11571.exists_mFoldBinomialFun_isInThetaBiUnivalent`,
  `Papers.arxiv_2304_11571.exists_nontrivial_isInThetaBiUnivalent`,
  `Papers.arxiv_2304_11571.exists_nontrivial_isInThetaBiUnivalent_two`,
  `Papers.arxiv_2304_11571.not_isInThetaBiUnivalent_mFoldBinomialFun_two_one`.

## Source correspondence

In `main.tex` (`arXiv:2304.11571v1`):

- Introductory observation (lines 452–456): `re_add_one_sub_mul`,
  `lt_re_add_one_sub_mul_of_isNormalizedCaratheodory`.
- Definition 2 (`\label{3.1}`, lines 458–473): `IsInThetaBiUnivalent`,
  `isInThetaBiUnivalent_def`, `isInThetaBiUnivalent_iff`, `IsInThetaBiUnivalent.isMFoldBiUnivalent`,
  `IsInThetaBiUnivalent.one_le`, `IsInThetaBiUnivalent.re_forward_gt`,
  `IsInThetaBiUnivalent.re_inv_gt`, `IsInThetaBiUnivalent.congr`,
  `IsInThetaBiUnivalent.biUnivalentInv`, `isInThetaBiUnivalent_iff_exists_inverse`,
  `isInThetaBiUnivalent_iff_div_punctured`, `isInThetaBiUnivalent_id`,
  `not_isInThetaBiUnivalent_zero_left`, `not_isInThetaBiUnivalent_of_one_le`.
- Proof of Theorem 2 (`\label{3.5}`–`\label{3.20}`, lines 495–643): `thetaCaratheodory`,
  `thetaCaratheodory_def`, `thetaCaratheodory_apply`,
  `IsInThetaBiUnivalent.isMFoldSymmetricCaratheodory_thetaCaratheodory`,
  `IsInThetaBiUnivalent.isMFoldSymmetricCaratheodory_thetaCaratheodory_inv`,
  `ruscheweyhLinearComb_eq_affine_thetaCaratheodory`,
  `ruscheweyhLinearComb_inv_eq_affine_thetaCaratheodory`,
  `IsInThetaBiUnivalent.hasSum_affine_thetaCaratheodory`,
  `IsInThetaBiUnivalent.hasSum_affine_thetaCaratheodory_inv`,
  `IsInThetaBiUnivalent.psiOne_mul_taylorCoeffZero_add_one`,
  `IsInThetaBiUnivalent.phiOne_mul_taylorCoeffZero_two_mul_add_one`,
  `IsInThetaBiUnivalent.neg_psiOne_mul_taylorCoeffZero_add_one`,
  `IsInThetaBiUnivalent.phiOne_mul_inv_taylorCoeffZero_two_mul_add_one`,
  `IsInThetaBiUnivalent.taylorCoeffZero_thetaCaratheodory_eq_neg_inv`,
  `IsInThetaBiUnivalent.two_mul_psiOne_sq_mul_taylorCoeffZero_add_one_sq`,
  `IsInThetaBiUnivalent.phiOne_mul_taylorCoeffZero_add_one_sq`,
  `IsInThetaBiUnivalent.taylorCoeffZero_add_one_sq_eq_of_sq_sum`,
  `IsInThetaBiUnivalent.taylorCoeffZero_add_one_sq_eq_of_two_mul_sum`,
  `IsInThetaBiUnivalent.phiOne_mul_sub_taylorCoeffZero_two_mul_add_one`,
  `IsInThetaBiUnivalent.taylorCoeffZero_two_mul_add_one_eq_add`,
  `IsInThetaBiUnivalent.taylorCoeffZero_two_mul_add_one_eq`.
- Theorem 2 (`\label{th2}`, lines 475–492):
  `norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent`.
- Remark 1 & Remark 7 (lines 653–666, 798–808): `isInThetaBiUnivalent_zero_iff`,
  `isInThetaBiUnivalent_zero_zero_iff`, `isInThetaBiUnivalent_one_zero_zero_iff`,
  `isInThetaBiUnivalent_one_one_zero_zero_iff`, `isInThetaBiUnivalent_one_left_iff`,
  `isInThetaBiUnivalent_one_left_zero_iff`, `isInThetaBiUnivalent_one_left_one_zero_zero_iff`,
  `isInThetaBiUnivalent_one_left_one_one_zero_zero_iff`.
- Corollaries 1–4 (`\label{cor1}`–`\label{cor4}`, lines 686–781):
  `norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_zero`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_zero`,
  `norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_zero_zero`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_zero_zero`,
  `norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_one_zero_zero`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_one_zero_zero`,
  `norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_one_one_zero_zero`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_one_one_zero_zero`.
- Corollaries 6–9 (`\label{cor6}`–`\label{cor9}`, lines 840–922):
  `norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one`,
  `norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one`,
  `norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_zero`,
  `norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_zero`,
  `norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_one_zero_zero`,
  `norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_one_zero_zero`,
  `norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_one_one_zero_zero`,
  `norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_one_one_zero_zero`.
- Remarks 3–6 & 9–11 (lines 700–795, 868–935): `two_mul_add_one_bound_lt_sq_sum_bound`,
  `two_mul_add_one_zero_bound_lt_sq_sum_bound`, `add_one_min_bound_lt_sqrt_bound`,
  `add_one_zero_min_bound_lt_sqrt_bound`, `two_mul_add_one_zero_lt_sq_sum`,
  `add_one_zero_zero_min_bound_lt_sqrt_bound`, `two_mul_add_one_zero_zero_lt_sq_sum`,
  `add_one_one_zero_zero_min_bound_lt_sqrt_bound`, `two_mul_add_one_one_zero_zero_lt_sq_sum`,
  `add_one_one_one_zero_zero_min_bound_lt_sqrt_bound`,
  `two_mul_add_one_one_one_zero_zero_lt_sq_sum`,
  `two_one_zero_min_bound_lt_sqrt_bound`, `three_one_zero_lt_sq_sum`,
  `two_one_one_zero_zero_min_bound_lt_sqrt_bound`, `three_one_one_zero_zero_lt_sq_sum`,
  `three_bound_lt_quadratic_bound`, `two_min_bound_lt_sqrt_bound`,
  `isInThetaBiUnivalent_biUnivalentGeom_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_11571

open Complex PaperLib PaperLib.Complex Filter Metric Set Topology

/-! ### Section 1: The Function Class $\Theta_{\Sigma_m}(\tau, \lambda, \gamma, \delta; \beta)$ -/
section AffineRealPart
/-- Real-part identity $\mathrm{Re}(\beta + (1 - \beta) w) = \beta + (1 - \beta) \mathrm{Re}(w)$. -/
theorem re_add_one_sub_mul (β : ℝ) (w : ℂ) :
    ((β : ℂ) + ((1 - β : ℝ) : ℂ) * w).re = β + (1 - β) * w.re := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
/-- For $\beta < 1$ and $h \in \mathcal{P}$, $\mathrm{Re}(\beta + (1 - \beta) h(z)) > \beta$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem lt_re_add_one_sub_mul_of_isNormalizedCaratheodory {β : ℝ} (hβ : β < 1) {h : ℂ → ℂ}
    (hh : IsNormalizedCaratheodory h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    β < ((β : ℂ) + ((1 - β : ℝ) : ℂ) * h z).re := by
  rw [re_add_one_sub_mul]
  linarith [mul_pos (sub_pos.mpr hβ) ((isNormalizedCaratheodory_iff_re_pos.mp hh).2.2 z hz)]
/-- The $m$-fold symmetric bi-univalent function class
$\Theta_{\Sigma_m}(\tau, \lambda, \gamma, \delta; \beta)$ on `Metric.ball (0 : ℂ) 1`, consisting of
functions $f \in \Sigma_m$ for which both `ruscheweyhLinearComb m τ lam gam δ f` and
`ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f)` have real part strictly greater than $\beta$
throughout `Metric.ball (0 : ℂ) 1`. -/
def IsInThetaBiUnivalent (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (β : ℝ) (f : ℂ → ℂ) : Prop :=
  IsMFoldBiUnivalent m f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (ruscheweyhLinearComb m τ lam gam δ f z).re) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1,
      β < (ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w).re)
end AffineRealPart

section ThetaBasic
variable {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {β : ℝ}
/-- Unfolded characterization of `IsInThetaBiUnivalent`. -/
theorem isInThetaBiUnivalent_def {f : ℂ → ℂ} :
    IsInThetaBiUnivalent m τ lam gam δ β f ↔ IsMFoldBiUnivalent m f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (ruscheweyhLinearComb m τ lam gam δ f z).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        β < (ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w).re) := Iff.rfl
/-- Definitional `simp` characterization of `IsInThetaBiUnivalent`. -/
@[simp, grind =] theorem isInThetaBiUnivalent_iff {f : ℂ → ℂ} :
    IsInThetaBiUnivalent m τ lam gam δ β f ↔ IsMFoldBiUnivalent m f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (ruscheweyhLinearComb m τ lam gam δ f z).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        β < (ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w).re) := Iff.rfl
/-- Every `f ∈ IsInThetaBiUnivalent m τ lam gam δ β` belongs to `Complex.IsMFoldBiUnivalent m`. -/
theorem IsInThetaBiUnivalent.isMFoldBiUnivalent {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) : IsMFoldBiUnivalent m f := hf.1
/-- Every `f ∈ IsInThetaBiUnivalent m τ lam gam δ β` forces `1 ≤ m`. -/
theorem IsInThetaBiUnivalent.one_le {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    1 ≤ m := hf.isMFoldBiUnivalent.one_le
/-- Forward real-part lower bound on `Metric.ball (0 : ℂ) 1` for `IsInThetaBiUnivalent`. -/
theorem IsInThetaBiUnivalent.re_forward_gt {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    β < (ruscheweyhLinearComb m τ lam gam δ f z).re := hf.2.1 z hz
/-- Inverse-branch real-part lower bound on `Metric.ball (0 : ℂ) 1` for
`IsInThetaBiUnivalent`. -/
theorem IsInThetaBiUnivalent.re_inv_gt {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m τ lam gam δ β f)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    β < (ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w).re := hf.2.2 w hw
/-- Membership in `IsInThetaBiUnivalent` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsInThetaBiUnivalent.congr {f₁ f₂ : ℂ → ℂ} (hf : IsInThetaBiUnivalent m τ lam gam δ β f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsInThetaBiUnivalent m τ lam gam δ β f₂ := by
  have hm := hf.one_le; have hf₁_norm := hf.isMFoldBiUnivalent.isNormalizedAnalytic
  have hinv_eq := PaperLib.Complex.IsBiUnivalent.biUnivalentInv_congr
    hf.isMFoldBiUnivalent.isBiUnivalent heq
  have hinv_norm := hf.isMFoldBiUnivalent.biUnivalentInv.isNormalizedAnalytic
  refine ⟨hf.isMFoldBiUnivalent.congr heq, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← ruscheweyhLinearComb_congr hm τ lam gam δ hf₁_norm.differentiableOn heq hz]
    exact hf.re_forward_gt hz
  · rw [← ruscheweyhLinearComb_congr hm τ lam gam δ hinv_norm.differentiableOn hinv_eq hw]
    exact hf.re_inv_gt hw
/-- Inversion closure of $\Theta_{\Sigma_m}(\tau, \lambda, \gamma, \delta; \beta)$: if `f` belongs
to `IsInThetaBiUnivalent m τ lam gam δ β`, then so does `Complex.biUnivalentInv f`. -/
theorem IsInThetaBiUnivalent.biUnivalentInv {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    IsInThetaBiUnivalent m τ lam gam δ β (Complex.biUnivalentInv f) := by
  have hm := hf.one_le
  have heq := PaperLib.Complex.IsBiUnivalent.eqOn_biUnivalentInv_biUnivalentInv
    hf.isMFoldBiUnivalent.isBiUnivalent
  have hinv2_norm := hf.isMFoldBiUnivalent.biUnivalentInv.biUnivalentInv.isNormalizedAnalytic
  refine ⟨hf.isMFoldBiUnivalent.biUnivalentInv, fun z hz ↦ hf.re_inv_gt hz, fun w hw ↦ ?_⟩
  rw [ruscheweyhLinearComb_congr hm τ lam gam δ hinv2_norm.differentiableOn heq hw]
  exact hf.re_forward_gt hw
/-- Equivalence between `IsInThetaBiUnivalent` and the existence of an explicit
bi-univalent inverse partner `g` satisfying the inverse-branch real-part bound on `ball 0 1`. -/
theorem isInThetaBiUnivalent_iff_exists_inverse {f : ℂ → ℂ} :
    IsInThetaBiUnivalent m τ lam gam δ β f ↔
      ∃ g : ℂ → ℂ, IsBiUnivalentInverse f g ∧ IsMFoldSymmetricAnalytic m f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (ruscheweyhLinearComb m τ lam gam δ f z).re) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, β < (ruscheweyhLinearComb m τ lam gam δ g w).re) := by
  constructor
  · exact fun hf ↦ ⟨biUnivalentInv f,
      PaperLib.Complex.IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
        hf.isMFoldBiUnivalent.isBiUnivalent,
      hf.isMFoldBiUnivalent.isMFoldSymmetricAnalytic,
      fun _ hz ↦ hf.re_forward_gt hz, fun _ hw ↦ hf.re_inv_gt hw⟩
  · rintro ⟨g, hinv, hsymm, hre_f, hre_g⟩
    refine ⟨isMFoldBiUnivalent_iff.mpr
      ⟨hsymm, isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr ⟨g, hinv⟩⟩, hre_f, fun w hw ↦ ?_⟩
    rw [← ruscheweyhLinearComb_congr hsymm.one_le τ lam gam δ
      hinv.isSchlicht_right.differentiableOn hinv.eqOn_biUnivalentInv hw]
    exact hre_g w hw
/-- For `1 ≤ β`, no function belongs to `IsInThetaBiUnivalent m τ lam gam δ β`, since
`ruscheweyhLinearComb` evaluates to `1` at the origin. -/
theorem not_isInThetaBiUnivalent_of_one_le (hβ : 1 ≤ β) (f : ℂ → ℂ) :
    ¬ IsInThetaBiUnivalent m τ lam gam δ β f := by
  intro hf; have h0 := hf.re_forward_gt (mem_ball_self one_pos)
  rw [ruscheweyhLinearComb_zero hf.one_le τ lam gam δ hf.isMFoldBiUnivalent.isNormalizedAnalytic,
    Complex.one_re] at h0
  linarith
/-- Punctured-disc characterization of `IsInThetaBiUnivalent` using the literal quotient
`mFoldRuscheweyhOp m δ f z / z` away from the origin when `β < 1`. -/
theorem isInThetaBiUnivalent_iff_div_punctured (hβ : β < 1) {f : ℂ → ℂ} :
    IsInThetaBiUnivalent m τ lam gam δ β f ↔
      IsMFoldBiUnivalent m f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
          β < (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) *
            (mFoldRuscheweyhOp m δ f z / z) +
            (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (mFoldRuscheweyhOp m δ f) z +
            ((lam * gam : ℝ) : ℂ) *
              (z * deriv (deriv (mFoldRuscheweyhOp m δ f)) z - 2) - 1)).re) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0},
          β < (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) *
            (mFoldRuscheweyhOp m δ (biUnivalentInv f) w / w) +
            (((lam * (gam + 1) + gam) : ℝ) : ℂ) *
              deriv (mFoldRuscheweyhOp m δ (biUnivalentInv f)) w +
            ((lam * gam : ℝ) : ℂ) *
              (w * deriv (deriv (mFoldRuscheweyhOp m δ (biUnivalentInv f))) w - 2) - 1)).re) := by
  rw [isInThetaBiUnivalent_iff]
  refine and_congr_right fun hf ↦ ?_
  have hm := hf.one_le
  have hbranch : ∀ {g : ℂ → ℂ}, IsNormalizedAnalytic g →
      ((∀ z ∈ Metric.ball (0 : ℂ) 1, β < (ruscheweyhLinearComb m τ lam gam δ g z).re) ↔
        ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
          β < (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) *
            (mFoldRuscheweyhOp m δ g z / z) +
            (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (mFoldRuscheweyhOp m δ g) z +
            ((lam * gam : ℝ) : ℂ) *
              (z * deriv (deriv (mFoldRuscheweyhOp m δ g)) z - 2) - 1)).re) := by
    intro g hg
    constructor
    · intro h z hz
      have ⟨hzb, hz0⟩ := Set.mem_sdiff_singleton.mp hz
      have h' := h z hzb
      rwa [ruscheweyhLinearComb_apply, dslope_mFoldRuscheweyhOp_eq_div hm δ hg hz0] at h'
    · intro h z hz
      by_cases hz0 : z = 0
      · subst hz0
        rw [ruscheweyhLinearComb_zero hm τ lam gam δ hg, Complex.one_re]
        exact hβ
      · rw [ruscheweyhLinearComb_apply, dslope_mFoldRuscheweyhOp_eq_div hm δ hg hz0]
        exact h z (Set.mem_sdiff_singleton.mpr ⟨hz, hz0⟩)
  exact and_congr (hbranch hf.isNormalizedAnalytic)
    (hbranch hf.biUnivalentInv.isNormalizedAnalytic)

end ThetaBasic

section ThetaSpecializations
/-- For `1 ≤ m` and `β < 1`, `id` belongs to `IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem isInThetaBiUnivalent_id {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) {β : ℝ}
    (hβ : β < 1) : IsInThetaBiUnivalent m τ lam gam δ β id := by
  refine isInThetaBiUnivalent_iff_exists_inverse.mpr
    ⟨id, isBiUnivalentInverse_id, isMFoldSymmetricAnalytic_id hm, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [ruscheweyhLinearComb_id hm τ lam gam δ hz, Complex.one_re]; exact hβ
  · rw [ruscheweyhLinearComb_id hm τ lam gam δ hw, Complex.one_re]; exact hβ
/-- No function belongs to `IsInThetaBiUnivalent 0 τ lam gam δ β`. -/
theorem not_isInThetaBiUnivalent_zero_left (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (β : ℝ) (f : ℂ → ℂ) :
    ¬ IsInThetaBiUnivalent 0 τ lam gam δ β f :=
  fun hf ↦ not_isMFoldBiUnivalent_zero_left f hf.isMFoldBiUnivalent
private lemma isInThetaBiUnivalent_eq_of_op_eqOn {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {β : ℝ}
    {f : ℂ → ℂ} {Op : (ℂ → ℂ) → ℂ → ℂ}
    (hop : ∀ {g : ℂ → ℂ}, 1 ≤ m → IsNormalizedAnalytic g →
      (∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero g n = 0) →
      Set.EqOn (ruscheweyhLinearComb m τ lam gam δ g) (Op g) (Metric.ball 0 1)) :
    IsInThetaBiUnivalent m τ lam gam δ β f ↔ IsMFoldBiUnivalent m f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (Op f z).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, β < (Op (biUnivalentInv f) w).re) := by
  rw [isInThetaBiUnivalent_iff]; refine and_congr_right fun hf ↦ ?_
  have heq_f := hop hf.one_le hf.isNormalizedAnalytic
    (fun _ hn ↦ hf.isMFoldSymmetricAnalytic.taylorCoeffZero_eq_zero hn)
  have heq_g := hop hf.one_le hf.biUnivalentInv.isNormalizedAnalytic
    (fun _ hn ↦ hf.taylorCoeffZero_biUnivalentInv_of_forall_ne hn)
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun z hz ↦ by have h := h₁ z hz; rwa [heq_f hz] at h,
      fun w hw ↦ by have h := h₂ w hw; rwa [heq_g hw] at h⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun z hz ↦ by rw [heq_f hz]; exact h₁ z hz,
      fun w hw ↦ by rw [heq_g hw]; exact h₂ w hw⟩⟩
/-- Reduction of `IsInThetaBiUnivalent m τ lam gam 0 β f` to the second-order
differential combination on `f` and `Complex.biUnivalentInv f`. -/
theorem isInThetaBiUnivalent_zero_iff {m : ℕ} {τ : ℂ} {lam gam β : ℝ} {f : ℂ → ℂ} :
    IsInThetaBiUnivalent m τ lam gam 0 β f ↔ IsMFoldBiUnivalent m f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (1 + τ⁻¹ *
        ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope f 0 z +
          (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv f z +
          ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv f) z - 2) - 1)).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, β < (1 + τ⁻¹ *
        ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
          (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (biUnivalentInv f) w +
          ((lam * gam : ℝ) : ℂ) *
            (w * deriv (deriv (biUnivalentInv f)) w - 2) - 1)).re) :=
  isInThetaBiUnivalent_eq_of_op_eqOn fun hm hf hgap ↦
    ruscheweyhLinearComb_zero_eqOn hm τ lam gam hf hgap
/-- Reduction of `IsInThetaBiUnivalent m τ lam 0 0 β f` to the first-order combination
`1 + τ⁻¹ * ((1 - lam) * dslope f 0 z + lam * deriv f z - 1)` on `f` and `biUnivalentInv f`. -/
theorem isInThetaBiUnivalent_zero_zero_iff {m : ℕ} {τ : ℂ} {lam β : ℝ} {f : ℂ → ℂ} :
    IsInThetaBiUnivalent m τ lam 0 0 β f ↔ IsMFoldBiUnivalent m f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        β < (1 + τ⁻¹ * (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z - 1)).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        β < (1 + τ⁻¹ * (((1 - lam : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
          (lam : ℂ) * deriv (biUnivalentInv f) w - 1)).re) :=
  isInThetaBiUnivalent_eq_of_op_eqOn fun hm hf hgap ↦
    ruscheweyhLinearComb_zero_zero_eqOn hm τ lam hf hgap
/-- Reduction of `IsInThetaBiUnivalent m 1 lam 0 0 β f` to
`β < ((1 - lam) * dslope f 0 z + lam * deriv f z).re` and the matching inverse bound. -/
theorem isInThetaBiUnivalent_one_zero_zero_iff {m : ℕ} {lam β : ℝ} {f : ℂ → ℂ} :
    IsInThetaBiUnivalent m 1 lam 0 0 β f ↔ IsMFoldBiUnivalent m f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        β < (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        β < (((1 - lam : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
          (lam : ℂ) * deriv (biUnivalentInv f) w).re) := by
  rw [isInThetaBiUnivalent_zero_zero_iff]
  have h1 : ∀ u : ℂ, 1 + (1 : ℂ)⁻¹ * (u - 1) = u := fun u ↦ by ring
  simp only [h1]
/-- Reduction of `IsInThetaBiUnivalent m 1 1 0 0 β f` to `β < (deriv f z).re` and
`β < (deriv (biUnivalentInv f) w).re` on `Metric.ball (0 : ℂ) 1`. -/
theorem isInThetaBiUnivalent_one_one_zero_zero_iff {m : ℕ} {β : ℝ} {f : ℂ → ℂ} :
    IsInThetaBiUnivalent m 1 1 0 0 β f ↔ IsMFoldBiUnivalent m f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, β < (deriv (biUnivalentInv f) w).re) :=
  isInThetaBiUnivalent_eq_of_op_eqOn fun hm hf hgap ↦
    ruscheweyhLinearComb_one_one_zero_zero_eqOn hm hf hgap
/-- Reduction of `IsInThetaBiUnivalent 1 τ lam gam δ β f` to `IsBiUnivalent f` with the
forward and inverse real-part conditions on `Metric.ball (0 : ℂ) 1`. -/
theorem isInThetaBiUnivalent_one_left_iff {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {β : ℝ} {f : ℂ → ℂ} :
    IsInThetaBiUnivalent 1 τ lam gam δ β f ↔ IsBiUnivalent f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (ruscheweyhLinearComb 1 τ lam gam δ f z).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        β < (ruscheweyhLinearComb 1 τ lam gam δ (biUnivalentInv f) w).re) := by
  rw [isInThetaBiUnivalent_iff, isMFoldBiUnivalent_one_iff]
/-- Reduction of `IsInThetaBiUnivalent 1 τ lam gam 0 β f` to `IsBiUnivalent f` with the
second-order differential combination conditions on `f` and `Complex.biUnivalentInv f`. -/
theorem isInThetaBiUnivalent_one_left_zero_iff {τ : ℂ} {lam gam β : ℝ} {f : ℂ → ℂ} :
    IsInThetaBiUnivalent 1 τ lam gam 0 β f ↔ IsBiUnivalent f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (1 + τ⁻¹ *
        ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope f 0 z +
          (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv f z +
          ((lam * gam : ℝ) : ℂ) * (z * deriv (deriv f) z - 2) - 1)).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, β < (1 + τ⁻¹ *
        ((((1 - lam) * (1 - gam) : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
          (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (biUnivalentInv f) w +
          ((lam * gam : ℝ) : ℂ) *
            (w * deriv (deriv (biUnivalentInv f)) w - 2) - 1)).re) := by
  rw [isInThetaBiUnivalent_zero_iff, isMFoldBiUnivalent_one_iff]
/-- Reduction of `IsInThetaBiUnivalent 1 1 lam 0 0 β f` to `IsBiUnivalent f` with
`β < ((1 - lam) * dslope f 0 z + lam * deriv f z).re` and the matching inverse bound. -/
theorem isInThetaBiUnivalent_one_left_one_zero_zero_iff {lam β : ℝ} {f : ℂ → ℂ} :
    IsInThetaBiUnivalent 1 1 lam 0 0 β f ↔ IsBiUnivalent f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        β < (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        β < (((1 - lam : ℝ) : ℂ) * dslope (biUnivalentInv f) 0 w +
          (lam : ℂ) * deriv (biUnivalentInv f) w).re) := by
  rw [isInThetaBiUnivalent_one_zero_zero_iff, isMFoldBiUnivalent_one_iff]
/-- Reduction of `IsInThetaBiUnivalent 1 1 1 0 0 β f` to `IsBiUnivalent f` with
`β < (deriv f z).re` and `β < (deriv (biUnivalentInv f) w).re` on `Metric.ball (0 : ℂ) 1`. -/
theorem isInThetaBiUnivalent_one_left_one_one_zero_zero_iff {β : ℝ} {f : ℂ → ℂ} :
    IsInThetaBiUnivalent 1 1 1 0 0 β f ↔ IsBiUnivalent f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, β < (deriv (biUnivalentInv f) w).re) := by
  rw [isInThetaBiUnivalent_one_one_zero_zero_iff, isMFoldBiUnivalent_one_iff]
end ThetaSpecializations

/-! ### Section 2: Carathéodory Affine Representation and Coefficient Identities -/

section CaratheodoryDef
/-- The affine-rescaled Carathéodory companion $p(z) = (\mathcal{L}(z) - \beta) / (1 - \beta)$
associated to `ruscheweyhLinearComb`. -/
noncomputable def thetaCaratheodory (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (β : ℝ) (f : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  (ruscheweyhLinearComb m τ lam gam δ f z - (β : ℂ)) / ((1 - β : ℝ) : ℂ)
/-- Definitional formula for `thetaCaratheodory`. -/
theorem thetaCaratheodory_def (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (β : ℝ) (f : ℂ → ℂ) :
    thetaCaratheodory m τ lam gam δ β f = fun z ↦
      (ruscheweyhLinearComb m τ lam gam δ f z - (β : ℂ)) / ((1 - β : ℝ) : ℂ) := by rfl
/-- Evaluation formula for `thetaCaratheodory`. -/
@[simp, grind =] theorem thetaCaratheodory_apply (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (β : ℝ)
    (f : ℂ → ℂ) (z : ℂ) : thetaCaratheodory m τ lam gam δ β f z =
      (ruscheweyhLinearComb m τ lam gam δ f z - (β : ℂ)) / ((1 - β : ℝ) : ℂ) := by rfl
/-- Forward affine identity `ruscheweyhLinearComb ... f z = β + (1 - β) * thetaCaratheodory ... z`
for `β < 1`. -/
theorem ruscheweyhLinearComb_eq_affine_thetaCaratheodory (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ)
    {β : ℝ} (hβ : β < 1) (f : ℂ → ℂ) (z : ℂ) :
    ruscheweyhLinearComb m τ lam gam δ f z =
      (β : ℂ) + ((1 - β : ℝ) : ℂ) * thetaCaratheodory m τ lam gam δ β f z := by
  rw [thetaCaratheodory_apply,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hβ).ne'), add_sub_cancel]
/-- Inverse-branch affine representation `ruscheweyhLinearComb ... (biUnivalentInv f) w =
β + (1 - β) * q w` for `β < 1`. -/
theorem ruscheweyhLinearComb_inv_eq_affine_thetaCaratheodory (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ)
    {β : ℝ} (hβ : β < 1) (f : ℂ → ℂ) (w : ℂ) :
    ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w =
      (β : ℂ) + ((1 - β : ℝ) : ℂ) * thetaCaratheodory m τ lam gam δ β (biUnivalentInv f) w :=
  ruscheweyhLinearComb_eq_affine_thetaCaratheodory m τ lam gam δ hβ (biUnivalentInv f) w
private lemma taylorCoeffZero_ruscheweyhLinearComb_eq_mul_thetaCaratheodory {m : ℕ} (hm : 1 ≤ m)
    (τ : ℂ) (lam gam : ℝ) (δ : ℕ) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {n : ℕ} (hn : n ≠ 0) :
    taylorCoeffZero (ruscheweyhLinearComb m τ lam gam δ f) n =
      ((1 - β : ℝ) : ℂ) * taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) n := by
  have hp_diff : DifferentiableOn ℂ (thetaCaratheodory m τ lam gam δ β f) (Metric.ball 0 1) := by
    rw [thetaCaratheodory_def]
    exact ((differentiableOn_ruscheweyhLinearComb hm τ lam gam δ hf).sub
      (differentiableOn_const (β : ℂ))).div_const ((1 - β : ℝ) : ℂ)
  let a : ℕ → ℂ := fun k ↦ (if k = 0 then (β : ℂ) else 0) +
    ((1 - β : ℝ) : ℂ) * taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) k
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (ruscheweyhLinearComb m τ lam gam δ f z) := fun z hz ↦ by
    rw [ruscheweyhLinearComb_eq_affine_thetaCaratheodory m τ lam gam δ hβ f z]
    have hβ_sum : HasSum (fun k : ℕ ↦ (if k = 0 then (β : ℂ) else 0) * z ^ k) (β : ℂ) :=
      (hasSum_ite_eq (0 : ℕ) (β : ℂ)).congr_fun fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
    exact (hβ_sum.add ((hasSum_taylorCoeffZero_mul_pow hp_diff hz).mul_left
      ((1 - β : ℝ) : ℂ))).congr_fun fun _ ↦ by dsimp [a]; ring
  simpa [a, hn] using taylorCoeffZero_eq_of_hasSum_on_ball hsum n
end CaratheodoryDef

section CaratheodoryIdentities
variable {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {β : ℝ} {f : ℂ → ℂ}
/-- For `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`, the rescaled forward function
`thetaCaratheodory m τ lam gam δ β f` belongs to `Complex.IsMFoldSymmetricCaratheodory m`. -/
theorem IsInThetaBiUnivalent.isMFoldSymmetricCaratheodory_thetaCaratheodory (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    IsMFoldSymmetricCaratheodory m (thetaCaratheodory m τ lam gam δ β f) := by
  have hm := hf.one_le; have hf_norm := hf.isMFoldBiUnivalent.isNormalizedAnalytic
  have h1β := sub_pos.mpr hβ; have h1β_ne := Complex.ofReal_ne_zero.mpr h1β.ne'
  refine (isMFoldSymmetricCaratheodory_iff_rotational hm).mpr ⟨?_, fun ζ hζ z hz ↦ ?_⟩
  · refine isNormalizedCaratheodory_iff_re_pos.mpr ⟨?_, ?_, fun z hz ↦ ?_⟩
    · rw [thetaCaratheodory_def]
      exact ((differentiableOn_ruscheweyhLinearComb hm τ lam gam δ hf_norm).sub
        (differentiableOn_const (β : ℂ))).div_const ((1 - β : ℝ) : ℂ)
    · rw [thetaCaratheodory_apply, ruscheweyhLinearComb_zero hm τ lam gam δ hf_norm,
        show (1 : ℂ) - (β : ℂ) = ((1 - β : ℝ) : ℂ) by push_cast; ring, div_self h1β_ne]
    · rw [thetaCaratheodory_apply, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos (sub_pos.mpr (hf.re_forward_gt hz)) (inv_pos.mpr h1β)
  · rw [thetaCaratheodory_apply, thetaCaratheodory_apply,
      ruscheweyhLinearComb_mul_of_pow_eq_one hm τ lam gam δ hf_norm hζ hz]
/-- For `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`,
`thetaCaratheodory m τ lam gam δ β (biUnivalentInv f)` belongs to
`Complex.IsMFoldSymmetricCaratheodory m`. -/
theorem IsInThetaBiUnivalent.isMFoldSymmetricCaratheodory_thetaCaratheodory_inv (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    IsMFoldSymmetricCaratheodory m (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f)) :=
  hf.biUnivalentInv.isMFoldSymmetricCaratheodory_thetaCaratheodory hβ
/-- Convergent $m$-gap series $\beta + (1 - \beta) p(z) - 1 = \sum_{k=0}^\infty (1 - \beta)
p_{m(k+1)} z^{m(k+1)}$ on `ball 0 1` for `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.hasSum_affine_thetaCaratheodory (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((1 - β : ℝ) : ℂ) *
        taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (m * (k + 1)) * z ^ (m * (k + 1)))
      ((β : ℂ) + ((1 - β : ℝ) : ℂ) * thetaCaratheodory m τ lam gam δ β f z - 1) := by
  have hp := hf.isMFoldSymmetricCaratheodory_thetaCaratheodory hβ
  have hp0 := (isNormalizedCaratheodory_iff_re_pos.mp hp.isNormalizedCaratheodory).2.1
  have hs := (hp.hasSum_ball hz).mul_left ((1 - β : ℝ) : ℂ)
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, mul_zero, pow_zero, mul_one, taylorCoeffZero_zero, hp0] at hs
  rw [show ((1 - β : ℝ) : ℂ) * thetaCaratheodory m τ lam gam δ β f z - ((1 - β : ℝ) : ℂ) =
    (β : ℂ) + ((1 - β : ℝ) : ℂ) * thetaCaratheodory m τ lam gam δ β f z - 1 by push_cast; ring]
    at hs
  exact hs.congr_fun fun _ ↦ by ring
/-- Convergent $m$-gap series $\beta + (1 - \beta) q(w) - 1 = \sum_{k=0}^\infty (1 - \beta)
q_{m(k+1)} w^{m(k+1)}$ on `ball 0 1` for `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.hasSum_affine_thetaCaratheodory_inv (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((1 - β : ℝ) : ℂ) *
        taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f))
          (m * (k + 1)) * w ^ (m * (k + 1)))
      ((β : ℂ) + ((1 - β : ℝ) : ℂ) *
        thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f) w - 1) :=
  hf.biUnivalentInv.hasSum_affine_thetaCaratheodory hβ hw
/-- Forward coefficient relation $((\Psi_1(\lambda, \gamma, m)(\delta + 1)) / \tau) a_{m+1} =
(1 - \beta) p_m$ for `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.psiOne_mul_taylorCoeffZero_add_one (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    ((psiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) / τ) * taylorCoeffZero f (m + 1) =
      ((1 - β : ℝ) : ℂ) * taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) m := by
  have hm := hf.one_le; have hf_norm := hf.isMFoldBiUnivalent.isNormalizedAnalytic
  rw [← taylorCoeffZero_ruscheweyhLinearComb_self hm τ lam gam δ hf_norm,
    taylorCoeffZero_ruscheweyhLinearComb_eq_mul_thetaCaratheodory hm τ lam gam δ hβ hf_norm
      (by omega)]
/-- Forward coefficient relation $((\Phi_1(\lambda, \gamma, m)(\delta + 1)(\delta + 2)) / (2\tau))
a_{2m+1} = (1 - \beta) p_{2m}$ for `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.phiOne_mul_taylorCoeffZero_two_mul_add_one (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    ((phiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) / (2 * τ)) *
        taylorCoeffZero f (2 * m + 1) =
      ((1 - β : ℝ) : ℂ) * taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (2 * m) := by
  have hm := hf.one_le; have hf_norm := hf.isMFoldBiUnivalent.isNormalizedAnalytic
  rw [← taylorCoeffZero_ruscheweyhLinearComb_two_mul hm τ lam gam δ hf_norm,
    taylorCoeffZero_ruscheweyhLinearComb_eq_mul_thetaCaratheodory hm τ lam gam δ hβ hf_norm
      (by omega)]
/-- Inverse-branch coefficient relation $-((\Psi_1(\lambda, \gamma, m)(\delta + 1)) / \tau) a_{m+1}
= (1 - \beta) q_m$ for `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.neg_psiOne_mul_taylorCoeffZero_add_one (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    -(((psiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) / τ) * taylorCoeffZero f (m + 1)) =
      ((1 - β : ℝ) : ℂ) *
        taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f)) m := by
  have h := hf.biUnivalentInv.psiOne_mul_taylorCoeffZero_add_one hβ
  rwa [hf.isMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_add_one, mul_neg] at h
/-- Inverse-branch coefficient relation $((\Phi_1(\lambda, \gamma, m)(\delta + 1)(\delta + 2)) /
(2\tau))((m + 1) a_{m+1}^2 - a_{2m+1}) = (1 - \beta) q_{2m}$ for `β < 1`. -/
theorem IsInThetaBiUnivalent.phiOne_mul_inv_taylorCoeffZero_two_mul_add_one (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    ((phiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) / (2 * τ)) *
        (((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) ^ 2 - taylorCoeffZero f (2 * m + 1)) =
      ((1 - β : ℝ) : ℂ) *
        taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f)) (2 * m) := by
  have h := hf.biUnivalentInv.phiOne_mul_taylorCoeffZero_two_mul_add_one hβ
  rwa [hf.isMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_two_mul_add_one] at h
/-- Skew-symmetry $p_m = -q_m$ for `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.taylorCoeffZero_thetaCaratheodory_eq_neg_inv (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) m =
      -taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f)) m :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hβ).ne')
    (by linear_combination -(hf.psiOne_mul_taylorCoeffZero_add_one hβ) -
      hf.neg_psiOne_mul_taylorCoeffZero_add_one hβ)
/-- Squared sum identity $(2 \Psi_1(\lambda, \gamma, m)^2 (\delta + 1)^2 / \tau^2) a_{m+1}^2 =
(1 - \beta)^2 (p_m^2 + q_m^2)$ for `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.two_mul_psiOne_sq_mul_taylorCoeffZero_add_one_sq (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    (2 * (psiOne lam gam m : ℂ) ^ 2 * ((δ + 1 : ℕ) : ℂ) ^ 2 / τ ^ 2) *
        taylorCoeffZero f (m + 1) ^ 2 =
      ((1 - β : ℝ) : ℂ) ^ 2 *
        (taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) m ^ 2 +
          taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f))
            m ^ 2) := by
  have hsq1 : (((psiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) / τ) * taylorCoeffZero f (m + 1)) ^ 2 =
      ((1 - β : ℝ) : ℂ) ^ 2 * taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) m ^ 2 := by
    rw [hf.psiOne_mul_taylorCoeffZero_add_one hβ]; ring
  have hsq2 :
      (-(((psiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) / τ) * taylorCoeffZero f (m + 1))) ^ 2 =
      ((1 - β : ℝ) : ℂ) ^ 2 *
        taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f)) m ^ 2 := by
    rw [hf.neg_psiOne_mul_taylorCoeffZero_add_one hβ]; ring
  linear_combination hsq1 + hsq2
/-- Sum identity $((\Phi_1(\lambda, \gamma, m)(m + 1)(\delta + 1)(\delta + 2)) / (2\tau)) a_{m+1}^2
= (1 - \beta)(p_{2m} + q_{2m})$ for `β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.phiOne_mul_taylorCoeffZero_add_one_sq (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    ((phiOne lam gam m : ℂ) * ((m + 1 : ℕ) : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) /
        (2 * τ)) * taylorCoeffZero f (m + 1) ^ 2 =
      ((1 - β : ℝ) : ℂ) *
        (taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (2 * m) +
          taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f))
            (2 * m)) := by
  linear_combination hf.phiOne_mul_taylorCoeffZero_two_mul_add_one hβ +
    hf.phiOne_mul_inv_taylorCoeffZero_two_mul_add_one hβ
/-- Solved formula $a_{m+1}^2 = \tau^2 (1 - \beta)^2 (p_m^2 + q_m^2) /
(2 (\delta + 1)^2 \Psi_1(\lambda, \gamma, m)^2)$ for `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, `β < 1`. -/
theorem IsInThetaBiUnivalent.taylorCoeffZero_add_one_sq_eq_of_sq_sum (hτ : τ ≠ 0) (hlam : 0 ≤ lam)
    (hgam : 0 ≤ gam) (hβ : β < 1) (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    taylorCoeffZero f (m + 1) ^ 2 =
      τ ^ 2 * ((1 - β : ℝ) : ℂ) ^ 2 *
        (taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) m ^ 2 +
          taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f)) m ^ 2) /
        (2 * ((δ + 1 : ℕ) : ℂ) ^ 2 * (psiOne lam gam m : ℂ) ^ 2) := by
  have hpsi_ne := Complex.ofReal_ne_zero.mpr (psiOne_pos hlam hgam m).ne'
  have hδ1_ne : ((δ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero δ)
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hδ1_ne))
    (pow_ne_zero 2 hpsi_ne))]
  have hmul := congrArg (fun x ↦ τ ^ 2 * x) (hf.two_mul_psiOne_sq_mul_taylorCoeffZero_add_one_sq hβ)
  field_simp [pow_ne_zero 2 hτ] at hmul; linear_combination hmul
/-- Solved formula $a_{m+1}^2 = 2 \tau (1 - \beta) (p_{2m} + q_{2m}) /
((\delta + 1)(\delta + 2)(m + 1) \Phi_1(\lambda, \gamma, m))$ for `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`,
`β < 1`. -/
theorem IsInThetaBiUnivalent.taylorCoeffZero_add_one_sq_eq_of_two_mul_sum (hτ : τ ≠ 0)
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    taylorCoeffZero f (m + 1) ^ 2 =
      2 * τ * ((1 - β : ℝ) : ℂ) *
        (taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (2 * m) +
          taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f)) (2 * m)) /
        (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ)) := by
  have hphi_ne := Complex.ofReal_ne_zero.mpr (phiOne_pos hlam hgam m).ne'
  have hδ1_ne : ((δ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero δ)
  have hδ2_ne : ((δ + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hδ1_ne hδ2_ne) hm1_ne) hphi_ne)]
  have hmul := congrArg (fun x ↦ (2 * τ) * x) (hf.phiOne_mul_taylorCoeffZero_add_one_sq hβ)
  field_simp [mul_ne_zero two_ne_zero hτ] at hmul; linear_combination hmul
/-- Difference identity between the $(2m)$-th forward and inverse Carathéodory coefficients for
`β < 1` and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.phiOne_mul_sub_taylorCoeffZero_two_mul_add_one (hβ : β < 1)
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) / τ) *
        taylorCoeffZero f (2 * m + 1) -
      (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) /
          (2 * τ)) * taylorCoeffZero f (m + 1) ^ 2 =
      ((1 - β : ℝ) : ℂ) *
        (taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (2 * m) -
          taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f))
            (2 * m)) := by
  linear_combination hf.phiOne_mul_taylorCoeffZero_two_mul_add_one hβ -
    hf.phiOne_mul_inv_taylorCoeffZero_two_mul_add_one hβ
/-- Decomposition formula for $a_{2m+1}$ in terms of $p_m^2 + q_m^2$ and $p_{2m} - q_{2m}$ for
`τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, `β < 1`, and `f ∈ IsInThetaBiUnivalent m τ lam gam δ β`. -/
theorem IsInThetaBiUnivalent.taylorCoeffZero_two_mul_add_one_eq_add (hτ : τ ≠ 0) (hlam : 0 ≤ lam)
    (hgam : 0 ≤ gam) (hβ : β < 1) (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    taylorCoeffZero f (2 * m + 1) =
      τ ^ 2 * ((1 - β : ℝ) : ℂ) ^ 2 * ((m + 1 : ℕ) : ℂ) *
          (taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) m ^ 2 +
            taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f)) m ^ 2) /
          (4 * ((δ + 1 : ℕ) : ℂ) ^ 2 * (psiOne lam gam m : ℂ) ^ 2) +
        τ * ((1 - β : ℝ) : ℂ) *
          (taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (2 * m) -
            taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f))
              (2 * m)) /
          (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * (phiOne lam gam m : ℂ)) := by
  have hphi_ne := Complex.ofReal_ne_zero.mpr (phiOne_pos hlam hgam m).ne'
  have hpsi_ne := Complex.ofReal_ne_zero.mpr (psiOne_pos hlam hgam m).ne'
  have hδ1_ne : ((δ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero δ)
  have hδ2_ne : ((δ + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : taylorCoeffZero f (2 * m + 1) =
      ((m + 1 : ℕ) : ℂ) / 2 * taylorCoeffZero f (m + 1) ^ 2 +
        τ * ((1 - β : ℝ) : ℂ) *
          (taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (2 * m) -
            taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (Complex.biUnivalentInv f))
              (2 * m)) /
          (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * (phiOne lam gam m : ℂ)) := by
    have hden := mul_ne_zero (mul_ne_zero hδ1_ne hδ2_ne) hphi_ne
    have hmul := congrArg (fun x ↦ τ * x) (hf.phiOne_mul_sub_taylorCoeffZero_two_mul_add_one hβ)
    field_simp [hτ, hden] at hmul ⊢; linear_combination hmul
  rw [hrel, hf.taylorCoeffZero_add_one_sq_eq_of_sq_sum hτ hlam hgam hβ]
  congr 1; field_simp [hδ1_ne, hpsi_ne]; ring
/-- Direct solved formula $a_{2m+1} = 2 \tau (1 - \beta) p_{2m} /
((\delta + 1)(\delta + 2) \Phi_1(\lambda, \gamma, m))$ for `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`,
`β < 1`. -/
theorem IsInThetaBiUnivalent.taylorCoeffZero_two_mul_add_one_eq (hτ : τ ≠ 0) (hlam : 0 ≤ lam)
    (hgam : 0 ≤ gam) (hβ : β < 1) (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    taylorCoeffZero f (2 * m + 1) =
      2 * τ * ((1 - β : ℝ) : ℂ) *
        taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (2 * m) /
        (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * (phiOne lam gam m : ℂ)) := by
  have hphi_ne := Complex.ofReal_ne_zero.mpr (phiOne_pos hlam hgam m).ne'
  have hδ1_ne : ((δ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero δ)
  have hδ2_ne : ((δ + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hδ1_ne hδ2_ne) hphi_ne)]
  have hmul := congrArg (fun x ↦ (2 * τ) * x) (hf.phiOne_mul_taylorCoeffZero_two_mul_add_one hβ)
  field_simp [mul_ne_zero two_ne_zero hτ] at hmul; linear_combination hmul

end CaratheodoryIdentities

/-! ### Section 3: General Coefficient Bounds on $|a_{m+1}|$ and $|a_{2m+1}|$ -/

section MainBounds

private lemma real_sqrt_four : Real.sqrt 4 = (2 : ℝ) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
/-- Upper bound on the $(m + 1)$-th Taylor–Maclaurin coefficient `‖taylorCoeffZero f (m + 1)‖` for
`f ∈ IsInThetaBiUnivalent m τ lam gam δ β` with `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤
      min (2 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) *
          (1 + (m : ℝ) * (lam + gam) + lam * gam * (((m + 1 : ℕ) : ℝ) ^ 2 + 1))))
        (2 * Real.sqrt (2 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) *
          ((m + 1 : ℕ) : ℝ) * phiOne lam gam m))) := by
  have hm := hf.one_le; have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  have hpsi_pos : 0 < psiOne lam gam m := psiOne_pos hlam hgam m
  have hphi_pos : 0 < phiOne lam gam m := phiOne_pos hlam hgam m
  have hp := (hf.isMFoldSymmetricCaratheodory_thetaCaratheodory hβ).isNormalizedCaratheodory
  have hq := (hf.isMFoldSymmetricCaratheodory_thetaCaratheodory_inv hβ).isNormalizedCaratheodory
  refine le_min ?_ ?_
  · have h39 := congrArg norm (hf.psiOne_mul_taylorCoeffZero_add_one hβ)
    rw [norm_mul, norm_div, norm_mul, norm_real, Real.norm_of_nonneg hpsi_pos.le, norm_natCast,
      norm_mul, norm_real, Real.norm_of_nonneg h1β.le] at h39
    have hpm_le := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp hm
    have hprod_le : (psiOne lam gam m * ((δ + 1 : ℕ) : ℝ) / ‖τ‖) *
        ‖taylorCoeffZero f (m + 1)‖ ≤ (1 - β) * 2 :=
      h39.trans_le (mul_le_mul_of_nonneg_left hpm_le h1β.le)
    rw [show 1 + (m : ℝ) * (lam + gam) + lam * gam * (((m + 1 : ℕ) : ℝ) ^ 2 + 1) =
      psiOne lam gam m by rw [psiOne_apply]; ring, le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hτ_pos] at hprod_le; linarith
  · have h317 := congrArg norm (hf.taylorCoeffZero_add_one_sq_eq_of_two_mul_sum hτ hlam hgam hβ)
    rw [norm_pow, norm_div, norm_mul, norm_mul, norm_mul, norm_ofNat, norm_real,
      Real.norm_of_nonneg h1β.le, norm_mul, norm_mul, norm_mul, norm_natCast, norm_natCast,
      norm_natCast, norm_real, Real.norm_of_nonneg hphi_pos.le] at h317
    have hp2m := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp (k := 2 * m) (by omega)
    have hq2m := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hq (k := 2 * m) (by omega)
    have hsum_le : ‖taylorCoeffZero (thetaCaratheodory m τ lam gam δ β f) (2 * m) +
        taylorCoeffZero (thetaCaratheodory m τ lam gam δ β (biUnivalentInv f)) (2 * m)‖ ≤ 4 :=
      (norm_add_le _ _).trans (by linarith)
    have hsq_le : ‖taylorCoeffZero f (m + 1)‖ ^ 2 ≤
        4 * (2 * ‖τ‖ * (1 - β) /
          (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * phiOne lam gam m)) := by
      rw [h317]
      have hnum := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * ‖τ‖ * (1 - β))
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      real_sqrt_four] at hsqrt
/-- Upper bound on the $(2m + 1)$-th Taylor–Maclaurin coefficient
`‖taylorCoeffZero f (2 * m + 1)‖` for `f ∈ IsInThetaBiUnivalent m τ lam gam δ β` with `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent {m : ℕ} {τ : ℂ}
    (hτ : τ ≠ 0) {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {β : ℝ} (hβ : β < 1)
    {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m τ lam gam δ β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤
      4 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * phiOne lam gam m) := by
  have hm := hf.one_le; have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  have hphi_pos : 0 < phiOne lam gam m := phiOne_pos hlam hgam m
  have hp := (hf.isMFoldSymmetricCaratheodory_thetaCaratheodory hβ).isNormalizedCaratheodory
  have h320 := congrArg norm (hf.taylorCoeffZero_two_mul_add_one_eq hτ hlam hgam hβ)
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg h1β.le,
    norm_mul, norm_mul, norm_natCast, norm_natCast, norm_real,
    Real.norm_of_nonneg hphi_pos.le] at h320
  have hp2m := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp (k := 2 * m) (by omega)
  have hnum := mul_le_mul_of_nonneg_left hp2m (by positivity : 0 ≤ 2 * ‖τ‖ * (1 - β))
  rw [h320]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end MainBounds

/-! ### Section 4: Specializations, Corollaries, and Bound Comparisons -/

section CorollariesAndComparisons

/-- Bound on `‖taylorCoeffZero f (m + 1)‖` for `f ∈ IsInThetaBiUnivalent m τ lam gam 0 β` with
`τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_zero {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam gam 0 β f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤
      min (2 * ‖τ‖ * (1 - β) /
          (1 + (m : ℝ) * (lam + gam) + lam * gam * (((m + 1 : ℕ) : ℝ) ^ 2 + 1)))
        (2 * Real.sqrt (‖τ‖ * (1 - β) / (((m + 1 : ℕ) : ℝ) *
          (1 + 2 * (m : ℝ) * (lam + gam) + lam * gam * (((2 * m + 1 : ℕ) : ℝ) ^ 2 + 1))))) := by
  refine (norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent hτ hlam hgam hβ hf).trans_eq ?_
  rw [phiOne_apply]; congr 1
  · push_cast; ring
  · congr 2; push_cast; field_simp
/-- Bound on `‖taylorCoeffZero f (2 * m + 1)‖` for `f ∈ IsInThetaBiUnivalent m τ lam gam 0 β` with
`τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_zero {m : ℕ} {τ : ℂ}
    (hτ : τ ≠ 0) {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1)
    {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m τ lam gam 0 β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤ 2 * ‖τ‖ * (1 - β) /
        (1 + 2 * (m : ℝ) * (lam + gam) + lam * gam * (((2 * m + 1 : ℕ) : ℝ) ^ 2 + 1)) := by
  refine
    (norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent hτ hlam hgam hβ hf).trans_eq ?_
  have hphi := phiOne_pos hlam hgam m
  rw [phiOne_apply] at hphi ⊢; push_cast; field_simp; ring
/-- Bound on `‖taylorCoeffZero f (m + 1)‖` for `f ∈ IsInThetaBiUnivalent m τ lam 0 0 β` with
`τ ≠ 0`, `0 ≤ lam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_zero_zero {m : ℕ} {τ : ℂ}
    (hτ : τ ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam 0 0 β f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤ min (2 * ‖τ‖ * (1 - β) / (1 + (m : ℝ) * lam))
        (2 * Real.sqrt (‖τ‖ * (1 - β) / (((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam)))) := by
  refine (norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_zero hτ hlam le_rfl hβ
    hf).trans_eq ?_
  congr 1 <;> [ring; (congr 2; ring)]
/-- Bound on `‖taylorCoeffZero f (2 * m + 1)‖` for `f ∈ IsInThetaBiUnivalent m τ lam 0 0 β` with
`τ ≠ 0`, `0 ≤ lam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_zero_zero {m : ℕ} {τ : ℂ}
    (hτ : τ ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam 0 0 β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤ 2 * ‖τ‖ * (1 - β) / (1 + 2 * (m : ℝ) * lam) :=
  (norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_zero hτ hlam le_rfl hβ
    hf).trans_eq (by ring)
/-- Bound on `‖taylorCoeffZero f (m + 1)‖` for `f ∈ IsInThetaBiUnivalent m 1 lam 0 0 β` with
`0 ≤ lam` and `β < 1`. -/
theorem norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_one_zero_zero {m : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m 1 lam 0 0 β f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤ min (2 * (1 - β) / (1 + (m : ℝ) * lam))
        (2 * Real.sqrt ((1 - β) / (((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam)))) := by
  simpa [norm_one] using
    norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_zero_zero one_ne_zero hlam hβ hf
/-- Bound on `‖taylorCoeffZero f (2 * m + 1)‖` for `f ∈ IsInThetaBiUnivalent m 1 lam 0 0 β` with
`0 ≤ lam` and `β < 1`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_one_zero_zero {m : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m 1 lam 0 0 β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤ 2 * (1 - β) / (1 + 2 * (m : ℝ) * lam) := by
  simpa [norm_one] using
    norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_zero_zero one_ne_zero hlam hβ hf
/-- Bound on `‖taylorCoeffZero f (m + 1)‖` for `f ∈ IsInThetaBiUnivalent m 1 1 0 0 β` (`β < 1`). -/
theorem norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_one_one_zero_zero {m : ℕ} {β : ℝ}
    (hβ : β < 1) {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m 1 1 0 0 β f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤ min (2 * (1 - β) / (1 + (m : ℝ)))
        (2 * Real.sqrt ((1 - β) / (((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ))))) := by
  simpa using
    norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_one_zero_zero zero_le_one hβ hf
/-- Bound on `‖taylorCoeffZero f (2 * m + 1)‖` for `f ∈ IsInThetaBiUnivalent m 1 1 0 0 β`
(`β < 1`). -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_one_one_zero_zero {m : ℕ}
    {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m 1 1 0 0 β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤ 2 * (1 - β) / (1 + 2 * (m : ℝ)) := by
  simpa using
    norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_one_zero_zero zero_le_one hβ hf
/-- Bound on `‖taylorCoeffZero f 2‖` for `f ∈ IsInThetaBiUnivalent 1 τ lam gam δ β` with `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 τ lam gam δ β f) :
    ‖taylorCoeffZero f 2‖ ≤
      min (2 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) * (1 + lam + gam + 5 * lam * gam)))
        (2 * Real.sqrt (‖τ‖ * (1 - β) /
          (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * (1 + 2 * (lam + gam + 5 * lam * gam))))) := by
  refine (norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent hτ hlam hgam hβ hf).trans_eq ?_
  rw [phiOne_one]; congr 1 <;> [ (push_cast; ring); (congr 2; push_cast; field_simp) ]
/-- Bound on `‖taylorCoeffZero f 3‖` for `f ∈ IsInThetaBiUnivalent 1 τ lam gam δ β` with `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 τ lam gam δ β f) :
    ‖taylorCoeffZero f 3‖ ≤ 4 * ‖τ‖ * (1 - β) /
        (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * (1 + 2 * (lam + gam + 5 * lam * gam))) := by
  have h := norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent hτ hlam hgam hβ hf
  rwa [show 2 * 1 + 1 = 3 from rfl, phiOne_one] at h
/-- Bound on `‖taylorCoeffZero f 2‖` for `f ∈ IsInThetaBiUnivalent 1 τ lam gam 0 β` with `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_zero {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 τ lam gam 0 β f) :
    ‖taylorCoeffZero f 2‖ ≤ min (2 * ‖τ‖ * (1 - β) / (1 + lam + gam + 5 * lam * gam))
        (Real.sqrt (2 * ‖τ‖ * (1 - β) / (1 + 2 * (lam + gam + 5 * lam * gam)))) := by
  refine (norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one hτ hlam hgam hβ hf).trans_eq ?_
  congr 1
  · push_cast; ring
  · nth_rw 1 [← real_sqrt_four]; rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; push_cast; field_simp; ring
/-- Bound on `‖taylorCoeffZero f 3‖` for `f ∈ IsInThetaBiUnivalent 1 τ lam gam 0 β` with `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_zero {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 τ lam gam 0 β f) :
    ‖taylorCoeffZero f 3‖ ≤ 2 * ‖τ‖ * (1 - β) / (1 + 2 * (lam + gam + 5 * lam * gam)) :=
  (norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one hτ hlam hgam hβ hf).trans_eq
    (by push_cast; field_simp; ring)
/-- Bound on `‖taylorCoeffZero f 2‖` for `f ∈ IsInThetaBiUnivalent 1 1 lam 0 0 β` with `0 ≤ lam`
and `β < 1`. -/
theorem norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_one_zero_zero {lam : ℝ}
    (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 1 lam 0 0 β f) :
    ‖taylorCoeffZero f 2‖ ≤
      min (2 * (1 - β) / (1 + lam)) (Real.sqrt (2 * (1 - β) / (1 + 2 * lam))) := by
  refine (norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_zero one_ne_zero hlam le_rfl hβ
    hf).trans_eq ?_
  rw [norm_one]; congr 1 <;> [ring; (congr 1; ring)]
/-- Bound on `‖taylorCoeffZero f 3‖` for `f ∈ IsInThetaBiUnivalent 1 1 lam 0 0 β` with `0 ≤ lam`
and `β < 1`. -/
theorem norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_one_zero_zero {lam : ℝ}
    (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 1 lam 0 0 β f) :
    ‖taylorCoeffZero f 3‖ ≤ 2 * (1 - β) / (1 + 2 * lam) :=
  (norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_zero one_ne_zero hlam le_rfl hβ
    hf).trans_eq (by rw [norm_one]; ring)
/-- Bound on `‖taylorCoeffZero f 2‖` for `f ∈ IsInThetaBiUnivalent 1 1 1 0 0 β` (`β < 1`). -/
theorem norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_one_one_zero_zero {β : ℝ}
    (hβ : β < 1) {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent 1 1 1 0 0 β f) :
    ‖taylorCoeffZero f 2‖ ≤ min (1 - β) (Real.sqrt (2 * (1 - β) / 3)) := by
  refine (norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_one_zero_zero zero_le_one hβ
    hf).trans_eq ?_
  congr 1 <;> [ring; (congr 1; ring)]
/-- Bound on `‖taylorCoeffZero f 3‖` for `f ∈ IsInThetaBiUnivalent 1 1 1 0 0 β` (`β < 1`). -/
theorem norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_one_one_zero_zero {β : ℝ}
    (hβ : β < 1) {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent 1 1 1 0 0 β f) :
    ‖taylorCoeffZero f 3‖ ≤ 2 * (1 - β) / 3 :=
  (norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_one_zero_zero zero_le_one hβ
    hf).trans_eq (by ring)
/-- Strict improvement of the direct $(2m + 1)$-th bound over the two-term quadratic-plus-linear
estimate whenever `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and `β < 1`. -/
theorem two_mul_add_one_bound_lt_sq_sum_bound (m : ℕ) {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (δ : ℕ) {β : ℝ} (hβ : β < 1) :
    4 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * phiOne lam gam m) <
      2 * ‖τ‖ ^ 2 * (1 - β) ^ 2 * ((m + 1 : ℕ) : ℝ) /
          (((δ + 1 : ℕ) : ℝ) ^ 2 * (psiOne lam gam m) ^ 2) +
        4 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * phiOne lam gam m) := by
  have hτ_pos := norm_pos_iff.mpr hτ; have h1β := sub_pos.mpr hβ
  have hpsi := psiOne_pos hlam hgam m
  linarith [show 0 < 2 * ‖τ‖ ^ 2 * (1 - β) ^ 2 * ((m + 1 : ℕ) : ℝ) /
    (((δ + 1 : ℕ) : ℝ) ^ 2 * (psiOne lam gam m) ^ 2) by positivity]
/-- At `δ = 0`, the specialized $(2m + 1)$-th bound `2 * ‖τ‖ * (1 - β) / phiOne lam gam m` is
strictly smaller than the two-term bound containing the quadratic remainder
`2 * ‖τ‖ ^ 2 * (1 - β) ^ 2 * (m + 1) / (psiOne lam gam m) ^ 2` for `τ ≠ 0`, `0 ≤ lam`,
`0 ≤ gam`, and `β < 1`. -/
theorem two_mul_add_one_zero_bound_lt_sq_sum_bound (m : ℕ) {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1) :
    2 * ‖τ‖ * (1 - β) / phiOne lam gam m <
      2 * ‖τ‖ ^ 2 * (1 - β) ^ 2 * ((m + 1 : ℕ) : ℝ) / (psiOne lam gam m) ^ 2 +
        2 * ‖τ‖ * (1 - β) / phiOne lam gam m := by
  have hτ_pos := norm_pos_iff.mpr hτ; have h1β := sub_pos.mpr hβ
  have hpsi := psiOne_pos hlam hgam m
  linarith [show 0 < 2 * ‖τ‖ ^ 2 * (1 - β) ^ 2 * ((m + 1 : ℕ) : ℝ) /
    (psiOne lam gam m) ^ 2 by positivity]
/-- Whenever `(1 - β) * ‖τ‖ * (δ + 2) * (m + 1) * phiOne lam gam m < 2 * (δ + 1) * psiOne^2` with
`τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and `β < 1`, the `min` bound on $|a_{m+1}|$ is strictly smaller
than its square-root branch alone. -/
theorem add_one_min_bound_lt_sqrt_bound {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {β : ℝ} (hβ : β < 1)
    (hreg : (1 - β) * ‖τ‖ * ((δ + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * phiOne lam gam m <
      2 * ((δ + 1 : ℕ) : ℝ) * (psiOne lam gam m) ^ 2) :
    min (2 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) * psiOne lam gam m))
        (2 * Real.sqrt (2 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) *
          ((m + 1 : ℕ) : ℝ) * phiOne lam gam m))) <
      2 * Real.sqrt (2 * ‖τ‖ * (1 - β) / (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) *
        ((m + 1 : ℕ) : ℝ) * phiOne lam gam m)) := by
  refine min_lt_iff.mpr (Or.inl ?_)
  have hτ_pos := norm_pos_iff.mpr hτ; have h1β := sub_pos.mpr hβ
  have hpsi := psiOne_pos hlam hgam m; have hphi := phiOne_pos hlam hgam m
  set D1 := ((δ + 1 : ℕ) : ℝ) * psiOne lam gam m
  set D2 := ((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * phiOne lam gam m
  have hD1 : 0 < D1 := by positivity
  have hD2 : 0 < D2 := by positivity
  have hsq : (2 * ‖τ‖ * (1 - β) / D1) ^ 2 < (2 * Real.sqrt (2 * ‖τ‖ * (1 - β) / D2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow,
      show (2 : ℝ) ^ 2 * (2 * ‖τ‖ * (1 - β) / D2) = 8 * ‖τ‖ * (1 - β) / D2 by ring,
      div_lt_div_iff₀ (pow_pos hD1 2) hD2]
    dsimp only [D1, D2]
    linarith [mul_lt_mul_of_pos_left hreg
      (by positivity : 0 < 4 * ‖τ‖ * (1 - β) * ((δ + 1 : ℕ) : ℝ))]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
/-- For `f ∈ IsInThetaBiUnivalent 1 1 1 0 0 β` with `β < 1`, the third-coefficient bound
`2 * (1 - β) / 3` is strictly smaller than `(1 - β) * (5 - 3 * β) / 3`. -/
theorem three_bound_lt_quadratic_bound {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 1 1 0 0 β f) :
    ‖taylorCoeffZero f 3‖ < (1 - β) * (5 - 3 * β) / 3 :=
  (norm_taylorCoeffZero_three_le_of_isInThetaBiUnivalent_one_one_one_zero_zero hβ hf).trans_lt
    (by nlinarith [sq_pos_of_pos (sub_pos.mpr hβ)])
/-- For `f ∈ IsInThetaBiUnivalent 1 1 1 0 0 β` in the regime `1 / 3 < β` and `β < 1`, the
second-coefficient `min` bound is strictly smaller than `Real.sqrt (2 * (1 - β) / 3)`. -/
theorem two_min_bound_lt_sqrt_bound {β : ℝ} (hβ_low : 1 / 3 < β) (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 1 1 0 0 β f) :
    ‖taylorCoeffZero f 2‖ < Real.sqrt (2 * (1 - β) / 3) := by
  refine (norm_taylorCoeffZero_two_le_of_isInThetaBiUnivalent_one_one_one_zero_zero hβ
    hf).trans_lt (min_lt_iff.mpr (Or.inl ?_))
  have h1β := sub_pos.mpr hβ
  refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by positivity)]; nlinarith
/-- Remark 3 ($\delta = 0$): whenever
`(1 - β) * ‖τ‖ * ((m + 1 : ℕ) : ℝ) * phiOne lam gam m < (psiOne lam gam m) ^ 2` with `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `β < 1`, `‖taylorCoeffZero f (m + 1)‖` is strictly smaller than the
square-root branch `2 * Real.sqrt (‖τ‖ * (1 - β) / (((m + 1 : ℕ) : ℝ) * phiOne lam gam m))`. -/
theorem add_one_zero_min_bound_lt_sqrt_bound {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1)
    (hreg : (1 - β) * ‖τ‖ * ((m + 1 : ℕ) : ℝ) * phiOne lam gam m < (psiOne lam gam m) ^ 2)
    {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m τ lam gam 0 β f) :
    ‖taylorCoeffZero f (m + 1)‖ <
      2 * Real.sqrt (‖τ‖ * (1 - β) / (((m + 1 : ℕ) : ℝ) * phiOne lam gam m)) := by
  have h01 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
  have h02 : ((0 + 2 : ℕ) : ℝ) = 2 := by norm_num
  have hlt := add_one_min_bound_lt_sqrt_bound (m := m) hτ hlam hgam (δ := 0) hβ
    (by rw [h01, h02]; linarith)
  have hle := norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent_zero hτ hlam hgam hβ hf
  have h1 : 1 + (m : ℝ) * (lam + gam) + lam * gam * (((m + 1 : ℕ) : ℝ) ^ 2 + 1) =
      ((0 + 1 : ℕ) : ℝ) * psiOne lam gam m := by
    rw [psiOne_apply, h01]; ring
  have hphi : 1 + 2 * (m : ℝ) * (lam + gam) + lam * gam * (((2 * m + 1 : ℕ) : ℝ) ^ 2 + 1) =
      phiOne lam gam m := by
    rw [phiOne_apply]; ring
  have hden : ((m + 1 : ℕ) : ℝ) * phiOne lam gam m ≠ 0 := by
    have := phiOne_pos hlam hgam m; positivity
  have h3 : 2 * ‖τ‖ * (1 - β) / (((0 + 1 : ℕ) : ℝ) * ((0 + 2 : ℕ) : ℝ) *
      ((m + 1 : ℕ) : ℝ) * phiOne lam gam m) =
      ‖τ‖ * (1 - β) / (((m + 1 : ℕ) : ℝ) * phiOne lam gam m) := by
    rw [h01, h02]; field_simp [hden]
  have hle' : ‖taylorCoeffZero f (m + 1)‖ ≤
      min (2 * ‖τ‖ * (1 - β) / (((0 + 1 : ℕ) : ℝ) * psiOne lam gam m))
        (2 * Real.sqrt (‖τ‖ * (1 - β) / (((m + 1 : ℕ) : ℝ) * phiOne lam gam m))) := by
    rw [← h1, ← hphi]; exact hle
  rw [h3] at hlt
  exact hle'.trans_lt hlt
/-- Remark 3 ($\delta = 0$): for `f ∈ IsInThetaBiUnivalent m τ lam gam 0 β` with `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `β < 1`, `‖taylorCoeffZero f (2 * m + 1)‖` is strictly smaller than the
two-term quadratic-plus-linear estimate. -/
theorem two_mul_add_one_zero_lt_sq_sum {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam gam 0 β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ <
      2 * ‖τ‖ ^ 2 * (1 - β) ^ 2 * ((m + 1 : ℕ) : ℝ) / (psiOne lam gam m) ^ 2 +
        2 * ‖τ‖ * (1 - β) / phiOne lam gam m := by
  have hle :=
    norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_zero hτ hlam hgam hβ hf
  have hphi : 1 + 2 * (m : ℝ) * (lam + gam) + lam * gam * (((2 * m + 1 : ℕ) : ℝ) ^ 2 + 1) =
      phiOne lam gam m := by
    rw [phiOne_apply]; ring
  rw [hphi] at hle
  exact hle.trans_lt (two_mul_add_one_zero_bound_lt_sq_sum_bound m hτ hlam hgam hβ)
/-- Remark 4 ($\delta = 0, \gamma = 0$, Corollary 2 vs `[A21, Theorem 3.1]`): whenever
`(1 - β) * ‖τ‖ * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam) < (1 + (m : ℝ) * lam) ^ 2` with
`τ ≠ 0`, `0 ≤ lam`, and `β < 1`, `‖taylorCoeffZero f (m + 1)‖` is strictly smaller than the
square-root branch. -/
theorem add_one_zero_zero_min_bound_lt_sqrt_bound {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {lam : ℝ}
    (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1)
    (hreg : (1 - β) * ‖τ‖ * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam) <
      (1 + (m : ℝ) * lam) ^ 2)
    {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m τ lam 0 0 β f) :
    ‖taylorCoeffZero f (m + 1)‖ <
      2 * Real.sqrt (‖τ‖ * (1 - β) / (((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam))) := by
  have h := add_one_zero_min_bound_lt_sqrt_bound hτ hlam le_rfl hβ
    (by rwa [phiOne_zero_right, psiOne_zero_right]) hf
  rwa [phiOne_zero_right] at h
/-- Remark 4 ($\delta = 0, \gamma = 0$, Corollary 2 vs `[A21, Theorem 3.1]`): for
`f ∈ IsInThetaBiUnivalent m τ lam 0 0 β` with `τ ≠ 0`, `0 ≤ lam`, and `β < 1`,
`‖taylorCoeffZero f (2 * m + 1)‖` is strictly smaller than the two-term bound. -/
theorem two_mul_add_one_zero_zero_lt_sq_sum {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {lam : ℝ}
    (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m τ lam 0 0 β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ <
      2 * ‖τ‖ ^ 2 * (1 - β) ^ 2 * ((m + 1 : ℕ) : ℝ) / (1 + (m : ℝ) * lam) ^ 2 +
        2 * ‖τ‖ * (1 - β) / (1 + 2 * (m : ℝ) * lam) := by
  have h := two_mul_add_one_zero_lt_sq_sum hτ hlam le_rfl hβ hf
  rwa [phiOne_zero_right, psiOne_zero_right] at h
/-- Remark 5 ($\delta = 0, \gamma = 0, \tau = 1$, Corollary 3 vs `[A22, Theorem 2]`): whenever
`(1 - β) * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam) < (1 + (m : ℝ) * lam) ^ 2` with
`0 ≤ lam` and `β < 1`, `‖taylorCoeffZero f (m + 1)‖` is strictly smaller than the square-root
branch. -/
theorem add_one_one_zero_zero_min_bound_lt_sqrt_bound {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {β : ℝ} (hβ : β < 1)
    (hreg : (1 - β) * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam) <
      (1 + (m : ℝ) * lam) ^ 2)
    {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m 1 lam 0 0 β f) :
    ‖taylorCoeffZero f (m + 1)‖ <
      2 * Real.sqrt ((1 - β) / (((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * lam))) := by
  simpa [norm_one] using
    add_one_zero_zero_min_bound_lt_sqrt_bound one_ne_zero hlam hβ
      (by simpa [norm_one] using hreg) hf
/-- Remark 5 ($\delta = 0, \gamma = 0, \tau = 1$, Corollary 3 vs `[A22, Theorem 2]`): for
`f ∈ IsInThetaBiUnivalent m 1 lam 0 0 β` with `0 ≤ lam` and `β < 1`,
`‖taylorCoeffZero f (2 * m + 1)‖` is strictly smaller than the two-term bound. -/
theorem two_mul_add_one_one_zero_zero_lt_sq_sum {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {β : ℝ}
    (hβ : β < 1) {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m 1 lam 0 0 β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ <
      2 * (1 - β) ^ 2 * ((m + 1 : ℕ) : ℝ) / (1 + (m : ℝ) * lam) ^ 2 +
        2 * (1 - β) / (1 + 2 * (m : ℝ) * lam) := by
  simpa [norm_one] using two_mul_add_one_zero_zero_lt_sq_sum one_ne_zero hlam hβ hf
/-- Remark 6 ($\delta = 0, \gamma = 0, \tau = 1, \lambda = 1$, Corollary 4 vs
`[A15, Theorem 3]`): for `(m : ℝ) / (1 + 2 * (m : ℝ)) < β` and `β < 1`,
`‖taylorCoeffZero f (m + 1)‖` is strictly smaller than the square-root branch. -/
theorem add_one_one_one_zero_zero_min_bound_lt_sqrt_bound {m : ℕ} {β : ℝ}
    (hβ_low : (m : ℝ) / (1 + 2 * (m : ℝ)) < β) (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent m 1 1 0 0 β f) :
    ‖taylorCoeffZero f (m + 1)‖ <
      2 * Real.sqrt ((1 - β) / (((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ)))) := by
  have hden : (0 : ℝ) < 1 + 2 * (m : ℝ) := by positivity
  have hlt : (m : ℝ) < β * (1 + 2 * (m : ℝ)) := (div_lt_iff₀ hden).mp hβ_low
  have hreg : (1 - β) * ((m + 1 : ℕ) : ℝ) * (1 + 2 * (m : ℝ) * 1) < (1 + (m : ℝ) * 1) ^ 2 := by
    push_cast; nlinarith
  simpa using add_one_one_zero_zero_min_bound_lt_sqrt_bound zero_le_one hβ hreg hf
/-- Remark 6 ($\delta = 0, \gamma = 0, \tau = 1, \lambda = 1$, Corollary 4 vs
`[A15, Theorem 3]`): for `f ∈ IsInThetaBiUnivalent m 1 1 0 0 β` with `β < 1`,
`‖taylorCoeffZero f (2 * m + 1)‖` is strictly smaller than the two-term comparison estimate. -/
theorem two_mul_add_one_one_one_zero_zero_lt_sq_sum {m : ℕ} {β : ℝ} (hβ : β < 1)
    {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent m 1 1 0 0 β f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ <
      2 * (1 - β) ^ 2 / (1 + (m : ℝ)) + 2 * (1 - β) / (1 + 2 * (m : ℝ)) := by
  have h1β := sub_pos.mpr hβ
  have hpos : 0 < 2 * (1 - β) ^ 2 / (1 + (m : ℝ)) := by positivity
  linarith [norm_taylorCoeffZero_two_mul_add_one_le_of_isInThetaBiUnivalent_one_one_zero_zero hβ hf]
/-- Remark 9 ($m = 1, \delta = 0$, Corollary 7 vs `[A20, Corollary 3.1]`): whenever
`2 * (1 - β) * ‖τ‖ * (1 + 2 * (lam + gam + 5 * lam * gam)) < (1 + lam + gam + 5 * lam * gam) ^ 2`
with `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and `β < 1`, `‖taylorCoeffZero f 2‖` is strictly smaller than
`Real.sqrt (2 * ‖τ‖ * (1 - β) / (1 + 2 * (lam + gam + 5 * lam * gam)))`. -/
theorem two_one_zero_min_bound_lt_sqrt_bound {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1)
    (hreg : 2 * (1 - β) * ‖τ‖ * (1 + 2 * (lam + gam + 5 * lam * gam)) <
      (1 + lam + gam + 5 * lam * gam) ^ 2)
    {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent 1 τ lam gam 0 β f) :
    ‖taylorCoeffZero f 2‖ <
      Real.sqrt (2 * ‖τ‖ * (1 - β) / (1 + 2 * (lam + gam + 5 * lam * gam))) := by
  have h11 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  have hreg' : (1 - β) * ‖τ‖ * ((1 + 1 : ℕ) : ℝ) * phiOne lam gam 1 < (psiOne lam gam 1) ^ 2 := by
    rw [phiOne_one, psiOne_one, h11]; linarith
  have h := add_one_zero_min_bound_lt_sqrt_bound hτ hlam hgam hβ hreg' hf
  rw [phiOne_one, h11] at h
  have hden : 1 + 2 * (lam + gam + 5 * lam * gam) ≠ 0 := by positivity
  have hsqrt : 2 * Real.sqrt (‖τ‖ * (1 - β) / (2 * (1 + 2 * (lam + gam + 5 * lam * gam)))) =
      Real.sqrt (2 * ‖τ‖ * (1 - β) / (1 + 2 * (lam + gam + 5 * lam * gam))) := by
    nth_rw 1 [← real_sqrt_four]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; field_simp [hden]; ring
  exact h.trans_eq hsqrt
/-- Remark 9 ($m = 1, \delta = 0$, Corollary 7 vs `[A20, Corollary 3.1]`): for
`f ∈ IsInThetaBiUnivalent 1 τ lam gam 0 β` with `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and `β < 1`,
`‖taylorCoeffZero f 3‖` is strictly smaller than the two-term quadratic-plus-linear estimate. -/
theorem three_one_zero_lt_sq_sum {τ : ℂ} (hτ : τ ≠ 0) {lam gam : ℝ} (hlam : 0 ≤ lam)
    (hgam : 0 ≤ gam) {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 τ lam gam 0 β f) :
    ‖taylorCoeffZero f 3‖ <
      4 * ‖τ‖ ^ 2 * (1 - β) ^ 2 / (1 + lam + gam + 5 * lam * gam) ^ 2 +
        2 * ‖τ‖ * (1 - β) / (1 + 2 * (lam + gam + 5 * lam * gam)) := by
  have h := two_mul_add_one_zero_lt_sq_sum hτ hlam hgam hβ hf
  rw [phiOne_one, psiOne_one] at h
  refine h.trans_eq ?_
  push_cast; ring
/-- Remark 10 ($m = 1, \delta = 0, \gamma = 0, \tau = 1$, Corollary 8 vs `[A23, Theorem 3.2]`):
for `0 ≤ lam`, `1 - (1 + lam) ^ 2 / (2 * (1 + 2 * lam)) < β`, and `β < 1`,
`‖taylorCoeffZero f 2‖ < Real.sqrt (2 * (1 - β) / (1 + 2 * lam))`. -/
theorem two_one_one_zero_zero_min_bound_lt_sqrt_bound {lam : ℝ} (hlam : 0 ≤ lam) {β : ℝ}
    (hβ_low : 1 - (1 + lam) ^ 2 / (2 * (1 + 2 * lam)) < β) (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsInThetaBiUnivalent 1 1 lam 0 0 β f) :
    ‖taylorCoeffZero f 2‖ < Real.sqrt (2 * (1 - β) / (1 + 2 * lam)) := by
  have hden : (0 : ℝ) < 2 * (1 + 2 * lam) := by positivity
  have h1 : 1 - β < (1 + lam) ^ 2 / (2 * (1 + 2 * lam)) := by linarith
  have hlt : (1 - β) * (2 * (1 + 2 * lam)) < (1 + lam) ^ 2 := (lt_div_iff₀ hden).mp h1
  have hreg : 2 * (1 - β) * ‖(1 : ℂ)‖ * (1 + 2 * (lam + 0 + 5 * lam * 0)) <
      (1 + lam + 0 + 5 * lam * 0) ^ 2 := by
    rw [norm_one]; linarith
  simpa using two_one_zero_min_bound_lt_sqrt_bound one_ne_zero hlam le_rfl hβ hreg hf
/-- The Möbius map `Complex.biUnivalentGeom 1` ($z \mapsto z / (1 - z)$) belongs to
`IsInThetaBiUnivalent 1 1 0 0 0 (1 / 2)`. -/
theorem isInThetaBiUnivalent_biUnivalentGeom_one :
    IsInThetaBiUnivalent 1 1 0 0 0 (1 / 2) (Complex.biUnivalentGeom 1) := by
  have hc : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hbi : IsBiUnivalent (Complex.biUnivalentGeom 1) := isBiUnivalent_biUnivalentGeom hc
  have hinv_eq : Set.EqOn (Complex.biUnivalentGeom (-1))
      (Complex.biUnivalentInv (Complex.biUnivalentGeom 1)) (Metric.ball 0 1) :=
    (isBiUnivalentInverse_biUnivalentGeom hc).eqOn_biUnivalentInv
  have hre_mobius : ∀ {c : ℂ}, ‖c‖ ≤ 1 → ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 →
      (1 / 2 : ℝ) < ((1 - c * z)⁻¹).re := by
    intro c hc_le z hz _
    have hcz : ‖c‖ * ‖z‖ < 1 :=
      (mul_le_of_le_one_left (norm_nonneg z) hc_le).trans_lt (mem_ball_zero_iff.mp hz)
    have hne : 1 - c * z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (by rw [norm_mul]; exact hcz)).ne_zero
    rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr hne)]
    have hnsq_lt : Complex.normSq (c * z) < 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul]
      have hsq : (‖c‖ * ‖z‖) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hcz (by positivity) (by decide)
      linarith
    have hnsq_eq : Complex.normSq (1 - c * z) =
        1 - 2 * (c * z).re + Complex.normSq (c * z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, zero_sub, neg_mul]
      ring
    rw [Complex.sub_re, Complex.one_re, hnsq_eq]
    linarith
  refine isInThetaBiUnivalent_one_left_one_zero_zero_iff.mpr ⟨hbi, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, (isSchlicht_biUnivalentGeom hc).deriv_zero, Complex.one_re]
      norm_num
    · have hdsl : dslope (Complex.biUnivalentGeom 1) 0 z = (1 - 1 * z)⁻¹ := by
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, biUnivalentGeom_apply,
          biUnivalentGeom_apply, mul_zero, sub_zero, zero_div, sub_zero, div_div,
          mul_comm (1 - 1 * z) z, ← div_div, div_self hz0, one_div]
      rw [hdsl]
      exact hre_mobius hc hz hz0
  · simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same, hbi.isSchlicht_biUnivalentInv.deriv_zero, Complex.one_re]
      norm_num
    · have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hdsl : dslope (Complex.biUnivalentInv (Complex.biUnivalentGeom 1)) 0 w =
          (1 - (-1 : ℂ) * w)⁻¹ := by
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, ← hinv_eq hw, ← hinv_eq h0,
          biUnivalentGeom_apply, biUnivalentGeom_apply, mul_zero, sub_zero, zero_div, sub_zero,
          div_div, mul_comm (1 - (-1 : ℂ) * w) w, ← div_div, div_self hw0, one_div]
      rw [hdsl]
      exact hre_mobius (by simp) hw hw0
/-- Remark 10 ($m = 1, \delta = 0, \gamma = 0, \tau = 1$, Corollary 8 vs `[A23, Theorem 3.2]`):
for `f ∈ IsInThetaBiUnivalent 1 1 lam 0 0 β` with `0 ≤ lam` and `β < 1`,
`‖taylorCoeffZero f 3‖` is strictly smaller than `4 * (1 - β) ^ 2 / (1 + lam) ^ 2 +
2 * (1 - β) / (1 + 2 * lam)`. -/
theorem three_one_one_zero_zero_lt_sq_sum {lam : ℝ} (hlam : 0 ≤ lam) {β : ℝ} (hβ : β < 1)
    {f : ℂ → ℂ} (hf : IsInThetaBiUnivalent 1 1 lam 0 0 β f) :
    ‖taylorCoeffZero f 3‖ <
      4 * (1 - β) ^ 2 / (1 + lam) ^ 2 + 2 * (1 - β) / (1 + 2 * lam) := by
  simpa [norm_one] using three_one_zero_lt_sq_sum one_ne_zero hlam le_rfl hβ hf

end CorollariesAndComparisons

/-! ### Section 5: Intended-Domain Non-Vacuity and Higher-Symmetry Witnesses -/

section NonVacuity

/-- For every `1 ≤ m`, `τ ≠ 0`, `lam gam : ℝ`, `δ : ℕ`, and `β < 1`, there exists a radius
`r ∈ Set.Ioo (0 : ℝ) 1` such that `mFoldBinomialFun m (r : ℂ)` belongs to
`IsInThetaBiUnivalent m τ lam gam δ β` with nonvanishing `(m + 1)`-th and `(2 * m + 1)`-th
Taylor coefficients. -/
theorem exists_mFoldBinomialFun_isInThetaBiUnivalent {m : ℕ} (hm : 1 ≤ m) {τ : ℂ} (hτ : τ ≠ 0)
    (lam gam : ℝ) (δ : ℕ) {β : ℝ} (hβ : β < 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      IsInThetaBiUnivalent m τ lam gam δ β (mFoldBinomialFun m (r : ℂ)) ∧
        taylorCoeffZero (mFoldBinomialFun m (r : ℂ)) (m + 1) ≠ 0 ∧
        taylorCoeffZero (mFoldBinomialFun m (r : ℂ)) (2 * m + 1) ≠ 0 := by
  obtain ⟨r, hr, hpert⟩ :=
    exists_norm_ruscheweyhLinearComb_sub_one_lt hm hτ lam gam δ (sub_pos.mpr hβ)
  have hr_mem : r ∈ Set.Icc (0 : ℝ) r := ⟨hr.1.le, le_rfl⟩
  have hc_norm : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg hr.1.le]
  have hc_le : ‖(r : ℂ)‖ ≤ 1 := hc_norm.trans_le hr.2.le
  have hnc_le : ‖-(r : ℂ)‖ ≤ 1 := by simpa using hc_le
  have hc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_symm := (isMFoldBiUnivalent_mFoldBinomialFun hm hc_le).isMFoldSymmetricAnalytic
  have hg_norm := (isMFoldBiUnivalent_mFoldBinomialFun hm hnc_le).isNormalizedAnalytic
  have hinv := isBiUnivalentInverse_mFoldBinomialFun hm hc_le
  have hre_of_norm : ∀ u : ℂ, ‖u - 1‖ < 1 - β → β < u.re := fun u hu ↦ by
    have hle : -(u - 1).re ≤ ‖u - 1‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.one_re] at hle; linarith
  refine ⟨r, hr, isInThetaBiUnivalent_iff_exists_inverse.mpr
    ⟨mFoldBinomialFun m (-(r : ℂ)), hinv, hf_symm, fun z hz ↦ ?_, fun w hw ↦ ?_⟩, ?_, ?_⟩
  · exact hre_of_norm _ (hpert r hr_mem _ hf_symm.isNormalizedAnalytic
      (fun k _ ↦ (norm_taylorCoeffZero_mFoldBinomialFun_le hm hc_le k).trans_eq (by rw [hc_norm]))
      z hz)
  · exact hre_of_norm _ (hpert r hr_mem _ hg_norm
      (fun k _ ↦ (norm_taylorCoeffZero_mFoldBinomialFun_le hm hnc_le k).trans_eq
        (by rw [norm_neg, hc_norm]))
      w hw)
  · rw [taylorCoeffZero_mFoldBinomialFun_add_one hm hc_le]; exact div_ne_zero hc_ne hm_ne
  · rw [taylorCoeffZero_mFoldBinomialFun_two_mul_add_one hm hc_le]
    exact div_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (pow_ne_zero 2 hc_ne))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm_ne))
/-- Non-vacuity across the full parameter range: for every `1 ≤ m`, `τ ≠ 0`, `lam gam : ℝ`,
`δ : ℕ`, and `β < 1`, there exists `f ∈ IsInThetaBiUnivalent m τ lam gam δ β` with both
`taylorCoeffZero f (m + 1) ≠ 0` and `taylorCoeffZero f (2 * m + 1) ≠ 0`. -/
theorem exists_nontrivial_isInThetaBiUnivalent {m : ℕ} (hm : 1 ≤ m) {τ : ℂ} (hτ : τ ≠ 0)
    (lam gam : ℝ) (δ : ℕ) {β : ℝ} (hβ : β < 1) :
    ∃ f : ℂ → ℂ, IsInThetaBiUnivalent m τ lam gam δ β f ∧
      taylorCoeffZero f (m + 1) ≠ 0 ∧ taylorCoeffZero f (2 * m + 1) ≠ 0 := by
  obtain ⟨r, _, hf, ha1, ha2⟩ := exists_mFoldBinomialFun_isInThetaBiUnivalent hm hτ lam gam δ hβ
  exact ⟨mFoldBinomialFun m (r : ℂ), hf, ha1, ha2⟩
/-- Explicit higher-symmetry ($m = 2$) non-vacuity witness at `τ = 1`, `lam = 1 / 2`,
`gam = 1 / 2`, `δ = 1`, and `β = 1 / 2` with nonvanishing third and fifth Taylor coefficients. -/
theorem exists_nontrivial_isInThetaBiUnivalent_two :
    ∃ f : ℂ → ℂ, IsInThetaBiUnivalent 2 1 (1 / 2) (1 / 2) 1 (1 / 2) f ∧
      taylorCoeffZero f 3 ≠ 0 ∧ taylorCoeffZero f 5 ≠ 0 :=
  exists_nontrivial_isInThetaBiUnivalent (by decide) one_ne_zero (1 / 2) (1 / 2) 1 (by norm_num)
/-- Proper-subclass witness in $\Sigma_2 \setminus \Theta_{\Sigma_2}(1, 1/2, 1/2, 1; 7/8)$:
`mFoldBinomialFun 2 1` is $2$-fold symmetric bi-univalent, yet violates the third-coefficient bound
of `IsInThetaBiUnivalent 2 1 (1 / 2) (1 / 2) 1 (7 / 8)`. -/
theorem not_isInThetaBiUnivalent_mFoldBinomialFun_two_one :
    IsMFoldBiUnivalent 2 (mFoldBinomialFun 2 1) ∧
      ¬ IsInThetaBiUnivalent 2 1 (1 / 2) (1 / 2) 1 (7 / 8) (mFoldBinomialFun 2 1) := by
  have hm : 1 ≤ 2 := by decide
  have hc : ‖(1 : ℂ)‖ ≤ 1 := by simp
  refine ⟨isMFoldBiUnivalent_mFoldBinomialFun hm hc, fun hf ↦ ?_⟩
  have hle := (norm_taylorCoeffZero_add_one_le_of_isInThetaBiUnivalent one_ne_zero
    (by norm_num) (by norm_num) (by norm_num) hf).trans (min_le_left _ _)
  have ha3 : ‖taylorCoeffZero (mFoldBinomialFun 2 1) 3‖ = 1 / 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, taylorCoeffZero_mFoldBinomialFun_add_one hm hc]; norm_num
  rw [show 2 + 1 = 3 from rfl, ha3, norm_one] at hle; norm_num at hle

end NonVacuity

end Papers.arxiv_2304_11571
