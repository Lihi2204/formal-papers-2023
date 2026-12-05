/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders, existence of
   almost linear increments of the Hardy-Littlewood integral and new types of multiplicative
   laws", arXiv:2304.09267, https://arxiv.org/abs/2304.09267. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09267.MultiplicativeLaws

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nonlinear Generating Laws, Theorems 2 & 3, and Printed-Formula Refutations

This module formalizes Sections 1.3, 6, and 7.5 of Jan Moser's paper
*"Jacob's ladders, existence of almost linear increments of the Hardy-Littlewood integral and
new types of multiplicative laws"* (`arXiv:2304.09267`). All general parametric results, Ingham
($a = 1/2$) specializations, nonlinear generating and continuation laws (`(1.17)`, Remarks 5, 19,
and 20 eqs. `(6.3)` and `(6.6)`), discrepancy refutations, and the intended-domain joint witness
use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via the proved theorems
in `PaperLib.NumberTheory.CriticalLineMoments.Moments`, while the $a = 1/3$ Balasubramanian
specializations (`theorem_2_balasubramanian` and `theorem_3_balasubramanian`) use the allowlisted
megatheorem `RiemannZeta.riemannZeta_balasubramanian_secondMoment`
(`PaperLib.NumberTheory.CriticalLineMoments.Balasubramanian`).

## Main declarations

- `Papers.«arxiv-2304.09267».lambda1`, `Papers.«arxiv-2304.09267».lambda2`: the constants
  $\Lambda_1 = 2\gamma - 1 - \ln(2\pi)$ and $\Lambda_2 = \gamma - \ln(2\pi)$
  (eqs. `(1.18)`, `(6.2)`, and `(6.5)`).
- `Papers.«arxiv-2304.09267».nonlinearTransform1`,
  `Papers.«arxiv-2304.09267».nonlinearTransform2`: the nonlinear increment transformations
  $\mathcal{T}_1$ and $\mathcal{T}_2$ (Remarks 19 and 20, eqs. `(6.3)` and `(6.6)`).
- `Papers.«arxiv-2304.09267».zetaMeanSq_jacobsLadderRevIter_pred_eq_mul_log_exp`,
  `Papers.«arxiv-2304.09267».jacobsLadderRevIter_pred_sub_increment_isBigO`,
  `Papers.«arxiv-2304.09267».log_exp_jacobsLadderRevIter_pred_sub_isBigO`: intermediate
  asymptotic identities `(7.7)`–`(7.9)`.
- `Papers.«arxiv-2304.09267».theorem_2`, `Papers.«arxiv-2304.09267».theorem_2_ingham`,
  `Papers.«arxiv-2304.09267».theorem_2_balasubramanian`,
  `Papers.«arxiv-2304.09267».nonlinear_generating_law`,
  `Papers.«arxiv-2304.09267».remark_5_increment_isLittleO_zetaMeanSq`,
  `Papers.«arxiv-2304.09267».remark_19_nonlinearTransform1`,
  `Papers.«arxiv-2304.09267».not_printed_theorem_2`,
  `Papers.«arxiv-2304.09267».not_printed_theorem_2_of_lt`,
  `Papers.«arxiv-2304.09267».not_printed_theorem_2_standard`: repaired Theorem 2 (eq. `(6.1)` with
  `\ln` restored), the nonlinear generating law (eq. `(1.17)`), Remark 5 (the smaller integral
  generates the bigger one), Remark 19 (eq. `(6.3)`), and refutation of the printed omission of
  `\ln`.
- `Papers.«arxiv-2304.09267».theorem_3`, `Papers.«arxiv-2304.09267».theorem_3_ingham`,
  `Papers.«arxiv-2304.09267».theorem_3_balasubramanian`,
  `Papers.«arxiv-2304.09267».remark_20_nonlinearTransform2`,
  `Papers.«arxiv-2304.09267».not_printed_theorem_3`,
  `Papers.«arxiv-2304.09267».not_printed_theorem_3_of_lt`,
  `Papers.«arxiv-2304.09267».not_printed_theorem_3_standard`: repaired Theorem 3 (eq. `(6.4)` with
  `\ln` restored), Remark 20 continuation law (eq. `(6.6)`), and refutation of the printed
  omission of `\ln`.
- `Papers.«arxiv-2304.09267».intended_domain_joint_witness`: joint non-vacuity verification on the
  canonical admissible cutoff `standardLadderCutoff` ($8 y \log y$) and Ingham's exponent
  $a = 1/2$.

## Source correspondence

- `main.tex` (`arXiv:2304.09267`, Sections 1.3, 6, and 7.5).

## Printed-Formula Notes

- Theorem 2 eq. `(6.1)` (`main.tex:698-712`, `arXiv:2304.09267v1`)
  and Theorem 3 eq. `(6.4)` (`main.tex:724-738`,
  `arXiv:2304.09267v1`) omit `\ln` before the braced argument; see `not_printed_theorem_2`,
  `theorem_2`, `not_printed_theorem_3`, and `theorem_3`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09267

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open PaperLib RiemannZeta

/-! ### 1. Constants and Analytic Helpers -/

/-- The constant $\Lambda_1 = 2\gamma - 1 - \ln(2\pi)$ of Theorem 2 (eqs. `(1.18)` and `(6.2)`). -/
noncomputable def lambda1 : ℝ :=
  2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)

/-- Definitional expansion of `lambda1`. -/
theorem lambda1_def :
    lambda1 = 2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi) :=
  rfl

/-- The constant $\Lambda_2 = \gamma - \ln(2\pi)$ of Theorem 3 (eq. `(6.5)`). -/
noncomputable def lambda2 : ℝ :=
  Real.eulerMascheroniConstant - Real.log (2 * Real.pi)

/-- Definitional expansion of `lambda2`. -/
theorem lambda2_def :
    lambda2 = Real.eulerMascheroniConstant - Real.log (2 * Real.pi) :=
  rfl

/-- Nonlinear increment transformation $\mathcal{T}_1$ of Remark 19 (`arXiv:2304.09267`,
eq. `(6.3)`):
$\mathcal{T}_1(x) = \frac{1}{1 - \gamma} x \ln\!\left(\frac{e^{\Lambda_1}}{1 - \gamma} x\right)$.
-/
noncomputable def nonlinearTransform1 (x : ℝ) : ℝ :=
  (1 - Real.eulerMascheroniConstant)⁻¹ * x *
    Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) * x)

/-- Definitional expansion of `nonlinearTransform1`. -/
theorem nonlinearTransform1_def (x : ℝ) :
    nonlinearTransform1 x =
      (1 - Real.eulerMascheroniConstant)⁻¹ * x *
        Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) * x) :=
  rfl

/-- Nonlinear increment continuation transformation $\mathcal{T}_2$ of Remark 20
(`arXiv:2304.09267`, eq. `(6.6)`):
$\mathcal{T}_2(x) = \frac{1}{1 - \gamma} x \ln\!\left(\frac{e^{\Lambda_2}}{1 - \gamma} x\right)$.
-/
noncomputable def nonlinearTransform2 (x : ℝ) : ℝ :=
  (1 - Real.eulerMascheroniConstant)⁻¹ * x *
    Real.log ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) * x)

/-- Definitional expansion of `nonlinearTransform2`. -/
theorem nonlinearTransform2_def (x : ℝ) :
    nonlinearTransform2 x =
      (1 - Real.eulerMascheroniConstant)⁻¹ * x *
        Real.log ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) * x) :=
  rfl

private lemma log_jacobsLadderRevIter_isEquivalent {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    (r : ℕ) :
    (fun T : ℝ ↦ Real.log (jacobsLadderRevIter μ r T)) ~[atTop] Real.log := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  have hbd := (jacobsLadderRevIter_isEquivalent_id hμ r).isLittleO.bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hbd, Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2 / ε),
    eventually_ge_atTop (2 : ℝ)] with T hT hlogT hT2
  have hT0 : 0 < T := by linarith
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0.le] at hT
  dsimp only [Pi.sub_apply, id_eq] at hT
  have hu_lo : (1 / 2 : ℝ) * T ≤ jacobsLadderRevIter μ r T := by linarith [(abs_le.mp hT).1]
  have hu_hi : jacobsLadderRevIter μ r T ≤ (3 / 2 : ℝ) * T := by linarith [(abs_le.mp hT).2]
  have hu0 : 0 < jacobsLadderRevIter μ r T := by linarith
  have h1 : Real.log T - Real.log 2 ≤ Real.log (jacobsLadderRevIter μ r T) := by
    have h := Real.log_le_log (by positivity) hu_lo
    rw [Real.log_mul (by norm_num) hT0.ne', one_div, Real.log_inv] at h
    linarith
  have h2 : Real.log (jacobsLadderRevIter μ r T) ≤ Real.log T + Real.log 2 := by
    have h := Real.log_le_log hu0 (by linarith : jacobsLadderRevIter μ r T ≤ 2 * T)
    rw [Real.log_mul (by norm_num) hT0.ne'] at h
    linarith
  have hlog0 : 0 < Real.log T := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog0.le]
  dsimp only [Pi.sub_apply]
  rw [abs_le]
  have hlog2 : Real.log 2 ≤ ε * Real.log T := by
    have := mul_le_mul_of_nonneg_left hlogT hε.le
    have hne : ε ≠ 0 := hε.ne'
    field_simp [hne] at this
    exact this
  constructor <;> linarith

private lemma zetaMeanSq_jacobsLadderRevIter_isEquivalent {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) :
    (fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ r T)) ~[atTop]
      fun T : ℝ ↦ T * Real.log T :=
  (zetaMeanSq_isEquivalent.comp_tendsto (tendsto_jacobsLadderRevIter_atTop hμ r)).trans
    ((jacobsLadderRevIter_isEquivalent_id hμ r).mul (log_jacobsLadderRevIter_isEquivalent hμ r))

private lemma abs_sub_le_of_mvt {g g' : ℝ → ℝ} {a b M : ℝ}
    (hderiv : ∀ x ∈ Set.Icc (min a b) (max a b), HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Set.Ioo (min a b) (max a b), |g' x| ≤ M) :
    |g b - g a| ≤ M * |b - a| := by
  let aT := min a b
  let bT := max a b
  have hab_eq : |g b - g a| = |g bT - g aT| := by
    rcases le_total a b with hab | hba
    · simp [aT, bT, hab]
    · simp [aT, bT, hba, abs_sub_comm]
  have hab_diff : bT - aT = |b - a| := by
    rcases le_total a b with hab | hba
    · simp [aT, bT, hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    · simp [aT, bT, hba, abs_of_nonpos (sub_nonpos.mpr hba)]
  rw [hab_eq, ← hab_diff]
  rcases eq_or_lt_of_le (min_le_max : aT ≤ bT) with heq | hlt
  · have h_eq : aT = bT := heq
    rw [h_eq]
    simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
    have hdiff_eq : g bT - g aT = g' ξ * (bT - aT) := by
      have hne : bT - aT ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne] at hslope
      exact hslope.symm
    rw [hdiff_eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    exact mul_le_mul_of_nonneg_right (hbound ξ hξ) (sub_nonneg.mpr hlt.le)

private lemma hasDerivAt_mul_log_exp_mul (Λ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log (Real.exp Λ * t)) (Real.log x + (Λ + 1)) x := by
  have hexp : 0 < Real.exp Λ := Real.exp_pos Λ
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp Λ * t) (Real.exp Λ) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.exp Λ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp Λ * t)) x⁻¹ x := by
    have hlog := h1.log (mul_pos hexp hx).ne'
    have hdiv : Real.exp Λ / (Real.exp Λ * x) = x⁻¹ := by
      field_simp [hexp.ne', hx.ne']
    rwa [hdiv] at hlog
  have hprod := (hasDerivAt_id x).mul h2
  have hval : (1 : ℝ) * Real.log (Real.exp Λ * x) + x * x⁻¹ = Real.log x + (Λ + 1) := by
    rw [Real.log_mul hexp.ne' hx.ne', Real.log_exp, mul_inv_cancel₀ hx.ne']
    ring
  exact hval ▸ hprod

private lemma mul_log_exp_mul_sub_isBigO (Λ : ℝ) {u w f : ℝ → ℝ}
    (hu : u ~[atTop] id) (hw : w ~[atTop] u)
    (hf_nn : ∀ᶠ T : ℝ in atTop, 0 ≤ f T)
    (hdiff : (fun T : ℝ ↦ w T - u T) =O[atTop] f) :
    (fun T : ℝ ↦
      w T * Real.log (Real.exp Λ * w T) - u T * Real.log (Real.exp Λ * u T)) =O[atTop]
      fun T : ℝ ↦ f T * Real.log T := by
  let g : ℝ → ℝ := fun x ↦ x * Real.log (Real.exp Λ * x)
  let g' : ℝ → ℝ := fun x ↦ Real.log x + (Λ + 1)
  obtain ⟨C, hC⟩ := hdiff.bound
  have hu_bd := hu.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hw_bd := (hw.trans hu).isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 + |Λ + 1|) * max C 0, ?_⟩
  filter_upwards [hC, hu_bd, hw_bd, hf_nn, eventually_ge_atTop (4 : ℝ)]
    with T hCT huT hwT hfT hT4
  have hT0 : 0 < T := by linarith
  have hlogT1 : 1 ≤ Real.log T := by
    have h12 : (1 : ℝ) ≤ 2 * Real.log 2 := by
      have : (1 : ℝ) / 2 < Real.log 2 := by
        have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        rw [one_div, Real.log_inv] at h
        linarith
      linarith
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have h4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith
  have hlogT0 : 0 < Real.log T := by linarith
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0.le] at huT hwT
  dsimp only [Pi.sub_apply, id_eq] at huT hwT
  have hu_lo : 2 ≤ u T := by linarith [(abs_le.mp huT).1]
  have hu_hi : u T ≤ 2 * T := by linarith [(abs_le.mp huT).2]
  have hw_lo : 2 ≤ w T := by linarith [(abs_le.mp hwT).1]
  have hw_hi : w T ≤ 2 * T := by linarith [(abs_le.mp hwT).2]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hfT] at hCT
  have hmvt : |g (w T) - g (u T)| ≤ (2 + |Λ + 1|) * Real.log T * |w T - u T| := by
    refine abs_sub_le_of_mvt (g := g) (g' := g')
      (fun x hx ↦ hasDerivAt_mul_log_exp_mul Λ (by linarith [le_min hu_lo hw_lo, hx.1]))
      fun x hx ↦ ?_
    have hx_ge2 : 2 ≤ x := (le_min hu_lo hw_lo).trans hx.1.le
    have hx_le2T : x ≤ 2 * T := hx.2.le.trans (max_le hu_hi hw_hi)
    have hξ0 : 0 < x := by linarith
    have hξ_log_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hξ_log_le : Real.log x ≤ 2 * Real.log T := by
      have h1 : Real.log x ≤ Real.log (2 * T) := Real.log_le_log hξ0 hx_le2T
      have h2 : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul (by norm_num) hT0.ne'
      have h3 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      linarith
    dsimp only [g']
    calc
      |Real.log x + (Λ + 1)| ≤ |Real.log x| + |Λ + 1| := abs_add_le _ _
      _ = Real.log x + |Λ + 1| := by rw [abs_of_nonneg hξ_log_nn]
      _ ≤ 2 * Real.log T + |Λ + 1| * Real.log T := by nlinarith [abs_nonneg (Λ + 1)]
      _ = (2 + |Λ + 1|) * Real.log T := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hfT hlogT0.le)]
  have hC_le : |w T - u T| ≤ max C 0 * f T :=
    hCT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfT)
  calc
    |g (w T) - g (u T)|
        ≤ (2 + |Λ + 1|) * Real.log T * |w T - u T| := hmvt
    _ ≤ (2 + |Λ + 1|) * Real.log T * (max C 0 * f T) :=
        mul_le_mul_of_nonneg_left hC_le (mul_nonneg (by positivity) hlogT0.le)
    _ = (2 + |Λ + 1|) * max C 0 * (f T * Real.log T) := by ring

private lemma rpow_isBigO_rpow_mul_log {s : ℝ} :
    (fun T : ℝ ↦ T ^ s) =O[atTop] fun T : ℝ ↦ T ^ s * Real.log T := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le hT
  have hlog1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hT
  have hpow_nn : 0 ≤ T ^ s := Real.rpow_nonneg hT0.le _
  rw [Real.norm_of_nonneg hpow_nn,
    Real.norm_of_nonneg (mul_nonneg hpow_nn (by linarith)), one_mul]
  exact le_mul_of_one_le_right hpow_nn hlog1

private lemma div_complementary_increment_isEquivalent {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) ~[atTop]
      fun T : ℝ ↦ jacobsLadderRevIter μ (r - 1) T := by
  have h1γ : 1 - Real.eulerMascheroniConstant ≠ 0 := complementaryEulerConst_ne_zero
  refine (IsEquivalent.refl.mul (jacobsLadderIncrement_isEquivalent hμ hr1 hrk)).congr_right
    (Eventually.of_forall fun T ↦ ?_)
  dsimp only [Pi.mul_apply]
  field_simp [h1γ]

/-! ### 2. Intermediate Equations `(7.7)`–`(7.9)` and Theorems 2 & 3 (Sections 1.3, 6, 7.5) -/

/-- Intermediate relative-error identity `(7.7)` in Section 7.5:
$\int_0^{\overset{r-1}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt =
\overset{r-1}{T} \ln(e^{\Lambda_1} \overset{r-1}{T}) + O(T^{a + \delta})$. -/
theorem zetaMeanSq_jacobsLadderRevIter_pred_eq_mul_log_exp {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
        jacobsLadderRevIter μ (r - 1) T *
          Real.log (Real.exp lambda1 * jacobsLadderRevIter μ (r - 1) T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) := by
  refine (zetaMeanSq_jacobsLadderRevIter_pred hμ ha0 ha r hδ).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [(tendsto_jacobsLadderRevIter_atTop hμ (r - 1)).eventually_gt_atTop 0] with T hu0
  rw [Real.log_mul (Real.exp_pos lambda1).ne' hu0.ne', Real.log_exp, lambda1_def]
  ring

/-- Intermediate additive-error identity `(7.8)` in Section 7.5:
$\overset{r-1}{T} = \frac{1}{1 - \gamma} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
\lvert \zeta(1/2 + it) \rvert^2\,dt + O(T^{a + \delta})$. -/
theorem jacobsLadderRevIter_pred_sub_increment_isBigO {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T -
        jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) := by
  have h1 := (theorem_1 hμ ha0 ha hr1 hrk hδ).const_mul_left (1 - Real.eulerMascheroniConstant)⁻¹
  have h1γ : 1 - Real.eulerMascheroniConstant ≠ 0 := complementaryEulerConst_ne_zero
  refine h1.congr_left fun T ↦ ?_
  field_simp [h1γ]

/-- Intermediate logarithmic identity `(7.9)` in Section 7.5:
$\ln(e^{\Lambda_1} \overset{r-1}{T}) -
\ln\!\left(\frac{e^{\Lambda_1}}{1 - \gamma} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
\lvert \zeta(1/2 + it) \rvert^2\,dt\right) = O(T^{-1 + a + \delta})$. -/
theorem log_exp_jacobsLadderRevIter_pred_sub_isBigO {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      Real.log (Real.exp lambda1 * jacobsLadderRevIter μ (r - 1) T) -
        Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
          jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) := by
  let u : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ (r - 1) T
  let w : ℝ → ℝ := fun T ↦ (1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T
  have hu := jacobsLadderRevIter_isEquivalent_id hμ (r - 1)
  have hw : w ~[atTop] u := div_complementary_increment_isEquivalent hμ hr1 hrk
  have hdiff := jacobsLadderRevIter_pred_sub_increment_isBigO hμ ha0 ha hr1 hrk hδ
  obtain ⟨C, hC⟩ := hdiff.bound
  have hu_bd := hu.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hw_bd := (hw.trans hu).isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * max C 0, ?_⟩
  filter_upwards [hC, hu_bd, hw_bd, eventually_ge_atTop (2 : ℝ)] with T hCT huT hwT hT2
  have hT0 : 0 < T := by linarith
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0.le] at huT hwT
  dsimp only [Pi.sub_apply, id_eq] at huT hwT
  have hu_lo : (1 / 2 : ℝ) * T ≤ u T := by dsimp only [u]; linarith [(abs_le.mp huT).1]
  have hw_lo : (1 / 2 : ℝ) * T ≤ w T := by dsimp only [w]; linarith [(abs_le.mp hwT).1]
  have hu0 : 0 < u T := lt_of_lt_of_le (by positivity) hu_lo
  have hw0 : 0 < w T := lt_of_lt_of_le (by positivity) hw_lo
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hT0.le _)] at hCT
  have hlog_eq1 : Real.log (Real.exp lambda1 * u T) = lambda1 + Real.log (u T) := by
    rw [Real.log_mul (Real.exp_pos lambda1).ne' hu0.ne', Real.log_exp]
  have hlog_eq2 : Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
      jacobsLadderIncrement μ r T) = lambda1 + Real.log (w T) := by
    have hrw : (Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
        jacobsLadderIncrement μ r T = Real.exp lambda1 * w T := by
      dsimp only [w]
      ring
    rw [hrw, Real.log_mul (Real.exp_pos lambda1).ne' hw0.ne', Real.log_exp]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hT0.le _), hlog_eq1, hlog_eq2,
    show lambda1 + Real.log (u T) - (lambda1 + Real.log (w T)) =
      -(Real.log (w T) - Real.log (u T)) by ring, abs_neg]
  have hmvt : |Real.log (w T) - Real.log (u T)| ≤ (2 / T) * |w T - u T| := by
    refine abs_sub_le_of_mvt (g := Real.log) (g' := fun x : ℝ ↦ x⁻¹)
      (fun x hx ↦ Real.hasDerivAt_log (by linarith [le_min hu_lo hw_lo, hx.1] : x ≠ 0))
      fun x hx ↦ ?_
    have hξ_lo : (1 / 2 : ℝ) * T ≤ x := (le_min hu_lo hw_lo).trans hx.1.le
    have hξ_pos : 0 < x := lt_of_lt_of_le (by positivity) hξ_lo
    rw [abs_of_pos (inv_pos.mpr hξ_pos)]
    calc
      x⁻¹ ≤ ((1 / 2 : ℝ) * T)⁻¹ := inv_anti₀ (by positivity) hξ_lo
      _ = 2 / T := by ring
  have hC_le : |w T - u T| ≤ max C 0 * T ^ (a + δ) :=
    hCT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hpow : T ^ (-1 + a + δ) = T⁻¹ * T ^ (a + δ) := by
    rw [← Real.rpow_neg_one T, ← Real.rpow_add hT0, show (-1 : ℝ) + (a + δ) = -1 + a + δ by ring]
  calc
    |Real.log (w T) - Real.log (u T)|
        ≤ (2 / T) * |w T - u T| := hmvt
    _ ≤ (2 / T) * (max C 0 * T ^ (a + δ)) :=
        mul_le_mul_of_nonneg_left hC_le (by positivity)
    _ = 2 * max C 0 * T ^ (-1 + a + δ) := by
        rw [hpow]
        ring

/-- **Theorem 2** (`main.tex:698-712, arXiv:2304.09267v1`, repaired
eq. `(6.1)` with `\ln` restored): for every $a \ge 0$ with $R(T) = O(T^{a + \delta})$, every
admissible cutoff $\mu$, every $1 \le r \le k$, and every $\delta > 0$,
$$
  \int_0^{\overset{r-1}{T}} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt =
  \frac{1}{1 - \gamma} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \cdot
  \ln\left\{ \frac{e^{\Lambda_1}}{1 - \gamma} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \right\}
  + O(T^{a + \delta} \ln T).
$$ -/
theorem theorem_2 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T := by
  let u : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ (r - 1) T
  let w : ℝ → ℝ := fun T ↦ (1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T
  have hu := jacobsLadderRevIter_isEquivalent_id hμ (r - 1)
  have hw : w ~[atTop] u := div_complementary_increment_isEquivalent hμ hr1 hrk
  have h77 := (zetaMeanSq_jacobsLadderRevIter_pred_eq_mul_log_exp hμ ha0 ha r hδ).trans
    rpow_isBigO_rpow_mul_log
  have hdiff := jacobsLadderRevIter_pred_sub_increment_isBigO hμ ha0 ha hr1 hrk hδ
  have hmvt := mul_log_exp_mul_sub_isBigO lambda1 hu hw
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact Real.rpow_nonneg hT _)
    hdiff
  refine (h77.sub hmvt).congr_left fun T ↦ ?_
  dsimp only [Pi.sub_apply, u, w]
  have hrw : Real.exp lambda1 * ((1 - Real.eulerMascheroniConstant)⁻¹ *
      jacobsLadderIncrement μ r T) =
      (Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) * jacobsLadderIncrement μ r T := by
    ring
  rw [hrw]
  ring

/-- Specialization of Theorem 2 to Ingham's exponent $a = 1/2$:
remainder $O(T^{1/2 + \delta} \ln T)$. -/
theorem theorem_2_ingham {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) * Real.log T :=
  theorem_2 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') hr1 hrk hδ

/-- Specialization of Theorem 2 to Balasubramanian's exponent $a = 1/3$:
remainder $O(T^{1/3 + \delta} \ln T)$. -/
theorem theorem_2_balasubramanian {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 3 + δ : ℝ) * Real.log T :=
  theorem_2 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hr1 hrk hδ

/-- **Nonlinear Generating Law** (`arXiv:2304.09267`, eq. `(1.17)`):
$$
  \int_0^{\overset{r-1}{T}} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt
  \sim \frac{1}{1 - \gamma} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \cdot
  \ln\left\{ \frac{e^{\Lambda_1}}{1 - \gamma} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \right\}
  \qquad (T \to \infty).
$$ -/
theorem nonlinear_generating_law {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ (r - 1) T)) ~[atTop]
      fun T : ℝ ↦
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T) := by
  have h2 := theorem_2 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ')
    hr1 hrk (by norm_num : (0 : ℝ) < 1 / 4)
  have h_eq : (fun T : ℝ ↦ T ^ (1 / 2 + (1 / 4 : ℝ)) * Real.log T) =
      fun T : ℝ ↦ T ^ (3 / 4 : ℝ) * Real.log T := by
    ext T
    norm_num
  rw [h_eq] at h2
  have h_lo_pow : (fun T : ℝ ↦ T ^ (3 / 4 : ℝ) * Real.log T) =o[atTop]
      fun T : ℝ ↦ T * Real.log T := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1 hTeq
      have hT0 : 0 < T := by linarith
      have hlog0 : 0 < Real.log T := Real.log_pos hT1
      exact absurd hTeq (mul_pos hT0 hlog0).ne'
    · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1
      have hT0 : 0 < T := by linarith
      have hlog_ne : Real.log T ≠ 0 := (Real.log_pos hT1).ne'
      rw [show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num, Real.rpow_sub hT0, Real.rpow_one]
      field_simp [hlog_ne]
  have h_lhs_eq := zetaMeanSq_jacobsLadderRevIter_isEquivalent hμ (r - 1)
  have h_lo_lhs : (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T)) =o[atTop]
      fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) :=
    (h2.trans_isLittleO h_lo_pow).trans_isBigO h_lhs_eq.symm.isBigO
  have h_equiv_symm :
      (fun T : ℝ ↦
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T)) ~[atTop]
        fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) := by
    refine h_lo_lhs.neg_left.congr_left fun T ↦ ?_
    dsimp only [Pi.sub_apply]
    ring
  exact h_equiv_symm.symm

/-- **Remark 5** (`main.tex:352-354, arXiv:2304.09267v1`):
the increment $\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$
is asymptotically smaller than the generated Hardy–Littlewood integral
$\int_0^{\overset{r-1}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$, i.e.,
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt =
o\!\left(\int_0^{\overset{r-1}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt\right)$ as $T \to \infty$
(*"smaller* integral generates *bigger* one"). -/
theorem remark_5_increment_isLittleO_zetaMeanSq {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    jacobsLadderIncrement μ r =o[atTop]
      fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) := by
  have hinc_O : jacobsLadderIncrement μ r =O[atTop] fun T : ℝ ↦ T :=
    (jacobsLadderIncrement_isEquivalent hμ hr1 hrk).isBigO.trans
      ((jacobsLadderRevIter_isEquivalent_id hμ (r - 1)).isBigO.const_mul_left
        (1 - Real.eulerMascheroniConstant))
  have hid_lo : (fun T : ℝ ↦ T) =o[atTop] fun T : ℝ ↦ T * Real.log T := by
    have hlog : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] Real.log :=
      isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
    simpa using (isBigO_refl (fun T : ℝ ↦ T) atTop).mul_isLittleO hlog
  exact (hinc_O.trans_isLittleO hid_lo).trans_isBigO
    (zetaMeanSq_jacobsLadderRevIter_isEquivalent hμ (r - 1)).symm.isBigO

/-- **Remark 19** (`arXiv:2304.09267`, eq. `(6.3)`): nonlinear transformation $\mathcal{T}_1$
sending the increment $\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it)
\rvert^2\,dt$ to $\int_0^{\overset{r-1}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$, both in
quantitative $O(T^{a + \delta} \ln T)$ remainder form and asymptotic equivalence form. -/
theorem remark_19_nonlinearTransform1 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ((fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
        nonlinearTransform1 (jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T) ∧
    ((fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ (r - 1) T)) ~[atTop]
      fun T : ℝ ↦ nonlinearTransform1 (jacobsLadderIncrement μ r T)) := by
  refine ⟨?_, ?_⟩
  · simpa [nonlinearTransform1_def] using theorem_2 hμ ha0 ha hr1 hrk hδ
  · simpa [nonlinearTransform1_def] using nonlinear_generating_law hμ hr1 hrk

/-- **Theorem 3** (`main.tex:724-738, arXiv:2304.09267v1`, repaired
eq. `(6.4)` with `\ln` restored): for every $a \ge 0$ with $R(T) = O(T^{a + \delta})$, every
admissible cutoff $\mu$, every $1 \le r \le k$, and every $\delta > 0$,
$$
  \int_0^{\overset{r}{T}} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt =
  \frac{1}{1 - \gamma} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \cdot
  \ln\left\{ \frac{e^{\Lambda_2}}{1 - \gamma} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
    \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt \right\}
  + O(T^{a + \delta} \ln T).
$$ -/
theorem theorem_3 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ r T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T := by
  let u : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ (r - 1) T
  let w : ℝ → ℝ := fun T ↦ (1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T
  have hu := jacobsLadderRevIter_isEquivalent_id hμ (r - 1)
  have hw : w ~[atTop] u := div_complementary_increment_isEquivalent hμ hr1 hrk
  have h76 := zetaMeanSq_jacobsLadderRevIter_eq hμ hr1 hrk
  have had_pos : 0 < a + δ := by linarith
  have h_log_O : (fun T : ℝ ↦ Real.log T / T) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T := by
    have h1 : (fun T : ℝ ↦ Real.log T / T) =O[atTop] fun T : ℝ ↦ Real.log T := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hT0 : 0 < T := by linarith
      have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT
      rw [Real.norm_of_nonneg (div_nonneg hlog_nn hT0.le), Real.norm_of_nonneg hlog_nn, one_mul]
      exact div_le_self hlog_nn hT
    have h2 : (fun T : ℝ ↦ Real.log T) =O[atTop] fun T : ℝ ↦ T ^ (a + δ) * Real.log T := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hT0 : 0 ≤ T := zero_le_one.trans hT
      have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT
      rw [Real.norm_of_nonneg hlog_nn,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hT0 _) hlog_nn), one_mul]
      exact le_mul_of_one_le_left hlog_nn (Real.one_le_rpow hT had_pos.le)
    exact h1.trans h2
  have h_c0_O : (fun _ : ℝ ↦ koberAtkinsonConst) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T := by
    have h1 : (fun _ : ℝ ↦ koberAtkinsonConst) =O[atTop] fun T : ℝ ↦ T ^ (a + δ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨|koberAtkinsonConst|, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hT0 : 0 ≤ T := zero_le_one.trans hT
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hT0 _)]
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hT had_pos.le)
    exact h1.trans rpow_isBigO_rpow_mul_log
  have h76_log : (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ r T) - u T * Real.log (Real.exp lambda2 * u T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T := by
    refine ((h76.trans h_log_O).add h_c0_O).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [(tendsto_jacobsLadderRevIter_atTop hμ (r - 1)).eventually_gt_atTop 0]
      with T hu0
    dsimp only [Pi.add_apply, u]
    rw [Real.log_mul (Real.exp_pos lambda2).ne' hu0.ne', Real.log_exp, lambda2_def]
    ring
  have hdiff := jacobsLadderRevIter_pred_sub_increment_isBigO hμ ha0 ha hr1 hrk hδ
  have hmvt := mul_log_exp_mul_sub_isBigO lambda2 hu hw
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact Real.rpow_nonneg hT _)
    hdiff
  refine (h76_log.sub hmvt).congr_left fun T ↦ ?_
  dsimp only [Pi.sub_apply, u, w]
  have hrw : Real.exp lambda2 * ((1 - Real.eulerMascheroniConstant)⁻¹ *
      jacobsLadderIncrement μ r T) =
      (Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) * jacobsLadderIncrement μ r T := by
    ring
  rw [hrw]
  ring

/-- Specialization of Theorem 3 to Ingham's exponent $a = 1/2$:
remainder $O(T^{1/2 + \delta} \ln T)$. -/
theorem theorem_3_ingham {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ r T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) * Real.log T :=
  theorem_3 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') hr1 hrk hδ

/-- Specialization of Theorem 3 to Balasubramanian's exponent $a = 1/3$:
remainder $O(T^{1/3 + \delta} \ln T)$. -/
theorem theorem_3_balasubramanian {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ r T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
          Real.log ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 3 + δ : ℝ) * Real.log T :=
  theorem_3 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hr1 hrk hδ

/-- **Remark 20** (`arXiv:2304.09267`, eq. `(6.6)`): nonlinear continuation transformation
$\mathcal{T}_2$ continuing the increment $\int_{\overset{r-1}{T}}^{\overset{r}{T}}
\lvert \zeta(1/2 + it) \rvert^2\,dt$ onto $[0, \overset{r}{T}]$, both in quantitative
$O(T^{a + \delta} \ln T)$ remainder form and asymptotic equivalence form. -/
theorem remark_20_nonlinearTransform2 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ((fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ r T) -
        nonlinearTransform2 (jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T) ∧
    ((fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ r T)) ~[atTop]
      fun T : ℝ ↦ nonlinearTransform2 (jacobsLadderIncrement μ r T)) := by
  refine ⟨?_, ?_⟩
  · simpa [nonlinearTransform2_def] using theorem_3 hμ ha0 ha hr1 hrk hδ
  · have h3 := theorem_3 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ')
      hr1 hrk (by norm_num : (0 : ℝ) < 1 / 4)
    have h_eq : (fun T : ℝ ↦ T ^ (1 / 2 + (1 / 4 : ℝ)) * Real.log T) =
        fun T : ℝ ↦ T ^ (3 / 4 : ℝ) * Real.log T := by
      ext T
      norm_num
    rw [h_eq] at h3
    have h_lo_pow : (fun T : ℝ ↦ T ^ (3 / 4 : ℝ) * Real.log T) =o[atTop]
        fun T : ℝ ↦ T * Real.log T := by
      refine isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1 hTeq
        have hT0 : 0 < T := by linarith
        have hlog0 : 0 < Real.log T := Real.log_pos hT1
        exact absurd hTeq (mul_pos hT0 hlog0).ne'
      · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1
        have hT0 : 0 < T := by linarith
        have hlog_ne : Real.log T ≠ 0 := (Real.log_pos hT1).ne'
        rw [show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num, Real.rpow_sub hT0, Real.rpow_one]
        field_simp [hlog_ne]
    have h_lhs_eq := zetaMeanSq_jacobsLadderRevIter_isEquivalent hμ r
    have h_lo_lhs : (fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter μ r T) -
          nonlinearTransform2 (jacobsLadderIncrement μ r T)) =o[atTop]
        fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ r T) := by
      have h3' : (fun T : ℝ ↦
          zetaMeanSq (jacobsLadderRevIter μ r T) -
            nonlinearTransform2 (jacobsLadderIncrement μ r T)) =O[atTop]
          fun T : ℝ ↦ T ^ (3 / 4 : ℝ) * Real.log T := by
        simpa [nonlinearTransform2_def] using h3
      exact (h3'.trans_isLittleO h_lo_pow).trans_isBigO h_lhs_eq.symm.isBigO
    have h_equiv_symm :
        (fun T : ℝ ↦ nonlinearTransform2 (jacobsLadderIncrement μ r T)) ~[atTop]
          fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter μ r T) := by
      refine h_lo_lhs.neg_left.congr_left fun T ↦ ?_
      dsimp only [Pi.sub_apply]
      ring
    exact h_equiv_symm.symm

private lemma not_sub_mul_sq_isBigO {LHS inc : ℝ → ℝ} {c a δ : ℝ}
    (hc : 0 < c) (haδ : a + δ < 1)
    (hLHS : LHS ~[atTop] fun T : ℝ ↦ T * Real.log T)
    (hinc : inc ~[atTop] fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T) :
    ¬ ((fun T : ℝ ↦ LHS T - c * (inc T) ^ 2) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T) := by
  intro hBad
  have h_lhs_lo : LHS =o[atTop] fun T : ℝ ↦ T ^ 2 := by
    have h1 : (fun T : ℝ ↦ T * Real.log T) =o[atTop] fun T : ℝ ↦ T ^ 2 := by
      have hlog := isLittleO_log_rpow_atTop one_pos
      have hm := (isBigO_refl (fun T : ℝ ↦ T) atTop).mul_isLittleO hlog
      refine hm.congr_right fun T ↦ ?_
      rw [Real.rpow_one]
      ring
    exact hLHS.isBigO.trans_isLittleO h1
  have h_err_lo : (fun T : ℝ ↦ T ^ (a + δ) * Real.log T) =o[atTop] fun T : ℝ ↦ T ^ 2 := by
    have hs : 0 < 2 - (a + δ) := by linarith
    have hlog := isLittleO_log_rpow_atTop hs
    have hm := (isBigO_refl (fun T : ℝ ↦ T ^ (a + δ)) atTop).mul_isLittleO hlog
    refine hm.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT0
    rw [← Real.rpow_add hT0, show (a + δ) + (2 - (a + δ)) = (2 : ℝ) by ring, Real.rpow_two]
  have h_rhs_lo : (fun T : ℝ ↦ c * (inc T) ^ 2) =o[atTop] fun T : ℝ ↦ T ^ 2 := by
    have hsub : (fun T : ℝ ↦ LHS T - c * (inc T) ^ 2) =o[atTop] fun T : ℝ ↦ T ^ 2 :=
      hBad.trans_isLittleO h_err_lo
    exact (h_lhs_lo.sub hsub).congr_left fun T ↦ by ring
  have hconst_c : (fun _ : ℝ ↦ c) ~[atTop] fun _ : ℝ ↦ c := IsEquivalent.refl
  have h_rhs_eq : (fun T : ℝ ↦ c * (inc T) ^ 2) ~[atTop]
      fun T : ℝ ↦ (c * (1 - Real.eulerMascheroniConstant) ^ 2) * T ^ 2 :=
    (hconst_c.mul (hinc.pow 2)).congr_right
      (Eventually.of_forall fun T ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring)
  let C₀ : ℝ := c * (1 - Real.eulerMascheroniConstant) ^ 2
  have hC₀_pos : 0 < C₀ := mul_pos hc (pow_pos complementaryEulerConst_pos 2)
  have h_T2_O : (fun T : ℝ ↦ T ^ 2) =O[atTop] fun T : ℝ ↦ c * (inc T) ^ 2 := by
    have h1 : (fun T : ℝ ↦ T ^ 2) =O[atTop] fun T : ℝ ↦ C₀ * T ^ 2 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C₀⁻¹, Eventually.of_forall fun T ↦ ?_⟩
      rw [Real.norm_of_nonneg (sq_nonneg T),
        Real.norm_of_nonneg (mul_nonneg hC₀_pos.le (sq_nonneg T))]
      have hne : C₀ ≠ 0 := hC₀_pos.ne'
      field_simp [hne]
      exact le_rfl
    exact h1.trans h_rhs_eq.symm.isBigO
  have h_self : (fun T : ℝ ↦ T ^ 2) =o[atTop] fun T : ℝ ↦ T ^ 2 := h_T2_O.trans_isLittleO h_rhs_lo
  obtain ⟨T, hT_bnd, hT1⟩ :=
    ((h_self.bound (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_gt_atTop (1 : ℝ))).exists
  rw [Real.norm_of_nonneg (sq_nonneg T)] at hT_bnd
  have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos (by linarith)
  linarith

/-- General small-exponent refutation of printed eq. `(6.1)` of Theorem 2
(`main.tex:698-712, arXiv:2304.09267v1`): for any $a, \delta \in
\mathbb{R}$ with $a + \delta < 1$, the printed formula omitting $\ln$ fails. -/
theorem not_printed_theorem_2_of_lt {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {a δ : ℝ} (haδ : a + δ < 1) :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
          ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
            ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
              jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T) := by
  have h1γ : 1 - Real.eulerMascheroniConstant ≠ 0 := complementaryEulerConst_ne_zero
  have hconst : (fun _ : ℝ ↦ 1 - Real.eulerMascheroniConstant) ~[atTop]
      fun _ : ℝ ↦ 1 - Real.eulerMascheroniConstant := IsEquivalent.refl
  have hinc : jacobsLadderIncrement μ r ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T :=
    (jacobsLadderIncrement_isEquivalent hμ hr1 hrk).trans
      (hconst.mul (jacobsLadderRevIter_isEquivalent_id hμ (r - 1)))
  have h := not_sub_mul_sq_isBigO (div_pos (Real.exp_pos lambda1)
    (pow_pos complementaryEulerConst_pos 2)) haδ
    (zetaMeanSq_jacobsLadderRevIter_isEquivalent hμ (r - 1)) hinc
  refine fun hBad ↦ h (hBad.congr_left fun T ↦ ?_)
  rw [complementaryEulerConst_def]
  field_simp [h1γ]

/-- Refutation of printed eq. `(6.1)` of Theorem 2
(`main.tex:698-712, arXiv:2304.09267v1`): omitting `\ln` before
$\left\{\frac{e^{\Lambda_1}}{1-c} \int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta \rvert^2 dt
\right\}$ yields a quadratically growing right-hand side $\sim e^{\Lambda_1} T^2$, which cannot
equal $\int_0^{\overset{r-1}{T}} \lvert \zeta \rvert^2 dt + O(T^{a + \delta} \ln T)$ for any $a < 1$
(taking $\delta = (1 - a)/2 > 0$). -/
theorem not_printed_theorem_2 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {a : ℝ} (ha : a < 1) :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
          ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
            ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
              jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + (1 - a) / 2) * Real.log T) :=
  not_printed_theorem_2_of_lt hμ hr1 hrk (by linarith)

/-- Concrete witness refuting printed eq. `(6.1)` on `standardLadderCutoff` ($8 y \log y$) at
$r = 1$, $a = 1/3$, $\delta = 1/3$. -/
theorem not_printed_theorem_2_standard :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter standardLadderCutoff 0 T) -
          ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement standardLadderCutoff 1 T) *
            ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
              jacobsLadderIncrement standardLadderCutoff 1 T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 3 + (1 / 3 : ℝ)) * Real.log T) := by
  have h := not_printed_theorem_2 isAdmissibleLadderCutoff_standard (k := 1) (r := 1) le_rfl le_rfl
    (a := 1 / 3) (by norm_num)
  refine fun hBad ↦ h (hBad.congr_right fun T ↦ ?_)
  norm_num

/-- General small-exponent refutation of printed eq. `(6.4)` of Theorem 3
(`main.tex:724-738, arXiv:2304.09267v1`): for any $a, \delta \in
\mathbb{R}$ with $a + \delta < 1$, the printed formula omitting $\ln$ fails. -/
theorem not_printed_theorem_3_of_lt {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {a δ : ℝ} (haδ : a + δ < 1) :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter μ r T) -
          ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
            ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) *
              jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) * Real.log T) := by
  have h1γ : 1 - Real.eulerMascheroniConstant ≠ 0 := complementaryEulerConst_ne_zero
  have hconst : (fun _ : ℝ ↦ 1 - Real.eulerMascheroniConstant) ~[atTop]
      fun _ : ℝ ↦ 1 - Real.eulerMascheroniConstant := IsEquivalent.refl
  have hinc : jacobsLadderIncrement μ r ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T :=
    (jacobsLadderIncrement_isEquivalent hμ hr1 hrk).trans
      (hconst.mul (jacobsLadderRevIter_isEquivalent_id hμ (r - 1)))
  have h := not_sub_mul_sq_isBigO (div_pos (Real.exp_pos lambda2)
    (pow_pos complementaryEulerConst_pos 2)) haδ
    (zetaMeanSq_jacobsLadderRevIter_isEquivalent hμ r) hinc
  refine fun hBad ↦ h (hBad.congr_left fun T ↦ ?_)
  rw [complementaryEulerConst_def]
  field_simp [h1γ]

/-- Refutation of printed eq. `(6.4)` of Theorem 3
(`main.tex:724-738, arXiv:2304.09267v1`): omitting `\ln` before
$\left\{\frac{e^{\Lambda_2}}{1-c} \int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta \rvert^2 dt
\right\}$ yields a quadratically growing right-hand side $\sim e^{\Lambda_2} T^2$, which cannot
equal $\int_0^{\overset{r}{T}} \lvert \zeta \rvert^2 dt + O(T^{a + \delta} \ln T)$ for any $a < 1$
(taking $\delta = (1 - a)/2 > 0$). -/
theorem not_printed_theorem_3 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {a : ℝ} (ha : a < 1) :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter μ r T) -
          ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement μ r T) *
            ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) *
              jacobsLadderIncrement μ r T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + (1 - a) / 2) * Real.log T) :=
  not_printed_theorem_3_of_lt hμ hr1 hrk (by linarith)

/-- Concrete witness refuting printed eq. `(6.4)` on `standardLadderCutoff` ($8 y \log y$) at
$r = 1$, $a = 1/3$, $\delta = 1/3$. -/
theorem not_printed_theorem_3_standard :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter standardLadderCutoff 1 T) -
          ((1 - Real.eulerMascheroniConstant)⁻¹ * jacobsLadderIncrement standardLadderCutoff 1 T) *
            ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) *
              jacobsLadderIncrement standardLadderCutoff 1 T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 3 + (1 / 3 : ℝ)) * Real.log T) := by
  have h := not_printed_theorem_3 isAdmissibleLadderCutoff_standard (k := 1) (r := 1) le_rfl le_rfl
    (a := 1 / 3) (by norm_num)
  refine fun hBad ↦ h (hBad.congr_right fun T ↦ ?_)
  norm_num

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness: on the canonical admissible Jacob's ladder cutoff
`standardLadderCutoff` ($8 y \log y$), Ingham's remainder exponent $a = 1/2$, and
non-degenerate chain indices $(k, r) = (3, 2)$, all hypotheses of Theorems 1–3, Formulas 2–3,
Corollaries 1–5, and Remarks 1, 2, 4, 5, 17, 18, 19, 20, and 21 are jointly inhabited and all main
conclusions hold simultaneously under standard Lean axioms. -/
theorem intended_domain_joint_witness {δ : ℝ} (hδ : 0 < δ) :
    IsAdmissibleLadderCutoff standardLadderCutoff ∧
    ((fun T : ℝ ↦
      jacobsLadderIncrement standardLadderCutoff 2 T -
        (1 - Real.eulerMascheroniConstant) *
          jacobsLadderRevIter standardLadderCutoff 1 T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ)) ∧
    ((fun T : ℝ ↦
      (jacobsLadderRevIter standardLadderCutoff 1 T)⁻¹ *
          jacobsLadderIncrement standardLadderCutoff 2 T -
        (1 - Real.eulerMascheroniConstant)) =O[atTop]
      fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ) + δ)) ∧
    Tendsto
      (fun T : ℝ ↦
        (jacobsLadderRevIter standardLadderCutoff 1 T)⁻¹ *
          jacobsLadderIncrement standardLadderCutoff 2 T)
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) ∧
    ((fun T : ℝ ↦
      (jacobsLadderRevIter standardLadderCutoff 2 T -
          jacobsLadderRevIter standardLadderCutoff 1 T)⁻¹ *
          jacobsLadderIncrement standardLadderCutoff 2 T -
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter standardLadderCutoff 1 T /
            (jacobsLadderRevIter standardLadderCutoff 2 T -
              jacobsLadderRevIter standardLadderCutoff 1 T))) =O[atTop]
      fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ) + δ) * Real.log T) ∧
    ((fun T : ℝ ↦
      (jacobsLadderIncrement standardLadderCutoff 3 T -
          jacobsLadderIncrement standardLadderCutoff 2 T) -
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter standardLadderCutoff 2 T -
            jacobsLadderRevIter standardLadderCutoff 1 T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ)) ∧
    ((fun T : ℝ ↦
      ∫ t in (jacobsLadderRevIterProd standardLadderCutoff 3 T)..(jacobsLadderRevStep
          standardLadderCutoff (jacobsLadderRevIterProd standardLadderCutoff 3 T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ((1 - Real.eulerMascheroniConstant) ^ 2)⁻¹ *
          ∏ r ∈ Finset.Icc 1 3, jacobsLadderIncrement standardLadderCutoff r T) ∧
    ((fun T : ℝ ↦
      ∫ t in (jacobsLadderRevIterSum standardLadderCutoff 3 T)..(jacobsLadderRevStep
          standardLadderCutoff (jacobsLadderRevIterSum standardLadderCutoff 3 T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦ ∑ r ∈ Finset.Icc 1 3, jacobsLadderIncrement standardLadderCutoff r T) ∧
    ((fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter standardLadderCutoff 1 T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ *
            jacobsLadderIncrement standardLadderCutoff 2 T) *
          Real.log ((Real.exp lambda1 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement standardLadderCutoff 2 T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) * Real.log T) ∧
    ((fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter standardLadderCutoff 2 T) -
        ((1 - Real.eulerMascheroniConstant)⁻¹ *
            jacobsLadderIncrement standardLadderCutoff 2 T) *
          Real.log ((Real.exp lambda2 / (1 - Real.eulerMascheroniConstant)) *
            jacobsLadderIncrement standardLadderCutoff 2 T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) * Real.log T) ∧
    ((fun T : ℝ ↦
      ∫ t in (T + jacobsLadderRevIter standardLadderCutoff 1 T *
          jacobsLadderRevIter standardLadderCutoff 2 T)..
          (jacobsLadderRevStep standardLadderCutoff
            (T + jacobsLadderRevIter standardLadderCutoff 1 T *
              jacobsLadderRevIter standardLadderCutoff 2 T)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        (∫ t in T..(jacobsLadderRevStep standardLadderCutoff T),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
        (1 - Real.eulerMascheroniConstant)⁻¹ *
          (∫ t in (jacobsLadderRevIter standardLadderCutoff 1 T)..
              (jacobsLadderRevStep standardLadderCutoff
                (jacobsLadderRevIter standardLadderCutoff 1 T)),
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) *
          (∫ t in (jacobsLadderRevIter standardLadderCutoff 2 T)..
              (jacobsLadderRevStep standardLadderCutoff
                (jacobsLadderRevIter standardLadderCutoff 2 T)),
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) ∧
    ((fun T : ℝ ↦
      ((1 - Real.eulerMascheroniConstant) ^ 2)⁻¹ *
        ∫ x in jacobsLadderBox standardLadderCutoff 3 T,
          ∏ r : Fin 3,
            ‖riemannZeta ((1 / 2 : ℂ) +
              ((x r + jacobsLadderRevIter standardLadderCutoff r.1 T : ℝ) : ℂ) *
                Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ∫ t in (jacobsLadderRevIterProd standardLadderCutoff 3 T)..(jacobsLadderRevStep
            standardLadderCutoff (jacobsLadderRevIterProd standardLadderCutoff 3 T)),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ∧
    (∀ᶠ T : ℝ in atTop,
      Metric.setDist
          (Set.Icc (jacobsLadderRevIterProd standardLadderCutoff 3 T)
            (jacobsLadderRevStep standardLadderCutoff
              (jacobsLadderRevIterProd standardLadderCutoff 3 T)))
          (Set.Icc (jacobsLadderRevIter standardLadderCutoff 2 T)
            (jacobsLadderRevIter standardLadderCutoff 3 T)) >
        (9 / 10 : ℝ) * T ^ 3) ∧
    ((fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter standardLadderCutoff 2 T)) ~[atTop]
      fun T : ℝ ↦ nonlinearTransform2 (jacobsLadderIncrement standardLadderCutoff 2 T)) ∧
    ((fun T : ℝ ↦
      zetaMeanSq T -
        (jacobsLadder standardLadderCutoff T * Real.log (jacobsLadder standardLadderCutoff T) +
          (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
            jacobsLadder standardLadderCutoff T +
          koberAtkinsonConst)) =O[atTop]
      fun T : ℝ ↦ Real.log T / T) ∧
    (((fun T : ℝ ↦ T - jacobsLadder standardLadderCutoff T) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ)) ∧
    ((fun T : ℝ ↦ (Nat.primeCounting ⌊T⌋₊ : ℝ)) ~[atTop] fun T : ℝ ↦ T / Real.log T)) ∧
    (Real.eulerMascheroniConstant =
      1 - limUnder atTop
        (fun T : ℝ ↦
          (jacobsLadderRevIter standardLadderCutoff 1 T)⁻¹ *
            jacobsLadderIncrement standardLadderCutoff 2 T) ∧
      complementaryEulerConst =
        limUnder atTop
          (fun T : ℝ ↦
            (jacobsLadderRevIter standardLadderCutoff 1 T)⁻¹ *
              jacobsLadderIncrement standardLadderCutoff 2 T)) ∧
    ((fun T : ℝ ↦
      ∫ t in (T ^ 3)..(jacobsLadderRevStep standardLadderCutoff (T ^ 3)),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ((1 - Real.eulerMascheroniConstant) ^ 2)⁻¹ *
          (jacobsLadderIncrement standardLadderCutoff 1 T) ^ 3) ∧
    (jacobsLadderIncrement standardLadderCutoff 2 =o[atTop]
      fun T : ℝ ↦ zetaMeanSq (jacobsLadderRevIter standardLadderCutoff 1 T)) := by
  have hμ := isAdmissibleLadderCutoff_standard
  refine ⟨hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using theorem_1_ingham hμ (k := 3) (r := 2) (by norm_num) (by norm_num) hδ
  · simpa using corollary_1_ingham hμ (k := 3) (r := 2) (by norm_num) (by norm_num) hδ
  · simpa using corollary_2_tendsto hμ (k := 3) (r := 2) (by norm_num) (by norm_num)
  · simpa using corollary_3_ingham hμ (k := 3) (r := 2) (by norm_num) (by norm_num) hδ
  · simpa using corollary_4_ingham hμ (k := 3) (r := 2) (by norm_num) (by norm_num) hδ
  · simpa using corollary_5 hμ (k := 3) (by norm_num)
  · exact additive_law hμ (k := 3) (by norm_num)
  · simpa using theorem_2_ingham hμ (k := 3) (r := 2) (by norm_num) (by norm_num) hδ
  · simpa using theorem_3_ingham hμ (k := 3) (r := 2) (by norm_num) (by norm_num) hδ
  · exact mixed_law hμ
  · simpa using boxIntegral_jacobsLadderIncrement_isEquivalent hμ (k := 3) (by norm_num)
  · filter_upwards [remark_4_segment_dist hμ (k := 3) (by norm_num) (ε := 1 / 4) (by norm_num)]
      with T ⟨_, h2, h3⟩
    linarith
  · exact (remark_20_nonlinearTransform2 hμ (by norm_num)
      (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') (k := 3) (r := 2)
      (by norm_num) (by norm_num) hδ).2
  · exact formula_2 hμ
  · exact formula_3_eq_7_2 hμ
  · simpa using corollary_2 hμ (k := 3) (r := 2) (by norm_num) (by norm_num)
  · simpa using remark_17_pow_law hμ (k := 3) (by norm_num)
  · simpa using remark_5_increment_isLittleO_zetaMeanSq hμ (k := 3) (r := 2)
      (by norm_num) (by norm_num)

end Papers.arxiv_2304_09267
