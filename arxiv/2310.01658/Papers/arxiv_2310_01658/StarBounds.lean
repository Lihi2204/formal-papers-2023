module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01658.LevelCurves

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Same-Value Shifts `z*` and Quantitative Slope and Distance Bounds

Formalization of Notation 2.8 (`z*`), repaired Corollary 2.9 (`‖z* - z‖ ≤ 2π / ψ(Re z)`),
Remark 2.10 (`Re z, Im z ≥ 3 → ‖z* - z‖ < 2π`), and counterexamples to the printed quantitative
inequalities in Lemma 2.6, Lemma 2.7, and Corollary 2.9 of Sebastian Eterović and Adele Padgett,
*Some equations involving the gamma function*, `arXiv:2310.01658`
(`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».gammaStar`, `Papers.«arxiv-2310.01658».Gamma_gammaStar`: next
  same-value point `z* ∈ Q_{α,0}` along `C_{‖Γ(z)‖}`.
- `Papers.«arxiv-2310.01658».norm_gammaStar_sub_le`,
  `Papers.«arxiv-2310.01658».norm_gammaStar_sub_lt_two_pi`,
  `Papers.«arxiv-2310.01658».two_pi_div_le_norm_gammaStar_sub`: sharp two-sided `Θ(1 / log ‖z‖)`
  bounds on `‖z* - z‖` and Remark 2.10 (`‖z* - z‖ < 2π` for `Re z, Im z ≥ 3`).
- `Papers.«arxiv-2310.01658».exists_deriv_gammaModCurve_lt_paper_bound`,
  `Papers.«arxiv-2310.01658».exists_deriv_gammaPhase_lt_paper_bound`,
  `Papers.«arxiv-2310.01658».exists_paper_bound_lt_norm_gammaStar_sub`: counterexamples to the
  printed bounds in Lemma 2.6, Lemma 2.7, and Corollary 2.9.

## Source correspondence

- Notation 2.8 (`\label{notation:ast}`): `gammaStar`, `Gamma_gammaStar`,
  `norm_gammaStar_le_of_Gamma_eq`.
- Corollary 2.9 (`\label{GammaArgCycle}`): `norm_gammaStar_sub_le`,
  `two_pi_div_le_norm_gammaStar_sub`.
- Remark 2.10 (`transAMS.tex`, lines 370–374): `norm_gammaStar_sub_lt_two_pi`.

## Formalization notes

- Refutes the printed quantitative inequalities in Lemma 2.6, Lemma 2.7, and Corollary 2.9 and
  proves the sharp `Θ(1 / ψ(Re z))` distance bound; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01658

open Complex Filter Set Topology
open scoped Real

private lemma re_gt_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) : Real.gammaMinPos < z.re :=
  (mem_gammaQuadrant_iff.mp hz).1

private lemma im_pos_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) : 0 < z.im :=
  (mem_gammaQuadrant_iff.mp hz).2

private lemma mem_gammaModCurve_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) :
    gammaModMinRe ‖Gamma z‖ < z.re ∧ z.im = gammaModCurve ‖Gamma z‖ z.re :=
  (norm_Gamma_eq_iff_gammaModCurve (norm_Gamma_pos_of_mem hz) (re_gt_of_mem hz)
    (im_pos_of_mem hz)).mp (by rw [re_add_im])

private lemma hasStrictDerivAt_logGamma_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) :
    HasStrictDerivAt TauCeti.logGamma (digamma z) z := by
  have hslit := gammaQuadrant_subset_slitPlane hz
  rw [← TauCeti.deriv_logGamma hslit]
  exact (TauCeti.analyticOnNhd_logGamma z hslit).hasStrictDerivAt

private lemma continuousOn_digamma_gammaQuadrant : ContinuousOn digamma gammaQuadrant := by
  intro z hz; have hslit := gammaQuadrant_subset_slitPlane hz
  have hd : DifferentiableAt ℂ digamma z := by
    refine (TauCeti.analyticOnNhd_logGamma z hslit).deriv.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_slitPlane.mem_nhds hslit] with ζ hζ
    exact (TauCeti.deriv_logGamma hζ).symm
  exact hd.continuousAt.continuousWithinAt

private lemma contDiffOn_one_of_hasStrictDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hd : ∀ x ∈ s, HasStrictDerivAt f (f' x) x) (hc : ContinuousOn f' s) :
    ContDiffOn ℝ 1 f s := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨fun x hx ↦ (hd x hx).hasDerivAt.differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hc.congr fun x hx ↦ (hd x hx).hasDerivAt.deriv)⟩

private lemma re_logGamma_lt_log_iff {z : ℂ} (hz : z ∈ gammaQuadrant) {R : ℝ} (hR : 0 < R) :
    (TauCeti.logGamma z).re < Real.log R ↔ ‖Gamma z‖ < R := by
  rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz),
    Real.log_lt_log_iff (norm_Gamma_pos_of_mem hz) hR]

private lemma re_logGamma_le_log_iff {z : ℂ} (hz : z ∈ gammaQuadrant) {R : ℝ} (hR : 0 < R) :
    (TauCeti.logGamma z).re ≤ Real.log R ↔ ‖Gamma z‖ ≤ R := by
  rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz),
    Real.log_le_log_iff (norm_Gamma_pos_of_mem hz) hR]

private lemma re_logGamma_lt_re_logGamma_iff {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ gammaQuadrant)
    (hz₂ : z₂ ∈ gammaQuadrant) :
    (TauCeti.logGamma z₁).re < (TauCeti.logGamma z₂).re ↔ ‖Gamma z₁‖ < ‖Gamma z₂‖ := by
  rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz₁),
    TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz₂),
    Real.log_lt_log_iff (norm_Gamma_pos_of_mem hz₁) (norm_Gamma_pos_of_mem hz₂)]

private lemma re_logGamma_le_re_logGamma_iff {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ gammaQuadrant)
    (hz₂ : z₂ ∈ gammaQuadrant) :
    (TauCeti.logGamma z₁).re ≤ (TauCeti.logGamma z₂).re ↔ ‖Gamma z₁‖ ≤ ‖Gamma z₂‖ := by
  rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz₁),
    TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz₂),
    Real.log_le_log_iff (norm_Gamma_pos_of_mem hz₁) (norm_Gamma_pos_of_mem hz₂)]


/-! ### The next same-value point `z*` and sharp distance bounds -/

section GammaStar

/-- For every `z ∈ Complex.gammaQuadrant`, there is a unique `x > z.re` where `gammaPhase` has
increased by `2 * π`. -/
theorem existsUnique_gammaPhase_add_two_pi {z : ℂ} (hz : z ∈ gammaQuadrant) :
    ∃! x : ℝ, z.re < x ∧ gammaPhase ‖Gamma z‖ x = (TauCeti.logGamma z).im + 2 * Real.pi := by
  set r : ℝ := ‖Gamma z‖; have hr := norm_Gamma_pos_of_mem hz
  have hcur := mem_gammaModCurve_of_mem hz
  have hph0 : gammaPhase r z.re = (TauCeti.logGamma z).im := by
    rw [gammaPhase_apply, ← hcur.2, re_add_im]
  obtain ⟨B, hB⟩ := ((tendsto_gammaPhase_atTop hr).eventually_ge_atTop
    ((TauCeti.logGamma z).im + 2 * Real.pi)).exists_forall_of_atTop
  have hcont : ContinuousOn (gammaPhase r) (Icc z.re (max (z.re + 1) B)) := fun t ht ↦
    (hasStrictDerivAt_gammaPhase hr (hcur.1.trans_le ht.1)).hasDerivAt.continuousAt
      |>.continuousWithinAt
  obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc
    (by linarith [le_max_left (z.re + 1) B] : z.re ≤ max (z.re + 1) B) hcont
    ⟨by linarith [Real.pi_pos, hph0], hB _ (le_max_right _ _)⟩
  have hxgt : z.re < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by
    rw [← h, hph0] at hxeq; linarith [Real.pi_pos]
  exact ⟨x, ⟨hxgt, hxeq⟩, fun x' ⟨hx'gt, hx'eq⟩ ↦
    (strictMonoOn_gammaPhase hr).injOn (hcur.1.trans hx'gt) (hcur.1.trans hxgt)
      (hx'eq.trans hxeq.symm)⟩

/-- The next same-value point `z*` in `Complex.gammaQuadrant`, characterized by
`TauCeti.logGamma (gammaStar z) = TauCeti.logGamma z + 2 * π * I`. -/
def gammaStar (z : ℂ) : ℂ :=
  if h : Real.gammaMinPos < z.re ∧ 0 < z.im then
    let x := Classical.choose (existsUnique_gammaPhase_add_two_pi (mem_gammaQuadrant_iff.mpr h))
    (x : ℂ) + (gammaModCurve ‖Gamma z‖ x : ℂ) * I
  else z

/-- Definitional unfolding of `gammaStar`. -/
theorem gammaStar_def (z : ℂ) :
    gammaStar z = if h : Real.gammaMinPos < z.re ∧ 0 < z.im then
      let x := Classical.choose (existsUnique_gammaPhase_add_two_pi (mem_gammaQuadrant_iff.mpr h))
      (x : ℂ) + (gammaModCurve ‖Gamma z‖ x : ℂ) * I else z := (rfl)

/-- For `z ∈ Complex.gammaQuadrant`, `z.re < (gammaStar z).re`. -/
theorem re_lt_gammaStar_re {z : ℂ} (hz : z ∈ gammaQuadrant) : z.re < (gammaStar z).re := by
  rw [gammaStar_def, dite_eq_left_of_eq_true (eq_true (mem_gammaQuadrant_iff.mp hz))]
  simpa using (Classical.choose_spec (existsUnique_gammaPhase_add_two_pi hz)).1.1

/-- For `z ∈ Complex.gammaQuadrant`, `gammaStar z ∈ Complex.gammaQuadrant`. -/
theorem gammaStar_mem_gammaQuadrant {z : ℂ} (hz : z ∈ gammaQuadrant) :
    gammaStar z ∈ gammaQuadrant := by
  rw [gammaStar_def, dite_eq_left_of_eq_true (eq_true (mem_gammaQuadrant_iff.mp hz))]
  exact gammaModCurve_mem_gammaQuadrant (norm_Gamma_pos_of_mem hz)
    ((mem_gammaModCurve_of_mem hz).1.trans
      (Classical.choose_spec (existsUnique_gammaPhase_add_two_pi hz)).1.1)

/-- For `z ∈ Complex.gammaQuadrant`, `z.im < (gammaStar z).im`. -/
theorem im_lt_gammaStar_im {z : ℂ} (hz : z ∈ gammaQuadrant) : z.im < (gammaStar z).im := by
  have hcur := mem_gammaModCurve_of_mem hz
  have hspec := (Classical.choose_spec (existsUnique_gammaPhase_add_two_pi hz)).1.1
  have him_star : (gammaStar z).im =
      gammaModCurve ‖Gamma z‖ (Classical.choose (existsUnique_gammaPhase_add_two_pi hz)) := by
    rw [gammaStar_def, dite_eq_left_of_eq_true (eq_true (mem_gammaQuadrant_iff.mp hz))]; simp
  rw [him_star, hcur.2]
  exact strictMonoOn_gammaModCurve (norm_Gamma_pos_of_mem hz) hcur.1 (hcur.1.trans hspec) hspec

/-- For `z ∈ Complex.gammaQuadrant`, `‖z‖ < ‖gammaStar z‖`. -/
theorem norm_lt_norm_gammaStar {z : ℂ} (hz : z ∈ gammaQuadrant) : ‖z‖ < ‖gammaStar z‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg z) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  nlinarith [re_lt_gammaStar_re hz, im_lt_gammaStar_im hz,
    Real.gammaMinPos_pos.trans (re_gt_of_mem hz), im_pos_of_mem hz]

/-- Exact logarithm shift: `TauCeti.logGamma (gammaStar z) = TauCeti.logGamma z + 2 * π * I`. -/
@[simp, grind =]
theorem logGamma_gammaStar {z : ℂ} (hz : z ∈ gammaQuadrant) :
    TauCeti.logGamma (gammaStar z) = TauCeti.logGamma z + 2 * Real.pi * I := by
  have hspec := (Classical.choose_spec (existsUnique_gammaPhase_add_two_pi hz)).1
  apply Complex.ext
  · rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane (gammaStar_mem_gammaQuadrant hz)),
      add_re, TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz)]
    have hnorm : ‖Gamma (gammaStar z)‖ = ‖Gamma z‖ := by
      rw [gammaStar_def, dite_eq_left_of_eq_true (eq_true (mem_gammaQuadrant_iff.mp hz))]
      exact norm_Gamma_gammaModCurve (norm_Gamma_pos_of_mem hz)
        ((mem_gammaModCurve_of_mem hz).1.trans hspec.1)
    simp [hnorm]
  · have him : (TauCeti.logGamma (gammaStar z)).im = (TauCeti.logGamma z).im + 2 * Real.pi := by
      rw [gammaStar_def, dite_eq_left_of_eq_true (eq_true (mem_gammaQuadrant_iff.mp hz))]
      simpa [gammaPhase_apply] using hspec.2
    simp [him]

/-- For `z ∈ Complex.gammaQuadrant`, `Complex.Gamma (gammaStar z) = Complex.Gamma z`. -/
@[simp, grind =]
theorem Gamma_gammaStar {z : ℂ} (hz : z ∈ gammaQuadrant) : Gamma (gammaStar z) = Gamma z := by
  rw [← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane (gammaStar_mem_gammaQuadrant hz)),
    logGamma_gammaStar hz, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
    TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hz)]

/-- Modulus minimality of `gammaStar z` among all `w ∈ Complex.gammaQuadrant` with
`Complex.Gamma w = Complex.Gamma z` and `‖z‖ < ‖w‖`. -/
theorem norm_gammaStar_le_of_Gamma_eq {z w : ℂ} (hz : z ∈ gammaQuadrant) (hw : w ∈ gammaQuadrant)
    (hG : Gamma w = Gamma z) (hnorm : ‖z‖ < ‖w‖) : ‖gammaStar z‖ ≤ ‖w‖ := by
  have hr := norm_Gamma_pos_of_mem hz; have hzcur := mem_gammaModCurve_of_mem hz
  have hwcur := mem_gammaModCurve_of_mem hw; rw [hG] at hwcur
  have hre_lt : z.re < w.re := by
    by_contra hle
    have him_le : w.im ≤ z.im := by
      rw [hzcur.2, hwcur.2]
      exact (strictMonoOn_gammaModCurve hr).monotoneOn hwcur.1 hzcur.1 (not_lt.mp hle)
    have hsq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      nlinarith [Real.gammaMinPos_pos.trans (re_gt_of_mem hw), im_pos_of_mem hw]
    nlinarith [norm_nonneg w, norm_nonneg z]
  have hexp : Complex.exp (TauCeti.logGamma w) = Complex.exp (TauCeti.logGamma z) := by
    rw [TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hw),
      TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hz), hG]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him_eq : (TauCeti.logGamma w).im = (TauCeti.logGamma z).im + (k : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using congrArg Complex.im hk
  have hph_lt : (TauCeti.logGamma z).im < (TauCeti.logGamma w).im := by
    simpa [gammaPhase_apply, ← hzcur.2, ← hwcur.2, re_add_im] using
      strictMonoOn_gammaPhase hr hzcur.1 hwcur.1 hre_lt
  have hk_pos : (1 : ℤ) ≤ k := Int.cast_pos.mp (by nlinarith [Real.pi_pos] : (0 : ℝ) < (k : ℝ))
  have hph_ge : (TauCeti.logGamma (gammaStar z)).im ≤ (TauCeti.logGamma w).im := by
    rw [logGamma_gammaStar hz]; simp only [add_im, mul_im, mul_re, re_ofNat, ofReal_re, im_ofNat,
      ofReal_im, mul_zero, sub_zero, I_im, mul_one, zero_mul, add_zero, I_re]
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith [Real.pi_pos]
  have hzstar := gammaStar_mem_gammaQuadrant hz
  have hzstar_cur := mem_gammaModCurve_of_mem hzstar; rw [Gamma_gammaStar hz] at hzstar_cur
  have hre_le : (gammaStar z).re ≤ w.re :=
    ((strictMonoOn_gammaPhase hr).le_iff_le hzstar_cur.1 hwcur.1).mp
      (by simpa [gammaPhase_apply, ← hzstar_cur.2, ← hwcur.2, re_add_im] using hph_ge)
  have him_le : (gammaStar z).im ≤ w.im := by
    rw [hzstar_cur.2, hwcur.2]
    exact (strictMonoOn_gammaModCurve hr).monotoneOn hzstar_cur.1 hwcur.1 hre_le
  have hsq : ‖gammaStar z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    nlinarith [Real.gammaMinPos_pos.trans (re_gt_of_mem hzstar), im_pos_of_mem hzstar]
  nlinarith [norm_nonneg (gammaStar z), norm_nonneg w]

/-- Sharp arc-length chord bound along `C_r`: for `r > 0` and `gammaModMinRe r < x₁ ≤ x₂`,
`‖(x₂ + y_r(x₂) * I) - (x₁ + y_r(x₁) * I)‖ ≤ (gammaPhase r x₂ - gammaPhase r x₁) / Real.digamma x₁`.
-/
theorem norm_sub_le_phase_diff_div_digamma {r x₁ x₂ : ℝ} (hr : 0 < r) (hx₁ : gammaModMinRe r < x₁)
    (hle : x₁ ≤ x₂) :
    ‖((x₂ : ℂ) + (gammaModCurve r x₂ : ℂ) * I) - ((x₁ : ℂ) + (gammaModCurve r x₁ : ℂ) * I)‖ ≤
      (gammaPhase r x₂ - gammaPhase r x₁) / Real.digamma x₁ := by
  have hx₁_gt := (gammaMinPos_le_gammaModMinRe r).trans_lt hx₁
  have hx₁_pos := Real.gammaMinPos_pos.trans hx₁_gt
  have hdig₁ := (Real.digamma_pos_iff_gammaMinPos_lt hx₁_pos).mpr hx₁_gt
  let f : ℝ → ℂ := fun t ↦
    ((t : ℂ) + (gammaModCurve r t : ℂ) * I) - ((x₁ : ℂ) + (gammaModCurve r x₁ : ℂ) * I)
  let B : ℝ → ℝ := fun t ↦ (gammaPhase r t - gammaPhase r x₁) / Real.digamma x₁
  have hf_d (t : ℝ) (ht : x₁ ≤ t) : HasDerivAt f
      ((1 : ℂ) + ((digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).re /
        (digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).im : ℝ) * I) t :=
    ((((hasDerivAt_id (t : ℂ)).comp_ofReal).add
      (((hasStrictDerivAt_gammaModCurve hr (hx₁.trans_le ht)).hasDerivAt.ofReal_comp).mul_const I)))
      |>.sub_const _
  have hB_d (t : ℝ) (ht : x₁ ≤ t) : HasDerivAt B
      ((((digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).re ^ 2 +
        (digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).im ^ 2) /
        (digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).im) / Real.digamma x₁) t :=
    (((hasStrictDerivAt_gammaPhase hr (hx₁.trans_le ht)).hasDerivAt).sub_const _).div_const _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (a := x₁) (b := x₂) (B := B)
    (fun t ht ↦ (hf_d t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_d t ht.1).hasDerivWithinAt) (by simp [f, B])
    (fun t ht ↦ (hB_d t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_d t ht.1).hasDerivWithinAt)
    (fun t ht ↦ by
      set ψ : ℂ := digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)
      have ht_pos : 0 < t := hx₁_pos.trans_le ht.1
      have him_pos : 0 < ψ.im := digamma_im_pos ht_pos (gammaModCurve_pos hr (hx₁.trans_le ht.1))
      have hre_ge : Real.digamma x₁ ≤ ψ.re :=
        (Real.strictMonoOn_digamma_Ioi.monotoneOn hx₁_pos ht_pos ht.1).trans
          (real_digamma_le_digamma_re ht_pos)
      have hnorm_eq : ‖(1 : ℂ) + ((ψ.re / ψ.im : ℝ) : ℂ) * I‖ = ‖ψ‖ / ψ.im := by
        rw [← Complex.ofReal_one, Complex.norm_add_mul_I, Complex.norm_eq_sqrt_sq_add_sq]
        have hdiv : Real.sqrt (ψ.re ^ 2 + ψ.im ^ 2) / ψ.im =
            Real.sqrt ((ψ.re ^ 2 + ψ.im ^ 2) / ψ.im ^ 2) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq him_pos.le]
        rw [hdiv]; congr 1; field_simp [him_pos.ne']; ring
      rw [hnorm_eq, show ψ.re ^ 2 + ψ.im ^ 2 = ‖ψ‖ ^ 2 by rw [Complex.sq_norm, normSq_apply]; ring,
        div_div, div_le_div_iff₀ him_pos (mul_pos him_pos hdig₁)]
      have hle_norm : Real.digamma x₁ ≤ ‖ψ‖ := hre_ge.trans (Complex.re_le_norm ψ)
      have hmul : ‖ψ‖ * Real.digamma x₁ ≤ ‖ψ‖ ^ 2 := by nlinarith [norm_nonneg ψ]
      linarith [mul_le_mul_of_nonneg_right hmul him_pos.le])
    (right_mem_Icc.mpr hle)

/-- **Repaired sharp upper bound**: for every `z ∈ Complex.gammaQuadrant`,
`‖gammaStar z - z‖ ≤ 2 * π / Real.digamma z.re`. -/
theorem norm_gammaStar_sub_le {z : ℂ} (hz : z ∈ gammaQuadrant) :
    ‖gammaStar z - z‖ ≤ 2 * Real.pi / Real.digamma z.re := by
  have hzcur := mem_gammaModCurve_of_mem hz; have hzstar := gammaStar_mem_gammaQuadrant hz
  have hstar_cur := mem_gammaModCurve_of_mem hzstar; rw [Gamma_gammaStar hz] at hstar_cur
  have hbound := norm_sub_le_phase_diff_div_digamma (norm_Gamma_pos_of_mem hz) hzcur.1
    (re_lt_gammaStar_re hz).le
  rw [← hstar_cur.2, ← hzcur.2, re_add_im, re_add_im] at hbound
  have hdiff : gammaPhase ‖Gamma z‖ (gammaStar z).re - gammaPhase ‖Gamma z‖ z.re = 2 * Real.pi := by
    rw [gammaPhase_apply, gammaPhase_apply, ← hstar_cur.2, ← hzcur.2, re_add_im, re_add_im,
      logGamma_gammaStar hz]; simp
  rwa [hdiff] at hbound

private lemma real_digamma_three_gt : (5 / 6 : ℝ) < Real.digamma 3 := by
  have hne1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : Real.digamma 2 = Real.digamma 1 + 1 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using Real.digamma_apply_add_one hne1
  have h3 : Real.digamma 3 = Real.digamma 2 + 1 / 2 := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using Real.digamma_apply_add_one hne2
  have h1 : Real.digamma 1 = -Real.eulerMascheroniConstant := Real.digamma_one
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

private lemma real_digamma_four_gt : (7 / 6 : ℝ) < Real.digamma 4 := by
  have hne3 : ∀ m : ℕ, (3 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h4 : Real.digamma 4 = Real.digamma 3 + 1 / 3 := by
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using Real.digamma_apply_add_one hne3
  linarith [real_digamma_three_gt]

private lemma norm_digamma_ge_of_re_ge_three_im_ge_three {x y : ℝ} (hx : 3 ≤ x) (hy : 3 ≤ y) :
    (102 / 100 : ℝ) ≤ ‖digamma ((x : ℂ) + (y : ℂ) * I)‖ := by
  have hxpos : 0 < x := by linarith
  have hre : (102 / 100 : ℝ) ≤ (digamma ((x : ℂ) + (y : ℂ) * I)).re := by
    rcases le_or_gt 4 x with hx4 | hx4
    · have hmono : Real.digamma 4 ≤ Real.digamma x :=
        Real.strictMonoOn_digamma_Ioi.monotoneOn (by norm_num) hxpos hx4
      linarith [real_digamma_four_gt, hmono, real_digamma_le_digamma_re (y := y) hxpos]
    · have hmono : Real.digamma 3 ≤ Real.digamma x :=
        Real.strictMonoOn_digamma_Ioi.monotoneOn (by norm_num) hxpos hx
      have hs : Summable fun n : ℕ ↦ y ^ 2 / ((x + n) * ((x + n) ^ 2 + y ^ 2)) := by
        have hre_s := Complex.hasSum_re (summable_gaussSeries ((x : ℂ) + (y : ℂ) * I)).hasSum
        have hre0_s := Complex.hasSum_re (summable_gaussSeries ((x : ℂ) + (0 : ℝ) * I)).hasSum
        have hdiff := (hre_s.summable.sub hre0_s.summable)
        refine hdiff.congr fun n ↦ ?_
        have hxn : (0 : ℝ) < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hden : (0 : ℝ) < (x + n) ^ 2 + y ^ 2 := by positivity
        have h1 : (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + (y : ℂ) * I + n)).re =
            1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + y ^ 2) := by
          rw [sub_re, one_div, inv_re, one_div, inv_re, normSq_apply, normSq_apply]
          simp only [add_re, natCast_re, one_re, add_im, natCast_im, one_im, add_zero, mul_zero,
            ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_one, sub_zero, mul_im, zero_add]
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        have h2 : (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + (0 : ℝ) * I + n)).re =
            1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + (0 : ℝ) ^ 2) := by
          rw [sub_re, one_div, inv_re, one_div, inv_re, normSq_apply, normSq_apply]
          simp only [add_re, natCast_re, one_re, add_im, natCast_im, one_im, add_zero, mul_zero,
            ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_one, mul_im, ofReal_zero,
            zero_re, zero_im, sub_zero]
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [h1, h2]
        field_simp [hxn.ne', hden.ne']; ring
      have hsum := hs.sum_le_tsum (Finset.range 4) fun n _ ↦ by
        have hxn : (0 : ℝ) < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
        positivity
      rw [← digamma_re_sub_real_digamma_eq_tsum (y := y) hxpos] at hsum
      have hterm : ∀ k : ℕ,
          9 / ((4 + (k : ℝ)) * ((4 + (k : ℝ)) ^ 2 + 9)) ≤
            y ^ 2 / ((x + (k : ℝ)) * ((x + (k : ℝ)) ^ 2 + y ^ 2)) := by
        intro k
        have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h4k : 0 < 4 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : x + (k : ℝ) ≤ 4 + (k : ℝ) := by linarith
        have h2 : (x + (k : ℝ)) ^ 2 ≤ (4 + (k : ℝ)) ^ 2 := by nlinarith
        have h3 : (9 : ℝ) ≤ y ^ 2 := by nlinarith
        have h4 : 9 * ((x + (k : ℝ)) * (x + (k : ℝ)) ^ 2) ≤
            y ^ 2 * ((4 + (k : ℝ)) * (4 + (k : ℝ)) ^ 2) :=
          mul_le_mul h3 (mul_le_mul h1 h2 (by positivity) (by positivity))
            (by positivity) (by positivity)
        have h5 : 9 * ((x + (k : ℝ)) * y ^ 2) ≤ y ^ 2 * ((4 + (k : ℝ)) * 9) := by nlinarith
        linarith
      have h0 := hterm 0
      have h1 := hterm 1
      have h2 := hterm 2
      have h3 := hterm 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 hsum
      have hnum : (19 / 100 : ℝ) ≤
          9 / ((4 + 0) * ((4 + 0) ^ 2 + 9)) +
          9 / ((4 + 1) * ((4 + 1) ^ 2 + 9)) +
          9 / ((4 + 2) * ((4 + 2) ^ 2 + 9)) +
          9 / ((4 + 3) * ((4 + 3) ^ 2 + 9)) := by norm_num
      linarith [real_digamma_three_gt, hmono, hsum, h0, h1, h2, h3, hnum]
  exact hre.trans (Complex.re_le_norm _)

/-- **Remark 2.10** (`transAMS.tex`, lines 370–374): for every `z ∈ ℂ` with `Re z ≥ 3` and
`Im z ≥ 3`, the next same-value shift satisfies `‖gammaStar z - z‖ < 2 * π`. -/
theorem norm_gammaStar_sub_lt_two_pi {z : ℂ} (hre : 3 ≤ z.re) (him : 3 ≤ z.im) :
    ‖gammaStar z - z‖ < 2 * Real.pi := by
  have hz : z ∈ gammaQuadrant := mem_gammaQuadrant_iff.mpr
    ⟨Real.gammaMinPos_lt_two.trans (by linarith), by linarith⟩
  have hr := norm_Gamma_pos_of_mem hz
  have hzcur := mem_gammaModCurve_of_mem hz
  have hzstar := gammaStar_mem_gammaQuadrant hz
  have hstar_cur := mem_gammaModCurve_of_mem hzstar
  rw [Gamma_gammaStar hz] at hstar_cur
  let r : ℝ := ‖Gamma z‖
  let x₁ : ℝ := z.re
  let x₂ : ℝ := (gammaStar z).re
  have hx₁ : gammaModMinRe r < x₁ := hzcur.1
  have hle : x₁ ≤ x₂ := (re_lt_gammaStar_re hz).le
  let f : ℝ → ℂ := fun t ↦
    ((t : ℂ) + (gammaModCurve r t : ℂ) * I) - ((x₁ : ℂ) + (gammaModCurve r x₁ : ℂ) * I)
  let B : ℝ → ℝ := fun t ↦ (gammaPhase r t - gammaPhase r x₁) / (102 / 100 : ℝ)
  have hf_d (t : ℝ) (ht : x₁ ≤ t) : HasDerivAt f
      ((1 : ℂ) + ((digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).re /
        (digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).im : ℝ) * I) t :=
    ((((hasDerivAt_id (t : ℂ)).comp_ofReal).add
      (((hasStrictDerivAt_gammaModCurve hr (hx₁.trans_le ht)).hasDerivAt.ofReal_comp).mul_const I)))
      |>.sub_const _
  have hB_d (t : ℝ) (ht : x₁ ≤ t) : HasDerivAt B
      ((((digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).re ^ 2 +
        (digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).im ^ 2) /
        (digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)).im) / (102 / 100 : ℝ)) t :=
    (((hasStrictDerivAt_gammaPhase hr (hx₁.trans_le ht)).hasDerivAt).sub_const _).div_const _
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := f) (a := x₁) (b := x₂) (B := B)
    (fun t ht ↦ (hf_d t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_d t ht.1).hasDerivWithinAt) (by simp [f, B])
    (fun t ht ↦ (hB_d t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_d t ht.1).hasDerivWithinAt)
    (fun t ht ↦ by
      set ψ : ℂ := digamma ((t : ℂ) + (gammaModCurve r t : ℂ) * I)
      have ht_ge : 3 ≤ t := hre.trans ht.1
      have hy_ge : 3 ≤ gammaModCurve r t := by
        have hmono : gammaModCurve r x₁ ≤ gammaModCurve r t :=
          (strictMonoOn_gammaModCurve hr).monotoneOn hx₁ (hx₁.trans_le ht.1) ht.1
        have hcur_eq : z.im = gammaModCurve r x₁ := hzcur.2
        linarith
      have him_pos : 0 < ψ.im := digamma_im_pos (by linarith) (by linarith)
      have hnorm_ge : (102 / 100 : ℝ) ≤ ‖ψ‖ :=
        norm_digamma_ge_of_re_ge_three_im_ge_three ht_ge hy_ge
      have hnorm_eq : ‖(1 : ℂ) + ((ψ.re / ψ.im : ℝ) : ℂ) * I‖ = ‖ψ‖ / ψ.im := by
        rw [← Complex.ofReal_one, Complex.norm_add_mul_I, Complex.norm_eq_sqrt_sq_add_sq]
        have hdiv : Real.sqrt (ψ.re ^ 2 + ψ.im ^ 2) / ψ.im =
            Real.sqrt ((ψ.re ^ 2 + ψ.im ^ 2) / ψ.im ^ 2) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq him_pos.le]
        rw [hdiv]; congr 1; field_simp [him_pos.ne']; ring
      rw [hnorm_eq, show ψ.re ^ 2 + ψ.im ^ 2 = ‖ψ‖ ^ 2 by rw [Complex.sq_norm, normSq_apply]; ring,
        div_div, div_le_div_iff₀ him_pos (by positivity)]
      have hmul : ‖ψ‖ * (102 / 100 : ℝ) ≤ ‖ψ‖ ^ 2 := by nlinarith [norm_nonneg ψ]
      linarith [mul_le_mul_of_nonneg_right hmul him_pos.le])
    (right_mem_Icc.mpr hle)
  have hfeq : f x₂ = gammaStar z - z := by
    change ((x₂ : ℂ) + (gammaModCurve r x₂ : ℂ) * I) - ((x₁ : ℂ) + (gammaModCurve r x₁ : ℂ) * I) =
      gammaStar z - z
    rw [← hstar_cur.2, ← hzcur.2, re_add_im, re_add_im]
  have hdiff : gammaPhase r x₂ - gammaPhase r x₁ = 2 * Real.pi := by
    rw [gammaPhase_apply, gammaPhase_apply, ← hstar_cur.2, ← hzcur.2, re_add_im, re_add_im,
      logGamma_gammaStar hz]
    simp
  have hBeq : B x₂ = 2 * Real.pi / (102 / 100 : ℝ) := by
    change (gammaPhase r x₂ - gammaPhase r x₁) / (102 / 100 : ℝ) = _
    rw [hdiff]
  rw [hfeq, hBeq] at hbound
  have hlt : 2 * Real.pi / (102 / 100 : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  exact hbound.trans_lt hlt

/-- Lower bound for `‖gammaStar z - z‖` from a supremum bound on `‖digamma‖` along
`[z, gammaStar z]`. -/
theorem two_pi_div_le_norm_gammaStar_sub {z : ℂ} (hz : z ∈ gammaQuadrant) {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ w ∈ segment ℝ z (gammaStar z), ‖digamma w‖ ≤ M) :
    2 * Real.pi / M ≤ ‖gammaStar z - z‖ := by
  have hseg := convex_gammaQuadrant.segment_subset hz (gammaStar_mem_gammaQuadrant hz)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := TauCeti.logGamma)
    (f' := digamma) (C := M)
    (fun w hw ↦ (hasStrictDerivAt_logGamma_of_mem (hseg hw)).hasDerivAt.hasDerivWithinAt)
    hM (convex_segment z (gammaStar z)) (left_mem_segment ℝ z (gammaStar z))
    (right_mem_segment ℝ z (gammaStar z))
  rw [logGamma_gammaStar hz, add_sub_cancel_left] at hmv
  have hnorm2pi : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I,
      mul_one]
  rw [hnorm2pi] at hmv; exact (div_le_iff₀' hMpos).mpr hmv

end GammaStar

/-! ### Refutation of false quantitative bounds from the literature -/

section LiteratureRefutations

private lemma diagonal_digamma_estimates :
    let n : ℕ := 2 ^ 30
    let z : ℂ := (n : ℂ) + (n : ℂ) * I
    20 < Real.log (n : ℝ) ∧ z ∈ gammaQuadrant ∧
      (digamma z).re ≤ Real.log (n : ℝ) + 1 ∧ 7 / 10 < (digamma z).im ∧ (digamma z).im < 2 := by
  set n : ℕ := 2 ^ 30; set z : ℂ := (n : ℂ) + (n : ℂ) * I
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge : (100 : ℝ) ≤ n := by norm_num [n]
  have hL : 20 < Real.log (n : ℝ) := by
    have heq : Real.log (n : ℝ) = 30 * Real.log 2 := by
      simp only [n, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith [Real.log_two_gt_d9]
  have hzQ : z ∈ gammaQuadrant := by
    rw [mem_gammaQuadrant_iff]
    exact ⟨by simpa [z] using Real.gammaMinPos_lt_two.trans (by linarith),
      by simpa [z] using hn_pos⟩
  have harg : z.arg = Real.pi / 4 := by
    have h := arg_add_mul_I_of_pos (a := (n : ℝ)) (b := (n : ℝ)) hn_pos
    rw [div_self hn_pos.ne', Real.arctan_one] at h
    have hpi : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    rwa [hpi, Complex.ofReal_natCast] at h
  have hsec := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := z) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
    (by rw [harg, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two] at hsec
  have hnorm_ge : (n : ℝ) ≤ ‖z‖ := by
    simpa [z, abs_of_pos hn_pos] using Complex.abs_re_le_norm z
  have hnorm_le : ‖z‖ ≤ 2 * (n : ℝ) := by
    have h1 := norm_add_le (n : ℂ) ((n : ℂ) * I)
    simp only [Complex.norm_natCast, norm_mul, norm_I, mul_one] at h1; linarith
  have h5 : ‖digamma z - Complex.log z‖ ≤ 1 / 20 := by
    have hsec' : ‖digamma z - Complex.log z‖ ≤ 5 / ‖z‖ := by
      have heq : (1 : ℝ) + 4 / (1 - 0) ^ 2 = 5 := by norm_num
      rwa [heq] at hsec
    exact hsec'.trans ((div_le_div_of_nonneg_left (by norm_num) hn_pos hnorm_ge).trans
      (by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith))
  have hre_diff : |(digamma z).re - Real.log ‖z‖| ≤ 1 / 20 := by
    simpa [Complex.log_re] using (Complex.abs_re_le_norm (digamma z - Complex.log z)).trans h5
  have him_diff : |(digamma z).im - Real.pi / 4| ≤ 1 / 20 := by
    simpa [Complex.log_im, harg] using (Complex.abs_im_le_norm (digamma z - Complex.log z)).trans h5
  have hlog_le : Real.log ‖z‖ ≤ Real.log (n : ℝ) + Real.log 2 := by
    calc Real.log ‖z‖ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by linarith) hnorm_le
      _ = Real.log (n : ℝ) + Real.log 2 := by rw [Real.log_mul two_ne_zero hn_pos.ne']; ring
  refine ⟨hL, hzQ, ?_, ?_, ?_⟩
  · change (digamma z).re ≤ Real.log (n : ℝ) + 1
    linarith [(abs_le.mp hre_diff).2, Real.log_two_lt_d9]
  · change 7 / 10 < (digamma z).im
    linarith [(abs_le.mp him_diff).1, Real.pi_gt_three]
  · change (digamma z).im < 2
    linarith [(abs_le.mp him_diff).2, Real.pi_lt_four]

/-- Counterexample refuting the slope inequality `y_r'(x) ≥ 2 log ⌊x⌋ - 2`. -/
theorem exists_deriv_gammaModCurve_lt_paper_bound :
    ∃ r > 0, ∃ x > gammaModMinRe r, deriv (gammaModCurve r) x < 2 * Real.log (⌊x⌋₊ : ℝ) - 2 := by
  obtain ⟨hL, hzQ, hre, him_lo, _⟩ := diagonal_digamma_estimates
  set n : ℕ := 2 ^ 30; set z : ℂ := (n : ℂ) + (n : ℂ) * I
  have hr := norm_Gamma_pos_of_mem hzQ; have hcur := mem_gammaModCurve_of_mem hzQ
  simp only [z, add_re, natCast_re, mul_re, I_re, mul_zero, natCast_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add] at hcur
  refine ⟨‖Gamma z‖, hr, n, hcur.1, ?_⟩
  rw [(hasStrictDerivAt_gammaModCurve hr hcur.1).hasDerivAt.deriv, ← hcur.2,
    Nat.floor_natCast (R := ℝ) n, show ((n : ℝ) : ℂ) + ((n : ℝ) : ℂ) * I = z by simp [z],
    div_lt_iff₀ (by linarith)]
  nlinarith

/-- Counterexample refuting the phase-rate inequality `φ_r'(x) ≥ 2 (log ⌊x⌋ - 1)²`. -/
theorem exists_deriv_gammaPhase_lt_paper_bound :
    ∃ r > 0, ∃ x > gammaModMinRe r,
      deriv (gammaPhase r) x < 2 * (Real.log (⌊x⌋₊ : ℝ) - 1) ^ 2 := by
  obtain ⟨hL, hzQ, hre, him_lo, him_hi⟩ := diagonal_digamma_estimates
  set n : ℕ := 2 ^ 30; set z : ℂ := (n : ℂ) + (n : ℂ) * I
  have hr := norm_Gamma_pos_of_mem hzQ; have hcur := mem_gammaModCurve_of_mem hzQ
  simp only [z, add_re, natCast_re, mul_re, I_re, mul_zero, natCast_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add] at hcur
  refine ⟨‖Gamma z‖, hr, n, hcur.1, ?_⟩
  rw [(hasStrictDerivAt_gammaPhase hr hcur.1).hasDerivAt.deriv, ← hcur.2,
    Nat.floor_natCast (R := ℝ) n, show ((n : ℝ) : ℂ) + ((n : ℝ) : ℂ) * I = z by simp [z],
    div_lt_iff₀ (by linarith)]
  have hre_pos : 0 < (digamma z).re := by
    have h := digamma_re_pos_of_gammaMinPos_le (x := (n : ℝ)) (y := (n : ℝ))
      (by simpa [z] using (re_gt_of_mem hzQ).le) (by positivity)
    rwa [Complex.ofReal_natCast] at h
  nlinarith

/-- Counterexample refuting the cycle-distance bound `‖z* - z‖ < π / (log ⌊Re z⌋ - 1)²`. -/
theorem exists_paper_bound_lt_norm_gammaStar_sub :
    ∃ z ∈ gammaQuadrant, Real.pi / (Real.log (⌊z.re⌋₊ : ℝ) - 1) ^ 2 < ‖gammaStar z - z‖ := by
  obtain ⟨hL, hzQ, _, _, _⟩ := diagonal_digamma_estimates
  set n : ℕ := 2 ^ 30; set z : ℂ := (n : ℂ) + (n : ℂ) * I
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge : (100 : ℝ) ≤ n := by norm_num [n]
  have hre_z : z.re = n := by simp [z]
  have hL' : 20 < Real.log (n : ℝ) := hL
  have hstep : ‖gammaStar z - z‖ ≤ 1 := by
    have hdig_ge : 19 ≤ Real.digamma z.re := by
      rw [hre_z]
      have h1 : Real.log (n : ℝ) - 1 / (n : ℝ) ≤ Real.digamma (n : ℝ) := by
        linarith [(abs_le.mp (Real.abs_digamma_sub_log_le hn_pos)).1]
      have hinv : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      exact le_trans (by norm_num : (19 : ℝ) ≤ 20 - 1) ((sub_le_sub hL'.le hinv).trans h1)
    calc ‖gammaStar z - z‖ ≤ 2 * Real.pi / Real.digamma z.re := norm_gammaStar_sub_le hzQ
      _ ≤ 2 * Real.pi / 19 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hdig_ge
      _ ≤ 1 := by rw [div_le_one (by norm_num)]; linarith [Real.pi_lt_four]
  have hM : ∀ w ∈ segment ℝ z (gammaStar z), ‖digamma w‖ ≤ Real.log (n : ℝ) + 5 := by
    intro w hw
    have hwQ := convex_gammaQuadrant.segment_subset hzQ (gammaStar_mem_gammaQuadrant hzQ) hw
    have harg_le : |w.arg| ≤ Real.pi - Real.pi / 2 := by
      linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (Real.gammaMinPos_pos.trans
        (re_gt_of_mem hwQ)))]
    have hsec := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) harg_le
    rw [Real.cos_pi_div_two] at hsec
    have hwre_ge : (n : ℝ) ≤ w.re := by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩; simp only [add_re, smul_re, smul_eq_mul, hre_z]
      have h1 := mul_le_mul_of_nonneg_left
        (show (n : ℝ) ≤ (gammaStar z).re by linarith [re_lt_gammaStar_re hzQ, hre_z]) hb
      have h2 : a * (n : ℝ) + b * (n : ℝ) = n := by linear_combination (n : ℝ) * hab
      linarith
    have hwnorm_lo : (n : ℝ) ≤ ‖w‖ :=
      hwre_ge.trans (by simpa [abs_of_pos (hn_pos.trans_le hwre_ge)] using Complex.abs_re_le_norm w)
    have hwnorm_hi : ‖w‖ ≤ 3 * (n : ℝ) := by
      have hdist : ‖w - z‖ ≤ ‖gammaStar z - z‖ := by
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        have hsub : a • z + b • gammaStar z - z = b • (gammaStar z - z) := by
          rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hz_hi : ‖z‖ ≤ 2 * (n : ℝ) := by
        have h1 := norm_add_le (n : ℂ) ((n : ℂ) * I)
        simp only [Complex.norm_natCast, norm_mul, norm_I, mul_one] at h1; linarith
      have htri := norm_add_le (w - z) z; rw [sub_add_cancel] at htri; linarith
    have hlog_norm : ‖Complex.log w‖ ≤ Real.log ‖w‖ + Real.pi / 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))] at h1
      linarith
    have hlog3 : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_gt_d9]
    have hlog_hi : Real.log ‖w‖ ≤ Real.log (n : ℝ) + 2 := by
      calc Real.log ‖w‖ ≤ Real.log (3 * (n : ℝ)) := Real.log_le_log (by linarith) hwnorm_hi
        _ = Real.log 3 + Real.log (n : ℝ) := Real.log_mul (by norm_num) hn_pos.ne'
        _ ≤ Real.log (n : ℝ) + 2 := by linarith
    have hsec' : ‖digamma w - Complex.log w‖ ≤ 5 / ‖w‖ := by
      have heq : (1 : ℝ) + 4 / (1 - 0) ^ 2 = 5 := by norm_num
      rwa [heq] at hsec
    have h5 : 5 / ‖w‖ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have htri := norm_add_le (digamma w - Complex.log w) (Complex.log w)
    rw [sub_add_cancel] at htri; linarith [Real.pi_lt_four]
  refine ⟨z, hzQ, ?_⟩
  rw [hre_z, Nat.floor_natCast (R := ℝ) n]
  refine lt_of_lt_of_le ?_
    (two_pi_div_le_norm_gammaStar_sub hzQ (by linarith : 0 < Real.log (n : ℝ) + 5) hM)
  rw [div_lt_div_iff₀ (by nlinarith) (by linarith)]
  have hsq : Real.log (n : ℝ) + 5 < 2 * (Real.log (n : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith [Real.pi_pos]

end LiteratureRefutations

end Papers.arxiv_2310_01658
