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
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Fixed-Argument Curves of Euler's Gamma Function in the Upper-Right Quadrant

Formalization of Proposition 2.11 (`\label{prop:fixarg}`) and Corollary 2.12
(`\label{cor:modonfixarg}`, together with the discontinuous branch-jumping counterexample and
continuous single-branch repair) of Sebastian Eterović and Adele Padgett, *Some equations involving
the gamma function*, `arXiv:2310.01658` (`transAMS.tex`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».gammaArgCurve`, `Papers.«arxiv-2310.01658».im_logGamma_gammaArgCurve`:
  fixed-unwrapped-argument curve `y_θ : (α, ∞) → (0, ∞)` with `(logGamma (x + i y_θ(x))).im = θ`.
- `Papers.«arxiv-2310.01658».arg_Gamma_eq_iff_gammaArgCurve`,
  `Papers.«arxiv-2310.01658».pairwiseDisjoint_gammaArgCurve_graph`,
  `Papers.«arxiv-2310.01658».setOf_arg_Gamma_eq_eq_iUnion`: disjoint-union decomposition of
  `{z ∈ Q_{α,0} | (Γ z).arg = θ₀}` into `C¹` branches `gammaArgCurve (θ₀ + 2π k)`.
- `Papers.«arxiv-2310.01658».exists_pos_arg_Gamma_eq_and_norm_Gamma_lt_one`,
  `Papers.«arxiv-2310.01658».tendsto_norm_Gamma_div_exp_of_continuousOn_arg_Gamma_eq`:
  branch-jumping counterexample and repaired super-exponential growth along continuous branches.

## Source correspondence

- Proposition 2.11 (`\label{prop:fixarg}`): `gammaArgCurve`, `contDiffOn_gammaArgCurve`,
  `strictAntiOn_gammaArgCurve`, `setOf_arg_Gamma_eq_eq_iUnion`.
- Corollary 2.12 (`\label{cor:modonfixarg}`): `tendsto_norm_Gamma_gammaArgCurve_div_exp_atTop`,
  `tendsto_norm_Gamma_div_exp_of_continuousOn_arg_Gamma_eq`.

## Formalization notes

- Corollary 2.12 requires continuity (staying on one `C¹` branch) to exclude branch-jumping
  functions `y : (α, ∞) → (0, ∞)` with `‖Γ(x + i y(x))‖ < 1`
  (`exists_pos_arg_Gamma_eq_and_norm_Gamma_lt_one`);
  see `README.md#formalization-notes`.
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


/-! ### Fixed-argument curves `y_θ(x)` -/

section FixedArgumentCurves

/-- For every `θ > 0` and `x > Real.gammaMinPos`, there is a unique `y > 0` such that
`(TauCeti.logGamma (x + y * I)).im = θ`. -/
theorem existsUnique_im_logGamma_eq {θ x : ℝ} (hθ : 0 < θ) (hx : Real.gammaMinPos < x) :
    ∃! y : ℝ, 0 < y ∧ (TauCeti.logGamma ((x : ℂ) + (y : ℂ) * I)).im = θ := by
  have hxpos := Real.gammaMinPos_pos.trans hx
  obtain ⟨B, hB⟩ := ((tendsto_im_logGamma_im_atTop hx.le).eventually_ge_atTop θ)
    |>.exists_forall_of_atTop
  have hcont : ContinuousOn (fun y : ℝ ↦ (TauCeti.logGamma ((x : ℂ) + (y : ℂ) * I)).im)
      (Icc 0 (max 1 B)) := fun y _ ↦
    (hasDerivAt_im_logGamma_im hxpos).continuousAt.continuousWithinAt
  have h0val : (TauCeti.logGamma ((x : ℂ) + (0 : ℝ) * I)).im = 0 := by
    simp [TauCeti.logGamma_ofReal hxpos]
  obtain ⟨y, hyIcc, hyθ⟩ := intermediate_value_Icc (le_trans zero_le_one (le_max_left _ _)) hcont
    ⟨by rw [h0val]; exact hθ.le, hB _ (le_max_right _ _)⟩
  have hypos : 0 < y := lt_of_le_of_ne hyIcc.1 fun h ↦ by
    dsimp only at hyθ; rw [← h, h0val] at hyθ; linarith
  exact ⟨y, ⟨hypos, hyθ⟩, fun y' ⟨hy'pos, hy'θ⟩ ↦
    (strictMonoOn_im_logGamma_im hx.le).injOn hy'pos.le hypos.le (hy'θ.trans hyθ.symm)⟩

/-- The fixed-argument curve `y_θ(x)`: for `θ > 0` and `x > Real.gammaMinPos`, the unique `y > 0`
satisfying `(TauCeti.logGamma (x + y * I)).im = θ`. -/
def gammaArgCurve (θ x : ℝ) : ℝ :=
  if h : 0 < θ ∧ Real.gammaMinPos < x then Classical.choose (existsUnique_im_logGamma_eq h.1 h.2)
  else 0

/-- Definitional unfolding of `gammaArgCurve`. -/
theorem gammaArgCurve_def (θ x : ℝ) :
    gammaArgCurve θ x = if h : 0 < θ ∧ Real.gammaMinPos < x then
      Classical.choose (existsUnique_im_logGamma_eq h.1 h.2) else 0 := (rfl)

/-- For `θ > 0` and `x > Real.gammaMinPos`, `gammaArgCurve θ x > 0`. -/
theorem gammaArgCurve_pos {θ x : ℝ} (hθ : 0 < θ) (hx : Real.gammaMinPos < x) :
    0 < gammaArgCurve θ x := by
  rw [gammaArgCurve_def, dite_eq_left_of_eq_true (eq_true ⟨hθ, hx⟩)]
  exact (Classical.choose_spec (existsUnique_im_logGamma_eq hθ hx)).1.1

/-- For `θ > 0` and `x > Real.gammaMinPos`,
`(TauCeti.logGamma (x + gammaArgCurve θ x * I)).im = θ`. -/
@[simp, grind =]
theorem im_logGamma_gammaArgCurve {θ x : ℝ} (hθ : 0 < θ) (hx : Real.gammaMinPos < x) :
    (TauCeti.logGamma ((x : ℂ) + (gammaArgCurve θ x : ℂ) * I)).im = θ := by
  rw [gammaArgCurve_def, dite_eq_left_of_eq_true (eq_true ⟨hθ, hx⟩)]
  exact (Classical.choose_spec (existsUnique_im_logGamma_eq hθ hx)).1.2

/-- Every point on `gammaArgCurve θ` over `x > Real.gammaMinPos` lies in `gammaQuadrant`. -/
theorem gammaArgCurve_mem_gammaQuadrant {θ x : ℝ} (hθ : 0 < θ) (hx : Real.gammaMinPos < x) :
    (x : ℂ) + (gammaArgCurve θ x : ℂ) * I ∈ gammaQuadrant := by
  rw [mem_gammaQuadrant_iff]; exact ⟨by simpa using hx, by simpa using gammaArgCurve_pos hθ hx⟩

/-- Uniqueness characterization of `gammaArgCurve θ` on `Complex.gammaQuadrant`. -/
theorem eq_gammaArgCurve_of_im_logGamma_eq {θ x y : ℝ} (hθ : 0 < θ) (hx : Real.gammaMinPos < x)
    (hy : 0 < y) (heq : (TauCeti.logGamma ((x : ℂ) + (y : ℂ) * I)).im = θ) :
    y = gammaArgCurve θ x := by
  rw [gammaArgCurve_def, dite_eq_left_of_eq_true (eq_true ⟨hθ, hx⟩)]
  exact (Classical.choose_spec (existsUnique_im_logGamma_eq hθ hx)).2 y ⟨hy, heq⟩

/-- For every `θ > 0`, `gammaArgCurve θ` is strictly decreasing on `(Real.gammaMinPos, ∞)`.
-/
theorem strictAntiOn_gammaArgCurve {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (gammaArgCurve θ) (Ioi Real.gammaMinPos) := by
  intro x₁ hx₁ x₂ hx₂ hlt; by_contra hle
  have h1 := strictMonoOn_im_logGamma_re (gammaArgCurve_pos hθ hx₁)
    (Real.gammaMinPos_pos.trans hx₁) (Real.gammaMinPos_pos.trans hx₂) hlt
  have h2 := (strictMonoOn_im_logGamma_im hx₂.le).monotoneOn (gammaArgCurve_pos hθ hx₁).le
    (gammaArgCurve_pos hθ hx₂).le (not_lt.mp hle)
  dsimp only at h1 h2; rw [im_logGamma_gammaArgCurve hθ hx₁] at h1
  rw [im_logGamma_gammaArgCurve hθ hx₂] at h2; linarith

/-- Exact strict derivative of `gammaArgCurve θ` on `(Real.gammaMinPos, ∞)`:
`y_θ'(x) = -Im ψ(z) / Re ψ(z)`. -/
theorem hasStrictDerivAt_gammaArgCurve {θ x : ℝ} (hθ : 0 < θ) (hx : Real.gammaMinPos < x) :
    HasStrictDerivAt (gammaArgCurve θ)
      (-(digamma ((x : ℂ) + (gammaArgCurve θ x : ℂ) * I)).im /
        (digamma ((x : ℂ) + (gammaArgCurve θ x : ℂ) * I)).re) x := by
  set z : ℂ := (x : ℂ) + (gammaArgCurve θ x : ℂ) * I
  have hz := gammaArgCurve_mem_gammaQuadrant hθ hx
  let uθ : ℝ → ℝ := fun t ↦ (TauCeti.logGamma ((t : ℂ) + (gammaArgCurve θ t : ℂ) * I)).re
  set u₀ : ℝ := uθ x
  have hlogz : TauCeti.logGamma z = (u₀ : ℂ) + (θ : ℂ) * I := by
    apply Complex.ext <;> simp [u₀, uθ, z, im_logGamma_gammaArgCurve hθ hx]
  have hw : (u₀ : ℂ) + (θ : ℂ) * I ∈ TauCeti.logGamma '' gammaQuadrant := ⟨z, hz, hlogz⟩
  have hL : HasStrictDerivAt logGammaInv (digamma z)⁻¹ ((u₀ : ℂ) + (θ : ℂ) * I) := by
    have h := hasStrictDerivAt_logGammaInv hw; rwa [← hlogz, logGammaInv_logGamma hz, hlogz] at h
  have hline : HasStrictDerivAt (fun u : ℝ ↦ (u : ℂ) + (θ : ℂ) * I) (1 : ℂ) u₀ := by
    simpa using Complex.ofRealCLM.hasStrictFDerivAt.hasStrictDerivAt.add_const ((θ : ℂ) * I)
  have hcomp : HasStrictDerivAt (fun u : ℝ ↦ logGammaInv ((u : ℂ) + (θ : ℂ) * I))
      (digamma z)⁻¹ u₀ := by
    simpa only [Function.comp_def, mul_one] using hL.comp u₀ hline
  have hre_pos : 0 < (digamma z).re :=
    digamma_re_pos_of_gammaMinPos_le hx.le (gammaArgCurve_pos hθ hx).ne'
  have hden_pos : 0 < (digamma z).re ^ 2 + (digamma z).im ^ 2 := by positivity
  have hξ : HasStrictDerivAt (fun u : ℝ ↦ (logGammaInv ((u : ℂ) + (θ : ℂ) * I)).re)
      ((digamma z).re / ((digamma z).re ^ 2 + (digamma z).im ^ 2)) u₀ :=
    (Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt u₀ hcomp).congr_deriv (by
      simp [z, inv_re, normSq_apply]; ring)
  have hη : HasStrictDerivAt (fun u : ℝ ↦ (logGammaInv ((u : ℂ) + (θ : ℂ) * I)).im)
      (-(digamma z).im / ((digamma z).re ^ 2 + (digamma z).im ^ 2)) u₀ :=
    (Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt u₀ hcomp).congr_deriv (by
      simp [z, inv_im, normSq_apply]; ring)
  have hleft : ∀ᶠ u : ℝ in 𝓝 u₀, uθ (logGammaInv ((u : ℂ) + (θ : ℂ) * I)).re = u := by
    have hopen : IsOpen {u : ℝ | (u : ℂ) + (θ : ℂ) * I ∈ TauCeti.logGamma '' gammaQuadrant} :=
      isOpen_logGamma_image_gammaQuadrant.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hw] with u hu
    set ζ := logGammaInv ((u : ℂ) + (θ : ℂ) * I)
    have hζ := logGammaInv_mem_gammaQuadrant hu; have hLζ := logGamma_logGammaInv hu
    have hζim := eq_gammaArgCurve_of_im_logGamma_eq hθ (re_gt_of_mem hζ) (im_pos_of_mem hζ)
      (by simp [re_add_im, hLζ])
    dsimp only [uθ]; rw [← hζim, re_add_im, hLζ]; simp
  have huθ : HasStrictDerivAt uθ
      (((digamma z).re ^ 2 + (digamma z).im ^ 2) / (digamma z).re) x := by
    have hinv := hξ.to_local_left_inverse (div_pos hre_pos hden_pos).ne' hleft
    have hval_x : (logGammaInv ((u₀ : ℂ) + (θ : ℂ) * I)).re = x := by
      rw [← hlogz, logGammaInv_logGamma hz]; simp
    rw [hval_x, inv_div] at hinv; exact hinv
  have hcongr : gammaArgCurve θ =ᶠ[𝓝 x]
      (fun u : ℝ ↦ (logGammaInv ((u : ℂ) + (θ : ℂ) * I)).im) ∘ uθ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    set ζ : ℂ := (t : ℂ) + (gammaArgCurve θ t : ℂ) * I
    have hLζ : TauCeti.logGamma ζ = (uθ t : ℂ) + (θ : ℂ) * I := by
      apply Complex.ext <;> simp [uθ, ζ, im_logGamma_gammaArgCurve hθ ht]
    simp only [Function.comp_apply, ← hLζ, logGammaInv_logGamma
      (gammaArgCurve_mem_gammaQuadrant hθ ht), ζ, add_im, ofReal_im, mul_im, ofReal_re, I_im,
      mul_one, I_re, mul_zero, add_zero, zero_add]
  refine ((hη.comp x huθ).congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  dsimp only [z] at hre_pos hden_pos ⊢; field_simp [hden_pos.ne', hre_pos.ne']

/-- For every `θ > 0` and `x > Real.gammaMinPos`, `deriv (gammaArgCurve θ) x < 0`. -/
theorem deriv_gammaArgCurve_neg {θ x : ℝ} (hθ : 0 < θ) (hx : Real.gammaMinPos < x) :
    deriv (gammaArgCurve θ) x < 0 := by
  rw [(hasStrictDerivAt_gammaArgCurve hθ hx).hasDerivAt.deriv]
  exact div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (digamma_im_pos (Real.gammaMinPos_pos.trans hx) (gammaArgCurve_pos hθ hx)))
    (digamma_re_pos_of_gammaMinPos_le hx.le (gammaArgCurve_pos hθ hx).ne')

/-- For every `θ > 0`, `deriv (gammaArgCurve θ) x → 0` as `x → +∞`. -/
theorem tendsto_deriv_gammaArgCurve_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (deriv (gammaArgCurve θ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds (x := Real.pi / 2 + 1).div_atTop Real.tendsto_digamma_atTop)
  filter_upwards [eventually_gt_atTop (max Real.gammaMinPos 1)] with x hx
  have hxα : Real.gammaMinPos < x := (le_max_left _ _).trans_lt hx
  have hx1 : 1 < x := (le_max_right _ _).trans_lt hx
  have hxpos : 0 < x := by linarith
  have hypos := gammaArgCurve_pos hθ hxα
  rw [(hasStrictDerivAt_gammaArgCurve hθ hxα).hasDerivAt.deriv, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (digamma_im_pos hxpos hypos),
    abs_of_pos (digamma_re_pos_of_gammaMinPos_le hxα.le hypos.ne')]
  have him_le : (digamma ((x : ℂ) + (gammaArgCurve θ x : ℂ) * I)).im ≤ Real.pi / 2 + 1 := by
    have h2 : 1 / (2 * x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [digamma_im_lt_pi_div_two_add_inv_two_mul hxpos hypos]
  exact div_le_div₀ (by positivity) him_le
    ((Real.digamma_pos_iff_gammaMinPos_lt hxpos).mpr hxα) (real_digamma_le_digamma_re hxpos)

/-- For every `θ > 0`, `gammaArgCurve θ` is `C^1` on `(Real.gammaMinPos, ∞)`. -/
theorem contDiffOn_gammaArgCurve {θ : ℝ} (hθ : 0 < θ) :
    ContDiffOn ℝ 1 (gammaArgCurve θ) (Ioi Real.gammaMinPos) := by
  have hcurve : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (gammaArgCurve θ x : ℂ) * I)
      (Ioi Real.gammaMinPos) :=
    continuous_ofReal.continuousOn.add ((continuous_ofReal.comp_continuousOn fun x hx ↦
      (hasStrictDerivAt_gammaArgCurve hθ hx).hasDerivAt.continuousAt.continuousWithinAt).mul
      continuousOn_const)
  have hdig := continuousOn_digamma_gammaQuadrant.comp hcurve
    (fun _ hx ↦ gammaArgCurve_mem_gammaQuadrant hθ hx)
  exact contDiffOn_one_of_hasStrictDerivAt isOpen_Ioi
    (fun _ hx ↦ hasStrictDerivAt_gammaArgCurve hθ hx)
    ((Complex.continuous_im.comp_continuousOn hdig).neg.div
      (Complex.continuous_re.comp_continuousOn hdig) fun x hx ↦
        (digamma_re_pos_of_gammaMinPos_le hx.le (gammaArgCurve_pos hθ hx).ne').ne')

/-- Super-exponential modulus growth along any fixed-argument curve `y_θ`. -/
theorem tendsto_norm_Gamma_gammaArgCurve_div_exp_atTop {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ ‖Gamma ((x : ℂ) + (gammaArgCurve θ x : ℂ) * I)‖ / Real.exp (c * x))
      atTop atTop := by
  set x₀ : ℝ := Real.gammaMinPos + 1; have hx₀ : Real.gammaMinPos < x₀ := by linarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_norm_Gamma_div_exp_re_atTop (gammaArgCurve θ x₀) c)
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hxα := hx₀.trans_le hx
  exact div_le_div_of_nonneg_right
    ((strictAntiOn_norm_Gamma_im (Real.gammaMinPos_pos.trans hxα)).antitoneOn
      (gammaArgCurve_pos hθ hxα).le (gammaArgCurve_pos hθ hx₀).le
      ((strictAntiOn_gammaArgCurve hθ).antitoneOn hx₀ hxα hx)) (Real.exp_pos _).le

private lemma arg_exp_eq_iff_exists_int {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioc (-Real.pi) Real.pi) (w : ℂ) :
    (Complex.exp w).arg = θ₀ ↔ ∃ k : ℤ, w.im = θ₀ + 2 * Real.pi * (k : ℝ) := by
  have hexp_re : Complex.exp w = (Real.exp w.re : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
    conv_lhs => rw [← re_add_im w]
    rw [Complex.exp_add, ofReal_exp]
  constructor
  · intro harg
    have hpolar := Complex.norm_mul_exp_arg_mul_I (Complex.exp w)
    rw [harg, Complex.norm_exp, ofReal_exp, ← Complex.exp_add] at hpolar
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hpolar.symm
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [add_im, ofReal_re, ofReal_im, mul_im, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, mul_re, re_ofNat, im_ofNat, sub_zero, intCast_re, intCast_im, zero_mul] at him
    linarith
  · rintro ⟨k, hk⟩
    have hsub : (w.im : ℂ) * I = (θ₀ : ℂ) * I + (k : ℂ) * (2 * Real.pi * I) := by
      rw [hk]; push_cast; ring
    rw [hexp_re, Complex.arg_real_mul _ (Real.exp_pos w.re),
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, hsub⟩, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hθ₀.1, by linarith [hθ₀.2]⟩]

/-- Characterization of `{z ∈ Complex.gammaQuadrant | (Complex.Gamma z).arg = θ₀}` for
`θ₀ ∈ (-π, π]` as the union over `{k : ℤ | 0 < θ₀ + 2 * π * k}` of the graphs of
`gammaArgCurve (θ₀ + 2 * π * k)`. -/
theorem arg_Gamma_eq_iff_gammaArgCurve {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioc (-Real.pi) Real.pi)
    {z : ℂ} (hz : z ∈ gammaQuadrant) :
    (Gamma z).arg = θ₀ ↔
      ∃ k : ℤ, 0 < θ₀ + 2 * Real.pi * (k : ℝ) ∧
        z.im = gammaArgCurve (θ₀ + 2 * Real.pi * (k : ℝ)) z.re := by
  have hslit := gammaQuadrant_subset_slitPlane hz
  rw [← TauCeti.exp_logGamma hslit, arg_exp_eq_iff_exists_int hθ₀]
  constructor
  · rintro ⟨k, hk⟩
    have him_pos : 0 < (TauCeti.logGamma z).im := by
      simpa [re_add_im] using im_logGamma_pos_of_gammaMinPos_le (re_gt_of_mem hz).le
        (im_pos_of_mem hz)
    have hpos : 0 < θ₀ + 2 * Real.pi * (k : ℝ) := hk ▸ him_pos
    exact ⟨k, hpos, eq_gammaArgCurve_of_im_logGamma_eq hpos (re_gt_of_mem hz) (im_pos_of_mem hz)
      (by simpa [re_add_im] using hk)⟩
  · rintro ⟨k, hk, hy⟩
    refine ⟨k, ?_⟩
    have him := im_logGamma_gammaArgCurve hk (re_gt_of_mem hz)
    rw [← hy, re_add_im] at him
    exact him

/-- Distinct integer branches `θ₀ + 2 * π * k` (`k : ℤ`) produce pairwise disjoint
fixed-argument curves in `Complex.gammaQuadrant`. -/
theorem eq_of_mem_gammaArgCurve_graph {θ₀ : ℝ} {k₁ k₂ : ℤ}
    (hk₁ : 0 < θ₀ + 2 * Real.pi * (k₁ : ℝ)) (hk₂ : 0 < θ₀ + 2 * Real.pi * (k₂ : ℝ))
    {z : ℂ} (hz : z ∈ gammaQuadrant)
    (h₁ : z.im = gammaArgCurve (θ₀ + 2 * Real.pi * (k₁ : ℝ)) z.re)
    (h₂ : z.im = gammaArgCurve (θ₀ + 2 * Real.pi * (k₂ : ℝ)) z.re) :
    k₁ = k₂ := by
  have him₁ := im_logGamma_gammaArgCurve hk₁ (re_gt_of_mem hz)
  have him₂ := im_logGamma_gammaArgCurve hk₂ (re_gt_of_mem hz)
  rw [← h₁, re_add_im] at him₁
  rw [← h₂, re_add_im] at him₂
  have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by
    have hdiff : 2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) = 0 := by linarith [him₁.symm.trans him₂]
    have hsub := (mul_eq_zero.mp hdiff).resolve_left (by positivity)
    linarith
  exact Int.cast_injective hcast

/-- The graphs of `gammaArgCurve (θ₀ + 2 * π * k)` inside `Complex.gammaQuadrant` are
pairwise disjoint across `{k : ℤ | 0 < θ₀ + 2 * π * k}`. -/
theorem pairwiseDisjoint_gammaArgCurve_graph (θ₀ : ℝ) :
    Set.PairwiseDisjoint {k : ℤ | 0 < θ₀ + 2 * Real.pi * (k : ℝ)}
      (fun k : ℤ ↦
        {z ∈ gammaQuadrant | z.im = gammaArgCurve (θ₀ + 2 * Real.pi * (k : ℝ)) z.re}) := by
  intro k₁ hk₁ k₂ hk₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  exact hne (eq_of_mem_gammaArgCurve_graph hk₁ hk₂ hz₁.1 hz₁.2 hz₂.2)

/-- Disjoint-union decomposition of `{z ∈ Complex.gammaQuadrant | (Complex.Gamma z).arg = θ₀}`
for `θ₀ ∈ (-π, π]` into the graphs of `gammaArgCurve (θ₀ + 2 * π * k)`. -/
theorem setOf_arg_Gamma_eq_eq_iUnion {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioc (-Real.pi) Real.pi) :
    {z ∈ gammaQuadrant | (Gamma z).arg = θ₀} =
      ⋃ k : {k : ℤ // 0 < θ₀ + 2 * Real.pi * (k : ℝ)},
        {z ∈ gammaQuadrant | z.im = gammaArgCurve (θ₀ + 2 * Real.pi * (k.1 : ℝ)) z.re} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨hz, harg⟩
    obtain ⟨k, hk, hy⟩ := (arg_Gamma_eq_iff_gammaArgCurve hθ₀ hz).mp harg
    exact ⟨k, hk, hz, hy⟩
  · rintro ⟨k, hk, hz, hy⟩
    exact ⟨hz, (arg_Gamma_eq_iff_gammaArgCurve hθ₀ hz).mpr ⟨k, hk, hy⟩⟩

private lemma eq_of_continuousOn_Icc_of_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hint : ∀ t ∈ Icc a b, ∃ k : ℤ, f t = (k : ℝ)) :
    f a = f b := by
  by_contra hne
  obtain ⟨ka, hka⟩ := hint a (left_mem_Icc.mpr hab)
  obtain ⟨kb, hkb⟩ := hint b (right_mem_Icc.mpr hab)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk_lt : ka < kb := by exact_mod_cast (by linarith : (ka : ℝ) < (kb : ℝ))
    have hk_le : (ka : ℝ) + 1 ≤ (kb : ℝ) := by exact_mod_cast hk_lt
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hcont
      (show (ka : ℝ) + 1 / 2 ∈ Icc (f a) (f b) by rw [hka, hkb]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨m, hm⟩ := hint t ht
    have hm_int : 2 * m = 2 * ka + 1 := by
      exact_mod_cast (by linarith [hm.symm.trans hft] : 2 * (m : ℝ) = 2 * (ka : ℝ) + 1)
    omega
  · have hk_lt : kb < ka := by exact_mod_cast (by linarith : (kb : ℝ) < (ka : ℝ))
    have hk_le : (kb : ℝ) + 1 ≤ (ka : ℝ) := by exact_mod_cast hk_lt
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hab hcont
      (show (kb : ℝ) + 1 / 2 ∈ Icc (f b) (f a) by rw [hka, hkb]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨m, hm⟩ := hint t ht
    have hm_int : 2 * m = 2 * kb + 1 := by
      exact_mod_cast (by linarith [hm.symm.trans hft] : 2 * (m : ℝ) = 2 * (kb : ℝ) + 1)
    omega

/-- Any continuous positive curve `y : ℝ → ℝ` on `(Real.gammaMinPos, ∞)` along which
`(Complex.Gamma (x + y x * I)).arg = θ₀` (`θ₀ ∈ (-π, π]`) coincides with a single branch
`gammaArgCurve (θ₀ + 2 * π * k)` (`0 < θ₀ + 2 * π * k`). -/
theorem eq_gammaArgCurve_of_continuousOn_arg_Gamma_eq {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioc (-Real.pi) Real.pi) {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ioi Real.gammaMinPos))
    (hy_pos : ∀ x > Real.gammaMinPos, 0 < y x)
    (harg : ∀ x > Real.gammaMinPos, (Gamma ((x : ℂ) + (y x : ℂ) * I)).arg = θ₀) :
    ∃ k : ℤ, 0 < θ₀ + 2 * Real.pi * (k : ℝ) ∧
      ∀ x > Real.gammaMinPos, y x = gammaArgCurve (θ₀ + 2 * Real.pi * (k : ℝ)) x := by
  let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y x : ℂ) * I
  let φ : ℝ → ℝ := fun x ↦ ((TauCeti.logGamma (γ x)).im - θ₀) / (2 * Real.pi)
  have hγ_mem {x : ℝ} (hx : Real.gammaMinPos < x) : γ x ∈ gammaQuadrant := by
    rw [mem_gammaQuadrant_iff]; exact ⟨by simpa [γ] using hx, by simpa [γ] using hy_pos x hx⟩
  have hγ_cont : ContinuousOn γ (Ioi Real.gammaMinPos) :=
    continuous_ofReal.continuousOn.add ((continuous_ofReal.comp_continuousOn hy_cont).mul
      continuousOn_const)
  have hφ_cont : ContinuousOn φ (Ioi Real.gammaMinPos) := by
    have hlog : ContinuousOn (TauCeti.logGamma ∘ γ) (Ioi Real.gammaMinPos) :=
      (TauCeti.differentiableOn_logGamma.continuousOn.comp hγ_cont
        fun x hx ↦ gammaQuadrant_subset_slitPlane (hγ_mem hx))
    exact ((Complex.continuous_im.comp_continuousOn hlog).sub continuousOn_const).div_const _
  have hφ_int {x : ℝ} (hx : Real.gammaMinPos < x) :
      ∃ k : ℤ, 0 < θ₀ + 2 * Real.pi * (k : ℝ) ∧ φ x = (k : ℝ) := by
    obtain ⟨k, hk, hy_eq⟩ := (arg_Gamma_eq_iff_gammaArgCurve hθ₀ (hγ_mem hx)).mp (harg x hx)
    simp only [γ, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add] at hy_eq
    have him := im_logGamma_gammaArgCurve hk hx
    rw [← hy_eq] at him
    refine ⟨k, hk, ?_⟩
    dsimp only [φ, γ]
    rw [him]
    field_simp [Real.pi_pos.ne']
    ring
  set x₀ : ℝ := Real.gammaMinPos + 1
  have hx₀ : Real.gammaMinPos < x₀ := by dsimp only [x₀]; linarith
  obtain ⟨k₀, hk₀, hφ₀⟩ := hφ_int hx₀
  refine ⟨k₀, hk₀, fun x hx ↦ ?_⟩
  obtain ⟨k, _, hφx⟩ := hφ_int hx
  have hφ_eq : φ x = φ x₀ := by
    rcases le_total x x₀ with hle | hle
    · exact eq_of_continuousOn_Icc_of_int hle (hφ_cont.mono fun u hu ↦ hx.trans_le hu.1)
        fun t ht ↦ let ⟨m, _, hm⟩ := hφ_int (hx.trans_le ht.1); ⟨m, hm⟩
    · exact (eq_of_continuousOn_Icc_of_int hle (hφ_cont.mono fun u hu ↦ hx₀.trans_le hu.1)
        fun t ht ↦ let ⟨m, _, hm⟩ := hφ_int (hx₀.trans_le ht.1); ⟨m, hm⟩).symm
  have hk_eq : k = k₀ := Int.cast_injective (α := ℝ) (by linarith [hφx, hφ₀, hφ_eq])
  subst hk_eq
  have him_eq : (TauCeti.logGamma ((x : ℂ) + (y x : ℂ) * I)).im =
      θ₀ + 2 * Real.pi * (k : ℝ) := by
    dsimp only [φ, γ] at hφx
    have hmul := (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hφx
    linarith
  exact eq_gammaArgCurve_of_im_logGamma_eq hk₀ hx (hy_pos x hx) him_eq

/-- Super-exponential modulus growth of `Complex.Gamma` along any continuous positive curve
`y : ℝ → ℝ` on `(Real.gammaMinPos, ∞)` with `(Complex.Gamma (x + y x * I)).arg = θ₀`
(`θ₀ ∈ (-π, π]`). -/
theorem tendsto_norm_Gamma_div_exp_of_continuousOn_arg_Gamma_eq {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioc (-Real.pi) Real.pi) {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ioi Real.gammaMinPos))
    (hy_pos : ∀ x > Real.gammaMinPos, 0 < y x)
    (harg : ∀ x > Real.gammaMinPos, (Gamma ((x : ℂ) + (y x : ℂ) * I)).arg = θ₀) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ ‖Gamma ((x : ℂ) + (y x : ℂ) * I)‖ / Real.exp (c * x)) atTop atTop := by
  obtain ⟨k, hk, hy_eq⟩ := eq_gammaArgCurve_of_continuousOn_arg_Gamma_eq hθ₀ hy_cont hy_pos harg
  refine (tendsto_norm_Gamma_gammaArgCurve_div_exp_atTop hk c).congr' ?_
  filter_upwards [eventually_gt_atTop Real.gammaMinPos] with x hx
  rw [hy_eq x hx]

/-- Sharpness witness for continuity in fixed-argument modulus growth: for every `θ₀ ∈ (-π, π]`,
there exists a (discontinuous, branch-jumping) function `y : ℝ → ℝ` with `0 < y x` and
`(Complex.Gamma (x + y x * I)).arg = θ₀` for all `x > Real.gammaMinPos`, yet
`‖Complex.Gamma (x + y x * I)‖ < 1` for all `x > Real.gammaMinPos`. -/
theorem exists_pos_arg_Gamma_eq_and_norm_Gamma_lt_one {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioc (-Real.pi) Real.pi) :
    ∃ y : ℝ → ℝ, ∀ x > Real.gammaMinPos,
      0 < y x ∧ (Gamma ((x : ℂ) + (y x : ℂ) * I)).arg = θ₀ ∧
        ‖Gamma ((x : ℂ) + (y x : ℂ) * I)‖ < 1 := by
  classical
  have hex : ∀ x : ℝ, Real.gammaMinPos < x →
      ∃ y : ℝ, 0 < y ∧ (Gamma ((x : ℂ) + (y : ℂ) * I)).arg = θ₀ ∧
        ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ < 1 := by
    intro x hx
    obtain ⟨Y, hY⟩ := ((tendsto_norm_Gamma_im_atTop x).eventually
      (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
    set Y' : ℝ := max Y 1
    have hY'_pos : 0 < Y' := lt_of_lt_of_le zero_lt_one (le_max_right Y 1)
    set Θ : ℝ := (TauCeti.logGamma ((x : ℂ) + (Y' : ℂ) * I)).im
    have h2pi : 0 < 2 * Real.pi := by positivity
    set k : ℤ := ⌈(max Θ 0 - θ₀) / (2 * Real.pi)⌉ + 1
    have hk_gt : max Θ 0 < θ₀ + 2 * Real.pi * (k : ℝ) := by
      have hceil := Int.le_ceil ((max Θ 0 - θ₀) / (2 * Real.pi))
      have hmul := (div_le_iff₀ h2pi).mp hceil
      have hk_cast : (k : ℝ) = (⌈(max Θ 0 - θ₀) / (2 * Real.pi)⌉ : ℝ) + 1 := by
        simp [k]
      rw [hk_cast]
      linarith [Real.pi_pos]
    have hθ_pos : 0 < θ₀ + 2 * Real.pi * (k : ℝ) := lt_of_le_of_lt (le_max_right Θ 0) hk_gt
    have hθ_gt : Θ < θ₀ + 2 * Real.pi * (k : ℝ) := lt_of_le_of_lt (le_max_left Θ 0) hk_gt
    set y : ℝ := gammaArgCurve (θ₀ + 2 * Real.pi * (k : ℝ)) x
    have hy_pos : 0 < y := gammaArgCurve_pos hθ_pos hx
    have hy_mem : (x : ℂ) + (y : ℂ) * I ∈ gammaQuadrant := gammaArgCurve_mem_gammaQuadrant hθ_pos hx
    have harg_y : (Gamma ((x : ℂ) + (y : ℂ) * I)).arg = θ₀ :=
      (arg_Gamma_eq_iff_gammaArgCurve hθ₀ hy_mem).mpr ⟨k, hθ_pos, by simp [y]⟩
    have him_lt : (TauCeti.logGamma ((x : ℂ) + (Y' : ℂ) * I)).im <
        (TauCeti.logGamma ((x : ℂ) + (y : ℂ) * I)).im := by
      rw [im_logGamma_gammaArgCurve hθ_pos hx]
      exact hθ_gt
    have hY'_lt : Y' < y :=
      ((strictMonoOn_im_logGamma_im hx.le).lt_iff_lt hY'_pos.le hy_pos.le).mp him_lt
    exact ⟨y, hy_pos, harg_y, hY y ((le_max_left Y 1).trans hY'_lt.le)⟩
  refine ⟨fun x ↦ if hx : Real.gammaMinPos < x then Classical.choose (hex x hx) else 0,
    fun x hx ↦ ?_⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact Classical.choose_spec (hex x hx)

end FixedArgumentCurves

end Papers.arxiv_2310_01658
