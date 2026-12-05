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

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2310_01658.ArgCurves
public import Papers.arxiv_2310_01658.StarBounds

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Conformal Boxes `Ω(β, R)` for Euler's Gamma Function

Formalization of the curvilinear conformal boxes bounded by constant-modulus and fixed-argument
curves of `Γ` in `Q_{α,0}` (Section 3.2, lines 669–710) of Sebastian Eterović and Adele Padgett,
*Some equations involving the gamma function*, `arXiv:2310.01658`
(`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».gammaRho`: upper-argument corner `ρ(β, R) ∈ Q_{α,0}` with
  `‖Γ(ρ(β, R))‖ = R` and `(logGamma (ρ(β, R))).im = (logGamma β).im`.
- `Papers.«arxiv-2310.01658».gammaBox`, `Papers.«arxiv-2310.01658».gammaBoxBoundary`: open
  curvilinear conformal box `Ω(β, R)` and its topological boundary `∂Ω(β, R)`.
- `Papers.«arxiv-2310.01658».isOpen_gammaBox`, `Papers.«arxiv-2310.01658».closure_gammaBox`,
  `Papers.«arxiv-2310.01658».frontier_gammaBox_eq_gammaBoxBoundary`,
  `Papers.«arxiv-2310.01658».isCompact_closure_gammaBox`,
  `Papers.«arxiv-2310.01658».existsUnique_Gamma_eq_in_gammaBox`: topological properties and unique
  preimage of every target `w` with `‖Γ(β)‖ < ‖w‖ < R` not lying on the cut ray of `Γ(β)`.

## Source correspondence

- Section 3.2 conformal-box construction (`transAMS.tex`, lines 669–710): `gammaRho`, `gammaBox`,
  `gammaBoxBoundary`, `existsUnique_Gamma_eq_in_gammaBox`.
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

/-! ### Image quadrant and conformal boxes `Ω(β, R)` -/

section ConformalBoxes

private lemma exists_gammaPhase_le_of_left_limit {r x₀ y₀ θ₀ : ℝ} (hr : 0 < r)
    (hx₀ : x₀ = gammaModMinRe r) (hy₀ : 0 ≤ y₀) (hG : ‖Gamma ((x₀ : ℂ) + (y₀ : ℂ) * I)‖ = r)
    (him : (TauCeti.logGamma ((x₀ : ℂ) + (y₀ : ℂ) * I)).im < θ₀) :
    ∃ x₁ > gammaModMinRe r, gammaPhase r x₁ ≤ θ₀ := by
  have hx₀_ge : Real.gammaMinPos ≤ x₀ := hx₀ ▸ gammaMinPos_le_gammaModMinRe r
  have hx₀_pos := Real.gammaMinPos_pos.trans_le hx₀_ge
  set z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I
  have hz₀_slit : z₀ ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa [z₀] using hx₀_pos))
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (Complex.continuous_im.continuousAt.comp
    (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds hz₀_slit)).continuousAt) (θ₀ - (TauCeti.logGamma z₀).im)
    (by linarith)
  set y₁ : ℝ := y₀ + ε / 2
  have hy₁_nn : 0 ≤ y₁ := by dsimp only [y₁]; linarith
  have hlt_r : ‖Gamma ((x₀ : ℂ) + (y₁ : ℂ) * I)‖ < r := by
    rw [← hG]; exact strictAntiOn_norm_Gamma_im hx₀_pos hy₀ hy₁_nn (by dsimp only [y₁]; linarith)
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp
    (hasDerivAt_norm_Gamma_re (y := y₁) hx₀_pos).continuousAt
    (r - ‖Gamma ((x₀ : ℂ) + (y₁ : ℂ) * I)‖) (by linarith)
  set x₁ : ℝ := x₀ + min (ε / 2) (δ / 2)
  have hx₁_gt : x₀ < x₁ := by dsimp only [x₁]; linarith [lt_min (half_pos hε) (half_pos hδ)]
  have hx₁_min : gammaModMinRe r < x₁ := hx₀ ▸ hx₁_gt
  have hGx₁ : ‖Gamma ((x₁ : ℂ) + (y₁ : ℂ) * I)‖ < r := by
    have hd : dist x₁ x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp only [x₁]
      linarith [min_le_right (ε / 2) (δ / 2)]
    have h := hδball hd; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have hy₁_hi : gammaModCurve r x₁ < y₁ := by
    rw [← norm_Gamma_gammaModCurve hr hx₁_min] at hGx₁
    exact ((strictAntiOn_norm_Gamma_im (hx₀_pos.trans hx₁_gt)).lt_iff_gt
      hy₁_nn (gammaModCurve_pos hr hx₁_min).le).mp hGx₁
  have hy₁_lo : y₀ ≤ gammaModCurve r x₁ := by
    rcases eq_or_lt_of_le hy₀ with rfl | hy₀pos
    · exact (gammaModCurve_pos hr hx₁_min).le
    · have hgt : ‖Gamma ((x₁ : ℂ) + (gammaModCurve r x₁ : ℂ) * I)‖ <
          ‖Gamma ((x₁ : ℂ) + (y₀ : ℂ) * I)‖ := by
        rw [norm_Gamma_gammaModCurve hr hx₁_min, ← hG]
        exact strictMonoOn_norm_Gamma_re hy₀pos.ne' hx₀_ge (hx₀_ge.trans hx₁_gt.le) hx₁_gt
      exact (((strictAntiOn_norm_Gamma_im (hx₀_pos.trans hx₁_gt)).lt_iff_gt
        (gammaModCurve_pos hr hx₁_min).le hy₀pos.le).mp hgt).le
  have hz_dist : dist ((x₁ : ℂ) + (gammaModCurve r x₁ : ℂ) * I) z₀ < ε := by
    rw [dist_eq_norm, show (x₁ : ℂ) + (gammaModCurve r x₁ : ℂ) * I - z₀ =
        ((x₁ - x₀ : ℝ) : ℂ) + ((gammaModCurve r x₁ - y₀ : ℝ) : ℂ) * I by
          simp only [z₀, ofReal_sub]; ring]
    have htri := norm_add_le ((x₁ - x₀ : ℝ) : ℂ) (((gammaModCurve r x₁ - y₀ : ℝ) : ℂ) * I)
    simp only [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one,
      abs_of_pos (show 0 < x₁ - x₀ by linarith),
      abs_of_nonneg (show 0 ≤ gammaModCurve r x₁ - y₀ by linarith)] at htri
    have hle_half : x₁ - x₀ ≤ ε / 2 := by dsimp only [x₁]; linarith [min_le_left (ε / 2) (δ / 2)]
    have hy_diff : gammaModCurve r x₁ - y₀ < ε / 2 := by dsimp only [y₁] at hy₁_hi; linarith
    linarith
  have hph_lt := hball hz_dist
  simp only [Real.dist_eq, Function.comp_apply] at hph_lt
  exact ⟨x₁, hx₁_min, by rw [gammaPhase_apply]; linarith [(abs_lt.mp hph_lt).2]⟩

/-- **Image quadrant theorem**: for every `β ∈ Complex.gammaQuadrant`, every `u + θ * I` with
`(TauCeti.logGamma β).re ≤ u` and `(TauCeti.logGamma β).im ≤ θ` lies in
`TauCeti.logGamma '' Complex.gammaQuadrant`. -/
theorem mem_logGamma_image_gammaQuadrant_of_ge {β : ℂ} (hβ : β ∈ gammaQuadrant) {u θ : ℝ}
    (hu : (TauCeti.logGamma β).re ≤ u) (hθ : (TauCeti.logGamma β).im ≤ θ) :
    (u : ℂ) + (θ : ℂ) * I ∈ TauCeti.logGamma '' gammaQuadrant := by
  set r : ℝ := Real.exp u; have hr : 0 < r := Real.exp_pos u
  have hβnorm : ‖Gamma β‖ ≤ r := by
    rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hβ)] at hu
    simpa [Real.exp_log (norm_Gamma_pos_of_mem hβ)] using Real.exp_le_exp.mpr hu
  have hex_lo : ∃ x₁ > gammaModMinRe r, gammaPhase r x₁ ≤ (TauCeti.logGamma β).im := by
    rcases eq_or_lt_of_le hβnorm with hreq | hrgt
    · have hcur := mem_gammaModCurve_of_mem hβ; rw [hreq] at hcur
      exact ⟨β.re, hcur.1, by rw [gammaPhase_apply, ← hcur.2, re_add_im]⟩
    · by_cases hcase : Real.Gamma Real.gammaMinPos < r
      · obtain ⟨hxmin_gt, hGxmin⟩ := gammaModMinRe_spec hcase
        have hx₀_pos := Real.gammaMinPos_pos.trans hxmin_gt
        refine exists_gammaPhase_le_of_left_limit hr rfl le_rfl (by
          rw [ofReal_zero, zero_mul, add_zero, Gamma_ofReal, norm_real,
            Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx₀_pos).le, hGxmin]) ?_
        simp only [ofReal_zero, zero_mul, add_zero, TauCeti.logGamma_ofReal hx₀_pos, ofReal_im]
        simpa [re_add_im] using im_logGamma_pos_of_gammaMinPos_le (re_gt_of_mem hβ).le
          (im_pos_of_mem hβ)
      · have hxmin_eq := gammaModMinRe_eq_gammaMinPos (not_lt.mp hcase)
        have hα_pos := Real.gammaMinPos_pos
        have hα_lt : ‖Gamma ((Real.gammaMinPos : ℂ) + (β.im : ℂ) * I)‖ < r := by
          have h1 := strictMonoOn_norm_Gamma_re (im_pos_of_mem hβ).ne' le_rfl (re_gt_of_mem hβ).le
            (re_gt_of_mem hβ)
          dsimp only at h1; rw [re_add_im] at h1; exact h1.trans hrgt
        have hcont_y : ContinuousOn (fun y : ℝ ↦ ‖Gamma ((Real.gammaMinPos : ℂ) + (y : ℂ) * I)‖)
            (Icc 0 β.im) := fun y _ ↦
          (hasDerivAt_norm_Gamma_im hα_pos).continuousAt.continuousWithinAt
        have h0val : ‖Gamma ((Real.gammaMinPos : ℂ) + (0 : ℝ) * I)‖ =
            Real.Gamma Real.gammaMinPos := by
          simp [Gamma_ofReal, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hα_pos).le]
        obtain ⟨y₀, hy₀Icc, hy₀eq⟩ := intermediate_value_Icc' (im_pos_of_mem hβ).le hcont_y
          ⟨hα_lt.le, by rw [h0val]; exact not_lt.mp hcase⟩
        have hy₀_lt : y₀ < β.im := lt_of_le_of_ne hy₀Icc.2 fun h ↦ by
          dsimp only at hy₀eq; linarith [h ▸ hy₀eq]
        have him_lt : (TauCeti.logGamma ((Real.gammaMinPos : ℂ) + (y₀ : ℂ) * I)).im <
            (TauCeti.logGamma β).im := by
          simpa [re_add_im] using (strictMonoOn_im_logGamma_im le_rfl hy₀Icc.1
            (im_pos_of_mem hβ).le hy₀_lt).trans (strictMonoOn_im_logGamma_re (im_pos_of_mem hβ)
            hα_pos (hα_pos.trans (re_gt_of_mem hβ)) (re_gt_of_mem hβ))
        exact exists_gammaPhase_le_of_left_limit hr hxmin_eq.symm hy₀Icc.1 hy₀eq him_lt
  obtain ⟨x₁, hx₁_min, hx₁_le⟩ := hex_lo
  obtain ⟨B, hB⟩ := ((tendsto_gammaPhase_atTop hr).eventually_ge_atTop θ).exists_forall_of_atTop
  have hcont : ContinuousOn (gammaPhase r) (Icc x₁ (max x₁ B)) := fun t ht ↦
    (hasStrictDerivAt_gammaPhase hr (hx₁_min.trans_le ht.1)).hasDerivAt.continuousAt
      |>.continuousWithinAt
  obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc (le_max_left x₁ B) hcont
    ⟨hx₁_le.trans hθ, hB (max x₁ B) (le_max_right x₁ B)⟩
  have hxmin := hx₁_min.trans_le hxIcc.1
  refine ⟨(x : ℂ) + (gammaModCurve r x : ℂ) * I, gammaModCurve_mem_gammaQuadrant hr hxmin, ?_⟩
  apply Complex.ext
  · simp [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane
      (gammaModCurve_mem_gammaQuadrant hr hxmin)), norm_Gamma_gammaModCurve hr hxmin, r]
  · simpa [gammaPhase_apply] using hxeq

/-- The right endpoint `ρ(β, R)` of the bottom fixed-argument edge of `Ω(β, R)`. -/
def gammaRho (β : ℂ) (R : ℝ) : ℂ :=
  logGammaInv ((Real.log R : ℂ) + ((TauCeti.logGamma β).im : ℂ) * I)

/-- Definitional unfolding of `gammaRho`. -/
theorem gammaRho_def (β : ℂ) (R : ℝ) :
    gammaRho β R = logGammaInv ((Real.log R : ℂ) + ((TauCeti.logGamma β).im : ℂ) * I) := (rfl)

/-- For `β ∈ Complex.gammaQuadrant` and `R ≥ ‖Complex.Gamma β‖`, `gammaRho β R` lies in
`gammaQuadrant` and satisfies `logGamma (gammaRho β R) = log R + Im(logGamma β) * I`. -/
theorem logGamma_gammaRho {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ} (hR : ‖Gamma β‖ ≤ R) :
    gammaRho β R ∈ gammaQuadrant ∧
      TauCeti.logGamma (gammaRho β R) = (Real.log R : ℂ) + ((TauCeti.logGamma β).im : ℂ) * I := by
  have hmem := mem_logGamma_image_gammaQuadrant_of_ge hβ
    ((re_logGamma_le_log_iff hβ ((norm_Gamma_pos_of_mem hβ).trans_le hR)).mpr hR) le_rfl
  exact ⟨logGammaInv_mem_gammaQuadrant hmem, logGamma_logGammaInv hmem⟩

/-- Commutation `ρ(β*, R) = ρ(β, R)*`. -/
theorem gammaRho_gammaStar {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ} (hR : ‖Gamma β‖ ≤ R) :
    gammaRho (gammaStar β) R = gammaStar (gammaRho β R) := by
  obtain ⟨hρQ, hLρ⟩ := logGamma_gammaRho hβ hR
  have hRs : ‖Gamma (gammaStar β)‖ ≤ R := by rwa [Gamma_gammaStar hβ]
  obtain ⟨hρsQ, hLρs⟩ := logGamma_gammaRho (gammaStar_mem_gammaQuadrant hβ) hRs
  refine injOn_logGamma_gammaQuadrant hρsQ (gammaStar_mem_gammaQuadrant hρQ) ?_
  rw [hLρs, logGamma_gammaStar hρQ, hLρ, logGamma_gammaStar hβ]
  simp only [add_im, mul_im, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
    I_im, mul_one, zero_mul, add_zero, I_re, ofReal_add, ofReal_mul, ofReal_ofNat]; ring

/-- The open conformal box `Ω(β, R)` in `Complex.gammaQuadrant`. -/
def gammaBox (β : ℂ) (R : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ gammaQuadrant ∧ ‖Gamma β‖ < ‖Gamma z‖ ∧ ‖Gamma z‖ < R ∧
    (TauCeti.logGamma β).im < (TauCeti.logGamma z).im ∧
    (TauCeti.logGamma z).im < (TauCeti.logGamma β).im + 2 * Real.pi}

/-- Definitional unfolding of `gammaBox`. -/
theorem gammaBox_def (β : ℂ) (R : ℝ) :
    gammaBox β R = {z : ℂ | z ∈ gammaQuadrant ∧ ‖Gamma β‖ < ‖Gamma z‖ ∧ ‖Gamma z‖ < R ∧
      (TauCeti.logGamma β).im < (TauCeti.logGamma z).im ∧
      (TauCeti.logGamma z).im < (TauCeti.logGamma β).im + 2 * Real.pi} := (rfl)

/-- Membership criterion for `gammaBox`. -/
@[simp, grind =]
theorem mem_gammaBox_iff {β : ℂ} {R : ℝ} {z : ℂ} :
    z ∈ gammaBox β R ↔ z ∈ gammaQuadrant ∧ ‖Gamma β‖ < ‖Gamma z‖ ∧ ‖Gamma z‖ < R ∧
      (TauCeti.logGamma β).im < (TauCeti.logGamma z).im ∧
      (TauCeti.logGamma z).im < (TauCeti.logGamma β).im + 2 * Real.pi := Iff.rfl

/-- The boundary `K(β, R)` of `gammaBox β R`. -/
def gammaBoxBoundary (β : ℂ) (R : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ gammaQuadrant ∧ ‖Gamma β‖ ≤ ‖Gamma z‖ ∧ ‖Gamma z‖ ≤ R ∧
    (TauCeti.logGamma β).im ≤ (TauCeti.logGamma z).im ∧
    (TauCeti.logGamma z).im ≤ (TauCeti.logGamma β).im + 2 * Real.pi ∧
    (‖Gamma z‖ = ‖Gamma β‖ ∨ ‖Gamma z‖ = R ∨
      (TauCeti.logGamma z).im = (TauCeti.logGamma β).im ∨
      (TauCeti.logGamma z).im = (TauCeti.logGamma β).im + 2 * Real.pi)}

/-- Definitional unfolding of `gammaBoxBoundary`. -/
theorem gammaBoxBoundary_def (β : ℂ) (R : ℝ) :
    gammaBoxBoundary β R = {z : ℂ | z ∈ gammaQuadrant ∧ ‖Gamma β‖ ≤ ‖Gamma z‖ ∧ ‖Gamma z‖ ≤ R ∧
      (TauCeti.logGamma β).im ≤ (TauCeti.logGamma z).im ∧
      (TauCeti.logGamma z).im ≤ (TauCeti.logGamma β).im + 2 * Real.pi ∧
      (‖Gamma z‖ = ‖Gamma β‖ ∨ ‖Gamma z‖ = R ∨
        (TauCeti.logGamma z).im = (TauCeti.logGamma β).im ∨
        (TauCeti.logGamma z).im = (TauCeti.logGamma β).im + 2 * Real.pi)} := (rfl)

/-- Membership criterion for `gammaBoxBoundary`. -/
@[simp, grind =]
theorem mem_gammaBoxBoundary_iff {β : ℂ} {R : ℝ} {z : ℂ} :
    z ∈ gammaBoxBoundary β R ↔ z ∈ gammaQuadrant ∧ ‖Gamma β‖ ≤ ‖Gamma z‖ ∧ ‖Gamma z‖ ≤ R ∧
      (TauCeti.logGamma β).im ≤ (TauCeti.logGamma z).im ∧
      (TauCeti.logGamma z).im ≤ (TauCeti.logGamma β).im + 2 * Real.pi ∧
      (‖Gamma z‖ = ‖Gamma β‖ ∨ ‖Gamma z‖ = R ∨
        (TauCeti.logGamma z).im = (TauCeti.logGamma β).im ∨
        (TauCeti.logGamma z).im = (TauCeti.logGamma β).im + 2 * Real.pi) := Iff.rfl

private def openLogRect (β : ℂ) (R : ℝ) : Set ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.symm ''
    (Ioo (TauCeti.logGamma β).re (Real.log R) ×ˢ
      Ioo (TauCeti.logGamma β).im ((TauCeti.logGamma β).im + 2 * Real.pi))

private def closedLogRect (β : ℂ) (R : ℝ) : Set ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.symm ''
    (Icc (TauCeti.logGamma β).re (Real.log R) ×ˢ
      Icc (TauCeti.logGamma β).im ((TauCeti.logGamma β).im + 2 * Real.pi))

private lemma mem_openLogRect_iff {β : ℂ} {R : ℝ} {w : ℂ} :
    w ∈ openLogRect β R ↔ (TauCeti.logGamma β).re < w.re ∧ w.re < Real.log R ∧
      (TauCeti.logGamma β).im < w.im ∧ w.im < (TauCeti.logGamma β).im + 2 * Real.pi := by
  simp only [openLogRect, mem_image, mem_prod, mem_Ioo, Prod.exists]
  exact ⟨by rintro ⟨a, b, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; simp [h1, h2, h3, h4],
    fun h ↦ ⟨w.re, w.im, ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, Complex.ext (by simp) (by simp)⟩⟩

private lemma mem_closedLogRect_iff {β : ℂ} {R : ℝ} {w : ℂ} :
    w ∈ closedLogRect β R ↔ (TauCeti.logGamma β).re ≤ w.re ∧ w.re ≤ Real.log R ∧
      (TauCeti.logGamma β).im ≤ w.im ∧ w.im ≤ (TauCeti.logGamma β).im + 2 * Real.pi := by
  simp only [closedLogRect, mem_image, mem_prod, mem_Icc, Prod.exists]
  exact ⟨by rintro ⟨a, b, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; simp [h1, h2, h3, h4],
    fun h ↦ ⟨w.re, w.im, ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, Complex.ext (by simp) (by simp)⟩⟩

private lemma closedLogRect_subset_image {β : ℂ} (hβ : β ∈ gammaQuadrant) (R : ℝ) :
    closedLogRect β R ⊆ TauCeti.logGamma '' gammaQuadrant := fun w hw ↦ by
  rw [mem_closedLogRect_iff] at hw
  simpa [re_add_im] using mem_logGamma_image_gammaQuadrant_of_ge hβ hw.1 hw.2.2.1

private lemma gammaBox_eq_image {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ} (hR : ‖Gamma β‖ < R) :
    gammaBox β R = logGammaInv '' openLogRect β R := by
  have hRpos := (norm_Gamma_pos_of_mem hβ).trans hR
  ext z; constructor
  · intro hz
    exact ⟨TauCeti.logGamma z, mem_openLogRect_iff.mpr
      ⟨(re_logGamma_lt_re_logGamma_iff hβ hz.1).mpr hz.2.1,
       (re_logGamma_lt_log_iff hz.1 hRpos).mpr hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩,
      logGammaInv_logGamma hz.1⟩
  · rintro ⟨w, hw, rfl⟩; rw [mem_openLogRect_iff] at hw
    have hwmem := closedLogRect_subset_image hβ R (mem_closedLogRect_iff.mpr
      ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩)
    have hzQ := logGammaInv_mem_gammaQuadrant hwmem; have hL := logGamma_logGammaInv hwmem
    exact ⟨hzQ, (re_logGamma_lt_re_logGamma_iff hβ hzQ).mp (hL.symm ▸ hw.1),
      (re_logGamma_lt_log_iff hzQ hRpos).mp (hL.symm ▸ hw.2.1),
      hL.symm ▸ hw.2.2.1, hL.symm ▸ hw.2.2.2⟩

/-- `gammaBox β R` is open in `ℂ`. -/
theorem isOpen_gammaBox {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ} (hR : ‖Gamma β‖ < R) :
    IsOpen (gammaBox β R) := by
  have hopen_rect : IsOpen (openLogRect β R) :=
    Complex.equivRealProdCLM.toHomeomorph.symm.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have heq : gammaBox β R = gammaQuadrant ∩ TauCeti.logGamma ⁻¹' openLogRect β R := by
    rw [gammaBox_eq_image hβ hR]; ext z; constructor
    · rintro ⟨w, hw, rfl⟩; have hw' := mem_openLogRect_iff.mp hw
      have hwmem := closedLogRect_subset_image hβ R (mem_closedLogRect_iff.mpr
        ⟨hw'.1.le, hw'.2.1.le, hw'.2.2.1.le, hw'.2.2.2.le⟩)
      exact ⟨logGammaInv_mem_gammaQuadrant hwmem, by simpa [logGamma_logGammaInv hwmem] using hw⟩
    · rintro ⟨hzQ, hpre⟩; exact ⟨TauCeti.logGamma z, hpre, logGammaInv_logGamma hzQ⟩
  rw [heq]
  exact (TauCeti.differentiableOn_logGamma.continuousOn.mono
    gammaQuadrant_subset_slitPlane).isOpen_inter_preimage isOpen_gammaQuadrant hopen_rect

private lemma closure_gammaBox_eq_image {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ}
    (hR : ‖Gamma β‖ < R) : closure (gammaBox β R) = logGammaInv '' closedLogRect β R := by
  have hlt := (re_logGamma_lt_log_iff hβ ((norm_Gamma_pos_of_mem hβ).trans hR)).mpr hR
  have hcl_rect : closure (openLogRect β R) = closedLogRect β R := by
    rw [openLogRect, closedLogRect,
      ← Complex.equivRealProdCLM.toHomeomorph.symm.image_closure, closure_prod_eq,
      closure_Ioo hlt.ne, closure_Ioo (by linarith [Real.pi_pos] :
        (TauCeti.logGamma β).im ≠ (TauCeti.logGamma β).im + 2 * Real.pi)]
  rw [gammaBox_eq_image hβ hR]
  refine Subset.antisymm (closure_minimal (image_mono fun w hw ↦ ?_) ?_) ?_
  · have hw' := mem_openLogRect_iff.mp hw
    exact mem_closedLogRect_iff.mpr ⟨hw'.1.le, hw'.2.1.le, hw'.2.2.1.le, hw'.2.2.2.le⟩
  · exact ((isCompact_Icc.prod isCompact_Icc).image
      Complex.equivRealProdCLM.toHomeomorph.symm.continuous
      |>.image_of_continuousOn fun w hw ↦ (hasStrictDerivAt_logGammaInv
        (closedLogRect_subset_image hβ R hw)).hasDerivAt.continuousAt.continuousWithinAt).isClosed
  · rintro z ⟨w, hw, rfl⟩
    exact (hasStrictDerivAt_logGammaInv
      (closedLogRect_subset_image hβ R hw)).hasDerivAt.continuousAt.continuousWithinAt
      |>.mem_closure_image (hcl_rect ▸ hw)

/-- Exact closure of `gammaBox β R` in `ℂ`. -/
theorem closure_gammaBox {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ} (hR : ‖Gamma β‖ < R) :
    closure (gammaBox β R) =
      {z : ℂ | z ∈ gammaQuadrant ∧ ‖Gamma β‖ ≤ ‖Gamma z‖ ∧ ‖Gamma z‖ ≤ R ∧
        (TauCeti.logGamma β).im ≤ (TauCeti.logGamma z).im ∧
        (TauCeti.logGamma z).im ≤ (TauCeti.logGamma β).im + 2 * Real.pi} := by
  have hRpos := (norm_Gamma_pos_of_mem hβ).trans hR
  rw [closure_gammaBox_eq_image hβ hR]; ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    have hwmem := closedLogRect_subset_image hβ R hw; rw [mem_closedLogRect_iff] at hw
    have hzQ := logGammaInv_mem_gammaQuadrant hwmem; have hL := logGamma_logGammaInv hwmem
    exact ⟨hzQ, (re_logGamma_le_re_logGamma_iff hβ hzQ).mp (hL.symm ▸ hw.1),
      (re_logGamma_le_log_iff hzQ hRpos).mp (hL.symm ▸ hw.2.1),
      hL.symm ▸ hw.2.2.1, hL.symm ▸ hw.2.2.2⟩
  · intro hz
    exact ⟨TauCeti.logGamma z, mem_closedLogRect_iff.mpr
      ⟨(re_logGamma_le_re_logGamma_iff hβ hz.1).mpr hz.2.1,
       (re_logGamma_le_log_iff hz.1 hRpos).mpr hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩,
      logGammaInv_logGamma hz.1⟩

/-- The topological frontier of `gammaBox β R` equals `gammaBoxBoundary β R`. -/
theorem frontier_gammaBox_eq_gammaBoxBoundary {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ}
    (hR : ‖Gamma β‖ < R) : frontier (gammaBox β R) = gammaBoxBoundary β R := by
  rw [frontier, (isOpen_gammaBox hβ hR).interior_eq, closure_gammaBox hβ hR]
  ext z; simp only [Set.mem_sdiff, mem_gammaBoxBoundary_iff]
  constructor
  · rintro ⟨⟨hzQ, h1, h2, h3, h4⟩, hnot⟩; refine ⟨hzQ, h1, h2, h3, h4, ?_⟩
    by_contra hnone; push Not at hnone
    exact hnot ⟨hzQ, lt_of_le_of_ne h1 (Ne.symm hnone.1), lt_of_le_of_ne h2 hnone.2.1,
      lt_of_le_of_ne h3 (Ne.symm hnone.2.2.1), lt_of_le_of_ne h4 hnone.2.2.2⟩
  · rintro ⟨hzQ, h1, h2, h3, h4, hbd⟩; refine ⟨⟨hzQ, h1, h2, h3, h4⟩, fun hopen ↦ ?_⟩
    rcases hbd with h | h | h | h <;>
      linarith [hopen.2.1, hopen.2.2.1, hopen.2.2.2.1, hopen.2.2.2.2]

/-- `closure (gammaBox β R)` is compact. -/
theorem isCompact_closure_gammaBox {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ} (hR : ‖Gamma β‖ < R) :
    IsCompact (closure (gammaBox β R)) := by
  rw [closure_gammaBox_eq_image hβ hR]
  exact ((isCompact_Icc.prod isCompact_Icc).image
    Complex.equivRealProdCLM.toHomeomorph.symm.continuous)
    |>.image_of_continuousOn fun w hw ↦
      (hasStrictDerivAt_logGammaInv (closedLogRect_subset_image hβ R hw)).hasDerivAt.continuousAt
        |>.continuousWithinAt

/-- `gammaBox β R` is bounded in `ℂ`. -/
theorem isBounded_gammaBox {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ} (hR : ‖Gamma β‖ < R) :
    Bornology.IsBounded (gammaBox β R) :=
  (isCompact_closure_gammaBox hβ hR).isBounded.subset subset_closure

/-- Unique value attainment in `gammaBox β R`: for any `w₀` with `‖Gamma β‖ < ‖w₀‖ < R`
and `w₀.arg ≠ (Gamma β).arg`, there is a unique `z ∈ gammaBox β R` with `Gamma z = w₀`. -/
theorem existsUnique_Gamma_eq_in_gammaBox {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ}
    (hR : ‖Gamma β‖ < R) {w₀ : ℂ} (hlo : ‖Gamma β‖ < ‖w₀‖) (hhi : ‖w₀‖ < R)
    (harg : w₀.arg ≠ (Gamma β).arg) : ∃! z : ℂ, z ∈ gammaBox β R ∧ Gamma z = w₀ := by
  have hβpos := norm_Gamma_pos_of_mem hβ; set θ₀ : ℝ := (TauCeti.logGamma β).im
  set k : ℤ := ⌊(θ₀ - w₀.arg) / (2 * Real.pi)⌋ + 1; set θ : ℝ := w₀.arg + (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_exp : Complex.exp (((k : ℝ) * (2 * Real.pi) : ℝ) * I) = 1 := by
    rw [show (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hexp_θ : Complex.exp ((θ : ℂ) * I) = Complex.exp ((w₀.arg : ℂ) * I) := by
    simp only [θ, ofReal_add, add_mul, Complex.exp_add, hk_exp, mul_one]
  have hθ_lo : θ₀ < θ := by
    have hlt : (θ₀ - w₀.arg) / (2 * Real.pi) < (k : ℝ) := by simp [k]
    linarith [(div_lt_iff₀ h2pi).mp hlt]
  have hθ_hi : θ < θ₀ + 2 * Real.pi := by
    have hmul := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ₀ - w₀.arg) / (2 * Real.pi)))
    have hle' : θ ≤ θ₀ + 2 * Real.pi := by simp only [θ, k, Int.cast_add, Int.cast_one]; linarith
    refine lt_of_le_of_ne hle' fun heq ↦ harg ?_
    have h1 : Complex.exp ((w₀.arg : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I) := by
      rw [← hexp_θ, heq, ofReal_add, add_mul, Complex.exp_add, ofReal_mul, ofReal_ofNat,
        Complex.exp_two_pi_mul_I, mul_one]
    have h2 : Complex.exp ((θ₀ : ℂ) * I) = Complex.exp (((Gamma β).arg : ℂ) * I) := by
      have hdecomp : Gamma β = (‖Gamma β‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
        calc Gamma β = Complex.exp (TauCeti.logGamma β) :=
              (TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hβ)).symm
          _ = Complex.exp ((TauCeti.logGamma β).re + (θ₀ : ℂ) * I) := by rw [re_add_im]
          _ = Complex.exp (Real.log ‖Gamma β‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
              rw [Complex.exp_add, TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hβ)]
          _ = (‖Gamma β‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
              rw [← ofReal_exp, Real.exp_log hβpos]
      exact (mul_left_cancel₀ (ofReal_ne_zero.mpr hβpos.ne')
        ((Complex.norm_mul_exp_arg_mul_I (Gamma β)).trans hdecomp)).symm
    have h_eq := congrArg Complex.arg (h1.trans h2)
    rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨Complex.neg_pi_lt_arg w₀, by
        linarith [Complex.arg_le_pi w₀]⟩,
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨Complex.neg_pi_lt_arg (Gamma β), by
        linarith [Complex.arg_le_pi (Gamma β)]⟩] at h_eq
  set w : ℂ := (Real.log ‖w₀‖ : ℂ) + (θ : ℂ) * I
  have hw_open : w ∈ openLogRect β R := mem_openLogRect_iff.mpr
    ⟨by rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hβ)]; simpa [w] using
        Real.log_lt_log hβpos hlo,
     by simpa [w] using Real.log_lt_log (hβpos.trans hlo) hhi,
     by simpa [w] using hθ_lo, by simpa [w] using hθ_hi⟩
  have hw_mem := closedLogRect_subset_image hβ R (mem_closedLogRect_iff.mpr
    ⟨(mem_openLogRect_iff.mp hw_open).1.le, (mem_openLogRect_iff.mp hw_open).2.1.le,
     (mem_openLogRect_iff.mp hw_open).2.2.1.le, (mem_openLogRect_iff.mp hw_open).2.2.2.le⟩)
  have hexp_w : Complex.exp w = w₀ := by
    rw [show w = (Real.log ‖w₀‖ : ℂ) + (θ : ℂ) * I from rfl, Complex.exp_add, ← ofReal_exp,
      Real.exp_log (hβpos.trans hlo), hexp_θ]
    exact Complex.norm_mul_exp_arg_mul_I w₀
  have hG : Gamma (logGammaInv w) = w₀ := by
    rw [← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane
      (logGammaInv_mem_gammaQuadrant hw_mem)), logGamma_logGammaInv hw_mem, hexp_w]
  refine ⟨logGammaInv w, ⟨by rw [gammaBox_eq_image hβ hR]; exact ⟨w, hw_open, rfl⟩, hG⟩,
    fun z' ⟨hz'box, hGz'⟩ ↦ ?_⟩
  have hexp_eq : Complex.exp (TauCeti.logGamma z') = Complex.exp w := by
    rw [TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hz'box.1), hGz', hexp_w]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have him_eq : (TauCeti.logGamma z').im = θ + (m : ℝ) * (2 * Real.pi) := by
    simpa [w, mul_assoc, mul_comm, mul_left_comm] using congrArg Complex.im hm
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := by
      exact_mod_cast (by nlinarith [hz'box.2.2.2.1, hθ_hi, Real.pi_pos] : (-1 : ℝ) < (m : ℝ))
    have h2 : m < (1 : ℤ) := by
      exact_mod_cast (by nlinarith [hz'box.2.2.2.2, hθ_lo, Real.pi_pos] : (m : ℝ) < (1 : ℝ))
    omega
  subst hm0; simp only [Int.cast_zero, zero_mul, add_zero] at hm
  rw [← logGammaInv_logGamma hz'box.1, hm]


end ConformalBoxes

end Papers.arxiv_2310_01658
