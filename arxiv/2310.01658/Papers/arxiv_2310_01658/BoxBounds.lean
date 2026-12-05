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

public import Papers.arxiv_2310_01658.ConformalBoxes

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Opposite-Ray Boundary Separation and Diameter Estimates on Conformal Boxes

Formalization of opposite-ray `β` selection, Rouché boundary lower bounds, and repaired logarithmic
diameter estimates on `closure (gammaBox β R)` (Section 3.2, lines 711–789) of Sebastian Eterović
and Adele Padgett, *Some equations involving the gamma function*, `arXiv:2310.01658`
(`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».existsUnique_Gamma_eq_in_gammaBox_of_opposite_ray`,
  `Papers.«arxiv-2310.01658».exists_beta_on_modCurve_opposite`,
  `Papers.«arxiv-2310.01658».exists_beta_opposite_ray`: existence of `β` with `Γ(β)` opposite to
  target `w ≠ 0` and unique root of `Γ(z) = w` inside `gammaBox β R`.
- `Papers.«arxiv-2310.01658».min_le_norm_Gamma_sub_on_gammaBoxBoundary`: Rouché boundary lower
  bound `min (‖w‖ - r) (R - ‖w‖) ≤ ‖Γ(z) - w‖` for `z ∈ ∂Ω(β, R)`.
- `Papers.«arxiv-2310.01658».re_le_of_mem_closure_gammaBox`,
  `Papers.«arxiv-2310.01658».norm_sub_le_of_mem_closure_gammaBox`,
  `Papers.«arxiv-2310.01658».norm_sub_le_log_ratio_add_two_pi_div_digamma`: repaired distance
  estimates on `closure (gammaBox β R)` (Remark 3.6).

## Source correspondence

- Section 3.2 boundary comparison and Remark 3.6 (`transAMS.tex`, lines 711–789):
  `existsUnique_Gamma_eq_in_gammaBox_of_opposite_ray`, `min_le_norm_Gamma_sub_on_gammaBoxBoundary`,
  `norm_sub_le_of_mem_closure_gammaBox`.

## Formalization notes

- Repairs the Remark 3.6 conformal-box diameter estimate using `1 / ψ(Re β)` in place of the
  refuted `(log ⌊Re β⌋ - 1)⁻²` rate; see `README.md#formalization-notes`.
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

section BoxBounds

private lemma arg_ne_of_eq_neg_pos_mul {u w : ℂ} {t : ℝ} (ht : 0 < t) (hw : w ≠ 0)
    (hu : u = -((t : ℂ) * w)) : w.arg ≠ u.arg := by
  intro heq
  have hu_norm : ‖u‖ = t * ‖w‖ := by
    rw [hu, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h1 := Complex.norm_mul_exp_arg_mul_I u
  have h2 := Complex.norm_mul_exp_arg_mul_I w
  rw [hu_norm, ← heq] at h1
  have h3 : ((t * ‖w‖ : ℝ) : ℂ) * Complex.exp ((w.arg : ℂ) * I) =
      -((t : ℂ) * ((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I))) := by
    rw [h1, h2, hu]
  have h4 : (2 : ℂ) * (t : ℂ) * (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I) = 0 := by
    push_cast at h3; linear_combination h3
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hne : (2 : ℂ) * (t : ℂ) * (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ht.ne'))
      (by exact_mod_cast hw_pos.ne')) (Complex.exp_ne_zero _)
  exact hne h4

/-- Unique value attainment in `gammaBox β R` when `Complex.Gamma β` points directly
opposite to `w`: for `β ∈ gammaQuadrant`, `0 < r < ‖w‖ < R`, and
`Gamma β = -(((r / ‖w‖ : ℝ) : ℂ) * w)`, there is a unique `z ∈ gammaBox β R` with `Gamma z = w`. -/
theorem existsUnique_Gamma_eq_in_gammaBox_of_opposite_ray {β w : ℂ} {r R : ℝ}
    (hβ : β ∈ gammaQuadrant) (hr : 0 < r) (hrw : r < ‖w‖) (hR : ‖w‖ < R)
    (hGβ : Gamma β = -(((r / ‖w‖ : ℝ) : ℂ) * w)) :
    ∃! z : ℂ, z ∈ gammaBox β R ∧ Gamma z = w := by
  have hw_pos : 0 < ‖w‖ := hr.trans hrw
  have hw : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hnormβ : ‖Gamma β‖ = r := by
    rw [hGβ, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hw_pos.ne']
  exact existsUnique_Gamma_eq_in_gammaBox hβ (hnormβ.symm ▸ hrw.trans hR) (hnormβ.symm ▸ hrw) hR
    (arg_ne_of_eq_neg_pos_mul (div_pos hr hw_pos) hw hGβ)

/-- Given `ξ ∈ Complex.gammaQuadrant` and a target direction `w ≠ 0`, there exists
`β ∈ Complex.gammaQuadrant` on the constant-modulus segment `S(ξ, ξ*)` with
`ξ.re ≤ β.re`, `‖ξ‖ ≤ ‖β‖`, `‖β - ξ‖ ≤ 2 * π / Real.digamma ξ.re`, `‖Gamma β‖ = ‖Gamma ξ‖`,
and `Gamma β` pointing opposite to `w`. -/
theorem exists_beta_on_modCurve_opposite {ξ w : ℂ} (hξ : ξ ∈ gammaQuadrant) (hw : w ≠ 0) :
    ∃ β ∈ gammaQuadrant,
      ξ.re ≤ β.re ∧ ‖ξ‖ ≤ ‖β‖ ∧ ‖β - ξ‖ ≤ 2 * Real.pi / Real.digamma ξ.re ∧
      ‖Gamma β‖ = ‖Gamma ξ‖ ∧ Gamma β = -(((‖Gamma ξ‖ / ‖w‖ : ℝ) : ℂ) * w) := by
  set r : ℝ := ‖Gamma ξ‖
  have hr : 0 < r := norm_Gamma_pos_of_mem hξ
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hξre := re_gt_of_mem hξ
  have hξim := im_pos_of_mem hξ
  have hξcur := mem_gammaModCurve_of_mem hξ
  set θ₀ : ℝ := (TauCeti.logGamma ξ).im
  set α : ℝ := (-w).arg
  set k : ℤ := ⌈(θ₀ - α) / (2 * Real.pi)⌉
  set θ : ℝ := α + (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hθ_ge : θ₀ ≤ θ := by
    have h1 := (div_le_iff₀ h2pi).mp (Int.le_ceil ((θ₀ - α) / (2 * Real.pi)))
    dsimp only [θ]; linarith
  have hθ_lt : θ < θ₀ + 2 * Real.pi := by
    have h1 := (lt_div_iff₀ h2pi).mp (by
      have hceil := Int.ceil_lt_add_one ((θ₀ - α) / (2 * Real.pi))
      have hsub : ((k : ℝ) - 1) < (θ₀ - α) / (2 * Real.pi) := by linarith
      exact hsub)
    dsimp only [θ]; linarith
  have hlogξ_re : (TauCeti.logGamma ξ).re = Real.log r :=
    TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hξ)
  have hw'_mem : (Real.log r : ℂ) + (θ : ℂ) * I ∈ TauCeti.logGamma '' gammaQuadrant :=
    mem_logGamma_image_gammaQuadrant_of_ge hξ hlogξ_re.le hθ_ge
  set β : ℂ := logGammaInv ((Real.log r : ℂ) + (θ : ℂ) * I)
  have hβQ : β ∈ gammaQuadrant := logGammaInv_mem_gammaQuadrant hw'_mem
  have hLβ : TauCeti.logGamma β = (Real.log r : ℂ) + (θ : ℂ) * I := logGamma_logGammaInv hw'_mem
  have hexp_θ : Complex.exp ((θ : ℂ) * I) = (-w) / (‖w‖ : ℂ) := by
    have hsub : (θ : ℂ) * I = (α : ℂ) * I + (k : ℂ) * (2 * Real.pi * I) := by
      dsimp only [θ]; push_cast; ring
    rw [Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, hsub⟩]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg] at hpolar
    rw [eq_div_iff (by exact_mod_cast hw_pos.ne'), mul_comm]
    exact hpolar
  have hGβ : Gamma β = -(((r / ‖w‖ : ℝ) : ℂ) * w) := by
    rw [← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hβQ), hLβ,
      Complex.exp_add, ← ofReal_exp, Real.exp_log hr, hexp_θ]
    push_cast; ring
  have hnormβ : ‖Gamma β‖ = r := by
    rw [hGβ, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hw_pos.ne']
  have hβcur := mem_gammaModCurve_of_mem hβQ
  rw [hnormβ] at hβcur
  have hph_ξ : gammaPhase r ξ.re = θ₀ := by rw [gammaPhase_apply, ← hξcur.2, re_add_im]
  have hph_β : gammaPhase r β.re = θ := by rw [gammaPhase_apply, ← hβcur.2, re_add_im, hLβ]; simp
  have hre_le : ξ.re ≤ β.re :=
    ((strictMonoOn_gammaPhase hr).le_iff_le hξcur.1 hβcur.1).mp (by rw [hph_ξ, hph_β]; exact hθ_ge)
  have him_le : ξ.im ≤ β.im := by
    rw [hξcur.2, hβcur.2]
    exact (strictMonoOn_gammaModCurve hr).monotoneOn hξcur.1 hβcur.1 hre_le
  have hnorm_le : ‖ξ‖ ≤ ‖β‖ := by
    have hsq : ‖ξ‖ ^ 2 ≤ ‖β‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      nlinarith [Real.gammaMinPos_pos.trans hξre]
    nlinarith [norm_nonneg ξ, norm_nonneg β]
  have hdist : ‖β - ξ‖ ≤ 2 * Real.pi / Real.digamma ξ.re := by
    have h1 := norm_sub_le_phase_diff_div_digamma hr hξcur.1 hre_le
    rw [← hβcur.2, ← hξcur.2, re_add_im, re_add_im, hph_β, hph_ξ] at h1
    have hdig_pos : 0 < Real.digamma ξ.re :=
      (Real.digamma_pos_iff_gammaMinPos_lt (Real.gammaMinPos_pos.trans hξre)).mpr hξre
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hdig_pos.le)
  exact ⟨β, hβQ, hre_le, hnorm_le, hdist, hnormβ, hGβ⟩

/-- Given `r > 0`, `w ≠ 0`, and a real threshold `X₀`, there exists `β ∈ Complex.gammaQuadrant`
with `X₀ < β.re`, `‖Gamma β‖ = r`, and `Gamma β` pointing opposite to `w`. -/
theorem exists_beta_opposite_ray {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (X₀ : ℝ) :
    ∃ β ∈ gammaQuadrant,
      X₀ < β.re ∧ ‖Gamma β‖ = r ∧ Gamma β = -(((r / ‖w‖ : ℝ) : ℂ) * w) := by
  set x₀ : ℝ := max (gammaModMinRe r) X₀ + 1
  have hx₀_min : gammaModMinRe r < x₀ := by linarith [le_max_left (gammaModMinRe r) X₀]
  have hx₀_gt : X₀ < x₀ := by linarith [le_max_right (gammaModMinRe r) X₀]
  set ξ : ℂ := (x₀ : ℂ) + (gammaModCurve r x₀ : ℂ) * I
  have hξQ : ξ ∈ gammaQuadrant := gammaModCurve_mem_gammaQuadrant hr hx₀_min
  have hGξ : ‖Gamma ξ‖ = r := norm_Gamma_gammaModCurve hr hx₀_min
  obtain ⟨β, hβQ, hre_le, _, _, hnormβ, hGβ⟩ := exists_beta_on_modCurve_opposite hξQ hw
  rw [hGξ] at hnormβ hGβ
  have hξ_re : ξ.re = x₀ := by simp [ξ]
  exact ⟨β, hβQ, hx₀_gt.trans_le (hξ_re ▸ hre_le), hnormβ, hGβ⟩

/-- Lower bound for `‖Complex.Gamma z - w‖` on `gammaBoxBoundary β R` when
`Complex.Gamma β` points opposite to `w`. -/
theorem min_le_norm_Gamma_sub_on_gammaBoxBoundary {β w : ℂ} {r R : ℝ}
    (hβ : β ∈ gammaQuadrant) (hr : 0 < r) (hw : w ≠ 0)
    (hGβ : Gamma β = -(((r / ‖w‖ : ℝ) : ℂ) * w))
    {z : ℂ} (hz : z ∈ gammaBoxBoundary β R) :
    min (‖w‖ - r) (R - ‖w‖) ≤ ‖Gamma z - w‖ := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnormβ : ‖Gamma β‖ = r := by
    rw [hGβ, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hw_pos.ne']
  rw [mem_gammaBoxBoundary_iff] at hz
  obtain ⟨hzQ, _, _, _, _, hcase⟩ := hz
  have hray : Complex.exp (((TauCeti.logGamma z).im : ℂ) * I) = (-w) / (‖w‖ : ℂ) →
      min (‖w‖ - r) (R - ‖w‖) ≤ ‖Gamma z - w‖ := fun hexp_z ↦ by
    have hGz_eq : Gamma z = -(((‖Gamma z‖ / ‖w‖ : ℝ) : ℂ) * w) := by
      calc Gamma z = Complex.exp (TauCeti.logGamma z) :=
            (TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hzQ)).symm
        _ = Complex.exp ((TauCeti.logGamma z).re + ((TauCeti.logGamma z).im : ℂ) * I) := by
            rw [re_add_im]
        _ = (‖Gamma z‖ : ℂ) * Complex.exp (((TauCeti.logGamma z).im : ℂ) * I) := by
            rw [Complex.exp_add, TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hzQ),
              ← ofReal_exp, Real.exp_log (norm_Gamma_pos_of_mem hzQ)]
        _ = (‖Gamma z‖ : ℂ) * ((-w) / (‖w‖ : ℂ)) := by rw [hexp_z]
        _ = -(((‖Gamma z‖ / ‖w‖ : ℝ) : ℂ) * w) := by push_cast; ring
    have hdiff : Gamma z - w = -(((‖Gamma z‖ / ‖w‖ + 1 : ℝ) : ℂ)) * w := by
      conv_lhs => rw [hGz_eq]
      push_cast; ring
    rw [hdiff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hval : (‖Gamma z‖ / ‖w‖ + 1) * ‖w‖ = ‖Gamma z‖ + ‖w‖ := by field_simp [hw_pos.ne']
    rw [hval]
    linarith [min_le_left (‖w‖ - r) (R - ‖w‖), norm_nonneg (Gamma z)]
  have hexp_β : Complex.exp (((TauCeti.logGamma β).im : ℂ) * I) = (-w) / (‖w‖ : ℂ) := by
    have hdecomp : Gamma β = (r : ℂ) * Complex.exp (((TauCeti.logGamma β).im : ℂ) * I) := by
      calc Gamma β = Complex.exp (TauCeti.logGamma β) :=
            (TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hβ)).symm
        _ = Complex.exp ((TauCeti.logGamma β).re + ((TauCeti.logGamma β).im : ℂ) * I) := by
            rw [re_add_im]
        _ = Complex.exp (Real.log r : ℂ) * Complex.exp (((TauCeti.logGamma β).im : ℂ) * I) := by
            rw [Complex.exp_add, TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hβ), hnormβ]
        _ = (r : ℂ) * Complex.exp (((TauCeti.logGamma β).im : ℂ) * I) := by
            rw [← ofReal_exp, Real.exp_log hr]
    apply mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne')
    rw [← hdecomp, hGβ]
    push_cast
    field_simp [show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast hw_pos.ne']
  rcases hcase with hEqr | hEqR | hEqθ | hEqθ2
  · have hrev := norm_sub_norm_le w (Gamma z)
    rw [norm_sub_rev, hEqr, hnormβ] at hrev
    exact (min_le_left _ _).trans hrev
  · have hrev := norm_sub_norm_le (Gamma z) w
    rw [hEqR] at hrev
    exact (min_le_right _ _).trans hrev
  · exact hray (by rw [hEqθ, hexp_β])
  · exact hray (by
      rw [hEqθ2, show (((TauCeti.logGamma β).im + 2 * Real.pi : ℝ) : ℂ) * I =
          ((TauCeti.logGamma β).im : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_β])

private lemma re_le_logGammaInv_of_ge {β : ℂ} (hβ : β ∈ gammaQuadrant) {u θ : ℝ}
    (hu : (TauCeti.logGamma β).re ≤ u) (hθ : (TauCeti.logGamma β).im ≤ θ) :
    β.re ≤ (logGammaInv ((u : ℂ) + (θ : ℂ) * I)).re := by
  have hβre := re_gt_of_mem hβ; have hβim := im_pos_of_mem hβ
  have hβpos := Real.gammaMinPos_pos.trans hβre
  have hθ₀_pos : 0 < (TauCeti.logGamma β).im := by
    simpa [re_add_im] using im_logGamma_pos_of_gammaMinPos_le hβre.le hβim
  have hwmem := mem_logGamma_image_gammaQuadrant_of_ge hβ hu hθ
  set w := logGammaInv ((u : ℂ) + (θ : ℂ) * I)
  have hwQ : w ∈ gammaQuadrant := logGammaInv_mem_gammaQuadrant hwmem
  have hLw : TauCeti.logGamma w = (u : ℂ) + (θ : ℂ) * I := logGamma_logGammaInv hwmem
  have hG_ge : ‖Gamma β‖ ≤ ‖Gamma w‖ :=
    (re_logGamma_le_re_logGamma_iff hβ hwQ).mp (by simpa [hLw] using hu)
  by_contra hlt
  have hgt : w.re < β.re := not_le.mp hlt
  have him_gt : β.im < w.im := by
    by_contra him_le
    have h1 := strictMonoOn_im_logGamma_re hβim
      (Real.gammaMinPos_pos.trans (re_gt_of_mem hwQ)) hβpos hgt
    have h2 := (strictMonoOn_im_logGamma_im (re_gt_of_mem hwQ).le).monotoneOn
      (im_pos_of_mem hwQ).le hβim.le (not_lt.mp him_le)
    dsimp only at h1 h2; rw [re_add_im] at h1 h2
    have him_w : (TauCeti.logGamma w).im = θ := by simp [hLw]
    linarith
  have h1 := strictMonoOn_norm_Gamma_re (im_pos_of_mem hwQ).ne' (re_gt_of_mem hwQ).le hβre.le hgt
  have h2 := strictAntiOn_norm_Gamma_im hβpos hβim.le (im_pos_of_mem hwQ).le him_gt
  dsimp only at h1 h2; rw [re_add_im w] at h1; rw [re_add_im β] at h2; linarith

/-- Every point `z ∈ closure (gammaBox β R)` satisfies `β.re ≤ z.re`. -/
theorem re_le_of_mem_closure_gammaBox {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ}
    (hR : ‖Gamma β‖ < R) {z : ℂ} (hz : z ∈ closure (gammaBox β R)) : β.re ≤ z.re := by
  rw [closure_gammaBox hβ hR] at hz
  obtain ⟨hzQ, hGlo, _, hθlo, _⟩ := hz
  have hu_ge : (TauCeti.logGamma β).re ≤ (TauCeti.logGamma z).re :=
    (re_logGamma_le_re_logGamma_iff hβ hzQ).mpr hGlo
  have hbot_le := re_le_logGammaInv_of_ge hβ hu_ge le_rfl
  set zbot := logGammaInv (((TauCeti.logGamma z).re : ℂ) + ((TauCeti.logGamma β).im : ℂ) * I)
  have hbot_mem := mem_logGamma_image_gammaQuadrant_of_ge hβ hu_ge le_rfl
  have hzbotQ : zbot ∈ gammaQuadrant := logGammaInv_mem_gammaQuadrant hbot_mem
  have hLzbot : TauCeti.logGamma zbot =
      ((TauCeti.logGamma z).re : ℂ) + ((TauCeti.logGamma β).im : ℂ) * I :=
    logGamma_logGammaInv hbot_mem
  have hGzbot : ‖Gamma zbot‖ = ‖Gamma z‖ := by
    rw [← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hzbotQ), hLzbot, Complex.norm_exp]
    simp [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hzQ),
      Real.exp_log (norm_Gamma_pos_of_mem hzQ)]
  have hr := norm_Gamma_pos_of_mem hzQ
  have hzcur := mem_gammaModCurve_of_mem hzQ
  have hzbot_cur := mem_gammaModCurve_of_mem hzbotQ
  rw [hGzbot] at hzbot_cur
  have hph_zbot : gammaPhase ‖Gamma z‖ zbot.re = (TauCeti.logGamma β).im := by
    rw [gammaPhase_apply, ← hzbot_cur.2, re_add_im, hLzbot]; simp
  have hph_z : gammaPhase ‖Gamma z‖ z.re = (TauCeti.logGamma z).im := by
    rw [gammaPhase_apply, ← hzcur.2, re_add_im]
  exact hbot_le.trans (((strictMonoOn_gammaPhase hr).le_iff_le hzbot_cur.1 hzcur.1).mp
    (by rw [hph_zbot, hph_z]; exact hθlo))

/-- **Sharp diameter/distance bound for `closure (gammaBox β R)`**: for `β ∈ gammaQuadrant`,
`m > 0`, `‖Gamma β‖ < R ≤ ‖Gamma (β + m)‖`, and `z ∈ closure (gammaBox β R)`,
`‖z - β‖ ≤ m + (m * (π / 2 + 1 / (2 * β.re)) + 2 * π) / Real.digamma β.re`. -/
theorem norm_sub_le_of_mem_closure_gammaBox {β : ℂ} (hβ : β ∈ gammaQuadrant) {m R : ℝ}
    (hm : 0 < m) (hRlo : ‖Gamma β‖ < R) (hRhi : R ≤ ‖Gamma (β + (m : ℂ))‖) {z : ℂ}
    (hz : z ∈ closure (gammaBox β R)) :
    ‖z - β‖ ≤ m + (m * (Real.pi / 2 + 1 / (2 * β.re)) + 2 * Real.pi) / Real.digamma β.re := by
  have hre_ge := re_le_of_mem_closure_gammaBox hβ hRlo hz
  rw [closure_gammaBox hβ hRlo] at hz
  obtain ⟨hzQ, hG_lo, hG_hi, hθ_lo, hθ_hi⟩ := hz
  have hβre := re_gt_of_mem hβ; have hβim := im_pos_of_mem hβ
  have hβpos := Real.gammaMinPos_pos.trans hβre
  have hdigβ := (Real.digamma_pos_iff_gammaMinPos_lt hβpos).mpr hβre
  set u : ℝ := (TauCeti.logGamma z).re; set θ₀ : ℝ := (TauCeti.logGamma β).im
  have hθ₀_pos : 0 < θ₀ := by
    simpa [θ₀, re_add_im] using im_logGamma_pos_of_gammaMinPos_le hβre.le hβim
  have hbot_mem : (u : ℂ) + (θ₀ : ℂ) * I ∈ TauCeti.logGamma '' gammaQuadrant :=
    mem_logGamma_image_gammaQuadrant_of_ge hβ
      ((re_logGamma_le_re_logGamma_iff hβ hzQ).mpr hG_lo) le_rfl
  set zbot : ℂ := logGammaInv ((u : ℂ) + (θ₀ : ℂ) * I)
  have hzbotQ : zbot ∈ gammaQuadrant := logGammaInv_mem_gammaQuadrant hbot_mem
  have hLzbot : TauCeti.logGamma zbot = (u : ℂ) + (θ₀ : ℂ) * I := logGamma_logGammaInv hbot_mem
  have hGzbot : ‖Gamma zbot‖ = ‖Gamma z‖ := by
    rw [← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hzbotQ), hLzbot, Complex.norm_exp]
    simp [u, TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hzQ),
      Real.exp_log (norm_Gamma_pos_of_mem hzQ)]
  have hbot_re_ge : β.re ≤ zbot.re :=
    re_le_logGammaInv_of_ge hβ ((re_logGamma_le_re_logGamma_iff hβ hzQ).mpr hG_lo) le_rfl
  have hβ_arg := eq_gammaArgCurve_of_im_logGamma_eq hθ₀_pos hβre hβim (by simp [θ₀, re_add_im])
  have hzbot_arg := eq_gammaArgCurve_of_im_logGamma_eq hθ₀_pos (re_gt_of_mem hzbotQ)
    (im_pos_of_mem hzbotQ) (by simp [re_add_im, hLzbot])
  have him_le : zbot.im ≤ β.im := by
    rw [hβ_arg, hzbot_arg]
    exact (strictAntiOn_gammaArgCurve hθ₀_pos).antitoneOn hβre (re_gt_of_mem hzbotQ) hbot_re_ge
  have hre_le : zbot.re ≤ β.re + m := by
    have h1 : ‖Gamma ((zbot.re : ℂ) + (β.im : ℂ) * I)‖ ≤ ‖Gamma zbot‖ := by
      simpa [re_add_im] using (strictAntiOn_norm_Gamma_im
        (Real.gammaMinPos_pos.trans (re_gt_of_mem hzbotQ))).antitoneOn (im_pos_of_mem hzbotQ).le
        hβim.le him_le
    have h2 : ‖Gamma ((zbot.re : ℂ) + (β.im : ℂ) * I)‖ ≤
        ‖Gamma (((β.re + m : ℝ) : ℂ) + (β.im : ℂ) * I)‖ := by
      rw [show (((β.re + m : ℝ) : ℂ) + (β.im : ℂ) * I) = β + (m : ℂ) by
        apply Complex.ext <;> simp]; linarith
    exact ((strictMonoOn_norm_Gamma_re hβim.ne').le_iff_le (re_gt_of_mem hzbotQ).le
      (mem_Ici.mpr (by linarith))).mp h2
  have him_diff : |zbot.im - β.im| ≤ m * (Real.pi / 2 + 1 / (2 * β.re)) / Real.digamma β.re := by
    rw [hzbot_arg, hβ_arg]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := gammaArgCurve θ₀)
      (f' := fun t ↦ -(digamma ((t : ℂ) + (gammaArgCurve θ₀ t : ℂ) * I)).im /
        (digamma ((t : ℂ) + (gammaArgCurve θ₀ t : ℂ) * I)).re)
      (C := (Real.pi / 2 + 1 / (2 * β.re)) / Real.digamma β.re) (s := Icc β.re zbot.re)
      (fun t ht ↦ (hasStrictDerivAt_gammaArgCurve hθ₀_pos
        (hβre.trans_le ht.1)).hasDerivAt.hasDerivWithinAt)
      (fun t ht ↦ by
        have htα := hβre.trans_le ht.1; have htpos := Real.gammaMinPos_pos.trans htα
        have hypos := gammaArgCurve_pos hθ₀_pos htα
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (digamma_im_pos htpos hypos),
          abs_of_pos (digamma_re_pos_of_gammaMinPos_le htα.le hypos.ne')]
        have hnum : (digamma ((t : ℂ) + (gammaArgCurve θ₀ t : ℂ) * I)).im ≤
            Real.pi / 2 + 1 / (2 * β.re) := by
          have h2 : 1 / (2 * t) ≤ 1 / (2 * β.re) :=
            one_div_le_one_div_of_le (by positivity) (by linarith [ht.1])
          linarith [digamma_im_lt_pi_div_two_add_inv_two_mul htpos hypos]
        exact div_le_div₀ (by positivity) hnum hdigβ
          ((Real.strictMonoOn_digamma_Ioi.monotoneOn hβpos htpos ht.1).trans
            (real_digamma_le_digamma_re htpos)))
      (convex_Icc β.re zbot.re) (left_mem_Icc.mpr hbot_re_ge) (right_mem_Icc.mpr hbot_re_ge)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv; nth_rw 2 [abs_of_nonneg (by linarith)] at hmv
    calc |gammaArgCurve θ₀ zbot.re - gammaArgCurve θ₀ β.re|
        ≤ (Real.pi / 2 + 1 / (2 * β.re)) / Real.digamma β.re * (zbot.re - β.re) := hmv
      _ ≤ (Real.pi / 2 + 1 / (2 * β.re)) / Real.digamma β.re * m :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = m * (Real.pi / 2 + 1 / (2 * β.re)) / Real.digamma β.re := by ring
  have hbot_dist : ‖zbot - β‖ ≤ m + m * (Real.pi / 2 + 1 / (2 * β.re)) / Real.digamma β.re := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (zbot - β)
    simp only [sub_re, sub_im, abs_of_nonneg (show 0 ≤ zbot.re - β.re by linarith)] at h1; linarith
  have hr := norm_Gamma_pos_of_mem hzQ; have hzcur := mem_gammaModCurve_of_mem hzQ
  have hzbot_cur := mem_gammaModCurve_of_mem hzbotQ; rw [hGzbot] at hzbot_cur
  have hph_zbot : gammaPhase ‖Gamma z‖ zbot.re = θ₀ := by
    rw [gammaPhase_apply, ← hzbot_cur.2, re_add_im, hLzbot]; simp
  have hph_z : gammaPhase ‖Gamma z‖ z.re = (TauCeti.logGamma z).im := by
    rw [gammaPhase_apply, ← hzcur.2, re_add_im]
  have harc : ‖z - zbot‖ ≤ 2 * Real.pi / Real.digamma β.re := by
    have h1 := norm_sub_le_phase_diff_div_digamma hr hzbot_cur.1
      (((strictMonoOn_gammaPhase hr).le_iff_le hzbot_cur.1 hzcur.1).mp
        (by rw [hph_zbot, hph_z]; exact hθ_lo))
    rw [← hzcur.2, ← hzbot_cur.2, re_add_im, re_add_im, hph_z, hph_zbot] at h1
    exact h1.trans (div_le_div₀ (by positivity) (by linarith) hdigβ
      (Real.strictMonoOn_digamma_Ioi.monotoneOn hβpos
        (Real.gammaMinPos_pos.trans (re_gt_of_mem hzbotQ)) hbot_re_ge))
  have htri := norm_add_le (z - zbot) (zbot - β); rw [sub_add_sub_cancel] at htri
  have hsum : m + m * (Real.pi / 2 + 1 / (2 * β.re)) / Real.digamma β.re +
      2 * Real.pi / Real.digamma β.re =
      m + (m * (Real.pi / 2 + 1 / (2 * β.re)) + 2 * Real.pi) / Real.digamma β.re := by ring
  linarith

/-- Tight distance bound inside `closure (gammaBox β R)` with fixed modulus ratio
`R / ‖Complex.Gamma β‖`: for every `z ∈ closure (gammaBox β R)`,
`‖z - β‖ ≤ (Real.log (R / ‖Complex.Gamma β‖) + 2 * π) / Real.digamma β.re`. -/
theorem norm_sub_le_log_ratio_add_two_pi_div_digamma {β : ℂ} (hβ : β ∈ gammaQuadrant) {R : ℝ}
    (hR : ‖Gamma β‖ < R) {z : ℂ} (hz : z ∈ closure (gammaBox β R)) :
    ‖z - β‖ ≤ (Real.log (R / ‖Gamma β‖) + 2 * Real.pi) / Real.digamma β.re := by
  rw [closure_gammaBox hβ hR] at hz
  obtain ⟨hzQ, hGlo, hGhi, hθlo, hθhi⟩ := hz
  have hβre := re_gt_of_mem hβ; have hβpos := Real.gammaMinPos_pos.trans hβre
  have hdigβ : 0 < Real.digamma β.re := (Real.digamma_pos_iff_gammaMinPos_lt hβpos).mpr hβre
  have hGβ_pos := norm_Gamma_pos_of_mem hβ; have hGz_pos := norm_Gamma_pos_of_mem hzQ
  set u₀ : ℝ := (TauCeti.logGamma β).re; set u₁ : ℝ := (TauCeti.logGamma z).re
  set θ₀ : ℝ := (TauCeti.logGamma β).im
  have hu₀_eq : u₀ = Real.log ‖Gamma β‖ := TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hβ)
  have hu₁_eq : u₁ = Real.log ‖Gamma z‖ := TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hzQ)
  have hu_le : u₀ ≤ u₁ := (re_logGamma_le_re_logGamma_iff hβ hzQ).mpr hGlo
  have hseg_mem (u : ℝ) (hu : u₀ ≤ u) :
      (u : ℂ) + (θ₀ : ℂ) * I ∈ TauCeti.logGamma '' gammaQuadrant :=
    mem_logGamma_image_gammaQuadrant_of_ge hβ hu le_rfl
  let γ : ℝ → ℂ := fun u ↦ logGammaInv ((u : ℂ) + (θ₀ : ℂ) * I)
  have hγ_u₀ : γ u₀ = β := by dsimp only [γ, u₀, θ₀]; rw [re_add_im, logGammaInv_logGamma hβ]
  have hγ_deriv (u : ℝ) (hu : u₀ ≤ u) : HasDerivAt γ (digamma (γ u))⁻¹ u := by
    have hL := (hasStrictDerivAt_logGammaInv (hseg_mem u hu)).hasDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (θ₀ : ℂ) * I) (1 : ℂ) u := by
      simpa using ((hasDerivAt_id (u : ℂ)).comp_ofReal).add_const ((θ₀ : ℂ) * I)
    simpa only [Function.comp_def, mul_one, γ] using hL.comp u hline
  have hγ_bound (u : ℝ) (hu : u ∈ Icc u₀ u₁) : ‖(digamma (γ u))⁻¹‖ ≤ (Real.digamma β.re)⁻¹ := by
    rw [norm_inv]
    have hre_ge := re_le_logGammaInv_of_ge hβ hu.1 le_rfl
    have hre_pos : 0 < (γ u).re := hβpos.trans_le hre_ge
    have hdig_le : Real.digamma β.re ≤ (digamma (γ u)).re := by
      have h1 := Real.strictMonoOn_digamma_Ioi.monotoneOn hβpos hre_pos hre_ge
      have h2 := real_digamma_le_digamma_re (y := (γ u).im) hre_pos
      rw [re_add_im] at h2; exact h1.trans h2
    exact inv_anti₀ hdigβ (hdig_le.trans (Complex.re_le_norm _))
  have hbot_dist : ‖γ u₁ - β‖ ≤ (u₁ - u₀) / Real.digamma β.re := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ)
      (f' := fun u ↦ (digamma (γ u))⁻¹) (C := (Real.digamma β.re)⁻¹) (s := Icc u₀ u₁)
      (fun u hu ↦ (hγ_deriv u hu.1).hasDerivWithinAt) hγ_bound (convex_Icc u₀ u₁)
      (left_mem_Icc.mpr hu_le) (right_mem_Icc.mpr hu_le)
    rw [hγ_u₀, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu_le)] at hmv
    simpa [div_eq_mul_inv, mul_comm] using hmv
  set zbot : ℂ := γ u₁
  have hzbotQ : zbot ∈ gammaQuadrant := logGammaInv_mem_gammaQuadrant (hseg_mem u₁ hu_le)
  have hLzbot : TauCeti.logGamma zbot = (u₁ : ℂ) + (θ₀ : ℂ) * I :=
    logGamma_logGammaInv (hseg_mem u₁ hu_le)
  have hGzbot : ‖Gamma zbot‖ = ‖Gamma z‖ := by
    rw [← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hzbotQ), hLzbot, Complex.norm_exp]
    simp [hu₁_eq, Real.exp_log hGz_pos]
  have hzcur := mem_gammaModCurve_of_mem hzQ
  have hzbot_cur := mem_gammaModCurve_of_mem hzbotQ
  rw [hGzbot] at hzbot_cur
  have hph_zbot : gammaPhase ‖Gamma z‖ zbot.re = θ₀ := by
    rw [gammaPhase_apply, ← hzbot_cur.2, re_add_im, hLzbot]; simp
  have hph_z : gammaPhase ‖Gamma z‖ z.re = (TauCeti.logGamma z).im := by
    rw [gammaPhase_apply, ← hzcur.2, re_add_im]
  have hre_z : zbot.re ≤ z.re :=
    ((strictMonoOn_gammaPhase hGz_pos).le_iff_le hzbot_cur.1 hzcur.1).mp
      (by rw [hph_zbot, hph_z]; exact hθlo)
  have harc : ‖z - zbot‖ ≤ 2 * Real.pi / Real.digamma β.re := by
    have h1 := norm_sub_le_phase_diff_div_digamma hGz_pos hzbot_cur.1 hre_z
    rw [← hzcur.2, ← hzbot_cur.2, re_add_im, re_add_im, hph_z, hph_zbot] at h1
    exact h1.trans (div_le_div₀ (by positivity) (by linarith) hdigβ
      (Real.strictMonoOn_digamma_Ioi.monotoneOn hβpos
        (Real.gammaMinPos_pos.trans (re_gt_of_mem hzbotQ))
        (re_le_logGammaInv_of_ge hβ hu_le le_rfl)))
  have hu_diff : u₁ - u₀ ≤ Real.log (R / ‖Gamma β‖) := by
    rw [hu₁_eq, hu₀_eq, Real.log_div (hGβ_pos.trans hR).ne' hGβ_pos.ne']
    linarith [Real.log_le_log hGz_pos hGhi]
  have htri := norm_add_le (z - zbot) (zbot - β); rw [sub_add_sub_cancel] at htri
  have hbot2 : ‖zbot - β‖ ≤ Real.log (R / ‖Gamma β‖) / Real.digamma β.re :=
    hbot_dist.trans (div_le_div_of_nonneg_right hu_diff hdigβ.le)
  have hsum : (Real.log (R / ‖Gamma β‖) + 2 * Real.pi) / Real.digamma β.re =
      Real.log (R / ‖Gamma β‖) / Real.digamma β.re + 2 * Real.pi / Real.digamma β.re := by ring
  linarith


end BoxBounds

end Papers.arxiv_2310_01658
