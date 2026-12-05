module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.PerronContour

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.HardyLittlewoodZeta
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Smoothed Perron Inversion and Mellin Step Integral (`\label{lem:1}`, `\eqref{eq:3.2}`)

Completes the Perron inversion and contour-shift machinery of Section 3 of János Pintz,
*"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`):

- Mellin-normalized Perron kernel `logPerronKernel` (`logPerronKernel_def`) and removable
  singularity at `w = 0`.
- Exact Mellin step integral `mellin_cpow_div_sq_eq`
  (`(2π)⁻¹ ∫ a^{c + iy} / (c + iy)^2 dy = max 0 (log a)`), giving the exact smoothed
  Perron representation `sum_Ioc_cpow_neg_eq_log_perron` (`\label{lem:1}`, `\eqref{eq:3.2}`).
- Vertical contour shift from `Re w = 1 - σ₀ + 1 / L` to `Re w = α_{ℓ - 1} - σ₀`
  (`perron_contour_bound_of_ge_rpow` for `ℓ ≥ 1`, `\eqref{eq:3.3}`–`\eqref{eq:3.4}`, and
  `perron_contour_bound_ell_zero` for `ℓ = 0`, `\eqref{eq:3.17}`).
-/

open scoped Real Topology Interval
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Mellin-Normalized Perron Kernel and Laurent Decompositions -/

/-- Mellin-normalized Perron kernel `((M₂ + 1)^w - M₂^w) / (w^2 * log ((M₂ + 1) / M₂)) -
((M₁ + 1)^w - M₁^w) / (w^2 * log ((M₁ + 1) / M₁))`, whose Mellin inverse is the exact
indicator of `M₁ < n ≤ M₂`. -/
public noncomputable def logPerronKernel (M₁ M₂ : ℕ) (w : ℂ) : ℂ :=
  ((((M₂ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₂ : ℂ) ^ w) /
      (w ^ 2 * (Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) : ℂ)) -
    ((((M₁ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₁ : ℂ) ^ w) /
      (w ^ 2 * (Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) : ℂ))

/-- Definitional expansion of `logPerronKernel`. -/
public theorem logPerronKernel_def (M₁ M₂ : ℕ) (w : ℂ) :
    logPerronKernel M₁ M₂ w =
      ((((M₂ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₂ : ℂ) ^ w) /
          (w ^ 2 * (Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) : ℂ)) -
        ((((M₁ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₁ : ℂ) ^ w) /
          (w ^ 2 * (Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) : ℂ)) := by
  rfl

/-- Positivity of `log ((M + 1) / M)` for `M ≥ 1`. -/
public theorem log_succ_div_pos {M : ℕ} (hM : 1 ≤ M) :
    0 < Real.log (((M : ℝ) + 1) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine Real.log_pos ?_
  rw [one_lt_div hM_pos]
  linarith

/-- Upper bound `(log ((M + 1) / M))⁻¹ ≤ M + 1` for `M ≥ 1`. -/
public theorem inv_log_succ_div_le {M : ℕ} (hM : 1 ≤ M) :
    (Real.log (((M : ℝ) + 1) / (M : ℝ)))⁻¹ ≤ (M : ℝ) + 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog_pos : 0 < Real.log (((M : ℝ) + 1) / (M : ℝ)) := log_succ_div_pos hM
  have hinv_le : Real.log (((M : ℝ) + 1) / (M : ℝ)) ≥ 1 / ((M : ℝ) + 1) := by
    have h1 : Real.log ((M : ℝ) / ((M : ℝ) + 1)) ≤ (M : ℝ) / ((M : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (((M : ℝ) + 1) / (M : ℝ)) = -Real.log ((M : ℝ) / ((M : ℝ) + 1)) := by
      rw [← Real.log_inv, inv_div]
    have h3 : -((M : ℝ) / ((M : ℝ) + 1) - 1) = 1 / ((M : ℝ) + 1) := by
      field_simp [show (M : ℝ) + 1 ≠ 0 by linarith]
      ring
    linarith
  rw [inv_le_comm₀ hlog_pos (by positivity)]
  simpa [one_div] using hinv_le

private lemma cpow_div_sq_laurent {a : ℝ} (ha : 0 < a) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ w : ℂ, w ≠ 0 →
      (a : ℂ) ^ w / w ^ 2 = (w ^ 2)⁻¹ + (Real.log a : ℂ) * w⁻¹ + h w := by
  let f₀ : ℂ → ℂ := fun w ↦ (a : ℂ) ^ w
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hf₀_diff : Differentiable ℂ f₀ := fun w ↦
    differentiableAt_id.const_cpow (Or.inl ha_ne)
  have hf₀_0 : f₀ 0 = 1 := cpow_zero _
  have hf₀_deriv : deriv f₀ 0 = (Real.log a : ℂ) := by
    have hd : HasDerivAt f₀ ((a : ℂ) ^ (0 : ℂ) * Complex.log (a : ℂ) * (1 : ℂ)) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl ha_ne)
    rw [hd.deriv]
    simp [Complex.ofReal_log ha.le]
  let f₁ : ℂ → ℂ := dslope f₀ 0
  have hf₁_diff : Differentiable ℂ f₁ := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf₀_diff.differentiableOn)
  have hf₁_0 : f₁ 0 = (Real.log a : ℂ) := by simp [f₁, dslope_same, hf₀_deriv]
  let f₂ : ℂ → ℂ := dslope f₁ 0
  have hf₂_diff : Differentiable ℂ f₂ := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf₁_diff.differentiableOn)
  refine ⟨f₂, hf₂_diff, fun w hw ↦ ?_⟩
  have h1 : f₁ w = ((a : ℂ) ^ w - 1) / w := by
    simp [f₁, dslope_of_ne f₀ hw, slope_def_field, f₀, hf₀_0]
  have h2 : f₂ w = (f₁ w - (Real.log a : ℂ)) / w := by
    simp [f₂, dslope_of_ne f₁ hw, slope_def_field, hf₁_0]
  rw [h2, h1]
  field_simp [hw]
  ring

/-- `logPerronKernel M₁ M₂` extends analytically across the removable singularity at `w = 0`. -/
public theorem exists_entire_logPerronKernel {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ w : ℂ, w ≠ 0 → logPerronKernel M₁ M₂ w = H w := by
  have hterm : ∀ M : ℕ, 1 ≤ M →
      ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ w : ℂ, w ≠ 0 →
        ((((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w) /
          (w ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ)) = w⁻¹ + h w := by
    intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hlog_pos := log_succ_div_pos hM
    have hlog_ne : (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hlog_pos.ne'
    obtain ⟨q₁, hq₁_diff, hq₁⟩ := cpow_div_sq_laurent hM1_pos
    obtain ⟨q₂, hq₂_diff, hq₂⟩ := cpow_div_sq_laurent hM_pos
    refine ⟨fun w ↦ (q₁ w - q₂ w) / (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ),
      (hq₁_diff.sub hq₂_diff).div_const _, fun w hw ↦ ?_⟩
    have h1 := hq₁ w hw
    have h2 : ((M : ℝ) : ℂ) ^ w / w ^ 2 = (w ^ 2)⁻¹ + (Real.log (M : ℝ) : ℂ) * w⁻¹ + q₂ w :=
      hq₂ w hw
    rw [Complex.ofReal_natCast] at h2
    have hnum : ((((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w) / w ^ 2 =
        ((((M : ℝ) + 1 : ℝ) : ℂ) ^ w / w ^ 2) - ((M : ℂ) ^ w / w ^ 2) := by
      simp [sub_div]
    rw [div_mul_eq_div_div, hnum, h1, h2]
    have hlog_sub : (Real.log ((M : ℝ) + 1) : ℂ) - (Real.log (M : ℝ) : ℂ) =
        (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Real.log_div hM1_pos.ne' hM_pos.ne']
    have hdiff : ((w ^ 2)⁻¹ + (Real.log ((M : ℝ) + 1) : ℂ) * w⁻¹ + q₁ w) -
        ((w ^ 2)⁻¹ + (Real.log (M : ℝ) : ℂ) * w⁻¹ + q₂ w) =
        (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ) * w⁻¹ + (q₁ w - q₂ w) := by
      linear_combination w⁻¹ * hlog_sub
    rw [hdiff, add_div, mul_div_cancel_left₀ _ hlog_ne]
  obtain ⟨h₂, hh₂_diff, hh₂⟩ := hterm M₂ hM₂
  obtain ⟨h₁, hh₁_diff, hh₁⟩ := hterm M₁ hM₁
  refine ⟨fun w ↦ h₂ w - h₁ w, hh₂_diff.sub hh₁_diff, fun w hw ↦ ?_⟩
  unfold logPerronKernel
  rw [hh₂ w hw, hh₁ w hw]
  ring

/-! ### Section 2: Exact Mellin Step Integral -/

/-- Exact Mellin step integral: for `a > 0` and `c > 0`,
`(2π)⁻¹ ∫_{ℝ} a^{c + iy} / (c + iy)^2 dy = max 0 (log a)`. -/
public theorem mellin_cpow_div_sq_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ((2 * Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, (a : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2 =
      ((max 0 (Real.log a) : ℝ) : ℂ) := by
  let g : ℂ → ℂ := fun w ↦ (a : ℂ) ^ w / w ^ 2
  have hg_diff : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ g w := fun w hw ↦
    (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).div
      (differentiableAt_id.pow 2) (pow_ne_zero 2 hw)
  have hdom : ∀ y : ℝ, ‖g ((c : ℂ) + (y : ℂ) * I)‖ ≤ a ^ c / (c ^ 2 + y ^ 2) := by
    intro y
    rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ha,
      Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hint_g : Integrable (fun y : ℝ ↦ g ((c : ℂ) + (y : ℂ) * I)) := by
    have hbase : Integrable (fun y : ℝ ↦ (a ^ c / min (c ^ 2) 1) / (1 + y ^ 2)) := by
      convert integrable_inv_one_add_sq.const_mul (a ^ c / min (c ^ 2) 1) using 1
      ext y; ring
    refine hbase.mono' ?_ (Eventually.of_forall fun y ↦ (hdom y).trans ?_)
    · refine Continuous.aestronglyMeasurable (Continuous.div ?_ ?_ fun y ↦ ?_)
      · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))
      · fun_prop
      · intro h0
        have := congrArg Complex.re (sq_eq_zero_iff.mp h0)
        simp at this; linarith
    · have hmin : 0 < min (c ^ 2) 1 := lt_min (sq_pos_of_pos hc) zero_lt_one
      have hden : min (c ^ 2) 1 * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
        nlinarith [min_le_left (c ^ 2) 1, min_le_right (c ^ 2) 1, sq_nonneg y]
      rw [div_div]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg ha.le c) (by positivity) hden
  have hlim_vert : Tendsto
      (fun R : ℝ ↦ ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, g ((c : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_g tendsto_neg_atTop_atBot tendsto_id
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases ha1 : a ≤ 1
  · have hmax : max 0 (Real.log a) = 0 := max_eq_left (Real.log_nonpos ha.le ha1)
    rw [hmax, Complex.ofReal_zero]
    have hrect : ∀ R : ℝ, c + 1 ≤ R →
        ‖I * ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I)‖ ≤ 4 / R := by
      intro R hR
      have hR_pos : 0 < R := by linarith
      let z₀ : ℂ := (c : ℂ) + ((-R : ℝ) : ℂ) * I
      let w₀ : ℂ := (R : ℂ) + (R : ℂ) * I
      have hd : DifferentiableOn ℂ g (Rectangle z₀ w₀) := fun w hw ↦
        (hg_diff w (fun h0 ↦ by
          have := hw.1
          rw [h0] at this
          simp only [z₀, w₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, zero_re, mem_preimage, uIcc_of_le (by linarith : c ≤ R),
            mem_Icc] at this
          linarith)).differentiableWithinAt
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₀ w₀ hd
      simp only [z₀, w₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hcauchy
      have hbound_h : ∀ y0 : ℝ, |y0| = R →
          ‖∫ x : ℝ in c..R, g ((x : ℂ) + (y0 : ℂ) * I)‖ ≤ 1 / R := by
        intro y0 hy0
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / R ^ 2) ?_).trans ?_
        · intro x hx
          rw [uIoc_of_le (by linarith)] at hx
          rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ha,
            Complex.sq_norm, Complex.normSq_apply]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          have hax : a ^ x ≤ 1 := Real.rpow_le_one ha.le ha1 (by linarith [hx.1])
          have hden : R ^ 2 ≤ x * x + y0 * y0 := by
            have : y0 ^ 2 = R ^ 2 := by rw [← sq_abs, hy0]
            nlinarith [sq_nonneg x]
          exact div_le_div₀ zero_le_one hax (sq_pos_of_pos hR_pos) hden
        · rw [abs_of_nonneg (by linarith)]
          have : (R - c) * (1 / R ^ 2) ≤ R * (1 / R ^ 2) := by gcongr; linarith
          calc 1 / R ^ 2 * (R - c) = (R - c) * (1 / R ^ 2) := by ring
            _ ≤ R * (1 / R ^ 2) := this
            _ = 1 / R := by rw [sq]; field_simp [hR_pos.ne']
      have hright : ‖I * ∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)‖ ≤ 2 / R := by
        rw [norm_mul, Complex.norm_I, one_mul]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / R ^ 2) ?_).trans ?_
        · intro y _
          rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ha,
            Complex.sq_norm, Complex.normSq_apply]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          have haR : a ^ R ≤ 1 := Real.rpow_le_one ha.le ha1 hR_pos.le
          exact div_le_div₀ zero_le_one haR (sq_pos_of_pos hR_pos) (by nlinarith [sq_nonneg y])
        · rw [abs_of_nonneg (by linarith)]
          have : R - -R = 2 * R := by ring
          rw [this]
          field_simp [hR_pos.ne']
          norm_num
      have hleft_eq : I * ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I) =
          (∫ x : ℝ in c..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in c..R, g ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)) := by
        linear_combination -hcauchy
      rw [hleft_eq]
      calc ‖(∫ x : ℝ in c..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in c..R, g ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * I))‖
          ≤ ‖(∫ x : ℝ in c..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in c..R, g ((x : ℂ) + (R : ℂ) * I))‖ +
              ‖I * (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
        _ ≤ ‖∫ x : ℝ in c..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
              ‖∫ x : ℝ in c..R, g ((x : ℂ) + (R : ℂ) * I)‖ +
              ‖I * (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * I))‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ 1 / R + 1 / R + 2 / R := by
            gcongr
            · exact hbound_h (-R) (by rw [abs_neg, abs_of_pos hR_pos])
            · exact hbound_h R (abs_of_pos hR_pos)
        _ = 4 / R := by ring
    have hlim0 : Tendsto (fun R : ℝ ↦ I * ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨c + 1, fun R hR ↦ by
        simp only [norm_norm]; exact hrect R hR⟩) ?_
      simpa using tendsto_const_nhds.div_atTop tendsto_id
    have hlimI : Tendsto (fun R : ℝ ↦ I * ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I))
        atTop (𝓝 (I * ∫ y : ℝ, g ((c : ℂ) + (y : ℂ) * I))) :=
      tendsto_const_nhds.mul hlim_vert
    have hint0 : I * ∫ y : ℝ, g ((c : ℂ) + (y : ℂ) * I) = 0 := tendsto_nhds_unique hlimI hlim0
    have hint0' : ∫ y : ℝ, g ((c : ℂ) + (y : ℂ) * I) = 0 := by
      simpa using congrArg (fun z : ℂ ↦ (-I) * z) hint0
    rw [hint0', mul_zero]
  · push Not at ha1
    have hmax : max 0 (Real.log a) = Real.log a := max_eq_right (Real.log_nonneg ha1.le)
    rw [hmax]
    obtain ⟨h_ent, hh_diff, hh_eq⟩ := cpow_div_sq_laurent ha
    have hrect : ∀ R : ℝ, max c 2 ≤ R →
        ‖2 * (Real.pi : ℂ) * I * (Real.log a : ℂ) -
          I * ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I)‖ ≤
          (4 + 4 * a ^ c) / R := by
      intro R hR
      have hRc : c ≤ R := (le_max_left c 2).trans hR
      have hR2 : 2 ≤ R := (le_max_right c 2).trans hR
      have hR_pos : 0 < R := by linarith
      let z₀ : ℂ := ((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I
      let w₀ : ℂ := (c : ℂ) + (R : ℂ) * I
      have hz₀_re : z₀.re = -R := by dsimp only [z₀]; simp
      have hz₀_im : z₀.im = -R := by dsimp only [z₀]; simp
      have hw₀_re : w₀.re = c := by dsimp only [w₀]; simp
      have hw₀_im : w₀.im = R := by dsimp only [w₀]; simp
      have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, rectBoundary z₀ w₀ t ≠ 0 := by
        intro t _ h0
        have hfr := h0 ▸ rectBoundary_mem_frontier (z := z₀) (w := w₀) t
        rw [frontier_rectangle, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hfr
        rcases hfr with ⟨_, h2⟩ | ⟨h1, _⟩
        · rcases h2 with h2 | h2 <;> (simp at h2; linarith)
        · rcases h1 with h1 | h1 <;> (simp at h1; linarith)
      have hsplit : ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t • g (rectBoundary z₀ w₀ t) =
          (∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t • (rectBoundary z₀ w₀ t ^ 2)⁻¹) +
          (∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t •
            ((Real.log a : ℂ) * (rectBoundary z₀ w₀ t)⁻¹)) +
          (∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t • h_ent (rectBoundary z₀ w₀ t)) := by
        have hγ := isPiecewiseC1On_rectBoundary z₀ w₀
        have hcont := hγ.continuousOn
        have hderiv := hγ.intervalIntegrable_deriv
        have hi1 : IntervalIntegrable
            (fun t ↦ deriv (rectBoundary z₀ w₀) t • (rectBoundary z₀ w₀ t ^ 2)⁻¹) volume 0 4 :=
          hderiv.smul_continuousOn
            (ContinuousOn.inv₀ (hcont.pow 2) fun t ht ↦ pow_ne_zero 2 (hoff t ht))
        have hi2 : IntervalIntegrable
            (fun t ↦ deriv (rectBoundary z₀ w₀) t • ((Real.log a : ℂ) * (rectBoundary z₀ w₀ t)⁻¹))
            volume 0 4 :=
          hderiv.smul_continuousOn
            (continuousOn_const.mul (ContinuousOn.inv₀ hcont hoff))
        have hi3 : IntervalIntegrable
            (fun t ↦ deriv (rectBoundary z₀ w₀) t • h_ent (rectBoundary z₀ w₀ t)) volume 0 4 :=
          hderiv.smul_continuousOn (hh_diff.continuous.comp_continuousOn hcont)
        have h12 :
            (∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t • (rectBoundary z₀ w₀ t ^ 2)⁻¹) +
            (∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t •
              ((Real.log a : ℂ) * (rectBoundary z₀ w₀ t)⁻¹)) =
            ∫ t in (0 : ℝ)..4, (deriv (rectBoundary z₀ w₀) t • (rectBoundary z₀ w₀ t ^ 2)⁻¹ +
              deriv (rectBoundary z₀ w₀) t •
                ((Real.log a : ℂ) * (rectBoundary z₀ w₀ t)⁻¹)) :=
          (intervalIntegral.integral_add hi1 hi2).symm
        rw [h12, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have hne : rectBoundary z₀ w₀ t ≠ 0 := hoff t ht
        simp only [smul_eq_mul]
        dsimp only [g]
        rw [hh_eq _ hne]
        ring
      have hcont_inv2 : ContinuousOn (fun w : ℂ ↦ (w ^ 2)⁻¹) (frontier (Rectangle z₀ w₀)) := by
        refine ContinuousOn.inv₀ (continuousOn_id.pow 2) fun w hw ↦ pow_ne_zero 2 (fun h0 ↦ ?_)
        have := h0 ▸ hw
        rw [frontier_rectangle, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at this
        rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
        · rcases h2 with h2 | h2 <;> (simp at h2; linarith)
        · rcases h1 with h1 | h1 <;> (simp at h1; linarith)
      have hi1_zero :
          ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t • (rectBoundary z₀ w₀ t ^ 2)⁻¹ = 0 := by
        rw [Complex.integral_rectBoundary hcont_inv2, hz₀_re, hz₀_im, hw₀_re, hw₀_im]
        have hftc_h : ∀ (y0 : ℝ), y0 ≠ 0 →
            ∫ x : ℝ in (-R)..c, (((x : ℂ) + (y0 : ℂ) * I) ^ 2)⁻¹ =
            -(((c : ℂ) + (y0 : ℂ) * I)⁻¹) - -((((-R : ℝ) : ℂ) + (y0 : ℂ) * I)⁻¹) := by
          intro y0 hy0
          have hne : ∀ x : ℝ, (x : ℂ) + (y0 : ℂ) * I ≠ 0 := fun x h0 ↦ by
            have := congrArg Complex.im h0
            simp only [add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re, mul_zero,
              add_zero, zero_add, zero_im] at this
            exact hy0 this
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun x : ℝ ↦ -(((x : ℂ) + (y0 : ℂ) * I)⁻¹)) (fun x _ ↦ ?_) ?_
          · have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y0 : ℂ) * I) 1 x := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y0 : ℂ) * I)
            have hd2 := (hasDerivAt_inv (hne x)).neg.comp x hd1
            convert hd2 using 1
            · ext t; simp
            · ring
          · refine Continuous.intervalIntegrable ?_ _ _
            exact Continuous.inv₀ (by fun_prop) fun x ↦ pow_ne_zero 2 (hne x)
        have hftc_v : ∀ (x0 : ℝ), x0 ≠ 0 →
            I • ∫ y : ℝ in (-R)..R, (((x0 : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ =
            -(((x0 : ℂ) + (R : ℂ) * I)⁻¹) - -(((x0 : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) := by
          intro x0 hx0
          have hne : ∀ y : ℝ, (x0 : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 ↦ by
            have := congrArg Complex.re h0
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, zero_re] at this
            exact hx0 this
          have hint : ∫ y : ℝ in (-R)..R, I * (((x0 : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ =
              -(((x0 : ℂ) + (R : ℂ) * I)⁻¹) - -(((x0 : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun y : ℝ ↦ -(((x0 : ℂ) + (y : ℂ) * I)⁻¹)) (fun y _ ↦ ?_) ?_
            · have hd1 : HasDerivAt (fun t : ℝ ↦ (x0 : ℂ) + (t : ℂ) * I) I y := by
                simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x0 : ℂ)
              have hd2 := (hasDerivAt_inv (hne y)).neg.comp y hd1
              convert hd2 using 1
              · ext t; simp
              · ring
            · refine Continuous.intervalIntegrable ?_ _ _
              exact continuous_const.mul
                (Continuous.inv₀ (by fun_prop) fun y ↦ pow_ne_zero 2 (hne y))
          rw [smul_eq_mul, ← intervalIntegral.integral_const_mul, hint]
        rw [hftc_h (-R) (by linarith), hftc_h R hR_pos.ne',
          hftc_v c hc.ne', hftc_v (-R) (by linarith)]
        ring
      have hi3_zero :
          ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t • h_ent (rectBoundary z₀ w₀ t) = 0 := by
        rw [Complex.integral_rectBoundary hh_diff.continuous.continuousOn]
        have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h_ent z₀ w₀
          hh_diff.differentiableOn
        simpa [smul_eq_mul] using hcauchy
      have hi2_val :
          ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t •
            ((Real.log a : ℂ) * (rectBoundary z₀ w₀ t)⁻¹) =
          2 * (Real.pi : ℂ) * I * (Real.log a : ℂ) := by
        have hdiff_pole : DifferentiableOn ℂ (fun w : ℂ ↦ (Real.log a : ℂ) * (w - (0 : ℂ))⁻¹)
            (univ \ ({(0 : ℂ)} : Finset ℂ)) := by
          intro z hz
          have hz0 : z ≠ 0 := by simpa using hz.2
          exact ((differentiableAt_const _).mul
            ((differentiableAt_id.sub_const (0 : ℂ)).inv
              (sub_ne_zero.mpr hz0))).differentiableWithinAt
        have hmero_pole : ∀ s ∈ ({(0 : ℂ)} : Finset ℂ), s ∈ (univ : Set ℂ) →
            MeromorphicAt (fun w : ℂ ↦ (Real.log a : ℂ) * (w - (0 : ℂ))⁻¹) s := by
          intro s hs _
          rw [Finset.mem_singleton] at hs
          subst hs
          exact (analyticAt_const.meromorphicAt).mul
            ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv)
        have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
          (f := fun w : ℂ ↦ (Real.log a : ℂ) * (w - (0 : ℂ))⁻¹)
          (S := {(0 : ℂ)}) (U := univ) isOpen_univ
          hdiff_pole hmero_pole
          (isPiecewiseC1On_rectBoundary z₀ w₀) (fun _ _ ↦ mem_univ _)
          ((rectBoundary_zero z₀ w₀).trans (rectBoundary_four z₀ w₀).symm)
          (fun t ht hmem ↦ hoff t ht (by simpa using hmem))
          (TauCeti.Contour.isNullHomologous_rectBoundary (subset_univ _))
        have hw0 : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 0 = 1 := by
          refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
          rw [hz₀_re, hz₀_im, hw₀_re, hw₀_im]
          exact ⟨⟨by simp; linarith, by simp [hc]⟩, ⟨by simp; linarith, by simp [hR_pos]⟩⟩
        have hres0 : TauCeti.Contour.residue (fun w : ℂ ↦ (Real.log a : ℂ) * (w - (0 : ℂ))⁻¹) 0 =
            (Real.log a : ℂ) := by
          refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
            (hmero_pole 0 (Finset.mem_singleton_self 0) (mem_univ 0)) ?_
          have hev : (fun z : ℂ ↦ (z - 0) * ((Real.log a : ℂ) * (z - 0)⁻¹)) =ᶠ[𝓝[≠] 0]
              fun _ ↦ (Real.log a : ℂ) := by
            filter_upwards [self_mem_nhdsWithin] with z hz
            have hz' : z - 0 ≠ 0 := sub_ne_zero.mpr hz
            field_simp [hz']
          exact tendsto_const_nhds.congr' hev.symm
        rw [Finset.sum_singleton, hw0, hres0, one_mul] at hres
        simpa [smul_eq_mul] using hres
      have hcont_g : ContinuousOn g (frontier (Rectangle z₀ w₀)) := fun w hw ↦
        (hg_diff w (fun h0 ↦ by
          have := h0 ▸ hw
          rw [frontier_rectangle, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at this
          rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
          · rcases h2 with h2 | h2 <;> (simp at h2; linarith)
          · rcases h1 with h1 | h1 <;> (simp at h1; linarith))).continuousAt.continuousWithinAt
      have hbdry := Complex.integral_rectBoundary hcont_g
      rw [hsplit, hi1_zero, hi2_val, hi3_zero, zero_add, add_zero,
        hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hbdry
      simp only [smul_eq_mul] at hbdry
      have hdiff_eq : 2 * (Real.pi : ℂ) * I * (Real.log a : ℂ) -
          I * ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I) =
          (∫ x : ℝ in (-R)..c, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-R)..c, g ((x : ℂ) + (R : ℂ) * I)) -
          I * (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * I)) := by
        linear_combination hbdry
      have hbound_h : ∀ y0 : ℝ, |y0| = R →
          ‖∫ x : ℝ in (-R)..c, g ((x : ℂ) + (y0 : ℂ) * I)‖ ≤ (2 * a ^ c) / R := by
        intro y0 hy0
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := a ^ c / R ^ 2) ?_).trans ?_
        · intro x hx
          rw [uIoc_of_le (by linarith)] at hx
          rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ha,
            Complex.sq_norm, Complex.normSq_apply]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          have hax : a ^ x ≤ a ^ c := Real.rpow_le_rpow_of_exponent_le ha1.le hx.2
          have hden : R ^ 2 ≤ x * x + y0 * y0 := by
            have : y0 ^ 2 = R ^ 2 := by rw [← sq_abs, hy0]
            nlinarith [sq_nonneg x]
          exact div_le_div₀ (Real.rpow_nonneg ha.le c) hax (sq_pos_of_pos hR_pos) hden
        · rw [abs_of_nonneg (by linarith)]
          have hlen : c - -R ≤ 2 * R := by linarith
          have hpos : 0 ≤ a ^ c / R ^ 2 := by positivity
          calc a ^ c / R ^ 2 * (c - -R) ≤ a ^ c / R ^ 2 * (2 * R) :=
                mul_le_mul_of_nonneg_left hlen hpos
            _ = (2 * a ^ c) / R := by field_simp [hR_pos.ne']
      have hleft : ‖I * ∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 4 / R := by
        rw [norm_mul, Complex.norm_I, one_mul]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / R ^ 2) ?_).trans ?_
        · intro y _
          rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ha,
            Complex.sq_norm, Complex.normSq_apply]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          have haR : a ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1.le (by linarith)
          have h12 : a ^ (-R) ≤ 2 := haR.trans one_le_two
          have hden : R ^ 2 ≤ (-R) * (-R) + y * y := by nlinarith [sq_nonneg y]
          exact div_le_div₀ zero_le_two h12 (sq_pos_of_pos hR_pos) hden
        · rw [abs_of_nonneg (by linarith)]
          have : R - -R = 2 * R := by ring
          rw [this]
          field_simp [hR_pos.ne']
          norm_num
      rw [hdiff_eq]
      calc ‖(∫ x : ℝ in (-R)..c, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (-R)..c, g ((x : ℂ) + (R : ℂ) * I)) -
              I * (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖
          ≤ ‖(∫ x : ℝ in (-R)..c, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (-R)..c, g ((x : ℂ) + (R : ℂ) * I))‖ +
              ‖I * (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ ‖∫ x : ℝ in (-R)..c, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
              ‖∫ x : ℝ in (-R)..c, g ((x : ℂ) + (R : ℂ) * I)‖ +
              ‖I * (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (2 * a ^ c) / R + (2 * a ^ c) / R + 4 / R := by
            gcongr
            · exact hbound_h (-R) (by rw [abs_neg, abs_of_pos hR_pos])
            · exact hbound_h R (abs_of_pos hR_pos)
        _ = (4 + 4 * a ^ c) / R := by ring
    have hlim0 : Tendsto (fun R : ℝ ↦ 2 * (Real.pi : ℂ) * I * (Real.log a : ℂ) -
        I * ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨max c 2, fun R hR ↦ by
        simp only [norm_norm]; exact hrect R hR⟩) ?_
      simpa using (tendsto_const_nhds (x := 4 + 4 * a ^ c)).div_atTop tendsto_id
    have hlim_sub : Tendsto (fun R : ℝ ↦ 2 * (Real.pi : ℂ) * I * (Real.log a : ℂ) -
        I * ∫ y : ℝ in (-R)..R, g ((c : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 (2 * (Real.pi : ℂ) * I * (Real.log a : ℂ) -
          I * ∫ y : ℝ, g ((c : ℂ) + (y : ℂ) * I))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim_vert)
    have heq0 := tendsto_nhds_unique hlim_sub hlim0
    have heq1 : I * ∫ y : ℝ, g ((c : ℂ) + (y : ℂ) * I) =
        2 * (Real.pi : ℂ) * I * (Real.log a : ℂ) := (sub_eq_zero.mp heq0).symm
    calc ((2 * Real.pi : ℂ))⁻¹ * ∫ y : ℝ, g ((c : ℂ) + (y : ℂ) * I)
        = ((2 * Real.pi : ℂ))⁻¹ * ((-I) * (I * ∫ y : ℝ, g ((c : ℂ) + (y : ℂ) * I))) := by
          simp [← mul_assoc]
      _ = ((2 * Real.pi : ℂ))⁻¹ * ((-I) * (2 * (Real.pi : ℂ) * I * (Real.log a : ℂ))) := by
          rw [heq1]
      _ = (Real.log a : ℂ) := by
          have hI : (-I) * I = 1 := by simp
          calc ((2 * Real.pi : ℂ))⁻¹ * ((-I) * (2 * (Real.pi : ℂ) * I * (Real.log a : ℂ)))
              = (((2 * Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))) * ((-I) * I) * (Real.log a : ℂ) := by
                ring
            _ = (Real.log a : ℂ) := by rw [inv_mul_cancel₀ hpi_ne, hI, one_mul, one_mul]

/-- Exact single-term Mellin inversion of `logPerronKernel M₁ M₂` (`1 ≤ M₁ ≤ M₂`):
for `n ≥ 1` and `c > 0`, `(2π)⁻¹ ∫ logPerronKernel M₁ M₂ (c + iy) * n^{-(c + iy)} dy` equals
`1` if `M₁ < n ≤ M₂` and `0` otherwise. -/
public theorem mellin_logPerronKernel_cpow_neg {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₁M₂ : M₁ ≤ M₂)
    (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ((2 * Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I) *
          (n : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) =
      if M₁ < n ∧ n ≤ M₂ then 1 else 0 := by
  have hM₂ : 1 ≤ M₂ := hM₁.trans hM₁M₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hstep : ∀ M : ℕ, 1 ≤ M →
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, (((((M : ℝ) + 1 : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) -
          (M : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)) /
          (((c : ℂ) + (y : ℂ) * I) ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))) *
          (n : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) =
      if n ≤ M then 1 else 0 := by
    intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hlog_pos := log_succ_div_pos hM
    have hlog_ne : (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hlog_pos.ne'
    have hdiv_pow : ∀ (x : ℝ) (w : ℂ), 0 < x →
        (x : ℂ) ^ w * (n : ℂ) ^ (-w) = ((x / (n : ℝ) : ℝ) : ℂ) ^ w := by
      intro x w hx
      have hxn : 0 < x / (n : ℝ) := div_pos hx hn_pos
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxn.ne'),
        ← Complex.exp_add, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hn_pos.le,
        ← Complex.ofReal_log hxn.le, Real.log_div hx.ne' hn_pos.ne']
      congr 1
      push_cast
      ring
    have hsplit : ∀ y : ℝ,
        (((((M : ℝ) + 1 : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) -
          (M : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)) /
          (((c : ℂ) + (y : ℂ) * I) ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))) *
          (n : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) =
        ((Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))⁻¹ *
          ((((((M : ℝ) + 1) / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) /
              ((c : ℂ) + (y : ℂ) * I) ^ 2) -
            ((((M : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) /
              ((c : ℂ) + (y : ℂ) * I) ^ 2)) := by
      intro y
      set w : ℂ := (c : ℂ) + (y : ℂ) * I
      have h1 := hdiv_pow ((M : ℝ) + 1) w hM1_pos
      have h2 : (M : ℂ) ^ w * (n : ℂ) ^ (-w) = (((M : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ w := by
        simpa using hdiv_pow (M : ℝ) w hM_pos
      calc (((((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w) /
              (w ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))) * (n : ℂ) ^ (-w)
          = ((Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))⁻¹ *
              ((((((M : ℝ) + 1 : ℝ) : ℂ) ^ w * (n : ℂ) ^ (-w)) -
                ((M : ℂ) ^ w * (n : ℂ) ^ (-w))) / w ^ 2) := by ring_nf
        _ = ((Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))⁻¹ *
              ((((((M : ℝ) + 1) / (n : ℝ) : ℝ) : ℂ) ^ w / w ^ 2) -
                ((((M : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ w / w ^ 2)) := by
            rw [h1, h2, sub_div]
    have hint_ratio : ∀ r : ℝ, 0 < r →
        Integrable (fun y : ℝ ↦
          (r : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) := by
      intro r hr
      have hbase : Integrable (fun y : ℝ ↦ (r ^ c / min (c ^ 2) 1) / (1 + y ^ 2)) := by
        convert integrable_inv_one_add_sq.const_mul (r ^ c / min (c ^ 2) 1) using 1
        ext y; ring
      refine hbase.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
      · refine Continuous.aestronglyMeasurable (Continuous.div ?_ ?_ fun y ↦ ?_)
        · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
        · fun_prop
        · intro h0
          have := congrArg Complex.re (sq_eq_zero_iff.mp h0)
          simp at this; linarith
      · rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hr,
          Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        have hmin : 0 < min (c ^ 2) 1 := lt_min (sq_pos_of_pos hc) zero_lt_one
        have hden : min (c ^ 2) 1 * (1 + y ^ 2) ≤ c * c + y * y := by
          nlinarith [min_le_left (c ^ 2) 1, min_le_right (c ^ 2) 1, sq_nonneg y]
        rw [div_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le c)
          (by positivity [sq_nonneg y]) hden
    simp_rw [hsplit]
    rw [integral_const_mul,
      integral_sub (hint_ratio _ (by positivity)) (hint_ratio _ (by positivity))]
    have hm1 := mellin_cpow_div_sq_eq (a := ((M : ℝ) + 1) / (n : ℝ)) (by positivity) hc
    have hm2 := mellin_cpow_div_sq_eq (a := (M : ℝ) / (n : ℝ)) (by positivity) hc
    have hm1' : ∫ y : ℝ, ((((M : ℝ) + 1) / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) /
        ((c : ℂ) + (y : ℂ) * I) ^ 2 =
        (2 * Real.pi : ℂ) * ((max 0 (Real.log (((M : ℝ) + 1) / (n : ℝ))) : ℝ) : ℂ) := by
      calc ∫ y : ℝ, ((((M : ℝ) + 1) / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) /
            ((c : ℂ) + (y : ℂ) * I) ^ 2
          = (2 * Real.pi : ℂ) * (((2 * Real.pi : ℂ))⁻¹ *
              ∫ y : ℝ, ((((M : ℝ) + 1) / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) /
                ((c : ℂ) + (y : ℂ) * I) ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
        _ = (2 * Real.pi : ℂ) * ((max 0 (Real.log (((M : ℝ) + 1) / (n : ℝ))) : ℝ) : ℂ) := by
            rw [hm1]
    have hm2' : ∫ y : ℝ, (((M : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) /
        ((c : ℂ) + (y : ℂ) * I) ^ 2 =
        (2 * Real.pi : ℂ) * ((max 0 (Real.log ((M : ℝ) / (n : ℝ))) : ℝ) : ℂ) := by
      calc ∫ y : ℝ, (((M : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) /
            ((c : ℂ) + (y : ℂ) * I) ^ 2
          = (2 * Real.pi : ℂ) * (((2 * Real.pi : ℂ))⁻¹ *
              ∫ y : ℝ, (((M : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) /
                ((c : ℂ) + (y : ℂ) * I) ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
        _ = (2 * Real.pi : ℂ) * ((max 0 (Real.log ((M : ℝ) / (n : ℝ))) : ℝ) : ℂ) := by
            rw [hm2]
    rw [hm1', hm2']
    have hcancel : ((2 * Real.pi : ℂ))⁻¹ * (((Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))⁻¹ *
        ((2 * Real.pi : ℂ) * ((max 0 (Real.log (((M : ℝ) + 1) / (n : ℝ))) : ℝ) : ℂ) -
         (2 * Real.pi : ℂ) * ((max 0 (Real.log ((M : ℝ) / (n : ℝ))) : ℝ) : ℂ))) =
        ((Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))⁻¹ *
          (((max 0 (Real.log (((M : ℝ) + 1) / (n : ℝ))) : ℝ) : ℂ) -
           ((max 0 (Real.log ((M : ℝ) / (n : ℝ))) : ℝ) : ℂ)) := by
      calc ((2 * Real.pi : ℂ))⁻¹ * (((Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))⁻¹ *
              ((2 * Real.pi : ℂ) * ((max 0 (Real.log (((M : ℝ) + 1) / (n : ℝ))) : ℝ) : ℂ) -
               (2 * Real.pi : ℂ) * ((max 0 (Real.log ((M : ℝ) / (n : ℝ))) : ℝ) : ℂ)))
          = (((2 * Real.pi : ℂ))⁻¹ * (2 * Real.pi : ℂ)) *
              (((Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))⁻¹ *
                (((max 0 (Real.log (((M : ℝ) + 1) / (n : ℝ))) : ℝ) : ℂ) -
                 ((max 0 (Real.log ((M : ℝ) / (n : ℝ))) : ℝ) : ℂ))) := by ring
        _ = ((Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))⁻¹ *
              (((max 0 (Real.log (((M : ℝ) + 1) / (n : ℝ))) : ℝ) : ℂ) -
               ((max 0 (Real.log ((M : ℝ) / (n : ℝ))) : ℝ) : ℂ)) := by
            rw [inv_mul_cancel₀ hpi_ne, one_mul]
    rw [hcancel]
    by_cases hnM : n ≤ M
    · rw [ite_eq_left hnM]
      have hnM_real : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnM
      have hge1 : 1 ≤ (M : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr hnM_real
      have hge1' : 1 ≤ ((M : ℝ) + 1) / (n : ℝ) := (one_le_div hn_pos).mpr (by linarith)
      rw [max_eq_right (Real.log_nonneg hge1'), max_eq_right (Real.log_nonneg hge1),
        ← Complex.ofReal_sub, Real.log_div hM1_pos.ne' hn_pos.ne',
        Real.log_div hM_pos.ne' hn_pos.ne',
        show Real.log ((M : ℝ) + 1) - Real.log (n : ℝ) - (Real.log (M : ℝ) - Real.log (n : ℝ)) =
          Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) by ring,
        ← Real.log_div hM1_pos.ne' hM_pos.ne', inv_mul_cancel₀ hlog_ne]
    · rw [ite_eq_right hnM]
      have hMn_real : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ n)
      have hle1 : ((M : ℝ) + 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hMn_real
      have hle1' : (M : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      rw [max_eq_left (Real.log_nonpos (by positivity) hle1),
        max_eq_left (Real.log_nonpos (by positivity) hle1')]
      simp
  have hint_term : ∀ M : ℕ, 1 ≤ M →
      Integrable (fun y : ℝ ↦ (((((M : ℝ) + 1 : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) -
        (M : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)) /
        (((c : ℂ) + (y : ℂ) * I) ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))) *
        (n : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I))) := by
    intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hlog_pos := log_succ_div_pos hM
    let C₀ : ℝ := (((M : ℝ) + 1) ^ c + (M : ℝ) ^ c) * (n : ℝ) ^ (-c) /
      (Real.log (((M : ℝ) + 1) / (M : ℝ)) * min (c ^ 2) 1)
    have hbase : Integrable (fun y : ℝ ↦ C₀ / (1 + y ^ 2)) := by
      convert integrable_inv_one_add_sq.const_mul C₀ using 1; ext y; ring
    refine hbase.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · refine Continuous.aestronglyMeasurable (Continuous.mul (Continuous.div ?_ ?_ fun y ↦ ?_) ?_)
      · exact (Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr hM1_pos.ne'))).sub
          (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
      · fun_prop
      · intro h0
        rcases mul_eq_zero.mp h0 with h0' | h0'
        · have := congrArg Complex.re (sq_eq_zero_iff.mp h0')
          simp at this; linarith
        · exact Complex.ofReal_ne_zero.mpr hlog_pos.ne' h0'
      · exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    · set w : ℂ := (c : ℂ) + (y : ℂ) * I
      have hw_re : w.re = c := by simp [w]
      have hw_norm_sq : ‖w‖ ^ 2 = c ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, sq]
      have hnc : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
      rw [norm_mul, norm_div, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hlog_pos.le,
        hnc, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re, hw_re]
      have hnum : ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - ((M : ℝ) : ℂ) ^ w‖ ≤
          ((M : ℝ) + 1) ^ c + (M : ℝ) ^ c := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hM1_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hM_pos, hw_re]
      have hmin : 0 < min (c ^ 2) 1 := lt_min (sq_pos_of_pos hc) zero_lt_one
      have hden : (Real.log (((M : ℝ) + 1) / (M : ℝ)) * min (c ^ 2) 1) * (1 + y ^ 2) ≤
          ‖w‖ ^ 2 * Real.log (((M : ℝ) + 1) / (M : ℝ)) := by
        rw [hw_norm_sq]
        have hmin_le : min (c ^ 2) 1 * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
          nlinarith [min_le_left (c ^ 2) 1, min_le_right (c ^ 2) 1, sq_nonneg y]
        calc (Real.log (((M : ℝ) + 1) / (M : ℝ)) * min (c ^ 2) 1) * (1 + y ^ 2)
            = Real.log (((M : ℝ) + 1) / (M : ℝ)) * (min (c ^ 2) 1 * (1 + y ^ 2)) := by ring
          _ ≤ Real.log (((M : ℝ) + 1) / (M : ℝ)) * (c ^ 2 + y ^ 2) :=
              mul_le_mul_of_nonneg_left hmin_le hlog_pos.le
          _ = (c ^ 2 + y ^ 2) * Real.log (((M : ℝ) + 1) / (M : ℝ)) := by ring
      rw [div_mul_eq_mul_div]
      dsimp only [C₀]
      rw [div_div]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (by positivity))
        (by positivity) hden
  have hsub_int : ∫ y : ℝ, logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I) *
      (n : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ, (((((M₂ : ℝ) + 1 : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) -
        (M₂ : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)) /
        (((c : ℂ) + (y : ℂ) * I) ^ 2 * (Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) : ℂ))) *
        (n : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I))) -
      (∫ y : ℝ, (((((M₁ : ℝ) + 1 : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) -
        (M₁ : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)) /
        (((c : ℂ) + (y : ℂ) * I) ^ 2 * (Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) : ℂ))) *
        (n : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I))) := by
    rw [← integral_sub (hint_term M₂ hM₂) (hint_term M₁ hM₁)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    unfold logPerronKernel
    ring
  rw [hsub_int, mul_sub, hstep M₂ hM₂, hstep M₁ hM₁]
  split_ifs with h1 h2 h3 <;> norm_num <;> omega

end Papers.arxiv_2310_04544
