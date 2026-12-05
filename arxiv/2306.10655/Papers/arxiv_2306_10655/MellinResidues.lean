module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v4, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_10655.GammaProducts

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Vertical Integrability, Contour Shifting, and Residue Evaluation for `mbIntegral2`

Vertical integrability, contour shifting, and Cauchy residue evaluation for `mbIntegral2`
(`arXiv:2306.10655v4`, `2f1_products_v-4.tex`).

## Main declarations

- `integrable_mbIntegrand2_vertical`, `integrable_mbIntegrand2_vertical_of_lt`:
  vertical-line integrability of `mbIntegrand2 α γ x (c + y * I)` via exponential `exp (-π |y| / 2)`
  decay on vertical strips.
- `mbIntegral2_contour_shift`: Cauchy contour-shift invariance of `mbIntegral2` in the
  left half-plane `c < min ((1 - α)⁻¹) (1 - √α / ((1 - α) √γ))`.
- `mbIntegral2_eq_approxDensity2`: full Cauchy residue evaluation of `mbIntegral2 α γ c x`
  as `approxDensity2 α γ x` under the generic non-overlapping pole condition.

## Source correspondence

- `\label{density_approx}`, `\label{2ndApproxDensity}` (Proposition 5.1, Eq. (5.5)):
  `integrable_mbIntegrand2_vertical`, `mbIntegral2_eq_approxDensity2`.

## Formalization Notes

None for the formalized statements; the non-overlap and non-pole hypotheses tacit in Section 5
are made explicit.
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Complex Real Filter Set Topology MeasureTheory
open scoped Interval

/-! ### 1. Vertical Integrability and Uniform Strip Bounds for `mbIntegrand2` -/

section VerticalIntegrability

private lemma mbIntegrand2_eq_mul_inv (α γ x : ℝ) (t : ℂ) :
    let a : ℝ := (1 - α)⁻¹
    let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
    mbIntegrand2 α γ x t =
      (((1 - α) * x : ℝ) : ℂ) ^ (-(γ : ℂ) * t) *
        (Complex.Gamma ((a : ℂ) - t) * Complex.Gamma (1 + (b : ℂ) - t) *
          Complex.Gamma (1 - (b : ℂ) - t) * (Complex.Gamma (1 - t))⁻¹ ^ 2 *
          (Complex.Gamma (a : ℂ) * Complex.Gamma (1 + (b : ℂ)) *
            Complex.Gamma (1 - (b : ℂ)))⁻¹) := by
  intro a b
  rw [mbIntegrand2_def]
  dsimp only [a, b]
  rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, ← inv_pow]
  ring

private lemma norm_cpow_neg_gamma_vertical {u γ σ v : ℝ} (hu : 0 < u) :
    ‖((u : ℂ) ^ (-(γ : ℂ) * ((σ : ℂ) + (v : ℂ) * Complex.I)))‖ = u ^ (-γ * σ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  congr 1; simp

private lemma differentiableAt_mbIntegrand2 {α γ x : ℝ} (hα1 : α < 1) (hx : 0 < x) {t : ℂ}
    (hp1 : ∀ l : ℕ, t ≠ (l : ℂ) + (((1 - α)⁻¹ : ℝ) : ℂ))
    (hp2 : ∀ l : ℕ, t ≠ (l : ℂ) + 1 + ((Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ))
    (hp3 : ∀ l : ℕ, t ≠ (l : ℂ) + 1 - ((Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ)) :
    DifferentiableAt ℂ (mbIntegrand2 α γ x) t := by
  let a : ℝ := (1 - α)⁻¹
  let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  have hu_pos : 0 < (1 - α) * x := mul_pos (sub_pos.mpr hα1) hx
  have hu_ne : (((1 - α) * x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hfn : mbIntegrand2 α γ x = fun z : ℂ ↦
      Complex.exp (Complex.log (((1 - α) * x : ℝ) : ℂ) * (-(γ : ℂ) * z)) *
        (Complex.Gamma ((a : ℂ) - z) * Complex.Gamma (1 + (b : ℂ) - z) *
          Complex.Gamma (1 - (b : ℂ) - z) * (Complex.Gamma (1 - z))⁻¹ ^ 2 *
          (Complex.Gamma (a : ℂ) * Complex.Gamma (1 + (b : ℂ)) *
            Complex.Gamma (1 - (b : ℂ)))⁻¹) := by
    ext z; rw [mbIntegrand2_eq_mul_inv α γ x z, Complex.cpow_def_of_ne_zero hu_ne]
  rw [hfn]
  have hd_pow : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.exp (Complex.log (((1 - α) * x : ℝ) : ℂ) * (-(γ : ℂ) * z))) t :=
    (differentiableAt_const _ |>.mul (differentiableAt_const _ |>.mul differentiableAt_id)).cexp
  have hd_g1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((a : ℂ) - z)) t :=
    (Complex.differentiableAt_Gamma _ fun l hl ↦ hp1 l (by linear_combination -hl)).comp t
      (differentiableAt_const _ |>.sub differentiableAt_id)
  have hd_g2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + (b : ℂ) - z)) t :=
    (Complex.differentiableAt_Gamma _ fun l hl ↦ hp2 l (by linear_combination -hl)).comp t
      (differentiableAt_const _ |>.sub differentiableAt_id)
  have hd_g3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - (b : ℂ) - z)) t :=
    (Complex.differentiableAt_Gamma _ fun l hl ↦ hp3 l (by linear_combination -hl)).comp t
      (differentiableAt_const _ |>.sub differentiableAt_id)
  have hd_inv : DifferentiableAt ℂ (fun z : ℂ ↦ (Complex.Gamma (1 - z))⁻¹ ^ 2) t :=
    ((Complex.differentiable_one_div_Gamma (1 - t)).comp t
      (differentiableAt_const _ |>.sub differentiableAt_id)).pow 2
  exact hd_pow.mul ((((hd_g1.mul hd_g2).mul hd_g3).mul hd_inv).mul (differentiableAt_const _))

private lemma exists_mbIntegrand2_strip_bound {α γ x σ₀ σ₁ : ℝ} (hα1 : α < 1) (hx : 0 < x) :
    ∃ C > 0, ∃ P : ℝ, 0 ≤ P ∧ ∀ σ ∈ Icc σ₀ σ₁, ∀ v : ℝ, 1 ≤ |v| →
      ‖mbIntegrand2 α γ x ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        C * |v| ^ P * Real.exp (-Real.pi * |v| / 2) := by
  let a : ℝ := (1 - α)⁻¹
  let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  let u : ℝ := (1 - α) * x
  have hu : 0 < u := mul_pos (sub_pos.mpr hα1) hx
  let r₀ : ℝ := min (a - σ₁) (min (1 + b - σ₁) (min (1 - b - σ₁) (1 - σ₁)))
  let r₁ : ℝ := max (a - σ₀) (max (1 + b - σ₀) (max (1 - b - σ₀) (1 - σ₀)))
  obtain ⟨c₁, c₂, hc₁, hc₂, hstrip⟩ := Complex.exists_vertical_strip_Gamma_bounds r₀ r₁
  let M_u : ℝ := max (u ^ (-γ * σ₀)) (u ^ (-γ * σ₁))
  let K_den : ℝ :=
    ‖(Complex.Gamma (a : ℂ) * Complex.Gamma (1 + (b : ℂ)) * Complex.Gamma (1 - (b : ℂ)))⁻¹‖
  let P : ℝ := max 0 (a - σ₀ - 1 / 2)
  let C : ℝ := max 1 (M_u * (c₂ ^ 3 / c₁ ^ 2) * K_den)
  refine ⟨C, by positivity, P, le_max_left _ _, fun σ hσm v hv ↦ ?_⟩
  have h1v : 0 < |v| := by linarith
  have hv0 : v ≠ 0 := abs_pos.mp h1v
  rw [mbIntegrand2_eq_mul_inv]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv,
    show (((1 - α) * x : ℝ) : ℂ) = (u : ℂ) from rfl, norm_cpow_neg_gamma_vertical hu]
  have hu_le : u ^ (-γ * σ) ≤ M_u := by
    rcases le_total 0 γ with hγ | hγ
    · rcases le_total 1 u with hu1 | hu1
      · exact (Real.rpow_le_rpow_of_exponent_le hu1 (by nlinarith [hσm.1])).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by nlinarith [hσm.2])).trans
          (le_max_right _ _)
    · rcases le_total 1 u with hu1 | hu1
      · exact (Real.rpow_le_rpow_of_exponent_le hu1 (by nlinarith [hσm.2])).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by nlinarith [hσm.1])).trans
          (le_max_left _ _)
  have hG_hi (w : ℝ) (hw : w ∈ Icc r₀ r₁) :
      ‖Complex.Gamma ((w : ℂ) - (v : ℂ) * Complex.I)‖ ≤
        c₂ * |v| ^ (w - 1 / 2) * Real.exp (-Real.pi * |v| / 2) := by
    rw [Complex.norm_Gamma_sub_mul_I]; exact (hstrip w hw v hv).2
  have hG1 : ‖Complex.Gamma ((a : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I))‖ ≤
      c₂ * |v| ^ (a - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2) := by
    rw [show (a : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I) =
      ((a - σ : ℝ) : ℂ) - (v : ℂ) * Complex.I by push_cast; ring]
    exact hG_hi (a - σ) ⟨(min_le_left _ _).trans (by linarith [hσm.2]),
      (by linarith [hσm.1] : a - σ ≤ a - σ₀).trans (le_max_left _ _)⟩
  have hG2 : ‖Complex.Gamma (1 + (b : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I))‖ ≤
      c₂ * |v| ^ (1 + b - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2) := by
    rw [show 1 + (b : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I) =
      ((1 + b - σ : ℝ) : ℂ) - (v : ℂ) * Complex.I by push_cast; ring]
    exact hG_hi (1 + b - σ)
      ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [hσm.2])),
       (by linarith [hσm.1] : 1 + b - σ ≤ 1 + b - σ₀).trans
         ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hG3 : ‖Complex.Gamma (1 - (b : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I))‖ ≤
      c₂ * |v| ^ (1 - b - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2) := by
    rw [show 1 - (b : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I) =
      ((1 - b - σ : ℝ) : ℂ) - (v : ℂ) * Complex.I by push_cast; ring]
    exact hG_hi (1 - b - σ)
      ⟨(min_le_right _ _).trans ((min_le_right _ _).trans
         ((min_le_left _ _).trans (by linarith [hσm.2]))),
       (by linarith [hσm.1] : 1 - b - σ ≤ 1 - b - σ₀).trans
         ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hG4_lo : c₁ * |v| ^ (1 - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2) ≤
      ‖Complex.Gamma (1 - ((σ : ℂ) + (v : ℂ) * Complex.I))‖ := by
    rw [show 1 - ((σ : ℂ) + (v : ℂ) * Complex.I) =
      ((1 - σ : ℝ) : ℂ) - (v : ℂ) * Complex.I by push_cast; ring, Complex.norm_Gamma_sub_mul_I]
    exact (hstrip (1 - σ)
      ⟨(min_le_right _ _).trans ((min_le_right _ _).trans
         ((min_le_right _ _).trans (by linarith [hσm.2]))),
       (by linarith [hσm.1] : 1 - σ ≤ 1 - σ₀).trans
         ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩ v hv).1
  have hG4_pos : 0 < ‖Complex.Gamma (1 - ((σ : ℂ) + (v : ℂ) * Complex.I))‖ := by
    rw [show 1 - ((σ : ℂ) + (v : ℂ) * Complex.I) =
      ((1 - σ : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact norm_pos_iff.mpr (Complex.Gamma_add_mul_I_ne_zero (neg_ne_zero.mpr hv0))
  have hG4_inv : (‖Complex.Gamma (1 - ((σ : ℂ) + (v : ℂ) * Complex.I))‖)⁻¹ ^ 2 ≤
      (c₁ * |v| ^ (1 - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hG4_pos (by positivity)).mpr hG4_lo) 2
  have hexp_comb :
      (c₂ * |v| ^ (a - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₂ * |v| ^ (1 + b - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₂ * |v| ^ (1 - b - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₁ * |v| ^ (1 - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2))⁻¹ ^ 2 =
        (c₂ ^ 3 / c₁ ^ 2) * |v| ^ (a - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2) := by
    have hE1 : Real.exp (-Real.pi * |v| / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hV1 : |v| ^ (a - σ - 1 / 2) * |v| ^ (1 + b - σ - 1 / 2) * |v| ^ (1 - b - σ - 1 / 2) *
        (|v| ^ (1 - σ - 1 / 2))⁻¹ ^ 2 = |v| ^ (a - σ - 1 / 2) := by
      rw [← Real.rpow_add h1v, ← Real.rpow_add h1v, ← Real.rpow_neg h1v.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul h1v.le, ← Real.rpow_add h1v]
      congr 1; ring
    have hE_eq : Real.exp (-Real.pi * |v| / 2) * Real.exp (-Real.pi * |v| / 2) *
        Real.exp (-Real.pi * |v| / 2) * (Real.exp (-Real.pi * |v| / 2))⁻¹ ^ 2 =
        Real.exp (-Real.pi * |v| / 2) := by field_simp [hE1]
    rw [mul_inv, mul_inv, mul_pow, mul_pow]
    calc _ = (c₂ ^ 3 * (c₁⁻¹) ^ 2) *
          (|v| ^ (a - σ - 1 / 2) * |v| ^ (1 + b - σ - 1 / 2) * |v| ^ (1 - b - σ - 1 / 2) *
            (|v| ^ (1 - σ - 1 / 2))⁻¹ ^ 2) *
          (Real.exp (-Real.pi * |v| / 2) * Real.exp (-Real.pi * |v| / 2) *
            Real.exp (-Real.pi * |v| / 2) * (Real.exp (-Real.pi * |v| / 2))⁻¹ ^ 2) := by ring
      _ = (c₂ ^ 3 / c₁ ^ 2) * |v| ^ (a - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2) := by
          rw [hV1, hE_eq, inv_pow, div_eq_mul_inv (c₂ ^ 3)]
  have hv_pow : |v| ^ (a - σ - 1 / 2) ≤ |v| ^ P :=
    Real.rpow_le_rpow_of_exponent_le hv (le_trans (by linarith [hσm.1]) (le_max_right _ _))
  calc u ^ (-γ * σ) *
        (‖Complex.Gamma ((a : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I))‖ *
          ‖Complex.Gamma (1 + (b : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I))‖ *
          ‖Complex.Gamma (1 - (b : ℂ) - ((σ : ℂ) + (v : ℂ) * Complex.I))‖ *
          ‖Complex.Gamma (1 - ((σ : ℂ) + (v : ℂ) * Complex.I))‖⁻¹ ^ 2 * K_den)
      ≤ M_u * ((c₂ * |v| ^ (a - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₂ * |v| ^ (1 + b - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₂ * |v| ^ (1 - b - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₁ * |v| ^ (1 - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2))⁻¹ ^ 2 * K_den) := by
        gcongr
    _ = M_u * ((c₂ * |v| ^ (a - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₂ * |v| ^ (1 + b - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₂ * |v| ^ (1 - b - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2)) *
          (c₁ * |v| ^ (1 - σ - 1 / 2) * Real.exp (-Real.pi * |v| / 2))⁻¹ ^ 2) * K_den := by
        ring
    _ = (M_u * (c₂ ^ 3 / c₁ ^ 2) * K_den) * |v| ^ (a - σ - 1 / 2) *
          Real.exp (-Real.pi * |v| / 2) := by rw [hexp_comb]; ring
    _ ≤ C * |v| ^ P * Real.exp (-Real.pi * |v| / 2) := by gcongr; exact le_max_right _ _

private lemma integrable_rpow_abs_mul_exp_neg_mul {c P : ℝ} (hc : 0 < c) (hP : 0 ≤ P) :
    Integrable (fun v : ℝ ↦ |v| ^ P * Real.exp (-c * |v|)) := by
  have hIoi : IntegrableOn (fun v : ℝ ↦ v ^ P * Real.exp (-c * v)) (Ioi 0) := by
    have hG := Real.GammaIntegral_convergent (s := P + 1) (by linarith)
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ Real.exp (-t) * t ^ ((P + 1) - 1)) 0 hc).mpr
      (by simpa only [mul_zero] using hG)
    refine IntegrableOn.congr_fun (hcomp.const_mul (c ^ (-P))) (fun v hv ↦ ?_) measurableSet_Ioi
    have hv_pos : 0 < v := hv
    rw [show (P + 1) - 1 = P by ring, Real.mul_rpow hc.le hv_pos.le]
    calc c ^ (-P) * (Real.exp (-(c * v)) * (c ^ P * v ^ P))
        = (c ^ (-P) * c ^ P) * (v ^ P * Real.exp (-c * v)) := by ring_nf
      _ = v ^ P * Real.exp (-c * v) := by
          rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi.congr_fun (fun v hv ↦ by rw [abs_of_pos hv]) measurableSet_Ioi⟩
  have hpres := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0)
    (f := fun v : ℝ ↦ v ^ P * Real.exp (-c * v))
  rw [← hpres] at hIoi
  simp only [neg_preimage, neg_Ioi, neg_zero] at hIoi
  exact hIoi.congr_fun (fun v hv ↦ by simp only [Function.comp_apply, abs_of_neg hv])
    measurableSet_Iio

/-- Vertical-line integrability of `mbIntegrand2 α γ x (c + y * I)` for any `c` avoiding the
three pole sequences `l + a`, `l + 1 + b`, and `l + 1 - b` (`l : ℕ`). -/
theorem integrable_mbIntegrand2_vertical {α γ x c : ℝ} (hα1 : α < 1) (hx : 0 < x)
    (hc1 : ∀ l : ℕ, c ≠ (l : ℝ) + (1 - α)⁻¹)
    (hc2 : ∀ l : ℕ, c ≠ (l : ℝ) + 1 + Real.sqrt α / ((1 - α) * Real.sqrt γ))
    (hc3 : ∀ l : ℕ, c ≠ (l : ℝ) + 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) :
    Integrable (fun y : ℝ ↦ mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I)) := by
  have hre_of (y : ℝ) : ((c : ℂ) + (y : ℂ) * Complex.I).re = c := by simp
  have hcont : Continuous (fun y : ℝ ↦ mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro y
    refine (differentiableAt_mbIntegrand2 hα1 hx ?_ ?_ ?_).continuousAt.comp
      (by fun_prop : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I).continuousAt
    · intro l h; apply hc1 l; have hre := congrArg Complex.re h
      simp only [add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        natCast_re, ofReal_re] at hre
      linarith [hre_of y]
    · intro l h; apply hc2 l; have hre := congrArg Complex.re h
      simp only [add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        natCast_re, one_re, ofReal_re] at hre
      linarith [hre_of y]
    · intro l h; apply hc3 l; have hre := congrArg Complex.re h
      simp only [add_re, sub_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, natCast_re, one_re, ofReal_re] at hre
      linarith [hre_of y]
  obtain ⟨C, _, P, hP, hstrip⟩ := exists_mbIntegrand2_strip_bound (α := α) (γ := γ) (x := x)
    (σ₀ := c) (σ₁ := c) hα1 hx
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_isMaxOn
    (f := fun y : ℝ ↦ ‖mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I)‖)
    ⟨0, by norm_num⟩ hcont.norm.continuousOn
  let M₀ : ℝ := max 0 ‖mbIntegrand2 α γ x ((c : ℂ) + (y₀ : ℂ) * Complex.I)‖
  let bound : ℝ → ℝ := fun y ↦
    M₀ * Real.exp (Real.pi / 2) * Real.exp (-Real.pi * |y| / 2) +
      C * |y| ^ P * Real.exp (-Real.pi * |y| / 2)
  have hbound_int : Integrable bound := by
    have h0 := (integrable_rpow_abs_mul_exp_neg_mul (c := Real.pi / 2) (P := 0)
      (by positivity) le_rfl).const_mul (M₀ * Real.exp (Real.pi / 2))
    have hP_int := (integrable_rpow_abs_mul_exp_neg_mul (c := Real.pi / 2) (P := P)
      (by positivity) hP).const_mul C
    exact (h0.add hP_int).congr (Eventually.of_forall fun y ↦ by
      dsimp only [bound, Pi.add_apply]; simp only [Real.rpow_zero, one_mul]
      rw [show -(Real.pi / 2) * |y| = -Real.pi * |y| / 2 by ring]; ring)
  refine hbound_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rcases le_or_gt 1 |y| with hy | hy
  · have h1 := hstrip c (left_mem_Icc.mpr le_rfl) y hy
    have hnn : 0 ≤ M₀ * Real.exp (Real.pi / 2) * Real.exp (-Real.pi * |y| / 2) := by positivity
    dsimp only [bound]; linarith
  · have hle : ‖mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₀ :=
      (hy₀ (abs_le.mp hy.le)).trans (le_max_right _ _)
    have hexp_ge : 1 ≤ Real.exp (Real.pi / 2) * Real.exp (-Real.pi * |y| / 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [Real.pi_pos, hy.le]
    have h1 : ‖mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        M₀ * Real.exp (Real.pi / 2) * Real.exp (-Real.pi * |y| / 2) :=
      calc ‖mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ M₀ * 1 := by linarith
        _ ≤ M₀ * (Real.exp (Real.pi / 2) * Real.exp (-Real.pi * |y| / 2)) :=
            mul_le_mul_of_nonneg_left hexp_ge (le_max_left _ _)
        _ = _ := by ring
    have hnn : 0 ≤ C * |y| ^ P * Real.exp (-Real.pi * |y| / 2) := by positivity
    dsimp only [bound]; linarith

/-- Vertical-line integrability of `mbIntegrand2 α γ x (c + y * I)` for `α < 1`, `0 < x`,
and `c < min ((1 - α)⁻¹) (1 - √α / ((1 - α) √γ))`. -/
theorem integrable_mbIntegrand2_vertical_of_lt {α γ x c : ℝ} (hα1 : α < 1) (hx : 0 < x)
    (hc1 : c < (1 - α)⁻¹) (hc2 : c < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) :
    Integrable (fun y : ℝ ↦ mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I)) := by
  have hb_nn : 0 ≤ Real.sqrt α / ((1 - α) * Real.sqrt γ) :=
    div_nonneg (Real.sqrt_nonneg α) (mul_nonneg (sub_pos.mpr hα1).le (Real.sqrt_nonneg γ))
  refine integrable_mbIntegrand2_vertical hα1 hx ?_ ?_ ?_ <;>
    intro l h <;> linarith [Nat.cast_nonneg (α := ℝ) l]

private lemma tendsto_horizontal_edge_mbIntegrand2 {α γ x σ₀ σ₁ : ℝ} (hα1 : α < 1) (hx : 0 < x)
    (hσ : σ₀ ≤ σ₁) {s : ℝ} (hs0 : s ≠ 0) :
    Tendsto (fun T : ℝ ↦
        ∫ σ in σ₀..σ₁, mbIntegrand2 α γ x ((σ : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  obtain ⟨C, _, P, hP, hstrip⟩ := exists_mbIntegrand2_strip_bound (α := α) (γ := γ) (x := x)
    (σ₀ := σ₀) (σ₁ := σ₁) hα1 hx
  have hbound_lim : Tendsto (fun T : ℝ ↦
      (σ₁ - σ₀) * (C * (|s| * T) ^ P * Real.exp (-Real.pi * (|s| * T) / 2)))
      atTop (𝓝 0) := by
    have hst : Tendsto (fun T : ℝ ↦ |s| * T) atTop atTop :=
      tendsto_id.const_mul_atTop (abs_pos.mpr hs0)
    have hmul := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero P (Real.pi / 2)
      (by positivity)).comp hst).const_mul C).const_mul (σ₁ - σ₀)
    simpa only [mul_zero] using hmul.congr fun T ↦ by
      simp only [Function.comp_apply]; ring_nf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
  filter_upwards [eventually_ge_atTop (1 / |s|)] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hsT : 1 ≤ |s * T| := by
    rw [abs_mul, abs_of_pos hT_pos]; exact (div_le_iff₀' (abs_pos.mpr hs0)).mp hT
  have hnorm_le : ∀ σ ∈ uIoc σ₀ σ₁,
      ‖mbIntegrand2 α γ x ((σ : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (|s| * T) ^ P * Real.exp (-Real.pi * (|s| * T) / 2) := fun σ hσm ↦ by
    have hσm' : σ ∈ Icc σ₀ σ₁ := (uIcc_of_le hσ) ▸ uIoc_subset_uIcc hσm
    simpa only [abs_mul, abs_of_pos hT_pos] using hstrip σ hσm' (s * T) hsT
  have hlen := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun σ : ℝ ↦
      mbIntegrand2 α γ x ((σ : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I))
    (a := σ₀) (b := σ₁) hnorm_le
  rwa [abs_of_nonneg (sub_nonneg.mpr hσ), mul_comm _ (σ₁ - σ₀)] at hlen

/-- Contour-shift invariance of `mbIntegral2`: for `α < 1`, `0 < x`, and any two vertical lines
`c₁, c₂ < min ((1 - α)⁻¹) (1 - √α / ((1 - α) √γ))`, `mbIntegral2 α γ c₁ x = mbIntegral2 α γ c₂ x`.
-/
theorem mbIntegral2_contour_shift {α γ x c₁ c₂ : ℝ} (hα1 : α < 1) (hx : 0 < x)
    (hc₁1 : c₁ < (1 - α)⁻¹) (hc₁2 : c₁ < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ))
    (hc₂1 : c₂ < (1 - α)⁻¹) (hc₂2 : c₂ < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) :
    mbIntegral2 α γ c₁ x = mbIntegral2 α γ c₂ x := by
  have shift_le {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) (hd₁1 : d₁ < (1 - α)⁻¹)
      (hd₁2 : d₁ < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ))
      (hd₂1 : d₂ < (1 - α)⁻¹) (hd₂2 : d₂ < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) :
      mbIntegral2 α γ d₁ x = mbIntegral2 α γ d₂ x := by
    have hb_nn : 0 ≤ Real.sqrt α / ((1 - α) * Real.sqrt γ) :=
      div_nonneg (Real.sqrt_nonneg α) (mul_nonneg (sub_pos.mpr hα1).le (Real.sqrt_nonneg γ))
    have hrect (T : ℝ) :
        (∫ σ in d₁..d₂, mbIntegrand2 α γ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ σ in d₁..d₂, mbIntegrand2 α γ x ((σ : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-T)..T, mbIntegrand2 α γ x ((d₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I *
            (∫ y in (-T)..T, mbIntegrand2 α γ x ((d₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      have hdiff : DifferentiableOn ℂ (mbIntegrand2 α γ x) ([[d₁, d₂]] ×ℂ [[-T, T]]) :=
          fun t ht ↦ by
        have hre : t.re ≤ d₂ := by
          simp only [mem_reProdIm, uIcc_of_le hd, mem_Icc] at ht; exact ht.1.2
        refine (differentiableAt_mbIntegrand2 hα1 hx ?_ ?_ ?_).differentiableWithinAt <;>
          intro l h <;> have hre' := congrArg Complex.re h <;>
          simp only [add_re, sub_re, natCast_re, one_re, ofReal_re] at hre' <;>
          linarith [Nat.cast_nonneg (α := ℝ) l]
      have hcz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (mbIntegrand2 α γ x)
        ((d₁ : ℂ) - (T : ℂ) * Complex.I) ((d₂ : ℂ) + (T : ℂ) * Complex.I)
      simpa only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, sub_im, add_im, mul_im, zero_add, zero_sub, smul_eq_mul,
        Complex.ofReal_neg] using hcz (by simpa only [sub_re, add_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, sub_im, add_im, mul_im,
          zero_add, zero_sub] using hdiff)
    have hint1 := integrable_mbIntegrand2_vertical_of_lt hα1 hx hd₁1 hd₁2
    have hint2 := integrable_mbIntegrand2_vertical_of_lt hα1 hx hd₂1 hd₂2
    have hbot : Tendsto (fun T : ℝ ↦
        ∫ σ in d₁..d₂, mbIntegrand2 α γ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) :=
      (tendsto_horizontal_edge_mbIntegrand2 (α := α) (γ := γ) (x := x)
        hα1 hx hd (s := -1) (by norm_num)).congr fun T ↦ by rw [show (-1 : ℝ) * T = -T by ring]
    have htop : Tendsto (fun T : ℝ ↦
        ∫ σ in d₁..d₂, mbIntegrand2 α γ x ((σ : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0) :=
      (tendsto_horizontal_edge_mbIntegrand2 (α := α) (γ := γ) (x := x)
        hα1 hx hd (s := 1) one_ne_zero).congr fun T ↦ by rw [one_mul]
    have h1_lim : Tendsto (fun T : ℝ ↦
        Complex.I * ∫ y in (-T)..T, mbIntegrand2 α γ x ((d₁ : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.I * ∫ y : ℝ, mbIntegrand2 α γ x ((d₁ : ℂ) + (y : ℂ) * Complex.I))) :=
      (intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id).const_mul _
    have h2_lim : Tendsto (fun T : ℝ ↦
        Complex.I * ∫ y in (-T)..T, mbIntegrand2 α γ x ((d₂ : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.I * ∫ y : ℝ, mbIntegrand2 α γ x ((d₂ : ℂ) + (y : ℂ) * Complex.I))) :=
      (intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id).const_mul _
    have hlhs := ((hbot.sub htop).add h2_lim).sub h1_lim
    rw [sub_zero, zero_add] at hlhs
    have hzero_fn : (fun T : ℝ ↦
        ((∫ σ in d₁..d₂, mbIntegrand2 α γ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ σ in d₁..d₂, mbIntegrand2 α γ x ((σ : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-T)..T, mbIntegrand2 α γ x ((d₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-T)..T, mbIntegrand2 α γ x ((d₁ : ℂ) + (y : ℂ) * Complex.I)))) =
        fun _ ↦ 0 := funext hrect
    have heq := tendsto_nhds_unique hlhs (by rw [hzero_fn]; exact tendsto_const_nhds)
    rw [mbIntegral2_def, mbIntegral2_def, (sub_eq_zero.mp heq).symm]
  rcases le_total c₁ c₂ with h | h
  · exact shift_le h hc₁1 hc₁2 hc₂1 hc₂2
  · exact (shift_le h hc₂1 hc₂2 hc₁1 hc₁2).symm

end VerticalIntegrability

/-! ### 2. Right-Edge Estimate and Cauchy Residue Theorem (`mbIntegral2_eq_approxDensity2`) -/

section ResidueEvaluation

private lemma exists_good_frac_shift (a₁ a₂ a₃ : ℝ) :
    ∃ θ : ℝ, 1 / 8 ≤ θ ∧ θ ≤ 7 / 8 ∧ (∀ k : ℤ, 1 / 8 ≤ |θ - (k : ℝ)|) ∧
      (∀ k : ℤ, 1 / 8 ≤ |a₁ + (k : ℝ) - θ|) ∧
      (∀ k : ℤ, 1 / 8 ≤ |a₂ + (k : ℝ) - θ|) ∧
      (∀ k : ℤ, 1 / 8 ≤ |a₃ + (k : ℝ) - θ|) := by
  let idx : ℝ → Fin 4 := fun r ↦
    if r < 1 / 4 then 0 else if r < 1 / 2 then 1 else if r < 3 / 4 then 2 else 3
  let used : Finset (Fin 4) := {idx (Int.fract a₁), idx (Int.fract a₂), idx (Int.fract a₃)}
  have hcard : used.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_singleton _).le)))
  have hex : ∃ j : Fin 4, j ∉ used := by
    by_contra h; push Not at h
    have h4 := Finset.card_le_card (s := Finset.univ) fun j _ ↦ h j
    simp at h4; omega
  obtain ⟨j, hj⟩ := hex
  let θ : ℝ := (j.1 : ℝ) / 4 + 1 / 8
  have hj1 : 1 / 8 ≤ θ := by dsimp [θ]; linarith [(Nat.cast_nonneg (α := ℝ) j.1)]
  have hj2 : θ ≤ 7 / 8 := by
    have : (j.1 : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt j.2
    dsimp [θ]; linarith
  have hgap : ∀ r : ℝ, 0 ≤ r → r < 1 → idx r ≠ j → 1 / 8 ≤ |r - θ| := fun r hr0 hr1 hne ↦ by
    rcases j with ⟨k, hk⟩
    interval_cases k <;> dsimp [idx] at hne <;> dsimp [θ] <;> split_ifs at hne with h1 h2 h3
    all_goals first
      | exact absurd rfl hne
      | (rw [abs_of_nonneg (by linarith)]; linarith)
      | (rw [abs_of_nonpos (by linarith)]; linarith)
  have hdist_all (a : ℝ) (hne : idx (Int.fract a) ≠ j) (k : ℤ) : 1 / 8 ≤ |a + (k : ℝ) - θ| := by
    let m : ℤ := ⌊a⌋ + k
    have heq : a + (k : ℝ) - θ = (Int.fract a - θ) + (m : ℝ) := by
      have hfl := Int.floor_add_fract a; dsimp [m]; push_cast; linarith
    rw [heq]
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      rw [abs_of_nonpos (by linarith [Int.fract_lt_one a, hj1])]
      linarith [Int.fract_lt_one a, hj1]
    · rw [hm, Int.cast_zero, add_zero]
      exact hgap (Int.fract a) (Int.fract_nonneg a) (Int.fract_lt_one a) hne
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith [Int.fract_nonneg a, hj2])]
      linarith [Int.fract_nonneg a, hj2]
  have hk_int (k : ℤ) : 1 / 8 ≤ |θ - (k : ℝ)| := by
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonpos (by linarith)]; linarith
  refine ⟨θ, hj1, hj2, hk_int,
    hdist_all a₁ (fun h ↦ hj (by simp [used, h])),
    hdist_all a₂ (fun h ↦ hj (by simp [used, h])),
    hdist_all a₃ (fun h ↦ hj (by simp [used, h]))⟩

private lemma abs_sinh_eq (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with h | h
  · have hsinh : 0 ≤ Real.sinh x := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]
    rw [abs_of_nonneg h, abs_of_nonneg hsinh]
  · have hsinh : 0 ≤ Real.sinh (-x) := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -(-x) ≤ -x)]
    rw [abs_of_nonpos h, show Real.sinh x = -Real.sinh (-x) by rw [Real.sinh_neg, neg_neg],
      abs_neg, abs_of_nonneg hsinh]

private lemma norm_sin_sq_add_mul_I (x y : ℝ) :
    ‖Complex.sin ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 =
      Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
  rw [show (Complex.sin (x : ℂ) * Complex.cosh (y : ℂ) +
      Complex.cos (x : ℂ) * (Complex.sinh (y : ℂ) * Complex.I)) =
      ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * Complex.I by
      push_cast; rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cosh]; ring, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add]
  rw [show (Real.sin x * Real.cosh y) * (Real.sin x * Real.cosh y) +
      (Real.cos x * Real.sinh y) * (Real.cos x * Real.sinh y) =
      Real.sin x ^ 2 * Real.cosh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 by ring,
    Real.cosh_sq y]
  linear_combination Real.sinh y ^ 2 * Real.sin_sq_add_cos_sq x

private lemma norm_sin_pi_mul_le (ξ η : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ) * ((ξ : ℂ) + (η : ℂ) * Complex.I))‖ ≤
      Real.exp (Real.pi * |η|) := by
  rw [show (Real.pi : ℂ) * ((ξ : ℂ) + (η : ℂ) * Complex.I) =
    ((Real.pi * ξ : ℝ) : ℂ) + ((Real.pi * η : ℝ) : ℂ) * Complex.I by push_cast; ring]
  refine le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le ?_
  rw [norm_sin_sq_add_mul_I, ← Real.exp_nat_mul,
    show (2 : ℕ) * (Real.pi * |η|) = 2 * Real.pi * |η| by push_cast; ring]
  have hsin_sq : Real.sin (Real.pi * ξ) ^ 2 ≤ 1 := by
    simpa [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
  have hcosh : 1 + Real.sinh (Real.pi * η) ^ 2 = Real.cosh (Real.pi * η) ^ 2 := by
    rw [Real.cosh_sq]; ring
  have hcosh_le : Real.cosh (Real.pi * η) ≤ Real.exp (Real.pi * |η|) := by
    rw [Real.cosh_eq]
    rcases le_total 0 η with h | h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : -(Real.pi * η) ≤ Real.pi * η)]
    · rw [abs_of_nonpos h, mul_neg]
      linarith [Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : Real.pi * η ≤ -(Real.pi * η))]
  have hsq : Real.cosh (Real.pi * η) ^ 2 ≤ Real.exp (Real.pi * |η|) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hcosh_le 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.pi * |η|) = 2 * Real.pi * |η| by push_cast; ring]
    at hsq
  linarith

private lemma norm_sin_pi_mul_ge {ξ : ℝ} (hξ : ∀ k : ℤ, 1 / 8 ≤ |ξ - (k : ℝ)|) (η : ℝ) :
    1 / (4 * Real.exp Real.pi) * Real.exp (Real.pi * |η|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((ξ : ℂ) + (η : ℂ) * Complex.I))‖ := by
  rw [show (Real.pi : ℂ) * ((ξ : ℂ) + (η : ℂ) * Complex.I) =
    ((Real.pi * ξ : ℝ) : ℂ) + ((Real.pi * η : ℝ) : ℂ) * Complex.I by push_cast; ring]
  have hsq := norm_sin_sq_add_mul_I (Real.pi * ξ) (Real.pi * η)
  rcases le_or_gt 1 |η| with hη | hη
  · have hsinh : 1 / 4 * Real.exp (Real.pi * |η|) ≤ |Real.sinh (Real.pi * η)| := by
      rw [abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos, Real.sinh_eq,
        show Real.exp (-(Real.pi * |η|)) = Real.exp (-2 * Real.pi * |η|) * Real.exp (Real.pi * |η|)
          by rw [← Real.exp_add]; congr 1; ring]
      have hexp_le : Real.exp (-2 * Real.pi * |η|) ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : -2 * Real.pi * |η| ≤ -2 * Real.pi)).trans
          (by rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.exp_neg, one_div]
              exact inv_anti₀ two_pos
                (by linarith [Real.add_one_le_exp (2 * Real.pi), Real.two_le_pi]))
      nlinarith [Real.exp_pos (Real.pi * |η|)]
    have hle1 : |Real.sinh (Real.pi * η)| ≤
        ‖Complex.sin (((Real.pi * ξ : ℝ) : ℂ) + ((Real.pi * η : ℝ) : ℂ) * Complex.I)‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (by rw [sq_abs, hsq]; linarith [sq_nonneg (Real.sin (Real.pi * ξ))])
    have hcoeff : 1 / (4 * Real.exp Real.pi) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one
      (by norm_num) (by linarith [Real.one_le_exp Real.pi_pos.le])
    exact (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans (hsinh.trans hle1)
  · let r : ℝ := Int.fract ξ
    have hfl := Int.floor_add_fract ξ
    have hr0 : 0 ≤ r := Int.fract_nonneg ξ
    have hr1 : r < 1 := Int.fract_lt_one ξ
    have hr_lo : 1 / 8 ≤ r := by
      have h := hξ ⌊ξ⌋; rwa [show ξ - (⌊ξ⌋ : ℝ) = r from rfl, abs_of_nonneg hr0] at h
    have hr_hi : r ≤ 7 / 8 := by
      have h := hξ (⌊ξ⌋ + 1)
      rw [show ξ - ((⌊ξ⌋ + 1 : ℤ) : ℝ) = r - 1 by dsimp [r]; push_cast; linarith,
        abs_of_nonpos (by linarith)] at h
      linarith
    have hsin_abs : |Real.sin (Real.pi * ξ)| = Real.sin (Real.pi * r) := by
      have hξ_eq : Real.pi * ξ = Real.pi * r + (⌊ξ⌋ : ℤ) * Real.pi := by
        dsimp [r]; linear_combination -Real.pi * hfl
      rw [hξ_eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr0)
          (by nlinarith [Real.pi_pos]))]
    have hsin_ge : 1 / 4 ≤ |Real.sin (Real.pi * ξ)| := by
      rw [hsin_abs]
      rcases le_or_gt r (1 / 2) with hr_half | hr_half
      · calc (1 / 4 : ℝ) ≤ 2 / Real.pi * (Real.pi * r) := by
              rw [show 2 / Real.pi * (Real.pi * r) = 2 * r by (field_simp [Real.pi_ne_zero])]
              linarith
          _ ≤ Real.sin (Real.pi * r) :=
              Real.mul_le_sin (mul_nonneg Real.pi_pos.le hr0) (by nlinarith [Real.pi_pos])
      · rw [← Real.sin_pi_sub, show Real.pi - Real.pi * r = Real.pi * (1 - r) by ring]
        calc (1 / 4 : ℝ) ≤ 2 / Real.pi * (Real.pi * (1 - r)) := by
              rw [show 2 / Real.pi * (Real.pi * (1 - r)) = 2 * (1 - r) by
                (field_simp [Real.pi_ne_zero])]
              linarith
          _ ≤ Real.sin (Real.pi * (1 - r)) :=
              Real.mul_le_sin (mul_nonneg Real.pi_pos.le (by linarith)) (by nlinarith [Real.pi_pos])
    have hle1 : |Real.sin (Real.pi * ξ)| ≤
        ‖Complex.sin (((Real.pi * ξ : ℝ) : ℂ) + ((Real.pi * η : ℝ) : ℂ) * Complex.I)‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (by rw [sq_abs, hsq]; linarith [sq_nonneg (Real.sinh (Real.pi * η))])
    have hexp_le : Real.exp (Real.pi * |η|) ≤ Real.exp Real.pi :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc 1 / (4 * Real.exp Real.pi) * Real.exp (Real.pi * |η|)
        ≤ 1 / (4 * Real.exp Real.pi) * Real.exp Real.pi := by gcongr
      _ = 1 / 4 := by field_simp [(Real.exp_pos Real.pi).ne']
      _ ≤ |Real.sin (Real.pi * ξ)| := hsin_ge
      _ ≤ _ := hle1

private lemma norm_Gamma_right_line_ge {σ : ℝ} (hσ : 1 ≤ σ) (v : ℝ) :
    Real.sqrt (2 * Real.pi) * Real.exp (-2) * σ ^ (σ - 1 / 2) * Real.exp (-σ) *
        Real.exp (-Real.pi * |v| / 2) ≤
      ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ := by
  let s : ℂ := (σ : ℂ) + (v : ℂ) * Complex.I
  have hsre_eq : s.re = σ := by simp [s]
  have hs_re : 0 < s.re := by rw [hsre_eq]; linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; exact lt_irrefl _ hs_re
  have hs_arg_lt : |s.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re)
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith) hs0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hnorm_ge : σ ≤ ‖s‖ := hsre_eq ▸ Complex.re_le_norm s
  have h2_le : 2 / ‖s‖ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hlog_ge : Real.log σ ≤ Real.log ‖s‖ := Real.log_le_log (by linarith) hnorm_ge
  have him_arg : s.im * s.arg ≤ (Real.pi / 2) * |v| := by
    have him : s.im = v := by simp [s]
    rw [him]
    calc v * s.arg ≤ |v * s.arg| := le_abs_self _
      _ = |v| * |s.arg| := abs_mul v s.arg
      _ ≤ |v| * (Real.pi / 2) := mul_le_mul_of_nonneg_left hs_arg_lt.le (abs_nonneg _)
      _ = (Real.pi / 2) * |v| := mul_comm _ _
  have hst_lo := (abs_le.mp hst).1
  rw [hsre_eq] at hst_lo
  have hlog_g : (σ - 1 / 2) * Real.log σ - (Real.pi / 2) * |v| - σ +
      Real.log (2 * Real.pi) / 2 - 2 ≤ Real.log ‖Complex.Gamma s‖ := by
    have hmul : (σ - 1 / 2) * Real.log σ ≤ (σ - 1 / 2) * Real.log ‖s‖ :=
      mul_le_mul_of_nonneg_left hlog_ge (by linarith)
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_g
  have hgn : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero fun n hn ↦ by
    have hre := congrArg Complex.re hn
    rw [hsre_eq, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.exp_log hgn] at hexp
  have hrhs_eq :
      Real.exp ((σ - 1 / 2) * Real.log σ - (Real.pi / 2) * |v| - σ +
          Real.log (2 * Real.pi) / 2 - 2) =
        Real.sqrt (2 * Real.pi) * Real.exp (-2) * σ ^ (σ - 1 / 2) * Real.exp (-σ) *
          Real.exp (-Real.pi * |v| / 2) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < σ), Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi),
      show (σ - 1 / 2) * Real.log σ - (Real.pi / 2) * |v| - σ + Real.log (2 * Real.pi) / 2 - 2 =
        Real.log (2 * Real.pi) * (1 / 2) + (-2) + Real.log σ * (σ - 1 / 2) + (-σ) +
          (-Real.pi * |v| / 2) by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  rw [hrhs_eq] at hexp
  exact hexp

private lemma norm_mbIntegrand2_right_edge_pointwise {α γ x R C₁ C₂ : ℝ} (hα1 : α < 1) (hx : 0 < x)
    (hR1 : 1 ≤ R) (hRa : R + 1 - (1 - α)⁻¹ ≥ 1)
    (hR_int : ∀ k : ℤ, 1 / 8 ≤ |R - (k : ℝ)|)
    (hR_a : ∀ k : ℤ, 1 / 8 ≤ |((1 - α)⁻¹ - R) - (k : ℝ)|)
    (hR_bp : ∀ k : ℤ, 1 / 8 ≤ |(1 + Real.sqrt α / ((1 - α) * Real.sqrt γ) - R) - (k : ℝ)|)
    (hR_bm : ∀ k : ℤ, 1 / 8 ≤ |(1 - Real.sqrt α / ((1 - α) * Real.sqrt γ) - R) - (k : ℝ)|)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb1 : ∀ v : ℝ, ‖Complex.Gamma ((R : ℂ) + (v : ℂ) * Complex.I) /
        Complex.Gamma (((R : ℂ) + (v : ℂ) * Complex.I) +
          (-(Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ))‖ ≤
      C₁ * ‖(R : ℂ) + (v : ℂ) * Complex.I‖ ^ (Real.sqrt α / ((1 - α) * Real.sqrt γ)))
    (hb2 : ∀ v : ℝ, ‖Complex.Gamma ((R : ℂ) + (v : ℂ) * Complex.I) /
        Complex.Gamma (((R : ℂ) + (v : ℂ) * Complex.I) +
          ((Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ))‖ ≤
      C₂ * ‖(R : ℂ) + (v : ℂ) * Complex.I‖ ^ (-(Real.sqrt α / ((1 - α) * Real.sqrt γ))))
    (v : ℝ) :
    let a : ℝ := (1 - α)⁻¹
    let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
    let u : ℝ := (1 - α) * x
    let K_sin : ℝ := (4 * Real.exp Real.pi) ^ 3
    let K_den : ℝ :=
      ‖(Complex.Gamma (a : ℂ) * Complex.Gamma (1 + (b : ℂ)) * Complex.Gamma (1 - (b : ℂ)))⁻¹‖
    let K_gam : ℝ := C₁ * C₂ / (Real.sqrt (2 * Real.pi) * Real.exp (-2))
    ‖mbIntegrand2 α γ x ((R : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      Real.pi * K_sin * K_gam * K_den * u ^ (-γ * R) *
        (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) * Real.exp (R + 1 - a) *
        Real.exp (-Real.pi * |v| / 2) := by
  intro a b u K_sin K_den K_gam
  have hu : 0 < u := mul_pos (sub_pos.mpr hα1) hx
  set t : ℂ := (R : ℂ) + (v : ℂ) * Complex.I
  have ht_ne : t ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [t] at hre; linarith
  have hsin_ne_p (p : ℝ) (hp : ∀ k : ℤ, 1 / 8 ≤ |(p - R) - (k : ℝ)|) :
      Complex.sin ((Real.pi : ℂ) * ((p : ℂ) - t)) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hre := congrArg Complex.re hk
    have h1 : p - R = k := by
      simp only [t, mul_re, ofReal_re, sub_re, add_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, sub_im, add_im, mul_im, zero_add, zero_mul, intCast_re] at hre
      exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have := hp k
    rw [h1, sub_self, abs_zero] at this; linarith
  have hG_sin (p : ℝ) (hp : ∀ k : ℤ, 1 / 8 ≤ |(p - R) - (k : ℝ)|) :
      Complex.Gamma ((p : ℂ) - t) = (Real.pi : ℂ) /
        (Complex.sin ((Real.pi : ℂ) * ((p : ℂ) - t)) * Complex.Gamma (1 - ((p : ℂ) - t))) := by
    have h1mt_ne : Complex.Gamma (1 - ((p : ℂ) - t)) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
      have hre := congrArg Complex.re hn
      simp only [t, sub_re, one_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, neg_re, natCast_re] at hre
      have hre0 : 1 - (p - R) + (n : ℝ) = 0 := by linarith
      have := hp (1 + (n : ℤ))
      push_cast at this
      rw [show (p - R) - (1 + (n : ℝ)) = -(1 - (p - R) + (n : ℝ)) by ring, abs_neg, hre0,
        abs_zero] at this
      linarith
    have href := Complex.Gamma_mul_Gamma_one_sub ((p : ℂ) - t)
    rw [eq_div_iff (hsin_ne_p p hp)] at href
    rw [eq_div_iff (mul_ne_zero (hsin_ne_p p hp) h1mt_ne)]
    linear_combination href
  have hG1t_inv : (Complex.Gamma (1 - t))⁻¹ =
      Complex.sin ((Real.pi : ℂ) * (1 - t)) * Complex.Gamma t / (Real.pi : ℂ) := by
    have hR_1 : ∀ k : ℤ, 1 / 8 ≤ |(1 - R) - (k : ℝ)| := fun k ↦ by
      have := hR_int (1 - k)
      rw [show (1 - R) - (k : ℝ) = -(R - ((1 - k : ℤ) : ℝ)) by push_cast; ring, abs_neg]
      exact this
    have hsin1 := hsin_ne_p 1 hR_1
    simp only [Complex.ofReal_one] at hsin1
    have href := Complex.Gamma_mul_Gamma_one_sub (1 - t)
    rw [show 1 - (1 - t) = t by ring, eq_div_iff hsin1] at href
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hG1t_ne : Complex.Gamma (1 - t) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
      have hre := congrArg Complex.re hn
      simp only [t, sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_zero, add_zero, neg_re, natCast_re] at hre
      have hre0 : R - (1 + (n : ℝ)) = 0 := by linarith
      have := hR_int (1 + (n : ℤ))
      push_cast at this; rw [hre0, abs_zero] at this; linarith
    field_simp [hpi_ne, hG1t_ne]
    rw [show (1 - t) * (Real.pi : ℂ) = (Real.pi : ℂ) * (1 - t) by ring]
    linear_combination -href
  have hdecomp :
      Complex.Gamma ((a : ℂ) - t) * Complex.Gamma (1 + (b : ℂ) - t) *
          Complex.Gamma (1 - (b : ℂ) - t) * (Complex.Gamma (1 - t))⁻¹ ^ 2 =
        (Real.pi : ℂ) *
          (Complex.sin ((Real.pi : ℂ) * (1 - t)) ^ 2 /
            (Complex.sin ((Real.pi : ℂ) * ((a : ℂ) - t)) *
              Complex.sin ((Real.pi : ℂ) * (((1 + b : ℝ) : ℂ) - t)) *
              Complex.sin ((Real.pi : ℂ) * (((1 - b : ℝ) : ℂ) - t)))) *
          ((Complex.Gamma t / Complex.Gamma (t + (-(b : ℂ)))) *
            (Complex.Gamma t / Complex.Gamma (t + (b : ℂ))) *
            (Complex.Gamma ((((R + 1 - a : ℝ) : ℂ) + (v : ℂ) * Complex.I)))⁻¹) := by
    rw [hG_sin a hR_a, show 1 + (b : ℂ) - t = ((1 + b : ℝ) : ℂ) - t by push_cast; ring,
      hG_sin (1 + b) hR_bp,
      show 1 - (b : ℂ) - t = ((1 - b : ℝ) : ℂ) - t by push_cast; ring,
      hG_sin (1 - b) hR_bm, hG1t_inv]
    rw [show 1 - ((a : ℂ) - t) = ((R + 1 - a : ℝ) : ℂ) + (v : ℂ) * Complex.I by
        simp only [t]; push_cast; ring,
      show 1 - (((1 + b : ℝ) : ℂ) - t) = t + (-(b : ℂ)) by push_cast; ring,
      show 1 - (((1 - b : ℝ) : ℂ) - t) = t + (b : ℂ) by push_cast; ring]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hsin_top : ‖Complex.sin ((Real.pi : ℂ) * (1 - t))‖ ≤ Real.exp (Real.pi * |v|) := by
    rw [show (1 : ℂ) - t = ((1 - R : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I by
      simp only [t]; push_cast; ring]
    simpa [abs_neg] using norm_sin_pi_mul_le (1 - R) (-v)
  have hsin_p (p : ℝ) (hp : ∀ k : ℤ, 1 / 8 ≤ |(p - R) - (k : ℝ)|) :
      1 / (4 * Real.exp Real.pi) * Real.exp (Real.pi * |v|) ≤
        ‖Complex.sin ((Real.pi : ℂ) * ((p : ℂ) - t))‖ := by
    rw [show (p : ℂ) - t = ((p - R : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I by
      simp only [t]; push_cast; ring]
    simpa [abs_neg] using norm_sin_pi_mul_ge hp (-v)
  have hsin_ratio : ‖Complex.sin ((Real.pi : ℂ) * (1 - t)) ^ 2 /
      (Complex.sin ((Real.pi : ℂ) * ((a : ℂ) - t)) *
        Complex.sin ((Real.pi : ℂ) * (((1 + b : ℝ) : ℂ) - t)) *
        Complex.sin ((Real.pi : ℂ) * (((1 - b : ℝ) : ℂ) - t)))‖ ≤
      K_sin * Real.exp (-Real.pi * |v|) := by
    have hE_pos : 0 < Real.exp (Real.pi * |v|) := Real.exp_pos _
    have hbase_pos : 0 < 1 / (4 * Real.exp Real.pi) * Real.exp (Real.pi * |v|) := by positivity
    rw [norm_div, norm_pow, norm_mul, norm_mul]
    calc ‖Complex.sin ((Real.pi : ℂ) * (1 - t))‖ ^ 2 /
          (‖Complex.sin ((Real.pi : ℂ) * ((a : ℂ) - t))‖ *
            ‖Complex.sin ((Real.pi : ℂ) * (((1 + b : ℝ) : ℂ) - t))‖ *
            ‖Complex.sin ((Real.pi : ℂ) * (((1 - b : ℝ) : ℂ) - t))‖)
        ≤ Real.exp (Real.pi * |v|) ^ 2 /
            ((1 / (4 * Real.exp Real.pi) * Real.exp (Real.pi * |v|)) *
              (1 / (4 * Real.exp Real.pi) * Real.exp (Real.pi * |v|)) *
              (1 / (4 * Real.exp Real.pi) * Real.exp (Real.pi * |v|))) := by
          gcongr
          · exact hsin_p a hR_a
          · exact hsin_p (1 + b) hR_bp
          · exact hsin_p (1 - b) hR_bm
      _ = K_sin * Real.exp (-Real.pi * |v|) := by
          dsimp [K_sin]; rw [neg_mul, Real.exp_neg]; field_simp [hE_pos.ne']
  have hG_prod : ‖(Complex.Gamma t / Complex.Gamma (t + (-(b : ℂ)))) *
      (Complex.Gamma t / Complex.Gamma (t + (b : ℂ)))‖ ≤ C₁ * C₂ := by
    rw [norm_mul]
    have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
    calc ‖Complex.Gamma t / Complex.Gamma (t + (-(b : ℂ)))‖ *
          ‖Complex.Gamma t / Complex.Gamma (t + (b : ℂ))‖
        ≤ (C₁ * ‖t‖ ^ b) * (C₂ * ‖t‖ ^ (-b)) := mul_le_mul (hb1 v) (hb2 v) (norm_nonneg _)
            (by positivity)
      _ = C₁ * C₂ * (‖t‖ ^ b * ‖t‖ ^ (-b)) := by ring
      _ = C₁ * C₂ := by rw [← Real.rpow_add htn, add_neg_cancel, Real.rpow_zero, mul_one]
  have hG_inv : ‖(Complex.Gamma (((R + 1 - a : ℝ) : ℂ) + (v : ℂ) * Complex.I))⁻¹‖ ≤
      (Real.sqrt (2 * Real.pi) * Real.exp (-2))⁻¹ *
        (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) * Real.exp (R + 1 - a) *
        Real.exp (Real.pi * |v| / 2) := by
    set σ : ℝ := R + 1 - a
    have hge := norm_Gamma_right_line_ge (σ := σ) hRa v
    have hlo_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (-2) * σ ^ (σ - 1 / 2) *
        Real.exp (-σ) * Real.exp (-Real.pi * |v| / 2) := by positivity
    rw [norm_inv]
    refine ((inv_le_inv₀ (lt_of_lt_of_le hlo_pos hge) hlo_pos).mpr hge).trans_eq ?_
    rw [mul_inv, mul_inv, mul_inv, mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ σ),
      ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_neg,
      show -(σ - 1 / 2) = 1 / 2 - σ by ring,
      show -(-σ) = σ by ring,
      show -(-Real.pi * |v| / 2) = Real.pi * |v| / 2 by ring]
  rw [mbIntegrand2_eq_mul_inv]
  change ‖((u : ℂ) ^ (-(γ : ℂ) * t)) *
      ((Complex.Gamma ((a : ℂ) - t) * Complex.Gamma (1 + (b : ℂ) - t) *
        Complex.Gamma (1 - (b : ℂ) - t) * (Complex.Gamma (1 - t))⁻¹ ^ 2) *
        (Complex.Gamma (a : ℂ) * Complex.Gamma (1 + (b : ℂ)) * Complex.Gamma (1 - (b : ℂ)))⁻¹)‖ ≤ _
  rw [norm_mul, norm_mul, norm_cpow_neg_gamma_vertical hu, hdecomp, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc u ^ (-γ * R) * (Real.pi * ‖Complex.sin _ ^ 2 / _‖ *
        ‖(Complex.Gamma t / Complex.Gamma (t + (-(b : ℂ)))) *
          (Complex.Gamma t / Complex.Gamma (t + (b : ℂ))) *
          (Complex.Gamma (((R + 1 - a : ℝ) : ℂ) + (v : ℂ) * Complex.I))⁻¹‖ * K_den)
      ≤ u ^ (-γ * R) * (Real.pi * (K_sin * Real.exp (-Real.pi * |v|)) *
          ((C₁ * C₂) * ((Real.sqrt (2 * Real.pi) * Real.exp (-2))⁻¹ *
            (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) * Real.exp (R + 1 - a) *
            Real.exp (Real.pi * |v| / 2))) * K_den) := by
        gcongr; rw [norm_mul]; exact mul_le_mul hG_prod hG_inv (norm_nonneg _) (by positivity)
    _ = Real.pi * K_sin * K_gam * K_den * u ^ (-γ * R) *
          (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) * Real.exp (R + 1 - a) *
          Real.exp (-Real.pi * |v| / 2) := by
        dsimp [K_gam]
        have hE : Real.exp (-Real.pi * |v|) * Real.exp (Real.pi * |v| / 2) =
            Real.exp (-Real.pi * |v| / 2) := by rw [← Real.exp_add]; congr 1; ring
        rw [div_eq_mul_inv (C₁ * C₂)]
        calc _ = Real.pi * K_sin * (C₁ * C₂ * (Real.sqrt (2 * Real.pi) * Real.exp (-2))⁻¹) *
                K_den * u ^ (-γ * R) * (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) *
                Real.exp (R + 1 - a) *
                (Real.exp (-Real.pi * |v|) * Real.exp (Real.pi * |v| / 2)) := by ring
          _ = _ := by rw [hE]

private lemma tendsto_mbIntegral2_right_edge {α γ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) (hx : 0 < x) :
    ∃ θ : ℝ, 1 / 8 ≤ θ ∧ θ ≤ 7 / 8 ∧
      (∀ k : ℤ, 1 / 8 ≤ |θ - (k : ℝ)|) ∧
      (∀ k : ℤ, 1 / 8 ≤ |(1 - α)⁻¹ + (k : ℝ) - θ|) ∧
      (∀ k : ℤ, 1 / 8 ≤ |(1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) + (k : ℝ) - θ|) ∧
      (∀ k : ℤ, 1 / 8 ≤ |(1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) + (k : ℝ) - θ|) ∧
      Tendsto (fun N : ℕ ↦ mbIntegral2 α γ ((N : ℝ) + θ) x) atTop (𝓝 0) := by
  let a : ℝ := (1 - α)⁻¹
  let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  let u : ℝ := (1 - α) * x
  have hu : 0 < u := mul_pos (sub_pos.mpr hα1) hx
  obtain ⟨θ, hθ1, hθ2, hθ_int, hθ_a, hθ_bp, hθ_bm⟩ := exists_good_frac_shift a (1 + b) (1 - b)
  refine ⟨θ, hθ1, hθ2, hθ_int, hθ_a, hθ_bp, hθ_bm, ?_⟩
  obtain ⟨R₁, _, C₁, hC₁, hGR₁⟩ := Complex.exists_norm_Gamma_add_div_Gamma_add_le
    (δ := Real.pi / 2) (by positivity) (half_lt_self Real.pi_pos) 0 (-(b : ℂ))
  obtain ⟨R₂, _, C₂, hC₂, hGR₂⟩ := Complex.exists_norm_Gamma_add_div_Gamma_add_le
    (δ := Real.pi / 2) (by positivity) (half_lt_self Real.pi_pos) 0 (b : ℂ)
  let K_sin : ℝ := (4 * Real.exp Real.pi) ^ 3
  let K_den : ℝ :=
    ‖(Complex.Gamma (a : ℂ) * Complex.Gamma (1 + (b : ℂ)) * Complex.Gamma (1 - (b : ℂ)))⁻¹‖
  let K_gam : ℝ := C₁ * C₂ / (Real.sqrt (2 * Real.pi) * Real.exp (-2))
  let I_v : ℝ := ∫ v : ℝ, Real.exp (-Real.pi * |v| / 2)
  let C_tot : ℝ := (γ / (2 * Real.pi * x)) * (Real.pi * K_sin * K_gam * K_den * I_v)
  have hI_v_int : Integrable (fun v : ℝ ↦ Real.exp (-Real.pi * |v| / 2)) := by
    simpa [Real.rpow_zero, one_mul,
      show ∀ v : ℝ, -(Real.pi / 2) * |v| = -Real.pi * |v| / 2 from fun v ↦ by ring] using
      integrable_rpow_abs_mul_exp_neg_mul (c := Real.pi / 2) (P := 0) (by positivity) le_rfl
  have hI_v_nn : 0 ≤ I_v := integral_nonneg fun v ↦ (Real.exp_pos _).le
  let R₀ : ℝ := max (max R₁ R₂) (max a (max (1 + b) (max (1 - b) 1))) + 2
  have htail_lim : Tendsto (fun N : ℕ ↦
      C_tot * u ^ (-γ * ((N : ℝ) + θ)) *
        ((N : ℝ) + θ + 1 - a) ^ (1 / 2 - ((N : ℝ) + θ + 1 - a)) *
        Real.exp ((N : ℝ) + θ + 1 - a)) atTop (𝓝 0) := by
    let K_u : ℝ := |γ * Real.log u| + 1
    have hshift : Tendsto (fun N : ℕ ↦ (N : ℝ) + θ + 1 - a) atTop atTop := by
      simpa only [add_sub_assoc, add_assoc] using
        tendsto_atTop_add_const_right atTop (θ + 1 - a) tendsto_natCast_atTop_atTop
    have hlog_tend : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + θ + 1 - a)) atTop atTop :=
      Real.tendsto_log_atTop.comp hshift
    have hexp_lim : Tendsto (fun N : ℕ ↦ C_tot * Real.exp (-(((N : ℝ) + θ + 1 - a))) *
        Real.exp ((a - 1) * |γ * Real.log u|)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hshift)).const_mul
        C_tot).mul_const (Real.exp ((a - 1) * |γ * Real.log u|))
    refine squeeze_zero_norm' ?_ hexp_lim
    filter_upwards [eventually_ge_atTop (⌈R₀ + 1⌉₊),
      hlog_tend.eventually_ge_atTop (K_u + 3 / 2)] with N hN hlogN
    have hRN : R₀ ≤ (N : ℝ) + θ := by
      have hN' : R₀ + 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
      linarith
    set σ : ℝ := (N : ℝ) + θ + 1 - a
    have ha_le : a ≤ R₀ - 2 := by
      linarith [le_max_left a (max (1 + b) (max (1 - b) 1)),
        le_max_right (max R₁ R₂) (max a (max (1 + b) (max (1 - b) 1)))]
    have hσ2 : 2 ≤ σ := by dsimp [σ]; linarith
    have hu_exp : u ^ (-γ * ((N : ℝ) + θ)) = Real.exp (-γ * Real.log u * ((N : ℝ) + θ)) := by
      rw [Real.rpow_def_of_pos hu]; ring_nf
    have hσ_rpow : σ ^ (1 / 2 - σ) = Real.exp ((1 / 2 - σ) * Real.log σ) := by
      rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
    have harg_le : -γ * Real.log u * ((N : ℝ) + θ) + (1 / 2 - σ) * Real.log σ + σ ≤
        -σ + (a - 1) * |γ * Real.log u| := by
      have ha1 : 0 ≤ a - 1 := by
        have := (one_le_inv₀ (sub_pos.mpr hα1)).mpr (by linarith); linarith
      have hu_bd : -γ * Real.log u * ((N : ℝ) + θ) ≤
          |γ * Real.log u| * σ + (a - 1) * |γ * Real.log u| := by
        have h1 : -(γ * Real.log u) * σ ≤ |γ * Real.log u| * σ :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) (by linarith)
        have h2 : -(γ * Real.log u) * (a - 1) ≤ |γ * Real.log u| * (a - 1) :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) ha1
        rw [show (N : ℝ) + θ = σ + (a - 1) by dsimp [σ]; ring]; linarith
      have hlog_le : Real.log σ ≤ σ :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hmain : (1 / 2) * Real.log σ + σ * (K_u - Real.log σ) ≤ -σ := by
        have h1 : (1 / 2) * Real.log σ ≤ (1 / 2) * σ := by linarith
        have h2 : σ * (K_u + 1 / 2 - Real.log σ) ≤ σ * (-1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      dsimp [K_u] at hmain; linarith
    have hval_eq : C_tot * u ^ (-γ * ((N : ℝ) + θ)) * σ ^ (1 / 2 - σ) * Real.exp σ =
        C_tot * Real.exp (-γ * Real.log u * ((N : ℝ) + θ) + (1 / 2 - σ) * Real.log σ + σ) := by
      rw [hu_exp, hσ_rpow, Real.exp_add, Real.exp_add]; ring
    rw [hval_eq, Real.norm_of_nonneg (by positivity)]
    have hexp_le := (Real.exp_le_exp.mpr harg_le).trans_eq (Real.exp_add _ _)
    calc C_tot * Real.exp (-γ * Real.log u * ((N : ℝ) + θ) + (1 / 2 - σ) * Real.log σ + σ)
        ≤ C_tot * (Real.exp (-σ) * Real.exp ((a - 1) * |γ * Real.log u|)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = C_tot * Real.exp (-σ) * Real.exp ((a - 1) * |γ * Real.log u|) := by ring
  refine squeeze_zero_norm' ?_ htail_lim
  filter_upwards [eventually_ge_atTop (⌈R₀⌉₊)] with N hN
  set R : ℝ := (N : ℝ) + θ
  have hR_ge : R₀ ≤ R := by
    have : R₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    dsimp [R]; linarith
  have hR1 : 1 ≤ R := by
    linarith [le_max_right (1 - b) 1, le_max_right (1 + b) (max (1 - b) 1),
      le_max_right a (max (1 + b) (max (1 - b) 1)),
      le_max_right (max R₁ R₂) (max a (max (1 + b) (max (1 - b) 1)))]
  have hRa : 1 ≤ R + 1 - a := by
    linarith [le_max_left a (max (1 + b) (max (1 - b) 1)),
      le_max_right (max R₁ R₂) (max a (max (1 + b) (max (1 - b) 1)))]
  have hR_R₁ : R₁ ≤ R := by
    linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) (max a (max (1 + b) (max (1 - b) 1)))]
  have hR_R₂ : R₂ ≤ R := by
    linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) (max a (max (1 + b) (max (1 - b) 1)))]
  have hR_dist_int : ∀ k : ℤ, 1 / 8 ≤ |R - (k : ℝ)| := fun k ↦ by
    rw [show R - (k : ℝ) = θ - ((k - (N : ℤ) : ℤ) : ℝ) by dsimp [R]; push_cast; ring]
    exact hθ_int (k - (N : ℤ))
  have hR_dist_p (p : ℝ) (hp : ∀ k : ℤ, 1 / 8 ≤ |p + (k : ℝ) - θ|) (k : ℤ) :
      1 / 8 ≤ |(p - R) - (k : ℝ)| := by
    rw [show (p - R) - (k : ℝ) = p + ((-(N : ℤ) - k : ℤ) : ℝ) - θ by dsimp [R]; push_cast; ring]
    exact hp (-(N : ℤ) - k)
  have hR_a := hR_dist_p a hθ_a
  have hR_bp := hR_dist_p (1 + b) hθ_bp
  have hR_bm := hR_dist_p (1 - b) hθ_bm
  have hb_all (w Rw Cw : ℝ) (hRw : Rw ≤ R)
      (hGR : ∀ s : ℂ, |s.arg| ≤ Real.pi - Real.pi / 2 → Rw ≤ ‖s‖ →
        ‖Complex.Gamma (s + 0) / Complex.Gamma (s + (w : ℂ))‖ ≤
          Cw * ‖s‖ ^ ((0 : ℂ).re - (w : ℂ).re)) (v : ℝ) :
      ‖Complex.Gamma ((R : ℂ) + (v : ℂ) * Complex.I) /
        Complex.Gamma (((R : ℂ) + (v : ℂ) * Complex.I) + (w : ℂ))‖ ≤
        Cw * ‖(R : ℂ) + (v : ℂ) * Complex.I‖ ^ (-w) := by
    set t : ℂ := (R : ℂ) + (v : ℂ) * Complex.I
    have hre : 0 < t.re := by simp [t]; linarith
    have hre_eq : t.re = R := by simp [t]
    simpa [t] using hGR t
      (le_of_lt (by linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)]))
      (hRw.trans (hre_eq ▸ Complex.re_le_norm t))
  have hb1 : ∀ v : ℝ, ‖Complex.Gamma ((R : ℂ) + (v : ℂ) * Complex.I) /
      Complex.Gamma (((R : ℂ) + (v : ℂ) * Complex.I) + (-(b : ℂ)))‖ ≤
      C₁ * ‖(R : ℂ) + (v : ℂ) * Complex.I‖ ^ b := by
    simpa using hb_all (-b) R₁ C₁ hR_R₁ (by simpa using hGR₁)
  have hb2 : ∀ v : ℝ, ‖Complex.Gamma ((R : ℂ) + (v : ℂ) * Complex.I) /
      Complex.Gamma (((R : ℂ) + (v : ℂ) * Complex.I) + (b : ℂ))‖ ≤
      C₂ * ‖(R : ℂ) + (v : ℂ) * Complex.I‖ ^ (-b) := hb_all b R₂ C₂ hR_R₂ hGR₂
  have hpt : ∀ v : ℝ, ‖mbIntegrand2 α γ x ((R : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (Real.pi * K_sin * K_gam * K_den * u ^ (-γ * R) *
        (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) * Real.exp (R + 1 - a)) *
        Real.exp (-Real.pi * |v| / 2) := fun v ↦ by
    dsimp only [a, b, u, K_sin, K_den, K_gam]
    simpa only [mul_assoc] using
      norm_mbIntegrand2_right_edge_pointwise hα1 hx hR1 hRa hR_dist_int hR_a hR_bp hR_bm
        hC₁.le hC₂.le hb1 hb2 v
  have hint_norm : ‖∫ v : ℝ, mbIntegrand2 α γ x ((R : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (Real.pi * K_sin * K_gam * K_den * u ^ (-γ * R) *
        (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) * Real.exp (R + 1 - a)) * I_v :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hI_v_int.const_mul _) (Eventually.of_forall hpt)).trans_eq (integral_const_mul _ _))
  have hpref : ‖((γ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) * Complex.I‖ =
      γ / (2 * Real.pi * x) := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hγ.le, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg hx.le]
  rw [mbIntegral2_def, ← mul_assoc, norm_mul, hpref]
  calc γ / (2 * Real.pi * x) * ‖∫ v : ℝ, mbIntegrand2 α γ x ((R : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ γ / (2 * Real.pi * x) * ((Real.pi * K_sin * K_gam * K_den * u ^ (-γ * R) *
          (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) * Real.exp (R + 1 - a)) * I_v) := by gcongr
    _ = C_tot * u ^ (-γ * R) * (R + 1 - a) ^ (1 / 2 - (R + 1 - a)) * Real.exp (R + 1 - a) := by
        dsimp [C_tot]; ring

private lemma summable_residue2_core {C₀ u γ p w₁ w₂ w₃ : ℝ} (hu : 0 < u)
    (hw₁ : ∀ k : ℤ, w₁ ≠ (k : ℝ)) (hw₂ : ∀ k : ℤ, w₂ ≠ (k : ℝ))
    (hw₃ : (∀ k : ℤ, w₃ ≠ (k : ℝ)) ∨ (∃ n : ℕ, w₃ = -(n : ℝ))) :
    Summable fun l : ℕ ↦ C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) *
      (u ^ (-γ * ((l : ℝ) + p)) * (Real.Gamma (w₁ - (l : ℝ)) * Real.Gamma (w₂ - (l : ℝ)) /
        Real.Gamma (w₃ - (l : ℝ)) ^ 2)) := by
  rcases hw₃ with hw₃_nonint | ⟨n, rfl⟩
  · have hratio_lim : Tendsto (fun l : ℕ ↦
        ‖(-u ^ (-γ) / ((l : ℝ) + 1)) *
          ((w₃ - (l : ℝ) - 1) ^ 2 / ((w₁ - (l : ℝ) - 1) * (w₂ - (l : ℝ) - 1)))‖)
        atTop (𝓝 0) := by
      have hlin (w : ℝ) : Tendsto (fun l : ℕ ↦ (w - (l : ℝ) - 1) / (l : ℝ)) atTop (𝓝 (-1)) := by
        have h1 : Tendsto (fun l : ℕ ↦ w / (l : ℝ) - 1 - 1 / (l : ℝ)) atTop (𝓝 (0 - 1 - 0)) :=
          ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub
            tendsto_const_nhds).sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [show (0 - 1 - 0 : ℝ) = -1 by norm_num] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with l hl
        field_simp [(Nat.cast_ne_zero.mpr (by omega) : (l : ℝ) ≠ 0)]
      have hq : Tendsto (fun l : ℕ ↦ ((w₃ - (l : ℝ) - 1) / (l : ℝ)) ^ 2 /
          (((w₁ - (l : ℝ) - 1) / (l : ℝ)) * ((w₂ - (l : ℝ) - 1) / (l : ℝ))))
          atTop (𝓝 ((-1) ^ 2 / ((-1) * (-1)))) :=
        ((hlin w₃).pow 2).div ((hlin w₁).mul (hlin w₂)) (by norm_num)
      have hp1 : Tendsto (fun l : ℕ ↦ -u ^ (-γ) / ((l : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul := (hp1.mul hq).norm
      simp only [norm_zero, zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with l hl
      congr 1; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (l : ℝ) ≠ 0)]
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [hratio_lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with l hl
    have hne (w : ℝ) (hw : ∀ k : ℤ, w ≠ (k : ℝ)) : w - (l : ℝ) - 1 ≠ 0 := fun h ↦
      hw ((l : ℤ) + 1) (by push_cast; linarith)
    have hrec (w : ℝ) (hw : ∀ k : ℤ, w ≠ (k : ℝ)) :
        Real.Gamma (w - ((l + 1 : ℕ) : ℝ)) = Real.Gamma (w - (l : ℝ)) / (w - (l : ℝ) - 1) := by
      have h0 : w - ((l + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦
        hne w hw (by push_cast at h; linear_combination h)
      have hstep := Real.Gamma_add_one h0
      rw [show w - ((l + 1 : ℕ) : ℝ) + 1 = w - (l : ℝ) by push_cast; ring] at hstep
      exact (eq_div_iff (hne w hw)).mpr (by rw [hstep]; push_cast; ring)
    have hpow : u ^ (-γ * (((l + 1 : ℕ) : ℝ) + p)) = u ^ (-γ) * u ^ (-γ * ((l : ℝ) + p)) := by
      rw [show -γ * (((l + 1 : ℕ) : ℝ) + p) = -γ + (-γ * ((l : ℝ) + p)) by push_cast; ring,
        Real.rpow_add hu]
    have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    have hfac : (((l + 1).factorial : ℝ)) = ((l : ℝ) + 1) * (l.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have heq_term :
        C₀ * ((-1 : ℝ) ^ (l + 1) / ((l + 1).factorial : ℝ)) *
            (u ^ (-γ * (((l + 1 : ℕ) : ℝ) + p)) *
              (Real.Gamma (w₁ - ((l + 1 : ℕ) : ℝ)) * Real.Gamma (w₂ - ((l + 1 : ℕ) : ℝ)) /
                Real.Gamma (w₃ - ((l + 1 : ℕ) : ℝ)) ^ 2)) =
          ((-u ^ (-γ) / ((l : ℝ) + 1)) *
            ((w₃ - (l : ℝ) - 1) ^ 2 / ((w₁ - (l : ℝ) - 1) * (w₂ - (l : ℝ) - 1)))) *
          (C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) *
            (u ^ (-γ * ((l : ℝ) + p)) *
              (Real.Gamma (w₁ - (l : ℝ)) * Real.Gamma (w₂ - (l : ℝ)) /
                Real.Gamma (w₃ - (l : ℝ)) ^ 2))) := by
      rw [hrec w₁ hw₁, hrec w₂ hw₂, hrec w₃ hw₃_nonint, hpow, hfac, pow_succ]
      field_simp [hne w₁ hw₁, hne w₂ hw₂, hne w₃ hw₃_nonint, hl1,
        (Nat.cast_ne_zero.mpr l.factorial_ne_zero : (l.factorial : ℝ) ≠ 0)]
    rw [heq_term, norm_mul]
    exact mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)
  · have hzero : ∀ l : ℕ, C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (u ^ (-γ * ((l : ℝ) + p)) *
        (Real.Gamma (w₁ - (l : ℝ)) * Real.Gamma (w₂ - (l : ℝ)) /
          Real.Gamma (-(n : ℝ) - (l : ℝ)) ^ 2)) = 0 := fun l ↦ by
      rw [show -(n : ℝ) - (l : ℝ) = -((n + l : ℕ) : ℝ) by push_cast; ring,
        Real.Gamma_neg_nat_eq_zero]; simp
    simp_rw [hzero]
    exact summable_zero

private lemma summable_residue2_poles {α γ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hx : 0 < x)
    (hsep1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hsep2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hsep3 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k) :
    Summable (residue2Pole1 α γ x) ∧ Summable (residue2Pole2 α γ x) ∧
      Summable (residue2Pole3 α γ x) := by
  let a : ℝ := (1 - α)⁻¹
  let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  let C₀ : ℝ := γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))
  have hu : 0 < (1 - α) * x := mul_pos (sub_pos.mpr hα1) hx
  have hw₃ : (∀ k : ℤ, 1 - a ≠ (k : ℝ)) ∨ (∃ n : ℕ, 1 - a = -(n : ℝ)) := by
    by_cases hk : ∃ k : ℤ, 1 - a = (k : ℝ)
    · obtain ⟨k, hk⟩ := hk
      have ha_ge1 : (1 : ℝ) ≤ a := (one_le_inv₀ (sub_pos.mpr hα1)).mpr (by linarith)
      have hk0 : k ≤ 0 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 0)
      exact Or.inr ⟨(-k).toNat, hk.trans (by
        exact_mod_cast (show (k : ℤ) = -((-k).toNat : ℤ) by omega))⟩
    · exact Or.inl (by push Not at hk; exact hk)
  refine ⟨?_, ?_, ?_⟩
  · refine (summable_residue2_core (C₀ := C₀) (u := (1 - α) * x) (γ := γ) (p := a)
      (w₁ := 1 + b - a) (w₂ := 1 - b - a) (w₃ := 1 - a) hu
      (fun k hk ↦ hsep1 (-k) (by dsimp [a, b] at hk ⊢; push_cast; linarith))
      (fun k hk ↦ hsep2 (-k) (by dsimp [a, b] at hk ⊢; push_cast; linarith)) hw₃).congr fun l ↦ ?_
    rw [residue2Pole1_def]; dsimp [a, b, C₀]; ring_nf
  · refine (summable_residue2_core (C₀ := C₀) (u := (1 - α) * x) (γ := γ) (p := 1 + b)
      (w₁ := a - 1 - b) (w₂ := -2 * b) (w₃ := -b) hu
      (fun k hk ↦ hsep1 k (by dsimp [a, b] at hk ⊢; linarith))
      (fun k hk ↦ hsep3 (-k) (by dsimp [b] at hk ⊢; push_cast; linarith))
      (Or.inl fun k hk ↦ hsep3 (-(2 * k))
        (by dsimp [b] at hk ⊢; push_cast; linarith))).congr fun l ↦ ?_
    rw [residue2Pole2_def]; dsimp [a, b, C₀]; ring_nf
  · refine (summable_residue2_core (C₀ := C₀) (u := (1 - α) * x) (γ := γ) (p := 1 - b)
      (w₁ := a - 1 + b) (w₂ := 2 * b) (w₃ := b) hu
      (fun k hk ↦ hsep2 k (by dsimp [a, b] at hk ⊢; linarith)) hsep3
      (Or.inl fun k hk ↦ hsep3 (2 * k)
        (by dsimp [b] at hk ⊢; push_cast; linarith))).congr fun l ↦ ?_
    rw [residue2Pole3_def]; dsimp [a, b, C₀]; ring_nf

private lemma mbIntegral2_sub_right_eq_partial_sums {α γ x c R : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx : 0 < x)
    (hc1 : c < (1 - α)⁻¹) (hc2 : c < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) (hcR : c < R)
    (hR_a : ∀ k : ℤ, 1 / 8 ≤ |((1 - α)⁻¹ - R) - (k : ℝ)|)
    (hR_bp : ∀ k : ℤ, 1 / 8 ≤ |(1 + Real.sqrt α / ((1 - α) * Real.sqrt γ) - R) - (k : ℝ)|)
    (hR_bm : ∀ k : ℤ, 1 / 8 ≤ |(1 - Real.sqrt α / ((1 - α) * Real.sqrt γ) - R) - (k : ℝ)|)
    (hsep1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hsep2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hsep3 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k) :
    let a : ℝ := (1 - α)⁻¹
    let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
    mbIntegral2 α γ c x - mbIntegral2 α γ R x =
      (∑ l ∈ Finset.range ⌈R - a⌉₊, (residue2Pole1 α γ x l : ℂ)) +
        ∑ l ∈ Finset.range ⌈R - (1 + b)⌉₊, (residue2Pole2 α γ x l : ℂ) +
        ∑ l ∈ Finset.range ⌈R - (1 - b)⌉₊, (residue2Pole3 α γ x l : ℂ) := by
  classical
  intro a b
  have hb_nn : 0 ≤ b := div_nonneg (Real.sqrt_nonneg α)
    (mul_nonneg (sub_pos.mpr hα1).le (Real.sqrt_nonneg γ))
  have ha_ge1 : 1 ≤ a := (one_le_inv₀ (sub_pos.mpr hα1)).mpr (by linarith)
  let p₁ : ℕ → ℂ := fun l ↦ (l : ℂ) + (a : ℂ)
  let p₂ : ℕ → ℂ := fun l ↦ (l : ℂ) + 1 + (b : ℂ)
  let p₃ : ℕ → ℂ := fun l ↦ (l : ℂ) + 1 - (b : ℂ)
  have hp₁_inj : Function.Injective p₁ := fun _ _ h ↦ by simpa [p₁] using congrArg Complex.re h
  have hp₂_inj : Function.Injective p₂ := fun _ _ h ↦ by simpa [p₂] using congrArg Complex.re h
  have hp₃_inj : Function.Injective p₃ := fun _ _ h ↦ by simpa [p₃] using congrArg Complex.re h
  have h12 : ∀ l₁ l₂ : ℕ, p₁ l₁ ≠ p₂ l₂ := fun l₁ l₂ h ↦ by
    have := congrArg Complex.re h
    simp only [p₁, p₂, add_re, natCast_re, ofReal_re, one_re] at this
    exact hsep1 ((l₂ : ℤ) - (l₁ : ℤ)) (by dsimp [a, b] at this; push_cast; linarith)
  have h13 : ∀ l₁ l₂ : ℕ, p₁ l₁ ≠ p₃ l₂ := fun l₁ l₂ h ↦ by
    have := congrArg Complex.re h
    simp only [p₁, p₃, add_re, sub_re, natCast_re, ofReal_re, one_re] at this
    exact hsep2 ((l₂ : ℤ) - (l₁ : ℤ)) (by dsimp [a, b] at this ⊢; push_cast; linarith)
  have h23 : ∀ l₁ l₂ : ℕ, p₂ l₁ ≠ p₃ l₂ := fun l₁ l₂ h ↦ by
    have := congrArg Complex.re h
    simp only [p₂, p₃, add_re, sub_re, natCast_re, ofReal_re, one_re] at this
    exact hsep3 ((l₂ : ℤ) - (l₁ : ℤ)) (by dsimp [b] at this ⊢; push_cast; linarith)
  have hR_ne (p : ℝ) (hp : ∀ k : ℤ, 1 / 8 ≤ |(p - R) - (k : ℝ)|) (l : ℕ) :
      R ≠ (l : ℝ) + p := fun h ↦ by
    have := hp (-(l : ℤ)); push_cast at this
    rw [show p - R - -(l : ℝ) = 0 by linarith, abs_zero] at this; linarith
  let M : ℕ := ⌈R + 1 + b⌉₊ + 1
  let S₁ : Finset ℂ := (Finset.range M).image p₁
  let S₂ : Finset ℂ := (Finset.range M).image p₂
  let S₃ : Finset ℂ := (Finset.range M).image p₃
  let S : Finset ℂ := S₁ ∪ S₂ ∪ S₃
  let F : ℂ → ℂ := fun t ↦ ((γ : ℂ) / (x : ℂ)) * mbIntegrand2 α γ x t
  have hint_c := integrable_mbIntegrand2_vertical_of_lt hα1 hx hc1 hc2
  have hint_R := integrable_mbIntegrand2_vertical hα1 hx (hR_ne a hR_a)
    (by simpa only [add_assoc] using hR_ne (1 + b) hR_bp)
    (by simpa only [add_sub_assoc] using hR_ne (1 - b) hR_bm)
  have hrect (T : ℝ) (hT : 1 ≤ T) :
      (∫ σ in c..R, F ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in c..R, F ((σ : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, F ((c : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * -(
        ((∑ l ∈ Finset.range ⌈R - a⌉₊, (residue2Pole1 α γ x l : ℂ)) +
          ∑ l ∈ Finset.range ⌈R - (1 + b)⌉₊, (residue2Pole2 α γ x l : ℂ)) +
          ∑ l ∈ Finset.range ⌈R - (1 - b)⌉₊, (residue2Pole3 α γ x l : ℂ)) := by
    let z₀ : ℂ := (c : ℂ) - (T : ℂ) * Complex.I
    let w₀ : ℂ := (R : ℂ) + (T : ℂ) * Complex.I
    have hz₀_re : z₀.re = c := by simp [z₀]
    have hz₀_im : z₀.im = -T := by simp [z₀]
    have hw₀_re : w₀.re = R := by simp [w₀]
    have hw₀_im : w₀.im = T := by simp [w₀]
    let U : Set ℂ := Ioo (c - 1) (R + 1) ×ℂ Ioo (-(T + 1)) (T + 1)
    have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hRU : Rectangle z₀ w₀ ⊆ U := fun s hs ↦ by
      simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        uIcc_of_le hcR.le, uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hs
      exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    have hS_cases : ∀ s ∈ S,
        (∃ l : ℕ, s = p₁ l) ∨ (∃ l : ℕ, s = p₂ l) ∨ (∃ l : ℕ, s = p₃ l) := fun s hs ↦ by
      rcases Finset.mem_union.mp hs with h12' | h3'
      · rcases Finset.mem_union.mp h12' with h1' | h2'
        · exact Or.inl (let ⟨l, _, hl⟩ := Finset.mem_image.mp h1'; ⟨l, hl.symm⟩)
        · exact Or.inr (Or.inl (let ⟨l, _, hl⟩ := Finset.mem_image.mp h2'; ⟨l, hl.symm⟩))
      · exact Or.inr (Or.inr (let ⟨l, _, hl⟩ := Finset.mem_image.mp h3'; ⟨l, hl.symm⟩))
    have hS_im0 : ∀ s ∈ S, s.im = 0 := fun s hs ↦ by
      rcases hS_cases s hs with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> simp [p₁, p₂, p₃]
    have hS_gt_c : ∀ s ∈ S, c < s.re := fun s hs ↦ by
      rcases hS_cases s hs with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
        simp only [p₁, p₂, p₃, add_re, sub_re, natCast_re, one_re, ofReal_re] <;>
        linarith [Nat.cast_nonneg (α := ℝ) l]
    have hS_ne_R : ∀ s ∈ S, s.re ≠ R := fun s hs ↦ by
      rcases hS_cases s hs with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
        simp only [p₁, p₂, p₃, add_re, sub_re, natCast_re, one_re, ofReal_re]
      · exact (hR_ne a hR_a l).symm
      · rw [add_assoc]; exact (hR_ne (1 + b) hR_bp l).symm
      · rw [add_sub_assoc]; exact (hR_ne (1 - b) hR_bm l).symm
    have hS_avoid : ∀ s ∈ S, s ∉ frontier (Rectangle z₀ w₀) := fun s hs hfr ↦ by
      rw [Complex.frontier_rectangle] at hfr
      simp only [hz₀_re, hw₀_re, hz₀_im, hw₀_im, uIcc_of_le hcR.le,
        uIcc_of_le (by linarith : -T ≤ T)] at hfr
      have him0 := hS_im0 s hs
      rcases hfr with ⟨_, h | h⟩ | ⟨h | h, _⟩
      · linarith
      · simp only [mem_singleton_iff] at h; linarith
      · exact (hS_gt_c s hs).ne' h
      · simp only [mem_singleton_iff] at h; exact hS_ne_R s hs h
    have hdiff : DifferentiableOn ℂ F (U \ (S : Set ℂ)) := fun t ⟨htU, htS⟩ ↦ by
      have hlt_R : t.re < R + 1 := htU.1.2
      have hlt_M (p : ℝ) (hp : -b ≤ p) {l : ℕ} (hre : t.re = (l : ℝ) + p) : l < M :=
        lt_of_lt_of_le (Nat.lt_ceil.mpr (by linarith)) (Nat.le_succ _)
      have hd_m := differentiableAt_mbIntegrand2 hα1 hx
        (fun l hl ↦ htS (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (hlt_M a (by linarith) (by
            have hre := congrArg Complex.re hl
            simp only [add_re, natCast_re, ofReal_re] at hre; exact hre)), hl.symm⟩)))))
        (fun l hl ↦ htS (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (hlt_M (1 + b) (by linarith) (by
            have hre := congrArg Complex.re hl
            simp only [add_re, natCast_re, one_re, ofReal_re] at hre
            linarith)), hl.symm⟩)))))
        (fun l hl ↦ htS (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (hlt_M (1 - b) (by linarith) (by
            have hre := congrArg Complex.re hl
            simp only [add_re, sub_re, natCast_re, one_re, ofReal_re] at hre
            linarith)), hl.symm⟩))))
      exact ((differentiableAt_const _).mul hd_m).differentiableWithinAt
    have hmero_res : ∀ s ∈ S, s ∈ U →
        MeromorphicAt F s ∧
          TauCeti.Contour.residue F s =
            -(if h1 : ∃ l, s = p₁ l then (residue2Pole1 α γ x h1.choose : ℂ)
              else if h2 : ∃ l, s = p₂ l then (residue2Pole2 α γ x h2.choose : ℂ)
              else if h3 : ∃ l, s = p₃ l then (residue2Pole3 α γ x h3.choose : ℂ)
              else 0) := by
      intro s hs hsU
      have hopen : IsOpen (U \ ((S.erase s : Finset ℂ) : Set ℂ)) :=
        hU.sdiff (Finset.finite_toSet _).isClosed
      have hs_mem : s ∈ U \ ((S.erase s : Finset ℂ) : Set ℂ) :=
        ⟨hsU, fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp h)).1 rfl⟩
      have hd_punct : ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ F z := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [hopen.mem_nhds hs_mem] with z hz hzne
        have hzS : z ∉ (S : Set ℂ) := fun h ↦
          hz.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzne, Finset.mem_coe.mp h⟩))
        exact (hdiff z ⟨hz.1, hzS⟩).differentiableAt
          (Filter.mem_of_superset
            (Filter.inter_mem (isOpen_ne.mem_nhds hzne) (hopen.mem_nhds hz))
            fun w ⟨hwne, hwU, hwE⟩ ↦ ⟨hwU, fun hwS ↦
              hwE (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwne, Finset.mem_coe.mp hwS⟩))⟩)
      have htend_at (L : ℂ) (ht : Tendsto (fun t : ℂ ↦ -(t - s) * F t) (𝓝[≠] s) (𝓝 L)) :
          Tendsto (fun t : ℂ ↦ (t - s) * F t) (𝓝[≠] s) (𝓝 (-L)) := by
        simpa only [neg_neg] using ht.neg.congr fun t ↦ by ring
      rcases Finset.mem_union.mp hs with h12' | h3'
      · rcases Finset.mem_union.mp h12' with h1' | h2'
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h1'
          have hlim := tendsto_neg_sub_mul_mbIntegrand2_pole1 hα0 hα1 hx l hsep1 hsep2
          have hm := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd_punct (htend_at _ hlim)
          have hr := TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm (htend_at _ hlim)
          have hex1 : ∃ l', p₁ l = p₁ l' := ⟨l, rfl⟩
          exact ⟨hm, by rw [hr, dite_eq_left hex1, hp₁_inj hex1.choose_spec.symm]⟩
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h2'
          have hlim := tendsto_neg_sub_mul_mbIntegrand2_pole2 hα1 hx l hsep1 hsep3
          have hm := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd_punct (htend_at _ hlim)
          have hr := TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm (htend_at _ hlim)
          have hnot1 : ¬ ∃ l', p₂ l = p₁ l' := fun ⟨l', hl'⟩ ↦ h12 l' l hl'.symm
          have hex2 : ∃ l', p₂ l = p₂ l' := ⟨l, rfl⟩
          exact ⟨hm, by
            rw [hr, dite_eq_right hnot1, dite_eq_left hex2, hp₂_inj hex2.choose_spec.symm]⟩
      · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h3'
        have hlim := tendsto_neg_sub_mul_mbIntegrand2_pole3 hα1 hx l hsep2 hsep3
        have hm := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd_punct (htend_at _ hlim)
        have hr := TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm (htend_at _ hlim)
        have hnot1 : ¬ ∃ l', p₃ l = p₁ l' := fun ⟨l', hl'⟩ ↦ h13 l' l hl'.symm
        have hnot2 : ¬ ∃ l', p₃ l = p₂ l' := fun ⟨l', hl'⟩ ↦ h23 l' l hl'.symm
        have hex3 : ∃ l', p₃ l = p₃ l' := ⟨l, rfl⟩
        exact ⟨hm, by
          rw [hr, dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left hex3,
            hp₃_inj hex3.choose_spec.symm]⟩
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiff
      (fun s hs hsU ↦ (hmero_res s hs hsU).1)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ hmem ↦ hS_avoid _ (Finset.mem_coe.mp hmem) (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
    have hcont_fr : ContinuousOn F (frontier (Rectangle z₀ w₀)) :=
      (hdiff.mono fun s hs ↦ ⟨hRU ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hs),
        fun hsS ↦ hS_avoid s (Finset.mem_coe.mp hsS) hs⟩).continuousOn
    rw [Complex.integral_rectBoundary hcont_fr, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hres
    have hwind_val (s : ℂ) (hs : s ∈ S) :
        TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s *
            TauCeti.Contour.residue F s =
          if s.re < R then TauCeti.Contour.residue F s else 0 := by
      split_ifs with hlt
      · rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one ⟨⟨by rw [hz₀_re]; exact hS_gt_c s hs,
          by rw [hw₀_re]; exact hlt⟩, ⟨by rw [hz₀_im, hS_im0 s hs]; linarith,
          by rw [hw₀_im, hS_im0 s hs]; linarith⟩⟩, one_mul]
      · have hout : s ∉ Rectangle z₀ w₀ := fun hmem ↦ by
          simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, uIcc_of_le hcR.le, mem_Icc] at hmem
          exact hlt (lt_of_le_of_ne hmem.1.2 (hS_ne_R s hs))
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hout, zero_mul]
    have hsum_split :
        ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s *
            TauCeti.Contour.residue F s =
          -(∑ l ∈ Finset.range ⌈R - a⌉₊, (residue2Pole1 α γ x l : ℂ) +
            ∑ l ∈ Finset.range ⌈R - (1 + b)⌉₊, (residue2Pole2 α γ x l : ℂ) +
            ∑ l ∈ Finset.range ⌈R - (1 - b)⌉₊, (residue2Pole3 α γ x l : ℂ)) := by
      rw [Finset.sum_congr rfl hwind_val]
      have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun s hs1' hs2' ↦ by
        obtain ⟨l₁, _, rfl⟩ := Finset.mem_image.mp hs1'
        obtain ⟨l₂, _, h⟩ := Finset.mem_image.mp hs2'; exact h12 l₁ l₂ h.symm
      have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun s hs12' hs3' ↦ by
        obtain ⟨l₃, _, rfl⟩ := Finset.mem_image.mp hs3'
        rcases Finset.mem_union.mp hs12' with h1' | h2'
        · obtain ⟨l₁, _, h⟩ := Finset.mem_image.mp h1'; exact h13 l₁ l₃ h
        · obtain ⟨l₂, _, h⟩ := Finset.mem_image.mp h2'; exact h23 l₂ l₃ h
      rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
      have hsum_branch (p : ℕ → ℂ) (q : ℝ) (res : ℕ → ℝ)
          (hp_re : ∀ l : ℕ, (p l).re = (l : ℝ) + q)
          (hp_inj : Function.Injective p) (hq : -b ≤ q)
          (hres_at : ∀ l ∈ Finset.range ⌈R - q⌉₊,
            TauCeti.Contour.residue F (p l) = -(res l : ℂ)) :
          ∑ s ∈ (Finset.range M).image p,
              (if s.re < R then TauCeti.Contour.residue F s else 0) =
            -(∑ l ∈ Finset.range ⌈R - q⌉₊, (res l : ℂ)) := by
        rw [Finset.sum_image (fun l₁ _ l₂ _ h ↦ hp_inj h), ← Finset.sum_neg_distrib]
        have hsub : Finset.range ⌈R - q⌉₊ ⊆ Finset.range M := fun l hl ↦ by
          rw [Finset.mem_range] at hl ⊢
          exact lt_of_lt_of_le (lt_of_lt_of_le hl (Nat.ceil_mono (by linarith))) (Nat.le_succ _)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlR : (p l).re < R := by
            rw [hp_re]; linarith [Nat.lt_ceil.mp (Finset.mem_range.mp hl)]
          rw [ite_eq_left hlR, hres_at l hl]
        · intro l _ hl_not
          have hnlt : ¬ (p l).re < R := fun hlt ↦ by
            rw [hp_re] at hlt; exact hl_not (Finset.mem_range.mpr (Nat.lt_ceil.mpr (by linarith)))
          rw [ite_eq_right (fun h ↦ absurd h hnlt)]
      have hmem_U (p : ℕ → ℂ) (q : ℝ) (hp_re : ∀ l : ℕ, (p l).re = (l : ℝ) + q)
          {l : ℕ} (hl : l ∈ Finset.range ⌈R - q⌉₊) (hpS : p l ∈ S) : p l ∈ U := by
        have hlt : (p l).re < R := by
          rw [hp_re]; linarith [Nat.lt_ceil.mp (Finset.mem_range.mp hl)]
        exact ⟨⟨by linarith [hS_gt_c _ hpS], by linarith⟩,
          ⟨by rw [hS_im0 _ hpS]; linarith, by rw [hS_im0 _ hpS]; linarith⟩⟩
      have hsum1 : ∑ s ∈ S₁, (if s.re < R then TauCeti.Contour.residue F s else 0) =
          -(∑ l ∈ Finset.range ⌈R - a⌉₊, (residue2Pole1 α γ x l : ℂ)) := by
        refine hsum_branch p₁ a (residue2Pole1 α γ x) (fun l ↦ by simp [p₁]) hp₁_inj
          (by linarith) fun l hl ↦ ?_
        have hs : p₁ l ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (lt_of_lt_of_le (lt_of_lt_of_le
            (Finset.mem_range.mp hl) (Nat.ceil_mono (by linarith))) (Nat.le_succ _)))))
        have hex1 : ∃ l', p₁ l = p₁ l' := ⟨l, rfl⟩
        rw [(hmero_res _ hs (hmem_U p₁ a (fun l ↦ by simp [p₁]) hl hs)).2,
          dite_eq_left hex1, hp₁_inj hex1.choose_spec.symm]
      have hsum2 : ∑ s ∈ S₂, (if s.re < R then TauCeti.Contour.residue F s else 0) =
          -(∑ l ∈ Finset.range ⌈R - (1 + b)⌉₊, (residue2Pole2 α γ x l : ℂ)) := by
        refine hsum_branch p₂ (1 + b) (residue2Pole2 α γ x)
          (fun l ↦ by simp [p₂, add_assoc]) hp₂_inj (by linarith) fun l hl ↦ ?_
        have hs : p₂ l ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (lt_of_lt_of_le (lt_of_lt_of_le
            (Finset.mem_range.mp hl) (Nat.ceil_mono (by linarith))) (Nat.le_succ _)))))
        have hex2 : ∃ l', p₂ l = p₂ l' := ⟨l, rfl⟩
        rw [(hmero_res _ hs (hmem_U p₂ (1 + b) (fun l ↦ by simp [p₂, add_assoc]) hl hs)).2,
          dite_eq_right (fun ⟨l', hl'⟩ ↦ h12 l' l hl'.symm), dite_eq_left hex2,
          hp₂_inj hex2.choose_spec.symm]
      have hsum3 : ∑ s ∈ S₃, (if s.re < R then TauCeti.Contour.residue F s else 0) =
          -(∑ l ∈ Finset.range ⌈R - (1 - b)⌉₊, (residue2Pole3 α γ x l : ℂ)) := by
        refine hsum_branch p₃ (1 - b) (residue2Pole3 α γ x)
          (fun l ↦ by simp [p₃, add_sub_assoc]) hp₃_inj (by linarith) fun l hl ↦ ?_
        have hs : p₃ l ∈ S := Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (lt_of_lt_of_le (lt_of_lt_of_le
            (Finset.mem_range.mp hl) (Nat.ceil_mono (by linarith))) (Nat.le_succ _))))
        have hex3 : ∃ l', p₃ l = p₃ l' := ⟨l, rfl⟩
        rw [(hmero_res _ hs (hmem_U p₃ (1 - b) (fun l ↦ by simp [p₃, add_sub_assoc]) hl hs)).2,
          dite_eq_right (fun ⟨l', hl'⟩ ↦ h13 l' l hl'.symm),
          dite_eq_right (fun ⟨l', hl'⟩ ↦ h23 l' l hl'.symm),
          dite_eq_left hex3, hp₃_inj hex3.choose_spec.symm]
      rw [hsum1, hsum2, hsum3]; ring
    simpa only [smul_eq_mul, hsum_split] using hres
  have hbot : Tendsto (fun T : ℝ ↦ ∫ σ in c..R, F ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have ht := (tendsto_horizontal_edge_mbIntegrand2 (γ := γ) hα1 hx hcR.le (s := -1)
      (by norm_num)).const_mul ((γ : ℂ) / (x : ℂ))
    rw [mul_zero] at ht
    exact ht.congr fun T ↦ by simp only [F, neg_one_mul, intervalIntegral.integral_const_mul]
  have htop : Tendsto (fun T : ℝ ↦ ∫ σ in c..R, F ((σ : ℂ) + (T : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have ht := (tendsto_horizontal_edge_mbIntegrand2 (γ := γ) hα1 hx hcR.le (s := 1)
      one_ne_zero).const_mul ((γ : ℂ) / (x : ℂ))
    rw [mul_zero] at ht
    exact ht.congr fun T ↦ by simp only [F, one_mul, intervalIntegral.integral_const_mul]
  have hR_lim : Tendsto (fun T : ℝ ↦ Complex.I * ∫ y in (-T)..T, F ((R : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (Complex.I * ∫ y : ℝ, F ((R : ℂ) + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral (hint_R.const_mul _) tendsto_neg_atTop_atBot
      tendsto_id).const_mul Complex.I
  have hc_lim : Tendsto (fun T : ℝ ↦ Complex.I * ∫ y in (-T)..T, F ((c : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (Complex.I * ∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral (hint_c.const_mul _) tendsto_neg_atTop_atBot
      tendsto_id).const_mul Complex.I
  have hlhs_lim := ((hbot.sub htop).add hR_lim).sub hc_lim
  rw [sub_zero, zero_add] at hlhs_lim
  have heq_const : Complex.I * (∫ y : ℝ, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * -(
        ((∑ l ∈ Finset.range ⌈R - a⌉₊, (residue2Pole1 α γ x l : ℂ)) +
          ∑ l ∈ Finset.range ⌈R - (1 + b)⌉₊, (residue2Pole2 α γ x l : ℂ)) +
          ∑ l ∈ Finset.range ⌈R - (1 - b)⌉₊, (residue2Pole3 α γ x l : ℂ)) :=
    tendsto_nhds_unique_of_eventuallyEq hlhs_lim tendsto_const_nhds
      ((eventually_ge_atTop 1).mono fun T hT ↦ hrect T hT)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have hmb (d : ℝ) : mbIntegral2 α γ d x =
      (Complex.I * (∫ y : ℝ, F ((d : ℂ) + (y : ℂ) * Complex.I))) /
        (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [mbIntegral2_def]; simp only [F, integral_const_mul]
    field_simp [hpi_ne, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hx.ne']
  have hswap : (Complex.I * (∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I))) -
      (Complex.I * (∫ y : ℝ, F ((R : ℂ) + (y : ℂ) * Complex.I))) =
      -((Complex.I * (∫ y : ℝ, F ((R : ℂ) + (y : ℂ) * Complex.I))) -
        (Complex.I * (∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I)))) := by ring
  rw [hmb c, hmb R, ← sub_div, hswap, heq_const, neg_mul_eq_mul_neg, neg_neg,
    mul_div_cancel_left₀ _ h2piI]

/-- Residue evaluation of `mbIntegral2`: for `0 ≤ α < 1`, `0 < γ`, `0 < x`,
generic non-overlapping pole parameters (`a - (1 ± b) ∉ ℤ`, `2 * b ∉ ℤ`), and `c < min a (1 - b)`,
the second-order Mellin--Barnes contour integral equals `approxDensity2 α γ x`. -/
theorem mbIntegral2_eq_approxDensity2 {α γ x c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) (hx : 0 < x)
    (hc1 : c < (1 - α)⁻¹)
    (hc2 : c < 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ))
    (hsep1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hsep2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k)
    (hsep3 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ k) :
    mbIntegral2 α γ c x = (approxDensity2 α γ x : ℂ) := by
  let a : ℝ := (1 - α)⁻¹
  let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  obtain ⟨θ, _, _, _, hθ_a, hθ_bp, hθ_bm, hright_lim⟩ :=
    tendsto_mbIntegral2_right_edge hα0 hα1 hγ hx
  obtain ⟨hs1, hs2, hs3⟩ := summable_residue2_poles hα0 hα1 hx hsep1 hsep2 hsep3
  have hLHS_lim : Tendsto (fun N : ℕ ↦ mbIntegral2 α γ c x - mbIntegral2 α γ ((N : ℝ) + θ) x)
      atTop (𝓝 (mbIntegral2 α γ c x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hright_lim
  have hceil_atTop (p : ℝ) : Tendsto (fun N : ℕ ↦ ⌈(N : ℝ) + θ - p⌉₊) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro m
    refine ⟨⌈(m : ℝ) + p⌉₊, fun N hN ↦ ?_⟩
    have h1 : (m : ℝ) ≤ (N : ℝ) + θ - p := by
      linarith [(Nat.le_ceil ((m : ℝ) + p)).trans (Nat.cast_le.mpr hN)]
    exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
  have hsum_lim (f : ℕ → ℝ) (hf : Summable f) (p : ℝ) :
      Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range ⌈(N : ℝ) + θ - p⌉₊, (f l : ℂ))
        atTop (𝓝 ((∑' l : ℕ, f l : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (hf.hasSum.tendsto_sum_nat.comp (hceil_atTop p))).congr fun N ↦ by
      simp only [Function.comp_apply, Complex.ofReal_sum]
  have hRHS_lim := ((hsum_lim _ hs1 a).add (hsum_lim _ hs2 (1 + b))).add (hsum_lim _ hs3 (1 - b))
  have hN_eq : ∀ᶠ N : ℕ in atTop,
      mbIntegral2 α γ c x - mbIntegral2 α γ ((N : ℝ) + θ) x =
        (∑ l ∈ Finset.range ⌈(N : ℝ) + θ - a⌉₊, (residue2Pole1 α γ x l : ℂ)) +
          ∑ l ∈ Finset.range ⌈(N : ℝ) + θ - (1 + b)⌉₊, (residue2Pole2 α γ x l : ℂ) +
          ∑ l ∈ Finset.range ⌈(N : ℝ) + θ - (1 - b)⌉₊, (residue2Pole3 α γ x l : ℂ) := by
    filter_upwards [eventually_ge_atTop ⌈c + 1⌉₊] with N hN
    have hcR : c < (N : ℝ) + θ := by
      linarith [(Nat.le_ceil (c + 1)).trans (Nat.cast_le.mpr hN)]
    have hdist (p : ℝ) (hp : ∀ k : ℤ, 1 / 8 ≤ |p + (k : ℝ) - θ|) (k : ℤ) :
        1 / 8 ≤ |(p - ((N : ℝ) + θ)) - (k : ℝ)| := by
      rw [show (p - ((N : ℝ) + θ)) - (k : ℝ) = p + ((-(N : ℤ) - k : ℤ) : ℝ) - θ by
        push_cast; ring]
      exact hp (-(N : ℤ) - k)
    exact mbIntegral2_sub_right_eq_partial_sums hα0 hα1 hx hc1 hc2 hcR
      (hdist a hθ_a) (hdist (1 + b) hθ_bp) (hdist (1 - b) hθ_bm) hsep1 hsep2 hsep3
  have heq_tsum := tendsto_nhds_unique_of_eventuallyEq hLHS_lim hRHS_lim hN_eq
  rw [← Complex.ofReal_add, ← Complex.ofReal_add,
    ← approxDensity2_eq_tsum_residues hα0 hα1 hx hsep1 hsep2 hsep3] at heq_tsum
  exact heq_tsum

end ResidueEvaluation

end Papers.arxiv_2306_10655
