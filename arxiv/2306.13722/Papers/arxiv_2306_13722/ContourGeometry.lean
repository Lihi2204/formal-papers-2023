module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HardyOne
public import PaperLib.Analysis.OrthogonalPolynomials.CircleMeasure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Analysis.Complex.HardySpace.ArcMaximal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Contour Geometry and Arc Maximal Bounds for Hardy Space H¹ (Lemma 4)

Formalizes the annular-sector contours `contourGamma`, `contourGammaStar`, and domain
`contourOmega`, the disk inclusion `closedBall_subset_contourOmega`, Lemma 4 on
selecting good radial endpoints via the circle-arc Hardy–Littlewood maximal function, and the
erratum counterexample for line 448 from Roman Bessonov, *On rate of convergence for universality
limits* (`arXiv:2306.13722v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_13722.contourMidpoint`, `InShorterClosedArc`, `InShorterOpenSector`,
  `contourGamma`, `circleReflect`, `contourGammaStar`, `contourOmega`: geometric definitions of
  $\Gamma$, $z^* = 1/\bar{z}$, $\Gamma^*$, and bounded sector-annulus domain $\Omega$.
* `Papers.arxiv_2306_13722.isOpen_contourOmega`, `isBounded_contourOmega`,
  `nonempty_contourOmega`, `mem_ball_of_mem_contourGamma`,
  `circleReflect_mem_contourGammaStar_iff`, `mem_ext_of_mem_contourGammaStar`,
  `frontier_contourOmega_subset`, `zero_notMem_closure_contourOmega`,
  `closedBall_subset_contourOmega`: topological, boundary, and inner-disk properties.
* `Papers.arxiv_2306_13722.exists_arc_endpoints_norm_le_of_integral_poissonKernel_le`,
  `nonvacuity_l1_poisson`, and `erratum_line448_closedBall_not_subset_omega`.

## Source correspondence

`RatesArxiv.tex` (`arXiv:2306.13722v1`):
* Lines 250–255 (`\Gamma`, `\Gamma^*`, `\Omega`): `contourMidpoint`, `InShorterClosedArc`,
  `InShorterOpenSector`, `contourGamma`, `circleReflect`, `contourGammaStar`, `contourOmega`,
  `isOpen_contourOmega`, `isBounded_contourOmega`, `frontier_contourOmega_subset`,
  `closedBall_subset_contourOmega`.
* Lemma 4 (`\label{l1}`, lines 262–329): `exists_arc_endpoints_norm_le_of_integral_poissonKernel_le`
  and `nonvacuity_l1_poisson`.
* Line 448 (erratum counterexample): `erratum_line448_closedBall_not_subset_omega`.

## Formalization Notes

Two discrepancies in `RatesArxiv.tex` (`arXiv:2306.13722v1`) are documented and addressed:
1. In the proof of Lemma 4 (`\label{l1}`, lines 313–316), allowing `|\xi_{\pm} - \zeta|` up to
   `2(1 - r)` permits endpoints on the boundary of `G = \mathbb{T} \cap B(\zeta, 2(1 - r))`,
   invalidating the uniform Poisson bound on `\mathbb{T} \setminus G`. Restricting the endpoint
   search bands to `[1 - r, (3 / 2)(1 - r)]` preserves positive measure `1 / (4\pi)` while
   ensuring `|u - \xi_{\pm}| \ge |u - \zeta| / 4` on `\mathbb{T} \setminus G`.
2. At line 448, `B(\zeta, 1 - r) \subseteq \Omega(\xi_{\pm}, r)` under
   `1 - r \le |\xi_{\pm} - \zeta| \le 2(1 - r)` fails at `r = 3 / 4`, `\zeta = 1`,
   `|\xi_{\pm} - 1| = 1 / 4` (`erratum_line448_closedBall_not_subset_omega`); replacing the
   inner radius by `(23 / 25)(1 - r)` gives `closedBall_subset_contourOmega`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_13722

/-! ### 1. Contour Definitions and Sector-Annulus Geometry -/

section ContourGeometry

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    starRingEnd ℂ z * z = 1 := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using
      (Complex.normSq_eq_norm_sq z).trans (by rw [hz]; norm_num)
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im] <;> nlinarith

private lemma self_mul_star_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * starRingEnd ℂ z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_eq_one hz]

private lemma circleExp_coe_eq (θ : ℝ) :
    (Circle.exp θ : ℂ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma circleExp_re (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [circleExp_coe_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma circleExp_im (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  rw [circleExp_coe_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma arcsin_half_eq : Real.arcsin (1 / 2) = π / 6 := by
  rw [← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma norm_circle_mul_exp_sub (zeta : Circle) (θ : ℝ) :
    ‖((zeta * Circle.exp θ : Circle) : ℂ) - (zeta : ℂ)‖ = 2 * |Real.sin (θ / 2)| := by
  rw [Circle.coe_mul, show (zeta : ℂ) * (Circle.exp θ : ℂ) - (zeta : ℂ) =
      (zeta : ℂ) * ((Circle.exp θ : ℂ) - 1) by ring,
    norm_mul, zeta.norm_coe, one_mul, Complex.norm_circleExp_sub_one]

private lemma norm_add_sq_add_norm_sub_sq_circle (ξm ξp : Circle) :
    ‖(ξm : ℂ) + (ξp : ℂ)‖ ^ 2 + ‖(ξp : ℂ) - (ξm : ℂ)‖ ^ 2 = 4 := by
  have hpar (z w : ℂ) : Complex.normSq (z + w) + Complex.normSq (w - z) =
      2 * (Complex.normSq z + Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]; ring
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hpar,
    Complex.normSq_eq_norm_sq (ξm : ℂ), Complex.normSq_eq_norm_sq (ξp : ℂ),
    ξm.norm_coe, ξp.norm_coe]; norm_num

private lemma norm_add_pos_of_norm_sub_lt_two {ξm ξp : Circle}
    (h : ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2) : 0 < ‖(ξm : ℂ) + (ξp : ℂ)‖ := by
  have hsq : 0 < ‖(ξm : ℂ) + (ξp : ℂ)‖ ^ 2 := by
    linarith [norm_add_sq_add_norm_sub_sq_circle ξm ξp,
      pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero]
  exact lt_of_not_ge fun hle ↦ by
    rw [le_antisymm hle (norm_nonneg _)] at hsq; norm_num at hsq

private lemma half_norm_add_sq_add_half_norm_sub_sq (ξm ξp : Circle) :
    (‖(ξm : ℂ) + (ξp : ℂ)‖ / 2) ^ 2 + (‖(ξp : ℂ) - (ξm : ℂ)‖ / 2) ^ 2 = 1 := by
  linarith [norm_add_sq_add_norm_sub_sq_circle ξm ξp]

/-- Normalized midpoint `(ξm + ξp) / ‖ξm + ξp‖` of two unit-circle points `ξm, ξp : Circle`. -/
def contourMidpoint (ξm ξp : Circle) : ℂ :=
  ((ξm : ℂ) + (ξp : ℂ)) / ‖(ξm : ℂ) + (ξp : ℂ)‖

/-- Definitional unfolding of `contourMidpoint`. -/
theorem contourMidpoint_def (ξm ξp : Circle) :
    contourMidpoint ξm ξp = ((ξm : ℂ) + (ξp : ℂ)) / ‖(ξm : ℂ) + (ξp : ℂ)‖ := rfl

/-- `contourMidpoint ξm ξp` has unit norm whenever `‖(ξp : ℂ) - (ξm : ℂ)‖ < 2`. -/
theorem norm_contourMidpoint {ξm ξp : Circle} (h : ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2) :
    ‖contourMidpoint ξm ξp‖ = 1 := by
  have hpos := norm_add_pos_of_norm_sub_lt_two h
  rw [contourMidpoint_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_self hpos.ne']

private lemma conj_contourMidpoint_mul_endpoints {ξm ξp : Circle}
    (h : ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2) :
    let μ := contourMidpoint ξm ξp
    let c := ‖(ξm : ℂ) + (ξp : ℂ)‖ / 2
    let σ := (starRingEnd ℂ μ * (ξp : ℂ)).im
    starRingEnd ℂ μ * (ξp : ℂ) = (c : ℂ) + I * (σ : ℂ) ∧
      starRingEnd ℂ μ * (ξm : ℂ) = (c : ℂ) - I * (σ : ℂ) ∧
      |σ| = ‖(ξp : ℂ) - (ξm : ℂ)‖ / 2 := by
  intro μ c σ
  set d : ℝ := ‖(ξm : ℂ) + (ξp : ℂ)‖
  have hd_pos : 0 < d := norm_add_pos_of_norm_sub_lt_two h
  set u : ℂ := starRingEnd ℂ (ξm : ℂ) * (ξp : ℂ)
  have hsum_p : (starRingEnd ℂ (ξm : ℂ) + starRingEnd ℂ (ξp : ℂ)) * (ξp : ℂ) = u + 1 := by
    rw [add_mul, star_mul_self_of_norm_eq_one ξp.norm_coe]
  have hsum_m : (starRingEnd ℂ (ξm : ℂ) + starRingEnd ℂ (ξp : ℂ)) * (ξm : ℂ) =
      1 + starRingEnd ℂ u := by
    rw [add_mul, star_mul_self_of_norm_eq_one ξm.norm_coe]; congr 1; simp [u, map_mul, mul_comm]
  have hd_sq : d ^ 2 = 2 * (1 + u.re) := by
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_mul, Complex.norm_conj, ξm.norm_coe, ξp.norm_coe, mul_one]
      simpa [Complex.normSq_apply, sq] using
        (Complex.normSq_eq_norm_sq u).trans (by rw [hu_norm]; norm_num)
    have hfac : (ξm : ℂ) + (ξp : ℂ) = (ξm : ℂ) * (1 + u) := by
      rw [mul_add, mul_one, show (ξm : ℂ) * u = ((ξm : ℂ) * starRingEnd ℂ (ξm : ℂ)) * (ξp : ℂ)
        by dsimp [u]; ring, self_mul_star_of_norm_eq_one ξm.norm_coe, one_mul]
    rw [← Complex.normSq_eq_norm_sq, show Complex.normSq ((ξm : ℂ) + (ξp : ℂ)) =
        Complex.normSq (1 + u) by
      rw [hfac, Complex.normSq_mul, Complex.normSq_eq_norm_sq (ξm : ℂ), ξm.norm_coe, one_pow,
        one_mul], Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]; nlinarith
  have hc_eq : (1 + u.re) / d = c := by
    rw [show 1 + u.re = d ^ 2 / 2 by linarith]; change (d ^ 2 / 2) / d = d / 2
    field_simp [hd_pos.ne']
  have hconj_μ : starRingEnd ℂ μ =
      (starRingEnd ℂ (ξm : ℂ) + starRingEnd ℂ (ξp : ℂ)) / (d : ℂ) := by
    dsimp [μ, contourMidpoint]; rw [map_div₀, map_add, Complex.conj_ofReal]
  have hμp : starRingEnd ℂ μ * (ξp : ℂ) = (u + 1) / (d : ℂ) := by
    rw [hconj_μ, div_mul_eq_mul_div, hsum_p]
  have hμm : starRingEnd ℂ μ * (ξm : ℂ) = (1 + starRingEnd ℂ u) / (d : ℂ) := by
    rw [hconj_μ, div_mul_eq_mul_div, hsum_m]
  have him_m : (starRingEnd ℂ μ * (ξm : ℂ)).im = -σ := by
    dsimp [σ]; rw [hμp, hμm, Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.add_im,
      Complex.add_im, Complex.one_im, Complex.conj_im, add_zero, zero_add, neg_div]
  have hp_eq : starRingEnd ℂ μ * (ξp : ℂ) = (c : ℂ) + I * (σ : ℂ) := Complex.ext
    (by simp [hμp, Complex.div_ofReal_re, Complex.add_re, Complex.one_re, add_comm, hc_eq])
    (by simp [σ])
  have hm_eq : starRingEnd ℂ μ * (ξm : ℂ) = (c : ℂ) - I * (σ : ℂ) := Complex.ext
    (by simp [hμm, Complex.div_ofReal_re, Complex.add_re, Complex.one_re, Complex.conj_re, hc_eq])
    (by simp [him_m])
  have hsq_p : c ^ 2 + σ ^ 2 = 1 := by
    have hnorm_p : ‖starRingEnd ℂ μ * (ξp : ℂ)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, norm_contourMidpoint h, ξp.norm_coe, mul_one]
    have hns : Complex.normSq (starRingEnd ℂ μ * (ξp : ℂ)) = c ^ 2 + σ ^ 2 := by
      rw [hp_eq, Complex.normSq_apply]; simp [sq]
    rw [Complex.normSq_eq_norm_sq, hnorm_p, one_pow] at hns; exact hns.symm
  have hsq_s0 : σ ^ 2 = (‖(ξp : ℂ) - (ξm : ℂ)‖ / 2) ^ 2 := by
    have hcs := half_norm_add_sq_add_half_norm_sub_sq ξm ξp; dsimp [c] at hsq_p; linarith
  refine ⟨hp_eq, hm_eq, ?_⟩
  rw [← Real.sqrt_sq (abs_nonneg σ), ← Real.sqrt_sq (by positivity :
    0 ≤ ‖(ξp : ℂ) - (ξm : ℂ)‖ / 2), sq_abs, hsq_s0]

/-- Predicate expressing that `u : Circle` lies on the shorter closed arc between `ξm` and `ξp`
(including endpoints). -/
def InShorterClosedArc (ξm ξp u : Circle) : Prop :=
  0 ≤ (starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ)).re ∧
    (‖(ξm : ℂ) + (ξp : ℂ)‖ / 2) *
        |(starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ)).im| ≤
      (‖(ξp : ℂ) - (ξm : ℂ)‖ / 2) * (starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ)).re

/-- Definitional unfolding of `InShorterClosedArc`. -/
theorem inShorterClosedArc_def (ξm ξp u : Circle) :
    InShorterClosedArc ξm ξp u ↔
      0 ≤ (starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ)).re ∧
        (‖(ξm : ℂ) + (ξp : ℂ)‖ / 2) *
            |(starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ)).im| ≤
          (‖(ξp : ℂ) - (ξm : ℂ)‖ / 2) *
            (starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ)).re := Iff.rfl

/-- Predicate expressing that `z : ℂ` lies in the open sector spanned by the shorter arc between
`ξm` and `ξp`. -/
def InShorterOpenSector (ξm ξp : Circle) (z : ℂ) : Prop :=
  0 < (starRingEnd ℂ (contourMidpoint ξm ξp) * z).re ∧
    (‖(ξm : ℂ) + (ξp : ℂ)‖ / 2) *
        |(starRingEnd ℂ (contourMidpoint ξm ξp) * z).im| <
      (‖(ξp : ℂ) - (ξm : ℂ)‖ / 2) * (starRingEnd ℂ (contourMidpoint ξm ξp) * z).re

/-- Definitional unfolding of `InShorterOpenSector`. -/
theorem inShorterOpenSector_def (ξm ξp : Circle) (z : ℂ) :
    InShorterOpenSector ξm ξp z ↔
      0 < (starRingEnd ℂ (contourMidpoint ξm ξp) * z).re ∧
        (‖(ξm : ℂ) + (ξp : ℂ)‖ / 2) *
            |(starRingEnd ℂ (contourMidpoint ξm ξp) * z).im| <
          (‖(ξp : ℂ) - (ξm : ℂ)‖ / 2) *
            (starRingEnd ℂ (contourMidpoint ξm ξp) * z).re := Iff.rfl

/-- Interior contour `Γ(ξ_±, r)` formed by the two radial segments `{ρ ξm, ρ ξp | ρ ∈ [r, 1)}`
and the shorter closed arc `{r u | InShorterClosedArc ξm ξp u}` of radius `r`. -/
def contourGamma (ξm ξp : Circle) (r : ℝ) : Set ℂ :=
  ((fun ρ : ℝ ↦ (ρ : ℂ) * (ξm : ℂ)) '' Ico r 1) ∪
    ((fun ρ : ℝ ↦ (ρ : ℂ) * (ξp : ℂ)) '' Ico r 1) ∪
    {z : ℂ | ∃ u : Circle, InShorterClosedArc ξm ξp u ∧ z = (r : ℂ) * (u : ℂ)}

/-- Definitional unfolding of `contourGamma`. -/
theorem contourGamma_def (ξm ξp : Circle) (r : ℝ) :
    contourGamma ξm ξp r =
      ((fun ρ : ℝ ↦ (ρ : ℂ) * (ξm : ℂ)) '' Ico r 1) ∪
        ((fun ρ : ℝ ↦ (ρ : ℂ) * (ξp : ℂ)) '' Ico r 1) ∪
        {z : ℂ | ∃ u : Circle, InShorterClosedArc ξm ξp u ∧ z = (r : ℂ) * (u : ℂ)} := rfl

/-- Reflection `z ↦ 1 / conj z` across the unit circle (with `0` mapped to `0`). -/
def circleReflect (z : ℂ) : ℂ := (starRingEnd ℂ z)⁻¹

/-- Definitional unfolding of `circleReflect`. -/
theorem circleReflect_def (z : ℂ) : circleReflect z = (starRingEnd ℂ z)⁻¹ := rfl

/-- `circleReflect` is an involution on `ℂ`. -/
@[simp]
theorem circleReflect_circleReflect (z : ℂ) : circleReflect (circleReflect z) = z := by
  simp [circleReflect_def, map_inv₀]

/-- `circleReflect` sends `0` to `0`. -/
@[simp]
theorem circleReflect_zero : circleReflect 0 = 0 := by simp [circleReflect_def]

/-- Norm of `circleReflect z` is `‖z‖⁻¹`. -/
@[simp]
theorem norm_circleReflect (z : ℂ) : ‖circleReflect z‖ = ‖z‖⁻¹ := by simp [circleReflect_def]

/-- Reflection of a real radial multiple of a circle point inverts the real factor. -/
theorem circleReflect_real_mul_circle (ρ : ℝ) (u : Circle) :
    circleReflect ((ρ : ℂ) * (u : ℂ)) = ((ρ⁻¹ : ℝ) : ℂ) * (u : ℂ) := by
  have hu : (starRingEnd ℂ (u : ℂ))⁻¹ = (u : ℂ) :=
    inv_eq_of_mul_eq_one_right (star_mul_self_of_norm_eq_one u.norm_coe)
  rw [circleReflect_def, map_mul, Complex.conj_ofReal, mul_inv, Complex.ofReal_inv, hu, mul_comm]

/-- Exterior reflected contour `Γ^*(ξ_±, r) = {z ∈ ℂ | circleReflect z ∈ contourGamma ξm ξp r}`. -/
def contourGammaStar (ξm ξp : Circle) (r : ℝ) : Set ℂ :=
  {z : ℂ | circleReflect z ∈ contourGamma ξm ξp r}

/-- Definitional unfolding of `contourGammaStar`. -/
theorem contourGammaStar_def (ξm ξp : Circle) (r : ℝ) :
    contourGammaStar ξm ξp r = {z : ℂ | circleReflect z ∈ contourGamma ξm ξp r} := rfl

/-- Characterization of membership in `contourGammaStar`. -/
theorem mem_contourGammaStar_iff {ξm ξp : Circle} {r : ℝ} {z : ℂ} :
    z ∈ contourGammaStar ξm ξp r ↔ circleReflect z ∈ contourGamma ξm ξp r := Iff.rfl

/-- `circleReflect z` lies in `contourGammaStar` iff `z` lies in `contourGamma`. -/
@[simp]
theorem circleReflect_mem_contourGammaStar_iff {ξm ξp : Circle} {r : ℝ} {z : ℂ} :
    circleReflect z ∈ contourGammaStar ξm ξp r ↔ z ∈ contourGamma ξm ξp r := by
  rw [mem_contourGammaStar_iff, circleReflect_circleReflect]

/-- Bounded annular-sector domain `Ω(ξ_±, r) = {z ∈ ℂ | r < ‖z‖ < r⁻¹ ∧ InShorterOpenSector}`. -/
def contourOmega (ξm ξp : Circle) (r : ℝ) : Set ℂ :=
  {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r⁻¹ ∧ InShorterOpenSector ξm ξp z}

/-- Definitional unfolding of `contourOmega`. -/
theorem contourOmega_def (ξm ξp : Circle) (r : ℝ) :
    contourOmega ξm ξp r = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r⁻¹ ∧ InShorterOpenSector ξm ξp z} := rfl

/-- `contourOmega ξm ξp r` is an open subset of `ℂ`. -/
theorem isOpen_contourOmega (ξm ξp : Circle) (r : ℝ) : IsOpen (contourOmega ξm ξp r) := by
  let w : ℂ → ℂ := fun z ↦ starRingEnd ℂ (contourMidpoint ξm ξp) * z
  have hw_cont : Continuous w := continuous_const.mul continuous_id
  rw [show contourOmega ξm ξp r = {z : ℂ | r < ‖z‖} ∩ ({z : ℂ | ‖z‖ < r⁻¹} ∩
      ({z : ℂ | 0 < (w z).re} ∩ {z : ℂ | (‖(ξm : ℂ) + (ξp : ℂ)‖ / 2) * |(w z).im| <
        (‖(ξp : ℂ) - (ξm : ℂ)‖ / 2) * (w z).re})) by
    ext z; simp only [contourOmega_def, inShorterOpenSector_def, mem_inter_iff, mem_ofPred_eq, w]]
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (Complex.continuous_re.comp hw_cont)).inter
        (isOpen_lt (continuous_const.mul (continuous_abs.comp (Complex.continuous_im.comp hw_cont)))
          (continuous_const.mul (Complex.continuous_re.comp hw_cont)))))

/-- `contourOmega ξm ξp r` is bounded in `ℂ`. -/
theorem isBounded_contourOmega (ξm ξp : Circle) (r : ℝ) :
    Bornology.IsBounded (contourOmega ξm ξp r) :=
  Metric.isBounded_ball.subset fun z hz ↦ by
    change dist z 0 < r⁻¹; rw [dist_zero_right]; exact hz.2.1

/-- `contourOmega ξm ξp r` is nonempty when `0 < r < 1`, `ξm ≠ ξp`, and `‖ξp - ξm‖ < 2`. -/
theorem nonempty_contourOmega {ξm ξp : Circle} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hne : ξm ≠ ξp) (hdist : ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2) :
    (contourOmega ξm ξp r).Nonempty := by
  refine ⟨contourMidpoint ξm ξp, ?_⟩
  have hnorm : ‖contourMidpoint ξm ξp‖ = 1 := norm_contourMidpoint hdist
  have hmul : starRingEnd ℂ (contourMidpoint ξm ξp) * contourMidpoint ξm ξp = 1 :=
    star_mul_self_of_norm_eq_one hnorm
  have hs₀_pos : 0 < ‖(ξp : ℂ) - (ξm : ℂ)‖ / 2 :=
    half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq ↦ hne (Subtype.ext heq.symm))))
  refine ⟨by rw [hnorm]; exact hr1, by rw [hnorm]; exact one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩, ?_⟩
  rw [inShorterOpenSector_def, hmul, Complex.one_re, Complex.one_im, abs_zero, mul_zero, mul_one]
  exact ⟨zero_lt_one, hs₀_pos⟩

/-- Points of `contourGamma ξm ξp r` lie in the annulus `r ≤ ‖z‖ < 1` when `0 < r < 1`. -/
theorem mem_ball_of_mem_contourGamma {ξm ξp : Circle} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ contourGamma ξm ξp r) : r ≤ ‖z‖ ∧ ‖z‖ < 1 := by
  rcases hz with (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩) | ⟨u, _, rfl⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0.le.trans hρ.1), ξm.norm_coe, mul_one]
    exact hρ
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0.le.trans hρ.1), ξp.norm_coe, mul_one]
    exact hρ
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, u.norm_coe, mul_one]
    exact ⟨le_rfl, hr1⟩

/-- Points of `contourGammaStar ξm ξp r` lie in `1 < ‖w‖ ≤ r⁻¹` when `0 < r < 1`. -/
theorem mem_ext_of_mem_contourGammaStar {ξm ξp : Circle} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {w : ℂ} (hw : w ∈ contourGammaStar ξm ξp r) : 1 < ‖w‖ ∧ ‖w‖ ≤ r⁻¹ := by
  obtain ⟨hr_le, h_lt⟩ := mem_ball_of_mem_contourGamma hr0 hr1 hw
  rw [norm_circleReflect] at hr_le h_lt
  have hw0 : 0 < ‖w‖ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (norm_nonneg _), inv_zero] at hr_le; linarith
  exact ⟨(inv_lt_one_iff₀.mp h_lt).resolve_left hw0.not_ge, (le_inv_comm₀ hr0 hw0).mp hr_le⟩

/-- `0` does not lie in the closure of `contourOmega ξm ξp r` whenever `0 < r`. -/
theorem zero_notMem_closure_contourOmega (ξm ξp : Circle) {r : ℝ} (hr : 0 < r) :
    (0 : ℂ) ∉ closure (contourOmega ξm ξp r) := fun h0 ↦ by
  have hle : r ≤ ‖(0 : ℂ)‖ :=
    ((isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr
      fun (z : ℂ) (hz : z ∈ contourOmega ξm ξp r) ↦ hz.1.le) h0
  rw [norm_zero] at hle; linarith

/-- The frontier of `contourOmega ξm ξp r` is contained in
`contourGamma ξm ξp r ∪ {(ξm : ℂ), (ξp : ℂ)} ∪ contourGammaStar ξm ξp r`. -/
theorem frontier_contourOmega_subset {ξm ξp : Circle} {r : ℝ} (hr0 : 0 < r)
    (hdist : ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2) :
    frontier (contourOmega ξm ξp r) ⊆
      contourGamma ξm ξp r ∪ {(ξm : ℂ), (ξp : ℂ)} ∪ contourGammaStar ξm ξp r := by
  let μ := contourMidpoint ξm ξp; let w : ℂ → ℂ := fun z ↦ starRingEnd ℂ μ * z
  let c : ℝ := ‖(ξm : ℂ) + (ξp : ℂ)‖ / 2; let s₀ : ℝ := ‖(ξp : ℂ) - (ξm : ℂ)‖ / 2
  have hc_pos : 0 < c := half_pos (norm_add_pos_of_norm_sub_lt_two hdist)
  have hcs : c ^ 2 + s₀ ^ 2 = 1 := half_norm_add_sq_add_half_norm_sub_sq ξm ξp
  have hw_cont : Continuous w := continuous_const.mul continuous_id
  let K : Set ℂ :=
    {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹ ∧ 0 ≤ (w z).re ∧ c * |(w z).im| ≤ s₀ * (w z).re}
  have hK_closed : IsClosed K := by
    rw [show K = {z : ℂ | r ≤ ‖z‖} ∩ ({z : ℂ | ‖z‖ ≤ r⁻¹} ∩
        ({z : ℂ | 0 ≤ (w z).re} ∩ {z : ℂ | c * |(w z).im| ≤ s₀ * (w z).re})) by
      ext z; simp only [K, mem_inter_iff, mem_ofPred_eq]]
    exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const (Complex.continuous_re.comp hw_cont)).inter
          (isClosed_le
            (continuous_const.mul (continuous_abs.comp (Complex.continuous_im.comp hw_cont)))
            (continuous_const.mul (Complex.continuous_re.comp hw_cont)))))
  intro z hz
  rw [frontier_eq_closure_inter_closure, mem_inter_iff] at hz
  have hz_not : z ∉ contourOmega ξm ξp r := fun hmem ↦ by
    have hz_cl_c : z ∈ closure (contourOmega ξm ξp r)ᶜ := hz.2
    rw [(isOpen_contourOmega ξm ξp r).isClosed_compl.closure_eq] at hz_cl_c; exact hz_cl_c hmem
  have hzK : z ∈ K :=
    (hK_closed.closure_subset_iff.mpr fun (y : ℂ) (hy : y ∈ contourOmega ξm ξp r) ↦
      ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩) hz.1
  rcases hzK with ⟨hz_r, hz_rinv, hre_nn, him_le⟩
  have hz_pos : 0 < ‖z‖ := hr0.trans_le hz_r
  have hμ_norm : ‖μ‖ = 1 := norm_contourMidpoint hdist
  have hw_norm : ‖w z‖ = ‖z‖ := by
    rw [show w z = starRingEnd ℂ μ * z from rfl, norm_mul, Complex.norm_conj, hμ_norm, one_mul]
  have hre_pos : 0 < (w z).re := by
    refine lt_of_le_of_ne hre_nn fun h0 ↦ ?_
    have him0 : c * |(w z).im| ≤ 0 := by rw [← h0, mul_zero] at him_le; exact him_le
    have hw0 : w z = 0 := Complex.ext h0.symm
      (abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right him0 hc_pos) (abs_nonneg _)))
    rw [hw0, norm_zero] at hw_norm; linarith
  set ρ : ℝ := ‖z‖
  set u : Circle := ⟨z / (ρ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne'])⟩
  have hz_eq : z = (ρ : ℂ) * (u : ℂ) := by
    dsimp [u, ρ]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
  have hwu : w z = (ρ : ℂ) * (starRingEnd ℂ μ * (u : ℂ)) := by dsimp [w]; rw [hz_eq]; ring
  have hwu_re : (w z).re = ρ * (starRingEnd ℂ μ * (u : ℂ)).re := by rw [hwu, Complex.re_ofReal_mul]
  have hwu_im : (w z).im = ρ * (starRingEnd ℂ μ * (u : ℂ)).im := by rw [hwu, Complex.im_ofReal_mul]
  have hwu_re_pos : 0 < (starRingEnd ℂ μ * (u : ℂ)).re :=
    pos_of_mul_pos_right (hwu_re ▸ hre_pos) hz_pos.le
  have hu_arc : InShorterClosedArc ξm ξp u := by
    refine ⟨hwu_re_pos.le, ?_⟩
    rw [hwu_re, hwu_im, abs_mul, abs_of_pos hz_pos] at him_le; dsimp only [c, s₀] at him_le ⊢
    exact (mul_le_mul_iff_right₀ hz_pos).mp (by linarith)
  rcases eq_or_lt_of_le hz_r with h_eq_r | h_gt_r
  · left; left; right; exact ⟨u, hu_arc, by rw [hz_eq, ← h_eq_r]⟩
  rcases eq_or_lt_of_le hz_rinv with h_eq_rinv | h_lt_rinv
  · right; rw [mem_contourGammaStar_iff, hz_eq, h_eq_rinv, circleReflect_real_mul_circle, inv_inv]
    right; exact ⟨u, hu_arc, rfl⟩
  have h_eq_cone : c * |(w z).im| = s₀ * (w z).re :=
    le_antisymm him_le (le_of_not_gt fun hlt ↦ hz_not ⟨h_gt_r, h_lt_rinv, hre_pos, hlt⟩)
  have hu_cone : c * |(starRingEnd ℂ μ * (u : ℂ)).im| =
      s₀ * (starRingEnd ℂ μ * (u : ℂ)).re := by
    rw [hwu_re, hwu_im, abs_mul, abs_of_pos hz_pos] at h_eq_cone
    exact mul_left_cancel₀ hz_pos.ne' (by linarith)
  set wu : ℂ := starRingEnd ℂ μ * (u : ℂ)
  have hwu_sq : wu.re ^ 2 + wu.im ^ 2 = 1 := by
    have hwu_norm : ‖wu‖ = 1 := by
      dsimp [wu]; rw [norm_mul, Complex.norm_conj, hμ_norm, u.norm_coe, mul_one]
    simpa [Complex.normSq_apply, sq] using
      (Complex.normSq_eq_norm_sq wu).trans (by rw [hwu_norm]; norm_num)
  have hsq_eq : (c * |wu.im|) ^ 2 = (s₀ * wu.re) ^ 2 := by rw [hu_cone]
  rw [mul_pow, mul_pow, sq_abs] at hsq_eq
  have hwu_re : wu.re = c := by
    have hwu_re_sq : wu.re ^ 2 = c ^ 2 := by nlinarith [hcs, hwu_sq, hsq_eq]
    rcases mul_eq_zero.mp (by linarith : (wu.re - c) * (wu.re + c) = 0) with h | h
    · linarith
    · linarith [hwu_re_pos]
  have hwu_im_abs : |wu.im| = s₀ :=
    mul_left_cancel₀ hc_pos.ne' (by calc c * |wu.im| = s₀ * wu.re := hu_cone
      _ = c * s₀ := by rw [hwu_re, mul_comm])
  obtain ⟨hμp, hμm, hσ⟩ := conj_contourMidpoint_mul_endpoints hdist
  have hwu_end : wu = starRingEnd ℂ μ * (ξm : ℂ) ∨ wu = starRingEnd ℂ μ * (ξp : ℂ) := by
    rcases abs_eq_abs.mp (hwu_im_abs.trans hσ.symm) with h | h
    · exact Or.inr (by rw [hμp]; apply Complex.ext <;> simp [c, hwu_re, h])
    · exact Or.inl (by rw [hμm]; apply Complex.ext <;> simp [c, hwu_re, h])
  have hu_end : u = ξm ∨ u = ξp := by
    have hμ_inv : μ * starRingEnd ℂ μ = 1 := self_mul_star_of_norm_eq_one hμ_norm
    rcases hwu_end with h | h
    · left; ext; calc (u : ℂ) = (μ * starRingEnd ℂ μ) * (u : ℂ) := by rw [hμ_inv, one_mul]
        _ = μ * (starRingEnd ℂ μ * (ξm : ℂ)) := by dsimp [wu] at h; rw [← h]; ring
        _ = (ξm : ℂ) := by rw [← mul_assoc, hμ_inv, one_mul]
    · right; ext; calc (u : ℂ) = (μ * starRingEnd ℂ μ) * (u : ℂ) := by rw [hμ_inv, one_mul]
        _ = μ * (starRingEnd ℂ μ * (ξp : ℂ)) := by dsimp [wu] at h; rw [← h]; ring
        _ = (ξp : ℂ) := by rw [← mul_assoc, hμ_inv, one_mul]
  rcases lt_trichotomy ρ 1 with hρ_lt | hρ_eq | hρ_gt
  · left; left; left; rcases hu_end with rfl | rfl
    · exact Or.inl ⟨ρ, ⟨hz_r, hρ_lt⟩, hz_eq.symm⟩
    · exact Or.inr ⟨ρ, ⟨hz_r, hρ_lt⟩, hz_eq.symm⟩
  · left; right; rcases hu_end with rfl | rfl <;> simp [hz_eq, hρ_eq]
  · right; rw [mem_contourGammaStar_iff, hz_eq, circleReflect_real_mul_circle]
    have hρ_inv_lo : r ≤ ρ⁻¹ := (le_inv_comm₀ hr0 (zero_lt_one.trans hρ_gt)).mpr hz_rinv
    left; rcases hu_end with rfl | rfl
    · exact Or.inl ⟨ρ⁻¹, ⟨hρ_inv_lo, inv_lt_one_of_one_lt₀ hρ_gt⟩, rfl⟩
    · exact Or.inr ⟨ρ⁻¹, ⟨hρ_inv_lo, inv_lt_one_of_one_lt₀ hρ_gt⟩, rfl⟩

/-! ### 2. Inner-Disk Containment in `contourOmega` -/

private lemma sin_gt_of_chord_bounds {zeta : Circle} {r R_out θ : ℝ}
    (hr_lo : 1 / 2 ≤ r) (hr_hi : r < 1) (hθ : θ ∈ Ioo 0 (π / 2))
    (hlo : 1 - r ≤ ‖((zeta * Circle.exp θ : Circle) : ℂ) - (zeta : ℂ)‖)
    (hhi : ‖((zeta * Circle.exp θ : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r))
    (hR1 : R_out ≤ (23 / 25) * (1 - r)) :
    R_out < Real.sin θ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  rw [norm_circle_mul_exp_sub, abs_of_pos hsin_pos] at hlo hhi
  have hcos_ge : Real.sqrt (55 / 64) ≤ Real.cos (θ / 2) := by
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    have hsq := pow_le_pow_left₀ hsin_pos.le (by linarith : Real.sin (θ / 2) ≤ 3 / 8) 2
    rw [← Real.sqrt_sq hcos_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h23_lt : (23 / 25 : ℝ) < Real.sqrt (55 / 64) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 25)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  calc R_out ≤ (23 / 25) * (1 - r) := hR1
    _ < Real.sqrt (55 / 64) * (1 - r) := mul_lt_mul_of_pos_right h23_lt (sub_pos.mpr hr_hi)
    _ = (1 - r) * Real.sqrt (55 / 64) := mul_comm _ _
    _ ≤ (2 * Real.sin (θ / 2)) * Real.cos (θ / 2) :=
      mul_le_mul hlo hcos_ge (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sin θ := by simpa [two_mul, mul_assoc] using (Real.sin_two_mul (θ / 2)).symm

private lemma abs_star_mul_circle_exp_im_sub_le {zeta : Circle} {z : ℂ} {φ R_out : ℝ}
    (hz : ‖z - (zeta : ℂ)‖ ≤ R_out) :
    |(starRingEnd ℂ ((zeta * Circle.exp φ : Circle) : ℂ) * z).im - Real.sin (-φ)| ≤ R_out := by
  set v : ℂ := starRingEnd ℂ (zeta : ℂ) * (z - (zeta : ℂ))
  have hv_norm : ‖v‖ ≤ R_out := by
    dsimp [v]; rw [norm_mul, Complex.norm_conj, zeta.norm_coe, one_mul]; exact hz
  have hid : starRingEnd ℂ ((zeta * Circle.exp φ : Circle) : ℂ) * z =
      (Circle.exp (-φ) : ℂ) + (Circle.exp (-φ) : ℂ) * v := by
    have hexp_conj : starRingEnd ℂ (Circle.exp φ : ℂ) = (Circle.exp (-φ) : ℂ) := by
      rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
    have hzv : starRingEnd ℂ (zeta : ℂ) * z = 1 + v := by
      dsimp [v]; rw [mul_sub, star_mul_self_of_norm_eq_one zeta.norm_coe]; ring
    rw [Circle.coe_mul, map_mul, hexp_conj,
      show (starRingEnd ℂ (zeta : ℂ) * (Circle.exp (-φ) : ℂ)) * z =
        (Circle.exp (-φ) : ℂ) * (starRingEnd ℂ (zeta : ℂ) * z) by ring, hzv, mul_add, mul_one]
  rw [hid, Complex.add_im, circleExp_im, add_sub_cancel_left]
  exact (Complex.abs_im_le_norm _).trans
    (by rw [norm_mul, (Circle.exp (-φ)).norm_coe, one_mul]; exact hv_norm)

/-- Under `1 / 2 ≤ r < 1` and endpoint chord bounds `[1 - r, (3 / 2)(1 - r)]` around `zeta`,
the closed disk `closedBall (zeta : ℂ) R_out` of radius `R_out ≤ (23 / 25)(1 - r)` is contained in
the bounded annular-sector domain `contourOmega ξm ξp r`. -/
theorem closedBall_subset_contourOmega {zeta : Circle} {r R_out : ℝ}
    (hr_lo : 1 / 2 ≤ r) (hr_hi : r < 1)
    {θm θp : ℝ} (hθm : θm ∈ Ioo 0 (π / 2)) (hθp : θp ∈ Ioo 0 (π / 2))
    (hm_lo : 1 - r ≤ ‖((zeta * Circle.exp (-θm) : Circle) : ℂ) - (zeta : ℂ)‖)
    (hm_hi : ‖((zeta * Circle.exp (-θm) : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r))
    (hp_lo : 1 - r ≤ ‖((zeta * Circle.exp θp : Circle) : ℂ) - (zeta : ℂ)‖)
    (hp_hi : ‖((zeta * Circle.exp θp : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r))
    (hR1 : R_out ≤ (23 / 25) * (1 - r)) :
    closedBall (zeta : ℂ) R_out ⊆
      contourOmega (zeta * Circle.exp (-θm)) (zeta * Circle.exp θp) r := by
  set ξm : Circle := zeta * Circle.exp (-θm); set ξp : Circle := zeta * Circle.exp θp
  have hm_lo' : 1 - r ≤ ‖((zeta * Circle.exp θm : Circle) : ℂ) - (zeta : ℂ)‖ := by
    rw [norm_circle_mul_exp_sub, neg_div, Real.sin_neg, abs_neg] at hm_lo
    rwa [norm_circle_mul_exp_sub]
  have hm_hi' : ‖((zeta * Circle.exp θm : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r) := by
    rw [norm_circle_mul_exp_sub, neg_div, Real.sin_neg, abs_neg] at hm_hi
    rwa [norm_circle_mul_exp_sub]
  have hsin_m := sin_gt_of_chord_bounds hr_lo hr_hi hθm hm_lo' hm_hi' hR1
  have hsin_p := sin_gt_of_chord_bounds hr_lo hr_hi hθp hp_lo hp_hi hR1
  have hdist_lt2 : ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2 := by
    have h1 := norm_sub_le ((ξp : ℂ) - (zeta : ℂ)) ((ξm : ℂ) - (zeta : ℂ))
    rw [show ((ξp : ℂ) - (zeta : ℂ)) - ((ξm : ℂ) - (zeta : ℂ)) = (ξp : ℂ) - (ξm : ℂ) by ring] at h1
    linarith [hr_lo, hr_hi]
  have hσ_pos : 0 < (starRingEnd ℂ (contourMidpoint ξm ξp) * (ξp : ℂ)).im := by
    set d : ℝ := ‖(ξm : ℂ) + (ξp : ℂ)‖
    have hd_pos : 0 < d := norm_add_pos_of_norm_sub_lt_two hdist_lt2
    have hconj : starRingEnd ℂ (contourMidpoint ξm ξp) * (ξp : ℂ) =
        ((starRingEnd ℂ (ξm : ℂ) * (ξp : ℂ)) + 1) / (d : ℂ) := by
      rw [contourMidpoint_def, map_div₀, map_add, Complex.conj_ofReal, div_mul_eq_mul_div,
        add_mul, star_mul_self_of_norm_eq_one ξp.norm_coe]
    have hmp : starRingEnd ℂ (ξm : ℂ) * (ξp : ℂ) = (Circle.exp (θm + θp) : ℂ) := by
      have hexp_conj : starRingEnd ℂ (Circle.exp (-θm) : ℂ) = (Circle.exp θm : ℂ) := by
        rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
      rw [show (ξm : ℂ) = (zeta : ℂ) * (Circle.exp (-θm) : ℂ) from Circle.coe_mul _ _,
        show (ξp : ℂ) = (zeta : ℂ) * (Circle.exp θp : ℂ) from Circle.coe_mul _ _,
        map_mul, hexp_conj, Circle.coe_exp, Circle.coe_exp, Circle.coe_exp,
        show (starRingEnd ℂ (zeta : ℂ) * Complex.exp ((θm : ℂ) * I)) *
            ((zeta : ℂ) * Complex.exp ((θp : ℂ) * I)) =
          (starRingEnd ℂ (zeta : ℂ) * (zeta : ℂ)) *
            (Complex.exp ((θm : ℂ) * I) * Complex.exp ((θp : ℂ) * I)) by ring,
        star_mul_self_of_norm_eq_one zeta.norm_coe, one_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hconj, Complex.div_ofReal_im, Complex.add_im, Complex.one_im, add_zero, hmp, circleExp_im]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθm.1, hθp.1])
      (by linarith [hθm.2, hθp.2])) hd_pos
  obtain ⟨hμp, hμm, _⟩ := conj_contourMidpoint_mul_endpoints hdist_lt2
  set μ : ℂ := contourMidpoint ξm ξp
  set c : ℝ := ‖(ξm : ℂ) + (ξp : ℂ)‖ / 2; set s₀ : ℝ := ‖(ξp : ℂ) - (ξm : ℂ)‖ / 2
  have hσ_eq : (starRingEnd ℂ μ * (ξp : ℂ)).im = s₀ := by rwa [← abs_of_pos hσ_pos]
  have hμp' : starRingEnd ℂ μ * (ξp : ℂ) = (c : ℂ) + I * (s₀ : ℂ) := by rw [hμp, hσ_eq]
  have hμm' : starRingEnd ℂ μ * (ξm : ℂ) = (c : ℂ) - I * (s₀ : ℂ) := by rw [hμm, hσ_eq]
  have hc_pos : 0 < c := half_pos (norm_add_pos_of_norm_sub_lt_two hdist_lt2)
  have hμ_inv : μ * starRingEnd ℂ μ = 1 :=
    self_mul_star_of_norm_eq_one (norm_contourMidpoint hdist_lt2)
  intro z hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hr_pos : 0 < r := by linarith
  have hz_gt_r : r < ‖z‖ := by
    have htri := norm_sub_le z (z - (zeta : ℂ)); rw [sub_sub_cancel, zeta.norm_coe] at htri
    linarith [hz, hR1]
  have hz_lt_rinv : ‖z‖ < r⁻¹ := by
    have htri := norm_add_le (zeta : ℂ) (z - (zeta : ℂ))
    rw [add_sub_cancel, zeta.norm_coe] at htri
    have h2 : 2 - r < r⁻¹ := by
      rw [← one_div, lt_div_iff₀ hr_pos]; nlinarith [sq_pos_of_pos (sub_pos.mpr hr_hi)]
    linarith [hz, hR1, sub_pos.mpr hr_hi]
  have him_m_pos : 0 < (starRingEnd ℂ (ξm : ℂ) * z).im := by
    have hb := abs_star_mul_circle_exp_im_sub_le (φ := -θm) hz
    rw [neg_neg] at hb; linarith [(abs_le.mp hb).1]
  have him_p_neg : (starRingEnd ℂ (ξp : ℂ) * z).im < 0 := by
    have hb := abs_star_mul_circle_exp_im_sub_le (φ := θp) hz
    rw [Real.sin_neg] at hb; linarith [(abs_le.mp hb).2]
  set w : ℂ := starRingEnd ℂ μ * z
  have hm_w : starRingEnd ℂ (ξm : ℂ) * z = ((c : ℂ) + I * (s₀ : ℂ)) * w := by
    have h1 : starRingEnd ℂ (ξm : ℂ) * μ = (c : ℂ) + I * (s₀ : ℂ) := by
      calc starRingEnd ℂ (ξm : ℂ) * μ
          = starRingEnd ℂ (starRingEnd ℂ μ * (ξm : ℂ)) := by simp [map_mul, mul_comm]
        _ = (c : ℂ) + I * (s₀ : ℂ) := by rw [hμm']; simp [Complex.conj_ofReal]
    rw [show starRingEnd ℂ (ξm : ℂ) * z = (starRingEnd ℂ (ξm : ℂ) * μ) * w by
      dsimp [w]; rw [← mul_assoc, mul_assoc _ μ, hμ_inv, mul_one], h1]
  have hp_w : starRingEnd ℂ (ξp : ℂ) * z = ((c : ℂ) - I * (s₀ : ℂ)) * w := by
    have h1 : starRingEnd ℂ (ξp : ℂ) * μ = (c : ℂ) - I * (s₀ : ℂ) := by
      calc starRingEnd ℂ (ξp : ℂ) * μ
          = starRingEnd ℂ (starRingEnd ℂ μ * (ξp : ℂ)) := by simp [map_mul, mul_comm]
        _ = (c : ℂ) - I * (s₀ : ℂ) := by rw [hμp']; simp [Complex.conj_ofReal]; ring
    rw [show starRingEnd ℂ (ξp : ℂ) * z = (starRingEnd ℂ (ξp : ℂ) * μ) * w by
      dsimp [w]; rw [← mul_assoc, mul_assoc _ μ, hμ_inv, mul_one], h1]
  have him_m_eq : (starRingEnd ℂ (ξm : ℂ) * z).im = c * w.im + s₀ * w.re := by
    rw [hm_w]; simp [Complex.mul_im, Complex.add_re, Complex.add_im]
  have him_p_eq : (starRingEnd ℂ (ξp : ℂ) * z).im = c * w.im - s₀ * w.re := by
    rw [hp_w]; simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
  have h1 : -(s₀ * w.re) < c * w.im := by linarith
  have h2 : c * w.im < s₀ * w.re := by linarith
  have h_abs_lt : c * |w.im| < s₀ * w.re := by
    rw [← abs_of_pos hc_pos, ← abs_mul]; exact abs_lt.mpr ⟨h1, h2⟩
  exact ⟨hz_gt_r, hz_lt_rinv, by nlinarith [h1.trans h2], h_abs_lt⟩

end ContourGeometry

/-! ### 3. Lemma 4 (`\ref{l1}`): Arc Selection via Maximal Bounds -/

section LemmaOne

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos two_pos]
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
      ≤ 2 * |(x - y) / 2| * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = |x - y| := by rw [mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma chord_band_of_mem_Icc (zeta : Circle) {r θ : ℝ} (hr_lo : 1 / 2 ≤ r) (hr_hi : r < 1)
    (hθ : θ ∈ Icc (2 * Real.arcsin ((1 - r) / 2)) (2 * Real.arcsin (3 * (1 - r) / 4)))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    1 - r ≤ ‖((zeta * Circle.exp (s * θ) : Circle) : ℂ) - (zeta : ℂ)‖ ∧
      ‖((zeta * Circle.exp (s * θ) : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r) := by
  set θ₁ := 2 * Real.arcsin ((1 - r) / 2); set θ₂ := 2 * Real.arcsin (3 * (1 - r) / 4)
  change θ₁ ≤ θ ∧ θ ≤ θ₂ at hθ
  have hθ₁_pos : 0 < θ₁ := mul_pos two_pos (Real.arcsin_pos.mpr (by linarith))
  have hθ₂_lt : θ₂ < π / 3 := by
    have ha := Real.arcsin_lt_arcsin (by linarith : (-1 : ℝ) ≤ 3 * (1 - r) / 4)
      (by linarith : 3 * (1 - r) / 4 < 1 / 2) (by norm_num)
    rw [arcsin_half_eq] at ha; dsimp [θ₂]; linarith
  have hθ_nn : 0 ≤ θ := hθ₁_pos.le.trans hθ.1
  have hθ_lt_pi : θ < π := (hθ.2.trans_lt hθ₂_lt).trans (by linarith [Real.pi_pos])
  have hsin_eq : |Real.sin (s * θ / 2)| = Real.sin (θ / 2) := by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
    · rw [neg_one_mul, neg_div, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
  rw [norm_circle_mul_exp_sub, hsin_eq]
  have h1 : Real.sin (θ₁ / 2) ≤ Real.sin (θ / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, hθ₁_pos]) (by linarith [hθ_lt_pi]) (by linarith [hθ.1])
  have h2 : Real.sin (θ / 2) ≤ Real.sin (θ₂ / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, hθ_nn]) (by linarith [hθ₂_lt]) (by linarith [hθ.2])
  have hsin1 : Real.sin (θ₁ / 2) = (1 - r) / 2 := by
    rw [show θ₁ / 2 = Real.arcsin ((1 - r) / 2) by dsimp [θ₁]; ring]
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hsin2 : Real.sin (θ₂ / 2) = 3 * (1 - r) / 4 := by
    rw [show θ₂ / 2 = Real.arcsin (3 * (1 - r) / 4) by dsimp [θ₂]; ring]
    exact Real.sin_arcsin (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma circleLebesgueMeasure_exp_image_Icc_sub {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbπ : b ≤ π) :
    ENNReal.ofReal ((b - a) / (2 * π)) ≤ circleLebesgueMeasure (Circle.exp '' Icc a b) := by
  have hsub : Circle.exp '' Icc (-b) b ⊆
      (Circle.exp '' Icc (-b) (-a)) ∪ (Circle.exp '' Icc (-a) a) ∪ (Circle.exp '' Icc a b) := by
    rintro _ ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
    rcases le_total θ (-a) with h1 | h1
    · exact Or.inl (Or.inl ⟨θ, ⟨hθ1, h1⟩, rfl⟩)
    · rcases le_total θ a with h2 | h2
      · exact Or.inl (Or.inr ⟨θ, ⟨h1, h2⟩, rfl⟩)
      · exact Or.inr ⟨θ, ⟨h2, hθ2⟩, rfl⟩
  have hm_neg : circleLebesgueMeasure (Circle.exp '' Icc (-b) (-a)) =
      circleLebesgueMeasure (Circle.exp '' Icc a b) := by
    rw [show Circle.exp '' Icc (-b) (-a) = (fun u : Circle ↦ u⁻¹) ⁻¹' (Circle.exp '' Icc a b) by
      ext u; simp only [mem_preimage, mem_image, mem_Icc]
      exact ⟨fun ⟨θ, ⟨h1, h2⟩, hu⟩ ↦ ⟨-θ, ⟨by linarith, by linarith⟩, by rw [Circle.exp_neg, hu]⟩,
        fun ⟨θ, ⟨h1, h2⟩, hu⟩ ↦
          ⟨-θ, ⟨by linarith, by linarith⟩, by rw [Circle.exp_neg, hu, inv_inv]⟩⟩]
    exact measurePreserving_inv_circleLebesgueMeasure.measure_preimage
      (isCompact_Icc.image Circle.exp.continuous).isClosed.measurableSet.nullMeasurableSet
  have hμ_le : circleLebesgueMeasure (Circle.exp '' Icc (-b) b) ≤
      circleLebesgueMeasure (Circle.exp '' Icc (-a) a) +
        2 * circleLebesgueMeasure (Circle.exp '' Icc a b) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl) |>.trans_eq (by rw [hm_neg]; ring))
  rw [circleLebesgueMeasure_exp_image_Icc (ha0.trans hab) hbπ,
    circleLebesgueMeasure_exp_image_Icc ha0 (hab.trans hbπ)] at hμ_le
  have hsub_le := tsub_le_iff_left.mpr hμ_le
  rw [← ENNReal.ofReal_sub _ (div_nonneg ha0 Real.pi_pos.le)] at hsub_le
  rw [show ENNReal.ofReal ((b - a) / (2 * π)) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (b / π - a / π) by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
  calc (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (b / π - a / π)
      ≤ (2 : ℝ≥0∞)⁻¹ * (2 * circleLebesgueMeasure (Circle.exp '' Icc a b)) :=
        mul_le_mul_right hsub_le _
    _ = circleLebesgueMeasure (Circle.exp '' Icc a b) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma circleArcMeasure_band_ge (zeta : Circle) {r : ℝ}
    (hr_lo : 1 / 2 ≤ r) (hr_hi : r < 1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let R : ℝ := 2 * (1 - r)
    let θ₁ : ℝ := 2 * Real.arcsin ((1 - r) / 2)
    let θ₂ : ℝ := 2 * Real.arcsin (3 * (1 - r) / 4)
    0 < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < π / 3 ∧
      ((fun θ ↦ zeta * Circle.exp (s * θ)) '' Icc θ₁ θ₂ ⊆ closedBall zeta R) ∧
      ENNReal.ofReal (1 / (4 * π)) ≤
        circleArcMeasure zeta R
          {x : {u : Circle // u ∈ closedBall zeta R} |
            x.1 ∈ (fun θ ↦ zeta * Circle.exp (s * θ)) '' Icc θ₁ θ₂} := by
  intro R θ₁ θ₂
  have hδ_pos : 0 < 1 - r := sub_pos.mpr hr_hi
  have hθ₁_pos : 0 < θ₁ := mul_pos two_pos (Real.arcsin_pos.mpr (by positivity))
  have hθ₁_lt : θ₁ < θ₂ :=
    mul_lt_mul_of_pos_left (Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)) two_pos
  have hθ₂_lt : θ₂ < π / 3 := by
    have ha := Real.arcsin_lt_arcsin (by linarith : (-1 : ℝ) ≤ 3 * (1 - r) / 4)
      (by linarith : 3 * (1 - r) / 4 < 1 / 2) (by norm_num)
    rw [arcsin_half_eq] at ha; dsimp [θ₂]; linarith
  have hR_pos : 0 < R := by positivity
  have hsub_ball : (fun θ ↦ zeta * Circle.exp (s * θ)) '' Icc θ₁ θ₂ ⊆ closedBall zeta R := by
    rintro _ ⟨θ, hθ, rfl⟩; rw [Metric.mem_closedBall]
    change dist ((zeta * Circle.exp (s * θ) : Circle) : ℂ) (zeta : ℂ) ≤ R; rw [Complex.dist_eq]
    linarith [(chord_band_of_mem_Icc zeta hr_lo hr_hi hθ s hs).2]
  have hgap : (1 - r) / 2 ≤ θ₂ - θ₁ := by
    have hsin1 : Real.sin (θ₁ / 2) = (1 - r) / 2 := by
      rw [show θ₁ / 2 = Real.arcsin ((1 - r) / 2) by dsimp [θ₁]; ring]
      exact Real.sin_arcsin (by linarith) (by linarith)
    have hsin2 : Real.sin (θ₂ / 2) = 3 * (1 - r) / 4 := by
      rw [show θ₂ / 2 = Real.arcsin (3 * (1 - r) / 4) by dsimp [θ₂]; ring]
      exact Real.sin_arcsin (by linarith) (by linarith)
    have hlip := abs_sin_sub_sin_le (θ₂ / 2) (θ₁ / 2)
    rw [hsin2, hsin1, abs_of_pos (by linarith), abs_of_pos (by linarith)] at hlip; linarith
  have hμ_exp : ENNReal.ofReal ((1 - r) / (4 * π)) ≤
      circleLebesgueMeasure (Circle.exp '' Icc θ₁ θ₂) :=
    (ENNReal.ofReal_le_ofReal (by
      calc (1 - r) / (4 * π) = ((1 - r) / 2) / (2 * π) := by ring
        _ ≤ (θ₂ - θ₁) / (2 * π) := by gcongr)).trans
      (circleLebesgueMeasure_exp_image_Icc_sub hθ₁_pos.le hθ₁_lt.le
        (hθ₂_lt.le.trans (by linarith [Real.pi_pos])))
  have hμ_img : circleLebesgueMeasure ((fun θ ↦ zeta * Circle.exp (s * θ)) '' Icc θ₁ θ₂) =
      circleLebesgueMeasure (Circle.exp '' Icc θ₁ θ₂) := by
    rcases hs with rfl | rfl
    · rw [show (fun θ ↦ zeta * Circle.exp (1 * θ)) '' Icc θ₁ θ₂ =
          (fun u : Circle ↦ zeta⁻¹ * u) ⁻¹' (Circle.exp '' Icc θ₁ θ₂) by
        ext u; simp only [mem_preimage, mem_image, mem_Icc, one_mul]
        exact ⟨fun ⟨θ, hθ, hu⟩ ↦ ⟨θ, hθ, by rw [← hu, inv_mul_cancel_left]⟩,
          fun ⟨θ, hθ, hu⟩ ↦ ⟨θ, hθ, by rw [hu, mul_inv_cancel_left]⟩⟩]
      exact (measurePreserving_mul_circleLebesgueMeasure zeta⁻¹).measure_preimage
        (isCompact_Icc.image Circle.exp.continuous).isClosed.measurableSet.nullMeasurableSet
    · rw [show (fun θ ↦ zeta * Circle.exp (-1 * θ)) '' Icc θ₁ θ₂ =
          (fun u : Circle ↦ u⁻¹) ⁻¹' ((fun u : Circle ↦ zeta * u) ⁻¹'
            (Circle.exp '' Icc θ₁ θ₂)) by
        ext u; simp only [mem_preimage, mem_image, mem_Icc, neg_one_mul]
        exact ⟨fun ⟨θ, hθ, hu⟩ ↦ ⟨θ, hθ, by
            rw [← hu, mul_inv_rev, Circle.exp_neg, inv_inv, mul_comm (Circle.exp θ) zeta⁻¹,
              mul_inv_cancel_left]⟩,
          fun ⟨θ, hθ, hu⟩ ↦ ⟨θ, hθ, by
            have h := congrArg Inv.inv hu
            rw [mul_inv_rev, inv_inv, ← Circle.exp_neg, mul_comm] at h
            rw [h, mul_inv_cancel_left]⟩⟩]
      have hm2 : circleLebesgueMeasure ((fun u : Circle ↦ zeta * u) ⁻¹'
            (Circle.exp '' Icc θ₁ θ₂)) = circleLebesgueMeasure (Circle.exp '' Icc θ₁ θ₂) :=
        (measurePreserving_mul_circleLebesgueMeasure zeta).measure_preimage
          (isCompact_Icc.image Circle.exp.continuous).isClosed.measurableSet.nullMeasurableSet
      have hclosed2 : IsClosed ((fun u : Circle ↦ zeta * u) ⁻¹' (Circle.exp '' Icc θ₁ θ₂)) :=
        (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage
          (continuous_const.mul continuous_id)
      rw [measurePreserving_inv_circleLebesgueMeasure.measure_preimage
        hclosed2.measurableSet.nullMeasurableSet, hm2]
  have hval_img : Subtype.val '' {x : {u : Circle // u ∈ closedBall zeta R} |
      x.1 ∈ (fun θ ↦ zeta * Circle.exp (s * θ)) '' Icc θ₁ θ₂} =
      (fun θ ↦ zeta * Circle.exp (s * θ)) '' Icc θ₁ θ₂ := by
    ext u; simp only [mem_image, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, _, ha, rfl⟩ ↦ ha, fun hu ↦ ⟨u, hsub_ball hu, hu, rfl⟩⟩
  have hemb : MeasurableEmbedding (Subtype.val : {u : Circle // u ∈ closedBall zeta R} → Circle) :=
    MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hν_eq : circleArcMeasure zeta R {x : {u : Circle // u ∈ closedBall zeta R} |
      x.1 ∈ (fun θ ↦ zeta * Circle.exp (s * θ)) '' Icc θ₁ θ₂} =
      (circleLebesgueMeasure (closedBall zeta R))⁻¹ *
        circleLebesgueMeasure ((fun θ ↦ zeta * Circle.exp (s * θ)) '' Icc θ₁ θ₂) := by
    rw [circleArcMeasure_def, smul_apply, smul_eq_mul, hemb.comap_apply, hval_img,
      circleLebesgueMeasure_def]
  have hball_le : circleLebesgueMeasure (closedBall zeta R) ≤ ENNReal.ofReal (1 - r) := by
    simpa [R] using circleLebesgueMeasure_closedBall_le hR_pos.le (by linarith : R ≤ 2)
  have hprod : ENNReal.ofReal (1 / (4 * π)) ≤
      (ENNReal.ofReal (1 - r))⁻¹ * ENNReal.ofReal ((1 - r) / (4 * π)) := by
    rw [← ENNReal.ofReal_inv_of_pos hδ_pos, ← ENNReal.ofReal_mul (inv_pos.mpr hδ_pos).le]
    apply ENNReal.ofReal_le_ofReal
    rw [show (1 - r)⁻¹ * ((1 - r) / (4 * π)) = 1 / (4 * π) by field_simp [hδ_pos.ne']]
  refine ⟨hθ₁_pos, hθ₁_lt, hθ₂_lt, hsub_ball, hprod.trans ?_⟩
  rw [hν_eq, hμ_img]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hball_le) hμ_exp

private lemma poissonKernel_circle_eq (u ξ : Circle) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ) =
      (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + ρ * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, u.norm_coe, one_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hρ0, ξ.norm_coe, mul_one, Complex.norm_sub_r_smul_sq]

private lemma poissonKernel_lam_eq {lam : ℂ} {zeta u : Circle}
    (hlam_eq : lam = (‖lam‖ : ℂ) * (zeta : ℂ)) :
    poissonKernel 0 lam (u : ℂ) =
      (1 - ‖lam‖ ^ 2) / ((1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2) := by
  conv_lhs => rw [hlam_eq]; exact poissonKernel_circle_eq u zeta (norm_nonneg lam)

private lemma poissonKernel_ge_on_closedBall {lam : ℂ}
    (hlam_lo : 3 / 4 ≤ ‖lam‖) (hlam_hi : ‖lam‖ < 1) {zeta u : Circle}
    (hlam_eq : lam = (‖lam‖ : ℂ) * (zeta : ℂ))
    (hu : u ∈ closedBall zeta (4 * (1 - ‖lam‖))) :
    1 ≤ 17 * (1 - ‖lam‖) * poissonKernel 0 lam (u : ℂ) := by
  have hl_nn : 0 ≤ ‖lam‖ := norm_nonneg lam
  have hl_pos : 0 < 1 - ‖lam‖ := sub_pos.mpr hlam_hi
  have hdu : ‖(u : ℂ) - (zeta : ℂ)‖ ≤ 4 * (1 - ‖lam‖) := by
    rw [Metric.mem_closedBall] at hu
    change dist (u : ℂ) (zeta : ℂ) ≤ 4 * (1 - ‖lam‖) at hu; rwa [← Complex.dist_eq]
  rw [poissonKernel_lam_eq hlam_eq]
  have hden_pos : 0 < (1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 := by positivity
  have hden_le : (1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 ≤
      17 * (1 - ‖lam‖) ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdu 2; nlinarith [hl_nn, hlam_hi]
  rw [show 17 * (1 - ‖lam‖) * ((1 - ‖lam‖ ^ 2) /
      ((1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2)) =
      (17 * (1 - ‖lam‖) * (1 - ‖lam‖ ^ 2)) /
        ((1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2) by ring, one_le_div hden_pos]
  nlinarith [hden_le, (by nlinarith : 1 - ‖lam‖ ≤ 1 - ‖lam‖ ^ 2), hl_pos]

private lemma integrable_mul_poissonKernel {h : Circle → ℝ}
    (hh_int : Integrable h circleLebesgueMeasure) {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun u : Circle ↦ h u * poissonKernel 0 w (u : ℂ)) circleLebesgueMeasure := by
  have hw_not : w ∉ sphere (0 : ℂ) 1 := fun hm ↦ by rw [mem_sphere_zero_iff_norm] at hm; linarith
  have hK_cont : Continuous (fun u : Circle ↦ poissonKernel 0 w (u : ℂ)) :=
    (TauCeti.continuousOn_poissonKernel hw_not).comp_continuous
      continuous_subtype_val fun u ↦ mem_sphere_zero_iff_norm.mpr u.norm_coe
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  refine (hh_int.norm.const_mul (max B 0)).mono'
    (hh_int.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB u (mem_univ u)).trans (le_max_left _ _)) (norm_nonneg _)

private lemma integral_circleArcMeasure_le {h : Circle → ℝ} (hh0 : ∀ ξ, 0 ≤ h ξ)
    (hh_int : Integrable h circleLebesgueMeasure) {eta : ℝ} (heta : 0 < eta)
    {lam : ℂ} (hlam_lo : 3 / 4 ≤ ‖lam‖) (hlam_hi : ‖lam‖ < 1)
    {zeta : Circle} (hlam_eq : lam = (‖lam‖ : ℂ) * (zeta : ℂ))
    (h_int : ∫ ξ : Circle, h ξ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤ eta) :
    let R : ℝ := 4 * (1 - ‖lam‖)
    ∫⁻ y : {u : Circle // u ∈ closedBall zeta R}, ‖h y.1‖ₑ ∂(circleArcMeasure zeta R) ≤
      ENNReal.ofReal (17 * eta) := by
  intro R
  have hR_pos : 0 < R := mul_pos (by norm_num) (sub_pos.mpr hlam_hi)
  have hK_int := integrable_mul_poissonKernel hh_int hlam_hi
  have hK_nn : ∀ u : Circle, 0 ≤ poissonKernel 0 lam (u : ℂ) := fun u ↦
    TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero, u.norm_coe]; exact hlam_hi.le)
  have hset_le : ∫ u in closedBall zeta R, h u ∂circleLebesgueMeasure ≤
      17 * (1 - ‖lam‖) * eta :=
    calc ∫ u in closedBall zeta R, h u ∂circleLebesgueMeasure
        ≤ ∫ u in closedBall zeta R,
            (17 * (1 - ‖lam‖)) * (h u * poissonKernel 0 lam (u : ℂ)) ∂circleLebesgueMeasure := by
          refine setIntegral_mono_on hh_int.integrableOn
            (hK_int.const_mul (17 * (1 - ‖lam‖))).integrableOn
            isClosed_closedBall.measurableSet fun u hu ↦ ?_
          have h1 := poissonKernel_ge_on_closedBall hlam_lo hlam_hi hlam_eq hu
          calc h u = h u * 1 := (mul_one _).symm
            _ ≤ h u * (17 * (1 - ‖lam‖) * poissonKernel 0 lam (u : ℂ)) :=
              mul_le_mul_of_nonneg_left h1 (hh0 u)
            _ = (17 * (1 - ‖lam‖)) * (h u * poissonKernel 0 lam (u : ℂ)) := by ring
      _ = (17 * (1 - ‖lam‖)) * ∫ u in closedBall zeta R,
            h u * poissonKernel 0 lam (u : ℂ) ∂circleLebesgueMeasure := integral_const_mul _ _
      _ ≤ (17 * (1 - ‖lam‖)) * ∫ u : Circle,
            h u * poissonKernel 0 lam (u : ℂ) ∂circleLebesgueMeasure :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hK_int
            (ae_of_all _ fun u ↦ mul_nonneg (hh0 u) (hK_nn u))) (by positivity)
      _ ≤ (17 * (1 - ‖lam‖)) * eta := mul_le_mul_of_nonneg_left h_int (by positivity)
  have hc : ∫⁻ y : {u : Circle // u ∈ closedBall zeta R}, ‖h y.1‖ₑ
        ∂(circleLebesgueMeasure.comap Subtype.val) =
      ∫⁻ u in closedBall zeta R, ‖h u‖ₑ ∂circleLebesgueMeasure := by
    have hemb :
        MeasurableEmbedding (Subtype.val : {u : Circle // u ∈ closedBall zeta R} → Circle) :=
      MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
    have h1 := (hemb.lintegral_map (f := fun u : Circle ↦ ‖h u‖ₑ)
      (μ := circleLebesgueMeasure.comap Subtype.val)).symm
    rwa [map_comap_subtype_coe isClosed_closedBall.measurableSet] at h1
  have hl_eq : ∫⁻ u in closedBall zeta R, ‖h u‖ₑ ∂circleLebesgueMeasure =
      ENNReal.ofReal (∫ u in closedBall zeta R, h u ∂circleLebesgueMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hh_int.integrableOn (ae_of_all _ hh0)]
    refine setLIntegral_congr_fun isClosed_closedBall.measurableSet fun u _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh0 u)]
  have hball_inv : (circleLebesgueMeasure (closedBall zeta R))⁻¹ ≤
      ENNReal.ofReal ((1 - ‖lam‖)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlam_hi)]
    exact ENNReal.inv_le_inv.mpr ((ENNReal.ofReal_le_ofReal (by
      have : π < 4 := Real.pi_lt_four; rw [le_div_iff₀ Real.pi_pos]; dsimp [R]
      nlinarith [sub_pos.mpr hlam_hi])).trans
      (circleLebesgueMeasure_closedBall_ge hR_pos.le (by dsimp [R]; linarith)))
  rw [circleArcMeasure_def, lintegral_smul_measure, hc, hl_eq]
  calc (circleLebesgueMeasure (closedBall zeta R))⁻¹ *
        ENNReal.ofReal (∫ u in closedBall zeta R, h u ∂circleLebesgueMeasure)
      ≤ ENNReal.ofReal ((1 - ‖lam‖)⁻¹) * ENNReal.ofReal (17 * (1 - ‖lam‖) * eta) :=
        mul_le_mul' hball_inv (ENNReal.ofReal_le_ofReal hset_le)
    _ = ENNReal.ofReal (17 * eta) := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr (sub_pos.mpr hlam_hi)).le]
        congr 1; field_simp [(sub_pos.mpr hlam_hi).ne', heta.ne']

private lemma poissonKernel_compl_le {lam : ℂ}
    (hlam_lo : 3 / 4 ≤ ‖lam‖) (hlam_hi : ‖lam‖ < 1) {zeta ξ u : Circle}
    (hlam_eq : lam = (‖lam‖ : ℂ) * (zeta : ℂ))
    (hξ : ‖(ξ : ℂ) - (zeta : ℂ)‖ ≤ 3 * (1 - ‖lam‖))
    (hu : u ∉ closedBall zeta (4 * (1 - ‖lam‖)))
    {ρ : ℝ} (hρ_lo : 2 * ‖lam‖ - 1 ≤ ρ) (_hρ_hi : ρ < 1) :
    poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ) ≤ 136 * poissonKernel 0 lam (u : ℂ) := by
  have hρ_nn : 0 ≤ ρ := by linarith
  have hl_nn : 0 ≤ ‖lam‖ := norm_nonneg lam
  have hl_pos : 0 < 1 - ‖lam‖ := sub_pos.mpr hlam_hi
  have hdu_gt : 4 * (1 - ‖lam‖) < ‖(u : ℂ) - (zeta : ℂ)‖ := by
    rw [Metric.mem_closedBall, not_le] at hu
    change 4 * (1 - ‖lam‖) < dist (u : ℂ) (zeta : ℂ) at hu; rwa [← Complex.dist_eq]
  have hdu_pos : 0 < ‖(u : ℂ) - (zeta : ℂ)‖ := lt_trans (by positivity) hdu_gt
  have h_ux : (1 / 4) * ‖(u : ℂ) - (zeta : ℂ)‖ ≤ ‖(u : ℂ) - (ξ : ℂ)‖ := by
    have htri := norm_sub_le ((u : ℂ) - (ξ : ℂ)) ((zeta : ℂ) - (ξ : ℂ))
    rw [show ((u : ℂ) - (ξ : ℂ)) - ((zeta : ℂ) - (ξ : ℂ)) = (u : ℂ) - (zeta : ℂ) by ring,
      norm_sub_rev (zeta : ℂ) (ξ : ℂ)] at htri; linarith
  have hden_lhs : (1 / 32) * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 ≤
      (1 - ρ) ^ 2 + ρ * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2 := by
    have h_ux_sq := pow_le_pow_left₀ (by positivity) h_ux 2; nlinarith [sq_nonneg (1 - ρ)]
  have hden_rhs : (1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 ≤
      (17 / 16) * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ hl_pos.le (by linarith : 1 - ‖lam‖ ≤ ‖(u : ℂ) - (zeta : ℂ)‖ / 4) 2
    nlinarith [sq_nonneg ‖(u : ℂ) - (zeta : ℂ)‖]
  rw [poissonKernel_circle_eq u ξ hρ_nn, poissonKernel_lam_eq hlam_eq]
  calc (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + ρ * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2)
      ≤ (4 * (1 - ‖lam‖)) / ((1 / 32) * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden_lhs
    _ = 136 * ((1 - ‖lam‖) / ((17 / 16) * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2)) := by ring
    _ ≤ 136 * ((1 - ‖lam‖ ^ 2) / ((1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by nlinarith) (by nlinarith) (by positivity) hden_rhs) (by norm_num)

private lemma poissonKernel_innerArc_le {lam : ℂ}
    (hlam_lo : 3 / 4 ≤ ‖lam‖) (hlam_hi : ‖lam‖ < 1) {zeta ξ u : Circle}
    (hlam_eq : lam = (‖lam‖ : ℂ) * (zeta : ℂ))
    (hξ : ‖(ξ : ℂ) - (zeta : ℂ)‖ ≤ 3 * (1 - ‖lam‖)) :
    poissonKernel 0 (((2 * ‖lam‖ - 1 : ℝ) : ℂ) * (ξ : ℂ)) (u : ℂ) ≤
      20 * poissonKernel 0 lam (u : ℂ) := by
  set r : ℝ := 2 * ‖lam‖ - 1
  have hr_ge : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_nn : 0 ≤ r := by linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hl_pos : 0 < 1 - ‖lam‖ := sub_pos.mpr hlam_hi
  have h1r : 1 - r = 2 * (1 - ‖lam‖) := by dsimp [r]; ring
  have htri : ‖(u : ℂ) - (zeta : ℂ)‖ ≤ ‖(u : ℂ) - (ξ : ℂ)‖ + 3 * (1 - ‖lam‖) := by
    have h1 := norm_add_le ((u : ℂ) - (ξ : ℂ)) ((ξ : ℂ) - (zeta : ℂ))
    rw [show ((u : ℂ) - (ξ : ℂ)) + ((ξ : ℂ) - (zeta : ℂ)) = (u : ℂ) - (zeta : ℂ) by ring] at h1
    linarith
  have hsq_uz : ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 ≤
      2 * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2 + 18 * (1 - ‖lam‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(u : ℂ) - (ξ : ℂ)‖ - 3 * (1 - ‖lam‖))]
  have hden_le : (1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 ≤
      5 * ((1 - r) ^ 2 + r * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2) := by
    have h_l_uz : ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 ≤
        2 * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2 + 18 * (1 - ‖lam‖) ^ 2 :=
      (mul_le_mul_of_nonneg_right hlam_hi.le (sq_nonneg _)).trans (by linarith [hsq_uz])
    have hr_ux := mul_le_mul_of_nonneg_right hr_ge (sq_nonneg ‖(u : ℂ) - (ξ : ℂ)‖)
    rw [h1r, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith [sq_nonneg (1 - ‖lam‖), sq_nonneg ‖(u : ℂ) - (ξ : ℂ)‖]
  have hden_r_pos : 0 < (1 - r) ^ 2 + r * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity)
  have hden_l_pos : 0 < (1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hl_pos) (by positivity)
  rw [poissonKernel_circle_eq u ξ hr_nn, poissonKernel_lam_eq hlam_eq]
  calc (1 - r ^ 2) / ((1 - r) ^ 2 + r * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2)
      ≤ (4 * (1 - ‖lam‖)) / ((1 - r) ^ 2 + r * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2) :=
        div_le_div_of_nonneg_right (by nlinarith [h1r, hr_nn, hr_lt]) hden_r_pos.le
    _ = 20 * ((1 - ‖lam‖) / (5 * ((1 - r) ^ 2 + r * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2))) := by
        field_simp [hden_r_pos.ne']; norm_num
    _ ≤ 20 * ((1 - ‖lam‖ ^ 2) / ((1 - ‖lam‖) ^ 2 + ‖lam‖ * ‖(u : ℂ) - (zeta : ℂ)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by nlinarith [norm_nonneg lam, hlam_hi])
          (by nlinarith [norm_nonneg lam, hlam_hi]) hden_l_pos hden_le) (by norm_num)

private lemma norm_sub_le_of_inShorterClosedArc {zeta u : Circle} {θm θp δ : ℝ}
    (hθm : θm ∈ Ioo 0 (π / 3)) (hθp : θp ∈ Ioo 0 (π / 3))
    (hm_hi : ‖((zeta * Circle.exp (-θm) : Circle) : ℂ) - (zeta : ℂ)‖ ≤ δ)
    (hp_hi : ‖((zeta * Circle.exp θp : Circle) : ℂ) - (zeta : ℂ)‖ ≤ δ)
    (hu : InShorterClosedArc (zeta * Circle.exp (-θm)) (zeta * Circle.exp θp) u) :
    ‖(u : ℂ) - (zeta : ℂ)‖ ≤ δ := by
  set ξm : Circle := zeta * Circle.exp (-θm); set ξp : Circle := zeta * Circle.exp θp
  set α : ℝ := (θm + θp) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith [hθm.1, hθp.1]
  have hα_lt : α < π / 3 := by dsimp [α]; linarith [hθm.2, hθp.2]
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  set μC : Circle := zeta * Circle.exp ((θp - θm) / 2)
  have hsum_eq : (ξm : ℂ) + (ξp : ℂ) = ((2 * Real.cos α : ℝ) : ℂ) * (μC : ℂ) := by
    have hcos_exp : ((2 * Real.cos α : ℝ) : ℂ) =
        (Circle.exp (-α) : ℂ) + (Circle.exp α : ℂ) := by
      rw [circleExp_coe_eq, circleExp_coe_eq, Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hexp1 : (Circle.exp (-α) : ℂ) * (Circle.exp ((θp - θm) / 2) : ℂ) =
        (Circle.exp (-θm) : ℂ) := by
      rw [Circle.coe_exp, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
      congr 1; dsimp [α]; push_cast; ring
    have hexp2 : (Circle.exp α : ℂ) * (Circle.exp ((θp - θm) / 2) : ℂ) =
        (Circle.exp θp : ℂ) := by
      rw [Circle.coe_exp, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
      congr 1; dsimp [α]; push_cast; ring
    rw [show (ξm : ℂ) = (zeta : ℂ) * (Circle.exp (-θm) : ℂ) from Circle.coe_mul _ _,
      show (ξp : ℂ) = (zeta : ℂ) * (Circle.exp θp : ℂ) from Circle.coe_mul _ _,
      ← mul_add, ← hexp1, ← hexp2, ← add_mul, ← hcos_exp, Circle.coe_mul]; ring
  have hnorm_sum : ‖(ξm : ℂ) + (ξp : ℂ)‖ = 2 * Real.cos α := by
    rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      μC.norm_coe, mul_one]
  have hμ_eq : contourMidpoint ξm ξp = (μC : ℂ) := by
    rw [contourMidpoint_def, hnorm_sum, hsum_eq,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
  have hnorm_sub : ‖(ξp : ℂ) - (ξm : ℂ)‖ = 2 * Real.sin α := by
    have h1 := norm_add_sq_add_norm_sub_sq_circle ξm ξp; rw [hnorm_sum] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith [Real.sin_sq_add_cos_sq α])
  set ψ : ℝ := ((μC⁻¹ * u : Circle) : ℂ).arg
  have hu_eq_μ : u = μC * Circle.exp ψ := by rw [Circle.exp_arg, mul_inv_cancel_left]
  have hwu : starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ) = (Circle.exp ψ : ℂ) := by
    let zμ : ℂ := (μC : ℂ); have hμ_eq' : contourMidpoint ξm ξp = zμ := hμ_eq
    rw [hμ_eq', show (u : ℂ) = zμ * (Circle.exp ψ : ℂ) by rw [hu_eq_μ, Circle.coe_mul],
      ← mul_assoc, star_mul_self_of_norm_eq_one μC.norm_coe, one_mul]
  have hwu_re : (starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ)).re = Real.cos ψ := by
    rw [hwu, circleExp_re]
  have hwu_im : (starRingEnd ℂ (contourMidpoint ξm ξp) * (u : ℂ)).im = Real.sin ψ := by
    rw [hwu, circleExp_im]
  rcases hu with ⟨hre_nn, him_le⟩
  rw [hwu_re] at hre_nn; rw [hwu_re, hwu_im, hnorm_sum, hnorm_sub] at him_le
  have hcos_le : Real.cos α ≤ Real.cos ψ := by
    have hsq1 := pow_le_pow_left₀ (by positivity) (by linarith :
      Real.cos α * |Real.sin ψ| ≤ Real.sin α * Real.cos ψ) 2
    rw [mul_pow, mul_pow, sq_abs] at hsq1
    have hsc1 := Real.sin_sq_add_cos_sq α; have hsc2 := Real.sin_sq_add_cos_sq ψ
    exact (abs_le_of_sq_le_sq' (by nlinarith) hre_nn).2
  have hψ_abs_le : |ψ| ≤ α := by
    by_contra hgt; push Not at hgt
    have hlt := Real.strictAntiOn_cos ⟨hα_pos.le, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg ψ, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩ hgt
    rw [Real.cos_abs] at hlt; linarith
  set φ : ℝ := ψ + (θp - θm) / 2
  have hu_eq_zeta : (u : ℂ) = (zeta : ℂ) * (Circle.exp φ : ℂ) :=
    (congrArg (fun x : Circle ↦ (x : ℂ)) (by
      rw [hu_eq_μ]; dsimp [μC]; rw [mul_assoc, ← Circle.exp_add]; congr 2; dsimp [φ]; ring)).trans
      (Circle.coe_mul _ _)
  have hφ_range : -θm ≤ φ ∧ φ ≤ θp := by
    obtain ⟨h1, h2⟩ := abs_le.mp hψ_abs_le; dsimp [α] at h1 h2; dsimp [φ]
    exact ⟨by linarith, by linarith⟩
  rw [hu_eq_zeta, ← Circle.coe_mul, norm_circle_mul_exp_sub]
  rcases le_total φ 0 with hφ_neg | hφ_pos
  · rw [norm_circle_mul_exp_sub, neg_div, Real.sin_neg, abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθm.1])
        (by linarith [hθm.2]))] at hm_hi
    have hsin_eq : |Real.sin (φ / 2)| = Real.sin (-φ / 2) := by
      rw [show φ / 2 = -(-φ / 2) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [hφ_range.1, hθm.2]))]
    have hle_sin : Real.sin (-φ / 2) ≤ Real.sin (θm / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, hφ_neg]) (by linarith [hθm.2]) (by linarith [hφ_range.1])
    linarith [hsin_eq, hle_sin, hm_hi]
  · rw [norm_circle_mul_exp_sub, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθp.1]) (by linarith [hθp.2]))] at hp_hi
    have hsin_eq : |Real.sin (φ / 2)| = Real.sin (φ / 2) := abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ_range.2, hθp.2]))
    have hle_sin : Real.sin (φ / 2) ≤ Real.sin (θp / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, hφ_pos]) (by linarith [hθp.2]) (by linarith [hφ_range.2])
    linarith [hsin_eq, hle_sin, hp_hi]

private lemma unitCircleMeasure_eq_map_coe :
    unitCircleMeasure = circleLebesgueMeasure.map (fun u : Circle ↦ (u : ℂ)) := by
  let fcoe : Circle → ℂ := fun u ↦ (u : ℂ)
  have hfcoe : Continuous fcoe := continuous_subtype_val
  let _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let _ : IsFiniteMeasure (circleLebesgueMeasure.map fcoe) :=
    circleLebesgueMeasure.isFiniteMeasure_map fcoe
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have him : ∫ x : ℂ, f x ∂(circleLebesgueMeasure.map fcoe) =
      ∫ u : Circle, f (fcoe u) ∂circleLebesgueMeasure :=
    integral_map hfcoe.aemeasurable f.continuous.aestronglyMeasurable
  rw [him, Complex.integral_unitCircleMeasure_eq_circleLebesgueMeasure (fun z ↦ f z)]

private lemma norm_le_integral_h_mul_poissonKernel {f : ℂ → ℂ} (hf : IsInUnitDiskHardyOne f)
    {h : Circle → ℝ} (hh_int : Integrable h circleLebesgueMeasure)
    (hf_le : ∀ ξ : Circle, ‖f (ξ : ℂ)‖ ≤ h ξ) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖f w‖ ≤ ∫ u : Circle, h u * poissonKernel 0 w (u : ℂ) ∂circleLebesgueMeasure := by
  have h_hardy :=
    hf.norm_le_integral_poissonKernel_mul_circleLebesgueMeasure (mem_openUnitDisk_iff.mpr hw)
  have hw_not : w ∉ unitCircleSet := fun hm ↦ by rw [mem_unitCircleSet_iff] at hm; linarith
  have hint_unit : Integrable (fun z : ℂ ↦ ‖poissonKernel 0 w z • f z‖) unitCircleMeasure :=
    (hf.integrable_real_smul_unitCircleMeasure (TauCeti.continuousOn_poissonKernel hw_not)).norm
  have hset : MeasurableSet (Submonoid.unitSphere ℂ : Set ℂ) := by
    rw [show (Submonoid.unitSphere ℂ : Set ℂ) = sphere (0 : ℂ) 1 by
      ext z; simp [Submonoid.unitSphere]]
    exact isClosed_sphere.measurableSet
  rw [unitCircleMeasure_eq_map_coe] at hint_unit
  have hint_circle := (MeasurableEmbedding.subtype_coe hset).integrable_map_iff.mp hint_unit
  have hK_nn : ∀ u : Circle, 0 ≤ poissonKernel 0 w (u : ℂ) := fun u ↦
    TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero, u.norm_coe]; exact hw.le)
  refine h_hardy.trans (integral_mono (hint_circle.congr (ae_of_all _ fun u ↦ by
    change ‖poissonKernel 0 w (u : ℂ) • f (u : ℂ)‖ = poissonKernel 0 w (u : ℂ) * ‖f (u : ℂ)‖
    rw [norm_smul, Real.norm_of_nonneg (hK_nn u)])) (integrable_mul_poissonKernel hh_int hw)
    fun u ↦ by rw [mul_comm (h u)]; exact mul_le_mul_of_nonneg_left (hf_le u) (hK_nn u))

/-- Existence of an absolute constant `C > 0` such that for any
nonnegative integrable `h : Circle → ℝ`, `eta > 0`, and `lam : ℂ` with `3 / 4 ≤ ‖lam‖ < 1`
satisfying `∫ ξ, h ξ * poissonKernel 0 lam ξ ∂circleLebesgueMeasure ≤ eta`, setting
`r = 2 * ‖lam‖ - 1` and `zeta = lam / ‖lam‖`, there exist angles `θm, θp ∈ (0, π / 3)` such that
`ξm = zeta * exp (-i θm)` and `ξp = zeta * exp (i θp)` lie in the distance band
`[1 - r, (3 / 2)(1 - r)]` from `zeta` and every `f ∈ H^1(D)` with `‖f‖ ≤ h` on `Circle`
satisfies `‖f z‖ ≤ C * eta` everywhere on `contourGamma ξm ξp r`. -/
theorem exists_arc_endpoints_norm_le_of_integral_poissonKernel_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : Circle → ℝ), (∀ ξ : Circle, 0 ≤ h ξ) → Integrable h circleLebesgueMeasure →
        ∀ (eta : ℝ), 0 < eta →
          ∀ (lam : ℂ) (hlam_lo : 3 / 4 ≤ ‖lam‖) (hlam_hi : ‖lam‖ < 1),
            (∫ ξ : Circle, h ξ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤ eta) →
            let r : ℝ := 2 * ‖lam‖ - 1
            let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
                div_self (by linarith)])⟩
            ∃ θm ∈ Ioo 0 (π / 3), ∃ θp ∈ Ioo 0 (π / 3),
              let ξm : Circle := zeta * Circle.exp (-θm)
              let ξp : Circle := zeta * Circle.exp θp
              (1 - r ≤ ‖(ξm : ℂ) - (zeta : ℂ)‖ ∧
                ‖(ξm : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
              (1 - r ≤ ‖(ξp : ℂ) - (zeta : ℂ)‖ ∧
                ‖(ξp : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
              ∀ (f : ℂ → ℂ), Complex.IsInUnitDiskHardyOne f →
                (∀ ξ : Circle, ‖f (ξ : ℂ)‖ ≤ h ξ) →
                ∀ z ∈ contourGamma ξm ξp r, ‖f z‖ ≤ C * eta := by
  let M : ℝ := (64 ^ 3 : ℝ) * 17 * 17
  refine ⟨M + 136, by dsimp [M]; norm_num, ?_⟩
  intro h hh0 hh_int eta heta lam hlam_lo hlam_hi h_int r zeta
  have hr_lo : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_hi : r < 1 := by dsimp [r]; linarith
  have h1r : 1 - r = 2 * (1 - ‖lam‖) := by dsimp [r]; ring
  let R : ℝ := 2 * (1 - r)
  have hR_eq : R = 4 * (1 - ‖lam‖) := by dsimp [R]; linarith [h1r]
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_le : R ≤ 1 := by dsimp [R]; linarith
  have hlam_eq : lam = (‖lam‖ : ℂ) * (zeta : ℂ) := by
    dsimp [zeta]; field_simp [Complex.ofReal_ne_zero.mpr (by linarith : ‖lam‖ ≠ 0)]
  let ν := circleArcMeasure zeta R
  have h_lint_le : ∫⁻ y : {u : Circle // u ∈ closedBall zeta R}, ‖h y.1‖ₑ ∂ν ≤
      ENNReal.ofReal (17 * eta) := by
    dsimp [ν]; rw [hR_eq]
    exact integral_circleArcMeasure_le hh0 hh_int heta hlam_lo hlam_hi hlam_eq h_int
  let t : ℝ≥0∞ := ENNReal.ofReal (M * eta)
  have hM_pos : 0 < M := by dsimp [M]; norm_num
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mpr (mul_pos hM_pos heta)
  have hweak := mul_measure_lt_maximalFunction_circleArcMeasure_le zeta hR_le
    (fun x : {u : Circle // u ∈ closedBall zeta R} ↦ h x.1) t
  have hbad_lt : ν {x | t < TauCeti.maximalFunction ν (fun y ↦ h y.1) x} <
      ENNReal.ofReal (1 / (4 * π)) := by
    have h1 := hweak.trans (mul_le_mul_right h_lint_le _)
    rw [show ((64 : ℝ≥0) : ℝ≥0∞) ^ 3 * ENNReal.ofReal (17 * eta) =
        ENNReal.ofReal ((64 ^ 3 : ℝ) * 17 * eta) by
      rw [show ((64 : ℝ≥0) : ℝ≥0∞) ^ 3 = ENNReal.ofReal (64 ^ 3) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring] at h1
    have hbad_le : ν {x | t < TauCeti.maximalFunction ν (fun y ↦ h y.1) x} ≤
        ENNReal.ofReal (1 / 17) := by
      calc ν {x | t < TauCeti.maximalFunction ν (fun y ↦ h y.1) x}
          = t⁻¹ * (t * ν {x | t < TauCeti.maximalFunction ν (fun y ↦ h y.1) x}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ht_pos.ne' ENNReal.ofReal_ne_top, one_mul]
        _ ≤ t⁻¹ * ENNReal.ofReal ((64 ^ 3 : ℝ) * 17 * eta) := mul_le_mul_right h1 _
        _ = ENNReal.ofReal (1 / 17) := by
            dsimp [t]
            rw [← ENNReal.ofReal_inv_of_pos (mul_pos hM_pos heta),
              ← ENNReal.ofReal_mul (inv_pos.mpr (mul_pos hM_pos heta)).le]
            congr 1; dsimp [M]; field_simp [heta.ne']
    exact hbad_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.pi_lt_four])))
  have hband_p := circleArcMeasure_band_ge zeta hr_lo hr_hi 1 (Or.inl rfl)
  have hband_m := circleArcMeasure_band_ge zeta hr_lo hr_hi (-1) (Or.inr rfl)
  dsimp only at hband_p hband_m
  set θ₁ : ℝ := 2 * Real.arcsin ((1 - r) / 2); set θ₂ : ℝ := 2 * Real.arcsin (3 * (1 - r) / 4)
  obtain ⟨xp, ⟨θp, hθp_Icc, hθp_eq⟩, hxp_le⟩ :
      ∃ x ∈ ({x : {u : Circle // u ∈ closedBall zeta R} |
          x.1 ∈ (fun θ ↦ zeta * Circle.exp (1 * θ)) '' Icc θ₁ θ₂}),
        TauCeti.maximalFunction ν (fun y ↦ h y.1) x ≤ t := by
    by_contra hnone; push Not at hnone
    exact (hbad_lt.trans_le hband_p.2.2.2.2).not_ge (measure_mono hnone)
  obtain ⟨xm, ⟨θm, hθm_Icc, hθm_eq⟩, hxm_le⟩ :
      ∃ x ∈ ({x : {u : Circle // u ∈ closedBall zeta R} |
          x.1 ∈ (fun θ ↦ zeta * Circle.exp (-1 * θ)) '' Icc θ₁ θ₂}),
        TauCeti.maximalFunction ν (fun y ↦ h y.1) x ≤ t := by
    by_contra hnone; push Not at hnone
    exact (hbad_lt.trans_le hband_m.2.2.2.2).not_ge (measure_mono hnone)
  dsimp only at hθp_eq hθm_eq; rw [one_mul] at hθp_eq; rw [neg_one_mul] at hθm_eq
  have hθm_Ioo : θm ∈ Ioo 0 (π / 3) :=
    ⟨hband_p.1.trans_le hθm_Icc.1, hθm_Icc.2.trans_lt hband_p.2.2.1⟩
  have hθp_Ioo : θp ∈ Ioo 0 (π / 3) :=
    ⟨hband_p.1.trans_le hθp_Icc.1, hθp_Icc.2.trans_lt hband_p.2.2.1⟩
  have hm_bd := chord_band_of_mem_Icc zeta hr_lo hr_hi hθm_Icc (-1) (Or.inr rfl)
  have hp_bd := chord_band_of_mem_Icc zeta hr_lo hr_hi hθp_Icc 1 (Or.inl rfl)
  rw [neg_one_mul] at hm_bd; rw [one_mul] at hp_bd
  refine ⟨θm, hθm_Ioo, θp, hθp_Ioo, hm_bd, hp_bd, ?_⟩
  intro f hf hf_le z hz
  have hK_nn : ∀ w : ℂ, ‖w‖ < 1 → ∀ u : Circle, 0 ≤ poissonKernel 0 w (u : ℂ) := fun w hw u ↦
    TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero, u.norm_coe]; exact hw.le)
  have h_ray_bound : ∀ {ξ : Circle} {x : {u : Circle // u ∈ closedBall zeta R}},
      x.1 = ξ → TauCeti.maximalFunction ν (fun y ↦ h y.1) x ≤ t →
      ‖(ξ : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r) →
      ∀ ρ ∈ Ico r 1, ‖f ((ρ : ℂ) * (ξ : ℂ))‖ ≤ (M + 136) * eta := by
    intro ξ x hx_eq hx_le hξ_bd ρ hρ
    have hρ_nn : 0 ≤ ρ := (by linarith : (0 : ℝ) < r).le.trans hρ.1
    have hw_norm : ‖(ρ : ℂ) * (ξ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_nn, ξ.norm_coe, mul_one]; exact hρ.2
    have hf_le_int := norm_le_integral_h_mul_poissonKernel hf hh_int hf_le hw_norm
    have h_int_p := integrable_mul_poissonKernel hh_int hw_norm
    have h_int_lam := integrable_mul_poissonKernel hh_int hlam_hi
    have hsplit := integral_add_compl (measurableSet_closedBall (x := zeta) (ε := R)) h_int_p
    have h_in_ball : ∫ u in closedBall zeta R,
        h u * poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ) ∂circleLebesgueMeasure ≤ M * eta := by
      rw [circleLebesgueMeasure_def]
      have h_lc :=
        ofReal_setIntegral_mul_poissonKernel_le_maximalFunction_circleArcMeasure zeta hR_pos hR_le
          hh0 (by simpa only [← circleLebesgueMeasure_def] using hh_int) x.2 hρ_nn hρ.2
      rw [show poissonKernel 0 ((ρ : ℂ) * (x.1 : ℂ)) =
          poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) by rw [hx_eq]] at h_lc
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_pos.le heta.le)).mp (h_lc.trans hx_le)
    have h_out_ball : ∫ u in (closedBall zeta R)ᶜ,
        h u * poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ) ∂circleLebesgueMeasure ≤ 136 * eta :=
      calc ∫ u in (closedBall zeta R)ᶜ,
            h u * poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ) ∂circleLebesgueMeasure
          ≤ ∫ u in (closedBall zeta R)ᶜ,
              136 * (h u * poissonKernel 0 lam (u : ℂ)) ∂circleLebesgueMeasure := by
            refine setIntegral_mono_on h_int_p.integrableOn
              (h_int_lam.const_mul 136).integrableOn isClosed_closedBall.measurableSet.compl
              fun u hu ↦ ?_
            have hpk := poissonKernel_compl_le hlam_lo hlam_hi hlam_eq (by linarith [hξ_bd, h1r])
              (by rwa [← hR_eq]) (by dsimp [r] at hρ; exact hρ.1) hρ.2
            exact (mul_le_mul_of_nonneg_left hpk (hh0 u)).trans_eq (by ring)
        _ = 136 * ∫ u in (closedBall zeta R)ᶜ,
              h u * poissonKernel 0 lam (u : ℂ) ∂circleLebesgueMeasure := integral_const_mul _ _
        _ ≤ 136 * ∫ u : Circle, h u * poissonKernel 0 lam (u : ℂ) ∂circleLebesgueMeasure :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral h_int_lam
              (ae_of_all _ fun u ↦ mul_nonneg (hh0 u) (hK_nn lam hlam_hi u))) (by norm_num)
        _ ≤ 136 * eta := mul_le_mul_of_nonneg_left h_int (by norm_num)
    linarith [hf_le_int, hsplit, h_in_ball, h_out_ball]
  rcases hz with (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩) | ⟨u, hu_arc, rfl⟩
  · exact h_ray_bound hθm_eq.symm hxm_le hm_bd.2 ρ hρ
  · exact h_ray_bound hθp_eq.symm hxp_le hp_bd.2 ρ hρ
  · have hw_norm : ‖(r : ℂ) * (u : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), u.norm_coe, mul_one]
      exact hr_hi
    have hf_le_int := norm_le_integral_h_mul_poissonKernel hf hh_int hf_le hw_norm
    have hu_chord := norm_sub_le_of_inShorterClosedArc hθm_Ioo hθp_Ioo hm_bd.2 hp_bd.2 hu_arc
    have hmono : ∫ v : Circle, h v * poissonKernel 0 ((r : ℂ) * (u : ℂ)) (v : ℂ)
          ∂circleLebesgueMeasure ≤
        ∫ v : Circle, 20 * (h v * poissonKernel 0 lam (v : ℂ)) ∂circleLebesgueMeasure := by
      refine integral_mono (integrable_mul_poissonKernel hh_int hw_norm)
        ((integrable_mul_poissonKernel hh_int hlam_hi).const_mul 20) fun v ↦ ?_
      have hpk := poissonKernel_innerArc_le hlam_lo hlam_hi hlam_eq (u := v) (ξ := u)
        (by linarith [hu_chord, h1r])
      exact (mul_le_mul_of_nonneg_left hpk (hh0 v)).trans_eq (by ring)
    have h20 : ∫ v : Circle, h v * poissonKernel 0 ((r : ℂ) * (u : ℂ)) (v : ℂ)
          ∂circleLebesgueMeasure ≤ 20 * eta :=
      hmono.trans (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h_int (by norm_num))
    nlinarith [hf_le_int, h20, heta]

/-- Non-vacuity check for `exists_arc_endpoints_norm_le_of_integral_poissonKernel_le` using the
concrete $H^1$ function `f(z) = 1 / (2 - z)`, boundary majorant `h = 1`, and `λ = 4 / 5`. -/
theorem nonvacuity_l1_poisson :
    ∃ C : ℝ, 0 < C ∧ ∃ θm ∈ Ioo 0 (π / 3), ∃ θp ∈ Ioo 0 (π / 3),
      let ξm : Circle := Circle.exp (-θm)
      let ξp : Circle := Circle.exp θp
      (1 - (3 / 5 : ℝ) ≤ ‖(ξm : ℂ) - 1‖ ∧ ‖(ξm : ℂ) - 1‖ ≤ (3 / 2) * (1 - (3 / 5 : ℝ))) ∧
      (1 - (3 / 5 : ℝ) ≤ ‖(ξp : ℂ) - 1‖ ∧ ‖(ξp : ℂ) - 1‖ ≤ (3 / 2) * (1 - (3 / 5 : ℝ))) ∧
      (3 / 5 : ℝ) * (ξm : ℂ) ∈ contourGamma ξm ξp (3 / 5) ∧
      (3 / 5 : ℝ) * (ξp : ℂ) ∈ contourGamma ξm ξp (3 / 5) ∧
      ∀ z ∈ contourGamma ξm ξp (3 / 5), ‖(1 : ℂ) / (2 - z)‖ ≤ C := by
  obtain ⟨C, hCpos, hL1⟩ := exists_arc_endpoints_norm_le_of_integral_poissonKernel_le
  let lam : ℂ := (4 / 5 : ℝ)
  have hlam_norm : ‖lam‖ = 4 / 5 := by dsimp [lam]; rw [Complex.norm_real]; norm_num
  have h_int : ∫ ξ : Circle, (1 : ℝ) * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤ 1 := by
    simp_rw [one_mul]
    rw [integral_poissonKernel_circleLebesgueMeasure (by rw [hlam_norm]; norm_num)]
  obtain ⟨θm, hθm, θp, hθp, hm_bd, hp_bd, hf_bd⟩ := hL1 (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (integrable_const 1) 1 zero_lt_one lam (by rw [hlam_norm]; norm_num)
    (by rw [hlam_norm]; norm_num) h_int
  have hlam_div : lam / (‖lam‖ : ℂ) = 1 := by dsimp [lam]; rw [hlam_norm]; norm_num
  have hr_eq : (2 * ‖lam‖ - 1 : ℝ) = 3 / 5 := by rw [hlam_norm]; norm_num
  have h_hardy : IsInUnitDiskHardyOne (fun z : ℂ ↦ (1 : ℂ) / (2 - z)) := by
    have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → (2 : ℂ) - z ≠ 0 := fun z hz h0 ↦ by
      have hzeq : z = 2 := by linear_combination -h0
      rw [hzeq, Complex.norm_ofNat] at hz; norm_num at hz
    exact isInUnitDiskHardyOne_of_continuousOn_closedBall
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun z hz ↦ hne z (mem_closedUnitDisk_iff.mp hz))
      ((differentiableOn_const 1).div (differentiableOn_const 2 |>.sub differentiableOn_id)
        fun z hz ↦ hne z (mem_openUnitDisk_iff.mp hz).le)
  have h_le : ∀ ξ : Circle, ‖(1 : ℂ) / (2 - (ξ : ℂ))‖ ≤ 1 := fun ξ ↦ by
    have htri := norm_sub_norm_le (2 : ℂ) (ξ : ℂ)
    rw [Complex.norm_ofNat, ξ.norm_coe] at htri
    rw [one_div, norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
  let P : Prop :=
    (1 - (3 / 5 : ℝ) ≤ ‖((Circle.exp (-θm) : Circle) : ℂ) - 1‖ ∧
      ‖((Circle.exp (-θm) : Circle) : ℂ) - 1‖ ≤ (3 / 2) * (1 - (3 / 5 : ℝ))) ∧
    (1 - (3 / 5 : ℝ) ≤ ‖((Circle.exp θp : Circle) : ℂ) - 1‖ ∧
      ‖((Circle.exp θp : Circle) : ℂ) - 1‖ ≤ (3 / 2) * (1 - (3 / 5 : ℝ))) ∧
    ∀ z ∈ contourGamma (Circle.exp (-θm)) (Circle.exp θp) (3 / 5), ‖(1 : ℂ) / (2 - z)‖ ≤ C
  have h_all : P := by
    have h1 : ∀ ζ : Circle, (ζ : ℂ) = 1 →
        (1 - (2 * ‖lam‖ - 1) ≤ ‖((ζ * Circle.exp (-θm) : Circle) : ℂ) - (ζ : ℂ)‖ ∧
          ‖((ζ * Circle.exp (-θm) : Circle) : ℂ) - (ζ : ℂ)‖ ≤
            (3 / 2) * (1 - (2 * ‖lam‖ - 1))) →
        (1 - (2 * ‖lam‖ - 1) ≤ ‖((ζ * Circle.exp θp : Circle) : ℂ) - (ζ : ℂ)‖ ∧
          ‖((ζ * Circle.exp θp : Circle) : ℂ) - (ζ : ℂ)‖ ≤
            (3 / 2) * (1 - (2 * ‖lam‖ - 1))) →
        (∀ z ∈ contourGamma (ζ * Circle.exp (-θm)) (ζ * Circle.exp θp) (2 * ‖lam‖ - 1),
          ‖(1 : ℂ) / (2 - z)‖ ≤ C * 1) → P := by
      intro ζ hζ hm hp hf
      obtain rfl : ζ = 1 := Subtype.ext (hζ.trans Circle.coe_one.symm)
      exact ⟨by simpa [hr_eq] using hm, by simpa [hr_eq] using hp, by simpa [hr_eq] using hf⟩
    exact h1 _ hlam_div hm_bd hp_bd (hf_bd (fun z ↦ (1 : ℂ) / (2 - z)) h_hardy h_le)
  refine ⟨C, hCpos, θm, hθm, θp, hθp, h_all.1, h_all.2.1, ?_, ?_, h_all.2.2⟩
  · left; left; exact ⟨3 / 5, ⟨le_rfl, by norm_num⟩, rfl⟩
  · left; right; exact ⟨3 / 5, ⟨le_rfl, by norm_num⟩, rfl⟩

end LemmaOne

/-! ### 4. Erratum Counterexample for Line 448 -/

section ErratumLine448

/-- Counterexample showing that `closedBall ζ (1 - r) ⊆ contourOmega` and even
`ball ζ (1 - r) ⊆ closure (contourOmega ξm ξp r)` can fail when endpoints satisfy only
`1 - r ≤ ‖ξ_± - ζ‖ ≤ 2(1 - r)`: at `ζ = 1`, `r = 3 / 4`, `θ = 2 * Real.arcsin (1 / 8)`, and
`ξ_± = Circle.exp (±θ)`, we have `1 - r = ‖ξ_± - ζ‖ ≤ 2(1 - r)`, yet
`ξ_+ ∈ closedBall ζ (1 - r) \ contourOmega` and `ball ζ (1 - r)` exits `closure (contourOmega)`. -/
theorem erratum_line448_closedBall_not_subset_omega :
    let zeta : Circle := 1
    let r : ℝ := 3 / 4
    let θ : ℝ := 2 * Real.arcsin (1 / 8)
    let ξm : Circle := zeta * Circle.exp (-θ)
    let ξp : Circle := zeta * Circle.exp θ
    θ ∈ Ioo 0 (π / 3) ∧
      (1 - r ≤ ‖(ξm : ℂ) - (zeta : ℂ)‖ ∧ ‖(ξm : ℂ) - (zeta : ℂ)‖ ≤ 2 * (1 - r)) ∧
      (1 - r ≤ ‖(ξp : ℂ) - (zeta : ℂ)‖ ∧ ‖(ξp : ℂ) - (zeta : ℂ)‖ ≤ 2 * (1 - r)) ∧
      ((ξp : ℂ) ∈ closedBall (zeta : ℂ) (1 - r) ∧ (ξp : ℂ) ∉ contourOmega ξm ξp r) ∧
      (∃ z ∈ ball (zeta : ℂ) (1 - r), z ∉ closure (contourOmega ξm ξp r)) := by
  intro zeta r θ ξm ξp
  have hθ_Ioo : θ ∈ Ioo 0 (π / 3) := by
    have hlt := Real.arcsin_lt_arcsin (by norm_num : (-1 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1 / 2) (by norm_num)
    rw [arcsin_half_eq] at hlt
    exact ⟨mul_pos two_pos (Real.arcsin_pos.mpr (by norm_num)), by dsimp [θ]; linarith⟩
  have hsin_half : Real.sin (θ / 2) = 1 / 8 := by
    rw [show θ / 2 = Real.arcsin (1 / 8) by dsimp [θ]; ring]
    exact Real.sin_arcsin (by norm_num) (by norm_num)
  have hm_norm : ‖(ξm : ℂ) - (zeta : ℂ)‖ = 1 - r := by
    change ‖((zeta * Circle.exp (-θ) : Circle) : ℂ) - (zeta : ℂ)‖ = 1 - r
    rw [norm_circle_mul_exp_sub, neg_div, Real.sin_neg, abs_neg, hsin_half]; dsimp [r]; norm_num
  have hp_norm : ‖(ξp : ℂ) - (zeta : ℂ)‖ = 1 - r := by
    change ‖((zeta * Circle.exp θ : Circle) : ℂ) - (zeta : ℂ)‖ = 1 - r
    rw [norm_circle_mul_exp_sub, hsin_half]; dsimp [r]; norm_num
  have hdist_lt2 : ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2 := by
    have h1 := norm_sub_le ((ξp : ℂ) - (zeta : ℂ)) ((ξm : ℂ) - (zeta : ℂ))
    rw [show ((ξp : ℂ) - (zeta : ℂ)) - ((ξm : ℂ) - (zeta : ℂ)) = (ξp : ℂ) - (ξm : ℂ) by ring,
      hm_norm, hp_norm] at h1; dsimp [r] at h1 ⊢; linarith
  have hξp_not : (ξp : ℂ) ∉ contourOmega ξm ξp r := fun hmem ↦ by
    obtain ⟨_, _, _, him_lt⟩ := hmem
    obtain ⟨hμp, _, hσ⟩ := conj_contourMidpoint_mul_endpoints hdist_lt2
    rw [← hσ, show (starRingEnd ℂ (contourMidpoint ξm ξp) * (ξp : ℂ)).re =
        ‖(ξm : ℂ) + (ξp : ℂ)‖ / 2 by rw [hμp]; simp,
      mul_comm (‖(ξm : ℂ) + (ξp : ℂ)‖ / 2)] at him_lt
    exact (lt_irrefl _) him_lt
  have hcos_half : Real.cos (θ / 2) = Real.sqrt 63 / 8 := by
    have hcos_nn : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ_Ioo.1, Real.pi_pos], by linarith [hθ_Ioo.2, Real.pi_pos]⟩
    have hsc := Real.sin_sq_add_cos_sq (θ / 2); rw [hsin_half] at hsc
    rw [← Real.sqrt_sq hcos_nn, show Real.cos (θ / 2) ^ 2 = 63 / 8 ^ 2 by linarith,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hcos_θ : Real.cos θ = 31 / 32 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos_half, div_pow, Real.sq_sqrt (by norm_num)] at h; linarith
  have hsin_θ : Real.sin θ = Real.sqrt 63 / 32 := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hsin_half, hcos_half] at h; linarith
  have hξp_val : (ξp : ℂ) = ((31 / 32 : ℝ) : ℂ) + ((Real.sqrt 63 / 32 : ℝ) : ℂ) * I := by
    change ((zeta * Circle.exp θ : Circle) : ℂ) = _
    rw [Circle.coe_mul, show (zeta : ℂ) = 1 from Circle.coe_one, one_mul, circleExp_coe_eq,
      hcos_θ, hsin_θ]
  have hξm_val : (ξm : ℂ) = ((31 / 32 : ℝ) : ℂ) - ((Real.sqrt 63 / 32 : ℝ) : ℂ) * I := by
    change ((zeta * Circle.exp (-θ) : Circle) : ℂ) = _
    rw [Circle.coe_mul, show (zeta : ℂ) = 1 from Circle.coe_one, one_mul, circleExp_coe_eq,
      Real.cos_neg, Real.sin_neg, hcos_θ, hsin_θ]; push_cast; ring
  have hsum_val : (ξm : ℂ) + (ξp : ℂ) = ((31 / 16 : ℝ) : ℂ) := by
    rw [hξm_val, hξp_val]; push_cast; ring
  have hμ_one : contourMidpoint ξm ξp = 1 := by
    rw [contourMidpoint_def, hsum_val, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  let ξpC : ℂ := (ξp : ℂ); have hξpC : ‖ξpC‖ = 1 := ξp.norm_coe
  have hξp_conj : starRingEnd ℂ ξpC =
      ((31 / 32 : ℝ) : ℂ) - ((Real.sqrt 63 / 32 : ℝ) : ℂ) * I := by
    dsimp [ξpC]; rw [hξp_val, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]; ring
  let z₀ : ℂ := ((31 / 32 : ℂ) + (1 / 1024 : ℂ) * I) * ξpC
  have hz₀_ball : z₀ ∈ ball (zeta : ℂ) (1 - r) := by
    rw [Metric.mem_ball, Complex.dist_eq, show (zeta : ℂ) = 1 from Circle.coe_one,
      show ‖z₀ - 1‖ = ‖starRingEnd ℂ ξpC * (z₀ - 1)‖ by
        rw [norm_mul, Complex.norm_conj, hξpC, one_mul],
      show starRingEnd ℂ ξpC * (z₀ - 1) = (((Real.sqrt 63 / 32 + 1 / 1024 : ℝ) : ℂ)) * I by
        rw [show starRingEnd ℂ ξpC * (z₀ - 1) = ((31 / 32 : ℂ) + (1 / 1024 : ℂ) * I) *
            (ξpC * starRingEnd ℂ ξpC) - starRingEnd ℂ ξpC by dsimp [z₀]; ring,
          self_mul_star_of_norm_eq_one hξpC, mul_one, hξp_conj]; push_cast; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
    have hsqrt_lt : Real.sqrt 63 < 255 / 32 :=
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 255 / 32))
    dsimp [r]; linarith
  have hz₀_not : z₀ ∉ closure (contourOmega ξm ξp r) := by
    have hclosed : IsClosed {w : ℂ | (starRingEnd ℂ ξpC * w).im ≤ 0} :=
      isClosed_le (Complex.continuous_im.comp (continuous_const.mul continuous_id)) continuous_const
    have hsub : closure (contourOmega ξm ξp r) ⊆
        {w : ℂ | (starRingEnd ℂ ξpC * w).im ≤ 0} := hclosed.closure_subset_iff.mpr fun w hw ↦ by
      obtain ⟨_, _, _, him_lt⟩ := hw
      rw [hμ_one, map_one, one_mul] at him_lt
      have hc_val : ‖(ξm : ℂ) + (ξp : ℂ)‖ / 2 = 31 / 32 := by
        rw [hsum_val, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
      have hs₀_val : ‖(ξp : ℂ) - (ξm : ℂ)‖ / 2 = Real.sqrt 63 / 32 := by
        rw [hξp_val, hξm_val, show (((31 / 32 : ℝ) : ℂ) + ((Real.sqrt 63 / 32 : ℝ) : ℂ) * I) -
            (((31 / 32 : ℝ) : ℂ) - ((Real.sqrt 63 / 32 : ℝ) : ℂ) * I) =
            ((Real.sqrt 63 / 16 : ℝ) : ℂ) * I by push_cast; ring,
          norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by positivity)]; ring
      rw [hc_val, hs₀_val] at him_lt
      have h_ineq : (31 / 32 : ℝ) * w.im - (Real.sqrt 63 / 32) * w.re < 0 := by
        linarith [mul_le_mul_of_nonneg_left (le_abs_self w.im) (by norm_num : (0 : ℝ) ≤ 31 / 32)]
      change (starRingEnd ℂ ξpC * w).im ≤ 0; rw [hξp_conj]
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; linarith
    intro hmem
    have him_le : (starRingEnd ℂ ξpC * z₀).im ≤ 0 := hsub hmem
    rw [show starRingEnd ℂ ξpC * z₀ =
        ((31 / 32 : ℂ) + (1 / 1024 : ℂ) * I) * (ξpC * starRingEnd ℂ ξpC) by dsimp [z₀]; ring,
      self_mul_star_of_norm_eq_one hξpC, mul_one] at him_le
    norm_num at him_le
  exact ⟨hθ_Ioo, ⟨by rw [hm_norm], by rw [hm_norm]; dsimp [r]; norm_num⟩,
    ⟨by rw [hp_norm], by rw [hp_norm]; dsimp [r]; norm_num⟩,
    ⟨by rw [Metric.mem_closedBall, Complex.dist_eq, hp_norm], hξp_not⟩,
    ⟨z₀, hz₀_ball, hz₀_not⟩⟩

end ErratumLine448

end Papers.arxiv_2306_13722

end
