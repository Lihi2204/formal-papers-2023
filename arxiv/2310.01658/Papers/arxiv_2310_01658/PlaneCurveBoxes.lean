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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2310_01658.BoxBounds
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import PaperLib.Analysis.Complex.MultivariableRouche
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2310_01658.OneVarPuiseux
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Geometric Conformal-Box Proof for Plane Curves and Fixed Points of `Γ`

Formalization of Remark 3.6 (repaired conformal-box diameter bound), the second (geometric) proof of
Theorem 3.4 (`\label{OneVarEC}`), and Corollary 3.7 (Zariski density of fixed points of `Γ`) in
Section 3.2 of Sebastian Eterović and Adele Padgett, *Some equations involving the gamma function*,
`arXiv:2310.01658` (`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».diam_closure_gammaBox_le`: repaired Remark 3.6 diameter bound on
  `closure (gammaBox β R)`.
- `Papers.«arxiv-2310.01658».exists_zero_Gamma_sub_in_gammaBox`: Rouché root existence for
  `Γ(z) - A(z)` inside `gammaBox β R`.
- `Papers.«arxiv-2310.01658».infinite_zeros_Gamma_secondProof`,
  `Papers.«arxiv-2310.01658».infinite_poleFree_zeros_Gamma_secondProof`: geometric second proof of
  Theorem 3.4 (`\label{OneVarEC}`).
- `Papers.«arxiv-2310.01658».infinite_fixedPoints_Gamma`,
  `Papers.«arxiv-2310.01658».zariskiDense_fixedPoints_Gamma`: Corollary 3.7.

## Source correspondence

- Theorem 3.4 second proof (`\label{OneVarEC}`, lines 667–785):
  `infinite_poleFree_zeros_Gamma_secondProof`.
- Remark 3.6 (lines 787–789): `diam_closure_gammaBox_le`.
- Corollary 3.7 (lines 791–796): `zariskiDense_fixedPoints_Gamma`.

## Formalization notes

- Remark 3.6 uses the repaired `1 / ψ(Re β)` rate from `BoxBounds.lean`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_01658

open Bornology Complex Filter Metric Polynomial Set Topology
open scoped Real

/-! ### Part 1: Conformal-Box Geometry and Diameter Bound -/

section ConformalBoxGeometry

private lemma nonpole_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Diameter bound for `closure (gammaBox β R)`: for every `β ∈ Complex.gammaQuadrant`,
`m > 0`, and `‖Complex.Gamma β‖ < R ≤ ‖Complex.Gamma (β + m)‖`, the diameter of
`closure (gammaBox β R)` is at most
`2 * (m + (m * (π / 2 + 1 / (2 * β.re)) + 2 * π) / Real.digamma β.re)`. -/
theorem diam_closure_gammaBox_le {β : ℂ} (hβ : β ∈ Complex.gammaQuadrant) {m R : ℝ}
    (hm : 0 < m) (hRlo : ‖Complex.Gamma β‖ < R) (hRhi : R ≤ ‖Complex.Gamma (β + (m : ℂ))‖) :
    Metric.diam (closure (gammaBox β R)) ≤
      2 * (m + (m * (π / 2 + 1 / (2 * β.re)) + 2 * π) / Real.digamma β.re) := by
  have hβre : Real.gammaMinPos < β.re := (Complex.mem_gammaQuadrant_iff.mp hβ).1
  have hβpos : 0 < β.re := Real.gammaMinPos_pos.trans hβre
  have hdig : 0 < Real.digamma β.re := (Real.digamma_pos_iff_gammaMinPos_lt hβpos).mpr hβre
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Complex.dist_eq]
  have h1 := norm_sub_le_of_mem_closure_gammaBox hβ hm hRlo hRhi hz₁
  have h2 := norm_sub_le_of_mem_closure_gammaBox hβ hm hRlo hRhi hz₂
  have htri := norm_sub_le (z₁ - β) (z₂ - β)
  rw [sub_sub_sub_cancel_right] at htri
  linarith

/-- One-variable Rouch\'e zero-existence in a conformal box: given `A : ℂ → ℂ`, a point
`ξ ∈ Complex.gammaQuadrant` with `A ξ ≠ 0` and `‖Complex.Gamma ξ‖ = ‖A ξ‖ / 4`, if `β` is the
opposite-ray corner on `S(ξ, ξ*)`, `R = 4 * ‖A ξ‖`, `A` is continuous on
`closure (gammaBox β R)`, and `‖A z - A ξ‖ < ‖A ξ‖ / 4` on `closure (gammaBox β R)`,
then `∃ w ∈ gammaBox β R, Complex.Gamma w = A w`. -/
theorem exists_zero_Gamma_sub_in_gammaBox {A : ℂ → ℂ} {ξ β : ℂ}
    (hβ : β ∈ Complex.gammaQuadrant) (hAξ : A ξ ≠ 0)
    (hGβ_dir : Complex.Gamma β = -((((‖A ξ‖ / 4) / ‖A ξ‖ : ℝ) : ℂ) * A ξ))
    (hA_cont : ContinuousOn A (closure (gammaBox β (4 * ‖A ξ‖))))
    (hA_close : ∀ z ∈ closure (gammaBox β (4 * ‖A ξ‖)), ‖A z - A ξ‖ < ‖A ξ‖ / 4) :
    ∃ w ∈ gammaBox β (4 * ‖A ξ‖), Complex.Gamma w = A w := by
  have hAξ_pos : 0 < ‖A ξ‖ := norm_pos_iff.mpr hAξ
  set r : ℝ := ‖A ξ‖ / 4
  set R : ℝ := 4 * ‖A ξ‖
  have hr_pos : 0 < r := by positivity
  have hnormβ : ‖Complex.Gamma β‖ = r := by
    rw [hGβ_dir, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hAξ_pos.ne']
  have hR_gt : ‖Complex.Gamma β‖ < R := by rw [hnormβ]; dsimp only [r, R]; linarith
  have hcl_sub : closure (gammaBox β R) ⊆ Complex.gammaQuadrant := fun z hz ↦ by
    rw [closure_gammaBox hβ hR_gt] at hz; exact hz.1
  have huniq : ∃! z : ℂ, z ∈ gammaBox β R ∧ Complex.Gamma z = A ξ :=
    existsUnique_Gamma_eq_in_gammaBox_of_opposite_ray hβ hr_pos
      (by dsimp only [r]; linarith) (by dsimp only [R]; linarith) hGβ_dir
  obtain ⟨x₀, hx₀_spec, hx₀_uniq⟩ := huniq
  let Ω_coord : Fin 1 → Set ℂ := fun _ ↦ gammaBox β R
  let φ : Fin 1 → ℂ → ℂ := fun _ z ↦ Complex.Gamma z - A ξ
  let g : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z _ ↦ Complex.Gamma (z 0) - A (z 0)
  have hφ_cont : ∀ k : Fin 1, ContinuousOn (φ k) (closure (Ω_coord k)) := fun _ z hz ↦
    ((Complex.hasDerivAt_Gamma_of_mem (hcl_sub hz)).continuousAt.sub
      continuousAt_const).continuousWithinAt
  have hg_cont : ContinuousOn g (closure (Set.univ.pi Ω_coord)) := by
    refine continuousOn_pi.2 fun _ ↦ ContinuousOn.sub ?_ ?_
    · have hG_cont : ContinuousOn Complex.Gamma (closure (gammaBox β R)) := fun z hz ↦
        (Complex.hasDerivAt_Gamma_of_mem (hcl_sub hz)).continuousAt.continuousWithinAt
      exact hG_cont.comp (continuous_apply 0).continuousOn fun z hz ↦ by
        rw [closure_pi_set] at hz; exact hz 0 trivial
    · exact hA_cont.comp (continuous_apply 0).continuousOn fun z hz ↦ by
        rw [closure_pi_set] at hz; exact hz 0 trivial
  have hrouche : ∀ z ∈ frontier (Set.univ.pi Ω_coord),
      ∃ k : Fin 1, ‖g z k - φ k (z k)‖ < ‖φ k (z k)‖ := by
    intro z hz
    rw [mem_frontier_univ_pi_iff (fun _ ↦ isOpen_gammaBox hβ hR_gt)] at hz
    obtain ⟨_, k, hk_fr⟩ := hz
    obtain rfl : k = 0 := Subsingleton.elim k 0
    refine ⟨0, ?_⟩
    rw [frontier_gammaBox_eq_gammaBoxBoundary hβ hR_gt] at hk_fr
    have hz_cl : z 0 ∈ closure (gammaBox β R) :=
      frontier_subset_closure (by rwa [frontier_gammaBox_eq_gammaBoxBoundary hβ hR_gt])
    have hdiff : g z 0 - φ 0 (z 0) = -(A (z 0) - A ξ) := by dsimp only [g, φ]; ring
    rw [hdiff, norm_neg]
    have hbdry := min_le_norm_Gamma_sub_on_gammaBoxBoundary hβ hr_pos hAξ hGβ_dir hk_fr
    have hmin_eq : min (‖A ξ‖ - r) (R - ‖A ξ‖) = 3 * ‖A ξ‖ / 4 := by
      dsimp only [r, R]
      have h1 : ‖A ξ‖ - ‖A ξ‖ / 4 = 3 * ‖A ξ‖ / 4 := by ring
      have h2 : 4 * ‖A ξ‖ - ‖A ξ‖ = 3 * ‖A ξ‖ := by ring
      rw [h1, h2, min_eq_left (by linarith)]
    rw [hmin_eq] at hbdry
    have hcl := hA_close (z 0) hz_cl
    dsimp only [φ, r] at hcl ⊢
    linarith
  obtain ⟨w, hwΩ, hgw⟩ := Complex.exists_eq_zero_of_multivariableRouche_product
    (fun _ ↦ isOpen_gammaBox hβ hR_gt)
    (fun _ ↦ isBounded_gammaBox hβ hR_gt)
    (φ := φ) (φ' := fun _ ↦ Complex.Gamma x₀ * Complex.digamma x₀) (x₀ := fun _ ↦ x₀)
    hφ_cont (fun _ ↦ hx₀_spec.1) (fun _ ↦ sub_eq_zero.mpr hx₀_spec.2)
    (fun _ z hz hφz ↦ hx₀_uniq z ⟨hz, sub_eq_zero.mp hφz⟩)
    (fun _ ↦ (Complex.hasDerivAt_Gamma_of_mem (hcl_sub (subset_closure hx₀_spec.1))).sub_const
      (A ξ))
    (fun _ ↦ mul_ne_zero
      (Complex.Gamma_ne_zero
        (Complex.nonpole_of_mem_gammaQuadrant (hcl_sub (subset_closure hx₀_spec.1))))
      (Complex.digamma_ne_zero_of_re_pos_of_im_pos
        (Real.gammaMinPos_pos.trans
          (Complex.mem_gammaQuadrant_iff.mp (hcl_sub (subset_closure hx₀_spec.1))).1)
        (Complex.mem_gammaQuadrant_iff.mp (hcl_sub (subset_closure hx₀_spec.1))).2))
    hg_cont hrouche
  exact ⟨w 0, hwΩ 0 trivial, sub_eq_zero.mp (congrFun hgw 0)⟩

end ConformalBoxGeometry

/-! ### Part 2: Thin-Annulus Zero Existence, Theorem 3.4 (`\label{OneVarEC}`), and Corollary 3.7 -/

section ThinAnnulusAndSecondProof

private lemma circleArc_re (r t : ℝ) :
    ((r : ℂ) * Complex.exp ((t : ℂ) * I)).re = r * Real.cos t := by
  simp [Complex.exp_ofReal_mul_I_re]

private lemma circleArc_im (r t : ℝ) :
    ((r : ℂ) * Complex.exp ((t : ℂ) * I)).im = r * Real.sin t := by
  simp [Complex.exp_ofReal_mul_I_im]

private lemma circleArc_norm {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) * Complex.exp ((t : ℂ) * I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma circleArc_arg {r t : ℝ} (hr : 0 < r) (ht1 : 0 < t) (ht2 : t < π / 2) :
    ((r : ℂ) * Complex.exp ((t : ℂ) * I)).arg = t := by
  rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma circleArc_mem_gammaQuadrant {r t : ℝ} (hr : 100 ≤ r)
    (ht : t ∈ Icc (1 / 4 : ℝ) (π / 2 - 3 / r)) :
    (r : ℂ) * Complex.exp ((t : ℂ) * I) ∈ Complex.gammaQuadrant := by
  have hr_pos : 0 < r := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have h3r_pos : 0 < 3 / r := by positivity
  have h3r_le : 3 / r ≤ 3 / 100 := by rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith
  have ht₂_lt : π / 2 - 3 / r < π / 2 := by linarith
  have ht_lt_pi : t < π := by linarith [ht.2, Real.pi_pos]
  rw [Complex.mem_gammaQuadrant_iff, circleArc_re, circleArc_im]
  refine ⟨?_, mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi)⟩
  have hcos_ge : Real.cos (π / 2 - 3 / r) ≤ Real.cos t :=
    Real.strictAntiOn_cos.antitoneOn ⟨ht_pos.le, ht_lt_pi.le⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩ ht.2
  rw [Real.cos_pi_div_two_sub] at hcos_ge
  have hsin_gt := Real.sin_gt_sub_cube h3r_pos
  have hsq_le : (3 / r) ^ 2 ≤ 1 / 100 := by nlinarith
  have hcube : (3 / r) ^ 3 / 6 ≤ (3 / r) / 100 := by
    have hpow : (3 / r) ^ 3 = (3 / r) ^ 2 * (3 / r) := by ring
    rw [hpow]; nlinarith
  have hsin_ge : (3 / r) * (99 / 100) ≤ Real.sin (3 / r) := by linarith
  have hmul : 2 ≤ r * Real.sin (3 / r) := by
    have h1 := mul_le_mul_of_nonneg_left hsin_ge hr_pos.le
    have hsimp : r * ((3 / r) * (99 / 100)) = 297 / 100 := by field_simp [hr_pos.ne']; ring
    linarith
  have hle := mul_le_mul_of_nonneg_left hcos_ge hr_pos.le
  linarith [Real.gammaMinPos_lt_two]

private lemma abs_log_norm_Gamma_circleArc_sub_le {r t : ℝ} (hr : 100 ≤ r)
    (ht : t ∈ Icc (1 / 4 : ℝ) (π / 2 - 3 / r)) :
    |Real.log ‖Complex.Gamma ((r : ℂ) * Complex.exp ((t : ℂ) * I))‖ -
      (r * (Real.cos t * Real.log r - t * Real.sin t - Real.cos t) -
        (1 / 2) * Real.log r + Real.log (2 * π) / 2)| ≤ 1 := by
  have hr_pos : 0 < r := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have ht_lt : t < π / 2 :=
    lt_of_le_of_lt ht.2 (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hr_pos])
  have hre_pos : 0 < ((r : ℂ) * Complex.exp ((t : ℂ) * I)).re :=
    Real.gammaMinPos_pos.trans
      (Complex.mem_gammaQuadrant_iff.mp (circleArc_mem_gammaQuadrant hr ht)).1
  have hst := Complex.abs_log_norm_Gamma_sub_stirling_le_of_re_pos hre_pos
  rw [circleArc_norm hr_pos, circleArc_re, circleArc_im, circleArc_arg hr_pos ht_pos ht_lt] at hst
  have h2r : 2 / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
  have halg : (r * Real.cos t - 1 / 2) * Real.log r - r * Real.sin t * t - r * Real.cos t +
      Real.log (2 * π) / 2 =
      r * (Real.cos t * Real.log r - t * Real.sin t - Real.cos t) -
        (1 / 2) * Real.log r + Real.log (2 * π) / 2 := by ring
  rw [halg] at hst
  exact hst.trans h2r

private lemma abs_log_two_pi_div_two_le : |Real.log (2 * π) / 2| ≤ 2 := by
  have h1 : (1 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  have h2 : 2 * π < Real.exp 4 := by
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (2.71 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith
    have he4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.pi_lt_four]
  have hpos : 0 ≤ Real.log (2 * π) := Real.log_nonneg h1.le
  have hhi : Real.log (2 * π) < 4 := (Real.log_lt_iff_lt_exp (by positivity)).mpr h2
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma circleArc_re_ge_of_stirling_ge {r t₀ : ℝ} (hr : 100 ≤ r) (hlog : 10 ≤ Real.log r)
    (ht₀ : t₀ ∈ Icc (1 / 4 : ℝ) (π / 2 - 3 / r))
    (hmain_ge : -(r / 10) ≤ r * (Real.cos t₀ * Real.log r - t₀ * Real.sin t₀ - Real.cos t₀)) :
    r / (4 * Real.log r) ≤ r * Real.cos t₀ := by
  have hr_pos : 0 < r := by linarith
  have ht_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) ht₀.1
  have ht_lt_pi2 : t₀ < π / 2 :=
    lt_of_le_of_lt ht₀.2 (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hr_pos])
  by_cases ht_half : t₀ ≤ π / 4
  · have hcos_ge : Real.cos (π / 4) ≤ Real.cos t₀ :=
      Real.strictAntiOn_cos.antitoneOn ⟨ht_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht_half
    rw [Real.cos_pi_div_four] at hcos_ge
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv : 1 / (4 * Real.log r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    calc r / (4 * Real.log r) = r * (1 / (4 * Real.log r)) := by ring
      _ ≤ r * Real.cos t₀ :=
          mul_le_mul_of_nonneg_left (hinv.trans (by linarith : 1 / 2 ≤ Real.cos t₀)) hr_pos.le
  · push Not at ht_half
    have hcos_pos : 0 < Real.cos t₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt_pi2⟩
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin t₀ := by
      rw [← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], ht_lt_pi2.le⟩ ht_half.le
    have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have ht_sin : 1 / 2 < t₀ * Real.sin t₀ := by
      have ht_lo : 3 / 4 < t₀ := by linarith [Real.pi_gt_three]
      nlinarith
    have hts_mul : r / 2 < r * (t₀ * Real.sin t₀) := by nlinarith
    have hrc_nn : 0 ≤ r * Real.cos t₀ := mul_nonneg hr_pos.le hcos_pos.le
    have halg : r * (Real.cos t₀ * Real.log r - t₀ * Real.sin t₀ - Real.cos t₀) =
        r * Real.cos t₀ * Real.log r - r * (t₀ * Real.sin t₀) - r * Real.cos t₀ := by ring
    have hre_mul : r / 4 ≤ r * Real.cos t₀ * Real.log r := by
      linarith only [hmain_ge, halg, hts_mul, hrc_nn, hr_pos]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * Real.log r)]
    have h4 : r * Real.cos t₀ * (4 * Real.log r) = 4 * (r * Real.cos t₀ * Real.log r) := by ring
    linarith only [hre_mul, h4]

private lemma circleArc_Gamma_gt_quarter_A {r c₁ c₂ q a : ℝ}
    (hr : 100 ≤ r) (hlog : 10 ≤ Real.log r) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ha_lo : c₁ * r ^ q ≤ a) (ha_hi : a ≤ c₂ * r ^ q)
    (hdec : |q| * Real.log r + 5 * Real.log r +
      |Real.log (c₁ / 4)| + |Real.log (c₂ / 4)| + 10 < r / 10) :
    a / 4 < ‖Complex.Gamma ((r : ℂ) * Complex.exp (((1 / 4 : ℝ) : ℂ) * I))‖ := by
  have hr_pos : 0 < r := by linarith
  set t₁ : ℝ := 1 / 4
  have h3r : 3 / r ≤ 3 / 100 := by rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith
  have ht₁_mem : t₁ ∈ Icc (1 / 4 : ℝ) (π / 2 - 3 / r) :=
    ⟨le_rfl, by dsimp only [t₁]; linarith [Real.pi_gt_three]⟩
  have hst := (abs_le.mp (abs_log_norm_Gamma_circleArc_sub_le hr ht₁_mem)).1
  have hcos_t₁ : 1 / 2 ≤ Real.cos t₁ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t₁)
    dsimp only [t₁] at h1 ⊢; linarith
  have hmain : 3 * r ≤ r * (Real.cos t₁ * Real.log r - t₁ * Real.sin t₁ - Real.cos t₁) := by
    have hcos_le : Real.cos t₁ ≤ 1 := Real.cos_le_one t₁
    have hsin_le : Real.sin t₁ ≤ 1 := Real.sin_le_one t₁
    have hsub : 3 ≤ Real.cos t₁ * Real.log r - t₁ * Real.sin t₁ - Real.cos t₁ := by
      dsimp only [t₁] at hsin_le ⊢
      nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by linarith [Real.pi_gt_three])]
    nlinarith
  have hq_le : q * Real.log r ≤ |q| * Real.log r :=
    mul_le_mul_of_nonneg_right (le_abs_self q) (by linarith)
  have hlogG_ge : 3 * r - (1 / 2) * Real.log r - 3 ≤
      Real.log ‖Complex.Gamma ((r : ℂ) * Complex.exp ((t₁ : ℂ) * I))‖ := by
    generalize r * (Real.cos t₁ * Real.log r - t₁ * Real.sin t₁ - Real.cos t₁) = M at hst hmain
    linarith only [hst, hmain, (abs_le.mp abs_log_two_pi_div_two_le).1]
  have hApos : 0 < a / 4 := by linarith [mul_pos hc₁ (Real.rpow_pos_of_pos hr_pos q)]
  have hlog_A_hi : Real.log (a / 4) ≤ Real.log (c₂ / 4) + q * Real.log r :=
    calc Real.log (a / 4) ≤ Real.log ((c₂ / 4) * r ^ q) :=
          Real.log_le_log hApos (by linarith)
      _ = Real.log (c₂ / 4) + q * Real.log r := by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hr_pos q).ne',
            Real.log_rpow hr_pos]
  have hlogA_le : Real.log (a / 4) ≤ |Real.log (c₂ / 4)| + |q| * Real.log r := by
    linarith only [hlog_A_hi, hq_le, le_abs_self (Real.log (c₂ / 4))]
  have hlog_lt : Real.log (a / 4) <
      Real.log ‖Complex.Gamma ((r : ℂ) * Complex.exp ((t₁ : ℂ) * I))‖ := by
    linarith only [hlogG_ge, hlogA_le, hdec, hlog, abs_nonneg (Real.log (c₁ / 4)), hr_pos]
  exact (Real.log_lt_log_iff hApos
    (Complex.norm_Gamma_pos_of_mem (circleArc_mem_gammaQuadrant hr ht₁_mem))).mp hlog_lt

private lemma circleArc_Gamma_lt_quarter_A {r c₁ c₂ q a : ℝ}
    (hr : 100 ≤ r) (hlog : 10 ≤ Real.log r) (hc₁ : 0 < c₁) (ha_lo : c₁ * r ^ q ≤ a)
    (hdec : |q| * Real.log r + 5 * Real.log r +
      |Real.log (c₁ / 4)| + |Real.log (c₂ / 4)| + 10 < r / 10) :
    ‖Complex.Gamma ((r : ℂ) * Complex.exp (((π / 2 - 3 / r : ℝ) : ℂ) * I))‖ < a / 4 := by
  have hr_pos : 0 < r := by linarith
  set t₂ : ℝ := π / 2 - 3 / r
  have h3r : 3 / r ≤ 3 / 100 := by rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith
  have ht₂_mem : t₂ ∈ Icc (1 / 4 : ℝ) t₂ :=
    ⟨by dsimp only [t₂]; linarith [Real.pi_gt_three], le_rfl⟩
  have hst := (abs_le.mp (abs_log_norm_Gamma_circleArc_sub_le hr ht₂_mem)).2
  have hcos_t₂ : r * Real.cos t₂ ≤ 3 := by
    rw [show Real.cos t₂ = Real.sin (3 / r) by dsimp only [t₂]; exact Real.cos_pi_div_two_sub _]
    calc r * Real.sin (3 / r) ≤ r * (3 / r) :=
          mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) hr_pos.le
      _ = 3 := by field_simp [hr_pos.ne']
  have hsin_t₂ : 1 / 2 ≤ Real.sin t₂ := by
    have h1 : Real.sin t₂ = Real.cos (3 / r) := by dsimp only [t₂]; exact Real.sin_pi_div_two_sub _
    have h2 := Real.one_sub_sq_div_two_le_cos (x := 3 / r)
    have hsq : (3 / r) ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := by
      have h3r_pos : 0 < 3 / r := by positivity
      nlinarith
    rw [h1]; linarith
  have ht₂_ge : 1 ≤ t₂ := by dsimp only [t₂]; linarith [Real.pi_gt_three]
  have hcos_nn : 0 ≤ r * Real.cos t₂ := by
    rw [show Real.cos t₂ = Real.sin (3 / r) by dsimp only [t₂]; exact Real.cos_pi_div_two_sub _]
    exact mul_nonneg hr_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_gt_three]))
  have hmain_le : r * (Real.cos t₂ * Real.log r - t₂ * Real.sin t₂ - Real.cos t₂) ≤
      3 * Real.log r - r / 2 := by
    have h1 : r * (Real.cos t₂ * Real.log r) ≤ 3 * Real.log r := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcos_t₂ (by linarith)
    have hts : 1 / 2 ≤ t₂ * Real.sin t₂ := by nlinarith
    have h2 : r / 2 ≤ r * (t₂ * Real.sin t₂) := by nlinarith
    nlinarith
  have hq_ge : -(|q| * Real.log r) ≤ q * Real.log r := by have := neg_abs_le q; nlinarith
  have hlogG_le : Real.log ‖Complex.Gamma ((r : ℂ) * Complex.exp ((t₂ : ℂ) * I))‖ ≤
      3 * Real.log r - r / 2 - (1 / 2) * Real.log r + 3 := by
    linarith only [hst, hmain_le, (abs_le.mp abs_log_two_pi_div_two_le).2]
  have hlo_pos : 0 < (c₁ / 4) * r ^ q := mul_pos (by positivity) (Real.rpow_pos_of_pos hr_pos q)
  have hlog_A_lo : Real.log (c₁ / 4) + q * Real.log r ≤ Real.log (a / 4) :=
    calc Real.log (c₁ / 4) + q * Real.log r = Real.log ((c₁ / 4) * r ^ q) := by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hr_pos q).ne',
            Real.log_rpow hr_pos]
      _ ≤ Real.log (a / 4) := Real.log_le_log hlo_pos (by linarith)
  have hlogA_ge : -(|Real.log (c₁ / 4)| + |q| * Real.log r) ≤ Real.log (a / 4) := by
    linarith only [hlog_A_lo, hq_ge, neg_abs_le (Real.log (c₁ / 4))]
  have hlog_lt : Real.log ‖Complex.Gamma ((r : ℂ) * Complex.exp ((t₂ : ℂ) * I))‖ <
      Real.log (a / 4) := by
    linarith only [hlogG_le, hlogA_ge, hdec, hlog, abs_nonneg (Real.log (c₂ / 4)), hr_pos]
  exact (Real.log_lt_log_iff
    (Complex.norm_Gamma_pos_of_mem (circleArc_mem_gammaQuadrant hr ht₂_mem))
    (by linarith)).mp hlog_lt

/-- On any sufficiently large circular arc `t ↦ r * exp(i * t)` in `Complex.gammaQuadrant`, there
exists a point `ξ ∈ Complex.gammaQuadrant` with exact modulus `‖ξ‖ = r`,
`‖Complex.Gamma ξ‖ = ‖A ξ‖ / 4`, and real part `r / (4 * Real.log r) ≤ ξ.re`. -/
private lemma exists_circle_level_point_with_large_re {A : ℂ → ℂ} {R₀ c₁ c₂ q : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_cont : ContinuousOn A {z : ℂ | z ∈ Complex.gammaQuadrant ∧ R₀ < ‖z‖})
    (hA_bounds : ∀ z : ℂ, z ∈ Complex.gammaQuadrant → R₀ < ‖z‖ →
      c₁ * ‖z‖ ^ q ≤ ‖A z‖ ∧ ‖A z‖ ≤ c₂ * ‖z‖ ^ q) :
    ∃ R₁ ≥ max R₀ 16, ∀ r : ℝ, R₁ ≤ r →
      ∃ ξ ∈ Complex.gammaQuadrant,
        ‖ξ‖ = r ∧ ‖Complex.Gamma ξ‖ = ‖A ξ‖ / 4 ∧ r / (4 * Real.log r) ≤ ξ.re := by
  have hlog_div : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hconst_div : Tendsto (fun r : ℝ ↦ (|Real.log (c₁ / 4)| + |Real.log (c₂ / 4)| + 10) / r)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdecay : Tendsto (fun r : ℝ ↦
      (|q| + 5) * (Real.log r / r) + (|Real.log (c₁ / 4)| + |Real.log (c₂ / 4)| + 10) / r)
      atTop (𝓝 0) := by
    simpa using (hlog_div.const_mul (|q| + 5)).add hconst_div
  obtain ⟨R_d, hR_d⟩ := (hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
    |>.exists_forall_of_atTop
  obtain ⟨R_log, hR_log⟩ := (Real.tendsto_log_atTop.eventually_ge_atTop (10 : ℝ))
    |>.exists_forall_of_atTop
  set R₁ : ℝ := max (max (R₀ + 1) 16) (max (max R_d R_log) 100)
  have hR₁_ge : max R₀ 16 ≤ R₁ := (max_le_max (by linarith) le_rfl).trans (le_max_left _ _)
  refine ⟨R₁, hR₁_ge, fun r hr ↦ ?_⟩
  have hr_100 : 100 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hr_pos : 0 < r := by linarith
  have hr_R₀ : R₀ < r := by
    have : R₀ + 1 ≤ R₁ := (le_max_left (R₀ + 1) 16).trans (le_max_left _ _)
    linarith
  have hlog_ge10 : 10 ≤ Real.log r :=
    hR_log r (((le_max_right R_d R_log).trans (le_max_left _ _)).trans (le_max_right _ _)
      |>.trans hr)
  have hdec_mul : |q| * Real.log r + 5 * Real.log r +
      |Real.log (c₁ / 4)| + |Real.log (c₂ / 4)| + 10 < r / 10 := by
    have hdec := hR_d r (((le_max_left R_d R_log).trans (le_max_left _ _)).trans
      (le_max_right _ _) |>.trans hr)
    have h1 := mul_lt_mul_of_pos_left hdec hr_pos
    have hlhs : r * ((|q| + 5) * (Real.log r / r) +
        (|Real.log (c₁ / 4)| + |Real.log (c₂ / 4)| + 10) / r) =
        |q| * Real.log r + 5 * Real.log r +
        |Real.log (c₁ / 4)| + |Real.log (c₂ / 4)| + 10 := by
      field_simp [hr_pos.ne']; ring
    linarith only [h1, hlhs]
  let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * I)
  set t₁ : ℝ := 1 / 4
  set t₂ : ℝ := π / 2 - 3 / r
  have ht₁_lt_t₂ : t₁ < t₂ := by
    dsimp only [t₁, t₂]
    have h3r : 3 / r ≤ 3 / 100 := by rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith
    linarith [Real.pi_gt_three]
  have hbd_arc (t : ℝ) (ht : t ∈ Icc t₁ t₂) : c₁ * r ^ q ≤ ‖A (γ t)‖ ∧ ‖A (γ t)‖ ≤ c₂ * r ^ q := by
    simpa only [γ, circleArc_norm hr_pos] using
      hA_bounds (γ t) (circleArc_mem_gammaQuadrant hr_100 ht)
        (by rw [circleArc_norm hr_pos]; exact hr_R₀)
  have ht₁_pos_val : ‖A (γ t₁)‖ / 4 < ‖Complex.Gamma (γ t₁)‖ :=
    circleArc_Gamma_gt_quarter_A hr_100 hlog_ge10 hc₁ hc₂
      (hbd_arc t₁ ⟨le_rfl, ht₁_lt_t₂.le⟩).1 (hbd_arc t₁ ⟨le_rfl, ht₁_lt_t₂.le⟩).2 hdec_mul
  have ht₂_neg_val : ‖Complex.Gamma (γ t₂)‖ < ‖A (γ t₂)‖ / 4 :=
    circleArc_Gamma_lt_quarter_A hr_100 hlog_ge10 hc₁
      (hbd_arc t₂ ⟨ht₁_lt_t₂.le, le_rfl⟩).1 hdec_mul
  let φ : ℝ → ℝ := fun t ↦ ‖Complex.Gamma (γ t)‖ - ‖A (γ t)‖ / 4
  have hγ_cont : Continuous γ :=
    continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hφ_cont : ContinuousOn φ (Icc t₁ t₂) := by
    have hG_cont : ContinuousOn (fun t : ℝ ↦ ‖Complex.Gamma (γ t)‖) (Icc t₁ t₂) :=
      ContinuousOn.norm fun t ht ↦
        ((Complex.hasDerivAt_Gamma_of_mem (show γ t ∈ Complex.gammaQuadrant from
          circleArc_mem_gammaQuadrant hr_100 ht)).continuousAt.comp
          hγ_cont.continuousAt).continuousWithinAt
    have hA_c : ContinuousOn (fun t : ℝ ↦ ‖A (γ t)‖ / 4) (Icc t₁ t₂) :=
      ((hA_cont.comp hγ_cont.continuousOn fun t ht ↦
        ⟨circleArc_mem_gammaQuadrant hr_100 ht, by rw [circleArc_norm hr_pos]; exact hr_R₀⟩).norm)
        |>.div_const 4
    exact hG_cont.sub hA_c
  obtain ⟨t₀, ht₀_mem, hφ0⟩ := intermediate_value_Icc' ht₁_lt_t₂.le hφ_cont
    (show (0 : ℝ) ∈ Icc (φ t₂) (φ t₁) from
      ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith⟩)
  have hGeq : ‖Complex.Gamma (γ t₀)‖ = ‖A (γ t₀)‖ / 4 := sub_eq_zero.mp hφ0
  refine ⟨γ t₀, circleArc_mem_gammaQuadrant hr_100 ht₀_mem, circleArc_norm hr_pos t₀, hGeq, ?_⟩
  rw [circleArc_re]
  have hst0 := (abs_le.mp (abs_log_norm_Gamma_circleArc_sub_le hr_100 ht₀_mem)).2
  rw [show (r : ℂ) * Complex.exp ((t₀ : ℂ) * I) = γ t₀ from rfl, hGeq] at hst0
  have hlo_pos : 0 < (c₁ / 4) * r ^ q := mul_pos (by positivity) (Real.rpow_pos_of_pos hr_pos q)
  have hlog_A_lo : Real.log (c₁ / 4) + q * Real.log r ≤ Real.log (‖A (γ t₀)‖ / 4) :=
    calc Real.log (c₁ / 4) + q * Real.log r = Real.log ((c₁ / 4) * r ^ q) := by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hr_pos q).ne',
            Real.log_rpow hr_pos]
      _ ≤ Real.log (‖A (γ t₀)‖ / 4) :=
        Real.log_le_log hlo_pos (by linarith [(hbd_arc t₀ ht₀_mem).1])
  have hq_ge : -(|q| * Real.log r) ≤ q * Real.log r := by have := neg_abs_le q; nlinarith
  have hmain_ge : -(r / 10) ≤
      r * (Real.cos t₀ * Real.log r - t₀ * Real.sin t₀ - Real.cos t₀) := by
    linarith only [hst0, hlog_A_lo, hq_ge, (abs_le.mp abs_log_two_pi_div_two_le).2,
      neg_abs_le (Real.log (c₁ / 4)), abs_nonneg (Real.log (c₂ / 4)), hdec_mul, hlog_ge10]
  exact circleArc_re_ge_of_stirling_ge hr_100 hlog_ge10 ht₀_mem hmain_ge

/-- For any continuous branch $A$ on $\{z \in Q_{\alpha, 0} \mid R_0 < \|z\|\}$ with two-sided
power-law bounds and uniform relative stability, there exists a threshold $R_\ast \ge \max(R_0, 1)$
such that for every radius $r \ge R_\ast$, there is a solution $w \in Q_{\alpha, 0}$ of
$\Gamma(w) = A(w)$ with $R_0 < \|w\|$ and $\|w\| \in (r - 1/4, r + 1/4)$. -/
lemma exists_zero_in_thin_annulus_upper {A : ℂ → ℂ} {R₀ c₁ c₂ q : ℝ}
    (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_cont : ContinuousOn A {z : ℂ | z ∈ Complex.gammaQuadrant ∧ R₀ < ‖z‖})
    (hA_bounds : ∀ z : ℂ, z ∈ Complex.gammaQuadrant → R₀ < ‖z‖ →
      c₁ * ‖z‖ ^ q ≤ ‖A z‖ ∧ ‖A z‖ ≤ c₂ * ‖z‖ ^ q)
    (hA_rel : ∀ (ε D : ℝ), 0 < ε → 0 < D → ∃ N ≥ R₀, ∀ z w : ℂ,
      z ∈ Complex.gammaQuadrant → z + w ∈ Complex.gammaQuadrant →
      N ≤ ‖z‖ → ‖w‖ ≤ D → ‖A (z + w) - A z‖ < ε * ‖A z‖) :
    ∃ R_star ≥ max R₀ 1, ∀ r : ℝ, R_star ≤ r →
      ∃ w ∈ Complex.gammaQuadrant,
        R₀ < ‖w‖ ∧ r - 1 / 4 < ‖w‖ ∧ ‖w‖ < r + 1 / 4 ∧ Complex.Gamma w = A w := by
  obtain ⟨R₁, _, hcirc⟩ :=
    exists_circle_level_point_with_large_re hc₁ hc₂ hA_cont hA_bounds
  obtain ⟨N, _, hN⟩ := hA_rel (1 / 4) 1 (by norm_num) one_pos
  set M_dig : ℝ := 5 * (Real.log 16 + 4 * π + 1)
  obtain ⟨X_dig, hX_dig⟩ := (Real.tendsto_digamma_atTop.eventually_ge_atTop M_dig)
    |>.exists_forall_of_atTop
  have hdiv_top : Tendsto (fun r : ℝ ↦ r / (4 * Real.log r)) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ (4 * Real.log r) / r) atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [mul_div_assoc] using h0.const_mul 4
    have hpos : ∀ᶠ r : ℝ in atTop, 0 < (4 * Real.log r) / r := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      exact div_pos (mul_pos (by norm_num) (Real.log_pos hr)) (by linarith)
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h1, hpos⟩)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r _
    simp [Function.comp_apply, inv_div]
  obtain ⟨R_dig, hR_dig⟩ := (hdiv_top.eventually_ge_atTop (max X_dig 2)).exists_forall_of_atTop
  set R_star : ℝ := max (max R₁ R_dig) (max (R₀ + 1) (max N 2))
  refine ⟨R_star, ?_, fun r hr ↦ ?_⟩
  · have h1 : R₀ + 1 ≤ R_star := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : (2 : ℝ) ≤ R_star := ((le_max_right N 2).trans (le_max_right _ _)).trans
      (le_max_right _ _)
    exact max_le (by linarith) (by linarith)
  have hr_R₁ : R₁ ≤ r := ((le_max_left R₁ R_dig).trans (le_max_left _ _)).trans hr
  have hr_Rdig : R_dig ≤ r := ((le_max_right R₁ R_dig).trans (le_max_left _ _)).trans hr
  have hr_R₀ : R₀ + 1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr_N : N ≤ r := ((le_max_left N 2).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hr)
  obtain ⟨ξ, hξQ, hξ_norm, hGξ_eq, hξ_re⟩ := hcirc r hr_R₁
  have hξ_re_ge : X_dig ≤ ξ.re := ((le_max_left X_dig 2).trans (hR_dig r hr_Rdig)).trans hξ_re
  have hAξ_pos : 0 < ‖A ξ‖ :=
    lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith) q))
      (hA_bounds ξ hξQ (by linarith)).1
  have hAξ_ne : A ξ ≠ 0 := norm_pos_iff.mp hAξ_pos
  obtain ⟨β, hβQ, hξre_le_βre, _, hβ_dist, hGβ_norm, hGβ_dir⟩ :=
    exists_beta_on_modCurve_opposite hξQ hAξ_ne
  rw [hGξ_eq] at hGβ_norm hGβ_dir
  have hR_gt : ‖Complex.Gamma β‖ < 4 * ‖A ξ‖ := by rw [hGβ_norm]; linarith
  have hdig_ξ : M_dig ≤ Real.digamma ξ.re := hX_dig ξ.re hξ_re_ge
  have hdig_β : M_dig ≤ Real.digamma β.re := hX_dig β.re (hξ_re_ge.trans hξre_le_βre)
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hM_pos : 0 < M_dig := by dsimp only [M_dig]; linarith [Real.pi_pos]
  have hbox_close : ∀ z ∈ closure (gammaBox β (4 * ‖A ξ‖)), ‖z - ξ‖ < 1 / 4 :=
    fun z hz ↦ by
    have h1 := norm_sub_le_log_ratio_add_two_pi_div_digamma hβQ hR_gt hz
    have hratio : 4 * ‖A ξ‖ / ‖Complex.Gamma β‖ = 16 := by
      rw [hGβ_norm]; field_simp [hAξ_pos.ne']; norm_num
    rw [hratio] at h1
    have h1' : ‖z - β‖ ≤ (Real.log 16 + 2 * π) / M_dig :=
      h1.trans (div_le_div_of_nonneg_left (by linarith [Real.pi_pos]) hM_pos hdig_β)
    have h2' : ‖β - ξ‖ ≤ 2 * π / M_dig :=
      hβ_dist.trans (div_le_div_of_nonneg_left (by positivity) hM_pos hdig_ξ)
    have htri := norm_add_le (z - β) (β - ξ)
    rw [sub_add_sub_cancel] at htri
    have hsum : (Real.log 16 + 2 * π) / M_dig + 2 * π / M_dig =
        (Real.log 16 + 4 * π) / M_dig := by ring
    have hlt_quarter : (Real.log 16 + 4 * π) / M_dig < 1 / 4 := by
      rw [div_lt_div_iff₀ hM_pos (by norm_num)]
      dsimp only [M_dig]; linarith [Real.pi_pos]
    linarith
  have hbox_sub : closure (gammaBox β (4 * ‖A ξ‖)) ⊆
      {z : ℂ | z ∈ Complex.gammaQuadrant ∧ R₀ < ‖z‖} := fun z hz ↦ by
    have hzQ : z ∈ Complex.gammaQuadrant := by
      rw [closure_gammaBox hβQ hR_gt] at hz; exact hz.1
    refine ⟨hzQ, ?_⟩
    have hrev := norm_sub_norm_le ξ (ξ - z)
    rw [sub_sub_cancel, norm_sub_rev] at hrev
    linarith [hbox_close z hz]
  obtain ⟨w, hw_box, hw_eq⟩ := exists_zero_Gamma_sub_in_gammaBox hβQ hAξ_ne hGβ_dir
    (hA_cont.mono hbox_sub) (fun z hz ↦ by
      have hzw : ξ + (z - ξ) = z := add_sub_cancel ξ z
      have h := hN ξ (z - ξ) hξQ (by rw [hzw]; exact (hbox_sub hz).1)
        (by linarith) (by linarith [hbox_close z hz])
      rw [hzw] at h; linarith)
  have hw_cl : w ∈ closure (gammaBox β (4 * ‖A ξ‖)) := subset_closure hw_box
  have hdist_w := hbox_close w hw_cl
  have hrev1 := norm_sub_norm_le ξ (ξ - w); rw [sub_sub_cancel, norm_sub_rev] at hrev1
  have hrev2 := norm_add_le (w - ξ) ξ; rw [sub_add_cancel] at hrev2
  exact ⟨w, (hbox_sub hw_cl).1, (hbox_sub hw_cl).2, by linarith, by linarith, hw_eq⟩

/-- **Explicit geometric zero-infinitude for $\Gamma - A$ on `Complex.gammaQuadrant`**: let
$A : \mathbb{C} \to \mathbb{C}$ be continuous on $\{z \in Q_{\alpha, 0} \mid R_0 < \|z\|\}$ with
two-sided power-law bounds $c_1 \|z\|^q \le \|A(z)\| \le c_2 \|z\|^q$ ($c_1 > 0$) and uniform
relative stability $\|A(z + w) - A(z)\| < \varepsilon \|A(z)\|$ for bounded $\|w\|$ as
$\|z\| \to \infty$ in $Q_{\alpha, 0}$. Then
$\{z \in Q_{\alpha, 0} \mid R_0 < \|z\| \land \Gamma(z) = A(z)\}$ is infinite. -/
theorem infinite_zeros_Gamma_sub_algBranch {A : ℂ → ℂ} {R₀ c₁ c₂ q : ℝ}
    (hR₀ : 0 < R₀) (hc₁ : 0 < c₁)
    (hA_cont : ContinuousOn A {z : ℂ | z ∈ Complex.gammaQuadrant ∧ R₀ < ‖z‖})
    (hA_bounds : ∀ z : ℂ, z ∈ Complex.gammaQuadrant → R₀ < ‖z‖ →
      c₁ * ‖z‖ ^ q ≤ ‖A z‖ ∧ ‖A z‖ ≤ c₂ * ‖z‖ ^ q)
    (hA_rel : ∀ (ε D : ℝ), 0 < ε → 0 < D → ∃ N ≥ R₀, ∀ z w : ℂ,
      z ∈ Complex.gammaQuadrant → z + w ∈ Complex.gammaQuadrant →
      N ≤ ‖z‖ → ‖w‖ ≤ D → ‖A (z + w) - A z‖ < ε * ‖A z‖) :
    {z ∈ Complex.gammaQuadrant | R₀ < ‖z‖ ∧ Complex.Gamma z = A z}.Infinite := by
  have hc₂ : 0 < c₂ := by
    set z₀ : ℂ := ((max R₀ 2 + 1 : ℝ) : ℂ) + I
    have hz₀Q : z₀ ∈ Complex.gammaQuadrant :=
      Complex.mem_gammaQuadrant_iff.mpr
        ⟨by simp only [z₀, add_re, ofReal_re, I_re, add_zero]; linarith [le_max_right R₀ 2,
          Real.gammaMinPos_lt_two], by simp [z₀]⟩
    have hz₀_norm : R₀ < ‖z₀‖ := by
      have hre : 0 < z₀.re := Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp hz₀Q).1
      have h1 := Complex.abs_re_le_norm z₀
      rw [abs_of_pos hre] at h1
      simp only [z₀, add_re, ofReal_re, I_re, add_zero] at h1
      linarith [le_max_left R₀ 2]
    have hbd := hA_bounds z₀ hz₀Q hz₀_norm
    have hrpow : 0 < ‖z₀‖ ^ q := Real.rpow_pos_of_pos (hR₀.trans hz₀_norm) q
    nlinarith
  obtain ⟨R_star, _, hann⟩ :=
    exists_zero_in_thin_annulus_upper hR₀ hc₁ hc₂ hA_cont hA_bounds hA_rel
  intro hfin
  let S : Finset ℂ := hfin.toFinset
  by_cases hSne : S.Nonempty
  · let M₀ : ℝ := (S.image norm).sup' (hSne.image norm) id
    obtain ⟨w, hwQ, hwR₀, hw_lo, _, hw_eq⟩ := hann (max R_star (M₀ + 1)) (le_max_left _ _)
    have hle : ‖w‖ ≤ M₀ :=
      Finset.le_sup' id (Finset.mem_image_of_mem norm (hfin.mem_toFinset.mpr ⟨hwQ, hwR₀, hw_eq⟩))
    linarith [le_max_right R_star (M₀ + 1)]
  · obtain ⟨w, hwQ, hwR₀, _, _, hw_eq⟩ := hann R_star le_rfl
    exact hSne ⟨w, hfin.mem_toFinset.mpr ⟨hwQ, hwR₀, hw_eq⟩⟩

/-- Any two points in `Complex.gammaQuadrant` have principal argument difference strictly less
than `π`. -/
lemma abs_arg_sub_lt_pi_of_mem_gammaQuadrant {z w : ℂ}
    (hz : z ∈ Complex.gammaQuadrant) (hw : w ∈ Complex.gammaQuadrant) :
    |z.arg - w.arg| < π := by
  have hzre : 0 < z.re := Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp hz).1
  have hwre : 0 < w.re := Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp hw).1
  have hzarg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzre)
  have hwarg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwre)
  rw [abs_lt] at hzarg hwarg ⊢
  constructor <;> linarith

/-- Extracts uniform two-sided power norm bounds from a Puiseux asymptotic limit. -/
lemma power_bounds_of_puiseux_asymptotic {A : ℂ → ℂ} {q : ℚ} {c z : ℂ}
    (hz_pos : 0 < ‖z‖)
    (hasym : ‖A z / Complex.exp ((q : ℂ) * Complex.log z) - c‖ < ‖c‖ / 2) :
    (‖c‖ / 2) * ‖z‖ ^ (q : ℝ) ≤ ‖A z‖ ∧ ‖A z‖ ≤ (3 * ‖c‖ / 2) * ‖z‖ ^ (q : ℝ) := by
  have hE_norm : ‖Complex.exp ((q : ℂ) * Complex.log z)‖ = ‖z‖ ^ (q : ℝ) := by
    rw [Complex.norm_exp, show ((q : ℂ) * Complex.log z).re = (q : ℝ) * Real.log ‖z‖ by
      simp [Complex.mul_re, Complex.log_re], Real.rpow_def_of_pos hz_pos, mul_comm]
  have hrev1 := norm_sub_norm_le c (c - A z / Complex.exp ((q : ℂ) * Complex.log z))
  rw [sub_sub_cancel, norm_sub_rev, norm_div, hE_norm] at hrev1
  have hrev2 := norm_add_le (A z / Complex.exp ((q : ℂ) * Complex.log z) - c) c
  rw [sub_add_cancel, norm_div, hE_norm] at hrev2
  have hrpow_pos : 0 < ‖z‖ ^ (q : ℝ) := Real.rpow_pos_of_pos hz_pos _
  exact ⟨(le_div_iff₀ hrpow_pos).mp (by linarith), (div_le_iff₀ hrpow_pos).mp (by linarith)⟩

/-- For every irreducible polynomial $p \in \mathbb{C}[X, Y]$ depending on $Y$ and not a scalar
multiple of $Y$, the set $\{z \in Q_{\alpha, 0} \mid p(z, \Gamma(z)) = 0\}$ is infinite. -/
theorem infinite_zeros_Gamma_secondProof {p : MvPolynomial (Fin 2) ℂ}
    (hp : Irreducible p) (hY : p.degreeOf 1 ≠ 0)
    (hnotY : ¬ ∃ c : ℂ, p = MvPolynomial.C c * MvPolynomial.X 1) :
    {z ∈ Complex.gammaQuadrant | MvPolynomial.eval ![z, Complex.Gamma z] p = 0}.Infinite := by
  obtain ⟨R₀, hR₀_pos, A, q, c, hc_ne, hA_an, hA_root, hA_asymp, hA_rel⟩ :=
    exists_algBranch_at_infinity hp hY hnotY
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  obtain ⟨R₁, hR₁_ge, hR₁⟩ := hA_asymp (‖c‖ / 2) (by positivity)
  have hR₁_pos : 0 < R₁ := hR₀_pos.trans_le hR₁_ge
  have hinf := infinite_zeros_Gamma_sub_algBranch (A := A) (R₀ := R₁)
    (c₁ := ‖c‖ / 2) (c₂ := 3 * ‖c‖ / 2) (q := (q : ℝ)) hR₁_pos (by positivity)
    (hA_an.continuousOn.mono fun z hz ↦
      ⟨Complex.gammaQuadrant_subset_slitPlane hz.1, hR₁_ge.trans_lt hz.2⟩)
    (fun z hzQ hznorm ↦ power_bounds_of_puiseux_asymptotic (hR₁_pos.trans hznorm)
      (hR₁ z (Complex.gammaQuadrant_subset_slitPlane hzQ) hznorm))
    (fun ε D hε hD ↦ by
      obtain ⟨N, _, hN⟩ := hA_rel ε D hε hD
      exact ⟨max N R₁, le_max_right _ _, fun z w hzQ hzwQ hzN hwD ↦
        hN z w (Complex.gammaQuadrant_subset_slitPlane hzQ)
          (Complex.gammaQuadrant_subset_slitPlane hzwQ)
          (abs_arg_sub_lt_pi_of_mem_gammaQuadrant hzwQ hzQ)
          ((le_max_left _ _).trans hzN) hwD⟩)
  refine hinf.mono ?_
  rintro z ⟨hzQ, hznorm, hzeq⟩
  refine ⟨hzQ, ?_⟩
  rw [hzeq]
  exact (hA_root z (Complex.gammaQuadrant_subset_slitPlane hzQ) (hR₁_ge.trans_lt hznorm)).1

/-- Pole-free global zero-infinitude for bivariate equations in $(z, \Gamma(z))$: for every
irreducible $p \in \mathbb{C}[X, Y]$ depending on $Y$ and not a scalar multiple of $Y$, the set
$\{z \in \mathbb{C} \mid (\forall m : \mathbb{N}, z \neq -m) \land p(z, \Gamma(z)) = 0\}$ is
infinite. -/
theorem infinite_poleFree_zeros_Gamma_secondProof {p : MvPolynomial (Fin 2) ℂ}
    (hp : Irreducible p) (hY : p.degreeOf 1 ≠ 0)
    (hnotY : ¬ ∃ c : ℂ, p = MvPolynomial.C c * MvPolynomial.X 1) :
    {z : ℂ | (∀ m : ℕ, z ≠ -(m : ℂ)) ∧ MvPolynomial.eval ![z, Complex.Gamma z] p = 0}.Infinite := by
  refine (infinite_zeros_Gamma_secondProof hp hY hnotY).mono ?_
  rintro z ⟨hzQ, hpz⟩
  exact ⟨Complex.nonpole_of_mem_gammaQuadrant hzQ, hpz⟩

/-- There are infinitely many pole-avoiding complex fixed points satisfying $\Gamma(z) = z$. -/
theorem infinite_fixedPoints_Gamma :
    {z : ℂ | (∀ m : ℕ, z ≠ -(m : ℂ)) ∧ Complex.Gamma z = z}.Infinite := by
  have hinf := infinite_zeros_Gamma_sub_algBranch (A := id) (R₀ := 1) (c₁ := 1) (c₂ := 1) (q := 1)
    one_pos one_pos continuousOn_id (fun z _ _ ↦ by simp)
    (fun ε D hε _ ↦ ⟨max 1 (D / ε + 1), le_max_left _ _, fun z w _ _ hzN hwD ↦ by
      have hgt : D / ε < ‖z‖ := by linarith [le_max_right (1 : ℝ) (D / ε + 1)]
      have hmul : D < ε * ‖z‖ := by linarith [(div_lt_iff₀ hε).mp hgt]
      simpa only [id_eq, add_sub_cancel_left] using hwD.trans_lt hmul⟩)
  refine hinf.mono ?_
  rintro z ⟨hzQ, _, hzeq⟩
  exact ⟨Complex.nonpole_of_mem_gammaQuadrant hzQ, hzeq⟩

/-- No nonzero univariate complex polynomial vanishes on all pole-avoiding fixed points
$\{z \in \mathbb{C} \setminus (-\mathbb{N}) \mid \Gamma(z) = z\}$. -/
theorem eq_zero_of_eval_fixedPoints_Gamma {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) → Complex.Gamma z = z → f.eval z = 0) :
    f = 0 := by
  by_contra hf0
  have hfin : {z : ℂ | f.IsRoot z}.Finite :=
    f.roots.toFinset.finite_toSet.subset fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf0]
      exact hz
  exact infinite_fixedPoints_Gamma (hfin.subset fun z ⟨hnp, hG⟩ ↦ hf z hnp hG)

/-- The set of pole-avoiding fixed points
$\{z \in \mathbb{C} \setminus (-\mathbb{N}) \mid \Gamma(z) = z\}$ is Zariski dense in
$\mathbb{C} \cong \mathbb{C}^{\mathrm{Fin}\,1}$. -/
theorem zariskiDense_fixedPoints_Gamma :
    MvPolynomial.zariskiClosure ℂ
      {v : Fin 1 → ℂ | (∀ m : ℕ, v 0 ≠ -(m : ℂ)) ∧ Complex.Gamma (v 0) = v 0} = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, MvPolynomial.mem_zariskiClosure_iff]
  intro P hP
  have heval : ∀ (Q : MvPolynomial (Fin 1) ℂ) (x : ℂ),
      MvPolynomial.aeval (fun _ : Fin 1 ↦ x) Q =
        (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) Q).eval x := fun Q x ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.uniqueAlgEquiv]
    | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      simp [MvPolynomial.uniqueAlgEquiv]
  let f : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P
  have hf0 : f = 0 := eq_zero_of_eval_fixedPoints_Gamma fun z hnp hG ↦ by
    rw [← heval P z]; exact hP (fun _ ↦ z) ⟨hnp, hG⟩
  have hv_eq : v = fun _ : Fin 1 ↦ v 0 := by ext i; fin_cases i; rfl
  rw [hv_eq, heval P (v 0), show MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P = f from rfl,
    hf0, Polynomial.eval_zero]

end ThinAnnulusAndSecondProof

end Papers.arxiv_2310_01658
