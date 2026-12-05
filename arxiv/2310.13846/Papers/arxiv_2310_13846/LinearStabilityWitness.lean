module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, "A stabilizing effect of
   advection on planar interfaces in singularly perturbed reaction-diffusion equations",
   arXiv:2310.13846, https://arxiv.org/abs/2310.13846v1, DOI: https://doi.org/10.1137/23m1610872.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import Papers.arxiv_2310_13846.LinearStability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Huxley Non-Vacuity Witnesses for 1D Spectral Stability and `λ_{c,2}` Solvability

Explicit, zero-`sorry` non-vacuity witnesses for `IsOneDimSpectrallyStableFront`,
`IsLambdaC2Solvability`, and `lambdaC2` on the decoupled bistable Huxley front
`F(u, v) = u (u - 1/2) (1 - u)`, `G(u, v) = -v`, `(u_h, v_h) = (ODE.huxleyWave, 0)` at
`(δ, ν, c) = (1, 0, 0)`, proved under standard Lean axioms via Darboux factorization of the
Pöschl–Teller linearized operator and compactly supported `C²` cutoff energy estimates.

## Main declarations

* `isOneDimSpectrallyStableFront_huxley_witness`: verifies `IsOneDimSpectrallyStableFront` on the
  Huxley front with explicit spectral gap `γ = 1 / 4`.
* `isLambdaC2Solvability_huxley_witness`: verifies the traveling-wave ODE, formal `L²` adjoint
  kernel, `IsLambdaC2Solvability` with `λ_{c,2} = -1`, strict positivity of the pairing
  denominator, and `lambdaC2 = -1` on the Huxley front.
-/

@[expose] public section

namespace Papers.arxiv_2310_13846

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Quartic cutoff function and integration-by-parts energy identities -/

private noncomputable def cutoffChi (R ξ : ℝ) : ℝ := (1 - (ξ / R) ^ 2) ^ 2

private noncomputable def cutoffChi1 (R ξ : ℝ) : ℝ := -4 * (ξ / R ^ 2) * (1 - (ξ / R) ^ 2)

private noncomputable def cutoffChi2 (R ξ : ℝ) : ℝ := -(4 / R ^ 2) * (1 - 3 * (ξ / R) ^ 2)

private lemma hasDerivAt_cutoffChi {R : ℝ} (hR : R ≠ 0) (ξ : ℝ) :
    HasDerivAt (cutoffChi R) (cutoffChi1 R ξ) ξ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - (x / R) ^ 2) (-(2 * (ξ / R) * R⁻¹)) ξ := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id' ξ).div_const R).pow 2).const_sub (1 : ℝ)
  refine (h1.pow 2).congr_deriv ?_
  dsimp [cutoffChi1]; field_simp [hR]; ring

private lemma hasDerivAt_cutoffChi1 {R : ℝ} (hR : R ≠ 0) (ξ : ℝ) :
    HasDerivAt (cutoffChi1 R) (cutoffChi2 R ξ) ξ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -4 * (x / R ^ 2)) (-4 * (1 / R ^ 2)) ξ :=
    ((hasDerivAt_id' ξ).div_const (R ^ 2)).const_mul (-4)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (x / R) ^ 2) (-(2 * (ξ / R) * R⁻¹)) ξ := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id' ξ).div_const R).pow 2).const_sub (1 : ℝ)
  refine (h1.fun_mul h2).congr_deriv ?_
  dsimp [cutoffChi2]; field_simp [hR]; ring

private lemma cutoffChi_nonneg (R ξ : ℝ) : 0 ≤ cutoffChi R ξ := sq_nonneg _

private lemma cutoffChi_endpoints {R : ℝ} (hR : R ≠ 0) :
    cutoffChi R (-R) = 0 ∧ cutoffChi R R = 0 ∧
      cutoffChi1 R (-R) = 0 ∧ cutoffChi1 R R = 0 := by
  simp [cutoffChi, cutoffChi1, neg_div, div_self hR]

private lemma cutoffChi_le_one {R ξ : ℝ} (hR : 0 < R) (hξ : ξ ∈ Icc (-R) R) :
    cutoffChi R ξ ≤ 1 := by
  have hsq : (ξ / R) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hR)]
    nlinarith [hξ.1, hξ.2]
  have hnn : 0 ≤ (ξ / R) ^ 2 := sq_nonneg _
  dsimp [cutoffChi]; nlinarith

private lemma cutoffChi_ge_half {R ξ : ℝ} (hR : 0 < R) (hξ : ξ ∈ Icc (-R / 2) (R / 2)) :
    (1 : ℝ) / 2 ≤ cutoffChi R ξ := by
  have hsq : (ξ / R) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hR) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [hξ.1, hξ.2]
  dsimp [cutoffChi]; nlinarith

private lemma abs_cutoffChi1_le {R ξ : ℝ} (hR : 0 < R) (hξ : ξ ∈ Icc (-R) R) :
    |cutoffChi1 R ξ| ≤ 4 / R := by
  have h1 : |ξ / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR, div_le_one hR, abs_le]; exact hξ
  have h2 : |1 - (ξ / R) ^ 2| ≤ 1 := by
    have hsq : (ξ / R) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (ξ / R)]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (ξ / R)]
  have hrew : cutoffChi1 R ξ = (-4 / R) * (ξ / R) * (1 - (ξ / R) ^ 2) := by
    dsimp [cutoffChi1]; field_simp [hR.ne']
  rw [hrew, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos hR]
  have hprod : |ξ / R| * |1 - (ξ / R) ^ 2| ≤ 1 := by
    nlinarith [abs_nonneg (ξ / R), abs_nonneg (1 - (ξ / R) ^ 2)]
  calc 4 / R * |ξ / R| * |1 - (ξ / R) ^ 2|
      = 4 / R * (|ξ / R| * |1 - (ξ / R) ^ 2|) := by ring
    _ ≤ 4 / R * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 4 / R := mul_one _

private lemma abs_cutoffChi2_le {R ξ : ℝ} (hR : 0 < R) (hξ : ξ ∈ Icc (-R) R) :
    |cutoffChi2 R ξ| ≤ 8 / R ^ 2 := by
  have hsq : (ξ / R) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hR)]
    nlinarith [hξ.1, hξ.2]
  have hmid : |1 - 3 * (ξ / R) ^ 2| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (ξ / R)]⟩
  rw [cutoffChi2, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (sq_pos_of_pos hR)]
  calc 4 / R ^ 2 * |1 - 3 * (ξ / R) ^ 2|
      ≤ 4 / R ^ 2 * 2 := mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = 8 / R ^ 2 := by ring

private lemma cutoff_ibp_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {R : ℝ} (hR : 0 < R) :
    (∫ ξ in (-R)..R, cutoffChi R ξ * (deriv f ξ) ^ 2) +
      (∫ ξ in (-R)..R, cutoffChi R ξ * (f ξ * iteratedDeriv 2 f ξ)) =
      (1 / 2 : ℝ) * ∫ ξ in (-R)..R, cutoffChi2 R ξ * (f ξ) ^ 2 := by
  let P : ℝ → ℝ := fun ξ ↦
    cutoffChi R ξ * f ξ * deriv f ξ - (1 / 2) * cutoffChi1 R ξ * (f ξ) ^ 2
  have hR0 : R ≠ 0 := hR.ne'
  have hf0 : Continuous f := hf.continuous
  have hf1 : Continuous (deriv f) := (hf.of_le one_le_two).continuous_deriv_one
  have hf2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  have hchi0 : Continuous (cutoffChi R) := by unfold cutoffChi; fun_prop
  have hchi2 : Continuous (cutoffChi2 R) := by unfold cutoffChi2; fun_prop
  have hP_d : ∀ ξ ∈ uIcc (-R) R, HasDerivAt P
      (cutoffChi R ξ * (deriv f ξ) ^ 2 + cutoffChi R ξ * (f ξ * iteratedDeriv 2 f ξ) -
        (1 / 2) * (cutoffChi2 R ξ * (f ξ) ^ 2)) ξ := fun ξ _ ↦ by
    have hd1 : HasDerivAt f (deriv f ξ) ξ :=
      ((hf.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt
    have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f ξ) ξ := by
      have h := (hf.differentiable_deriv_two ξ).hasDerivAt
      rwa [show deriv (deriv f) ξ = iteratedDeriv 2 f ξ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
    have hA := ((hasDerivAt_cutoffChi hR0 ξ).fun_mul hd1).fun_mul hd2
    have hB := ((hasDerivAt_cutoffChi1 hR0 ξ).const_mul (1 / 2 : ℝ)).fun_mul (hd1.fun_pow 2)
    refine (hA.fun_sub hB).congr_deriv ?_
    ring
  have hint1 : IntervalIntegrable (fun ξ ↦ cutoffChi R ξ * (deriv f ξ) ^ 2) volume (-R) R :=
    (hchi0.mul (hf1.pow 2)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun ξ ↦ cutoffChi R ξ * (f ξ * iteratedDeriv 2 f ξ)) volume (-R) R :=
    (hchi0.mul (hf0.mul hf2)).intervalIntegrable _ _
  have hint3 : IntervalIntegrable
      (fun ξ ↦ (1 / 2 : ℝ) * (cutoffChi2 R ξ * (f ξ) ^ 2)) volume (-R) R :=
    (continuous_const.mul (hchi2.mul (hf0.pow 2))).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_d ((hint1.add hint2).sub hint3)
  have hend := cutoffChi_endpoints hR0
  have hP0 : P R - P (-R) = 0 := by
    simp [P, hend.1, hend.2.1, hend.2.2.1, hend.2.2.2]
  rw [hP0, intervalIntegral.integral_sub (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hFTC
  linarith

/-! ### 2. Complex Schrödinger eigenvalue bound and `H¹` derivative bound -/

private lemma complex_re_im_iteratedDeriv_two {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) (ξ : ℝ) :
    (deriv w ξ).re = deriv (fun s ↦ (w s).re) ξ ∧
      (deriv w ξ).im = deriv (fun s ↦ (w s).im) ξ ∧
      (iteratedDeriv 2 w ξ).re = iteratedDeriv 2 (fun s ↦ (w s).re) ξ ∧
      (iteratedDeriv 2 w ξ).im = iteratedDeriv 2 (fun s ↦ (w s).im) ξ := by
  have hd1r : deriv (fun s ↦ (w s).re) ξ = (deriv w ξ).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ
      ((hw.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt).deriv
  have hd1i : deriv (fun s ↦ (w s).im) ξ = (deriv w ξ).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ
      ((hw.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt).deriv
  have hdw : ContDiff ℝ 1 (deriv w) := hw.deriv' (n := 1)
  have hd2r : iteratedDeriv 2 (fun s ↦ (w s).re) ξ = (iteratedDeriv 2 w ξ).re := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s ↦ (w s).re) = fun s ↦ Complex.reCLM (deriv w s) from
        funext fun s ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
          ((hw.of_le one_le_two).differentiable one_ne_zero s).hasDerivAt).deriv]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ
      (hdw.differentiable one_ne_zero ξ).hasDerivAt).deriv
  have hd2i : iteratedDeriv 2 (fun s ↦ (w s).im) ξ = (iteratedDeriv 2 w ξ).im := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s ↦ (w s).im) = fun s ↦ Complex.imCLM (deriv w s) from
        funext fun s ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
          ((hw.of_le one_le_two).differentiable one_ne_zero s).hasDerivAt).deriv]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ
      (hdw.differentiable one_ne_zero ξ).hasDerivAt).deriv
  exact ⟨hd1r.symm, hd1i.symm, hd2r.symm, hd2i.symm⟩

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma schrodinger_cutoff_identity {w : ℝ → ℂ} {q : ℝ → ℝ} {lam : ℂ}
    (hw : ContDiff ℝ 2 w) (hode : ∀ ξ, iteratedDeriv 2 w ξ - (q ξ : ℂ) * w ξ = lam * w ξ)
    {R : ℝ} (hR : 0 < R) :
    (∫ ξ in (-R)..R, cutoffChi R ξ * ‖deriv w ξ‖ ^ 2) +
      (∫ ξ in (-R)..R, cutoffChi R ξ * ((q ξ + lam.re) * ‖w ξ‖ ^ 2)) =
      (1 / 2 : ℝ) * ∫ ξ in (-R)..R, cutoffChi2 R ξ * ‖w ξ‖ ^ 2 := by
  let wr : ℝ → ℝ := fun s ↦ (w s).re
  let wi : ℝ → ℝ := fun s ↦ (w s).im
  have hwr : ContDiff ℝ 2 wr := Complex.reCLM.contDiff.comp hw
  have hwi : ContDiff ℝ 2 wi := Complex.imCLM.contDiff.comp hw
  have h1 := cutoff_ibp_sq hwr hR
  have h2 := cutoff_ibp_sq hwi hR
  have hsum : ∀ ξ, wr ξ * iteratedDeriv 2 wr ξ + wi ξ * iteratedDeriv 2 wi ξ =
      (q ξ + lam.re) * ‖w ξ‖ ^ 2 := fun ξ ↦ by
    have hre := congrArg Complex.re (hode ξ)
    have him := congrArg Complex.im (hode ξ)
    have hcd := complex_re_im_iteratedDeriv_two hw ξ
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    rw [hcd.2.2.1] at hre; rw [hcd.2.2.2] at him
    have hns := complex_norm_sq_eq (w ξ)
    dsimp only [wr, wi] at hre him ⊢
    linear_combination (w ξ).re * hre + (w ξ).im * him - (q ξ + lam.re) * hns
  have hdsum : ∀ ξ, (deriv wr ξ) ^ 2 + (deriv wi ξ) ^ 2 = ‖deriv w ξ‖ ^ 2 := fun ξ ↦ by
    have hcd := complex_re_im_iteratedDeriv_two hw ξ
    rw [complex_norm_sq_eq, hcd.1, hcd.2.1]
  have hwsum : ∀ ξ, (wr ξ) ^ 2 + (wi ξ) ^ 2 = ‖w ξ‖ ^ 2 := fun ξ ↦ (complex_norm_sq_eq (w ξ)).symm
  have hchi0 : Continuous (cutoffChi R) := by unfold cutoffChi; fun_prop
  have hchi2 : Continuous (cutoffChi2 R) := by unfold cutoffChi2; fun_prop
  have hA : (∫ ξ in (-R)..R, cutoffChi R ξ * (deriv wr ξ) ^ 2) +
      (∫ ξ in (-R)..R, cutoffChi R ξ * (deriv wi ξ) ^ 2) =
      ∫ ξ in (-R)..R, cutoffChi R ξ * ‖deriv w ξ‖ ^ 2 := by
    have hA1 : IntervalIntegrable (fun ξ ↦ cutoffChi R ξ * (deriv wr ξ) ^ 2) volume (-R) R :=
      (hchi0.mul ((hwr.of_le one_le_two).continuous_deriv_one.pow 2)).intervalIntegrable _ _
    have hA2 : IntervalIntegrable (fun ξ ↦ cutoffChi R ξ * (deriv wi ξ) ^ 2) volume (-R) R :=
      (hchi0.mul ((hwi.of_le one_le_two).continuous_deriv_one.pow 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hA1 hA2]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [← mul_add, hdsum ξ]
  have hB : (∫ ξ in (-R)..R, cutoffChi R ξ * (wr ξ * iteratedDeriv 2 wr ξ)) +
      (∫ ξ in (-R)..R, cutoffChi R ξ * (wi ξ * iteratedDeriv 2 wi ξ)) =
      ∫ ξ in (-R)..R, cutoffChi R ξ * ((q ξ + lam.re) * ‖w ξ‖ ^ 2) := by
    have hB1 : IntervalIntegrable (fun ξ ↦ cutoffChi R ξ * (wr ξ * iteratedDeriv 2 wr ξ))
        volume (-R) R :=
      (hchi0.mul (hwr.continuous.mul (hwr.continuous_iteratedDeriv 2 le_rfl))).intervalIntegrable
        _ _
    have hB2 : IntervalIntegrable (fun ξ ↦ cutoffChi R ξ * (wi ξ * iteratedDeriv 2 wi ξ))
        volume (-R) R :=
      (hchi0.mul (hwi.continuous.mul (hwi.continuous_iteratedDeriv 2 le_rfl))).intervalIntegrable
        _ _
    rw [← intervalIntegral.integral_add hB1 hB2]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [← mul_add, hsum ξ]
  have hC : (∫ ξ in (-R)..R, cutoffChi2 R ξ * (wr ξ) ^ 2) +
      (∫ ξ in (-R)..R, cutoffChi2 R ξ * (wi ξ) ^ 2) =
      ∫ ξ in (-R)..R, cutoffChi2 R ξ * ‖w ξ‖ ^ 2 := by
    have hC1 : IntervalIntegrable (fun ξ ↦ cutoffChi2 R ξ * (wr ξ) ^ 2) volume (-R) R :=
      (hchi2.mul (hwr.continuous.pow 2)).intervalIntegrable _ _
    have hC2 : IntervalIntegrable (fun ξ ↦ cutoffChi2 R ξ * (wi ξ) ^ 2) volume (-R) R :=
      (hchi2.mul (hwi.continuous.pow 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hC1 hC2]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [← mul_add, hwsum ξ]
  linarith

private lemma intervalIntegral_le_integral_of_nonneg {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_nn : ∀ ξ, 0 ≤ f ξ) {a b : ℝ} (hab : a ≤ b) :
    ∫ ξ in a..b, f ξ ≤ ∫ ξ, f ξ := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)

private lemma schrodinger_eigenvalue_re_le {w : ℝ → ℂ} {q : ℝ → ℝ} {c₀ : ℝ} {lam : ℂ}
    (hw : ContDiff ℝ 2 w) (hw_int : Integrable (fun ξ ↦ ‖w ξ‖ ^ 2))
    (hq : Continuous q) (hq_ge : ∀ ξ, c₀ ≤ q ξ)
    (hode : ∀ ξ, iteratedDeriv 2 w ξ - (q ξ : ℂ) * w ξ = lam * w ξ)
    (hne : ∃ ξ₀, w ξ₀ ≠ 0) :
    lam.re ≤ -c₀ := by
  by_contra hlt
  push Not at hlt
  set δ₀ : ℝ := c₀ + lam.re
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hnorm_pos : 0 < ‖w ξ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ₀)
  have hcont_norm : Continuous (fun ξ ↦ ‖w ξ‖ ^ 2) := (hw.continuous.norm).pow 2
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp (hcont_norm.continuousAt (x := ξ₀))
    (‖w ξ₀‖ ^ 2 / 2) (half_pos hnorm_pos)
  set I : ℝ := ∫ ξ, ‖w ξ‖ ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  set L : ℝ := δ₀ * (r / 2 * ‖w ξ₀‖ ^ 2)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  set R : ℝ := max (2 * (|ξ₀| + r) + 1) (Real.sqrt (8 * (I + 1) / L) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hR_sub : 2 * (|ξ₀| + r) < R := by
    have := le_max_left (2 * (|ξ₀| + r) + 1) (Real.sqrt (8 * (I + 1) / L) + 1); linarith
  have hR_sq : 8 * (I + 1) / L < R ^ 2 := by
    have h1 : Real.sqrt (8 * (I + 1) / L) < R := by
      have := le_max_right (2 * (|ξ₀| + r) + 1) (Real.sqrt (8 * (I + 1) / L) + 1); linarith
    calc 8 * (I + 1) / L = (Real.sqrt (8 * (I + 1) / L)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (8 * (I + 1) / L)]) h1
  have hid := schrodinger_cutoff_identity hw hode hR_pos
  have hchi0 : Continuous (cutoffChi R) := by unfold cutoffChi; fun_prop
  have hchi2 : Continuous (cutoffChi2 R) := by unfold cutoffChi2; fun_prop
  have hd_nn : 0 ≤ ∫ ξ in (-R)..R, cutoffChi R ξ * ‖deriv w ξ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun ξ _ ↦
      mul_nonneg (cutoffChi_nonneg R ξ) (sq_nonneg _)
  have hq_lb : δ₀ * ∫ ξ in (-R)..R, cutoffChi R ξ * ‖w ξ‖ ^ 2 ≤
      ∫ ξ in (-R)..R, cutoffChi R ξ * ((q ξ + lam.re) * ‖w ξ‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul (hchi0.mul hcont_norm)).intervalIntegrable _ _)
      ((hchi0.mul ((hq.add continuous_const).mul hcont_norm)).intervalIntegrable _ _)
      fun ξ _ ↦ ?_
    have h1 : δ₀ ≤ q ξ + lam.re := by dsimp [δ₀]; linarith [hq_ge ξ]
    have h2 : 0 ≤ cutoffChi R ξ * ‖w ξ‖ ^ 2 := mul_nonneg (cutoffChi_nonneg R ξ) (sq_nonneg _)
    nlinarith
  have hrhs_ub : (1 / 2 : ℝ) * ∫ ξ in (-R)..R, cutoffChi2 R ξ * ‖w ξ‖ ^ 2 ≤ 4 / R ^ 2 * I := by
    have hstep : ∫ ξ in (-R)..R, cutoffChi2 R ξ * ‖w ξ‖ ^ 2 ≤
        ∫ ξ in (-R)..R, (8 / R ^ 2) * ‖w ξ‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith)
        ((hchi2.mul hcont_norm).intervalIntegrable _ _)
        ((continuous_const.mul hcont_norm).intervalIntegrable _ _) fun ξ hξ ↦
          mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (abs_cutoffChi2_le hR_pos hξ)) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hstep
    have hI_le := intervalIntegral_le_integral_of_nonneg hw_int (fun _ ↦ sq_nonneg _)
      (by linarith : -R ≤ R)
    have hmul : (8 / R ^ 2) * ∫ ξ in (-R)..R, ‖w ξ‖ ^ 2 ≤ (8 / R ^ 2) * I :=
      mul_le_mul_of_nonneg_left hI_le (by positivity)
    calc (1 / 2 : ℝ) * ∫ ξ in (-R)..R, cutoffChi2 R ξ * ‖w ξ‖ ^ 2
        ≤ (1 / 2 : ℝ) * ((8 / R ^ 2) * I) := by linarith
      _ = 4 / R ^ 2 * I := by ring
  have hsub_le1 : -R ≤ ξ₀ - r / 2 := by
    have h1 : -|ξ₀| ≤ ξ₀ := neg_abs_le ξ₀; linarith
  have hsub_le2 : ξ₀ - r / 2 ≤ ξ₀ + r / 2 := by linarith
  have hsub_le3 : ξ₀ + r / 2 ≤ R := by
    have h1 : ξ₀ ≤ |ξ₀| := le_abs_self ξ₀; linarith
  have hchi_int_lb : r / 2 * (‖w ξ₀‖ ^ 2 / 2) ≤
      ∫ ξ in (-R)..R, cutoffChi R ξ * ‖w ξ‖ ^ 2 := by
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hchi0.mul hcont_norm).intervalIntegrable (-R) (ξ₀ - r / 2))
      ((hchi0.mul hcont_norm).intervalIntegrable (ξ₀ - r / 2) R)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hchi0.mul hcont_norm).intervalIntegrable (ξ₀ - r / 2) (ξ₀ + r / 2))
      ((hchi0.mul hcont_norm).intervalIntegrable (ξ₀ + r / 2) R)).symm
    dsimp only [Pi.mul_apply] at hsplit1 hsplit2
    have hnn1 : 0 ≤ ∫ ξ in (-R)..(ξ₀ - r / 2), cutoffChi R ξ * ‖w ξ‖ ^ 2 :=
      intervalIntegral.integral_nonneg hsub_le1 fun ξ _ ↦
        mul_nonneg (cutoffChi_nonneg R ξ) (sq_nonneg _)
    have hnn2 : 0 ≤ ∫ ξ in (ξ₀ + r / 2)..R, cutoffChi R ξ * ‖w ξ‖ ^ 2 :=
      intervalIntegral.integral_nonneg hsub_le3 fun ξ _ ↦
        mul_nonneg (cutoffChi_nonneg R ξ) (sq_nonneg _)
    have hmid : r / 2 * (‖w ξ₀‖ ^ 2 / 2) ≤
        ∫ ξ in (ξ₀ - r / 2)..(ξ₀ + r / 2), cutoffChi R ξ * ‖w ξ‖ ^ 2 := by
      have hconst : ∫ _ in (ξ₀ - r / 2)..(ξ₀ + r / 2), ((1 / 2 : ℝ) * (‖w ξ₀‖ ^ 2 / 2)) =
          r / 2 * (‖w ξ₀‖ ^ 2 / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hsub_le2
        (intervalIntegrable_const) ((hchi0.mul hcont_norm).intervalIntegrable _ _) fun ξ hξ ↦ ?_
      have hdist : dist ξ ξ₀ < r := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ.1, hξ.2]
      have hw_lb : ‖w ξ₀‖ ^ 2 / 2 ≤ ‖w ξ‖ ^ 2 := by
        have hball := hr_ball hdist
        rw [Real.dist_eq] at hball
        linarith [(abs_lt.mp hball).1]
      have hchi_lb : (1 : ℝ) / 2 ≤ cutoffChi R ξ := cutoffChi_ge_half hR_pos ⟨by
        have h1 : -|ξ₀| ≤ ξ₀ := neg_abs_le ξ₀; linarith [hξ.1], by
        have h1 : ξ₀ ≤ |ξ₀| := le_abs_self ξ₀; linarith [hξ.2]⟩
      exact mul_le_mul hchi_lb hw_lb (by positivity) (by linarith)
    linarith
  have hL_le : L / 2 ≤ 4 / R ^ 2 * I := by
    have h1 : δ₀ * (r / 2 * (‖w ξ₀‖ ^ 2 / 2)) = L / 2 := by dsimp [L]; ring
    nlinarith
  have hcontra : 4 / R ^ 2 * (I + 1) < L / 2 := by
    rw [div_lt_iff₀ hL_pos] at hR_sq
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hR_pos)]
    linarith
  have hpos_term : 0 < 4 / R ^ 2 := by positivity
  nlinarith

private lemma schrodinger_deriv_integrable_sq {w : ℝ → ℂ} {q : ℝ → ℝ} {M : ℝ} {lam : ℂ}
    (hw : ContDiff ℝ 2 w) (hw_int : Integrable (fun ξ ↦ ‖w ξ‖ ^ 2))
    (hq : Continuous q) (hq_bd : ∀ ξ, |q ξ| ≤ M)
    (hode : ∀ ξ, iteratedDeriv 2 w ξ - (q ξ : ℂ) * w ξ = lam * w ξ) :
    Integrable (fun ξ ↦ ‖deriv w ξ‖ ^ 2) := by
  have hcont : Continuous (fun ξ ↦ ‖deriv w ξ‖ ^ 2) :=
    ((hw.of_le one_le_two).continuous_deriv_one.norm).pow 2
  set I : ℝ := ∫ ξ, ‖w ξ‖ ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (q 0)) (hq_bd 0)
  refine integrable_of_intervalIntegral_norm_bounded (2 * (M + |lam.re| + 4) * I)
    (fun _ ↦ hcont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with T hT
  have hT1 : (1 : ℝ) ≤ T := hT
  have hT_pos : 0 < T := by linarith
  set R : ℝ := 2 * T
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith
  have hid := schrodinger_cutoff_identity hw hode hR_pos
  have hchi0 : Continuous (cutoffChi R) := by unfold cutoffChi; fun_prop
  have hchi2 : Continuous (cutoffChi2 R) := by unfold cutoffChi2; fun_prop
  have hcont_w : Continuous (fun ξ ↦ ‖w ξ‖ ^ 2) := (hw.continuous.norm).pow 2
  have hnorm_eq : ∫ ξ in (-T)..T, ‖‖deriv w ξ‖ ^ 2‖ = ∫ ξ in (-T)..T, ‖deriv w ξ‖ ^ 2 :=
    intervalIntegral.integral_congr fun ξ _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [id_eq, hnorm_eq]
  have hhalf : (1 / 2 : ℝ) * ∫ ξ in (-T)..T, ‖deriv w ξ‖ ^ 2 ≤
      ∫ ξ in (-R)..R, cutoffChi R ξ * ‖deriv w ξ‖ ^ 2 := by
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hchi0.mul hcont).intervalIntegrable (-R) (-T))
      ((hchi0.mul hcont).intervalIntegrable (-T) R)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hchi0.mul hcont).intervalIntegrable (-T) T)
      ((hchi0.mul hcont).intervalIntegrable T R)).symm
    dsimp only [Pi.mul_apply] at hsplit1 hsplit2
    have hnn1 : 0 ≤ ∫ ξ in (-R)..(-T), cutoffChi R ξ * ‖deriv w ξ‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by dsimp [R]; linarith) fun ξ _ ↦
        mul_nonneg (cutoffChi_nonneg R ξ) (sq_nonneg _)
    have hnn2 : 0 ≤ ∫ ξ in T..R, cutoffChi R ξ * ‖deriv w ξ‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by dsimp [R]; linarith) fun ξ _ ↦
        mul_nonneg (cutoffChi_nonneg R ξ) (sq_nonneg _)
    have hmid : (1 / 2 : ℝ) * ∫ ξ in (-T)..T, ‖deriv w ξ‖ ^ 2 ≤
        ∫ ξ in (-T)..T, cutoffChi R ξ * ‖deriv w ξ‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul hcont).intervalIntegrable _ _)
        ((hchi0.mul hcont).intervalIntegrable _ _) fun ξ hξ ↦
          mul_le_mul_of_nonneg_right
            (cutoffChi_ge_half hR_pos ⟨by dsimp [R]; linarith [hξ.1],
              by dsimp [R]; linarith [hξ.2]⟩) (sq_nonneg _)
    linarith
  have hq_ub : -(∫ ξ in (-R)..R, cutoffChi R ξ * ((q ξ + lam.re) * ‖w ξ‖ ^ 2)) ≤
      (M + |lam.re|) * I := by
    have h1 : ∫ ξ in (-R)..R, (-(M + |lam.re|)) * ‖w ξ‖ ^ 2 ≤
        ∫ ξ in (-R)..R, cutoffChi R ξ * ((q ξ + lam.re) * ‖w ξ‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul hcont_w).intervalIntegrable _ _)
        ((hchi0.mul ((hq.add continuous_const).mul hcont_w)).intervalIntegrable _ _) fun ξ hξ ↦ by
          have hq1 : -(M + |lam.re|) ≤ q ξ + lam.re := by
            linarith [(abs_le.mp (hq_bd ξ)).1, neg_abs_le lam.re]
          have hchi_le : cutoffChi R ξ ≤ 1 := cutoffChi_le_one hR_pos hξ
          have hchi_nn : 0 ≤ cutoffChi R ξ := cutoffChi_nonneg R ξ
          have hw_nn : 0 ≤ ‖w ξ‖ ^ 2 := sq_nonneg _
          have hM_abs : 0 ≤ M + |lam.re| := by positivity
          have hprod : -(M + |lam.re|) ≤ cutoffChi R ξ * (q ξ + lam.re) := by
            nlinarith
          nlinarith
    rw [intervalIntegral.integral_const_mul] at h1
    have hI_le := intervalIntegral_le_integral_of_nonneg hw_int (fun _ ↦ sq_nonneg _)
      (by linarith : -R ≤ R)
    nlinarith [show 0 ≤ M + |lam.re| by positivity]
  have hchi2_ub : (1 / 2 : ℝ) * ∫ ξ in (-R)..R, cutoffChi2 R ξ * ‖w ξ‖ ^ 2 ≤ 4 * I := by
    have hstep : ∫ ξ in (-R)..R, cutoffChi2 R ξ * ‖w ξ‖ ^ 2 ≤
        ∫ ξ in (-R)..R, (8 / R ^ 2) * ‖w ξ‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith)
        ((hchi2.mul hcont_w).intervalIntegrable _ _)
        ((continuous_const.mul hcont_w).intervalIntegrable _ _) fun ξ hξ ↦
          mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (abs_cutoffChi2_le hR_pos hξ)) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hstep
    have hI_le := intervalIntegral_le_integral_of_nonneg hw_int (fun _ ↦ sq_nonneg _)
      (by linarith : -R ≤ R)
    have hdiv : 8 / R ^ 2 ≤ 8 := by
      rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]; nlinarith
    have hmul : (8 / R ^ 2) * ∫ ξ in (-R)..R, ‖w ξ‖ ^ 2 ≤ 8 * I :=
      calc (8 / R ^ 2) * ∫ ξ in (-R)..R, ‖w ξ‖ ^ 2
          ≤ (8 / R ^ 2) * I := mul_le_mul_of_nonneg_left hI_le (by positivity)
        _ ≤ 8 * I := mul_le_mul_of_nonneg_right hdiv hI_nn
    linarith
  linarith

/-! ### 3. Huxley front properties and Darboux factorization -/

private lemma huxley_contDiff_top : ContDiff ℝ ∞ ODE.huxleyWave := by
  rw [ODE.huxleyWave_def]
  exact (contDiff_const.add (Real.contDiff_exp.comp (contDiff_id.neg.div_const _))).inv
    fun _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne'

private lemma huxley_deriv_integrable_sq :
    Integrable (fun ξ ↦ (deriv ODE.huxleyWave ξ) ^ 2) := by
  have hu2 : ContDiff ℝ 2 ODE.huxleyWave := huxley_contDiff_top.of_le (by norm_num)
  have hcont : Continuous (fun ξ ↦ (deriv ODE.huxleyWave ξ) ^ 2) :=
    (hu2.of_le one_le_two).continuous_deriv_one.pow 2
  let H : ℝ → ℝ := fun ξ ↦
    ((ODE.huxleyWave ξ) ^ 2 / 2 - (ODE.huxleyWave ξ) ^ 3 / 3) / Real.sqrt 2
  have hHd : ∀ ξ, HasDerivAt H ((deriv ODE.huxleyWave ξ) ^ 2) ξ := fun ξ ↦ by
    have ha := ODE.hasDerivAt_huxleyWave ξ
    have h1 := (((ha.pow 2).div_const 2).fun_sub ((ha.pow 3).div_const 3)).div_const (Real.sqrt 2)
    refine h1.congr_deriv ?_
    rw [ODE.deriv_huxleyWave ξ]
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hsq]; ring
  refine integrable_of_intervalIntegral_norm_bounded (1 : ℝ)
    (fun _ ↦ hcont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with x _
  rw [id_eq, intervalIntegral.integral_congr fun y _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hHd y) (hcont.intervalIntegrable _ _)]
  obtain ⟨h0a, h1a⟩ := ODE.huxleyWave_mem_Ioo x
  obtain ⟨h0b, h1b⟩ := ODE.huxleyWave_mem_Ioo (-x)
  have hsq_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hnum : ((ODE.huxleyWave x) ^ 2 / 2 - (ODE.huxleyWave x) ^ 3 / 3) -
      ((ODE.huxleyWave (-x)) ^ 2 / 2 - (ODE.huxleyWave (-x)) ^ 3 / 3) ≤ 1 := by
    set ua := ODE.huxleyWave x; set ub := ODE.huxleyWave (-x)
    nlinarith [pow_pos h0a 3, sq_nonneg (ua - 1),
      mul_nonneg (sq_nonneg ub) (show 0 ≤ 3 - 2 * ub by linarith)]
  dsimp only [H]
  rw [← sub_div, div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
  linarith

private lemma huxley_iteratedDeriv_two_integrable_sq :
    Integrable (fun ξ ↦ (iteratedDeriv 2 ODE.huxleyWave ξ) ^ 2) := by
  have hu3 : ContDiff ℝ 3 ODE.huxleyWave := huxley_contDiff_top.of_le (by norm_num)
  refine huxley_deriv_integrable_sq.mono'
    ((hu3.continuous_iteratedDeriv 2 (by norm_num)).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), iteratedDeriv_succ, iteratedDeriv_one,
    (ODE.hasDerivAt_deriv_huxleyWave ξ).deriv, ODE.deriv_huxleyWave ξ]
  obtain ⟨h0, h1⟩ := ODE.huxleyWave_mem_Ioo ξ
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hprod_sq : 0 ≤ (ODE.huxleyWave ξ * (1 - ODE.huxleyWave ξ)) ^ 2 := sq_nonneg _
  have hmid : (1 - 2 * ODE.huxleyWave ξ) ^ 2 ≤ 1 := by nlinarith
  rw [div_pow, div_pow, hsq, mul_pow]
  nlinarith

private lemma huxley_partials (u v : ℝ) :
    partialU (fun p : ℝ × ℝ ↦ ODE.alleeCubic (1 / 2) p.1) u v =
        1 / 4 - (3 / 4) * (2 * u - 1) ^ 2 ∧
      partialV (fun p : ℝ × ℝ ↦ ODE.alleeCubic (1 / 2) p.1) u v = 0 ∧
      partialU (fun p : ℝ × ℝ ↦ -p.2) u v = 0 ∧
      partialV (fun p : ℝ × ℝ ↦ -p.2) u v = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialU_def, ODE.deriv_alleeCubic]; ring
  · rw [partialV_def]; exact (hasDerivAt_const v (ODE.alleeCubic (1 / 2) u)).deriv
  · rw [partialU_def]; exact (hasDerivAt_const u (-v)).deriv
  · rw [partialV_def]; exact (hasDerivAt_id' v).neg.deriv

private lemma huxley_real_jordan_alpha_eq_zero {u : ℝ → ℝ} {α : ℝ}
    (hu : ContDiff ℝ 2 u) (hu_int : Integrable (fun ξ ↦ (u ξ) ^ 2))
    (hode : ∀ ξ, iteratedDeriv 2 u ξ +
        (1 / 4 - (3 / 4) * (2 * ODE.huxleyWave ξ - 1) ^ 2) * u ξ =
      α * deriv ODE.huxleyWave ξ) :
    α = 0 := by
  let v : ℝ → ℝ := deriv ODE.huxleyWave
  have hv_cd : ContDiff ℝ 2 v := (huxley_contDiff_top.of_le (by norm_num)).deriv' (n := 2)
  have hv_ode : ∀ ξ, iteratedDeriv 2 v ξ +
      (1 / 4 - (3 / 4) * (2 * ODE.huxleyWave ξ - 1) ^ 2) * v ξ = 0 := fun ξ ↦ by
    have h1 : ∀ x, deriv v x = ODE.huxleyWave x * (1 - ODE.huxleyWave x) *
        (1 - 2 * ODE.huxleyWave x) / 2 := fun x ↦ (ODE.hasDerivAt_deriv_huxleyWave x).deriv
    have h2 : HasDerivAt (deriv v)
        (-(1 / 4 - (3 / 4) * (2 * ODE.huxleyWave ξ - 1) ^ 2) * v ξ) ξ := by
      have ha := ODE.hasDerivAt_huxleyWave ξ
      have hf : deriv v = fun x ↦
          ODE.huxleyWave x * (1 - ODE.huxleyWave x) * (1 - 2 * ODE.huxleyWave x) / 2 :=
        funext h1
      rw [hf]
      have hd := (((ha.fun_mul (ha.const_sub 1)).fun_mul
        ((ha.const_mul 2).const_sub 1)).div_const 2)
      refine hd.congr_deriv ?_
      dsimp only [v]; rw [ODE.deriv_huxleyWave ξ]; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, h2.deriv]; ring
  have hv_sq_int : Integrable (fun ξ ↦ (v ξ) ^ 2) := huxley_deriv_integrable_sq
  have hdv_sq_int : Integrable (fun ξ ↦ (deriv v ξ) ^ 2) := by
    convert huxley_iteratedDeriv_two_integrable_sq using 1
    ext ξ; dsimp only [v]; rw [iteratedDeriv_succ, iteratedDeriv_one]
  set B : ℝ := ∫ ξ, (2 * (u ξ) ^ 2 + (v ξ) ^ 2 + (deriv v ξ) ^ 2)
  have hB_int : Integrable (fun ξ ↦ 2 * (u ξ) ^ 2 + (v ξ) ^ 2 + (deriv v ξ) ^ 2) :=
    ((hu_int.const_mul 2).add hv_sq_int).add hdv_sq_int
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hJ_pos : 0 < ∫ ξ in (-1 : ℝ)..1, (v ξ) ^ 2 := by
    have hcont_v2 : Continuous (fun ξ ↦ (v ξ) ^ 2) := hv_cd.continuous.pow 2
    have hmin_pos : 0 < (v 0) ^ 2 := sq_pos_of_pos (ODE.deriv_huxleyWave_pos 0)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp (hcont_v2.continuousAt (x := 0))
      ((v 0) ^ 2 / 2) (half_pos hmin_pos)
    set δ : ℝ := min (r / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hδ_le1 : δ ≤ 1 := (min_le_right (r / 2) (1 / 2)).trans (by norm_num)
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_v2.intervalIntegrable (-1) (-δ)) (hcont_v2.intervalIntegrable (-δ) 1)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_v2.intervalIntegrable (-δ) δ) (hcont_v2.intervalIntegrable δ 1)).symm
    have hnn1 : 0 ≤ ∫ ξ in (-1 : ℝ)..(-δ), (v ξ) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ ξ in δ..1, (v ξ) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hmid : (2 * δ) * ((v 0) ^ 2 / 2) ≤ ∫ ξ in (-δ)..δ, (v ξ) ^ 2 := by
      have hconst : ∫ _ in (-δ)..δ, ((v 0) ^ 2 / 2) = (2 * δ) * ((v 0) ^ 2 / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hcont_v2.intervalIntegrable _ _) fun ξ hξ ↦ ?_
      have hdist : dist ξ 0 < r := by
        have hδr : δ ≤ r / 2 := min_le_left _ _
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hball := hr_ball hdist
      rw [Real.dist_eq] at hball; linarith [(abs_lt.mp hball).1]
    nlinarith
  have hbound : ∀ R : ℝ, 2 ≤ R →
      |α| * ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (v ξ) ^ 2) ≤ (4 / R) * B := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hR0 : R ≠ 0 := hR_pos.ne'
    let Φ : ℝ → ℝ := fun ξ ↦
      cutoffChi R ξ * (deriv u ξ * v ξ - u ξ * deriv v ξ) - cutoffChi1 R ξ * (u ξ * v ξ)
    have hΦ_d : ∀ ξ ∈ uIcc (-R) R, HasDerivAt Φ
        (α * (cutoffChi R ξ * (v ξ) ^ 2) -
          (cutoffChi2 R ξ * (u ξ * v ξ) + 2 * cutoffChi1 R ξ * (u ξ * deriv v ξ))) ξ :=
      fun ξ _ ↦ by
        have hu1 := ((hu.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt
        have hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u ξ) ξ := by
          have h := (hu.differentiable_deriv_two ξ).hasDerivAt
          rwa [show deriv (deriv u) ξ = iteratedDeriv 2 u ξ by
            rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
        have hv1 := ((hv_cd.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt
        have hv2 : HasDerivAt (deriv v) (iteratedDeriv 2 v ξ) ξ := by
          have h := (hv_cd.differentiable_deriv_two ξ).hasDerivAt
          rwa [show deriv (deriv v) ξ = iteratedDeriv 2 v ξ by
            rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
        have hA := (hasDerivAt_cutoffChi hR0 ξ).fun_mul
          ((hu2.fun_mul hv1).fun_sub (hu1.fun_mul hv2))
        have hB := (hasDerivAt_cutoffChi1 hR0 ξ).fun_mul (hu1.fun_mul hv1)
        refine (hA.fun_sub hB).congr_deriv ?_
        have h1 := hode ξ; have h2 := hv_ode ξ
        have hdiff : iteratedDeriv 2 u ξ * v ξ - u ξ * iteratedDeriv 2 v ξ = α * (v ξ) ^ 2 := by
          dsimp only [v] at h2 ⊢; linear_combination deriv ODE.huxleyWave ξ * h1 - u ξ * h2
        linear_combination cutoffChi R ξ * hdiff
    have hchi0 : Continuous (cutoffChi R) := by unfold cutoffChi; fun_prop
    have hchi1 : Continuous (cutoffChi1 R) := by unfold cutoffChi1; fun_prop
    have hchi2 : Continuous (cutoffChi2 R) := by unfold cutoffChi2; fun_prop
    have hintL : IntervalIntegrable (fun ξ ↦ α * (cutoffChi R ξ * (v ξ) ^ 2)) volume (-R) R :=
      (continuous_const.mul (hchi0.mul (hv_cd.continuous.pow 2))).intervalIntegrable _ _
    have hintR : IntervalIntegrable
        (fun ξ ↦ cutoffChi2 R ξ * (u ξ * v ξ) + 2 * cutoffChi1 R ξ * (u ξ * deriv v ξ))
        volume (-R) R :=
      ((hchi2.mul (hu.continuous.mul hv_cd.continuous)).add
        ((continuous_const.mul hchi1).mul
          (hu.continuous.mul (hv_cd.of_le one_le_two).continuous_deriv_one))).intervalIntegrable _ _
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_d (hintL.sub hintR)
    have hend := cutoffChi_endpoints hR0
    have hΦ0 : Φ R - Φ (-R) = 0 := by simp [Φ, hend.1, hend.2.1, hend.2.2.1, hend.2.2.2]
    rw [hΦ0, intervalIntegral.integral_sub hintL hintR, intervalIntegral.integral_const_mul] at hFTC
    have hEq : α * ∫ ξ in (-R)..R, cutoffChi R ξ * (v ξ) ^ 2 =
        ∫ ξ in (-R)..R, (cutoffChi2 R ξ * (u ξ * v ξ) +
          2 * cutoffChi1 R ξ * (u ξ * deriv v ξ)) := by linarith
    have hchi_lb : (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (v ξ) ^ 2 ≤
        ∫ ξ in (-R)..R, cutoffChi R ξ * (v ξ) ^ 2 := by
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hchi0.mul (hv_cd.continuous.pow 2)).intervalIntegrable (-R) (-1))
        ((hchi0.mul (hv_cd.continuous.pow 2)).intervalIntegrable (-1) R)).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hchi0.mul (hv_cd.continuous.pow 2)).intervalIntegrable (-1) 1)
        ((hchi0.mul (hv_cd.continuous.pow 2)).intervalIntegrable 1 R)).symm
      dsimp only [Pi.mul_apply, Pi.pow_apply] at hsplit1 hsplit2
      have hnn1 : 0 ≤ ∫ ξ in (-R)..(-1 : ℝ), cutoffChi R ξ * (v ξ) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun ξ _ ↦
          mul_nonneg (cutoffChi_nonneg R ξ) (sq_nonneg _)
      have hnn2 : 0 ≤ ∫ ξ in (1 : ℝ)..R, cutoffChi R ξ * (v ξ) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun ξ _ ↦
          mul_nonneg (cutoffChi_nonneg R ξ) (sq_nonneg _)
      have hmid : (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (v ξ) ^ 2 ≤
          ∫ ξ in (-1 : ℝ)..1, cutoffChi R ξ * (v ξ) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_const.mul (hv_cd.continuous.pow 2)).intervalIntegrable _ _)
          ((hchi0.mul (hv_cd.continuous.pow 2)).intervalIntegrable _ _) fun ξ hξ ↦
            mul_le_mul_of_nonneg_right
              (cutoffChi_ge_half hR_pos ⟨by linarith [hξ.1], by linarith [hξ.2]⟩) (sq_nonneg _)
      linarith
    have hrhs_abs : |∫ ξ in (-R)..R, (cutoffChi2 R ξ * (u ξ * v ξ) +
          2 * cutoffChi1 R ξ * (u ξ * deriv v ξ))| ≤ (4 / R) * B := by
      have hcont_B : Continuous (fun ξ ↦ 2 * (u ξ) ^ 2 + (v ξ) ^ 2 + (deriv v ξ) ^ 2) :=
        ((continuous_const.mul (hu.continuous.pow 2)).add (hv_cd.continuous.pow 2)).add
          ((hv_cd.of_le one_le_two).continuous_deriv_one.pow 2)
      have hcont_R : Continuous
          (fun ξ ↦ cutoffChi2 R ξ * (u ξ * v ξ) + 2 * cutoffChi1 R ξ * (u ξ * deriv v ξ)) :=
        (hchi2.mul (hu.continuous.mul hv_cd.continuous)).add
          ((continuous_const.mul hchi1).mul
            (hu.continuous.mul (hv_cd.of_le one_le_two).continuous_deriv_one))
      have habs_le := intervalIntegral.abs_integral_le_integral_abs (a := -R) (b := R) (μ := volume)
        (f := fun ξ ↦ cutoffChi2 R ξ * (u ξ * v ξ) + 2 * cutoffChi1 R ξ * (u ξ * deriv v ξ))
        (by linarith)
      have hpt : ∀ ξ ∈ Icc (-R) R,
          |cutoffChi2 R ξ * (u ξ * v ξ) + 2 * cutoffChi1 R ξ * (u ξ * deriv v ξ)| ≤
            (4 / R) * (2 * (u ξ) ^ 2 + (v ξ) ^ 2 + (deriv v ξ) ^ 2) := by
        intro ξ hξ
        have hc1 := abs_cutoffChi1_le hR_pos hξ
        have hc2 := abs_cutoffChi2_le hR_pos hξ
        have hc2' : |cutoffChi2 R ξ| ≤ 4 / R := by
          have : 8 / R ^ 2 ≤ 4 / R := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) hR_pos]; nlinarith
          exact hc2.trans this
        have htri := abs_add_le (cutoffChi2 R ξ * (u ξ * v ξ))
          (2 * cutoffChi1 R ξ * (u ξ * deriv v ξ))
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        have h1 : |u ξ| * |v ξ| ≤ (u ξ) ^ 2 + (v ξ) ^ 2 := by
          nlinarith [sq_nonneg (|u ξ| - |v ξ|), sq_abs (u ξ), sq_abs (v ξ)]
        have h2 : |u ξ| * |deriv v ξ| ≤ (u ξ) ^ 2 / 2 + (deriv v ξ) ^ 2 / 2 := by
          nlinarith [sq_nonneg (|u ξ| - |deriv v ξ|), sq_abs (u ξ), sq_abs (deriv v ξ)]
        have ht1 : |cutoffChi2 R ξ| * (|u ξ| * |v ξ|) ≤
            (4 / R) * ((u ξ) ^ 2 + (v ξ) ^ 2) :=
          mul_le_mul hc2' h1 (by positivity) (by positivity)
        have ht2 : 2 * |cutoffChi1 R ξ| * (|u ξ| * |deriv v ξ|) ≤
            2 * (4 / R) * ((u ξ) ^ 2 / 2 + (deriv v ξ) ^ 2 / 2) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
        linarith
      have hmono : ∫ ξ in (-R)..R, |cutoffChi2 R ξ * (u ξ * v ξ) +
            2 * cutoffChi1 R ξ * (u ξ * deriv v ξ)| ≤
          ∫ ξ in (-R)..R, (4 / R) * (2 * (u ξ) ^ 2 + (v ξ) ^ 2 + (deriv v ξ) ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith) (hcont_R.abs.intervalIntegrable _ _)
          ((continuous_const.mul hcont_B).intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      have hI_le := intervalIntegral_le_integral_of_nonneg hB_int (fun _ ↦ by positivity)
        (by linarith : -R ≤ R)
      exact habs_le.trans (hmono.trans (mul_le_mul_of_nonneg_left hI_le (by positivity)))
    have hchi_nn : 0 ≤ ∫ ξ in (-R)..R, cutoffChi R ξ * (v ξ) ^ 2 := by linarith
    have h_abs_eq : |α| * ∫ ξ in (-R)..R, cutoffChi R ξ * (v ξ) ^ 2 =
        |∫ ξ in (-R)..R, (cutoffChi2 R ξ * (u ξ * v ξ) +
          2 * cutoffChi1 R ξ * (u ξ * deriv v ξ))| := by
      rw [← hEq, abs_mul, abs_of_nonneg hchi_nn]
    nlinarith [abs_nonneg α]
  by_contra hα
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  set J := (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (v ξ) ^ 2
  have hJ : 0 < J := by dsimp [J]; linarith
  set R : ℝ := max 2 (4 * (B + 1) / (|α| * J) + 1)
  have h1 := hbound R (le_max_left _ _)
  have h2 : 4 * (B + 1) / (|α| * J) < R := by
    have := le_max_right 2 (4 * (B + 1) / (|α| * J) + 1); linarith
  rw [div_lt_iff₀ (mul_pos hα_pos hJ)] at h2
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hR_pos] at h1
  nlinarith

/-! ### 4. Main Huxley non-vacuity witnesses -/

/-- Explicit non-vacuity witness for `IsOneDimSpectrallyStableFront` on the decoupled bistable
Huxley front `F(u, v) = ODE.alleeCubic (1/2) u`, `G(u, v) = -v`, `(u_h, v_h) = (ODE.huxleyWave, 0)`
at `(δ, ν, c) = (1, 0, 0)`, with spectral gap `γ = 1 / 4`. -/
theorem isOneDimSpectrallyStableFront_huxley_witness :
    IsOneDimSpectrallyStableFront
      (fun p : ℝ × ℝ ↦ ODE.alleeCubic (1 / 2) p.1) (fun p : ℝ × ℝ ↦ -p.2)
      1 0 0 ODE.huxleyWave (fun _ ↦ 0) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ ODE.alleeCubic (1 / 2) p.1
  let G : ℝ × ℝ → ℝ := fun p ↦ -p.2
  let u_h : ℝ → ℝ := ODE.huxleyWave
  let v_h : ℝ → ℝ := fun _ ↦ 0
  let s : ℝ → ℝ := fun ξ ↦ 2 * u_h ξ - 1
  let a : ℝ := 1 / (2 * Real.sqrt 2)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have ha_sq : a ^ 2 = 1 / 8 := by dsimp [a]; rw [div_pow, mul_pow, hsq2]; norm_num
  have h2a_sq : (2 * a) ^ 2 = 1 / 2 := by nlinarith
  have hs_cd : ContDiff ℝ 2 s :=
    (contDiff_const.mul (huxley_contDiff_top.of_le (by norm_num))).sub contDiff_const
  have hs_deriv : ∀ ξ, HasDerivAt s (a * (1 - (s ξ) ^ 2)) ξ := fun ξ ↦ by
    have h1 := ((ODE.hasDerivAt_huxleyWave ξ).const_mul 2).sub_const 1
    refine h1.congr_deriv ?_
    dsimp only [s, a, u_h]; field_simp [hsq2_ne]; ring
  have hs_abs : ∀ ξ, |s ξ| ≤ 1 := fun ξ ↦ by
    obtain ⟨h0, h1⟩ := ODE.huxleyWave_mem_Ioo ξ
    exact abs_le.mpr ⟨by dsimp only [s, u_h]; linarith, by dsimp only [s, u_h]; linarith⟩
  have hLu_eq : ∀ (u v : ℝ → ℂ) (ξ : ℝ),
      linearizedOpUC F 0 u_h v_h u v ξ =
        iteratedDeriv 2 u ξ + ((1 / 4 - (3 / 4) * (s ξ) ^ 2 : ℝ) : ℂ) * u ξ := fun u v ξ ↦ by
    have hp := huxley_partials (u_h ξ) (v_h ξ)
    simp only [linearizedOpUC_def, F, u_h, v_h, s, hp.1, hp.2.1, Complex.ofReal_zero,
      zero_mul, add_zero]
  have hLv_eq : ∀ (u v : ℝ → ℂ) (ξ : ℝ),
      linearizedOpVC G 1 0 0 u_h v_h u v ξ = iteratedDeriv 2 v ξ - (1 : ℝ) * v ξ := fun u v ξ ↦ by
    have hp := huxley_partials (u_h ξ) (v_h ξ)
    simp only [linearizedOpVC_def, G, u_h, v_h, hp.2.2.1, hp.2.2.2, one_pow, div_one,
      add_zero, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, one_mul, zero_mul,
      neg_mul, sub_eq_add_neg]
  have hdarboux : ∀ (lam : ℂ) (u : ℝ → ℂ), ContDiff ℝ 2 u → Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) →
      (∀ ξ, iteratedDeriv 2 u ξ + ((1 / 4 - (3 / 4) * (s ξ) ^ 2 : ℝ) : ℂ) * u ξ = lam * u ξ) →
      (∃ α : ℂ, ∀ ξ, u ξ = α * ((deriv u_h ξ : ℝ) : ℂ)) ∨ lam.re ≤ -(1 / 4) := by
    intro lam u hu hu_int hu_ode
    let g : ℝ → ℂ := fun ξ ↦ deriv u ξ + ((2 * a * s ξ : ℝ) : ℂ) * u ξ
    have hu_ode' : ∀ ξ, iteratedDeriv 2 u ξ -
        ((-(1 / 4 - (3 / 4) * (s ξ) ^ 2) : ℝ) : ℂ) * u ξ = lam * u ξ := fun ξ ↦ by
      have h := hu_ode ξ; push_cast at h ⊢; linear_combination h
    have hdu_int : Integrable (fun ξ ↦ ‖deriv u ξ‖ ^ 2) :=
      schrodinger_deriv_integrable_sq (M := 1) (q := fun ξ ↦ -(1 / 4 - (3 / 4) * (s ξ) ^ 2))
        hu hu_int ((continuous_const.sub (continuous_const.mul (hs_cd.continuous.pow 2))).neg)
        (fun ξ ↦ by
          have hs2 : (s ξ) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [hs_abs ξ, abs_nonneg (s ξ)]
          rw [abs_neg, abs_le]; constructor <;> nlinarith [sq_nonneg (s ξ)])
        hu_ode'
    have hg_d1 : ∀ ξ, HasDerivAt g (((2 * a * s ξ : ℝ) : ℂ) * g ξ + lam * u ξ) ξ := fun ξ ↦ by
      have hdu : HasDerivAt (deriv u) (iteratedDeriv 2 u ξ) ξ := by
        have h := (hu.differentiable_deriv_two ξ).hasDerivAt
        rwa [show deriv (deriv u) ξ = iteratedDeriv 2 u ξ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
      have hu1 : HasDerivAt u (deriv u ξ) ξ :=
        ((hu.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt
      have hsc : HasDerivAt (fun x ↦ ((2 * a * s x : ℝ) : ℂ))
          (((2 * a * (a * (1 - (s ξ) ^ 2)) : ℝ) : ℂ)) ξ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ ((hs_deriv ξ).const_mul (2 * a))
      refine (hdu.fun_add (hsc.fun_mul hu1)).congr_deriv ?_
      have hodeξ := hu_ode ξ
      have ha_c : ((a : ℝ) : ℂ) ^ 2 = (1 : ℂ) / 8 := by
        have h : (((a ^ 2 : ℝ) : ℂ)) = ((1 / 8 : ℝ) : ℂ) := congrArg Complex.ofReal ha_sq
        push_cast at h; exact h
      dsimp only [g]; push_cast at hodeξ ⊢
      linear_combination hodeξ + (2 * (1 - ((s ξ : ℂ)) ^ 2) - 4 * ((s ξ : ℂ)) ^ 2) * u ξ * ha_c
    have hg_cd1 : ContDiff ℝ 1 g :=
      (hu.deriv' (n := 1)).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hs_cd)).of_le one_le_two |>.mul
          (hu.of_le one_le_two))
    have hg_cd2 : ContDiff ℝ 2 g := by
      refine (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mpr
        ⟨hg_cd1.differentiable one_ne_zero, by simp, ?_⟩
      rw [show deriv g = fun ξ ↦ ((2 * a * s ξ : ℝ) : ℂ) * g ξ + lam * u ξ from
        funext fun ξ ↦ (hg_d1 ξ).deriv]
      exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hs_cd)).of_le one_le_two).mul
        hg_cd1).add (contDiff_const.mul (hu.of_le one_le_two))
    have hg_ode : ∀ ξ, iteratedDeriv 2 g ξ - ((1 / 4 + (1 / 4) * (s ξ) ^ 2 : ℝ) : ℂ) * g ξ =
        lam * g ξ := fun ξ ↦ by
      have hdg_eq : deriv g = fun x ↦ ((2 * a * s x : ℝ) : ℂ) * g x + lam * u x :=
        funext fun x ↦ (hg_d1 x).deriv
      have hsc : HasDerivAt (fun x ↦ ((2 * a * s x : ℝ) : ℂ))
          (((2 * a * (a * (1 - (s ξ) ^ 2)) : ℝ) : ℂ)) ξ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ ((hs_deriv ξ).const_mul (2 * a))
      have hu1 : HasDerivAt u (deriv u ξ) ξ :=
        ((hu.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt
      have hd2 := (hsc.fun_mul (hg_d1 ξ)).fun_add (hu1.const_mul lam)
      have hit : iteratedDeriv 2 g ξ =
          ((2 * a * (a * (1 - (s ξ) ^ 2)) : ℝ) : ℂ) * g ξ +
            ((2 * a * s ξ : ℝ) : ℂ) * (((2 * a * s ξ : ℝ) : ℂ) * g ξ + lam * u ξ) +
            lam * deriv u ξ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hdg_eq]; exact hd2.deriv
      have ha_c : ((a : ℝ) : ℂ) ^ 2 = (1 : ℂ) / 8 := by
        have h : (((a ^ 2 : ℝ) : ℂ)) = ((1 / 8 : ℝ) : ℂ) := congrArg Complex.ofReal ha_sq
        push_cast at h; exact h
      rw [hit]; dsimp only [g]; push_cast
      linear_combination (2 * (1 + ((s ξ : ℂ)) ^ 2)) * (deriv u ξ + 2 * (a : ℂ) * (s ξ : ℂ) * u ξ) *
        ha_c
    have hg_int : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) := by
      refine ((hdu_int.const_mul 2).add hu_int).mono'
        (hg_cd1.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have htri : ‖g ξ‖ ≤ ‖deriv u ξ‖ + ‖((2 * a * s ξ : ℝ) : ℂ) * u ξ‖ := norm_add_le _ _
      have hsc_le : ‖((2 * a * s ξ : ℝ) : ℂ)‖ ≤ 1 / Real.sqrt 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by dsimp [a]; positivity : 0 < 2 * a)]
        calc 2 * a * |s ξ| ≤ 2 * a * 1 :=
              mul_le_mul_of_nonneg_left (hs_abs ξ) (by dsimp [a]; positivity)
          _ = 1 / Real.sqrt 2 := by dsimp [a]; field_simp [hsq2_ne]
      have hmul_le : ‖((2 * a * s ξ : ℝ) : ℂ) * u ξ‖ ≤ (1 / Real.sqrt 2) * ‖u ξ‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hsc_le (norm_nonneg _)
      have hsq_tri : ‖g ξ‖ ^ 2 ≤ 2 * ‖deriv u ξ‖ ^ 2 +
          2 * ((1 / Real.sqrt 2) * ‖u ξ‖) ^ 2 := by
        have h1 : ‖g ξ‖ ≤ ‖deriv u ξ‖ + (1 / Real.sqrt 2) * ‖u ξ‖ := by linarith
        nlinarith [sq_nonneg (‖deriv u ξ‖ - (1 / Real.sqrt 2) * ‖u ξ‖), norm_nonneg (g ξ)]
      have hcoeff : 2 * ((1 / Real.sqrt 2) * ‖u ξ‖) ^ 2 = ‖u ξ‖ ^ 2 := by
        rw [mul_pow, div_pow, one_pow, hsq2]; ring
      dsimp only [Pi.add_apply]; linarith
    by_cases hg_ne : ∃ ξ, g ξ ≠ 0
    · exact Or.inr (schrodinger_eigenvalue_re_le (c₀ := 1 / 4)
        (q := fun ξ ↦ 1 / 4 + (1 / 4) * (s ξ) ^ 2) hg_cd2 hg_int
        (continuous_const.add (continuous_const.mul (hs_cd.continuous.pow 2)))
        (fun ξ ↦ by nlinarith [sq_nonneg (s ξ)]) hg_ode hg_ne)
    · push Not at hg_ne
      left
      let q : ℝ → ℂ := fun ξ ↦ u ξ / ((deriv u_h ξ : ℝ) : ℂ)
      have hq_d : ∀ ξ, HasDerivAt q 0 ξ := fun ξ ↦ by
        have hu1 := ((hu.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt
        have hvh : HasDerivAt (fun x ↦ ((deriv u_h x : ℝ) : ℂ))
            (((-(2 * a * s ξ) * deriv u_h ξ : ℝ) : ℂ)) ξ := by
          have hd : HasDerivAt (deriv u_h) (-(2 * a * s ξ) * deriv u_h ξ) ξ :=
            (ODE.hasDerivAt_deriv_huxleyWave ξ).congr_deriv (by
              dsimp only [s, a, u_h]; rw [ODE.deriv_huxleyWave ξ]
              field_simp [hsq2_ne]; rw [hsq2]; ring)
          exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hd
        have hne_c : ((deriv u_h ξ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ODE.deriv_huxleyWave_pos ξ).ne'
        refine (hu1.div hvh hne_c).congr_deriv ?_
        have hg0 := hg_ne ξ; dsimp only [g] at hg0
        rw [div_eq_zero_iff]; left
        push_cast at hg0 ⊢; linear_combination ((deriv u_h ξ : ℝ) : ℂ) * hg0
      have hq_const : ∀ ξ, q ξ = q 0 :=
        fun ξ ↦ is_const_of_deriv_eq_zero (fun x ↦ (hq_d x).differentiableAt)
          (fun x ↦ (hq_d x).deriv) ξ 0
      refine ⟨q 0, fun ξ ↦ ?_⟩
      have hne_c : ((deriv u_h ξ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ODE.deriv_huxleyWave_pos ξ).ne'
      exact (div_eq_iff hne_c).mp (hq_const ξ)
  have hv_zero_of_re_gt : ∀ (lam : ℂ) (v : ℝ → ℂ), ContDiff ℝ 2 v →
      Integrable (fun ξ ↦ ‖v ξ‖ ^ 2) → (∀ ξ, iteratedDeriv 2 v ξ - (1 : ℝ) * v ξ = lam * v ξ) →
      (∃ ξ, v ξ ≠ 0) → lam.re ≤ -1 := fun lam v hv hv_int hv_ode hne ↦
    schrodinger_eigenvalue_re_le hv hv_int continuous_const (fun _ ↦ le_rfl)
      (fun ξ ↦ by simpa using hv_ode ξ) hne
  refine ⟨⟨0, Or.inl (ODE.deriv_huxleyWave_pos 0).ne'⟩, ⟨1 / 4, by norm_num, ?_⟩, ?_, ?_⟩
  · intro lam u v hu hv hint hne heig
    have hu_int : Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) :=
      hint.mono' (hu.continuous.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖v ξ‖])
    have hv_int : Integrable (fun ξ ↦ ‖v ξ‖ ^ 2) :=
      hint.mono' (hv.continuous.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖u ξ‖])
    by_cases hv_ne : ∃ ξ, v ξ ≠ 0
    · right
      have h1 := hv_zero_of_re_gt lam v hv hv_int (fun ξ ↦ by rw [← hLv_eq u v ξ]; exact (heig ξ).2)
        hv_ne
      linarith
    · push Not at hv_ne
      obtain ⟨ξ₀, hξ₀⟩ := hne
      have hu_ne0 : u ξ₀ ≠ 0 := hξ₀.resolve_right (not_not.mpr (hv_ne ξ₀))
      rcases hdarboux lam u hu hu_int (fun ξ ↦ by rw [← hLu_eq u v ξ]; exact (heig ξ).1) with
        ⟨α, hα⟩ | hle
      · left
        have hα_ne : α ≠ 0 := by
          intro h0; exact hu_ne0 (by rw [hα ξ₀, h0, zero_mul])
        have hode0 := (heig 0).1
        rw [hLu_eq u v 0] at hode0
        have hu_eq : u = fun ξ ↦ α * ((deriv u_h ξ : ℝ) : ℂ) := funext hα
        have hd2 : iteratedDeriv 2 u 0 = α * ((iteratedDeriv 2 (deriv u_h) 0 : ℝ) : ℂ) := by
          have hcd : ContDiff ℝ 2 (deriv u_h) :=
            (huxley_contDiff_top.of_le (by norm_num)).deriv' (n := 2)
          have h1 : deriv u = fun ξ ↦ α * ((deriv (deriv u_h) ξ : ℝ) : ℂ) := funext fun ξ ↦ by
            rw [hu_eq]
            have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ
              ((hcd.of_le one_le_two).differentiable one_ne_zero ξ).hasDerivAt
            exact (h'.const_mul α).deriv
          rw [iteratedDeriv_succ, iteratedDeriv_one, h1, iteratedDeriv_succ, iteratedDeriv_one]
          have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
            (hcd.differentiable_deriv_two 0).hasDerivAt
          exact (h'.const_mul α).deriv
        have h0_val : iteratedDeriv 2 (deriv u_h) 0 +
            (1 / 4 - (3 / 4) * (s 0) ^ 2) * deriv u_h 0 = 0 := by
          have h1 : ∀ x, deriv (deriv u_h) x = u_h x * (1 - u_h x) * (1 - 2 * u_h x) / 2 :=
            fun x ↦ (ODE.hasDerivAt_deriv_huxleyWave x).deriv
          have hd : HasDerivAt (deriv (deriv u_h))
              (-(1 / 4 - (3 / 4) * (s 0) ^ 2) * deriv u_h 0) 0 := by
            rw [show deriv (deriv u_h) = fun x ↦ u_h x * (1 - u_h x) * (1 - 2 * u_h x) / 2 from
              funext h1]
            have ha := ODE.hasDerivAt_huxleyWave 0
            refine (((ha.fun_mul (ha.const_sub 1)).fun_mul
              ((ha.const_mul 2).const_sub 1)).div_const 2).congr_deriv ?_
            dsimp only [s, u_h]; rw [ODE.deriv_huxleyWave 0]; ring
          rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv]; ring
        rw [hd2, hα 0] at hode0
        have hzero : lam * (α * ((deriv u_h 0 : ℝ) : ℂ)) = 0 := by
          have h0c : ((iteratedDeriv 2 (deriv u_h) 0 : ℝ) : ℂ) +
              ((1 / 4 - (3 / 4) * (s 0) ^ 2 : ℝ) : ℂ) * ((deriv u_h 0 : ℝ) : ℂ) = 0 := by
            exact_mod_cast h0_val
          linear_combination -hode0 + α * h0c
        have hne_rhs : α * ((deriv u_h 0 : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero hα_ne (Complex.ofReal_ne_zero.mpr (ODE.deriv_huxleyWave_pos 0).ne')
        exact (mul_eq_zero.mp hzero).resolve_right hne_rhs
      · exact Or.inr hle
  · intro u v hu hv hint hker
    have hu_int : Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) :=
      hint.mono' (hu.continuous.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖v ξ‖])
    have hv_int : Integrable (fun ξ ↦ ‖v ξ‖ ^ 2) :=
      hint.mono' (hv.continuous.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖u ξ‖])
    have hv0 : ∀ ξ, v ξ = 0 := by
      by_contra h
      push Not at h
      have h1 := hv_zero_of_re_gt (0 : ℂ) v hv hv_int
        (fun ξ ↦ by rw [← hLv_eq u v ξ, (hker ξ).2, zero_mul]) h
      simp at h1; linarith
    rcases hdarboux (0 : ℂ) u hu hu_int
        (fun ξ ↦ by rw [← hLu_eq u v ξ, (hker ξ).1, zero_mul]) with ⟨α, hα⟩ | hle
    · exact ⟨α, fun ξ ↦ ⟨hα ξ, by simp [hv0 ξ]⟩⟩
    · simp at hle; linarith
  · intro u v α hu hv hint hJ
    have hu_int : Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) :=
      hint.mono' (hu.continuous.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖v ξ‖])
    have hre_int : Integrable (fun ξ ↦ ((u ξ).re) ^ 2) :=
      hu_int.mono' ((Complex.reCLM.continuous.comp hu.continuous).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), complex_norm_sq_eq]
          linarith [sq_nonneg (u ξ).im])
    have him_int : Integrable (fun ξ ↦ ((u ξ).im) ^ 2) :=
      hu_int.mono' ((Complex.imCLM.continuous.comp hu.continuous).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), complex_norm_sq_eq]
          linarith [sq_nonneg (u ξ).re])
    have hre0 : α.re = 0 := huxley_real_jordan_alpha_eq_zero (u := fun x ↦ (u x).re)
      (Complex.reCLM.contDiff.comp hu) hre_int fun ξ ↦ by
        have h := congrArg Complex.re (hJ ξ).1
        rw [hLu_eq u v ξ] at h
        have hcd := complex_re_im_iteratedDeriv_two hu ξ
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, sub_zero] at h
        rw [hcd.2.2.1] at h; exact h
    have him0 : α.im = 0 := huxley_real_jordan_alpha_eq_zero (u := fun x ↦ (u x).im)
      (Complex.imCLM.contDiff.comp hu) him_int fun ξ ↦ by
        have h := congrArg Complex.im (hJ ξ).1
        rw [hLu_eq u v ξ] at h
        have hcd := complex_re_im_iteratedDeriv_two hu ξ
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, add_zero, zero_add] at h
        rw [hcd.2.2.2] at h; exact h
    exact Complex.ext hre0 him0

/-- Explicit non-vacuity witness for `IsTravelingWaveODESol`, `adjointOpU`/`adjointOpV`,
`IsLambdaC2Solvability`, strict positivity of the `L²` adjoint pairing denominator, and
`lambdaC2 = -1` on the decoupled bistable Huxley front. -/
theorem isLambdaC2Solvability_huxley_witness :
    let F : ℝ × ℝ → ℝ := fun p ↦ ODE.alleeCubic (1 / 2) p.1
    let G : ℝ × ℝ → ℝ := fun p ↦ -p.2
    let u_h : ℝ → ℝ := ODE.huxleyWave
    let v_h : ℝ → ℝ := fun _ ↦ 0
    let uA : ℝ → ℝ := deriv ODE.huxleyWave
    let vA : ℝ → ℝ := fun _ ↦ 0
    IsTravelingWaveODESol F G 1 0 0 u_h v_h ∧
      (∀ ξ, adjointOpU F G 0 u_h v_h uA vA ξ = 0 ∧
        adjointOpV F G 1 0 0 u_h v_h uA vA ξ = 0) ∧
      0 < ∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) ∧
      IsLambdaC2Solvability 1 (-1) u_h v_h uA vA ∧
      lambdaC2 1 u_h v_h uA vA = -1 := by
  intro F G u_h v_h uA vA
  have htw : IsTravelingWaveODESol F G 1 0 0 u_h v_h := by
    refine ⟨huxley_contDiff_top.of_le (by norm_num), contDiff_const, fun ξ ↦ ⟨?_, ?_⟩⟩
    · rw [iteratedDeriv_succ, iteratedDeriv_one, (ODE.hasDerivAt_deriv_huxleyWave ξ).deriv]
      dsimp only [F, u_h]; rw [ODE.alleeCubic_apply]; ring
    · simp [G, v_h]
  have hadj : ∀ ξ, adjointOpU F G 0 u_h v_h uA vA ξ = 0 ∧
      adjointOpV F G 1 0 0 u_h v_h uA vA ξ = 0 := fun ξ ↦ by
    have hp := huxley_partials (u_h ξ) (v_h ξ)
    constructor
    · rw [adjointOpU_def]
      dsimp only [F, G, u_h, v_h, vA]
      rw [hp.1, hp.2.2.1]
      have h1 : ∀ x, deriv uA x = ODE.huxleyWave x * (1 - ODE.huxleyWave x) *
          (1 - 2 * ODE.huxleyWave x) / 2 := fun x ↦ (ODE.hasDerivAt_deriv_huxleyWave x).deriv
      have hd : HasDerivAt (deriv uA)
          (-(1 / 4 - (3 / 4) * (2 * ODE.huxleyWave ξ - 1) ^ 2) * uA ξ) ξ := by
        rw [show deriv uA = fun x ↦ ODE.huxleyWave x * (1 - ODE.huxleyWave x) *
            (1 - 2 * ODE.huxleyWave x) / 2 from funext h1]
        have ha := ODE.hasDerivAt_huxleyWave ξ
        refine (((ha.fun_mul (ha.const_sub 1)).fun_mul
          ((ha.const_mul 2).const_sub 1)).div_const 2).congr_deriv ?_
        dsimp only [uA]; rw [ODE.deriv_huxleyWave ξ]; ring
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv]; ring
    · rw [adjointOpV_def]
      dsimp only [F, G, u_h, v_h, vA]
      rw [hp.2.1, hp.2.2.2]
      simp
  have hpos : 0 < ∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) := by
    have hsimp : (fun ξ ↦ deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) =
        fun ξ ↦ (deriv ODE.huxleyWave ξ) ^ 2 := funext fun ξ ↦ by simp [u_h, uA, vA, sq]
    rw [hsimp]
    exact integral_pos_of_integrable_nonneg_ne_zero
      (((huxley_contDiff_top.of_le (by norm_num) : ContDiff ℝ 2 ODE.huxleyWave).of_le
        one_le_two).continuous_deriv_one.pow 2)
      huxley_deriv_integrable_sq (fun _ ↦ sq_nonneg _)
      (pow_ne_zero 2 (ODE.deriv_huxleyWave_pos 0).ne')
  have hsolv : IsLambdaC2Solvability 1 (-1) u_h v_h uA vA := by
    rw [isLambdaC2Solvability_iff]
    simp [vA]
  have hlam : lambdaC2 1 u_h v_h uA vA = -1 := by
    have hintU : Integrable (fun ξ ↦ deriv u_h ξ * uA ξ) := by
      simpa [u_h, uA, sq] using huxley_deriv_integrable_sq
    have hintV : Integrable (fun ξ ↦ deriv v_h ξ * vA ξ) := by
      simp [vA]
    exact (lambdaC2_eq_of_isLambdaC2Solvability hsolv hintU hintV hpos.ne').symm
  exact ⟨htw, hadj, hpos, hsolv, hlam⟩

end Papers.arxiv_2310_13846
