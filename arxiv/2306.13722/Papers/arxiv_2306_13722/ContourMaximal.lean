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

public import Papers.arxiv_2306_13722.ContourGeometry
public import Papers.arxiv_2306_13722.SchurWall

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Contour Maximal Estimates and Blaschke Kernel Difference Bounds

Formalizes the contour and annular-sector uniform estimates for `perturbedBlaschke` and
`opucPerturbedPhiStar` (Lemma 6, extended via the maximum modulus principle to
`closure (contourOmega ξm ξp r)`), the off-diagonal Gram difference bound (Lemma 7),
and the counterexample showing Lemma 7 requires `c₀ / n ≤ 1 - r`, from Roman Bessonov,
*On rate of convergence for universality limits* (`arXiv:2306.13722v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2306_13722.contour_blaschke_and_phiStar_bounds`,
  `omega_blaschke_and_phiStar_bounds`: uniform contour and `closure (contourOmega ξm ξp r)` bounds.
* `Papers.arxiv_2306_13722.blaschke_gram_diff_le_div_one_sub`, `blaschke_gram_diff_le`:
  unconditional `(1 - r)⁻¹` and repaired `c₀ / n ≤ 1 - r` Blaschke Gram difference bounds.
* `Papers.arxiv_2306_13722.erratum_l9_requires_lower_bound_one_sub_r`,
  `nonvacuity_l18_l9_poisson`.

## Source correspondence

`RatesArxiv.tex` (`arXiv:2306.13722v1`):
* Lemma 6 (`\label{l18}`, lines 394–438): `contour_blaschke_and_phiStar_bounds`,
  `omega_blaschke_and_phiStar_bounds`.
* Lemma 7 (`\label{l9}`, lines 441–476): `blaschke_gram_diff_le_div_one_sub`,
  `blaschke_gram_diff_le`.
* Line 461 (erratum counterexample): `erratum_l9_requires_lower_bound_one_sub_r`.

## Formalization Notes

1. Line 461 (Lemma 7) asserts `(1 - r) / 2 ≳ n⁻¹` from `1 / 2 ≤ 1 - A / n ≤ r < 1`,
   which bounds `1 - r` in the wrong direction (`1 - r ≤ A / n`). Without `c₀ / n ≤ 1 - r`, Lemma 7
   is false as stated (witnessed on `poissonKernelCircleMeasure (1 / 4)` with `n = 2`, `A = 1`,
   `λ → 1⁻` by `erratum_l9_requires_lower_bound_one_sub_r`). The unconditional sharp bound has
   `(1 - r)⁻¹` (`blaschke_gram_diff_le_div_one_sub`), and adding `c₀ / n ≤ 1 - r` gives the
   repaired linear-in-`n` bound (`blaschke_gram_diff_le`).
2. Line 463 cites `\eqref{eq1}` as `|b̃_n(z) - α z^n| ≲ e^{2A} √η` whereas `\eqref{eq1}` has
   `e^{4A} √η`. Using `exp (-(3 / 2) * x) ≤ 1 - x` on `[0, 1 / 2]`, Lemma 6 yields
   `e^{3A} √η` (`< e^{4A} √η`), which combined with `|z|^n ≤ e^A` preserves `e^{4A}` in Lemma 7.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2306_13722

/-! ### 1. Elementary Exponential, Polynomial, and Reflection Helpers -/

section Helpers

private lemma exp_neg_three_halves_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(3 / 2) * x) ≤ 1 - x := by
  have hlog2 : 2 * Real.log 2 < 3 / 2 := by linarith [Real.log_two_lt_d9]
  have hexp_mono : Real.exp (-(3 / 2) * x) ≤ Real.exp (-(2 * Real.log 2) * x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hconv := convexOn_exp.2 (Set.mem_univ (-Real.log 2)) (Set.mem_univ (0 : ℝ))
    (by positivity : 0 ≤ 2 * x) (by linarith : 0 ≤ 1 - 2 * x) (by ring : 2 * x + (1 - 2 * x) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, Real.exp_neg, Real.exp_log two_pos,
    mul_one] at hconv
  rw [show 2 * x * (-Real.log 2) = -(2 * Real.log 2) * x by ring,
    show 2 * x * (2 : ℝ)⁻¹ + (1 - 2 * x) = 1 - x by ring] at hconv
  exact hexp_mono.trans hconv

private lemma exp_neg_three_halves_le_pow {n : ℕ} (hn : 1 ≤ n) {A r : ℝ} (hA : 0 ≤ A)
    (hlo : 1 / 2 ≤ 1 - A / (n : ℝ)) (hle : 1 - A / (n : ℝ) ≤ r) :
    Real.exp (-(3 / 2) * A) ≤ r ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le
    ((exp_neg_three_halves_mul_le_one_sub (div_nonneg hA hn_pos.le) (by linarith)).trans hle) n
  rw [← Real.exp_nat_mul, show (n : ℝ) * (-(3 / 2) * (A / (n : ℝ))) = -(3 / 2) * A by
    field_simp [hn_pos.ne']] at hpow
  exact hpow

private lemma pow_one_add_div_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Real.one_le_exp hx]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x / (n : ℝ))
      (by simpa [add_comm] using Real.add_one_le_exp (x / (n : ℝ))) n
    rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne'] at hpow

private lemma nat_pos_and_lam_norm_ge {n : ℕ} {A : ℝ} {lam : ℂ}
    (hlo : 1 / 2 ≤ 1 - A / (n : ℝ)) (hle : 1 - A / (n : ℝ) ≤ 2 * ‖lam‖ - 1)
    (hr_lt : 2 * ‖lam‖ - 1 < 1) :
    1 ≤ n ∧ 3 / 4 ≤ ‖lam‖ ∧ 1 / 2 ≤ 2 * ‖lam‖ - 1 := by
  have hn0 : n ≠ 0 := fun h0 ↦ by
    subst h0; simp only [Nat.cast_zero, div_zero, sub_zero] at hle; linarith
  exact ⟨Nat.pos_of_ne_zero hn0, by linarith, hlo.trans hle⟩

private lemma diffContOnCl_div_of_ne_zero {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg_ne : ∀ z ∈ closure U, g z ≠ 0) :
    DiffContOnCl ℂ (fun z ↦ f z / g z) U :=
  ⟨fun z hz ↦ (hf.differentiableAt.div hg.differentiableAt
    (hg_ne z (subset_closure hz))).differentiableWithinAt,
   hf.continuous.continuousOn.div hg.continuous.continuousOn hg_ne⟩

private lemma endpoints_contour_props {zeta : Circle} {r : ℝ}
    (hr_lo : 1 / 2 ≤ r) (hr_hi : r < 1)
    {θm θp : ℝ} (hθm : θm ∈ Ioo 0 (π / 3)) (hθp : θp ∈ Ioo 0 (π / 3))
    (hm_hi : ‖((zeta * Circle.exp (-θm) : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r))
    (hp_hi : ‖((zeta * Circle.exp θp : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) :
    let ξm : Circle := zeta * Circle.exp (-θm)
    let ξp : Circle := zeta * Circle.exp θp
    ξm ≠ ξp ∧ ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2 := by
  intro ξm ξp
  refine ⟨fun h_eq ↦ ?_, ?_⟩
  · have hexp : Circle.exp (θm + θp) = 1 := by
      rw [Circle.exp_add, ← mul_left_cancel h_eq, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
    have him := congrArg (fun u : Circle ↦ (u : ℂ).im) hexp
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, show ((1 : Circle) : ℂ).im = 0 by simp] at him
    have hsin : 0 < Real.sin (θm + θp) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [hθm.1, hθp.1]) (by linarith [hθm.2, hθp.2, Real.pi_pos])
    linarith
  · have h1 := norm_sub_le ((ξp : ℂ) - (zeta : ℂ)) ((ξm : ℂ) - (zeta : ℂ))
    rw [show ((ξp : ℂ) - (zeta : ℂ)) - ((ξm : ℂ) - (zeta : ℂ)) = (ξp : ℂ) - (ξm : ℂ) by ring] at h1
    linarith [hp_hi, hm_hi, hr_lo, hr_hi]

private lemma opucPerturbedPhi_eq_circleStar (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    opucPerturbedPhi μ n a = circleStar n (opucPerturbedPhiStar μ n a) := by
  rw [Polynomial.opucPerturbedPhiStar_eq_circleStar]
  exact (Polynomial.circleStar_circleStar (Polynomial.degree_opucPerturbedPhi_le μ n a)).symm

private lemma circleReflect_ne_zero {z : ℂ} (hz : z ≠ 0) : circleReflect z ≠ 0 := by
  rw [circleReflect_def]
  exact inv_ne_zero ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hz)

private lemma conj_circleReflect_inv {z : ℂ} : (starRingEnd ℂ (circleReflect z))⁻¹ = z := by
  rw [circleReflect_def, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply, inv_inv]

private lemma opucPerturbedPhiStar_reflect_eval (μ : Measure Circle) (n : ℕ) (a : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    (opucPerturbedPhiStar μ n a).eval (circleReflect z) =
      (circleReflect z) ^ n * starRingEnd ℂ ((opucPerturbedPhi μ n a).eval z) := by
  rw [Polynomial.opucPerturbedPhiStar_eq_circleStar, Polynomial.eval_circleStar_eq_pow_mul_conj_eval
    n (Polynomial.degree_opucPerturbedPhi_le μ n a) (circleReflect_ne_zero hz),
    conj_circleReflect_inv]

private lemma opucPerturbedPhi_reflect_eval (μ : Measure Circle) (n : ℕ) (a : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    (opucPerturbedPhi μ n a).eval (circleReflect z) =
      (circleReflect z) ^ n * starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval z) := by
  conv_lhs => rw [opucPerturbedPhi_eq_circleStar]
  rw [Polynomial.eval_circleStar_eq_pow_mul_conj_eval n
    (Polynomial.degree_opucPerturbedPhiStar_le μ n a) (circleReflect_ne_zero hz),
    conj_circleReflect_inv]

private lemma polynomial_eq_of_eval_eq_circle {p q : ℂ[X]}
    (hpq : ∀ ξ : Circle, p.eval (ξ : ℂ) = q.eval (ξ : ℂ)) : p = q := by
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_roots : {ξ : Circle | (p - q).eval (ξ : ℂ) = 0} ⊆
      Circle.coeHom ⁻¹' ((p - q).roots.toFinset : Set ℂ) := fun ξ hξ ↦ by
    change (p - q).eval (ξ : ℂ) = 0 at hξ
    rwa [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot.def]
  have hfin : {ξ : Circle | (p - q).eval (ξ : ℂ) = 0}.Finite :=
    ((p - q).roots.toFinset.finite_toSet.preimage Circle.coe_injective.injOn).subset hsub_roots
  have huniv : {ξ : Circle | (p - q).eval (ξ : ℂ) = 0} = Set.univ := by ext ξ; simp [hpq ξ]
  have hinf : (Set.univ : Set Circle).Infinite := by
    simpa [support_circleLebesgueMeasure] using infinite_support_circleLebesgueMeasure
  exact hinf (huniv ▸ hfin)

end Helpers

/-! ### 2. Lemma 6: Uniform Contour and Annular-Sector Bounds -/

section Lemma6

private lemma contour_eta_zero_case {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {lam : ℂ} (hlam : ‖lam‖ < 1)
    (hlam_lo : 3 / 4 ≤ ‖lam‖)
    (hη0 : Real.exp (szegoEntropy (perturbedWallMeasure μ n (perturbedWallParam μ n lam)) lam) - 1
      = 0) :
    let a := perturbedWallParam μ n lam
    let r : ℝ := 2 * ‖lam‖ - 1
    let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
        div_self (by linarith)])⟩
    let θ₀ : ℝ := 2 * Real.arcsin ((1 - r) / 2)
    θ₀ ∈ Ioo 0 (π / 3) ∧
      (1 - r ≤ ‖((zeta * Circle.exp (-θ₀) : Circle) : ℂ) - (zeta : ℂ)‖ ∧
        ‖((zeta * Circle.exp (-θ₀) : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
      (1 - r ≤ ‖((zeta * Circle.exp θ₀ : Circle) : ℂ) - (zeta : ℂ)‖ ∧
        ‖((zeta * Circle.exp θ₀ : Circle) : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
      (∀ z : ℂ, (opucPerturbedPhiStar μ n a).eval z = (opucPerturbedPhiStar μ n a).eval lam ∧
        (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
        perturbedBlaschke μ n a z = perturbedPhase μ n a lam * z ^ n) := by
  intro a r zeta θ₀
  have hr_lo : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_hi : r < 1 := by dsimp [r]; linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_hi
  have h1r_le : 1 - r ≤ 1 / 2 := by linarith
  have hθ₀_Ioo : θ₀ ∈ Ioo 0 (π / 3) := by
    have ha := Real.arcsin_lt_arcsin (by linarith : (-1 : ℝ) ≤ (1 - r) / 2) (by linarith)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])] at ha
    exact ⟨mul_pos two_pos (Real.arcsin_pos.mpr (by positivity)), by dsimp [θ₀]; linarith⟩
  have hsin_θ₀ : Real.sin (θ₀ / 2) = (1 - r) / 2 := by
    rw [show θ₀ / 2 = Real.arcsin ((1 - r) / 2) by dsimp [θ₀]; ring]
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hchord : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖((zeta * Circle.exp (s * θ₀) : Circle) : ℂ) - (zeta : ℂ)‖ = 1 - r := fun s hs ↦ by
    rw [Circle.coe_mul, show (zeta : ℂ) * (Circle.exp (s * θ₀) : ℂ) - (zeta : ℂ) =
        (zeta : ℂ) * ((Circle.exp (s * θ₀) : ℂ) - 1) by ring,
      norm_mul, zeta.norm_coe, one_mul, Complex.norm_circleExp_sub_one]
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith [hsin_θ₀])]; linarith [hsin_θ₀]
    · rw [neg_one_mul, neg_div, Real.sin_neg, abs_neg, abs_of_pos (by linarith [hsin_θ₀])]
      linarith [hsin_θ₀]
  have ha : ‖a‖ < 1 := norm_perturbedWallParam_lt_one hsupp n hlam
  let P := opucPerturbedPhiStar μ n a
  let Q := opucPerturbedPhi μ n a
  have hPlam_ne : P.eval lam ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hlam.le
  have hP_ne_c : ∀ ξ : Circle, P.eval (ξ : ℂ) ≠ 0 := fun ξ ↦
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha (Circle.norm_coe ξ).le
  let f : Circle → ℝ := fun ξ ↦
    ‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ)
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun ξ : Circle ↦ ‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2) :=
      (((continuous_const.div (P.continuous.comp continuous_subtype_val) hP_ne_c).sub
        continuous_const).norm).pow 2
    have hnot : lam ∉ sphere (0 : ℂ) 1 := fun hm ↦ by rw [mem_sphere_zero_iff_norm] at hm; linarith
    exact h1.mul ((TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtype_val
      fun ξ ↦ mem_sphere_zero_iff_norm.mpr ξ.norm_coe)
  have hf_nn : ∀ ξ : Circle, 0 ≤ f ξ := fun ξ ↦ mul_nonneg (sq_nonneg _)
    (TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero, ξ.norm_coe]; exact hlam.le))
  have hae0 : f =ᵐ[circleLebesgueMeasure] 0 := (integral_eq_zero_iff_of_nonneg hf_nn
    (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
    ((integral_norm_sq_perturbedPhiStar_div_sub_one_mul_poissonKernel hsupp hn ha hlam).trans hη0)
  have hf_eq0 : ∀ ξ : Circle, f ξ = 0 := fun ξ ↦ by
    by_contra hne
    have hU_pos : 0 < circleLebesgueMeasure {u : Circle | 0 < f u} :=
      (Measure.mem_support_iff_forall (μ := circleLebesgueMeasure) ξ).mp
        (by rw [support_circleLebesgueMeasure]; exact mem_univ ξ) _
        ((isOpen_lt continuous_const hf_cont).mem_nhds (lt_of_le_of_ne (hf_nn ξ) (Ne.symm hne)))
    exact hU_pos.ne' (measure_mono_null (fun _ hu ↦ ne_of_gt hu) (ae_iff.mp hae0))
  have hP_circle : ∀ ξ : Circle, P.eval (ξ : ℂ) = P.eval lam := fun ξ ↦ by
    have hker_pos : 0 < poissonKernel 0 lam (ξ : ℂ) := by
      rw [poissonKernel_def, sub_zero, sub_zero, ξ.norm_coe, one_pow]
      have htri := norm_sub_norm_le (ξ : ℂ) lam; rw [ξ.norm_coe] at htri
      exact div_pos (by nlinarith [norm_nonneg lam]) (pow_pos (by linarith) 2)
    have hdiv1 : P.eval lam / P.eval (ξ : ℂ) = 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hf_eq0 ξ)).resolve_right hker_pos.ne')))
    exact ((div_eq_one_iff_eq (hP_ne_c ξ)).mp hdiv1).symm
  have hP_poly : P = C (P.eval lam) :=
    polynomial_eq_of_eval_eq_circle fun ξ ↦ by simpa using hP_circle ξ
  have hQ_circle : ∀ ξ : Circle,
      Q.eval (ξ : ℂ) = (perturbedPhase μ n a lam * P.eval lam) * (ξ : ℂ) ^ n := fun ξ ↦ by
    have h1 : Q.eval (ξ : ℂ) = (ξ : ℂ) ^ n * starRingEnd ℂ (P.eval (ξ : ℂ)) := by
      dsimp only [P, Q]
      rw [opucPerturbedPhi_eq_circleStar]
      exact Polynomial.eval_circleStar_circle n (Polynomial.degree_opucPerturbedPhiStar_le μ n a) ξ
    rw [h1, hP_circle ξ, perturbedPhase_def]
    dsimp only [P] at hPlam_ne ⊢; field_simp [hPlam_ne]
  have hQ_poly : Q = C (perturbedPhase μ n a lam * P.eval lam) * X ^ n :=
    polynomial_eq_of_eval_eq_circle fun ξ ↦ by simpa using hQ_circle ξ
  have hchord_m : ‖((zeta * Circle.exp (-θ₀) : Circle) : ℂ) - (zeta : ℂ)‖ = 1 - r := by
    simpa [neg_one_mul] using hchord (-1) (Or.inr rfl)
  have hchord_p : ‖((zeta * Circle.exp θ₀ : Circle) : ℂ) - (zeta : ℂ)‖ = 1 - r := by
    simpa [one_mul] using hchord 1 (Or.inl rfl)
  refine ⟨hθ₀_Ioo, ⟨hchord_m.ge, by linarith⟩, ⟨hchord_p.ge, by linarith⟩, fun z ↦ ?_⟩
  have hPz : P.eval z = P.eval lam := by simpa [eval_C] using congrArg (Polynomial.eval z) hP_poly
  have hQz : Q.eval z = (perturbedPhase μ n a lam * P.eval lam) * z ^ n := by
    simpa [eval_mul, eval_C, eval_pow, eval_X] using congrArg (Polynomial.eval z) hQ_poly
  refine ⟨hPz, hPz ▸ hPlam_ne, ?_⟩
  rw [perturbedBlaschke_def]
  change Q.eval z / P.eval z = perturbedPhase μ n a lam * z ^ n
  rw [hPz, hQz]; dsimp only [P] at hPlam_ne ⊢; field_simp [hPlam_ne]

private lemma contour_gammaStar_point_bound {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {lam z w : ℂ}
    (hlam : ‖lam‖ < 1) {A C₁ eta : ℝ} (hA : 1 ≤ A) (hC₁ : 0 < C₁)
    (hC₁_sqrt_le : C₁ * Real.sqrt eta ≤ (1 / 16) * Real.exp (-(3 * A)))
    (hw_ne : w ≠ 0) (hw_lt : ‖w‖ < 1) (hz_ne : z ≠ 0) (hz_ref : z = circleReflect w)
    (hwn_ge : Real.exp (-(3 / 2) * A) ≤ ‖w ^ n‖)
    (hw_pbd : ‖(opucPerturbedPhiStar μ n (perturbedWallParam μ n lam)).eval lam /
        (opucPerturbedPhiStar μ n (perturbedWallParam μ n lam)).eval w - 1‖ ≤
      C₁ * Real.sqrt eta)
    (hw_bbd : ‖perturbedBlaschke μ n (perturbedWallParam μ n lam) w -
        perturbedPhase μ n (perturbedWallParam μ n lam) lam * w ^ n‖ ≤
      C₁ * Real.sqrt eta) :
    let a := perturbedWallParam μ n lam
    (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤
        4 * C₁ * Real.exp (3 * A) * Real.sqrt eta ∧
      ‖(opucPerturbedPhiStar μ n a).eval lam / (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
        4 * C₁ * Real.exp ((3 / 2) * A) * Real.sqrt eta ∧
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤ 1 / 8 ∧
      ‖(opucPerturbedPhiStar μ n a).eval lam /
          (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤ 1 / 4 := by
  intro a
  let P := opucPerturbedPhiStar μ n a
  let Q := opucPerturbedPhi μ n a
  have ha : ‖a‖ < 1 := norm_perturbedWallParam_lt_one hsupp n hlam
  have hPw_ne : P.eval w ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hw_lt.le
  have hPlam_ne : P.eval lam ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hlam.le
  have hexp_3_le_32 : Real.exp (-(3 * A)) ≤ Real.exp (-(3 / 2) * A) :=
    Real.exp_le_exp.mpr (by linarith [hA])
  have hexp_32_le_1 : Real.exp (-(3 / 2) * A) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr (by linarith [hA] : -(3 / 2) * A ≤ 0)
  have h1_le_exp32 : 1 ≤ Real.exp ((3 / 2) * A) := by
    simpa using Real.one_le_exp (by linarith [hA] : 0 ≤ (3 / 2) * A)
  have hα_norm : ‖perturbedPhase μ n a lam‖ = 1 := by
    rw [perturbedPhase_def, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hPlam_ne)]
  have hbw_ge : Real.exp (-(3 / 2) * A) / 2 ≤ ‖perturbedBlaschke μ n a w‖ := by
    have htri := norm_sub_norm_le (perturbedPhase μ n a lam * w ^ n) (perturbedBlaschke μ n a w)
    rw [norm_sub_rev, norm_mul, hα_norm, one_mul] at htri
    have h1 : C₁ * Real.sqrt eta ≤ Real.exp (-(3 / 2) * A) / 2 :=
      hC₁_sqrt_le.trans (by linarith [hexp_3_le_32, Real.exp_pos (-(3 * A))])
    linarith [hw_bbd]
  have hbw_ne : perturbedBlaschke μ n a w ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (div_pos (Real.exp_pos _) two_pos) hbw_ge).ne'
  have hQw_ne : Q.eval w ≠ 0 := fun h0 ↦
    hbw_ne (by rw [perturbedBlaschke_def]; change Q.eval w / P.eval w = 0; rw [h0, zero_div])
  have hPz_eq : P.eval z = z ^ n * starRingEnd ℂ (Q.eval w) :=
    hz_ref ▸ opucPerturbedPhiStar_reflect_eval μ n a hw_ne
  have hQz_eq : Q.eval z = z ^ n * starRingEnd ℂ (P.eval w) :=
    hz_ref ▸ opucPerturbedPhi_reflect_eval μ n a hw_ne
  have hconj_ne : ∀ c : ℂ, c ≠ 0 → starRingEnd ℂ c ≠ 0 := fun c hc ↦
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hc
  have hPz_ne : P.eval z ≠ 0 := by
    rw [hPz_eq]; exact mul_ne_zero (pow_ne_zero n hz_ne) (hconj_ne _ hQw_ne)
  have hzn_conj : z ^ n = (starRingEnd ℂ (w ^ n))⁻¹ := by
    rw [hz_ref, circleReflect_def, inv_pow, ← map_pow]
  have hbz_eq : perturbedBlaschke μ n a z = starRingEnd ℂ ((perturbedBlaschke μ n a w)⁻¹) := by
    rw [perturbedBlaschke_def, perturbedBlaschke_def]
    change Q.eval z / P.eval z = starRingEnd ℂ ((Q.eval w / P.eval w)⁻¹)
    rw [hQz_eq, hPz_eq, inv_div, map_div₀]
    field_simp [pow_ne_zero n hz_ne, hconj_ne _ hQw_ne]
  have hα_conj : perturbedPhase μ n a lam = (starRingEnd ℂ (perturbedPhase μ n a lam))⁻¹ := by
    rw [perturbedPhase_def, map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply, inv_div]
  have hαzn_eq : perturbedPhase μ n a lam * z ^ n =
      starRingEnd ℂ ((perturbedPhase μ n a lam * w ^ n)⁻¹) := by
    conv_lhs => rw [hα_conj, hzn_conj]
    rw [← mul_inv, ← map_mul, ← map_inv₀]
  have hb_diff_eq : perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n =
      starRingEnd ℂ ((perturbedPhase μ n a lam * w ^ n - perturbedBlaschke μ n a w) /
        (perturbedBlaschke μ n a w * (perturbedPhase μ n a lam * w ^ n))) := by
    rw [hbz_eq, hαzn_eq, ← map_sub]
    congr 1
    have hα_ne : perturbedPhase μ n a lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm]; norm_num)
    field_simp [hbw_ne, hα_ne, pow_ne_zero n hw_ne]
  have hb_bd : ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤
      2 * C₁ * Real.exp (3 * A) * Real.sqrt eta := by
    rw [hb_diff_eq, Complex.norm_conj, norm_div, norm_sub_rev, norm_mul, norm_mul, hα_norm, one_mul]
    have hden_ge : Real.exp (-(3 * A)) / 2 ≤ ‖perturbedBlaschke μ n a w‖ * ‖w ^ n‖ := by
      rw [show Real.exp (-(3 * A)) / 2 = Real.exp (-(3 / 2) * A) / 2 * Real.exp (-(3 / 2) * A) by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring]
      exact mul_le_mul hbw_ge hwn_ge (Real.exp_pos _).le (norm_nonneg _)
    exact (div_le_div₀ (by positivity) hw_bbd (by positivity) hden_ge).trans_eq
      (by rw [Real.exp_neg]; field_simp)
  have hP_ratio_eq : P.eval lam / P.eval z =
      starRingEnd ℂ ((P.eval lam / P.eval w) *
        (perturbedPhase μ n a lam * w ^ n / perturbedBlaschke μ n a w)) := by
    rw [hPz_eq, hzn_conj, perturbedBlaschke_def, perturbedPhase_def]
    simp only [map_mul, map_div₀, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [inv_mul_eq_div, div_div_eq_mul_div]
    have h4 : (starRingEnd ℂ w) ^ n ≠ 0 := by rw [← map_pow]; exact hconj_ne _ (pow_ne_zero n hw_ne)
    dsimp only [P, Q] at hPlam_ne hPw_ne hQw_ne ⊢
    field_simp [hPlam_ne, hPw_ne, hQw_ne, hconj_ne _ hPlam_ne, hconj_ne _ hPw_ne,
      hconj_ne _ hQw_ne, h4]
  let u : ℂ := P.eval lam / P.eval w
  let v : ℂ := perturbedPhase μ n a lam * w ^ n / perturbedBlaschke μ n a w
  have hu_le : ‖u‖ ≤ 3 / 2 := by
    have htri := norm_sub_le (u - 1) (-1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at htri
    linarith [hw_pbd, hC₁_sqrt_le, hexp_3_le_32, hexp_32_le_1]
  have hv_sub : ‖v - 1‖ ≤ 2 * C₁ * Real.exp ((3 / 2) * A) * Real.sqrt eta := by
    rw [show v - 1 = (perturbedPhase μ n a lam * w ^ n - perturbedBlaschke μ n a w) /
      perturbedBlaschke μ n a w by dsimp [v]; field_simp [hbw_ne], norm_div, norm_sub_rev]
    exact (div_le_div₀ (by positivity) hw_bbd (by positivity) hbw_ge).trans_eq
      (by rw [show -(3 / 2) * A = -((3 / 2) * A) by ring, Real.exp_neg]; field_simp)
  have hP_bd : ‖P.eval lam / P.eval z - 1‖ ≤ 4 * C₁ * Real.exp ((3 / 2) * A) * Real.sqrt eta := by
    rw [hP_ratio_eq, show (1 : ℂ) = starRingEnd ℂ 1 from (map_one _).symm, ← map_sub,
      Complex.norm_conj]
    change ‖u * v - 1‖ ≤ _
    rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
    calc
      ‖u * (v - 1) + (u - 1)‖ ≤ ‖u‖ * ‖v - 1‖ + ‖u - 1‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (3 / 2) * (2 * C₁ * Real.exp ((3 / 2) * A) * Real.sqrt eta) + C₁ * Real.sqrt eta :=
            add_le_add (mul_le_mul hu_le hv_sub (norm_nonneg _) (by norm_num)) hw_pbd
      _ = (3 * Real.exp ((3 / 2) * A) + 1) * C₁ * Real.sqrt eta := by ring
      _ ≤ (4 * Real.exp ((3 / 2) * A)) * C₁ * Real.sqrt eta := by gcongr; linarith [h1_le_exp32]
      _ = 4 * C₁ * Real.exp ((3 / 2) * A) * Real.sqrt eta := by ring
  refine ⟨hPz_ne, hb_bd.trans (mul_le_mul_of_nonneg_right (by nlinarith [hC₁, Real.exp_pos (3 * A)])
    (Real.sqrt_nonneg eta)), hP_bd, ?_, ?_⟩
  · calc
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖
          ≤ 2 * Real.exp (3 * A) * (C₁ * Real.sqrt eta) := hb_bd.trans_eq (by ring)
      _ ≤ 2 * Real.exp (3 * A) * ((1 / 16) * Real.exp (-(3 * A))) :=
            mul_le_mul_of_nonneg_left hC₁_sqrt_le (by positivity)
      _ = (1 / 8) * (Real.exp (3 * A) * Real.exp (-(3 * A))) := by ring
      _ = 1 / 8 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · have hC_32 : C₁ * Real.sqrt eta ≤ (1 / 16) * Real.exp (-(3 / 2) * A) :=
      hC₁_sqrt_le.trans (mul_le_mul_of_nonneg_left hexp_3_le_32 (by norm_num))
    calc
      ‖P.eval lam / P.eval z - 1‖
          ≤ 4 * Real.exp ((3 / 2) * A) * (C₁ * Real.sqrt eta) := hP_bd.trans_eq (by ring)
      _ ≤ 4 * Real.exp ((3 / 2) * A) * ((1 / 16) * Real.exp (-(3 / 2) * A)) :=
            mul_le_mul_of_nonneg_left hC_32 (by positivity)
      _ = (1 / 4) * (Real.exp ((3 / 2) * A) * Real.exp (-(3 / 2) * A)) := by ring
      _ = 1 / 4 := by
            rw [← Real.exp_add, show (3 / 2) * A + -(3 / 2) * A = 0 by ring,
              Real.exp_zero, mul_one]

/-- Uniform contour estimates along `Γ(ξ_±, r) ∪ Γ^*(ξ_±, r)`: for every `A ≥ 1`, there exist an
absolute constant `C > 0` and a threshold `η₀ ∈ (0, 1)` depending only on `A` such that for any
probability measure `μ` with infinite support, `n : ℕ`, and `λ ∈ 𝔻` with
`1 / 2 ≤ 1 - A / n ≤ r < 1` (where `r = 2 ‖λ‖ - 1`), if
`η := exp (szegoEntropy (perturbedWallMeasure μ n (perturbedWallParam μ n λ)) λ) - 1 ≤ η₀`, then
there exist `θ_-, θ_+ ∈ (0, π / 3)` with endpoints `ξ_± = ζ * exp (±i θ_±)` in the chord-distance
band `[1 - r, (3 / 2)(1 - r)]` around `ζ = λ / ‖λ‖` such that for all
`z ∈ Γ(ξ_±, r) ∪ Γ^*(ξ_±, r)`:
* `‖b̃_n(z) - α z^n‖ ≤ C * exp (3 * A) * √η ≤ C * exp (4 * A) * √η`,
* `‖φ̃_n^*(λ) / φ̃_n^*(z) - 1‖ ≤ C * exp ((3 / 2) * A) * √η ≤ C * exp (2 * A) * √η`,
and `‖b̃_n(z) - α z^n‖ ≤ 1 / 8` and `‖φ̃_n^*(λ) / φ̃_n^*(z) - 1‖ ≤ 1 / 4`. -/
theorem contour_blaschke_and_phiStar_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 1 ≤ A → ∃ eta₀ : ℝ, 0 < eta₀ ∧ eta₀ < 1 ∧
      ∀ (μ : Measure Circle) [IsProbabilityMeasure μ], μ.support.Infinite →
        ∀ (n : ℕ) (lam : ℂ), ‖lam‖ < 1 →
          (let r : ℝ := 2 * ‖lam‖ - 1
          ∀ (hlo : 1 / 2 ≤ 1 - A / (n : ℝ)) (hle : 1 - A / (n : ℝ) ≤ r),
            let a := perturbedWallParam μ n lam
            let eta : ℝ := Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1
            eta ≤ eta₀ →
              let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
                have hpos : 0 < ‖lam‖ := by dsimp [r] at hle; linarith
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
                  div_self hpos.ne'])⟩
              ∃ θm ∈ Ioo 0 (π / 3), ∃ θp ∈ Ioo 0 (π / 3),
                let ξm : Circle := zeta * Circle.exp (-θm)
                let ξp : Circle := zeta * Circle.exp θp
                InShorterClosedArc ξm ξp zeta ∧
                (1 - r ≤ ‖(ξm : ℂ) - (zeta : ℂ)‖ ∧
                  ‖(ξm : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
                (1 - r ≤ ‖(ξp : ℂ) - (zeta : ℂ)‖ ∧
                  ‖(ξp : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
                ∀ z ∈ contourGamma ξm ξp r ∪ contourGammaStar ξm ξp r,
                  (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
                  ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤
                    C * Real.exp (3 * A) * Real.sqrt eta ∧
                  ‖(opucPerturbedPhiStar μ n a).eval lam /
                    (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
                    C * Real.exp ((3 / 2) * A) * Real.sqrt eta ∧
                  ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤ 1 / 8 ∧
                  ‖(opucPerturbedPhiStar μ n a).eval lam /
                    (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤ 1 / 4) := by
  obtain ⟨C₀, hC₀_pos, hL1⟩ := exists_arc_endpoints_norm_le_of_integral_poissonKernel_le
  let C₁ : ℝ := Real.sqrt (17 * C₀)
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (mul_pos (by norm_num) hC₀_pos)
  refine ⟨4 * C₁, mul_pos (by norm_num) hC₁_pos, fun A hA ↦ ?_⟩
  let eta₀ : ℝ := min (1 / 2) ((Real.exp (-(3 * A)) / (16 * C₁)) ^ 2)
  refine ⟨eta₀, lt_min (by norm_num) (sq_pos_of_pos (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro μ _ hsupp n lam hlam r hlo hle a eta heta_le zeta
  have hr_lt : r < 1 := by dsimp [r]; linarith
  obtain ⟨hn, hlam_lo, hr_lo⟩ := nat_pos_and_lam_norm_ge hlo hle hr_lt
  have ha : ‖a‖ < 1 := norm_perturbedWallParam_lt_one hsupp n hlam
  let ν := perturbedWallMeasure μ n a
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_perturbedWallMeasure hsupp hn ha
  have hν_sz : IsSzegoMeasure ν := isSzegoMeasure_perturbedWallMeasure hsupp hn ha
  have heta_nn : 0 ≤ eta := sub_nonneg.mpr (Real.one_le_exp (szegoEntropy_nonneg hν_sz hlam))
  let P := opucPerturbedPhiStar μ n a
  let Q := opucPerturbedPhi μ n a
  have hP_ne_closed : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0 := fun z hz ↦
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hz
  have hPlam_ne : P.eval lam ≠ 0 := hP_ne_closed lam hlam.le
  rcases eq_or_lt_of_le heta_nn with hη0 | hη_pos
  · let θ₀ : ℝ := 2 * Real.arcsin ((1 - r) / 2)
    obtain ⟨hθ₀_Ioo, hm_bd, hp_bd, hconst⟩ :=
      contour_eta_zero_case hsupp hn hlam hlam_lo hη0.symm
    have hcos_pos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ₀_Ioo.1, Real.pi_pos], by linarith [hθ₀_Ioo.2, Real.pi_pos]⟩
    have harc0 : InShorterClosedArc (zeta * Circle.exp (-θ₀)) (zeta * Circle.exp θ₀) zeta := by
      have hmid : contourMidpoint (zeta * Circle.exp (-θ₀)) (zeta * Circle.exp θ₀) = zeta := by
        rw [contourMidpoint_def, Circle.coe_mul, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp]
        have hsum : Complex.exp ((-θ₀ : ℝ) * I) + Complex.exp ((θ₀ : ℝ) * I) =
            ((2 * Real.cos θ₀ : ℝ) : ℂ) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
            Complex.sin_neg]; push_cast; ring
        rw [← mul_add, hsum, norm_mul, zeta.norm_coe, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_comm (zeta : ℂ),
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
      rw [inShorterClosedArc_def, hmid, show starRingEnd ℂ (zeta : ℂ) * (zeta : ℂ) = 1 by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, zeta.norm_coe]; simp]
      simp only [Complex.one_re, zero_le_one, Complex.one_im, abs_zero, mul_zero, mul_one, true_and]
      positivity
    refine ⟨θ₀, hθ₀_Ioo, θ₀, hθ₀_Ioo, harc0, hm_bd, hp_bd, fun z _ ↦ ?_⟩
    obtain ⟨hPz, hPne, hbz⟩ := hconst z
    exact ⟨hPne, by rw [hbz, sub_self, norm_zero]; positivity,
      by rw [hPz, div_self hPlam_ne, sub_self, norm_zero]; positivity,
      by rw [hbz, sub_self, norm_zero]; norm_num,
      by rw [hPz, div_self hPlam_ne, sub_self, norm_zero]; norm_num⟩
  have hker_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) := by
    have hnot : lam ∉ sphere (0 : ℂ) 1 := fun hm ↦ by rw [mem_sphere_zero_iff_norm] at hm; linarith
    exact (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtype_val
      fun ξ ↦ mem_sphere_zero_iff_norm.mpr ξ.norm_coe
  let g₁ : ℂ → ℂ := fun z ↦ (P.eval lam / P.eval z - 1) ^ 2
  let g₂ : ℂ → ℂ := fun z ↦ (perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n) ^ 2
  let h : Circle → ℝ := fun ξ ↦ ‖g₁ (ξ : ℂ)‖ + ‖g₂ (ξ : ℂ)‖
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 zero_ne_one.symm
  have hg₁_dc : DiffContOnCl ℂ g₁ (ball 0 1) := by
    have h1 := (diffContOnCl_div_of_ne_zero (differentiable_const (P.eval lam)) P.differentiable
      (fun z hz ↦ hP_ne_closed z (mem_closedBall_zero_iff.mp (hcl ▸ hz)))).sub
      (differentiable_const (1 : ℂ)).diffContOnCl
    exact ⟨h1.differentiableOn.pow 2, h1.continuousOn.pow 2⟩
  have hg₂_dc : DiffContOnCl ℂ g₂ (ball 0 1) := by
    have h1 := (diffContOnCl_div_of_ne_zero Q.differentiable P.differentiable
      (fun z hz ↦ hP_ne_closed z (mem_closedBall_zero_iff.mp (hcl ▸ hz)))).sub
      ((differentiable_const (perturbedPhase μ n a lam) |>.mul
        (differentiable_id.pow n)).diffContOnCl)
    exact ⟨h1.differentiableOn.pow 2, h1.continuousOn.pow 2⟩
  have hg₁_h1 : Complex.IsInUnitDiskHardyOne g₁ :=
    Complex.isInUnitDiskHardyOne_of_continuousOn_closedBall
      (by rw [Complex.closedUnitDisk_def, ← hcl]; exact hg₁_dc.continuousOn)
      (by rw [Complex.openUnitDisk_def]; exact hg₁_dc.differentiableOn)
  have hg₂_h1 : Complex.IsInUnitDiskHardyOne g₂ :=
    Complex.isInUnitDiskHardyOne_of_continuousOn_closedBall
      (by rw [Complex.closedUnitDisk_def, ← hcl]; exact hg₂_dc.continuousOn)
      (by rw [Complex.openUnitDisk_def]; exact hg₂_dc.differentiableOn)
  have hg₁_cont_c : Continuous (fun ξ : Circle ↦ ‖g₁ (ξ : ℂ)‖) :=
    (hg₁_dc.continuousOn.comp_continuous continuous_subtype_val
      (fun ξ ↦ hcl ▸ mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le)).norm
  have hg₂_cont_c : Continuous (fun ξ : Circle ↦ ‖g₂ (ξ : ℂ)‖) :=
    (hg₂_dc.continuousOn.comp_continuous continuous_subtype_val
      (fun ξ ↦ hcl ▸ mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le)).norm
  have h_int_le : ∫ ξ : Circle, h ξ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤
      17 * eta := by
    have h1 := integral_norm_sq_perturbedPhiStar_div_sub_one_mul_poissonKernel hsupp hn ha hlam
    have h2 := integral_norm_sq_perturbedBlaschke_sub_mul_poissonKernel hsupp hn ha hlam
    have hint1 : Integrable (fun ξ : Circle ↦ ‖g₁ (ξ : ℂ)‖ * poissonKernel 0 lam (ξ : ℂ))
        circleLebesgueMeasure :=
      (hg₁_cont_c.mul hker_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ξ : Circle ↦ ‖g₂ (ξ : ℂ)‖ * poissonKernel 0 lam (ξ : ℂ))
        circleLebesgueMeasure :=
      (hg₂_cont_c.mul hker_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show (fun ξ : Circle ↦ h ξ * poissonKernel 0 lam (ξ : ℂ)) =
        fun ξ : Circle ↦ ‖g₁ (ξ : ℂ)‖ * poissonKernel 0 lam (ξ : ℂ) +
          ‖g₂ (ξ : ℂ)‖ * poissonKernel 0 lam (ξ : ℂ) from by ext ξ; dsimp [h]; ring,
      integral_add hint1 hint2,
      show (fun ξ : Circle ↦ ‖g₁ (ξ : ℂ)‖ * poissonKernel 0 lam (ξ : ℂ)) = fun ξ : Circle ↦
        ‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) by ext ξ; simp [g₁],
      show (fun ξ : Circle ↦ ‖g₂ (ξ : ℂ)‖ * poissonKernel 0 lam (ξ : ℂ)) = fun ξ : Circle ↦
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 *
          poissonKernel 0 lam (ξ : ℂ) by ext ξ; simp [g₂]]
    dsimp [eta, P, a] at h1 h2 ⊢; linarith
  obtain ⟨θm, hθm, θp, hθp, hm_bd, hp_bd, hgamma⟩ :=
    hL1 h (fun ξ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      ((hg₁_cont_c.add hg₂_cont_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (17 * eta) (mul_pos (by norm_num) hη_pos) lam hlam_lo hlam h_int_le
  let ξm : Circle := zeta * Circle.exp (-θm)
  let ξp : Circle := zeta * Circle.exp θp
  have harc_mem : InShorterClosedArc ξm ξp zeta := by
    have hζ_in := (closedBall_subset_contourOmega hr_lo hr_lt
      ⟨hθm.1, by linarith [hθm.2, Real.pi_pos]⟩ ⟨hθp.1, by linarith [hθp.2, Real.pi_pos]⟩
      hm_bd.1 hm_bd.2 hp_bd.1 hp_bd.2 (R_out := (23 / 25) * (1 - r)) le_rfl
      (mem_closedBall_self (by positivity))).2.2
    exact ⟨hζ_in.1.le, hζ_in.2.le⟩
  refine ⟨θm, hθm, θp, hθp, harc_mem, hm_bd, hp_bd, ?_⟩
  have hsq_eq : C₀ * (17 * eta) = (C₁ * Real.sqrt eta) ^ 2 := by
    dsimp [C₁]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt heta_nn]; ring
  have hγ_g₁ : ∀ z ∈ contourGamma ξm ξp r, ‖P.eval lam / P.eval z - 1‖ ≤ C₁ * Real.sqrt eta :=
    fun z hz ↦ by
      have hbd := hgamma g₁ hg₁_h1 (fun ξ ↦ le_add_of_nonneg_right (norm_nonneg _)) z hz
      dsimp [g₁] at hbd; rw [norm_pow, hsq_eq] at hbd
      nlinarith [norm_nonneg (P.eval lam / P.eval z - 1),
        mul_nonneg hC₁_pos.le (Real.sqrt_nonneg eta)]
  have hγ_g₂ : ∀ z ∈ contourGamma ξm ξp r,
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤ C₁ * Real.sqrt eta :=
    fun z hz ↦ by
      have hbd := hgamma g₂ hg₂_h1 (fun ξ ↦ le_add_of_nonneg_left (norm_nonneg _)) z hz
      dsimp [g₂] at hbd; rw [norm_pow, hsq_eq] at hbd
      nlinarith [norm_nonneg (perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n),
        mul_nonneg hC₁_pos.le (Real.sqrt_nonneg eta)]
  have hC₁_sqrt_le : C₁ * Real.sqrt eta ≤ (1 / 16) * Real.exp (-(3 * A)) := by
    have hrt := Real.sqrt_le_sqrt (heta_le.trans (min_le_right _ _))
    rw [Real.sqrt_sq (by positivity)] at hrt
    exact (mul_le_mul_of_nonneg_left hrt hC₁_pos.le).trans_eq (by field_simp [hC₁_pos.ne'])
  have hexp_3_le_1 : Real.exp (-(3 * A)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hA])
  have h1_le_exp32 : 1 ≤ Real.exp ((3 / 2) * A) := Real.one_le_exp (by linarith [hA])
  have h1_le_exp3 : 1 ≤ Real.exp (3 * A) := Real.one_le_exp (by linarith [hA])
  have hr_pow_ge : Real.exp (-(3 / 2) * A) ≤ r ^ n :=
    exp_neg_three_halves_le_pow hn (by linarith) hlo hle
  intro z hz
  rcases hz with hzγ | hzγs
  · obtain ⟨_, hz_lt⟩ := mem_ball_of_mem_contourGamma (by linarith) hr_lt hzγ
    have hb1 := hγ_g₂ z hzγ; have hp1 := hγ_g₁ z hzγ
    refine ⟨hP_ne_closed z hz_lt.le,
      hb1.trans (mul_le_mul_of_nonneg_right (by nlinarith [hC₁_pos, h1_le_exp3])
        (Real.sqrt_nonneg eta)),
      hp1.trans (mul_le_mul_of_nonneg_right (by nlinarith [hC₁_pos, h1_le_exp32])
        (Real.sqrt_nonneg eta)),
      by linarith [hb1, hC₁_sqrt_le, hexp_3_le_1], by linarith [hp1, hC₁_sqrt_le, hexp_3_le_1]⟩
  · let w : ℂ := circleReflect z
    obtain ⟨hw_ge, hw_lt⟩ := mem_ball_of_mem_contourGamma (by linarith) hr_lt hzγs
    have hz_gt : 1 < ‖z‖ := (mem_ext_of_mem_contourGammaStar (by linarith) hr_lt hzγs).1
    have hwn_ge : Real.exp (-(3 / 2) * A) ≤ ‖w ^ n‖ := by
      rw [norm_pow]; exact hr_pow_ge.trans (pow_le_pow_left₀ (by linarith) hw_ge n)
    exact contour_gammaStar_point_bound hsupp hn hlam hA hC₁_pos hC₁_sqrt_le
      (norm_ne_zero_iff.mp (by linarith)) hw_lt (norm_ne_zero_iff.mp (by linarith))
      (circleReflect_circleReflect z).symm hwn_ge (hγ_g₁ w hzγs) (hγ_g₂ w hzγs)

private lemma omega_frontier_norm_le {ξm ξp : Circle} {r B : ℝ}
    (hfront : frontier (contourOmega ξm ξp r) ⊆
      (contourGamma ξm ξp r ∪ ({(ξm : ℂ), (ξp : ℂ)} : Set ℂ)) ∪ contourGammaStar ξm ξp r)
    (h_end_mem : ∀ ξ : Circle, ξ = ξm ∨ ξ = ξp →
      Filter.Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * (ξ : ℂ)) (𝓝[<] 1) (𝓝 (ξ : ℂ)))
    (h_end_ray : ∀ ξ : Circle, ξ = ξm ∨ ξ = ξp →
      ∀ᶠ ρ : ℝ in 𝓝[<] 1, (ρ : ℂ) * (ξ : ℂ) ∈ contourGamma ξm ξp r)
    {f : ℂ → ℂ}
    (h_cont_end : ∀ ξ : Circle, (ξ : ℂ) ∈ frontier (contourOmega ξm ξp r) →
      ContinuousAt (fun w : ℂ ↦ ‖f w‖) (ξ : ℂ))
    (h_on_contour : ∀ w ∈ contourGamma ξm ξp r ∪ contourGammaStar ξm ξp r, ‖f w‖ ≤ B) :
    ∀ z ∈ frontier (contourOmega ξm ξp r), ‖f z‖ ≤ B := by
  intro z hz
  rcases hfront hz with (hzγ | hzend) | hzγs
  · exact h_on_contour z (Or.inl hzγ)
  · rcases hzend with rfl | rfl
    · refine le_of_tendsto ((h_cont_end ξm hz).tendsto.comp (h_end_mem ξm (Or.inl rfl))) ?_
      filter_upwards [h_end_ray ξm (Or.inl rfl)] with ρ hρ
      exact h_on_contour _ (Or.inl hρ)
    · refine le_of_tendsto ((h_cont_end ξp hz).tendsto.comp (h_end_mem ξp (Or.inr rfl))) ?_
      filter_upwards [h_end_ray ξp (Or.inr rfl)] with ρ hρ
      exact h_on_contour _ (Or.inl hρ)
  · exact h_on_contour z (Or.inr hzγs)

/-- Uniform estimates across `closure (contourOmega ξm ξp r)` via the maximum modulus principle:
first applied to the polynomial `z ↦ φ̃_n^*(z) / φ̃_n^*(λ) - 1` to guarantee that
`opucPerturbedPhiStar μ n a` never vanishes on `closure (contourOmega ξm ξp r)`, and then to
`perturbedBlaschke μ n a z - α z^n` and `φ̃_n^*(λ) / φ̃_n^*(z) - 1`. -/
theorem omega_blaschke_and_phiStar_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 1 ≤ A → ∃ eta₀ : ℝ, 0 < eta₀ ∧ eta₀ < 1 ∧
      ∀ (μ : Measure Circle) [IsProbabilityMeasure μ], μ.support.Infinite →
        ∀ (n : ℕ) (lam : ℂ), ‖lam‖ < 1 →
          (let r : ℝ := 2 * ‖lam‖ - 1
          ∀ (hlo : 1 / 2 ≤ 1 - A / (n : ℝ)) (hle : 1 - A / (n : ℝ) ≤ r),
            let a := perturbedWallParam μ n lam
            let eta : ℝ := Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1
            eta ≤ eta₀ →
              let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
                have hpos : 0 < ‖lam‖ := by dsimp [r] at hle; linarith
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
                  div_self hpos.ne'])⟩
              ∃ θm ∈ Ioo 0 (π / 3), ∃ θp ∈ Ioo 0 (π / 3),
                let ξm : Circle := zeta * Circle.exp (-θm)
                let ξp : Circle := zeta * Circle.exp θp
                InShorterClosedArc ξm ξp zeta ∧
                (1 - r ≤ ‖(ξm : ℂ) - (zeta : ℂ)‖ ∧
                  ‖(ξm : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
                (1 - r ≤ ‖(ξp : ℂ) - (zeta : ℂ)‖ ∧
                  ‖(ξp : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
                ∀ z ∈ closure (contourOmega ξm ξp r),
                  (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
                  ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤
                    C * Real.exp (3 * A) * Real.sqrt eta ∧
                  ‖(opucPerturbedPhiStar μ n a).eval lam /
                    (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
                    C * Real.exp ((3 / 2) * A) * Real.sqrt eta ∧
                  ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤ 1 / 8 ∧
                  ‖(opucPerturbedPhiStar μ n a).eval lam /
                    (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤ 1 / 4) := by
  obtain ⟨C, hC_pos, hL18⟩ := contour_blaschke_and_phiStar_bounds
  refine ⟨C, hC_pos, fun A hA ↦ ?_⟩
  obtain ⟨eta₀, heta₀_pos, heta₀_lt, hA_bound⟩ := hL18 A hA
  refine ⟨eta₀, heta₀_pos, heta₀_lt, ?_⟩
  intro μ _ hsupp n lam hlam r hlo hle a eta heta_le zeta
  have hr_lt : r < 1 := by dsimp [r]; linarith
  obtain ⟨hn, _, hr_lo⟩ := nat_pos_and_lam_norm_ge hlo hle hr_lt
  have ha : ‖a‖ < 1 := norm_perturbedWallParam_lt_one hsupp n hlam
  obtain ⟨θm, hθm, θp, hθp, harc, hm_bd, hp_bd, hcontour⟩ :=
    hA_bound μ hsupp n lam hlam hlo hle heta_le
  refine ⟨θm, hθm, θp, hθp, harc, hm_bd, hp_bd, ?_⟩
  let ξm : Circle := zeta * Circle.exp (-θm)
  let ξp : Circle := zeta * Circle.exp θp
  have hr_pos : 0 < r := by linarith
  obtain ⟨_, hdist⟩ := endpoints_contour_props hr_lo hr_lt hθm hθp hm_bd.2 hp_bd.2
  have hfront := frontier_contourOmega_subset hr_pos hdist
  have hbdd := isBounded_contourOmega ξm ξp r
  let P := opucPerturbedPhiStar μ n a
  let Q := opucPerturbedPhi μ n a
  have hPlam_ne : P.eval lam ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hlam.le
  have h_end_mem : ∀ (ξ : Circle), ξ = ξm ∨ ξ = ξp →
      Filter.Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * (ξ : ℂ)) (𝓝[<] 1) (𝓝 (ξ : ℂ)) := fun ξ _ ↦ by
    have hc : Continuous (fun ρ : ℝ ↦ (ρ : ℂ) * (ξ : ℂ)) :=
      Complex.continuous_ofReal.mul continuous_const
    have h1 := hc.tendsto 1
    rw [Complex.ofReal_one, one_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h_end_ray : ∀ (ξ : Circle), ξ = ξm ∨ ξ = ξp →
      ∀ᶠ ρ : ℝ in 𝓝[<] 1, (ρ : ℂ) * (ξ : ℂ) ∈ contourGamma ξm ξp r := fun ξ hξ ↦ by
    filter_upwards [Ico_mem_nhdsLT hr_lt] with ρ hρ
    left; rcases hξ with rfl | rfl <;> [exact Or.inl ⟨ρ, hρ, rfl⟩; exact Or.inr ⟨ρ, hρ, rfl⟩]
  let f_inv : ℂ → ℂ := fun z ↦ P.eval z / P.eval lam - 1
  have hf_inv_front : ∀ z ∈ frontier (contourOmega ξm ξp r),
      ‖f_inv z‖ ≤ min (2 * C * Real.exp ((3 / 2) * A) * Real.sqrt eta) (1 / 2) := by
    refine omega_frontier_norm_le hfront h_end_mem h_end_ray
      (fun ξ _ ↦ ((P.continuous.div_const (P.eval lam)).sub continuous_const).norm.continuousAt)
      fun w hw ↦ ?_
    obtain ⟨hPw_ne, _, hPbd, _, hP14⟩ := hcontour w hw
    let u := P.eval lam / P.eval w
    have hu_ge : 3 / 4 ≤ ‖u‖ := by
      have h1 := norm_sub_norm_le 1 u; rw [norm_one, norm_sub_rev] at h1; linarith
    have hfinv_eq : f_inv w = -(u - 1) / u := by
      dsimp [f_inv, u, P, a] at hPw_ne hPlam_ne ⊢; field_simp [hPlam_ne, hPw_ne]; ring
    rw [hfinv_eq, norm_div, norm_neg]
    have h43 : (‖u‖)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_iff_one_le_mul₀' (by linarith : 0 < ‖u‖)]; linarith
    have h_le : ‖u - 1‖ / ‖u‖ ≤ 2 * ‖u - 1‖ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (h43.trans (by norm_num : (4 / 3 : ℝ) ≤ 2))
        (norm_nonneg _)).trans_eq (by ring)
    exact le_min (h_le.trans (by linarith)) (h_le.trans (by linarith))
  have hf_inv_dc : DiffContOnCl ℂ f_inv (contourOmega ξm ξp r) :=
    ((P.differentiable.div_const _).sub (differentiable_const 1)).diffContOnCl
  have hP_ne_omega : ∀ z ∈ closure (contourOmega ξm ξp r), P.eval z ≠ 0 := by
    intro z hz h0
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hf_inv_dc hf_inv_front hz
    have hhalf : ‖f_inv z‖ ≤ 1 / 2 := hle.trans (min_le_right _ _)
    dsimp [f_inv] at hhalf; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hhalf
    norm_num at hhalf
  let g₁ : ℂ → ℂ := fun z ↦ P.eval lam / P.eval z - 1
  let g₂ : ℂ → ℂ := fun z ↦ perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n
  have hg₁_dc : DiffContOnCl ℂ g₁ (contourOmega ξm ξp r) :=
    (diffContOnCl_div_of_ne_zero (differentiable_const _) P.differentiable hP_ne_omega).sub
      (differentiable_const 1).diffContOnCl
  have hg₂_dc : DiffContOnCl ℂ g₂ (contourOmega ξm ξp r) :=
    (diffContOnCl_div_of_ne_zero Q.differentiable P.differentiable hP_ne_omega).sub
      ((differentiable_const _).mul (differentiable_id.pow n)).diffContOnCl
  have hg₁_front : ∀ z ∈ frontier (contourOmega ξm ξp r),
      ‖g₁ z‖ ≤ min (C * Real.exp ((3 / 2) * A) * Real.sqrt eta) (1 / 4) :=
    omega_frontier_norm_le hfront h_end_mem h_end_ray
      (fun ξ hξ ↦ ((continuousAt_const.div P.continuous.continuousAt
        (hP_ne_omega _ (frontier_subset_closure hξ))).sub continuousAt_const).norm)
      fun w hw ↦ le_min (hcontour w hw).2.2.1 (hcontour w hw).2.2.2.2
  have hg₂_front : ∀ z ∈ frontier (contourOmega ξm ξp r),
      ‖g₂ z‖ ≤ min (C * Real.exp (3 * A) * Real.sqrt eta) (1 / 8) :=
    omega_frontier_norm_le hfront h_end_mem h_end_ray
      (fun ξ hξ ↦ ((Q.continuous.continuousAt.div P.continuous.continuousAt
        (hP_ne_omega _ (frontier_subset_closure hξ))).sub
        (continuousAt_const.mul (continuousAt_id.pow n))).norm)
      fun w hw ↦ le_min (hcontour w hw).2.1 (hcontour w hw).2.2.2.1
  intro z hz
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hg₁_dc hg₁_front hz
  have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hg₂_dc hg₂_front hz
  exact ⟨hP_ne_omega z hz, h2.trans (min_le_left _ _), h1.trans (min_le_left _ _),
    h2.trans (min_le_right _ _), h1.trans (min_le_right _ _)⟩

end Lemma6

/-! ### 3. Lemma 7: Off-Diagonal Blaschke Gram Difference Bounds -/

section Lemma7

/-- Unconditional off-diagonal Blaschke Gram bound valid for all `1 / 2 ≤ 1 - A / n ≤ r < 1`
with sharp radial denominator `(1 - r)⁻¹`: for all `z₁, z₂ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖)`,
`‖conj(b̃_n(z₁)) b̃_n(z₂) - conj(z₁)^n z₂^n‖ ≤`
`C * exp (4 * A) * √η * ‖1 - conj(z₁) z₂‖ / (1 - r)`. -/
theorem blaschke_gram_diff_le_div_one_sub :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 1 ≤ A → ∃ eta₀ : ℝ, 0 < eta₀ ∧ eta₀ < 1 ∧
      ∀ (μ : Measure Circle) [IsProbabilityMeasure μ], μ.support.Infinite →
        ∀ (n : ℕ) (lam : ℂ), ‖lam‖ < 1 →
          (let r : ℝ := 2 * ‖lam‖ - 1
          ∀ (hlo : 1 / 2 ≤ 1 - A / (n : ℝ)) (hle : 1 - A / (n : ℝ) ≤ r),
            let a := perturbedWallParam μ n lam
            let eta : ℝ := Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1
            eta ≤ eta₀ →
              let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
                have hpos : 0 < ‖lam‖ := by dsimp [r] at hle; linarith
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
                  div_self hpos.ne'])⟩
              ∀ z₁ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖),
                ∀ z₂ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖),
                  ‖starRingEnd ℂ (perturbedBlaschke μ n a z₁) * perturbedBlaschke μ n a z₂ -
                      (starRingEnd ℂ z₁) ^ n * z₂ ^ n‖ ≤
                    C * Real.exp (4 * A) * Real.sqrt eta *
                      ‖1 - starRingEnd ℂ z₁ * z₂‖ / (1 - r)) := by
  obtain ⟨C_ω, hC_pos, hΩ⟩ := omega_blaschke_and_phiStar_bounds
  refine ⟨(300 / 19 : ℝ) * C_ω, mul_pos (by norm_num) hC_pos, fun A hA ↦ ?_⟩
  obtain ⟨eta₀, heta₀_pos, heta₀_lt, hA_bound⟩ := hΩ A hA
  refine ⟨eta₀, heta₀_pos, heta₀_lt, ?_⟩
  intro μ _ hsupp n lam hlam r hlo hle a eta heta_le zeta z₁ hz₁ z₂ hz₂
  have hr_lt : r < 1 := by dsimp [r]; linarith
  obtain ⟨hn, _, hr_lo⟩ := nat_pos_and_lam_norm_ge hlo hle hr_lt
  have ha : ‖a‖ < 1 := norm_perturbedWallParam_lt_one hsupp n hlam
  obtain ⟨θm, hθm, θp, hθp, _, hm_bd, hp_bd, homega⟩ :=
    hA_bound μ hsupp n lam hlam hlo hle heta_le
  let ξm : Circle := zeta * Circle.exp (-θm)
  let ξp : Circle := zeta * Circle.exp θp
  let R_out : ℝ := (23 / 25) * (1 - r)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hR_pos : 0 < R_out := mul_pos (by norm_num) h1r_pos
  have hθm_pi2 : θm ∈ Ioo 0 (π / 2) := ⟨hθm.1, hθm.2.trans (by linarith [Real.pi_pos])⟩
  have hθp_pi2 : θp ∈ Ioo 0 (π / 2) := ⟨hθp.1, hθp.2.trans (by linarith [Real.pi_pos])⟩
  have hball_sub_omega : closedBall (zeta : ℂ) R_out ⊆ contourOmega ξm ξp r :=
    closedBall_subset_contourOmega hr_lo hr_lt hθm_pi2 hθp_pi2 hm_bd.1 hm_bd.2 hp_bd.1 hp_bd.2
      le_rfl
  have hball_sub_cl : closedBall (zeta : ℂ) R_out ⊆ closure (contourOmega ξm ξp r) :=
    hball_sub_omega.trans subset_closure
  have hhalf_le_R : 1 - ‖lam‖ ≤ R_out := by
    have h1r_eq : 1 - ‖lam‖ = (1 - r) / 2 := by dsimp [r]; ring
    dsimp [R_out]; linarith
  have hz₁_R : z₁ ∈ closedBall (zeta : ℂ) R_out := closedBall_subset_closedBall hhalf_le_R hz₁
  have hz₂_R : z₂ ∈ closedBall (zeta : ℂ) R_out := closedBall_subset_closedBall hhalf_le_R hz₂
  have hz₁_cl : z₁ ∈ closure (contourOmega ξm ξp r) := hball_sub_cl hz₁_R
  have hz₁_dist : ‖z₁ - (zeta : ℂ)‖ ≤ (1 - r) / 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz₁
    linarith [show 1 - ‖lam‖ = (1 - r) / 2 by dsimp [r]; ring]
  have hz₁_norm_ge : 3 / 4 ≤ ‖z₁‖ := by
    have htri := norm_sub_norm_le (zeta : ℂ) z₁
    rw [zeta.norm_coe, norm_sub_rev (zeta : ℂ) z₁] at htri
    linarith [hz₁_dist, hr_lo]
  have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let P := opucPerturbedPhiStar μ n a
  let Q := opucPerturbedPhi μ n a
  have hP_z₁ : P.eval z₁ ≠ 0 := (homega z₁ hz₁_cl).1
  have hP_R : ∀ z ∈ closedBall (zeta : ℂ) R_out, P.eval z ≠ 0 := fun z hz ↦
    (homega z (hball_sub_cl hz)).1
  let w₁ : ℂ := circleReflect z₁
  have hw₁_mul : starRingEnd ℂ z₁ * w₁ = 1 := by
    dsimp [w₁, circleReflect_def]
    exact mul_inv_cancel₀ ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hz₁_ne)
  let H : ℂ[X] :=
    C (starRingEnd ℂ (Q.eval z₁)) * Q -
      C ((starRingEnd ℂ z₁) ^ n * starRingEnd ℂ (P.eval z₁)) * X ^ n * P
  have hH_root : H.eval w₁ = 0 := by
    have hQw₁ : Q.eval w₁ = w₁ ^ n * starRingEnd ℂ (P.eval z₁) :=
      opucPerturbedPhi_reflect_eval μ n a hz₁_ne
    have hPw₁ : P.eval w₁ = w₁ ^ n * starRingEnd ℂ (Q.eval z₁) :=
      opucPerturbedPhiStar_reflect_eval μ n a hz₁_ne
    have hpow_1 : (starRingEnd ℂ z₁) ^ n * w₁ ^ n = 1 := by
      rw [← mul_pow, hw₁_mul, one_pow]
    dsimp only [H, P, Q]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [hQw₁, hPw₁]
    linear_combination -starRingEnd ℂ (P.eval z₁) * (w₁ ^ n * starRingEnd ℂ (Q.eval z₁)) * hpow_1
  obtain ⟨R_poly, hR_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hH_root
  let G_poly : ℂ[X] := C (-w₁) * R_poly
  have hH_fact : H = (1 - C (starRingEnd ℂ z₁) * X) * G_poly := by
    have hlin : (1 - C (starRingEnd ℂ z₁) * X) * C (-w₁) = X - C w₁ := by
      rw [sub_mul, one_mul, mul_assoc, mul_comm X (C (-w₁)), ← mul_assoc, ← C_mul,
        mul_neg, hw₁_mul]
      simp; ring
    dsimp [G_poly]
    rw [← mul_assoc, hlin, ← hR_eq]
  let F : ℂ → ℂ := fun z ↦ G_poly.eval z / (starRingEnd ℂ (P.eval z₁) * P.eval z)
  have hcl_ball : closure (ball (zeta : ℂ) R_out) = closedBall (zeta : ℂ) R_out :=
    closure_ball (zeta : ℂ) hR_pos.ne'
  have hF_dc : DiffContOnCl ℂ F (ball (zeta : ℂ) R_out) := by
    refine diffContOnCl_div_of_ne_zero G_poly.differentiable
      ((differentiable_const _).mul P.differentiable) fun z hz ↦ ?_
    exact mul_ne_zero ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hP_z₁)
      (hP_R z (hcl_ball ▸ hz))
  have hF_id : ∀ z ∈ closedBall (zeta : ℂ) R_out,
      (1 - starRingEnd ℂ z₁ * z) * F z =
        starRingEnd ℂ (perturbedBlaschke μ n a z₁) * perturbedBlaschke μ n a z -
          (starRingEnd ℂ z₁) ^ n * z ^ n := fun z hz ↦ by
    have hPz : P.eval z ≠ 0 := hP_R z hz
    have hPz₁_c : starRingEnd ℂ (P.eval z₁) ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hP_z₁
    have hev := congrArg (Polynomial.eval z) hH_fact
    simp only [H, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hev
    rw [show F z = G_poly.eval z / (starRingEnd ℂ (P.eval z₁) * P.eval z) from rfl,
      mul_div_assoc', ← hev, perturbedBlaschke_def, perturbedBlaschke_def, map_div₀]
    dsimp only [P, Q] at hP_z₁ hPz hPz₁_c ⊢
    field_simp [hPz₁_c, hPz]
  have hw₁_dist : ‖w₁ - (zeta : ℂ)‖ ≤ (2 / 3 : ℝ) * (1 - r) := by
    have hid : starRingEnd ℂ z₁ * (w₁ - (zeta : ℂ)) =
        starRingEnd ℂ ((zeta : ℂ) - z₁) * (zeta : ℂ) := by
      have hzz : starRingEnd ℂ (zeta : ℂ) * (zeta : ℂ) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, zeta.norm_coe]
        simp
      rw [mul_sub, hw₁_mul, map_sub, sub_mul, ← hzz]
    have hnorm := congrArg norm hid
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, zeta.norm_coe, mul_one,
      norm_sub_rev (zeta : ℂ) z₁] at hnorm
    have hmul : (3 / 4 : ℝ) * ‖w₁ - (zeta : ℂ)‖ ≤ (1 - r) / 2 := by
      calc
        (3 / 4 : ℝ) * ‖w₁ - (zeta : ℂ)‖ ≤ ‖z₁‖ * ‖w₁ - (zeta : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hz₁_norm_ge (norm_nonneg _)
        _ = ‖z₁ - (zeta : ℂ)‖ := hnorm
        _ ≤ (1 - r) / 2 := hz₁_dist
    linarith
  have hden_sphere : ∀ z ∈ sphere (zeta : ℂ) R_out,
      (19 / 100 : ℝ) * (1 - r) ≤ ‖1 - starRingEnd ℂ z₁ * z‖ := fun z hz ↦ by
    rw [mem_sphere_iff_norm] at hz
    have hzw : (19 / 75 : ℝ) * (1 - r) ≤ ‖w₁ - z‖ := by
      have htri := norm_sub_norm_le (z - (zeta : ℂ)) (w₁ - (zeta : ℂ))
      rw [show (z - (zeta : ℂ)) - (w₁ - (zeta : ℂ)) = z - w₁ by ring, norm_sub_rev z w₁] at htri
      dsimp [R_out] at hz
      linarith [hw₁_dist]
    have hfac : 1 - starRingEnd ℂ z₁ * z = starRingEnd ℂ z₁ * (w₁ - z) := by
      rw [mul_sub, hw₁_mul]
    rw [hfac, norm_mul, Complex.norm_conj]
    calc
      (19 / 100 : ℝ) * (1 - r) = (3 / 4 : ℝ) * ((19 / 75 : ℝ) * (1 - r)) := by ring
      _ ≤ ‖z₁‖ * ‖w₁ - z‖ := mul_le_mul hz₁_norm_ge hzw (by positivity) (norm_nonneg _)
  have hα_norm : ‖perturbedPhase μ n a lam‖ = 1 := by
    have hPlam_ne : P.eval lam ≠ 0 :=
      Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hlam.le
    rw [perturbedPhase_def, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hPlam_ne)]
  have hα_conj_mul : starRingEnd ℂ (perturbedPhase μ n a lam) * perturbedPhase μ n a lam = 1 := by
    have h1 : starRingEnd ℂ (perturbedPhase μ n a lam) * perturbedPhase μ n a lam =
        ((‖perturbedPhase μ n a lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, hα_norm]; simp
  have hpow_le_exp : ∀ z ∈ closedBall (zeta : ℂ) R_out, ‖z ^ n‖ ≤ Real.exp A := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ 1 + A / (n : ℝ) := by
      have htri := norm_add_le (zeta : ℂ) (z - (zeta : ℂ))
      rw [add_sub_cancel, zeta.norm_coe] at htri
      have hR_le_An : R_out ≤ A / (n : ℝ) := by
        have : 1 - r ≤ A / (n : ℝ) := by linarith
        dsimp [R_out]; linarith
      linarith
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz_norm n).trans
      (pow_one_add_div_le_exp n (by linarith [hA]))
  have hF_front : ∀ z ∈ frontier (ball (zeta : ℂ) R_out),
      ‖F z‖ ≤ (300 / 19 : ℝ) * C_ω * Real.exp (4 * A) * Real.sqrt eta / (1 - r) := fun z hz ↦ by
    have hz_sph : z ∈ sphere (zeta : ℂ) R_out := frontier_ball_subset_sphere hz
    have hz_R : z ∈ closedBall (zeta : ℂ) R_out := sphere_subset_closedBall hz_sph
    have hz_cl : z ∈ closure (contourOmega ξm ξp r) := hball_sub_cl hz_R
    have hden_ge := hden_sphere z hz_sph
    have hden_pos : 0 < ‖1 - starRingEnd ℂ z₁ * z‖ := lt_of_lt_of_le (by positivity) hden_ge
    let α := perturbedPhase μ n a lam
    let b₁ := perturbedBlaschke μ n a z₁
    let b₂ := perturbedBlaschke μ n a z
    have hid : starRingEnd ℂ b₁ * b₂ - (starRingEnd ℂ z₁) ^ n * z ^ n =
        starRingEnd ℂ (b₁ - α * z₁ ^ n) * (b₂ - α * z ^ n) +
          starRingEnd ℂ (α * z₁ ^ n) * (b₂ - α * z ^ n) +
          starRingEnd ℂ (b₁ - α * z₁ ^ n) * (α * z ^ n) := by
      have hα_pow : starRingEnd ℂ (α * z₁ ^ n) * (α * z ^ n) = (starRingEnd ℂ z₁) ^ n * z ^ n := by
        rw [map_mul, map_pow]
        linear_combination (starRingEnd ℂ z₁) ^ n * z ^ n * hα_conj_mul
      rw [← hα_pow]
      simp only [map_sub]
      ring
    have hb₁_bd := (homega z₁ hz₁_cl).2.1
    have hb₁_18 := (homega z₁ hz₁_cl).2.2.2.1
    have hb₂_bd := (homega z hz_cl).2.1
    have hz₁_exp := hpow_le_exp z₁ hz₁_R
    have hz_exp := hpow_le_exp z hz_R
    have h1_le_expA : 1 ≤ Real.exp A := by simpa using Real.one_le_exp (by linarith [hA] : 0 ≤ A)
    have hnum_le : ‖starRingEnd ℂ b₁ * b₂ - (starRingEnd ℂ z₁) ^ n * z ^ n‖ ≤
        3 * C_ω * Real.exp (4 * A) * Real.sqrt eta := by
      have ht1 : ‖starRingEnd ℂ (b₁ - α * z₁ ^ n) * (b₂ - α * z ^ n)‖ ≤
          (1 / 8) * (C_ω * Real.exp (3 * A) * Real.sqrt eta) := by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul hb₁_18 hb₂_bd (norm_nonneg _) (by norm_num)
      have ht2 : ‖starRingEnd ℂ (α * z₁ ^ n) * (b₂ - α * z ^ n)‖ ≤
          Real.exp A * (C_ω * Real.exp (3 * A) * Real.sqrt eta) := by
        rw [norm_mul, Complex.norm_conj, norm_mul, hα_norm, one_mul]
        exact mul_le_mul hz₁_exp hb₂_bd (norm_nonneg _) (Real.exp_pos A).le
      have ht3 : ‖starRingEnd ℂ (b₁ - α * z₁ ^ n) * (α * z ^ n)‖ ≤
          (C_ω * Real.exp (3 * A) * Real.sqrt eta) * Real.exp A := by
        rw [norm_mul, Complex.norm_conj, norm_mul, hα_norm, one_mul]
        exact mul_le_mul hb₁_bd hz_exp (norm_nonneg _) (by positivity)
      have hexp4 : Real.exp A * Real.exp (3 * A) = Real.exp (4 * A) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hid]
      calc
        ‖starRingEnd ℂ (b₁ - α * z₁ ^ n) * (b₂ - α * z ^ n) +
              starRingEnd ℂ (α * z₁ ^ n) * (b₂ - α * z ^ n) +
              starRingEnd ℂ (b₁ - α * z₁ ^ n) * (α * z ^ n)‖
            ≤ ‖starRingEnd ℂ (b₁ - α * z₁ ^ n) * (b₂ - α * z ^ n)‖ +
                ‖starRingEnd ℂ (α * z₁ ^ n) * (b₂ - α * z ^ n)‖ +
                ‖starRingEnd ℂ (b₁ - α * z₁ ^ n) * (α * z ^ n)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (1 / 8 + 2 * Real.exp A) * (C_ω * Real.exp (3 * A) * Real.sqrt eta) := by
              linarith [ht1, ht2, ht3]
        _ ≤ 3 * Real.exp A * (C_ω * Real.exp (3 * A) * Real.sqrt eta) :=
              mul_le_mul_of_nonneg_right (by linarith [h1_le_expA]) (by positivity)
        _ = 3 * C_ω * Real.exp (4 * A) * Real.sqrt eta := by rw [← hexp4]; ring
    have hF_eq : ‖F z‖ = ‖starRingEnd ℂ b₁ * b₂ - (starRingEnd ℂ z₁) ^ n * z ^ n‖ /
        ‖1 - starRingEnd ℂ z₁ * z‖ := by
      have hidz := congrArg norm (hF_id z hz_R); rw [norm_mul] at hidz
      exact (eq_div_iff hden_pos.ne').mpr (by linarith [hidz])
    rw [hF_eq]
    exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq
      (by field_simp [h1r_pos.ne']; ring)
  have hF_z₂ := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball)
    hF_dc hF_front (hcl_ball ▸ hz₂_R)
  have hid2 := congrArg norm (hF_id z₂ hz₂_R); rw [norm_mul] at hid2
  rw [← hid2, mul_comm]
  calc
    ‖F z₂‖ * ‖1 - starRingEnd ℂ z₁ * z₂‖
        ≤ ((300 / 19 : ℝ) * C_ω * Real.exp (4 * A) * Real.sqrt eta / (1 - r)) *
            ‖1 - starRingEnd ℂ z₁ * z₂‖ := mul_le_mul_of_nonneg_right hF_z₂ (norm_nonneg _)
    _ = (300 / 19 : ℝ) * C_ω * Real.exp (4 * A) * Real.sqrt eta *
          ‖1 - starRingEnd ℂ z₁ * z₂‖ / (1 - r) := by ring

/-- Off-diagonal Blaschke Gram bound at `1 / n` scale: under the lower bound `c₀ / n ≤ 1 - r`
(`0 < c₀`), `blaschke_gram_diff_le_div_one_sub` yields the linear-in-`n` estimate
`‖conj(b̃_n(z₁)) b̃_n(z₂) - conj(z₁)^n z₂^n‖ ≤ (C / c₀) * exp (4 * A) * √η * ‖1 - conj(z₁) z₂‖ * n`
for all `z₁, z₂ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖)`. -/
theorem blaschke_gram_diff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 1 ≤ A → ∃ eta₀ : ℝ, 0 < eta₀ ∧ eta₀ < 1 ∧
      ∀ (μ : Measure Circle) [IsProbabilityMeasure μ], μ.support.Infinite →
        ∀ (n : ℕ) (lam : ℂ), ‖lam‖ < 1 →
          (let r : ℝ := 2 * ‖lam‖ - 1
          ∀ (c₀ : ℝ), 0 < c₀ → c₀ / (n : ℝ) ≤ 1 - r →
            ∀ (hlo : 1 / 2 ≤ 1 - A / (n : ℝ)) (hle : 1 - A / (n : ℝ) ≤ r),
              let a := perturbedWallParam μ n lam
              let eta : ℝ := Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1
              eta ≤ eta₀ →
                let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
                  have hpos : 0 < ‖lam‖ := by dsimp [r] at hle; linarith
                  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
                    div_self hpos.ne'])⟩
                ∀ z₁ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖),
                  ∀ z₂ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖),
                    ‖starRingEnd ℂ (perturbedBlaschke μ n a z₁) * perturbedBlaschke μ n a z₂ -
                        (starRingEnd ℂ z₁) ^ n * z₂ ^ n‖ ≤
                      (C / c₀) * Real.exp (4 * A) * Real.sqrt eta *
                        ‖1 - starRingEnd ℂ z₁ * z₂‖ * (n : ℝ)) := by
  obtain ⟨C, hC_pos, h_div⟩ := blaschke_gram_diff_le_div_one_sub
  refine ⟨C, hC_pos, fun A hA ↦ ?_⟩
  obtain ⟨eta₀, heta₀_pos, heta₀_lt, hA_bound⟩ := h_div A hA
  refine ⟨eta₀, heta₀_pos, heta₀_lt, ?_⟩
  intro μ _ hsupp n lam hlam r c₀ hc₀ hc_lb hlo hle a eta heta_le zeta z₁ hz₁ z₂ hz₂
  have hr_lt : r < 1 := by dsimp [r]; linarith
  obtain ⟨hn, _, _⟩ := nat_pos_and_lam_norm_ge hlo hle hr_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_inv_le : (1 - r)⁻¹ ≤ (n : ℝ) / c₀ := by
    rw [inv_le_iff_one_le_mul₀' (sub_pos.mpr hr_lt)]
    exact (by field_simp [hc₀.ne', hn_pos.ne'] :
      (1 : ℝ) = (c₀ / (n : ℝ)) * ((n : ℝ) / c₀)).trans_le
      (mul_le_mul_of_nonneg_right hc_lb (by positivity))
  have hbd := hA_bound μ hsupp n lam hlam hlo hle heta_le z₁ hz₁ z₂ hz₂
  rw [div_eq_mul_inv] at hbd
  exact (hbd.trans (mul_le_mul_of_nonneg_left h_inv_le (by positivity))).trans_eq (by ring)

end Lemma7

/-! ### 4. Section 2 Erratum Counterexample and Joint Non-Vacuity Witness -/

section ErratumAndNonvacuity

private lemma circle_poisson_density_eq {w : ℂ} {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2 = poissonKernel 0 (starRingEnd ℂ w) ξ := by
  rw [mem_sphere_zero_iff_norm] at hξ
  have h1 : ‖1 - w * ξ‖ = ‖ξ - starRingEnd ℂ w‖ := by
    rw [← Complex.norm_conj (1 - w * ξ), ← one_mul ‖starRingEnd ℂ (1 - w * ξ)‖, ← hξ, ← norm_mul,
      map_sub, map_one, map_mul, mul_sub, mul_one, mul_left_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hξ]
    simp
  rw [poissonKernel_def, sub_zero, sub_zero, hξ, one_pow, Complex.norm_conj, h1]

private lemma herglotzTransform_poissonKernelCircleMeasure {w z : ℂ}
    (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    (poissonKernelCircleMeasure w).herglotzTransform z = (1 + w * z) / (1 - w * z) := by
  have := isProbabilityMeasure_poissonKernelCircleMeasure hw
  have : IsFiniteMeasure (poissonKernelCircleMeasure w) := inferInstance
  have hcongr_c : ∀ ξ : Circle, ((ξ : ℂ) + z) / ((ξ : ℂ) - z) =
      starRingEnd ℂ ((1 + starRingEnd ℂ z * (ξ : ℂ)) /
        (1 - starRingEnd ℂ z * (ξ : ℂ))) := fun ξ ↦ by
    have hξ : (ξ : ℂ) * starRingEnd ℂ (ξ : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ξ.norm_coe]; simp
    have hd2 : (ξ : ℂ) - z ≠ 0 := fun h0 ↦ by
      have := congrArg norm (sub_eq_zero.mp h0); rw [ξ.norm_coe] at this; linarith
    have hden : 1 - z * starRingEnd ℂ (ξ : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg norm (sub_eq_zero.mp h0).symm
      rw [norm_mul, Complex.norm_conj, ξ.norm_coe, mul_one, norm_one] at this; linarith
    simp only [map_div₀, map_add, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    rw [div_eq_div_iff hd2 hden]
    linear_combination -(2 * z) * hξ
  have hdiff : DiffContOnCl ℂ
      (fun u : ℂ ↦ (1 + starRingEnd ℂ z * u) / (1 - starRingEnd ℂ z * u)) (ball 0 1) := by
    refine diffContOnCl_div_of_ne_zero
      ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))
      ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id))
      fun u hu h0 ↦ ?_
    rw [closure_ball (0 : ℂ) zero_ne_one.symm, mem_closedBall_zero_iff] at hu
    have h1 : ‖starRingEnd ℂ z * u‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    have h2 : ‖starRingEnd ℂ z * u‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans_lt hz
    linarith
  have hcont : Continuous (fun θ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * circleMap 0 1 θ‖ ^ 2) := by
    refine continuous_const.div (((continuous_const.sub (continuous_const.mul
      (continuous_circleMap 0 1))).norm).pow 2) fun θ ↦ pow_ne_zero 2 ?_
    have hle : 1 - ‖w‖ ≤ ‖1 - w * circleMap 0 1 θ‖ := by
      simpa [norm_mul, norm_circleMap_zero] using norm_sub_norm_le (1 : ℂ) (w * circleMap 0 1 θ)
    linarith
  have hnn : ∀ ξ ∈ sphere (0 : ℂ) 1, 0 ≤ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2 := fun ξ hξ ↦ by
    have := norm_sub_norm_le (1 : ℂ) (w * ξ)
    rw [norm_one, norm_mul, mem_sphere_zero_iff_norm.mp hξ, mul_one] at this
    exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
  have havg : Set.EqOn
      (fun ξ : ℂ ↦ ((1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) •
        ((1 + starRingEnd ℂ z * ξ) / (1 - starRingEnd ℂ z * ξ)))
      (poissonKernel 0 (starRingEnd ℂ w) •
        fun ξ : ℂ ↦ (1 + starRingEnd ℂ z * ξ) / (1 - starRingEnd ℂ z * ξ))
      (sphere (0 : ℂ) |1|) := fun ξ hξ ↦ by
    rw [abs_one] at hξ; dsimp only; rw [circle_poisson_density_eq hξ]; rfl
  have h_eq : (∫ ξ : Circle, ((ξ : ℂ) + z) / ((ξ : ℂ) - z) ∂poissonKernelCircleMeasure w) =
      starRingEnd ℂ (∫ ξ : Circle,
        ((1 + starRingEnd ℂ z * (ξ : ℂ)) / (1 - starRingEnd ℂ z * (ξ : ℂ)))
        ∂TauCeti.circleDensityMeasure fun ξ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) := by
    rw [← integral_conj, poissonKernelCircleMeasure_def]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ hcongr_c ξ)
  have h_int : (∫ ξ : Circle,
      ((1 + starRingEnd ℂ z * (ξ : ℂ)) / (1 - starRingEnd ℂ z * (ξ : ℂ)))
      ∂TauCeti.circleDensityMeasure fun ξ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) =
      Real.circleAverage (fun ξ : ℂ ↦ ((1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) •
        ((1 + starRingEnd ℂ z * ξ) / (1 - starRingEnd ℂ z * ξ))) 0 1 :=
    TauCeti.integral_circleDensityMeasure hcont.aestronglyMeasurable hnn
      (fun u : ℂ ↦ (1 + starRingEnd ℂ z * u) / (1 - starRingEnd ℂ z * u))
  rw [Measure.herglotzTransform_def, h_eq, h_int, Real.circleAverage_congr_sphere havg,
    hdiff.circleAverage_poissonKernel_smul (by simpa [mem_ball_zero_iff] using hw)]
  simp only [map_div₀, map_add, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm z w]

private lemma schurAlpha_poissonKernelCircleMeasure_eq_zero {w : ℂ} (hw : ‖w‖ < 1) :
    ∀ (m : ℕ), 1 ≤ m → ∀ z : ℂ, ‖z‖ < 1 →
      schurAlpha (poissonKernelCircleMeasure w) m z = 0 := by
  let μ := poissonKernelCircleMeasure w
  have : IsProbabilityMeasure μ := isProbabilityMeasure_poissonKernelCircleMeasure hw
  have hsupp : μ.support.Infinite := infinite_support_poissonKernelCircleMeasure hw
  have hstep : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ < 1 → schurAlpha μ (k + 1) z = 0 := by
    intro k
    induction k with
    | zero =>
      intro z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [schurAlpha_zero_eq hsupp 1,
          Polynomial.verblunskyAlpha_poissonKernelCircleMeasure_of_two_le hw le_rfl]; simp
      · have hrec := (schurAlpha_schurBeta_succ hsupp 0 hz).1
        have ha0 : -starRingEnd ℂ (verblunskyAlpha μ 1) = w := by
          rw [Polynomial.verblunskyAlpha_poissonKernelCircleMeasure_one hw]; simp
        have hherg := herglotzTransform_poissonKernelCircleMeasure hw hz
        have h1mz : 1 - w * z ≠ 0 := fun h0 ↦ by
          have := congrArg norm (sub_eq_zero.mp h0).symm
          rw [norm_mul, norm_one] at this; nlinarith [norm_nonneg w, norm_nonneg z]
        have hα0 : schurAlpha μ 0 z = 2 * w / (1 - w * z) := by
          have hfac := herglotzTransform_mul_opucOrthonormalPhiStar_sub_eq_schurAlpha hsupp 0 hz
          rw [Polynomial.opucOrthonormalPhiStar_poissonKernelCircleMeasure_zero hw,
            Polynomial.opucOrthonormalPsiStar_zero_of_isProbabilityMeasure, eval_one,
            mul_one, pow_one, hherg] at hfac
          apply mul_left_cancel₀ hz0; rw [← hfac]; field_simp [h1mz]; ring
        have hβ0 : schurBeta μ 0 z = 2 / (1 - w * z) := by
          rw [schurBeta_zero, hherg]; field_simp [h1mz]; ring
        rw [ha0, hα0, hβ0, show 2 * w / (1 - w * z) - w * (2 / (1 - w * z)) = 0 by ring,
          mul_zero] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left hz0
    | succ k ih =>
      intro z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [schurAlpha_zero_eq hsupp (k + 2),
          Polynomial.verblunskyAlpha_poissonKernelCircleMeasure_of_two_le hw (by omega)]; simp
      · have hrec := (schurAlpha_schurBeta_succ hsupp (k + 1) hz).1
        have ha_k : -starRingEnd ℂ (verblunskyAlpha μ (k + 2)) = 0 := by
          rw [Polynomial.verblunskyAlpha_poissonKernelCircleMeasure_of_two_le hw (by omega)]; simp
        rw [ha_k, zero_mul, sub_zero, ih z hz, mul_zero] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left hz0
  intro m hm; rcases m with _ | k; · omega
  exact hstep k

private lemma poissonKernelCircleMeasure_wall_eq {w : ℂ} (hw : ‖w‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {lam : ℂ} (hlam : ‖lam‖ < 1) :
    let μ := poissonKernelCircleMeasure w
    perturbedWallParam μ n lam = 0 ∧
      perturbedWallMeasure μ n (perturbedWallParam μ n lam) = μ ∧
      (∀ z : ℂ, perturbedBlaschke μ n (perturbedWallParam μ n lam) z =
        z ^ (n - 1) * (z - starRingEnd ℂ w) / (1 - w * z)) ∧
      Real.exp (szegoEntropy (perturbedWallMeasure μ n (perturbedWallParam μ n lam)) lam) - 1 =
        ‖w‖ ^ 2 * (1 - ‖lam‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
  intro μ
  have ha0 : perturbedWallParam μ n lam = 0 := by
    rw [perturbedWallParam_def, schurAlpha_poissonKernelCircleMeasure_eq_zero hw (n - 1)
      (by omega) lam hlam, zero_div]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : 1 ≤ m := by omega
  have hP_eq : opucPerturbedPhiStar μ (m + 1) 0 =
      ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ : ℂ) • (1 - C w * X) := by
    dsimp only [μ]; rw [Polynomial.opucPerturbedPhiStar_succ]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul, C_0, zero_mul]
    exact Polynomial.opucOrthonormalPhiStar_poissonKernelCircleMeasure hw hm1
  have hQ_eq : opucPerturbedPhi μ (m + 1) 0 =
      ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ : ℂ) • (X * (X ^ m - C (starRingEnd ℂ w) * X ^ (m - 1))) := by
    dsimp only [μ]; rw [Polynomial.opucPerturbedPhi_succ]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul, map_zero, zero_mul]
    rw [Polynomial.opucOrthonormalPhi_poissonKernelCircleMeasure hw hm1, mul_smul_comm]
  have hmeas : perturbedWallMeasure μ (m + 1) (perturbedWallParam μ (m + 1) lam) = μ := by
    rw [ha0, perturbedWallMeasure_def]
    conv_rhs => dsimp only [μ]; rw [poissonKernelCircleMeasure_def]
    congr 1; ext ζ
    rw [hP_eq, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_one, eval_mul, eval_C, eval_X,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      inv_pow, Real.sq_sqrt (by nlinarith [norm_nonneg w]), mul_inv, inv_inv, div_eq_mul_inv]
  have hblaschke : ∀ z : ℂ, perturbedBlaschke μ (m + 1) (perturbedWallParam μ (m + 1) lam) z =
      z ^ ((m + 1) - 1) * (z - starRingEnd ℂ w) / (1 - w * z) := fun z ↦ by
    rw [ha0, perturbedBlaschke_def, hQ_eq, hP_eq, smul_eq_C_mul, smul_eq_C_mul]
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
    have hsq_ne : (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg w])).ne'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hpow_fac : z * (z ^ k.succ - starRingEnd ℂ w * z ^ (k.succ - 1)) =
        z ^ k.succ * (z - starRingEnd ℂ w) := by rw [Nat.succ_sub_one, pow_succ']; ring
    rw [Nat.add_sub_cancel, hpow_fac]
    rcases eq_or_ne (1 - w * z) 0 with h0 | h10
    · simp [h0]
    · field_simp [hsq_ne, h10]
  have heta : Real.exp (szegoEntropy (perturbedWallMeasure μ (m + 1)
      (perturbedWallParam μ (m + 1) lam)) lam) - 1 =
      ‖w‖ ^ 2 * (1 - ‖lam‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
    rw [hmeas]; dsimp only [μ]
    rw [poissonKernelCircleMeasure_def, szegoEntropy_poissonKernelMeasure hw hlam]
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hprod : ‖w‖ * ‖lam‖ < 1 := (mul_le_of_le_one_right (norm_nonneg w) hlam.le).trans_lt hw
    have h1wz : 0 < 1 - ‖w * lam‖ ^ 2 := by
      rw [norm_mul]; nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg lam), hprod]
    rw [Real.exp_log (div_pos h1wz h1w), norm_mul, mul_pow]; field_simp [h1w.ne']; ring
  exact ⟨ha0, hmeas, hblaschke, heta⟩

private lemma isSzegoMeasure_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    IsSzegoMeasure (poissonKernelCircleMeasure w) := by
  have : IsProbabilityMeasure (poissonKernelCircleMeasure w) :=
    isProbabilityMeasure_poissonKernelCircleMeasure hw
  have hsupp := infinite_support_poissonKernelCircleMeasure hw
  have h0 : ‖(0 : ℂ)‖ < 1 := by norm_num
  rw [← (poissonKernelCircleMeasure_wall_eq hw le_rfl h0).2.1]
  exact isSzegoMeasure_perturbedWallMeasure hsupp (by omega)
    (norm_perturbedWallParam_lt_one hsupp 2 h0)

/-- Counterexample showing that the linear-in-`n` off-diagonal Blaschke Gram bound requires a lower
bound on `1 - r`: for `μ := poissonKernelCircleMeasure (1 / 4)`, `A = 1`, `n = 2`, and every
`C > 0`, `η₀ > 0`, choosing `λ ∈ (3/4, 1)` close to `1` satisfies `1 / 2 ≤ 1 - A / n ≤ r < 1`
and `η ≤ η₀`, yet falsifies
`‖conj(b̃_n(z₁)) b̃_n(z₂) - conj(z₁)^n z₂^n‖ ≤ C exp(4 A) √η ‖1 - conj(z₁) z₂‖ n`
at `z₁ = 1`, `z₂ = λ` because `(1 - r)⁻¹` diverges as `λ → 1⁻` while `n = 2` is fixed. -/
theorem erratum_l9_requires_lower_bound_one_sub_r :
    let μ : Measure Circle := poissonKernelCircleMeasure (1 / 4)
    ∃ (_ : IsProbabilityMeasure μ), IsSzegoMeasure μ ∧
      ∀ (C : ℝ), 0 < C → ∀ (eta₀ : ℝ), 0 < eta₀ →
        ∃ (n : ℕ) (lam : ℂ), ‖lam‖ < 1 ∧
          let r : ℝ := 2 * ‖lam‖ - 1
          let A : ℝ := 1
          1 ≤ A ∧ 1 / 2 ≤ 1 - A / (n : ℝ) ∧ 1 - A / (n : ℝ) ≤ r ∧ r < 1 ∧
            let a := perturbedWallParam μ n lam
            let eta : ℝ := Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1
            eta ≤ eta₀ ∧ ∃ (hpos : 0 < ‖lam‖),
              let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
                  div_self hpos.ne'])⟩
              ∃ z₁ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖),
                ∃ z₂ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖),
                  C * Real.exp (4 * A) * Real.sqrt eta *
                      ‖1 - starRingEnd ℂ z₁ * z₂‖ * (n : ℝ) <
                    ‖starRingEnd ℂ (perturbedBlaschke μ n a z₁) *
                        perturbedBlaschke μ n a z₂ -
                      (starRingEnd ℂ z₁) ^ n * z₂ ^ n‖ := by
  have hw : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  refine ⟨isProbabilityMeasure_poissonKernelCircleMeasure hw,
    isSzegoMeasure_poissonKernelCircleMeasure hw, fun C hC eta₀ heta₀ ↦ ?_⟩
  let δ : ℝ := min (1 / 4 : ℝ) (min (eta₀ / 2) ((1 : ℝ) / (64 * C ^ 2 * (Real.exp 4) ^ 2)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  let ρ : ℝ := 1 - δ
  have hρ_lo : 3 / 4 ≤ ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  let lam : ℂ := (ρ : ℂ)
  have hlam_norm : ‖lam‖ = ρ := by
    dsimp [lam]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hlam : ‖lam‖ < 1 := hlam_norm ▸ hρ_lt
  obtain ⟨_, _, hblaschke, heta_eq⟩ := poissonKernelCircleMeasure_wall_eq hw le_rfl hlam
  let eta_v : ℝ := Real.exp (szegoEntropy (perturbedWallMeasure (poissonKernelCircleMeasure (1 / 4))
    2 (perturbedWallParam (poissonKernelCircleMeasure (1 / 4)) 2 lam)) lam) - 1
  have heta_lt : eta_v < 2 * δ / 15 := by
    dsimp [eta_v]; rw [heta_eq, hlam_norm, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num,
      show (1 / 4 : ℝ) ^ 2 * (1 - ρ ^ 2) / (1 - (1 / 4 : ℝ) ^ 2) = (1 - ρ ^ 2) / 15 by ring]
    have hnum : 1 - ρ ^ 2 < 2 * δ := by dsimp [ρ]; nlinarith
    linarith
  have hδ_eta : δ ≤ eta₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_C : δ ≤ 1 / (64 * C ^ 2 * (Real.exp 4) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_le : Real.sqrt eta_v ≤ 1 / (8 * C * Real.exp 4) := by
    have h1 : (1 / (8 * C * Real.exp 4)) ^ 2 = 1 / (64 * C ^ 2 * (Real.exp 4) ^ 2) := by ring
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hlam_pos : 0 < ‖lam‖ := by rw [hlam_norm]; linarith
  have h1_lam : lam / (‖lam‖ : ℂ) = 1 := by
    dsimp [lam]; rw [hlam_norm, ← Complex.ofReal_div, div_self (by linarith : ρ ≠ 0),
      Complex.ofReal_one]
  have hzeta_eq : (⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [h1_lam, norm_one])⟩ : Circle) = 1 := Subtype.ext h1_lam
  refine ⟨2, lam, hlam, le_rfl, by norm_num, by rw [hlam_norm]; norm_num; linarith,
    by rw [hlam_norm]; linarith, by change eta_v ≤ eta₀; linarith, hlam_pos, 1, by
      rw [hzeta_eq, mem_closedBall, dist_eq_norm, OneMemClass.coe_one, sub_self, norm_zero,
        hlam_norm]; linarith,
    lam, by
      rw [hzeta_eq, mem_closedBall, dist_eq_norm, OneMemClass.coe_one, hlam_norm]
      dsimp [lam, ρ]
      rw [show ((1 - δ : ℝ) : ℂ) - 1 = -(δ : ℂ) by push_cast; ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]; linarith, ?_⟩
  have h_one_sub : ‖1 - starRingEnd ℂ (1 : ℂ) * lam‖ = δ := by
    rw [map_one, one_mul]; dsimp [lam, ρ]
    rw [show (1 : ℂ) - ((1 - δ : ℝ) : ℂ) = (δ : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
  have h_rhs : C * Real.exp (4 * 1) * Real.sqrt eta_v * ‖1 - starRingEnd ℂ (1 : ℂ) * lam‖ *
      (2 : ℝ) ≤ (1 / 4 : ℝ) * δ := by
    rw [mul_one, h_one_sub]
    calc C * Real.exp 4 * Real.sqrt eta_v * δ * 2
        ≤ C * Real.exp 4 * (1 / (8 * C * Real.exp 4)) * δ * 2 := by gcongr
      _ = (1 / 4 : ℝ) * δ := by field_simp [hC.ne', (Real.exp_pos 4).ne']; ring
  have hw_conj : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have h_b1 : perturbedBlaschke (poissonKernelCircleMeasure (1 / 4)) 2
      (perturbedWallParam (poissonKernelCircleMeasure (1 / 4)) 2 lam) 1 = 1 := by
    rw [hblaschke 1, hw_conj]; norm_num
  have h_lhs_id : starRingEnd ℂ (perturbedBlaschke (poissonKernelCircleMeasure (1 / 4)) 2
      (perturbedWallParam (poissonKernelCircleMeasure (1 / 4)) 2 lam) 1) *
      perturbedBlaschke (poissonKernelCircleMeasure (1 / 4)) 2
        (perturbedWallParam (poissonKernelCircleMeasure (1 / 4)) 2 lam) lam -
      (starRingEnd ℂ (1 : ℂ)) ^ 2 * lam ^ 2 = -((ρ * (1 - ρ) * (1 + ρ) / (4 - ρ) : ℝ) : ℂ) := by
    rw [h_b1, map_one, one_mul, one_pow, one_mul, hblaschke lam, hw_conj]
    simp only [Nat.reduceSub, pow_one]; dsimp [lam]; push_cast
    have h4ρ : (4 : ℂ) - (ρ : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have h1ρ : (1 : ℂ) - (1 / 4 : ℂ) * (ρ : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    field_simp [h4ρ, h1ρ]; ring
  have h_lhs_ge : (21 / 64 : ℝ) * δ ≤
      ‖starRingEnd ℂ (perturbedBlaschke (poissonKernelCircleMeasure (1 / 4)) 2
          (perturbedWallParam (poissonKernelCircleMeasure (1 / 4)) 2 lam) 1) *
          perturbedBlaschke (poissonKernelCircleMeasure (1 / 4)) 2
            (perturbedWallParam (poissonKernelCircleMeasure (1 / 4)) 2 lam) lam -
        (starRingEnd ℂ (1 : ℂ)) ^ 2 * lam ^ 2‖ := by
    rw [h_lhs_id, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)),
      show 1 - ρ = δ by dsimp [ρ]; ring]
    have hfrac : (21 / 64 : ℝ) ≤ ρ * (1 + ρ) / (4 - ρ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    exact (mul_le_mul_of_nonneg_right hfrac hδ_pos.le).trans_eq (by ring)
  change C * Real.exp (4 * 1) * Real.sqrt eta_v * ‖1 - starRingEnd ℂ (1 : ℂ) * lam‖ * (2 : ℝ) < _
  norm_num at h_rhs h_lhs_ge ⊢; linarith

/-- Joint non-vacuity witness for `contour_blaschke_and_phiStar_bounds`,
`omega_blaschke_and_phiStar_bounds`, `blaschke_gram_diff_le_div_one_sub`, and the repaired
`blaschke_gram_diff_le` on the non-Haar Szegő measure `μ := poissonKernelCircleMeasure (1 / 4)`. -/
theorem nonvacuity_l18_l9_poisson :
    let μ : Measure Circle := poissonKernelCircleMeasure (1 / 4)
    ∃ (_ : IsProbabilityMeasure μ), IsSzegoMeasure μ ∧
      ∃ (C₁ C₂ C₃ C₄ : ℝ) (n : ℕ) (lam : ℂ), ‖lam‖ < 1 ∧
        0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
          let r : ℝ := 2 * ‖lam‖ - 1
          1 / 2 ≤ 1 - 1 / (n : ℝ) ∧ 1 - 1 / (n : ℝ) ≤ r ∧ r < 1 ∧ 1 / (n : ℝ) ≤ 1 - r ∧
            ∃ (hpos : 0 < ‖lam‖),
              let a := perturbedWallParam μ n lam
              let eta : ℝ := Real.exp (szegoEntropy (perturbedWallMeasure μ n a) lam) - 1
              let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
                  div_self hpos.ne'])⟩
              (∃ θm ∈ Ioo 0 (π / 3), ∃ θp ∈ Ioo 0 (π / 3),
                InShorterClosedArc (zeta * Circle.exp (-θm)) (zeta * Circle.exp θp) zeta ∧
                ∀ z ∈ contourGamma (zeta * Circle.exp (-θm)) (zeta * Circle.exp θp) r ∪
                    contourGammaStar (zeta * Circle.exp (-θm)) (zeta * Circle.exp θp) r,
                  (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
                  ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤
                    C₁ * Real.exp 3 * Real.sqrt eta) ∧
              (∃ θm ∈ Ioo 0 (π / 3), ∃ θp ∈ Ioo 0 (π / 3),
                InShorterClosedArc (zeta * Circle.exp (-θm)) (zeta * Circle.exp θp) zeta ∧
                ∀ z ∈ closure (contourOmega (zeta * Circle.exp (-θm)) (zeta * Circle.exp θp) r),
                  (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
                  ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤
                    C₂ * Real.exp 3 * Real.sqrt eta) ∧
              (∀ z₁ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖),
                ∀ z₂ ∈ closedBall (zeta : ℂ) (1 - ‖lam‖),
                  ‖starRingEnd ℂ (perturbedBlaschke μ n a z₁) * perturbedBlaschke μ n a z₂ -
                      (starRingEnd ℂ z₁) ^ n * z₂ ^ n‖ ≤
                    min (C₃ * Real.exp 4 * Real.sqrt eta * ‖1 - starRingEnd ℂ z₁ * z₂‖ / (1 - r))
                      ((C₄ / 1) * Real.exp 4 * Real.sqrt eta *
                        ‖1 - starRingEnd ℂ z₁ * z₂‖ * (n : ℝ))) := by
  have hw : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  let μ : Measure Circle := poissonKernelCircleMeasure (1 / 4)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_poissonKernelCircleMeasure hw
  have hsupp : μ.support.Infinite := infinite_support_poissonKernelCircleMeasure hw
  obtain ⟨C₁, hC₁, hT₁⟩ := contour_blaschke_and_phiStar_bounds
  obtain ⟨C₂, hC₂, hT₂⟩ := omega_blaschke_and_phiStar_bounds
  obtain ⟨C₃, hC₃, hT₃⟩ := blaschke_gram_diff_le_div_one_sub
  obtain ⟨C₄, hC₄, hT₄⟩ := blaschke_gram_diff_le
  obtain ⟨η₁, hη₁, _, h₁⟩ := hT₁ 1 le_rfl; obtain ⟨η₂, hη₂, _, h₂⟩ := hT₂ 1 le_rfl
  obtain ⟨η₃, hη₃, _, h₃⟩ := hT₃ 1 le_rfl; obtain ⟨η₄, hη₄, _, h₄⟩ := hT₄ 1 le_rfl
  let η : ℝ := min (min η₁ η₂) (min η₃ η₄)
  have hη_pos : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (15 * η))
  let n : ℕ := max 4 N
  have hn_ge4 : (4 : ℝ) ≤ n := by exact_mod_cast le_max_left 4 N
  have hn_pos : (0 : ℝ) < n := by positivity
  let ρ : ℝ := 1 - 1 / (2 * (n : ℝ))
  have h18 : 1 / (2 * (n : ℝ)) ≤ 1 / 8 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hρ_lo : 7 / 8 ≤ ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ)) from by positivity]
  let lam : ℂ := (ρ : ℂ)
  have hlam_norm : ‖lam‖ = ρ := by
    dsimp [lam]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hlam : ‖lam‖ < 1 := hlam_norm ▸ hρ_lt
  have hr_eq : 2 * ‖lam‖ - 1 = 1 - 1 / (n : ℝ) := by
    rw [hlam_norm]; dsimp [ρ]; field_simp [hn_pos.ne']; ring
  have hlo : 1 / 2 ≤ 1 - 1 / (n : ℝ) := by
    have h14 : 1 / (n : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by positivity) hn_ge4
    linarith
  have hle : 1 - 1 / (n : ℝ) ≤ 2 * ‖lam‖ - 1 := hr_eq.symm.le
  have hr_lt : 2 * ‖lam‖ - 1 < 1 := by
    rw [hr_eq]; linarith [show (0 : ℝ) < 1 / (n : ℝ) from by positivity]
  have h1r_ge : 1 / (n : ℝ) ≤ 1 - (2 * ‖lam‖ - 1) := by rw [hr_eq]; simp
  have heta_eq := (poissonKernelCircleMeasure_wall_eq hw (by omega : 2 ≤ n) hlam).2.2.2
  have heta_le : Real.exp (szegoEntropy (perturbedWallMeasure μ n (perturbedWallParam μ n lam))
      lam) - 1 ≤ η := by
    rw [heta_eq, hlam_norm, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    have hnum : 1 - ρ ^ 2 ≤ 1 / (n : ℝ) := by
      have h1 : 1 - ρ = 1 / (2 * (n : ℝ)) := by dsimp [ρ]; ring
      rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring, h1]; nlinarith [hρ_lt]
    have hη_n : 1 / (15 * (n : ℝ)) ≤ η := by
      have h15_lt : 1 / (15 * η) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_max_right 4 N))
      rw [div_le_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ (by positivity)).mp h15_lt]
    have h15 : (1 / 4 : ℝ) ^ 2 * (1 - ρ ^ 2) / (1 - (1 / 4 : ℝ) ^ 2) ≤ 1 / (15 * (n : ℝ)) := by
      rw [show (1 / 4 : ℝ) ^ 2 * (1 - ρ ^ 2) / (1 - (1 / 4 : ℝ) ^ 2) = (1 - ρ ^ 2) / 15 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 15 * (n : ℝ))).trans_eq
        (by field_simp [hn_pos.ne'])
    linarith
  refine ⟨hprob, isSzegoMeasure_poissonKernelCircleMeasure hw, C₁, C₂, C₃, C₄, n, lam, hlam,
    hC₁, hC₂, hC₃, hC₄, hlo, hle, hr_lt, h1r_ge, by rw [hlam_norm]; linarith, ?_⟩
  obtain ⟨θm₁, hθm₁, θp₁, hθp₁, harc₁, _, _, hb₁⟩ := h₁ μ hsupp n lam hlam hlo hle
    (heta_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨θm₂, hθm₂, θp₂, hθp₂, harc₂, _, _, hb₂⟩ := h₂ μ hsupp n lam hlam hlo hle
    (heta_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨⟨θm₁, hθm₁, θp₁, hθp₁, harc₁, fun z hz ↦ ?_⟩,
    ⟨θm₂, hθm₂, θp₂, hθp₂, harc₂, fun z hz ↦ ?_⟩, fun z₁ hz₁ z₂ hz₂ ↦ le_min ?_ ?_⟩
  · have h := hb₁ z hz
    simpa only [mul_one, show μ = poissonKernelCircleMeasure (1 / 4) from rfl] using
      And.intro h.1 h.2.1
  · have h := hb₂ z hz
    simpa only [mul_one, show μ = poissonKernelCircleMeasure (1 / 4) from rfl] using
      And.intro h.1 h.2.1
  · simpa only [mul_one, show μ = poissonKernelCircleMeasure (1 / 4) from rfl] using
      h₃ μ hsupp n lam hlam hlo hle
        (heta_le.trans ((min_le_right _ _).trans (min_le_left _ _))) z₁ hz₁ z₂ hz₂
  · simpa only [mul_one, show μ = poissonKernelCircleMeasure (1 / 4) from rfl] using
      h₄ μ hsupp n lam hlam 1 one_pos h1r_ge hlo hle
        (heta_le.trans ((min_le_right _ _).trans (min_le_right _ _))) z₁ hz₁ z₂ hz₂

end ErratumAndNonvacuity

end Papers.arxiv_2306_13722

end
