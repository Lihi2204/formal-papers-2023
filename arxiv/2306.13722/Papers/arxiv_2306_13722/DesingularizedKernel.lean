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

public import Papers.arxiv_2306_13722.PoissonExample
public import Papers.arxiv_2306_13722.UniversalityDiskBounds

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Desingularized Holomorphic Kernel Error and Core-Scale Universality Estimate

Develops the desingularized reproducing-kernel difference `desingKernelError` and establishes the
core-scale quantitative universality bound `universality_rate_core_scale` on
`4 / (5 * n) ≤ δ₀ ≤ A / n` for Szegő probability measures in Section 2 of Roman Bessonov,
*On rate of convergence for universality limits* (`arXiv:2306.13722v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2306_13722.desingKernelError`,
  `Papers.arxiv_2306_13722.desingKernelError_def`,
  `Papers.arxiv_2306_13722.desingKernelError_eq_blaschke_div`:
  the holomorphic desingularized kernel error
  `k_{μ, n}(w₁, w₂) / (n conj(φ̃_n^*(w₂)) φ̃_n^*(w₁)) - freeReproKernelRatio n w₁ w₂` and its
  perturbed Blaschke Christoffel–Darboux quotient identity away from `1 - conj w₂ * w₁ = 0`.
* `Papers.arxiv_2306_13722.universality_rate_core_scale`:
  uniform `O(e^{4A} √(K_μ((1 - (5 / 8) * δ₀) * ζ)))` bound on `closedBall ζ δ₀` for all scales
  `4 / (5 * n) ≤ δ₀ ≤ A / n`.

## Source correspondence

`RatesArxiv.tex` (`arXiv:2306.13722v1`):
* Section 2, Lemma 7 and Proof of Theorem 1 (`\label{t1}`, lines 441–521):
  `desingKernelError`, `desingKernelError_eq_blaschke_div`, `universality_rate_core_scale`.

## Formalization Notes

In Section 2 (lines 484–520), applying Lemma 7 directly at `λ = (1 - δ) * ζ`
degenerates when `δ ≪ 1 / n` because `(1 - r)⁻¹` exceeds `n` (see `ContourMaximal.lean` and
`README.md#formalization-notes`). Here `universality_rate_core_scale` establishes the uniform bound
across
`4 / (5 * n) ≤ δ₀ ≤ A / n` combining the sphere-boundary maximum modulus principle at
`R_out = (23 / 20) * δ₀` with a companion radial contour estimate at `ρ₁ = 1 - 1 / (2 * n)` for the
same Geronimus parameter `a` to bound the diagonal term `desingKernelError μ n a ζ ζ` without extra
`exp A` blowup. The remaining small scales `0 ≤ δ < 4 / (5 * n)` are bridged in
`UniversalityRate.lean`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Real Set Topology
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2306_13722

/-! ### 1. Elementary Exponential Helpers -/

section ElementaryBounds

private lemma conj_circle_mul (ζ : Circle) : starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [Complex.conj_mul', Circle.norm_coe ζ, Complex.ofReal_one, one_pow]

private lemma diffContOnCl_div_of_ne_zero {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg_ne : ∀ z ∈ closure U, g z ≠ 0) :
    DiffContOnCl ℂ (fun z ↦ f z / g z) U :=
  ⟨fun z hz ↦ (hf.differentiableAt.div hg.differentiableAt
    (hg_ne z (subset_closure hz))).differentiableWithinAt,
   hf.continuous.continuousOn.div hg.continuous.continuousOn hg_ne⟩

private lemma exp_neg_eleven_tenths_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 8) :
    Real.exp (-(11 / 10) * x) ≤ 1 - x := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 80) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
  have h87 : (8 / 7 : ℝ) ≤ Real.exp (11 / 80) := by linarith
  have hexp_pt : Real.exp (-(11 / 80)) ≤ 7 / 8 := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)
  have hconv := convexOn_exp.2 (Set.mem_univ (-(11 / 80 : ℝ))) (Set.mem_univ (0 : ℝ))
    (by positivity : 0 ≤ 8 * x) (by linarith : 0 ≤ 1 - 8 * x)
    (by ring : 8 * x + (1 - 8 * x) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  rw [show 8 * x * -(11 / 80) = -(11 / 10) * x by ring] at hconv
  exact hconv.trans (by nlinarith)

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hconv := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ))
    hx0 (by linarith : 0 ≤ 1 - x) (by ring : x + (1 - x) = 1)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at hconv
  linarith [mul_le_mul_of_nonneg_left he1 hx0]

private lemma pow_one_add_div_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Real.one_le_exp hx]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x / (n : ℝ))
      (by simpa [add_comm] using Real.add_one_le_exp (x / (n : ℝ))) n
    rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne'] at hpow

end ElementaryBounds

/-! ### 2. Desingularized Holomorphic Kernel Error and Core-Scale Estimate -/

section DesingularizedErrorAndCoreScale

/-- The holomorphic desingularized kernel error
`k_{μ, n}(w₁, w₂) / (n * conj(φ̃_n^*(w₂)) * φ̃_n^*(w₁)) - freeReproKernelRatio n w₁ w₂`,
which extends holomorphically across the removable diagonal `1 - conj w₂ * w₁ = 0` wherever
`opucPerturbedPhiStar μ n a` is nonvanishing. -/
def desingKernelError (μ : Measure Circle) (n : ℕ) (a w₁ w₂ : ℂ) : ℂ :=
  opucReproKernel μ n w₁ w₂ /
      ((n : ℂ) * starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval w₂) *
        (opucPerturbedPhiStar μ n a).eval w₁) -
    freeReproKernelRatio n w₁ w₂

/-- Definitional unfolding of `desingKernelError`. -/
theorem desingKernelError_def (μ : Measure Circle) (n : ℕ) (a w₁ w₂ : ℂ) :
    desingKernelError μ n a w₁ w₂ =
      opucReproKernel μ n w₁ w₂ /
          ((n : ℂ) * starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval w₂) *
            (opucPerturbedPhiStar μ n a).eval w₁) -
        freeReproKernelRatio n w₁ w₂ := by
  rfl

/-- Away from `1 - conj w₂ * w₁ = 0` and zeros of `opucPerturbedPhiStar μ n a`,
`desingKernelError` equals the perturbed Blaschke Christoffel–Darboux difference quotient
`((conj w₂)^n * w₁^n - conj(b̃_n(w₂)) * b̃_n(w₁)) / (n * (1 - conj w₂ * w₁))`. -/
theorem desingKernelError_eq_blaschke_div {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a w₁ w₂ : ℂ} (ha : ‖a‖ < 1)
    (hPw₁ : (opucPerturbedPhiStar μ n a).eval w₁ ≠ 0)
    (hPw₂ : (opucPerturbedPhiStar μ n a).eval w₂ ≠ 0)
    (hden : 1 - starRingEnd ℂ w₂ * w₁ ≠ 0) :
    desingKernelError μ n a w₁ w₂ =
      ((starRingEnd ℂ w₂) ^ n * w₁ ^ n -
          starRingEnd ℂ (perturbedBlaschke μ n a w₂) * perturbedBlaschke μ n a w₁) /
        ((n : ℂ) * (1 - starRingEnd ℂ w₂ * w₁)) := by
  let P := opucPerturbedPhiStar μ n a
  let Q := opucPerturbedPhi μ n a
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPw₂_c : starRingEnd ℂ (P.eval w₂) ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hPw₂
  have hcd : (1 - starRingEnd ℂ w₂ * w₁) * opucReproKernel μ n w₁ w₂ =
      starRingEnd ℂ (P.eval w₂) * P.eval w₁ - starRingEnd ℂ (Q.eval w₂) * Q.eval w₁ :=
    (Polynomial.christoffel_darboux_opuc hsupp n w₁ w₂).trans
      (Polynomial.opucPerturbedPhiStar_mul_sub_opucPerturbedPhi_mul hsupp hn ha w₁ w₂).symm
  have hQw₁ : Q.eval w₁ = P.eval w₁ * perturbedBlaschke μ n a w₁ := by
    rw [perturbedBlaschke_def]; change Q.eval w₁ = P.eval w₁ * (Q.eval w₁ / P.eval w₁)
    exact (mul_div_cancel₀ _ hPw₁).symm
  have hQw₂ : Q.eval w₂ = P.eval w₂ * perturbedBlaschke μ n a w₂ := by
    rw [perturbedBlaschke_def]; change Q.eval w₂ = P.eval w₂ * (Q.eval w₂ / P.eval w₂)
    exact (mul_div_cancel₀ _ hPw₂).symm
  rw [hQw₁, hQw₂, map_mul] at hcd
  have hfree := freeReproKernelRatio_eq_div (fun h ↦ hden (sub_eq_zero.mpr h.symm)) hn
  rw [desingKernelError_def]
  change opucReproKernel μ n w₁ w₂ / ((n : ℂ) * starRingEnd ℂ (P.eval w₂) * P.eval w₁) -
      freeReproKernelRatio n w₁ w₂ = _
  rw [hfree]
  have hk_div : opucReproKernel μ n w₁ w₂ / ((n : ℂ) * starRingEnd ℂ (P.eval w₂) * P.eval w₁) =
      (1 - starRingEnd ℂ (perturbedBlaschke μ n a w₂) * perturbedBlaschke μ n a w₁) /
        ((n : ℂ) * (1 - starRingEnd ℂ w₂ * w₁)) := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hn_ne hPw₂_c) hPw₁) (mul_ne_zero hn_ne hden)]
    calc
      opucReproKernel μ n w₁ w₂ * ((n : ℂ) * (1 - starRingEnd ℂ w₂ * w₁))
          = (n : ℂ) * ((1 - starRingEnd ℂ w₂ * w₁) * opucReproKernel μ n w₁ w₂) := by ring
      _ = (n : ℂ) * (starRingEnd ℂ (P.eval w₂) * P.eval w₁ -
            (starRingEnd ℂ (P.eval w₂) * starRingEnd ℂ (perturbedBlaschke μ n a w₂)) *
              (P.eval w₁ * perturbedBlaschke μ n a w₁)) := by rw [hcd]
      _ = (1 - starRingEnd ℂ (perturbedBlaschke μ n a w₂) * perturbedBlaschke μ n a w₁) *
            ((n : ℂ) * starRingEnd ℂ (P.eval w₂) * P.eval w₁) := by ring
  rw [hk_div, ← sub_div]
  congr 1; ring

private lemma norm_blaschke_gram_num_le {b₁ b₂ α w₁ w₂ : ℂ} {n : ℕ} {K_b M : ℝ}
    (hα : ‖α‖ = 1) (hM1 : 1 ≤ M) (hb₁ : ‖b₁ - α * w₁ ^ n‖ ≤ K_b)
    (hb₂ : ‖b₂ - α * w₂ ^ n‖ ≤ K_b) (hb₂_one : ‖b₂ - α * w₂ ^ n‖ ≤ 1)
    (hw₁ : ‖w₁‖ ^ n ≤ M) (hw₂ : ‖w₂‖ ^ n ≤ M) :
    ‖(starRingEnd ℂ w₂) ^ n * w₁ ^ n - starRingEnd ℂ b₂ * b₁‖ ≤ 3 * M * K_b := by
  have hK0 : 0 ≤ K_b := (norm_nonneg _).trans hb₁
  set u₁ : ℂ := b₁ - α * w₁ ^ n
  set u₂ : ℂ := b₂ - α * w₂ ^ n
  have hα_mul : starRingEnd ℂ α * α = 1 := by
    rw [Complex.conj_mul', hα, Complex.ofReal_one, one_pow]
  have hid : (starRingEnd ℂ w₂) ^ n * w₁ ^ n - starRingEnd ℂ b₂ * b₁ =
      -(starRingEnd ℂ u₂ * u₁ + starRingEnd ℂ u₂ * (α * w₁ ^ n) +
        starRingEnd ℂ (α * w₂ ^ n) * u₁) := by
    have hb₁_eq : b₁ = α * w₁ ^ n + u₁ := by dsimp [u₁]; ring
    have hb₂_eq : b₂ = α * w₂ ^ n + u₂ := by dsimp [u₂]; ring
    rw [hb₁_eq, hb₂_eq]
    simp only [map_add, map_mul, map_pow]
    calc
      (starRingEnd ℂ w₂) ^ n * w₁ ^ n -
          (starRingEnd ℂ α * (starRingEnd ℂ w₂) ^ n + starRingEnd ℂ u₂) * (α * w₁ ^ n + u₁)
          = (1 - starRingEnd ℂ α * α) * ((starRingEnd ℂ w₂) ^ n * w₁ ^ n) -
              (starRingEnd ℂ u₂ * u₁ + starRingEnd ℂ u₂ * (α * w₁ ^ n) +
                (starRingEnd ℂ α * (starRingEnd ℂ w₂) ^ n) * u₁) := by ring
      _ = -(starRingEnd ℂ u₂ * u₁ + starRingEnd ℂ u₂ * (α * w₁ ^ n) +
            (starRingEnd ℂ α * (starRingEnd ℂ w₂) ^ n) * u₁) := by
            rw [hα_mul, sub_self, zero_mul, zero_sub]
  rw [hid, norm_neg]
  have ht1 : ‖starRingEnd ℂ u₂ * u₁‖ ≤ K_b := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul hb₂_one hb₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht2 : ‖starRingEnd ℂ u₂ * (α * w₁ ^ n)‖ ≤ M * K_b := by
    rw [norm_mul, Complex.norm_conj, norm_mul, hα, one_mul, norm_pow]
    exact (mul_le_mul hb₂ hw₁ (pow_nonneg (norm_nonneg _) _) hK0).trans_eq (mul_comm _ _)
  have ht3 : ‖starRingEnd ℂ (α * w₂ ^ n) * u₁‖ ≤ M * K_b := by
    rw [norm_mul, Complex.norm_conj, norm_mul, hα, one_mul, norm_pow]
    exact mul_le_mul hw₂ hb₁ (norm_nonneg _) (by linarith)
  calc
    ‖starRingEnd ℂ u₂ * u₁ + starRingEnd ℂ u₂ * (α * w₁ ^ n) +
        starRingEnd ℂ (α * w₂ ^ n) * u₁‖
        ≤ (‖starRingEnd ℂ u₂ * u₁‖ + ‖starRingEnd ℂ u₂ * (α * w₁ ^ n)‖) +
            ‖starRingEnd ℂ (α * w₂ ^ n) * u₁‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (K_b + M * K_b) + M * K_b := add_le_add (add_le_add ht1 ht2) ht3
    _ ≤ (M * K_b + M * K_b) + M * K_b := by nlinarith
    _ = 3 * M * K_b := by ring

private lemma norm_one_sub_conj_mul_ge_on_sphere (ζ : Circle) {δ_in : ℝ}
    (_hδ0 : 0 < δ_in) (hδ10 : δ_in ≤ 1 / 10)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (ζ : ℂ) ((23 / 20) * δ_in))
    (hw₂ : w₂ ∈ closedBall (ζ : ℂ) δ_in) :
    (7 / 200) * δ_in ≤ ‖1 - starRingEnd ℂ w₂ * w₁‖ := by
  have hw₁_dist : ‖w₁ - (ζ : ℂ)‖ = (23 / 20) * δ_in := mem_sphere_iff_norm.mp hw₁
  have hw₂_dist : ‖w₂ - (ζ : ℂ)‖ ≤ δ_in := mem_closedBall_iff_norm.mp hw₂
  have hw₁_norm : ‖w₁‖ ≤ 223 / 200 := by
    have htri := norm_add_le (w₁ - (ζ : ℂ)) (ζ : ℂ)
    rw [sub_add_cancel, Circle.norm_coe ζ, hw₁_dist] at htri
    linarith
  have hid : starRingEnd ℂ (ζ : ℂ) * ((ζ : ℂ) - w₁) =
      (1 - starRingEnd ℂ w₂ * w₁) + starRingEnd ℂ (w₂ - (ζ : ℂ)) * w₁ := by
    rw [map_sub]
    calc
      starRingEnd ℂ (ζ : ℂ) * ((ζ : ℂ) - w₁)
          = starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) - starRingEnd ℂ w₂ * w₁ +
              (starRingEnd ℂ w₂ - starRingEnd ℂ (ζ : ℂ)) * w₁ := by ring
      _ = (1 - starRingEnd ℂ w₂ * w₁) + (starRingEnd ℂ w₂ - starRingEnd ℂ (ζ : ℂ)) * w₁ := by
            rw [conj_circle_mul]
  have hlhs : ‖starRingEnd ℂ (ζ : ℂ) * ((ζ : ℂ) - w₁)‖ = (23 / 20) * δ_in := by
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe ζ, one_mul, norm_sub_rev, hw₁_dist]
  have hrhs2 : ‖starRingEnd ℂ (w₂ - (ζ : ℂ)) * w₁‖ ≤ (223 / 200) * δ_in := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul hw₂_dist hw₁_norm (norm_nonneg _) (by linarith)).trans_eq (by ring)
  have htri := norm_add_le (1 - starRingEnd ℂ w₂ * w₁) (starRingEnd ℂ (w₂ - (ζ : ℂ)) * w₁)
  rw [← hid, hlhs] at htri
  linarith

private lemma norm_desingKernelError_le_on_closedBall {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a lam₀ : ℂ}
    (ha : ‖a‖ < 1) (hlam₀ : ‖lam₀‖ < 1) (ζ : Circle) {δ_in B_scale K_b : ℝ}
    (hδ_lo : 4 / (5 * (n : ℝ)) ≤ δ_in) (hδ_hi : δ_in ≤ B_scale / (n : ℝ))
    (hδ10 : δ_in ≤ 1 / 10) (hB0 : 0 ≤ B_scale)
    (hP_ne : ∀ z ∈ closedBall (ζ : ℂ) ((23 / 20) * δ_in),
      (opucPerturbedPhiStar μ n a).eval z ≠ 0)
    (hb_bd : ∀ z ∈ closedBall (ζ : ℂ) ((23 / 20) * δ_in),
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤ K_b ∧
        ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤ 1) :
    ∀ w₁ ∈ closedBall (ζ : ℂ) δ_in, ∀ w₂ ∈ closedBall (ζ : ℂ) δ_in,
      ‖desingKernelError μ n a w₁ w₂‖ ≤ 108 * Real.exp ((23 / 20) * B_scale) * K_b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ0 : 0 < δ_in := lt_of_lt_of_le (by positivity) hδ_lo
  set R_out : ℝ := (23 / 20) * δ_in
  have hR_pos : 0 < R_out := by positivity
  have hK0 : 0 ≤ K_b := (norm_nonneg _).trans (hb_bd (ζ : ℂ) (mem_closedBall_self hR_pos.le)).1
  have hPlam_ne : (opucPerturbedPhiStar μ n a).eval lam₀ ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hlam₀.le
  have hα_norm : ‖perturbedPhase μ n a lam₀‖ = 1 := by
    rw [perturbedPhase_def, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hPlam_ne)]
  set M : ℝ := Real.exp ((23 / 20) * B_scale)
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hpow_bd : ∀ z ∈ closedBall (ζ : ℂ) R_out, ‖z‖ ^ n ≤ M := fun z hz ↦ by
    have hz_dist : ‖z - (ζ : ℂ)‖ ≤ (23 / 20) * (B_scale / (n : ℝ)) :=
      (mem_closedBall_iff_norm.mp hz).trans (mul_le_mul_of_nonneg_left hδ_hi (by positivity))
    have hzn : ‖z‖ ≤ 1 + ((23 / 20) * B_scale) / (n : ℝ) := by
      have htri := norm_add_le (z - (ζ : ℂ)) (ζ : ℂ)
      rw [sub_add_cancel, Circle.norm_coe ζ] at htri
      linarith [show (23 / 20) * (B_scale / (n : ℝ)) = ((23 / 20) * B_scale) / (n : ℝ) by ring]
    exact (pow_le_pow_left₀ (norm_nonneg z) hzn n).trans
      (pow_one_add_div_le_exp n (by positivity))
  intro w₁ hw₁ w₂ hw₂
  have hw₁_out : w₁ ∈ closedBall (ζ : ℂ) R_out :=
    closedBall_subset_closedBall (by dsimp [R_out]; linarith) hw₁
  have hw₂_out : w₂ ∈ closedBall (ζ : ℂ) R_out :=
    closedBall_subset_closedBall (by dsimp [R_out]; linarith) hw₂
  let P := opucPerturbedPhiStar μ n a
  let f : ℂ → ℂ := fun z ↦ desingKernelError μ n a z w₂
  have hcl : closure (ball (ζ : ℂ) R_out) = closedBall (ζ : ℂ) R_out :=
    closure_ball (ζ : ℂ) hR_pos.ne'
  have hf_dc : DiffContOnCl ℂ f (ball (ζ : ℂ) R_out) := by
    have hk_diff : Differentiable ℂ (fun z ↦ opucReproKernel μ n z w₂) := by
      have heq : (fun z ↦ opucReproKernel μ n z w₂) = fun z ↦
          (opucReproKernelPoly μ n w₂).eval z := by ext z; simp
      rw [heq]; exact (opucReproKernelPoly μ n w₂).differentiable
    have hfree_diff : Differentiable ℂ (fun z ↦ freeReproKernelRatio n z w₂) := by
      have heq : (fun z ↦ freeReproKernelRatio n z w₂) = fun z ↦
          (opucReproKernelPoly circleLebesgueMeasure n w₂).eval z / (n : ℂ) := by
        ext z; rw [freeReproKernelRatio_def, ← eval_opucReproKernelPoly]
      rw [heq]; exact (opucReproKernelPoly circleLebesgueMeasure n w₂).differentiable.div_const _
    have hden_ne : ∀ z ∈ closure (ball (ζ : ℂ) R_out),
        (n : ℂ) * starRingEnd ℂ (P.eval w₂) * P.eval z ≠ 0 := fun z hz ↦
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr (hP_ne w₂ hw₂_out)))
        (hP_ne z (hcl ▸ hz))
    exact (diffContOnCl_div_of_ne_zero hk_diff
      ((differentiable_const _).mul P.differentiable) hden_ne).sub hfree_diff.diffContOnCl
  have hf_front : ∀ z ∈ frontier (ball (ζ : ℂ) R_out), ‖f z‖ ≤ 108 * M * K_b := by
    rw [frontier_ball (ζ : ℂ) hR_pos.ne']
    intro z hz_sph
    have hz_out : z ∈ closedBall (ζ : ℂ) R_out := sphere_subset_closedBall hz_sph
    have hsep := norm_one_sub_conj_mul_ge_on_sphere ζ hδ0 hδ10 hz_sph hw₂
    have hden_pos : 0 < ‖1 - starRingEnd ℂ w₂ * z‖ := lt_of_lt_of_le (by positivity) hsep
    have hden_ne : 1 - starRingEnd ℂ w₂ * z ≠ 0 := norm_ne_zero_iff.mp hden_pos.ne'
    dsimp [f]
    rw [desingKernelError_eq_blaschke_div hsupp hn ha (hP_ne z hz_out) (hP_ne w₂ hw₂_out) hden_ne,
      norm_div, norm_mul, Complex.norm_natCast]
    have hnum := norm_blaschke_gram_num_le hα_norm hM1 (hb_bd z hz_out).1 (hb_bd w₂ hw₂_out).1
      (hb_bd w₂ hw₂_out).2 (hpow_bd z hz_out) (hpow_bd w₂ hw₂_out)
    have hnd_ge : 7 / 250 ≤ (n : ℝ) * ‖1 - starRingEnd ℂ w₂ * z‖ := by
      have h' : (4 / 5 : ℝ) / (n : ℝ) ≤ δ_in := by rwa [div_div]
      have h1 : 4 / 5 ≤ (n : ℝ) * δ_in := by linarith [(div_le_iff₀ hn_pos).mp h']
      have h2 := mul_le_mul_of_nonneg_left hsep hn_pos.le
      nlinarith
    calc
      ‖(starRingEnd ℂ w₂) ^ n * z ^ n -
          starRingEnd ℂ (perturbedBlaschke μ n a w₂) * perturbedBlaschke μ n a z‖ /
          ((n : ℝ) * ‖1 - starRingEnd ℂ w₂ * z‖)
          ≤ (3 * M * K_b) / (7 / 250) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hnd_ge
      _ = (750 / 7) * M * K_b := by ring
      _ ≤ 108 * M * K_b := by nlinarith [mul_nonneg (by positivity : 0 ≤ M) hK0]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf_dc hf_front
    (hcl.symm ▸ hw₁_out)

private lemma norm_freeReproKernelRatio_le_exp_two_mul {n : ℕ} (hn : 1 ≤ n) (ζ : Circle)
    {A : ℝ} (hA0 : 0 ≤ A) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ closedBall (ζ : ℂ) (A / (n : ℝ)))
    (hw₂ : w₂ ∈ closedBall (ζ : ℂ) (A / (n : ℝ))) :
    ‖freeReproKernelRatio n w₁ w₂‖ ≤ Real.exp (2 * A) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_le : ∀ w ∈ closedBall (ζ : ℂ) (A / (n : ℝ)), ‖w‖ ≤ 1 + A / (n : ℝ) := fun w hw ↦ by
    have htri := norm_add_le (w - (ζ : ℂ)) (ζ : ℂ)
    rw [sub_add_cancel, Circle.norm_coe ζ] at htri
    linarith [mem_closedBall_iff_norm.mp hw]
  rw [freeReproKernelRatio_eq_sum, norm_div, Complex.norm_natCast]
  have hterm : ∀ k ∈ Finset.range n, ‖(starRingEnd ℂ w₂ * w₁) ^ k‖ ≤ Real.exp (2 * A) :=
    fun k hk ↦ by
      have hk_le : k ≤ n := (Finset.mem_range.mp hk).le
      rw [norm_pow, norm_mul, Complex.norm_conj]
      have hprod : ‖w₂‖ * ‖w₁‖ ≤ (1 + A / (n : ℝ)) ^ 2 := by
        rw [sq]
        exact mul_le_mul (hnorm_le w₂ hw₂) (hnorm_le w₁ hw₁) (norm_nonneg _) (by positivity)
      calc
        (‖w₂‖ * ‖w₁‖) ^ k ≤ ((1 + A / (n : ℝ)) ^ 2) ^ k :=
          pow_le_pow_left₀ (by positivity) hprod k
        _ ≤ ((1 + A / (n : ℝ)) ^ 2) ^ n :=
          pow_le_pow_right₀ (by nlinarith [div_nonneg hA0 hn_pos.le]) hk_le
        _ = ((1 + A / (n : ℝ)) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (Real.exp A) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_one_add_div_le_exp n hA0) 2
        _ = Real.exp (2 * A) := by rw [sq, ← Real.exp_add]; ring_nf
  calc
    ‖∑ k ∈ Finset.range n, (starRingEnd ℂ w₂ * w₁) ^ k‖ / (n : ℝ)
        ≤ (∑ _k ∈ Finset.range n, Real.exp (2 * A)) / (n : ℝ) :=
          div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) hn_pos.le
    _ = ((n : ℝ) * Real.exp (2 * A)) / (n : ℝ) := by simp
    _ = Real.exp (2 * A) := mul_div_cancel_left₀ _ hn_pos.ne'

private lemma norm_ratio_perturbation_sub_le {S g₁ g₀ u₁ u₂ u₀ : ℂ} {E₁ : ℝ}
    (hE₁_14 : E₁ ≤ 1 / 4) (hg₀_14 : ‖g₀‖ ≤ 1 / 4)
    (hu₁ : ‖u₁ - 1‖ ≤ E₁) (hu₂ : ‖u₂ - 1‖ ≤ E₁) (hu₀ : ‖u₀ - 1‖ ≤ E₁) :
    ‖((S + g₁) / (1 + g₀)) * ((starRingEnd ℂ u₀ * u₀) / (starRingEnd ℂ u₂ * u₁)) - S‖ ≤
      6 * ‖g₁‖ + 6 * ‖S‖ * ‖g₀‖ + 15 * ‖S‖ * E₁ := by
  have hE0 : 0 ≤ E₁ := (norm_nonneg _).trans hu₁
  have hu_bounds : ∀ u : ℂ, ‖u - 1‖ ≤ E₁ → 3 / 4 ≤ ‖u‖ ∧ ‖u‖ ≤ 5 / 4 := fun u hu ↦ by
    have h1 := norm_sub_norm_le 1 u; rw [norm_one, norm_sub_rev] at h1
    have h2 := norm_add_le (u - 1) 1; rw [sub_add_cancel, norm_one] at h2
    exact ⟨by linarith, by linarith⟩
  have h1g_ge : 3 / 4 ≤ ‖1 + g₀‖ := by
    have h1 := norm_sub_norm_le 1 (-g₀); rw [sub_neg_eq_add, norm_one, norm_neg] at h1; linarith
  have h1g_ne : 1 + g₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith [(hu_bounds u₁ hu₁).1])
  have hu₂_c_ne : starRingEnd ℂ u₂ ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr
      (norm_ne_zero_iff.mp (by linarith [(hu_bounds u₂ hu₂).1]))
  set D : ℂ := (1 + g₀) * (starRingEnd ℂ u₂ * u₁)
  have hD_ge : 27 / 64 ≤ ‖D‖ := by
    dsimp [D]; rw [norm_mul, norm_mul, Complex.norm_conj]
    have h12 : 9 / 16 ≤ ‖u₂‖ * ‖u₁‖ := by
      nlinarith [(hu_bounds u₂ hu₂).1, (hu_bounds u₁ hu₁).1]
    nlinarith
  have hid : ((S + g₁) / (1 + g₀)) * ((starRingEnd ℂ u₀ * u₀) / (starRingEnd ℂ u₂ * u₁)) - S =
      (g₁ * (starRingEnd ℂ u₀ * u₀) - S * g₀ * (starRingEnd ℂ u₂ * u₁) +
        S * ((starRingEnd ℂ u₀ * u₀ - 1) - (starRingEnd ℂ u₂ * u₁ - 1))) / D := by
    dsimp [D]
    field_simp [h1g_ne, hu₁_ne, hu₂_c_ne]
    ring
  have hprod_sub : ∀ x y : ℂ, ‖x - 1‖ ≤ E₁ → ‖y - 1‖ ≤ E₁ →
      ‖starRingEnd ℂ x * y - 1‖ ≤ (9 / 4) * E₁ := fun x y hx hy ↦ by
    rw [show starRingEnd ℂ x * y - 1 = starRingEnd ℂ (x - 1) * y + (y - 1) by
      rw [map_sub, map_one]; ring]
    calc
      ‖starRingEnd ℂ (x - 1) * y + (y - 1)‖
          ≤ ‖starRingEnd ℂ (x - 1) * y‖ + ‖y - 1‖ := norm_add_le _ _
      _ = ‖x - 1‖ * ‖y‖ + ‖y - 1‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ E₁ * (5 / 4) + E₁ :=
            add_le_add (mul_le_mul hx (hu_bounds y hy).2 (norm_nonneg _) hE0) hy
      _ = (9 / 4) * E₁ := by ring
  have ht1 : ‖g₁ * (starRingEnd ℂ u₀ * u₀)‖ ≤ 2 * ‖g₁‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hu0_sq : ‖u₀‖ * ‖u₀‖ ≤ 2 := by nlinarith [(hu_bounds u₀ hu₀).2, norm_nonneg u₀]
    exact (mul_le_mul_of_nonneg_left hu0_sq (norm_nonneg g₁)).trans_eq (mul_comm _ _)
  have ht2 : ‖S * g₀ * (starRingEnd ℂ u₂ * u₁)‖ ≤ 2 * ‖S‖ * ‖g₀‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
    have hu21 : ‖u₂‖ * ‖u₁‖ ≤ 2 := by
      nlinarith [(hu_bounds u₂ hu₂).2, (hu_bounds u₁ hu₁).2, norm_nonneg u₂, norm_nonneg u₁]
    exact (mul_le_mul_of_nonneg_left hu21 (by positivity)).trans_eq (by ring)
  have ht3 : ‖S * ((starRingEnd ℂ u₀ * u₀ - 1) - (starRingEnd ℂ u₂ * u₁ - 1))‖ ≤
      5 * ‖S‖ * E₁ := by
    rw [norm_mul]
    have hsub := (norm_sub_le _ _).trans (add_le_add (hprod_sub u₀ u₀ hu₀ hu₀)
      (hprod_sub u₂ u₁ hu₂ hu₁))
    exact (mul_le_mul_of_nonneg_left
      (hsub.trans (by linarith : (9 / 4) * E₁ + (9 / 4) * E₁ ≤ 5 * E₁))
      (norm_nonneg S)).trans_eq (by ring)
  rw [hid, norm_div]
  have hnum_le : ‖g₁ * (starRingEnd ℂ u₀ * u₀) - S * g₀ * (starRingEnd ℂ u₂ * u₁) +
      S * ((starRingEnd ℂ u₀ * u₀ - 1) - (starRingEnd ℂ u₂ * u₁ - 1))‖ ≤
      2 * ‖g₁‖ + 2 * ‖S‖ * ‖g₀‖ + 5 * ‖S‖ * E₁ := by
    calc
      _ ≤ ‖g₁ * (starRingEnd ℂ u₀ * u₀) - S * g₀ * (starRingEnd ℂ u₂ * u₁)‖ +
            ‖S * ((starRingEnd ℂ u₀ * u₀ - 1) - (starRingEnd ℂ u₂ * u₁ - 1))‖ := norm_add_le _ _
      _ ≤ (‖g₁ * (starRingEnd ℂ u₀ * u₀)‖ + ‖S * g₀ * (starRingEnd ℂ u₂ * u₁)‖) +
            ‖S * ((starRingEnd ℂ u₀ * u₀ - 1) - (starRingEnd ℂ u₂ * u₁ - 1))‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (2 * ‖g₁‖ + 2 * ‖S‖ * ‖g₀‖) + 5 * ‖S‖ * E₁ := add_le_add (add_le_add ht1 ht2) ht3
      _ = 2 * ‖g₁‖ + 2 * ‖S‖ * ‖g₀‖ + 5 * ‖S‖ * E₁ := by ring
  calc
    ‖g₁ * (starRingEnd ℂ u₀ * u₀) - S * g₀ * (starRingEnd ℂ u₂ * u₁) +
        S * ((starRingEnd ℂ u₀ * u₀ - 1) - (starRingEnd ℂ u₂ * u₁ - 1))‖ / ‖D‖
        ≤ (2 * ‖g₁‖ + 2 * ‖S‖ * ‖g₀‖ + 5 * ‖S‖ * E₁) / (27 / 64) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hD_ge
    _ ≤ 3 * (2 * ‖g₁‖ + 2 * ‖S‖ * ‖g₀‖ + 5 * ‖S‖ * E₁) := by
          nlinarith [norm_nonneg g₁, norm_nonneg S, norm_nonneg g₀, hE0]
    _ = 6 * ‖g₁‖ + 6 * ‖S‖ * ‖g₀‖ + 15 * ‖S‖ * E₁ := by ring

private lemma sqrt_le_exp_of_one_le {A : ℝ} (hA : 1 ≤ A) : Real.sqrt A ≤ Real.exp A := by
  have hleA : Real.sqrt A ≤ A := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact hleA.trans ((by linarith : A ≤ A + 1).trans (Real.add_one_le_exp A))

private lemma integral_perturbed_sq_mul_poissonKernel_le
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite)
    {n : ℕ} (hn1 : 1 ≤ n) {a lam : ℂ} (ha : ‖a‖ < 1) (hlam : ‖lam‖ < 1) :
    let P := opucPerturbedPhiStar μ n a
    let ν := perturbedWallMeasure μ n a
    ∫ ξ : Circle,
      (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
        poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤
      17 * (Real.exp (szegoEntropy ν lam) - 1) := by
  intro P ν
  let _ : IsFiniteMeasure ν := isFiniteMeasure_perturbedWallMeasure hsupp hn1 ha
  have hP_ne_c : ∀ ξ : Circle, P.eval (ξ : ℂ) ≠ 0 := fun ξ ↦
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn1 ha
      (Circle.norm_coe ξ).le
  have hker_c : Continuous (fun ξ : Circle ↦ poissonKernel 0 lam (ξ : ℂ)) := by
    have hnot : lam ∉ sphere (0 : ℂ) 1 := fun hm ↦ by
      rw [mem_sphere_zero_iff_norm] at hm; linarith
    exact (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtype_val
      fun ξ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ξ)
  have hc1 : Continuous (fun ξ : Circle ↦ ‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2) :=
    (((continuous_const.div (P.continuous.comp continuous_subtype_val) hP_ne_c).sub
      continuous_const).norm).pow 2
  have hc2 : Continuous (fun ξ : Circle ↦
      ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) :=
    (((((opucPerturbedPhi μ n a).continuous.comp continuous_subtype_val).div
      (P.continuous.comp continuous_subtype_val) hP_ne_c).sub
      (continuous_const.mul (continuous_subtype_val.pow n))).norm).pow 2
  have hint1 : Integrable
      (fun ξ : Circle ↦ ‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure :=
    (hc1.mul hker_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable
      (fun ξ : Circle ↦
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 *
          poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure :=
    (hc2.mul hker_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (fun ξ : Circle ↦ (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
        poissonKernel 0 lam (ξ : ℂ)) =
      fun ξ : Circle ↦ ‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 * poissonKernel 0 lam (ξ : ℂ) +
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2 *
          poissonKernel 0 lam (ξ : ℂ) by ext ξ; ring,
    integral_add hint1 hint2]
  have h1 := integral_norm_sq_perturbedPhiStar_div_sub_one_mul_poissonKernel hsupp hn1 ha hlam
  have h2 := integral_norm_sq_perturbedBlaschke_sub_mul_poissonKernel hsupp hn1 ha hlam
  dsimp [P, ν] at h1 h2 ⊢; linarith

private lemma integral_perturbed_sq_mul_poissonKernel_radial_le
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite)
    {n : ℕ} (hn1 : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) (ζ : Circle)
    {ρ_lam ρ₁ K_rat B_lam : ℝ} (hρ_nn : 0 ≤ ρ_lam) (hρ_le : ρ_lam ≤ ρ₁) (hρ₁_hi : ρ₁ < 1)
    (hratio : 2 * ((1 - ρ_lam) / (1 - ρ₁)) ≤ K_rat) (hK_nn : 0 ≤ K_rat)
    (h_int_lam : ∫ ξ : Circle,
      (‖(opucPerturbedPhiStar μ n a).eval ((ρ_lam : ℂ) * (ζ : ℂ)) /
            (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) -
            perturbedPhase μ n a ((ρ_lam : ℂ) * (ζ : ℂ)) * (ξ : ℂ) ^ n‖ ^ 2) *
        poissonKernel 0 ((ρ_lam : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure ≤ B_lam) :
    ∫ ξ : Circle,
      (‖(opucPerturbedPhiStar μ n a).eval ((ρ_lam : ℂ) * (ζ : ℂ)) /
            (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) -
            perturbedPhase μ n a ((ρ_lam : ℂ) * (ζ : ℂ)) * (ξ : ℂ) ^ n‖ ^ 2) *
        poissonKernel 0 ((ρ₁ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure ≤ K_rat * B_lam := by
  let P := opucPerturbedPhiStar μ n a
  let lam : ℂ := (ρ_lam : ℂ) * (ζ : ℂ)
  have hlam_norm : ‖lam‖ < 1 := by
    dsimp [lam]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_nn,
      Circle.norm_coe ζ, mul_one]; exact hρ_le.trans_lt hρ₁_hi
  have hP_ne_c : ∀ ξ : Circle, P.eval (ξ : ℂ) ≠ 0 := fun ξ ↦
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn1 ha
      (Circle.norm_coe ξ).le
  have hf_cont : Continuous (fun ξ : Circle ↦
      ‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) :=
    ((((continuous_const.div (P.continuous.comp continuous_subtype_val) hP_ne_c).sub
      continuous_const).norm).pow 2).add
    ((((((opucPerturbedPhi μ n a).continuous.comp continuous_subtype_val).div
      (P.continuous.comp continuous_subtype_val) hP_ne_c).sub
      (continuous_const.mul (continuous_subtype_val.pow n))).norm).pow 2)
  have hker_cont : ∀ r_p : ℝ, r_p < 1 → 0 ≤ r_p →
      Continuous (fun ξ : Circle ↦ poissonKernel 0 ((r_p : ℂ) * (ζ : ℂ)) (ξ : ℂ)) :=
    fun r_p hr_lt hr_nn ↦ by
      have hnot : (r_p : ℂ) * (ζ : ℂ) ∉ sphere (0 : ℂ) 1 := fun hm ↦ by
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_nn, Circle.norm_coe ζ, mul_one] at hm; linarith
      exact (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtype_val
        fun ξ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ξ)
  have hint_ρ₁ : Integrable
      (fun ξ : Circle ↦
        (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
          ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
          poissonKernel 0 ((ρ₁ : ℂ) * (ζ : ℂ)) (ξ : ℂ))
      circleLebesgueMeasure :=
    (hf_cont.mul (hker_cont ρ₁ hρ₁_hi (hρ_nn.trans hρ_le))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ρlam : Integrable
      (fun ξ : Circle ↦
        (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
          ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
          poissonKernel 0 lam (ξ : ℂ))
      circleLebesgueMeasure :=
    (hf_cont.mul (hker_cont ρ_lam (hρ_le.trans_lt hρ₁_hi) hρ_nn)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ ξ : Circle,
      (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
        poissonKernel 0 ((ρ₁ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure ≤
      ∫ ξ : Circle, K_rat *
        ((‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
          ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
          poissonKernel 0 lam (ξ : ℂ)) ∂circleLebesgueMeasure := by
    refine integral_mono hint_ρ₁ (hint_ρlam.const_mul K_rat) fun ξ ↦ ?_
    have hpk_nn : 0 ≤ poissonKernel 0 lam (ξ : ℂ) :=
      TauCeti.poissonKernel_nonneg
        (by rw [sub_zero, sub_zero, Circle.norm_coe ξ]; exact hlam_norm.le)
    have hpk := (poissonKernel_radial_le_of_le ζ ξ hρ_nn hρ_le hρ₁_hi).trans
      (mul_le_mul_of_nonneg_right hratio hpk_nn)
    dsimp only
    calc
      (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
          ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
          poissonKernel 0 ((ρ₁ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
          ≤ (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
              ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
              (K_rat * poissonKernel 0 lam (ξ : ℂ)) :=
            mul_le_mul_of_nonneg_left hpk (by positivity)
      _ = K_rat * ((‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
            ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
            poissonKernel 0 lam (ξ : ℂ)) := by ring
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left h_int_lam hK_nn)

private lemma ratio_id_opucReproKernel (μ : Measure Circle) {n : ℕ} (hn1 : 1 ≤ n)
    (a lam : ℂ) (ζ : Circle) (w₁ w₂ : ℂ)
    (hp₁ : (opucPerturbedPhiStar μ n a).eval w₁ ≠ 0)
    (hp₂ : (opucPerturbedPhiStar μ n a).eval w₂ ≠ 0)
    (hp₀ : (opucPerturbedPhiStar μ n a).eval (ζ : ℂ) ≠ 0)
    (hPlam_ne : (opucPerturbedPhiStar μ n a).eval lam ≠ 0)
    (hG_ζζ_14 : ‖desingKernelError μ n a (ζ : ℂ) (ζ : ℂ)‖ ≤ 1 / 4) :
    let P := opucPerturbedPhiStar μ n a
    opucReproKernel μ n w₁ w₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) =
      ((freeReproKernelRatio n w₁ w₂ + desingKernelError μ n a w₁ w₂) /
        (1 + desingKernelError μ n a (ζ : ℂ) (ζ : ℂ))) *
        ((starRingEnd ℂ (P.eval lam / P.eval (ζ : ℂ)) * (P.eval lam / P.eval (ζ : ℂ))) /
          (starRingEnd ℂ (P.eval lam / P.eval w₂) * (P.eval lam / P.eval w₁))) := by
  intro P
  have hS_ζζ : freeReproKernelRatio n (ζ : ℂ) (ζ : ℂ) = 1 := by
    rw [freeReproKernelRatio_def, opucReproKernel_circleLebesgueMeasure_self_circle,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hK_eq : ∀ z₁ z₂ : ℂ, P.eval z₁ ≠ 0 → P.eval z₂ ≠ 0 →
      opucReproKernel μ n z₁ z₂ =
        (freeReproKernelRatio n z₁ z₂ + desingKernelError μ n a z₁ z₂) *
          ((n : ℂ) * starRingEnd ℂ (P.eval z₂) * P.eval z₁) := fun z₁ z₂ hz₁ hz₂ ↦ by
    have hd_ne : (n : ℂ) * starRingEnd ℂ (P.eval z₂) * P.eval z₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hz₂)) hz₁
    rw [desingKernelError_def]
    change opucReproKernel μ n z₁ z₂ =
      (freeReproKernelRatio n z₁ z₂ +
        (opucReproKernel μ n z₁ z₂ / ((n : ℂ) * starRingEnd ℂ (P.eval z₂) * P.eval z₁) -
          freeReproKernelRatio n z₁ z₂)) * ((n : ℂ) * starRingEnd ℂ (P.eval z₂) * P.eval z₁)
    rw [add_sub_cancel, div_mul_cancel₀ _ hd_ne]
  have h1g_ne : 1 + desingKernelError μ n a (ζ : ℂ) (ζ : ℂ) ≠ 0 := by
    have h1 := norm_sub_norm_le 1 (-desingKernelError μ n a (ζ : ℂ) (ζ : ℂ))
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1
    exact norm_ne_zero_iff.mp (by linarith [hG_ζζ_14])
  rw [hK_eq w₁ w₂ hp₁ hp₂, hK_eq (ζ : ℂ) (ζ : ℂ) hp₀ hp₀, hS_ζζ]
  have hc : ∀ c : ℂ, c ≠ 0 → starRingEnd ℂ c ≠ 0 := fun c hc0 ↦
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hc0
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [P]
  simp only [map_div₀]
  field_simp [hn_c, hp₁, hp₂, hp₀, hPlam_ne, hc _ hp₂, hc _ hp₀, hc _ hPlam_ne, h1g_ne]

/-- Core-scale quantitative universality estimate (`4 / (5 * n) ≤ δ₀ ≤ A / n`): there exists an
absolute constant `C_core > 0` such that for every `A ≥ 1`, there exists `ε₀ > 0` depending only on
`A` such that for any Szegő probability measure `μ` on `Circle`, `10 * A ≤ n`, `ζ : Circle`, and
`4 / (5 * n) ≤ δ₀ ≤ A / n` with `szegoEntropy μ ((1 - (5 / 8) * δ₀) * ζ) ≤ ε₀`, all pairs
`w₁, w₂ ∈ closedBall ζ δ₀` satisfy
`‖opucReproKernel μ n w₁ w₂ / opucReproKernel μ n ζ ζ - freeReproKernelRatio n w₁ w₂‖ ≤`
`C_core * exp (4 * A) * √(szegoEntropy μ ((1 - (5 / 8) * δ₀) * ζ))`. -/
theorem universality_rate_core_scale :
    ∃ C_core : ℝ, 0 < C_core ∧ ∀ (A : ℝ), 1 ≤ A → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (μ : Measure Circle) [IsProbabilityMeasure μ], IsSzegoMeasure μ →
        ∀ (n : ℕ), 10 * A ≤ (n : ℝ) →
          ∀ (ζ : Circle) (δ₀ : ℝ),
            4 / (5 * (n : ℝ)) ≤ δ₀ → δ₀ ≤ A / (n : ℝ) →
            szegoEntropy μ (((1 - (5 / 8) * δ₀ : ℝ) : ℂ) * (ζ : ℂ)) ≤ ε₀ →
            ∀ w₁ ∈ closedBall (ζ : ℂ) δ₀, ∀ w₂ ∈ closedBall (ζ : ℂ) δ₀,
              ‖opucReproKernel μ n w₁ w₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
                  freeReproKernelRatio n w₁ w₂‖ ≤
                C_core * Real.exp (4 * A) *
                  Real.sqrt (szegoEntropy μ (((1 - (5 / 8) * δ₀ : ℝ) : ℂ) * (ζ : ℂ))) := by
  obtain ⟨C₀, hC₀_pos, hClosedBall⟩ := closedBall_perturbed_bounds
  set K₁ : ℝ := 4 * Real.sqrt C₀ * Real.sqrt 17
  set K₂ : ℝ := 108 * K₁
  set K₃ : ℝ := 108 * Real.exp (23 / 20) * (4 * Real.sqrt C₀ * Real.exp (11 / 5) * Real.sqrt 43)
  set C_core : ℝ := (6 * K₂ + 6 * K₃ + 15 * K₁) * Real.sqrt 2
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₃_pos : 0 < K₃ := by positivity
  have hC_core_pos : 0 < C_core := by positivity
  refine ⟨C_core, hC_core_pos, fun A hA ↦ ?_⟩
  set η_lim : ℝ := min (min ((1 / 16 / (Real.sqrt (C₀ * 17) * Real.exp ((11 / 4) * A))) ^ 2)
      ((1 / 16 / (Real.sqrt (C₀ * (85 / 2) * A) * Real.exp (11 / 5))) ^ 2))
    (min ((1 / (4 * K₁ * Real.exp (4 * A))) ^ 2) ((1 / (4 * K₃ * Real.exp A)) ^ 2))
  have hη_lim_pos : 0 < η_lim := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  set ε₀ : ℝ := min 1 (η_lim / 2)
  refine ⟨ε₀, lt_min zero_lt_one (half_pos hη_lim_pos), ?_⟩
  intro μ _ hμ n hnA ζ δ₀ hδ_lo hδ_hi h_ent_le w₁ hw₁ w₂ hw₂
  have hsupp : μ.support.Infinite := hμ.infinite_support
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by
    have h10 : (10 : ℝ) ≤ n := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hAn_le : A / (n : ℝ) ≤ 1 / 10 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have hδ0 : 0 < δ₀ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ10 : δ₀ ≤ 1 / 10 := hδ_hi.trans hAn_le
  set ρ_lam : ℝ := 1 - (5 / 8) * δ₀
  have hρ_lo : 7 / 8 ≤ ρ_lam := by dsimp [ρ_lam]; linarith
  have hρ_hi : ρ_lam < 1 := by dsimp [ρ_lam]; linarith
  set lam : ℂ := (ρ_lam : ℂ) * (ζ : ℂ)
  have hlam_norm : ‖lam‖ < 1 := by
    dsimp [lam]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Circle.norm_coe ζ, mul_one]; exact hρ_hi
  set a : ℂ := perturbedWallParam μ n lam
  have ha : ‖a‖ < 1 := norm_perturbedWallParam_lt_one hsupp n hlam_norm
  let ν := perturbedWallMeasure μ n a
  let _ : IsFiniteMeasure ν := isFiniteMeasure_perturbedWallMeasure hsupp hn1 ha
  have hν_sz : IsSzegoMeasure ν := isSzegoMeasure_perturbedWallMeasure hsupp hn1 ha
  have hν_ent_nn : 0 ≤ szegoEntropy ν lam := szegoEntropy_nonneg hν_sz hlam_norm
  have hν_ent_le : szegoEntropy ν lam ≤ szegoEntropy μ lam :=
    szegoEntropy_perturbedWallMeasure_le hμ hn1 hlam_norm
  set η : ℝ := Real.exp (szegoEntropy ν lam) - 1
  have hη_nn : 0 ≤ η := sub_nonneg.mpr (Real.one_le_exp hν_ent_nn)
  have hη_le_two : η ≤ 2 * szegoEntropy μ lam :=
    (exp_sub_one_le_two_mul hν_ent_nn (hν_ent_le.trans (h_ent_le.trans (min_le_left _ _)))).trans
      (mul_le_mul_of_nonneg_left hν_ent_le zero_le_two)
  have hη_le_lim : η ≤ η_lim := by
    linarith [hη_le_two, h_ent_le.trans (min_le_right 1 (η_lim / 2))]
  have hsqrt_η_le : Real.sqrt η ≤ Real.sqrt 2 * Real.sqrt (szegoEntropy μ lam) := by
    rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hη_le_two
  let P := opucPerturbedPhiStar μ n a
  have h_int_lam : ∫ ξ : Circle,
      (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
        poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤ 17 * η :=
    integral_perturbed_sq_mul_poissonKernel_le hsupp hn1 ha hlam_norm
  -- Step 1: Bounds at `ρ_lam = 1 - (5 / 8) * δ₀` (`1 - r = (5 / 4) * δ₀`)
  have hr_pow_ge : (Real.exp ((11 / 8) * A))⁻¹ ≤ (2 * ρ_lam - 1) ^ n := by
    rw [← Real.exp_neg]
    have h1r : 1 - (2 * ρ_lam - 1) = (5 / 4) * δ₀ := by dsimp [ρ_lam]; ring
    have hx_le : (5 / 4) * δ₀ ≤ 1 / 8 := by linarith
    have hexp1 := exp_neg_eleven_tenths_mul_le_one_sub (by positivity : 0 ≤ (5 / 4) * δ₀) hx_le
    have hstep : Real.exp (-(11 / 8) * (A / (n : ℝ))) ≤ 2 * ρ_lam - 1 := by
      have hm : -(11 / 8) * (A / (n : ℝ)) ≤ -(11 / 10) * ((5 / 4) * δ₀) := by linarith [hδ_hi]
      exact (Real.exp_le_exp.mpr hm).trans (by linarith [h1r, hexp1])
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep n
    rwa [← Real.exp_nat_mul, show (n : ℝ) * (-(11 / 8) * (A / (n : ℝ))) = -((11 / 8) * A) by
      field_simp [hn_pos.ne']] at hpow
  have hsmall₁ : Real.sqrt (C₀ * (17 * η)) * (Real.exp ((11 / 8) * A)) ^ 2 ≤ 1 / 16 := by
    have h1 : η ≤ (1 / 16 / (Real.sqrt (C₀ * 17) * Real.exp ((11 / 4) * A))) ^ 2 :=
      hη_le_lim.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at hrt
    have hexp_sq : (Real.exp ((11 / 8) * A)) ^ 2 = Real.exp ((11 / 4) * A) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [show C₀ * (17 * η) = (C₀ * 17) * η by ring, Real.sqrt_mul (by positivity), hexp_sq,
      mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hrt (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hbds₁ := hClosedBall hsupp hn1 ha hlam_norm ζ hρ_lo hρ_hi
    (Real.one_le_exp (by positivity)) hr_pow_ge (by positivity) hsmall₁ h_int_lam
  have hR_eq₁ : (23 / 25) * (1 - (2 * ρ_lam - 1)) = (23 / 20) * δ₀ := by dsimp [ρ_lam]; ring
  rw [hR_eq₁] at hbds₁
  have hb_bd₁ : ∀ z ∈ closedBall (ζ : ℂ) ((23 / 20) * δ₀),
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤
        K₁ * Real.exp ((11 / 4) * A) * Real.sqrt η ∧
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤ 1 := fun z hz ↦
    ⟨((hbds₁ z hz).2.1).trans_eq (by
      rw [show (Real.exp ((11 / 8) * A)) ^ 2 = Real.exp ((11 / 4) * A) by
        rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_mul (by norm_num)]
      dsimp [K₁]; ring),
     ((hbds₁ z hz).2.2.2.1).trans (by norm_num)⟩
  have hG_main := norm_desingKernelError_le_on_closedBall hsupp hn1 ha hlam_norm ζ hδ_lo hδ_hi
    hδ10 (by positivity) (fun z hz ↦ (hbds₁ z hz).1) hb_bd₁ w₁ hw₁ w₂ hw₂
  have hG_w12 : ‖desingKernelError μ n a w₁ w₂‖ ≤ K₂ * Real.exp (4 * A) * Real.sqrt η := by
    refine hG_main.trans ?_
    have hexp_le : Real.exp ((23 / 20) * A) * Real.exp ((11 / 4) * A) ≤ Real.exp (4 * A) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc
      108 * Real.exp ((23 / 20) * A) * (K₁ * Real.exp ((11 / 4) * A) * Real.sqrt η)
          = K₂ * (Real.exp ((23 / 20) * A) * Real.exp ((11 / 4) * A)) * Real.sqrt η := by
            dsimp [K₂]; ring
      _ ≤ K₂ * Real.exp (4 * A) * Real.sqrt η := by gcongr
  -- Step 2: Diagonal error `G(ζ, ζ)` via companion radius `ρ₁ = 1 - 1 / (2 * n)` for the SAME `a`
  set ρ₁ : ℝ := 1 - 1 / (2 * (n : ℝ))
  have h1_2n : 1 / (2 * (n : ℝ)) ≤ 1 / 20 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hρ₁_lo : 7 / 8 ≤ ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_hi : ρ₁ < 1 := by dsimp [ρ₁]; linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
  have hρ_le_ρ₁ : ρ_lam ≤ ρ₁ := by
    have h2 : 1 / (2 * (n : ℝ)) = (5 / 8) * (4 / (5 * (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    dsimp [ρ_lam, ρ₁]; linarith [hδ_lo]
  have hratio_ρ : 2 * ((1 - ρ_lam) / (1 - ρ₁)) ≤ (5 / 2) * A := by
    have h1 : 1 - ρ_lam = (5 / 8) * δ₀ := by dsimp [ρ_lam]; ring
    have h2 : 1 - ρ₁ = 1 / (2 * (n : ℝ)) := by dsimp [ρ₁]; ring
    rw [h1, h2]
    have h3 : (5 / 8) * δ₀ / (1 / (2 * (n : ℝ))) = (5 / 4) * (δ₀ * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [h3]
    have h4 : δ₀ * (n : ℝ) ≤ A := (le_div_iff₀ hn_pos).mp hδ_hi
    linarith
  have h_int_lam₁ : ∫ ξ : Circle,
      (‖P.eval lam / P.eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) - perturbedPhase μ n a lam * (ξ : ℂ) ^ n‖ ^ 2) *
        poissonKernel 0 ((ρ₁ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure ≤
      (85 / 2) * A * η :=
    (integral_perturbed_sq_mul_poissonKernel_radial_le hsupp hn1 ha ζ (by linarith) hρ_le_ρ₁
      hρ₁_hi hratio_ρ (by positivity) h_int_lam).trans_eq (by ring)
  have hr₁_pow_ge : (Real.exp (11 / 10))⁻¹ ≤ (2 * ρ₁ - 1) ^ n := by
    rw [← Real.exp_neg]
    have h1r₁ : 2 * ρ₁ - 1 = 1 - 1 / (n : ℝ) := by dsimp [ρ₁]; field_simp [hn_pos.ne']; ring
    rw [h1r₁]
    have h1n_le : 1 / (n : ℝ) ≤ 1 / 8 := by
      linarith [hAn_le, div_le_div_of_nonneg_right hA hn_pos.le]
    have hexp := exp_neg_eleven_tenths_mul_le_one_sub (by positivity : 0 ≤ 1 / (n : ℝ)) h1n_le
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp n
    rwa [← Real.exp_nat_mul, show (n : ℝ) * (-(11 / 10) * (1 / (n : ℝ))) = -(11 / 10) by
      field_simp [hn_pos.ne']] at hpow
  have hsmall₂ : Real.sqrt (C₀ * ((85 / 2) * A * η)) * (Real.exp (11 / 10)) ^ 2 ≤ 1 / 16 := by
    have h1 : η ≤ (1 / 16 / (Real.sqrt (C₀ * (85 / 2) * A) * Real.exp (11 / 5))) ^ 2 :=
      hη_le_lim.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at hrt
    have hexp_sq : (Real.exp (11 / 10)) ^ 2 = Real.exp (11 / 5) := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [show C₀ * ((85 / 2) * A * η) = (C₀ * (85 / 2) * A) * η by ring,
      Real.sqrt_mul (by positivity), hexp_sq, mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hrt (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hbds₂ := hClosedBall hsupp hn1 ha hlam_norm ζ hρ₁_lo hρ₁_hi
    (Real.one_le_exp (by positivity)) hr₁_pow_ge (by positivity) hsmall₂ h_int_lam₁
  have hR_eq₂ : (23 / 25) * (1 - (2 * ρ₁ - 1)) = (23 / 20) * (4 / (5 * (n : ℝ))) := by
    dsimp [ρ₁]; field_simp [hn_pos.ne']; ring
  rw [hR_eq₂] at hbds₂
  have hζ_mem : (ζ : ℂ) ∈ closedBall (ζ : ℂ) (4 / (5 * (n : ℝ))) :=
    mem_closedBall_self (by positivity)
  have h45_le_1n : 4 / (5 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
  have hb_bd₂ : ∀ z ∈ closedBall (ζ : ℂ) ((23 / 20) * (4 / (5 * (n : ℝ)))),
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤
        (4 * Real.sqrt C₀ * Real.exp (11 / 5) * Real.sqrt 43) * Real.exp A * Real.sqrt η ∧
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam * z ^ n‖ ≤ 1 := fun z hz ↦
    ⟨((hbds₂ z hz).2.1).trans (by
      have hexp_sq : (Real.exp (11 / 10)) ^ 2 = Real.exp (11 / 5) := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [hexp_sq, Real.sqrt_mul (by positivity : 0 ≤ (85 / 2) * A),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 85 / 2)]
      have h85 : Real.sqrt (85 / 2) ≤ Real.sqrt 43 := Real.sqrt_le_sqrt (by norm_num)
      have hsqrtA : Real.sqrt A ≤ Real.exp A := sqrt_le_exp_of_one_le hA
      calc
        4 * Real.sqrt C₀ * Real.exp (11 / 5) *
            (Real.sqrt (85 / 2) * Real.sqrt A * Real.sqrt η)
            ≤ 4 * Real.sqrt C₀ * Real.exp (11 / 5) *
                (Real.sqrt 43 * Real.exp A * Real.sqrt η) := by gcongr
        _ = (4 * Real.sqrt C₀ * Real.exp (11 / 5) * Real.sqrt 43) *
              Real.exp A * Real.sqrt η := by ring),
     ((hbds₂ z hz).2.2.2.1).trans (by norm_num)⟩
  have hG_diag_raw := norm_desingKernelError_le_on_closedBall hsupp hn1 ha hlam_norm ζ le_rfl
    h45_le_1n (by linarith [hδ_lo, hδ10]) zero_le_one
    (fun z hz ↦ (hbds₂ z hz).1) hb_bd₂ (ζ : ℂ) hζ_mem (ζ : ℂ) hζ_mem
  have hG_ζζ : ‖desingKernelError μ n a (ζ : ℂ) (ζ : ℂ)‖ ≤ K₃ * Real.exp A * Real.sqrt η := by
    refine hG_diag_raw.trans_eq ?_
    rw [mul_one]; dsimp [K₃]; ring
  have hG_ζζ_14 : ‖desingKernelError μ n a (ζ : ℂ) (ζ : ℂ)‖ ≤ 1 / 4 := by
    have h1 : η ≤ (1 / (4 * K₃ * Real.exp A)) ^ 2 :=
      hη_le_lim.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at hrt
    exact hG_ζζ.trans ((mul_le_mul_of_nonneg_left hrt (by positivity)).trans_eq
      (by field_simp [hK₃_pos.ne']))
  -- Step 3: Assemble the kernel ratio bound
  have hw₁_out : w₁ ∈ closedBall (ζ : ℂ) ((23 / 20) * δ₀) :=
    closedBall_subset_closedBall (by linarith [hδ0]) hw₁
  have hw₂_out : w₂ ∈ closedBall (ζ : ℂ) ((23 / 20) * δ₀) :=
    closedBall_subset_closedBall (by linarith [hδ0]) hw₂
  have hζ_out : (ζ : ℂ) ∈ closedBall (ζ : ℂ) ((23 / 20) * δ₀) :=
    mem_closedBall_self (by linarith [hδ0])
  set E₁ : ℝ := K₁ * Real.exp ((11 / 8) * A) * Real.sqrt η
  have hE₁_14 : E₁ ≤ 1 / 4 := by
    have h1 : η ≤ (1 / (4 * K₁ * Real.exp (4 * A))) ^ 2 :=
      hη_le_lim.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at hrt
    have hexp_le : Real.exp ((11 / 8) * A) ≤ Real.exp (4 * A) := Real.exp_le_exp.mpr (by linarith)
    calc
      K₁ * Real.exp ((11 / 8) * A) * Real.sqrt η
          ≤ K₁ * Real.exp (4 * A) * (1 / (4 * K₁ * Real.exp (4 * A))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK₁_pos.le) hrt (Real.sqrt_nonneg _)
              (by positivity)
      _ = 1 / 4 := by field_simp [hK₁_pos.ne']
  have hu_bd : ∀ z ∈ closedBall (ζ : ℂ) ((23 / 20) * δ₀), ‖P.eval lam / P.eval z - 1‖ ≤ E₁ :=
    fun z hz ↦ ((hbds₁ z hz).2.2.1).trans_eq (by
      rw [Real.sqrt_mul (by norm_num)]; dsimp [E₁, K₁]; ring)
  have hPlam_ne : P.eval lam ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn1 ha hlam_norm.le
  rw [ratio_id_opucReproKernel μ hn1 a lam ζ w₁ w₂
    ((hbds₁ w₁ hw₁_out).1) ((hbds₁ w₂ hw₂_out).1) ((hbds₁ (ζ : ℂ) hζ_out).1) hPlam_ne hG_ζζ_14]
  have hcomb := norm_ratio_perturbation_sub_le (S := freeReproKernelRatio n w₁ w₂)
    (g₁ := desingKernelError μ n a w₁ w₂) hE₁_14 hG_ζζ_14 (hu_bd w₁ hw₁_out)
    (hu_bd w₂ hw₂_out) (hu_bd (ζ : ℂ) hζ_out)
  have hS_bd : ‖freeReproKernelRatio n w₁ w₂‖ ≤ Real.exp (2 * A) :=
    norm_freeReproKernelRatio_le_exp_two_mul hn1 ζ (by linarith)
      (closedBall_subset_closedBall hδ_hi hw₁) (closedBall_subset_closedBall hδ_hi hw₂)
  have hexp3_le4 : Real.exp (2 * A) * Real.exp A ≤ Real.exp (4 * A) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp27_le4 : Real.exp (2 * A) * Real.exp ((11 / 8) * A) ≤ Real.exp (4 * A) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h_eta_bd : 6 * ‖desingKernelError μ n a w₁ w₂‖ +
      6 * ‖freeReproKernelRatio n w₁ w₂‖ * ‖desingKernelError μ n a (ζ : ℂ) (ζ : ℂ)‖ +
      15 * ‖freeReproKernelRatio n w₁ w₂‖ * E₁ ≤
      (6 * K₂ + 6 * K₃ + 15 * K₁) * Real.exp (4 * A) * Real.sqrt η := by
    have ht2 : ‖freeReproKernelRatio n w₁ w₂‖ * ‖desingKernelError μ n a (ζ : ℂ) (ζ : ℂ)‖ ≤
        K₃ * Real.exp (4 * A) * Real.sqrt η := by
      calc
        ‖freeReproKernelRatio n w₁ w₂‖ * ‖desingKernelError μ n a (ζ : ℂ) (ζ : ℂ)‖
            ≤ Real.exp (2 * A) * (K₃ * Real.exp A * Real.sqrt η) :=
              mul_le_mul hS_bd hG_ζζ (norm_nonneg _) (by positivity)
        _ = K₃ * (Real.exp (2 * A) * Real.exp A) * Real.sqrt η := by ring
        _ ≤ K₃ * Real.exp (4 * A) * Real.sqrt η := by gcongr
    have ht3 : ‖freeReproKernelRatio n w₁ w₂‖ * E₁ ≤ K₁ * Real.exp (4 * A) * Real.sqrt η := by
      calc
        ‖freeReproKernelRatio n w₁ w₂‖ * (K₁ * Real.exp ((11 / 8) * A) * Real.sqrt η)
            ≤ Real.exp (2 * A) * (K₁ * Real.exp ((11 / 8) * A) * Real.sqrt η) :=
              mul_le_mul_of_nonneg_right hS_bd (by positivity)
        _ = K₁ * (Real.exp (2 * A) * Real.exp ((11 / 8) * A)) * Real.sqrt η := by ring
        _ ≤ K₁ * Real.exp (4 * A) * Real.sqrt η := by gcongr
    linarith [hG_w12]
  exact (hcomb.trans h_eta_bd).trans
    ((mul_le_mul_of_nonneg_left hsqrt_η_le (by positivity)).trans_eq (by dsimp [C_core]; ring))

end DesingularizedErrorAndCoreScale

end Papers.arxiv_2306_13722

end
