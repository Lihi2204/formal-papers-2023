module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Exact Spherical Angular Moments on $\mathbb{S}^2$

This module formalizes exact spherical angular integration on $\mathbb{S}^2$ up to fourth-order
monomials and half-range normal moments needed for the Method of Manufactured Solutions (MMS)
angular moment evaluations in Samuel Olivier and Terry S. Haut, *High-Order Mixed Finite Element
Variable Eddington Factor Methods* (`arXiv:2301.04758`, Section 7.1).

## Main declarations

* `Papers.arxiv_2301_04758.sphereDir`, `Papers.arxiv_2301_04758.sphereDir_norm_sq`
* `Papers.arxiv_2301_04758.sphereIntegral`, `Papers.arxiv_2301_04758.sphereIntegral_separable`,
  `Papers.arxiv_2301_04758.sphereIntegral_sum_mono`
* `Papers.arxiv_2301_04758.sphereIntegral_const_one`,
  `Papers.arxiv_2301_04758.sphereIntegral_coord`,
  `Papers.arxiv_2301_04758.sphereIntegral_mul_coord`,
  `Papers.arxiv_2301_04758.sphereIntegral_mul_three_coord`
* `Papers.arxiv_2301_04758.sphereIntegral_coord_zero_pow_four`,
  `Papers.arxiv_2301_04758.sphereIntegral_coord_one_pow_four`,
  `Papers.arxiv_2301_04758.sphereIntegral_coord_zero_sq_mul_coord_one_sq`,
  `Papers.arxiv_2301_04758.sphereIntegral_coord_zero_pow_three_mul_coord_one`,
  `Papers.arxiv_2301_04758.sphereIntegral_coord_zero_mul_coord_one_pow_three`
* `Papers.arxiv_2301_04758.sphereIntegral_mono_odd_left`,
  `Papers.arxiv_2301_04758.sphereIntegral_mono_odd_right`,
  `Papers.arxiv_2301_04758.sphereIntegral_abs_dotProduct`,
  `Papers.arxiv_2301_04758.isotropic_boundaryFactor`,
  `Papers.arxiv_2301_04758.phi_integral_abs_cos_sub`,
  `Papers.arxiv_2301_04758.phi_integral_abs_cos_sub_mul_cos`,
  `Papers.arxiv_2301_04758.phi_integral_abs_cos_sub_mul_sin`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`), Section 7.1
  (–, lines 1120–1159, 1209): exact angular integration of
  polynomial and arbitrary-normal half-range $|\mathbf{\Omega}\cdot\mathbf{n}|$ integrands over
  $\mathbb{S}^2$.
-/

@[expose] public section

namespace Papers.arxiv_2301_04758

section SphericalMoments

/-- Spherical parameterization of $\mathbb{S}^2 \subset \mathbb{R}^3$:
$\hat{\Omega}(\theta, \varphi) = (\sin\theta\cos\varphi, \sin\theta\sin\varphi, \cos\theta)$. -/
noncomputable def sphereDir (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Definitional unfolding of `sphereDir`. -/
theorem sphereDir_def (θ φ : ℝ) :
    sphereDir θ φ = ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := rfl

/-- First Cartesian coordinate of `sphereDir θ φ`. -/
@[simp] theorem sphereDir_zero (θ φ : ℝ) : sphereDir θ φ 0 = Real.sin θ * Real.cos φ := rfl

/-- Second Cartesian coordinate of `sphereDir θ φ`. -/
@[simp] theorem sphereDir_one (θ φ : ℝ) : sphereDir θ φ 1 = Real.sin θ * Real.sin φ := rfl

/-- Third Cartesian coordinate of `sphereDir θ φ`. -/
@[simp] theorem sphereDir_two (θ φ : ℝ) : sphereDir θ φ 2 = Real.cos θ := rfl

/-- Every `sphereDir θ φ` is a unit vector on $\mathbb{S}^2$. -/
theorem sphereDir_norm_sq (θ φ : ℝ) :
    (sphereDir θ φ 0) ^ 2 + (sphereDir θ φ 1) ^ 2 + (sphereDir θ φ 2) ^ 2 = 1 := by
  simp only [sphereDir_zero, sphereDir_one, sphereDir_two]
  calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
      = Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos θ ^ 2 := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq]

/-- Angular integral over $\mathbb{S}^2$ in spherical coordinates. -/
noncomputable def sphereIntegral (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (sphereDir θ φ) * Real.sin θ

/-- Definitional unfolding of `sphereIntegral`. -/
theorem sphereIntegral_def (f : (Fin 3 → ℝ) → ℝ) :
    sphereIntegral f =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (sphereDir θ φ) * Real.sin θ :=
  rfl

/-- Iterated spherical-coordinate integral of a separable function factors into polar and azimuthal
integrals. -/
theorem sphereIntegral_separable (g h : ℝ → ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ * h φ) =
      (∫ θ in (0 : ℝ)..Real.pi, g θ) * (∫ φ in (0 : ℝ)..(2 * Real.pi), h φ) := by
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

private lemma sphereIntegral_mono_eq (a b : ℕ) :
    sphereIntegral (fun Ω ↦ (Ω 0) ^ a * (Ω 1) ^ b) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (a + b + 1)) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ a * Real.sin φ ^ b) := by
  rw [sphereIntegral_def]
  have h : ∀ θ φ, ((sphereDir θ φ 0) ^ a * (sphereDir θ φ 1) ^ b) * Real.sin θ =
      Real.sin θ ^ (a + b + 1) * (Real.cos φ ^ a * Real.sin φ ^ b) := fun θ φ ↦ by
    simp only [sphereDir_zero, sphereDir_one, mul_pow, pow_add, pow_one]; ring
  simp_rw [h, sphereIntegral_separable]

/-- Linearity of `sphereIntegral` on finite linear combinations of planar monomials
$\Omega_0^{a_k} \Omega_1^{b_k}$. -/
theorem sphereIntegral_sum_mono {κ : Type*} (s : Finset κ) (c : κ → ℝ) (a b : κ → ℕ) :
    sphereIntegral (fun Ω ↦ ∑ k ∈ s, c k * ((Ω 0) ^ (a k) * (Ω 1) ^ (b k))) =
      ∑ k ∈ s, c k * sphereIntegral (fun Ω ↦ (Ω 0) ^ (a k) * (Ω 1) ^ (b k)) := by
  classical
  have hinner : ∀ (u : Finset κ) (θ : ℝ),
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ u, c k * ((sphereDir θ φ 0) ^ a k * (sphereDir θ φ 1) ^ b k)) * Real.sin θ) =
      ∑ k ∈ u, (c k * Real.sin θ ^ (a k + b k + 1)) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ a k * Real.sin φ ^ b k) := fun u θ ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | insert k₀ t hk₀ ih =>
      have ht0 : ∀ φ,
          c k₀ * ((sphereDir θ φ 0) ^ a k₀ * (sphereDir θ φ 1) ^ b k₀) * Real.sin θ =
            (c k₀ * Real.sin θ ^ (a k₀ + b k₀ + 1)) *
              (Real.cos φ ^ a k₀ * Real.sin φ ^ b k₀) := fun φ ↦ by
        simp only [sphereDir_zero, sphereDir_one, mul_pow, pow_add, pow_one]; ring
      have htt : ∀ φ,
          (∑ k ∈ t, c k * ((sphereDir θ φ 0) ^ a k * (sphereDir θ φ 1) ^ b k)) * Real.sin θ =
            ∑ k ∈ t, (c k * Real.sin θ ^ (a k + b k + 1)) *
              (Real.cos φ ^ a k * Real.sin φ ^ b k) := fun φ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [sphereDir_zero, sphereDir_one, mul_pow, pow_add, pow_one]; ring
      simp_rw [Finset.sum_insert hk₀, add_mul]; rw [intervalIntegral.integral_add, ih]
      · congr 1; simp_rw [ht0, intervalIntegral.integral_const_mul]
      · simp_rw [ht0]; exact Continuous.intervalIntegrable (by fun_prop) _ _
      · simp_rw [htt]; exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [sphereIntegral_def]; simp_rw [hinner s]
  induction s using Finset.induction_on with
  | empty => simp
  | insert k₀ t hk₀ ih =>
    simp_rw [Finset.sum_insert hk₀]; rw [intervalIntegral.integral_add, ih]
    · congr 1; rw [sphereIntegral_mono_eq]
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma integral_sin_pow_five_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 5 = 16 / 15 := by
  have h := integral_sin_pow_odd (n := 2); norm_num [Finset.prod_range_succ] at h; exact h

private lemma integral_cos_sq_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 = Real.pi := by
  rw [integral_cos_sq, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]; ring

private lemma integral_sin_sq_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 = Real.pi := by
  rw [integral_sin_sq, Real.sin_two_pi, Real.cos_two_pi, Real.cos_zero, Real.sin_zero]; ring

private lemma sphereIntegral_mono_eq_zero_of_phi (a b : ℕ)
    (hphi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ a * Real.sin φ ^ b = 0) :
    sphereIntegral (fun Ω ↦ (Ω 0) ^ a * (Ω 1) ^ b) = 0 := by
  rw [sphereIntegral_mono_eq, hphi]; simp

private lemma phi_integral_odd_sin (a k : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ a * Real.sin φ ^ (2 * k + 1) = 0 := by
  have h := integral_sin_pow_odd_mul_cos_pow (a := 0) (b := 2 * Real.pi) k a
  rw [Real.cos_two_pi, Real.cos_zero, intervalIntegral.integral_same] at h
  rwa [show (fun φ ↦ Real.cos φ ^ a * Real.sin φ ^ (2 * k + 1)) =
    fun φ ↦ Real.sin φ ^ (2 * k + 1) * Real.cos φ ^ a by ext φ; ring]

private lemma phi_integral_odd_cos (m b : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (2 * m + 1) * Real.sin φ ^ b = 0 := by
  have h := integral_sin_pow_mul_cos_pow_odd (a := 0) (b := 2 * Real.pi) b m
  rw [Real.sin_zero, Real.sin_two_pi, intervalIntegral.integral_same] at h
  rwa [show (fun φ ↦ Real.cos φ ^ (2 * m + 1) * Real.sin φ ^ b) =
    fun φ ↦ Real.sin φ ^ b * Real.cos φ ^ (2 * m + 1) by ext φ; ring]

/-- Any planar monomial with an odd power of $\Omega_0$ has vanishing integral over $\mathbb{S}^2$.
-/
theorem sphereIntegral_mono_odd_left (m b : ℕ) :
    sphereIntegral (fun Ω ↦ (Ω 0) ^ (2 * m + 1) * (Ω 1) ^ b) = 0 :=
  sphereIntegral_mono_eq_zero_of_phi (2 * m + 1) b (phi_integral_odd_cos m b)

/-- Any planar monomial with an odd power of $\Omega_1$ has vanishing integral over $\mathbb{S}^2$.
-/
theorem sphereIntegral_mono_odd_right (a k : ℕ) :
    sphereIntegral (fun Ω ↦ (Ω 0) ^ a * (Ω 1) ^ (2 * k + 1)) = 0 :=
  sphereIntegral_mono_eq_zero_of_phi a (2 * k + 1) (phi_integral_odd_sin a k)

/-- Zeroth angular moment of $1$ over $\mathbb{S}^2$:
$\int_{\mathbb{S}^2} 1\,\mathrm{d}\Omega = 4\pi$. -/
theorem sphereIntegral_const_one : sphereIntegral (fun _ ↦ 1) = 4 * Real.pi := by
  have h := sphereIntegral_mono_eq 0 0
  simp only [pow_zero, mul_one, zero_add, pow_one, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at h
  rw [h, integral_sin, Real.cos_zero, Real.cos_pi]; ring

/-- Odd first angular moments vanish on $\mathbb{S}^2$:
$\int_{\mathbb{S}^2} \Omega_i\,\mathrm{d}\Omega = 0$ for all $i \in \{0, 1, 2\}$. -/
theorem sphereIntegral_coord (i : Fin 3) : sphereIntegral (fun Ω ↦ Ω i) = 0 := by
  fin_cases i
  · simpa using sphereIntegral_mono_odd_left 0 0
  · simpa using sphereIntegral_mono_odd_right 0 0
  · rw [sphereIntegral_def]
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        sphereDir θ φ 2 * Real.sin θ) = 0
    have h : ∀ θ φ, sphereDir θ φ 2 * Real.sin θ = (Real.sin θ * Real.cos θ) * (1 : ℝ) :=
      fun θ φ ↦ by simp [sphereDir_two]; ring
    simp_rw [h, sphereIntegral_separable]
    rw [integral_sin_mul_cos₁, Real.sin_pi, Real.sin_zero]; norm_num

/-- Planar second angular moments on $\mathbb{S}^2$:
$\int_{\mathbb{S}^2} \Omega_i \Omega_j\,\mathrm{d}\Omega = \frac{4\pi}{3}\delta_{ij}$. -/
theorem sphereIntegral_mul_coord (i j : Fin 2) :
    sphereIntegral (fun Ω ↦ Ω i.castSucc * Ω j.castSucc) =
      if i = j then (4 * Real.pi) / 3 else 0 := by
  have hsin3 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 3 = 4 / 3 := by
    rw [integral_sin_pow_three, Real.cos_zero, Real.cos_pi]; norm_num
  fin_cases i <;> fin_cases j
  · change sphereIntegral (fun Ω ↦ Ω 0 * Ω 0) = if (0 : Fin 2) = 0 then (4 * Real.pi) / 3 else 0
    simp only [↓reduceIte]
    rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 0 * Ω 0) = fun Ω ↦ (Ω 0) ^ 2 * (Ω 1) ^ 0 by ext Ω; ring,
      sphereIntegral_mono_eq]
    simp only [add_zero, pow_zero, mul_one, hsin3, integral_cos_sq_zero_two_pi]; ring
  · change sphereIntegral (fun Ω ↦ Ω 0 * Ω 1) = if (0 : Fin 2) = 1 then (4 * Real.pi) / 3 else 0
    simp only [zero_ne_one, ↓reduceIte]
    rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 0 * Ω 1) = fun Ω ↦ (Ω 0) ^ 1 * (Ω 1) ^ 1 by ext Ω; ring]
    exact sphereIntegral_mono_odd_right 1 0
  · change sphereIntegral (fun Ω ↦ Ω 1 * Ω 0) = if (1 : Fin 2) = 0 then (4 * Real.pi) / 3 else 0
    simp only [one_ne_zero, ↓reduceIte]
    rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 1 * Ω 0) = fun Ω ↦ (Ω 0) ^ 1 * (Ω 1) ^ 1 by ext Ω; ring]
    exact sphereIntegral_mono_odd_right 1 0
  · change sphereIntegral (fun Ω ↦ Ω 1 * Ω 1) = if (1 : Fin 2) = 1 then (4 * Real.pi) / 3 else 0
    simp only [↓reduceIte]
    rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 1 * Ω 1) = fun Ω ↦ (Ω 0) ^ 0 * (Ω 1) ^ 2 by ext Ω; ring,
      sphereIntegral_mono_eq]
    simp only [zero_add, pow_zero, one_mul, hsin3, integral_sin_sq_zero_two_pi]; ring

/-- Planar third angular moments vanish on $\mathbb{S}^2$:
$\int_{\mathbb{S}^2} \Omega_i \Omega_j \Omega_k\,\mathrm{d}\Omega = 0$. -/
theorem sphereIntegral_mul_three_coord (i j k : Fin 2) :
    sphereIntegral (fun Ω ↦ Ω i.castSucc * Ω j.castSucc * Ω k.castSucc) = 0 := by
  have h30 := sphereIntegral_mono_odd_left 1 0
  have h21 := sphereIntegral_mono_odd_right 2 0
  have h12 := sphereIntegral_mono_odd_left 0 2
  have h03 := sphereIntegral_mono_odd_right 0 1
  fin_cases i <;> fin_cases j <;> fin_cases k
  · convert h30 using 2; ext Ω; change Ω 0 * Ω 0 * Ω 0 = _; ring
  · convert h21 using 2; ext Ω; change Ω 0 * Ω 0 * Ω 1 = _; ring
  · convert h21 using 2; ext Ω; change Ω 0 * Ω 1 * Ω 0 = _; ring
  · convert h12 using 2; ext Ω; change Ω 0 * Ω 1 * Ω 1 = _; ring
  · convert h21 using 2; ext Ω; change Ω 1 * Ω 0 * Ω 0 = _; ring
  · convert h12 using 2; ext Ω; change Ω 1 * Ω 0 * Ω 1 = _; ring
  · convert h12 using 2; ext Ω; change Ω 1 * Ω 1 * Ω 0 = _; ring
  · convert h03 using 2; ext Ω; change Ω 1 * Ω 1 * Ω 1 = _; ring

/-- Fourth angular moment $\int_{\mathbb{S}^2} \Omega_0^4\,\mathrm{d}\Omega = \frac{4\pi}{5}$. -/
theorem sphereIntegral_coord_zero_pow_four :
    sphereIntegral (fun Ω ↦ (Ω 0) ^ 4) = (4 * Real.pi) / 5 := by
  have hc4 :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 4 * Real.sin φ ^ 0 = 3 * Real.pi / 4 := by
    simp only [pow_zero, mul_one]
    rw [show (4 : ℕ) = 2 + 2 from rfl, integral_cos_pow, Real.cos_two_pi, Real.sin_two_pi,
      Real.cos_zero, Real.sin_zero, integral_cos_sq_zero_two_pi]; ring
  rw [show (fun Ω : Fin 3 → ℝ ↦ (Ω 0) ^ 4) = fun Ω ↦ (Ω 0) ^ 4 * (Ω 1) ^ 0 by ext Ω; ring,
    sphereIntegral_mono_eq, integral_sin_pow_five_zero_pi, hc4]; ring

/-- Fourth angular moment $\int_{\mathbb{S}^2} \Omega_1^4\,\mathrm{d}\Omega = \frac{4\pi}{5}$. -/
theorem sphereIntegral_coord_one_pow_four :
    sphereIntegral (fun Ω ↦ (Ω 1) ^ 4) = (4 * Real.pi) / 5 := by
  have hs4 :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 0 * Real.sin φ ^ 4 = 3 * Real.pi / 4 := by
    simp only [pow_zero, one_mul]
    rw [show (4 : ℕ) = 2 + 2 from rfl, integral_sin_pow, Real.sin_zero, Real.cos_zero,
      Real.sin_two_pi, Real.cos_two_pi, integral_sin_sq_zero_two_pi]; ring
  rw [show (fun Ω : Fin 3 → ℝ ↦ (Ω 1) ^ 4) = fun Ω ↦ (Ω 0) ^ 0 * (Ω 1) ^ 4 by ext Ω; ring,
    sphereIntegral_mono_eq, show 0 + 4 + 1 = 5 from rfl, integral_sin_pow_five_zero_pi, hs4]; ring

/-- Mixed fourth angular moment
$\int_{\mathbb{S}^2} \Omega_0^2 \Omega_1^2\,\mathrm{d}\Omega = \frac{4\pi}{15}$. -/
theorem sphereIntegral_coord_zero_sq_mul_coord_one_sq :
    sphereIntegral (fun Ω ↦ (Ω 0) ^ 2 * (Ω 1) ^ 2) = (4 * Real.pi) / 15 := by
  have hc2s2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2 * Real.sin φ ^ 2 = Real.pi / 4 := by
    have h4 : Real.sin (4 * (2 * Real.pi)) = 0 := by
      rw [show 4 * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi 8
    rw [show (fun φ ↦ Real.cos φ ^ 2 * Real.sin φ ^ 2) =
      fun φ ↦ Real.sin φ ^ 2 * Real.cos φ ^ 2 by ext φ; ring,
      integral_sin_sq_mul_cos_sq, h4, mul_zero, Real.sin_zero]; ring
  rw [sphereIntegral_mono_eq, integral_sin_pow_five_zero_pi, hc2s2]; ring

/-- Odd-parity fourth angular moment
$\int_{\mathbb{S}^2} \Omega_0^3 \Omega_1\,\mathrm{d}\Omega = 0$. -/
theorem sphereIntegral_coord_zero_pow_three_mul_coord_one :
    sphereIntegral (fun Ω ↦ (Ω 0) ^ 3 * Ω 1) = 0 := by
  rw [show (fun Ω : Fin 3 → ℝ ↦ (Ω 0) ^ 3 * Ω 1) = fun Ω ↦ (Ω 0) ^ 3 * (Ω 1) ^ 1 by ext Ω; ring]
  exact sphereIntegral_mono_odd_right 3 0

/-- Odd-parity fourth angular moment
$\int_{\mathbb{S}^2} \Omega_0 \Omega_1^3\,\mathrm{d}\Omega = 0$. -/
theorem sphereIntegral_coord_zero_mul_coord_one_pow_three :
    sphereIntegral (fun Ω ↦ Ω 0 * (Ω 1) ^ 3) = 0 := by
  rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 0 * (Ω 1) ^ 3) = fun Ω ↦ (Ω 0) ^ 1 * (Ω 1) ^ 3 by ext Ω; ring]
  exact sphereIntegral_mono_odd_right 1 1

private lemma abs_cos_on_three_arcs :
    (∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), |Real.cos φ| = Real.cos φ) ∧
    (∀ φ ∈ Set.uIcc (Real.pi / 2) (3 * Real.pi / 2), |Real.cos φ| = -Real.cos φ) ∧
    (∀ φ ∈ Set.uIcc (3 * Real.pi / 2) (2 * Real.pi), |Real.cos φ| = Real.cos φ) := by
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rw [Set.uIcc_of_le (by positivity)] at hφ
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
  · rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    have hc := Real.cos_nonneg_of_mem_Icc (x := φ - Real.pi)
      ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    rw [Real.cos_sub_pi] at hc; exact abs_of_nonpos (by linarith)
  · rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    have hc := Real.cos_nonneg_of_mem_Icc (x := φ - 2 * Real.pi)
      ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩
    rw [Real.cos_sub_two_pi] at hc; exact abs_of_nonneg hc

private lemma split_zero_two_pi_integral {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) =
      (∫ φ in (0 : ℝ)..(Real.pi / 2), g φ) +
      (∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), g φ) +
      (∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), g φ) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := Real.pi / 2) (c := 3 * Real.pi / 2)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 3 * Real.pi / 2) (c := 2 * Real.pi)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  linarith

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = n 0 ∧ Real.sin α = n 1 := by
  have hlo : -1 ≤ n 0 := by nlinarith [sq_nonneg (n 1)]
  have hhi : n 0 ≤ 1 := by nlinarith [sq_nonneg (n 1)]
  have h1 : 1 - n 0 ^ 2 = n 1 ^ 2 := by linarith
  by_cases h : 0 ≤ n 1
  · refine ⟨Real.arccos (n 0), Real.cos_arccos hlo hhi, ?_⟩
    rw [Real.sin_arccos, h1, Real.sqrt_sq h]
  · refine ⟨-Real.arccos (n 0), by rw [Real.cos_neg, Real.cos_arccos hlo hhi], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge h),
      neg_neg]

private lemma integral_zero_two_pi_sub {g : ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ φ, g (φ + 2 * Real.pi) = g φ) (α : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ - α)) = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
  rw [intervalIntegral.integral_comp_sub_right g α]
  have h1 : (∫ u in ((0 : ℝ) - α)..(2 * Real.pi - α), g u) =
      (∫ u in (-α)..(0 : ℝ), g u) + ∫ u in (0 : ℝ)..(2 * Real.pi - α), g u := by
    rw [zero_sub]
    exact (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)).symm
  have h2 : (∫ u in (-α)..(0 : ℝ), g u) = ∫ t in (2 * Real.pi - α)..(2 * Real.pi), g t := by
    have hshift : (∫ u in (-α)..(0 : ℝ), g (u + 2 * Real.pi)) =
        ∫ t in (-α + 2 * Real.pi)..((0 : ℝ) + 2 * Real.pi), g t :=
      intervalIntegral.integral_comp_add_right g (2 * Real.pi)
    simp_rw [hper] at hshift
    rw [hshift]; congr 1 <;> ring
  rw [h1, h2, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)

private lemma phi_integral_abs_cos :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos φ| = 4 := by
  obtain ⟨ha1, ha2, ha3⟩ := abs_cos_on_three_arcs
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [split_zero_two_pi_integral (g := fun φ ↦ |Real.cos φ|) (by fun_prop)]
  have h1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.cos φ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) ha1, integral_cos, Real.sin_pi_div_two,
      Real.sin_zero]; norm_num
  have h2 : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos φ| = 2 := by
    rw [intervalIntegral.integral_congr (g := fun φ ↦ -Real.cos φ) ha2,
      intervalIntegral.integral_neg, integral_cos, hsin_3pi2, Real.sin_pi_div_two]; norm_num
  have h3 : ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos φ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) ha3, integral_cos, Real.sin_two_pi,
      hsin_3pi2]; norm_num
  rw [h1, h2, h3]; norm_num

private lemma phi_integral_abs_cos_mul_cos_base :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos φ| * Real.cos φ = 0 := by
  obtain ⟨ha1, ha2, ha3⟩ := abs_cos_on_three_arcs
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos_3pi2 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]
  rw [split_zero_two_pi_integral (g := fun φ ↦ |Real.cos φ| * Real.cos φ) (by fun_prop)]
  have h1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.cos φ| * Real.cos φ = Real.pi / 4 := by
    rw [intervalIntegral.integral_congr (g := fun φ ↦ Real.cos φ ^ 2)
      (fun φ hφ ↦ by rw [ha1 φ hφ]; ring), integral_cos_sq, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]; ring
  have h2 : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos φ| * Real.cos φ =
      -(Real.pi / 2) := by
    rw [intervalIntegral.integral_congr (g := fun φ ↦ -(Real.cos φ ^ 2))
      (fun φ hφ ↦ by rw [ha2 φ hφ]; ring), intervalIntegral.integral_neg, integral_cos_sq,
      hcos_3pi2, hsin_3pi2, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have h3 : ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos φ| * Real.cos φ = Real.pi / 4 := by
    rw [intervalIntegral.integral_congr (g := fun φ ↦ Real.cos φ ^ 2)
      (fun φ hφ ↦ by rw [ha3 φ hφ]; ring), integral_cos_sq, Real.cos_two_pi, Real.sin_two_pi,
      hcos_3pi2, hsin_3pi2]; ring
  rw [h1, h2, h3]; ring

private lemma phi_integral_abs_cos_mul_sin_base :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos φ| * Real.sin φ = 0 := by
  obtain ⟨ha1, ha2, ha3⟩ := abs_cos_on_three_arcs
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [split_zero_two_pi_integral (g := fun φ ↦ |Real.cos φ| * Real.sin φ) (by fun_prop)]
  have h1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.cos φ| * Real.sin φ = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun φ ↦ Real.sin φ * Real.cos φ)
      (fun φ hφ ↦ by rw [ha1 φ hφ, mul_comm]), integral_sin_mul_cos₁, Real.sin_pi_div_two,
      Real.sin_zero]; norm_num
  have h2 : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos φ| * Real.sin φ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun φ ↦ -(Real.sin φ * Real.cos φ))
      (fun φ hφ ↦ by rw [ha2 φ hφ]; ring), intervalIntegral.integral_neg, integral_sin_mul_cos₁,
      hsin_3pi2, Real.sin_pi_div_two]; norm_num
  have h3 : ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos φ| * Real.sin φ = -(1 / 2) := by
    rw [intervalIntegral.integral_congr (g := fun φ ↦ Real.sin φ * Real.cos φ)
      (fun φ hφ ↦ by rw [ha3 φ hφ, mul_comm]), integral_sin_mul_cos₁, Real.sin_two_pi, hsin_3pi2]
    norm_num
  rw [h1, h2, h3]; ring

/-- Phase-shifted azimuthal half-range integral
$\int_0^{2\pi} |\cos(\varphi - \alpha)|\,\mathrm{d}\varphi = 4$ for every angle $\alpha$. -/
theorem phi_integral_abs_cos_sub (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos (φ - α)| = 4 := by
  rw [integral_zero_two_pi_sub (g := fun u ↦ |Real.cos u|) (by fun_prop)
    (fun φ ↦ by simp [Real.cos_add_two_pi]) α, phi_integral_abs_cos]

/-- Phase-shifted azimuthal cancellation identity
$\int_0^{2\pi} |\cos(\varphi - \alpha)|\cos\varphi\,\mathrm{d}\varphi = 0$. -/
theorem phi_integral_abs_cos_sub_mul_cos (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos (φ - α)| * Real.cos φ = 0 := by
  have hpt : ∀ φ, |Real.cos (φ - α)| * Real.cos φ =
      Real.cos α * (|Real.cos (φ - α)| * Real.cos (φ - α)) -
        Real.sin α * (|Real.cos (φ - α)| * Real.sin (φ - α)) := fun φ ↦ by
    have h := Real.cos_add (φ - α) α; rw [sub_add_cancel] at h; rw [h]; ring
  simp_rw [hpt]
  have hc1 : Continuous (fun φ ↦ Real.cos α * (|Real.cos (φ - α)| * Real.cos (φ - α))) := by
    fun_prop
  have hc2 : Continuous (fun φ ↦ Real.sin α * (|Real.cos (φ - α)| * Real.sin (φ - α))) := by
    fun_prop
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_zero_two_pi_sub (g := fun u ↦ |Real.cos u| * Real.cos u) (by fun_prop)
      (fun φ ↦ by simp [Real.cos_add_two_pi]) α,
    integral_zero_two_pi_sub (g := fun u ↦ |Real.cos u| * Real.sin u) (by fun_prop)
      (fun φ ↦ by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]) α,
    phi_integral_abs_cos_mul_cos_base, phi_integral_abs_cos_mul_sin_base]; ring

/-- Phase-shifted azimuthal cancellation identity
$\int_0^{2\pi} |\cos(\varphi - \alpha)|\sin\varphi\,\mathrm{d}\varphi = 0$. -/
theorem phi_integral_abs_cos_sub_mul_sin (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos (φ - α)| * Real.sin φ = 0 := by
  have hpt : ∀ φ, |Real.cos (φ - α)| * Real.sin φ =
      Real.cos α * (|Real.cos (φ - α)| * Real.sin (φ - α)) +
        Real.sin α * (|Real.cos (φ - α)| * Real.cos (φ - α)) := fun φ ↦ by
    have h := Real.sin_add (φ - α) α; rw [sub_add_cancel] at h; rw [h]; ring
  simp_rw [hpt]
  have hc1 : Continuous (fun φ ↦ Real.cos α * (|Real.cos (φ - α)| * Real.sin (φ - α))) := by
    fun_prop
  have hc2 : Continuous (fun φ ↦ Real.sin α * (|Real.cos (φ - α)| * Real.cos (φ - α))) := by
    fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_zero_two_pi_sub (g := fun u ↦ |Real.cos u| * Real.sin u) (by fun_prop)
      (fun φ ↦ by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]) α,
    integral_zero_two_pi_sub (g := fun u ↦ |Real.cos u| * Real.cos u) (by fun_prop)
      (fun φ ↦ by simp [Real.cos_add_two_pi]) α,
    phi_integral_abs_cos_mul_sin_base, phi_integral_abs_cos_mul_cos_base]; ring

/-- Half-range normal moment on $\mathbb{S}^2$ for any planar unit normal $\mathbf{n} \in S^1$:
$\int_{\mathbb{S}^2} |\Omega_0 n_0 + \Omega_1 n_1|\,\mathrm{d}\Omega = 2\pi$. -/
theorem sphereIntegral_abs_dotProduct {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    sphereIntegral (fun Ω ↦ |Ω 0 * n 0 + Ω 1 * n 1|) = 2 * Real.pi := by
  obtain ⟨α, hcos, hsin_α⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hn
  rw [sphereIntegral_def]
  have h : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      |sphereDir θ φ 0 * n 0 + sphereDir θ φ 1 * n 1| * Real.sin θ) =
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Real.sin θ ^ 2) * |Real.cos (φ - α)| := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    congr 1; ext φ
    have hdot : sphereDir θ φ 0 * n 0 + sphereDir θ φ 1 * n 1 =
        Real.sin θ * Real.cos (φ - α) := by
      rw [sphereDir_zero, sphereDir_one, ← hcos, ← hsin_α, Real.cos_sub]; ring
    rw [hdot, abs_mul, abs_of_nonneg hsin]; ring
  have hsin_sq : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
    rw [integral_sin_sq, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]; ring
  rw [h, sphereIntegral_separable, hsin_sq, phi_integral_abs_cos_sub α]; ring

/-- For an isotropic angular flux and any planar unit normal $\mathbf{n} \in S^1$, the continuous
boundary Eddington factor equals $\frac{1}{2}$. -/
theorem isotropic_boundaryFactor {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    sphereIntegral (fun Ω ↦ |Ω 0 * n 0 + Ω 1 * n 1|) / sphereIntegral (fun _ ↦ 1) = 1 / 2 := by
  rw [sphereIntegral_abs_dotProduct hn, sphereIntegral_const_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring

end SphericalMoments

end Papers.arxiv_2301_04758
