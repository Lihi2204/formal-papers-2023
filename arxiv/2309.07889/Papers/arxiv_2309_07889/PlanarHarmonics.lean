module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2309_07889.PDEModel

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Planar Harmonic Modes, Perturbation Continuity Lemmas, and Curvature Variation

Formalization of complex-analytic planar harmonic Fourier modes, Appendix A interface perturbation
lemmas (Lemmas A.1–A.2), planar normal-derivative expansions, and first-order signed curvature
variation from Erik Blom and Stefan Engblom, *Morphological stability for in silico models of
avascular tumors* (`arXiv:2309.07889`, `main.tex`).

## Main declarations

- **Planar harmonic modes (`eq:oxygen_perturbation_form`)**:
  `Papers.«arxiv-2309.07889».toComplex`, `Papers.«arxiv-2309.07889».planarRadialAmp`,
  `Papers.«arxiv-2309.07889».planarHarmonicMode`,
  `Papers.«arxiv-2309.07889».planarHarmonicMode_polar`,
  `Papers.«arxiv-2309.07889».harmonicOnNhd_planarHarmonicMode`,
  `Papers.«arxiv-2309.07889».harmonicOnNhd_planarHarmonicMode_univ`,
  `Papers.«arxiv-2309.07889».inner_gradient_planarHarmonicMode_polarUnitVec`,
  `Papers.«arxiv-2309.07889».inner_gradient_planarHarmonicMode_polarTanVec`,
  `Papers.«arxiv-2309.07889».gradient_planarHarmonicMode_polar`,
  `Papers.«arxiv-2309.07889».hasGradientAt_comp_norm`,
  `Papers.«arxiv-2309.07889».hasGradientAt_comp_norm_polar`,
  `Papers.«arxiv-2309.07889».gradient_comp_norm_polar`.
- **Lemma A.1 (`lemma:continuity`)**: `Papers.«arxiv-2309.07889».perturbedRadius`,
  `Papers.«arxiv-2309.07889».perturbedEval`,
  `Papers.«arxiv-2309.07889».hasDerivAt_perturbedEval_zero`,
  `Papers.«arxiv-2309.07889».perturbation_continuity`,
  `Papers.«arxiv-2309.07889».perturbation_continuity_of_eventuallyEq`,
  `Papers.«arxiv-2309.07889».perturbation_continuity_of_isLittleO`,
  `Papers.«arxiv-2309.07889».perturbation_continuity_at_zero`,
  `Papers.«arxiv-2309.07889».perturbation_continuity_eq_of_deriv_eq`.
- **Perturbed normal & Lemma A.2 (`lemma:continuous_derivative`, `eq:appendix_gradient`)**:
  `Papers.«arxiv-2309.07889».perturbedCurve`, `Papers.«arxiv-2309.07889».perturbedCurveCW`,
  `Papers.«arxiv-2309.07889».perturbedNormalVec`,
  `Papers.«arxiv-2309.07889».perturbedNormalVec_zero`,
  `Papers.«arxiv-2309.07889».inner_deriv_perturbedCurve_perturbedNormalVec`,
  `Papers.«arxiv-2309.07889».norm_perturbedNormalVec_of_radius_ne_zero`,
  `Papers.«arxiv-2309.07889».hasDerivAt_inner_polarUnitVec_perturbedNormalVec`,
  `Papers.«arxiv-2309.07889».hasDerivAt_inner_polarTanVec_perturbedNormalVec`,
  `Papers.«arxiv-2309.07889».hasDerivAt_normalDeriv_vector_zero`,
  `Papers.«arxiv-2309.07889».hasDerivAt_inner_gradient_perturbedCurve_zero`,
  `Papers.«arxiv-2309.07889».perturbation_flux_continuity`,
  `Papers.«arxiv-2309.07889».perturbation_derivative_continuity`,
  `Papers.«arxiv-2309.07889».perturbation_flux_continuity_of_gradient`.
- **Signed curvature variation (`eq:apx_curvature`, `eq:perturbation_continuity_relations`)**:
  `Papers.«arxiv-2309.07889».planarSignedCurvature_perturbedCurve_zero`,
  `Papers.«arxiv-2309.07889».hasDerivAt_planarSignedCurvature_perturbed`,
  `Papers.«arxiv-2309.07889».planarSignedCurvature_perturbedCurveCW_zero`,
  `Papers.«arxiv-2309.07889».hasDerivAt_planarSignedCurvature_perturbedCW`,
  `Papers.«arxiv-2309.07889».perturbation_youngLaplace_continuity`.
- **Non-degenerate instantiations**:
  `Papers.«arxiv-2309.07889».harmonicOnNhd_planarHarmonicMode_example`,
  `Papers.«arxiv-2309.07889».planarHarmonicMode_example_polar_zero`,
  `Papers.«arxiv-2309.07889».harmonicOnNhd_planarHarmonicMode_origin_example`,
  `Papers.«arxiv-2309.07889».planarSignedCurvature_perturbedCW_example_zero`,
  `Papers.«arxiv-2309.07889».hasDerivAt_planarSignedCurvature_perturbedCW_example`.

## Formalization notes

See `README.md#formalization-notes` for statement-level notes across the formalization.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open EuclideanGeometry Filter InnerProductSpace Topology
open scoped Gradient RealInnerProductSpace

private lemma hasDerivAt_cos_nat_mul (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ Real.cos ((k : ℝ) * φ)) (-Real.sin ((k : ℝ) * θ) * (k : ℝ)) θ :=
  (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))

private lemma hasDerivAt_sin_nat_mul (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ Real.sin ((k : ℝ) * φ)) (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
  (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))

/-! ### 1. Complex Isometry and Planar Fourier–Harmonic Modes (`eq:oxygen_perturbation_form`) -/

section PlanarHarmonicModes

/-- Isometric identification of `EuclideanSpace ℝ (Fin 2)` with `ℂ` sending `(x, y)` to
`x + y * I`. -/
def toComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

theorem toComplex_def : toComplex = Complex.orthonormalBasisOneI.repr.symm := rfl

@[simp, grind =]
theorem toComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply x

@[simp, grind =]
theorem toComplex_symm_apply (z : ℂ) (i : Fin 2) : toComplex.symm z i = ![z.re, z.im] i := by
  change (Complex.orthonormalBasisOneI.repr z) i = ![z.re, z.im] i
  rw [Complex.orthonormalBasisOneI_repr_apply]

/-- Real part of `toComplex x` equals `x 0`. -/
theorem toComplex_re (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).re = x 0 := by simp

/-- Imaginary part of `toComplex x` equals `x 1`. -/
theorem toComplex_im (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).im = x 1 := by simp

/-- Image of `polarUnitVec θ` under `toComplex` is `exp (θ * I)`. -/
theorem toComplex_polarUnitVec (θ : ℝ) :
    toComplex (polarUnitVec θ) = Complex.exp (θ * Complex.I) := by
  rw [toComplex_apply, polarUnitVec_apply, polarUnitVec_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_cos, Complex.ofReal_sin]
  exact (Complex.exp_mul_I θ).symm

/-- Image of `r • polarUnitVec θ` under `toComplex` is `(r : ℂ) * exp (θ * I)`. -/
theorem toComplex_smul_polarUnitVec (r θ : ℝ) :
    toComplex (r • polarUnitVec θ) = (r : ℂ) * Complex.exp (θ * Complex.I) := by
  rw [map_smul, toComplex_polarUnitVec, Complex.real_smul]

/-- `toComplex x = 0` iff `x = 0`. -/
theorem toComplex_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) : toComplex x = 0 ↔ x = 0 :=
  toComplex.map_eq_zero_iff

/-- Radial amplitude `a₁ * r ^ k + a₂ / r ^ k` of a `k`-th planar harmonic perturbation mode
(`eq:oxygen_perturbation_form`). -/
def planarRadialAmp (k : ℕ) (a₁ a₂ r : ℝ) : ℝ := a₁ * r ^ k + a₂ / r ^ k

theorem planarRadialAmp_def (k : ℕ) (a₁ a₂ r : ℝ) :
    planarRadialAmp k a₁ a₂ r = a₁ * r ^ k + a₂ / r ^ k := rfl

@[simp]
theorem planarRadialAmp_zero_second (k : ℕ) (a₁ r : ℝ) :
    planarRadialAmp k a₁ 0 r = a₁ * r ^ k := by simp [planarRadialAmp_def]

@[simp]
theorem planarRadialAmp_zero_first (k : ℕ) (a₂ r : ℝ) :
    planarRadialAmp k 0 a₂ r = a₂ / r ^ k := by simp [planarRadialAmp_def]

@[simp]
theorem planarRadialAmp_one (k : ℕ) (a₁ a₂ : ℝ) :
    planarRadialAmp k a₁ a₂ 1 = a₁ + a₂ := by simp [planarRadialAmp_def]

@[simp]
theorem planarRadialAmp_zero_mode (a₁ a₂ r : ℝ) :
    planarRadialAmp 0 a₁ a₂ r = a₁ + a₂ := by simp [planarRadialAmp_def]

/-- Additivity of `planarRadialAmp` in `(a₁, a₂)`. -/
theorem planarRadialAmp_add (k : ℕ) (a₁ a₂ b₁ b₂ r : ℝ) :
    planarRadialAmp k (a₁ + b₁) (a₂ + b₂) r =
      planarRadialAmp k a₁ a₂ r + planarRadialAmp k b₁ b₂ r := by simp [planarRadialAmp_def]; ring

/-- Subtractivity of `planarRadialAmp` in `(a₁, a₂)`. -/
theorem planarRadialAmp_sub (k : ℕ) (a₁ a₂ b₁ b₂ r : ℝ) :
    planarRadialAmp k (a₁ - b₁) (a₂ - b₂) r =
      planarRadialAmp k a₁ a₂ r - planarRadialAmp k b₁ b₂ r := by simp [planarRadialAmp_def]; ring

/-- Scalar homogeneity of `planarRadialAmp` in `(a₁, a₂)`. -/
theorem planarRadialAmp_smul (k : ℕ) (c a₁ a₂ r : ℝ) :
    planarRadialAmp k (c * a₁) (c * a₂) r = c * planarRadialAmp k a₁ a₂ r := by
  simp only [planarRadialAmp_def]; ring

/-- Derivative of `r ↦ planarRadialAmp k a₁ a₂ r` at `r ≠ 0`. -/
theorem hasDerivAt_planarRadialAmp (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (planarRadialAmp k a₁ a₂) ((k : ℝ) * (a₁ * r ^ (k - 1) - a₂ / r ^ (k + 1))) r := by
  have hfn : planarRadialAmp k a₁ a₂ = fun s ↦ a₁ * s ^ k + a₂ * (s ^ k)⁻¹ := by
    ext s; rw [planarRadialAmp_def, div_eq_mul_inv]
  rw [hfn]
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ k) ((k : ℝ) * r ^ (k - 1)) r := hasDerivAt_pow k r
  refine ((hpow.const_mul a₁).fun_add ((hpow.inv (pow_ne_zero k hr)).const_mul a₂)).congr_deriv ?_
  cases k with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; field_simp; ring

/-- Pointwise `deriv` formula for `planarRadialAmp k a₁ a₂` at `r ≠ 0`. -/
theorem deriv_planarRadialAmp (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (planarRadialAmp k a₁ a₂) r = (k : ℝ) * (a₁ * r ^ (k - 1) - a₂ / r ^ (k + 1)) :=
  (hasDerivAt_planarRadialAmp k a₁ a₂ hr).deriv

private lemma mul_deriv_planarRadialAmp_aux (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * deriv (planarRadialAmp k a₁ a₂) r = (k : ℝ) * (a₁ * r ^ k - a₂ / r ^ k) := by
  rw [deriv_planarRadialAmp k a₁ a₂ hr]
  cases k with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ']; field_simp

/-- First Wronskian projection identity: `r * f'(r) + k * f(r) = 2 * k * a₁ * r ^ k`. -/
theorem mul_deriv_planarRadialAmp_add (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * deriv (planarRadialAmp k a₁ a₂) r + (k : ℝ) * planarRadialAmp k a₁ a₂ r =
      2 * (k : ℝ) * a₁ * r ^ k := by
  rw [mul_deriv_planarRadialAmp_aux k a₁ a₂ hr, planarRadialAmp_def]; ring

/-- Second Wronskian projection identity: `r * f'(r) - k * f(r) = -2 * k * a₂ / r ^ k`. -/
theorem mul_deriv_planarRadialAmp_sub (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * deriv (planarRadialAmp k a₁ a₂) r - (k : ℝ) * planarRadialAmp k a₁ a₂ r =
      -2 * (k : ℝ) * a₂ / r ^ k := by
  rw [mul_deriv_planarRadialAmp_aux k a₁ a₂ hr, planarRadialAmp_def]; ring

private lemma sub_mul_deriv_planarRadialAmp_eq (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (k : ℝ) * planarRadialAmp k a₁ a₂ r - r * deriv (planarRadialAmp k a₁ a₂) r =
      2 * (k : ℝ) * a₂ / r ^ k := by
  rw [← neg_sub (r * deriv (planarRadialAmp k a₁ a₂) r),
    mul_deriv_planarRadialAmp_sub k a₁ a₂ hr]; ring

/-- Regularity relation `r * f'(r) = k * f(r)` when `a₂ = 0`. -/
theorem mul_deriv_planarRadialAmp_zero_second (k : ℕ) (a₁ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * deriv (planarRadialAmp k a₁ 0) r = (k : ℝ) * planarRadialAmp k a₁ 0 r := by
  have h := mul_deriv_planarRadialAmp_sub k a₁ 0 hr
  simp only [mul_zero, zero_div, sub_eq_zero] at h; exact h

/-- Uniqueness of `(a₁, a₂)` for `k ≠ 0` from value and radial derivative at `r ≠ 0`. -/
theorem planarRadialAmp_eq_of_eq_of_deriv_eq {k : ℕ} (hk : k ≠ 0) {a₁ a₂ b₁ b₂ r : ℝ}
    (hr : r ≠ 0) (heq : planarRadialAmp k a₁ a₂ r = planarRadialAmp k b₁ b₂ r)
    (hderiv : deriv (planarRadialAmp k a₁ a₂) r = deriv (planarRadialAmp k b₁ b₂) r) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr
  have haddA := mul_deriv_planarRadialAmp_add k a₁ a₂ hr
  have haddB := mul_deriv_planarRadialAmp_add k b₁ b₂ hr
  have hsubA := mul_deriv_planarRadialAmp_sub k a₁ a₂ hr
  have hsubB := mul_deriv_planarRadialAmp_sub k b₁ b₂ hr
  rw [heq, hderiv] at haddA hsubA
  refine ⟨mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hk0) hrk) (by linarith), ?_⟩
  have hmul : (-2 * (k : ℝ) / r ^ k) * a₂ = (-2 * (k : ℝ) / r ^ k) * b₂ := by
    calc (-2 * (k : ℝ) / r ^ k) * a₂ = -2 * (k : ℝ) * a₂ / r ^ k := by ring
      _ = -2 * (k : ℝ) * b₂ / r ^ k := hsubA.symm.trans hsubB
      _ = (-2 * (k : ℝ) / r ^ k) * b₂ := by ring
  exact mul_left_cancel₀ (div_ne_zero (mul_ne_zero (by norm_num) hk0) hrk) hmul

/-- Two-point linear propagation formula for `2 * k * planarRadialAmp k a₁ a₂ r₂`. -/
theorem two_mul_natCast_mul_planarRadialAmp_eq (k : ℕ) (a₁ a₂ : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    2 * (k : ℝ) * planarRadialAmp k a₁ a₂ r₂ =
      (r₁ * deriv (planarRadialAmp k a₁ a₂) r₁ + (k : ℝ) * planarRadialAmp k a₁ a₂ r₁) *
          (r₂ / r₁) ^ k +
        ((k : ℝ) * planarRadialAmp k a₁ a₂ r₁ - r₁ * deriv (planarRadialAmp k a₁ a₂) r₁) *
          (r₁ / r₂) ^ k := by
  rw [mul_deriv_planarRadialAmp_add k a₁ a₂ hr₁, sub_mul_deriv_planarRadialAmp_eq k a₁ a₂ hr₁,
    planarRadialAmp_def, div_pow, div_pow]; field_simp

/-- Two-point linear propagation formula for `2 * r₂ * deriv (planarRadialAmp k a₁ a₂) r₂`. -/
theorem two_mul_mul_deriv_planarRadialAmp_eq (k : ℕ) (a₁ a₂ : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    2 * (r₂ * deriv (planarRadialAmp k a₁ a₂) r₂) =
      (r₁ * deriv (planarRadialAmp k a₁ a₂) r₁ + (k : ℝ) * planarRadialAmp k a₁ a₂ r₁) *
          (r₂ / r₁) ^ k -
        ((k : ℝ) * planarRadialAmp k a₁ a₂ r₁ - r₁ * deriv (planarRadialAmp k a₁ a₂) r₁) *
          (r₁ / r₂) ^ k := by
  rw [mul_deriv_planarRadialAmp_add k a₁ a₂ hr₁, sub_mul_deriv_planarRadialAmp_eq k a₁ a₂ hr₁,
    mul_deriv_planarRadialAmp_aux k a₁ a₂ hr₂, div_pow, div_pow]; field_simp

/-- Two-point scaling relation when the singular term vanishes (`a₂ = 0`). -/
theorem planarRadialAmp_two_point_zero_second (k : ℕ) (a₁ r₁ r₂ : ℝ) :
    r₁ ^ k * planarRadialAmp k a₁ 0 r₂ = r₂ ^ k * planarRadialAmp k a₁ 0 r₁ := by
  simp only [planarRadialAmp_zero_second]; ring

/-- Outer Dirichlet mode relations when `planarRadialAmp k a₁ a₂ 1 = 0`. -/
theorem planarRadialAmp_of_at_one_eq_zero {k : ℕ} {a₁ a₂ : ℝ}
    (h1 : planarRadialAmp k a₁ a₂ 1 = 0) {r : ℝ} (hr : r ≠ 0) :
    a₂ = -a₁ ∧ planarRadialAmp k a₁ a₂ r = a₁ * (r ^ k - 1 / r ^ k) ∧
      r * deriv (planarRadialAmp k a₁ a₂) r = (k : ℝ) * a₁ * (r ^ k + 1 / r ^ k) ∧
      (r ^ (2 * k) - 1) * (r * deriv (planarRadialAmp k a₁ a₂) r) =
        (k : ℝ) * (r ^ (2 * k) + 1) * planarRadialAmp k a₁ a₂ r := by
  rw [planarRadialAmp_one] at h1
  have ha₂ : a₂ = -a₁ := eq_neg_of_add_eq_zero_right h1
  refine ⟨ha₂, by rw [planarRadialAmp_def, ha₂]; ring,
    by rw [mul_deriv_planarRadialAmp_aux k a₁ a₂ hr, ha₂]; ring, ?_⟩
  rw [mul_deriv_planarRadialAmp_aux k a₁ a₂ hr, planarRadialAmp_def, ha₂,
    (by rw [mul_comm, pow_mul] : r ^ (2 * k) = (r ^ k) ^ 2)]
  field_simp; ring

/-- Planar Fourier–harmonic mode `(a₁ r^k + a₂ r^(-k)) cos(k θ)` via `toComplex`. -/
def planarHarmonicMode (k : ℕ) (a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a₁ * (toComplex x ^ k).re + a₂ * ((toComplex x)⁻¹ ^ k).re

theorem planarHarmonicMode_def (k : ℕ) (a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicMode k a₁ a₂ x = a₁ * (toComplex x ^ k).re + a₂ * ((toComplex x)⁻¹ ^ k).re := rfl

@[simp]
theorem planarHarmonicMode_zero_second (k : ℕ) (a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarHarmonicMode k a₁ 0 x = a₁ * (toComplex x ^ k).re := by simp [planarHarmonicMode_def]

/-- Polar evaluation of `planarHarmonicMode` at `r • polarUnitVec θ`. -/
theorem planarHarmonicMode_polar (k : ℕ) (a₁ a₂ r θ : ℝ) :
    planarHarmonicMode k a₁ a₂ (r • polarUnitVec θ) =
      planarRadialAmp k a₁ a₂ r * Real.cos (k * θ) := by
  rw [planarHarmonicMode_def, planarRadialAmp_def, toComplex_smul_polarUnitVec]
  have hexp : ∀ s : ℝ, (Complex.exp ((s : ℂ) * Complex.I)) ^ k =
      (Real.cos ((k : ℝ) * s) : ℂ) + (Real.sin ((k : ℝ) * s) : ℂ) * Complex.I := fun s ↦ by
    rw [← Complex.exp_nat_mul, (by push_cast; ring : (k : ℂ) * ((s : ℂ) * Complex.I) =
      (((k : ℝ) * s : ℝ) : ℂ) * Complex.I), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpow : (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k).re =
      r ^ k * Real.cos (k * θ) := by
    rw [mul_pow, hexp θ, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hinv_pow : ((((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ k).re =
      r ^ (-k : ℤ) * Real.cos (k * θ) := by
    rw [mul_inv, ← Complex.exp_neg, (by push_cast; ring : -((θ : ℂ) * Complex.I) =
      ((-θ : ℝ) : ℂ) * Complex.I), mul_pow, hexp (-θ), ← Complex.ofReal_inv,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_neg, Real.cos_neg, zpow_neg, zpow_natCast, inv_pow]; ring
  rw [hpow, hinv_pow, ← (by rw [zpow_neg, zpow_natCast, div_eq_mul_inv] :
    a₂ * r ^ (-k : ℤ) = a₂ / r ^ k)]; ring

private lemma harmonicAt_planarHarmonicMode_aux (k : ℕ) (a₁ a₂ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : toComplex x ≠ 0 ∨ a₂ = 0) :
    HarmonicAt (planarHarmonicMode k a₁ a₂) x := by
  let f : ℂ → ℂ := fun z ↦ (a₁ : ℂ) * z ^ k + (a₂ : ℂ) * z⁻¹ ^ k
  have hcomp : planarHarmonicMode k a₁ a₂ = (fun z : ℂ ↦ (f z).re) ∘ toComplex := by
    ext y; simp only [Function.comp_apply, planarHarmonicMode_def, f, Complex.add_re,
      Complex.re_ofReal_mul]
  rw [hcomp, TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff]
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (a₁ : ℂ) * z ^ k) (toComplex x) :=
    analyticAt_const.mul (analyticAt_id.pow k)
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (a₂ : ℂ) * z⁻¹ ^ k) (toComplex x) := by
    rcases hx with hzx | ha₂
    · exact analyticAt_const.mul ((analyticAt_id.inv hzx).pow k)
    · subst ha₂; simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) (toComplex x))
  exact (h1.add h2).harmonicAt_re

/-- `planarHarmonicMode k a₁ a₂` is harmonic at every `x ≠ 0`. -/
theorem harmonicAt_planarHarmonicMode (k : ℕ) (a₁ a₂ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : HarmonicAt (planarHarmonicMode k a₁ a₂) x :=
  harmonicAt_planarHarmonicMode_aux k a₁ a₂ (Or.inl ((toComplex_eq_zero_iff x).not.mpr hx))

/-- `planarHarmonicMode k a₁ a₂` is harmonic on `{0}ᶜ` (`eq:oxygen_perturbation_form`). -/
theorem harmonicOnNhd_planarHarmonicMode (k : ℕ) (a₁ a₂ : ℝ) :
    HarmonicOnNhd (planarHarmonicMode k a₁ a₂) ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) :=
  fun _ hx ↦ harmonicAt_planarHarmonicMode k a₁ a₂ hx

/-- When `a₂ = 0`, `planarHarmonicMode k a₁ 0` is harmonic on `Set.univ`. -/
theorem harmonicOnNhd_planarHarmonicMode_univ (k : ℕ) (a₁ : ℝ) :
    HarmonicOnNhd (planarHarmonicMode k a₁ 0) Set.univ :=
  fun _ _ ↦ harmonicAt_planarHarmonicMode_aux k a₁ 0 (Or.inr rfl)

private lemma polar_point_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : r • polarUnitVec θ ≠ 0 := by
  intro h
  have hnorm : ‖r • polarUnitVec θ‖ = 0 := by simp [h]
  rw [norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hr.le] at hnorm
  exact hr.ne' hnorm

private lemma inner_gradient_eq_deriv_radial {f : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (r • polarUnitVec θ)) :
    ⟪∇ f (r • polarUnitVec θ), polarUnitVec θ⟫_ℝ = deriv (fun s ↦ f (s • polarUnitVec θ)) r := by
  have hγ : HasDerivAt (fun s : ℝ ↦ s • polarUnitVec θ) (polarUnitVec θ) r := by
    simpa using (hasDerivAt_id r).smul_const (polarUnitVec θ)
  rw [inner_gradient_left]; exact (hf.hasFDerivAt.comp_hasDerivAt r hγ).deriv.symm

private lemma inner_gradient_eq_deriv_angular {f : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hr : r ≠ 0) (hf : DifferentiableAt ℝ f (r • polarUnitVec θ)) :
    ⟪∇ f (r • polarUnitVec θ), polarTanVec θ⟫_ℝ =
      deriv (fun φ ↦ f (r • polarUnitVec φ)) θ / r := by
  have hd : r * ⟪∇ f (r • polarUnitVec θ), polarTanVec θ⟫_ℝ =
      deriv (fun φ ↦ f (r • polarUnitVec φ)) θ := by
    rw [← real_inner_smul_right, inner_gradient_left]
    exact (hf.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_polarUnitVec θ).const_smul r)).deriv.symm
  rw [← hd, mul_div_cancel_left₀ _ hr]

/-- Radial component of `∇ (planarHarmonicMode k a₁ a₂)` at `r • polarUnitVec θ` (`0 < r`). -/
theorem inner_gradient_planarHarmonicMode_polarUnitVec (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    ⟪∇ (planarHarmonicMode k a₁ a₂) (r • polarUnitVec θ), polarUnitVec θ⟫_ℝ =
      deriv (planarRadialAmp k a₁ a₂) r * Real.cos (k * θ) := by
  have hdiff := (harmonicAt_planarHarmonicMode k a₁ a₂
    (polar_point_ne_zero hr θ)).1.differentiableAt (by norm_num)
  rw [inner_gradient_eq_deriv_radial hdiff]
  have hev : (fun s ↦ planarHarmonicMode k a₁ a₂ (s • polarUnitVec θ)) =ᶠ[𝓝 r]
      fun s ↦ planarRadialAmp k a₁ a₂ s * Real.cos (k * θ) :=
    Filter.Eventually.of_forall fun s ↦ planarHarmonicMode_polar k a₁ a₂ s θ
  have hd := (hasDerivAt_planarRadialAmp k a₁ a₂ hr.ne').mul_const (Real.cos (k * θ))
  rw [(hd.congr_of_eventuallyEq hev).deriv, deriv_planarRadialAmp k a₁ a₂ hr.ne']

/-- Angular component of `∇ (planarHarmonicMode k a₁ a₂)` at `r • polarUnitVec θ` (`0 < r`). -/
theorem inner_gradient_planarHarmonicMode_polarTanVec (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    ⟪∇ (planarHarmonicMode k a₁ a₂) (r • polarUnitVec θ), polarTanVec θ⟫_ℝ =
      -((k : ℝ) * planarRadialAmp k a₁ a₂ r / r) * Real.sin (k * θ) := by
  have hdiff := (harmonicAt_planarHarmonicMode k a₁ a₂
    (polar_point_ne_zero hr θ)).1.differentiableAt (by norm_num)
  rw [inner_gradient_eq_deriv_angular hr.ne' hdiff]
  have hfn : (fun φ ↦ planarHarmonicMode k a₁ a₂ (r • polarUnitVec φ)) =
      fun φ ↦ planarRadialAmp k a₁ a₂ r * Real.cos (k * φ) :=
    funext fun φ ↦ planarHarmonicMode_polar k a₁ a₂ r φ
  rw [hfn, ((hasDerivAt_cos_nat_mul k θ).const_mul (planarRadialAmp k a₁ a₂ r)).deriv]; ring

private lemma vector_eq_polar_frame (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    v = ⟪v, polarUnitVec θ⟫_ℝ • polarUnitVec θ + ⟪v, polarTanVec θ⟫_ℝ • polarTanVec θ := by
  conv_lhs => rw [← (polarOrthonormalBasis θ).sum_repr' v]
  rw [Fin.sum_univ_two]; simp [real_inner_comm]

/-- Polar orthonormal expansion of `∇ (planarHarmonicMode k a₁ a₂)` at `r • polarUnitVec θ`. -/
theorem gradient_planarHarmonicMode_polar (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∇ (planarHarmonicMode k a₁ a₂) (r • polarUnitVec θ) =
      (deriv (planarRadialAmp k a₁ a₂) r * Real.cos (k * θ)) • polarUnitVec θ +
        (-((k : ℝ) * planarRadialAmp k a₁ a₂ r / r) * Real.sin (k * θ)) • polarTanVec θ := by
  rw [vector_eq_polar_frame (∇ (planarHarmonicMode k a₁ a₂) (r • polarUnitVec θ)) θ,
    inner_gradient_planarHarmonicMode_polarUnitVec k a₁ a₂ hr θ,
    inner_gradient_planarHarmonicMode_polarTanVec k a₁ a₂ hr θ]

/-- `HasGradientAt` for a radial function `y ↦ q ‖y‖` at `x ≠ 0`. -/
theorem hasGradientAt_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {q : ℝ → ℝ} {q' : ℝ} {x : E} (hx : x ≠ 0) (hq : HasDerivAt q q' ‖x‖) :
    HasGradientAt (fun y : E ↦ q ‖y‖) ((q' / ‖x‖) • x) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_sq : HasFDerivAt (fun y : E ↦ √(‖y‖ ^ 2)) ((‖x‖⁻¹) • innerSL ℝ x) x := by
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (pow_ne_zero 2 hnorm_pos.ne')).congr_fderiv ?_
    ext v; simp [Real.sqrt_sq (norm_nonneg x), smul_apply, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (toDual ℝ E (‖x‖⁻¹ • x)) x := by
    rw [(funext fun y : E ↦ (Real.sqrt_sq (norm_nonneg y)).symm : (fun y : E ↦ ‖y‖) = _)]
    exact hnorm_sq.congr_fderiv (by ext v; simp)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hq.comp_hasFDerivAt x hnorm).congr_fderiv
    (by ext v; simp [div_eq_mul_inv, mul_comm, mul_left_comm])

/-- `HasGradientAt` for `y ↦ q ‖y‖` at `r • polarUnitVec θ` (`0 < r`). -/
theorem hasGradientAt_comp_norm_polar {q : ℝ → ℝ} {q' r : ℝ} (hr : 0 < r)
    (hq : HasDerivAt q q' r) (θ : ℝ) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ q ‖y‖) (q' • polarUnitVec θ)
      (r • polarUnitVec θ) := by
  have hnorm : ‖r • polarUnitVec θ‖ = r := by
    rw [norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hr.le]
  have hg := hasGradientAt_comp_norm (polar_point_ne_zero hr θ) (hnorm.symm ▸ hq)
  rwa [hnorm, smul_smul, div_mul_cancel₀ _ hr.ne'] at hg

/-- Exact gradient formula for `y ↦ q ‖y‖` at `r • polarUnitVec θ` (`0 < r`). -/
theorem gradient_comp_norm_polar {q : ℝ → ℝ} {q' r : ℝ} (hr : 0 < r)
    (hq : HasDerivAt q q' r) (θ : ℝ) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ q ‖y‖) (r • polarUnitVec θ) = q' • polarUnitVec θ :=
  (hasGradientAt_comp_norm_polar hr hq θ).gradient

end PlanarHarmonicModes

/-! ### 2. Perturbed Interface & Appendix A Lemma A.1 (`lemma:continuity`) -/

section PerturbationContinuity

/-- Perturbed interface radius `r + ε * ζ * cos (k * θ)` (`eq:appendix_perturbed_interface`). -/
def perturbedRadius (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) : ℝ := r + ε * ζ * Real.cos (k * θ)

theorem perturbedRadius_def (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    perturbedRadius r ζ k ε θ = r + ε * ζ * Real.cos (k * θ) := rfl

@[simp]
theorem perturbedRadius_zero (r ζ : ℝ) (k : ℕ) (θ : ℝ) :
    perturbedRadius r ζ k 0 θ = r := by simp [perturbedRadius_def]

/-- Derivative of `ε ↦ perturbedRadius r ζ k ε θ` is `ζ * cos (k * θ)`. -/
theorem hasDerivAt_perturbedRadius_eps (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    HasDerivAt (fun t ↦ perturbedRadius r ζ k t θ) (ζ * Real.cos (k * θ)) ε := by
  have hfn : (fun t ↦ perturbedRadius r ζ k t θ) = fun t ↦ r + t * (ζ * Real.cos (k * θ)) := by
    ext t; rw [perturbedRadius_def]; ring
  rw [hfn]; simpa using ((hasDerivAt_id ε).mul_const (ζ * Real.cos (k * θ))).const_add r

/-- Angular derivative of `θ ↦ perturbedRadius r ζ k ε θ`. -/
theorem hasDerivAt_perturbedRadius_theta (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    HasDerivAt (perturbedRadius r ζ k ε) (-(ε * (k : ℝ) * ζ * Real.sin (k * θ))) θ := by
  rw [(funext fun φ ↦ perturbedRadius_def r ζ k ε φ :
    perturbedRadius r ζ k ε = fun φ ↦ r + (ε * ζ) * Real.cos ((k : ℝ) * φ))]
  exact (((hasDerivAt_cos_nat_mul k θ).const_mul (ε * ζ)).const_add r).congr_deriv (by ring)

/-- Second angular derivative of `θ ↦ perturbedRadius r ζ k ε θ`. -/
theorem hasDerivAt_deriv_perturbedRadius_theta (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    HasDerivAt (fun φ ↦ deriv (perturbedRadius r ζ k ε) φ)
      (-(ε * (k : ℝ) ^ 2 * ζ * Real.cos (k * θ))) θ := by
  have hderiv : (fun φ ↦ deriv (perturbedRadius r ζ k ε) φ) =
      fun φ ↦ -(ε * (k : ℝ) * ζ) * Real.sin ((k : ℝ) * φ) := by
    ext φ; rw [(hasDerivAt_perturbedRadius_theta r ζ k ε φ).deriv]; ring
  rw [hderiv]
  exact ((hasDerivAt_sin_nat_mul k θ).const_mul (-(ε * (k : ℝ) * ζ))).congr_deriv (by ring)

/-- Perturbed scalar evaluation `q(r_*) + ε * φ(r_*) * cos (k * θ)` on `perturbedRadius`. -/
def perturbedEval (q φ : ℝ → ℝ) (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) : ℝ :=
  q (perturbedRadius r ζ k ε θ) + ε * φ (perturbedRadius r ζ k ε θ) * Real.cos (k * θ)

theorem perturbedEval_def (q φ : ℝ → ℝ) (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    perturbedEval q φ r ζ k ε θ =
      q (perturbedRadius r ζ k ε θ) + ε * φ (perturbedRadius r ζ k ε θ) * Real.cos (k * θ) := rfl

@[simp]
theorem perturbedEval_zero (q φ : ℝ → ℝ) (r ζ : ℝ) (k : ℕ) (θ : ℝ) :
    perturbedEval q φ r ζ k 0 θ = q r := by simp [perturbedEval_def]

private lemma hasDerivAt_id_mul_zero_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun ε : ℝ ↦ ε * g ε) (g 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hsub : (fun ε : ℝ ↦ (0 + ε) * g (0 + ε) - 0 * g 0 - ε • g 0) =
      fun ε : ℝ ↦ ε * (g ε - g 0) := by
    ext ε; simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]; ring
  rw [hsub]
  have ho : (fun ε : ℝ ↦ g ε - g 0) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]; simpa [sub_self] using hg.sub_const (g 0)
  simpa using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0)).mul_isLittleO ho

/-- First-order derivative of `ε ↦ perturbedEval q φ r ζ k ε θ` at `ε = 0`. -/
theorem hasDerivAt_perturbedEval_zero {q φ : ℝ → ℝ} {q' r : ℝ} (hq : HasDerivAt q q' r)
    (hφ : ContinuousAt φ r) (ζ : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun ε ↦ perturbedEval q φ r ζ k ε θ) ((q' * ζ + φ r) * Real.cos (k * θ)) 0 := by
  have hr_deriv := hasDerivAt_perturbedRadius_eps r ζ k 0 θ
  have h1 := ((perturbedRadius_zero r ζ k θ).symm ▸ hq).comp 0 hr_deriv
  have hφ0 : ContinuousAt φ (perturbedRadius r ζ k 0 θ) := by simpa using hφ
  have hφ_comp : ContinuousAt (fun ε ↦ φ (perturbedRadius r ζ k ε θ)) 0 :=
    ContinuousAt.comp (f := fun ε ↦ perturbedRadius r ζ k ε θ) hφ0 hr_deriv.continuousAt
  have h2 : HasDerivAt (fun ε ↦ ε * φ (perturbedRadius r ζ k ε θ) * Real.cos (k * θ))
      (φ r * Real.cos (k * θ)) 0 := by
    simpa [mul_assoc, perturbedRadius_zero] using
      (hasDerivAt_id_mul_zero_of_continuousAt hφ_comp).mul_const (Real.cos (k * θ))
  rw [(rfl : (fun ε ↦ perturbedEval q φ r ζ k ε θ) =
    fun ε ↦ q (perturbedRadius r ζ k ε θ) + ε * φ (perturbedRadius r ζ k ε θ) * Real.cos (k * θ))]
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- **First-order perturbation continuity**: continuity across `perturbedRadius` implies
`q₁' * ζ + φ₁ r = q₂' * ζ + φ₂ r`. -/
theorem perturbation_continuity {q₁ q₂ φ₁ φ₂ : ℝ → ℝ} {q₁' q₂' r ζ θ : ℝ} {k : ℕ}
    (hq₁ : HasDerivAt q₁ q₁' r) (hq₂ : HasDerivAt q₂ q₂' r)
    (hφ₁ : ContinuousAt φ₁ r) (hφ₂ : ContinuousAt φ₂ r)
    (hderiv : deriv (fun ε ↦ perturbedEval q₁ φ₁ r ζ k ε θ) 0 =
      deriv (fun ε ↦ perturbedEval q₂ φ₂ r ζ k ε θ) 0) (hcos : Real.cos (k * θ) ≠ 0) :
    q₁' * ζ + φ₁ r = q₂' * ζ + φ₂ r := by
  rw [(hasDerivAt_perturbedEval_zero hq₁ hφ₁ ζ k θ).deriv,
    (hasDerivAt_perturbedEval_zero hq₂ hφ₂ ζ k θ).deriv] at hderiv
  exact mul_right_cancel₀ hcos hderiv

/-- First-order perturbation continuity from eventual equality in a neighborhood of `ε = 0`. -/
theorem perturbation_continuity_of_eventuallyEq {q₁ q₂ φ₁ φ₂ : ℝ → ℝ} {q₁' q₂' r ζ θ : ℝ}
    {k : ℕ} (hq₁ : HasDerivAt q₁ q₁' r) (hq₂ : HasDerivAt q₂ q₂' r)
    (hφ₁ : ContinuousAt φ₁ r) (hφ₂ : ContinuousAt φ₂ r)
    (heq : (fun ε ↦ perturbedEval q₁ φ₁ r ζ k ε θ) =ᶠ[𝓝 0]
      fun ε ↦ perturbedEval q₂ φ₂ r ζ k ε θ) (hcos : Real.cos (k * θ) ≠ 0) :
    q₁' * ζ + φ₁ r = q₂' * ζ + φ₂ r :=
  perturbation_continuity hq₁ hq₂ hφ₁ hφ₂ heq.deriv_eq hcos

/-- First-order perturbation continuity from `o(ε)` asymptotic agreement at `ε = 0`. -/
theorem perturbation_continuity_of_isLittleO {q₁ q₂ φ₁ φ₂ : ℝ → ℝ} {q₁' q₂' r ζ θ : ℝ}
    {k : ℕ} (hq₁ : HasDerivAt q₁ q₁' r) (hq₂ : HasDerivAt q₂ q₂' r)
    (hφ₁ : ContinuousAt φ₁ r) (hφ₂ : ContinuousAt φ₂ r)
    (ho : (fun ε ↦ perturbedEval q₁ φ₁ r ζ k ε θ - perturbedEval q₂ φ₂ r ζ k ε θ) =o[𝓝 0] id)
    (hcos : Real.cos (k * θ) ≠ 0) :
    q₁' * ζ + φ₁ r = q₂' * ζ + φ₂ r := by
  have hd_sub := (hasDerivAt_perturbedEval_zero hq₁ hφ₁ ζ k θ).fun_sub
    (hasDerivAt_perturbedEval_zero hq₂ hφ₂ ζ k θ)
  have hval : perturbedEval q₁ φ₁ r ζ k 0 θ - perturbedEval q₂ φ₂ r ζ k 0 θ = 0 :=
    tendsto_nhds_unique hd_sub.continuousAt.tendsto (ho.tendsto_zero_of_tendsto tendsto_id)
  have h0 : HasDerivAt
      (fun ε ↦ perturbedEval q₁ φ₁ r ζ k ε θ - perturbedEval q₂ φ₂ r ζ k ε θ) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hrew : (fun h : ℝ ↦
        (perturbedEval q₁ φ₁ r ζ k (0 + h) θ - perturbedEval q₂ φ₂ r ζ k (0 + h) θ) -
          (perturbedEval q₁ φ₁ r ζ k 0 θ - perturbedEval q₂ φ₂ r ζ k 0 θ) - h • (0 : ℝ)) =
        fun ε ↦ perturbedEval q₁ φ₁ r ζ k ε θ - perturbedEval q₂ φ₂ r ζ k ε θ := by
      ext ε; simp only [zero_add, smul_zero, sub_zero, hval]
    rw [hrew]; exact ho
  exact mul_right_cancel₀ hcos (sub_eq_zero.mp (hd_sub.unique h0))

/-- First-order perturbation continuity evaluated at `θ = 0` (no angular nonvanishing
hypothesis). -/
theorem perturbation_continuity_at_zero {q₁ q₂ φ₁ φ₂ : ℝ → ℝ} {q₁' q₂' r ζ : ℝ} {k : ℕ}
    (hq₁ : HasDerivAt q₁ q₁' r) (hq₂ : HasDerivAt q₂ q₂' r)
    (hφ₁ : ContinuousAt φ₁ r) (hφ₂ : ContinuousAt φ₂ r)
    (hderiv : deriv (fun ε ↦ perturbedEval q₁ φ₁ r ζ k ε 0) 0 =
      deriv (fun ε ↦ perturbedEval q₂ φ₂ r ζ k ε 0) 0) :
    q₁' * ζ + φ₁ r = q₂' * ζ + φ₂ r :=
  perturbation_continuity hq₁ hq₂ hφ₁ hφ₂ hderiv (by simp)

/-- When `q₁' = q₂'`, first-order perturbation continuity reduces to `φ₁ r = φ₂ r`. -/
theorem perturbation_continuity_eq_of_deriv_eq {q₁ q₂ φ₁ φ₂ : ℝ → ℝ} {q₁' q₂' r ζ θ : ℝ}
    {k : ℕ} (hq₁ : HasDerivAt q₁ q₁' r) (hq₂ : HasDerivAt q₂ q₂' r)
    (hφ₁ : ContinuousAt φ₁ r) (hφ₂ : ContinuousAt φ₂ r)
    (hderiv : deriv (fun ε ↦ perturbedEval q₁ φ₁ r ζ k ε θ) 0 =
      deriv (fun ε ↦ perturbedEval q₂ φ₂ r ζ k ε θ) 0)
    (hcos : Real.cos (k * θ) ≠ 0) (hq_eq : q₁' = q₂') :
    φ₁ r = φ₂ r := by
  have h := perturbation_continuity hq₁ hq₂ hφ₁ hφ₂ hderiv hcos; rw [hq_eq] at h; linarith

end PerturbationContinuity

/-! ### 3. Perturbed Normal Vector and Appendix A Lemma A.2 (`lemma:continuous_derivative`) -/

section PerturbedNormalAndDerivContinuity

/-- Counterclockwise perturbed interface curve `θ ↦ perturbedRadius r ζ k ε θ • polarUnitVec θ`. -/
def perturbedCurve (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  perturbedRadius r ζ k ε θ • polarUnitVec θ

theorem perturbedCurve_def (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    perturbedCurve r ζ k ε θ = perturbedRadius r ζ k ε θ • polarUnitVec θ := rfl

@[simp]
theorem perturbedCurve_zero (r ζ : ℝ) (k : ℕ) (θ : ℝ) :
    perturbedCurve r ζ k 0 θ = r • polarUnitVec θ := by simp [perturbedCurve_def]

/-- Clockwise perturbed interface curve `θ ↦ perturbedRadius r ζ k ε θ • polarUnitVec (-θ)`. -/
def perturbedCurveCW (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  perturbedRadius r ζ k ε θ • polarUnitVec (-θ)

theorem perturbedCurveCW_def (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    perturbedCurveCW r ζ k ε θ = perturbedRadius r ζ k ε θ • polarUnitVec (-θ) := rfl

@[simp]
theorem perturbedCurveCW_zero (r ζ : ℝ) (k : ℕ) (θ : ℝ) :
    perturbedCurveCW r ζ k 0 θ = r • polarUnitVec (-θ) := by simp [perturbedCurveCW_def]

/-- Angle-reversal relation between `perturbedCurveCW` and `perturbedCurve`. -/
theorem perturbedCurveCW_eq_comp_neg (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    perturbedCurveCW r ζ k ε θ = perturbedCurve r ζ k ε (-θ) := by
  rw [perturbedCurveCW_def, perturbedCurve_def, perturbedRadius_def, perturbedRadius_def]
  simp [Real.cos_neg]

/-- Angular tangent derivative of `perturbedCurve r ζ k ε` at `θ`. -/
theorem hasDerivAt_perturbedCurve_theta (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    HasDerivAt (perturbedCurve r ζ k ε)
      (-(ε * (k : ℝ) * ζ * Real.sin (k * θ)) • polarUnitVec θ +
        perturbedRadius r ζ k ε θ • polarTanVec θ) θ := by
  rw [(rfl : perturbedCurve r ζ k ε = fun φ ↦ perturbedRadius r ζ k ε φ • polarUnitVec φ)]
  exact ((hasDerivAt_perturbedRadius_theta r ζ k ε θ).fun_smul
    (hasDerivAt_polarUnitVec θ)).congr_deriv (add_comm _ _)

/-- Pointwise angular derivative `deriv (perturbedCurve r ζ k ε) θ`. -/
theorem deriv_perturbedCurve_theta (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    deriv (perturbedCurve r ζ k ε) θ =
      -(ε * (k : ℝ) * ζ * Real.sin (k * θ)) • polarUnitVec θ +
        perturbedRadius r ζ k ε θ • polarTanVec θ :=
  (hasDerivAt_perturbedCurve_theta r ζ k ε θ).deriv

/-- Outward unit normal vector to `perturbedCurve r ζ k ε` at angle `θ`. -/
def perturbedNormalVec (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let v := perturbedRadius r ζ k ε θ • polarUnitVec θ +
    (ε * (k : ℝ) * ζ * Real.sin (k * θ)) • polarTanVec θ
  ‖v‖⁻¹ • v

theorem perturbedNormalVec_def (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    perturbedNormalVec r ζ k ε θ =
      let v := perturbedRadius r ζ k ε θ • polarUnitVec θ +
        (ε * (k : ℝ) * ζ * Real.sin (k * θ)) • polarTanVec θ
      ‖v‖⁻¹ • v := rfl

private lemma norm_polar_comb (a b θ : ℝ) :
    ‖a • polarUnitVec θ + b • polarTanVec θ‖ = √(a ^ 2 + b ^ 2) := by
  have hsq : ‖a • polarUnitVec θ + b • polarTanVec θ‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, inner_polarUnitVec_polarTanVec, inner_polarTanVec_polarUnitVec,
      real_inner_self_eq_norm_sq, norm_polarUnitVec, norm_polarTanVec]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

@[simp]
theorem perturbedNormalVec_zero {r : ℝ} (hr : 0 < r) (ζ : ℝ) (k : ℕ) (θ : ℝ) :
    perturbedNormalVec r ζ k 0 θ = polarUnitVec θ := by
  rw [perturbedNormalVec_def]
  simp only [zero_mul, zero_smul, add_zero, perturbedRadius_zero, norm_smul, norm_polarUnitVec,
    mul_one, Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- `perturbedNormalVec` is orthogonal to `deriv (perturbedCurve r ζ k ε) θ`. -/
theorem inner_deriv_perturbedCurve_perturbedNormalVec (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    ⟪deriv (perturbedCurve r ζ k ε) θ, perturbedNormalVec r ζ k ε θ⟫_ℝ = 0 := by
  rw [deriv_perturbedCurve_theta, perturbedNormalVec_def]
  simp only [inner_smul_right, inner_add_left, inner_add_right, inner_smul_left,
    conj_trivial, real_inner_self_eq_norm_sq, norm_polarUnitVec, norm_polarTanVec,
    inner_polarUnitVec_polarTanVec, inner_polarTanVec_polarUnitVec]; ring

/-- Whenever `perturbedRadius r ζ k ε θ ≠ 0`, `perturbedNormalVec` has unit norm `1`. -/
theorem norm_perturbedNormalVec_of_radius_ne_zero {r ζ : ℝ} {k : ℕ} {ε θ : ℝ}
    (hR : perturbedRadius r ζ k ε θ ≠ 0) : ‖perturbedNormalVec r ζ k ε θ‖ = 1 := by
  rw [perturbedNormalVec_def]; dsimp only
  set v := perturbedRadius r ζ k ε θ • polarUnitVec θ +
    (ε * (k : ℝ) * ζ * Real.sin (k * θ)) • polarTanVec θ
  have hpos : 0 < perturbedRadius r ζ k ε θ ^ 2 + (ε * (k : ℝ) * ζ * Real.sin (k * θ)) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hR) (sq_nonneg _)
  have hv : ‖v‖ ≠ 0 := by rw [norm_polar_comb]; exact (Real.sqrt_pos.mpr hpos).ne'
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]

/-- For `r ≠ 0`, `perturbedNormalVec r ζ k ε θ` has unit norm `1` for small `ε`. -/
theorem eventually_norm_perturbedNormalVec {r : ℝ} (hr : r ≠ 0) (ζ : ℝ) (k : ℕ) (θ : ℝ) :
    ∀ᶠ ε in 𝓝 0, ‖perturbedNormalVec r ζ k ε θ‖ = 1 :=
  ((hasDerivAt_perturbedRadius_eps r ζ k 0 θ).continuousAt.eventually_ne
    (by simpa using hr)).mono fun _ hR ↦ norm_perturbedNormalVec_of_radius_ne_zero hR

private lemma inner_polarUnitVec_perturbedNormalVec_eq (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    ⟪polarUnitVec θ, perturbedNormalVec r ζ k ε θ⟫_ℝ =
      perturbedRadius r ζ k ε θ /
        √(perturbedRadius r ζ k ε θ ^ 2 + (ε * (k : ℝ) * ζ * Real.sin (k * θ)) ^ 2) := by
  rw [perturbedNormalVec_def]; dsimp only
  rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_polarUnitVec, inner_polarUnitVec_polarTanVec,
    norm_polar_comb]; ring

private lemma inner_polarTanVec_perturbedNormalVec_eq (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    ⟪polarTanVec θ, perturbedNormalVec r ζ k ε θ⟫_ℝ =
      (ε * (k : ℝ) * ζ * Real.sin (k * θ)) /
        √(perturbedRadius r ζ k ε θ ^ 2 + (ε * (k : ℝ) * ζ * Real.sin (k * θ)) ^ 2) := by
  rw [perturbedNormalVec_def]; dsimp only
  rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_polarTanVec_polarUnitVec, real_inner_self_eq_norm_sq, norm_polarTanVec,
    norm_polar_comb]; ring

private lemma hasDerivAt_perturbedAng_eps (ζ : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun ε ↦ ε * (k : ℝ) * ζ * Real.sin (k * θ)) ((k : ℝ) * ζ * Real.sin (k * θ)) 0 := by
  rw [(by ext ε; ring : (fun ε ↦ ε * (k : ℝ) * ζ * Real.sin (k * θ)) =
    fun ε ↦ ε * ((k : ℝ) * ζ * Real.sin (k * θ)))]
  simpa using (hasDerivAt_id 0).mul_const ((k : ℝ) * ζ * Real.sin (k * θ))

private lemma hasDerivAt_perturbedNormalDenom {r : ℝ} (hr : 0 < r) (ζ : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt
      (fun ε ↦ √(perturbedRadius r ζ k ε θ ^ 2 + (ε * (k : ℝ) * ζ * Real.sin (k * θ)) ^ 2))
      (ζ * Real.cos (k * θ)) 0 := by
  have hsum := ((hasDerivAt_perturbedRadius_eps r ζ k 0 θ).fun_pow 2).fun_add
    ((hasDerivAt_perturbedAng_eps ζ k θ).fun_pow 2)
  have hs0 : √(perturbedRadius r ζ k 0 θ ^ 2 + (0 * (k : ℝ) * ζ * Real.sin (k * θ)) ^ 2) = r := by
    simp [Real.sqrt_sq hr.le]
  refine (hsum.sqrt (by simp [hr.ne'])).congr_deriv ?_
  rw [hs0, perturbedRadius_zero]; field_simp [hr.ne']; ring

/-- First-order variation of the radial normal component `n_r(ε)` at `ε = 0` is `0`. -/
theorem hasDerivAt_inner_polarUnitVec_perturbedNormalVec {r : ℝ} (hr : 0 < r) (ζ : ℝ)
    (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun ε ↦ ⟪polarUnitVec θ, perturbedNormalVec r ζ k ε θ⟫_ℝ) 0 0 := by
  rw [(funext fun ε ↦ inner_polarUnitVec_perturbedNormalVec_eq r ζ k ε θ :
    (fun ε ↦ ⟪polarUnitVec θ, perturbedNormalVec r ζ k ε θ⟫_ℝ) = _)]
  have hd0 : √(perturbedRadius r ζ k 0 θ ^ 2 + (0 * (k : ℝ) * ζ * Real.sin (k * θ)) ^ 2) = r := by
    simp [Real.sqrt_sq hr.le]
  refine ((hasDerivAt_perturbedRadius_eps r ζ k 0 θ).fun_div
    (hasDerivAt_perturbedNormalDenom hr ζ k θ) (by rw [hd0]; exact hr.ne')).congr_deriv ?_
  rw [hd0, perturbedRadius_zero]; ring

/-- First-order variation of the angular normal component `n_θ(ε)` at `ε = 0` is
`((k : ℝ) * ζ / r) * sin (k * θ)`. -/
theorem hasDerivAt_inner_polarTanVec_perturbedNormalVec {r : ℝ} (hr : 0 < r) (ζ : ℝ)
    (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun ε ↦ ⟪polarTanVec θ, perturbedNormalVec r ζ k ε θ⟫_ℝ)
      (((k : ℝ) * ζ / r) * Real.sin (k * θ)) 0 := by
  rw [(funext fun ε ↦ inner_polarTanVec_perturbedNormalVec_eq r ζ k ε θ :
    (fun ε ↦ ⟪polarTanVec θ, perturbedNormalVec r ζ k ε θ⟫_ℝ) = _)]
  have hd0 : √(perturbedRadius r ζ k 0 θ ^ 2 + (0 * (k : ℝ) * ζ * Real.sin (k * θ)) ^ 2) = r := by
    simp [Real.sqrt_sq hr.le]
  refine ((hasDerivAt_perturbedAng_eps ζ k θ).fun_div
    (hasDerivAt_perturbedNormalDenom hr ζ k θ) (by rw [hd0]; exact hr.ne')).congr_deriv ?_
  rw [hd0]; simp only [zero_mul, sub_zero]; field_simp [hr.ne']

/-- **Planar normal-derivative expansion (`eq:appendix_gradient`)** on vector gradients. -/
theorem hasDerivAt_normalDeriv_vector_zero {q' φ' tang : ℝ → ℝ} {q'' r ζ : ℝ} {k : ℕ} {θ : ℝ}
    (hr : 0 < r) (hq' : HasDerivAt q' q'' r) (hφ' : ContinuousAt φ' r)
    (htang : ContinuousAt tang 0) :
    HasDerivAt
      (fun ε ↦ ⟪q' (perturbedRadius r ζ k ε θ) • polarUnitVec θ +
        ε • ((φ' (perturbedRadius r ζ k ε θ) * Real.cos (k * θ)) • polarUnitVec θ +
          tang ε • polarTanVec θ),
        perturbedNormalVec r ζ k ε θ⟫_ℝ)
      ((q'' * ζ + φ' r) * Real.cos (k * θ)) 0 := by
  have hsplit : (fun ε ↦ ⟪q' (perturbedRadius r ζ k ε θ) • polarUnitVec θ +
      ε • ((φ' (perturbedRadius r ζ k ε θ) * Real.cos (k * θ)) • polarUnitVec θ +
        tang ε • polarTanVec θ), perturbedNormalVec r ζ k ε θ⟫_ℝ) =
      fun ε ↦ perturbedEval q' φ' r ζ k ε θ * ⟪polarUnitVec θ, perturbedNormalVec r ζ k ε θ⟫_ℝ +
        (ε * tang ε) * ⟪polarTanVec θ, perturbedNormalVec r ζ k ε θ⟫_ℝ := by
    ext ε; rw [perturbedEval_def]; simp only [inner_add_left, inner_smul_left, conj_trivial]; ring
  rw [hsplit]
  have hterm1 := (hasDerivAt_perturbedEval_zero hq' hφ' ζ k θ).fun_mul
    (hasDerivAt_inner_polarUnitVec_perturbedNormalVec hr ζ k θ)
  have hterm2 := (hasDerivAt_id_mul_zero_of_continuousAt htang).fun_mul
    (hasDerivAt_inner_polarTanVec_perturbedNormalVec hr ζ k θ)
  refine (hterm1.fun_add hterm2).congr_deriv ?_
  have hnr0 : ⟪polarUnitVec θ, perturbedNormalVec r ζ k 0 θ⟫_ℝ = 1 := by
    rw [perturbedNormalVec_zero hr, real_inner_self_eq_norm_sq, norm_polarUnitVec, one_pow]
  have hnt0 : ⟪polarTanVec θ, perturbedNormalVec r ζ k 0 θ⟫_ℝ = 0 := by
    rw [perturbedNormalVec_zero hr, inner_polarTanVec_polarUnitVec]
  rw [hnr0, hnt0]; simp only [mul_one, mul_zero, zero_mul, add_zero]

/-- **Planar normal-derivative expansion for 2D scalar fields (`eq:appendix_gradient`)**. -/
theorem hasDerivAt_inner_gradient_perturbedCurve_zero
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {q q' φ φ' : ℝ → ℝ} {q'' r ζ : ℝ} {k : ℕ} {θ : ℝ}
    (hr : 0 < r) (hq : ∀ᶠ s in 𝓝 r, HasDerivAt q (q' s) s) (hq' : HasDerivAt q' q'' r)
    (hφ : ∀ᶠ s in 𝓝 r, HasDerivAt φ (φ' s) s) (hφ' : ContinuousAt φ' r)
    (hu_diff : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (u ε) (perturbedCurve r ζ k ε θ))
    (hu_rad : ∀ᶠ ε in 𝓝 0, (fun s ↦ u ε (s • polarUnitVec θ)) =ᶠ[𝓝 (perturbedRadius r ζ k ε θ)]
      fun s ↦ q s + ε * φ s * Real.cos (k * θ))
    (hu_ang : ∀ᶠ ε in 𝓝 0, (fun ψ ↦ u ε (perturbedRadius r ζ k ε θ • polarUnitVec ψ)) =ᶠ[𝓝 θ]
      fun ψ ↦ q (perturbedRadius r ζ k ε θ) +
        ε * φ (perturbedRadius r ζ k ε θ) * Real.cos (k * ψ)) :
    HasDerivAt (fun ε ↦ ⟪∇ (u ε) (perturbedCurve r ζ k ε θ), perturbedNormalVec r ζ k ε θ⟫_ℝ)
      ((q'' * ζ + φ' r) * Real.cos (k * θ)) 0 := by
  let tang : ℝ → ℝ := fun ε ↦
    -((k : ℝ) * φ (perturbedRadius r ζ k ε θ) / perturbedRadius r ζ k ε θ) * Real.sin (k * θ)
  have hR_cont := (hasDerivAt_perturbedRadius_eps r ζ k 0 θ).continuousAt
  have hR_tend : Tendsto (fun ε ↦ perturbedRadius r ζ k ε θ) (𝓝 0) (𝓝 r) := by
    simpa [perturbedRadius_zero] using hR_cont.tendsto
  have hφ0 : ContinuousAt φ (perturbedRadius r ζ k 0 θ) := by
    simpa using hφ.self_of_nhds.continuousAt
  have hφ_comp : ContinuousAt (fun ε ↦ φ (perturbedRadius r ζ k ε θ)) 0 :=
    ContinuousAt.comp (f := fun ε ↦ perturbedRadius r ζ k ε θ) hφ0 hR_cont
  have htang : ContinuousAt tang 0 :=
    (((continuousAt_const.mul hφ_comp).div hR_cont
      (by simpa [perturbedRadius_zero] using hr.ne')).neg).mul continuousAt_const
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr
  have hev : (fun ε ↦ ⟪∇ (u ε) (perturbedCurve r ζ k ε θ), perturbedNormalVec r ζ k ε θ⟫_ℝ) =ᶠ[𝓝 0]
      fun ε ↦ ⟪q' (perturbedRadius r ζ k ε θ) • polarUnitVec θ +
        ε • ((φ' (perturbedRadius r ζ k ε θ) * Real.cos (k * θ)) • polarUnitVec θ +
          tang ε • polarTanVec θ), perturbedNormalVec r ζ k ε θ⟫_ℝ := by
    filter_upwards [hR_tend hmem, hR_tend hq, hR_tend hφ, hu_diff, hu_rad, hu_ang] with
      ε hRpos hqε hφε hdiff hrad hang
    have hgrad_rad : ⟪∇ (u ε) (perturbedCurve r ζ k ε θ), polarUnitVec θ⟫_ℝ =
        q' (perturbedRadius r ζ k ε θ) + ε * φ' (perturbedRadius r ζ k ε θ) * Real.cos (k * θ) := by
      rw [perturbedCurve_def, inner_gradient_eq_deriv_radial hdiff,
        (by exact hrad : (fun s ↦ u ε (s • polarUnitVec θ)) =ᶠ[𝓝 _] _).deriv_eq]
      exact ((hqε.fun_add ((hφε.const_mul ε).mul_const (Real.cos (k * θ)))).congr_deriv
        (by ring)).deriv
    have hgrad_ang : ⟪∇ (u ε) (perturbedCurve r ζ k ε θ), polarTanVec θ⟫_ℝ = ε * tang ε := by
      rw [perturbedCurve_def, inner_gradient_eq_deriv_angular hRpos.ne' hdiff,
        (by exact hang : (fun ψ ↦ u ε (_ • polarUnitVec ψ)) =ᶠ[𝓝 θ] _).deriv_eq,
        (((hasDerivAt_cos_nat_mul k θ).const_mul
          (ε * φ (perturbedRadius r ζ k ε θ))).const_add _).deriv]
      simp only [tang]; ring
    rw [vector_eq_polar_frame (∇ (u ε) (perturbedCurve r ζ k ε θ)) θ, hgrad_rad, hgrad_ang]
    congr 1; module
  exact (hasDerivAt_normalDeriv_vector_zero hr hq' hφ' htang).congr_of_eventuallyEq hev

/-- First-order flux continuity across `perturbedRadius` (`eq:BC_compatability`). -/
theorem perturbation_flux_continuity
    {q₁' q₂' φ₁' φ₂' tang₁ tang₂ : ℝ → ℝ} {q₁'' q₂'' r ζ θ d₁ d₂ : ℝ} {k : ℕ}
    (hr : 0 < r) (hq₁' : HasDerivAt q₁' q₁'' r) (hq₂' : HasDerivAt q₂' q₂'' r)
    (hφ₁' : ContinuousAt φ₁' r) (hφ₂' : ContinuousAt φ₂' r)
    (htang₁ : ContinuousAt tang₁ 0) (htang₂ : ContinuousAt tang₂ 0)
    (hderiv :
      deriv (fun ε ↦ d₁ * ⟪q₁' (perturbedRadius r ζ k ε θ) • polarUnitVec θ +
        ε • ((φ₁' (perturbedRadius r ζ k ε θ) * Real.cos (k * θ)) • polarUnitVec θ +
          tang₁ ε • polarTanVec θ), perturbedNormalVec r ζ k ε θ⟫_ℝ) 0 =
      deriv (fun ε ↦ d₂ * ⟪q₂' (perturbedRadius r ζ k ε θ) • polarUnitVec θ +
        ε • ((φ₂' (perturbedRadius r ζ k ε θ) * Real.cos (k * θ)) • polarUnitVec θ +
          tang₂ ε • polarTanVec θ), perturbedNormalVec r ζ k ε θ⟫_ℝ) 0)
    (hcos : Real.cos (k * θ) ≠ 0) :
    d₁ * (q₁'' * ζ + φ₁' r) = d₂ * (q₂'' * ζ + φ₂' r) := by
  have h1 := ((hasDerivAt_normalDeriv_vector_zero (ζ := ζ) (k := k) (θ := θ)
    hr hq₁' hφ₁' htang₁).const_mul d₁).deriv
  have h2 := ((hasDerivAt_normalDeriv_vector_zero (ζ := ζ) (k := k) (θ := θ)
    hr hq₂' hφ₂' htang₂).const_mul d₂).deriv
  rw [h1, h2] at hderiv
  exact mul_right_cancel₀ hcos (by simpa [mul_assoc] using hderiv)

/-- **First-order normal-derivative continuity**: normal-derivative continuity across
`perturbedRadius` implies `q₁'' * ζ + φ₁' r = q₂'' * ζ + φ₂' r`. -/
theorem perturbation_derivative_continuity
    {q₁' q₂' φ₁' φ₂' tang₁ tang₂ : ℝ → ℝ} {q₁'' q₂'' r ζ θ : ℝ} {k : ℕ}
    (hr : 0 < r) (hq₁' : HasDerivAt q₁' q₁'' r) (hq₂' : HasDerivAt q₂' q₂'' r)
    (hφ₁' : ContinuousAt φ₁' r) (hφ₂' : ContinuousAt φ₂' r)
    (htang₁ : ContinuousAt tang₁ 0) (htang₂ : ContinuousAt tang₂ 0)
    (hderiv :
      deriv (fun ε ↦ ⟪q₁' (perturbedRadius r ζ k ε θ) • polarUnitVec θ +
        ε • ((φ₁' (perturbedRadius r ζ k ε θ) * Real.cos (k * θ)) • polarUnitVec θ +
          tang₁ ε • polarTanVec θ), perturbedNormalVec r ζ k ε θ⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪q₂' (perturbedRadius r ζ k ε θ) • polarUnitVec θ +
        ε • ((φ₂' (perturbedRadius r ζ k ε θ) * Real.cos (k * θ)) • polarUnitVec θ +
          tang₂ ε • polarTanVec θ), perturbedNormalVec r ζ k ε θ⟫_ℝ) 0)
    (hcos : Real.cos (k * θ) ≠ 0) : q₁'' * ζ + φ₁' r = q₂'' * ζ + φ₂' r := by
  have h := perturbation_flux_continuity (d₁ := 1) (d₂ := 1) hr hq₁' hq₂' hφ₁' hφ₂' htang₁ htang₂
    (by simpa only [one_mul] using hderiv) hcos
  simpa only [one_mul] using h

/-- First-order normal-derivative continuity evaluated at `θ = 0` (no angular nonvanishing
hypothesis). -/
theorem perturbation_derivative_continuity_at_zero
    {q₁' q₂' φ₁' φ₂' tang₁ tang₂ : ℝ → ℝ} {q₁'' q₂'' r ζ : ℝ} {k : ℕ}
    (hr : 0 < r) (hq₁' : HasDerivAt q₁' q₁'' r) (hq₂' : HasDerivAt q₂' q₂'' r)
    (hφ₁' : ContinuousAt φ₁' r) (hφ₂' : ContinuousAt φ₂' r)
    (htang₁ : ContinuousAt tang₁ 0) (htang₂ : ContinuousAt tang₂ 0)
    (hderiv :
      deriv (fun ε ↦ ⟪q₁' (perturbedRadius r ζ k ε 0) • polarUnitVec 0 +
        ε • ((φ₁' (perturbedRadius r ζ k ε 0) * Real.cos (k * 0)) • polarUnitVec 0 +
          tang₁ ε • polarTanVec 0), perturbedNormalVec r ζ k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪q₂' (perturbedRadius r ζ k ε 0) • polarUnitVec 0 +
        ε • ((φ₂' (perturbedRadius r ζ k ε 0) * Real.cos (k * 0)) • polarUnitVec 0 +
          tang₂ ε • polarTanVec 0), perturbedNormalVec r ζ k ε 0⟫_ℝ) 0) :
    q₁'' * ζ + φ₁' r = q₂'' * ζ + φ₂' r :=
  perturbation_derivative_continuity hr hq₁' hq₂' hφ₁' hφ₂' htang₁ htang₂ hderiv (by simp)

/-- Flux continuity for genuine 2D scalar fields `u₁, u₂` matching the polar expansion. -/
theorem perturbation_flux_continuity_of_gradient
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {q₁ q₁' φ₁ φ₁' q₂ q₂' φ₂ φ₂' : ℝ → ℝ}
    {q₁'' q₂'' r ζ θ d₁ d₂ : ℝ} {k : ℕ} (hr : 0 < r)
    (hq₁ : ∀ᶠ s in 𝓝 r, HasDerivAt q₁ (q₁' s) s) (hq₁' : HasDerivAt q₁' q₁'' r)
    (hφ₁ : ∀ᶠ s in 𝓝 r, HasDerivAt φ₁ (φ₁' s) s) (hφ₁' : ContinuousAt φ₁' r)
    (hq₂ : ∀ᶠ s in 𝓝 r, HasDerivAt q₂ (q₂' s) s) (hq₂' : HasDerivAt q₂' q₂'' r)
    (hφ₂ : ∀ᶠ s in 𝓝 r, HasDerivAt φ₂ (φ₂' s) s) (hφ₂' : ContinuousAt φ₂' r)
    (hu₁_diff : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (u₁ ε) (perturbedCurve r ζ k ε θ))
    (hu₁_rad : ∀ᶠ ε in 𝓝 0, (fun s ↦ u₁ ε (s • polarUnitVec θ)) =ᶠ[𝓝 (perturbedRadius r ζ k ε θ)]
      fun s ↦ q₁ s + ε * φ₁ s * Real.cos (k * θ))
    (hu₁_ang : ∀ᶠ ε in 𝓝 0, (fun ψ ↦ u₁ ε (perturbedRadius r ζ k ε θ • polarUnitVec ψ)) =ᶠ[𝓝 θ]
      fun ψ ↦ q₁ (perturbedRadius r ζ k ε θ) +
        ε * φ₁ (perturbedRadius r ζ k ε θ) * Real.cos (k * ψ))
    (hu₂_diff : ∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (u₂ ε) (perturbedCurve r ζ k ε θ))
    (hu₂_rad : ∀ᶠ ε in 𝓝 0, (fun s ↦ u₂ ε (s • polarUnitVec θ)) =ᶠ[𝓝 (perturbedRadius r ζ k ε θ)]
      fun s ↦ q₂ s + ε * φ₂ s * Real.cos (k * θ))
    (hu₂_ang : ∀ᶠ ε in 𝓝 0, (fun ψ ↦ u₂ ε (perturbedRadius r ζ k ε θ • polarUnitVec ψ)) =ᶠ[𝓝 θ]
      fun ψ ↦ q₂ (perturbedRadius r ζ k ε θ) +
        ε * φ₂ (perturbedRadius r ζ k ε θ) * Real.cos (k * ψ))
    (hderiv : deriv (fun ε ↦ d₁ * ⟪∇ (u₁ ε) (perturbedCurve r ζ k ε θ),
        perturbedNormalVec r ζ k ε θ⟫_ℝ) 0 =
      deriv (fun ε ↦ d₂ * ⟪∇ (u₂ ε) (perturbedCurve r ζ k ε θ),
        perturbedNormalVec r ζ k ε θ⟫_ℝ) 0) (hcos : Real.cos (k * θ) ≠ 0) :
    d₁ * (q₁'' * ζ + φ₁' r) = d₂ * (q₂'' * ζ + φ₂' r) := by
  have h1 := ((hasDerivAt_inner_gradient_perturbedCurve_zero hr hq₁ hq₁' hφ₁ hφ₁'
    hu₁_diff hu₁_rad hu₁_ang).const_mul d₁).deriv
  have h2 := ((hasDerivAt_inner_gradient_perturbedCurve_zero hr hq₂ hq₂' hφ₂ hφ₂'
    hu₂_diff hu₂_rad hu₂_ang).const_mul d₂).deriv
  rw [h1, h2] at hderiv; exact mul_right_cancel₀ hcos (by simpa [mul_assoc] using hderiv)

end PerturbedNormalAndDerivContinuity

/-! ### 4. First-Order Signed Curvature Variation (`eq:apx_curvature`,
`eq:perturbation_continuity_relations`) -/

section CurvatureVariation

private lemma planarCross_polar_comb (a b c d θ : ℝ) :
    planarCross (a • polarUnitVec θ + b • polarTanVec θ)
      (c • polarUnitVec θ + d • polarTanVec θ) = a * d - b * c := by
  simp only [planarCross_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply,
    polarTanVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (a * d - b * c) * Real.cos_sq_add_sin_sq θ

/-- Unperturbed counterclockwise circle curvature at `ε = 0` equals `1 / r`. -/
theorem planarSignedCurvature_perturbedCurve_zero {r : ℝ} (hr : 0 < r) (ζ : ℝ) (k : ℕ)
    (θ : ℝ) : planarSignedCurvature (perturbedCurve r ζ k 0) θ = 1 / r := by
  rw [(funext fun t ↦ perturbedCurve_zero r ζ k t :
    perturbedCurve r ζ k 0 = fun t ↦ r • polarUnitVec t), planarSignedCurvature_polar_circle hr]

private lemma planarSignedCurvature_perturbedCurve_eq (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    planarSignedCurvature (perturbedCurve r ζ k ε) θ =
      (perturbedRadius r ζ k ε θ ^ 2 -
          perturbedRadius r ζ k ε θ * (-(ε * (k : ℝ) ^ 2 * ζ * Real.cos (k * θ))) +
          2 * (-(ε * (k : ℝ) * ζ * Real.sin (k * θ))) ^ 2) /
        (√(perturbedRadius r ζ k ε θ ^ 2 +
          (-(ε * (k : ℝ) * ζ * Real.sin (k * θ))) ^ 2)) ^ 3 := by
  let R0 := perturbedRadius r ζ k ε
  let R1 : ℝ → ℝ := fun φ ↦ -(ε * (k : ℝ) * ζ * Real.sin (k * φ))
  let R2 : ℝ := -(ε * (k : ℝ) ^ 2 * ζ * Real.cos (k * θ))
  have hd1 : deriv (perturbedCurve r ζ k ε) =
      fun φ ↦ R1 φ • polarUnitVec φ + R0 φ • polarTanVec φ :=
    funext fun φ ↦ deriv_perturbedCurve_theta r ζ k ε φ
  have hR1 : HasDerivAt R1 R2 θ := by
    rw [(by ext φ; simp only [R1]; ring :
      R1 = fun φ ↦ -(ε * (k : ℝ) * ζ) * Real.sin ((k : ℝ) * φ))]
    exact ((hasDerivAt_sin_nat_mul k θ).const_mul (-(ε * (k : ℝ) * ζ))).congr_deriv
      (by simp only [R2]; ring)
  have hd2 : deriv (deriv (perturbedCurve r ζ k ε)) θ =
      (R2 - R0 θ) • polarUnitVec θ + (2 * R1 θ) • polarTanVec θ := by
    have ht1 := hR1.fun_smul (hasDerivAt_polarUnitVec θ)
    have ht2 := (hasDerivAt_perturbedRadius_theta r ζ k ε θ).fun_smul (hasDerivAt_polarTanVec θ)
    rw [hd1]; refine (ht1.fun_add ht2).deriv.trans ?_; module
  rw [planarSignedCurvature_def, hd2, hd1]; dsimp only
  rw [planarCross_polar_comb (R1 θ) (R0 θ) (R2 - R0 θ) (2 * R1 θ) θ,
    norm_polar_comb (R1 θ) (R0 θ) θ, add_comm (R1 θ ^ 2)]
  simp only [R0, R1, R2]; ring_nf

/-- **First-order signed curvature variation (`eq:apx_curvature`)** for `perturbedCurve`:
at `ε = 0`, its derivative is `((k ^ 2 - 1) / r ^ 2) * ζ * cos (k * θ)`. -/
theorem hasDerivAt_planarSignedCurvature_perturbed {r : ℝ} (hr : 0 < r) (ζ : ℝ) (k : ℕ)
    (θ : ℝ) :
    HasDerivAt (fun ε ↦ planarSignedCurvature (perturbedCurve r ζ k ε) θ)
      (((k : ℝ) ^ 2 - 1) / r ^ 2 * ζ * Real.cos (k * θ)) 0 := by
  rw [(funext fun ε ↦ planarSignedCurvature_perturbedCurve_eq r ζ k ε θ :
    (fun ε ↦ planarSignedCurvature (perturbedCurve r ζ k ε) θ) = _)]
  have hR0 := hasDerivAt_perturbedRadius_eps r ζ k 0 θ
  have hR1 : HasDerivAt (fun ε ↦ -(ε * (k : ℝ) * ζ * Real.sin (k * θ)))
      (-((k : ℝ) * ζ * Real.sin (k * θ))) 0 :=
    (hasDerivAt_perturbedAng_eps ζ k θ).fun_neg
  have hR2 : HasDerivAt (fun ε ↦ -(ε * (k : ℝ) ^ 2 * ζ * Real.cos (k * θ)))
      (-((k : ℝ) ^ 2 * ζ * Real.cos (k * θ))) 0 := by
    rw [(by ext ε; ring : (fun ε ↦ -(ε * (k : ℝ) ^ 2 * ζ * Real.cos (k * θ))) =
      fun ε ↦ ε * (-((k : ℝ) ^ 2 * ζ * Real.cos (k * θ))))]
    simpa using (hasDerivAt_id 0).mul_const (-((k : ℝ) ^ 2 * ζ * Real.cos (k * θ)))
  have hnum := ((hR0.fun_pow 2).fun_sub (hR0.fun_mul hR2)).fun_add ((hR1.fun_pow 2).const_mul 2)
  have hs0 : √(perturbedRadius r ζ k 0 θ ^ 2 +
      (-(0 * (k : ℝ) * ζ * Real.sin (k * θ))) ^ 2) = r := by simp [Real.sqrt_sq hr.le]
  have hsqrt : HasDerivAt
      (fun ε ↦ √(perturbedRadius r ζ k ε θ ^ 2 + (-(ε * (k : ℝ) * ζ * Real.sin (k * θ))) ^ 2))
      (ζ * Real.cos (k * θ)) 0 := by
    refine (((hR0.fun_pow 2).fun_add (hR1.fun_pow 2)).sqrt (by simp [hr.ne'])).congr_deriv ?_
    rw [hs0, perturbedRadius_zero]; field_simp [hr.ne']; ring
  refine (hnum.fun_div (hsqrt.fun_pow 3) (by rw [hs0]; exact pow_ne_zero 3 hr.ne')).congr_deriv ?_
  rw [hs0, perturbedRadius_zero]; simp only [zero_mul, neg_zero, mul_zero, sub_zero]
  field_simp [hr.ne']; ring

/-- Reversing parameterization negates planar signed curvature. -/
theorem planarSignedCurvature_comp_neg (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    planarSignedCurvature (fun t ↦ γ (-t)) θ = -planarSignedCurvature γ (-θ) := by
  have hd1 : deriv (fun t ↦ γ (-t)) = fun t ↦ -deriv γ (-t) := funext fun t ↦ deriv_comp_neg γ t
  have hd2 : deriv (deriv (fun t ↦ γ (-t))) θ = deriv (deriv γ) (-θ) := by
    rw [hd1]; change deriv (-(fun t ↦ deriv γ (-t))) θ = deriv (deriv γ) (-θ)
    rw [deriv.neg, deriv_comp_neg (deriv γ) θ, neg_neg]
  rw [planarSignedCurvature_def, planarSignedCurvature_def, planarCross_def, planarCross_def,
    hd2, hd1]
  simp only [PiLp.neg_apply, norm_neg]; ring

/-- Curvature reduction for `perturbedCurveCW` to
`-planarSignedCurvature (perturbedCurve ...) (-θ)`. -/
theorem planarSignedCurvature_perturbedCurveCW_eq (r ζ : ℝ) (k : ℕ) (ε θ : ℝ) :
    planarSignedCurvature (perturbedCurveCW r ζ k ε) θ =
      -planarSignedCurvature (perturbedCurve r ζ k ε) (-θ) := by
  rw [(funext fun t ↦ perturbedCurveCW_eq_comp_neg r ζ k ε t :
    perturbedCurveCW r ζ k ε = fun t ↦ perturbedCurve r ζ k ε (-t)),
    planarSignedCurvature_comp_neg]

/-- Unperturbed clockwise circle curvature at `ε = 0` equals `-1 / r`. -/
theorem planarSignedCurvature_perturbedCurveCW_zero {r : ℝ} (hr : 0 < r) (ζ : ℝ) (k : ℕ)
    (θ : ℝ) : planarSignedCurvature (perturbedCurveCW r ζ k 0) θ = -1 / r := by
  rw [planarSignedCurvature_perturbedCurveCW_eq, planarSignedCurvature_perturbedCurve_zero hr]
  ring

/-- **First-order signed curvature variation (`eq:apx_curvature`,
`eq:perturbation_continuity_relations`)** for `perturbedCurveCW`: at `ε = 0`, its derivative is
`-(((k ^ 2 - 1) / r ^ 2)) * ζ * cos (k * θ)`. -/
theorem hasDerivAt_planarSignedCurvature_perturbedCW {r : ℝ} (hr : 0 < r) (ζ : ℝ) (k : ℕ)
    (θ : ℝ) :
    HasDerivAt (fun ε ↦ planarSignedCurvature (perturbedCurveCW r ζ k ε) θ)
      (-(((k : ℝ) ^ 2 - 1) / r ^ 2) * ζ * Real.cos (k * θ)) 0 := by
  rw [(funext fun ε ↦ planarSignedCurvature_perturbedCurveCW_eq r ζ k ε θ :
    (fun ε ↦ planarSignedCurvature (perturbedCurveCW r ζ k ε) θ) = _)]
  refine (hasDerivAt_planarSignedCurvature_perturbed hr ζ k (-θ)).neg.congr_deriv ?_
  rw [mul_neg, Real.cos_neg]; ring

/-- **Young–Laplace first-order pressure jump (`eq:perturbation_continuity_relations`)**. -/
theorem perturbation_youngLaplace_continuity {p₁ p₂ φ₁ φ₂ : ℝ → ℝ} {p₁' p₂' r ζ θ σ : ℝ}
    {k : ℕ} (hr : 0 < r) (hp₁ : HasDerivAt p₁ p₁' r) (hp₂ : HasDerivAt p₂ p₂' r)
    (hφ₁ : ContinuousAt φ₁ r) (hφ₂ : ContinuousAt φ₂ r)
    (hderiv : deriv (fun ε ↦ perturbedEval p₁ φ₁ r ζ k ε θ) 0 =
      deriv (fun ε ↦ perturbedEval p₂ φ₂ r ζ k ε θ -
        σ * planarSignedCurvature (perturbedCurveCW r ζ k ε) θ) 0)
    (hcos : Real.cos (k * θ) ≠ 0) :
    φ₁ r = φ₂ r + (p₂' - p₁' + σ * (((k : ℝ) ^ 2 - 1) / r ^ 2)) * ζ := by
  have hd₁ := (hasDerivAt_perturbedEval_zero hp₁ hφ₁ ζ k θ).deriv
  have hd₂ := ((hasDerivAt_perturbedEval_zero hp₂ hφ₂ ζ k θ).fun_sub
    ((hasDerivAt_planarSignedCurvature_perturbedCW hr ζ k θ).const_mul σ)).deriv
  rw [hd₁, hd₂] at hderiv
  have hred : ((p₁' * ζ + φ₁ r) - (p₂' * ζ + φ₂ r +
      σ * (((k : ℝ) ^ 2 - 1) / r ^ 2) * ζ)) * Real.cos (k * θ) = 0 := by
    calc ((p₁' * ζ + φ₁ r) - (p₂' * ζ + φ₂ r +
          σ * (((k : ℝ) ^ 2 - 1) / r ^ 2) * ζ)) * Real.cos (k * θ)
        = (p₁' * ζ + φ₁ r) * Real.cos (k * θ) -
            ((p₂' * ζ + φ₂ r) * Real.cos (k * θ) -
              σ * (-(((k : ℝ) ^ 2 - 1) / r ^ 2) * ζ * Real.cos (k * θ))) := by ring
      _ = 0 := sub_eq_zero.mpr hderiv
  linarith [(mul_eq_zero.mp hred).resolve_right hcos]

end CurvatureVariation

/-! ### 5. Concrete Non-Degenerate Instantiations -/

section Instantiations

/-- Concrete harmonicity witness: `planarHarmonicMode 2 3 5` is harmonic on `{0}ᶜ`. -/
theorem harmonicOnNhd_planarHarmonicMode_example :
    HarmonicOnNhd (planarHarmonicMode 2 3 5) ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) :=
  harmonicOnNhd_planarHarmonicMode 2 3 5

/-- Evaluation of `planarHarmonicMode 2 3 5` at `(2, 0)` equals `53 / 4`. -/
theorem planarHarmonicMode_example_polar_zero :
    planarHarmonicMode 2 3 5 ((2 : ℝ) • polarUnitVec 0) = 53 / 4 := by
  rw [planarHarmonicMode_polar 2 3 5 2 0, planarRadialAmp_def]; norm_num

/-- Concrete entire-plane harmonicity witness: `planarHarmonicMode 2 3 0` is harmonic on
`Set.univ`. -/
theorem harmonicOnNhd_planarHarmonicMode_origin_example :
    HarmonicOnNhd (planarHarmonicMode 2 3 0) Set.univ :=
  harmonicOnNhd_planarHarmonicMode_univ 2 3

/-- Concrete clockwise curvature witness at `r = 1 / 3`, `k = 2`, `ε = 0`: curvature is `-3`. -/
theorem planarSignedCurvature_perturbedCW_example_zero (ζ θ : ℝ) :
    planarSignedCurvature (perturbedCurveCW (1 / 3) ζ 2 0) θ = -3 := by
  rw [planarSignedCurvature_perturbedCurveCW_zero (by norm_num)]; norm_num

/-- Concrete clockwise curvature variation witness at `r = 1 / 3`, `k = 2`: derivative at
`ε = 0` equals `-27 * ζ * cos (2 * θ)`. -/
theorem hasDerivAt_planarSignedCurvature_perturbedCW_example (ζ θ : ℝ) :
    HasDerivAt (fun ε ↦ planarSignedCurvature (perturbedCurveCW (1 / 3) ζ 2 ε) θ)
      (-27 * ζ * Real.cos (2 * θ)) 0 := by
  refine (hasDerivAt_planarSignedCurvature_perturbedCW
    (by norm_num : (0 : ℝ) < 1 / 3) ζ 2 θ).congr_deriv ?_
  norm_num

end Instantiations

end Papers.arxiv_2309_07889

end
