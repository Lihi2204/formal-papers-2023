module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2307_15210.Defs

/-!
# Quantum Coordinate Transformations, Charges $Q_2, Q_3$, and Commutativity

First half of Section 6 of `arXiv:2307.15210v1` (`Calogero.tex:509–531`): Jacobi and polar
coordinates, polar and Cartesian quantizations of $Q_2$ and $Q_3$, pullback equivalence on smooth
$R$-invariant functions, and proof that $[Q_2, Q_3] = 0$ on $C^5$ wavefunctions (incorporating
repaired prefactor and coupling in `quantumQ3Polar` relative to `Calogero.tex:523–529`).
-/

public section


namespace Papers.arxiv_2307_15210

open scoped Real

/-! ### Jacobi and Polar Coordinates -/

/-- Jacobi coordinates `(R, ζ, η)` for three particles (`Calogero.tex:513–515`). -/
noncomputable def jacobiCoords (q : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  ((q 0 + q 1 + q 2) / 3, (q 0 + q 1 - 2 * q 2) / Real.sqrt 6, (q 0 - q 1) / Real.sqrt 2)
theorem jacobiCoords_def (q : Fin 3 → ℝ) : jacobiCoords q = ((q 0 + q 1 + q 2) / 3,
    (q 0 + q 1 - 2 * q 2) / Real.sqrt 6, (q 0 - q 1) / Real.sqrt 2) := by rfl
@[simp] theorem jacobiCoords_fst (q : Fin 3 → ℝ) :
    (jacobiCoords q).1 = (q 0 + q 1 + q 2) / 3 := by rfl
@[simp] theorem jacobiCoords_snd_fst (q : Fin 3 → ℝ) :
    (jacobiCoords q).2.1 = (q 0 + q 1 - 2 * q 2) / Real.sqrt 6 := by rfl
@[simp] theorem jacobiCoords_snd_snd (q : Fin 3 → ℝ) :
    (jacobiCoords q).2.2 = (q 0 - q 1) / Real.sqrt 2 := by rfl

/-- Inverse Jacobi transformation from `(R, ζ, η)` to three-particle coordinates `Fin 3 → ℝ`. -/
noncomputable def jacobiToCart (R ζ η : ℝ) : Fin 3 → ℝ
  | 0 => R + ζ / Real.sqrt 6 + η / Real.sqrt 2 | 1 => R + ζ / Real.sqrt 6 - η / Real.sqrt 2
  | 2 => R - 2 * ζ / Real.sqrt 6
theorem jacobiToCart_def (R ζ η : ℝ) (i : Fin 3) : jacobiToCart R ζ η i = match i with
    | 0 => R + ζ / Real.sqrt 6 + η / Real.sqrt 2 | 1 => R + ζ / Real.sqrt 6 - η / Real.sqrt 2
    | 2 => R - 2 * ζ / Real.sqrt 6 := by fin_cases i <;> rfl
@[simp] theorem jacobiToCart_zero (R ζ η : ℝ) :
    jacobiToCart R ζ η 0 = R + ζ / Real.sqrt 6 + η / Real.sqrt 2 := by rfl
@[simp] theorem jacobiToCart_one (R ζ η : ℝ) :
    jacobiToCart R ζ η 1 = R + ζ / Real.sqrt 6 - η / Real.sqrt 2 := by rfl
@[simp] theorem jacobiToCart_two (R ζ η : ℝ) :
    jacobiToCart R ζ η 2 = R - 2 * ζ / Real.sqrt 6 := by rfl

/-- Polar Jacobi transformation `(R, r, φ) ↦ q` (`Calogero.tex:513–518`). -/
noncomputable def polarToJacobi (R r φ : ℝ) : Fin 3 → ℝ :=
  jacobiToCart R (r * Real.cos φ) (r * Real.sin φ)
theorem polarToJacobi_def (R r φ : ℝ) (i : Fin 3) : polarToJacobi R r φ i = match i with
    | 0 => R + r * Real.cos φ / Real.sqrt 6 + r * Real.sin φ / Real.sqrt 2
    | 1 => R + r * Real.cos φ / Real.sqrt 6 - r * Real.sin φ / Real.sqrt 2
    | 2 => R - 2 * (r * Real.cos φ) / Real.sqrt 6 := by fin_cases i <;> rfl
@[simp] theorem polarToJacobi_zero (R r φ : ℝ) : polarToJacobi R r φ 0 =
    R + r * Real.cos φ / Real.sqrt 6 + r * Real.sin φ / Real.sqrt 2 := by rfl
@[simp] theorem polarToJacobi_one (R r φ : ℝ) : polarToJacobi R r φ 1 =
    R + r * Real.cos φ / Real.sqrt 6 - r * Real.sin φ / Real.sqrt 2 := by rfl
@[simp] theorem polarToJacobi_two (R r φ : ℝ) :
    polarToJacobi R r φ 2 = R - 2 * (r * Real.cos φ) / Real.sqrt 6 := by rfl

private lemma sqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_pow4 : Real.sqrt 3 ^ 4 = 9 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sqrt3_sq]; norm_num
private lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma sqrt6_ne : Real.sqrt 6 ≠ 0 := by positivity
private lemma sqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
private lemma sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity

/-- Left inverse of `jacobiToCart`: `jacobiCoords (jacobiToCart R ζ η) = (R, ζ, η)`. -/
theorem jacobiCoords_jacobiToCart (R ζ η : ℝ) : jacobiCoords (jacobiToCart R ζ η) = (R, ζ, η) := by
  ext <;> simp only [jacobiCoords, jacobiToCart] <;> field_simp [sqrt6_ne, sqrt2_ne] <;>
    ring_nf <;> simp only [sqrt6_sq, sqrt2_sq] <;> ring

/-- Right inverse of `jacobiToCart`: recovering `q` from `jacobiCoords q`. -/
theorem jacobiToCart_jacobiCoords (q : Fin 3 → ℝ) :
    jacobiToCart (jacobiCoords q).1 (jacobiCoords q).2.1 (jacobiCoords q).2.2 = q := by
  ext i; fin_cases i <;> simp [jacobiToCart, jacobiCoords] <;>
    field_simp [sqrt6_ne, sqrt2_ne] <;> ring_nf <;> simp only [sqrt6_sq, sqrt2_sq] <;> ring

/-- Forward round-trip identity for Jacobi and polar coordinates (`Calogero.tex:513–518`). -/
theorem jacobiCoords_polarToJacobi (R r φ : ℝ) :
    jacobiCoords (polarToJacobi R r φ) = (R, r * Real.cos φ, r * Real.sin φ) :=
  jacobiCoords_jacobiToCart R (r * Real.cos φ) (r * Real.sin φ)

/-- Recovery of Cartesian coordinates `q` from polar Jacobi coordinates `(R, r, φ)`. -/
theorem polarToJacobi_eq_iff (q : Fin 3 → ℝ) (R r φ : ℝ) :
    polarToJacobi R r φ = q ↔ jacobiCoords q = (R, r * Real.cos φ, r * Real.sin φ) :=
  ⟨fun h ↦ h ▸ jacobiCoords_polarToJacobi R r φ,
    fun h ↦ by rw [← jacobiToCart_jacobiCoords q, h]; rfl⟩

private lemma sin3_real (φ : ℝ) : Real.sin (3 * φ) = 3 * Real.sin φ - 4 * Real.sin φ ^ 3 := by
  rw [show 3 * φ = 2 * φ + φ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination 4 * Real.sin φ * Real.cos_sq_add_sin_sq φ
private lemma cos3_real (φ : ℝ) : Real.cos (3 * φ) = 4 * Real.cos φ ^ 3 - 3 * Real.cos φ := by
  rw [show 3 * φ = 2 * φ + φ by ring, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination -2 * Real.cos φ * Real.cos_sq_add_sin_sq φ
private lemma sin3_factor (φ : ℝ) : Real.sin (3 * φ) = Real.sin φ *
    (Real.sqrt 3 * Real.cos φ - Real.sin φ) * (Real.sqrt 3 * Real.cos φ + Real.sin φ) := by
  rw [sin3_real]; linear_combination -3 * Real.sin φ * Real.cos_sq_add_sin_sq φ -
    Real.sin φ * Real.cos φ ^ 2 * sqrt3_sq
private lemma polarToJacobi_subs (R r φ : ℝ) :
    (polarToJacobi R r φ 0 - polarToJacobi R r φ 1 = Real.sqrt 2 * r * Real.sin φ) ∧
    (polarToJacobi R r φ 1 - polarToJacobi R r φ 2 =
      r / Real.sqrt 2 * (Real.sqrt 3 * Real.cos φ - Real.sin φ)) ∧
    (polarToJacobi R r φ 0 - polarToJacobi R r φ 2 =
      r / Real.sqrt 2 * (Real.sqrt 3 * Real.cos φ + Real.sin φ)) := by
  simp only [polarToJacobi_zero, polarToJacobi_one, polarToJacobi_two, sqrt6_eq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [sqrt2_ne, sqrt3_ne] <;> ring_nf <;>
    simp only [sqrt2_sq, sqrt3_sq] <;> ring
private lemma sin3_factors_ne {φ : ℝ} (hsin : Real.sin (3 * φ) ≠ 0) : Real.sin φ ≠ 0 ∧
    Real.sqrt 3 * Real.cos φ - Real.sin φ ≠ 0 ∧ Real.sqrt 3 * Real.cos φ + Real.sin φ ≠ 0 := by
  have h := sin3_factor φ; exact ⟨fun e ↦ hsin (by rw [h, e, zero_mul, zero_mul]),
    fun e ↦ hsin (by rw [h, e, mul_zero, zero_mul]), fun e ↦ hsin (by rw [h, e, mul_zero])⟩

/-- Coordinate differences in polar Jacobi coordinates are pairwise nonzero when `r ≠ 0` and
`sin (3 * φ) ≠ 0`. -/
theorem polarToJacobi_pairwise_ne (R : ℝ) {r φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0) :
    let q := polarToJacobi R r φ; q 0 ≠ q 1 ∧ q 1 ≠ q 2 ∧ q 0 ≠ q 2 := by
  obtain ⟨hs0, hm0, hp0⟩ := sin3_factors_ne hsin; obtain ⟨d01, d12, d02⟩ := polarToJacobi_subs R r φ
  exact ⟨sub_ne_zero.mp (by rw [d01]; exact mul_ne_zero (mul_ne_zero sqrt2_ne hr) hs0),
    sub_ne_zero.mp (by rw [d12]; exact mul_ne_zero (div_ne_zero hr sqrt2_ne) hm0),
    sub_ne_zero.mp (by rw [d02]; exact mul_ne_zero (div_ne_zero hr sqrt2_ne) hp0)⟩

/-- Inverse-square Calogero potential identity in polar coordinates (`Calogero.tex:518, 522`):
`1/(q₀ - q₁)² + 1/(q₁ - q₂)² + 1/(q₀ - q₂)² = 9 / (2 r² sin²(3φ))`. -/
theorem calogeroPotential_polarToJacobi (R : ℝ) {r φ : ℝ} (hr : r ≠ 0)
    (hsin : Real.sin (3 * φ) ≠ 0) : let q := polarToJacobi R r φ
    1 / (q 0 - q 1) ^ 2 + 1 / (q 1 - q 2) ^ 2 + 1 / (q 0 - q 2) ^ 2 =
      9 / (2 * r ^ 2 * Real.sin (3 * φ) ^ 2) := by
  obtain ⟨hs0, hm0, hp0⟩ := sin3_factors_ne hsin; obtain ⟨d01, d12, d02⟩ := polarToJacobi_subs R r φ
  have h2_4 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * sqrt2_sq
  dsimp only; rw [d01, d12, d02, sin3_factor φ]; field_simp [hr, hs0, hm0, hp0, sqrt2_ne]
  ring_nf; rw [sqrt3_pow4, h2_4, sqrt2_sq, sqrt3_sq]
  linear_combination 18 * (Real.cos φ ^ 2 + Real.sin φ ^ 2 + 1) * Real.cos_sq_add_sin_sq φ

/-! ### Polar and Cartesian Quantum Charges $Q_2$ and $Q_3$ -/

/-- Partial derivative with respect to the radial polar coordinate `r`. -/
noncomputable def polarDr (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ := deriv (fun t ↦ ψ t φ) r
/-- Partial derivative with respect to the angular polar coordinate `φ`. -/
noncomputable def polarDphi (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ := deriv (fun θ ↦ ψ r θ) φ
theorem polarDr_def (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : polarDr ψ r φ = deriv (fun t ↦ ψ t φ) r := by rfl
theorem polarDphi_def (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    polarDphi ψ r φ = deriv (fun θ ↦ ψ r θ) φ := by rfl

/-- Polar representation of the quantum $A_2$-Calogero Hamiltonian $Q_2$ (`Calogero.tex:522`). -/
noncomputable def quantumQ2Polar (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (-polarDr (polarDr ψ) r φ - (1 / (r : ℂ)) * polarDr ψ r φ -
    (1 / (r : ℂ) ^ 2) * polarDphi (polarDphi ψ) r φ +
    ((9 * g / (r ^ 2 * Real.sin (3 * φ) ^ 2) : ℝ) : ℂ) * ψ r φ)
theorem quantumQ2Polar_def (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : quantumQ2Polar g ψ r φ =
    (1 / 2 : ℂ) * (-polarDr (polarDr ψ) r φ - (1 / (r : ℂ)) * polarDr ψ r φ -
      (1 / (r : ℂ) ^ 2) * polarDphi (polarDphi ψ) r φ +
      ((9 * g / (r ^ 2 * Real.sin (3 * φ) ^ 2) : ℝ) : ℂ) * ψ r φ) := by rfl

private noncomputable def q3PolarForm (k d : ℂ) (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  let S : ℂ := (Real.sin (3 * φ) : ℂ); let C : ℂ := (Real.cos (3 * φ) : ℂ)
  (Complex.I * S / (d * (r : ℂ) ^ 3)) * ((k * (g : ℂ) / S ^ 2 + 16) * polarDphi ψ r φ -
    2 * polarDphi (polarDphi (polarDphi ψ)) r φ - 12 * (C / S) * polarDphi (polarDphi ψ) r φ +
    (r : ℂ) * (6 * (r : ℂ) * polarDr (polarDr (polarDphi ψ)) r φ - 18 * polarDr (polarDphi ψ) r φ -
      3 * (C / S) * (k * (g : ℂ) / S ^ 2 + 2) * polarDr ψ r φ +
      6 * (C / S) * polarDr (polarDphi (polarDphi ψ)) r φ - 2 * (r : ℂ) * (C / S) *
        ((r : ℂ) * polarDr (polarDr (polarDr ψ)) r φ - 3 * polarDr (polarDr ψ) r φ)))

/-- Exact polar quantization of $Q_3$ (`a2Q3` with $p_j = -i \partial_{q_j}$), carrying the
repaired prefactor $i\sin(3\phi)/(6\sqrt{6} r^3)$ and coupling $18 g \csc^2(3\phi)$. -/
noncomputable def quantumQ3Polar (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  q3PolarForm 18 (6 * (Real.sqrt 6 : ℂ)) g ψ r φ
theorem quantumQ3Polar_def (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : quantumQ3Polar g ψ r φ =
    let S : ℂ := (Real.sin (3 * φ) : ℂ); let C : ℂ := (Real.cos (3 * φ) : ℂ)
    (Complex.I * S / (6 * (Real.sqrt 6 : ℂ) * (r : ℂ) ^ 3)) *
      ((18 * (g : ℂ) / S ^ 2 + 16) * polarDphi ψ r φ -
        2 * polarDphi (polarDphi (polarDphi ψ)) r φ - 12 * (C / S) * polarDphi (polarDphi ψ) r φ +
        (r : ℂ) * (6 * (r : ℂ) * polarDr (polarDr (polarDphi ψ)) r φ -
          18 * polarDr (polarDphi ψ) r φ - 3 * (C / S) * (18 * (g : ℂ) / S ^ 2 + 2) *
          polarDr ψ r φ + 6 * (C / S) * polarDr (polarDphi (polarDphi ψ)) r φ -
          2 * (r : ℂ) * (C / S) * ((r : ℂ) * polarDr (polarDr (polarDr ψ)) r φ -
            3 * polarDr (polarDr ψ) r φ))) := by rfl

/-- Literal printed polar expression for $Q_3$ from `Calogero.tex:523–529` (errata reference). -/
noncomputable def quantumQ3PolarPaper (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  q3PolarForm 9 (3 * (Real.sqrt 3 : ℂ)) g ψ r φ
theorem quantumQ3PolarPaper_def (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : quantumQ3PolarPaper g ψ r φ =
    let S : ℂ := (Real.sin (3 * φ) : ℂ); let C : ℂ := (Real.cos (3 * φ) : ℂ)
    (Complex.I * S / (3 * (Real.sqrt 3 : ℂ) * (r : ℂ) ^ 3)) *
      ((9 * (g : ℂ) / S ^ 2 + 16) * polarDphi ψ r φ -
        2 * polarDphi (polarDphi (polarDphi ψ)) r φ - 12 * (C / S) * polarDphi (polarDphi ψ) r φ +
        (r : ℂ) * (6 * (r : ℂ) * polarDr (polarDr (polarDphi ψ)) r φ -
          18 * polarDr (polarDphi ψ) r φ - 3 * (C / S) * (9 * (g : ℂ) / S ^ 2 + 2) *
          polarDr ψ r φ + 6 * (C / S) * polarDr (polarDphi (polarDphi ψ)) r φ -
          2 * (r : ℂ) * (C / S) * ((r : ℂ) * polarDr (polarDr (polarDr ψ)) r φ -
            3 * polarDr (polarDr ψ) r φ))) := by rfl

/-- Cartesian partial derivative $\partial_{q_i} u(q)$ for `i : Fin 3`. -/
noncomputable def cartDeriv (i : Fin 3) (u : (Fin 3 → ℝ) → ℂ) (q : Fin 3 → ℝ) : ℂ :=
  fderiv ℝ u q (Pi.single i 1)
theorem cartDeriv_def (i : Fin 3) (u : (Fin 3 → ℝ) → ℂ) (q : Fin 3 → ℝ) :
    cartDeriv i u q = fderiv ℝ u q (Pi.single i 1) := by rfl

/-- Cartesian quantization of $Q_2$ (`a2Q2` with $p_j = -i \partial_{q_j}$). -/
noncomputable def quantumQ2Cart (g : ℝ) (u : (Fin 3 → ℝ) → ℂ) (q : Fin 3 → ℝ) : ℂ :=
  (1 / 2 : ℂ) * (- ∑ i : Fin 3, cartDeriv i (cartDeriv i u) q) +
    ((g * (1 / (q 0 - q 1) ^ 2 + 1 / (q 1 - q 2) ^ 2 + 1 / (q 0 - q 2) ^ 2) : ℝ) : ℂ) * u q
theorem quantumQ2Cart_def (g : ℝ) (u : (Fin 3 → ℝ) → ℂ) (q : Fin 3 → ℝ) : quantumQ2Cart g u q =
    (1 / 2 : ℂ) * (- ∑ i : Fin 3, cartDeriv i (cartDeriv i u) q) + ((g * (1 / (q 0 - q 1) ^ 2 +
      1 / (q 1 - q 2) ^ 2 + 1 / (q 0 - q 2) ^ 2) : ℝ) : ℂ) * u q := by rfl

/-- Cartesian quantization of $Q_3$ (`a2Q3` with $p_j = -i \partial_{q_j}$). -/
noncomputable def quantumQ3Cart (g : ℝ) (u : (Fin 3 → ℝ) → ℂ) (q : Fin 3 → ℝ) : ℂ :=
  (Complex.I / 3) * (∑ i : Fin 3, cartDeriv i (cartDeriv i (cartDeriv i u)) q) -
    Complex.I * (g : ℂ) *
      ((cartDeriv 0 (fun x ↦ ((1 / (x 0 - x 1) ^ 2 : ℝ) : ℂ) * u x) q +
          cartDeriv 1 (fun x ↦ ((1 / (x 0 - x 1) ^ 2 : ℝ) : ℂ) * u x) q) +
        (cartDeriv 1 (fun x ↦ ((1 / (x 1 - x 2) ^ 2 : ℝ) : ℂ) * u x) q +
          cartDeriv 2 (fun x ↦ ((1 / (x 1 - x 2) ^ 2 : ℝ) : ℂ) * u x) q) +
        (cartDeriv 0 (fun x ↦ ((1 / (x 0 - x 2) ^ 2 : ℝ) : ℂ) * u x) q +
          cartDeriv 2 (fun x ↦ ((1 / (x 0 - x 2) ^ 2 : ℝ) : ℂ) * u x) q))
theorem quantumQ3Cart_def (g : ℝ) (u : (Fin 3 → ℝ) → ℂ) (q : Fin 3 → ℝ) : quantumQ3Cart g u q =
    (Complex.I / 3) * (∑ i : Fin 3, cartDeriv i (cartDeriv i (cartDeriv i u)) q) -
      Complex.I * (g : ℂ) * ((cartDeriv 0 (fun x ↦ ((1 / (x 0 - x 1) ^ 2 : ℝ) : ℂ) * u x) q +
          cartDeriv 1 (fun x ↦ ((1 / (x 0 - x 1) ^ 2 : ℝ) : ℂ) * u x) q) +
        (cartDeriv 1 (fun x ↦ ((1 / (x 1 - x 2) ^ 2 : ℝ) : ℂ) * u x) q +
          cartDeriv 2 (fun x ↦ ((1 / (x 1 - x 2) ^ 2 : ℝ) : ℂ) * u x) q) +
        (cartDeriv 0 (fun x ↦ ((1 / (x 0 - x 2) ^ 2 : ℝ) : ℂ) * u x) q +
          cartDeriv 2 (fun x ↦ ((1 / (x 0 - x 2) ^ 2 : ℝ) : ℂ) * u x) q)) := by rfl

private lemma cdDiff {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ n (Function.uncurry f) U) {p : ℝ × ℝ} (hp : p ∈ U)
    (hn : n ≠ 0 := by simp) : DifferentiableAt ℝ (Function.uncurry f) p :=
  (hf.differentiableOn hn _ hp).differentiableAt (hU.mem_nhds hp)
private lemma polarDr_eq_fderiv {f : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (r, φ)) :
    polarDr f r φ = fderiv ℝ (Function.uncurry f) (r, φ) (1, 0) := by
  rw [polarDr_def]
  exact (hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r φ))).deriv
private lemma polarDphi_eq_fderiv {f : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (r, φ)) :
    polarDphi f r φ = fderiv ℝ (Function.uncurry f) (r, φ) (0, 1) := by
  rw [polarDphi_def]
  exact (hf.hasFDerivAt.comp_hasDerivAt φ ((hasDerivAt_const φ r).prodMk (hasDerivAt_id φ))).deriv
private lemma hasDerivAt_polarR {f : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (r, φ)) :
    HasDerivAt (fun t ↦ f t φ) (polarDr f r φ) r := by
  rw [polarDr_eq_fderiv hf]
  exact hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r φ))
private lemma hasDerivAt_polarPhi {f : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (r, φ)) :
    HasDerivAt (fun θ ↦ f r θ) (polarDphi f r φ) φ := by
  rw [polarDphi_eq_fderiv hf]
  exact hf.hasFDerivAt.comp_hasDerivAt φ ((hasDerivAt_const φ r).prodMk (hasDerivAt_id φ))
private lemma contDiffOn_polarDr {m : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) U) :
    ContDiffOn ℝ m (Function.uncurry (polarDr f)) U :=
  ((hf.fderiv_of_isOpen hU (by norm_cast)).clm_apply contDiffOn_const).congr fun _ hp ↦
    polarDr_eq_fderiv (cdDiff hU hf hp)
private lemma contDiffOn_polarDphi {m : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) U) :
    ContDiffOn ℝ m (Function.uncurry (polarDphi f)) U :=
  ((hf.fderiv_of_isOpen hU (by norm_cast)).clm_apply contDiffOn_const).congr fun _ hp ↦
    polarDphi_eq_fderiv (cdDiff hU hf hp)
private lemma polarDr_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₁ f₂ : ℝ → ℝ → ℂ}
    (heq : ∀ t θ, (t, θ) ∈ U → f₁ t θ = f₂ t θ) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarDr f₁ r φ = polarDr f₂ r φ := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
  ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp) fun _ ht ↦ heq _ _ ht)
private lemma polarDphi_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₁ f₂ : ℝ → ℝ → ℂ}
    (heq : ∀ t θ, (t, θ) ∈ U → f₁ t θ = f₂ t θ) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarDphi f₁ r φ = polarDphi f₂ r φ := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
  ((hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp) fun _ hθ ↦ heq _ _ hθ)
private lemma polarDr_polarDphi_comm {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarDr (polarDphi f) r φ = polarDphi (polarDr f) r φ := by
  have hF' := ((hf.fderiv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero _
    hp).differentiableAt (hU.mem_nhds hp)
  have hd1 := ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (r, φ)
    hF'.hasFDerivAt).comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r φ))
  have hd2 := ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (r, φ)
    hF'.hasFDerivAt).comp_hasDerivAt φ ((hasDerivAt_const φ r).prodMk (hasDerivAt_id φ))
  have hdr : (fun t ↦ polarDphi f t φ) =ᶠ[nhds r]
      fun t ↦ fderiv ℝ (Function.uncurry f) (t, φ) (0, 1) := Filter.eventually_of_mem
    ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp)
    fun _ ht ↦ polarDphi_eq_fderiv (cdDiff hU hf ht (by norm_num))
  have hdp : (fun θ ↦ polarDr f r θ) =ᶠ[nhds φ]
      fun θ ↦ fderiv ℝ (Function.uncurry f) (r, θ) (1, 0) := Filter.eventually_of_mem
    ((hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp)
    fun _ hθ ↦ polarDr_eq_fderiv (cdDiff hU hf hθ (by norm_num))
  rw [polarDr_def, hdr.deriv_eq, polarDphi_def, hdp.deriv_eq]
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using hd1.deriv.trans
    ((((hf.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)).trans
      hd2.deriv.symm)
private lemma polarDphi_polarDr_polarDr {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarDphi (polarDr (polarDr f)) r φ = polarDr (polarDr (polarDphi f)) r φ :=
  (polarDr_polarDphi_comm hU (contDiffOn_polarDr (m := 2) hU hf) hp).symm.trans (polarDr_eqOn hU
    (fun _ _ hq ↦ (polarDr_polarDphi_comm hU (hf.of_le (by norm_num)) hq).symm) hp)
private lemma polarDphi_polarDr_polarDphi {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarDphi (polarDr (polarDphi f)) r φ = polarDr (polarDphi (polarDphi f)) r φ :=
  (polarDr_polarDphi_comm hU (contDiffOn_polarDphi (m := 2) hU hf) hp).symm
private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t : ℂ)) (f' : ℂ) x := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf
private lemma hasDerivAt_cdiv1_mul (c : ℂ) {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (hr : r ≠ 0)
    (hf : HasDerivAt f f' r) : HasDerivAt (fun t : ℝ ↦ (c / (t : ℂ)) * f t)
      (-(c / (r : ℂ) ^ 2) * f r + (c / (r : ℂ)) * f') r := by
  have hrc := Complex.ofReal_ne_zero.mpr hr
  refine (((hasDerivAt_const r c).fun_div (hasDerivAt_ofReal_comp (hasDerivAt_id' r))
    hrc).fun_mul hf).congr_deriv ?_; push_cast; field_simp [hrc]; ring
private lemma hasDerivAt_cdiv2_mul (c : ℂ) {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (hr : r ≠ 0)
    (hf : HasDerivAt f f' r) : HasDerivAt (fun t : ℝ ↦ (c / (t : ℂ) ^ 2) * f t)
      (-(2 * c / (r : ℂ) ^ 3) * f r + (c / (r : ℂ) ^ 2) * f') r := by
  have hrc := Complex.ofReal_ne_zero.mpr hr
  refine (((hasDerivAt_const r c).fun_div ((hasDerivAt_ofReal_comp (hasDerivAt_id' r)).fun_pow 2)
    (pow_ne_zero 2 hrc)).fun_mul hf).congr_deriv ?_; norm_num; field_simp [hrc]
private lemma exists_open_contDiffOn (m : ℕ) {f : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0) (hf : ContDiffAt ℝ m (Function.uncurry f) (r, φ)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (r, φ) ∈ U ∧ (∀ p ∈ U, p.1 ≠ 0) ∧
      (∀ p ∈ U, Real.sin (3 * p.2) ≠ 0) ∧ ContDiffOn ℝ m (Function.uncurry f) U := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨s, hs, hso, hrs⟩ := mem_nhds_iff.mp hu
  exact ⟨s ∩ _, hso.inter ((isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage
    (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))), ⟨hrs, hr, hsin⟩,
    fun _ h ↦ h.2.1, fun _ h ↦ h.2.2, hfu.mono (Set.inter_subset_left.trans hs)⟩

private noncomputable def rotOp (a b : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  ((a * Real.cos φ + b * Real.sin φ : ℝ) : ℂ) * polarDr ψ r φ +
    (((-a * Real.sin φ + b * Real.cos φ : ℝ) : ℂ) / (r : ℂ)) * polarDphi ψ r φ
private lemma rotOp_eq_lin (a b : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    rotOp a b ψ r φ = (a : ℂ) * rotOp 1 0 ψ r φ + (b : ℂ) * rotOp 0 1 ψ r φ := by
  simp only [rotOp]; push_cast; ring
private lemma rotOp_congr_on (a b : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₁ f₂ : ℝ → ℝ → ℂ}
    (heq : ∀ t θ, (t, θ) ∈ U → f₁ t θ = f₂ t θ) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    rotOp a b f₁ r φ = rotOp a b f₂ r φ := by
  dsimp only [rotOp]; rw [polarDr_eqOn hU heq hp, polarDphi_eqOn hU heq hp]
private lemma contDiffOn_rotOp {m : ℕ} (a b : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUr : ∀ p ∈ U, p.1 ≠ 0) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) U) :
    ContDiffOn ℝ m (Function.uncurry (rotOp a b f)) U := by
  have hc := (Real.contDiff_cos.comp contDiff_snd).contDiffOn (s := U) (n := m)
  have hs := (Real.contDiff_sin.comp contDiff_snd).contDiffOn (s := U) (n := m)
  simpa only [Function.uncurry_def, Function.comp_def, Complex.ofRealCLM_apply, Pi.div_apply,
    Complex.ofReal_div, rotOp] using
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (((contDiffOn_const (c := a)).mul hc).add
      ((contDiffOn_const (c := b)).mul hs))).mul (contDiffOn_polarDr hU hf)).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn ((((contDiffOn_const (c := -a)).mul hs).add
      ((contDiffOn_const (c := b)).mul hc)).div contDiffOn_fst hUr)).mul
      (contDiffOn_polarDphi hU hf))
private lemma rotOp_lin (a b : ℝ) (c₁ c₂ : ℂ) {f₁ f₂ : ℝ → ℝ → ℂ} {r φ : ℝ}
    (h1 : DifferentiableAt ℝ (Function.uncurry f₁) (r, φ))
    (h2 : DifferentiableAt ℝ (Function.uncurry f₂) (r, φ)) : rotOp a b
    (fun t θ ↦ c₁ * f₁ t θ + c₂ * f₂ t θ) r φ = c₁ * rotOp a b f₁ r φ + c₂ * rotOp a b f₂ r φ := by
  simp only [rotOp, polarDr, polarDphi, (((hasDerivAt_polarR h1).const_mul c₁).fun_add
    ((hasDerivAt_polarR h2).const_mul c₂)).deriv, (((hasDerivAt_polarPhi h1).const_mul c₁).fun_add
    ((hasDerivAt_polarPhi h2).const_mul c₂)).deriv]; ring
private lemma rotOp_add (a b : ℝ) {f g : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (r, φ))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (r, φ)) :
    rotOp a b (fun t θ ↦ f t θ + g t θ) r φ = rotOp a b f r φ + rotOp a b g r φ := by
  simpa using rotOp_lin a b 1 1 hf hg
private lemma rotOp_const_mul (a b : ℝ) (c : ℂ) {f : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (r, φ)) :
    rotOp a b (fun t θ ↦ c * f t θ) r φ = c * rotOp a b f r φ := by
  simpa using rotOp_lin a b c 0 hf hf
private lemma rotOp_mul (a b : ℝ) {f g : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (r, φ))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (r, φ)) : rotOp a b (fun t θ ↦ f t θ * g t θ)
      r φ = rotOp a b f r φ * g r φ + f r φ * rotOp a b g r φ := by
  simp only [rotOp, polarDr, polarDphi,
    ((hasDerivAt_polarR hf).fun_mul (hasDerivAt_polarR hg)).deriv,
    ((hasDerivAt_polarPhi hf).fun_mul (hasDerivAt_polarPhi hg)).deriv]; ring
private lemma polarDr_rotOp (a b : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    let A : ℂ := ((a * Real.cos φ + b * Real.sin φ : ℝ) : ℂ)
    let B : ℂ := ((-a * Real.sin φ + b * Real.cos φ : ℝ) : ℂ)
    polarDr (rotOp a b f) r φ = A * polarDr (polarDr f) r φ -
      (B / (r : ℂ) ^ 2) * polarDphi f r φ + (B / (r : ℂ)) * polarDr (polarDphi f) r φ := by
  have hd : HasDerivAt (fun t ↦ rotOp a b f t φ) _ r :=
    ((hasDerivAt_polarR (cdDiff hU (contDiffOn_polarDr (m := 1) hU hf) hp)).const_mul _).fun_add
      (hasDerivAt_cdiv1_mul ((-a * Real.sin φ + b * Real.cos φ : ℝ) : ℂ) (hUr _ hp)
        (hasDerivAt_polarR (cdDiff hU (contDiffOn_polarDphi (m := 1) hU hf) hp)))
  rw [polarDr_def, hd.deriv]; ring
private lemma polarDphi_rotOp (a b : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    let A : ℂ := ((a * Real.cos φ + b * Real.sin φ : ℝ) : ℂ)
    let B : ℂ := ((-a * Real.sin φ + b * Real.cos φ : ℝ) : ℂ)
    polarDphi (rotOp a b f) r φ = B * polarDr f r φ + A * polarDphi (polarDr f) r φ -
      (A / (r : ℂ)) * polarDphi f r φ + (B / (r : ℂ)) * polarDphi (polarDphi f) r φ := by
  have dDr := hasDerivAt_polarPhi (cdDiff hU (contDiffOn_polarDr (m := 1) hU hf) hp)
  have dDp := hasDerivAt_polarPhi (cdDiff hU (contDiffOn_polarDphi (m := 1) hU hf) hp)
  have hd : HasDerivAt (fun θ ↦ rotOp a b f r θ) _ φ :=
    ((hasDerivAt_ofReal_comp (((Real.hasDerivAt_cos φ).const_mul a).add
      ((Real.hasDerivAt_sin φ).const_mul b))).fun_mul dDr).fun_add
    (((hasDerivAt_ofReal_comp (((Real.hasDerivAt_sin φ).const_mul (-a)).add
      ((Real.hasDerivAt_cos φ).const_mul b))).div_const (r : ℂ)).fun_mul dDp)
  rw [polarDphi_def, hd.deriv]; dsimp only [Pi.add_apply]; push_cast; ring
private lemma rotOp10_01_comm {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    rotOp 1 0 (rotOp 0 1 f) r φ = rotOp 0 1 (rotOp 1 0 f) r φ := by
  simp only [rotOp, polarDr_rotOp _ _ hU hUr hf hp, polarDphi_rotOp _ _ hU hf hp]
  rw [polarDr_polarDphi_comm hU hf hp]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (hUr _ hp)]; ring
private lemma rotOp_sq_expand (a₁ b₁ a₂ b₂ : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUr : ∀ p ∈ U, p.1 ≠ 0) {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) U)
    {r φ : ℝ} (hp : (r, φ) ∈ U) :
    rotOp a₁ b₁ (rotOp a₂ b₂ f) r φ = ((a₁ * a₂ : ℝ) : ℂ) * rotOp 1 0 (rotOp 1 0 f) r φ +
      ((a₁ * b₂ + b₁ * a₂ : ℝ) : ℂ) * rotOp 1 0 (rotOp 0 1 f) r φ +
      ((b₁ * b₂ : ℝ) : ℂ) * rotOp 0 1 (rotOp 0 1 f) r φ := by
  have hd1 := cdDiff hU (contDiffOn_rotOp (m := 1) 1 0 hU hUr (hf.of_le (by norm_num))) hp
  have hd2 := cdDiff hU (contDiffOn_rotOp (m := 1) 0 1 hU hUr (hf.of_le (by norm_num))) hp
  rw [rotOp_eq_lin a₁ b₁, rotOp_congr_on 1 0 hU (fun _ _ _ ↦ rotOp_eq_lin _ _ _ _ _) hp,
    rotOp_congr_on 0 1 hU (fun _ _ _ ↦ rotOp_eq_lin _ _ _ _ _) hp,
    rotOp_lin 1 0 _ _ hd1 hd2, rotOp_lin 0 1 _ _ hd1 hd2, ← rotOp10_01_comm hU hUr hf hp]
  push_cast; ring
private lemma rotOp_comm (a₁ b₁ a₂ b₂ : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUr : ∀ p ∈ U, p.1 ≠ 0) {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) U)
    {r φ : ℝ} (hp : (r, φ) ∈ U) :
    rotOp a₁ b₁ (rotOp a₂ b₂ f) r φ = rotOp a₂ b₂ (rotOp a₁ b₁ f) r φ := by
  rw [rotOp_sq_expand a₁ b₁ a₂ b₂ hU hUr hf hp, rotOp_sq_expand a₂ b₂ a₁ b₁ hU hUr hf hp]; ring_nf
private lemma diffMul {f g : ℝ → ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) p)
    (hg : DifferentiableAt ℝ (Function.uncurry g) p) :
    DifferentiableAt ℝ (Function.uncurry (fun t θ ↦ f t θ * g t θ)) p := hf.mul hg
private lemma diffAdd {f g : ℝ → ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) p)
    (hg : DifferentiableAt ℝ (Function.uncurry g) p) :
    DifferentiableAt ℝ (Function.uncurry (fun t θ ↦ f t θ + g t θ)) p := hf.add hg
private lemma cdMul {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ n (Function.uncurry f) U) (hg : ContDiffOn ℝ n (Function.uncurry g) U) :
    ContDiffOn ℝ n (Function.uncurry (fun t θ ↦ f t θ * g t θ)) U := hf.mul hg
private lemma cdAdd {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ n (Function.uncurry f) U) (hg : ContDiffOn ℝ n (Function.uncurry g) U) :
    ContDiffOn ℝ n (Function.uncurry (fun t θ ↦ f t θ + g t θ)) U := hf.add hg
private lemma rotOp_cubic_expand (a₁ b₁ a₂ b₂ : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUr : ∀ p ∈ U, p.1 ≠ 0) {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 3 (Function.uncurry f) U)
    {r φ : ℝ} (hp : (r, φ) ∈ U) : rotOp a₁ b₁ (rotOp a₂ b₂ (rotOp a₂ b₂ f)) r φ =
      ((a₁ * a₂ ^ 2 : ℝ) : ℂ) * rotOp 1 0 (rotOp 1 0 (rotOp 1 0 f)) r φ +
      ((2 * a₁ * a₂ * b₂ + b₁ * a₂ ^ 2 : ℝ) : ℂ) * rotOp 1 0 (rotOp 1 0 (rotOp 0 1 f)) r φ +
      ((a₁ * b₂ ^ 2 + 2 * b₁ * a₂ * b₂ : ℝ) : ℂ) * rotOp 1 0 (rotOp 0 1 (rotOp 0 1 f)) r φ +
      ((b₁ * b₂ ^ 2 : ℝ) : ℂ) * rotOp 0 1 (rotOp 0 1 (rotOp 0 1 f)) r φ := by
  have hZ := contDiffOn_rotOp (m := 2) 1 0 hU hUr hf
  have hE := contDiffOn_rotOp (m := 2) 0 1 hU hUr hf
  have hZZ := cdDiff hU (contDiffOn_rotOp (m := 1) 1 0 hU hUr hZ) hp
  have hZE := cdDiff hU (contDiffOn_rotOp (m := 1) 1 0 hU hUr hE) hp
  have hEE := cdDiff hU (contDiffOn_rotOp (m := 1) 0 1 hU hUr hE) hp
  have hev : ∀ t θ, (t, θ) ∈ U → rotOp a₂ b₂ (rotOp a₂ b₂ f) t θ = ((a₂ ^ 2 : ℝ) : ℂ) *
      rotOp 1 0 (rotOp 1 0 f) t θ + (((2 * a₂ * b₂ : ℝ) : ℂ) * rotOp 1 0 (rotOp 0 1 f) t θ +
      ((b₂ ^ 2 : ℝ) : ℂ) * rotOp 0 1 (rotOp 0 1 f) t θ) := fun _ _ hpu ↦ by
    rw [rotOp_sq_expand a₂ b₂ a₂ b₂ hU hUr (hf.of_le (by norm_num)) hpu]; push_cast; ring
  have hEZZ : rotOp 0 1 (rotOp 1 0 (rotOp 1 0 f)) r φ =
      rotOp 1 0 (rotOp 1 0 (rotOp 0 1 f)) r φ := by
    rw [rotOp_comm 0 1 1 0 hU hUr hZ hp, rotOp_congr_on 1 0 hU (fun _ _ hq ↦
      rotOp_comm 0 1 1 0 hU hUr (hf.of_le (by norm_num)) hq) hp]
  rw [rotOp_congr_on a₁ b₁ hU hev hp, rotOp_add a₁ b₁ (hZZ.const_mul _)
      (diffAdd (hZE.const_mul _) (hEE.const_mul _)), rotOp_add a₁ b₁ (hZE.const_mul _)
      (hEE.const_mul _), rotOp_const_mul a₁ b₁ _ hZZ, rotOp_const_mul a₁ b₁ _ hZE,
    rotOp_const_mul a₁ b₁ _ hEE, rotOp_eq_lin a₁ b₁ (rotOp 1 0 (rotOp 1 0 f)),
    rotOp_eq_lin a₁ b₁ (rotOp 1 0 (rotOp 0 1 f)), rotOp_eq_lin a₁ b₁ (rotOp 0 1 (rotOp 0 1 f)),
    hEZZ, rotOp_comm 0 1 1 0 hU hUr hE hp]; push_cast; ring

private noncomputable def wallC : Fin 3 → ℝ | 0 => 1 / 2 | _ => 2
private noncomputable def wallAlpha : Fin 3 → ℝ | 0 => 0 | _ => Real.sqrt 3
private noncomputable def wallBeta : Fin 3 → ℝ | 0 => 1 | 1 => -1 | 2 => 1
private noncomputable def wallV (k : Fin 3) (r φ : ℝ) : ℂ :=
  ((wallC k / (r * (wallAlpha k * Real.cos φ + wallBeta k * Real.sin φ)) ^ 2 : ℝ) : ℂ)
private noncomputable def wallAB (k : Fin 3) : ℝ × ℝ :=
  match k with | 0 => (1, 0) | 1 => (-1 / 2, -Real.sqrt 3 / 2) | 2 => (-1 / 2, Real.sqrt 3 / 2)
private lemma wallLin_ne (k : Fin 3) {φ : ℝ} (hsin : Real.sin (3 * φ) ≠ 0) :
    wallAlpha k * Real.cos φ + wallBeta k * Real.sin φ ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := sin3_factors_ne hsin
  fin_cases k <;> simp [wallAlpha, wallBeta, ← sub_eq_add_neg, h0, h1, h2]
private lemma hasDerivAt_cdiv_sq (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hx : f x ≠ 0)
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t ↦ ((c / f t ^ 2 : ℝ) : ℂ))
      (((-2 * c * f' / f x ^ 3 : ℝ) : ℂ)) x :=
  (hasDerivAt_ofReal_comp ((hasDerivAt_const x c).fun_div (hf.fun_pow 2)
    (pow_ne_zero 2 hx))).congr_deriv (by congr 1; norm_num; field_simp [hx])
private lemma contDiffOn_wallV (k : Fin 3) {U : Set (ℝ × ℝ)} (hUr : ∀ p ∈ U, p.1 ≠ 0)
    (hUS : ∀ p ∈ U, Real.sin (3 * p.2) ≠ 0) : ContDiffOn ℝ 5 (Function.uncurry (wallV k)) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_const (c := wallC k)).div
    ((contDiffOn_fst.mul (((contDiffOn_const (c := wallAlpha k)).mul (Real.contDiff_cos.comp
      contDiff_snd).contDiffOn).add ((contDiffOn_const (c := wallBeta k)).mul
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn))).pow 2)
    fun p hp ↦ pow_ne_zero 2 (mul_ne_zero (hUr p hp) (wallLin_ne k (hUS p hp))))
private lemma rotOp_wallV_zero (k : Fin 3) {r φ : ℝ} (hr : r ≠ 0)
    (hsin : Real.sin (3 * φ) ≠ 0) : rotOp (wallAB k).1 (wallAB k).2 (wallV k) r φ = 0 := by
  let L : ℝ → ℝ := fun θ ↦ wallAlpha k * Real.cos θ + wallBeta k * Real.sin θ
  let dL := -wallAlpha k * Real.sin φ + wallBeta k * Real.cos φ
  have hl : L φ ≠ 0 := wallLin_ne k hsin
  have hL : HasDerivAt L dL φ := (((Real.hasDerivAt_cos φ).const_mul _).add
    ((Real.hasDerivAt_sin φ).const_mul _)).congr_deriv (by ring)
  have hdr := hasDerivAt_cdiv_sq (wallC k) (f := fun t ↦ t * L φ) (mul_ne_zero hr hl)
    ((hasDerivAt_id' r).mul_const (L φ))
  have hdp := hasDerivAt_cdiv_sq (wallC k) (f := fun θ ↦ r * L θ) (mul_ne_zero hr hl)
    (hL.const_mul r)
  have hab : (wallAB k).1 * wallAlpha k + (wallAB k).2 * wallBeta k = 0 := by
    fin_cases k <;> simp [wallAB, wallAlpha, wallBeta] <;> ring
  have hL' : ((wallAB k).1 * Real.cos φ + (wallAB k).2 * Real.sin φ) * (1 * L φ) +
      (-(wallAB k).1 * Real.sin φ + (wallAB k).2 * Real.cos φ) * dL = 0 := by
    dsimp only [L, dL]; linear_combination (Real.cos φ ^ 2 + Real.sin φ ^ 2) * hab
  rw [rotOp, polarDr, polarDphi, show (fun t ↦ wallV k t φ) = fun t ↦
      ((wallC k / (t * L φ) ^ 2 : ℝ) : ℂ) from rfl, show (fun θ ↦ wallV k r θ) = fun θ ↦
      ((wallC k / (r * L θ) ^ 2 : ℝ) : ℂ) from rfl, hdr.deriv, hdp.deriv]
  exact_mod_cast (by field_simp [hr, hl]; linear_combination (-2 * wallC k) * hL' :
    ((wallAB k).1 * Real.cos φ + (wallAB k).2 * Real.sin φ) * (-2 * wallC k * (1 * L φ) /
      (r * L φ) ^ 3) + ((-(wallAB k).1 * Real.sin φ + (wallAB k).2 * Real.cos φ) / r) *
      (-2 * wallC k * (r * dL) / (r * L φ) ^ 3) = 0)
private lemma wallV_eq_cart (R r φ : ℝ) : let q := polarToJacobi R r φ
    ((1 / (q 0 - q 1) ^ 2 : ℝ) : ℂ) = wallV 0 r φ ∧
    ((1 / (q 1 - q 2) ^ 2 : ℝ) : ℂ) = wallV 1 r φ ∧
    ((1 / (q 0 - q 2) ^ 2 : ℝ) : ℂ) = wallV 2 r φ := by
  obtain ⟨d01, d12, d02⟩ := polarToJacobi_subs R r φ; dsimp only; rw [d01, d12, d02]
  simp only [wallV, wallC, wallAlpha, wallBeta]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> field_simp [sqrt2_ne] <;> rw [sqrt2_sq] <;> ring
private lemma wallV_sum {r φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0) :
    wallV 0 r φ + wallV 1 r φ + wallV 2 r φ =
      ((9 / (2 * r ^ 2 * Real.sin (3 * φ) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨h0, h1, h2⟩ := wallV_eq_cart 0 r φ
  rw [← h0, ← h1, ← h2, ← Complex.ofReal_add, ← Complex.ofReal_add,
    calogeroPotential_polarToJacobi 0 hr hsin]

/-! ### Quantum Commutativity $[Q_2, Q_3] = 0$ -/

private noncomputable def polarLap (f : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  rotOp 1 0 (rotOp 1 0 f) r φ + rotOp 0 1 (rotOp 0 1 f) r φ
private noncomputable def polarQ30 (f : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  rotOp 1 0 (rotOp 1 0 (rotOp 1 0 f)) r φ - 3 * rotOp 1 0 (rotOp 0 1 (rotOp 0 1 f)) r φ
private lemma rotOp_pure_sq (a b : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    let A : ℂ := ((a * Real.cos φ + b * Real.sin φ : ℝ) : ℂ)
    let B : ℂ := ((-a * Real.sin φ + b * Real.cos φ : ℝ) : ℂ)
    rotOp a b (rotOp a b f) r φ = A ^ 2 * polarDr (polarDr f) r φ +
      (2 * A * B / (r : ℂ)) * polarDr (polarDphi f) r φ + (B ^ 2 / (r : ℂ)) * polarDr f r φ -
      (2 * A * B / (r : ℂ) ^ 2) * polarDphi f r φ +
      (B ^ 2 / (r : ℂ) ^ 2) * polarDphi (polarDphi f) r φ := by
  simp only [rotOp, polarDr_rotOp a b hU hUr hf hp, polarDphi_rotOp a b hU hf hp,
    polarDr_polarDphi_comm hU hf hp]; field_simp [Complex.ofReal_ne_zero.mpr (hUr _ hp)]; ring
private lemma polarLap_eq_polarDr {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarLap f r φ = polarDr (polarDr f) r φ + (1 / (r : ℂ)) * polarDr f r φ +
      (1 / (r : ℂ) ^ 2) * polarDphi (polarDphi f) r φ := by
  rw [polarLap, rotOp_pure_sq 1 0 hU hUr hf hp, rotOp_pure_sq 0 1 hU hUr hf hp]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr (hUr _ hp)]
  linear_combination (polarDr (polarDr f) r φ * (r : ℂ) ^ 2 + polarDr f r φ * (r : ℂ) +
    polarDphi (polarDphi f) r φ) * Complex.cos_sq_add_sin_sq (φ : ℂ)
private lemma quantumQ2Polar_eq_rotOp (g : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUr : ∀ p ∈ U, p.1 ≠ 0) {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) U)
    {r φ : ℝ} (hp : (r, φ) ∈ U) (hsin : Real.sin (3 * φ) ≠ 0) :
    quantumQ2Polar g f r φ = -(1 / 2 : ℂ) * polarLap f r φ +
      (g : ℂ) * (wallV 0 r φ + wallV 1 r φ + wallV 2 r φ) * f r φ := by
  rw [quantumQ2Polar_def, polarLap_eq_polarDr hU hUr hf hp, wallV_sum (hUr _ hp) hsin]
  push_cast; ring
private lemma polarQ30_eq_polarDr {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 3 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarQ30 f r φ = (Real.cos (3 * φ) : ℂ) * polarDr (polarDr (polarDr f)) r φ -
      (3 * (Real.sin (3 * φ) : ℂ) / (r : ℂ)) * polarDr (polarDr (polarDphi f)) r φ -
      (3 * (Real.cos (3 * φ) : ℂ) / (r : ℂ)) * polarDr (polarDr f) r φ -
      (3 * (Real.cos (3 * φ) : ℂ) / (r : ℂ) ^ 2) * polarDr (polarDphi (polarDphi f)) r φ +
      (9 * (Real.sin (3 * φ) : ℂ) / (r : ℂ) ^ 2) * polarDr (polarDphi f) r φ +
      (3 * (Real.cos (3 * φ) : ℂ) / (r : ℂ) ^ 2) * polarDr f r φ +
      ((Real.sin (3 * φ) : ℂ) / (r : ℂ) ^ 3) * polarDphi (polarDphi (polarDphi f)) r φ +
      (6 * (Real.cos (3 * φ) : ℂ) / (r : ℂ) ^ 3) * polarDphi (polarDphi f) r φ -
      (8 * (Real.sin (3 * φ) : ℂ) / (r : ℂ) ^ 3) * polarDphi f r φ := by
  have hr := hUr _ hp; have hrc := Complex.ofReal_ne_zero.mpr hr
  let f1 (θ : ℝ) : ℂ := ((Real.cos θ ^ 2 - 3 * Real.sin θ ^ 2 : ℝ) : ℂ)
  let f2 (θ : ℝ) : ℂ := ((8 * Real.sin θ * Real.cos θ : ℝ) : ℂ)
  let f3 (θ : ℝ) : ℂ := ((Real.sin θ ^ 2 - 3 * Real.cos θ ^ 2 : ℝ) : ℂ)
  let Q2s (t θ : ℝ) : ℂ := f1 θ * polarDr (polarDr f) t θ - f2 θ / (t : ℂ) *
    polarDr (polarDphi f) t θ + f3 θ / (t : ℂ) * polarDr f t θ + f2 θ / (t : ℂ) ^ 2 *
    polarDphi f t θ + f3 θ / (t : ℂ) ^ 2 * polarDphi (polarDphi f) t θ
  have heq : ∀ t θ, (t, θ) ∈ U → rotOp 1 0 (rotOp 1 0 f) t θ -
      3 * rotOp 0 1 (rotOp 0 1 f) t θ = Q2s t θ := fun t θ hq ↦ by
    rw [rotOp_pure_sq 1 0 hU hUr (hf.of_le (by norm_num)) hq,
      rotOp_pure_sq 0 1 hU hUr (hf.of_le (by norm_num)) hq]; dsimp only [Q2s, f1, f2, f3]
    push_cast; ring
  have hQ30 : polarQ30 f r φ = rotOp 1 0 Q2s r φ := by
    have h1 := cdDiff hU (contDiffOn_rotOp (m := 1) 1 0 hU hUr
      (contDiffOn_rotOp (m := 2) 1 0 hU hUr hf)) hp
    have h2 := cdDiff hU (contDiffOn_rotOp (m := 1) 0 1 hU hUr
      (contDiffOn_rotOp (m := 2) 0 1 hU hUr hf)) hp
    rw [polarQ30, ← rotOp_congr_on 1 0 hU heq hp]
    simpa [sub_eq_add_neg] using (rotOp_lin 1 0 1 (-3) h1 h2).symm
  have h1r := cdDiff hU (contDiffOn_polarDr (m := 2) hU hf) hp
  have h1p := cdDiff hU (contDiffOn_polarDphi (m := 2) hU hf) hp
  have h2rr := cdDiff hU (contDiffOn_polarDr (m := 1) hU (contDiffOn_polarDr (m := 2) hU hf)) hp
  have h2rp := cdDiff hU (contDiffOn_polarDr (m := 1) hU (contDiffOn_polarDphi (m := 2) hU hf)) hp
  have h2pp := cdDiff hU (contDiffOn_polarDphi (m := 1) hU (contDiffOn_polarDphi (m := 2) hU hf)) hp
  have hdr : HasDerivAt (fun t ↦ Q2s t φ) _ r := (((((hasDerivAt_polarR h2rr).const_mul
    (f1 φ)).fun_sub (hasDerivAt_cdiv1_mul (f2 φ) hr (hasDerivAt_polarR h2rp))).fun_add
    (hasDerivAt_cdiv1_mul (f3 φ) hr (hasDerivAt_polarR h1r))).fun_add (hasDerivAt_cdiv2_mul (f2 φ)
    hr (hasDerivAt_polarR h1p))).fun_add (hasDerivAt_cdiv2_mul (f3 φ) hr (hasDerivAt_polarR h2pp))
  have dc2 : HasDerivAt f1 ((-8 * Real.sin φ * Real.cos φ : ℝ) : ℂ) φ := hasDerivAt_ofReal_comp
    ((((Real.hasDerivAt_cos φ).pow 2).sub (((Real.hasDerivAt_sin φ).pow 2).const_mul
      3)).congr_deriv (by ring))
  have dsc : HasDerivAt f2 ((8 * (Real.cos φ ^ 2 - Real.sin φ ^ 2) : ℝ) : ℂ) φ :=
    hasDerivAt_ofReal_comp ((((Real.hasDerivAt_sin φ).const_mul 8).mul
      (Real.hasDerivAt_cos φ)).congr_deriv (by ring))
  have ds2 : HasDerivAt f3 ((8 * Real.sin φ * Real.cos φ : ℝ) : ℂ) φ := hasDerivAt_ofReal_comp
    ((((Real.hasDerivAt_sin φ).pow 2).sub (((Real.hasDerivAt_cos φ).pow 2).const_mul
      3)).congr_deriv (by ring))
  have hdp : HasDerivAt (fun θ ↦ Q2s r θ) _ φ := (((((dc2.fun_mul
    (hasDerivAt_polarPhi h2rr)).fun_sub ((dsc.div_const (r : ℂ)).fun_mul (hasDerivAt_polarPhi
      h2rp))).fun_add ((ds2.div_const (r : ℂ)).fun_mul (hasDerivAt_polarPhi h1r))).fun_add
    ((dsc.div_const ((r : ℂ) ^ 2)).fun_mul (hasDerivAt_polarPhi h1p))).fun_add
    ((ds2.div_const ((r : ℂ) ^ 2)).fun_mul (hasDerivAt_polarPhi h2pp)))
  rw [hQ30, rotOp, polarDr, polarDphi, hdr.deriv, hdp.deriv, polarDphi_polarDr_polarDr hU hf hp,
    polarDphi_polarDr_polarDphi hU hf hp, polarDr_polarDphi_comm hU (hf.of_le (by norm_num)) hp,
    show (Real.cos (3 * φ) : ℂ) = 4 * (Real.cos φ : ℂ) ^ 3 - 3 * (Real.cos φ : ℂ) by
      exact_mod_cast cos3_real φ, show (Real.sin (3 * φ) : ℂ) = 3 * (Real.sin φ : ℂ) - 4 *
      (Real.sin φ : ℂ) ^ 3 by exact_mod_cast sin3_real φ]
  dsimp only [f1, f2, f3]; push_cast; field_simp [hrc]
  linear_combination (-(9 * (r : ℂ) ^ 2 * Complex.sin φ * polarDr (polarDr (polarDphi f)) r φ) +
    9 * (r : ℂ) * Complex.cos φ * polarDr (polarDphi (polarDphi f)) r φ + 27 * (r : ℂ) *
    Complex.sin φ * polarDphi (polarDr f) r φ + 9 * (r : ℂ) ^ 2 * Complex.cos φ *
    polarDr (polarDr f) r φ - 9 * (r : ℂ) * Complex.cos φ * polarDr f r φ + 3 * Complex.sin φ *
    polarDphi (polarDphi (polarDphi f)) r φ - 18 * Complex.cos φ * polarDphi (polarDphi f) r φ -
    24 * Complex.sin φ * polarDphi f r φ - 3 * (r : ℂ) ^ 3 * Complex.cos φ *
    polarDr (polarDr (polarDr f)) r φ) * Complex.cos_sq_add_sin_sq (φ : ℂ)
private lemma wallV_rotOp_sum (f : ℝ → ℝ → ℂ) {r φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0) :
    (2 / (Real.sqrt 6 : ℂ)) *
      ∑ k : Fin 3, wallV k r φ * rotOp (wallAB k).1 (wallAB k).2 f r φ =
      (9 * (Real.cos (3 * φ) : ℂ) / ((Real.sqrt 6 : ℂ) * (r : ℂ) ^ 2 *
        (Real.sin (3 * φ) : ℂ) ^ 2)) * polarDr f r φ +
      (-3 / ((Real.sqrt 6 : ℂ) * (r : ℂ) ^ 3 * (Real.sin (3 * φ) : ℂ))) * polarDphi f r φ := by
  obtain ⟨hs0, hm0, hp0⟩ := sin3_factors_ne hsin
  have hcos : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
  have hsin_sq : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
  have hA : (2 / Real.sqrt 6) * (Real.cos φ / (2 * (r * Real.sin φ) ^ 2) +
      (-1 / 2 * Real.cos φ - Real.sqrt 3 / 2 * Real.sin φ) * (2 / (r * (Real.sqrt 3 * Real.cos φ -
        Real.sin φ)) ^ 2) + (-1 / 2 * Real.cos φ + Real.sqrt 3 / 2 * Real.sin φ) *
      (2 / (r * (Real.sqrt 3 * Real.cos φ + Real.sin φ)) ^ 2)) =
      9 * Real.cos (3 * φ) / (Real.sqrt 6 * r ^ 2 * Real.sin (3 * φ) ^ 2) := by
    rw [sin3_factor φ, cos3_real]
    generalize hP : Real.sqrt 3 * Real.cos φ - Real.sin φ = P at hm0 ⊢
    generalize hQ : Real.sqrt 3 * Real.cos φ + Real.sin φ = Q at hp0 ⊢
    field_simp [hr, hs0, hm0, hp0, sqrt6_ne]; rw [← hP, ← hQ]; ring_nf
    rw [sqrt3_pow4, sqrt3_sq, show Real.sin φ ^ 4 = (Real.sin φ ^ 2) ^ 2 by ring, hsin_sq]; ring
  have hB : (2 / Real.sqrt 6) * (-Real.sin φ / r / (2 * (r * Real.sin φ) ^ 2) +
      (1 / 2 * Real.sin φ - Real.sqrt 3 / 2 * Real.cos φ) / r * (2 / (r * (Real.sqrt 3 *
      Real.cos φ - Real.sin φ)) ^ 2) + (1 / 2 * Real.sin φ + Real.sqrt 3 / 2 * Real.cos φ) / r *
      (2 / (r * (Real.sqrt 3 * Real.cos φ + Real.sin φ)) ^ 2)) =
      -3 / (Real.sqrt 6 * r ^ 3 * Real.sin (3 * φ)) := by
    rw [sin3_factor φ]; generalize hP : Real.sqrt 3 * Real.cos φ - Real.sin φ = P at hm0 ⊢
    generalize hQ : Real.sqrt 3 * Real.cos φ + Real.sin φ = Q at hp0 ⊢
    field_simp [hr, hs0, hm0, hp0, sqrt6_ne]; rw [← hP, ← hQ]; ring_nf
    rw [sqrt3_pow4, sqrt3_sq, show Real.cos φ ^ 4 = (Real.cos φ ^ 2) ^ 2 by ring, hcos]; ring
  have hAc := congrArg ((↑) : ℝ → ℂ) hA; have hBc := congrArg ((↑) : ℝ → ℂ) hB
  push_cast at hAc hBc; simp only [Fin.sum_univ_three, wallV, wallC, wallAlpha, wallBeta, wallAB,
    rotOp]; push_cast; simp only [neg_one_mul, ← sub_eq_add_neg]
  linear_combination polarDr f r φ * hAc + polarDphi f r φ * hBc
private lemma quantumQ3Polar_eq_rotOp (g : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUr : ∀ p ∈ U, p.1 ≠ 0) {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 3 (Function.uncurry f) U)
    {r φ : ℝ} (hp : (r, φ) ∈ U) (hsin : Real.sin (3 * φ) ≠ 0) :
    quantumQ3Polar g f r φ = -(Complex.I / (3 * (Real.sqrt 6 : ℂ))) * polarQ30 f r φ -
      (2 * Complex.I * (g : ℂ) / (Real.sqrt 6 : ℂ)) *
        ∑ k : Fin 3, wallV k r φ * rotOp (wallAB k).1 (wallAB k).2 f r φ := by
  have hrc := Complex.ofReal_ne_zero.mpr (hUr _ hp)
  have hSc := Complex.ofReal_ne_zero.mpr hsin; have h6c := Complex.ofReal_ne_zero.mpr sqrt6_ne
  rw [quantumQ3Polar_def, polarQ30_eq_polarDr hU hUr hf hp,
    show (2 * Complex.I * (g : ℂ) / (Real.sqrt 6 : ℂ)) *
        ∑ k : Fin 3, wallV k r φ * rotOp (wallAB k).1 (wallAB k).2 f r φ =
      (Complex.I * (g : ℂ)) * ((9 * (Real.cos (3 * φ) : ℂ) / ((Real.sqrt 6 : ℂ) * (r : ℂ) ^ 2 *
        (Real.sin (3 * φ) : ℂ) ^ 2)) * polarDr f r φ +
      (-3 / ((Real.sqrt 6 : ℂ) * (r : ℂ) ^ 3 * (Real.sin (3 * φ) : ℂ))) * polarDphi f r φ) from by
      linear_combination (Complex.I * (g : ℂ)) * wallV_rotOp_sum f (hUr _ hp) hsin]
  dsimp only; field_simp [hrc, hSc, h6c]; ring

private noncomputable def cartA (i : Fin 3) : ℝ :=
  match i with | 0 => 1 / Real.sqrt 6 | 1 => 1 / Real.sqrt 6 | 2 => -2 / Real.sqrt 6
private noncomputable def cartB (i : Fin 3) : ℝ :=
  match i with | 0 => 1 / Real.sqrt 2 | 1 => -1 / Real.sqrt 2 | 2 => 0
private lemma cartAB_orthog (i j : Fin 3) :
    cartA i * cartA j + cartB i * cartB j = (if i = j then 1 else 0) - 1 / 3 := by
  fin_cases i <;> fin_cases j <;> simp [cartA, cartB] <;>
    field_simp [sqrt6_ne, sqrt2_ne] <;> simp only [sqrt6_sq, sqrt2_sq] <;> norm_num
private lemma polarToJacobi_eq_cartAB (R r φ : ℝ) (j : Fin 3) :
    polarToJacobi R r φ j = R + r * (cartA j * Real.cos φ + cartB j * Real.sin φ) := by
  fin_cases j <;> simp [polarToJacobi, jacobiToCart, cartA, cartB] <;> ring
private lemma cartDeriv_solve (c a b : Fin 3 → ℂ) (dr dp : ℂ) (i : Fin 3)
    (hdR : c 0 + c 1 + c 2 = 0) (hdr : a 0 * c 0 + a 1 * c 1 + a 2 * c 2 = dr)
    (hdp : b 0 * c 0 + b 1 * c 1 + b 2 * c 2 = dp)
    (ho : ∀ j k : Fin 3, a j * a k + b j * b k = (if j = k then 1 else 0) - 1 / 3) :
    c i = a i * dr + b i * dp := by
  have h00 := ho 0 0; have h01 := ho 0 1; have h02 := ho 0 2
  have h11 := ho 1 1; have h12 := ho 1 2; have h22 := ho 2 2
  simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide] at h00 h01 h02 h11 h12 h22
  fin_cases i <;> dsimp
  · linear_combination -c 0*h00 - c 1*h01 - c 2*h02 + (1 / 3 : ℂ)*hdR + a 0*hdr + b 0*hdp
  · linear_combination -c 0*h01 - c 1*h11 - c 2*h12 + (1 / 3 : ℂ)*hdR + a 1*hdr + b 1*hdp
  · linear_combination -c 0*h02 - c 1*h12 - c 2*h22 + (1 / 3 : ℂ)*hdR + a 2*hdr + b 2*hdp
private lemma cartDeriv_eq_rotOp {g : (Fin 3 → ℝ) → ℂ} {χ : ℝ → ℝ → ℂ}
    {R r φ : ℝ} (hr : r ≠ 0) (hg : DifferentiableAt ℝ g (polarToJacobi R r φ))
    (heq : (fun p : ℝ × ℝ × ℝ ↦ g (polarToJacobi p.1 p.2.1 p.2.2)) =ᶠ[nhds (R, r, φ)]
      fun p ↦ χ p.2.1 p.2.2) (i : Fin 3) :
    cartDeriv i g (polarToJacobi R r φ) = rotOp (cartA i) (cartB i) χ r φ := by
  let q := polarToJacobi R r φ; let c : Fin 3 → ℂ := fun j ↦ cartDeriv j g q
  let A (j : Fin 3) : ℝ := cartA j * Real.cos φ + cartB j * Real.sin φ
  let B (j : Fin 3) : ℝ := -cartA j * Real.sin φ + cartB j * Real.cos φ
  have comp_eq {γ : ℝ → ℝ × ℝ × ℝ} {x : ℝ} (hγ : ContinuousAt γ x) (hx : γ x = (R, r, φ)) :
      (fun t ↦ g (polarToJacobi (γ t).1 (γ t).2.1 (γ t).2.2)) =ᶠ[nhds x]
        fun t ↦ χ (γ t).2.1 (γ t).2.2 := heq.comp_tendsto (by rw [← hx]; exact hγ.tendsto)
  have hf_sum (v : Fin 3 → ℝ) :
      fderiv ℝ g q v = (v 0 : ℂ) * c 0 + (v 1 : ℂ) * c 1 + (v 2 : ℂ) * c 2 := by
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hv]; simp only [map_add, map_smul, Complex.real_smul, ← cartDeriv_def, c]
  have hpathR : HasDerivAt (fun t ↦ polarToJacobi t r φ) (fun _ ↦ (1 : ℝ)) R :=
    hasDerivAt_pi.mpr fun j ↦ by
      simpa only [polarToJacobi_eq_cartAB, A] using (hasDerivAt_id' R).add_const (r * A j)
  have hdR : c 0 + c 1 + c 2 = 0 := by
    have h := hg.hasFDerivAt.comp_hasDerivAt R hpathR
    rw [hf_sum] at h
    exact ((by simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using h :
      HasDerivAt (fun t ↦ g (polarToJacobi t r φ)) (c 0 + c 1 + c 2) R).congr_of_eventuallyEq
      (comp_eq (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))
        rfl).symm).unique (hasDerivAt_const R (χ r φ))
  have hpathr : HasDerivAt (fun t ↦ polarToJacobi R t φ) A r :=
    hasDerivAt_pi.mpr fun j ↦ by
      simpa only [polarToJacobi_eq_cartAB, A] using
        (((hasDerivAt_id' r).mul_const (A j)).const_add R).congr_deriv (one_mul _)
  have hdr : (A 0 : ℂ) * c 0 + (A 1 : ℂ) * c 1 + (A 2 : ℂ) * c 2 = polarDr χ r φ := by
    have h := hg.hasFDerivAt.comp_hasDerivAt r hpathr
    rw [hf_sum] at h
    exact (h.congr_of_eventuallyEq (comp_eq (continuousAt_const.prodMk
      (continuousAt_id.prodMk continuousAt_const)) rfl).symm).deriv.symm
  have hA (j : Fin 3) : HasDerivAt (fun θ ↦ cartA j * Real.cos θ + cartB j * Real.sin θ) (B j)
      φ := (((Real.hasDerivAt_cos φ).const_mul _).add ((Real.hasDerivAt_sin φ).const_mul
      _)).congr_deriv (by simp [B])
  have hpathφ : HasDerivAt (fun θ ↦ polarToJacobi R r θ) (fun j ↦ r * B j) φ :=
    hasDerivAt_pi.mpr fun j ↦ by
      simpa only [polarToJacobi_eq_cartAB] using ((hA j).const_mul r).const_add R
  have hdp : (B 0 : ℂ) * c 0 + (B 1 : ℂ) * c 1 + (B 2 : ℂ) * c 2 = polarDphi χ r φ / (r : ℂ) := by
    have h := hg.hasFDerivAt.comp_hasDerivAt φ hpathφ
    rw [hf_sum] at h; apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hr)).mpr
    have hd := (h.congr_of_eventuallyEq (comp_eq (continuousAt_const.prodMk
      (continuousAt_const.prodMk continuousAt_id)) rfl).symm).deriv
    dsimp only [Function.comp_def, id_eq] at hd; rw [polarDphi_def, hd]; push_cast; ring
  have ho (j k : Fin 3) : (A j : ℂ) * (A k : ℂ) + (B j : ℂ) * (B k : ℂ) =
      (if j = k then 1 else 0) - 1 / 3 := by
    have h2 : A j * A k + B j * B k = (if j = k then 1 else 0) - 1 / 3 := by
      rw [← cartAB_orthog j k, ← mul_one (cartA j * cartA k + cartB j * cartB k),
        ← Real.cos_sq_add_sin_sq φ]; dsimp only [A, B]; ring
    split_ifs at h2 ⊢ <;> (have hc := congrArg ((↑) : ℝ → ℂ) h2; push_cast at hc; exact hc)
  rw [rotOp, show cartDeriv i g q = c i from rfl, cartDeriv_solve c (fun j ↦ (A j : ℂ))
    (fun j ↦ (B j : ℂ)) (polarDr χ r φ) (polarDphi χ r φ / (r : ℂ)) i hdR hdr hdp ho]
  dsimp only [A, B]; push_cast; ring
private lemma continuous_polarToJacobi :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ polarToJacobi p.1 p.2.1 p.2.2) :=
  continuous_pi fun j ↦ by fin_cases j <;> dsimp only [polarToJacobi, jacobiToCart] <;> fun_prop
private lemma cartDeriv_eventually_rotOp (k : ℕ) {g : (Fin 3 → ℝ) → ℂ} {χ : ℝ → ℝ → ℂ}
    {R r φ : ℝ} (hr : r ≠ 0) (hg : ContDiffAt ℝ k g (polarToJacobi R r φ)) (hk : 1 ≤ k)
    (heq : (fun p : ℝ × ℝ × ℝ ↦ g (polarToJacobi p.1 p.2.1 p.2.2)) =ᶠ[nhds (R, r, φ)]
      fun p ↦ χ p.2.1 p.2.2) (i : Fin 3) :
    ContDiffAt ℝ ((k - 1 : ℕ)) (cartDeriv i g) (polarToJacobi R r φ) ∧
      (fun p : ℝ × ℝ × ℝ ↦ cartDeriv i g (polarToJacobi p.1 p.2.1 p.2.2)) =ᶠ[nhds (R, r, φ)]
        fun p ↦ rotOp (cartA i) (cartB i) χ p.2.1 p.2.2 := by
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s, hsU, hs, hqs⟩ := mem_nhds_iff.mp hU; have hgs := hgU.mono hsU
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.mp heq
  let V : Set (ℝ × ℝ × ℝ) := ((fun p : ℝ × ℝ × ℝ ↦ polarToJacobi p.1 p.2.1 p.2.2) ⁻¹' s) ∩
    ((fun p : ℝ × ℝ × ℝ ↦ p.2.1) ⁻¹' {0}ᶜ) ∩ W
  have hVo : IsOpen V := ((hs.preimage continuous_polarToJacobi).inter
    (isOpen_ne.preimage (continuous_fst.comp continuous_snd))).inter hWo
  refine ⟨((hgs.fderiv_of_isOpen hs (by cases k with | zero => omega | succ m => simp)).clm_apply
    contDiffOn_const).contDiffAt (hs.mem_nhds hqs), Filter.eventually_of_mem
    (hVo.mem_nhds ⟨⟨hqs, hr⟩, hpW⟩) fun p hp ↦ cartDeriv_eq_rotOp hp.1.2
    ((hgs.differentiableOn (by exact_mod_cast (by omega : k ≠ 0)) _ hp.1.1).differentiableAt
      (hs.mem_nhds hp.1.1)) (Filter.eventually_of_mem (hVo.mem_nhds hp) fun _ hy ↦ hW hy.2) i⟩
private lemma cartDeriv_invSq_add {j k : Fin 3} (hjk : j ≠ k) {u : (Fin 3 → ℝ) → ℂ}
    {q : Fin 3 → ℝ} (hq : q j ≠ q k) (hu : DifferentiableAt ℝ u q) :
    cartDeriv j (fun x ↦ ((1 / (x j - x k) ^ 2 : ℝ) : ℂ) * u x) q +
      cartDeriv k (fun x ↦ ((1 / (x j - x k) ^ 2 : ℝ) : ℂ) * u x) q =
      ((1 / (q j - q k) ^ 2 : ℝ) : ℂ) * (cartDeriv j u q + cartDeriv k u q) := by
  let d : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j - ContinuousLinearMap.proj k
  have hq0 : q j - q k ≠ 0 := sub_ne_zero.mpr hq
  have hf_real : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 2) (-2 / (q j - q k) ^ 3) (q j - q k) :=
    (((hasDerivAt_pow 2 (q j - q k)).inv (pow_ne_zero 2 hq0)).congr_deriv
      (by field_simp [hq0]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hV : HasFDerivAt (fun x : Fin 3 → ℝ ↦ ((1 / (x j - x k) ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM ∘SL ((-2 / (q j - q k) ^ 3) • d)) q := by
    convert Complex.ofRealCLM.hasFDerivAt.comp q (hf_real.comp_hasFDerivAt q d.hasFDerivAt) using 1
    ext x; simp [d]
  simp only [cartDeriv, (hV.fun_mul hu.hasFDerivAt).fderiv, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    show d (Pi.single j 1) = 1 by simp [d, hjk.symm],
    show d (Pi.single k 1) = -1 by simp [d, hjk]]; push_cast; ring
private lemma sum_ofReal_Fin3 (c : Fin 3 → ℝ) (v : ℝ) (h : (∑ i : Fin 3, c i) = v) :
    (∑ i : Fin 3, (c i : ℂ)) = (v : ℂ) := by exact_mod_cast h

/-- Equivalence of Cartesian and polar quantizations of $Q_2$ on `C^2` $R$-invariant
functions (`Calogero.tex:520–522`). -/
theorem quantumQ2Cart_eq_quantumQ2Polar (g : ℝ) {u : (Fin 3 → ℝ) → ℂ} {ψ : ℝ → ℝ → ℂ}
    {R r φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0)
    (hu : ContDiffAt ℝ 2 u (polarToJacobi R r φ))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, φ))
    (heq : (fun p : ℝ × ℝ × ℝ ↦ u (polarToJacobi p.1 p.2.1 p.2.2)) =ᶠ[nhds (R, r, φ)]
      fun p ↦ ψ p.2.1 p.2.2) :
    quantumQ2Cart g u (polarToJacobi R r φ) = quantumQ2Polar g ψ r φ := by
  obtain ⟨U, hU, hp, hUr, -, hψU⟩ := exists_open_contDiffOn 2 hr hsin hψ
  have h2i (i : Fin 3) : cartDeriv i (cartDeriv i u) (polarToJacobi R r φ) =
      ((cartA i ^ 2 : ℝ) : ℂ) * rotOp 1 0 (rotOp 1 0 ψ) r φ +
      ((2 * cartA i * cartB i : ℝ) : ℂ) * rotOp 1 0 (rotOp 0 1 ψ) r φ +
      ((cartB i ^ 2 : ℝ) : ℂ) * rotOp 0 1 (rotOp 0 1 ψ) r φ := by
    obtain ⟨hc1, hev1⟩ := cartDeriv_eventually_rotOp 2 hr hu (by omega) heq i
    rw [cartDeriv_eq_rotOp hr (hc1.differentiableAt one_ne_zero) hev1 i,
      rotOp_sq_expand _ _ _ _ hU hUr hψU hp]; push_cast; ring
  have hA2 : ∑ i : Fin 3, cartA i ^ 2 = 1 := by
    simp [Fin.sum_univ_three, cartA]; field_simp [sqrt6_ne]; rw [sqrt6_sq]; ring
  have hB2 : ∑ i : Fin 3, cartB i ^ 2 = 1 := by
    simp [Fin.sum_univ_three, cartB]; field_simp [sqrt2_ne]; rw [sqrt2_sq]; ring
  have hAB : ∑ i : Fin 3, cartA i * cartB i = 0 := by simp [Fin.sum_univ_three, cartA, cartB]; ring
  have hlap : (∑ i : Fin 3, cartDeriv i (cartDeriv i u) (polarToJacobi R r φ)) =
      polarLap ψ r φ := by
    simp only [h2i, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_ofReal_Fin3 _ _ hA2, sum_ofReal_Fin3 _ 0 (by simp [mul_assoc, ← Finset.mul_sum, hAB]),
      sum_ofReal_Fin3 _ _ hB2, polarLap]; push_cast; ring
  rw [quantumQ2Cart_def, hlap, heq.eq_of_nhds, calogeroPotential_polarToJacobi R hr hsin,
    quantumQ2Polar_eq_rotOp g hU hUr hψU hp hsin, wallV_sum hr hsin]; push_cast; ring

/-- Equivalence of Cartesian and polar quantizations of $Q_3$ on `C^3` $R$-invariant functions
(`Calogero.tex:520, 523–529`). -/
theorem quantumQ3Cart_eq_quantumQ3Polar (g : ℝ) {u : (Fin 3 → ℝ) → ℂ} {ψ : ℝ → ℝ → ℂ}
    {R r φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0)
    (hu : ContDiffAt ℝ 3 u (polarToJacobi R r φ))
    (hψ : ContDiffAt ℝ 3 (Function.uncurry ψ) (r, φ))
    (heq : (fun p : ℝ × ℝ × ℝ ↦ u (polarToJacobi p.1 p.2.1 p.2.2)) =ᶠ[nhds (R, r, φ)]
      fun p ↦ ψ p.2.1 p.2.2) :
    quantumQ3Cart g u (polarToJacobi R r φ) = quantumQ3Polar g ψ r φ := by
  let q := polarToJacobi R r φ
  obtain ⟨U, hU, hp, hUr, -, hψU⟩ := exists_open_contDiffOn 3 hr hsin hψ
  have hdu := hu.differentiableAt (by simp)
  have h1i (i : Fin 3) : cartDeriv i u q = rotOp (cartA i) (cartB i) ψ r φ :=
    cartDeriv_eq_rotOp hr hdu heq i
  have h3i (i : Fin 3) : cartDeriv i (cartDeriv i (cartDeriv i u)) q =
      ((cartA i * cartA i ^ 2 : ℝ) : ℂ) * rotOp 1 0 (rotOp 1 0 (rotOp 1 0 ψ)) r φ +
      ((2 * cartA i * cartA i * cartB i + cartB i * cartA i ^ 2 : ℝ) : ℂ) *
        rotOp 1 0 (rotOp 1 0 (rotOp 0 1 ψ)) r φ +
      ((cartA i * cartB i ^ 2 + 2 * cartB i * cartA i * cartB i : ℝ) : ℂ) *
        rotOp 1 0 (rotOp 0 1 (rotOp 0 1 ψ)) r φ +
      ((cartB i * cartB i ^ 2 : ℝ) : ℂ) * rotOp 0 1 (rotOp 0 1 (rotOp 0 1 ψ)) r φ := by
    obtain ⟨hc1, hev1⟩ := cartDeriv_eventually_rotOp 3 hr hu (by omega) heq i
    obtain ⟨hc2, hev2⟩ := cartDeriv_eventually_rotOp 2 hr hc1 (by omega) hev1 i
    rw [cartDeriv_eq_rotOp hr (hc2.differentiableAt one_ne_zero) hev2 i,
      rotOp_cubic_expand _ _ _ _ hU hUr hψU hp]
  have hcube : (∑ i : Fin 3, cartDeriv i (cartDeriv i (cartDeriv i u)) q) =
      (-1 / (Real.sqrt 6 : ℂ)) * polarQ30 ψ r φ := by
    have hA3_0 : (∑ i : Fin 3, cartA i * cartA i ^ 2) = -1 / Real.sqrt 6 := by
      simp only [Fin.sum_univ_three, cartA]; field_simp [sqrt6_ne]; rw [sqrt6_sq]; ring
    have hAB_0 : (∑ i : Fin 3, (2 * cartA i * cartA i * cartB i + cartB i * cartA i ^ 2)) =
        0 := by
      simp only [Fin.sum_univ_three, cartA, cartB]; ring
    have hA1B2 : (∑ i : Fin 3, (cartA i * cartB i ^ 2 + 2 * cartB i * cartA i * cartB i)) =
        3 / Real.sqrt 6 := by
      simp only [Fin.sum_univ_three, cartA, cartB]
      field_simp [sqrt6_ne, sqrt2_ne]; rw [sqrt2_sq]; norm_num
    have hB3_0 : (∑ i : Fin 3, cartB i * cartB i ^ 2) = 0 := by
      simp only [Fin.sum_univ_three, cartB]; ring
    simp only [h3i, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_ofReal_Fin3 _ _ hA3_0, sum_ofReal_Fin3 _ 0 hAB_0,
      sum_ofReal_Fin3 _ _ hA1B2, sum_ofReal_Fin3 _ 0 hB3_0, polarQ30]
    push_cast; ring
  have hne := polarToJacobi_pairwise_ne R hr hsin; obtain ⟨hV01, hV12, hV02⟩ := wallV_eq_cart R r φ
  have hrt : (1 / (Real.sqrt 2 : ℂ)) = (Real.sqrt 3 : ℂ) / (Real.sqrt 6 : ℂ) := by
    rw [show (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) by exact_mod_cast sqrt6_eq]
    field_simp [Complex.ofReal_ne_zero.mpr sqrt2_ne, Complex.ofReal_ne_zero.mpr sqrt3_ne]
  have hs0 : rotOp (cartA 0) (cartB 0) ψ r φ + rotOp (cartA 1) (cartB 1) ψ r φ =
      (2 / (Real.sqrt 6 : ℂ)) * rotOp (wallAB 0).1 (wallAB 0).2 ψ r φ := by
    simp only [rotOp, cartA, cartB, wallAB]; push_cast; ring
  have hs1 : rotOp (cartA 1) (cartB 1) ψ r φ + rotOp (cartA 2) (cartB 2) ψ r φ =
      (2 / (Real.sqrt 6 : ℂ)) * rotOp (wallAB 1).1 (wallAB 1).2 ψ r φ := by
    simp only [rotOp, cartA, cartB, wallAB]; push_cast
    rw [show (-1 / (Real.sqrt 2 : ℂ)) = -(Real.sqrt 3 : ℂ) / (Real.sqrt 6 : ℂ) by
      rw [neg_div, hrt]; ring]; ring
  have hs2 : rotOp (cartA 0) (cartB 0) ψ r φ + rotOp (cartA 2) (cartB 2) ψ r φ =
      (2 / (Real.sqrt 6 : ℂ)) * rotOp (wallAB 2).1 (wallAB 2).2 ψ r φ := by
    simp only [rotOp, cartA, cartB, wallAB]; push_cast; rw [hrt]; ring
  rw [quantumQ3Cart_def, show polarToJacobi R r φ = q from rfl, hcube,
    cartDeriv_invSq_add (by decide : (0 : Fin 3) ≠ 1) hne.1 hdu,
    cartDeriv_invSq_add (by decide : (1 : Fin 3) ≠ 2) hne.2.1 hdu,
    cartDeriv_invSq_add (by decide : (0 : Fin 3) ≠ 2) hne.2.2 hdu, h1i 0, h1i 1, h1i 2,
    hV01, hV12, hV02, hs0, hs1, hs2, quantumQ3Polar_eq_rotOp g hU hUr hψU hp hsin,
    Fin.sum_univ_three]; ring

private lemma polarLap_congr_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₁ f₂ : ℝ → ℝ → ℂ}
    (heq : ∀ t θ, (t, θ) ∈ U → f₁ t θ = f₂ t θ) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarLap f₁ r φ = polarLap f₂ r φ := by
  simp only [polarLap, rotOp_congr_on 1 0 hU (fun _ _ hq ↦ rotOp_congr_on 1 0 hU heq hq) hp,
    rotOp_congr_on 0 1 hU (fun _ _ hq ↦ rotOp_congr_on 0 1 hU heq hq) hp]
private lemma polarQ30_congr_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₁ f₂ : ℝ → ℝ → ℂ}
    (heq : ∀ t θ, (t, θ) ∈ U → f₁ t θ = f₂ t θ) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarQ30 f₁ r φ = polarQ30 f₂ r φ := by
  simp only [polarQ30, rotOp_congr_on 1 0 hU (fun _ _ hq ↦ rotOp_congr_on 1 0 hU
      (fun _ _ hq' ↦ rotOp_congr_on 1 0 hU heq hq') hq) hp, rotOp_congr_on 1 0 hU
      (fun _ _ hq ↦ rotOp_congr_on 0 1 hU (fun _ _ hq' ↦ rotOp_congr_on 0 1 hU heq hq') hq) hp]
private lemma rotOp_frame_sq_cube (a b : ℝ) (h1 : a ^ 2 + b ^ 2 = 1)
    (h3 : a ^ 3 - 3 * a * b ^ 2 = 1) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    {f : ℝ → ℝ → ℂ} {r φ : ℝ} (hp : (r, φ) ∈ U) : (ContDiffOn ℝ 2 (Function.uncurry f) U →
      rotOp a b (rotOp a b f) r φ + rotOp (-b) a (rotOp (-b) a f) r φ = polarLap f r φ) ∧
    (ContDiffOn ℝ 3 (Function.uncurry f) U → rotOp a b (rotOp a b (rotOp a b f)) r φ -
      3 * rotOp a b (rotOp (-b) a (rotOp (-b) a f)) r φ = polarQ30 f r φ) := by
  have hb0 : b * (3 * a ^ 2 - b ^ 2) = 0 := sq_eq_zero_iff.mp <| by
    linear_combination (a^4 + 2*a^2*b^2 + b^4 + a^2 + b^2 + 1) * h1 - (a^3 - 3*a*b^2 + 1) * h3
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [rotOp_sq_expand a b a b hU hUr hf hp, rotOp_sq_expand (-b) a (-b) a hU hUr hf hp, polarLap]
    push_cast; linear_combination (rotOp 1 0 (rotOp 1 0 f) r φ + rotOp 0 1 (rotOp 0 1 f) r φ) *
      (by exact_mod_cast h1 : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1)
  · rw [rotOp_cubic_expand a b a b hU hUr hf hp, rotOp_cubic_expand a b (-b) a hU hUr hf hp,
      polarQ30]; push_cast
    linear_combination (rotOp 1 0 (rotOp 1 0 (rotOp 1 0 f)) r φ - 3 * rotOp 1 0 (rotOp 0 1
      (rotOp 0 1 f)) r φ) * (by exact_mod_cast h3 : (a : ℂ) ^ 3 - 3 * (a : ℂ) * (b : ℂ) ^ 2 = 1) +
      (3 * rotOp 1 0 (rotOp 1 0 (rotOp 0 1 f)) r φ - rotOp 0 1 (rotOp 0 1 (rotOp 0 1 f)) r φ) *
      (by exact_mod_cast hb0 : (b : ℂ) * (3 * (a : ℂ) ^ 2 - (b : ℂ) ^ 2) = 0)
private lemma rotOp_polarLap_comm (a b : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUr : ∀ p ∈ U, p.1 ≠ 0) {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 3 (Function.uncurry f) U)
    {r φ : ℝ} (hp : (r, φ) ∈ U) : rotOp a b (polarLap f) r φ = polarLap (rotOp a b f) r φ := by
  have cZ := contDiffOn_rotOp (m := 2) 1 0 hU hUr hf
  have cE := contDiffOn_rotOp (m := 2) 0 1 hU hUr hf
  rw [show polarLap f = fun t θ ↦ rotOp 1 0 (rotOp 1 0 f) t θ + rotOp 0 1 (rotOp 0 1 f) t θ
      from rfl, rotOp_add a b (cdDiff hU (contDiffOn_rotOp (m := 1) 1 0 hU hUr cZ) hp)
      (cdDiff hU (contDiffOn_rotOp (m := 1) 0 1 hU hUr cE) hp), rotOp_comm a b 1 0 hU hUr cZ hp,
    rotOp_congr_on 1 0 hU (fun _ _ hq ↦ rotOp_comm a b 1 0 hU hUr (hf.of_le (by norm_num)) hq) hp,
    rotOp_comm a b 0 1 hU hUr cE hp, rotOp_congr_on 0 1 hU
      (fun _ _ hq ↦ rotOp_comm a b 0 1 hU hUr (hf.of_le (by norm_num)) hq) hp, polarLap]
private lemma polarLap_rotOp3 (a b c d : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUr : ∀ p ∈ U, p.1 ≠ 0) {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 5 (Function.uncurry f) U)
    {r φ : ℝ} (hp : (r, φ) ∈ U) : polarLap (rotOp a b (rotOp c d (rotOp c d f))) r φ =
      rotOp a b (rotOp c d (rotOp c d (polarLap f))) r φ := by
  have h1 := contDiffOn_rotOp (m := 4) c d hU hUr hf
  rw [← rotOp_polarLap_comm a b hU hUr (contDiffOn_rotOp (m := 3) c d hU hUr h1) hp,
    rotOp_congr_on a b hU (fun _ _ hq ↦ (rotOp_polarLap_comm c d hU hUr
      (h1.of_le (by norm_num)) hq).symm) hp, rotOp_congr_on a b hU (fun _ _ hq ↦ rotOp_congr_on c
      d hU (fun _ _ hq' ↦ (rotOp_polarLap_comm c d hU hUr (hf.of_le (by norm_num)) hq').symm) hq)
      hp]
private lemma polarLap_polarQ30_comm {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ 5 (Function.uncurry f) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarLap (polarQ30 f) r φ = polarQ30 (polarLap f) r φ := by
  let cdR (m : ℕ) a b {g : ℝ → ℝ → ℂ} := contDiffOn_rotOp (m := m) a b hU hUr (f := g)
  have hZ3 := cdR 2 1 0 (cdR 3 1 0 (cdR 4 1 0 hf))
  have hZE2 := cdR 2 1 0 (cdR 3 0 1 (cdR 4 0 1 hf))
  have hs (c₁ c₂ : ℝ) : rotOp c₁ c₂ (rotOp c₁ c₂ (polarQ30 f)) r φ =
      rotOp c₁ c₂ (rotOp c₁ c₂ (rotOp 1 0 (rotOp 1 0 (rotOp 1 0 f)))) r φ -
      3 * rotOp c₁ c₂ (rotOp c₁ c₂ (rotOp 1 0 (rotOp 0 1 (rotOp 0 1 f)))) r φ := by
    have hlin : ∀ t θ, (t, θ) ∈ U → rotOp c₁ c₂ (polarQ30 f) t θ =
        1 * rotOp c₁ c₂ (rotOp 1 0 (rotOp 1 0 (rotOp 1 0 f))) t θ +
        (-3) * rotOp c₁ c₂ (rotOp 1 0 (rotOp 0 1 (rotOp 0 1 f))) t θ := fun t θ hq ↦ by
      rw [rotOp_congr_on c₁ c₂ hU (fun s α _ ↦ show polarQ30 f s α = 1 * rotOp 1 0 (rotOp 1 0
        (rotOp 1 0 f)) s α + (-3) * rotOp 1 0 (rotOp 0 1 (rotOp 0 1 f)) s α by
        simp [polarQ30, sub_eq_add_neg]) hq]
      exact rotOp_lin c₁ c₂ 1 (-3) (cdDiff hU hZ3 hq) (cdDiff hU hZE2 hq)
    rw [rotOp_congr_on c₁ c₂ hU hlin hp]
    simpa [sub_eq_add_neg] using rotOp_lin c₁ c₂ 1 (-3)
      (cdDiff hU (cdR 1 c₁ c₂ hZ3) hp) (cdDiff hU (cdR 1 c₁ c₂ hZE2) hp)
  have h1 := polarLap_rotOp3 1 0 1 0 hU hUr hf hp
  have h2 := polarLap_rotOp3 1 0 0 1 hU hUr hf hp
  dsimp only [polarLap] at h1 h2
  rw [polarLap, hs 1 0, hs 0 1, polarQ30]; linear_combination h1 - 3 * h2
private lemma rotOp_wall_comm (a b : ℝ) (h1 : a ^ 2 + b ^ 2 = 1) (h3 : a ^ 3 - 3 * a * b ^ 2 = 1)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0) {v f : ℝ → ℝ → ℂ}
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) U) (hf : ContDiffOn ℝ 3 (Function.uncurry f) U)
    (hvD : ∀ t θ, (t, θ) ∈ U → rotOp a b v t θ = 0) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    (polarLap (fun t θ ↦ v t θ * rotOp a b f t θ) r φ - v r φ * rotOp a b (polarLap f) r φ) -
      (1 / 3 : ℂ) * (v r φ * polarQ30 f r φ - polarQ30 (fun t θ ↦ v t θ * f t θ) r φ) = 0 := by
  have hDf := contDiffOn_rotOp (m := 2) a b hU hUr hf
  have hEf := contDiffOn_rotOp (m := 2) (-b) a hU hUr hf
  have hEv := contDiffOn_rotOp (m := 2) (-b) a hU hUr hv
  have hEEv := contDiffOn_rotOp (m := 1) (-b) a hU hUr hEv
  have hD_v {n : WithTop ℕ∞} {g : ℝ → ℝ → ℂ} (hg : ContDiffOn ℝ n (Function.uncurry g) U)
      (hn : n ≠ 0 := by simp) : ∀ t θ, (t, θ) ∈ U → rotOp a b (fun s α ↦ v s α * g s α) t θ =
      v t θ * rotOp a b g t θ := fun t θ hpu ↦ by
    rw [rotOp_mul a b (cdDiff hU hv hpu) (cdDiff hU hg hpu hn), hvD _ _ hpu, zero_mul, zero_add]
  have hDEv : ∀ t θ, (t, θ) ∈ U → rotOp a b (rotOp (-b) a v) t θ = 0 := fun t θ hpu ↦ by
    rw [rotOp_comm a b (-b) a hU hUr (hv.of_le (by norm_num)) hpu,
      rotOp_congr_on (-b) a hU hvD hpu]; simp [rotOp, polarDr, polarDphi]
  have hDEEv : rotOp a b (rotOp (-b) a (rotOp (-b) a v)) r φ = 0 := by
    rw [rotOp_comm a b (-b) a hU hUr hEv hp, rotOp_congr_on (-b) a hU hDEv hp]
    simp [rotOp, polarDr, polarDphi]
  have hEE_mul {m : ℕ} {g : ℝ → ℝ → ℂ}
      (hg : ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry g) U) : ∀ t θ, (t, θ) ∈ U →
      rotOp (-b) a (rotOp (-b) a (fun s α ↦ v s α * g s α)) t θ = rotOp (-b) a (rotOp (-b) a v)
      t θ * g t θ + 2 * (rotOp (-b) a v t θ * rotOp (-b) a g t θ) +
      v t θ * rotOp (-b) a (rotOp (-b) a g) t θ := fun t θ hpu ↦ by
    have dEv := cdDiff hU hEv hpu; have dg := cdDiff hU hg hpu (by simp)
    have dEg := cdDiff hU (contDiffOn_rotOp (m := m + 1) (-b) a hU hUr hg) hpu
    rw [rotOp_congr_on (-b) a hU (fun _ _ hqu ↦ rotOp_mul (-b) a (cdDiff hU hv hqu)
        (cdDiff hU hg hqu (by simp))) hpu, rotOp_add (-b) a (diffMul dEv dg)
        (diffMul (cdDiff hU hv hpu) dEg), rotOp_mul (-b) a dEv dg,
      rotOp_mul (-b) a (cdDiff hU hv hpu) dEg]; ring
  have hDD_vDf : rotOp a b (rotOp a b (fun t θ ↦ v t θ * rotOp a b f t θ)) r φ =
      v r φ * rotOp a b (rotOp a b (rotOp a b f)) r φ := by
    rw [rotOp_congr_on a b hU (hD_v hDf) hp,
      hD_v (contDiffOn_rotOp (m := 1) a b hU hUr hDf) (by simp) _ _ hp]
  have hDDD_vf : rotOp a b (rotOp a b (rotOp a b (fun t θ ↦ v t θ * f t θ))) r φ =
      v r φ * rotOp a b (rotOp a b (rotOp a b f)) r φ := by
    rw [rotOp_congr_on a b hU (fun _ _ hq ↦ rotOp_congr_on a b hU (hD_v hf) hq) hp, hDD_vDf]
  have hDEE_vf : rotOp a b (rotOp (-b) a (rotOp (-b) a (fun t θ ↦ v t θ * f t θ))) r φ =
      rotOp (-b) a (rotOp (-b) a v) r φ * rotOp a b f r φ + 2 * (rotOp (-b) a v r φ *
        rotOp a b (rotOp (-b) a f) r φ) +
      v r φ * rotOp a b (rotOp (-b) a (rotOp (-b) a f)) r φ := by
    have dv := cdDiff hU hv hp; have df' := cdDiff hU hf hp; have dEv := cdDiff hU hEv hp
    have dEf := cdDiff hU hEf hp; have dEEv := cdDiff hU hEEv hp
    have dEEf := cdDiff hU (contDiffOn_rotOp (m := 1) (-b) a hU hUr hEf) hp
    have diffConstMul (c : ℂ) {h : ℝ → ℝ → ℂ} (hh : DifferentiableAt ℝ (Function.uncurry h)
        (r, φ)) : DifferentiableAt ℝ (Function.uncurry (fun t θ ↦ c * h t θ)) (r, φ) :=
      hh.const_mul c
    rw [rotOp_congr_on a b hU (hEE_mul (m := 1) hf) hp, rotOp_add a b (diffAdd (diffMul dEEv df')
        (diffConstMul 2 (diffMul dEv dEf))) (diffMul dv dEEf), rotOp_add a b (diffMul dEEv df')
        (diffConstMul 2 (diffMul dEv dEf)), rotOp_const_mul a b 2 (diffMul dEv dEf),
      rotOp_mul a b dEEv df', rotOp_mul a b dEv dEf, rotOp_mul a b dv dEEf, hDEEv, hDEv _ _ hp,
      hvD _ _ hp]; ring
  have hDL : rotOp a b (polarLap f) r φ = rotOp a b (rotOp a b (rotOp a b f)) r φ +
      rotOp a b (rotOp (-b) a (rotOp (-b) a f)) r φ := by
    rw [rotOp_congr_on a b hU (fun _ _ hq ↦ (rotOp_frame_sq_cube a b h1 h3 hU hUr hq).1
        (hf.of_le (by norm_num)) |>.symm) hp, rotOp_add a b (cdDiff hU (contDiffOn_rotOp (m := 1)
        a b hU hUr hDf) hp) (cdDiff hU (contDiffOn_rotOp (m := 1) (-b) a hU hUr hEf) hp)]
  rw [← (rotOp_frame_sq_cube a b h1 h3 hU hUr hp).1 (cdMul (hv.of_le (by norm_num)) hDf),
    ← (rotOp_frame_sq_cube a b h1 h3 hU hUr hp).2 hf,
    ← (rotOp_frame_sq_cube a b h1 h3 hU hUr hp).2 (cdMul hv hf), hDL, hDD_vDf,
    hEE_mul (m := 0) hDf _ _ hp, hDDD_vf, hDEE_vf,
    rotOp_comm (-b) a a b hU hUr (hf.of_le (by norm_num)) hp, rotOp_congr_on (-b) a hU
    (fun _ _ hq ↦ rotOp_comm (-b) a a b hU hUr (hf.of_le (by norm_num)) hq) hp,
    rotOp_comm (-b) a a b hU hUr hEf hp]; ring
private lemma polarLap_lin {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    (c₁ c₂ : ℂ) {f₁ f₂ : ℝ → ℝ → ℂ} (h1 : ContDiffOn ℝ 2 (Function.uncurry f₁) U)
    (h2 : ContDiffOn ℝ 2 (Function.uncurry f₂) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarLap (fun t θ ↦ c₁ * f₁ t θ + c₂ * f₂ t θ) r φ =
      c₁ * polarLap f₁ r φ + c₂ * polarLap f₂ r φ := by
  have hs (a b : ℝ) : rotOp a b (rotOp a b (fun t θ ↦ c₁ * f₁ t θ + c₂ * f₂ t θ)) r φ =
      c₁ * rotOp a b (rotOp a b f₁) r φ + c₂ * rotOp a b (rotOp a b f₂) r φ := by
    rw [rotOp_congr_on a b hU (fun _ _ hq ↦ rotOp_lin a b c₁ c₂ (cdDiff hU h1 hq)
        (cdDiff hU h2 hq)) hp, rotOp_lin a b c₁ c₂ (cdDiff hU (contDiffOn_rotOp (m := 1) a b hU
        hUr h1) hp) (cdDiff hU (contDiffOn_rotOp (m := 1) a b hU hUr h2) hp)]
  simp only [polarLap, hs 1 0, hs 0 1]; ring
private lemma polarQ30_lin {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUr : ∀ p ∈ U, p.1 ≠ 0)
    (c₁ c₂ : ℂ) {f₁ f₂ : ℝ → ℝ → ℂ} (h1 : ContDiffOn ℝ 3 (Function.uncurry f₁) U)
    (h2 : ContDiffOn ℝ 3 (Function.uncurry f₂) U) {r φ : ℝ} (hp : (r, φ) ∈ U) :
    polarQ30 (fun t θ ↦ c₁ * f₁ t θ + c₂ * f₂ t θ) r φ =
      c₁ * polarQ30 f₁ r φ + c₂ * polarQ30 f₂ r φ := by
  have hs (a b c d : ℝ) : rotOp a b (rotOp c d (rotOp c d (fun t θ ↦ c₁ * f₁ t θ + c₂ * f₂ t θ)))
      r φ = c₁ * rotOp a b (rotOp c d (rotOp c d f₁)) r φ +
        c₂ * rotOp a b (rotOp c d (rotOp c d f₂)) r φ := by
    have r1 := contDiffOn_rotOp (m := 2) c d hU hUr h1
    have r2 := contDiffOn_rotOp (m := 2) c d hU hUr h2
    rw [rotOp_congr_on a b hU (fun _ _ hq ↦ by rw [rotOp_congr_on c d hU (fun _ _ hq' ↦
        rotOp_lin c d c₁ c₂ (cdDiff hU h1 hq') (cdDiff hU h2 hq')) hq, rotOp_lin c d c₁ c₂
        (cdDiff hU r1 hq) (cdDiff hU r2 hq)]) hp, rotOp_lin a b c₁ c₂ (cdDiff hU (contDiffOn_rotOp
        (m := 1) c d hU hUr r1) hp) (cdDiff hU (contDiffOn_rotOp (m := 1) c d hU hUr r2) hp)]
  simp only [polarQ30, hs 1 0 1 0, hs 1 0 0 1]; ring
private lemma wallV_Q31_zero {r φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0) :
    ∑ k : Fin 3, wallV k r φ * rotOp (wallAB k).1 (wallAB k).2
      (fun t θ ↦ wallV 0 t θ + wallV 1 t θ + wallV 2 t θ) r φ = 0 := by
  let V : ℝ → ℝ → ℂ := fun t θ ↦ wallV 0 t θ + wallV 1 t θ + wallV 2 t θ
  let U0 : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ Real.sin (3 * p.2) ≠ 0}
  have hU0 : IsOpen U0 := (isOpen_ne.preimage continuous_fst).inter
    (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
  have hV_eq : ∀ t θ, (t, θ) ∈ U0 → V t θ = ((9 / 2 / (t * Real.sin (3 * θ)) ^ 2 : ℝ) : ℂ) :=
    fun _ _ hp ↦ by dsimp [V]; rw [wallV_sum hp.1 hp.2]; congr 1; ring
  have hdr0 := hasDerivAt_cdiv_sq (9 / 2) (f := fun t ↦ t * Real.sin (3 * φ))
    (mul_ne_zero hr hsin) ((hasDerivAt_id' r).mul_const (Real.sin (3 * φ)))
  have hdp0 := hasDerivAt_cdiv_sq (9 / 2) (f := fun θ ↦ r * Real.sin (3 * θ)) (mul_ne_zero hr hsin)
    (((Real.hasDerivAt_sin (3 * φ)).comp φ
      (by simpa using (hasDerivAt_id' φ).const_mul 3)).const_mul r)
  have hdrV : polarDr V r φ = ((-9 / (r ^ 3 * Real.sin (3 * φ) ^ 2) : ℝ) : ℂ) := by
    rw [polarDr_eqOn hU0 hV_eq ⟨hr, hsin⟩, polarDr_def, hdr0.deriv]; congr 1; field_simp [hr, hsin]
  have hdpV : polarDphi V r φ =
      ((-27 * Real.cos (3 * φ) / (r ^ 2 * Real.sin (3 * φ) ^ 3) : ℝ) : ℂ) := by
    rw [polarDphi_eqOn hU0 hV_eq ⟨hr, hsin⟩, polarDphi_def, hdp0.deriv]; congr 1
    field_simp [hr, hsin]; ring
  have hs := wallV_rotOp_sum V hr hsin; rw [hdrV, hdpV] at hs
  have h0 : (2 / (Real.sqrt 6 : ℂ)) *
      ∑ k : Fin 3, wallV k r φ * rotOp (wallAB k).1 (wallAB k).2 V r φ = 0 := by
    rw [hs]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr,
      Complex.ofReal_ne_zero.mpr hsin, Complex.ofReal_ne_zero.mpr sqrt6_ne]; ring
  exact mul_left_cancel₀ (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr sqrt6_ne))
    (h0.trans (mul_zero _).symm)

/-- Polar quantum charges $Q_2$ and $Q_3$ commute locally on `C^5` wavefunctions away from
$r = 0$ and $\sin(3\phi) = 0$ (`Calogero.tex:531`). -/
theorem quantumQ2Polar_quantumQ3Polar_comm_at (g : ℝ) {ψ : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0) (hψ : ContDiffAt ℝ 5 (Function.uncurry ψ) (r, φ)) :
    quantumQ2Polar g (quantumQ3Polar g ψ) r φ = quantumQ3Polar g (quantumQ2Polar g ψ) r φ := by
  obtain ⟨U, hU, hp, hUr, hUS, hψU⟩ := exists_open_contDiffOn 5 hr hsin hψ
  let V : ℝ → ℝ → ℂ := fun t θ ↦ wallV 0 t θ + wallV 1 t θ + wallV 2 t θ
  let w (k : Fin 3) (f : ℝ → ℝ → ℂ) (t θ : ℝ) : ℂ :=
    wallV k t θ * rotOp (wallAB k).1 (wallAB k).2 f t θ
  let W (f : ℝ → ℝ → ℂ) (t θ : ℝ) : ℂ := w 0 f t θ + w 1 f t θ + w 2 f t θ
  let cdR (m : ℕ) a b {f : ℝ → ℝ → ℂ} := contDiffOn_rotOp (m := m) a b hU hUr (f := f)
  have hVk (k : Fin 3) := contDiffOn_wallV k hUr hUS
  have hV : ContDiffOn ℝ 5 (Function.uncurry V) U := cdAdd (cdAdd (hVk 0) (hVk 1)) (hVk 2)
  have hLψ : ContDiffOn ℝ 3 (Function.uncurry (polarLap ψ)) U :=
    cdAdd (cdR 3 1 0 (cdR 4 1 0 hψU)) (cdR 3 0 1 (cdR 4 0 1 hψU))
  have hMψ : ContDiffOn ℝ 2 (Function.uncurry (polarQ30 ψ)) U :=
    (cdR 2 1 0 (cdR 3 1 0 (cdR 4 1 0 hψU))).sub
      (contDiffOn_const.mul (cdR 2 1 0 (cdR 3 0 1 (cdR 4 0 1 hψU))))
  have hWk (k : Fin 3) : ContDiffOn ℝ 4 (Function.uncurry (w k ψ)) U :=
    cdMul ((hVk k).of_le (by norm_num)) (cdR 4 _ _ hψU)
  have hWψ : ContDiffOn ℝ 4 (Function.uncurry (W ψ)) U := cdAdd (cdAdd (hWk 0) (hWk 1)) (hWk 2)
  have hQ2_eq : ∀ t θ, (t, θ) ∈ U → quantumQ2Polar g ψ t θ =
      -(1 / 2 : ℂ) * polarLap ψ t θ + (g : ℂ) * (V t θ * ψ t θ) := fun t θ hq ↦ by
    rw [quantumQ2Polar_eq_rotOp g hU hUr (hψU.of_le (by norm_num)) hq (hUS _ hq)]
    simp only [V]; ring
  have hQ3_eq : ∀ t θ, (t, θ) ∈ U → quantumQ3Polar g ψ t θ =
      -(Complex.I / (3 * (Real.sqrt 6 : ℂ))) * polarQ30 ψ t θ +
        (-(2 * Complex.I * (g : ℂ) / (Real.sqrt 6 : ℂ))) * W ψ t θ := fun t θ hq ↦ by
    rw [quantumQ3Polar_eq_rotOp g hU hUr (hψU.of_le (by norm_num)) hq (hUS _ hq),
      Fin.sum_univ_three]; dsimp only [W, w]; ring
  have hQ2_cd : ContDiffOn ℝ 3 (Function.uncurry (quantumQ2Polar g ψ)) U :=
    ((contDiffOn_const.mul hLψ).add (contDiffOn_const.mul (cdMul (hV.of_le (by norm_num))
      (hψU.of_le (by norm_num))))).congr fun q hq ↦ hQ2_eq q.1 q.2 hq
  have hQ3_cd : ContDiffOn ℝ 2 (Function.uncurry (quantumQ3Polar g ψ)) U :=
    ((contDiffOn_const.mul hMψ).add (contDiffOn_const.mul (hWψ.of_le (by norm_num)))).congr
      fun q hq ↦ hQ3_eq q.1 q.2 hq
  have hL_Q3 : polarLap (quantumQ3Polar g ψ) r φ = -(Complex.I / (3 * (Real.sqrt 6 : ℂ))) *
      polarLap (polarQ30 ψ) r φ - (2 * Complex.I * (g : ℂ) / (Real.sqrt 6 : ℂ)) *
      (polarLap (w 0 ψ) r φ + polarLap (w 1 ψ) r φ + polarLap (w 2 ψ) r φ) := by
    have hw2 (k : Fin 3) := (hWk k).of_le (m := 2) (by norm_num)
    have hadd {a b : ℝ → ℝ → ℂ} (ha : ContDiffOn ℝ 2 (Function.uncurry a) U)
        (hb : ContDiffOn ℝ 2 (Function.uncurry b) U) := by
      simpa using polarLap_lin hU hUr 1 1 ha hb hp
    rw [polarLap_congr_on hU hQ3_eq hp, polarLap_lin hU hUr _ _ hMψ (hWψ.of_le (by norm_num)) hp,
      show W ψ = fun t θ ↦ (w 0 ψ t θ + w 1 ψ t θ) + w 2 ψ t θ from rfl,
      hadd (cdAdd (hw2 0) (hw2 1)) (hw2 2), hadd (hw2 0) (hw2 1)]; ring
  have hM_Q2 : polarQ30 (quantumQ2Polar g ψ) r φ = -(1 / 2 : ℂ) * polarQ30 (polarLap ψ) r φ +
      (g : ℂ) * (polarQ30 (fun t θ ↦ wallV 0 t θ * ψ t θ) r φ + polarQ30 (fun t θ ↦ wallV 1 t θ *
        ψ t θ) r φ + polarQ30 (fun t θ ↦ wallV 2 t θ * ψ t θ) r φ) := by
    have hm (k : Fin 3) := cdMul ((hVk k).of_le (m := 3) (by norm_num)) (hψU.of_le (by norm_num))
    have hadd {a b : ℝ → ℝ → ℂ} (ha : ContDiffOn ℝ 3 (Function.uncurry a) U)
        (hb : ContDiffOn ℝ 3 (Function.uncurry b) U) := by
      simpa using polarQ30_lin hU hUr 1 1 ha hb hp
    have hVψ : polarQ30 (fun t θ ↦ V t θ * ψ t θ) r φ =
        polarQ30 (fun t θ ↦ (wallV 0 t θ * ψ t θ + wallV 1 t θ * ψ t θ) +
          wallV 2 t θ * ψ t θ) r φ :=
      polarQ30_congr_on hU (fun _ _ _ ↦ by dsimp only [V]; ring) hp
    rw [polarQ30_congr_on hU hQ2_eq hp, polarQ30_lin hU hUr _ _ (f₁ := polarLap ψ)
        (f₂ := fun t θ ↦ V t θ * ψ t θ) hLψ (cdMul (hV.of_le (by norm_num))
        (hψU.of_le (by norm_num))) hp, hVψ, hadd (cdAdd (hm 0) (hm 1)) (hm 2),
      hadd (hm 0) (hm 1)]
  have hW_Q2 : ∑ k : Fin 3, w k (quantumQ2Polar g ψ) r φ =
      -(1 / 2 : ℂ) * ∑ k : Fin 3, w k (polarLap ψ) r φ + (g : ℂ) * V r φ * W ψ r φ := by
    have hDk (k : Fin 3) : rotOp (wallAB k).1 (wallAB k).2 (quantumQ2Polar g ψ) r φ =
        -(1 / 2 : ℂ) * rotOp (wallAB k).1 (wallAB k).2 (polarLap ψ) r φ +
        (g : ℂ) * (rotOp (wallAB k).1 (wallAB k).2 V r φ * ψ r φ +
          V r φ * rotOp (wallAB k).1 (wallAB k).2 ψ r φ) := by
      have dL := cdDiff hU hLψ hp; have dV := cdDiff hU hV hp; have dψ := cdDiff hU hψU hp
      rw [rotOp_congr_on (wallAB k).1 (wallAB k).2 hU hQ2_eq hp,
        rotOp_lin _ _ _ _ dL (diffMul dV dψ), rotOp_mul _ _ dV dψ]
    have hV0 := wallV_Q31_zero hr hsin
    simp only [w, hDk, Fin.sum_univ_three] at hV0 ⊢; linear_combination (g : ℂ) * ψ r φ * hV0
  have hwall (k : Fin 3) : (polarLap (w k ψ) r φ - w k (polarLap ψ) r φ) - (1 / 3 : ℂ) *
      (wallV k r φ * polarQ30 ψ r φ - polarQ30 (fun t θ ↦ wallV k t θ * ψ t θ) r φ) = 0 := by
    have hab : (wallAB k).1 ^ 2 + (wallAB k).2 ^ 2 = 1 ∧
        (wallAB k).1 ^ 3 - 3 * (wallAB k).1 * (wallAB k).2 ^ 2 = 1 := by
      fin_cases k <;> simp [wallAB] <;> ring_nf <;> simp only [sqrt3_sq] <;> norm_num
    exact rotOp_wall_comm (wallAB k).1 (wallAB k).2 hab.1 hab.2 hU hUr
      ((hVk k).of_le (by norm_num)) (hψU.of_le (by norm_num))
      (fun _ _ hpu ↦ rotOp_wallV_zero k (hUr _ hpu) (hUS _ hpu)) hp
  rw [quantumQ2Polar_eq_rotOp g hU hUr hQ3_cd hp hsin,
    quantumQ3Polar_eq_rotOp g hU hUr hQ2_cd hp hsin, hL_Q3, hM_Q2, hW_Q2, hQ3_eq r φ hp]
  simp only [W, V, Fin.sum_univ_three]
  linear_combination (Complex.I * (g : ℂ) / (Real.sqrt 6 : ℂ)) * (hwall 0 + hwall 1 + hwall 2) +
    (-(1 / 2 : ℂ) * (-(Complex.I / (3 * (Real.sqrt 6 : ℂ))))) * polarLap_polarQ30_comm hU hUr hψU hp

/-- Polar quantum charges $Q_2$ and $Q_3$ commute on `C^5` wavefunctions away from
$r = 0$ and $\sin(3\phi) = 0$ (`Calogero.tex:531`). -/
theorem quantumQ2Polar_quantumQ3Polar_comm (g : ℝ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 5 (Function.uncurry ψ)) {r φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin (3 * φ) ≠ 0) :
    quantumQ2Polar g (quantumQ3Polar g ψ) r φ = quantumQ3Polar g (quantumQ2Polar g ψ) r φ :=
  quantumQ2Polar_quantumQ3Polar_comm_at g hr hsin hψ.contDiffAt


end Papers.arxiv_2307_15210
