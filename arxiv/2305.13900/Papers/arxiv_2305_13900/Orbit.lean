module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v1), https://arxiv.org/abs/2305.13900v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Keplerian Orbits, Perifocal Frames, and Squared Distance Functions

Formalizes Section 2 of Gronchi, Baù, and Grassi (`arXiv:2305.13900v1`):

1. **Orbital parameter records**: `KeplerOrbit` with classical bounded orbital elements
   `(a, e, i, Ω, ω)` (`IsElliptic` when `0 < a`, `0 ≤ e < 1`) and `ConicOrbit` with cometary
   elements `(q, e, i, Ω, ω)` (`IsValid` when `0 < q`, `0 ≤ e`) covering elliptic, parabolic,
   and hyperbolic conics via conic parameter `p = q * (1 + e)`.
2. **Perifocal orthonormal frames and mutual inner products**: canonical vectors `perifocalP` and
   `perifocalQ` in `EuclideanSpace ℝ (Fin 3)`, unit-norm and orthogonality identities, and the
   mutual inner-product scalars `K`, `L`, `M`, `N`.
3. **Eccentric and true anomaly parametrizations and squared distance**: local Cartesian coordinates
   `eccX`, `eccY`, `trueX`, `trueY`, 3D positions `eccPos`, `truePos`, Keplerian distance and
   squared distance `eccDistSq`, `trueDistSq`, derivative formulas, and exact algebraic expansion
   in terms of `(x₁, y₁)`, `(x₂, y₂)`, and `(K, L, M, N)`.

## Main declarations

* `Papers.arxiv_2305_13900.KeplerOrbit`, `Papers.arxiv_2305_13900.ConicOrbit`
* `Papers.arxiv_2305_13900.perifocalP`, `Papers.arxiv_2305_13900.perifocalQ`
* `Papers.arxiv_2305_13900.coeffK`, `Papers.arxiv_2305_13900.coeffL`,
  `Papers.arxiv_2305_13900.coeffM`, `Papers.arxiv_2305_13900.coeffN`
* `Papers.arxiv_2305_13900.eccPos`, `Papers.arxiv_2305_13900.eccDistSq`,
  `Papers.arxiv_2305_13900.eccDist`
* `Papers.arxiv_2305_13900.truePos`, `Papers.arxiv_2305_13900.trueDistSq`,
  `Papers.arxiv_2305_13900.trueDist`

## Source correspondence

* `kepdist_new.tex`, Section 2,
  Equation `\eqref{kepdistance}` (`kepdist_new.tex:199-296`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13900

open Real

/-! ### Orbital Parameter Records -/

/-- Classical five Keplerian orbital elements `(a, e, incl, node, argPeri)` for a bounded
elliptic trajectory: semi-major axis `a`, eccentricity `e`, inclination `incl`, longitude of
ascending node `node`, and argument of pericenter `argPeri`. -/
@[ext]
structure KeplerOrbit : Type where
  /-- Semi-major axis `a`. -/
  a : ℝ
  /-- Orbital eccentricity `e`. -/
  e : ℝ
  /-- Orbital inclination `i`. -/
  incl : ℝ
  /-- Longitude of the ascending node `Ω`. -/
  node : ℝ
  /-- Argument of pericenter `ω`. -/
  argPeri : ℝ

/-- Validity predicate for a non-degenerate elliptic `KeplerOrbit`: positive semi-major axis
`0 < a` and eccentricity `0 ≤ e < 1`. -/
def KeplerOrbit.IsElliptic (o : KeplerOrbit) : Prop :=
  0 < o.a ∧ 0 ≤ o.e ∧ o.e < 1

@[simp]
theorem KeplerOrbit.isElliptic_iff (o : KeplerOrbit) :
    o.IsElliptic ↔ 0 < o.a ∧ 0 ≤ o.e ∧ o.e < 1 := by
  rfl

/-- Semi-latus rectum (conic parameter) `p = a * (1 - e ^ 2)` of an elliptic orbit. -/
def KeplerOrbit.param (o : KeplerOrbit) : ℝ :=
  o.a * (1 - o.e ^ 2)

theorem KeplerOrbit.param_def (o : KeplerOrbit) : o.param = o.a * (1 - o.e ^ 2) := by rfl

/-- Pericenter distance `q = a * (1 - e)` of an elliptic orbit. -/
def KeplerOrbit.periapsis (o : KeplerOrbit) : ℝ :=
  o.a * (1 - o.e)

theorem KeplerOrbit.periapsis_def (o : KeplerOrbit) : o.periapsis = o.a * (1 - o.e) := by rfl

/-- Apocenter distance `Q = a * (1 + e)` of an elliptic orbit. -/
def KeplerOrbit.apoapsis (o : KeplerOrbit) : ℝ :=
  o.a * (1 + o.e)

theorem KeplerOrbit.apoapsis_def (o : KeplerOrbit) : o.apoapsis = o.a * (1 + o.e) := by rfl

/-- Cometary orbital elements `(q, e, incl, node, argPeri)` covering elliptic (`e < 1`),
parabolic (`e = 1`), and hyperbolic (`e > 1`) Keplerian conics. -/
@[ext]
structure ConicOrbit : Type where
  /-- Pericenter distance `q`. -/
  q : ℝ
  /-- Orbital eccentricity `e`. -/
  e : ℝ
  /-- Orbital inclination `i`. -/
  incl : ℝ
  /-- Longitude of the ascending node `Ω`. -/
  node : ℝ
  /-- Argument of pericenter `ω`. -/
  argPeri : ℝ

/-- Validity predicate for a non-degenerate conic orbit: positive pericenter distance `0 < q`
and nonnegative eccentricity `0 ≤ e`. -/
def ConicOrbit.IsValid (o : ConicOrbit) : Prop :=
  0 < o.q ∧ 0 ≤ o.e

@[simp]
theorem ConicOrbit.isValid_iff (o : ConicOrbit) : o.IsValid ↔ 0 < o.q ∧ 0 ≤ o.e := by
  rfl

/-- Conic parameter (semi-latus rectum) `p = q * (1 + e)` of a `ConicOrbit`. -/
def ConicOrbit.param (o : ConicOrbit) : ℝ :=
  o.q * (1 + o.e)

theorem ConicOrbit.param_def (o : ConicOrbit) : o.param = o.q * (1 + o.e) := by rfl

/-- Conversion from an elliptic `KeplerOrbit` to cometary elements `ConicOrbit`. -/
def KeplerOrbit.toConic (o : KeplerOrbit) : ConicOrbit where
  q := o.periapsis
  e := o.e
  incl := o.incl
  node := o.node
  argPeri := o.argPeri

@[simp]
theorem KeplerOrbit.toConic_q (o : KeplerOrbit) : o.toConic.q = o.a * (1 - o.e) := by rfl

@[simp]
theorem KeplerOrbit.toConic_e (o : KeplerOrbit) : o.toConic.e = o.e := by rfl

@[simp]
theorem KeplerOrbit.toConic_incl (o : KeplerOrbit) : o.toConic.incl = o.incl := by rfl

@[simp]
theorem KeplerOrbit.toConic_node (o : KeplerOrbit) : o.toConic.node = o.node := by rfl

@[simp]
theorem KeplerOrbit.toConic_argPeri (o : KeplerOrbit) : o.toConic.argPeri = o.argPeri := by rfl

@[simp]
theorem KeplerOrbit.toConic_param (o : KeplerOrbit) : o.toConic.param = o.param := by
  simp only [ConicOrbit.param_def, KeplerOrbit.param_def, KeplerOrbit.toConic_q,
    KeplerOrbit.toConic_e]
  ring

theorem KeplerOrbit.IsElliptic.toConic_isValid {o : KeplerOrbit} (ho : o.IsElliptic) :
    o.toConic.IsValid := by
  rcases ho with ⟨ha, he0, he1⟩
  exact ⟨mul_pos ha (sub_pos.mpr he1), he0⟩

/-! ### Perifocal Orthonormal Frames and Dot Products K, L, M, N -/

/-- First perifocal unit vector `P(i, Ω, ω)` in `EuclideanSpace ℝ (Fin 3)` pointing toward
pericenter. -/
def perifocalP (incl node argPeri : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos argPeri * Real.cos node - Real.cos incl * Real.sin argPeri * Real.sin node,
     Real.cos argPeri * Real.sin node + Real.cos incl * Real.sin argPeri * Real.cos node,
     Real.sin argPeri * Real.sin incl]

theorem perifocalP_def (incl node argPeri : ℝ) :
    perifocalP incl node argPeri =
      !₂[Real.cos argPeri * Real.cos node - Real.cos incl * Real.sin argPeri * Real.sin node,
         Real.cos argPeri * Real.sin node + Real.cos incl * Real.sin argPeri * Real.cos node,
         Real.sin argPeri * Real.sin incl] := by
  rfl

/-- Second perifocal unit vector `Q(i, Ω, ω)` in `EuclideanSpace ℝ (Fin 3)` orthogonal to
`P(i, Ω, ω)` in the orbital plane. -/
def perifocalQ (incl node argPeri : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin argPeri * Real.cos node - Real.cos incl * Real.cos argPeri * Real.sin node,
     -Real.sin argPeri * Real.sin node + Real.cos incl * Real.cos argPeri * Real.cos node,
     Real.cos argPeri * Real.sin incl]

theorem perifocalQ_def (incl node argPeri : ℝ) :
    perifocalQ incl node argPeri =
      !₂[-Real.sin argPeri * Real.cos node - Real.cos incl * Real.cos argPeri * Real.sin node,
         -Real.sin argPeri * Real.sin node + Real.cos incl * Real.cos argPeri * Real.cos node,
         Real.cos argPeri * Real.sin incl] := by
  rfl

@[simp]
theorem perifocalP_zero (incl node argPeri : ℝ) :
    perifocalP incl node argPeri 0 =
      Real.cos argPeri * Real.cos node - Real.cos incl * Real.sin argPeri * Real.sin node := by
  simp [perifocalP_def]

@[simp]
theorem perifocalP_one (incl node argPeri : ℝ) :
    perifocalP incl node argPeri 1 =
      Real.cos argPeri * Real.sin node + Real.cos incl * Real.sin argPeri * Real.cos node := by
  simp [perifocalP_def]

@[simp]
theorem perifocalP_two (incl node argPeri : ℝ) :
    perifocalP incl node argPeri 2 = Real.sin argPeri * Real.sin incl := by
  simp [perifocalP_def]

@[simp]
theorem perifocalQ_zero (incl node argPeri : ℝ) :
    perifocalQ incl node argPeri 0 =
      -Real.sin argPeri * Real.cos node - Real.cos incl * Real.cos argPeri * Real.sin node := by
  simp [perifocalQ_def]

@[simp]
theorem perifocalQ_one (incl node argPeri : ℝ) :
    perifocalQ incl node argPeri 1 =
      -Real.sin argPeri * Real.sin node + Real.cos incl * Real.cos argPeri * Real.cos node := by
  simp [perifocalQ_def]

@[simp]
theorem perifocalQ_two (incl node argPeri : ℝ) :
    perifocalQ incl node argPeri 2 = Real.cos argPeri * Real.sin incl := by
  simp [perifocalQ_def]

/-- Squared Euclidean norm identity `⟪P, P⟫ = 1`. -/
theorem inner_perifocalP_self (incl node argPeri : ℝ) :
    inner ℝ (perifocalP incl node argPeri) (perifocalP incl node argPeri) = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, perifocalP_zero, perifocalP_one, perifocalP_two]
  have hc1 : Real.cos argPeri ^ 2 + Real.sin argPeri ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq argPeri
  have hc2 : Real.cos node ^ 2 + Real.sin node ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq node
  have hc3 : Real.cos incl ^ 2 + Real.sin incl ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq incl
  linear_combination
    (Real.cos argPeri ^ 2 + Real.cos incl ^ 2 * Real.sin argPeri ^ 2) * hc2 +
      (Real.sin argPeri ^ 2) * hc3 + hc1

/-- Unit Euclidean norm `‖P‖ = 1`. -/
@[simp]
theorem norm_perifocalP (incl node argPeri : ℝ) : ‖perifocalP incl node argPeri‖ = 1 := by
  have hsq : ‖perifocalP incl node argPeri‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_perifocalP_self]
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (perifocalP incl node argPeri)])

/-- Squared Euclidean norm identity `⟪Q, Q⟫ = 1`. -/
theorem inner_perifocalQ_self (incl node argPeri : ℝ) :
    inner ℝ (perifocalQ incl node argPeri) (perifocalQ incl node argPeri) = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, perifocalQ_zero, perifocalQ_one, perifocalQ_two]
  have hc1 : Real.cos argPeri ^ 2 + Real.sin argPeri ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq argPeri
  have hc2 : Real.cos node ^ 2 + Real.sin node ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq node
  have hc3 : Real.cos incl ^ 2 + Real.sin incl ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq incl
  linear_combination
    (Real.sin argPeri ^ 2 + Real.cos incl ^ 2 * Real.cos argPeri ^ 2) * hc2 +
      (Real.cos argPeri ^ 2) * hc3 + hc1

/-- Unit Euclidean norm `‖Q‖ = 1`. -/
@[simp]
theorem norm_perifocalQ (incl node argPeri : ℝ) : ‖perifocalQ incl node argPeri‖ = 1 := by
  have hsq : ‖perifocalQ incl node argPeri‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_perifocalQ_self]
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (perifocalQ incl node argPeri)])

/-- Orthogonality of the perifocal frame vectors `⟪P, Q⟫ = 0`. -/
@[simp]
theorem inner_perifocalP_perifocalQ (incl node argPeri : ℝ) :
    inner ℝ (perifocalP incl node argPeri) (perifocalQ incl node argPeri) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, perifocalP_zero, perifocalP_one, perifocalP_two,
    perifocalQ_zero, perifocalQ_one, perifocalQ_two]
  have hc2 : Real.cos node ^ 2 + Real.sin node ^ 2 = 1 := Real.cos_sq_add_sin_sq node
  have hc3 : Real.cos incl ^ 2 + Real.sin incl ^ 2 = 1 := Real.cos_sq_add_sin_sq incl
  linear_combination
    (Real.cos argPeri * Real.sin argPeri * (Real.cos incl ^ 2 - 1)) * hc2 +
      (Real.cos argPeri * Real.sin argPeri) * hc3

/-- Orthogonality `⟪Q, P⟫ = 0`. -/
@[simp]
theorem inner_perifocalQ_perifocalP (incl node argPeri : ℝ) :
    inner ℝ (perifocalQ incl node argPeri) (perifocalP incl node argPeri) = 0 := by
  rw [real_inner_comm, inner_perifocalP_perifocalQ]

/-- Perifocal basis vector `mathcal P` of orbit 1. -/
def mathcalP (o : KeplerOrbit) : EuclideanSpace ℝ (Fin 3) := perifocalP o.incl o.node o.argPeri

theorem mathcalP_def (o : KeplerOrbit) :
    mathcalP o = perifocalP o.incl o.node o.argPeri := by rfl

/-- Perifocal basis vector `mathcal Q` of orbit 1. -/
def mathcalQ (o : KeplerOrbit) : EuclideanSpace ℝ (Fin 3) := perifocalQ o.incl o.node o.argPeri

theorem mathcalQ_def (o : KeplerOrbit) :
    mathcalQ o = perifocalQ o.incl o.node o.argPeri := by rfl

/-- Perifocal basis vector `mathfrak p` of orbit 2. -/
def mathfrakP (o : KeplerOrbit) : EuclideanSpace ℝ (Fin 3) := perifocalP o.incl o.node o.argPeri

theorem mathfrakP_def (o : KeplerOrbit) :
    mathfrakP o = perifocalP o.incl o.node o.argPeri := by rfl

/-- Perifocal basis vector `mathfrak q` of orbit 2. -/
def mathfrakQ (o : KeplerOrbit) : EuclideanSpace ℝ (Fin 3) := perifocalQ o.incl o.node o.argPeri

theorem mathfrakQ_def (o : KeplerOrbit) :
    mathfrakQ o = perifocalQ o.incl o.node o.argPeri := by rfl

/-- Mutual perifocal inner product `K = ⟪P₁, p₂⟫`. -/
def coeffK (o₁ o₂ : KeplerOrbit) : ℝ := inner ℝ (mathcalP o₁) (mathfrakP o₂)

theorem coeffK_def (o₁ o₂ : KeplerOrbit) :
    coeffK o₁ o₂ = inner ℝ (mathcalP o₁) (mathfrakP o₂) := by rfl

/-- Mutual perifocal inner product `L = ⟪Q₁, p₂⟫`. -/
def coeffL (o₁ o₂ : KeplerOrbit) : ℝ := inner ℝ (mathcalQ o₁) (mathfrakP o₂)

theorem coeffL_def (o₁ o₂ : KeplerOrbit) :
    coeffL o₁ o₂ = inner ℝ (mathcalQ o₁) (mathfrakP o₂) := by rfl

/-- Mutual perifocal inner product `M = ⟪P₁, q₂⟫`. -/
def coeffM (o₁ o₂ : KeplerOrbit) : ℝ := inner ℝ (mathcalP o₁) (mathfrakQ o₂)

theorem coeffM_def (o₁ o₂ : KeplerOrbit) :
    coeffM o₁ o₂ = inner ℝ (mathcalP o₁) (mathfrakQ o₂) := by rfl

/-- Mutual perifocal inner product `N = ⟪Q₁, q₂⟫`. -/
def coeffN (o₁ o₂ : KeplerOrbit) : ℝ := inner ℝ (mathcalQ o₁) (mathfrakQ o₂)

theorem coeffN_def (o₁ o₂ : KeplerOrbit) :
    coeffN o₁ o₂ = inner ℝ (mathcalQ o₁) (mathfrakQ o₂) := by rfl

/-- Mutual perifocal inner product `K` for conic orbits. -/
def ConicOrbit.coeffK (o₁ o₂ : ConicOrbit) : ℝ :=
  inner ℝ (perifocalP o₁.incl o₁.node o₁.argPeri) (perifocalP o₂.incl o₂.node o₂.argPeri)

/-- Mutual perifocal inner product `L` for conic orbits. -/
def ConicOrbit.coeffL (o₁ o₂ : ConicOrbit) : ℝ :=
  inner ℝ (perifocalQ o₁.incl o₁.node o₁.argPeri) (perifocalP o₂.incl o₂.node o₂.argPeri)

/-- Mutual perifocal inner product `M` for conic orbits. -/
def ConicOrbit.coeffM (o₁ o₂ : ConicOrbit) : ℝ :=
  inner ℝ (perifocalP o₁.incl o₁.node o₁.argPeri) (perifocalQ o₂.incl o₂.node o₂.argPeri)

/-- Mutual perifocal inner product `N` for conic orbits. -/
def ConicOrbit.coeffN (o₁ o₂ : ConicOrbit) : ℝ :=
  inner ℝ (perifocalQ o₁.incl o₁.node o₁.argPeri) (perifocalQ o₂.incl o₂.node o₂.argPeri)

theorem ConicOrbit.coeffK_def (o₁ o₂ : ConicOrbit) :
    o₁.coeffK o₂ =
      inner ℝ (perifocalP o₁.incl o₁.node o₁.argPeri) (perifocalP o₂.incl o₂.node o₂.argPeri) := by
  rfl

theorem ConicOrbit.coeffL_def (o₁ o₂ : ConicOrbit) :
    o₁.coeffL o₂ =
      inner ℝ (perifocalQ o₁.incl o₁.node o₁.argPeri) (perifocalP o₂.incl o₂.node o₂.argPeri) := by
  rfl

theorem ConicOrbit.coeffM_def (o₁ o₂ : ConicOrbit) :
    o₁.coeffM o₂ =
      inner ℝ (perifocalP o₁.incl o₁.node o₁.argPeri) (perifocalQ o₂.incl o₂.node o₂.argPeri) := by
  rfl

theorem ConicOrbit.coeffN_def (o₁ o₂ : ConicOrbit) :
    o₁.coeffN o₂ =
      inner ℝ (perifocalQ o₁.incl o₁.node o₁.argPeri) (perifocalQ o₂.incl o₂.node o₂.argPeri) := by
  rfl

@[simp]
theorem toConic_coeffK (o₁ o₂ : KeplerOrbit) :
    o₁.toConic.coeffK o₂.toConic = coeffK o₁ o₂ := by
  rw [ConicOrbit.coeffK_def, coeffK_def, mathcalP_def, mathfrakP_def]; rfl

@[simp]
theorem toConic_coeffL (o₁ o₂ : KeplerOrbit) :
    o₁.toConic.coeffL o₂.toConic = coeffL o₁ o₂ := by
  rw [ConicOrbit.coeffL_def, coeffL_def, mathcalQ_def, mathfrakP_def]; rfl

@[simp]
theorem toConic_coeffM (o₁ o₂ : KeplerOrbit) :
    o₁.toConic.coeffM o₂.toConic = coeffM o₁ o₂ := by
  rw [ConicOrbit.coeffM_def, coeffM_def, mathcalP_def, mathfrakQ_def]; rfl

@[simp]
theorem toConic_coeffN (o₁ o₂ : KeplerOrbit) :
    o₁.toConic.coeffN o₂.toConic = coeffN o₁ o₂ := by
  rw [ConicOrbit.coeffN_def, coeffN_def, mathcalQ_def, mathfrakQ_def]; rfl

/-! ### Eccentric and True Anomaly Coordinates and Distance Functions -/

/-- Local orbital `x`-coordinate in eccentric anomaly: `x(u) = a * (cos u - e)`. -/
def eccX (o : KeplerOrbit) (u : ℝ) : ℝ := o.a * (Real.cos u - o.e)

theorem eccX_def (o : KeplerOrbit) (u : ℝ) : eccX o u = o.a * (Real.cos u - o.e) := by rfl

/-- Local orbital `y`-coordinate in eccentric anomaly: `y(u) = a * √(1 - e²) * sin u`. -/
def eccY (o : KeplerOrbit) (u : ℝ) : ℝ := o.a * Real.sqrt (1 - o.e ^ 2) * Real.sin u

theorem eccY_def (o : KeplerOrbit) (u : ℝ) :
    eccY o u = o.a * Real.sqrt (1 - o.e ^ 2) * Real.sin u := by rfl

/-- Three-dimensional position vector `X(u)` in `EuclideanSpace ℝ (Fin 3)` parametrized by
eccentric anomaly `u`. -/
def eccPos (o : KeplerOrbit) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  eccX o u • mathcalP o + eccY o u • mathcalQ o

theorem eccPos_def (o : KeplerOrbit) (u : ℝ) :
    eccPos o u = eccX o u • mathcalP o + eccY o u • mathcalQ o := by rfl

/-- Keplerian distance `d(u₁, u₂) = ‖X₁(u₁) - X₂(u₂)‖` in eccentric anomalies. -/
def eccDist (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) : ℝ :=
  ‖eccPos o₁ u₁ - eccPos o₂ u₂‖

theorem eccDist_def (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    eccDist o₁ o₂ u₁ u₂ = ‖eccPos o₁ u₁ - eccPos o₂ u₂‖ := by rfl

/-- Squared Keplerian distance `d²(u₁, u₂) = ‖X₁(u₁) - X₂(u₂)‖²` in eccentric anomalies. -/
def eccDistSq (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) : ℝ :=
  ‖eccPos o₁ u₁ - eccPos o₂ u₂‖ ^ 2

theorem eccDistSq_def (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    eccDistSq o₁ o₂ u₁ u₂ = ‖eccPos o₁ u₁ - eccPos o₂ u₂‖ ^ 2 := by rfl

theorem eccDistSq_eq_eccDist_sq (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    eccDistSq o₁ o₂ u₁ u₂ = eccDist o₁ o₂ u₁ u₂ ^ 2 := by
  rw [eccDistSq_def, eccDist_def]

theorem eccDist_eq_sqrt_eccDistSq (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    eccDist o₁ o₂ u₁ u₂ = Real.sqrt (eccDistSq o₁ o₂ u₁ u₂) := by
  rw [eccDistSq_eq_eccDist_sq, Real.sqrt_sq (by rw [eccDist_def]; exact norm_nonneg _)]

/-- Orbital radius `r(f) = p / (1 + e * cos f)` in true anomaly `f`. -/
def trueRadius (o : ConicOrbit) (f : ℝ) : ℝ := o.param / (1 + o.e * Real.cos f)

theorem trueRadius_def (o : ConicOrbit) (f : ℝ) :
    trueRadius o f = o.param / (1 + o.e * Real.cos f) := by rfl

/-- Local orbital `x`-coordinate in true anomaly: `x(f) = r(f) * cos f`. -/
def trueX (o : ConicOrbit) (f : ℝ) : ℝ := trueRadius o f * Real.cos f

theorem trueX_def (o : ConicOrbit) (f : ℝ) : trueX o f = trueRadius o f * Real.cos f := by rfl

/-- Local orbital `y`-coordinate in true anomaly: `y(f) = r(f) * sin f`. -/
def trueY (o : ConicOrbit) (f : ℝ) : ℝ := trueRadius o f * Real.sin f

theorem trueY_def (o : ConicOrbit) (f : ℝ) : trueY o f = trueRadius o f * Real.sin f := by rfl

/-- Three-dimensional position vector `X(f)` in `EuclideanSpace ℝ (Fin 3)` parametrized by
true anomaly `f`. -/
def truePos (o : ConicOrbit) (f : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  trueX o f • perifocalP o.incl o.node o.argPeri +
    trueY o f • perifocalQ o.incl o.node o.argPeri

theorem truePos_def (o : ConicOrbit) (f : ℝ) :
    truePos o f =
      trueX o f • perifocalP o.incl o.node o.argPeri +
        trueY o f • perifocalQ o.incl o.node o.argPeri := by
  rfl

/-- Keplerian distance `d(f₁, f₂) = ‖X₁(f₁) - X₂(f₂)‖` in true anomalies. -/
def trueDist (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) : ℝ :=
  ‖truePos o₁ f₁ - truePos o₂ f₂‖

theorem trueDist_def (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) :
    trueDist o₁ o₂ f₁ f₂ = ‖truePos o₁ f₁ - truePos o₂ f₂‖ := by rfl

/-- Squared Keplerian distance `d²(f₁, f₂) = ‖X₁(f₁) - X₂(f₂)‖²` in true anomalies. -/
def trueDistSq (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) : ℝ :=
  ‖truePos o₁ f₁ - truePos o₂ f₂‖ ^ 2

theorem trueDistSq_def (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) :
    trueDistSq o₁ o₂ f₁ f₂ = ‖truePos o₁ f₁ - truePos o₂ f₂‖ ^ 2 := by rfl

theorem trueDistSq_eq_trueDist_sq (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) :
    trueDistSq o₁ o₂ f₁ f₂ = trueDist o₁ o₂ f₁ f₂ ^ 2 := by
  rw [trueDistSq_def, trueDist_def]

theorem trueDist_eq_sqrt_trueDistSq (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) :
    trueDist o₁ o₂ f₁ f₂ = Real.sqrt (trueDistSq o₁ o₂ f₁ f₂) := by
  rw [trueDistSq_eq_trueDist_sq, Real.sqrt_sq (by rw [trueDist_def]; exact norm_nonneg _)]

/-- On any valid conic with `e < 1`, the denominator `1 + e * cos f` is strictly positive for
all `f : ℝ`. -/
theorem one_add_e_mul_cos_pos {o : ConicOrbit} (he0 : 0 ≤ o.e) (he1 : o.e < 1) (f : ℝ) :
    0 < 1 + o.e * Real.cos f := by
  have hcos : -1 ≤ Real.cos f := Real.neg_one_le_cos f
  nlinarith

/-- On any valid elliptic orbit `0 ≤ e < 1`, `1 - e * cos u` is strictly positive for all
`u : ℝ`. -/
theorem one_sub_e_mul_cos_pos {o : KeplerOrbit} (he0 : 0 ≤ o.e) (he1 : o.e < 1) (u : ℝ) :
    0 < 1 - o.e * Real.cos u := by
  have hcos : Real.cos u ≤ 1 := Real.cos_le_one u
  nlinarith

/-- Exact algebraic expansion of `eccDistSq o₁ o₂ u₁ u₂` in terms of `x₁, y₁, x₂, y₂` and
`K, L, M, N`. -/
theorem eccDistSq_expand (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    eccDistSq o₁ o₂ u₁ u₂ =
      eccX o₁ u₁ ^ 2 + eccY o₁ u₁ ^ 2 + eccX o₂ u₂ ^ 2 + eccY o₂ u₂ ^ 2 -
        2 * (coeffK o₁ o₂ * eccX o₁ u₁ * eccX o₂ u₂ +
             coeffM o₁ o₂ * eccX o₁ u₁ * eccY o₂ u₂ +
             coeffL o₁ o₂ * eccY o₁ u₁ * eccX o₂ u₂ +
             coeffN o₁ o₂ * eccY o₁ u₁ * eccY o₂ u₂) := by
  rw [eccDistSq_def, ← real_inner_self_eq_norm_sq, eccPos_def, eccPos_def, mathcalP_def,
    mathcalQ_def, mathcalP_def, mathcalQ_def]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_perifocalP_self, inner_perifocalQ_self, inner_perifocalP_perifocalQ,
    inner_perifocalQ_perifocalP, conj_trivial]
  have hK1 : inner ℝ (perifocalP o₁.incl o₁.node o₁.argPeri)
      (perifocalP o₂.incl o₂.node o₂.argPeri) = coeffK o₁ o₂ := by
    rw [coeffK_def, mathcalP_def, mathfrakP_def]
  have hK2 : inner ℝ (perifocalP o₂.incl o₂.node o₂.argPeri)
      (perifocalP o₁.incl o₁.node o₁.argPeri) = coeffK o₁ o₂ := by
    rw [real_inner_comm, hK1]
  have hL1 : inner ℝ (perifocalQ o₁.incl o₁.node o₁.argPeri)
      (perifocalP o₂.incl o₂.node o₂.argPeri) = coeffL o₁ o₂ := by
    rw [coeffL_def, mathcalQ_def, mathfrakP_def]
  have hL2 : inner ℝ (perifocalP o₂.incl o₂.node o₂.argPeri)
      (perifocalQ o₁.incl o₁.node o₁.argPeri) = coeffL o₁ o₂ := by
    rw [real_inner_comm, hL1]
  have hM1 : inner ℝ (perifocalP o₁.incl o₁.node o₁.argPeri)
      (perifocalQ o₂.incl o₂.node o₂.argPeri) = coeffM o₁ o₂ := by
    rw [coeffM_def, mathcalP_def, mathfrakQ_def]
  have hM2 : inner ℝ (perifocalQ o₂.incl o₂.node o₂.argPeri)
      (perifocalP o₁.incl o₁.node o₁.argPeri) = coeffM o₁ o₂ := by
    rw [real_inner_comm, hM1]
  have hN1 : inner ℝ (perifocalQ o₁.incl o₁.node o₁.argPeri)
      (perifocalQ o₂.incl o₂.node o₂.argPeri) = coeffN o₁ o₂ := by
    rw [coeffN_def, mathcalQ_def, mathfrakQ_def]
  have hN2 : inner ℝ (perifocalQ o₂.incl o₂.node o₂.argPeri)
      (perifocalQ o₁.incl o₁.node o₁.argPeri) = coeffN o₁ o₂ := by
    rw [real_inner_comm, hN1]
  rw [hK1, hK2, hL1, hL2, hM1, hM2, hN1, hN2]
  ring

/-- Exact algebraic expansion of `trueDistSq o₁ o₂ f₁ f₂` in terms of `x₁, y₁, x₂, y₂` and
`K, L, M, N`. -/
theorem trueDistSq_expand (o₁ o₂ : ConicOrbit) (f₁ f₂ : ℝ) :
    trueDistSq o₁ o₂ f₁ f₂ =
      trueX o₁ f₁ ^ 2 + trueY o₁ f₁ ^ 2 + trueX o₂ f₂ ^ 2 + trueY o₂ f₂ ^ 2 -
        2 * (o₁.coeffK o₂ * trueX o₁ f₁ * trueX o₂ f₂ +
             o₁.coeffM o₂ * trueX o₁ f₁ * trueY o₂ f₂ +
             o₁.coeffL o₂ * trueY o₁ f₁ * trueX o₂ f₂ +
             o₁.coeffN o₂ * trueY o₁ f₁ * trueY o₂ f₂) := by
  rw [trueDistSq_def, ← real_inner_self_eq_norm_sq, truePos_def, truePos_def]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_perifocalP_self, inner_perifocalQ_self, inner_perifocalP_perifocalQ,
    inner_perifocalQ_perifocalP, conj_trivial]
  have hK1 : inner ℝ (perifocalP o₁.incl o₁.node o₁.argPeri)
      (perifocalP o₂.incl o₂.node o₂.argPeri) = o₁.coeffK o₂ := by rw [ConicOrbit.coeffK_def]
  have hK2 : inner ℝ (perifocalP o₂.incl o₂.node o₂.argPeri)
      (perifocalP o₁.incl o₁.node o₁.argPeri) = o₁.coeffK o₂ := by rw [real_inner_comm, hK1]
  have hL1 : inner ℝ (perifocalQ o₁.incl o₁.node o₁.argPeri)
      (perifocalP o₂.incl o₂.node o₂.argPeri) = o₁.coeffL o₂ := by rw [ConicOrbit.coeffL_def]
  have hL2 : inner ℝ (perifocalP o₂.incl o₂.node o₂.argPeri)
      (perifocalQ o₁.incl o₁.node o₁.argPeri) = o₁.coeffL o₂ := by rw [real_inner_comm, hL1]
  have hM1 : inner ℝ (perifocalP o₁.incl o₁.node o₁.argPeri)
      (perifocalQ o₂.incl o₂.node o₂.argPeri) = o₁.coeffM o₂ := by rw [ConicOrbit.coeffM_def]
  have hM2 : inner ℝ (perifocalQ o₂.incl o₂.node o₂.argPeri)
      (perifocalP o₁.incl o₁.node o₁.argPeri) = o₁.coeffM o₂ := by rw [real_inner_comm, hM1]
  have hN1 : inner ℝ (perifocalQ o₁.incl o₁.node o₁.argPeri)
      (perifocalQ o₂.incl o₂.node o₂.argPeri) = o₁.coeffN o₂ := by rw [ConicOrbit.coeffN_def]
  have hN2 : inner ℝ (perifocalQ o₂.incl o₂.node o₂.argPeri)
      (perifocalQ o₁.incl o₁.node o₁.argPeri) = o₁.coeffN o₂ := by rw [real_inner_comm, hN1]
  rw [hK1, hK2, hL1, hL2, hM1, hM2, hN1, hN2]
  ring

/-! ### Derivatives of Eccentric and True Anomaly Parametrizations -/

theorem hasDerivAt_eccX (o : KeplerOrbit) (u : ℝ) :
    HasDerivAt (eccX o) (-o.a * Real.sin u) u := by
  have hc : HasDerivAt (fun x ↦ Real.cos x - o.e) (-Real.sin u) u :=
    (Real.hasDerivAt_cos u).sub_const o.e
  have hfun : eccX o = fun x ↦ o.a * (Real.cos x - o.e) := by
    funext x; exact eccX_def o x
  rw [hfun]
  exact (hc.const_mul o.a).congr_deriv (by ring)

theorem hasDerivAt_eccY (o : KeplerOrbit) (u : ℝ) :
    HasDerivAt (eccY o) (o.a * Real.sqrt (1 - o.e ^ 2) * Real.cos u) u := by
  have hfun : eccY o = fun x ↦ (o.a * Real.sqrt (1 - o.e ^ 2)) * Real.sin x := by
    funext x; exact eccY_def o x
  rw [hfun]
  exact ((Real.hasDerivAt_sin u).const_mul (o.a * Real.sqrt (1 - o.e ^ 2))).congr_deriv (by ring)

theorem hasDerivAt_eccPos (o : KeplerOrbit) (u : ℝ) :
    HasDerivAt (eccPos o)
      ((-o.a * Real.sin u) • mathcalP o +
        (o.a * Real.sqrt (1 - o.e ^ 2) * Real.cos u) • mathcalQ o) u := by
  have hfun : eccPos o = fun x ↦ eccX o x • mathcalP o + eccY o x • mathcalQ o := by
    funext x; exact eccPos_def o x
  rw [hfun]
  exact ((hasDerivAt_eccX o u).smul_const (mathcalP o)).add
    ((hasDerivAt_eccY o u).smul_const (mathcalQ o))

theorem hasDerivAt_trueRadius {o : ConicOrbit} {f : ℝ} (hf : 1 + o.e * Real.cos f ≠ 0) :
    HasDerivAt (trueRadius o)
      (o.param * o.e * Real.sin f / (1 + o.e * Real.cos f) ^ 2) f := by
  have hfun : trueRadius o = fun x ↦ o.param * (1 + o.e * Real.cos x)⁻¹ := by
    funext x; rw [trueRadius_def, div_eq_mul_inv]
  rw [hfun]
  have hden : HasDerivAt (fun x ↦ 1 + o.e * Real.cos x) (-o.e * Real.sin f) f :=
    (((Real.hasDerivAt_cos f).const_mul o.e).const_add 1).congr_deriv (by ring)
  have hinv := (hden.inv hf).const_mul o.param
  refine hinv.congr_deriv ?_
  ring

theorem hasDerivAt_trueX {o : ConicOrbit} {f : ℝ} (hf : 1 + o.e * Real.cos f ≠ 0) :
    HasDerivAt (trueX o)
      (-o.param * Real.sin f / (1 + o.e * Real.cos f) ^ 2) f := by
  have hfun : trueX o = fun x ↦ trueRadius o x * Real.cos x := by
    funext x; exact trueX_def o x
  rw [hfun]
  have hr := hasDerivAt_trueRadius hf
  have hmul := hr.mul (Real.hasDerivAt_cos f)
  refine hmul.congr_deriv ?_
  rw [trueRadius_def]
  field_simp [hf]
  ring

theorem hasDerivAt_trueY {o : ConicOrbit} {f : ℝ} (hf : 1 + o.e * Real.cos f ≠ 0) :
    HasDerivAt (trueY o)
      (o.param * (Real.cos f + o.e) / (1 + o.e * Real.cos f) ^ 2) f := by
  have hfun : trueY o = fun x ↦ trueRadius o x * Real.sin x := by
    funext x; exact trueY_def o x
  rw [hfun]
  have hr := hasDerivAt_trueRadius hf
  have hmul := hr.mul (Real.hasDerivAt_sin f)
  refine hmul.congr_deriv ?_
  rw [trueRadius_def]
  have hsq : Real.cos f ^ 2 + Real.sin f ^ 2 = 1 := Real.cos_sq_add_sin_sq f
  field_simp [hf]
  linear_combination o.param * o.e * hsq

theorem hasDerivAt_truePos {o : ConicOrbit} {f : ℝ} (hf : 1 + o.e * Real.cos f ≠ 0) :
    HasDerivAt (truePos o)
      ((-o.param * Real.sin f / (1 + o.e * Real.cos f) ^ 2) •
          perifocalP o.incl o.node o.argPeri +
        (o.param * (Real.cos f + o.e) / (1 + o.e * Real.cos f) ^ 2) •
          perifocalQ o.incl o.node o.argPeri) f := by
  have hfun : truePos o = fun x ↦
      trueX o x • perifocalP o.incl o.node o.argPeri +
        trueY o x • perifocalQ o.incl o.node o.argPeri := by
    funext x; exact truePos_def o x
  rw [hfun]
  exact ((hasDerivAt_trueX hf).smul_const _).add ((hasDerivAt_trueY hf).smul_const _)

/-- Formula for partial derivative `(1 / 2) ∂(eccDistSq o₁ o₂ · u₂)/∂u₁` matching equation (3)
of Section 3 (`\eqref{critpts_eccanom}`). -/
theorem hasDerivAt_eccDistSq_left (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂)
      (2 * ((-o₁.a * Real.sin u₁) *
          (eccX o₁ u₁ - coeffK o₁ o₂ * eccX o₂ u₂ - coeffM o₁ o₂ * eccY o₂ u₂) +
        (o₁.a * Real.sqrt (1 - o₁.e ^ 2) * Real.cos u₁) *
          (eccY o₁ u₁ - coeffL o₁ o₂ * eccX o₂ u₂ - coeffN o₁ o₂ * eccY o₂ u₂))) u₁ := by
  have hx := hasDerivAt_eccX o₁ u₁
  have hy := hasDerivAt_eccY o₁ u₁
  have hfun : (fun x ↦ eccDistSq o₁ o₂ x u₂) = fun x ↦
      eccX o₁ x ^ 2 + eccY o₁ x ^ 2 + eccX o₂ u₂ ^ 2 + eccY o₂ u₂ ^ 2 -
        2 * (coeffK o₁ o₂ * eccX o₁ x * eccX o₂ u₂ +
             coeffM o₁ o₂ * eccX o₁ x * eccY o₂ u₂ +
             coeffL o₁ o₂ * eccY o₁ x * eccX o₂ u₂ +
             coeffN o₁ o₂ * eccY o₁ x * eccY o₂ u₂) := by
    funext x; exact eccDistSq_expand o₁ o₂ x u₂
  rw [hfun]
  have h1 : HasDerivAt (fun x ↦ eccX o₁ x ^ 2 + eccY o₁ x ^ 2 + eccX o₂ u₂ ^ 2 + eccY o₂ u₂ ^ 2)
      (2 * eccX o₁ u₁ * (-o₁.a * Real.sin u₁) +
        2 * eccY o₁ u₁ * (o₁.a * Real.sqrt (1 - o₁.e ^ 2) * Real.cos u₁)) u₁ := by
    have hsq := ((hx.pow 2).add (hy.pow 2)).add_const (eccX o₂ u₂ ^ 2)
    exact (hsq.add_const (eccY o₂ u₂ ^ 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦
      2 * (coeffK o₁ o₂ * eccX o₁ x * eccX o₂ u₂ +
           coeffM o₁ o₂ * eccX o₁ x * eccY o₂ u₂ +
           coeffL o₁ o₂ * eccY o₁ x * eccX o₂ u₂ +
           coeffN o₁ o₂ * eccY o₁ x * eccY o₂ u₂))
      (2 * (coeffK o₁ o₂ * (-o₁.a * Real.sin u₁) * eccX o₂ u₂ +
            coeffM o₁ o₂ * (-o₁.a * Real.sin u₁) * eccY o₂ u₂ +
            coeffL o₁ o₂ * (o₁.a * Real.sqrt (1 - o₁.e ^ 2) * Real.cos u₁) * eccX o₂ u₂ +
            coeffN o₁ o₂ * (o₁.a * Real.sqrt (1 - o₁.e ^ 2) * Real.cos u₁) * eccY o₂ u₂)) u₁ := by
    have hpre :=
      ((((hx.const_mul (coeffK o₁ o₂)).mul_const (eccX o₂ u₂)).add
        ((hx.const_mul (coeffM o₁ o₂)).mul_const (eccY o₂ u₂))).add
        (((hy.const_mul (coeffL o₁ o₂)).mul_const (eccX o₂ u₂)).add
        ((hy.const_mul (coeffN o₁ o₂)).mul_const (eccY o₂ u₂)))).const_mul 2
    have hfn : (fun x ↦ 2 * ((coeffK o₁ o₂ * eccX o₁ x * eccX o₂ u₂ +
          coeffM o₁ o₂ * eccX o₁ x * eccY o₂ u₂) +
          (coeffL o₁ o₂ * eccY o₁ x * eccX o₂ u₂ + coeffN o₁ o₂ * eccY o₁ x * eccY o₂ u₂))) =
        fun x ↦ 2 * (coeffK o₁ o₂ * eccX o₁ x * eccX o₂ u₂ +
          coeffM o₁ o₂ * eccX o₁ x * eccY o₂ u₂ +
          coeffL o₁ o₂ * eccY o₁ x * eccX o₂ u₂ +
          coeffN o₁ o₂ * eccY o₁ x * eccY o₂ u₂) := by
      funext x; ring
    rw [← hfn]
    exact hpre.congr_deriv (by ring)
  exact (h1.sub h2).congr_deriv (by ring)

/-- Formula for partial derivative `(1 / 2) ∂(eccDistSq o₁ o₂ u₁ ·)/∂u₂` matching equation (3)
of Section 3 (`\eqref{critpts_eccanom}`). -/
theorem hasDerivAt_eccDistSq_right (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    HasDerivAt (fun x ↦ eccDistSq o₁ o₂ u₁ x)
      (2 * ((-o₂.a * Real.sin u₂) *
          (eccX o₂ u₂ - coeffK o₁ o₂ * eccX o₁ u₁ - coeffL o₁ o₂ * eccY o₁ u₁) +
        (o₂.a * Real.sqrt (1 - o₂.e ^ 2) * Real.cos u₂) *
          (eccY o₂ u₂ - coeffM o₁ o₂ * eccX o₁ u₁ - coeffN o₁ o₂ * eccY o₁ u₁))) u₂ := by
  have hx := hasDerivAt_eccX o₂ u₂
  have hy := hasDerivAt_eccY o₂ u₂
  have hfun : (fun x ↦ eccDistSq o₁ o₂ u₁ x) = fun x ↦
      eccX o₁ u₁ ^ 2 + eccY o₁ u₁ ^ 2 + eccX o₂ x ^ 2 + eccY o₂ x ^ 2 -
        2 * (coeffK o₁ o₂ * eccX o₁ u₁ * eccX o₂ x +
             coeffM o₁ o₂ * eccX o₁ u₁ * eccY o₂ x +
             coeffL o₁ o₂ * eccY o₁ u₁ * eccX o₂ x +
             coeffN o₁ o₂ * eccY o₁ u₁ * eccY o₂ x) := by
    funext x; exact eccDistSq_expand o₁ o₂ u₁ x
  rw [hfun]
  have h1 : HasDerivAt (fun x ↦ eccX o₁ u₁ ^ 2 + eccY o₁ u₁ ^ 2 + eccX o₂ x ^ 2 + eccY o₂ x ^ 2)
      (2 * eccX o₂ u₂ * (-o₂.a * Real.sin u₂) +
        2 * eccY o₂ u₂ * (o₂.a * Real.sqrt (1 - o₂.e ^ 2) * Real.cos u₂)) u₂ := by
    have hsq := ((hx.pow 2).const_add (eccX o₁ u₁ ^ 2 + eccY o₁ u₁ ^ 2)).add (hy.pow 2)
    have hfn : (fun x ↦ eccX o₁ u₁ ^ 2 + eccY o₁ u₁ ^ 2 + eccX o₂ x ^ 2 + eccY o₂ x ^ 2) =
        fun x ↦ (eccX o₁ u₁ ^ 2 + eccY o₁ u₁ ^ 2 + eccX o₂ x ^ 2) + eccY o₂ x ^ 2 := by
      funext x; ring
    rw [hfn]
    exact hsq.congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦
      2 * (coeffK o₁ o₂ * eccX o₁ u₁ * eccX o₂ x +
           coeffM o₁ o₂ * eccX o₁ u₁ * eccY o₂ x +
           coeffL o₁ o₂ * eccY o₁ u₁ * eccX o₂ x +
           coeffN o₁ o₂ * eccY o₁ u₁ * eccY o₂ x))
      (2 * (coeffK o₁ o₂ * eccX o₁ u₁ * (-o₂.a * Real.sin u₂) +
            coeffM o₁ o₂ * eccX o₁ u₁ * (o₂.a * Real.sqrt (1 - o₂.e ^ 2) * Real.cos u₂) +
            coeffL o₁ o₂ * eccY o₁ u₁ * (-o₂.a * Real.sin u₂) +
            coeffN o₁ o₂ * eccY o₁ u₁ * (o₂.a * Real.sqrt (1 - o₂.e ^ 2) * Real.cos u₂))) u₂ := by
    have hpre :=
      (((hx.const_mul (coeffK o₁ o₂ * eccX o₁ u₁)).add
        (hy.const_mul (coeffM o₁ o₂ * eccX o₁ u₁))).add
        ((hx.const_mul (coeffL o₁ o₂ * eccY o₁ u₁)).add
        (hy.const_mul (coeffN o₁ o₂ * eccY o₁ u₁)))).const_mul 2
    have hfn : (fun x ↦ 2 * ((coeffK o₁ o₂ * eccX o₁ u₁ * eccX o₂ x +
          coeffM o₁ o₂ * eccX o₁ u₁ * eccY o₂ x) +
          (coeffL o₁ o₂ * eccY o₁ u₁ * eccX o₂ x + coeffN o₁ o₂ * eccY o₁ u₁ * eccY o₂ x))) =
        fun x ↦ 2 * (coeffK o₁ o₂ * eccX o₁ u₁ * eccX o₂ x +
          coeffM o₁ o₂ * eccX o₁ u₁ * eccY o₂ x +
          coeffL o₁ o₂ * eccY o₁ u₁ * eccX o₂ x +
          coeffN o₁ o₂ * eccY o₁ u₁ * eccY o₂ x) := by
      funext x; ring
    rw [← hfn]
    exact hpre.congr_deriv (by ring)
  exact (h1.sub h2).congr_deriv (by ring)

end Papers.arxiv_2305_13900
