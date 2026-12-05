module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Keeler, Darren Crowdy, "Exact
   solutions for submerged von K\'arm\'an point vortex streets cotravelling with a wave on a
   linear shear current", arXiv:2303.18030 (v1), https://arxiv.org/abs/2303.18030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Submerged von Kármán Vortex Streets in Linear Shear

Core mathematical objects, conformal maps, Schwarz functions, circulation formulas,
desingularized vortex velocities, and bivariate conic coefficients for submerged point
vortex streets cotravelling with a free-surface wave on a linear shear current.

## Main declarations

- `Papers.arxiv_2303_18030.schwarzVelocity`: generalized Schwarz-function complex velocity `(4)`.
- `Papers.arxiv_2303_18030.waveSpeed`: cotravelling frame speed `U_f = Λ ω₀ / 2 - q` `(6)`.
- `Papers.arxiv_2303_18030.case1Velocity`: Case 1 (`q = 0`) complex velocity field `(8)`.
- `Papers.arxiv_2303_18030.modifiedSchwarzPotential`: Case 1 modified Schwarz
  streamfunction `(7)`.
- `Papers.arxiv_2303_18030.singleVortexRowPotential`, `singleVortexRowVelocity`: single periodic
  vortex row potential `(10)` and complex velocity `(11)`.
- `Papers.arxiv_2303_18030.classicalStaggeredPotential`, `classicalStaggeredVelocity`: classical
  staggered von Kármán vortex street potential `(12)` and velocity `(13)`.
- `Papers.arxiv_2303_18030.vortexConformalMap`, `vortexConformalMapDeriv`,
  `vortexConformalMapDeriv2`: unit-disc conformal map `Z(ζ)` `(20)` and derivatives.
- `Papers.arxiv_2303_18030.discSchwarzFunction`: Schwarz function `S̃(ζ)` in the disc
  plane `(21)`.
- `Papers.arxiv_2303_18030.vortexPosA`, `vortexPosB`, `canonicalShift`: physical vortex
  locations `(22)` and canonical vertical translation fixing `z_a = -π - i`.
- `Papers.arxiv_2303_18030.discComplexVelocity`, `vortexCirculationA`, `vortexCirculationB`,
  `desingularizedVelA`, `desingularizedVelB`, `equilibriumEqA`, `equilibriumEqB`: disc velocity
  `(23)`, vortex circulations `(28)`–`(29)`, and equilibrium conditions `(30)`.
- `Papers.arxiv_2303_18030.lambda1`..`lambda6`, `mu1`..`mu6`, `conicPoly1`, `conicPoly2`:
  coupled bivariate conic system `(31)` and Appendix A coefficients.

## Source correspondence

- `multiple_vortices_submitted.tex` (`arXiv:2303.18030v1`),
  Sections 1–6 and Appendix A.

## Formalization Notes

- In `desingularizedVelB`, the second term is defined as `A b / (1 - a b)` rather than
  `A b / (1 - b^2)` as printed at line 662 of `multiple_vortices_submitted.tex`.
- In Appendix A (line 1391), the first coefficient `2 b^4 (b^2 - 1) / ((b - a)(a b - 1)^3)` is
  defined as `mu1` rather than the misprinted duplicate label `μ₂`.
- In Section 6.2 (line 967), staggered vortices are defined by `IsStaggeredParams` (`a < -1` and
  `1 < b`, hence `a b < 0`), matching Section 5 (`ab < 0`, line 848) and Figure 2(b).
-/

public section

namespace Papers.arxiv_2303_18030

open Complex

/-- Generalized complex velocity field `u - i v` in terms of the Schwarz function `S` and its
derivative `S'` in a cotravelling frame (, Eq. (4)). -/
noncomputable def schwarzVelocity (ω₀ q : ℝ) (S S' : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((Complex.I * (ω₀ : ℂ)) / 2) * starRingEnd ℂ z +
    (q : ℂ) * Complex.sqrt (S' z) + ((Complex.I * (ω₀ : ℂ)) / 2) * S z

theorem schwarzVelocity_def (ω₀ q : ℝ) (S S' : ℂ → ℂ) :
    schwarzVelocity ω₀ q S S' = fun z ↦
      -((Complex.I * (ω₀ : ℂ)) / 2) * starRingEnd ℂ z +
        (q : ℂ) * Complex.sqrt (S' z) + ((Complex.I * (ω₀ : ℂ)) / 2) * S z := by rfl

@[simp]
theorem schwarzVelocity_apply (ω₀ q : ℝ) (S S' : ℂ → ℂ) (z : ℂ) :
    schwarzVelocity ω₀ q S S' z =
      -((Complex.I * (ω₀ : ℂ)) / 2) * starRingEnd ℂ z +
        (q : ℂ) * Complex.sqrt (S' z) + ((Complex.I * (ω₀ : ℂ)) / 2) * S z := by rfl

/-- Cotravelling wave speed `U_f = Λ ω₀ / 2 - q` (, Eq. (6)). -/
noncomputable def waveSpeed (ω₀ q Λ : ℝ) : ℝ := Λ * ω₀ / 2 - q

theorem waveSpeed_def (ω₀ q Λ : ℝ) : waveSpeed ω₀ q Λ = Λ * ω₀ / 2 - q := by rfl

@[simp]
theorem waveSpeed_apply (ω₀ q Λ : ℝ) : waveSpeed ω₀ q Λ = Λ * ω₀ / 2 - q := by rfl

/-- Case 1 (`q = 0`) complex velocity field `u - i v = -(i ω₀ / 2)(z̄ - S(z))`
(, Eq. (8)). -/
noncomputable def case1Velocity (ω₀ : ℝ) (S : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((Complex.I * (ω₀ : ℂ)) / 2) * (starRingEnd ℂ z - S z)

theorem case1Velocity_def (ω₀ : ℝ) (S : ℂ → ℂ) :
    case1Velocity ω₀ S = fun z ↦ -((Complex.I * (ω₀ : ℂ)) / 2) * (starRingEnd ℂ z - S z) := by rfl

@[simp]
theorem case1Velocity_apply (ω₀ : ℝ) (S : ℂ → ℂ) (z : ℂ) :
    case1Velocity ω₀ S z = -((Complex.I * (ω₀ : ℂ)) / 2) * (starRingEnd ℂ z - S z) := by rfl

/-- Modified Schwarz potential streamfunction `ψ(z, z̄)` for Case 1 flows (,
Eq. (7)), given an antiderivative `F` of `S`. -/
noncomputable def modifiedSchwarzPotential (ω₀ : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((ω₀ : ℂ) / 4) * (z * starRingEnd ℂ z - F z - starRingEnd ℂ (F z))

theorem modifiedSchwarzPotential_def (ω₀ : ℝ) (F : ℂ → ℂ) :
    modifiedSchwarzPotential ω₀ F = fun z ↦
      -((ω₀ : ℂ) / 4) * (z * starRingEnd ℂ z - F z - starRingEnd ℂ (F z)) := by rfl

@[simp]
theorem modifiedSchwarzPotential_apply (ω₀ : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    modifiedSchwarzPotential ω₀ F z =
      -((ω₀ : ℂ) / 4) * (z * starRingEnd ℂ z - F z - starRingEnd ℂ (F z)) := by rfl

/-- Complex potential `w(z)` for a single `c`-periodic row of point vortices of circulation `Γ`
(Eq. (10)). -/
noncomputable def singleVortexRowPotential (Γ c : ℝ) (z : ℂ) : ℂ :=
  -((Complex.I * (Γ : ℂ)) / (2 * (Real.pi : ℂ))) *
    Complex.log (Complex.sin ((Real.pi : ℂ) * z / (c : ℂ)))

theorem singleVortexRowPotential_def (Γ c : ℝ) :
    singleVortexRowPotential Γ c = fun z ↦
      -((Complex.I * (Γ : ℂ)) / (2 * (Real.pi : ℂ))) *
        Complex.log (Complex.sin ((Real.pi : ℂ) * z / (c : ℂ))) := by rfl

@[simp]
theorem singleVortexRowPotential_apply (Γ c : ℝ) (z : ℂ) :
    singleVortexRowPotential Γ c z =
      -((Complex.I * (Γ : ℂ)) / (2 * (Real.pi : ℂ))) *
        Complex.log (Complex.sin ((Real.pi : ℂ) * z / (c : ℂ))) := by rfl

/-- Complex velocity `dw/dz` for a single `c`-periodic row of point vortices of circulation `Γ`
(Eq. (11)). -/
noncomputable def singleVortexRowVelocity (Γ c : ℝ) (z : ℂ) : ℂ :=
  -((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))) * Complex.cot ((Real.pi : ℂ) * z / (c : ℂ))

theorem singleVortexRowVelocity_def (Γ c : ℝ) :
    singleVortexRowVelocity Γ c = fun z ↦
      -((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))) * Complex.cot ((Real.pi : ℂ) * z / (c : ℂ)) := by rfl

@[simp]
theorem singleVortexRowVelocity_apply (Γ c : ℝ) (z : ℂ) :
    singleVortexRowVelocity Γ c z =
      -((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))) * Complex.cot ((Real.pi : ℂ) * z / (c : ℂ)) := by rfl

/-- Complex potential of a `2π`-periodic staggered von Kármán vortex street with aspect ratio
`λ` and circulations `Γ_u, Γ_l` (Eq. (12)). -/
noncomputable def classicalStaggeredPotential (Γ_u Γ_l lam : ℝ) (z : ℂ) : ℂ :=
  singleVortexRowPotential Γ_u (2 * Real.pi) (z + Complex.I) +
    singleVortexRowPotential Γ_l (2 * Real.pi)
      (z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ)))

theorem classicalStaggeredPotential_def (Γ_u Γ_l lam : ℝ) :
    classicalStaggeredPotential Γ_u Γ_l lam = fun z ↦
      singleVortexRowPotential Γ_u (2 * Real.pi) (z + Complex.I) +
        singleVortexRowPotential Γ_l (2 * Real.pi)
          (z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) := by rfl

@[simp]
theorem classicalStaggeredPotential_apply (Γ_u Γ_l lam : ℝ) (z : ℂ) :
    classicalStaggeredPotential Γ_u Γ_l lam z =
      singleVortexRowPotential Γ_u (2 * Real.pi) (z + Complex.I) +
        singleVortexRowPotential Γ_l (2 * Real.pi)
          (z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) := by rfl

/-- Complex velocity of a `2π`-periodic staggered von Kármán vortex street with aspect ratio
`λ` and circulations `Γ_u, Γ_l` (Eq. (13)). -/
noncomputable def classicalStaggeredVelocity (Γ_u Γ_l lam : ℝ) (z : ℂ) : ℂ :=
  singleVortexRowVelocity Γ_u (2 * Real.pi) (z + Complex.I) +
    singleVortexRowVelocity Γ_l (2 * Real.pi)
      (z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ)))

theorem classicalStaggeredVelocity_def (Γ_u Γ_l lam : ℝ) :
    classicalStaggeredVelocity Γ_u Γ_l lam = fun z ↦
      singleVortexRowVelocity Γ_u (2 * Real.pi) (z + Complex.I) +
        singleVortexRowVelocity Γ_l (2 * Real.pi)
          (z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) := by rfl

@[simp]
theorem classicalStaggeredVelocity_apply (Γ_u Γ_l lam : ℝ) (z : ℂ) :
    classicalStaggeredVelocity Γ_u Γ_l lam z =
      singleVortexRowVelocity Γ_u (2 * Real.pi) (z + Complex.I) +
        singleVortexRowVelocity Γ_l (2 * Real.pi)
          (z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) := by rfl

/-- Translation speed of a classical staggered von Kármán street in unbounded irrotational flow
(Eq. (14)). -/
noncomputable def staggeredIrrotationalSpeed (Γ lam : ℝ) : ℝ :=
  Γ / (4 * Real.pi) * Real.tanh (lam / 2)

@[simp]
theorem staggeredIrrotationalSpeed_apply (Γ lam : ℝ) :
    staggeredIrrotationalSpeed Γ lam = Γ / (4 * Real.pi) * Real.tanh (lam / 2) := by rfl

/-- Upper-row equilibrium speed condition in unbounded simple shear for staggered streets
(, Eq. (16)). -/
noncomputable def shearStaggeredUpperSpeed (Γ lam : ℝ) : ℝ :=
  1 + Γ / (4 * Real.pi) * Real.tanh (lam / 2)

@[simp]
theorem shearStaggeredUpperSpeed_apply (Γ lam : ℝ) :
    shearStaggeredUpperSpeed Γ lam = 1 + Γ / (4 * Real.pi) * Real.tanh (lam / 2) := by rfl

/-- Lower-row equilibrium speed condition in unbounded simple shear for staggered streets
(, Eq. (17)). -/
noncomputable def shearStaggeredLowerSpeed (Γ lam : ℝ) : ℝ :=
  1 + lam + Γ / (4 * Real.pi) * Real.tanh (lam / 2)

@[simp]
theorem shearStaggeredLowerSpeed_apply (Γ lam : ℝ) :
    shearStaggeredLowerSpeed Γ lam = 1 + lam + Γ / (4 * Real.pi) * Real.tanh (lam / 2) := by rfl

/-- Upper-row equilibrium speed condition in unbounded simple shear for inline streets
(, Eq. (18)). -/
noncomputable def shearInlineUpperSpeed (Γ lam : ℝ) : ℝ :=
  1 + Γ / (4 * Real.pi) * Real.coth (lam / 2)

@[simp]
theorem shearInlineUpperSpeed_apply (Γ lam : ℝ) :
    shearInlineUpperSpeed Γ lam = 1 + Γ / (4 * Real.pi) * Real.coth (lam / 2) := by rfl

/-- Lower-row equilibrium speed condition in unbounded simple shear for inline streets
(, Eq. (19)). -/
noncomputable def shearInlineLowerSpeed (Γ lam : ℝ) : ℝ :=
  1 + lam + Γ / (4 * Real.pi) * Real.coth (lam / 2)

@[simp]
theorem shearInlineLowerSpeed_apply (Γ lam : ℝ) :
    shearInlineLowerSpeed Γ lam = 1 + lam + Γ / (4 * Real.pi) * Real.coth (lam / 2) := by rfl

/-- Conformal mapping `Z(ζ)` from the unit disc to the periodic fluid window with two
simple-pole singularities at `ζ = a, b` outside the unit disc (,
Eq. (20)). -/
noncomputable def vortexConformalMap (a b A B : ℝ) (d ζ : ℂ) : ℂ :=
  Complex.I * (Complex.log ζ + (A : ℂ) / (ζ - (a : ℂ)) + (B : ℂ) / (ζ - (b : ℂ))) + d

theorem vortexConformalMap_def (a b A B : ℝ) (d : ℂ) :
    vortexConformalMap a b A B d = fun ζ ↦
      Complex.I * (Complex.log ζ + (A : ℂ) / (ζ - (a : ℂ)) + (B : ℂ) / (ζ - (b : ℂ))) + d := by rfl

@[simp]
theorem vortexConformalMap_apply (a b A B : ℝ) (d ζ : ℂ) :
    vortexConformalMap a b A B d ζ =
      Complex.I * (Complex.log ζ + (A : ℂ) / (ζ - (a : ℂ)) + (B : ℂ) / (ζ - (b : ℂ))) + d := by rfl

/-- First derivative `Z'(ζ)` of the unit-disc conformal map `Z(ζ)`. -/
noncomputable def vortexConformalMapDeriv (a b A B : ℝ) (ζ : ℂ) : ℂ :=
  Complex.I * (1 / ζ - (A : ℂ) / (ζ - (a : ℂ)) ^ 2 - (B : ℂ) / (ζ - (b : ℂ)) ^ 2)

theorem vortexConformalMapDeriv_def (a b A B : ℝ) :
    vortexConformalMapDeriv a b A B = fun ζ ↦
      Complex.I * (1 / ζ - (A : ℂ) / (ζ - (a : ℂ)) ^ 2 - (B : ℂ) / (ζ - (b : ℂ)) ^ 2) := by rfl

@[simp]
theorem vortexConformalMapDeriv_apply (a b A B : ℝ) (ζ : ℂ) :
    vortexConformalMapDeriv a b A B ζ =
      Complex.I * (1 / ζ - (A : ℂ) / (ζ - (a : ℂ)) ^ 2 - (B : ℂ) / (ζ - (b : ℂ)) ^ 2) := by rfl

/-- Second derivative `Z''(ζ)` of the unit-disc conformal map `Z(ζ)`. -/
noncomputable def vortexConformalMapDeriv2 (a b A B : ℝ) (ζ : ℂ) : ℂ :=
  Complex.I * (-(1 / ζ ^ 2) + 2 * (A : ℂ) / (ζ - (a : ℂ)) ^ 3 + 2 * (B : ℂ) / (ζ - (b : ℂ)) ^ 3)

theorem vortexConformalMapDeriv2_def (a b A B : ℝ) :
    vortexConformalMapDeriv2 a b A B = fun ζ ↦
      Complex.I *
        (-(1 / ζ ^ 2) + 2 * (A : ℂ) / (ζ - (a : ℂ)) ^ 3 + 2 * (B : ℂ) / (ζ - (b : ℂ)) ^ 3) := by
  rfl

@[simp]
theorem vortexConformalMapDeriv2_apply (a b A B : ℝ) (ζ : ℂ) :
    vortexConformalMapDeriv2 a b A B ζ =
      Complex.I *
        (-(1 / ζ ^ 2) + 2 * (A : ℂ) / (ζ - (a : ℂ)) ^ 3 + 2 * (B : ℂ) / (ζ - (b : ℂ)) ^ 3) := by
  rfl

/-- Schwarz function `S̃(ζ) = \overline{Z}(1/ζ)` pulled back to the parametric `ζ`-plane
(Eq. (21)). -/
noncomputable def discSchwarzFunction (a b A B : ℝ) (d ζ : ℂ) : ℂ :=
  Complex.I *
    (Complex.log ζ - (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) +
    starRingEnd ℂ d

theorem discSchwarzFunction_def (a b A B : ℝ) (d : ℂ) :
    discSchwarzFunction a b A B d = fun ζ ↦
      Complex.I *
        (Complex.log ζ - (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) +
        starRingEnd ℂ d := by rfl

@[simp]
theorem discSchwarzFunction_apply (a b A B : ℝ) (d ζ : ℂ) :
    discSchwarzFunction a b A B d ζ =
      Complex.I *
        (Complex.log ζ - (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) +
        starRingEnd ℂ d := by rfl

/-- Physical location `z_a = Z(1/a)` of the first submerged point vortex (Eq. (22a)). -/
noncomputable def vortexPosA (a b A B : ℝ) (d : ℂ) : ℂ :=
  vortexConformalMap a b A B d (1 / (a : ℂ))

@[simp]
theorem vortexPosA_apply (a b A B : ℝ) (d : ℂ) :
    vortexPosA a b A B d = vortexConformalMap a b A B d (1 / (a : ℂ)) := by rfl

/-- Physical location `z_b = Z(1/b)` of the second submerged point vortex (Eq. (22b)). -/
noncomputable def vortexPosB (a b A B : ℝ) (d : ℂ) : ℂ :=
  vortexConformalMap a b A B d (1 / (b : ℂ))

@[simp]
theorem vortexPosB_apply (a b A B : ℝ) (d : ℂ) :
    vortexPosB a b A B d = vortexConformalMap a b A B d (1 / (b : ℂ)) := by rfl

/-- Canonical vertical shift `d` fixing `z_a = -π - i` for `a < -1` (Section 4, p. 11). -/
noncomputable def canonicalShift (a b A B : ℝ) : ℂ :=
  -(Real.pi : ℂ) - Complex.I -
    Complex.I *
      (Complex.log (1 / (a : ℂ)) + (A : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2) +
        (B : ℂ) * (a : ℂ) / (1 - (a : ℂ) * (b : ℂ)))

@[simp]
theorem canonicalShift_apply (a b A B : ℝ) :
    canonicalShift a b A B =
      -(Real.pi : ℂ) - Complex.I -
        Complex.I *
          (Complex.log (1 / (a : ℂ)) + (A : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2) +
            (B : ℂ) * (a : ℂ) / (1 - (a : ℂ) * (b : ℂ))) := by rfl

/-- Complex velocity field `u - i v` in the parametric `ζ`-plane for unit vorticity `ω₀ = 1`
(Eq. (23)). -/
noncomputable def discComplexVelocity (a b A B : ℝ) (ζ : ℂ) : ℂ :=
  -(1 / 2 : ℂ) *
    ((Real.log (‖ζ‖ ^ 2) : ℂ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
      (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) -
      (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ))

theorem discComplexVelocity_def (a b A B : ℝ) :
    discComplexVelocity a b A B = fun ζ ↦
      -(1 / 2 : ℂ) *
        ((Real.log (‖ζ‖ ^ 2) : ℂ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
          (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) -
          (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) := by rfl

@[simp]
theorem discComplexVelocity_apply (a b A B : ℝ) (ζ : ℂ) :
    discComplexVelocity a b A B ζ =
      -(1 / 2 : ℂ) *
        ((Real.log (‖ζ‖ ^ 2) : ℂ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
          (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) -
          (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) := by rfl

/-- Complex circulation `Γ_a` of the vortex at `z_a = Z(1/a)` for `ω₀ = 1`
(, Eq. (28)). -/
noncomputable def vortexCirculationA (a b A B : ℝ) : ℂ :=
  -(Complex.I * (Real.pi : ℂ) * (A : ℂ) * vortexConformalMapDeriv a b A B (1 / (a : ℂ))) /
    (a : ℂ) ^ 2

@[simp]
theorem vortexCirculationA_apply (a b A B : ℝ) :
    vortexCirculationA a b A B =
      -(Complex.I * (Real.pi : ℂ) * (A : ℂ) * vortexConformalMapDeriv a b A B (1 / (a : ℂ))) /
        (a : ℂ) ^ 2 := by rfl

/-- Complex circulation `Γ_b` of the vortex at `z_b = Z(1/b)` for `ω₀ = 1`
(, Eq. (29)). -/
noncomputable def vortexCirculationB (a b A B : ℝ) : ℂ :=
  -(Complex.I * (Real.pi : ℂ) * (B : ℂ) * vortexConformalMapDeriv a b A B (1 / (b : ℂ))) /
    (b : ℂ) ^ 2

@[simp]
theorem vortexCirculationB_apply (a b A B : ℝ) :
    vortexCirculationB a b A B =
      -(Complex.I * (Real.pi : ℂ) * (B : ℂ) * vortexConformalMapDeriv a b A B (1 / (b : ℂ))) /
        (b : ℂ) ^ 2 := by rfl

/-- Desingularized velocity constant `S_a` at the vortex `z_a = Z(1/a)` (Eq. (27a)). -/
noncomputable def desingularizedVelA (a b A B : ℝ) : ℂ :=
  (Real.log (1 / a ^ 2) : ℂ) + (A : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2) +
    (B : ℂ) * (a : ℂ) / (1 - (a : ℂ) * (b : ℂ)) + (A : ℂ) / (a : ℂ) +
    ((A : ℂ) / (a : ℂ) ^ 2) *
      (vortexConformalMapDeriv2 a b A B (1 / (a : ℂ)) /
        (2 * vortexConformalMapDeriv a b A B (1 / (a : ℂ)))) +
    (B : ℂ) / ((b : ℂ) - (a : ℂ))

@[simp]
theorem desingularizedVelA_apply (a b A B : ℝ) :
    desingularizedVelA a b A B =
      (Real.log (1 / a ^ 2) : ℂ) + (A : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2) +
        (B : ℂ) * (a : ℂ) / (1 - (a : ℂ) * (b : ℂ)) + (A : ℂ) / (a : ℂ) +
        ((A : ℂ) / (a : ℂ) ^ 2) *
          (vortexConformalMapDeriv2 a b A B (1 / (a : ℂ)) /
            (2 * vortexConformalMapDeriv a b A B (1 / (a : ℂ)))) +
        (B : ℂ) / ((b : ℂ) - (a : ℂ)) := by rfl

/-- Desingularized velocity constant `S_b` at the vortex `z_b = Z(1/b)` (Eq. (27b), with the
second denominator corrected from `1 - b^2` to `1 - a b`). -/
noncomputable def desingularizedVelB (a b A B : ℝ) : ℂ :=
  (Real.log (1 / b ^ 2) : ℂ) + (A : ℂ) * (b : ℂ) / (1 - (a : ℂ) * (b : ℂ)) +
    (B : ℂ) * (b : ℂ) / (1 - (b : ℂ) ^ 2) + (B : ℂ) / (b : ℂ) +
    ((B : ℂ) / (b : ℂ) ^ 2) *
      (vortexConformalMapDeriv2 a b A B (1 / (b : ℂ)) /
        (2 * vortexConformalMapDeriv a b A B (1 / (b : ℂ)))) +
    (A : ℂ) / ((a : ℂ) - (b : ℂ))

@[simp]
theorem desingularizedVelB_apply (a b A B : ℝ) :
    desingularizedVelB a b A B =
      (Real.log (1 / b ^ 2) : ℂ) + (A : ℂ) * (b : ℂ) / (1 - (a : ℂ) * (b : ℂ)) +
        (B : ℂ) * (b : ℂ) / (1 - (b : ℂ) ^ 2) + (B : ℂ) / (b : ℂ) +
        ((B : ℂ) / (b : ℂ) ^ 2) *
          (vortexConformalMapDeriv2 a b A B (1 / (b : ℂ)) /
            (2 * vortexConformalMapDeriv a b A B (1 / (b : ℂ)))) +
        (A : ℂ) / ((a : ℂ) - (b : ℂ)) := by rfl

/-- First cleared equilibrium equation in terms of `Z'(1/a)` and `Z''(1/a)` (Eq. (30a)). -/
noncomputable def equilibriumEqA (a b A B : ℝ) : ℂ :=
  2 * (a : ℂ) ^ 2 *
      ((Real.log (1 / a ^ 2) : ℂ) + (A : ℂ) / ((a : ℂ) * (1 - (a : ℂ) ^ 2)) +
        (B : ℂ) * (1 - (a : ℂ) ^ 2) / ((1 - (a : ℂ) * (b : ℂ)) * ((b : ℂ) - (a : ℂ)))) *
      vortexConformalMapDeriv a b A B (1 / (a : ℂ)) +
    (A : ℂ) * vortexConformalMapDeriv2 a b A B (1 / (a : ℂ))

@[simp]
theorem equilibriumEqA_apply (a b A B : ℝ) :
    equilibriumEqA a b A B =
      2 * (a : ℂ) ^ 2 *
          ((Real.log (1 / a ^ 2) : ℂ) + (A : ℂ) / ((a : ℂ) * (1 - (a : ℂ) ^ 2)) +
            (B : ℂ) * (1 - (a : ℂ) ^ 2) / ((1 - (a : ℂ) * (b : ℂ)) * ((b : ℂ) - (a : ℂ)))) *
          vortexConformalMapDeriv a b A B (1 / (a : ℂ)) +
        (A : ℂ) * vortexConformalMapDeriv2 a b A B (1 / (a : ℂ)) := by rfl

/-- Second cleared equilibrium equation in terms of `Z'(1/b)` and `Z''(1/b)` (Eq. (30b)). -/
noncomputable def equilibriumEqB (a b A B : ℝ) : ℂ :=
  2 * (b : ℂ) ^ 2 *
      ((Real.log (1 / b ^ 2) : ℂ) +
        (A : ℂ) * (1 - (b : ℂ) ^ 2) / ((1 - (a : ℂ) * (b : ℂ)) * ((a : ℂ) - (b : ℂ))) +
        (B : ℂ) / ((b : ℂ) * (1 - (b : ℂ) ^ 2))) *
      vortexConformalMapDeriv a b A B (1 / (b : ℂ)) +
    (B : ℂ) * vortexConformalMapDeriv2 a b A B (1 / (b : ℂ))

@[simp]
theorem equilibriumEqB_apply (a b A B : ℝ) :
    equilibriumEqB a b A B =
      2 * (b : ℂ) ^ 2 *
          ((Real.log (1 / b ^ 2) : ℂ) +
            (A : ℂ) * (1 - (b : ℂ) ^ 2) / ((1 - (a : ℂ) * (b : ℂ)) * ((a : ℂ) - (b : ℂ))) +
            (B : ℂ) / ((b : ℂ) * (1 - (b : ℂ) ^ 2))) *
          vortexConformalMapDeriv a b A B (1 / (b : ℂ)) +
        (B : ℂ) * vortexConformalMapDeriv2 a b A B (1 / (b : ℂ)) := by rfl

/-- Coefficient `λ₁ = 0` of `A^2` in the first conic equation (Appendix A, ). -/
def lambda1 (_a _b : ℝ) : ℝ := 0

@[simp]
theorem lambda1_apply (a b : ℝ) : lambda1 a b = 0 := by rfl

/-- Coefficient `λ₂` of `B^2` in the first conic equation (Appendix A, ). -/
noncomputable def lambda2 (a b : ℝ) : ℝ :=
  2 * a ^ 4 * (a ^ 2 - 1) / ((a - b) * (a * b - 1) ^ 3)

@[simp]
theorem lambda2_apply (a b : ℝ) :
    lambda2 a b = 2 * a ^ 4 * (a ^ 2 - 1) / ((a - b) * (a * b - 1) ^ 3) := by rfl

/-- Coefficient `λ₃` of `A B` in the first conic equation (Appendix A, ). -/
noncomputable def lambda3 (a b : ℝ) : ℝ :=
  2 * a ^ 4 * (b ^ 2 - 1) / ((a - b) * (a * b - 1) ^ 3)

@[simp]
theorem lambda3_apply (a b : ℝ) :
    lambda3 a b = 2 * a ^ 4 * (b ^ 2 - 1) / ((a - b) * (a * b - 1) ^ 3) := by rfl

/-- Coefficient `λ₄` of `A` in the first conic equation (Appendix A, ). -/
noncomputable def lambda4 (a _b : ℝ) : ℝ :=
  a ^ 2 * (2 * a ^ 2 * Real.log (a ^ 2) - a ^ 4 + 1) / (a ^ 2 - 1) ^ 2

@[simp]
theorem lambda4_apply (a b : ℝ) :
    lambda4 a b = a ^ 2 * (2 * a ^ 2 * Real.log (a ^ 2) - a ^ 4 + 1) / (a ^ 2 - 1) ^ 2 := by rfl

/-- Coefficient `λ₅` of `B` in the first conic equation (Appendix A, ). -/
noncomputable def lambda5 (a b : ℝ) : ℝ :=
  2 * a ^ 3 *
      (a * b + a ^ 2 * Real.log (a ^ 2) - a ^ 3 * b + a ^ 2 - a * b * Real.log (a ^ 2) - 1) /
    ((a - b) * (a * b - 1) ^ 2)

@[simp]
theorem lambda5_apply (a b : ℝ) :
    lambda5 a b =
      2 * a ^ 3 *
          (a * b + a ^ 2 * Real.log (a ^ 2) - a ^ 3 * b + a ^ 2 - a * b * Real.log (a ^ 2) - 1) /
        ((a - b) * (a * b - 1) ^ 2) := by rfl

/-- Constant term `λ₆` in the first conic equation (Appendix A, ). -/
noncomputable def lambda6 (a _b : ℝ) : ℝ :=
  -2 * a ^ 3 * Real.log (a ^ 2)

@[simp]
theorem lambda6_apply (a b : ℝ) : lambda6 a b = -2 * a ^ 3 * Real.log (a ^ 2) := by rfl

/-- Coefficient `μ₁` of `A^2` in the second conic equation (Appendix A, ,
corrected from the duplicate `μ₂` print label at line 1391). -/
noncomputable def mu1 (a b : ℝ) : ℝ :=
  2 * b ^ 4 * (b ^ 2 - 1) / ((b - a) * (a * b - 1) ^ 3)

@[simp]
theorem mu1_apply (a b : ℝ) :
    mu1 a b = 2 * b ^ 4 * (b ^ 2 - 1) / ((b - a) * (a * b - 1) ^ 3) := by rfl

/-- Coefficient `μ₂ = 0` of `B^2` in the second conic equation (Appendix A, ). -/
def mu2 (_a _b : ℝ) : ℝ := 0

@[simp]
theorem mu2_apply (a b : ℝ) : mu2 a b = 0 := by rfl

/-- Coefficient `μ₃` of `A B` in the second conic equation (Appendix A, ). -/
noncomputable def mu3 (a b : ℝ) : ℝ :=
  2 * b ^ 4 * (a ^ 2 - 1) / ((b - a) * (a * b - 1) ^ 3)

@[simp]
theorem mu3_apply (a b : ℝ) :
    mu3 a b = 2 * b ^ 4 * (a ^ 2 - 1) / ((b - a) * (a * b - 1) ^ 3) := by rfl

/-- Coefficient `μ₄` of `A` in the second conic equation (Appendix A, ). -/
noncomputable def mu4 (a b : ℝ) : ℝ :=
  2 * b ^ 3 *
      (a * b + b ^ 2 * Real.log (b ^ 2) - b ^ 3 * a + b ^ 2 - a * b * Real.log (b ^ 2) - 1) /
    ((b - a) * (a * b - 1) ^ 2)

@[simp]
theorem mu4_apply (a b : ℝ) :
    mu4 a b =
      2 * b ^ 3 *
          (a * b + b ^ 2 * Real.log (b ^ 2) - b ^ 3 * a + b ^ 2 - a * b * Real.log (b ^ 2) - 1) /
        ((b - a) * (a * b - 1) ^ 2) := by rfl

/-- Coefficient `μ₅` of `B` in the second conic equation (Appendix A, ). -/
noncomputable def mu5 (_a b : ℝ) : ℝ :=
  b ^ 2 * (2 * b ^ 2 * Real.log (b ^ 2) - b ^ 4 + 1) / (b ^ 2 - 1) ^ 2

@[simp]
theorem mu5_apply (a b : ℝ) :
    mu5 a b = b ^ 2 * (2 * b ^ 2 * Real.log (b ^ 2) - b ^ 4 + 1) / (b ^ 2 - 1) ^ 2 := by rfl

/-- Constant term `μ₆` in the second conic equation (Appendix A, ). -/
noncomputable def mu6 (_a b : ℝ) : ℝ :=
  -2 * b ^ 3 * Real.log (b ^ 2)

@[simp]
theorem mu6_apply (a b : ℝ) : mu6 a b = -2 * b ^ 3 * Real.log (b ^ 2) := by rfl

/-- Left-hand side polynomial of the first conic equilibrium equation (,
Eq. (31a)). -/
noncomputable def conicPoly1 (a b A B : ℝ) : ℝ :=
  lambda1 a b * A ^ 2 + lambda2 a b * B ^ 2 + lambda3 a b * A * B +
    lambda4 a b * A + lambda5 a b * B + lambda6 a b

@[simp]
theorem conicPoly1_apply (a b A B : ℝ) :
    conicPoly1 a b A B =
      lambda1 a b * A ^ 2 + lambda2 a b * B ^ 2 + lambda3 a b * A * B +
        lambda4 a b * A + lambda5 a b * B + lambda6 a b := by rfl

/-- Left-hand side polynomial of the second conic equilibrium equation (,
Eq. (31b)). -/
noncomputable def conicPoly2 (a b A B : ℝ) : ℝ :=
  mu1 a b * A ^ 2 + mu2 a b * B ^ 2 + mu3 a b * A * B +
    mu4 a b * A + mu5 a b * B + mu6 a b

@[simp]
theorem conicPoly2_apply (a b A B : ℝ) :
    conicPoly2 a b A B =
      mu1 a b * A ^ 2 + mu2 a b * B ^ 2 + mu3 a b * A * B +
        mu4 a b * A + mu5 a b * B + mu6 a b := by rfl

/-- Free-surface horizontal profile coordinate `x_f(θ) = Re(Z(e^{i θ}))` for `d ∈ i ℝ`. -/
noncomputable def freeSurfaceX (a b A B θ : ℝ) : ℝ :=
  -θ + A * Real.sin θ / (1 - 2 * a * Real.cos θ + a ^ 2) +
    B * Real.sin θ / (1 - 2 * b * Real.cos θ + b ^ 2)

@[simp]
theorem freeSurfaceX_apply (a b A B θ : ℝ) :
    freeSurfaceX a b A B θ =
      -θ + A * Real.sin θ / (1 - 2 * a * Real.cos θ + a ^ 2) +
        B * Real.sin θ / (1 - 2 * b * Real.cos θ + b ^ 2) := by rfl

/-- Free-surface vertical profile coordinate `y_f(θ) = Im(Z(e^{i θ}))` for `d = i y₀`. -/
noncomputable def freeSurfaceY (a b A B y₀ θ : ℝ) : ℝ :=
  A * (Real.cos θ - a) / (1 - 2 * a * Real.cos θ + a ^ 2) +
    B * (Real.cos θ - b) / (1 - 2 * b * Real.cos θ + b ^ 2) + y₀

@[simp]
theorem freeSurfaceY_apply (a b A B y₀ θ : ℝ) :
    freeSurfaceY a b A B y₀ θ =
      A * (Real.cos θ - a) / (1 - 2 * a * Real.cos θ + a ^ 2) +
        B * (Real.cos θ - b) / (1 - 2 * b * Real.cos θ + b ^ 2) + y₀ := by rfl

/-- Admissibility condition `|a| > 1`, `|b| > 1`, and `a ≠ b` ensuring the simple poles lie
strictly outside the closed unit disc and are distinct. -/
def IsAdmissibleParams (a b : ℝ) : Prop :=
  1 < |a| ∧ 1 < |b| ∧ a ≠ b

@[simp]
theorem isAdmissibleParams_iff (a b : ℝ) :
    IsAdmissibleParams a b ↔ 1 < |a| ∧ 1 < |b| ∧ a ≠ b := Iff.rfl

/-- Parameter regime for inline (unstaggered) vortex streets (`a < -1`, `b < -1`, `a ≠ b`,
so `a b > 0` and both vortices lie on the window centerline `Re(z) = -π`). -/
def IsInlineParams (a b : ℝ) : Prop :=
  a < -1 ∧ b < -1 ∧ a ≠ b

@[simp]
theorem isInlineParams_iff (a b : ℝ) :
    IsInlineParams a b ↔ a < -1 ∧ b < -1 ∧ a ≠ b := Iff.rfl

/-- Parameter regime for staggered vortex streets (`a < -1` and `1 < b`, so `a b < 0` and the
two vortex rows are offset by half a period `π`). -/
def IsStaggeredParams (a b : ℝ) : Prop :=
  a < -1 ∧ 1 < b

@[simp]
theorem isStaggeredParams_iff (a b : ℝ) :
    IsStaggeredParams a b ↔ a < -1 ∧ 1 < b := Iff.rfl

end Papers.arxiv_2303_18030
