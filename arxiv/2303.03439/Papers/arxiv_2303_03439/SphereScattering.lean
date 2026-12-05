module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka, "Synthetic
   aperture imaging of dispersive targets", arXiv:2303.03439 (v1),
   https://arxiv.org/abs/2303.03439v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2303_03439.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Scalar Wave Scattering by a Sphere (Appendix A)

Partial-wave expansions, interface transmission boundary conditions, exact Mie-type expansion
coefficients, far-field spherical Hankel asymptotics, scattering amplitude, and backscattering
amplitude for a homogeneous dielectric sphere of radius `α` and relative refractive index `nRel`.

## Main declarations

- `Papers.arxiv_2303_03439.sphereIncidentPartialWave`,
  `Papers.arxiv_2303_03439.sphereScatteredPartialWave`,
  `Papers.arxiv_2303_03439.sphereScatteredTruncated`,
  `Papers.arxiv_2303_03439.sphereScatteredSeries`,
  `Papers.arxiv_2303_03439.sphereInteriorPartialWave`,
  `Papers.arxiv_2303_03439.sphereInteriorTruncated`,
  `Papers.arxiv_2303_03439.sphereInteriorSeries`: spherical partial-wave field expansions.
- `Papers.arxiv_2303_03439.SphereTransmissionBC`,
  `Papers.arxiv_2303_03439.sphereInterfaceDet`,
  `Papers.arxiv_2303_03439.sphereMieCoeffA`,
  `Papers.arxiv_2303_03439.sphereMieCoeffB`,
  `Papers.arxiv_2303_03439.sphereTransmissionBC_iff_mieCoeff`: transmission conditions at
  `R = α` and exact Mie-type expansion coefficients `a_n, b_n`.
- `Papers.arxiv_2303_03439.sphericalHankel1_farField_isBigO`,
  `Papers.arxiv_2303_03439.sphereScatteredTruncated_farField_isBigO`,
  `Papers.arxiv_2303_03439.sphereScatteredSeries_farField_tendsto`: far-field spherical wave
  asymptotic (Equation (38)).
- `Papers.arxiv_2303_03439.sphereScatteringAmplitude`,
  `Papers.arxiv_2303_03439.sphereScatteringAmplitudeTruncated`,
  `Papers.arxiv_2303_03439.sphereBackscatteringAmplitude`,
  `Papers.arxiv_2303_03439.sphereBackscatteringAmplitude_eq`: scattering amplitude and
  backscattering simplification at `oHat = -iHat` (Equation (39)).

## Source correspondence

- `KimTsogka-2023-arXiv.tex` Appendix A, Equations (36)–(39)
  (lines 991–1045).

## Formalization Notes

- In Equation (37) (`KimTsogka-2023-arXiv.tex` line 1013), the interior field display writes
  `j_n(k_0 R)` instead of `j_n(k_1 R)` right after defining the interior wavenumber
  `k_1 = k_0 n_{rel}` (line 999); `sphereInteriorPartialWave` and `SphereTransmissionBC` use the
  interior wavenumber `k_1 = k_0 * nRel`.
-/

@[expose] public section

namespace Papers.arxiv_2303_03439

open Asymptotics Complex Filter Real Topology

/-! ### Partial-wave expansions (Equations (36)–(37)) -/

/-- The `n`-th spherical partial wave `(2n + 1) i^n j_n(k₀ R) P_n(î · ô)` in Bauer's plane-wave
expansion of the incident wave `U_i` propagating in direction `iHat`. -/
noncomputable def sphereIncidentPartialWave (k₀ R : ℝ) (iHat oHat : Space3) (n : ℕ) : ℂ :=
  (2 * (n : ℂ) + 1) * Complex.I ^ n * Complex.sphericalBesselJ n ((k₀ * R : ℝ) : ℂ) *
    (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)

theorem sphereIncidentPartialWave_def (k₀ R : ℝ) (iHat oHat : Space3) (n : ℕ) :
    sphereIncidentPartialWave k₀ R iHat oHat n =
      (2 * (n : ℂ) + 1) * Complex.I ^ n * Complex.sphericalBesselJ n ((k₀ * R : ℝ) : ℂ) *
        (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ) := rfl

/-- The `n`-th exterior scattered partial wave `a_n h_n^{(1)}(k₀ R) P_n(î · ô)` in
Equation (36). -/
noncomputable def sphereScatteredPartialWave (a : ℕ → ℂ) (k₀ R : ℝ) (iHat oHat : Space3)
    (n : ℕ) : ℂ :=
  a n * Complex.sphericalHankel1 n ((k₀ * R : ℝ) : ℂ) *
    (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)

theorem sphereScatteredPartialWave_def (a : ℕ → ℂ) (k₀ R : ℝ) (iHat oHat : Space3) (n : ℕ) :
    sphereScatteredPartialWave a k₀ R iHat oHat n =
      a n * Complex.sphericalHankel1 n ((k₀ * R : ℝ) : ℂ) *
        (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ) := rfl

/-- Truncated exterior scattered field `∑_{n=0}^N a_n h_n^{(1)}(k₀ R) P_n(î · ô)` (used with
`N = 32` in Appendix A, ). -/
noncomputable def sphereScatteredTruncated (N : ℕ) (a : ℕ → ℂ) (k₀ R : ℝ)
    (iHat oHat : Space3) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), sphereScatteredPartialWave a k₀ R iHat oHat n

theorem sphereScatteredTruncated_def (N : ℕ) (a : ℕ → ℂ) (k₀ R : ℝ) (iHat oHat : Space3) :
    sphereScatteredTruncated N a k₀ R iHat oHat =
      ∑ n ∈ Finset.range (N + 1), sphereScatteredPartialWave a k₀ R iHat oHat n := rfl

/-- Infinite partial-wave series `U_s(R, ô) = ∑_{n=0}^∞ a_n h_n^{(1)}(k₀ R) P_n(î · ô)` in
Equation (36). -/
noncomputable def sphereScatteredSeries (a : ℕ → ℂ) (k₀ R : ℝ) (iHat oHat : Space3) : ℂ :=
  ∑' n : ℕ, sphereScatteredPartialWave a k₀ R iHat oHat n

theorem sphereScatteredSeries_def (a : ℕ → ℂ) (k₀ R : ℝ) (iHat oHat : Space3) :
    sphereScatteredSeries a k₀ R iHat oHat =
      ∑' n : ℕ, sphereScatteredPartialWave a k₀ R iHat oHat n := rfl

/-- The `n`-th interior partial wave `b_n j_n(k₁ R) P_n(î · ô)` with interior wavenumber
`k₁ = k₀ nRel` (Equation (37), ). -/
noncomputable def sphereInteriorPartialWave (b : ℕ → ℂ) (k₀ nRel R : ℝ) (iHat oHat : Space3)
    (n : ℕ) : ℂ :=
  b n * Complex.sphericalBesselJ n ((k₀ * nRel * R : ℝ) : ℂ) *
    (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)

theorem sphereInteriorPartialWave_def (b : ℕ → ℂ) (k₀ nRel R : ℝ) (iHat oHat : Space3)
    (n : ℕ) :
    sphereInteriorPartialWave b k₀ nRel R iHat oHat n =
      b n * Complex.sphericalBesselJ n ((k₀ * nRel * R : ℝ) : ℂ) *
        (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ) := rfl

/-- Truncated interior field `∑_{n=0}^N b_n j_n(k₁ R) P_n(î · ô)`. -/
noncomputable def sphereInteriorTruncated (N : ℕ) (b : ℕ → ℂ) (k₀ nRel R : ℝ)
    (iHat oHat : Space3) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), sphereInteriorPartialWave b k₀ nRel R iHat oHat n

theorem sphereInteriorTruncated_def (N : ℕ) (b : ℕ → ℂ) (k₀ nRel R : ℝ)
    (iHat oHat : Space3) :
    sphereInteriorTruncated N b k₀ nRel R iHat oHat =
      ∑ n ∈ Finset.range (N + 1), sphereInteriorPartialWave b k₀ nRel R iHat oHat n := rfl

/-- Infinite interior partial-wave series `U_{int}(R, ô) = ∑_{n=0}^∞ b_n j_n(k₁ R) P_n(î · ô)`
with interior wavenumber `k₁ = k₀ nRel` (Equation (37), ). -/
noncomputable def sphereInteriorSeries (b : ℕ → ℂ) (k₀ nRel R : ℝ)
    (iHat oHat : Space3) : ℂ :=
  ∑' n : ℕ, sphereInteriorPartialWave b k₀ nRel R iHat oHat n

theorem sphereInteriorSeries_def (b : ℕ → ℂ) (k₀ nRel R : ℝ) (iHat oHat : Space3) :
    sphereInteriorSeries b k₀ nRel R iHat oHat =
      ∑' n : ℕ, sphereInteriorPartialWave b k₀ nRel R iHat oHat n := rfl

/-! ### Radial derivatives and interface transmission boundary conditions -/

private lemma hasDerivAt_ofReal_mul (k α : ℝ) :
    HasDerivAt (fun R : ℝ ↦ ((k * R : ℝ) : ℂ)) (k : ℂ) α := by
  have h0 : HasDerivAt (fun R : ℝ ↦ (R : ℂ)) 1 α :=
    (Complex.ofRealCLM.hasDerivAt (x := α)).congr_of_eventuallyEq
      (Eventually.of_forall Complex.ofRealCLM_apply)
  exact (h0.const_mul (k : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun R ↦ by push_cast; ring) |>.congr_deriv (mul_one _)

/-- Radial derivative of `R ↦ j_n(k R)` at `R = α`. -/
theorem hasDerivAt_radial_sphericalBesselJ (n : ℕ) (k α : ℝ) :
    HasDerivAt (fun R : ℝ ↦ Complex.sphericalBesselJ n ((k * R : ℝ) : ℂ))
      ((k : ℂ) * deriv (Complex.sphericalBesselJ n) ((k * α : ℝ) : ℂ)) α := by
  have hd := (Complex.differentiable_sphericalBesselJ n ((k * α : ℝ) : ℂ)).hasDerivAt
  simpa [Function.comp_def, mul_comm] using hd.comp α (hasDerivAt_ofReal_mul k α)

/-- Radial derivative of `R ↦ h_n^{(1)}(k R)` at `R = α` for `k * α ≠ 0`. -/
theorem hasDerivAt_radial_sphericalHankel1 (n : ℕ) {k α : ℝ} (hkα : k * α ≠ 0) :
    HasDerivAt (fun R : ℝ ↦ Complex.sphericalHankel1 n ((k * R : ℝ) : ℂ))
      ((k : ℂ) * deriv (Complex.sphericalHankel1 n) ((k * α : ℝ) : ℂ)) α := by
  have hz : ((k * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkα
  have hd : HasDerivAt (Complex.sphericalHankel1 n)
      (deriv (Complex.sphericalHankel1 n) ((k * α : ℝ) : ℂ)) ((k * α : ℝ) : ℂ) := by
    rw [Complex.deriv_sphericalHankel1 n hz]
    exact Complex.hasDerivAt_sphericalHankel1 n hz
  simpa [Function.comp_def, mul_comm] using hd.comp α (hasDerivAt_ofReal_mul k α)

/-- Transmission boundary conditions `U_i + U_s = U_int` and `∂_r U_i + ∂_r U_s = ∂_r U_int` at
radius `R = α` for partial-wave mode `n`, with exterior wavenumber `k₀` and interior wavenumber
`k₁ = k₀ * nRel`. -/
def SphereTransmissionBC (k₀ nRel α : ℝ) (a b : ℕ → ℂ) (n : ℕ) : Prop :=
  (2 * (n : ℂ) + 1) * Complex.I ^ n * Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) +
    a n * Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ) =
    b n * Complex.sphericalBesselJ n ((k₀ * nRel * α : ℝ) : ℂ) ∧
  (2 * (n : ℂ) + 1) * Complex.I ^ n * (k₀ : ℂ) *
    deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ) +
    a n * (k₀ : ℂ) * deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ) =
    b n * ((k₀ * nRel : ℝ) : ℂ) *
      deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ)

theorem sphereTransmissionBC_iff (k₀ nRel α : ℝ) (a b : ℕ → ℂ) (n : ℕ) :
    SphereTransmissionBC k₀ nRel α a b n ↔
      ((2 * (n : ℂ) + 1) * Complex.I ^ n * Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) +
          a n * Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ) =
        b n * Complex.sphericalBesselJ n ((k₀ * nRel * α : ℝ) : ℂ) ∧
      (2 * (n : ℂ) + 1) * Complex.I ^ n * (k₀ : ℂ) *
          deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ) +
        a n * (k₀ : ℂ) * deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ) =
        b n * ((k₀ * nRel : ℝ) : ℂ) *
          deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ)) := Iff.rfl

/-- Connection between `SphereTransmissionBC` and equality of the `n`-th partial-wave fields and
their radial `R`-derivatives at `R = α`. -/
theorem sphereTransmissionBC_iff_radialFieldBC {k₀ nRel α : ℝ} (hkα : k₀ * α ≠ 0)
    (a b : ℕ → ℂ) {iHat oHat : Space3} {n : ℕ}
    (hP : (Polynomial.legendre n).eval (inner ℝ iHat oHat) ≠ 0) :
    SphereTransmissionBC k₀ nRel α a b n ↔
      (sphereIncidentPartialWave k₀ α iHat oHat n +
          sphereScatteredPartialWave a k₀ α iHat oHat n =
        sphereInteriorPartialWave b k₀ nRel α iHat oHat n ∧
      deriv (fun R : ℝ ↦ sphereIncidentPartialWave k₀ R iHat oHat n +
          sphereScatteredPartialWave a k₀ R iHat oHat n) α =
        deriv (fun R : ℝ ↦ sphereInteriorPartialWave b k₀ nRel R iHat oHat n) α) := by
  set P : ℂ := (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)
  have hP_ne : P ≠ 0 := Complex.ofReal_ne_zero.mpr hP
  have hd_inc : HasDerivAt (fun R : ℝ ↦ sphereIncidentPartialWave k₀ R iHat oHat n)
      ((2 * (n : ℂ) + 1) * Complex.I ^ n *
        ((k₀ : ℂ) * deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)) * P) α :=
    ((hasDerivAt_radial_sphericalBesselJ n k₀ α).const_mul
      ((2 * (n : ℂ) + 1) * Complex.I ^ n)).mul_const P
  have hd_scat : HasDerivAt (fun R : ℝ ↦ sphereScatteredPartialWave a k₀ R iHat oHat n)
      (a n * ((k₀ : ℂ) * deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ)) * P) α :=
    ((hasDerivAt_radial_sphericalHankel1 n hkα).const_mul (a n)).mul_const P
  have hd_int : HasDerivAt (fun R : ℝ ↦ sphereInteriorPartialWave b k₀ nRel R iHat oHat n)
      (b n * (((k₀ * nRel : ℝ) : ℂ) *
        deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ)) * P) α :=
    ((hasDerivAt_radial_sphericalBesselJ n (k₀ * nRel) α).const_mul (b n)).mul_const P
  have hd_sum : deriv (fun R : ℝ ↦ sphereIncidentPartialWave k₀ R iHat oHat n +
      sphereScatteredPartialWave a k₀ R iHat oHat n) α =
      (2 * (n : ℂ) + 1) * Complex.I ^ n *
        ((k₀ : ℂ) * deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)) * P +
      a n * ((k₀ : ℂ) * deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ)) * P :=
    (hd_inc.add hd_scat).deriv
  rw [sphereTransmissionBC_iff, hd_sum, hd_int.deriv]
  simp only [sphereIncidentPartialWave_def, sphereScatteredPartialWave_def,
    sphereInteriorPartialWave_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · calc _ = ((2 * (n : ℂ) + 1) * Complex.I ^ n *
            Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) +
            a n * Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ)) * P := by ring
        _ = b n * Complex.sphericalBesselJ n ((k₀ * nRel * α : ℝ) : ℂ) * P := by rw [h1]
    · calc _ = ((2 * (n : ℂ) + 1) * Complex.I ^ n * (k₀ : ℂ) *
            deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ) +
            a n * (k₀ : ℂ) * deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ)) * P := by
              ring
        _ = b n * ((k₀ * nRel : ℝ) : ℂ) *
            deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ) * P := by rw [h2]
        _ = _ := by ring
  · rintro ⟨h1, h2⟩
    refine ⟨mul_right_cancel₀ hP_ne ?_, mul_right_cancel₀ hP_ne ?_⟩
    · linear_combination h1
    · linear_combination h2

/-- Interface transmission determinant
`Δ_n = k₀ j_n(k₁ α) (h_n^{(1)})'(k₀ α) - k₁ h_n^{(1)}(k₀ α) j_n'(k₁ α)` for `k₁ = k₀ nRel`. -/
noncomputable def sphereInterfaceDet (k₀ nRel α : ℝ) (n : ℕ) : ℂ :=
  (k₀ : ℂ) * Complex.sphericalBesselJ n ((k₀ * nRel * α : ℝ) : ℂ) *
    deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ) -
  ((k₀ * nRel : ℝ) : ℂ) * Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ) *
    deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ)

theorem sphereInterfaceDet_def (k₀ nRel α : ℝ) (n : ℕ) :
    sphereInterfaceDet k₀ nRel α n =
      (k₀ : ℂ) * Complex.sphericalBesselJ n ((k₀ * nRel * α : ℝ) : ℂ) *
        deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ) -
      ((k₀ * nRel : ℝ) : ℂ) * Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ) *
        deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ) := rfl

/-- Closed-form exterior Mie-type scattering coefficient `a_n` determined by the interface
transmission conditions at `R = α`. -/
noncomputable def sphereMieCoeffA (k₀ nRel α : ℝ) (n : ℕ) : ℂ :=
  (2 * (n : ℂ) + 1) * Complex.I ^ n *
    (((k₀ * nRel : ℝ) : ℂ) * Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) *
        deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ) -
      (k₀ : ℂ) * Complex.sphericalBesselJ n ((k₀ * nRel * α : ℝ) : ℂ) *
        deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)) /
    sphereInterfaceDet k₀ nRel α n

theorem sphereMieCoeffA_def (k₀ nRel α : ℝ) (n : ℕ) :
    sphereMieCoeffA k₀ nRel α n =
      (2 * (n : ℂ) + 1) * Complex.I ^ n *
        (((k₀ * nRel : ℝ) : ℂ) * Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) *
            deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ) -
          (k₀ : ℂ) * Complex.sphericalBesselJ n ((k₀ * nRel * α : ℝ) : ℂ) *
            deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)) /
        sphereInterfaceDet k₀ nRel α n := rfl

/-- Closed-form interior Mie-type expansion coefficient `b_n` determined by the interface
transmission conditions at `R = α`. -/
noncomputable def sphereMieCoeffB (k₀ nRel α : ℝ) (n : ℕ) : ℂ :=
  (2 * (n : ℂ) + 1) * Complex.I ^ n * (k₀ : ℂ) *
    (Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) *
        deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ) -
      Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ) *
        deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)) /
    sphereInterfaceDet k₀ nRel α n

theorem sphereMieCoeffB_def (k₀ nRel α : ℝ) (n : ℕ) :
    sphereMieCoeffB k₀ nRel α n =
      (2 * (n : ℂ) + 1) * Complex.I ^ n * (k₀ : ℂ) *
        (Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) *
            deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ) -
          Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ) *
            deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)) /
        sphereInterfaceDet k₀ nRel α n := rfl

/-- Wronskian simplification of `sphereMieCoeffB`: when `k₀ * α ≠ 0`, the numerator simplifies via
`W(j_n, h_n^{(1)})(k₀ α) = i / (k₀ α)^2`. -/
theorem sphereMieCoeffB_eq_wronskian {k₀ nRel α : ℝ} (hkα : k₀ * α ≠ 0) (n : ℕ) :
    sphereMieCoeffB k₀ nRel α n =
      (2 * (n : ℂ) + 1) * Complex.I ^ (n + 1) * (k₀ : ℂ) /
        (((k₀ * α : ℝ) : ℂ) ^ 2 * sphereInterfaceDet k₀ nRel α n) := by
  have hz : ((k₀ * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkα
  have hw := Complex.sphericalWronskian_eq n hz
  rw [Complex.sphericalWronskian_def] at hw
  rw [sphereMieCoeffB_def, hw, pow_succ]
  field_simp [hz]
  ring

/-- Unique solvability of the spherical transmission boundary conditions in terms of the Mie-type
coefficients `sphereMieCoeffA` and `sphereMieCoeffB` whenever `sphereInterfaceDet ≠ 0`. -/
theorem sphereTransmissionBC_iff_mieCoeff {k₀ nRel α : ℝ} {a b : ℕ → ℂ} {n : ℕ}
    (hdet : sphereInterfaceDet k₀ nRel α n ≠ 0) :
    SphereTransmissionBC k₀ nRel α a b n ↔
      a n = sphereMieCoeffA k₀ nRel α n ∧ b n = sphereMieCoeffB k₀ nRel α n := by
  rw [sphereTransmissionBC_iff, sphereMieCoeffA_def, sphereMieCoeffB_def]
  set c : ℂ := (2 * (n : ℂ) + 1) * Complex.I ^ n
  set j₀ : ℂ := Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ)
  set j₀' : ℂ := deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)
  set h₀ : ℂ := Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ)
  set h₀' : ℂ := deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ)
  set j₁ : ℂ := Complex.sphericalBesselJ n ((k₀ * nRel * α : ℝ) : ℂ)
  set j₁' : ℂ := deriv (Complex.sphericalBesselJ n) ((k₀ * nRel * α : ℝ) : ℂ)
  set k₁ : ℂ := ((k₀ * nRel : ℝ) : ℂ)
  have hdet_eq : sphereInterfaceDet k₀ nRel α n = (k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁' := rfl
  rw [hdet_eq] at hdet ⊢
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hdet]
      linear_combination j₁ * h2 - k₁ * j₁' * h1
    · rw [eq_div_iff hdet]
      linear_combination h₀ * h2 - (k₀ : ℂ) * h₀' * h1
  · rintro ⟨ha, hb⟩
    refine ⟨mul_left_cancel₀ hdet ?_, mul_left_cancel₀ hdet ?_⟩
    · calc ((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * (c * j₀ + a n * h₀)
          = ((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * (c * j₀) +
              (((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * a n) * h₀ := by ring
        _ = ((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * (c * j₀) +
              (c * (k₁ * j₀ * j₁' - (k₀ : ℂ) * j₁ * j₀')) * h₀ := by
            rw [ha, mul_div_cancel₀ _ hdet]
        _ = (c * (k₀ : ℂ) * (j₀ * h₀' - h₀ * j₀')) * j₁ := by ring
        _ = (((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * b n) * j₁ := by
            rw [hb, mul_div_cancel₀ _ hdet]
        _ = ((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * (b n * j₁) := by ring
    · calc ((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * (c * (k₀ : ℂ) * j₀' + a n * (k₀ : ℂ) * h₀')
          = ((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * (c * (k₀ : ℂ) * j₀') +
              (((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * a n) * ((k₀ : ℂ) * h₀') := by ring
        _ = ((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * (c * (k₀ : ℂ) * j₀') +
              (c * (k₁ * j₀ * j₁' - (k₀ : ℂ) * j₁ * j₀')) * ((k₀ : ℂ) * h₀') := by
            rw [ha, mul_div_cancel₀ _ hdet]
        _ = (c * (k₀ : ℂ) * (j₀ * h₀' - h₀ * j₀')) * (k₁ * j₁') := by ring
        _ = (((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * b n) * (k₁ * j₁') := by
            rw [hb, mul_div_cancel₀ _ hdet]
        _ = ((k₀ : ℂ) * j₁ * h₀' - k₁ * h₀ * j₁') * (b n * k₁ * j₁') := by ring

/-- Non-vacuity and transparent-medium check (`nRel = 1`): when the sphere has the same refractive
index as the exterior (`nRel = 1`) and `k₀ * α ≠ 0`, the interface determinant is nonzero,
`a_n = 0`, and `b_n = (2n + 1) i^n`. -/
theorem sphereMieCoeff_transparent {k₀ α : ℝ} (hkα : k₀ * α ≠ 0) (n : ℕ) :
    sphereInterfaceDet k₀ 1 α n ≠ 0 ∧
      sphereMieCoeffA k₀ 1 α n = 0 ∧
      sphereMieCoeffB k₀ 1 α n = (2 * (n : ℂ) + 1) * Complex.I ^ n := by
  have hk₀ : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hkα)
  have hz : ((k₀ * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkα
  have hw := Complex.sphericalWronskian_eq n hz
  rw [Complex.sphericalWronskian_def] at hw
  have hdet : sphereInterfaceDet k₀ 1 α n = (k₀ : ℂ) * (Complex.I / ((k₀ * α : ℝ) : ℂ) ^ 2) := by
    rw [sphereInterfaceDet_def, mul_one, ← hw]
    ring
  have hdet_ne : sphereInterfaceDet k₀ 1 α n ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hk₀ (div_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hz))
  refine ⟨hdet_ne, ?_, ?_⟩
  · rw [sphereMieCoeffA_def, mul_one, sub_self, mul_zero, zero_div]
  · rw [sphereMieCoeffB_def, hdet, hw]
    field_simp [hk₀, hz, Complex.I_ne_zero]

/-! ### Far-field asymptotic of `h_n^{(1)}` and `U_s` (Equation (38)) -/

private lemma neg_I_pow_succ_eq_I_zpow (n : ℕ) :
    (-Complex.I) ^ (n + 1) = Complex.I ^ (-(n : ℤ) - 1) := by
  have hinv : -Complex.I = Complex.I⁻¹ :=
    mul_left_cancel₀ Complex.I_ne_zero (by
      rw [mul_inv_cancel₀ Complex.I_ne_zero]
      linear_combination -Complex.I_sq)
  have hexp : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
  rw [hinv, hexp, zpow_neg, zpow_natCast, inv_pow]

private noncomputable def hankelTailBound (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (Complex.hankelCoeff n (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)

/-- Far-field asymptotic `h_n^{(1)}(R) ~ i^{-n-1} R^{-1} e^{i R}` as `R → ∞`, quantified as
`R e^{-i R} h_n^{(1)}(R) - i^{-n-1} = O(R^{-1})` from `Complex.hankelPolyFactor`. -/
theorem sphericalHankel1_farField_isBigO (n : ℕ) :
    (fun R : ℝ ↦ (R : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) *
      Complex.sphericalHankel1 n (R : ℂ) - Complex.I ^ (-(n : ℤ) - 1))
      =O[Filter.atTop] (fun R : ℝ ↦ R⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (hankelTailBound n) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  have hR_pos : 0 < R := by linarith
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  rw [Complex.sphericalHankel1_eq_hankelPolyFactor_div n hR_ne, Complex.hankelPolyFactor_def,
    Finset.sum_range_succ']
  have hexp : Complex.exp (-Complex.I * (R : ℂ)) * Complex.exp (Complex.I * (R : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hlead : (R : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) *
      ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (R : ℂ)) *
        (((Complex.hankelCoeff n 0 : ℂ) / (2 : ℂ) ^ 0) * Complex.I ^ 0 *
          (R : ℂ) ^ (n - 0)) / (R : ℂ) ^ (n + 1)) =
      Complex.I ^ (-(n : ℤ) - 1) := by
    simp only [Complex.hankelCoeff_zero_right, Nat.cast_one, pow_zero, div_one, mul_one, one_mul,
      Nat.sub_zero, pow_succ' (R : ℂ) n]
    rw [← neg_I_pow_succ_eq_I_zpow]
    calc (R : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) *
          ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (R : ℂ)) * (R : ℂ) ^ n /
            ((R : ℂ) * (R : ℂ) ^ n))
        = (Complex.exp (-Complex.I * (R : ℂ)) * Complex.exp (Complex.I * (R : ℂ))) *
            (-Complex.I) ^ (n + 1) * (((R : ℂ) * (R : ℂ) ^ n) / ((R : ℂ) * (R : ℂ) ^ n)) := by
          ring
      _ = (-Complex.I) ^ (n + 1) := by
          rw [hexp, div_self (mul_ne_zero hR_ne (pow_ne_zero n hR_ne)), one_mul, mul_one]
  have hdecomp : (R : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) *
      ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (R : ℂ)) *
        ((∑ k ∈ Finset.range n,
          ((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
            (R : ℂ) ^ (n - (k + 1))) +
          ((Complex.hankelCoeff n 0 : ℂ) / (2 : ℂ) ^ 0) * Complex.I ^ 0 *
            (R : ℂ) ^ (n - 0)) / (R : ℂ) ^ (n + 1)) -
      Complex.I ^ (-(n : ℤ) - 1) =
      (-Complex.I) ^ (n + 1) * ∑ k ∈ Finset.range n,
        ((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
          ((R : ℂ) ^ (n - (k + 1)) / (R : ℂ) ^ n) := by
    have hsplit : (R : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) *
        ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (R : ℂ)) *
          ((∑ k ∈ Finset.range n,
            ((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
              (R : ℂ) ^ (n - (k + 1))) +
            ((Complex.hankelCoeff n 0 : ℂ) / (2 : ℂ) ^ 0) * Complex.I ^ 0 *
              (R : ℂ) ^ (n - 0)) / (R : ℂ) ^ (n + 1)) =
        (R : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) *
          ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (R : ℂ)) *
            (∑ k ∈ Finset.range n,
              ((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
                (R : ℂ) ^ (n - (k + 1))) / (R : ℂ) ^ (n + 1)) +
        (R : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) *
          ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (R : ℂ)) *
            (((Complex.hankelCoeff n 0 : ℂ) / (2 : ℂ) ^ 0) * Complex.I ^ 0 *
              (R : ℂ) ^ (n - 0)) / (R : ℂ) ^ (n + 1)) := by
      ring
    rw [hsplit, hlead, add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ' (R : ℂ) n]
    calc (R : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) *
          ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (R : ℂ)) *
            (((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
              (R : ℂ) ^ (n - (k + 1))) / ((R : ℂ) * (R : ℂ) ^ n))
        = (Complex.exp (-Complex.I * (R : ℂ)) * Complex.exp (Complex.I * (R : ℂ))) *
            ((-Complex.I) ^ (n + 1) *
              (((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
                ((R : ℂ) ^ (n - (k + 1)) / (R : ℂ) ^ n))) * ((R : ℂ) / (R : ℂ)) := by
          ring
      _ = (-Complex.I) ^ (n + 1) *
            (((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
              ((R : ℂ) ^ (n - (k + 1)) / (R : ℂ) ^ n)) := by
          rw [hexp, div_self hR_ne, one_mul, mul_one]
  rw [hdecomp, norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul]
  calc ‖∑ k ∈ Finset.range n,
        ((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
          ((R : ℂ) ^ (n - (k + 1)) / (R : ℂ) ^ n)‖
      ≤ ∑ k ∈ Finset.range n,
          ‖((Complex.hankelCoeff n (k + 1) : ℂ) / (2 : ℂ) ^ (k + 1)) * Complex.I ^ (k + 1) *
            ((R : ℂ) ^ (n - (k + 1)) / (R : ℂ) ^ n)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n,
          ((Complex.hankelCoeff n (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1)) * ‖R⁻¹‖ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp hk
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat,
          norm_pow, norm_I, one_pow, mul_one, norm_div, norm_pow, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
        have hpow_div : R ^ (n - (k + 1)) / R ^ n = (R ^ (k + 1))⁻¹ := by
          have hpow : R ^ n = R ^ (n - (k + 1)) * R ^ (k + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          field_simp [hR_pos.ne']
        have hinv_le : (R ^ (k + 1))⁻¹ ≤ ‖R⁻¹‖ := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
          exact inv_anti₀ hR_pos (le_self_pow₀ hR (by omega : k + 1 ≠ 0))
        rw [hpow_div]
        exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = hankelTailBound n * ‖R⁻¹‖ := by
        rw [← Finset.sum_mul, hankelTailBound]

/-- Wavenumber-scaled far-field asymptotic for `h_n^{(1)}(k₀ R)` with `k₀ > 0`. -/
theorem sphericalHankel1_scaled_farField_isBigO (n : ℕ) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    (fun R : ℝ ↦ (R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
      Complex.sphericalHankel1 n ((k₀ * R : ℝ) : ℂ) -
      (1 / (k₀ : ℂ)) * Complex.I ^ (-(n : ℤ) - 1))
      =O[Filter.atTop] (fun R : ℝ ↦ R⁻¹) := by
  have htend : Tendsto (fun R : ℝ ↦ k₀ * R) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hk₀ Filter.tendsto_id
  have hcomp := ((sphericalHankel1_farField_isBigO n).comp_tendsto htend).const_mul_left
    (1 / (k₀ : ℂ))
  have hk₀_ne : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀.ne'
  have hscale : (fun R : ℝ ↦ (k₀ * R)⁻¹) =O[Filter.atTop] (fun R : ℝ ↦ R⁻¹) :=
    (Asymptotics.isBigO_const_mul_self k₀⁻¹ (fun R : ℝ ↦ R⁻¹) Filter.atTop).congr'
      (Eventually.of_forall fun R ↦ by dsimp only; rw [mul_inv_rev, mul_comm R⁻¹ k₀⁻¹])
      EventuallyEq.rfl
  refine (hcomp.congr' ?_ EventuallyEq.rfl).trans hscale
  filter_upwards with R
  simp only [Function.comp_def, Complex.ofReal_mul]
  field_simp [hk₀_ne]

/-! ### Scattering amplitude and far-field expansion (Equation (38)) -/

/-- Truncated spherical scattering amplitude
`f_N(ô, î) = (1 / k₀) ∑_{n=0}^N a_n i^{-n-1} P_n(î · ô)` (Equation (38), ). -/
noncomputable def sphereScatteringAmplitudeTruncated (N : ℕ) (a : ℕ → ℂ) (k₀ : ℝ)
    (oHat iHat : Space3) : ℂ :=
  (1 / (k₀ : ℂ)) * ∑ n ∈ Finset.range (N + 1),
    a n * Complex.I ^ (-(n : ℤ) - 1) *
      (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)

theorem sphereScatteringAmplitudeTruncated_def (N : ℕ) (a : ℕ → ℂ) (k₀ : ℝ)
    (oHat iHat : Space3) :
    sphereScatteringAmplitudeTruncated N a k₀ oHat iHat =
      (1 / (k₀ : ℂ)) * ∑ n ∈ Finset.range (N + 1),
        a n * Complex.I ^ (-(n : ℤ) - 1) *
          (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ) := rfl

/-- Spherical scattering amplitude
`f(ô, î) = (1 / k₀) ∑_{n=0}^∞ a_n i^{-n-1} P_n(î · ô)` (Equation (38), ). -/
noncomputable def sphereScatteringAmplitude (a : ℕ → ℂ) (k₀ : ℝ) (oHat iHat : Space3) : ℂ :=
  (1 / (k₀ : ℂ)) * ∑' n : ℕ,
    a n * Complex.I ^ (-(n : ℤ) - 1) *
      (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)

theorem sphereScatteringAmplitude_def (a : ℕ → ℂ) (k₀ : ℝ) (oHat iHat : Space3) :
    sphereScatteringAmplitude a k₀ oHat iHat =
      (1 / (k₀ : ℂ)) * ∑' n : ℕ,
        a n * Complex.I ^ (-(n : ℤ) - 1) *
          (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ) := rfl

/-- Equation (38) for the truncated exterior scattered field:
`R e^{-i k₀ R} U_{s,N}(R, ô) - f_N(ô, î) = O(R^{-1})` as `R → ∞`. -/
theorem sphereScatteredTruncated_farField_isBigO (N : ℕ) (a : ℕ → ℂ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (iHat oHat : Space3) :
    (fun R : ℝ ↦ (R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
      sphereScatteredTruncated N a k₀ R iHat oHat -
      sphereScatteringAmplitudeTruncated N a k₀ oHat iHat)
      =O[Filter.atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hsum : ∀ s : Finset ℕ, (fun R : ℝ ↦ ∑ n ∈ s,
      a n * (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ) *
        ((R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
          Complex.sphericalHankel1 n ((k₀ * R : ℝ) : ℂ) -
          (1 / (k₀ : ℂ)) * Complex.I ^ (-(n : ℤ) - 1)))
      =O[Filter.atTop] (fun R : ℝ ↦ R⁻¹) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (Asymptotics.isBigO_zero (fun R : ℝ ↦ R⁻¹) Filter.atTop :
        (fun _ : ℝ ↦ (0 : ℂ)) =O[Filter.atTop] (fun R : ℝ ↦ R⁻¹))
    | @insert k s' hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact (((sphericalHankel1_scaled_farField_isBigO k hk₀).const_mul_left
        (a k * (((Polynomial.legendre k).eval (inner ℝ iHat oHat) : ℝ) : ℂ)))).add ih
  refine (hsum (Finset.range (N + 1))).congr' ?_ EventuallyEq.rfl
  filter_upwards with R
  rw [sphereScatteredTruncated_def, sphereScatteringAmplitudeTruncated_def, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sphereScatteredPartialWave_def]
  ring

/-- Equation (38) for the convergent infinite partial-wave series: under a summable far-field
majorant `M`, `R e^{-i k₀ R} U_s(R, ô) → f(ô, î)` as `R → ∞`. -/
theorem sphereScatteredSeries_farField_tendsto (a : ℕ → ℂ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (iHat oHat : Space3) {M : ℕ → ℝ} (hM : Summable M)
    (hdom : ∀ᶠ R : ℝ in Filter.atTop, ∀ n : ℕ,
      ‖(R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
        sphereScatteredPartialWave a k₀ R iHat oHat n‖ ≤ M n) :
    Tendsto (fun R : ℝ ↦ (R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
      sphereScatteredSeries a k₀ R iHat oHat)
      Filter.atTop (nhds (sphereScatteringAmplitude a k₀ oHat iHat)) := by
  have hterm : ∀ n : ℕ, Tendsto
      (fun R : ℝ ↦ (R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
        sphereScatteredPartialWave a k₀ R iHat oHat n)
      Filter.atTop
      (nhds ((1 / (k₀ : ℂ)) * (a n * Complex.I ^ (-(n : ℤ) - 1) *
        (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)))) := by
    intro n
    have ho : (fun R : ℝ ↦ (R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
        sphereScatteredPartialWave a k₀ R iHat oHat n -
        (1 / (k₀ : ℂ)) * (a n * Complex.I ^ (-(n : ℤ) - 1) *
          (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)))
        =O[Filter.atTop] (fun R : ℝ ↦ R⁻¹) := by
      refine ((sphericalHankel1_scaled_farField_isBigO n hk₀).const_mul_left
        (a n * (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ))).congr' ?_
          EventuallyEq.rfl
      filter_upwards with R
      rw [sphereScatteredPartialWave_def]
      ring
    have ht0 : Tendsto (fun R : ℝ ↦ (R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
        sphereScatteredPartialWave a k₀ R iHat oHat n -
        (1 / (k₀ : ℂ)) * (a n * Complex.I ^ (-(n : ℤ) - 1) *
          (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)))
        Filter.atTop (nhds 0) :=
      ho.trans_tendsto tendsto_inv_atTop_zero
    simpa using ht0.add_const ((1 / (k₀ : ℂ)) * (a n * Complex.I ^ (-(n : ℤ) - 1) *
      (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ)))
  have htsum := tendsto_tsum_of_dominated_convergence hM hterm hdom
  have hlim_eq : (∑' n : ℕ, (1 / (k₀ : ℂ)) * (a n * Complex.I ^ (-(n : ℤ) - 1) *
      (((Polynomial.legendre n).eval (inner ℝ iHat oHat) : ℝ) : ℂ))) =
      sphereScatteringAmplitude a k₀ oHat iHat := by
    rw [sphereScatteringAmplitude_def, ← tsum_mul_left]
  rw [hlim_eq] at htsum
  refine htsum.congr fun R ↦ ?_
  rw [sphereScatteredSeries_def, ← tsum_mul_left]

/-! ### Backscattering amplitude and radar cross-section (Equation (39)) -/

/-- Truncated monostatic backscattering amplitude `f_N(-î, î)`. -/
noncomputable def sphereBackscatteringAmplitudeTruncated (N : ℕ) (a : ℕ → ℂ) (k₀ : ℝ)
    (iHat : Space3) : ℂ :=
  sphereScatteringAmplitudeTruncated N a k₀ (-iHat) iHat

theorem sphereBackscatteringAmplitudeTruncated_def (N : ℕ) (a : ℕ → ℂ) (k₀ : ℝ)
    (iHat : Space3) :
    sphereBackscatteringAmplitudeTruncated N a k₀ iHat =
      sphereScatteringAmplitudeTruncated N a k₀ (-iHat) iHat := rfl

/-- Monostatic backscattering amplitude `f(-î, î)` (Equation (39), ). -/
noncomputable def sphereBackscatteringAmplitude (a : ℕ → ℂ) (k₀ : ℝ) (iHat : Space3) : ℂ :=
  sphereScatteringAmplitude a k₀ (-iHat) iHat

theorem sphereBackscatteringAmplitude_def (a : ℕ → ℂ) (k₀ : ℝ) (iHat : Space3) :
    sphereBackscatteringAmplitude a k₀ iHat =
      sphereScatteringAmplitude a k₀ (-iHat) iHat := rfl

private lemma inner_self_neg_of_norm_eq_one {iHat : Space3} (hi : ‖iHat‖ = 1) :
    inner ℝ iHat (-iHat) = -1 := by
  rw [inner_neg_right, real_inner_self_eq_norm_sq, hi, one_pow]

/-- Equation (39) for the truncated backscattering amplitude: for a unit incident direction
`‖iHat‖ = 1`, `P_n(î · (-î)) = P_n(-1) = (-1)^n` gives
`f_N(-î, î) = (1 / k₀) ∑_{n=0}^N (-1)^n i^{-n-1} a_n`. -/
theorem sphereBackscatteringAmplitudeTruncated_eq (N : ℕ) (a : ℕ → ℂ) (k₀ : ℝ)
    {iHat : Space3} (hi : ‖iHat‖ = 1) :
    sphereBackscatteringAmplitudeTruncated N a k₀ iHat =
      (1 / (k₀ : ℂ)) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * Complex.I ^ (-(n : ℤ) - 1) * a n := by
  rw [sphereBackscatteringAmplitudeTruncated_def, sphereScatteringAmplitudeTruncated_def,
    inner_self_neg_of_norm_eq_one hi]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.legendre_eval_neg_one n]
  push_cast
  ring

/-- Equation (39): for a unit incident direction `‖iHat‖ = 1`, `P_n(î · (-î)) = P_n(-1) = (-1)^n`
gives `f(-î, î) = (1 / k₀) ∑_{n=0}^∞ (-1)^n i^{-n-1} a_n`. -/
theorem sphereBackscatteringAmplitude_eq (a : ℕ → ℂ) (k₀ : ℝ) {iHat : Space3}
    (hi : ‖iHat‖ = 1) :
    sphereBackscatteringAmplitude a k₀ iHat =
      (1 / (k₀ : ℂ)) * ∑' n : ℕ, (-1 : ℂ) ^ n * Complex.I ^ (-(n : ℤ) - 1) * a n := by
  rw [sphereBackscatteringAmplitude_def, sphereScatteringAmplitude_def,
    inner_self_neg_of_norm_eq_one hi]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Polynomial.legendre_eval_neg_one n]
  push_cast
  ring

/-- Monostatic radar cross-section `σ_RCS(ω) = 4π |f(-î, î; ω)|^2` evaluated on the spherical
backscattering amplitude. -/
theorem sphereBackscattering_radarCrossSection_eq (a : ℝ → ℕ → ℂ) (c : ℝ)
    {iHat : Space3} (hi : ‖iHat‖ = 1) (ω : ℝ) :
    radarCrossSection (fun ω' ↦ sphereBackscatteringAmplitude (a ω') (ω' / c) iHat) ω =
      4 * Real.pi * Complex.normSq
        ((1 / ((ω / c : ℝ) : ℂ)) *
          ∑' n : ℕ, (-1 : ℂ) ^ n * Complex.I ^ (-(n : ℤ) - 1) * a ω n) := by
  rw [radarCrossSection_def, sphereBackscatteringAmplitude_eq _ _ hi]

/-- Non-vacuity witness for `sphereScatteredSeries_farField_tendsto`: a nonzero `n = 0`
monopole partial wave `a n = if n = 0 then a₀ else 0` satisfies the summable majorant hypothesis
and converges in the far-field to `(1 / k₀) a₀ i^{-1}`. -/
theorem sphereScatteredSeries_farField_tendsto_monopole (a₀ : ℂ) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (iHat oHat : Space3) :
    Tendsto (fun R : ℝ ↦ (R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
      sphereScatteredSeries (fun n ↦ if n = 0 then a₀ else 0) k₀ R iHat oHat)
      Filter.atTop
      (nhds (sphereScatteringAmplitude (fun n ↦ if n = 0 then a₀ else 0) k₀ oHat iHat)) := by
  let a : ℕ → ℂ := fun n ↦ if n = 0 then a₀ else 0
  let M : ℕ → ℝ := fun n ↦ if n = 0 then ‖a₀‖ / k₀ else 0
  have hM : Summable M := (hasSum_ite_eq 0 (‖a₀‖ / k₀)).summable
  have hdom : ∀ᶠ R : ℝ in Filter.atTop, ∀ n : ℕ,
      ‖(R : ℂ) * Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ)) *
        sphereScatteredPartialWave a k₀ R iHat oHat n‖ ≤ M n := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR n
    cases n with
    | zero =>
      have hkR_pos : 0 < k₀ * R := mul_pos hk₀ hR
      have hkR_ne : ((k₀ * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkR_pos.ne'
      have hexp1 : ‖Complex.exp (-Complex.I * ((k₀ * R : ℝ) : ℂ))‖ = 1 := by
        have h : (-Complex.I * ((k₀ * R : ℝ) : ℂ)) = Complex.I * (((-(k₀ * R) : ℝ) : ℂ)) := by
          push_cast; ring
        rw [h, Complex.norm_exp_I_mul_ofReal]
      have hexp2 : ‖Complex.exp (Complex.I * ((k₀ * R : ℝ) : ℂ))‖ = 1 :=
        Complex.norm_exp_I_mul_ofReal _
      rw [sphereScatteredPartialWave_def, Complex.sphericalHankel1_zero_eq hkR_ne,
        Polynomial.legendre_zero, Polynomial.eval_one, Complex.ofReal_one, mul_one]
      simp only [a, M, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, hexp1, hexp2, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_real,
        Real.norm_of_nonneg hkR_pos.le, mul_one]
      have hcalc : R * (‖a₀‖ * (1 / (k₀ * R))) = ‖a₀‖ / k₀ := by
        field_simp [hR.ne', hk₀.ne']
      exact hcalc.le
    | succ k =>
      simp [sphereScatteredPartialWave_def, a, M]
  exact sphereScatteredSeries_farField_tendsto a hk₀ iHat oHat hM hdom

end Papers.arxiv_2303_03439

end
