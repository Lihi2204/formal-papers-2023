module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manabendra Sharma, Gustavo S. Vicente,
   Leila L. Graef, Rudnei O. Ramos, Anzhong Wang, "Quantum geometric formulation of Brans-Dicke
   theory for Bianchi I spacetime", arXiv:2309.01080 (v1), https://arxiv.org/abs/2309.01080v1,
   DOI: https://doi.org/10.1103/PhysRevD.111.043501. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2309_01080.BianchiISpacetime
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Bianchi I Brans-Dicke Dynamics

This module formalizes Section 3.2 of Sharma, Vicente, Graef, Ramos, and Wang,
`arXiv:2309.01080v1`:

* The gauge-fixed Hamiltonian `classicalHamiltonian` obtained from `bianchiISmearedHamiltonian`
  under `N = √(p₁ p₂ p₃)`.
* General partial-derivative Poisson bracket identities (`poissonBracket_coord*_eq_fderiv`),
  Fréchet differentiability of `classicalHamiltonian`, the explicit symplectic Hamiltonian vector
  field `hamiltonianVectorField_classicalHamiltonian`, the four Poisson equations of motion
  (`c̃_I'`, `p_I'`, `φ'`, `π_φ'`), and their ODE realization along integral curves.
* Conservation of `classicalHamiltonian` and of `c̃_I * p_I` along integral curves.
* Cosmic-time (`t`) versus harmonic-time (`τ`) chain rules for `dt = √(p₁ p₂ p₃) dτ` and
  inconsistency of simultaneous `dτ = N dt` and `dt = N dτ` when `N > 0, N ≠ 1`.
* Vacuum general relativity limit `ωBD → ∞`, plus an anisotropic on-shell phase-space witness.

## Main declarations

* `Papers.arxiv_2309_01080.classicalHamiltonian`, `classicalHamiltonian_eq_smeared`,
  `classicalHamiltonian_eq_integral`
* `Papers.arxiv_2309_01080.poissonBracket_coordConn_eq_fderiv`,
  `poissonBracket_coordArea_eq_fderiv`, `poissonBracket_coordPhi_eq_fderiv`,
  `poissonBracket_coordPiPhi_eq_fderiv`
* `Papers.arxiv_2309_01080.differentiableAt_classicalHamiltonian`,
  `hamiltonianVectorField_classicalHamiltonian`
* `Papers.arxiv_2309_01080.poissonBracket_coordConn_classicalHamiltonian`,
  `poissonBracket_coordArea_classicalHamiltonian`, `poissonBracket_coordPhi_classicalHamiltonian`,
  `poissonBracket_coordPiPhi_classicalHamiltonian`
* `Papers.arxiv_2309_01080.hasDerivWithinAt_coordConn_of_integralCurve`,
  `hasDerivWithinAt_coordArea_of_integralCurve`, `hasDerivWithinAt_coordPhi_of_integralCurve`,
  `hasDerivWithinAt_coordPiPhi_of_integralCurve`
* `Papers.arxiv_2309_01080.classicalHamiltonian_eq_of_hasDerivWithinAt`,
  `coordConn_mul_coordArea_eq_of_hasDerivWithinAt`
* `Papers.arxiv_2309_01080.hasDerivWithinAt_comp_cosmicTime`,
  `hasDerivWithinAt_comp_harmonicTime`, `cosmic_harmonic_time_gauge_inconsistent_of_ne_one`
* `Papers.arxiv_2309_01080.tendsto_classicalHamiltonian_atTop`,
  `tendsto_poissonBracket_coordConn_atTop`, `tendsto_poissonBracket_coordArea_atTop`,
  `tendsto_poissonBracket_coordPhi_atTop`, `tendsto_poissonBracket_coordPiPhi_atTop`
* `Papers.arxiv_2309_01080.exists_anisotropic_onShell_phasePoint`

## Source correspondence

* `BDT_v4.tex` (`arXiv:2309.01080v1`, Sec. 3.2):
  - Eq. (`\ref{FinalHamiltonian}`) with `N = \sqrt{p_1 p_2 p_3}`: `classicalHamiltonian`,
    `classicalHamiltonian_eq_smeared`, `classicalHamiltonian_eq_integral`.
  - Eqs. (`\ref{cI_EOM}`)-(`\ref{pphi_EOM}`): `poissonBracket_*_eq_fderiv`,
    `hamiltonianVectorField_classicalHamiltonian`.
  - Eq. (`\ref{gauge}`): `hasDerivWithinAt_comp_cosmicTime`,
    `hasDerivWithinAt_comp_harmonicTime`, `cosmic_harmonic_time_gauge_inconsistent_of_ne_one`.
  - Eqs. (`\ref{cClassical}`)-(`\ref{pphidot}`): `poissonBracket_*_classicalHamiltonian`,
    `hasDerivWithinAt_*_of_integralCurve`.
  - Vacuum GR limit (`\omega \to \infty`): `tendsto_*_atTop`.

## Formalization Notes

* Equation (`\ref{gauge}`) displays `d\tau \equiv N dt = \sqrt{p_1 p_2 p_3} dt`, whereas the
  chosen lapse `N = \sqrt{p_1 p_2 p_3}` in (`\ref{FinalHamiltonian}`) and `Eq. (\ref{phi2})`
  (`dot(φ)^2 = (φ')^2 / (p_1 p_2 p_3)`) correspond to `dt = N d\tau = \sqrt{p_1 p_2 p_3} d\tau`.
  Theorem `cosmic_harmonic_time_gauge_inconsistent_of_ne_one` records that `d\tau = N dt` and
  `dt = N d\tau` are incompatible whenever `N > 0` and `N \ne 1`.
-/

public section

namespace Papers.arxiv_2309_01080

open Filter MeasureTheory TauCeti
open scoped Topology

private lemma sum_erase_eq_pair {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → ℝ) : (∑ m : Fin 3, f m) - f i = f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

private lemma toLp_eq_sum_basisFun (f : Fin 3 → ℝ) :
    WithLp.toLp 2 f = ∑ i : Fin 3, f i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_three]

/-! ### 1. Gauge-Fixed Classical Bianchi I Hamiltonian (`N = √(p₁ p₂ p₃)`) -/

/-- Classical Bianchi I Brans-Dicke Hamiltonian constraint evaluated in the harmonic-volume time
gauge `N = √(p₁ p₂ p₃)` on `BianchiIPhaseSpace`. -/
noncomputable def classicalHamiltonian (ωBD γ : ℝ) (z : BianchiIPhaseSpace) : ℝ :=
  -(1 / (γ ^ 2 * coordPhi z)) *
    ((coordConn 0 z * coordConn 1 z * coordArea 0 z * coordArea 1 z +
        coordConn 1 z * coordConn 2 z * coordArea 1 z * coordArea 2 z +
        coordConn 0 z * coordConn 2 z * coordArea 0 z * coordArea 2 z) -
      (1 / (3 + 2 * ωBD)) *
        (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
          coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z) ^ 2)

theorem classicalHamiltonian_def (ωBD γ : ℝ) (z : BianchiIPhaseSpace) :
    classicalHamiltonian ωBD γ z =
      -(1 / (γ ^ 2 * coordPhi z)) *
        ((coordConn 0 z * coordConn 1 z * coordArea 0 z * coordArea 1 z +
            coordConn 1 z * coordConn 2 z * coordArea 1 z * coordArea 2 z +
            coordConn 0 z * coordConn 2 z * coordArea 0 z * coordArea 2 z) -
          (1 / (3 + 2 * ωBD)) *
            (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
              coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z) ^ 2) := by
  rfl

/-- Under `0 < p₁ p₂ p₃`, `classicalHamiltonian` equals `bianchiISmearedHamiltonian` at
`N = √(p₁ p₂ p₃)`. -/
theorem classicalHamiltonian_eq_smeared (ωBD γ : ℝ) {z : BianchiIPhaseSpace}
    (hpPos : 0 < coordArea 0 z * coordArea 1 z * coordArea 2 z) :
    classicalHamiltonian ωBD γ z =
      bianchiISmearedHamiltonian ωBD γ
        (Real.sqrt (coordArea 0 z * coordArea 1 z * coordArea 2 z))
        (coordPhi z) (coordPiPhi z) (fun i ↦ coordConn i z) (fun i ↦ coordArea i z) := by
  rw [classicalHamiltonian_def, bianchiISmearedHamiltonian_def]
  have hsqrt : Real.sqrt (coordArea 0 z * coordArea 1 z * coordArea 2 z) ≠ 0 :=
    (Real.sqrt_pos.mpr hpPos).ne'
  set s := Real.sqrt (coordArea 0 z * coordArea 1 z * coordArea 2 z)
  have hfrac : s / (s * γ ^ 2 * coordPhi z) = 1 / (γ ^ 2 * coordPhi z) := by
    rw [mul_assoc s (γ ^ 2) (coordPhi z), div_mul_cancel_left₀ hsqrt, one_div]
  rw [hfrac]

/-- Integrating `√(p₁ p₂ p₃) * ℋ` over `[0, l₀]³` recovers `classicalHamiltonian` when `0 < l₀`
and `0 < p₁ p₂ p₃`. -/
theorem classicalHamiltonian_eq_integral {l₀ : ℝ} (hl₀Pos : 0 < l₀) (ωBD γ : ℝ)
    {z : BianchiIPhaseSpace} (hpPos : 0 < coordArea 0 z * coordArea 1 z * coordArea 2 z) :
    (∫ _ in fiducialCell l₀,
        Real.sqrt (coordArea 0 z * coordArea 1 z * coordArea 2 z) *
          bianchiIScalarDensity ωBD γ l₀ (coordPhi z) (coordPiPhi z)
            (fun i ↦ coordConn i z) (fun i ↦ coordArea i z)) =
      classicalHamiltonian ωBD γ z := by
  rw [integral_bianchiIScalarDensity_eq hl₀Pos, classicalHamiltonian_eq_smeared ωBD γ hpPos]

/-! ### 2. Partial-Derivative Poisson Equations and Classical Vector Field -/

/-- For any Hamiltonian `H` on `BianchiIPhaseSpace`, `{c̃_I, H} = γ ∂H/∂p_I`. -/
theorem poissonBracket_coordConn_eq_fderiv {γ : ℝ} (hγ : γ ≠ 0) (i : Fin 3)
    (H : BianchiIPhaseSpace → ℝ) (z : BianchiIPhaseSpace) :
    (bianchiISymplecticForm hγ).poissonBracket (coordConn i) H z =
      γ * fderiv ℝ H z ((0, EuclideanSpace.proj i), (0, 0)) := by
  have hX : (bianchiISymplecticForm hγ).hamiltonianVectorField (coordConn i) z =
      ((0, (-γ) • EuclideanSpace.proj i), (0, 0)) := by
    symm
    rw [SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    rw [fderiv_coordConn_apply, bianchiISymplecticForm_apply]
    simp only [map_zero, zero_apply, zero_sub, sub_zero, add_zero,
      smul_apply, smul_eq_mul]
    change γ⁻¹ * -(-γ * v.1.1 i) = v.1.1 i
    field_simp [hγ]
  have hsm : (((0, (-γ) • EuclideanSpace.proj i), (0, 0)) : BianchiIPhaseSpace) =
      (-γ) • ((0, EuclideanSpace.proj i), (0, 0)) := by simp
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hX, hsm, map_smul, smul_eq_mul]
  ring

/-- For any Hamiltonian `H` on `BianchiIPhaseSpace`, `{p_I, H} = -γ ∂H/∂c̃_I`. -/
theorem poissonBracket_coordArea_eq_fderiv {γ : ℝ} (hγ : γ ≠ 0) (i : Fin 3)
    (H : BianchiIPhaseSpace → ℝ) (z : BianchiIPhaseSpace) :
    (bianchiISymplecticForm hγ).poissonBracket (coordArea i) H z =
      -γ * fderiv ℝ H z ((EuclideanSpace.basisFun (Fin 3) ℝ i, 0), (0, 0)) := by
  have hX : (bianchiISymplecticForm hγ).hamiltonianVectorField (coordArea i) z =
      ((γ • EuclideanSpace.basisFun (Fin 3) ℝ i, 0), (0, 0)) := by
    symm
    rw [SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    rw [fderiv_coordArea_apply, bianchiISymplecticForm_apply]
    simp only [map_zero, zero_apply, sub_zero, add_zero, map_smul,
      smul_eq_mul]
    field_simp [hγ]
  have hsm : (((γ • EuclideanSpace.basisFun (Fin 3) ℝ i, 0), (0, 0)) : BianchiIPhaseSpace) =
      γ • ((EuclideanSpace.basisFun (Fin 3) ℝ i, 0), (0, 0)) := by simp
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hX, hsm, map_smul, smul_eq_mul]
  ring

/-- For any Hamiltonian `H` on `BianchiIPhaseSpace`, `{φ, H} = ∂H/∂π_φ`. -/
theorem poissonBracket_coordPhi_eq_fderiv {γ : ℝ} (hγ : γ ≠ 0)
    (H : BianchiIPhaseSpace → ℝ) (z : BianchiIPhaseSpace) :
    (bianchiISymplecticForm hγ).poissonBracket coordPhi H z =
      fderiv ℝ H z ((0, 0), (0, ContinuousLinearMap.id ℝ ℝ)) := by
  have hX : (bianchiISymplecticForm hγ).hamiltonianVectorField coordPhi z =
      ((0, 0), (0, -ContinuousLinearMap.id ℝ ℝ)) := by
    symm
    rw [SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    rw [fderiv_coordPhi_apply, bianchiISymplecticForm_apply]
    simp only [map_zero, zero_apply, sub_self, mul_zero, zero_add,
      neg_apply, zero_sub, neg_neg, ContinuousLinearMap.id_apply]
  have hneg : (((0, 0), (0, -ContinuousLinearMap.id ℝ ℝ)) : BianchiIPhaseSpace) =
      -((0, 0), (0, ContinuousLinearMap.id ℝ ℝ)) := by simp
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hX, hneg, map_neg, neg_neg]

/-- For any Hamiltonian `H` on `BianchiIPhaseSpace`, `{π_φ, H} = -∂H/∂φ`. -/
theorem poissonBracket_coordPiPhi_eq_fderiv {γ : ℝ} (hγ : γ ≠ 0)
    (H : BianchiIPhaseSpace → ℝ) (z : BianchiIPhaseSpace) :
    (bianchiISymplecticForm hγ).poissonBracket coordPiPhi H z =
      -fderiv ℝ H z ((0, 0), (1, 0)) := by
  have hX : (bianchiISymplecticForm hγ).hamiltonianVectorField coordPiPhi z =
      ((0, 0), (1, 0)) := by
    symm
    rw [SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    rw [fderiv_coordPiPhi_apply, bianchiISymplecticForm_apply]
    have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) v.1.1 = 0 := rfl
    have h1 : v.1.2 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero v.1.2
    have h2 : (0 : StrongDual ℝ ℝ) v.2.1 = 0 := rfl
    simp [h0, h1, h2]
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hX]

private noncomputable def classicalQuad (z : BianchiIPhaseSpace) : ℝ :=
  coordConn 0 z * coordConn 1 z * coordArea 0 z * coordArea 1 z +
    coordConn 1 z * coordConn 2 z * coordArea 1 z * coordArea 2 z +
    coordConn 0 z * coordConn 2 z * coordArea 0 z * coordArea 2 z

private noncomputable def classicalLinear (γ : ℝ) (z : BianchiIPhaseSpace) : ℝ :=
  coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
    coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z

private noncomputable def classicalQuadDeriv (z : BianchiIPhaseSpace) :
    BianchiIPhaseSpace →L[ℝ] ℝ :=
  let d0 := coordConn 0 z • fderiv ℝ (coordArea 0) z + coordArea 0 z • fderiv ℝ (coordConn 0) z
  let d1 := coordConn 1 z • fderiv ℝ (coordArea 1) z + coordArea 1 z • fderiv ℝ (coordConn 1) z
  let d2 := coordConn 2 z • fderiv ℝ (coordArea 2) z + coordArea 2 z • fderiv ℝ (coordConn 2) z
  ((coordConn 0 z * coordArea 0 z) • d1 + (coordConn 1 z * coordArea 1 z) • d0) +
    ((coordConn 1 z * coordArea 1 z) • d2 + (coordConn 2 z * coordArea 2 z) • d1) +
    ((coordConn 0 z * coordArea 0 z) • d2 + (coordConn 2 z * coordArea 2 z) • d0)

private noncomputable def classicalLinearDeriv (γ : ℝ) (z : BianchiIPhaseSpace) :
    BianchiIPhaseSpace →L[ℝ] ℝ :=
  (coordConn 0 z • fderiv ℝ (coordArea 0) z + coordArea 0 z • fderiv ℝ (coordConn 0) z) +
    (coordConn 1 z • fderiv ℝ (coordArea 1) z + coordArea 1 z • fderiv ℝ (coordConn 1) z) +
    (coordConn 2 z • fderiv ℝ (coordArea 2) z + coordArea 2 z • fderiv ℝ (coordConn 2) z) +
    ((γ * coordPiPhi z) • fderiv ℝ coordPhi z + (γ * coordPhi z) • fderiv ℝ coordPiPhi z)

private lemma hasFDerivAt_classicalQuad (z : BianchiIPhaseSpace) :
    HasFDerivAt classicalQuad (classicalQuadDeriv z) z := by
  have hd (i : Fin 3) : HasFDerivAt (fun x ↦ coordConn i x * coordArea i x)
      (coordConn i z • fderiv ℝ (coordArea i) z +
        coordArea i z • fderiv ℝ (coordConn i) z) z :=
    (differentiableAt_coordConn i z).hasFDerivAt.mul
      (differentiableAt_coordArea i z).hasFDerivAt
  have hfun : classicalQuad =
      fun x ↦ (coordConn 0 x * coordArea 0 x) * (coordConn 1 x * coordArea 1 x) +
        (coordConn 1 x * coordArea 1 x) * (coordConn 2 x * coordArea 2 x) +
        (coordConn 0 x * coordArea 0 x) * (coordConn 2 x * coordArea 2 x) := by
    ext x; simp only [classicalQuad]; ring
  rw [hfun]
  exact (((hd 0).mul (hd 1)).add ((hd 1).mul (hd 2))).add ((hd 0).mul (hd 2))

private lemma hasFDerivAt_classicalLinear (γ : ℝ) (z : BianchiIPhaseSpace) :
    HasFDerivAt (classicalLinear γ) (classicalLinearDeriv γ z) z := by
  have hd (i : Fin 3) : HasFDerivAt (fun x ↦ coordConn i x * coordArea i x)
      (coordConn i z • fderiv ℝ (coordArea i) z +
        coordArea i z • fderiv ℝ (coordConn i) z) z :=
    (differentiableAt_coordConn i z).hasFDerivAt.mul
      (differentiableAt_coordArea i z).hasFDerivAt
  have hphi : HasFDerivAt (fun x ↦ γ * coordPiPhi x * coordPhi x)
      ((γ * coordPiPhi z) • fderiv ℝ coordPhi z +
        (γ * coordPhi z) • fderiv ℝ coordPiPhi z) z := by
    have h1 := ((differentiableAt_coordPiPhi z).hasFDerivAt.const_mul γ).mul
      (differentiableAt_coordPhi z).hasFDerivAt
    rwa [← smul_assoc, smul_eq_mul, mul_comm (coordPhi z) γ] at h1
  exact (((hd 0).add (hd 1)).add (hd 2)).add hphi

private lemma hasFDerivAt_classicalHamiltonian {ωBD γ : ℝ} (hγ : γ ≠ 0)
    {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    HasFDerivAt (classicalHamiltonian ωBD γ)
      (-(1 / (γ ^ 2 * coordPhi z)) •
          (classicalQuadDeriv z -
            (2 * (1 / (3 + 2 * ωBD)) * classicalLinear γ z) • classicalLinearDeriv γ z) +
        ((classicalQuad z - (1 / (3 + 2 * ωBD)) * classicalLinear γ z ^ 2) *
          (1 / (γ ^ 2 * coordPhi z ^ 2))) • fderiv ℝ coordPhi z) z := by
  have hF : HasFDerivAt
      (fun x ↦ classicalQuad x - (1 / (3 + 2 * ωBD)) * classicalLinear γ x ^ 2)
      (classicalQuadDeriv z -
        (2 * (1 / (3 + 2 * ωBD)) * classicalLinear γ z) • classicalLinearDeriv γ z) z := by
    have hsub := (hasFDerivAt_classicalQuad z).sub
      (((hasFDerivAt_classicalLinear γ z).pow 2).const_mul (1 / (3 + 2 * ωBD)))
    have hscal : (1 / (3 + 2 * ωBD)) •
        (2 • classicalLinear γ z ^ (2 - 1)) • classicalLinearDeriv γ z =
        (2 * (1 / (3 + 2 * ωBD)) * classicalLinear γ z) • classicalLinearDeriv γ z := by
      rw [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_smul]; congr 1; ring
    rwa [hscal] at hsub
  have hinv1d : HasDerivAt (fun y : ℝ ↦ -(1 / (γ ^ 2 * y)))
      (1 / (γ ^ 2 * coordPhi z ^ 2)) (coordPhi z) := by
    have hd : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-1 / coordPhi z ^ 2) (coordPhi z) :=
      (hasDerivAt_id (coordPhi z)).inv hφ
    have hmul := hd.const_mul (-(γ ^ 2)⁻¹)
    have hfun : (fun y : ℝ ↦ -(γ ^ 2)⁻¹ * y⁻¹) = fun y : ℝ ↦ -(1 / (γ ^ 2 * y)) := by
      ext y; ring
    have hder : -(γ ^ 2)⁻¹ * (-1 / coordPhi z ^ 2) = 1 / (γ ^ 2 * coordPhi z ^ 2) := by
      field_simp [hγ, hφ]
    rw [hfun, hder] at hmul; exact hmul
  have hprod := (hinv1d.comp_hasFDerivAt z (differentiableAt_coordPhi z).hasFDerivAt).mul hF
  have hEq : classicalHamiltonian ωBD γ = fun x ↦ -(1 / (γ ^ 2 * coordPhi x)) *
      (classicalQuad x - (1 / (3 + 2 * ωBD)) * classicalLinear γ x ^ 2) :=
    funext fun x ↦ classicalHamiltonian_def ωBD γ x
  rw [hEq]; rwa [Function.comp_apply, smul_smul] at hprod

/-- `classicalHamiltonian ωBD γ` is Fréchet differentiable at every point where `φ ≠ 0`. -/
theorem differentiableAt_classicalHamiltonian (ωBD γ : ℝ) {z : BianchiIPhaseSpace}
    (hφ : coordPhi z ≠ 0) : DifferentiableAt ℝ (classicalHamiltonian ωBD γ) z := by
  by_cases hγ : γ = 0
  · subst hγ
    have hzero : classicalHamiltonian ωBD 0 = fun _ ↦ 0 := by ext x; simp [classicalHamiltonian_def]
    rw [hzero]; exact differentiableAt_const 0
  · exact (hasFDerivAt_classicalHamiltonian hγ hφ).differentiableAt

/-- Explicit closed-form component formula for `(bianchiISymplecticForm hγ).hamiltonianVectorField
(classicalHamiltonian ωBD γ) z` on `BianchiIPhaseSpace`. -/
theorem hamiltonianVectorField_classicalHamiltonian {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    (bianchiISymplecticForm hγ).hamiltonianVectorField (classicalHamiltonian ωBD γ) z =
      ((WithLp.toLp 2 fun i ↦
          -(coordConn i z / (γ * coordPhi z)) *
            (((∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z) -
              (2 / (3 + 2 * ωBD)) *
                (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
                  coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z)),
        ∑ i : Fin 3,
          ((coordArea i z / (γ * coordPhi z)) *
            (((∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z) -
              (2 / (3 + 2 * ωBD)) *
                (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
                  coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z))) •
            EuclideanSpace.proj i),
       ((2 / ((3 + 2 * ωBD) * γ)) *
          (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
            coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z),
        (-(1 / (γ ^ 2 * coordPhi z ^ 2)) *
          ((coordConn 0 z * coordArea 0 z * (coordConn 1 z * coordArea 1 z) +
              coordConn 1 z * coordArea 1 z * (coordConn 2 z * coordArea 2 z) +
              coordConn 0 z * coordArea 0 z * (coordConn 2 z * coordArea 2 z)) -
            (1 / (3 + 2 * ωBD)) *
              ((coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
                  coordConn 2 z * coordArea 2 z) ^ 2 -
                (coordPhi z * γ * coordPiPhi z) ^ 2))) •
          ContinuousLinearMap.id ℝ ℝ)) := by
  symm
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [(hasFDerivAt_classicalHamiltonian hγ hφ).fderiv, bianchiISymplecticForm_apply]
  set fC : Fin 3 → ℝ := fun i ↦
    -(coordConn i z / (γ * coordPhi z)) *
      (((∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z) -
        (2 / (3 + 2 * ωBD)) * classicalLinear γ z)
  set fP : Fin 3 → ℝ := fun i ↦
    (coordArea i z / (γ * coordPhi z)) *
      (((∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z) -
        (2 / (3 + 2 * ωBD)) * classicalLinear γ z)
  set fPhi : ℝ := (2 / ((3 + 2 * ωBD) * γ)) * classicalLinear γ z
  set fPiPhi : ℝ :=
    -(1 / (γ ^ 2 * coordPhi z ^ 2)) *
      ((coordConn 0 z * coordArea 0 z * (coordConn 1 z * coordArea 1 z) +
          coordConn 1 z * coordArea 1 z * (coordConn 2 z * coordArea 2 z) +
          coordConn 0 z * coordArea 0 z * (coordConn 2 z * coordArea 2 z)) -
        (1 / (3 + 2 * ωBD)) *
          ((coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
              coordConn 2 z * coordArea 2 z) ^ 2 -
            (coordPhi z * γ * coordPiPhi z) ^ 2))
  have hv12 : v.1.2 (WithLp.toLp 2 fC) = ∑ i : Fin 3, fC i * coordArea i v := by
    rw [toLp_eq_sum_basisFun, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, coordArea_apply]
  have hsumP : (∑ i : Fin 3, fP i • EuclideanSpace.proj i) v.1.1 =
      ∑ i : Fin 3, fP i * coordConn i v := by
    simp only [sum_apply, smul_apply, smul_eq_mul, coordConn_apply]; rfl
  have hv22 : v.2.2 fPhi = fPhi * coordPiPhi v := by
    have hsmul : fPhi = fPhi • (1 : ℝ) := by simp
    conv_lhs => rw [hsmul, map_smul, smul_eq_mul, ← coordPiPhi_apply]
  have hid : (fPiPhi • ContinuousLinearMap.id ℝ ℝ) v.2.1 = fPiPhi * coordPhi v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, coordPhi_apply]
  change γ⁻¹ * (v.1.2 (WithLp.toLp 2 fC) - (∑ i : Fin 3, fP i • EuclideanSpace.proj i) v.1.1) +
      (v.2.2 fPhi - (fPiPhi • ContinuousLinearMap.id ℝ ℝ) v.2.1) = _
  rw [hv12, hsumP, hv22, hid]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, classicalQuadDeriv,
    classicalLinearDeriv, classicalQuad, classicalLinear, fderiv_coordConn_apply,
    fderiv_coordArea_apply, fderiv_coordPhi_apply, fderiv_coordPiPhi_apply,
    ← coordConn_apply, ← coordArea_apply, ← coordPhi_apply, ← coordPiPhi_apply,
    Fin.sum_univ_three]
  dsimp only [fC, fP, fPhi, fPiPhi, classicalLinear]
  simp only [Fin.sum_univ_three]
  field_simp [hγ, hφ, hβ]
  ring

/-- Canonical Poisson equation `{c̃_I, C_ℋ}` on `BianchiIPhaseSpace` (`I ∈ Fin 3`). -/
theorem poissonBracket_coordConn_classicalHamiltonian {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (i : Fin 3) {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    (bianchiISymplecticForm hγ).poissonBracket (coordConn i)
        (classicalHamiltonian ωBD γ) z =
      -(coordConn i z / (γ * coordPhi z)) *
        (((∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z) -
          (2 / (3 + 2 * ωBD)) *
            (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
              coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z)) := by
  rw [SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_classicalHamiltonian hγ hβ hφ, fderiv_coordConn_apply]

/-- Canonical Poisson equation `{c̃_I, C_ℋ}` written with explicit distinct indices
`I, J, K ∈ Fin 3`. -/
theorem poissonBracket_coordConn_classicalHamiltonian_of_ne {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    (bianchiISymplecticForm hγ).poissonBracket (coordConn i)
        (classicalHamiltonian ωBD γ) z =
      -(coordConn i z / (γ * coordPhi z)) *
        ((coordConn j z * coordArea j z + coordConn k z * coordArea k z) -
          (2 / (3 + 2 * ωBD)) *
            (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
              coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z)) := by
  rw [poissonBracket_coordConn_classicalHamiltonian hγ hβ i hφ,
    sum_erase_eq_pair hij hik hjk (fun m ↦ coordConn m z * coordArea m z)]

/-- Canonical Poisson equation `{p_I, C_ℋ}` on `BianchiIPhaseSpace` (`I ∈ Fin 3`). -/
theorem poissonBracket_coordArea_classicalHamiltonian {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (i : Fin 3) {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    (bianchiISymplecticForm hγ).poissonBracket (coordArea i)
        (classicalHamiltonian ωBD γ) z =
      (coordArea i z / (γ * coordPhi z)) *
        (((∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z) -
          (2 / (3 + 2 * ωBD)) *
            (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
              coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z)) := by
  rw [SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_classicalHamiltonian hγ hβ hφ, fderiv_coordArea_apply]
  change (∑ m : Fin 3, _ • EuclideanSpace.proj m) (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
  rw [sum_apply]
  change ∑ m : Fin 3, _ * (EuclideanSpace.basisFun (Fin 3) ℝ i) m = _
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- Canonical Poisson equation `{p_I, C_ℋ}` written with explicit distinct indices
`I, J, K ∈ Fin 3`. -/
theorem poissonBracket_coordArea_classicalHamiltonian_of_ne {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    (bianchiISymplecticForm hγ).poissonBracket (coordArea i)
        (classicalHamiltonian ωBD γ) z =
      (coordArea i z / (γ * coordPhi z)) *
        ((coordConn j z * coordArea j z + coordConn k z * coordArea k z) -
          (2 / (3 + 2 * ωBD)) *
            (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
              coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z)) := by
  rw [poissonBracket_coordArea_classicalHamiltonian hγ hβ i hφ,
    sum_erase_eq_pair hij hik hjk (fun m ↦ coordConn m z * coordArea m z)]

/-- Canonical Poisson equation `{φ, C_ℋ}` on `BianchiIPhaseSpace`. -/
theorem poissonBracket_coordPhi_classicalHamiltonian {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    (bianchiISymplecticForm hγ).poissonBracket coordPhi (classicalHamiltonian ωBD γ) z =
      (2 / ((3 + 2 * ωBD) * γ)) *
        (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
          coordConn 2 z * coordArea 2 z + γ * coordPiPhi z * coordPhi z) := by
  rw [SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_classicalHamiltonian hγ hβ hφ, fderiv_coordPhi_apply]

/-- Canonical Poisson equation `{π_φ, C_ℋ}` on `BianchiIPhaseSpace`. -/
theorem poissonBracket_coordPiPhi_classicalHamiltonian {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    (bianchiISymplecticForm hγ).poissonBracket coordPiPhi (classicalHamiltonian ωBD γ) z =
      -(1 / (γ ^ 2 * coordPhi z ^ 2)) *
        ((coordConn 0 z * coordArea 0 z * (coordConn 1 z * coordArea 1 z) +
            coordConn 1 z * coordArea 1 z * (coordConn 2 z * coordArea 2 z) +
            coordConn 0 z * coordArea 0 z * (coordConn 2 z * coordArea 2 z)) -
          (1 / (3 + 2 * ωBD)) *
            ((coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
                coordConn 2 z * coordArea 2 z) ^ 2 -
              (coordPhi z * γ * coordPiPhi z) ^ 2)) := by
  rw [SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_classicalHamiltonian hγ hβ hφ, fderiv_coordPiPhi_apply]
  change (_ • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = _
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- Along any integral curve `z` of a Hamiltonian `H`, any differentiable observable `O`
satisfies `d/dτ (O ∘ z) = {O, H} ∘ z`. -/
theorem hasDerivWithinAt_observable_of_integralCurve {γ : ℝ} (hγ : γ ≠ 0)
    {H O : BianchiIPhaseSpace → ℝ} {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ} {τ : ℝ}
    (hz : HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField H (z τ)) s τ)
    (hO : DifferentiableAt ℝ O (z τ)) :
    HasDerivWithinAt (fun u ↦ O (z u))
      ((bianchiISymplecticForm hγ).poissonBracket O H (z τ)) s τ := by
  rw [SymplecticForm.poissonBracket_eq_fderiv]
  exact hO.hasFDerivAt.comp_hasDerivWithinAt τ hz

/-- Any integral curve of `classicalHamiltonian` satisfies the closed-form ODE for `c̃_I` on `s`. -/
theorem hasDerivWithinAt_coordConn_of_integralCurve {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (i : Fin 3) {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ} {τ : ℝ}
    (hz : HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z τ)) s τ)
    (hφ : coordPhi (z τ) ≠ 0) :
    HasDerivWithinAt (fun u ↦ coordConn i (z u))
      (-(coordConn i (z τ) / (γ * coordPhi (z τ))) *
        (((∑ j : Fin 3, coordConn j (z τ) * coordArea j (z τ)) -
            coordConn i (z τ) * coordArea i (z τ)) -
          (2 / (3 + 2 * ωBD)) *
            (coordConn 0 (z τ) * coordArea 0 (z τ) + coordConn 1 (z τ) * coordArea 1 (z τ) +
              coordConn 2 (z τ) * coordArea 2 (z τ) +
              γ * coordPiPhi (z τ) * coordPhi (z τ)))) s τ := by
  rw [← poissonBracket_coordConn_classicalHamiltonian hγ hβ i hφ]
  exact hasDerivWithinAt_observable_of_integralCurve hγ hz (differentiableAt_coordConn i (z τ))

/-- Any integral curve of `classicalHamiltonian` satisfies the closed-form ODE for `p_I` on `s`. -/
theorem hasDerivWithinAt_coordArea_of_integralCurve {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (i : Fin 3) {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ} {τ : ℝ}
    (hz : HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z τ)) s τ)
    (hφ : coordPhi (z τ) ≠ 0) :
    HasDerivWithinAt (fun u ↦ coordArea i (z u))
      ((coordArea i (z τ) / (γ * coordPhi (z τ))) *
        (((∑ j : Fin 3, coordConn j (z τ) * coordArea j (z τ)) -
            coordConn i (z τ) * coordArea i (z τ)) -
          (2 / (3 + 2 * ωBD)) *
            (coordConn 0 (z τ) * coordArea 0 (z τ) + coordConn 1 (z τ) * coordArea 1 (z τ) +
              coordConn 2 (z τ) * coordArea 2 (z τ) +
              γ * coordPiPhi (z τ) * coordPhi (z τ)))) s τ := by
  rw [← poissonBracket_coordArea_classicalHamiltonian hγ hβ i hφ]
  exact hasDerivWithinAt_observable_of_integralCurve hγ hz (differentiableAt_coordArea i (z τ))

/-- Any integral curve of `classicalHamiltonian` satisfies the closed-form ODE for `φ` on `s`. -/
theorem hasDerivWithinAt_coordPhi_of_integralCurve {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ} {τ : ℝ}
    (hz : HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z τ)) s τ)
    (hφ : coordPhi (z τ) ≠ 0) :
    HasDerivWithinAt (fun u ↦ coordPhi (z u))
      ((2 / ((3 + 2 * ωBD) * γ)) *
        (coordConn 0 (z τ) * coordArea 0 (z τ) + coordConn 1 (z τ) * coordArea 1 (z τ) +
          coordConn 2 (z τ) * coordArea 2 (z τ) + γ * coordPiPhi (z τ) * coordPhi (z τ)))
      s τ := by
  rw [← poissonBracket_coordPhi_classicalHamiltonian hγ hβ hφ]
  exact hasDerivWithinAt_observable_of_integralCurve hγ hz (differentiableAt_coordPhi (z τ))

/-- Any integral curve of `classicalHamiltonian` satisfies the closed-form ODE for `π_φ` on `s`. -/
theorem hasDerivWithinAt_coordPiPhi_of_integralCurve {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ} {τ : ℝ}
    (hz : HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z τ)) s τ)
    (hφ : coordPhi (z τ) ≠ 0) :
    HasDerivWithinAt (fun u ↦ coordPiPhi (z u))
      (-(1 / (γ ^ 2 * coordPhi (z τ) ^ 2)) *
        ((coordConn 0 (z τ) * coordArea 0 (z τ) * (coordConn 1 (z τ) * coordArea 1 (z τ)) +
            coordConn 1 (z τ) * coordArea 1 (z τ) * (coordConn 2 (z τ) * coordArea 2 (z τ)) +
            coordConn 0 (z τ) * coordArea 0 (z τ) * (coordConn 2 (z τ) * coordArea 2 (z τ))) -
          (1 / (3 + 2 * ωBD)) *
            ((coordConn 0 (z τ) * coordArea 0 (z τ) + coordConn 1 (z τ) * coordArea 1 (z τ) +
                coordConn 2 (z τ) * coordArea 2 (z τ)) ^ 2 -
              (coordPhi (z τ) * γ * coordPiPhi (z τ)) ^ 2))) s τ := by
  rw [← poissonBracket_coordPiPhi_classicalHamiltonian hγ hβ hφ]
  exact hasDerivWithinAt_observable_of_integralCurve hγ hz (differentiableAt_coordPiPhi (z τ))

/-! ### 3. Conserved Quantities Along Classical Integral Curves -/

/-- **Conservation of `classicalHamiltonian`** along every integral curve on a preconnected time
set `s` where `φ ≠ 0`. -/
theorem classicalHamiltonian_eq_of_hasDerivWithinAt {ωBD γ : ℝ} (hγ : γ ≠ 0)
    {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ} (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z τ)) s τ)
    (hφ : ∀ τ ∈ s, coordPhi (z τ) ≠ 0) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    classicalHamiltonian ωBD γ (z τ) = classicalHamiltonian ωBD γ (z τ₀) :=
  (bianchiISymplecticForm hγ).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs hz
    (fun u hu ↦ differentiableAt_classicalHamiltonian ωBD γ (hφ u hu)) hτ₀ hτ

/-- If `classicalHamiltonian` vanishes at `τ₀ ∈ s`, it remains zero for all `τ ∈ s`. -/
theorem classicalHamiltonian_eq_zero_of_hasDerivWithinAt {ωBD γ : ℝ} (hγ : γ ≠ 0)
    {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ} (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z τ)) s τ)
    (hφ : ∀ τ ∈ s, coordPhi (z τ) ≠ 0) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s)
    (h0 : classicalHamiltonian ωBD γ (z τ₀) = 0) :
    classicalHamiltonian ωBD γ (z τ) = 0 :=
  (classicalHamiltonian_eq_of_hasDerivWithinAt hγ hs hz hφ hτ₀ hτ).trans h0

/-- The product `c̃_I * p_I` Poisson-commutes with `classicalHamiltonian` wherever `φ ≠ 0`. -/
theorem poissonBracket_coordConn_mul_coordArea_classicalHamiltonian {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (i : Fin 3) {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    (bianchiISymplecticForm hγ).poissonBracket (fun x ↦ coordConn i x * coordArea i x)
        (classicalHamiltonian ωBD γ) z = 0 := by
  have hd : HasFDerivAt (fun x ↦ coordConn i x * coordArea i x)
      (coordConn i z • fderiv ℝ (coordArea i) z +
        coordArea i z • fderiv ℝ (coordConn i) z) z :=
    (differentiableAt_coordConn i z).hasFDerivAt.mul (differentiableAt_coordArea i z).hasFDerivAt
  rw [SymplecticForm.poissonBracket_eq_fderiv, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← SymplecticForm.poissonBracket_eq_fderiv]
  rw [poissonBracket_coordConn_classicalHamiltonian hγ hβ i hφ,
    poissonBracket_coordArea_classicalHamiltonian hγ hβ i hφ]
  ring

/-- Along any classical integral curve where `φ ≠ 0`, `c̃_I * p_I` has zero derivative within
`s`. -/
theorem hasDerivWithinAt_coordConn_mul_coordArea {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (i : Fin 3) {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ} {τ : ℝ}
    (hz : HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z τ)) s τ)
    (hφ : coordPhi (z τ) ≠ 0) :
    HasDerivWithinAt (fun u ↦ coordConn i (z u) * coordArea i (z u)) 0 s τ := by
  have hmul := (hasDerivWithinAt_coordConn_of_integralCurve hγ hβ i hz hφ).mul
    (hasDerivWithinAt_coordArea_of_integralCurve hγ hβ i hz hφ)
  convert hmul using 1
  ring

/-- **Conservation of `c̃_I * p_I`** along every classical integral curve over a preconnected time
set `s` where `φ ≠ 0`. -/
theorem coordConn_mul_coordArea_eq_of_hasDerivWithinAt {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (i : Fin 3) {z : ℝ → BianchiIPhaseSpace} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z τ)) s τ)
    (hφ : ∀ τ ∈ s, coordPhi (z τ) ≠ 0) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    coordConn i (z τ) * coordArea i (z τ) = coordConn i (z τ₀) * coordArea i (z τ₀) := by
  have hd : ∀ u ∈ s, HasDerivWithinAt (fun t ↦ coordConn i (z t) * coordArea i (z t)) 0 s u :=
    fun u hu ↦ hasDerivWithinAt_coordConn_mul_coordArea hγ hβ i (hz u hu) (hφ u hu)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ coordConn i (z u) * coordArea i (z u)) (f' := fun _ ↦ 0) (C := 0)
    hd (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex hτ₀ hτ
  simpa [sub_eq_zero] using h

/-! ### 4. Cosmic Time vs. Harmonic Time Gauge -/

/-- Chain rule for `dt = N dτ` (`dτ/dt = 1 / N`): `(f ∘ τMap)` has derivative `f' / N`. -/
theorem hasDerivWithinAt_comp_cosmicTime {f τMap : ℝ → ℝ} {s s' : Set ℝ} {t f' N : ℝ}
    (hf : HasDerivWithinAt f f' s' (τMap t)) (hτ : HasDerivWithinAt τMap (1 / N) s t)
    (hmaps : Set.MapsTo τMap s s') :
    HasDerivWithinAt (f ∘ τMap) (f' / N) s t := by
  have hc := hf.comp t hτ hmaps
  rwa [mul_one_div] at hc

/-- Converse chain rule for `dt = N dτ` (`dt/dτ = N`): `(g ∘ tMap)` has derivative `N * g'`. -/
theorem hasDerivWithinAt_comp_harmonicTime {g tMap : ℝ → ℝ} {s s' : Set ℝ} {τ g' N : ℝ}
    (hg : HasDerivWithinAt g g' s' (tMap τ)) (ht : HasDerivWithinAt tMap N s τ)
    (hmaps : Set.MapsTo tMap s s') :
    HasDerivWithinAt (g ∘ tMap) (N * g') s τ := by
  have hc := hg.comp τ ht hmaps
  rwa [mul_comm] at hc

/-- Cosmic-time derivative of `φ` along a classical integral curve under `dt = √(p₁ p₂ p₃) dτ`. -/
theorem hasDerivWithinAt_coordPhi_cosmicTime {ωBD γ : ℝ} (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0)
    {z : ℝ → BianchiIPhaseSpace} {τMap : ℝ → ℝ} {s s' : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z ((bianchiISymplecticForm hγ).hamiltonianVectorField
        (classicalHamiltonian ωBD γ) (z (τMap t))) s' (τMap t))
    (hτ : HasDerivWithinAt τMap (1 / Real.sqrt (coordArea 0 (z (τMap t)) *
        coordArea 1 (z (τMap t)) * coordArea 2 (z (τMap t)))) s t)
    (hmaps : Set.MapsTo τMap s s') (hφ : coordPhi (z (τMap t)) ≠ 0) :
    HasDerivWithinAt (fun u ↦ coordPhi (z (τMap u)))
      (((2 / ((3 + 2 * ωBD) * γ)) *
          (coordConn 0 (z (τMap t)) * coordArea 0 (z (τMap t)) +
            coordConn 1 (z (τMap t)) * coordArea 1 (z (τMap t)) +
            coordConn 2 (z (τMap t)) * coordArea 2 (z (τMap t)) +
            γ * coordPiPhi (z (τMap t)) * coordPhi (z (τMap t)))) /
        Real.sqrt (coordArea 0 (z (τMap t)) * coordArea 1 (z (τMap t)) *
          coordArea 2 (z (τMap t)))) s t :=
  hasDerivWithinAt_comp_cosmicTime
    (hasDerivWithinAt_coordPhi_of_integralCurve hγ hβ hz hφ) hτ hmaps

/-- For locally inverse differentiable maps `tMap ∘ τMap =ᶠ[nhds t₀] id`, requiring both
`dτ/dt = N` and `dt/dτ = N` contradicts `0 < N` and `N ≠ 1`. -/
theorem cosmic_harmonic_time_gauge_inconsistent_of_ne_one {tMap τMap : ℝ → ℝ} {t₀ N : ℝ}
    (hNPos : 0 < N) (hNNe : N ≠ 1) (hτ : HasDerivAt τMap N t₀)
    (ht : HasDerivAt tMap N (τMap t₀)) (hinv : tMap ∘ τMap =ᶠ[nhds t₀] id) : False := by
  have hsq : N * N = 1 := ((ht.comp t₀ hτ).congr_of_eventuallyEq hinv.symm).unique
    (hasDerivAt_id t₀)
  have h0 : (N - 1) * (N + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hNNe (sub_eq_zero.mp h1)
  · linarith

/-- Specialization to `N = √(p₁ p₂ p₃)`: when `0 < p₁ p₂ p₃` and `p₁ p₂ p₃ ≠ 1`,
`dτ = √(p₁ p₂ p₃) dt` and `dt = √(p₁ p₂ p₃) dτ` are mutually inconsistent. -/
theorem cosmic_harmonic_time_gauge_inconsistent_of_prod_ne_one {tMap τMap : ℝ → ℝ}
    {t₀ p₀ p₁ p₂ : ℝ} (hpPos : 0 < p₀ * p₁ * p₂) (hpNe : p₀ * p₁ * p₂ ≠ 1)
    (hτ : HasDerivAt τMap (Real.sqrt (p₀ * p₁ * p₂)) t₀)
    (ht : HasDerivAt tMap (Real.sqrt (p₀ * p₁ * p₂)) (τMap t₀))
    (hinv : tMap ∘ τMap =ᶠ[nhds t₀] id) : False := by
  have hNNe : Real.sqrt (p₀ * p₁ * p₂) ≠ 1 := fun h1 ↦ hpNe <| by
    have hsq : Real.sqrt (p₀ * p₁ * p₂) ^ 2 = 1 ^ 2 := by rw [h1]
    rwa [Real.sq_sqrt hpPos.le, one_pow] at hsq
  exact cosmic_harmonic_time_gauge_inconsistent_of_ne_one (Real.sqrt_pos.mpr hpPos) hNNe hτ ht hinv

/-! ### 5. Vacuum General Relativity Limit (`ωBD → ∞`) -/

private lemma tendsto_inv_beta_atTop :
    Tendsto (fun ωBD : ℝ ↦ 1 / (3 + 2 * ωBD)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left atTop 3 (tendsto_id.const_mul_atTop (by norm_num)))

/-- As `ωBD → ∞`, `classicalHamiltonian ωBD γ z` converges to the vacuum Einstein-Hilbert
Bianchi I Hamiltonian constraint `-(1 / (γ² φ)) (c̃₁ c̃₂ p₁ p₂ + c̃₂ c̃₃ p₂ p₃ + c̃₁ c̃₃ p₁ p₃)`. -/
theorem tendsto_classicalHamiltonian_atTop (γ : ℝ) (z : BianchiIPhaseSpace) :
    Tendsto (fun ωBD ↦ classicalHamiltonian ωBD γ z) atTop
      (nhds (-(1 / (γ ^ 2 * coordPhi z)) *
        (coordConn 0 z * coordConn 1 z * coordArea 0 z * coordArea 1 z +
          coordConn 1 z * coordConn 2 z * coordArea 1 z * coordArea 2 z +
          coordConn 0 z * coordConn 2 z * coordArea 0 z * coordArea 2 z))) := by
  have hdef : (fun ωBD ↦ classicalHamiltonian ωBD γ z) = fun ωBD ↦ -(1 / (γ ^ 2 * coordPhi z)) *
      (classicalQuad z - (1 / (3 + 2 * ωBD)) * classicalLinear γ z ^ 2) := funext fun _ ↦ rfl
  rw [hdef]
  have hsub : Tendsto (fun ωBD ↦ classicalQuad z - (1 / (3 + 2 * ωBD)) * classicalLinear γ z ^ 2)
      atTop (nhds (classicalQuad z - 0 * classicalLinear γ z ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_inv_beta_atTop.mul_const _)
  simpa [classicalQuad] using tendsto_const_nhds.mul hsub

/-- At `φ = 1`, `classicalHamiltonian ωBD γ z` converges as `ωBD → ∞` to
`-(1 / γ²) (c̃₁ c̃₂ p₁ p₂ + c̃₂ c̃₃ p₂ p₃ + c̃₁ c̃₃ p₁ p₃)`. -/
theorem tendsto_classicalHamiltonian_atTop_of_phi_one (γ : ℝ) {z : BianchiIPhaseSpace}
    (hφ1 : coordPhi z = 1) :
    Tendsto (fun ωBD ↦ classicalHamiltonian ωBD γ z) atTop
      (nhds (-(1 / γ ^ 2) *
        (coordConn 0 z * coordConn 1 z * coordArea 0 z * coordArea 1 z +
          coordConn 1 z * coordConn 2 z * coordArea 1 z * coordArea 2 z +
          coordConn 0 z * coordConn 2 z * coordArea 0 z * coordArea 2 z))) := by
  have hlim := tendsto_classicalHamiltonian_atTop γ z; rwa [hφ1, mul_one] at hlim

/-- As `ωBD → ∞`, `{c̃_I, C_ℋ}` converges to `-(c̃_I / (γ φ)) (c̃_J p_J + c̃_K p_K)`. -/
theorem tendsto_poissonBracket_coordConn_atTop {γ : ℝ} (hγ : γ ≠ 0) (i : Fin 3)
    {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    Tendsto (fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket (coordConn i)
        (classicalHamiltonian ωBD γ) z) atTop
      (nhds (-(coordConn i z / (γ * coordPhi z)) *
        ((∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z))) := by
  set D := (∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z
  have hev : (fun ωBD ↦ -(coordConn i z / (γ * coordPhi z)) *
      (D - (2 * (1 / (3 + 2 * ωBD))) * classicalLinear γ z)) =ᶠ[atTop]
      fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket (coordConn i)
        (classicalHamiltonian ωBD γ) z :=
    eventually_atTop.mpr ⟨0, fun ωBD hω ↦ by
      dsimp only
      rw [poissonBracket_coordConn_classicalHamiltonian hγ (by linarith) i hφ]
      have htwo : 2 / (3 + 2 * ωBD) = 2 * (1 / (3 + 2 * ωBD)) := by ring
      rw [htwo]; rfl⟩
  refine Tendsto.congr' hev ?_
  have hlim : Tendsto (fun ωBD ↦ -(coordConn i z / (γ * coordPhi z)) *
      (D - (2 * (1 / (3 + 2 * ωBD))) * classicalLinear γ z)) atTop
      (nhds (-(coordConn i z / (γ * coordPhi z)) * (D - (2 * 0) * classicalLinear γ z))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul tendsto_inv_beta_atTop).mul_const _))
  simpa using hlim

/-- As `ωBD → ∞`, `{p_I, C_ℋ}` converges to `(p_I / (γ φ)) (c̃_J p_J + c̃_K p_K)`. -/
theorem tendsto_poissonBracket_coordArea_atTop {γ : ℝ} (hγ : γ ≠ 0) (i : Fin 3)
    {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0) :
    Tendsto (fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket (coordArea i)
        (classicalHamiltonian ωBD γ) z) atTop
      (nhds ((coordArea i z / (γ * coordPhi z)) *
        ((∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z))) := by
  set D := (∑ j : Fin 3, coordConn j z * coordArea j z) - coordConn i z * coordArea i z
  have hev : (fun ωBD ↦ (coordArea i z / (γ * coordPhi z)) *
      (D - (2 * (1 / (3 + 2 * ωBD))) * classicalLinear γ z)) =ᶠ[atTop]
      fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket (coordArea i)
        (classicalHamiltonian ωBD γ) z :=
    eventually_atTop.mpr ⟨0, fun ωBD hω ↦ by
      dsimp only
      rw [poissonBracket_coordArea_classicalHamiltonian hγ (by linarith) i hφ]
      have htwo : 2 / (3 + 2 * ωBD) = 2 * (1 / (3 + 2 * ωBD)) := by ring
      rw [htwo]; rfl⟩
  refine Tendsto.congr' hev ?_
  have hlim : Tendsto (fun ωBD ↦ (coordArea i z / (γ * coordPhi z)) *
      (D - (2 * (1 / (3 + 2 * ωBD))) * classicalLinear γ z)) atTop
      (nhds ((coordArea i z / (γ * coordPhi z)) * (D - (2 * 0) * classicalLinear γ z))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul tendsto_inv_beta_atTop).mul_const _))
  simpa using hlim

/-- As `ωBD → ∞`, the scalar velocity `{φ, C_ℋ}` converges to `0`. -/
theorem tendsto_poissonBracket_coordPhi_atTop {γ : ℝ} (hγ : γ ≠ 0) {z : BianchiIPhaseSpace}
    (hφ : coordPhi z ≠ 0) :
    Tendsto (fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket coordPhi
        (classicalHamiltonian ωBD γ) z) atTop (nhds 0) := by
  have hev : (fun ωBD ↦ ((2 / γ) * (1 / (3 + 2 * ωBD))) * classicalLinear γ z) =ᶠ[atTop]
      fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket coordPhi
        (classicalHamiltonian ωBD γ) z :=
    eventually_atTop.mpr ⟨0, fun ωBD hω ↦ by
      dsimp only
      have hβ : 3 + 2 * ωBD ≠ 0 := by linarith
      rw [poissonBracket_coordPhi_classicalHamiltonian hγ hβ hφ]
      have htwo : (2 / γ) * (1 / (3 + 2 * ωBD)) = 2 / ((3 + 2 * ωBD) * γ) := by
        field_simp [hγ, hβ]
      rw [htwo]; rfl⟩
  refine Tendsto.congr' hev ?_
  simpa using ((tendsto_const_nhds.mul tendsto_inv_beta_atTop).mul_const (classicalLinear γ z))

/-- As `ωBD → ∞`, `{π_φ, C_ℋ}` converges to
`-(1 / (γ² φ²)) (c̃₁ p₁ c̃₂ p₂ + c̃₂ p₂ c̃₃ p₃ + c̃₁ p₁ c̃₃ p₃)`. -/
theorem tendsto_poissonBracket_coordPiPhi_atTop {γ : ℝ} (hγ : γ ≠ 0) {z : BianchiIPhaseSpace}
    (hφ : coordPhi z ≠ 0) :
    Tendsto (fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket coordPiPhi
        (classicalHamiltonian ωBD γ) z) atTop
      (nhds (-(1 / (γ ^ 2 * coordPhi z ^ 2)) *
        (coordConn 0 z * coordArea 0 z * (coordConn 1 z * coordArea 1 z) +
          coordConn 1 z * coordArea 1 z * (coordConn 2 z * coordArea 2 z) +
          coordConn 0 z * coordArea 0 z * (coordConn 2 z * coordArea 2 z)))) := by
  set P := coordConn 0 z * coordArea 0 z * (coordConn 1 z * coordArea 1 z) +
    coordConn 1 z * coordArea 1 z * (coordConn 2 z * coordArea 2 z) +
    coordConn 0 z * coordArea 0 z * (coordConn 2 z * coordArea 2 z)
  set Q := (coordConn 0 z * coordArea 0 z + coordConn 1 z * coordArea 1 z +
    coordConn 2 z * coordArea 2 z) ^ 2 - (coordPhi z * γ * coordPiPhi z) ^ 2
  have hev : (fun ωBD ↦ -(1 / (γ ^ 2 * coordPhi z ^ 2)) * (P - (1 / (3 + 2 * ωBD)) * Q))
      =ᶠ[atTop] fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket coordPiPhi
        (classicalHamiltonian ωBD γ) z :=
    eventually_atTop.mpr ⟨0, fun ωBD hω ↦
      (poissonBracket_coordPiPhi_classicalHamiltonian hγ (by linarith) hφ).symm⟩
  refine Tendsto.congr' hev ?_
  have hlim : Tendsto
      (fun ωBD ↦ -(1 / (γ ^ 2 * coordPhi z ^ 2)) * (P - (1 / (3 + 2 * ωBD)) * Q)) atTop
      (nhds (-(1 / (γ ^ 2 * coordPhi z ^ 2)) * (P - 0 * Q))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_inv_beta_atTop.mul_const Q))
  simpa using hlim

/-- On the vacuum Einstein-Hilbert constraint locus
`c̃₁ c̃₂ p₁ p₂ + c̃₂ c̃₃ p₂ p₃ + c̃₁ c̃₃ p₁ p₃ = 0`, `{π_φ, C_ℋ}` converges to `0` as `ωBD → ∞`. -/
theorem tendsto_poissonBracket_coordPiPhi_atTop_onShell {γ : ℝ} (hγ : γ ≠ 0)
    {z : BianchiIPhaseSpace} (hφ : coordPhi z ≠ 0)
    (hGR : coordConn 0 z * coordConn 1 z * coordArea 0 z * coordArea 1 z +
        coordConn 1 z * coordConn 2 z * coordArea 1 z * coordArea 2 z +
        coordConn 0 z * coordConn 2 z * coordArea 0 z * coordArea 2 z = 0) :
    Tendsto (fun ωBD ↦ (bianchiISymplecticForm hγ).poissonBracket coordPiPhi
        (classicalHamiltonian ωBD γ) z) atTop (nhds 0) := by
  have hlim := tendsto_poissonBracket_coordPiPhi_atTop hγ hφ
  have hzero : coordConn 0 z * coordArea 0 z * (coordConn 1 z * coordArea 1 z) +
      coordConn 1 z * coordArea 1 z * (coordConn 2 z * coordArea 2 z) +
      coordConn 0 z * coordArea 0 z * (coordConn 2 z * coordArea 2 z) = 0 := by linarith
  rwa [hzero, mul_zero] at hlim

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate anisotropic on-shell witness in `BianchiIPhaseSpace` (`p = (1, 2, 3)`,
`c̃ = (1, 1/2, 2/3)`, `φ = 1`, `π_φ = 1`, `ωBD = 1`, `γ = 1`) satisfying `C_ℋ = 0`, positive
volume `p₁ p₂ p₃ > 0` with `p₁ p₂ p₃ ≠ 1`, and nonvanishing scalar velocity `{φ, C_ℋ} = 2`. -/
theorem exists_anisotropic_onShell_phasePoint :
    ∃ z : BianchiIPhaseSpace,
      coordArea 0 z = 1 ∧ coordArea 1 z = 2 ∧ coordArea 2 z = 3 ∧
      coordPhi z = 1 ∧ coordPiPhi z = 1 ∧
      0 < coordArea 0 z * coordArea 1 z * coordArea 2 z ∧
      coordArea 0 z * coordArea 1 z * coordArea 2 z ≠ 1 ∧
      classicalHamiltonian 1 1 z = 0 ∧
      (bianchiISymplecticForm one_ne_zero).poissonBracket coordPhi
        (classicalHamiltonian 1 1) z = 2 := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, (1 / 2 : ℝ), (2 / 3 : ℝ)]
  let p : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (1 : ℝ) • EuclideanSpace.proj 0 + (2 : ℝ) • EuclideanSpace.proj 1 +
      (3 : ℝ) • EuclideanSpace.proj 2
  let z : BianchiIPhaseSpace := ((c, p), (1, ContinuousLinearMap.id ℝ ℝ))
  have hc0 : coordConn 0 z = 1 := by rw [coordConn_apply]; rfl
  have hc1 : coordConn 1 z = 1 / 2 := by rw [coordConn_apply]; rfl
  have hc2 : coordConn 2 z = 2 / 3 := by rw [coordConn_apply]; rfl
  have hp0 : coordArea 0 z = 1 := by
    rw [coordArea_apply]; change p (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1; simp [p]
  have hp1 : coordArea 1 z = 2 := by
    rw [coordArea_apply]; change p (EuclideanSpace.basisFun (Fin 3) ℝ 1) = 2; simp [p]
  have hp2 : coordArea 2 z = 3 := by
    rw [coordArea_apply]; change p (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 3; simp [p]
  have hphi : coordPhi z = 1 := by rw [coordPhi_apply]
  have hpi : coordPiPhi z = 1 := by rw [coordPiPhi_apply]; rfl
  refine ⟨z, hp0, hp1, hp2, hphi, hpi, ?_, ?_, ?_, ?_⟩
  · rw [hp0, hp1, hp2]; norm_num
  · rw [hp0, hp1, hp2]; norm_num
  · rw [classicalHamiltonian_def, hc0, hc1, hc2, hp0, hp1, hp2, hphi, hpi]; norm_num
  · have hβ : (3 + 2 * (1 : ℝ)) ≠ 0 := by norm_num
    have hφ0 : coordPhi z ≠ 0 := by rw [hphi]; exact one_ne_zero
    rw [poissonBracket_coordPhi_classicalHamiltonian one_ne_zero hβ hφ0,
      hc0, hc1, hc2, hp0, hp1, hp2, hphi, hpi]
    norm_num

end Papers.arxiv_2309_01080
