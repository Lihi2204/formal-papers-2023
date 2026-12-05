module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PaperLib.Analysis.Wave.LorentzianEnergyMomentum
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.Covariance
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minkowski Spacetime, Pauli Four-Matrices, Double Cover, and Pure Boosts

This module establishes the spacetime and Lorentz-group kinematics for the formalization of
Zixuan Feng, *Spin Statistics and Field Equations for any Spin* (`arXiv:2304.11394v1`).

We use the mostly-plus Minkowski metric `g = diag(-1, 1, 1, 1)` realized via
`TauCeti.minkowskiDual 3` (which matches `-TauCeti.realCliffordForm 1 3`), the Pauli
four-matrices `σ^μ = (I, σ₁, σ₂, σ₃)` and `σ̄^μ = (I, -σ₁, -σ₂, -σ₃)` built directly on
`TauCeti.pauli`, the double cover `SL(2, ℂ) → SO⁺(1, 3)` connected to `TauCeti.diracLorentz` and
`TauCeti.SU2.toSO3`, the standard Hermitian pure Lorentz boost `L(p) ∈ SL(2, ℂ)`, the Wigner
little-group rotation `W(Λ, p) ∈ SU(2)`, and the equal-time frame lemma for spacelike separations.

## Main declarations

* `minkowskiMetric`, `minkowskiDot`, `minkowskiSq`, `lowerIndex`: mostly-plus metric
  `diag(-1, 1, 1, 1)` on `Fin 4 → ℝ` and index lowering.
* `OnMassShell`, `massShellEnergy`, `massShellVec`, `restMomentum`, `IsSpacelike`: mass-shell and
  spacelike kinematics for mass `m > 0`.
* `sigma4`, `sigmaBar4`, `vecToHermitian`, `hermitianToVec`: Pauli four-matrices and the linear
  isomorphism between `ℝ⁴` and `2 × 2` Hermitian matrices.
* `lorentzMatrix`: the double cover homomorphism `SL(2, ℂ) →* Matrix (Fin 4) (Fin 4) ℝ`, with
  Minkowski preservation, properness (`det = 1`), orthochronous property (`Λ 0 0 ≥ 1`), `SU(2)`
  restriction to `TauCeti.SU2.toSO3`, and Pauli four-matrix covariance.
* `pureBoost`, `wignerRotation`: the Hermitian pure boost `L(p) ∈ SL(2, ℂ)` mapping `(m, 0)` to
  `(E(p), p)` and the Wigner rotation `W(Λ, p) ∈ SU(2)`.
* `exists_lorentz_time_eq_zero_of_spacelike`: every spacelike four-vector can be boosted into the
  hyperplane `x⁰ = 0`.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 1 (`L148–L192`): `SL(2, ℂ)` action on Minkowski space, pure boost `L(p)`, and Wigner
    rotation `W(Λ, p) ∈ SU(2)`.
  * Section 2.2 (`L376–L420`): Pauli four-matrices `σ^μ` and `σ̄^μ` and their `SL(2, ℂ)`
    transformation laws.
  * Section 3 (`L607–L620`): boost of any spacelike vector `x - y` to `x⁰ = y⁰`.
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2304_11394

/-! ### 1. Minkowski Metric and Mass-Shell Kinematics -/

/-- The mostly-plus Minkowski metric tensor `g = diag(-1, 1, 1, 1)` on `Fin 4`, built from
`TauCeti.minkowskiDual 3`. -/
@[expose] def minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (TauCeti.minkowskiDual 3)

/-- Definitional unfolding of `minkowskiMetric`. -/
theorem minkowskiMetric_def : minkowskiMetric = Matrix.of (TauCeti.minkowskiDual 3) := rfl

@[simp]
theorem minkowskiMetric_apply (μ ν : Fin 4) :
    minkowskiMetric μ ν = TauCeti.minkowskiDual 3 μ ν := rfl

@[simp]
theorem minkowskiMetric_transpose : minkowskiMetricᵀ = minkowskiMetric := by
  ext μ ν
  exact TauCeti.minkowskiDual_symm ν μ

@[simp]
theorem minkowskiMetric_mul_self : minkowskiMetric * minkowskiMetric = 1 := by
  ext μ ν
  simpa [Matrix.mul_apply, Matrix.one_apply] using TauCeti.minkowskiDual_mul_minkowskiDual μ ν

/-- The Minkowski bilinear pairing `g(x, y) = -x⁰ y⁰ + x¹ y¹ + x² y² + x³ y³`. -/
def minkowskiDot (x y : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiMetric μ ν * x μ * y ν

/-- Explicit coordinate formula for `minkowskiDot`. -/
theorem minkowskiDot_eq (x y : Fin 4 → ℝ) :
    minkowskiDot x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp only [minkowskiDot, minkowskiMetric_apply, Fin.sum_univ_four, TauCeti.minkowskiDual_def]
  norm_num

/-- Symmetry of the Minkowski inner product. -/
theorem minkowskiDot_comm (x y : Fin 4 → ℝ) : minkowskiDot x y = minkowskiDot y x := by
  rw [minkowskiDot_eq, minkowskiDot_eq]
  ring

/-- The Minkowski quadratic form `x² = -(x⁰)² + (x¹)² + (x²)² + (x³)²`. -/
def minkowskiSq (x : Fin 4 → ℝ) : ℝ :=
  minkowskiDot x x

/-- Explicit coordinate formula for `minkowskiSq`. -/
theorem minkowskiSq_eq (x : Fin 4 → ℝ) :
    minkowskiSq x = -(x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  rw [minkowskiSq, minkowskiDot_eq]
  ring

/-- `minkowskiSq` is minus `TauCeti.realCliffordForm 1 3`. -/
theorem minkowskiSq_eq_neg_realCliffordForm (x : Fin 4 → ℝ) :
    minkowskiSq x = -TauCeti.realCliffordForm 1 3 x := by
  rw [minkowskiSq_eq, TauCeti.realCliffordForm_one_three_apply]
  ring

/-- Index lowering `p_μ = g_{μν} p^ν`, sending `(p⁰, p¹, p², p³)` to `(-p⁰, p¹, p², p³)`. -/
def lowerIndex (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  minkowskiMetric *ᵥ p

/-- Explicit component evaluation of `lowerIndex`. -/
theorem lowerIndex_apply (p : Fin 4 → ℝ) (μ : Fin 4) :
    lowerIndex p μ = if μ = 0 then -p 0 else p μ := by
  fin_cases μ <;>
    simp [lowerIndex, Matrix.mulVec, dotProduct, Fin.sum_univ_four, TauCeti.minkowskiDual_def]

@[simp]
theorem lowerIndex_zero (p : Fin 4 → ℝ) : lowerIndex p 0 = -p 0 := by
  simp [lowerIndex_apply]

@[simp]
theorem lowerIndex_succ (p : Fin 4 → ℝ) (i : Fin 3) : lowerIndex p i.succ = p i.succ := by
  simp [lowerIndex_apply]

@[simp]
theorem lowerIndex_lowerIndex (p : Fin 4 → ℝ) : lowerIndex (lowerIndex p) = p := by
  simp [lowerIndex, Matrix.mulVec_mulVec]

/-- The Minkowski inner product written via lowered indices: `p · x = ∑ μ, p_μ x^μ`. -/
theorem minkowskiDot_eq_sum_lower (p x : Fin 4 → ℝ) :
    minkowskiDot p x = ∑ μ : Fin 4, lowerIndex p μ * x μ := by
  rw [minkowskiDot_eq, Fin.sum_univ_four]
  simp [lowerIndex_apply]

/-- Spatial projection `p ↦ (p¹, p², p³)` of a four-vector. -/
def spatialPart (p : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![p 1, p 2, p 3]

@[simp]
theorem spatialPart_apply_zero (p : Fin 4 → ℝ) : spatialPart p 0 = p 1 := by simp [spatialPart]

@[simp]
theorem spatialPart_apply_one (p : Fin 4 → ℝ) : spatialPart p 1 = p 2 := by simp [spatialPart]

@[simp]
theorem spatialPart_apply_two (p : Fin 4 → ℝ) : spatialPart p 2 = p 3 := by simp [spatialPart]

/-- Squared Euclidean norm of a spatial 3-vector `p ⬝ᵥ p = (p₀)² + (p₁)² + (p₂)²`. -/
private theorem spatial_dotProduct_self (p : Fin 3 → ℝ) :
    p ⬝ᵥ p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three, sq]

/-- On-shell energy `E_m(p) = √(p² + m²)` for a massive particle of mass `m` and 3-momentum `p`. -/
def massShellEnergy (m : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (p ⬝ᵥ p + m ^ 2)

/-- Definitional unfolding of `massShellEnergy`. -/
theorem massShellEnergy_def (m : ℝ) (p : Fin 3 → ℝ) :
    massShellEnergy m p = Real.sqrt (p ⬝ᵥ p + m ^ 2) := by rfl

/-- The squared on-shell energy equals `p ⬝ᵥ p + m²`. -/
theorem massShellEnergy_sq (m : ℝ) (p : Fin 3 → ℝ) :
    (massShellEnergy m p) ^ 2 = p ⬝ᵥ p + m ^ 2 := by
  rw [massShellEnergy_def, Real.sq_sqrt]
  rw [spatial_dotProduct_self]
  positivity

/-- On-shell energy is strictly positive when `m > 0`. -/
theorem massShellEnergy_pos {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    0 < massShellEnergy m p := by
  rw [massShellEnergy_def]
  apply Real.sqrt_pos.mpr
  rw [spatial_dotProduct_self]
  positivity

/-- On-shell energy is at least `m` when `m ≥ 0`. -/
theorem le_massShellEnergy {m : ℝ} (hm : 0 ≤ m) (p : Fin 3 → ℝ) :
    m ≤ massShellEnergy m p := by
  rw [massShellEnergy_def]
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm).symm
    _ ≤ Real.sqrt (p ⬝ᵥ p + m ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [spatial_dotProduct_self]
        nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

@[simp]
theorem massShellEnergy_zero {m : ℝ} (hm : 0 ≤ m) : massShellEnergy m 0 = m := by
  simp [massShellEnergy_def, Real.sqrt_sq hm]

/-- The future-directed on-shell four-momentum `(√(p² + m²), p)` for mass `m`. -/
def massShellVec (m : ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![massShellEnergy m p, p 0, p 1, p 2]

@[simp]
theorem massShellVec_zero_coord (m : ℝ) (p : Fin 3 → ℝ) :
    massShellVec m p 0 = massShellEnergy m p := by simp [massShellVec]

@[simp]
theorem spatialPart_massShellVec (m : ℝ) (p : Fin 3 → ℝ) :
    spatialPart (massShellVec m p) = p := by
  ext i
  fin_cases i <;> simp [massShellVec]

/-- The rest-frame four-momentum `(m, 0, 0, 0)`. -/
def restMomentum (m : ℝ) : Fin 4 → ℝ :=
  ![m, 0, 0, 0]

@[simp]
theorem massShellVec_zero {m : ℝ} (hm : 0 ≤ m) : massShellVec m 0 = restMomentum m := by
  ext μ
  fin_cases μ <;> simp [massShellVec, restMomentum, massShellEnergy_zero hm]

/-- Predicate characterizing the positive-energy mass shell `p⁰ > 0` and `p² = -m²`. -/
def OnMassShell (m : ℝ) (p : Fin 4 → ℝ) : Prop :=
  0 < p 0 ∧ minkowskiSq p = -(m ^ 2)

@[simp]
theorem onMassShell_iff (m : ℝ) (p : Fin 4 → ℝ) :
    OnMassShell m p ↔ 0 < p 0 ∧ minkowskiSq p = -(m ^ 2) := Iff.rfl

/-- Every `massShellVec m p` lies on the positive-energy mass shell for `m > 0`. -/
theorem onMassShell_massShellVec {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    OnMassShell m (massShellVec m p) := by
  refine ⟨massShellEnergy_pos hm p, ?_⟩
  rw [minkowskiSq_eq]
  have hsq := massShellEnergy_sq m p
  rw [spatial_dotProduct_self] at hsq
  have h0 : massShellVec m p 0 = massShellEnergy m p := rfl
  have h1 : massShellVec m p 1 = p 0 := rfl
  have h2 : massShellVec m p 2 = p 1 := rfl
  have h3 : massShellVec m p 3 = p 2 := rfl
  rw [h0, h1, h2, h3]
  linarith

/-- Every four-vector on the positive-energy mass shell equals `massShellVec m (spatialPart p)`. -/
theorem eq_massShellVec_of_onMassShell {m : ℝ} {p : Fin 4 → ℝ} (hp : OnMassShell m p) :
    p = massShellVec m (spatialPart p) := by
  obtain ⟨h0, hsq⟩ := hp
  have hE : p 0 = massShellEnergy m (spatialPart p) := by
    rw [massShellEnergy_def, spatial_dotProduct_self]
    rw [minkowskiSq_eq] at hsq
    have hp0 : (p 0) ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 + m ^ 2 := by linarith
    simpa [spatialPart, hp0] using (Real.sqrt_sq h0.le).symm
  ext μ
  fin_cases μ <;> simp [massShellVec, spatialPart, hE]

/-- Predicate characterizing spacelike four-vectors `x² > 0` in signature `(-, +, +, +)`. -/
def IsSpacelike (x : Fin 4 → ℝ) : Prop :=
  0 < minkowskiSq x

@[simp]
theorem isSpacelike_iff (x : Fin 4 → ℝ) : IsSpacelike x ↔ 0 < minkowskiSq x := Iff.rfl

/-! ### 2. Pauli Four-Matrices and the Hermitian Matrix Model of `ℝ⁴` -/

/-- The Pauli four-matrices `σ^μ = (I, σ₁, σ₂, σ₃)` built from `TauCeti.pauli`. -/
def sigma4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, pauli (Pi.single 0 1), pauli (Pi.single 1 1), pauli (Pi.single 2 1)]

/-- The barred Pauli four-matrices `σ̄^μ = (I, -σ₁, -σ₂, -σ₃)`. -/
def sigmaBar4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, -pauli (Pi.single 0 1), -pauli (Pi.single 1 1), -pauli (Pi.single 2 1)]

@[simp] theorem sigma4_zero : sigma4 0 = 1 := by simp [sigma4]
@[simp] theorem sigma4_one : sigma4 1 = pauli (Pi.single 0 1) := by simp [sigma4]
@[simp] theorem sigma4_two : sigma4 2 = pauli (Pi.single 1 1) := by simp [sigma4]
@[simp] theorem sigma4_three : sigma4 3 = pauli (Pi.single 2 1) := by simp [sigma4]

@[simp] theorem sigmaBar4_zero : sigmaBar4 0 = 1 := by simp [sigmaBar4]
@[simp] theorem sigmaBar4_one : sigmaBar4 1 = -pauli (Pi.single 0 1) := by simp [sigmaBar4]
@[simp] theorem sigmaBar4_two : sigmaBar4 2 = -pauli (Pi.single 1 1) := by simp [sigmaBar4]
@[simp] theorem sigmaBar4_three : sigmaBar4 3 = -pauli (Pi.single 2 1) := by simp [sigmaBar4]

/-- Every `σ^μ` is Hermitian. -/
theorem isHermitian_sigma4 (μ : Fin 4) : (sigma4 μ).IsHermitian := by
  fin_cases μ
  · exact Matrix.isHermitian_one
  · exact isHermitian_pauli _
  · exact isHermitian_pauli _
  · exact isHermitian_pauli _

/-- Every `σ̄^μ` is Hermitian. -/
theorem isHermitian_sigmaBar4 (μ : Fin 4) : (sigmaBar4 μ).IsHermitian := by
  fin_cases μ
  · exact Matrix.isHermitian_one
  · exact (isHermitian_pauli _).neg
  · exact (isHermitian_pauli _).neg
  · exact (isHermitian_pauli _).neg

/-- Real-linear embedding `v ↦ v⁰ I - v · σ = -v_μ σ^μ = v^μ σ̄^μ` of `ℝ⁴` into `2 × 2`
complex matrices, whose range is the real subspace of Hermitian matrices. -/
def vecToHermitian : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := (v 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli (spatialPart v)
  map_add' u v := by
    have hsp : spatialPart (u + v) = spatialPart u + spatialPart v := by
      ext i; fin_cases i <;> rfl
    rw [hsp, map_add]
    ext i j
    simp [Complex.ofReal_add]
    ring
  map_smul' c v := by
    have hsp : spatialPart (c • v) = c • spatialPart v := by
      ext i; fin_cases i <;> rfl
    rw [hsp, map_smul]
    ext i j
    simp [Complex.real_smul]
    ring

/-- Defining formula for `vecToHermitian`. -/
theorem vecToHermitian_apply (v : Fin 4 → ℝ) :
    vecToHermitian v = (v 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli (spatialPart v) := by
  rfl

/-- `vecToHermitian v = -∑ μ, v_μ σ^μ`. -/
theorem vecToHermitian_eq_neg_sum_lower_sigma4 (v : Fin 4 → ℝ) :
    vecToHermitian v = -∑ μ : Fin 4, (lowerIndex v μ : ℂ) • sigma4 μ := by
  rw [vecToHermitian_apply, Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma4, lowerIndex_apply, pauli_apply, spatialPart] <;> ring

/-- `vecToHermitian v = ∑ μ, v^μ σ̄^μ`. -/
theorem vecToHermitian_eq_sum_sigmaBar4 (v : Fin 4 → ℝ) :
    vecToHermitian v = ∑ μ : Fin 4, (v μ : ℂ) • sigmaBar4 μ := by
  rw [vecToHermitian_apply, Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaBar4, pauli_apply, spatialPart] <;> ring

/-- `vecToHermitian v` is Hermitian for every `v : Fin 4 → ℝ`. -/
theorem isHermitian_vecToHermitian (v : Fin 4 → ℝ) : (vecToHermitian v).IsHermitian := by
  rw [vecToHermitian_apply]
  refine Matrix.IsHermitian.sub ?_ (isHermitian_pauli _)
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Real-linear inverse map `H ↦ (Re(tr H)/2, -Re H₁₀, -Im H₁₀, (Re H₁₁ - Re H₀₀)/2)` recovering
four-vector coordinates from any Hermitian `2 × 2` matrix. -/
def hermitianToVec : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun H :=
    ![((H 0 0).re + (H 1 1).re) / 2, -(H 1 0).re, -(H 1 0).im, ((H 1 1).re - (H 0 0).re) / 2]
  map_add' A B := by
    ext μ
    fin_cases μ <;> simp <;> ring
  map_smul' c A := by
    ext μ
    fin_cases μ <;> simp [Complex.real_smul] <;> ring

/-- Defining formula for `hermitianToVec`. -/
theorem hermitianToVec_apply (H : Matrix (Fin 2) (Fin 2) ℂ) :
    hermitianToVec H =
      ![((H 0 0).re + (H 1 1).re) / 2, -(H 1 0).re, -(H 1 0).im,
        ((H 1 1).re - (H 0 0).re) / 2] := by rfl

@[simp]
theorem hermitianToVec_vecToHermitian (v : Fin 4 → ℝ) :
    hermitianToVec (vecToHermitian v) = v := by
  ext μ
  fin_cases μ <;> simp [hermitianToVec_apply, vecToHermitian_apply, pauli_apply, spatialPart]

/-- `vecToHermitian` is injective. -/
theorem vecToHermitian_injective : Function.Injective vecToHermitian :=
  Function.LeftInverse.injective hermitianToVec_vecToHermitian

/-- `vecToHermitian` inverts `hermitianToVec` on Hermitian matrices. -/
theorem vecToHermitian_hermitianToVec {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    vecToHermitian (hermitianToVec H) = H := by
  have h01 : H 0 1 = conj (H 1 0) := by simpa using (congrFun₂ hH 0 1).symm
  have h00im : (H 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun₂ hH 0 0)
    simp only [conjTranspose_apply, star_def, conj_im] at h
    linarith
  have h11im : (H 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun₂ hH 1 1)
    simp only [conjTranspose_apply, star_def, conj_im] at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [vecToHermitian_apply, hermitianToVec_apply, pauli_apply, spatialPart, h01, h00im,
      h11im] <;> ring

/-- Determinant of `vecToHermitian v` equals `-v²` (the `(1, 3)` quadratic form). -/
theorem det_vecToHermitian (v : Fin 4 → ℝ) :
    (vecToHermitian v).det = (-minkowskiSq v : ℝ) := by
  rw [vecToHermitian_apply, minkowskiSq_eq, pauli_apply, spatialPart, Matrix.det_fin_two]
  apply Complex.ext
  · simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      sq]
    ring
  · simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      sq]
    ring

/-- Adjugate of `vecToHermitian v` is `v⁰ I + v · σ = ∑ μ, v^μ σ^μ`. -/
theorem adjugate_vecToHermitian (v : Fin 4 → ℝ) :
    Matrix.adjugate (vecToHermitian v) =
      (v 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauli (spatialPart v) := by
  rw [vecToHermitian_apply, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply, spatialPart, sub_eq_add_neg]

/-- `adjugate (vecToHermitian v) = ∑ μ, v^μ σ^μ`. -/
theorem adjugate_vecToHermitian_eq_sum_sigma4 (v : Fin 4 → ℝ) :
    Matrix.adjugate (vecToHermitian v) = ∑ μ : Fin 4, (v μ : ℂ) • sigma4 μ := by
  rw [adjugate_vecToHermitian, Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma4, pauli_apply, spatialPart, sub_eq_add_neg, add_assoc]

/-- `vecToHermitian` evaluated on `e_μ` equals `σ̄^μ`. -/
@[simp]
theorem vecToHermitian_single (μ : Fin 4) : vecToHermitian (Pi.single μ 1) = sigmaBar4 μ := by
  rw [vecToHermitian_eq_sum_sigmaBar4]
  simp [Pi.single_apply]

/-! ### 3. The Double Cover `SL(2, ℂ) → SO⁺(1, 3)` -/

/-- Auxiliary real-linear map `v ↦ hermitianToVec (A * vecToHermitian v * Aᴴ)` for
`A ∈ SL(2, ℂ)`. -/
private def lorentzLin (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  hermitianToVec ∘ₗ LinearMap.mulLeft ℝ (A : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
    LinearMap.mulRight ℝ ((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∘ₗ vecToHermitian

private theorem isHermitian_mul_vecToHermitian_mul_conjTranspose
    (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    (A * vecToHermitian v * Aᴴ).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose A (isHermitian_vecToHermitian v)

/-- The double cover homomorphism `Λ : SL(2, ℂ) →* Matrix (Fin 4) (Fin 4) ℝ`, characterized by
`vecToHermitian (Λ(A) *ᵥ v) = A * vecToHermitian v * Aᴴ`. -/
def lorentzMatrix : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun A := LinearMap.toMatrix' (lorentzLin A)
  map_one' := by
    refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
    rw [LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    simp [lorentzLin]
  map_mul' A B := by
    refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
    rw [LinearMap.toMatrix'_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    simp only [lorentzLin, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
    rw [← Matrix.mul_assoc (B : Matrix (Fin 2) (Fin 2) ℂ) (vecToHermitian v),
      vecToHermitian_hermitianToVec (isHermitian_mul_vecToHermitian_mul_conjTranspose B.1 v)]
    simp [Matrix.mul_assoc]

/-- Fundamental intertwining identity of the double cover:
`vecToHermitian (lorentzMatrix A *ᵥ v) = A * vecToHermitian v * Aᴴ`. -/
theorem vecToHermitian_lorentzMatrix_mulVec (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v : Fin 4 → ℝ) :
    vecToHermitian (lorentzMatrix A *ᵥ v) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * vecToHermitian v * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have h1 : lorentzMatrix A *ᵥ v = lorentzLin A v := by
    change LinearMap.toMatrix' (lorentzLin A) *ᵥ v = lorentzLin A v
    exact LinearMap.toMatrix'_mulVec (lorentzLin A) v
  rw [h1]
  simp only [lorentzLin, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    ← Matrix.mul_assoc]
  exact vecToHermitian_hermitianToVec (isHermitian_mul_vecToHermitian_mul_conjTranspose A.1 v)

/-- Uniqueness characterization of `lorentzMatrix A`. -/
theorem lorentzMatrix_eq_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {M : Matrix (Fin 4) (Fin 4) ℝ} :
    lorentzMatrix A = M ↔ ∀ v, vecToHermitian (M *ᵥ v) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * vecToHermitian v * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  refine ⟨fun h v ↦ h ▸ vecToHermitian_lorentzMatrix_mulVec A v, fun h ↦ ?_⟩
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ vecToHermitian_injective ?_
  rw [vecToHermitian_lorentzMatrix_mulVec, h]

/-- `lorentzMatrix A` preserves the Minkowski quadratic form. -/
theorem minkowskiSq_lorentzMatrix_mulVec (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    minkowskiSq (lorentzMatrix A *ᵥ v) = minkowskiSq v := by
  have hdet := congrArg Matrix.det (vecToHermitian_lorentzMatrix_mulVec A v)
  rw [det_vecToHermitian, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    Matrix.SpecialLinearGroup.det_coe, det_vecToHermitian] at hdet
  simp only [star_one, one_mul, mul_one, Complex.ofReal_inj, neg_inj] at hdet
  exact hdet

/-- `lorentzMatrix A` preserves the Minkowski inner product. -/
theorem minkowskiDot_lorentzMatrix_mulVec (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (u v : Fin 4 → ℝ) :
    minkowskiDot (lorentzMatrix A *ᵥ u) (lorentzMatrix A *ᵥ v) = minkowskiDot u v := by
  have hpol (x y : Fin 4 → ℝ) :
      minkowskiSq (x + y) - minkowskiSq x - minkowskiSq y = 2 * minkowskiDot x y := by
    rw [minkowskiSq_eq, minkowskiSq_eq, minkowskiSq_eq, minkowskiDot_eq]
    simp only [Pi.add_apply]
    ring
  have h1 := minkowskiSq_lorentzMatrix_mulVec A (u + v)
  rw [Matrix.mulVec_add] at h1
  have h2 := minkowskiSq_lorentzMatrix_mulVec A u
  have h3 := minkowskiSq_lorentzMatrix_mulVec A v
  linarith [hpol (lorentzMatrix A *ᵥ u) (lorentzMatrix A *ᵥ v), hpol u v]

/-- Matrix Lorentz identity `Λᵀ g Λ = g`. -/
theorem transpose_lorentzMatrix_mul_metric_mul (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (lorentzMatrix A)ᵀ * minkowskiMetric * lorentzMatrix A = minkowskiMetric := by
  ext μ ν
  have h := minkowskiDot_lorentzMatrix_mulVec A (Pi.single μ 1) (Pi.single ν 1)
  have hL : minkowskiDot (lorentzMatrix A *ᵥ Pi.single μ 1) (lorentzMatrix A *ᵥ Pi.single ν 1) =
      ((lorentzMatrix A)ᵀ * minkowskiMetric * lorentzMatrix A) μ ν := by
    simp only [minkowskiDot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, minkowskiMetric_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [TauCeti.minkowskiDual_symm β α]
    ring
  have hR : minkowskiDot (Pi.single μ 1) (Pi.single ν 1) = minkowskiMetric μ ν := by
    simp [minkowskiDot, Pi.single_apply]
  rw [← hL, ← hR, h]

/-- Inverse Lorentz identity `Λ⁻¹ = g Λᵀ g`. -/
theorem lorentzMatrix_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    lorentzMatrix A⁻¹ = minkowskiMetric * (lorentzMatrix A)ᵀ * minkowskiMetric := by
  have hinv : lorentzMatrix A * lorentzMatrix A⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  calc lorentzMatrix A⁻¹
      = 1 * lorentzMatrix A⁻¹ := (Matrix.one_mul _).symm
    _ = (minkowskiMetric * minkowskiMetric) * lorentzMatrix A⁻¹ := by rw [minkowskiMetric_mul_self]
    _ = minkowskiMetric * ((lorentzMatrix A)ᵀ * minkowskiMetric * lorentzMatrix A) *
          lorentzMatrix A⁻¹ := by rw [transpose_lorentzMatrix_mul_metric_mul, Matrix.mul_assoc]
    _ = minkowskiMetric * (lorentzMatrix A)ᵀ * minkowskiMetric *
          (lorentzMatrix A * lorentzMatrix A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = minkowskiMetric * (lorentzMatrix A)ᵀ * minkowskiMetric := by rw [hinv, Matrix.mul_one]

/-- `lorentzMatrix A` is orthochronous: `(lorentzMatrix A) 0 0 ≥ 1`. -/
theorem one_le_lorentzMatrix_zero_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    1 ≤ lorentzMatrix A 0 0 := by
  have hv := vecToHermitian_lorentzMatrix_mulVec A (Pi.single 0 1)
  have h0 : lorentzMatrix A 0 0 =
      (((A.1 0 0 * conj (A.1 0 0) + A.1 0 1 * conj (A.1 0 1)) +
        (A.1 1 0 * conj (A.1 1 0) + A.1 1 1 * conj (A.1 1 1))) / 2).re := by
    have hrec := congrArg (fun H ↦ hermitianToVec H 0) hv
    rw [hermitianToVec_vecToHermitian] at hrec
    simpa [Matrix.mulVec_single_one, vecToHermitian_single, hermitianToVec_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using hrec
  have hsum : lorentzMatrix A 0 0 =
      (Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1) +
        Complex.normSq (A.1 1 0) + Complex.normSq (A.1 1 1)) / 2 := by
    rw [h0]
    simp only [Complex.mul_conj, ← Complex.ofReal_add, Complex.div_ofNat_re, Complex.ofReal_re]
    ring
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    have hA := A.2
    rw [Matrix.det_fin_two] at hA
    exact hA
  have h1 : (1 : ℝ) ≤ ‖A.1 0 0‖ * ‖A.1 1 1‖ + ‖A.1 0 1‖ * ‖A.1 1 0‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0‖ := by rw [hdet]
      _ ≤ ‖A.1 0 0 * A.1 1 1‖ + ‖A.1 0 1 * A.1 1 0‖ := norm_sub_le _ _
      _ = ‖A.1 0 0‖ * ‖A.1 1 1‖ + ‖A.1 0 1‖ * ‖A.1 1 0‖ := by rw [norm_mul, norm_mul]
  rw [hsum]
  simp only [Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖A.1 0 0‖ - ‖A.1 1 1‖), sq_nonneg (‖A.1 0 1‖ - ‖A.1 1 0‖)]

/-- Coordinate bridge between `vecToHermitian` and `TauCeti.diracLorentz`. -/
def coordBridge : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 0, -x 3, -x 1, -x 2]
  invFun y := ![y 0, -y 2, -y 3, -y 1]
  map_add' x y := by ext μ; fin_cases μ <;> simp <;> ring
  map_smul' c x := by ext μ; fin_cases μ <;> simp
  left_inv x := by ext μ; fin_cases μ <;> simp
  right_inv y := by ext μ; fin_cases μ <;> simp

private theorem realCliffordThreeOneVectorEquivHermitian_coordBridge (x : Fin 4 → ℝ) :
    (TauCeti.realCliffordThreeOneVectorEquivHermitian (TauCeti.timeFirstToNative (coordBridge x)) :
        Matrix (Fin 2) (Fin 2) ℂ) = vecToHermitian x := by
  rw [TauCeti.realCliffordThreeOneVectorEquivHermitian_timeFirstToNative, vecToHermitian_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordBridge, pauli_apply, spatialPart, sub_eq_add_neg, add_comm]

/-- `lorentzMatrix A` is conjugate to `TauCeti.diracLorentz` on `Spin(3, 1)`
via the fixed spatial coordinate change `coordBridge`. -/
theorem lorentzMatrix_mulVec_eq_diracLorentz (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : Fin 4 → ℝ) :
    lorentzMatrix A *ᵥ x =
      coordBridge.symm (TauCeti.diracLorentz (TauCeti.realSpinThreeOneEquivSpecialLinear.symm A)
        (coordBridge x)) := by
  apply vecToHermitian_injective
  have hcl :
      ((TauCeti.realCliffordThreeOneVectorEquivHermitian
          (TauCeti.timeFirstToNative
            (TauCeti.diracLorentz (TauCeti.realSpinThreeOneEquivSpecialLinear.symm A)
              (coordBridge x))) : Matrix (Fin 2) (Fin 2) ℂ)) =
        vecToHermitian
          (coordBridge.symm
            (TauCeti.diracLorentz (TauCeti.realSpinThreeOneEquivSpecialLinear.symm A)
              (coordBridge x))) := by
    have h0 := realCliffordThreeOneVectorEquivHermitian_coordBridge
      (coordBridge.symm
        (TauCeti.diracLorentz (TauCeti.realSpinThreeOneEquivSpecialLinear.symm A) (coordBridge x)))
    rw [LinearEquiv.apply_symm_apply] at h0
    exact h0
  rw [vecToHermitian_lorentzMatrix_mulVec, ← hcl, TauCeti.timeFirstToNative_diracLorentz,
    TauCeti.realSpinThreeOneEquivSpecialLinear_action, MulEquiv.apply_symm_apply,
    realCliffordThreeOneVectorEquivHermitian_coordBridge]
  rfl

/-- `lorentzMatrix A` is proper: `det (lorentzMatrix A) = 1`. -/
theorem det_lorentzMatrix (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (lorentzMatrix A).det = 1 := by
  let s := TauCeti.realSpinThreeOneEquivSpecialLinear.symm A
  have hlin : Matrix.toLin' (lorentzMatrix A) =
      coordBridge.symm.toLinearMap.comp
        ((TauCeti.diracLorentz s).toLinearMap.comp coordBridge.toLinearMap) := by
    refine LinearMap.ext fun x ↦ ?_
    exact lorentzMatrix_mulVec_eq_diracLorentz A x
  have hdet_dirac : LinearMap.det (TauCeti.diracLorentz s).toLinearMap = 1 := by
    let e := (CliffordAlgebra.spinToSpecialOrthogonal (realCliffordForm 3 1) s :
      (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    have hdir : (TauCeti.diracLorentz s).toLinearMap =
        TauCeti.timeFirstToNative.symm.toLinearMap.comp
          (e.toLinearMap.comp TauCeti.timeFirstToNative.toLinearMap) := by
      refine LinearMap.ext fun x ↦ ?_
      change (TauCeti.diracLorentz s) x =
        TauCeti.timeFirstToNative.symm (e (TauCeti.timeFirstToNative x))
      rw [TauCeti.diracLorentz_apply, CliffordAlgebra.coe_spinToSpecialOrthogonal_apply]
      simp only [CliffordAlgebra.spinGroup_smul_apply]
    have hdet_spin : LinearMap.det e.toLinearMap = 1 := by
      have hmem := (CliffordAlgebra.spinToSpecialOrthogonal (realCliffordForm 3 1) s).2
      rw [QuadraticMap.mem_specialOrthogonalGroup_iff] at hmem
      have h2 := congrArg Units.val hmem.2
      rw [LinearEquiv.coe_det] at h2
      exact h2
    have hcomp : TauCeti.timeFirstToNative.symm.toLinearMap.comp
        TauCeti.timeFirstToNative.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hdir, LinearMap.det_comp, LinearMap.det_comp, hdet_spin, one_mul,
      ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hcompc : coordBridge.symm.toLinearMap.comp coordBridge.toLinearMap = LinearMap.id := by
    ext x; simp
  rw [← LinearMap.det_toLin', hlin, LinearMap.det_comp, LinearMap.det_comp, hdet_dirac, one_mul,
    ← LinearMap.det_comp, hcompc, LinearMap.det_id]

/-- Restriction of `lorentzMatrix` to `SU(2)` is block-diagonal with `TauCeti.SU2.toSO3`. -/
theorem lorentzMatrix_toSL_mulVec (U : TauCeti.SU2) (v : Fin 4 → ℝ) :
    lorentzMatrix (Matrix.specialUnitaryGroup.toSL U) *ᵥ v =
      ![v 0, ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart v) 0,
        ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart v) 1,
        ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart v) 2] := by
  apply vecToHermitian_injective
  rw [vecToHermitian_lorentzMatrix_mulVec, vecToHermitian_apply, vecToHermitian_apply]
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
  have hrot := TauCeti.pauli_pauliRotation_mulVec
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U) (spatialPart v)
  have hsp : spatialPart ![v 0,
      ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart v) 0,
      ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart v) 1,
      ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart v) 2] =
      (TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart v := by
    ext i; fin_cases i <;> rfl
  rw [hsp, TauCeti.SU2.coe_toSO3, hrot]
  simp only [Matrix.specialUnitaryGroup.coe_toSL, Submonoid.coe_inclusion,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  rfl

/-- `SU(2)` fixes the rest momentum `(m, 0, 0, 0)`. -/
theorem lorentzMatrix_toSL_restMomentum (U : TauCeti.SU2) (m : ℝ) :
    lorentzMatrix (Matrix.specialUnitaryGroup.toSL U) *ᵥ restMomentum m = restMomentum m := by
  rw [lorentzMatrix_toSL_mulVec]
  have hsp : spatialPart (restMomentum m) = 0 := by ext i; fin_cases i <;> rfl
  rw [hsp, Matrix.mulVec_zero]
  ext μ; fin_cases μ <;> rfl

/-- `lorentzMatrix A` fixes `e₀ = (1, 0, 0, 0)` if and only if `A ∈ SU(2)`. -/
theorem lorentzMatrix_fix_e0_iff_mem_SU2 (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    lorentzMatrix A *ᵥ Pi.single 0 1 = Pi.single 0 1 ↔
      (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · intro h
    have hv := congrArg vecToHermitian h
    rw [vecToHermitian_lorentzMatrix_mulVec, vecToHermitian_single, sigmaBar4_zero,
      Matrix.mul_one] at hv
    exact ⟨hv, A.2⟩
  · rintro ⟨hU, _⟩
    apply vecToHermitian_injective
    rw [vecToHermitian_lorentzMatrix_mulVec, vecToHermitian_single, sigmaBar4_zero,
      Matrix.mul_one]
    exact hU

/-- Transformation law for `σ̄^μ` under `A ↦ A σ̄^μ Aᴴ`:
`A * σ̄^μ * Aᴴ = ∑ ν, Λ(A)^ν_μ σ̄^ν`. -/
theorem mul_sigmaBar4_mul_conjTranspose (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : Fin 4) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) * sigmaBar4 μ * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ ν : Fin 4, (lorentzMatrix A ν μ : ℂ) • sigmaBar4 ν := by
  have hv := vecToHermitian_lorentzMatrix_mulVec A (Pi.single μ 1)
  rw [vecToHermitian_single, vecToHermitian_eq_sum_sigmaBar4] at hv
  simpa [Matrix.mulVec_single_one] using hv.symm

/-- **Covariance of Pauli four-matrices `σ^μ`** (Section 2.2 of `arXiv:2304.11394v1`):
`A * σ^μ * Aᴴ = ∑ ν, (Λ(A)⁻¹)^μ_ν σ^ν`. -/
theorem mul_sigma4_mul_conjTranspose (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : Fin 4) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) * sigma4 μ * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ ν : Fin 4, (lorentzMatrix A⁻¹ μ ν : ℂ) • sigma4 ν := by
  have hbar := mul_sigmaBar4_mul_conjTranspose A μ
  have hrel (α : Fin 4) : sigma4 α = (minkowskiMetric α α : ℂ) • (-sigmaBar4 α) := by
    fin_cases α <;> simp [sigma4, sigmaBar4, minkowskiMetric, TauCeti.minkowskiDual_def]
  have hinv_entry (ν : Fin 4) : lorentzMatrix A⁻¹ μ ν =
      minkowskiMetric μ μ * lorentzMatrix A ν μ * minkowskiMetric ν ν := by
    have hinv := congrFun₂ (lorentzMatrix_inv A) μ ν
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      minkowskiMetric_apply, TauCeti.minkowskiDual_def]
    fin_cases μ <;> fin_cases ν <;> simp
  rw [hrel μ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, hbar,
    smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hrel ν, hinv_entry ν]
  have hνsq : (minkowskiMetric ν ν : ℂ) * (minkowskiMetric ν ν : ℂ) = 1 := by
    fin_cases ν <;> simp [minkowskiMetric, TauCeti.minkowskiDual_def]
  push_cast
  rw [smul_neg, ← neg_smul, smul_smul, smul_neg, ← neg_smul, smul_smul]
  congr 1
  calc -(minkowskiMetric μ μ : ℂ) * (lorentzMatrix A ν μ : ℂ)
      = (-(minkowskiMetric μ μ : ℂ) * (lorentzMatrix A ν μ : ℂ)) * 1 := (mul_one _).symm
    _ = (-(minkowskiMetric μ μ : ℂ) * (lorentzMatrix A ν μ : ℂ)) *
          ((minkowskiMetric ν ν : ℂ) * (minkowskiMetric ν ν : ℂ)) := by rw [hνsq]
    _ = -((minkowskiMetric μ μ : ℂ) * (lorentzMatrix A ν μ : ℂ) * (minkowskiMetric ν ν : ℂ)) *
          (minkowskiMetric ν ν : ℂ) := by ring

/-- **Covariance of barred Pauli four-matrices `σ̄^μ`** under `D^{0, 1/2}(A) = (Aᴴ)⁻¹`:
`(Aᴴ)⁻¹ * σ̄^μ * A⁻¹ = ∑ ν, (Λ(A)⁻¹)^μ_ν σ̄^ν`. -/
theorem inv_conjTranspose_mul_sigmaBar4_mul_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (μ : Fin 4) :
    ((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)⁻¹ * sigmaBar4 μ * (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      ∑ ν : Fin 4, (lorentzMatrix A⁻¹ μ ν : ℂ) • sigmaBar4 ν := by
  have hAinv : (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = Matrix.adjugate A.1 := by
    rw [Matrix.inv_def, A.2, Ring.inverse_one, one_smul]
  have hAhinv : ((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)⁻¹ = Matrix.adjugate A.1ᴴ := by
    rw [← Matrix.conjTranspose_nonsing_inv, hAinv, Matrix.adjugate_conjTranspose]
  have hadj_sigma4 (α : Fin 4) : Matrix.adjugate (sigma4 α) = sigmaBar4 α := by
    fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigma4, sigmaBar4, pauli_apply])
  have hadj_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix.adjugate (M + N) = Matrix.adjugate M + Matrix.adjugate N := by
    rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hadj_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix.adjugate (c • M) = c • Matrix.adjugate M := by
    rw [Matrix.adjugate_smul, Fintype.card_fin, pow_one]
  have h1 := congrArg Matrix.adjugate (mul_sigma4_mul_conjTranspose A μ)
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj_sigma4] at h1
  have hlin : Matrix.adjugate (∑ ν : Fin 4, (lorentzMatrix A⁻¹ μ ν : ℂ) • sigma4 ν) =
      ∑ ν : Fin 4, (lorentzMatrix A⁻¹ μ ν : ℂ) • sigmaBar4 ν := by
    simp only [Fin.sum_univ_four, hadj_add, hadj_smul, hadj_sigma4]
  rw [hlin] at h1
  rw [Matrix.mul_assoc]
  exact hAhinv ▸ hAinv ▸ h1

/-! ### 4. Standard Pure Lorentz Boost and Wigner Rotation -/

/-- The Hermitian `2 × 2` matrix of the standard pure Lorentz boost `L(p)` for mass `m > 0`
and spatial momentum `p : Fin 3 → ℝ`:
`L(p) = ((E + m) I - p · σ) / √(2 m (E + m))`. -/
def pureBoostMatrix (m : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (2 * m * (massShellEnergy m p + m)))⁻¹ : ℂ) •
    (((massShellEnergy m p + m : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli p)

/-- Definitional unfolding of `pureBoostMatrix`. -/
theorem pureBoostMatrix_def (m : ℝ) (p : Fin 3 → ℝ) :
    pureBoostMatrix m p =
      ((Real.sqrt (2 * m * (massShellEnergy m p + m)))⁻¹ : ℂ) •
        (((massShellEnergy m p + m : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli p) := by
  rfl

/-- Determinant of `pureBoostMatrix m p` equals `1` for `m > 0`. -/
theorem det_pureBoostMatrix {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (pureBoostMatrix m p).det = 1 := by
  have hE : 0 < massShellEnergy m p := massShellEnergy_pos hm p
  have hEm : 0 < 2 * m * (massShellEnergy m p + m) := by positivity
  have hsq : (massShellEnergy m p) ^ 2 = p ⬝ᵥ p + m ^ 2 := massShellEnergy_sq m p
  have hdet0 :
      (((massShellEnergy m p + m : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli p).det =
        ((2 * m * (massShellEnergy m p + m) : ℝ) : ℂ) := by
    have hv : (((massShellEnergy m p + m : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli p) =
        vecToHermitian ![massShellEnergy m p + m, p 0, p 1, p 2] := by
      rw [vecToHermitian_apply]
      congr 2
      ext i; fin_cases i <;> rfl
    rw [hv, det_vecToHermitian, minkowskiSq_eq]
    rw [spatial_dotProduct_self] at hsq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
    have halg : -(-(massShellEnergy m p + m) ^ 2 + (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) =
        2 * m * (massShellEnergy m p + m) := by linarith
    exact_mod_cast halg
  rw [pureBoostMatrix, Matrix.det_smul, Fintype.card_fin, hdet0, inv_pow,
    ← Complex.ofReal_pow, Real.sq_sqrt hEm.le]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hEm.ne')

/-- The standard pure Lorentz boost `L(p) ∈ SL(2, ℂ)` for mass `m > 0` and 3-momentum `p`. -/
def pureBoost {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨pureBoostMatrix m p, det_pureBoostMatrix hm p⟩

/-- Matrix coercion of `pureBoost hm p`. -/
@[simp]
theorem coe_pureBoost {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    ((pureBoost hm p : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      pureBoostMatrix m p := by
  rfl

/-- `pureBoost hm p` is Hermitian. -/
theorem isHermitian_pureBoost {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    ((pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
  change (pureBoostMatrix m p).IsHermitian
  rw [pureBoostMatrix, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_inv, Complex.conj_ofReal]
  congr 1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    (isHermitian_pauli p).eq]
  simp

/-- At zero spatial momentum, the pure boost is the identity `1 ∈ SL(2, ℂ)`. -/
@[simp]
theorem pureBoost_zero {m : ℝ} (hm : 0 < m) : pureBoost hm 0 = 1 := by
  apply Subtype.ext
  change pureBoostMatrix m 0 = 1
  rw [pureBoostMatrix, massShellEnergy_zero hm.le, map_zero, sub_zero, smul_smul]
  have h1 : 2 * m * (m + m) = (2 * m) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (by positivity), ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have h2 : (2 * m)⁻¹ * (m + m) = 1 := by field_simp [hm.ne']; ring
  rw [h2, Complex.ofReal_one, one_smul]

/-- The square of `pureBoost hm p` is `m⁻¹ • vecToHermitian (massShellVec m p)`. -/
theorem pureBoost_mul_self {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ) * (pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ) =
      ((m⁻¹ : ℝ) : ℂ) • vecToHermitian (massShellVec m p) := by
  change pureBoostMatrix m p * pureBoostMatrix m p = _
  have hE : 0 < massShellEnergy m p := massShellEnergy_pos hm p
  have hEm : 0 < 2 * m * (massShellEnergy m p + m) := by positivity
  have hsq : (massShellEnergy m p) ^ 2 = p ⬝ᵥ p + m ^ 2 := massShellEnergy_sq m p
  have hmul :
      (((massShellEnergy m p + m : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli p) *
        (((massShellEnergy m p + m : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli p) =
      ((2 * (massShellEnergy m p + m) : ℝ) : ℂ) • vecToHermitian (massShellVec m p) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, pauli_mul_self,
      vecToHermitian_apply, spatialPart_massShellVec, massShellVec_zero_coord]
    have hsqC : ((massShellEnergy m p : ℂ)) ^ 2 = ((p ⬝ᵥ p : ℝ) : ℂ) + (m : ℂ) ^ 2 := by
      exact_mod_cast hsq
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        pauli_apply, smul_eq_mul, ofReal_add, ofReal_mul, ofReal_ofNat] <;>
      norm_num
    · linear_combination -hsqC
    · ring
    · ring
    · linear_combination -hsqC
  rw [pureBoostMatrix, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
  congr 1
  have hprod :
      ((Real.sqrt (2 * m * (massShellEnergy m p + m)))⁻¹ : ℂ) *
          ((Real.sqrt (2 * m * (massShellEnergy m p + m)))⁻¹ : ℂ) *
          ((2 * (massShellEnergy m p + m) : ℝ) : ℂ) =
        ((m⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← _root_.mul_inv, ← sq,
      Real.sq_sqrt hEm.le]
    exact_mod_cast (by field_simp [hm.ne', (add_pos hE hm).ne'] :
      (2 * m * (massShellEnergy m p + m))⁻¹ * (2 * (massShellEnergy m p + m)) = m⁻¹)
  exact hprod

/-- The pure boost `L(p)` maps the rest momentum `(m, 0, 0, 0)` to `massShellVec m p`. -/
theorem lorentzMatrix_pureBoost_restMomentum {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    lorentzMatrix (pureBoost hm p) *ᵥ restMomentum m = massShellVec m p := by
  apply vecToHermitian_injective
  rw [vecToHermitian_lorentzMatrix_mulVec, (isHermitian_pureBoost hm p).eq]
  have hrest : vecToHermitian (restMomentum m) = (m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [vecToHermitian_apply]
    have hsp : spatialPart (restMomentum m) = 0 := by ext i; fin_cases i <;> rfl
    rw [hsp, map_zero, sub_zero]
    rfl
  rw [hrest, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, pureBoost_mul_self hm p,
    smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hm.ne', Complex.ofReal_one, one_smul]

/-- Every `Λ ∈ SL(2, ℂ)` preserves the positive-energy mass shell `OnMassShell m`. -/
theorem onMassShell_lorentzMatrix_mulVec {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {p : Fin 4 → ℝ} (hp : OnMassShell m p) :
    OnMassShell m (lorentzMatrix Λ *ᵥ p) := by
  refine ⟨?_, ?_⟩
  · have hv := vecToHermitian_lorentzMatrix_mulVec Λ p
    have htr : 2 * (lorentzMatrix Λ *ᵥ p) 0 =
        ((Λ : Matrix (Fin 2) (Fin 2) ℂ) * vecToHermitian p *
          (Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace.re := by
      have h0 := congrArg (fun H ↦ hermitianToVec H 0) hv
      rw [hermitianToVec_vecToHermitian] at h0
      simp only [hermitianToVec_apply, Matrix.cons_val_zero, Matrix.trace_fin_two,
        Complex.add_re] at h0 ⊢
      linarith
    have hp_eq := eq_massShellVec_of_onMassShell hp
    set q := spatialPart p
    have hL : vecToHermitian p =
        (m : ℂ) • ((pureBoost hm q : Matrix (Fin 2) (Fin 2) ℂ) *
          (pureBoost hm q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
      rw [hp_eq, (isHermitian_pureBoost hm q).eq, pureBoost_mul_self hm q, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hm.ne', Complex.ofReal_one, one_smul]
    set B : Matrix.SpecialLinearGroup (Fin 2) ℂ := Λ * pureBoost hm q
    have hB : (Λ : Matrix (Fin 2) (Fin 2) ℂ) * vecToHermitian p *
        (Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = (m : ℂ) • (B.1 * B.1ᴴ) := by
      rw [hL, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      simp only [B, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hB0 : (B.1 * B.1ᴴ).trace.re = 2 * lorentzMatrix B 0 0 := by
      have hvB := congrArg (fun H ↦ hermitianToVec H 0)
        (vecToHermitian_lorentzMatrix_mulVec B (Pi.single 0 1))
      rw [hermitianToVec_vecToHermitian, vecToHermitian_single, sigmaBar4_zero,
        Matrix.mul_one] at hvB
      have h00 : (lorentzMatrix B *ᵥ Pi.single 0 1) 0 = lorentzMatrix B 0 0 := by
        rw [Matrix.mulVec_single_one]
        rfl
      rw [h00] at hvB
      simp only [hermitianToVec_apply, Matrix.cons_val_zero, Matrix.trace_fin_two,
        Complex.add_re] at hvB ⊢
      linarith
    rw [hB, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hB0] at htr
    have h1 := one_le_lorentzMatrix_zero_zero B
    nlinarith
  · rw [minkowskiSq_lorentzMatrix_mulVec, hp.2]

/-- The Wigner little-group element `W(Λ, p) = L(Λ p)⁻¹ Λ L(p)` lies in `SU(2)`. -/
theorem wignerRotation_mem_SU2 {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Fin 3 → ℝ) :
    (((pureBoost hm (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)))⁻¹ * Λ *
        pureBoost hm p : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [← lorentzMatrix_fix_e0_iff_mem_SU2]
  have h1 : restMomentum m = m • Pi.single 0 1 := by
    ext μ; fin_cases μ <;> simp [restMomentum]
  have hon := onMassShell_lorentzMatrix_mulVec hm Λ (onMassShell_massShellVec hm p)
  have hq : lorentzMatrix Λ *ᵥ massShellVec m p =
      massShellVec m (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) :=
    eq_massShellVec_of_onMassShell hon
  set q := spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)
  have hfix :
      lorentzMatrix ((pureBoost hm q)⁻¹ * Λ * pureBoost hm p) *ᵥ restMomentum m =
        restMomentum m := by
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      lorentzMatrix_pureBoost_restMomentum hm p, hq,
      ← lorentzMatrix_pureBoost_restMomentum hm q, Matrix.mulVec_mulVec, ← map_mul,
      inv_mul_cancel, map_one, Matrix.one_mulVec]
  rw [h1, Matrix.mulVec_smul] at hfix
  exact smul_right_injective (Fin 4 → ℝ) hm.ne' hfix

/-- The Wigner rotation `W(Λ, p) ∈ SU(2)` associated with `Λ ∈ SL(2, ℂ)` and 3-momentum `p`. -/
def wignerRotation {m : ℝ} (hm : 0 < m) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : Fin 3 → ℝ) : TauCeti.SU2 :=
  ⟨_, wignerRotation_mem_SU2 hm Λ p⟩

/-- Fundamental Wigner decomposition `Λ * L(p) = L(Λ p) * W(Λ, p)` in `SL(2, ℂ)`. -/
theorem mul_pureBoost_eq_pureBoost_mul_wignerRotation {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Fin 3 → ℝ) :
    Λ * pureBoost hm p =
      pureBoost hm (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) *
        Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p) := by
  have htoSL : Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p) =
      (pureBoost hm (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)))⁻¹ * Λ *
        pureBoost hm p := by
    apply Subtype.ext
    rw [Matrix.specialUnitaryGroup.coe_toSL]
    rfl
  rw [htoSL]
  group

/-! ### 5. Spacelike Frame Lemma -/

/-- **Equal-time boost for spacelike vectors** (used in Lemma 3.1 of `arXiv:2304.11394v1`):
for every spacelike four-vector `x` (`minkowskiSq x > 0`), there exists `Λ ∈ SL(2, ℂ)` such that
`(lorentzMatrix Λ *ᵥ x) 0 = 0`. -/
theorem exists_lorentz_time_eq_zero_of_spacelike {x : Fin 4 → ℝ} (hx : IsSpacelike x) :
    ∃ Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ, (lorentzMatrix Λ *ᵥ x) 0 = 0 := by
  have hsq : 0 < -(x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    simpa [IsSpacelike, minkowskiSq_eq] using hx
  set r : ℝ := Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)
  have hr2 : r ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := by
    apply Real.sqrt_pos.mpr
    nlinarith [sq_nonneg (x 0)]
  have hdiff_pos : 0 < r ^ 2 - (x 0) ^ 2 := by linarith
  set m : ℝ := Real.sqrt (r ^ 2 - (x 0) ^ 2)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr hdiff_pos
  have hm2 : m ^ 2 = r ^ 2 - (x 0) ^ 2 := Real.sq_sqrt hdiff_pos.le
  -- Choose 3-momentum `p = (x 0 / r) • spatialPart x` so `p² = (x 0)²`, `E_m(p) = r`.
  let p : Fin 3 → ℝ := (x 0 / r) • spatialPart x
  have hp_sq : p ⬝ᵥ p = (x 0) ^ 2 := by
    rw [spatial_dotProduct_self]
    have hp0 : p 0 = x 0 / r * x 1 := rfl
    have hp1 : p 1 = x 0 / r * x 2 := rfl
    have hp2 : p 2 = x 0 / r * x 3 := rfl
    rw [hp0, hp1, hp2]
    have hcalc : (x 0 / r * x 1) ^ 2 + (x 0 / r * x 2) ^ 2 + (x 0 / r * x 3) ^ 2 =
        (x 0) ^ 2 / r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) := by ring
    rw [hcalc, ← hr2]
    field_simp [hr_pos.ne']
  have hE : massShellEnergy m p = r := by
    rw [massShellEnergy_def, hp_sq, hm2]
    have : (x 0) ^ 2 + (r ^ 2 - (x 0) ^ 2) = r ^ 2 := by ring
    rw [this, Real.sqrt_sq hr_pos.le]
  -- Let `Λ = (pureBoost hm_pos p)⁻¹`; then `(Λ x) 0 = -m⁻¹ * (p(m, p) · x) = 0`.
  refine ⟨(pureBoost hm_pos p)⁻¹, ?_⟩
  have hdot : minkowskiDot (massShellVec m p) x = 0 := by
    rw [minkowskiDot_eq, massShellVec_zero_coord, hE]
    have hm1 : massShellVec m p 1 = x 0 / r * x 1 := rfl
    have hm2' : massShellVec m p 2 = x 0 / r * x 2 := rfl
    have hm3 : massShellVec m p 3 = x 0 / r * x 3 := rfl
    rw [hm1, hm2', hm3]
    have hcalc : -(r * x 0) + x 0 / r * x 1 * x 1 + x 0 / r * x 2 * x 2 + x 0 / r * x 3 * x 3 =
        x 0 / r * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - r ^ 2) := by
      field_simp [hr_pos.ne']
      ring
    rw [hcalc, ← hr2, sub_self, mul_zero]
  have htr : minkowskiDot (restMomentum m) (lorentzMatrix (pureBoost hm_pos p)⁻¹ *ᵥ x) = 0 := by
    have h := minkowskiDot_lorentzMatrix_mulVec (pureBoost hm_pos p)
      (restMomentum m) (lorentzMatrix (pureBoost hm_pos p)⁻¹ *ᵥ x)
    rw [lorentzMatrix_pureBoost_restMomentum hm_pos p, Matrix.mulVec_mulVec, ← map_mul,
      mul_inv_cancel, map_one, Matrix.one_mulVec] at h
    exact h.symm.trans hdot
  rw [minkowskiDot_eq] at htr
  have hr0 : restMomentum m 0 = m := rfl
  have hr1 : restMomentum m 1 = 0 := rfl
  have hr2' : restMomentum m 2 = 0 := rfl
  have hr3 : restMomentum m 3 = 0 := rfl
  rw [hr0, hr1, hr2', hr3] at htr
  nlinarith

end Papers.arxiv_2304_11394
