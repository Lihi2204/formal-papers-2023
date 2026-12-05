module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calum Robson, "Self-Dual Maxwell Fields
   from Clifford Analysis", arXiv:2308.01736, https://arxiv.org/abs/2308.01736, DOI:
   https://doi.org/10.1007/s00006-024-01368-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01736.CliffordAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Maxwell's Equations in Spacetime Algebra `Cℓ(3, 1)` and Gauge Invariance

Spacetime Algebra formulation of the source-free Maxwell equations on Minkowski space `ℝ^{3,1}`
with values in `CliffordAlgebra (TauCeti.realCliffordForm 3 1)` for C. J. Robson, *Self-Dual
Maxwell Fields from Clifford Analysis* (`arXiv:2308.01736`, *Adv. Appl. Clifford Algebras*
(2025) 35:7):

1. **Three-dimensional spatial differential operators and source-free Maxwell equations**:
   spatial divergence `spatialDiv3`, spatial curl `spatialCurl3`, coordinate time derivative
   `timeDeriv3`, and the source-free Maxwell predicates `IsMaxwell3DAt` and `IsMaxwell3D` on
   `Fin 4 → ℝ` (with spacelike coordinates `0, 1, 2 : Fin 4` and timelike coordinate `3 : Fin 4`).
2. **Electromagnetic field bivector `F = E + I B` in `Cℓ(3, 1)` and Maxwell–Dirac equivalence**:
   timelike-spacelike bivector embedding `spacetimeBivector`, electromagnetic field strength
   `emFieldStrength`, exact pseudoscalar products `I * (e₃ e₀) = -e₁ e₂`,
   `I * (e₃ e₁) = -e₂ e₀`, `I * (e₃ e₂) = -e₀ e₁`, explicit expansion of `∂ F` on the orthogonal
   basis of `Cℓ(3, 1)`, and the equivalence between `∂ F = 0` and the four source-free Maxwell
   equations (`vecDeriv_emFieldStrength_eq_zero_iff`, `isMonogenic_emFieldStrength_iff`, and
   `isMonogenic_emFieldStrength_neg_iff`).
3. **Vector potential and gauge invariance (`F = ∂ ∧ A`, `A ↦ A + ∂ϕ`)**: exterior-derivative
   invariance `vecDerivWedge_add_vecDeriv_algebraMap` under scalar gauge transformations
   `A ↦ A + ∂ϕ` for `C²` scalar fields `ϕ`, and reduction of monogenicity of `F = ∂ ∧ A` to the
   Lorenz-type divergence condition `∂ · F = 0` (`isMonogenic_vecDerivWedge_iff`).
4. **Three-dimensional exterior derivative vs cross product in `Cℓ(3, 0)`**: exact identity
   `∂ ∧ B = I (∇ × B)` (`vecDerivWedge_three_zero_eq_pseudoscalar_mul_spatialCurl3D`) showing
   `∂ ∧ B` is a grade-2 bivector rather than a grade-1 vector.
5. **Non-trivial smooth source-free electromagnetic field**: explicit smooth time- and
   space-varying solution `(sampleMaxwellE, sampleMaxwellB)` satisfying `IsMaxwell3D` and
   monogenicity in `Cℓ(3, 1)` with non-vanishing field strength at the origin.

## Main declarations

- `spatialDiv3`, `spatialCurl3`, `timeDeriv3`, `IsMaxwell3DAt`, `IsMaxwell3D`
- `spacetimeBivector`, `emFieldStrength`, `emFieldStrength_mem_gradeSubmodule_two`,
  `vecDeriv_emFieldStrength_eq_basis_sum`, `vecDeriv_emFieldStrength_eq_zero_iff`,
  `isMonogenic_emFieldStrength_iff`, `isMonogenic_emFieldStrength_neg_iff`
- `vecDerivWedge_add_vecDeriv_algebraMap`, `isMonogenic_vecDerivWedge_iff`
- `spatialCurl3D`, `vecDerivWedge_three_zero_eq_pseudoscalar_mul_spatialCurl3D`
- `sampleMaxwellE`, `sampleMaxwellB`, `sampleMaxwell_isMaxwell3D`, `sampleMaxwell_isMonogenic`

## Source correspondence

- `CliffordMaxwell.tex`:
  - Section 1.3 (lines 250–255): `spatialDiv3`, `spatialCurl3`, `timeDeriv3`, `IsMaxwell3DAt`,
    `IsMaxwell3D`.
  - Section 1.3 (lines 258–261): `spatialCurl3D`,
    `vecDerivWedge_three_zero_eq_pseudoscalar_mul_spatialCurl3D`.
  - Section 1.3 (lines 275–283): `spacetimeBivector`, `emFieldStrength`,
    `emFieldStrength_mem_gradeSubmodule_two`, `vecDeriv_emFieldStrength_eq_basis_sum`,
    `vecDeriv_emFieldStrength_eq_zero_iff`, `isMonogenic_emFieldStrength_iff`,
    `isMonogenic_emFieldStrength_neg_iff`.
  - Section 1.3 (lines 284–292): `vecDerivWedge_add_vecDeriv_algebraMap`,
    `isMonogenic_vecDerivWedge_iff`.

## Formalization Notes

- Section 1.3, line 261: the 3D Geometric Algebra curl equation is printed with a vector cross
  product `\nabla \times \mathbf{B} = \frac{\partial}{\partial t}(I\mathbf{E})` instead of the
  bivector exterior derivative
  `\nabla \wedge \mathbf{B} = \frac{\partial}{\partial t}(I\mathbf{E})`;
  `vecDerivWedge_three_zero_eq_pseudoscalar_mul_spatialCurl3D` and
  `counterexample_sec1_vecDerivWedge_ne_curl_vector` verify that `\nabla \wedge \mathbf{B}` equals
  `I (\nabla \times \mathbf{B})` in grade 2 rather than the grade-1 cross product.
- Section 1.3, lines 250–283: in `TauCeti.realCliffordForm 3 1` (where `e₀, e₁, e₂` are spacelike
  with square `+1`, `e₃` is timelike with square `-1`, and `realPseudoscalar 3 1 = e₀ e₁ e₂ e₃`),
  the timelike-first Dirac pseudoscalar satisfies
  `γ₀ γ₁ γ₂ γ₃ = e₃ e₀ e₁ e₂ = -realPseudoscalar 3 1` (`gamma0123_eq_neg_realPseudoscalar`).
  Consequently `∂(E + I B) = 0` corresponds to `IsMaxwell3D E (-B)`
  (`isMonogenic_emFieldStrength_iff`), while `∂(E + (γ₀ γ₁ γ₂ γ₃) B) = 0` corresponds to
  `IsMaxwell3D E B` (`isMonogenic_emFieldStrength_neg_iff`).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2308_01736

open CliffordAlgebra TauCeti

/-! ### 1. 3D Spatial Differential Operators and Source-Free Maxwell Equations on `ℝ^{3,1}` -/

section SpatialOperators

/-- Three-dimensional spatial divergence `∇ · V = ∂₀ V₀ + ∂₁ V₁ + ∂₂ V₂` of a spatial 3-vector
field `V : (Fin 4 → ℝ) → (Fin 3 → ℝ)` along the spacelike coordinates `0, 1, 2 : Fin 4`. -/
def spatialDiv3 (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ V y i) x (Pi.single i.castSucc 1)

/-- Defining formula for `CliffordAlgebra.spatialDiv3`. -/
theorem spatialDiv3_def (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    spatialDiv3 V x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ V y i) x (Pi.single i.castSucc 1) := by
  rfl

/-- Three-dimensional spatial curl
`∇ × V = (∂₁ V₂ - ∂₂ V₁, ∂₂ V₀ - ∂₀ V₂, ∂₀ V₁ - ∂₁ V₀)` of a spatial 3-vector field
`V : (Fin 4 → ℝ) → (Fin 3 → ℝ)` along the spacelike coordinates `0, 1, 2 : Fin 4`. -/
def spatialCurl3 (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![fderiv ℝ (fun y ↦ V y 2) x (Pi.single (1 : Fin 3).castSucc 1) -
      fderiv ℝ (fun y ↦ V y 1) x (Pi.single (2 : Fin 3).castSucc 1),
    fderiv ℝ (fun y ↦ V y 0) x (Pi.single (2 : Fin 3).castSucc 1) -
      fderiv ℝ (fun y ↦ V y 2) x (Pi.single (0 : Fin 3).castSucc 1),
    fderiv ℝ (fun y ↦ V y 1) x (Pi.single (0 : Fin 3).castSucc 1) -
      fderiv ℝ (fun y ↦ V y 0) x (Pi.single (1 : Fin 3).castSucc 1)]

/-- Defining formula for `CliffordAlgebra.spatialCurl3`. -/
theorem spatialCurl3_def (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    spatialCurl3 V x =
      ![fderiv ℝ (fun y ↦ V y 2) x (Pi.single (1 : Fin 3).castSucc 1) -
          fderiv ℝ (fun y ↦ V y 1) x (Pi.single (2 : Fin 3).castSucc 1),
        fderiv ℝ (fun y ↦ V y 0) x (Pi.single (2 : Fin 3).castSucc 1) -
          fderiv ℝ (fun y ↦ V y 2) x (Pi.single (0 : Fin 3).castSucc 1),
        fderiv ℝ (fun y ↦ V y 1) x (Pi.single (0 : Fin 3).castSucc 1) -
          fderiv ℝ (fun y ↦ V y 0) x (Pi.single (1 : Fin 3).castSucc 1)] := by
  rfl

@[simp]
theorem spatialCurl3_apply_zero (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    spatialCurl3 V x 0 =
      fderiv ℝ (fun y ↦ V y 2) x (Pi.single 1 1) - fderiv ℝ (fun y ↦ V y 1) x (Pi.single 2 1) := by
  simp [spatialCurl3]

@[simp]
theorem spatialCurl3_apply_one (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    spatialCurl3 V x 1 =
      fderiv ℝ (fun y ↦ V y 0) x (Pi.single 2 1) - fderiv ℝ (fun y ↦ V y 2) x (Pi.single 0 1) := by
  simp [spatialCurl3]

@[simp]
theorem spatialCurl3_apply_two (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    spatialCurl3 V x 2 =
      fderiv ℝ (fun y ↦ V y 1) x (Pi.single 0 1) - fderiv ℝ (fun y ↦ V y 0) x (Pi.single 1 1) := by
  simp [spatialCurl3]

/-- Coordinate time derivative `∂ₜ V = ∂₃ V` along the timelike coordinate `3 : Fin 4`. -/
def timeDeriv3 (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  fderiv ℝ (fun y ↦ V y j) x (Pi.single 3 1)

/-- Defining formula for `CliffordAlgebra.timeDeriv3`. -/
theorem timeDeriv3_def (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) (j : Fin 3) :
    timeDeriv3 V x j = fderiv ℝ (fun y ↦ V y j) x (Pi.single 3 1) := by
  rfl

/-- Pointwise source-free Maxwell equations at `x : Fin 4 → ℝ`:
`∇ · E = 0`, `∇ × E = -∂ₜ B`, `∇ · B = 0`, and `∇ × B = ∂ₜ E`. -/
def IsMaxwell3DAt (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) : Prop :=
  spatialDiv3 E x = 0 ∧
    spatialCurl3 E x = -timeDeriv3 B x ∧
    spatialDiv3 B x = 0 ∧
    spatialCurl3 B x = timeDeriv3 E x

/-- Defining equivalence for `CliffordAlgebra.IsMaxwell3DAt`. -/
theorem isMaxwell3DAt_iff (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    IsMaxwell3DAt E B x ↔
      spatialDiv3 E x = 0 ∧
        spatialCurl3 E x = -timeDeriv3 B x ∧
        spatialDiv3 B x = 0 ∧
        spatialCurl3 B x = timeDeriv3 E x := Iff.rfl

/-- Global source-free Maxwell equations on Minkowski spacetime `Fin 4 → ℝ`:
differentiability of `E` and `B` together with `IsMaxwell3DAt E B x` at every `x`. -/
def IsMaxwell3D (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  Differentiable ℝ E ∧ Differentiable ℝ B ∧ ∀ x, IsMaxwell3DAt E B x

/-- Defining equivalence for `CliffordAlgebra.IsMaxwell3D`. -/
theorem isMaxwell3D_iff (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) :
    IsMaxwell3D E B ↔ Differentiable ℝ E ∧ Differentiable ℝ B ∧ ∀ x, IsMaxwell3DAt E B x :=
  Iff.rfl

end SpatialOperators

/-! ### 2. Electromagnetic Bivector `F = E + I B` in `Cℓ(3, 1)` and Maxwell–Dirac Equivalence -/

section MaxwellClifford

/-- Embedding of a 3-vector field `V : (Fin 4 → ℝ) → (Fin 3 → ℝ)` as a timelike-spacelike
bivector `∑ i : Fin 3, V_i e₃ e_i` in `CliffordAlgebra (realCliffordForm 3 1)`. -/
def spacetimeBivector (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    CliffordAlgebra (realCliffordForm 3 1) :=
  ∑ i : Fin 3, V x i • (stdVec 3 1 3 * stdVec 3 1 i.castSucc)

/-- Defining formula for `CliffordAlgebra.spacetimeBivector`. -/
theorem spacetimeBivector_def (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    spacetimeBivector V x = ∑ i : Fin 3, V x i • (stdVec 3 1 3 * stdVec 3 1 i.castSucc) := by
  rfl

/-- Electromagnetic field strength bivector `F = E + I B` in `Cℓ(3, 1)`. -/
def emFieldStrength (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    CliffordAlgebra (realCliffordForm 3 1) :=
  spacetimeBivector E x + realPseudoscalar 3 1 * spacetimeBivector B x

/-- Defining formula for `CliffordAlgebra.emFieldStrength`. -/
theorem emFieldStrength_def (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    emFieldStrength E B x =
      spacetimeBivector E x + realPseudoscalar 3 1 * spacetimeBivector B x := by
  rfl

private lemma e0_sq_31 : stdVec 3 1 0 * stdVec 3 1 0 = 1 := by
  rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one]

private lemma e1_sq_31 : stdVec 3 1 1 * stdVec 3 1 1 = 1 := by
  rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one]

private lemma e2_sq_31 : stdVec 3 1 2 * stdVec 3 1 2 = 1 := by
  rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one]

private lemma e3_sq_31 : stdVec 3 1 3 * stdVec 3 1 3 = -1 := by
  rw [stdVec_sq, realCliffordWeight_of_le (by decide), map_neg, map_one]

/-- Explicit ordered generator product `I = e₀ e₁ e₂ e₃` for `realPseudoscalar 3 1`. -/
theorem realPseudoscalar_three_one_eq_mul :
    realPseudoscalar 3 1 = stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3 := by
  have huniv : (Finset.univ : Finset (Fin (3 + 1))) = {0, 1, 2, 3} := by decide
  rw [realPseudoscalar_def, huniv,
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
    basis_singleton]
  simp only [Pi.basisFun_apply, ← stdVec_def, mul_assoc]

/-- In `Cℓ(3, 1)`, the pseudoscalar satisfies `I² = -1`. -/
private theorem realPseudoscalar_three_one_sq :
    realPseudoscalar 3 1 * realPseudoscalar 3 1 = -1 := by
  have hexp : ((3 + 1).choose 2 + 1) = 7 := by decide
  rw [realPseudoscalar_sq, hexp]
  norm_num

/-- Ordering the timelike generator `e₃` first in `e₃ e₀ e₁ e₂` flips the sign of
`realPseudoscalar 3 1 = e₀ e₁ e₂ e₃`. -/
theorem gamma0123_eq_neg_realPseudoscalar :
    stdVec 3 1 3 * stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 = -realPseudoscalar 3 1 := by
  have h23 : stdVec 3 1 2 * stdVec 3 1 3 = -(stdVec 3 1 3 * stdVec 3 1 2) :=
    neg_eq_iff_eq_neg.mp (stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 2) (by decide)).symm
  have h13 : stdVec 3 1 1 * stdVec 3 1 3 = -(stdVec 3 1 3 * stdVec 3 1 1) :=
    neg_eq_iff_eq_neg.mp (stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 1) (by decide)).symm
  have h03 : stdVec 3 1 0 * stdVec 3 1 3 = -(stdVec 3 1 3 * stdVec 3 1 0) :=
    neg_eq_iff_eq_neg.mp (stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 0) (by decide)).symm
  have h : realPseudoscalar 3 1 =
      -(stdVec 3 1 3 * stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2) := by
    calc realPseudoscalar 3 1
        = stdVec 3 1 0 * stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 3) := by
            rw [realPseudoscalar_three_one_eq_mul]; simp only [mul_assoc]
      _ = -(stdVec 3 1 0 * (stdVec 3 1 1 * stdVec 3 1 3) * stdVec 3 1 2) := by
            rw [h23]; simp only [mul_neg, mul_assoc]
      _ = (stdVec 3 1 0 * stdVec 3 1 3) * stdVec 3 1 1 * stdVec 3 1 2 := by
            rw [h13]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(stdVec 3 1 3 * stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2) := by
            rw [h03]; simp only [neg_mul, mul_assoc]
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Exact pseudoscalar product `I * (e₃ e₀) = -e₁ e₂` in `Cℓ(3, 1)`. -/
theorem realPseudoscalar_mul_e3_e0 :
    realPseudoscalar 3 1 * (stdVec 3 1 3 * stdVec 3 1 0) = -(stdVec 3 1 1 * stdVec 3 1 2) := by
  have h20 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 0) (by decide)
  have h10 := stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide)
  calc realPseudoscalar 3 1 * (stdVec 3 1 3 * stdVec 3 1 0)
      = stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 * (stdVec 3 1 3 * stdVec 3 1 3) *
          stdVec 3 1 0 := by
        rw [realPseudoscalar_three_one_eq_mul]
        simp only [mul_assoc]
    _ = -(stdVec 3 1 0 * stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 0)) := by
        rw [e3_sq_31]
        simp only [mul_neg, mul_one, neg_mul, mul_assoc]
    _ = (stdVec 3 1 0 * (stdVec 3 1 1 * stdVec 3 1 0)) * stdVec 3 1 2 := by
        rw [h20]
        simp only [mul_neg, neg_neg, mul_assoc]
    _ = -((stdVec 3 1 0 * stdVec 3 1 0) * stdVec 3 1 1 * stdVec 3 1 2) := by
        rw [h10]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(stdVec 3 1 1 * stdVec 3 1 2) := by
        rw [e0_sq_31, one_mul]

/-- Exact pseudoscalar product `I * (e₃ e₁) = -e₂ e₀` in `Cℓ(3, 1)`. -/
theorem realPseudoscalar_mul_e3_e1 :
    realPseudoscalar 3 1 * (stdVec 3 1 3 * stdVec 3 1 1) = -(stdVec 3 1 2 * stdVec 3 1 0) := by
  have h21 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 1) (by decide)
  have h20 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 0) (by decide)
  calc realPseudoscalar 3 1 * (stdVec 3 1 3 * stdVec 3 1 1)
      = stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 * (stdVec 3 1 3 * stdVec 3 1 3) *
          stdVec 3 1 1 := by
        rw [realPseudoscalar_three_one_eq_mul]
        simp only [mul_assoc]
    _ = -(stdVec 3 1 0 * stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 1)) := by
        rw [e3_sq_31]
        simp only [mul_neg, mul_one, neg_mul, mul_assoc]
    _ = stdVec 3 1 0 * (stdVec 3 1 1 * stdVec 3 1 1) * stdVec 3 1 2 := by
        rw [h21]
        simp only [mul_neg, neg_neg, mul_assoc]
    _ = stdVec 3 1 0 * stdVec 3 1 2 := by
        rw [e1_sq_31, mul_one]
    _ = -(stdVec 3 1 2 * stdVec 3 1 0) := by
        rw [h20, neg_neg]

/-- Exact pseudoscalar product `I * (e₃ e₂) = -e₀ e₁` in `Cℓ(3, 1)`. -/
theorem realPseudoscalar_mul_e3_e2 :
    realPseudoscalar 3 1 * (stdVec 3 1 3 * stdVec 3 1 2) = -(stdVec 3 1 0 * stdVec 3 1 1) := by
  calc realPseudoscalar 3 1 * (stdVec 3 1 3 * stdVec 3 1 2)
      = stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 * (stdVec 3 1 3 * stdVec 3 1 3) *
          stdVec 3 1 2 := by
        rw [realPseudoscalar_three_one_eq_mul]
        simp only [mul_assoc]
    _ = -(stdVec 3 1 0 * stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 2)) := by
        rw [e3_sq_31]
        simp only [mul_neg, mul_one, neg_mul, mul_assoc]
    _ = -(stdVec 3 1 0 * stdVec 3 1 1) := by
        rw [e2_sq_31, mul_one]

private lemma b4_singleton (i : Fin (3 + 1)) :
    basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1))) {i} = stdVec 3 1 i := by
  rw [basis_singleton, Pi.basisFun_apply, stdVec_def]

private lemma b4_pair {i j : Fin (3 + 1)} (hij : i < j) :
    basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1))) {i, j} =
      stdVec 3 1 i * stdVec 3 1 j := by
  rw [basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1)
      (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hij),
    b4_singleton, Pi.basisFun_apply, ← stdVec_def]

private lemma b4_triple {i j k : Fin (3 + 1)} (hij : i < j) (hjk : j < k) :
    basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1))) {i, j, k} =
      stdVec 3 1 i * stdVec 3 1 j * stdVec 3 1 k := by
  rw [basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1)
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hij
        · rw [Finset.mem_singleton.mp hx']; exact hij.trans hjk),
    b4_pair hjk, Pi.basisFun_apply, ← stdVec_def, mul_assoc]

/-- Explicit expansion of `emFieldStrength E B x` on the six grade-2 orthogonal basis bivectors
`{0, 3}`, `{1, 3}`, `{2, 3}`, `{1, 2}`, `{0, 2}`, and `{0, 1}` of `Cℓ(3, 1)`. -/
theorem emFieldStrength_eq_basis_sum (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    emFieldStrength E B x =
      (-E x 0) • b {0, 3} + (-E x 1) • b {1, 3} + (-E x 2) • b {2, 3} +
        (-B x 0) • b {1, 2} + B x 1 • b {0, 2} + (-B x 2) • b {0, 1} := by
  intro b
  have h30 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 0) (by decide)
  have h31 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 1) (by decide)
  have h32 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 2) (by decide)
  have h20 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 0) (by decide)
  have hcs2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  rw [emFieldStrength_def, spacetimeBivector_def, spacetimeBivector_def,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
    mul_add, mul_add, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, realPseudoscalar_mul_e3_e0, realPseudoscalar_mul_e3_e1,
    realPseudoscalar_mul_e3_e2, h30, h31, h32, h20, neg_neg]
  simp only [b, b4_pair (by decide : (0 : Fin 4) < 3), b4_pair (by decide : (1 : Fin 4) < 3),
    b4_pair (by decide : (2 : Fin 4) < 3), b4_pair (by decide : (1 : Fin 4) < 2),
    b4_pair (by decide : (0 : Fin 4) < 2), b4_pair (by decide : (0 : Fin 4) < 1),
    smul_neg, neg_smul]
  module

/-- Every `spacetimeBivector V x` lies in `gradeSubmodule (realCliffordForm 3 1) 2`. -/
theorem spacetimeBivector_mem_gradeSubmodule_two (V : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    spacetimeBivector V x ∈ gradeSubmodule (realCliffordForm 3 1) 2 := by
  rw [spacetimeBivector_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hi : i.castSucc < (3 : Fin (3 + 1)) := Fin.castSucc_lt_last i
  have hswap := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := i.castSucc) (Ne.symm hi.ne)
  have hcard : ({i.castSucc, (3 : Fin (3 + 1))} : Finset (Fin (3 + 1))).card = 2 :=
    Finset.card_pair hi.ne
  rw [hswap, ← b4_pair hi]
  exact neg_mem (hcard ▸ basis_mem_gradeSubmodule _)

/-- Every electromagnetic field strength `emFieldStrength E B x` lies in
`gradeSubmodule (realCliffordForm 3 1) 2`. -/
theorem emFieldStrength_mem_gradeSubmodule_two (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) (x : Fin 4 → ℝ) :
    emFieldStrength E B x ∈ gradeSubmodule (realCliffordForm 3 1) 2 := by
  rw [emFieldStrength_eq_basis_sum]
  have h03 : ({0, 3} : Finset (Fin (3 + 1))).card = 2 := by decide
  have h13 : ({1, 3} : Finset (Fin (3 + 1))).card = 2 := by decide
  have h23 : ({2, 3} : Finset (Fin (3 + 1))).card = 2 := by decide
  have h12 : ({1, 2} : Finset (Fin (3 + 1))).card = 2 := by decide
  have h02 : ({0, 2} : Finset (Fin (3 + 1))).card = 2 := by decide
  have h01 : ({0, 1} : Finset (Fin (3 + 1))).card = 2 := by decide
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (h03 ▸ basis_mem_gradeSubmodule _)
  · exact Submodule.smul_mem _ _ (h13 ▸ basis_mem_gradeSubmodule _)
  · exact Submodule.smul_mem _ _ (h23 ▸ basis_mem_gradeSubmodule _)
  · exact Submodule.smul_mem _ _ (h12 ▸ basis_mem_gradeSubmodule _)
  · exact Submodule.smul_mem _ _ (h02 ▸ basis_mem_gradeSubmodule _)
  · exact Submodule.smul_mem _ _ (h01 ▸ basis_mem_gradeSubmodule _)

private lemma recip_mul_emFieldStrength_0 (a0 a1 a2 c0 c1 c2 : ℝ) :
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    stdRecipVec 3 1 0 *
        ((-a0) • b {0, 3} + (-a1) • b {1, 3} + (-a2) • b {2, 3} +
          (-c0) • b {1, 2} + c1 • b {0, 2} + (-c2) • b {0, 1}) =
      (-c2) • b {1} + c1 • b {2} + (-a0) • b {3} +
        (-a1) • b {0, 1, 3} + (-a2) • b {0, 2, 3} + (-c0) • b {0, 1, 2} := by
  intro b
  have hrec : stdRecipVec 3 1 0 = stdVec 3 1 0 := by
    rw [stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul]
  rw [hrec]
  simp only [b, b4_singleton, b4_pair (by decide : (0 : Fin 4) < 3),
    b4_pair (by decide : (1 : Fin 4) < 3), b4_pair (by decide : (2 : Fin 4) < 3),
    b4_pair (by decide : (1 : Fin 4) < 2), b4_pair (by decide : (0 : Fin 4) < 2),
    b4_pair (by decide : (0 : Fin 4) < 1),
    b4_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
    b4_triple (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    b4_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)]
  simp only [mul_add, mul_smul_comm, ← mul_assoc, e0_sq_31, one_mul]
  module

private lemma mul_emFieldStrength_bivector_expand
    (v : CliffordAlgebra (realCliffordForm 3 1)) (a0 a1 a2 c0 c1 c2 : ℝ) :
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    v * ((-a0) • b {0, 3} + (-a1) • b {1, 3} + (-a2) • b {2, 3} +
          (-c0) • b {1, 2} + c1 • b {0, 2} + (-c2) • b {0, 1}) =
      (-a0) • (v * (stdVec 3 1 0 * stdVec 3 1 3)) +
        (-a1) • (v * (stdVec 3 1 1 * stdVec 3 1 3)) +
        (-a2) • (v * (stdVec 3 1 2 * stdVec 3 1 3)) +
        (-c0) • (v * (stdVec 3 1 1 * stdVec 3 1 2)) +
        c1 • (v * (stdVec 3 1 0 * stdVec 3 1 2)) +
        (-c2) • (v * (stdVec 3 1 0 * stdVec 3 1 1)) := by
  intro b
  simp only [b, b4_pair (by decide : (0 : Fin 4) < 3),
    b4_pair (by decide : (1 : Fin 4) < 3), b4_pair (by decide : (2 : Fin 4) < 3),
    b4_pair (by decide : (1 : Fin 4) < 2), b4_pair (by decide : (0 : Fin 4) < 2),
    b4_pair (by decide : (0 : Fin 4) < 1), mul_add, mul_smul_comm]

private lemma recip_mul_emFieldStrength_1 (a0 a1 a2 c0 c1 c2 : ℝ) :
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    stdRecipVec 3 1 1 *
        ((-a0) • b {0, 3} + (-a1) • b {1, 3} + (-a2) • b {2, 3} +
          (-c0) • b {1, 2} + c1 • b {0, 2} + (-c2) • b {0, 1}) =
      c2 • b {0} + (-c0) • b {2} + (-a1) • b {3} +
        (-a2) • b {1, 2, 3} + a0 • b {0, 1, 3} + (-c1) • b {0, 1, 2} := by
  intro b
  have hrec : stdRecipVec 3 1 1 = stdVec 3 1 1 := by
    rw [stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul]
  have h10 := stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide)
  have hp03 : stdVec 3 1 1 * (stdVec 3 1 0 * stdVec 3 1 3) =
      -(stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 3) := by
    rw [← mul_assoc, h10, neg_mul]
  have hp13 : stdVec 3 1 1 * (stdVec 3 1 1 * stdVec 3 1 3) = stdVec 3 1 3 := by
    rw [← mul_assoc, e1_sq_31, one_mul]
  have hp23 : stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 3) =
      stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3 := by
    rw [← mul_assoc]
  have hp12 : stdVec 3 1 1 * (stdVec 3 1 1 * stdVec 3 1 2) = stdVec 3 1 2 := by
    rw [← mul_assoc, e1_sq_31, one_mul]
  have hp02 : stdVec 3 1 1 * (stdVec 3 1 0 * stdVec 3 1 2) =
      -(stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2) := by
    rw [← mul_assoc, h10, neg_mul]
  have hp01 : stdVec 3 1 1 * (stdVec 3 1 0 * stdVec 3 1 1) = -stdVec 3 1 0 := by
    rw [← mul_assoc, h10, neg_mul, mul_assoc, e1_sq_31, mul_one]
  rw [hrec, mul_emFieldStrength_bivector_expand, hp03, hp13, hp23, hp12, hp02, hp01]
  simp only [b, b4_singleton,
    b4_triple (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    b4_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
    b4_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)]
  module

private lemma recip_mul_emFieldStrength_2 (a0 a1 a2 c0 c1 c2 : ℝ) :
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    stdRecipVec 3 1 2 *
        ((-a0) • b {0, 3} + (-a1) • b {1, 3} + (-a2) • b {2, 3} +
          (-c0) • b {1, 2} + c1 • b {0, 2} + (-c2) • b {0, 1}) =
      (-c1) • b {0} + c0 • b {1} + (-a2) • b {3} +
        a1 • b {1, 2, 3} + a0 • b {0, 2, 3} + (-c2) • b {0, 1, 2} := by
  intro b
  have hrec : stdRecipVec 3 1 2 = stdVec 3 1 2 := by
    rw [stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul]
  have h20 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 0) (by decide)
  have h21 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 1) (by decide)
  have hp03 : stdVec 3 1 2 * (stdVec 3 1 0 * stdVec 3 1 3) =
      -(stdVec 3 1 0 * stdVec 3 1 2 * stdVec 3 1 3) := by
    rw [← mul_assoc, h20, neg_mul]
  have hp13 : stdVec 3 1 2 * (stdVec 3 1 1 * stdVec 3 1 3) =
      -(stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3) := by
    rw [← mul_assoc, h21, neg_mul]
  have hp23 : stdVec 3 1 2 * (stdVec 3 1 2 * stdVec 3 1 3) = stdVec 3 1 3 := by
    rw [← mul_assoc, e2_sq_31, one_mul]
  have hp12 : stdVec 3 1 2 * (stdVec 3 1 1 * stdVec 3 1 2) = -stdVec 3 1 1 := by
    rw [← mul_assoc, h21, neg_mul, mul_assoc, e2_sq_31, mul_one]
  have hp02 : stdVec 3 1 2 * (stdVec 3 1 0 * stdVec 3 1 2) = -stdVec 3 1 0 := by
    rw [← mul_assoc, h20, neg_mul, mul_assoc, e2_sq_31, mul_one]
  have hp01 : stdVec 3 1 2 * (stdVec 3 1 0 * stdVec 3 1 1) =
      stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 := by
    calc stdVec 3 1 2 * (stdVec 3 1 0 * stdVec 3 1 1)
        = (stdVec 3 1 2 * stdVec 3 1 0) * stdVec 3 1 1 := by rw [← mul_assoc]
      _ = -(stdVec 3 1 0 * (stdVec 3 1 2 * stdVec 3 1 1)) := by rw [h20, neg_mul, mul_assoc]
      _ = stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2 := by rw [h21, mul_neg, neg_neg, mul_assoc]
  rw [hrec, mul_emFieldStrength_bivector_expand, hp03, hp13, hp23, hp12, hp02, hp01]
  simp only [b, b4_singleton,
    b4_triple (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    b4_triple (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    b4_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)]
  module

private lemma recip_mul_emFieldStrength_3 (a0 a1 a2 c0 c1 c2 : ℝ) :
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    stdRecipVec 3 1 3 *
        ((-a0) • b {0, 3} + (-a1) • b {1, 3} + (-a2) • b {2, 3} +
          (-c0) • b {1, 2} + c1 • b {0, 2} + (-c2) • b {0, 1}) =
      a0 • b {0} + a1 • b {1} + a2 • b {2} +
        c0 • b {1, 2, 3} + (-c1) • b {0, 2, 3} + c2 • b {0, 1, 3} := by
  intro b
  have hrec : stdRecipVec 3 1 3 = -stdVec 3 1 3 := by
    rw [stdRecipVec_eq_smul, realCliffordWeight_of_le (by decide), neg_one_smul]
  have h30 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 0) (by decide)
  have h31 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 1) (by decide)
  have h32 := stdVec_mul_swap (p := 3) (q := 1) (i := 3) (j := 2) (by decide)
  have hp03 : stdVec 3 1 3 * (stdVec 3 1 0 * stdVec 3 1 3) = stdVec 3 1 0 := by
    rw [← mul_assoc, h30, neg_mul, mul_assoc, e3_sq_31, mul_neg, mul_one, neg_neg]
  have hp13 : stdVec 3 1 3 * (stdVec 3 1 1 * stdVec 3 1 3) = stdVec 3 1 1 := by
    rw [← mul_assoc, h31, neg_mul, mul_assoc, e3_sq_31, mul_neg, mul_one, neg_neg]
  have hp23 : stdVec 3 1 3 * (stdVec 3 1 2 * stdVec 3 1 3) = stdVec 3 1 2 := by
    rw [← mul_assoc, h32, neg_mul, mul_assoc, e3_sq_31, mul_neg, mul_one, neg_neg]
  have hp12 : stdVec 3 1 3 * (stdVec 3 1 1 * stdVec 3 1 2) =
      stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3 := by
    calc stdVec 3 1 3 * (stdVec 3 1 1 * stdVec 3 1 2)
        = (stdVec 3 1 3 * stdVec 3 1 1) * stdVec 3 1 2 := by rw [← mul_assoc]
      _ = -(stdVec 3 1 1 * (stdVec 3 1 3 * stdVec 3 1 2)) := by rw [h31, neg_mul, mul_assoc]
      _ = stdVec 3 1 1 * stdVec 3 1 2 * stdVec 3 1 3 := by rw [h32, mul_neg, neg_neg, mul_assoc]
  have hp02 : stdVec 3 1 3 * (stdVec 3 1 0 * stdVec 3 1 2) =
      stdVec 3 1 0 * stdVec 3 1 2 * stdVec 3 1 3 := by
    calc stdVec 3 1 3 * (stdVec 3 1 0 * stdVec 3 1 2)
        = (stdVec 3 1 3 * stdVec 3 1 0) * stdVec 3 1 2 := by rw [← mul_assoc]
      _ = -(stdVec 3 1 0 * (stdVec 3 1 3 * stdVec 3 1 2)) := by rw [h30, neg_mul, mul_assoc]
      _ = stdVec 3 1 0 * stdVec 3 1 2 * stdVec 3 1 3 := by rw [h32, mul_neg, neg_neg, mul_assoc]
  have hp01 : stdVec 3 1 3 * (stdVec 3 1 0 * stdVec 3 1 1) =
      stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 3 := by
    calc stdVec 3 1 3 * (stdVec 3 1 0 * stdVec 3 1 1)
        = (stdVec 3 1 3 * stdVec 3 1 0) * stdVec 3 1 1 := by rw [← mul_assoc]
      _ = -(stdVec 3 1 0 * (stdVec 3 1 3 * stdVec 3 1 1)) := by rw [h30, neg_mul, mul_assoc]
      _ = stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 3 := by rw [h31, mul_neg, neg_neg, mul_assoc]
  rw [hrec, mul_emFieldStrength_bivector_expand]
  simp only [b, b4_singleton,
    b4_triple (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    b4_triple (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    b4_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
    neg_mul, hp03, hp13, hp23, hp12, hp02, hp01]
  module

private lemma differentiableAt_coord_of_pi {n m : ℕ} {V : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} (hV : DifferentiableAt ℝ V x) (j : Fin m) :
    DifferentiableAt ℝ (fun y ↦ V y j) x :=
  (differentiableAt_pi.mp hV) j

private lemma fderiv_emFieldStrength_single {E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 4 → ℝ} (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x)
    (μ : Fin (3 + 1)) :
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    fderiv ℝ (emFieldStrength E B) x (Pi.single μ 1) =
      (-fderiv ℝ (fun y ↦ E y 0) x (Pi.single μ 1)) • b {0, 3} +
        (-fderiv ℝ (fun y ↦ E y 1) x (Pi.single μ 1)) • b {1, 3} +
        (-fderiv ℝ (fun y ↦ E y 2) x (Pi.single μ 1)) • b {2, 3} +
        (-fderiv ℝ (fun y ↦ B y 0) x (Pi.single μ 1)) • b {1, 2} +
        fderiv ℝ (fun y ↦ B y 1) x (Pi.single μ 1) • b {0, 2} +
        (-fderiv ℝ (fun y ↦ B y 2) x (Pi.single μ 1)) • b {0, 1} := by
  intro b
  have hfun : emFieldStrength E B =
      (((((fun y ↦ (-E y 0) • b {0, 3}) + fun y ↦ (-E y 1) • b {1, 3}) +
          fun y ↦ (-E y 2) • b {2, 3}) +
        fun y ↦ (-B y 0) • b {1, 2}) +
        fun y ↦ B y 1 • b {0, 2}) +
      fun y ↦ (-B y 2) • b {0, 1} :=
    funext (emFieldStrength_eq_basis_sum E B)
  have hE0 : DifferentiableAt ℝ (fun y ↦ -E y 0) x := (differentiableAt_coord_of_pi hE 0).neg
  have hE1 : DifferentiableAt ℝ (fun y ↦ -E y 1) x := (differentiableAt_coord_of_pi hE 1).neg
  have hE2 : DifferentiableAt ℝ (fun y ↦ -E y 2) x := (differentiableAt_coord_of_pi hE 2).neg
  have hB0 : DifferentiableAt ℝ (fun y ↦ -B y 0) x := (differentiableAt_coord_of_pi hB 0).neg
  have hB1 : DifferentiableAt ℝ (fun y ↦ B y 1) x := differentiableAt_coord_of_pi hB 1
  have hB2 : DifferentiableAt ℝ (fun y ↦ -B y 2) x := (differentiableAt_coord_of_pi hB 2).neg
  have ht0 : DifferentiableAt ℝ (fun y ↦ (-E y 0) • b {0, 3}) x := hE0.smul_const (b {0, 3})
  have ht1 : DifferentiableAt ℝ (fun y ↦ (-E y 1) • b {1, 3}) x := hE1.smul_const (b {1, 3})
  have ht2 : DifferentiableAt ℝ (fun y ↦ (-E y 2) • b {2, 3}) x := hE2.smul_const (b {2, 3})
  have ht3 : DifferentiableAt ℝ (fun y ↦ (-B y 0) • b {1, 2}) x := hB0.smul_const (b {1, 2})
  have ht4 : DifferentiableAt ℝ (fun y ↦ B y 1 • b {0, 2}) x := hB1.smul_const (b {0, 2})
  have ht5 : DifferentiableAt ℝ (fun y ↦ (-B y 2) • b {0, 1}) x := hB2.smul_const (b {0, 1})
  rw [hfun,
    fderiv_add ((((ht0.add ht1).add ht2).add ht3).add ht4) ht5,
    fderiv_add (((ht0.add ht1).add ht2).add ht3) ht4,
    fderiv_add ((ht0.add ht1).add ht2) ht3,
    fderiv_add (ht0.add ht1) ht2,
    fderiv_add ht0 ht1]
  simp only [add_apply,
    (hE0.hasFDerivAt.smul_const (b {0, 3})).fderiv,
    (hE1.hasFDerivAt.smul_const (b {1, 3})).fderiv,
    (hE2.hasFDerivAt.smul_const (b {2, 3})).fderiv,
    (hB0.hasFDerivAt.smul_const (b {1, 2})).fderiv,
    (hB1.hasFDerivAt.smul_const (b {0, 2})).fderiv,
    (hB2.hasFDerivAt.smul_const (b {0, 1})).fderiv,
    ContinuousLinearMap.smulRight_apply, fderiv_fun_neg, neg_apply]

/-- **Explicit orthogonal-basis expansion of `∂ F` in `Cℓ(3, 1)`**: for differentiable `E, B`,
`vecDeriv 3 1 (emFieldStrength E B) x` decomposes onto the four grade-1 basis vectors
`{0}, {1}, {2}, {3}` and four grade-3 basis trivectors `{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}`
with coefficients given by the Maxwell differential operators. -/
theorem vecDeriv_emFieldStrength_eq_basis_sum {E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 4 → ℝ} (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) :
    let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
    vecDeriv 3 1 (emFieldStrength E B) x =
      (timeDeriv3 E x 0 + spatialCurl3 B x 0) • b {0} +
        (timeDeriv3 E x 1 + spatialCurl3 B x 1) • b {1} +
        (timeDeriv3 E x 2 + spatialCurl3 B x 2) • b {2} +
        (-spatialDiv3 E x) • b {3} +
        (timeDeriv3 B x 0 - spatialCurl3 E x 0) • b {1, 2, 3} +
        (-timeDeriv3 B x 1 + spatialCurl3 E x 1) • b {0, 2, 3} +
        (timeDeriv3 B x 2 - spatialCurl3 E x 2) • b {0, 1, 3} +
        (-spatialDiv3 B x) • b {0, 1, 2} := by
  intro b
  have hcs2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  rw [vecDeriv_def, Fin.sum_univ_four]
  simp only [fderiv_emFieldStrength_single hE hB, recip_mul_emFieldStrength_0,
    recip_mul_emFieldStrength_1, recip_mul_emFieldStrength_2, recip_mul_emFieldStrength_3,
    spatialDiv3_def, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
    spatialCurl3_apply_zero, spatialCurl3_apply_one, spatialCurl3_apply_two, timeDeriv3_def]
  change _ = _ • b {0} + _ • b {1} + _ • b {2} + _ • b {3} +
    _ • b {1, 2, 3} + _ • b {0, 2, 3} + _ • b {0, 1, 3} + _ • b {0, 1, 2}
  module

/-- **Pointwise Maxwell–Dirac equivalence in `Cℓ(3, 1)`**: for `E, B` differentiable at `x`,
`∂(E + I B)(x) = 0` holds if and only if `(E, -B)` satisfies the four source-free Maxwell
equations at `x`. -/
theorem vecDeriv_emFieldStrength_eq_zero_iff {E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 4 → ℝ} (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) :
    vecDeriv 3 1 (emFieldStrength E B) x = 0 ↔ IsMaxwell3DAt E (fun y ↦ -B y) x := by
  let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
  have hnegB : ∀ j : Fin 3, (fun y ↦ (-B y) j) = fun y ↦ -(B y j) := fun _ ↦ rfl
  have hdivB : spatialDiv3 (fun y ↦ -B y) x = -spatialDiv3 B x := by
    simp only [spatialDiv3_def, hnegB, fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib]
  have hcurlB0 : spatialCurl3 (fun y ↦ -B y) x 0 = -spatialCurl3 B x 0 := by
    simp only [spatialCurl3_apply_zero, hnegB, fderiv_fun_neg, neg_apply]
    ring
  have hcurlB1 : spatialCurl3 (fun y ↦ -B y) x 1 = -spatialCurl3 B x 1 := by
    simp only [spatialCurl3_apply_one, hnegB, fderiv_fun_neg, neg_apply]
    ring
  have hcurlB2 : spatialCurl3 (fun y ↦ -B y) x 2 = -spatialCurl3 B x 2 := by
    simp only [spatialCurl3_apply_two, hnegB, fderiv_fun_neg, neg_apply]
    ring
  have hdtB : ∀ j : Fin 3, timeDeriv3 (fun y ↦ -B y) x j = -timeDeriv3 B x j := fun j ↦ by
    simp only [timeDeriv3_def, hnegB, fderiv_fun_neg, neg_apply]
  rw [vecDeriv_emFieldStrength_eq_basis_sum hE hB, isMaxwell3DAt_iff, hdivB]
  constructor
  · intro hzero
    have hcoeff : ∀ s : Finset (Fin (3 + 1)),
        b.repr ((timeDeriv3 E x 0 + spatialCurl3 B x 0) • b {0} +
          (timeDeriv3 E x 1 + spatialCurl3 B x 1) • b {1} +
          (timeDeriv3 E x 2 + spatialCurl3 B x 2) • b {2} +
          (-spatialDiv3 E x) • b {3} +
          (timeDeriv3 B x 0 - spatialCurl3 E x 0) • b {1, 2, 3} +
          (-timeDeriv3 B x 1 + spatialCurl3 E x 1) • b {0, 2, 3} +
          (timeDeriv3 B x 2 - spatialCurl3 E x 2) • b {0, 1, 3} +
          (-spatialDiv3 B x) • b {0, 1, 2}) s = 0 := fun s ↦ by
      rw [hzero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hextract : ∀ t : Finset (Fin 4),
        ((timeDeriv3 E x 0 + spatialCurl3 B x 0) *
            (if ({0} : Finset (Fin 4)) = t then 1 else 0) +
          (timeDeriv3 E x 1 + spatialCurl3 B x 1) *
            (if ({1} : Finset (Fin 4)) = t then 1 else 0) +
          (timeDeriv3 E x 2 + spatialCurl3 B x 2) *
            (if ({2} : Finset (Fin 4)) = t then 1 else 0) +
          (-spatialDiv3 E x) *
            (if ({3} : Finset (Fin 4)) = t then 1 else 0) +
          (timeDeriv3 B x 0 - spatialCurl3 E x 0) *
            (if ({1, 2, 3} : Finset (Fin 4)) = t then 1 else 0) +
          (-timeDeriv3 B x 1 + spatialCurl3 E x 1) *
            (if ({0, 2, 3} : Finset (Fin 4)) = t then 1 else 0) +
          (timeDeriv3 B x 2 - spatialCurl3 E x 2) *
            (if ({0, 1, 3} : Finset (Fin 4)) = t then 1 else 0) +
          (-spatialDiv3 B x) *
            (if ({0, 1, 2} : Finset (Fin 4)) = t then 1 else 0)) = 0 := by
      intro t
      have ht := hcoeff t
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul] at ht
      exact ht
    have hc0 : timeDeriv3 E x 0 + spatialCurl3 B x 0 = 0 := by
      simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using hextract {0}
    have hc1 : timeDeriv3 E x 1 + spatialCurl3 B x 1 = 0 := by
      simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using hextract {1}
    have hc2 : timeDeriv3 E x 2 + spatialCurl3 B x 2 = 0 := by
      simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using hextract {2}
    have hc3 : -spatialDiv3 E x = 0 := by
      have ht : -spatialDiv3 E x = 0 := by
        simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using hextract {3}
      exact ht
    have hc123 : timeDeriv3 B x 0 - spatialCurl3 E x 0 = 0 := by
      simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using hextract {1, 2, 3}
    have hc023 : -timeDeriv3 B x 1 + spatialCurl3 E x 1 = 0 := by
      simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using hextract {0, 2, 3}
    have hc013 : timeDeriv3 B x 2 - spatialCurl3 E x 2 = 0 := by
      simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using hextract {0, 1, 3}
    have hc012 : -spatialDiv3 B x = 0 := by
      simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using hextract {0, 1, 2}
    refine ⟨neg_eq_zero.mp hc3, ?_, hc012, ?_⟩
    · ext j
      fin_cases j
      · simp only [Fin.zero_eta, Pi.neg_apply, hdtB, neg_neg]
        linarith
      · simp only [Fin.mk_one, Pi.neg_apply, hdtB, neg_neg]
        linarith
      · simp only [Fin.reduceFinMk, Pi.neg_apply, hdtB, neg_neg]
        linarith
    · ext j
      fin_cases j
      · simp only [Fin.zero_eta, hcurlB0]
        linarith
      · simp only [Fin.mk_one, hcurlB1]
        linarith
      · simp only [Fin.reduceFinMk, hcurlB2]
        linarith
  · rintro ⟨hdivE, hfar, hdivB, hamp⟩
    have hf0 := congrFun hfar 0
    have hf1 := congrFun hfar 1
    have hf2 := congrFun hfar 2
    have ha0 := congrFun hamp 0
    have ha1 := congrFun hamp 1
    have ha2 := congrFun hamp 2
    simp only [Pi.neg_apply, hdtB, neg_neg, hcurlB0, hcurlB1, hcurlB2] at hf0 hf1 hf2 ha0 ha1 ha2
    have h1 : timeDeriv3 E x 0 + spatialCurl3 B x 0 = 0 := by linarith
    have h2 : timeDeriv3 E x 1 + spatialCurl3 B x 1 = 0 := by linarith
    have h3 : timeDeriv3 E x 2 + spatialCurl3 B x 2 = 0 := by linarith
    have h4 : -spatialDiv3 E x = 0 := by simp [hdivE]
    have h5 : timeDeriv3 B x 0 - spatialCurl3 E x 0 = 0 := by linarith
    have h6 : -timeDeriv3 B x 1 + spatialCurl3 E x 1 = 0 := by linarith
    have h7 : timeDeriv3 B x 2 - spatialCurl3 E x 2 = 0 := by linarith
    rw [h1, h2, h3, h4, h5, h6, h7, hdivB]
    simp

/-- **Pointwise Maxwell–Dirac equivalence with timelike-first pseudoscalar `γ₀ γ₁ γ₂ γ₃ = -I`**:
for `E, B` differentiable at `x`, `∂(E + (γ₀ γ₁ γ₂ γ₃) B)(x) = 0` holds if and only if
`IsMaxwell3DAt E B x`. -/
theorem vecDeriv_emFieldStrength_neg_eq_zero_iff {E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 4 → ℝ} (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) :
    vecDeriv 3 1 (emFieldStrength E (fun y ↦ -B y)) x = 0 ↔ IsMaxwell3DAt E B x := by
  change vecDeriv 3 1 (emFieldStrength E (-B)) x = 0 ↔ IsMaxwell3DAt E B x
  rw [vecDeriv_emFieldStrength_eq_zero_iff hE hB.neg]
  simp only [Pi.neg_apply, neg_neg]

private lemma b4_repr_eq_zero {s t : Finset (Fin (3 + 1))} (h : s ≠ t) :
    (basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))).repr
      (basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1))) s) t = 0 := by
  rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma b4_repr_self (s : Finset (Fin (3 + 1))) :
    (basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))).repr
      (basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1))) s) s = 1 := by
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]

private lemma differentiable_emFieldStrength_iff {E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)} :
    Differentiable ℝ (emFieldStrength E B) ↔ Differentiable ℝ E ∧ Differentiable ℝ B := by
  let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
  refine ⟨fun h ↦ ⟨differentiable_pi.mpr fun j ↦ ?_, differentiable_pi.mpr fun j ↦ ?_⟩,
    fun ⟨hE, hB⟩ ↦ ?_⟩
  · have hE' : ∀ x, E x j = -b.repr (emFieldStrength E B x) {j.castSucc, 3} := by
      intro x
      fin_cases j
      · change E x 0 = -b.repr (emFieldStrength E B x) {0, 3}
        rw [emFieldStrength_eq_basis_sum]
        simp only [b, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          b4_repr_self,
          b4_repr_eq_zero (by decide : ({1, 3} : Finset (Fin (3 + 1))) ≠ {0, 3}),
          b4_repr_eq_zero (by decide : ({2, 3} : Finset (Fin (3 + 1))) ≠ {0, 3}),
          b4_repr_eq_zero (by decide : ({1, 2} : Finset (Fin (3 + 1))) ≠ {0, 3}),
          b4_repr_eq_zero (by decide : ({0, 2} : Finset (Fin (3 + 1))) ≠ {0, 3}),
          b4_repr_eq_zero (by decide : ({0, 1} : Finset (Fin (3 + 1))) ≠ {0, 3})]; ring
      · change E x 1 = -b.repr (emFieldStrength E B x) {1, 3}
        rw [emFieldStrength_eq_basis_sum]
        simp only [b, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          b4_repr_self,
          b4_repr_eq_zero (by decide : ({0, 3} : Finset (Fin (3 + 1))) ≠ {1, 3}),
          b4_repr_eq_zero (by decide : ({2, 3} : Finset (Fin (3 + 1))) ≠ {1, 3}),
          b4_repr_eq_zero (by decide : ({1, 2} : Finset (Fin (3 + 1))) ≠ {1, 3}),
          b4_repr_eq_zero (by decide : ({0, 2} : Finset (Fin (3 + 1))) ≠ {1, 3}),
          b4_repr_eq_zero (by decide : ({0, 1} : Finset (Fin (3 + 1))) ≠ {1, 3})]; ring
      · change E x 2 = -b.repr (emFieldStrength E B x) {2, 3}
        rw [emFieldStrength_eq_basis_sum]
        simp only [b, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          b4_repr_self,
          b4_repr_eq_zero (by decide : ({0, 3} : Finset (Fin (3 + 1))) ≠ {2, 3}),
          b4_repr_eq_zero (by decide : ({1, 3} : Finset (Fin (3 + 1))) ≠ {2, 3}),
          b4_repr_eq_zero (by decide : ({1, 2} : Finset (Fin (3 + 1))) ≠ {2, 3}),
          b4_repr_eq_zero (by decide : ({0, 2} : Finset (Fin (3 + 1))) ≠ {2, 3}),
          b4_repr_eq_zero (by decide : ({0, 1} : Finset (Fin (3 + 1))) ≠ {2, 3})]; ring
    have hfun : (fun x ↦ E x j) = fun x ↦
        -((Finsupp.lapply ({j.castSucc, 3} : Finset (Fin (3 + 1)))) ∘ₗ
          b.repr.toLinearMap).toContinuousLinearMap (emFieldStrength E B x) :=
      funext hE'
    rw [hfun]
    exact (((Finsupp.lapply ({j.castSucc, 3} : Finset (Fin (3 + 1)))) ∘ₗ
      b.repr.toLinearMap).toContinuousLinearMap.differentiable.comp h).neg
  · fin_cases j
    · have h0 : ∀ x, B x 0 = -b.repr (emFieldStrength E B x) {1, 2} := fun x ↦ by
        rw [emFieldStrength_eq_basis_sum]
        simp only [b, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          b4_repr_self,
          b4_repr_eq_zero (by decide : ({0, 3} : Finset (Fin (3 + 1))) ≠ {1, 2}),
          b4_repr_eq_zero (by decide : ({1, 3} : Finset (Fin (3 + 1))) ≠ {1, 2}),
          b4_repr_eq_zero (by decide : ({2, 3} : Finset (Fin (3 + 1))) ≠ {1, 2}),
          b4_repr_eq_zero (by decide : ({0, 2} : Finset (Fin (3 + 1))) ≠ {1, 2}),
          b4_repr_eq_zero (by decide : ({0, 1} : Finset (Fin (3 + 1))) ≠ {1, 2})]; ring
      have hfun : (fun x ↦ B x (⟨0, by decide⟩ : Fin 3)) = fun x ↦
          -((Finsupp.lapply ({1, 2} : Finset (Fin (3 + 1)))) ∘ₗ
            b.repr.toLinearMap).toContinuousLinearMap (emFieldStrength E B x) :=
        funext h0
      rw [hfun]
      exact (((Finsupp.lapply ({1, 2} : Finset (Fin (3 + 1)))) ∘ₗ
        b.repr.toLinearMap).toContinuousLinearMap.differentiable.comp h).neg
    · have h1 : ∀ x, B x 1 = b.repr (emFieldStrength E B x) {0, 2} := fun x ↦ by
        rw [emFieldStrength_eq_basis_sum]
        simp only [b, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          b4_repr_self,
          b4_repr_eq_zero (by decide : ({0, 3} : Finset (Fin (3 + 1))) ≠ {0, 2}),
          b4_repr_eq_zero (by decide : ({1, 3} : Finset (Fin (3 + 1))) ≠ {0, 2}),
          b4_repr_eq_zero (by decide : ({2, 3} : Finset (Fin (3 + 1))) ≠ {0, 2}),
          b4_repr_eq_zero (by decide : ({1, 2} : Finset (Fin (3 + 1))) ≠ {0, 2}),
          b4_repr_eq_zero (by decide : ({0, 1} : Finset (Fin (3 + 1))) ≠ {0, 2})]; ring
      have hfun : (fun x ↦ B x (⟨1, by decide⟩ : Fin 3)) = fun x ↦
          ((Finsupp.lapply ({0, 2} : Finset (Fin (3 + 1)))) ∘ₗ
            b.repr.toLinearMap).toContinuousLinearMap (emFieldStrength E B x) :=
        funext h1
      rw [hfun]
      exact ((Finsupp.lapply ({0, 2} : Finset (Fin (3 + 1)))) ∘ₗ
        b.repr.toLinearMap).toContinuousLinearMap.differentiable.comp h
    · have h2 : ∀ x, B x 2 = -b.repr (emFieldStrength E B x) {0, 1} := fun x ↦ by
        rw [emFieldStrength_eq_basis_sum]
        simp only [b, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          b4_repr_self,
          b4_repr_eq_zero (by decide : ({0, 3} : Finset (Fin (3 + 1))) ≠ {0, 1}),
          b4_repr_eq_zero (by decide : ({1, 3} : Finset (Fin (3 + 1))) ≠ {0, 1}),
          b4_repr_eq_zero (by decide : ({2, 3} : Finset (Fin (3 + 1))) ≠ {0, 1}),
          b4_repr_eq_zero (by decide : ({1, 2} : Finset (Fin (3 + 1))) ≠ {0, 1}),
          b4_repr_eq_zero (by decide : ({0, 2} : Finset (Fin (3 + 1))) ≠ {0, 1})]; ring
      have hfun : (fun x ↦ B x (⟨2, by decide⟩ : Fin 3)) = fun x ↦
          -((Finsupp.lapply ({0, 1} : Finset (Fin (3 + 1)))) ∘ₗ
            b.repr.toLinearMap).toContinuousLinearMap (emFieldStrength E B x) :=
        funext h2
      rw [hfun]
      exact (((Finsupp.lapply ({0, 1} : Finset (Fin (3 + 1)))) ∘ₗ
        b.repr.toLinearMap).toContinuousLinearMap.differentiable.comp h).neg
  · have hfun : emFieldStrength E B = fun x ↦
        (-E x 0) • b {0, 3} + (-E x 1) • b {1, 3} + (-E x 2) • b {2, 3} +
          (-B x 0) • b {1, 2} + B x 1 • b {0, 2} + (-B x 2) • b {0, 1} :=
      funext (emFieldStrength_eq_basis_sum E B)
    rw [hfun]
    have hE0 := (differentiable_pi.mp hE 0).neg.smul_const (b {0, 3})
    have hE1 := (differentiable_pi.mp hE 1).neg.smul_const (b {1, 3})
    have hE2 := (differentiable_pi.mp hE 2).neg.smul_const (b {2, 3})
    have hB0 := (differentiable_pi.mp hB 0).neg.smul_const (b {1, 2})
    have hB1 := (differentiable_pi.mp hB 1).smul_const (b {0, 2})
    have hB2 := (differentiable_pi.mp hB 2).neg.smul_const (b {0, 1})
    exact ((((hE0.add hE1).add hE2).add hB0).add hB1).add hB2

/-- **Global Maxwell–Dirac equivalence in `Cℓ(3, 1)`**: `emFieldStrength E B` is monogenic if and
only if `(E, -B)` satisfies the global source-free Maxwell equations on `Fin 4 → ℝ`. -/
theorem isMonogenic_emFieldStrength_iff (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) :
    IsMonogenic 3 1 (emFieldStrength E B) ↔ IsMaxwell3D E (fun y ↦ -B y) := by
  rw [isMonogenic_iff, differentiable_emFieldStrength_iff, isMaxwell3D_iff]
  refine ⟨fun ⟨⟨hE, hB⟩, hmon⟩ ↦ ⟨hE, hB.neg, fun x ↦ ?_⟩,
    fun ⟨hE, hnegB, hmax⟩ ↦ ⟨⟨hE, by simpa using hnegB.neg⟩, fun x ↦ ?_⟩⟩
  · exact (vecDeriv_emFieldStrength_eq_zero_iff (hE x) (hB x)).mp (hmon x)
  · have hB : Differentiable ℝ B := by simpa using hnegB.neg
    exact (vecDeriv_emFieldStrength_eq_zero_iff (hE x) (hB x)).mpr (hmax x)

/-- **Global Maxwell–Dirac equivalence with timelike-first pseudoscalar `γ₀ γ₁ γ₂ γ₃ = -I`**:
`emFieldStrength E (fun y ↦ -B y)` is monogenic if and only if `IsMaxwell3D E B`. -/
theorem isMonogenic_emFieldStrength_neg_iff (E B : (Fin 4 → ℝ) → (Fin 3 → ℝ)) :
    IsMonogenic 3 1 (emFieldStrength E (fun y ↦ -B y)) ↔ IsMaxwell3D E B := by
  have hneg : (fun y ↦ -(-B y)) = B := funext fun y ↦ neg_neg (B y)
  rw [isMonogenic_emFieldStrength_iff, hneg]

end MaxwellClifford

/-! ### 3. Vector Potential and Gauge Invariance (`F = ∂ ∧ A`, `A ↦ A + ∂ϕ`) -/

section GaugeInvariance

/-- **Gauge invariance of the exterior vector derivative**: for any `C²` scalar field `ϕ` and
differentiable multivector potential `A`, `∂ ∧ (A + ∂ϕ) = ∂ ∧ A` because
`∂ ∧ (∂ϕ) = ∂ ∧ (∂ ∧ ϕ) = 0`. -/
theorem vecDerivWedge_add_vecDeriv_algebraMap {p q : ℕ}
    {A : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    {ϕ : (Fin (p + q) → ℝ) → ℝ} {x : Fin (p + q) → ℝ}
    (hA : DifferentiableAt ℝ A x) (hϕ : ContDiffAt ℝ 2 ϕ x) :
    vecDerivWedge p q
        (fun y ↦ A y + vecDeriv p q
          (fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ z)) y) x =
      vecDerivWedge p q A x := by
  set Φ : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q) :=
    fun z ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ z)
  have hΦ_eq : Φ = fun z ↦ ϕ z • (1 : CliffordAlgebra (realCliffordForm p q)) := by
    ext z; dsimp only [Φ]; rw [Algebra.smul_def, mul_one]
  have hΦ2 : ContDiffAt ℝ 2 Φ x := by
    rw [hΦ_eq]
    exact hϕ.smul (contDiffAt_const (c := (1 : CliffordAlgebra (realCliffordForm p q))))
  have hdΦ : DifferentiableAt ℝ (vecDeriv p q Φ) x :=
    differentiableAt_vecDeriv_of_contDiffAt_two hΦ2
  have hev_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ ϕ y := by
    obtain ⟨s, hs_nhds, hs_cd⟩ :=
      hϕ.contDiffOn (m := 1) (by decide : (1 : WithTop ℕ∞) ≤ 2) (by decide)
    obtain ⟨t, hts, ht_open, hxt⟩ := mem_nhds_iff.mp hs_nhds
    filter_upwards [ht_open.mem_nhds hxt] with y hyt
    exact (hs_cd.differentiableOn one_ne_zero y (hts hyt)).differentiableAt
      (Filter.mem_of_superset (ht_open.mem_nhds hyt) hts)
  have hev_eq : (vecDeriv p q Φ) =ᶠ[nhds x] (vecDerivWedge p q Φ) := by
    filter_upwards [hev_diff] with y hy
    exact vecDeriv_algebraMap_eq_vecDerivWedge hy
  have hvw_eq :
      vecDerivWedge p q (vecDeriv p q Φ) x = vecDerivWedge p q (vecDerivWedge p q Φ) x := by
    rw [vecDerivWedge_def, vecDerivWedge_def, hev_eq.fderiv_eq]
  rw [vecDerivWedge_add hA hdΦ, hvw_eq, vecDerivWedge_vecDerivWedge_eq_zero hΦ2, add_zero]

/-- The exterior derivative `∂ ∧ A` of a differentiable 1-vector field `A` takes values in
`gradeSubmodule (realCliffordForm p q) 2`. -/
theorem vecDerivWedge_mem_gradeSubmodule_two_of_mem_one {p q : ℕ}
    {A : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    (hA1 : ∀ y, A y ∈ gradeSubmodule (realCliffordForm p q) 1)
    {x : Fin (p + q) → ℝ} (hAx : DifferentiableAt ℝ A x) :
    vecDerivWedge p q A x ∈ gradeSubmodule (realCliffordForm p q) 2 := by
  have hproj : (fun y ↦ gradeProj (realCliffordForm p q) 1 (A y)) = A :=
    funext fun y ↦ gradeProj_eq_self_of_mem (hA1 y)
  rw [vecDerivWedge_def]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hmem : fderiv ℝ A x (Pi.single i 1) ∈ gradeSubmodule (realCliffordForm p q) 1 := by
    rw [← hproj, fderiv_linearMap_comp (gradeProj (realCliffordForm p q) 1) hAx]
    exact gradeProj_mem_gradeSubmodule 1 _
  exact vecWedge_mem_gradeSubmodule hmem _

/-- For any `C²` potential `A`, the exterior derivative `F = ∂ ∧ A` is automatically closed
(`∂ ∧ F = 0`). -/
theorem vecDerivWedge_vecDerivWedge_of_contDiff {p q : ℕ}
    {A : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    (hA : ContDiff ℝ 2 A) (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q (vecDerivWedge p q A) x = 0 :=
  vecDerivWedge_vecDerivWedge_eq_zero hA.contDiffAt

/-- **Monogenicity of an exterior-derivative field `F = ∂ ∧ A`**: for any `C²` field `A`,
`F = ∂ ∧ A` is monogenic (`∂ F = 0`) if and only if `∂ · F = 0` everywhere. -/
theorem isMonogenic_vecDerivWedge_iff {p q : ℕ}
    {A : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    (hA : ContDiff ℝ 2 A) :
    IsMonogenic p q (vecDerivWedge p q A) ↔
      ∀ x, vecDerivDot p q (vecDerivWedge p q A) x = 0 := by
  have hdiff : Differentiable ℝ (vecDerivWedge p q A) := fun x ↦
    differentiableAt_vecDerivWedge_of_contDiffAt_two hA.contDiffAt
  rw [isMonogenic_iff]
  refine ⟨fun ⟨_, hmon⟩ x ↦ ?_, fun hdot ↦ ⟨hdiff, fun x ↦ ?_⟩⟩
  · have h := hmon x
    rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge,
      vecDerivWedge_vecDerivWedge_of_contDiff hA x, add_zero] at h
    exact h
  · rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, hdot x,
      vecDerivWedge_vecDerivWedge_of_contDiff hA x, add_zero]

end GaugeInvariance

/-! ### 4. Three-Dimensional Spatial Curl vs Exterior Derivative in `Cℓ(3, 0)` -/

section SpatialCurlThreeZero

/-- Three-dimensional spatial curl
`∇ × B = (∂₁ B₂ - ∂₂ B₁, ∂₂ B₀ - ∂₀ B₂, ∂₀ B₁ - ∂₁ B₀)` for a 3D vector field
`B : (Fin 3 → ℝ) → (Fin 3 → ℝ)`. -/
def spatialCurl3D (B : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![fderiv ℝ (fun y ↦ B y 2) x (Pi.single 1 1) - fderiv ℝ (fun y ↦ B y 1) x (Pi.single 2 1),
    fderiv ℝ (fun y ↦ B y 0) x (Pi.single 2 1) - fderiv ℝ (fun y ↦ B y 2) x (Pi.single 0 1),
    fderiv ℝ (fun y ↦ B y 1) x (Pi.single 0 1) - fderiv ℝ (fun y ↦ B y 0) x (Pi.single 1 1)]

/-- Defining formula for `spatialCurl3D`. -/
theorem spatialCurl3D_def (B : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialCurl3D B x =
      ![fderiv ℝ (fun y ↦ B y 2) x (Pi.single 1 1) -
          fderiv ℝ (fun y ↦ B y 1) x (Pi.single 2 1),
        fderiv ℝ (fun y ↦ B y 0) x (Pi.single 2 1) -
          fderiv ℝ (fun y ↦ B y 2) x (Pi.single 0 1),
        fderiv ℝ (fun y ↦ B y 1) x (Pi.single 0 1) -
          fderiv ℝ (fun y ↦ B y 0) x (Pi.single 1 1)] := by
  rfl

@[simp]
theorem spatialCurl3D_apply_zero (B : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialCurl3D B x 0 =
      fderiv ℝ (fun y ↦ B y 2) x (Pi.single 1 1) - fderiv ℝ (fun y ↦ B y 1) x (Pi.single 2 1) := by
  simp [spatialCurl3D]

@[simp]
theorem spatialCurl3D_apply_one (B : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialCurl3D B x 1 =
      fderiv ℝ (fun y ↦ B y 0) x (Pi.single 2 1) - fderiv ℝ (fun y ↦ B y 2) x (Pi.single 0 1) := by
  simp [spatialCurl3D]

@[simp]
theorem spatialCurl3D_apply_two (B : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialCurl3D B x 2 =
      fderiv ℝ (fun y ↦ B y 1) x (Pi.single 0 1) - fderiv ℝ (fun y ↦ B y 0) x (Pi.single 1 1) := by
  simp [spatialCurl3D]

private lemma realPseudoscalar_three_zero_comm_ι (v : Fin 3 → ℝ) :
    realPseudoscalar 3 0 * ι (realCliffordForm 3 0) v =
      ι (realCliffordForm 3 0) v * realPseudoscalar 3 0 := by
  let b3 := Pi.basisFun ℝ (Fin 3)
  rw [← b3.sum_repr v]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [b3, Pi.basisFun_apply, ← stdVec_def 3 0 i, realPseudoscalar_three_zero_eq_mul]
  have h10 := stdVec_mul_swap (p := 3) (q := 0) (i := 1) (j := 0) (by decide)
  have h20 := stdVec_mul_swap (p := 3) (q := 0) (i := 2) (j := 0) (by decide)
  have h21 := stdVec_mul_swap (p := 3) (q := 0) (i := 2) (j := 1) (by decide)
  have h01 : stdVec 3 0 0 * stdVec 3 0 1 = -(stdVec 3 0 1 * stdVec 3 0 0) :=
    neg_eq_iff_eq_neg.mp h10.symm
  have h02 : stdVec 3 0 0 * stdVec 3 0 2 = -(stdVec 3 0 2 * stdVec 3 0 0) :=
    neg_eq_iff_eq_neg.mp h20.symm
  have h12 : stdVec 3 0 1 * stdVec 3 0 2 = -(stdVec 3 0 2 * stdVec 3 0 1) :=
    neg_eq_iff_eq_neg.mp h21.symm
  fin_cases i
  · calc stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2 * stdVec 3 0 0
        = stdVec 3 0 0 * stdVec 3 0 1 * (stdVec 3 0 2 * stdVec 3 0 0) := by simp only [mul_assoc]
      _ = -(stdVec 3 0 0 * (stdVec 3 0 1 * stdVec 3 0 0) * stdVec 3 0 2) := by
          rw [h20]; simp only [mul_neg, mul_assoc]
      _ = stdVec 3 0 0 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2) := by
          conv_lhs => rw [h10]
          simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  · calc stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2 * stdVec 3 0 1
        = stdVec 3 0 0 * stdVec 3 0 1 * (stdVec 3 0 2 * stdVec 3 0 1) := by simp only [mul_assoc]
      _ = -((stdVec 3 0 0 * stdVec 3 0 1) * stdVec 3 0 1 * stdVec 3 0 2) := by
          rw [h21]; simp only [mul_neg, mul_assoc]
      _ = stdVec 3 0 1 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2) := by
          conv_lhs => rw [h01]
          simp only [neg_mul, neg_neg, mul_assoc]
  · calc stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2 * stdVec 3 0 2
        = stdVec 3 0 0 * (stdVec 3 0 1 * stdVec 3 0 2) * stdVec 3 0 2 := by simp only [mul_assoc]
      _ = -((stdVec 3 0 0 * stdVec 3 0 2) * stdVec 3 0 1 * stdVec 3 0 2) := by
          conv_lhs => rw [h12]
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = stdVec 3 0 2 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2) := by
          conv_lhs => rw [h02]
          simp only [neg_mul, neg_neg, mul_assoc]

/-- **3D exterior derivative vs spatial curl in `Cℓ(3, 0)`**: for any differentiable 3D vector
field `B : (Fin 3 → ℝ) → (Fin 3 → ℝ)`,
`∂ ∧ (∑ i, B_i e_i) = I * (∑ i, (∇ × B)_i e_i)`, a grade-2 bivector rather than a grade-1
vector. -/
theorem vecDerivWedge_three_zero_eq_pseudoscalar_mul_spatialCurl3D
    {B : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hB : DifferentiableAt ℝ B x) :
    vecDerivWedge 3 0 (fun y ↦ ∑ i : Fin 3, B y i • stdVec 3 0 i) x =
      realPseudoscalar 3 0 * (∑ i : Fin 3, spatialCurl3D B x i • stdVec 3 0 i) := by
  have hfun : (fun y : Fin (3 + 0) → ℝ ↦ ∑ i : Fin 3, B y i • stdVec 3 0 i) =
      fun y ↦ ι (realCliffordForm 3 0) (B y) := by
    ext y
    let b3 := Pi.basisFun ℝ (Fin 3)
    conv_rhs => rw [← b3.sum_repr (B y)]
    simp only [map_sum, map_smul, b3, Pi.basisFun_apply, Pi.basisFun_repr, stdVec_def]
  have hrhs : (∑ i : Fin 3, spatialCurl3D B x i • stdVec 3 0 i) =
      ι (realCliffordForm 3 0) (spatialCurl3D B x) := by
    let b3 := Pi.basisFun ℝ (Fin 3)
    conv_rhs => rw [← b3.sum_repr (spatialCurl3D B x)]
    simp only [map_sum, map_smul, b3, Pi.basisFun_apply, Pi.basisFun_repr, stdVec_def]
  rw [hfun, hrhs, realPseudoscalar_three_zero_comm_ι, vecDerivWedge_def, Fin.sum_univ_three]
  have hrec : ∀ i : Fin (3 + 0), recipVec 3 0 i = Pi.single i 1 := fun i ↦ by
    rw [recipVec_def, realCliffordWeight_of_lt (by omega), one_smul]
  have hcomp :
      fderiv ℝ (fun y : Fin (3 + 0) → ℝ ↦ ι (realCliffordForm 3 0) (B y)) x =
        (ι (realCliffordForm 3 0)).toContinuousLinearMap.comp (fderiv ℝ B x) :=
    ((ι (realCliffordForm 3 0)).toContinuousLinearMap.hasFDerivAt.comp x hB.hasFDerivAt).fderiv
  have hfd : ∀ i : Fin (3 + 0),
      fderiv ℝ (fun y : Fin (3 + 0) → ℝ ↦ ι (realCliffordForm 3 0) (B y)) x (Pi.single i 1) =
        ι (realCliffordForm 3 0) (fderiv ℝ B (x : Fin (3 + 0) → ℝ) (Pi.single i 1)) := fun i ↦ by
    rw [hcomp]
    rfl
  rw [hrec 0, hrec 1, hrec 2, hfd 0, hfd 1, hfd 2,
    vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar,
    vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar,
    vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar,
    ← add_mul, ← add_mul, ← map_add, ← map_add]
  congr 2
  have hpi : ∀ (v : Fin 3 → ℝ) (j : Fin 3),
      fderiv ℝ B x v j = fderiv ℝ (fun y ↦ B y j) x v := by
    intro v j
    have hcomp_j :
        fderiv ℝ (fun y ↦ B y j) x =
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).toContinuousLinearMap.comp
            (fderiv ℝ B x) :=
      ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        j).toContinuousLinearMap.hasFDerivAt.comp x hB.hasFDerivAt).fderiv
    rw [hcomp_j]
    rfl
  ext j
  fin_cases j <;>
    simp [cross_apply, spatialCurl3D_apply_zero, spatialCurl3D_apply_one, spatialCurl3D_apply_two,
      hpi] <;>
    ring

/-- The 3D exterior derivative `∂ ∧ B` in `Cℓ(3, 0)` lies in
`gradeSubmodule (realCliffordForm 3 0) 2`. -/
theorem vecDerivWedge_three_zero_mem_gradeSubmodule_two
    {B : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hB : DifferentiableAt ℝ B x) :
    vecDerivWedge 3 0 (fun y ↦ ∑ i : Fin 3, B y i • stdVec 3 0 i) x ∈
      gradeSubmodule (realCliffordForm 3 0) 2 := by
  have h1 : ∀ y : Fin (3 + 0) → ℝ,
      (∑ i : Fin 3, B y i • stdVec 3 0 i) ∈ gradeSubmodule (realCliffordForm 3 0) 1 := fun y ↦
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (stdVec_def 3 0 i ▸ ι_mem_gradeSubmodule_one _)
  have hB_sum :
      DifferentiableAt ℝ (fun y : Fin (3 + 0) → ℝ ↦ ∑ i : Fin 3, B y i • stdVec 3 0 i) x := by
    have hsum := DifferentiableAt.sum (u := (Finset.univ : Finset (Fin 3))) fun i _ ↦
      ((differentiableAt_pi.mp hB) i).smul_const (stdVec 3 0 i)
    convert hsum using 1
    ext y
    simp
  exact vecDerivWedge_mem_gradeSubmodule_two_of_mem_one h1 hB_sum

/-- Counterexample in `Cℓ(3, 0)` showing `∂ ∧ B ≠ ∇ × B`: for `B(y) = (0, y₀, 0)`,
`∂ ∧ B(0) = e₀ e₁` (grade 2) whereas `∇ × B(0) = e₂` (grade 1). -/
theorem counterexample_sec1_vecDerivWedge_ne_curl_vector :
    let B : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ![0, y 0, 0]
    vecDerivWedge 3 0 (fun y ↦ ∑ i : Fin 3, B y i • stdVec 3 0 i) 0 ≠
      ∑ i : Fin 3, spatialCurl3D B 0 i • stdVec 3 0 i := by
  intro B
  have hB : Differentiable ℝ B :=
    differentiable_pi.mpr fun j ↦ by
      fin_cases j <;> simp [B, differentiable_const, differentiable_apply]
  have hcurl : spatialCurl3D B 0 = ![0, 0, 1] := by
    ext j
    fin_cases j <;>
      simp [B, spatialCurl3D_apply_zero, spatialCurl3D_apply_one, spatialCurl3D_apply_two,
        fderiv_coord_single, Pi.single_eq_same]
  rw [vecDerivWedge_three_zero_eq_pseudoscalar_mul_spatialCurl3D (hB 0), hcurl,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, zero_smul, one_smul, zero_add]
  have hIe2 : realPseudoscalar 3 0 * stdVec 3 0 2 = stdVec 3 0 0 * stdVec 3 0 1 := by
    rw [realPseudoscalar_three_zero_eq_mul, mul_assoc, stdVec_sq,
      realCliffordWeight_of_lt (by decide), map_one, mul_one]
  rw [hIe2]
  intro heq
  have hgrade2 : stdVec 3 0 0 * stdVec 3 0 1 ∈ gradeSubmodule (realCliffordForm 3 0) 2 := by
    have hcard : ({0, 1} : Finset (Fin (3 + 0))).card = 2 := by decide
    have hb01 :
        basis (realCliffordForm 3 0) (Pi.basisFun ℝ (Fin (3 + 0))) {0, 1} =
          stdVec 3 0 0 * stdVec 3 0 1 := by
      rw [basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 0)
          (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; decide),
        basis_singleton, Pi.basisFun_apply, Pi.basisFun_apply, ← stdVec_def, ← stdVec_def]
    rw [← hb01]
    have hmem := basis_mem_gradeSubmodule
      (Q := realCliffordForm 3 0) (b := Pi.basisFun ℝ (Fin (3 + 0)))
      ({0, 1} : Finset (Fin (3 + 0)))
    rwa [hcard] at hmem
  have hgrade1 : stdVec 3 0 2 ∈ gradeSubmodule (realCliffordForm 3 0) 1 :=
    stdVec_def 3 0 2 ▸ ι_mem_gradeSubmodule_one _
  have hp := congrArg (gradeProj (realCliffordForm 3 0) 2) heq
  rw [gradeProj_eq_self_of_mem hgrade2, gradeProj_eq_zero_of_mem (by decide) hgrade1] at hp
  exact stdVec_mul_stdVec_ne_zero (p := 3) (q := 0) (by decide : (0 : Fin 3) < 1) hp

end SpatialCurlThreeZero

/-! ### 5. Non-Trivial Smooth Source-Free Electromagnetic Field Witness -/

section SampleSolution

/-- Smooth non-constant electric field `E(x) = (1 + x₂, 0, 0)` on `Fin 4 → ℝ`. -/
def sampleMaxwellE (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![1 + x 2, 0, 0]

/-- Smooth non-constant magnetic field `B(x) = (0, -x₃, 0)` on `Fin 4 → ℝ`. -/
def sampleMaxwellB (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![0, -x 3, 0]

/-- Defining formula for `sampleMaxwellE`. -/
theorem sampleMaxwellE_def (x : Fin 4 → ℝ) :
    sampleMaxwellE x = ![1 + x 2, 0, 0] := by rfl

/-- Defining formula for `sampleMaxwellB`. -/
theorem sampleMaxwellB_def (x : Fin 4 → ℝ) :
    sampleMaxwellB x = ![0, -x 3, 0] := by rfl

/-- `sampleMaxwellE` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_sampleMaxwellE : ContDiff ℝ ⊤ sampleMaxwellE := by
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact contDiff_const.add (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff
  · exact contDiff_const
  · exact contDiff_const

/-- `sampleMaxwellB` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_sampleMaxwellB : ContDiff ℝ ⊤ sampleMaxwellB := by
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact contDiff_const
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff.neg
  · exact contDiff_const

/-- `(sampleMaxwellE, sampleMaxwellB)` satisfies the global source-free Maxwell equations on
`Fin 4 → ℝ`. -/
theorem sampleMaxwell_isMaxwell3D : IsMaxwell3D sampleMaxwellE sampleMaxwellB := by
  rw [isMaxwell3D_iff]
  have hE : Differentiable ℝ sampleMaxwellE := contDiff_sampleMaxwellE.differentiable (by simp)
  have hB : Differentiable ℝ sampleMaxwellB := contDiff_sampleMaxwellB.differentiable (by simp)
  refine ⟨hE, hB, fun x ↦ ?_⟩
  rw [isMaxwell3DAt_iff]
  have hE0 : ∀ (i : Fin 4), fderiv ℝ (fun y ↦ sampleMaxwellE y 0) x (Pi.single i 1) =
      (Pi.single i (1 : ℝ) : Fin 4 → ℝ) 2 := fun i ↦ by
    have hfun : (fun y ↦ sampleMaxwellE y 0) = fun y ↦ (1 : ℝ) + y 2 := rfl
    rw [hfun, fderiv_const_add, fderiv_coord_single]
  have hE1 : ∀ (i : Fin 4), fderiv ℝ (fun y ↦ sampleMaxwellE y 1) x (Pi.single i 1) = 0 :=
    fun _ ↦ by
      have hfun : (fun y ↦ sampleMaxwellE y 1) = fun _ ↦ (0 : ℝ) := rfl
      rw [hfun]
      simp
  have hE2 : ∀ (i : Fin 4), fderiv ℝ (fun y ↦ sampleMaxwellE y 2) x (Pi.single i 1) = 0 :=
    fun _ ↦ by
      have hfun : (fun y ↦ sampleMaxwellE y 2) = fun _ ↦ (0 : ℝ) := rfl
      rw [hfun]
      simp
  have hB0 : ∀ (i : Fin 4), fderiv ℝ (fun y ↦ sampleMaxwellB y 0) x (Pi.single i 1) = 0 :=
    fun _ ↦ by
      have hfun : (fun y ↦ sampleMaxwellB y 0) = fun _ ↦ (0 : ℝ) := rfl
      rw [hfun]
      simp
  have hB1 : ∀ (i : Fin 4), fderiv ℝ (fun y ↦ sampleMaxwellB y 1) x (Pi.single i 1) =
      -(Pi.single i (1 : ℝ) : Fin 4 → ℝ) 3 := fun i ↦ by
    have hfun : (fun y ↦ sampleMaxwellB y 1) = fun y ↦ -y 3 := rfl
    rw [hfun, fderiv_fun_neg, neg_apply, fderiv_coord_single]
  have hB2 : ∀ (i : Fin 4), fderiv ℝ (fun y ↦ sampleMaxwellB y 2) x (Pi.single i 1) = 0 :=
    fun _ ↦ by
      have hfun : (fun y ↦ sampleMaxwellB y 2) = fun _ ↦ (0 : ℝ) := rfl
      rw [hfun]
      simp
  have hsingle : ∀ (a b : Fin 4), (Pi.single a (1 : ℝ) : Fin 4 → ℝ) b = if b = a then 1 else 0 :=
    fun a b ↦ Pi.single_apply a _ b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [spatialDiv3_def, Fin.sum_univ_three]
    simp only [hE0, hE1, hE2, hsingle]
    norm_num
  · ext j
    fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.neg_apply,
          spatialCurl3_apply_zero, spatialCurl3_apply_one, spatialCurl3_apply_two,
          timeDeriv3_def, hE0, hE1, hE2, hB0, hB1, hB2, hsingle]; norm_num)
  · rw [spatialDiv3_def, Fin.sum_univ_three]
    simp only [hB0, hB1, hB2, hsingle]
    norm_num
  · ext j
    fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          spatialCurl3_apply_zero, spatialCurl3_apply_one, spatialCurl3_apply_two,
          timeDeriv3_def, hE0, hE1, hE2, hB0, hB1, hB2, hsingle]; norm_num)

/-- The electromagnetic field strength `emFieldStrength sampleMaxwellE (fun y ↦ -sampleMaxwellB y)`
is monogenic in `Cℓ(3, 1)`. -/
theorem sampleMaxwell_isMonogenic :
    IsMonogenic 3 1 (emFieldStrength sampleMaxwellE (fun y ↦ -sampleMaxwellB y)) :=
  (isMonogenic_emFieldStrength_neg_iff sampleMaxwellE sampleMaxwellB).mpr sampleMaxwell_isMaxwell3D

/-- At the origin `0 : Fin 4 → ℝ`, `emFieldStrength sampleMaxwellE (fun y ↦ -sampleMaxwellB y) 0`
is non-zero (equal to `e₃ e₀`). -/
theorem sampleMaxwell_emFieldStrength_zero_ne_zero :
    emFieldStrength sampleMaxwellE (fun y ↦ -sampleMaxwellB y) 0 ≠ 0 := by
  rw [emFieldStrength_eq_basis_sum]
  simp only [sampleMaxwellE_def, sampleMaxwellB_def, Pi.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, add_zero, neg_zero, zero_smul, neg_smul]
  have hb : basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1))) {0, 3} ≠ 0 :=
    basis_realCliffordForm_ne_zero 3 1 {0, 3}
  simpa using hb

end SampleSolution

end Papers.arxiv_2308_01736

end
