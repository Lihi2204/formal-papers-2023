module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.Basis3D
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinates, Grade Projections, Involutions, and 3D Determinant (`p + q = 3`)

Defines the 8-coordinate basis equivalence `coordsEquiv` and projections `coeff0`..`coeff123`,
grade projections (`scalPart`, `vecPart`, `bivPart`, `pseudoPart`, `vbvPart`), involution formulas,
the vector-bivector square identity `vbvPart_sq`, and the 3D determinant `det3D` (`detCoeff`,
`detNorm`) together with its scalar proof `det3D_eq_algebraMap`.

## Main declarations

* `ofCoeffs`, `coordsEquiv`, `coeff0`..`coeff123`: explicit 8-coordinate parameterization.
* `scalPart`, `vecPart`, `bivPart`, `pseudoPart`, `vbvPart`, `grade_decomp`: grade projections.
* `dotPart`, `wedgeScalar`, `wedgePart`, `vbvPart_sq`: scalar square and wedge part of `ba + cA`.
* `det3D`, `detCoeff`, `detNorm`, `det3D_eq_algebraMap`, `detCoeff_eq`: 3D multivector determinant.

## Source correspondence

Corresponds to Section 2 (`sec:notations`, `logSeriesSection`) of A. Acus and A. Dargys,
`arXiv:2305.09469`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti

/-! ### Coordinate Parameterization (`ofCoeffs`, `coordsEquiv`, `coeff0`..`coeff123`) -/

section Coords3D

variable {p q : ℕ} (hpq : p + q = 3)

/-- Construct a 3D multivector from its 8 real coefficients in the basis
`{1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, I}`. -/
noncomputable def ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    CliffordAlgebra (realCliffordForm p q) :=
  algebraMap ℝ _ a0 + a1 • e1 hpq + a2 • e2 hpq + a3 • e3 hpq +
    a12 • e12 hpq + a13 • e13 hpq + a23 • e23 hpq + a123 • volI hpq

/-- Definitional unfolding of `ofCoeffs`. -/
theorem ofCoeffs_def (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123 =
      algebraMap ℝ _ a0 + a1 • e1 hpq + a2 • e2 hpq + a3 • e3 hpq +
        a12 • e12 hpq + a13 • e13 hpq + a23 • e23 hpq + a123 • volI hpq := (rfl)

private noncomputable def ofFin8 :
    (Fin 8 → ℝ) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) where
  toFun c := ofCoeffs hpq (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
  map_add' x y := by
    simp only [ofCoeffs_def, Pi.add_apply, map_add, add_smul]
    abel
  map_smul' r x := by
    simp only [ofCoeffs_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]

private theorem ofFin8_surjective :
    Function.Surjective (ofFin8 hpq) := by
  have hmul : ∀ (a : Fin 8 → ℝ) (k : Fin 3),
      ofFin8 hpq a * basisVec hpq k ∈ Set.range (ofFin8 hpq) := by
    intro a k
    fin_cases k
    · refine ⟨![sigWeight p q hpq 0 * a 1, a 0, -sigWeight p q hpq 0 * a 4,
          -sigWeight p q hpq 0 * a 5, -a 2, -a 3, sigWeight p q hpq 0 * a 7, a 6], ?_⟩
      dsimp
      have hrhs : ofFin8 hpq ![sigWeight p q hpq 0 * a 1, a 0, -sigWeight p q hpq 0 * a 4,
          -sigWeight p q hpq 0 * a 5, -a 2, -a 3, sigWeight p q hpq 0 * a 7, a 6] =
          (sigWeight p q hpq 0 * a 1) • (1 : CliffordAlgebra (realCliffordForm p q)) +
          a 0 • e1 hpq + (-sigWeight p q hpq 0 * a 4) • e2 hpq +
          (-sigWeight p q hpq 0 * a 5) • e3 hpq + (-a 2) • e12 hpq + (-a 3) • e13 hpq +
          (sigWeight p q hpq 0 * a 7) • e23 hpq + a 6 • volI hpq := by
        simp [ofFin8, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
      rw [hrhs, ← e1_def hpq]
      simp only [ofFin8, LinearMap.coe_mk, AddHom.coe_mk, ofCoeffs_def]
      simp only [add_mul, smul_mul_assoc, e1_sq, e2_mul_e1, e3_mul_e1,
        e12_mul_e1, e13_mul_e1, e23_mul_e1, volI_mul_e1,
        Algebra.algebraMap_eq_smul_one, one_mul, smul_neg, smul_smul]
      module
    · refine ⟨![sigWeight p q hpq 1 * a 2, sigWeight p q hpq 1 * a 4, a 0,
          -sigWeight p q hpq 1 * a 6, a 1, -sigWeight p q hpq 1 * a 7, -a 3, -a 5], ?_⟩
      dsimp
      have hrhs : ofFin8 hpq ![sigWeight p q hpq 1 * a 2, sigWeight p q hpq 1 * a 4, a 0,
          -sigWeight p q hpq 1 * a 6, a 1, -sigWeight p q hpq 1 * a 7, -a 3, -a 5] =
          (sigWeight p q hpq 1 * a 2) • (1 : CliffordAlgebra (realCliffordForm p q)) +
          (sigWeight p q hpq 1 * a 4) • e1 hpq + a 0 • e2 hpq +
          (-sigWeight p q hpq 1 * a 6) • e3 hpq + a 1 • e12 hpq +
          (-sigWeight p q hpq 1 * a 7) • e13 hpq + (-a 3) • e23 hpq + (-a 5) • volI hpq := by
        simp [ofFin8, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
      rw [hrhs, ← e2_def hpq]
      have he12 : e1 hpq * e2 hpq = e12 hpq := (e12_def hpq).symm
      simp only [ofFin8, LinearMap.coe_mk, AddHom.coe_mk, ofCoeffs_def]
      simp only [add_mul, smul_mul_assoc, e2_sq, he12, e3_mul_e2,
        e12_mul_e2, e13_mul_e2, e23_mul_e2, volI_mul_e2,
        Algebra.algebraMap_eq_smul_one, one_mul, smul_neg, smul_smul]
      module
    · refine ⟨![sigWeight p q hpq 2 * a 3, sigWeight p q hpq 2 * a 5,
          sigWeight p q hpq 2 * a 6, a 0, sigWeight p q hpq 2 * a 7, a 1, a 2, a 4], ?_⟩
      dsimp
      have hrhs : ofFin8 hpq ![sigWeight p q hpq 2 * a 3, sigWeight p q hpq 2 * a 5,
          sigWeight p q hpq 2 * a 6, a 0, sigWeight p q hpq 2 * a 7, a 1, a 2, a 4] =
          (sigWeight p q hpq 2 * a 3) • (1 : CliffordAlgebra (realCliffordForm p q)) +
          (sigWeight p q hpq 2 * a 5) • e1 hpq + (sigWeight p q hpq 2 * a 6) • e2 hpq +
          a 0 • e3 hpq + (sigWeight p q hpq 2 * a 7) • e12 hpq + a 1 • e13 hpq +
          a 2 • e23 hpq + a 4 • volI hpq := by
        simp [ofFin8, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
      rw [hrhs, ← e3_def hpq]
      have he13 : e1 hpq * e3 hpq = e13 hpq := (e13_def hpq).symm
      have he23 : e2 hpq * e3 hpq = e23 hpq := (e23_def hpq).symm
      simp only [ofFin8, LinearMap.coe_mk, AddHom.coe_mk, ofCoeffs_def]
      simp only [add_mul, smul_mul_assoc, e3_sq, he13, he23,
        e12_mul_e3, e13_mul_e3, e23_mul_e3, volI_mul_e3,
        Algebra.algebraMap_eq_smul_one, one_mul, smul_smul]
      module
  let S : Subalgebra ℝ (CliffordAlgebra (realCliffordForm p q)) :=
    { carrier := {x | ∀ y ∈ Set.range (ofFin8 hpq), y * x ∈ Set.range (ofFin8 hpq)}
      mul_mem' := by
        intro x z hx hz y hy
        rw [← mul_assoc]
        exact hz _ (hx y hy)
      one_mem' := fun y hy ↦ by simpa only [mul_one] using hy
      add_mem' := by
        intro x z hx hz y hy
        rw [mul_add]
        obtain ⟨a, ha⟩ := hx y hy
        obtain ⟨b, hb⟩ := hz y hy
        exact ⟨a + b, by rw [map_add, ha, hb]⟩
      zero_mem' := fun _ _ ↦ ⟨0, by simp⟩
      algebraMap_mem' := by
        intro r y ⟨a, ha⟩
        refine ⟨r • a, ?_⟩
        rw [map_smul, ha, Algebra.smul_def, Algebra.commutes] }
  have hS : S = ⊤ := by
    rw [eq_top_iff]
    suffices ∀ x, x ∈ S from fun x _ ↦ this x
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r => exact S.algebraMap_mem r
    | ι v =>
        have hv : v = ∑ k : Fin 3,
            v (Fin.cast hpq.symm k) • Pi.single (Fin.cast hpq.symm k) 1 := by
          ext i
          obtain ⟨k, rfl⟩ : ∃ k : Fin 3, Fin.cast hpq.symm k = i :=
            ⟨Fin.cast hpq i, Fin.ext rfl⟩
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum]
        refine S.sum_mem fun k _ ↦ ?_
        rw [map_smul, Algebra.smul_def]
        refine S.mul_mem (S.algebraMap_mem _) ?_
        rintro _ ⟨a, rfl⟩
        rw [← basisVec_def hpq k]
        exact hmul a k
    | add x y hx hy => exact S.add_mem hx hy
    | mul x y hx hy => exact S.mul_mem hx hy
  intro x
  have hx : x ∈ S := hS ▸ Algebra.mem_top
  have h1 : (1 : CliffordAlgebra (realCliffordForm p q)) ∈ Set.range (ofFin8 hpq) :=
    ⟨![1, 0, 0, 0, 0, 0, 0, 0], by simp [ofFin8, ofCoeffs_def]⟩
  exact Set.mem_range.mp (by simpa only [one_mul] using hx 1 h1)

private theorem ofFin8_bijective : Function.Bijective (ofFin8 hpq) := by
  have hfin : Module.finrank ℝ (Fin 8 → ℝ) =
      Module.finrank ℝ (CliffordAlgebra (realCliffordForm p q)) := by
    rw [Module.finrank_fin_fun, finrank_cliffordAlgebra_realCliffordForm, hpq]
    norm_num
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2
    (ofFin8_surjective hpq), ofFin8_surjective hpq⟩

/-- Linear equivalence between `Fin 8 → ℝ` and `Cl(p, q)` (`p + q = 3`). -/
noncomputable def coordsEquiv :
    (Fin 8 → ℝ) ≃ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) :=
  LinearEquiv.ofBijective (ofFin8 hpq) (ofFin8_bijective hpq)

@[simp]
theorem coordsEquiv_apply (c : Fin 8 → ℝ) :
    coordsEquiv hpq c = ofCoeffs hpq (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) := (rfl)

/-- Scalar coordinate `a₀`. -/
noncomputable def coeff0 : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0).comp (coordsEquiv hpq).symm.toLinearMap

/-- Vector `e₁`-coordinate `a₁`. -/
noncomputable def coeff1 : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 1).comp (coordsEquiv hpq).symm.toLinearMap

/-- Vector `e₂`-coordinate `a₂`. -/
noncomputable def coeff2 : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 2).comp (coordsEquiv hpq).symm.toLinearMap

/-- Vector `e₃`-coordinate `a₃`. -/
noncomputable def coeff3 : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 3).comp (coordsEquiv hpq).symm.toLinearMap

/-- Bivector `e₁₂`-coordinate `a₁₂`. -/
noncomputable def coeff12 : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 4).comp (coordsEquiv hpq).symm.toLinearMap

/-- Bivector `e₁₃`-coordinate `a₁₃`. -/
noncomputable def coeff13 : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 5).comp (coordsEquiv hpq).symm.toLinearMap

/-- Bivector `e₂₃`-coordinate `a₂₃`. -/
noncomputable def coeff23 : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 6).comp (coordsEquiv hpq).symm.toLinearMap

/-- Pseudoscalar `I`-coordinate `a₁₂₃`. -/
noncomputable def coeff123 : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (LinearMap.proj 7).comp (coordsEquiv hpq).symm.toLinearMap

private theorem coordsEquiv_symm_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    (coordsEquiv hpq).symm (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) =
      ![a0, a1, a2, a3, a12, a13, a23, a123] := by
  apply (coordsEquiv hpq).injective
  simp

@[simp] theorem coeff0_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff0 hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) = a0 := by
  simp [coeff0, coordsEquiv_symm_ofCoeffs]

@[simp] theorem coeff1_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff1 hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) = a1 := by
  simp [coeff1, coordsEquiv_symm_ofCoeffs]

@[simp] theorem coeff2_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff2 hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) = a2 := by
  simp [coeff2, coordsEquiv_symm_ofCoeffs]

@[simp] theorem coeff3_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff3 hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) = a3 := by
  simp [coeff3, coordsEquiv_symm_ofCoeffs]

@[simp] theorem coeff12_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff12 hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) = a12 := by
  simp [coeff12, coordsEquiv_symm_ofCoeffs]

@[simp] theorem coeff13_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff13 hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) = a13 := by
  simp [coeff13, coordsEquiv_symm_ofCoeffs]

@[simp] theorem coeff23_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff23 hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) = a23 := by
  simp [coeff23, coordsEquiv_symm_ofCoeffs]

@[simp] theorem coeff123_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff123 hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) = a123 := by
  simp [coeff123, coordsEquiv_symm_ofCoeffs]

/-- Every 3D multivector expands uniquely in `{1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, I}`. -/
theorem eq_ofCoeffs_coeffs (x : CliffordAlgebra (realCliffordForm p q)) :
    x = ofCoeffs hpq (coeff0 hpq x) (coeff1 hpq x) (coeff2 hpq x) (coeff3 hpq x)
      (coeff12 hpq x) (coeff13 hpq x) (coeff23 hpq x) (coeff123 hpq x) := by
  have h := (coordsEquiv hpq).apply_symm_apply x
  rw [coordsEquiv_apply] at h
  exact h.symm

/-- Equality of 3D multivectors is equivalent to equality of all 8 basis coefficients. -/
theorem ext_coeffs {x y : CliffordAlgebra (realCliffordForm p q)}
    (h0 : coeff0 hpq x = coeff0 hpq y) (h1 : coeff1 hpq x = coeff1 hpq y)
    (h2 : coeff2 hpq x = coeff2 hpq y) (h3 : coeff3 hpq x = coeff3 hpq y)
    (h12 : coeff12 hpq x = coeff12 hpq y) (h13 : coeff13 hpq x = coeff13 hpq y)
    (h23 : coeff23 hpq x = coeff23 hpq y) (h123 : coeff123 hpq x = coeff123 hpq y) :
    x = y := by
  rw [eq_ofCoeffs_coeffs hpq x, eq_ofCoeffs_coeffs hpq y,
    h0, h1, h2, h3, h12, h13, h23, h123]

@[simp]
theorem ofCoeffs_inj {a0 a1 a2 a3 a12 a13 a23 a123 b0 b1 b2 b3 b12 b13 b23 b123 : ℝ} :
    ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123 =
      ofCoeffs hpq b0 b1 b2 b3 b12 b13 b23 b123 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧
        a12 = b12 ∧ a13 = b13 ∧ a23 = b23 ∧ a123 = b123 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (coeff0 hpq) h
    · simpa using congrArg (coeff1 hpq) h
    · simpa using congrArg (coeff2 hpq) h
    · simpa using congrArg (coeff3 hpq) h
    · simpa using congrArg (coeff12 hpq) h
    · simpa using congrArg (coeff13 hpq) h
    · simpa using congrArg (coeff23 hpq) h
    · simpa using congrArg (coeff123 hpq) h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

end Coords3D

/-! ### Grade Projections, Involutions, `Det`, Dot & Wedge Parts -/

section GradesAndDet

variable {p q : ℕ} (hpq : p + q = 3)

/-- Grade-0 (scalar) projection `⟨A⟩₀ = a₀`. -/
noncomputable def scalPart :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) :=
  (Algebra.linearMap ℝ _).comp (coeff0 hpq)

/-- Grade-1 (vector) projection `⟨A⟩₁ = a₁ e₁ + a₂ e₂ + a₃ e₃`. -/
noncomputable def vecPart :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) where
  toFun x := coeff1 hpq x • e1 hpq + coeff2 hpq x • e2 hpq + coeff3 hpq x • e3 hpq
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [mul_smul]

/-- Grade-2 (bivector) projection `⟨A⟩₂ = a₁₂ e₁₂ + a₁₃ e₁₃ + a₂₃ e₂₃`. -/
noncomputable def bivPart :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) where
  toFun x := coeff12 hpq x • e12 hpq + coeff13 hpq x • e13 hpq + coeff23 hpq x • e23 hpq
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [mul_smul]

/-- Grade-3 (pseudoscalar) projection `⟨A⟩₃ = a₁₂₃ I`. -/
noncomputable def pseudoPart :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) where
  toFun x := coeff123 hpq x • volI hpq
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [mul_smul]

/-- Vector-plus-bivector projection `A_{1,2} = ⟨A⟩₁ + ⟨A⟩₂`. -/
noncomputable def vbvPart :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) :=
  vecPart hpq + bivPart hpq

/-- Evaluation of `scalPart` on a multivector. -/
theorem scalPart_apply (x : CliffordAlgebra (realCliffordForm p q)) :
    scalPart hpq x = algebraMap ℝ _ (coeff0 hpq x) := (rfl)

/-- Evaluation of `vecPart` on a multivector. -/
theorem vecPart_apply (x : CliffordAlgebra (realCliffordForm p q)) :
    vecPart hpq x = coeff1 hpq x • e1 hpq + coeff2 hpq x • e2 hpq + coeff3 hpq x • e3 hpq := (rfl)

/-- Evaluation of `bivPart` on a multivector. -/
theorem bivPart_apply (x : CliffordAlgebra (realCliffordForm p q)) :
    bivPart hpq x =
      coeff12 hpq x • e12 hpq + coeff13 hpq x • e13 hpq + coeff23 hpq x • e23 hpq := (rfl)

/-- Evaluation of `pseudoPart` on a multivector. -/
theorem pseudoPart_apply (x : CliffordAlgebra (realCliffordForm p q)) :
    pseudoPart hpq x = coeff123 hpq x • volI hpq := (rfl)

/-- Evaluation of `vbvPart` on a multivector. -/
theorem vbvPart_apply (x : CliffordAlgebra (realCliffordForm p q)) :
    vbvPart hpq x = vecPart hpq x + bivPart hpq x := (rfl)

/-- Grade decomposition `A = ⟨A⟩₀ + ⟨A⟩₁ + ⟨A⟩₂ + ⟨A⟩₃`. -/
theorem grade_decomp (x : CliffordAlgebra (realCliffordForm p q)) :
    x = scalPart hpq x + vecPart hpq x + bivPart hpq x + pseudoPart hpq x := by
  conv_lhs => rw [eq_ofCoeffs_coeffs hpq x]
  simp only [ofCoeffs_def, scalPart_apply, vecPart_apply, bivPart_apply, pseudoPart_apply]
  abel

@[simp]
theorem vbvPart_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    vbvPart hpq (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) =
      a1 • e1 hpq + a2 • e2 hpq + a3 • e3 hpq +
        (a12 • e12 hpq + a13 • e13 hpq + a23 • e23 hpq) := by
  simp [vbvPart_apply, vecPart_apply, bivPart_apply]

@[simp]
theorem reverse_e1 : reverse (e1 hpq) = e1 hpq := by simp [e1_def, basisVec_def]
@[simp]
theorem reverse_e2 : reverse (e2 hpq) = e2 hpq := by simp [e2_def, basisVec_def]
@[simp]
theorem reverse_e3 : reverse (e3 hpq) = e3 hpq := by simp [e3_def, basisVec_def]

@[simp]
theorem reverse_e12 : reverse (e12 hpq) = -(e12 hpq) := by
  conv_lhs => rw [e12_def]
  rw [reverse.map_mul, reverse_e2, reverse_e1, e2_mul_e1]

@[simp]
theorem reverse_e13 : reverse (e13 hpq) = -(e13 hpq) := by
  conv_lhs => rw [e13_def]
  rw [reverse.map_mul, reverse_e3, reverse_e1, e3_mul_e1]

@[simp]
theorem reverse_e23 : reverse (e23 hpq) = -(e23 hpq) := by
  conv_lhs => rw [e23_def]
  rw [reverse.map_mul, reverse_e3, reverse_e2, e3_mul_e2]

@[simp]
theorem reverse_volI : reverse (volI hpq) = -(volI hpq) := by
  conv_lhs => rw [volI_def]
  rw [reverse.map_mul, reverse.map_mul, reverse_e3, reverse_e2, reverse_e1,
    ← mul_assoc, e3_mul_e2, neg_mul, e23_mul_e1]

@[simp]
theorem involute_e1 : involute (e1 hpq) = -(e1 hpq) := by simp [e1_def, basisVec_def]
@[simp]
theorem involute_e2 : involute (e2 hpq) = -(e2 hpq) := by simp [e2_def, basisVec_def]
@[simp]
theorem involute_e3 : involute (e3 hpq) = -(e3 hpq) := by simp [e3_def, basisVec_def]

@[simp]
theorem involute_e12 : involute (e12 hpq) = e12 hpq := by
  rw [e12_def, map_mul, involute_e1, involute_e2, neg_mul_neg]

@[simp]
theorem involute_e13 : involute (e13 hpq) = e13 hpq := by
  rw [e13_def, map_mul, involute_e1, involute_e3, neg_mul_neg]

@[simp]
theorem involute_e23 : involute (e23 hpq) = e23 hpq := by
  rw [e23_def, map_mul, involute_e2, involute_e3, neg_mul_neg]

@[simp]
theorem involute_volI : involute (volI hpq) = -(volI hpq) := by
  rw [volI_def, map_mul, map_mul, involute_e1, involute_e2, involute_e3]
  noncomm_ring

@[simp]
theorem reverse_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    reverse (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) =
      ofCoeffs hpq a0 a1 a2 a3 (-a12) (-a13) (-a23) (-a123) := by
  simp [ofCoeffs_def, reverse.commutes]

@[simp]
theorem involute_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    involute (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) =
      ofCoeffs hpq a0 (-a1) (-a2) (-a3) a12 a13 a23 (-a123) := by
  simp [ofCoeffs_def, AlgHom.commutes]

@[simp]
theorem star_ofCoeffs (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    star (ofCoeffs hpq a0 a1 a2 a3 a12 a13 a23 a123) =
      ofCoeffs hpq a0 (-a1) (-a2) (-a3) (-a12) (-a13) (-a23) a123 := by
  rw [CliffordAlgebra.star_def, involute_ofCoeffs, reverse_ofCoeffs]
  simp

/-- Scalar `dotPart B = a₁² w₀ + a₂² w₁ + a₃² w₂ - a₁₂² w₀w₁ - a₁₃² w₀w₂ - a₂₃² w₁w₂`,
matching `ba · ba + cA · cA`. -/
noncomputable def dotPart (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  coeff0 hpq (vbvPart hpq x * vbvPart hpq x)

/-- Grade-3 wedge scalar `a₁ a₂₃ - a₂ a₁₃ + a₃ a₁₂` (such that `ba ∧ cA = wedgeScalar • I`). -/
noncomputable def wedgeScalar (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  coeff1 hpq x * coeff23 hpq x - coeff2 hpq x * coeff13 hpq x + coeff3 hpq x * coeff12 hpq x

/-- Vector-bivector wedge product `ba ∧ cA = (a₁ a₂₃ - a₂ a₁₃ + a₃ a₁₂) I`. -/
noncomputable def wedgePart (x : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  wedgeScalar hpq x • volI hpq

/-- Definitional unfolding of `dotPart`. -/
theorem dotPart_def (x : CliffordAlgebra (realCliffordForm p q)) :
    dotPart hpq x = coeff0 hpq (vbvPart hpq x * vbvPart hpq x) := (rfl)

/-- Definitional unfolding of `wedgeScalar`. -/
theorem wedgeScalar_def (x : CliffordAlgebra (realCliffordForm p q)) :
    wedgeScalar hpq x =
      coeff1 hpq x * coeff23 hpq x - coeff2 hpq x * coeff13 hpq x +
        coeff3 hpq x * coeff12 hpq x := (rfl)

/-- Definitional unfolding of `wedgePart`. -/
theorem wedgePart_def (x : CliffordAlgebra (realCliffordForm p q)) :
    wedgePart hpq x = wedgeScalar hpq x • volI hpq := (rfl)

private theorem vbvPart_sq_aux (x : CliffordAlgebra (realCliffordForm p q)) :
    vbvPart hpq x * vbvPart hpq x =
      ofCoeffs hpq
        (sigWeight p q hpq 0 * coeff1 hpq x ^ 2 +
         sigWeight p q hpq 1 * coeff2 hpq x ^ 2 +
         sigWeight p q hpq 2 * coeff3 hpq x ^ 2 -
         sigWeight p q hpq 0 * sigWeight p q hpq 1 * coeff12 hpq x ^ 2 -
         sigWeight p q hpq 0 * sigWeight p q hpq 2 * coeff13 hpq x ^ 2 -
         sigWeight p q hpq 1 * sigWeight p q hpq 2 * coeff23 hpq x ^ 2)
        0 0 0 0 0 0 (2 * wedgeScalar hpq x) := by
  have hx : vbvPart hpq x = ofCoeffs hpq 0 (coeff1 hpq x) (coeff2 hpq x) (coeff3 hpq x)
      (coeff12 hpq x) (coeff13 hpq x) (coeff23 hpq x) 0 := by
    simp [ofCoeffs_def, vbvPart_apply, vecPart_apply, bivPart_apply]; abel
  rw [hx]
  have he12 : e1 hpq * e2 hpq = e12 hpq := (e12_def hpq).symm
  have he13 : e1 hpq * e3 hpq = e13 hpq := (e13_def hpq).symm
  have he23 : e2 hpq * e3 hpq = e23 hpq := (e23_def hpq).symm
  simp only [ofCoeffs_def, wedgeScalar]
  simp only [map_zero, zero_add, zero_smul, add_zero]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  simp only [e1_sq, e2_sq, e3_sq, e12_sq, e13_sq, e23_sq,
    he12, he13, he23, e2_mul_e1, e3_mul_e1, e3_mul_e2,
    e1_mul_e12, e1_mul_e13, e1_mul_e23, e2_mul_e12, e2_mul_e13, e2_mul_e23,
    e3_mul_e12, e3_mul_e13, e3_mul_e23, e12_mul_e1, e12_mul_e2, e12_mul_e3,
    e13_mul_e1, e13_mul_e2, e13_mul_e3, e23_mul_e1, e23_mul_e2, e23_mul_e3,
    e12_mul_e13, e13_mul_e12, e12_mul_e23, e23_mul_e12, e13_mul_e23, e23_mul_e13,
    Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul, sq]
  module

/-- Explicit coordinate formula for `dotPart`. -/
theorem dotPart_eq (x : CliffordAlgebra (realCliffordForm p q)) :
    dotPart hpq x =
      sigWeight p q hpq 0 * coeff1 hpq x ^ 2 +
      sigWeight p q hpq 1 * coeff2 hpq x ^ 2 +
      sigWeight p q hpq 2 * coeff3 hpq x ^ 2 -
      sigWeight p q hpq 0 * sigWeight p q hpq 1 * coeff12 hpq x ^ 2 -
      sigWeight p q hpq 0 * sigWeight p q hpq 2 * coeff13 hpq x ^ 2 -
      sigWeight p q hpq 1 * sigWeight p q hpq 2 * coeff23 hpq x ^ 2 := by
  rw [dotPart_def, vbvPart_sq_aux, coeff0_ofCoeffs]

/-- Fundamental identity `(ba + cA)^2 = algebraMap ℝ _ (dotPart A) + 2 • (ba ∧ cA)`
valid in every 3D real Clifford algebra (`p + q = 3`). -/
theorem vbvPart_sq (x : CliffordAlgebra (realCliffordForm p q)) :
    vbvPart hpq x * vbvPart hpq x =
      algebraMap ℝ _ (dotPart hpq x) + (2 : ℝ) • wedgePart hpq x := by
  rw [dotPart_eq, wedgePart_def, vbvPart_sq_aux, ofCoeffs_def]
  simp only [zero_smul, add_zero, smul_smul]

/-- 3D multivector determinant `Det(B) = B * reverse B * involute B * star B` (Section 2.2). -/
noncomputable def det3D (B : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  B * reverse B * involute B * star B

/-- Scalar coefficient of `Det(B)`. -/
noncomputable def detCoeff (B : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  coeff0 hpq (det3D B)

/-- 3D determinant (semi-)norm `|B| = |Det(B)|^(1/4)` (Section 2.2). -/
noncomputable def detNorm (B : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  |detCoeff hpq B| ^ ((1 : ℝ) / 4)

/-- Definitional unfolding of `det3D`. -/
theorem det3D_def (B : CliffordAlgebra (realCliffordForm p q)) :
    det3D B = B * reverse B * involute B * star B := (rfl)

/-- Definitional unfolding of `detCoeff`. -/
theorem detCoeff_def (B : CliffordAlgebra (realCliffordForm p q)) :
    detCoeff hpq B = coeff0 hpq (det3D B) := (rfl)

/-- Definitional unfolding of `detNorm`. -/
theorem detNorm_def (B : CliffordAlgebra (realCliffordForm p q)) :
    detNorm hpq B = |detCoeff hpq B| ^ ((1 : ℝ) / 4) := (rfl)

/-- The determinant semi-norm `detNorm` is everywhere non-negative. -/
theorem detNorm_nonneg (B : CliffordAlgebra (realCliffordForm p q)) :
    0 ≤ detNorm hpq B := by
  rw [detNorm_def]
  positivity

private theorem det3D_eq_formula (B : CliffordAlgebra (realCliffordForm p q)) :
    det3D B = algebraMap ℝ _
      ((coeff0 hpq B ^ 2 + coeff123 hpq B ^ 2 *
          (-(sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2)) -
          dotPart hpq B) ^ 2 -
       (2 * coeff0 hpq B * coeff123 hpq B - 2 * wedgeScalar hpq B) ^ 2 *
          (-(sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2))) := by
  let a0 := coeff0 hpq B
  let a123 := coeff123 hpq B
  let I := volI hpq
  let wI := -(sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2)
  let s0 := a0 ^ 2 + a123 ^ 2 * wI - dotPart hpq B
  let sI := 2 * a0 * a123 - 2 * wedgeScalar hpq B
  have hB : B = (algebraMap ℝ _ a0 + a123 • I) + vbvPart hpq B := by
    conv_lhs => rw [grade_decomp hpq B]
    simp only [a0, a123, I, scalPart_apply, pseudoPart_apply, vbvPart_apply]
    abel
  have hrevB : reverse B = (algebraMap ℝ _ a0 - a123 • I) + (vecPart hpq B - bivPart hpq B) := by
    conv_lhs => rw [eq_ofCoeffs_coeffs hpq B, reverse_ofCoeffs]
    simp only [ofCoeffs_def, a0, a123, I, vecPart_apply, bivPart_apply, neg_smul]
    abel
  have hinvB : involute B = (algebraMap ℝ _ a0 - a123 • I) - (vecPart hpq B - bivPart hpq B) := by
    conv_lhs => rw [eq_ofCoeffs_coeffs hpq B, involute_ofCoeffs]
    simp only [ofCoeffs_def, a0, a123, I, vecPart_apply, bivPart_apply, neg_smul]
    abel
  have hstarB : star B = (algebraMap ℝ _ a0 + a123 • I) - vbvPart hpq B := by
    conv_lhs => rw [eq_ofCoeffs_coeffs hpq B, star_ofCoeffs]
    simp only [ofCoeffs_def, a0, a123, I, vbvPart_apply, vecPart_apply, bivPart_apply, neg_smul]
    abel
  have hV'sq : (vecPart hpq B - bivPart hpq B) * (vecPart hpq B - bivPart hpq B) =
      algebraMap ℝ _ (dotPart hpq B) - (2 * wedgeScalar hpq B) • I := by
    have h1 : vecPart hpq B - bivPart hpq B = vbvPart hpq (reverse B) := by
      conv_rhs => rw [eq_ofCoeffs_coeffs hpq B, reverse_ofCoeffs]
      simp only [vecPart_apply, bivPart_apply, vbvPart_apply, coeff1_ofCoeffs, coeff2_ofCoeffs,
        coeff3_ofCoeffs, coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, neg_smul]
      abel
    rw [h1, vbvPart_sq hpq (reverse B)]
    have hd : dotPart hpq (reverse B) = dotPart hpq B := by
      rw [dotPart_eq, dotPart_eq]
      conv_lhs => rw [eq_ofCoeffs_coeffs hpq B, reverse_ofCoeffs]
      simp
    have hw : wedgeScalar hpq (reverse B) = -wedgeScalar hpq B := by
      conv_lhs => rw [eq_ofCoeffs_coeffs hpq B, reverse_ofCoeffs]
      simp [wedgeScalar]; ring
    rw [hd, wedgePart_def, hw]
    simp only [I, neg_smul, smul_neg, two_smul, sub_eq_add_neg]
    module
  have hVsq : vbvPart hpq B * vbvPart hpq B =
      algebraMap ℝ _ (dotPart hpq B) + (2 * wedgeScalar hpq B) • I := by
    simpa [wedgePart_def, smul_smul, I] using vbvPart_sq hpq B
  have hc1 := commute_volI hpq (vbvPart hpq B)
  have hc2 := commute_volI hpq (vecPart hpq B - bivPart hpq B)
  have hc3 := commute_volI hpq (star B)
  have hIsq : I * I = algebraMap ℝ _ wI := volI_sq hpq
  have sq_diff : ∀ {x y : CliffordAlgebra (realCliffordForm p q)}, Commute x y →
      (x + y) * (x - y) = x * x - y * y := fun h ↦ by
    rw [mul_sub, add_mul, add_mul, h.eq]; abel
  have hri : reverse B * involute B = algebraMap ℝ _ s0 - sI • I := by
    rw [hrevB, hinvB]
    have hcomm : Commute (algebraMap ℝ _ a0 - a123 • I) (vecPart hpq B - bivPart hpq B) :=
      (show Commute (algebraMap ℝ _ a0) _ from Algebra.commutes a0 _).sub_left
        (hc2.smul_left a123)
    calc ((algebraMap ℝ _ a0 - a123 • I) + (vecPart hpq B - bivPart hpq B)) *
          ((algebraMap ℝ _ a0 - a123 • I) - (vecPart hpq B - bivPart hpq B))
        = (algebraMap ℝ _ a0 - a123 • I) * (algebraMap ℝ _ a0 - a123 • I) -
            (vecPart hpq B - bivPart hpq B) * (vecPart hpq B - bivPart hpq B) :=
          sq_diff hcomm
      _ = (algebraMap ℝ _ (a0 ^ 2 + a123 ^ 2 * wI) - (2 * a0 * a123) • I) -
            (algebraMap ℝ _ (dotPart hpq B) - (2 * wedgeScalar hpq B) • I) := by
          rw [hV'sq]
          have hsq : (algebraMap ℝ _ a0 - a123 • I) * (algebraMap ℝ _ a0 - a123 • I) =
              algebraMap ℝ _ (a0 ^ 2 + a123 ^ 2 * wI) - (2 * a0 * a123) • I := by
            simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hIsq,
              Algebra.algebraMap_eq_smul_one, one_mul, mul_one, sq]
            module
          rw [hsq]
      _ = algebraMap ℝ _ s0 - sI • I := by
          simp only [s0, sI, Algebra.algebraMap_eq_smul_one]; module
  have hbs : B * star B = algebraMap ℝ _ s0 + sI • I := by
    rw [hstarB]
    have hcomm : Commute (algebraMap ℝ _ a0 + a123 • I) (vbvPart hpq B) :=
      (show Commute (algebraMap ℝ _ a0) _ from Algebra.commutes a0 _).add_left
        (hc1.smul_left a123)
    calc B * ((algebraMap ℝ _ a0 + a123 • I) - vbvPart hpq B)
        = ((algebraMap ℝ _ a0 + a123 • I) + vbvPart hpq B) *
            ((algebraMap ℝ _ a0 + a123 • I) - vbvPart hpq B) := by
          rw [← hB]
      _ = (algebraMap ℝ _ a0 + a123 • I) * (algebraMap ℝ _ a0 + a123 • I) -
            vbvPart hpq B * vbvPart hpq B :=
          sq_diff hcomm
      _ = (algebraMap ℝ _ (a0 ^ 2 + a123 ^ 2 * wI) + (2 * a0 * a123) • I) -
            (algebraMap ℝ _ (dotPart hpq B) + (2 * wedgeScalar hpq B) • I) := by
          rw [hVsq]
          have hsq : (algebraMap ℝ _ a0 + a123 • I) * (algebraMap ℝ _ a0 + a123 • I) =
              algebraMap ℝ _ (a0 ^ 2 + a123 ^ 2 * wI) + (2 * a0 * a123) • I := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hIsq,
              Algebra.algebraMap_eq_smul_one, one_mul, mul_one, sq]
            module
          rw [hsq]
      _ = algebraMap ℝ _ s0 + sI • I := by
          simp only [s0, sI, Algebra.algebraMap_eq_smul_one]; module
  have hri_comm : Commute (reverse B * involute B) (star B) := by
    rw [hri]
    exact (show Commute (algebraMap ℝ _ s0) (star B) from Algebra.commutes s0 (star B)).sub_left
      (hc3.smul_left sI)
  calc det3D B = B * (reverse B * involute B) * star B := by rw [det3D_def]; noncomm_ring
    _ = (B * star B) * (reverse B * involute B) := by rw [mul_assoc, hri_comm.eq, ← mul_assoc]
    _ = (algebraMap ℝ _ s0 + sI • I) * (algebraMap ℝ _ s0 - sI • I) := by rw [hbs, hri]
    _ = algebraMap ℝ _ s0 * algebraMap ℝ _ s0 - (sI • I) * (sI • I) := by
        rw [mul_sub, add_mul, add_mul, Algebra.commutes s0 (sI • I)]
        abel
    _ = algebraMap ℝ _ (s0 ^ 2 - sI ^ 2 * wI) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, hIsq, Algebra.smul_def,
          ← map_mul, ← map_mul, ← map_sub]
        congr 1; ring

private theorem coeff0_algebraMap (r : ℝ) :
    coeff0 hpq (algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) r) = r := by
  have ha : algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) r =
      ofCoeffs hpq r 0 0 0 0 0 0 0 := by simp [ofCoeffs_def]
  rw [ha, coeff0_ofCoeffs]

/-- The 3D determinant `Det(B)` is always a real scalar. -/
theorem det3D_eq_algebraMap (B : CliffordAlgebra (realCliffordForm p q)) :
    det3D B = algebraMap ℝ _ (detCoeff hpq B) := by
  rw [detCoeff_def, det3D_eq_formula hpq B, coeff0_algebraMap]

/-- Explicit closed formula for `detCoeff B` in any 3D real Clifford algebra (`p + q = 3`). -/
theorem detCoeff_eq (B : CliffordAlgebra (realCliffordForm p q)) :
    let wI := -(sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2)
    let s0 := coeff0 hpq B ^ 2 + coeff123 hpq B ^ 2 * wI - dotPart hpq B
    let sI := 2 * coeff0 hpq B * coeff123 hpq B - 2 * wedgeScalar hpq B
    detCoeff hpq B = s0 ^ 2 - sI ^ 2 * wI := by
  rw [detCoeff_def, det3D_eq_formula hpq B, coeff0_algebraMap]

end GradesAndDet

end Papers.arxiv_2305_09469

end
