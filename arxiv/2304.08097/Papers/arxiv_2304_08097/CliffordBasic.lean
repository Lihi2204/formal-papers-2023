module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The Real Clifford Algebra $Cl_3(\mathbb{R})$ and Its $\gamma$-Deformed Generators

This module formalizes the Clifford algebra foundations in Section 2 of Arindam Chakraborty,
*Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba Hamiltonian :
Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`).

## Main declarations

- `pauliMat`: standard Pauli matrices $\sigma_1, \sigma_2, \sigma_3$ via `TauCeti.pauli`.
- `Q3`, `Cl3`, `cl3Vec`: the real Clifford algebra $Cl_3(\mathbb{R})$ and its generators
  $e_1, e_2, e_3$ satisfying $e_i^2 = 1$ and $e_i e_j = -e_j e_i$.
- `cl3EquivExterior`: linear isomorphism
  $Cl_3(\mathbb{R}) \simeqₗ[\mathbb{R}] \bigwedge \mathbb{R}^3$.
- `cl3ToMatrix`: canonical $\mathbb{R}$-algebra isomorphism
  $Cl_3(\mathbb{R}) \simeqₐ[\mathbb{R}] M_2(\mathbb{C})$.
- `cl3_evenOdd_isCompl`, `cl3EvenEquivQuaternion`, `not_comm_cl3Even`: even/odd decomposition
  $Cl_3 = Cl_3^+ \oplus Cl_3^-$ and quaternion isomorphism
  $Cl_3^+(\mathbb{R}) \simeqₐ[\mathbb{R}] \mathbb{H}$.
- `omega`, `eGamma`, `e12Gamma`, `e23Gamma`, `e31Gamma`, `e123Gamma`, `gammaSimilarity`,
  `cl3ToMatrixGamma`: $\gamma$-deformed non-Hermitian $Cl_3(\mathbb{R})$ generators for
  $|\gamma| < 1$ and the induced $\mathbb{R}$-algebra isomorphism
  $Cl_3(\mathbb{R}) \simeqₐ[\mathbb{R}] M_2(\mathbb{C})$.

## Source correspondence

- `main.tex` (`arXiv:2304.08097v1`), Section 2
  (`\label{sectionbiortho}`, lines 152–179): Definition 2 and the $\gamma$-deformed generators
  in equation (2).

## Formalization Notes

- None in this module; see `BiorthogonalSystem.lean` and `README.md#formalization-notes` for
  Section 2 bi-orthogonal transformation notes.
-/

public section

open Matrix Complex
open scoped ComplexConjugate

namespace Papers.arxiv_2304_08097

/-! ### Standard Pauli matrices -/

/-- Standard basis vector of `ℝ³` along coordinate `i : Fin 3`. -/
noncomputable def stdBasis3 (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The `i`-th standard Pauli matrix (`i = 0, 1, 2` corresponding to `σ₁, σ₂, σ₃`), defined via
the canonical `TauCeti.pauli` map. -/
noncomputable def pauliMat (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (stdBasis3 i)

lemma stdBasis3_apply (i j : Fin 3) : stdBasis3 i j = if j = i then 1 else 0 := by
  simp [stdBasis3, Pi.single_apply]

lemma pauliMat_zero : pauliMat 0 = Matrix.of (fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, stdBasis3, TauCeti.pauli_apply]

lemma pauliMat_one : pauliMat 1 = Matrix.of (fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 0 | 0, 1 => -I | 1, 0 => I | 1, 1 => 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, stdBasis3, TauCeti.pauli_apply]

lemma pauliMat_two : pauliMat 2 = Matrix.of (fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, stdBasis3, TauCeti.pauli_apply]

/-- Standard Pauli matrices are Hermitian. -/
theorem isHermitian_pauliMat (i : Fin 3) : (pauliMat i).IsHermitian :=
  TauCeti.isHermitian_pauli (stdBasis3 i)

/-- Every standard Pauli matrix squares to the identity. -/
@[simp]
theorem pauliMat_mul_self (i : Fin 3) : pauliMat i * pauliMat i = 1 := by
  rw [pauliMat, TauCeti.pauli_mul_self]
  have h : stdBasis3 i ⬝ᵥ stdBasis3 i = 1 := by
    fin_cases i <;> simp [stdBasis3, dotProduct, Fin.sum_univ_three]
  simp [h]

/-- Distinct standard Pauli matrices anticommute. -/
theorem pauliMat_anticomm {i j : Fin 3} (hij : i ≠ j) :
    pauliMat i * pauliMat j = -(pauliMat j * pauliMat i) := by
  rw [pauliMat, pauliMat, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli]
  have hd1 : stdBasis3 i ⬝ᵥ stdBasis3 j = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [stdBasis3, dotProduct, Fin.sum_univ_three]
  have hd2 : stdBasis3 j ⬝ᵥ stdBasis3 i = 0 := by rw [dotProduct_comm, hd1]
  rw [hd1, hd2]
  simp only [Complex.ofReal_zero, zero_smul, zero_add]
  rw [← cross_anticomm (stdBasis3 j) (stdBasis3 i), map_neg, smul_neg]

/-! ### The real Clifford algebra `Cl₃(ℝ)`, exterior algebra, Pauli iso, and quaternions -/

/-- The standard Euclidean positive-definite quadratic form `x₀² + x₁² + x₂²` on `ℝ³`. -/
noncomputable def Q3 : QuadraticForm ℝ (Fin 3 → ℝ) :=
  QuadraticMap.sq.comp (LinearMap.proj 0) +
  QuadraticMap.sq.comp (LinearMap.proj 1) +
  QuadraticMap.sq.comp (LinearMap.proj 2)

@[simp]
lemma Q3_apply (x : Fin 3 → ℝ) : Q3 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [Q3, pow_two]

lemma Q3_eq_dotProduct (x : Fin 3 → ℝ) : Q3 x = x ⬝ᵥ x := by
  simp [Q3_apply, dotProduct, Fin.sum_univ_three, pow_two]

/-- The real Clifford algebra `Cl₃(ℝ)` associated to the positive-definite form `Q3`. -/
abbrev Cl3 : Type := CliffordAlgebra Q3

/-- Canonical vector generators `e₁, e₂, e₃` (indexed by `Fin 3`) of `Cl₃(ℝ)`. -/
noncomputable def cl3Vec (i : Fin 3) : Cl3 :=
  CliffordAlgebra.ι Q3 (stdBasis3 i)

/-- Every generator `e_i` of `Cl₃(ℝ)` squares to `1`. -/
@[simp]
theorem cl3Vec_mul_self (i : Fin 3) : cl3Vec i * cl3Vec i = 1 := by
  rw [cl3Vec, CliffordAlgebra.ι_sq_scalar]
  have h : Q3 (stdBasis3 i) = 1 := by
    fin_cases i <;> simp [Q3_apply, stdBasis3]
  simp [h]

/-- Distinct vector generators of `Cl₃(ℝ)` anticommute: `e_i e_j = - e_j e_i`. -/
theorem cl3Vec_anticomm {i j : Fin 3} (hij : i ≠ j) :
    cl3Vec i * cl3Vec j = -(cl3Vec j * cl3Vec i) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q3) (stdBasis3 i) (stdBasis3 j)
  have hpolar : QuadraticMap.polar Q3 (stdBasis3 i) (stdBasis3 j) = 0 := by
    simp only [QuadraticMap.polar, Q3_apply, Pi.add_apply]
    fin_cases i <;> fin_cases j <;> simp_all [stdBasis3]
  rw [hpolar, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Canonical linear isomorphism `Cl₃(ℝ) ≃ₗ[ℝ] ⋀ ℝ³` with the exterior algebra. -/
noncomputable def cl3EquivExterior : Cl3 ≃ₗ[ℝ] ExteriorAlgebra ℝ (Fin 3 → ℝ) :=
  CliffordAlgebra.equivExterior Q3

/-- Geometric-product decomposition `a b = a · b + a ∧ b` for vectors `a, b ∈ ℝ³` in `Cl₃(ℝ)`,
splitting `ι(a) ι(b)` into its scalar dot-product part and antisymmetric bivector part. -/
theorem cl3_vec_mul_eq_dot_add_wedge (a b : Fin 3 → ℝ) :
    CliffordAlgebra.ι Q3 a * CliffordAlgebra.ι Q3 b =
      algebraMap ℝ Cl3 (a ⬝ᵥ b) +
        (1 / 2 : ℝ) •
          (CliffordAlgebra.ι Q3 a * CliffordAlgebra.ι Q3 b -
            CliffordAlgebra.ι Q3 b * CliffordAlgebra.ι Q3 a) := by
  have hpolar : QuadraticMap.polar Q3 a b = 2 * (a ⬝ᵥ b) := by
    simp only [QuadraticMap.polar, Q3_apply, Pi.add_apply, dotProduct, Fin.sum_univ_three]
    ring
  have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q3) a b
  rw [hpolar, map_mul, map_ofNat] at hswap
  have h2 : (2 : ℝ) • (CliffordAlgebra.ι Q3 a * CliffordAlgebra.ι Q3 b) =
      (2 : ℝ) • algebraMap ℝ Cl3 (a ⬝ᵥ b) +
        (CliffordAlgebra.ι Q3 a * CliffordAlgebra.ι Q3 b -
          CliffordAlgebra.ι Q3 b * CliffordAlgebra.ι Q3 a) := by
    calc (2 : ℝ) • (CliffordAlgebra.ι Q3 a * CliffordAlgebra.ι Q3 b)
        = (CliffordAlgebra.ι Q3 a * CliffordAlgebra.ι Q3 b +
            CliffordAlgebra.ι Q3 b * CliffordAlgebra.ι Q3 a) +
          (CliffordAlgebra.ι Q3 a * CliffordAlgebra.ι Q3 b -
            CliffordAlgebra.ι Q3 b * CliffordAlgebra.ι Q3 a) := by
            rw [two_smul]; abel
      _ = (2 : ℝ) • algebraMap ℝ Cl3 (a ⬝ᵥ b) +
          (CliffordAlgebra.ι Q3 a * CliffordAlgebra.ι Q3 b -
            CliffordAlgebra.ι Q3 b * CliffordAlgebra.ι Q3 a) := by
            rw [hswap, two_smul, two_mul]
  have hhalf := congrArg ((1 / 2 : ℝ) • ·) h2
  simpa [smul_add, smul_smul] using hhalf

/-- Even/odd direct sum decomposition `Cl₃(ℝ) = Cl₃⁺(ℝ) ⊕ Cl₃⁻(ℝ)`. -/
theorem cl3_evenOdd_isCompl :
    IsCompl (CliffordAlgebra.evenOdd Q3 0) (CliffordAlgebra.evenOdd Q3 1) :=
  CliffordAlgebra.evenOdd_isCompl Q3

/-- The standard `ℝ`-algebra homomorphism `Cl₃(ℝ) →ₐ[ℝ] M₂(ℂ)` sending `e_m ↦ σ_m`. -/
noncomputable def cl3ToMatrixHom : Cl3 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift Q3 ⟨TauCeti.pauli, fun x ↦ by
    rw [TauCeti.pauli_mul_self, Q3_eq_dotProduct]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]⟩

@[simp]
lemma cl3ToMatrixHom_ι (x : Fin 3 → ℝ) :
    cl3ToMatrixHom (CliffordAlgebra.ι Q3 x) = TauCeti.pauli x :=
  CliffordAlgebra.lift_ι_apply _ _ x

@[simp]
lemma cl3ToMatrixHom_cl3Vec (i : Fin 3) : cl3ToMatrixHom (cl3Vec i) = pauliMat i :=
  cl3ToMatrixHom_ι (stdBasis3 i)

/-- Explicit inverse `ℝ`-linear map `M₂(ℂ) → Cl₃(ℝ)` expressing any `2 × 2` complex matrix in the
standard `Cl₃(ℝ)` basis `{1, e₁, e₂, e₃, e₁₂, e₂₃, e₃₁, e₁₂₃}`. -/
noncomputable def matrixToCl3 (M : Matrix (Fin 2) (Fin 2) ℂ) : Cl3 :=
  let e1 := cl3Vec 0
  let e2 := cl3Vec 1
  let e3 := cl3Vec 2
  algebraMap ℝ Cl3 (((M 0 0).re + (M 1 1).re) / 2) +
  (((M 0 1).re + (M 1 0).re) / 2) • e1 +
  (((M 1 0).im - (M 0 1).im) / 2) • e2 +
  (((M 0 0).re - (M 1 1).re) / 2) • e3 +
  (((M 0 0).im - (M 1 1).im) / 2) • (e1 * e2) +
  (((M 0 1).im + (M 1 0).im) / 2) • (e2 * e3) +
  (((M 0 1).re - (M 1 0).re) / 2) • (e3 * e1) +
  (((M 0 0).im + (M 1 1).im) / 2) • (e1 * e2 * e3)

private lemma pauli_e12 : pauliMat 0 * pauliMat 1 = I • pauliMat 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_zero, pauliMat_one, pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_e23 : pauliMat 1 * pauliMat 2 = I • pauliMat 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_zero, pauliMat_one, pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_e31 : pauliMat 2 * pauliMat 0 = I • pauliMat 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_zero, pauliMat_one, pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli_e123 :
    pauliMat 0 * pauliMat 1 * pauliMat 2 = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauli_e12, smul_mul_assoc, pauliMat_mul_self]

lemma cl3ToMatrixHom_matrixToCl3 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    cl3ToMatrixHom (matrixToCl3 M) = M := by
  simp only [matrixToCl3, map_add, map_smul, map_mul, AlgHom.commutes, cl3ToMatrixHom_cl3Vec,
    pauli_e12, pauli_e23, pauli_e31, smul_mul_assoc, pauliMat_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [pauliMat_zero, pauliMat_one, pauliMat_two, Algebra.algebraMap_eq_smul_one] <;> ring)

private lemma cl3_span_basis :
    ∀ x : Cl3, ∃ c : Fin 8 → ℝ,
      x = algebraMap ℝ Cl3 (c 0) + c 1 • cl3Vec 0 + c 2 • cl3Vec 1 + c 3 • cl3Vec 2 +
          c 4 • (cl3Vec 0 * cl3Vec 1) + c 5 • (cl3Vec 1 * cl3Vec 2) +
          c 6 • (cl3Vec 2 * cl3Vec 0) + c 7 • (cl3Vec 0 * cl3Vec 1 * cl3Vec 2) := by
  let e1 := cl3Vec 0
  let e2 := cl3Vec 1
  let e3 := cl3Vec 2
  let S : Submodule ℝ Cl3 := Submodule.span ℝ
    {1, e1, e2, e3, e1 * e2, e2 * e3, e3 * e1, e1 * e2 * e3}
  have h1 : (1 : Cl3) ∈ S := Submodule.subset_span (by simp)
  have he1 : e1 ∈ S := Submodule.subset_span (by simp)
  have he2 : e2 ∈ S := Submodule.subset_span (by simp)
  have he3 : e3 ∈ S := Submodule.subset_span (by simp)
  have he12 : e1 * e2 ∈ S := Submodule.subset_span (by simp)
  have he23 : e2 * e3 ∈ S := Submodule.subset_span (by simp)
  have he31 : e3 * e1 ∈ S := Submodule.subset_span (by simp)
  have he123 : e1 * e2 * e3 ∈ S := Submodule.subset_span (by simp)
  have h12 : e2 * e1 = -(e1 * e2) := cl3Vec_anticomm (by decide)
  have h23 : e3 * e2 = -(e2 * e3) := cl3Vec_anticomm (by decide)
  have h31 : e1 * e3 = -(e3 * e1) := cl3Vec_anticomm (by decide)
  have hsq1 : e1 * e1 = 1 := cl3Vec_mul_self 0
  have hsq2 : e2 * e2 = 1 := cl3Vec_mul_self 1
  have hsq3 : e3 * e3 = 1 := cl3Vec_mul_self 2
  have hmul_e1 : ∀ y ∈ S, y * e1 ∈ S := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using he1
      · simpa [hsq1] using h1
      · rw [h12]; exact S.neg_mem he12
      · exact he31
      · rw [mul_assoc, h12, mul_neg, ← mul_assoc, hsq1, one_mul]; exact S.neg_mem he2
      · have h_cyc : e2 * e3 * e1 = e1 * e2 * e3 := by
          calc e2 * e3 * e1 = e2 * (e3 * e1) := by rw [mul_assoc]
            _ = e2 * -(e1 * e3) := by rw [h31, neg_neg]
            _ = -(e2 * e1 * e3) := by simp [mul_assoc]
            _ = -(-(e1 * e2) * e3) := by rw [h12]
            _ = e1 * e2 * e3 := by simp
        rw [h_cyc]; exact he123
      · rw [mul_assoc, hsq1, mul_one]; exact he3
      · have h_cyc : e1 * e2 * e3 * e1 = e2 * e3 := by
          calc e1 * e2 * e3 * e1 = e1 * (e2 * e3 * e1) := by simp [mul_assoc]
            _ = e1 * (e1 * e2 * e3) := by
              congr 1
              calc e2 * e3 * e1 = e2 * -(e1 * e3) := by rw [mul_assoc, h31, neg_neg]
                _ = -(e2 * e1 * e3) := by simp [mul_assoc]
                _ = e1 * e2 * e3 := by rw [h12]; simp
            _ = (e1 * e1) * e2 * e3 := by simp [mul_assoc]
            _ = e2 * e3 := by rw [hsq1, one_mul]
        rw [h_cyc]; exact he23
    · simp
    · intro a b _ _ ha hb; rw [add_mul]; exact S.add_mem ha hb
    · intro r a _ ha; rw [smul_mul_assoc]; exact S.smul_mem r ha
  have hmul_e2 : ∀ y ∈ S, y * e2 ∈ S := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using he2
      · exact he12
      · simpa [hsq2] using h1
      · rw [h23]; exact S.neg_mem he23
      · rw [mul_assoc, hsq2, mul_one]; exact he1
      · rw [mul_assoc, h23, mul_neg, ← mul_assoc, hsq2, one_mul]; exact S.neg_mem he3
      · have h_cyc : e3 * e1 * e2 = e1 * e2 * e3 := by
          calc e3 * e1 * e2 = -(e1 * e3) * e2 := by rw [h31, neg_neg]
            _ = -(e1 * (e3 * e2)) := by simp [mul_assoc]
            _ = -(e1 * -(e2 * e3)) := by rw [h23]
            _ = e1 * e2 * e3 := by simp [mul_assoc]
        rw [h_cyc]; exact he123
      · have h_cyc : e1 * e2 * e3 * e2 = e3 * e1 := by
          calc e1 * e2 * e3 * e2 = e1 * e2 * -(e2 * e3) := by rw [mul_assoc, h23]
            _ = -(e1 * (e2 * e2) * e3) := by simp [mul_assoc]
            _ = -(e1 * e3) := by rw [hsq2, mul_one]
            _ = e3 * e1 := by rw [h31, neg_neg]
        rw [h_cyc]; exact he31
    · simp
    · intro a b _ _ ha hb; rw [add_mul]; exact S.add_mem ha hb
    · intro r a _ ha; rw [smul_mul_assoc]; exact S.smul_mem r ha
  have hmul_e3 : ∀ y ∈ S, y * e3 ∈ S := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using he3
      · rw [h31]; exact S.neg_mem he31
      · exact he23
      · simpa [hsq3] using h1
      · exact he123
      · rw [mul_assoc, hsq3, mul_one]; exact he2
      · rw [mul_assoc, h31, mul_neg, ← mul_assoc, hsq3, one_mul]; exact S.neg_mem he1
      · rw [mul_assoc, mul_assoc, hsq3, mul_one]; exact he12
    · simp
    · intro a b _ _ ha hb; rw [add_mul]; exact S.add_mem ha hb
    · intro r a _ ha; rw [smul_mul_assoc]; exact S.smul_mem r ha
  have hall : ∀ x : Cl3, x ∈ S := by
    intro x
    refine CliffordAlgebra.induction ?_ ?_ ?_ ?_ x
    · intro r
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem r h1
    · intro m
      have hm : m = m 0 • stdBasis3 0 + m 1 • stdBasis3 1 + m 2 • stdBasis3 2 := by
        ext i; fin_cases i <;> simp [stdBasis3]
      rw [hm, map_add, map_add, map_smul, map_smul, map_smul]
      exact S.add_mem (S.add_mem (S.smul_mem _ he1) (S.smul_mem _ he2)) (S.smul_mem _ he3)
    · intro a b ha hb
      refine Submodule.span_induction (p := fun y _ ↦ a * y ∈ S) ?_ ?_ ?_ ?_ hb
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using ha
        · exact hmul_e1 a ha
        · exact hmul_e2 a ha
        · exact hmul_e3 a ha
        · rw [← mul_assoc]; exact hmul_e2 _ (hmul_e1 a ha)
        · rw [← mul_assoc]; exact hmul_e3 _ (hmul_e2 a ha)
        · rw [← mul_assoc]; exact hmul_e1 _ (hmul_e3 a ha)
        · rw [← mul_assoc, ← mul_assoc]; exact hmul_e3 _ (hmul_e2 _ (hmul_e1 a ha))
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact S.add_mem hu hv
      · intro r u _ hu; rw [mul_smul_comm]; exact S.smul_mem r hu
    · intro a b ha hb; exact S.add_mem ha hb
  intro x
  have hx := hall x
  simp only [S, Submodule.mem_span_insert, Submodule.mem_span_singleton] at hx
  rcases hx with
    ⟨c0, _, ⟨c1, _, ⟨c2, _, ⟨c3, _, ⟨c4, _, ⟨c5, _, ⟨c6, _, ⟨c7, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩, rfl⟩
  refine ⟨![c0, c1, c2, c3, c4, c5, c6, c7], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Algebra.algebraMap_eq_smul_one]
  abel

lemma matrixToCl3_cl3ToMatrixHom (x : Cl3) : matrixToCl3 (cl3ToMatrixHom x) = x := by
  rcases cl3_span_basis x with ⟨c, rfl⟩
  set M := cl3ToMatrixHom
    (algebraMap ℝ Cl3 (c 0) + c 1 • cl3Vec 0 + c 2 • cl3Vec 1 + c 3 • cl3Vec 2 +
      c 4 • (cl3Vec 0 * cl3Vec 1) + c 5 • (cl3Vec 1 * cl3Vec 2) +
      c 6 • (cl3Vec 2 * cl3Vec 0) + c 7 • (cl3Vec 0 * cl3Vec 1 * cl3Vec 2))
  have hM : M =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (c 0) + c 1 • pauliMat 0 + c 2 • pauliMat 1 +
      c 3 • pauliMat 2 + c 4 • (I • pauliMat 2) + c 5 • (I • pauliMat 0) +
      c 6 • (I • pauliMat 1) + c 7 • (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp [M, pauli_e12, pauli_e23, pauli_e31]
  have h00 : M 0 0 = ↑(c 0 + c 3) + I * ↑(c 4 + c 7) := by
    rw [hM]; apply Complex.ext <;>
      simp [pauliMat_zero, pauliMat_one, pauliMat_two, Algebra.algebraMap_eq_smul_one]
  have h11 : M 1 1 = ↑(c 0 - c 3) + I * ↑(c 7 - c 4) := by
    rw [hM]; apply Complex.ext <;>
      simp [pauliMat_zero, pauliMat_one, pauliMat_two, Algebra.algebraMap_eq_smul_one] <;> ring
  have h01 : M 0 1 = ↑(c 1 + c 6) + I * ↑(c 5 - c 2) := by
    rw [hM]; apply Complex.ext
    · simp [pauliMat_zero, pauliMat_one, pauliMat_two, Algebra.algebraMap_eq_smul_one]
    · simp [pauliMat_zero, pauliMat_one, pauliMat_two, Algebra.algebraMap_eq_smul_one]; ring
  have h10 : M 1 0 = ↑(c 1 - c 6) + I * ↑(c 5 + c 2) := by
    rw [hM]; apply Complex.ext <;>
      simp [pauliMat_zero, pauliMat_one, pauliMat_two, Algebra.algebraMap_eq_smul_one] <;> ring
  unfold matrixToCl3
  rw [h00, h11, h01, h10]
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
    add_zero, add_im, mul_im, one_mul, zero_add]
  have hr0 : (c 0 + c 3 + (c 0 - c 3)) / 2 = c 0 := by ring
  have hr1 : (c 1 + c 6 + (c 1 - c 6)) / 2 = c 1 := by ring
  have hr2 : (c 5 + c 2 - (c 5 - c 2)) / 2 = c 2 := by ring
  have hr3 : (c 0 + c 3 - (c 0 - c 3)) / 2 = c 3 := by ring
  have hr4 : (c 4 + c 7 - (c 7 - c 4)) / 2 = c 4 := by ring
  have hr5 : (c 5 - c 2 + (c 5 + c 2)) / 2 = c 5 := by ring
  have hr6 : (c 1 + c 6 - (c 1 - c 6)) / 2 = c 6 := by ring
  have hr7 : (c 4 + c 7 + (c 7 - c 4)) / 2 = c 7 := by ring
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]

/-- Canonical `ℝ`-algebra isomorphism `Cl₃(ℝ) ≃ₐ[ℝ] M₂(ℂ)` sending `e_m ↦ σ_m`. -/
noncomputable def cl3ToMatrix : Cl3 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  AlgEquiv.ofAlgHom cl3ToMatrixHom
    { toFun := matrixToCl3
      map_one' := by simpa using matrixToCl3_cl3ToMatrixHom 1
      map_mul' := fun A B ↦ by
        rw [← cl3ToMatrixHom_matrixToCl3 A, ← cl3ToMatrixHom_matrixToCl3 B, ← map_mul,
          matrixToCl3_cl3ToMatrixHom, matrixToCl3_cl3ToMatrixHom, matrixToCl3_cl3ToMatrixHom]
      map_zero' := by simpa using matrixToCl3_cl3ToMatrixHom 0
      map_add' := fun A B ↦ by
        rw [← cl3ToMatrixHom_matrixToCl3 A, ← cl3ToMatrixHom_matrixToCl3 B, ← map_add,
          matrixToCl3_cl3ToMatrixHom, matrixToCl3_cl3ToMatrixHom, matrixToCl3_cl3ToMatrixHom]
      commutes' := fun r ↦ by
        have := matrixToCl3_cl3ToMatrixHom (algebraMap ℝ Cl3 r)
        simpa [AlgHom.commutes] using this }
    (AlgHom.ext cl3ToMatrixHom_matrixToCl3)
    (AlgHom.ext matrixToCl3_cl3ToMatrixHom)

@[simp]
lemma cl3ToMatrix_cl3Vec (i : Fin 3) : cl3ToMatrix (cl3Vec i) = pauliMat i :=
  cl3ToMatrixHom_cl3Vec i

lemma cl3ToMatrix_e12 : cl3ToMatrix (cl3Vec 0 * cl3Vec 1) = I • pauliMat 2 := by
  rw [map_mul, cl3ToMatrix_cl3Vec, cl3ToMatrix_cl3Vec, pauli_e12]

lemma cl3ToMatrix_e23 : cl3ToMatrix (cl3Vec 1 * cl3Vec 2) = I • pauliMat 0 := by
  rw [map_mul, cl3ToMatrix_cl3Vec, cl3ToMatrix_cl3Vec, pauli_e23]

lemma cl3ToMatrix_e31 : cl3ToMatrix (cl3Vec 2 * cl3Vec 0) = I • pauliMat 1 := by
  rw [map_mul, cl3ToMatrix_cl3Vec, cl3ToMatrix_cl3Vec, pauli_e31]

lemma cl3ToMatrix_e123 :
    cl3ToMatrix (cl3Vec 0 * cl3Vec 1 * cl3Vec 2) = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [map_mul, cl3ToMatrix_e12, cl3ToMatrix_cl3Vec, smul_mul_assoc, pauliMat_mul_self]

/-- The even-subalgebra homomorphism `Cl₃⁺(ℝ) →ₐ[ℝ] ℍ` sending `e₂₃ ↦ -i`, `e₃₁ ↦ -j`,
`e₁₂ ↦ -k`. -/
noncomputable def cl3EvenToQuatHom : CliffordAlgebra.even Q3 →ₐ[ℝ] Quaternion ℝ :=
  CliffordAlgebra.even.lift Q3
    { bilin := LinearMap.mk₂ ℝ
        (fun x y : Fin 3 → ℝ ↦
          ⟨x 0 * y 0 + x 1 * y 1 + x 2 * y 2,
           -(x 1 * y 2 - x 2 * y 1),
           -(x 2 * y 0 - x 0 * y 2),
           -(x 0 * y 1 - x 1 * y 0)⟩)
        (fun x₁ x₂ y ↦ by ext <;> simp <;> ring)
        (fun r x y ↦ by ext <;> simp <;> ring)
        (fun x y₁ y₂ ↦ by ext <;> simp <;> ring)
        (fun r x y ↦ by ext <;> simp <;> ring)
      contract := fun x ↦ by ext <;> simp [Q3_apply, pow_two] <;> ring
      contract_mid := fun x y z ↦ by ext <;> simp [Q3_apply, pow_two] <;> ring }

/-- Explicit inverse `ℍ →ₐ[ℝ] Cl₃⁺(ℝ)` mapping `(a, b, c, d)` to
`a · 1 - b e₂₃ - c e₃₁ - d e₁₂`. -/
noncomputable def quatToCl3EvenHom : Quaternion ℝ →ₐ[ℝ] CliffordAlgebra.even Q3 :=
  { toFun := fun q ↦
      ⟨algebraMap ℝ Cl3 q.re -
       q.imI • (cl3Vec 1 * cl3Vec 2) -
       q.imJ • (cl3Vec 2 * cl3Vec 0) -
       q.imK • (cl3Vec 0 * cl3Vec 1), by
        have hmem : ∀ i j : Fin 3, cl3Vec i * cl3Vec j ∈ CliffordAlgebra.evenOdd Q3 0 :=
          fun i j ↦ CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q3 _ _
        change _ ∈ CliffordAlgebra.evenOdd Q3 0
        exact Submodule.sub_mem _
          (Submodule.sub_mem _
            (Submodule.sub_mem _
              (SetLike.algebraMap_mem_graded _ _)
              (Submodule.smul_mem _ _ (hmem 1 2)))
            (Submodule.smul_mem _ _ (hmem 2 0)))
          (Submodule.smul_mem _ _ (hmem 0 1))⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := fun p q ↦ by
      apply Subtype.ext
      apply cl3ToMatrix.injective
      simp only [Subalgebra.coe_mul, map_mul, map_sub, map_smul, cl3ToMatrix_cl3Vec]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (apply Complex.ext <;>
          simp [pauliMat_zero, pauliMat_one, pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two,
            Algebra.algebraMap_eq_smul_one] <;> ring)
    map_zero' := by apply Subtype.ext; simp
    map_add' := fun p q ↦ by
      apply Subtype.ext
      simp only [Subalgebra.coe_add, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, map_add, add_smul]
      abel
    commutes' := fun r ↦ by apply Subtype.ext; simp }

/-- Canonical `ℝ`-algebra isomorphism `Cl₃⁺(ℝ) ≃ₐ[ℝ] ℍ` between the even subalgebra of `Cl₃(ℝ)`
and the Hamilton quaternions. -/
noncomputable def cl3EvenEquivQuaternion : CliffordAlgebra.even Q3 ≃ₐ[ℝ] Quaternion ℝ :=
  AlgEquiv.ofAlgHom cl3EvenToQuatHom quatToCl3EvenHom
    (AlgHom.ext fun q ↦ by
      have h_eval : ∀ i j : Fin 3,
          cl3EvenToQuatHom ⟨cl3Vec i * cl3Vec j,
            CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q3 _ _⟩ =
          ⟨stdBasis3 i 0 * stdBasis3 j 0 + stdBasis3 i 1 * stdBasis3 j 1 +
            stdBasis3 i 2 * stdBasis3 j 2,
           -(stdBasis3 i 1 * stdBasis3 j 2 - stdBasis3 i 2 * stdBasis3 j 1),
           -(stdBasis3 i 2 * stdBasis3 j 0 - stdBasis3 i 0 * stdBasis3 j 2),
           -(stdBasis3 i 0 * stdBasis3 j 1 - stdBasis3 i 1 * stdBasis3 j 0)⟩ := fun i j ↦
        CliffordAlgebra.even.lift_ι Q3 _ (stdBasis3 i) (stdBasis3 j)
      have hq : quatToCl3EvenHom q =
          algebraMap ℝ _ q.re -
          q.imI • ⟨cl3Vec 1 * cl3Vec 2, CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q3 _ _⟩ -
          q.imJ • ⟨cl3Vec 2 * cl3Vec 0, CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q3 _ _⟩ -
          q.imK • ⟨cl3Vec 0 * cl3Vec 1, CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q3 _ _⟩ := by
        apply Subtype.ext; rfl
      change cl3EvenToQuatHom (quatToCl3EvenHom q) = q
      rw [hq, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, AlgHom.commutes,
        h_eval 1 2, h_eval 2 0, h_eval 0 1]
      ext <;> simp [stdBasis3])
    (by
      apply CliffordAlgebra.even.algHom_ext
      apply CliffordAlgebra.EvenHom.ext
      apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      apply Subtype.ext
      apply cl3ToMatrix.injective
      have hL : cl3EvenToQuatHom ((CliffordAlgebra.even.ι Q3).bilin x y) =
          ⟨x 0 * y 0 + x 1 * y 1 + x 2 * y 2,
           -(x 1 * y 2 - x 2 * y 1),
           -(x 2 * y 0 - x 0 * y 2),
           -(x 0 * y 1 - x 1 * y 0)⟩ :=
        CliffordAlgebra.even.lift_ι Q3 _ x y
      change cl3ToMatrix (quatToCl3EvenHom (cl3EvenToQuatHom
        ((CliffordAlgebra.even.ι Q3).bilin x y))).1 =
        cl3ToMatrix ((CliffordAlgebra.even.ι Q3).bilin x y).1
      rw [hL]
      have hR : ((CliffordAlgebra.even.ι Q3).bilin x y).1 =
          CliffordAlgebra.ι Q3 x * CliffordAlgebra.ι Q3 y := rfl
      rw [hR, map_mul]
      have hQ : (quatToCl3EvenHom ⟨x 0 * y 0 + x 1 * y 1 + x 2 * y 2,
          -(x 1 * y 2 - x 2 * y 1), -(x 2 * y 0 - x 0 * y 2),
          -(x 0 * y 1 - x 1 * y 0)⟩).1 =
        algebraMap ℝ Cl3 (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) -
        (-(x 1 * y 2 - x 2 * y 1)) • (cl3Vec 1 * cl3Vec 2) -
        (-(x 2 * y 0 - x 0 * y 2)) • (cl3Vec 2 * cl3Vec 0) -
        (-(x 0 * y 1 - x 1 * y 0)) • (cl3Vec 0 * cl3Vec 1) := by
        unfold quatToCl3EvenHom; rfl
      have hI : ∀ v : Fin 3 → ℝ, cl3ToMatrix (CliffordAlgebra.ι Q3 v) = TauCeti.pauli v :=
        fun v ↦ cl3ToMatrixHom_ι v
      rw [hQ, hI x, hI y]
      simp only [map_sub, map_smul, cl3ToMatrix_e12, cl3ToMatrix_e23, cl3ToMatrix_e31]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (apply Complex.ext <;>
          simp [TauCeti.pauli_apply, pauliMat_zero, pauliMat_one, pauliMat_two,
            Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one] <;> ring))

/-- The even subalgebra `Cl₃⁺(ℝ)` is non-commutative. -/
theorem not_comm_cl3Even :
    ∃ a b : CliffordAlgebra.even Q3, a * b ≠ b * a := by
  refine ⟨⟨cl3Vec 0 * cl3Vec 1, CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q3 _ _⟩,
    ⟨cl3Vec 1 * cl3Vec 2, CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q3 _ _⟩, ?_⟩
  intro h
  have h1 := congrArg (fun z : CliffordAlgebra.even Q3 ↦ (cl3ToMatrix z.1) 0 1) h
  simp only [Subalgebra.coe_mul, map_mul, cl3ToMatrix_cl3Vec] at h1
  simp [pauliMat_zero, pauliMat_one, pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two] at h1
  norm_num at h1

/-! ### The `γ`-deformed non-Hermitian `Cl₃(ℝ)` generators -/

/-- The normalization parameter `ω(γ) = √(1 - γ²)` for `|γ| < 1`. -/
noncomputable def omega (γ : ℝ) : ℝ := Real.sqrt (1 - γ ^ 2)

lemma omega_def (γ : ℝ) : omega γ = Real.sqrt (1 - γ ^ 2) := by rw [omega]

lemma one_sub_sq_pos {γ : ℝ} (hγ : |γ| < 1) : 0 < 1 - γ ^ 2 := by
  have h : γ ^ 2 < 1 := by nlinarith [abs_lt.mp hγ]
  linarith

lemma omega_pos {γ : ℝ} (hγ : |γ| < 1) : 0 < omega γ :=
  Real.sqrt_pos.mpr (one_sub_sq_pos hγ)

lemma omega_ne_zero {γ : ℝ} (hγ : |γ| < 1) : omega γ ≠ 0 :=
  ne_of_gt (omega_pos hγ)

@[simp]
lemma omega_sq {γ : ℝ} (hγ : |γ| < 1) : omega γ ^ 2 = 1 - γ ^ 2 :=
  Real.sq_sqrt (le_of_lt (one_sub_sq_pos hγ))

@[simp]
lemma omega_neg (γ : ℝ) : omega (-γ) = omega γ := by simp [omega]

@[simp]
lemma omega_zero : omega 0 = 1 := by simp [omega]

/-- The `γ`-deformed Pauli / `Cl₃(ℝ)` vector generators `e₁^γ, e₂^γ, e₃^γ` (indexed by `Fin 3`):
`σ₁^γ = ω⁻¹ [[-iγ, 1], [1, iγ]]`, `σ₂^γ = [[0, -i], [i, 0]]`,
`σ₃^γ = ω⁻¹ [[1, iγ], [iγ, -1]]`. -/
noncomputable def eGamma (γ : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match i with
  | 0 => ((omega γ)⁻¹ : ℂ) • Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => -I * (γ : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => I * (γ : ℂ))
  | 1 => Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => 0 | 0, 1 => -I | 1, 0 => I | 1, 1 => 0)
  | 2 => ((omega γ)⁻¹ : ℂ) • Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => 1 | 0, 1 => I * (γ : ℂ) | 1, 0 => I * (γ : ℂ) | 1, 1 => -1)

lemma eGamma_zero_eq (γ : ℝ) :
    eGamma γ 0 = ((omega γ)⁻¹ : ℂ) • Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => -I * (γ : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => I * (γ : ℂ)) := by
  rw [eGamma]

lemma eGamma_one_eq (γ : ℝ) :
    eGamma γ 1 = Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => 0 | 0, 1 => -I | 1, 0 => I | 1, 1 => 0) := by
  rw [eGamma]

lemma eGamma_two_eq (γ : ℝ) :
    eGamma γ 2 = ((omega γ)⁻¹ : ℂ) • Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => 1 | 0, 1 => I * (γ : ℂ) | 1, 0 => I * (γ : ℂ) | 1, 1 => -1) := by
  rw [eGamma]

@[simp]
lemma eGamma_zero_param (i : Fin 3) : eGamma 0 i = pauliMat i := by
  fin_cases i
  · ext a b; fin_cases a <;> fin_cases b <;> simp [eGamma_zero_eq, pauliMat_zero]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [eGamma_one_eq, pauliMat_one]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [eGamma_two_eq, pauliMat_two]

/-- Adjoint relation `(e_m^γ)† = e_m^{-γ}` for all `m = 1, 2, 3`. -/
@[simp]
theorem eGamma_conjTranspose (γ : ℝ) (i : Fin 3) : (eGamma γ i)ᴴ = eGamma (-γ) i := by
  fin_cases i
  · ext a b; fin_cases a <;> fin_cases b <;> simp [eGamma_zero_eq]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [eGamma_one_eq]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [eGamma_two_eq]

/-- `e₂^γ = σ₂` is always Hermitian. -/
theorem isHermitian_eGamma_one (γ : ℝ) : (eGamma γ 1).IsHermitian := by
  rw [Matrix.IsHermitian, eGamma_conjTranspose, eGamma_one_eq, eGamma_one_eq]

/-- For `γ ≠ 0` and `|γ| < 1`, `e₁^γ` is not Hermitian. -/
theorem not_isHermitian_eGamma_zero {γ : ℝ} (hγ : |γ| < 1) (hne : γ ≠ 0) :
    ¬ (eGamma γ 0).IsHermitian := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) h
  rw [eGamma_conjTranspose, eGamma_zero_eq, eGamma_zero_eq] at h00
  have hLHS : (((omega (-γ) : ℂ)⁻¹ • Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => -I * ((-γ : ℝ) : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => I * ((-γ : ℝ) : ℂ)))
      0 0).im = (omega γ)⁻¹ * γ := by
    rw [omega_neg, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Complex.ofReal_inv]
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hRHS : (((omega γ : ℂ)⁻¹ • Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => -I * (γ : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => I * (γ : ℂ)))
      0 0).im = -((omega γ)⁻¹ * γ) := by
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Complex.ofReal_inv]
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [hLHS, hRHS] at h00
  have hγ0 : (omega γ)⁻¹ * γ = 0 := by linarith
  exact hne ((mul_eq_zero.mp hγ0).resolve_left (inv_ne_zero (omega_ne_zero hγ)))

/-- For `γ ≠ 0` and `|γ| < 1`, `e₃^γ` is not Hermitian. -/
theorem not_isHermitian_eGamma_two {γ : ℝ} (hγ : |γ| < 1) (hne : γ ≠ 0) :
    ¬ (eGamma γ 2).IsHermitian := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) h
  rw [eGamma_conjTranspose, eGamma_two_eq, eGamma_two_eq] at h01
  have hLHS : (((omega (-γ) : ℂ)⁻¹ • Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => 1 | 0, 1 => I * ((-γ : ℝ) : ℂ) | 1, 0 => I * ((-γ : ℝ) : ℂ) | 1, 1 => -1))
      0 1).im = -((omega γ)⁻¹ * γ) := by
    rw [omega_neg, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Complex.ofReal_inv]
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hRHS : (((omega γ : ℂ)⁻¹ • Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => 1 | 0, 1 => I * (γ : ℂ) | 1, 0 => I * (γ : ℂ) | 1, 1 => -1))
      0 1).im = (omega γ)⁻¹ * γ := by
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Complex.ofReal_inv]
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [hLHS, hRHS] at h01
  have hγ0 : (omega γ)⁻¹ * γ = 0 := by linarith
  exact hne ((mul_eq_zero.mp hγ0).resolve_left (inv_ne_zero (omega_ne_zero hγ)))

/-- Every `γ`-deformed generator squares to `1` for `|γ| < 1`. -/
theorem eGamma_mul_self {γ : ℝ} (hγ : |γ| < 1) (i : Fin 3) :
    eGamma γ i * eGamma γ i = 1 := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  have hsq : (omega γ : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by exact_mod_cast omega_sq hγ
  have hmain : ((omega γ : ℂ)⁻¹) ^ 2 + ((omega γ : ℂ)⁻¹) ^ 2 * I ^ 2 * (γ : ℂ) ^ 2 = 1 := by
    rw [I_sq, inv_pow]
    field_simp [hω]
    linear_combination -hsq
  fin_cases i
  · ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, eGamma_zero_eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
      calc ((omega γ : ℂ)⁻¹ * (-I * (γ : ℂ))) * ((omega γ : ℂ)⁻¹ * (-I * (γ : ℂ))) +
            ((omega γ : ℂ)⁻¹ * 1) * ((omega γ : ℂ)⁻¹ * 1)
          = ((omega γ : ℂ)⁻¹) ^ 2 + ((omega γ : ℂ)⁻¹) ^ 2 * I ^ 2 * (γ : ℂ) ^ 2 := by ring
        _ = 1 := hmain
    · simp [eGamma_zero_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [eGamma_zero_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, eGamma_zero_eq, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
      calc ((omega γ : ℂ)⁻¹ * 1) * ((omega γ : ℂ)⁻¹ * 1) +
            ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ))) * ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ)))
          = ((omega γ : ℂ)⁻¹) ^ 2 + ((omega γ : ℂ)⁻¹) ^ 2 * I ^ 2 * (γ : ℂ) ^ 2 := by ring
        _ = 1 := hmain
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [eGamma_one_eq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, eGamma_two_eq, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
      calc ((omega γ : ℂ)⁻¹ * 1) * ((omega γ : ℂ)⁻¹ * 1) +
            ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ))) * ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ)))
          = ((omega γ : ℂ)⁻¹) ^ 2 + ((omega γ : ℂ)⁻¹) ^ 2 * I ^ 2 * (γ : ℂ) ^ 2 := by ring
        _ = 1 := hmain
    · simp [eGamma_two_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [eGamma_two_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, eGamma_two_eq, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
      calc ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ))) * ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ))) +
            ((omega γ : ℂ)⁻¹ * (-1)) * ((omega γ : ℂ)⁻¹ * (-1))
          = ((omega γ : ℂ)⁻¹) ^ 2 + ((omega γ : ℂ)⁻¹) ^ 2 * I ^ 2 * (γ : ℂ) ^ 2 := by ring
        _ = 1 := hmain

/-- Distinct `γ`-deformed generators anticommute for every real `γ`. -/
theorem eGamma_anticomm (γ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    eGamma γ i * eGamma γ j = -(eGamma γ j * eGamma γ i) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · ext a b; fin_cases a <;> fin_cases b <;>
      (simp [eGamma_zero_eq, eGamma_one_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [eGamma_zero_eq, eGamma_two_eq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;>
      (simp [eGamma_zero_eq, eGamma_one_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · exact absurd rfl hij
  · ext a b; fin_cases a <;> fin_cases b <;>
      (simp [eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [eGamma_zero_eq, eGamma_two_eq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;>
      (simp [eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · exact absurd rfl hij

/-- The `γ`-deformed bivector `e₁₂^γ = e₁^γ e₂^γ`. -/
noncomputable def e12Gamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := eGamma γ 0 * eGamma γ 1

/-- The `γ`-deformed bivector `e₂₃^γ = e₂^γ e₃^γ`. -/
noncomputable def e23Gamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := eGamma γ 1 * eGamma γ 2

lemma e23Gamma_def (γ : ℝ) : e23Gamma γ = eGamma γ 1 * eGamma γ 2 := by rw [e23Gamma]

/-- The `γ`-deformed bivector `e₃₁^γ = e₃^γ e₁^γ`. -/
noncomputable def e31Gamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := eGamma γ 2 * eGamma γ 0

lemma e31Gamma_def (γ : ℝ) : e31Gamma γ = eGamma γ 2 * eGamma γ 0 := by rw [e31Gamma]

/-- The `γ`-deformed trivector `e₁₂₃^γ = e₁^γ e₂^γ e₃^γ`. -/
noncomputable def e123Gamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  eGamma γ 0 * eGamma γ 1 * eGamma γ 2

theorem e12Gamma_eq_I_smul (γ : ℝ) : e12Gamma γ = I • eGamma γ 2 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    (simp [e12Gamma, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply,
      Fin.sum_univ_two]; ring)

theorem e23Gamma_eq_I_smul (γ : ℝ) : e23Gamma γ = I • eGamma γ 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [e23Gamma, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem e31Gamma_eq_I_smul {γ : ℝ} (hγ : |γ| < 1) : e31Gamma γ = I • eGamma γ 1 := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  have hsq : (omega γ : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by exact_mod_cast omega_sq hγ
  have hmain : ((omega γ : ℂ)⁻¹) ^ 2 + ((omega γ : ℂ)⁻¹) ^ 2 * I ^ 2 * (γ : ℂ) ^ 2 = 1 := by
    rw [I_sq, inv_pow]
    field_simp [hω]
    linear_combination -hsq
  ext a b; fin_cases a <;> fin_cases b
  · simp [e31Gamma, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  · simp only [e31Gamma, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    calc ((omega γ : ℂ)⁻¹ * 1) * ((omega γ : ℂ)⁻¹ * 1) +
          ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ))) * ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ)))
        = (((omega γ : ℂ)⁻¹) ^ 2 + ((omega γ : ℂ)⁻¹) ^ 2 * I ^ 2 * (γ : ℂ) ^ 2) := by ring
      _ = 1 := hmain
      _ = I * (-I) := by simp
  · simp only [e31Gamma, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    calc ((omega γ : ℂ)⁻¹ * (I * (γ : ℂ))) * ((omega γ : ℂ)⁻¹ * (-I * (γ : ℂ))) +
          ((omega γ : ℂ)⁻¹ * (-1)) * ((omega γ : ℂ)⁻¹ * 1)
        = -(((omega γ : ℂ)⁻¹) ^ 2 + ((omega γ : ℂ)⁻¹) ^ 2 * I ^ 2 * (γ : ℂ) ^ 2) := by ring
      _ = -1 := by rw [hmain]
      _ = I * I := by simp
  · simp [e31Gamma, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply,
      Fin.sum_univ_two]; ring

theorem e31Gamma_explicit {γ : ℝ} (hγ : |γ| < 1) :
    e31Gamma γ = Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0) := by
  rw [e31Gamma_eq_I_smul hγ]
  ext a b; fin_cases a <;> fin_cases b <;> simp [eGamma_one_eq]

theorem e123Gamma_eq_I_smul_one {γ : ℝ} (hγ : |γ| < 1) :
    e123Gamma γ = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change e12Gamma γ * eGamma γ 2 = _
  rw [e12Gamma_eq_I_smul, smul_mul_assoc, eGamma_mul_self hγ]

theorem e12Gamma_conjTranspose (γ : ℝ) : (e12Gamma γ)ᴴ = -e12Gamma (-γ) := by
  rw [e12Gamma_eq_I_smul, e12Gamma_eq_I_smul, conjTranspose_smul, eGamma_conjTranspose]; simp

theorem e23Gamma_conjTranspose (γ : ℝ) : (e23Gamma γ)ᴴ = -e23Gamma (-γ) := by
  rw [e23Gamma_eq_I_smul, e23Gamma_eq_I_smul, conjTranspose_smul, eGamma_conjTranspose]; simp

theorem e31Gamma_conjTranspose {γ : ℝ} (hγ : |γ| < 1) : (e31Gamma γ)ᴴ = -e31Gamma (-γ) := by
  have hng : |-γ| < 1 := by simpa using hγ
  rw [e31Gamma_explicit hγ, e31Gamma_explicit hng]
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Similarity matrix `S(γ) = cos(θ/2) I + sin(θ/2) σ₂` with `θ = arcsin γ`, which conjugates
the standard Pauli generators `σ_i` to `e_i^γ`. -/
noncomputable def gammaSimilarity (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let θ := Real.arcsin γ
  Matrix.of (fun a b : Fin 2 ↦
    match a, b with
    | 0, 0 => (Real.cos (θ / 2) : ℂ)
    | 0, 1 => -I * (Real.sin (θ / 2) : ℂ)
    | 1, 0 => I * (Real.sin (θ / 2) : ℂ)
    | 1, 1 => (Real.cos (θ / 2) : ℂ))

@[simp]
lemma gammaSimilarity_eq (γ : ℝ) :
    gammaSimilarity γ =
      Matrix.of (fun a b : Fin 2 ↦
        match a, b with
        | 0, 0 => (Real.cos (Real.arcsin γ / 2) : ℂ)
        | 0, 1 => -I * (Real.sin (Real.arcsin γ / 2) : ℂ)
        | 1, 0 => I * (Real.sin (Real.arcsin γ / 2) : ℂ)
        | 1, 1 => (Real.cos (Real.arcsin γ / 2) : ℂ)) := by
  rw [gammaSimilarity]

theorem gammaSimilarity_det (γ : ℝ) : (gammaSimilarity γ).det = (omega γ : ℂ) := by
  set θ := Real.arcsin γ
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    linarith
  rw [Matrix.det_fin_two]
  simp only [gammaSimilarity, Matrix.of_apply]
  have hgoal : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
      -I * (Real.sin (θ / 2) : ℂ) * (I * (Real.sin (θ / 2) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
    ring_nf; rw [I_sq]; ring
  rw [hgoal]
  have hreal : (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = (Real.cos θ : ℂ) := by
    exact_mod_cast hcos
  rw [hreal, Real.cos_arcsin, omega]

private lemma gammaSimilarity_mul_aux {γ ω c s : ℝ} (hω : ω ≠ 0)
    (h1 : c ^ 2 - s ^ 2 = ω) (h2 : 2 * s * c = γ) (h3 : c ^ 2 + s ^ 2 = 1) :
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => (c : ℂ) | 0, 1 => -I * (s : ℂ) | 1, 0 => I * (s : ℂ) | 1, 1 => (c : ℂ))
    let E0 : Matrix (Fin 2) (Fin 2) ℂ := ((ω : ℂ)⁻¹) • Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => -I * (γ : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => I * (γ : ℂ))
    let E2 : Matrix (Fin 2) (Fin 2) ℂ := ((ω : ℂ)⁻¹) • Matrix.of (fun a b : Fin 2 ↦
      match a, b with | 0, 0 => 1 | 0, 1 => I * (γ : ℂ) | 1, 0 => I * (γ : ℂ) | 1, 1 => -1)
    S * pauliMat 0 = E0 * S ∧ S * pauliMat 2 = E2 * S := by
  have hre : ((ω : ℂ)⁻¹).re = ω⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have him : ((ω : ℂ)⁻¹).im = 0 := by rw [← Complex.ofReal_inv, Complex.ofReal_im]
  have hc : c * ω = c - γ * s := by rw [← h1, ← h2]; linear_combination c * h3
  have hs : s * ω = γ * c - s := by rw [← h1, ← h2]; linear_combination -s * h3
  constructor
  · ext a b; fin_cases a <;> fin_cases b
    · apply Complex.ext
      · simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
      · simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
        field_simp [hω]; linarith [hs]
    · apply Complex.ext
      · simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
        field_simp [hω]; linarith [hc]
      · simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
    · apply Complex.ext
      · simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
        field_simp [hω]; linarith [hc]
      · simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
    · apply Complex.ext
      · simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
      · simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
        field_simp [hω]; linarith [hs]
  · ext a b; fin_cases a <;> fin_cases b
    · apply Complex.ext
      · simp [pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
        field_simp [hω]; linarith [hc]
      · simp [pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
    · apply Complex.ext
      · simp [pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
      · simp [pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
        field_simp [hω]; linarith [hs]
    · apply Complex.ext
      · simp [pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
      · simp [pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
        field_simp [hω]; linarith [hs]
    · apply Complex.ext
      · simp [pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two, hre, him]
        field_simp [hω]; linarith [hc]
      · simp [pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two, hre, him]

theorem gammaSimilarity_conj_pauli {γ : ℝ} (hγ : |γ| < 1) (i : Fin 3) :
    gammaSimilarity γ * pauliMat i * (gammaSimilarity γ)⁻¹ = eGamma γ i := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  have hωr : omega γ ≠ 0 := omega_ne_zero hγ
  have hunit : IsUnit (gammaSimilarity γ).det := by
    rw [gammaSimilarity_det, isUnit_iff_ne_zero]; exact hω
  have hinv : gammaSimilarity γ * pauliMat i = eGamma γ i * gammaSimilarity γ →
      gammaSimilarity γ * pauliMat i * (gammaSimilarity γ)⁻¹ = eGamma γ i := fun heq ↦ by
    rw [heq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  apply hinv
  set θ := Real.arcsin γ
  have hsin : Real.sin θ = γ :=
    Real.sin_arcsin (by linarith [abs_lt.mp hγ]) (by linarith [abs_lt.mp hγ])
  have hcos : Real.cos θ = omega γ := by rw [omega]; exact Real.cos_arcsin γ
  have hsin_half : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = γ := by
    have := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2, hsin] at this; linarith
  have hcos_half : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = omega γ := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3, hcos] at h1; linarith
  have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have haux := gammaSimilarity_mul_aux hωr hcos_half hsin_half hcs
  match i with
  | 0 => exact haux.1
  | 1 =>
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp [gammaSimilarity, pauliMat_one, eGamma_one_eq, Matrix.mul_apply, Fin.sum_univ_two];
       ring)
  | 2 => exact haux.2

/-- The `γ`-deformed `ℝ`-algebra isomorphism `Cl₃(ℝ) ≃ₐ[ℝ] M₂(ℂ)` sending `e_m ↦ e_m^γ`. -/
noncomputable def cl3ToMatrixGamma (γ : ℝ) (hγ : |γ| < 1) : Cl3 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  let S := gammaSimilarity γ
  have hS : IsUnit S.det := by
    rw [gammaSimilarity_det, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  let conjEquiv : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    AlgEquiv.ofAlgHom
      { toFun := fun M ↦ S * M * S⁻¹
        map_one' := by simp [Matrix.mul_nonsing_inv S hS]
        map_mul' := fun A B ↦ by
          calc S * (A * B) * S⁻¹
              = S * A * 1 * B * S⁻¹ := by simp [Matrix.mul_assoc]
            _ = S * A * (S⁻¹ * S) * B * S⁻¹ := by rw [Matrix.nonsing_inv_mul S hS]
            _ = (S * A * S⁻¹) * (S * B * S⁻¹) := by simp [Matrix.mul_assoc]
        map_zero' := by simp
        map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun r ↦ by
          simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_nonsing_inv S hS] }
      { toFun := fun M ↦ S⁻¹ * M * S
        map_one' := by simp [Matrix.nonsing_inv_mul S hS]
        map_mul' := fun A B ↦ by
          calc S⁻¹ * (A * B) * S
              = S⁻¹ * A * 1 * B * S := by simp [Matrix.mul_assoc]
            _ = S⁻¹ * A * (S * S⁻¹) * B * S := by rw [Matrix.mul_nonsing_inv S hS]
            _ = (S⁻¹ * A * S) * (S⁻¹ * B * S) := by simp [Matrix.mul_assoc]
        map_zero' := by simp
        map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun r ↦ by
          simp [Algebra.algebraMap_eq_smul_one, Matrix.nonsing_inv_mul S hS] }
      (AlgHom.ext fun M ↦ by
        calc S * (S⁻¹ * M * S) * S⁻¹
            = (S * S⁻¹) * M * (S * S⁻¹) := by simp [Matrix.mul_assoc]
          _ = M := by simp [Matrix.mul_nonsing_inv S hS])
      (AlgHom.ext fun M ↦ by
        calc S⁻¹ * (S * M * S⁻¹) * S
            = (S⁻¹ * S) * M * (S⁻¹ * S) := by simp [Matrix.mul_assoc]
          _ = M := by simp [Matrix.nonsing_inv_mul S hS])
  cl3ToMatrix.trans conjEquiv

@[simp]
lemma cl3ToMatrixGamma_cl3Vec {γ : ℝ} (hγ : |γ| < 1) (i : Fin 3) :
    cl3ToMatrixGamma γ hγ (cl3Vec i) = eGamma γ i := by
  change gammaSimilarity γ * cl3ToMatrix (cl3Vec i) * (gammaSimilarity γ)⁻¹ = eGamma γ i
  rw [cl3ToMatrix_cl3Vec, gammaSimilarity_conj_pauli hγ]

end Papers.arxiv_2304_08097
