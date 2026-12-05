module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Umekawa, Jaeha Lee, Naomichi Hatano,
   "Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
   finite-state quantum systems", arXiv:2309.06836 (v1), https://arxiv.org/abs/2309.06836, DOI:
   https://doi.org/10.1093/ptep/ptae005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06836.SpinOne
public import Papers.arxiv_2309_06836.SpinHalfOtherObservables

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Arbitrary Non-Commuting Spin-1 Observables (Proposition 4.4)

This module formalizes Subsection 4.3 (Proposition 4.4 and Equations (145)–(159)) of Shun Umekawa,
Jaeha Lee, and Naomichi Hatano, *Advantages of the Kirkwood-Dirac distribution among general
quasi-probabilities for finite-state quantum systems* (`arXiv:2309.06836v1`), proving under
standard Lean axioms that the Kirkwood-Dirac distribution of any non-commuting pair of spin-1
observables (and their affine scalar shifts) completely distinguishes all three-state density
matrices.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`),
Subsection 4.3 (`\label{Other Observables in 3D}`, lines 1377–1508): Proposition 4.4 and
Equations (145)–(159).

## Formalization notes

- In Subsection 4.3, Equation (145) (lines 1386–1390) prints `∑_{i=1}^3 a_i σ_i` with
  `∑_{i=1}^3 a_i = 1`, writing the `2 × 2` Pauli matrices and an affine-sum constraint rather than
  arbitrary real linear combinations of the spin-1 generators `J_i^{(1)}`. `spinOneRep u`
  formalizes arbitrary real linear combinations `∑ i : Fin 3, (u i : ℂ) • spinOne i`, matching
  Proposition 4.4 and Equation (146).
- In Subsection 4.3, Equations (150)–(151) (lines 1429–1476) contain three sign/placement
  discrepancies:
  - The offset vector `K₀^φ` places `C₀ = cos² φ` in row 9 (`Im K^{(1)}_{00}`) instead of row 8
    (`Re K^{(1)}_{00}`), refuted at `φ = 0` on `((1 / 3 : ℝ) : ℂ) • 1`.
  - Every imaginary-part row (rows 1, 3, 5, 7, 9, 11, 13, 15, 17) of `T^φ` has its sign negated
    relative to `densityMat3D` (for instance `Im K^{(1)}_{++}` writes `+Q₊` instead of `-Q₊`,
    refuted at `φ = π / 2` on the rank-1 state `|ψ₁⟩⟨ψ₁|` with `ψ₁ = ![1/√2, i/√2, 0]`).
  - Row 14 (`Re K^{(1)}_{-0}`), column `h` writes `+Q₊` instead of `-Q₊`, refuted at `φ = π / 2`
    on the rank-1 state `|ψ₂⟩⟨ψ₂|` with `ψ₂ = ![0, 1/√2, 1/√2]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal FourierTransform InnerProductSpace Matrix SchwartzMap
  Topology

private lemma sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_complex_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

private lemma inv_sqrt_two_real : (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) * Real.sqrt 2 := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma ofReal_inv_sqrt_two :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
  rw [← Complex.ofReal_inv, inv_sqrt_two_real, Complex.ofReal_mul]; norm_num

private lemma one_fin3_eq :
    (1 : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isHermitian_real_smul {m : Type*} {A : Matrix m m ℂ} (hA : A.IsHermitian) (α : ℝ) :
    (((α : ℂ) • A)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; simp

private lemma unitaryExp_conj_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m m ℂ) (s : ℝ) :
    unitaryExp (U * A * Uᴴ) s = U * unitaryExp A s * Uᴴ := by
  have hmul1 : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU
  have hmul2 : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  let u : (Matrix m m ℂ)ˣ := ⟨U, Uᴴ, hmul1, hmul2⟩
  have hsmul : (-Complex.I * (s : ℂ)) • (U * A * Uᴴ) =
      (u : Matrix m m ℂ) * ((-Complex.I * (s : ℂ)) • A) * (↑u⁻¹ : Matrix m m ℂ) := by
    dsimp [u]; rw [mul_smul_comm, smul_mul_assoc]
  rw [unitaryExp_def, unitaryExp_def, hsmul, Matrix.exp_units_conj]; rfl

private lemma fin_sum_8 {α : Type*} [AddCommMonoid α] (g : Fin 8 → α) :
    (∑ k : Fin 8, g k) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + 0))))))) := by
  rw [Fin.sum_univ_def]; rfl

private lemma fin_sum_18 {α : Type*} [AddCommMonoid α] (g : Fin 18 → α) :
    (∑ k : Fin 18, g k) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + (g 11 +
        (g 12 + (g 13 + (g 14 + (g 15 + (g 16 + (g 17 + 0))))))))))))))))) := by
  rw [Fin.sum_univ_def]; rfl

/-! ### 1. SO(3) Spin-1 Representation Intertwiner -/

/-- Spin-1 `su(2)` representation `∑ i, xᵢ Jᵢ^{(1)}` indexed by `x : Fin 3 → ℝ`. -/
def spinOneRep (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ i : Fin 3, (x i : ℂ) • spinOne i

/-- Definitional formula for `spinOneRep`. -/
theorem spinOneRep_def (x : Fin 3 → ℝ) :
    spinOneRep x = ∑ i : Fin 3, (x i : ℂ) • spinOne i := by rfl

/-- Each spin-1 observable `spinOneRep x` is Hermitian. -/
theorem isHermitian_spinOneRep (x : Fin 3 → ℝ) : (spinOneRep x).IsHermitian := by
  rw [Matrix.IsHermitian, spinOneRep_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (isHermitian_spinOne i).eq, Complex.star_def,
    Complex.conj_ofReal]

/-- Real homogeneity `spinOneRep (r • x) = (r : ℂ) • spinOneRep x`. -/
theorem spinOneRep_smul (r : ℝ) (x : Fin 3 → ℝ) :
    spinOneRep (r • x) = (r : ℂ) • spinOneRep x := by
  simp only [spinOneRep_def, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    smul_add, smul_smul]

/-- Spin-1 `su(2)` Lie bracket `[spinOneRep u, spinOneRep v] = i • spinOneRep (u ⨯₃ v)`. -/
theorem spinOneRep_commutator (u v : Fin 3 → ℝ) :
    spinOneRep u * spinOneRep v - spinOneRep v * spinOneRep u =
      Complex.I • spinOneRep (u ⨯₃ v) := by
  simp only [spinOneRep_def, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hc := spinOne_commutator
  ext i j
  have e01 := congrFun (congrFun hc.1 i) j
  have e12 := congrFun (congrFun hc.2.1 i) j
  have e20 := congrFun (congrFun hc.2.2 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul] at e01 e12 e20 ⊢
  linear_combination (u 0 * v 1 - u 1 * v 0 : ℂ) * e01 +
    (u 1 * v 2 - u 2 * v 1 : ℂ) * e12 + (u 2 * v 0 - u 0 * v 2 : ℂ) * e20

/-- Unitary change of basis `C` intertwining the adjoint `SO(3)` representation on `ℂ³` with
`spinOne`. -/
def spinOneChangeOfBasis : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![-((Real.sqrt 2 : ℝ)⁻¹ : ℂ), 0, ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)],
      ![-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), 0, -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)],
      ![0, 1, 0]]

/-- Definitional formula for `spinOneChangeOfBasis`. -/
theorem spinOneChangeOfBasis_def :
    spinOneChangeOfBasis =
      Matrix.of
        ![![-((Real.sqrt 2 : ℝ)⁻¹ : ℂ), 0, ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)],
          ![-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), 0, -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)],
          ![0, 1, 0]] := by rfl

private lemma spinOneChangeOfBasis_eq :
    let r := (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)
    spinOneChangeOfBasis =
      Matrix.of ![![-r, 0, r], ![-Complex.I * r, 0, -Complex.I * r], ![0, 1, 0]] := by
  rw [spinOneChangeOfBasis_def, ofReal_inv_sqrt_two]

private lemma spinOneChangeOfBasis_conjTranspose :
    let r := (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)
    spinOneChangeOfBasisᴴ =
      Matrix.of ![![-r, Complex.I * r, 0], ![0, 0, 1], ![r, Complex.I * r, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinOneChangeOfBasis, Matrix.conjTranspose_apply, ofReal_inv_sqrt_two]

/-- The change-of-basis matrix `spinOneChangeOfBasis` is unitary. -/
theorem spinOneChangeOfBasis_mem_unitaryGroup :
    spinOneChangeOfBasis ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    spinOneChangeOfBasis_conjTranspose, spinOneChangeOfBasis_eq, one_fin3_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp
     simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons])
  all_goals
    first | ring1 | (ring_nf; rw [sqrt_two_sq]; first | ring1 | (rw [Complex.I_sq]; ring))

/-- Unitary representation of `R ∈ SO(3)` on the spin-1 space `ℂ³`: `Cᴴ R C`. -/
def spinOneOfSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  spinOneChangeOfBasisᴴ * (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal * spinOneChangeOfBasis

/-- Definitional formula for `spinOneOfSO3`. -/
theorem spinOneOfSO3_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    spinOneOfSO3 R =
      spinOneChangeOfBasisᴴ * (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
        spinOneChangeOfBasis := by rfl

/-- For every `R ∈ SO(3)`, `spinOneOfSO3 R` belongs to `U(3)`. -/
theorem spinOneOfSO3_mem_unitaryGroup (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    spinOneOfSO3 R ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hC := spinOneChangeOfBasis_mem_unitaryGroup
  have hCC : spinOneChangeOfBasis * spinOneChangeOfBasisᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hC
  have hCC' : spinOneChangeOfBasisᴴ * spinOneChangeOfBasis = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hC
  have hRR : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1
  have hRR_C : (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
      ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)ᴴ = 1 := by
    have hconj : ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)ᴴ =
        ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).map Complex.ofReal := by
      ext i j; simp [Matrix.conjTranspose_apply]
    have hmul : (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
        ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).map Complex.ofReal =
        ((R : Matrix (Fin 3) (Fin 3) ℝ) *
          (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hconj, hmul, hRR]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, spinOneOfSO3_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (spinOneChangeOfBasisᴴ * (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
          spinOneChangeOfBasis) *
        (spinOneChangeOfBasisᴴ * (((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)ᴴ *
          spinOneChangeOfBasis))
      = spinOneChangeOfBasisᴴ * (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
          (spinOneChangeOfBasis * spinOneChangeOfBasisᴴ) *
          ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)ᴴ * spinOneChangeOfBasis := by
          simp only [Matrix.mul_assoc]
    _ = spinOneChangeOfBasisᴴ *
          ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
            ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)ᴴ) * spinOneChangeOfBasis := by
          rw [hCC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hRR_C, Matrix.mul_one, hCC']

private lemma so3_cross_basis (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let M := (R : Matrix (Fin 3) (Fin 3) ℝ)
    (fun i ↦ M i 0) ⨯₃ (fun i ↦ M i 1) = (fun i ↦ M i 2) ∧
      (fun i ↦ M i 1) ⨯₃ (fun i ↦ M i 2) = (fun i ↦ M i 0) ∧
      (fun i ↦ M i 2) ⨯₃ (fun i ↦ M i 0) = (fun i ↦ M i 1) := by
  intro M
  have h1 : Mᵀ * M = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1
  have h2 : M * Mᵀ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1
  have hdet : M.det = 1 := R.2.2
  have hent_diag (i : Fin 3) : M 0 i * M 0 i + M 1 i * M 1 i + M 2 i * M 2 i = 1 := by
    have h := congrFun (congrFun h1 i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] using h
  have hent_off {i j : Fin 3} (hij : i ≠ j) :
      M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j = 0 := by
    have h := congrFun (congrFun h1 i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hij,
      Fin.sum_univ_three] using h
  have hdet' : M 0 0 * (M 1 1 * M 2 2 - M 2 1 * M 1 2) -
      M 0 1 * (M 1 0 * M 2 2 - M 2 0 * M 1 2) +
      M 0 2 * (M 1 0 * M 2 1 - M 2 0 * M 1 1) = 1 := by
    rw [Matrix.det_fin_three] at hdet; linear_combination hdet
  have solve (w : Fin 3 → ℝ) (hw : Mᵀ *ᵥ w = 0) : w = 0 := by
    calc w = (M * Mᵀ) *ᵥ w := by rw [h2, Matrix.one_mulVec]
      _ = M *ᵥ (Mᵀ *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  refine ⟨?_, ?_, ?_⟩
  · refine sub_eq_zero.mp (solve _ ?_)
    ext i; fin_cases i <;>
      (dsimp [Matrix.mulVec, dotProduct, cross_apply]; rw [Fin.sum_univ_three]; dsimp)
    · linear_combination -(hent_off (by decide : (0 : Fin 3) ≠ 2))
    · linear_combination -(hent_off (by decide : (1 : Fin 3) ≠ 2))
    · linear_combination hdet' - hent_diag 2
  · refine sub_eq_zero.mp (solve _ ?_)
    ext i; fin_cases i <;>
      (dsimp [Matrix.mulVec, dotProduct, cross_apply]; rw [Fin.sum_univ_three]; dsimp)
    · linear_combination hdet' - hent_diag 0
    · linear_combination -(hent_off (by decide : (1 : Fin 3) ≠ 0))
    · linear_combination -(hent_off (by decide : (2 : Fin 3) ≠ 0))
  · refine sub_eq_zero.mp (solve _ ?_)
    ext i; fin_cases i <;>
      (dsimp [Matrix.mulVec, dotProduct, cross_apply]; rw [Fin.sum_univ_three]; dsimp)
    · linear_combination -(hent_off (by decide : (0 : Fin 3) ≠ 1))
    · linear_combination hdet' - hent_diag 1
    · linear_combination -(hent_off (by decide : (2 : Fin 3) ≠ 1))

private lemma so3_mulVec_cross (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (u ⨯₃ v) =
      ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ⨯₃ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) := by
  have hcb := so3_cross_basis R
  ext k
  have hc0 := congrFun hcb.1 k
  have hc1 := congrFun hcb.2.1 k
  have hc2 := congrFun hcb.2.2 k
  fin_cases k <;>
    (dsimp [Matrix.mulVec, dotProduct, cross_apply] at hc0 hc1 hc2 ⊢
     simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ⊢) <;>
    linear_combination -((u 0 * v 1 - u 1 * v 0) * hc0 +
      (u 1 * v 2 - u 2 * v 1) * hc1 + (u 2 * v 0 - u 0 * v 2) * hc2)

private def adjointRepMat (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![0, -Complex.I * (x 2 : ℂ), Complex.I * (x 1 : ℂ)],
      ![Complex.I * (x 2 : ℂ), 0, -Complex.I * (x 0 : ℂ)],
      ![-Complex.I * (x 1 : ℂ), Complex.I * (x 0 : ℂ), 0]]

private lemma spinOneChangeOfBasis_conj_adjointRepMat (x : Fin 3 → ℝ) :
    spinOneChangeOfBasisᴴ * adjointRepMat x * spinOneChangeOfBasis = spinOneRep x := by
  rw [spinOneChangeOfBasis_conjTranspose, spinOneChangeOfBasis_eq, adjointRepMat, spinOneRep_def,
    Fin.sum_univ_three, spinOne_entries.1, spinOne_entries.2.1, spinOne_entries.2.2,
    ofReal_inv_sqrt_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_three]; dsimp; push_cast
     first | ring1 | { ring_nf; rw [Complex.I_sq]; ring } |
       { ring_nf; rw [sqrt_two_sq]; ring } |
       { ring_nf; rw [sqrt_two_sq, Complex.I_sq]; ring })

private lemma adjointRepMat_mulVec_ofReal (x y : Fin 3 → ℝ) :
    adjointRepMat x *ᵥ (fun i ↦ (y i : ℂ)) =
      fun i ↦ Complex.I * ((x ⨯₃ y) i : ℂ) := by
  ext i; fin_cases i <;>
    (dsimp [adjointRepMat, Matrix.mulVec, dotProduct, cross_apply]
     rw [Fin.sum_univ_three]; dsimp; push_cast; ring)

/-- `SO(3)` equivariance of `spinOneRep` under conjugation by `spinOneOfSO3 R`. -/
theorem spinOneOfSO3_conj_spinOneRep (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    spinOneOfSO3 R * spinOneRep x * (spinOneOfSO3 R)ᴴ =
      spinOneRep ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by
  have hC := spinOneChangeOfBasis_mem_unitaryGroup
  have hCC : spinOneChangeOfBasis * spinOneChangeOfBasisᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hC
  have hRR : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1
  let RC : Matrix (Fin 3) (Fin 3) ℂ := (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal
  have hR_conj :
      RC * adjointRepMat x * RCᴴ = adjointRepMat ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by
    ext i j
    let ej : Fin 3 → ℝ := Pi.single j 1
    let ejC : Fin 3 → ℂ := fun k ↦ (ej k : ℂ)
    have hid :
        (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ej) = ej := by
      rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
    have hcross := so3_mulVec_cross R x ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ej)
    rw [hid] at hcross
    have hRC_ej : RCᴴ *ᵥ ejC = fun k ↦ (((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ej) k : ℂ) := by
      ext k
      simp [RC, ejC, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.conjTranspose_apply]
    have hRC_mulVec : (RC *ᵥ fun k ↦ Complex.I * ((x ⨯₃
          ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ej)) k : ℂ)) =
        fun k ↦ Complex.I * (((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          (x ⨯₃ ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ej))) k : ℂ) := by
      ext k; simp [RC, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hv_fn : (RC * adjointRepMat x * RCᴴ) *ᵥ ejC =
        adjointRepMat ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) *ᵥ ejC := by
      calc (RC * adjointRepMat x * RCᴴ) *ᵥ ejC
          = RC *ᵥ (adjointRepMat x *ᵥ (RCᴴ *ᵥ ejC)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = RC *ᵥ (fun k ↦ Complex.I * ((x ⨯₃
              ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ej)) k : ℂ)) := by
              rw [hRC_ej, adjointRepMat_mulVec_ofReal]
        _ = fun k ↦ Complex.I * (((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              (x ⨯₃ ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ej))) k : ℂ) := hRC_mulVec
        _ = fun k ↦ Complex.I * ((((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) ⨯₃ ej) k : ℂ) := by
              rw [hcross]
        _ = adjointRepMat ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) *ᵥ ejC :=
              (adjointRepMat_mulVec_ofReal _ _).symm
    have hvi := congrFun hv_fn i
    have hejC : ejC = Pi.single j (1 : ℂ) := by
      ext k; by_cases hk : k = j <;> simp [ejC, ej, hk]
    rw [hejC] at hvi
    simpa [Matrix.mulVec_single] using hvi
  rw [← spinOneChangeOfBasis_conj_adjointRepMat x,
    ← spinOneChangeOfBasis_conj_adjointRepMat ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)]
  rw [spinOneOfSO3_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (spinOneChangeOfBasisᴴ * RC * spinOneChangeOfBasis) *
        (spinOneChangeOfBasisᴴ * adjointRepMat x * spinOneChangeOfBasis) *
        (spinOneChangeOfBasisᴴ * (RCᴴ * spinOneChangeOfBasis))
      = spinOneChangeOfBasisᴴ * RC * (spinOneChangeOfBasis * spinOneChangeOfBasisᴴ) *
          adjointRepMat x * (spinOneChangeOfBasis * spinOneChangeOfBasisᴴ) * RCᴴ *
          spinOneChangeOfBasis := by simp only [Matrix.mul_assoc]
    _ = spinOneChangeOfBasisᴴ * (RC * adjointRepMat x * RCᴴ) * spinOneChangeOfBasis := by
          rw [hCC, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = spinOneChangeOfBasisᴴ * adjointRepMat ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) *
          spinOneChangeOfBasis := by rw [hR_conj]

/-! ### 2. Canonical Spin-1 Pair `(A_φ, J₃^{(1)})` and Rank-8 Recovery -/

/-- Canonical first spin-1 observable `A_φ = cos φ · J₃^{(1)} + sin φ · J₁^{(1)}` in the
`xz`-plane. -/
def spinOneObsA (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Real.cos φ : ℂ) • spinOne 2 + (Real.sin φ : ℂ) • spinOne 0

/-- Definitional formula for `spinOneObsA`. -/
theorem spinOneObsA_def (φ : ℝ) :
    spinOneObsA φ = (Real.cos φ : ℂ) • spinOne 2 + (Real.sin φ : ℂ) • spinOne 0 := by rfl

/-- `spinOneObsA φ` equals `spinOneRep ![sin φ, 0, cos φ]`. -/
theorem spinOneObsA_eq_spinOneRep (φ : ℝ) :
    spinOneObsA φ = spinOneRep ![Real.sin φ, 0, Real.cos φ] := by
  rw [spinOneObsA_def, spinOneRep_def, Fin.sum_univ_three]
  simp [add_comm]

/-- `spinOneObsA φ` is Hermitian for every angle `φ : ℝ`. -/
theorem isHermitian_spinOneObsA (φ : ℝ) : (spinOneObsA φ).IsHermitian := by
  rw [spinOneObsA_eq_spinOneRep]; exact isHermitian_spinOneRep _

private lemma unitaryExp_spinOne_one_conjTranspose_apply (φ : ℝ) (i j : Fin 3) :
    (unitaryExp (spinOne 1) φ)ᴴ i j = unitaryExp (spinOne 1) φ j i := by
  rw [Matrix.conjTranspose_apply, unitaryExp_spinOne_one_trig]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Complex.star_def, map_add, map_mul, map_neg, map_one, map_ofNat, Complex.conj_ofReal]

private lemma unitaryExp_spinOne_one_conj_spinOne_two (φ : ℝ) :
    unitaryExp (spinOne 1) φ * spinOne 2 * (unitaryExp (spinOne 1) φ)ᴴ = spinOneObsA φ := by
  ext i j
  simp only [Matrix.mul_apply, unitaryExp_spinOne_one_conjTranspose_apply]
  rw [unitaryExp_spinOne_one_trig, spinOneObsA_def, spinOne_entries.2.2, spinOne_entries.1,
    ofReal_inv_sqrt_two]
  fin_cases i <;> fin_cases j <;>
    (dsimp
     simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
     push_cast; ring1)

/-- Distinct eigenvalues of `spinOneObsA φ` are `{1, 0, -1}` for every `φ : ℝ`. -/
theorem eigenvalueFinset_spinOneObsA (φ : ℝ) :
    (isHermitian_spinOneObsA φ).eigenvalueFinset = {1, 0, -1} := by
  let V := unitaryExp (spinOne 1) φ
  have hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    unitaryExp_mem_unitaryGroup (isHermitian_spinOne 1) φ
  have hVVh : V * Vᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hV
  have hVhV : Vᴴ * V = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hV
  have hconj : V * spinOne 2 * Vᴴ = spinOneObsA φ := unitaryExp_spinOne_one_conj_spinOne_two φ
  rw [← eigenvalueFinset_spinOne 2]
  ext μ
  rw [(isHermitian_spinOneObsA φ).mem_eigenvalueFinset_iff_exists_eigenvector,
    (isHermitian_spinOne 2).mem_eigenvalueFinset_iff_exists_eigenvector]
  constructor
  · rintro ⟨w, hw0, hw⟩
    refine ⟨Vᴴ *ᵥ w, fun h ↦ hw0 ?_, ?_⟩
    · calc w = (V * Vᴴ) *ᵥ w := by rw [hVVh, Matrix.one_mulVec]
        _ = V *ᵥ (Vᴴ *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h, Matrix.mulVec_zero]
    · calc spinOne 2 *ᵥ (Vᴴ *ᵥ w)
          = (Vᴴ * V) *ᵥ (spinOne 2 *ᵥ (Vᴴ *ᵥ w)) := by rw [hVhV, Matrix.one_mulVec]
        _ = Vᴴ *ᵥ ((V * spinOne 2 * Vᴴ) *ᵥ w) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Vᴴ *ᵥ ((μ : ℂ) • w) := by rw [hconj, hw]; rfl
        _ = (μ : ℂ) • (Vᴴ *ᵥ w) := Matrix.mulVec_smul _ _ _
  · rintro ⟨v, hv0, hv⟩
    refine ⟨V *ᵥ v, fun h ↦ hv0 ?_, ?_⟩
    · calc v = (Vᴴ * V) *ᵥ v := by rw [hVhV, Matrix.one_mulVec]
        _ = Vᴴ *ᵥ (V *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h, Matrix.mulVec_zero]
    · rw [← hconj]
      calc (V * spinOne 2 * Vᴴ) *ᵥ (V *ᵥ v)
          = V *ᵥ (spinOne 2 *ᵥ ((Vᴴ * V) *ᵥ v)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V *ᵥ ((μ : ℂ) • v) := by rw [hVhV, Matrix.one_mulVec, hv]; rfl
        _ = (μ : ℂ) • (V *ᵥ v) := Matrix.mulVec_smul _ _ _

/-- Spectral projections of `spinOneObsA φ` onto `{1, 0, -1}` are conjugated from `spinOne 2`
by `unitaryExp (spinOne 1) φ`. -/
theorem eigenvalueProj_spinOneObsA (φ : ℝ) :
    let V := unitaryExp (spinOne 1) φ
    (isHermitian_spinOneObsA φ).eigenvalueProj 1 =
        V * (isHermitian_spinOne 2).eigenvalueProj 1 * Vᴴ ∧
      (isHermitian_spinOneObsA φ).eigenvalueProj 0 =
        V * (isHermitian_spinOne 2).eigenvalueProj 0 * Vᴴ ∧
      (isHermitian_spinOneObsA φ).eigenvalueProj (-1) =
        V * (isHermitian_spinOne 2).eigenvalueProj (-1) * Vᴴ := by
  intro V
  have hA := isHermitian_spinOneObsA φ
  have heig := eigenvalueFinset_spinOneObsA φ
  have h10 : (1 : ℝ) ∉ ({0, -1} : Finset ℝ) := by norm_num
  have h01 : (0 : ℝ) ≠ -1 := by norm_num
  have hsum1 := hA.sum_eigenvalueProj
  rw [heig, Finset.sum_insert h10, Finset.sum_pair h01] at hsum1
  have hsum2 := hA.sum_smul_eigenvalueProj
  rw [heig, Finset.sum_insert h10, Finset.sum_pair h01] at hsum2
  have hmul := congrArg (spinOneObsA φ * ·) hsum2
  simp only [mul_add, mul_smul_comm, hA.mul_eigenvalueProj] at hmul
  have hAlg :
      hA.eigenvalueProj 1 = ((1 / 2 : ℝ) : ℂ) • (spinOneObsA φ * spinOneObsA φ + spinOneObsA φ) ∧
      hA.eigenvalueProj 0 = 1 - spinOneObsA φ * spinOneObsA φ ∧
      hA.eigenvalueProj (-1) =
        ((1 / 2 : ℝ) : ℂ) • (spinOneObsA φ * spinOneObsA φ - spinOneObsA φ) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · ext a b
        have h1 := congrFun (congrFun hsum1 a) b
        have h2 := congrFun (congrFun hsum2 a) b
        have h3 := congrFun (congrFun hmul a) b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          at h1 h2 h3 ⊢
        push_cast at h1 h2 h3 ⊢
        first
        | linear_combination (1 / 2 : ℂ) * h3 + (1 / 2 : ℂ) * h2
        | linear_combination h1 - h3
        | linear_combination (1 / 2 : ℂ) * h3 - (1 / 2 : ℂ) * h2
  have hV := unitaryExp_mem_unitaryGroup (isHermitian_spinOne 1) φ
  have hVVh : V * Vᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hV
  have hVhV : Vᴴ * V = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hV
  have hconj : spinOneObsA φ = V * spinOne 2 * Vᴴ :=
    (unitaryExp_spinOne_one_conj_spinOne_two φ).symm
  have hconj2 : spinOneObsA φ * spinOneObsA φ = V * (spinOne 2 * spinOne 2) * Vᴴ := by
    calc spinOneObsA φ * spinOneObsA φ
        = V * spinOne 2 * (Vᴴ * V) * spinOne 2 * Vᴴ := by
            rw [hconj]; simp only [Matrix.mul_assoc]
      _ = V * (spinOne 2 * spinOne 2) * Vᴴ := by
            rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hp2 := eigenvalueProj_spinOne 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hAlg.1, hp2.1, hconj2, hconj, mul_smul_comm, smul_mul_assoc, ← add_mul, ← mul_add]
  · rw [hAlg.2.1, hp2.2.1, hconj2, mul_sub, sub_mul, Matrix.mul_one, hVVh]
  · rw [hAlg.2.2, hp2.2.2, hconj2, hconj, mul_smul_comm, smul_mul_assoc, ← sub_mul, ← mul_sub]

/-- Closed-form matrix exponential `e^{-i s A_φ}` via conjugation by `e^{-i φ J₂^{(1)}}`. -/
theorem unitaryExp_spinOneObsA (φ s : ℝ) :
    unitaryExp (spinOneObsA φ) s =
      unitaryExp (spinOne 1) φ * unitaryExp (spinOne 2) s * (unitaryExp (spinOne 1) φ)ᴴ := by
  have hV := unitaryExp_mem_unitaryGroup (isHermitian_spinOne 1) φ
  rw [← unitaryExp_spinOne_one_conj_spinOne_two φ, unitaryExp_conj_unitary hV (spinOne 2) s]

/-- Joint spectral weight matrix `E_{A_φ}(α₁) * E_{J₃}(α₂)` at phase-space point `α ∈ ℝ²`. -/
def kdSpinOneCanonWeight (φ : ℝ) (α : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℂ :=
  (isHermitian_spinOneObsA φ).eigenvalueProj (α.ofLp 0) *
    (isHermitian_spinOne 2).eigenvalueProj (α.ofLp 1)

/-- Definitional formula for `kdSpinOneCanonWeight`. -/
theorem kdSpinOneCanonWeight_def (φ : ℝ) (α : EuclideanSpace ℝ (Fin 2)) :
    kdSpinOneCanonWeight φ α =
      (isHermitian_spinOneObsA φ).eigenvalueProj (α.ofLp 0) *
        (isHermitian_spinOne 2).eigenvalueProj (α.ofLp 1) := by rfl

/-- Scalar Kirkwood-Dirac delta-weight `K^{φ(1)}_ρ(α) = Tr[kdSpinOneCanonWeight φ α * ρ]`. -/
def kdSpinOneCanonCoeff (φ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ)
    (α : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (kdSpinOneCanonWeight φ α * ρ).trace

/-- Definitional formula for `kdSpinOneCanonCoeff`. -/
theorem kdSpinOneCanonCoeff_def (φ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ)
    (α : EuclideanSpace ℝ (Fin 2)) :
    kdSpinOneCanonCoeff φ ρ α = (kdSpinOneCanonWeight φ α * ρ).trace := by rfl

private lemma sum_spinOnePossibleValues {M : Type*} [AddCommMonoid M]
    (f : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ α ∈ spinOnePossibleValues, f α =
      f (phaseVec2 1 1) + f (phaseVec2 1 0) + f (phaseVec2 1 (-1)) +
        f (phaseVec2 0 1) + f (phaseVec2 0 0) + f (phaseVec2 0 (-1)) +
        f (phaseVec2 (-1) 1) + f (phaseVec2 (-1) 0) + f (phaseVec2 (-1) (-1)) := by
  have hs : spinOnePossibleValues =
      ({phaseVec2 1 1, phaseVec2 1 0, phaseVec2 1 (-1), phaseVec2 0 1, phaseVec2 0 0,
        phaseVec2 0 (-1), phaseVec2 (-1) 1, phaseVec2 (-1) 0, phaseVec2 (-1) (-1)} :
        Finset (EuclideanSpace ℝ (Fin 2))) := by
    ext p; rw [mem_spinOnePossibleValues_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hs,
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num),
    Finset.sum_pair (by simp only [ne_eq, phaseVec2_inj]; norm_num)]
  abel

/-- Plane-wave spectral decomposition of `kirkwoodDiracHashedOp2 (spinOneObsA φ) (spinOne 2)` over
the nine-point set `spinOnePossibleValues`. -/
theorem kirkwoodDiracHashedOp2_spinOneObsA_z_eq_planeWave_sum (φ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    kirkwoodDiracHashedOp2 (spinOneObsA φ) (spinOne 2) p =
      ∑ α ∈ spinOnePossibleValues,
        Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • kdSpinOneCanonWeight φ α := by
  rw [kirkwoodDiracHashedOp2_apply,
    unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinOneObsA φ),
    unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinOne 2),
    eigenvalueFinset_spinOneObsA φ, eigenvalueFinset_spinOne 2,
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num),
    sum_spinOnePossibleValues]
  have hexp (x y : ℝ) :
      Complex.exp (-Complex.I * (p.ofLp 0 : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (p.ofLp 1 : ℂ) * (y : ℂ)) =
        Complex.exp (-Complex.I * (⟪p, phaseVec2 x y⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add]
    have hp : ⟪p, phaseVec2 x y⟫_ℝ = p.ofLp 0 * x + p.ofLp 1 * y := by
      conv_lhs => rw [← phaseVec2_eta p]
      exact inner_phaseVec2 _ _ _ _
    rw [hp]; congr 1; push_cast; ring
  simp only [add_mul, mul_add, smul_mul_smul_comm, hexp, kdSpinOneCanonWeight_def,
    phaseVec2_ofLp_zero, phaseVec2_ofLp_one]
  abel

/-- Discrete Dirac-delta expansion of the Kirkwood-Dirac distribution for `(spinOneObsA φ,
spinOne 2)` over `spinOnePossibleValues`. -/
theorem kirkwoodDiracDist2_spinOne_canonical_eq_sum (φ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    kirkwoodDiracDist2 (spinOneObsA φ) (spinOne 2) ρ =
      ∑ α ∈ spinOnePossibleValues,
        kdSpinOneCanonCoeff φ ρ α • TemperedDistribution.delta α := by
  rw [kirkwoodDiracDist2_def]
  exact qjpd_eq_sum_delta_of_planeWave_sum spinOnePossibleValues (kdSpinOneCanonWeight φ)
    (kirkwoodDiracHashedOp2_spinOneObsA_z_eq_planeWave_sum φ) ρ

private lemma eigenvalueProj_spinOne_two_entries :
    (isHermitian_spinOne 2).eigenvalueProj 1 = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]] ∧
      (isHermitian_spinOne 2).eigenvalueProj 0 =
        Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]] ∧
      (isHermitian_spinOne 2).eigenvalueProj (-1) =
        Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]] := by
  have hp := eigenvalueProj_spinOne 2
  refine ⟨?_, ?_, ?_⟩ <;>
    · first | rw [hp.1] | rw [hp.2.1] | rw [hp.2.2]
      rw [spinOne_entries.2.2]
      ext a b; fin_cases a <;> fin_cases b <;>
        (dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_three]; dsimp; push_cast; norm_num)

private lemma kdSpinOneCanonCoeff_eq_mul (φ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ)
    (μ ν : ℝ) (m n : Fin 3)
    (hm : (isHermitian_spinOneObsA φ).eigenvalueProj μ =
      unitaryExp (spinOne 1) φ * Matrix.of (fun i j ↦ if i = m ∧ j = m then 1 else 0) *
        (unitaryExp (spinOne 1) φ)ᴴ)
    (hn : (isHermitian_spinOne 2).eigenvalueProj ν =
      Matrix.of (fun i j ↦ if i = n ∧ j = n then 1 else 0)) :
    kdSpinOneCanonCoeff φ ρ (phaseVec2 μ ν) =
      unitaryExp (spinOne 1) φ n m * ∑ i : Fin 3, unitaryExp (spinOne 1) φ i m * ρ n i := by
  have hreal := unitaryExp_spinOne_one_conjTranspose_apply φ
  rw [kdSpinOneCanonCoeff_def, kdSpinOneCanonWeight_def, phaseVec2_ofLp_zero,
    phaseVec2_ofLp_one, hm, hn, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hreal, Matrix.of_apply]
  have hstep1 (i x_2 : Fin 3) :
      (∑ x_3 : Fin 3, unitaryExp (spinOne 1) φ i x_3 *
          if x_3 = m ∧ x_2 = m then 1 else 0) =
        if x_2 = m then unitaryExp (spinOne 1) φ i m else 0 := by
    by_cases hx : x_2 = m
    · rw [hx, Finset.sum_eq_single m (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ m) h)]
      simp
    · simp [hx]
  have hstep2 (i x_1 : Fin 3) :
      (∑ x_2 : Fin 3,
          (∑ x_3 : Fin 3, unitaryExp (spinOne 1) φ i x_3 *
            if x_3 = m ∧ x_2 = m then 1 else 0) * unitaryExp (spinOne 1) φ x_1 x_2) =
        unitaryExp (spinOne 1) φ i m * unitaryExp (spinOne 1) φ x_1 m := by
    simp_rw [hstep1]
    rw [Finset.sum_eq_single m (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp
  simp_rw [hstep2]
  have hstep3 (i x : Fin 3) :
      (∑ x_1 : Fin 3,
          unitaryExp (spinOne 1) φ i m * unitaryExp (spinOne 1) φ x_1 m *
            if x_1 = n ∧ x = n then 1 else 0) =
        if x = n then unitaryExp (spinOne 1) φ i m * unitaryExp (spinOne 1) φ n m else 0 := by
    by_cases hx : x = n
    · rw [hx, Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ n) h)]
      simp
    · simp [hx]
  simp_rw [hstep3]
  have hstep4 (i : Fin 3) :
      (∑ x : Fin 3,
          (if x = n then unitaryExp (spinOne 1) φ i m * unitaryExp (spinOne 1) φ n m else 0) *
            ρ x i) =
        unitaryExp (spinOne 1) φ n m * (unitaryExp (spinOne 1) φ i m * ρ n i) := by
    rw [Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ n) h)]
    simp; ring
  simp_rw [hstep4, ← Finset.mul_sum]

private lemma proj0_eq :
    Matrix.of ![![(1 : ℂ), 0, 0], ![0, 0, 0], ![0, 0, 0]] =
      Matrix.of (fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma proj1_eq :
    Matrix.of ![![(0 : ℂ), 0, 0], ![0, 1, 0], ![0, 0, 0]] =
      Matrix.of (fun i j : Fin 3 ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma proj2_eq :
    Matrix.of ![![(0 : ℂ), 0, 0], ![0, 0, 0], ![0, 0, 1]] =
      Matrix.of (fun i j : Fin 3 ↦ if i = 2 ∧ j = 2 then (1 : ℂ) else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma complex_cos_sq_eq (φ : ℝ) :
    Complex.cos (φ : ℂ) ^ 2 = 1 - Complex.sin (φ : ℂ) ^ 2 := by
  linear_combination Complex.cos_sq_add_sin_sq (φ : ℂ)

private lemma sqrt_two_cube : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
  rw [pow_succ, sqrt_two_sq]

/-- Explicit `(1, 1)` Kirkwood-Dirac coefficient `K^{φ(1)}_{++}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_pp (φ a b c d f g h k : ℝ) :
    let cP : ℝ := ((1 + Real.cos φ) / 2) ^ 2
    let s : ℝ := Real.sin φ ^ 2 / 2
    let qP : ℝ := Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 1 1) =
      (cP : ℂ) * (a : ℂ) + (qP : ℂ) * ((b : ℂ) - Complex.I * (c : ℂ)) +
        ((s / 2 : ℝ) : ℂ) * ((d : ℂ) - Complex.I * (f : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ 1 1 0 0 (by rw [hpA.1, hpZ.1, proj0_eq])
    (by rw [hpZ.1, proj0_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [complex_cos_sq_eq, sqrt_two_sq]; ring

/-- Explicit `(1, 0)` Kirkwood-Dirac coefficient `K^{φ(1)}_{+0}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_pz (φ a b c d f g h k : ℝ) :
    let s : ℝ := Real.sin φ ^ 2 / 2
    let qP : ℝ := Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)
    let qM : ℝ := Real.sin φ * (1 - Real.cos φ) / (2 * Real.sqrt 2)
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 1 0) =
      (s : ℂ) * ((1 - a - g : ℝ) : ℂ) + (qP : ℂ) * ((b : ℂ) + Complex.I * (c : ℂ)) +
        (qM : ℂ) * ((h : ℂ) - Complex.I * (k : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ 1 0 0 1 (by rw [hpA.1, hpZ.1, proj0_eq])
    (by rw [hpZ.2.1, proj1_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [sqrt_two_cube, sqrt_two_sq]; ring

/-- Explicit `(1, -1)` Kirkwood-Dirac coefficient `K^{φ(1)}_{+-}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_pm (φ a b c d f g h k : ℝ) :
    let cM : ℝ := ((1 - Real.cos φ) / 2) ^ 2
    let s : ℝ := Real.sin φ ^ 2 / 2
    let qM : ℝ := Real.sin φ * (1 - Real.cos φ) / (2 * Real.sqrt 2)
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 1 (-1)) =
      (cM : ℂ) * (g : ℂ) + ((s / 2 : ℝ) : ℂ) * ((d : ℂ) + Complex.I * (f : ℂ)) +
        (qM : ℂ) * ((h : ℂ) + Complex.I * (k : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ 1 (-1) 0 2 (by rw [hpA.1, hpZ.1, proj0_eq])
    (by rw [hpZ.2.2, proj2_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [complex_cos_sq_eq, sqrt_two_sq]; ring

/-- Explicit `(0, 1)` Kirkwood-Dirac coefficient `K^{φ(1)}_{0+}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_zp (φ a b c d f g h k : ℝ) :
    let s : ℝ := Real.sin φ ^ 2 / 2
    let p : ℝ := Real.sin φ * Real.cos φ / Real.sqrt 2
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 0 1) =
      (s : ℂ) * (a : ℂ) - (p : ℂ) * ((b : ℂ) - Complex.I * (c : ℂ)) -
        (s : ℂ) * ((d : ℂ) - Complex.I * (f : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ 0 1 1 0 (by rw [hpA.2.1, hpZ.2.1, proj1_eq])
    (by rw [hpZ.1, proj0_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [sqrt_two_cube, sqrt_two_sq]; ring

/-- Explicit `(0, 0)` Kirkwood-Dirac coefficient `K^{φ(1)}_{00}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_zz (φ a b c d f g h k : ℝ) :
    let c0 : ℝ := Real.cos φ ^ 2
    let p : ℝ := Real.sin φ * Real.cos φ / Real.sqrt 2
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 0 0) =
      (c0 : ℂ) * ((1 - a - g : ℝ) : ℂ) - (p : ℂ) * ((b : ℂ) + Complex.I * (c : ℂ)) +
        (p : ℂ) * ((h : ℂ) - Complex.I * (k : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ 0 0 1 1 (by rw [hpA.2.1, hpZ.2.1, proj1_eq])
    (by rw [hpZ.2.1, proj1_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [sqrt_two_sq]; ring

/-- Explicit `(0, -1)` Kirkwood-Dirac coefficient `K^{φ(1)}_{0-}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_zm (φ a b c d f g h k : ℝ) :
    let s : ℝ := Real.sin φ ^ 2 / 2
    let p : ℝ := Real.sin φ * Real.cos φ / Real.sqrt 2
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 0 (-1)) =
      (s : ℂ) * (g : ℂ) - (s : ℂ) * ((d : ℂ) + Complex.I * (f : ℂ)) +
        (p : ℂ) * ((h : ℂ) + Complex.I * (k : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ 0 (-1) 1 2 (by rw [hpA.2.1, hpZ.2.1, proj1_eq])
    (by rw [hpZ.2.2, proj2_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [sqrt_two_cube, sqrt_two_sq]; ring

/-- Explicit `(-1, 1)` Kirkwood-Dirac coefficient `K^{φ(1)}_{-+}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_mp (φ a b c d f g h k : ℝ) :
    let cM : ℝ := ((1 - Real.cos φ) / 2) ^ 2
    let s : ℝ := Real.sin φ ^ 2 / 2
    let qM : ℝ := Real.sin φ * (1 - Real.cos φ) / (2 * Real.sqrt 2)
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 (-1) 1) =
      (cM : ℂ) * (a : ℂ) - (qM : ℂ) * ((b : ℂ) - Complex.I * (c : ℂ)) +
        ((s / 2 : ℝ) : ℂ) * ((d : ℂ) - Complex.I * (f : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ (-1) 1 2 0 (by rw [hpA.2.2, hpZ.2.2, proj2_eq])
    (by rw [hpZ.1, proj0_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [complex_cos_sq_eq, sqrt_two_sq]; ring

/-- Explicit `(-1, 0)` Kirkwood-Dirac coefficient `K^{φ(1)}_{-0}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_mz (φ a b c d f g h k : ℝ) :
    let s : ℝ := Real.sin φ ^ 2 / 2
    let qP : ℝ := Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)
    let qM : ℝ := Real.sin φ * (1 - Real.cos φ) / (2 * Real.sqrt 2)
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0) =
      (s : ℂ) * ((1 - a - g : ℝ) : ℂ) - (qM : ℂ) * ((b : ℂ) + Complex.I * (c : ℂ)) -
        (qP : ℂ) * ((h : ℂ) - Complex.I * (k : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ (-1) 0 2 1 (by rw [hpA.2.2, hpZ.2.2, proj2_eq])
    (by rw [hpZ.2.1, proj1_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [sqrt_two_cube, sqrt_two_sq]; ring

/-- Explicit `(-1, -1)` Kirkwood-Dirac coefficient `K^{φ(1)}_{--}` on `densityMat3D`. -/
theorem kdSpinOneCanonCoeff_mm (φ a b c d f g h k : ℝ) :
    let cP : ℝ := ((1 + Real.cos φ) / 2) ^ 2
    let s : ℝ := Real.sin φ ^ 2 / 2
    let qP : ℝ := Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)
    kdSpinOneCanonCoeff φ (densityMat3D a b c d f g h k) (phaseVec2 (-1) (-1)) =
      (cP : ℂ) * (g : ℂ) + ((s / 2 : ℝ) : ℂ) * ((d : ℂ) + Complex.I * (f : ℂ)) -
        (qP : ℂ) * ((h : ℂ) + Complex.I * (k : ℂ)) := by
  dsimp only
  have hpA := eigenvalueProj_spinOneObsA φ
  have hpZ := eigenvalueProj_spinOne_two_entries
  rw [kdSpinOneCanonCoeff_eq_mul φ _ (-1) (-1) 2 2 (by rw [hpA.2.2, hpZ.2.2, proj2_eq])
    (by rw [hpZ.2.2, proj2_eq]), unitaryExp_spinOne_one_trig, densityMat3D_def]
  have hsq2 := sqrt_two_complex_ne_zero
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  push_cast; field_simp [hsq2]; ring_nf; rw [complex_cos_sq_eq, sqrt_two_sq]; ring

/-- Repaired `18 × 8` real transformation matrix `T^φ` mapping `(a, g, b, c, d, f, h, k)ᵀ` to the
real and imaginary parts of the nine canonical Kirkwood-Dirac coefficients (minus `K₀^φ`). -/
def spinOneOtherKDMatrix (φ : ℝ) : Matrix (Fin 18) (Fin 8) ℝ :=
  let c0 := Real.cos φ ^ 2
  let cP := ((1 + Real.cos φ) / 2) ^ 2
  let cM := ((1 - Real.cos φ) / 2) ^ 2
  let s := Real.sin φ ^ 2 / 2
  let p := Real.sin φ * Real.cos φ / Real.sqrt 2
  let qP := Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)
  let qM := Real.sin φ * (1 - Real.cos φ) / (2 * Real.sqrt 2)
  Matrix.of
    ![![cP, 0, qP, 0, s / 2, 0, 0, 0], ![0, 0, 0, -qP, 0, -s / 2, 0, 0],
      ![-s, -s, qP, 0, 0, 0, qM, 0], ![0, 0, 0, qP, 0, 0, 0, -qM],
      ![0, cM, 0, 0, s / 2, 0, qM, 0], ![0, 0, 0, 0, 0, s / 2, 0, qM],
      ![s, 0, -p, 0, -s, 0, 0, 0], ![0, 0, 0, p, 0, s, 0, 0],
      ![-c0, -c0, -p, 0, 0, 0, p, 0], ![0, 0, 0, -p, 0, 0, 0, -p],
      ![0, s, 0, 0, -s, 0, p, 0], ![0, 0, 0, 0, 0, -s, 0, p],
      ![cM, 0, -qM, 0, s / 2, 0, 0, 0], ![0, 0, 0, qM, 0, -s / 2, 0, 0],
      ![-s, -s, -qM, 0, 0, 0, -qP, 0], ![0, 0, 0, -qM, 0, 0, 0, qP],
      ![0, cP, 0, 0, s / 2, 0, -qP, 0], ![0, 0, 0, 0, 0, s / 2, 0, -qP]]

/-- Definitional formula for `spinOneOtherKDMatrix`. -/
theorem spinOneOtherKDMatrix_def (φ : ℝ) :
    let c0 := Real.cos φ ^ 2
    let cP := ((1 + Real.cos φ) / 2) ^ 2
    let cM := ((1 - Real.cos φ) / 2) ^ 2
    let s := Real.sin φ ^ 2 / 2
    let p := Real.sin φ * Real.cos φ / Real.sqrt 2
    let qP := Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)
    let qM := Real.sin φ * (1 - Real.cos φ) / (2 * Real.sqrt 2)
    spinOneOtherKDMatrix φ =
      Matrix.of
        ![![cP, 0, qP, 0, s / 2, 0, 0, 0], ![0, 0, 0, -qP, 0, -s / 2, 0, 0],
          ![-s, -s, qP, 0, 0, 0, qM, 0], ![0, 0, 0, qP, 0, 0, 0, -qM],
          ![0, cM, 0, 0, s / 2, 0, qM, 0], ![0, 0, 0, 0, 0, s / 2, 0, qM],
          ![s, 0, -p, 0, -s, 0, 0, 0], ![0, 0, 0, p, 0, s, 0, 0],
          ![-c0, -c0, -p, 0, 0, 0, p, 0], ![0, 0, 0, -p, 0, 0, 0, -p],
          ![0, s, 0, 0, -s, 0, p, 0], ![0, 0, 0, 0, 0, -s, 0, p],
          ![cM, 0, -qM, 0, s / 2, 0, 0, 0], ![0, 0, 0, qM, 0, -s / 2, 0, 0],
          ![-s, -s, -qM, 0, 0, 0, -qP, 0], ![0, 0, 0, -qM, 0, 0, 0, qP],
          ![0, cP, 0, 0, s / 2, 0, -qP, 0], ![0, 0, 0, 0, 0, s / 2, 0, -qP]] := by rfl

/-- Repaired 18-component offset vector `K₀^φ` placing `cos² φ` in row 8 (`Re K^{(1)}_{00}`). -/
def spinOneOtherKDOffset (φ : ℝ) : Fin 18 → ℝ :=
  let s := Real.sin φ ^ 2 / 2
  let c0 := Real.cos φ ^ 2
  ![0, 0, s, 0, 0, 0, 0, 0, c0, 0, 0, 0, 0, 0, s, 0, 0, 0]

/-- Definitional formula for `spinOneOtherKDOffset`. -/
theorem spinOneOtherKDOffset_def (φ : ℝ) :
    let s := Real.sin φ ^ 2 / 2
    let c0 := Real.cos φ ^ 2
    spinOneOtherKDOffset φ = ![0, 0, s, 0, 0, 0, 0, 0, c0, 0, 0, 0, 0, 0, s, 0, 0, 0] := by rfl

/-- Eighteen-component real vector collecting the real and imaginary parts of the nine canonical
Kirkwood-Dirac coefficients `K^{φ(1)}`. -/
def spinOneOtherKDRowVec (φ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) : Fin 18 → ℝ :=
  ![(kdSpinOneCanonCoeff φ ρ (phaseVec2 1 1)).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 1)).im,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 0)).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 0)).im,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 (-1))).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 (-1))).im,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 1)).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 1)).im,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 0)).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 0)).im,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 (-1))).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 (-1))).im,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) 1)).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) 1)).im,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) 0)).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) 0)).im,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) (-1))).re,
    (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) (-1))).im]

/-- Definitional formula for `spinOneOtherKDRowVec`. -/
theorem spinOneOtherKDRowVec_def (φ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    spinOneOtherKDRowVec φ ρ =
      ![(kdSpinOneCanonCoeff φ ρ (phaseVec2 1 1)).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 1)).im,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 0)).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 0)).im,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 (-1))).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 1 (-1))).im,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 1)).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 1)).im,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 0)).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 0)).im,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 (-1))).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 0 (-1))).im,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) 1)).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) 1)).im,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) 0)).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) 0)).im,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) (-1))).re,
        (kdSpinOneCanonCoeff φ ρ (phaseVec2 (-1) (-1))).im] := by rfl

private lemma spinOneOtherKDMatrix_mulVec (φ a g b c d f h k : ℝ) :
    let c0 := Real.cos φ ^ 2
    let cP := ((1 + Real.cos φ) / 2) ^ 2
    let cM := ((1 - Real.cos φ) / 2) ^ 2
    let s := Real.sin φ ^ 2 / 2
    let p := Real.sin φ * Real.cos φ / Real.sqrt 2
    let qP := Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)
    let qM := Real.sin φ * (1 - Real.cos φ) / (2 * Real.sqrt 2)
    spinOneOtherKDMatrix φ *ᵥ ![a, g, b, c, d, f, h, k] =
      ![cP * a + qP * b + (s / 2) * d, -qP * c - (s / 2) * f,
        -s * a - s * g + qP * b + qM * h, qP * c - qM * k,
        cM * g + (s / 2) * d + qM * h, (s / 2) * f + qM * k,
        s * a - p * b - s * d, p * c + s * f,
        -c0 * a - c0 * g - p * b + p * h, -p * c - p * k,
        s * g - s * d + p * h, -s * f + p * k,
        cM * a - qM * b + (s / 2) * d, qM * c - (s / 2) * f,
        -s * a - s * g - qM * b - qP * h, -qM * c + qP * k,
        cP * g + (s / 2) * d - qP * h, (s / 2) * f - qP * k] := by
  ext i
  fin_cases i <;>
    (dsimp [spinOneOtherKDMatrix, Matrix.mulVec, dotProduct]; rw [fin_sum_8]; dsimp; ring)

/-- Affine matrix-vector identity `K^{φ(1)} = T^φ *ᵥ ![a, g, b, c, d, f, h, k] + K₀^φ` on
`densityMat3D a b c d f g h k`. -/
theorem spinOneOtherKDRowVec_eq_mulVec (φ a b c d f g h k : ℝ) :
    spinOneOtherKDRowVec φ (densityMat3D a b c d f g h k) =
      spinOneOtherKDMatrix φ *ᵥ ![a, g, b, c, d, f, h, k] + spinOneOtherKDOffset φ := by
  rw [spinOneOtherKDMatrix_mulVec]
  ext i
  fin_cases i <;>
    · dsimp [spinOneOtherKDRowVec, spinOneOtherKDOffset]
      simp only [kdSpinOneCanonCoeff_pp, kdSpinOneCanonCoeff_pz, kdSpinOneCanonCoeff_pm,
        kdSpinOneCanonCoeff_zp, kdSpinOneCanonCoeff_zz, kdSpinOneCanonCoeff_zm,
        kdSpinOneCanonCoeff_mp, kdSpinOneCanonCoeff_mz, kdSpinOneCanonCoeff_mm,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_im, Complex.ofReal_im]
      ring

/-- Explicit `8 × 18` left inverse `L^φ` of `spinOneOtherKDMatrix φ` when `sin φ ≠ 0`. -/
def spinOneOtherKDLeftInv (φ : ℝ) : Matrix (Fin 8) (Fin 18) ℝ :=
  let c := Real.cos φ
  let s := Real.sin φ
  let r := Real.sqrt 2
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
      ![r / s * (1 - c), 0, 0, 0, 0, 0, -(r * c / s), 0, 0, 0, 0, 0,
        -(r / s * (1 + c)), 0, 0, 0, 0, 0],
      ![0, -(r / s), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, r / s, 0, 0, 0, 0],
      ![1 - 2 * c * (1 - c) / s ^ 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0,
        1 + 2 * c * (1 + c) / s ^ 2, 0, 0, 0, 0, 0],
      ![0, 2 * c / s ^ 2, 0, 0, 0, 0, 0, 2 / s ^ 2, 0, 0, 0, 0, 0, -(2 * c / s ^ 2), 0, 0, 0, 0],
      ![0, 0, 0, 0, r / s * (1 + c), 0, 0, 0, 0, 0, r * c / s, 0, 0, 0, 0, 0,
        -(r / s * (1 - c)), 0],
      ![0, 0, 0, 0, 0, r / s, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -(r / s)]]

/-- Definitional formula for `spinOneOtherKDLeftInv`. -/
theorem spinOneOtherKDLeftInv_def (φ : ℝ) :
    let c := Real.cos φ
    let s := Real.sin φ
    let r := Real.sqrt 2
    spinOneOtherKDLeftInv φ =
      Matrix.of
        ![![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
          ![r / s * (1 - c), 0, 0, 0, 0, 0, -(r * c / s), 0, 0, 0, 0, 0,
            -(r / s * (1 + c)), 0, 0, 0, 0, 0],
          ![0, -(r / s), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, r / s, 0, 0, 0, 0],
          ![1 - 2 * c * (1 - c) / s ^ 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0,
            1 + 2 * c * (1 + c) / s ^ 2, 0, 0, 0, 0, 0],
          ![0, 2 * c / s ^ 2, 0, 0, 0, 0, 0, 2 / s ^ 2, 0, 0, 0, 0, 0, -(2 * c / s ^ 2),
            0, 0, 0, 0],
          ![0, 0, 0, 0, r / s * (1 + c), 0, 0, 0, 0, 0, r * c / s, 0, 0, 0, 0, 0,
            -(r / s * (1 - c)), 0],
          ![0, 0, 0, 0, 0, r / s, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -(r / s)]] := by rfl

private lemma spinOneOtherKDLeftInv_mulVec (φ : ℝ) (v : Fin 18 → ℝ) :
    let c := Real.cos φ
    let s := Real.sin φ
    let r := Real.sqrt 2
    spinOneOtherKDLeftInv φ *ᵥ v =
      ![v 0 + v 6 + v 12,
        v 4 + v 10 + v 16,
        r / s * (1 - c) * v 0 - r * c / s * v 6 - r / s * (1 + c) * v 12,
        -(r / s) * v 1 + r / s * v 13,
        (1 - 2 * c * (1 - c) / s ^ 2) * v 0 - v 6 + (1 + 2 * c * (1 + c) / s ^ 2) * v 12,
        2 * c / s ^ 2 * v 1 + 2 / s ^ 2 * v 7 - 2 * c / s ^ 2 * v 13,
        r / s * (1 + c) * v 4 + r * c / s * v 10 - r / s * (1 - c) * v 16,
        r / s * v 5 - r / s * v 17] := by
  ext i
  fin_cases i <;>
    (dsimp [spinOneOtherKDLeftInv, Matrix.mulVec, dotProduct]; rw [fin_sum_18]; dsimp; ring)

private lemma spinOneOtherKDLeftInv_mul_spinOneOtherKDMatrix_mulVec {φ : ℝ}
    (hsin : Real.sin φ ≠ 0) (v : Fin 8 → ℝ) :
    (spinOneOtherKDLeftInv φ * spinOneOtherKDMatrix φ) *ᵥ v = v := by
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] := by
    ext i; fin_cases i <;> rfl
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
  have hs3 : Real.sin φ ^ 3 = Real.sin φ * (1 - Real.cos φ ^ 2) := by rw [pow_succ, hs2]; ring
  have hs4 : Real.sin φ ^ 4 = (1 - Real.cos φ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]
  rw [← Matrix.mulVec_mulVec]
  conv_lhs => rhs; rw [hv, spinOneOtherKDMatrix_mulVec]
  rw [spinOneOtherKDLeftInv_mulVec]
  ext i
  fin_cases i
  · dsimp; ring_nf; rw [hs2]; ring
  · dsimp; ring_nf; rw [hs2]; ring
  · dsimp; field_simp [hsin, hsq2_ne]; ring_nf; rw [hs2]; ring
  · dsimp; field_simp [hsin, hsq2_ne]; ring
  · dsimp; field_simp [hsin, hsq2_ne]; ring_nf; rw [hs2, hs3, hs4]; ring
  · dsimp; field_simp [hsin, hsq2_ne]; ring
  · dsimp; field_simp [hsin, hsq2_ne]; ring_nf; rw [hs2]; ring
  · dsimp; field_simp [hsin, hsq2_ne]; ring

/-- Left-inverse identity `spinOneOtherKDLeftInv φ * spinOneOtherKDMatrix φ = 1` whenever
`sin φ ≠ 0`. -/
theorem spinOneOtherKDLeftInv_mul_spinOneOtherKDMatrix {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    spinOneOtherKDLeftInv φ * spinOneOtherKDMatrix φ = 1 := by
  ext i j
  have h :=
    congrFun (spinOneOtherKDLeftInv_mul_spinOneOtherKDMatrix_mulVec hsin (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

/-- Full column rank `rank(T^φ) = 8` whenever `φ ≠ n π` (`n ∈ ℤ`). -/
theorem rank_spinOneOtherKDMatrix {φ : ℝ} (hφ : ∀ n : ℤ, φ ≠ n * Real.pi) :
    (spinOneOtherKDMatrix φ).rank = 8 := by
  have hsin : Real.sin φ ≠ 0 := fun h0 ↦
    let ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    hφ n hn.symm
  apply le_antisymm
  · simpa using Matrix.rank_le_width (spinOneOtherKDMatrix φ)
  · have hrank : (1 : Matrix (Fin 8) (Fin 8) ℝ).rank ≤ (spinOneOtherKDMatrix φ).rank := by
      rw [← spinOneOtherKDLeftInv_mul_spinOneOtherKDMatrix hsin]
      exact Matrix.rank_mul_le_right (spinOneOtherKDLeftInv φ) (spinOneOtherKDMatrix φ)
    simpa using hrank

private lemma spinOneOtherKDRowVec_inv {φ : ℝ} (hsin : Real.sin φ ≠ 0)
    (a b c d f g h k : ℝ) :
    spinOneOtherKDLeftInv φ *ᵥ
        (spinOneOtherKDRowVec φ (densityMat3D a b c d f g h k) - spinOneOtherKDOffset φ) =
      ![a, g, b, c, d, f, h, k] := by
  rw [spinOneOtherKDRowVec_eq_mulVec, add_sub_cancel_right, Matrix.mulVec_mulVec,
    spinOneOtherKDLeftInv_mul_spinOneOtherKDMatrix hsin, Matrix.one_mulVec]

/-- For every angle `φ ≠ n π` (`n ∈ ℤ`), the Kirkwood-Dirac distribution of the canonical spin-1
pair `(spinOneObsA φ, spinOne 2)` completely distinguishes all three-state density matrices. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_spinOne_canonical {φ : ℝ}
    (hφ : ∀ n : ℤ, φ ≠ n * Real.pi) :
    IsStateDistinguishable (kirkwoodDiracDist2 (spinOneObsA φ) (spinOne 2)) := by
  have hsin : Real.sin φ ≠ 0 := fun h0 ↦
    let ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    hφ n hn.symm
  rw [isStateDistinguishable_iff]
  intro ρ ρ' hρ hρ' hdist
  rw [eq_densityMat3D hρ.isHermitian hρ.trace, eq_densityMat3D hρ'.isHermitian hρ'.trace]
    at hdist ⊢
  set a := (ρ 0 0).re; set b := (ρ 1 0).re; set c := (ρ 1 0).im; set d := (ρ 2 0).re
  set f := (ρ 2 0).im; set g := (ρ 2 2).re; set h := (ρ 2 1).re; set k := (ρ 2 1).im
  set a' := (ρ' 0 0).re; set b' := (ρ' 1 0).re; set c' := (ρ' 1 0).im; set d' := (ρ' 2 0).re
  set f' := (ρ' 2 0).im; set g' := (ρ' 2 2).re; set h' := (ρ' 2 1).re; set k' := (ρ' 2 1).im
  rw [kirkwoodDiracDist2_spinOne_canonical_eq_sum, kirkwoodDiracDist2_spinOne_canonical_eq_sum,
    TemperedDistribution.sum_smul_delta_eq_iff] at hdist
  have hpp := hdist (phaseVec2 1 1) (by simp [mem_spinOnePossibleValues_iff])
  have hpz := hdist (phaseVec2 1 0) (by simp [mem_spinOnePossibleValues_iff])
  have hpm := hdist (phaseVec2 1 (-1)) (by simp [mem_spinOnePossibleValues_iff])
  have hzp := hdist (phaseVec2 0 1) (by simp [mem_spinOnePossibleValues_iff])
  have hzz := hdist (phaseVec2 0 0) (by simp [mem_spinOnePossibleValues_iff])
  have hzm := hdist (phaseVec2 0 (-1)) (by simp [mem_spinOnePossibleValues_iff])
  have hmp := hdist (phaseVec2 (-1) 1) (by simp [mem_spinOnePossibleValues_iff])
  have hmz := hdist (phaseVec2 (-1) 0) (by simp [mem_spinOnePossibleValues_iff])
  have hmm := hdist (phaseVec2 (-1) (-1)) (by simp [mem_spinOnePossibleValues_iff])
  have hrow : spinOneOtherKDRowVec φ (densityMat3D a b c d f g h k) =
      spinOneOtherKDRowVec φ (densityMat3D a' b' c' d' f' g' h' k') := by
    simp only [spinOneOtherKDRowVec_def, hpp, hpz, hpm, hzp, hzz, hzm, hmp, hmz, hmm]
  have hvec := congrArg (fun v ↦ spinOneOtherKDLeftInv φ *ᵥ (v - spinOneOtherKDOffset φ)) hrow
  rw [spinOneOtherKDRowVec_inv hsin, spinOneOtherKDRowVec_inv hsin] at hvec
  rw [densityMat3D_inj]
  exact ⟨congrFun hvec 0, congrFun hvec 2, congrFun hvec 3, congrFun hvec 4,
    congrFun hvec 5, congrFun hvec 1, congrFun hvec 6, congrFun hvec 7⟩

/-- Explicit counterexamples on genuine three-state density matrices refuting the printed `T^φ`
and `K₀^φ` formulas in Equations (150)–(151): (a) on `((1 / 3 : ℝ) : ℂ) • 1` at `φ = 0`, the
printed `K₀^φ` places `C₀ = 1` in row 9 (`Im K_{00}`) instead of row 8 (`Re K_{00}`), yielding
`(-2/3, 1) ≠ (1/3, 0)`; (b) on the rank-1 state `|ψ₁⟩⟨ψ₁|` (`ψ₁ = ![1/√2, i/√2, 0]`) at
`φ = π / 2`, the negated `Im K_{++}` row gives `+1/(4√2) ≠ -1/(4√2)`; and (c) on the rank-1 state
`|ψ₂⟩⟨ψ₂|` (`ψ₂ = ![0, 1/√2, 1/√2]`) at `φ = π / 2`, row 14 (`Re K_{-0}`) column `h` with `+Q₊`
instead of `-Q₊` gives `1/4 + 1/(4√2) ≠ 1/4 - 1/(4√2)`. -/
theorem spinOneOtherKD_printed_errata_counterexample :
    let ρ₀ : Matrix (Fin 3) (Fin 3) ℂ := ((1 / 3 : ℝ) : ℂ) • 1
    let ψ₁ : Fin 3 → ℂ := ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), 0]
    let ρ₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.vecMulVec ψ₁ (star ψ₁)
    let ψ₂ : Fin 3 → ℂ := ![0, ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
    let ρ₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.vecMulVec ψ₂ (star ψ₂)
    let printedRow8 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun φ a g b h ↦
      -(Real.cos φ ^ 2) * a - (Real.cos φ ^ 2) * g -
        (Real.sin φ * Real.cos φ / Real.sqrt 2) * b + (Real.sin φ * Real.cos φ / Real.sqrt 2) * h
    let printedRow9 : ℝ → ℝ → ℝ → ℝ := fun φ c k ↦
      (Real.sin φ * Real.cos φ / Real.sqrt 2) * c + (Real.sin φ * Real.cos φ / Real.sqrt 2) * k +
        Real.cos φ ^ 2
    let printedRow1 : ℝ → ℝ → ℝ → ℝ := fun φ c f ↦
      (Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)) * c + (Real.sin φ ^ 2 / 4) * f
    let printedRow14 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun φ a g b h ↦
      -(Real.sin φ ^ 2 / 2) * a - (Real.sin φ ^ 2 / 2) * g -
        (Real.sin φ * (1 - Real.cos φ) / (2 * Real.sqrt 2)) * b +
        (Real.sin φ * (1 + Real.cos φ) / (2 * Real.sqrt 2)) * h + Real.sin φ ^ 2 / 2
    ρ₀.IsDensityMatrix ∧ ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧
      (spinOneOtherKDRowVec 0 ρ₀ 8 = 1 / 3 ∧ printedRow8 0 (1 / 3) (1 / 3) 0 0 = -2 / 3 ∧
        printedRow8 0 (1 / 3) (1 / 3) 0 0 ≠ spinOneOtherKDRowVec 0 ρ₀ 8) ∧
      (spinOneOtherKDRowVec 0 ρ₀ 9 = 0 ∧ printedRow9 0 0 0 = 1 ∧
        printedRow9 0 0 0 ≠ spinOneOtherKDRowVec 0 ρ₀ 9) ∧
      (spinOneOtherKDRowVec (Real.pi / 2) ρ₁ 1 = -(1 / (4 * Real.sqrt 2)) ∧
        printedRow1 (Real.pi / 2) (1 / 2) 0 = 1 / (4 * Real.sqrt 2) ∧
        printedRow1 (Real.pi / 2) (1 / 2) 0 ≠ spinOneOtherKDRowVec (Real.pi / 2) ρ₁ 1) ∧
      (spinOneOtherKDRowVec (Real.pi / 2) ρ₂ 14 = 1 / 4 - 1 / (4 * Real.sqrt 2) ∧
        printedRow14 (Real.pi / 2) 0 (1 / 2) 0 (1 / 2) = 1 / 4 + 1 / (4 * Real.sqrt 2) ∧
        printedRow14 (Real.pi / 2) 0 (1 / 2) 0 (1 / 2) ≠
          spinOneOtherKDRowVec (Real.pi / 2) ρ₂ 14) := by
  dsimp only
  have hρ₀_eq : (((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      densityMat3D (1 / 3) 0 0 0 0 (1 / 3) 0 0 := by
    rw [densityMat3D_def]
    ext i j; fin_cases i <;> fin_cases j <;> (dsimp; push_cast; norm_num)
  have hρ₀_dm : (((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · have hdiag : (((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
          Matrix.diagonal ![((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hdiag]
      exact Matrix.PosSemidef.diagonal fun i ↦ by
        fin_cases i <;> (dsimp; rw [RCLike.nonneg_iff]; norm_num)
    · simp [Matrix.trace]
  let ψ₁ : Fin 3 → ℂ := ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), 0]
  have hρ₁_eq : Matrix.vecMulVec ψ₁ (star ψ₁) = densityMat3D (1 / 2) 0 (1 / 2) 0 0 0 0 0 := by
    rw [densityMat3D_def]
    have h0 : ψ₁ 0 = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
      dsimp [ψ₁]; exact ofReal_inv_sqrt_two
    have h1 : ψ₁ 1 = Complex.I * ((1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
      dsimp [ψ₁]; rw [ofReal_inv_sqrt_two]
    have h2 : ψ₁ 2 = 0 := rfl
    have hs0 : star (ψ₁ 0) = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
      rw [h0, Complex.star_def, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
    have hs1 : star (ψ₁ 1) = -Complex.I * ((1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
      rw [h1, Complex.star_def, map_mul, Complex.conj_I, map_mul, map_div₀, map_one, map_ofNat,
        Complex.conj_ofReal]
    have hs2 : star (ψ₁ 2) = 0 := by rw [h2, star_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp
       simp only [Matrix.vecMulVec_apply, Pi.star_apply]
       simp only [hs0, hs1, hs2]
       simp only [h0, h1, h2])
    all_goals
      (push_cast
       first | ring1 | (ring_nf; rw [sqrt_two_sq]; first | ring1 | (rw [Complex.I_sq]; ring)))
  have hρ₁_dm : (Matrix.vecMulVec ψ₁ (star ψ₁)).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ₁, ?_⟩
    rw [hρ₁_eq, trace_densityMat3D]
  let ψ₂ : Fin 3 → ℂ := ![0, ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
  have hρ₂_eq : Matrix.vecMulVec ψ₂ (star ψ₂) = densityMat3D 0 0 0 0 0 (1 / 2) (1 / 2) 0 := by
    rw [densityMat3D_def]
    have h0 : ψ₂ 0 = 0 := rfl
    have h1 : ψ₂ 1 = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
      dsimp [ψ₂]; exact ofReal_inv_sqrt_two
    have h2 : ψ₂ 2 = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
      dsimp [ψ₂]; exact ofReal_inv_sqrt_two
    have hs0 : star (ψ₂ 0) = 0 := by rw [h0, star_zero]
    have hs1 : star (ψ₂ 1) = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
      rw [h1, Complex.star_def, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
    have hs2 : star (ψ₂ 2) = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
      rw [h2, Complex.star_def, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp
       simp only [Matrix.vecMulVec_apply, Pi.star_apply]
       simp only [hs0, hs1, hs2]
       simp only [h0, h1, h2])
    all_goals (push_cast; first | ring1 | (ring_nf; rw [sqrt_two_sq]; ring))
  have hρ₂_dm : (Matrix.vecMulVec ψ₂ (star ψ₂)).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ₂, ?_⟩
    rw [hρ₂_eq, trace_densityMat3D]
  have h8 :
      spinOneOtherKDRowVec 0 (((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 8 = 1 / 3 := by
    rw [hρ₀_eq, spinOneOtherKDRowVec_eq_mulVec, spinOneOtherKDMatrix_mulVec]
    dsimp [spinOneOtherKDOffset]; norm_num
  have h9 :
      spinOneOtherKDRowVec 0 (((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 9 = 0 := by
    rw [hρ₀_eq, spinOneOtherKDRowVec_eq_mulVec, spinOneOtherKDMatrix_mulVec]
    dsimp [spinOneOtherKDOffset]; norm_num
  have h1 : spinOneOtherKDRowVec (Real.pi / 2) (Matrix.vecMulVec ψ₁ (star ψ₁)) 1 =
      -(1 / (4 * Real.sqrt 2)) := by
    rw [hρ₁_eq, spinOneOtherKDRowVec_eq_mulVec, spinOneOtherKDMatrix_mulVec]
    dsimp [spinOneOtherKDOffset]; simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have h14 : spinOneOtherKDRowVec (Real.pi / 2) (Matrix.vecMulVec ψ₂ (star ψ₂)) 14 =
      1 / 4 - 1 / (4 * Real.sqrt 2) := by
    rw [hρ₂_eq, spinOneOtherKDRowVec_eq_mulVec, spinOneOtherKDMatrix_mulVec]
    dsimp [spinOneOtherKDOffset]; simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hp1 : (Real.sin (Real.pi / 2) * (1 + Real.cos (Real.pi / 2)) / (2 * Real.sqrt 2)) *
      (1 / 2) + (Real.sin (Real.pi / 2) ^ 2 / 4) * 0 = 1 / (4 * Real.sqrt 2) := by
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hp14 : -(Real.sin (Real.pi / 2) ^ 2 / 2) * 0 - (Real.sin (Real.pi / 2) ^ 2 / 2) * (1 / 2) -
      (Real.sin (Real.pi / 2) * (1 - Real.cos (Real.pi / 2)) / (2 * Real.sqrt 2)) * 0 +
      (Real.sin (Real.pi / 2) * (1 + Real.cos (Real.pi / 2)) / (2 * Real.sqrt 2)) * (1 / 2) +
      Real.sin (Real.pi / 2) ^ 2 / 2 = 1 / 4 + 1 / (4 * Real.sqrt 2) := by
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hpos : (0 : ℝ) < 1 / (4 * Real.sqrt 2) := by positivity
  refine ⟨hρ₀_dm, hρ₁_dm, hρ₂_dm, ?_, ?_, ?_, ?_⟩
  · refine ⟨h8, by norm_num, ?_⟩; rw [h8]; norm_num
  · refine ⟨h9, by norm_num, ?_⟩; rw [h9]; norm_num
  · refine ⟨h1, hp1, ?_⟩; rw [h1, hp1]; linarith
  · refine ⟨h14, hp14, ?_⟩; rw [h14, hp14]; linarith

/-! ### 3. Arbitrary Non-Commuting Spin-1 Observables (Proposition 4.4) -/

/-- Proposition 4.4: Any pair of non-commuting observables `spinOneRep u`, `spinOneRep v` in the
spin-1 representation of `su(2)` completely distinguishes all three-state density matrices via
their Kirkwood-Dirac distribution. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_spinOne_of_not_commute
    {u v : Fin 3 → ℝ} (hnc : spinOneRep u * spinOneRep v ≠ spinOneRep v * spinOneRep u) :
    IsStateDistinguishable (kirkwoodDiracDist2 (spinOneRep u) (spinOneRep v)) := by
  have hcross_uv : u ⨯₃ v ≠ 0 := fun h0 ↦ hnc <| by
    have hsub := spinOneRep_commutator u v
    rw [h0] at hsub
    have hz : spinOneRep 0 = 0 := by simp [spinOneRep_def]
    rw [hz, smul_zero] at hsub
    exact sub_eq_zero.mp hsub
  have hcross_vu : v ⨯₃ u ≠ 0 := fun h0 ↦ hcross_uv <| by
    rw [← neg_neg (u ⨯₃ v), ← cross_anticomm, h0]; simp
  rcases exists_so3_frame_of_cross_ne_zero hcross_vu with
    ⟨R, rv, ru, φ, hrv, hru, hφ, hv_rot, hu_rot⟩
  let U : Matrix (Fin 3) (Fin 3) ℂ := spinOneOfSO3 R
  have hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ := spinOneOfSO3_mem_unitaryGroup R
  have hA0 : spinOneRep ![Real.sin φ, 0, Real.cos φ] = spinOneObsA φ :=
    (spinOneObsA_eq_spinOneRep φ).symm
  have hB0 : spinOneRep ![0, 0, 1] = spinOne 2 := by
    simp [spinOneRep_def, Fin.sum_univ_three]
  have hu_mat : spinOneRep u = (ru : ℂ) • (U * spinOneObsA φ * Uᴴ) := by
    rw [hu_rot, spinOneRep_smul, ← spinOneOfSO3_conj_spinOneRep R, hA0]
  have hv_mat : spinOneRep v = (rv : ℂ) • (U * spinOne 2 * Uᴴ) := by
    rw [hv_rot, spinOneRep_smul, ← spinOneOfSO3_conj_spinOneRep R, hB0]
  have hmul2 : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  have hUA_H : (U * spinOneObsA φ * Uᴴ).IsHermitian :=
    (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hmul2).mpr (isHermitian_spinOneObsA φ)
  have hUB_H : (U * spinOne 2 * Uᴴ).IsHermitian :=
    (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hmul2).mpr (isHermitian_spinOne 2)
  have hstep1 := isStateDistinguishable_kirkwoodDiracDist2_conj_unitary hU
    (isHermitian_spinOneObsA φ) (isHermitian_spinOne 2)
    (isStateDistinguishable_kirkwoodDiracDist2_spinOne_canonical hφ)
  have hstep2 :=
    (isStateDistinguishable_kirkwoodDiracDist2_smul_left_iff hUA_H hUB_H hru).mpr hstep1
  rw [hu_mat, hv_mat]
  exact (isStateDistinguishable_kirkwoodDiracDist2_smul_right_iff
    (isHermitian_real_smul hUA_H ru) hUB_H hrv).mpr hstep2

/-- Affine extension of Proposition 4.4 allowing real identity shifts `spinOneRep u + cA • 1` and
`spinOneRep v + cB • 1`. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_spinOne_affine_of_not_commute
    {u v : Fin 3 → ℝ} {cA cB : ℝ}
    (hnc : (spinOneRep u + (cA : ℂ) • 1) * (spinOneRep v + (cB : ℂ) • 1) ≠
      (spinOneRep v + (cB : ℂ) • 1) * (spinOneRep u + (cA : ℂ) • 1)) :
    IsStateDistinguishable
      (kirkwoodDiracDist2 (spinOneRep u + (cA : ℂ) • 1) (spinOneRep v + (cB : ℂ) • 1)) := by
  have hnc' : spinOneRep u * spinOneRep v ≠ spinOneRep v * spinOneRep u := fun hcomm ↦ hnc <| by
    have hsc : ((cB : ℂ) • ((cA : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) =
        (cA : ℂ) • ((cB : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
      rw [smul_smul, smul_smul, mul_comm]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      smul_add, hcomm, hsc]
    abel
  have h1 := isStateDistinguishable_kirkwoodDiracDist2_spinOne_of_not_commute hnc'
  have h2 := (isStateDistinguishable_kirkwoodDiracDist2_add_smul_one_left_iff
    (isHermitian_spinOneRep u) (isHermitian_spinOneRep v) cA).mpr h1
  have hA_H : (spinOneRep u + (cA : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, (isHermitian_spinOneRep u).eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  exact (isStateDistinguishable_kirkwoodDiracDist2_add_smul_one_right_iff hA_H
    (isHermitian_spinOneRep v) cB).mpr h2

end Papers.arxiv_2309_06836
