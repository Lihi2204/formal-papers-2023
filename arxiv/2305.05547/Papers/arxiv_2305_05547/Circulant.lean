module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Mondal, K. C. Sivakumar, "A short
   survey of $Z$-matrices and new results on the subclass of $F_0$-matrices", arXiv:2305.05547,
   https://arxiv.org/abs/2305.05547v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05547/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix
public import Papers.arxiv_2305_05547.Defs

/-!
# $3 \times 3$ Circulant Matrix Characterizations (`arXiv:2305.05547`)

This module formalizes Section 2 (algebra, eigenstructure, and Fiedler–Markham–Neumann / Smith
characterizations of $3 \times 3$ circulant $M$- and $N_0$-matrices) and Section 4.3 (Theorem 4.17
on $3 \times 3$ circulant $F_0$, inverse $N_0$, inverse $F_0$, and inverse $M$ matrices, together
with counterexamples refuting the literal statements of Theorem 4.17(i)(2), (i)(3), and (ii) and
their sharp repairs) of Samir Mondal and K. C. Sivakumar, *"A short survey of $Z$-matrices and new
results on the subclass of $F_0$-matrices"* (`arXiv:2305.05547v1`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2305_05547

/-! ### 1. Section 2: $3 \times 3$ circulant algebra, eigenvalues, and $M$- and $N_0$-matrices -/

section CirculantAlgebra

/-- Helper: a `0 × 0` or `1 × 1` matrix with nonnegative diagonal is an $M$-matrix. -/
private theorem isMMatrix_of_card_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hcard : Fintype.card κ ≤ 1) (hdiag : ∀ i, 0 ≤ B i i) :
    B.IsMMatrix := by
  have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hZ : B.IsZMatrix :=
    Matrix.isZMatrix_iff.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  rw [hZ.isMMatrix_iff_forall_principalMinor_nonneg]
  intro s
  by_cases hs : s = ∅
  · subst hs; simp [Matrix.principalMinor_def]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hs_eq : s = {i} := by ext j; simp [Subsingleton.elim j i, hi]
    subst hs_eq
    rw [Matrix.principalMinor_def]
    let : Unique ({i} : Finset κ) :=
      ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
    rw [Matrix.det_unique, Matrix.submatrix_apply]
    exact hdiag i

@[simp]
theorem circulant3_zero_zero (α₀ α₁ α₂ : ℝ) : circulant3 α₀ α₁ α₂ 0 0 = α₀ := by
  rw [circulant3_def]; rfl
@[simp]
theorem circulant3_zero_one (α₀ α₁ α₂ : ℝ) : circulant3 α₀ α₁ α₂ 0 1 = α₁ := by
  rw [circulant3_def]; rfl
@[simp]
theorem circulant3_zero_two (α₀ α₁ α₂ : ℝ) : circulant3 α₀ α₁ α₂ 0 2 = α₂ := by
  rw [circulant3_def]; rfl

/-- Addition of $3 \times 3$ circulant matrices (`main.tex:247`). -/
theorem circulant3_add (α₀ α₁ α₂ β₀ β₁ β₂ : ℝ) :
    circulant3 α₀ α₁ α₂ + circulant3 β₀ β₁ β₂ =
      circulant3 (α₀ + β₀) (α₁ + β₁) (α₂ + β₂) := by
  ext i j; simp only [circulant3_def]; fin_cases i <;> fin_cases j <;> rfl

/-- Scalar multiplication of a $3 \times 3$ circulant matrix (`main.tex:247`). -/
theorem circulant3_smul (c α₀ α₁ α₂ : ℝ) :
    c • circulant3 α₀ α₁ α₂ = circulant3 (c * α₀) (c * α₁) (c * α₂) := by
  ext i j; simp only [circulant3_def]; fin_cases i <;> fin_cases j <;> rfl

/-- Identity matrix as a $3 \times 3$ circulant matrix. -/
theorem circulant3_one : (1 : Matrix (Fin 3) (Fin 3) ℝ) = circulant3 1 0 0 := by
  ext i j; simp only [circulant3_def]; fin_cases i <;> fin_cases j <;> simp

/-- Multiplication of $3 \times 3$ circulant matrices. -/
theorem circulant3_mul (α₀ α₁ α₂ β₀ β₁ β₂ : ℝ) :
    circulant3 α₀ α₁ α₂ * circulant3 β₀ β₁ β₂ =
      circulant3 (α₀ * β₀ + α₁ * β₂ + α₂ * β₁)
        (α₀ * β₁ + α₁ * β₀ + α₂ * β₂)
        (α₀ * β₂ + α₁ * β₁ + α₂ * β₀) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [circulant3_def]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Closure of `IsCirculant3` under scalar multiplication (`main.tex:247`). -/
theorem IsCirculant3.smul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsCirculant3 A) (α : ℝ) :
    IsCirculant3 (α • A) := by
  obtain ⟨α₀, α₁, α₂, rfl⟩ := isCirculant3_iff.mp hA
  exact isCirculant3_iff.mpr ⟨α * α₀, α * α₁, α * α₂, circulant3_smul α α₀ α₁ α₂⟩

/-- Closure of `IsCirculant3` under scalar shifts `α • 1 + A` (`main.tex:247`). -/
theorem IsCirculant3.add_smul_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsCirculant3 A) (α : ℝ) :
    IsCirculant3 (α • 1 + A) := by
  obtain ⟨α₀, α₁, α₂, rfl⟩ := isCirculant3_iff.mp hA
  refine isCirculant3_iff.mpr ⟨α + α₀, α₁, α₂, ?_⟩
  rw [circulant3_one, circulant3_smul, circulant3_add]; simp

/-- Closure of `IsCirculant3` under matrix multiplication. -/
theorem IsCirculant3.mul {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3 A) (hB : IsCirculant3 B) : IsCirculant3 (A * B) := by
  obtain ⟨α₀, α₁, α₂, rfl⟩ := isCirculant3_iff.mp hA
  obtain ⟨β₀, β₁, β₂, rfl⟩ := isCirculant3_iff.mp hB
  exact isCirculant3_iff.mpr ⟨_, _, _, circulant3_mul α₀ α₁ α₂ β₀ β₁ β₂⟩

/-- Determinant of a $3 \times 3$ circulant matrix. -/
theorem det_circulant3 (α₀ α₁ α₂ : ℝ) :
    (circulant3 α₀ α₁ α₂).det =
      (α₀ + α₁ + α₂) * (α₀ ^ 2 + α₁ ^ 2 + α₂ ^ 2 - α₀ * α₁ - α₁ * α₂ - α₂ * α₀) := by
  rw [Matrix.det_fin_three]; simp [circulant3_def]; ring

/-- Explicit inverse formula for a nonsingular $3 \times 3$ circulant matrix (`main.tex:247`). -/
theorem inv_circulant3 {α₀ α₁ α₂ : ℝ} (hd : (circulant3 α₀ α₁ α₂).det ≠ 0) :
    (circulant3 α₀ α₁ α₂)⁻¹ =
      circulant3
        ((α₀ ^ 2 - α₁ * α₂) / (circulant3 α₀ α₁ α₂).det)
        ((α₂ ^ 2 - α₀ * α₁) / (circulant3 α₀ α₁ α₂).det)
        ((α₁ ^ 2 - α₀ * α₂) / (circulant3 α₀ α₁ α₂).det) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [circulant3_mul, circulant3_one]
  congr 1
  · have hdet := det_circulant3 α₀ α₁ α₂
    field_simp [hd]
    linarith [show α₀ * (α₀ ^ 2 - α₁ * α₂) + α₁ * (α₁ ^ 2 - α₀ * α₂) +
        α₂ * (α₂ ^ 2 - α₀ * α₁) =
        (α₀ + α₁ + α₂) * (α₀ ^ 2 + α₁ ^ 2 + α₂ ^ 2 - α₀ * α₁ - α₁ * α₂ - α₂ * α₀) by ring]
  · field_simp [hd]; ring
  · field_simp [hd]; ring

/-- Closure of `IsCirculant3` under matrix inversion (`main.tex:247`). -/
theorem IsCirculant3.inv {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsCirculant3 A) (hu : IsUnit A) :
    IsCirculant3 A⁻¹ := by
  obtain ⟨α₀, α₁, α₂, rfl⟩ := isCirculant3_iff.mp hA
  have hd : (circulant3 α₀ α₁ α₂).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  exact isCirculant3_iff.mpr ⟨_, _, _, inv_circulant3 hd⟩

private theorem omega3_sq_re : (omega3 ^ 2).re = -1 / 2 := by
  rw [sq, Complex.mul_re, omega3_re, omega3_im]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem omega3_sq_im : (omega3 ^ 2).im = -Real.sqrt 3 / 2 := by
  rw [sq, Complex.mul_im, omega3_re, omega3_im]; ring

private theorem omega3_cube : omega3 ^ 3 = 1 := by
  apply Complex.ext
  · rw [pow_succ, Complex.mul_re, omega3_sq_re, omega3_sq_im, omega3_re, omega3_im, Complex.one_re]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [pow_succ, Complex.mul_im, omega3_sq_re, omega3_sq_im, omega3_re, omega3_im, Complex.one_im]
    ring

/-- The all-ones vector `(1, 1, 1)` is an eigenvector of `circulant3 α₀ α₁ α₂` with eigenvalue
`α₀ + α₁ + α₂` (`main.tex:247`). -/
theorem circulant3_mulVec_ones (α₀ α₁ α₂ : ℝ) :
    circulant3 α₀ α₁ α₂ *ᵥ ![1, 1, 1] = (α₀ + α₁ + α₂) • ![1, 1, 1] := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    circulant3_def]
  fin_cases i <;> simp <;> ring

private theorem circulant3_map_mulVec_cube_root (α₀ α₁ α₂ : ℝ) {ζ : ℂ} (hζ : ζ ^ 3 = 1) :
    (circulant3 α₀ α₁ α₂).map Complex.ofReal *ᵥ ![1, ζ, ζ ^ 2] =
      ((α₀ : ℂ) + (α₁ : ℂ) * ζ + (α₂ : ℂ) * ζ ^ 2) • ![1, ζ, ζ ^ 2] := by
  have h4 : ζ ^ 4 = ζ := by rw [pow_succ, hζ, one_mul]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply, Pi.smul_apply,
    smul_eq_mul]
  simp only [circulant3_def]
  fin_cases i
  · simp
  · simp; linear_combination -(α₂ : ℂ) * hζ
  · simp; linear_combination -(α₁ : ℂ) * hζ - (α₂ : ℂ) * h4

/-- The vector `(1, ω, ω²)` is an eigenvector of `circulant3 α₀ α₁ α₂` with eigenvalue `z_A`
(`main.tex:247`). -/
theorem circulant3_map_mulVec_omega3 (α₀ α₁ α₂ : ℝ) :
    (circulant3 α₀ α₁ α₂).map Complex.ofReal *ᵥ ![1, omega3, omega3 ^ 2] =
      circulantEigenvalue (circulant3 α₀ α₁ α₂) • ![1, omega3, omega3 ^ 2] := by
  rw [circulantEigenvalue_def, circulant3_zero_zero, circulant3_zero_one, circulant3_zero_two]
  exact circulant3_map_mulVec_cube_root α₀ α₁ α₂ omega3_cube

/-- The conjugate vector `(1, ω̄, ω̄²)` is an eigenvector of `circulant3 α₀ α₁ α₂` with eigenvalue
`z̄_A` (`main.tex:247`). -/
theorem circulant3_map_mulVec_conj_omega3 (α₀ α₁ α₂ : ℝ) :
    (circulant3 α₀ α₁ α₂).map Complex.ofReal *ᵥ
        ![1, starRingEnd ℂ omega3, (starRingEnd ℂ omega3) ^ 2] =
      starRingEnd ℂ (circulantEigenvalue (circulant3 α₀ α₁ α₂)) •
        ![1, starRingEnd ℂ omega3, (starRingEnd ℂ omega3) ^ 2] := by
  rw [circulantEigenvalue_def, circulant3_zero_zero, circulant3_zero_one, circulant3_zero_two]
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal]
  exact circulant3_map_mulVec_cube_root α₀ α₁ α₂ (by rw [← map_pow, omega3_cube, map_one])

/-- Real part of `circulantEigenvalue (circulant3 α₀ α₁ α₂)`. -/
theorem circulantEigenvalue_circulant3_re (α₀ α₁ α₂ : ℝ) :
    (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re = α₀ - (α₁ + α₂) / 2 := by
  rw [circulantEigenvalue_def]
  simp only [circulant3_zero_zero, circulant3_zero_one, circulant3_zero_two,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    omega3_re, omega3_im, omega3_sq_re, omega3_sq_im]
  ring

/-- Imaginary part of `circulantEigenvalue (circulant3 α₀ α₁ α₂)`. -/
theorem circulantEigenvalue_circulant3_im (α₀ α₁ α₂ : ℝ) :
    (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im = Real.sqrt 3 / 2 * (α₁ - α₂) := by
  rw [circulantEigenvalue_def]
  simp only [circulant3_zero_zero, circulant3_zero_one, circulant3_zero_two,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    omega3_re, omega3_im, omega3_sq_re, omega3_sq_im]
  ring

private theorem sq_sqrt3_half_mul (x : ℝ) : (Real.sqrt 3 / 2 * x) ^ 2 = 3 / 4 * x ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, div_pow, hsq3]; ring

/-- Determinant of a $3 \times 3$ circulant matrix in terms of row sum and `circulantEigenvalue`. -/
theorem det_circulant3_eq_eigenvalue (α₀ α₁ α₂ : ℝ) :
    (circulant3 α₀ α₁ α₂).det =
      (α₀ + α₁ + α₂) *
        ((circulantEigenvalue (circulant3 α₀ α₁ α₂)).re ^ 2 +
          (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im ^ 2) := by
  rw [det_circulant3, circulantEigenvalue_circulant3_re, circulantEigenvalue_circulant3_im,
    sq_sqrt3_half_mul]
  ring

/-- Entries of a matrix in $\mathcal{C}^{(1)}$ expressed in terms of `z_A = a + i b`
(`main.tex:259, 850-856`). -/
theorem circulant3SumOne_entries {α₀ α₁ α₂ : ℝ} (hsum : α₀ + α₁ + α₂ = 1) :
    let a := (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re
    let b := (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im
    α₀ = (2 * a + 1) / 3 ∧
    α₁ = (1 - a) / 3 + b / Real.sqrt 3 ∧
    α₂ = (1 - a) / 3 - b / Real.sqrt 3 := by
  dsimp only
  rw [circulantEigenvalue_circulant3_re, circulantEigenvalue_circulant3_im]
  have hrt : Real.sqrt 3 ≠ 0 := by positivity
  exact ⟨by linarith, by field_simp [hrt]; linarith, by field_simp [hrt]; linarith⟩

/-- Entries of a matrix in $\mathcal{C}^{(-1)}$ expressed in terms of `z_A = a + i b`
(`main.tex:262, 813-819`). -/
theorem circulant3SumNegOne_entries {α₀ α₁ α₂ : ℝ} (hsum : α₀ + α₁ + α₂ = -1) :
    let a := (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re
    let b := (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im
    α₀ = (2 * a - 1) / 3 ∧
    α₁ = -(a + 1) / 3 + b / Real.sqrt 3 ∧
    α₂ = -(a + 1) / 3 - b / Real.sqrt 3 := by
  dsimp only
  rw [circulantEigenvalue_circulant3_re, circulantEigenvalue_circulant3_im]
  have hrt : Real.sqrt 3 ≠ 0 := by positivity
  exact ⟨by linarith, by field_simp [hrt]; linarith, by field_simp [hrt]; linarith⟩

/-- Every matrix in $\mathcal{C}^{(1)}$ is uniquely determined by `circulantEigenvalue A`
(`main.tex:259`). -/
theorem eq_of_isCirculant3SumOne_of_circulantEigenvalue_eq {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumOne A) (hB : IsCirculant3SumOne B)
    (heq : circulantEigenvalue A = circulantEigenvalue B) : A = B := by
  obtain ⟨α₀, α₁, α₂, hAsum, rfl⟩ := isCirculant3SumOne_iff.mp hA
  obtain ⟨β₀, β₁, β₂, hBsum, rfl⟩ := isCirculant3SumOne_iff.mp hB
  obtain ⟨hA0, hA1, hA2⟩ := circulant3SumOne_entries hAsum
  obtain ⟨hB0, hB1, hB2⟩ := circulant3SumOne_entries hBsum
  have hre := congr_arg Complex.re heq
  have him := congr_arg Complex.im heq
  rw [show α₀ = β₀ by rw [hA0, hB0, hre],
    show α₁ = β₁ by rw [hA1, hB1, hre, him], show α₂ = β₂ by rw [hA2, hB2, hre, him]]

/-- Every matrix in $\mathcal{C}^{(-1)}$ is uniquely determined by `circulantEigenvalue A`
(`main.tex:262`). -/
theorem eq_of_isCirculant3SumNegOne_of_circulantEigenvalue_eq {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumNegOne A) (hB : IsCirculant3SumNegOne B)
    (heq : circulantEigenvalue A = circulantEigenvalue B) : A = B := by
  obtain ⟨α₀, α₁, α₂, hAsum, rfl⟩ := isCirculant3SumNegOne_iff.mp hA
  obtain ⟨β₀, β₁, β₂, hBsum, rfl⟩ := isCirculant3SumNegOne_iff.mp hB
  obtain ⟨hA0, hA1, hA2⟩ := circulant3SumNegOne_entries hAsum
  obtain ⟨hB0, hB1, hB2⟩ := circulant3SumNegOne_entries hBsum
  have hre := congr_arg Complex.re heq
  have him := congr_arg Complex.im heq
  rw [show α₀ = β₀ by rw [hA0, hB0, hre],
    show α₁ = β₁ by rw [hA1, hB1, hre, him], show α₂ = β₂ by rw [hA2, hB2, hre, him]]

private theorem isZMatrix_circulant3_iff (α₀ α₁ α₂ : ℝ) :
    (circulant3 α₀ α₁ α₂).IsZMatrix ↔ α₁ ≤ 0 ∧ α₂ ≤ 0 := by
  rw [Matrix.isZMatrix_iff]
  constructor
  · intro hZ
    exact ⟨by simpa using hZ (by decide : (0 : Fin 3) ≠ 1),
      by simpa using hZ (by decide : (0 : Fin 3) ≠ 2)⟩
  · rintro ⟨h1, h2⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [circulant3_def]

private theorem principalMinor_pair (A : Matrix (Fin 3) (Fin 3) ℝ) {i j : Fin 3} (hij : i ≠ j) :
    A.principalMinor {i, j} = A i i * A j j - A i j * A j i := by
  let e : Fin 2 ≃ ({i, j} : Finset (Fin 3)) :=
    ⟨fun k ↦ if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩,
     fun k ↦ if k.1 = i then 0 else 1,
     fun k ↦ by fin_cases k <;> simp [hij.symm],
     fun ⟨k, hk⟩ ↦ by
       rcases Finset.mem_insert.mp hk with rfl | hk'
       · simp
       · rcases Finset.mem_singleton.mp hk' with rfl; simp [hij.symm]⟩
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp [e, Matrix.submatrix_apply]

private theorem principalMinor_circulant3_card_two (α₀ α₁ α₂ : ℝ) {s : Finset (Fin 3)}
    (hs : s.card = 2) :
    (circulant3 α₀ α₁ α₂).principalMinor s = α₀ ^ 2 - α₁ * α₂ := by
  have hcases : s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
    have hcomp : sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hs]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcomp
    have hs_eq : s = ({k} : Finset (Fin 3))ᶜ := by rw [← hk, compl_compl]
    subst hs_eq
    fin_cases k
    · right; right; decide
    · right; left; decide
    · left; decide
  rcases hcases with rfl | rfl | rfl
  · rw [principalMinor_pair _ (by decide)]; simp [circulant3_def]; ring
  · rw [principalMinor_pair _ (by decide)]; simp [circulant3_def]; ring
  · rw [principalMinor_pair _ (by decide)]; simp [circulant3_def]; ring

private theorem principalMinor_circulant3_card_one (α₀ α₁ α₂ : ℝ) {s : Finset (Fin 3)}
    (hs : s.card = 1) :
    (circulant3 α₀ α₁ α₂).principalMinor s = α₀ := by
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hs
  rw [Matrix.principalMinor_def]
  let : Unique ({k} : Finset (Fin 3)) :=
    ⟨⟨⟨k, Finset.mem_singleton_self k⟩⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  rw [Matrix.det_unique, Matrix.submatrix_apply]
  fin_cases k <;> simp [circulant3_def]

private theorem isMMatrix_circulant3_iff (α₀ α₁ α₂ : ℝ) :
    (circulant3 α₀ α₁ α₂).IsMMatrix ↔
      α₁ ≤ 0 ∧ α₂ ≤ 0 ∧ 0 ≤ α₀ ∧ 0 ≤ α₀ ^ 2 - α₁ * α₂ ∧ 0 ≤ (circulant3 α₀ α₁ α₂).det := by
  constructor
  · intro hM
    have hZ := (isZMatrix_circulant3_iff α₀ α₁ α₂).mp hM.isZMatrix
    have h1 : 0 ≤ α₀ := by
      have := hM.principalMinor_nonneg {0}
      rwa [principalMinor_circulant3_card_one α₀ α₁ α₂ (by decide)] at this
    have h2 : 0 ≤ α₀ ^ 2 - α₁ * α₂ := by
      have := hM.principalMinor_nonneg {0, 1}
      rwa [principalMinor_circulant3_card_two α₀ α₁ α₂ (by decide)] at this
    exact ⟨hZ.1, hZ.2, h1, h2, hM.det_nonneg⟩
  · rintro ⟨h1, h2, h0, h12, hdet⟩
    have hZ := (isZMatrix_circulant3_iff α₀ α₁ α₂).mpr ⟨h1, h2⟩
    rw [hZ.isMMatrix_iff_forall_principalMinor_nonneg]
    intro s
    have hcard : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by
      have := Finset.card_le_univ s; simp at this; omega
    rcases hcard with hc | hc | hc | hc
    · rw [Finset.card_eq_zero.mp hc]; simp [Matrix.principalMinor_def]
    · rw [principalMinor_circulant3_card_one α₀ α₁ α₂ hc]; exact h0
    · rw [principalMinor_circulant3_card_two α₀ α₁ α₂ hc]; exact h12
    · rw [Finset.eq_univ_of_card s (by simpa using hc), Matrix.principalMinor_def]
      let he : (Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
        ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact (Matrix.det_submatrix_equiv_self he (circulant3 α₀ α₁ α₂)).symm ▸ hdet

private theorem isN0Matrix_circulant3_iff (α₀ α₁ α₂ : ℝ) :
    IsN0Matrix (circulant3 α₀ α₁ α₂) ↔
      α₁ ≤ 0 ∧ α₂ ≤ 0 ∧ (circulant3 α₀ α₁ α₂).det < 0 ∧ 0 ≤ α₀ ∧ 0 ≤ α₀ ^ 2 - α₁ * α₂ := by
  constructor
  · intro hN
    obtain ⟨hZ0, hdet, hsub⟩ := isN0Matrix_iff.mp hN
    have hZ := (isZMatrix_circulant3_iff α₀ α₁ α₂).mp hZ0
    have h0 : 0 ≤ α₀ := by simpa using hN.diag_nonneg (by simp) 0
    have h12 : 0 ≤ α₀ ^ 2 - α₁ * α₂ := by
      have hM := (hsub {0, 1} (by decide)).det_nonneg
      rwa [det_principalSubmatrix, principalMinor_circulant3_card_two α₀ α₁ α₂ (by decide)] at hM
    exact ⟨hZ.1, hZ.2, hdet, h0, h12⟩
  · rintro ⟨h1, h2, hdet, h0, h12⟩
    have hZ := (isZMatrix_circulant3_iff α₀ α₁ α₂).mpr ⟨h1, h2⟩
    refine isN0Matrix_iff.mpr ⟨hZ, hdet, fun s hs ↦ ?_⟩
    have hZs : (principalSubmatrix (circulant3 α₀ α₁ α₂) s).IsZMatrix :=
      Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
        rw [principalSubmatrix_apply]
        exact (Matrix.isZMatrix_iff.mp hZ) (fun h ↦ hij (Subtype.ext h))
    rw [hZs.isMMatrix_iff_forall_principalMinor_nonneg]
    intro t
    have hlt : s.card < 3 := by
      have := Finset.card_le_univ s
      have hne : s.card ≠ 3 := fun h ↦ hs (Finset.eq_univ_of_card s (by simpa using h))
      simp at this; omega
    let f : s ↪ Fin 3 := ⟨Subtype.val, Subtype.val_injective⟩
    let u : Finset (Fin 3) := t.map f
    have hu_le : u.card ≤ 2 := by
      rw [Finset.card_map]; have := Finset.card_le_univ t; simp at this; omega
    let e : t ≃ u :=
      ⟨fun x ↦ ⟨x.1.1, (Finset.mem_map (f := f)).mpr ⟨x.1, x.2, rfl⟩⟩,
       fun y ↦ ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩,
       fun x ↦ Subtype.ext (Subtype.ext ((Finset.mem_map (f := f)).mp
         ((Finset.mem_map (f := f)).mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2),
       fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2⟩
    have hpm : (principalSubmatrix (circulant3 α₀ α₁ α₂) s).principalMinor t =
        (circulant3 α₀ α₁ α₂).principalMinor u := by
      rw [Matrix.principalMinor_def, Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e]
      congr 1; ext a b; simp [Matrix.submatrix_apply, principalSubmatrix_apply, e]
    rw [hpm]
    have hcases : u.card = 0 ∨ u.card = 1 ∨ u.card = 2 := by omega
    rcases hcases with hc | hc | hc
    · rw [Finset.card_eq_zero.mp hc]; simp [Matrix.principalMinor_def]
    · rw [principalMinor_circulant3_card_one α₀ α₁ α₂ hc]; exact h0
    · rw [principalMinor_circulant3_card_two α₀ α₁ α₂ hc]; exact h12

private theorem isF0Matrix_circulant3_iff (α₀ α₁ α₂ : ℝ) :
    IsF0Matrix (circulant3 α₀ α₁ α₂) ↔
      0 ≤ α₀ ∧ α₁ < 0 ∧ α₂ < 0 ∧ α₀ ^ 2 < α₁ * α₂ := by
  constructor
  · intro hF
    obtain ⟨_, hZ0, _, s, hs, hN⟩ := isF0Matrix_iff.mp hF
    have hZ := (isZMatrix_circulant3_iff α₀ α₁ α₂).mp hZ0
    have h0 : 0 ≤ α₀ := by simpa using hF.diag_nonneg 0
    have hdet : (principalSubmatrix (circulant3 α₀ α₁ α₂) s).det < 0 := (isN0Matrix_iff.mp hN).2.1
    rw [det_principalSubmatrix,
      principalMinor_circulant3_card_two α₀ α₁ α₂ (by simpa using hs)] at hdet
    have hprod : 0 < α₁ * α₂ := by nlinarith [sq_nonneg α₀]
    exact ⟨h0, lt_of_le_of_ne hZ.1 fun h ↦ by rw [h, zero_mul] at hprod; linarith,
      lt_of_le_of_ne hZ.2 fun h ↦ by rw [h, mul_zero] at hprod; linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, hlt⟩
    have hZ := (isZMatrix_circulant3_iff α₀ α₁ α₂).mpr ⟨h1.le, h2.le⟩
    have hdiag : ∀ k : Fin 3, 0 ≤ circulant3 α₀ α₁ α₂ k k := fun k ↦ by
      fin_cases k <;> simpa [circulant3_def] using h0
    refine isF0Matrix_iff.mpr ⟨by simp, hZ,
      fun s hs ↦ isMMatrix_of_card_le_one (by simpa using hs) fun i ↦ by
        rw [principalSubmatrix_apply]; exact hdiag i.1, ⟨{0, 1}, by decide, ?_⟩⟩
    refine isN0Matrix_iff.mpr ⟨Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
        rw [principalSubmatrix_apply]
        exact (Matrix.isZMatrix_iff.mp hZ) (fun h ↦ hij (Subtype.ext h)), ?_, fun t ht ↦ ?_⟩
    · rw [det_principalSubmatrix, principalMinor_circulant3_card_two α₀ α₁ α₂ (by decide)]; linarith
    · have hlt_card : t.card ≤ 1 := by
        have hle := Finset.card_le_univ t
        have h2 : Fintype.card ({0, 1} : Finset (Fin 3)) = 2 := by decide
        have hne : t.card ≠ 2 := fun h ↦ ht (Finset.eq_univ_of_card t (h.trans h2.symm))
        omega
      exact isMMatrix_of_card_le_one (by simpa using hlt_card) fun i ↦ by
        rw [principalSubmatrix_apply, principalSubmatrix_apply]; exact hdiag i.1.1

/-- Algebraic cofactor identities in $\mathcal{C}^{(-1)}$. -/
private theorem circulant3SumNegOne_cofactor_identities {α₀ α₁ α₂ : ℝ} (hsum : α₀ + α₁ + α₂ = -1) :
    let a := (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re
    let b := (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im
    3 * (α₀ ^ 2 - α₁ * α₂) = (a - 1) ^ 2 + b ^ 2 - 1 ∧
    3 * (α₂ ^ 2 - α₀ * α₁) = (a + 1 / 2) ^ 2 + (b + Real.sqrt 3 / 2) ^ 2 - 1 ∧
    3 * (α₁ ^ 2 - α₀ * α₂) = (a + 1 / 2) ^ 2 + (b - Real.sqrt 3 / 2) ^ 2 - 1 := by
  dsimp only
  rw [circulantEigenvalue_circulant3_re, circulantEigenvalue_circulant3_im]
  have h0 : α₀ = -1 - α₁ - α₂ := by linarith
  have hp : Real.sqrt 3 / 2 * (α₁ - α₂) + Real.sqrt 3 / 2 =
      Real.sqrt 3 / 2 * (α₁ - α₂ + 1) := by ring
  have hm : Real.sqrt 3 / 2 * (α₁ - α₂) - Real.sqrt 3 / 2 =
      Real.sqrt 3 / 2 * (α₁ - α₂ - 1) := by ring
  subst h0
  exact ⟨by rw [sq_sqrt3_half_mul]; ring,
    by rw [hp, sq_sqrt3_half_mul]; ring,
    by rw [hm, sq_sqrt3_half_mul]; ring⟩

/-- Algebraic cofactor identities in $\mathcal{C}^{(1)}$. -/
private theorem circulant3SumOne_cofactor_identities {α₀ α₁ α₂ : ℝ} (hsum : α₀ + α₁ + α₂ = 1) :
    let a := (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re
    let b := (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im
    3 * (α₂ ^ 2 - α₀ * α₁) = (a - 1 / 2) ^ 2 + (b - Real.sqrt 3 / 2) ^ 2 - 1 ∧
    3 * (α₁ ^ 2 - α₀ * α₂) = (a - 1 / 2) ^ 2 + (b + Real.sqrt 3 / 2) ^ 2 - 1 := by
  dsimp only
  rw [circulantEigenvalue_circulant3_re, circulantEigenvalue_circulant3_im]
  have h0 : α₀ = 1 - α₁ - α₂ := by linarith
  have hm : Real.sqrt 3 / 2 * (α₁ - α₂) - Real.sqrt 3 / 2 =
      Real.sqrt 3 / 2 * (α₁ - α₂ - 1) := by ring
  have hp : Real.sqrt 3 / 2 * (α₁ - α₂) + Real.sqrt 3 / 2 =
      Real.sqrt 3 / 2 * (α₁ - α₂ + 1) := by ring
  subst h0
  exact ⟨by rw [hm, sq_sqrt3_half_mul]; ring, by rw [hp, sq_sqrt3_half_mul]; ring⟩

private theorem nonpos_pair_iff_sqrt3_abs {u v : ℝ} :
    u + v / Real.sqrt 3 ≤ 0 ∧ u - v / Real.sqrt 3 ≤ 0 ↔ Real.sqrt 3 * |v| ≤ -3 * u := by
  have hrt_pos : 0 < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiv : v / Real.sqrt 3 = v * Real.sqrt 3 / 3 := by field_simp [hrt_pos.ne']; rw [hsq3]
  rw [hdiv]
  constructor
  · rintro ⟨h1, h2⟩
    have hmul : |v * Real.sqrt 3| ≤ -3 * u := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hrt_pos] at hmul; linarith
  · intro h
    have ⟨hlo, hhi⟩ := abs_le.mp (show |v * Real.sqrt 3| ≤ -3 * u by
      rw [abs_mul, abs_of_pos hrt_pos]; linarith)
    exact ⟨by linarith, by linarith⟩

private theorem neg_pair_iff_sqrt3_abs {u v : ℝ} :
    u + v / Real.sqrt 3 < 0 ∧ u - v / Real.sqrt 3 < 0 ↔ Real.sqrt 3 * |v| < -3 * u := by
  have hrt_pos : 0 < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiv : v / Real.sqrt 3 = v * Real.sqrt 3 / 3 := by field_simp [hrt_pos.ne']; rw [hsq3]
  rw [hdiv]
  constructor
  · rintro ⟨h1, h2⟩
    have hmul : |v * Real.sqrt 3| < -3 * u := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hrt_pos] at hmul; linarith
  · intro h
    have ⟨hlo, hhi⟩ := abs_lt.mp (show |v * Real.sqrt 3| < -3 * u by
      rw [abs_mul, abs_of_pos hrt_pos]; linarith)
    exact ⟨by linarith, by linarith⟩

private theorem sum_sq_pos_iff (a b : ℝ) : 0 < a ^ 2 + b ^ 2 ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro h; by_contra h0; push Not at h0; rw [h0.1, h0.2] at h; norm_num at h
  · rintro (ha | hb)
    · exact lt_of_le_of_ne (by positivity) (fun h ↦ ha (by nlinarith [sq_nonneg b]))
    · exact lt_of_le_of_ne (by positivity) (fun h ↦ hb (by nlinarith [sq_nonneg a]))

private theorem nonpos_of_div_nonpos_of_pos {x d : ℝ} (h : x / d ≤ 0) (hd : 0 < d) : x ≤ 0 := by
  have hm := mul_nonpos_of_nonpos_of_nonneg h hd.le; rwa [div_mul_cancel₀ _ hd.ne'] at hm

private theorem nonneg_of_div_nonpos_of_neg {x d : ℝ} (h : x / d ≤ 0) (hd : d < 0) : 0 ≤ x := by
  have hm := mul_nonneg_of_nonpos_of_nonpos h hd.le; rwa [div_mul_cancel₀ _ hd.ne] at hm

private theorem nonpos_of_div_nonneg_of_neg {x d : ℝ} (h : 0 ≤ x / d) (hd : d < 0) : x ≤ 0 := by
  have hm := mul_nonpos_of_nonneg_of_nonpos h hd.le; rwa [div_mul_cancel₀ _ hd.ne] at hm

private theorem pos_of_div_neg_of_neg {x d : ℝ} (h : x / d < 0) (hd : d < 0) : 0 < x := by
  have hm := mul_pos_of_neg_of_neg h hd; rwa [div_mul_cancel₀ _ hd.ne] at hm

private theorem circulant3_inv_minor_eq {α₀ α₁ α₂ : ℝ} (hd : (circulant3 α₀ α₁ α₂).det ≠ 0) :
    ((α₀ ^ 2 - α₁ * α₂) / (circulant3 α₀ α₁ α₂).det) ^ 2 -
      ((α₂ ^ 2 - α₀ * α₁) / (circulant3 α₀ α₁ α₂).det) *
        ((α₁ ^ 2 - α₀ * α₂) / (circulant3 α₀ α₁ α₂).det) =
      α₀ / (circulant3 α₀ α₁ α₂).det := by
  have hjac : (α₀ ^ 2 - α₁ * α₂) ^ 2 - (α₂ ^ 2 - α₀ * α₁) * (α₁ ^ 2 - α₀ * α₂) =
      α₀ * (circulant3 α₀ α₁ α₂).det := by rw [det_circulant3]; ring
  field_simp [hd]; exact hjac

/-- Fiedler–Markham–Neumann Theorem 4.2 (`main.tex:260`): a matrix $A \in \mathcal{C}^{(1)}$ with
$z_A = a + i b$ is an $M$-matrix iff $1 + \sqrt{3} |b| \le a$. -/
theorem isMMatrix_of_isCirculant3SumOne_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumOne A) :
    A.IsMMatrix ↔
      1 + Real.sqrt 3 * |(circulantEigenvalue A).im| ≤ (circulantEigenvalue A).re := by
  obtain ⟨α₀, α₁, α₂, hsum, rfl⟩ := isCirculant3SumOne_iff.mp hA
  obtain ⟨_, hα₁, hα₂⟩ := circulant3SumOne_entries hsum
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re = a at hα₁ hα₂ ⊢
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im = b at hα₁ hα₂ ⊢
  have hle_iff : α₁ ≤ 0 ∧ α₂ ≤ 0 ↔ 1 + Real.sqrt 3 * |b| ≤ a := by
    rw [hα₁, hα₂, nonpos_pair_iff_sqrt3_abs]; constructor <;> intro h <;> linarith
  rw [isMMatrix_circulant3_iff]
  refine ⟨fun h ↦ hle_iff.mp ⟨h.1, h.2.1⟩, fun h ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hle_iff.mpr h
  refine ⟨h1, h2, by linarith, ?_, ?_⟩
  · rw [show α₀ = 1 - α₁ - α₂ by linarith]; nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
  · rw [det_circulant3_eq_eigenvalue, hsum, one_mul]; positivity

/-- Smith Theorem 3.1 (`main.tex:262-265`): a matrix $A \in \mathcal{C}^{(-1)}$ with
$z_A = a + i b$ is an $N_0$-matrix iff $a \ge \max\{\frac{1}{2}, -1 + \sqrt{3}|b|\}$ and
$(a - 1)^2 + b^2 \ge 1$. -/
theorem isN0Matrix_of_isCirculant3SumNegOne_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumNegOne A) :
    IsN0Matrix A ↔
      max (1 / 2 : ℝ) (-1 + Real.sqrt 3 * |(circulantEigenvalue A).im|) ≤
          (circulantEigenvalue A).re ∧
        1 ≤ ((circulantEigenvalue A).re - 1) ^ 2 + (circulantEigenvalue A).im ^ 2 := by
  obtain ⟨α₀, α₁, α₂, hsum, rfl⟩ := isCirculant3SumNegOne_iff.mp hA
  obtain ⟨hα₀, hα₁, hα₂⟩ := circulant3SumNegOne_entries hsum
  obtain ⟨hcof0, _, _⟩ := circulant3SumNegOne_cofactor_identities hsum
  have hdet_eq : (circulant3 α₀ α₁ α₂).det =
      -((circulantEigenvalue (circulant3 α₀ α₁ α₂)).re ^ 2 +
        (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im ^ 2) := by
    rw [det_circulant3_eq_eigenvalue, hsum]; ring
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re = a at hα₀ hα₁ hα₂ hcof0 hdet_eq ⊢
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im = b at hα₁ hα₂ hcof0 hdet_eq ⊢
  have hle_iff : α₁ ≤ 0 ∧ α₂ ≤ 0 ↔ -1 + Real.sqrt 3 * |b| ≤ a := by
    rw [hα₁, hα₂, nonpos_pair_iff_sqrt3_abs]; constructor <;> intro h <;> linarith
  rw [isN0Matrix_circulant3_iff, max_le_iff]
  constructor
  · rintro ⟨h1, h2, _, h0, hc0⟩
    exact ⟨⟨by linarith [hα₀], hle_iff.mp ⟨h1, h2⟩⟩, by linarith [hcof0]⟩
  · rintro ⟨⟨ha, h12⟩, hcirc⟩
    obtain ⟨h1, h2⟩ := hle_iff.mpr h12
    exact ⟨h1, h2, by rw [hdet_eq]; nlinarith, by linarith [hα₀], by linarith [hcof0]⟩

end CirculantAlgebra

/-! ### 2. Section 4.3: Theorem 4.17, counterexamples to (i)(2)–(3) and (ii), and sharp repairs -/

section CirculantTheorem4_17

/-- Theorem 4.17(i)(1) (`\label{circ}`, `main.tex:787-790, 820-828`): a matrix
$A \in \mathcal{C}^{(-1)}$ with $z_A = a + i b$ is an $F_0$-matrix iff
$a > -1 + |b|\sqrt{3}$, $a \ge \frac{1}{2}$, and $(a - 1)^2 + b^2 < 1$. -/
theorem isF0Matrix_of_isCirculant3SumNegOne_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumNegOne A) :
    IsF0Matrix A ↔
      -1 + |(circulantEigenvalue A).im| * Real.sqrt 3 < (circulantEigenvalue A).re ∧
      1 / 2 ≤ (circulantEigenvalue A).re ∧
      ((circulantEigenvalue A).re - 1) ^ 2 + (circulantEigenvalue A).im ^ 2 < 1 := by
  obtain ⟨α₀, α₁, α₂, hsum, rfl⟩ := isCirculant3SumNegOne_iff.mp hA
  obtain ⟨hα₀, hα₁, hα₂⟩ := circulant3SumNegOne_entries hsum
  obtain ⟨hcof0, _, _⟩ := circulant3SumNegOne_cofactor_identities hsum
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re = a at hα₀ hα₁ hα₂ hcof0 ⊢
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im = b at hα₁ hα₂ hcof0 ⊢
  have hlt_iff : α₁ < 0 ∧ α₂ < 0 ↔ -1 + |b| * Real.sqrt 3 < a := by
    rw [hα₁, hα₂, neg_pair_iff_sqrt3_abs]; constructor <;> intro h <;> linarith
  rw [isF0Matrix_circulant3_iff]
  constructor
  · rintro ⟨h0, h1, h2, hlt⟩
    exact ⟨hlt_iff.mp ⟨h1, h2⟩, by linarith [hα₀], by linarith [hcof0]⟩
  · rintro ⟨h12, ha, hcirc⟩
    obtain ⟨h1, h2⟩ := hlt_iff.mpr h12
    exact ⟨by linarith [hα₀], h1, h2, by linarith [hcof0]⟩

/-- Sharp repaired Theorem 4.17(ii) (`\label{circ}`, `main.tex:799-803, 850-861`): a matrix
$A \in \mathcal{C}^{(1)}$ with $z_A = a + i b$ is an inverse $M$-matrix iff
$(a - \frac{1}{2})^2 + (b - \frac{\sqrt{3}}{2})^2 \le 1$,
$(a - \frac{1}{2})^2 + (b + \frac{\sqrt{3}}{2})^2 \le 1$, and $(a, b) \ne (0, 0)$ (nonsingularity;
note that $(a, b) = (0, 0)$ corresponds to the singular matrix $\frac{1}{3} J$). -/
theorem isInverseMMatrix_of_isCirculant3SumOne_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumOne A) :
    IsInverseMMatrix A ↔
      ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
          ((circulantEigenvalue A).im - Real.sqrt 3 / 2) ^ 2 ≤ 1 ∧
      ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
          ((circulantEigenvalue A).im + Real.sqrt 3 / 2) ^ 2 ≤ 1 ∧
      ((circulantEigenvalue A).re ≠ 0 ∨ (circulantEigenvalue A).im ≠ 0) := by
  obtain ⟨α₀, α₁, α₂, hsum, rfl⟩ := isCirculant3SumOne_iff.mp hA
  obtain ⟨hcof1, hcof2⟩ := circulant3SumOne_cofactor_identities hsum
  have hdet_eq : (circulant3 α₀ α₁ α₂).det =
      (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re ^ 2 +
        (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im ^ 2 := by
    rw [det_circulant3_eq_eigenvalue, hsum, one_mul]
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re = a at hcof1 hcof2 hdet_eq ⊢
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im = b at hcof1 hcof2 hdet_eq ⊢
  have hdet_pos_iff : 0 < (circulant3 α₀ α₁ α₂).det ↔ a ≠ 0 ∨ b ≠ 0 := by
    rw [hdet_eq, sum_sq_pos_iff]
  have hunit_iff : IsUnit (circulant3 α₀ α₁ α₂) ↔ a ≠ 0 ∨ b ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← hdet_pos_iff]
    exact ⟨fun h ↦ lt_of_le_of_ne (by rw [hdet_eq]; positivity) h.symm, fun h ↦ h.ne'⟩
  rw [isInverseMMatrix_iff]
  constructor
  · rintro ⟨hu, _, hMinv⟩
    have hne : a ≠ 0 ∨ b ≠ 0 := hunit_iff.mp hu
    have hd_pos : 0 < (circulant3 α₀ α₁ α₂).det := hdet_pos_iff.mpr hne
    rw [inv_circulant3 hd_pos.ne', isMMatrix_circulant3_iff] at hMinv
    have h1 := nonpos_of_div_nonpos_of_pos hMinv.1 hd_pos
    have h2 := nonpos_of_div_nonpos_of_pos hMinv.2.1 hd_pos
    exact ⟨by linarith [hcof1], by linarith [hcof2], hne⟩
  · rintro ⟨hd1, hd2, hne⟩
    have hu : IsUnit (circulant3 α₀ α₁ α₂) := hunit_iff.mpr hne
    have hd_pos : 0 < (circulant3 α₀ α₁ α₂).det := hdet_pos_iff.mpr hne
    have h1 : α₂ ^ 2 - α₀ * α₁ ≤ 0 := by linarith [hcof1]
    have h2 : α₁ ^ 2 - α₀ * α₂ ≤ 0 := by linarith [hcof2]
    have hα0_pos : 0 < α₀ := by
      by_contra hle; push Not at hle
      by_cases h0 : α₀ = 0
      · rw [h0, zero_mul, sub_zero] at h1 h2
        linarith [show α₂ = 0 by nlinarith, show α₁ = 0 by nlinarith]
      · have hneg : α₀ < 0 := lt_of_le_of_ne hle h0
        linarith [show α₁ ≤ 0 by nlinarith [sq_nonneg α₂],
          show α₂ ≤ 0 by nlinarith [sq_nonneg α₁]]
    have hα1_nn : 0 ≤ α₁ := by nlinarith [sq_nonneg α₂]
    have hα2_nn : 0 ≤ α₂ := by nlinarith [sq_nonneg α₁]
    have hnn : (circulant3 α₀ α₁ α₂).IsEntrywiseNonneg :=
      Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [circulant3_def, hα0_pos.le, hα1_nn, hα2_nn]
    have hinv_M : (circulant3 α₀ α₁ α₂)⁻¹.IsMMatrix := by
      rw [inv_circulant3 hd_pos.ne', isMMatrix_circulant3_iff]
      have hβsum :
          (α₀ ^ 2 - α₁ * α₂) / (circulant3 α₀ α₁ α₂).det +
          (α₂ ^ 2 - α₀ * α₁) / (circulant3 α₀ α₁ α₂).det +
          (α₁ ^ 2 - α₀ * α₂) / (circulant3 α₀ α₁ α₂).det = 1 := by
        have hd_eq' : (circulant3 α₀ α₁ α₂).det =
            α₀ ^ 2 + α₁ ^ 2 + α₂ ^ 2 - α₀ * α₁ - α₁ * α₂ - α₂ * α₀ := by
          rw [det_circulant3, hsum, one_mul]
        field_simp [hd_pos.ne']; linarith [hd_eq']
      have hβ1 := div_nonpos_of_nonpos_of_nonneg h1 hd_pos.le
      have hβ2 := div_nonpos_of_nonpos_of_nonneg h2 hd_pos.le
      refine ⟨hβ1, hβ2, by linarith, ?_, ?_⟩
      · rw [circulant3_inv_minor_eq hd_pos.ne']; exact div_nonneg hα0_pos.le hd_pos.le
      · rw [← inv_circulant3 hd_pos.ne', Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_nonneg.mpr hd_pos.le
    exact ⟨hu, hnn, hinv_M⟩

/-- Theorem 4.17(ii) verbatim under the standing invertibility hypothesis `IsUnit A`
(`main.tex:799-803`). -/
theorem isInverseMMatrix_of_isCirculant3SumOne_of_isUnit_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumOne A) (hu : IsUnit A) :
    IsInverseMMatrix A ↔
      ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
          ((circulantEigenvalue A).im - Real.sqrt 3 / 2) ^ 2 ≤ 1 ∧
      ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
          ((circulantEigenvalue A).im + Real.sqrt 3 / 2) ^ 2 ≤ 1 := by
  rw [isInverseMMatrix_of_isCirculant3SumOne_iff hA]
  obtain ⟨α₀, α₁, α₂, hsum, rfl⟩ := isCirculant3SumOne_iff.mp hA
  have hd : (circulant3 α₀ α₁ α₂).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [det_circulant3_eq_eigenvalue, hsum, one_mul] at hd
  have hne : (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re ≠ 0 ∨
      (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im ≠ 0 :=
    (sum_sq_pos_iff _ _).mp (lt_of_le_of_ne (by positivity) hd.symm)
  simp [hne]

/-- Counterexample refuting the literal statement of Theorem 4.17(ii) (`main.tex:799-803`):
at $z_A = 0$, $A = \mathrm{circulant3}(\frac{1}{3}, \frac{1}{3}, \frac{1}{3}) \in \mathcal{C}^{(1)}$
satisfies both disk inequalities $(0 - \frac{1}{2})^2 + (0 \pm \frac{\sqrt{3}}{2})^2 = 1 \le 1$,
yet $\det A = 0$, so $A$ is singular and not an inverse $M$-matrix. -/
theorem not_theorem4_17_ii_literal :
    ¬ ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCirculant3SumOne A →
      (IsInverseMMatrix A ↔
        ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
            ((circulantEigenvalue A).im - Real.sqrt 3 / 2) ^ 2 ≤ 1 ∧
        ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
            ((circulantEigenvalue A).im + Real.sqrt 3 / 2) ^ 2 ≤ 1) := by
  intro hall
  let A : Matrix (Fin 3) (Fin 3) ℝ := circulant3 (1 / 3) (1 / 3) (1 / 3)
  have hA : IsCirculant3SumOne A :=
    isCirculant3SumOne_iff.mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, rfl⟩
  have hre : (circulantEigenvalue A).re = 0 := by
    simp only [A, circulantEigenvalue_circulant3_re]; norm_num
  have him : (circulantEigenvalue A).im = 0 := by
    simp only [A, circulantEigenvalue_circulant3_im]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinvM : IsInverseMMatrix A := (hall A hA).mpr (by
    rw [hre, him]; exact ⟨by nlinarith [hsq3], by nlinarith [hsq3]⟩)
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (isInverseMMatrix_iff.mp hinvM).1)
    (by simp only [A, det_circulant3]; ring)

/-- Sharp repaired Theorem 4.17(i)(2) (`main.tex:791-794, 830-838`): a matrix
$A \in \mathcal{C}^{(-1)}$ with $z_A = a + i b$ is an inverse $N_0$-matrix iff
$(a + \frac{1}{2})^2 + (b - \frac{\sqrt{3}}{2})^2 \ge 1$,
$(a + \frac{1}{2})^2 + (b + \frac{\sqrt{3}}{2})^2 \ge 1$,
$(a - 1)^2 + b^2 \le 1$, $a \le \frac{1}{2}$, and $(a, b) \ne (0, 0)$. -/
theorem isInverseN0Matrix_of_isCirculant3SumNegOne_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumNegOne A) :
    IsInverseN0Matrix A ↔
      1 ≤ ((circulantEigenvalue A).re + 1 / 2) ^ 2 +
          ((circulantEigenvalue A).im - Real.sqrt 3 / 2) ^ 2 ∧
      1 ≤ ((circulantEigenvalue A).re + 1 / 2) ^ 2 +
          ((circulantEigenvalue A).im + Real.sqrt 3 / 2) ^ 2 ∧
      ((circulantEigenvalue A).re - 1) ^ 2 + (circulantEigenvalue A).im ^ 2 ≤ 1 ∧
      (circulantEigenvalue A).re ≤ 1 / 2 ∧
      ((circulantEigenvalue A).re ≠ 0 ∨ (circulantEigenvalue A).im ≠ 0) := by
  obtain ⟨α₀, α₁, α₂, hsum, rfl⟩ := isCirculant3SumNegOne_iff.mp hA
  obtain ⟨hα₀, _, _⟩ := circulant3SumNegOne_entries hsum
  obtain ⟨hcof0, hcof1, hcof2⟩ := circulant3SumNegOne_cofactor_identities hsum
  have hdet_eq : (circulant3 α₀ α₁ α₂).det =
      -((circulantEigenvalue (circulant3 α₀ α₁ α₂)).re ^ 2 +
        (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im ^ 2) := by
    rw [det_circulant3_eq_eigenvalue, hsum]; ring
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re = a at hα₀ hcof0 hcof1 hcof2 hdet_eq ⊢
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im = b at hcof0 hcof1 hcof2 hdet_eq ⊢
  have hdet_neg_iff : (circulant3 α₀ α₁ α₂).det < 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
    rw [hdet_eq, neg_lt_zero, sum_sq_pos_iff]
  have hunit_iff : IsUnit (circulant3 α₀ α₁ α₂) ↔ a ≠ 0 ∨ b ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← hdet_neg_iff]
    exact ⟨fun h ↦ lt_of_le_of_ne (by rw [hdet_eq]; nlinarith [sq_nonneg a, sq_nonneg b]) h,
      fun h ↦ h.ne⟩
  rw [isInverseN0Matrix_iff]
  constructor
  · rintro ⟨hu, _, hNinv⟩
    have hne : a ≠ 0 ∨ b ≠ 0 := hunit_iff.mp hu
    have hd_neg : (circulant3 α₀ α₁ α₂).det < 0 := hdet_neg_iff.mpr hne
    rw [inv_circulant3 hd_neg.ne, isN0Matrix_circulant3_iff] at hNinv
    obtain ⟨hβ1, hβ2, _, hβ0, hβ12⟩ := hNinv
    have h1 := nonneg_of_div_nonpos_of_neg hβ1 hd_neg
    have h2 := nonneg_of_div_nonpos_of_neg hβ2 hd_neg
    have h0 := nonpos_of_div_nonneg_of_neg hβ0 hd_neg
    rw [circulant3_inv_minor_eq hd_neg.ne] at hβ12
    have hα0_le := nonpos_of_div_nonneg_of_neg hβ12 hd_neg
    exact ⟨by linarith [hcof2], by linarith [hcof1], by linarith [hcof0], by linarith [hα₀], hne⟩
  · rintro ⟨hd1, hd2, hcirc, ha, hne⟩
    have hu : IsUnit (circulant3 α₀ α₁ α₂) := hunit_iff.mpr hne
    have hd_neg : (circulant3 α₀ α₁ α₂).det < 0 := hdet_neg_iff.mpr hne
    have hα0_le : α₀ ≤ 0 := by linarith [hα₀]
    have hinv_N0 : IsN0Matrix (circulant3 α₀ α₁ α₂)⁻¹ := by
      rw [inv_circulant3 hd_neg.ne, isN0Matrix_circulant3_iff]
      refine ⟨div_nonpos_of_nonneg_of_nonpos (by linarith [hcof1]) hd_neg.le,
        div_nonpos_of_nonneg_of_nonpos (by linarith [hcof2]) hd_neg.le, ?_,
        div_nonneg_of_nonpos (by linarith [hcof0]) hd_neg.le, ?_⟩
      · rw [← inv_circulant3 hd_neg.ne, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_lt_zero.mpr hd_neg
      · rw [circulant3_inv_minor_eq hd_neg.ne]
        exact div_nonneg_of_nonpos hα0_le hd_neg.le
    have hA_le : ∀ i j, circulant3 α₀ α₁ α₂ i j ≤ 0 := by
      have ha_nn : 0 ≤ a := by nlinarith [sq_nonneg b]
      have hα12_sum : α₁ + α₂ < 0 := by linarith [hα₀]
      have hα12_prod : 0 ≤ α₁ * α₂ := by nlinarith [sq_nonneg α₀, hcof0]
      have hα1_le : α₁ ≤ 0 := by
        by_contra hpos; push Not at hpos; linarith [nonneg_of_mul_nonneg_right hα12_prod hpos]
      have hα2_le : α₂ ≤ 0 := by
        by_contra hpos; push Not at hpos; linarith [nonneg_of_mul_nonneg_left hα12_prod hpos]
      intro i j; fin_cases i <;> fin_cases j <;> simp [circulant3_def, hα0_le, hα1_le, hα2_le]
    exact ⟨hu, hA_le, hinv_N0⟩

/-- Sharp repaired Theorem 4.17(i)(3) (`main.tex:795-798, 840-848`): a matrix
$A \in \mathcal{C}^{(-1)}$ with $z_A = a + i b$ is an inverse $F_0$-matrix iff
$\frac{1}{2} < a$ and $(a - 1)^2 + b^2 \le 1$. (Note that $\frac{1}{2} < a$ automatically implies
$(a + \frac{1}{2})^2 + (b \pm \frac{\sqrt{3}}{2})^2 > 1$ and $A$ invertible.) -/
theorem isInverseF0Matrix_of_isCirculant3SumNegOne_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsCirculant3SumNegOne A) :
    IsInverseF0Matrix A ↔
      1 / 2 < (circulantEigenvalue A).re ∧
      ((circulantEigenvalue A).re - 1) ^ 2 + (circulantEigenvalue A).im ^ 2 ≤ 1 := by
  obtain ⟨α₀, α₁, α₂, hsum, rfl⟩ := isCirculant3SumNegOne_iff.mp hA
  obtain ⟨hα₀, _, _⟩ := circulant3SumNegOne_entries hsum
  obtain ⟨hcof0, hcof1, hcof2⟩ := circulant3SumNegOne_cofactor_identities hsum
  have hdet_eq : (circulant3 α₀ α₁ α₂).det =
      -((circulantEigenvalue (circulant3 α₀ α₁ α₂)).re ^ 2 +
        (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im ^ 2) := by
    rw [det_circulant3_eq_eigenvalue, hsum]; ring
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).re = a at hα₀ hcof0 hcof1 hcof2 hdet_eq ⊢
  generalize (circulantEigenvalue (circulant3 α₀ α₁ α₂)).im = b at hcof0 hcof1 hcof2 hdet_eq ⊢
  rw [isInverseF0Matrix_iff]
  constructor
  · rintro ⟨hu, hFinv⟩
    have hd_ne : (circulant3 α₀ α₁ α₂).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    have hd_neg : (circulant3 α₀ α₁ α₂).det < 0 :=
      lt_of_le_of_ne (by rw [hdet_eq]; nlinarith [sq_nonneg a, sq_nonneg b]) hd_ne
    rw [inv_circulant3 hd_neg.ne, isF0Matrix_circulant3_iff] at hFinv
    obtain ⟨hβ0, _, _, hβlt⟩ := hFinv
    have h0 := nonpos_of_div_nonneg_of_neg hβ0 hd_neg
    have hα0_pos : 0 < α₀ :=
      pos_of_div_neg_of_neg (by linarith [circulant3_inv_minor_eq hd_neg.ne]) hd_neg
    exact ⟨by linarith [hα₀], by linarith [hcof0]⟩
  · rintro ⟨ha, hcirc⟩
    have hd_neg : (circulant3 α₀ α₁ α₂).det < 0 := by rw [hdet_eq]; nlinarith
    have hu : IsUnit (circulant3 α₀ α₁ α₂) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd_neg.ne)
    have h1 : 0 < α₂ ^ 2 - α₀ * α₁ := by nlinarith [sq_nonneg (b + Real.sqrt 3 / 2), hcof1]
    have h2 : 0 < α₁ ^ 2 - α₀ * α₂ := by nlinarith [sq_nonneg (b - Real.sqrt 3 / 2), hcof2]
    have hinv_F0 : IsF0Matrix (circulant3 α₀ α₁ α₂)⁻¹ := by
      rw [inv_circulant3 hd_neg.ne, isF0Matrix_circulant3_iff]
      have hminor_eq := circulant3_inv_minor_eq hd_neg.ne
      have hlt : α₀ / (circulant3 α₀ α₁ α₂).det < 0 :=
        div_neg_of_pos_of_neg (by linarith [hα₀]) hd_neg
      exact ⟨div_nonneg_of_nonpos (by linarith [hcof0]) hd_neg.le,
        div_neg_of_pos_of_neg h1 hd_neg, div_neg_of_pos_of_neg h2 hd_neg, by linarith⟩
    exact ⟨hu, hinv_F0⟩

/-- Counterexample refuting the literal statement of Theorem 4.17(i)(2) (`main.tex:791-794`):
at $z_A = \frac{1}{2}$, $A = \mathrm{circulant3}(0, -\frac{1}{2}, -\frac{1}{2}) \in
\mathcal{C}^{(-1)}$ is an inverse $N_0$-matrix, yet
$(a - \frac{1}{2})^2 + (b - \frac{\sqrt{3}}{2})^2 = \frac{3}{4} < 1$. -/
theorem not_theorem4_17_i_2_literal :
    ¬ ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCirculant3SumNegOne A →
      (IsInverseN0Matrix A ↔
        1 ≤ ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
            ((circulantEigenvalue A).im - Real.sqrt 3 / 2) ^ 2 ∧
        1 ≤ ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
            ((circulantEigenvalue A).im + Real.sqrt 3 / 2) ^ 2 ∧
        (circulantEigenvalue A).re ≤ 1 / 2) := by
  intro hall
  let A : Matrix (Fin 3) (Fin 3) ℝ := circulant3 0 (-1 / 2) (-1 / 2)
  have hA : IsCirculant3SumNegOne A :=
    isCirculant3SumNegOne_iff.mpr ⟨0, -1 / 2, -1 / 2, by norm_num, rfl⟩
  have hre : (circulantEigenvalue A).re = 1 / 2 := by
    simp only [A, circulantEigenvalue_circulant3_re]; norm_num
  have him : (circulantEigenvalue A).im = 0 := by
    simp only [A, circulantEigenvalue_circulant3_im]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinvN0 : IsInverseN0Matrix A := by
    rw [isInverseN0Matrix_of_isCirculant3SumNegOne_iff hA, hre, him]
    exact ⟨by nlinarith [hsq3], by nlinarith [hsq3], by norm_num, by norm_num, Or.inl (by norm_num)⟩
  have hlit := (hall A hA).mp hinvN0
  rw [hre, him] at hlit
  nlinarith [hlit.1, hsq3]

/-- Counterexample refuting the literal statement of Theorem 4.17(i)(3) (`main.tex:795-798`):
at $z_A = 3$, $A = \mathrm{circulant3}(\frac{5}{3}, -\frac{4}{3}, -\frac{4}{3}) \in
\mathcal{C}^{(-1)}$ satisfies the literal inequalities
$(a - \frac{1}{2})^2 + (b \pm \frac{\sqrt{3}}{2})^2 \ge 1$ and $a > \frac{1}{2}$, yet $A^{-1}$ has
negative diagonal $-\frac{1}{9}$, so $A$ is not an inverse $F_0$-matrix. -/
theorem not_theorem4_17_i_3_literal :
    ¬ ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCirculant3SumNegOne A →
      (IsInverseF0Matrix A ↔
        1 ≤ ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
            ((circulantEigenvalue A).im - Real.sqrt 3 / 2) ^ 2 ∧
        1 ≤ ((circulantEigenvalue A).re - 1 / 2) ^ 2 +
            ((circulantEigenvalue A).im + Real.sqrt 3 / 2) ^ 2 ∧
        1 / 2 < (circulantEigenvalue A).re) := by
  intro hall
  let A : Matrix (Fin 3) (Fin 3) ℝ := circulant3 (5 / 3) (-4 / 3) (-4 / 3)
  have hA : IsCirculant3SumNegOne A :=
    isCirculant3SumNegOne_iff.mpr ⟨5 / 3, -4 / 3, -4 / 3, by norm_num, rfl⟩
  have hre : (circulantEigenvalue A).re = 3 := by
    simp only [A, circulantEigenvalue_circulant3_re]; norm_num
  have him : (circulantEigenvalue A).im = 0 := by
    simp only [A, circulantEigenvalue_circulant3_im]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsharp := (isInverseF0Matrix_of_isCirculant3SumNegOne_iff hA).mp ((hall A hA).mpr (by
    rw [hre, him]; exact ⟨by nlinarith [hsq3], by nlinarith [hsq3], by norm_num⟩))
  rw [hre, him] at hsharp
  norm_num at hsharp

end CirculantTheorem4_17

end Papers.arxiv_2305_05547
