module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Octavio
   Quintana, "Infinite affine, hyperbolic and Lorentzian Weyl groups with their associated
   Calogero models", arXiv:2307.02613, https://arxiv.org/abs/2307.02613, DOI:
   https://doi.org/10.1088/1751-8121/ad1d8f. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Foundations for the `(A₂)_{-2}` Lorentzian Kac–Moody Weyl Group

This module constructs the canonical algebraic and geometric structures for Section 2 of
Correa–Fring–Quintana (`arXiv:2307.02613`):

1. The `5 × 5` generalized Cartan matrix `a2ExtCartanMatrix` of `(A₂)_{-2}` (rows/columns indexed
   by `Fin 5` corresponding to `-2, -1, 0, 1, 2`), its determinant `-6`, characteristic polynomial
   `(X - 1)(X - 3)(X^3 - 6X^2 + 8X + 2)`, and verification of all five real eigenvalues
   (with a unique negative eigenvalue).
2. The Coxeter matrix `a2ExtCoxeterMatrix` and Coxeter group `a2ExtCoxeterMatrix.Group`.
3. The `3 + 4` Lorentzian bilinear form `lorentzianBilin7 : LinearMap.BilinForm ℝ (Fin 7 → ℝ)`,
   the five simple roots `a2ExtSimpleRoot`, the Cartan pairing identity, and the Diophantine
   equivalence `α · α = 2` (Eq. (126)).
4. The orthogonal Weyl reflections `a2ExtSimpleRefl` on `Fin 7 → ℝ`, their integer reflection
   matrices `Matrix.reflMatrix a2ExtCartanMatrix i` on root coordinates, the Coxeter group
   homomorphism `a2ExtWeylRep : a2ExtCoxeterMatrix.Group →* ((Fin 7 → ℝ) ≃ₗ[ℝ] (Fin 7 → ℝ))`,
   and the finite and infinite Coxeter elements (`σ_{A2}`, `σ_{A3}`, `σ_{A4}`, `σ_{A12}`, `σ_a`,
   `σ_h`, `σ_L`).

## Source correspondence

* `LorentzianWeyl.tex` §2.

## Formalization Notes

None in §2 foundational definitions (the characteristic polynomial of `K` has constant term `+2`
in the cubic factor `(λ - 1)(λ - 3)(λ^3 - 6λ^2 + 8λ + 2)`, matching all five eigenvalues in the
source text).
-/

public section

namespace Papers.arxiv_2307_02613

open Matrix LinearMap Real Polynomial

/-! ### `(A₂)_{-2}` Cartan matrix, Coxeter matrix, and eigenvalues -/

/-- The `5 × 5` generalized Cartan matrix `K` of `(A₂)_{-2}` with rows and columns in the order
`-2, -1, 0, 1, 2` (indexed by `0, 1, 2, 3, 4 : Fin 5`). -/
def a2ExtCartanMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
        (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
        (i.val = 2 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 2) ∨
        (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then -1
    else 0

@[simp]
theorem a2ExtCartanMatrix_apply (i j : Fin 5) :
    a2ExtCartanMatrix i j =
      if i = j then 2
      else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
          (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
          (i.val = 2 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 2) ∨
          (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then -1
      else 0 := (rfl)

/-- Helper for fast evaluation of `5 × 5` determinants over commutative rings without `decide`. -/
private lemma det_fin5 {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.det = ∑ j : Fin 5, (-1) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero A

private lemma det_fin4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = ∑ j : Fin 4, (-1) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero A

/-- `a2ExtCartanMatrix` is symmetric. -/
theorem a2ExtCartanMatrix_isSymm : a2ExtCartanMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `a2ExtCartanMatrix` is nonsingular with determinant `-6`. -/
theorem a2ExtCartanMatrix_det : a2ExtCartanMatrix.det = -6 := by
  rw [det_fin5]
  simp only [Fin.sum_univ_five, det_fin4, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succAbove, a2ExtCartanMatrix_apply]
  norm_num [Fin.ext_iff]

/-- Exact characteristic polynomial of `a2ExtCartanMatrix`:
`det(X I - K) = (X - 1)(X - 3)(X^3 - 6 X^2 + 8 X + 2)`. -/
theorem a2ExtCartanMatrix_charpoly :
    a2ExtCartanMatrix.charpoly =
      (X - 1) * (X - C 3) * (X ^ 3 - C 6 * X ^ 2 + C 8 * X + C 2) := by
  rw [Matrix.charpoly, det_fin5]
  simp only [Fin.sum_univ_five, det_fin4, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.succAbove,
    a2ExtCartanMatrix_apply]
  norm_num [Fin.ext_iff]
  ring

/-- The Coxeter matrix associated to the `(A₂)_{-2}` Dynkin diagram: diagonal `1`, `3` along
adjacent vertices (`K_{ij} = -1`), and `2` along non-adjacent vertices (`K_{ij} = 0`). -/
def a2ExtCoxeterMatrix : CoxeterMatrix (Fin 5) where
  M := Matrix.of fun i j ↦
    if i = j then 1
    else if a2ExtCartanMatrix i j = -1 then 3
    else 2
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by
    fin_cases i <;> rfl
  off_diagonal i j h := by
    fin_cases i <;> fin_cases j <;> revert h <;> decide

@[simp]
theorem a2ExtCoxeterMatrix_apply (i j : Fin 5) :
    a2ExtCoxeterMatrix i j =
      if i = j then 1 else if a2ExtCartanMatrix i j = -1 then 3 else 2 := (rfl)

/-- The Lorentzian parameter `λ = (1 / 3) * arctan (√(37 / 3) / 3)` used in the trigonometric
form of the cubic eigenvalues of `a2ExtCartanMatrix`. -/
noncomputable def a2ExtEigAngle : ℝ :=
  (1 / 3 : ℝ) * Real.arctan (Real.sqrt (37 / 3 : ℝ) / 3)

theorem a2ExtEigAngle_def :
    a2ExtEigAngle = (1 / 3 : ℝ) * Real.arctan (Real.sqrt (37 / 3 : ℝ) / 3) := (rfl)

/-- The five eigenvalues of `a2ExtCartanMatrix`: `1`, `3`, `2 + (2 / √3) cos λ ± 2 sin λ`,
and `2 - (4 / √3) cos λ`. -/
noncomputable def a2ExtEig (j : Fin 5) : ℝ :=
  match j with
  | 0 => 1
  | 1 => 3
  | 2 => 2 + 2 / Real.sqrt 3 * Real.cos a2ExtEigAngle + 2 * Real.sin a2ExtEigAngle
  | 3 => 2 + 2 / Real.sqrt 3 * Real.cos a2ExtEigAngle - 2 * Real.sin a2ExtEigAngle
  | 4 => 2 - 4 / Real.sqrt 3 * Real.cos a2ExtEigAngle

private lemma cos_three_mul_a2ExtEigAngle :
    Real.cos (3 * a2ExtEigAngle) = 3 * Real.sqrt 3 / 8 := by
  have h3 : 3 * a2ExtEigAngle = Real.arctan (Real.sqrt (37 / 3 : ℝ) / 3) := by
    rw [a2ExtEigAngle_def]; ring
  rw [h3, Real.cos_arctan]
  have hsqrt : (Real.sqrt (37 / 3 : ℝ)) ^ 2 = 37 / 3 := Real.sq_sqrt (by positivity)
  have h1 : 1 + (Real.sqrt (37 / 3 : ℝ) / 3) ^ 2 = 64 / 27 := by
    calc
      1 + (Real.sqrt (37 / 3 : ℝ) / 3) ^ 2 = 1 + (Real.sqrt (37 / 3 : ℝ)) ^ 2 / 9 := by ring
      _ = 1 + (37 / 3 : ℝ) / 9 := by rw [hsqrt]
      _ = 64 / 27 := by norm_num
  have hsqrt27 : Real.sqrt (64 / 27 : ℝ) = 8 / (3 * Real.sqrt 3) := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 / (3 * Real.sqrt 3))]
    congr 1
    rw [div_pow, mul_pow, hs3]
    norm_num
  rw [h1, hsqrt27]
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs0]

private lemma depressed_cubic_of_cos {φ : ℝ} (hφ : Real.cos (3 * φ) = -(3 * Real.sqrt 3 / 8)) :
    let x := 2 + (4 / Real.sqrt 3) * Real.cos φ
    x ^ 3 - 6 * x ^ 2 + 8 * x + 2 = 0 := by
  have hcos3 : 4 * Real.cos φ ^ 3 - 3 * Real.cos φ = Real.cos (3 * φ) := by
    rw [← Real.cos_three_mul]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  intro x
  dsimp [x]
  calc
    (2 + 4 / Real.sqrt 3 * Real.cos φ) ^ 3 -
        6 * (2 + 4 / Real.sqrt 3 * Real.cos φ) ^ 2 +
        8 * (2 + 4 / Real.sqrt 3 * Real.cos φ) + 2
      = (64 / (Real.sqrt 3) ^ 3) * Real.cos φ ^ 3 - (16 / Real.sqrt 3) * Real.cos φ + 2 := by
          ring
    _ = (16 / (3 * Real.sqrt 3)) * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) + 2 := by
          have hpow : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
            calc
              Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
              _ = 3 * Real.sqrt 3 := by rw [hs]
          rw [hpow]
          field_simp [hs0]
          ring
    _ = (16 / (3 * Real.sqrt 3)) * (-(3 * Real.sqrt 3 / 8)) + 2 := by rw [hcos3, hφ]
    _ = 0 := by field_simp [hs0]; ring

private lemma a2ExtEigAngle_bounds : 0 < a2ExtEigAngle ∧ a2ExtEigAngle < Real.pi / 6 := by
  have hpos : 0 < Real.sqrt (37 / 3 : ℝ) / 3 := by positivity
  have h1 : 0 < Real.arctan (Real.sqrt (37 / 3 : ℝ) / 3) := Real.arctan_pos.mpr hpos
  have h2 : Real.arctan (Real.sqrt (37 / 3 : ℝ) / 3) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  rw [a2ExtEigAngle_def]
  constructor <;> linarith

/-- Every `a2ExtEig j` (`j : Fin 5`) is a root of the characteristic polynomial of
`a2ExtCartanMatrix` over `ℝ`. -/
theorem a2ExtEig_isRoot (j : Fin 5) :
    (a2ExtCartanMatrix.charpoly.map (algebraMap ℤ ℝ)).IsRoot (a2ExtEig j) := by
  rw [a2ExtCartanMatrix_charpoly]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, eq_intCast, Int.cast_ofNat]
  rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_mul]
  fin_cases j
  · simp [a2ExtEig]
  · simp [a2ExtEig]
  · refine mul_eq_zero_of_right _ ?_
    have hcos : a2ExtEig 2 = 2 + (4 / Real.sqrt 3) * Real.cos (a2ExtEigAngle - Real.pi / 3) := by
      dsimp [a2ExtEig]
      rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hs0 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hs0]
      ring
    have h3 : Real.cos (3 * (a2ExtEigAngle - Real.pi / 3)) = -(3 * Real.sqrt 3 / 8) := by
      rw [show 3 * (a2ExtEigAngle - Real.pi / 3) = 3 * a2ExtEigAngle - Real.pi by ring,
        Real.cos_sub_pi, cos_three_mul_a2ExtEigAngle]
    simpa [hcos] using depressed_cubic_of_cos h3
  · refine mul_eq_zero_of_right _ ?_
    have hcos : a2ExtEig 3 = 2 + (4 / Real.sqrt 3) * Real.cos (a2ExtEigAngle + Real.pi / 3) := by
      dsimp [a2ExtEig]
      rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hs0 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hs0]
      ring
    have h3 : Real.cos (3 * (a2ExtEigAngle + Real.pi / 3)) = -(3 * Real.sqrt 3 / 8) := by
      rw [show 3 * (a2ExtEigAngle + Real.pi / 3) = 3 * a2ExtEigAngle + Real.pi by ring,
        Real.cos_add_pi, cos_three_mul_a2ExtEigAngle]
    simpa [hcos] using depressed_cubic_of_cos h3
  · refine mul_eq_zero_of_right _ ?_
    have hcos : a2ExtEig 4 = 2 + (4 / Real.sqrt 3) * Real.cos (a2ExtEigAngle + Real.pi) := by
      dsimp [a2ExtEig]
      rw [Real.cos_add_pi]
      ring
    have h3 : Real.cos (3 * (a2ExtEigAngle + Real.pi)) = -(3 * Real.sqrt 3 / 8) := by
      rw [show 3 * (a2ExtEigAngle + Real.pi) = 3 * a2ExtEigAngle + 2 * Real.pi + Real.pi by ring,
        Real.cos_add_pi, Real.cos_add_two_pi, cos_three_mul_a2ExtEigAngle]
    simpa [hcos] using depressed_cubic_of_cos h3

/-- `a2ExtEig 4 = 2 - (4 / √3) cos λ` is strictly negative, while `a2ExtEig 0..3` are strictly
positive, establishing Lorentzian signature (precisely one negative eigenvalue). -/
theorem a2ExtEig_signs :
    0 < a2ExtEig 0 ∧ 0 < a2ExtEig 1 ∧ 0 < a2ExtEig 2 ∧ 0 < a2ExtEig 3 ∧ a2ExtEig 4 < 0 := by
  obtain ⟨hpos, hlt⟩ := a2ExtEigAngle_bounds
  have hcos_gt : Real.sqrt 3 / 2 < Real.cos a2ExtEigAngle := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos ⟨hpos.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith⟩ hlt
  have hsin_lt : Real.sin a2ExtEigAngle < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
  have hsin_pos : 0 < Real.sin a2ExtEigAngle :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  have hterm1 : 1 < 2 / Real.sqrt 3 * Real.cos a2ExtEigAngle := by
    have hmul : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) < 2 / Real.sqrt 3 * Real.cos a2ExtEigAngle :=
      mul_lt_mul_of_pos_left hcos_gt (by positivity)
    rwa [show 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 by field_simp [hs0]] at hmul
  have hterm4 : 2 < 4 / Real.sqrt 3 * Real.cos a2ExtEigAngle := by
    have hmul : 4 / Real.sqrt 3 * (Real.sqrt 3 / 2) < 4 / Real.sqrt 3 * Real.cos a2ExtEigAngle :=
      mul_lt_mul_of_pos_left hcos_gt (by positivity)
    rwa [show 4 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 by field_simp [hs0]; norm_num] at hmul
  refine ⟨by norm_num [a2ExtEig], by norm_num [a2ExtEig], ?_, ?_, ?_⟩
  · dsimp [a2ExtEig]; linarith
  · dsimp [a2ExtEig]; linarith
  · dsimp [a2ExtEig]; linarith

/-! ### `3 + 4` Lorentzian bilinear form, simple roots, and Diophantine equation -/

/-- The `3 + 4` Lorentzian metric matrix `η` on `ℝ⁷` corresponding to
`x · y = x₁y₁ + x₂y₂ + x₃y₃ - x₄y₅ - x₅y₄ - x₆y₇ - x₇y₆` (Eq. (118)). -/
def lorentzianMetric7 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    if (i.val < 3 ∧ i = j) then 1
    else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) ∨
        (i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5) then -1
    else 0

/-- The symmetric `3 + 4` Lorentzian bilinear form on `Fin 7 → ℝ` (Eq. (118)). -/
noncomputable def lorentzianBilin7 : LinearMap.BilinForm ℝ (Fin 7 → ℝ) :=
  Matrix.toBilin' lorentzianMetric7

theorem lorentzianBilin7_def :
    lorentzianBilin7 = Matrix.toBilin' lorentzianMetric7 := (rfl)

theorem lorentzianBilin7_apply (x y : Fin 7 → ℝ) :
    lorentzianBilin7 x y =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 -
        x 3 * y 4 - x 4 * y 3 - x 5 * y 6 - x 6 * y 5 := by
  rw [lorentzianBilin7_def, Matrix.toBilin'_apply]
  simp only [Fin.sum_univ_seven, lorentzianMetric7, Matrix.of_apply]
  norm_num [Fin.ext_iff]
  ring

theorem lorentzianBilin7_symm (x y : Fin 7 → ℝ) :
    lorentzianBilin7 x y = lorentzianBilin7 y x := by
  simp only [lorentzianBilin7_apply]; ring

/-- The five simple roots `α_{-2}, α_{-1}, α_0, α_1, α_2` of `(A₂)_{-2}` in `ℝ^{3+4}`
(Eqs. (110–115)), indexed by `0, 1, 2, 3, 4 : Fin 5`. -/
def a2ExtSimpleRoot (i : Fin 5) : Fin 7 → ℝ :=
  match i with
  | 0 => ![0, 0, 0, 1, 0, -1, 1]
  | 1 => ![0, 0, 0, -1, 1, 0, 0]
  | 2 => ![-1, 0, 1, 1, 0, 0, 0]
  | 3 => ![1, -1, 0, 0, 0, 0, 0]
  | 4 => ![0, 1, -1, 0, 0, 0, 0]

@[simp] theorem a2ExtSimpleRoot_zero : a2ExtSimpleRoot 0 = ![0, 0, 0, 1, 0, -1, 1] := (rfl)
@[simp] theorem a2ExtSimpleRoot_one : a2ExtSimpleRoot 1 = ![0, 0, 0, -1, 1, 0, 0] := (rfl)
@[simp] theorem a2ExtSimpleRoot_two : a2ExtSimpleRoot 2 = ![-1, 0, 1, 1, 0, 0, 0] := (rfl)
@[simp] theorem a2ExtSimpleRoot_three : a2ExtSimpleRoot 3 = ![1, -1, 0, 0, 0, 0, 0] := (rfl)
@[simp] theorem a2ExtSimpleRoot_four : a2ExtSimpleRoot 4 = ![0, 1, -1, 0, 0, 0, 0] := (rfl)

/-- The simple roots reproduce the `(A₂)_{-2}` Cartan matrix under `lorentzianBilin7`. -/
@[simp]
theorem lorentzianBilin7_simpleRoot (i j : Fin 5) :
    lorentzianBilin7 (a2ExtSimpleRoot i) (a2ExtSimpleRoot j) = (a2ExtCartanMatrix i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp [lorentzianBilin7_apply, a2ExtSimpleRoot, a2ExtCartanMatrix_apply] <;> norm_num

/-- Integer root-lattice map `(p, q, l, m, n) ↦ p α_{-2} + q α_{-1} + l α_0 + m α_1 + n α_2`
from Eq. (122). -/
noncomputable def a2ExtRootVec : (Fin 5 → ℤ) →+ (Fin 7 → ℝ) where
  toFun c := ∑ i : Fin 5, (c i : ℝ) • a2ExtSimpleRoot i
  map_zero' := by simp
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

theorem a2ExtRootVec_def (c : Fin 5 → ℤ) :
    a2ExtRootVec c = ∑ i : Fin 5, (c i : ℝ) • a2ExtSimpleRoot i := (rfl)

@[simp]
theorem a2ExtRootVec_single (i : Fin 5) (k : ℤ) :
    a2ExtRootVec (Pi.single i k) = (k : ℝ) • a2ExtSimpleRoot i := by
  rw [a2ExtRootVec_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem a2ExtRootVec_apply_coords (c : Fin 5 → ℤ) :
    a2ExtRootVec c =
      ![((c 3 - c 2 : ℤ) : ℝ), ((c 4 - c 3 : ℤ) : ℝ), ((c 2 - c 4 : ℤ) : ℝ),
        ((c 0 - c 1 + c 2 : ℤ) : ℝ), ((c 1 : ℤ) : ℝ), ((-c 0 : ℤ) : ℝ), ((c 0 : ℤ) : ℝ)] := by
  ext idx
  rw [a2ExtRootVec_def, Fin.sum_univ_five]
  fin_cases idx <;> simp <;> ring

/-- Equivalence between `α · α = 2` and the integer Diophantine equation (Eq. (126)):
`l^2 - l(m + n + q) + m^2 - mn + n^2 + p^2 - pq + q^2 = 1`. -/
theorem a2ExtDiophantine_iff (p q l m n : ℤ) :
    let α := a2ExtRootVec ![p, q, l, m, n]
    lorentzianBilin7 α α = 2 ↔
      l ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 + p ^ 2 - p * q + q ^ 2 = 1 := by
  intro α
  have hval : lorentzianBilin7 α α =
      ((2 * (l ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 + p ^ 2 - p * q + q ^ 2) : ℤ) :
        ℝ) := by
    dsimp [α]
    rw [a2ExtRootVec_apply_coords, lorentzianBilin7_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  rw [hval]
  constructor
  · intro h
    have hi : 2 * (l ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 + p ^ 2 - p * q + q ^ 2) =
        (2 : ℤ) := by
      exact_mod_cast h
    omega
  · intro h
    have hi : 2 * (l ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 + p ^ 2 - p * q + q ^ 2) =
        (2 : ℤ) := by
      omega
    exact_mod_cast hi

/-! ### Weyl reflections, coordinate actions, and Coxeter group homomorphism -/

private lemma a2ExtCartanMatrix_diag (i : Fin 5) : a2ExtCartanMatrix i i = 2 := by
  fin_cases i <;> rfl

private lemma a2ExtSimpleRefl_involutive (i : Fin 5) (x : Fin 7 → ℝ) :
    let y := x - (lorentzianBilin7 (a2ExtSimpleRoot i) x) • a2ExtSimpleRoot i
    y - (lorentzianBilin7 (a2ExtSimpleRoot i) y) • a2ExtSimpleRoot i = x := by
  intro y
  dsimp [y]
  rw [map_sub, map_smul, smul_eq_mul, lorentzianBilin7_simpleRoot, a2ExtCartanMatrix_diag]
  norm_num
  module

/-- The simple Weyl reflection `σ_i(x) = x - (α_i · x) α_i` on `Fin 7 → ℝ` (Eq. (130)),
packaged as a `LinearEquiv` (involution). -/
noncomputable def a2ExtSimpleRefl (i : Fin 5) : (Fin 7 → ℝ) ≃ₗ[ℝ] (Fin 7 → ℝ) where
  toFun x := x - (lorentzianBilin7 (a2ExtSimpleRoot i) x) • a2ExtSimpleRoot i
  invFun x := x - (lorentzianBilin7 (a2ExtSimpleRoot i) x) • a2ExtSimpleRoot i
  left_inv := a2ExtSimpleRefl_involutive i
  right_inv := a2ExtSimpleRefl_involutive i
  map_add' x y := by rw [map_add, add_smul]; abel
  map_smul' r x := by rw [map_smul, smul_eq_mul, smul_sub, smul_smul]; rfl

theorem a2ExtSimpleRefl_apply (i : Fin 5) (x : Fin 7 → ℝ) :
    a2ExtSimpleRefl i x = x - (lorentzianBilin7 (a2ExtSimpleRoot i) x) • a2ExtSimpleRoot i :=
  (rfl)

@[simp]
theorem a2ExtSimpleRefl_sq (i : Fin 5) :
    a2ExtSimpleRefl i * a2ExtSimpleRefl i = 1 := by
  refine LinearEquiv.ext fun x ↦ ?_
  rw [mul_apply_eq_comp]
  exact a2ExtSimpleRefl_involutive i x

/-- Every simple Weyl reflection preserves the `3 + 4` Lorentzian bilinear form. -/
@[simp]
theorem lorentzianBilin7_a2ExtSimpleRefl (i : Fin 5) (x y : Fin 7 → ℝ) :
    lorentzianBilin7 (a2ExtSimpleRefl i x) (a2ExtSimpleRefl i y) = lorentzianBilin7 x y := by
  have hdiag : lorentzianBilin7 (a2ExtSimpleRoot i) (a2ExtSimpleRoot i) = 2 := by
    rw [lorentzianBilin7_simpleRoot, a2ExtCartanMatrix_diag]
    norm_num
  simp only [a2ExtSimpleRefl_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hdiag]
  rw [lorentzianBilin7_symm x (a2ExtSimpleRoot i)]
  ring

/-- Action of `σ_i` on simple roots: `σ_i(α_j) = α_j - K_{ji} α_i`. -/
@[simp]
theorem a2ExtSimpleRefl_simpleRoot (i j : Fin 5) :
    a2ExtSimpleRefl i (a2ExtSimpleRoot j) =
      a2ExtSimpleRoot j - (a2ExtCartanMatrix j i : ℝ) • a2ExtSimpleRoot i := by
  rw [a2ExtSimpleRefl_apply, lorentzianBilin7_simpleRoot, a2ExtCartanMatrix_isSymm.apply j i]

/-- Action of `σ_i` on integer root coordinates via `Matrix.reflMatrix a2ExtCartanMatrix i`
(Eqs. (134–138)). -/
theorem a2ExtSimpleRefl_rootVec (i : Fin 5) (c : Fin 5 → ℤ) :
    a2ExtSimpleRefl i (a2ExtRootVec c) =
      a2ExtRootVec (Matrix.reflMatrix a2ExtCartanMatrix i *ᵥ c) := by
  rw [a2ExtRootVec_def, map_sum, a2ExtRootVec_def]
  simp only [map_smul, a2ExtSimpleRefl_simpleRoot, smul_sub, Finset.sum_sub_distrib]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.reflMatrix_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Int.cast_sub, Int.cast_sum,
    sub_smul, Finset.sum_sub_distrib]
  congr 1
  symm
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, Int.cast_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm (a2ExtCartanMatrix j i : ℝ), ← smul_smul]
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Explicit coordinate reflection formulas (Eqs. (134–138)) on `(p, q, l, m, n)`. -/
theorem a2ExtSimpleRefl_coords (p q l m n : ℤ) :
    a2ExtSimpleRefl 0 (a2ExtRootVec ![p, q, l, m, n]) = a2ExtRootVec ![q - p, q, l, m, n] ∧
    a2ExtSimpleRefl 1 (a2ExtRootVec ![p, q, l, m, n]) = a2ExtRootVec ![p, l + p - q, l, m, n] ∧
    a2ExtSimpleRefl 2 (a2ExtRootVec ![p, q, l, m, n]) = a2ExtRootVec ![p, q, q + m + n - l, m, n] ∧
    a2ExtSimpleRefl 3 (a2ExtRootVec ![p, q, l, m, n]) = a2ExtRootVec ![p, q, l, l + n - m, n] ∧
    a2ExtSimpleRefl 4 (a2ExtRootVec ![p, q, l, m, n]) = a2ExtRootVec ![p, q, l, m, l + m - n] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [a2ExtSimpleRefl_rootVec]
    congr 1
    ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, a2ExtCartanMatrix]
    ring

private lemma a2ExtSimpleRefl_liftable : a2ExtCoxeterMatrix.IsLiftable a2ExtSimpleRefl := by
  intro i j
  have hsq : ∀ k, (a2ExtSimpleRefl k * a2ExtSimpleRefl k) = 1 := a2ExtSimpleRefl_sq
  have h2 : ∀ {i j}, a2ExtCartanMatrix i j = 0 → i ≠ j →
      (a2ExtSimpleRefl i * a2ExtSimpleRefl j) ^ 2 = 1 := by
    intro i j h0 _
    refine LinearEquiv.ext fun x ↦ ?_
    have hij : lorentzianBilin7 (a2ExtSimpleRoot i) (a2ExtSimpleRoot j) = 0 := by
      rw [lorentzianBilin7_simpleRoot, h0, Int.cast_zero]
    have hji : lorentzianBilin7 (a2ExtSimpleRoot j) (a2ExtSimpleRoot i) = 0 := by
      rw [lorentzianBilin7_symm, hij]
    have hi2 : lorentzianBilin7 (a2ExtSimpleRoot i) (a2ExtSimpleRoot i) = 2 := by
      rw [lorentzianBilin7_simpleRoot, a2ExtCartanMatrix_diag]; norm_num
    have hj2 : lorentzianBilin7 (a2ExtSimpleRoot j) (a2ExtSimpleRoot j) = 2 := by
      rw [lorentzianBilin7_simpleRoot, a2ExtCartanMatrix_diag]; norm_num
    simp only [sq, mul_apply_eq_comp, FunLike.coe_one_eq_id, id_eq,
      a2ExtSimpleRefl_apply, map_sub, map_smul, hij, hji, hi2, hj2]
    module
  have h3 : ∀ {i j}, a2ExtCartanMatrix i j = -1 →
      (a2ExtSimpleRefl i * a2ExtSimpleRefl j) ^ 3 = 1 := by
    intro i j hm1
    refine LinearEquiv.ext fun x ↦ ?_
    have hij : lorentzianBilin7 (a2ExtSimpleRoot i) (a2ExtSimpleRoot j) = -1 := by
      rw [lorentzianBilin7_simpleRoot, hm1]; norm_num
    have hji : lorentzianBilin7 (a2ExtSimpleRoot j) (a2ExtSimpleRoot i) = -1 := by
      rw [lorentzianBilin7_symm, hij]
    have hi2 : lorentzianBilin7 (a2ExtSimpleRoot i) (a2ExtSimpleRoot i) = 2 := by
      rw [lorentzianBilin7_simpleRoot, a2ExtCartanMatrix_diag]; norm_num
    have hj2 : lorentzianBilin7 (a2ExtSimpleRoot j) (a2ExtSimpleRoot j) = 2 := by
      rw [lorentzianBilin7_simpleRoot, a2ExtCartanMatrix_diag]; norm_num
    simp only [pow_three, mul_apply_eq_comp, FunLike.coe_one_eq_id, id_eq,
      a2ExtSimpleRefl_apply, map_sub, map_smul, hij, hji, hi2, hj2]
    module
  fin_cases i <;> fin_cases j
  · simp [hsq 0]
  · exact h3 (by decide)
  · exact h2 (by decide) (by decide)
  · exact h2 (by decide) (by decide)
  · exact h2 (by decide) (by decide)
  · exact h3 (by decide)
  · simp [hsq 1]
  · exact h3 (by decide)
  · exact h2 (by decide) (by decide)
  · exact h2 (by decide) (by decide)
  · exact h2 (by decide) (by decide)
  · exact h3 (by decide)
  · simp [hsq 2]
  · exact h3 (by decide)
  · exact h3 (by decide)
  · exact h2 (by decide) (by decide)
  · exact h2 (by decide) (by decide)
  · exact h3 (by decide)
  · simp [hsq 3]
  · exact h3 (by decide)
  · exact h2 (by decide) (by decide)
  · exact h2 (by decide) (by decide)
  · exact h3 (by decide)
  · exact h3 (by decide)
  · simp [hsq 4]

/-- The canonical Weyl-group representation `W((A₂)_{-2}) →* GL(ℝ^{3+4})` obtained by lifting
the simple reflections through `CoxeterSystem.lift`. -/
noncomputable def a2ExtWeylRep :
    a2ExtCoxeterMatrix.Group →* ((Fin 7 → ℝ) ≃ₗ[ℝ] (Fin 7 → ℝ)) :=
  a2ExtCoxeterMatrix.toCoxeterSystem.lift ⟨a2ExtSimpleRefl, a2ExtSimpleRefl_liftable⟩

@[simp]
theorem a2ExtWeylRep_simple (i : Fin 5) :
    a2ExtWeylRep (a2ExtCoxeterMatrix.simple i) = a2ExtSimpleRefl i :=
  a2ExtCoxeterMatrix.toCoxeterSystem.lift_apply_simple a2ExtSimpleRefl_liftable i

/-- Every element of `W((A₂)_{-2})` acts orthogonally for `lorentzianBilin7`. -/
theorem lorentzianBilin7_a2ExtWeylRep (w : a2ExtCoxeterMatrix.Group) (x y : Fin 7 → ℝ) :
    lorentzianBilin7 (a2ExtWeylRep w x) (a2ExtWeylRep w y) = lorentzianBilin7 x y := by
  induction w using a2ExtCoxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [CoxeterMatrix.toCoxeterSystem_simple]
    simp only [map_mul, a2ExtWeylRep_simple, mul_apply_eq_comp,
      lorentzianBilin7_a2ExtSimpleRefl, ih]

/-! ### Finite and infinite Coxeter elements -/

/-- `σ_{A2} := σ₁ σ₂` in `W((A₂)_{-2})`. -/
def sigmaA2 : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 4

/-- `σ̃_{A2} := σ_{-2} σ_{-1}` in `W((A₂)_{-2})`. -/
def sigmaA2Tilde : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 1

/-- `σ̂_{A2} := σ_0 σ_1` in `W((A₂)_{-2})`. -/
def sigmaA2Hat : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3

/-- `σ̄_{A2} := σ_{-1} σ_0` in `W((A₂)_{-2})`. -/
def sigmaA2Bar : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 2

/-- `σ_{A3} := σ_{-2} σ_0 σ_{-1}` in `W((A₂)_{-2})`. -/
def sigmaA3 : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 1

/-- `σ_{A4} := σ_{-2} σ_0 σ_{-1} σ_1` in `W((A₂)_{-2})`. -/
def sigmaA4 : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 2 *
    a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 3

/-- `σ_{A12} := σ_1 σ_{-2} σ_{-1}` in `W((A₂)_{-2})`. -/
def sigmaA12 : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 1

/-- The affine Coxeter element `σ_a := σ_0 σ_1 σ_2` (Eq. (218)). -/
def sigmaA : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 4

/-- The hyperbolic Coxeter element `σ_h := σ_{-1} σ_0 σ_1 σ_2` (Eq. (302)). -/
def sigmaH : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 2 *
    a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 4

/-- The Lorentzian Coxeter element `σ_L := σ_{-2} σ_{-1} σ_0 σ_1 σ_2` (Eq. (437)). -/
def sigmaL : a2ExtCoxeterMatrix.Group :=
  a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 2 *
    a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 4

/-- Integer matrix `M` representing `σ_a` on root coordinates (Eq. (245)). -/
def sigmaAMat : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.reflMatrix a2ExtCartanMatrix 2 *
    Matrix.reflMatrix a2ExtCartanMatrix 3 *
    Matrix.reflMatrix a2ExtCartanMatrix 4

/-- Integer matrix `M̂` representing `σ_h` on root coordinates (Eq. (328)). -/
def sigmaHMat : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.reflMatrix a2ExtCartanMatrix 1 * sigmaAMat

/-- Integer matrix `M̃` representing `σ_L` on root coordinates (Eq. (470)), coinciding with
`Matrix.coxeterElement a2ExtCartanMatrix`. -/
def sigmaLMat : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.reflMatrix a2ExtCartanMatrix 0 * sigmaHMat

theorem sigmaAMat_eq :
    sigmaAMat = Matrix.of fun i j : Fin 5 ↦
      match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => 1
      | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => -2
      | 3, 2 => 2 | 3, 4 => -1
      | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => -1
      | _, _ => 0 := by
  decide

theorem sigmaHMat_eq :
    sigmaHMat = Matrix.of fun i j : Fin 5 ↦
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 0 => 1 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => -2
      | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => -2
      | 3, 2 => 2 | 3, 4 => -1
      | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => -1
      | _, _ => 0 := by
  decide

theorem sigmaLMat_eq :
    sigmaLMat = Matrix.of fun i j : Fin 5 ↦
      match i.val, j.val with
      | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => -2
      | 1, 0 => 1 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => -2
      | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => -2
      | 3, 2 => 2 | 3, 4 => -1
      | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => -1
      | _, _ => 0 := by
  decide

theorem sigmaLMat_eq_coxeterElement :
    sigmaLMat = Matrix.coxeterElement a2ExtCartanMatrix := by
  decide

theorem sigmaA2_def :
    sigmaA2 = a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 4 := (rfl)

theorem sigmaA2Tilde_def :
    sigmaA2Tilde = a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 1 := (rfl)

theorem sigmaA2Hat_def :
    sigmaA2Hat = a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3 := (rfl)

theorem sigmaA2Bar_def :
    sigmaA2Bar = a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 2 := (rfl)

theorem sigmaA3_def :
    sigmaA3 = a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 2 *
      a2ExtCoxeterMatrix.simple 1 := (rfl)

theorem sigmaA4_def :
    sigmaA4 = a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 2 *
      a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 3 := (rfl)

theorem sigmaA12_def :
    sigmaA12 = a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 0 *
      a2ExtCoxeterMatrix.simple 1 := (rfl)

theorem sigmaA_def :
    sigmaA = a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3 *
      a2ExtCoxeterMatrix.simple 4 := (rfl)

theorem sigmaH_def :
    sigmaH = a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 2 *
      a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 4 := (rfl)

theorem sigmaL_def :
    sigmaL = a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 1 *
      a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 3 *
      a2ExtCoxeterMatrix.simple 4 := (rfl)

theorem sigmaAMat_def :
    sigmaAMat = Matrix.reflMatrix a2ExtCartanMatrix 2 *
      Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 4 := (rfl)

theorem sigmaHMat_def :
    sigmaHMat = Matrix.reflMatrix a2ExtCartanMatrix 1 * sigmaAMat := (rfl)

theorem sigmaLMat_def :
    sigmaLMat = Matrix.reflMatrix a2ExtCartanMatrix 0 * sigmaHMat := (rfl)

theorem a2ExtCoxeterMatrix_entry (i j : Fin 5) :
    a2ExtCoxeterMatrix.M i j =
      if i = j then 1 else if a2ExtCartanMatrix i j = -1 then 3 else 2 := (rfl)

theorem a2ExtReflMatrix_sq (i : Fin 5) :
    Matrix.reflMatrix a2ExtCartanMatrix i * Matrix.reflMatrix a2ExtCartanMatrix i = 1 := by
  fin_cases i <;> decide

/-- The 4th-order recurrence for the affine Coxeter matrix `M`: `M^4 = 2 M^3 - 2 M + I`
(Eq. (269), corrected from `b` to `a`). -/
theorem sigmaAMat_recurrence :
    sigmaAMat ^ 4 = (2 : ℤ) • sigmaAMat ^ 3 - (2 : ℤ) • sigmaAMat + 1 := by
  decide

/-- The 5th-order recurrence for the hyperbolic Coxeter matrix `M̂`:
`M̂^5 = 2 M̂^4 + 2 M̂^3 - 2 M̂^2 - 2 M̂ + I` (Eq. (348)). -/
theorem sigmaHMat_recurrence :
    sigmaHMat ^ 5 =
      (2 : ℤ) • sigmaHMat ^ 4 + (2 : ℤ) • sigmaHMat ^ 3 -
        (2 : ℤ) • sigmaHMat ^ 2 - (2 : ℤ) • sigmaHMat + 1 := by
  decide

/-- The 5th-order recurrence for the Lorentzian Coxeter matrix `M̃`:
`M̃^5 = M̃^4 + 3 M̃^3 + 3 M̃^2 + M̃ - I` (Eq. (490)). -/
theorem sigmaLMat_recurrence :
    sigmaLMat ^ 5 =
      sigmaLMat ^ 4 + (3 : ℤ) • sigmaLMat ^ 3 + (3 : ℤ) • sigmaLMat ^ 2 + sigmaLMat - 1 := by
  decide

end Papers.arxiv_2307_02613
