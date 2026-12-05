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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.GroupTheory.Coxeter.Bipartite
public import TauCeti.GroupTheory.Coxeter.Graph
public import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The `(A₃)_{-2}`-Lorentzian Kac–Moody Algebra and Weyl Invariants (§3, §3.1)

This module formalizes Section 3 and Subsection 3.1 of Correa–Fring–Quintana (`arXiv:2307.02613`):

1. **Cartan matrix, `4 + 4` roots, and Diophantine equation**: `a3ExtCartanMatrix` (`det K = -8`,
   characteristic polynomial `(X - 2)^2 (X^4 - 8X^3 + 18X^2 - 8X - 2)`), `lorentzianBilin8`, the
   six linearly independent simple roots `a3ExtSimpleRoot` (ordered `-2, -1, 0, 1, 2, 3`),
   Diophantine Eq. (590), and the orthogonal Weyl representation `a3ExtWeylRep` (Eqs. (593–599)).
2. **Bicoloration and Kostant identity**: `a3DynkinColoring` (`{0, 2, 4} ↦ true`, `{1, 3, 5} ↦
   false`) via `TauCeti.GroupTheory.Coxeter.Bipartite`, `sigmaL' := bipartiteCoxeterElement`,
   the Kostant identity `(σ_- + σ_+)(α_i) = ∑_j (2 δ_{ij} - K_{ij}) α_j` (Eq. (609)), exact
   characteristic polynomial `(X + 1)^2 (X^4 - 2X^3 - 2X + 1)` of `σ_{L'}`, and complex
   eigenvector pairing (Eqs. (613–631)).
3. **Coxeter angles and infinite order**: `θ_j + θ_{7-j} = π`, irrationality of `θ_2 / π` via
   `Polynomial.Chebyshev.C`, proof that `σ_{L'}` has infinite order in `a3ExtCoxeterMatrix.Group`,
   and Case-1 counterexample showing `cos^2 θ_1 = (3 + √3)/4 > 1` so `θ_1, θ_6 ∉ ℝ` (Eq. (638)).
4. **Polynomial Weyl invariants (§3.1)**: no nonzero invariant in degree `1` or any odd degree
   `n`, 1-dimensional quadratic invariant `I_2 = ∑ K_{ij} X_i X_j`, and uniqueness `I_4 ∈ ℝ · I_2^2`
   in degree `4`, together with Case-1 counterexamples for Eq. (653) and Eq. (665).

## Source correspondence

* `LorentzianWeyl.tex` §3 & §3.1 (Eqs. (558–667)).

## Formalization Notes

* Line 575: `α_3` prints nine entries `(0, 0, 1, -1, 0; 0, 0, 0, 0)` with an extra `0` before the
  semicolon; the true `4 + 4` root is `(0, 0, 1, -1; 0, 0, 0, 0)`.
* Eq. (638): prints real `θ_1 = arcsec(-2 / √(3 + √3))` with `|-2 / √(3 + √3)| < 1`, corresponding
  to `cos^2 θ_1 = (3 + √3)/4 > 1` (complex angle / hyperbolic eigenvalue); Eq. (639) also omits `=`.
* Eq. (653): prints `∑ x_i^2 + ∑ K_{ij} x_i x_j`, which fails `σ_{-1}`-invariance; the true
  quadratic invariant is `∑ K_{ij} x_i x_j = α · α`.
* Eq. (665): prints `I_2(w)` omitting the second `-1`-eigencoordinate `w_4` (`I_2(v_4) = 4 ≠ 0`).
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap Matrix
open scoped Matrix Polynomial

/-! ### `(A₃)_{-2}` Cartan matrix, `4 + 4` roots, and Weyl group -/

/-- The `6 × 6` generalized Cartan matrix `K` of `(A₃)_{-2}` (Eq. (558)), indexed on `Fin 6` by
`0 ↦ α_{-2}, 1 ↦ α_{-1}, 2 ↦ α_0, 3 ↦ α_1, 4 ↦ α_2, 5 ↦ α_3`. -/
def a3ExtCartanMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j : Fin 6 ↦
    match i.val, j.val with
    | 0, 0 => 2 | 0, 1 => -1
    | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1
    | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => -1 | 2, 5 => -1
    | 3, 2 => -1 | 3, 3 => 2 | 3, 4 => -1
    | 4, 3 => -1 | 4, 4 => 2 | 4, 5 => -1
    | 5, 2 => -1 | 5, 4 => -1 | 5, 5 => 2
    | _, _ => 0

theorem a3ExtCartanMatrix_apply (i j : Fin 6) :
    a3ExtCartanMatrix i j =
      match i.val, j.val with
      | 0, 0 => 2 | 0, 1 => -1
      | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1
      | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => -1 | 2, 5 => -1
      | 3, 2 => -1 | 3, 3 => 2 | 3, 4 => -1
      | 4, 3 => -1 | 4, 4 => 2 | 4, 5 => -1
      | 5, 2 => -1 | 5, 4 => -1 | 5, 5 => 2
      | _, _ => 0 := by
  dsimp only [a3ExtCartanMatrix]; rfl

private def det3 (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
    A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private lemma det_eq_det3 (A : Matrix (Fin 3) (Fin 3) ℤ) : A.det = det3 A :=
  Matrix.det_fin_three A

private def det4 (A : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  ∑ j : Fin 4, (-1) ^ (j : ℕ) * A 0 j * det3 (A.submatrix Fin.succ j.succAbove)

private lemma det_eq_det4 (A : Matrix (Fin 4) (Fin 4) ℤ) : A.det = det4 A := by
  rw [Matrix.det_succ_row_zero]; simp only [det4, det_eq_det3]

private def det5 (A : Matrix (Fin 5) (Fin 5) ℤ) : ℤ :=
  ∑ j : Fin 5, (-1) ^ (j : ℕ) * A 0 j * det4 (A.submatrix Fin.succ j.succAbove)

private lemma det_eq_det5 (A : Matrix (Fin 5) (Fin 5) ℤ) : A.det = det5 A := by
  rw [Matrix.det_succ_row_zero]; simp only [det5, det_eq_det4]

private def det6 (A : Matrix (Fin 6) (Fin 6) ℤ) : ℤ :=
  ∑ j : Fin 6, (-1) ^ (j : ℕ) * A 0 j * det5 (A.submatrix Fin.succ j.succAbove)

private lemma det_eq_det6 (A : Matrix (Fin 6) (Fin 6) ℤ) : A.det = det6 A := by
  rw [Matrix.det_succ_row_zero]; simp only [det6, det_eq_det5]

theorem a3ExtCartanMatrix_symm : a3ExtCartanMatrixᵀ = a3ExtCartanMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem a3ExtCartanMatrix_isSymm : a3ExtCartanMatrix.IsSymm :=
  a3ExtCartanMatrix_symm

theorem a3ExtCartanMatrix_det : a3ExtCartanMatrix.det = -8 := by
  rw [det_eq_det6]; decide

theorem a3ExtCartanMatrix_charpoly :
    a3ExtCartanMatrix.charpoly =
      (Polynomial.X - Polynomial.C 2) ^ 2 *
        (Polynomial.X ^ 4 - Polynomial.C 8 * Polynomial.X ^ 3 +
          Polynomial.C 18 * Polynomial.X ^ 2 - Polynomial.C 8 * Polynomial.X - Polynomial.C 2) := by
  let p : ℤ[X] :=
    (Polynomial.X - Polynomial.C 2) ^ 2 *
      (Polynomial.X ^ 4 - Polynomial.C 8 * Polynomial.X ^ 3 +
        Polynomial.C 18 * Polynomial.X ^ 2 - Polynomial.C 8 * Polynomial.X - Polynomial.C 2)
  have hd_lhs : a3ExtCartanMatrix.charpoly.natDegree = 6 := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hd_rhs : p.natDegree ≤ 6 := by
    dsimp [p]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.X - Polynomial.C (2 : ℤ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    have h1sq : ((Polynomial.X - Polynomial.C (2 : ℤ)) ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_pow_le).trans (by omega)
    have h2 :
        (Polynomial.X ^ 4 - Polynomial.C 8 * Polynomial.X ^ 3 +
          Polynomial.C 18 * Polynomial.X ^ 2 - Polynomial.C 8 * Polynomial.X -
          Polynomial.C (2 : ℤ)).natDegree ≤ 4 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact Polynomial.natDegree_X_pow_le 4
          · exact (Polynomial.natDegree_C_mul_le 8 _).trans
              ((Polynomial.natDegree_X_pow_le 3).trans (by decide))
        · exact (Polynomial.natDegree_C_mul_le 18 _).trans
            ((Polynomial.natDegree_X_pow_le 2).trans (by decide))
      · exact (Polynomial.natDegree_C_mul_le 8 _).trans
          (Polynomial.natDegree_X_le.trans (by decide))
    omega
  have hd : (a3ExtCartanMatrix.charpoly - p).natDegree < Fintype.card (Fin 7) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by omega) (by omega))
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (a3ExtCartanMatrix.charpoly - p) (f := fun i : Fin 7 ↦ (i.val : ℤ))
    (fun i j hij ↦ Fin.ext (Int.ofNat.inj hij)) ?_ hd)
  intro i
  rw [Polynomial.eval_sub, Matrix.eval_charpoly]
  dsimp [p]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  fin_cases i <;> (rw [det_eq_det6]; decide)

/-- Lorentzian `4 + 4` metric matrix on `ℝ⁸`. -/
def lorentzianMetric8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j : Fin 8 ↦
    if i.val < 4 ∧ i = j then 1
    else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
        (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then -1
    else 0

/-- Lorentzian `4 + 4` bilinear form (Eq. (582)):
`x · y = x₁y₁ + x₂y₂ + x₃y₃ + x₄y₄ - x₅y₆ - x₆y₅ - x₇y₈ - x₈y₇`. -/
noncomputable def lorentzianBilin8 : LinearMap.BilinForm ℝ (Fin 8 → ℝ) :=
  Matrix.toBilin' lorentzianMetric8

theorem lorentzianBilin8_apply (x y : Fin 8 → ℝ) :
    lorentzianBilin8 x y =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 -
        x 4 * y 5 - x 5 * y 4 - x 6 * y 7 - x 7 * y 6 := by
  dsimp [lorentzianBilin8]
  rw [Matrix.toBilin'_apply']
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, lorentzianMetric8, Matrix.of_apply]
  norm_num [Fin.ext_iff]
  ring

theorem lorentzianBilin8_symm (x y : Fin 8 → ℝ) :
    lorentzianBilin8 x y = lorentzianBilin8 y x := by
  simp only [lorentzianBilin8_apply]; ring

/-- The six simple roots of `(A₃)_{-2}` in `ℝ^{4+4}` ordered `α_{-2}, α_{-1}, α_0, α_1, α_2, α_3`
(lines 573–578, with the extra-`0` print typo in `α_3` repaired). -/
def a3ExtSimpleRoot (i : Fin 6) : Fin 8 → ℝ :=
  match i with
  | 0 => ![0, 0, 0, 0, 1, 0, -1, 1]
  | 1 => ![0, 0, 0, 0, -1, 1, 0, 0]
  | 2 => ![-1, 0, 0, 1, 1, 0, 0, 0]
  | 3 => ![1, -1, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 1, -1, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 1, -1, 0, 0, 0, 0]

theorem a3ExtCartanMatrix_eq_bilin (i j : Fin 6) :
    (a3ExtCartanMatrix i j : ℝ) =
      lorentzianBilin8 (a3ExtSimpleRoot i) (a3ExtSimpleRoot j) := by
  fin_cases i <;> fin_cases j <;>
    simp [a3ExtCartanMatrix_apply, lorentzianBilin8_apply, a3ExtSimpleRoot] <;>
    norm_num

/-- Real linear combination `∑ c_i α_i` in `ℝ^{4+4}`. -/
def a3ExtRootVecReal (c : Fin 6 → ℝ) : Fin 8 → ℝ :=
  ∑ i : Fin 6, c i • a3ExtSimpleRoot i
theorem a3ExtRootVecReal_def (c : Fin 6 → ℝ) :
    a3ExtRootVecReal c = ∑ i : Fin 6, c i • a3ExtSimpleRoot i := (rfl)

/-- Integer root vector `p α_{-2} + q α_{-1} + l α_0 + m α_1 + n α_2 + r α_3` (Eq. (586)). -/
def a3ExtRootVec (c : Fin 6 → ℤ) : Fin 8 → ℝ :=
  a3ExtRootVecReal (fun i ↦ (c i : ℝ))

theorem a3ExtRootVec_apply_coords (p q l m n r : ℤ) :
    a3ExtRootVec ![p, q, l, m, n, r] =
      ![((m - l : ℤ) : ℝ), ((n - m : ℤ) : ℝ), ((r - n : ℤ) : ℝ), ((l - r : ℤ) : ℝ),
        ((p - q + l : ℤ) : ℝ), ((q : ℤ) : ℝ), ((-p : ℤ) : ℝ), ((p : ℤ) : ℝ)] := by
  ext j
  fin_cases j <;>
    simp [a3ExtRootVec, a3ExtRootVecReal, Fin.sum_univ_six, a3ExtSimpleRoot] <;>
    ring

theorem a3ExtSimpleRoot_linearIndependent : LinearIndependent ℝ a3ExtSimpleRoot := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hx (j : Fin 8) : (∑ i : Fin 6, c i • a3ExtSimpleRoot i) j = 0 := congrFun hc j
  have h7 := hx 7
  have h5 := hx 5
  have h4 := hx 4
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp only [Finset.sum_apply, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul, Fin.isValue,
    a3ExtSimpleRoot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h7 h5 h4 h0 h1 h2
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  intro i; fin_cases i <;> assumption

theorem a3ExtDiophantine_iff (p q l m n r : ℤ) :
    lorentzianBilin8 (a3ExtRootVec ![p, q, l, m, n, r]) (a3ExtRootVec ![p, q, l, m, n, r]) = 2 ↔
      l ^ 2 - l * m - l * q - l * r + m ^ 2 - m * n + n ^ 2 - n * r +
        p ^ 2 - p * q + q ^ 2 + r ^ 2 = 1 := by
  rw [a3ExtRootVec_apply_coords, lorentzianBilin8_apply]
  have hquad :
      (m - l : ℝ) ^ 2 + (n - m : ℝ) ^ 2 + (r - n : ℝ) ^ 2 + (l - r : ℝ) ^ 2 -
          2 * (p - q + l : ℝ) * (q : ℝ) + 2 * (p : ℝ) ^ 2 =
        2 * ((l ^ 2 - l * m - l * q - l * r + m ^ 2 - m * n + n ^ 2 - n * r +
          p ^ 2 - p * q + q ^ 2 + r ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  have hlhs :
      (((m - l : ℤ) : ℝ) * ((m - l : ℤ) : ℝ) + ((n - m : ℤ) : ℝ) * ((n - m : ℤ) : ℝ) +
        ((r - n : ℤ) : ℝ) * ((r - n : ℤ) : ℝ) + ((l - r : ℤ) : ℝ) * ((l - r : ℤ) : ℝ) -
        ((p - q + l : ℤ) : ℝ) * ((q : ℤ) : ℝ) - ((q : ℤ) : ℝ) * ((p - q + l : ℤ) : ℝ) -
        ((-p : ℤ) : ℝ) * ((p : ℤ) : ℝ) - ((p : ℤ) : ℝ) * ((-p : ℤ) : ℝ)) =
      2 * ((l ^ 2 - l * m - l * q - l * r + m ^ 2 - m * n + n ^ 2 - n * r +
        p ^ 2 - p * q + q ^ 2 + r ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hlhs]
  constructor
  · intro h
    have hR : ((l ^ 2 - l * m - l * q - l * r + m ^ 2 - m * n + n ^ 2 - n * r +
        p ^ 2 - p * q + q ^ 2 + r ^ 2 : ℤ) : ℝ) = (1 : ℝ) := by linarith
    exact_mod_cast hR
  · intro h
    rw [h]; norm_num

/-- The Coxeter matrix `a3ExtCoxeterMatrix` associated to `(A₃)_{-2}`. -/
def a3ExtCoxeterMatrix : CoxeterMatrix (Fin 6) where
  M := Matrix.of fun i j ↦
    if i = j then 1 else if a3ExtCartanMatrix i j = -1 then 3 else 2
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by
    fin_cases i <;> rfl
  off_diagonal i j h := by
    fin_cases i <;> fin_cases j <;> revert h <;> decide

@[simp]
theorem a3ExtCoxeterMatrix_apply (i j : Fin 6) :
    a3ExtCoxeterMatrix i j =
      if i = j then 1 else if a3ExtCartanMatrix i j = -1 then 3 else 2 := by
  dsimp only [a3ExtCoxeterMatrix]; rfl

private lemma a3ExtCartanMatrix_diag (i : Fin 6) : a3ExtCartanMatrix i i = 2 := by
  fin_cases i <;> rfl

/-- Simple reflection `σ_i(x) = x - (x · α_i) α_i` as a linear equivalence on `ℝ^{4+4}`. -/
noncomputable def a3ExtSimpleRefl (i : Fin 6) : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun x := x - lorentzianBilin8 x (a3ExtSimpleRoot i) • a3ExtSimpleRoot i
  invFun x := x - lorentzianBilin8 x (a3ExtSimpleRoot i) • a3ExtSimpleRoot i
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub, RingHom.id_apply]
    ext k; simp [mul_assoc]
  left_inv x := by
    have hnorm : lorentzianBilin8 (a3ExtSimpleRoot i) (a3ExtSimpleRoot i) = 2 := by
      rw [← a3ExtCartanMatrix_eq_bilin, a3ExtCartanMatrix_diag]; norm_num
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hnorm]
    ext k; simp; ring
  right_inv x := by
    have hnorm : lorentzianBilin8 (a3ExtSimpleRoot i) (a3ExtSimpleRoot i) = 2 := by
      rw [← a3ExtCartanMatrix_eq_bilin, a3ExtCartanMatrix_diag]; norm_num
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hnorm]
    ext k; simp; ring

theorem a3ExtSimpleRefl_apply (i : Fin 6) (x : Fin 8 → ℝ) :
    a3ExtSimpleRefl i x = x - lorentzianBilin8 x (a3ExtSimpleRoot i) • a3ExtSimpleRoot i := by
  dsimp only [a3ExtSimpleRefl]; rfl

@[simp]
theorem a3ExtSimpleRefl_sq (i : Fin 6) : a3ExtSimpleRefl i * a3ExtSimpleRefl i = 1 := by
  refine LinearEquiv.ext fun x ↦ ?_
  rw [mul_apply_eq_comp]
  exact (a3ExtSimpleRefl i).left_inv x

@[simp]
theorem a3ExtSimpleRefl_simpleRoot (i j : Fin 6) :
    a3ExtSimpleRefl i (a3ExtSimpleRoot j) =
      a3ExtSimpleRoot j - (a3ExtCartanMatrix j i : ℝ) • a3ExtSimpleRoot i := by
  rw [a3ExtSimpleRefl_apply, lorentzianBilin8_symm, ← a3ExtCartanMatrix_eq_bilin,
    a3ExtCartanMatrix_isSymm.apply j i]

theorem a3ExtSimpleRefl_rootVec (i : Fin 6) (c : Fin 6 → ℤ) :
    a3ExtSimpleRefl i (a3ExtRootVec c) =
      a3ExtRootVec (Matrix.reflMatrix a3ExtCartanMatrix i *ᵥ c) := by
  dsimp [a3ExtRootVec, a3ExtRootVecReal]
  rw [map_sum]
  simp only [map_smul, a3ExtSimpleRefl_simpleRoot, smul_sub, Finset.sum_sub_distrib]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.reflMatrix_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Int.cast_sub, Int.cast_sum,
    sub_smul, Finset.sum_sub_distrib]
  congr 1
  symm
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, Int.cast_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm (a3ExtCartanMatrix j i : ℝ), ← smul_smul]
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem a3ExtSimpleRefl_rootVecReal (i : Fin 6) (c : Fin 6 → ℝ) :
    a3ExtSimpleRefl i (a3ExtRootVecReal c) =
      a3ExtRootVecReal ((Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast *ᵥ c) := by
  dsimp [a3ExtRootVecReal]
  rw [map_sum]
  simp only [map_smul, a3ExtSimpleRefl_simpleRoot, smul_sub, Finset.sum_sub_distrib]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reflMatrix_apply]
  push_cast
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_smul, Finset.sum_sub_distrib]
  congr 1
  symm
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm (a3ExtCartanMatrix j i : ℝ), ← smul_smul]
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Explicit coordinate reflection formulas (Eqs. (593–599)) on `(p, q, l, m, n, r)`. -/
theorem a3ExtSimpleRefl_coords (p q l m n r : ℤ) :
    a3ExtSimpleRefl 0 (a3ExtRootVec ![p, q, l, m, n, r]) =
      a3ExtRootVec ![q - p, q, l, m, n, r] ∧
    a3ExtSimpleRefl 1 (a3ExtRootVec ![p, q, l, m, n, r]) =
      a3ExtRootVec ![p, l + p - q, l, m, n, r] ∧
    a3ExtSimpleRefl 2 (a3ExtRootVec ![p, q, l, m, n, r]) =
      a3ExtRootVec ![p, q, q + m + r - l, m, n, r] ∧
    a3ExtSimpleRefl 3 (a3ExtRootVec ![p, q, l, m, n, r]) =
      a3ExtRootVec ![p, q, l, l + n - m, n, r] ∧
    a3ExtSimpleRefl 4 (a3ExtRootVec ![p, q, l, m, n, r]) =
      a3ExtRootVec ![p, q, l, m, m + r - n, r] ∧
    a3ExtSimpleRefl 5 (a3ExtRootVec ![p, q, l, m, n, r]) =
      a3ExtRootVec ![p, q, l, m, n, l + n - r] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [a3ExtSimpleRefl_rootVec]
    congr 1
    ext k
    fin_cases k
    all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, a3ExtCartanMatrix]
    ring

theorem lorentzianBilin8_a3ExtSimpleRefl (i : Fin 6) (x y : Fin 8 → ℝ) :
    lorentzianBilin8 (a3ExtSimpleRefl i x) (a3ExtSimpleRefl i y) = lorentzianBilin8 x y := by
  have hnorm : lorentzianBilin8 (a3ExtSimpleRoot i) (a3ExtSimpleRoot i) = 2 := by
    rw [← a3ExtCartanMatrix_eq_bilin, a3ExtCartanMatrix_diag]; norm_num
  dsimp [a3ExtSimpleRefl]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [lorentzianBilin8_symm (a3ExtSimpleRoot i) y, hnorm]
  ring

private lemma a3ExtSimpleRefl_liftable :
    a3ExtCoxeterMatrix.IsLiftable a3ExtSimpleRefl := by
  intro i j
  have h2 : ∀ {i j : Fin 6}, a3ExtCartanMatrix i j = 0 → i ≠ j →
      (a3ExtSimpleRefl i * a3ExtSimpleRefl j) ^ 2 = 1 := by
    intro i j h0 _
    refine LinearEquiv.ext fun x ↦ ?_
    have hij : lorentzianBilin8 (a3ExtSimpleRoot i) (a3ExtSimpleRoot j) = 0 := by
      rw [← a3ExtCartanMatrix_eq_bilin, h0, Int.cast_zero]
    have hji : lorentzianBilin8 (a3ExtSimpleRoot j) (a3ExtSimpleRoot i) = 0 := by
      rw [lorentzianBilin8_symm, hij]
    have hi2 : lorentzianBilin8 (a3ExtSimpleRoot i) (a3ExtSimpleRoot i) = 2 := by
      rw [← a3ExtCartanMatrix_eq_bilin, a3ExtCartanMatrix_diag]; norm_num
    have hj2 : lorentzianBilin8 (a3ExtSimpleRoot j) (a3ExtSimpleRoot j) = 2 := by
      rw [← a3ExtCartanMatrix_eq_bilin, a3ExtCartanMatrix_diag]; norm_num
    simp only [sq, mul_apply_eq_comp, FunLike.coe_one_eq_id, id_eq, a3ExtSimpleRefl_apply,
      map_sub, map_smul, hij, hji, hi2, hj2]
    module
  have h3 : ∀ {i j : Fin 6}, a3ExtCartanMatrix i j = -1 →
      (a3ExtSimpleRefl i * a3ExtSimpleRefl j) ^ 3 = 1 := by
    intro i j hm1
    refine LinearEquiv.ext fun x ↦ ?_
    have hij : lorentzianBilin8 (a3ExtSimpleRoot i) (a3ExtSimpleRoot j) = -1 := by
      rw [← a3ExtCartanMatrix_eq_bilin, hm1]; norm_num
    have hji : lorentzianBilin8 (a3ExtSimpleRoot j) (a3ExtSimpleRoot i) = -1 := by
      rw [lorentzianBilin8_symm, hij]
    have hi2 : lorentzianBilin8 (a3ExtSimpleRoot i) (a3ExtSimpleRoot i) = 2 := by
      rw [← a3ExtCartanMatrix_eq_bilin, a3ExtCartanMatrix_diag]; norm_num
    have hj2 : lorentzianBilin8 (a3ExtSimpleRoot j) (a3ExtSimpleRoot j) = 2 := by
      rw [← a3ExtCartanMatrix_eq_bilin, a3ExtCartanMatrix_diag]; norm_num
    simp only [pow_three, mul_apply_eq_comp, FunLike.coe_one_eq_id, id_eq, a3ExtSimpleRefl_apply,
      map_sub, map_smul, hij, hji, hi2, hj2]
    module
  by_cases hij : i = j
  · subst hij
    simp
  · have hM : a3ExtCartanMatrix i j = -1 ∨ a3ExtCartanMatrix i j = 0 := by
      clear h2 h3
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
    rcases hM with hm1 | h0
    · have hval : a3ExtCoxeterMatrix i j = 3 := by
        simp [a3ExtCoxeterMatrix_apply, hij, hm1]
      change (a3ExtSimpleRefl i * a3ExtSimpleRefl j) ^ (a3ExtCoxeterMatrix i j) = 1
      rw [hval]
      exact h3 hm1
    · have hval : a3ExtCoxeterMatrix i j = 2 := by
        simp [a3ExtCoxeterMatrix_apply, hij, h0]
      change (a3ExtSimpleRefl i * a3ExtSimpleRefl j) ^ (a3ExtCoxeterMatrix i j) = 1
      rw [hval]
      exact h2 h0 hij

/-- Orthogonal Weyl-group representation `W((A₃)_{-2}) →* GL(ℝ^{4+4})`. -/
noncomputable def a3ExtWeylRep :
    a3ExtCoxeterMatrix.Group →* ((Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)) :=
  a3ExtCoxeterMatrix.toCoxeterSystem.lift ⟨a3ExtSimpleRefl, a3ExtSimpleRefl_liftable⟩

@[simp]
theorem a3ExtWeylRep_simple (i : Fin 6) :
    a3ExtWeylRep (a3ExtCoxeterMatrix.simple i) = a3ExtSimpleRefl i :=
  a3ExtCoxeterMatrix.toCoxeterSystem.lift_apply_simple a3ExtSimpleRefl_liftable i

theorem lorentzianBilin8_a3ExtWeylRep (w : a3ExtCoxeterMatrix.Group) (x y : Fin 8 → ℝ) :
    lorentzianBilin8 (a3ExtWeylRep w x) (a3ExtWeylRep w y) = lorentzianBilin8 x y := by
  induction w using a3ExtCoxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [CoxeterMatrix.toCoxeterSystem_simple]
    simp only [map_mul, a3ExtWeylRep_simple, mul_apply_eq_comp,
      lorentzianBilin8_a3ExtSimpleRefl, ih]

/-- Dynkin diagram node-removal verification (line 569): removing `α_1` (`3`) leaves `A_5` (`det =
6`), removing `α_2` (`4`) leaves `D_5` (`det = 4`), and removing `α_{-2}` (`0`) leaves hyperbolic
`(A_3)_{-1}` (`det = -4`). -/
theorem a3ExtCartanMatrix_subdiagrams :
    (a3ExtCartanMatrix.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det = 6 ∧
    (a3ExtCartanMatrix.submatrix (Fin.succAbove 4) (Fin.succAbove 4)).det = 4 ∧
    (a3ExtCartanMatrix.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det = -4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [det_eq_det5] <;> decide

/-! ### Bicoloration, Kostant identity, and `σ_{L'}` characteristic polynomial -/

/-- Bicoloration `∘ ↦ true` (`{0, 2, 4}`) and `• ↦ false` (`{1, 3, 5}`) of the `(A₃)_{-2}` Dynkin
diagram from Eq. (545–556). -/
def a3DynkinColoring : a3ExtCoxeterMatrix.graph.Coloring Bool :=
  SimpleGraph.Coloring.mk
    (fun i : Fin 6 ↦ decide (i.val % 2 = 0))
    (by
      intro i j hadj
      rw [CoxeterMatrix.graph_adj] at hadj
      fin_cases i <;> fin_cases j <;>
        simp_all [a3ExtCoxeterMatrix_apply, a3ExtCartanMatrix_apply])

/-- Commuting color-class product `σ_+ = σ_{-1} σ_1 σ_3` (Eq. (603)). -/
noncomputable def sigmaPlus : a3ExtCoxeterMatrix.Group :=
  a3ExtCoxeterMatrix.toCoxeterSystem.colorClassProd a3DynkinColoring false

/-- Commuting color-class product `σ_- = σ_{-2} σ_0 σ_2` (Eq. (604)). -/
noncomputable def sigmaMinus : a3ExtCoxeterMatrix.Group :=
  a3ExtCoxeterMatrix.toCoxeterSystem.colorClassProd a3DynkinColoring true

/-- Bipartite Coxeter element `σ_{L'} = σ_- σ_+` (Eq. (605)), defined canonically as
`CoxeterSystem.bipartiteCoxeterElement`. -/
noncomputable def sigmaL' : a3ExtCoxeterMatrix.Group :=
  a3ExtCoxeterMatrix.toCoxeterSystem.bipartiteCoxeterElement a3DynkinColoring

theorem sigmaPlus_eq_word :
    sigmaPlus =
      a3ExtCoxeterMatrix.simple 1 * a3ExtCoxeterMatrix.simple 3 *
        a3ExtCoxeterMatrix.simple 5 := by
  have hw := a3ExtCoxeterMatrix.toCoxeterSystem.wordProd_eq_colorClassProd a3DynkinColoring
    (x := false) (l := [1, 3, 5]) (by decide) (by
      intro i; fin_cases i <;> decide)
  dsimp only [sigmaPlus]
  rw [← hw]
  simp [CoxeterSystem.wordProd, mul_assoc]

theorem sigmaMinus_eq_word :
    sigmaMinus =
      a3ExtCoxeterMatrix.simple 0 * a3ExtCoxeterMatrix.simple 2 *
        a3ExtCoxeterMatrix.simple 4 := by
  have hw := a3ExtCoxeterMatrix.toCoxeterSystem.wordProd_eq_colorClassProd a3DynkinColoring
    (x := true) (l := [0, 2, 4]) (by decide) (by
      intro i; fin_cases i <;> decide)
  dsimp only [sigmaMinus]
  rw [← hw]
  simp [CoxeterSystem.wordProd, mul_assoc]

theorem sigmaL'_eq_mul : sigmaL' = sigmaMinus * sigmaPlus :=
  a3ExtCoxeterMatrix.toCoxeterSystem.bipartiteCoxeterElement_def a3DynkinColoring

theorem sigmaL'_inv : sigmaL'⁻¹ = sigmaPlus * sigmaMinus := by
  rw [sigmaL'_eq_mul, _root_.mul_inv_rev]
  dsimp only [sigmaPlus, sigmaMinus]
  rw [a3ExtCoxeterMatrix.toCoxeterSystem.colorClassProd_inv a3DynkinColoring false,
    a3ExtCoxeterMatrix.toCoxeterSystem.colorClassProd_inv a3DynkinColoring true]

/-- Integer matrix representing `σ_+` on simple-root coordinates. -/
def sigmaPlusMat : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.reflMatrix a3ExtCartanMatrix 1 *
    Matrix.reflMatrix a3ExtCartanMatrix 3 *
    Matrix.reflMatrix a3ExtCartanMatrix 5

/-- Integer matrix representing `σ_-` on simple-root coordinates. -/
def sigmaMinusMat : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.reflMatrix a3ExtCartanMatrix 0 *
    Matrix.reflMatrix a3ExtCartanMatrix 2 *
    Matrix.reflMatrix a3ExtCartanMatrix 4

/-- Integer matrix representing `σ_{L'} = σ_- σ_+` on simple-root coordinates. -/
def sigmaL'Mat : Matrix (Fin 6) (Fin 6) ℤ :=
  sigmaMinusMat * sigmaPlusMat

theorem sigmaPlusMat_def : sigmaPlusMat = Matrix.reflMatrix a3ExtCartanMatrix 1 *
    Matrix.reflMatrix a3ExtCartanMatrix 3 * Matrix.reflMatrix a3ExtCartanMatrix 5 := (rfl)
theorem sigmaMinusMat_def : sigmaMinusMat = Matrix.reflMatrix a3ExtCartanMatrix 0 *
    Matrix.reflMatrix a3ExtCartanMatrix 2 * Matrix.reflMatrix a3ExtCartanMatrix 4 := (rfl)
theorem sigmaL'Mat_def : sigmaL'Mat = sigmaMinusMat * sigmaPlusMat := (rfl)
theorem sigmaPlusMat_sq : sigmaPlusMat * sigmaPlusMat = 1 := by decide
theorem sigmaMinusMat_sq : sigmaMinusMat * sigmaMinusMat = 1 := by decide
theorem sigmaPlusMat_eq : sigmaPlusMat = Matrix.of ![
    ![(1 : ℤ), 0, 0, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 1, -1, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, -1]] := by decide
theorem sigmaMinusMat_eq : sigmaMinusMat = Matrix.of ![
    ![(-1 : ℤ), 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, -1, 1, 0, 1],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, -1, 1], ![0, 0, 0, 0, 0, 1]] := by decide

theorem a3_kostant_identity (i : Fin 6) :
    a3ExtWeylRep sigmaMinus (a3ExtSimpleRoot i) +
        a3ExtWeylRep sigmaPlus (a3ExtSimpleRoot i) =
      ∑ j : Fin 6, ((if i = j then (2 : ℝ) else 0) - (a3ExtCartanMatrix i j : ℝ)) •
        a3ExtSimpleRoot j := by
  have hroot (k : Fin 6) : a3ExtSimpleRoot k = a3ExtRootVec (Pi.single k 1) := by
    dsimp [a3ExtRootVec, a3ExtRootVecReal]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hroot i, sigmaMinus_eq_word, sigmaPlus_eq_word]
  simp only [map_mul, a3ExtWeylRep_simple, mul_apply_eq_comp, a3ExtSimpleRefl_rootVec,
    Matrix.mulVec_mulVec, ← mul_assoc]
  dsimp [a3ExtRootVec, a3ExtRootVecReal]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul]
  congr 1
  have hint :
      ((Matrix.reflMatrix a3ExtCartanMatrix 0 * Matrix.reflMatrix a3ExtCartanMatrix 2 *
          Matrix.reflMatrix a3ExtCartanMatrix 4) *ᵥ Pi.single i (1 : ℤ)) j +
        ((Matrix.reflMatrix a3ExtCartanMatrix 1 * Matrix.reflMatrix a3ExtCartanMatrix 3 *
          Matrix.reflMatrix a3ExtCartanMatrix 5) *ᵥ Pi.single i (1 : ℤ)) j =
      (if i = j then (2 : ℤ) else 0) - a3ExtCartanMatrix i j := by
    fin_cases i <;> fin_cases j <;> decide
  exact_mod_cast hint

theorem sigmaL'Mat_charpoly :
    sigmaL'Mat.charpoly =
      (Polynomial.X + 1) ^ 2 *
        (Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 3 -
          Polynomial.C 2 * Polynomial.X + 1) := by
  let p : ℤ[X] :=
    (Polynomial.X + 1) ^ 2 *
      (Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 3 -
        Polynomial.C 2 * Polynomial.X + 1)
  have hd_lhs : sigmaL'Mat.charpoly.natDegree = 6 := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hd_rhs : p.natDegree ≤ 6 := by
    dsimp [p]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.X + (1 : ℤ[X])).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    have h1sq : ((Polynomial.X + (1 : ℤ[X])) ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_pow_le).trans (by omega)
    have h2 :
        (Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 3 -
          Polynomial.C 2 * Polynomial.X + (1 : ℤ[X])).natDegree ≤ 4 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_X_pow_le 4
        · exact (Polynomial.natDegree_C_mul_le 2 _).trans
            ((Polynomial.natDegree_X_pow_le 3).trans (by decide))
      · exact (Polynomial.natDegree_C_mul_le 2 _).trans
          (Polynomial.natDegree_X_le.trans (by decide))
    omega
  have hd : (sigmaL'Mat.charpoly - p).natDegree < Fintype.card (Fin 7) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by omega) (by omega))
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (sigmaL'Mat.charpoly - p) (f := fun i : Fin 7 ↦ (i.val : ℤ))
    (fun i j hij ↦ Fin.ext (Int.ofNat.inj hij)) ?_ hd)
  intro i
  rw [Polynomial.eval_sub, Matrix.eval_charpoly]
  dsimp [p]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  fin_cases i <;> (rw [det_eq_det6]; decide)

/-! ### Complexified Cartan–Coxeter eigensystem, angles, and infinite order -/

/-- `4 + 4` Lorentzian metric matrix on `ℂ⁸`. -/
def lorentzianMetric8C : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j : Fin 8 ↦
    if i.val < 4 ∧ i = j then 1
    else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
        (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then -1
    else 0

/-- `4 + 4` Lorentzian bilinear form extended to `Fin 8 → ℂ`. -/
noncomputable def lorentzianBilin8C : LinearMap.BilinForm ℂ (Fin 8 → ℂ) :=
  Matrix.toBilin' lorentzianMetric8C

theorem lorentzianBilin8C_apply (x y : Fin 8 → ℂ) :
    lorentzianBilin8C x y =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 -
        x 4 * y 5 - x 5 * y 4 - x 6 * y 7 - x 7 * y 6 := by
  dsimp [lorentzianBilin8C]
  rw [Matrix.toBilin'_apply']
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, lorentzianMetric8C, Matrix.of_apply]
  norm_num [Fin.ext_iff]
  ring

theorem lorentzianBilin8C_symm (x y : Fin 8 → ℂ) :
    lorentzianBilin8C x y = lorentzianBilin8C y x := by
  simp only [lorentzianBilin8C_apply]; ring

/-- Simple roots embedded into `ℂ⁸`. -/
def a3ExtSimpleRootC (i : Fin 6) : Fin 8 → ℂ :=
  fun k ↦ (a3ExtSimpleRoot i k : ℂ)

/-- Complex linear combination `∑ c_i α_i` in `ℂ⁸`. -/
def a3ExtRootVecC (c : Fin 6 → ℂ) : Fin 8 → ℂ :=
  ∑ i : Fin 6, c i • a3ExtSimpleRootC i

theorem a3ExtCartanMatrix_eq_bilinC (i j : Fin 6) :
    (a3ExtCartanMatrix i j : ℂ) =
      lorentzianBilin8C (a3ExtSimpleRootC i) (a3ExtSimpleRootC j) := by
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (a3ExtCartanMatrix_eq_bilin i j)
  rw [lorentzianBilin8_apply] at h
  rw [lorentzianBilin8C_apply]
  simpa only [Complex.ofReal_intCast, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, a3ExtSimpleRootC] using h

/-- Complexified simple reflection `σ_i` on `Fin 8 → ℂ`. -/
noncomputable def a3ExtSimpleReflC (i : Fin 6) : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ) where
  toFun x := x - lorentzianBilin8C x (a3ExtSimpleRootC i) • a3ExtSimpleRootC i
  invFun x := x - lorentzianBilin8C x (a3ExtSimpleRootC i) • a3ExtSimpleRootC i
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub, RingHom.id_apply]
    ext k; simp [mul_assoc]
  left_inv x := by
    have hnorm : lorentzianBilin8C (a3ExtSimpleRootC i) (a3ExtSimpleRootC i) = 2 := by
      rw [← a3ExtCartanMatrix_eq_bilinC, a3ExtCartanMatrix_diag]; norm_num
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hnorm]
    ext k; simp; ring
  right_inv x := by
    have hnorm : lorentzianBilin8C (a3ExtSimpleRootC i) (a3ExtSimpleRootC i) = 2 := by
      rw [← a3ExtCartanMatrix_eq_bilinC, a3ExtCartanMatrix_diag]; norm_num
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hnorm]
    ext k; simp; ring

theorem a3ExtSimpleReflC_apply (i : Fin 6) (x : Fin 8 → ℂ) :
    a3ExtSimpleReflC i x = x - lorentzianBilin8C x (a3ExtSimpleRootC i) • a3ExtSimpleRootC i := by
  dsimp only [a3ExtSimpleReflC]; rfl

@[simp]
theorem a3ExtSimpleReflC_simpleRoot (i j : Fin 6) :
    a3ExtSimpleReflC i (a3ExtSimpleRootC j) =
      a3ExtSimpleRootC j - (a3ExtCartanMatrix j i : ℂ) • a3ExtSimpleRootC i := by
  rw [a3ExtSimpleReflC_apply, lorentzianBilin8C_symm, ← a3ExtCartanMatrix_eq_bilinC,
    a3ExtCartanMatrix_isSymm.apply j i]

theorem a3ExtSimpleReflC_rootVec (i : Fin 6) (c : Fin 6 → ℂ) :
    a3ExtSimpleReflC i (a3ExtRootVecC c) =
      a3ExtRootVecC ((Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast *ᵥ c) := by
  dsimp [a3ExtRootVecC]
  rw [map_sum]
  simp only [map_smul, a3ExtSimpleReflC_simpleRoot, smul_sub, Finset.sum_sub_distrib]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reflMatrix_apply]
  push_cast
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_smul, Finset.sum_sub_distrib]
  congr 1
  symm
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm (a3ExtCartanMatrix j i : ℂ), ← smul_smul]
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Complexified positive-color involution `σ_+ = σ_{-1} σ_1 σ_3`. -/
noncomputable def sigmaPlusC : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ) :=
  a3ExtSimpleReflC 1 * a3ExtSimpleReflC 3 * a3ExtSimpleReflC 5

/-- Complexified negative-color involution `σ_- = σ_{-2} σ_0 σ_2`. -/
noncomputable def sigmaMinusC : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ) :=
  a3ExtSimpleReflC 0 * a3ExtSimpleReflC 2 * a3ExtSimpleReflC 4

/-- Complexified bipartite `(A₃)_{-2}` Coxeter element `σ_{L'} = σ_- σ_+`. -/
noncomputable def sigmaL'C : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ) :=
  sigmaMinusC * sigmaPlusC

/-- Complexified root-coordinate matrix of `σ_+`. -/
def sigmaPlusMatC : Matrix (Fin 6) (Fin 6) ℂ := sigmaPlusMat.map Int.cast
/-- Complexified root-coordinate matrix of `σ_-`. -/
def sigmaMinusMatC : Matrix (Fin 6) (Fin 6) ℂ := sigmaMinusMat.map Int.cast
/-- Complexified root-coordinate matrix of `σ_{L'}`. -/
def sigmaL'MatC : Matrix (Fin 6) (Fin 6) ℂ := sigmaL'Mat.map Int.cast
theorem sigmaPlusMatC_def : sigmaPlusMatC = sigmaPlusMat.map Int.cast := (rfl)
theorem sigmaMinusMatC_def : sigmaMinusMatC = sigmaMinusMat.map Int.cast := (rfl)
theorem sigmaL'MatC_def : sigmaL'MatC = sigmaL'Mat.map Int.cast := (rfl)

private lemma map_intCast_mul (A B : Matrix (Fin 6) (Fin 6) ℤ) :
    (A * B).map (Int.cast : ℤ → ℂ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

theorem sigmaPlusC_rootVec (c : Fin 6 → ℂ) :
    sigmaPlusC (a3ExtRootVecC c) = a3ExtRootVecC (sigmaPlusMatC *ᵥ c) := by
  dsimp [sigmaPlusC, sigmaPlusMatC, sigmaPlusMat]
  simp only [mul_apply_eq_comp, a3ExtSimpleReflC_rootVec, Matrix.mulVec_mulVec]
  rw [map_intCast_mul, map_intCast_mul, mul_assoc]

theorem sigmaMinusC_rootVec (c : Fin 6 → ℂ) :
    sigmaMinusC (a3ExtRootVecC c) = a3ExtRootVecC (sigmaMinusMatC *ᵥ c) := by
  dsimp [sigmaMinusC, sigmaMinusMatC, sigmaMinusMat]
  simp only [mul_apply_eq_comp, a3ExtSimpleReflC_rootVec, Matrix.mulVec_mulVec]
  rw [map_intCast_mul, map_intCast_mul, mul_assoc]

theorem sigmaL'C_rootVec (c : Fin 6 → ℂ) :
    sigmaL'C (a3ExtRootVecC c) = a3ExtRootVecC (sigmaL'MatC *ᵥ c) := by
  dsimp [sigmaL'C, sigmaL'MatC, sigmaL'Mat]
  rw [mul_apply_eq_comp, sigmaPlusC_rootVec, sigmaMinusC_rootVec, Matrix.mulVec_mulVec,
    map_intCast_mul]
  rfl

/-- Color-class projection `q^+` onto odd-indexed roots `{1, 3, 5}` (Eq. (613)). -/
def qPlusVec (v : Fin 6 → ℂ) : Fin 6 → ℂ := ![0, v 1, 0, v 3, 0, v 5]
/-- Color-class projection `q^-` onto even-indexed roots `{0, 2, 4}` (Eq. (614)). -/
def qMinusVec (v : Fin 6 → ℂ) : Fin 6 → ℂ := ![v 0, 0, v 2, 0, v 4, 0]
theorem qPlusVec_def (v : Fin 6 → ℂ) : qPlusVec v = ![0, v 1, 0, v 3, 0, v 5] := (rfl)
theorem qMinusVec_def (v : Fin 6 → ℂ) : qMinusVec v = ![v 0, 0, v 2, 0, v 4, 0] := (rfl)

/-- Root-space vector `q^+` in `ℂ⁸` (Eq. (613)). -/
def qPlus (v : Fin 6 → ℂ) : Fin 8 → ℂ := a3ExtRootVecC (qPlusVec v)
/-- Root-space vector `q^-` in `ℂ⁸` (Eq. (614)). -/
def qMinus (v : Fin 6 → ℂ) : Fin 8 → ℂ := a3ExtRootVecC (qMinusVec v)

private lemma sigmaPlusMatC_qPlusVec (v : Fin 6 → ℂ) :
    sigmaPlusMatC *ᵥ qPlusVec v = -qPlusVec v := by
  ext i
  rw [sigmaPlusMatC, sigmaPlusMat]
  have h1 : Matrix.reflMatrix a3ExtCartanMatrix 1 * Matrix.reflMatrix a3ExtCartanMatrix 3 *
      Matrix.reflMatrix a3ExtCartanMatrix 5 = Matrix.of ![
        ![(1 : ℤ), 0, 0, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
        ![0, 0, 1, -1, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, -1]] := by decide
  rw [h1]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, qPlusVec]

private lemma sigmaMinusMatC_qMinusVec (v : Fin 6 → ℂ) :
    sigmaMinusMatC *ᵥ qMinusVec v = -qMinusVec v := by
  ext i
  rw [sigmaMinusMatC, sigmaMinusMat]
  have h1 : Matrix.reflMatrix a3ExtCartanMatrix 0 * Matrix.reflMatrix a3ExtCartanMatrix 2 *
      Matrix.reflMatrix a3ExtCartanMatrix 4 =
      Matrix.of fun r c : Fin 6 ↦
        if r = 0 ∧ c = 0 then (-1 : ℤ)
        else if r = 0 ∧ c = 1 then 1
        else if r = 1 ∧ c = 1 then 1
        else if r = 2 ∧ c = 1 then 1
        else if r = 2 ∧ c = 2 then -1
        else if r = 2 ∧ c = 3 then 1
        else if r = 2 ∧ c = 5 then 1
        else if r = 3 ∧ c = 3 then 1
        else if r = 4 ∧ c = 3 then 1
        else if r = 4 ∧ c = 4 then -1
        else if r = 4 ∧ c = 5 then 1
        else if r = 5 ∧ c = 5 then 1
        else 0 := by decide
  rw [h1]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, qMinusVec]

private lemma sigmaPlusMatC_qMinusVec {v : Fin 6 → ℂ} {lam : ℂ}
    (hv : (a3ExtCartanMatrix.map Int.cast) *ᵥ v = lam • v) :
    sigmaPlusMatC *ᵥ qMinusVec v = qMinusVec v + (2 - lam) • qPlusVec v := by
  have hr (k : Fin 6) : ((a3ExtCartanMatrix.map Int.cast) *ᵥ v) k = lam * v k :=
    congrFun hv k
  have h1 := hr 1
  have h3 := hr 3
  have h5 := hr 5
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map_apply,
    a3ExtCartanMatrix_apply] at h1 h3 h5
  norm_num at h1 h3 h5
  have hM : sigmaPlusMat =
      Matrix.reflMatrix a3ExtCartanMatrix 1 * Matrix.reflMatrix a3ExtCartanMatrix 3 *
        Matrix.reflMatrix a3ExtCartanMatrix 5 := rfl
  have hmat : sigmaPlusMat = Matrix.of ![
      ![(1 : ℤ), 0, 0, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 0, 1, -1, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, -1]] := by rw [hM]; decide
  ext i
  rw [sigmaPlusMatC, hmat]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, qMinusVec, qPlusVec]
  · linear_combination -h1
  · linear_combination -h3
  · linear_combination -h5

private lemma sigmaMinusMatC_qPlusVec {v : Fin 6 → ℂ} {lam : ℂ}
    (hv : (a3ExtCartanMatrix.map Int.cast) *ᵥ v = lam • v) :
    sigmaMinusMatC *ᵥ qPlusVec v = qPlusVec v + (2 - lam) • qMinusVec v := by
  have hr (k : Fin 6) : ((a3ExtCartanMatrix.map Int.cast) *ᵥ v) k = lam * v k :=
    congrFun hv k
  have h0 := hr 0
  have h2 := hr 2
  have h4 := hr 4
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map_apply,
    a3ExtCartanMatrix_apply] at h0 h2 h4
  norm_num at h0 h2 h4
  have hM : sigmaMinusMat =
      Matrix.reflMatrix a3ExtCartanMatrix 0 * Matrix.reflMatrix a3ExtCartanMatrix 2 *
        Matrix.reflMatrix a3ExtCartanMatrix 4 := rfl
  have hmat : sigmaMinusMat = Matrix.of fun r c : Fin 6 ↦
      if r = 0 ∧ c = 0 then (-1 : ℤ)
      else if r = 0 ∧ c = 1 then 1
      else if r = 1 ∧ c = 1 then 1
      else if r = 2 ∧ c = 1 then 1
      else if r = 2 ∧ c = 2 then -1
      else if r = 2 ∧ c = 3 then 1
      else if r = 2 ∧ c = 5 then 1
      else if r = 3 ∧ c = 3 then 1
      else if r = 4 ∧ c = 3 then 1
      else if r = 4 ∧ c = 4 then -1
      else if r = 4 ∧ c = 5 then 1
      else if r = 5 ∧ c = 5 then 1
      else 0 := by rw [hM]; decide
  ext i
  rw [sigmaMinusMatC, hmat]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, qMinusVec, qPlusVec]
  · linear_combination -h0
  · linear_combination -h2
  · linear_combination -h4

/-- General Cartan–Coxeter eigenvector correspondence (Eqs. (622–630)): for any nonzero `z : ℂ`,
if `K v = (2 - (z + z⁻¹)) v`, then `q = z q^- + q^+` satisfies `σ_{L'} q = z^2 q`, and
`q' = (-z⁻¹) q^- - q^+` satisfies `σ_{L'} q' = z⁻² q'` with `σ_- q = -q'`. -/
theorem sigmaL'MatC_eigenvector_of_cartan {v : Fin 6 → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hv : (a3ExtCartanMatrix.map Int.cast) *ᵥ v = (2 - (z + z⁻¹)) • v) :
    let q := z • qMinusVec v + qPlusVec v
    let q' := (-z⁻¹) • qMinusVec v - qPlusVec v
    sigmaL'MatC *ᵥ q = (z ^ 2) • q ∧
      sigmaL'MatC *ᵥ q' = (z ^ 2)⁻¹ • q' ∧
      sigmaMinusMatC *ᵥ q = -q' := by
  intro q q'
  have h1 := sigmaPlusMatC_qPlusVec v
  have h2 := sigmaMinusMatC_qMinusVec v
  have h3 := sigmaPlusMatC_qMinusVec hv
  have h4 := sigmaMinusMatC_qPlusVec hv
  have hsp : sigmaPlusMatC *ᵥ q = z • qMinusVec v + (z ^ 2) • qPlusVec v := by
    dsimp [q]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, h1, h3]
    ext i; simp; field_simp [hz]; ring
  have hsm_q : sigmaMinusMatC *ᵥ q = -q' := by
    dsimp [q, q']
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, h2, h4]
    ext i; simp; ring
  have hmulC : sigmaL'MatC = sigmaMinusMatC * sigmaPlusMatC := by
    ext i j
    change ((sigmaMinusMat * sigmaPlusMat : Matrix (Fin 6) (Fin 6) ℤ) i j : ℂ) =
      (sigmaMinusMatC * sigmaPlusMatC) i j
    simp [sigmaMinusMatC, sigmaPlusMatC, Matrix.mul_apply]
  have hL : sigmaL'MatC *ᵥ q = (z ^ 2) • q := by
    rw [hmulC, ← Matrix.mulVec_mulVec]
    rw [hsp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h2, h4]
    dsimp [q]
    ext i; simp; field_simp [hz]; ring
  have hsp' : sigmaPlusMatC *ᵥ q' = (-z⁻¹) • qMinusVec v - (z ^ 2)⁻¹ • qPlusVec v := by
    dsimp [q']
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h3]
    ext i; simp; field_simp [hz]; ring
  have hL' : sigmaL'MatC *ᵥ q' = (z ^ 2)⁻¹ • q' := by
    rw [hmulC, ← Matrix.mulVec_mulVec]
    rw [hsp', Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h2, h4]
    dsimp [q']
    ext i; simp; field_simp [hz]; ring
  exact ⟨hL, hL', hsm_q⟩

/-- Trigonometric Cartan–Coxeter eigenvector theorem (Eqs. (622–630)): if `K v = (2 - 2 cos θ) v`,
then `q = e^{iθ/2} q^- + e^{-iθ/2} q^+` satisfies `σ_{L'} q = e^{2iθ} q` in `ℂ⁸`. -/
theorem sigmaL'C_eigenvector_cos {v : Fin 6 → ℂ} (θ : ℂ)
    (hv : (a3ExtCartanMatrix.map Int.cast) *ᵥ v = (2 - 2 * Complex.cos θ) • v) :
    let q := Complex.exp (Complex.I * θ / 2) • qMinus v +
      Complex.exp (-Complex.I * θ / 2) • qPlus v
    sigmaL'C q = Complex.exp (2 * Complex.I * θ) • q := by
  intro q
  set z : ℂ := Complex.exp (Complex.I * θ)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : z + z⁻¹ = 2 * Complex.cos θ := by
    rw [← Complex.exp_neg]
    dsimp [z]
    rw [Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    ring_nf
  have hv' : (a3ExtCartanMatrix.map Int.cast) *ᵥ v = (2 - (z + z⁻¹)) • v := by
    rwa [hcos]
  have hvec := (sigmaL'MatC_eigenvector_of_cartan hz hv').1
  have hscale :
      Complex.exp (-Complex.I * θ / 2) • (z • qMinusVec v + qPlusVec v) =
        Complex.exp (Complex.I * θ / 2) • qMinusVec v +
          Complex.exp (-Complex.I * θ / 2) • qPlusVec v := by
    ext i
    dsimp only [z]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc, ← Complex.exp_add,
      show -Complex.I * θ / 2 + Complex.I * θ = Complex.I * θ / 2 by ring]
  have hq : q = a3ExtRootVecC
      (Complex.exp (-Complex.I * θ / 2) • (z • qMinusVec v + qPlusVec v)) := by
    rw [hscale]
    dsimp [q, qMinus, qPlus, a3ExtRootVecC]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [add_smul]
  rw [hq, sigmaL'C_rootVec, Matrix.mulVec_smul, hvec, smul_comm, ← smul_assoc]
  have hz2 : z ^ 2 = Complex.exp (2 * Complex.I * θ) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    ring_nf
  rw [hz2]
  dsimp [a3ExtRootVecC]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc]

/-- Algebraic constant `y_1 = √(3 + √3)` governing `2 cos θ_1`. -/
noncomputable def a3Y1 : ℝ := Real.sqrt (3 + Real.sqrt 3)
/-- Algebraic constant `y_2 = √(3 - √3)` governing `2 cos θ_2`. -/
noncomputable def a3Y2 : ℝ := Real.sqrt (3 - Real.sqrt 3)
theorem a3Y1_def : a3Y1 = Real.sqrt (3 + Real.sqrt 3) := (rfl)
theorem a3Y2_def : a3Y2 = Real.sqrt (3 - Real.sqrt 3) := (rfl)

private lemma sqrt3_bounds : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  constructor
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem a3Y1_bounds : 2 < a3Y1 ∧ a3Y1 ^ 4 - 6 * a3Y1 ^ 2 + 6 = 0 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := sqrt3_bounds.1
  have hy2 : a3Y1 ^ 2 = 3 + Real.sqrt 3 := Real.sq_sqrt (by linarith)
  constructor
  · rw [a3Y1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · rw [show a3Y1 ^ 4 = (a3Y1 ^ 2) ^ 2 by ring, hy2]
    ring_nf; rw [hs3]; norm_num

theorem a3Y2_bounds : 0 < a3Y2 ∧ a3Y2 < 2 ∧ a3Y2 ^ 4 - 6 * a3Y2 ^ 2 + 6 = 0 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ⟨h1, h2⟩ := sqrt3_bounds
  have hy2 : a3Y2 ^ 2 = 3 - Real.sqrt 3 := Real.sq_sqrt (by linarith)
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_, ?_⟩
  · rw [a3Y2, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · rw [show a3Y2 ^ 4 = (a3Y2 ^ 2) ^ 2 by ring, hy2]
    ring_nf; rw [hs3]; norm_num

/-- The six real eigenvalues `λ₁, …, λ₆` of `a3ExtCartanMatrix`: `2 - y₁`, `2 - y₂`, `2`, `2`,
`2 + y₂`, `2 + y₁` (with `λ₁ < 0` the unique negative eigenvalue). -/
noncomputable def a3CartanEig (j : Fin 6) : ℝ :=
  match j with
  | 0 => 2 - a3Y1
  | 1 => 2 - a3Y2
  | 2 => 2
  | 3 => 2
  | 4 => 2 + a3Y2
  | 5 => 2 + a3Y1

theorem a3CartanEig_isRoot (j : Fin 6) :
    (a3ExtCartanMatrix.charpoly.map (algebraMap ℤ ℝ)).IsRoot (a3CartanEig j) := by
  rw [Polynomial.IsRoot, Polynomial.eval_map, a3ExtCartanMatrix_charpoly]
  have hy1 := a3Y1_bounds.2
  have hy2 := a3Y2_bounds.2.2
  have hchar (x : ℝ) :
      ((Polynomial.X - Polynomial.C 2) ^ 2 *
        (Polynomial.X ^ 4 - Polynomial.C 8 * Polynomial.X ^ 3 +
          Polynomial.C 18 * Polynomial.X ^ 2 - Polynomial.C 8 * Polynomial.X -
          Polynomial.C (2 : ℤ))).eval₂ (algebraMap ℤ ℝ) x =
        (x - 2) ^ 2 * (x ^ 4 - 8 * x ^ 3 + 18 * x ^ 2 - 8 * x - 2) := by
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X]
  rw [hchar]
  fin_cases j <;> dsimp [a3CartanEig]
  · refine mul_eq_zero_of_right _ ?_; linear_combination hy1
  · refine mul_eq_zero_of_right _ ?_; linear_combination hy2
  · norm_num
  · norm_num
  · refine mul_eq_zero_of_right _ ?_; linear_combination hy2
  · refine mul_eq_zero_of_right _ ?_; linear_combination hy1

theorem a3CartanEig_signs :
    a3CartanEig 0 < 0 ∧ 0 < a3CartanEig 1 ∧ a3CartanEig 2 = 2 ∧
      a3CartanEig 3 = 2 ∧ 2 < a3CartanEig 4 ∧ 4 < a3CartanEig 5 := by
  have hy1 := a3Y1_bounds.1
  have ⟨hy20, hy22, _⟩ := a3Y2_bounds
  refine ⟨by dsimp [a3CartanEig]; linarith, by dsimp [a3CartanEig]; linarith, rfl, rfl,
    by dsimp [a3CartanEig]; linarith, by dsimp [a3CartanEig]; linarith⟩

/-- Explicit Cartan eigenvector `K v = (2 - y) v` for any root `y` of `y^4 - 6 y^2 + 6 = 0`. -/
def a3CartanEigVecOfY (y : ℝ) : Fin 6 → ℝ :=
  ![y * (y ^ 2 - 2), 4 * y ^ 2 - 6, y * (3 * y ^ 2 - 4),
    5 * y ^ 2 - 6, y * (2 * y ^ 2 - 2), 5 * y ^ 2 - 6]
theorem a3CartanEigVecOfY_def (y : ℝ) :
    a3CartanEigVecOfY y = ![y * (y ^ 2 - 2), 4 * y ^ 2 - 6, y * (3 * y ^ 2 - 4),
      5 * y ^ 2 - 6, y * (2 * y ^ 2 - 2), 5 * y ^ 2 - 6] := (rfl)

theorem a3CartanEigVecOfY_isEig {y : ℝ} (hy : y ^ 4 - 6 * y ^ 2 + 6 = 0) :
    (a3ExtCartanMatrix.map Int.cast) *ᵥ a3CartanEigVecOfY y =
      (2 - y) • a3CartanEigVecOfY y := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, a3ExtCartanMatrix_apply,
      a3CartanEigVecOfY]
  · linear_combination hy
  · ring
  · linear_combination 3 * hy
  · ring
  · linear_combination 2 * hy
  · ring

/-- First explicit `λ = 2` eigenvector `(0, 0, 0, 1, 0, -1)` of `a3ExtCartanMatrix`. -/
def a3EigVec2A : Fin 6 → ℝ := ![0, 0, 0, 1, 0, -1]
/-- Second explicit `λ = 2` eigenvector `(-1, 0, 1, 0, -1, 0)` of `a3ExtCartanMatrix`. -/
def a3EigVec2B : Fin 6 → ℝ := ![-1, 0, 1, 0, -1, 0]
theorem a3EigVec2A_def : a3EigVec2A = ![0, 0, 0, 1, 0, -1] := (rfl)
theorem a3EigVec2B_def : a3EigVec2B = ![-1, 0, 1, 0, -1, 0] := (rfl)

theorem a3EigVec2_isEig :
    (a3ExtCartanMatrix.map Int.cast) *ᵥ a3EigVec2A = (2 : ℝ) • a3EigVec2A ∧
      (a3ExtCartanMatrix.map Int.cast) *ᵥ a3EigVec2B = (2 : ℝ) • a3EigVec2B := by
  constructor <;>
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, a3ExtCartanMatrix_apply,
        a3EigVec2A, a3EigVec2B]

private noncomputable def a3Arccosh (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))

private lemma a3Arccosh_pos {x : ℝ} (hx : 1 < x) : 0 < a3Arccosh x :=
  Real.log_pos (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)])

private lemma cosh_a3Arccosh {x : ℝ} (hx : 1 ≤ x) : Real.cosh (a3Arccosh x) = x := by
  have hx0 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hx0
  have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
    linear_combination -hsq
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hexp : Real.exp (a3Arccosh x) = x + Real.sqrt (x ^ 2 - 1) := Real.exp_log hpos
  have hexp_neg : Real.exp (-a3Arccosh x) = x - Real.sqrt (x ^ 2 - 1) := by
    rw [Real.exp_neg, hexp, inv_eq_of_mul_eq_one_right hprod]
  rw [Real.cosh_eq, hexp, hexp_neg]; ring

/-- Real Coxeter angle `θ₂ = arccos(y₂ / 2)` (Eq. (639)). -/
noncomputable def a3Theta2Real : ℝ := Real.arccos (a3Y2 / 2)
theorem a3Theta2Real_def : a3Theta2Real = Real.arccos (a3Y2 / 2) := (rfl)

/-- Complexified Coxeter angles `θ₁, …, θ₆` with `θ_j + θ_{7-j} = π` (Eqs. (634–640)). -/
noncomputable def a3CoxeterAngle (j : Fin 6) : ℂ :=
  match j with
  | 0 => Complex.I * a3Arccosh (a3Y1 / 2)
  | 1 => a3Theta2Real
  | 2 => Real.pi / 2
  | 3 => Real.pi / 2
  | 4 => Real.pi - a3Theta2Real
  | 5 => Real.pi - Complex.I * a3Arccosh (a3Y1 / 2)

theorem a3CoxeterAngle_pair (j : Fin 6) :
    a3CoxeterAngle j + a3CoxeterAngle ⟨5 - j.val, by omega⟩ = Real.pi := by
  fin_cases j <;> (dsimp [a3CoxeterAngle]; ring)

theorem a3CoxeterAngle_rel (j : Fin 6) :
    2 - 2 * Complex.cos (a3CoxeterAngle j) = (a3CartanEig j : ℂ) := by
  have hy1_gt : 1 ≤ a3Y1 / 2 := by linarith [a3Y1_bounds.1]
  have hy2_lo : -1 ≤ a3Y2 / 2 := by linarith [a3Y2_bounds.1]
  have hy2_hi : a3Y2 / 2 ≤ 1 := by linarith [a3Y2_bounds.2.1]
  have hcosh : Complex.cos (Complex.I * a3Arccosh (a3Y1 / 2)) = (a3Y1 / 2 : ℂ) := by
    rw [show Complex.I * (a3Arccosh (a3Y1 / 2) : ℂ) =
      (a3Arccosh (a3Y1 / 2) : ℂ) * Complex.I by ring,
      Complex.cos_mul_I, ← Complex.ofReal_cosh, cosh_a3Arccosh hy1_gt]
    simp
  have hcos2 : Complex.cos (a3Theta2Real : ℂ) = (a3Y2 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, a3Theta2Real, Real.cos_arccos hy2_lo hy2_hi]
    simp
  fin_cases j
  · simp [a3CoxeterAngle, a3CartanEig, hcosh]; ring
  · simp [a3CoxeterAngle, a3CartanEig, hcos2]; ring
  · simp [a3CoxeterAngle, a3CartanEig]
  · simp [a3CoxeterAngle, a3CartanEig]
  · simp [a3CoxeterAngle, a3CartanEig, Complex.cos_pi_sub, hcos2]; ring
  · simp [a3CoxeterAngle, a3CartanEig, Complex.cos_pi_sub, hcosh]; ring

theorem a3Theta2_sec_eq :
    (Real.cos (Real.pi - a3Theta2Real))⁻¹ = -Real.sqrt (2 + 2 / Real.sqrt 3) := by
  have hcos : Real.cos (Real.pi - a3Theta2Real) = -a3Y2 / 2 := by
    rw [Real.cos_pi_sub, a3Theta2Real,
      Real.cos_arccos (by linarith [a3Y2_bounds.1]) (by linarith [a3Y2_bounds.2.1])]
    ring
  rw [hcos]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hy2_pos : 0 < a3Y2 := a3Y2_bounds.1
  have hy2_sq : a3Y2 ^ 2 = 3 - Real.sqrt 3 := by
    rw [a3Y2]; exact Real.sq_sqrt (by linarith [sqrt3_bounds.2])
  have hsq : ((-a3Y2 / 2)⁻¹) ^ 2 = 2 + 2 / Real.sqrt 3 := by
    have hne : a3Y2 ≠ 0 := hy2_pos.ne'
    have h3 : (3 - Real.sqrt 3 : ℝ) ≠ 0 := by linarith [sqrt3_bounds.2]
    rw [inv_pow, div_pow, neg_sq, hy2_sq]
    field_simp [hne, hs3_ne, h3]
    rw [show (3 - Real.sqrt 3) * (Real.sqrt 3 + 1) =
      2 * Real.sqrt 3 + 3 - Real.sqrt 3 ^ 2 by ring, hs3]
    ring
  have hneg : (-a3Y2 / 2)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
  rw [← neg_neg ((-a3Y2 / 2)⁻¹), neg_inj, ← Real.sqrt_sq (by linarith : 0 ≤ -((-a3Y2 / 2)⁻¹)),
    neg_sq, hsq]

private lemma cos_two_a3Theta2Real :
    2 * Real.cos (2 * a3Theta2Real) = 1 - Real.sqrt 3 := by
  have hcos : Real.cos a3Theta2Real = a3Y2 / 2 := by
    rw [a3Theta2Real, Real.cos_arccos (by linarith [a3Y2_bounds.1])
      (by linarith [a3Y2_bounds.2.1])]
  have hy2 : a3Y2 ^ 2 = 3 - Real.sqrt 3 := by
    rw [a3Y2, Real.sq_sqrt (by linarith [sqrt3_bounds.2])]
  rw [Real.cos_two_mul, hcos]
  ring_nf; rw [hy2]; ring

/-- Irrationality of `2 θ_2 / π` via Chebyshev polynomials `Polynomial.Chebyshev.C` and Galois
conjugation `1 - √3 ↔ 1 + √3 = 2 cosh(2 u) > 2`. -/
theorem a3Theta2_irrational_mul_pi (h : ℕ) (m : ℤ) (hh : h ≠ 0) :
    (h : ℝ) * (2 * a3Theta2Real) ≠ (m : ℝ) * Real.pi := by
  intro heq
  have hcos : Real.cos ((h : ℤ) * (2 * a3Theta2Real)) = Real.cos (m * Real.pi) := by
    rw [Int.cast_natCast, heq]
  let eps : ℤ := if Even m then 1 else -1
  have hcos_m : Real.cos (m * Real.pi) = (eps : ℝ) := by
    rw [Real.cos_int_mul_pi]
    rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hp : (-1 : ℝ) ^ (2 * k) = 1 := by rw [_root_.zpow_mul]; norm_num
      simp [eps, even_two_mul k, hp]
    · have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), _root_.zpow_mul]; norm_num
      simp [eps, Int.not_even_two_mul_add_one k, hp]
  have hcheb : (Polynomial.Chebyshev.C ℝ h).eval (1 - Real.sqrt 3) = 2 * (eps : ℝ) := by
    rw [← cos_two_a3Theta2Real, Polynomial.Chebyshev.C_two_mul_real_cos, hcos, hcos_m]
  let P : ℤ[X] := Polynomial.Chebyshev.C ℤ h - Polynomial.C (2 * eps)
  let Q : ℤ[X] := Polynomial.X ^ 2 - (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
  have hlin_deg :
      (Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C 2).degree < (2 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hc : (Polynomial.C (2 : ℤ)).degree ≤ 0 := Polynomial.degree_C_le
      have hx : (Polynomial.X : ℤ[X]).degree ≤ 1 := Polynomial.degree_X_le
      have hsum := add_le_add hc hx
      exact lt_of_le_of_lt hsum (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub hlin_deg
  have hQ_deg : Q.natDegree = 2 := by
    have hlt : (Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C 2).natDegree <
        (Polynomial.X ^ 2 : ℤ[X]).natDegree := by
      have ha : (Polynomial.C (2 : ℤ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le 2 _).trans Polynomial.natDegree_X_le
      have hb : (Polynomial.C (2 : ℤ)).natDegree ≤ 0 := (Polynomial.natDegree_C 2).le
      rw [Polynomial.natDegree_X_pow]
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQ_ne_one : Q ≠ 1 := by
    intro h1
    have hd1 := congrArg Polynomial.natDegree h1
    rw [hQ_deg, Polynomial.natDegree_one] at hd1
    omega
  have hcheb_map : (Polynomial.Chebyshev.C ℤ h).map (algebraMap ℤ ℝ) =
      Polynomial.Chebyshev.C ℝ h :=
    Polynomial.Chebyshev.map_C (algebraMap ℤ ℝ) h
  have hP_eval1 : (P.map (algebraMap ℤ ℝ)).eval (1 - Real.sqrt 3) = 0 := by
    have hval : (P.map (algebraMap ℤ ℝ)).eval (1 - Real.sqrt 3) =
        ((Polynomial.Chebyshev.C ℤ h).map (algebraMap ℤ ℝ)).eval (1 - Real.sqrt 3) -
          ((Polynomial.C (2 * eps)).map (algebraMap ℤ ℝ)).eval (1 - Real.sqrt 3) := by
      rw [Polynomial.map_sub, Polynomial.eval_sub]
    rw [hcheb_map, hcheb, Polynomial.map_C, Polynomial.eval_C] at hval
    rw [hval]
    simp [Int.cast_mul, Int.cast_ofNat]
  have hdiv := Polynomial.modByMonic_add_div P Q
  have hrem_deg : (P %ₘ Q).natDegree < 2 := by
    rw [← hQ_deg]
    exact Polynomial.natDegree_modByMonic_lt P hQ_monic hQ_ne_one
  set R : ℤ[X] := P %ₘ Q
  let a : ℤ := R.coeff 1
  let b : ℤ := R.coeff 0
  have hR_eq : R = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    ext k
    rcases k with _ | _ | k
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp [b]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp [a]
    · have h0 : R.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
  have hQ_eval1 : (Q.map (algebraMap ℤ ℝ)).eval (1 - Real.sqrt 3) = 0 := by
    dsimp [Q]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, eq_intCast, Int.cast_ofNat]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hs3]; norm_num
  have hR_eval1 : (R.map (algebraMap ℤ ℝ)).eval (1 - Real.sqrt 3) = 0 := by
    have hmap := congrArg (fun p : ℤ[X] ↦ (p.map (algebraMap ℤ ℝ)).eval (1 - Real.sqrt 3)) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hQ_eval1, zero_mul, add_zero, hP_eval1] at hmap
    exact hmap
  have hR_eval1' : (a : ℝ) * (1 - Real.sqrt 3) + (b : ℝ) = 0 := by
    have hval : (R.map (algebraMap ℤ ℝ)).eval (1 - Real.sqrt 3) =
        (a : ℝ) * (1 - Real.sqrt 3) + (b : ℝ) := by
      rw [hR_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      simp
    exact hval ▸ hR_eval1
  have ha0 : a = 0 := by
    by_contra hane
    have hirr : Irrational (Real.sqrt 3) := Nat.Prime.irrational_sqrt (by decide)
    refine hirr ⟨((a + b : ℚ) / a), ?_⟩
    have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hane
    have hsq3 : (a : ℝ) * Real.sqrt 3 = (a + b : ℝ) := by linarith
    have hdiv3 : Real.sqrt 3 = (a + b : ℝ) / (a : ℝ) :=
      (eq_div_iff haR).mpr (by rw [mul_comm]; exact hsq3)
    push_cast; exact hdiv3.symm
  have hb0 : b = 0 := by
    rw [ha0, Int.cast_zero, zero_mul, zero_add] at hR_eval1'
    exact_mod_cast hR_eval1'
  have hR0 : R = 0 := by rw [hR_eq, ha0, hb0]; simp
  have hQ_eval2 : (Q.map (algebraMap ℤ ℝ)).eval (1 + Real.sqrt 3) = 0 := by
    dsimp [Q]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, eq_intCast, Int.cast_ofNat]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hs3]; norm_num
  have hP_eval2 : (P.map (algebraMap ℤ ℝ)).eval (1 + Real.sqrt 3) = 0 := by
    rw [← hdiv]
    change ((R + Q * (P /ₘ Q)).map (algebraMap ℤ ℝ)).eval (1 + Real.sqrt 3) = 0
    rw [hR0, zero_add, Polynomial.map_mul, Polynomial.eval_mul, hQ_eval2, zero_mul]
  have hcheb2 : (Polynomial.Chebyshev.C ℝ h).eval (1 + Real.sqrt 3) = 2 * (eps : ℝ) := by
    have hval : (P.map (algebraMap ℤ ℝ)).eval (1 + Real.sqrt 3) =
        ((Polynomial.Chebyshev.C ℤ h).map (algebraMap ℤ ℝ)).eval (1 + Real.sqrt 3) -
          ((Polynomial.C (2 * eps)).map (algebraMap ℤ ℝ)).eval (1 + Real.sqrt 3) := by
      dsimp [P]; rw [Polynomial.map_sub, Polynomial.eval_sub]
    rw [hP_eval2, hcheb_map, Polynomial.map_C, Polynomial.eval_C] at hval
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat] at hval
    linarith
  let u : ℝ := a3Arccosh ((1 + Real.sqrt 3) / 2)
  have hu_gt1 : 1 < (1 + Real.sqrt 3) / 2 := by linarith [sqrt3_bounds.1]
  have hu_pos : 0 < u := a3Arccosh_pos hu_gt1
  have h2cosh : 2 * Real.cosh u = 1 + Real.sqrt 3 := by
    rw [cosh_a3Arccosh hu_gt1.le]; ring
  have hcosh_eval := Polynomial.Chebyshev.C_two_mul_real_cosh u h
  rw [h2cosh, hcheb2] at hcosh_eval
  have hhu_pos : 0 < (h : ℝ) * u := by
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)
    exact mul_pos hh_pos hu_pos
  have hcosh_gt1 : 1 < Real.cosh ((h : ℤ) * u) := by
    rw [Int.cast_natCast, Real.cosh_eq, Real.exp_neg]
    have hexp1 : 1 < Real.exp ((h : ℝ) * u) := Real.one_lt_exp_iff.mpr hhu_pos
    have hexp_pos : 0 < Real.exp ((h : ℝ) * u) := Real.exp_pos _
    have hsq : 0 < (Real.exp ((h : ℝ) * u) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hinv : (Real.exp ((h : ℝ) * u))⁻¹ * Real.exp ((h : ℝ) * u) = 1 :=
      inv_mul_cancel₀ hexp_pos.ne'
    have hmul : (Real.exp ((h : ℝ) * u) + (Real.exp ((h : ℝ) * u))⁻¹ - 2) *
        Real.exp ((h : ℝ) * u) = (Real.exp ((h : ℝ) * u) - 1) ^ 2 := by
      linear_combination hinv
    have h2 : 2 < Real.exp ((h : ℝ) * u) + (Real.exp ((h : ℝ) * u))⁻¹ := by nlinarith
    linarith
  have heps_le : (eps : ℝ) ≤ 1 := by
    dsimp only [eps]; split_ifs <;> norm_num
  linarith

theorem a3ExtWeylRep_sigmaL'_pow (k : ℕ) (c : Fin 6 → ℤ) :
    a3ExtWeylRep (sigmaL' ^ k) (a3ExtRootVec c) = a3ExtRootVec (sigmaL'Mat ^ k *ᵥ c) := by
  have h1 : ∀ c' : Fin 6 → ℤ,
      a3ExtWeylRep sigmaL' (a3ExtRootVec c') = a3ExtRootVec (sigmaL'Mat *ᵥ c') := by
    intro c'
    rw [sigmaL'_eq_mul, sigmaMinus_eq_word, sigmaPlus_eq_word, sigmaL'Mat, sigmaMinusMat,
      sigmaPlusMat]
    simp only [map_mul, a3ExtWeylRep_simple, mul_apply_eq_comp, a3ExtSimpleRefl_rootVec,
      Matrix.mulVec_mulVec, ← mul_assoc]
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, mul_apply_eq_comp, h1, ih, Matrix.mulVec_mulVec, ← pow_succ]

/-- The bipartite Lorentzian Coxeter element `σ_{L'} = σ_- σ_+` has infinite order in
`W((A₃)_{-2})` (lines 642–643). -/
theorem sigmaL'_infinite_order : ¬IsOfFinOrder sigmaL' := by
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨h, hh_pos, hpow⟩ := hfin
  have hmat : sigmaL'Mat ^ h = 1 := by
    ext i j
    let ej : Fin 6 → ℤ := Pi.single j 1
    have hact := congrArg (fun w ↦ a3ExtWeylRep w (a3ExtRootVec ej)) hpow
    rw [map_one, FunLike.coe_one_eq_id, id_eq, a3ExtWeylRep_sigmaL'_pow] at hact
    have hlin : ∑ k : Fin 6, (((sigmaL'Mat ^ h *ᵥ ej) k - ej k : ℤ) : ℝ) •
        a3ExtSimpleRoot k = 0 := by
      dsimp [a3ExtRootVec, a3ExtRootVecReal] at hact
      rw [← sub_eq_zero] at hact
      simpa only [← Finset.sum_sub_distrib, ← sub_smul, Int.cast_sub] using hact
    have hzero := (Fintype.linearIndependent_iff.mp a3ExtSimpleRoot_linearIndependent) _ hlin i
    rw [Int.cast_sub] at hzero
    have hi : ((sigmaL'Mat ^ h *ᵥ ej) i : ℝ) = (ej i : ℝ) := sub_eq_zero.mp hzero
    have hiz : (sigmaL'Mat ^ h *ᵥ ej) i = ej i := by exact_mod_cast hi
    have hiz' : (sigmaL'Mat ^ h) i j = ej i := by
      simpa [ej, Matrix.mulVec_single] using hiz
    dsimp [ej] at hiz'
    rw [hiz', Matrix.one_apply, Pi.single_apply, eq_comm]
  have hmatC : sigmaL'MatC ^ h = 1 := by
    have hmap : sigmaL'MatC = sigmaL'Mat.map (Int.castRingHom ℂ) := rfl
    rw [hmap, ← Matrix.map_pow, hmat, Matrix.map_one _ (map_zero _) (map_one _)]
  set v₂ : Fin 6 → ℂ := fun k ↦ (a3CartanEigVecOfY a3Y2 k : ℂ)
  have hv₂_eig : (a3ExtCartanMatrix.map Int.cast) *ᵥ v₂ = (2 - (a3Y2 : ℂ)) • v₂ := by
    have hr := a3CartanEigVecOfY_isEig a3Y2_bounds.2.2
    ext k
    have hk := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun hr k)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at hk ⊢
    push_cast at hk ⊢
    exact hk
  set z₂ : ℂ := Complex.exp (Complex.I * (a3Theta2Real : ℂ))
  have hz₂ : z₂ ≠ 0 := Complex.exp_ne_zero _
  have hz₂_sum : z₂ + z₂⁻¹ = (a3Y2 : ℂ) := by
    rw [← Complex.exp_neg]
    dsimp [z₂]
    have hcos : 2 * Complex.cos (a3Theta2Real : ℂ) = (a3Y2 : ℂ) := by
      rw [← Complex.ofReal_cos, a3Theta2Real,
        Real.cos_arccos (by linarith [a3Y2_bounds.1]) (by linarith [a3Y2_bounds.2.1])]
      push_cast; ring
    rw [Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at hcos
    simpa only [show (a3Theta2Real : ℂ) * Complex.I = Complex.I * (a3Theta2Real : ℂ) by ring,
      show -(a3Theta2Real : ℂ) * Complex.I = -(Complex.I * (a3Theta2Real : ℂ)) by ring] using hcos
  have hv₂_z : (a3ExtCartanMatrix.map Int.cast) *ᵥ v₂ = (2 - (z₂ + z₂⁻¹)) • v₂ := by
    rwa [hz₂_sum]
  have heig := (sigmaL'MatC_eigenvector_of_cartan hz₂ hv₂_z).1
  set q₂ : Fin 6 → ℂ := z₂ • qMinusVec v₂ + qPlusVec v₂
  have hpow_q_fn : ∀ n : ℕ, (sigmaL'MatC ^ n) *ᵥ q₂ = ((z₂ ^ 2) ^ n) • q₂ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hscal : (z₂ ^ 2) ^ n * z₂ ^ 2 = (z₂ ^ 2) ^ (n + 1) := by ring
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, hscal]
  have hpow_q := hpow_q_fn h
  rw [hmatC, Matrix.one_mulVec] at hpow_q
  have hq₂1 : q₂ 1 ≠ 0 := by
    have hy2sq : a3Y2 ^ 2 = 3 - Real.sqrt 3 := by
      rw [a3Y2, Real.sq_sqrt (by linarith [sqrt3_bounds.2])]
    have hne : (4 * a3Y2 ^ 2 - 6 : ℝ) ≠ 0 := by
      intro hzero
      have hsq : Real.sqrt 3 = 3 / 2 := by linarith
      have hsq2 := congrArg (· ^ 2) hsq
      rw [Real.sq_sqrt (by norm_num)] at hsq2
      norm_num at hsq2
    have hnec : (4 * (a3Y2 : ℂ) ^ 2 - 6 : ℂ) ≠ 0 := by exact_mod_cast hne
    simpa [q₂, qMinusVec, qPlusVec, v₂, a3CartanEigVecOfY] using hnec
  have h1c := congrFun hpow_q 1
  simp only [Pi.smul_apply, smul_eq_mul] at h1c
  have hexp1 : (z₂ ^ 2) ^ h = 1 :=
    mul_right_cancel₀ hq₂1 (by simpa only [one_mul] using h1c.symm)
  have hexp_eq : Complex.exp (Complex.I * (((h : ℝ) * (2 * a3Theta2Real)) : ℂ)) = 1 := by
    dsimp [z₂] at hexp1
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at hexp1
    simpa only [show ((h : ℕ) : ℂ) * ((2 : ℕ) * (Complex.I * (a3Theta2Real : ℂ))) =
      Complex.I * (((h : ℝ) * (2 * a3Theta2Real)) : ℂ) by push_cast; ring] using hexp1
  rw [Complex.exp_eq_one_iff] at hexp_eq
  obtain ⟨m, hm⟩ := hexp_eq
  have hmR : ((h : ℝ) * (2 * a3Theta2Real) : ℂ) = ((2 * m : ℤ) : ℂ) * Real.pi := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    calc
      Complex.I * ((h : ℝ) * (2 * a3Theta2Real) : ℂ)
        = m * (2 * Real.pi * Complex.I) := hm
      _ = Complex.I * (((2 * m : ℤ) : ℂ) * Real.pi) := by push_cast; ring
  have hreal : (h : ℝ) * (2 * a3Theta2Real) = ((2 * m : ℤ) : ℝ) * Real.pi := by
    exact_mod_cast hmR
  exact a3Theta2_irrational_mul_pi h (2 * m) hh_pos.ne' hreal

/-- Case-1 counterexample to Eq. (638): printed `θ_1 = arcsec(-2 / √(3 + √3))` has argument
strictly inside `(-1, 1)`, corresponding to `cos^2 θ_1 = (3 + √3)/4 > 1`, so no real angle
`θ : ℝ` satisfies `cos θ = ±√(3 + √3)/2`. -/
theorem eq638_printed_counterexample :
    |(-2 : ℝ) / Real.sqrt (3 + Real.sqrt 3)| < 1 ∧
      1 < (3 + Real.sqrt 3) / 4 ∧
      ¬∃ θ : ℝ, Real.cos θ = -Real.sqrt (3 + Real.sqrt 3) / 2 := by
  have hy1 := a3Y1_bounds.1
  have ha3 : a3Y1 = Real.sqrt (3 + Real.sqrt 3) := rfl
  have hs3 := sqrt3_bounds.1
  have hpos : 0 < Real.sqrt (3 + Real.sqrt 3) := by linarith
  refine ⟨?_, by linarith, ?_⟩
  · rw [abs_div, abs_neg, abs_of_pos (by norm_num), abs_of_pos hpos, div_lt_one hpos]
    exact hy1
  · rintro ⟨θ, hcos⟩
    have hbd := Real.neg_one_le_cos θ
    linarith

end Papers.arxiv_2307_02613
