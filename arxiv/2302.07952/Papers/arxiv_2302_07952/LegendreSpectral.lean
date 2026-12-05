module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Verbiest, Julian Koellermeier,
   "Capturing vertical information in radially symmetric flow using hyperbolic shallow water
   moment equations", arXiv:2302.07952 (v2), https://arxiv.org/abs/2302.07952v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2302_07952.BasisProjection
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Spectral Theory of Legendre Polynomials and HASWME Tridiagonal Submatrices

Formalizes in Lean under standard Lean axioms the spectral theory underpinning the hyperbolicity of
the Hyperbolic Axisymmetric Shallow Water Moment Equations (HASWME) from
`axisymmetric/HASWME.tex` (`arXiv:2302.07952v2`):

1. **Diagonal conjugation and real symmetric diagonalizability**: Invariance of characteristic
   polynomials, diagonalizability, and eigenvalues under invertible and nonzero-diagonal matrix
   conjugation, together with real diagonalizability and characteristic-polynomial splitting of
   real symmetric (`Matrix.IsHermitian`) matrices via `Matrix.IsHermitian.spectral_theorem`.
2. **Tridiagonal symmetrization and simple spectrum**: Explicit nonzero diagonal scaling
   `symmScale` symmetrizing any real tridiagonal matrix with `0 < a_i c_i`, yielding real
   diagonalizability, characteristic-polynomial splitting, one-dimensional eigenspace bounds
   `finrank_ker_sub_smul_tridiagonal_le_one`, and squarefreeness of the characteristic polynomial.
3. **Legendre three-term recurrences and characteristic polynomials of `A2Mat` and `A3Mat`**:
   Bonnet's three-term recurrence for `Polynomial.legendre` and its derivative counterpart, exact
   identification of `(A3Mat N 0 1).charpoly` and `(A2Mat N 1).charpoly` with normalized
   `legendre (N + 1)` and `derivative (legendre (N + 1))`, and affine/scaling spectral formulas
   and unconditional diagonalizability for `A2Mat N α₁` and `A3Mat N vrm α₁`.
4. **Strict root bounds and Rolle interlacing**: Proof that all roots of `legendre (N + 1)` lie
   in `(-1, 1)` via the column `ℓ¹`-norm bound on `A3Mat N 0 1`, Rolle interlacing of the roots of
   `legendre (N + 1)` and `derivative (legendre (N + 1))`, and coprimality of
   `(A2Mat N α₁).charpoly` and `(A3Mat N 0 α₁).charpoly` for `α₁ ≠ 0`.

## Main declarations

* `charpoly_gl_conj`, `charpoly_diag_conj`, `isDiagonalizable_diag_conj_iff`,
  `spectrum_diag_conj`, `eigenvalue_diag_conj_iff`, `isHermitian_isDiagonalizable`,
  `isHermitian_charpoly_splits`.
* `symmScale`, `symmScale_pos`, `symmScale_ne_zero`, `exists_diag_conj_isHermitian_of_tridiagonal`,
  `tridiagonalMatrix_isDiagonalizable`, `tridiagonalMatrix_charpoly_splits`,
  `finrank_ker_sub_smul_tridiagonal_le_one`, `squarefree_charpoly_tridiagonal`,
  `nodup_roots_charpoly_tridiagonal`, `card_roots_charpoly_tridiagonal`.
* `legendre_three_term`, `derivative_legendre_three_term`, `A2Mat`, `A3Mat`,
  `charpoly_A3Mat_unit`, `charpoly_A2Mat_unit`, `charpoly_A3Mat`, `charpoly_A2Mat`,
  `charpoly_A3Mat_eq_prod_roots`, `charpoly_A2Mat_eq_prod_roots`, `roots_charpoly_A3Mat`,
  `roots_charpoly_A2Mat`, `A2Mat_isDiagonalizable`, `A3Mat_isDiagonalizable`,
  `A2Mat_charpoly_splits`, `A3Mat_charpoly_splits`, `splits_legendre`,
  `nodup_and_card_roots_legendre`, `splits_nodup_and_card_roots_derivative_legendre`,
  `squarefree_charpoly_A2Mat`, `squarefree_charpoly_A3Mat`, `nodup_roots_charpoly_A2Mat`,
  `nodup_roots_charpoly_A3Mat`, `card_roots_charpoly_A2Mat`, `card_roots_charpoly_A3Mat`.
* `abs_lt_one_of_isRoot_legendre`, `interlace_roots_legendre_derivative`,
  `abs_lt_one_of_isRoot_derivative_legendre`,
  `ne_of_isRoot_derivative_legendre_of_isRoot_legendre`, `isCoprime_derivative_legendre`,
  `isCoprime_charpoly_A2Mat_A3Mat_zero`, `isCoprime_charpoly_A2Mat_comp_A3Mat`.

## Source correspondence

* `axisymmetric/HASWME.tex` (Section 3.1, `HASWME.tex:368-518`:
  shifted block `C^{(N,N)} = A3Mat N vrm α₁` in Theorem `NNOrderTheoremMatrixForm`
  [`HASWME.tex:368-377`], zero-diagonal tridiagonal submatrices `A_2^{(N,N)} = A2Mat N α₁` and
  `A_3^{(N,N)} = A3Mat N 0 α₁` with `\chi_{A_3^{(N,N)}}(\lambda - v_{r,m})` in Theorem
  `NNOrderCharPol_Verbiest` [`HASWME.tex:386-415`], real eigenvalues `v_{r,m} + b_i α₁` and
  `v_{r,m} + s_i α₁` in Theorem `theorem:eigenvaluesNN_Verbiest` [`HASWME.tex:450-486`], and
  Legendre-polynomial factorization and distinctness for `α₁ ≠ 0` in Theorem `22OrderCharPol`
  [`HASWME.tex:490-514`]).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07952

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Conjugation invariance and real symmetric diagonalizability -/

section ConjugationAndSpectral

private def diagGL {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (d : n → K) (hd : ∀ i, d i ≠ 0) : GL n K :=
  ⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹),
    by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h, hd],
    by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h, hd]⟩

/-- Conjugating a square matrix over a commutative ring by an invertible matrix `g : GL n R`
preserves its characteristic polynomial. -/
theorem charpoly_gl_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : GL n R) (A : Matrix n n R) :
    ((g : Matrix n n R) * A * ((g⁻¹ : GL n R) : Matrix n n R)).charpoly = A.charpoly := by
  rw [Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj g A

/-- Conjugating a matrix `A` by an invertible diagonal matrix `D = Matrix.diagonal d` with
nonzero diagonal entries preserves its characteristic polynomial. -/
theorem charpoly_diag_conj {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (d : n → K) (hd : ∀ i, d i ≠ 0) :
    ((Matrix.diagonal d) * A * (Matrix.diagonal (fun i ↦ (d i)⁻¹))).charpoly = A.charpoly :=
  charpoly_gl_conj (diagGL d hd) A

/-- Conjugating a matrix `A` by an invertible diagonal matrix preserves diagonalizability in both
directions. -/
theorem isDiagonalizable_diag_conj_iff {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (d : n → K) (hd : ∀ i, d i ≠ 0) :
    ((Matrix.diagonal d) * A * (Matrix.diagonal (fun i ↦ (d i)⁻¹))).IsDiagonalizable ↔
      A.IsDiagonalizable := by
  have hconj := Matrix.isDiagonalizable_mul_inv_conj_iff (diagGL d hd) (A := A)
  rw [← Matrix.coe_units_inv (diagGL d hd)] at hconj
  exact hconj

/-- Conjugating a matrix `A` by an invertible diagonal matrix preserves its spectrum. -/
theorem spectrum_diag_conj {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (d : n → K) (hd : ∀ i, d i ≠ 0) :
    spectrum K ((Matrix.diagonal d) * A * (Matrix.diagonal (fun i ↦ (d i)⁻¹))) =
      spectrum K A := by
  ext μ
  simp [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_diag_conj A d hd]

/-- A matrix `A` and its nonzero diagonal conjugate `D * A * D⁻¹` have identical eigenvalues. -/
theorem eigenvalue_diag_conj_iff {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (d : n → K) (hd : ∀ i, d i ≠ 0) (μ : K) :
    Module.End.HasEigenvalue
        ((Matrix.diagonal d) * A * (Matrix.diagonal (fun i ↦ (d i)⁻¹))).toLin' μ ↔
      Module.End.HasEigenvalue A.toLin' μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.spectrum_toLin', Matrix.spectrum_toLin', spectrum_diag_conj A d hd]

/-- Every real symmetric (`Matrix.IsHermitian`) matrix is diagonalizable over `ℝ`. -/
theorem isHermitian_isDiagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) : S.IsDiagonalizable := by
  let U := hS.eigenvectorUnitary
  let u : GL n ℝ :=
    ⟨(U : Matrix n n ℝ), (star U : Matrix n n ℝ),
      Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩
  refine ⟨u, hS.eigenvalues, ?_⟩
  have hspec := hS.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [u, U, Matrix.coe_units_inv, Unitary.coe_star] using hspec

/-- The characteristic polynomial of every real symmetric matrix splits over `ℝ`. -/
theorem isHermitian_charpoly_splits {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) : S.charpoly.Splits :=
  hS.splits_charpoly

end ConjugationAndSpectral

/-! ### 2. Tridiagonal symmetrization and simple spectrum -/

section TridiagonalSymmetrization

/-- Diagonal scaling weights `d_k` with `d_0 = 1` and `d_{k+1} = d_k √(c_k / a_k)` for
symmetrizing a real tridiagonal matrix with `a_k c_k > 0`. -/
def symmScale (a c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => symmScale a c k * Real.sqrt (c k / a k)

/-- Definitional equation for `symmScale`. -/
theorem symmScale_def (a c : ℕ → ℝ) :
    symmScale a c = fun k ↦ match k with
      | 0 => 1
      | m + 1 => symmScale a c m * Real.sqrt (c m / a m) := by
  ext k; cases k <;> rfl

/-- Base case `symmScale a c 0 = 1`. -/
@[simp, grind =]
theorem symmScale_zero (a c : ℕ → ℝ) : symmScale a c 0 = 1 := rfl

/-- Step formula `symmScale a c (k + 1) = symmScale a c k * Real.sqrt (c k / a k)`. -/
@[simp, grind =]
theorem symmScale_succ (a c : ℕ → ℝ) (k : ℕ) :
    symmScale a c (k + 1) = symmScale a c k * Real.sqrt (c k / a k) := rfl

/-- Whenever `0 < a i * c i` for all `i < m`, every `symmScale a c k` (`k ≤ m`) is strictly
positive. -/
theorem symmScale_pos {a c : ℕ → ℝ} {m : ℕ} (hac : ∀ i, i < m → 0 < a i * c i)
    {k : ℕ} (hk : k ≤ m) : 0 < symmScale a c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [symmScale_succ]
    have hkm : k < m := hk
    have hprod := hac k hkm
    have ha_ne : a k ≠ 0 := left_ne_zero_of_mul hprod.ne'
    have hdiv : 0 < c k / a k := by
      have hsq : 0 < a k ^ 2 := sq_pos_of_ne_zero ha_ne
      have hrew : c k / a k = a k * c k / a k ^ 2 := by field_simp [ha_ne]
      rw [hrew]
      exact div_pos hprod hsq
    exact mul_pos (ih (Nat.le_of_lt hkm)) (Real.sqrt_pos.mpr hdiv)

/-- Whenever `0 < a i * c i` for all `i < m`, every `symmScale a c k` (`k ≤ m`) is nonzero. -/
theorem symmScale_ne_zero {a c : ℕ → ℝ} {m : ℕ} (hac : ∀ i, i < m → 0 < a i * c i)
    {k : ℕ} (hk : k ≤ m) : symmScale a c k ≠ 0 :=
  (symmScale_pos hac hk).ne'

/-- Whenever `0 < a i * c i` for all `i + 1 < n`, every `symmScale a c k` (`k < n`) is nonzero. -/
theorem symmScale_ne_zero_of_lt {a c : ℕ → ℝ} {n : ℕ} (hac : ∀ i, i + 1 < n → 0 < a i * c i)
    {k : ℕ} (hk : k < n) : symmScale a c k ≠ 0 :=
  symmScale_ne_zero (m := n - 1) (fun i hi ↦ hac i (by omega)) (by omega)

private lemma symmScale_step_eq {a c : ℕ → ℝ} {n : ℕ}
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) {k : ℕ} (hk : k + 1 < n) :
    symmScale a c (k + 1) * a k * (symmScale a c k)⁻¹ =
      symmScale a c k * c k * (symmScale a c (k + 1))⁻¹ := by
  have hk0 : symmScale a c k ≠ 0 := symmScale_ne_zero_of_lt hac (by omega)
  have hprod := hac k hk
  have ha0 : a k ≠ 0 := left_ne_zero_of_mul hprod.ne'
  have hdiv : 0 < c k / a k := by
    have hrew : c k / a k = a k * c k / a k ^ 2 := by field_simp [ha0]
    rw [hrew]
    exact div_pos hprod (sq_pos_of_ne_zero ha0)
  have hsqrt_ne : Real.sqrt (c k / a k) ≠ 0 := (Real.sqrt_pos.mpr hdiv).ne'
  have hsq : Real.sqrt (c k / a k) * Real.sqrt (c k / a k) = c k / a k :=
    Real.mul_self_sqrt hdiv.le
  rw [symmScale_succ]
  field_simp [hk0, hsqrt_ne]
  rw [sq, hsq]
  field_simp [ha0]

/-- A real tridiagonal matrix with `0 < a i * c i` for every adjacent pair `i + 1 < n` is
diagonally conjugate via an invertible diagonal matrix to a real symmetric matrix. -/
theorem exists_diag_conj_isHermitian_of_tridiagonal (a b c : ℕ → ℝ) (n : ℕ)
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    ∃ d : Fin n → ℝ, (∀ i, d i ≠ 0) ∧
      (Matrix.diagonal d * Matrix.tridiagonalMatrix a b c n *
        Matrix.diagonal (fun i ↦ (d i)⁻¹)).IsHermitian := by
  refine ⟨fun i ↦ symmScale a c i, fun i ↦ symmScale_ne_zero_of_lt hac i.isLt, ?_⟩
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.tridiagonalMatrix_apply]
  by_cases hij : (i : ℕ) = j
  · have heq : i = j := Fin.ext hij
    subst heq
    rfl
  · by_cases hij1 : (i : ℕ) + 1 = j
    · have hji1 : (j : ℕ) = (i : ℕ) + 1 := hij1.symm
      have hne1 : (j : ℕ) ≠ i := by omega
      have hne2 : (j : ℕ) + 1 ≠ i := by omega
      simp only [ite_eq_right hij, ite_eq_left hij1, ite_eq_right hne1, ite_eq_right hne2,
        ite_eq_left hji1]
      rw [← hij1]
      exact symmScale_step_eq hac (hij1 ▸ j.isLt)
    · by_cases hji1 : (i : ℕ) = (j : ℕ) + 1
      · have hij2 : (j : ℕ) + 1 = i := hji1.symm
        have hne1 : (j : ℕ) ≠ i := by omega
        simp only [ite_eq_right hij, ite_eq_right hij1, ite_eq_left hji1, ite_eq_right hne1,
          ite_eq_left hij2]
        rw [hji1]
        exact (symmScale_step_eq hac (hji1 ▸ i.isLt)).symm
      · have hne1 : (j : ℕ) ≠ i := by omega
        have hne2 : (j : ℕ) + 1 ≠ i := by omega
        have hne3 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
        simp only [ite_eq_right hij, ite_eq_right hij1, ite_eq_right hji1, ite_eq_right hne1,
          ite_eq_right hne2, ite_eq_right hne3, mul_zero, zero_mul]

/-- Every real tridiagonal matrix with `0 < a i * c i` (`i + 1 < n`) is diagonalizable over `ℝ`.
-/
theorem tridiagonalMatrix_isDiagonalizable {a b c : ℕ → ℝ} {n : ℕ}
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    (Matrix.tridiagonalMatrix a b c n).IsDiagonalizable := by
  obtain ⟨d, hd, hS⟩ := exists_diag_conj_isHermitian_of_tridiagonal a b c n hac
  exact (isDiagonalizable_diag_conj_iff (Matrix.tridiagonalMatrix a b c n) d hd).mp
    (isHermitian_isDiagonalizable hS)

/-- The characteristic polynomial of every real tridiagonal matrix with `0 < a i * c i`
(`i + 1 < n`) splits over `ℝ`. -/
theorem tridiagonalMatrix_charpoly_splits {a b c : ℕ → ℝ} {n : ℕ}
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    (Matrix.tridiagonalMatrix a b c n).charpoly.Splits := by
  obtain ⟨d, hd, hS⟩ := exists_diag_conj_isHermitian_of_tridiagonal a b c n hac
  rw [← charpoly_diag_conj (Matrix.tridiagonalMatrix a b c n) d hd]
  exact isHermitian_charpoly_splits hS

private lemma eq_zero_of_mulVec_tridiagonal_eq_smul {n : ℕ} (hn : 0 < n)
    {a b c : ℕ → ℝ} (hc : ∀ i, i + 1 < n → c i ≠ 0) (μ : ℝ) {v : Fin n → ℝ}
    (hv : Matrix.tridiagonalMatrix a b c n *ᵥ v = μ • v) (hv0 : v ⟨0, hn⟩ = 0) :
    v = 0 := by
  have hcoord : ∀ k : ℕ, ∀ hk : k < n, v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases k with _ | m
      · exact hv0
      · let i₀ : Fin n := ⟨m, by omega⟩
        let j₀ : Fin n := ⟨m + 1, hk⟩
        have hrow := congr_fun hv i₀
        rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          ih m (Nat.lt_succ_self m) (by omega), mul_zero] at hrow
        have hsum :
            (∑ j : Fin n, Matrix.tridiagonalMatrix a b c n i₀ j * v j) =
              c m * v j₀ := by
          rw [Finset.sum_eq_single j₀]
          · rw [Matrix.tridiagonalMatrix_apply]
            have h1 : (i₀ : ℕ) ≠ (j₀ : ℕ) := by dsimp [i₀, j₀]; omega
            have h2 : (i₀ : ℕ) + 1 = (j₀ : ℕ) := by dsimp [i₀, j₀]
            simp only [h1, ↓reduceIte, h2]
            rfl
          · intro j _ hne
            have hjne : (j : ℕ) ≠ m + 1 := fun h ↦ hne (Fin.ext h)
            rcases Nat.lt_or_gt_of_ne hjne with hlt | hgt
            · rw [show v j = 0 from ih j.1 (by omega) j.isLt, mul_zero]
            · rw [Matrix.tridiagonalMatrix_apply]
              have h1 : (i₀ : ℕ) ≠ (j : ℕ) := by dsimp [i₀]; omega
              have h2 : (i₀ : ℕ) + 1 ≠ (j : ℕ) := by dsimp [i₀]; omega
              have h3 : (i₀ : ℕ) ≠ (j : ℕ) + 1 := by dsimp [i₀]; omega
              simp [h1, h2, h3]
          · intro hj; exact absurd (Finset.mem_univ j₀) hj
        rw [hsum] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hc m hk)
  ext i
  exact hcoord i.1 i.isLt

/-- Any `μ`-eigenspace of a tridiagonal matrix with nonzero superdiagonal entries `c i` has
dimension at most `1`. -/
theorem finrank_ker_sub_smul_tridiagonal_le_one {a b c : ℕ → ℝ} {n : ℕ}
    (hc : ∀ i, i + 1 < n → c i ≠ 0) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker ((Matrix.tridiagonalMatrix a b c n - μ • 1).toLin')) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Submodule.finrank_le _).trans (by simp)
  · let ev0 : LinearMap.ker ((Matrix.tridiagonalMatrix a b c n - μ • 1).toLin') →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v.1 ⟨0, hn⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective ev0 := by
      rw [injective_iff_map_eq_zero]
      intro ⟨v, hv⟩ hv0
      ext i
      have hmv : Matrix.tridiagonalMatrix a b c n *ᵥ v = μ • v := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
        exact hv
      exact congr_fun (eq_zero_of_mulVec_tridiagonal_eq_smul hn hc μ hmv hv0) i
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_self ℝ)

/-- Any `μ`-eigenspace of `(Matrix.tridiagonalMatrix a b c n).toLin'` has dimension at most `1`
when all superdiagonal entries `c i` (`i + 1 < n`) are nonzero. -/
theorem finrank_eigenspace_tridiagonal_le_one {a b c : ℕ → ℝ} {n : ℕ}
    (hc : ∀ i, i + 1 < n → c i ≠ 0) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (Matrix.tridiagonalMatrix a b c n)) μ) ≤
      1 := by
  have hker : Module.End.eigenspace (Matrix.toLin' (Matrix.tridiagonalMatrix a b c n)) μ =
      LinearMap.ker ((Matrix.tridiagonalMatrix a b c n - μ • 1).toLin') := by
    ext v
    simp [LinearMap.mem_ker, Matrix.toLin'_apply, sub_eq_zero]
  rw [hker]
  exact finrank_ker_sub_smul_tridiagonal_le_one hc μ

private lemma separable_charpoly_tridiagonal {a b c : ℕ → ℝ} {n : ℕ}
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    Separable (Matrix.tridiagonalMatrix a b c n).charpoly := by
  set T := Matrix.tridiagonalMatrix a b c n
  have hc : ∀ i, i + 1 < n → c i ≠ 0 := fun i hi ↦ right_ne_zero_of_mul (hac i hi).ne'
  have hdiag : T.IsDiagonalizable := tridiagonalMatrix_isDiagonalizable hac
  have hsp : T.charpoly.Splits := tridiagonalMatrix_charpoly_splits (b := b) hac
  have hss : Module.End.IsFinitelySemisimple (Matrix.toLin' T) :=
    (Module.End.IsDiagonalizable.isSemisimple
      (Matrix.IsDiagonalizable.isDiagonalizable_toLin' hdiag)).isFinitelySemisimple
  refine (Polynomial.nodup_roots_iff_of_splits T.charpoly_monic.ne_zero hsp).mp ?_
  rw [Multiset.nodup_iff_count_le_one]
  intro μ
  rw [Polynomial.count_roots, ← Matrix.charpoly_toLin', hss.rootMultiplicity_charpoly μ]
  exact finrank_eigenspace_tridiagonal_le_one hc μ

/-- The characteristic polynomial of a real tridiagonal matrix with `0 < a i * c i` (`i + 1 < n`)
is squarefree. -/
theorem squarefree_charpoly_tridiagonal {a b c : ℕ → ℝ} {n : ℕ}
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    Squarefree (Matrix.tridiagonalMatrix a b c n).charpoly :=
  (separable_charpoly_tridiagonal hac).squarefree

/-- The roots of the characteristic polynomial of a real tridiagonal matrix with `0 < a i * c i`
(`i + 1 < n`) are pairwise distinct (`Nodup`). -/
theorem nodup_roots_charpoly_tridiagonal {a b c : ℕ → ℝ} {n : ℕ}
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    (Matrix.tridiagonalMatrix a b c n).charpoly.roots.Nodup :=
  Polynomial.nodup_roots (separable_charpoly_tridiagonal hac)

/-- The characteristic polynomial of an `n × n` real tridiagonal matrix with `0 < a i * c i`
(`i + 1 < n`) has exactly `n` roots in `ℝ`. -/
theorem card_roots_charpoly_tridiagonal {a b c : ℕ → ℝ} {n : ℕ}
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    (Matrix.tridiagonalMatrix a b c n).charpoly.roots.card = n := by
  rw [(tridiagonalMatrix_charpoly_splits (b := b) hac).natDegree_eq_card_roots.symm,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end TridiagonalSymmetrization

/-! ### 3. Legendre three-term recurrences and `A2Mat`, `A3Mat` characteristic polynomials -/

section LegendreRecurrenceAndMatrices

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous fun t : ℝ ↦ p.eval t :=
  p.differentiable.continuous

private lemma degree_lt_nat_of_natDegree_lt {p : ℝ[X]} {n : ℕ} (h : p = 0 ∨ p.natDegree < n) :
    p.degree < (n : WithBot ℕ) := by
  rcases h with rfl | h
  · simp
  · by_cases hp0 : p = 0
    · simp [hp0]
    · rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]

private lemma leadingCoeff_legendre_succ (n : ℕ) :
    ((n : ℝ) + 1) * (Polynomial.legendre (n + 1)).leadingCoeff =
      (2 * (n : ℝ) + 1) * (Polynomial.legendre n).leadingCoeff := by
  cases n with
  | zero => simp
  | succ m =>
    have hd := congr_arg (fun p : ℝ[X] ↦ p.coeff (m + 1))
      (derivative_legendre_succ_two_sub m)
    have hdeg_m : (Polynomial.derivative (Polynomial.legendre m)).natDegree < m + 1 :=
      (Polynomial.natDegree_derivative_le _).trans_lt (by rw [Polynomial.natDegree_legendre]; omega)
    have h0 : (Polynomial.derivative (Polynomial.legendre m)).coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_m
    have hl1 : (Polynomial.legendre (m + 2)).coeff (m + 2) =
        (Polynomial.legendre (m + 2)).leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre]
    have hl2 : (Polynomial.legendre (m + 1)).coeff (m + 1) =
        (Polynomial.legendre (m + 1)).leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_C_mul, h0,
      sub_zero, hl1, hl2] at hd
    push_cast at hd ⊢
    linear_combination hd

private lemma leadingCoeff_legendre_pos (n : ℕ) : 0 < (Polynomial.legendre n).leadingCoeff := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := leadingCoeff_legendre_succ n
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    nlinarith

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ t : ℝ, f (-t) = -f t) :
    ∫ t in (-1 : ℝ)..1, f t = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg] at hcomp
  have hneg : ∫ t in (-1 : ℝ)..1, f (-t) = -(∫ t in (-1 : ℝ)..1, f t) := by
    simp_rw [hf, intervalIntegral.integral_neg]
  linarith

private lemma integral_sum_C_mul_legendre {m k : ℕ} (d : ℕ → ℝ) :
    ∫ t in (-1 : ℝ)..1, (∑ j ∈ Finset.range m, C (d j) * Polynomial.legendre j).eval t *
        (Polynomial.legendre k).eval t =
      if k < m then d k * (2 / (2 * (k : ℝ) + 1)) else 0 := by
  have hfun : (fun t : ℝ ↦ (∑ j ∈ Finset.range m, C (d j) * Polynomial.legendre j).eval t *
        (Polynomial.legendre k).eval t) =
      fun t ↦ ∑ j ∈ Finset.range m, d j * ((Polynomial.legendre j).eval t *
        (Polynomial.legendre k).eval t) := by
    ext t
    change (Polynomial.evalRingHom t) (∑ j ∈ Finset.range m, C (d j) * Polynomial.legendre j) *
        (Polynomial.legendre k).eval t = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_assoc]
  rw [hfun, intervalIntegral.integral_finsetSum (f := fun j t ↦
      d j * ((Polynomial.legendre j).eval t * (Polynomial.legendre k).eval t)) fun j _ ↦
    (Continuous.mul continuous_const ((continuous_poly_eval _).mul
      (continuous_poly_eval _))).intervalIntegrable (-1) 1]
  simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
  split_ifs with hkm
  · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by rw [ite_eq_right hjk, mul_zero])
      (fun hk ↦ absurd (Finset.mem_range.mpr hkm) hk), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj
      rw [ite_eq_right (by omega), mul_zero]

/-- **Bonnet's three-term recurrence** for classical real Legendre polynomials:
`(n + 2) P_{n+2} = (2n + 3) X P_{n+1} - (n + 1) P_n`. -/
theorem legendre_three_term (n : ℕ) :
    ((n : ℝ) + 2) • Polynomial.legendre (n + 2) =
      C (2 * (n : ℝ) + 3) * X * Polynomial.legendre (n + 1) -
        C ((n : ℝ) + 1) * Polynomial.legendre n := by
  let Q : ℝ[X] :=
    C ((n : ℝ) + 2) * Polynomial.legendre (n + 2) -
      C (2 * (n : ℝ) + 3) * X * Polynomial.legendre (n + 1) +
        C ((n : ℝ) + 1) * Polynomial.legendre n
  have hQ_deg_le : Q.natDegree ≤ n + 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · rw [mul_assoc]
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_mul_le).trans (by simp; omega))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hQ_coeff : Q.coeff (n + 2) = 0 := by
    have h1 : (Polynomial.legendre (n + 2)).coeff (n + 2) =
        (Polynomial.legendre (n + 2)).leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre]
    have h2 : (X * Polynomial.legendre (n + 1)).coeff (n + 2) =
        (Polynomial.legendre (n + 1)).leadingCoeff := by
      rw [Polynomial.coeff_X_mul, Polynomial.leadingCoeff, Polynomial.natDegree_legendre]
    have h3 : (Polynomial.legendre n).coeff (n + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_legendre]; omega)
    dsimp [Q]
    simp only [mul_assoc, Polynomial.coeff_C_mul, h1, h2, h3, mul_zero, add_zero]
    have hl := leadingCoeff_legendre_succ (n + 1)
    push_cast at hl
    linear_combination hl
  have hQ_deg : Q.degree < ((n + 2 : ℕ) : WithBot ℕ) := by
    refine degree_lt_nat_of_natDegree_lt ?_
    by_cases hQ0 : Q = 0
    · exact Or.inl hQ0
    · refine Or.inr (lt_of_le_of_ne hQ_deg_le fun heq ↦ ?_)
      have hlc : Q.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hQ_coeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ0 hlc
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre hQ_deg
  have hc_zero : ∀ k < n + 2, c k = 0 := fun k hk ↦ by
    have hLHS : ∫ t in (-1 : ℝ)..1, Q.eval t * (Polynomial.legendre k).eval t =
        c k * (2 / (2 * (k : ℝ) + 1)) := by
      rw [hc, integral_sum_C_mul_legendre, ite_eq_left hk]
    have hRHS_eq :
        (fun t : ℝ ↦ Q.eval t * (Polynomial.legendre k).eval t) =
          fun t ↦ ((n : ℝ) + 2) * ((Polynomial.legendre (n + 2)).eval t *
            (Polynomial.legendre k).eval t) -
            (2 * (n : ℝ) + 3) * (t * (Polynomial.legendre (n + 1)).eval t *
              (Polynomial.legendre k).eval t) +
            ((n : ℝ) + 1) * ((Polynomial.legendre n).eval t * (Polynomial.legendre k).eval t) := by
      ext t
      dsimp [Q]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ((n : ℝ) + 2) *
        ((Polynomial.legendre (n + 2)).eval t * (Polynomial.legendre k).eval t))
        MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul ((continuous_poly_eval _).mul
        (continuous_poly_eval _))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (2 * (n : ℝ) + 3) *
        (t * (Polynomial.legendre (n + 1)).eval t * (Polynomial.legendre k).eval t))
        MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul ((continuous_id.mul (continuous_poly_eval _)).mul
        (continuous_poly_eval _))).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun t : ℝ ↦ ((n : ℝ) + 1) *
        ((Polynomial.legendre n).eval t * (Polynomial.legendre k).eval t))
        MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul ((continuous_poly_eval _).mul
        (continuous_poly_eval _))).intervalIntegrable _ _
    have hQ_int : ∫ t in (-1 : ℝ)..1, Q.eval t * (Polynomial.legendre k).eval t =
        ((n : ℝ) + 2) * (∫ t in (-1 : ℝ)..1,
          (Polynomial.legendre (n + 2)).eval t * (Polynomial.legendre k).eval t) -
        (2 * (n : ℝ) + 3) * (∫ t in (-1 : ℝ)..1,
          t * (Polynomial.legendre (n + 1)).eval t * (Polynomial.legendre k).eval t) +
        ((n : ℝ) + 1) * (∫ t in (-1 : ℝ)..1,
          (Polynomial.legendre n).eval t * (Polynomial.legendre k).eval t) := by
      rw [hRHS_eq, intervalIntegral.integral_add (hint1.sub hint2) hint3,
        intervalIntegral.integral_sub hint1 hint2]
      simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_legendre_mul_legendre (n + 2) k, ite_eq_right (by omega),
      mul_zero, zero_sub] at hQ_int
    have hI : ∫ t in (-1 : ℝ)..1, Q.eval t * (Polynomial.legendre k).eval t = 0 := by
      rcases Nat.lt_trichotomy k n with hkn | rfl | hnk
      · have hXp : (X * Polynomial.legendre k).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
          degree_lt_nat_of_natDegree_lt
            (Or.inr ((Polynomial.natDegree_mul_le).trans_lt (by simp; omega)))
        obtain ⟨d, hd⟩ := exists_eq_sum_legendre hXp
        have hmid : ∫ t in (-1 : ℝ)..1,
            t * (Polynomial.legendre (n + 1)).eval t * (Polynomial.legendre k).eval t = 0 := by
          have hrew : (fun t : ℝ ↦ t * (Polynomial.legendre (n + 1)).eval t *
              (Polynomial.legendre k).eval t) = fun t ↦
                (X * Polynomial.legendre k).eval t * (Polynomial.legendre (n + 1)).eval t := by
            ext t; simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring
          rw [hrew, hd, integral_sum_C_mul_legendre, ite_eq_right (by omega)]
        rw [hQ_int, hmid, mul_zero, neg_zero, integral_legendre_mul_legendre,
          ite_eq_right (by omega), mul_zero, add_zero]
      · let R : ℝ[X] := X * Polynomial.legendre k -
          C (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * Polynomial.legendre (k + 1)
        have hR_deg : R.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
          refine degree_lt_nat_of_natDegree_lt ?_
          by_cases hR0 : R = 0
          · exact Or.inl hR0
          · refine Or.inr (lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans (max_le
              ((Polynomial.natDegree_mul_le).trans (by simp; omega))
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) fun heq ↦ ?_)
            have hR_coeff : R.coeff (k + 1) = 0 := by
              dsimp [R]
              simp only [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
                show (Polynomial.legendre k).coeff k = (Polynomial.legendre k).leadingCoeff by
                  rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre],
                show (Polynomial.legendre (k + 1)).coeff (k + 1) =
                    (Polynomial.legendre (k + 1)).leadingCoeff by
                  rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre]]
              have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
              have hl := leadingCoeff_legendre_succ k
              field_simp [hne]; linear_combination -hl
            exact Polynomial.leadingCoeff_ne_zero.mpr hR0
              (by rw [Polynomial.leadingCoeff, heq, hR_coeff])
        obtain ⟨d, hd⟩ := exists_eq_sum_legendre hR_deg
        have hR_int : ∫ t in (-1 : ℝ)..1,
            R.eval t * (Polynomial.legendre (k + 1)).eval t = 0 := by
          rw [hd, integral_sum_C_mul_legendre, ite_eq_right (by omega)]
        have hmid : ∫ t in (-1 : ℝ)..1,
            t * (Polynomial.legendre (k + 1)).eval t * (Polynomial.legendre k).eval t =
              (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * (2 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) := by
          have hrew : (fun t : ℝ ↦ R.eval t * (Polynomial.legendre (k + 1)).eval t) =
              fun t ↦ t * (Polynomial.legendre (k + 1)).eval t * (Polynomial.legendre k).eval t -
                (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) *
                  ((Polynomial.legendre (k + 1)).eval t *
                    (Polynomial.legendre (k + 1)).eval t) := by
            ext t; dsimp [R]
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C]; ring
          have ha : IntervalIntegrable (fun t : ℝ ↦
              t * (Polynomial.legendre (k + 1)).eval t * (Polynomial.legendre k).eval t)
              MeasureTheory.volume (-1) 1 :=
            ((continuous_id.mul (continuous_poly_eval _)).mul
              (continuous_poly_eval _)).intervalIntegrable _ _
          have hb : IntervalIntegrable (fun t : ℝ ↦ (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) *
              ((Polynomial.legendre (k + 1)).eval t * (Polynomial.legendre (k + 1)).eval t))
              MeasureTheory.volume (-1) 1 :=
            (continuous_const.mul ((continuous_poly_eval _).mul
              (continuous_poly_eval _))).intervalIntegrable _ _
          rw [hrew, intervalIntegral.integral_sub ha hb, intervalIntegral.integral_const_mul,
            integral_legendre_mul_legendre, ite_eq_left rfl] at hR_int
          linarith
        rw [hQ_int, hmid, integral_legendre_mul_legendre, ite_eq_left rfl]
        have h1 : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 := by push_cast; ring
        have h2 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
        have h3 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        rw [h1]; field_simp [h2, h3]; ring
      · have hk_eq : k = n + 1 := by omega
        subst hk_eq
        have hodd : ∫ t in (-1 : ℝ)..1,
            t * (Polynomial.legendre (n + 1)).eval t * (Polynomial.legendre (n + 1)).eval t = 0 :=
          integral_odd_eq_zero fun t ↦ by
            rw [Polynomial.legendre_eval_neg]
            have hsq : ((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 1)) = 1 := by
              rw [← mul_pow]; norm_num
            linear_combination -t * ((Polynomial.legendre (n + 1)).eval t) ^ 2 * hsq
        rw [hQ_int, hodd, mul_zero, neg_zero, integral_legendre_mul_legendre,
          ite_eq_right (by omega), mul_zero, add_zero]
    rw [hLHS] at hI
    exact (mul_eq_zero.mp hI).resolve_right (by positivity)
  have hQ_zero : Q = 0 := by
    rw [hc]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [hc_zero k (Finset.mem_range.mp hk), map_zero, zero_mul]
  rw [Polynomial.smul_eq_C_mul]
  dsimp [Q] at hQ_zero
  linear_combination hQ_zero

/-- Three-term recurrence for the first derivatives of classical Legendre polynomials:
`(n + 1) P_{n+2}' = (2n + 3) X P_{n+1}' - (n + 2) P_n'`. -/
theorem derivative_legendre_three_term (n : ℕ) :
    ((n : ℝ) + 1) • Polynomial.derivative (Polynomial.legendre (n + 2)) =
      C (2 * (n : ℝ) + 3) * X * Polynomial.derivative (Polynomial.legendre (n + 1)) -
        C ((n : ℝ) + 2) * Polynomial.derivative (Polynomial.legendre n) := by
  have hd := congr_arg Polynomial.derivative (legendre_three_term n)
  rw [Polynomial.derivative_smul, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X, mul_one, Polynomial.derivative_C_mul, Polynomial.smul_eq_C_mul] at hd
  have hsub := derivative_legendre_succ_two_sub n
  have hC : C ((n : ℝ) + 2) = C ((n : ℝ) + 1) + 1 := by
    rw [← map_one C, ← C_add]
    congr 1
    ring
  rw [hC] at hd ⊢
  rw [Polynomial.smul_eq_C_mul]
  linear_combination hd - hsub

private lemma natDegree_derivative_legendre_succ (n : ℕ) :
    (Polynomial.derivative (Polynomial.legendre (n + 1))).natDegree = n := by
  rw [Polynomial.natDegree_derivative, Polynomial.natDegree_legendre, Nat.add_sub_cancel]

private lemma leadingCoeff_derivative_legendre_succ (n : ℕ) :
    ((n : ℝ) + 1) * (Polynomial.derivative (Polynomial.legendre (n + 2))).leadingCoeff =
      (2 * (n : ℝ) + 3) * (Polynomial.derivative (Polynomial.legendre (n + 1))).leadingCoeff := by
  have hc := congr_arg (fun p : ℝ[X] ↦ p.coeff (n + 1)) (derivative_legendre_three_term n)
  have hdeg0 : (Polynomial.derivative (Polynomial.legendre n)).natDegree < n + 1 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [natDegree_derivative_legendre_succ]
      omega
  have h0 : (Polynomial.derivative (Polynomial.legendre n)).coeff (n + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hdeg0
  have hl1 : (X * Polynomial.derivative (Polynomial.legendre (n + 1))).coeff (n + 1) =
      (Polynomial.derivative (Polynomial.legendre (n + 1))).leadingCoeff := by
    rw [Polynomial.coeff_X_mul, Polynomial.leadingCoeff, natDegree_derivative_legendre_succ]
  have hl2 : (Polynomial.derivative (Polynomial.legendre (n + 2))).coeff (n + 1) =
      (Polynomial.derivative (Polynomial.legendre (n + 2))).leadingCoeff := by
    rw [Polynomial.leadingCoeff, natDegree_derivative_legendre_succ]
  rw [Polynomial.smul_eq_C_mul] at hc
  simp only [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, h0, hl1, hl2,
    mul_zero, sub_zero] at hc
  exact hc

private lemma leadingCoeff_derivative_legendre_pos (n : ℕ) :
    0 < (Polynomial.derivative (Polynomial.legendre (n + 1))).leadingCoeff := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := leadingCoeff_derivative_legendre_succ n
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
    nlinarith

/-- The `N × N` tridiagonal submatrix `A₂` of the `(N, N)` HASWME characteristic polynomial:
diagonal `0`, subdiagonal `((j + 1) / (2j + 3)) α₁`, superdiagonal `((j + 3) / (2j + 5)) α₁`. -/
def A2Mat (N : ℕ) (α₁ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.tridiagonalMatrix
    (fun j ↦ ((j : ℝ) + 1) / (2 * (j : ℝ) + 3) * α₁)
    (fun _ ↦ 0)
    (fun j ↦ ((j : ℝ) + 3) / (2 * (j : ℝ) + 5) * α₁) N

/-- Definitional unfolding of `A2Mat`. -/
theorem A2Mat_def (N : ℕ) (α₁ : ℝ) :
    A2Mat N α₁ =
      Matrix.tridiagonalMatrix
        (fun j ↦ ((j : ℝ) + 1) / (2 * (j : ℝ) + 3) * α₁)
        (fun _ ↦ 0)
        (fun j ↦ ((j : ℝ) + 3) / (2 * (j : ℝ) + 5) * α₁) N := rfl

/-- Entrywise evaluation of `A2Mat`. -/
@[simp, grind =]
theorem A2Mat_apply (N : ℕ) (α₁ : ℝ) (i j : Fin N) :
    A2Mat N α₁ i j =
      if (i : ℕ) = j then 0
      else if (i : ℕ) + 1 = j then ((i : ℝ) + 3) / (2 * (i : ℝ) + 5) * α₁
      else if (i : ℕ) = (j : ℕ) + 1 then ((j : ℝ) + 1) / (2 * (j : ℝ) + 3) * α₁
      else 0 := rfl

/-- Scaling identity `A2Mat N α₁ = α₁ • A2Mat N 1`. -/
theorem A2Mat_eq_smul (N : ℕ) (α₁ : ℝ) : A2Mat N α₁ = α₁ • A2Mat N 1 := by
  ext i j
  rw [Matrix.smul_apply, A2Mat_apply, A2Mat_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The `(N + 1) × (N + 1)` tridiagonal matrix with diagonal `v_{r,m}`, subdiagonal
`((j + 1) / (2j + 1)) α₁`, and superdiagonal `((j + 1) / (2j + 3)) α₁`; `A3Mat N 0 α₁` is the
zero-diagonal submatrix `A₃` and `A3Mat N vrm α₁` is the shifted block `C^{(N,N)}`. -/
def A3Mat (N : ℕ) (vrm α₁ : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.tridiagonalMatrix
    (fun j ↦ ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * α₁)
    (fun _ ↦ vrm)
    (fun j ↦ ((j : ℝ) + 1) / (2 * (j : ℝ) + 3) * α₁) (N + 1)

/-- Definitional unfolding of `A3Mat`. -/
theorem A3Mat_def (N : ℕ) (vrm α₁ : ℝ) :
    A3Mat N vrm α₁ =
      Matrix.tridiagonalMatrix
        (fun j ↦ ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * α₁)
        (fun _ ↦ vrm)
        (fun j ↦ ((j : ℝ) + 1) / (2 * (j : ℝ) + 3) * α₁) (N + 1) := rfl

/-- Entrywise evaluation of `A3Mat`. -/
@[simp, grind =]
theorem A3Mat_apply (N : ℕ) (vrm α₁ : ℝ) (i j : Fin (N + 1)) :
    A3Mat N vrm α₁ i j =
      if (i : ℕ) = j then vrm
      else if (i : ℕ) + 1 = j then ((i : ℝ) + 1) / (2 * (i : ℝ) + 3) * α₁
      else if (i : ℕ) = (j : ℕ) + 1 then ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * α₁
      else 0 := rfl

/-- Affine-scaling decomposition `A3Mat N vrm α₁ = vrm • 1 + α₁ • A3Mat N 0 1`. -/
theorem A3Mat_eq_add_smul (N : ℕ) (vrm α₁ : ℝ) :
    A3Mat N vrm α₁ = vrm • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + α₁ • A3Mat N 0 1 := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, A3Mat_apply, A3Mat_apply,
    Matrix.one_apply]
  by_cases hij : (i : ℕ) = j
  · have heq : i = j := Fin.ext hij
    simp [heq]
  · have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    simp only [hij, ↓reduceIte, hne, smul_eq_mul]
    split_ifs <;> ring

private lemma charmatrix_tridiagonalMatrix (a b c : ℕ → ℝ) (n : ℕ) :
    Matrix.charmatrix (Matrix.tridiagonalMatrix a b c n) =
      Matrix.tridiagonalMatrix (fun j ↦ -C (a j)) (fun i ↦ X - C (b i)) (fun i ↦ -C (c i)) n := by
  ext i j
  rw [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.tridiagonalMatrix_apply, Matrix.tridiagonalMatrix_apply]
  by_cases hij : (i : ℕ) = j
  · have heq : i = j := Fin.ext hij
    simp [heq]
  · have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    simp only [hij, ↓reduceIte, Matrix.diagonal_apply_ne _ hne, zero_sub]
    split_ifs <;> simp

private lemma charpoly_tridiagonalMatrix_eq_of_threeTerm {a b c : ℕ → ℝ} {u : ℕ → ℝ[X]}
    {n : ℕ} (h0 : u 0 = 1) (h1 : 1 ≤ n → u 1 = X - C (b 0))
    (hrec : ∀ k, k + 2 ≤ n →
      u (k + 2) = (X - C (b (k + 1))) * u (k + 1) - C (a k * c k) * u k) :
    (Matrix.tridiagonalMatrix a b c n).charpoly = u n := by
  rw [Matrix.charpoly, charmatrix_tridiagonalMatrix]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm h0 h1 fun k hk ↦ ?_
  rw [hrec k hk]
  simp only [neg_mul_neg, map_mul]

private lemma charpoly_tridiagonal_of_threeTerm_poly {P : ℕ → ℝ[X]} {a c α β γ : ℕ → ℝ}
    (hP0 : P 0 = 1) (hP1 : P 1 = C (P 1).leadingCoeff * X)
    (h3t : ∀ k, C (α k) * P (k + 2) = C (β k) * X * P (k + 1) - C (γ k) * P k)
    (hL : ∀ k, (P k).leadingCoeff ≠ 0) (hα : ∀ k, α k ≠ 0)
    (h1 : ∀ k, (α k)⁻¹ * (P (k + 2)).leadingCoeff⁻¹ * β k = (P (k + 1)).leadingCoeff⁻¹)
    (h2 : ∀ k, (α k)⁻¹ * (P (k + 2)).leadingCoeff⁻¹ * γ k =
      a k * c k * (P k).leadingCoeff⁻¹)
    (n : ℕ) :
    (Matrix.tridiagonalMatrix a (fun _ ↦ 0) c n).charpoly =
      C ((P n).leadingCoeff⁻¹) * P n := by
  let u : ℕ → ℝ[X] := fun k ↦ C ((P k).leadingCoeff⁻¹) * P k
  refine charpoly_tridiagonalMatrix_eq_of_threeTerm (u := u) ?_ ?_ fun k _ ↦ ?_
  · simp [u, hP0]
  · intro _
    dsimp [u]
    conv_lhs => arg 2; rw [hP1]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hL 1), C_1, one_mul, map_zero, sub_zero]
  · dsimp [u]
    have hm := congr_arg (fun q ↦ C ((α k)⁻¹ * (P (k + 2)).leadingCoeff⁻¹) * q) (h3t k)
    have hL_eq : C ((α k)⁻¹ * (P (k + 2)).leadingCoeff⁻¹) * (C (α k) * P (k + 2)) =
        C ((P (k + 2)).leadingCoeff⁻¹) * P (k + 2) := by
      rw [← mul_assoc, ← C_mul]
      have hs : (α k)⁻¹ * (P (k + 2)).leadingCoeff⁻¹ * α k = (P (k + 2)).leadingCoeff⁻¹ := by
        field_simp [hα k]
      rw [hs]
    have hR_eq : C ((α k)⁻¹ * (P (k + 2)).leadingCoeff⁻¹) *
          (C (β k) * X * P (k + 1) - C (γ k) * P k) =
        (X - C 0) * (C ((P (k + 1)).leadingCoeff⁻¹) * P (k + 1)) -
          C (a k * c k) * (C ((P k).leadingCoeff⁻¹) * P k) := by
      have hC1 := congr_arg C (h1 k)
      have hC2 := congr_arg C (h2 k)
      simp only [C_mul] at hC1 hC2
      rw [mul_sub, C_mul, C_mul]
      simp only [map_zero, sub_zero]
      linear_combination (X * P (k + 1)) * hC1 - P k * hC2
    rw [hL_eq, hR_eq] at hm
    exact hm

/-- Exact characteristic polynomial of the normalized matrix `A3Mat N 0 1`:
`(A3Mat N 0 1).charpoly` is the monic normalization of `Polynomial.legendre (N + 1)`. -/
theorem charpoly_A3Mat_unit (N : ℕ) :
    (A3Mat N 0 1).charpoly =
      C ((Polynomial.legendre (N + 1)).leadingCoeff⁻¹) * Polynomial.legendre (N + 1) := by
  rw [A3Mat_def]
  refine charpoly_tridiagonal_of_threeTerm_poly (P := Polynomial.legendre)
    Polynomial.legendre_zero (by simp)
    (fun k ↦ by have h := legendre_three_term k; rwa [Polynomial.smul_eq_C_mul] at h)
    (fun k ↦ (leadingCoeff_legendre_pos k).ne') (fun k ↦ by positivity) ?_ ?_ (N + 1)
  · intro k
    have hl := leadingCoeff_legendre_succ (k + 1)
    push_cast at hl
    field_simp [(leadingCoeff_legendre_pos (k + 1)).ne',
      (leadingCoeff_legendre_pos (k + 2)).ne', (by positivity : (k : ℝ) + 2 ≠ 0)]
    linarith
  · intro k
    have hl1 := leadingCoeff_legendre_succ k
    have hl2 := leadingCoeff_legendre_succ (k + 1)
    push_cast at hl2
    field_simp [(leadingCoeff_legendre_pos k).ne', (leadingCoeff_legendre_pos (k + 2)).ne',
      (by positivity : 2 * (k : ℝ) + 1 ≠ 0), (by positivity : 2 * (k : ℝ) + 3 ≠ 0),
      (by positivity : (k : ℝ) + 2 ≠ 0)]
    nlinarith [hl1, hl2]

/-- Exact characteristic polynomial of the normalized matrix `A2Mat N 1`:
`(A2Mat N 1).charpoly` is the monic normalization of `Polynomial.derivative (legendre (N + 1))`. -/
theorem charpoly_A2Mat_unit (N : ℕ) :
    (A2Mat N 1).charpoly =
      C ((Polynomial.derivative (Polynomial.legendre (N + 1))).leadingCoeff⁻¹) *
        Polynomial.derivative (Polynomial.legendre (N + 1)) := by
  have h3t : ∀ k : ℕ,
      C ((k : ℝ) + 2) * Polynomial.derivative (Polynomial.legendre (k + 3)) =
        C (2 * (k : ℝ) + 5) * X * Polynomial.derivative (Polynomial.legendre (k + 2)) -
          C ((k : ℝ) + 3) * Polynomial.derivative (Polynomial.legendre (k + 1)) := by
    intro k
    have h3 := derivative_legendre_three_term (k + 1)
    rw [Polynomial.smul_eq_C_mul] at h3
    push_cast at h3
    have ha : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    have hb : 2 * ((k : ℝ) + 1) + 3 = 2 * (k : ℝ) + 5 := by ring
    have hc : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
    simpa only [ha, hb, hc, add_assoc] using h3
  rw [A2Mat_def]
  refine charpoly_tridiagonal_of_threeTerm_poly
    (P := fun k ↦ Polynomial.derivative (Polynomial.legendre (k + 1))) (by simp) ?_ h3t
    (fun k ↦ (leadingCoeff_derivative_legendre_pos k).ne') (fun k ↦ by positivity) ?_ ?_ N
  · rw [Polynomial.legendre_two, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_sq, Polynomial.derivative_C, sub_zero]
    have hrew : C (3 / 2 : ℝ) * (C 2 * X) = C (3 : ℝ) * X := by
      rw [← mul_assoc, ← C_mul]; norm_num
    rw [hrew, Polynomial.leadingCoeff_C_mul_X]
  · intro k
    have hl := leadingCoeff_derivative_legendre_succ (k + 1)
    push_cast at hl
    field_simp [(leadingCoeff_derivative_legendre_pos (k + 1)).ne',
      (leadingCoeff_derivative_legendre_pos (k + 2)).ne', (by positivity : (k : ℝ) + 2 ≠ 0)]
    linarith
  · intro k
    have hl1 := leadingCoeff_derivative_legendre_succ k
    have hl2 := leadingCoeff_derivative_legendre_succ (k + 1)
    push_cast at hl2
    field_simp [(leadingCoeff_derivative_legendre_pos k).ne',
      (leadingCoeff_derivative_legendre_pos (k + 2)).ne',
      (by positivity : 2 * (k : ℝ) + 3 ≠ 0), (by positivity : 2 * (k : ℝ) + 5 ≠ 0),
      (by positivity : (k : ℝ) + 2 ≠ 0)]
    nlinarith [hl1, hl2]

private lemma charpoly_smul_of_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (M : Matrix n n K) {α : K} (hα : α ≠ 0) :
    (α • M).charpoly = C (α ^ Fintype.card n) * M.charpoly.comp (C α⁻¹ * X) := by
  let q : K[X] := C α⁻¹ * X
  have hmat : Matrix.charmatrix (α • M) =
      C α • ((Matrix.charmatrix M).map (Polynomial.compRingHom q)) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_compRingHom_apply, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      dsimp [q]
      rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul, ← C_mul]
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij,
        Matrix.smul_apply, smul_eq_mul, Polynomial.coe_compRingHom_apply, Polynomial.neg_comp,
        Polynomial.C_comp, mul_neg, ← C_mul]
  rw [Matrix.charpoly, hmat, Matrix.det_smul, ← map_pow (C : K →+* K[X]),
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, Polynomial.coe_compRingHom_apply]
  rfl

private lemma charpoly_add_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (vrm : R) :
    (vrm • (1 : Matrix n n R) + M).charpoly = M.charpoly.comp (X - C vrm) := by
  have heq : vrm • (1 : Matrix n n R) + M = M - Matrix.scalar n (-vrm) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  rw [heq, Matrix.charpoly_sub_scalar, C_neg, ← sub_eq_add_neg]

/-- General characteristic polynomial formula for `A3Mat N vrm α₁` when `α₁ ≠ 0`. -/
theorem charpoly_A3Mat (N : ℕ) (vrm : ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    (A3Mat N vrm α₁).charpoly =
      C (α₁ ^ (N + 1) * (Polynomial.legendre (N + 1)).leadingCoeff⁻¹) *
        (Polynomial.legendre (N + 1)).comp (C α₁⁻¹ * (X - C vrm)) := by
  rw [A3Mat_eq_add_smul, charpoly_add_smul_one, charpoly_smul_of_ne_zero _ hα,
    Fintype.card_fin, charpoly_A3Mat_unit]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.comp_assoc,
    ← mul_assoc, ← C_mul]

/-- Characteristic polynomial of `A3Mat N vrm 0`. -/
theorem charpoly_A3Mat_zero (N : ℕ) (vrm : ℝ) :
    (A3Mat N vrm 0).charpoly = (X - C vrm) ^ (N + 1) := by
  rw [A3Mat_eq_add_smul, zero_smul, add_zero, ← add_zero (vrm • (1 : Matrix _ _ ℝ)),
    charpoly_add_smul_one, Matrix.charpoly_zero, Fintype.card_fin, Polynomial.X_pow_comp]

/-- General characteristic polynomial formula for `A2Mat N α₁` when `α₁ ≠ 0`. -/
theorem charpoly_A2Mat (N : ℕ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    (A2Mat N α₁).charpoly =
      C (α₁ ^ N * (Polynomial.derivative (Polynomial.legendre (N + 1))).leadingCoeff⁻¹) *
        (Polynomial.derivative (Polynomial.legendre (N + 1))).comp (C α₁⁻¹ * X) := by
  rw [A2Mat_eq_smul, charpoly_smul_of_ne_zero _ hα, Fintype.card_fin, charpoly_A2Mat_unit,
    Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← C_mul]

/-- Characteristic polynomial of `A2Mat N 0`. -/
theorem charpoly_A2Mat_zero (N : ℕ) : (A2Mat N 0).charpoly = X ^ N := by
  rw [A2Mat_eq_smul, zero_smul, Matrix.charpoly_zero, Fintype.card_fin]

private lemma splits_of_tridiag_A2Mat (N : ℕ) : (A2Mat N 1).charpoly.Splits := by
  rw [A2Mat_def]
  exact tridiagonalMatrix_charpoly_splits fun i _ ↦ by positivity

private lemma splits_of_tridiag_A3Mat (N : ℕ) : (A3Mat N 0 1).charpoly.Splits := by
  rw [A3Mat_def]
  exact tridiagonalMatrix_charpoly_splits fun i _ ↦ by positivity

private lemma charpoly_add_smul_eq_prod_roots {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hsp : M.charpoly.Splits) (vrm α₁ : ℝ) :
    (vrm • (1 : Matrix n n ℝ) + α₁ • M).charpoly =
      ((M.charpoly.roots.map (fun s ↦ vrm + s * α₁)).map (fun r ↦ X - C r)).prod := by
  have hcard : M.charpoly.roots.card = Fintype.card n := by
    rw [← hsp.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  by_cases hα : α₁ = 0
  · subst hα
    rw [zero_smul, add_zero, ← add_zero (vrm • (1 : Matrix n n ℝ)), charpoly_add_smul_one,
      Matrix.charpoly_zero, Polynomial.X_pow_comp]
    have hmap : (M.charpoly.roots.map (fun s ↦ vrm + s * 0)).map (fun r ↦ X - C r) =
        Multiset.replicate (Fintype.card n) (X - C vrm) := by
      simp [Multiset.map_replicate, hcard]
    rw [hmap, Multiset.prod_replicate]
  · rw [charpoly_add_smul_one, charpoly_smul_of_ne_zero M hα]
    have hM := hsp.eq_prod_roots_of_monic M.charpoly_monic
    conv_lhs => rw [hM]
    have hcomp1 : ((M.charpoly.roots.map (fun s ↦ X - C s)).prod).comp (C α₁⁻¹ * X) =
        ((M.charpoly.roots.map (fun s ↦ C α₁⁻¹ * (X - C (s * α₁)))).prod) := by
      rw [← Polynomial.coe_compRingHom_apply, map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun s _ ↦ ?_
      simp only [Function.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      rw [mul_sub, ← C_mul, show α₁⁻¹ * (s * α₁) = s by field_simp [hα]]
    have hsplit : (M.charpoly.roots.map (fun s ↦ C α₁⁻¹ * (X - C (s * α₁)))).prod =
        C (α₁⁻¹ ^ Fintype.card n) *
          ((M.charpoly.roots.map (fun s ↦ X - C (s * α₁))).prod) := by
      have hrew : M.charpoly.roots.map (fun s ↦ C α₁⁻¹ * (X - C (s * α₁))) =
          (M.charpoly.roots.map (fun s ↦ X - C (s * α₁))).map (fun p : ℝ[X] ↦ C α₁⁻¹ * p) := by
        rw [Multiset.map_map]; rfl
      rw [hrew, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.card_map, hcard, ← map_pow C, Multiset.map_id']
    rw [hcomp1, hsplit, ← mul_assoc, ← C_mul, ← mul_pow, mul_inv_cancel₀ hα, one_pow, C_1,
      one_mul, ← Polynomial.coe_compRingHom_apply, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    rw [C_add, C_mul]; ring

/-- The roots of `Polynomial.legendre (N + 1)` coincide with the characteristic polynomial roots
of `A3Mat N 0 1`. -/
theorem roots_legendre_eq_charpoly_A3Mat_unit (N : ℕ) :
    (Polynomial.legendre (N + 1)).roots = (A3Mat N 0 1).charpoly.roots := by
  rw [charpoly_A3Mat_unit, Polynomial.roots_C_mul _ (inv_ne_zero (leadingCoeff_legendre_pos _).ne')]

/-- The roots of `Polynomial.derivative (Polynomial.legendre (N + 1))` coincide with the
characteristic polynomial roots of `A2Mat N 1`. -/
theorem roots_derivative_legendre_eq_charpoly_A2Mat_unit (N : ℕ) :
    (Polynomial.derivative (Polynomial.legendre (N + 1))).roots = (A2Mat N 1).charpoly.roots := by
  rw [charpoly_A2Mat_unit,
    Polynomial.roots_C_mul _ (inv_ne_zero (leadingCoeff_derivative_legendre_pos _).ne')]

/-- Product-over-roots form of `(A3Mat N vrm α₁).charpoly` valid for all `vrm α₁ : ℝ`. -/
theorem charpoly_A3Mat_eq_prod_roots (N : ℕ) (vrm α₁ : ℝ) :
    (A3Mat N vrm α₁).charpoly =
      ((Polynomial.legendre (N + 1)).roots.map (fun s ↦ X - C (vrm + s * α₁))).prod := by
  rw [A3Mat_eq_add_smul, charpoly_add_smul_eq_prod_roots (splits_of_tridiag_A3Mat N),
    roots_legendre_eq_charpoly_A3Mat_unit, Multiset.map_map]; rfl

/-- Product-over-roots form of `(A2Mat N α₁).charpoly` valid for all `α₁ : ℝ`. -/
theorem charpoly_A2Mat_eq_prod_roots (N : ℕ) (α₁ : ℝ) :
    (A2Mat N α₁).charpoly =
      ((Polynomial.derivative (Polynomial.legendre (N + 1))).roots.map
        (fun b ↦ X - C (b * α₁))).prod := by
  have heq : A2Mat N α₁ = (0 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + α₁ • A2Mat N 1 := by
    rw [zero_smul, zero_add, A2Mat_eq_smul]
  rw [heq, charpoly_add_smul_eq_prod_roots (splits_of_tridiag_A2Mat N),
    roots_derivative_legendre_eq_charpoly_A2Mat_unit, Multiset.map_map]
  simp only [Function.comp_apply, zero_add]

/-- The characteristic polynomial roots of `A3Mat N vrm α₁` are `vrm + s * α₁` for `s` ranging
over the roots of `Polynomial.legendre (N + 1)`. -/
theorem roots_charpoly_A3Mat (N : ℕ) (vrm α₁ : ℝ) :
    (A3Mat N vrm α₁).charpoly.roots =
      (Polynomial.legendre (N + 1)).roots.map (fun s ↦ vrm + s * α₁) := by
  have hrew : (Polynomial.legendre (N + 1)).roots.map (fun s ↦ X - C (vrm + s * α₁)) =
      ((Polynomial.legendre (N + 1)).roots.map (fun s ↦ vrm + s * α₁)).map
        (fun r ↦ X - C r) := by
    rw [Multiset.map_map]; rfl
  rw [charpoly_A3Mat_eq_prod_roots, hrew, Polynomial.roots_multiset_prod_X_sub_C]

/-- The characteristic polynomial roots of `A2Mat N α₁` are `b * α₁` for `b` ranging over the
roots of `Polynomial.derivative (Polynomial.legendre (N + 1))`. -/
theorem roots_charpoly_A2Mat (N : ℕ) (α₁ : ℝ) :
    (A2Mat N α₁).charpoly.roots =
      (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.map (fun b ↦ b * α₁) := by
  have hrew : (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.map
        (fun b ↦ X - C (b * α₁)) =
      ((Polynomial.derivative (Polynomial.legendre (N + 1))).roots.map (fun b ↦ b * α₁)).map
        (fun r ↦ X - C r) := by
    rw [Multiset.map_map]; rfl
  rw [charpoly_A2Mat_eq_prod_roots, hrew, Polynomial.roots_multiset_prod_X_sub_C]

/-- `A2Mat N α₁` is diagonalizable over `ℝ` for every `N : ℕ` and `α₁ : ℝ`. -/
theorem A2Mat_isDiagonalizable (N : ℕ) (α₁ : ℝ) : (A2Mat N α₁).IsDiagonalizable := by
  rw [A2Mat_eq_smul]
  refine Matrix.IsDiagonalizable.smul ?_ α₁
  rw [A2Mat_def]; exact tridiagonalMatrix_isDiagonalizable fun _ _ ↦ by positivity

/-- `A3Mat N vrm α₁` is diagonalizable over `ℝ` for every `N : ℕ` and `vrm α₁ : ℝ`. -/
theorem A3Mat_isDiagonalizable (N : ℕ) (vrm α₁ : ℝ) : (A3Mat N vrm α₁).IsDiagonalizable := by
  rw [A3Mat_eq_add_smul, add_comm (vrm • _)]
  refine Matrix.IsDiagonalizable.add_smul_one (Matrix.IsDiagonalizable.smul ?_ α₁) vrm
  rw [A3Mat_def]; exact tridiagonalMatrix_isDiagonalizable fun _ _ ↦ by positivity

/-- The characteristic polynomial of `A2Mat N α₁` splits over `ℝ` for every `N : ℕ` and `α₁ : ℝ`.
-/
theorem A2Mat_charpoly_splits (N : ℕ) (α₁ : ℝ) : (A2Mat N α₁).charpoly.Splits := by
  rw [charpoly_A2Mat_eq_prod_roots]
  exact Polynomial.Splits.multisetProd fun _ hp ↦ by
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact Polynomial.Splits.X_sub_C _

/-- The characteristic polynomial of `A3Mat N vrm α₁` splits over `ℝ` for every `N : ℕ` and
`vrm α₁ : ℝ`. -/
theorem A3Mat_charpoly_splits (N : ℕ) (vrm α₁ : ℝ) : (A3Mat N vrm α₁).charpoly.Splits := by
  rw [charpoly_A3Mat_eq_prod_roots]
  exact Polynomial.Splits.multisetProd fun _ hp ↦ by
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact Polynomial.Splits.X_sub_C _

/-- `Polynomial.legendre (N + 1)` splits over `ℝ` with `N + 1` pairwise distinct roots. -/
theorem splits_legendre (N : ℕ) : (Polynomial.legendre (N + 1)).Splits := by
  have hsp := splits_of_tridiag_A3Mat N
  rw [charpoly_A3Mat_unit] at hsp
  exact (Polynomial.splits_mul (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_legendre_pos _).ne'))
    (Polynomial.legendre_ne_zero _)).mp hsp |>.2

/-- `Polynomial.legendre (N + 1)` is squarefree and its roots are pairwise distinct with
cardinality `N + 1`. -/
theorem nodup_and_card_roots_legendre (N : ℕ) :
    Squarefree (Polynomial.legendre (N + 1)) ∧
      (Polynomial.legendre (N + 1)).roots.Nodup ∧
      (Polynomial.legendre (N + 1)).roots.card = N + 1 := by
  have hsq : Squarefree (A3Mat N 0 1).charpoly := by
    rw [A3Mat_def]; exact squarefree_charpoly_tridiagonal fun _ _ ↦ by positivity
  rw [charpoly_A3Mat_unit] at hsq
  have hnodup : (A3Mat N 0 1).charpoly.roots.Nodup := by
    rw [A3Mat_def]; exact nodup_roots_charpoly_tridiagonal fun _ _ ↦ by positivity
  have hcard : (A3Mat N 0 1).charpoly.roots.card = N + 1 := by
    rw [A3Mat_def]; exact card_roots_charpoly_tridiagonal fun _ _ ↦ by positivity
  rw [roots_legendre_eq_charpoly_A3Mat_unit]
  exact ⟨Squarefree.of_mul_right hsq, hnodup, hcard⟩

private lemma derivative_legendre_succ_ne_zero (N : ℕ) :
    Polynomial.derivative (Polynomial.legendre (N + 1)) ≠ 0 := by
  intro h0
  have hpos := leadingCoeff_derivative_legendre_pos N
  rw [h0, Polynomial.leadingCoeff_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `Polynomial.derivative (Polynomial.legendre (N + 1))` splits over `ℝ`, is squarefree, and
has `N` pairwise distinct roots. -/
theorem splits_nodup_and_card_roots_derivative_legendre (N : ℕ) :
    (Polynomial.derivative (Polynomial.legendre (N + 1))).Splits ∧
      Squarefree (Polynomial.derivative (Polynomial.legendre (N + 1))) ∧
      (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.Nodup ∧
      (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.card = N := by
  have hsp : (A2Mat N 1).charpoly.Splits := splits_of_tridiag_A2Mat N
  have hsq : Squarefree (A2Mat N 1).charpoly := by
    rw [A2Mat_def]; exact squarefree_charpoly_tridiagonal fun _ _ ↦ by positivity
  rw [charpoly_A2Mat_unit] at hsp hsq
  have hnodup : (A2Mat N 1).charpoly.roots.Nodup := by
    rw [A2Mat_def]; exact nodup_roots_charpoly_tridiagonal fun _ _ ↦ by positivity
  have hcard : (A2Mat N 1).charpoly.roots.card = N := by
    rw [A2Mat_def]; exact card_roots_charpoly_tridiagonal fun _ _ ↦ by positivity
  have hspD : (Polynomial.derivative (Polynomial.legendre (N + 1))).Splits :=
    (Polynomial.splits_mul
      (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_derivative_legendre_pos _).ne'))
      (derivative_legendre_succ_ne_zero N)).mp hsp |>.2
  rw [roots_derivative_legendre_eq_charpoly_A2Mat_unit]
  exact ⟨hspD, Squarefree.of_mul_right hsq, hnodup, hcard⟩

/-- When `α₁ ≠ 0`, `(A2Mat N α₁).charpoly` is squarefree. -/
theorem squarefree_charpoly_A2Mat (N : ℕ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    Squarefree (A2Mat N α₁).charpoly := by
  rw [A2Mat_def]
  exact squarefree_charpoly_tridiagonal fun i _ ↦ by
    have hsq := mul_self_pos.mpr hα
    have hp : (0 : ℝ) < (((i : ℝ) + 1) / (2 * (i : ℝ) + 3)) *
        (((i : ℝ) + 3) / (2 * (i : ℝ) + 5)) := by positivity
    nlinarith

/-- When `α₁ ≠ 0`, `(A3Mat N vrm α₁).charpoly` is squarefree. -/
theorem squarefree_charpoly_A3Mat (N : ℕ) (vrm : ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    Squarefree (A3Mat N vrm α₁).charpoly := by
  rw [A3Mat_def]
  exact squarefree_charpoly_tridiagonal fun i _ ↦ by
    have hsq := mul_self_pos.mpr hα
    have hp : (0 : ℝ) < (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) *
        (((i : ℝ) + 1) / (2 * (i : ℝ) + 3)) := by positivity
    nlinarith

/-- When `α₁ ≠ 0`, the roots of `(A2Mat N α₁).charpoly` are pairwise distinct (`Nodup`). -/
theorem nodup_roots_charpoly_A2Mat (N : ℕ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    (A2Mat N α₁).charpoly.roots.Nodup := by
  rw [roots_charpoly_A2Mat]
  exact (splits_nodup_and_card_roots_derivative_legendre N).2.2.1.map
    (mul_left_injective₀ hα)

/-- When `α₁ ≠ 0`, the roots of `(A3Mat N vrm α₁).charpoly` are pairwise distinct (`Nodup`). -/
theorem nodup_roots_charpoly_A3Mat (N : ℕ) (vrm : ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    (A3Mat N vrm α₁).charpoly.roots.Nodup := by
  rw [roots_charpoly_A3Mat]
  exact (nodup_and_card_roots_legendre N).2.1.map
    ((add_right_injective vrm).comp (mul_left_injective₀ hα))

/-- `(A2Mat N α₁).charpoly` has exactly `N` roots in `ℝ` (counted with multiplicity). -/
theorem card_roots_charpoly_A2Mat (N : ℕ) (α₁ : ℝ) : (A2Mat N α₁).charpoly.roots.card = N := by
  rw [roots_charpoly_A2Mat, Multiset.card_map,
    (splits_nodup_and_card_roots_derivative_legendre N).2.2.2]

/-- `(A3Mat N vrm α₁).charpoly` has exactly `N + 1` roots in `ℝ` (counted with multiplicity). -/
theorem card_roots_charpoly_A3Mat (N : ℕ) (vrm α₁ : ℝ) :
    (A3Mat N vrm α₁).charpoly.roots.card = N + 1 := by
  rw [roots_charpoly_A3Mat, Multiset.card_map, (nodup_and_card_roots_legendre N).2.2]

end LegendreRecurrenceAndMatrices

/-! ### 4. Strict root bounds in `(-1, 1)` and Rolle interlacing -/

section RootBoundsAndInterlacing

private lemma col_abs_sum_A3Mat_unit_le_one (N : ℕ) (j : Fin (N + 1)) :
    ∑ i : Fin (N + 1), |A3Mat N 0 1 i j| ≤ 1 := by
  let f : Fin (N + 1) → ℝ := fun i ↦
    if (i : ℕ) + 1 = j then (j : ℝ) / (2 * (j : ℝ) + 1) else 0
  let g : Fin (N + 1) → ℝ := fun i ↦
    if (i : ℕ) = (j : ℕ) + 1 then ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) else 0
  have hle : ∀ i : Fin (N + 1), |A3Mat N 0 1 i j| ≤ f i + g i := fun i ↦ by
    rw [A3Mat_apply]
    by_cases hij : (i : ℕ) = j
    · rw [ite_eq_left hij, abs_zero]
      dsimp [f, g]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    · by_cases hij1 : (i : ℕ) + 1 = j
      · have hne1 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        have hj : (j : ℝ) = (i : ℝ) + 1 := by exact_mod_cast hij1.symm
        rw [ite_eq_right hij, ite_eq_left hij1, mul_one, abs_of_nonneg (by positivity)]
        dsimp [f, g]
        rw [ite_eq_left hij1, ite_eq_right hne1, add_zero, hj]
        ring_nf
        exact le_rfl
      · by_cases hji1 : (i : ℕ) = (j : ℕ) + 1
        · have hne2 : (j : ℕ) + 1 + 1 ≠ (j : ℕ) := by omega
          rw [ite_eq_right hij, ite_eq_right hij1, ite_eq_left hji1, mul_one,
            abs_of_nonneg (by positivity)]
          dsimp [f, g]
          rw [hji1, ite_eq_right hne2, ite_eq_left rfl, zero_add]
        · rw [ite_eq_right hij, ite_eq_right hij1, ite_eq_right hji1, abs_zero]
          dsimp [f, g]
          rw [ite_eq_right hij1, ite_eq_right hji1, add_zero]
  have hf_sum : ∑ i : Fin (N + 1), f i ≤ (j : ℝ) / (2 * (j : ℝ) + 1) := by
    by_cases hj0 : (j : ℕ) = 0
    · simp_rw [show ∀ i : Fin (N + 1), f i = 0 from fun _ ↦ ite_eq_right (by omega),
        Finset.sum_const_zero]; positivity
    · let i₀ : Fin (N + 1) := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ ite_eq_right fun h ↦
        hne (Fin.ext (by dsimp [i₀]; omega))) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      dsimp [f, i₀]; rw [ite_eq_left (by omega)]
  have hg_sum : ∑ i : Fin (N + 1), g i ≤ ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) := by
    by_cases hjN : (j : ℕ) + 1 < N + 1
    · let i₀ : Fin (N + 1) := ⟨(j : ℕ) + 1, hjN⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ ite_eq_right fun h ↦
        hne (Fin.ext (by dsimp [i₀]; omega))) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      dsimp [g, i₀]; rw [ite_eq_left rfl]
    · simp_rw [show ∀ i : Fin (N + 1), g i = 0 from fun _ ↦ ite_eq_right (by omega),
        Finset.sum_const_zero]; positivity
  have hsum : (j : ℝ) / (2 * (j : ℝ) + 1) + ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) = 1 := by
    have hden : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  calc
    ∑ i : Fin (N + 1), |A3Mat N 0 1 i j|
        ≤ ∑ i : Fin (N + 1), (f i + g i) := Finset.sum_le_sum fun i _ ↦ hle i
    _ = ∑ i : Fin (N + 1), f i + ∑ i : Fin (N + 1), g i := Finset.sum_add_distrib
    _ ≤ (j : ℝ) / (2 * (j : ℝ) + 1) + ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) :=
        add_le_add hf_sum hg_sum
    _ = 1 := hsum

private lemma abs_le_one_of_mulVec_A3Mat_unit {N : ℕ} {s : ℝ} {v : Fin (N + 1) → ℝ}
    (hv : v ≠ 0) (hAv : A3Mat N 0 1 *ᵥ v = s • v) : |s| ≤ 1 := by
  have hv_pos : 0 < ∑ i : Fin (N + 1), |v i| := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
  have h1 : |s| * ∑ i : Fin (N + 1), |v i| = ∑ i : Fin (N + 1), |(A3Mat N 0 1 *ᵥ v) i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [congr_fun hAv i, Pi.smul_apply, smul_eq_mul, abs_mul]
  have h2 : ∑ i : Fin (N + 1), |(A3Mat N 0 1 *ᵥ v) i| ≤ ∑ j : Fin (N + 1), |v j| := by
    calc
      ∑ i : Fin (N + 1), |(A3Mat N 0 1 *ᵥ v) i|
          = ∑ i : Fin (N + 1), |∑ j : Fin (N + 1), A3Mat N 0 1 i j * v j| := rfl
      _ ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), |A3Mat N 0 1 i j * v j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (N + 1), (∑ i : Fin (N + 1), |A3Mat N 0 1 i j|) * |v j| := by
          simp_rw [abs_mul, Finset.sum_mul]; exact Finset.sum_comm
      _ ≤ ∑ j : Fin (N + 1), 1 * |v j| :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (col_abs_sum_A3Mat_unit_le_one N j) (abs_nonneg _)
      _ = ∑ j : Fin (N + 1), |v j| := by simp
  exact le_of_mul_le_mul_right (by linarith) hv_pos

/-- Every real root `s` of `Polynomial.legendre (N + 1)` lies strictly inside `(-1, 1)`. -/
theorem abs_lt_one_of_isRoot_legendre {N : ℕ} {s : ℝ}
    (hs : (Polynomial.legendre (N + 1)).IsRoot s) : |s| < 1 := by
  have hroot : (A3Mat N 0 1).charpoly.IsRoot s := by
    rw [Polynomial.IsRoot.def, charpoly_A3Mat_unit, Polynomial.eval_mul, hs.eq_zero, mul_zero]
  obtain ⟨v, hv, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot)
  rcases eq_or_lt_of_le (abs_le_one_of_mulVec_A3Mat_unit hv hAv) with habs | hlt
  · exfalso
    rcases (abs_eq zero_le_one).mp habs with rfl | rfl
    · have h0 := hs.eq_zero; rw [Polynomial.legendre_eval_one] at h0; norm_num at h0
    · have h0 := hs.eq_zero; rw [Polynomial.legendre_eval_neg_one] at h0
      exact pow_ne_zero (N + 1) (by norm_num : (-1 : ℝ) ≠ 0) h0
  · exact hlt

/-- **Rolle interlacing of Legendre and derivative-Legendre roots**: `Polynomial.legendre (N + 1)`
has `N + 1` strictly ordered roots `s 0 < s 1 < ... < s N` in `(-1, 1)`,
`Polynomial.derivative (Polynomial.legendre (N + 1))` has `N` strictly ordered roots
`r 0 < ... < r (N - 1)` in `(-1, 1)`, and they strictly interlace `s j < r j < s (j + 1)`. -/
theorem interlace_roots_legendre_derivative (N : ℕ) :
    ∃ (s : Fin (N + 1) → ℝ) (r : Fin N → ℝ),
      StrictMono s ∧ StrictMono r ∧
      (∀ i, (Polynomial.legendre (N + 1)).IsRoot (s i) ∧ s i ∈ Set.Ioo (-1) 1) ∧
      (∀ j, (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot (r j) ∧
        r j ∈ Set.Ioo (-1) 1) ∧
      (∀ j : Fin N, s j.castSucc < r j ∧ r j < s j.succ) ∧
      (Set.range s = {x | (Polynomial.legendre (N + 1)).IsRoot x}) ∧
      (Set.range r = {x | (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot x}) := by
  classical
  have hL := nodup_and_card_roots_legendre N
  have hD := splits_nodup_and_card_roots_derivative_legendre N
  let S : Finset ℝ := (Polynomial.legendre (N + 1)).roots.toFinset
  let D : Finset ℝ := (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.toFinset
  have hS_card : S.card = N + 1 := by rw [Multiset.toFinset_card_of_nodup hL.2.1, hL.2.2]
  have hD_card : D.card = N := by rw [Multiset.toFinset_card_of_nodup hD.2.2.1, hD.2.2.2]
  let sEmb : Fin (N + 1) ↪o ℝ := S.orderEmbOfFin hS_card
  have hs_root : ∀ i, (Polynomial.legendre (N + 1)).IsRoot (sEmb i) := fun i ↦ by
    have hm : sEmb i ∈ S := Finset.orderEmbOfFin_mem S hS_card i
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.legendre_ne_zero (N + 1))] at hm
  have hs_Ioo : ∀ i, sEmb i ∈ Set.Ioo (-1) 1 := fun i ↦
    abs_lt.mp (abs_lt_one_of_isRoot_legendre (hs_root i))
  have hrolle : ∀ j : Fin N, ∃ c ∈ Set.Ioo (sEmb j.castSucc) (sEmb j.succ),
      (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot c := fun j ↦
    exists_hasDerivAt_eq_zero (sEmb.strictMono Fin.castSucc_lt_succ)
      (continuous_poly_eval _).continuousOn
      (by rw [(hs_root j.castSucc).eq_zero, (hs_root j.succ).eq_zero])
      (fun t _ ↦ (Polynomial.legendre (N + 1)).hasDerivAt t)
  let r : Fin N → ℝ := fun j ↦ Classical.choose (hrolle j)
  have hr_spec : ∀ j : Fin N,
      r j ∈ Set.Ioo (sEmb j.castSucc) (sEmb j.succ) ∧
        (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot (r j) :=
    fun j ↦ Classical.choose_spec (hrolle j)
  have hr_mono : StrictMono r := fun j₁ j₂ hj ↦
    ((hr_spec j₁).1.2.trans_le (sEmb.monotone (hj : j₁.succ ≤ j₂.castSucc))).trans
      (hr_spec j₂).1.1
  have himg : Finset.image r Finset.univ = D := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (derivative_legendre_succ_ne_zero N)]
      exact (hr_spec j).2
    · rw [Finset.card_image_of_injective Finset.univ hr_mono.injective, Finset.card_fin, hD_card]
  have hs_range : Set.range sEmb = {x | (Polynomial.legendre (N + 1)).IsRoot x} := by
    rw [Finset.range_orderEmbOfFin S hS_card]; ext x
    simp [S, Polynomial.mem_roots (Polynomial.legendre_ne_zero (N + 1))]
  have hr_range : Set.range r =
      {x | (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot x} := by
    ext x; rw [Set.mem_range]
    refine ⟨by rintro ⟨j, rfl⟩; exact (hr_spec j).2, fun hx ↦ ?_⟩
    have hxD : x ∈ D := by
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots (derivative_legendre_succ_ne_zero N)]
    rw [← himg, Finset.mem_image] at hxD
    obtain ⟨j, _, hj⟩ := hxD; exact ⟨j, hj⟩
  refine ⟨sEmb, r, sEmb.strictMono, hr_mono, fun i ↦ ⟨hs_root i, hs_Ioo i⟩,
    fun j ↦ ⟨(hr_spec j).2, ?_⟩, fun j ↦ (hr_spec j).1, hs_range, hr_range⟩
  exact ⟨(hs_Ioo j.castSucc).1.trans (hr_spec j).1.1,
    (hr_spec j).1.2.trans (hs_Ioo j.succ).2⟩

/-- Every real root of `Polynomial.derivative (Polynomial.legendre (N + 1))` lies strictly inside
`(-1, 1)`. -/
theorem abs_lt_one_of_isRoot_derivative_legendre {N : ℕ} {r₀ : ℝ}
    (hr : (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot r₀) : |r₀| < 1 := by
  obtain ⟨_, r, _, _, _, hr_spec, _, _, hr_range⟩ := interlace_roots_legendre_derivative N
  have hx : r₀ ∈ Set.range r := by rw [hr_range]; exact hr
  obtain ⟨j, rfl⟩ := hx
  exact abs_lt.mpr (hr_spec j).2

/-- No root of `Polynomial.derivative (Polynomial.legendre (N + 1))` coincides with a root of
`Polynomial.legendre (N + 1)`. -/
theorem ne_of_isRoot_derivative_legendre_of_isRoot_legendre {N : ℕ} {r₀ s₀ : ℝ}
    (hr : (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot r₀)
    (hs : (Polynomial.legendre (N + 1)).IsRoot s₀) : r₀ ≠ s₀ := by
  obtain ⟨s, r, hs_mono, _, _, _, hinter, hs_range, hr_range⟩ :=
    interlace_roots_legendre_derivative N
  have hsr : s₀ ∈ Set.range s := by rw [hs_range]; exact hs
  have hrr : r₀ ∈ Set.range r := by rw [hr_range]; exact hr
  obtain ⟨i, rfl⟩ := hsr
  obtain ⟨j, rfl⟩ := hrr
  rcases le_or_gt i.1 j.1 with hij | hij
  · have hle : i ≤ j.castSucc := hij
    exact ((hs_mono.monotone hle).trans_lt (hinter j).1).ne'
  · have hle : j.succ ≤ i := hij
    exact ((hinter j).2.trans_le (hs_mono.monotone hle)).ne

private lemma isCoprime_X_sub_C_of_eval_ne_zero {K : Type*} [Field K] {r : K} {q : K[X]}
    (hq : q.eval r ≠ 0) : IsCoprime (X - C r) q := by
  have hdvd : X - C r ∣ q - C (q.eval r) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨-C (q.eval r)⁻¹ * w, C (q.eval r)⁻¹, ?_⟩
  calc
    -C (q.eval r)⁻¹ * w * (X - C r) + C (q.eval r)⁻¹ * q
        = C (q.eval r)⁻¹ * (q - (X - C r) * w) := by ring
    _ = C (q.eval r)⁻¹ * C (q.eval r) := by rw [← hw]; ring_nf
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hq, C_1]

private lemma isCoprime_multiset_prod_left {R : Type*} [CommRing R]
    {m : Multiset R} {q : R} (h : ∀ a ∈ m, IsCoprime a q) : IsCoprime m.prod q := by
  induction m using Multiset.induction_on with
  | empty => simp [isCoprime_one_left]
  | cons a m ih =>
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a m)).mul_left
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private lemma isCoprime_of_splits_of_forall_not_isRoot {K : Type*} [Field K] {p q : K[X]}
    (hp0 : p ≠ 0) (hsp : p.Splits) (hdisj : ∀ r ∈ p.roots, ¬ q.IsRoot r) :
    IsCoprime p q := by
  rw [hsp.eq_prod_roots]
  refine IsCoprime.mul_left ?_ ?_
  · refine ⟨C p.leadingCoeff⁻¹, 0, ?_⟩
    rw [← C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), C_1,
      zero_mul, add_zero]
  · refine isCoprime_multiset_prod_left fun f hf ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hf
    exact isCoprime_X_sub_C_of_eval_ne_zero (fun hev ↦ hdisj r hr hev)

/-- For every `N : ℕ`, `Polynomial.derivative (Polynomial.legendre (N + 1))` and
`Polynomial.legendre (N + 1)` are coprime in `ℝ[X]`. -/
theorem isCoprime_derivative_legendre (N : ℕ) :
    IsCoprime (Polynomial.derivative (Polynomial.legendre (N + 1)))
      (Polynomial.legendre (N + 1)) := by
  have hD := splits_nodup_and_card_roots_derivative_legendre N
  refine isCoprime_of_splits_of_forall_not_isRoot (derivative_legendre_succ_ne_zero N) hD.1
    fun r hr hs ↦ ?_
  rw [Polynomial.mem_roots (derivative_legendre_succ_ne_zero N)] at hr
  exact ne_of_isRoot_derivative_legendre_of_isRoot_legendre hr hs rfl

/-- Whenever `α₁ ≠ 0`, the characteristic polynomials of `A2Mat N α₁` and `A3Mat N 0 α₁` are
coprime in `ℝ[X]`. -/
theorem isCoprime_charpoly_A2Mat_A3Mat_zero (N : ℕ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    IsCoprime (A2Mat N α₁).charpoly (A3Mat N 0 α₁).charpoly := by
  refine isCoprime_of_splits_of_forall_not_isRoot (Matrix.charpoly_monic _).ne_zero
    (A2Mat_charpoly_splits N α₁) fun μ hμ hroot ↦ ?_
  rw [roots_charpoly_A2Mat, Multiset.mem_map] at hμ
  obtain ⟨r, hr, rfl⟩ := hμ
  rw [Polynomial.mem_roots (derivative_legendre_succ_ne_zero N)] at hr
  have hmem3 : r * α₁ ∈ (A3Mat N 0 α₁).charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot
  rw [roots_charpoly_A3Mat, Multiset.mem_map] at hmem3
  obtain ⟨s, hs, hrs⟩ := hmem3
  rw [zero_add] at hrs
  have hrs_eq : s = r := mul_right_cancel₀ hα hrs
  rw [Polynomial.mem_roots (Polynomial.legendre_ne_zero (N + 1))] at hs
  exact ne_of_isRoot_derivative_legendre_of_isRoot_legendre hr hs hrs_eq.symm

/-- Whenever `α₁ ≠ 0`, the shifted characteristic polynomial
`(A2Mat N α₁).charpoly.comp (X - C vrm)` and `(A3Mat N vrm α₁).charpoly` are coprime in `ℝ[X]`.
-/
theorem isCoprime_charpoly_A2Mat_comp_A3Mat (N : ℕ) (vrm : ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    IsCoprime ((A2Mat N α₁).charpoly.comp (X - C vrm)) (A3Mat N vrm α₁).charpoly := by
  have hcop := (isCoprime_charpoly_A2Mat_A3Mat_zero N hα).map (Polynomial.compRingHom (X - C vrm))
  have h3 : (A3Mat N 0 α₁).charpoly.comp (X - C vrm) = (A3Mat N vrm α₁).charpoly := by
    rw [A3Mat_eq_add_smul N 0 α₁, zero_smul, zero_add,
      A3Mat_eq_add_smul N vrm α₁, charpoly_add_smul_one]
  simpa only [Polynomial.coe_compRingHom_apply, h3] using hcop

end RootBoundsAndInterlacing

end Papers.arxiv_2302_07952
