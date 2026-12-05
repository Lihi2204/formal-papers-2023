module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wrya K. Kadir, Hsuan-Yin Lin, Eirik Rosnes,
   "Efficient Interpolation-Based Decoding of Reed-Solomon Codes", arXiv:2307.00891 (v1),
   https://arxiv.org/abs/2307.00891. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Vandermonde DFT/IDFT Matrices, Reed–Solomon Encoding, and König–Rado Circulant Rank Theory

This module formalizes the discrete Fourier transform (DFT) Vandermonde matrix $\mathbf{G}_\alpha$,
its inverse transform (IDFT), Reed–Solomon polynomial evaluation encoding and error interpolation,
and König–Rado's theorem on the rank of circulant matrices over finite fields from Sections II,
III-A, and III-B1 of W. K. Kadir, H.-Y. Lin, and E. Rosnes, *Efficient Interpolation-Based
Decoding of Reed-Solomon Codes* (`arXiv:2307.00891v1`).

## Main declarations

1. **Vandermonde / DFT Matrix and Inverse Orthogonality**:
   - `Papers.arxiv_2307_00891.dftVandermonde`: the $n \times n$ Vandermonde / DFT matrix
     $(\mathbf{G}_\alpha)_{i,j} = \alpha^{i j}$ for $0 \le i, j \le n - 1$, bridged to
     `Matrix.fourierVandermonde` and `(Matrix.vandermonde (fun j ↦ α ^ (j : ℕ)))ᵀ`.
   - `Papers.arxiv_2307_00891.isPrimitiveRoot_inv_of_isPrimitiveRoot`,
     `Papers.arxiv_2307_00891.isPrimitiveRoot_inv_iff`,
     `Papers.arxiv_2307_00891.isPrimitiveRoot_of_mul_eq_one`: primitive $n$-th root preservation
     under inversion.
   - `Papers.arxiv_2307_00891.IsPrincipalRoot`,
     `Papers.arxiv_2307_00891.IsPrimitiveRoot.isPrincipalRoot`,
     `Papers.arxiv_2307_00891.dftVandermonde_mul_of_isPrincipalRoot`,
     `Papers.arxiv_2307_00891.dftVandermonde_mul_inv_of_isDomain`,
     `Papers.arxiv_2307_00891.dftVandermonde_mul_inv`,
     `Papers.arxiv_2307_00891.dftVandermonde_inv`: orthogonality
     $\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}} = n \mathbf{I}_n$ and explicit inverse
     $\mathbf{G}_\alpha^{-1} = n^{-1} \mathbf{G}_{\alpha^{-1}}$.
   - `Papers.arxiv_2307_00891.not_dftVandermonde_mul_eq_nsmul_one_zmod8` and
     `Papers.arxiv_2307_00891.not_shiftedVandermonde_mul_eq_nsmul_one_zmod11`: counterexamples
     documenting the commutative-ring zero-divisor subtlety and the off-by-one exponent shift in
     the literal 0-indexed matrix display.

2. **Reed–Solomon DFT Encoding, Error Interpolation, and IDFT Recovery**:
   - `Papers.arxiv_2307_00891.padMessage`, `Papers.arxiv_2307_00891.dftEncode`,
     `Papers.arxiv_2307_00891.rsEncodeVec`, `Papers.arxiv_2307_00891.evalPoints`: zero-padding
     $\tilde{\bm{f}} = (f_0, \ldots, f_{k-1}, 0, \ldots, 0)$, DFT encoding
     $\bm{c} = \tilde{\bm{f}} \cdot \mathbf{G}_\alpha$, and bridge to
     `TauCeti.reedSolomonCode` (including dimension $k$, minimum Hamming distance $n - k + 1$, and
     `TauCeti.IsMDS`).
   - `Papers.arxiv_2307_00891.idftDecode`, `Papers.arxiv_2307_00891.idftDecode_dftEncode`,
     `Papers.arxiv_2307_00891.dftEncode_idftDecode`,
     `Papers.arxiv_2307_00891.receivedWord_eq_dftEncode_add`,
     `Papers.arxiv_2307_00891.idftDecode_receivedWord_eq_add`,
     `Papers.arxiv_2307_00891.idftDecode_receivedWord_apply_of_lt`,
     `Papers.arxiv_2307_00891.idftDecode_receivedWord_apply_of_le`: IDFT transform
     $\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1} = \tilde{\bm{f}} + \tilde{\bm{g}}$ and
     known-tail coefficient extraction $\beta_i = g_i$ for $k \le i < n$.

3. **Circulant Matrices and König–Rado's Rank Theorem**:
   - `Papers.arxiv_2307_00891.circulantMatrix`: right-shift circulant matrix associated to a
     coefficient vector $\bm{a} \in R^d$, identified with `Matrix.rowCirculant`.
   - `Papers.arxiv_2307_00891.nonzeroRoots`,
     `Papers.arxiv_2307_00891.X_pow_card_sub_one_sub_one_eq_prod`,
     `Papers.arxiv_2307_00891.normalize_gcd_X_pow_card_sub_one_eq_prod_nonzeroRoots`:
     factorization of $x^{q-1} - 1$ and $\gcd(a(x), x^{q-1} - 1)$ over a finite field
     $\mathbb{F}_q$.
   - `Papers.arxiv_2307_00891.konig_rado_rank_eq` and
     `Papers.arxiv_2307_00891.konig_rado_rank_iff`: König–Rado's theorem relating the rank of
     the circulant matrix of $\bm{a} \in \mathbb{F}_q^{q-1}$ to the number of nonzero roots of
     $a(x)$ in $\mathbb{F}_q$.
   - `Papers.arxiv_2307_00891.card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm` and
     `Papers.arxiv_2307_00891.rank_circulantMatrix_eq_hammingNorm`: equality between the rank of
     the error circulant matrix $\tilde{\mathbf{G}}$ and the Hamming weight $t$ of the error vector
     $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$.

## Source correspondence

- **Section II (`ISIT.tex`, lines 381–384)**: primitive $n$-th roots of unity, evaluation points
  $\mathcal{A} = \{\alpha^0, \ldots, \alpha^{n-1}\}$, DFT (`dftEncode`) and IDFT (`idftDecode`).
- **Section III-A (`ISIT.tex`, lines 397–430)**: `padMessage`, `dftVandermonde`, `rsEncodeVec`,
  `rsEncodeVec_mem_reedSolomonCode`, `mem_reedSolomonCode_iff_exists_rsEncodeVec`, and Equation (1)
  `\label{eq:r=(f+g)G}` (`receivedWord_eq_dftEncode_add`).
- **Section III-B1, Lemma 1 (`ISIT.tex`, lines 437–454)**:
  `isPrimitiveRoot_inv_of_isPrimitiveRoot`, `dftVandermonde_mul_inv_of_isDomain`,
  `dftVandermonde_mul_of_isPrincipalRoot`, `dftVandermonde_inv`, Equation (2)
  `\label{eq:rG^-1=f+g}` (`idftDecode_receivedWord_eq_add`), and Equation (3)
  `\label{eq:beta=f+g}` (`idftDecode_receivedWord_apply_of_lt`,
  `idftDecode_receivedWord_apply_of_le`).
- **Section III-B1, Definition 1 & Theorem 2 (`ISIT.tex`, lines 464–515)**: `circulantMatrix`,
  `nonzeroRoots`, `konig_rado_rank_eq`, `konig_rado_rank_iff`,
  `card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm`, and `rank_circulantMatrix_eq_hammingNorm`.

## Formalization Notes

1. **Section III-A, line 406 (`(\mathbf{G}_\alpha)_{i,j} = \alpha^{j(i-1)}` for
   `0 \le i, j \le n-1`)**:
   In 0-indexed coordinates $0 \le i, j \le n-1$, the exponent $j(i-1)$ mixes 1-indexed row index
   $i-1$ with 0-indexed range $0 \le i \le n-1$. As shown by
   `not_shiftedVandermonde_mul_eq_nsmul_one_zmod11`, the literal shifted matrix does not satisfy
   $\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}} = n \mathbf{I}_n$ (and is neither a polynomial
   evaluation generator matrix for $f(x) = \sum_{i=0}^{k-1} f_i x^i$ nor consistent with the
   commented Vandermonde display on lines 408–416 or Example 1 on line 459). The intended 0-indexed
   entry formula used throughout the paper is $(\mathbf{G}_\alpha)_{i,j} = \alpha^{i j}$
   (`dftVandermonde`).
2. **Section III-B1, Lemma 1 (`\label{lem:G&G^-1}`, lines 437–439) & Section II (line 383)**:
   Section II defines a primitive $n$-th root of unity as an element $\alpha$ for which $n$ is the
   smallest positive integer with $\alpha^n = 1$ (`IsPrimitiveRoot α n`), and Lemma 1 states
   $\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}} = n \mathbf{I}$ over any commutative ring with
   identity. In a commutative ring with zero divisors, multiplicative order $n$ alone does not
   imply vanishing of the geometric sums $\sum_{j=0}^{n-1} \alpha^{j k}$ for $0 < k < n$ (the
   *principal* $n$-th root of unity condition of von zur Gathen and Gerhard \cite{von2013modern},
   formalized as `IsPrincipalRoot`); `not_dftVandermonde_mul_eq_nsmul_one_zmod8` gives a concrete
   counterexample over $\mathbb{Z}/8\mathbb{Z}$ with $n = 2$ and $\alpha = 3$. Over any integral
   domain (and in particular over $\mathbb{F}_q$), `IsPrimitiveRoot α n` implies
   `IsPrincipalRoot α n` (`IsPrimitiveRoot.isPrincipalRoot`), so Lemma 1 holds both for primitive
   roots over integral domains (`dftVandermonde_mul_inv_of_isDomain`) and for principal roots over
   arbitrary commutative rings (`dftVandermonde_mul_of_isPrincipalRoot`).
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2307_00891

/-! ### Section II & III-B1: Vandermonde / DFT Matrix and Orthogonality (Lemma 1) -/

section VandermondeDFT

/-- The $n \times n$ Vandermonde / discrete Fourier transform (DFT) matrix
$(\mathbf{G}_\alpha)_{i,j} = \alpha^{i j}$ for $0 \le i, j < n$ over a commutative ring $R$,
defined as `Matrix.fourierVandermonde α`. -/
def dftVandermonde {R : Type*} [CommRing R] (n : ℕ) (α : R) : Matrix (Fin n) (Fin n) R :=
  PaperLib.Matrix.fourierVandermonde α

/-- Defining equation for `dftVandermonde`. -/
theorem dftVandermonde_def {R : Type*} [CommRing R] (n : ℕ) (α : R) :
    dftVandermonde n α = PaperLib.Matrix.fourierVandermonde α := rfl

/-- Pointwise entry formula $(\mathbf{G}_\alpha)_{i,j} = \alpha^{i j}$ for `dftVandermonde`. -/
@[simp, grind =]
theorem dftVandermonde_apply {R : Type*} [CommRing R] (n : ℕ) (α : R) (i j : Fin n) :
    dftVandermonde n α i j = α ^ ((i : ℕ) * (j : ℕ)) :=
  PaperLib.Matrix.fourierVandermonde_apply α i j

/-- `dftVandermonde n α` is the transpose of the standard Vandermonde matrix on the geometric
evaluation points $(1, \alpha, \alpha^2, \ldots, \alpha^{n-1})$. -/
theorem dftVandermonde_eq_transpose_vandermonde {R : Type*} [CommRing R] (n : ℕ) (α : R) :
    dftVandermonde n α = (Matrix.vandermonde (fun j : Fin n ↦ α ^ (j : ℕ)))ᵀ :=
  PaperLib.Matrix.fourierVandermonde_def α

/-- Over an integral domain $R$, if $\alpha$ is a primitive $n$-th root of unity, then
`dftVandermonde n α` has nonzero determinant. -/
theorem det_dftVandermonde_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {α : R}
    (hα : IsPrimitiveRoot α n) :
    (dftVandermonde n α).det ≠ 0 :=
  PaperLib.Matrix.det_fourierVandermonde_ne_zero hα

/-- Over a field $F$, if $\alpha$ is a primitive $n$-th root of unity, then
`(dftVandermonde n α).det` is a unit. -/
theorem isUnit_det_dftVandermonde {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) :
    IsUnit (dftVandermonde n α).det :=
  PaperLib.Matrix.isUnit_det_fourierVandermonde hα

/-- Over a field $F$, if $\alpha$ is a primitive $n$-th root of unity, then `dftVandermonde n α`
is an invertible matrix. -/
theorem isUnit_dftVandermonde {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) :
    IsUnit (dftVandermonde n α) :=
  PaperLib.Matrix.isUnit_fourierVandermonde hα

/-- In any commutative group with zero (in particular, any field $F$), the inverse
$\alpha^{-1}$ of a primitive $n$-th root of unity $\alpha$ is also a primitive $n$-th root of
unity. -/
theorem isPrimitiveRoot_inv_of_isPrimitiveRoot {G₀ : Type*} [CommGroupWithZero G₀] {α : G₀}
    {n : ℕ} (hα : IsPrimitiveRoot α n) :
    IsPrimitiveRoot α⁻¹ n := by
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [inv_pow, hα.pow_eq_one, inv_one]
  · refine hα.dvd_of_pow_eq_one l ?_
    rw [inv_pow] at hl
    rw [← inv_inv (α ^ l), hl, inv_one]

/-- In any commutative group with zero (in particular, any field $F$), $\alpha^{-1}$ is a
primitive $n$-th root of unity if and only if $\alpha$ is a primitive $n$-th root of unity. -/
theorem isPrimitiveRoot_inv_iff {G₀ : Type*} [CommGroupWithZero G₀] {α : G₀} {n : ℕ} :
    IsPrimitiveRoot α⁻¹ n ↔ IsPrimitiveRoot α n :=
  ⟨fun h ↦ inv_inv α ▸ isPrimitiveRoot_inv_of_isPrimitiveRoot h,
    isPrimitiveRoot_inv_of_isPrimitiveRoot⟩

/-- In any commutative monoid $R$, if $\alpha$ is a primitive $n$-th root of unity and
$\alpha \beta = 1$, then $\beta$ is also a primitive $n$-th root of unity. -/
theorem isPrimitiveRoot_of_mul_eq_one {R : Type*} [CommMonoid R] {α β : R} {n : ℕ}
    (hα : IsPrimitiveRoot α n) (hαβ : α * β = 1) :
    IsPrimitiveRoot β n := by
  refine ⟨?_, fun l hl ↦ hα.dvd_of_pow_eq_one l ?_⟩
  · calc β ^ n = 1 * β ^ n := (one_mul _).symm
      _ = α ^ n * β ^ n := by rw [hα.pow_eq_one]
      _ = (α * β) ^ n := (mul_pow α β n).symm
      _ = 1 := by rw [hαβ, one_pow]
  · calc α ^ l = α ^ l * 1 := (mul_one _).symm
      _ = α ^ l * β ^ l := by rw [hl]
      _ = (α * β) ^ l := (mul_pow α β l).symm
      _ = 1 := by rw [hαβ, one_pow]

/-- A **principal $n$-th root of unity** in a commutative ring $R$ (in the sense of von zur Gathen
and Gerhard): $n > 0$, $\alpha^n = 1$, and $\sum_{j=0}^{n-1} \alpha^{j k} = 0$ for all
$0 < k < n$. -/
def IsPrincipalRoot {R : Type*} [CommRing R] (α : R) (n : ℕ) : Prop :=
  0 < n ∧ α ^ n = 1 ∧ ∀ k : ℕ, 0 < k → k < n → ∑ j ∈ Finset.range n, α ^ (j * k) = 0

/-- Defining equivalence for `IsPrincipalRoot`. -/
theorem isPrincipalRoot_iff {R : Type*} [CommRing R] {α : R} {n : ℕ} :
    IsPrincipalRoot α n ↔
      0 < n ∧ α ^ n = 1 ∧ ∀ k : ℕ, 0 < k → k < n → ∑ j ∈ Finset.range n, α ^ (j * k) = 0 :=
  Iff.rfl

/-- Over an integral domain $R$, every primitive $n$-th root of unity with $n > 0$ is a principal
$n$-th root of unity. -/
theorem IsPrimitiveRoot.isPrincipalRoot {R : Type*} [CommRing R] [IsDomain R] {α : R} {n : ℕ}
    (hα : IsPrimitiveRoot α n) (hn : 0 < n) :
    IsPrincipalRoot α n := by
  refine ⟨hn, hα.pow_eq_one, fun k hk0 hkn ↦ ?_⟩
  have hpow_ne : α ^ k ≠ 1 := hα.pow_ne_one_of_pos_of_lt hk0.ne' hkn
  have hpow_n : (α ^ k) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  have hsum : ∑ j ∈ Finset.range n, α ^ (j * k) = ∑ j ∈ Finset.range n, (α ^ k) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, pow_mul]
  rw [hsum]
  have hgeom : (∑ j ∈ Finset.range n, (α ^ k) ^ j) * (α ^ k - 1) = 0 := by
    rw [geom_sum_mul, hpow_n, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hpow_ne)

/-- **Vandermonde–DFT inverse orthogonality over a commutative ring**: if $\alpha \in R$ is a
principal $n$-th root of unity and $\alpha \beta = 1$, then
$\mathbf{G}_\alpha \mathbf{G}_\beta = n \mathbf{I}_n$. -/
theorem dftVandermonde_mul_of_isPrincipalRoot {R : Type*} [CommRing R] {n : ℕ} {α β : R}
    (hα : IsPrincipalRoot α n) (hαβ : α * β = 1) :
    dftVandermonde n α * dftVandermonde n β = (n : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  rcases hα with ⟨_, hαn, hsum0⟩
  ext i l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hil : i = l
  · subst hil
    simp only [↓reduceIte, smul_eq_mul, mul_one, dftVandermonde_apply]
    have hterm : ∀ j : Fin n, α ^ ((i : ℕ) * (j : ℕ)) * β ^ ((j : ℕ) * (i : ℕ)) = 1 := by
      intro j
      rw [mul_comm (j : ℕ) (i : ℕ), ← mul_pow, hαβ, one_pow]
    simp [hterm]
  · simp only [hil, ↓reduceIte, smul_zero, dftVandermonde_apply]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hil) with hlt | hgt
    · set k : ℕ := n - ((l : ℕ) - (i : ℕ))
      have hk0 : 0 < k := by
        have : (l : ℕ) - (i : ℕ) < n := by omega
        omega
      have hkn : k < n := by omega
      have hik : (i : ℕ) + n = (l : ℕ) + k := by omega
      have hterm : ∀ j : Fin n,
          α ^ ((i : ℕ) * (j : ℕ)) * β ^ ((j : ℕ) * (l : ℕ)) = α ^ ((j : ℕ) * k) := by
        intro j
        have h1 : α ^ ((i : ℕ) * (j : ℕ)) = α ^ ((j : ℕ) * ((i : ℕ) + n)) := by
          calc α ^ ((i : ℕ) * (j : ℕ))
              = α ^ ((j : ℕ) * (i : ℕ)) * (α ^ n) ^ (j : ℕ) := by
                rw [hαn, one_pow, mul_one, mul_comm]
            _ = α ^ ((j : ℕ) * ((i : ℕ) + n)) := by
                rw [← pow_mul, mul_comm n (j : ℕ), ← pow_add, ← mul_add]
        rw [h1, hik, mul_add, pow_add]
        calc (α ^ ((j : ℕ) * (l : ℕ)) * α ^ ((j : ℕ) * k)) * β ^ ((j : ℕ) * (l : ℕ))
            = (α ^ ((j : ℕ) * (l : ℕ)) * β ^ ((j : ℕ) * (l : ℕ))) * α ^ ((j : ℕ) * k) := by ring
          _ = (α * β) ^ ((j : ℕ) * (l : ℕ)) * α ^ ((j : ℕ) * k) := by rw [← mul_pow]
          _ = α ^ ((j : ℕ) * k) := by rw [hαβ, one_pow, one_mul]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ α ^ (j * k))]
      exact hsum0 k hk0 hkn
    · set k : ℕ := (i : ℕ) - (l : ℕ)
      have hk0 : 0 < k := by omega
      have hkn : k < n := by omega
      have hik : (i : ℕ) = (l : ℕ) + k := by omega
      have hterm : ∀ j : Fin n,
          α ^ ((i : ℕ) * (j : ℕ)) * β ^ ((j : ℕ) * (l : ℕ)) = α ^ ((j : ℕ) * k) := by
        intro j
        rw [mul_comm (i : ℕ) (j : ℕ), hik, mul_add, pow_add]
        calc (α ^ ((j : ℕ) * (l : ℕ)) * α ^ ((j : ℕ) * k)) * β ^ ((j : ℕ) * (l : ℕ))
            = (α ^ ((j : ℕ) * (l : ℕ)) * β ^ ((j : ℕ) * (l : ℕ))) * α ^ ((j : ℕ) * k) := by ring
          _ = (α * β) ^ ((j : ℕ) * (l : ℕ)) * α ^ ((j : ℕ) * k) := by rw [← mul_pow]
          _ = α ^ ((j : ℕ) * k) := by rw [hαβ, one_pow, one_mul]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ α ^ (j * k))]
      exact hsum0 k hk0 hkn

/-- **Vandermonde–DFT inverse orthogonality over an integral domain**: if $\alpha \in R$ is a
primitive $n$-th root of unity and $\alpha \beta = 1$, then
$\mathbf{G}_\alpha \mathbf{G}_\beta = n \mathbf{I}_n$. -/
theorem dftVandermonde_mul_inv_of_isDomain {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {α β : R} (hα : IsPrimitiveRoot α n) (hαβ : α * β = 1) :
    dftVandermonde n α * dftVandermonde n β = (n : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i j
    exact i.elim0
  · exact dftVandermonde_mul_of_isPrincipalRoot (IsPrimitiveRoot.isPrincipalRoot hα hn) hαβ

/-- **Vandermonde–DFT right inverse product over a field**: for any primitive $n$-th root of unity
$\alpha \in F$, $\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}} = n \mathbf{I}_n$. -/
theorem dftVandermonde_mul_inv {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) :
    dftVandermonde n α * dftVandermonde n α⁻¹ = (n : F) • (1 : Matrix (Fin n) (Fin n) F) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i j
    exact i.elim0
  · exact dftVandermonde_mul_inv_of_isDomain hα (mul_inv_cancel₀ (hα.ne_zero hn.ne'))

/-- **Vandermonde–DFT left inverse product over a field**: for any primitive $n$-th root of unity
$\alpha \in F$, $\mathbf{G}_{\alpha^{-1}} \mathbf{G}_\alpha = n \mathbf{I}_n$. -/
theorem dftVandermonde_inv_mul {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) :
    dftVandermonde n α⁻¹ * dftVandermonde n α = (n : F) • (1 : Matrix (Fin n) (Fin n) F) := by
  have hinv := dftVandermonde_mul_inv (isPrimitiveRoot_inv_of_isPrimitiveRoot hα)
  rwa [inv_inv] at hinv

/-- **Explicit inverse of the Vandermonde–DFT matrix**: over a field $F$ in which $(n : F) \ne 0$,
if $\alpha \in F$ is a primitive $n$-th root of unity, then
$\mathbf{G}_\alpha^{-1} = n^{-1} \mathbf{G}_{\alpha^{-1}}$. -/
theorem dftVandermonde_inv {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (hn : (n : F) ≠ 0) :
    (dftVandermonde n α)⁻¹ = (n : F)⁻¹ • dftVandermonde n α⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, dftVandermonde_mul_inv hα, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-! #### Counterexamples for Lemma 1 statement discrepancies -/

/-- Over the commutative ring $\mathbb{Z}/8\mathbb{Z}$, the element $\alpha = 3$ is a primitive
$2$-nd root of unity in the multiplicative-order sense (`IsPrimitiveRoot (3 : ZMod 8) 2`). -/
theorem isPrimitiveRoot_three_zmod8 : IsPrimitiveRoot (3 : ZMod 8) 2 := by
  refine ⟨by decide, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hmod : l % 2 = 1 := Nat.mod_two_ne_zero.mp fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hpow : (3 : ZMod 8) ^ l = 3 := by
    rw [← Nat.div_add_mod l 2, pow_add, pow_mul, show (3 : ZMod 8) ^ 2 = 1 by decide,
      one_pow, one_mul, hmod, pow_one]
  rw [hpow] at hl
  revert hl
  decide

/-- **Counterexample to Vandermonde–DFT inverse orthogonality over commutative rings with zero
divisors**: over $R = \mathbb{Z}/8\mathbb{Z}$ with $n = 2$ and $\alpha = \alpha^{-1} = 3$, $\alpha$
is a primitive $2$-nd root of unity (`IsPrimitiveRoot (3 : ZMod 8) 2`) and $3 \cdot 3 = 1$, yet
$\mathbf{G}_3 \mathbf{G}_3 \ne 2 \mathbf{I}_2$ because $1 + 3 = 4 \ne 0$ in
$\mathbb{Z}/8\mathbb{Z}$. -/
theorem not_dftVandermonde_mul_eq_nsmul_one_zmod8 :
    IsPrimitiveRoot (3 : ZMod 8) 2 ∧ (3 : ZMod 8) * 3 = 1 ∧
      dftVandermonde 2 (3 : ZMod 8) * dftVandermonde 2 (3 : ZMod 8) ≠
        (2 : ZMod 8) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 8)) := by
  refine ⟨isPrimitiveRoot_three_zmod8, by decide, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  revert h01
  decide

/-- The literal 0-indexed shifted Vandermonde formula $(\mathbf{G}_\alpha^{\mathrm{shift}})_{i,j} =
\alpha^{j(i-1)}$ ($0 \le i, j < n$), evaluated using integer exponents in a field $F$. -/
def shiftedVandermondeZpow {F : Type*} [Field F] (n : ℕ) (α : F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j : Fin n ↦ α ^ ((j : ℤ) * ((i : ℤ) - 1))

local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Counterexample to the literal shifted exponent $\alpha^{j(i-1)}$**: over $\mathbb{F}_{11}$
(`ZMod 11`) with $n = 2$ and primitive $2$-nd root of unity $\alpha = 10 = -1$, the literal
0-indexed matrix $(\mathbf{G}_\alpha^{\mathrm{shift}})_{i,j} = \alpha^{j(i-1)}$ fails both under
integer exponents (`shiftedVandermondeZpow`) and under natural-number subtraction to satisfy
$\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}} = n \mathbf{I}_n$. -/
theorem not_shiftedVandermonde_mul_eq_nsmul_one_zmod11 :
    IsPrimitiveRoot (10 : ZMod 11) 2 ∧ (10 : ZMod 11)⁻¹ = 10 ∧
      shiftedVandermondeZpow 2 (10 : ZMod 11) * shiftedVandermondeZpow 2 (10 : ZMod 11)⁻¹ ≠
        (2 : ZMod 11) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 11)) ∧
      (Matrix.of fun i j : Fin 2 ↦ (10 : ZMod 11) ^ ((j : ℕ) * ((i : ℕ) - 1))) *
        (Matrix.of fun i j : Fin 2 ↦ ((10 : ZMod 11)⁻¹) ^ ((j : ℕ) * ((i : ℕ) - 1))) ≠
        (2 : ZMod 11) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 11)) := by
  have hprim : IsPrimitiveRoot (10 : ZMod 11) 2 := by
    refine ⟨by decide, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hmod : l % 2 = 1 := Nat.mod_two_ne_zero.mp fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hpow : (10 : ZMod 11) ^ l = 10 := by
      rw [← Nat.div_add_mod l 2, pow_add, pow_mul, show (10 : ZMod 11) ^ 2 = 1 by decide,
        one_pow, one_mul, hmod, pow_one]
    rw [hpow] at hl
    revert hl
    decide
  have hinv : (10 : ZMod 11)⁻¹ = 10 :=
    inv_eq_of_mul_eq_one_right (by decide : (10 : ZMod 11) * 10 = 1)
  refine ⟨hprim, hinv, fun hz ↦ ?_, fun hn ↦ ?_⟩
  · have h00 := congrFun (congrFun hz 0) 0
    rw [hinv] at h00
    simp only [shiftedVandermondeZpow, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, zpow_zero, inv_one,
      zero_sub, mul_neg, mul_one, zpow_neg, zpow_one, hinv, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul] at h00
    revert h00
    decide
  · rw [hinv] at hn
    have h01 := congrFun (congrFun hn 0) 1
    revert h01
    decide

end VandermondeDFT

/-! ### Section III-A & III-B1: Reed–Solomon Encoding, Error Interpolation, and Equations (1)–(3) -/

section ReedSolomonDFT

/-- Zero-pad a length-$k$ message vector $\bm{f} = (f_0, \ldots, f_{k-1}) \in R^k$ to a length-$n$
vector $\tilde{\bm{f}} = (f_0, \ldots, f_{k-1}, 0, \ldots, 0) \in R^n$. -/
def padMessage {R : Type*} [Zero R] (k n : ℕ) (f : Fin k → R) : Fin n → R :=
  fun i ↦ if h : (i : ℕ) < k then f ⟨i, h⟩ else 0

/-- Defining equation for `padMessage`. -/
theorem padMessage_def {R : Type*} [Zero R] (k n : ℕ) (f : Fin k → R) :
    padMessage k n f = fun i : Fin n ↦ if h : (i : ℕ) < k then f ⟨i, h⟩ else 0 := rfl

/-- On coordinates $i < k$, `padMessage k n f i` equals $f_i$. -/
@[simp]
theorem padMessage_apply_of_lt {R : Type*} [Zero R] {k n : ℕ} (f : Fin k → R) {i : Fin n}
    (hi : (i : ℕ) < k) :
    padMessage k n f i = f ⟨i, hi⟩ := by
  simp [padMessage_def, hi]

/-- On tail coordinates $k \le i$, `padMessage k n f i` is $0$. -/
@[simp]
theorem padMessage_apply_of_le {R : Type*} [Zero R] {k n : ℕ} (f : Fin k → R) {i : Fin n}
    (hi : k ≤ (i : ℕ)) :
    padMessage k n f i = 0 := by
  have hnot : ¬ ((i : ℕ) < k) := not_lt.mpr hi
  simp [padMessage_def, hnot]

/-- Zero-padding the zero message produces the zero vector. -/
@[simp]
theorem padMessage_zero {R : Type*} [Zero R] (k n : ℕ) :
    padMessage k n (0 : Fin k → R) = 0 := by
  ext i
  simp [padMessage_def]

/-- `padMessage` is additive. -/
theorem padMessage_add {R : Type*} [AddZeroClass R] (k n : ℕ) (f₁ f₂ : Fin k → R) :
    padMessage k n (f₁ + f₂) = padMessage k n f₁ + padMessage k n f₂ := by
  ext i
  by_cases hi : (i : ℕ) < k <;> simp [padMessage_def, hi]

/-- `padMessage` commutes with scalar multiplication. -/
theorem padMessage_smul {S R : Type*} [Zero R] [SMulZeroClass S R] (k n : ℕ) (c : S)
    (f : Fin k → R) :
    padMessage k n (c • f) = c • padMessage k n f := by
  ext i
  by_cases hi : (i : ℕ) < k <;> simp [padMessage_def, hi]

/-- When $k \le n$, the $m$-th coefficient of `Matrix.circulantPoly (padMessage k n f)` is $f_m$
for $m < k$ and $0$ otherwise. -/
theorem coeff_circulantPoly_padMessage {R : Type*} [Semiring R] {k n : ℕ} (hk : k ≤ n)
    (f : Fin k → R) (m : ℕ) :
    (Matrix.circulantPoly (padMessage k n f)).coeff m =
      if h : m < k then f ⟨m, h⟩ else 0 := by
  rw [Matrix.coeff_circulantPoly]
  by_cases hmk : m < k
  · have hmn : m < n := lt_of_lt_of_le hmk hk
    simp [hmn, hmk]
  · by_cases hmn : m < n
    · rw [dite_eq_left hmn, dite_eq_right hmk]
      exact padMessage_apply_of_le f (not_lt.mp hmk)
    · simp [hmn, hmk]

/-- When $k \le n$, the representer polynomial of `padMessage k n f` agrees with the representer
polynomial of `f`. -/
theorem circulantPoly_padMessage_eq_of_le {R : Type*} [Semiring R] {k n : ℕ} (hk : k ≤ n)
    (f : Fin k → R) :
    Matrix.circulantPoly (padMessage k n f) = Matrix.circulantPoly f := by
  ext m
  rw [coeff_circulantPoly_padMessage hk, Matrix.coeff_circulantPoly]

/-- For every message vector $f : \mathrm{Fin}\ k \to R$, the representer polynomial of
`padMessage k n f` belongs to `Polynomial.degreeLT R k`. -/
theorem circulantPoly_padMessage_mem_degreeLT {R : Type*} [Semiring R] (k n : ℕ)
    (f : Fin k → R) :
    Matrix.circulantPoly (padMessage k n f) ∈ Polynomial.degreeLT R k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Matrix.coeff_circulantPoly]
  by_cases hmn : m < n
  · rw [dite_eq_left hmn, padMessage_apply_of_le f hm]
  · rw [dite_eq_right hmn]

/-- Discrete Fourier Transform (DFT) encoding $\bm{v} \mapsto \bm{v} \cdot \mathbf{G}_\alpha$ of a
length-$n$ coefficient vector $\bm{v} \in R^n$. -/
def dftEncode {R : Type*} [CommRing R] (n : ℕ) (α : R) (v : Fin n → R) : Fin n → R :=
  v ᵥ* dftVandermonde n α

/-- Defining equation for `dftEncode`. -/
theorem dftEncode_def {R : Type*} [CommRing R] (n : ℕ) (α : R) (v : Fin n → R) :
    dftEncode n α v = v ᵥ* dftVandermonde n α := rfl

/-- The $j$-th component of `dftEncode n α v` equals the evaluation of the representer polynomial
`Matrix.circulantPoly v` at $\alpha^j$. -/
theorem dftEncode_apply_eq_eval_circulantPoly {R : Type*} [CommRing R] (n : ℕ) (α : R)
    (v : Fin n → R) (j : Fin n) :
    dftEncode n α v j = (Matrix.circulantPoly v).eval (α ^ (j : ℕ)) := by
  rw [dftEncode_def, Matrix.vecMul_apply, dotProduct, Matrix.eval_circulantPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.col_apply, dftVandermonde_apply, ← pow_mul, mul_comm (j : ℕ) (i : ℕ)]

/-- `dftEncode` maps the zero vector to the zero vector. -/
@[simp]
theorem dftEncode_zero {R : Type*} [CommRing R] (n : ℕ) (α : R) :
    dftEncode n α (0 : Fin n → R) = 0 := by
  simp [dftEncode_def]

/-- `dftEncode` is additive: $(\bm{u} + \bm{v}) \cdot \mathbf{G}_\alpha =
\bm{u} \cdot \mathbf{G}_\alpha + \bm{v} \cdot \mathbf{G}_\alpha$. -/
theorem dftEncode_add {R : Type*} [CommRing R] (n : ℕ) (α : R) (u v : Fin n → R) :
    dftEncode n α (u + v) = dftEncode n α u + dftEncode n α v :=
  Matrix.add_vecMul (dftVandermonde n α) u v

/-- `dftEncode` commutes with scalar multiplication. -/
theorem dftEncode_smul {R : Type*} [CommRing R] (n : ℕ) (α : R) (c : R) (v : Fin n → R) :
    dftEncode n α (c • v) = c • dftEncode n α v :=
  Matrix.smul_vecMul c v (dftVandermonde n α)

/-- Reed–Solomon encoding $\bm{c} = \tilde{\bm{f}} \cdot \mathbf{G}_\alpha$ of a message vector
$\bm{f} \in R^k$ obtained by zero-padding $\bm{f}$ to length $n$ and multiplying by the
Vandermonde–DFT matrix $\mathbf{G}_\alpha$. -/
def rsEncodeVec {R : Type*} [CommRing R] (k n : ℕ) (α : R) (f : Fin k → R) : Fin n → R :=
  dftEncode n α (padMessage k n f)

/-- Defining equation for `rsEncodeVec`. -/
theorem rsEncodeVec_def {R : Type*} [CommRing R] (k n : ℕ) (α : R) (f : Fin k → R) :
    rsEncodeVec k n α f = dftEncode n α (padMessage k n f) := rfl

/-- The $j$-th coordinate of `rsEncodeVec k n α f` is the evaluation of
`Matrix.circulantPoly (padMessage k n f)` at $\alpha^j$. -/
theorem rsEncodeVec_apply_eq_eval_circulantPoly_padMessage {R : Type*} [CommRing R] (k n : ℕ)
    (α : R) (f : Fin k → R) (j : Fin n) :
    rsEncodeVec k n α f j = (Matrix.circulantPoly (padMessage k n f)).eval (α ^ (j : ℕ)) :=
  dftEncode_apply_eq_eval_circulantPoly n α (padMessage k n f) j

/-- When $k \le n$, the $j$-th coordinate of `rsEncodeVec k n α f` is the evaluation of the
message polynomial $f(x) = \sum_{i=0}^{k-1} f_i x^i$ (`Matrix.circulantPoly f`) at $\alpha^j$. -/
theorem rsEncodeVec_apply_eq_eval_circulantPoly {R : Type*} [CommRing R] {k n : ℕ} (hk : k ≤ n)
    (α : R) (f : Fin k → R) (j : Fin n) :
    rsEncodeVec k n α f j = (Matrix.circulantPoly f).eval (α ^ (j : ℕ)) := by
  rw [rsEncodeVec_apply_eq_eval_circulantPoly_padMessage, circulantPoly_padMessage_eq_of_le hk]

/-- The geometric evaluation locus $\mathcal{A} = (\alpha^0, \alpha^1, \ldots, \alpha^{n-1})$
indexed by $\mathrm{Fin}\ n$. -/
def evalPoints {R : Type*} [Monoid R] (n : ℕ) (α : R) : Fin n → R :=
  fun j ↦ α ^ (j : ℕ)

/-- Defining equation for `evalPoints`. -/
theorem evalPoints_def {R : Type*} [Monoid R] (n : ℕ) (α : R) :
    evalPoints n α = fun j : Fin n ↦ α ^ (j : ℕ) := rfl

/-- Coordinate evaluation of `evalPoints`. -/
@[simp, grind =]
theorem evalPoints_apply {R : Type*} [Monoid R] (n : ℕ) (α : R) (j : Fin n) :
    evalPoints n α j = α ^ (j : ℕ) := rfl

/-- Over any commutative monoid $R$, if $\alpha$ is a primitive $n$-th root of unity, then the
evaluation points $\alpha^0, \ldots, \alpha^{n-1}$ are pairwise distinct. -/
theorem injective_evalPoints {R : Type*} [CommMonoid R] {n : ℕ} {α : R}
    (hα : IsPrimitiveRoot α n) :
    Function.Injective (evalPoints n α) := by
  intro i j hij
  exact Fin.ext (hα.pow_inj i.isLt j.isLt hij)

/-- Every Reed–Solomon DFT codeword `rsEncodeVec k n α f` belongs to the canonical Reed–Solomon
evaluation code `TauCeti.reedSolomonCode (evalPoints n α) k`. -/
theorem rsEncodeVec_mem_reedSolomonCode {F : Type*} [Field F] (k n : ℕ) (α : F)
    (f : Fin k → F) :
    rsEncodeVec k n α f ∈ TauCeti.reedSolomonCode (evalPoints n α) k := by
  rw [TauCeti.mem_reedSolomonCode]
  refine ⟨Matrix.circulantPoly (padMessage k n f),
    circulantPoly_padMessage_mem_degreeLT k n f, fun j ↦ ?_⟩
  rw [evalPoints_apply, ← rsEncodeVec_apply_eq_eval_circulantPoly_padMessage]

/-- **Equivalence between `rsEncodeVec` and `TauCeti.reedSolomonCode`**: when $k \le n$ over a
field $F$, a word $c \in F^n$ belongs to `TauCeti.reedSolomonCode (evalPoints n α) k` if and only
if $c = \tilde{\bm{f}} \cdot \mathbf{G}_\alpha$ (`rsEncodeVec k n α f`) for some message vector
$\bm{f} \in F^k$. -/
theorem mem_reedSolomonCode_iff_exists_rsEncodeVec {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (α : F) (c : Fin n → F) :
    c ∈ TauCeti.reedSolomonCode (evalPoints n α) k ↔
      ∃ f : Fin k → F, rsEncodeVec k n α f = c := by
  constructor
  · intro hc
    obtain ⟨P, hPdeg, hPeval⟩ := TauCeti.mem_reedSolomonCode.mp hc
    let f : Fin k → F := fun i ↦ P.coeff (i : ℕ)
    have hpoly : Matrix.circulantPoly (padMessage k n f) = P := by
      ext m
      rw [coeff_circulantPoly_padMessage hk]
      by_cases hmk : m < k
      · simp [hmk, f]
      · rw [dite_eq_right hmk]
        rw [Polynomial.mem_degreeLT] at hPdeg
        exact (Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hPdeg (Nat.cast_le.mpr (not_lt.mp hmk)))).symm
    refine ⟨f, ?_⟩
    ext j
    rw [rsEncodeVec_apply_eq_eval_circulantPoly_padMessage, hpoly, ← evalPoints_apply, hPeval j]
  · rintro ⟨f, rfl⟩
    exact rsEncodeVec_mem_reedSolomonCode k n α f

/-- When $\alpha \in F$ is a primitive $n$-th root of unity and $k \le n$, the Reed–Solomon code
`TauCeti.reedSolomonCode (evalPoints n α) k` has dimension $k$. -/
theorem finrank_reedSolomonCode_evalPoints {F : Type*} [Field F] {k n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (hk : k ≤ n) :
    Module.finrank F (TauCeti.reedSolomonCode (evalPoints n α) k) = k := by
  simpa using TauCeti.finrank_reedSolomonCode (injective_evalPoints hα)
    (by simpa [Fintype.card_fin] using hk)

/-- When $\alpha \in F$ is a primitive $n$-th root of unity and $1 \le k \le n$, the Reed–Solomon
code `TauCeti.reedSolomonCode (evalPoints n α) k` has minimum Hamming distance $n - k + 1$. -/
theorem hammingMinDist_reedSolomonCode_evalPoints {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} {α : F} (hα : IsPrimitiveRoot α n) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (TauCeti.reedSolomonCode (evalPoints n α) k : Set (Fin n → F)).hammingMinDist =
      n - k + 1 := by
  simpa [Fintype.card_fin] using
    TauCeti.hammingMinDist_reedSolomonCode (injective_evalPoints hα) hk1
      (by simpa [Fintype.card_fin] using hk)

/-- When $\alpha \in F$ is a primitive $n$-th root of unity and $1 \le k \le n$, the Reed–Solomon
code `TauCeti.reedSolomonCode (evalPoints n α) k` is Maximum Distance Separable
(`TauCeti.IsMDS`). -/
theorem isMDS_reedSolomonCode_evalPoints {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} {α : F} (hα : IsPrimitiveRoot α n) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    TauCeti.IsMDS (TauCeti.reedSolomonCode (evalPoints n α) k) :=
  TauCeti.isMDS_reedSolomonCode (injective_evalPoints hα) hk1
    (by simpa [Fintype.card_fin] using hk)

/-- Inverse Discrete Fourier Transform (IDFT) $\bm{r} \mapsto \bm{r} \cdot \mathbf{G}_\alpha^{-1}$
over a field $F$. -/
noncomputable def idftDecode {F : Type*} [Field F] (n : ℕ) (α : F) (r : Fin n → F) : Fin n → F :=
  r ᵥ* (dftVandermonde n α)⁻¹

/-- Defining equation for `idftDecode`. -/
theorem idftDecode_def {F : Type*} [Field F] (n : ℕ) (α : F) (r : Fin n → F) :
    idftDecode n α r = r ᵥ* (dftVandermonde n α)⁻¹ := rfl

/-- `idftDecode` is additive. -/
theorem idftDecode_add {F : Type*} [Field F] (n : ℕ) (α : F) (r₁ r₂ : Fin n → F) :
    idftDecode n α (r₁ + r₂) = idftDecode n α r₁ + idftDecode n α r₂ :=
  Matrix.add_vecMul (dftVandermonde n α)⁻¹ r₁ r₂

/-- Explicit formula $\bm{r} \cdot \mathbf{G}_\alpha^{-1} = n^{-1} (\bm{r} \cdot
\mathbf{G}_{\alpha^{-1}})$ when $\alpha$ is a primitive $n$-th root of unity and $(n : F) \ne 0$. -/
theorem idftDecode_eq_smul_vecMul_inv {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (hn : (n : F) ≠ 0) (r : Fin n → F) :
    idftDecode n α r = (n : F)⁻¹ • (r ᵥ* dftVandermonde n α⁻¹) := by
  rw [idftDecode_def, dftVandermonde_inv hα hn, Matrix.vecMul_smul]

/-- **IDFT is a left inverse to DFT**: when $\alpha \in F$ is a primitive $n$-th root of unity,
$(\bm{v} \cdot \mathbf{G}_\alpha) \cdot \mathbf{G}_\alpha^{-1} = \bm{v}$. -/
@[simp]
theorem idftDecode_dftEncode {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (v : Fin n → F) :
    idftDecode n α (dftEncode n α v) = v := by
  rw [idftDecode_def, dftEncode_def, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (isUnit_det_dftVandermonde hα), Matrix.vecMul_one]

/-- **IDFT is a right inverse to DFT**: when $\alpha \in F$ is a primitive $n$-th root of unity,
$(\bm{r} \cdot \mathbf{G}_\alpha^{-1}) \cdot \mathbf{G}_\alpha = \bm{r}$. -/
@[simp]
theorem dftEncode_idftDecode {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (r : Fin n → F) :
    dftEncode n α (idftDecode n α r) = r := by
  rw [dftEncode_def, idftDecode_def, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_det_dftVandermonde hα), Matrix.vecMul_one]

/-- Uniqueness of error interpolation coefficients: for a primitive $n$-th root of unity
$\alpha \in F$ and any error vector $\bm{e} \in F^n$, $\tilde{\bm{g}} = \bm{e} \cdot
\mathbf{G}_\alpha^{-1}$ is the unique coefficient vector satisfying
$\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$. -/
theorem eq_idftDecode_iff_dftEncode_eq {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (g e : Fin n → F) :
    g = idftDecode n α e ↔ dftEncode n α g = e := by
  constructor
  · rintro rfl
    exact dftEncode_idftDecode hα e
  · rintro rfl
    exact (idftDecode_dftEncode hα g).symm

/-- **Channel received word factorization**:
$\bm{r} = \bm{c} + \bm{e} = \tilde{\bm{f}} \cdot \mathbf{G}_\alpha + \tilde{\bm{g}} \cdot
\mathbf{G}_\alpha = (\tilde{\bm{f}} + \tilde{\bm{g}}) \cdot \mathbf{G}_\alpha$. -/
theorem receivedWord_eq_dftEncode_add {R : Type*} [CommRing R] (k n : ℕ) (α : R)
    (f : Fin k → R) (g : Fin n → R) :
    rsEncodeVec k n α f + dftEncode n α g = dftEncode n α (padMessage k n f + g) := by
  rw [rsEncodeVec_def, ← dftEncode_add]

/-- **IDFT of the received word**: when $\alpha \in F$ is a primitive $n$-th root of unity,
$\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1} = \tilde{\bm{f}} + \tilde{\bm{g}}$. -/
theorem idftDecode_receivedWord_eq_add {F : Type*} [Field F] {k n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (f : Fin k → F) (g : Fin n → F) :
    idftDecode n α (rsEncodeVec k n α f + dftEncode n α g) = padMessage k n f + g := by
  rw [receivedWord_eq_dftEncode_add, idftDecode_dftEncode hα]

/-- **Coordinate decomposition of $\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1}$ on message
indices $i < k$**: $\beta_i = f_i + g_i$. -/
theorem idftDecode_receivedWord_apply_of_lt {F : Type*} [Field F] {k n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (f : Fin k → F) (g : Fin n → F) {i : Fin n} (hi : (i : ℕ) < k) :
    idftDecode n α (rsEncodeVec k n α f + dftEncode n α g) i = f ⟨i, hi⟩ + g i := by
  rw [idftDecode_receivedWord_eq_add hα, Pi.add_apply, padMessage_apply_of_lt f hi]

/-- **Known-tail extraction of $\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1}$ on parity indices
$k \le i < n$**: $\beta_i = g_i$. -/
theorem idftDecode_receivedWord_apply_of_le {F : Type*} [Field F] {k n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (f : Fin k → F) (g : Fin n → F) {i : Fin n} (hi : k ≤ (i : ℕ)) :
    idftDecode n α (rsEncodeVec k n α f + dftEncode n α g) i = g i := by
  rw [idftDecode_receivedWord_eq_add hα, Pi.add_apply, padMessage_apply_of_le f hi, zero_add]

end ReedSolomonDFT

/-! ### Section III-B1: Circulant Matrix (Definition 1) and König–Rado's Theorem (Theorem 2) -/

section KonigRado

/-- The $d \times d$ right-shift **circulant matrix** associated with a vector
$\bm{a} = (a_0, \ldots, a_{d-1}) \in R^d$, where each row is the right circular shift of the row
above so that entry $(i, j)$ is $a_{(j - i) \bmod d}$. -/
def circulantMatrix {R : Type*} {d : ℕ} (a : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.rowCirculant a

/-- Defining equation for `circulantMatrix`. -/
theorem circulantMatrix_def {R : Type*} {d : ℕ} (a : Fin d → R) :
    circulantMatrix a = Matrix.rowCirculant a := rfl

/-- Entry formula $(\mathbf{A})_{i,j} = a_{j - i}$ for `circulantMatrix`. -/
@[simp, grind =]
theorem circulantMatrix_apply {R : Type*} {d : ℕ} (a : Fin d → R) (i j : Fin d) :
    circulantMatrix a i j = a (j - i) := rfl

/-- The finset of **nonzero roots** of a polynomial $p \in F[X]$ in a finite field $F$. -/
def nonzeroRoots {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : F[X]) : Finset F :=
  (Finset.univ.erase 0).filter fun x ↦ p.eval x = 0

/-- Defining equation for `nonzeroRoots`. -/
theorem nonzeroRoots_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : F[X]) :
    nonzeroRoots p = (Finset.univ.erase 0).filter fun x ↦ p.eval x = 0 := rfl

/-- An element $x \in F$ belongs to `nonzeroRoots p` if and only if $x \ne 0$ and $p(x) = 0$. -/
@[simp, grind =]
theorem mem_nonzeroRoots {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : F[X]} {x : F} :
    x ∈ nonzeroRoots p ↔ x ≠ 0 ∧ p.eval x = 0 := by
  simp [nonzeroRoots_def]

/-- For a nonzero polynomial $p \in F[X]$, `nonzeroRoots p` coincides with
`p.roots.toFinset.erase 0`. -/
theorem nonzeroRoots_eq_roots_toFinset_erase_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : F[X]} (hp : p ≠ 0) :
    nonzeroRoots p = p.roots.toFinset.erase 0 := by
  ext x
  simp [mem_nonzeroRoots, Polynomial.mem_roots hp]

/-- Private helper: if a polynomial $p \in F[X]$ vanishes at every point of a finset
$S \subseteq F$, then $\prod_{x \in S} (X - C x)$ divides $p$. -/
private lemma prod_X_sub_C_dvd_of_forall_eval_eq_zero {F : Type*} [Field F]
    (S : Finset F) {p : F[X]} (hp : ∀ x ∈ S, p.eval x = 0) :
    (∏ x ∈ S, (Polynomial.X - Polynomial.C x)) ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : Polynomial.X - Polynomial.C a ∣ p :=
      Polynomial.dvd_iff_isRoot.mpr (hp a (Finset.mem_insert_self a s))
    have hs_dvd : (∏ x ∈ s, (Polynomial.X - Polynomial.C x)) ∣ p :=
      ih fun x hx ↦ hp x (Finset.mem_insert_of_mem hx)
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
        (∏ x ∈ s, (Polynomial.X - Polynomial.C x)) := by
      refine IsCoprime.prod_right fun x hx ↦ ?_
      have hax : a ≠ x := fun h ↦ ha (h ▸ hx)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hax).isUnit
    exact hcop.mul_dvd ha_dvd hs_dvd

/-- Private helper: the product $\prod_{x \in S} (X - C x)$ is monic of degree `S.card`. -/
private lemma monic_and_natDegree_prod_X_sub_C {F : Type*} [Field F] (S : Finset F) :
    (∏ x ∈ S, (Polynomial.X - Polynomial.C x)).Monic ∧
      (∏ x ∈ S, (Polynomial.X - Polynomial.C x)).natDegree = S.card := by
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun x _ ↦ Polynomial.monic_X_sub_C x, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ ↦ Polynomial.monic_X_sub_C x]
  simp

/-- Over a finite field $F$ of size $q$, the polynomial $X^{q-1} - 1$ splits as the product of
$(X - C x)$ over all nonzero elements $x \in F^\times$. -/
theorem X_pow_card_sub_one_sub_one_eq_prod {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]) =
      ∏ x ∈ Finset.univ.erase (0 : F), (Polynomial.X - Polynomial.C x) := by
  set S : Finset F := Finset.univ.erase (0 : F)
  set P : F[X] := Polynomial.X ^ (Fintype.card F - 1) - 1
  set Q : F[X] := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
  have hq_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hP_monic : P.Monic := by
    simpa [P] using Polynomial.monic_X_pow_sub_C (1 : F) hq_pos.ne'
  have hP_deg : P.natDegree = Fintype.card F - 1 := by
    simpa [P] using Polynomial.natDegree_X_pow_sub_C (n := Fintype.card F - 1) (a := (1 : F))
  have ⟨hQ_monic, hQ_deg⟩ := monic_and_natDegree_prod_X_sub_C S
  change Q.natDegree = S.card at hQ_deg
  have hS_card : S.card = Fintype.card F - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : F))]
  have hdvd : Q ∣ P := by
    refine prod_X_sub_C_dvd_of_forall_eval_eq_zero S fun x hx ↦ ?_
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    simp [P, FiniteField.pow_card_sub_one_eq_one x hx0]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hQ_monic hP_monic hdvd (by omega)

/-- Over a finite field $F$ of size $q$, the monic normalized greatest common divisor of any
polynomial $p \in F[X]$ with $X^{q-1} - 1$ is the product $\prod_{x \in \mathrm{nonzeroRoots}(p)}
(X - C x)$. -/
theorem normalize_gcd_X_pow_card_sub_one_eq_prod_nonzeroRoots
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : F[X]) :
    normalize (EuclideanDomain.gcd p (Polynomial.X ^ (Fintype.card F - 1) - 1)) =
      ∏ x ∈ nonzeroRoots p, (Polynomial.X - Polynomial.C x) := by
  set S : Finset F := Finset.univ.erase (0 : F)
  set P : F[X] := Polynomial.X ^ (Fintype.card F - 1) - 1
  set A : F[X] := ∏ x ∈ nonzeroRoots p, (Polynomial.X - Polynomial.C x)
  set B : F[X] := ∏ x ∈ S.filter (fun x ↦ ¬ p.eval x = 0), (Polynomial.X - Polynomial.C x)
  set d : F[X] := EuclideanDomain.gcd p P
  have hAB : A * B = P := by
    dsimp only [P]
    rw [X_pow_card_sub_one_sub_one_eq_prod]
    exact Finset.prod_filter_mul_prod_filter_not S (fun x ↦ p.eval x = 0)
      (fun x ↦ Polynomial.X - Polynomial.C x)
  have hA_dvd_p : A ∣ p :=
    prod_X_sub_C_dvd_of_forall_eval_eq_zero (nonzeroRoots p) fun x hx ↦
      (mem_nonzeroRoots.mp hx).2
  have hA_dvd_P : A ∣ P := ⟨B, hAB.symm⟩
  have hA_dvd_d : A ∣ d := EuclideanDomain.dvd_gcd hA_dvd_p hA_dvd_P
  have hcop_pB : IsCoprime p B := by
    refine IsCoprime.prod_right fun x hx ↦ ?_
    have hx_eval : p.eval x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hnot_dvd : ¬ (Polynomial.X - Polynomial.C x ∣ p) := by
      rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    exact ((Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.mpr hnot_dvd).symm
  have hcop_dB : IsCoprime d B := by
    obtain ⟨u, v, huv⟩ := hcop_pB
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left p P
    refine ⟨u * q, v, ?_⟩
    calc u * q * d + v * B = u * (d * q) + v * B := by ring
      _ = u * p + v * B := by rw [← hq]
      _ = 1 := huv
  have hd_dvd_BA : d ∣ B * A := by
    rw [mul_comm, hAB]
    exact EuclideanDomain.gcd_dvd_right p P
  have hd_dvd_A : d ∣ A := hcop_dB.dvd_of_dvd_mul_left hd_dvd_BA
  have hA_monic : A.Monic := (monic_and_natDegree_prod_X_sub_C (nonzeroRoots p)).1
  rw [normalize_eq_normalize hd_dvd_A hA_dvd_d, hA_monic.normalize_eq_self]

/-- Symmetric argument-order form of `normalize_gcd_X_pow_card_sub_one_eq_prod_nonzeroRoots` for
$\gcd(X^{q-1} - 1, p)$. -/
theorem normalize_gcd_X_pow_card_sub_one_left_eq_prod_nonzeroRoots
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : F[X]) :
    normalize (EuclideanDomain.gcd (Polynomial.X ^ (Fintype.card F - 1) - 1) p) =
      ∏ x ∈ nonzeroRoots p, (Polynomial.X - Polynomial.C x) := by
  set P : F[X] := Polynomial.X ^ (Fintype.card F - 1) - 1
  have hd1 : EuclideanDomain.gcd P p ∣ EuclideanDomain.gcd p P :=
    EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right P p) (EuclideanDomain.gcd_dvd_left P p)
  have hd2 : EuclideanDomain.gcd p P ∣ EuclideanDomain.gcd P p :=
    EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right p P) (EuclideanDomain.gcd_dvd_left p P)
  rw [normalize_eq_normalize hd1 hd2, normalize_gcd_X_pow_card_sub_one_eq_prod_nonzeroRoots]

/-- Over a finite field $F$ of size $q$, the degree of $\gcd(p, X^{q-1} - 1)$ equals the number of
nonzero roots of $p$ in $F$. -/
theorem natDegree_gcd_X_pow_card_sub_one_eq_card_nonzeroRoots
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : F[X]) :
    (EuclideanDomain.gcd p (Polynomial.X ^ (Fintype.card F - 1) - 1)).natDegree =
      (nonzeroRoots p).card := by
  rw [← Polynomial.natDegree_normalize, normalize_gcd_X_pow_card_sub_one_eq_prod_nonzeroRoots,
    (monic_and_natDegree_prod_X_sub_C (nonzeroRoots p)).2]

/-- **König–Rado's theorem (exact rank formula)**: over a finite field $F$ of size $q$ with
$n = q - 1$, for any vector $\bm{a} = (a_0, \ldots, a_{q-2}) \in F^n$ with associated polynomial
$a(x) = \sum_{j=0}^{q-2} a_j x^j$ (`Matrix.circulantPoly a`), the rank of the circulant matrix
`circulantMatrix a` equals $(q - 1) - |\mathrm{nonzeroRoots}(a(x))|$. -/
theorem konig_rado_rank_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) (a : Fin n → F) :
    (circulantMatrix a).rank =
      (Fintype.card F - 1) - (nonzeroRoots (Matrix.circulantPoly a)).card := by
  subst hn
  rw [circulantMatrix_def, Matrix.rank_rowCirculant_eq_sub_natDegree_gcd,
    natDegree_gcd_X_pow_card_sub_one_eq_card_nonzeroRoots]

/-- **König–Rado's theorem (bidirectional rank characterization)**: over a finite field $F$ of size
$q$ with $n = q - 1$, for any vector $\bm{a} \in F^n$ and any $\tau \le q - 1$, the circulant
matrix `circulantMatrix a` has rank $\tau$ if and only if the number of nonzero roots of
$a(x) = \sum_{j=0}^{q-2} a_j x^j$ in $F$ is $q - 1 - \tau$. -/
theorem konig_rado_rank_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) (a : Fin n → F) {τ : ℕ} (hτ : τ ≤ Fintype.card F - 1) :
    (circulantMatrix a).rank = τ ↔
      (nonzeroRoots (Matrix.circulantPoly a)).card = Fintype.card F - 1 - τ := by
  have hle : (nonzeroRoots (Matrix.circulantPoly a)).card ≤ Fintype.card F - 1 := by
    calc (nonzeroRoots (Matrix.circulantPoly a)).card
        ≤ (Finset.univ.erase (0 : F)).card := Finset.card_filter_le _ _
      _ = Fintype.card F - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : F))]
  rw [konig_rado_rank_eq hn a]
  omega

/-! ### Error Interpolation Polynomial Roots and Circulant Rank -/

/-- When $n = q - 1$ and $\alpha \in F$ is a primitive $n$-th root of unity, the image of
`evalPoints n α` is the full set of nonzero field elements $F \setminus \{0\}$. -/
theorem image_evalPoints_eq_univ_erase_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) :
    Finset.image (evalPoints n α) Finset.univ = Finset.univ.erase (0 : F) := by
  have hn_pos : 0 < n := by
    rw [hn]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hα0 : α ≠ 0 := hα.ne_zero hn_pos.ne'
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨pow_ne_zero (j : ℕ) hα0, Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injective _ (injective_evalPoints hα), Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hn]

/-- **Number of nonzero roots of the error interpolation polynomial**: when $n = q - 1$ and
$\alpha \in F$ is a primitive $n$-th root of unity, for any coefficient vector
$\tilde{\bm{g}} \in F^n$ with encoded error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$
(`dftEncode n α g`) of Hamming weight $t = \mathrm{hammingNorm}(\bm{e})$, the polynomial
$\tilde{g}(x) = \sum_{j=0}^{n-1} g_j x^j$ has exactly $n - t$ nonzero roots in $F$. -/
theorem card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F) :
    (nonzeroRoots (Matrix.circulantPoly g)).card = n - hammingNorm (dftEncode n α g) := by
  have himg := image_evalPoints_eq_univ_erase_zero hn hα
  have hfilter : nonzeroRoots (Matrix.circulantPoly g) =
      Finset.image (evalPoints n α)
        (Finset.univ.filter fun j : Fin n ↦ dftEncode n α g j = 0) := by
    rw [nonzeroRoots_def, ← himg, Finset.filter_image]
    refine congrArg (Finset.image (evalPoints n α)) (Finset.filter_congr fun j _ ↦ ?_)
    rw [evalPoints_apply, ← dftEncode_apply_eq_eval_circulantPoly]
  rw [hfilter, Finset.card_image_of_injective _ (injective_evalPoints hα)]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun j : Fin n ↦ dftEncode n α g j = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hwt : hammingNorm (dftEncode n α g) =
      (Finset.univ.filter fun j : Fin n ↦ ¬ dftEncode n α g j = 0).card := rfl
  rw [← hwt] at hpart
  omega

/-- **Rank of the error circulant matrix $\tilde{\mathbf{G}}$**: when $n = q - 1$ and
$\alpha \in F$ is a primitive $n$-th root of unity, for any coefficient vector
$\tilde{\bm{g}} \in F^n$, the rank of the circulant matrix $\tilde{\mathbf{G}} =
\mathrm{circulantMatrix}(\tilde{\bm{g}})$ equals the Hamming weight $t$ of the error vector
$\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$. -/
theorem rank_circulantMatrix_eq_hammingNorm
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F) :
    (circulantMatrix g).rank = hammingNorm (dftEncode n α g) := by
  have hle : hammingNorm (dftEncode n α g) ≤ n := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := dftEncode n α g)
  rw [konig_rado_rank_eq hn g, ← hn, card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm hn hα g]
  omega

end KonigRado

end Papers.arxiv_2307_00891
