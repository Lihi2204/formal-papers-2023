module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasha Ephremidze, Ilya Spitkovsky, "Random
   Generator of Orthogonal Matrices in Finite Fields", arXiv:2305.08167 (v1),
   https://arxiv.org/abs/2305.08167. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SymmetricLaurent
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Orthogonal Matrices and Laurent Polynomial Subsets

This module develops the orthogonal-matrix and Laurent-polynomial preliminaries used in
Ephremidze and Spitkovsky's finite-field orthogonal matrix construction.

## Main declarations

1. **Orthogonal matrices**: `IsOrthogonal`, `isOrthogonal_def`, `isOrthogonal_iff`,
   `isOrthogonal_iff_mem_orthogonalGroup`, `transpose_mul_self_of_isOrthogonal`,
   `isOrthogonal_reindex`.
2. **Laurent polynomial subsets**: `IsLaurentNonneg`, `isLaurentNonneg_iff_exists_toLaurent`,
   `IsLaurentNonpos`, `isLaurentNonpos_invert_iff`, `IsPolyDegLe`,
   `isPolyDegLe_iff_exists_toLaurent`, `coeff_T_mul_invert`, `T_mul_invert_mem_isPolyDegLe`,
   `evalOne_trunc_eq`, `IsLaurentNegDegLe`, `isLaurentNegDegLe_invert_iff`,
   `eq_C_coeff_zero_of_isLaurentNonneg_of_isLaurentNonpos`, `eq_C_of_isLaurentNonneg_of_invert`,
   `eq_C_of_isLaurentNonneg_of_evalOne`.

## Source correspondence

* `document.tex` (`arXiv:2305.08167v1`):
  * Section 2 (`\label{MMT}`): `IsOrthogonal`, `isOrthogonal_iff_mem_orthogonalGroup`,
    `transpose_mul_self_of_isOrthogonal`.
  * Section 2 (`\label{calP}`, `\label{pt}`): `IsLaurentNonneg`, `IsLaurentNonpos`,
    `IsPolyDegLe`, `IsLaurentNegDegLe`, and polynomial/inversion characterizations.
-/

@[expose] public section

open scoped BigOperators LaurentPolynomial Matrix

namespace Papers.arxiv_2305_08167

/-! ### 1. Orthogonal matrices -/

section OrthSemiring

variable {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]

/-- A square matrix `M` over a semiring `R` is orthogonal when `M * Mᵀ = 1`. -/
def IsOrthogonal (M : Matrix α α R) : Prop :=
  M * Mᵀ = 1

/-- Unfolding characterization of `IsOrthogonal`. -/
theorem isOrthogonal_def (M : Matrix α α R) : IsOrthogonal M ↔ M * Mᵀ = 1 :=
  Iff.rfl

/-- A square matrix `M` is orthogonal if and only if `M * Mᵀ = 1`. -/
@[simp, grind =]
theorem isOrthogonal_iff {M : Matrix α α R} : IsOrthogonal M ↔ M * Mᵀ = 1 :=
  Iff.rfl

/-- The identity matrix is orthogonal. -/
theorem isOrthogonal_one : IsOrthogonal (1 : Matrix α α R) := by
  rw [isOrthogonal_iff, Matrix.transpose_one, Matrix.mul_one]

/-- Reindexing rows and columns by the same equivalence preserves orthogonality. -/
theorem isOrthogonal_reindex {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    {M : Matrix α α R} : IsOrthogonal (M.reindex e e) ↔ IsOrthogonal M := by
  rw [isOrthogonal_iff, isOrthogonal_iff]
  have hmul : (M.reindex e e) * (M.reindex e e)ᵀ = (M * Mᵀ).reindex e e := by
    rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    rfl
  rw [hmul, ← Matrix.submatrix_one_equiv e.symm, ← Matrix.reindex_apply e e 1]
  exact (Matrix.reindex e e).injective.eq_iff

end OrthSemiring

section OrthCommRing

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- Over a commutative ring, `IsOrthogonal M` coincides with membership in
`Matrix.orthogonalGroup α R`. -/
theorem isOrthogonal_iff_mem_orthogonalGroup {M : Matrix α α R} :
    IsOrthogonal M ↔ M ∈ Matrix.orthogonalGroup α R := by
  rw [isOrthogonal_iff, Matrix.mem_orthogonalGroup_iff]

/-- Over a commutative ring, `M * Mᵀ = 1` implies `Mᵀ * M = 1`. -/
theorem transpose_mul_self_of_isOrthogonal {M : Matrix α α R} (hM : IsOrthogonal M) :
    Mᵀ * M = 1 :=
  (Matrix.mem_orthogonalGroup_iff' α R).mp (isOrthogonal_iff_mem_orthogonalGroup.mp hM)

/-- Dot-notation projection from `IsOrthogonal M` to `Mᵀ * M = 1`. -/
theorem IsOrthogonal.transpose_mul_self {M : Matrix α α R} (hM : IsOrthogonal M) :
    Mᵀ * M = 1 :=
  transpose_mul_self_of_isOrthogonal hM

/-- The transpose of an orthogonal matrix over a commutative ring is orthogonal. -/
theorem IsOrthogonal.transpose {M : Matrix α α R} (hM : IsOrthogonal M) : IsOrthogonal Mᵀ := by
  rw [isOrthogonal_iff, Matrix.transpose_transpose]
  exact transpose_mul_self_of_isOrthogonal hM

/-- A square matrix over a commutative ring is orthogonal iff its transpose is orthogonal. -/
theorem isOrthogonal_transpose_iff {M : Matrix α α R} : IsOrthogonal Mᵀ ↔ IsOrthogonal M :=
  ⟨fun h ↦ by simpa only [Matrix.transpose_transpose] using h.transpose, IsOrthogonal.transpose⟩

/-- The product of two orthogonal matrices over a commutative ring is orthogonal. -/
theorem IsOrthogonal.mul {M N : Matrix α α R} (hM : IsOrthogonal M) (hN : IsOrthogonal N) :
    IsOrthogonal (M * N) := by
  rw [isOrthogonal_iff] at hM hN ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, hN, Matrix.one_mul, hM]

/-- The determinant of an orthogonal matrix over a commutative ring squares to `1`. -/
theorem IsOrthogonal.det_sq_eq_one {M : Matrix α α R} (hM : IsOrthogonal M) : M.det ^ 2 = 1 := by
  have h := congrArg Matrix.det (isOrthogonal_iff.mp hM)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  exact h

end OrthCommRing

/-! ### 2. Laurent polynomial subsets -/

section LaurentSemiring

variable {R : Type*} [Semiring R]

/-- A Laurent polynomial `p` lies in `P⁺` when all coefficients at negative powers vanish. -/
def IsLaurentNonneg (p : R[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, k < 0 → p.coeff k = 0

/-- Unfolding characterization of `IsLaurentNonneg`. -/
theorem isLaurentNonneg_def (p : R[T;T⁻¹]) :
    IsLaurentNonneg p ↔ ∀ k : ℤ, k < 0 → p.coeff k = 0 :=
  Iff.rfl

/-- Characterization of `IsLaurentNonneg` via negative coefficients. -/
theorem isLaurentNonneg_iff {p : R[T;T⁻¹]} :
    IsLaurentNonneg p ↔ ∀ k : ℤ, k < 0 → p.coeff k = 0 :=
  Iff.rfl

/-- Coefficient extraction for negative exponents of a Laurent polynomial in `P⁺`. -/
theorem IsLaurentNonneg.coeff_eq_zero {p : R[T;T⁻¹]} (hp : IsLaurentNonneg p) {k : ℤ}
    (hk : k < 0) : p.coeff k = 0 :=
  hp k hk

/-- A Laurent polynomial lies in `P⁺` if and only if it is the image of an ordinary polynomial
under `Polynomial.toLaurent`. -/
theorem isLaurentNonneg_iff_exists_toLaurent {p : R[T;T⁻¹]} :
    IsLaurentNonneg p ↔ ∃ q : Polynomial R, q.toLaurent = p :=
  TauCeti.exists_toLaurent_eq_iff.symm

/-- The zero Laurent polynomial lies in `P⁺`. -/
@[simp]
theorem isLaurentNonneg_zero : IsLaurentNonneg (0 : R[T;T⁻¹]) := by
  intro k _
  simp

/-- The multiplicative identity `1` lies in `P⁺`. -/
@[simp]
theorem isLaurentNonneg_one : IsLaurentNonneg (1 : R[T;T⁻¹]) := by
  intro k hk
  rw [LaurentPolynomial.coeff_one, ite_eq_right]
  intro hk0
  omega

/-- Every constant Laurent polynomial `C r` lies in `P⁺`. -/
@[simp]
theorem isLaurentNonneg_C (r : R) : IsLaurentNonneg (LaurentPolynomial.C r) := by
  intro k hk
  rw [LaurentPolynomial.C_apply, ite_eq_right]
  intro hk0
  omega

/-- Every ordinary polynomial embeds into `P⁺` via `Polynomial.toLaurent`. -/
@[simp]
theorem isLaurentNonneg_toLaurent (q : Polynomial R) : IsLaurentNonneg q.toLaurent :=
  isLaurentNonneg_iff_exists_toLaurent.mpr ⟨q, rfl⟩

/-- Nonnegative monomials `T (n : ℕ)` lie in `P⁺`. -/
@[simp]
theorem isLaurentNonneg_T_natCast (n : ℕ) :
    IsLaurentNonneg (LaurentPolynomial.T (n : ℤ) : R[T;T⁻¹]) := by
  intro k hk
  rw [LaurentPolynomial.T_apply, ite_eq_right]
  intro hnk
  omega

/-- Over a nontrivial semiring, `T k` lies in `P⁺` iff `0 ≤ k`. -/
theorem isLaurentNonneg_T_iff [Nontrivial R] {k : ℤ} :
    IsLaurentNonneg (LaurentPolynomial.T k : R[T;T⁻¹]) ↔ 0 ≤ k := by
  constructor
  · intro hk
    by_contra hlt
    have h0 := hk k (not_le.mp hlt)
    rw [LaurentPolynomial.T_apply, ite_eq_left rfl] at h0
    exact one_ne_zero h0
  · intro hk
    lift k to ℕ using hk
    exact isLaurentNonneg_T_natCast k

/-- The subset `P⁺` is closed under addition. -/
theorem IsLaurentNonneg.add {p q : R[T;T⁻¹]} (hp : IsLaurentNonneg p) (hq : IsLaurentNonneg q) :
    IsLaurentNonneg (p + q) := by
  intro k hk
  simp [hp k hk, hq k hk]

/-- The subset `P⁺` is closed under zero-preserving scalar multiplication. -/
theorem IsLaurentNonneg.smul {M : Type*} [SMulZeroClass M R] {p : R[T;T⁻¹]}
    (hp : IsLaurentNonneg p) (c : M) : IsLaurentNonneg (c • p) := by
  intro k hk
  change c • p.coeff k = 0
  rw [hp k hk, smul_zero]

/-- The subset `P⁺` is closed under finite sums. -/
theorem IsLaurentNonneg.sum {ι : Type*} {s : Finset ι} {f : ι → R[T;T⁻¹]}
    (hf : ∀ i ∈ s, IsLaurentNonneg (f i)) : IsLaurentNonneg (∑ i ∈ s, f i) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi k hk

/-- The subset `P⁺` is closed under multiplication. -/
theorem IsLaurentNonneg.mul {p q : R[T;T⁻¹]} (hp : IsLaurentNonneg p) (hq : IsLaurentNonneg q) :
    IsLaurentNonneg (p * q) := by
  intro k hk
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have ha0 : 0 ≤ a := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp ha) (hp a (not_le.mp hlt))
  have hb0 : 0 ≤ b := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hb) (hq b (not_le.mp hlt))
  rw [ite_eq_right]
  intro hab
  omega

/-- The subset `P⁺` is closed under natural powers. -/
theorem IsLaurentNonneg.pow {p : R[T;T⁻¹]} (hp : IsLaurentNonneg p) (n : ℕ) :
    IsLaurentNonneg (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- A Laurent polynomial `p` lies in `P⁻` when all coefficients at positive powers vanish. -/
def IsLaurentNonpos (p : R[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, 0 < k → p.coeff k = 0

/-- Unfolding characterization of `IsLaurentNonpos`. -/
theorem isLaurentNonpos_def (p : R[T;T⁻¹]) :
    IsLaurentNonpos p ↔ ∀ k : ℤ, 0 < k → p.coeff k = 0 :=
  Iff.rfl

/-- Characterization of `IsLaurentNonpos` via positive coefficients. -/
theorem isLaurentNonpos_iff {p : R[T;T⁻¹]} :
    IsLaurentNonpos p ↔ ∀ k : ℤ, 0 < k → p.coeff k = 0 :=
  Iff.rfl

/-- Coefficient extraction for positive exponents of a Laurent polynomial in `P⁻`. -/
theorem IsLaurentNonpos.coeff_eq_zero {p : R[T;T⁻¹]} (hp : IsLaurentNonpos p) {k : ℤ}
    (hk : 0 < k) : p.coeff k = 0 :=
  hp k hk

/-- The zero Laurent polynomial lies in `P⁻`. -/
@[simp]
theorem isLaurentNonpos_zero : IsLaurentNonpos (0 : R[T;T⁻¹]) := by
  intro k _
  simp

/-- The multiplicative identity `1` lies in `P⁻`. -/
@[simp]
theorem isLaurentNonpos_one : IsLaurentNonpos (1 : R[T;T⁻¹]) := by
  intro k hk
  rw [LaurentPolynomial.coeff_one, ite_eq_right]
  intro hk0
  omega

/-- Every constant Laurent polynomial `C r` lies in `P⁻`. -/
@[simp]
theorem isLaurentNonpos_C (r : R) : IsLaurentNonpos (LaurentPolynomial.C r) := by
  intro k hk
  rw [LaurentPolynomial.C_apply, ite_eq_right]
  intro hk0
  omega

/-- Nonpositive monomials `T (-(n : ℤ))` lie in `P⁻`. -/
@[simp]
theorem isLaurentNonpos_T_neg_natCast (n : ℕ) :
    IsLaurentNonpos (LaurentPolynomial.T (-(n : ℤ)) : R[T;T⁻¹]) := by
  intro k hk
  rw [LaurentPolynomial.T_apply, ite_eq_right]
  intro hnk
  omega

/-- Over a nontrivial semiring, `T k` lies in `P⁻` iff `k ≤ 0`. -/
theorem isLaurentNonpos_T_iff [Nontrivial R] {k : ℤ} :
    IsLaurentNonpos (LaurentPolynomial.T k : R[T;T⁻¹]) ↔ k ≤ 0 := by
  constructor
  · intro hk
    by_contra hlt
    have h0 := hk k (not_le.mp hlt)
    rw [LaurentPolynomial.T_apply, ite_eq_left rfl] at h0
    exact one_ne_zero h0
  · intro hk
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hk
    exact isLaurentNonpos_T_neg_natCast n

/-- The subset `P⁻` is closed under addition. -/
theorem IsLaurentNonpos.add {p q : R[T;T⁻¹]} (hp : IsLaurentNonpos p) (hq : IsLaurentNonpos q) :
    IsLaurentNonpos (p + q) := by
  intro k hk
  simp [hp k hk, hq k hk]

/-- The subset `P⁻` is closed under zero-preserving scalar multiplication. -/
theorem IsLaurentNonpos.smul {M : Type*} [SMulZeroClass M R] {p : R[T;T⁻¹]}
    (hp : IsLaurentNonpos p) (c : M) : IsLaurentNonpos (c • p) := by
  intro k hk
  change c • p.coeff k = 0
  rw [hp k hk, smul_zero]

/-- The subset `P⁻` is closed under finite sums. -/
theorem IsLaurentNonpos.sum {ι : Type*} {s : Finset ι} {f : ι → R[T;T⁻¹]}
    (hf : ∀ i ∈ s, IsLaurentNonpos (f i)) : IsLaurentNonpos (∑ i ∈ s, f i) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi k hk

/-- The subset `P⁻` is closed under multiplication. -/
theorem IsLaurentNonpos.mul {p q : R[T;T⁻¹]} (hp : IsLaurentNonpos p) (hq : IsLaurentNonpos q) :
    IsLaurentNonpos (p * q) := by
  intro k hk
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have ha0 : a ≤ 0 := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp ha) (hp a (not_le.mp hlt))
  have hb0 : b ≤ 0 := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hb) (hq b (not_le.mp hlt))
  rw [ite_eq_right]
  intro hab
  omega

/-- The subset `P⁻` is closed under natural powers. -/
theorem IsLaurentNonpos.pow {p : R[T;T⁻¹]} (hp : IsLaurentNonpos p) (n : ℕ) :
    IsLaurentNonpos (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- A Laurent polynomial in `P⁺ ∩ P⁻` is constant and equals `C (p.coeff 0)`. -/
theorem eq_C_coeff_zero_of_isLaurentNonneg_of_isLaurentNonpos {p : R[T;T⁻¹]}
    (hp1 : IsLaurentNonneg p) (hp2 : IsLaurentNonpos p) : p = LaurentPolynomial.C (p.coeff 0) := by
  ext k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [hp1 k hk, LaurentPolynomial.C_apply, ite_eq_right]
    intro hk0
    omega
  · simp
  · rw [hp2 k hk, LaurentPolynomial.C_apply, ite_eq_right]
    intro hk0
    omega

/-- A Laurent polynomial in `P⁺ ∩ P⁻` with zero constant term is `0`. -/
theorem eq_zero_of_isLaurentNonneg_of_isLaurentNonpos_of_coeff_zero {p : R[T;T⁻¹]}
    (hp1 : IsLaurentNonneg p) (hp2 : IsLaurentNonpos p) (h0 : p.coeff 0 = 0) : p = 0 := by
  rw [eq_C_coeff_zero_of_isLaurentNonneg_of_isLaurentNonpos hp1 hp2, h0, map_zero]

/-- For an ordinary polynomial `q`, the Laurent coefficient at `(n : ℤ)` equals `q.coeff n`. -/
theorem coeff_toLaurent_natCast (q : Polynomial R) (n : ℕ) :
    q.toLaurent.coeff (n : ℤ) = q.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent, ← Nat.castEmbedding_apply,
    Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective]

/-- For an ordinary polynomial `q`, all negative Laurent coefficients vanish. -/
theorem coeff_toLaurent_of_neg (q : Polynomial R) {k : ℤ} (hk : k < 0) :
    q.toLaurent.coeff k = 0 :=
  (isLaurentNonneg_toLaurent q).coeff_eq_zero hk

/-- If `p` lies in `P⁺`, embedding its truncation back into Laurent polynomials recovers `p`. -/
theorem toLaurent_trunc_eq_of_isLaurentNonneg {p : R[T;T⁻¹]} (hp : IsLaurentNonneg p) :
    p.trunc.toLaurent = p := by
  obtain ⟨q, rfl⟩ := isLaurentNonneg_iff_exists_toLaurent.mp hp
  rw [Polynomial.trunc_toLaurent]

/-- A Laurent polynomial `p` lies in `P⁺_N` when all coefficients outside `0 .. N` vanish. -/
def IsPolyDegLe (N : ℕ) (p : R[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, k < 0 ∨ (N : ℤ) < k → p.coeff k = 0

/-- Unfolding characterization of `IsPolyDegLe`. -/
theorem isPolyDegLe_def (N : ℕ) (p : R[T;T⁻¹]) :
    IsPolyDegLe N p ↔ ∀ k : ℤ, k < 0 ∨ (N : ℤ) < k → p.coeff k = 0 :=
  Iff.rfl

/-- Characterization of `IsPolyDegLe` via vanishing outside `0 .. N`. -/
theorem isPolyDegLe_iff {N : ℕ} {p : R[T;T⁻¹]} :
    IsPolyDegLe N p ↔ ∀ k : ℤ, k < 0 ∨ (N : ℤ) < k → p.coeff k = 0 :=
  Iff.rfl

/-- Coefficient vanishing outside `[0, N]` for an element of `P⁺_N`. -/
theorem coeff_eq_zero_of_isPolyDegLe {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) {k : ℤ}
    (hk : k < 0 ∨ (N : ℤ) < k) : p.coeff k = 0 :=
  hp k hk

/-- Coefficient vanishing at negative exponents for an element of `P⁺_N`. -/
theorem IsPolyDegLe.coeff_eq_zero_of_neg {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) {k : ℤ}
    (hk : k < 0) : p.coeff k = 0 :=
  hp k (Or.inl hk)

/-- Coefficient vanishing above `N` for an element of `P⁺_N`. -/
theorem IsPolyDegLe.coeff_eq_zero_of_gt {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) {k : ℤ}
    (hk : (N : ℤ) < k) : p.coeff k = 0 :=
  hp k (Or.inr hk)

/-- Every element of `P⁺_N` lies in `P⁺`. -/
theorem IsPolyDegLe.isLaurentNonneg {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) :
    IsLaurentNonneg p := fun k hk ↦ hp k (Or.inl hk)

/-- Monotonicity of `P⁺_N` in the degree bound `N`. -/
theorem IsPolyDegLe.mono {M N : ℕ} (hMN : M ≤ N) {p : R[T;T⁻¹]} (hp : IsPolyDegLe M p) :
    IsPolyDegLe N p := by
  intro k hk
  refine hp k ?_
  rcases hk with hk | hk
  · exact Or.inl hk
  · exact Or.inr (lt_of_le_of_lt (Int.ofNat_le.mpr hMN) hk)

/-- A Laurent polynomial lies in `P⁺_N` iff it is `q.toLaurent` for a polynomial `q` of degree
at most `N`. -/
theorem isPolyDegLe_iff_exists_toLaurent {N : ℕ} {p : R[T;T⁻¹]} :
    IsPolyDegLe N p ↔ ∃ q : Polynomial R, q.natDegree ≤ N ∧ q.toLaurent = p := by
  constructor
  · intro hp
    obtain ⟨q, rfl⟩ := isLaurentNonneg_iff_exists_toLaurent.mp hp.isLaurentNonneg
    refine ⟨q, ?_, rfl⟩
    rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    rw [← coeff_toLaurent_natCast]
    exact hp m (Or.inr (Int.ofNat_lt.mpr (WithBot.coe_lt_coe.mp hm)))
  · rintro ⟨q, hq, rfl⟩ k (hk | hk)
    · exact coeff_toLaurent_of_neg q hk
    · lift k to ℕ using by omega
      rw [coeff_toLaurent_natCast]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (Int.ofNat_lt.mp hk))

/-- An ordinary polynomial `q` maps into `P⁺_N` iff `q.natDegree ≤ N`. -/
@[simp]
theorem isPolyDegLe_toLaurent_iff {N : ℕ} {q : Polynomial R} :
    IsPolyDegLe N q.toLaurent ↔ q.natDegree ≤ N := by
  rw [isPolyDegLe_iff_exists_toLaurent]
  constructor
  · rintro ⟨q', hq', hqq'⟩
    rwa [← Polynomial.toLaurent_injective hqq']
  · intro hq
    exact ⟨q, hq, rfl⟩

/-- Truncating an element of `P⁺_N` produces an ordinary polynomial of `natDegree ≤ N`. -/
theorem natDegree_trunc_le_of_isPolyDegLe {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) :
    p.trunc.natDegree ≤ N := by
  rw [← isPolyDegLe_toLaurent_iff, toLaurent_trunc_eq_of_isLaurentNonneg hp.isLaurentNonneg]
  exact hp

/-- A Laurent polynomial in `P⁺` lies in `P⁺_N` iff all coefficients above `N` vanish. -/
theorem isPolyDegLe_iff_coeff_eq_zero_of_isLaurentNonneg {N : ℕ} {p : R[T;T⁻¹]}
    (hp : IsLaurentNonneg p) :
    IsPolyDegLe N p ↔ ∀ k : ℤ, (N : ℤ) < k → p.coeff k = 0 :=
  ⟨fun h k hk ↦ h k (Or.inr hk), fun h k hk ↦ hk.elim (hp k) (h k)⟩

/-- The zero Laurent polynomial lies in `P⁺_N`. -/
@[simp]
theorem isPolyDegLe_zero (N : ℕ) : IsPolyDegLe N (0 : R[T;T⁻¹]) := by
  intro k _
  simp

/-- The multiplicative identity `1` lies in `P⁺_N`. -/
@[simp]
theorem isPolyDegLe_one (N : ℕ) : IsPolyDegLe N (1 : R[T;T⁻¹]) := by
  intro k hk
  rw [LaurentPolynomial.coeff_one, ite_eq_right]
  intro hk0
  rcases hk with hk | hk <;> omega

/-- Every constant Laurent polynomial `C r` lies in `P⁺_N`. -/
@[simp]
theorem isPolyDegLe_C (N : ℕ) (r : R) : IsPolyDegLe N (LaurentPolynomial.C r) := by
  intro k hk
  rw [LaurentPolynomial.C_apply, ite_eq_right]
  intro hk0
  rcases hk with hk | hk <;> omega

/-- A monomial `C r * T (k : ℤ)` with `k ≤ N` lies in `P⁺_N`. -/
theorem isPolyDegLe_C_mul_T_natCast {N k : ℕ} (hk : k ≤ N) (r : R) :
    IsPolyDegLe N (LaurentPolynomial.C r * LaurentPolynomial.T (k : ℤ)) := by
  intro m hm
  rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right]
  · rw [mul_zero]
  · rcases hm with hm | hm <;> omega

/-- A monomial `T (k : ℤ)` with `k ≤ N` lies in `P⁺_N`. -/
theorem isPolyDegLe_T_natCast {N k : ℕ} (hk : k ≤ N) :
    IsPolyDegLe N (LaurentPolynomial.T (k : ℤ) : R[T;T⁻¹]) := by
  simpa only [map_one, one_mul] using isPolyDegLe_C_mul_T_natCast (R := R) hk 1

/-- The subset `P⁺_N` is closed under addition. -/
theorem IsPolyDegLe.add {N : ℕ} {p q : R[T;T⁻¹]} (hp : IsPolyDegLe N p) (hq : IsPolyDegLe N q) :
    IsPolyDegLe N (p + q) := by
  intro k hk
  simp [hp k hk, hq k hk]

/-- The subset `P⁺_N` is closed under zero-preserving scalar multiplication. -/
theorem IsPolyDegLe.smul {N : ℕ} {M : Type*} [SMulZeroClass M R] {p : R[T;T⁻¹]}
    (hp : IsPolyDegLe N p) (c : M) : IsPolyDegLe N (c • p) := by
  intro k hk
  change c • p.coeff k = 0
  rw [hp k hk, smul_zero]

/-- The subset `P⁺_N` is closed under finite sums. -/
theorem IsPolyDegLe.sum {N : ℕ} {ι : Type*} {s : Finset ι} {f : ι → R[T;T⁻¹]}
    (hf : ∀ i ∈ s, IsPolyDegLe N (f i)) : IsPolyDegLe N (∑ i ∈ s, f i) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi k hk

/-- Every Laurent polynomial in `P⁺_N` decomposes as `∑ k : Fin (N + 1), C (p.coeff k) * T k`. -/
theorem eq_sum_fin_of_isPolyDegLe {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) :
    p = ∑ k : Fin (N + 1), LaurentPolynomial.C (p.coeff (k : ℤ)) * LaurentPolynomial.T (k : ℤ) := by
  ext m
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hm : 0 ≤ m ∧ m ≤ N
  · let k₀ : Fin (N + 1) := ⟨m.toNat, by omega⟩
    have hk₀ : (k₀ : ℤ) = m := by simp [k₀, hm.1]
    symm
    rw [Finset.sum_eq_single k₀]
    · rw [hk₀, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_left rfl, mul_one]
    · intro k _ hk
      rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right, mul_zero]
      intro hkm
      apply hk
      exact Fin.ext (by omega)
    · intro hkmem
      exact False.elim (hkmem (Finset.mem_univ k₀))
  · rw [hp m (by omega)]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right, mul_zero]
    intro hkm
    omega

/-- Coefficient of `p * q` when `p` lies in `P⁺_N`. -/
theorem coeff_mul_of_isPolyDegLe_left {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p)
    (q : R[T;T⁻¹]) (d : ℤ) :
    (p * q).coeff d = ∑ k : Fin (N + 1), p.coeff (k : ℤ) * q.coeff (d - (k : ℤ)) := by
  conv_lhs => rw [eq_sum_fin_of_isPolyDegLe hp, Finset.sum_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul]

/-- Coefficient of `p * q` when `q` lies in `P⁺_N`. -/
theorem coeff_mul_of_isPolyDegLe_right {N : ℕ} (p : R[T;T⁻¹]) {q : R[T;T⁻¹]}
    (hq : IsPolyDegLe N q) (d : ℤ) :
    (p * q).coeff d = ∑ k : Fin (N + 1), p.coeff (d - (k : ℤ)) * q.coeff (k : ℤ) := by
  conv_lhs => rw [eq_sum_fin_of_isPolyDegLe hq, Finset.mul_sum]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_mul_single_apply,
    ← sub_eq_add_neg]

/-- A Laurent polynomial `p` lies in `P⁻_N` when all coefficients outside `-N .. 0` vanish. -/
def IsLaurentNegDegLe (N : ℕ) (p : R[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, k < -(N : ℤ) ∨ 0 < k → p.coeff k = 0

/-- Unfolding characterization of `IsLaurentNegDegLe`. -/
theorem isLaurentNegDegLe_def (N : ℕ) (p : R[T;T⁻¹]) :
    IsLaurentNegDegLe N p ↔ ∀ k : ℤ, k < -(N : ℤ) ∨ 0 < k → p.coeff k = 0 :=
  Iff.rfl

/-- Characterization of `IsLaurentNegDegLe` via vanishing outside `[-N, 0]`. -/
theorem isLaurentNegDegLe_iff {N : ℕ} {p : R[T;T⁻¹]} :
    IsLaurentNegDegLe N p ↔ ∀ k : ℤ, k < -(N : ℤ) ∨ 0 < k → p.coeff k = 0 :=
  Iff.rfl

/-- Coefficient vanishing outside `[-N, 0]` for an element of `P⁻_N`. -/
theorem IsLaurentNegDegLe.coeff_eq_zero {N : ℕ} {p : R[T;T⁻¹]} (hp : IsLaurentNegDegLe N p)
    {k : ℤ} (hk : k < -(N : ℤ) ∨ 0 < k) : p.coeff k = 0 :=
  hp k hk

/-- Every element of `P⁻_N` lies in `P⁻`. -/
theorem IsLaurentNegDegLe.isLaurentNonpos {N : ℕ} {p : R[T;T⁻¹]} (hp : IsLaurentNegDegLe N p) :
    IsLaurentNonpos p := fun k hk ↦ hp k (Or.inr hk)

/-- Monotonicity of `P⁻_N` in the degree bound `N`. -/
theorem IsLaurentNegDegLe.mono {M N : ℕ} (hMN : M ≤ N) {p : R[T;T⁻¹]}
    (hp : IsLaurentNegDegLe M p) : IsLaurentNegDegLe N p := by
  intro k hk
  refine hp k ?_
  rcases hk with hk | hk
  · exact Or.inl (lt_of_lt_of_le hk (neg_le_neg (Int.ofNat_le.mpr hMN)))
  · exact Or.inr hk

/-- The zero Laurent polynomial lies in `P⁻_N`. -/
@[simp]
theorem isLaurentNegDegLe_zero (N : ℕ) : IsLaurentNegDegLe N (0 : R[T;T⁻¹]) := by
  intro k _
  simp

/-- The multiplicative identity `1` lies in `P⁻_N`. -/
@[simp]
theorem isLaurentNegDegLe_one (N : ℕ) : IsLaurentNegDegLe N (1 : R[T;T⁻¹]) := by
  intro k hk
  rw [LaurentPolynomial.coeff_one, ite_eq_right]
  intro hk0
  rcases hk with hk | hk <;> omega

/-- Every constant Laurent polynomial `C r` lies in `P⁻_N`. -/
@[simp]
theorem isLaurentNegDegLe_C (N : ℕ) (r : R) : IsLaurentNegDegLe N (LaurentPolynomial.C r) := by
  intro k hk
  rw [LaurentPolynomial.C_apply, ite_eq_right]
  intro hk0
  rcases hk with hk | hk <;> omega

/-- A negative monomial `C r * T (-(k : ℤ))` with `k ≤ N` lies in `P⁻_N`. -/
theorem isLaurentNegDegLe_C_mul_T_neg_natCast {N k : ℕ} (hk : k ≤ N) (r : R) :
    IsLaurentNegDegLe N (LaurentPolynomial.C r * LaurentPolynomial.T (-(k : ℤ))) := by
  intro m hm
  rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right]
  · rw [mul_zero]
  · rcases hm with hm | hm <;> omega

/-- The subset `P⁻_N` is closed under addition. -/
theorem IsLaurentNegDegLe.add {N : ℕ} {p q : R[T;T⁻¹]} (hp : IsLaurentNegDegLe N p)
    (hq : IsLaurentNegDegLe N q) : IsLaurentNegDegLe N (p + q) := by
  intro k hk
  simp [hp k hk, hq k hk]

/-- The subset `P⁻_N` is closed under zero-preserving scalar multiplication. -/
theorem IsLaurentNegDegLe.smul {N : ℕ} {M : Type*} [SMulZeroClass M R] {p : R[T;T⁻¹]}
    (hp : IsLaurentNegDegLe N p) (c : M) : IsLaurentNegDegLe N (c • p) := by
  intro k hk
  change c • p.coeff k = 0
  rw [hp k hk, smul_zero]

/-- The subset `P⁻_N` is closed under finite sums. -/
theorem IsLaurentNegDegLe.sum {N : ℕ} {ι : Type*} {s : Finset ι} {f : ι → R[T;T⁻¹]}
    (hf : ∀ i ∈ s, IsLaurentNegDegLe N (f i)) : IsLaurentNegDegLe N (∑ i ∈ s, f i) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi k hk

end LaurentSemiring

section LaurentRing

variable {R : Type*} [Ring R]

/-- The subset `P⁺` is closed under negation. -/
theorem IsLaurentNonneg.neg {p : R[T;T⁻¹]} (hp : IsLaurentNonneg p) : IsLaurentNonneg (-p) := by
  intro k hk
  simp [hp k hk]

/-- The subset `P⁺` is closed under subtraction. -/
theorem IsLaurentNonneg.sub {p q : R[T;T⁻¹]} (hp : IsLaurentNonneg p) (hq : IsLaurentNonneg q) :
    IsLaurentNonneg (p - q) := by
  intro k hk
  simp [hp k hk, hq k hk]

/-- The subset `P⁻` is closed under negation. -/
theorem IsLaurentNonpos.neg {p : R[T;T⁻¹]} (hp : IsLaurentNonpos p) : IsLaurentNonpos (-p) := by
  intro k hk
  simp [hp k hk]

/-- The subset `P⁻` is closed under subtraction. -/
theorem IsLaurentNonpos.sub {p q : R[T;T⁻¹]} (hp : IsLaurentNonpos p) (hq : IsLaurentNonpos q) :
    IsLaurentNonpos (p - q) := by
  intro k hk
  simp [hp k hk, hq k hk]

/-- The subset `P⁺_N` is closed under negation. -/
theorem IsPolyDegLe.neg {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) : IsPolyDegLe N (-p) := by
  intro k hk
  simp [hp k hk]

/-- The subset `P⁺_N` is closed under subtraction. -/
theorem IsPolyDegLe.sub {N : ℕ} {p q : R[T;T⁻¹]} (hp : IsPolyDegLe N p) (hq : IsPolyDegLe N q) :
    IsPolyDegLe N (p - q) := by
  intro k hk
  simp [hp k hk, hq k hk]

/-- The subset `P⁻_N` is closed under negation. -/
theorem IsLaurentNegDegLe.neg {N : ℕ} {p : R[T;T⁻¹]} (hp : IsLaurentNegDegLe N p) :
    IsLaurentNegDegLe N (-p) := by
  intro k hk
  simp [hp k hk]

/-- The subset `P⁻_N` is closed under subtraction. -/
theorem IsLaurentNegDegLe.sub {N : ℕ} {p q : R[T;T⁻¹]} (hp : IsLaurentNegDegLe N p)
    (hq : IsLaurentNegDegLe N q) : IsLaurentNegDegLe N (p - q) := by
  intro k hk
  simp [hp k hk, hq k hk]

/-- Subtracting `p.trunc.toLaurent` kills all nonnegative coefficients of `p`. -/
theorem coeff_sub_toLaurent_trunc_of_nonneg (p : R[T;T⁻¹]) {k : ℤ} (hk : 0 ≤ k) :
    (p - p.trunc.toLaurent).coeff k = 0 := by
  lift k to ℕ using hk
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_toLaurent_natCast,
    LaurentPolynomial.coeff_trunc, sub_self]

/-- Subtracting `p.trunc.toLaurent` from `p` yields an element of `P⁻`. -/
theorem isLaurentNonpos_sub_toLaurent_trunc (p : R[T;T⁻¹]) :
    IsLaurentNonpos (p - p.trunc.toLaurent) := fun _ hk ↦
  coeff_sub_toLaurent_trunc_of_nonneg p hk.le

end LaurentRing

section LaurentCommSemiring

variable {R : Type*} [CommSemiring R]

/-- `invert p` lies in `P⁻` if and only if `p` lies in `P⁺`. -/
@[simp]
theorem isLaurentNonpos_invert_iff {p : R[T;T⁻¹]} :
    IsLaurentNonpos (LaurentPolynomial.invert p) ↔ IsLaurentNonneg p := by
  constructor
  · intro hp k hk
    simpa [LaurentPolynomial.invert_apply] using hp (-k) (neg_pos.mpr hk)
  · intro hp k hk
    rw [LaurentPolynomial.invert_apply]
    exact hp (-k) (neg_lt_zero.mpr hk)

/-- `invert p` lies in `P⁺` if and only if `p` lies in `P⁻`. -/
@[simp]
theorem isLaurentNonneg_invert_iff {p : R[T;T⁻¹]} :
    IsLaurentNonneg (LaurentPolynomial.invert p) ↔ IsLaurentNonpos p := by
  rw [← isLaurentNonpos_invert_iff, LaurentPolynomial.involutive_invert p]

/-- `invert p` lies in `P⁻_N` if and only if `p` lies in `P⁺_N`. -/
@[simp]
theorem isLaurentNegDegLe_invert_iff {N : ℕ} {p : R[T;T⁻¹]} :
    IsLaurentNegDegLe N (LaurentPolynomial.invert p) ↔ IsPolyDegLe N p := by
  constructor
  · intro hp k hk
    simpa [LaurentPolynomial.invert_apply] using
      hp (-k) (hk.elim (fun h ↦ Or.inr (neg_pos.mpr h)) (fun h ↦ Or.inl (neg_lt_neg h)))
  · intro hp k hk
    rw [LaurentPolynomial.invert_apply]
    exact hp (-k) (hk.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega)))

/-- `invert p` lies in `P⁺_N` if and only if `p` lies in `P⁻_N`. -/
@[simp]
theorem isPolyDegLe_invert_iff {N : ℕ} {p : R[T;T⁻¹]} :
    IsPolyDegLe N (LaurentPolynomial.invert p) ↔ IsLaurentNegDegLe N p := by
  rw [← isLaurentNegDegLe_invert_iff, LaurentPolynomial.involutive_invert p]

/-- If both `p` and `invert p` lie in `P⁺`, then `p = C (p.coeff 0)`. -/
theorem eq_C_of_isLaurentNonneg_of_invert {p : R[T;T⁻¹]} (hp : IsLaurentNonneg p)
    (hinv : IsLaurentNonneg (LaurentPolynomial.invert p)) : p = LaurentPolynomial.C (p.coeff 0) :=
  eq_C_coeff_zero_of_isLaurentNonneg_of_isLaurentNonpos hp (isLaurentNonneg_invert_iff.mp hinv)

/-- If both `p` and `invert p` lie in `P⁺`, then `p = C p.evalOne`. -/
theorem eq_C_of_isLaurentNonneg_of_evalOne {p : R[T;T⁻¹]} (hp : IsLaurentNonneg p)
    (hinv : IsLaurentNonneg (LaurentPolynomial.invert p)) : p = LaurentPolynomial.C p.evalOne := by
  have hC := eq_C_of_isLaurentNonneg_of_invert hp hinv
  have hev : p.evalOne = p.coeff 0 := by
    conv_lhs => rw [hC]
    exact LaurentPolynomial.evalOne_C (p.coeff 0)
  rwa [hev]

/-- For `p` in `P⁺`, evaluating `p.trunc` at `1` agrees with `p.evalOne`. -/
theorem evalOne_trunc_eq {p : R[T;T⁻¹]} (hp : IsLaurentNonneg p) :
    p.trunc.eval 1 = p.evalOne := by
  rw [← LaurentPolynomial.evalOne_toLaurent, toLaurent_trunc_eq_of_isLaurentNonneg hp]

/-- Evaluation at `1` of an element of `P⁺_N` equals the finite sum of its coefficients. -/
theorem evalOne_eq_sum_fin_of_isPolyDegLe {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) :
    p.evalOne = ∑ k : Fin (N + 1), p.coeff (k : ℤ) := by
  conv_lhs => rw [eq_sum_fin_of_isPolyDegLe hp]
  simp only [map_sum, map_mul, LaurentPolynomial.evalOne_C, LaurentPolynomial.evalOne_T, mul_one]

/-- Coefficient formula for `T (N : ℤ) * invert p`. -/
theorem coeff_T_mul_invert (N : ℕ) (p : R[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert p).coeff k = p.coeff ((N : ℤ) - k) := by
  rw [LaurentPolynomial.coeff_T_mul, LaurentPolynomial.invert_apply, neg_sub]

/-- Reversing coefficients via `T (N : ℤ) * invert p` preserves `P⁺_N`. -/
theorem T_mul_invert_mem_isPolyDegLe {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) :
    IsPolyDegLe N (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert p) := by
  intro k hk
  rw [coeff_T_mul_invert]
  exact hp ((N : ℤ) - k) (by omega)

/-- Reversing coefficients via `T (N : ℤ) * invert ·` is an involution on `R[T;T⁻¹]`. -/
theorem T_mul_invert_T_mul_invert (N : ℕ) (p : R[T;T⁻¹]) :
    LaurentPolynomial.T (N : ℤ) *
        LaurentPolynomial.invert (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert p) =
      p := by
  rw [map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.involutive_invert p, ← mul_assoc,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]

/-- Evaluating `T (N : ℤ) * invert p` at `1` equals `p.evalOne`. -/
theorem evalOne_T_mul_invert (N : ℕ) (p : R[T;T⁻¹]) :
    (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert p).evalOne = p.evalOne := by
  simp only [map_mul, LaurentPolynomial.evalOne_T, one_mul, LaurentPolynomial.evalOne_invert]

/-- Coefficient of `p * invert q` when `p` lies in `P⁺_N`. -/
theorem coeff_mul_invert_of_isPolyDegLe_left {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p)
    (q : R[T;T⁻¹]) (d : ℤ) :
    (p * LaurentPolynomial.invert q).coeff d =
      ∑ k : Fin (N + 1), p.coeff (k : ℤ) * q.coeff ((k : ℤ) - d) := by
  rw [coeff_mul_of_isPolyDegLe_left hp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LaurentPolynomial.invert_apply, neg_sub]

/-- Coefficient of `p * invert q` when `q` lies in `P⁺_N`. -/
theorem coeff_mul_invert_of_isPolyDegLe_right {N : ℕ} (p : R[T;T⁻¹]) {q : R[T;T⁻¹]}
    (hq : IsPolyDegLe N q) (d : ℤ) :
    (p * LaurentPolynomial.invert q).coeff d =
      ∑ k : Fin (N + 1), p.coeff ((k : ℤ) + d) * q.coeff (k : ℤ) := by
  have hinvq : LaurentPolynomial.invert q =
      ∑ k : Fin (N + 1),
        LaurentPolynomial.C (q.coeff (k : ℤ)) * LaurentPolynomial.T (-(k : ℤ)) := by
    conv_lhs => rw [eq_sum_fin_of_isPolyDegLe hq]
    simp [map_sum, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
  rw [hinvq, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_mul_single_apply,
    neg_neg, add_comm]

end LaurentCommSemiring

end Papers.arxiv_2305_08167
