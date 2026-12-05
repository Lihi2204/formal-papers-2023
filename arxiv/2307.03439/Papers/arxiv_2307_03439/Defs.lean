module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Zig-zag-matrix algebras
   and solvable quasi-Hermitian quantum models", arXiv:2307.03439 (v1),
   https://arxiv.org/abs/2307.03439, DOI: https://doi.org/10.1088/1751-8121/ace8d5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.RcfMatrix
public import PaperLib.LinearAlgebra.ColFiniteMatrix.Subrings
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Zig-Zag Matrices, Transposed Zig-Zag Matrices, and Pentadiagonal Metric Components

This module formalizes the foundational matrix families and structural predicates from
Miloslav Znojil, *"Zig-zag-matrix algebras and solvable quasi-Hermitian quantum models"*
(`arXiv:2307.03439v1`), in both finite dimension $M < \infty$ (0-based indices `Fin M`) and
infinite dimension $M = \infty$ (0-based indices `ℕ`):

1. **Finite-dimensional ($M \times M$) ZZM and TZZM**:
   `zigZagMatrix` $H^{(ZZM)}(\vec{a}, \vec{c})$, `transZigZagMatrix`
   $H^{(TZZM)}(\vec{a}, \vec{c}) = (H^{(ZZM)}(\vec{a}, \vec{c}))^T$, structural predicates
   `IsZigZagMatrix` and `IsTransZigZagMatrix`, entrywise parity and off-diagonal vanishing
   lemmas, linearity and `Matrix.map` compatibility, and the finite-dimensional bridge
   `zigZagRcfMatrix` / `transZigZagRcfMatrix` via `Matrix.RcfMatrix.toMatrixAlgEquiv`.
2. **Infinite-dimensional ($M = \infty$) ZZM and TZZM**:
   `infZigZagMatrix` and `infTransZigZagMatrix` on `Matrix ℕ ℕ R`, row-and-column-finiteness
   proofs `isRowColFinite_infZigZagMatrix` and `isRowColFinite_infTransZigZagMatrix`, embeddings
   `infZigZagRcfMatrix`, `infTransZigZagRcfMatrix : Matrix.RcfMatrix ℕ R` and
   `infZigZagColFinite`, `infTransZigZagColFinite : Matrix.ColFinite ℕ R` (with membership in
   `Matrix.rowColFiniteSubring ℕ R`), and predicates `IsInfZigZagMatrix`,
   `IsInfTransZigZagMatrix`, `IsInfZigZagRcfMatrix`, and `IsInfZigZagColFinite`.
3. **Three-component pentadiagonal metric matrices**:
   `kappaSq` ($\kappa_n^2$), finite-dimensional `thetaDiag`, `thetaTridiag`, `thetaPentadiag`,
   and `metricTheta` $\Theta = \Theta^{(\mathrm{diag})} + \Theta^{(\mathrm{tridiag})} +
   \Theta^{(\mathrm{pentadiag})}$, together with their infinite-dimensional counterparts
   `infThetaDiag`, `infThetaTridiag`, `infThetaPentadiag`, and `infMetricTheta` on
   `Matrix ℕ ℕ R`, `Matrix.RcfMatrix ℕ R`, and `Matrix.ColFinite ℕ R`.

## Indexing convention

In `main.tex`, 1-based row/column indices $1, 2, \dots, M$ correspond
to 0-based indices `0, 1, ..., M - 1` (`Fin M`) or `0, 1, 2, ...` (`ℕ`):
* 1-based odd indices $1, 3, 5, \dots$ correspond to 0-based even indices `Even i` (`i % 2 = 0`).
* 1-based even indices $2, 4, 6, \dots$ correspond to 0-based odd indices `Odd i` (`i % 2 = 1`).
* Off-diagonal parameters $c_1, \dots, c_{M-1}$ and $q_1, \dots, q_{M-1}$ are indexed by
  `Fin (M - 1)` in finite dimension and by `ℕ` in infinite dimension.

## Main declarations

* `Papers.arxiv_2307_03439.zigZagMatrix`, `Papers.arxiv_2307_03439.transZigZagMatrix`,
  `Papers.arxiv_2307_03439.IsZigZagMatrix`, `Papers.arxiv_2307_03439.IsTransZigZagMatrix`,
  `Papers.arxiv_2307_03439.zigZagRcfMatrix`, `Papers.arxiv_2307_03439.transZigZagRcfMatrix`.
* `Papers.arxiv_2307_03439.infZigZagMatrix`, `Papers.arxiv_2307_03439.infTransZigZagMatrix`,
  `Papers.arxiv_2307_03439.isRowColFinite_infZigZagMatrix`,
  `Papers.arxiv_2307_03439.isRowColFinite_infTransZigZagMatrix`,
  `Papers.arxiv_2307_03439.infZigZagRcfMatrix`,
  `Papers.arxiv_2307_03439.infTransZigZagRcfMatrix`,
  `Papers.arxiv_2307_03439.infZigZagColFinite`,
  `Papers.arxiv_2307_03439.infTransZigZagColFinite`,
  `Papers.arxiv_2307_03439.IsInfZigZagMatrix`, `Papers.arxiv_2307_03439.IsInfZigZagRcfMatrix`,
  `Papers.arxiv_2307_03439.IsInfZigZagColFinite`.
* `Papers.arxiv_2307_03439.kappaSq`, `Papers.arxiv_2307_03439.thetaDiag`,
  `Papers.arxiv_2307_03439.thetaTridiag`, `Papers.arxiv_2307_03439.thetaPentadiag`,
  `Papers.arxiv_2307_03439.metricTheta`, `Papers.arxiv_2307_03439.infThetaDiag`,
  `Papers.arxiv_2307_03439.infThetaTridiag`, `Papers.arxiv_2307_03439.infThetaPentadiag`,
  `Papers.arxiv_2307_03439.infMetricTheta`, `Papers.arxiv_2307_03439.infMetricThetaRcfMatrix`,
  `Papers.arxiv_2307_03439.infMetricThetaColFinite`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.03439v1`):
* Section 2 (`\label{defzz}`, Eq. (5)) and Appendix A: `zigZagMatrix`, `IsZigZagMatrix`,
  `infZigZagMatrix`, `IsInfZigZagMatrix`, `infZigZagRcfMatrix`, `infZigZagColFinite`.
* Section 3 (`\label{Tdefzz}`, Eq. (15)) and Appendix A: `transZigZagMatrix`,
  `IsTransZigZagMatrix`, `infTransZigZagMatrix`, `infTransZigZagRcfMatrix`,
  `infTransZigZagColFinite`.
* Section 3, Theorem 4 (`\label{theorema}`, Eqs. (18)–(23)): `kappaSq`, `thetaDiag`,
  `thetaTridiag`, `thetaPentadiag`, `metricTheta`, `infThetaDiag`, `infThetaTridiag`,
  `infThetaPentadiag`, `infMetricTheta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_03439

open scoped Matrix

/-! ### Finite-dimensional ($M \times M$) zig-zag and transposed zig-zag matrices -/

section FiniteZZM

variable {M : ℕ} {R : Type*}

/-- The $M \times M$ zig-zag matrix $H^{(ZZM)}(\vec{a}, \vec{c})$ with diagonal entries `a` and
off-diagonal entries `c` in 0-based odd rows (`Odd i.val`). -/
def zigZagMatrix [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) : Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j ↦
    if i = j then a i
    else if hsub : Odd i.val ∧ j.val + 1 = i.val then c ⟨j.val, by omega⟩
    else if hsup : Odd i.val ∧ i.val + 1 = j.val then c ⟨i.val, by omega⟩
    else 0

/-- Defining formula for `zigZagMatrix`. -/
theorem zigZagMatrix_def [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    zigZagMatrix a c = Matrix.of fun i j ↦
      if i = j then a i
      else if hsub : Odd i.val ∧ j.val + 1 = i.val then c ⟨j.val, by omega⟩
      else if hsup : Odd i.val ∧ i.val + 1 = j.val then c ⟨i.val, by omega⟩
      else 0 := rfl

/-- Entrywise evaluation formula for `zigZagMatrix`. -/
@[simp, grind =]
theorem zigZagMatrix_apply [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) (i j : Fin M) :
    zigZagMatrix a c i j =
      if i = j then a i
      else if hsub : Odd i.val ∧ j.val + 1 = i.val then c ⟨j.val, by omega⟩
      else if hsup : Odd i.val ∧ i.val + 1 = j.val then c ⟨i.val, by omega⟩
      else 0 := rfl

/-- Diagonal entries of `zigZagMatrix a c` equal `a`. -/
theorem zigZagMatrix_diag [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) (i : Fin M) :
    zigZagMatrix a c i i = a i := by simp

/-- Off-diagonal entries in 0-based even rows of `zigZagMatrix` vanish. -/
theorem zigZagMatrix_of_even_row [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (hi : Even i.val) (hij : i ≠ j) : zigZagMatrix a c i j = 0 := by
  have hodd : ¬Odd i.val := Nat.not_odd_iff_even.mpr hi
  simp [hij, hodd]

/-- Subdiagonal entry `(i, j)` with `j + 1 = i` in a 0-based odd row of `zigZagMatrix`. -/
theorem zigZagMatrix_subdiag_of_odd [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (hi : Odd i.val) (hij : j.val + 1 = i.val) :
    zigZagMatrix a c i j = c ⟨j.val, by omega⟩ := by
  rw [zigZagMatrix_apply]; split_ifs <;> first | rfl | exfalso; grind

/-- Superdiagonal entry `(i, j)` with `i + 1 = j` in a 0-based odd row of `zigZagMatrix`. -/
theorem zigZagMatrix_supdiag_of_odd [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (hi : Odd i.val) (hij : i.val + 1 = j.val) :
    zigZagMatrix a c i j = c ⟨i.val, by omega⟩ := by
  rw [zigZagMatrix_apply]; split_ifs <;> first | rfl | exfalso; grind

/-- Any entry of `zigZagMatrix` outside the main, sub-, and super-diagonals vanishes. -/
theorem zigZagMatrix_eq_zero_of_not_adj [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (h0 : i ≠ j) (hsub : j.val + 1 ≠ i.val) (hsup : i.val + 1 ≠ j.val) :
    zigZagMatrix a c i j = 0 := by
  rw [zigZagMatrix_apply]; split_ifs <;> first | rfl | exfalso; grind

/-- Entries of `zigZagMatrix` at index distance strictly greater than `1` vanish. -/
theorem zigZagMatrix_of_one_lt_dist [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : zigZagMatrix a c i j = 0 :=
  zigZagMatrix_eq_zero_of_not_adj a c (fun hij ↦ by subst hij; omega) (by omega) (by omega)

/-- Setting the off-diagonal parameter vector `c = 0` yields `Matrix.diagonal a`. -/
theorem zigZagMatrix_zero_offdiag [Zero R] (a : Fin M → R) :
    zigZagMatrix a (0 : Fin (M - 1) → R) = Matrix.diagonal a := by
  ext i j; rw [zigZagMatrix_apply, Matrix.diagonal_apply]; split_ifs <;> rfl

/-- The zero zig-zag matrix vanishes. -/
@[simp] theorem zigZagMatrix_zero [Zero R] :
    zigZagMatrix (0 : Fin M → R) (0 : Fin (M - 1) → R) = 0 := by
  ext i j; rw [zigZagMatrix_apply, Matrix.zero_apply]; split_ifs <;> rfl

/-- The zig-zag matrix with unit diagonal `1` and zero off-diagonal `0` is the identity matrix. -/
@[simp] theorem zigZagMatrix_one_zero [Zero R] [One R] :
    zigZagMatrix (1 : Fin M → R) (0 : Fin (M - 1) → R) = 1 := by
  ext i j; rw [zigZagMatrix_apply, Matrix.one_apply]; split_ifs <;> rfl

/-- `zigZagMatrix` is additive in the parameter pair `(a, c)`. -/
theorem zigZagMatrix_add [AddZeroClass R] (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    zigZagMatrix (a + b) (c + d) = zigZagMatrix a c + zigZagMatrix b d := by
  ext i j; simp only [zigZagMatrix_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

/-- `zigZagMatrix` commutes with negation of the parameter pair `(a, c)`. -/
theorem zigZagMatrix_neg [AddGroup R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    zigZagMatrix (-a) (-c) = -zigZagMatrix a c := by
  ext i j; simp only [zigZagMatrix_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

/-- `zigZagMatrix` commutes with subtraction of parameter pairs. -/
theorem zigZagMatrix_sub [AddGroup R] (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    zigZagMatrix (a - b) (c - d) = zigZagMatrix a c - zigZagMatrix b d := by
  ext i j; simp only [zigZagMatrix_apply, Matrix.sub_apply, Pi.sub_apply]; split_ifs <;> simp

/-- `zigZagMatrix` commutes with scalar multiplication of the parameter pair `(a, c)`. -/
theorem zigZagMatrix_smul {S : Type*} [Zero S] [SMulZeroClass R S]
    (r : R) (a : Fin M → S) (c : Fin (M - 1) → S) :
    zigZagMatrix (r • a) (r • c) = r • zigZagMatrix a c := by
  ext i j; simp only [zigZagMatrix_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp

/-- Entrywise application of a zero-preserving map commutes with `zigZagMatrix`. -/
theorem zigZagMatrix_map {S : Type*} [Zero R] [Zero S]
    (a : Fin M → R) (c : Fin (M - 1) → R) (f : R → S) (hf : f 0 = 0) :
    (zigZagMatrix a c).map f = zigZagMatrix (f ∘ a) (f ∘ c) := by
  ext i j; simp only [Matrix.map_apply, zigZagMatrix_apply, Function.comp_apply]
  split_ifs <;> simp [hf]

/-- Injectivity of the parameter map `(a, c) ↦ zigZagMatrix a c`. -/
theorem zigZagMatrix_injective [Zero R] :
    Function.Injective (fun p : (Fin M → R) × (Fin (M - 1) → R) ↦ zigZagMatrix p.1 p.2) := by
  rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
  have h' : zigZagMatrix a₁ c₁ = zigZagMatrix a₂ c₂ := h
  refine Prod.ext (funext fun i ↦ by simpa using Matrix.ext_iff.mpr h' i i) (funext fun k ↦ ?_)
  rcases Nat.even_or_odd k.val with hk | hk
  · have hij := Matrix.ext_iff.mpr h' ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩
    rwa [zigZagMatrix_subdiag_of_odd a₁ c₁ hk.add_one rfl,
      zigZagMatrix_subdiag_of_odd a₂ c₂ hk.add_one rfl] at hij
  · have hij := Matrix.ext_iff.mpr h' ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
    rwa [zigZagMatrix_supdiag_of_odd a₁ c₁ hk rfl,
      zigZagMatrix_supdiag_of_odd a₂ c₂ hk rfl] at hij

/-- Equality characterization for `zigZagMatrix`. -/
theorem zigZagMatrix_eq_iff [Zero R] (a₁ a₂ : Fin M → R) (c₁ c₂ : Fin (M - 1) → R) :
    zigZagMatrix a₁ c₁ = zigZagMatrix a₂ c₂ ↔ a₁ = a₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ Prod.mk.inj (zigZagMatrix_injective h), fun ⟨ha, hc⟩ ↦ by rw [ha, hc]⟩

/-- The $M \times M$ transposed zig-zag matrix
$H^{(TZZM)}(\vec{a}, \vec{c}) = (H^{(ZZM)}(\vec{a}, \vec{c}))^T$. -/
def transZigZagMatrix [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    Matrix (Fin M) (Fin M) R := (zigZagMatrix a c)ᵀ

/-- Defining formula for `transZigZagMatrix`. -/
theorem transZigZagMatrix_def [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    transZigZagMatrix a c = (zigZagMatrix a c)ᵀ := rfl

/-- The transpose of `zigZagMatrix a c` is `transZigZagMatrix a c`. -/
@[simp] theorem zigZagMatrix_transpose [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (zigZagMatrix a c)ᵀ = transZigZagMatrix a c := rfl

/-- The transpose of `transZigZagMatrix a c` is `zigZagMatrix a c`. -/
@[simp] theorem transZigZagMatrix_transpose [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (transZigZagMatrix a c)ᵀ = zigZagMatrix a c := Matrix.transpose_transpose _

/-- Entrywise evaluation of `transZigZagMatrix` in terms of `zigZagMatrix`. -/
@[simp, grind =]
theorem transZigZagMatrix_apply [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) (i j : Fin M) :
    transZigZagMatrix a c i j = zigZagMatrix a c j i := rfl

/-- Explicit conditional entrywise formula for `transZigZagMatrix`. -/
theorem transZigZagMatrix_apply_ite [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) (i j : Fin M) :
    transZigZagMatrix a c i j =
      if i = j then a i
      else if hsup : Even i.val ∧ i.val + 1 = j.val then c ⟨i.val, by omega⟩
      else if hsub : Even i.val ∧ j.val + 1 = i.val then c ⟨j.val, by omega⟩
      else 0 := by
  rw [transZigZagMatrix_apply, zigZagMatrix_apply]; split_ifs <;> first | rfl | grind

/-- Diagonal entries of `transZigZagMatrix a c` equal `a`. -/
theorem transZigZagMatrix_diag [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) (i : Fin M) :
    transZigZagMatrix a c i i = a i := by simp

/-- Off-diagonal entries in 0-based even columns of `transZigZagMatrix` vanish. -/
theorem transZigZagMatrix_of_even_col [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (hj : Even j.val) (hij : i ≠ j) : transZigZagMatrix a c i j = 0 :=
  zigZagMatrix_of_even_row a c hj (Ne.symm hij)

/-- Off-diagonal entries in 0-based odd rows of `transZigZagMatrix` vanish. -/
theorem transZigZagMatrix_of_odd_row [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (hi : Odd i.val) (hij : i ≠ j) : transZigZagMatrix a c i j = 0 := by
  rw [transZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | grind

/-- Subdiagonal entry `(i, j)` with `j + 1 = i` in a 0-based even row of `transZigZagMatrix`. -/
theorem transZigZagMatrix_subdiag_of_even [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (hi : Even i.val) (hij : j.val + 1 = i.val) :
    transZigZagMatrix a c i j = c ⟨j.val, by omega⟩ := by
  have hj : Odd j.val := by grind
  exact zigZagMatrix_supdiag_of_odd a c hj hij

/-- Superdiagonal entry `(i, j)` with `i + 1 = j` in a 0-based even row of `transZigZagMatrix`. -/
theorem transZigZagMatrix_supdiag_of_even [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (hi : Even i.val) (hij : i.val + 1 = j.val) :
    transZigZagMatrix a c i j = c ⟨i.val, by omega⟩ := by
  have hj : Odd j.val := by grind
  exact zigZagMatrix_subdiag_of_odd a c hj hij

/-- Entries of `transZigZagMatrix` at index distance strictly greater than `1` vanish. -/
theorem transZigZagMatrix_of_one_lt_dist [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R)
    {i j : Fin M} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : transZigZagMatrix a c i j = 0 :=
  zigZagMatrix_of_one_lt_dist a c h.symm

/-- Setting the off-diagonal parameter vector `c = 0` yields `Matrix.diagonal a`. -/
theorem transZigZagMatrix_zero_offdiag [Zero R] (a : Fin M → R) :
    transZigZagMatrix a (0 : Fin (M - 1) → R) = Matrix.diagonal a := by
  rw [transZigZagMatrix_def, zigZagMatrix_zero_offdiag, Matrix.diagonal_transpose]

/-- The zero transposed zig-zag matrix vanishes. -/
@[simp] theorem transZigZagMatrix_zero [Zero R] :
    transZigZagMatrix (0 : Fin M → R) (0 : Fin (M - 1) → R) = 0 := by
  rw [transZigZagMatrix_def, zigZagMatrix_zero, Matrix.transpose_zero]

/-- The transposed zig-zag matrix with unit diagonal `1` and zero off-diagonal `0` is `1`. -/
@[simp] theorem transZigZagMatrix_one_zero [Zero R] [One R] :
    transZigZagMatrix (1 : Fin M → R) (0 : Fin (M - 1) → R) = 1 := by
  rw [transZigZagMatrix_def, zigZagMatrix_one_zero, Matrix.transpose_one]

/-- `transZigZagMatrix` is additive in the parameter pair `(a, c)`. -/
theorem transZigZagMatrix_add [AddZeroClass R] (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    transZigZagMatrix (a + b) (c + d) = transZigZagMatrix a c + transZigZagMatrix b d := by
  ext i j; exact Matrix.ext_iff.mpr (zigZagMatrix_add a b c d) j i

/-- `transZigZagMatrix` commutes with negation of `(a, c)`. -/
theorem transZigZagMatrix_neg [AddGroup R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    transZigZagMatrix (-a) (-c) = -transZigZagMatrix a c := by
  ext i j; exact Matrix.ext_iff.mpr (zigZagMatrix_neg a c) j i

/-- `transZigZagMatrix` commutes with subtraction of parameter pairs. -/
theorem transZigZagMatrix_sub [AddGroup R] (a b : Fin M → R) (c d : Fin (M - 1) → R) :
    transZigZagMatrix (a - b) (c - d) = transZigZagMatrix a c - transZigZagMatrix b d := by
  ext i j; exact Matrix.ext_iff.mpr (zigZagMatrix_sub a b c d) j i

/-- `transZigZagMatrix` commutes with scalar multiplication of `(a, c)`. -/
theorem transZigZagMatrix_smul {S : Type*} [Zero S] [SMulZeroClass R S]
    (r : R) (a : Fin M → S) (c : Fin (M - 1) → S) :
    transZigZagMatrix (r • a) (r • c) = r • transZigZagMatrix a c := by
  ext i j; exact Matrix.ext_iff.mpr (zigZagMatrix_smul r a c) j i

/-- Entrywise application of a zero-preserving map commutes with `transZigZagMatrix`. -/
theorem transZigZagMatrix_map {S : Type*} [Zero R] [Zero S]
    (a : Fin M → R) (c : Fin (M - 1) → R) (f : R → S) (hf : f 0 = 0) :
    (transZigZagMatrix a c).map f = transZigZagMatrix (f ∘ a) (f ∘ c) := by
  ext i j; exact Matrix.ext_iff.mpr (zigZagMatrix_map a c f hf) j i

/-- Injectivity of the parameter map `(a, c) ↦ transZigZagMatrix a c`. -/
theorem transZigZagMatrix_injective [Zero R] :
    Function.Injective (fun p : (Fin M → R) × (Fin (M - 1) → R) ↦ transZigZagMatrix p.1 p.2) := by
  rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
  have h' : zigZagMatrix a₁ c₁ = zigZagMatrix a₂ c₂ := by simpa using congrArg Matrix.transpose h
  exact zigZagMatrix_injective h'

/-- Equality characterization for `transZigZagMatrix`. -/
theorem transZigZagMatrix_eq_iff [Zero R] (a₁ a₂ : Fin M → R) (c₁ c₂ : Fin (M - 1) → R) :
    transZigZagMatrix a₁ c₁ = transZigZagMatrix a₂ c₂ ↔ a₁ = a₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ Prod.mk.inj (transZigZagMatrix_injective h), fun ⟨ha, hc⟩ ↦ by rw [ha, hc]⟩

/-- Predicate asserting that an $M \times M$ matrix has the zig-zag matrix form
$H^{(ZZM)}(\vec{a}, \vec{c})$. -/
def IsZigZagMatrix [Zero R] (A : Matrix (Fin M) (Fin M) R) : Prop :=
  ∃ (a : Fin M → R) (c : Fin (M - 1) → R), A = zigZagMatrix a c

/-- Defining equation for `IsZigZagMatrix`. -/
theorem isZigZagMatrix_def [Zero R] (A : Matrix (Fin M) (Fin M) R) :
    IsZigZagMatrix A = ∃ (a : Fin M → R) (c : Fin (M - 1) → R), A = zigZagMatrix a c := rfl

/-- Unfolding equivalence for `IsZigZagMatrix`. -/
theorem isZigZagMatrix_iff [Zero R] {A : Matrix (Fin M) (Fin M) R} :
    IsZigZagMatrix A ↔ ∃ (a : Fin M → R) (c : Fin (M - 1) → R), A = zigZagMatrix a c := Iff.rfl

/-- Every `zigZagMatrix a c` satisfies `IsZigZagMatrix`. -/
theorem isZigZagMatrix_zigZagMatrix [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    IsZigZagMatrix (zigZagMatrix a c) := ⟨a, c, rfl⟩

/-- Entrywise support characterization of `IsZigZagMatrix`. -/
theorem isZigZagMatrix_iff_entries [Zero R] {A : Matrix (Fin M) (Fin M) R} :
    IsZigZagMatrix A ↔
      ∀ i j : Fin M, i ≠ j → ¬(Odd i.val ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val)) →
        A i j = 0 := by
  constructor
  · rintro ⟨a, c, rfl⟩ i j hij hnot
    rw [zigZagMatrix_apply]; split_ifs <;> first | rfl | grind
  · intro hA
    let a : Fin M → R := fun i ↦ A i i
    let c : Fin (M - 1) → R := fun k ↦
      if Even k.val then A ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩
      else A ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
    refine ⟨a, c, ?_⟩
    ext i j; rw [zigZagMatrix_apply]
    by_cases h1 : i = j
    · subst h1; simp [a]
    · rw [ite_eq_right h1]
      by_cases h2 : Odd i.val ∧ j.val + 1 = i.val
      · rw [dite_eq_left h2]
        have hj : Even j.val := by grind
        have hidx : (⟨j.val + 1, by omega⟩ : Fin M) = i := Fin.ext h2.2
        simp [c, hj, hidx]
      · rw [dite_eq_right h2]
        by_cases h3 : Odd i.val ∧ i.val + 1 = j.val
        · rw [dite_eq_left h3]
          have hi : ¬Even i.val := by grind
          have hidx : (⟨i.val + 1, by omega⟩ : Fin M) = j := Fin.ext h3.2
          simp [c, hi, hidx]
        · rw [dite_eq_right h3]; exact hA i j h1 (by grind)

/-- Predicate asserting that an $M \times M$ matrix has the transposed zig-zag matrix form
$H^{(TZZM)}(\vec{a}, \vec{c})$. -/
def IsTransZigZagMatrix [Zero R] (A : Matrix (Fin M) (Fin M) R) : Prop :=
  ∃ (a : Fin M → R) (c : Fin (M - 1) → R), A = transZigZagMatrix a c

/-- Defining equation for `IsTransZigZagMatrix`. -/
theorem isTransZigZagMatrix_def [Zero R] (A : Matrix (Fin M) (Fin M) R) :
    IsTransZigZagMatrix A =
      ∃ (a : Fin M → R) (c : Fin (M - 1) → R), A = transZigZagMatrix a c := rfl

/-- Unfolding equivalence for `IsTransZigZagMatrix`. -/
theorem isTransZigZagMatrix_iff [Zero R] {A : Matrix (Fin M) (Fin M) R} :
    IsTransZigZagMatrix A ↔
      ∃ (a : Fin M → R) (c : Fin (M - 1) → R), A = transZigZagMatrix a c := Iff.rfl

/-- Every `transZigZagMatrix a c` satisfies `IsTransZigZagMatrix`. -/
theorem isTransZigZagMatrix_transZigZagMatrix [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    IsTransZigZagMatrix (transZigZagMatrix a c) := ⟨a, c, rfl⟩

/-- `A` is a transposed zig-zag matrix if and only if `Aᵀ` is a zig-zag matrix. -/
theorem isTransZigZagMatrix_iff_transpose_isZigZagMatrix [Zero R] {A : Matrix (Fin M) (Fin M) R} :
    IsTransZigZagMatrix A ↔ IsZigZagMatrix Aᵀ := by
  constructor
  · rintro ⟨a, c, rfl⟩; exact ⟨a, c, transZigZagMatrix_transpose a c⟩
  · rintro ⟨a, c, h⟩; exact ⟨a, c, by rw [← Matrix.transpose_transpose A, h]; rfl⟩

/-- `A` is a zig-zag matrix if and only if `Aᵀ` is a transposed zig-zag matrix. -/
theorem isZigZagMatrix_iff_transpose_isTransZigZagMatrix [Zero R] {A : Matrix (Fin M) (Fin M) R} :
    IsZigZagMatrix A ↔ IsTransZigZagMatrix Aᵀ := by
  rw [isTransZigZagMatrix_iff_transpose_isZigZagMatrix, Matrix.transpose_transpose]

/-- Entrywise support characterization of `IsTransZigZagMatrix`. -/
theorem isTransZigZagMatrix_iff_entries [Zero R] {A : Matrix (Fin M) (Fin M) R} :
    IsTransZigZagMatrix A ↔
      ∀ i j : Fin M, i ≠ j → ¬(Even i.val ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val)) →
        A i j = 0 := by
  rw [isTransZigZagMatrix_iff_transpose_isZigZagMatrix, isZigZagMatrix_iff_entries]
  refine ⟨fun h i j hij hnot ↦ h j i (Ne.symm hij) (by grind),
    fun h j i hji hnot ↦ h i j (Ne.symm hji) (by grind)⟩

/-- Embedding of `zigZagMatrix a c` into `Matrix.RcfMatrix (Fin M) R`. -/
def zigZagRcfMatrix [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    Matrix.RcfMatrix (Fin M) R where
  entry := zigZagMatrix a c
  finite_row _ := Set.toFinite _
  finite_col _ := Set.toFinite _

/-- Embedding of `transZigZagMatrix a c` into `Matrix.RcfMatrix (Fin M) R`. -/
def transZigZagRcfMatrix [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    Matrix.RcfMatrix (Fin M) R := (zigZagRcfMatrix a c).transpose

/-- Entry evaluation of `zigZagRcfMatrix`. -/
@[simp, grind =] theorem zigZagRcfMatrix_entry [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (zigZagRcfMatrix a c).entry = zigZagMatrix a c := rfl

/-- Entry evaluation of `transZigZagRcfMatrix`. -/
@[simp, grind =]
theorem transZigZagRcfMatrix_entry [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (transZigZagRcfMatrix a c).entry = transZigZagMatrix a c := by funext i j; rfl

/-- Transpose of `zigZagRcfMatrix` is `transZigZagRcfMatrix`. -/
@[simp] theorem zigZagRcfMatrix_transpose [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (zigZagRcfMatrix a c).transpose = transZigZagRcfMatrix a c := rfl

/-- Transpose of `transZigZagRcfMatrix` is `zigZagRcfMatrix`. -/
@[simp] theorem transZigZagRcfMatrix_transpose [Zero R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (transZigZagRcfMatrix a c).transpose = zigZagRcfMatrix a c :=
  Matrix.RcfMatrix.transpose_transpose _

/-- `Matrix.RcfMatrix.toMatrixAlgEquiv` sends `zigZagRcfMatrix a c` to `zigZagMatrix a c`. -/
@[simp] theorem zigZagRcfMatrix_toMatrixAlgEquiv {k : Type*}
    [CommSemiring k] [Semiring R] [Algebra k R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    Matrix.RcfMatrix.toMatrixAlgEquiv k (zigZagRcfMatrix a c) = zigZagMatrix a c := by
  ext i j; simp [Matrix.RcfMatrix.toMatrixAlgEquiv_apply]

/-- Inverse of `Matrix.RcfMatrix.toMatrixAlgEquiv` sends `zigZagMatrix a c` to
`zigZagRcfMatrix a c`. -/
@[simp] theorem toMatrixAlgEquiv_symm_zigZagMatrix {k : Type*}
    [CommSemiring k] [Semiring R] [Algebra k R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (Matrix.RcfMatrix.toMatrixAlgEquiv k).symm (zigZagMatrix a c) = zigZagRcfMatrix a c := by
  ext i j; simp [Matrix.RcfMatrix.toMatrixAlgEquiv_symm_apply]

/-- `Matrix.RcfMatrix.toMatrixAlgEquiv` sends `transZigZagRcfMatrix a c` to
`transZigZagMatrix a c`. -/
@[simp] theorem transZigZagRcfMatrix_toMatrixAlgEquiv {k : Type*}
    [CommSemiring k] [Semiring R] [Algebra k R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    Matrix.RcfMatrix.toMatrixAlgEquiv k (transZigZagRcfMatrix a c) = transZigZagMatrix a c := by
  ext i j; rw [Matrix.RcfMatrix.toMatrixAlgEquiv_apply, transZigZagRcfMatrix_entry]

/-- Inverse of `Matrix.RcfMatrix.toMatrixAlgEquiv` sends `transZigZagMatrix a c` to
`transZigZagRcfMatrix a c`. -/
@[simp] theorem toMatrixAlgEquiv_symm_transZigZagMatrix {k : Type*}
    [CommSemiring k] [Semiring R] [Algebra k R] (a : Fin M → R) (c : Fin (M - 1) → R) :
    (Matrix.RcfMatrix.toMatrixAlgEquiv k).symm (transZigZagMatrix a c) =
      transZigZagRcfMatrix a c := by
  ext i j; rw [Matrix.RcfMatrix.toMatrixAlgEquiv_symm_apply, transZigZagRcfMatrix_entry]

/-- Entrywise ring homomorphism compatibility for `zigZagRcfMatrix`. -/
theorem zigZagRcfMatrix_mapEntry {S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (a : Fin M → R) (c : Fin (M - 1) → R) :
    Matrix.RcfMatrix.mapEntry φ (zigZagRcfMatrix a c) = zigZagRcfMatrix (φ ∘ a) (φ ∘ c) := by
  ext i j
  rw [Matrix.RcfMatrix.entry_mapEntry, zigZagRcfMatrix_entry, zigZagRcfMatrix_entry]
  exact Matrix.ext_iff.mpr (zigZagMatrix_map a c φ (map_zero φ)) i j

end FiniteZZM

/-! ### Infinite-dimensional ($M = \infty$, indexed by `ℕ`) ZZM and TZZM -/

section InfiniteZZM

variable {R : Type*}

/-- The infinite-dimensional zig-zag matrix $H^{(ZZM)}(\vec{a}, \vec{c})$ indexed by `ℕ × ℕ`,
with diagonal `a` and off-diagonal `c` in 0-based odd rows (`Odd i`). -/
def infZigZagMatrix [Zero R] (a c : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    if i = j then a i
    else if Odd i ∧ j + 1 = i then c j
    else if Odd i ∧ i + 1 = j then c i
    else 0

/-- Defining formula for `infZigZagMatrix`. -/
theorem infZigZagMatrix_def [Zero R] (a c : ℕ → R) :
    infZigZagMatrix a c = Matrix.of fun i j ↦
      if i = j then a i
      else if Odd i ∧ j + 1 = i then c j
      else if Odd i ∧ i + 1 = j then c i
      else 0 := rfl

/-- Entrywise evaluation formula for `infZigZagMatrix`. -/
@[simp, grind =] theorem infZigZagMatrix_apply [Zero R] (a c : ℕ → R) (i j : ℕ) :
    infZigZagMatrix a c i j =
      if i = j then a i
      else if Odd i ∧ j + 1 = i then c j
      else if Odd i ∧ i + 1 = j then c i
      else 0 := rfl
/-- Diagonal entries of `infZigZagMatrix a c` equal `a`. -/
theorem infZigZagMatrix_diag [Zero R] (a c : ℕ → R) (i : ℕ) :
    infZigZagMatrix a c i i = a i := by simp
/-- Off-diagonal entries in 0-based even rows of `infZigZagMatrix` vanish. -/
theorem infZigZagMatrix_of_even_row [Zero R] (a c : ℕ → R) {i j : ℕ} (hi : Even i) (hij : i ≠ j) :
    infZigZagMatrix a c i j = 0 := by
  have hodd : ¬Odd i := Nat.not_odd_iff_even.mpr hi
  simp [hij, hodd]
/-- Subdiagonal entry `(i, j)` with `j + 1 = i` in a 0-based odd row of `infZigZagMatrix`. -/
theorem infZigZagMatrix_subdiag_of_odd [Zero R] (a c : ℕ → R) {i j : ℕ} (hi : Odd i)
    (hij : j + 1 = i) : infZigZagMatrix a c i j = c j := by
  rw [infZigZagMatrix_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Superdiagonal entry `(i, j)` with `i + 1 = j` in a 0-based odd row of `infZigZagMatrix`. -/
theorem infZigZagMatrix_supdiag_of_odd [Zero R] (a c : ℕ → R) {i j : ℕ} (hi : Odd i)
    (hij : i + 1 = j) : infZigZagMatrix a c i j = c i := by
  rw [infZigZagMatrix_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Any entry of `infZigZagMatrix` outside the main, sub-, and super-diagonals vanishes. -/
theorem infZigZagMatrix_eq_zero_of_not_adj [Zero R] (a c : ℕ → R)
    {i j : ℕ} (h0 : i ≠ j) (hsub : j + 1 ≠ i) (hsup : i + 1 ≠ j) :
    infZigZagMatrix a c i j = 0 := by
  rw [infZigZagMatrix_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Entries of `infZigZagMatrix` at index distance strictly greater than `1` vanish. -/
theorem infZigZagMatrix_of_one_lt_dist [Zero R] (a c : ℕ → R)
    {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) : infZigZagMatrix a c i j = 0 :=
  infZigZagMatrix_eq_zero_of_not_adj a c (by omega) (by omega) (by omega)
/-- Setting `c = 0` in `infZigZagMatrix` yields `Matrix.diagonal a`. -/
theorem infZigZagMatrix_zero_offdiag [Zero R] (a : ℕ → R) :
    infZigZagMatrix a (0 : ℕ → R) = Matrix.diagonal a := by
  ext i j; rw [infZigZagMatrix_apply, Matrix.diagonal_apply]; split_ifs <;> rfl
/-- The zero infinite zig-zag matrix vanishes. -/
@[simp] theorem infZigZagMatrix_zero [Zero R] :
    infZigZagMatrix (0 : ℕ → R) (0 : ℕ → R) = 0 := by
  ext i j; rw [infZigZagMatrix_apply, Matrix.zero_apply]; split_ifs <;> rfl
/-- The infinite zig-zag matrix with unit diagonal `1` and zero off-diagonal `0` is `1`. -/
@[simp] theorem infZigZagMatrix_one_zero [Zero R] [One R] :
    infZigZagMatrix (1 : ℕ → R) (0 : ℕ → R) = 1 := by
  ext i j; rw [infZigZagMatrix_apply, Matrix.one_apply]; split_ifs <;> rfl
/-- `infZigZagMatrix` is additive in `(a, c)`. -/
theorem infZigZagMatrix_add [AddZeroClass R] (a b c d : ℕ → R) :
    infZigZagMatrix (a + b) (c + d) = infZigZagMatrix a c + infZigZagMatrix b d := by
  ext i j; simp only [infZigZagMatrix_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
/-- `infZigZagMatrix` commutes with negation of `(a, c)`. -/
theorem infZigZagMatrix_neg [AddGroup R] (a c : ℕ → R) :
    infZigZagMatrix (-a) (-c) = -infZigZagMatrix a c := by
  ext i j; simp only [infZigZagMatrix_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp
/-- `infZigZagMatrix` commutes with subtraction of `(a, c)`. -/
theorem infZigZagMatrix_sub [AddGroup R] (a b c d : ℕ → R) :
    infZigZagMatrix (a - b) (c - d) = infZigZagMatrix a c - infZigZagMatrix b d := by
  ext i j; simp only [infZigZagMatrix_apply, Matrix.sub_apply, Pi.sub_apply]; split_ifs <;> simp
/-- `infZigZagMatrix` commutes with scalar multiplication of `(a, c)`. -/
theorem infZigZagMatrix_smul {S : Type*} [Zero S] [SMulZeroClass R S] (r : R) (a c : ℕ → S) :
    infZigZagMatrix (r • a) (r • c) = r • infZigZagMatrix a c := by
  ext i j; simp only [infZigZagMatrix_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp
/-- Entrywise application of a zero-preserving map commutes with `infZigZagMatrix`. -/
theorem infZigZagMatrix_map {S : Type*} [Zero R] [Zero S]
    (a c : ℕ → R) (f : R → S) (hf : f 0 = 0) :
    (infZigZagMatrix a c).map f = infZigZagMatrix (f ∘ a) (f ∘ c) := by
  ext i j; simp only [Matrix.map_apply, infZigZagMatrix_apply, Function.comp_apply]
  split_ifs <;> simp [hf]
/-- Injectivity of the parameter map `(a, c) ↦ infZigZagMatrix a c`. -/
theorem infZigZagMatrix_injective [Zero R] :
    Function.Injective (fun p : (ℕ → R) × (ℕ → R) ↦ infZigZagMatrix p.1 p.2) := by
  rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
  have h' : infZigZagMatrix a₁ c₁ = infZigZagMatrix a₂ c₂ := h
  refine Prod.ext (funext fun i ↦ by simpa using Matrix.ext_iff.mpr h' i i) (funext fun k ↦ ?_)
  rcases Nat.even_or_odd k with hk | hk
  · have hij := Matrix.ext_iff.mpr h' (k + 1) k
    rwa [infZigZagMatrix_subdiag_of_odd a₁ c₁ hk.add_one rfl,
      infZigZagMatrix_subdiag_of_odd a₂ c₂ hk.add_one rfl] at hij
  · have hij := Matrix.ext_iff.mpr h' k (k + 1)
    rwa [infZigZagMatrix_supdiag_of_odd a₁ c₁ hk rfl,
      infZigZagMatrix_supdiag_of_odd a₂ c₂ hk rfl] at hij
/-- Equality characterization for `infZigZagMatrix`. -/
theorem infZigZagMatrix_eq_iff [Zero R] (a₁ a₂ c₁ c₂ : ℕ → R) :
    infZigZagMatrix a₁ c₁ = infZigZagMatrix a₂ c₂ ↔ a₁ = a₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ Prod.mk.inj (infZigZagMatrix_injective h), fun ⟨ha, hc⟩ ↦ by rw [ha, hc]⟩

/-- The infinite-dimensional transposed zig-zag matrix
$H^{(TZZM)}(\vec{a}, \vec{c}) = (H^{(ZZM)}(\vec{a}, \vec{c}))^T$ indexed by `ℕ × ℕ`. -/
def infTransZigZagMatrix [Zero R] (a c : ℕ → R) : Matrix ℕ ℕ R := (infZigZagMatrix a c)ᵀ
/-- Defining formula for `infTransZigZagMatrix`. -/
theorem infTransZigZagMatrix_def [Zero R] (a c : ℕ → R) :
    infTransZigZagMatrix a c = (infZigZagMatrix a c)ᵀ := rfl
/-- The transpose of `infZigZagMatrix a c` is `infTransZigZagMatrix a c`. -/
@[simp] theorem infZigZagMatrix_transpose [Zero R] (a c : ℕ → R) :
    (infZigZagMatrix a c)ᵀ = infTransZigZagMatrix a c := rfl
/-- The transpose of `infTransZigZagMatrix a c` is `infZigZagMatrix a c`. -/
@[simp] theorem infTransZigZagMatrix_transpose [Zero R] (a c : ℕ → R) :
    (infTransZigZagMatrix a c)ᵀ = infZigZagMatrix a c := Matrix.transpose_transpose _
/-- Entrywise evaluation of `infTransZigZagMatrix` in terms of `infZigZagMatrix`. -/
@[simp, grind =] theorem infTransZigZagMatrix_apply [Zero R] (a c : ℕ → R) (i j : ℕ) :
    infTransZigZagMatrix a c i j = infZigZagMatrix a c j i := rfl
/-- Explicit conditional entrywise formula for `infTransZigZagMatrix`. -/
theorem infTransZigZagMatrix_apply_ite [Zero R] (a c : ℕ → R) (i j : ℕ) :
    infTransZigZagMatrix a c i j =
      if i = j then a i
      else if Even i ∧ i + 1 = j then c i
      else if Even i ∧ j + 1 = i then c j
      else 0 := by
  rw [infTransZigZagMatrix_apply, infZigZagMatrix_apply]; split_ifs <;> first | rfl | grind
/-- Diagonal entries of `infTransZigZagMatrix a c` equal `a`. -/
theorem infTransZigZagMatrix_diag [Zero R] (a c : ℕ → R) (i : ℕ) :
    infTransZigZagMatrix a c i i = a i := by simp
/-- Off-diagonal entries in 0-based even columns of `infTransZigZagMatrix` vanish. -/
theorem infTransZigZagMatrix_of_even_col [Zero R] (a c : ℕ → R)
    {i j : ℕ} (hj : Even j) (hij : i ≠ j) : infTransZigZagMatrix a c i j = 0 :=
  infZigZagMatrix_of_even_row a c hj (Ne.symm hij)
/-- Off-diagonal entries in 0-based odd rows of `infTransZigZagMatrix` vanish. -/
theorem infTransZigZagMatrix_of_odd_row [Zero R] (a c : ℕ → R)
    {i j : ℕ} (hi : Odd i) (hij : i ≠ j) : infTransZigZagMatrix a c i j = 0 := by
  rw [infTransZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | grind
/-- Subdiagonal entry `(i, j)` with `j + 1 = i` in a 0-based even row of `infTransZigZagMatrix`.
-/
theorem infTransZigZagMatrix_subdiag_of_even [Zero R] (a c : ℕ → R)
    {i j : ℕ} (hi : Even i) (hij : j + 1 = i) : infTransZigZagMatrix a c i j = c j := by
  have hj : Odd j := by grind
  exact infZigZagMatrix_supdiag_of_odd a c hj hij
/-- Superdiagonal entry `(i, j)` with `i + 1 = j` in a 0-based even row of `infTransZigZagMatrix`.
-/
theorem infTransZigZagMatrix_supdiag_of_even [Zero R] (a c : ℕ → R)
    {i j : ℕ} (hi : Even i) (hij : i + 1 = j) : infTransZigZagMatrix a c i j = c i := by
  have hj : Odd j := by grind
  exact infZigZagMatrix_subdiag_of_odd a c hj hij
/-- Entries of `infTransZigZagMatrix` at index distance strictly greater than `1` vanish. -/
theorem infTransZigZagMatrix_of_one_lt_dist [Zero R] (a c : ℕ → R)
    {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) : infTransZigZagMatrix a c i j = 0 :=
  infZigZagMatrix_of_one_lt_dist a c h.symm
/-- Setting `c = 0` in `infTransZigZagMatrix` yields `Matrix.diagonal a`. -/
theorem infTransZigZagMatrix_zero_offdiag [Zero R] (a : ℕ → R) :
    infTransZigZagMatrix a (0 : ℕ → R) = Matrix.diagonal a := by
  rw [infTransZigZagMatrix_def, infZigZagMatrix_zero_offdiag, Matrix.diagonal_transpose]
/-- The zero infinite transposed zig-zag matrix vanishes. -/
@[simp] theorem infTransZigZagMatrix_zero [Zero R] :
    infTransZigZagMatrix (0 : ℕ → R) (0 : ℕ → R) = 0 := by
  rw [infTransZigZagMatrix_def, infZigZagMatrix_zero, Matrix.transpose_zero]
/-- The infinite transposed zig-zag matrix with unit diagonal `1` and zero off-diagonal is `1`.
-/
@[simp] theorem infTransZigZagMatrix_one_zero [Zero R] [One R] :
    infTransZigZagMatrix (1 : ℕ → R) (0 : ℕ → R) = 1 := by
  rw [infTransZigZagMatrix_def, infZigZagMatrix_one_zero, Matrix.transpose_one]
/-- `infTransZigZagMatrix` is additive in `(a, c)`. -/
theorem infTransZigZagMatrix_add [AddZeroClass R] (a b c d : ℕ → R) :
    infTransZigZagMatrix (a + b) (c + d) =
      infTransZigZagMatrix a c + infTransZigZagMatrix b d := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_add a b c d) j i
/-- `infTransZigZagMatrix` commutes with negation of `(a, c)`. -/
theorem infTransZigZagMatrix_neg [AddGroup R] (a c : ℕ → R) :
    infTransZigZagMatrix (-a) (-c) = -infTransZigZagMatrix a c := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_neg a c) j i
/-- `infTransZigZagMatrix` commutes with subtraction of `(a, c)`. -/
theorem infTransZigZagMatrix_sub [AddGroup R] (a b c d : ℕ → R) :
    infTransZigZagMatrix (a - b) (c - d) =
      infTransZigZagMatrix a c - infTransZigZagMatrix b d := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_sub a b c d) j i
/-- `infTransZigZagMatrix` commutes with scalar multiplication of `(a, c)`. -/
theorem infTransZigZagMatrix_smul {S : Type*} [Zero S] [SMulZeroClass R S] (r : R) (a c : ℕ → S) :
    infTransZigZagMatrix (r • a) (r • c) = r • infTransZigZagMatrix a c := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_smul r a c) j i
/-- Entrywise application of a zero-preserving map commutes with `infTransZigZagMatrix`. -/
theorem infTransZigZagMatrix_map {S : Type*} [Zero R] [Zero S]
    (a c : ℕ → R) (f : R → S) (hf : f 0 = 0) :
    (infTransZigZagMatrix a c).map f = infTransZigZagMatrix (f ∘ a) (f ∘ c) := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_map a c f hf) j i

/-- Row `i` of `infZigZagMatrix a c` is supported inside `{i - 1, i, i + 1}`. -/
theorem infZigZagMatrix_row_support_subset [Zero R] (a c : ℕ → R) (i : ℕ) :
    {j : ℕ | infZigZagMatrix a c i j ≠ 0} ⊆ ({i - 1, i, i + 1} : Finset ℕ) := by
  intro j hj
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3⟩
  exact hj (infZigZagMatrix_eq_zero_of_not_adj a c (Ne.symm h2) (by omega) (Ne.symm h3))
/-- Column `j` of `infZigZagMatrix a c` is supported inside `{j - 1, j, j + 1}`. -/
theorem infZigZagMatrix_col_support_subset [Zero R] (a c : ℕ → R) (j : ℕ) :
    {i : ℕ | infZigZagMatrix a c i j ≠ 0} ⊆ ({j - 1, j, j + 1} : Finset ℕ) := by
  intro i hi
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3⟩
  exact hi (infZigZagMatrix_eq_zero_of_not_adj a c h2 (Ne.symm h3) (by omega))
/-- Every `infZigZagMatrix a c` is both column-finite and row-finite. -/
theorem isRowColFinite_infZigZagMatrix [Zero R] (a c : ℕ → R) :
    (infZigZagMatrix a c).IsRowColFinite :=
  ⟨fun j ↦ (({j - 1, j, j + 1} : Finset ℕ).finite_toSet).subset
      (infZigZagMatrix_col_support_subset a c j),
   fun i ↦ (({i - 1, i, i + 1} : Finset ℕ).finite_toSet).subset
      (infZigZagMatrix_row_support_subset a c i)⟩
/-- Every `infTransZigZagMatrix a c` is both column-finite and row-finite. -/
theorem isRowColFinite_infTransZigZagMatrix [Zero R] (a c : ℕ → R) :
    (infTransZigZagMatrix a c).IsRowColFinite :=
  ⟨(isRowColFinite_infZigZagMatrix a c).2, (isRowColFinite_infZigZagMatrix a c).1⟩

/-- The infinite-dimensional zig-zag matrix realized as an element of `Matrix.RcfMatrix ℕ R`. -/
def infZigZagRcfMatrix [Zero R] (a c : ℕ → R) : Matrix.RcfMatrix ℕ R where
  entry := infZigZagMatrix a c
  finite_row := (isRowColFinite_infZigZagMatrix a c).2
  finite_col := (isRowColFinite_infZigZagMatrix a c).1
/-- The infinite-dimensional transposed zig-zag matrix realized in `Matrix.RcfMatrix ℕ R`. -/
def infTransZigZagRcfMatrix [Zero R] (a c : ℕ → R) : Matrix.RcfMatrix ℕ R :=
  (infZigZagRcfMatrix a c).transpose
/-- Entry evaluation of `infZigZagRcfMatrix`. -/
@[simp, grind =] theorem infZigZagRcfMatrix_entry [Zero R] (a c : ℕ → R) :
    (infZigZagRcfMatrix a c).entry = infZigZagMatrix a c := rfl
/-- Entry evaluation of `infTransZigZagRcfMatrix`. -/
@[simp, grind =] theorem infTransZigZagRcfMatrix_entry [Zero R] (a c : ℕ → R) :
    (infTransZigZagRcfMatrix a c).entry = infTransZigZagMatrix a c := by funext i j; rfl
/-- Transpose of `infZigZagRcfMatrix` is `infTransZigZagRcfMatrix`. -/
@[simp] theorem infZigZagRcfMatrix_transpose [Zero R] (a c : ℕ → R) :
    (infZigZagRcfMatrix a c).transpose = infTransZigZagRcfMatrix a c := rfl
/-- Transpose of `infTransZigZagRcfMatrix` is `infZigZagRcfMatrix`. -/
@[simp] theorem infTransZigZagRcfMatrix_transpose [Zero R] (a c : ℕ → R) :
    (infTransZigZagRcfMatrix a c).transpose = infZigZagRcfMatrix a c :=
  Matrix.RcfMatrix.transpose_transpose _
/-- The zero `infZigZagRcfMatrix` vanishes. -/
@[simp] theorem infZigZagRcfMatrix_zero [Zero R] :
    infZigZagRcfMatrix (0 : ℕ → R) (0 : ℕ → R) = 0 := by
  ext i j; exact Matrix.ext_iff.mpr infZigZagMatrix_zero i j
/-- The `infZigZagRcfMatrix` with unit diagonal `1` and zero off-diagonal `0` is `1`. -/
@[simp] theorem infZigZagRcfMatrix_one_zero [Zero R] [One R] :
    infZigZagRcfMatrix (1 : ℕ → R) (0 : ℕ → R) = 1 := by
  classical
  ext i j
  rw [infZigZagRcfMatrix_entry, Matrix.RcfMatrix.entry_one]
  exact Matrix.ext_iff.mpr infZigZagMatrix_one_zero i j
/-- `infZigZagRcfMatrix` is additive in `(a, c)`. -/
theorem infZigZagRcfMatrix_add [AddCommMonoid R] (a b c d : ℕ → R) :
    infZigZagRcfMatrix (a + b) (c + d) = infZigZagRcfMatrix a c + infZigZagRcfMatrix b d := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_add a b c d) i j
/-- `infZigZagRcfMatrix` commutes with negation of `(a, c)`. -/
theorem infZigZagRcfMatrix_neg [AddCommGroup R] (a c : ℕ → R) :
    infZigZagRcfMatrix (-a) (-c) = -infZigZagRcfMatrix a c := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_neg a c) i j
/-- `infZigZagRcfMatrix` commutes with subtraction of `(a, c)`. -/
theorem infZigZagRcfMatrix_sub [AddCommGroup R] (a b c d : ℕ → R) :
    infZigZagRcfMatrix (a - b) (c - d) = infZigZagRcfMatrix a c - infZigZagRcfMatrix b d := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_sub a b c d) i j
/-- `infZigZagRcfMatrix` commutes with scalar multiplication of `(a, c)`. -/
theorem infZigZagRcfMatrix_smul {S : Type*} [Zero S] [SMulZeroClass R S] (r : R) (a c : ℕ → S) :
    infZigZagRcfMatrix (r • a) (r • c) = r • infZigZagRcfMatrix a c := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_smul r a c) i j
/-- Entrywise ring homomorphism compatibility for `infZigZagRcfMatrix`. -/
theorem infZigZagRcfMatrix_mapEntry {S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (a c : ℕ → R) :
    Matrix.RcfMatrix.mapEntry φ (infZigZagRcfMatrix a c) = infZigZagRcfMatrix (φ ∘ a) (φ ∘ c) := by
  ext i j
  rw [Matrix.RcfMatrix.entry_mapEntry, infZigZagRcfMatrix_entry, infZigZagRcfMatrix_entry]
  exact Matrix.ext_iff.mpr (infZigZagMatrix_map a c φ (map_zero φ)) i j
/-- Entrywise ring homomorphism compatibility for `infTransZigZagRcfMatrix`. -/
theorem infTransZigZagRcfMatrix_mapEntry {S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (a c : ℕ → R) :
    Matrix.RcfMatrix.mapEntry φ (infTransZigZagRcfMatrix a c) =
      infTransZigZagRcfMatrix (φ ∘ a) (φ ∘ c) := by
  ext i j
  rw [Matrix.RcfMatrix.entry_mapEntry, infTransZigZagRcfMatrix_entry,
    infTransZigZagRcfMatrix_entry]
  exact Matrix.ext_iff.mpr (infTransZigZagMatrix_map a c φ (map_zero φ)) i j

/-- The infinite-dimensional zig-zag matrix realized as an element of `Matrix.ColFinite ℕ R`. -/
def infZigZagColFinite [Ring R] (a c : ℕ → R) : Matrix.ColFinite ℕ R :=
  Matrix.ColFinite.ofMatrix (infZigZagMatrix a c) (isRowColFinite_infZigZagMatrix a c).1
/-- The infinite-dimensional transposed zig-zag matrix realized in `Matrix.ColFinite ℕ R`. -/
def infTransZigZagColFinite [Ring R] (a c : ℕ → R) : Matrix.ColFinite ℕ R :=
  Matrix.ColFinite.ofMatrix (infTransZigZagMatrix a c) (isRowColFinite_infTransZigZagMatrix a c).1
/-- Entry evaluation of `infZigZagColFinite`. -/
@[simp, grind =] theorem infZigZagColFinite_apply [Ring R] (a c : ℕ → R) (i j : ℕ) :
    infZigZagColFinite a c i j = infZigZagMatrix a c i j := rfl
/-- Entry evaluation of `infTransZigZagColFinite`. -/
@[simp, grind =] theorem infTransZigZagColFinite_apply [Ring R] (a c : ℕ → R) (i j : ℕ) :
    infTransZigZagColFinite a c i j = infTransZigZagMatrix a c i j := rfl
/-- Underlying `Matrix ℕ ℕ R` of `infZigZagColFinite`. -/
@[simp] theorem infZigZagColFinite_toMatrix [Ring R] (a c : ℕ → R) :
    (infZigZagColFinite a c).toMatrix = infZigZagMatrix a c := rfl
/-- Underlying `Matrix ℕ ℕ R` of `infTransZigZagColFinite`. -/
@[simp] theorem infTransZigZagColFinite_toMatrix [Ring R] (a c : ℕ → R) :
    (infTransZigZagColFinite a c).toMatrix = infTransZigZagMatrix a c := rfl
/-- Every `infZigZagColFinite a c` belongs to the row-and-column-finite subring. -/
theorem infZigZagColFinite_mem_rowColFiniteSubring [Ring R] (a c : ℕ → R) :
    infZigZagColFinite a c ∈ Matrix.rowColFiniteSubring ℕ R := by
  rw [Matrix.mem_rowColFiniteSubring_iff]; exact (isRowColFinite_infZigZagMatrix a c).2
/-- Every `infTransZigZagColFinite a c` belongs to the row-and-column-finite subring. -/
theorem infTransZigZagColFinite_mem_rowColFiniteSubring [Ring R] (a c : ℕ → R) :
    infTransZigZagColFinite a c ∈ Matrix.rowColFiniteSubring ℕ R := by
  rw [Matrix.mem_rowColFiniteSubring_iff]; exact (isRowColFinite_infTransZigZagMatrix a c).2
/-- Setting `c = 0` in `infZigZagColFinite` yields `Matrix.ColFinite.diagonal a`. -/
theorem infZigZagColFinite_zero_offdiag [Ring R] (a : ℕ → R) :
    infZigZagColFinite a (0 : ℕ → R) = Matrix.ColFinite.diagonal a := by
  ext i j
  rw [infZigZagColFinite_apply, Matrix.ColFinite.diagonal_def, infZigZagMatrix_apply]
  split_ifs <;> rfl
/-- The zero `infZigZagColFinite` vanishes. -/
@[simp] theorem infZigZagColFinite_zero [Ring R] :
    infZigZagColFinite (0 : ℕ → R) (0 : ℕ → R) = 0 := by ext i j; simp
/-- The `infZigZagColFinite` with unit diagonal `1` and zero off-diagonal `0` is `1`. -/
@[simp] theorem infZigZagColFinite_one_zero [Ring R] :
    infZigZagColFinite (1 : ℕ → R) (0 : ℕ → R) = 1 := by
  ext i j
  rw [infZigZagColFinite_apply, Matrix.ColFinite.one_def, Matrix.ColFinite.diagonal_def,
    infZigZagMatrix_apply]
  split_ifs <;> rfl
/-- `infZigZagColFinite` is additive in `(a, c)`. -/
theorem infZigZagColFinite_add [Ring R] (a b c d : ℕ → R) :
    infZigZagColFinite (a + b) (c + d) = infZigZagColFinite a c + infZigZagColFinite b d := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_add a b c d) i j
/-- `infZigZagColFinite` commutes with negation of `(a, c)`. -/
theorem infZigZagColFinite_neg [Ring R] (a c : ℕ → R) :
    infZigZagColFinite (-a) (-c) = -infZigZagColFinite a c := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_neg a c) i j
/-- `infZigZagColFinite` commutes with subtraction of `(a, c)`. -/
theorem infZigZagColFinite_sub [Ring R] (a b c d : ℕ → R) :
    infZigZagColFinite (a - b) (c - d) = infZigZagColFinite a c - infZigZagColFinite b d := by
  ext i j; exact Matrix.ext_iff.mpr (infZigZagMatrix_sub a b c d) i j

/-- Predicate asserting that `A : Matrix ℕ ℕ R` has the infinite zig-zag matrix form. -/
def IsInfZigZagMatrix [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∃ a c : ℕ → R, A = infZigZagMatrix a c
/-- Defining equation for `IsInfZigZagMatrix`. -/
theorem isInfZigZagMatrix_def [Zero R] (A : Matrix ℕ ℕ R) :
    IsInfZigZagMatrix A = ∃ a c : ℕ → R, A = infZigZagMatrix a c := rfl
/-- Unfolding equivalence for `IsInfZigZagMatrix`. -/
theorem isInfZigZagMatrix_iff [Zero R] {A : Matrix ℕ ℕ R} :
    IsInfZigZagMatrix A ↔ ∃ a c : ℕ → R, A = infZigZagMatrix a c := Iff.rfl
/-- Every `infZigZagMatrix a c` satisfies `IsInfZigZagMatrix`. -/
theorem isInfZigZagMatrix_infZigZagMatrix [Zero R] (a c : ℕ → R) :
    IsInfZigZagMatrix (infZigZagMatrix a c) := ⟨a, c, rfl⟩
/-- Entrywise support characterization of `IsInfZigZagMatrix`. -/
theorem isInfZigZagMatrix_iff_entries [Zero R] {A : Matrix ℕ ℕ R} :
    IsInfZigZagMatrix A ↔
      ∀ i j : ℕ, i ≠ j → ¬(Odd i ∧ (j + 1 = i ∨ i + 1 = j)) → A i j = 0 := by
  constructor
  · rintro ⟨a, c, rfl⟩ i j hij hnot
    rw [infZigZagMatrix_apply]; split_ifs <;> first | rfl | grind
  · intro hA
    let a : ℕ → R := fun i ↦ A i i
    let c : ℕ → R := fun k ↦ if Even k then A (k + 1) k else A k (k + 1)
    refine ⟨a, c, ?_⟩
    ext i j; rw [infZigZagMatrix_apply]
    by_cases h1 : i = j
    · subst h1; simp [a]
    · rw [ite_eq_right h1]
      by_cases h2 : Odd i ∧ j + 1 = i
      · rw [ite_eq_left h2]
        have hj : Even j := by grind
        simp [c, hj, h2.2]
      · rw [ite_eq_right h2]
        by_cases h3 : Odd i ∧ i + 1 = j
        · rw [ite_eq_left h3]
          have hi : ¬Even i := by grind
          simp [c, hi, h3.2]
        · rw [ite_eq_right h3]; exact hA i j h1 (by grind)

/-- Predicate asserting that `A : Matrix.RcfMatrix ℕ R` is an infinite zig-zag matrix. -/
def IsInfZigZagRcfMatrix [Zero R] (A : Matrix.RcfMatrix ℕ R) : Prop :=
  ∃ a c : ℕ → R, A = infZigZagRcfMatrix a c
/-- Defining equation for `IsInfZigZagRcfMatrix`. -/
theorem isInfZigZagRcfMatrix_def [Zero R] (A : Matrix.RcfMatrix ℕ R) :
    IsInfZigZagRcfMatrix A = ∃ a c : ℕ → R, A = infZigZagRcfMatrix a c := rfl
/-- Unfolding equivalence for `IsInfZigZagRcfMatrix`. -/
theorem isInfZigZagRcfMatrix_iff [Zero R] {A : Matrix.RcfMatrix ℕ R} :
    IsInfZigZagRcfMatrix A ↔ ∃ a c : ℕ → R, A = infZigZagRcfMatrix a c := Iff.rfl
/-- Every `infZigZagRcfMatrix a c` satisfies `IsInfZigZagRcfMatrix`. -/
theorem isInfZigZagRcfMatrix_infZigZagRcfMatrix [Zero R] (a c : ℕ → R) :
    IsInfZigZagRcfMatrix (infZigZagRcfMatrix a c) := ⟨a, c, rfl⟩
/-- `A : Matrix.RcfMatrix ℕ R` satisfies `IsInfZigZagRcfMatrix` iff its entry matrix satisfies
`IsInfZigZagMatrix`. -/
theorem isInfZigZagRcfMatrix_iff_entry [Zero R] {A : Matrix.RcfMatrix ℕ R} :
    IsInfZigZagRcfMatrix A ↔ IsInfZigZagMatrix (Matrix.of A.entry) := by
  constructor
  · rintro ⟨a, c, rfl⟩; exact ⟨a, c, rfl⟩
  · rintro ⟨a, c, h⟩; refine ⟨a, c, ?_⟩; ext i j; exact Matrix.ext_iff.mpr h i j

/-- Predicate asserting that `A : Matrix.ColFinite ℕ R` is an infinite zig-zag matrix. -/
def IsInfZigZagColFinite [Ring R] (A : Matrix.ColFinite ℕ R) : Prop :=
  ∃ a c : ℕ → R, A = infZigZagColFinite a c
/-- Defining equation for `IsInfZigZagColFinite`. -/
theorem isInfZigZagColFinite_def [Ring R] (A : Matrix.ColFinite ℕ R) :
    IsInfZigZagColFinite A = ∃ a c : ℕ → R, A = infZigZagColFinite a c := rfl
/-- Unfolding equivalence for `IsInfZigZagColFinite`. -/
theorem isInfZigZagColFinite_iff [Ring R] {A : Matrix.ColFinite ℕ R} :
    IsInfZigZagColFinite A ↔ ∃ a c : ℕ → R, A = infZigZagColFinite a c := Iff.rfl
/-- Every `infZigZagColFinite a c` satisfies `IsInfZigZagColFinite`. -/
theorem isInfZigZagColFinite_infZigZagColFinite [Ring R] (a c : ℕ → R) :
    IsInfZigZagColFinite (infZigZagColFinite a c) := ⟨a, c, rfl⟩
/-- `A : Matrix.ColFinite ℕ R` satisfies `IsInfZigZagColFinite` iff `A.toMatrix` satisfies
`IsInfZigZagMatrix`. -/
theorem isInfZigZagColFinite_iff_toMatrix [Ring R] {A : Matrix.ColFinite ℕ R} :
    IsInfZigZagColFinite A ↔ IsInfZigZagMatrix A.toMatrix := by
  constructor
  · rintro ⟨a, c, rfl⟩; exact ⟨a, c, rfl⟩
  · rintro ⟨a, c, h⟩; refine ⟨a, c, ?_⟩; ext i j; exact Matrix.ext_iff.mpr h i j
/-- Every `A : Matrix.ColFinite ℕ R` satisfying `IsInfZigZagColFinite` lies in
`Matrix.rowColFiniteSubring ℕ R`. -/
theorem IsInfZigZagColFinite.mem_rowColFiniteSubring [Ring R]
    {A : Matrix.ColFinite ℕ R} (hA : IsInfZigZagColFinite A) :
    A ∈ Matrix.rowColFiniteSubring ℕ R := by
  rcases hA with ⟨a, c, rfl⟩; exact infZigZagColFinite_mem_rowColFiniteSubring a c

end InfiniteZZM

/-! ### Three-component pentadiagonal metric matrices (finite $M$ and $M = \infty$) -/

section PentadiagonalMetric

/-- Entrywise square `n ↦ (κ n) ^ 2` representing the metric weight vector $\vec{\kappa^2}$. -/
def kappaSq {α R : Type*} [Pow R ℕ] (κ : α → R) : α → R := fun n ↦ (κ n) ^ 2
/-- Defining equation for `kappaSq`. -/
theorem kappaSq_def {α R : Type*} [Pow R ℕ] (κ : α → R) : kappaSq κ = fun n ↦ (κ n) ^ 2 := rfl
/-- Entrywise evaluation of `kappaSq`. -/
@[simp, grind =] theorem kappaSq_apply {α R : Type*} [Pow R ℕ] (κ : α → R) (n : α) :
    kappaSq κ n = (κ n) ^ 2 := rfl

variable {M : ℕ} {R : Type*}

/-- The diagonal component $\Theta^{(\mathrm{diag})} = H^{(TZZM)}(\vec{w}, \vec{0})$ of the
three-component metric matrix in dimension $M$. -/
def thetaDiag [Zero R] (w : Fin M → R) : Matrix (Fin M) (Fin M) R := Matrix.diagonal w
/-- Defining equation for `thetaDiag`. -/
theorem thetaDiag_def [Zero R] (w : Fin M → R) : thetaDiag w = Matrix.diagonal w := rfl
/-- Entrywise evaluation of `thetaDiag`. -/
@[simp, grind =] theorem thetaDiag_apply [Zero R] (w : Fin M → R) (i j : Fin M) :
    thetaDiag w i j = if i = j then w i else 0 := rfl
/-- `thetaDiag w` equals `transZigZagMatrix w 0`. -/
theorem thetaDiag_eq_transZigZagMatrix [Zero R] (w : Fin M → R) :
    thetaDiag w = transZigZagMatrix w 0 := (transZigZagMatrix_zero_offdiag w).symm
/-- `thetaDiag w` is symmetric under transpose. -/
@[simp] theorem thetaDiag_transpose [Zero R] (w : Fin M → R) :
    (thetaDiag w)ᵀ = thetaDiag w := Matrix.diagonal_transpose w
/-- Entrywise application of a zero-preserving map commutes with `thetaDiag`. -/
theorem thetaDiag_map {S : Type*} [Zero R] [Zero S]
    (w : Fin M → R) (f : R → S) (hf : f 0 = 0) :
    (thetaDiag w).map f = thetaDiag (f ∘ w) := by
  ext i j; simp only [Matrix.map_apply, thetaDiag_apply, Function.comp_apply]
  split_ifs <;> simp [hf]

/-- The sparse tridiagonal component $\Theta^{(\mathrm{tridiag})}$ of the three-component metric
matrix in dimension $M$. -/
def thetaTridiag [MulZeroClass R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j ↦
    if hsup : i.val + 1 = j.val then
      if Even i.val then q ⟨i.val, by omega⟩ * w j else q ⟨i.val, by omega⟩ * w i
    else if hsub : j.val + 1 = i.val then
      if Even j.val then q ⟨j.val, by omega⟩ * w i else q ⟨j.val, by omega⟩ * w j
    else 0
/-- Defining equation for `thetaTridiag`. -/
theorem thetaTridiag_def [MulZeroClass R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    thetaTridiag w q = Matrix.of fun i j ↦
      if hsup : i.val + 1 = j.val then
        if Even i.val then q ⟨i.val, by omega⟩ * w j else q ⟨i.val, by omega⟩ * w i
      else if hsub : j.val + 1 = i.val then
        if Even j.val then q ⟨j.val, by omega⟩ * w i else q ⟨j.val, by omega⟩ * w j
      else 0 := rfl
/-- Entrywise evaluation formula for `thetaTridiag`. -/
@[simp, grind =] theorem thetaTridiag_apply [MulZeroClass R]
    (w : Fin M → R) (q : Fin (M - 1) → R) (i j : Fin M) :
    thetaTridiag w q i j =
      if hsup : i.val + 1 = j.val then
        if Even i.val then q ⟨i.val, by omega⟩ * w j else q ⟨i.val, by omega⟩ * w i
      else if hsub : j.val + 1 = i.val then
        if Even j.val then q ⟨j.val, by omega⟩ * w i else q ⟨j.val, by omega⟩ * w j
      else 0 := rfl
/-- The main diagonal of `thetaTridiag` vanishes identically. -/
theorem thetaTridiag_diag [MulZeroClass R]
    (w : Fin M → R) (q : Fin (M - 1) → R) (i : Fin M) : thetaTridiag w q i i = 0 := by
  rw [thetaTridiag_apply]; split_ifs <;> first | rfl | omega
/-- Superdiagonal entry `(i, j)` of `thetaTridiag` for `Even i.val` (`i + 1 = j`). -/
theorem thetaTridiag_supdiag_of_even [MulZeroClass R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hi : Even i.val) (hij : i.val + 1 = j.val) :
    thetaTridiag w q i j = q ⟨i.val, by omega⟩ * w j := by
  rw [thetaTridiag_apply]; split_ifs; rfl
/-- Superdiagonal entry `(i, j)` of `thetaTridiag` for `Odd i.val` (`i + 1 = j`). -/
theorem thetaTridiag_supdiag_of_odd [MulZeroClass R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hi : Odd i.val) (hij : i.val + 1 = j.val) :
    thetaTridiag w q i j = q ⟨i.val, by omega⟩ * w i := by
  rw [thetaTridiag_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Subdiagonal entry `(i, j)` of `thetaTridiag` for `Even j.val` (`j + 1 = i`). -/
theorem thetaTridiag_subdiag_of_even [MulZeroClass R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hj : Even j.val) (hij : j.val + 1 = i.val) :
    thetaTridiag w q i j = q ⟨j.val, by omega⟩ * w i := by
  rw [thetaTridiag_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Subdiagonal entry `(i, j)` of `thetaTridiag` for `Odd j.val` (`j + 1 = i`). -/
theorem thetaTridiag_subdiag_of_odd [MulZeroClass R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hj : Odd j.val) (hij : j.val + 1 = i.val) :
    thetaTridiag w q i j = q ⟨j.val, by omega⟩ * w j := by
  rw [thetaTridiag_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Entries of `thetaTridiag` at index distance strictly greater than `1` vanish. -/
theorem thetaTridiag_of_one_lt_dist [MulZeroClass R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : thetaTridiag w q i j = 0 := by
  rw [thetaTridiag_apply]; split_ifs <;> first | rfl | omega
/-- `thetaTridiag` vanishes when `q = 0`. -/
@[simp] theorem thetaTridiag_zero_q [MulZeroClass R] (w : Fin M → R) :
    thetaTridiag w (0 : Fin (M - 1) → R) = 0 := by
  ext i j; rw [thetaTridiag_apply, Matrix.zero_apply]; split_ifs <;> simp
/-- `thetaTridiag w q` is symmetric under transpose. -/
@[simp] theorem thetaTridiag_transpose [MulZeroClass R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    (thetaTridiag w q)ᵀ = thetaTridiag w q := by
  ext i j; rw [Matrix.transpose_apply, thetaTridiag_apply, thetaTridiag_apply]
  split_ifs <;> first | rfl | omega
/-- Entrywise multiplicative zero-preserving map compatibility for `thetaTridiag`. -/
theorem thetaTridiag_map {S : Type*} [Semiring R] [Semiring S]
    (w : Fin M → R) (q : Fin (M - 1) → R) (φ : R →+* S) :
    (thetaTridiag w q).map φ = thetaTridiag (φ ∘ w) (φ ∘ q) := by
  ext i j; simp only [Matrix.map_apply, thetaTridiag_apply, Function.comp_apply]
  split_ifs <;> simp [map_mul]

/-- The sparse pentadiagonal component $\Theta^{(\mathrm{pentadiag})}$ of the three-component
metric matrix in dimension $M$, quadratic in `q`. -/
def thetaPentadiag [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j ↦
    if i = j then
      if Even i.val then
        (if h0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ ^ 2 * w ⟨i.val - 1, by omega⟩ else 0) +
          (if h1 : i.val + 1 < M then q ⟨i.val, by omega⟩ ^ 2 * w ⟨i.val + 1, by omega⟩ else 0)
      else 0
    else if hsup2 : Even i.val ∧ i.val + 2 = j.val then
      q ⟨i.val, by omega⟩ * w ⟨i.val + 1, by omega⟩ * q ⟨i.val + 1, by omega⟩
    else if hsub2 : Even j.val ∧ j.val + 2 = i.val then
      q ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩ * q ⟨j.val + 1, by omega⟩
    else 0
/-- Defining equation for `thetaPentadiag`. -/
theorem thetaPentadiag_def [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    thetaPentadiag w q = Matrix.of fun i j ↦
      if i = j then
        if Even i.val then
          (if h0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ ^ 2 * w ⟨i.val - 1, by omega⟩ else 0) +
            (if h1 : i.val + 1 < M then q ⟨i.val, by omega⟩ ^ 2 * w ⟨i.val + 1, by omega⟩ else 0)
        else 0
      else if hsup2 : Even i.val ∧ i.val + 2 = j.val then
        q ⟨i.val, by omega⟩ * w ⟨i.val + 1, by omega⟩ * q ⟨i.val + 1, by omega⟩
      else if hsub2 : Even j.val ∧ j.val + 2 = i.val then
        q ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩ * q ⟨j.val + 1, by omega⟩
      else 0 := rfl
/-- Entrywise evaluation formula for `thetaPentadiag`. -/
@[simp, grind =] theorem thetaPentadiag_apply [Semiring R]
    (w : Fin M → R) (q : Fin (M - 1) → R) (i j : Fin M) :
    thetaPentadiag w q i j =
      if i = j then
        if Even i.val then
          (if h0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ ^ 2 * w ⟨i.val - 1, by omega⟩ else 0) +
            (if h1 : i.val + 1 < M then q ⟨i.val, by omega⟩ ^ 2 * w ⟨i.val + 1, by omega⟩ else 0)
        else 0
      else if hsup2 : Even i.val ∧ i.val + 2 = j.val then
        q ⟨i.val, by omega⟩ * w ⟨i.val + 1, by omega⟩ * q ⟨i.val + 1, by omega⟩
      else if hsub2 : Even j.val ∧ j.val + 2 = i.val then
        q ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩ * q ⟨j.val + 1, by omega⟩
      else 0 := rfl
/-- Diagonal entries of `thetaPentadiag` in 0-based odd rows vanish. -/
theorem thetaPentadiag_diag_of_odd [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i : Fin M} (hi : Odd i.val) : thetaPentadiag w q i i = 0 := by
  rw [thetaPentadiag_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Diagonal entries of `thetaPentadiag` in 0-based even rows. -/
theorem thetaPentadiag_diag_of_even [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i : Fin M} (hi : Even i.val) :
    thetaPentadiag w q i i =
      (if h0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ ^ 2 * w ⟨i.val - 1, by omega⟩ else 0) +
        (if h1 : i.val + 1 < M then q ⟨i.val, by omega⟩ ^ 2 * w ⟨i.val + 1, by omega⟩ else 0) := by
  rw [thetaPentadiag_apply, ite_eq_left rfl, ite_eq_left hi]
/-- Second-superdiagonal entry `(i, j)` of `thetaPentadiag` for `Even i.val` and `i + 2 = j`. -/
theorem thetaPentadiag_supdiag2_of_even [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hi : Even i.val) (hij : i.val + 2 = j.val) :
    thetaPentadiag w q i j =
      q ⟨i.val, by omega⟩ * w ⟨i.val + 1, by omega⟩ * q ⟨i.val + 1, by omega⟩ := by
  rw [thetaPentadiag_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Second-subdiagonal entry `(i, j)` of `thetaPentadiag` for `Even j.val` and `j + 2 = i`. -/
theorem thetaPentadiag_subdiag2_of_even [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hj : Even j.val) (hij : j.val + 2 = i.val) :
    thetaPentadiag w q i j =
      q ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩ * q ⟨j.val + 1, by omega⟩ := by
  rw [thetaPentadiag_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Any off-diagonal entry of `thetaPentadiag` at index distance other than `2` vanishes. -/
theorem thetaPentadiag_of_dist_ne_two [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (h0 : i ≠ j) (hsup : i.val + 2 ≠ j.val) (hsub : j.val + 2 ≠ i.val) :
    thetaPentadiag w q i j = 0 := by
  rw [thetaPentadiag_apply]; split_ifs <;> first | rfl | exfalso; grind
/-- Entries of `thetaPentadiag` at index distance strictly greater than `2` vanish. -/
theorem thetaPentadiag_of_two_lt_dist [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (h : i.val + 2 < j.val ∨ j.val + 2 < i.val) : thetaPentadiag w q i j = 0 :=
  thetaPentadiag_of_dist_ne_two w q (fun hij ↦ by subst hij; omega) (by omega) (by omega)
/-- `thetaPentadiag` vanishes when `q = 0`. -/
@[simp] theorem thetaPentadiag_zero_q [Semiring R] (w : Fin M → R) :
    thetaPentadiag w (0 : Fin (M - 1) → R) = 0 := by
  ext i j; rw [thetaPentadiag_apply, Matrix.zero_apply]; split_ifs <;> simp
/-- `thetaPentadiag w q` is symmetric under transpose. -/
@[simp] theorem thetaPentadiag_transpose [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    (thetaPentadiag w q)ᵀ = thetaPentadiag w q := by
  ext i j; by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.transpose_apply, thetaPentadiag_apply, thetaPentadiag_apply]
    split_ifs <;> first | rfl | exfalso; grind
/-- Entrywise ring homomorphism compatibility for `thetaPentadiag`. -/
theorem thetaPentadiag_map {S : Type*} [Semiring R] [Semiring S]
    (w : Fin M → R) (q : Fin (M - 1) → R) (φ : R →+* S) :
    (thetaPentadiag w q).map φ = thetaPentadiag (φ ∘ w) (φ ∘ q) := by
  ext i j; simp only [Matrix.map_apply, thetaPentadiag_apply, Function.comp_apply]
  split_ifs <;> simp [map_add, map_mul, map_pow]

/-- The three-component pentadiagonal metric matrix
$\Theta = \Theta^{(\mathrm{diag})} + \Theta^{(\mathrm{tridiag})} + \Theta^{(\mathrm{pentadiag})}$
in dimension $M$. -/
def metricTheta [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    Matrix (Fin M) (Fin M) R := thetaDiag w + thetaTridiag w q + thetaPentadiag w q
/-- Defining equation for `metricTheta`. -/
theorem metricTheta_def [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    metricTheta w q = thetaDiag w + thetaTridiag w q + thetaPentadiag w q := rfl
/-- Entrywise sum decomposition of `metricTheta`. -/
@[simp, grind =] theorem metricTheta_apply [Semiring R]
    (w : Fin M → R) (q : Fin (M - 1) → R) (i j : Fin M) :
    metricTheta w q i j = thetaDiag w i j + thetaTridiag w q i j + thetaPentadiag w q i j := rfl
/-- Diagonal entry of `metricTheta` in a 0-based odd row equals `w i`. -/
theorem metricTheta_diag_of_odd [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i : Fin M} (hi : Odd i.val) : metricTheta w q i i = w i := by
  rw [metricTheta_apply, thetaDiag_apply, ite_eq_left rfl, thetaTridiag_diag,
    thetaPentadiag_diag_of_odd w q hi, add_zero, add_zero]
/-- Diagonal entry of `metricTheta` in a 0-based even row. -/
theorem metricTheta_diag_of_even [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i : Fin M} (hi : Even i.val) :
    metricTheta w q i i =
      w i +
        ((if h0 : 0 < i.val then q ⟨i.val - 1, by omega⟩ ^ 2 * w ⟨i.val - 1, by omega⟩ else 0) +
        (if h1 : i.val + 1 < M then q ⟨i.val, by omega⟩ ^ 2 * w ⟨i.val + 1, by omega⟩ else 0)) := by
  rw [metricTheta_apply, thetaDiag_apply, ite_eq_left rfl, thetaTridiag_diag, add_zero,
    thetaPentadiag_diag_of_even w q hi]
/-- Superdiagonal entry `(i, j)` of `metricTheta` for `Even i.val` (`i + 1 = j`). -/
theorem metricTheta_supdiag_of_even [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hi : Even i.val) (hij : i.val + 1 = j.val) :
    metricTheta w q i j = q ⟨i.val, by omega⟩ * w j := by
  rw [metricTheta_apply, thetaDiag_apply, ite_eq_right (fun h ↦ by subst h; omega), zero_add,
    thetaTridiag_supdiag_of_even w q hi hij,
    thetaPentadiag_of_dist_ne_two w q (fun h ↦ by subst h; omega) (by omega) (by omega), add_zero]
/-- Superdiagonal entry `(i, j)` of `metricTheta` for `Odd i.val` (`i + 1 = j`). -/
theorem metricTheta_supdiag_of_odd [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hi : Odd i.val) (hij : i.val + 1 = j.val) :
    metricTheta w q i j = q ⟨i.val, by omega⟩ * w i := by
  rw [metricTheta_apply, thetaDiag_apply, ite_eq_right (fun h ↦ by subst h; omega), zero_add,
    thetaTridiag_supdiag_of_odd w q hi hij,
    thetaPentadiag_of_dist_ne_two w q (fun h ↦ by subst h; omega) (by omega) (by omega), add_zero]
/-- Second-superdiagonal entry `(i, j)` of `metricTheta` for `Even i.val` (`i + 2 = j`). -/
theorem metricTheta_supdiag2_of_even [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (hi : Even i.val) (hij : i.val + 2 = j.val) :
    metricTheta w q i j =
      q ⟨i.val, by omega⟩ * w ⟨i.val + 1, by omega⟩ * q ⟨i.val + 1, by omega⟩ := by
  rw [metricTheta_apply, thetaDiag_apply, ite_eq_right (fun h ↦ by subst h; omega), zero_add,
    thetaTridiag_of_one_lt_dist w q (Or.inl (by omega)), zero_add,
    thetaPentadiag_supdiag2_of_even w q hi hij]
/-- Entries of `metricTheta` at index distance strictly greater than `2` vanish. -/
theorem metricTheta_of_two_lt_dist [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R)
    {i j : Fin M} (h : i.val + 2 < j.val ∨ j.val + 2 < i.val) : metricTheta w q i j = 0 := by
  rw [metricTheta_apply, thetaDiag_apply, ite_eq_right (fun hij ↦ by subst hij; omega), zero_add,
    thetaTridiag_of_one_lt_dist w q (by omega), zero_add, thetaPentadiag_of_two_lt_dist w q h]
/-- Setting `q = 0` in `metricTheta` yields `Matrix.diagonal w`. -/
@[simp] theorem metricTheta_zero_q [Semiring R] (w : Fin M → R) :
    metricTheta w (0 : Fin (M - 1) → R) = Matrix.diagonal w := by
  rw [metricTheta_def, thetaTridiag_zero_q, thetaPentadiag_zero_q, add_zero, add_zero,
    thetaDiag_def]
/-- `metricTheta w q` is symmetric under transpose. -/
@[simp] theorem metricTheta_transpose [Semiring R] (w : Fin M → R) (q : Fin (M - 1) → R) :
    (metricTheta w q)ᵀ = metricTheta w q := by
  rw [metricTheta_def, Matrix.transpose_add, Matrix.transpose_add, thetaDiag_transpose,
    thetaTridiag_transpose, thetaPentadiag_transpose]
/-- Entrywise ring homomorphism compatibility for `metricTheta`. -/
theorem metricTheta_map {S : Type*} [Semiring R] [Semiring S]
    (w : Fin M → R) (q : Fin (M - 1) → R) (φ : R →+* S) :
    (metricTheta w q).map φ = metricTheta (φ ∘ w) (φ ∘ q) := by
  ext i j
  simp only [Matrix.map_apply, metricTheta_apply, thetaDiag_apply, thetaTridiag_apply,
    thetaPentadiag_apply, Function.comp_apply, map_add]
  split_ifs <;> simp [map_add, map_mul, map_pow]

/-! #### Infinite-dimensional ($M = \infty$) three-component metric matrices -/

/-- Infinite-dimensional diagonal component $\Theta^{(\mathrm{diag})} = \mathrm{diag}(\vec{w})$
indexed by `ℕ × ℕ`. -/
def infThetaDiag [Zero R] (w : ℕ → R) : Matrix ℕ ℕ R := Matrix.diagonal w
/-- Defining equation for `infThetaDiag`. -/
theorem infThetaDiag_def [Zero R] (w : ℕ → R) : infThetaDiag w = Matrix.diagonal w := rfl
/-- Entrywise evaluation of `infThetaDiag`. -/
@[simp, grind =] theorem infThetaDiag_apply [Zero R] (w : ℕ → R) (i j : ℕ) :
    infThetaDiag w i j = if i = j then w i else 0 := rfl
/-- `infThetaDiag w` is symmetric under transpose. -/
@[simp] theorem infThetaDiag_transpose [Zero R] (w : ℕ → R) :
    (infThetaDiag w)ᵀ = infThetaDiag w := Matrix.diagonal_transpose w

/-- Infinite-dimensional sparse tridiagonal component $\Theta^{(\mathrm{tridiag})}$ indexed by
`ℕ × ℕ`. -/
def infThetaTridiag [MulZeroClass R] (w q : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    if i + 1 = j then
      if Even i then q i * w j else q i * w i
    else if j + 1 = i then
      if Even j then q j * w i else q j * w j
    else 0
/-- Defining equation for `infThetaTridiag`. -/
theorem infThetaTridiag_def [MulZeroClass R] (w q : ℕ → R) :
    infThetaTridiag w q = Matrix.of fun i j ↦
      if i + 1 = j then
        if Even i then q i * w j else q i * w i
      else if j + 1 = i then
        if Even j then q j * w i else q j * w j
      else 0 := rfl
/-- Entrywise evaluation formula for `infThetaTridiag`. -/
@[simp, grind =] theorem infThetaTridiag_apply [MulZeroClass R] (w q : ℕ → R) (i j : ℕ) :
    infThetaTridiag w q i j =
      if i + 1 = j then
        if Even i then q i * w j else q i * w i
      else if j + 1 = i then
        if Even j then q j * w i else q j * w j
      else 0 := rfl
/-- Main diagonal of `infThetaTridiag` vanishes. -/
theorem infThetaTridiag_diag [MulZeroClass R] (w q : ℕ → R) (i : ℕ) :
    infThetaTridiag w q i i = 0 := by rw [infThetaTridiag_apply]; split_ifs <;> first | rfl | omega
/-- `infThetaTridiag` vanishes when `q = 0`. -/
@[simp] theorem infThetaTridiag_zero_q [MulZeroClass R] (w : ℕ → R) :
    infThetaTridiag w (0 : ℕ → R) = 0 := by
  ext i j; rw [infThetaTridiag_apply, Matrix.zero_apply]; split_ifs <;> simp
/-- `infThetaTridiag w q` is symmetric under transpose. -/
@[simp] theorem infThetaTridiag_transpose [MulZeroClass R] (w q : ℕ → R) :
    (infThetaTridiag w q)ᵀ = infThetaTridiag w q := by
  ext i j; rw [Matrix.transpose_apply, infThetaTridiag_apply, infThetaTridiag_apply]
  split_ifs <;> first | rfl | omega

/-- Infinite-dimensional sparse pentadiagonal component $\Theta^{(\mathrm{pentadiag})}$ indexed by
`ℕ × ℕ`. -/
def infThetaPentadiag [Semiring R] (w q : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    if i = j then
      if Even i then
        (if 0 < i then q (i - 1) ^ 2 * w (i - 1) else 0) + q i ^ 2 * w (i + 1)
      else 0
    else if Even i ∧ i + 2 = j then
      q i * w (i + 1) * q (i + 1)
    else if Even j ∧ j + 2 = i then
      q j * w (j + 1) * q (j + 1)
    else 0
/-- Defining equation for `infThetaPentadiag`. -/
theorem infThetaPentadiag_def [Semiring R] (w q : ℕ → R) :
    infThetaPentadiag w q = Matrix.of fun i j ↦
      if i = j then
        if Even i then
          (if 0 < i then q (i - 1) ^ 2 * w (i - 1) else 0) + q i ^ 2 * w (i + 1)
        else 0
      else if Even i ∧ i + 2 = j then
        q i * w (i + 1) * q (i + 1)
      else if Even j ∧ j + 2 = i then
        q j * w (j + 1) * q (j + 1)
      else 0 := rfl
/-- Entrywise evaluation formula for `infThetaPentadiag`. -/
@[simp, grind =] theorem infThetaPentadiag_apply [Semiring R] (w q : ℕ → R) (i j : ℕ) :
    infThetaPentadiag w q i j =
      if i = j then
        if Even i then
          (if 0 < i then q (i - 1) ^ 2 * w (i - 1) else 0) + q i ^ 2 * w (i + 1)
        else 0
      else if Even i ∧ i + 2 = j then
        q i * w (i + 1) * q (i + 1)
      else if Even j ∧ j + 2 = i then
        q j * w (j + 1) * q (j + 1)
      else 0 := rfl
/-- `infThetaPentadiag` vanishes when `q = 0`. -/
@[simp] theorem infThetaPentadiag_zero_q [Semiring R] (w : ℕ → R) :
    infThetaPentadiag w (0 : ℕ → R) = 0 := by
  ext i j; rw [infThetaPentadiag_apply, Matrix.zero_apply]; split_ifs <;> simp
/-- `infThetaPentadiag w q` is symmetric under transpose. -/
@[simp] theorem infThetaPentadiag_transpose [Semiring R] (w q : ℕ → R) :
    (infThetaPentadiag w q)ᵀ = infThetaPentadiag w q := by
  ext i j; by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.transpose_apply, infThetaPentadiag_apply, infThetaPentadiag_apply]
    split_ifs <;> first | rfl | exfalso; grind

/-- Infinite-dimensional three-component pentadiagonal metric matrix
$\Theta = \Theta^{(\mathrm{diag})} + \Theta^{(\mathrm{tridiag})} + \Theta^{(\mathrm{pentadiag})}$
indexed by `ℕ × ℕ`. -/
def infMetricTheta [Semiring R] (w q : ℕ → R) : Matrix ℕ ℕ R :=
  infThetaDiag w + infThetaTridiag w q + infThetaPentadiag w q
/-- Defining equation for `infMetricTheta`. -/
theorem infMetricTheta_def [Semiring R] (w q : ℕ → R) :
    infMetricTheta w q = infThetaDiag w + infThetaTridiag w q + infThetaPentadiag w q := rfl
/-- Entrywise sum decomposition of `infMetricTheta`. -/
@[simp, grind =] theorem infMetricTheta_apply [Semiring R] (w q : ℕ → R) (i j : ℕ) :
    infMetricTheta w q i j =
      infThetaDiag w i j + infThetaTridiag w q i j + infThetaPentadiag w q i j := rfl
/-- Setting `q = 0` in `infMetricTheta` yields `Matrix.diagonal w`. -/
@[simp] theorem infMetricTheta_zero_q [Semiring R] (w : ℕ → R) :
    infMetricTheta w (0 : ℕ → R) = Matrix.diagonal w := by
  rw [infMetricTheta_def, infThetaTridiag_zero_q, infThetaPentadiag_zero_q, add_zero, add_zero,
    infThetaDiag_def]
/-- `infMetricTheta w q` is symmetric under transpose. -/
@[simp] theorem infMetricTheta_transpose [Semiring R] (w q : ℕ → R) :
    (infMetricTheta w q)ᵀ = infMetricTheta w q := by
  rw [infMetricTheta_def, Matrix.transpose_add, Matrix.transpose_add, infThetaDiag_transpose,
    infThetaTridiag_transpose, infThetaPentadiag_transpose]
/-- Entrywise ring homomorphism compatibility for `infMetricTheta`. -/
theorem infMetricTheta_map {S : Type*} [Semiring R] [Semiring S]
    (w q : ℕ → R) (φ : R →+* S) :
    (infMetricTheta w q).map φ = infMetricTheta (φ ∘ w) (φ ∘ q) := by
  ext i j
  simp only [Matrix.map_apply, infMetricTheta_apply, infThetaDiag_apply, infThetaTridiag_apply,
    infThetaPentadiag_apply, Function.comp_apply, map_add]
  split_ifs <;> simp [map_add, map_mul, map_pow]

private lemma isRowColFinite_of_symm [Zero R] {A : Matrix ℕ ℕ R}
    (hsymm : Aᵀ = A) (hrow : ∀ i : ℕ, {j : ℕ | A i j ≠ 0}.Finite) : A.IsRowColFinite := by
  refine ⟨fun j ↦ ?_, hrow⟩
  have heq : {i : ℕ | A i j ≠ 0} = {i : ℕ | A j i ≠ 0} := Set.ext fun i ↦ by
    have hij : A i j = A j i := Matrix.ext_iff.mpr hsymm j i
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hij]
  rw [heq]
  exact hrow j

/-- `infThetaDiag w` is row- and column-finite. -/
theorem isRowColFinite_infThetaDiag [Zero R] (w : ℕ → R) : (infThetaDiag w).IsRowColFinite :=
  isRowColFinite_of_symm (infThetaDiag_transpose w) fun i ↦
    (Set.finite_singleton i).subset fun j hj ↦ by
      by_contra hij; exact hj (Matrix.diagonal_apply_ne w (Ne.symm hij))

/-- `infThetaTridiag w q` is row- and column-finite. -/
theorem isRowColFinite_infThetaTridiag [MulZeroClass R] (w q : ℕ → R) :
    (infThetaTridiag w q).IsRowColFinite :=
  isRowColFinite_of_symm (infThetaTridiag_transpose w q) fun i ↦ by
    refine (({i - 1, i + 1} : Finset ℕ).finite_toSet).subset fun j hj ↦ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hnot; push Not at hnot; apply hj
    rw [infThetaTridiag_apply]; split_ifs <;> first | rfl | omega

/-- `infThetaPentadiag w q` is row- and column-finite. -/
theorem isRowColFinite_infThetaPentadiag [Semiring R] (w q : ℕ → R) :
    (infThetaPentadiag w q).IsRowColFinite :=
  isRowColFinite_of_symm (infThetaPentadiag_transpose w q) fun i ↦ by
    refine (({i - 2, i, i + 2} : Finset ℕ).finite_toSet).subset fun j hj ↦ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hnot; push Not at hnot; apply hj
    rw [infThetaPentadiag_apply]; split_ifs <;> first | rfl | exfalso; grind

/-- `infMetricTheta w q` is row- and column-finite. -/
theorem isRowColFinite_infMetricTheta [Semiring R] (w q : ℕ → R) :
    (infMetricTheta w q).IsRowColFinite :=
  isRowColFinite_of_symm (infMetricTheta_transpose w q) fun i ↦ by
    refine (({i - 2, i - 1, i, i + 1, i + 2} : Finset ℕ).finite_toSet).subset fun j hj ↦ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    have hd : infThetaDiag w i j = 0 := Matrix.diagonal_apply_ne w (Ne.symm h3)
    have ht : infThetaTridiag w q i j = 0 := by
      rw [infThetaTridiag_apply, ite_eq_right (Ne.symm h4), ite_eq_right (by omega)]
    have hp : infThetaPentadiag w q i j = 0 := by
      rw [infThetaPentadiag_apply, ite_eq_right (Ne.symm h3),
        ite_eq_right (fun h ↦ h5 h.2.symm), ite_eq_right (fun h ↦ by omega)]
    exact hj (by rw [infMetricTheta_apply, hd, ht, hp, add_zero, add_zero])

/-- `infThetaDiag w` realized in `Matrix.RcfMatrix ℕ R`. -/
def infThetaDiagRcfMatrix [Zero R] (w : ℕ → R) : Matrix.RcfMatrix ℕ R where
  entry := infThetaDiag w
  finite_row := (isRowColFinite_infThetaDiag w).2
  finite_col := (isRowColFinite_infThetaDiag w).1
/-- `infThetaTridiag w q` realized in `Matrix.RcfMatrix ℕ R`. -/
def infThetaTridiagRcfMatrix [MulZeroClass R] (w q : ℕ → R) : Matrix.RcfMatrix ℕ R where
  entry := infThetaTridiag w q
  finite_row := (isRowColFinite_infThetaTridiag w q).2
  finite_col := (isRowColFinite_infThetaTridiag w q).1
/-- `infThetaPentadiag w q` realized in `Matrix.RcfMatrix ℕ R`. -/
def infThetaPentadiagRcfMatrix [Semiring R] (w q : ℕ → R) : Matrix.RcfMatrix ℕ R where
  entry := infThetaPentadiag w q
  finite_row := (isRowColFinite_infThetaPentadiag w q).2
  finite_col := (isRowColFinite_infThetaPentadiag w q).1
/-- `infMetricTheta w q` realized in `Matrix.RcfMatrix ℕ R`. -/
def infMetricThetaRcfMatrix [Semiring R] (w q : ℕ → R) : Matrix.RcfMatrix ℕ R where
  entry := infMetricTheta w q
  finite_row := (isRowColFinite_infMetricTheta w q).2
  finite_col := (isRowColFinite_infMetricTheta w q).1
/-- Entry evaluation of `infMetricThetaRcfMatrix`. -/
@[simp, grind =] theorem infMetricThetaRcfMatrix_entry [Semiring R] (w q : ℕ → R) :
    (infMetricThetaRcfMatrix w q).entry = infMetricTheta w q := rfl
/-- Three-component additive decomposition of `infMetricThetaRcfMatrix`. -/
theorem infMetricThetaRcfMatrix_eq_add [Semiring R] (w q : ℕ → R) :
    infMetricThetaRcfMatrix w q =
      infThetaDiagRcfMatrix w + infThetaTridiagRcfMatrix w q + infThetaPentadiagRcfMatrix w q := by
  ext i j; rfl
/-- `infMetricThetaRcfMatrix w q` is symmetric under transpose. -/
@[simp] theorem infMetricThetaRcfMatrix_transpose [Semiring R] (w q : ℕ → R) :
    (infMetricThetaRcfMatrix w q).transpose = infMetricThetaRcfMatrix w q := by
  ext i j; exact Matrix.ext_iff.mpr (infMetricTheta_transpose w q) i j

/-- `infThetaDiag w` realized in `Matrix.ColFinite ℕ R`. -/
def infThetaDiagColFinite [Ring R] (w : ℕ → R) : Matrix.ColFinite ℕ R :=
  Matrix.ColFinite.ofMatrix (infThetaDiag w) (isRowColFinite_infThetaDiag w).1
/-- `infThetaTridiag w q` realized in `Matrix.ColFinite ℕ R`. -/
def infThetaTridiagColFinite [Ring R] (w q : ℕ → R) : Matrix.ColFinite ℕ R :=
  Matrix.ColFinite.ofMatrix (infThetaTridiag w q) (isRowColFinite_infThetaTridiag w q).1
/-- `infThetaPentadiag w q` realized in `Matrix.ColFinite ℕ R`. -/
def infThetaPentadiagColFinite [Ring R] (w q : ℕ → R) : Matrix.ColFinite ℕ R :=
  Matrix.ColFinite.ofMatrix (infThetaPentadiag w q) (isRowColFinite_infThetaPentadiag w q).1
/-- `infMetricTheta w q` realized in `Matrix.ColFinite ℕ R`. -/
def infMetricThetaColFinite [Ring R] (w q : ℕ → R) : Matrix.ColFinite ℕ R :=
  Matrix.ColFinite.ofMatrix (infMetricTheta w q) (isRowColFinite_infMetricTheta w q).1
/-- Entry evaluation of `infMetricThetaColFinite`. -/
@[simp, grind =] theorem infMetricThetaColFinite_apply [Ring R] (w q : ℕ → R) (i j : ℕ) :
    infMetricThetaColFinite w q i j = infMetricTheta w q i j := rfl
/-- Three-component additive decomposition of `infMetricThetaColFinite`. -/
theorem infMetricThetaColFinite_eq_add [Ring R] (w q : ℕ → R) :
    infMetricThetaColFinite w q =
      infThetaDiagColFinite w + infThetaTridiagColFinite w q + infThetaPentadiagColFinite w q := by
  ext i j; rfl
/-- Every `infMetricThetaColFinite w q` belongs to `Matrix.rowColFiniteSubring ℕ R`. -/
theorem infMetricThetaColFinite_mem_rowColFiniteSubring [Ring R] (w q : ℕ → R) :
    infMetricThetaColFinite w q ∈ Matrix.rowColFiniteSubring ℕ R := by
  rw [Matrix.mem_rowColFiniteSubring_iff]; exact (isRowColFinite_infMetricTheta w q).2

end PentadiagonalMetric

end Papers.arxiv_2307_03439
