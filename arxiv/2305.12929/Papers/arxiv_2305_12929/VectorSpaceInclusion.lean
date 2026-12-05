module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, R. B. Bapat, and Mohammad Farrokhi
Derakhshandeh Ghouchan, "Moore-Penrose inverses of incidence matrices", arXiv:2305.12929 (v1),
https://arxiv.org/abs/2305.12929v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.GrassmannSpace
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2305_12929.QBinomialRuiz

import Papers.arxiv_2305_12929.SubspaceCounting

/-!
# Vector Space Inclusion Incidence Matrices and One-Sided Inverse Identities

This module formalizes the definitions and one-sided inverse identities (Lemma 3.5) of Section 3
("Vector space inclusion incidence matrices", lines 133–206) of A. Azimi, R. B. Bapat, and
M. Farrokhi D. G., *Moore-Penrose inverses of incidence matrices*, `arXiv:2305.12929v1`, under
standard Lean axioms. Symmetry, the Moore–Penrose pseudoinverse formula `M⁺ = M*` (Theorem 3.6),
the prime-characteristic criterion, and concrete benchmarks are proved in
`Papers.arxiv_2305_12929.VectorSpaceMoorePenrose`.

Over any finite division ring `F` of cardinality `q = Fintype.card F` (including `GaloisField p m`
of prime-power order `q = p ^ m`) and finite-dimensional left `F`-vector space `V` of dimension
`n = Module.finrank F V`, for `0 ≤ r ≤ c` the subspace inclusion incidence matrix
`M = Papers.arxiv_2305_12929.subspaceInclusionMatrix R F V r c` has rows indexed by
`Grassmann.Slice F V r`, columns indexed by `Grassmann.Slice F V c`, and `(R, C)`-entry `1` if
`R ≤ C` and `0` otherwise. With `N = max n (r + c)` and `i = Module.finrank F ↥(R.1 ⊓ C.1)`, the
candidate matrix `M* = Papers.arxiv_2305_12929.subspaceInclusionCandidate K F V r c` has
`(C, R)`-entry
$$M^*_{C, R} = (-1)^{r - i}
  \frac{\binom{c - i - 1}{r - i}_q}{\binom{N - r}{c - r}_q \binom{N - c}{r - i}_q} \cdot
  \frac{1}{q^{(c - r)(r - i) + \binom{r - i}{2}}},$$
evaluated via `intQBinom` so the diagonal boundary `r = c`, `i = c` gives `intQBinom q (-1) 0 = 1`.
We prove `M = 1` and `M* = 1` on the diagonal `r = c`, `M * M* = 1` when `r + c ≤ n`, and
`M* * M = 1` when `n ≤ r + c`.

## Main declarations

- `Papers.arxiv_2305_12929.subspaceInclusionMatrix`, `subspaceInclusionMatrix_def`,
  `subspaceInclusionMatrix_apply`, `subspaceInclusionMatrix_apply_of_le`,
  `subspaceInclusionMatrix_apply_of_not_le`, `map_subspaceInclusionMatrix`,
  `subspaceInclusionMatrixFin`, `subspaceInclusionMatrixFin_def`,
  `subspaceInclusionMatrixFin_apply`, `subspaceInclusionMatrixFin_apply_of_le`,
  `subspaceInclusionMatrixFin_apply_of_not_le`, `subspaceInclusionMatrixGF`,
  `subspaceInclusionMatrixGF_def`, `subspaceInclusionMatrixGF_apply_of_le`,
  `subspaceInclusionMatrixGF_apply_of_not_le`: subspace inclusion incidence matrix.
- `Papers.arxiv_2305_12929.subspaceInclusionCandidate`, `subspaceInclusionCandidate_def`,
  `subspaceInclusionCandidate_apply`, `subspaceInclusionCandidate_denom_pos`,
  `subspaceInclusionCandidateFin`, `subspaceInclusionCandidateFin_def`,
  `subspaceInclusionCandidateFin_apply`, `subspaceInclusionCandidateGF`,
  `subspaceInclusionCandidateGF_def`, `subspaceInclusionCandidateGF_apply`: candidate Moore–Penrose
  inverse $M^*$ and positivity of its denominator.
- `Papers.arxiv_2305_12929.subspaceInclusionMatrix_self_eq_one`,
  `subspaceInclusionCandidate_self_eq_one`: diagonal identities $M(n, q; r, r) = I$ and
  $M^*(n, q; r, r) = I$.
- `Papers.arxiv_2305_12929.subspaceInclusionMatrix_mul_subspaceInclusionCandidate_eq_one`,
  `subspaceInclusionMatrixFin_mul_subspaceInclusionCandidateFin_eq_one`,
  `subspaceInclusionMatrixGF_mul_subspaceInclusionCandidateGF_eq_one`,
  `subspaceInclusionCandidate_mul_subspaceInclusionMatrix_eq_one`,
  `subspaceInclusionCandidateFin_mul_subspaceInclusionMatrixFin_eq_one`,
  `subspaceInclusionCandidateGF_mul_subspaceInclusionMatrixGF_eq_one`: one-sided inverse
  identities $M M^* = I$ (`r + c ≤ n`) and $M^* M = I$ (`n ≤ r + c`).

## Source correspondence

From `main.tex` (`arXiv:2305.12929v1`), Section 3 (lines 133–206):

- Lines 134–138 ($M = M(n, q; r, c)$ and $M^*$):
  `Papers.arxiv_2305_12929.subspaceInclusionMatrix`, `subspaceInclusionMatrixFin`,
  `subspaceInclusionMatrixGF`, `subspaceInclusionCandidate`, `subspaceInclusionCandidateFin`,
  `subspaceInclusionCandidateGF`, `subspaceInclusionCandidate_denom_pos`.
- Lemma 3.5 (, lines 178–206):
  `Papers.arxiv_2305_12929.subspaceInclusionMatrix_mul_subspaceInclusionCandidate_eq_one`,
  `subspaceInclusionMatrixFin_mul_subspaceInclusionCandidateFin_eq_one`,
  `subspaceInclusionMatrixGF_mul_subspaceInclusionCandidateGF_eq_one`,
  `subspaceInclusionCandidate_mul_subspaceInclusionMatrix_eq_one`,
  `subspaceInclusionCandidateFin_mul_subspaceInclusionMatrixFin_eq_one`,
  `subspaceInclusionCandidateGF_mul_subspaceInclusionMatrixGF_eq_one`.

## Formalization Notes

None (the prime-characteristic sufficient bound note on line 214 is documented and formalized
in `Papers.arxiv_2305_12929.VectorSpaceMoorePenrose`).
-/

@[expose] public section

namespace Papers.arxiv_2305_12929

open Finset

/-! ### 1. Subspace Inclusion Matrix and Candidate Moore–Penrose Inverse -/

section MatrixDefs

/-- The subspace inclusion incidence matrix indexed by `r`-dimensional and `c`-dimensional subspaces
of `V` over `F`, with `(A, B)`-entry `1` when `A.1 ≤ B.1` and `0` otherwise. -/
noncomputable def subspaceInclusionMatrix (R F V : Type*) [Zero R] [One R]
    [DivisionRing F] [AddCommGroup V] [Module F V] (r c : ℕ) :
    Matrix (Grassmann.Slice F V r) (Grassmann.Slice F V c) R :=
  Matrix.of fun A B ↦ @ite R (A.1 ≤ B.1) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `Papers.arxiv_2305_12929.subspaceInclusionMatrix`. -/
theorem subspaceInclusionMatrix_def (R F V : Type*) [Zero R] [One R]
    [DivisionRing F] [AddCommGroup V] [Module F V] (r c : ℕ) :
    subspaceInclusionMatrix R F V r c =
      Matrix.of fun A B ↦ @ite R (A.1 ≤ B.1) (Classical.propDecidable _) 1 0 := rfl

/-- Entry formula for `Papers.arxiv_2305_12929.subspaceInclusionMatrix` under any
`Decidable (A.1 ≤ B.1)`. -/
theorem subspaceInclusionMatrix_apply {R F V : Type*} [Zero R] [One R]
    [DivisionRing F] [AddCommGroup V] [Module F V] {r c : ℕ}
    (A : Grassmann.Slice F V r) (B : Grassmann.Slice F V c) [Decidable (A.1 ≤ B.1)] :
    subspaceInclusionMatrix R F V r c A B = if A.1 ≤ B.1 then 1 else 0 := by
  rw [subspaceInclusionMatrix_def, Matrix.of_apply]; congr

/-- Entry of `Papers.arxiv_2305_12929.subspaceInclusionMatrix` when `A.1 ≤ B.1`. -/
@[simp, grind =]
theorem subspaceInclusionMatrix_apply_of_le {R F V : Type*} [Zero R] [One R]
    [DivisionRing F] [AddCommGroup V] [Module F V] {r c : ℕ}
    {A : Grassmann.Slice F V r} {B : Grassmann.Slice F V c} (h : A.1 ≤ B.1) :
    subspaceInclusionMatrix R F V r c A B = 1 := by
  classical simp [subspaceInclusionMatrix_apply, h]

/-- Entry of `Papers.arxiv_2305_12929.subspaceInclusionMatrix` when `¬ A.1 ≤ B.1`. -/
@[simp, grind =]
theorem subspaceInclusionMatrix_apply_of_not_le {R F V : Type*} [Zero R] [One R]
    [DivisionRing F] [AddCommGroup V] [Module F V] {r c : ℕ}
    {A : Grassmann.Slice F V r} {B : Grassmann.Slice F V c} (h : ¬ A.1 ≤ B.1) :
    subspaceInclusionMatrix R F V r c A B = 0 := by
  classical simp [subspaceInclusionMatrix_apply, h]

/-- Mapping a zero- and one-preserving function across
`Papers.arxiv_2305_12929.subspaceInclusionMatrix`. -/
theorem map_subspaceInclusionMatrix {R S F V : Type*} [Zero R] [One R] [Zero S] [One S]
    [DivisionRing F] [AddCommGroup V] [Module F V]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (r c : ℕ) :
    (subspaceInclusionMatrix R F V r c).map f = subspaceInclusionMatrix S F V r c := by
  ext A B; by_cases h : A.1 ≤ B.1 <;> simp [h, hf0, hf1]

/-- Subspace inclusion incidence matrix on the coordinate space `Fin n → F`. -/
noncomputable def subspaceInclusionMatrixFin (R F : Type*) [Zero R] [One R]
    [DivisionRing F] (n r c : ℕ) :
    Matrix (Grassmann.Slice F (Fin n → F) r) (Grassmann.Slice F (Fin n → F) c) R :=
  subspaceInclusionMatrix R F (Fin n → F) r c

/-- Definitional unfolding of `Papers.arxiv_2305_12929.subspaceInclusionMatrixFin`. -/
theorem subspaceInclusionMatrixFin_def (R F : Type*) [Zero R] [One R]
    [DivisionRing F] (n r c : ℕ) :
    subspaceInclusionMatrixFin R F n r c = subspaceInclusionMatrix R F (Fin n → F) r c := rfl

/-- Entry formula for `Papers.arxiv_2305_12929.subspaceInclusionMatrixFin` under any
`Decidable (A.1 ≤ B.1)`. -/
theorem subspaceInclusionMatrixFin_apply {R F : Type*} [Zero R] [One R] [DivisionRing F] {n r c : ℕ}
    (A : Grassmann.Slice F (Fin n → F) r) (B : Grassmann.Slice F (Fin n → F) c)
    [Decidable (A.1 ≤ B.1)] :
    subspaceInclusionMatrixFin R F n r c A B = if A.1 ≤ B.1 then 1 else 0 :=
  subspaceInclusionMatrix_apply A B

/-- Entry of `Papers.arxiv_2305_12929.subspaceInclusionMatrixFin` when `A.1 ≤ B.1`. -/
@[simp, grind =]
theorem subspaceInclusionMatrixFin_apply_of_le {R F : Type*} [Zero R] [One R]
    [DivisionRing F] {n r c : ℕ}
    {A : Grassmann.Slice F (Fin n → F) r} {B : Grassmann.Slice F (Fin n → F) c} (h : A.1 ≤ B.1) :
    subspaceInclusionMatrixFin R F n r c A B = 1 :=
  subspaceInclusionMatrix_apply_of_le h

/-- Entry of `Papers.arxiv_2305_12929.subspaceInclusionMatrixFin` when `¬ A.1 ≤ B.1`. -/
@[simp, grind =]
theorem subspaceInclusionMatrixFin_apply_of_not_le {R F : Type*} [Zero R] [One R]
    [DivisionRing F] {n r c : ℕ}
    {A : Grassmann.Slice F (Fin n → F) r} {B : Grassmann.Slice F (Fin n → F) c} (h : ¬ A.1 ≤ B.1) :
    subspaceInclusionMatrixFin R F n r c A B = 0 :=
  subspaceInclusionMatrix_apply_of_not_le h

/-- Subspace inclusion incidence matrix $M(n, q; r, c)$ on `Fin n → GaloisField p m`
(`q = p ^ m` for `m ≥ 1`). -/
noncomputable def subspaceInclusionMatrixGF (R : Type*) [Zero R] [One R]
    (p : ℕ) [Fact p.Prime] (m n r c : ℕ) :
    Matrix (Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) r)
      (Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) c) R :=
  subspaceInclusionMatrixFin R (GaloisField p m) n r c

/-- Definitional unfolding of `Papers.arxiv_2305_12929.subspaceInclusionMatrixGF`. -/
theorem subspaceInclusionMatrixGF_def (R : Type*) [Zero R] [One R]
    (p : ℕ) [Fact p.Prime] (m n r c : ℕ) :
    subspaceInclusionMatrixGF R p m n r c =
      subspaceInclusionMatrixFin R (GaloisField p m) n r c := rfl

/-- Entry of `Papers.arxiv_2305_12929.subspaceInclusionMatrixGF` when `A.1 ≤ B.1`. -/
@[simp, grind =]
theorem subspaceInclusionMatrixGF_apply_of_le {R : Type*} [Zero R] [One R]
    {p : ℕ} [Fact p.Prime] {m n r c : ℕ}
    {A : Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) r}
    {B : Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) c} (h : A.1 ≤ B.1) :
    subspaceInclusionMatrixGF R p m n r c A B = 1 :=
  subspaceInclusionMatrixFin_apply_of_le h

/-- Entry of `Papers.arxiv_2305_12929.subspaceInclusionMatrixGF` when `¬ A.1 ≤ B.1`. -/
@[simp, grind =]
theorem subspaceInclusionMatrixGF_apply_of_not_le {R : Type*} [Zero R] [One R]
    {p : ℕ} [Fact p.Prime] {m n r c : ℕ}
    {A : Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) r}
    {B : Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) c} (h : ¬ A.1 ≤ B.1) :
    subspaceInclusionMatrixGF R p m n r c A B = 0 :=
  subspaceInclusionMatrixFin_apply_of_not_le h

/-- Candidate Moore–Penrose inverse $M^*$ of
`Papers.arxiv_2305_12929.subspaceInclusionMatrix K F V r c`. -/
noncomputable def subspaceInclusionCandidate (K F V : Type*) [Field K]
    [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
    (r c : ℕ) : Matrix (Grassmann.Slice F V c) (Grassmann.Slice F V r) K :=
  Matrix.of fun C R ↦
    let q := Fintype.card F
    let N := max (Module.finrank F V) (r + c)
    let i := Module.finrank F ↥(R.1 ⊓ C.1)
    (-1 : K) ^ (r - i) * intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i) /
      (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
      (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2))

/-- Definitional unfolding of `Papers.arxiv_2305_12929.subspaceInclusionCandidate`. -/
theorem subspaceInclusionCandidate_def (K F V : Type*) [Field K]
    [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] (r c : ℕ) :
    subspaceInclusionCandidate K F V r c =
      Matrix.of fun (C : Grassmann.Slice F V c) (R : Grassmann.Slice F V r) ↦
        let q := Fintype.card F
        let N := max (Module.finrank F V) (r + c)
        let i := Module.finrank F ↥(R.1 ⊓ C.1)
        (-1 : K) ^ (r - i) * intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i) /
          (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
          (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2)) := rfl

/-- Entry evaluation of `Papers.arxiv_2305_12929.subspaceInclusionCandidate`. -/
@[simp, grind =]
theorem subspaceInclusionCandidate_apply {K F V : Type*} [Field K]
    [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
    {r c : ℕ} (C : Grassmann.Slice F V c) (R : Grassmann.Slice F V r) :
    subspaceInclusionCandidate K F V r c C R =
      let q := Fintype.card F
      let N := max (Module.finrank F V) (r + c)
      let i := Module.finrank F ↥(R.1 ⊓ C.1)
      (-1 : K) ^ (r - i) * intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i) /
        (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
        (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2)) := by
  rw [subspaceInclusionCandidate_def, Matrix.of_apply]

/-- Strict positivity of the natural-number denominator of
`Papers.arxiv_2305_12929.subspaceInclusionCandidate`. -/
theorem subspaceInclusionCandidate_denom_pos (F V : Type*) [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] (r c i : ℕ) :
    let q := Fintype.card F
    let N := max (Module.finrank F V) (r + c)
    0 < qBinom q (N - r) (c - r) * qBinom q (N - c) (r - i) *
      q ^ ((c - r) * (r - i) + (r - i).choose 2) := by
  dsimp only
  exact Nat.mul_pos (Nat.mul_pos (Nat.qBinom_pos _ (by omega)) (Nat.qBinom_pos _ (by omega)))
    (Nat.pow_pos Fintype.card_pos)

/-- Candidate Moore–Penrose inverse $M^*$ on `Fin n → F`. -/
noncomputable def subspaceInclusionCandidateFin (K F : Type*) [Field K]
    [DivisionRing F] [Fintype F] (n r c : ℕ) :
    Matrix (Grassmann.Slice F (Fin n → F) c) (Grassmann.Slice F (Fin n → F) r) K :=
  subspaceInclusionCandidate K F (Fin n → F) r c

/-- Definitional unfolding of `Papers.arxiv_2305_12929.subspaceInclusionCandidateFin`. -/
theorem subspaceInclusionCandidateFin_def (K F : Type*) [Field K]
    [DivisionRing F] [Fintype F] (n r c : ℕ) :
    subspaceInclusionCandidateFin K F n r c = subspaceInclusionCandidate K F (Fin n → F) r c := rfl

/-- Entry evaluation of `Papers.arxiv_2305_12929.subspaceInclusionCandidateFin`. -/
@[simp, grind =]
theorem subspaceInclusionCandidateFin_apply {K F : Type*} [Field K]
    [DivisionRing F] [Fintype F] {n r c : ℕ}
    (C : Grassmann.Slice F (Fin n → F) c) (R : Grassmann.Slice F (Fin n → F) r) :
    subspaceInclusionCandidateFin K F n r c C R =
      let q := Fintype.card F
      let N := max n (r + c)
      let i := Module.finrank F ↥(R.1 ⊓ C.1)
      (-1 : K) ^ (r - i) * intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i) /
        (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
        (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2)) := by
  rw [subspaceInclusionCandidateFin_def, subspaceInclusionCandidate_apply, Module.finrank_fin_fun]

/-- Candidate Moore–Penrose inverse $M^*$ on `Fin n → GaloisField p m`
(`q = p ^ m` for `m ≥ 1`). -/
noncomputable def subspaceInclusionCandidateGF (K : Type*) [Field K]
    (p : ℕ) [Fact p.Prime] (m n r c : ℕ) :
    Matrix (Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) c)
      (Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) r) K :=
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  subspaceInclusionCandidateFin K (GaloisField p m) n r c

/-- Definitional unfolding of `Papers.arxiv_2305_12929.subspaceInclusionCandidateGF`. -/
theorem subspaceInclusionCandidateGF_def (K : Type*) [Field K]
    (p : ℕ) [Fact p.Prime] (m n r c : ℕ) :
    let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    subspaceInclusionCandidateGF K p m n r c =
      subspaceInclusionCandidateFin K (GaloisField p m) n r c := rfl

/-- Entry evaluation of `Papers.arxiv_2305_12929.subspaceInclusionCandidateGF` with
`q = p ^ m`. -/
@[simp, grind =]
theorem subspaceInclusionCandidateGF_apply {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {n r c : ℕ}
    (C : Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) c)
    (R : Grassmann.Slice (GaloisField p m) (Fin n → GaloisField p m) r) :
    subspaceInclusionCandidateGF K p m n r c C R =
      let q := p ^ m
      let N := max n (r + c)
      let i := Module.finrank (GaloisField p m) ↥(R.1 ⊓ C.1)
      (-1 : K) ^ (r - i) * intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i) /
        (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
        (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2)) := by
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m (NeZero.ne m)]
  change subspaceInclusionCandidateFin K (GaloisField p m) n r c C R = _
  rw [subspaceInclusionCandidateFin_apply, hcard]

end MatrixDefs

/-! ### 2. Diagonal Case `r = c` and One-Sided Inverse Identities -/

section OneSidedInverses

private lemma finrank_inf_comm {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Submodule F V) : Module.finrank F ↥(A ⊓ B) = Module.finrank F ↥(B ⊓ A) :=
  (LinearEquiv.ofEq (A ⊓ B) (B ⊓ A) (inf_comm A B)).finrank_eq

private lemma natCast_qBinom_eq {R : Type*} [Semiring R] (q n k : ℕ) :
    ((qBinom q n k : ℕ) : R) = qBinom (q : R) n k :=
  RingHom.map_qBinom (Nat.castRingHom R) q n k

private lemma neg_one_pow_sub {K : Type*} [CommRing K] {a b : ℕ} (hba : b ≤ a) :
    (-1 : K) ^ (a - b) = (-1 : K) ^ a * (-1 : K) ^ b := by
  calc (-1 : K) ^ (a - b) = (-1 : K) ^ (a - b) * ((-1 : K) * (-1 : K)) ^ b := by simp
    _ = ((-1 : K) ^ (a - b) * (-1 : K) ^ b) * (-1 : K) ^ b := by rw [mul_pow]; ring
    _ = (-1 : K) ^ a * (-1 : K) ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]

private lemma pow_mul_one_div_pow_add {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (a b : ℕ) :
    x ^ a * (1 / x ^ (a + b)) = 1 / x ^ b := by
  rw [mul_one_div, div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx), pow_add]; ring

private lemma mul_div_eq_of_mul_eq {K : Type*} [Field K] {A B C D₁ D₂ E s : K}
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (h : A * B * D₂ = C * E * D₁) :
    A * (s * B) / D₁ = (C / D₂) * (s * E) := by
  rw [div_eq_iff hD₁]
  have h' : A * B = C * E * D₁ / D₂ := (eq_div_iff hD₂).mpr h
  calc A * (s * B) = s * (A * B) := by ring
    _ = s * (C * E * D₁ / D₂) := by rw [h']
    _ = C / D₂ * (s * E) * D₁ := by ring

private lemma mul_subspaceInclusionMatrix_left {K F V : Type*} [Semiring K] [DivisionRing F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r c : ℕ}
    (X : Matrix (Grassmann.Slice F V c) (Grassmann.Slice F V r) K)
    (R R' : Grassmann.Slice F V r) [DecidablePred fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1] :
    (subspaceInclusionMatrix K F V r c * X) R R' =
      ∑ C ∈ univ.filter (fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1), X C R' := by
  rw [Matrix.mul_apply, sum_filter]
  exact sum_congr rfl fun C _ ↦ by by_cases h : R.1 ≤ C.1 <;> simp [h]

private lemma mul_subspaceInclusionMatrix_right {K F V : Type*} [Semiring K] [DivisionRing F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r c : ℕ}
    (X : Matrix (Grassmann.Slice F V c) (Grassmann.Slice F V r) K)
    (C C' : Grassmann.Slice F V c) [DecidablePred fun R : Grassmann.Slice F V r ↦ R.1 ≤ C'.1] :
    (X * subspaceInclusionMatrix K F V r c) C C' =
      ∑ R ∈ univ.filter (fun R : Grassmann.Slice F V r ↦ R.1 ≤ C'.1), X C R := by
  rw [Matrix.mul_apply, sum_filter]
  exact sum_congr rfl fun R _ ↦ by by_cases h : R.1 ≤ C'.1 <;> simp [h]

/-- On the diagonal `r = c`, `Papers.arxiv_2305_12929.subspaceInclusionMatrix` is the identity
matrix. -/
theorem subspaceInclusionMatrix_self_eq_one (R F V : Type*) [Semiring R]
    [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (r : ℕ) :
    subspaceInclusionMatrix R F V r r = 1 := by
  ext A B
  by_cases hAB : A = B
  · subst hAB; simp
  · have hnle : ¬ A.1 ≤ B.1 := fun hle ↦
      hAB (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (A.2.trans B.2.symm)))
    simp [hAB, hnle]

/-- On the diagonal `r = c`, `Papers.arxiv_2305_12929.subspaceInclusionCandidate` is the
identity matrix. -/
theorem subspaceInclusionCandidate_self_eq_one (K F V : Type*) [Field K]
    [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (r : ℕ) :
    subspaceInclusionCandidate K F V r r = 1 := by
  ext C R
  rw [subspaceInclusionCandidate_apply]
  dsimp only
  by_cases hCR : C = R
  · subst hCR
    have hself : Module.finrank F ↥(C.1 ⊓ C.1) = r := by rw [inf_idem, C.2]
    rw [hself]; simp
  · have hir : Module.finrank F ↥(R.1 ⊓ C.1) ≤ r :=
      (Submodule.finrank_mono inf_le_left).trans_eq R.2
    have hlt : Module.finrank F ↥(R.1 ⊓ C.1) < r := by
      refine lt_of_le_of_ne hir fun heq ↦ hCR ?_
      have hEq : R.1 ⊓ C.1 = R.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans R.2.symm)
      exact (Subtype.ext
        (Submodule.eq_of_le_of_finrank_eq (hEq ▸ inf_le_right) (R.2.trans C.2.symm))).symm
    rw [intQBinom_sub_one_eq_natCast (Fintype.card F) le_rfl hir]
    simp only [hlt.ne', ↓reduceIte]
    rw [qBinom_eq_zero_of_lt _ (by omega)]; simp [hCR]

/-- Over a characteristic-zero field `K` and finite division ring `F`, if `r ≤ c` and
`r + c ≤ Module.finrank F V`, then
`subspaceInclusionMatrix K F V r c * subspaceInclusionCandidate K F V r c = 1`. -/
theorem subspaceInclusionMatrix_mul_subspaceInclusionCandidate_eq_one {K F V : Type*} [Field K]
    [CharZero K] [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {r c : ℕ} (hrc : r ≤ c) (hrcn : r + c ≤ Module.finrank F V) :
    subspaceInclusionMatrix K F V r c * subspaceInclusionCandidate K F V r c = 1 := by
  classical
  rcases eq_or_lt_of_le hrc with rfl | hrlt
  · rw [subspaceInclusionMatrix_self_eq_one, subspaceInclusionCandidate_self_eq_one, Matrix.mul_one]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq0 : (Fintype.card F : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN : max (Module.finrank F V) (r + c) = Module.finrank F V := max_eq_left hrcn
  have hcnr : c ≤ Module.finrank F V - r := by omega
  ext R R'
  rw [mul_subspaceInclusionMatrix_left]
  set q := Fintype.card F
  set n := Module.finrank F V
  by_cases hRR' : R = R'
  · subst hRR'
    simp only [Matrix.one_apply_eq]
    have hconst : ∀ C ∈ univ.filter (fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1),
        subspaceInclusionCandidate K F V r c C R = (((qBinom q (n - r) (c - r) : ℕ) : K))⁻¹ := by
      intro C hC
      have hinf : Module.finrank F ↥(R.1 ⊓ C.1) = r := by
        rw [inf_eq_left.mpr (mem_filter.mp hC).2, R.2]
      rw [subspaceInclusionCandidate_apply]; dsimp only
      simp [q, n, hN, hinf]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hfeq : univ.filter (fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1) =
        univ.filter (fun C : Grassmann.Slice F V c ↦
          R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R.1) = r) := by
      ext C; simp only [mem_filter, mem_univ, true_and, iff_self_and]
      intro hRC; rw [inf_eq_right.mpr hRC, R.2]
    have hself : Module.finrank F ↥(R.1 ⊓ R.1) = r := by rw [inf_idem, R.2]
    have hc := card_slice_superset_inf_eq_of_le hrc hcnr R R
      (by rw [hself]) le_rfl (by rw [hself]; omega)
    dsimp only at hc
    rw [hfeq, hc, hself, show n - 2 * r + r = n - r by omega,
      show c + r - (r + r) = c - r by omega]
    simp only [Nat.sub_self, qBinom_zero_right, one_mul, mul_zero, pow_zero, mul_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.qBinom_pos q (by omega)).ne')
  · simp only [Matrix.one_apply_ne hRR']
    set k := Module.finrank F ↥(R.1 ⊓ R'.1)
    have hkr : k < r := by
      refine lt_of_le_of_ne ((Submodule.finrank_mono inf_le_left).trans_eq R.2) fun heq ↦ hRR' ?_
      have hEq : R.1 ⊓ R'.1 = R.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans R.2.symm)
      exact Subtype.ext
        (Submodule.eq_of_le_of_finrank_eq (hEq ▸ inf_le_right) (R.2.trans R'.2.symm))
    have hmaps : ∀ C ∈ univ.filter (fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1),
        Module.finrank F ↥(C.1 ⊓ R'.1) ∈ Icc k r := fun C hC ↦
      mem_Icc.mpr ⟨Submodule.finrank_mono (inf_le_inf_right R'.1 (mem_filter.mp hC).2),
        (Submodule.finrank_mono inf_le_right).trans_eq R'.2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ i ∈ Icc k r,
        (∑ C ∈ (univ.filter fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1).filter
            (fun C ↦ Module.finrank F ↥(C.1 ⊓ R'.1) = i),
            subspaceInclusionCandidate K F V r c C R') =
          (((qBinom q (c - r) 1 : ℕ) : K) * (-1 : K) ^ r /
            (((qBinom q (r - k) 1 : ℕ) : K) * ((qBinom q (n - r) (r - k) : ℕ) : K))) *
          ((-1 : K) ^ i * ((qBinom q (r - k) (i - k) : ℕ) : K) /
            (q : K) ^ ((i - k) * (r - i) + (r - i).choose 2) *
            ((qBinom q (c - 1 - i) (r - 1 - k) : ℕ) : K)) := by
      intro i hi
      rcases mem_Icc.mp hi with ⟨hki, hir⟩
      rw [filter_filter]
      have hconst : ∀ C ∈ univ.filter
          (fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1 ∧ Module.finrank F ↥(C.1 ⊓ R'.1) = i),
          subspaceInclusionCandidate K F V r c C R' =
            (-1 : K) ^ (r - i) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K) /
              (((qBinom q (n - r) (c - r) : ℕ) : K) * ((qBinom q (n - c) (r - i) : ℕ) : K)) *
              (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2)) := by
        intro C hC
        have hCi : Module.finrank F ↥(R'.1 ⊓ C.1) = i := by
          rw [finrank_inf_comm, (mem_filter.mp hC).2.2]
        rw [subspaceInclusionCandidate_apply]; dsimp only
        rw [show Fintype.card F = q from rfl, show Module.finrank F V = n from rfl, hN, hCi,
          show (c : ℤ) - (i : ℤ) - 1 = ((c - 1 - i : ℕ) : ℤ) by omega,
          intQBinom_natCast_left, ← natCast_qBinom_eq]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul,
        card_slice_superset_inf_eq hrc hcnr R R' hki hir]
      dsimp only
      rw [show Fintype.card F = q from rfl, show Module.finrank F V = n from rfl,
        show Module.finrank F ↥(R.1 ⊓ R'.1) = k from rfl]
      by_cases hric : r + i ≤ c + k
      · simp only [hric, ↓reduceIte]
        set cnt : ℕ := qBinom q (r - k) (i - k) * qBinom q (n - 2 * r + k) (c + k - (r + i))
        have hrow_nat := qBinom_identity_row (q := q) (by omega) hki hir hkr hrlt hrcn
        simp only [hric, ↓reduceIte] at hrow_nat
        have hbinK : (cnt : K) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K) *
            (((qBinom q (r - k) 1 : ℕ) : K) * ((qBinom q (n - r) (r - k) : ℕ) : K)) =
            (((qBinom q (c - r) 1 : ℕ) : K) * (-1 : K) ^ r) *
            ((-1 : K) ^ r * (((qBinom q (c - 1 - i) (r - 1 - k) : ℕ) : K) *
              ((qBinom q (r - k) (i - k) : ℕ) : K))) *
            (((qBinom q (n - r) (c - r) : ℕ) : K) * ((qBinom q (n - c) (r - i) : ℕ) : K)) := by
          have hK : (cnt : K) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K) *
              (((qBinom q (r - k) 1 : ℕ) : K) * ((qBinom q (n - r) (r - k) : ℕ) : K)) =
              ((qBinom q (c - r) 1 : ℕ) : K) * ((qBinom q (c - 1 - i) (r - 1 - k) : ℕ) : K) *
              ((qBinom q (r - k) (i - k) : ℕ) : K) *
              (((qBinom q (n - r) (c - r) : ℕ) : K) * ((qBinom q (n - c) (r - i) : ℕ) : K)) := by
            exact_mod_cast hrow_nat
          have hr2 : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by rw [← mul_pow]; simp
          calc _ = _ := hK
            _ = _ := by
              conv_lhs => rw [← one_mul (((qBinom q (c - r) 1 : ℕ) : K)), ← hr2]
              ring
        have hexp : (c - r) * (r - i) + (r - i).choose 2 =
            (c + k - (r + i)) * (r - i) + ((i - k) * (r - i) + (r - i).choose 2) := by
          rw [← add_assoc, ← add_mul, show c + k - (r + i) + (i - k) = c - r by omega]
        have hpow : ((q ^ ((c + k - (r + i)) * (r - i)) : ℕ) : K) *
            (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2)) =
            1 / (q : K) ^ ((i - k) * (r - i) + (r - i).choose 2) := by
          rw [Nat.cast_pow, hexp]; exact pow_mul_one_div_pow_add hq0 _ _
        have hden1 : (((qBinom q (n - r) (c - r) : ℕ) : K) *
            ((qBinom q (n - c) (r - i) : ℕ) : K)) ≠ 0 := by
          exact_mod_cast (Nat.mul_pos (Nat.qBinom_pos q (by omega))
            (Nat.qBinom_pos q (by omega))).ne'
        have hden2 : (((qBinom q (r - k) 1 : ℕ) : K) *
            ((qBinom q (n - r) (r - k) : ℕ) : K)) ≠ 0 := by
          exact_mod_cast (Nat.mul_pos (Nat.qBinom_pos q (by omega))
            (Nat.qBinom_pos q (by omega))).ne'
        rw [Nat.cast_mul cnt,
          show (cnt : K) * ((q ^ ((c + k - (r + i)) * (r - i)) : ℕ) : K) *
            ((-1 : K) ^ (r - i) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K) /
              (((qBinom q (n - r) (c - r) : ℕ) : K) * ((qBinom q (n - c) (r - i) : ℕ) : K)) *
              (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2))) =
            ((cnt : K) * ((-1 : K) ^ (r - i) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K)) /
              (((qBinom q (n - r) (c - r) : ℕ) : K) * ((qBinom q (n - c) (r - i) : ℕ) : K))) *
              (((q ^ ((c + k - (r + i)) * (r - i)) : ℕ) : K) *
                (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2))) by ring,
          hpow, mul_div_eq_of_mul_eq hden1 hden2 hbinK, neg_one_pow_sub hir]
        have hr2 : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by rw [← mul_pow]; simp
        calc (((qBinom q (c - r) 1 : ℕ) : K) * (-1 : K) ^ r /
              (((qBinom q (r - k) 1 : ℕ) : K) * ((qBinom q (n - r) (r - k) : ℕ) : K))) *
              ((-1 : K) ^ r * (-1 : K) ^ i *
                ((-1 : K) ^ r * (((qBinom q (c - 1 - i) (r - 1 - k) : ℕ) : K) *
                  ((qBinom q (r - k) (i - k) : ℕ) : K)))) *
              (1 / (q : K) ^ ((i - k) * (r - i) + (r - i).choose 2))
            = (((qBinom q (c - r) 1 : ℕ) : K) * (-1 : K) ^ r /
              (((qBinom q (r - k) 1 : ℕ) : K) * ((qBinom q (n - r) (r - k) : ℕ) : K))) *
              (((-1 : K) ^ r * (-1 : K) ^ r) *
                ((-1 : K) ^ i * ((qBinom q (r - k) (i - k) : ℕ) : K) /
                  (q : K) ^ ((i - k) * (r - i) + (r - i).choose 2) *
                  ((qBinom q (c - 1 - i) (r - 1 - k) : ℕ) : K))) := by ring
          _ = _ := by rw [hr2, one_mul]
      · simp only [hric, ↓reduceIte, Nat.cast_zero, zero_mul]
        rw [qBinom_eq_zero_of_lt q (by omega : c - 1 - i < r - 1 - k), Nat.cast_zero, mul_zero,
          mul_zero]
    rw [sum_congr rfl hfiber, ← mul_sum]
    suffices hzero : ∑ i ∈ Icc k r,
        ((-1 : K) ^ i * ((qBinom q (r - k) (i - k) : ℕ) : K) /
          (q : K) ^ ((i - k) * (r - i) + (r - i).choose 2) *
          ((qBinom q (c - 1 - i) (r - 1 - k) : ℕ) : K)) = 0 by rw [hzero, mul_zero]
    have hbij : ∑ i ∈ Icc k r,
        ((-1 : K) ^ i * ((qBinom q (r - k) (i - k) : ℕ) : K) /
          (q : K) ^ ((i - k) * (r - i) + (r - i).choose 2) *
          ((qBinom q (c - 1 - i) (r - 1 - k) : ℕ) : K)) =
        (-1 : K) ^ r * ∑ l ∈ range (r - k + 1),
          (-1 : K) ^ l * ((qBinom q (r - k) l : ℕ) : K) /
            (q : K) ^ (l * (r - k - l) + l.choose 2) *
            ((qBinom q (c - 1 - r + l) (r - k - 1) : ℕ) : K) := by
      rw [mul_sum]
      refine sum_bij (fun i _ ↦ r - i)
        (fun i hi ↦ mem_range.mpr (by have := (mem_Icc.mp hi).1; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by have := (mem_Icc.mp hi₁).2; have := (mem_Icc.mp hi₂).2; omega)
        (fun l hl ↦ ⟨r - l, mem_Icc.mpr ⟨by have := mem_range.mp hl; omega, by omega⟩,
          by have := mem_range.mp hl; omega⟩)
        fun i hi ↦ ?_
      rcases mem_Icc.mp hi with ⟨hki, hir⟩
      have hik : i - k = r - k - (r - i) := by omega
      have hsymm : qBinom q (r - k) (i - k) = qBinom q (r - k) (r - i) := by
        rw [hik]; exact qBinom_symm q (by omega)
      have hsign : (-1 : K) ^ i = (-1 : K) ^ r * (-1 : K) ^ (r - i) := by
        conv_lhs => rw [show i = r - (r - i) by omega]
        exact neg_one_pow_sub (Nat.sub_le r i)
      rw [hsymm, hsign, show (i - k) * (r - i) = (r - i) * (r - k - (r - i)) by rw [hik, mul_comm],
        show c - 1 - i = c - 1 - r + (r - i) by omega, show r - 1 - k = r - k - 1 by omega]
      ring
    rw [hbij, sum_neg_one_pow_qBinom_div_pow_mul_qBinom_add_eq_zero hq2 (by omega), mul_zero]

/-- `Fin n → F` specialization of
`Papers.arxiv_2305_12929.subspaceInclusionMatrix_mul_subspaceInclusionCandidate_eq_one`. -/
theorem subspaceInclusionMatrixFin_mul_subspaceInclusionCandidateFin_eq_one {K F : Type*}
    [Field K] [CharZero K] [DivisionRing F] [Fintype F] {n r c : ℕ}
    (hrc : r ≤ c) (hrcn : r + c ≤ n) :
    subspaceInclusionMatrixFin K F n r c * subspaceInclusionCandidateFin K F n r c = 1 := by
  rw [subspaceInclusionMatrixFin_def, subspaceInclusionCandidateFin_def]
  exact subspaceInclusionMatrix_mul_subspaceInclusionCandidate_eq_one hrc
    (by rwa [Module.finrank_fin_fun])

/-- `GaloisField p m` specialization of
`Papers.arxiv_2305_12929.subspaceInclusionMatrix_mul_subspaceInclusionCandidate_eq_one`. -/
theorem subspaceInclusionMatrixGF_mul_subspaceInclusionCandidateGF_eq_one {K : Type*}
    [Field K] [CharZero K] {p : ℕ} [Fact p.Prime] {m n r c : ℕ}
    (hrc : r ≤ c) (hrcn : r + c ≤ n) :
    subspaceInclusionMatrixGF K p m n r c * subspaceInclusionCandidateGF K p m n r c = 1 := by
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  rw [subspaceInclusionMatrixGF_def]
  exact subspaceInclusionMatrixFin_mul_subspaceInclusionCandidateFin_eq_one hrc hrcn

/-- Over a characteristic-zero field `K` and finite division ring `F`, if `r ≤ c` and
`Module.finrank F V ≤ r + c`, then
`subspaceInclusionCandidate K F V r c * subspaceInclusionMatrix K F V r c = 1`. -/
theorem subspaceInclusionCandidate_mul_subspaceInclusionMatrix_eq_one {K F V : Type*} [Field K]
    [CharZero K] [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {r c : ℕ} (hrc : r ≤ c) (hn : Module.finrank F V ≤ r + c) :
    subspaceInclusionCandidate K F V r c * subspaceInclusionMatrix K F V r c = 1 := by
  classical
  rcases eq_or_lt_of_le hrc with rfl | hrlt
  · rw [subspaceInclusionCandidate_self_eq_one, subspaceInclusionMatrix_self_eq_one, Matrix.mul_one]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq0 : (Fintype.card F : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN : max (Module.finrank F V) (r + c) = r + c := max_eq_right hn
  ext C C'
  rw [mul_subspaceInclusionMatrix_right]
  set q := Fintype.card F
  by_cases hCC' : C = C'
  · subst hCC'
    simp only [Matrix.one_apply_eq]
    have hconst : ∀ R ∈ univ.filter (fun R : Grassmann.Slice F V r ↦ R.1 ≤ C.1),
        subspaceInclusionCandidate K F V r c C R = (((qBinom q c r : ℕ) : K))⁻¹ := by
      intro R hR
      have hinf : Module.finrank F ↥(R.1 ⊓ C.1) = r := by
        rw [inf_eq_left.mpr (mem_filter.mp hR).2, R.2]
      rw [subspaceInclusionCandidate_apply]; dsimp only
      rw [show Fintype.card F = q from rfl, hN, hinf, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
        qBinom_symm q hrc]
      simp
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hfeq : univ.filter (fun R : Grassmann.Slice F V r ↦ R.1 ≤ C.1) =
        univ.filter (fun R : Grassmann.Slice F V r ↦
          R.1 ≤ C.1 ∧ Module.finrank F ↥(R.1 ⊓ C.1) = r) := by
      ext R; simp only [mem_filter, mem_univ, true_and, iff_self_and]
      intro hRC; rw [inf_eq_left.mpr hRC, R.2]
    have hc := card_slice_subset_inf_eq (le_rfl : r ≤ r) C C
    dsimp only at hc
    rw [hfeq, hc, show Fintype.card F = q from rfl, inf_idem, C.2]
    simp only [Nat.sub_self, qBinom_zero_right, mul_one, zero_mul, pow_zero]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.qBinom_pos q hrc).ne')
  · simp only [Matrix.one_apply_ne hCC']
    set k := Module.finrank F ↥(C.1 ⊓ C'.1)
    have hkc : k < c := by
      refine lt_of_le_of_ne ((Submodule.finrank_mono inf_le_left).trans_eq C.2) fun heq ↦ hCC' ?_
      have hEq : C.1 ⊓ C'.1 = C.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans C.2.symm)
      exact Subtype.ext
        (Submodule.eq_of_le_of_finrank_eq (hEq ▸ inf_le_right) (C.2.trans C'.2.symm))
    have hck_le_r : c - k ≤ r := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq C.1 C'.1
      have hle : Module.finrank F ↥(C.1 ⊔ C'.1) ≤ Module.finrank F V := Submodule.finrank_le _
      rw [C.2, C'.2] at hsup; omega
    have hmaps : ∀ R ∈ univ.filter (fun R : Grassmann.Slice F V r ↦ R.1 ≤ C'.1),
        Module.finrank F ↥(R.1 ⊓ C.1) ∈ range (r + 1) := fun R _ ↦
      mem_range.mpr (Nat.lt_succ_of_le ((Submodule.finrank_mono inf_le_left).trans_eq R.2))
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ i ∈ range (r + 1),
        (∑ R ∈ (univ.filter fun R : Grassmann.Slice F V r ↦ R.1 ≤ C'.1).filter
            (fun R ↦ Module.finrank F ↥(R.1 ⊓ C.1) = i),
            subspaceInclusionCandidate K F V r c C R) =
          (((qBinom q (c - r) 1 : ℕ) : K) /
            (((qBinom q (c - k) 1 : ℕ) : K) * ((qBinom q c k : ℕ) : K))) *
          ((-1 : K) ^ (r - i) * ((qBinom q (c - k) (r - i) : ℕ) : K) /
            (q : K) ^ ((r - i) * (c - k - (r - i)) + (r - i).choose 2) *
            ((qBinom q (c - 1 - i) (c - 1 - k) : ℕ) : K)) := by
      intro i hi
      have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [filter_filter]
      have hconst : ∀ R ∈ univ.filter
          (fun R : Grassmann.Slice F V r ↦ R.1 ≤ C'.1 ∧ Module.finrank F ↥(R.1 ⊓ C.1) = i),
          subspaceInclusionCandidate K F V r c C R =
            (-1 : K) ^ (r - i) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K) /
              (((qBinom q c r : ℕ) : K) * ((qBinom q r i : ℕ) : K)) *
              (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2)) := by
        intro R hR
        rw [subspaceInclusionCandidate_apply]; dsimp only
        rw [show Fintype.card F = q from rfl, hN, (mem_filter.mp hR).2.2,
          show (c : ℤ) - (i : ℤ) - 1 = ((c - 1 - i : ℕ) : ℤ) by omega,
          intQBinom_natCast_left, ← natCast_qBinom_eq, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
          qBinom_symm q hrc, qBinom_symm q hir]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul,
        card_slice_subset_inf_eq hir C C']
      dsimp only
      rw [show Fintype.card F = q from rfl, show Module.finrank F ↥(C.1 ⊓ C'.1) = k from rfl]
      by_cases hcond : i ≤ k ∧ r - i ≤ c - k
      · rcases hcond with ⟨hik, hrik⟩
        set cnt : ℕ := qBinom q k i * qBinom q (c - k) (r - i)
        have hbinK : (cnt : K) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K) *
            (((qBinom q (c - k) 1 : ℕ) : K) * ((qBinom q c k : ℕ) : K)) =
            ((qBinom q (c - r) 1 : ℕ) : K) *
            (((qBinom q (c - 1 - i) (c - 1 - k) : ℕ) : K) *
              ((qBinom q (c - k) (r - i) : ℕ) : K)) *
            (((qBinom q c r : ℕ) : K) * ((qBinom q r i : ℕ) : K)) := by
          have hK : (cnt : K) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K) *
              (((qBinom q (c - k) 1 : ℕ) : K) * ((qBinom q c k : ℕ) : K)) =
              ((qBinom q (c - r) 1 : ℕ) : K) * ((qBinom q (c - 1 - i) (c - 1 - k) : ℕ) : K) *
              ((qBinom q (c - k) (r - i) : ℕ) : K) *
              (((qBinom q c r : ℕ) : K) * ((qBinom q r i : ℕ) : K)) := by
            exact_mod_cast qBinom_identity_col (q := q) (by omega) hir hkc hrlt
          linear_combination hK
        have hexp : (c - r) * (r - i) + (r - i).choose 2 =
            (r - i) * (k - i) + ((r - i) * (c - k - (r - i)) + (r - i).choose 2) := by
          rw [← add_assoc, ← mul_add, show k - i + (c - k - (r - i)) = c - r by omega, mul_comm]
        have hpow : ((q ^ ((r - i) * (k - i)) : ℕ) : K) *
            (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2)) =
            1 / (q : K) ^ ((r - i) * (c - k - (r - i)) + (r - i).choose 2) := by
          rw [Nat.cast_pow, hexp]; exact pow_mul_one_div_pow_add hq0 _ _
        have hden1 : (((qBinom q c r : ℕ) : K) * ((qBinom q r i : ℕ) : K)) ≠ 0 := by
          exact_mod_cast (Nat.mul_pos (Nat.qBinom_pos q hrc) (Nat.qBinom_pos q hir)).ne'
        have hden2 : (((qBinom q (c - k) 1 : ℕ) : K) * ((qBinom q c k : ℕ) : K)) ≠ 0 := by
          exact_mod_cast (Nat.mul_pos (Nat.qBinom_pos q (by omega))
            (Nat.qBinom_pos q (Nat.le_of_lt hkc))).ne'
        rw [Nat.cast_mul cnt,
          show (cnt : K) * ((q ^ ((r - i) * (k - i)) : ℕ) : K) *
            ((-1 : K) ^ (r - i) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K) /
              (((qBinom q c r : ℕ) : K) * ((qBinom q r i : ℕ) : K)) *
              (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2))) =
            ((cnt : K) * ((-1 : K) ^ (r - i) * ((qBinom q (c - 1 - i) (r - i) : ℕ) : K)) /
              (((qBinom q c r : ℕ) : K) * ((qBinom q r i : ℕ) : K))) *
              (((q ^ ((r - i) * (k - i)) : ℕ) : K) *
                (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2))) by ring,
          hpow, mul_div_eq_of_mul_eq hden1 hden2 hbinK]
        ring
      · rcases lt_or_ge k i with hki | hik
        · rw [qBinom_eq_zero_of_lt q hki, zero_mul, zero_mul, Nat.cast_zero, zero_mul,
            qBinom_eq_zero_of_lt q (by omega : c - 1 - i < c - 1 - k), Nat.cast_zero, mul_zero,
            mul_zero]
        · rw [qBinom_eq_zero_of_lt q (by omega : c - k < r - i), mul_zero, zero_mul,
            Nat.cast_zero, zero_mul, mul_zero, zero_div, zero_mul, mul_zero]
    rw [sum_congr rfl hfiber, ← mul_sum]
    suffices hzero : ∑ i ∈ range (r + 1),
        ((-1 : K) ^ (r - i) * ((qBinom q (c - k) (r - i) : ℕ) : K) /
          (q : K) ^ ((r - i) * (c - k - (r - i)) + (r - i).choose 2) *
          ((qBinom q (c - 1 - i) (c - 1 - k) : ℕ) : K)) = 0 by rw [hzero, mul_zero]
    have hreflect : ∑ i ∈ range (r + 1),
        ((-1 : K) ^ (r - i) * ((qBinom q (c - k) (r - i) : ℕ) : K) /
          (q : K) ^ ((r - i) * (c - k - (r - i)) + (r - i).choose 2) *
          ((qBinom q (c - 1 - i) (c - 1 - k) : ℕ) : K)) =
        ∑ j ∈ range (r + 1),
          (-1 : K) ^ j * ((qBinom q (c - k) j : ℕ) : K) /
            (q : K) ^ (j * (c - k - j) + j.choose 2) *
            ((qBinom q (c - 1 - r + j) (c - k - 1) : ℕ) : K) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.succ_sub_one, show r - (r - j) = j by omega,
        show c - 1 - (r - j) = c - 1 - r + j by omega, show c - 1 - k = c - k - 1 by omega]
    have hsub_range : range (c - k + 1) ⊆ range (r + 1) :=
      fun j hj ↦ mem_range.mpr (by have := mem_range.mp hj; omega)
    rw [hreflect, ← sum_subset hsub_range]
    · exact sum_neg_one_pow_qBinom_div_pow_mul_qBinom_add_eq_zero hq2 (by omega)
    · intro j _ hjnot
      rw [qBinom_eq_zero_of_lt q (by rw [mem_range] at hjnot; omega), Nat.cast_zero, mul_zero,
        zero_div, zero_mul]

/-- `Fin n → F` specialization of
`Papers.arxiv_2305_12929.subspaceInclusionCandidate_mul_subspaceInclusionMatrix_eq_one`. -/
theorem subspaceInclusionCandidateFin_mul_subspaceInclusionMatrixFin_eq_one {K F : Type*}
    [Field K] [CharZero K] [DivisionRing F] [Fintype F] {n r c : ℕ}
    (hrc : r ≤ c) (hn : n ≤ r + c) :
    subspaceInclusionCandidateFin K F n r c * subspaceInclusionMatrixFin K F n r c = 1 := by
  rw [subspaceInclusionCandidateFin_def, subspaceInclusionMatrixFin_def]
  exact subspaceInclusionCandidate_mul_subspaceInclusionMatrix_eq_one hrc
    (by rwa [Module.finrank_fin_fun])

/-- `GaloisField p m` specialization of
`Papers.arxiv_2305_12929.subspaceInclusionCandidate_mul_subspaceInclusionMatrix_eq_one`. -/
theorem subspaceInclusionCandidateGF_mul_subspaceInclusionMatrixGF_eq_one {K : Type*}
    [Field K] [CharZero K] {p : ℕ} [Fact p.Prime] {m n r c : ℕ}
    (hrc : r ≤ c) (hn : n ≤ r + c) :
    subspaceInclusionCandidateGF K p m n r c * subspaceInclusionMatrixGF K p m n r c = 1 := by
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  rw [subspaceInclusionMatrixGF_def]
  exact subspaceInclusionCandidateFin_mul_subspaceInclusionMatrixFin_eq_one hrc hn

end OneSidedInverses

end Papers.arxiv_2305_12929
