module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, R. B. Bapat, and Mohammad Farrokhi
Derakhshandeh Ghouchan, "Moore-Penrose inverses of incidence matrices", arXiv:2305.12929 (v1),
https://arxiv.org/abs/2305.12929v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2305_12929.VectorSpaceInclusion

import PaperLib.RingTheory.HabiroRing.QAnalogue
import Papers.arxiv_2305_12929.SubspaceCounting

/-!
# Moore–Penrose Pseudoinverse Formula and Prime-Characteristic Criterion for Subspace Inclusion

This module formalizes Theorem 3.6 and the prime-characteristic Moore–Penrose criterion of
Section 3 ("Vector space inclusion incidence matrices", lines 210–215) of A. Azimi, R. B. Bapat,
and M. Farrokhi D. G., *Moore-Penrose inverses of incidence matrices*, `arXiv:2305.12929v1`, under
standard Lean axioms.

Building on the matrix definitions and one-sided inverse identities in
`Papers.arxiv_2305_12929.VectorSpaceInclusion`, we establish symmetry of `M * M*` and `M* * M`,
deduce `M⁺ = M*` over characteristic-zero star-ordered fields with trivial star involution
(including `ℝ`), clear universal integer denominators over fields of characteristic `p` not
dividing `qBinom q (N - r) (c - r) * (∏ j ∈ Finset.range (r + 1), qBinom q (N - c) j) * q` (in
particular for prime `p > qBinom q (max (n - r) c) 1` not dividing `q`), refute the un-`q`-deformed
bound `p > max (n - r) c` on `F = ZMod 2`, `V = Fin 3 → ZMod 2`, `p = 3`, and verify concrete
rectangular and square non-vacuity benchmarks over `ZMod 2`.

## Main declarations

- `Papers.arxiv_2305_12929.isSymm_subspaceInclusionMatrix_mul_subspaceInclusionCandidate`,
  `Papers.arxiv_2305_12929.isSymm_subspaceInclusionCandidate_mul_subspaceInclusionMatrix`,
  `Papers.arxiv_2305_12929.isMoorePenroseInverse_subspaceInclusionMatrix`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrix`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrix_real`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrixFin`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrixFin_real`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrixGF`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrixGF_real`: symmetry and Moore–Penrose
  formula $M^+ = M^*$.
- `Papers.arxiv_2305_12929.subspaceInclusionCandidate_moorePenrose_of_charP`,
  `Papers.arxiv_2305_12929.isMoorePenroseInverse_subspaceInclusionMatrix_of_charP`,
  `Papers.arxiv_2305_12929.subspaceInclusionCandidate_moorePenrose_of_qInt_max_lt_charP`,
  `Papers.arxiv_2305_12929.counterexample_line214_charP_bound`: prime-characteristic Moore–Penrose
  criterion, $q$-integer sufficient bound, and counterexample to the un-$q$-deformed bound.
- `Papers.arxiv_2305_12929.subspaceInclusion_witness_zmod_two_four_one_two`,
  `Papers.arxiv_2305_12929.subspaceInclusion_witness_zmod_two_four_two_three`,
  `Papers.arxiv_2305_12929.subspaceInclusion_witness_zmod_two_three_two_two`: concrete
  non-vacuity benchmarks.

## Source correspondence

From `main.tex` (`arXiv:2305.12929v1`), Section 3 (lines 210–215):

- Theorem 3.6 (, lines 210–212):
  `Papers.arxiv_2305_12929.isSymm_subspaceInclusionMatrix_mul_subspaceInclusionCandidate`,
  `Papers.arxiv_2305_12929.isSymm_subspaceInclusionCandidate_mul_subspaceInclusionMatrix`,
  `Papers.arxiv_2305_12929.isMoorePenroseInverse_subspaceInclusionMatrix`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrix`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrix_real`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrixFin`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrixFin_real`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrixGF`,
  `Papers.arxiv_2305_12929.pinv_subspaceInclusionMatrixGF_real`.
- Prime-characteristic criterion and bound (line 214):
  `Papers.arxiv_2305_12929.subspaceInclusionCandidate_moorePenrose_of_charP`,
  `Papers.arxiv_2305_12929.isMoorePenroseInverse_subspaceInclusionMatrix_of_charP`,
  `Papers.arxiv_2305_12929.subspaceInclusionCandidate_moorePenrose_of_qInt_max_lt_charP`,
  `Papers.arxiv_2305_12929.counterexample_line214_charP_bound`.

## Formalization Notes

1. **Prime-characteristic sufficient bound on line 214**: the exact non-divisibility condition
   $p \nmid \binom{N - r}{c - r}_q \binom{N - c}{0}_q \cdots \binom{N - c}{r}_q q$ on line 214 holds
   verbatim (`Papers.arxiv_2305_12929.subspaceInclusionCandidate_moorePenrose_of_charP`), whereas
   the illustrative bound "$p > \max\{n - r, c\}$ not dividing $q$" carried over from Section 2
   omits $q$-deformation: at $q = 2, n = 3, r = 1, c = 2$ and $p = 3$, one has
   $p = 3 > 2 = \max\{n - r, c\}$ and $3 \nmid 2$, yet $\binom{N - r}{c - r}_q = \binom{2}{1}_2 = 3$
   is divisible by $3$ and $M^*$ over $\mathbb{F}_3$ fails $M M^* M = M$
   (`Papers.arxiv_2305_12929.counterexample_line214_charP_bound`). Replacing $\max\{n - r, c\}$ by
   its $q$-integer analogue $\binom{\max\{n - r, c\}}{1}_q < p$ restores the sufficient bound
   (`Papers.arxiv_2305_12929.subspaceInclusionCandidate_moorePenrose_of_qInt_max_lt_charP`).
-/

public section

namespace Papers.arxiv_2305_12929

open Finset

/-! ### 1. Symmetry and Moore–Penrose Pseudoinverse Formula -/

section MoorePenrose

private lemma finrank_inf_comm {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (A B : Submodule F V) : Module.finrank F ↥(A ⊓ B) = Module.finrank F ↥(B ⊓ A) :=
  (LinearEquiv.ofEq (A ⊓ B) (B ⊓ A) (inf_comm A B)).finrank_eq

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

/-- Over any field `K` and finite division ring `F`,
`subspaceInclusionMatrix K F V r c * subspaceInclusionCandidate K F V r c` is symmetric. -/
theorem isSymm_subspaceInclusionMatrix_mul_subspaceInclusionCandidate (K F V : Type*) [Field K]
    [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (r c : ℕ) :
    (subspaceInclusionMatrix K F V r c * subspaceInclusionCandidate K F V r c).IsSymm := by
  classical
  set q := Fintype.card F
  set N := max (Module.finrank F V) (r + c)
  let w : ℕ → K := fun i ↦
    (-1 : K) ^ (r - i) * intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i) /
      (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
      (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2))
  have hentry : ∀ R R' : Grassmann.Slice F V r,
      (subspaceInclusionMatrix K F V r c * subspaceInclusionCandidate K F V r c) R R' =
        ∑ i ∈ range (r + 1),
          ((let k := Module.finrank F ↥(R.1 ⊓ R'.1)
            if k ≤ i ∧ r + i ≤ c + k then
              qBinom q (r - k) (i - k) *
                qBinom q (Module.finrank F V - (2 * r - k)) (c + k - (r + i)) *
                q ^ ((c + k - (r + i)) * (r - i))
            else 0 : ℕ) : K) * w i := by
    intro R R'
    rw [mul_subspaceInclusionMatrix_left]
    have hw : ∀ C ∈ univ.filter (fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1),
        subspaceInclusionCandidate K F V r c C R' = w (Module.finrank F ↥(C.1 ⊓ R'.1)) := by
      intro C _; simp only [subspaceInclusionCandidate_apply, finrank_inf_comm R'.1 C.1]; rfl
    have hmaps : ∀ C ∈ univ.filter (fun C : Grassmann.Slice F V c ↦ R.1 ≤ C.1),
        Module.finrank F ↥(C.1 ⊓ R'.1) ∈ range (r + 1) := fun C _ ↦
      mem_range.mpr (Nat.lt_succ_of_le ((Submodule.finrank_mono inf_le_right).trans_eq R'.2))
    rw [sum_congr rfl hw, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [filter_filter, sum_congr rfl (fun C hC ↦ by rw [(mem_filter.mp hC).2.2]), sum_const,
      nsmul_eq_mul, card_slice_superset_inf_eq_aux R R' i]
  ext R R'
  rw [Matrix.transpose_apply, hentry R' R, hentry R R', finrank_inf_comm R'.1 R.1]

/-- Over any field `K` and finite division ring `F`,
`subspaceInclusionCandidate K F V r c * subspaceInclusionMatrix K F V r c` is symmetric. -/
theorem isSymm_subspaceInclusionCandidate_mul_subspaceInclusionMatrix (K F V : Type*) [Field K]
    [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (r c : ℕ) :
    (subspaceInclusionCandidate K F V r c * subspaceInclusionMatrix K F V r c).IsSymm := by
  classical
  set q := Fintype.card F
  set N := max (Module.finrank F V) (r + c)
  let w : ℕ → K := fun i ↦
    (-1 : K) ^ (r - i) * intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i) /
      (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
      (1 / (q : K) ^ ((c - r) * (r - i) + (r - i).choose 2))
  have hentry : ∀ C C' : Grassmann.Slice F V c,
      (subspaceInclusionCandidate K F V r c * subspaceInclusionMatrix K F V r c) C C' =
        ∑ i ∈ range (r + 1),
          ((let k := Module.finrank F ↥(C.1 ⊓ C'.1)
            qBinom q k i * qBinom q (c - k) (r - i) * q ^ ((r - i) * (k - i)) : ℕ) : K) * w i := by
    intro C C'
    rw [mul_subspaceInclusionMatrix_right]
    have hw : ∀ R ∈ univ.filter (fun R : Grassmann.Slice F V r ↦ R.1 ≤ C'.1),
        subspaceInclusionCandidate K F V r c C R = w (Module.finrank F ↥(R.1 ⊓ C.1)) := by
      intro R _; simp only [subspaceInclusionCandidate_apply]; rfl
    have hmaps : ∀ R ∈ univ.filter (fun R : Grassmann.Slice F V r ↦ R.1 ≤ C'.1),
        Module.finrank F ↥(R.1 ⊓ C.1) ∈ range (r + 1) := fun R _ ↦
      mem_range.mpr (Nat.lt_succ_of_le ((Submodule.finrank_mono inf_le_left).trans_eq R.2))
    rw [sum_congr rfl hw, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [filter_filter, sum_congr rfl (fun R hR ↦ by rw [(mem_filter.mp hR).2.2]), sum_const,
      nsmul_eq_mul, card_slice_subset_inf_eq hir C C']
  ext C C'
  rw [Matrix.transpose_apply, hentry C' C, hentry C C', finrank_inf_comm C'.1 C.1]

/-- Over a characteristic-zero field `K` with trivial star involution, for `r ≤ c`,
`Papers.arxiv_2305_12929.subspaceInclusionCandidate K F V r c` is the Moore–Penrose
`{1,2,3,4}`-inverse of `Papers.arxiv_2305_12929.subspaceInclusionMatrix K F V r c`. -/
theorem isMoorePenroseInverse_subspaceInclusionMatrix {K F V : Type*} [Field K] [CharZero K]
    [StarRing K] [TrivialStar K] [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r c : ℕ} (hrc : r ≤ c) :
    Matrix.IsMoorePenroseInverse (subspaceInclusionMatrix K F V r c)
      (subspaceInclusionCandidate K F V r c) := by
  set M := subspaceInclusionMatrix K F V r c
  set Mstar := subspaceInclusionCandidate K F V r c
  have hsymm1 : (M * Mstar).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_subspaceInclusionMatrix_mul_subspaceInclusionCandidate K F V r c)
  have hsymm2 : (Mstar * M).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_subspaceInclusionCandidate_mul_subspaceInclusionMatrix K F V r c)
  rw [Matrix.isMoorePenroseInverse_iff]
  rcases le_total (r + c) (Module.finrank F V) with hrcn | hn
  · have hMM := subspaceInclusionMatrix_mul_subspaceInclusionCandidate_eq_one (K := K) hrc hrcn
    exact ⟨by rw [hMM, Matrix.one_mul], by rw [Matrix.mul_assoc, hMM, Matrix.mul_one],
      hsymm1, hsymm2⟩
  · have hMM := subspaceInclusionCandidate_mul_subspaceInclusionMatrix_eq_one (K := K) hrc hn
    exact ⟨by rw [Matrix.mul_assoc, hMM, Matrix.mul_one], by rw [hMM, Matrix.one_mul],
      hsymm1, hsymm2⟩

private lemma charZero_of_starOrderedField (K : Type*) [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] : CharZero K := by
  have hpos : ∀ d : ℕ, 0 < d → (0 : K) < d := by
    intro d hd; induction d with
    | zero => omega
    | succ d ih =>
      rcases d.eq_zero_or_pos with rfl | hd'
      · simp
      · rw [Nat.cast_succ]; exact add_pos (ih hd') zero_lt_one
  refine ⟨fun a b hab ↦ ?_⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hp := hpos (b - a) (Nat.sub_pos_of_lt hlt)
    rw [Nat.cast_sub hlt.le, hab, sub_self] at hp; exact (lt_irrefl (0 : K) hp).elim
  · rfl
  · have hp := hpos (a - b) (Nat.sub_pos_of_lt hgt)
    rw [Nat.cast_sub hgt.le, hab, sub_self] at hp; exact (lt_irrefl (0 : K) hp).elim

/-- Explicit Moore–Penrose pseudoinverse formula `(subspaceInclusionMatrix K F V r c).pinv =
subspaceInclusionCandidate K F V r c` over any star-ordered field with trivial star involution. -/
theorem pinv_subspaceInclusionMatrix {K F V : Type*} [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] [TrivialStar K] [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r c : ℕ} (hrc : r ≤ c) :
    (subspaceInclusionMatrix K F V r c).pinv = subspaceInclusionCandidate K F V r c := by
  have : CharZero K := charZero_of_starOrderedField K
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_subspaceInclusionMatrix hrc)

/-- Real specialization `(subspaceInclusionMatrix ℝ F V r c).pinv =
subspaceInclusionCandidate ℝ F V r c` for `r ≤ c`. -/
theorem pinv_subspaceInclusionMatrix_real {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r c : ℕ} (hrc : r ≤ c) :
    (subspaceInclusionMatrix ℝ F V r c).pinv = subspaceInclusionCandidate ℝ F V r c :=
  pinv_subspaceInclusionMatrix hrc

/-- `Fin n → F` specialization `(subspaceInclusionMatrixFin K F n r c).pinv =
subspaceInclusionCandidateFin K F n r c` for `r ≤ c`. -/
theorem pinv_subspaceInclusionMatrixFin {K F : Type*} [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] [TrivialStar K] [DivisionRing F] [Fintype F] {n r c : ℕ} (hrc : r ≤ c) :
    (subspaceInclusionMatrixFin K F n r c).pinv = subspaceInclusionCandidateFin K F n r c := by
  rw [subspaceInclusionMatrixFin_def, subspaceInclusionCandidateFin_def]
  exact pinv_subspaceInclusionMatrix hrc

/-- Concrete real `Fin n → F` Moore–Penrose pseudoinverse formula for `r ≤ c`. -/
theorem pinv_subspaceInclusionMatrixFin_real {F : Type*} [DivisionRing F] [Fintype F]
    {n r c : ℕ} (hrc : r ≤ c) :
    (subspaceInclusionMatrixFin ℝ F n r c).pinv = subspaceInclusionCandidateFin ℝ F n r c :=
  pinv_subspaceInclusionMatrixFin hrc

/-- `GaloisField p m` specialization `(subspaceInclusionMatrixGF K p m n r c).pinv =
subspaceInclusionCandidateGF K p m n r c` for `r ≤ c`. -/
theorem pinv_subspaceInclusionMatrixGF {K : Type*} [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] [TrivialStar K] {p : ℕ} [Fact p.Prime] {m n r c : ℕ}
    (hrc : r ≤ c) :
    (subspaceInclusionMatrixGF K p m n r c).pinv = subspaceInclusionCandidateGF K p m n r c := by
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  rw [subspaceInclusionMatrixGF_def]; exact pinv_subspaceInclusionMatrixFin hrc

/-- Concrete real `GaloisField p m` Moore–Penrose pseudoinverse formula for `r ≤ c`. -/
theorem pinv_subspaceInclusionMatrixGF_real {p : ℕ} [Fact p.Prime] {m n r c : ℕ}
    (hrc : r ≤ c) :
    (subspaceInclusionMatrixGF ℝ p m n r c).pinv = subspaceInclusionCandidateGF ℝ p m n r c :=
  pinv_subspaceInclusionMatrixGF hrc

end MoorePenrose

/-! ### 2. Prime-Characteristic Criterion, $q$-Integer Bound, and Counterexample -/

section PrimeCharacteristic

private lemma choose_two_mono {a b : ℕ} (hab : a ≤ b) : a.choose 2 ≤ b.choose 2 := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt)
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      exact Nat.le_trans h1 (Nat.le_add_left _ _)

private noncomputable def subspaceInclusionIntScaled (F V : Type*) [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] (r c : ℕ) :
    Matrix (Grassmann.Slice F V c) (Grassmann.Slice F V r) ℤ :=
  Matrix.of fun C R ↦
    let q := Fintype.card F
    let N := max (Module.finrank F V) (r + c)
    let i := Module.finrank F ↥(R.1 ⊓ C.1)
    let E := (c - r) * r + r.choose 2
    let ei := (c - r) * (r - i) + (r - i).choose 2
    let num : ℕ := if r = i then 1 else qBinom q (c - 1 - i) (r - i)
    let cofac : ℕ := (∏ j ∈ (range (r + 1)).erase (r - i), qBinom q (N - c) j) * q ^ (E - ei)
    (-1 : ℤ) ^ (r - i) * (num : ℤ) * (cofac : ℤ)

private lemma subspaceDenom_pos (F V : Type*) [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] (r c : ℕ) :
    let q := Fintype.card F
    let N := max (Module.finrank F V) (r + c)
    0 < qBinom q (N - r) (c - r) * (∏ j ∈ range (r + 1), qBinom q (N - c) j) *
      q ^ ((c - r) * r + r.choose 2) := by
  dsimp only
  refine Nat.mul_pos (Nat.mul_pos (Nat.qBinom_pos _ (by omega)) (Finset.prod_pos fun j hj ↦ ?_))
    (Nat.pow_pos Fintype.card_pos)
  have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
  exact Nat.qBinom_pos _ (by omega)

private lemma map_intCast_mul {K l m n : Type*} [Field K] [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    (A * B).map (Int.cast : ℤ → K) = A.map (Int.cast : ℤ → K) * B.map (Int.cast : ℤ → K) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_intCast_smul {K l m : Type*} [Field K] (d : ℕ) (A : Matrix l m ℤ) :
    (((d : ℤ) • A).map (Int.cast : ℤ → K)) = (d : K) • A.map (Int.cast : ℤ → K) := by
  ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]

private lemma smul_subspaceInclusionCandidate_eq_map_intScaled {K F V : Type*} [Field K]
    [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {r c : ℕ} (hrc : r ≤ c)
    (hD : ((let q := Fintype.card F
      let N := max (Module.finrank F V) (r + c)
      qBinom q (N - r) (c - r) * (∏ j ∈ range (r + 1), qBinom q (N - c) j) *
        q ^ ((c - r) * r + r.choose 2) : ℕ) : K) ≠ 0) :
    let q := Fintype.card F
    let N := max (Module.finrank F V) (r + c)
    let D : ℕ := qBinom q (N - r) (c - r) * (∏ j ∈ range (r + 1), qBinom q (N - c) j) *
      q ^ ((c - r) * r + r.choose 2)
    (D : K) • subspaceInclusionCandidate K F V r c =
      (subspaceInclusionIntScaled F V r c).map (Int.cast : ℤ → K) := by
  dsimp only
  set q := Fintype.card F
  set N := max (Module.finrank F V) (r + c)
  set E := (c - r) * r + r.choose 2
  ext C R
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, subspaceInclusionCandidate_apply]
  dsimp only [subspaceInclusionIntScaled]; rw [Matrix.of_apply]
  set i := Module.finrank F ↥(R.1 ⊓ C.1)
  have hir : i ≤ r := (Submodule.finrank_mono inf_le_left).trans_eq R.2
  set ei := (c - r) * (r - i) + (r - i).choose 2
  have heiE : ei ≤ E :=
    Nat.add_le_add (Nat.mul_le_mul_left (c - r) (Nat.sub_le r i)) (choose_two_mono (Nat.sub_le r i))
  have hprod : ∏ j ∈ range (r + 1), qBinom q (N - c) j =
      qBinom q (N - c) (r - i) * ∏ j ∈ (range (r + 1)).erase (r - i), qBinom q (N - c) j :=
    (Finset.mul_prod_erase (range (r + 1)) (fun j ↦ qBinom q (N - c) j)
      (mem_range.mpr (by omega))).symm
  have hpow : q ^ E = q ^ ei * q ^ (E - ei) := by rw [← pow_add, Nat.add_sub_of_le heiE]
  have hD_fact : ((qBinom q (N - r) (c - r) * (∏ j ∈ range (r + 1), qBinom q (N - c) j) *
      q ^ E : ℕ) : K) =
      (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
        ((q : K) ^ ei) *
        (((∏ j ∈ (range (r + 1)).erase (r - i), qBinom q (N - c) j) * q ^ (E - ei) : ℕ) : K) := by
    rw [hprod, hpow]; push_cast; ring
  have hden_ne : (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
      ((q : K) ^ ei) ≠ 0 :=
    fun hzero ↦ hD (by dsimp only at hD_fact ⊢; rw [hD_fact, hzero, zero_mul])
  rw [intQBinom_sub_one_eq_natCast q hrc hir]
  set num : ℕ := if r = i then 1 else qBinom q (c - 1 - i) (r - i)
  set cofac : ℕ := (∏ j ∈ (range (r + 1)).erase (r - i), qBinom q (N - c) j) * q ^ (E - ei)
  change ((qBinom q (N - r) (c - r) * (∏ j ∈ range (r + 1), qBinom q (N - c) j) *
      q ^ E : ℕ) : K) *
      ((-1 : K) ^ (r - i) * (num : K) /
        (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
        (1 / (q : K) ^ ei)) =
    (((-1 : ℤ) ^ (r - i) * (num : ℤ) * (cofac : ℤ) : ℤ) : K)
  rw [hD_fact]; push_cast
  calc (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
          (q : K) ^ ei * (cofac : K) *
          ((-1 : K) ^ (r - i) * (num : K) /
            (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
            (1 / (q : K) ^ ei))
      = ((((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)) *
          ((-1 : K) ^ (r - i) * (num : K) /
            (((qBinom q (N - r) (c - r) : ℕ) : K) * ((qBinom q (N - c) (r - i) : ℕ) : K)))) *
          ((q : K) ^ ei * (1 / (q : K) ^ ei)) * (cofac : K) := by ring
    _ = (-1 : K) ^ (r - i) * (num : K) * (cofac : K) := by
          rw [mul_div_cancel₀ _ (left_ne_zero_of_mul hden_ne), one_div,
            mul_inv_cancel₀ (right_ne_zero_of_mul hden_ne), mul_one]

private lemma subspaceInclusionIntScaled_identities {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r c : ℕ} (hrc : r ≤ c) :
    let q := Fintype.card F
    let N := max (Module.finrank F V) (r + c)
    let D : ℤ := (qBinom q (N - r) (c - r) * (∏ j ∈ range (r + 1), qBinom q (N - c) j) *
      q ^ ((c - r) * r + r.choose 2) : ℕ)
    let M := subspaceInclusionMatrix ℤ F V r c
    let Z := subspaceInclusionIntScaled F V r c
    M * Z * M = D • M ∧ Z * M * Z = D • Z := by
  dsimp only
  set Dnat : ℕ := qBinom (Fintype.card F) (max (Module.finrank F V) (r + c) - r) (c - r) *
    (∏ j ∈ range (r + 1), qBinom (Fintype.card F) (max (Module.finrank F V) (r + c) - c) j) *
    Fintype.card F ^ ((c - r) * r + r.choose 2)
  have hDq : (Dnat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (subspaceDenom_pos F V r c).ne'
  have hMP := isMoorePenroseInverse_subspaceInclusionMatrix (K := ℚ) (F := F) (V := V) hrc
  rw [Matrix.isMoorePenroseInverse_iff] at hMP
  have hZ := smul_subspaceInclusionCandidate_eq_map_intScaled (K := ℚ) (F := F) (V := V) hrc hDq
  dsimp only at hZ
  have hM : (subspaceInclusionMatrix ℤ F V r c).map (Int.cast : ℤ → ℚ) =
      subspaceInclusionMatrix ℚ F V r c :=
    map_subspaceInclusionMatrix (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one r c
  refine ⟨?_, ?_⟩
  · have hq_eq : ((subspaceInclusionMatrix ℤ F V r c * subspaceInclusionIntScaled F V r c *
        subspaceInclusionMatrix ℤ F V r c).map (Int.cast : ℤ → ℚ)) =
        (((Dnat : ℤ) • subspaceInclusionMatrix ℤ F V r c).map (Int.cast : ℤ → ℚ)) := by
      rw [map_intCast_mul (K := ℚ), map_intCast_mul (K := ℚ), map_intCast_smul (K := ℚ),
        hM, ← hZ, Matrix.mul_smul, Matrix.smul_mul, hMP.1]
    ext A B; exact Int.cast_injective (by simpa only [Matrix.map_apply] using congr_fun₂ hq_eq A B)
  · have hq_eq : ((subspaceInclusionIntScaled F V r c * subspaceInclusionMatrix ℤ F V r c *
        subspaceInclusionIntScaled F V r c).map (Int.cast : ℤ → ℚ)) =
        (((Dnat : ℤ) • subspaceInclusionIntScaled F V r c).map (Int.cast : ℤ → ℚ)) := by
      rw [map_intCast_mul (K := ℚ), map_intCast_mul (K := ℚ), map_intCast_smul (K := ℚ),
        hM, ← hZ, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hMP.2.1]
    ext C R; exact Int.cast_injective (by simpa only [Matrix.map_apply] using congr_fun₂ hq_eq C R)

/-- Over a field `K` of characteristic `p`, if `r ≤ c` and `p` does not divide
`qBinom q (N - r) (c - r) * (∏ j ∈ range (r + 1), qBinom q (N - c) j) * q` where
`q = Fintype.card F` and `N = max (Module.finrank F V) (r + c)`, then
`M = subspaceInclusionMatrix K F V r c` and `Mstar = subspaceInclusionCandidate K F V r c` satisfy
all four Moore–Penrose equations. -/
theorem subspaceInclusionCandidate_moorePenrose_of_charP {K F V : Type*} [Field K] {p : ℕ}
    [CharP K p] [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {r c : ℕ} (hrc : r ≤ c)
    (hp : ¬ (p ∣ qBinom (Fintype.card F) (max (Module.finrank F V) (r + c) - r) (c - r) *
      (∏ j ∈ range (r + 1),
        qBinom (Fintype.card F) (max (Module.finrank F V) (r + c) - c) j) *
      Fintype.card F)) :
    let M := subspaceInclusionMatrix K F V r c
    let Mstar := subspaceInclusionCandidate K F V r c
    M * Mstar * M = M ∧ Mstar * M * Mstar = Mstar ∧
      (M * Mstar).transpose = M * Mstar ∧ (Mstar * M).transpose = Mstar * M := by
  dsimp only
  set q := Fintype.card F
  set N := max (Module.finrank F V) (r + c)
  set A : ℕ := qBinom q (N - r) (c - r) * ∏ j ∈ range (r + 1), qBinom q (N - c) j
  set D : ℕ := A * q ^ ((c - r) * r + r.choose 2)
  have hAqK : ((A * q : ℕ) : K) ≠ 0 := fun h0 ↦ hp ((CharP.cast_eq_zero_iff K p (A * q)).mp h0)
  rw [Nat.cast_mul] at hAqK
  have hDK : (D : K) ≠ 0 := by
    dsimp only [D]; rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_ne_zero (left_ne_zero_of_mul hAqK) (pow_ne_zero _ (right_ne_zero_of_mul hAqK))
  have hZ := smul_subspaceInclusionCandidate_eq_map_intScaled (K := K) (F := F) (V := V) hrc hDK
  dsimp only at hZ
  obtain ⟨hInt1, hInt2⟩ := subspaceInclusionIntScaled_identities (F := F) (V := V) hrc
  change subspaceInclusionMatrix ℤ F V r c * subspaceInclusionIntScaled F V r c *
      subspaceInclusionMatrix ℤ F V r c = (D : ℤ) • subspaceInclusionMatrix ℤ F V r c at hInt1
  change subspaceInclusionIntScaled F V r c * subspaceInclusionMatrix ℤ F V r c *
      subspaceInclusionIntScaled F V r c = (D : ℤ) • subspaceInclusionIntScaled F V r c at hInt2
  have hM : (subspaceInclusionMatrix ℤ F V r c).map (Int.cast : ℤ → K) =
      subspaceInclusionMatrix K F V r c :=
    map_subspaceInclusionMatrix (Int.cast : ℤ → K) Int.cast_zero Int.cast_one r c
  refine ⟨?_, ?_, isSymm_subspaceInclusionMatrix_mul_subspaceInclusionCandidate K F V r c,
    isSymm_subspaceInclusionCandidate_mul_subspaceInclusionMatrix K F V r c⟩
  · have h1 := congrArg (fun X ↦ X.map (Int.cast : ℤ → K)) hInt1
    rw [map_intCast_mul (K := K), map_intCast_mul (K := K), map_intCast_smul (K := K),
      hM, ← hZ, Matrix.mul_smul, Matrix.smul_mul] at h1
    exact (smul_right_inj hDK).mp h1
  · have h2 := congrArg (fun X ↦ X.map (Int.cast : ℤ → K)) hInt2
    rw [map_intCast_mul (K := K), map_intCast_mul (K := K), map_intCast_smul (K := K),
      hM, ← hZ, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul] at h2
    exact (smul_right_inj (mul_ne_zero hDK hDK)).mp h2

/-- `IsMoorePenroseInverse` formulation over a field of characteristic `p` with trivial star
involution when `p` does not divide
`qBinom q (N - r) (c - r) * (∏ j ∈ range (r + 1), qBinom q (N - c) j) * q`. -/
theorem isMoorePenroseInverse_subspaceInclusionMatrix_of_charP {K F V : Type*} [Field K] {p : ℕ}
    [CharP K p] [StarRing K] [TrivialStar K] [DivisionRing F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {r c : ℕ} (hrc : r ≤ c)
    (hp : ¬ (p ∣ qBinom (Fintype.card F) (max (Module.finrank F V) (r + c) - r) (c - r) *
      (∏ j ∈ range (r + 1),
        qBinom (Fintype.card F) (max (Module.finrank F V) (r + c) - c) j) *
      Fintype.card F)) :
    Matrix.IsMoorePenroseInverse (subspaceInclusionMatrix K F V r c)
      (subspaceInclusionCandidate K F V r c) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    subspaceInclusionCandidate_moorePenrose_of_charP (K := K) (F := F) (V := V) hrc hp
  exact Matrix.isMoorePenroseInverse_iff.mpr
    ⟨h1, h2, Matrix.isHermitian_iff_isSymm.mpr h3, Matrix.isHermitian_iff_isSymm.mpr h4⟩

private lemma exists_dvd_of_prime_dvd_prod {p : ℕ} (hp : Nat.Prime p) {s : Finset ℕ} {f : ℕ → ℕ}
    (h : p ∣ ∏ j ∈ s, f j) : ∃ j ∈ s, p ∣ f j := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Nat.Prime.not_dvd_one hp h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with hpa | hps
    · exact ⟨a, mem_insert_self a s, hpa⟩
    · obtain ⟨j, hjs, hpj⟩ := ih hps; exact ⟨j, mem_insert_of_mem hjs, hpj⟩

private lemma qAnalogue_qBinom_eq {q n k : ℕ} : QAnalogue.qBinom q n k = qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [QAnalogue.qBinom_succ_succ, qBinom_succ_succ, ih, ih]

private lemma qBinom_one_right_mono {q a₁ a₂ : ℕ} (h : a₁ ≤ a₂) :
    qBinom q a₁ 1 ≤ qBinom q a₂ 1 := by
  rw [qBinom_one_right, qBinom_one_right]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma prime_not_dvd_qFactorial_of_qBinom_lt {p q a : ℕ} (hp : Nat.Prime p)
    (ha : qBinom q a 1 < p) : ¬ (p ∣ QAnalogue.qFactorial q a) := by
  induction a with
  | zero => exact Nat.Prime.not_dvd_one hp
  | succ a ih =>
    rw [QAnalogue.qFactorial_succ]
    have hqInt_eq : QAnalogue.qInt q (a + 1) = qBinom q (a + 1) 1 := by
      rw [QAnalogue.qInt_def, qBinom_one_right]
    have hqInt_pos : 0 < QAnalogue.qInt q (a + 1) :=
      hqInt_eq ▸ Nat.qBinom_pos q (Nat.succ_pos a)
    intro hdvd
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h2
    · exact ih (lt_of_le_of_lt (qBinom_one_right_mono (Nat.le_succ a)) ha) h1
    · have hp_le : p ≤ qBinom q (a + 1) 1 := hqInt_eq ▸ Nat.le_of_dvd hqInt_pos h2
      omega

/-- Repaired $q$-integer prime-characteristic sufficient condition: if `p` is prime, `r ≤ c`,
`p` does not divide `q = Fintype.card F`, and `qBinom q (max (Module.finrank F V - r) c) 1 < p`,
then `subspaceInclusionCandidate K F V r c` satisfies all four Moore–Penrose equations for
`subspaceInclusionMatrix K F V r c`. -/
theorem subspaceInclusionCandidate_moorePenrose_of_qInt_max_lt_charP {K F V : Type*} [Field K]
    {p : ℕ} [CharP K p] [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r c : ℕ} (hp_prime : Nat.Prime p) (hrc : r ≤ c)
    (hpq : ¬ (p ∣ Fintype.card F))
    (hp_gt : qBinom (Fintype.card F) (max (Module.finrank F V - r) c) 1 < p) :
    let M := subspaceInclusionMatrix K F V r c
    let Mstar := subspaceInclusionCandidate K F V r c
    M * Mstar * M = M ∧ Mstar * M * Mstar = Mstar ∧
      (M * Mstar).transpose = M * Mstar ∧ (Mstar * M).transpose = Mstar * M := by
  set q := Fintype.card F
  have hnot_dvd_qBinom : ∀ {a b : ℕ}, b ≤ a → a ≤ max (Module.finrank F V - r) c →
      ¬ (p ∣ qBinom q a b) := by
    intro a b hba ha_le hdvd
    have hfac : qBinom q a b ∣ QAnalogue.qFactorial q a :=
      ⟨QAnalogue.qFactorial q b * QAnalogue.qFactorial q (a - b), by
        rw [← mul_assoc, ← qAnalogue_qBinom_eq,
          QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hba]⟩
    exact prime_not_dvd_qFactorial_of_qBinom_lt hp_prime
      (lt_of_le_of_lt (qBinom_one_right_mono ha_le) hp_gt) (dvd_trans hdvd hfac)
  refine subspaceInclusionCandidate_moorePenrose_of_charP hrc fun hdvd ↦ ?_
  rcases (Nat.Prime.dvd_mul hp_prime).mp hdvd with hdvdA | hdvdq
  · rcases (Nat.Prime.dvd_mul hp_prime).mp hdvdA with hdvd1 | hdvd2
    · exact hnot_dvd_qBinom (by omega) (by omega) hdvd1
    · obtain ⟨j, hj, hdvdj⟩ := exists_dvd_of_prime_dvd_prod hp_prime hdvd2
      have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
      exact hnot_dvd_qBinom (by omega) (by omega) hdvdj
  · exact hpq hdvdq

/-- Concrete counterexample on `F = ZMod 2`, `V = Fin 3 → ZMod 2` (`q = 2, n = 3, r = 1, c = 2`)
and prime `p = 3` (`K = ZMod 3`): although `p = 3 > 2 = max (n - r) c` and `¬ (3 ∣ 2)`, the prime
`3` divides `qBinom 2 (max 3 (1 + 2) - 1) (2 - 1) = 3`, so `Mstar = 0` and `M * M* * M ≠ M`. -/
theorem counterexample_line214_charP_bound :
    let M := subspaceInclusionMatrix (ZMod 3) (ZMod 2) (Fin 3 → ZMod 2) 1 2
    let Mstar := subspaceInclusionCandidate (ZMod 3) (ZMod 2) (Fin 3 → ZMod 2) 1 2
    Nat.Prime 3 ∧ max (3 - 1) 2 < 3 ∧ ¬ (3 ∣ 2) ∧
      (3 ∣ qBinom 2 (max 3 (1 + 2) - 1) (2 - 1) *
        (∏ j ∈ range (1 + 1), qBinom 2 (max 3 (1 + 2) - 2) j) * 2) ∧
      Mstar = 0 ∧ M * Mstar * M ≠ M := by
  intro M Mstar
  have hMstar0 : Mstar = 0 := by
    ext C R
    change subspaceInclusionCandidate (ZMod 3) (ZMod 2) (Fin 3 → ZMod 2) 1 2 C R = 0
    rw [subspaceInclusionCandidate_apply]; dsimp only
    have hq21 : qBinom (2 : ℕ) (max 3 (1 + 2) - 1) (2 - 1) = 3 := by decide
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [Module.finrank_fin_fun (ZMod 2), ZMod.card 2, hq21, h3, zero_mul, div_zero, zero_mul]
  have hM_ne : M ≠ 0 := by
    let R₀ : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 1 :=
      ⟨Pi.spanSubset (ZMod 2) (({0} : Finset (Fin 3)) : Set (Fin 3)),
        by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩
    let C₀₁ : Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 2 :=
      ⟨Pi.spanSubset (ZMod 2) (({0, 1} : Finset (Fin 3)) : Set (Fin 3)),
        by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩
    have hle : R₀.1 ≤ C₀₁.1 := fun v hv ↦ by
      rw [Pi.mem_spanSubset_iff] at hv ⊢
      exact fun idx hidx ↦ hv idx fun h0 ↦ hidx (by simp_all)
    intro h0
    have hentry : M R₀ C₀₁ = 0 := by rw [h0]; rfl
    have hentry1 : M R₀ C₀₁ = 1 := subspaceInclusionMatrix_apply_of_le hle
    exact one_ne_zero (hentry1.symm.trans hentry)
  refine ⟨by decide, by decide, by decide, by decide, hMstar0, ?_⟩
  rw [hMstar0, Matrix.mul_zero, Matrix.zero_mul]; exact hM_ne.symm

end PrimeCharacteristic

/-! ### 3. Intended-Domain Concrete Non-Vacuity Benchmarks -/

section Benchmarks

private lemma natCast_qBinom_eq {R : Type*} [Semiring R] (q n k : ℕ) :
    ((qBinom q n k : ℕ) : R) = qBinom (q : R) n k :=
  RingHom.map_qBinom (Nat.castRingHom R) q n k

private lemma spanSubset_inf_spanSubset {R η : Type*} [Semiring R] [Finite η] [DecidableEq η]
    (s t : Finset η) :
    Pi.spanSubset R (s : Set η) ⊓ Pi.spanSubset R (t : Set η) =
      Pi.spanSubset R ((s ∩ t : Finset η) : Set η) := by
  ext v
  simp only [Submodule.mem_inf, Finset.coe_inter, Set.mem_inter_iff, Pi.mem_spanSubset_iff]
  exact ⟨fun ⟨hs, ht⟩ i hi ↦ by
      by_cases his : i ∈ (s : Set η)
      · exact ht i fun hit ↦ hi ⟨his, hit⟩
      · exact hs i his,
    fun h ↦ ⟨fun i his ↦ h i fun ⟨h1, _⟩ ↦ his h1, fun i hit ↦ h i fun ⟨_, h2⟩ ↦ hit h2⟩⟩

private lemma finrank_spanSubset_inf {F : Type*} [DivisionRing F] {n : ℕ} (s t : Finset (Fin n)) :
    Module.finrank F ↥(Pi.spanSubset F (s : Set (Fin n)) ⊓ Pi.spanSubset F (t : Set (Fin n))) =
      #(s ∩ t) := by
  rw [spanSubset_inf_spanSubset, Pi.dim_spanSubset, Set.ncard_coe_finset]

/-- Concrete full-row-rank rectangular witness on `Fin 4 → ZMod 2` (`r = 1, c = 2`, `15 × 35`,
`n = 4 > 3 = r + c`): `M * M* = 1`, `M* * M ≠ 1`, `M.pinv = M*`, and explicit entries `1 / 7` and
`-1 / 42`. -/
theorem subspaceInclusion_witness_zmod_two_four_one_two :
    Fintype.card (Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 1) = 15 ∧
      Fintype.card (Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 2) = 35 ∧
      subspaceInclusionMatrixFin ℝ (ZMod 2) 4 1 2 *
        subspaceInclusionCandidateFin ℝ (ZMod 2) 4 1 2 = 1 ∧
      subspaceInclusionCandidateFin ℝ (ZMod 2) 4 1 2 *
        subspaceInclusionMatrixFin ℝ (ZMod 2) 4 1 2 ≠ 1 ∧
      (subspaceInclusionMatrixFin ℝ (ZMod 2) 4 1 2).pinv =
        subspaceInclusionCandidateFin ℝ (ZMod 2) 4 1 2 ∧
      subspaceInclusionCandidateFin ℝ (ZMod 2) 4 1 2
        ⟨Pi.spanSubset (ZMod 2) (({0, 1} : Finset (Fin 4)) : Set (Fin 4)),
          by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩
        ⟨Pi.spanSubset (ZMod 2) (({0} : Finset (Fin 4)) : Set (Fin 4)),
          by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩ = 1 / 7 ∧
      subspaceInclusionCandidateFin ℝ (ZMod 2) 4 1 2
        ⟨Pi.spanSubset (ZMod 2) (({2, 3} : Finset (Fin 4)) : Set (Fin 4)),
          by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩
        ⟨Pi.spanSubset (ZMod 2) (({0} : Finset (Fin 4)) : Set (Fin 4)),
          by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩ = -1 / 42 := by
  have hc1 : Fintype.card (Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 1) = 15 := by
    rw [Grassmann.card_slice, Nat.card_zmod, Module.finrank_fin_fun]; decide
  have hc2 : Fintype.card (Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 2) = 35 := by
    rw [Grassmann.card_slice, Nat.card_zmod, Module.finrank_fin_fun]; decide
  have hq31 : qBinom (2 : ℕ) 3 1 = 7 := qBinom_two_three_one
  have hq21 : qBinom (2 : ℕ) 2 1 = 3 := by decide
  have hq11 : qBinom (2 : ℕ) 1 1 = 1 := qBinom_self 2 1
  refine ⟨hc1, hc2, subspaceInclusionMatrixFin_mul_subspaceInclusionCandidateFin_eq_one
    (by decide) (by decide), ?_, pinv_subspaceInclusionMatrixFin_real (by decide), ?_, ?_⟩
  · intro heq
    have hr1 : (subspaceInclusionCandidateFin ℝ (ZMod 2) 4 1 2 *
        subspaceInclusionMatrixFin ℝ (ZMod 2) 4 1 2).rank = 35 := by
      rw [heq, Matrix.rank_one, hc2]
    have hr2 : (subspaceInclusionCandidateFin ℝ (ZMod 2) 4 1 2 *
        subspaceInclusionMatrixFin ℝ (ZMod 2) 4 1 2).rank ≤ 15 :=
      (Matrix.rank_mul_le_right _ _).trans (hc1 ▸ Matrix.rank_le_card_height _)
    omega
  · rw [subspaceInclusionCandidateFin_apply]; dsimp only
    have hi : Module.finrank (ZMod 2)
        ↥(Pi.spanSubset (ZMod 2) (({0} : Finset (Fin 4)) : Set (Fin 4)) ⊓
          Pi.spanSubset (ZMod 2) (({0, 1} : Finset (Fin 4)) : Set (Fin 4))) = 1 := by
      rw [finrank_spanSubset_inf]; decide
    rw [ZMod.card 2, hi]; simp [hq31]
  · rw [subspaceInclusionCandidateFin_apply]; dsimp only
    have hi : Module.finrank (ZMod 2)
        ↥(Pi.spanSubset (ZMod 2) (({0} : Finset (Fin 4)) : Set (Fin 4)) ⊓
          Pi.spanSubset (ZMod 2) (({2, 3} : Finset (Fin 4)) : Set (Fin 4))) = 0 := by
      rw [finrank_spanSubset_inf]; decide
    rw [ZMod.card 2, hi, show ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by decide,
      show 1 - 0 = 1 from rfl, intQBinom_natCast_left, ← natCast_qBinom_eq, hq11,
      show max 4 (1 + 2) - 1 = 3 by decide, show max 4 (1 + 2) - 2 = 2 by decide, hq31, hq21,
      show 1 * 1 + Nat.choose 1 2 = 1 by decide]
    norm_num

/-- Concrete full-column-rank rectangular witness on `Fin 4 → ZMod 2` (`r = 2, c = 3`, `35 × 15`,
`n = 4 < 5 = r + c`, exercising `N = r + c = 5 > n`): `M* * M = 1`, `M * M* ≠ 1`, `M.pinv = M*`,
and explicit entry values `1 / 7` and `-1 / 42`. -/
theorem subspaceInclusion_witness_zmod_two_four_two_three :
    Fintype.card (Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 2) = 35 ∧
      Fintype.card (Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 3) = 15 ∧
      subspaceInclusionCandidateFin ℝ (ZMod 2) 4 2 3 *
        subspaceInclusionMatrixFin ℝ (ZMod 2) 4 2 3 = 1 ∧
      subspaceInclusionMatrixFin ℝ (ZMod 2) 4 2 3 *
        subspaceInclusionCandidateFin ℝ (ZMod 2) 4 2 3 ≠ 1 ∧
      (subspaceInclusionMatrixFin ℝ (ZMod 2) 4 2 3).pinv =
        subspaceInclusionCandidateFin ℝ (ZMod 2) 4 2 3 ∧
      subspaceInclusionCandidateFin ℝ (ZMod 2) 4 2 3
        ⟨Pi.spanSubset (ZMod 2) (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)),
          by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩
        ⟨Pi.spanSubset (ZMod 2) (({0, 1} : Finset (Fin 4)) : Set (Fin 4)),
          by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩ = 1 / 7 ∧
      subspaceInclusionCandidateFin ℝ (ZMod 2) 4 2 3
        ⟨Pi.spanSubset (ZMod 2) (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)),
          by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩
        ⟨Pi.spanSubset (ZMod 2) (({0, 3} : Finset (Fin 4)) : Set (Fin 4)),
          by rw [Pi.dim_spanSubset, Set.ncard_coe_finset]; decide⟩ = -1 / 42 := by
  have hc2 : Fintype.card (Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 2) = 35 := by
    rw [Grassmann.card_slice, Nat.card_zmod, Module.finrank_fin_fun]; decide
  have hc3 : Fintype.card (Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 3) = 15 := by
    rw [Grassmann.card_slice, Nat.card_zmod, Module.finrank_fin_fun]; decide
  have hq31 : qBinom (2 : ℕ) 3 1 = 7 := qBinom_two_three_one
  have hq21 : qBinom (2 : ℕ) 2 1 = 3 := by decide
  have hq11 : qBinom (2 : ℕ) 1 1 = 1 := qBinom_self 2 1
  refine ⟨hc2, hc3, subspaceInclusionCandidateFin_mul_subspaceInclusionMatrixFin_eq_one
    (by decide) (by decide), ?_, pinv_subspaceInclusionMatrixFin_real (by decide), ?_, ?_⟩
  · intro heq
    have hr1 : (subspaceInclusionMatrixFin ℝ (ZMod 2) 4 2 3 *
        subspaceInclusionCandidateFin ℝ (ZMod 2) 4 2 3).rank = 35 := by
      rw [heq, Matrix.rank_one, hc2]
    have hr2 : (subspaceInclusionMatrixFin ℝ (ZMod 2) 4 2 3 *
        subspaceInclusionCandidateFin ℝ (ZMod 2) 4 2 3).rank ≤ 15 :=
      (Matrix.rank_mul_le_left _ _).trans (hc3 ▸ Matrix.rank_le_card_width _)
    omega
  · rw [subspaceInclusionCandidateFin_apply]; dsimp only
    have hi : Module.finrank (ZMod 2)
        ↥(Pi.spanSubset (ZMod 2) (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ⊓
          Pi.spanSubset (ZMod 2) (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))) = 2 := by
      rw [finrank_spanSubset_inf]; decide
    rw [ZMod.card 2, hi]; simp [hq31]
  · rw [subspaceInclusionCandidateFin_apply]; dsimp only
    have hi : Module.finrank (ZMod 2)
        ↥(Pi.spanSubset (ZMod 2) (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) ⊓
          Pi.spanSubset (ZMod 2) (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))) = 1 := by
      rw [finrank_spanSubset_inf]; decide
    rw [ZMod.card 2, hi, show ((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by decide,
      show 2 - 1 = 1 from rfl, intQBinom_natCast_left, ← natCast_qBinom_eq, hq11,
      show max 4 (2 + 3) - 2 = 3 by decide, show max 4 (2 + 3) - 3 = 2 by decide, hq31, hq21,
      show 1 * 1 + Nat.choose 1 2 = 1 by decide]
    norm_num

/-- Concrete `r = c` boundary witness on `Fin 3 → ZMod 2` (`r = 2, c = 2`, dimensions `7 × 7`,
exercising `intQBinom 2 (-1) 0 = 1` on the diagonal): `M = 1`, `M* = 1`, and `M.pinv = 1`. -/
theorem subspaceInclusion_witness_zmod_two_three_two_two :
    Fintype.card (Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 2) = 7 ∧
      subspaceInclusionMatrixFin ℝ (ZMod 2) 3 2 2 = 1 ∧
      subspaceInclusionCandidateFin ℝ (ZMod 2) 3 2 2 = 1 ∧
      (subspaceInclusionMatrixFin ℝ (ZMod 2) 3 2 2).pinv = 1 := by
  have hc : Fintype.card (Grassmann.Slice (ZMod 2) (Fin 3 → ZMod 2) 2) = 7 := by
    rw [Grassmann.card_slice, Nat.card_zmod, Module.finrank_fin_fun]; decide
  have hM : subspaceInclusionMatrixFin ℝ (ZMod 2) 3 2 2 = 1 := by
    rw [subspaceInclusionMatrixFin_def]
    exact subspaceInclusionMatrix_self_eq_one ℝ (ZMod 2) (Fin 3 → ZMod 2) 2
  have hMstar : subspaceInclusionCandidateFin ℝ (ZMod 2) 3 2 2 = 1 := by
    rw [subspaceInclusionCandidateFin_def]
    exact subspaceInclusionCandidate_self_eq_one ℝ (ZMod 2) (Fin 3 → ZMod 2) 2
  refine ⟨hc, hM, hMstar, ?_⟩
  rw [pinv_subspaceInclusionMatrixFin_real le_rfl, hMstar]

end Benchmarks

end Papers.arxiv_2305_12929
