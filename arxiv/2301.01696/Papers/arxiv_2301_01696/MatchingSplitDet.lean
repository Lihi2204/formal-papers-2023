module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Complexity
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Characteristic-2 Determinants and Truncated Berkowitz Algorithm

This file provides the algebraic and concrete algorithmic engine for computing determinants of
matrices over `𝔽₂[t]` modulo `t^L`:

1. **Symmetric determinants in characteristic 2** (`det_eq_sum_involutions_char_two`,
   `prod_involution_eq_fixed_mul_pairs`): over any commutative ring of characteristic 2, the
   determinant of a symmetric matrix equals the sum over involutions `π` (`π * π = 1`) of
   `∏_{π i = i} M i i * ∏_{i < π i} (M i (π i))^2`.
2. **Samuelson–Berkowitz recurrence** (`det_block_one_add`, `adjugate_charmatrix_eq`,
   `charpoly_succ_coeff_char_two`, `charpoly_coeff_zero_char_two`): division-free recurrence for
   `M.charpoly` over any commutative ring of characteristic 2, with `M.det = M.charpoly.coeff 0`.
3. **Truncated Berkowitz determinant over `𝔽₂[t] / (t^L)`** (`berkowitzDet`,
   `berkowitzDet_getD_eq_det_coeff`): computes all coefficients `< L` of `M.det ∈ (ZMod 2)[t]`.
   Polynomial-time computability is proved in `MatchingSplitDetPoly.lean`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Polynomial Matrix

/-! ### 1. Symmetric Matrix Determinants over Characteristic-2 Rings -/

section SymmDetCharTwo

private theorem add_self_eq_zero_char_two {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    x + x = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc x + x = (2 : R) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private theorem neg_eq_self_char_two {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    -x = x := by
  have h := add_self_eq_zero_char_two x
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simpa [add_comm] using
    (eq_neg_of_add_eq_zero_left h).symm ▸ add_self_eq_zero_char_two (-x))

private theorem sum_involution_cancel_char_two {α R : Type*}
    [CommRing R] [CharP R 2] (s : Finset α) (ι : α → α) (f : α → R)
    (hmem : ∀ a ∈ s, ι a ∈ s) (hinv : ∀ a ∈ s, ι (ι a) = a)
    (hne : ∀ a ∈ s, ι a ≠ a) (hf : ∀ a ∈ s, f (ι a) = f a) :
    ∑ a ∈ s, f a = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hempty : s = ∅
    · subst hempty; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hia : ι a ∈ s := hmem a ha
      have hne_a : ι a ≠ a := hne a ha
      let s' := (s.erase a).erase (ι a)
      have hsub : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · have : a ∈ s' := heq.symm ▸ ha
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
      have hsum_split : ∑ x ∈ s, f x = f (ι a) + f a + ∑ x ∈ s', f x := by
        have h1 := Finset.add_sum_erase s f ha
        have hia' : ι a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hia⟩
        have h2 := Finset.add_sum_erase (s.erase a) f hia'
        rw [← h1, ← h2]
        ring
      rw [hsum_split, hf a ha, add_self_eq_zero_char_two, zero_add]
      refine ih s' hsub ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
        · intro heq; exact hx2.1 (by rw [← hinv x hx2.2, heq, hinv a ha])
        · intro heq; exact hx1.1 (by rw [← hinv x hx2.2, heq])
      · intro x hx; exact hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      · intro x hx; exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      · intro x hx; exact hf x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))

/-- Over a commutative ring of characteristic 2, the determinant of a symmetric matrix equals the
sum over involutions `π : Equiv.Perm (Fin m)` (`π * π = 1`) of `∏ i, M (π i) i`. -/
theorem det_eq_sum_involutions_char_two {R : Type*} [CommRing R] [CharP R 2] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (hM : M.IsSymm) :
    M.det = ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) => π * π = 1),
      ∏ i : Fin m, M (π i) i := by
  classical
  rw [Matrix.det_apply]
  have hsign : ∀ π : Equiv.Perm (Fin m),
      Equiv.Perm.sign π • (∏ i : Fin m, M (π i) i) = ∏ i : Fin m, M (π i) i := by
    intro π
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simp
    · simp only [Units.neg_smul, one_smul]
      exact neg_eq_self_char_two _
  simp_rw [hsign]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun π : Equiv.Perm (Fin m) => π * π = 1)]
  have hrest : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ¬(π * π = 1)),
      ∏ i : Fin m, M (π i) i = 0 := by
    refine sum_involution_cancel_char_two _ (fun π => π⁻¹) _ ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro hinv
      apply hπ
      have := congrArg (fun g => π * (g * π)) hinv
      simpa [mul_assoc] using this.symm
    · intro π _; exact inv_inv π
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      intro heq
      apply hπ
      calc π * π = π⁻¹ * π := by rw [heq]
        _ = 1 := inv_mul_cancel π
    · intro π _
      refine (Equiv.prod_comp π (fun i => M (π⁻¹ i) i)).symm.trans ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      change M (π.symm (π i)) (π i) = M (π i) i
      rw [Equiv.symm_apply_apply]
      exact (congrFun (congrFun hM i) (π i)).symm
  rw [hrest, add_zero]

/-- For an involution `π` (`π * π = 1`) and a symmetric matrix `M`, the permutation product
factors into fixed-point diagonal entries and squares of upper-triangular 2-cycle entries. -/
theorem prod_involution_eq_fixed_mul_pairs {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (hM : M.IsSymm)
    (π : Equiv.Perm (Fin m)) (hπ : π * π = 1) :
    (∏ i : Fin m, M (π i) i) =
      (∏ i ∈ Finset.univ.filter (fun i => π i = i), M i i) *
      (∏ i ∈ Finset.univ.filter (fun i => i < π i), M i (π i) ^ 2) := by
  classical
  have hinv : ∀ i, π (π i) = i := fun i => by
    have := Equiv.Perm.congr_fun hπ i
    simpa [Equiv.Perm.mul_apply] using this
  let sEq := Finset.univ.filter (fun i : Fin m => π i = i)
  let sLt := Finset.univ.filter (fun i : Fin m => i < π i)
  let sGt := Finset.univ.filter (fun i : Fin m => π i < i)
  have hpart : Finset.univ = sEq ∪ (sLt ∪ sGt) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, sEq, sLt,
      sGt]
    rcases lt_trichotomy i (π i) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint sEq (sLt ∪ sGt) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sEq] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sLt, sGt] at h2
    rw [hi] at h2; exact h2.elim (lt_irrefl i) (lt_irrefl i)
  have hd2 : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sLt, sGt] at h1 h2
    exact lt_asymm h1 h2
  conv_lhs => rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2]
  have hfix : ∏ i ∈ sEq, M (π i) i = ∏ i ∈ sEq, M i i :=
    Finset.prod_congr rfl fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]
  have hgt : ∏ i ∈ sGt, M (π i) i = ∏ i ∈ sLt, M i (π i) := by
    refine Finset.prod_bij (fun i _ => π i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sGt, sLt] at hi ⊢
      rwa [hinv i]
    · intro a _ b _ h; exact π.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sLt] at hj
      exact ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hinv j]⟩, hinv j⟩
    · intro i _; rw [hinv i]
  have hlt : ∏ i ∈ sLt, M (π i) i = ∏ i ∈ sLt, M i (π i) :=
    Finset.prod_congr rfl fun i _ => congrFun (congrFun hM i) (π i)
  rw [hfix, hgt, hlt, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (sq (M i (π i))).symm

end SymmDetCharTwo

/-! ### 2. Samuelson–Berkowitz Identity over Commutative Rings -/

section BerkowitzAlgebra

/-- Expansion of an `(n + 1) × (n + 1)` determinant along row 0 and column 0 in terms of the
adjugate of the trailing `n × n` block. -/
theorem det_block_one_add {S : Type*} [CommRing S] {n : ℕ}
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) S) :
    N.det = N 0 0 * (N.submatrix Fin.succ Fin.succ).det -
      ∑ j : Fin n, ∑ i : Fin n,
        N 0 j.succ * (N.submatrix Fin.succ Fin.succ).adjugate j i * N i.succ 0 := by
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hminor :
        (N.submatrix Fin.succ j.succ.succAbove).det =
        ∑ i : Fin (m + 1), (-1 : S) ^ (i : ℕ) * N i.succ 0 *
          ((N.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det := by
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcol : N.submatrix Fin.succ j.succ.succAbove i 0 = N i.succ 0 := by
        simp [Matrix.submatrix_apply]
      have hsub : (N.submatrix Fin.succ j.succ.succAbove).submatrix i.succAbove Fin.succ =
          (N.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove := by
        ext r c
        simp only [Matrix.submatrix_apply]
        congr 1
        apply Fin.ext
        unfold Fin.succAbove
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> simp <;> omega
      rw [hcol, hsub]
    rw [hminor, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hpow :
        (-1 : S) ^ (j.succ : ℕ) * (-1 : S) ^ (i : ℕ) = -((-1 : S) ^ ((i : ℕ) + (j : ℕ))) := by
      rw [Fin.val_succ, pow_succ, pow_add]
      ring
    calc (-1 : S) ^ (j.succ : ℕ) * N 0 j.succ *
          ((-1 : S) ^ (i : ℕ) * N i.succ 0 *
            ((N.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det)
        = ((-1 : S) ^ (j.succ : ℕ) * (-1 : S) ^ (i : ℕ)) *
            (N 0 j.succ * ((N.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det *
              N i.succ 0) := by ring
      _ = -((-1 : S) ^ ((i : ℕ) + (j : ℕ))) *
            (N 0 j.succ * ((N.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det *
              N i.succ 0) := by rw [hpow]
      _ = -(N 0 j.succ *
            ((-1 : S) ^ ((i : ℕ) + (j : ℕ)) *
              ((N.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).det) *
            N i.succ 0) := by ring

/-- **Faddeev–Cayley–Hamilton Adjugate Formula**: for any `n × n` matrix `A` over a commutative
ring `R`, `adjugate (X • I - A)` equals `∑_{j=1}^n p_j ∑_{k=0}^{j-1} X^{j-1-k} A^k`. -/
theorem adjugate_charmatrix_eq {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (charmatrix A).adjugate =
      ∑ j ∈ Finset.Icc 1 n,
        C (A.charpoly.coeff j) •
          ∑ k ∈ Finset.range j,
            (X : R[X]) ^ (j - 1 - k) • (A ^ k).map C := by
  let B : Matrix (Fin n) (Fin n) R[X] :=
    ∑ j ∈ Finset.Icc 1 n,
      C (A.charpoly.coeff j) •
        ∑ k ∈ Finset.range j,
          (X : R[X]) ^ (j - 1 - k) • (A ^ k).map C
  have htel : ∀ j : ℕ, 1 ≤ j →
      charmatrix A * (∑ k ∈ Finset.range j, (X : R[X]) ^ (j - 1 - k) • (A ^ k).map C) =
        (X : R[X]) ^ j • (1 : Matrix (Fin n) (Fin n) R[X]) - (A ^ j).map C := by
    intro j hj
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range j,
        charmatrix A * ((X : R[X]) ^ (j - 1 - k) • (A ^ k).map C) =
          (X : R[X]) ^ (j - k) • (A ^ k).map C -
          (X : R[X]) ^ (j - 1 - k) • (A ^ (k + 1)).map C := by
      intro k hk
      have hkj : k < j := Finset.mem_range.mp hk
      have hexp : j - k = (j - 1 - k) + 1 := by omega
      rw [Matrix.mul_smul, charmatrix, Matrix.sub_mul, Matrix.scalar_apply]
      have hmulA : C.mapMatrix A * (A ^ k).map C = (A ^ (k + 1)).map C := by
        rw [RingHom.mapMatrix_apply, pow_succ', ← Matrix.map_mul]
      rw [hmulA]
      refine Matrix.ext fun r c => ?_
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.map_apply,
        smul_eq_mul, hexp, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hts := Finset.sum_range_sub' (fun k => (X : R[X]) ^ (j - k) • (A ^ k).map C) j
    have hts' :
        ∑ k ∈ Finset.range j,
          ((X : R[X]) ^ (j - k) • (A ^ k).map C -
            (X : R[X]) ^ (j - 1 - k) • (A ^ (k + 1)).map C) =
        (X : R[X]) ^ (j - 0) • (A ^ 0).map C - (X : R[X]) ^ (j - j) • (A ^ j).map C := by
      rw [← hts]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : j - (k + 1) = j - 1 - k := by omega
      rw [hsub]
    rw [hts', Nat.sub_zero, pow_zero, Nat.sub_self, pow_zero, one_smul]
    have hmap1 : (1 : Matrix (Fin n) (Fin n) R).map C = (1 : Matrix (Fin n) (Fin n) R[X]) := by
      refine Matrix.ext fun r c => ?_
      by_cases h : r = c <;> simp [h, Matrix.one_apply]
    rw [hmap1]
  have hmul : charmatrix A * B = A.charpoly • (1 : Matrix (Fin n) (Fin n) R[X]) := by
    dsimp only [B]
    rw [Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.Icc 1 n,
        charmatrix A * (C (A.charpoly.coeff j) •
          ∑ k ∈ Finset.range j, (X : R[X]) ^ (j - 1 - k) • (A ^ k).map C) =
        (C (A.charpoly.coeff j) * (X : R[X]) ^ j) • (1 : Matrix (Fin n) (Fin n) R[X]) -
          (A.charpoly.coeff j • A ^ j).map C := by
      intro j hj
      rw [Matrix.mul_smul, htel j (Finset.mem_Icc.mp hj).1, smul_sub, smul_smul]
      congr 1
      refine Matrix.ext fun r c => ?_
      simp [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hdeg : A.charpoly.natDegree ≤ n := by
      by_cases hnt : Nontrivial R
      · have h := Matrix.charpoly_natDegree_eq_dim A
        rw [Fintype.card_fin] at h
        exact h.le
      · rw [not_nontrivial_iff_subsingleton] at hnt
        simp [Subsingleton.elim A.charpoly 0]
    have hpoly : A.charpoly =
        C (A.charpoly.coeff 0) + ∑ j ∈ Finset.Icc 1 n, C (A.charpoly.coeff j) * X ^ j := by
      conv_lhs => rw [A.charpoly.as_sum_range_C_mul_X_pow' (n := n + 1) (by omega)]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have hch : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
    have haeval : Polynomial.aeval A A.charpoly =
        A.charpoly.coeff 0 • (1 : Matrix (Fin n) (Fin n) R) +
          ∑ j ∈ Finset.Icc 1 n, A.charpoly.coeff j • A ^ j := by
      conv_lhs => rw [hpoly]
      simp only [map_add, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      congr 1
      · rw [Algebra.algebraMap_eq_smul_one]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hsumA : (∑ j ∈ Finset.Icc 1 n, (A.charpoly.coeff j • A ^ j).map C) =
        -(C (A.charpoly.coeff 0) • (1 : Matrix (Fin n) (Fin n) R[X])) := by
      have hmap_sum : (∑ j ∈ Finset.Icc 1 n, (A.charpoly.coeff j • A ^ j).map C) =
          (∑ j ∈ Finset.Icc 1 n, A.charpoly.coeff j • A ^ j).map C := by
        refine Matrix.ext fun r c => ?_
        simp [Matrix.sum_apply, Matrix.map_apply]
      rw [hmap_sum]
      have hneg : ∑ j ∈ Finset.Icc 1 n, A.charpoly.coeff j • A ^ j =
          -(A.charpoly.coeff 0 • (1 : Matrix (Fin n) (Fin n) R)) :=
        eq_neg_of_add_eq_zero_right (haeval.symm.trans hch)
      rw [hneg]
      refine Matrix.ext fun r c => ?_
      by_cases h : r = c <;> simp [h, Matrix.smul_apply]
    rw [hsumA, sub_neg_eq_add, ← add_smul, add_comm, ← hpoly]
  have hmul_adj : A.charpoly • B = A.charpoly • (charmatrix A).adjugate := by
    calc A.charpoly • B
        = (charmatrix A).det • B := rfl
      _ = ((charmatrix A).adjugate * charmatrix A) * B := by
            rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
      _ = (charmatrix A).adjugate * (charmatrix A * B) := by rw [Matrix.mul_assoc]
      _ = (charmatrix A).adjugate * (A.charpoly • (1 : Matrix (Fin n) (Fin n) R[X])) := by
            rw [hmul]
      _ = A.charpoly • (charmatrix A).adjugate := by rw [Matrix.mul_smul, Matrix.mul_one]
  refine Matrix.ext fun r c => ?_
  have hent := congrFun (congrFun hmul_adj r) c
  simp only [Matrix.smul_apply, smul_eq_mul] at hent
  exact ((Matrix.charpoly_monic A).isRegular.left hent).symm

private theorem coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

/-- **Samuelson–Berkowitz Coefficient Recurrence in Characteristic 2**: given
`M : Matrix (Fin (n + 1)) (Fin (n + 1)) R` over a commutative ring `R` of characteristic 2, with
trailing `n × n` submatrix `A`, top row `r`, left column `c`, and scalars `t 0 = M 0 0`,
`t (q + 1) = r · A^q · c`, the `d`-th coefficient of `M.charpoly` is determined by `A.charpoly`
and `t`. -/
theorem charpoly_succ_coeff_char_two {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (d : ℕ) :
    let A : Matrix (Fin n) (Fin n) R := M.submatrix Fin.succ Fin.succ
    let t : ℕ → R := fun q =>
      if q = 0 then M 0 0
      else ∑ j : Fin n, ∑ i : Fin n, M 0 j.succ * (A ^ (q - 1)) j i * M i.succ 0
    M.charpoly.coeff d =
      (if d = 0 then 0 else A.charpoly.coeff (d - 1)) +
        ∑ q ∈ Finset.range (n + 1 - d), t q * A.charpoly.coeff (d + q) := by
  intro A t
  have hsub_cm : (charmatrix M).submatrix Fin.succ Fin.succ = charmatrix A := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h; simp [Matrix.submatrix_apply, A]
    · have hne : i.succ ≠ j.succ := fun he => h (Fin.succ_inj.mp he)
      simp [Matrix.submatrix_apply, charmatrix_apply_ne _ _ _ hne,
        charmatrix_apply_ne _ _ _ h, A]
  have hdet := det_block_one_add (charmatrix M)
  rw [hsub_cm] at hdet
  have hpoly : M.charpoly =
      (X + C (M 0 0)) * A.charpoly +
        ∑ j : Fin n, ∑ i : Fin n,
          C (M 0 j.succ) * (charmatrix A).adjugate j i * C (M i.succ 0) := by
    change (charmatrix M).det = _
    rw [hdet, sub_eq_add_neg, neg_eq_self_char_two]
    congr 1
    · rw [charmatrix_apply_eq, sub_eq_add_neg, neg_eq_self_char_two]; rfl
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm,
        charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i),
        neg_eq_self_char_two, neg_eq_self_char_two]
  rw [hpoly, adjugate_charmatrix_eq A]
  -- Extract coefficient `d` from both summands.
  have h1 : ((X + C (M 0 0)) * A.charpoly).coeff d =
      (if d = 0 then 0 else A.charpoly.coeff (d - 1)) + M 0 0 * A.charpoly.coeff d := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    congr 1
    cases d with
    | zero => simp
    | succ d' => simp
  have h2 : (∑ j : Fin n, ∑ i : Fin n,
      C (M 0 j.succ) *
        (∑ m ∈ Finset.Icc 1 n, C (A.charpoly.coeff m) •
          ∑ k ∈ Finset.range m, (X : R[X]) ^ (m - 1 - k) • (A ^ k).map C) j i *
        C (M i.succ 0)).coeff d =
      ∑ k ∈ Finset.range (n - d),
        t (k + 1) * A.charpoly.coeff (d + 1 + k) := by
    rw [coeff_finset_sum]
    have hinner : ∀ j : Fin n,
        (∑ i : Fin n, C (M 0 j.succ) *
          (∑ m ∈ Finset.Icc 1 n, C (A.charpoly.coeff m) •
            ∑ k ∈ Finset.range m, (X : R[X]) ^ (m - 1 - k) • (A ^ k).map C) j i *
          C (M i.succ 0)).coeff d =
        ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range m,
          if m - 1 - k = d then
            (∑ i : Fin n, M 0 j.succ * (A ^ k) j i * M i.succ 0) * A.charpoly.coeff m
          else 0 := by
      intro j
      rw [coeff_finset_sum]
      have hterm : ∀ i : Fin n,
          (C (M 0 j.succ) *
            (∑ m ∈ Finset.Icc 1 n, C (A.charpoly.coeff m) •
              ∑ k ∈ Finset.range m, (X : R[X]) ^ (m - 1 - k) • (A ^ k).map C) j i *
            C (M i.succ 0)).coeff d =
          ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range m,
            if m - 1 - k = d then
              M 0 j.succ * (A ^ k) j i * M i.succ 0 * A.charpoly.coeff m
            else 0 := by
        intro i
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul, coeff_finset_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
        have hrew : C (M 0 j.succ) *
            (C (A.charpoly.coeff m) * ((X : R[X]) ^ (m - 1 - k) * C ((A ^ k) j i))) *
            C (M i.succ 0) =
            C (M 0 j.succ * (A ^ k) j i * M i.succ 0 * A.charpoly.coeff m) *
              (X : R[X]) ^ (m - 1 - k) := by
          simp only [map_mul]; ring
        rw [hrew, Polynomial.coeff_C_mul_X_pow]
        split_ifs <;> first | rfl | omega
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [Finset.sum_mul]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hswap : ∀ m ∈ Finset.Icc 1 n,
        (∑ j : Fin n, ∑ k ∈ Finset.range m,
          if m - 1 - k = d then
            (∑ i : Fin n, M 0 j.succ * (A ^ k) j i * M i.succ 0) * A.charpoly.coeff m
          else 0) =
        if d < m then t (m - d) * A.charpoly.coeff m else 0 := by
      intro m hm
      rw [Finset.sum_comm]
      have hmd : (∑ k ∈ Finset.range m, ∑ j : Fin n,
          if m - 1 - k = d then
            (∑ i : Fin n, M 0 j.succ * (A ^ k) j i * M i.succ 0) * A.charpoly.coeff m
          else 0) =
          ∑ k ∈ Finset.range m,
            if k = m - 1 - d ∧ d < m then t (k + 1) * A.charpoly.coeff m else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hiff : m - 1 - k = d ↔ k = m - 1 - d ∧ d < m := by omega
        by_cases h : m - 1 - k = d
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
          simp only [ite_eq_left_of_eq_true _ _ (eq_true h), ← Finset.sum_mul, t, Nat.succ_ne_zero,
            ↓reduceIte, Nat.add_sub_cancel]
        · simp only [h, mt hiff.mpr h, ↓reduceIte, Finset.sum_const_zero]
      rw [hmd]
      by_cases hdm : d < m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hdm)]
        have hmem : m - 1 - d ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (m - 1 - d)]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hdm⟩)]
          congr 2; omega
        · intro k _ hne; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.1)
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hdm)]
        refine Finset.sum_eq_zero fun k _ => ?_
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hdm h.2)
    rw [Finset.sum_congr rfl hswap, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m hm => m - d - 1) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_range]; omega
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨d + 1 + k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      congr 2 <;> omega
  rw [Polynomial.coeff_add, h1, h2]
  by_cases hdn : d ≤ n
  · have hrange : n + 1 - d = (n - d) + 1 := by omega
    rw [hrange, Finset.sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; omega
  · have hz1 : n + 1 - d = 0 := by omega
    have hz2 : n - d = 0 := by omega
    have hcoeff0 : A.charpoly.coeff d = 0 := by
      by_cases hnt : Nontrivial R
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim]; simp; omega)
      · rw [not_nontrivial_iff_subsingleton] at hnt
        exact Subsingleton.elim _ _
    rw [hz1, hz2, hcoeff0]
    simp

/-- In characteristic 2, the constant term of `M.charpoly` is `M.det`. -/
theorem charpoly_coeff_zero_char_two {R : Type*} [CommRing R] [CharP R 2] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    M.charpoly.coeff 0 = M.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff M]
  rcases Nat.even_or_odd (Fintype.card (Fin m)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul]
    simp
  · rw [hk, pow_succ, pow_mul]
    simp only [even_two, Even.neg_pow, one_pow, one_mul, neg_mul]
    exact (neg_eq_self_char_two _).symm

end BerkowitzAlgebra

/-! ### 3. Concrete Truncated Polynomial Arithmetic in `𝔽₂[t] / (t^L)` and Berkowitz -/

section ConcreteBerkowitz

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_decide_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private theorem zmod2_decide_mul (a b : ZMod 2) :
    decide (a * b = 1) = (decide (a = 1) && decide (b = 1)) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private theorem zmod2_decide_sum {n : ℕ} (f : Fin n → ZMod 2) :
    decide (∑ i : Fin n, f i = 1) =
      boolListXor ((List.range n).map fun i =>
        if h : i < n then decide (f ⟨i, h⟩ = 1) else false) := by
  induction n with
  | zero => simp [boolListXor_nil]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, zmod2_decide_add, ih (fun i => f i.castSucc),
      List.range_succ, List.map_append, List.map_singleton, boolListXor_append, boolListXor_cons,
      boolListXor_nil, Bool.xor_false]
    congr 1
    · congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      have hi' : i < k + 1 := by omega
      simp [hi, hi']
    · simp [Fin.last]

private theorem getElem_eq_getD {α : Type*} (l : List α) (i : ℕ) (h : i < l.length) (d : α) :
    l[i]'h = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- Zero polynomial in `𝔽₂[t] / (t^L)`. -/
@[expose]
def polyZero (L : ℕ) : List Bool := (List.range L).map fun _ => false

/-- Unit polynomial `1` in `𝔽₂[t] / (t^L)`. -/
@[expose]
def polyOne (L : ℕ) : List Bool := (List.range L).map fun d => decide (d = 0)

theorem polyOne_def (L : ℕ) :
    polyOne L = ((List.range L).map fun d => decide (d = 0)) := rfl

theorem polyOne_eq_fun : polyOne = fun L => (List.range L).map fun d => decide (d = 0) := rfl

/-- Sum of a list of polynomials in `𝔽₂[t] / (t^L)`. -/
@[expose]
def polySum (L : ℕ) (ps : List (List Bool)) : List Bool :=
  (List.range L).map fun d => boolListXor (ps.map fun p => p.getD d false)

theorem polySum_def (L : ℕ) (ps : List (List Bool)) :
    polySum L ps = ((List.range L).map fun d => boolListXor (ps.map fun p => p.getD d false)) := rfl

/-- Product of two polynomials in `𝔽₂[t] / (t^L)`. -/
@[expose]
def polyMul (L : ℕ) (p q : List Bool) : List Bool :=
  (List.range L).map fun d =>
    boolListXor ((List.range (d + 1)).map fun i => p.getD i false && q.getD (d - i) false)

theorem polyMul_def (L : ℕ) (p q : List Bool) :
    polyMul L p q = (
      (List.range L).map fun d =>
        boolListXor ((List.range (d + 1)).map fun i =>
          p.getD i false && q.getD (d - i) false)) := rfl

/-- Dot product of two polynomial vectors in `𝔽₂[t] / (t^L)`. -/
@[expose]
def polyDot (L : ℕ) (u v : List (List Bool)) : List Bool :=
  polySum L ((List.range u.length).map fun i => polyMul L (u.getD i []) (v.getD i []))

theorem polyDot_def (L : ℕ) (u v : List (List Bool)) :
    polyDot L u v = (
      polySum L ((List.range u.length).map fun i => polyMul L (u.getD i []) (v.getD i []))) := rfl

/-- Matrix-vector product over `𝔽₂[t] / (t^L)`. -/
@[expose]
def polyMatVec (L : ℕ) (A : List (List (List Bool))) (v : List (List Bool)) : List (List Bool) :=
  A.map fun row => polyDot L row v

theorem polyMatVec_def (L : ℕ) (A : List (List (List Bool))) (v : List (List Bool)) :
    polyMatVec L A v = (A.map fun row => polyDot L row v) := rfl

/-- Given an `(n + 1) × (n + 1)` matrix `mat` over `𝔽₂[t] / (t^L)` and the `n + 1` characteristic
polynomial coefficients `pA` of its trailing `n × n` block, compute the `n + 2` characteristic
polynomial coefficients of `mat` via the Samuelson–Berkowitz recurrence. -/
@[expose]
def berkowitzStep (L : ℕ) (mat : List (List (List Bool))) (pA : List (List Bool)) :
    List (List Bool) :=
  let n := mat.length - 1
  let a := (mat.getD 0 []).getD 0 []
  let r := (mat.getD 0 []).drop 1
  let c := (mat.drop 1).map fun row => row.getD 0 []
  let A := (mat.drop 1).map fun row => row.drop 1
  let st := (List.range n).foldl
    (fun (acc : List (List Bool) × List (List Bool)) (_ : ℕ) =>
      (polyMatVec L A acc.1, acc.2 ++ [polyDot L r acc.1]))
    (c, [a])
  let t := st.2
  (List.range (n + 2)).map fun d =>
    polySum L
      ((if d = 0 then [] else [pA.getD (d - 1) []]) ++
        (List.range (n + 1 - d)).map fun q =>
          polyMul L (t.getD q []) (pA.getD (d + q) []))

theorem berkowitzStep_def (L : ℕ) (mat : List (List (List Bool))) (pA : List (List Bool)) :
    berkowitzStep L mat pA = (
      let n := mat.length - 1
      let a := (mat.getD 0 []).getD 0 []
      let r := (mat.getD 0 []).drop 1
      let c := (mat.drop 1).map fun row => row.getD 0 []
      let A := (mat.drop 1).map fun row => row.drop 1
      let st := (List.range n).foldl
        (fun (acc : List (List Bool) × List (List Bool)) (_ : ℕ) =>
          (polyMatVec L A acc.1, acc.2 ++ [polyDot L r acc.1]))
        (c, [a])
      let t := st.2
      (List.range (n + 2)).map fun d =>
        polySum L
          ((if d = 0 then [] else [pA.getD (d - 1) []]) ++
            (List.range (n + 1 - d)).map fun q =>
              polyMul L (t.getD q []) (pA.getD (d + q) []))) := rfl

/-- Compute the characteristic polynomial coefficients of an `m × m` matrix `mat` over
`𝔽₂[t] / (t^L)` via iterated Samuelson–Berkowitz steps from the empty matrix upward. -/
@[expose]
def berkowitzCharpoly (L : ℕ) (mat : List (List (List Bool))) : List (List Bool) :=
  let m := mat.length
  (List.range m).foldl
    (fun (pA : List (List Bool)) (k : ℕ) =>
      let sub := (mat.drop (m - 1 - k)).map fun row => row.drop (m - 1 - k)
      berkowitzStep L sub pA)
    [polyOne L]

theorem berkowitzCharpoly_def (L : ℕ) (mat : List (List (List Bool))) :
    berkowitzCharpoly L mat = (
      let m := mat.length
      (List.range m).foldl
        (fun (pA : List (List Bool)) (k : ℕ) =>
          let sub := (mat.drop (m - 1 - k)).map fun row => row.drop (m - 1 - k)
          berkowitzStep L sub pA)
        [polyOne L]) := rfl

/-- Compute the determinant of an `m × m` matrix over `𝔽₂[t] / (t^L)` as the constant term of
its characteristic polynomial. -/
@[expose]
def berkowitzDet (L : ℕ) (mat : List (List (List Bool))) : List Bool :=
  (berkowitzCharpoly L mat).getD 0 []

/-- Predicate stating that `p : List Bool` represents `P : Polynomial (ZMod 2)` modulo `t^L`. -/
@[expose]
def PolyRep (L : ℕ) (p : List Bool) (P : Polynomial (ZMod 2)) : Prop :=
  ∀ d < L, p.getD d false = decide (P.coeff d = 1)

theorem polyOne_rep (L : ℕ) : PolyRep L (polyOne L) (1 : Polynomial (ZMod 2)) := by
  intro d hd
  unfold polyOne
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hd),
    List.getElem_map, List.getElem_range]
  cases d <;> simp [Polynomial.coeff_one]

private theorem polySum_rep {L n : ℕ} (ps : List (List Bool)) (Ps : Fin n → Polynomial (ZMod 2))
    (hlen : ps.length = n) (hrep : ∀ i : Fin n, PolyRep L (ps.getD i.1 []) (Ps i)) :
    PolyRep L (polySum L ps) (∑ i : Fin n, Ps i) := by
  intro d hd
  unfold polySum
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hd),
    List.getElem_map, List.getElem_range, Option.getD_some, coeff_finset_sum,
    zmod2_decide_sum]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  rw [List.length_map, hlen] at h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  simp only [h1, ↓reduceDIte]
  rw [getElem_eq_getD ps i (by omega) []]
  exact hrep ⟨i, h1⟩ d hd

private theorem polyMul_rep {L : ℕ} {p q : List Bool} {P Q : Polynomial (ZMod 2)}
    (hp : PolyRep L p P) (hq : PolyRep L q Q) :
    PolyRep L (polyMul L p q) (P * Q) := by
  intro d hd
  unfold polyMul
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hd),
    List.getElem_map, List.getElem_range, Option.getD_some, Polynomial.coeff_mul]
  have hanti :
      ∑ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 =
      ∑ i : Fin (d + 1), P.coeff i.1 * Q.coeff (d - i.1) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j) d,
      ← Fin.sum_univ_eq_sum_range]
  rw [hanti, zmod2_decide_sum]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  simp only [h1, ↓reduceDIte]
  rw [zmod2_decide_mul, hp i (by omega), hq (d - i) (by omega)]

private theorem polyDot_rep {L n : ℕ} {u v : List (List Bool)}
    {U V : Fin n → Polynomial (ZMod 2)}
    (hu_len : u.length = n)
    (hu : ∀ i : Fin n, PolyRep L (u.getD i.1 []) (U i))
    (hv : ∀ i : Fin n, PolyRep L (v.getD i.1 []) (V i)) :
    PolyRep L (polyDot L u v) (∑ i : Fin n, U i * V i) := by
  unfold polyDot
  refine polySum_rep _ (fun i => U i * V i) (by simp [hu_len]) fun i => ?_
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range, hu_len]; exact i.2),
    List.getElem_map, List.getElem_range, Option.getD_some]
  exact polyMul_rep (hu i) (hv i)

private theorem polyMatVec_rep {L n : ℕ} {A : List (List (List Bool))} {v : List (List Bool)}
    {M : Matrix (Fin n) (Fin n) (Polynomial (ZMod 2))}
    {V : Fin n → Polynomial (ZMod 2)}
    (hA_len : A.length = n)
    (hA_row : ∀ i : Fin n, (A.getD i.1 []).length = n)
    (hA : ∀ i j : Fin n, PolyRep L ((A.getD i.1 []).getD j.1 []) (M i j))
    (hv : ∀ i : Fin n, PolyRep L (v.getD i.1 []) (V i)) :
    (polyMatVec L A v).length = n ∧
      ∀ i : Fin n, PolyRep L ((polyMatVec L A v).getD i.1 []) (∑ j : Fin n, M i j * V j) := by
  refine ⟨by simp [polyMatVec, hA_len], fun i => ?_⟩
  unfold polyMatVec
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, hA_len]; exact i.2),
    List.getElem_map, Option.getD_some, getElem_eq_getD A i.1 (by omega) []]
  exact polyDot_rep (hA_row i) (hA i) hv

private theorem berkowitzStep_rep {L n : ℕ}
    {mat : List (List (List Bool))} {pA : List (List Bool)}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial (ZMod 2))}
    (hmat_len : mat.length = n + 1)
    (hmat_row : ∀ i : Fin (n + 1), (mat.getD i.1 []).length = n + 1)
    (hmat : ∀ i j : Fin (n + 1), PolyRep L ((mat.getD i.1 []).getD j.1 []) (M i j))
    (hpA : ∀ d ≤ n, PolyRep L (pA.getD d []) ((M.submatrix Fin.succ Fin.succ).charpoly.coeff d)) :
    ∀ d ≤ n + 1, PolyRep L ((berkowitzStep L mat pA).getD d []) (M.charpoly.coeff d) := by
  let A : Matrix (Fin n) (Fin n) (Polynomial (ZMod 2)) := M.submatrix Fin.succ Fin.succ
  let r : Fin n → Polynomial (ZMod 2) := fun j => M 0 j.succ
  let c : Fin n → Polynomial (ZMod 2) := fun i => M i.succ 0
  let aL := (mat.getD 0 []).getD 0 []
  let rL := (mat.getD 0 []).drop 1
  let cL := (mat.drop 1).map fun row => row.getD 0 []
  let AL := (mat.drop 1).map fun row => row.drop 1
  have hrow0_len : (mat.getD 0 []).length = n + 1 := hmat_row 0
  have hrL_len : rL.length = n := by
    simp only [rL, List.length_drop, hrow0_len]; omega
  have hrL_rep : ∀ j : Fin n, PolyRep L (rL.getD j.1 []) (r j) := fun j => by
    have hj : j.1 < rL.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    simp only [rL, List.getElem_drop]
    rw [getElem_eq_getD (mat.getD 0 []) (1 + j.1) (by omega) []]
    have hidx : 1 + j.1 = j.succ.1 := by simp [Nat.add_comm]
    rw [hidx]
    exact hmat 0 j.succ
  have hcL_rep : ∀ i : Fin n, PolyRep L (cL.getD i.1 []) (c i) := fun i => by
    have hi : i.1 < cL.length := by simp [cL, hmat_len]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [cL, List.getElem_map, List.getElem_drop]
    rw [getElem_eq_getD mat (1 + i.1) (by omega) []]
    have hidx : 1 + i.1 = i.succ.1 := by simp [Nat.add_comm]
    rw [hidx]
    exact hmat i.succ 0
  have hAL_len : AL.length = n := by simp [AL, hmat_len]
  have hAL_row : ∀ i : Fin n, (AL.getD i.1 []).length = n := fun i => by
    have hi : i.1 < AL.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [AL, List.getElem_map, List.getElem_drop, List.length_drop]
    rw [getElem_eq_getD mat (1 + i.1) (by omega) []]
    have hidx : 1 + i.1 = i.succ.1 := by simp [Nat.add_comm]
    rw [hidx, hmat_row i.succ]; omega
  have hAL_rep : ∀ i j : Fin n, PolyRep L ((AL.getD i.1 []).getD j.1 []) (A i j) := fun i j => by
    have hi : i.1 < AL.length := by omega
    have hrow : AL.getD i.1 [] = (mat.getD i.succ.1 []).drop 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      simp only [AL, List.getElem_map, List.getElem_drop]
      rw [getElem_eq_getD mat (1 + i.1) (by omega) []]
      have hidx : 1 + i.1 = i.succ.1 := by simp [Nat.add_comm]
      rw [hidx]
    have hrowi_len : (mat.getD i.succ.1 []).length = n + 1 := hmat_row i.succ
    rw [hrow]
    have hj : j.1 < ((mat.getD i.succ.1 []).drop 1).length := by rw [List.length_drop]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem_drop, getElem_eq_getD (mat.getD i.succ.1 []) (1 + j.1) (by omega) []]
    have hidx : 1 + j.1 = j.succ.1 := by simp [Nat.add_comm]
    rw [hidx]
    exact hmat i.succ j.succ
  let tVal : ℕ → Polynomial (ZMod 2) := fun q =>
    if q = 0 then M 0 0
    else ∑ j : Fin n, ∑ i : Fin n, M 0 j.succ * (A ^ (q - 1)) j i * M i.succ 0
  let stepF : List (List Bool) × List (List Bool) → ℕ →
      List (List Bool) × List (List Bool) :=
    fun acc _ => (polyMatVec L AL acc.1, acc.2 ++ [polyDot L rL acc.1])
  have hfold : ∀ k : ℕ,
      let st := (List.range k).foldl stepF (cL, [aL])
      (∀ i : Fin n, PolyRep L (st.1.getD i.1 []) (∑ j : Fin n, (A ^ k) i j * c j)) ∧
      st.2.length = k + 1 ∧
      (∀ q ≤ k, PolyRep L (st.2.getD q []) (tVal q)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => ?_, rfl, fun q hq => ?_⟩
      · have hsum : ∑ j : Fin n, ((A ^ 0) i j) * c j = c i := by
          simp [Matrix.one_apply]
        rw [hsum]; exact hcL_rep i
      · have hq0 : q = 0 := by omega
        subst hq0; simpa [tVal, aL] using hmat 0 0
    | succ k ih =>
      rcases ih with ⟨ihv, ihlen, iht⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepF]
      refine ⟨fun i => ?_, by rw [List.length_append, ihlen]; simp, fun q hq => ?_⟩
      · have hmv := (polyMatVec_rep hAL_len hAL_row hAL_rep ihv).2 i
        have hpow : ∑ j : Fin n, A i j * (∑ l : Fin n, (A ^ k) j l * c l) =
            ∑ l : Fin n, (A ^ (k + 1)) i l * c l := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rwa [hpow] at hmv
      · by_cases hqk : q ≤ k
        · have hget : ((List.range k).foldl stepF (cL, [aL])).2.getD q [] =
              (((List.range k).foldl stepF (cL, [aL])).2 ++
                [polyDot L rL ((List.range k).foldl stepF (cL, [aL])).1]).getD q [] := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rw [← hget]; exact iht q hqk
        · have hqe : q = k + 1 := by omega
          subst hqe
          have hget : (((List.range k).foldl stepF (cL, [aL])).2 ++
              [polyDot L rL ((List.range k).foldl stepF (cL, [aL])).1]).getD (k + 1) [] =
              polyDot L rL ((List.range k).foldl stepF (cL, [aL])).1 := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega), ihlen, Nat.sub_self]
            rfl
          rw [hget]
          have hdot := polyDot_rep hrL_len hrL_rep ihv
          have hteq : ∑ j : Fin n, r j * (∑ l : Fin n, (A ^ k) j l * c l) = tVal (k + 1) := by
            simp only [tVal, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, r, c]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          rwa [hteq] at hdot
  obtain ⟨_, _, ht_rep⟩ := hfold n
  intro d hd
  have hchar := charpoly_succ_coeff_char_two M d
  dsimp only at hchar
  rw [hchar]
  unfold berkowitzStep
  dsimp only
  have hn_eq : mat.length - 1 = n := by omega
  rw [hn_eq]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; omega),
    List.getElem_map, List.getElem_range, Option.getD_some]
  cases d with
  | zero =>
    simp only [↓reduceIte, List.nil_append, zero_add, Nat.sub_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    refine polySum_rep _ (fun q : Fin (n + 1) => tVal q.1 * A.charpoly.coeff q.1)
      (by simp) fun q => ?_
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega), List.getElem_map, List.getElem_range,
      Option.getD_some]
    exact polyMul_rep (ht_rep q.1 (by omega)) (hpA q.1 (by omega))
  | succ d' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.cons_append, List.nil_append]
    let m := n + 1 - (d' + 1)
    let Ps : Fin (m + 1) → Polynomial (ZMod 2) := fun idx =>
      if h0 : idx.1 = 0 then A.charpoly.coeff d'
      else tVal (idx.1 - 1) * A.charpoly.coeff (d' + 1 + (idx.1 - 1))
    have hsum_eq :
        A.charpoly.coeff d' +
          ∑ q ∈ Finset.range (n + 1 - (d' + 1)), tVal q * A.charpoly.coeff (d' + 1 + q) =
        ∑ idx : Fin (m + 1), Ps idx := by
      rw [Fin.sum_univ_succ]
      simp only [Ps, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel]
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun q => tVal q * A.charpoly.coeff (d' + 1 + q)) m).symm
    rw [hsum_eq]
    refine polySum_rep _ Ps (by simp [m]) fun idx => ?_
    cases hi : idx.1 with
    | zero =>
      simp only [Ps, hi, ↓reduceDIte, List.getD_cons_zero]
      exact hpA d' (by omega)
    | succ q =>
      have hq : q < m := by omega
      simp only [Ps, hi, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hq),
        List.getElem_map, List.getElem_range, Option.getD_some]
      exact polyMul_rep (ht_rep q (by omega)) (hpA (d' + 1 + q) (by omega))

/-- **Correctness of `berkowitzDet`**: for any `m × m` matrix `M` over `(ZMod 2)[t]` represented
modulo `t^L` by `mat`, the `d`-th entry (`d < L`) of `berkowitzDet L mat` equals
`decide (M.det.coeff d = 1)`. -/
theorem berkowitzDet_getD_eq_det_coeff {L m : ℕ}
    {mat : List (List (List Bool))}
    {M : Matrix (Fin m) (Fin m) (Polynomial (ZMod 2))}
    (hmat_len : mat.length = m)
    (hmat_row : ∀ i : Fin m, (mat.getD i.1 []).length = m)
    (hmat : ∀ i j : Fin m, PolyRep L ((mat.getD i.1 []).getD j.1 []) (M i j)) :
    PolyRep L (berkowitzDet L mat) M.det := by
  let subM : (k : ℕ) → (hk : k ≤ m) → Matrix (Fin k) (Fin k) (Polynomial (ZMod 2)) :=
    fun k hk i j => M ⟨m - k + i.1, by omega⟩ ⟨m - k + j.1, by omega⟩
  have hinv : ∀ k (hk : k ≤ m),
      ∀ d ≤ k,
        PolyRep L
          (((List.range k).foldl
            (fun (pA : List (List Bool)) (s : ℕ) =>
              berkowitzStep L
                ((mat.drop (m - 1 - s)).map fun row => row.drop (m - 1 - s)) pA)
            [polyOne L]).getD d [])
          ((subM k hk).charpoly.coeff d) := by
    intro k hk
    induction k with
    | zero =>
      intro d hd
      have hd0 : d = 0 := by omega
      subst hd0
      simp only [List.range_zero, List.foldl_nil, List.getD_cons_zero]
      have hcp : (subM 0 hk).charpoly = 1 := by
        unfold Matrix.charpoly
        exact Matrix.det_eq_one_of_card_eq_zero (by simp)
      rw [hcp, Polynomial.coeff_one]
      simpa using polyOne_rep L
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let subMat := (mat.drop (m - 1 - k)).map fun row => row.drop (m - 1 - k)
      have hsub_len : subMat.length = k + 1 := by simp [subMat, hmat_len]; omega
      have hsub_row : ∀ i : Fin (k + 1), (subMat.getD i.1 []).length = k + 1 := fun i => by
        have hi : i.1 < subMat.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        simp only [subMat, List.getElem_map, List.getElem_drop, List.length_drop]
        rw [getElem_eq_getD mat (m - 1 - k + i.1) (by omega) [],
          hmat_row ⟨m - 1 - k + i.1, by omega⟩]
        omega
      have hsub_rep : ∀ i j : Fin (k + 1),
          PolyRep L ((subMat.getD i.1 []).getD j.1 []) (subM (k + 1) hk i j) := fun i j => by
        have hi : i.1 < subMat.length := by omega
        have hrow : subMat.getD i.1 [] = (mat.getD (m - 1 - k + i.1) []).drop (m - 1 - k) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          simp only [subMat, List.getElem_map, List.getElem_drop]
          rw [getElem_eq_getD mat (m - 1 - k + i.1) (by omega) []]
        have hrow_len : (mat.getD (m - 1 - k + i.1) []).length = m :=
          hmat_row ⟨m - 1 - k + i.1, by omega⟩
        rw [hrow]
        have hj : j.1 < ((mat.getD (m - 1 - k + i.1) []).drop (m - 1 - k)).length := by
          rw [List.length_drop]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
          List.getElem_drop,
          getElem_eq_getD (mat.getD (m - 1 - k + i.1) []) (m - 1 - k + j.1) (by omega) []]
        have heq_idx : ∀ t : ℕ, m - 1 - k + t = m - (k + 1) + t := fun t => by omega
        simpa only [subM, heq_idx] using
          hmat ⟨m - (k + 1) + i.1, by omega⟩ ⟨m - (k + 1) + j.1, by omega⟩
      have htrail : (subM (k + 1) hk).submatrix Fin.succ Fin.succ = subM k (by omega) := by
        refine Matrix.ext fun i j => ?_
        dsimp only [Matrix.submatrix_apply, subM]
        exact congrArg₂ M (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      refine berkowitzStep_rep hsub_len hsub_row hsub_rep fun d hd => ?_
      rw [htrail]
      exact ih (by omega) d hd
  have hfull : subM m le_rfl = M := by
    refine Matrix.ext fun i j => ?_
    simp only [subM, Nat.sub_self, zero_add, Fin.eta]
  have h0 := hinv m le_rfl 0 (Nat.zero_le m)
  rw [hfull, charpoly_coeff_zero_char_two] at h0
  simpa only [berkowitzDet, berkowitzCharpoly, hmat_len] using h0

end ConcreteBerkowitz

end Papers.arxiv_2301_01696
