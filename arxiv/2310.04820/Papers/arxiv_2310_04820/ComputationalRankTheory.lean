module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2310_04820.ComputationalBlockMatrix
public import Papers.arxiv_2310_04820.ComputationalEvaluators
public import Papers.arxiv_2310_04820.PolynomialRank

import PaperLib.Combinatorics.Enumerative.MultinomialLucas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Bitwise
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Global `polyRank` Decomposition and Certificate Soundness for `bchDiffPoly`

This module derives the global block-matrix upper bound on `polyRank (bchDiffPoly n ^ (P - 1))`
and establishes soundness of the verified sparse-mask and XOR-basis certificates used in
Section 5 of `arXiv:2310.04820v1` to establish unit rate of $F_7$, $F_{11}$, and $F_{13}$.

## Main declarations

- `polyRank_bchDiffPoly_le`: upper bound
  `polyRank (bchDiffPoly n ^ (P - 1)) ≤ 2 * ∑ A ∈ range (W / 2 + 1), (blockMatrix n P A).rank`.
- `maskPopcount_eq_card`, `rank_blockMatrix_le_min_of_bitmasks`, `maskPopcountAt_eq`,
  `packedBlockRankBound_eq`, `cov_of_checkPackedHalfSparseChunk`: soundness of sparse
  row/column bitmask tables verified via `checkPackedHalfSparseChunk`.
- `rank_blockMatrix_le_of_checkBasisBlock`, `polyRank_bchDiffPoly_lt_of_packed_certs`:
  soundness of explicit `ZMod 2`-basis / XOR-elimination certificates checked by
  `checkBasisBlock` and the master `polyRank (bchDiffPoly n ^ (P - 1)) < 4 ^ t` bridge.

## Source correspondence

Supports `main.tex` (`arXiv:2310.04820v1`), Section 5 (L876–900).
-/

public section

namespace Papers.arxiv_2310_04820

open Finset Matrix

/-! ### 1. Global `polyRank` Upper Bound via Block Matrices -/

private lemma polyMaxDeg_bchDiffPoly_pow_le {n P : ℕ} (_ht : 1 ≤ P) :
    polyMaxDeg (bchDiffPoly n ^ (P - 1)) ≤ max (n * (P - 1)) (P - 1) := by
  have hdegX : ∀ a b : Fin 4,
      (MvPolynomial.X b : MvPolynomial (Fin 4) (ZMod 2)).degreeOf a = if a = b then 1 else 0 :=
    fun a b ↦ MvPolynomial.degreeOf_X a b
  have hbase : ∀ a : Fin 4,
      (bchDiffPoly n).degreeOf a ≤ max (n * ((MvPolynomial.X 0 + MvPolynomial.X 2 :
          MvPolynomial (Fin 4) (ZMod 2)).degreeOf a))
        (max ((MvPolynomial.X 1 : MvPolynomial (Fin 4) (ZMod 2)).degreeOf a)
          ((MvPolynomial.X 3 : MvPolynomial (Fin 4) (ZMod 2)).degreeOf a)) := by
    intro a
    rw [bchDiffPoly_def]
    refine (MvPolynomial.degreeOf_add_le a _ _).trans
      (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    refine (MvPolynomial.degreeOf_add_le a _ _).trans
      (max_le ?_ (le_max_of_le_right (le_max_left _ _)))
    exact (MvPolynomial.degreeOf_pow_le a _ n).trans (le_max_left _ _)
  have hd_val : ∀ a : Fin 4, (bchDiffPoly n).degreeOf a ≤ if a = 0 ∨ a = 2 then n else 1 := by
    intro a
    have hb := hbase a
    have h02 : (MvPolynomial.X 0 + MvPolynomial.X 2 :
        MvPolynomial (Fin 4) (ZMod 2)).degreeOf a ≤ (if a = 0 ∨ a = 2 then 1 else 0) := by
      refine (MvPolynomial.degreeOf_add_le a _ _).trans ?_
      rw [hdegX a 0, hdegX a 2]
      fin_cases a <;> decide
    have hb' : (bchDiffPoly n).degreeOf a ≤
        max (n * if a = 0 ∨ a = 2 then 1 else 0)
          (max (if a = 1 then 1 else 0) (if a = 3 then 1 else 0)) := by
      refine hb.trans (max_le_max (Nat.mul_le_mul_left n h02) ?_)
      rw [hdegX a 1, hdegX a 3]
    fin_cases a
    · exact hb'.trans (by simp)
    · exact hb'.trans (by simp)
    · exact hb'.trans (by simp)
    · exact hb'.trans (by simp)
  rw [polyMaxDeg_def]
  have hp : ∀ a : Fin 4,
      (bchDiffPoly n ^ (P - 1)).degreeOf a ≤ max (n * (P - 1)) (P - 1) := fun a ↦ by
    refine (MvPolynomial.degreeOf_pow_le a _ (P - 1)).trans ?_
    have ha := Nat.mul_le_mul_left (P - 1) (hd_val a)
    fin_cases a
    · exact le_trans ha (by rw [mul_comm]; exact le_max_left _ _)
    · exact le_trans ha (by simp)
    · exact le_trans ha (by rw [mul_comm]; exact le_max_left _ _)
    · exact le_trans ha (by simp)
  exact max_le (max_le (hp 0) (hp 1)) (max_le (hp 2) (hp 3))

/-- Global upper bound on `polyRank (bchDiffPoly n ^ (P - 1))` by twice the sum of the first
`W / 2 + 1` block-matrix ranks (`W = n * (P - 1)`), for `1 ≤ n ≤ 13` and `P = 2 ^ t ≤ 128`
(`t ≥ 1`). -/
theorem polyRank_bchDiffPoly_le {n P t : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 13) (ht : 1 ≤ t)
    (hP : P = 2 ^ t) (hPle : P ≤ 128) :
    polyRank (bchDiffPoly n ^ (P - 1)) ≤
      2 * ∑ A ∈ Finset.range (n * (P - 1) / 2 + 1), (blockMatrix n P A).rank := by
  let W := n * (P - 1)
  have hPpos : 0 < P := by rw [hP]; exact Nat.two_pow_pos t
  have hdeg : polyMaxDeg (bchDiffPoly n ^ (P - 1)) < W + 1 := by
    have hle := polyMaxDeg_bchDiffPoly_pow_le (n := n) hPpos
    have hWge : P - 1 ≤ W := Nat.le_mul_of_pos_left (P - 1) hn1
    omega
  rw [← rank_polyCoeffMatrix_eq_polyRank (bchDiffPoly n ^ (P - 1)) hdeg]
  let N := W + 1
  let L : ℕ → Matrix (Fin N × Fin N) (Fin N × Fin N) (ZMod 2) := fun A ↦
    Matrix.of fun p q ↦
      if p.1.1 + n * p.2.1 = A then polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N p q else 0
  have hsum_mat : polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N =
      ∑ A ∈ Finset.range (W + 1), L A := by
    ext p q
    simp only [Matrix.sum_apply, L, Matrix.of_apply]
    by_cases hbound : p.1.1 + n * p.2.1 ≤ W
    · have hmem : p.1.1 + n * p.2.1 ∈ Finset.range (W + 1) := Finset.mem_range.mpr (by omega)
      symm
      rw [Finset.sum_eq_single (p.1.1 + n * p.2.1)]
      · simp
      · intro A _ hne
        simp [hne.symm]
      · intro hnmem; exact absurd hmem hnmem
    · have hzero : polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N p q = 0 := by
        rw [polyCoeffMatrix_apply]
        by_contra hne
        have hone : (bchDiffPoly n ^ (P - 1)).coeff
            (polyExponentTuple p.1.1 p.2.1 q.1.1 q.2.1) = 1 := by
          rcases eq_or_ne ((bchDiffPoly n ^ (P - 1)).coeff
              (polyExponentTuple p.1.1 p.2.1 q.1.1 q.2.1)) 0 with h0 | h1
          · exact absurd h0 hne
          · have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
            exact this _ h1
        obtain ⟨hij, _, hdeg', hcal1⟩ := (coeff_bchDiffPoly_pow_eq_one_iff ht hP _ _ _ _).mp hone
        have hi1_le := hcal1.left_le
        have hmul : n * (P - 1 - p.2.1 - q.2.1) + n * p.2.1 ≤ n * (P - 1) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by omega)
        omega
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hAlt : A ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
      have hne : p.1.1 + n * p.2.1 ≠ A := by omega
      simp [hne]
  have hrank_sum : (∑ A ∈ Finset.range (W + 1), L A).rank ≤
      ∑ A ∈ Finset.range (W + 1), (L A).rank := by
    induction (Finset.range (W + 1)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) (ZMod 2)).rank = 0 := by simp
      omega
    | @insert A s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)
  have hrank_LA : ∀ A ∈ Finset.range (W + 1), (L A).rank ≤ (blockMatrix n P A).rank := by
    intro A hA
    have hAle : A ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
    let U : Matrix (Fin N × Fin N) (Fin P) (ZMod 2) := Matrix.of fun p i ↦
      if p.2.1 = i.1 ∧ p.1.1 + n * i.1 = A then 1 else 0
    let V : Matrix (Fin P) (Fin N × Fin N) (ZMod 2) := Matrix.of fun j q ↦
      if q.2.1 = j.1 ∧ q.1.1 + n * j.1 = W - A then 1 else 0
    have hfac : L A = U * blockMatrix n P A * V := by
      ext p q
      simp only [L, U, V, Matrix.mul_apply, Matrix.of_apply, blockMatrix_apply]
      by_cases hp : p.1.1 + n * p.2.1 = A ∧ p.2.1 < P ∧
          q.1.1 + n * q.2.1 = W - A ∧ q.2.1 < P
      · rcases hp with ⟨hpA, hpi, hqA, hqj⟩
        let i₀ : Fin P := ⟨p.2.1, hpi⟩
        let j₀ : Fin P := ⟨q.2.1, hqj⟩
        have hj_eq : ∀ j : Fin P,
            (if q.2.1 = j.1 ∧ q.1.1 + n * j.1 = W - A then (1 : ZMod 2) else 0) =
              if j = j₀ then 1 else 0 := by
          intro j
          by_cases hj : j = j₀
          · subst hj; simp [j₀, hqA]
          · have hne : ¬ (q.2.1 = j.1 ∧ q.1.1 + n * j.1 = W - A) := by
              rintro ⟨h1, _⟩; exact hj (Fin.ext h1.symm)
            simp [hj, hne]
        have hi_eq : ∀ i : Fin P,
            (if p.2.1 = i.1 ∧ p.1.1 + n * i.1 = A then (1 : ZMod 2) else 0) =
              if i = i₀ then 1 else 0 := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [i₀, hpA]
          · have hne : ¬ (p.2.1 = i.1 ∧ p.1.1 + n * i.1 = A) := by
              rintro ⟨h1, _⟩; exact hi (Fin.ext h1.symm)
            simp [hi, hne]
        symm
        rw [Finset.sum_eq_single j₀]
        · simp only [hj_eq j₀, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single i₀]
          · simp only [hi_eq i₀, ↓reduceIte, one_mul, ite_eq_left_iff.mpr (fun hn ↦ absurd hpA hn)]
            have hbe : blockEntry n P A i₀.1 j₀.1 = true ↔
                polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N p q = 1 := by
              rw [blockEntry_eq_true_iff_coeff ht hP hPle hn hAle i₀.2 j₀.2, polyCoeffMatrix_apply]
              have hp1 : p.1.1 = A - n * i₀.1 := by dsimp [i₀]; omega
              have hn_sub : n * (P - 1 - i₀.1 - j₀.1) - (A - n * i₀.1) = q.1.1 := by
                have hm : n * (P - 1 - i₀.1 - j₀.1) = W - n * i₀.1 - n * j₀.1 := by
                  simp only [W, Nat.mul_sub]
                dsimp [i₀, j₀] at *
                omega
              have hni : n * i₀.1 ≤ A := by dsimp [i₀]; omega
              have hnj : n * j₀.1 ≤ W - A := by dsimp [j₀]; omega
              simp only [i₀, j₀, hni, true_and, hp1, hn_sub]
              exact and_iff_right hnj
            rcases eq_or_ne (polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N p q) 0 with h0 | h1
            · have hfalse : ¬ (blockEntry n P A i₀.1 j₀.1 = true) := fun hb ↦ by
                rw [hbe.mp hb] at h0; exact one_ne_zero h0
              rw [polyCoeffMatrix_apply] at h0
              simp [h0, hfalse]
            · have hone : polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N p q = 1 := by
                rcases eq_or_ne (polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N p q) 1 with h1' | hne1
                · exact h1'
                · have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                  rcases this (polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N p q) with hz | ho
                  · exact absurd hz h1
                  · exact absurd ho hne1
              have htrue := hbe.mpr hone
              rw [polyCoeffMatrix_apply] at hone
              simp [hone, htrue]
          · intro i _ hi_ne; simp [hi_eq i, hi_ne]
          · intro hi'; exact absurd (Finset.mem_univ i₀) hi'
        · intro j _ hj_ne; simp [hj_eq j, hj_ne]
        · intro hj'; exact absurd (Finset.mem_univ j₀) hj'
      · have hl0 : (if p.1.1 + n * p.2.1 = A then
            polyCoeffMatrix (bchDiffPoly n ^ (P - 1)) N p q else 0) = 0 := by
          split_ifs with hpA
          · rw [polyCoeffMatrix_apply]
            by_contra hnz
            have hone : (bchDiffPoly n ^ (P - 1)).coeff
                (polyExponentTuple p.1.1 p.2.1 q.1.1 q.2.1) = 1 := by
              have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
              exact this _ hnz
            obtain ⟨hij, _, hdeg', _⟩ :=
              (coeff_bchDiffPoly_pow_eq_one_iff ht hP _ _ _ _).mp hone
            have hpi : p.2.1 < P := by omega
            have hqj : q.2.1 < P := by omega
            have hqA : q.1.1 + n * q.2.1 = W - A := by
              have hm : n * (P - 1 - p.2.1 - q.2.1) = W - n * p.2.1 - n * q.2.1 := by
                simp only [W, Nat.mul_sub]
              have hle_sum : n * p.2.1 + n * q.2.1 ≤ W := by
                rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n hij
              omega
            exact hp ⟨hpA, hpi, hqA, hqj⟩
          · rfl
        rw [hl0]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hqj : q.2.1 = j.1 ∧ q.1.1 + n * j.1 = W - A
        · have hp_fail : ¬ (p.1.1 + n * p.2.1 = A ∧ p.2.1 < P) := by
            intro ⟨h1, h2⟩; exact hp ⟨h1, h2, hqj.1 ▸ hqj.2, hqj.1 ▸ j.2⟩
          have hsum0 : (∑ i : Fin P,
              (if p.2.1 = i.1 ∧ p.1.1 + n * i.1 = A then (1 : ZMod 2) else 0) *
                if blockEntry n P A i.1 j.1 = true then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hi_fail : ¬ (p.2.1 = i.1 ∧ p.1.1 + n * i.1 = A) := by
              rintro ⟨h1, h2⟩; exact hp_fail ⟨h1 ▸ h2, h1 ▸ i.2⟩
            simp [hi_fail]
          rw [hsum0, zero_mul]
        · simp [hqj]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hbound_all : ∑ A ∈ Finset.range (W + 1), (L A).rank ≤
      ∑ A ∈ Finset.range (W + 1), (blockMatrix n P A).rank :=
    Finset.sum_le_sum fun A hA ↦ hrank_LA A hA
  have hsplit : ∑ A ∈ Finset.range (W + 1), (blockMatrix n P A).rank ≤
      2 * ∑ A ∈ Finset.range (W / 2 + 1), (blockMatrix n P A).rank := by
    have hsplit_eq : W + 1 = (W / 2 + 1) + (W - W / 2) := by omega
    rw [hsplit_eq, Finset.sum_range_add]
    have hupper : ∑ k ∈ Finset.range (W - W / 2), (blockMatrix n P (W / 2 + 1 + k)).rank ≤
        ∑ A ∈ Finset.range (W / 2 + 1), (blockMatrix n P A).rank := by
      have hsymm_k : ∀ k ∈ Finset.range (W - W / 2),
          (blockMatrix n P (W / 2 + 1 + k)).rank =
            (blockMatrix n P (W - (W / 2 + 1 + k))).rank := by
        intro k hk
        have hkle : W / 2 + 1 + k ≤ W := by
          have := Finset.mem_range.mp hk; omega
        exact (rank_blockMatrix_symm ht hP hPle hn hkle).symm
      rw [Finset.sum_congr rfl hsymm_k]
      let img := (Finset.range (W - W / 2)).image fun k ↦ W - (W / 2 + 1 + k)
      have himg : ∑ k ∈ Finset.range (W - W / 2), (blockMatrix n P (W - (W / 2 + 1 + k))).rank =
          ∑ A ∈ img, (blockMatrix n P A).rank := by
        symm
        refine Finset.sum_image ?_
        intro a ha b hb hab
        dsimp only at hab
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        have h1 : W / 2 + 1 + a ≤ W := by omega
        have h2 : W / 2 + 1 + b ≤ W := by omega
        omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset fun A hA ↦ ?_
      rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢
      omega
    omega
  exact hsum_mat.symm ▸ hrank_sum.trans (hbound_all.trans hsplit)

/-! ### 2. Soundness of Compressed Sparse Masks and Explicit `ZMod 2` Basis Certificates -/

private lemma popcount_fin_eq (P mask : ℕ) :
    (Finset.univ.filter fun i : Fin P ↦ mask.testBit i.1).card =
      ((Finset.range P).filter fun i ↦ mask.testBit i).card := by
  refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩

/-- Equivalence between `maskPopcount mask B` and
`(Finset.filter (mask.testBit ·) (Finset.range B)).card`. -/
theorem maskPopcount_eq_card (mask B : ℕ) :
    maskPopcount mask B = ((Finset.range B).filter fun k ↦ mask.testBit k).card := by
  induction B with
  | zero => simp [maskPopcount_zero]
  | succ b ih =>
    rw [maskPopcount_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : mask.testBit b = true
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn),
        Finset.card_insert_of_notMem (by simp)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hb),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hb), Nat.add_zero]

/-- Soundness of sparse bitmask covering: if every pair `(i, j)` with `i, j < P` and
`blockEntry n P A i j = true` satisfies `rowMask.testBit i = true` and `colMask.testBit j = true`,
then `(blockMatrix n P A).rank ≤ min (maskPopcount rowMask P) (maskPopcount colMask P)`. -/
theorem rank_blockMatrix_le_min_of_bitmasks {n P A : ℕ}
    (rowMask colMask : ℕ)
    (hcov : ∀ i j : ℕ, i < P → j < P → blockEntry n P A i j = true →
      rowMask.testBit i = true ∧ colMask.testBit j = true) :
    (blockMatrix n P A).rank ≤ min (maskPopcount rowMask P) (maskPopcount colMask P) := by
  rw [maskPopcount_eq_card, maskPopcount_eq_card, ← popcount_fin_eq, ← popcount_fin_eq]
  let S_r : Finset (Fin P) := Finset.univ.filter fun i : Fin P ↦ rowMask.testBit i.1
  let S_c : Finset (Fin P) := Finset.univ.filter fun j : Fin P ↦ colMask.testBit j.1
  have hr1 : (blockMatrix n P A).rank ≤ S_r.card := by
    refine Matrix.rank_le_card_of_support_subset _ S_r ?_
    intro i hi
    rw [Function.mem_support] at hi
    have hnz : ∃ j : Fin P, blockMatrix n P A i j ≠ 0 := by
      by_contra hno; push Not at hno
      apply hi; ext j; exact hno j
    rcases hnz with ⟨j, hj⟩
    have hbe : blockEntry n P A i.1 j.1 = true := by
      rw [blockMatrix_apply] at hj
      cases hb : blockEntry n P A i.1 j.1
      · simp [hb] at hj
      · rfl
    change i ∈ S_r
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hcov i.1 j.1 i.2 j.2 hbe).1⟩
  have hr2 : (blockMatrix n P A).rank ≤ S_c.card := by
    rw [← Matrix.rank_transpose]
    refine Matrix.rank_le_card_of_support_subset _ S_c ?_
    intro j hj
    rw [Function.mem_support] at hj
    have hnz : ∃ i : Fin P, (blockMatrix n P A)ᵀ j i ≠ 0 := by
      by_contra hno; push Not at hno
      apply hj; ext i; exact hno i
    rcases hnz with ⟨i, hj'⟩
    have hbe : blockEntry n P A i.1 j.1 = true := by
      rw [Matrix.transpose_apply, blockMatrix_apply] at hj'
      cases hb : blockEntry n P A i.1 j.1
      · simp [hb] at hj'
      · rfl
    change j ∈ S_c
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hcov i.1 j.1 i.2 j.2 hbe).2⟩
  exact le_min hr1 hr2

/-- Equivalence between `maskPopcountAt mask off B` and
`maskPopcount ((mask / 2 ^ off) % 2 ^ B) B`. -/
theorem maskPopcountAt_eq (mask off B : ℕ) :
    maskPopcountAt mask off B = maskPopcount ((mask / 2 ^ off) % 2 ^ B) B := by
  have haux : ∀ k ≤ B,
      maskPopcountAt mask off k = maskPopcount ((mask / 2 ^ off) % 2 ^ B) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [maskPopcountAt_succ, maskPopcount_succ, ih (Nat.le_of_succ_le hk)]
      congr 1
      have htb : ((mask / 2 ^ off) % 2 ^ B).testBit k = mask.testBit (off + k) := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
          decide_eq_true (Nat.lt_of_succ_le hk), Bool.true_and, Nat.add_comm]
      rw [htb]
  exact haux B le_rfl

/-- Equivalence between `packedBlockRankBound` and `blockRankBound` on packed slices. -/
theorem packedBlockRankBound_eq (P colShift : ℕ) (tblAt offAt : ℕ → ℕ) (A : ℕ) :
    packedBlockRankBound P colShift tblAt offAt A =
      blockRankBound P
        (fun a ↦ (tblAt a / 2 ^ offAt a) % 2 ^ P)
        (fun a ↦ (tblAt a / 2 ^ (offAt a + colShift)) % 2 ^ P) A := by
  simp only [packedBlockRankBound_def, blockRankBound_def, maskPopcountAt_eq]

private lemma allBitsInList_eq_true_iff (mask off : ℕ) (lst : List ℕ) (B : ℕ) :
    allBitsInList mask off lst B = true ↔
      ∀ k < B, mask.testBit (off + k) = true → k ∈ lst := by
  induction B with
  | zero => simp [allBitsInList_zero]
  | succ b ih =>
    rw [allBitsInList_succ, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem, ih]
    constructor
    · rintro ⟨hrec, hcur⟩ k hk htb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hrec k hlt htb
      · rcases hcur with hfalse | hmem
        · exact absurd htb (by rw [hfalse]; decide)
        · exact hmem
    · intro h
      refine ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), ?_⟩
      by_cases htb : mask.testBit (off + b) = true
      · exact Or.inr (h b (Nat.lt_succ_self b) htb)
      · exact Or.inl (Bool.eq_false_iff.mpr htb)

/-- Extraction of entrywise bitmask coverage from `checkPackedHalfSparseChunk`. -/
theorem cov_of_checkPackedHalfSparseChunk
    {n P half dS d2 d1 colShift : ℕ}
    (tblAt offAt : ℕ → ℕ)
    (hn : n ≤ 13) (hd2 : 1 ≤ d2) (hdS : dS ≤ d2) (hP : P = 2 ^ d2) (hPle : P ≤ 128)
    (hd1 : n * (P - 1) < 2 ^ d1) (hhalf : half ≤ n * (P - 1))
    (hchunks : ∀ sHi : ℕ, sHi < 2 ^ (d2 - dS) →
      checkPackedHalfSparseChunk n P half dS d2 d1 colShift tblAt offAt sHi = true) :
    ∀ A ≤ half, ∀ i j : ℕ, i < P → j < P → blockEntry n P A i j = true →
      (tblAt A).testBit (offAt A + i) = true ∧
        (tblAt A).testBit (offAt A + colShift + j) = true := by
  intro A hAle i j hi hj hbe
  have hA_W : A ≤ n * (P - 1) := hAle.trans hhalf
  have hcf := (blockEntry_eq_true_iff_coeff hd2 hP hPle hn hA_W hi hj).mp hbe
  obtain ⟨hij, hcal2, _, hcal1⟩ :=
    (coeff_bchDiffPoly_pow_eq_one_iff hd2 hP _ _ _ _).mp hcf.2.2
  let s := i + j
  have hs_lt : s < P := by dsimp [s]; omega
  let sHi := s / 2 ^ dS
  let sLo := s % 2 ^ dS
  have hpowS_pos : 0 < 2 ^ dS := Nat.two_pow_pos dS
  have hsHi_lt : sHi < 2 ^ (d2 - dS) := by
    have hmul : 2 ^ dS * 2 ^ (d2 - dS) = P := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hdS, hP]
    exact Nat.div_lt_of_lt_mul (by rw [hmul]; exact hs_lt)
  have hchk := hchunks sHi hsHi_lt
  rw [checkPackedHalfSparseChunk_def, pow2Fast_eq] at hchk
  have hsLo_lt : sLo < 2 ^ dS := Nat.mod_lt s hpowS_pos
  have hsLo_cal : Nat.CarrylessAddLe sLo 0 (2 ^ dS - 1) := by
    rw [Nat.carrylessAddLe_zero_right]
    intro b hb
    have hblt : b < dS := by
      by_contra hge
      have hpow : 2 ^ dS ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hsLo_lt hpow)] at hb
      exact Bool.noConfusion hb
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hblt
  have hs_eq : sHi * 2 ^ dS + sLo = s := by
    rw [Nat.mul_comm sHi _, Nat.div_add_mod s (2 ^ dS)]
  have hall_s := allSubmasks_true hchk hsLo_lt hsLo_cal
  change allSubmasks (sHi * 2 ^ dS + sLo)
      (fun i2 ↦ allSubmasks (n * (P - 1 - (sHi * 2 ^ dS + sLo)))
        (fun i1 ↦ if Nat.ble (i1 + n * i2) half then
            (tblAt (i1 + n * i2)).testBit (offAt (i1 + n * i2) + i2) &&
              (tblAt (i1 + n * i2)).testBit
                (offAt (i1 + n * i2) + colShift + (sHi * 2 ^ dS + sLo - i2))
          else true) d1 0) d2 0 = true at hall_s
  rw [hs_eq] at hall_s
  have hi_lt : i < 2 ^ d2 := hP ▸ hi
  have hall_i := allSubmasks_true hall_s hi_lt hcal2
  have hi1_lt : A - n * i < 2 ^ d1 :=
    lt_of_le_of_lt ((Nat.sub_le A (n * i)).trans hA_W) hd1
  have hrem_tot : n * (P - 1 - i - j) = n * (P - 1 - s) := by
    congr 1; omega
  rw [hrem_tot] at hcal1
  have hall_i1 := allSubmasks_true hall_i hi1_lt hcal1
  change (if Nat.ble (A - n * i + n * i) half then
      (tblAt (A - n * i + n * i)).testBit (offAt (A - n * i + n * i) + i) &&
        (tblAt (A - n * i + n * i)).testBit
          (offAt (A - n * i + n * i) + colShift + (s - i))
    else true) = true at hall_i1
  have hA_eq : A - n * i + n * i = A := Nat.sub_add_cancel hcf.1
  rw [hA_eq, ite_eq_left_iff.mpr (fun hn_ble ↦ absurd (Nat.ble_eq.mpr hAle) hn_ble),
    Bool.and_eq_true] at hall_i1
  have hj_eq : s - i = j := by omega
  rwa [hj_eq] at hall_i1

private lemma uniqueNodup_iff_nodup (l : List ℕ) : uniqueNodup l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [uniqueNodup_nil]
  | cons x xs ih =>
    rw [uniqueNodup_cons, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    simp

private lemma listSubset_iff (sub sup : List ℕ) :
    listSubset sub sup = true ↔ ∀ x ∈ sub, x ∈ sup := by
  simp [listSubset_def, List.all_eq_true]

private lemma foldl_xor_eq_sum_zmod2 (n P A j : ℕ) (bs : List ℕ) (hbs : bs.Nodup) :
    (if bs.foldl (fun acc b ↦ acc != blockEntry n P A b j) false = true then (1 : ZMod 2)
        else 0) =
      ∑ b ∈ bs.toFinset, if blockEntry n P A b j = true then (1 : ZMod 2) else 0 := by
  have hfold : ∀ (init : Bool) (xs : List ℕ), xs.Nodup →
      (if xs.foldl (fun acc b ↦ acc != blockEntry n P A b j) init = true then (1 : ZMod 2)
          else 0) =
        (if init = true then (1 : ZMod 2) else 0) +
          ∑ b ∈ xs.toFinset, if blockEntry n P A b j = true then (1 : ZMod 2) else 0 := by
    intro init xs hnd
    induction xs generalizing init with
    | nil => simp only [List.foldl_nil, List.toFinset_nil, Finset.sum_empty, add_zero]; rfl
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have hx_not : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hnd.1
      rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons, Finset.sum_insert hx_not]
      have hxor : (if (init != blockEntry n P A x j) = true then (1 : ZMod 2) else 0) =
          (if init = true then (1 : ZMod 2) else 0) +
            (if blockEntry n P A x j = true then (1 : ZMod 2) else 0) := by
        cases init <;> cases blockEntry n P A x j <;> decide
      rw [hxor]
      ring
  have hres := hfold false bs hbs
  simpa using hres

private lemma checkXorColsList_eq_true (n P A i : ℕ) (bs : List ℕ) (hbs : bs.Nodup)
    (cols : List ℕ) (hchk : checkXorColsList n P A i bs cols = true) :
    ∀ j ∈ cols,
      (if blockEntry n P A i j = true then (1 : ZMod 2) else 0) =
        ∑ b ∈ bs.toFinset, if blockEntry n P A b j = true then (1 : ZMod 2) else 0 := by
  induction cols with
  | nil => intro j hj; simp at hj
  | cons c cs ih =>
    rw [checkXorColsList_cons, Bool.and_eq_true] at hchk
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hjcs
    · have h1 := hchk.1
      rw [beq_iff_eq] at h1
      rw [← foldl_xor_eq_sum_zmod2 n P A j bs hbs, h1]
    · exact ih hchk.2 j hjcs

/-- Soundness of explicit `ZMod 2` row-basis / XOR-elimination certificates `checkBasisBlock`:
if `checkBasisBlock n P A rk actR actC basis certs = true` and every nonzero entry `(i, j)` of
`blockMatrix n P A` satisfies `i.1 ∈ actR` and `j.1 ∈ actC`, then
`(blockMatrix n P A).rank ≤ rk`. -/
theorem rank_blockMatrix_le_of_checkBasisBlock {n P A rk : ℕ}
    {actR actC basis : List ℕ} {certs : List (ℕ × List ℕ)}
    (hchk : checkBasisBlock n P A rk actR actC basis certs = true)
    (hsubR : ∀ i j : Fin P, blockMatrix n P A i j ≠ 0 → i.1 ∈ actR ∧ j.1 ∈ actC) :
    (blockMatrix n P A).rank ≤ rk := by
  have h1 := hchk
  rw [checkBasisBlock_def, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h1
  rcases h1 with ⟨⟨⟨⟨⟨hlen, hndR⟩, hndC⟩, hbas_sub⟩, hactR⟩, hcerts⟩
  have hrk : basis.length = rk := Nat.eq_of_beq_eq_true hlen
  have hbas_sub' : ∀ b ∈ basis, b ∈ actR := (listSubset_iff basis actR).mp hbas_sub
  rw [List.all_eq_true] at hactR hcerts
  let basRows : Finset (Fin P) := Finset.univ.filter fun b : Fin P ↦ b.1 ∈ basis
  have hbas_card : basRows.card ≤ basis.length := by
    calc basRows.card
        = (basRows.image (fun x : Fin P ↦ x.1)).card :=
            (Finset.card_image_of_injOn (fun x _ y _ h ↦ Fin.ext h)).symm
      _ ≤ basis.toFinset.card := by
            refine Finset.card_le_card fun k hk ↦ ?_
            rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
            simp only [basRows, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact List.mem_toFinset.mpr hx
      _ ≤ basis.length := List.toFinset_card_le basis
  have hspan_row : ∀ i : Fin P, ∃ cs : Finset (Fin P), cs ⊆ basRows ∧
      ∀ j : Fin P, blockMatrix n P A i j = ∑ b ∈ cs, blockMatrix n P A b j := by
    intro i
    by_cases hi_nz : ∃ j : Fin P, blockMatrix n P A i j ≠ 0
    · rcases hi_nz with ⟨j₀, hj₀⟩
      have hi_act : i.1 ∈ actR := (hsubR i j₀ hj₀).1
      have hcov_i := hactR i.1 hi_act
      rw [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hcov_i
      rcases hcov_i with hbas_i | ⟨p, hp_mem, hp_eq⟩
      · refine ⟨{i}, Finset.singleton_subset_iff.mpr (by
          simp only [basRows, Finset.mem_filter, Finset.mem_univ, true_and]; exact hbas_i), ?_⟩
        intro j
        rw [Finset.sum_singleton]
      · have hp_i : p.1 = i.1 := Nat.eq_of_beq_eq_true hp_eq
        have hpc := hcerts p hp_mem
        rw [Bool.and_eq_true, Bool.and_eq_true] at hpc
        rcases hpc with ⟨⟨hp_nd, hp_sub⟩, hp_xor⟩
        have hp_nd' : p.2.Nodup := (uniqueNodup_iff_nodup p.2).mp hp_nd
        have hp_sub' : ∀ b ∈ p.2, b ∈ basis := (listSubset_iff p.2 basis).mp hp_sub
        have hcol := checkXorColsList_eq_true n P A p.1 p.2 hp_nd' actC hp_xor
        let cs : Finset (Fin P) := Finset.univ.filter fun b : Fin P ↦ b.1 ∈ p.2
        have hcs_sub : cs ⊆ basRows := by
          intro b hb
          simp only [cs, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp only [basRows, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hp_sub' b.1 hb
        refine ⟨cs, hcs_sub, fun j ↦ ?_⟩
        by_cases hj_nz : ∃ i' : Fin P, blockMatrix n P A i' j ≠ 0
        · rcases hj_nz with ⟨i', hi'⟩
          have hj_act : j.1 ∈ actC := (hsubR i' j hi').2
          have hcol_j := hcol j.1 hj_act
          rw [hp_i] at hcol_j
          have hsum_eq :
              (∑ b ∈ p.2.toFinset, if blockEntry n P A b j.1 = true then (1 : ZMod 2) else 0) =
                ∑ b ∈ cs, blockMatrix n P A b j := by
            have hleft_sub :
                ∀ b ∈ p.2.toFinset,
                  (if blockEntry n P A b j.1 = true then (1 : ZMod 2) else 0) ≠ 0 →
                  ∃ x ∈ cs, x.1 = b := by
              intro b hb hbnz
              have hbe : blockEntry n P A b j.1 = true := by
                cases hc : blockEntry n P A b j.1
                · simp [hc] at hbnz
                · rfl
              have hbp_lt : b < P := by
                rw [blockEntry_def, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                  Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hbe
                omega
              refine ⟨⟨b, hbp_lt⟩, ?_, rfl⟩
              simp only [cs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact List.mem_toFinset.mp hb
            have h1 : (∑ b ∈ p.2.toFinset,
                  if blockEntry n P A b j.1 = true then (1 : ZMod 2) else 0) =
                ∑ b ∈ cs.image (fun x : Fin P ↦ x.1),
                  if blockEntry n P A b j.1 = true then (1 : ZMod 2) else 0 := by
              symm
              refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
              · intro b hb
                rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
                simp only [cs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                exact List.mem_toFinset.mpr hx
              · intro b hb
                rw [Finset.mem_sdiff] at hb
                by_contra hnz
                obtain ⟨x, hx, rfl⟩ := hleft_sub b hb.1 hnz
                exact hb.2 (Finset.mem_image_of_mem _ hx)
              · intro _ _; rfl
            rw [h1, Finset.sum_image (fun x _ y _ h ↦ Fin.ext h)]
            simp only [blockMatrix_apply]
          rw [blockMatrix_apply, hcol_j, hsum_eq]
        · push Not at hj_nz
          rw [hj_nz i]
          symm
          exact Finset.sum_eq_zero fun b _ ↦ hj_nz b
    · push Not at hi_nz
      refine ⟨∅, Finset.empty_subset _, fun j ↦ ?_⟩
      rw [hi_nz j, Finset.sum_empty]
  have hsub_mat : ∃ (B : Matrix (Fin P) basRows (ZMod 2)),
      B * (blockMatrix n P A).submatrix Subtype.val id = blockMatrix n P A := by
    choose cs hcs_sub hcs_eq using hspan_row
    let B : Matrix (Fin P) basRows (ZMod 2) :=
      Matrix.of fun i b ↦ if b.1 ∈ cs i then 1 else 0
    refine ⟨B, ?_⟩
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    calc ∑ b : basRows, (if b.1 ∈ cs i then (1 : ZMod 2) else 0) * blockMatrix n P A b.1 j
        = ∑ b ∈ Finset.univ.filter (fun b : basRows ↦ b.1 ∈ cs i),
            blockMatrix n P A b.1 j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ b ∈ cs i, blockMatrix n P A b j := by
          refine Finset.sum_bij (fun b _ ↦ b.1) ?_ ?_ ?_ ?_
          · intro b hb; exact (Finset.mem_filter.mp hb).2
          · intro b₁ _ b₂ _ h; exact Subtype.ext h
          · intro b hb
            exact ⟨⟨b, hcs_sub i hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
          · intro _ _; rfl
      _ = blockMatrix n P A i j := (hcs_eq i j).symm
  rcases hsub_mat with ⟨B, hB⟩
  calc (blockMatrix n P A).rank
      = (B * (blockMatrix n P A).submatrix Subtype.val id).rank := by rw [hB]
    _ ≤ ((blockMatrix n P A).submatrix Subtype.val id).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card basRows := Matrix.rank_le_card_height _
    _ = basRows.card := Fintype.card_coe basRows
    _ ≤ basis.length := hbas_card
    _ = rk := hrk

private lemma sumNat_eq_sum_range (f : ℕ → ℕ) (N : ℕ) :
    sumNat f N = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp [sumNat_zero]
  | succ n ih => rw [sumNat_succ, ih, Finset.sum_range_succ]

private lemma checkCertsBitCover_eq_true_iff (half P colShift : ℕ) (tblAt offAt : ℕ → ℕ)
    (certList : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × List ℕ))) :
    checkCertsBitCover half P colShift tblAt offAt certList = true ↔
      ∀ b ∈ certList, b.1 ≤ half ∧
        allBitsInList (tblAt b.1) (offAt b.1) b.2.2.1 P = true ∧
        allBitsInList (tblAt b.1) (offAt b.1 + colShift) b.2.2.2.1 P = true := by
  change (certList.all fun b ↦ Nat.ble b.1 half &&
      allBitsInList (tblAt b.1) (offAt b.1) b.2.2.1 P &&
      allBitsInList (tblAt b.1) (offAt b.1 + colShift) b.2.2.2.1 P) = true ↔ _
  rw [List.all_eq_true]
  refine forall₂_congr fun b _ ↦ ?_
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, and_assoc]

/-- Master certificate-verification bridge for `polyRank (bchDiffPoly n ^ (P - 1)) < 4 ^ t`:
combines packed sparse-mask verification (`checkPackedHalfSparseChunk`), baseline packed popcount
bounds (`packedBlockRankBound`), optional `checkBasisBlock` certificates (`certList`), and a
verified total sum `< 2 ^ (2 * t - 1)` (checked via `sumNat`) into
`polyRank (bchDiffPoly n ^ (P - 1)) < 4 ^ t`. -/
theorem polyRank_bchDiffPoly_lt_of_packed_certs {n P t dS d1 colShift : ℕ}
    (tblAt offAt : ℕ → ℕ)
    (certList : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × List ℕ)))
    (hn1 : 1 ≤ n) (hn : n ≤ 13) (ht : 1 ≤ t) (hdS : dS ≤ t) (hP : P = 2 ^ t)
    (hPle : P ≤ 128) (hd1 : n * (P - 1) < 2 ^ d1)
    (hchunks : ∀ sHi : ℕ, sHi < 2 ^ (t - dS) →
      checkPackedHalfSparseChunk n P (n * (P - 1) / 2) dS t d1 colShift tblAt offAt sHi = true)
    (hcerts_ok : certList.all (fun b ↦
      checkBasisBlock n P b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true)
    (hcerts_cov : checkCertsBitCover (n * (P - 1) / 2) P colShift tblAt offAt certList = true)
    (hsum : 2 * sumNat (fun A ↦
      match certList.find? (fun b ↦ b.1 == A) with
      | some b => min (packedBlockRankBound P colShift tblAt offAt A) b.2.1
      | none => packedBlockRankBound P colShift tblAt offAt A) (n * (P - 1) / 2 + 1) < 4 ^ t) :
    polyRank (bchDiffPoly n ^ (P - 1)) < 4 ^ t := by
  let half := n * (P - 1) / 2
  have hcov := cov_of_checkPackedHalfSparseChunk tblAt offAt hn ht hdS hP hPle hd1
    (Nat.div_le_self _ 2) hchunks
  have hbase_rk : ∀ A ≤ half,
      (blockMatrix n P A).rank ≤ packedBlockRankBound P colShift tblAt offAt A := by
    intro A hAle
    rw [packedBlockRankBound_eq]
    refine rank_blockMatrix_le_min_of_bitmasks _ _ fun i j hi hj hbe ↦ ?_
    have htb := hcov A hAle i j hi hj hbe
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_div_two_pow, decide_eq_true hi, decide_eq_true hj, Bool.true_and,
      Bool.true_and, Nat.add_comm i, Nat.add_comm j]
    exact htb
  have hcerts_cov' := (checkCertsBitCover_eq_true_iff half P colShift tblAt offAt certList).mp
    hcerts_cov
  have hterm : ∀ A ∈ Finset.range (half + 1),
      (blockMatrix n P A).rank ≤
        match certList.find? (fun b ↦ b.1 == A) with
        | some b => min (packedBlockRankBound P colShift tblAt offAt A) b.2.1
        | none => packedBlockRankBound P colShift tblAt offAt A := by
    intro A hA
    have hAle : A ≤ half := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
    cases hfind : certList.find? (fun b ↦ b.1 == A) with
    | none => exact hbase_rk A hAle
    | some b =>
      have hb_mem : b ∈ certList := List.mem_of_find?_eq_some hfind
      have hb_A : b.1 = A := Nat.eq_of_beq_eq_true
        (List.find?_some (p := fun x : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × List ℕ) ↦
          x.1 == A) hfind)
      have hchk := (List.all_eq_true.mp hcerts_ok) b hb_mem
      rcases hcerts_cov' b hb_mem with ⟨hb_le, hb_R', hb_C'⟩
      have hb_R := (allBitsInList_eq_true_iff (tblAt b.1) (offAt b.1) b.2.2.1 P).mp hb_R'
      have hb_C :=
        (allBitsInList_eq_true_iff (tblAt b.1) (offAt b.1 + colShift) b.2.2.2.1 P).mp hb_C'
      have hrk_b : (blockMatrix n P A).rank ≤ b.2.1 := by
        subst hb_A
        refine rank_blockMatrix_le_of_checkBasisBlock hchk fun i j hnz ↦ ?_
        have hbe : blockEntry n P b.1 i.1 j.1 = true := by
          rw [blockMatrix_apply] at hnz
          cases hb : blockEntry n P b.1 i.1 j.1
          · simp [hb] at hnz
          · rfl
        have htb := hcov b.1 hb_le i.1 j.1 i.2 j.2 hbe
        exact ⟨hb_R i.1 i.2 htb.1, hb_C j.1 j.2 htb.2⟩
      exact le_min (hbase_rk A hAle) hrk_b
  rw [sumNat_eq_sum_range] at hsum
  calc polyRank (bchDiffPoly n ^ (P - 1))
      ≤ 2 * ∑ A ∈ Finset.range (n * (P - 1) / 2 + 1), (blockMatrix n P A).rank :=
        polyRank_bchDiffPoly_le hn1 hn ht hP hPle
    _ ≤ 2 * ∑ A ∈ Finset.range (n * (P - 1) / 2 + 1),
          (match certList.find? (fun b ↦ b.1 == A) with
          | some b => min (packedBlockRankBound P colShift tblAt offAt A) b.2.1
          | none => packedBlockRankBound P colShift tblAt offAt A) :=
        Nat.mul_le_mul_left 2 (Finset.sum_le_sum hterm)
    _ < 4 ^ t := hsum

end Papers.arxiv_2310_04820
