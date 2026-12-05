/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2310_12519.InvFactorCRT

import Mathlib.Data.Nat.Prime.Int

/-!
# Small-Dimension Sublattice Classes in Dimensions 2 and 3

Explicit Smith normal form evaluations and unimodular equivalence class counts for sublattices of
full Euclidean lattices in dimensions $n = 2$ and $n = 3$ (`arXiv:2310.12519v1`, Section 3):

1. **$p$-adic valuation bounds and small-order minor determinant GCDs**: characterizes vanishing of
   a nonnegative reduced HNF entry $0 \le h < p^{r_2}$ via `emultiplicity`, and expresses
   `Matrix.minorGcdAt 1` and the $3 \times 3$ case of `Matrix.minorGcdAt 2` in terms of entries and
   $2 \times 2$ cofactor submatrices.
2. **Dimension-2 HNF-to-SNF reduction and prime-power class counting**: evaluates the invariant
   factors and Smith normal form of any $H \in \mathrm{HNF}_2(p^r)$, proves
   $f_{(t, r - t)}(p) = p^{r - 2t} + p^{r - 2t - 1}$ for $2t < r$ and $f_{(r/2, r/2)}(p) = 1$ for
   $2t = r$ (together with uniqueness of the scalar sublattice $(p^{r/2})\Lambda$ in
   $\mathcal{S}_{(r/2, r/2)}(p)$ when $r$ is even), establishes
   $f_2(p^r) = \sum_{2t \le r} f_{(t, r-t)}(p) = \sum_{k=0}^r p^k$, and deduces the general
   composite product formula for $f(m_1, m_2)$.
3. **Dimension-3 HNF-to-SNF reduction**: evaluates all nine $2 \times 2$ cofactor minors of
   $H \in \mathrm{HNF}_3(p^r)$, proves $D_1(H) = p^s$ and $D_2(H) = p^t$ for the $p$-adic valuation
   minima $s$ and $t$, deduces $s \le t - s \le r - t$, and identifies the invariant factors
   $(p^s, p^{t - s}, p^{r - t})$ of both $H$ and the corresponding sublattice of a $3$-dimensional
   lattice.

## Main declarations

* `Int.le_emultiplicity_iff_eq_zero_of_lt_pow`,
  `Matrix.HNFSet.le_emultiplicity_apply_zero_one_iff`, `Matrix.minorGcdAt_one`,
  `Matrix.minorGcdAt_two_fin_three`.
* `ZLattice.PartitionTuple.castDim`, `ZLattice.intPrimePowerClassCount_castDim`,
  `ZLattice.partitionTupleFinTwo`, `ZLattice.partitionTupleTwoEquiv`,
  `ZLattice.partitionTupleFinThree`.
* `Matrix.HNFSet.add_diag_exp_eq_fin_two`, `Matrix.HNFSet.two_mul_min_exp_le_fin_two`,
  `Matrix.HNFSet.minorGcdAt_one_fin_two`, `Matrix.HNFSet.invariantFactor_zero_fin_two`,
  `Matrix.HNFSet.invariantFactor_one_fin_two`, `Matrix.HNFSet.snfMatrix_fin_two`,
  `ZLattice.Sublattice.invariantFactor_fin_two`, `ZLattice.Sublattice.mem_primePowerClass_fin_two`.
* `Matrix.hnfSetTwoPrimePowEquiv`, `ZLattice.intPrimePowerClassCount_partitionTupleFinTwo`,
  `ZLattice.intPrimePowerClassCount_partitionTupleFinTwo_of_lt`,
  `ZLattice.intPrimePowerClassCount_partitionTupleFinTwo_of_eq`,
  `ZLattice.primePowerClassCount_partitionTupleFinTwo`,
  `ZLattice.primePowerClassCount_partitionTupleFinTwo_of_lt`,
  `ZLattice.primePowerClassCount_partitionTupleFinTwo_of_eq`,
  `ZLattice.primePowerClassCount_half_of_even`, `ZLattice.scalarSublattice`,
  `ZLattice.uniquePrimePowerClassOfTwoMulEq`, `ZLattice.uniquePrimePowerClassHalfOfEven`,
  `ZLattice.toSubmodule_eq_smul_of_mem_primePowerClass_half`,
  `ZLattice.intSublatticeCount_two_prime_pow`, `ZLattice.sublatticeCount_prime_pow_fin_two`,
  `ZLattice.sublatticeCount_eq_sum_primePowerClassCount_fin_two`,
  `ZLattice.sublatticeCount_eq_sum_invFactorClassCount_fin_two`.
* `ZLattice.intInvFactorClassCount_fin_two_distinctPrimes`,
  `ZLattice.invFactorClassCount_fin_two_distinctPrimes`,
  `ZLattice.invFactorClassCount_eq_prod_distinctPrimes_fin_two`,
  `ZLattice.invFactorClassCount_fin_two_ne_unindexed_prod`.
* `Matrix.hnfThreeFirstExp`, `Matrix.hnfThreeSecondExp`, `Matrix.HNFSet.add_diag_exp_eq_fin_three`,
  `Matrix.HNFSet.det_submatrix_succAbove_fin_three`, `Matrix.HNFSet.minorGcdAt_one_fin_three`,
  `Matrix.HNFSet.minorGcdAt_two_fin_three`, `Matrix.HNFSet.exp_chain_fin_three`,
  `Matrix.HNFSet.invariantFactor_zero_fin_three`, `Matrix.HNFSet.invariantFactor_one_fin_three`,
  `Matrix.HNFSet.invariantFactor_two_fin_three`, `Matrix.HNFSet.snfMatrix_fin_three`,
  `ZLattice.Sublattice.invariantFactor_fin_three`,
  `ZLattice.Sublattice.mem_primePowerClass_fin_three`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 221–300):
* Valuation convention and reduced-entry vanishing remark (lines 225, 237):
  `Int.le_emultiplicity_iff_eq_zero_of_lt_pow`,
  `Matrix.HNFSet.le_emultiplicity_apply_zero_one_iff`.
* Dimension $n = 2$ HNF-to-SNF reduction (lines 227–239):
  `Matrix.HNFSet.two_mul_min_exp_le_fin_two`, `Matrix.HNFSet.invariantFactor_zero_fin_two`,
  `Matrix.HNFSet.invariantFactor_one_fin_two`, `Matrix.HNFSet.snfMatrix_fin_two`,
  `ZLattice.Sublattice.invariantFactor_fin_two`, `ZLattice.Sublattice.mem_primePowerClass_fin_two`.
* Theorem `\label{thm:3.1}` and class-sum remark (lines 241–270):
  `ZLattice.intPrimePowerClassCount_partitionTupleFinTwo`,
  `ZLattice.primePowerClassCount_partitionTupleFinTwo`,
  `ZLattice.primePowerClassCount_partitionTupleFinTwo_of_lt`,
  `ZLattice.primePowerClassCount_partitionTupleFinTwo_of_eq`,
  `ZLattice.primePowerClassCount_half_of_even`, `ZLattice.uniquePrimePowerClassHalfOfEven`,
  `ZLattice.toSubmodule_eq_smul_of_mem_primePowerClass_half`,
  `ZLattice.sublatticeCount_prime_pow_fin_two`,
  `ZLattice.sublatticeCount_eq_sum_primePowerClassCount_fin_two`,
  `ZLattice.sublatticeCount_eq_sum_invFactorClassCount_fin_two`.
* Corollary `\label{cor:3.1}` (lines 275–276):
  `ZLattice.intInvFactorClassCount_fin_two_distinctPrimes`,
  `ZLattice.invFactorClassCount_fin_two_distinctPrimes`,
  `ZLattice.invFactorClassCount_eq_prod_distinctPrimes_fin_two`.
* Theorem `\label{thm:3.2}` and $2 \times 2$ cofactor minors (lines 281–297):
  `Matrix.HNFSet.det_submatrix_succAbove_fin_three`, `Matrix.HNFSet.minorGcdAt_one_fin_three`,
  `Matrix.HNFSet.minorGcdAt_two_fin_three`, `Matrix.HNFSet.exp_chain_fin_three`,
  `Matrix.HNFSet.snfMatrix_fin_three`, `ZLattice.Sublattice.invariantFactor_fin_three`,
  `ZLattice.Sublattice.mem_primePowerClass_fin_three`.

## Formalization notes

* In Corollary `\label{cor:3.1}` (line 276 of `arXiv:2310.12519v1`), the product factor is written
  $p^{r_k - 2t_k} + p^{r_k - 2t_k - 1}$ with the subscript $k$ omitted on the prime base $p_k$.
  `ZLattice.intInvFactorClassCount_fin_two_distinctPrimes`,
  `ZLattice.invFactorClassCount_fin_two_distinctPrimes`, and
  `ZLattice.invFactorClassCount_eq_prod_distinctPrimes_fin_two` use the indexed prime `p k`, and
  `ZLattice.invFactorClassCount_fin_two_ne_unindexed_prod` exhibits a concrete $2$-dimensional
  counterexample (`p = ![2, 3]`, `r = ![1, 1]`, `t = ![0, 0]`, $f(1, 6) = 12$) showing that no
  single unindexed integer $p$ yields the true count.
-/

@[expose] public section

namespace Papers.arxiv_2310_12519

open Finset
open scoped _root_.Matrix Pointwise

/-! ## Valuation Preliminaries and Small-Order Minor Determinant GCDs -/

/-- For a nonnegative integer `h < p ^ r₂`, the extended multiplicity `emultiplicity (p : ℤ) h` is
at least `r₂` if and only if `h = 0`. -/
theorem Int.le_emultiplicity_iff_eq_zero_of_lt_pow {p r₂ : ℕ} {h : ℤ}
    (h0 : 0 ≤ h) (hlt : h < (p : ℤ) ^ r₂) :
    (r₂ : ℕ∞) ≤ emultiplicity (p : ℤ) h ↔ h = 0 := by
  rw [← pow_dvd_iff_le_emultiplicity]
  refine ⟨fun hdvd ↦ ?_, fun hzero ↦ hzero ▸ dvd_zero _⟩
  by_contra hne
  exact hlt.not_ge (Int.le_of_dvd (lt_of_le_of_ne h0 (Ne.symm hne)) hdvd)

private lemma finset_gcd_natAbs_eq_prime_pow {ι : Type*} {p : ℕ} (hp : p.Prime)
    (S : Finset ι) (f : ι → ℤ) {m : ℕ} (hex : ∃ i₀ ∈ S, ∃ R : ℕ, (f i₀).natAbs = p ^ R)
    (hinf : (S.inf fun i ↦ emultiplicity (p : ℤ) (f i)) = (m : ℕ∞)) :
    (S.gcd fun i ↦ (f i).natAbs) = p ^ m := by
  have hdvd_iff : ∀ (k : ℕ) (x : ℤ), p ^ k ∣ x.natAbs ↔ (k : ℕ∞) ≤ emultiplicity (p : ℤ) x :=
    fun k x ↦ by rw [← Int.ofNat_dvd_left, Nat.cast_pow, pow_dvd_iff_le_emultiplicity]
  refine Nat.dvd_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀, R, hR⟩ := hex
    obtain ⟨k, _, hg⟩ := (Nat.dvd_prime_pow hp).mp
      (hR ▸ Finset.gcd_dvd (f := fun i ↦ (f i).natAbs) hi₀)
    rw [hg]
    refine Nat.pow_dvd_pow p (ENat.natCast_le_natCast.mp ?_)
    rw [← hinf]
    exact Finset.le_inf fun i hi ↦ (hdvd_iff k (f i)).mp (hg ▸
      Finset.gcd_dvd (f := fun j ↦ (f j).natAbs) hi)
  · exact Finset.dvd_gcd fun i hi ↦ (hdvd_iff m (f i)).mpr (hinf ▸ Finset.inf_le hi)

namespace Matrix
open _root_.Matrix

/-- For `H ∈ Matrix.HNFSet 2 m` with lower-right diagonal `p ^ r₂`, the upper-right entry `H 0 1`
has `p`-adic valuation at least `r₂` if and only if `H 0 1 = 0`. -/
theorem HNFSet.le_emultiplicity_apply_zero_one_iff {m p r₂ : ℕ} (H : Matrix.HNFSet 2 m)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) :
    (r₂ : ℕ∞) ≤ emultiplicity (p : ℤ) (H.1 0 1) ↔ H.1 0 1 = 0 :=
  Int.le_emultiplicity_iff_eq_zero_of_lt_pow
    ((Matrix.IsRowHNF.nonneg_of_lt H.isRowHNF) (by decide : (0 : Fin 2) < 1))
    (hr₂ ▸ (Matrix.IsRowHNF.lt_diag_of_lt H.isRowHNF) (by decide : (0 : Fin 2) < 1))

/-- The first minor determinant GCD `D₁(M)` of an integer matrix `M` equals the GCD of the
absolute values of all entries of `M`. -/
theorem minorGcdAt_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    (Matrix.minorGcdAt M) 1 = Finset.univ.gcd fun p : Fin m × Fin n ↦ (M p.1 p.2).natAbs := by
  rw [(Matrix.minorGcdAt_eq_gcd_fun M) 1]
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun q _ ↦ ?_) (Finset.dvd_gcd fun p _ ↦ ?_)
  · simpa [Matrix.det_fin_one] using Finset.gcd_dvd
      (f := fun p : (Fin 1 → Fin m) × (Fin 1 → Fin n) ↦ (M.submatrix p.1 p.2).det.natAbs)
      (Finset.mem_univ (fun _ ↦ q.1, fun _ ↦ q.2))
  · simpa [Matrix.det_fin_one] using Finset.gcd_dvd
      (f := fun q : Fin m × Fin n ↦ (M q.1 q.2).natAbs) (Finset.mem_univ (p.1 0, p.2 0))

private lemma exists_succAbove_of_emb_fin_three (f : Fin 2 ↪ Fin 3) :
    ∃ i : Fin 3, (f 0 = i.succAbove 0 ∧ f 1 = i.succAbove 1) ∨
      (f 0 = i.succAbove 1 ∧ f 1 = i.succAbove 0) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, f 0 = a := ⟨f 0, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, f 1 = b := ⟨f 1, rfl⟩
  have hab : a ≠ b := ha ▸ hb ▸ f.injective.ne (by decide)
  rw [ha, hb]
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hab
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hab

/-- For a `3 × 3` integer matrix `M`, the second minor determinant GCD `D₂(M)` equals the GCD of
the absolute values of its nine `2 × 2` cofactor determinants omitting row `i` and column `j`. -/
theorem minorGcdAt_two_fin_three (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (Matrix.minorGcdAt M) 2 =
      Finset.univ.gcd fun p : Fin 3 × Fin 3 ↦
        (M.submatrix p.1.succAbove p.2.succAbove).det.natAbs := by
  set c : Fin 3 × Fin 3 → ℕ := fun p ↦ (M.submatrix p.1.succAbove p.2.succAbove).det.natAbs
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun p _ ↦
    Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix M) p.1.succAbove p.2.succAbove)) ?_
  rw [Matrix.dvd_minorGcdAt_iff]
  intro f g
  obtain ⟨i, hi⟩ := exists_succAbove_of_emb_fin_three f
  obtain ⟨j, hj⟩ := exists_succAbove_of_emb_fin_three g
  have hdet_abs : (M.submatrix f g).det.natAbs = c (i, j) := by
    dsimp only [c]
    rcases hi with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩ <;> rcases hj with ⟨hg0, hg1⟩ | ⟨hg0, hg1⟩
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp [hf0, hf1, hg0, hg1]
    · rw [show (M.submatrix f g).det = -(M.submatrix i.succAbove j.succAbove).det by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp only [submatrix_apply, hf0, hf1, hg0, hg1]; ring, Int.natAbs_neg]
    · rw [show (M.submatrix f g).det = -(M.submatrix i.succAbove j.succAbove).det by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp only [submatrix_apply, hf0, hf1, hg0, hg1]; ring, Int.natAbs_neg]
    · rw [show (M.submatrix f g).det = (M.submatrix i.succAbove j.succAbove).det by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp only [submatrix_apply, hf0, hf1, hg0, hg1]; ring]
  rw [hdet_abs]
  exact Finset.gcd_dvd (Finset.mem_univ (i, j))

end Matrix

/-! ## Small-Dimension Partition Tuples and Dimension Transport -/

namespace ZLattice
open _root_.ZLattice

section SmallPartitions

/-- Transport a `ZLattice.PartitionTuple` along an equality of dimensions. -/
def PartitionTuple.castDim {n₁ n₂ k : ℕ} (h : n₁ = n₂) (α : PartitionTuple n₁ k) :
    PartitionTuple n₂ k :=
  ⟨fun i ↦ α (Fin.cast h.symm i),
    ⟨fun _ _ hij ↦ α.monotone (by simpa using hij), by subst h; simpa using α.sum_eq⟩⟩

/-- Definitional equation unfolding `ZLattice.PartitionTuple.castDim`. -/
theorem PartitionTuple.castDim_def {n₁ n₂ k : ℕ} (h : n₁ = n₂) (α : PartitionTuple n₁ k) :
    α.castDim h = ⟨fun i ↦ α (Fin.cast h.symm i),
      ⟨fun _ _ hij ↦ α.monotone (by simpa using hij), by subst h; simpa using α.sum_eq⟩⟩ := rfl

@[simp]
theorem PartitionTuple.castDim_apply {n₁ n₂ k : ℕ} (h : n₁ = n₂) (α : PartitionTuple n₁ k)
    (i : Fin n₂) : α.castDim h i = α (Fin.cast h.symm i) := rfl

/-- `ZLattice.PartitionTuple.castDim` agrees with dependent substitution `h ▸ α`. -/
theorem PartitionTuple.castDim_eq_rec {n₁ n₂ k : ℕ} (h : n₁ = n₂) (α : PartitionTuple n₁ k) :
    α.castDim h = h ▸ α := by subst h; rfl

/-- `intPrimePowerClassCount` is invariant under `ZLattice.PartitionTuple.castDim`. -/
@[simp]
theorem intPrimePowerClassCount_castDim {n₁ n₂ r : ℕ} (h : n₁ = n₂) (p : ℕ)
    (α : PartitionTuple n₁ r) :
    intPrimePowerClassCount p (α.castDim h) = intPrimePowerClassCount p α := by subst h; rfl

private lemma intInvFactorClassCount_comp_finCast {n₁ n₂ : ℕ} (h : n₁ = n₂) (d : Fin n₂ → ℕ) :
    intInvFactorClassCount (fun i ↦ d (Fin.cast h i)) = intInvFactorClassCount d := by subst h; rfl

/-- The two-part partition `(t, r - t)` of `r` when `2 * t ≤ r`. -/
def partitionTupleFinTwo (t r : ℕ) (ht : 2 * t ≤ r) : PartitionTuple 2 r :=
  ⟨![t, r - t], ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; omega,
    by simp [Fin.sum_univ_two]; omega⟩⟩

/-- Definitional equation unfolding `ZLattice.partitionTupleFinTwo`. -/
theorem partitionTupleFinTwo_def (t r : ℕ) (ht : 2 * t ≤ r) :
    (partitionTupleFinTwo t r ht : Fin 2 → ℕ) = ![t, r - t] := rfl

@[simp]
theorem partitionTupleFinTwo_zero (t r : ℕ) (ht : 2 * t ≤ r) :
    partitionTupleFinTwo t r ht 0 = t := rfl

@[simp]
theorem partitionTupleFinTwo_one (t r : ℕ) (ht : 2 * t ≤ r) :
    partitionTupleFinTwo t r ht 1 = r - t := rfl

/-- Bijection between `ZLattice.PartitionTuple 2 r` and `{t ∈ range (r + 1) // 2 * t ≤ r}`. -/
def partitionTupleTwoEquiv (r : ℕ) :
    PartitionTuple 2 r ≃ {t : ℕ // t ∈ (Finset.range (r + 1)).filter fun t ↦ 2 * t ≤ r} where
  toFun α := ⟨α 0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (α.apply_le 0)), by
      have hsum : α 0 + α 1 = r := by simpa [Fin.sum_univ_two] using α.sum_eq
      have hle : α 0 ≤ α 1 := α.monotone (by decide : (0 : Fin 2) ≤ 1)
      omega⟩⟩
  invFun t := partitionTupleFinTwo t.1 r (Finset.mem_filter.mp t.2).2
  left_inv α := PartitionTuple.ext fun i ↦ by
    have hsum : α 0 + α 1 = r := by simpa [Fin.sum_univ_two] using α.sum_eq
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, partitionTupleFinTwo_one]; omega
  right_inv _ := Subtype.ext rfl

/-- The three-part partition `(s, t - s, r - t)` of `r` when `s ≤ t - s` and `t - s ≤ r - t`. -/
def partitionTupleFinThree (s t r : ℕ) (hs : s ≤ t - s) (ht : t - s ≤ r - t) :
    PartitionTuple 3 r :=
  ⟨![s, t - s, r - t], ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega,
    by simp [Fin.sum_univ_three]; omega⟩⟩

/-- Definitional equation unfolding `ZLattice.partitionTupleFinThree`. -/
theorem partitionTupleFinThree_def (s t r : ℕ) (hs : s ≤ t - s) (ht : t - s ≤ r - t) :
    (partitionTupleFinThree s t r hs ht : Fin 3 → ℕ) = ![s, t - s, r - t] := rfl

@[simp]
theorem partitionTupleFinThree_zero (s t r : ℕ) (hs : s ≤ t - s) (ht : t - s ≤ r - t) :
    partitionTupleFinThree s t r hs ht 0 = s := rfl

@[simp]
theorem partitionTupleFinThree_one (s t r : ℕ) (hs : s ≤ t - s) (ht : t - s ≤ r - t) :
    partitionTupleFinThree s t r hs ht 1 = t - s := rfl

@[simp]
theorem partitionTupleFinThree_two (s t r : ℕ) (hs : s ≤ t - s) (ht : t - s ≤ r - t) :
    partitionTupleFinThree s t r hs ht 2 = r - t := rfl

end SmallPartitions

end ZLattice

/-! ## Dimension 2: HNF-to-SNF Reduction -/

namespace Matrix
open _root_.Matrix

section DimTwoHNFToSNF

private noncomputable def hnfTwoExp (p r₁ r₂ : ℕ) (h₁₂ : ℤ) : ℕ :=
  (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) h₁₂))).toNat

private lemma natCast_hnfTwoExp (p r₁ r₂ : ℕ) (h₁₂ : ℤ) :
    (hnfTwoExp p r₁ r₂ h₁₂ : ℕ∞) =
      min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) h₁₂)) :=
  ENat.natCast_toNat (((min_le_left _ _).trans_lt (ENat.natCast_lt_top r₁)).ne)

/-- For `H ∈ Matrix.HNFSet 2 (p ^ r)` with prime `p` and diagonal entries `p ^ r₁` and `p ^ r₂`,
the exponents satisfy `r₁ + r₂ = r`. -/
theorem HNFSet.add_diag_exp_eq_fin_two {p r r₁ r₂ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 2 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) : r₁ + r₂ = r := by
  have hdet : H.1 0 0 * H.1 1 1 = ((p ^ r : ℕ) : ℤ) := by
    simpa [Fin.prod_univ_two] using
      (Matrix.IsRowHNF.det_eq_prod_diag H.isRowHNF).symm.trans H.det_eq
  rw [hr₁, hr₂, ← pow_add] at hdet
  exact Nat.pow_right_injective hp.one_lt (Int.ofNat.inj (by simpa using hdet))

/-- For `H ∈ Matrix.HNFSet 2 (p ^ r)` with diagonal exponents `r₁, r₂`, twice the minimal `p`-adic
valuation `t = min(r₁, r₂, ord_p(H 0 1))` is at most `r`. -/
theorem HNFSet.two_mul_min_exp_le_fin_two {p r r₁ r₂ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 2 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) :
    2 * (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (H.1 0 1)))).toNat ≤ r := by
  change 2 * hnfTwoExp p r₁ r₂ (H.1 0 1) ≤ r
  have hsum := H.add_diag_exp_eq_fin_two hp hr₁ hr₂
  have hnat := natCast_hnfTwoExp p r₁ r₂ (H.1 0 1)
  have ht₁ : hnfTwoExp p r₁ r₂ (H.1 0 1) ≤ r₁ :=
    ENat.natCast_le_natCast.mp (hnat.trans_le (min_le_left _ _))
  have ht₂ : hnfTwoExp p r₁ r₂ (H.1 0 1) ≤ r₂ :=
    ENat.natCast_le_natCast.mp (hnat.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  omega

/-- For `H ∈ Matrix.HNFSet 2 (p ^ r)` with diagonal entries `p ^ r₁` and `p ^ r₂`, the first minor
determinant GCD `D₁(H)` equals `p ^ t` where `t = min(r₁, r₂, ord_p(H 0 1))`. -/
theorem HNFSet.minorGcdAt_one_fin_two {p r r₁ r₂ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 2 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) :
    (Matrix.minorGcdAt H.1) 1 =
      p ^ (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (H.1 0 1)))).toNat := by
  change (Matrix.minorGcdAt H.1) 1 = p ^ hnfTwoExp p r₁ r₂ (H.1 0 1)
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h10 : H.1 1 0 = 0 := (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (by decide : (1 : Fin
    2) > 0)
  rw [Matrix.minorGcdAt_one]
  refine finset_gcd_natAbs_eq_prime_pow hp Finset.univ (fun q : Fin 2 × Fin 2 ↦ H.1 q.1 q.2)
    ⟨(0, 0), Finset.mem_univ _, r₁, by rw [hr₁, Int.natAbs_pow, Int.natAbs_natCast]⟩ ?_
  rw [natCast_hnfTwoExp]
  let f : Fin 2 × Fin 2 → ℕ∞ := fun q ↦ emultiplicity (p : ℤ) (H.1 q.1 q.2)
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (le_min ?_ ?_)
    · have h := Finset.inf_le (f := f) (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
      simpa only [f, hr₁, emultiplicity_pow_self_of_prime hpZ] using h
    · have h := Finset.inf_le (f := f) (Finset.mem_univ ((1 : Fin 2), (1 : Fin 2)))
      simpa only [f, hr₂, emultiplicity_pow_self_of_prime hpZ] using h
    · exact Finset.inf_le (f := f) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
  · refine Finset.le_inf fun ⟨i, j⟩ _ ↦ ?_
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, hr₁, emultiplicity_pow_self_of_prime hpZ]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · simp [h10]
    · simp only [Fin.mk_one, hr₂, emultiplicity_pow_self_of_prime hpZ]
      exact (min_le_right _ _).trans (min_le_left _ _)

/-- The first invariant factor `d₀(H)` of `H ∈ Matrix.HNFSet 2 (p ^ r)` equals `p ^ t` for
`t = min(r₁, r₂, ord_p(H 0 1))`. -/
theorem HNFSet.invariantFactor_zero_fin_two {p r r₁ r₂ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 2 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) :
    (Matrix.invariantFactor H.1) 0 =
      p ^ (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (H.1 0 1)))).toNat := by
  rw [Matrix.invariantFactor_zero]
  exact H.minorGcdAt_one_fin_two hp hr₁ hr₂

/-- The second invariant factor `d₁(H)` of `H ∈ Matrix.HNFSet 2 (p ^ r)` equals `p ^ (r - t)` for
`t = min(r₁, r₂, ord_p(H 0 1))`. -/
theorem HNFSet.invariantFactor_one_fin_two {p r r₁ r₂ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 2 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) :
    (Matrix.invariantFactor H.1) 1 =
      p ^ (r - (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (H.1 0 1)))).toNat) := by
  have ht : (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (H.1 0 1)))).toNat ≤ r := by
    have h2 := H.two_mul_min_exp_le_fin_two hp hr₁ hr₂; omega
  rw [Matrix.invariantFactor_def, (Matrix.minorGcdAt_eq_natAbs_det H.1), H.det_eq,
    Int.natAbs_natCast,
    H.minorGcdAt_one_fin_two hp hr₁ hr₂, Nat.pow_div ht hp.pos]

/-- The Smith normal form of `H ∈ Matrix.HNFSet 2 (p ^ r)` with diagonal exponents `r₁, r₂` is
`diag(p ^ t, p ^ (r - t))`, where `t = min(r₁, r₂, ord_p(H 0 1))`. -/
theorem HNFSet.snfMatrix_fin_two {p r r₁ r₂ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 2 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) :
    let t := (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (H.1 0 1)))).toNat
    (Matrix.snfMatrix H.1) = Matrix.diagonal ![(p : ℤ) ^ t, (p : ℤ) ^ (r - t)] := by
  intro t; rw [Matrix.snfMatrix_def]; congr 1; ext i; fin_cases i
  · simp [t, H.invariantFactor_zero_fin_two hp hr₁ hr₂]
  · simp [t, H.invariantFactor_one_fin_two hp hr₁ hr₂]

end DimTwoHNFToSNF

end Matrix

namespace ZLattice
open _root_.ZLattice

section DimTwoSublatticeSNF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- For a sublattice `S` of index `p ^ r` in a `2`-dimensional lattice `Λ` with HNF matrix `H`
having diagonal entries `p ^ r₁` and `p ^ r₂`, the invariant factors of `S` are `p ^ t` and
`p ^ (r - t)` for `t = min(r₁, r₂, ord_p(H 0 1))`. -/
theorem Sublattice.invariantFactor_fin_two (hdim : Module.finrank ℝ E = 2)
    (b : Module.Basis (Fin 2) ℤ Λ) {p r r₁ r₂ : ℕ} (hp : p.Prime)
    (S : {S : Sublattice Λ // S.index = p ^ r}) {H : Matrix.HNFSet 2 (p ^ r)}
    (hH : sublatticeEquivHNF b (p ^ r) S = H)
    (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁) (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) :
    let t := (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (H.1 0 1)))).toNat
    S.1.invariantFactor = fun i ↦ ![p ^ t, p ^ (r - t)] (Fin.cast hdim i) := by
  intro t
  have hrow : (Matrix.rowLattice H.1) =
      (S.1.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin 2 → ℤ)) :=
    hH ▸ rowLattice_sublatticeEquivHNF b (p ^ r) S
  ext i
  have hinv := Sublattice.invariantFactor_eq_of_rowLattice_eq b hdim.symm hrow (Fin.cast hdim i)
  rw [Fin.cast_cast, Fin.cast_eq_self] at hinv
  rw [← hinv]
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, Fin.cast hdim i = j := ⟨Fin.cast hdim i, rfl⟩
  rw [hj]; fin_cases j
  · exact H.invariantFactor_zero_fin_two hp hr₁ hr₂
  · exact H.invariantFactor_one_fin_two hp hr₁ hr₂

/-- Under the hypotheses of `ZLattice.Sublattice.invariantFactor_fin_two`, `S` defines an element
of the prime-power unimodular equivalence class `𝒮_{(t, r - t)}(p)`. -/
theorem Sublattice.mem_primePowerClass_fin_two (hdim : Module.finrank ℝ E = 2)
    (b : Module.Basis (Fin 2) ℤ Λ) {p r r₁ r₂ : ℕ} (hp : p.Prime)
    (S : {S : Sublattice Λ // S.index = p ^ r}) {H : Matrix.HNFSet 2 (p ^ r)}
    (hH : sublatticeEquivHNF b (p ^ r) S = H)
    (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁) (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) :
    let t := (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (H.1 0 1)))).toNat
    let ht := H.two_mul_min_exp_le_fin_two hp hr₁ hr₂
    S.1.invariantFactor =
      fun i ↦ p ^ ((partitionTupleFinTwo t r ht).castDim hdim.symm i) := by
  intro t ht
  rw [Sublattice.invariantFactor_fin_two hdim b hp S hH hr₁ hr₂]
  ext i
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, Fin.cast hdim i = j := ⟨Fin.cast hdim i, rfl⟩
  simp only [PartitionTuple.castDim_apply]
  change ![p ^ t, p ^ (r - t)] (Fin.cast hdim i) = p ^ partitionTupleFinTwo t r ht (Fin.cast hdim i)
  rw [hj]; fin_cases j <;> rfl

end DimTwoSublatticeSNF

end ZLattice

/-! ## Dimension 2: Prime-Power Class Counting and Even-Exponent Uniqueness -/

namespace Matrix
open _root_.Matrix

/-- Parameterization of `Matrix.HNFSet 2 (p ^ r)` for prime `p` by `(r₂, h₁₂)` with `0 ≤ r₂ ≤ r`
and `0 ≤ h₁₂ < p ^ r₂`. -/
noncomputable def hnfSetTwoPrimePowEquiv {p : ℕ} (hp : p.Prime) (r : ℕ) :
    Matrix.HNFSet 2 (p ^ r) ≃ Σ r₂ : Fin (r + 1), Fin (p ^ r₂.1) where
  toFun H :=
    let r₂ : ℕ := (H.1 1 1).natAbs.factorization p
    have hr₂_eq : H.1 1 1 = (p : ℤ) ^ r₂ ∧ r₂ ≤ r := by
      obtain ⟨k, hk_le, hk_eq⟩ := H.exists_diag_eq_prime_pow hp 1
      have hnat : (H.1 1 1).natAbs = p ^ k := by simpa using congrArg Int.natAbs hk_eq
      have hr₂_k : r₂ = k := by
        dsimp [r₂]; rw [hnat, hp.factorization_pow, Finsupp.single_eq_same]
      exact ⟨hr₂_k ▸ hk_eq, hr₂_k ▸ hk_le⟩
    ⟨⟨r₂, Nat.lt_succ_of_le hr₂_eq.2⟩,
     ⟨(H.1 0 1).toNat, by
       have h0 := (Matrix.IsRowHNF.nonneg_of_lt H.isRowHNF) (by decide : (0 : Fin 2) < 1)
       have hlt := hr₂_eq.1 ▸ (Matrix.IsRowHNF.lt_diag_of_lt H.isRowHNF) (by decide : (0 : Fin
         2) < 1)
       zify; rw [Int.toNat_of_nonneg h0]; exact_mod_cast hlt⟩⟩
  invFun q :=
    ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (p : ℤ) ^ (r - q.1.1) else (q.2.1 : ℤ))
      else (if j = 0 then 0 else (p : ℤ) ^ q.1.1), by
      refine ⟨(Matrix.isRowHNF_iff _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_,
        fun i j hij ↦ ?_⟩, ?_⟩
      · have hji : j < i := OrderDual.toDual_lt_toDual.mp hij
        fin_cases i <;> fin_cases j <;> simp at hji ⊢
      · fin_cases i <;> simp [pow_pos (Int.natCast_pos.mpr hp.pos)]
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · have h01 : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
        rcases h01 with ⟨rfl, rfl⟩
        dsimp
        exact_mod_cast q.2.isLt
      · rw [Matrix.det_fin_two]
        simp only [Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero, mul_zero, sub_zero,
          ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp q.1.isLt)]
        push_cast; rfl⟩
  left_inv H := Matrix.HNFSet.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨r₁, _, hr₁⟩ := H.exists_diag_eq_prime_pow hp 0
    obtain ⟨r₂, _, hr₂⟩ := H.exists_diag_eq_prime_pow hp 1
    have hsum : r₁ + r₂ = r := H.add_diag_exp_eq_fin_two hp hr₁ hr₂
    have hfac : (H.1 1 1).natAbs.factorization p = r₂ := by
      have hnat : (H.1 1 1).natAbs = p ^ r₂ := by simpa using congrArg Int.natAbs hr₂
      rw [hnat, hp.factorization_pow, Finsupp.single_eq_same]
    have h10 : H.1 1 0 = 0 := (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (by decide : (1 : Fin
      2) > 0)
    have h01 := (Matrix.IsRowHNF.nonneg_of_lt H.isRowHNF) (by decide : (0 : Fin 2) < 1)
    fin_cases i <;> fin_cases j
    · dsimp only [Fin.zero_eta, Matrix.of_apply]
      rw [ite_eq_left rfl, ite_eq_left rfl, hfac, show r - r₂ = r₁ by omega, hr₁]
    · dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply]
      rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      exact Int.toNat_of_nonneg h01
    · dsimp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left rfl, h10]
    · dsimp only [Fin.mk_one, Matrix.of_apply]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        hfac, hr₂]
  right_inv q := by
    rcases q with ⟨r₂, h⟩
    have hfac : (((p : ℤ) ^ r₂.1).natAbs).factorization p = r₂.1 := by
      simp [Int.natAbs_pow, hp.factorization_pow]
    refine Sigma.ext (Fin.ext (by simpa using hfac)) ?_
    refine (Fin.heq_ext_iff (congrArg (p ^ ·) (by simpa using hfac))).mpr ?_
    simp

end Matrix

namespace ZLattice
open _root_.ZLattice

section TheoremThreeOne

private lemma card_filter_dvd_range_mul {d : ℕ} (hd : 0 < d) (q : ℕ) :
    ((Finset.range (d * q)).filter (fun h ↦ d ∣ h)).card = q := by
  conv_rhs => rw [← Finset.card_range q]
  symm
  refine Finset.card_bij (fun m _ ↦ d * m) ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left hm hd), dvd_mul_right d m⟩
  · exact fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h
  · intro h hh; obtain ⟨hlt, k, rfl⟩ := Finset.mem_filter.mp hh
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (Finset.mem_range.mp hlt)), rfl⟩

private lemma one_add_sum_pow_sub {p : ℕ} (hp : 0 < p) (m : ℕ) :
    1 + ∑ k ∈ Finset.range m, (p ^ (k + 1) - p ^ k) = p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    exact Nat.add_sub_of_le (Nat.pow_le_pow_right hp (Nat.le_succ m))

private lemma fiber_count_eq {p r t r₂ : ℕ} (hp : p.Prime) (ht : 2 * t ≤ r) (hr₂ : r₂ ≤ r) :
    ((Finset.range (p ^ r₂)).filter fun h : ℕ ↦
      min ((r - r₂ : ℕ) : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (h : ℤ))) = (t : ℕ∞)).card =
      if r₂ = t then 1
      else if t < r₂ ∧ r₂ < r - t then p ^ (r₂ - t) - p ^ (r₂ - t - 1)
      else if 2 * t < r ∧ r₂ = r - t then p ^ (r - 2 * t)
      else 0 := by
  set S := (Finset.range (p ^ r₂)).filter fun h : ℕ ↦
    min ((r - r₂ : ℕ) : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (h : ℤ))) = (t : ℕ∞)
  by_cases h1 : r₂ = t
  · subst h1; rw [ite_eq_left rfl]
    have hS : S = {0} := by
      ext h; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨hlt, hmin⟩ ↦ ?_, fun h0 ↦ ?_⟩
      · have hle1 : (r₂ : ℕ∞) ≤ ((r - r₂ : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr (by omega)
        have hmin' : min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (h : ℤ)) = (r₂ : ℕ∞) := by
          rwa [min_eq_right ((min_le_left (r₂ : ℕ∞) _).trans hle1)] at hmin
        exact Int.ofNat.inj ((Int.le_emultiplicity_iff_eq_zero_of_lt_pow (Nat.cast_nonneg h)
          (by exact_mod_cast hlt)).mp (min_eq_left_iff.mp hmin'))
      · subst h0; refine ⟨pow_pos hp.pos r₂, ?_⟩
        simp only [Nat.cast_zero, emultiplicity_zero_right, min_top_right]
        exact min_eq_right (ENat.natCast_le_natCast.mpr (by omega))
    rw [hS, Finset.card_singleton]
  · rw [ite_eq_right h1]
    by_cases h2 : t < r₂ ∧ r₂ < r - t
    · rw [ite_eq_left h2]
      set A := (Finset.range (p ^ r₂)).filter fun h : ℕ ↦ p ^ t ∣ h
      set B := (Finset.range (p ^ r₂)).filter fun h : ℕ ↦ p ^ (t + 1) ∣ h
      have hBA : B ⊆ A := fun h hh ↦ mem_filter.mpr
        ⟨(mem_filter.mp hh).1, dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ t)) (mem_filter.mp hh).2⟩
      have hS_eq : S = A \ B := by
        ext h; simp only [S, A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨hlt, hmin⟩ ↦ ⟨⟨hlt, ?_⟩, fun ⟨_, hdvd1⟩ ↦ ?_⟩,
          fun ⟨⟨hlt, hdvd0⟩, hnot⟩ ↦ ⟨hlt, ?_⟩⟩
        · have ht_le : (t : ℕ∞) ≤ emultiplicity (p : ℤ) (h : ℤ) :=
            hmin ▸ (min_le_right _ _).trans (min_le_right _ _)
          exact Int.ofNat_dvd.mp (by simpa using pow_dvd_iff_le_emultiplicity.mpr ht_le)
        · have ht1_le : ((t + 1 : ℕ) : ℕ∞) ≤ emultiplicity (p : ℤ) (h : ℤ) :=
            pow_dvd_iff_le_emultiplicity.mp (by exact_mod_cast Int.ofNat_dvd.mpr hdvd1)
          have hge : ((t + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) := hmin ▸
            le_min (ENat.natCast_le_natCast.mpr (by omega))
              (le_min (ENat.natCast_le_natCast.mpr (by omega)) ht1_le)
          exact absurd (ENat.natCast_le_natCast.mp hge) (by omega)
        · have hem : emultiplicity (p : ℤ) (h : ℤ) = (t : ℕ∞) := emultiplicity_eq_coe.mpr
            ⟨by exact_mod_cast Int.ofNat_dvd.mpr hdvd0,
             fun hd ↦ hnot ⟨hlt, Int.ofNat_dvd.mp (by simpa using hd)⟩⟩
          rw [hem, min_eq_right (ENat.natCast_le_natCast.mpr h2.1.le),
            min_eq_right (ENat.natCast_le_natCast.mpr (by omega))]
      have hcardA : A.card = p ^ (r₂ - t) := by
        simpa [A, ← pow_add, Nat.add_sub_of_le h2.1.le] using
          card_filter_dvd_range_mul (pow_pos hp.pos t) (p ^ (r₂ - t))
      have hcardB : B.card = p ^ (r₂ - t - 1) := by
        have hpow : p ^ r₂ = p ^ (t + 1) * p ^ (r₂ - t - 1) := by
          rw [← pow_add, show t + 1 + (r₂ - t - 1) = r₂ by omega]
        simpa [B, hpow] using card_filter_dvd_range_mul (pow_pos hp.pos (t + 1)) (p ^ (r₂ - t - 1))
      rw [hS_eq, Finset.card_sdiff_of_subset hBA, hcardA, hcardB]
    · rw [ite_eq_right h2]
      by_cases h3 : 2 * t < r ∧ r₂ = r - t
      · rw [ite_eq_left h3]
        have hS_eq : S = (Finset.range (p ^ r₂)).filter fun h : ℕ ↦ p ^ t ∣ h := by
          ext h; simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨fun ⟨hlt, hmin⟩ ↦ ⟨hlt, ?_⟩, fun ⟨hlt, hdvd⟩ ↦ ⟨hlt, ?_⟩⟩
          · have ht_le : (t : ℕ∞) ≤ emultiplicity (p : ℤ) (h : ℤ) :=
              hmin ▸ (min_le_right _ _).trans (min_le_right _ _)
            exact Int.ofNat_dvd.mp (by simpa using pow_dvd_iff_le_emultiplicity.mpr ht_le)
          · rw [show r - r₂ = t by omega]
            exact min_eq_left (le_min (ENat.natCast_le_natCast.mpr (by omega))
              (pow_dvd_iff_le_emultiplicity.mp (by exact_mod_cast Int.ofNat_dvd.mpr hdvd)))
        have hpow : p ^ r₂ = p ^ t * p ^ (r - 2 * t) := by
          rw [← pow_add, show t + (r - 2 * t) = r₂ by omega]
        rw [hS_eq]
        simpa [hpow] using card_filter_dvd_range_mul (pow_pos hp.pos t) (p ^ (r - 2 * t))
      · rw [ite_eq_right h3]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun h hh ↦ ?_)
        obtain ⟨_, hmin⟩ := Finset.mem_filter.mp hh
        by_cases hlt_t : r₂ < t
        · exact absurd (ENat.natCast_le_natCast.mp
            (hmin ▸ (min_le_right _ _).trans (min_le_left _ _))) (by omega)
        · exact absurd (ENat.natCast_le_natCast.mp (hmin ▸ min_le_left _ _)) (by omega)

private lemma intPrimePowerClassCount_partitionTupleFinTwo_eq_sum {p t r : ℕ} (hp : p.Prime)
    (ht : 2 * t ≤ r) :
    intPrimePowerClassCount p (partitionTupleFinTwo t r ht) =
      ∑ r₂ ∈ Finset.range (r + 1),
        ((Finset.range (p ^ r₂)).filter fun h : ℕ ↦
          min ((r - r₂ : ℕ) : ℕ∞) (min (r₂ : ℕ∞) (emultiplicity (p : ℤ) (h : ℤ))) =
            (t : ℕ∞)).card := by
  classical
  rw [intPrimePowerClassCount_def, intInvFactorClassCount_def]
  have hprod : (∏ i : Fin 2, p ^ partitionTupleFinTwo t r ht i) = p ^ r := by
    rw [Fin.prod_univ_two, partitionTupleFinTwo_zero, partitionTupleFinTwo_one, ← pow_add,
      show t + (r - t) = r by omega]
  let P : Matrix.HNFSet 2 (p ^ r) → Prop := fun H ↦
    ∀ i : Fin 2, (Matrix.invariantFactor H.1) i = p ^ partitionTupleFinTwo t r ht i
  let e1 : Matrix.HNFInvFactorSet 2 (fun i ↦ p ^ partitionTupleFinTwo t r ht i) ≃
      {H : Matrix.HNFSet 2 (p ^ r) // P H} :=
    { toFun := fun H ↦ ⟨Matrix.HNFSet.congr 2 hprod H.1, H.2⟩
      invFun := fun H ↦ ⟨Matrix.HNFSet.congr 2 hprod.symm H.1, H.2⟩
      left_inv := fun _ ↦ Matrix.HNFInvFactorSet.ext (Matrix.HNFSet.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Matrix.HNFSet.ext rfl) }
  let Q : (Σ r₂ : Fin (r + 1), Fin (p ^ r₂.1)) → Prop := fun q ↦
    min ((r - q.1.1 : ℕ) : ℕ∞) (min (q.1.1 : ℕ∞) (emultiplicity (p : ℤ) (q.2.1 : ℤ))) = (t : ℕ∞)
  have hPQ : ∀ q : Σ r₂ : Fin (r + 1), Fin (p ^ r₂.1),
      Q q ↔ P ((Matrix.hnfSetTwoPrimePowEquiv hp r).symm q) := fun ⟨r₂, h⟩ ↦ by
    set H := (Matrix.hnfSetTwoPrimePowEquiv hp r).symm ⟨r₂, h⟩ with hH_def
    have hr₁ : H.1 0 0 = (p : ℤ) ^ (r - r₂.1) := by rw [hH_def]; rfl
    have hr₂ : H.1 1 1 = (p : ℤ) ^ r₂.1 := by rw [hH_def]; rfl
    have h01 : H.1 0 1 = (h.1 : ℤ) := by rw [hH_def]; rfl
    set m_enat := min ((r - r₂.1 : ℕ) : ℕ∞) (min (r₂.1 : ℕ∞) (emultiplicity (p : ℤ) (h.1 : ℤ)))
    have hm_ne_top : m_enat ≠ ⊤ :=
      ((min_le_left _ _).trans_lt (ENat.natCast_lt_top (r - r₂.1))).ne
    have h0_eq : (Matrix.invariantFactor H.1) 0 = p ^ m_enat.toNat := by
      rw [H.invariantFactor_zero_fin_two hp hr₁ hr₂, h01]
    have h1_eq : (Matrix.invariantFactor H.1) 1 = p ^ (r - m_enat.toNat) := by
      rw [H.invariantFactor_one_fin_two hp hr₁ hr₂, h01]
    refine ⟨fun hQ i ↦ ?_, fun hP ↦ ?_⟩
    · have hQ' : m_enat = (t : ℕ∞) := hQ
      have hm_toNat : m_enat.toNat = t := by rw [hQ', ENat.toNat_natCast]
      match i with
      | 0 => change (Matrix.invariantFactor H.1) 0 = p ^ t; rw [h0_eq, hm_toNat]
      | 1 => change (Matrix.invariantFactor H.1) 1 = p ^ (r - t); rw [h1_eq, hm_toNat]
    · have h0 : (Matrix.invariantFactor H.1) 0 = p ^ t := hP 0
      rw [h0_eq] at h0
      change m_enat = (t : ℕ∞)
      rw [← ENat.natCast_toNat hm_ne_top, Nat.pow_right_injective hp.one_lt h0]
  let eSigma : {q : Σ r₂ : Fin (r + 1), Fin (p ^ r₂.1) // Q q} ≃
      Σ r₂ : Fin (r + 1), {h : Fin (p ^ r₂.1) //
        min ((r - r₂.1 : ℕ) : ℕ∞) (min (r₂.1 : ℕ∞) (emultiplicity (p : ℤ) (h.1 : ℤ))) =
          (t : ℕ∞)} :=
    { toFun := fun q ↦ ⟨q.1.1, ⟨q.1.2, q.2⟩⟩, invFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, q.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e1,
    Fintype.card_congr (Equiv.subtypeEquiv (Matrix.hnfSetTwoPrimePowEquiv hp r).symm hPQ).symm,
    Fintype.card_congr eSigma, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [Fintype.card_subtype]
  exact Finset.card_bij (fun h _ ↦ h.1)
    (fun h hh ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.isLt, (Finset.mem_filter.mp hh).2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    (fun h hh ↦ ⟨⟨h, Finset.mem_range.mp (Finset.mem_filter.mp hh).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩, rfl⟩)

/-- Closed formula for `intPrimePowerClassCount p (partitionTupleFinTwo t r ht)` for prime `p` and
`2 * t ≤ r`: equals `1` when `2 * t = r`, and `p ^ (r - 2 * t) + p ^ (r - 2 * t - 1)` when
`2 * t < r`. -/
theorem intPrimePowerClassCount_partitionTupleFinTwo {p t r : ℕ} (hp : p.Prime)
    (ht : 2 * t ≤ r) :
    intPrimePowerClassCount p (partitionTupleFinTwo t r ht) =
      if 2 * t = r then 1 else p ^ (r - 2 * t) + p ^ (r - 2 * t - 1) := by
  rw [intPrimePowerClassCount_partitionTupleFinTwo_eq_sum hp ht,
    Finset.sum_congr rfl fun r₂ hr₂ ↦ fiber_count_eq hp ht (Nat.lt_succ_iff.mp (mem_range.mp hr₂))]
  by_cases h2t : 2 * t = r
  · rw [ite_eq_left h2t]
    have hsingle : ∀ r₂ ∈ Finset.range (r + 1),
        (if r₂ = t then 1
         else if t < r₂ ∧ r₂ < r - t then p ^ (r₂ - t) - p ^ (r₂ - t - 1)
         else if 2 * t < r ∧ r₂ = r - t then p ^ (r - 2 * t) else 0) =
        if r₂ = t then 1 else 0 := fun r₂ _ ↦ by
      by_cases hr₂ : r₂ = t
      · simp [hr₂]
      · simp [hr₂, show ¬ (t < r₂ ∧ r₂ < r - t) by omega, show ¬ (2 * t < r ∧ r₂ = r - t) by omega]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_right h2t]
    have hlt : 2 * t < r := by omega
    have hsplit : ∀ r₂ ∈ Finset.range (r + 1),
        (if r₂ = t then 1
         else if t < r₂ ∧ r₂ < r - t then p ^ (r₂ - t) - p ^ (r₂ - t - 1)
         else if 2 * t < r ∧ r₂ = r - t then p ^ (r - 2 * t) else 0) =
        (if r₂ = t then 1 else 0) +
          ((if t < r₂ ∧ r₂ < r - t then p ^ (r₂ - t) - p ^ (r₂ - t - 1) else 0) +
           (if r₂ = r - t then p ^ (r - 2 * t) else 0)) := fun r₂ _ ↦ by
      by_cases hA : r₂ = t
      · subst hA
        have hB : ¬ (r₂ < r₂ ∧ r₂ < r - r₂) := by omega
        have hC : r₂ ≠ r - r₂ := by omega
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hB, ite_eq_right hC]
      · rw [ite_eq_right hA, ite_eq_right hA, zero_add]
        by_cases hB : t < r₂ ∧ r₂ < r - t
        · have hC : r₂ ≠ r - t := by omega
          rw [ite_eq_left hB, ite_eq_left hB, ite_eq_right hC, add_zero]
        · rw [ite_eq_right hB, ite_eq_right hB, zero_add]
          by_cases hC : r₂ = r - t
          · rw [ite_eq_left ⟨hlt, hC⟩, ite_eq_left hC]
          · rw [ite_eq_right (fun h ↦ hC h.2), ite_eq_right hC]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum1 : (∑ x ∈ Finset.range (r + 1), if x = t then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hsum3 : (∑ x ∈ Finset.range (r + 1), if x = r - t then p ^ (r - 2 * t) else 0) =
        p ^ (r - 2 * t) := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hsum2 : (∑ r₂ ∈ Finset.range (r + 1),
          if t < r₂ ∧ r₂ < r - t then p ^ (r₂ - t) - p ^ (r₂ - t - 1) else 0) =
        ∑ k ∈ Finset.range (r - 2 * t - 1), (p ^ (k + 1) - p ^ k) := by
      rw [← Finset.sum_filter]; symm
      refine Finset.sum_bij (fun k _ ↦ t + 1 + k) ?_ (fun _ _ _ _ heq ↦ by omega) ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩
      · intro r₂ hr₂; obtain ⟨_, _, _⟩ := Finset.mem_filter.mp hr₂
        exact ⟨r₂ - t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rw [show t + 1 + k - t = k + 1 by omega, Nat.add_sub_cancel]
    rw [hsum1, hsum2, hsum3, ← add_assoc, one_add_sum_pow_sub hp.pos (r - 2 * t - 1), add_comm]

/-- For prime `p` and `2 * t < r`, `f_{(t, r - t)}(p) = p ^ (r - 2 * t) + p ^ (r - 2 * t - 1)` on
`2 × 2` integer HNF matrices. -/
theorem intPrimePowerClassCount_partitionTupleFinTwo_of_lt {p t r : ℕ} (hp : p.Prime)
    (ht : 2 * t < r) :
    intPrimePowerClassCount p (partitionTupleFinTwo t r ht.le) =
      p ^ (r - 2 * t) + p ^ (r - 2 * t - 1) := by
  rw [intPrimePowerClassCount_partitionTupleFinTwo hp ht.le, ite_eq_right ht.ne]

/-- For prime `p` and `2 * t = r`, `f_{(t, r - t)}(p) = 1` on `2 × 2` integer HNF matrices. -/
theorem intPrimePowerClassCount_partitionTupleFinTwo_of_eq {p t r : ℕ} (hp : p.Prime)
    (ht : 2 * t = r) :
    intPrimePowerClassCount p (partitionTupleFinTwo t r ht.le) = 1 := by
  rw [intPrimePowerClassCount_partitionTupleFinTwo hp ht.le, ite_eq_left ht]

section LatticeTheoremThreeOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Closed formula for `f_{(t, r - t)}(p)` on a `2`-dimensional Euclidean lattice `Λ` for prime
`p` and `2 * t ≤ r`. -/
theorem primePowerClassCount_partitionTupleFinTwo (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p t r : ℕ} (hp : p.Prime)
    (ht : 2 * t ≤ r) :
    primePowerClassCount Λ p ((partitionTupleFinTwo t r ht).castDim hdim.symm) =
      if 2 * t = r then 1 else p ^ (r - 2 * t) + p ^ (r - 2 * t - 1) := by
  rw [primePowerClassCount_eq_intPrimePowerClassCount, intPrimePowerClassCount_castDim,
    intPrimePowerClassCount_partitionTupleFinTwo hp ht]

/-- For prime `p` and `2 * t < r` in a `2`-dimensional lattice `Λ`,
`f_{(t, r - t)}(p) = p ^ (r - 2 * t) + p ^ (r - 2 * t - 1)`. -/
theorem primePowerClassCount_partitionTupleFinTwo_of_lt (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p t r : ℕ} (hp : p.Prime)
    (ht : 2 * t < r) :
    primePowerClassCount Λ p ((partitionTupleFinTwo t r ht.le).castDim hdim.symm) =
      p ^ (r - 2 * t) + p ^ (r - 2 * t - 1) := by
  rw [primePowerClassCount_partitionTupleFinTwo Λ hdim hp ht.le, ite_eq_right ht.ne]

/-- For prime `p` and `2 * t = r` in a `2`-dimensional lattice `Λ`, `f_{(t, r - t)}(p) = 1`. -/
theorem primePowerClassCount_partitionTupleFinTwo_of_eq (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p t r : ℕ} (hp : p.Prime)
    (ht : 2 * t = r) :
    primePowerClassCount Λ p ((partitionTupleFinTwo t r ht.le).castDim hdim.symm) = 1 := by
  rw [primePowerClassCount_partitionTupleFinTwo Λ hdim hp ht.le, ite_eq_left ht]

/-- When `r` is even, `f_{(r / 2, r / 2)}(p) = 1` in any `2`-dimensional lattice `Λ`. -/
theorem primePowerClassCount_half_of_even (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p r : ℕ} (hp : p.Prime) (hr : Even r) :
    primePowerClassCount Λ p
      ((partitionTupleFinTwo (r / 2) r (Nat.mul_div_le r 2)).castDim hdim.symm) = 1 := by
  obtain ⟨k, rfl⟩ := hr
  exact primePowerClassCount_partitionTupleFinTwo_of_eq Λ hdim hp (by omega)

/-- The scalar sublattice `(q : ℤ) • Λ` of `Λ` for a positive integer `q`. -/
def scalarSublattice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : Submodule ℤ F) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (q : ℕ) (hq : 0 < q) :
    Sublattice Λ where
  toSubmodule := (q : ℤ) • Λ
  le_ambient := Submodule.smul_le_self_of_tower (q : ℤ) Λ
  isZLattice := by
    have hle := Submodule.smul_le_self_of_tower (q : ℤ) Λ
    let _ : DiscreteTopology ↥((q : ℤ) • Λ) :=
      DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hle)
        (continuous_induced_rng.mpr continuous_subtype_val) (Submodule.inclusion_injective hle)
    refine ⟨top_unique ?_⟩
    rw [← IsZLattice.span_top (K := ℝ) (L := Λ), Submodule.span_le]
    intro x hx
    have hmem : (q : ℤ) • x ∈ (q : ℤ) • Λ := Submodule.smul_mem_pointwise_smul x (q : ℤ) Λ hx
    have hspan : (q : ℝ) • x ∈ Submodule.span ℝ (((q : ℤ) • Λ : Submodule ℤ F) : Set F) := by
      have hcast : (q : ℝ) • x = (q : ℤ) • x := by norm_cast
      exact hcast ▸ Submodule.subset_span hmem
    simpa [Nat.cast_ne_zero.mpr hq.ne'] using Submodule.smul_mem _ (q : ℝ)⁻¹ hspan

@[simp]
theorem toSubmodule_scalarSublattice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : Submodule ℤ F) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (q : ℕ) (hq : 0 < q) :
    (scalarSublattice Λ q hq).toSubmodule = (q : ℤ) • Λ := rfl

/-- Every intrinsic invariant factor of the scalar sublattice `(q : ℤ) • Λ` equals `q`. -/
@[simp]
theorem invariantFactor_scalarSublattice (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (q : ℕ) (hq : 0 < q) (i : Fin (Module.finrank ℝ E)) :
    (scalarSublattice Λ q hq).invariantFactor i = q := by
  let b := canonicalBasis Λ
  let D : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℤ :=
    Matrix.diagonal fun _ ↦ (q : ℤ)
  have hD_snf : (Matrix.IsSNF D) := (Matrix.isSNF_diagonal_iff _).mpr
    ⟨fun _ ↦ Nat.cast_pos.mpr hq, fun _ _ _ ↦ dvd_rfl⟩
  have hrow : (Matrix.rowLattice D) = (((scalarSublattice Λ q hq).toSubmodule.comap Λ.subtype).map
      (b.equivFun : Λ →ₗ[ℤ] (Fin (Module.finrank ℝ E) → ℤ))) := by
    ext v
    rw [Matrix.mem_rowLattice_iff, Submodule.mem_map]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨(q : ℤ) • b.equivFun.symm c, ?_, ?_⟩
      · rw [Submodule.mem_comap, Submodule.coe_subtype, toSubmodule_scalarSublattice]
        exact Submodule.smul_mem_pointwise_smul (b.equivFun.symm c : E) (q : ℤ) Λ
          (b.equivFun.symm c).2
      · rw [LinearEquiv.coe_coe, map_zsmul, b.equivFun.apply_symm_apply]
        ext j; simp [D, Matrix.vecMul_diagonal, mul_comm]
    · rintro ⟨y, hy_mem, rfl⟩
      rw [Submodule.mem_comap, Submodule.coe_subtype, toSubmodule_scalarSublattice,
        Submodule.mem_smul_pointwise_iff_exists] at hy_mem
      obtain ⟨z, hz, hzy⟩ := hy_mem
      have hy : y = (q : ℤ) • (⟨z, hz⟩ : Λ) := Subtype.ext hzy.symm
      refine ⟨b.equivFun ⟨z, hz⟩, ?_⟩
      rw [hy, LinearEquiv.coe_coe, map_zsmul]
      ext j; simp [D, Matrix.vecMul_diagonal, mul_comm]
  have hinv := Sublattice.invariantFactor_eq_of_rowLattice_eq b rfl hrow i
  change (Matrix.invariantFactor D) i = (scalarSublattice Λ q hq).invariantFactor i at hinv
  rw [← hinv]
  exact Int.ofNat.inj ((hD_snf.invariantFactor_eq i).trans (Matrix.diagonal_apply_eq _ i))

/-- When `2 * t = r` and `p` is prime, `PrimePowerClass Λ p ((partitionTupleFinTwo t r ht.le)...)`
has a unique inhabitant, namely the scalar sublattice `(p ^ t : ℤ) • Λ`. -/
@[instance_reducible]
noncomputable def uniquePrimePowerClassOfTwoMulEq (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p t r : ℕ} (hp : p.Prime)
    (ht : 2 * t = r) :
    Unique (PrimePowerClass Λ p ((partitionTupleFinTwo t r ht.le).castDim hdim.symm)) :=
  let S₀ : PrimePowerClass Λ p ((partitionTupleFinTwo t r ht.le).castDim hdim.symm) :=
    ⟨scalarSublattice Λ (p ^ t) (pow_pos hp.pos t), funext fun i ↦ by
      rw [invariantFactor_scalarSublattice]
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, Fin.cast hdim i = j := ⟨Fin.cast hdim i, rfl⟩
      simp only [PartitionTuple.castDim_apply]
      change p ^ t = p ^ partitionTupleFinTwo t r ht.le (Fin.cast hdim i)
      rw [hj]; fin_cases j
      · rfl
      · simp [show r - t = t by omega]⟩
  have hcard :
      Fintype.card (PrimePowerClass Λ p ((partitionTupleFinTwo t r ht.le).castDim hdim.symm)) =
        1 :=
    (primePowerClassCount_eq_card Λ p _).symm.trans
      (primePowerClassCount_partitionTupleFinTwo_of_eq Λ hdim hp ht)
  { default := S₀, uniq := fun S ↦ Fintype.card_le_one_iff.mp hcard.le S S₀ }

/-- When `r` is even and `p` is prime, the unimodular equivalence class `𝒮_{(r/2, r/2)}(p)` of a
`2`-dimensional lattice `Λ` contains a unique sublattice, namely `(p ^ (r / 2) : ℤ) • Λ`. -/
@[instance_reducible]
noncomputable def uniquePrimePowerClassHalfOfEven (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p r : ℕ} (hp : p.Prime) (hr : Even r) :
    Unique (PrimePowerClass Λ p
      ((partitionTupleFinTwo (r / 2) r (Nat.mul_div_le r 2)).castDim hdim.symm)) :=
  uniquePrimePowerClassOfTwoMulEq Λ hdim hp (by obtain ⟨k, rfl⟩ := hr; omega)

/-- Every sublattice in `𝒮_{(r/2, r/2)}(p)` for even `r` has underlying submodule
`((p ^ (r / 2) : ℕ) : ℤ) • Λ`. -/
theorem toSubmodule_eq_smul_of_mem_primePowerClass_half (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p r : ℕ} (hp : p.Prime) (hr : Even r)
    (S : PrimePowerClass Λ p
      ((partitionTupleFinTwo (r / 2) r (Nat.mul_div_le r 2)).castDim hdim.symm)) :
    S.1.toSubmodule = ((p ^ (r / 2) : ℕ) : ℤ) • Λ := by
  let inst := uniquePrimePowerClassHalfOfEven Λ hdim hp hr
  exact congrArg (fun T ↦ T.1.toSubmodule) (inst.uniq S)

end LatticeTheoremThreeOne

/-! ### Prime-Power Sublattice Sum Decomposition in Dimension 2 -/

/-- For prime `p`, the number of `2 × 2` HNF matrices of determinant `p ^ r` equals
`∑ k ∈ range (r + 1), p ^ k`. -/
theorem intSublatticeCount_two_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    intSublatticeCount 2 (p ^ r) = ∑ k ∈ Finset.range (r + 1), p ^ k := by
  rw [intSublatticeCount_def, Fintype.card_congr (Matrix.hnfSetTwoPrimePowEquiv hp r),
    Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]; simp

section ClassSumDimTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a `2`-dimensional lattice `Λ` and for prime `p`, `f₂(p ^ r) = ∑ k ∈ range (r + 1), p ^ k`. -/
theorem sublatticeCount_prime_pow_fin_two (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    sublatticeCount Λ (p ^ r) = ∑ k ∈ Finset.range (r + 1), p ^ k := by
  rw [sublatticeCount_eq_intSublatticeCount, hdim, intSublatticeCount_two_prime_pow hp r]

/-- Decomposition of `f₂(p ^ r)` over prime-power unimodular equivalence classes `f_{(t, r - t)}(p)`
with `2 * t ≤ r`. -/
theorem sublatticeCount_eq_sum_primePowerClassCount_fin_two (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    sublatticeCount Λ (p ^ r) =
      ∑ t ∈ ((Finset.range (r + 1)).filter fun t ↦ 2 * t ≤ r).attach,
        primePowerClassCount Λ p
          ((partitionTupleFinTwo t.1 r (Finset.mem_filter.mp t.2).2).castDim hdim.symm) := by
  conv_lhs => rw [sublatticeCount_eq_intSublatticeCount, hdim, intSublatticeCount_eq_sum_snfSet]
  have hsum_part : (∑ S : Matrix.SNFSet 2 (p ^ r), intInvFactorClassCount fun i ↦ (S.1 i i).toNat) =
      ∑ α : PartitionTuple 2 r, intPrimePowerClassCount p α := by
    refine Fintype.sum_equiv (snfSetPrimePowEquivPartitionTuple hp 2 r) _ _ fun S ↦ ?_
    rw [intPrimePowerClassCount_def]; congr 1; ext i
    obtain ⟨k, _, hk⟩ := S.exists_diag_eq_prime_pow hp i
    have hα : snfSetPrimePowEquivPartitionTuple hp 2 r S i = k := by
      have hnat : (S.1 i i).natAbs = p ^ k := by simpa using congrArg Int.natAbs hk
      have hmul : snfSetPrimePowEquivPartitionTuple hp 2 r S i = multiplicity p (S.1 i i).natAbs :=
        rfl
      rw [hmul, hnat, Nat.multiplicity_eq_factorization hp, hp.factorization_pow,
        Finsupp.single_eq_same]
    rw [hk, hα]
    exact Int.toNat_natCast (p ^ k)
  let T := (Finset.range (r + 1)).filter fun t ↦ 2 * t ≤ r
  have hsum_T : (∑ α : PartitionTuple 2 r, intPrimePowerClassCount p α) =
      ∑ t : {t : ℕ // t ∈ T},
        intPrimePowerClassCount p (partitionTupleFinTwo t.1 r (Finset.mem_filter.mp t.2).2) :=
    Fintype.sum_equiv (partitionTupleTwoEquiv r) _ _ fun α ↦
      congrArg (intPrimePowerClassCount p) ((partitionTupleTwoEquiv r).left_inv α).symm
  rw [hsum_part, hsum_T]
  change (∑ t ∈ (Finset.univ : Finset {t : ℕ // t ∈ T}), _) = ∑ t ∈ T.attach, _
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [primePowerClassCount_eq_intPrimePowerClassCount, intPrimePowerClassCount_castDim]

/-- Decomposition of `f₂(p ^ r)` as an unattached `Finset.filter` sum of `invFactorClassCount` over
`0 ≤ t ≤ r` with `2 * t ≤ r`. -/
theorem sublatticeCount_eq_sum_invFactorClassCount_fin_two (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    sublatticeCount Λ (p ^ r) =
      ∑ t ∈ (Finset.range (r + 1)).filter (fun t ↦ 2 * t ≤ r),
        invFactorClassCount Λ (fun i ↦ ![p ^ t, p ^ (r - t)] (Fin.cast hdim i)) := by
  rw [sublatticeCount_eq_sum_primePowerClassCount_fin_two Λ hdim hp r,
    ← Finset.sum_attach ((Finset.range (r + 1)).filter fun t ↦ 2 * t ≤ r)
      (fun t ↦ invFactorClassCount Λ fun i ↦ ![p ^ t, p ^ (r - t)] (Fin.cast hdim i))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [primePowerClassCount_def]; congr 1; ext i
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, Fin.cast hdim i = j := ⟨Fin.cast hdim i, rfl⟩
  simp only [PartitionTuple.castDim_apply]
  change p ^ partitionTupleFinTwo t.1 r _ (Fin.cast hdim i) =
    ![p ^ t.1, p ^ (r - t.1)] (Fin.cast hdim i)
  rw [hj]; fin_cases j <;> rfl

end ClassSumDimTwo

end TheoremThreeOne

/-! ## Dimension 2: Composite Product Formula and Unindexed-Prime Counterexample -/

section CorollaryThreeOne

/-- Closed product formula for `intInvFactorClassCount ![m₁, m₂]` where `m₁ = ∏ k, p k ^ t k` and
`m₂ = ∏ k, p k ^ (r k - t k)` across distinct primes `p` with `2 * t k ≤ r k`. -/
theorem intInvFactorClassCount_fin_two_distinctPrimes {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r t : Fin l → ℕ}
    (ht : ∀ k, 2 * t k ≤ r k) :
    intInvFactorClassCount ![∏ k : Fin l, p k ^ t k, ∏ k : Fin l, p k ^ (r k - t k)] =
      ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ 2 * t k ≠ r k),
        (p k ^ (r k - 2 * t k) + p k ^ (r k - 2 * t k - 1)) := by
  classical
  let α : ∀ k : Fin l, PartitionTuple 2 (r k) := fun k ↦ partitionTupleFinTwo (t k) (r k) (ht k)
  have hd : ∀ i : Fin 2,
      (![∏ k : Fin l, p k ^ t k, ∏ k : Fin l, p k ^ (r k - t k)] i) =
        ∏ k : Fin l, p k ^ α k i := fun i ↦ by fin_cases i <;> rfl
  rw [intInvFactorClassCount_eq_prod_distinctPrimes hp hinj α _ hd,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin l ↦ 2 * t k ≠ r k)]
  have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ 2 * t k ≠ r k),
        intPrimePowerClassCount (p k) (α k)) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ 2 * t k ≠ r k),
        (p k ^ (r k - 2 * t k) + p k ^ (r k - 2 * t k - 1)) :=
    Finset.prod_congr rfl fun k hk ↦ intPrimePowerClassCount_partitionTupleFinTwo_of_lt (hp k)
      (lt_of_le_of_ne (ht k) (Finset.mem_filter.mp hk).2)
  have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ ¬ 2 * t k ≠ r k),
        intPrimePowerClassCount (p k) (α k)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ intPrimePowerClassCount_partitionTupleFinTwo_of_eq (hp k)
      (not_not.mp (Finset.mem_filter.mp hk).2)
  rw [h1, h2, mul_one]

section LatticeCorollaryThreeOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Closed product formula for `f(m₁, m₂)` in a `2`-dimensional Euclidean lattice `Λ` when
`m₁ = ∏ k, p k ^ t k` and `m₂ = ∏ k, p k ^ (r k - t k)` across distinct primes `p` with
`2 * t k ≤ r k`. -/
theorem invFactorClassCount_fin_two_distinctPrimes (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r t : Fin l → ℕ}
    (ht : ∀ k, 2 * t k ≤ r k) :
    invFactorClassCount Λ
      (fun i ↦ ![∏ k : Fin l, p k ^ t k, ∏ k : Fin l, p k ^ (r k - t k)] (Fin.cast hdim i)) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ 2 * t k ≠ r k),
        (p k ^ (r k - 2 * t k) + p k ^ (r k - 2 * t k - 1)) := by
  rw [invFactorClassCount_eq_intInvFactorClassCount, intInvFactorClassCount_comp_finCast hdim]
  exact intInvFactorClassCount_fin_two_distinctPrimes hp hinj ht

/-- Named-factor formulation of `ZLattice.invFactorClassCount_fin_two_distinctPrimes` for
`m₁ = ∏ k, p k ^ t k` and `m₂ = ∏ k, p k ^ (r k - t k)`. -/
theorem invFactorClassCount_eq_prod_distinctPrimes_fin_two (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hdim : Module.finrank ℝ E = 2) {l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r t : Fin l → ℕ}
    (ht : ∀ k, 2 * t k ≤ r k) {m₁ m₂ : ℕ}
    (hm₁ : m₁ = ∏ k : Fin l, p k ^ t k) (hm₂ : m₂ = ∏ k : Fin l, p k ^ (r k - t k)) :
    invFactorClassCount Λ (fun i ↦ ![m₁, m₂] (Fin.cast hdim i)) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin l ↦ 2 * t k ≠ r k),
        (p k ^ (r k - 2 * t k) + p k ^ (r k - 2 * t k - 1)) := by
  rw [hm₁, hm₂]; exact invFactorClassCount_fin_two_distinctPrimes Λ hdim hp hinj ht

end LatticeCorollaryThreeOne

/-- Concrete `2`-dimensional counterexample on `ℤ² ⊂ ℝ²` (`l = 2`, `p = ![2, 3]`, `r = ![1, 1]`,
`t = ![0, 0]`, `m₁ = 1`, `m₂ = 6`) showing that `f(1, 6) = 12`, whereas replacing `p k` by any
single unindexed integer `q : ℕ` produces `(q + 1) ^ 2 ≠ 12`. -/
theorem invFactorClassCount_fin_two_ne_unindexed_prod :
    let Λ₀ : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
    let hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
    let p : Fin 2 → ℕ := ![2, 3]
    let r : Fin 2 → ℕ := ![1, 1]
    let t : Fin 2 → ℕ := ![0, 0]
    (∀ k, (p k).Prime) ∧ Function.Injective p ∧ (∀ k, 2 * t k ≤ r k) ∧
      invFactorClassCount Λ₀ (fun i ↦ ![1, 6] (Fin.cast hdim i)) = 12 ∧
      ∀ q : ℕ, invFactorClassCount Λ₀ (fun i ↦ ![1, 6] (Fin.cast hdim i)) ≠
        ∏ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ 2 * t k ≠ r k),
          (q ^ (r k - 2 * t k) + q ^ (r k - 2 * t k - 1)) := by
  intro Λ₀ hdim p r t
  have hp : ∀ k : Fin 2, (p k).Prime := fun k ↦ by fin_cases k <;> decide
  have hinj : Function.Injective p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  have ht : ∀ k : Fin 2, 2 * t k ≤ r k := fun k ↦ by fin_cases k <;> decide
  have hm₁ : (1 : ℕ) = ∏ k : Fin 2, p k ^ t k := by simp [Fin.prod_univ_two, p, t]
  have hm₂ : (6 : ℕ) = ∏ k : Fin 2, p k ^ (r k - t k) := by simp [Fin.prod_univ_two, p, r, t]
  have hfilter : Finset.univ.filter (fun k : Fin 2 ↦ 2 * t k ≠ r k) = Finset.univ := by
    ext k; fin_cases k <;> simp [r, t]
  have hcount : invFactorClassCount Λ₀ (fun i ↦ ![1, 6] (Fin.cast hdim i)) = 12 := by
    rw [invFactorClassCount_eq_prod_distinctPrimes_fin_two Λ₀ hdim hp hinj ht hm₁ hm₂, hfilter,
      Fin.prod_univ_two]; simp [p, r, t]
  refine ⟨hp, hinj, ht, hcount, fun q hq ↦ ?_⟩
  rw [hcount, hfilter, Fin.prod_univ_two] at hq
  simp only [r, t, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, tsub_zero,
    pow_one, tsub_self, pow_zero] at hq
  rcases q with _ | _ | _ | q
  · simp at hq
  · simp at hq
  · simp at hq
  · have hsq : 4 * 4 ≤ (q + 3 + 1) * (q + 3 + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [← hq] at hsq
    omega

end CorollaryThreeOne

end ZLattice

/-! ## Dimension 3: HNF-to-SNF Reduction -/

namespace Matrix
open _root_.Matrix

section DimThreeHNFToSNF

/-- First `p`-adic valuation minimum `s = min(r₁, r₂, r₃, ord_p(H 0 1), ord_p(H 0 2), ord_p(H 1 2))`
of a `3 × 3` integer matrix `H` with diagonal exponents `r₁, r₂, r₃`. -/
noncomputable def hnfThreeFirstExp (p r₁ r₂ r₃ : ℕ) (H : Matrix (Fin 3) (Fin 3) ℤ) : ℕ :=
  (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (min (r₃ : ℕ∞)
    (min (emultiplicity (p : ℤ) (H 0 1))
      (min (emultiplicity (p : ℤ) (H 0 2)) (emultiplicity (p : ℤ) (H 1 2))))))).toNat

/-- Definitional equation unfolding `Matrix.hnfThreeFirstExp`. -/
theorem hnfThreeFirstExp_def (p r₁ r₂ r₃ : ℕ) (H : Matrix (Fin 3) (Fin 3) ℤ) :
    hnfThreeFirstExp p r₁ r₂ r₃ H =
      (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (min (r₃ : ℕ∞)
        (min (emultiplicity (p : ℤ) (H 0 1))
          (min (emultiplicity (p : ℤ) (H 0 2)) (emultiplicity (p : ℤ) (H 1 2))))))).toNat := rfl

/-- Second `p`-adic valuation minimum
`t = min(r₁ + r₂, r₂ + r₃, r₁ + r₃, r₁ + ord_p(H 1 2), r₃ + ord_p(H 0 1), u)` with
`u = ord_p(H 0 1 * H 1 2 - p ^ r₂ * H 0 2)` of a `3 × 3` matrix `H`. -/
noncomputable def hnfThreeSecondExp (p r₁ r₂ r₃ : ℕ) (H : Matrix (Fin 3) (Fin 3) ℤ) : ℕ :=
  (min ((r₁ + r₂ : ℕ) : ℕ∞) (min ((r₂ + r₃ : ℕ) : ℕ∞) (min ((r₁ + r₃ : ℕ) : ℕ∞)
    (min ((r₁ : ℕ∞) + emultiplicity (p : ℤ) (H 1 2))
      (min ((r₃ : ℕ∞) + emultiplicity (p : ℤ) (H 0 1))
        (emultiplicity (p : ℤ) (H 0 1 * H 1 2 - (p : ℤ) ^ r₂ * H 0 2))))))).toNat

/-- Definitional equation unfolding `Matrix.hnfThreeSecondExp`. -/
theorem hnfThreeSecondExp_def (p r₁ r₂ r₃ : ℕ) (H : Matrix (Fin 3) (Fin 3) ℤ) :
    hnfThreeSecondExp p r₁ r₂ r₃ H =
      (min ((r₁ + r₂ : ℕ) : ℕ∞) (min ((r₂ + r₃ : ℕ) : ℕ∞) (min ((r₁ + r₃ : ℕ) : ℕ∞)
        (min ((r₁ : ℕ∞) + emultiplicity (p : ℤ) (H 1 2))
          (min ((r₃ : ℕ∞) + emultiplicity (p : ℤ) (H 0 1))
            (emultiplicity (p : ℤ) (H 0 1 * H 1 2 - (p : ℤ) ^ r₂ * H 0 2))))))).toNat := rfl

private lemma natCast_hnfThreeFirstExp (p r₁ r₂ r₃ : ℕ) (H : Matrix (Fin 3) (Fin 3) ℤ) :
    (hnfThreeFirstExp p r₁ r₂ r₃ H : ℕ∞) =
      min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (min (r₃ : ℕ∞)
        (min (emultiplicity (p : ℤ) (H 0 1))
          (min (emultiplicity (p : ℤ) (H 0 2)) (emultiplicity (p : ℤ) (H 1 2)))))) :=
  ENat.natCast_toNat (((min_le_left _ _).trans_lt (ENat.natCast_lt_top r₁)).ne)

private lemma natCast_hnfThreeSecondExp (p r₁ r₂ r₃ : ℕ) (H : Matrix (Fin 3) (Fin 3) ℤ) :
    (hnfThreeSecondExp p r₁ r₂ r₃ H : ℕ∞) =
      min ((r₁ + r₂ : ℕ) : ℕ∞) (min ((r₂ + r₃ : ℕ) : ℕ∞) (min ((r₁ + r₃ : ℕ) : ℕ∞)
        (min ((r₁ : ℕ∞) + emultiplicity (p : ℤ) (H 1 2))
          (min ((r₃ : ℕ∞) + emultiplicity (p : ℤ) (H 0 1))
            (emultiplicity (p : ℤ) (H 0 1 * H 1 2 - (p : ℤ) ^ r₂ * H 0 2)))))) :=
  ENat.natCast_toNat (((min_le_left _ _).trans_lt (ENat.natCast_lt_top (r₁ + r₂))).ne)

/-- For `H ∈ Matrix.HNFSet 3 (p ^ r)` with prime `p` and diagonal entries `p ^ r₁, p ^ r₂, p ^ r₃`,
the diagonal exponents satisfy `r₁ + r₂ + r₃ = r`. -/
theorem HNFSet.add_diag_exp_eq_fin_three {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) : r₁ + r₂ + r₃ = r := by
  have hdet : H.1 0 0 * H.1 1 1 * H.1 2 2 = ((p ^ r : ℕ) : ℤ) := by
    simpa [Fin.prod_univ_three,
      mul_assoc] using (Matrix.IsRowHNF.det_eq_prod_diag H.isRowHNF).symm.trans H.det_eq
  rw [hr₁, hr₂, hr₃, ← pow_add, ← pow_add] at hdet
  exact Nat.pow_right_injective hp.one_lt (Int.ofNat.inj (by simpa using hdet))

/-- Explicit evaluation of all nine `2 × 2` cofactor determinants of `H ∈ Matrix.HNFSet 3 m` with
diagonal entries `p ^ r₁, p ^ r₂, p ^ r₃`: the three lower-left cofactor minors vanish and the
remaining six equal `p ^ (r₂ + r₃)`, `p ^ r₃ * H 0 1`, `p ^ (r₁ + r₃)`,
`H 0 1 * H 1 2 - p ^ r₂ * H 0 2`, `p ^ r₁ * H 1 2`, and `p ^ (r₁ + r₂)`. -/
theorem HNFSet.det_submatrix_succAbove_fin_three {m p r₁ r₂ r₃ : ℕ} (H : Matrix.HNFSet 3 m)
    (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁) (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂)
    (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    (H.1.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det = (p : ℤ) ^ (r₂ + r₃) ∧
    (H.1.submatrix (0 : Fin 3).succAbove (1 : Fin 3).succAbove).det = 0 ∧
    (H.1.submatrix (0 : Fin 3).succAbove (2 : Fin 3).succAbove).det = 0 ∧
    (H.1.submatrix (1 : Fin 3).succAbove (0 : Fin 3).succAbove).det = (p : ℤ) ^ r₃ * H.1 0 1 ∧
    (H.1.submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove).det = (p : ℤ) ^ (r₁ + r₃) ∧
    (H.1.submatrix (1 : Fin 3).succAbove (2 : Fin 3).succAbove).det = 0 ∧
    (H.1.submatrix (2 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
      H.1 0 1 * H.1 1 2 - (p : ℤ) ^ r₂ * H.1 0 2 ∧
    (H.1.submatrix (2 : Fin 3).succAbove (1 : Fin 3).succAbove).det = (p : ℤ) ^ r₁ * H.1 1 2 ∧
    (H.1.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove).det = (p : ℤ) ^ (r₁ + r₂) := by
  have h10 : H.1 1 0 = 0 := (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (by decide : (1 : Fin
    3) > 0)
  have h20 : H.1 2 0 = 0 := (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (by decide : (2 : Fin
    3) > 0)
  have h21 : H.1 2 1 = 0 := (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (by decide : (2 : Fin
    3) > 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [Matrix.det_fin_two]
      simp only [submatrix_apply, Fin.succAbove_zero, Fin.isValue, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
      try dsimp [Fin.succAbove]
      simp only [Fin.isValue, hr₁, hr₂, hr₃, h10, h20, h21, pow_add]; ring

/-- For `H ∈ Matrix.HNFSet 3 (p ^ r)` with prime `p` and diagonal entries `p ^ r₁, p ^ r₂, p ^ r₃`,
the first minor determinant GCD `D₁(H)` equals `p ^ s` where `s = hnfThreeFirstExp p r₁ r₂ r₃ H`. -/
theorem HNFSet.minorGcdAt_one_fin_three {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    (Matrix.minorGcdAt H.1) 1 = p ^ hnfThreeFirstExp p r₁ r₂ r₃ H.1 := by
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h10 : H.1 1 0 = 0 := (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (by decide : (1 : Fin
    3) > 0)
  have h20 : H.1 2 0 = 0 := (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (by decide : (2 : Fin
    3) > 0)
  have h21 : H.1 2 1 = 0 := (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (by decide : (2 : Fin
    3) > 1)
  rw [Matrix.minorGcdAt_one]
  refine finset_gcd_natAbs_eq_prime_pow hp Finset.univ (fun q : Fin 3 × Fin 3 ↦ H.1 q.1 q.2)
    ⟨(0, 0), Finset.mem_univ _, r₁, by rw [hr₁, Int.natAbs_pow, Int.natAbs_natCast]⟩ ?_
  rw [natCast_hnfThreeFirstExp]
  let f : Fin 3 × Fin 3 → ℕ∞ := fun q ↦ emultiplicity (p : ℤ) (H.1 q.1 q.2)
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
    · have h := Finset.inf_le (f := f) (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3)))
      simpa only [f, hr₁, emultiplicity_pow_self_of_prime hpZ] using h
    · have h := Finset.inf_le (f := f) (Finset.mem_univ ((1 : Fin 3), (1 : Fin 3)))
      simpa only [f, hr₂, emultiplicity_pow_self_of_prime hpZ] using h
    · have h := Finset.inf_le (f := f) (Finset.mem_univ ((2 : Fin 3), (2 : Fin 3)))
      simpa only [f, hr₃, emultiplicity_pow_self_of_prime hpZ] using h
    · exact Finset.inf_le (f := f) (Finset.mem_univ ((0 : Fin 3), (1 : Fin 3)))
    · exact Finset.inf_le (f := f) (Finset.mem_univ ((0 : Fin 3), (2 : Fin 3)))
    · exact Finset.inf_le (f := f) (Finset.mem_univ ((1 : Fin 3), (2 : Fin 3)))
  · refine Finset.le_inf fun ⟨i, j⟩ _ ↦ ?_
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, hr₁, emultiplicity_pow_self_of_prime hpZ]; exact min_le_left _ _
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · simp [h10]
    · simp only [Fin.mk_one, hr₂, emultiplicity_pow_self_of_prime hpZ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    · simp [h20]
    · simp [h21]
    · simp only [Fin.reduceFinMk, hr₃, emultiplicity_pow_self_of_prime hpZ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- For `H ∈ Matrix.HNFSet 3 (p ^ r)` with prime `p` and diagonal entries `p ^ r₁, p ^ r₂, p ^ r₃`,
the second minor determinant GCD `D₂(H)` equals `p ^ t` where
`t = hnfThreeSecondExp p r₁ r₂ r₃ H`. -/
theorem HNFSet.minorGcdAt_two_fin_three {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    (Matrix.minorGcdAt H.1) 2 = p ^ hnfThreeSecondExp p r₁ r₂ r₃ H.1 := by
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22⟩ :=
    H.det_submatrix_succAbove_fin_three hr₁ hr₂ hr₃
  rw [Matrix.minorGcdAt_two_fin_three]
  refine finset_gcd_natAbs_eq_prime_pow hp Finset.univ
    (fun q : Fin 3 × Fin 3 ↦ (H.1.submatrix q.1.succAbove q.2.succAbove).det)
    ⟨(2, 2), Finset.mem_univ _, r₁ + r₂, by rw [hd22, Int.natAbs_pow, Int.natAbs_natCast]⟩ ?_
  rw [natCast_hnfThreeSecondExp]
  let g : Fin 3 × Fin 3 → ℕ∞ :=
    fun q ↦ emultiplicity (p : ℤ) (H.1.submatrix q.1.succAbove q.2.succAbove).det
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
    · have h := Finset.inf_le (f := g) (Finset.mem_univ ((2 : Fin 3), (2 : Fin 3)))
      dsimp only [g] at h; rw [hd22, emultiplicity_pow_self_of_prime hpZ] at h; exact h
    · have h := Finset.inf_le (f := g) (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3)))
      dsimp only [g] at h; rw [hd00, emultiplicity_pow_self_of_prime hpZ] at h; exact h
    · have h := Finset.inf_le (f := g) (Finset.mem_univ ((1 : Fin 3), (1 : Fin 3)))
      dsimp only [g] at h; rw [hd11, emultiplicity_pow_self_of_prime hpZ] at h; exact h
    · have h := Finset.inf_le (f := g) (Finset.mem_univ ((2 : Fin 3), (1 : Fin 3)))
      dsimp only [g] at h
      rw [hd21, emultiplicity_mul hpZ, emultiplicity_pow_self_of_prime hpZ] at h; exact h
    · have h := Finset.inf_le (f := g) (Finset.mem_univ ((1 : Fin 3), (0 : Fin 3)))
      dsimp only [g] at h
      rw [hd10, emultiplicity_mul hpZ, emultiplicity_pow_self_of_prime hpZ] at h; exact h
    · have h := Finset.inf_le (f := g) (Finset.mem_univ ((2 : Fin 3), (0 : Fin 3)))
      dsimp only [g] at h; rw [hd20] at h; exact h
  · refine Finset.le_inf fun ⟨i, j⟩ _ ↦ ?_
    match i, j with
    | 0, 0 =>
      dsimp only [g]; rw [hd00, emultiplicity_pow_self_of_prime hpZ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    | 0, 1 => dsimp only [g]; rw [hd01, emultiplicity_zero_right]; exact le_top
    | 0, 2 => dsimp only [g]; rw [hd02, emultiplicity_zero_right]; exact le_top
    | 1, 0 =>
      dsimp only [g]; rw [hd10, emultiplicity_mul hpZ, emultiplicity_pow_self_of_prime hpZ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    | 1, 1 =>
      dsimp only [g]; rw [hd11, emultiplicity_pow_self_of_prime hpZ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    | 1, 2 => dsimp only [g]; rw [hd12, emultiplicity_zero_right]; exact le_top
    | 2, 0 =>
      dsimp only [g]; rw [hd20]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    | 2, 1 =>
      dsimp only [g]; rw [hd21, emultiplicity_mul hpZ, emultiplicity_pow_self_of_prime hpZ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    | 2, 2 => dsimp only [g]; rw [hd22, emultiplicity_pow_self_of_prime hpZ]; exact min_le_left _ _

private lemma hnfThree_le_st_tr {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    hnfThreeFirstExp p r₁ r₂ r₃ H.1 ≤ hnfThreeSecondExp p r₁ r₂ r₃ H.1 ∧
      hnfThreeSecondExp p r₁ r₂ r₃ H.1 ≤ r := by
  have hdvd12 : (Matrix.minorGcdAt H.1) 1 ∣ (Matrix.minorGcdAt H.1) 2 :=
    (Matrix.minorGcdAt_dvd_succ H.1) 1
  have hdvd23 : (Matrix.minorGcdAt H.1) 2 ∣ (Matrix.minorGcdAt H.1) 3 :=
    (Matrix.minorGcdAt_dvd_succ H.1) 2
  rw [H.minorGcdAt_one_fin_three hp hr₁ hr₂ hr₃,
    H.minorGcdAt_two_fin_three hp hr₁ hr₂ hr₃] at hdvd12
  rw [H.minorGcdAt_two_fin_three hp hr₁ hr₂ hr₃, (Matrix.minorGcdAt_eq_natAbs_det H.1), H.det_eq,
    Int.natAbs_natCast] at hdvd23
  exact ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd12,
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd23⟩

/-- First invariant factor `d₀(H) = p ^ s` of `H ∈ Matrix.HNFSet 3 (p ^ r)`. -/
theorem HNFSet.invariantFactor_zero_fin_three {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    (Matrix.invariantFactor H.1) 0 = p ^ hnfThreeFirstExp p r₁ r₂ r₃ H.1 := by
  rw [Matrix.invariantFactor_zero]
  exact H.minorGcdAt_one_fin_three hp hr₁ hr₂ hr₃

/-- Second invariant factor `d₁(H) = p ^ (t - s)` of `H ∈ Matrix.HNFSet 3 (p ^ r)`. -/
theorem HNFSet.invariantFactor_one_fin_three {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    (Matrix.invariantFactor H.1) 1 =
      p ^ (hnfThreeSecondExp p r₁ r₂ r₃ H.1 - hnfThreeFirstExp p r₁ r₂ r₃ H.1) := by
  have hst := (hnfThree_le_st_tr hp H hr₁ hr₂ hr₃).1
  rw [Matrix.invariantFactor_def]
  change (Matrix.minorGcdAt H.1) 2 / (Matrix.minorGcdAt H.1) 1 = _
  rw [H.minorGcdAt_two_fin_three hp hr₁ hr₂ hr₃, H.minorGcdAt_one_fin_three hp hr₁ hr₂ hr₃]
  exact Nat.pow_div hst hp.pos

/-- Third invariant factor `d₂(H) = p ^ (r - t)` of `H ∈ Matrix.HNFSet 3 (p ^ r)`. -/
theorem HNFSet.invariantFactor_two_fin_three {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    (Matrix.invariantFactor H.1) 2 = p ^ (r - hnfThreeSecondExp p r₁ r₂ r₃ H.1) := by
  have htr := (hnfThree_le_st_tr hp H hr₁ hr₂ hr₃).2
  rw [Matrix.invariantFactor_def]
  change (Matrix.minorGcdAt H.1) 3 / (Matrix.minorGcdAt H.1) 2 = _
  rw [(Matrix.minorGcdAt_eq_natAbs_det H.1), H.det_eq, Int.natAbs_natCast,
    H.minorGcdAt_two_fin_three hp hr₁ hr₂ hr₃]
  exact Nat.pow_div htr hp.pos

/-- Monotonicity inequalities `s ≤ t - s` and `t - s ≤ r - t` for the `p`-adic minor valuation
exponents of `H ∈ Matrix.HNFSet 3 (p ^ r)`. -/
theorem HNFSet.exp_chain_fin_three {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    hnfThreeFirstExp p r₁ r₂ r₃ H.1 ≤
        hnfThreeSecondExp p r₁ r₂ r₃ H.1 - hnfThreeFirstExp p r₁ r₂ r₃ H.1 ∧
      hnfThreeSecondExp p r₁ r₂ r₃ H.1 - hnfThreeFirstExp p r₁ r₂ r₃ H.1 ≤
        r - hnfThreeSecondExp p r₁ r₂ r₃ H.1 := by
  have hd01 := Matrix.invariantFactor_dvd_succ (Matrix.IsRowHNF.det_ne_zero H.isRowHNF) (by
    decide : 0 + 1 < 3)
  have hd12 := Matrix.invariantFactor_dvd_succ (Matrix.IsRowHNF.det_ne_zero H.isRowHNF) (by
    decide : 1 + 1 < 3)
  rw [H.invariantFactor_zero_fin_three hp hr₁ hr₂ hr₃,
    H.invariantFactor_one_fin_three hp hr₁ hr₂ hr₃] at hd01
  rw [H.invariantFactor_one_fin_three hp hr₁ hr₂ hr₃,
    H.invariantFactor_two_fin_three hp hr₁ hr₂ hr₃] at hd12
  exact ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd01,
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd12⟩

/-- The Smith normal form of `H ∈ Matrix.HNFSet 3 (p ^ r)` with diagonal exponents `r₁, r₂, r₃` is
`diag(p ^ s, p ^ (t - s), p ^ (r - t))`. -/
theorem HNFSet.snfMatrix_fin_three {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (H : Matrix.HNFSet 3 (p ^ r)) (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁)
    (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂) (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    let s := hnfThreeFirstExp p r₁ r₂ r₃ H.1
    let t := hnfThreeSecondExp p r₁ r₂ r₃ H.1
    (Matrix.snfMatrix H.1) = Matrix.diagonal ![(p : ℤ) ^ s, (p : ℤ) ^ (t - s),
      (p : ℤ) ^ (r - t)] := by
  intro s t; rw [Matrix.snfMatrix_def]; congr 1; ext i; fin_cases i
  · simp [s, H.invariantFactor_zero_fin_three hp hr₁ hr₂ hr₃]
  · simp [s, t, H.invariantFactor_one_fin_three hp hr₁ hr₂ hr₃]
  · simp [t, H.invariantFactor_two_fin_three hp hr₁ hr₂ hr₃]

end DimThreeHNFToSNF

end Matrix

namespace ZLattice
open _root_.ZLattice

section DimThreeSublatticeSNF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- For a sublattice `S` of index `p ^ r` in a `3`-dimensional lattice `Λ` with HNF matrix `H`
having diagonal entries `p ^ r₁, p ^ r₂, p ^ r₃`, the invariant factors of `S` are
`(p ^ s, p ^ (t - s), p ^ (r - t))`, so `S ∈ 𝒮(p ^ s, p ^ (t - s), p ^ (r - t))`. -/
theorem Sublattice.invariantFactor_fin_three (hdim : Module.finrank ℝ E = 3)
    (b : Module.Basis (Fin 3) ℤ Λ) {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (S : {S : Sublattice Λ // S.index = p ^ r}) {H : Matrix.HNFSet 3 (p ^ r)}
    (hH : sublatticeEquivHNF b (p ^ r) S = H)
    (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁) (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂)
    (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    let h₁₂ := H.1 0 1
    let h₁₃ := H.1 0 2
    let h₂₃ := H.1 1 2
    let u := emultiplicity (p : ℤ) (h₁₂ * h₂₃ - (p : ℤ) ^ r₂ * h₁₃)
    let s := (min (r₁ : ℕ∞) (min (r₂ : ℕ∞) (min (r₃ : ℕ∞)
      (min (emultiplicity (p : ℤ) h₁₂)
        (min (emultiplicity (p : ℤ) h₁₃) (emultiplicity (p : ℤ) h₂₃)))))).toNat
    let t := (min ((r₁ + r₂ : ℕ) : ℕ∞) (min ((r₂ + r₃ : ℕ) : ℕ∞) (min ((r₁ + r₃ : ℕ) : ℕ∞)
      (min ((r₁ : ℕ∞) + emultiplicity (p : ℤ) h₂₃)
        (min ((r₃ : ℕ∞) + emultiplicity (p : ℤ) h₁₂) u))))).toNat
    S.1.invariantFactor = fun i ↦ ![p ^ s, p ^ (t - s), p ^ (r - t)] (Fin.cast hdim i) :=
      by
  intro h₁₂ h₁₃ h₂₃ u s t
  have hrow : (Matrix.rowLattice H.1) =
      (S.1.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin 3 → ℤ)) :=
    hH ▸ rowLattice_sublatticeEquivHNF b (p ^ r) S
  ext i
  have hinv := Sublattice.invariantFactor_eq_of_rowLattice_eq b hdim.symm hrow (Fin.cast hdim i)
  rw [Fin.cast_cast, Fin.cast_eq_self] at hinv
  rw [← hinv]
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, Fin.cast hdim i = j := ⟨Fin.cast hdim i, rfl⟩
  rw [hj]; fin_cases j
  · exact H.invariantFactor_zero_fin_three hp hr₁ hr₂ hr₃
  · exact H.invariantFactor_one_fin_three hp hr₁ hr₂ hr₃
  · exact H.invariantFactor_two_fin_three hp hr₁ hr₂ hr₃

/-- Under the hypotheses of `ZLattice.Sublattice.invariantFactor_fin_three`, `S` belongs to the
prime-power unimodular equivalence class `𝒮_{(s, t - s, r - t)}(p)` indexed by
`ZLattice.partitionTupleFinThree`. -/
theorem Sublattice.mem_primePowerClass_fin_three (hdim : Module.finrank ℝ E = 3)
    (b : Module.Basis (Fin 3) ℤ Λ) {p r r₁ r₂ r₃ : ℕ} (hp : p.Prime)
    (S : {S : Sublattice Λ // S.index = p ^ r}) {H : Matrix.HNFSet 3 (p ^ r)}
    (hH : sublatticeEquivHNF b (p ^ r) S = H)
    (hr₁ : H.1 0 0 = (p : ℤ) ^ r₁) (hr₂ : H.1 1 1 = (p : ℤ) ^ r₂)
    (hr₃ : H.1 2 2 = (p : ℤ) ^ r₃) :
    let s := Matrix.hnfThreeFirstExp p r₁ r₂ r₃ H.1
    let t := Matrix.hnfThreeSecondExp p r₁ r₂ r₃ H.1
    let hchain := H.exp_chain_fin_three hp hr₁ hr₂ hr₃
    S.1.invariantFactor =
      fun i ↦ p ^ ((partitionTupleFinThree s t r hchain.1 hchain.2).castDim hdim.symm i) := by
  intro s t hchain
  rw [Sublattice.invariantFactor_fin_three hdim b hp S hH hr₁ hr₂ hr₃]
  ext i
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, Fin.cast hdim i = j := ⟨Fin.cast hdim i, rfl⟩
  simp only [PartitionTuple.castDim_apply]
  change ![p ^ s, p ^ (t - s), p ^ (r - t)] (Fin.cast hdim i) =
    p ^ partitionTupleFinThree s t r hchain.1 hchain.2 (Fin.cast hdim i)
  rw [hj]; fin_cases j <;> rfl

end DimThreeSublatticeSNF

end ZLattice

end Papers.arxiv_2310_12519
