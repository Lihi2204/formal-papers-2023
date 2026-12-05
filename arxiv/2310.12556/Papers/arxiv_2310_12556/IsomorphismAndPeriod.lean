module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Gholami, Zahra Gholami, "An
   Efficient Algorithm for Counting Cycles in QC and APM LDPC Codes", arXiv:2310.12556 (v1),
   https://arxiv.org/abs/2310.12556v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_12556/README.md.
-/

public import Papers.arxiv_2310_12556.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Dihedral Chain Isomorphism, Subset Periods, and Repetition Multiplicities

Formalization of dihedral isomorphism classes of `2l`-cycle chains, `k`-adic cycle-chain
encodings, block row-offset sets `A(i, j)`, subset periods `p_m(A)` and coset partitions, and
minimal translational periods `e` and repetition counts `n(L)` for QC-LDPC cycle chains.

## Main declarations

* `Papers.arxiv_2310_12556.rotateChain`, `Papers.arxiv_2310_12556.reverseChain`, and
  `Papers.arxiv_2310_12556.IsomorphicChains`: cyclic shifts and reversals of `2l`-cycle chains,
  the resulting equivalence relation (`equivalence_isomorphicChains`), and preservation of the
  QC closure condition (`isQCCycleChain_of_isomorphic`).
* `Papers.arxiv_2310_12556.kAdicForward`, `Papers.arxiv_2310_12556.kAdicBackward`, and
  `Papers.arxiv_2310_12556.isomorphicChains_iff_kAdic`: forward and backward `k`-adic chain
  encodings and characterization of chain isomorphism modulo `k ^ (2 * l) - 1`.
* `Papers.arxiv_2310_12556.chainRowOffset`, `Papers.arxiv_2310_12556.blockRowSet`,
  `Papers.arxiv_2310_12556.subsetPeriod`, and `Papers.arxiv_2310_12556.cosetOrbit`: block
  row-offset sets `A(i, j)`, minimal additive period `p_m(A)`, coset orbits, partition and
  divisibility properties (`exists_cosetOrbit_partition_of_finset`, `subsetPeriod_dvd_m`,
  `cosetOrbit_eq_or_disjoint`, `card_cosetOrbit_dvd_gcd`, `eq_cosetOrbit_iff`), and the
  prime-modulus criteria (`subsetPeriod_prime_eq_one_or_self`, `subsetPeriod_prime_eq_one_iff`).
* `Papers.arxiv_2310_12556.IsChainPeriod`, `Papers.arxiv_2310_12556.minChainPeriod`,
  `Papers.arxiv_2310_12556.chainRepetition`, `Papers.arxiv_2310_12556.repeatedBlockSet`,
  `Papers.arxiv_2310_12556.two_le_minChainPeriod`,
  `Papers.arxiv_2310_12556.zmod_dvd_sub_iff_mem_coset`,
  `Papers.arxiv_2310_12556.zmod_coset_partition_gcd`,
  `Papers.arxiv_2310_12556.chainRepetition_dvd_m`, and
  `Papers.arxiv_2310_12556.subsetPeriod_blockRowSet_dvd`: minimal translational periodicity,
  coset partitioning by `gcd(s, m)`, divisibility `n(L) ∣ m`, and invariance of `A(i, j)` under
  shifts by `m / n(L)`.

## Source correspondence

* `elsarticle-template-num.tex` (`arXiv:2310.12556v1`):
  * Section 3: chain isomorphism (`\label{def-isomorph}`, line 405), block row sets
    `A(i, j)` (line 410), subset period `p_m(A)` (line 413), coset orbit decomposition
    (`\label{lem1}`, line 416), period divisibility remark (`\label{rem1}`, line 424), prime-`m`
    remark (line 429), `I(L)` and `n(L)` (line 434), `gcd(s, m)` partition (`\label{lem2}`,
    line 448), and period divisibility (`\label{lem3}`, line 454).
  * Section 4: `k`-adic chain representations `b^\to(L)` and `b^\leftarrow(L)`.

## Formalization Notes

* `elsarticle-template-num.tex` (`arXiv:2310.12556v1`, Section 3
  `\label{sec2}`, lines 454–460): under the Section 3 standing convention
  restricting to allowable cycle chains (line 403), `n(L) ∣ m` holds (`chainRepetition_dvd_m`,
  with allowability essential as shown in `ExamplesAndErrata.lean`), whereas
  `p_m(A(i, j)) = m / n(L)` for `(i, j) ∈ I(L)` fails even for allowable QC cycle chains when a
  repeated block `(i, j)` is visited multiple times within one minimal period. Theorem
  `subsetPeriod_blockRowSet_dvd` proves the sharp divisibility `p_m(A(i, j)) ∣ m / n(L)`.
-/

public section

namespace Papers.arxiv_2310_12556

/-! ### Dihedral Chain Isomorphism and `k`-Adic Encodings -/

section DihedralIsomorphism

/-- Cyclic shift of a `2l`-cycle chain `L` by `s` steps in `ZMod l`. -/
def rotateChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (s : ZMod l) : CycleChain B l where
  rowIdx t := L.rowIdx (t + s)
  colIdx t := L.colIdx (t + s)
  row_mem_left t := L.row_mem_left (t + s)
  row_mem_right t := by
    rw [add_right_comm t 1 s]
    exact L.row_mem_right (t + s)
  row_ne_next t := by
    rw [add_right_comm t 1 s]
    exact L.row_ne_next (t + s)
  col_ne_next t := by
    rw [add_right_comm t 1 s]
    exact L.col_ne_next (t + s)

/-- Reversal of a `2l`-cycle chain `L`, reading `(i_0, j_{l-1}, i_{l-1}, ..., i_1, j_0)`. -/
def reverseChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : CycleChain B l where
  rowIdx t := L.rowIdx (-t)
  colIdx t := L.colIdx (-t - 1)
  row_mem_left t := by
    have h : (-t - 1) + 1 = -t := sub_add_cancel (-t) 1
    simpa only [h] using L.row_mem_right (-t - 1)
  row_mem_right t := by
    have h : -(t + 1) = -t - 1 := by abel
    rw [h]
    exact L.row_mem_left (-t - 1)
  row_ne_next t := by
    have h1 : (-t - 1) + 1 = -t := sub_add_cancel (-t) 1
    have h2 : -(t + 1) = -t - 1 := by abel
    simpa only [h1, h2] using (L.row_ne_next (-t - 1)).symm
  col_ne_next t := by
    have h1 : ((-t - 1) - 1) + 1 = -t - 1 := sub_add_cancel (-t - 1) 1
    have h2 : -(t + 1) - 1 = (-t - 1) - 1 := by abel
    simpa only [h1, h2] using (L.col_ne_next ((-t - 1) - 1)).symm

@[simp]
theorem rotateChain_rowIdx {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (s t : ZMod l) :
    (rotateChain L s).rowIdx t = L.rowIdx (t + s) := by rfl

@[simp]
theorem rotateChain_colIdx {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (s t : ZMod l) :
    (rotateChain L s).colIdx t = L.colIdx (t + s) := by rfl

/-- Definitional expansion of `rotateChain`. -/
theorem rotateChain_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (s : ZMod l) :
    rotateChain L s =
      { rowIdx := fun t ↦ L.rowIdx (t + s)
        colIdx := fun t ↦ L.colIdx (t + s)
        row_mem_left := fun t ↦ L.row_mem_left (t + s)
        row_mem_right := fun t ↦ by rw [add_right_comm t 1 s]; exact L.row_mem_right (t + s)
        row_ne_next := fun t ↦ by rw [add_right_comm t 1 s]; exact L.row_ne_next (t + s)
        col_ne_next := fun t ↦ by rw [add_right_comm t 1 s]; exact L.col_ne_next (t + s) } := by
  ext t <;> rfl

@[simp]
theorem reverseChain_rowIdx {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (t : ZMod l) :
    (reverseChain L).rowIdx t = L.rowIdx (-t) := by rfl

@[simp]
theorem reverseChain_colIdx {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (t : ZMod l) :
    (reverseChain L).colIdx t = L.colIdx (-t - 1) := by rfl

/-- Definitional expansion of `reverseChain`. -/
theorem reverseChain_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    reverseChain L =
      { rowIdx := fun t ↦ L.rowIdx (-t)
        colIdx := fun t ↦ L.colIdx (-t - 1)
        row_mem_left := fun t ↦ by
          simpa only [sub_add_cancel (-t) 1] using L.row_mem_right (-t - 1)
        row_mem_right := fun t ↦ by
          rw [show -(t + 1) = -t - 1 by abel]; exact L.row_mem_left (-t - 1)
        row_ne_next := fun t ↦ by
          simpa only [sub_add_cancel (-t) 1, show -(t + 1) = -t - 1 by abel] using
            (L.row_ne_next (-t - 1)).symm
        col_ne_next := fun t ↦ by
          simpa only [sub_add_cancel (-t - 1) 1, show -(t + 1) - 1 = (-t - 1) - 1 by abel] using
            (L.col_ne_next ((-t - 1) - 1)).symm } := by
  ext t <;> rfl

@[simp]
theorem rotateChain_zero {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : rotateChain L 0 = L := by
  ext t <;> simp

@[simp]
theorem rotateChain_rotateChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (s₁ s₂ : ZMod l) :
    rotateChain (rotateChain L s₁) s₂ = rotateChain L (s₁ + s₂) := by
  have h : ∀ t : ZMod l, t + s₂ + s₁ = t + (s₁ + s₂) := fun t ↦ by
    rw [add_assoc, add_comm s₂ s₁]
  ext t
  · exact congr_arg Fin.val (congr_arg L.rowIdx (h t))
  · exact congr_arg Fin.val (congr_arg L.colIdx (h t))

@[simp]
theorem reverseChain_reverseChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : reverseChain (reverseChain L) = L := by
  ext t
  · exact congr_arg Fin.val (congr_arg L.rowIdx (neg_neg t))
  · exact congr_arg Fin.val (congr_arg L.colIdx (show -(-t - 1) - 1 = t by abel))

theorem reverseChain_rotateChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (s : ZMod l) :
    reverseChain (rotateChain L s) = rotateChain (reverseChain L) (-s) := by
  ext t
  · exact congr_arg Fin.val (congr_arg L.rowIdx (show -t + s = -(t + -s) by abel))
  · exact congr_arg Fin.val (congr_arg L.colIdx (show -t - 1 + s = -(t + -s) - 1 by abel))

/-- Two `2l`-cycle chains `L₁` and `L₂` are isomorphic if `L₁` is obtained from `L₂` by a
cyclic shift, possibly preceded by reversal. -/
def IsomorphicChains {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L₁ L₂ : CycleChain B l) : Prop :=
  ∃ s : ZMod l, L₁ = rotateChain L₂ s ∨ L₁ = rotateChain (reverseChain L₂) s

/-- Unfolding equivalence for `IsomorphicChains`. -/
theorem isomorphicChains_iff {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L₁ L₂ : CycleChain B l) :
    IsomorphicChains L₁ L₂ ↔
      ∃ s : ZMod l, L₁ = rotateChain L₂ s ∨ L₁ = rotateChain (reverseChain L₂) s := by
  rfl

/-- Chain isomorphism is an equivalence relation on `CycleChain B l`. -/
theorem equivalence_isomorphicChains {v k l : ℕ} [NeZero l] {B : BlockDesign v k} :
    Equivalence (@IsomorphicChains v k l _ B) where
  refl L := ⟨0, Or.inl (rotateChain_zero L).symm⟩
  symm := by
    rintro L₁ L₂ ⟨s, rfl | rfl⟩
    · exact ⟨-s, Or.inl (by simp)⟩
    · refine ⟨s, Or.inr ?_⟩
      rw [reverseChain_rotateChain, rotateChain_rotateChain, reverseChain_reverseChain]
      simp
  trans := by
    rintro L₁ L₂ L₃ ⟨s₁, rfl | rfl⟩ ⟨s₂, rfl | rfl⟩
    · exact ⟨s₂ + s₁, Or.inl (rotateChain_rotateChain L₃ s₂ s₁)⟩
    · exact ⟨s₂ + s₁, Or.inr (rotateChain_rotateChain (reverseChain L₃) s₂ s₁)⟩
    · refine ⟨s₁ - s₂, Or.inr ?_⟩
      rw [reverseChain_rotateChain, rotateChain_rotateChain, neg_add_eq_sub]
    · refine ⟨s₁ - s₂, Or.inl ?_⟩
      rw [reverseChain_rotateChain, rotateChain_rotateChain, reverseChain_reverseChain,
        neg_add_eq_sub]

/-- Chain isomorphism is reflexive. -/
theorem isomorphicChains_refl {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : IsomorphicChains L L :=
  equivalence_isomorphicChains.refl L

/-- Chain isomorphism is symmetric. -/
theorem isomorphicChains_comm {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    {L₁ L₂ : CycleChain B l} :
    IsomorphicChains L₁ L₂ ↔ IsomorphicChains L₂ L₁ :=
  ⟨fun h ↦ equivalence_isomorphicChains.symm h, fun h ↦ equivalence_isomorphicChains.symm h⟩

/-- Chain isomorphism is transitive. -/
theorem isomorphicChains_trans {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    {L₁ L₂ L₃ : CycleChain B l} :
    IsomorphicChains L₁ L₂ → IsomorphicChains L₂ L₃ → IsomorphicChains L₁ L₃ :=
  equivalence_isomorphicChains.trans

theorem qcChainSum_rotateChain {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (s : ZMod l) :
    qcChainSum S (rotateChain L s) = qcChainSum S L := by
  rw [qcChainSum_def, qcChainSum_def]
  simp only [rotateChain_rowIdx, rotateChain_colIdx]
  rw [← Equiv.sum_comp (Equiv.addRight s) fun u ↦
    S (L.rowIdx u) (L.colIdx u) - S (L.rowIdx (u + 1)) (L.colIdx u)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [add_right_comm t 1 s]

theorem qcChainSum_reverseChain {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) :
    qcChainSum S (reverseChain L) = -qcChainSum S L := by
  have hinv : ∀ t : ZMod l, -(-t - 1) - 1 = t := fun t ↦ by abel
  let e : ZMod l ≃ ZMod l := ⟨fun t ↦ -t - 1, fun u ↦ -u - 1, hinv, hinv⟩
  rw [qcChainSum_def, qcChainSum_def, ← Finset.sum_neg_distrib, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [reverseChain_rowIdx, reverseChain_colIdx]
  rw [show -e t - 1 = t from hinv t, show -e t = t + 1 by dsimp [e]; abel,
    show -(e t + 1) = t by dsimp [e]; abel, neg_sub]

/-- Isomorphic cycle chains preserve the Type-I QC modular closure condition. -/
theorem isQCCycleChain_of_isomorphic {m v k l : ℕ} [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L₁ L₂ : CycleChain B l}
    (hiso : IsomorphicChains L₁ L₂) (hqc : IsQCCycleChain S L₂) :
    IsQCCycleChain S L₁ := by
  have hqc' : qcChainSum S L₂ = 0 := (isQCCycleChain_iff S L₂).mp hqc
  rcases hiso with ⟨s, rfl | rfl⟩
  · rw [isQCCycleChain_iff, qcChainSum_rotateChain]
    exact hqc'
  · rw [isQCCycleChain_iff, qcChainSum_rotateChain, qcChainSum_reverseChain, hqc', neg_zero]

/-- Forward `k`-adic encoding `b^→(L) = ∑_{t=0}^{l-1} (i_t + j_t k) k^{2t}` of a cycle chain. -/
def kAdicForward {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : ℕ :=
  ∑ t ∈ Finset.range l,
    ((L.rowIdx (t : ZMod l)).1 + (L.colIdx (t : ZMod l)).1 * k) * k ^ (2 * t)

/-- Definitional expansion of `kAdicForward`. -/
theorem kAdicForward_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    kAdicForward L =
      ∑ t ∈ Finset.range l,
        ((L.rowIdx (t : ZMod l)).1 + (L.colIdx (t : ZMod l)).1 * k) * k ^ (2 * t) := by
  rfl

/-- Backward `k`-adic encoding `b^←(L) = b^→(reverseChain L)` of a cycle chain. -/
def kAdicBackward {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : ℕ :=
  kAdicForward (reverseChain L)

/-- Definitional expansion of `kAdicBackward`. -/
theorem kAdicBackward_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    kAdicBackward L = kAdicForward (reverseChain L) := by
  rfl

private def chainDigit {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (r : ℕ) : ℕ :=
  if Even r then (L.rowIdx ((r / 2 : ℕ) : ZMod l)).1
  else (L.colIdx ((r / 2 : ℕ) : ZMod l)).1

private theorem chainDigit_lt {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (hvk : v < k) (L : CycleChain B l) (r : ℕ) :
    chainDigit L r < k := by
  simp only [chainDigit]
  split_ifs
  · exact lt_trans (L.rowIdx _).2 hvk
  · exact (L.colIdx _).2

private theorem sum_range_two_mul (f : ℕ → ℕ) (n : ℕ) :
    ∑ r ∈ Finset.range (2 * n), f r = ∑ t ∈ Finset.range n, (f (2 * t) + f (2 * t + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private theorem kAdicForward_eq_sum_digits {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    kAdicForward L = ∑ r ∈ Finset.range (2 * l), chainDigit L r * k ^ r := by
  rw [kAdicForward, sum_range_two_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hev : Even (2 * t) := even_two_mul t
  have hodd : ¬Even (2 * t + 1) := by simp
  have hd1 : chainDigit L (2 * t) = (L.rowIdx (t : ZMod l)).1 := by
    simp [chainDigit, hev]
  have hd2 : chainDigit L (2 * t + 1) = (L.colIdx (t : ZMod l)).1 := by
    have hdiv : (2 * t + 1) / 2 = t := by omega
    simp [chainDigit, hodd, hdiv]
  rw [hd1, hd2, pow_add, pow_one]
  ring

private theorem sum_digits_lt_pow (d : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k) (r : ℕ)
    (hd : ∀ i < r, d i < k) :
    ∑ i ∈ Finset.range r, d i * k ^ i < k ^ r := by
  have hkpos : 0 < k := by omega
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hdr : d r ≤ k - 1 := Nat.le_sub_one_of_lt (hd r (Nat.lt_succ_self r))
    have hih := ih (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi))
    have hmul : d r * k ^ r ≤ (k - 1) * k ^ r := Nat.mul_le_mul_right _ hdr
    have hsub : (k - 1) * k ^ r = k ^ r * k - k ^ r := by rw [Nat.sub_mul, one_mul, mul_comm]
    calc ∑ i ∈ Finset.range r, d i * k ^ i + d r * k ^ r
        < k ^ r + (k - 1) * k ^ r := Nat.add_lt_add_of_lt_of_le hih hmul
      _ = k ^ r * k := by rw [hsub, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hkpos)]

private theorem sum_digits_div_pow_mod {N : ℕ} (d : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hd : ∀ r < N, d r < k) {r : ℕ} (hr : r < N) :
    (∑ i ∈ Finset.range N, d i * k ^ i) / k ^ r % k = d r := by
  have hkpos : 0 < k := by omega
  rw [← Finset.sum_range_add_sum_Ico (fun i ↦ d i * k ^ i) hr.le]
  have hlow_lt : ∑ i ∈ Finset.range r, d i * k ^ i < k ^ r :=
    sum_digits_lt_pow d hk r (fun i hi ↦ hd i (lt_trans hi hr))
  have hhigh_eq : ∑ i ∈ Finset.Ico r N, d i * k ^ i =
      k ^ r * ∑ j ∈ Finset.range (N - r), d (r + j) * k ^ j := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [hhigh_eq, add_comm, Nat.mul_add_div (pow_pos hkpos r), Nat.div_eq_of_lt hlow_lt, add_zero]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hr)
  rw [hm, Finset.sum_range_succ', pow_zero, mul_one, add_zero]
  have hfactor : ∑ x ∈ Finset.range m, d (r + (x + 1)) * k ^ (x + 1) =
      k * ∑ x ∈ Finset.range m, d (r + (x + 1)) * k ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
  rw [hfactor, Nat.mul_add_mod, Nat.mod_eq_of_lt (hd r hr)]

private theorem kAdicForward_injective {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (hvk : v < k) (hk : 2 ≤ k) {L₁ L₂ : CycleChain B l}
    (heq : kAdicForward L₁ = kAdicForward L₂) : L₁ = L₂ := by
  rw [kAdicForward_eq_sum_digits, kAdicForward_eq_sum_digits] at heq
  ext t
  · obtain ⟨u, hu, rfl⟩ : ∃ u < l, (u : ZMod l) = t := ⟨t.val, t.val_lt, ZMod.natCast_zmod_val t⟩
    have hdig := congr_arg (fun x ↦ x / k ^ (2 * u) % k) heq
    rw [sum_digits_div_pow_mod _ hk (fun r _ ↦ chainDigit_lt hvk L₁ r) (by omega),
      sum_digits_div_pow_mod _ hk (fun r _ ↦ chainDigit_lt hvk L₂ r) (by omega)] at hdig
    simpa [chainDigit, even_two_mul u, Nat.mul_div_right _ (by decide : 0 < 2)] using hdig
  · obtain ⟨u, hu, rfl⟩ : ∃ u < l, (u : ZMod l) = t := ⟨t.val, t.val_lt, ZMod.natCast_zmod_val t⟩
    have hdig := congr_arg (fun x ↦ x / k ^ (2 * u + 1) % k) heq
    rw [sum_digits_div_pow_mod _ hk (fun r _ ↦ chainDigit_lt hvk L₁ r) (by omega),
      sum_digits_div_pow_mod _ hk (fun r _ ↦ chainDigit_lt hvk L₂ r) (by omega)] at hdig
    have hodd : ¬Even (2 * u + 1) := by simp
    have hdiv2 : (2 * u + 1) / 2 = u := by omega
    simpa [chainDigit, hodd, hdiv2] using hdig

private theorem kAdicForward_lt_pow_sub_one {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (hvk : v < k) (hk : 2 ≤ k) (hl : 1 ≤ l) (L : CycleChain B l) :
    kAdicForward L < k ^ (2 * l) - 1 := by
  have hkpos : 0 < k := by omega
  rw [kAdicForward_eq_sum_digits]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * l ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  rw [hm, Finset.sum_range_succ', pow_zero, mul_one]
  have hd0 : chainDigit L 0 ≤ k - 2 := by
    simp only [chainDigit, Even.zero, ↓reduceIte]; have hlt := (L.rowIdx 0).2; omega
  have hfactor : ∑ x ∈ Finset.range m, chainDigit L (x + 1) * k ^ (x + 1) =
      k * ∑ x ∈ Finset.range m, chainDigit L (x + 1) * k ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
  have hrest_lt : ∑ x ∈ Finset.range m, chainDigit L (x + 1) * k ^ x < k ^ m :=
    sum_digits_lt_pow (fun x ↦ chainDigit L (x + 1)) hk m (fun x _ ↦ chainDigit_lt hvk L (x + 1))
  have hmul_le : k * ∑ x ∈ Finset.range m, chainDigit L (x + 1) * k ^ x ≤ k * (k ^ m - 1) :=
    Nat.mul_le_mul_left k (Nat.le_sub_one_of_lt hrest_lt)
  have hsub : k * (k ^ m - 1) = k ^ (m + 1) - k := by rw [Nat.mul_sub, mul_one, ← pow_succ']
  have hpow : k ≤ k ^ (m + 1) := Nat.le_self_pow (by omega) k
  omega

private theorem pow_mul_kAdicForward_modEq {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (hk : 2 ≤ k) (L : CycleChain B l) {t : ℕ} (ht : t < l) :
    k ^ (2 * t) * kAdicForward L ≡
      kAdicForward (rotateChain L (-(t : ZMod l))) [MOD k ^ (2 * l) - 1] := by
  have hkpos : 0 < k := by omega
  let M := k ^ (2 * l) - 1
  rw [← ZMod.natCast_eq_natCast_iff]
  have hpowM : ((k ^ (2 * l) : ℕ) : ZMod M) = 1 := by
    have h1 : k ^ (2 * l) = M + 1 := (Nat.sub_add_cancel (Nat.one_le_pow (2 * l) k hkpos)).symm
    rw [h1, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
  let c : ℕ → ℕ := fun u ↦ (L.rowIdx (u : ZMod l)).1 + (L.colIdx (u : ZMod l)).1 * k
  let φ : ℕ → ℕ := fun u ↦ (u + t) % l
  have hpow_shift : ∀ u ∈ Finset.range l,
      ((k ^ (2 * t) * (c u * k ^ (2 * u)) : ℕ) : ZMod M) =
        ((c u * k ^ (2 * φ u) : ℕ) : ZMod M) := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hexp : k ^ (2 * t) * (c u * k ^ (2 * u)) = c u * k ^ (2 * (u + t)) := by
      rw [mul_left_comm, ← pow_add, show 2 * t + 2 * u = 2 * (u + t) by ring]
    rw [hexp]
    by_cases hlt : u + t < l
    · dsimp [φ]; rw [Nat.mod_eq_of_lt hlt]
    · have hmod : φ u = u + t - l := by
        dsimp [φ]; rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
      have h2 : 2 * (u + t) = 2 * l + 2 * φ u := by omega
      rw [h2, pow_add, ← mul_assoc, Nat.cast_mul, Nat.cast_mul, hpowM, mul_one, ← Nat.cast_mul]
  rw [kAdicForward, Finset.mul_sum, Nat.cast_sum, Finset.sum_congr rfl hpow_shift, ← Nat.cast_sum]
  congr 1
  rw [kAdicForward]
  refine Finset.sum_nbij φ (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos l))) ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
    have h2 : ((u₁ : ℕ) : ZMod l) = (u₂ : ZMod l) := by
      have h1 : ((u₁ + t : ℕ) : ZMod l) = ((u₂ + t : ℕ) : ZMod l) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
      push_cast at h1; exact add_right_cancel h1
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu₁, Nat.mod_eq_of_lt hu₂] at h2
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_range] at hw
    refine ⟨(w + (l - t)) % l, Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos l)), ?_⟩
    dsimp [φ]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show w + (l - t) + t = w + l by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hw]
  · intro u _
    have hcast : ((φ u : ℕ) : ZMod l) + (-(t : ZMod l)) = (u : ZMod l) := by
      dsimp [φ]; rw [ZMod.natCast_mod]; push_cast; ring
    simp only [c, rotateChain_rowIdx, rotateChain_colIdx, hcast]

/-- Characterization of chain isomorphism via `k`-adic encodings modulo `k ^ (2 * l) - 1`. -/
theorem isomorphicChains_iff_kAdic {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (hvk : v < k) (L₁ L₂ : CycleChain B l) :
    IsomorphicChains L₁ L₂ ↔
      ∃ t < l,
        kAdicForward L₁ ≡ k ^ (2 * t) * kAdicForward L₂ [MOD k ^ (2 * l) - 1] ∨
        kAdicForward L₁ ≡ k ^ (2 * t) * kAdicBackward L₂ [MOD k ^ (2 * l) - 1] := by
  have hk : 2 ≤ k := by
    have hne := L₁.col_ne_next 0
    have h1 := (L₁.colIdx 0).isLt
    have h2 := (L₁.colIdx (0 + 1)).isLt
    by_contra hlt
    exact hne (Fin.ext (by omega))
  have hl : 1 ≤ l := Nat.pos_of_ne_zero (NeZero.ne l)
  constructor
  · rintro ⟨s, rfl | rfl⟩
    · refine ⟨(-s).val, (-s).val_lt, Or.inl ?_⟩
      have hs : -((-s).val : ZMod l) = s := by rw [ZMod.natCast_zmod_val, neg_neg]
      have hmod := pow_mul_kAdicForward_modEq hk L₂ (-s).val_lt
      rw [hs] at hmod
      exact hmod.symm
    · refine ⟨(-s).val, (-s).val_lt, Or.inr ?_⟩
      have hs : -((-s).val : ZMod l) = s := by rw [ZMod.natCast_zmod_val, neg_neg]
      have hmod := pow_mul_kAdicForward_modEq hk (reverseChain L₂) (-s).val_lt
      rw [hs] at hmod
      exact hmod.symm
  · rintro ⟨t, ht, hmod | hmod⟩
    · have h1 := hmod.trans (pow_mul_kAdicForward_modEq hk L₂ ht)
      have heq := Nat.ModEq.eq_of_lt_of_lt h1
        (kAdicForward_lt_pow_sub_one hvk hk hl L₁)
        (kAdicForward_lt_pow_sub_one hvk hk hl _)
      exact ⟨-(t : ZMod l), Or.inl (kAdicForward_injective hvk hk heq)⟩
    · have h1 := hmod.trans (pow_mul_kAdicForward_modEq hk (reverseChain L₂) ht)
      have heq := Nat.ModEq.eq_of_lt_of_lt h1
        (kAdicForward_lt_pow_sub_one hvk hk hl L₁)
        (kAdicForward_lt_pow_sub_one hvk hk hl _)
      exact ⟨-(t : ZMod l), Or.inr (kAdicForward_injective hvk hk heq)⟩

end DihedralIsomorphism

/-! ### Block Row-Offset Sets `A(i, j)`, Subset Periods `p_m(A)`, and Coset Partitions -/

section SubsetPeriods

/-- Check-node row-offset `r + ∑_{u=0}^{t-1} (s_{i_{u+1}, j_u} - s_{i_u, j_u})` at step `t`
along a QC-LDPC cycle chain `L` starting from initial row-offset `r`. -/
def chainRowOffset {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) : ZMod m :=
  r + ∑ u ∈ Finset.range t,
    (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
      S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l)))

/-- Definitional expansion of `chainRowOffset`. -/
theorem chainRowOffset_def {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    chainRowOffset S L r t =
      r + ∑ u ∈ Finset.range t,
        (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
          S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l))) := by
  rfl

/-- At step `0`, `chainRowOffset` equals the initial row-offset `r`. -/
@[simp]
theorem chainRowOffset_zero {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) :
    chainRowOffset S L r 0 = r := by
  simp [chainRowOffset_def]

/-- Step recurrence for `chainRowOffset` at `t + 1`. -/
theorem chainRowOffset_succ {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    chainRowOffset S L r (t + 1) =
      chainRowOffset S L r t +
        (S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) -
          S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l))) := by
  rw [chainRowOffset_def, chainRowOffset_def, Finset.sum_range_succ, add_assoc]

/-- Shifting the initial offset in `chainRowOffset`: `chainRowOffset S L r t = r + ...`. -/
theorem chainRowOffset_eq_add_zero {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    chainRowOffset S L r t = r + chainRowOffset S L 0 t := by
  rw [chainRowOffset_def, chainRowOffset_def, zero_add]

/-- The subset `A(i, j) ⊆ ZMod m` of check-node row-offsets visited in block `(i, j)` along
the `2l`-cycle chain `L` starting at row-offset `r`. -/
def blockRowSet {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m)
    (i : Fin v) (j : Fin k) : Finset (ZMod m) :=
  (((Finset.range l).filter fun (t : ℕ) ↦
      (L.rowIdx (t : ZMod l), L.colIdx (t : ZMod l)) = (i, j)).image
      (chainRowOffset S L r)) ∪
    (((Finset.range l).filter fun (t : ℕ) ↦
      (L.rowIdx ((t : ZMod l) + 1), L.colIdx (t : ZMod l)) = (i, j)).image
      (fun t ↦ chainRowOffset S L r (t + 1)))

/-- Definitional expansion of `blockRowSet`. -/
theorem blockRowSet_def {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m)
    (i : Fin v) (j : Fin k) :
    blockRowSet S L r i j =
      (((Finset.range l).filter fun (t : ℕ) ↦
          (L.rowIdx (t : ZMod l), L.colIdx (t : ZMod l)) = (i, j)).image
          (chainRowOffset S L r)) ∪
        (((Finset.range l).filter fun (t : ℕ) ↦
          (L.rowIdx ((t : ZMod l) + 1), L.colIdx (t : ZMod l)) = (i, j)).image
          (fun t ↦ chainRowOffset S L r (t + 1))) := by
  rfl

/-- Membership characterization for `blockRowSet`. -/
theorem mem_blockRowSet_iff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m)
    (i : Fin v) (j : Fin k) (x : ZMod m) :
    x ∈ blockRowSet S L r i j ↔
      (∃ t < l, (L.rowIdx (t : ZMod l), L.colIdx (t : ZMod l)) = (i, j) ∧
        chainRowOffset S L r t = x) ∨
      (∃ t < l, (L.rowIdx ((t : ZMod l) + 1), L.colIdx (t : ZMod l)) = (i, j) ∧
        chainRowOffset S L r (t + 1) = x) := by
  rw [blockRowSet_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor <;>
    rintro (⟨t, h1, h2⟩ | ⟨t, h1, h2⟩)
  · exact Or.inl ⟨t, h1.1, h1.2, h2⟩
  · exact Or.inr ⟨t, h1.1, h1.2, h2⟩
  · exact Or.inl ⟨t, ⟨h1, h2.1⟩, h2.2⟩
  · exact Or.inr ⟨t, ⟨h1, h2.1⟩, h2.2⟩

/-- Minimal positive additive period `p_m(A)` of a subset `A ⊆ ZMod m`. -/
def subsetPeriod (m : ℕ) [NeZero m] (A : Finset (ZMod m)) : ℕ :=
  Nat.find (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simp⟩ :
    ∃ T : ℕ, 0 < T ∧ A.image (· + (T : ZMod m)) = A)

/-- Definitional expansion of `subsetPeriod`. -/
theorem subsetPeriod_def (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    subsetPeriod m A =
      Nat.find (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simp⟩ :
        ∃ T : ℕ, 0 < T ∧ A.image (· + (T : ZMod m)) = A) := by
  rfl

/-- The additive period `subsetPeriod m A` is strictly positive. -/
theorem subsetPeriod_pos (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    0 < subsetPeriod m A :=
  (Nat.find_spec (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simp⟩ :
    ∃ T : ℕ, 0 < T ∧ A.image (· + (T : ZMod m)) = A)).1

theorem image_add_subsetPeriod (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    A.image (· + (subsetPeriod m A : ZMod m)) = A :=
  (Nat.find_spec (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simp⟩ :
    ∃ T : ℕ, 0 < T ∧ A.image (· + (T : ZMod m)) = A)).2

theorem subsetPeriod_le_of_pos {m T : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hT : 0 < T) (hA : A.image (· + (T : ZMod m)) = A) :
    subsetPeriod m A ≤ T :=
  Nat.find_min' (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simp⟩ :
    ∃ T : ℕ, 0 < T ∧ A.image (· + (T : ZMod m)) = A) ⟨hT, hA⟩

/-- The additive period `subsetPeriod m A` is at most `m`. -/
theorem subsetPeriod_le (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    subsetPeriod m A ≤ m :=
  subsetPeriod_le_of_pos (Nat.pos_of_ne_zero (NeZero.ne m)) (by simp)

theorem image_add_nsmul_eq {m : ℕ} {A : Finset (ZMod m)} {s : ZMod m}
    (hs : A.image (· + s) = A) (n : ℕ) :
    A.image (· + n • s) = A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, show A.image (fun x ↦ x + (n • s + s)) = (A.image (· + n • s)).image (· + s)
      from by ext y; simp [add_assoc], ih, hs]

theorem subsetPeriod_dvd_of_image_eq {m T : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A.image (· + (T : ZMod m)) = A) :
    subsetPeriod m A ∣ T := by
  let p := subsetPeriod m A
  have hp : 0 < p := subsetPeriod_pos m A
  let q := T / p
  let r := T % p
  have hdiv : p * q + r = T := Nat.div_add_mod T p
  have hr_lt : r < p := Nat.mod_lt T hp
  by_cases hr0 : r = 0
  · rw [hr0, add_zero] at hdiv; exact ⟨q, hdiv.symm⟩
  · exfalso
    have hq : A.image (· + q • (p : ZMod m)) = A :=
      image_add_nsmul_eq (image_add_subsetPeriod m A) q
    have hsum : q • (p : ZMod m) + (r : ZMod m) = (T : ZMod m) := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, mul_comm, hdiv]
    have hrA : A.image (· + (r : ZMod m)) = A := by
      calc A.image (· + (r : ZMod m))
          = (A.image (· + q • (p : ZMod m))).image (· + (r : ZMod m)) := by rw [hq]
        _ = A.image (· + (T : ZMod m)) := by
            rw [Finset.image_image]
            exact Finset.image_congr fun x _ ↦ by dsimp; rw [add_assoc, hsum]
        _ = A := hA
    exact Nat.not_le.mpr hr_lt (subsetPeriod_le_of_pos (Nat.pos_of_ne_zero hr0) hrA)

/-- The additive period `p_m(A)` divides `m`. -/
theorem subsetPeriod_dvd_m (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    subsetPeriod m A ∣ m :=
  subsetPeriod_dvd_of_image_eq (by simp)

/-- The `p_m(A)`-coset orbit `<a> = {a + j * p_m(A) : 0 ≤ j < m / p_m(A)}` in `ZMod m`. -/
def cosetOrbit (m : ℕ) [NeZero m] (A : Finset (ZMod m)) (a : ZMod m) :
    Finset (ZMod m) :=
  (Finset.range (m / subsetPeriod m A)).image fun j ↦
    a + ((j * subsetPeriod m A : ℕ) : ZMod m)

/-- Definitional expansion of `cosetOrbit`. -/
theorem cosetOrbit_def (m : ℕ) [NeZero m] (A : Finset (ZMod m)) (a : ZMod m) :
    cosetOrbit m A a =
      (Finset.range (m / subsetPeriod m A)).image fun j ↦
        a + ((j * subsetPeriod m A : ℕ) : ZMod m) := by
  rfl

/-- Every coset orbit `<a>` has cardinality `m / p_m(A)`. -/
theorem card_cosetOrbit (m : ℕ) [NeZero m] (A : Finset (ZMod m)) (a : ZMod m) :
    (cosetOrbit m A a).card = m / subsetPeriod m A := by
  rw [cosetOrbit_def, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hp : 0 < subsetPeriod m A := subsetPeriod_pos m A
  have hmul : m / subsetPeriod m A * subsetPeriod m A = m :=
    Nat.div_mul_cancel (subsetPeriod_dvd_m m A)
  have h1 : ((j₁ * subsetPeriod m A : ℕ) : ZMod m) = ((j₂ * subsetPeriod m A : ℕ) : ZMod m) :=
    add_left_cancel heq
  rw [ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (by nlinarith), Nat.mod_eq_of_lt (by nlinarith)] at h1
  exact Nat.eq_of_mul_eq_mul_right hp h1

theorem subsetPeriod_mul_card_cosetOrbit (m : ℕ) [NeZero m] (A : Finset (ZMod m)) (a : ZMod m) :
    subsetPeriod m A * (cosetOrbit m A a).card = m := by
  rw [card_cosetOrbit]; exact Nat.mul_div_cancel' (subsetPeriod_dvd_m m A)

/-- If `a ∈ A`, then the coset orbit `<a>` is contained in `A`. -/
theorem cosetOrbit_subset_of_mem {m : ℕ} [NeZero m] {A : Finset (ZMod m)} {a : ZMod m}
    (ha : a ∈ A) : cosetOrbit m A a ⊆ A := by
  rw [cosetOrbit_def, Finset.image_subset_iff]
  intro j _
  have h : a + ((j * subsetPeriod m A : ℕ) : ZMod m) ∈
      A.image (· + j • (subsetPeriod m A : ZMod m)) := by
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm]
  rwa [image_add_nsmul_eq (image_add_subsetPeriod m A) j] at h

/-- Membership in `cosetOrbit m A a` as an integer multiple of `subsetPeriod m A`. -/
theorem mem_cosetOrbit_iff {m : ℕ} [NeZero m] {A : Finset (ZMod m)} {a x : ZMod m} :
    x ∈ cosetOrbit m A a ↔ ∃ k : ℤ, x = a + k * (subsetPeriod m A : ZMod m) := by
  let p := subsetPeriod m A
  let q := m / p
  have hp : 0 < p := subsetPeriod_pos m A
  have hmul : q * p = m := Nat.div_mul_cancel (subsetPeriod_dvd_m m A)
  have hq : 0 < q := Nat.div_pos (subsetPeriod_le m A) hp
  constructor
  · intro hx
    rw [cosetOrbit_def, Finset.mem_image] at hx
    rcases hx with ⟨j, _, rfl⟩
    exact ⟨(j : ℤ), by push_cast; ring⟩
  · rintro ⟨k, rfl⟩
    have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    let j : ℕ := (k % (q : ℤ)).toNat
    have hj_nonneg : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (ne_of_gt hqZ)
    have hj_lt : j < q := by have hlt := Int.emod_lt_of_pos k hqZ; omega
    rw [cosetOrbit_def, Finset.mem_image]
    refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    have hk_decomp : k = (k / (q : ℤ)) * (q : ℤ) + (j : ℤ) := by
      dsimp [j]; rw [Int.toNat_of_nonneg hj_nonneg]; linarith [Int.mul_ediv_add_emod k (q : ℤ)]
    have hqp_zero : ((q : ZMod m) * (p : ZMod m)) = 0 := by
      rw [← Nat.cast_mul, hmul, ZMod.natCast_self]
    conv_rhs => rw [hk_decomp]
    push_cast
    rw [add_mul, mul_assoc, hqp_zero, mul_zero, zero_add, mul_comm]

/-- Two coset orbits `<a>` and `<b>` in `ZMod m` are either identical or disjoint. -/
theorem cosetOrbit_eq_or_disjoint (m : ℕ) [NeZero m] (A : Finset (ZMod m)) (a b : ZMod m) :
    cosetOrbit m A a = cosetOrbit m A b ∨ Disjoint (cosetOrbit m A a) (cosetOrbit m A b) := by
  by_cases hdisj : Disjoint (cosetOrbit m A a) (cosetOrbit m A b)
  · exact Or.inr hdisj
  · left
    rcases Finset.not_disjoint_iff.mp hdisj with ⟨c, hca, hcb⟩
    rw [mem_cosetOrbit_iff] at hca hcb
    rcases hca with ⟨k₁, rfl⟩; rcases hcb with ⟨k₂, hcb⟩
    ext x
    rw [mem_cosetOrbit_iff, mem_cosetOrbit_iff]
    constructor
    · rintro ⟨k, rfl⟩; refine ⟨k + k₂ - k₁, ?_⟩; push_cast; linear_combination hcb
    · rintro ⟨k, rfl⟩; refine ⟨k + k₁ - k₂, ?_⟩; push_cast; linear_combination -hcb

/-- Every subset `A ⊆ ZMod m` equals the union of the coset orbits `<a>` for `a ∈ A`. -/
theorem biUnion_cosetOrbit_eq (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    A.biUnion (cosetOrbit m A) = A := by
  ext x
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨y, hy, hxy⟩; exact cosetOrbit_subset_of_mem hy hxy
  · intro hx; exact ⟨x, hx, mem_cosetOrbit_iff.mpr ⟨0, by simp⟩⟩

/-- Distinct coset orbits `{<a> : a ∈ A}` are pairwise disjoint. -/
theorem pairwiseDisjoint_cosetOrbit (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    ((A.image (cosetOrbit m A)) : Set (Finset (ZMod m))).PairwiseDisjoint id := by
  rintro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
  rcases hC₁ with ⟨x₁, _, rfl⟩; rcases hC₂ with ⟨x₂, _, rfl⟩
  exact (cosetOrbit_eq_or_disjoint m A x₁ x₂).resolve_left hne

/-- Coset orbit decomposition: every `A ⊆ ZMod m` is a pairwise disjoint union of coset
orbits `cosetOrbit m A a` for a finite set of representatives `R ⊆ A`. -/
theorem exists_cosetOrbit_partition_of_finset (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    ∃ R : Finset (ZMod m), R ⊆ A ∧
      (R : Set (ZMod m)).PairwiseDisjoint (cosetOrbit m A) ∧
      R.biUnion (cosetOrbit m A) = A := by
  classical
  let O := A.image (cosetOrbit m A)
  let rep : Finset (ZMod m) → ZMod m := fun C ↦
    if h : ∃ a ∈ A, cosetOrbit m A a = C then h.choose else 0
  have hrep : ∀ C ∈ O, rep C ∈ A ∧ cosetOrbit m A (rep C) = C := by
    intro C hC
    have hex : ∃ a ∈ A, cosetOrbit m A a = C := by simpa [O] using hC
    simpa [rep, hex] using hex.choose_spec
  refine ⟨O.image rep, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨C, hC, rfl⟩
    exact (hrep C hC).1
  · intro a₁ ha₁ a₂ ha₂ hne
    rcases Finset.mem_image.mp ha₁ with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨C₂, hC₂, rfl⟩
    have hCne : C₁ ≠ C₂ := fun heq ↦ hne (by rw [heq])
    rw [Function.onFun, (hrep C₁ hC₁).2, (hrep C₂ hC₂).2]
    exact pairwiseDisjoint_cosetOrbit m A hC₁ hC₂ hCne
  · rw [Finset.image_biUnion]
    have hcongr : O.biUnion (fun C ↦ cosetOrbit m A (rep C)) = O.biUnion id :=
      Finset.biUnion_congr rfl fun C hC ↦ (hrep C hC).2
    rw [hcongr, Finset.image_biUnion]
    exact biUnion_cosetOrbit_eq m A

/-- The cardinality of each coset orbit divides `gcd(m, |A|)`. -/
theorem card_cosetOrbit_dvd_gcd (m : ℕ) [NeZero m] (A : Finset (ZMod m)) (a : ZMod m) :
    (cosetOrbit m A a).card ∣ Nat.gcd m A.card := by
  refine Nat.dvd_gcd ⟨subsetPeriod m A, ?_⟩ ?_
  · rw [mul_comm]; exact (subsetPeriod_mul_card_cosetOrbit m A a).symm
  · obtain ⟨R, _, hdisj, hpart⟩ := exists_cosetOrbit_partition_of_finset m A
    have hcard : A.card = ∑ x ∈ R, (cosetOrbit m A x).card := by
      conv_lhs => rw [← hpart]
      exact Finset.card_biUnion hdisj
    have hconst : ∀ x ∈ R, (cosetOrbit m A x).card = (cosetOrbit m A a).card := fun x _ ↦ by
      rw [card_cosetOrbit, card_cosetOrbit]
    rw [hcard, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    exact dvd_mul_left _ _

/-- For `a ∈ A`, `A = <a>` holds if and only if `p_m(A) * |A| = m`. -/
theorem eq_cosetOrbit_iff {m : ℕ} [NeZero m] {A : Finset (ZMod m)} {a : ZMod m}
    (ha : a ∈ A) :
    A = cosetOrbit m A a ↔ subsetPeriod m A * A.card = m := by
  constructor
  · rintro h
    have horb := subsetPeriod_mul_card_cosetOrbit m A a
    rwa [← h] at horb
  · intro hmul
    have hp : 0 < subsetPeriod m A := subsetPeriod_pos m A
    have horb := subsetPeriod_mul_card_cosetOrbit m A a
    have hcard : (cosetOrbit m A a).card = A.card :=
      Nat.eq_of_mul_eq_mul_left hp (horb.trans hmul.symm)
    exact (Finset.eq_of_subset_of_card_le (cosetOrbit_subset_of_mem ha) hcard.ge).symm

/-- For prime `m` and nonempty `A ⊆ ZMod m`, `p_m(A) = 1` if and only if `A = ZMod m`. -/
theorem subsetPeriod_prime_eq_one_iff {m : ℕ} [NeZero m] (hm : m.Prime)
    {A : Finset (ZMod m)} (hA : A.Nonempty) :
    subsetPeriod m A = 1 ↔ A = Finset.univ := by
  have _ := hm.pos
  constructor
  · intro hp1
    rcases hA with ⟨a, ha⟩
    have hcard : (cosetOrbit m A a).card = Fintype.card (ZMod m) := by
      rw [card_cosetOrbit, hp1, Nat.div_one, ZMod.card]
    have hsub : cosetOrbit m A a ⊆ A := cosetOrbit_subset_of_mem ha
    have huniv : cosetOrbit m A a = Finset.univ := Finset.eq_univ_of_card _ hcard
    exact Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (huniv ▸ Finset.mem_univ x)
  · rintro rfl
    have himg : (Finset.univ : Finset (ZMod m)).image (· + ((1 : ℕ) : ZMod m)) = Finset.univ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨x - 1, by simp⟩
    exact Nat.le_antisymm (subsetPeriod_le_of_pos Nat.one_pos himg) (subsetPeriod_pos m _)

/-- For prime `m` and any `A ⊆ ZMod m`, `p_m(A)` equals `1` or `m`. -/
theorem subsetPeriod_prime_eq_one_or_self {m : ℕ} [NeZero m] (hm : m.Prime)
    (A : Finset (ZMod m)) :
    subsetPeriod m A = 1 ∨ subsetPeriod m A = m :=
  (Nat.dvd_prime hm).mp (subsetPeriod_dvd_m m A)

end SubsetPeriods

/-! ### Minimal Translational Period `e`, Repetition Count `n(L)`, and Period Divisibility -/

section ChainRepetition

/-- `e > 0` is a translational period of the `2l`-cycle chain `L` if shifting indices by `e`
in `ZMod l` leaves both `rowIdx` and `colIdx` invariant. -/
def IsChainPeriod {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (e : ℕ) : Prop :=
  0 < e ∧ ∀ t : ZMod l,
    L.rowIdx (t + (e : ZMod l)) = L.rowIdx t ∧
    L.colIdx (t + (e : ZMod l)) = L.colIdx t

/-- Unfolding equivalence for `IsChainPeriod`. -/
theorem isChainPeriod_iff {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (e : ℕ) :
    IsChainPeriod L e ↔
      0 < e ∧ ∀ t : ZMod l,
        L.rowIdx (t + (e : ZMod l)) = L.rowIdx t ∧
        L.colIdx (t + (e : ZMod l)) = L.colIdx t := by
  rfl

/-- Minimal positive translational period `e` of a `2l`-cycle chain `L`. -/
noncomputable def minChainPeriod {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : ℕ := by
  classical
  exact Nat.find (⟨l, Nat.pos_of_ne_zero (NeZero.ne l), fun t ↦ by simp⟩ :
    ∃ e, IsChainPeriod L e)

/-- Definitional expansion of `minChainPeriod`. -/
theorem minChainPeriod_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    minChainPeriod L =
      @Nat.find (IsChainPeriod L) (fun _ ↦ Classical.propDecidable _)
        ⟨l, (isChainPeriod_iff L l).mpr ⟨Nat.pos_of_ne_zero (NeZero.ne l), fun t ↦ by simp⟩⟩ := by
  rfl

/-- Number of repetitions `n(L) = l / minChainPeriod L` of the minimal subchain in `L`. -/
noncomputable def chainRepetition {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : ℕ :=
  l / minChainPeriod L

/-- Definitional expansion of `chainRepetition`. -/
theorem chainRepetition_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    chainRepetition L = l / minChainPeriod L := by
  rfl

/-- The set `I(L)` of repeated block positions `(i_t, j_t)` and `(i_{t+1}, j_t)` over one
minimal period `0 ≤ t < minChainPeriod L` when `minChainPeriod L < l` (and `∅` otherwise). -/
noncomputable def repeatedBlockSet {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : Finset (Fin v × Fin k) :=
  if minChainPeriod L < l then
    (Finset.range (minChainPeriod L)).biUnion fun t ↦
      {(L.rowIdx (t : ZMod l), L.colIdx (t : ZMod l)),
       (L.rowIdx ((t : ZMod l) + 1), L.colIdx (t : ZMod l))}
  else ∅

/-- Definitional expansion of `repeatedBlockSet`. -/
theorem repeatedBlockSet_def {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    repeatedBlockSet L =
      if minChainPeriod L < l then
        (Finset.range (minChainPeriod L)).biUnion fun t ↦
          {(L.rowIdx (t : ZMod l), L.colIdx (t : ZMod l)),
           (L.rowIdx ((t : ZMod l) + 1), L.colIdx (t : ZMod l))}
      else ∅ := by
  rfl

/-- Membership characterization for `repeatedBlockSet`. -/
theorem mem_repeatedBlockSet_iff {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (p : Fin v × Fin k) :
    p ∈ repeatedBlockSet L ↔
      minChainPeriod L < l ∧
        ∃ t < minChainPeriod L,
          p = (L.rowIdx (t : ZMod l), L.colIdx (t : ZMod l)) ∨
          p = (L.rowIdx ((t : ZMod l) + 1), L.colIdx (t : ZMod l)) := by
  rw [repeatedBlockSet_def]
  split_ifs with h
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, h, true_and]
  · simp [h]

theorem minChainPeriod_spec {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : IsChainPeriod L (minChainPeriod L) := by
  classical
  exact Nat.find_spec (⟨l, Nat.pos_of_ne_zero (NeZero.ne l), fun t ↦ by simp⟩ :
    ∃ e, IsChainPeriod L e)

theorem minChainPeriod_pos {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : 0 < minChainPeriod L :=
  (minChainPeriod_spec L).1

/-- Every cycle chain has minimal translational period at least `2`, since consecutive check-block
indices `i_0` and `i_1` are distinct. -/
theorem two_le_minChainPeriod {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : 2 ≤ minChainPeriod L := by
  have hpos := minChainPeriod_pos L
  have hne1 : minChainPeriod L ≠ 1 := by
    intro h1
    have hspec := (isChainPeriod_iff L (minChainPeriod L)).mp (minChainPeriod_spec L)
    have h0 := (hspec.2 0).1
    rw [h1, Nat.cast_one] at h0
    exact L.row_ne_next 0 h0.symm
  omega

theorem minChainPeriod_le_of_isChainPeriod {v k l e : ℕ} [NeZero l] {B : BlockDesign v k}
    {L : CycleChain B l} (he : IsChainPeriod L e) :
    minChainPeriod L ≤ e := by
  classical
  exact Nat.find_min' _ he

theorem minChainPeriod_le_l {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : minChainPeriod L ≤ l :=
  minChainPeriod_le_of_isChainPeriod ⟨Nat.pos_of_ne_zero (NeZero.ne l), fun t ↦ by simp⟩

theorem isChainPeriod_nsmul {v k l e : ℕ} [NeZero l] {B : BlockDesign v k}
    {L : CycleChain B l} (he : IsChainPeriod L e) (q : ℕ) (t : ZMod l) :
    L.rowIdx (t + ((q * e : ℕ) : ZMod l)) = L.rowIdx t ∧
    L.colIdx (t + ((q * e : ℕ) : ZMod l)) = L.colIdx t := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hcast : t + (((q + 1) * e : ℕ) : ZMod l) =
        (t + ((q * e : ℕ) : ZMod l)) + (e : ZMod l) := by
      push_cast
      ring
    rw [hcast]
    exact ⟨(he.2 _).1.trans ih.1, (he.2 _).2.trans ih.2⟩

/-- The minimal translational period `minChainPeriod L` divides `l`. -/
theorem minChainPeriod_dvd_l {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : minChainPeriod L ∣ l := by
  let e := minChainPeriod L
  have he : IsChainPeriod L e := minChainPeriod_spec L
  let q := l / e
  let r := l % e
  have hdiv : e * q + r = l := Nat.div_add_mod l e
  have hr_lt : r < e := Nat.mod_lt l he.1
  by_cases hr0 : r = 0
  · rw [hr0, add_zero] at hdiv
    exact ⟨q, hdiv.symm⟩
  · exfalso
    have hr_period : IsChainPeriod L r := by
      refine ⟨Nat.pos_of_ne_zero hr0, fun t ↦ ?_⟩
      have hcast : (r : ZMod l) = -((q * e : ℕ) : ZMod l) := by
        have h0 : ((e * q + r : ℕ) : ZMod l) = 0 := by rw [hdiv, ZMod.natCast_self]
        push_cast at h0 ⊢
        linear_combination h0
      have hsub : t = (t + (r : ZMod l)) + ((q * e : ℕ) : ZMod l) := by
        rw [hcast]
        ring
      have hq := isChainPeriod_nsmul he q (t + (r : ZMod l))
      rw [← hsub] at hq
      exact ⟨hq.1.symm, hq.2.symm⟩
    exact Nat.not_le.mpr hr_lt (minChainPeriod_le_of_isChainPeriod hr_period)

/-- The repetition count `chainRepetition L` is strictly positive. -/
theorem chainRepetition_pos {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : 0 < chainRepetition L :=
  Nat.div_pos (minChainPeriod_le_l L) (minChainPeriod_pos L)

/-- The repetition count `chainRepetition L` divides `l`. -/
theorem chainRepetition_dvd_l {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : chainRepetition L ∣ l :=
  ⟨minChainPeriod L, by rw [mul_comm]; exact (Nat.mul_div_cancel' (minChainPeriod_dvd_l L)).symm⟩

/-- The minimal translational period equals `l` if and only if `chainRepetition L = 1`. -/
theorem minChainPeriod_eq_l_iff {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    minChainPeriod L = l ↔ chainRepetition L = 1 := by
  rw [chainRepetition_def]
  have hmul : minChainPeriod L * (l / minChainPeriod L) = l :=
    Nat.mul_div_cancel' (minChainPeriod_dvd_l L)
  constructor
  · intro heq
    rw [heq, Nat.div_self (NeZero.pos l)]
  · intro h1
    rw [h1, mul_one] at hmul
    exact hmul

/-- `repeatedBlockSet L` is empty if and only if `minChainPeriod L = l`. -/
theorem repeatedBlockSet_eq_empty_iff {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) :
    repeatedBlockSet L = ∅ ↔ minChainPeriod L = l := by
  rw [repeatedBlockSet_def]
  constructor
  · intro hempty
    by_contra hne
    have hlt : minChainPeriod L < l := lt_of_le_of_ne (minChainPeriod_le_l L) hne
    simp only [hlt, ↓reduceIte] at hempty
    have hmem : (L.rowIdx 0, L.colIdx 0) ∈
        (Finset.range (minChainPeriod L)).biUnion fun t ↦
          {(L.rowIdx (t : ZMod l), L.colIdx (t : ZMod l)),
           (L.rowIdx ((t : ZMod l) + 1), L.colIdx (t : ZMod l))} :=
      Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (minChainPeriod_pos L), by simp⟩
    rw [hempty] at hmem
    exact absurd hmem (by simp)
  · intro heq
    simp [heq]

private theorem isChainPeriod_rotateChain {v k l e : ℕ} [NeZero l] {B : BlockDesign v k}
    {L : CycleChain B l} (s : ZMod l) (he : IsChainPeriod L e) :
    IsChainPeriod (rotateChain L s) e := by
  refine ⟨he.1, fun t ↦ ?_⟩
  simp only [rotateChain_rowIdx, rotateChain_colIdx]
  have h : t + (e : ZMod l) + s = (t + s) + (e : ZMod l) := by ring
  rw [h]
  exact he.2 (t + s)

private theorem isChainPeriod_reverseChain {v k l e : ℕ} [NeZero l] {B : BlockDesign v k}
    {L : CycleChain B l} (he : IsChainPeriod L e) :
    IsChainPeriod (reverseChain L) e := by
  refine ⟨he.1, fun t ↦ ?_⟩
  have h1 : -(t + (e : ZMod l)) + (e : ZMod l) = -t := by abel
  have h2 : -(t + (e : ZMod l)) - 1 + (e : ZMod l) = -t - 1 := by abel
  have hr : (reverseChain L).rowIdx (t + (e : ZMod l)) = (reverseChain L).rowIdx t := by
    rw [reverseChain_rowIdx, reverseChain_rowIdx, ← h1]
    exact (he.2 (-(t + (e : ZMod l)))).1.symm
  have hc : (reverseChain L).colIdx (t + (e : ZMod l)) = (reverseChain L).colIdx t := by
    rw [reverseChain_colIdx, reverseChain_colIdx, ← h2]
    exact (he.2 (-(t + (e : ZMod l)) - 1)).2.symm
  exact ⟨hr, hc⟩

/-- Isomorphic cycle chains have the same repetition count `n(L)`. -/
theorem chainRepetition_of_isomorphic {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    {L₁ L₂ : CycleChain B l} (hiso : IsomorphicChains L₁ L₂) :
    chainRepetition L₁ = chainRepetition L₂ := by
  suffices hmin : minChainPeriod L₁ = minChainPeriod L₂ by
    simp [chainRepetition_def, hmin]
  have hle : ∀ {A C : CycleChain B l}, IsomorphicChains A C →
      minChainPeriod A ≤ minChainPeriod C := by
    rintro A C ⟨s, rfl | rfl⟩
    · exact minChainPeriod_le_of_isChainPeriod (isChainPeriod_rotateChain s (minChainPeriod_spec C))
    · exact minChainPeriod_le_of_isChainPeriod
        (isChainPeriod_rotateChain s (isChainPeriod_reverseChain (minChainPeriod_spec C)))
  exact Nat.le_antisymm (hle hiso) (hle (equivalence_isomorphicChains.symm hiso))

/-- Coset membership characterization: in `ZMod m`, `(s : ZMod m) ∣ (b - a)` holds if and only if
`b` lies in the `s`-coset `{a + j * s : 0 ≤ j < m / gcd(s, m)}`. -/
theorem zmod_dvd_sub_iff_mem_coset (m s : ℕ) [NeZero m] (a b : ZMod m) :
    (s : ZMod m) ∣ (b - a) ↔
      b ∈ (Finset.range (m / Nat.gcd s m)).image fun j ↦ a + ((j * s : ℕ) : ZMod m) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let g := Nat.gcd s m
  let q := m / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right s hmpos
  have hgs : g ∣ s := Nat.gcd_dvd_left s m
  have hgm : g ∣ m := Nat.gcd_dvd_right s m
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hmpos hgm) hgpos
  have hqs_zero : ((q * s : ℕ) : ZMod m) = 0 := by
    have hmul : q * s = m * (s / g) := by
      calc q * s = q * (g * (s / g)) := by rw [Nat.mul_div_cancel' hgs]
        _ = (q * g) * (s / g) := by ring
        _ = m * (s / g) := by rw [Nat.div_mul_cancel hgm]
    rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  constructor
  · rintro ⟨k, hk⟩
    let j := k.val % q
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ hqpos), ?_⟩
    have hdecomp : q * (k.val / q) + j = k.val := Nat.div_add_mod k.val q
    have hkcast : (k.val : ZMod m) = k := ZMod.natCast_zmod_val k
    have hprod : ((j * s : ℕ) : ZMod m) = (s : ZMod m) * k := by
      calc ((j * s : ℕ) : ZMod m)
          = ((q * (k.val / q) + j : ℕ) : ZMod m) * (s : ZMod m) -
              ((k.val / q : ℕ) : ZMod m) * ((q * s : ℕ) : ZMod m) := by push_cast; ring
        _ = (k.val : ZMod m) * (s : ZMod m) - ((k.val / q : ℕ) : ZMod m) * 0 := by
            rw [hdecomp, hqs_zero]
        _ = (s : ZMod m) * k := by rw [mul_zero, sub_zero, hkcast, mul_comm]
    rw [hprod, ← hk]
    ring
  · rintro hb
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    refine ⟨(j : ZMod m), ?_⟩
    push_cast
    ring

/-- For `1 ≤ s ≤ m`, the `s`-orbits `(Finset.range (m / gcd(s, m))).image (fun j ↦ a + j * s)`
partition `ZMod m` into `gcd(s, m)` pairwise disjoint cosets of size `m / gcd(s, m)`. -/
theorem zmod_coset_partition_gcd (m s : ℕ) [NeZero m] (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    let g := Nat.gcd s m
    let C : ZMod m → Finset (ZMod m) := fun a ↦
      (Finset.range (m / g)).image fun j ↦ a + ((j * s : ℕ) : ZMod m)
    (∀ a : ZMod m, (C a).card = m / g) ∧
    (∀ a b : ZMod m, C a = C b ∨ Disjoint (C a) (C b)) ∧
    (∀ i₁ < g, ∀ i₂ < g, i₁ ≠ i₂ → Disjoint (C (i₁ : ZMod m)) (C (i₂ : ZMod m))) ∧
    ((Finset.range g).biUnion (fun i ↦ C (i : ZMod m)) = Finset.univ) := by
  intro g C
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right s (by omega)
  have hgs : g ∣ s := Nat.gcd_dvd_left s m
  have hgm : g ∣ m := Nat.gcd_dvd_right s m
  let s' := s / g
  let q := m / g
  have hs_eq : g * s' = s := Nat.mul_div_cancel' hgs
  have hm_eq : g * q = m := Nat.mul_div_cancel' hgm
  have hcop : Nat.Coprime s' q := Nat.coprime_div_gcd_div_gcd hgpos
  have hcard : ∀ a : ZMod m, (C a).card = q := by
    intro a
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    wlog hle : j₂ ≤ j₁ generalizing j₁ j₂
    · exact (this hj₂ hj₁ heq.symm (le_of_not_ge hle)).symm
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have h1 : ((j₁ * s : ℕ) : ZMod m) = ((j₂ * s : ℕ) : ZMod m) := add_left_cancel heq
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    have hdvd_m : m ∣ (j₁ - j₂) * s := by
      rw [Nat.sub_mul]
      exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1)
    have hdvd_gq : g * q ∣ g * ((j₁ - j₂) * s') := by
      calc g * q = m := hm_eq
        _ ∣ (j₁ - j₂) * s := hdvd_m
        _ = g * ((j₁ - j₂) * s') := by rw [← hs_eq]; ring
    have hdvd_sub : q ∣ j₁ - j₂ :=
      hcop.symm.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hgpos).mp hdvd_gq)
    have hzero : j₁ - j₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub (by omega)
    omega
  have hsg_dvd : (s : ZMod m) ∣ (g : ZMod m) := by
    refine ⟨(Nat.gcdA s m : ZMod m), ?_⟩
    have hb := congr_arg (Int.cast : ℤ → ZMod m) (Nat.gcd_eq_gcd_ab s m)
    push_cast at hb
    rwa [ZMod.natCast_self, zero_mul, add_zero] at hb
  have hmem_iff : ∀ a x : ZMod m, x ∈ C a ↔ (g : ZMod m) ∣ (x - a) := by
    intro a x
    rw [← zmod_dvd_sub_iff_mem_coset]
    exact ⟨dvd_trans ⟨((s / g : ℕ) : ZMod m), by rw [← Nat.cast_mul, hs_eq]⟩,
      dvd_trans hsg_dvd⟩
  have heq_disj : ∀ a b : ZMod m, C a = C b ∨ Disjoint (C a) (C b) := by
    intro a b
    by_cases hdisj : Disjoint (C a) (C b)
    · exact Or.inr hdisj
    · left
      rcases Finset.not_disjoint_iff.mp hdisj with ⟨c, hca, hcb⟩
      rw [hmem_iff] at hca hcb
      ext x
      rw [hmem_iff, hmem_iff]
      constructor
      · intro hxa; convert dvd_add (dvd_sub hxa hca) hcb using 1; ring
      · intro hxb; convert dvd_add (dvd_sub hxb hcb) hca using 1; ring
  refine ⟨hcard, heq_disj, ?_, ?_⟩
  · intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [hmem_iff] at hx₁ hx₂
    obtain ⟨k, hk⟩ := dvd_sub hx₂ hx₁
    have hdiff : (i₁ : ZMod m) - (i₂ : ZMod m) = (g : ZMod m) * k := by linear_combination hk
    have hm_dvd : (m : ℤ) ∣ (i₁ : ℤ) - (i₂ : ℤ) - (g : ℤ) * (k.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hdiff, sub_self]
    have hg_dvd : (g : ℤ) ∣ (i₁ : ℤ) - (i₂ : ℤ) := by
      have h1 := dvd_trans (Int.ofNat_dvd.mpr hgm) hm_dvd
      simpa using dvd_add h1 (dvd_mul_right (g : ℤ) (k.val : ℤ))
    obtain ⟨c, hc⟩ := hg_dvd
    have hc0 : c = 0 := by nlinarith [Int.natCast_pos.mpr hgpos]
    rw [hc0, mul_zero] at hc
    exact hne (Int.ofNat.inj (by omega))
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
    refine ⟨x.val % g, Nat.mod_lt x.val hgpos,
      (hmem_iff _ _).mpr ⟨((x.val / g : ℕ) : ZMod m), ?_⟩⟩
    have hdecomp := congr_arg (Nat.cast : ℕ → ZMod m) (Nat.mod_add_div x.val g)
    rw [ZMod.natCast_zmod_val] at hdecomp
    push_cast at hdecomp
    rw [sub_eq_iff_eq_add, add_comm]
    exact hdecomp.symm

theorem chainRowOffset_add_mul_period {m v k l : ℕ} [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (r : ZMod m) (q b : ℕ) :
    chainRowOffset S L r (q * minChainPeriod L + b) =
      chainRowOffset S L r (q * minChainPeriod L) + chainRowOffset S L 0 b := by
  simp only [chainRowOffset_def, Finset.sum_range_add, zero_add, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have he := isChainPeriod_nsmul (minChainPeriod_spec L) q (u : ZMod l)
  have he1 := isChainPeriod_nsmul (minChainPeriod_spec L) q ((u : ZMod l) + 1)
  have hcast1 : ((q * minChainPeriod L + u : ℕ) : ZMod l) =
      (u : ZMod l) + ((q * minChainPeriod L : ℕ) : ZMod l) := by
    push_cast
    ring
  rw [hcast1, add_right_comm (u : ZMod l) _ 1, he.1, he.2, he1.1]

theorem chainRowOffset_mul_period {m v k l : ℕ} [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (r : ZMod m) (d : ℕ) :
    chainRowOffset S L r (d * minChainPeriod L) =
      r + d • chainRowOffset S L 0 (minChainPeriod L) := by
  induction d with
  | zero => simp [chainRowOffset_def]
  | succ d ih =>
    have hidx : (d + 1) * minChainPeriod L = d * minChainPeriod L + minChainPeriod L := by ring
    rw [hidx, chainRowOffset_add_mul_period, ih, succ_nsmul, add_assoc]

private theorem sum_range_zmod {l : ℕ} [NeZero l] {M : Type*} [AddCommMonoid M]
    (g : ZMod l → M) :
    ∑ u ∈ Finset.range l, g (u : ZMod l) = ∑ z : ZMod l, g z := by
  refine Finset.sum_nbij (fun u ↦ (u : ZMod l)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu₁, Nat.mod_eq_of_lt hu₂] at heq
  · intro z _
    exact ⟨z.val, Finset.mem_coe.mpr (Finset.mem_range.mpr z.val_lt), ZMod.natCast_zmod_val z⟩

theorem chainRowOffset_l_eq_neg_qcChainSum {m v k l : ℕ} [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) :
    chainRowOffset S L 0 l = -qcChainSum S L := by
  rw [chainRowOffset_def, zero_add, qcChainSum_def, ← Finset.sum_neg_distrib,
    sum_range_zmod (fun z : ZMod l ↦
      S (L.rowIdx (z + 1)) (L.colIdx z) - S (L.rowIdx z) (L.colIdx z))]
  exact Finset.sum_congr rfl fun t _ ↦ (neg_sub _ _).symm

/-- For a QC cycle chain `L`, advancing `l` steps leaves `chainRowOffset` unchanged. -/
theorem chainRowOffset_add_l {m v k l : ℕ} [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hqc : IsQCCycleChain S L) (r : ZMod m) (t : ℕ) :
    chainRowOffset S L r (t + l) = chainRowOffset S L r t := by
  rw [chainRowOffset_def, chainRowOffset_def, Finset.sum_range_add]
  let f : ZMod l → ZMod m := fun z ↦
    S (L.rowIdx (z + 1)) (L.colIdx z) - S (L.rowIdx z) (L.colIdx z)
  have hf : ∑ z : ZMod l, f z = 0 := by
    have h := chainRowOffset_l_eq_neg_qcChainSum S L
    rw [chainRowOffset_def, zero_add, (isQCCycleChain_iff S L).mp hqc, neg_zero] at h
    change ∑ u ∈ Finset.range l, f (u : ZMod l) = 0 at h
    rwa [sum_range_zmod f] at h
  have hzero : ∑ u ∈ Finset.range l,
      (S (L.rowIdx (((t + u : ℕ) : ZMod l) + 1)) (L.colIdx ((t + u : ℕ) : ZMod l)) -
        S (L.rowIdx ((t + u : ℕ) : ZMod l)) (L.colIdx ((t + u : ℕ) : ZMod l))) = 0 := by
    have hcomp : (∑ u ∈ Finset.range l, f ((t : ZMod l) + (u : ZMod l))) = ∑ z : ZMod l, f z := by
      rw [sum_range_zmod (fun z ↦ f ((t : ZMod l) + z))]
      exact Equiv.sum_comp (Equiv.addLeft (t : ZMod l)) f
    simpa only [f, Nat.cast_add] using hcomp.trans hf
  rw [hzero, add_zero]

theorem nsmul_periodOffset_eq_zero_iff {m v k l : ℕ} [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l} (r : ZMod m)
    (hqc : IsQCCycleChain S L)
    (hdistinct : ∀ d, 1 ≤ d → d < chainRepetition L →
      chainRowOffset S L r (d * minChainPeriod L) ≠ chainRowOffset S L r 0) (d : ℕ) :
    d • chainRowOffset S L 0 (minChainPeriod L) = 0 ↔ chainRepetition L ∣ d := by
  let e := minChainPeriod L
  let n := chainRepetition L
  let s₀ := chainRowOffset S L 0 e
  have hn_pos : 0 < n := chainRepetition_pos L
  have hne_l : n * e = l := Nat.div_mul_cancel (minChainPeriod_dvd_l L)
  have hn_zero : n • s₀ = 0 := by
    have h0 := chainRowOffset_mul_period S L 0 n
    rw [zero_add, hne_l, chainRowOffset_l_eq_neg_qcChainSum,
      (isQCCycleChain_iff S L).mp hqc, neg_zero] at h0
    exact h0.symm
  constructor
  · intro hd0
    let q := d / n
    let rem := d % n
    have hdiv : n * q + rem = d := Nat.div_add_mod d n
    have hrem_lt : rem < n := Nat.mod_lt d hn_pos
    by_cases hrem0 : rem = 0
    · rw [hrem0, add_zero] at hdiv; exact ⟨q, hdiv.symm⟩
    · exfalso
      have hrem_zero : rem • s₀ = 0 := by
        have hdecomp : (n * q + rem) • s₀ = 0 := by rwa [hdiv]
        rwa [add_nsmul, mul_nsmul, hn_zero, smul_zero, zero_add] at hdecomp
      have hne := hdistinct rem (Nat.pos_of_ne_zero hrem0) hrem_lt
      rw [chainRowOffset_mul_period] at hne
      have hrem_zero' : rem • chainRowOffset S L 0 (minChainPeriod L) = 0 := hrem_zero
      rw [hrem_zero', add_zero, chainRowOffset_zero] at hne
      exact hne rfl
  · rintro ⟨q, rfl⟩
    change (n * q) • s₀ = 0
    rw [mul_nsmul, hn_zero, smul_zero]

/-- For an allowable QC cycle chain `L`, the repetition count `n(L)` divides `m`. -/
theorem chainRepetition_dvd_m {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    {S : Fin v → Fin k → ZMod m} {L : CycleChain B l} (r : ZMod m)
    (hqc : IsQCCycleChain S L)
    (hdistinct : ∀ d, 1 ≤ d → d < chainRepetition L →
      chainRowOffset S L r (d * minChainPeriod L) ≠ chainRowOffset S L r 0) :
    chainRepetition L ∣ m := by
  rw [← nsmul_periodOffset_eq_zero_iff r hqc hdistinct m, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul]

/-- For an allowable QC cycle chain `L` and `(i, j) ∈ repeatedBlockSet L`, the row-offset set
`blockRowSet S L r i j` is invariant under addition of `m / chainRepetition L` in `ZMod m`. -/
theorem div_chainRepetition_is_period_blockRowSet {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l} (r : ZMod m)
    (hqc : IsQCCycleChain S L)
    (hdistinct : ∀ d, 1 ≤ d → d < chainRepetition L →
      chainRowOffset S L r (d * minChainPeriod L) ≠ chainRowOffset S L r 0)
    {i : Fin v} {j : Fin k} (_hij : (i, j) ∈ repeatedBlockSet L) :
    (blockRowSet S L r i j).image (· + ((m / chainRepetition L : ℕ) : ZMod m)) =
      blockRowSet S L r i j := by
  let e := minChainPeriod L
  let n := chainRepetition L
  let s₀ := chainRowOffset S L 0 e
  have he : IsChainPeriod L e := minChainPeriod_spec L
  have he_le_l : e ≤ l := minChainPeriod_le_l L
  have hn_pos : 0 < n := chainRepetition_pos L
  have hn_dvd_m : n ∣ m := chainRepetition_dvd_m r hqc hdistinct
  have hn_zero : n • s₀ = 0 := (nsmul_periodOffset_eq_zero_iff r hqc hdistinct n).mpr (dvd_refl n)
  let φ : ℕ → ℕ := fun t ↦ (t + e) % l
  have hshift_all : ∀ t : ℕ, chainRowOffset S L r (t + e) = chainRowOffset S L r t + s₀ := by
    intro t
    have h1 := chainRowOffset_add_mul_period S L r 1 t
    rw [one_mul, add_comm e t] at h1
    have h2 := chainRowOffset_mul_period S L r 1
    rw [one_mul, one_smul] at h2
    rw [h1, h2, chainRowOffset_eq_add_zero S L r t, add_right_comm]
  have hshift_k : ∀ k t : ℕ, t < l →
      chainRowOffset S L r (φ t + k) = chainRowOffset S L r (t + k) + s₀ := by
    intro k t _
    by_cases hlt : t + e < l
    · rw [show φ t = t + e from Nat.mod_eq_of_lt hlt, show t + e + k = (t + k) + e by omega,
        hshift_all]
    · have hmod : φ t = t + e - l := by
        dsimp [φ]; rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
      rw [← chainRowOffset_add_l hqc r (φ t + k), show φ t + k + l = (t + k) + e by omega,
        hshift_all]
  have himg_pred : ∀ (P : ZMod l → Prop) [DecidablePred P] (f : ℕ → ZMod m),
      (∀ z : ZMod l, P (z + (e : ZMod l)) ↔ P z) →
      (∀ t < l, f (φ t) = f t + s₀) →
      (((Finset.range l).filter fun t ↦ P ((t : ℕ) : ZMod l)).image f).image (· + s₀) =
        ((Finset.range l).filter fun t ↦ P ((t : ℕ) : ZMod l)).image f := by
    intro P _ f hP hf
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ⟨ht, hPt⟩, rfl⟩, rfl⟩
      refine ⟨φ t, ⟨Nat.mod_lt _ (NeZero.pos l), ?_⟩, hf t ht⟩
      have hcast : ((φ t : ℕ) : ZMod l) = (t : ZMod l) + (e : ZMod l) := by
        dsimp [φ]; rw [ZMod.natCast_mod]; push_cast; rfl
      rwa [hcast, hP]
    · rintro ⟨t, ⟨ht, hPt⟩, rfl⟩
      let t' := (t + (l - e)) % l
      have ht' : t' < l := Nat.mod_lt _ (NeZero.pos l)
      have hφt' : φ t' = t := by
        dsimp [φ, t']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t + (l - e) + e = t + l by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      have hcast : ((t' : ℕ) : ZMod l) + (e : ZMod l) = (t : ZMod l) := by
        have h := congr_arg (Nat.cast : ℕ → ZMod l) hφt'
        dsimp [φ] at h
        rw [ZMod.natCast_mod] at h
        push_cast at h
        exact h
      refine ⟨f t', ⟨t', ⟨ht', ?_⟩, rfl⟩, ?_⟩
      · rwa [← hP (t' : ZMod l), hcast]
      · rw [← hf t' ht', hφt']
  have hstep_img : (blockRowSet S L r i j).image (· + s₀) = blockRowSet S L r i j := by
    rw [blockRowSet_def, Finset.image_union]
    congr 1
    · exact himg_pred
        (fun z ↦ (L.rowIdx z, L.colIdx z) = (i, j))
        (chainRowOffset S L r)
        (fun z ↦ by rw [(he.2 z).1, (he.2 z).2])
        (fun t ht ↦ by simpa using hshift_k 0 t ht)
    · exact himg_pred
        (fun z ↦ (L.rowIdx (z + 1), L.colIdx z) = (i, j))
        (fun t ↦ chainRowOffset S L r (t + 1))
        (fun z ↦ by rw [add_right_comm z (e : ZMod l) 1, (he.2 (z + 1)).1, (he.2 z).2])
        (fun t ht ↦ hshift_k 1 t ht)
  let q := m / n
  have hnq : n * q = m := Nat.mul_div_cancel' hn_dvd_m
  have hs0_dvd : m ∣ n * s₀.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hn_zero
  have hq_dvd_s0 : q ∣ s₀.val :=
    (Nat.mul_dvd_mul_iff_left hn_pos).mp (dvd_trans ⟨1, by rw [hnq, mul_one]⟩ hs0_dvd)
  let c := s₀.val / q
  have hs0_eq : q * c = s₀.val := Nat.mul_div_cancel' hq_dvd_s0
  have hcop : Nat.Coprime c n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g := Nat.gcd c n
    have hgc : g ∣ c := Nat.gcd_dvd_left c n
    have hgn : g ∣ n := Nat.gcd_dvd_right c n
    let n' := n / g
    have hgn' : g * n' = n := Nat.mul_div_cancel' hgn
    have hn'0 : n' • s₀ = 0 := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val s₀, ← Nat.cast_mul, ← hs0_eq]
      have hmul : n' * (q * c) = m * (c / g) := by
        calc n' * (q * c) = (n' * (g * (c / g))) * q := by rw [Nat.mul_div_cancel' hgc]; ring
          _ = ((g * n') * q) * (c / g) := by ring
          _ = m * (c / g) := by rw [hgn', hnq]
      rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hn_dvd_n' : n ∣ n' := (nsmul_periodOffset_eq_zero_iff r hqc hdistinct n').mp hn'0
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c hn_pos
    have hn_le : n ≤ n' := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn_pos hgn) hg_pos) hn_dvd_n'
    nlinarith
  let u : ℕ := (Nat.gcdA c n : ZMod m).val
  have hu_spec : u • s₀ = (q : ZMod m) := by
    have hbez := congr_arg (fun z : ℤ ↦ ((z * (q : ℤ) : ℤ) : ZMod m)) (Nat.gcd_eq_gcd_ab c n)
    rw [hcop.gcd_eq_one] at hbez
    push_cast at hbez
    have hbez' : (s₀.val : ZMod m) * (Nat.gcdA c n : ZMod m) +
        (m : ZMod m) * (Nat.gcdB c n : ZMod m) = (q : ZMod m) := by
      have hs0_cast : (s₀.val : ZMod m) = ((q * c : ℕ) : ZMod m) :=
        congr_arg Nat.cast hs0_eq.symm
      have hm_cast : (m : ZMod m) = ((n * q : ℕ) : ZMod m) :=
        congr_arg Nat.cast hnq.symm
      rw [hs0_cast, hm_cast]
      push_cast
      calc (q : ZMod m) * (c : ZMod m) * (Nat.gcdA c n : ZMod m) +
              (n : ZMod m) * (q : ZMod m) * (Nat.gcdB c n : ZMod m)
          = ((c : ZMod m) * (Nat.gcdA c n : ZMod m) +
              (n : ZMod m) * (Nat.gcdB c n : ZMod m)) * (q : ZMod m) := by ring
        _ = 1 * (q : ZMod m) := hbez.symm
        _ = (q : ZMod m) := one_mul _
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at hbez'
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    exact hbez'
  rw [← hu_spec]
  exact image_add_nsmul_eq hstep_img u

/-- Corollary: for an allowable QC cycle chain `L` and `(i, j) ∈ repeatedBlockSet L`, the
subset period `p_m(A(i, j))` divides `m / n(L)`. -/
theorem subsetPeriod_blockRowSet_dvd {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l} (r : ZMod m)
    (hqc : IsQCCycleChain S L)
    (hdistinct : ∀ d, 1 ≤ d → d < chainRepetition L →
      chainRowOffset S L r (d * minChainPeriod L) ≠ chainRowOffset S L r 0)
    {i : Fin v} {j : Fin k} (hij : (i, j) ∈ repeatedBlockSet L) :
    subsetPeriod m (blockRowSet S L r i j) ∣ m / chainRepetition L :=
  subsetPeriod_dvd_of_image_eq (div_chainRepetition_is_period_blockRowSet r hqc hdistinct hij)

end ChainRepetition

end Papers.arxiv_2310_12556
