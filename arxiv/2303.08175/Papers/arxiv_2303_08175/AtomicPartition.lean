module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Hua Chang, Po-Ning Chen, Fady Alajaji,
   "On Decoder Ties for the Binary Symmetric Channel with Arbitrarily Distributed Input",
   arXiv:2303.08175 (v1), https://arxiv.org/abs/2303.08175v1, DOI:
   https://doi.org/10.3390/e25040668. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08175.Partition

/-!
# Atomic Coordinate Decomposition and Fine Partitions of $\mathcal{T}_{j|i}$

Formalizes Section 3.3 of Chang–Chen–Alajaji (`arXiv:2303.08175v1`):

* Atomic partition of the differing-coordinate set $\mathcal{S}_{i,j}$ into $2^{M-2}$ cells
  $\mathcal{S}_{i,j}^{(m)}$ (`atomicDiffCoords`) indexed by bitmasks of agreement/disagreement
  with the remaining $M - 2$ codewords, along with constancy of every codeword relative to
  $\mathbf{c}_i$ on each cell (`\eqref{Remark5}`).
* Cumulative coordinate sets $\mathscr{S}_{i,j}^{(m)}$ (`cumDiffCoords`) and their cardinalities
  $\ell_{i,j}^{(m)}$ (`cumDiffCard`).
* Threshold stage map $\eta_k$ (`thresholdStage`, `\eqref{mappingkm}`) for
  $0 \le k < \ell_{i,j}$.
* Second-level partition of $\mathcal{T}_{j|i}$ into $\ell_{i,j}$ stages $\mathcal{T}_{j|i}(k)$
  (`tieBranchStage`) and corresponding disjoint subsets $\mathcal{N}_{j|i}(k)$
  (`noTieBranchStage`) of $\mathcal{N}_{j|i}$ (Definition 3 and Proposition 3).
* Third-level equivalence-class fibers $\mathcal{T}_{j|i}(u; k)$ (`tieBranchFiber`) and
  $\mathcal{N}_{j|i}(u; k)$ (`noTieBranchFiber`) sharing identical coordinates outside
  $\mathscr{S}_{i,j}^{(\eta_k)}$ (Definition 4 and Proposition 4).

## Main declarations

* `Papers.arxiv_2303_08175.atomicDiffCoords`, `Papers.arxiv_2303_08175.cumDiffCoords`,
  `Papers.arxiv_2303_08175.cumDiffCard`: atomic cells $\mathcal{S}_{i,j}^{(m)}$ and cumulative
  sets $\mathscr{S}_{i,j}^{(m)}$.
* `Papers.arxiv_2303_08175.atomicDiffCoords_const_relative`: constancy of every codeword
  `c r` relative to `c i` on each atomic cell.
* `Papers.arxiv_2303_08175.thresholdStage`: stage index map $\eta_k$ for $0 \le k < \ell_{i,j}$.
* `Papers.arxiv_2303_08175.tieBranchStage`, `Papers.arxiv_2303_08175.noTieBranchStage`,
  `Papers.arxiv_2303_08175.biUnion_tieBranchStage_eq`,
  `Papers.arxiv_2303_08175.tieBranchStage_pairwiseDisjoint`,
  `Papers.arxiv_2303_08175.noTieBranchStage_pairwiseDisjoint`: second-level partition.
* `Papers.arxiv_2303_08175.tieBranchFiber`, `Papers.arxiv_2303_08175.noTieBranchFiber`,
  `Papers.arxiv_2303_08175.exists_repSet_tieBranchFiber_partition`: third-level fiber partition.

## Source correspondence

From `paper-revised.tex` (`arXiv:2303.08175v1`):

* Section 3.3, `\eqref{scjm}`, `\eqref{Remark5}`, `\eqref{def1sac}`: `atomicDiffCoords`,
  `atomicDiffCoords_const_relative`, `cumDiffCoords`, `cumDiffCard`.
* Section 3.3, `\eqref{mappingkm}`, `\eqref{mappingkm1}`, `\eqref{mappingkm2}`: `thresholdStage`,
  `one_le_thresholdStage`, `thresholdStage_le_two_pow`, `cumDiffCard_thresholdStage_pred_le`,
  `lt_cumDiffCard_thresholdStage`.
* Section 3.3, Definition 3 (`\label{Definition3}`, `\eqref{p3_a}`, `\eqref{p3_b}`),
  Proposition 3: `tieBranchStage`, `noTieBranchStage`,
  `tieBranchStage_pairwiseDisjoint`, `biUnion_tieBranchStage_eq`,
  `noTieBranchStage_pairwiseDisjoint`.
* Section 3.3, Definition 4 (`\label{Defi3}`, `\eqref{p4_a}`, `\eqref{p4_b}`),
  Proposition 4: `tieBranchFiber`, `noTieBranchFiber`,
  `exists_repSet_tieBranchFiber_partition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08175

open scoped BigOperators ENNReal NNReal
open Finset

/-! ### Atomic coordinate partition $\mathcal{S}_{i,j}^{(m)}$ and cumulative sets -/

section AtomicCoords

/-- The set of message indices in `Fin M` distinct from both `i` and `j`. -/
def remIndices (M : ℕ) (i j : Fin M) : Finset (Fin M) :=
  (Finset.univ.erase i).erase j

/-- Definitional unfolding of `remIndices`. -/
theorem remIndices_def (M : ℕ) (i j : Fin M) :
    remIndices M i j = (Finset.univ.erase i).erase j := by
  unfold remIndices
  rfl

/-- When `i ≠ j`, `(remIndices M i j).card = M - 2`. -/
theorem card_remIndices {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    (remIndices M i j).card = M - 2 := by
  have hj_mem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [remIndices, Finset.card_erase_of_mem hj_mem,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

/-- The `m`-th atomic subset $\mathcal{S}_{i,j}^{(m+1)}$ (`0`-indexed by `m : ℕ`) of
`diffCoords c i j`, partitioning coordinates in `diffCoords c i j` according to the binary
agreement pattern of `c i` with the remaining $M - 2$ codewords. -/
noncomputable def atomicDiffCoords {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M)
    (m : ℕ) : Finset (Fin n) := by
  classical
  let L := (remIndices M i j).toList
  exact (diffCoords c i j).filter fun t ↦
    ∀ s : Fin L.length, decide (c i t ≠ c (L[s]) t) = m.testBit s.1

/-- Membership characterization for `atomicDiffCoords`. -/
theorem mem_atomicDiffCoords_iff {n M : ℕ} {c : Fin M → (Fin n → Bool)} {i j : Fin M} {m : ℕ}
    {t : Fin n} :
    t ∈ atomicDiffCoords c i j m ↔
      t ∈ diffCoords c i j ∧
        ∀ s : Fin (remIndices M i j).toList.length,
          decide (c i t ≠ c ((remIndices M i j).toList[s]) t) = m.testBit s.1 := by
  classical
  simp [atomicDiffCoords]

/-- `atomicDiffCoords c i j m` is a subset of `diffCoords c i j`. -/
theorem atomicDiffCoords_subset_diffCoords {n M : ℕ} (c : Fin M → (Fin n → Bool))
    (i j : Fin M) (m : ℕ) :
    atomicDiffCoords c i j m ⊆ diffCoords c i j := by
  intro t ht
  exact (mem_atomicDiffCoords_iff.mp ht).1

private lemma sum_two_pow_lt (L : ℕ) (f : Fin L → Bool) :
    (∑ s : Fin L, if f s then 2 ^ s.1 else 0) < 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun x ↦ f x.castSucc)
    have h2 : (if f (Fin.last L) then 2 ^ L else 0) ≤ 2 ^ L := by
      split_ifs <;> simp
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    omega

private lemma testBit_add_two_pow_of_lt {a b L k : ℕ} (hk : k < L) :
    (a + 2 ^ L * b).testBit k = a.testBit k := by
  induction k generalizing a L with
  | zero =>
    obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    rw [Nat.testBit_zero, Nat.testBit_zero, pow_succ, mul_comm (2 ^ L') 2, mul_assoc,
      Nat.add_mul_mod_self_left]
  | succ k ih =>
    obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    rw [Nat.testBit_succ, Nat.testBit_succ, pow_succ, mul_comm (2 ^ L') 2, mul_assoc,
      Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    exact ih (by omega)

private lemma testBit_add_two_pow_self_of_lt {a L : ℕ} (ha : a < 2 ^ L) (b : Bool) :
    (a + (if b then 2 ^ L else 0)).testBit L = b := by
  induction L generalizing a with
  | zero =>
    have ha0 : a = 0 := Nat.lt_one_iff.mp (by simpa using ha)
    subst ha0
    cases b <;> rfl
  | succ L ih =>
    rw [Nat.testBit_succ]
    have ha_div : a / 2 < 2 ^ L := by
      rw [pow_succ, mul_comm] at ha
      exact Nat.div_lt_of_lt_mul ha
    have hdiv : (a + (if b then 2 ^ (L + 1) else 0)) / 2 =
        a / 2 + (if b then 2 ^ L else 0) := by
      cases b <;> simp [pow_succ, mul_comm (2 ^ L) 2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    rw [hdiv]
    exact ih ha_div

private lemma testBit_sum_two_pow (L : ℕ) (f : Fin L → Bool) (k : ℕ) (hk : k < L) :
    (∑ s : Fin L, if f s then 2 ^ s.1 else 0).testBit k = f ⟨k, hk⟩ := by
  induction L with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hsplit : (∑ x : Fin L, if f x.castSucc then 2 ^ x.1 else 0) < 2 ^ L :=
      sum_two_pow_lt L (fun x ↦ f x.castSucc)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have htail : (if f (Fin.last L) then 2 ^ L else 0) =
          2 ^ L * (if f (Fin.last L) then 1 else 0) := by split_ifs <;> simp
      rw [htail, testBit_add_two_pow_of_lt hlt]
      exact ih (fun x ↦ f x.castSucc) hlt
    · have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast]
      exact testBit_add_two_pow_self_of_lt hsplit (f (Fin.last k))

/-- Pairwise disjointness of `atomicDiffCoords c i j m` for `m < 2 ^ (M - 2)`. -/
theorem atomicDiffCoords_pairwiseDisjoint {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) :
    (Set.Iio (2 ^ (M - 2))).PairwiseDisjoint (atomicDiffCoords c i j) := by
  intro m₁ hm₁ m₂ hm₂ hmne
  rw [Function.onFun, Finset.disjoint_left]
  intro t ht1 ht2
  have hlen : (remIndices M i j).toList.length = M - 2 := by
    rw [Finset.length_toList, card_remIndices hij]
  apply hmne
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < (remIndices M i j).toList.length
  · have h1 := (mem_atomicDiffCoords_iff.mp ht1).2 ⟨k, hk⟩
    have h2 := (mem_atomicDiffCoords_iff.mp ht2).2 ⟨k, hk⟩
    exact h1.symm.trans h2
  · have hk' : M - 2 ≤ k := by omega
    have hm1' : m₁ < 2 ^ k := lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by omega) hk')
    have hm2' : m₂ < 2 ^ k := lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by omega) hk')
    rw [Nat.testBit_lt_two_pow hm1', Nat.testBit_lt_two_pow hm2']

/-- Covering of `diffCoords c i j` by `{atomicDiffCoords c i j m}_{m < 2 ^ (M - 2)}`. -/
theorem biUnion_atomicDiffCoords_eq {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) :
    (Finset.range (2 ^ (M - 2))).biUnion (atomicDiffCoords c i j) = diffCoords c i j := by
  ext t
  rw [Finset.mem_biUnion]
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨m, _, htm⟩
    exact atomicDiffCoords_subset_diffCoords c i j m htm
  · set L := (remIndices M i j).toList
    have hlen : L.length = M - 2 := by rw [Finset.length_toList, card_remIndices hij]
    let f : Fin L.length → Bool := fun s ↦ decide (c i t ≠ c (L[s]) t)
    let m := ∑ s : Fin L.length, if f s then 2 ^ s.1 else 0
    have hm_lt : m < 2 ^ (M - 2) := by
      rw [← hlen]
      exact sum_two_pow_lt L.length f
    refine ⟨m, Finset.mem_range.mpr hm_lt, mem_atomicDiffCoords_iff.mpr ⟨ht, fun s ↦ ?_⟩⟩
    exact (testBit_sum_two_pow L.length f s.1 s.2).symm

/-- Eq. `\eqref{Remark5}`: on each atomic cell `atomicDiffCoords c i j m`, every codeword `c r`
either agrees with `c i` at all coordinates of the cell or disagrees with `c i` at all coordinates
of the cell. -/
theorem atomicDiffCoords_const_relative {n M : ℕ} (c : Fin M → (Fin n → Bool))
    (i j r : Fin M) (m : ℕ) :
    (∀ t ∈ atomicDiffCoords c i j m, c r t = c i t) ∨
      (∀ t ∈ atomicDiffCoords c i j m, c r t ≠ c i t) := by
  rcases eq_or_ne r i with rfl | hri
  · exact Or.inl fun _ _ ↦ rfl
  rcases eq_or_ne r j with rfl | hrj
  · refine Or.inr fun t ht ↦ ?_
    have hdiff : c i t ≠ c r t :=
      mem_diffCoords_iff.mp (atomicDiffCoords_subset_diffCoords c i r m ht)
    exact hdiff.symm
  · have hr_mem : r ∈ (remIndices M i j).toList := by
      rw [Finset.mem_toList, remIndices, Finset.mem_erase, Finset.mem_erase]
      exact ⟨hrj, hri, Finset.mem_univ r⟩
    obtain ⟨s, hs_lt, hs_eq⟩ := List.mem_iff_getElem.mp hr_mem
    cases hb : m.testBit s
    · refine Or.inl fun t ht ↦ ?_
      have hbit := (mem_atomicDiffCoords_iff.mp ht).2 ⟨s, hs_lt⟩
      rw [hb, decide_eq_false_iff_not, Classical.not_not] at hbit
      change c i t = c (remIndices M i j).toList[s] t at hbit
      rw [hs_eq] at hbit
      exact hbit.symm
    · refine Or.inr fun t ht ↦ ?_
      have hbit := (mem_atomicDiffCoords_iff.mp ht).2 ⟨s, hs_lt⟩
      rw [hb, decide_eq_true_eq] at hbit
      change c i t ≠ c (remIndices M i j).toList[s] t at hbit
      rw [hs_eq] at hbit
      exact hbit.symm

/-- Cumulative coordinate subset
$\mathscr{S}_{i,j}^{(m)} = \bigcup_{h < m} \mathcal{S}_{i,j}^{(h+1)}$ (`0`-indexed by `m`). -/
noncomputable def cumDiffCoords {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M)
    (m : ℕ) : Finset (Fin n) :=
  (Finset.range m).biUnion (atomicDiffCoords c i j)

/-- Definitional unfolding of `cumDiffCoords`. -/
theorem cumDiffCoords_def {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M)
    (m : ℕ) :
    cumDiffCoords c i j m = (Finset.range m).biUnion (atomicDiffCoords c i j) := by
  unfold cumDiffCoords
  rfl

/-- Cardinality $\ell_{i,j}^{(m)} = |\mathscr{S}_{i,j}^{(m)}|$. -/
@[expose] noncomputable def cumDiffCard {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M)
    (m : ℕ) : ℕ :=
  (cumDiffCoords c i j m).card

/-- Definitional unfolding of `cumDiffCard`. -/
theorem cumDiffCard_def {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M)
    (m : ℕ) :
    cumDiffCard c i j m = (cumDiffCoords c i j m).card := by
  unfold cumDiffCard
  rfl

/-- `cumDiffCoords c i j 0 = ∅`. -/
@[simp, grind =]
theorem cumDiffCoords_zero {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M) :
    cumDiffCoords c i j 0 = ∅ := by
  simp [cumDiffCoords]

/-- `cumDiffCard c i j 0 = 0`. -/
@[simp, grind =]
theorem cumDiffCard_zero {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M) :
    cumDiffCard c i j 0 = 0 := by
  simp [cumDiffCard]

/-- `cumDiffCoords` is monotone in `m`. -/
theorem cumDiffCoords_mono {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    cumDiffCoords c i j m₁ ⊆ cumDiffCoords c i j m₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hm)

/-- `cumDiffCard` is monotone in `m`. -/
theorem cumDiffCard_mono {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    cumDiffCard c i j m₁ ≤ cumDiffCard c i j m₂ :=
  Finset.card_le_card (cumDiffCoords_mono c i j hm)

/-- `cumDiffCoords c i j m ⊆ diffCoords c i j`. -/
theorem cumDiffCoords_subset_diffCoords {n M : ℕ} (c : Fin M → (Fin n → Bool))
    (i j : Fin M) (m : ℕ) :
    cumDiffCoords c i j m ⊆ diffCoords c i j := by
  intro t ht
  obtain ⟨h, _, hth⟩ := Finset.mem_biUnion.mp ht
  exact atomicDiffCoords_subset_diffCoords c i j h hth

/-- `cumDiffCard c i j m ≤ (diffCoords c i j).card`. -/
theorem cumDiffCard_le_card_diffCoords {n M : ℕ} (c : Fin M → (Fin n → Bool))
    (i j : Fin M) (m : ℕ) :
    cumDiffCard c i j m ≤ (diffCoords c i j).card :=
  Finset.card_le_card (cumDiffCoords_subset_diffCoords c i j m)

/-- At `m = 2 ^ (M - 2)` (for `i ≠ j`), `cumDiffCoords` equals `diffCoords c i j`. -/
theorem cumDiffCoords_two_pow {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) :
    cumDiffCoords c i j (2 ^ (M - 2)) = diffCoords c i j :=
  biUnion_atomicDiffCoords_eq c hij

/-- At `m = 2 ^ (M - 2)` (for `i ≠ j`), `cumDiffCard` equals `(diffCoords c i j).card`. -/
theorem cumDiffCard_two_pow {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) :
    cumDiffCard c i j (2 ^ (M - 2)) = (diffCoords c i j).card := by
  rw [cumDiffCard, cumDiffCoords_two_pow c hij]

/-- Step decomposition
`cumDiffCoords c i j (m + 1) = cumDiffCoords c i j m ∪ atomicDiffCoords c i j m`. -/
theorem cumDiffCoords_succ {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M) (m : ℕ) :
    cumDiffCoords c i j (m + 1) = cumDiffCoords c i j m ∪ atomicDiffCoords c i j m := by
  rw [cumDiffCoords, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  rfl

/-- Disjointness of `cumDiffCoords c i j m` and `atomicDiffCoords c i j m`
when `m < 2 ^ (M - 2)`. -/
theorem disjoint_cumDiffCoords_atomicDiffCoords {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) {m : ℕ} (hm : m < 2 ^ (M - 2)) :
    Disjoint (cumDiffCoords c i j m) (atomicDiffCoords c i j m) := by
  rw [cumDiffCoords, Finset.disjoint_biUnion_left]
  intro h hh
  have hh_lt : h < m := Finset.mem_range.mp hh
  exact atomicDiffCoords_pairwiseDisjoint c hij (lt_trans hh_lt hm) hm hh_lt.ne

/-- Cardinality recursion
`cumDiffCard c i j (m + 1) = cumDiffCard c i j m + (atomicDiffCoords c i j m).card`. -/
theorem cumDiffCard_succ {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) {m : ℕ} (hm : m < 2 ^ (M - 2)) :
    cumDiffCard c i j (m + 1) = cumDiffCard c i j m + (atomicDiffCoords c i j m).card := by
  rw [cumDiffCard, cumDiffCoords_succ,
    Finset.card_union_of_disjoint (disjoint_cumDiffCoords_atomicDiffCoords c hij hm),
    cumDiffCard]

end AtomicCoords

/-! ### Threshold index map $\eta_k$ and second/third-level partitions -/

section StageAndFiberPartitions

/-- Auxiliary threshold condition for defining `thresholdStage`. -/
noncomputable def stageCond {n M : ℕ} (c : Fin M → (Fin n → Bool))
    (i j : Fin M) (k m : ℕ) : Prop :=
  1 ≤ m ∧
    if k + 1 < (diffCoords c i j).card then
      k + 1 < cumDiffCard c i j m
    else
      cumDiffCard c i j m = (diffCoords c i j).card

private lemma exists_stageCond {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) (k : ℕ) :
    ∃ m, stageCond c i j k m := by
  refine ⟨2 ^ (M - 2), Nat.one_le_two_pow, ?_⟩
  rw [cumDiffCard_two_pow c hij]
  split_ifs with hlt
  · exact hlt
  · rfl

/-- Threshold stage index $\eta_k \in \{1, \dots, 2^{M-2}\}$ (`\eqref{mappingkm}`) for
$0 \le k < |\mathcal{S}_{i,j}|$. -/
noncomputable def thresholdStage {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M)
    (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, stageCond c i j k m then Nat.find h else 1

private lemma thresholdStage_spec {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) (k : ℕ) :
    stageCond c i j k (thresholdStage c i j k) := by
  classical
  have hex := exists_stageCond c hij k
  simp only [thresholdStage, dite_eq_left hex]
  exact Nat.find_spec hex

/-- `1 ≤ thresholdStage c i j k`. -/
theorem one_le_thresholdStage {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M) (k : ℕ) :
    1 ≤ thresholdStage c i j k := by
  classical
  simp only [thresholdStage]
  split_ifs with hex
  · exact (Nat.find_spec hex).1
  · exact le_rfl

/-- `thresholdStage c i j k ≤ 2 ^ (M - 2)` when `i ≠ j`. -/
theorem thresholdStage_le_two_pow {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) (k : ℕ) :
    thresholdStage c i j k ≤ 2 ^ (M - 2) := by
  classical
  have hex := exists_stageCond c hij k
  simp only [thresholdStage, dite_eq_left hex]
  refine Nat.find_min' hex ⟨Nat.one_le_two_pow, ?_⟩
  rw [cumDiffCard_two_pow c hij]
  split_ifs with hlt
  · exact hlt
  · rfl

/-- Upper threshold inequality `k < cumDiffCard c i j (thresholdStage c i j k)`. -/
theorem lt_cumDiffCard_thresholdStage {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k < (diffCoords c i j).card) :
    k < cumDiffCard c i j (thresholdStage c i j k) := by
  have hspec := (thresholdStage_spec c hij k).2
  split_ifs at hspec with hlt
  · omega
  · omega

/-- Strict upper threshold inequality when `k + 1 < (diffCoords c i j).card`. -/
theorem succ_lt_cumDiffCard_thresholdStage {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k + 1 < (diffCoords c i j).card) :
    k + 1 < cumDiffCard c i j (thresholdStage c i j k) := by
  have hspec := (thresholdStage_spec c hij k).2
  rw [ite_eq_left hk] at hspec
  exact hspec

/-- At `k = (diffCoords c i j).card - 1`, `cumDiffCoords` at `thresholdStage` equals
`diffCoords`. -/
theorem cumDiffCoords_thresholdStage_eq_of_eq_sub_one {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k + 1 = (diffCoords c i j).card) :
    cumDiffCoords c i j (thresholdStage c i j k) = diffCoords c i j := by
  have hspec := (thresholdStage_spec c hij k).2
  rw [ite_eq_right (by omega), cumDiffCard] at hspec
  exact Finset.eq_of_subset_of_card_le (cumDiffCoords_subset_diffCoords c i j _) hspec.ge

/-- Lower threshold inequality `cumDiffCard c i j (thresholdStage c i j k - 1) ≤ k + 1`. -/
theorem cumDiffCard_thresholdStage_pred_le {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k < (diffCoords c i j).card) :
    cumDiffCard c i j (thresholdStage c i j k - 1) ≤ k + 1 := by
  classical
  have hex := exists_stageCond c hij k
  have hm₀_ge1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
  have hm₀_find : thresholdStage c i j k = Nat.find hex := by
    simp only [thresholdStage, dite_eq_left hex]
  rw [hm₀_find]
  rcases eq_or_lt_of_le hm₀_ge1 with hm1 | hm_gt1
  · rw [← hm1, Nat.sub_self, cumDiffCard_zero]
    exact Nat.zero_le (k + 1)
  · have hnot : ¬ stageCond c i j k (Nat.find hex - 1) :=
      Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    by_cases hlt : k + 1 < (diffCoords c i j).card
    · have hnot' : ¬ k + 1 < cumDiffCard c i j (Nat.find hex - 1) := by
        intro hlt'
        exact hnot ⟨by omega, by rw [ite_eq_left hlt]; exact hlt'⟩
      omega
    · have hnot' : ¬ cumDiffCard c i j (Nat.find hex - 1) = (diffCoords c i j).card := by
        intro heq'
        exact hnot ⟨by omega, by rw [ite_eq_right hlt]; exact heq'⟩
      have hle_card := cumDiffCard_le_card_diffCoords c i j (Nat.find hex - 1)
      omega

/-- Monotonicity of `thresholdStage` in `k` for `k < (diffCoords c i j).card`. -/
theorem thresholdStage_mono {n M : ℕ} (c : Fin M → (Fin n → Bool))
    {i j : Fin M} (hij : i ≠ j) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ < (diffCoords c i j).card) :
    thresholdStage c i j k₁ ≤ thresholdStage c i j k₂ := by
  classical
  rcases eq_or_lt_of_le hk₁₂ with rfl | hlt
  · exact le_rfl
  · have hex1 := exists_stageCond c hij k₁
    rw [thresholdStage, dite_eq_left hex1]
    refine Nat.find_min' hex1 ⟨one_le_thresholdStage c i j k₂, ?_⟩
    have hlt2 := lt_cumDiffCard_thresholdStage c hij hk₂
    rw [ite_eq_left (by omega : k₁ + 1 < (diffCoords c i j).card)]
    omega

/-- Second-level partition cell $\mathcal{T}_{j|i}(k)$ (`\eqref{p3_a}`). -/
noncomputable def tieBranchStage {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) (k : ℕ) :
    Finset (Fin n → Bool) := by
  classical
  let m := thresholdStage c i j k
  exact (tieBranch p hp0 hp1 c π i j).filter fun y ↦
    cumDiffCard c i j (m - 1) ≤ hammingDistOn (cumDiffCoords c i j (m - 1)) (c i) y + 1 ∧
      hammingDistOn (cumDiffCoords c i j m) (c i) y = k

/-- Membership characterization for `tieBranchStage`. -/
@[simp, grind =]
theorem mem_tieBranchStage_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i j : Fin M} {k : ℕ} {y : Fin n → Bool} :
    y ∈ tieBranchStage p hp0 hp1 c π i j k ↔
      y ∈ tieBranch p hp0 hp1 c π i j ∧
        cumDiffCard c i j (thresholdStage c i j k - 1) ≤
          hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) y + 1 ∧
        hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k)) (c i) y = k := by
  classical
  simp [tieBranchStage]

/-- Second-level subset $\mathcal{N}_{j|i}(k)$ (`\eqref{p3_b}`). -/
noncomputable def noTieBranchStage {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) (k : ℕ) :
    Finset (Fin n → Bool) := by
  classical
  let m := thresholdStage c i j k
  exact (noTieBranch p hp0 hp1 c π i j).filter fun y ↦
    hammingDistOn (cumDiffCoords c i j (m - 1)) (c i) y = cumDiffCard c i j (m - 1) ∧
      hammingDistOn (cumDiffCoords c i j m) (c i) y = k + 1

/-- Membership characterization for `noTieBranchStage`. -/
@[simp, grind =]
theorem mem_noTieBranchStage_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i j : Fin M} {k : ℕ} {y : Fin n → Bool} :
    y ∈ noTieBranchStage p hp0 hp1 c π i j k ↔
      y ∈ noTieBranch p hp0 hp1 c π i j ∧
        hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) y =
          cumDiffCard c i j (thresholdStage c i j k - 1) ∧
        hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k)) (c i) y = k + 1 := by
  classical
  simp [noTieBranchStage]

/-- Proposition 3(i) disjointness: `{tieBranchStage ... k}_{k < (diffCoords c i j).card}` are
pairwise disjoint. -/
theorem tieBranchStage_pairwiseDisjoint {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) {i j : Fin M} (hij : i ≠ j) :
    (Set.Iio (diffCoords c i j).card).PairwiseDisjoint (tieBranchStage p hp0 hp1 c π i j) := by
  intro k₁ hk₁ k₂ hk₂ hkne
  rw [Set.mem_Iio] at hk₁ hk₂
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hk₂ hk₁ hkne.symm (lt_of_le_of_ne (not_lt.mp hlt) hkne.symm)).symm
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨_, _, heq1⟩ := mem_tieBranchStage_iff.mp hy1
  obtain ⟨_, hlow2, heq2⟩ := mem_tieBranchStage_iff.mp hy2
  have hm_le : thresholdStage c i j k₁ ≤ thresholdStage c i j k₂ :=
    thresholdStage_mono c hij hlt.le hk₂
  rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
  · rw [hm_eq, heq2] at heq1
    omega
  · have hstrict1 := succ_lt_cumDiffCard_thresholdStage c hij
      (by omega : k₁ + 1 < (diffCoords c i j).card)
    have hsub : cumDiffCoords c i j (thresholdStage c i j k₁) ⊆
        cumDiffCoords c i j (thresholdStage c i j k₂ - 1) :=
      cumDiffCoords_mono c i j (by omega)
    have hsdiff := hammingDistOn_sdiff hsub (c i) y
    have hrem_le : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k₂ - 1) \
        cumDiffCoords c i j (thresholdStage c i j k₁)) (c i) y ≤
        (cumDiffCoords c i j (thresholdStage c i j k₂ - 1) \
          cumDiffCoords c i j (thresholdStage c i j k₁)).card :=
      hammingDistOn_le_card _ _ _
    have hcard_sdiff : (cumDiffCoords c i j (thresholdStage c i j k₂ - 1) \
        cumDiffCoords c i j (thresholdStage c i j k₁)).card +
        cumDiffCard c i j (thresholdStage c i j k₁) =
        cumDiffCard c i j (thresholdStage c i j k₂ - 1) :=
      Finset.card_sdiff_add_card_eq_card hsub
    omega

/-- Proposition 3(i) covering:
`(Finset.range (diffCoords c i j).card).biUnion (tieBranchStage ...)` equals `tieBranch ... i j`. -/
theorem biUnion_tieBranchStage_eq {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) {i j : Fin M} (hij : i ≠ j) :
    (Finset.range (diffCoords c i j).card).biUnion (tieBranchStage p hp0 hp1 c π i j) =
      tieBranch p hp0 hp1 c π i j := by
  ext y
  rw [Finset.mem_biUnion]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨k, _, hyk⟩
    exact (mem_tieBranchStage_iff.mp hyk).1
  · obtain ⟨_, _, hd_lt, _⟩ := mem_tieBranch_iff.mp hy
    have hL_pos : 0 < (diffCoords c i j).card := Nat.zero_lt_of_lt hd_lt
    by_cases htop : hammingDistOn (diffCoords c i j) (c i) y = (diffCoords c i j).card - 1
    · refine ⟨(diffCoords c i j).card - 1, Finset.mem_range.mpr (by omega),
        mem_tieBranchStage_iff.mpr ⟨hy, ?_, ?_⟩⟩
      · have hsub : cumDiffCoords c i j (thresholdStage c i j ((diffCoords c i j).card - 1) - 1) ⊆
            diffCoords c i j :=
          cumDiffCoords_subset_diffCoords c i j _
        have hsdiff := hammingDistOn_sdiff hsub (c i) y
        have hrem_le : hammingDistOn (diffCoords c i j \
            cumDiffCoords c i j (thresholdStage c i j ((diffCoords c i j).card - 1) - 1)) (c i) y ≤
            (diffCoords c i j \
              cumDiffCoords c i j (thresholdStage c i j ((diffCoords c i j).card - 1) - 1)).card :=
          hammingDistOn_le_card _ _ _
        have hcard_sdiff : (diffCoords c i j \
            cumDiffCoords c i j (thresholdStage c i j ((diffCoords c i j).card - 1) - 1)).card +
            cumDiffCard c i j (thresholdStage c i j ((diffCoords c i j).card - 1) - 1) =
            (diffCoords c i j).card :=
          Finset.card_sdiff_add_card_eq_card hsub
        omega
      · rw [cumDiffCoords_thresholdStage_eq_of_eq_sub_one c hij (by omega), htop]
    · let S := (Finset.Icc 1 (2 ^ (M - 2))).filter fun m ↦
        hammingDistOn (cumDiffCoords c i j m) (c i) y + 1 < cumDiffCard c i j m
      have hSne : S.Nonempty := by
        refine ⟨2 ^ (M - 2), Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, le_rfl⟩, ?_⟩⟩
        rw [cumDiffCoords_two_pow c hij, cumDiffCard_two_pow c hij]
        omega
      have hm₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      obtain ⟨hm₀_ge1, hm₀_le⟩ := Finset.mem_Icc.mp hm₀_mem.1
      have hm₀_lt : hammingDistOn (cumDiffCoords c i j (S.min' hSne)) (c i) y + 1 <
          cumDiffCard c i j (S.min' hSne) := hm₀_mem.2
      have hk_lt_L : hammingDistOn (cumDiffCoords c i j (S.min' hSne)) (c i) y <
          (diffCoords c i j).card := by
        have := cumDiffCard_le_card_diffCoords c i j (S.min' hSne)
        omega
      have hk_succ_lt : hammingDistOn (cumDiffCoords c i j (S.min' hSne)) (c i) y + 1 <
          (diffCoords c i j).card := by
        have := cumDiffCard_le_card_diffCoords c i j (S.min' hSne)
        omega
      have hpred_ge : cumDiffCard c i j (S.min' hSne - 1) ≤
          hammingDistOn (cumDiffCoords c i j (S.min' hSne - 1)) (c i) y + 1 := by
        rcases eq_or_lt_of_le hm₀_ge1 with hm1 | hm_gt1
        · rw [← hm1, Nat.sub_self, cumDiffCard_zero]
          exact Nat.zero_le _
        · have hnot : ¬ (hammingDistOn (cumDiffCoords c i j (S.min' hSne - 1)) (c i) y + 1 <
              cumDiffCard c i j (S.min' hSne - 1)) := by
            intro hlt_pred
            have hle_min : S.min' hSne ≤ S.min' hSne - 1 := Finset.min'_le S (S.min' hSne - 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt_pred⟩)
            omega
          omega
      have heta_eq : thresholdStage c i j
          (hammingDistOn (cumDiffCoords c i j (S.min' hSne)) (c i) y) = S.min' hSne := by
        classical
        have hex := exists_stageCond c hij
          (hammingDistOn (cumDiffCoords c i j (S.min' hSne)) (c i) y)
        simp only [thresholdStage, dite_eq_left hex]
        refine le_antisymm ?_ ?_
        · refine Nat.find_min' hex ⟨hm₀_ge1, ?_⟩
          rw [ite_eq_left hk_succ_lt]
          exact hm₀_lt
        · have hspec := (Nat.find_spec hex).2
          rw [ite_eq_left hk_succ_lt] at hspec
          by_contra hlt_m₀
          have hle_pred : Nat.find hex ≤ S.min' hSne - 1 := by omega
          have hcard_mono := cumDiffCard_mono c i j hle_pred
          have hdist_pred : hammingDistOn (cumDiffCoords c i j (S.min' hSne - 1)) (c i) y ≤
              hammingDistOn (cumDiffCoords c i j (S.min' hSne)) (c i) y :=
            hammingDistOn_le_of_subset (cumDiffCoords_mono c i j (Nat.sub_le _ _)) _ _
          omega
      refine ⟨hammingDistOn (cumDiffCoords c i j (S.min' hSne)) (c i) y,
        Finset.mem_range.mpr hk_lt_L, mem_tieBranchStage_iff.mpr ⟨hy, ?_, ?_⟩⟩
      · rw [heta_eq]
        exact hpred_ge
      · rw [heta_eq]

/-- Proposition 3(ii): `{noTieBranchStage ... k}_{k < (diffCoords c i j).card}` are pairwise
disjoint subsets of `noTieBranch ... i j`. -/
theorem noTieBranchStage_pairwiseDisjoint {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) {i j : Fin M} (hij : i ≠ j) :
    (Set.Iio (diffCoords c i j).card).PairwiseDisjoint
      (noTieBranchStage p hp0 hp1 c π i j) := by
  intro k₁ hk₁ k₂ hk₂ hkne
  rw [Set.mem_Iio] at hk₁ hk₂
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hk₂ hk₁ hkne.symm (lt_of_le_of_ne (not_lt.mp hlt) hkne.symm)).symm
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨_, _, heq1⟩ := mem_noTieBranchStage_iff.mp hy1
  obtain ⟨_, hlow2, heq2⟩ := mem_noTieBranchStage_iff.mp hy2
  have hm_le : thresholdStage c i j k₁ ≤ thresholdStage c i j k₂ :=
    thresholdStage_mono c hij hlt.le hk₂
  rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
  · rw [hm_eq, heq2] at heq1
    omega
  · have hstrict1 := succ_lt_cumDiffCard_thresholdStage c hij
      (by omega : k₁ + 1 < (diffCoords c i j).card)
    have hsub : cumDiffCoords c i j (thresholdStage c i j k₁) ⊆
        cumDiffCoords c i j (thresholdStage c i j k₂ - 1) :=
      cumDiffCoords_mono c i j (by omega)
    have hsdiff := hammingDistOn_sdiff hsub (c i) y
    have hrem_le : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k₂ - 1) \
        cumDiffCoords c i j (thresholdStage c i j k₁)) (c i) y ≤
        (cumDiffCoords c i j (thresholdStage c i j k₂ - 1) \
          cumDiffCoords c i j (thresholdStage c i j k₁)).card :=
      hammingDistOn_le_card _ _ _
    have hcard_sdiff : (cumDiffCoords c i j (thresholdStage c i j k₂ - 1) \
        cumDiffCoords c i j (thresholdStage c i j k₁)).card +
        cumDiffCard c i j (thresholdStage c i j k₁) =
        cumDiffCard c i j (thresholdStage c i j k₂ - 1) :=
      Finset.card_sdiff_add_card_eq_card hsub
    omega

/-- Third-level equivalence fiber $\mathcal{T}_{j|i}(u^n; k)$ (`\eqref{p4_a}`). -/
noncomputable def tieBranchFiber {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) (k : ℕ)
    (u : Fin n → Bool) : Finset (Fin n → Bool) := by
  classical
  exact (tieBranchStage p hp0 hp1 c π i j k).filter fun y ↦
    hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k))ᶜ u y = 0

/-- Membership characterization for `tieBranchFiber`. -/
@[simp, grind =]
theorem mem_tieBranchFiber_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i j : Fin M} {k : ℕ}
    {u y : Fin n → Bool} :
    y ∈ tieBranchFiber p hp0 hp1 c π i j k u ↔
      y ∈ tieBranchStage p hp0 hp1 c π i j k ∧
        hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k))ᶜ u y = 0 := by
  classical
  simp [tieBranchFiber]

/-- Third-level equivalence fiber $\mathcal{N}_{j|i}(u^n; k)$ (`\eqref{p4_b}`). -/
noncomputable def noTieBranchFiber {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) (k : ℕ)
    (u : Fin n → Bool) : Finset (Fin n → Bool) := by
  classical
  exact (noTieBranchStage p hp0 hp1 c π i j k).filter fun y ↦
    hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k))ᶜ u y = 0

/-- Membership characterization for `noTieBranchFiber`. -/
@[simp, grind =]
theorem mem_noTieBranchFiber_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i j : Fin M} {k : ℕ}
    {u y : Fin n → Bool} :
    y ∈ noTieBranchFiber p hp0 hp1 c π i j k u ↔
      y ∈ noTieBranchStage p hp0 hp1 c π i j k ∧
        hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k))ᶜ u y = 0 := by
  classical
  simp [noTieBranchFiber]

/-- `noTieBranchFiber ... u` is a subset of `noTieBranchStage ...`. -/
theorem noTieBranchFiber_subset_noTieBranchStage {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) (k : ℕ)
    (u : Fin n → Bool) :
    noTieBranchFiber p hp0 hp1 c π i j k u ⊆ noTieBranchStage p hp0 hp1 c π i j k :=
  Finset.filter_subset _ _

/-- Proposition 4: there exists a representative subset $\mathcal{U}_{j|i}(k) \subseteq
\mathcal{T}_{j|i}(k)$ such that $\{\mathcal{T}_{j|i}(u; k)\}_{u \in \mathcal{U}_{j|i}(k)}$
partitions $\mathcal{T}_{j|i}(k)$ and $\{\mathcal{N}_{j|i}(u; k)\}_{u \in \mathcal{U}_{j|i}(k)}$
are pairwise disjoint subsets of $\mathcal{N}_{j|i}(k)$. -/
theorem exists_repSet_tieBranchFiber_partition {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) (k : ℕ) :
    ∃ U : Finset (Fin n → Bool),
      U ⊆ tieBranchStage p hp0 hp1 c π i j k ∧
      (U : Set (Fin n → Bool)).PairwiseDisjoint (tieBranchFiber p hp0 hp1 c π i j k) ∧
      U.biUnion (tieBranchFiber p hp0 hp1 c π i j k) = tieBranchStage p hp0 hp1 c π i j k ∧
      (U : Set (Fin n → Bool)).PairwiseDisjoint (noTieBranchFiber p hp0 hp1 c π i j k) := by
  classical
  let T := tieBranchStage p hp0 hp1 c π i j k
  let Sc := (cumDiffCoords c i j (thresholdStage c i j k))ᶜ
  let proj : (Fin n → Bool) → (Sc → Bool) := fun y t ↦ y t.1
  let U := (T.image proj).biUnion fun pattern ↦
    if h : (T.filter fun y ↦ proj y = pattern).Nonempty then {h.choose} else ∅
  have hU_sub : U ⊆ T := by
    intro u hu
    obtain ⟨pat, _, hpat⟩ := Finset.mem_biUnion.mp hu
    split_ifs at hpat with h
    · rw [Finset.mem_singleton] at hpat
      subst hpat
      exact (Finset.mem_filter.mp h.choose_spec).1
    · exact absurd hpat (Finset.notMem_empty u)
  have hproj_inj : Set.InjOn proj (U : Set (Fin n → Bool)) := by
    intro u₁ hu₁ u₂ hu₂ hpeq
    obtain ⟨pat₁, _, hpat₁⟩ := Finset.mem_biUnion.mp hu₁
    obtain ⟨pat₂, _, hpat₂⟩ := Finset.mem_biUnion.mp hu₂
    split_ifs at hpat₁ with h₁
    · split_ifs at hpat₂ with h₂
      · rw [Finset.mem_singleton] at hpat₁ hpat₂
        have hu₁_pat : proj u₁ = pat₁ := by
          rw [hpat₁]
          exact (Finset.mem_filter.mp h₁.choose_spec).2
        have hu₂_pat : proj u₂ = pat₂ := by
          rw [hpat₂]
          exact (Finset.mem_filter.mp h₂.choose_spec).2
        have hpat_eq : pat₁ = pat₂ := hu₁_pat.symm.trans (hpeq.trans hu₂_pat)
        subst hpat_eq
        rw [hpat₁, hpat₂]
      · exact absurd hpat₂ (Finset.notMem_empty u₂)
    · exact absurd hpat₁ (Finset.notMem_empty u₁)
  have hdisj_agree : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
      hammingDistOn Sc u₁ u₂ ≠ 0 := by
    intro u₁ hu₁ u₂ hu₂ hne h0
    apply hne
    apply hproj_inj hu₁ hu₂
    funext ⟨t, ht⟩
    exact hammingDistOn_eq_zero_iff.mp h0 t ht
  refine ⟨U, hU_sub, ?_, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := hammingDistOn_eq_zero_iff.mp (mem_tieBranchFiber_iff.mp hy1).2
    have h2 := hammingDistOn_eq_zero_iff.mp (mem_tieBranchFiber_iff.mp hy2).2
    exact hdisj_agree u₁ hu₁ u₂ hu₂ hne
      (hammingDistOn_eq_zero_iff.mpr fun t ht ↦ (h1 t ht).trans (h2 t ht).symm)
  · ext y
    rw [Finset.mem_biUnion]
    refine ⟨?_, fun hyT ↦ ?_⟩
    · rintro ⟨u, _, hyu⟩
      exact (mem_tieBranchFiber_iff.mp hyu).1
    · have hpat_mem : proj y ∈ T.image proj := Finset.mem_image_of_mem proj hyT
      let B := T.filter fun z ↦ proj z = proj y
      have hBne : B.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyT, rfl⟩⟩
      let u := hBne.choose
      have huB : u ∈ B := hBne.choose_spec
      have huU : u ∈ U := by
        refine Finset.mem_biUnion.mpr ⟨proj y, hpat_mem, ?_⟩
        simp only [B, dite_eq_left hBne, Finset.mem_singleton]
        rfl
      refine ⟨u, huU, mem_tieBranchFiber_iff.mpr
        ⟨hyT, hammingDistOn_eq_zero_iff.mpr fun t ht ↦ ?_⟩⟩
      have hpu : proj u = proj y := (Finset.mem_filter.mp huB).2
      exact congrFun hpu ⟨t, ht⟩
  · intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := hammingDistOn_eq_zero_iff.mp (mem_noTieBranchFiber_iff.mp hy1).2
    have h2 := hammingDistOn_eq_zero_iff.mp (mem_noTieBranchFiber_iff.mp hy2).2
    exact hdisj_agree u₁ hu₁ u₂ hu₂ hne
      (hammingDistOn_eq_zero_iff.mpr fun t ht ↦ (h1 t ht).trans (h2 t ht).symm)

end StageAndFiberPartitions

end Papers.arxiv_2303_08175
