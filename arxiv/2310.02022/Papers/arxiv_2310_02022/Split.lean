module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Vaskin, Dmitri Jakovlev, Fedor
   Bakharev, "Optimizing substructure search: a novel approach for efficient querying in large
   chemical databases", arXiv:2310.02022, https://arxiv.org/abs/2310.02022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.List.ArgMin
public import Papers.arxiv_2310_02022.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Balanced Fingerprint Splitting (`Algorithm 4`, `arXiv:2310.02022`)

This module formalizes Algorithm 4 (`SplitFingerprints`, `alg:SplitFingerprints`,
`main.tex:237-256`) and the associated splitting analysis (`main.tex:258-275`) from
Vsevolod Vaskin, Dmitri Jakovlev, and Fedor Bakharev, *Optimizing substructure search:
a novel approach for efficient querying in large chemical databases* (`arXiv:2310.02022`).

## Main definitions

- `Papers.arxiv_2310_02022.countOnes`, `countZeros`: counts of fingerprints with bit `i`
  equal to `1` or `0`.
- `Papers.arxiv_2310_02022.splitImbalance`: objective `| |ℱ| - 2k |` (`main.tex:243`).
- `Papers.arxiv_2310_02022.bestSplitBit`: optimal coordinate `j = argmin_i | |ℱ| - 2k_i |`
  computed via `List.argmin`.
- `Papers.arxiv_2310_02022.takeLastElements`, `dropLastElements`: list slice primitives
  matching `TakeLastElements` and `DropLastElements` (`main.tex:247-251`).
- `Papers.arxiv_2310_02022.naiveSplitByBit`: un-rebalanced partition `{F | F[j] = 0}`,
  `{F | F[j] = 1}` (`main.tex:244-245, 262-264`).
- `Papers.arxiv_2310_02022.rebalanceSplit`: rebalancing step yielding sizes `⌊n/2⌋` and `⌈n/2⌉`
  (`main.tex:246-252`).
- `Papers.arxiv_2310_02022.splitFingerprints`: full Algorithm 4 (`alg:SplitFingerprints`).

## Main results

- `Papers.arxiv_2310_02022.bestSplitBit_le`: `bestSplitBit` minimizes `splitImbalance`.
- `Papers.arxiv_2310_02022.splitFingerprints_perm` and `splitFingerprints_disjoint_of_nodup`:
  exact partition conservation (`ℱ_l ⊔ ℱ_r = ℱ`, `main.tex:230`).
- `Papers.arxiv_2310_02022.splitFingerprints_left_length` and `splitFingerprints_right_length`:
  exact partition sizes `⌊n/2⌋` and `⌈n/2⌉` (`main.tex:273`).
- `Papers.arxiv_2310_02022.naiveSplitByBit_prunes_of_bit_true` and
  `splitFingerprints_prunes_left_of_ge`: left-subtree centroid pruning guarantees
  (`main.tex:262-264, 270-274`).
-/

public section

namespace Papers.arxiv_2310_02022

/-- Number of fingerprints in `F` having bit `i` equal to `1` (`k = #{F ∈ ℱ | F_i = 1}`,
`main.tex:243`). -/
@[expose]
def countOnes {fl : ℕ} (F : List (Fingerprint fl)) (i : Fin fl) : ℕ :=
  (F.filter fun f ↦ f i).length

/-- Number of fingerprints in `F` having bit `i` equal to `0` (`n_0`, `main.tex:271`). -/
@[expose]
def countZeros {fl : ℕ} (F : List (Fingerprint fl)) (i : Fin fl) : ℕ :=
  (F.filter fun f ↦ !(f i)).length

/-- Every fingerprint has bit `i` equal to either `0` or `1`, so `n_0 + n_1 = |ℱ|`
(`main.tex:271`). -/
theorem countZeros_add_countOnes {fl : ℕ} (F : List (Fingerprint fl)) (i : Fin fl) :
    countZeros F i + countOnes F i = F.length := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    simp only [countZeros, countOnes, List.filter_cons, List.length_cons] at ih ⊢
    cases f i <;> simp <;> omega

/-- For duplicate-free lists, `countOnes F i` equals the `Finset` cardinality
`#{F ∈ ℱ | F_i = 1}` (`main.tex:243`). -/
theorem countOnes_eq_card_filter_of_nodup {fl : ℕ} {F : List (Fingerprint fl)} (hF : F.Nodup)
    (i : Fin fl) :
    countOnes F i = (F.toFinset.filter fun f ↦ f i = true).card := by
  rw [countOnes, ← List.toFinset_card_of_nodup (hF.filter _)]
  congr 1
  ext f
  simp

/-- The imbalance objective `| |ℱ| - 2k |` minimized in line 1 of Algorithm 4
(`main.tex:243`). -/
@[expose]
def splitImbalance {fl : ℕ} (F : List (Fingerprint fl)) (i : Fin fl) : ℕ :=
  Int.natAbs ((F.length : ℤ) - 2 * (countOnes F i : ℤ))

/-- Equivalence `| |ℱ| - 2 n_1 | = | n_0 - n_1 |`. -/
theorem splitImbalance_eq_abs_diff {fl : ℕ} (F : List (Fingerprint fl)) (i : Fin fl) :
    splitImbalance F i = Int.natAbs ((countZeros F i : ℤ) - (countOnes F i : ℤ)) := by
  have hsum := countZeros_add_countOnes F i
  simp only [splitImbalance]
  congr 1
  omega

/-- The imbalance is always at most `|ℱ|`. -/
theorem splitImbalance_le_length {fl : ℕ} (F : List (Fingerprint fl)) (i : Fin fl) :
    splitImbalance F i ≤ F.length := by
  have hsum := countZeros_add_countOnes F i
  simp only [splitImbalance]
  omega

/-- The coordinate `j = argmin_i | |ℱ| - 2 k_i |` chosen in line 1 of Algorithm 4
(`main.tex:243`), computed deterministically as the first minimizer over `Fin fl`. -/
@[expose]
def bestSplitBit {fl : ℕ} (hfl : 0 < fl) (F : List (Fingerprint fl)) : Fin fl :=
  ((List.finRange fl).argmin (splitImbalance F)).getD ⟨0, hfl⟩

/-- Optimality of `bestSplitBit`: its imbalance is minimal among all bit positions
`i ∈ {1, ..., fl}` (`main.tex:243`). -/
theorem bestSplitBit_le {fl : ℕ} (hfl : 0 < fl) (F : List (Fingerprint fl)) (i : Fin fl) :
    splitImbalance F (bestSplitBit hfl F) ≤ splitImbalance F i :=
  List.getD_argmin_le (List.mem_finRange i) ⟨0, hfl⟩

/-- Returns the last `k` elements of `L`, matching `TakeLastElements(L, k)`
(`main.tex:247, 250`). -/
@[expose]
def takeLastElements {α : Type*} (L : List α) (k : ℕ) : List α :=
  L.drop (L.length - k)

/-- Drops the last `k` elements of `L`, matching `DropLastElements(L, k)`
(`main.tex:248, 251`). -/
@[expose]
def dropLastElements {α : Type*} (L : List α) (k : ℕ) : List α :=
  L.take (L.length - k)

/-- Splitting a list into `dropLastElements L k` and `takeLastElements L k` reconstructs `L`. -/
@[simp]
theorem dropLastElements_append_takeLastElements {α : Type*} (L : List α) (k : ℕ) :
    dropLastElements L k ++ takeLastElements L k = L :=
  List.take_append_drop (L.length - k) L

/-- Length of `takeLastElements L k` when `k ≤ L.length`. -/
theorem length_takeLastElements {α : Type*} {L : List α} {k : ℕ} (hk : k ≤ L.length) :
    (takeLastElements L k).length = k := by
  simp only [takeLastElements, List.length_drop]
  omega

/-- Length of `dropLastElements L k`. -/
theorem length_dropLastElements {α : Type*} (L : List α) (k : ℕ) :
    (dropLastElements L k).length = L.length - k := by
  simp only [dropLastElements, List.length_take]
  omega

/-- Every element of `takeLastElements L k` belongs to `L`. -/
theorem mem_of_mem_takeLastElements {α : Type*} {L : List α} {k : ℕ} {x : α}
    (hx : x ∈ takeLastElements L k) : x ∈ L :=
  List.mem_of_mem_drop hx

/-- Every element of `dropLastElements L k` belongs to `L`. -/
theorem mem_of_mem_dropLastElements {α : Type*} {L : List α} {k : ℕ} {x : α}
    (hx : x ∈ dropLastElements L k) : x ∈ L :=
  List.mem_of_mem_take hx

/-- The initial bit-based partition `(F_l, F_r) = ({F | F[j] = 0}, {F | F[j] = 1})`
(`main.tex:244-245, 262-264`). -/
@[expose]
def naiveSplitByBit {fl : ℕ} (F : List (Fingerprint fl)) (j : Fin fl) :
    List (Fingerprint fl) × List (Fingerprint fl) :=
  (F.filter fun f ↦ !(f j), F.filter fun f ↦ f j)

/-- Left partition length of `naiveSplitByBit` equals `countZeros`. -/
@[simp]
theorem naiveSplitByBit_fst_length {fl : ℕ} (F : List (Fingerprint fl)) (j : Fin fl) :
    (naiveSplitByBit F j).1.length = countZeros F j :=
  rfl

/-- Right partition length of `naiveSplitByBit` equals `countOnes`. -/
@[simp]
theorem naiveSplitByBit_snd_length {fl : ℕ} (F : List (Fingerprint fl)) (j : Fin fl) :
    (naiveSplitByBit F j).2.length = countOnes F j :=
  rfl

/-- Concatenating the two halves of `naiveSplitByBit F j` is a permutation of `F`. -/
theorem naiveSplitByBit_perm {fl : ℕ} (F : List (Fingerprint fl)) (j : Fin fl) :
    ((naiveSplitByBit F j).1 ++ (naiveSplitByBit F j).2).Perm F := by
  induction F with
  | nil => exact List.Perm.nil
  | cons f F ih =>
    simp only [naiveSplitByBit, List.filter_cons] at ih ⊢
    cases hf : f j
    · simpa using ih.cons f
    · simpa using (List.perm_middle.trans (ih.cons f))

/-- Every fingerprint in `(naiveSplitByBit F j).1` has bit `j` equal to `false`. -/
theorem naiveSplitByBit_left_bit_false {fl : ℕ} {F : List (Fingerprint fl)} {j : Fin fl}
    {f : Fingerprint fl} (hf : f ∈ (naiveSplitByBit F j).1) : f j = false := by
  have hmem := (List.mem_filter.mp hf).2
  simpa using hmem

/-- Every fingerprint in `(naiveSplitByBit F j).2` has bit `j` equal to `true`. -/
theorem naiveSplitByBit_right_bit_true {fl : ℕ} {F : List (Fingerprint fl)} {j : Fin fl}
    {f : Fingerprint fl} (hf : f ∈ (naiveSplitByBit F j).2) : f j = true :=
  (List.mem_filter.mp hf).2

/-- The centroid of the left part of `naiveSplitByBit F j` has bit `j` equal to `false`. -/
theorem naiveSplitByBit_left_centroid_bit_false {fl : ℕ} (F : List (Fingerprint fl)) (j : Fin fl) :
    listCentroid (naiveSplitByBit F j).1 j = false :=
  listCentroid_apply_eq_false_iff.mpr fun _ hf ↦ naiveSplitByBit_left_bit_false hf

/-- Pruning property of the un-rebalanced bit split (`main.tex:262-264`): whenever `q j = true`,
`q` is not a submask of the left centroid, so the entire left subtree is pruned. -/
theorem naiveSplitByBit_prunes_of_bit_true {fl : ℕ} (F : List (Fingerprint fl)) {j : Fin fl}
    {q : Fingerprint fl} (hq : q j = true) :
    ¬ q ≤ listCentroid (naiveSplitByBit F j).1 :=
  fingerprint_not_le_iff.mpr ⟨j, hq, naiveSplitByBit_left_centroid_bit_false F j⟩

/-- The rebalancing phase of Algorithm 4 (`main.tex:246-252`): transfers the trailing elements
from whichever side exceeds its target size `⌊n/2⌋` or `⌈n/2⌉` to the other side. -/
@[expose]
def rebalanceSplit {α : Type*} (Fl Fr : List α) : List α × List α :=
  let n := Fl.length + Fr.length
  let halfFloor := n / 2
  let halfCeil := (n + 1) / 2
  if Fl.length > halfFloor then
    let k := Fl.length - halfFloor
    (dropLastElements Fl k, Fr ++ takeLastElements Fl k)
  else if Fr.length > halfCeil then
    let k := Fr.length - halfCeil
    (Fl ++ takeLastElements Fr k, dropLastElements Fr k)
  else
    (Fl, Fr)

/-- `rebalanceSplit` preserves all elements with exact multiplicities (as a list permutation). -/
theorem rebalanceSplit_perm {α : Type*} (Fl Fr : List α) :
    ((rebalanceSplit Fl Fr).1 ++ (rebalanceSplit Fl Fr).2).Perm (Fl ++ Fr) := by
  dsimp only [rebalanceSplit]
  split_ifs with h1 h2
  · dsimp only
    refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
    rw [← List.append_assoc, dropLastElements_append_takeLastElements]
  · dsimp only
    rw [List.append_assoc]
    refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
    rw [dropLastElements_append_takeLastElements]
  · exact List.Perm.refl _

/-- The left output of `rebalanceSplit Fl Fr` always has length `⌊n/2⌋` (`main.tex:273`). -/
theorem rebalanceSplit_left_length {α : Type*} (Fl Fr : List α) :
    (rebalanceSplit Fl Fr).1.length = (Fl.length + Fr.length) / 2 := by
  dsimp only [rebalanceSplit]
  split_ifs with h1 h2
  · dsimp only
    rw [length_dropLastElements]
    omega
  · dsimp only
    rw [List.length_append, length_takeLastElements (by omega)]
    omega
  · dsimp only
    omega

/-- The right output of `rebalanceSplit Fl Fr` always has length `⌈n/2⌉` (`main.tex:273`). -/
theorem rebalanceSplit_right_length {α : Type*} (Fl Fr : List α) :
    (rebalanceSplit Fl Fr).2.length = (Fl.length + Fr.length + 1) / 2 := by
  dsimp only [rebalanceSplit]
  split_ifs with h1 h2
  · dsimp only
    rw [List.length_append, length_takeLastElements (by omega)]
    omega
  · dsimp only
    rw [length_dropLastElements]
    omega
  · dsimp only
    omega

/-- Algorithm 4 (`SplitFingerprints`, `alg:SplitFingerprints`, `main.tex:237-256`):
selects the bit coordinate `j` minimizing `| |ℱ| - 2k_j |`, partitions `F` by bit `j`,
and rebalances the two halves to exact sizes `⌊n/2⌋` and `⌈n/2⌉`. (When `fl = 0`, where no
bit coordinate exists, it directly splits `F` into lengths `⌊n/2⌋` and `⌈n/2⌉`.) -/
@[expose]
def splitFingerprints {fl : ℕ} (F : List (Fingerprint fl)) :
    List (Fingerprint fl) × List (Fingerprint fl) :=
  if hfl : 0 < fl then
    let j := bestSplitBit hfl F
    let p := naiveSplitByBit F j
    rebalanceSplit p.1 p.2
  else
    (F.take (F.length / 2), F.drop (F.length / 2))

/-- For positive fingerprint length `fl > 0`, `splitFingerprints` executes the bit selection,
naive bit partition, and rebalancing step of Algorithm 4 (`main.tex:243-253`). -/
theorem splitFingerprints_eq_rebalance {fl : ℕ} (hfl : 0 < fl) (F : List (Fingerprint fl)) :
    splitFingerprints F =
      rebalanceSplit (naiveSplitByBit F (bestSplitBit hfl F)).1
        (naiveSplitByBit F (bestSplitBit hfl F)).2 := by
  simp [splitFingerprints, hfl]

/-- Algorithm 4 conserves every fingerprint with exact multiplicity: `F_l ++ F_r ~ F`. -/
theorem splitFingerprints_perm {fl : ℕ} (F : List (Fingerprint fl)) :
    ((splitFingerprints F).1 ++ (splitFingerprints F).2).Perm F := by
  by_cases hfl : 0 < fl
  · rw [splitFingerprints_eq_rebalance hfl]
    exact (rebalanceSplit_perm _ _).trans (naiveSplitByBit_perm F (bestSplitBit hfl F))
  · simp only [splitFingerprints, hfl, ↓reduceDIte, List.take_append_drop]
    exact List.Perm.refl F

/-- Set-level partition conservation (`F_l ∪ F_r = F`, `main.tex:230`). -/
theorem splitFingerprints_toFinset_union {fl : ℕ} (F : List (Fingerprint fl)) :
    (splitFingerprints F).1.toFinset ∪ (splitFingerprints F).2.toFinset = F.toFinset := by
  ext f
  simp only [Finset.mem_union, List.mem_toFinset, ← List.mem_append]
  exact (splitFingerprints_perm F).mem_iff

/-- When `F` has no duplicates, `(splitFingerprints F).1 ++ (splitFingerprints F).2` is
also duplicate-free. -/
theorem splitFingerprints_nodup_append {fl : ℕ} {F : List (Fingerprint fl)} (hF : F.Nodup) :
    ((splitFingerprints F).1 ++ (splitFingerprints F).2).Nodup :=
  (splitFingerprints_perm F).nodup_iff.mpr hF

/-- Disjointness of the split (`F_l ⊔ F_r = F`, `main.tex:230`) when `F` has no duplicates. -/
theorem splitFingerprints_disjoint_of_nodup {fl : ℕ} {F : List (Fingerprint fl)} (hF : F.Nodup) :
    Disjoint (splitFingerprints F).1.toFinset (splitFingerprints F).2.toFinset := by
  have hnd := List.nodup_append.mp (splitFingerprints_nodup_append hF)
  rw [Finset.disjoint_left]
  intro f hf1 hf2
  exact hnd.2.2 f (List.mem_toFinset.mp hf1) f (List.mem_toFinset.mp hf2) rfl

/-- Exact left partition size `|F_l| = ⌊|F|/2⌋` (`main.tex:273`). -/
theorem splitFingerprints_left_length {fl : ℕ} (F : List (Fingerprint fl)) :
    (splitFingerprints F).1.length = F.length / 2 := by
  by_cases hfl : 0 < fl
  · rw [splitFingerprints_eq_rebalance hfl, rebalanceSplit_left_length,
      naiveSplitByBit_fst_length, naiveSplitByBit_snd_length, countZeros_add_countOnes]
  · simp only [splitFingerprints, hfl, ↓reduceDIte, List.length_take]
    omega

/-- Exact right partition size `|F_r| = ⌈|F|/2⌉` (`main.tex:273`). -/
theorem splitFingerprints_right_length {fl : ℕ} (F : List (Fingerprint fl)) :
    (splitFingerprints F).2.length = (F.length + 1) / 2 := by
  by_cases hfl : 0 < fl
  · rw [splitFingerprints_eq_rebalance hfl, rebalanceSplit_right_length,
      naiveSplitByBit_fst_length, naiveSplitByBit_snd_length, countZeros_add_countOnes]
  · simp only [splitFingerprints, hfl, ↓reduceDIte, List.length_drop]
    omega

/-- Sum of partition sizes equals `|F|`. -/
theorem splitFingerprints_length_add {fl : ℕ} (F : List (Fingerprint fl)) :
    (splitFingerprints F).1.length + (splitFingerprints F).2.length = F.length := by
  rw [splitFingerprints_left_length, splitFingerprints_right_length]
  omega

/-- Balance invariant: `|F_l| ≤ |F_r| ≤ |F_l| + 1`. -/
theorem splitFingerprints_balanced {fl : ℕ} (F : List (Fingerprint fl)) :
    (splitFingerprints F).1.length ≤ (splitFingerprints F).2.length ∧
      (splitFingerprints F).2.length ≤ (splitFingerprints F).1.length + 1 := by
  rw [splitFingerprints_left_length, splitFingerprints_right_length]
  omega

/-- When `n_0 ≥ ⌊n/2⌋` at the optimal bit `j` (which includes the `n_0 > n_1` case in
`main.tex:273-274`), every fingerprint placed in the left partition has bit `j` equal to `0`. -/
theorem splitFingerprints_left_bit_false_of_ge {fl : ℕ} (hfl : 0 < fl)
    {F : List (Fingerprint fl)} (hge : F.length / 2 ≤ countZeros F (bestSplitBit hfl F))
    {f : Fingerprint fl} (hf : f ∈ (splitFingerprints F).1) :
    f (bestSplitBit hfl F) = false := by
  rw [splitFingerprints_eq_rebalance hfl] at hf
  have hsum := countZeros_add_countOnes F (bestSplitBit hfl F)
  dsimp only [rebalanceSplit] at hf
  rw [naiveSplitByBit_fst_length, naiveSplitByBit_snd_length, hsum] at hf
  split_ifs at hf with h1 h2
  · exact naiveSplitByBit_left_bit_false (mem_of_mem_dropLastElements hf)
  · omega
  · exact naiveSplitByBit_left_bit_false hf

/-- When `n_0 ≥ ⌊n/2⌋` at the optimal bit `j`, every fingerprint in `F` with bit `j = 1`
remains in the right partition (`main.tex:273-274`). -/
theorem splitFingerprints_ones_in_right_of_ge {fl : ℕ} (hfl : 0 < fl)
    {F : List (Fingerprint fl)} (hge : F.length / 2 ≤ countZeros F (bestSplitBit hfl F))
    {f : Fingerprint fl} (hf : f ∈ F) (hbit : f (bestSplitBit hfl F) = true) :
    f ∈ (splitFingerprints F).2 := by
  set j := bestSplitBit hfl F
  have hmem : f ∈ (splitFingerprints F).1 ++ (splitFingerprints F).2 :=
    (splitFingerprints_perm F).mem_iff.mpr hf
  rcases List.mem_append.mp hmem with h1 | h2
  · have hfalse := splitFingerprints_left_bit_false_of_ge hfl hge h1
    rw [hbit] at hfalse
    exact absurd hfalse (by decide)
  · exact h2

/-- Left-subtree pruning under Algorithm 4: whenever `n_0 ≥ ⌊n/2⌋` at `j = bestSplitBit hfl F`,
the left partition's centroid has bit `j = 0`, so every query `q` with `q j = 1` satisfies
`q ≰ listCentroid (splitFingerprints F).1` (`main.tex:262-264, 273-274`). -/
theorem splitFingerprints_prunes_left_of_ge {fl : ℕ} (hfl : 0 < fl)
    {F : List (Fingerprint fl)} (hge : F.length / 2 ≤ countZeros F (bestSplitBit hfl F))
    {q : Fingerprint fl} (hq : q (bestSplitBit hfl F) = true) :
    ¬ q ≤ listCentroid (splitFingerprints F).1 := by
  refine fingerprint_not_le_iff.mpr ⟨bestSplitBit hfl F, hq, ?_⟩
  exact listCentroid_apply_eq_false_iff.mpr fun _ hf ↦
    splitFingerprints_left_bit_false_of_ge hfl hge hf

/-- When `n_0 ≤ ⌊n/2⌋` at the optimal bit `j` (which covers the `n_0 < n_1` case in
`main.tex:271-273`), every fingerprint in the right partition has bit `j` equal to `1`. -/
theorem splitFingerprints_right_bit_true_of_le {fl : ℕ} (hfl : 0 < fl)
    {F : List (Fingerprint fl)} (hle : countZeros F (bestSplitBit hfl F) ≤ F.length / 2)
    {f : Fingerprint fl} (hf : f ∈ (splitFingerprints F).2) :
    f (bestSplitBit hfl F) = true := by
  rw [splitFingerprints_eq_rebalance hfl] at hf
  have hsum := countZeros_add_countOnes F (bestSplitBit hfl F)
  dsimp only [rebalanceSplit] at hf
  rw [naiveSplitByBit_fst_length, naiveSplitByBit_snd_length, hsum] at hf
  split_ifs at hf with h1 h2
  · omega
  · exact naiveSplitByBit_right_bit_true (mem_of_mem_dropLastElements hf)
  · exact naiveSplitByBit_right_bit_true hf

/-- When `n_0 ≤ ⌊n/2⌋` at the optimal bit `j` (`n_0 < n_1` in `main.tex:271-273`), all
fingerprints with bit `j = 0` are assigned to the left partition. -/
theorem splitFingerprints_zeros_in_left_of_le {fl : ℕ} (hfl : 0 < fl)
    {F : List (Fingerprint fl)} (hle : countZeros F (bestSplitBit hfl F) ≤ F.length / 2)
    {f : Fingerprint fl} (hf : f ∈ F) (hbit : f (bestSplitBit hfl F) = false) :
    f ∈ (splitFingerprints F).1 := by
  set j := bestSplitBit hfl F
  have hmem : f ∈ (splitFingerprints F).1 ++ (splitFingerprints F).2 :=
    (splitFingerprints_perm F).mem_iff.mpr hf
  rcases List.mem_append.mp hmem with h1 | h2
  · exact h1
  · have htrue := splitFingerprints_right_bit_true_of_le hfl hle h2
    rw [hbit] at htrue
    exact absurd htrue (by decide)

/-- When the optimal bit already achieves an exact `⌊n/2⌋` / `⌈n/2⌉` split, Algorithm 4
performs no rebalancing moves and agrees with `naiveSplitByBit`. -/
theorem splitFingerprints_eq_naive_of_exact {fl : ℕ} (hfl : 0 < fl)
    {F : List (Fingerprint fl)} (hex : countZeros F (bestSplitBit hfl F) = F.length / 2) :
    splitFingerprints F = naiveSplitByBit F (bestSplitBit hfl F) := by
  have hsum := countZeros_add_countOnes F (bestSplitBit hfl F)
  rw [splitFingerprints_eq_rebalance hfl]
  dsimp only [rebalanceSplit]
  rw [naiveSplitByBit_fst_length, naiveSplitByBit_snd_length, hsum]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

end Papers.arxiv_2310_02022
