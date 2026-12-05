module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Fernando Afra Brito, Marcelo Keese
   Albertini, Bruno Augusto Nassif Travençolo, Gonzalo Navarro, "Dynamic Compact Data Structure
   for Temporal Reachability with Unsorted Contact Insertions", arXiv:2308.11734,
   https://arxiv.org/abs/2308.11734. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11734.Join

/-!
# Split and Range-Unsetting on Sparse Dynamic B+-Tree Bit-Vectors

This module formalizes the remainder of Section 3.3 (`ssec:new-bv-operations`) of Brito et al.
(`arXiv:2308.11734`):
- **Algorithm 5 (`alg:split`, `main.tex:683-695`)**: `splitAtJthOneM` and **Lemma 2**
  (`main.tex:710-716`, `O(log τ)` worst-case time via telescoping of join height differences).
- **`unset_one_range` and Lemma 3 (`lemma:unsetrangecost`, `main.tex:720-729`)**: including the
  public compiling counterexample `unsetOneRange_literal_counterexample` showing that the literal
  second-split index `j₂ - j₁` at `main.tex:617` is off by one (leaving all `1`-bits unchanged when
  `j₂ = j₁ + 1`), together with the repaired `unsetOneRangeM` (passing `j₂ - j₁ + 2` when
  `j₂ < t.oneCount` and omitting the second split when `j₂ = t.oneCount`), its exactness proof
  against `bvUnsetOneRange`, and its `O(log τ)` time bound.

## Main definitions

- `SparseBVTree.partitionLeafM`, `SparseBVTree.partitionNodeM`, `SparseBVTree.splitAtJthOneM`:
  Algorithm 5 (`alg:split`).
- `SparseBVTree.unsetOneRangeLiteralM`: literal transcription of `main.tex:616-620` (for the
  counterexample witness).
- `SparseBVTree.unsetOneRangeM`: repaired `unset_one_range(B, j₁, j₂)`.

## Main results

- `SparseBVTree.splitAtJthOneM_spec`, `SparseBVTree.splitAtJthOneM_time_le`: correctness and
  **Lemma 2** (`main.tex:710-716`).
- `SparseBVTree.unsetOneRange_literal_counterexample`: refutation of the literal `j₂ - j₁` call.
- `SparseBVTree.unsetOneRangeM_spec`, `SparseBVTree.unsetOneRangeM_time_le`: correctness and
  **Lemma 3** (`lemma:unsetrangecost`, `main.tex:720-729`).
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

namespace SparseBVTree

/-! ### Algorithm 5 (`alg:split`): `splitAtJthOneM` and Lemma 2 -/

/-- Partition a sparse leaf `(len, ones)` immediately before its `j`-th `1`-bit
(`1 ≤ j ≤ ones.length`) into `(B[1 .. select₁(B, j) - 1], B[select₁(B, j) .. len])`. -/
@[expose] def partitionLeafM (len : ℕ) (ones : List ℕ) (j : ℕ) :
    TimeM ℕ (SparseBVTree × SparseBVTree) :=
  let p := ones.getD (j - 1) 0
  let cut := p - 1
  let leftOnes := ones.take (j - 1)
  let rightOnes := (ones.drop (j - 1)).map (· - cut)
  ⟨(leaf cut leftOnes, leaf (len - cut) rightOnes), ones.length + 1⟩

private theorem map_sub_add_cancel {xs : List ℕ} {c : ℕ} (h : ∀ x ∈ xs, c ≤ x) :
    (xs.map (· - c)).map (· + c) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x List.mem_cons_self
    simp only [List.map_cons]
    congr 1
    · omega
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem partitionLeafM_spec {m l len j : ℕ} {ones : List ℕ}
    (hv : LeafValid l len ones) (hj1 : 1 ≤ j) (hj2 : j ≤ ones.length) :
    RootValid m l (partitionLeafM len ones j).ret.1 ∧
    RootValid m l (partitionLeafM len ones j).ret.2 ∧
    (partitionLeafM len ones j).ret.1.height = 1 ∧
    (partitionLeafM len ones j).ret.2.height = 1 ∧
    (partitionLeafM len ones j).ret.1.toBits =
      (leaf len ones).toBits.take (bvSelect1 (leaf len ones).toBits j - 1) ∧
    (partitionLeafM len ones j).ret.2.toBits =
      (leaf len ones).toBits.drop (bvSelect1 (leaf len ones).toBits j - 1) ∧
    (partitionLeafM len ones j).ret.1.bitLen = bvSelect1 (leaf len ones).toBits j - 1 ∧
    (partitionLeafM len ones j).ret.1.oneCount = j - 1 ∧
    (partitionLeafM len ones j).ret.2.oneCount = ones.length - (j - 1) := by
  dsimp only [partitionLeafM]
  have hp_eq : ones.getD (j - 1) 0 = ones[j - 1]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j - 1 < ones.length)]
  have hsel : bvSelect1 (leaf len ones).toBits j = ones[j - 1]'(by omega) :=
    bvSelect1_sparseLeafToBits hv hj1 hj2
  set p := ones.getD (j - 1) 0
  set cut := p - 1
  have hp_mem : p ∈ ones := by rw [hp_eq]; exact List.getElem_mem _
  have hp_b := hv.2.1 p hp_mem
  have hleft_pw : (ones.take (j - 1)).Pairwise (· < ·) := hv.1.take
  have hleft_b : ∀ q ∈ ones.take (j - 1), 1 ≤ q ∧ q ≤ cut := by
    intro q hq
    rw [List.mem_iff_getElem] at hq
    rcases hq with ⟨k, hk, rfl⟩
    simp only [List.length_take] at hk
    rw [List.getElem_take]
    have h1 := (hv.2.1 _ (List.getElem_mem (by omega : k < ones.length))).1
    have hlt := List.pairwise_iff_getElem.mp hv.1 k (j - 1) (by omega) (by omega) (by omega)
    omega
  have hdrop_ge : ∀ q ∈ ones.drop (j - 1), p ≤ q := by
    intro q hq
    rw [List.mem_iff_getElem] at hq
    rcases hq with ⟨k, hk, rfl⟩
    simp only [List.length_drop] at hk
    rw [List.getElem_drop, hp_eq]
    rcases eq_or_ne k 0 with rfl | hne
    · simp
    · exact (List.pairwise_iff_getElem.mp hv.1 (j - 1) (j - 1 + k) (by omega) (by omega)
        (by omega)).le
  have hright_pw : ((ones.drop (j - 1)).map (· - cut)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hv.1.drop
    intro a b ha hb' hab
    have := hdrop_ge a ha; have := hdrop_ge b hb'; omega
  have hright_b : ∀ q ∈ (ones.drop (j - 1)).map (· - cut), 1 ≤ q ∧ q ≤ len - cut := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨x, hx, rfl⟩
    have hx_ge := hdrop_ge x hx
    have hx_b := hv.2.1 x (List.mem_of_mem_drop hx)
    omega
  have hcat : sparseLeafToBits cut (ones.take (j - 1)) ++
      sparseLeafToBits (len - cut) ((ones.drop (j - 1)).map (· - cut)) =
      sparseLeafToBits len ones := by
    rw [sparseLeafToBits_append hleft_b hright_b]
    have hlen : cut + (len - cut) = len := by omega
    rw [hlen, map_sub_add_cancel (fun x hx => by have := hdrop_ge x hx; omega),
      List.take_append_drop]
  have htake : sparseLeafToBits cut (ones.take (j - 1)) =
      (sparseLeafToBits len ones).take cut := by
    rw [← hcat, List.take_append_of_le_length (by rw [sparseLeafToBits_length]),
      List.take_of_length_le (l := sparseLeafToBits cut (ones.take (j - 1)))
        (by rw [sparseLeafToBits_length])]
  have hdrop : sparseLeafToBits (len - cut) ((ones.drop (j - 1)).map (· - cut)) =
      (sparseLeafToBits len ones).drop cut := by
    rw [← hcat, List.drop_append_of_le_length (by rw [sparseLeafToBits_length])]
    simp [sparseLeafToBits_length]
  have hcut_eq : cut = bvSelect1 (leaf len ones).toBits j - 1 := by omega
  refine ⟨⟨hleft_pw, hleft_b, by simp; have := hv.2.2; omega⟩,
    ⟨hright_pw, hright_b, by simp; have := hv.2.2; omega⟩,
    rfl, rfl, by rw [← hcut_eq]; exact htake, by rw [← hcut_eq]; exact hdrop,
    by simp [hcut_eq], by simp; omega, by simp⟩

/-- Partition an internal node's entry list around the child containing the `j`-th `1`-bit
(`partitionNode`, Algorithm 5, `main.tex:691,700-703`). -/
@[expose] def partitionNodeM : List Entry → ℕ → TimeM ℕ (List Entry × Entry × List Entry × ℕ)
  | [], _ => ⟨([], (⟨0, 0⟩, leaf 0 []), [], 0), 1⟩
  | [e], _ => ⟨([], e, [], 0), 1⟩
  | e :: e₂ :: rest, j => do
    TimeM.tick 1
    if j ≤ e.1.ones then
      pure ([], e, e₂ :: rest, 0)
    else
      let (l, c, r, pref) ← partitionNodeM (e₂ :: rest) (j - e.1.ones)
      pure (e :: l, c, r, e.1.ones + pref)

private theorem partitionNodeM_child_mem :
    ∀ (e : Entry) (rest : List Entry) (j : ℕ),
      (partitionNodeM (e :: rest) j).ret.2.1 ∈ e :: rest
  | e, [], _ => by simp [partitionNodeM]
  | e, e₂ :: rest, j => by
    unfold partitionNodeM
    simp only [TimeM.ret_bind]
    by_cases hle : j ≤ e.1.ones
    · simp [hle]
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      exact List.mem_cons_of_mem e (partitionNodeM_child_mem e₂ rest (j - e.1.ones))

theorem partitionNodeM_spec {m l : ℕ} (es : List Entry) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ (es.map (·.1.ones)).sum)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) :
    es = (partitionNodeM es j).ret.1 ++ [(partitionNodeM es j).ret.2.1] ++
      (partitionNodeM es j).ret.2.2.1 ∧
    (partitionNodeM es j).ret.2.2.2 = ((partitionNodeM es j).ret.1.map (·.1.ones)).sum ∧
    (partitionNodeM es j).ret.2.2.2 < j ∧
    j ≤ (partitionNodeM es j).ret.2.2.2 + (partitionNodeM es j).ret.2.1.1.ones ∧
    (partitionNodeM es j).time ≤ es.length + 1 := by
  induction es generalizing j with
  | nil => simp at hj2; omega
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hj2
      simp only [partitionNodeM, List.length_cons, List.length_nil]
      exact ⟨rfl, rfl, by omega, by omega, by omega⟩
    | cons e₂ tl =>
      unfold partitionNodeM
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      by_cases hle : j ≤ e.1.ones
      · simp only [hle, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        refine ⟨rfl, rfl, by omega, by omega, by omega⟩
      · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_pure]
        rw [List.map_cons, List.sum_cons] at hj2
        have hsub := ih (j := j - e.1.ones) (by omega) (by omega)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        rcases hres : (partitionNodeM (e₂ :: tl) (j - e.1.ones)).ret with ⟨l', c', r', p'⟩
        rw [hres] at hsub
        dsimp only at hsub ⊢
        rcases hsub with ⟨heq, hpref, hlt, hle', htime⟩
        rw [List.length_cons] at htime
        refine ⟨by simpa [List.cons_append] using congrArg (e :: ·) heq,
          by simp [hpref], by omega, by omega, by omega⟩

/-- Join a list of sibling entries on the left with a split result `acc`, unwrapping `0`- or
`1`-entry lists so the input to `joinM` is always `RootValid`. -/
@[expose] def joinEntriesLeftM (m l : ℕ) : List Entry → SparseBVTree → TimeM ℕ SparseBVTree
  | [], acc => pure acc
  | [e], acc => joinM m l e.2 acc
  | e₁ :: e₂ :: rest, acc => joinM m l (node (e₁ :: e₂ :: rest)) acc

/-- Symmetric right-side join for Algorithm 5. -/
@[expose] def joinEntriesRightM (m l : ℕ) (acc : SparseBVTree) :
    List Entry → TimeM ℕ SparseBVTree
  | [] => pure acc
  | [e] => joinM m l acc e.2
  | e₁ :: e₂ :: rest => joinM m l acc (node (e₁ :: e₂ :: rest))

/-- Algorithm 5 (`alg:split`, `main.tex:683-695`): split `t` immediately before its `j`-th `1`-bit
into two balanced trees representing `B[1 .. select₁(B, j) - 1]` and `B[select₁(B, j) .. len]`. -/
@[expose] def splitAtJthOneM (m l : ℕ) : SparseBVTree → ℕ → TimeM ℕ (SparseBVTree × SparseBVTree)
  | leaf len ones, j => partitionLeafM len ones j
  | node [], _ => ⟨(leaf 0 [], leaf 0 []), 1⟩
  | node (e :: rest), j => do
    let part := partitionNodeM (e :: rest) j
    TimeM.tick part.time
    let (n₁', n₂') ← splitAtJthOneM m l part.ret.2.1.2 (j - part.ret.2.2.2)
    let n₁ ← joinEntriesLeftM m l part.ret.1 n₁'
    let n₂ ← joinEntriesRightM m l n₂' part.ret.2.2.1
    pure (n₁, n₂)
termination_by t => t
decreasing_by
  have hmem : (partitionNodeM (e :: rest) j).ret.2.1 ∈ e :: rest :=
    partitionNodeM_child_mem e rest j
  exact sizeOf_child_lt hmem

/-- Helper lemma summarizing `joinEntriesLeftM` inside `splitAtJthOneM`. -/
private theorem joinEntriesLeftM_spec {m l h0 : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    (es : List Entry) (acc : SparseBVTree)
    (hlen : es.length < m)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount ∧
      e.2.height = h0)
    (hacc : RootValid m l acc) (hacc_h : acc.height ≤ h0) :
    RootValid m l (joinEntriesLeftM m l es acc).ret ∧
    (joinEntriesLeftM m l es acc).ret.height ≤ h0 + 1 ∧
    (joinEntriesLeftM m l es acc).ret.toBits = toBits.toBitsList es ++ acc.toBits ∧
    (joinEntriesLeftM m l es acc).time + (5 * m + 4 * l + 4) * (acc.height - 1) ≤
      (5 * m + 4 * l + 4) * ((joinEntriesLeftM m l es acc).ret.height - 1) +
        (5 * m + 4 * l + 4) := by
  cases es with
  | nil =>
    simp only [joinEntriesLeftM, TimeM.ret_pure, TimeM.time_pure, toBitsList_nil, List.nil_append,
      Nat.zero_add]
    exact ⟨hacc, by omega, trivial, Nat.le_add_right _ _⟩
  | cons e rest =>
    cases rest with
    | nil =>
      simp only [joinEntriesLeftM]
      have he := hall e List.mem_cons_self
      have hj := joinM_rootValid hm hl (he.1.rootValid hm) hacc
      have ht := joinM_time_le hm hl (he.1.rootValid hm) hacc
      have hmax : max e.2.height acc.height = e.2.height := Nat.max_eq_left (by omega)
      rw [hmax] at hj
      have hpos := height_pos acc
      have hdiff : (e.2.height - acc.height) + (acc.height - e.2.height) + 1 =
          (e.2.height - acc.height) + 1 := by omega
      rw [hdiff] at ht
      have hmul_le : (5 * m + 4 * l + 4) * ((e.2.height - acc.height) + 1) +
          (5 * m + 4 * l + 4) * (acc.height - 1) ≤
          (5 * m + 4 * l + 4) * ((joinM m l e.2 acc).ret.height - 1) + (5 * m + 4 * l + 4) := by
        have : (e.2.height - acc.height) + 1 + (acc.height - 1) ≤
            ((joinM m l e.2 acc).ret.height - 1) + 1 := by omega
        calc (5 * m + 4 * l + 4) * ((e.2.height - acc.height) + 1) +
              (5 * m + 4 * l + 4) * (acc.height - 1)
            = (5 * m + 4 * l + 4) * ((e.2.height - acc.height) + 1 + (acc.height - 1)) :=
              (Nat.mul_add _ _ _).symm
          _ ≤ (5 * m + 4 * l + 4) * (((joinM m l e.2 acc).ret.height - 1) + 1) :=
              Nat.mul_le_mul_left _ this
          _ = (5 * m + 4 * l + 4) * ((joinM m l e.2 acc).ret.height - 1) + (5 * m + 4 * l + 4) := by
              rw [Nat.mul_add, Nat.mul_one]
      refine ⟨hj.1, by omega, by simpa [toBitsList_cons, toBitsList_nil] using hj.2.2.2, by omega⟩
    | cons e₂ tl =>
      simp only [joinEntriesLeftM]
      have hnd_rv : RootValid m l (node (e :: e₂ :: tl)) :=
        ⟨by simp, by omega,
          fun x hx => ⟨(hall x hx).1, (hall x hx).2.1, (hall x hx).2.2.1⟩,
          fun a ha b hb => (hall a ha).2.2.2.trans (hall b hb).2.2.2.symm⟩
      have hnd_h : (node (e :: e₂ :: tl)).height = h0 + 1 :=
        height_node_of_const (List.cons_ne_nil _ _) (fun x hx => (hall x hx).2.2.2)
      have hj := joinM_rootValid hm hl hnd_rv hacc
      have hng := joinM_left_noGrow hm hl hnd_rv hlen hacc (by rw [hnd_h]; omega)
      have ht := joinM_time_le hm hl hnd_rv hacc
      have hpos := height_pos acc
      have hdiff : ((node (e :: e₂ :: tl)).height - acc.height) +
          (acc.height - (node (e :: e₂ :: tl)).height) + 1 =
          ((node (e :: e₂ :: tl)).height - acc.height) + 1 := by omega
      rw [hdiff] at ht
      have hmul_le : (5 * m + 4 * l + 4) * (((node (e :: e₂ :: tl)).height - acc.height) + 1) +
          (5 * m + 4 * l + 4) * (acc.height - 1) =
          (5 * m + 4 * l + 4) * ((joinM m l (node (e :: e₂ :: tl)) acc).ret.height - 1) +
            (5 * m + 4 * l + 4) := by
        rw [hng]
        have : ((node (e :: e₂ :: tl)).height - acc.height) + 1 + (acc.height - 1) =
            ((node (e :: e₂ :: tl)).height - 1) + 1 := by omega
        calc (5 * m + 4 * l + 4) * (((node (e :: e₂ :: tl)).height - acc.height) + 1) +
              (5 * m + 4 * l + 4) * (acc.height - 1)
            = (5 * m + 4 * l + 4) * (((node (e :: e₂ :: tl)).height - acc.height) + 1 +
                (acc.height - 1)) := (Nat.mul_add _ _ _).symm
          _ = (5 * m + 4 * l + 4) * (((node (e :: e₂ :: tl)).height - 1) + 1) := by rw [this]
          _ = (5 * m + 4 * l + 4) * ((node (e :: e₂ :: tl)).height - 1) +
                (5 * m + 4 * l + 4) := by rw [Nat.mul_add, Nat.mul_one]
      refine ⟨hj.1, by rw [hng, hnd_h], hj.2.2.2, by omega⟩

/-- Symmetric helper lemma summarizing `joinEntriesRightM` inside `splitAtJthOneM`. -/
private theorem joinEntriesRightM_spec {m l h0 : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    (acc : SparseBVTree) (es : List Entry)
    (hlen : es.length < m)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount ∧
      e.2.height = h0)
    (hacc : RootValid m l acc) (hacc_h : acc.height ≤ h0) :
    RootValid m l (joinEntriesRightM m l acc es).ret ∧
    (joinEntriesRightM m l acc es).ret.height ≤ h0 + 1 ∧
    (joinEntriesRightM m l acc es).ret.toBits = acc.toBits ++ toBits.toBitsList es ∧
    (joinEntriesRightM m l acc es).time + (5 * m + 4 * l + 4) * (acc.height - 1) ≤
      (5 * m + 4 * l + 4) * ((joinEntriesRightM m l acc es).ret.height - 1) +
        (5 * m + 4 * l + 4) := by
  cases es with
  | nil =>
    simp only [joinEntriesRightM, TimeM.ret_pure, TimeM.time_pure, toBitsList_nil, List.append_nil,
      Nat.zero_add]
    exact ⟨hacc, by omega, trivial, Nat.le_add_right _ _⟩
  | cons e rest =>
    cases rest with
    | nil =>
      simp only [joinEntriesRightM]
      have he := hall e List.mem_cons_self
      have hj := joinM_rootValid hm hl hacc (he.1.rootValid hm)
      have ht := joinM_time_le hm hl hacc (he.1.rootValid hm)
      have hmax : max acc.height e.2.height = e.2.height := Nat.max_eq_right (by omega)
      rw [hmax] at hj
      have hpos := height_pos acc
      have hdiff : (acc.height - e.2.height) + (e.2.height - acc.height) + 1 =
          (e.2.height - acc.height) + 1 := by omega
      rw [hdiff] at ht
      have hmul_le : (5 * m + 4 * l + 4) * ((e.2.height - acc.height) + 1) +
          (5 * m + 4 * l + 4) * (acc.height - 1) ≤
          (5 * m + 4 * l + 4) * ((joinM m l acc e.2).ret.height - 1) + (5 * m + 4 * l + 4) := by
        have : (e.2.height - acc.height) + 1 + (acc.height - 1) ≤
            ((joinM m l acc e.2).ret.height - 1) + 1 := by omega
        calc (5 * m + 4 * l + 4) * ((e.2.height - acc.height) + 1) +
              (5 * m + 4 * l + 4) * (acc.height - 1)
            = (5 * m + 4 * l + 4) * ((e.2.height - acc.height) + 1 + (acc.height - 1)) :=
              (Nat.mul_add _ _ _).symm
          _ ≤ (5 * m + 4 * l + 4) * (((joinM m l acc e.2).ret.height - 1) + 1) :=
              Nat.mul_le_mul_left _ this
          _ = (5 * m + 4 * l + 4) * ((joinM m l acc e.2).ret.height - 1) + (5 * m + 4 * l + 4) := by
              rw [Nat.mul_add, Nat.mul_one]
      refine ⟨hj.1, by omega, by simpa [toBitsList_cons, toBitsList_nil] using hj.2.2.2, by omega⟩
    | cons e₂ tl =>
      simp only [joinEntriesRightM]
      have hnd_rv : RootValid m l (node (e :: e₂ :: tl)) :=
        ⟨by simp, by omega,
          fun x hx => ⟨(hall x hx).1, (hall x hx).2.1, (hall x hx).2.2.1⟩,
          fun a ha b hb => (hall a ha).2.2.2.trans (hall b hb).2.2.2.symm⟩
      have hnd_h : (node (e :: e₂ :: tl)).height = h0 + 1 :=
        height_node_of_const (List.cons_ne_nil _ _) (fun x hx => (hall x hx).2.2.2)
      have hj := joinM_rootValid hm hl hacc hnd_rv
      have hng := joinM_right_noGrow hm hl hacc hnd_rv hlen (by rw [hnd_h]; omega)
      have ht := joinM_time_le hm hl hacc hnd_rv
      have hpos := height_pos acc
      have hdiff : (acc.height - (node (e :: e₂ :: tl)).height) +
          ((node (e :: e₂ :: tl)).height - acc.height) + 1 =
          ((node (e :: e₂ :: tl)).height - acc.height) + 1 := by omega
      rw [hdiff] at ht
      have hmul_le : (5 * m + 4 * l + 4) * (((node (e :: e₂ :: tl)).height - acc.height) + 1) +
          (5 * m + 4 * l + 4) * (acc.height - 1) =
          (5 * m + 4 * l + 4) * ((joinM m l acc (node (e :: e₂ :: tl))).ret.height - 1) +
            (5 * m + 4 * l + 4) := by
        rw [hng]
        have : ((node (e :: e₂ :: tl)).height - acc.height) + 1 + (acc.height - 1) =
            ((node (e :: e₂ :: tl)).height - 1) + 1 := by omega
        calc (5 * m + 4 * l + 4) * (((node (e :: e₂ :: tl)).height - acc.height) + 1) +
              (5 * m + 4 * l + 4) * (acc.height - 1)
            = (5 * m + 4 * l + 4) * (((node (e :: e₂ :: tl)).height - acc.height) + 1 +
                (acc.height - 1)) := (Nat.mul_add _ _ _).symm
          _ = (5 * m + 4 * l + 4) * (((node (e :: e₂ :: tl)).height - 1) + 1) := by rw [this]
          _ = (5 * m + 4 * l + 4) * ((node (e :: e₂ :: tl)).height - 1) +
                (5 * m + 4 * l + 4) := by rw [Nat.mul_add, Nat.mul_one]
      refine ⟨hj.1, by rw [hng, hnd_h], hj.2.2.2, by omega⟩

private theorem bvOneCount_toBitsList_eq_sum {m l : ℕ} (es : List Entry)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.ones = e.2.oneCount) :
    bvOneCount (toBits.toBitsList es) = (es.map (·.1.ones)).sum := by
  induction es with
  | nil => rfl
  | cons e tl ih =>
    have he := hall e List.mem_cons_self
    simp only [toBitsList_cons, bvOneCount_append, List.map_cons, List.sum_cons,
      he.1.bvOneCount_toBits, ← he.2]
    rw [ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

/-- Full specification of Algorithm 5 (`alg:split`) together with the telescoping potential bound
proving **Lemma 2** (`main.tex:710-718`). -/
theorem splitAtJthOneM_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : SparseBVTree} (h : RootValid m l t) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ t.oneCount) :
    RootValid m l (splitAtJthOneM m l t j).ret.1 ∧
    RootValid m l (splitAtJthOneM m l t j).ret.2 ∧
    (splitAtJthOneM m l t j).ret.1.height ≤ t.height ∧
    (splitAtJthOneM m l t j).ret.2.height ≤ t.height ∧
    (splitAtJthOneM m l t j).ret.1.toBits = t.toBits.take (bvSelect1 t.toBits j - 1) ∧
    (splitAtJthOneM m l t j).ret.2.toBits = t.toBits.drop (bvSelect1 t.toBits j - 1) ∧
    (splitAtJthOneM m l t j).ret.1.bitLen = bvSelect1 t.toBits j - 1 ∧
    (splitAtJthOneM m l t j).ret.1.oneCount = j - 1 ∧
    (splitAtJthOneM m l t j).ret.2.oneCount = t.oneCount - (j - 1) ∧
    (splitAtJthOneM m l t j).time ≤
      (11 * m + 9 * l + 9) * t.height +
        (5 * m + 4 * l + 4) * ((splitAtJthOneM m l t j).ret.1.height - 1) +
        (5 * m + 4 * l + 4) * ((splitAtJthOneM m l t j).ret.2.height - 1) := by
  cases ht : t with
  | leaf len ones =>
    rw [ht] at h hj2
    have hsp := partitionLeafM_spec (m := m) (l := l) h hj1 hj2
    unfold splitAtJthOneM
    rcases hsp with ⟨h1, h2, hh1, hh2, hb1, hb2, hbl, ho1, ho2⟩
    refine ⟨h1, h2, by rw [hh1, height_leaf], by rw [hh2, height_leaf],
      hb1, hb2, hbl, ho1, ho2, ?_⟩
    simp only [partitionLeafM, height_leaf, Nat.mul_one]
    have := h.2.2; omega
  | node entries =>
    rw [ht] at h hj2
    cases entries with
    | nil => exact absurd rfl h.node_ne_nil
    | cons e₀ rest₀ =>
      set entries := e₀ :: rest₀
      have hpart := partitionNodeM_spec entries hj1 hj2 h.2.2.1
      set leftEs := (partitionNodeM entries j).ret.1
      set childE := (partitionNodeM entries j).ret.2.1
      set rightEs := (partitionNodeM entries j).ret.2.2.1
      set pref := (partitionNodeM entries j).ret.2.2.2
      rcases hpart with ⟨hent_eq, hpref_eq, hpref_lt, hj_le, hpart_time⟩
      have hchild_mem : childE ∈ entries := by rw [hent_eq]; simp
      have hchild := h.2.2.1 childE hchild_mem
      have hht_node : (node entries).height = childE.2.height + 1 :=
        height_node_of_const (List.cons_ne_nil _ _)
          (fun e he => h.2.2.2 e he childE hchild_mem)
      have hrec := splitAtJthOneM_spec hm hl (hchild.1.rootValid hm)
        (j := j - pref) (by omega) (by rw [← hchild.2.2]; omega)
      set n₁' := (splitAtJthOneM m l childE.2 (j - pref)).ret.1
      set n₂' := (splitAtJthOneM m l childE.2 (j - pref)).ret.2
      rcases hrec with ⟨hn₁'_rv, hn₂'_rv, hn₁'_h, hn₂'_h, hn₁'_b, hn₂'_b, hn₁'_bl,
        hn₁'_o, hn₂'_o, hrec_t⟩
      have hleft_len : leftEs.length < m := by
        have := congrArg List.length hent_eq; simp at this; have := h.2.1; omega
      have hright_len : rightEs.length < m := by
        have := congrArg List.length hent_eq; simp at this; have := h.2.1; omega
      have hleft_all : ∀ e ∈ leftEs, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧
          e.1.ones = e.2.oneCount ∧ e.2.height = childE.2.height := fun e he => by
        have hm' : e ∈ entries := by rw [hent_eq]; simp [he]
        exact ⟨(h.2.2.1 e hm').1, (h.2.2.1 e hm').2.1, (h.2.2.1 e hm').2.2,
          h.2.2.2 e hm' childE hchild_mem⟩
      have hright_all : ∀ e ∈ rightEs, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧
          e.1.ones = e.2.oneCount ∧ e.2.height = childE.2.height := fun e he => by
        have hm' : e ∈ entries := by rw [hent_eq]; simp [he]
        exact ⟨(h.2.2.1 e hm').1, (h.2.2.1 e hm').2.1, (h.2.2.1 e hm').2.2,
          h.2.2.2 e hm' childE hchild_mem⟩
      have hjL := joinEntriesLeftM_spec hm hl leftEs n₁' hleft_len hleft_all hn₁'_rv hn₁'_h
      have hjR := joinEntriesRightM_spec hm hl n₂' rightEs hright_len hright_all hn₂'_rv hn₂'_h
      have hleft_ones : bvOneCount (toBits.toBitsList leftEs) = pref := by
        rw [hpref_eq]
        exact bvOneCount_toBitsList_eq_sum leftEs
          (fun x hx => ⟨(hleft_all x hx).1, (hleft_all x hx).2.2.1⟩)
      have hbits_split : (node entries).toBits =
          toBits.toBitsList leftEs ++ childE.2.toBits ++ toBits.toBitsList rightEs := by
        conv_lhs => rw [show entries = leftEs ++ [childE] ++ rightEs from hent_eq]
        simp [toBits_node, toBitsList_append, toBitsList_cons]
      have hchild_ones : bvOneCount childE.2.toBits = childE.1.ones := by
        rw [hchild.1.bvOneCount_toBits, ← hchild.2.2]
      have hsel_eq : bvSelect1 (node entries).toBits j =
          (toBits.toBitsList leftEs).length + bvSelect1 childE.2.toBits (j - pref) := by
        rw [hbits_split, List.append_assoc,
          bvSelect1_append_right (by omega)
            (by rw [bvOneCount_append]; omega),
          hleft_ones, bvSelect1_append_left (by omega) (by omega)]
      have hsel_child_pos : 1 ≤ bvSelect1 childE.2.toBits (j - pref) :=
        (bvSelect1_bounds (by omega) (by omega)).1
      have hsel_child_le : bvSelect1 childE.2.toBits (j - pref) ≤ childE.2.toBits.length :=
        (bvSelect1_bounds (by omega) (by omega)).2
      have hsub_cut : bvSelect1 (node entries).toBits j - 1 =
          (toBits.toBitsList leftEs).length + (bvSelect1 childE.2.toBits (j - pref) - 1) := by
        omega
      unfold splitAtJthOneM
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      change RootValid m l (joinEntriesLeftM m l leftEs n₁').ret ∧
        RootValid m l (joinEntriesRightM m l n₂' rightEs).ret ∧
        (joinEntriesLeftM m l leftEs n₁').ret.height ≤ (node entries).height ∧
        (joinEntriesRightM m l n₂' rightEs).ret.height ≤ (node entries).height ∧
        (joinEntriesLeftM m l leftEs n₁').ret.toBits =
          (node entries).toBits.take (bvSelect1 (node entries).toBits j - 1) ∧
        (joinEntriesRightM m l n₂' rightEs).ret.toBits =
          (node entries).toBits.drop (bvSelect1 (node entries).toBits j - 1) ∧
        (joinEntriesLeftM m l leftEs n₁').ret.bitLen = bvSelect1 (node entries).toBits j - 1 ∧
        (joinEntriesLeftM m l leftEs n₁').ret.oneCount = j - 1 ∧
        (joinEntriesRightM m l n₂' rightEs).ret.oneCount = (node entries).oneCount - (j - 1) ∧
        (partitionNodeM entries j).time +
          ((splitAtJthOneM m l childE.2 (j - pref)).time +
            ((joinEntriesLeftM m l leftEs n₁').time +
              ((joinEntriesRightM m l n₂' rightEs).time + 0))) ≤
          (11 * m + 9 * l + 9) * (node entries).height +
            (5 * m + 4 * l + 4) * ((joinEntriesLeftM m l leftEs n₁').ret.height - 1) +
            (5 * m + 4 * l + 4) * ((joinEntriesRightM m l n₂' rightEs).ret.height - 1)
      set n₁ := (joinEntriesLeftM m l leftEs n₁').ret
      set n₂ := (joinEntriesRightM m l n₂' rightEs).ret
      have hn₁_b : n₁.toBits =
          (node entries).toBits.take (bvSelect1 (node entries).toBits j - 1) := by
        rw [hjL.2.2.1, hn₁'_b, hsub_cut, hbits_split, List.append_assoc, List.take_append]
        simp only [Nat.add_sub_cancel_left, List.take_of_length_le (Nat.le_add_right _ _)]
        rw [List.take_append_of_le_length (by omega)]
      have hn₂_b : n₂.toBits =
          (node entries).toBits.drop (bvSelect1 (node entries).toBits j - 1) := by
        rw [hjR.2.2.1, hn₂'_b, hsub_cut, hbits_split, List.append_assoc, List.drop_append]
        simp only [Nat.add_sub_cancel_left, List.drop_of_length_le (Nat.le_add_right _ _),
          List.nil_append]
        rw [List.drop_append_of_le_length (by omega)]
      have hn₁_bl : n₁.bitLen = bvSelect1 (node entries).toBits j - 1 := by
        rw [← hjL.1.toBits_length, hn₁_b, List.length_take]
        have hsel_le := (bvSelect1_bounds hj1 (by rw [h.bvOneCount_toBits]; exact hj2)).2
        omega
      have hn₁_o : n₁.oneCount = j - 1 := by
        rw [← hjL.1.bvOneCount_toBits, hn₁_b]
        have hr := bvRank1_bvSelect1_pred hj1 (by rw [h.bvOneCount_toBits]; exact hj2)
        rw [bvRank1_eq_bvOneCount_take] at hr
        exact hr
      have hn₂_o : n₂.oneCount = (node entries).oneCount - (j - 1) := by
        rw [← hjR.1.bvOneCount_toBits, hn₂_b]
        have htot := List.take_append_drop (bvSelect1 (node entries).toBits j - 1)
          (node entries).toBits
        have hsum :
            bvOneCount ((node entries).toBits.take (bvSelect1 (node entries).toBits j - 1)) +
            bvOneCount ((node entries).toBits.drop (bvSelect1 (node entries).toBits j - 1)) =
            (node entries).oneCount := by
          rw [← bvOneCount_append, htot, h.bvOneCount_toBits]
        have htake_o :
            bvOneCount ((node entries).toBits.take (bvSelect1 (node entries).toBits j - 1)) =
            j - 1 := by
          rw [← hn₁_b, hjL.1.bvOneCount_toBits, hn₁_o]
        omega
      refine ⟨hjL.1, hjR.1, by rw [hht_node]; exact hjL.2.1, by rw [hht_node]; exact hjR.2.1,
        hn₁_b, hn₂_b, hn₁_bl, hn₁_o, hn₂_o, ?_⟩
      have hlen_m : entries.length ≤ m := h.2.1
      have hmul : (11 * m + 9 * l + 9) * (node entries).height =
          (11 * m + 9 * l + 9) * childE.2.height + (11 * m + 9 * l + 9) := by
        rw [hht_node, Nat.mul_add, Nat.mul_one]
      have htL := hjL.2.2.2
      have htR := hjR.2.2.2
      omega
termination_by t
decreasing_by
  rw [ht]
  exact sizeOf_child_lt hchild_mem

/-- **Lemma 2** (`main.tex:710-716`): `split_at_jth_one(N, j)` has worst-case time complexity
`O(height(N)) = O(log τ)`. -/
theorem splitAtJthOneM_time_le {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : SparseBVTree} (h : RootValid m l t) (hτ : t.oneCount ≤ τ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ t.oneCount) :
    (splitAtJthOneM m l t j).time ≤ (21 * m + 17 * l + 17) * (Nat.log 2 τ + 1) := by
  have hsp := splitAtJthOneM_spec hm hl h hj1 hj2
  have hht := h.height_le_log hm hl hτ
  have h1 : (splitAtJthOneM m l t j).ret.1.height - 1 ≤ t.height := by have := hsp.2.2.1; omega
  have h2 : (splitAtJthOneM m l t j).ret.2.height - 1 ≤ t.height := by have := hsp.2.2.2.1; omega
  have hbound : (splitAtJthOneM m l t j).time ≤ (21 * m + 17 * l + 17) * t.height := by
    have ht := hsp.2.2.2.2.2.2.2.2.2
    have hmul1 : (5 * m + 4 * l + 4) * ((splitAtJthOneM m l t j).ret.1.height - 1) ≤
        (5 * m + 4 * l + 4) * t.height := Nat.mul_le_mul_left _ h1
    have hmul2 : (5 * m + 4 * l + 4) * ((splitAtJthOneM m l t j).ret.2.height - 1) ≤
        (5 * m + 4 * l + 4) * t.height := Nat.mul_le_mul_left _ h2
    have hsum : (11 * m + 9 * l + 9) * t.height + (5 * m + 4 * l + 4) * t.height +
        (5 * m + 4 * l + 4) * t.height = (21 * m + 17 * l + 17) * t.height := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    omega
  exact hbound.trans (Nat.mul_le_mul_left _ hht)

/-! ### `unset_one_range`, Counterexample to `main.tex:617`, and Lemma 3 -/

private theorem zeroLeafM_ret (len : ℕ) : (zeroLeafM len).ret = zeroLeaf len := rfl

private theorem zeroLeafM_time (len : ℕ) : (zeroLeafM len).time = 1 := rfl

/-- Literal transcription of the `unset_one_range(B, j₁, j₂)` split sequence from
`main.tex:616-620`, which passes `j₂ - j₁` to the second `split_at_jth_one` call. -/
@[expose] def unsetOneRangeLiteralM (m l : ℕ) (t : SparseBVTree) (j₁ j₂ : ℕ) :
    TimeM ℕ SparseBVTree := do
  let (nLeft, nTmp) ← splitAtJthOneM m l t j₁
  let (nOnes, nRight) ← splitAtJthOneM m l nTmp (j₂ - j₁)
  let nZeros ← zeroLeafM nOnes.bitLen
  let mid ← joinM m l nLeft nZeros
  joinM m l mid nRight

private theorem splitAtJthOneM_leaf (m l len : ℕ) (ones : List ℕ) (j : ℕ) :
    splitAtJthOneM m l (leaf len ones) j = partitionLeafM len ones j := by
  unfold splitAtJthOneM; rfl

/-- **Counterexample to the literal `j₂ - j₁` second-split index at `main.tex:617`**:
On the valid sparse dynamic bit-vector `B = [0, 1, 0, 1, 0, 1]` (ones at positions `2, 4, 6`,
parameters `m = 4, l = 4`) with `j₁ = 1, j₂ = 2`, the literal call
`split_at_jth_one(N_tmp, j₂ - j₁) = split_at_jth_one(N_tmp, 1)` produces an empty `N_ones`
and leaves every `1`-bit unchanged, disagreeing with both the inclusive range clearing
`[select₁(B, 1), select₁(B, 2)]` (`main.tex:468,609`) and the half-open range clearing
`[select₁(B, 1), select₁(B, 2) - 1]` (`main.tex:617`). -/
theorem unsetOneRange_literal_counterexample :
    let t : SparseBVTree := leaf 6 [2, 4, 6]
    RootValid 4 4 t ∧
    t.oneCount = 3 ∧
    (unsetOneRangeLiteralM 4 4 t 1 2).ret.toBits = t.toBits ∧
    (unsetOneRangeLiteralM 4 4 t 1 2).ret.toBits ≠ bvUnsetOneRange t.toBits 1 2 ∧
    bvAccess (unsetOneRangeLiteralM 4 4 t 1 2).ret.toBits (bvSelect1 t.toBits 1) = true := by
  have h1 : (splitAtJthOneM 4 4 (leaf 6 [2, 4, 6]) 1).ret = (leaf 1 [], leaf 5 [1, 3, 5]) := by
    rw [splitAtJthOneM_leaf]; rfl
  have h2 : (splitAtJthOneM 4 4 (leaf 5 [1, 3, 5]) 1).ret = (leaf 0 [], leaf 5 [1, 3, 5]) := by
    rw [splitAtJthOneM_leaf]; rfl
  have h3 : (joinM 4 4 (leaf 1 []) (zeroLeaf 0)).ret = leaf 1 [] := by
    change (joinM 4 4 (leaf 1 []) (leaf 0 [])).ret = leaf 1 []
    rw [joinM_leaf_leaf]; rfl
  have h4 : (joinM 4 4 (leaf 1 []) (leaf 5 [1, 3, 5])).ret = leaf 6 [2, 4, 6] := by
    rw [joinM_leaf_leaf]; rfl
  have heval : (unsetOneRangeLiteralM 4 4 (leaf 6 [2, 4, 6]) 1 2).ret = leaf 6 [2, 4, 6] := by
    simp only [unsetOneRangeLiteralM, TimeM.ret_bind, h1, h2, zeroLeafM_ret, bitLen_leaf,
      h3, h4]
  refine ⟨⟨by decide, by decide, by decide⟩, rfl, by rw [heval], ?_, ?_⟩
  · rw [heval]; decide
  · rw [heval]; decide

/-- Repaired `unset_one_range(B, j₁, j₂)` clearing all bits in `[select₁(B, j₁), select₁(B, j₂)]`
for `1 ≤ j₁ ≤ j₂ ≤ t.oneCount`: passes `j₂ - j₁ + 2` to the second `splitAtJthOneM` when
`j₂ < t.oneCount`, and replaces all of `nTmp` directly when `j₂ = t.oneCount`. -/
@[expose] def unsetOneRangeM (m l : ℕ) (t : SparseBVTree) (j₁ j₂ : ℕ) : TimeM ℕ SparseBVTree := do
  let (nLeft, nTmp) ← splitAtJthOneM m l t j₁
  if j₂ < t.oneCount then
    let (nOnes, nRight) ← splitAtJthOneM m l nTmp (j₂ - j₁ + 2)
    let nZeros ← zeroLeafM nOnes.bitLen
    let mid ← joinM m l nLeft nZeros
    joinM m l mid nRight
  else
    let nZeros ← zeroLeafM nTmp.bitLen
    joinM m l nLeft nZeros

private theorem unsetRange_bits_mid {bs : List Bool} {j₁ j₂ : ℕ}
    (hj1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (hlt : j₂ < bvOneCount bs) :
    bs.take (bvSelect1 bs j₁ - 1) ++
      List.replicate (bvSelect1 bs (j₂ + 1) - bvSelect1 bs j₁) false ++
      bs.drop (bvSelect1 bs (j₂ + 1) - 1) = bvUnsetOneRange bs j₁ j₂ := by
  have hp₁ := bvSelect1_bounds (bs := bs) hj1 (by omega)
  have hp₂ := bvSelect1_bounds (bs := bs) (by omega : 1 ≤ j₂) (by omega)
  have hp₃ := bvSelect1_bounds (bs := bs) (by omega : 1 ≤ j₂ + 1) (by omega)
  have hp12 : bvSelect1 bs j₁ ≤ bvSelect1 bs j₂ := bvSelect1_mono hj1 h12 (by omega)
  have hp23 : bvSelect1 bs j₂ < bvSelect1 bs (j₂ + 1) :=
    bvSelect1_strictMono (by omega) (by omega) (by omega)
  have hlen : (bs.take (bvSelect1 bs j₁ - 1) ++
      List.replicate (bvSelect1 bs (j₂ + 1) - bvSelect1 bs j₁) false ++
      bs.drop (bvSelect1 bs (j₂ + 1) - 1)).length = bs.length := by
    simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop]
    omega
  apply List.ext_getElem
  · rw [hlen, bvLength_bvUnsetOneRange]
  · intro idx h1 h2
    have ha1 := bvAccess_eq_getElem
      (bs := bs.take (bvSelect1 bs j₁ - 1) ++
        List.replicate (bvSelect1 bs (j₂ + 1) - bvSelect1 bs j₁) false ++
        bs.drop (bvSelect1 bs (j₂ + 1) - 1)) (i := idx + 1) (by omega) (by omega)
    have ha2 := bvAccess_eq_getElem (bs := bvUnsetOneRange bs j₁ j₂)
      (i := idx + 1) (by omega) (by rw [bvLength_bvUnsetOneRange]; omega)
    simp only [Nat.add_sub_cancel] at ha1 ha2
    rw [← ha1, ← ha2, bvAccess_bvUnsetOneRange]
    have htake_len : (bs.take (bvSelect1 bs j₁ - 1)).length = bvSelect1 bs j₁ - 1 := by
      rw [List.length_take]; omega
    by_cases hlt1 : idx + 1 < bvSelect1 bs j₁
    · rw [List.append_assoc, bvAccess_append_left (by omega)]
      have hnot : ¬ (bvSelect1 bs j₁ ≤ idx + 1 ∧ idx + 1 ≤ bvSelect1 bs j₂) := by omega
      simp only [hnot, ↓reduceIte]
      rw [bvAccess_eq_getElem (bs := bs.take (bvSelect1 bs j₁ - 1)) (by omega) (by omega),
        bvAccess_eq_getElem (bs := bs) (by omega) (by omega), List.getElem_take]
    · by_cases hlt3 : idx + 1 < bvSelect1 bs (j₂ + 1)
      · rw [bvAccess_append_left
            (by rw [List.length_append, htake_len, List.length_replicate]; omega),
          bvAccess_append_right (by omega),
          bvAccess_eq_getElem (bs := List.replicate (bvSelect1 bs (j₂ + 1) - bvSelect1 bs j₁) false)
            (by omega) (by rw [htake_len, List.length_replicate]; omega),
          List.getElem_replicate]
        by_cases hle2 : idx + 1 ≤ bvSelect1 bs j₂
        · have hmem : bvSelect1 bs j₁ ≤ idx + 1 ∧ idx + 1 ≤ bvSelect1 bs j₂ := ⟨by omega, hle2⟩
          simp only [hmem, and_self, ↓reduceIte]
        · have hnot : ¬ (bvSelect1 bs j₁ ≤ idx + 1 ∧ idx + 1 ≤ bvSelect1 bs j₂) := by omega
          simp only [hnot, ↓reduceIte]
          by_contra htr
          have hbi : bvAccess bs (idx + 1) = true := by
            cases hb : bvAccess bs (idx + 1) <;> simp_all
          have hr1 : bvRank1 bs (bvSelect1 bs j₂) ≤ bvRank1 bs idx := bvRank1_mono (by omega)
          have hr2 : bvRank1 bs (idx + 1) ≤ bvRank1 bs (bvSelect1 bs (j₂ + 1) - 1) :=
            bvRank1_mono (by omega)
          rw [bvRank1_bvSelect1 (by omega) (by omega)] at hr1
          rw [bvRank1_bvSelect1_pred (by omega) (by omega)] at hr2
          have hstep := bvRank1_succ bs idx
          rw [hbi] at hstep; simp only [↓reduceIte] at hstep; omega
      · have hnot : ¬ (bvSelect1 bs j₁ ≤ idx + 1 ∧ idx + 1 ≤ bvSelect1 bs j₂) := by omega
        simp only [hnot, ↓reduceIte]
        rw [bvAccess_append_right
          (by rw [List.length_append, htake_len, List.length_replicate]; omega)]
        have hsub_r : idx + 1 - (bs.take (bvSelect1 bs j₁ - 1) ++
            List.replicate (bvSelect1 bs (j₂ + 1) - bvSelect1 bs j₁) false).length =
            idx + 1 - (bvSelect1 bs (j₂ + 1) - 1) := by
          rw [List.length_append, htake_len, List.length_replicate]; omega
        rw [hsub_r,
          bvAccess_eq_getElem (bs := bs.drop (bvSelect1 bs (j₂ + 1) - 1)) (by omega)
            (by rw [List.length_drop]; omega),
          bvAccess_eq_getElem (bs := bs) (by omega) (by omega), List.getElem_drop]
        congr 1; omega

private theorem unsetRange_bits_tail {bs : List Bool} {j₁ j₂ : ℕ}
    (hj1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (heq : j₂ = bvOneCount bs) :
    bs.take (bvSelect1 bs j₁ - 1) ++
      List.replicate (bs.length - (bvSelect1 bs j₁ - 1)) false = bvUnsetOneRange bs j₁ j₂ := by
  have hp₁ := bvSelect1_bounds (bs := bs) hj1 (by omega)
  have hp₂ := bvSelect1_bounds (bs := bs) (by omega : 1 ≤ j₂) (by omega)
  have hp12 : bvSelect1 bs j₁ ≤ bvSelect1 bs j₂ := bvSelect1_mono hj1 h12 (by omega)
  have htake_len : (bs.take (bvSelect1 bs j₁ - 1)).length = bvSelect1 bs j₁ - 1 := by
    rw [List.length_take]; omega
  have hlen : (bs.take (bvSelect1 bs j₁ - 1) ++
      List.replicate (bs.length - (bvSelect1 bs j₁ - 1)) false).length = bs.length := by
    rw [List.length_append, htake_len, List.length_replicate]; omega
  apply List.ext_getElem
  · rw [hlen, bvLength_bvUnsetOneRange]
  · intro idx h1 h2
    have ha1 := bvAccess_eq_getElem
      (bs := bs.take (bvSelect1 bs j₁ - 1) ++
        List.replicate (bs.length - (bvSelect1 bs j₁ - 1)) false)
      (i := idx + 1) (by omega) (by omega)
    have ha2 := bvAccess_eq_getElem (bs := bvUnsetOneRange bs j₁ j₂)
      (i := idx + 1) (by omega) (by rw [bvLength_bvUnsetOneRange]; omega)
    simp only [Nat.add_sub_cancel] at ha1 ha2
    rw [← ha1, ← ha2, bvAccess_bvUnsetOneRange]
    by_cases hlt1 : idx + 1 < bvSelect1 bs j₁
    · rw [bvAccess_append_left (by omega)]
      have hnot : ¬ (bvSelect1 bs j₁ ≤ idx + 1 ∧ idx + 1 ≤ bvSelect1 bs j₂) := by omega
      simp only [hnot, ↓reduceIte]
      rw [bvAccess_eq_getElem (bs := bs.take (bvSelect1 bs j₁ - 1)) (by omega) (by omega),
        bvAccess_eq_getElem (bs := bs) (by omega) (by omega), List.getElem_take]
    · rw [bvAccess_append_right (by omega),
        bvAccess_eq_getElem (bs := List.replicate (bs.length - (bvSelect1 bs j₁ - 1)) false)
          (by omega) (by rw [htake_len, List.length_replicate]; omega),
        List.getElem_replicate]
      by_cases hle2 : idx + 1 ≤ bvSelect1 bs j₂
      · have hmem : bvSelect1 bs j₁ ≤ idx + 1 ∧ idx + 1 ≤ bvSelect1 bs j₂ := ⟨by omega, hle2⟩
        simp only [hmem, and_self, ↓reduceIte]
      · have hnot : ¬ (bvSelect1 bs j₁ ≤ idx + 1 ∧ idx + 1 ≤ bvSelect1 bs j₂) := by omega
        simp only [hnot, ↓reduceIte]
        by_contra htr
        have hbi : bvAccess bs (idx + 1) = true := by
          cases hb : bvAccess bs (idx + 1) <;> simp_all
        have hr1 : bvRank1 bs (bvSelect1 bs j₂) ≤ bvRank1 bs idx := bvRank1_mono (by omega)
        have hr2 : bvRank1 bs (idx + 1) ≤ bvOneCount bs := bvRank1_le_oneCount _ _
        rw [bvRank1_bvSelect1 (by omega) (by omega)] at hr1
        have hstep := bvRank1_succ bs idx
        rw [hbi] at hstep; simp only [↓reduceIte] at hstep; omega

/-- Exact functional correctness and `RootValid` preservation of `unsetOneRangeM`. -/
theorem unsetOneRangeM_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : SparseBVTree} (h : RootValid m l t) {j₁ j₂ : ℕ}
    (hj1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (hj2 : j₂ ≤ t.oneCount) :
    RootValid m l (unsetOneRangeM m l t j₁ j₂).ret ∧
      (unsetOneRangeM m l t j₁ j₂).ret.toBits = bvUnsetOneRange t.toBits j₁ j₂ := by
  have hsp1 := splitAtJthOneM_spec hm hl h hj1 (h12.trans hj2)
  set nLeft := (splitAtJthOneM m l t j₁).ret.1
  set nTmp := (splitAtJthOneM m l t j₁).ret.2
  rcases hsp1 with ⟨hL_rv, hT_rv, _, _, hL_b, hT_b, hL_bl, hL_o, hT_o, _⟩
  set p₁ := bvSelect1 t.toBits j₁
  have hcnt : bvOneCount t.toBits = t.oneCount := h.bvOneCount_toBits
  have hp₁_b := bvSelect1_bounds hj1 (by omega : j₁ ≤ bvOneCount t.toBits)
  have hL_len : nLeft.toBits.length = p₁ - 1 := by rw [hL_rv.toBits_length, hL_bl]
  have hT_len : nTmp.toBits.length = t.toBits.length - (p₁ - 1) := by rw [hT_b, List.length_drop]
  have hcat_t : nLeft.toBits ++ nTmp.toBits = t.toBits := by
    rw [hL_b, hT_b, List.take_append_drop]
  unfold unsetOneRangeM
  simp only [TimeM.ret_bind]
  by_cases hlt : j₂ < t.oneCount
  · simp only [hlt, ↓reduceIte, TimeM.ret_bind, zeroLeafM_ret]
    have hsp2 := splitAtJthOneM_spec hm hl hT_rv (j := j₂ - j₁ + 2) (by omega) (by omega)
    set nOnes := (splitAtJthOneM m l nTmp (j₂ - j₁ + 2)).ret.1
    set nRight := (splitAtJthOneM m l nTmp (j₂ - j₁ + 2)).ret.2
    rcases hsp2 with ⟨_, hR_rv, _, _, _, hR_b, hO_bl, _, _, _⟩
    have hZ_rv : RootValid m l (zeroLeaf nOnes.bitLen) := rootValid_zeroLeaf m l _
    have hj1_res := joinM_rootValid hm hl hL_rv hZ_rv
    have hj2_res := joinM_rootValid hm hl hj1_res.1 hR_rv
    set p₃ := bvSelect1 t.toBits (j₂ + 1)
    have hp₂_b := bvSelect1_bounds (by omega : 1 ≤ j₂) (by omega : j₂ ≤ bvOneCount t.toBits)
    have hp12 : p₁ ≤ bvSelect1 t.toBits j₂ := bvSelect1_mono hj1 h12 (by omega)
    have hp23 : bvSelect1 t.toBits j₂ < p₃ := bvSelect1_strictMono (by omega) (by omega) (by omega)
    have hsel_tmp : bvSelect1 nTmp.toBits (j₂ - j₁ + 2) = p₃ - (p₁ - 1) := by
      have hsel_cat := bvSelect1_append_right (bs₁ := nLeft.toBits) (bs₂ := nTmp.toBits)
        (j := j₂ + 1)
        (by rw [hL_rv.bvOneCount_toBits, hL_o]; omega)
        (by rw [← bvOneCount_append, hcat_t, hcnt]; omega)
      rw [hcat_t, hL_rv.bvOneCount_toBits, hL_o, hL_len] at hsel_cat
      have hidx : j₂ + 1 - (j₁ - 1) = j₂ - j₁ + 2 := by omega
      rw [hidx] at hsel_cat
      omega
    have hO_len : nOnes.bitLen = p₃ - p₁ := by omega
    have hR_bits : nRight.toBits = t.toBits.drop (p₃ - 1) := by
      rw [hR_b, hsel_tmp, hT_b, List.drop_drop]
      congr 1; omega
    refine ⟨hj2_res.1, ?_⟩
    rw [hj2_res.2.2.2, hj1_res.2.2.2, toBits_zeroLeaf, hO_len, hL_b, hR_bits]
    exact unsetRange_bits_mid hj1 h12 (by omega)
  · simp only [hlt, ↓reduceIte, TimeM.ret_bind, zeroLeafM_ret]
    have hZ_rv : RootValid m l (zeroLeaf nTmp.bitLen) := rootValid_zeroLeaf m l _
    have hj1_res := joinM_rootValid hm hl hL_rv hZ_rv
    have hT_bl : nTmp.bitLen = t.toBits.length - (p₁ - 1) := by rw [← hT_rv.toBits_length, hT_len]
    refine ⟨hj1_res.1, ?_⟩
    rw [hj1_res.2.2.2, toBits_zeroLeaf, hT_bl, hL_b]
    exact unsetRange_bits_tail hj1 h12 (by omega)

/-- **Lemma 3** (`lemma:unsetrangecost`, `main.tex:720-729`): `unset_one_range(B, j₁, j₂)` has
worst-case time complexity `O(height(B)) = O(log τ)` when `B` encodes leaves sparsely. -/
theorem unsetOneRangeM_time_le {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : SparseBVTree} (h : RootValid m l t) (hτ : t.oneCount ≤ τ)
    {j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (hj2 : j₂ ≤ t.oneCount) :
    (unsetOneRangeM m l t j₁ j₂).time ≤ (57 * m + 46 * l + 47) * (Nat.log 2 τ + 1) := by
  unfold unsetOneRangeM
  simp only [TimeM.time_bind]
  have hsp1 := splitAtJthOneM_spec hm hl h hj1 (h12.trans hj2)
  have ht1 := splitAtJthOneM_time_le hm hl h hτ hj1 (h12.trans hj2)
  set nLeft := (splitAtJthOneM m l t j₁).ret.1
  set nTmp := (splitAtJthOneM m l t j₁).ret.2
  have hL_rv := hsp1.1
  have hT_rv := hsp1.2.1
  have hL_h : nLeft.height ≤ t.height := hsp1.2.2.1
  have hT_h : nTmp.height ≤ t.height := hsp1.2.2.2.1
  have hT_o : nTmp.oneCount = t.oneCount - (j₁ - 1) := hsp1.2.2.2.2.2.2.2.2.1
  have hht := h.height_le_log hm hl hτ
  have hlog_pos : 1 ≤ Nat.log 2 τ + 1 := by omega
  by_cases hlt : j₂ < t.oneCount
  · simp only [hlt, ↓reduceIte, TimeM.time_bind, zeroLeafM_ret, zeroLeafM_time]
    have hsp2 := splitAtJthOneM_spec hm hl hT_rv (j := j₂ - j₁ + 2) (by omega) (by omega)
    have ht2 := splitAtJthOneM_time_le hm hl hT_rv (by omega : nTmp.oneCount ≤ τ)
      (j := j₂ - j₁ + 2) (by omega) (by omega)
    set nOnes := (splitAtJthOneM m l nTmp (j₂ - j₁ + 2)).ret.1
    set nRight := (splitAtJthOneM m l nTmp (j₂ - j₁ + 2)).ret.2
    have hR_rv := hsp2.2.1
    have hR_h : nRight.height ≤ t.height := hsp2.2.2.2.1.trans hT_h
    have hZ_rv : RootValid m l (zeroLeaf nOnes.bitLen) := rootValid_zeroLeaf m l _
    have hj1_rv := joinM_rootValid hm hl hL_rv hZ_rv
    have hj1_t := joinM_time_le hm hl hL_rv hZ_rv
    have hj2_t := joinM_time_le hm hl hj1_rv.1 hR_rv
    have hZ_h : (zeroLeaf nOnes.bitLen).height = 1 := rfl
    have hmid_h : (joinM m l nLeft (zeroLeaf nOnes.bitLen)).ret.height ≤ t.height + 1 := by
      have := hj1_rv.2.2.1
      have hmax : max nLeft.height (zeroLeaf nOnes.bitLen).height ≤ t.height := by
        rw [hZ_h]; have := height_pos t; omega
      omega
    have hj1_b : (joinM m l nLeft (zeroLeaf nOnes.bitLen)).time ≤
        (5 * m + 4 * l + 4) * (Nat.log 2 τ + 1) := by
      have hdiff : (nLeft.height - (zeroLeaf nOnes.bitLen).height) +
          ((zeroLeaf nOnes.bitLen).height - nLeft.height) + 1 ≤ Nat.log 2 τ + 1 := by
        rw [hZ_h]; have := height_pos nLeft; omega
      exact hj1_t.trans (Nat.mul_le_mul_left _ hdiff)
    have hj2_b : (joinM m l (joinM m l nLeft (zeroLeaf nOnes.bitLen)).ret nRight).time ≤
        (10 * m + 8 * l + 8) * (Nat.log 2 τ + 1) := by
      have hdiff : ((joinM m l nLeft (zeroLeaf nOnes.bitLen)).ret.height - nRight.height) +
          (nRight.height - (joinM m l nLeft (zeroLeaf nOnes.bitLen)).ret.height) + 1 ≤
          2 * (Nat.log 2 τ + 1) := by
        have := height_pos nRight
        have := height_pos (joinM m l nLeft (zeroLeaf nOnes.bitLen)).ret
        omega
      calc (joinM m l (joinM m l nLeft (zeroLeaf nOnes.bitLen)).ret nRight).time
          ≤ (5 * m + 4 * l + 4) * (2 * (Nat.log 2 τ + 1)) :=
            hj2_t.trans (Nat.mul_le_mul_left _ hdiff)
        _ = (10 * m + 8 * l + 8) * (Nat.log 2 τ + 1) := by
            rw [← Nat.mul_assoc]; congr 1; omega
    have hsum : (21 * m + 17 * l + 17) * (Nat.log 2 τ + 1) +
        (21 * m + 17 * l + 17) * (Nat.log 2 τ + 1) + 1 +
        (5 * m + 4 * l + 4) * (Nat.log 2 τ + 1) +
        (10 * m + 8 * l + 8) * (Nat.log 2 τ + 1) ≤
        (57 * m + 46 * l + 47) * (Nat.log 2 τ + 1) := by
      have h1_le : 1 ≤ 1 * (Nat.log 2 τ + 1) := by omega
      have hcomb : (21 * m + 17 * l + 17) * (Nat.log 2 τ + 1) +
          (21 * m + 17 * l + 17) * (Nat.log 2 τ + 1) +
          1 * (Nat.log 2 τ + 1) +
          (5 * m + 4 * l + 4) * (Nat.log 2 τ + 1) +
          (10 * m + 8 * l + 8) * (Nat.log 2 τ + 1) =
          (57 * m + 46 * l + 47) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      omega
    omega
  · simp only [hlt, ↓reduceIte, TimeM.time_bind, zeroLeafM_ret, zeroLeafM_time]
    have hZ_rv : RootValid m l (zeroLeaf nTmp.bitLen) := rootValid_zeroLeaf m l _
    have hj1_t := joinM_time_le hm hl hL_rv hZ_rv
    have hj1_b : (joinM m l nLeft (zeroLeaf nTmp.bitLen)).time ≤
        (5 * m + 4 * l + 4) * (Nat.log 2 τ + 1) := by
      have hdiff : (nLeft.height - (zeroLeaf nTmp.bitLen).height) +
          ((zeroLeaf nTmp.bitLen).height - nLeft.height) + 1 ≤ Nat.log 2 τ + 1 := by
        have := height_pos nLeft; simp only [height_zeroLeaf]; omega
      exact hj1_t.trans (Nat.mul_le_mul_left _ hdiff)
    have hsum : (21 * m + 17 * l + 17) * (Nat.log 2 τ + 1) + 1 +
        (5 * m + 4 * l + 4) * (Nat.log 2 τ + 1) ≤
        (57 * m + 46 * l + 47) * (Nat.log 2 τ + 1) := by
      have h1_le : 1 ≤ 1 * (Nat.log 2 τ + 1) := by omega
      have hcomb : (21 * m + 17 * l + 17) * (Nat.log 2 τ + 1) + 1 * (Nat.log 2 τ + 1) +
          (5 * m + 4 * l + 4) * (Nat.log 2 τ + 1) =
          (26 * m + 21 * l + 22) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      have hle' : (26 * m + 21 * l + 22) * (Nat.log 2 τ + 1) ≤
          (57 * m + 46 * l + 47) * (Nat.log 2 τ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega

end SparseBVTree

end Papers.arxiv_2308_11734
