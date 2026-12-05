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

public import Papers.arxiv_2308_11734.SparseBV

/-!
# Sparse Dynamic B+-Tree Bit-Vector: Query and Capacity Operations

This module implements `accessM`, `rank1M`, `select1M`, and `ensureCapacityM` on `SparseBVTree`
(Brito et al., `arXiv:2308.11734`, Sections 2.2 and 3.2) and proves their exact functional
correctness against `BitVectorSpec` and worst-case `O(height)` (hence `O(log τ)`) time bounds.

## Main definitions

- `SparseBVTree.accessM`, `SparseBVTree.rank1M`, `SparseBVTree.select1M`: 1-indexed top-down
  query operations.
- `SparseBVTree.ensureCapacityM`: `O(height)` trailing-zero extension along the rightmost spine.

## Main results

- `SparseBVTree.accessM_ret`, `rank1M_ret`, `select1M_ret`: exact match with `bvAccess`,
  `bvRank1`, and `bvSelect1`.
- `SparseBVTree.accessM_time_le`, `rank1M_time_le`, `select1M_time_le`,
  `ensureCapacityM_time_le`: `O(height)` worst-case time bounds.
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

namespace SparseBVTree

/-! ### Query Operations (`accessM`, `rank1M`, `select1M`) -/

/-- Timed membership check in a sparse leaf's `ones` list (`1` tick per entry scanned). -/
@[expose] def leafMemM : List ℕ → ℕ → TimeM ℕ Bool
  | [], _ => ⟨false, 1⟩
  | x :: xs, i =>
    if i = x then ⟨true, 1⟩
    else do
      TimeM.tick 1
      leafMemM xs i

theorem leafMemM_ret (xs : List ℕ) (i : ℕ) : (leafMemM xs i).ret = decide (i ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold leafMemM
    by_cases h : i = x
    · simp [h]
    · simp [h, ih]

theorem leafMemM_time (xs : List ℕ) (i : ℕ) : (leafMemM xs i).time ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [leafMemM]
  | cons x xs ih =>
    unfold leafMemM
    by_cases h : i = x
    · simp [h]
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      omega

/-- Timed rank in a sparse leaf: counts elements `≤ i` in `ones`. -/
@[expose] def leafRankM : List ℕ → ℕ → TimeM ℕ ℕ
  | [], _ => ⟨0, 1⟩
  | x :: xs, i => do
    TimeM.tick 1
    let r ← leafRankM xs i
    pure (if x ≤ i then r + 1 else r)

theorem leafRankM_ret (xs : List ℕ) (i : ℕ) :
    (leafRankM xs i).ret = (xs.filter (· ≤ i)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold leafRankM
    simp only [TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons]
    by_cases h : x ≤ i <;> simp [h]

theorem leafRankM_time (xs : List ℕ) (i : ℕ) : (leafRankM xs i).time ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [leafRankM]
  | cons x xs ih =>
    unfold leafRankM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    omega

/-- Timed 1-indexed select in a sparse leaf (`1 ≤ j ≤ ones.length`). -/
@[expose] def leafSelectM : List ℕ → ℕ → TimeM ℕ ℕ
  | [], _ => ⟨0, 1⟩
  | x :: xs, j =>
    if j ≤ 1 then ⟨x, 1⟩
    else do
      TimeM.tick 1
      leafSelectM xs (j - 1)

theorem leafSelectM_ret (xs : List ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ xs.length) :
    (leafSelectM xs j).ret = xs[j - 1]'(by omega) := by
  induction xs generalizing j with
  | nil => simp at hj2; omega
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero => simp [leafSelectM]
      | succ j'' =>
        have hnot : ¬ j'' + 2 ≤ 1 := by omega
        simp only [leafSelectM, hnot, ↓reduceIte, TimeM.ret_bind, Nat.add_sub_cancel,
          List.getElem_cons_succ]
        exact ih (by omega) (by simp at hj2; omega)

theorem leafSelectM_time (xs : List ℕ) (j : ℕ) : (leafSelectM xs j).time ≤ xs.length + 1 := by
  induction xs generalizing j with
  | nil => simp [leafSelectM]
  | cons x xs ih =>
    unfold leafSelectM
    by_cases h : j ≤ 1
    · simp [h]
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have := ih (j - 1); omega

/-- Timed 1-indexed `access(B, i)` on `SparseBVTree` (Section 2.2, `main.tex:413-416`). -/
@[expose] def accessM : SparseBVTree → ℕ → TimeM ℕ Bool
  | leaf len ones, i =>
    if 1 ≤ i ∧ i ≤ len then leafMemM ones i else ⟨false, 1⟩
  | node entries, i =>
    if i = 0 then ⟨false, 1⟩ else accessListM entries i
where
  /-- Scan children left-to-right to locate the child containing local position `i`. -/
  accessListM : List Entry → ℕ → TimeM ℕ Bool
    | [], _ => ⟨false, 1⟩
    | e :: rest, i => do
      TimeM.tick 1
      if i ≤ e.1.num then accessM e.2 i
      else accessListM rest (i - e.1.num)

/-- Timed 1-indexed `rank₁(B, i)` on `SparseBVTree` (Section 2.2, `main.tex:420-421`). -/
@[expose] def rank1M : SparseBVTree → ℕ → TimeM ℕ ℕ
  | leaf len ones, i =>
    if i = 0 then ⟨0, 1⟩
    else if len ≤ i then ⟨ones.length, 1⟩
    else leafRankM ones i
  | node entries, i =>
    if i = 0 then ⟨0, 1⟩ else rankListM entries i 0
where
  /-- Scan children left-to-right, accumulating `ones` of skipped subtrees. -/
  rankListM : List Entry → ℕ → ℕ → TimeM ℕ ℕ
    | [], _, acc => ⟨acc, 1⟩
    | e :: rest, i, acc => do
      TimeM.tick 1
      if i ≤ e.1.num then
        let r ← rank1M e.2 i
        pure (acc + r)
      else
        rankListM rest (i - e.1.num) (acc + e.1.ones)

/-- Timed 1-indexed `select₁(B, j)` on `SparseBVTree` (Section 2.2, `main.tex:422-424`). -/
@[expose] def select1M : SparseBVTree → ℕ → TimeM ℕ ℕ
  | leaf _ ones, j =>
    if j = 0 then ⟨0, 1⟩ else leafSelectM ones j
  | node entries, j =>
    if j = 0 then ⟨0, 1⟩ else selectListM entries j 0
where
  /-- Scan children left-to-right using `ones`, accumulating `num` of skipped subtrees. -/
  selectListM : List Entry → ℕ → ℕ → TimeM ℕ ℕ
    | [], _, _ => ⟨0, 1⟩
    | e :: rest, j, acc => do
      TimeM.tick 1
      if j ≤ e.1.ones then
        let p ← select1M e.2 j
        pure (acc + p)
      else
        selectListM rest (j - e.1.ones) (acc + e.1.num)

private theorem child_height_eq_pred {m l : ℕ} {entries : List Entry}
    (h : RootValid m l (node entries)) {e : Entry} (he : e ∈ entries) :
    e.2.height = (node entries).height - 1 := by
  have := h.child_height he; omega

private theorem node_query_time_step {m l : ℕ} {entries : List Entry}
    (h : RootValid m l (node entries)) {time : ℕ}
    (hsub : time ≤ entries.length + max ((m + l + 1) * ((node entries).height - 1)) 1) :
    time ≤ (m + l + 1) * (node entries).height := by
  have hh : (node entries).height = ((node entries).height - 1) + 1 := by
    have := height_pos (node entries); omega
  have hml : 1 ≤ (m + l + 1) * ((node entries).height - 1) := by
    obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil h.node_ne_nil
    have hch := h.child_height (by rw [he₀]; exact List.mem_cons_self)
    have hpos := height_pos e₀.2
    have hge : 1 ≤ (node entries).height - 1 := by omega
    calc 1 = 1 * 1 := rfl
      _ ≤ (m + l + 1) * ((node entries).height - 1) := Nat.mul_le_mul (by omega) hge
  rw [Nat.max_eq_left hml] at hsub
  have hmul : (m + l + 1) * (node entries).height =
      (m + l + 1) * ((node entries).height - 1) + (m + l + 1) := by
    conv_lhs => rw [hh, Nat.mul_add, Nat.mul_one]
  have hlen := h.2.1
  omega

private theorem accessListM_ret {m l : ℕ} (es : List Entry) (i : ℕ) (hi : 1 ≤ i)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen)
    (hrec : ∀ e ∈ es, ∀ k, (accessM e.2 k).ret = bvAccess e.2.toBits k) :
    (accessM.accessListM es i).ret = bvAccess (toBits.toBitsList es) i := by
  induction es generalizing i with
  | nil => simp [accessM.accessListM, bvAccess_nil]
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have hlen : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2]
    unfold accessM.accessListM
    simp only [TimeM.ret_bind, toBitsList_cons]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte]
      rw [hrec e List.mem_cons_self i, bvAccess_append_left (by omega)]
    · simp only [hle, ↓reduceIte]
      rw [ih (i - e.1.num) (by omega)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx)),
        bvAccess_append_right (by omega), hlen]

/-- Exact functional correctness of `accessM`. -/
theorem accessM_ret {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree} (h : RootValid m l t) (i : ℕ) :
    (accessM t i).ret = bvAccess t.toBits i := by
  match t with
  | leaf len ones =>
    unfold accessM
    rw [toBits_leaf, bvAccess_sparseLeafToBits]
    by_cases hi : 1 ≤ i ∧ i ≤ len
    · simp [hi, leafMemM_ret]
    · simp [hi]
  | node entries =>
    unfold accessM
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp only [hi0, ↓reduceIte, toBits_node]
      exact accessListM_ret entries i (by omega)
        (fun e he => ⟨(h.2.2.1 e he).1, (h.2.2.1 e he).2.1⟩)
        (fun e he k => accessM_ret hm ((h.2.2.1 e he).1.rootValid hm) k)
termination_by t
decreasing_by exact sizeOf_child_lt he

private theorem accessListM_time (es : List Entry) (i B : ℕ)
    (hrec : ∀ e ∈ es, ∀ k, (accessM e.2 k).time ≤ B) :
    (accessM.accessListM es i).time ≤ es.length + max B 1 := by
  induction es generalizing i with
  | nil => simp [accessM.accessListM]
  | cons e rest ih =>
    unfold accessM.accessListM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte]
      have := hrec e List.mem_cons_self i; omega
    · simp only [hle, ↓reduceIte]
      have := ih (i - e.1.num) (fun x hx => hrec x (List.mem_cons_of_mem _ hx)); omega

/-- Worst-case `O(height)` time bound for `accessM`. -/
theorem accessM_time_le {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree} (h : RootValid m l t) (i : ℕ) :
    (accessM t i).time ≤ (m + l + 1) * t.height := by
  match t with
  | leaf len ones =>
    unfold accessM
    simp only [height_leaf, Nat.mul_one]
    by_cases hi : 1 ≤ i ∧ i ≤ len
    · simp only [hi, and_self, ↓reduceIte]
      have := leafMemM_time ones i
      have hlen := h.2.2
      omega
    · simp only [hi, ↓reduceIte]
      omega
  | node entries =>
    unfold accessM
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      have hp := height_pos (node entries)
      exact Nat.le_mul_of_pos_right 1 (by omega) |>.trans
        (Nat.mul_le_mul (by omega : 1 ≤ m + l + 1) hp)
    · simp only [hi0, ↓reduceIte]
      have hsub := accessListM_time entries i ((m + l + 1) * ((node entries).height - 1))
        (fun e he k => by
          rw [← child_height_eq_pred h he]
          exact accessM_time_le hm ((h.2.2.1 e he).1.rootValid hm) k)
      exact node_query_time_step h hsub
termination_by t
decreasing_by exact sizeOf_child_lt he

private theorem rankListM_ret {m l : ℕ} (es : List Entry) (i acc : ℕ)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount)
    (hrec : ∀ e ∈ es, ∀ k, (rank1M e.2 k).ret = bvRank1 e.2.toBits k) :
    (rank1M.rankListM es i acc).ret = acc + bvRank1 (toBits.toBitsList es) i := by
  induction es generalizing i acc with
  | nil => simp [rank1M.rankListM, bvRank1_nil]
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have hlen : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2.1]
    have hones : bvOneCount e.2.toBits = e.1.ones := by rw [he.1.bvOneCount_toBits, ← he.2.2]
    unfold rank1M.rankListM
    simp only [TimeM.ret_bind, toBitsList_cons]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      rw [hrec e List.mem_cons_self i, bvRank1_append_left (by omega)]
    · simp only [hle, ↓reduceIte]
      rw [ih (i - e.1.num) (acc + e.1.ones)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx)),
        bvRank1_append_right (by omega), hlen, hones, Nat.add_assoc]

/-- Exact functional correctness of `rank1M`. -/
theorem rank1M_ret {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree} (h : RootValid m l t) (i : ℕ) :
    (rank1M t i).ret = bvRank1 t.toBits i := by
  match t with
  | leaf len ones =>
    unfold rank1M
    rw [toBits_leaf]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp only [hi0, ↓reduceIte]
      by_cases hge : len ≤ i
      · simp only [hge, ↓reduceIte]
        rw [bvRank1_of_ge (by simp only [sparseLeafToBits_length]; exact hge),
          bvOneCount_sparseLeafToBits h]
      · simp only [hge, ↓reduceIte, leafRankM_ret]
        rw [bvRank1_sparseLeafToBits h]
  | node entries =>
    unfold rank1M
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp only [hi0, ↓reduceIte, toBits_node]
      simpa using rankListM_ret entries i 0 h.2.2.1
        (fun e he k => rank1M_ret hm ((h.2.2.1 e he).1.rootValid hm) k)
termination_by t
decreasing_by exact sizeOf_child_lt he

private theorem rankListM_time (es : List Entry) (i acc B : ℕ)
    (hrec : ∀ e ∈ es, ∀ k, (rank1M e.2 k).time ≤ B) :
    (rank1M.rankListM es i acc).time ≤ es.length + max B 1 := by
  induction es generalizing i acc with
  | nil => simp [rank1M.rankListM]
  | cons e rest ih =>
    unfold rank1M.rankListM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
      have := hrec e List.mem_cons_self i; omega
    · simp only [hle, ↓reduceIte]
      have := ih (i - e.1.num) (acc + e.1.ones) (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
      omega

/-- Worst-case `O(height)` time bound for `rank1M`. -/
theorem rank1M_time_le {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree} (h : RootValid m l t) (i : ℕ) :
    (rank1M t i).time ≤ (m + l + 1) * t.height := by
  match t with
  | leaf len ones =>
    unfold rank1M
    simp only [height_leaf, Nat.mul_one]
    by_cases hi0 : i = 0
    · simp [hi0]
    · by_cases hge : len ≤ i
      · simp [hi0, hge]
      · simp only [hi0, hge, ↓reduceIte]
        have := leafRankM_time ones i
        have hlen := h.2.2
        omega
  | node entries =>
    unfold rank1M
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      have hp := height_pos (node entries)
      exact Nat.le_mul_of_pos_right 1 (by omega) |>.trans
        (Nat.mul_le_mul (by omega : 1 ≤ m + l + 1) hp)
    · simp only [hi0, ↓reduceIte]
      have hsub := rankListM_time entries i 0 ((m + l + 1) * ((node entries).height - 1))
        (fun e he k => by
          rw [← child_height_eq_pred h he]
          exact rank1M_time_le hm ((h.2.2.1 e he).1.rootValid hm) k)
      exact node_query_time_step h hsub
termination_by t
decreasing_by exact sizeOf_child_lt he

private theorem selectListM_ret {m l : ℕ} (es : List Entry) (j acc : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount (toBits.toBitsList es))
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount)
    (hrec : ∀ e ∈ es, ∀ k, 1 ≤ k → k ≤ e.2.oneCount →
      (select1M e.2 k).ret = bvSelect1 e.2.toBits k) :
    (select1M.selectListM es j acc).ret = acc + bvSelect1 (toBits.toBitsList es) j := by
  induction es generalizing j acc with
  | nil => simp at hj2; omega
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have hlen : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2.1]
    have hones : bvOneCount e.2.toBits = e.1.ones := by rw [he.1.bvOneCount_toBits, ← he.2.2]
    unfold select1M.selectListM
    simp only [TimeM.ret_bind, toBitsList_cons]
    simp only [toBitsList_cons, bvOneCount_append] at hj2
    by_cases hle : j ≤ e.1.ones
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      rw [hrec e List.mem_cons_self j hj1 (by rw [← he.2.2]; exact hle),
        bvSelect1_append_left hj1 (by omega)]
    · simp only [hle, ↓reduceIte]
      rw [ih (j - e.1.ones) (acc + e.1.num) (by omega) (by omega)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx)),
        bvSelect1_append_right (by omega) (by omega), hlen, hones, Nat.add_assoc]

/-- Exact functional correctness of `select1M` for `1 ≤ j ≤ t.oneCount`. -/
theorem select1M_ret {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree} (h : RootValid m l t)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ t.oneCount) :
    (select1M t j).ret = bvSelect1 t.toBits j := by
  match t with
  | leaf len ones =>
    unfold select1M
    have hne : j ≠ 0 := by omega
    simp only [hne, ↓reduceIte, toBits_leaf]
    rw [leafSelectM_ret ones hj1 hj2, bvSelect1_sparseLeafToBits h hj1 hj2]
  | node entries =>
    unfold select1M
    have hne : j ≠ 0 := by omega
    simp only [hne, ↓reduceIte, toBits_node]
    have hcnt : bvOneCount (toBits.toBitsList entries) = (node entries).oneCount :=
      h.bvOneCount_toBits
    simpa using selectListM_ret entries j 0 hj1 (by omega) h.2.2.1
      (fun e he k hk1 hk2 => select1M_ret hm ((h.2.2.1 e he).1.rootValid hm) hk1 hk2)
termination_by t
decreasing_by exact sizeOf_child_lt he

private theorem selectListM_time (es : List Entry) (j acc B : ℕ)
    (hrec : ∀ e ∈ es, ∀ k, (select1M e.2 k).time ≤ B) :
    (select1M.selectListM es j acc).time ≤ es.length + max B 1 := by
  induction es generalizing j acc with
  | nil => simp [select1M.selectListM]
  | cons e rest ih =>
    unfold select1M.selectListM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases hle : j ≤ e.1.ones
    · simp only [hle, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
      have := hrec e List.mem_cons_self j; omega
    · simp only [hle, ↓reduceIte]
      have := ih (j - e.1.ones) (acc + e.1.num) (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
      omega

/-- Worst-case `O(height)` time bound for `select1M`. -/
theorem select1M_time_le {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree} (h : RootValid m l t) (j : ℕ) :
    (select1M t j).time ≤ (m + l + 1) * t.height := by
  match t with
  | leaf len ones =>
    unfold select1M
    simp only [height_leaf, Nat.mul_one]
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte]
      have := leafSelectM_time ones j
      have hlen := h.2.2
      omega
  | node entries =>
    unfold select1M
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]
      have hp := height_pos (node entries)
      exact Nat.le_mul_of_pos_right 1 (by omega) |>.trans
        (Nat.mul_le_mul (by omega : 1 ≤ m + l + 1) hp)
    · simp only [hj0, ↓reduceIte]
      have hsub := selectListM_time entries j 0 ((m + l + 1) * ((node entries).height - 1))
        (fun e he k => by
          rw [← child_height_eq_pred h he]
          exact select1M_time_le hm ((h.2.2.1 e he).1.rootValid hm) k)
      exact node_query_time_step h hsub
termination_by t
decreasing_by exact sizeOf_child_lt he

/-! ### `ensureCapacityM`: Extending a Sparse Bit-Vector by Trailing Zeros in `O(height)` -/

/-- Add `delta` trailing `0`-bits along the rightmost spine of a `SparseBVTree`. -/
@[expose] def addTrailingZerosM : SparseBVTree → ℕ → TimeM ℕ SparseBVTree
  | leaf len ones, delta => ⟨leaf (len + delta) ones, 1⟩
  | node entries, delta => do
    let es' ← addTrailingZerosListM entries delta
    pure (node es')
where
  /-- Walk to the rightmost child entry and append `delta` trailing zeros to it. -/
  addTrailingZerosListM : List Entry → ℕ → TimeM ℕ (List Entry)
    | [], _ => ⟨[], 1⟩
    | [cur], delta => do
      TimeM.tick 1
      let cur' ← addTrailingZerosM cur.2 delta
      pure [mkEntry cur']
    | cur :: nxt :: tl, delta => do
      TimeM.tick 1
      let rest' ← addTrailingZerosListM (nxt :: tl) delta
      pure (cur :: rest')

/-- Timed `ensureCapacity(B, pos)` for sparse dynamic bit-vectors: extends length to at least
`pos` by appending trailing zeros in `O(height)` worst-case time. -/
@[expose] def ensureCapacityM (t : SparseBVTree) (pos : ℕ) : TimeM ℕ SparseBVTree := do
  TimeM.tick 1
  if pos ≤ t.bitLen then pure t
  else addTrailingZerosM t (pos - t.bitLen)

private theorem addTrailingZerosListM_spec {m l : ℕ} (e : Entry) (rest : List Entry) (delta : ℕ)
    (hall : ∀ x ∈ e :: rest, Occupied m l x.2 ∧ x.1.num = x.2.bitLen ∧ x.1.ones = x.2.oneCount)
    (hconst : ∀ x ∈ e :: rest, x.2.height = e.2.height)
    (hrec : ∀ x ∈ e :: rest,
      let t' := (addTrailingZerosM x.2 delta).ret
      Occupied m l t' ∧ t'.height = x.2.height ∧ t'.bitLen = x.2.bitLen + delta ∧
        t'.oneCount = x.2.oneCount ∧ t'.toBits = x.2.toBits ++ List.replicate delta false) :
    let es' := (addTrailingZerosM.addTrailingZerosListM (e :: rest) delta).ret
    es'.length = (e :: rest).length ∧
    (∀ x ∈ es', Occupied m l x.2 ∧ x.1.num = x.2.bitLen ∧ x.1.ones = x.2.oneCount) ∧
    (∀ x ∈ es', x.2.height = e.2.height) ∧
    (es'.map (·.1.num)).sum = ((e :: rest).map (·.1.num)).sum + delta ∧
    (es'.map (·.1.ones)).sum = ((e :: rest).map (·.1.ones)).sum ∧
    toBits.toBitsList es' = toBits.toBitsList (e :: rest) ++ List.replicate delta false := by
  induction rest generalizing e with
  | nil =>
    have he := hall e List.mem_cons_self
    have hr := hrec e List.mem_cons_self
    simp only [addTrailingZerosM.addTrailingZerosListM, TimeM.ret_bind, TimeM.ret_pure,
      List.length_singleton, List.mem_singleton, forall_eq, mkEntry_num, mkEntry_ones, mkEntry_snd,
      List.map_singleton, List.sum_singleton, toBitsList_cons, toBitsList_nil, List.append_nil,
      true_and, and_true]
    refine ⟨hr.1, hr.2.1, ?_, ?_, hr.2.2.2.2⟩
    · rw [hr.2.2.1, he.2.1]
    · rw [hr.2.2.2.1, he.2.2]
  | cons nxt tl ih =>
    have he := hall e List.mem_cons_self
    have hnxt_h : nxt.2.height = e.2.height :=
      hconst nxt (List.mem_cons_of_mem _ List.mem_cons_self)
    have hsub := ih nxt
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      (fun x hx => (hconst x (List.mem_cons_of_mem _ hx)).trans hnxt_h.symm)
      (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
    simp only [addTrailingZerosM.addTrailingZerosListM, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨by simp [hsub.1], ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact he
      · exact hsub.2.1 x hx'
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · exact (hsub.2.2.1 x hx').trans hnxt_h
    · simp only [List.map_cons, List.sum_cons, hsub.2.2.2.1, Nat.add_assoc]
    · simp only [List.map_cons, List.sum_cons, hsub.2.2.2.2.1]
    · simp only [toBitsList_cons, hsub.2.2.2.2.2, List.append_assoc]

theorem addTrailingZerosM_occupied {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : Occupied m l t) (delta : ℕ) :
    let t' := (addTrailingZerosM t delta).ret
    Occupied m l t' ∧ t'.height = t.height ∧ t'.bitLen = t.bitLen + delta ∧
      t'.oneCount = t.oneCount ∧ t'.toBits = t.toBits ++ List.replicate delta false := by
  match t with
  | leaf len ones =>
    rw [occupied_leaf_iff] at h
    dsimp only [addTrailingZerosM]
    rw [occupied_leaf_iff]
    refine ⟨⟨⟨h.1.1, fun p hp => ⟨(h.1.2.1 p hp).1, by have := (h.1.2.1 p hp).2; omega⟩, h.1.2.2⟩,
      h.2⟩, rfl, rfl, rfl, ?_⟩
    simp only [toBits_leaf]
    have happ := sparseLeafToBits_append h.1.2.1 (len₂ := delta) (ones₂ := []) (by simp)
    simpa using happ.symm
  | node [] =>
    rw [occupied_node_iff] at h
    simp at h; omega
  | node (e₀ :: rest) =>
    rw [occupied_node_iff] at h
    have hne : e₀ :: rest ≠ [] := List.cons_ne_nil _ _
    have hsub := addTrailingZerosListM_spec e₀ rest delta h.2.2.1
      (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
      (fun x hx => addTrailingZerosM_occupied hm (h.2.2.1 x hx).1 delta)
    have hret : (addTrailingZerosM (node (e₀ :: rest)) delta).ret =
        node (addTrailingZerosM.addTrailingZerosListM (e₀ :: rest) delta).ret := rfl
    dsimp only
    rw [hret]
    set es' := (addTrailingZerosM.addTrailingZerosListM (e₀ :: rest) delta).ret
    have hne' : es' ≠ [] := by intro h0; rw [h0] at hsub; simp at hsub
    have hht1 : (node (e₀ :: rest)).height = e₀.2.height + 1 :=
      height_node_of_const hne (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
    have hht2 : (node es').height = e₀.2.height + 1 := height_node_of_const hne' hsub.2.2.1
    rw [occupied_node_iff]
    refine ⟨⟨by rw [hsub.1]; exact h.1, by rw [hsub.1]; exact h.2.1, hsub.2.1,
      fun a ha b hb => (hsub.2.2.1 a ha).trans (hsub.2.2.1 b hb).symm⟩,
      by rw [hht1, hht2], hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩
termination_by t
decreasing_by exact sizeOf_child_lt hx

theorem addTrailingZerosM_rootValid {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : RootValid m l t) (delta : ℕ) :
    let t' := (addTrailingZerosM t delta).ret
    RootValid m l t' ∧ t'.height = t.height ∧ t'.bitLen = t.bitLen + delta ∧
      t'.oneCount = t.oneCount ∧ t'.toBits = t.toBits ++ List.replicate delta false := by
  cases t with
  | leaf len ones =>
    dsimp only [addTrailingZerosM]
    refine ⟨⟨h.1, fun p hp => ⟨(h.2.1 p hp).1, by have := (h.2.1 p hp).2; omega⟩, h.2.2⟩,
      rfl, rfl, rfl, ?_⟩
    simp only [toBits_leaf]
    have happ := sparseLeafToBits_append h.2.1 (len₂ := delta) (ones₂ := []) (by simp)
    simpa using happ.symm
  | node entries =>
    cases entries with
    | nil => exact absurd rfl h.node_ne_nil
    | cons e₀ rest =>
      have hne : e₀ :: rest ≠ [] := List.cons_ne_nil _ _
      have hsub := addTrailingZerosListM_spec e₀ rest delta h.2.2.1
        (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
        (fun x hx => addTrailingZerosM_occupied hm (h.2.2.1 x hx).1 delta)
      have hret : (addTrailingZerosM (node (e₀ :: rest)) delta).ret =
          node (addTrailingZerosM.addTrailingZerosListM (e₀ :: rest) delta).ret := rfl
      dsimp only
      rw [hret]
      set es' := (addTrailingZerosM.addTrailingZerosListM (e₀ :: rest) delta).ret
      have hne' : es' ≠ [] := by intro h0; rw [h0] at hsub; simp at hsub
      have hht1 : (node (e₀ :: rest)).height = e₀.2.height + 1 :=
        height_node_of_const hne (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
      have hht2 : (node es').height = e₀.2.height + 1 := height_node_of_const hne' hsub.2.2.1
      refine ⟨⟨by rw [hsub.1]; exact h.1, by rw [hsub.1]; exact h.2.1, hsub.2.1,
        fun a ha b hb => (hsub.2.2.1 a ha).trans (hsub.2.2.1 b hb).symm⟩,
        by rw [hht1, hht2], hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩

/-- Exact functional correctness and invariant preservation of `ensureCapacityM`. -/
theorem ensureCapacityM_spec {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : RootValid m l t) (pos : ℕ) :
    let t' := (ensureCapacityM t pos).ret
    RootValid m l t' ∧ t'.height = t.height ∧ t'.oneCount = t.oneCount ∧
      pos ≤ t'.bitLen ∧ t'.toBits = bvEnsureCapacity t.toBits pos := by
  dsimp only [ensureCapacityM, TimeM.ret_bind]
  by_cases hle : pos ≤ t.bitLen
  · simp only [hle, ↓reduceIte, TimeM.ret_pure, true_and]
    have hlen : t.toBits.length = t.bitLen := h.toBits_length
    exact ⟨h, (bvEnsureCapacity_of_le (by omega)).symm⟩
  · simp only [hle, ↓reduceIte]
    have hsub := addTrailingZerosM_rootValid hm h (pos - t.bitLen)
    have hlen : t.toBits.length = t.bitLen := h.toBits_length
    refine ⟨hsub.1, hsub.2.1, hsub.2.2.2.1, by omega, ?_⟩
    rw [hsub.2.2.2.2, bvEnsureCapacity_eq_append, hlen]

private theorem addTrailingZerosListM_time (e : Entry) (rest : List Entry) (delta B : ℕ)
    (hrec : ∀ x ∈ e :: rest, (addTrailingZerosM x.2 delta).time ≤ B) :
    (addTrailingZerosM.addTrailingZerosListM (e :: rest) delta).time ≤ (e :: rest).length + B := by
  induction rest generalizing e with
  | nil =>
    simp only [addTrailingZerosM.addTrailingZerosListM, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, List.length_singleton]
    have := hrec e List.mem_cons_self; omega
  | cons nxt tl ih =>
    simp only [addTrailingZerosM.addTrailingZerosListM, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, List.length_cons]
    have hsub := ih nxt (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons] at hsub
    omega

theorem addTrailingZerosM_time_le {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : RootValid m l t) (delta : ℕ) :
    (addTrailingZerosM t delta).time ≤ (m + 1) * t.height := by
  match t with
  | leaf len ones => simp [addTrailingZerosM]
  | node [] => exact absurd rfl h.node_ne_nil
  | node (e₀ :: rest) =>
    have htime : (addTrailingZerosM (node (e₀ :: rest)) delta).time =
        (addTrailingZerosM.addTrailingZerosListM (e₀ :: rest) delta).time := by
      simp [addTrailingZerosM]
    rw [htime]
    have hsub := addTrailingZerosListM_time e₀ rest delta
      ((m + 1) * ((node (e₀ :: rest)).height - 1))
      (fun x hx => by
        have ht := addTrailingZerosM_time_le hm ((h.2.2.1 x hx).1.rootValid hm) delta
        have hh := h.child_height hx
        have : x.2.height = (node (e₀ :: rest)).height - 1 := by omega
        rwa [← this])
    have hh : (node (e₀ :: rest)).height = ((node (e₀ :: rest)).height - 1) + 1 := by
      have := height_pos (node (e₀ :: rest)); omega
    have hmul : (m + 1) * (node (e₀ :: rest)).height =
        (m + 1) * ((node (e₀ :: rest)).height - 1) + (m + 1) := by
      conv_lhs => rw [hh, Nat.mul_add, Nat.mul_one]
    have hlen := h.2.1
    omega
termination_by t
decreasing_by exact sizeOf_child_lt hx

/-- Worst-case `O(height)` time bound for `ensureCapacityM`. -/
theorem ensureCapacityM_time_le {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : RootValid m l t) (pos : ℕ) :
    (ensureCapacityM t pos).time ≤ (m + 1) * t.height + 1 := by
  unfold ensureCapacityM
  simp only [TimeM.time_bind, TimeM.time_tick]
  by_cases hle : pos ≤ t.bitLen
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    have := addTrailingZerosM_time_le hm h (pos - t.bitLen); omega

end SparseBVTree

end Papers.arxiv_2308_11734
