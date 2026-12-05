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
# Dense Dynamic B+-Tree Bit-Vector (Prezza 2017)

This module formalizes the explicit (dense-leaf) variant of Prezza's (2017) dynamic bit-vector
B+-tree described in Section 2.2 (`main.tex:346-446`, Figure 2) and used for the baseline
Algorithm 3 and Theorem 1 (`main.tex:590-598`) of Brito et al. (`arXiv:2308.11734`):
- Leaves store raw bit lists `List Bool` of length at most `l` (and at least `⌈l/2⌉` on non-root
  leaves).
- Internal nodes store `(SubtreeMeta, child)` entries with branching factor in `[⌈m/2⌉, m]`
  (`≥ 2` at the root).
- Queries (`accessM`, `rank1M`, `select1M`) and in-place bit updates (`updateM`) run in
  `O(height) = O(log τ)` worst-case time.
- Appending trailing zeros via `ensureCapacityM` preserves `RootValid` and satisfies an explicit
  potential-function amortized bound (`≤ 1` amortized tick per call once potential
  `Φ(t) = C * (log₂ τ + 1) * (τ - t.bitLen)` is accounted for, formalizing `main.tex:596`).

## Main definitions

- `DenseBVTree`: concrete dense Prezza dynamic B+-tree with explicit `List Bool` leaves.
- `DenseBVTree.Occupied`, `DenseBVTree.RootValid`: B+-tree balance and occupancy invariants.
- `DenseBVTree.accessM`, `DenseBVTree.rank1M`, `DenseBVTree.select1M`, `DenseBVTree.updateM`,
  `DenseBVTree.appendZeroM`, `DenseBVTree.ensureCapacityM`: timed dynamic bit-vector operations.

## Main results

- `DenseBVTree.RootValid.height_le_log`: logarithmic height bound `height ≤ log₂ τ + 1`.
- `DenseBVTree.accessM_spec`, `DenseBVTree.rank1M_spec`, `DenseBVTree.select1M_spec`,
  `DenseBVTree.updateM_spec`: exact correctness and `O(log τ)` worst-case time bounds.
- `DenseBVTree.ensureCapacityM_spec`, `DenseBVTree.ensureCapacityM_amortized`: correctness and
  amortized potential bound for capacity growth.
- `DenseBVTree.figure2_witness`: non-degenerate witness verifying the 40-bit tree of Figure 2
  (`fig:dynamicbv`, `main.tex:362-399`).
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

/-- Concrete dense dynamic bit-vector B+-tree (Prezza 2017; Section 2.2, `main.tex:401-408`):
leaves store explicit bit sequences `List Bool`, and internal nodes store `(SubtreeMeta, child)`
entries with `num` (subtree bit length) and `ones` (subtree `1`-bit count). -/
inductive DenseBVTree where
  | leaf (bits : List Bool) : DenseBVTree
  | node (entries : List (SubtreeMeta × DenseBVTree)) : DenseBVTree

namespace DenseBVTree

/-- An internal-node entry storing subtree metadata `(num, ones)` and child pointer. -/
abbrev Entry := SubtreeMeta × DenseBVTree

/-- Empty dense bit-vector of length `0`. -/
@[expose] def empty : DenseBVTree := leaf []

/-- Denotation as a flat bit-vector (`List Bool`). -/
@[expose] def toBits : DenseBVTree → List Bool
  | leaf bits => bits
  | node entries => toBitsList entries
where
  /-- Concatenate the flat bit-vectors of a list of child entries. -/
  toBitsList : List Entry → List Bool
    | [] => []
    | e :: rest => toBits e.2 ++ toBitsList rest

/-- Total bit length stored in the tree. -/
@[expose] def bitLen : DenseBVTree → ℕ
  | leaf bits => bits.length
  | node entries => (entries.map (·.1.num)).sum

/-- Total number of `1`-bits stored in the tree. -/
@[expose] def oneCount : DenseBVTree → ℕ
  | leaf bits => bvOneCount bits
  | node entries => (entries.map (·.1.ones)).sum

/-- Construct a parent entry caching `(bitLen, oneCount)` of a subtree. -/
@[expose] def mkEntry (t : DenseBVTree) : Entry :=
  (⟨t.bitLen, t.oneCount⟩, t)

/-- Tree height (leaves have height `1`). -/
@[expose] def height : DenseBVTree → ℕ
  | leaf _ => 1
  | node entries => heightList entries + 1
where
  /-- Maximum height across a list of child entries. -/
  heightList : List Entry → ℕ
    | [] => 0
    | e :: rest => max (height e.2) (heightList rest)

theorem sizeOf_child_lt {e : Entry} {es : List Entry} (h : e ∈ es) :
    sizeOf e.2 < sizeOf (node es) := by
  have h1 : sizeOf e < sizeOf es := by
    induction es with
    | nil => cases h
    | cons x xs ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h'
      · simp +arith
      · have := ih h'; simp +arith; omega
  have h2 : sizeOf e.2 < sizeOf e := by cases e; simp +arith
  have h3 : sizeOf es < sizeOf (node es) := by simp +arith
  omega

theorem toBitsList_nil : toBits.toBitsList [] = [] := rfl
theorem toBitsList_cons (e : Entry) (rest : List Entry) :
    toBits.toBitsList (e :: rest) = e.2.toBits ++ toBits.toBitsList rest := rfl

theorem toBitsList_append (es₁ es₂ : List Entry) :
    toBits.toBitsList (es₁ ++ es₂) = toBits.toBitsList es₁ ++ toBits.toBitsList es₂ := by
  induction es₁ with
  | nil => rfl
  | cons e rest ih => simp [toBitsList_cons, ih, List.append_assoc]

theorem height_leaf (bits : List Bool) : (leaf bits).height = 1 := rfl

theorem height_pos : ∀ t : DenseBVTree, 1 ≤ t.height
  | leaf _ => le_rfl
  | node _ => Nat.le_add_left 1 _

theorem height_node_of_const {es : List Entry} (hne : es ≠ []) {h : ℕ}
    (hall : ∀ e ∈ es, e.2.height = h) : (node es).height = h + 1 := by
  suffices height.heightList es = h by simp [height, this]
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [height.heightList, hall e List.mem_cons_self]
      omega
    | cons e₂ tl =>
      change max e.2.height (height.heightList (e₂ :: tl)) = h
      rw [hall e List.mem_cons_self,
        ih (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem _ hx)), max_self]

/-! ### Balance and Occupancy Invariants -/

/-- Non-root dense B+-tree invariant: leaves hold `[⌈l/2⌉, l]` bits, internal nodes hold
`[⌈m/2⌉, m]` children of equal height with exact cached `(num, ones)` metadata. -/
@[expose] def Occupied (m l : ℕ) : DenseBVTree → Prop
  | leaf bits => (l + 1) / 2 ≤ bits.length ∧ bits.length ≤ l
  | node entries =>
    (m + 1) / 2 ≤ entries.length ∧ entries.length ≤ m ∧
    (∀ e ∈ entries, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.2.height = e₂.2.height)
termination_by t => t
decreasing_by exact sizeOf_child_lt ‹_›

/-- Root invariant for a dense B+-tree: a root leaf may hold `≤ l` bits (including empty);
a root internal node holds `[2, m]` `Occupied` children of equal height. -/
@[expose] def RootValid (m l : ℕ) : DenseBVTree → Prop
  | leaf bits => bits.length ≤ l
  | node entries =>
    2 ≤ entries.length ∧ entries.length ≤ m ∧
    (∀ e ∈ entries, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.2.height = e₂.2.height)

theorem occupied_leaf_iff {m l : ℕ} {bits : List Bool} :
    Occupied m l (leaf bits) ↔ (l + 1) / 2 ≤ bits.length ∧ bits.length ≤ l := by
  rw [Occupied]

theorem occupied_node_iff {m l : ℕ} {entries : List Entry} :
    Occupied m l (node entries) ↔
      (m + 1) / 2 ≤ entries.length ∧ entries.length ≤ m ∧
      (∀ e ∈ entries, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
      (∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.2.height = e₂.2.height) := by
  rw [Occupied]

theorem rootValid_empty (m l : ℕ) : RootValid m l empty := by
  simp [RootValid, empty]

theorem Occupied.rootValid {m l : ℕ} (hm : 3 ≤ m) {t : DenseBVTree} (h : Occupied m l t) :
    RootValid m l t := by
  cases t with
  | leaf bits => rw [occupied_leaf_iff] at h; exact h.2
  | node es =>
    rw [occupied_node_iff] at h
    exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem list_sum_eq_toBits_length (es : List Entry)
    (h : ∀ e ∈ es, e.2.toBits.length = e.2.bitLen ∧ e.1.num = e.2.bitLen) :
    (toBits.toBitsList es).length = (es.map (·.1.num)).sum := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    simp only [toBitsList_cons, List.length_append, List.map_cons, List.sum_cons, he.1, ← he.2]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_sum_eq_toBits_ones (es : List Entry)
    (h : ∀ e ∈ es, bvOneCount e.2.toBits = e.2.oneCount ∧ e.1.ones = e.2.oneCount) :
    bvOneCount (toBits.toBitsList es) = (es.map (·.1.ones)).sum := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    simp only [toBitsList_cons, bvOneCount_append, List.map_cons, List.sum_cons, he.1, ← he.2]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem Occupied.toBits_length {m l : ℕ} {t : DenseBVTree} (h : Occupied m l t) :
    t.toBits.length = t.bitLen := by
  match t with
  | leaf bits => rfl
  | node es =>
    rw [occupied_node_iff] at h
    exact list_sum_eq_toBits_length es
      (fun e he => ⟨(h.2.2.1 e he).1.toBits_length, (h.2.2.1 e he).2.1⟩)
termination_by t
decreasing_by exact sizeOf_child_lt he

theorem Occupied.bvOneCount_toBits {m l : ℕ} {t : DenseBVTree} (h : Occupied m l t) :
    bvOneCount t.toBits = t.oneCount := by
  match t with
  | leaf bits => rfl
  | node es =>
    rw [occupied_node_iff] at h
    exact list_sum_eq_toBits_ones es
      (fun e he => ⟨(h.2.2.1 e he).1.bvOneCount_toBits, (h.2.2.1 e he).2.2⟩)
termination_by t
decreasing_by exact sizeOf_child_lt he

theorem RootValid.toBits_length {m l : ℕ} {t : DenseBVTree} (h : RootValid m l t) :
    t.toBits.length = t.bitLen := by
  cases t with
  | leaf bits => rfl
  | node es =>
    exact list_sum_eq_toBits_length es
      (fun e he => ⟨(h.2.2.1 e he).1.toBits_length, (h.2.2.1 e he).2.1⟩)

theorem RootValid.bvOneCount_toBits {m l : ℕ} {t : DenseBVTree} (h : RootValid m l t) :
    bvOneCount t.toBits = t.oneCount := by
  cases t with
  | leaf bits => rfl
  | node es =>
    exact list_sum_eq_toBits_ones es
      (fun e he => ⟨(h.2.2.1 e he).1.bvOneCount_toBits, (h.2.2.1 e he).2.2⟩)

private theorem length_mul_le_sum {α : Type*} (f : α → ℕ) (xs : List α) (c : ℕ)
    (h : ∀ x ∈ xs, c ≤ f x) : xs.length * c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem Occupied.pow_height_le_bitLen {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : Occupied m l t) : 2 ^ (t.height - 1) ≤ t.bitLen := by
  match t with
  | leaf bits =>
    rw [occupied_leaf_iff] at h
    simp only [height_leaf, Nat.sub_self, Nat.pow_zero, bitLen]
    omega
  | node es =>
    rw [occupied_node_iff] at h
    have hne : es ≠ [] := by intro h0; subst h0; simp at h; omega
    obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
    have hht : (node es).height = e₀.2.height + 1 :=
      height_node_of_const hne (fun e he => h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self))
    have hge : ∀ e ∈ es, 2 ^ (e₀.2.height - 1) ≤ e.1.num := by
      intro e he
      have hc := h.2.2.1 e he
      have heq := h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self)
      have hsub := hc.1.pow_height_le_bitLen hm hl
      rw [heq] at hsub
      rw [hc.2.1]; exact hsub
    have hsum := length_mul_le_sum (fun e : Entry => e.1.num) es (2 ^ (e₀.2.height - 1)) hge
    have hpos : 1 ≤ e₀.2.height := height_pos e₀.2
    have hexp : 2 ^ ((node es).height - 1) = 2 * 2 ^ (e₀.2.height - 1) := by
      rw [hht, Nat.add_sub_cancel]
      have h1 : e₀.2.height = (e₀.2.height - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 * 2 ^ (e₀.2.height - 1) ≤ es.length * 2 ^ (e₀.2.height - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hexp]
    exact h2.trans hsum
termination_by t
decreasing_by exact sizeOf_child_lt he

/-- Logarithmic height bound for dense Prezza B+-trees (`main.tex:401-405,595`):
when `t.bitLen ≤ τ`, `t.height ≤ Nat.log 2 τ + 1`. -/
theorem RootValid.height_le_log {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : RootValid m l t) (hτ : t.bitLen ≤ τ) :
    t.height ≤ Nat.log 2 τ + 1 := by
  cases t with
  | leaf bits => simp [height_leaf]
  | node es =>
    have hne : es ≠ [] := by intro h0; subst h0; simp [RootValid] at h
    obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
    have hht : (node es).height = e₀.2.height + 1 :=
      height_node_of_const hne (fun e he => h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self))
    have hge : ∀ e ∈ es, 2 ^ (e₀.2.height - 1) ≤ e.1.num := by
      intro e he
      have hc := h.2.2.1 e he
      have heq := h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self)
      have hsub := hc.1.pow_height_le_bitLen hm hl
      rw [heq] at hsub
      rw [hc.2.1]; exact hsub
    have hsum := length_mul_le_sum (fun e : Entry => e.1.num) es (2 ^ (e₀.2.height - 1)) hge
    have hpos : 1 ≤ e₀.2.height := height_pos e₀.2
    have hpow : 2 ^ ((node es).height - 1) ≤ τ := by
      have hexp : 2 ^ ((node es).height - 1) = 2 * 2 ^ (e₀.2.height - 1) := by
        rw [hht, Nat.add_sub_cancel]
        have h1 : e₀.2.height = (e₀.2.height - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
      have h2 : 2 * 2 ^ (e₀.2.height - 1) ≤ es.length * 2 ^ (e₀.2.height - 1) :=
        Nat.mul_le_mul_right _ h.1
      exact (hexp.le.trans (h2.trans hsum)).trans hτ
    have hτ_pos : τ ≠ 0 := by
      have : 1 ≤ 2 ^ ((node es).height - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hlog : (node es).height - 1 ≤ Nat.log 2 τ :=
      (Nat.le_log_iff_pow_le (by omega) hτ_pos).mpr hpow
    omega

/-! ### Queries: `accessM`, `rank1M`, `select1M` -/

/-- Timed 1-indexed `access(B, i)` on a dense B+-tree (`main.tex:413-417`). -/
@[expose] def accessM : DenseBVTree → ℕ → TimeM ℕ Bool
  | leaf bits, i => ⟨bvAccess bits i, bits.length + 1⟩
  | node entries, i => go entries i
where
  /-- Linear scan over internal-node child entries for `accessM`. -/
  go : List Entry → ℕ → TimeM ℕ Bool
    | [], _ => ⟨false, 1⟩
    | e :: rest, i => do
      TimeM.tick 1
      if i ≤ e.1.num then accessM e.2 i else go rest (i - e.1.num)

/-- Timed 1-indexed `rank₁(B, i)` on a dense B+-tree (`main.tex:419-421`). -/
@[expose] def rank1M : DenseBVTree → ℕ → TimeM ℕ ℕ
  | leaf bits, i => ⟨bvRank1 bits i, bits.length + 1⟩
  | node entries, i => go entries i 0
where
  /-- Linear scan over internal-node child entries accumulating `1`-counts for `rank1M`. -/
  go : List Entry → ℕ → ℕ → TimeM ℕ ℕ
    | [], _, acc => ⟨acc, 1⟩
    | e :: rest, i, acc => do
      TimeM.tick 1
      if i ≤ e.1.num then
        let r ← rank1M e.2 i
        pure (acc + r)
      else
        go rest (i - e.1.num) (acc + e.1.ones)

/-- Timed 1-indexed `select₁(B, j)` on a dense B+-tree (`main.tex:422-424`). -/
@[expose] def select1M : DenseBVTree → ℕ → TimeM ℕ ℕ
  | leaf bits, j => ⟨bvSelect1 bits j, bits.length + 1⟩
  | node entries, j => go entries j 0
where
  /-- Linear scan over internal-node child entries accumulating bit offsets for `select1M`. -/
  go : List Entry → ℕ → ℕ → TimeM ℕ ℕ
    | [], _, acc => ⟨acc, 1⟩
    | e :: rest, j, acc => do
      TimeM.tick 1
      if j ≤ e.1.ones then
        let p ← select1M e.2 j
        pure (acc + p)
      else
        go rest (j - e.1.ones) (acc + e.1.num)

private theorem rootValid_node_child_height {m l : ℕ} {es : List Entry}
    (h : RootValid m l (node es)) :
    ∃ h0, (node es).height = h0 + 1 ∧ ∀ e ∈ es, e.2.height = h0 := by
  have hne : es ≠ [] := by intro h0; subst h0; simp [RootValid] at h
  obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
  have hch : ∀ e ∈ es, e.2.height = e₀.2.height :=
    fun e he => h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self)
  exact ⟨e₀.2.height, height_node_of_const hne hch, hch⟩

private theorem occupied_node_child_height {m l : ℕ} (hm : 3 ≤ m) {es : List Entry}
    (h : Occupied m l (node es)) :
    ∃ h0, (node es).height = h0 + 1 ∧ ∀ e ∈ es, e.2.height = h0 :=
  rootValid_node_child_height (h.rootValid hm)

private theorem accessM_go_spec {m l : ℕ} (es : List Entry) (i : ℕ)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount)
    (hrec : ∀ e ∈ es, ∀ k, (accessM e.2 k).ret = bvAccess e.2.toBits k ∧
      (accessM e.2 k).time ≤ (m + l + 2) * e.2.height)
    {h0 : ℕ} (hht : ∀ e ∈ es, e.2.height = h0) :
    (accessM.go es i).ret = bvAccess (toBits.toBitsList es) i ∧
    (accessM.go es i).time ≤ es.length + 1 + (m + l + 2) * h0 := by
  induction es generalizing i with
  | nil => simp [accessM.go, toBitsList_nil, bvAccess_nil]
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have he_len : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2.1]
    unfold accessM.go
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons, toBitsList_cons]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte]
      have hr := hrec e List.mem_cons_self i
      have hhe := hht e List.mem_cons_self
      rw [hhe] at hr
      refine ⟨?_, by omega⟩
      rw [hr.1, bvAccess_append_left (by omega)]
    · simp only [hle, ↓reduceIte]
      have hsub := ih (i - e.1.num) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
        (fun x hx => hht x (List.mem_cons_of_mem _ hx))
      refine ⟨?_, by omega⟩
      rw [hsub.1, bvAccess_append_right (by omega), he_len]

private theorem accessM_occupied_spec {m l : ℕ} (hm : 3 ≤ m) {t : DenseBVTree}
    (h : Occupied m l t) (i : ℕ) :
    (accessM t i).ret = bvAccess t.toBits i ∧ (accessM t i).time ≤ (m + l + 2) * t.height := by
  match t with
  | leaf bits =>
    rw [occupied_leaf_iff] at h
    simp only [accessM, toBits, height_leaf, Nat.mul_one, true_and]
    omega
  | node es =>
    obtain ⟨h0, hht, hch⟩ := occupied_node_child_height hm h
    rw [occupied_node_iff] at h
    have hgo := accessM_go_spec es i h.2.2.1
      (fun e he k => accessM_occupied_spec hm (h.2.2.1 e he).1 k) hch
    unfold accessM
    refine ⟨hgo.1, ?_⟩
    rw [hht, Nat.mul_add, Nat.mul_one]
    have := h.2.1; omega
termination_by t
decreasing_by exact sizeOf_child_lt he

/-- Correctness and `O(log τ)` time bound of `accessM` on a dense B+-tree. -/
theorem accessM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : RootValid m l t) (hτ : t.bitLen ≤ τ) (i : ℕ) :
    (accessM t i).ret = bvAccess t.toBits i ∧
    (accessM t i).time ≤ (m + l + 2) * (Nat.log 2 τ + 1) := by
  have hbound : (accessM t i).ret = bvAccess t.toBits i ∧
      (accessM t i).time ≤ (m + l + 2) * t.height := by
    cases t with
    | leaf bits =>
      simp only [accessM, toBits, height_leaf, Nat.mul_one, true_and]
      have := h; simp [RootValid] at this; omega
    | node es =>
      obtain ⟨h0, hht, hch⟩ := rootValid_node_child_height h
      have hgo := accessM_go_spec es i h.2.2.1
        (fun e he k => accessM_occupied_spec hm (h.2.2.1 e he).1 k) hch
      unfold accessM
      refine ⟨hgo.1, ?_⟩
      rw [hht, Nat.mul_add, Nat.mul_one]
      have := h.2.1; omega
  exact ⟨hbound.1, hbound.2.trans (Nat.mul_le_mul_left _ (h.height_le_log hm hl hτ))⟩

private theorem rank1M_go_spec {m l : ℕ} (es : List Entry) (i acc : ℕ)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount)
    (hrec : ∀ e ∈ es, ∀ k, (rank1M e.2 k).ret = bvRank1 e.2.toBits k ∧
      (rank1M e.2 k).time ≤ (m + l + 2) * e.2.height)
    {h0 : ℕ} (hht : ∀ e ∈ es, e.2.height = h0) :
    (rank1M.go es i acc).ret = acc + bvRank1 (toBits.toBitsList es) i ∧
    (rank1M.go es i acc).time ≤ es.length + 1 + (m + l + 2) * h0 := by
  induction es generalizing i acc with
  | nil => simp [rank1M.go, toBitsList_nil, bvRank1_nil]
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have he_len : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2.1]
    have he_ones : bvOneCount e.2.toBits = e.1.ones := by rw [he.1.bvOneCount_toBits, ← he.2.2]
    unfold rank1M.go
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons, toBitsList_cons]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
      have hr := hrec e List.mem_cons_self i
      have hhe := hht e List.mem_cons_self
      rw [hhe] at hr
      refine ⟨?_, by omega⟩
      rw [hr.1, bvRank1_append_left (by omega)]
    · simp only [hle, ↓reduceIte]
      have hsub := ih (i - e.1.num) (acc + e.1.ones)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
        (fun x hx => hht x (List.mem_cons_of_mem _ hx))
      refine ⟨?_, by omega⟩
      rw [hsub.1, bvRank1_append_right (by omega), he_len, he_ones, Nat.add_assoc]

private theorem rank1M_occupied_spec {m l : ℕ} (hm : 3 ≤ m) {t : DenseBVTree}
    (h : Occupied m l t) (i : ℕ) :
    (rank1M t i).ret = bvRank1 t.toBits i ∧ (rank1M t i).time ≤ (m + l + 2) * t.height := by
  match t with
  | leaf bits =>
    rw [occupied_leaf_iff] at h
    simp only [rank1M, toBits, height_leaf, Nat.mul_one, true_and]
    omega
  | node es =>
    obtain ⟨h0, hht, hch⟩ := occupied_node_child_height hm h
    rw [occupied_node_iff] at h
    have hgo := rank1M_go_spec es i 0 h.2.2.1
      (fun e he k => rank1M_occupied_spec hm (h.2.2.1 e he).1 k) hch
    unfold rank1M
    refine ⟨by simpa [toBits] using hgo.1, ?_⟩
    rw [hht, Nat.mul_add, Nat.mul_one]
    have := h.2.1; omega
termination_by t
decreasing_by exact sizeOf_child_lt he

/-- Correctness and `O(log τ)` time bound of `rank1M` on a dense B+-tree. -/
theorem rank1M_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : RootValid m l t) (hτ : t.bitLen ≤ τ) (i : ℕ) :
    (rank1M t i).ret = bvRank1 t.toBits i ∧
    (rank1M t i).time ≤ (m + l + 2) * (Nat.log 2 τ + 1) := by
  have hbound : (rank1M t i).ret = bvRank1 t.toBits i ∧
      (rank1M t i).time ≤ (m + l + 2) * t.height := by
    cases t with
    | leaf bits =>
      simp only [rank1M, toBits, height_leaf, Nat.mul_one, true_and]
      have := h; simp [RootValid] at this; omega
    | node es =>
      obtain ⟨h0, hht, hch⟩ := rootValid_node_child_height h
      have hgo := rank1M_go_spec es i 0 h.2.2.1
        (fun e he k => rank1M_occupied_spec hm (h.2.2.1 e he).1 k) hch
      unfold rank1M
      refine ⟨by simpa [toBits] using hgo.1, ?_⟩
      rw [hht, Nat.mul_add, Nat.mul_one]
      have := h.2.1; omega
  exact ⟨hbound.1, hbound.2.trans (Nat.mul_le_mul_left _ (h.height_le_log hm hl hτ))⟩

private theorem select1M_go_spec {m l : ℕ} (es : List Entry) (j acc : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ (es.map (·.1.ones)).sum)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount)
    (hrec : ∀ e ∈ es, ∀ k, 1 ≤ k → k ≤ e.2.oneCount →
      (select1M e.2 k).ret = bvSelect1 e.2.toBits k ∧
      (select1M e.2 k).time ≤ (m + l + 2) * e.2.height)
    {h0 : ℕ} (hht : ∀ e ∈ es, e.2.height = h0) :
    (select1M.go es j acc).ret = acc + bvSelect1 (toBits.toBitsList es) j ∧
    (select1M.go es j acc).time ≤ es.length + 1 + (m + l + 2) * h0 := by
  induction es generalizing j acc with
  | nil => simp at hj2; omega
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have he_len : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2.1]
    have he_ones : bvOneCount e.2.toBits = e.1.ones := by rw [he.1.bvOneCount_toBits, ← he.2.2]
    unfold select1M.go
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons, toBitsList_cons]
    by_cases hle : j ≤ e.1.ones
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
      have hr := hrec e List.mem_cons_self j hj1 (by rw [← he.2.2]; exact hle)
      have hhe := hht e List.mem_cons_self
      rw [hhe] at hr
      refine ⟨?_, by omega⟩
      rw [hr.1, bvSelect1_append_left hj1 (by omega)]
    · simp only [hle, ↓reduceIte]
      simp only [List.map_cons, List.sum_cons] at hj2
      have hsub := ih (j - e.1.ones) (acc + e.1.num) (by omega) (by omega)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
        (fun x hx => hht x (List.mem_cons_of_mem _ hx))
      have hrest_ones : bvOneCount (toBits.toBitsList rest) = (rest.map (·.1.ones)).sum :=
        list_sum_eq_toBits_ones rest
          (fun x hx => ⟨(hall x (List.mem_cons_of_mem _ hx)).1.bvOneCount_toBits,
            (hall x (List.mem_cons_of_mem _ hx)).2.2⟩)
      refine ⟨?_, by omega⟩
      rw [bvSelect1_append_right (by omega) (by omega),
        he_len, he_ones, ← Nat.add_assoc, hsub.1]

private theorem select1M_occupied_spec {m l : ℕ} {t : DenseBVTree} (h : Occupied m l t)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ t.oneCount) :
    (select1M t j).ret = bvSelect1 t.toBits j ∧
    (select1M t j).time ≤ (m + l + 2) * t.height := by
  match t with
  | leaf bits =>
    rw [occupied_leaf_iff] at h
    simp only [select1M, toBits, height_leaf, Nat.mul_one, true_and]
    omega
  | node es =>
    rw [occupied_node_iff] at h
    have hne : es ≠ [] := by intro h0; subst h0; simp [oneCount] at hj2; omega
    obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
    have hht : (node es).height = e₀.2.height + 1 :=
      height_node_of_const hne (fun e he => h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self))
    have hgo := select1M_go_spec es j 0 hj1 hj2 h.2.2.1
      (fun e he k hk1 hk2 => select1M_occupied_spec (h.2.2.1 e he).1 hk1 hk2)
      (h0 := e₀.2.height) (fun e he => h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self))
    unfold select1M
    refine ⟨by simpa [toBits] using hgo.1, ?_⟩
    rw [hht, Nat.mul_add, Nat.mul_one]
    have := h.2.1; omega
termination_by t
decreasing_by exact sizeOf_child_lt he

/-- Correctness and `O(log τ)` time bound of `select1M` on a dense B+-tree. -/
theorem select1M_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : RootValid m l t) (hτ : t.bitLen ≤ τ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ t.oneCount) :
    (select1M t j).ret = bvSelect1 t.toBits j ∧
    (select1M t j).time ≤ (m + l + 2) * (Nat.log 2 τ + 1) := by
  have hbound : (select1M t j).ret = bvSelect1 t.toBits j ∧
      (select1M t j).time ≤ (m + l + 2) * t.height := by
    cases t with
    | leaf bits =>
      simp only [select1M, toBits, height_leaf, Nat.mul_one, true_and]
      have := h; simp [RootValid] at this; omega
    | node es =>
      obtain ⟨h0, hht, hch⟩ := rootValid_node_child_height h
      have hgo := select1M_go_spec es j 0 hj1 hj2 h.2.2.1
        (fun e he k hk1 hk2 => select1M_occupied_spec (h.2.2.1 e he).1 hk1 hk2) hch
      unfold select1M
      refine ⟨by simpa [toBits] using hgo.1, ?_⟩
      rw [hht, Nat.mul_add, Nat.mul_one]
      have := h.2.1; omega
  exact ⟨hbound.1, hbound.2.trans (Nat.mul_le_mul_left _ (h.height_le_log hm hl hτ))⟩

/-! ### In-Place Bit Update (`updateM`) -/

/-- Timed in-place `update(b, B, i)` on a dense B+-tree (`main.tex:441`): flips bit `i` in a
single top-down pass without changing any leaf length or tree shape. -/
@[expose] def updateM : DenseBVTree → ℕ → Bool → TimeM ℕ DenseBVTree
  | leaf bits, i, b => ⟨leaf (bvUpdate bits i b), bits.length + 1⟩
  | node entries, i, b => do
    let es' ← go entries i b
    pure (node es')
where
  /-- Locate the target child entry and refresh its `(bitLen, oneCount)` metadata for `updateM`. -/
  go : List Entry → ℕ → Bool → TimeM ℕ (List Entry)
    | [], _, _ => ⟨[], 1⟩
    | e :: rest, i, b => do
      TimeM.tick 1
      if i ≤ e.1.num then
        let c' ← updateM e.2 i b
        pure (mkEntry c' :: rest)
      else
        let rest' ← go rest (i - e.1.num) b
        pure (e :: rest')

private theorem bvUpdate_append_left_dense {bs₁ bs₂ : List Bool} {i : ℕ} {b : Bool}
    (hi1 : 1 ≤ i) (hi2 : i ≤ bs₁.length) :
    bvUpdate (bs₁ ++ bs₂) i b = bvUpdate bs₁ i b ++ bs₂ := by
  have hne : i ≠ 0 := by omega
  rw [bvUpdate_pos (bs₁ ++ bs₂) hne b, bvUpdate_pos bs₁ hne b]
  exact List.set_append_left (i := i - 1) b (by omega)

private theorem bvUpdate_append_right_dense {bs₁ bs₂ : List Bool} {i : ℕ} {b : Bool}
    (hi : bs₁.length < i) :
    bvUpdate (bs₁ ++ bs₂) i b = bs₁ ++ bvUpdate bs₂ (i - bs₁.length) b := by
  have hne1 : i ≠ 0 := by omega
  have hne2 : i - bs₁.length ≠ 0 := by omega
  rw [bvUpdate_pos (bs₁ ++ bs₂) hne1 b, bvUpdate_pos bs₂ hne2 b]
  rw [List.set_append_right (i := i - 1) b (by omega)]
  congr 2; omega

private theorem updateM_go_spec {m l : ℕ} (es : List Entry) (i : ℕ) (b : Bool)
    (hi1 : 1 ≤ i) (hi2 : i ≤ (es.map (·.1.num)).sum)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount)
    {h0 : ℕ} (hht : ∀ e ∈ es, e.2.height = h0)
    (hrec : ∀ e ∈ es, ∀ k, 1 ≤ k → k ≤ e.2.bitLen →
      Occupied m l (updateM e.2 k b).ret ∧
      (updateM e.2 k b).ret.height = e.2.height ∧
      (updateM e.2 k b).ret.bitLen = e.2.bitLen ∧
      (updateM e.2 k b).ret.toBits = bvUpdate e.2.toBits k b ∧
      (updateM e.2 k b).time ≤ (m + l + 2) * e.2.height) :
    (updateM.go es i b).ret.length = es.length ∧
    (∀ e ∈ (updateM.go es i b).ret,
      Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e ∈ (updateM.go es i b).ret, e.2.height = h0) ∧
    toBits.toBitsList (updateM.go es i b).ret = bvUpdate (toBits.toBitsList es) i b ∧
    ((updateM.go es i b).ret.map (·.1.num)).sum = (es.map (·.1.num)).sum ∧
    (updateM.go es i b).time ≤ es.length + 1 + (m + l + 2) * h0 := by
  induction es generalizing i with
  | nil => simp at hi2; omega
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have he_len : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2.1]
    have he_ht := hht e List.mem_cons_self
    unfold updateM.go
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons, toBitsList_cons]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        List.length_cons, toBitsList_cons, List.map_cons, List.sum_cons, mkEntry]
      have hr := hrec e List.mem_cons_self i hi1 (by rw [← he.2.1]; exact hle)
      refine ⟨trivial, ?_, ?_, ?_, ?_, by rw [he_ht] at hr; omega⟩
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨hr.1, rfl, rfl⟩
        · exact hall x (List.mem_cons_of_mem _ hx)
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hr.2.1.trans he_ht
        · exact hht x (List.mem_cons_of_mem _ hx)
      · rw [hr.2.2.2.1, bvUpdate_append_left_dense hi1 (by omega)]
      · rw [hr.2.2.1, ← he.2.1]
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        List.length_cons, toBitsList_cons, List.map_cons, List.sum_cons]
      simp only [List.map_cons, List.sum_cons] at hi2
      have hsub := ih (i - e.1.num) (by omega) (by omega)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hht x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
      refine ⟨by omega, ?_, ?_, ?_, by omega, by omega⟩
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact he
        · exact hsub.2.1 x hx
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact he_ht
        · exact hsub.2.2.1 x hx
      · rw [hsub.2.2.2.1, ← he_len, bvUpdate_append_right_dense (by omega)]

private theorem updateM_occupied_spec {m l : ℕ} {t : DenseBVTree} (h : Occupied m l t)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ t.bitLen) (b : Bool) :
    Occupied m l (updateM t i b).ret ∧
    (updateM t i b).ret.height = t.height ∧
    (updateM t i b).ret.bitLen = t.bitLen ∧
    (updateM t i b).ret.toBits = bvUpdate t.toBits i b ∧
    (updateM t i b).time ≤ (m + l + 2) * t.height := by
  match t with
  | leaf bits =>
    rw [occupied_leaf_iff] at h
    simp only [updateM, occupied_leaf_iff, height_leaf, bitLen, toBits, bvLength_bvUpdate,
      Nat.mul_one]
    exact ⟨h, trivial, trivial, trivial, by omega⟩
  | node es =>
    rw [occupied_node_iff] at h
    have hne : es ≠ [] := by intro h0; subst h0; simp [bitLen] at hi2; omega
    obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
    have hht : (node es).height = e₀.2.height + 1 :=
      height_node_of_const hne (fun e he => h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self))
    have hgo := updateM_go_spec es i b hi1 hi2 h.2.2.1
      (h0 := e₀.2.height) (fun e he => h.2.2.2 e he e₀ (by rw [he₀]; exact List.mem_cons_self))
      (fun e he k hk1 hk2 => updateM_occupied_spec (h.2.2.1 e he).1 hk1 hk2 b)
    have hne' : (updateM.go es i b).ret ≠ [] := by
      intro h0
      have hlen0 : es.length = 0 := by rw [← hgo.1, h0, List.length_nil]
      exact hne (List.eq_nil_of_length_eq_zero hlen0)
    simp only [updateM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    refine ⟨?_, ?_, hgo.2.2.2.2.1, hgo.2.2.2.1, ?_⟩
    · rw [occupied_node_iff]
      exact ⟨by omega, by omega, hgo.2.1,
        fun a ha b hb => (hgo.2.2.1 a ha).trans (hgo.2.2.1 b hb).symm⟩
    · rw [height_node_of_const hne' hgo.2.2.1, hht]
    · rw [hht, Nat.mul_add, Nat.mul_one]
      have := h.2.1; omega
termination_by t
decreasing_by exact sizeOf_child_lt he

/-- Correctness, invariant preservation, and `O(log τ)` time bound of `updateM` on a dense
B+-tree. -/
theorem updateM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : RootValid m l t) (hτ : t.bitLen ≤ τ)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ t.bitLen) (b : Bool) :
    RootValid m l (updateM t i b).ret ∧
    (updateM t i b).ret.bitLen = t.bitLen ∧
    (updateM t i b).ret.toBits = bvUpdate t.toBits i b ∧
    (updateM t i b).time ≤ (m + l + 2) * (Nat.log 2 τ + 1) := by
  have hbound : RootValid m l (updateM t i b).ret ∧
      (updateM t i b).ret.bitLen = t.bitLen ∧
      (updateM t i b).ret.toBits = bvUpdate t.toBits i b ∧
      (updateM t i b).time ≤ (m + l + 2) * t.height := by
    cases t with
    | leaf bits =>
      simp only [updateM, RootValid, bitLen, toBits, height_leaf, bvLength_bvUpdate, Nat.mul_one]
      exact ⟨h, trivial, trivial, by have := h; simp [RootValid] at this; omega⟩
    | node es =>
      obtain ⟨h0, hht, hch⟩ := rootValid_node_child_height h
      have hgo := updateM_go_spec es i b hi1 hi2 h.2.2.1 hch
        (fun e he k hk1 hk2 => updateM_occupied_spec (h.2.2.1 e he).1 hk1 hk2 b)
      simp only [updateM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
      refine ⟨⟨by have := h.1; omega, by have := h.2.1; omega, hgo.2.1,
        fun a ha b hb => (hgo.2.2.1 a ha).trans (hgo.2.2.1 b hb).symm⟩,
        hgo.2.2.2.2.1, hgo.2.2.2.1, ?_⟩
      rw [hht, Nat.mul_add, Nat.mul_one]
      have := h.2.1; omega
  exact ⟨hbound.1, hbound.2.1, hbound.2.2.1,
    hbound.2.2.2.trans (Nat.mul_le_mul_left _ (h.height_le_log hm hl hτ))⟩

/-! ### Trailing-Zero Growth (`appendZeroM`, `ensureCapacityM`) and Amortized Potential Bound -/

/-- Split result of appending one `0`-bit to a dense subtree. -/
inductive AppendRes where
  | single (t : DenseBVTree)
  | split (t₁ t₂ : DenseBVTree)

/-- Append one `false` bit to the rightmost leaf, splitting overflowing nodes
(`main.tex:426-432`). -/
@[expose] def appendZeroRecM (m l : ℕ) : DenseBVTree → TimeM ℕ AppendRes
  | leaf bits =>
    let bits' := bits ++ [false]
    if bits'.length ≤ l then
      ⟨.single (leaf bits'), bits.length + 1⟩
    else
      let mid := bits'.length / 2
      ⟨.split (leaf (bits'.take mid)) (leaf (bits'.drop mid)), bits.length + bits'.length + 1⟩
  | node entries =>
    if hnil : entries = [] then
      ⟨.single (leaf [false]), 1⟩
    else do
      TimeM.tick (entries.length + 1)
      let init := entries.dropLast
      let last := entries.getLast hnil
      let res ← appendZeroRecM m l last.2
      match res with
      | .single c' => pure (.single (node (init ++ [mkEntry c'])))
      | .split c₁ c₂ =>
        let es' := init ++ [mkEntry c₁, mkEntry c₂]
        if es'.length ≤ m then
          pure (.single (node es'))
        else
          let mid := es'.length / 2
          pure (.split (node (es'.take mid)) (node (es'.drop mid)))
termination_by t => t
decreasing_by exact sizeOf_child_lt (List.getLast_mem hnil)

/-- Top-level `insert(0, B, len(B))` on a dense B+-tree. -/
@[expose] def appendZeroM (m l : ℕ) (t : DenseBVTree) : TimeM ℕ DenseBVTree := do
  let res ← appendZeroRecM m l t
  match res with
  | .single t' => pure t'
  | .split t₁ t₂ =>
    TimeM.tick 1
    pure (node [mkEntry t₁, mkEntry t₂])

private theorem mem_of_mem_dropLast {α : Type*} {xs : List α} {x : α} (h : x ∈ xs.dropLast) :
    x ∈ xs := by
  by_cases hnil : xs = []
  · subst hnil; simp at h
  · rw [← List.dropLast_append_getLast hnil]
    exact List.mem_append_left _ h

private theorem appendZeroRecM_occupied_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : Occupied m l t) :
    (match (appendZeroRecM m l t).ret with
    | .single t' =>
      Occupied m l t' ∧ t'.height = t.height ∧ t'.toBits = t.toBits ++ [false]
    | .split t₁ t₂ =>
      Occupied m l t₁ ∧ Occupied m l t₂ ∧ t₁.height = t.height ∧ t₂.height = t.height ∧
        t₁.toBits ++ t₂.toBits = t.toBits ++ [false]) ∧
    (appendZeroRecM m l t).time ≤ (m + 2 * l + 3) * t.height := by
  match t with
  | leaf bits =>
    rw [occupied_leaf_iff] at h
    unfold appendZeroRecM
    by_cases hfit : (bits ++ [false]).length ≤ l
    · simp only [hfit, ↓reduceIte, height_leaf, Nat.mul_one]
      rw [occupied_leaf_iff]
      exact ⟨⟨⟨by simp; omega, hfit⟩, trivial, rfl⟩, by omega⟩
    · simp only [hfit, ↓reduceIte, height_leaf, Nat.mul_one]
      set bs' := bits ++ [false]
      set mid := bs'.length / 2
      have hblen : bs'.length = bits.length + 1 := by simp [bs']
      rw [occupied_leaf_iff, occupied_leaf_iff]
      refine ⟨⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩,
        trivial, trivial, List.take_append_drop mid bs'⟩, by omega⟩
  | node es =>
    rw [occupied_node_iff] at h
    have hne : es ≠ [] := by intro h0; subst h0; simp at h; omega
    have hlast_mem : es.getLast hne ∈ es := List.getLast_mem hne
    have hlast := h.2.2.1 _ hlast_mem
    have hht : (node es).height = (es.getLast hne).2.height + 1 :=
      height_node_of_const hne (fun e he => h.2.2.2 e he _ hlast_mem)
    have hsub := appendZeroRecM_occupied_spec hm hl hlast.1
    have hinit_len : es.dropLast.length + 1 = es.length := by
      rw [List.length_dropLast]; omega
    have hinit_ch : ∀ e ∈ es.dropLast,
        Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount :=
      fun e he => h.2.2.1 e (mem_of_mem_dropLast he)
    have hinit_ht : ∀ e ∈ es.dropLast, e.2.height = (es.getLast hne).2.height :=
      fun e he => h.2.2.2 e (mem_of_mem_dropLast he) _ hlast_mem
    have hbits_es : (node es).toBits =
        toBits.toBitsList es.dropLast ++ (es.getLast hne).2.toBits := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp [toBits, toBitsList_append, toBitsList_cons, toBitsList_nil]
    unfold appendZeroRecM
    simp only [hne, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    cases hres : (appendZeroRecM m l (es.getLast hne).2).ret with
    | single c' =>
      rw [hres] at hsub
      simp only [TimeM.ret_pure, TimeM.time_pure]
      have hne' : es.dropLast ++ [mkEntry c'] ≠ [] := by simp
      have hall' : ∀ e ∈ es.dropLast ++ [mkEntry c'],
          Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
        intro e he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hinit_ch e he
        · exact ⟨hsub.1.1, rfl, rfl⟩
      have hht' : ∀ e ∈ es.dropLast ++ [mkEntry c'], e.2.height = (es.getLast hne).2.height := by
        intro e he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hinit_ht e he
        · exact hsub.1.2.1
      refine ⟨⟨?_, by rw [height_node_of_const hne' hht', hht], ?_⟩, ?_⟩
      · rw [occupied_node_iff]
        exact ⟨by simp; omega, by simp; omega, hall',
          fun a ha b hb => (hht' a ha).trans (hht' b hb).symm⟩
      · rw [hbits_es, List.append_assoc, ← hsub.1.2.2]
        simp [toBits, toBitsList_append, toBitsList_cons, toBitsList_nil, mkEntry]
      · rw [hht, Nat.mul_add, Nat.mul_one]; have := h.2.1; omega
    | split c₁ c₂ =>
      rw [hres] at hsub
      rcases hsub with ⟨⟨hc₁o, hc₂o, hc₁h, hc₂h, hcbits⟩, hsub_t⟩
      set es' := es.dropLast ++ [mkEntry c₁, mkEntry c₂]
      have hes'_len : es'.length = es.length + 1 := by simp [es']; omega
      have hall' : ∀ e ∈ es',
          Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
        intro e he
        simp only [es', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl
        · exact hinit_ch e he
        · exact ⟨hc₁o, rfl, rfl⟩
        · exact ⟨hc₂o, rfl, rfl⟩
      have hht' : ∀ e ∈ es', e.2.height = (es.getLast hne).2.height := by
        intro e he
        simp only [es', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | rfl | rfl
        · exact hinit_ht e he
        · exact hc₁h
        · exact hc₂h
      have hbits' : toBits.toBitsList es' = (node es).toBits ++ [false] := by
        rw [hbits_es, List.append_assoc, ← hcbits]
        simp [es', toBitsList_append, toBitsList_cons, toBitsList_nil, mkEntry]
      by_cases hfit : (es.dropLast ++ [mkEntry c₁, mkEntry c₂]).length ≤ m
      · simp only [hfit, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        have hfit' : es'.length ≤ m := hfit
        have hne' : es' ≠ [] := by simp [es']
        refine ⟨⟨?_, by rw [height_node_of_const hne' hht', hht], hbits'⟩, ?_⟩
        · rw [occupied_node_iff]
          exact ⟨by change (m + 1) / 2 ≤ es'.length; omega, hfit', hall',
            fun a ha b hb => (hht' a ha).trans (hht' b hb).symm⟩
        · rw [hht, Nat.mul_add, Nat.mul_one]; have := h.2.1; omega
      · simp only [hfit, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        have hnfit' : ¬ es'.length ≤ m := hfit
        set mid := es'.length / 2
        have hle_m1 : es'.length ≤ m + 1 := by have := h.2.1; omega
        have hneL : es'.take mid ≠ [] := by
          intro h0; have := congrArg List.length h0
          simp only [List.length_take, List.length_nil] at this; omega
        have hneR : es'.drop mid ≠ [] := by
          intro h0; have := congrArg List.length h0
          simp only [List.length_drop, List.length_nil] at this; omega
        refine ⟨⟨?_, ?_,
          by rw [height_node_of_const hneL (fun e he => hht' e (List.mem_of_mem_take he)), hht],
          by rw [height_node_of_const hneR (fun e he => hht' e (List.mem_of_mem_drop he)), hht],
          ?_⟩, ?_⟩
        · rw [occupied_node_iff]
          exact ⟨by simp; omega, by simp; omega,
            fun e he => hall' e (List.mem_of_mem_take he),
            fun a ha b hb => (hht' a (List.mem_of_mem_take ha)).trans
              (hht' b (List.mem_of_mem_take hb)).symm⟩
        · rw [occupied_node_iff]
          exact ⟨by simp; omega, by simp; omega,
            fun e he => hall' e (List.mem_of_mem_drop he),
            fun a ha b hb => (hht' a (List.mem_of_mem_drop ha)).trans
              (hht' b (List.mem_of_mem_drop hb)).symm⟩
        · change toBits.toBitsList (es'.take mid) ++ toBits.toBitsList (es'.drop mid) = _
          rw [← toBitsList_append, List.take_append_drop]
          exact hbits'
        · rw [hht, Nat.mul_add, Nat.mul_one]; have := h.2.1; omega
termination_by t
decreasing_by exact sizeOf_child_lt hlast_mem

/-- Correctness, `RootValid` preservation, and `O(height)` worst-case cost of `appendZeroM`. -/
theorem appendZeroM_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : RootValid m l t) :
    RootValid m l (appendZeroM m l t).ret ∧
    (appendZeroM m l t).ret.toBits = t.toBits ++ [false] ∧
    (appendZeroM m l t).ret.bitLen = t.bitLen + 1 ∧
    (appendZeroM m l t).time ≤ (m + 2 * l + 4) * t.height := by
  have hcore : RootValid m l (appendZeroM m l t).ret ∧
      (appendZeroM m l t).ret.toBits = t.toBits ++ [false] ∧
      (appendZeroM m l t).time ≤ (m + 2 * l + 4) * t.height := by
    cases t with
    | leaf bits =>
      have hlen_l : bits.length ≤ l := h
      unfold appendZeroM appendZeroRecM
      simp only [TimeM.ret_bind, TimeM.time_bind, height_leaf, Nat.mul_one]
      by_cases hfit : (bits ++ [false]).length ≤ l
      · simp only [hfit, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        exact ⟨hfit, rfl, by omega⟩
      · simp only [hfit, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure]
        set bs' := bits ++ [false]
        set mid := bs'.length / 2
        have hblen : bs'.length = bits.length + 1 := by simp [bs']
        have h1 : Occupied m l (leaf (bs'.take mid)) := by
          rw [occupied_leaf_iff]; exact ⟨by simp; omega, by simp; omega⟩
        have h2 : Occupied m l (leaf (bs'.drop mid)) := by
          rw [occupied_leaf_iff]; exact ⟨by simp; omega, by simp; omega⟩
        refine ⟨⟨by simp, by simp; omega, ?_, ?_⟩, ?_, by omega⟩
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨h1, rfl, rfl⟩
          · exact ⟨h2, rfl, rfl⟩
        · intro a ha b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
        · simp [toBits, toBitsList_cons, toBitsList_nil, mkEntry, List.take_append_drop, bs', mid]
    | node es =>
      have hne : es ≠ [] := by intro h0; subst h0; simp [RootValid] at h
      have hlast_mem : es.getLast hne ∈ es := List.getLast_mem hne
      have hlast := h.2.2.1 _ hlast_mem
      have hht : (node es).height = (es.getLast hne).2.height + 1 :=
        height_node_of_const hne (fun e he => h.2.2.2 e he _ hlast_mem)
      have hsub := appendZeroRecM_occupied_spec hm hl hlast.1
      have hinit_len : es.dropLast.length + 1 = es.length := by
        rw [List.length_dropLast]; have := h.1; omega
      have hinit_ch : ∀ e ∈ es.dropLast,
          Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount :=
        fun e he => h.2.2.1 e (mem_of_mem_dropLast he)
      have hinit_ht : ∀ e ∈ es.dropLast, e.2.height = (es.getLast hne).2.height :=
        fun e he => h.2.2.2 e (mem_of_mem_dropLast he) _ hlast_mem
      have hbits_es : (node es).toBits =
          toBits.toBitsList es.dropLast ++ (es.getLast hne).2.toBits := by
        conv_lhs => rw [← List.dropLast_append_getLast hne]
        simp [toBits, toBitsList_append, toBitsList_cons, toBitsList_nil]
      unfold appendZeroM appendZeroRecM
      simp only [hne, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      cases hres : (appendZeroRecM m l (es.getLast hne).2).ret with
      | single c' =>
        rw [hres] at hsub
        simp only [TimeM.ret_pure, TimeM.time_pure]
        have hall' : ∀ e ∈ es.dropLast ++ [mkEntry c'],
            Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
          intro e he
          rw [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hinit_ch e he
          · exact ⟨hsub.1.1, rfl, rfl⟩
        have hht' : ∀ e ∈ es.dropLast ++ [mkEntry c'], e.2.height = (es.getLast hne).2.height := by
          intro e he
          rw [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hinit_ht e he
          · exact hsub.1.2.1
        refine ⟨⟨by simp; have := h.1; omega, by simp; have := h.2.1; omega, hall',
          fun a ha b hb => (hht' a ha).trans (hht' b hb).symm⟩, ?_, ?_⟩
        · rw [hbits_es, List.append_assoc, ← hsub.1.2.2]
          simp [toBits, toBitsList_append, toBitsList_cons, toBitsList_nil, mkEntry]
        · rw [hht, Nat.mul_add, Nat.mul_one]
          have hle_m : (m + 2 * l + 3) * (es.getLast hne).2.height ≤
              (m + 2 * l + 4) * (es.getLast hne).2.height :=
            Nat.mul_le_mul_right _ (by omega)
          have := h.2.1; omega
      | split c₁ c₂ =>
        rw [hres] at hsub
        rcases hsub with ⟨⟨hc₁o, hc₂o, hc₁h, hc₂h, hcbits⟩, hsub_t⟩
        set es' := es.dropLast ++ [mkEntry c₁, mkEntry c₂]
        have hes'_len : es'.length = es.length + 1 := by simp [es']; omega
        have hall' : ∀ e ∈ es',
            Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
          intro e he
          simp only [es', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with he | rfl | rfl
          · exact hinit_ch e he
          · exact ⟨hc₁o, rfl, rfl⟩
          · exact ⟨hc₂o, rfl, rfl⟩
        have hht' : ∀ e ∈ es', e.2.height = (es.getLast hne).2.height := by
          intro e he
          simp only [es', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with he | rfl | rfl
          · exact hinit_ht e he
          · exact hc₁h
          · exact hc₂h
        have hbits' : toBits.toBitsList es' = (node es).toBits ++ [false] := by
          rw [hbits_es, List.append_assoc, ← hcbits]
          simp [es', toBitsList_append, toBitsList_cons, toBitsList_nil, mkEntry]
        by_cases hfit : (es.dropLast ++ [mkEntry c₁, mkEntry c₂]).length ≤ m
        · simp only [hfit, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
          have hfit' : es'.length ≤ m := hfit
          refine ⟨⟨by change 2 ≤ es'.length; have := h.1; omega, hfit', hall',
            fun a ha b hb => (hht' a ha).trans (hht' b hb).symm⟩, hbits', ?_⟩
          rw [hht, Nat.mul_add, Nat.mul_one]
          have hle_m : (m + 2 * l + 3) * (es.getLast hne).2.height ≤
              (m + 2 * l + 4) * (es.getLast hne).2.height :=
            Nat.mul_le_mul_right _ (by omega)
          have := h.2.1; omega
        · simp only [hfit, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
            TimeM.time_tick, TimeM.time_pure]
          have hnfit' : ¬ es'.length ≤ m := hfit
          set mid := es'.length / 2
          have hle_m1 : es'.length ≤ m + 1 := by have := h.2.1; omega
          have hneL : es'.take mid ≠ [] := by
            intro h0; have := congrArg List.length h0
            simp only [List.length_take, List.length_nil] at this; omega
          have hneR : es'.drop mid ≠ [] := by
            intro h0; have := congrArg List.length h0
            simp only [List.length_drop, List.length_nil] at this; omega
          have hoL : Occupied m l (node (es'.take mid)) := by
            rw [occupied_node_iff]
            exact ⟨by simp; omega, by simp; omega,
              fun e he => hall' e (List.mem_of_mem_take he),
              fun a ha b hb => (hht' a (List.mem_of_mem_take ha)).trans
                (hht' b (List.mem_of_mem_take hb)).symm⟩
          have hoR : Occupied m l (node (es'.drop mid)) := by
            rw [occupied_node_iff]
            exact ⟨by simp; omega, by simp; omega,
              fun e he => hall' e (List.mem_of_mem_drop he),
              fun a ha b hb => (hht' a (List.mem_of_mem_drop ha)).trans
                (hht' b (List.mem_of_mem_drop hb)).symm⟩
          have hhtL : (node (es'.take mid)).height = (es.getLast hne).2.height + 1 :=
            height_node_of_const hneL (fun e he => hht' e (List.mem_of_mem_take he))
          have hhtR : (node (es'.drop mid)).height = (es.getLast hne).2.height + 1 :=
            height_node_of_const hneR (fun e he => hht' e (List.mem_of_mem_drop he))
          refine ⟨⟨by simp, by simp; omega, ?_, ?_⟩, ?_, ?_⟩
          · intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact ⟨hoL, rfl, rfl⟩
            · exact ⟨hoR, rfl, rfl⟩
          · intro a ha b hb
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · rfl
            · exact hhtL.trans hhtR.symm
            · exact hhtR.trans hhtL.symm
            · rfl
          · simp only [toBits, toBitsList_cons, toBitsList_nil, List.append_nil, mkEntry]
            rw [← toBitsList_append, List.take_append_drop]
            exact hbits'
          · rw [hht, Nat.mul_add, Nat.mul_one]
            have hle_m : (m + 2 * l + 3) * (es.getLast hne).2.height ≤
                (m + 2 * l + 4) * (es.getLast hne).2.height :=
              Nat.mul_le_mul_right _ (by omega)
            have := h.2.1; omega
  have hbl : (appendZeroM m l t).ret.bitLen = t.bitLen + 1 := by
    rw [← hcore.1.toBits_length, hcore.2.1, List.length_append, List.length_singleton,
      h.toBits_length]
  exact ⟨hcore.1, hcore.2.1, hbl, hcore.2.2⟩

/-- Repeat `appendZeroM` `k` times to extend a dense bit-vector with `k` trailing zeros. -/
@[expose] def appendZerosM (m l : ℕ) : ℕ → DenseBVTree → TimeM ℕ DenseBVTree
  | 0, t => pure t
  | k + 1, t => do
    let t' ← appendZeroM m l t
    appendZerosM m l k t'

/-- `ensureCapacity(B, pos)` on a dense B+-tree (`main.tex:561-563,584-585`): if `pos ≤ B.bitLen`,
does nothing in `O(1)` time; otherwise appends `pos - B.bitLen` trailing zeros. -/
@[expose] def ensureCapacityM (m l : ℕ) (t : DenseBVTree) (pos : ℕ) : TimeM ℕ DenseBVTree := do
  TimeM.tick 1
  if pos ≤ t.bitLen then
    pure t
  else
    appendZerosM m l (pos - t.bitLen) t

private theorem appendZerosM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) :
    ∀ (k : ℕ) (t : DenseBVTree), RootValid m l t → t.bitLen + k ≤ τ →
      RootValid m l (appendZerosM m l k t).ret ∧
      (appendZerosM m l k t).ret.toBits = t.toBits ++ List.replicate k false ∧
      (appendZerosM m l k t).ret.bitLen = t.bitLen + k ∧
      (appendZerosM m l k t).time ≤ k * ((m + 2 * l + 4) * (Nat.log 2 τ + 1))
  | 0, t, h, _ => ⟨h, by simp [appendZerosM], by simp [appendZerosM], by simp [appendZerosM]⟩
  | k + 1, t, h, hτ => by
    have h1 := appendZeroM_spec hm hl h
    have hht : t.height ≤ Nat.log 2 τ + 1 := h.height_le_log hm hl (by omega)
    have ht1 : (appendZeroM m l t).time ≤ (m + 2 * l + 4) * (Nat.log 2 τ + 1) :=
      h1.2.2.2.trans (Nat.mul_le_mul_left _ hht)
    have h2 := appendZerosM_spec (τ := τ) hm hl k (appendZeroM m l t).ret h1.1 (by omega)
    unfold appendZerosM
    simp only [TimeM.ret_bind, TimeM.time_bind]
    refine ⟨h2.1, ?_, by omega, ?_⟩
    · rw [h2.2.1, h1.2.1, List.append_assoc]; rfl
    · rw [Nat.add_mul, Nat.one_mul]; omega

/-- Functional correctness and `RootValid` preservation of `ensureCapacityM` on a dense B+-tree. -/
theorem ensureCapacityM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : RootValid m l t) {pos : ℕ} (hpos : pos ≤ τ) :
    RootValid m l (ensureCapacityM m l t pos).ret ∧
    (ensureCapacityM m l t pos).ret.toBits = bvEnsureCapacity t.toBits pos ∧
    (ensureCapacityM m l t pos).ret.bitLen = max t.bitLen pos := by
  unfold ensureCapacityM
  simp only [TimeM.ret_bind]
  by_cases hle : pos ≤ t.bitLen
  · simp only [hle, ↓reduceIte, TimeM.ret_pure]
    refine ⟨h, ?_, by omega⟩
    exact (bvEnsureCapacity_of_le (by rw [h.toBits_length]; exact hle)).symm
  · simp only [hle, ↓reduceIte]
    have hzeros := appendZerosM_spec (τ := τ) hm hl (pos - t.bitLen) t h (by omega)
    refine ⟨hzeros.1, ?_, by omega⟩
    rw [bvEnsureCapacity_eq_append, h.toBits_length]
    exact hzeros.2.1

/-- Potential function for amortized `ensureCapacity` analysis on a dense B+-tree bounded by
lifetime `τ`: counts remaining growth capacity weighted by the per-bit append bound. -/
@[expose] def capacityPotential (m l τ : ℕ) (t : DenseBVTree) : ℕ :=
  (m + 2 * l + 4) * (Nat.log 2 τ + 1) * (τ - t.bitLen)

theorem capacityPotential_eq_of_bitLen_eq {m l τ : ℕ} {t₁ t₂ : DenseBVTree}
    (h : t₁.bitLen = t₂.bitLen) :
    capacityPotential m l τ t₁ = capacityPotential m l τ t₂ := by
  unfold capacityPotential; rw [h]

/-- Amortized `O(1)` bound for `ensureCapacityM` (`main.tex:596`): under `capacityPotential`,
every call with `pos ≤ τ` has amortized cost at most `1` tick (and preserves `bitLen ≤ τ`). -/
theorem ensureCapacityM_amortized {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : DenseBVTree} (h : RootValid m l t) (hτt : t.bitLen ≤ τ) {pos : ℕ} (hpos : pos ≤ τ) :
    (ensureCapacityM m l t pos).time +
      capacityPotential m l τ (ensureCapacityM m l t pos).ret ≤
    1 + capacityPotential m l τ t := by
  unfold ensureCapacityM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  by_cases hle : pos ≤ t.bitLen
  · simp only [hle, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]; omega
  · simp only [hle, ↓reduceIte]
    have hzeros := appendZerosM_spec (τ := τ) hm hl (pos - t.bitLen) t h (by omega)
    have hbl : (appendZerosM m l (pos - t.bitLen) t).ret.bitLen = pos := by omega
    unfold capacityPotential
    rw [hbl]
    set C := (m + 2 * l + 4) * (Nat.log 2 τ + 1)
    have hsplit : τ - t.bitLen = (pos - t.bitLen) + (τ - pos) := by omega
    rw [hsplit, Nat.mul_add]
    have hcomm : (pos - t.bitLen) * C = C * (pos - t.bitLen) := Nat.mul_comm _ _
    omega

/-! ### Concrete Non-Vacuity Witness: Figure 2 (`fig:dynamicbv`, `main.tex:362-399`) -/

/-- Exact 40-bit dense B+-tree depicted in Figure 2 (`fig:dynamicbv`, `main.tex:373-386`) with
`m = 4, l = 4` and 10 `1`-bits at positions `1, 7, 14, 21, 23, 29, 31, 32, 33, 40`. -/
@[expose] def figure2Tree : DenseBVTree :=
  let b := node [
    mkEntry (leaf [true, false, false, false]),
    mkEntry (leaf [false, false, true, false]),
    mkEntry (leaf [false, false, false, false]),
    mkEntry (leaf [false, true, false, false])
  ]
  let c := node [
    mkEntry (leaf [false, false, false, false]),
    mkEntry (leaf [true, false, true, false]),
    mkEntry (leaf [false, false, false, false])
  ]
  let d := node [
    mkEntry (leaf [true, false, true, true]),
    mkEntry (leaf [true, false, false, false]),
    mkEntry (leaf [false, false, false, true])
  ]
  node [mkEntry b, mkEntry c, mkEntry d]

/-- Non-degenerate verification of Figure 2 (`main.tex:362-399`): `figure2Tree` satisfies
`RootValid 4 4`, has height `3`, bit length `40`, `10` set bits, and answers `access`/`rank₁`/
`select₁` faithfully. -/
theorem figure2_witness :
    RootValid 4 4 figure2Tree ∧
    figure2Tree.height = 3 ∧
    figure2Tree.bitLen = 40 ∧
    figure2Tree.oneCount = 10 ∧
    (accessM figure2Tree 23).ret = true ∧
    (rank1M figure2Tree 28).ret = 5 ∧
    (select1M figure2Tree 7).ret = 31 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hleaf : ∀ bs : List Bool, bs.length = 4 → Occupied 4 4 (leaf bs) := fun bs h => by
    rw [occupied_leaf_iff]; omega
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨?_, rfl, rfl⟩
      dsimp only [mkEntry]
      rw [occupied_node_iff]
      refine ⟨by decide, by decide, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨hleaf _ rfl, rfl, rfl⟩
      · intro x hx y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> rfl
    · refine ⟨?_, rfl, rfl⟩
      dsimp only [mkEntry]
      rw [occupied_node_iff]
      refine ⟨by decide, by decide, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact ⟨hleaf _ rfl, rfl, rfl⟩
      · intro x hx y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl
    · refine ⟨?_, rfl, rfl⟩
      dsimp only [mkEntry]
      rw [occupied_node_iff]
      refine ⟨by decide, by decide, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact ⟨hleaf _ rfl, rfl, rfl⟩
      · intro x hx y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl

end DenseBVTree

end Papers.arxiv_2308_11734
