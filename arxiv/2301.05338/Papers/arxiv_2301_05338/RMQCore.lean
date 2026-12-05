module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Conte, Nicola Cotumaccio, Travis
   Gagie, Giovanni Manzini, Nicola Prezza, Marinella Sciortino, "Computing matching statistics
   on Wheeler DFAs", arXiv:2301.05338, https://arxiv.org/abs/2301.05338. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Bit-Packing, Monotone-Stack Cartesian Codes, and Generic Sparse Tables

Building blocks for the `2n + o(n)`-bit RMQ data structure of Lemma 5 (`\label{lem:rmq}`,
`main.tex:322-328`) in `Papers.arxiv_2301_05338.RMQ`:

1. **Flat bit-vector encoding (`encodeNatBits`, `decodeNatBits`, `encodeTable`, `readBitsFrom`)**:
   exact fixed-width binary serialization and O(1) random-access bit-slice decoding.
2. **Monotone-stack `2b`-bit Cartesian encoding (`stackCodeBits`, `decodePrevSmaller`,
   `decodeArgminClamped`)**: encodes any length-`b` block over `WithTop α` in exactly `2b` bits so
   that every subrange leftmost argmin can be recovered from the `2b` bits alone without accessing
   the block values.
3. **Generic sparse table (`rangeArgmin`, `sparseTableEntries`)**: exact O(1) range-minimum queries
   over any array using `Nat.log 2` levels.
-/

public section

namespace Papers.arxiv_2301_05338

universe u

/-! ### 1. Fixed-Width Bit Packing and Table Serialization -/

section BitPacking

/-- Encode a natural number `x` into `width` little-endian bits. -/
def encodeNatBits (x : ℕ) : ℕ → List Bool
  | 0 => []
  | width + 1 => decide (x % 2 = 1) :: encodeNatBits (x / 2) width

/-- Decode a list of little-endian bits into a natural number. -/
def decodeNatBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

/-- Read a `width`-bit little-endian integer starting at bit offset `offset` of `bits`. -/
def readBitsFrom (bits : List Bool) (offset width : ℕ) : ℕ :=
  decodeNatBits ((bits.drop offset).take width)

/-- Length of `encodeNatBits x width` is `width`. -/
@[simp]
theorem length_encodeNatBits (x width : ℕ) : (encodeNatBits x width).length = width := by
  induction width generalizing x with
  | zero => rfl
  | succ w ih => simp [encodeNatBits, ih]

/-- Round-trip decoding of `encodeNatBits` when `x < 2 ^ width`. -/
theorem decodeNatBits_encodeNatBits {x width : ℕ} (hx : x < 2 ^ width) :
    decodeNatBits (encodeNatBits x width) = x := by
  induction width generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    rfl
  | succ w ih =>
    have hdiv : x / 2 < 2 ^ w := by
      rw [pow_succ] at hx
      omega
    simp only [encodeNatBits, decodeNatBits, ih hdiv]
    by_cases hmod : x % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte]; omega
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Round-trip encoding of `decodeNatBits bs` into `bs.length` bits recovers `bs`. -/
theorem encodeNatBits_decodeNatBits (bs : List Bool) :
    encodeNatBits (decodeNatBits bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeNatBits, List.length_cons, encodeNatBits]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.mul_mod_right,
        show ¬ (0 = 1) by omega, decide_false, Nat.mul_div_right _ (by omega : 0 < 2), ih]
    · simp only [↓reduceIte, show (1 + 2 * decodeNatBits bs) % 2 = 1 by omega, decide_true,
        show (1 + 2 * decodeNatBits bs) / 2 = decodeNatBits bs by omega, ih]

/-- Upper bound `decodeNatBits bs < 2 ^ bs.length`. -/
theorem decodeNatBits_lt_two_pow (bs : List Bool) : decodeNatBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [decodeNatBits]
  | cons b bs ih =>
    simp only [decodeNatBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Serialize a list of natural numbers, each into `width` bits. -/
def encodeTable (width : ℕ) : List ℕ → List Bool
  | [] => []
  | x :: xs => encodeNatBits x width ++ encodeTable width xs

/-- Bit length of `encodeTable width xs` is `xs.length * width`. -/
@[simp]
theorem length_encodeTable (width : ℕ) (xs : List ℕ) :
    (encodeTable width xs).length = xs.length * width := by
  induction xs with
  | nil => simp [encodeTable]
  | cons x xs ih =>
    simp only [encodeTable, List.length_append, length_encodeNatBits, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Dropping `k * width` bits from `encodeTable width xs` and taking `width` bits yields
`encodeNatBits xs[k] width`. -/
theorem take_drop_encodeTable (width : ℕ) (xs : List ℕ) {k : ℕ} (hk : k < xs.length) :
    ((encodeTable width xs).drop (k * width)).take width = encodeNatBits xs[k] width := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, encodeTable, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [length_encodeNatBits])]
      exact List.take_of_length_le (by rw [length_encodeNatBits])
    | succ k =>
      have hk' : k < xs.length := by simp at hk; omega
      simp only [encodeTable, List.getElem_cons_succ]
      rw [List.drop_append, length_encodeNatBits]
      have hge : width ≤ (k + 1) * width := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_left _ _
      rw [List.drop_eq_nil_of_le (by rw [length_encodeNatBits]; exact hge), List.nil_append]
      have hsub : (k + 1) * width - width = k * width := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      rw [hsub]
      exact ih hk'

/-- Random-access slice lemma for a table embedded between `pref` and `suff`. -/
theorem readBitsFrom_table (pref suff : List Bool) (width : ℕ) (xs : List ℕ)
    {k : ℕ} (hk : k < xs.length) (hfit : xs[k] < 2 ^ width) :
    readBitsFrom (pref ++ encodeTable width xs ++ suff) (pref.length + k * width) width =
      xs[k] := by
  unfold readBitsFrom
  rw [List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
  have hle : k * width + width ≤ (encodeTable width xs).length := by
    rw [length_encodeTable]
    have h1 : k + 1 ≤ xs.length := hk
    calc k * width + width = (k + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ xs.length * width := Nat.mul_le_mul_right width h1
  rw [List.drop_append_of_le_length (by omega)]
  have hlen : width ≤ ((encodeTable width xs).drop (k * width)).length := by
    rw [List.length_drop]; omega
  rw [List.take_append_of_le_length hlen, take_drop_encodeTable width xs hk]
  exact decodeNatBits_encodeNatBits hfit

/-- Random-access slice lemma for raw equal-width bit blocks concatenated via `List.flatten`. -/
theorem readBitsFrom_blocks (pref suff : List Bool) (width : ℕ) (blocks : List (List Bool))
    (hlen : ∀ blk ∈ blocks, blk.length = width) {k : ℕ} (hk : k < blocks.length) :
    readBitsFrom (pref ++ blocks.flatten ++ suff) (pref.length + k * width) width =
      decodeNatBits blocks[k] := by
  have hflat : ∀ (bs : List (List Bool)), (∀ b ∈ bs, b.length = width) →
      bs.flatten.length = bs.length * width := by
    intro bs hbs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        hbs b (List.mem_cons_self ..), ih (fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx))]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have htake : ∀ (bs : List (List Bool)), (∀ b ∈ bs, b.length = width) →
      ∀ {j : ℕ} (hj : j < bs.length),
        (bs.flatten.drop (j * width)).take width = bs[j] := by
    intro bs hbs
    induction bs with
    | nil => intro j hj; simp at hj
    | cons b bs ih =>
      intro j hj
      have hb : b.length = width := hbs b (List.mem_cons_self ..)
      cases j with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
        rw [List.take_append_of_le_length (le_of_eq hb.symm)]
        exact List.take_of_length_le (le_of_eq hb)
      | succ j =>
        have hj' : j < bs.length := by simp at hj; omega
        simp only [List.flatten_cons, List.getElem_cons_succ]
        have hge : width ≤ (j + 1) * width := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_left _ _
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hb]; exact hge), List.nil_append, hb]
        have hsub : (j + 1) * width - width = j * width := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
        rw [hsub]
        exact ih (fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)) hj'
  unfold readBitsFrom
  rw [List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
  have htot := hflat blocks hlen
  have hle : k * width + width ≤ blocks.flatten.length := by
    rw [htot]
    have h1 : k + 1 ≤ blocks.length := hk
    calc k * width + width = (k + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ blocks.length * width := Nat.mul_le_mul_right width h1
  rw [List.drop_append_of_le_length (by omega)]
  have hlen' : width ≤ (blocks.flatten.drop (k * width)).length := by
    rw [List.length_drop]; omega
  rw [List.take_append_of_le_length hlen', htake blocks hlen hk]

/-- Length of `blocks.flatten` when every block has length `width`. -/
theorem length_flatten_eq_mul (width : ℕ) (blocks : List (List Bool))
    (hlen : ∀ blk ∈ blocks, blk.length = width) :
    blocks.flatten.length = blocks.length * width := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      hlen b (List.mem_cons_self ..), ih (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

end BitPacking

/-! ### 2. Monotone-Stack `2b`-Bit Cartesian Encoding -/

section CartesianStack

variable {α : Type u} [LinearOrder α]

/-- Pop all stack entries whose value in `u` is strictly greater than `val`, returning the
remaining stack and the number of popped elements. -/
def popGt {b : ℕ} (u : Fin b → WithTop α) (val : WithTop α) :
    List (Fin b) → List (Fin b) × ℕ
  | [] => ([], 0)
  | top :: rest =>
    if val < u top then
      let res := popGt u val rest
      (res.1, res.2 + 1)
    else
      (top :: rest, 0)

/-- Run the monotone-stack build through positions `0, ..., i - 1`, returning `(stack, bits)`. -/
def stackBuildAux {b : ℕ} (u : Fin b → WithTop α) :
    (i : ℕ) → i ≤ b → List (Fin b) × List Bool
  | 0, _ => ([], [])
  | i + 1, hi =>
    let prev := stackBuildAux u i (Nat.le_of_succ_le hi)
    let popped := popGt u (u ⟨i, hi⟩) prev.1
    (⟨i, hi⟩ :: popped.1, prev.2 ++ List.replicate popped.2 true ++ [false])

/-- The `2b`-bit monotone-stack Cartesian-tree code of `u : Fin b → WithTop α`. -/
def stackCodeBits {b : ℕ} (u : Fin b → WithTop α) : List Bool :=
  let final := stackBuildAux u b le_rfl
  final.2 ++ List.replicate final.1.length true

/-- Integer value `< 2 ^ (2 * b)` of `stackCodeBits u`. -/
def stackCodeNat {b : ℕ} (u : Fin b → WithTop α) : ℕ :=
  decodeNatBits (stackCodeBits u)

private theorem popGt_length {b : ℕ} (u : Fin b → WithTop α) (val : WithTop α)
    (stk : List (Fin b)) :
    (popGt u val stk).1.length + (popGt u val stk).2 = stk.length := by
  induction stk with
  | nil => rfl
  | cons top rest ih =>
    unfold popGt
    split_ifs
    · simp only [List.length_cons]; omega
    · simp

/-- `stackCodeBits u` has length exactly `2 * b`. -/
theorem length_stackCodeBits {b : ℕ} (u : Fin b → WithTop α) :
    (stackCodeBits u).length = 2 * b := by
  have hinv : ∀ (i : ℕ) (hi : i ≤ b),
      (stackBuildAux u i hi).2.length + (stackBuildAux u i hi).1.length = 2 * i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      unfold stackBuildAux
      dsimp only
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := popGt_length u (u ⟨i, hi⟩) (stackBuildAux u i (Nat.le_of_succ_le hi)).1
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
  unfold stackCodeBits
  simp only [List.length_append, List.length_replicate]
  exact hinv b le_rfl

/-- Decoding `stackCodeBits u` yields `stackCodeNat u`. -/
theorem decodeNatBits_stackCodeBits {b : ℕ} (u : Fin b → WithTop α) :
    decodeNatBits (stackCodeBits u) = stackCodeNat u := by
  simp [stackCodeNat]

/-- `stackCodeNat u < 2 ^ (2 * b)`. -/
theorem stackCodeNat_lt {b : ℕ} (u : Fin b → WithTop α) :
    stackCodeNat u < 2 ^ (2 * b) := by
  unfold stackCodeNat
  have h := decodeNatBits_lt_two_pow (stackCodeBits u)
  rwa [length_stackCodeBits] at h

/-- Value-free decoder step on `(nextIdx, stack, prevSmallerMap)`. -/
def decodeTraceStep (st : ℕ × List ℕ × (ℕ → Option ℕ)) (bit : Bool) :
    ℕ × List ℕ × (ℕ → Option ℕ) :=
  let (nextIdx, stk, prev) := st
  if bit then
    (nextIdx, stk.tail, prev)
  else
    let prev' := fun j ↦ if j = nextIdx then stk.head? else prev j
    (nextIdx + 1, nextIdx :: stk, prev')

/-- Decode the `prevSmaller` map from a `2b`-bit push/pop trace without accessing `u`. -/
def decodePrevSmaller (bits : List Bool) : ℕ → Option ℕ :=
  (bits.foldl decodeTraceStep (0, [], fun _ ↦ none)).2.2

/-- Walk `prevSmaller` from `cur` downward while `≥ l`, returning the leftmost argmin on
`[l, r]`. -/
def walkPrev (prev : ℕ → Option ℕ) (l : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur =>
    match prev cur with
    | some p => if l ≤ p then walkPrev prev l fuel p else cur
    | none => cur

/-- Value-free leftmost-argmin decoder from a `2b`-bit Cartesian code `code < 2 ^ (2 * b)`,
clamped to `≤ r` so every table entry is trivially `< b` for `r < b`. -/
def decodeArgminClamped (b code l r : ℕ) : ℕ :=
  min (walkPrev (decodePrevSmaller (encodeNatBits code (2 * b))) l b r) r

/-- `decodeArgminClamped b code l r ≤ r`. -/
theorem decodeArgminClamped_le (b code l r : ℕ) : decodeArgminClamped b code l r ≤ r :=
  min_le_right _ _

private theorem foldl_replicate_true (n : ℕ) (stk : List ℕ) (prev : ℕ → Option ℕ) (c : ℕ) :
    (List.replicate c true).foldl decodeTraceStep (n, stk, prev) = (n, stk.drop c, prev) := by
  induction c generalizing stk with
  | zero => simp
  | succ c ih =>
    simp only [List.replicate_succ, List.foldl_cons, decodeTraceStep, ↓reduceIte]
    rw [ih stk.tail]
    cases stk <;> simp

private theorem popGt_spec_of_mono {b : ℕ} (u : Fin b → WithTop α) (val : WithTop α)
    (stk : List (Fin b)) (hmono : stk.Pairwise (fun x y ↦ u y ≤ u x)) :
    (popGt u val stk).1 = stk.drop (popGt u val stk).2 ∧
    (popGt u val stk).1.Pairwise (fun x y ↦ u y ≤ u x) ∧
    (∀ x : Fin b, x ∈ (popGt u val stk).1 ↔ x ∈ stk ∧ u x ≤ val) := by
  induction stk with
  | nil => simp [popGt]
  | cons top rest ih =>
    rw [List.pairwise_cons] at hmono
    obtain ⟨hhead, hrest⟩ := hmono
    unfold popGt
    split_ifs with hlt
    · dsimp only
      obtain ⟨hdrop, hp, hmem⟩ := ih hrest
      refine ⟨by simpa only [List.drop_succ_cons] using hdrop, hp, fun x ↦ ?_⟩
      rw [hmem x, List.mem_cons]
      constructor
      · rintro ⟨hx, hux⟩; exact ⟨Or.inr hx, hux⟩
      · rintro ⟨rfl | hx, hux⟩
        · exact (not_lt_of_ge hux hlt).elim
        · exact ⟨hx, hux⟩
    · have htop_le : u top ≤ val := le_of_not_gt hlt
      refine ⟨by simp, List.pairwise_cons.mpr ⟨hhead, hrest⟩, fun x ↦ ?_⟩
      constructor
      · intro hx
        refine ⟨hx, ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact htop_le
        · exact (hhead x hx').trans htop_le
      · exact fun h ↦ h.1

/-- Single-predicate characterization of the monotone stack and decoded `prevSmaller` map after
processing positions `0, ..., i - 1`. -/
private theorem stackBuildAux_inv {b : ℕ} (u : Fin b → WithTop α) :
    ∀ (i : ℕ) (hi : i ≤ b),
      let res := stackBuildAux u i hi
      let dec := res.2.foldl decodeTraceStep (0, [], fun _ ↦ none)
      res.1.Pairwise (fun x y ↦ y.val < x.val) ∧
      (∀ x : Fin b, x ∈ res.1 ↔
        x.val < i ∧ ∀ z : Fin b, x.val < z.val → z.val < i → u x ≤ u z) ∧
      dec.1 = i ∧
      dec.2.1 = res.1.map Fin.val ∧
      ∀ (j : Fin b), j.val < i →
        match dec.2.2 j.val with
        | none => ∀ z : Fin b, z.val < j.val → u j < u z
        | some p => ∃ hp : p < b, p < j.val ∧ u ⟨p, hp⟩ ≤ u j ∧
            ∀ z : Fin b, p < z.val → z.val < j.val → u j < u z := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨List.Pairwise.nil, fun x ↦ by simp [stackBuildAux], rfl, rfl,
      fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ i ih =>
    intro hi
    have hi' : i ≤ b := Nat.le_of_succ_le hi
    obtain ⟨hpair, hmem, hdec1, hdec2, hprev⟩ := ih hi'
    set prevRes := stackBuildAux u i hi'
    set prevDec := prevRes.2.foldl decodeTraceStep (0, [], fun _ ↦ none)
    have hmono : prevRes.1.Pairwise (fun x y ↦ u y ≤ u x) := by
      refine hpair.imp_of_mem ?_
      intro x y hx hy hyx
      have hy_spec := (hmem y).mp hy
      have hx_lt : x.val < i := ((hmem x).mp hx).1
      exact hy_spec.2 x hyx hx_lt
    obtain ⟨hdrop, _, hpop_mem⟩ := popGt_spec_of_mono u (u ⟨i, hi⟩) prevRes.1 hmono
    set popped := popGt u (u ⟨i, hi⟩) prevRes.1
    have hpop_pair : popped.1.Pairwise (fun x y ↦ y.val < x.val) := by
      rw [hdrop]
      exact hpair.drop
    have hpop_char : ∀ x : Fin b, x ∈ popped.1 ↔
        x.val < i ∧ ∀ z : Fin b, x.val < z.val → z.val < i + 1 → u x ≤ u z := by
      intro x
      rw [hpop_mem x, hmem x]
      constructor
      · rintro ⟨⟨hxi, hle⟩, hxi_val⟩
        refine ⟨hxi, fun z hxz hzi ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hzi) with hlt | heq
        · exact hle z hxz hlt
        · have : z = ⟨i, hi⟩ := Fin.ext heq
          rwa [this]
      · rintro ⟨hxi, hle⟩
        exact ⟨⟨hxi, fun z hxz hzi ↦ hle z hxz (Nat.lt_succ_of_lt hzi)⟩,
          hle ⟨i, hi⟩ hxi (Nat.lt_succ_self i)⟩
    have hnew_pair : (⟨i, hi⟩ :: popped.1).Pairwise (fun x y ↦ y.val < x.val) := by
      rw [List.pairwise_cons]
      exact ⟨fun y hy ↦ ((hpop_char y).mp hy).1, hpop_pair⟩
    have hnew_mem : ∀ x : Fin b, x ∈ (⟨i, hi⟩ :: popped.1) ↔
        x.val < i + 1 ∧ ∀ z : Fin b, x.val < z.val → z.val < i + 1 → u x ≤ u z := by
      intro x
      rw [List.mem_cons, hpop_char x]
      constructor
      · rintro (rfl | ⟨hxi, hle⟩)
        · exact ⟨Nat.lt_succ_self i, fun z h1 h2 ↦ by dsimp only at h1; omega⟩
        · exact ⟨Nat.lt_succ_of_lt hxi, hle⟩
      · rintro ⟨hxi, hle⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hxi) with hlt | heq
        · exact Or.inr ⟨hlt, hle⟩
        · exact Or.inl (Fin.ext heq)
    have hdec_step :
        (prevRes.2 ++ List.replicate popped.2 true ++ [false]).foldl decodeTraceStep
          (0, [], fun _ ↦ none) =
        (i + 1, i :: popped.1.map Fin.val,
          fun j ↦ if j = i then (popped.1.map Fin.val).head? else prevDec.2.2 j) := by
      rw [List.foldl_append, List.foldl_append]
      change ([false].foldl decodeTraceStep
        ((List.replicate popped.2 true).foldl decodeTraceStep prevDec)) = _
      have hprev_eq : prevDec = (i, prevRes.1.map Fin.val, prevDec.2.2) := by
        rcases prevDec with ⟨d1, d2, d3⟩
        dsimp only at hdec1 hdec2
        rw [hdec1, hdec2]
      rw [hprev_eq, foldl_replicate_true, ← List.map_drop, ← hdrop]
      rfl
    have hhead_spec : match (popped.1.map Fin.val).head? with
        | none => ∀ z : Fin b, z.val < i → u ⟨i, hi⟩ < u z
        | some p => ∃ hp : p < b, p < i ∧ u ⟨p, hp⟩ ≤ u ⟨i, hi⟩ ∧
            ∀ z : Fin b, p < z.val → z.val < i → u ⟨i, hi⟩ < u z := by
      cases hpop_eq : popped.1 with
      | nil =>
        simp only [List.map_nil, List.head?_nil]
        intro z hz
        by_contra hnot
        have huz : u z ≤ u ⟨i, hi⟩ := le_of_not_gt hnot
        -- Pick the minimum value of `u` on `[0, i)` and its rightmost occurrence:
        let S : Finset (Fin b) := Finset.univ.filter fun x ↦ x.val < i
        have hSne : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
        obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image S u hSne
        have hxi : x.val < i := (Finset.mem_filter.mp hxS).2
        have hxin : x ∈ popped.1 := (hpop_char x).mpr ⟨hxi, fun y _ hyi ↦ by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hyi) with hlt | heq
          · exact hxmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          · have : y = ⟨i, hi⟩ := Fin.ext heq
            rw [this]
            exact (hxmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)).trans huz⟩
        rw [hpop_eq] at hxin
        exact List.not_mem_nil hxin
      | cons top rest =>
        simp only [List.map_cons, List.head?_cons]
        have htop_in : top ∈ popped.1 := by rw [hpop_eq]; exact List.mem_cons_self ..
        obtain ⟨htop_lt, htop_le⟩ := (hpop_char top).mp htop_in
        refine ⟨top.isLt, htop_lt, htop_le ⟨i, hi⟩ htop_lt (Nat.lt_succ_self i), fun z htz hzi ↦ ?_⟩
        by_contra hnot
        have huz : u z ≤ u ⟨i, hi⟩ := le_of_not_gt hnot
        let S : Finset (Fin b) := Finset.univ.filter fun x ↦ top.val < x.val ∧ x.val < i
        have hSne : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htz, hzi⟩⟩
        obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image S u hSne
        obtain ⟨htx, hxi⟩ := (Finset.mem_filter.mp hxS).2
        have hxin : x ∈ popped.1 := (hpop_char x).mpr ⟨hxi, fun y hxy hyi ↦ by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hyi) with hlt | heq
          · exact hxmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans htx hxy, hlt⟩)
          · have : y = ⟨i, hi⟩ := Fin.ext heq
            rw [this]
            exact (hxmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htz, hzi⟩)).trans huz⟩
        rw [hpop_eq, List.mem_cons] at hxin
        rcases hxin with rfl | hxrest
        · exact (lt_irrefl _ htx).elim
        · rw [hpop_eq, List.pairwise_cons] at hpop_pair
          exact (not_lt_of_gt htx (hpop_pair.1 x hxrest)).elim
    unfold stackBuildAux
    dsimp only
    rw [hdec_step]
    refine ⟨hnew_pair, hnew_mem, rfl, rfl, fun j hj ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · have hne : j.val ≠ i := ne_of_lt hlt
      simp only [hne, ↓reduceIte]
      exact hprev j hlt
    · have hj_eq : j = ⟨i, hi⟩ := Fin.ext heq
      subst hj_eq
      simp only [↓reduceIte]
      exact hhead_spec

/-- **Main Cartesian-code theorem**: for any length-`b` block `u : Fin b → WithTop α` and any
subrange `l ≤ r < b`, `p = decodeArgminClamped b (stackCodeNat u) l r` satisfies `l ≤ p ≤ r` and
is the leftmost argmin of `u` on `[l, r]`. -/
theorem decodeArgminClamped_stackCodeNat {b : ℕ} (u : Fin b → WithTop α)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < b) :
    let p := decodeArgminClamped b (stackCodeNat u) l r
    l ≤ p ∧ p ≤ r ∧
      ∀ (hp : p < b) (x : Fin b), l ≤ x.val → x.val ≤ r → u ⟨p, hp⟩ ≤ u x := by
  have hcode : encodeNatBits (stackCodeNat u) (2 * b) = stackCodeBits u := by
    unfold stackCodeNat
    rw [← length_stackCodeBits u]
    exact encodeNatBits_decodeNatBits (stackCodeBits u)
  obtain ⟨_, _, hdec1, hdec2, hprev⟩ := stackBuildAux_inv u b le_rfl
  set final := stackBuildAux u b le_rfl
  set dec := final.2.foldl decodeTraceStep (0, [], fun _ ↦ none)
  have hprev_eq : decodePrevSmaller (stackCodeBits u) = dec.2.2 := by
    unfold decodePrevSmaller stackCodeBits
    rw [List.foldl_append]
    have hdec_eq : dec = (b, final.1.map Fin.val, dec.2.2) := by
      rcases dec with ⟨d1, d2, d3⟩
      dsimp only at hdec1 hdec2
      rw [hdec1, hdec2]
    change ((List.replicate final.1.length true).foldl decodeTraceStep dec).2.2 = dec.2.2
    rw [hdec_eq, foldl_replicate_true]
  have hwalk : ∀ (fuel cur : ℕ) (hcur : cur < b),
      l ≤ cur → cur < fuel →
      let p := walkPrev dec.2.2 l fuel cur
      l ≤ p ∧ p ≤ cur ∧
        ∀ (hp : p < b) (x : Fin b), l ≤ x.val → x.val ≤ cur → u ⟨p, hp⟩ ≤ u x := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; exact (Nat.not_lt_zero _ h).elim
    | succ f ih =>
      intro cur hcur hlcur hcf
      unfold walkPrev
      have hspec := hprev ⟨cur, hcur⟩ hcur
      cases hp : dec.2.2 cur with
      | none =>
        rw [hp] at hspec
        refine ⟨hlcur, le_rfl, fun _ x hxl hxcur ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hxcur with hlt | heq
        · exact le_of_lt (hspec x hlt)
        · have : x = ⟨cur, hcur⟩ := Fin.ext heq
          rw [this]
      | some q =>
        rw [hp] at hspec
        obtain ⟨hqb, hqcur, huq, hbetween⟩ := hspec
        dsimp only
        split_ifs with hlq
        · have hqcur' : q < cur := hqcur
          obtain ⟨h1, h2, h3⟩ := ih q hqb hlq (by omega)
          refine ⟨h1, h2.trans (le_of_lt hqcur), fun hp' x hxl hxcur ↦ ?_⟩
          by_cases hxq : x.val ≤ q
          · exact h3 hp' x hxl hxq
          · have hqlt : q < x.val := Nat.lt_of_not_ge hxq
            have hup_uq : u ⟨walkPrev dec.2.2 l f q, hp'⟩ ≤ u ⟨q, hqb⟩ :=
              h3 hp' ⟨q, hqb⟩ hlq le_rfl
            rcases Nat.lt_or_eq_of_le hxcur with hxlt | heq
            · exact (hup_uq.trans huq).trans (le_of_lt (hbetween x hqlt hxlt))
            · have : x = ⟨cur, hcur⟩ := Fin.ext heq
              rw [this]
              exact hup_uq.trans huq
        · refine ⟨hlcur, le_rfl, fun _ x hxl hxcur ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le hxcur with hlt | heq
          · exact le_of_lt (hbetween x (by omega) hlt)
          · have : x = ⟨cur, hcur⟩ := Fin.ext heq
            rw [this]
  obtain ⟨h1, h2, h3⟩ := hwalk b r hr hlr hr
  have hcl : decodeArgminClamped b (stackCodeNat u) l r = walkPrev dec.2.2 l b r := by
    unfold decodeArgminClamped
    rw [hcode, hprev_eq, min_eq_left h2]
  dsimp only
  simp only [hcl]
  exact ⟨h1, h2, h3⟩

end CartesianStack

/-! ### 3. Generic Range-Minimum Argmin & Sparse Table -/

section SparseTable

variable {β : Type u} [LinearOrder β]

/-- Structural recursion helper for `rangeArgmin` on offset `d = r - l`. -/
def rangeArgminAux {m : ℕ} (arr : Fin m → β) (l : ℕ) : ℕ → ℕ
  | 0 => l
  | d + 1 =>
    let prev := rangeArgminAux arr l d
    if h : l + (d + 1) < m ∧ prev < m then
      if arr ⟨l + (d + 1), h.1⟩ < arr ⟨prev, h.2⟩ then l + (d + 1) else prev
    else prev

/-- Compute an argmin index in `[l, r]` of `arr : Fin m → β` (returning `l` when `r ≤ l`). -/
def rangeArgmin {m : ℕ} (arr : Fin m → β) (l r : ℕ) : ℕ :=
  rangeArgminAux arr l (r - l)

/-- `rangeArgmin arr l r` lies in `[l, r]` and achieves the minimum of `arr` on `[l, r]`. -/
theorem rangeArgmin_spec {m : ℕ} (arr : Fin m → β) {l r : ℕ} (hlr : l ≤ r) (hr : r < m) :
    let p := rangeArgmin arr l r
    l ≤ p ∧ p ≤ r ∧ ∀ (hp : p < m) (k : Fin m), l ≤ k.val → k.val ≤ r → arr ⟨p, hp⟩ ≤ arr k := by
  obtain ⟨d, rfl⟩ : ∃ d, r = l + d := ⟨r - l, by omega⟩
  have hsub : ∀ t : ℕ, rangeArgmin arr l (l + t) = rangeArgminAux arr l t := fun t ↦ by
    simp [rangeArgmin]
  dsimp only
  rw [hsub d]
  induction d with
  | zero =>
    simp only [rangeArgminAux]
    refine ⟨le_rfl, by omega, fun hp k hk1 hk2 ↦ ?_⟩
    have : k = ⟨l, hp⟩ := Fin.ext (by dsimp only; omega)
    rw [this]
  | succ d ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega) (by omega)
    have hprev_lt : rangeArgminAux arr l d < m := by omega
    simp only [rangeArgminAux, hr, hprev_lt, and_self, ↓reduceDIte]
    split_ifs with hlt
    · refine ⟨by omega, le_rfl, fun _ k hk1 hk2 ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk2 with hklt | heq
      · exact (le_of_lt hlt).trans (h3 hprev_lt k hk1 (by omega))
      · have : k = ⟨l + (d + 1), hr⟩ := Fin.ext heq
        rw [this]
    · have hle : arr ⟨rangeArgminAux arr l d, hprev_lt⟩ ≤ arr ⟨l + (d + 1), hr⟩ :=
        le_of_not_gt hlt
      refine ⟨h1, by omega, fun hp k hk1 hk2 ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk2 with hklt | heq
      · exact h3 hp k hk1 (by omega)
      · have : k = ⟨l + (d + 1), hr⟩ := Fin.ext heq
        rw [this]
        exact hle

/-- Number of sparse-table levels for length `m`: `Nat.log 2 m + 1`. -/
@[expose] def sparseLevels (m : ℕ) : ℕ := Nat.log 2 m + 1

/-- Explicit value of `sparseLevels m`. -/
theorem sparseLevels_eq (m : ℕ) : sparseLevels m = Nat.log 2 m + 1 := by
  simp [sparseLevels]

/-- Flat sparse-table entry list of length `sparseLevels m * m`, where entry `t * m + i` is
`rangeArgmin arr i (min (i + 2 ^ t - 1) (m - 1))`. -/
def sparseTableEntries {m : ℕ} (arr : Fin m → β) : List ℕ :=
  List.ofFn fun idx : Fin (sparseLevels m * m) ↦
    let t := idx.val / m
    let i := idx.val % m
    rangeArgmin arr i (min (i + 2 ^ t - 1) (m - 1))

/-- Length of `sparseTableEntries arr` is `sparseLevels m * m`. -/
@[simp]
theorem length_sparseTableEntries {m : ℕ} (arr : Fin m → β) :
    (sparseTableEntries arr).length = sparseLevels m * m := by
  simp [sparseTableEntries]

/-- Entry `(t, i)` of `sparseTableEntries arr` equals
`rangeArgmin arr i (min (i + 2 ^ t - 1) (m - 1))`. -/
theorem getElem_sparseTableEntries {m : ℕ} (arr : Fin m → β)
    {t i : ℕ} (ht : t < sparseLevels m) (hi : i < m) :
    have hidx : t * m + i < (sparseTableEntries arr).length := by
      rw [length_sparseTableEntries]
      have ht1 : t + 1 ≤ sparseLevels m := ht
      calc t * m + i < t * m + m := Nat.add_lt_add_left hi _
        _ = (t + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ sparseLevels m * m := Nat.mul_le_mul_right m ht1
    (sparseTableEntries arr)[t * m + i]'hidx =
      rangeArgmin arr i (min (i + 2 ^ t - 1) (m - 1)) := by
  intro hidx
  simp only [sparseTableEntries, List.getElem_ofFn]
  have hm : 0 < m := by omega
  have hdiv : (t * m + i) / m = t := by
    rw [Nat.mul_comm t m, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hmod : (t * m + i) % m = i := by
    rw [Nat.mul_comm t m, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [hdiv, hmod]

/-- Two-interval sparse-table query correctness: comparing `arr` at the two overlapping `2 ^ t`
blocks covering `[l, r]` yields an exact argmin of `arr` on `[l, r]`. -/
theorem sparseTable_query_spec {m : ℕ} (arr : Fin m → β) {l r : ℕ} (hlr : l ≤ r) (hr : r < m) :
    let t := Nat.log 2 (r - l + 1)
    let p₁ := rangeArgmin arr l (min (l + 2 ^ t - 1) (m - 1))
    let p₂ := rangeArgmin arr (r + 1 - 2 ^ t) (min (r + 1 - 2 ^ t + 2 ^ t - 1) (m - 1))
    t < sparseLevels m ∧
    l ≤ p₁ ∧ p₁ ≤ r ∧
    l ≤ p₂ ∧ p₂ ≤ r ∧
    ∀ (hp₁ : p₁ < m) (hp₂ : p₂ < m) (k : Fin m), l ≤ k.val → k.val ≤ r →
      min (arr ⟨p₁, hp₁⟩) (arr ⟨p₂, hp₂⟩) ≤ arr k := by
  intro t p₁ p₂
  have hlen_pos : 0 < r - l + 1 := by omega
  have hpow_le : 2 ^ t ≤ r - l + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpow_gt : r - l + 1 < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) (r - l + 1)
  have hpow_pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have ht_lt : t < sparseLevels m := by
    unfold sparseLevels
    exact Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have hr₁ : min (l + 2 ^ t - 1) (m - 1) = l + 2 ^ t - 1 := by omega
  have hr₂ : min (r + 1 - 2 ^ t + 2 ^ t - 1) (m - 1) = r := by omega
  have hp₁ := rangeArgmin_spec arr (l := l) (r := min (l + 2 ^ t - 1) (m - 1))
    (by omega) (by omega)
  have hp₂ := rangeArgmin_spec arr (l := r + 1 - 2 ^ t)
    (r := min (r + 1 - 2 ^ t + 2 ^ t - 1) (m - 1)) (by omega) (by omega)
  refine ⟨ht_lt, hp₁.1, by omega, by omega, by omega, fun hp₁_lt hp₂_lt k hk1 hk2 ↦ ?_⟩
  by_cases hleft : k.val ≤ l + 2 ^ t - 1
  · exact (min_le_left _ _).trans (hp₁.2.2 hp₁_lt k hk1 (by omega))
  · have hright : r + 1 - 2 ^ t ≤ k.val := by
      rw [pow_succ] at hpow_gt
      omega
    exact (min_le_right _ _).trans (hp₂.2.2 hp₂_lt k hright (by omega))

end SparseTable

end Papers.arxiv_2301_05338
