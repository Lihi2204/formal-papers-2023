module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranta Sarker, Mir Lutfur Rahman, "A
   Huffman based short message service compression technique using adjacent distance array",
   arXiv:2312.12495v1, https://arxiv.org/abs/2312.12495, DOI:
   https://doi.org/10.1504/IJICT.2022.10052558. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Papers.arxiv_2312_12495.Defs

/-!
# Correctness, Prefix-Freeness, and Traversal Savings of ADA Compression

Formalizes the prefix-free coding properties, Huffman optimality foundation, lossless round-trip
correctness, and Huffman tree-traversal reduction of the Adjacent Distance Array (ADA) technique
from Sarker and Rahman (`arXiv:2312.12495v1`, Abstract, Sections 3.3, 4.1–4.2, 5.1–5.2, and 7).

## Main results

* `huffman_codewordSet_isPrefixFree`, `huffman_codewordSet_isUniquelyDecodable`,
  `huffman_lossless_roundtrip`, `huffman_weightedPathLength_optimal`,
  `huffman_optimal_over_prefixFree`, `huffman_optimal_over_uniquelyDecodable`: Huffman coding
  foundation recalled directly from `CslibFrontier.Algorithms.Lean.Huffman`.
* `adjTokenSet_isPrefixFree`, `adjTokenSet_isUniquelyDecodable`: the ADA `'0'`-separator and
  `'1{0/1}'`-prefixed distance token grammar forms a prefix-free and uniquely decodable code.
* `adaDecode_adaEncodeWith`, `adaDecode_adaEncode`, `ada_endToEnd_huffman`: lossless round-trip
  correctness of ADA encoding and decoding, including end-to-end integration with optimal Huffman
  tree construction on any message with at least two distinct symbols.
* `adaDecodeTraversals_adaEncodeWith`, `adaDecodeTraversals_adaEncode_lt`: exact count of Huffman
  tree traversals during ADA decoding equals `msg.length - totalAdjCount`, strictly fewer than
  conventional Huffman decoding whenever at least one character is absorbed into `adjacent`.
-/

public section

namespace Papers.arxiv_2312_12495

open Cslib.Algorithms.Lean.Huffman

universe u

/-! ## Upstream Huffman Foundation (Sections 3.3 and 4.1) -/

/-- Every binary Huffman code tree produces a prefix-free binary codebook
(Section 3.3, `paper.md:85`). -/
theorem huffman_codewordSet_isPrefixFree {α : Type*} (T : CodeTree α) :
    InformationTheory.IsPrefixFree T.codewordSet :=
  T.isPrefixFree_codewordSet

/-- Every non-leaf binary Huffman code tree produces a uniquely decodable binary codebook
(Section 3.3, `paper.md:85`). -/
theorem huffman_codewordSet_isUniquelyDecodable {α : Type*} (l r : CodeTree α) :
    InformationTheory.IsUniquelyDecodable (CodeTree.branch l r).codewordSet :=
  CodeTree.isUniquelyDecodable_codewordSet l r

/-- Lossless round-trip for conventional binary Huffman coding on a non-leaf code tree
(Section 3.3, `paper.md:85`). -/
theorem huffman_lossless_roundtrip {α : Type*} [DecidableEq α] (l r : CodeTree α)
    {msg : List α} {bits : List Bool} (henc : (CodeTree.branch l r).encode msg = some bits) :
    (CodeTree.branch l r).decode bits = some msg :=
  CodeTree.decode_encode l r henc

/-- Minimum weighted external path length optimality of Huffman's construction over all full
binary code trees (Section 4.1, `paper.md:119`). -/
theorem huffman_weightedPathLength_optimal {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {syms : List α} {T : CodeTree α}
    (hw : ∀ a ∈ syms, 0 ≤ w a) (hT : huffman w syms = some T)
    (T' : CodeTree α) (hT' : T'.leaves.Perm syms) :
    T.weightedPathLength w ≤ T'.weightedPathLength w :=
  huffman_optimal hw hT T' hT'

/-- Minimum weighted path length optimality of Huffman's construction over all injective
prefix-free binary codes (Section 4.1, `paper.md:119`). -/
theorem huffman_optimal_over_prefixFree {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : CodeTree α} (hT : huffman w syms = some T)
    {code : α → List Bool} (hinj : Set.InjOn code {a | a ∈ syms})
    (hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms})) :
    T.weightedPathLength w ≤ (syms.map fun a ↦ (code a).length • w a).sum :=
  huffman_optimal_isPrefixFree hne hnodup hw hT hinj hpf

/-- Minimum weighted path length optimality of Huffman's construction over all injective
uniquely decodable binary codes (Section 4.1, `paper.md:119`). -/
theorem huffman_optimal_over_uniquelyDecodable {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : CodeTree α} (hT : huffman w syms = some T)
    {code : α → List Bool} (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms})) :
    T.weightedPathLength w ≤ (syms.map fun a ↦ (code a).length • w a).sum :=
  huffman_optimal_isUniquelyDecodable hne hnodup hw hT hinj hud

/-- Any Huffman code tree constructed from at least two symbols is an internal branch node. -/
theorem huffman_branch_of_two_le {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {syms : List α} {T : CodeTree α}
    (hlen : 2 ≤ syms.length) (hw : ∀ a ∈ syms, 0 ≤ w a) (hT : huffman w syms = some T) :
    ∃ l r : CodeTree α, T = CodeTree.branch l r := by
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨T₀, hT₀, _, hperm⟩ := huffman_spec hne hw
  obtain rfl : T₀ = T := Option.some.inj (hT₀.symm.trans hT)
  cases T₀ with
  | leaf a =>
    have h1 : (CodeTree.leaf a).leaves.length = syms.length := hperm.length_eq
    simp only [CodeTree.leaves_leaf, List.length_singleton] at h1
    omega
  | branch l r => exact ⟨l, r, rfl⟩

/-! ## Equations (1)–(2) and ADA Stream Token Prefix-Freeness -/

/-- Exact equivalence between the threshold bound `|S_adj - S_base| ≤ 2^x - 1` (Equations (1)–(2))
and fitting strictly below `2^x` in `x`-bit unsigned binary representation. -/
theorem charDist_le_threshold_iff_lt_pow (x : ℕ) (base adj : Char) :
    charDist base adj ≤ threshold x ↔ charDist base adj < 2 ^ x := by
  have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by omega)
  rw [threshold_eq_pow_sub_one]
  omega

/-- Standalone round-trip for a single `(x + 2)`-bit signed distance entry. -/
theorem decodeSignedDist_encodeSignedDist (x : ℕ) (d : ℤ) (hd : d.natAbs ≤ threshold x) :
    decodeSignedDist x (encodeSignedDist x d) = some (d, []) := by
  simpa only [List.append_nil] using decodeSignedDist_encodeSignedDist_append x d hd []

/-- The empty bit string is not a valid ADA stream token. -/
theorem nil_notMem_adjTokenSet (x : ℕ) : [] ∉ adjTokenSet x := by
  rw [mem_adjTokenSet_iff]
  rintro (h | ⟨d, _, h⟩)
  · exact List.cons_ne_nil _ _ h.symm
  · exact encodeSignedDist_ne_nil x d h.symm

/-- The ADA `adjacent` token set (1-bit `'0'` separator together with `(x + 2)`-bit `'1{0/1}'`
distance codewords) satisfies Mathlib's `InformationTheory.IsPrefixFree`. -/
theorem adjTokenSet_isPrefixFree (x : ℕ) :
    InformationTheory.IsPrefixFree (adjTokenSet x) := by
  intro w₁ hw₁ w₂ hw₂ hpref
  rw [mem_adjTokenSet_iff] at hw₁ hw₂
  rcases hw₁ with rfl | ⟨d₁, _, rfl⟩ <;> rcases hw₂ with rfl | ⟨d₂, _, rfl⟩
  · rfl
  · exact absurd hpref (not_sep_prefix_encodeSignedDist x d₂)
  · exact absurd hpref (not_encodeSignedDist_prefix_sep x d₁)
  · rcases hpref with ⟨t, ht⟩
    have hlen : (encodeSignedDist x d₁).length + t.length = (encodeSignedDist x d₂).length := by
      rw [← List.length_append, ht]
    simp only [length_encodeSignedDist] at hlen
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht0
    simpa only [List.append_nil] using ht

/-- The ADA `adjacent` token set is uniquely decodable (Section 4.2.1). -/
theorem adjTokenSet_isUniquelyDecodable (x : ℕ) :
    InformationTheory.IsUniquelyDecodable (adjTokenSet x) :=
  (adjTokenSet_isPrefixFree x).isUniquelyDecodable (nil_notMem_adjTokenSet x)

/-! ## Lossless Round-Trip Correctness (Sections 4.2.1–4.2.2 and 5.1–5.2) -/

private theorem encodeSym_ne_nil_of_branch {l r : CodeTree Char} {a : Char}
    (h : (CodeTree.branch l r).encodeSym a = some []) : False := by
  have hmem := CodeTree.mem_codewords_of_encodeSym h
  simp [CodeTree.codewords] at hmem

private theorem decodeAdjRun_encodeAdjRun_aux (x : ℕ) (base : Char) (adjs : List Char)
    (tail : List Bool) (htail : tail = [] ∨ ∃ rest, tail = false :: rest)
    (hdist : ∀ a ∈ adjs, charDist base a ≤ threshold x) :
    decodeAdjRun x base (encodeAdjRun x ⟨base, adjs⟩ ++ tail) =
      some (adjs, match tail with | false :: rest => rest | _ => []) := by
  induction adjs with
  | nil =>
    rcases htail with rfl | ⟨rest, rfl⟩
    · simp
    · simp
  | cons a rest ih =>
    have ha : charDist base a ≤ threshold x := hdist a List.mem_cons_self
    have hrest : ∀ c ∈ rest, charDist base c ≤ threshold x :=
      fun c hc ↦ hdist c (List.mem_cons_of_mem a hc)
    rw [encodeAdjRun_cons, List.append_assoc,
      decodeAdjRun_encodeSignedDist_append x base a _ ha, ih hrest]
    rfl

/-- Decoding a single run's adjacent stream terminated by EOF (`[]`) recovers `r.adjs`. -/
theorem decodeAdjRun_encodeAdjRun_eof (x : ℕ) (r : AdaRun)
    (hdist : ∀ a ∈ r.adjs, charDist r.base a ≤ threshold x) :
    decodeAdjRun x r.base (encodeAdjRun x r) = some (r.adjs, []) := by
  simpa only [List.append_nil] using
    decodeAdjRun_encodeAdjRun_aux x r.base r.adjs [] (Or.inl rfl) hdist

/-- Decoding a single run's adjacent stream followed by a `'0'` separator recovers `r.adjs`
and leaves the remaining bit stream `rest`. -/
theorem decodeAdjRun_encodeAdjRun_sep (x : ℕ) (r : AdaRun) (rest : List Bool)
    (hdist : ∀ a ∈ r.adjs, charDist r.base a ≤ threshold x) :
    decodeAdjRun x r.base (encodeAdjRun x r ++ false :: rest) = some (r.adjs, rest) := by
  simpa using decodeAdjRun_encodeAdjRun_aux x r.base r.adjs (false :: rest)
    (Or.inr ⟨rest, rfl⟩) hdist

private theorem adaDecodeLoop_runs (l r : CodeTree Char) (x : ℕ) (runs : List AdaRun)
    {enc : List Bool}
    (henc : (CodeTree.branch l r).encode (runs.map AdaRun.base) = some enc)
    (hdist : ∀ run ∈ runs, ∀ a ∈ run.adjs, charDist run.base a ≤ threshold x) :
    adaDecodeLoop l r x enc (encodeAdjRuns x runs) = some ((runs.map AdaRun.toList).flatten) := by
  induction runs generalizing enc with
  | nil =>
    simp only [List.map_nil, CodeTree.encode, Option.some.injEq] at henc
    subst henc
    simp
  | cons run rs ih =>
    simp only [List.map_cons, CodeTree.encode, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at henc
    rcases henc with ⟨cw, hcw, encRest, hencRest, rfl⟩
    cases hcw_nil : cw with
    | nil =>
      subst hcw_nil
      exact absurd hcw encodeSym_ne_nil_of_branch
    | cons b bs =>
      subst hcw_nil
      have hd1 : CodeTree.decodeOne (.branch l r) (b :: (bs ++ encRest)) =
          some (run.base, encRest) := by
        simpa only [List.cons_append] using
          CodeTree.decodeOne_append_of_mem_codewords
            (CodeTree.mem_codewords_of_encodeSym hcw) encRest
      have hrunDist : ∀ a ∈ run.adjs, charDist run.base a ≤ threshold x :=
        hdist run List.mem_cons_self
      have hrsDist : ∀ run' ∈ rs, ∀ a ∈ run'.adjs, charDist run'.base a ≤ threshold x :=
        fun run' hr' ↦ hdist run' (List.mem_cons_of_mem run hr')
      cases rs with
      | nil =>
        simp only [List.map_nil, CodeTree.encode, Option.some.injEq] at hencRest
        subst hencRest
        have hadj := decodeAdjRun_encodeAdjRun_eof x run hrunDist
        rw [List.cons_append, encodeAdjRuns_singleton,
          adaDecodeLoop_step l r x hd1 hadj, adaDecodeLoop_nil_nil]
        simp [AdaRun.toList_eq_cons]
      | cons r' rs' =>
        have hadj := decodeAdjRun_encodeAdjRun_sep x run (encodeAdjRuns x (r' :: rs')) hrunDist
        rw [List.cons_append, encodeAdjRuns_cons_cons,
          adaDecodeLoop_step l r x hd1 hadj, ih hencRest hrsDist]
        simp [AdaRun.toList_eq_cons]

/-- **General Lossless ADA Round-Trip**: for any non-leaf Huffman code tree `branch l r`, any
magnitude bit-width `x`, and any absorption predicate `canAbsorb` respecting Equation (1)
(`|a - b| ≤ 2^x - 1`), `adaDecode` recovers the exact original message `msg`. -/
theorem adaDecode_adaEncodeWith (l r : CodeTree Char) (x : ℕ)
    {canAbsorb : Char → Char → Bool}
    (hbound : ∀ b a, canAbsorb b a = true → charDist b a ≤ threshold x)
    {msg : List Char} {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb (CodeTree.branch l r) x msg = some data) :
    adaDecode (CodeTree.branch l r) x data = some msg := by
  rw [adaEncodeWith_eq_some_iff] at henc
  rcases henc with ⟨enc, hcode, rfl⟩
  rw [adaDecode_branch]
  have hdist : ∀ run ∈ partitionRuns canAbsorb msg,
      ∀ a ∈ run.adjs, charDist run.base a ≤ threshold x :=
    fun run hrun a ha ↦ hbound run.base a (forall_adjs_partitionRuns canAbsorb msg run hrun a ha)
  rw [adaDecodeLoop_runs l r x (partitionRuns canAbsorb msg) hcode hdist,
    flatten_partitionRuns]

/-- **Canonical Lossless ADA Round-Trip** (Sections 4.2.1–4.2.2 and 5.1–5.2): under the paper's
two-condition absorption rule `adaCondition`, encoding and decoding with any non-leaf code tree
is exact (`adaDecode T x data = some msg`). -/
theorem adaDecode_adaEncode (l r : CodeTree Char) (x : ℕ)
    {msg : List Char} {data : AdaEncoded}
    (henc : adaEncode (CodeTree.branch l r) x msg = some data) :
    adaDecode (CodeTree.branch l r) x data = some msg :=
  adaDecode_adaEncodeWith l r x
    (fun _ _ h ↦ charDist_le_threshold_of_adaCondition h) henc

/-- Every base symbol of `partitionRuns canAbsorb msg` appears in `msg`. -/
theorem mem_of_mem_baseSymbols (canAbsorb : Char → Char → Bool) {msg : List Char} {c : Char}
    (hc : c ∈ baseSymbols canAbsorb msg) : c ∈ msg := by
  rw [← flatten_partitionRuns canAbsorb msg]
  rw [baseSymbols_eq_map_base, List.mem_map] at hc
  rcases hc with ⟨run, hrun, rfl⟩
  exact List.mem_flatten.mpr
    ⟨run.toList, List.mem_map.mpr ⟨run, hrun, rfl⟩, by rw [AdaRun.toList_eq_cons]; simp⟩

/-- Whenever every character of `msg` is a leaf of `T`, `adaEncodeWith` succeeds. -/
theorem exists_adaEncodeWith_of_subset_leaves (canAbsorb : Char → Char → Bool)
    {T : CodeTree Char} (x : ℕ) {msg : List Char}
    (hmsg : ∀ c ∈ msg, c ∈ T.leaves) :
    ∃ data : AdaEncoded, adaEncodeWith canAbsorb T x msg = some data := by
  have hbases : ∀ c ∈ (partitionRuns canAbsorb msg).map AdaRun.base, c ∈ T.leaves :=
    fun c hc ↦ hmsg c (mem_of_mem_baseSymbols canAbsorb (by rwa [baseSymbols_eq_map_base]))
  obtain ⟨enc, henc⟩ := CodeTree.exists_encode_of_subset_leaves hbases
  exact ⟨⟨enc, encodeAdjRuns x (partitionRuns canAbsorb msg)⟩,
    adaEncodeWith_eq_some_iff.mpr ⟨enc, henc, rfl⟩⟩

/-- Whenever every character of `msg` is a leaf of `T`, `adaEncode T x msg` succeeds. -/
theorem exists_adaEncode_of_subset_leaves {T : CodeTree Char} (x : ℕ) {msg : List Char}
    (hmsg : ∀ c ∈ msg, c ∈ T.leaves) :
    ∃ data : AdaEncoded, adaEncode T x msg = some data :=
  exists_adaEncodeWith_of_subset_leaves (adaCondition T x) x hmsg

/-- **End-to-End Huffman + ADA Lossless Compression Theorem**: for any SMS message `msg`
containing at least two distinct characters and any threshold width `x`, constructing the
frequency-optimal Huffman tree `T` on `msg.dedup` yields a non-leaf tree `T` with optimal
weighted path length such that `adaEncode T x msg` succeeds and `adaDecode T x` recovers `msg`
losslessly. -/
theorem ada_endToEnd_huffman (x : ℕ) {msg : List Char} (hdistinct : 2 ≤ msg.dedup.length) :
    ∃ (T : CodeTree Char) (data : AdaEncoded),
      huffman (fun c ↦ msg.count c) msg.dedup = some T ∧
      T.leaves.Perm msg.dedup ∧
      (∀ T' : CodeTree Char, T'.leaves.Perm msg.dedup →
        T.weightedPathLength (fun c ↦ msg.count c) ≤
          T'.weightedPathLength (fun c ↦ msg.count c)) ∧
      adaEncode T x msg = some data ∧
      adaDecode T x data = some msg := by
  have hne : msg.dedup ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hw : ∀ c ∈ msg.dedup, 0 ≤ msg.count c := fun _ _ ↦ Nat.zero_le _
  obtain ⟨T, hT, _, hperm⟩ := huffman_spec hne hw
  obtain ⟨l, r, rfl⟩ := huffman_branch_of_two_le hdistinct hw hT
  have hsub : ∀ c ∈ msg, c ∈ (CodeTree.branch l r).leaves :=
    fun c hc ↦ hperm.symm.subset (List.mem_dedup.mpr hc)
  obtain ⟨data, hdata⟩ := exists_adaEncode_of_subset_leaves x hsub
  exact ⟨CodeTree.branch l r, data, hT, hperm,
    fun T' hT' ↦ huffman_optimal hw hT T' hT',
    hdata, adaDecode_adaEncode l r x hdata⟩

/-! ## Huffman Tree Traversal Reduction (Abstract, Sections 4.2.2 and 7) -/

/-- Exact message-length partition into base symbols (`encoded`) and adjacent symbols
(`adjacent`). -/
theorem length_eq_baseSymbols_add_totalAdjCount (canAbsorb : Char → Char → Bool)
    (msg : List Char) :
    msg.length = (baseSymbols canAbsorb msg).length + totalAdjCount canAbsorb msg := by
  have hflat : msg.length = (((partitionRuns canAbsorb msg).map AdaRun.toList).flatten).length := by
    rw [flatten_partitionRuns]
  rw [hflat, length_baseSymbols, totalAdjCount_eq_length_adjSymbols, adjSymbols_eq_flatten_adjs]
  induction partitionRuns canAbsorb msg with
  | nil => simp
  | cons run rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, AdaRun.length_toList,
      List.length_cons] at ih ⊢
    omega

private theorem adaDecodeTraversalsLoop_runs (l r : CodeTree Char) (x : ℕ) (runs : List AdaRun)
    {enc : List Bool}
    (henc : (CodeTree.branch l r).encode (runs.map AdaRun.base) = some enc)
    (hdist : ∀ run ∈ runs, ∀ a ∈ run.adjs, charDist run.base a ≤ threshold x) :
    adaDecodeTraversalsLoop l r x enc (encodeAdjRuns x runs) = some runs.length := by
  induction runs generalizing enc with
  | nil =>
    simp only [List.map_nil, CodeTree.encode, Option.some.injEq] at henc
    subst henc
    simp
  | cons run rs ih =>
    simp only [List.map_cons, CodeTree.encode, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at henc
    rcases henc with ⟨cw, hcw, encRest, hencRest, rfl⟩
    cases hcw_nil : cw with
    | nil =>
      subst hcw_nil
      exact absurd hcw encodeSym_ne_nil_of_branch
    | cons b bs =>
      subst hcw_nil
      have hd1 : CodeTree.decodeOne (.branch l r) (b :: (bs ++ encRest)) =
          some (run.base, encRest) := by
        simpa only [List.cons_append] using
          CodeTree.decodeOne_append_of_mem_codewords
            (CodeTree.mem_codewords_of_encodeSym hcw) encRest
      have hrunDist : ∀ a ∈ run.adjs, charDist run.base a ≤ threshold x :=
        hdist run List.mem_cons_self
      have hrsDist : ∀ run' ∈ rs, ∀ a ∈ run'.adjs, charDist run'.base a ≤ threshold x :=
        fun run' hr' ↦ hdist run' (List.mem_cons_of_mem run hr')
      cases rs with
      | nil =>
        simp only [List.map_nil, CodeTree.encode, Option.some.injEq] at hencRest
        subst hencRest
        rw [List.cons_append,
          adaDecodeTraversalsLoop_step l r x hd1
            (by simpa using decodeAdjRun_encodeAdjRun_eof x run hrunDist),
          adaDecodeTraversalsLoop_nil_nil]
        rfl
      | cons r' rs' =>
        have hadj := decodeAdjRun_encodeAdjRun_sep x run (encodeAdjRuns x (r' :: rs')) hrunDist
        rw [List.cons_append, encodeAdjRuns_cons_cons,
          adaDecodeTraversalsLoop_step l r x hd1 hadj, ih hencRest hrsDist]
        rfl

/-- **Exact Huffman Tree Traversal Count** (Abstract, Sections 4.2.2 and 7): ADA decoding
performs exactly `msg.length - totalAdjCount` root-to-leaf Huffman tree traversals, bypassing
tree traversal completely for all `totalAdjCount` adjacent characters. -/
theorem adaDecodeTraversals_adaEncodeWith (l r : CodeTree Char) (x : ℕ)
    {canAbsorb : Char → Char → Bool}
    (hbound : ∀ b a, canAbsorb b a = true → charDist b a ≤ threshold x)
    {msg : List Char} {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb (CodeTree.branch l r) x msg = some data) :
    adaDecodeTraversals (CodeTree.branch l r) x data =
      some (msg.length - totalAdjCount canAbsorb msg) := by
  rw [adaEncodeWith_eq_some_iff] at henc
  rcases henc with ⟨enc, hcode, rfl⟩
  rw [adaDecodeTraversals_branch]
  have hdist : ∀ run ∈ partitionRuns canAbsorb msg,
      ∀ a ∈ run.adjs, charDist run.base a ≤ threshold x :=
    fun run hrun a ha ↦ hbound run.base a (forall_adjs_partitionRuns canAbsorb msg run hrun a ha)
  rw [adaDecodeTraversalsLoop_runs l r x (partitionRuns canAbsorb msg) hcode hdist]
  have hlen := length_eq_baseSymbols_add_totalAdjCount canAbsorb msg
  rw [length_baseSymbols] at hlen
  congr 1
  omega

/-- Whenever at least one character is encoded in `adjacent`, canonical ADA decoding executes
strictly fewer Huffman tree traversals than the message length `msg.length`. -/
theorem adaDecodeTraversals_adaEncode_lt (l r : CodeTree Char) (x : ℕ)
    {msg : List Char} {data : AdaEncoded}
    (henc : adaEncode (CodeTree.branch l r) x msg = some data)
    (hpos : 0 < totalAdjCount (adaCondition (CodeTree.branch l r) x) msg) :
    ∃ steps : ℕ, adaDecodeTraversals (CodeTree.branch l r) x data = some steps ∧
      steps < msg.length := by
  refine ⟨msg.length - totalAdjCount (adaCondition (CodeTree.branch l r) x) msg,
    adaDecodeTraversals_adaEncodeWith l r x
      (fun _ _ h ↦ charDist_le_threshold_of_adaCondition h) henc, ?_⟩
  have hlen := length_eq_baseSymbols_add_totalAdjCount (adaCondition (CodeTree.branch l r) x) msg
  omega

end Papers.arxiv_2312_12495
