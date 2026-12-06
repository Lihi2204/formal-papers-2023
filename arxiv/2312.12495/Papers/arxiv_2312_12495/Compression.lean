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

public import Papers.arxiv_2312_12495.Correctness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Memory Equations, Compression Bounds, and SMS Capacity Metrics

Formalizes the bit-length memory formulas (Equations (3)–(5)), the `2k`-bit discrepancy between
literal Equation (4) and the Section 4.2.1 `'1{0/1}'`-prefixed distance encoding, the bit-savings
guarantee of Section 5.1 Condition 2, alphabet-bounded compression guarantees against traditional
GSM 7-bit encoding (both on the two-file payload and on full Equation (5) total memory including
Huffman tree header `H_T`), and the SMS capacity and enhancement formulas of Sections 3.1 and
6.1–6.2 (`arXiv:2312.12495v1`, Tables 1, 5, and 6).

## Main results

* `count_msg_eq_base_add_adj`, `abatementCount_le_count`: exact symbol frequency conservation
  `F_i = (F_i - A_i) + A_i` with `A_i ≤ F_i`.
* `length_encoded_eq_delta1`: exact `encoded` bit-length identity `δ₁ = ∑ (F_i - A_i) * C_i`
  (Equation (3)).
* `length_adjacent_eq_delta2Exact_add_separators`, `length_adjacent_eq_pred_add_mul`: exact
  `adjacent` bit-length identity `δ₂^exact + S_N = k * (x + 2) + S_N = (L - 1) + k * (x + 1)`
  (repaired Equation (4) + `S_N`, matching Table 5).
* `length_adjacent_eq_delta2Literal_add_two_mul`, `literal_eq4_undercounts_of_adj_pos`: exact
  `2k`-bit undercount of literal Equation (4) (`δ₂ = k * x`) whenever `k > 0`.
* `totalPayloadBits_add_header_eq_totalMemoryExact`: exact total memory formula
  `δ = δ₁ + δ₂^exact + H_T + S_N` (Equation (5)).
* `ada_totalBits_le_huffman_add_sep_sub_adj`: Section 5.1 Condition 2 guarantees every absorbed
  character saves at least 1 bit relative to emitting a new base symbol and separator.
* `ada_strictly_beats_gsm7_of_alphabet_le_64`, `ada_exceeds_200_chars_of_alphabet_le_16`,
  `ada_totalMemoryExact_beats_gsm7_of_alphabet_le_32`,
  `ada_totalMemoryExact_exceeds_200_chars_of_alphabet_le_16`: unconditional compression guarantees
  against GSM 7-bit (`< 7` bits/char) and the 200-character SMS threshold (`< 5.6` bits/char,
  `> 200` adjusted characters) on optimal Huffman trees, both on the two-file payload and with
  explicit Huffman tree header `H_T`.
* `smsCapacity_table1`, `maxCharsAdjusted_gt_200_iff`, `maxCharsAdjusted_gt_160_iff`,
  `charEnhancementPct_pos_iff`: exact Table 1 and Tables 5–6 metric characterizations.
-/

public section

namespace Papers.arxiv_2312_12495

open Cslib.Algorithms.Lean.Huffman

/-! ## Symbol Frequency Conservation and Equation (3) -/

private theorem count_flatten_runs (runs : List AdaRun) (c : Char) :
    ((runs.map AdaRun.toList).flatten).count c =
      (runs.map AdaRun.base).count c + ((runs.map AdaRun.adjs).flatten).count c := by
  induction runs with
  | nil => simp
  | cons run rs ih =>
    simp only [List.map_cons, List.flatten_cons, AdaRun.toList_eq_cons, List.count_append,
      List.count_cons, ih]
    omega

/-- Exact symbol frequency conservation: each character's message frequency `F_i` splits into
occurrences kept in `encoded` plus its abatement count `A_i` moved into `adjacent`. -/
theorem count_msg_eq_base_add_adj (canAbsorb : Char → Char → Bool) (msg : List Char) (c : Char) :
    msg.count c = (baseSymbols canAbsorb msg).count c + abatementCount canAbsorb msg c := by
  have hflat : msg = ((partitionRuns canAbsorb msg).map AdaRun.toList).flatten :=
    (flatten_partitionRuns canAbsorb msg).symm
  conv_lhs => rw [hflat]
  exact count_flatten_runs (partitionRuns canAbsorb msg) c

/-- The abatement count `A_i` never exceeds the total message frequency `F_i` of symbol `c`. -/
theorem abatementCount_le_count (canAbsorb : Char → Char → Bool) (msg : List Char) (c : Char) :
    abatementCount canAbsorb msg c ≤ msg.count c := by
  have h := count_msg_eq_base_add_adj canAbsorb msg c
  omega

/-- Number of occurrences of `c` remaining in `encoded` equals `F_i - A_i`. -/
theorem count_baseSymbols_eq_sub (canAbsorb : Char → Char → Bool) (msg : List Char) (c : Char) :
    (baseSymbols canAbsorb msg).count c = msg.count c - abatementCount canAbsorb msg c := by
  have h := count_msg_eq_base_add_adj canAbsorb msg c
  omega

/-- **Equation (3)** (Section 4.2.1, `paper.md:163`): when `T.leaves.Nodup`, the bit length of
the `encoded` file equals `δ₁ = ∑ (F_i - A_i) * C_i`. -/
theorem length_encoded_eq_delta1 (canAbsorb : Char → Char → Bool) {T : CodeTree Char}
    (hnodup : T.leaves.Nodup) (x : ℕ) {msg : List Char} {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb T x msg = some data) :
    data.encoded.length = delta1 T canAbsorb msg := by
  rw [adaEncodeWith_eq_some_iff] at henc
  rcases henc with ⟨enc, hcode, rfl⟩
  dsimp only
  rw [CodeTree.length_encode_eq_weightedPathLength_count hnodup hcode,
    CodeTree.weightedPathLength_eq_sum_codewords, delta1_eq_sum_codewords]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [Nat.nsmul_eq_mul, Nat.mul_comm, ← baseSymbols_eq_map_base]
  exact congrArg (· * p.2.length) (count_baseSymbols_eq_sub canAbsorb msg p.1)

/-- Exact Huffman weighted-path-length conservation: `δ₁` plus the Huffman bit cost of the
abated occurrences equals the pure Huffman weighted path length of `msg`. -/
theorem delta1_add_abatement_wpl (canAbsorb : Char → Char → Bool) (T : CodeTree Char)
    (msg : List Char) :
    delta1 T canAbsorb msg + T.weightedPathLength (abatementCount canAbsorb msg) =
      T.weightedPathLength (fun c ↦ msg.count c) := by
  rw [CodeTree.weightedPathLength_eq_sum_codewords, CodeTree.weightedPathLength_eq_sum_codewords,
    delta1_eq_sum_codewords]
  induction T.codewords with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.nsmul_eq_mul] at ih ⊢
    have hle : abatementCount canAbsorb msg p.1 ≤ msg.count p.1 :=
      abatementCount_le_count canAbsorb msg p.1
    have hsplit : (msg.count p.1 - abatementCount canAbsorb msg p.1) * p.2.length +
        p.2.length * abatementCount canAbsorb msg p.1 = p.2.length * msg.count p.1 := by
      rw [Nat.mul_comm p.2.length (abatementCount canAbsorb msg p.1),
        Nat.mul_comm p.2.length (msg.count p.1), ← Nat.add_mul, Nat.sub_add_cancel hle]
    omega

/-! ## Exact `adjacent` Bit Length, Repaired Equation (4), and Equation (5) -/

/-- **Repaired Equation (4) + Separators** (Section 4.2.1, `paper.md:146-185`): the exact bit
length of the `adjacent` file equals `δ₂^exact + S_N = k * (x + 2) + S_N`. -/
theorem length_adjacent_eq_delta2Exact_add_separators (canAbsorb : Char → Char → Bool)
    (T : CodeTree Char) (x : ℕ) {msg : List Char} {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb T x msg = some data) :
    data.adjacent.length = delta2Exact x canAbsorb msg + separatorCount canAbsorb msg := by
  rw [adaEncodeWith_eq_some_iff] at henc
  rcases henc with ⟨enc, _, rfl⟩
  rw [delta2Exact_eq_mul, totalAdjCount_eq_length_adjSymbols, adjSymbols_eq_flatten_adjs,
    separatorCount_eq_pred_runs]
  exact length_encodeAdjRuns x (partitionRuns canAbsorb msg)

/-- For any nonempty message `msg`, `separatorCount + totalAdjCount = msg.length - 1`. -/
theorem separatorCount_add_totalAdjCount (canAbsorb : Char → Char → Bool) {msg : List Char}
    (hne : msg ≠ []) :
    separatorCount canAbsorb msg + totalAdjCount canAbsorb msg = msg.length - 1 := by
  have hruns : 1 ≤ (partitionRuns canAbsorb msg).length :=
    List.length_pos_iff_ne_nil.mpr (partitionRuns_ne_nil_of_ne_nil canAbsorb hne)
  have hlen := length_eq_baseSymbols_add_totalAdjCount canAbsorb msg
  rw [length_baseSymbols] at hlen
  rw [separatorCount_eq_pred_runs]
  omega

/-- Closed-form `adjacent` bit length `(L - 1) + k * (x + 1)` for any nonempty message of length
`L`, matching every test case in Table 5 (`paper.md:306-368`). -/
theorem length_adjacent_eq_pred_add_mul (canAbsorb : Char → Char → Bool)
    (T : CodeTree Char) (x : ℕ) {msg : List Char} (hne : msg ≠ []) {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb T x msg = some data) :
    data.adjacent.length = (msg.length - 1) + totalAdjCount canAbsorb msg * (x + 1) := by
  rw [length_adjacent_eq_delta2Exact_add_separators canAbsorb T x henc, delta2Exact_eq_mul,
    adjCodeLen_eq_add_two]
  have hsep := separatorCount_add_totalAdjCount canAbsorb hne
  have hmul : totalAdjCount canAbsorb msg * (x + 2) =
      totalAdjCount canAbsorb msg * (x + 1) + totalAdjCount canAbsorb msg := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- Exact discrepancy between the `adjacent` file length and the paper's literal Equation (4)
(`δ₂ = k * x`): literal Equation (4) omits the 2-bit `'1{0/1}'` header on each of the `k`
adjacent distance entries, differing by exactly `2 * k` bits. -/
theorem length_adjacent_eq_delta2Literal_add_two_mul (canAbsorb : Char → Char → Bool)
    (T : CodeTree Char) (x : ℕ) {msg : List Char} {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb T x msg = some data) :
    data.adjacent.length =
      delta2Literal x canAbsorb msg + separatorCount canAbsorb msg +
        2 * totalAdjCount canAbsorb msg := by
  rw [length_adjacent_eq_delta2Exact_add_separators canAbsorb T x henc, delta2Exact_eq_mul,
    delta2Literal_eq_mul, adjCodeLen_eq_add_two, Nat.mul_add]
  omega

/-- Whenever at least one character is absorbed into `adjacent` (`0 < totalAdjCount`), the
literal Equation (4) formula `δ₂^lit + S_N` strictly undercounts the true `adjacent` bit length. -/
theorem literal_eq4_undercounts_of_adj_pos (canAbsorb : Char → Char → Bool)
    (T : CodeTree Char) (x : ℕ) {msg : List Char} {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb T x msg = some data)
    (hpos : 0 < totalAdjCount canAbsorb msg) :
    delta2Literal x canAbsorb msg + separatorCount canAbsorb msg < data.adjacent.length := by
  rw [length_adjacent_eq_delta2Literal_add_two_mul canAbsorb T x henc]
  omega

/-- **Equation (5)** (Section 4.2.1, `paper.md:184`, with repaired `δ₂^exact`): total SMS memory
equals `encoded.length + adjacent.length + H_T = δ₁ + δ₂^exact + H_T + S_N`. -/
theorem totalPayloadBits_add_header_eq_totalMemoryExact (canAbsorb : Char → Char → Bool)
    {T : CodeTree Char} (hnodup : T.leaves.Nodup) (x headerBits : ℕ)
    {msg : List Char} {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb T x msg = some data) :
    data.encoded.length + data.adjacent.length + headerBits =
      totalMemoryExact T canAbsorb x headerBits msg := by
  rw [length_encoded_eq_delta1 canAbsorb hnodup x henc,
    length_adjacent_eq_delta2Exact_add_separators canAbsorb T x henc,
    totalMemoryExact_eq_sum]
  omega

/-! ## Section 5.1 Condition 2 Bit-Savings and Pure-Huffman Comparison -/

private theorem length_encode_ge_mul {T : CodeTree Char} {k : ℕ} :
    ∀ {L : List Char} {bits : List Bool},
      T.encode L = some bits →
      (∀ a ∈ L, ∀ cw, T.encodeSym a = some cw → k ≤ cw.length) →
      L.length * k ≤ bits.length
  | [], _, henc, _ => by
    simp only [CodeTree.encode, Option.some.injEq] at henc
    subst henc
    simp
  | a :: rest, bits, henc, hlen => by
    simp only [CodeTree.encode, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at henc
    rcases henc with ⟨cw, hcw, tail, htail, rfl⟩
    have ha : k ≤ cw.length := hlen a List.mem_cons_self cw hcw
    have hrest : rest.length * k ≤ tail.length :=
      length_encode_ge_mul htail (fun b hb ↦ hlen b (List.mem_cons_of_mem a hb))
    simp only [List.length_cons, List.length_append, Nat.succ_mul]
    omega

/-- Under Section 5.1 Condition 2 (`adaCondition`), the Huffman bit cost of all abated occurrences
is at least `totalAdjCount * (x + 2) = δ₂^exact`. -/
theorem delta2Exact_le_abatement_wpl {T : CodeTree Char} (hnodup : T.leaves.Nodup) (x : ℕ)
    (msg : List Char) :
    delta2Exact x (adaCondition T x) msg ≤
      T.weightedPathLength (abatementCount (adaCondition T x) msg) := by
  have hall : ∀ a ∈ adjSymbols (adaCondition T x) msg,
      ∃ cw, T.encodeSym a = some cw ∧ adjCodeLen x ≤ cw.length := by
    intro a ha
    rw [adjSymbols_eq_flatten_adjs, List.mem_flatten] at ha
    rcases ha with ⟨adjs, hadjs, ha'⟩
    rw [List.mem_map] at hadjs
    rcases hadjs with ⟨run, hrun, rfl⟩
    exact exists_encodeSym_ge_of_adaCondition
      (forall_adjs_partitionRuns (adaCondition T x) msg run hrun a ha')
  have hsub : ∀ a ∈ adjSymbols (adaCondition T x) msg, a ∈ T.leaves := by
    intro a ha
    obtain ⟨cw, hcw, _⟩ := hall a ha
    rw [← CodeTree.map_fst_codewords]
    exact List.mem_map.mpr ⟨(a, cw), CodeTree.mem_codewords_of_encodeSym hcw, rfl⟩
  obtain ⟨bits, hbits⟩ := CodeTree.exists_encode_of_subset_leaves hsub
  have hlen : (adjSymbols (adaCondition T x) msg).length * adjCodeLen x ≤ bits.length := by
    apply length_encode_ge_mul hbits
    intro a ha cw hcw
    obtain ⟨cw', hcw', hle⟩ := hall a ha
    have heq : cw' = cw := Option.some.inj (hcw'.symm.trans hcw)
    exact heq ▸ hle
  have hwpl : bits.length =
      T.weightedPathLength (abatementCount (adaCondition T x) msg) :=
    CodeTree.length_encode_eq_weightedPathLength_count hnodup hbits
  rw [delta2Exact_eq_mul, totalAdjCount_eq_length_adjSymbols, ← hwpl]
  exact hlen

/-- **Section 5.1 Condition 2 Bit-Savings Bound**: for any nonempty message encoded under
`adaCondition`, every absorbed adjacent character saves at least 1 bit compared to the zero-ADA
baseline `pureHuffmanBits + (L - 1)`. -/
theorem ada_totalBits_le_huffman_add_sep_sub_adj {T : CodeTree Char} (hnodup : T.leaves.Nodup)
    (x : ℕ) {msg : List Char} (hne : msg ≠ []) {data : AdaEncoded}
    (henc : adaEncode T x msg = some data) :
    data.encoded.length + data.adjacent.length + totalAdjCount (adaCondition T x) msg ≤
      T.weightedPathLength (fun c ↦ msg.count c) + (msg.length - 1) := by
  have hencLen := length_encoded_eq_delta1 (adaCondition T x) hnodup x henc
  have hadjLen := length_adjacent_eq_pred_add_mul (adaCondition T x) T x hne henc
  have hcons := delta1_add_abatement_wpl (adaCondition T x) T msg
  have hcond2 := delta2Exact_le_abatement_wpl hnodup x msg
  rw [delta2Exact_eq_mul, adjCodeLen_eq_add_two] at hcond2
  have hmul : totalAdjCount (adaCondition T x) msg * (x + 1) +
      totalAdjCount (adaCondition T x) msg =
      totalAdjCount (adaCondition T x) msg * (x + 2) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- **Exact Pure-Huffman Comparison**: the two-file ADA payload strictly beats pure Huffman coding
(`encoded.length + adjacent.length < T.weightedPathLength (msg.count)`) if and only if the
cumulative codeword-length saving `wpl(adj) - k * (x + 1)` strictly exceeds the `L - 1` separator
overhead. -/
theorem ada_beats_pureHuffman_iff (canAbsorb : Char → Char → Bool) {T : CodeTree Char}
    (hnodup : T.leaves.Nodup) (x : ℕ) {msg : List Char} (hne : msg ≠ []) {data : AdaEncoded}
    (henc : adaEncodeWith canAbsorb T x msg = some data) :
    data.encoded.length + data.adjacent.length < T.weightedPathLength (fun c ↦ msg.count c) ↔
      (msg.length - 1) + totalAdjCount canAbsorb msg * (x + 1) <
        T.weightedPathLength (abatementCount canAbsorb msg) := by
  have hencLen := length_encoded_eq_delta1 canAbsorb hnodup x henc
  have hadjLen := length_adjacent_eq_pred_add_mul canAbsorb T x hne henc
  have hcons := delta1_add_abatement_wpl canAbsorb T msg
  omega

/-! ## Alphabet-Bounded Compression Guarantees Against GSM 7-Bit -/

/-- For any nonempty symbol list of length at most `2^d`, there exists a full binary `CodeTree`
whose leaf multiset is a permutation of `syms` and whose maximum depth is at most `d`. -/
theorem exists_codeTree_maxDepth_le {α : Type*} :
    ∀ (d : ℕ) (syms : List α), syms ≠ [] → syms.length ≤ 2 ^ d →
      ∃ T : CodeTree α, T.leaves.Perm syms ∧ T.maxDepth ≤ d
  | 0, syms, hne, hle => by
    cases syms with
    | nil => exact absurd rfl hne
    | cons a tl =>
      cases tl with
      | nil => exact ⟨CodeTree.leaf a, List.Perm.refl [a], Nat.le_refl 0⟩
      | cons b rest =>
        simp only [List.length_cons, Nat.pow_zero] at hle
        omega
  | d + 1, syms, hne, hle => by
    by_cases hsmall : syms.length ≤ 2 ^ d
    · obtain ⟨T, hperm, hdepth⟩ := exists_codeTree_maxDepth_le d syms hne hsmall
      exact ⟨T, hperm, Nat.le_succ_of_le hdepth⟩
    · have hgt : 2 ^ d < syms.length := by omega
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ]
        omega
      let l := syms.take (2 ^ d)
      let r := syms.drop (2 ^ d)
      have hl_len : l.length = 2 ^ d := List.length_take_of_le (by omega)
      have hr_len : r.length = syms.length - 2 ^ d := List.length_drop
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hr_ne : r ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨Tl, hpl, hdl⟩ := exists_codeTree_maxDepth_le d l hl_ne (by omega)
      obtain ⟨Tr, hpr, hdr⟩ := exists_codeTree_maxDepth_le d r hr_ne (by omega)
      refine ⟨CodeTree.branch Tl Tr, ?_, ?_⟩
      · rw [CodeTree.leaves_branch]
        have hjoin : l ++ r = syms := List.take_append_drop (2 ^ d) syms
        simpa only [hjoin] using hpl.append hpr
      · simp only [CodeTree.maxDepth]
        omega

/-- Every `CodeTree`'s weighted external path length is bounded by `maxDepth * weight`. -/
theorem weightedPathLength_le_maxDepth_mul_weight {α : Type*} (w : α → ℕ) (T : CodeTree α) :
    T.weightedPathLength w ≤ T.maxDepth * T.weight w := by
  induction T with
  | leaf a => simp
  | branch l r ihl ihr =>
    simp only [CodeTree.weightedPathLength_branch, CodeTree.maxDepth, CodeTree.weight_branch]
    have hl : l.maxDepth * l.weight w ≤ max l.maxDepth r.maxDepth * l.weight w :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have hr : r.maxDepth * r.weight w ≤ max l.maxDepth r.maxDepth * r.weight w :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    rw [Nat.succ_mul, Nat.mul_add]
    omega

private theorem sum_map_count_of_nodup_subset {α : Type*} [DecidableEq α] :
    ∀ {s l : List α}, s.Nodup → (∀ a ∈ l, a ∈ s) → (s.map fun a ↦ l.count a).sum = l.length
  | s, [], _, _ => by simp
  | s, a :: tl, hnodup, hsub => by
    have ha : a ∈ s := hsub a List.mem_cons_self
    have htl : ∀ b ∈ tl, b ∈ s := fun b hb ↦ hsub b (List.mem_cons_of_mem a hb)
    have ih := sum_map_count_of_nodup_subset hnodup htl
    have hstep : ∀ {u : List α}, u.Nodup → a ∈ u →
        (u.map fun b ↦ (a :: tl).count b).sum = (u.map fun b ↦ tl.count b).sum + 1 := by
      intro u hu hau
      induction u with
      | nil => cases hau
      | cons x xs ihu =>
        simp only [List.nodup_cons] at hu
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hau with rfl | hmem
        · have hrest : (xs.map fun b ↦ (a :: tl).count b) = xs.map fun b ↦ tl.count b :=
            List.map_congr_left fun b hb ↦
              List.count_cons_of_ne (by rintro rfl; exact hu.1 hb)
          rw [hrest, List.count_cons_self]
          omega
        · have hne : a ≠ x := fun h ↦ hu.1 (h ▸ hmem)
          rw [List.count_cons_of_ne hne, ihu hu.2 hmem]
          omega
    rw [hstep hnodup ha, ih, List.length_cons]

/-- Total weight of empirical symbol counts across a tree on `msg.dedup` equals `msg.length`. -/
theorem weight_count_eq_length {msg : List Char} {T : CodeTree Char}
    (hperm : T.leaves.Perm msg.dedup) :
    T.weight (fun c ↦ msg.count c) = msg.length := by
  rw [CodeTree.weight_eq_sum_leaves, (hperm.map (fun c ↦ msg.count c)).sum_eq]
  exact sum_map_count_of_nodup_subset (List.nodup_dedup msg)
    (fun a ha ↦ List.mem_dedup.mpr ha)

private theorem huffman_dedup_leaves_nodup {msg : List Char} (hmin : 2 ≤ msg.dedup.length)
    {T : CodeTree Char} (hT : huffman (fun c ↦ msg.count c) msg.dedup = some T) :
    msg ≠ [] ∧ msg.dedup ≠ [] ∧ T.leaves.Nodup := by
  have hdedup_ne : msg.dedup ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmsg_ne : msg ≠ [] := by
    intro hnil
    subst hnil
    simp at hdedup_ne
  have hw : ∀ c ∈ msg.dedup, 0 ≤ msg.count c := fun _ _ ↦ Nat.zero_le _
  obtain ⟨T₀, hT₀, _, hperm⟩ := huffman_spec hdedup_ne hw
  obtain rfl : T₀ = T := Option.some.inj (hT₀.symm.trans hT)
  exact ⟨hmsg_ne, hdedup_ne, (List.Perm.nodup_iff hperm).mpr (List.nodup_dedup msg)⟩

private theorem payload_pos_of_two_le_dedup (x : ℕ) {msg : List Char}
    (hmin : 2 ≤ msg.dedup.length) {T : CodeTree Char}
    (hT : huffman (fun c ↦ msg.count c) msg.dedup = some T)
    {data : AdaEncoded} (henc : adaEncode T x msg = some data) :
    0 < data.encoded.length + data.adjacent.length := by
  have hmsg_ne : msg ≠ [] := (huffman_dedup_leaves_nodup hmin hT).1
  obtain ⟨l, r, rfl⟩ := huffman_branch_of_two_le hmin (fun _ _ ↦ Nat.zero_le _) hT
  rw [adaEncode_eq_adaEncodeWith, adaEncodeWith_eq_some_iff] at henc
  rcases henc with ⟨enc, hcode, rfl⟩
  cases hruns : partitionRuns (adaCondition (.branch l r) x) msg with
  | nil => exact absurd hruns (partitionRuns_ne_nil_of_ne_nil _ hmsg_ne)
  | cons run rs =>
    rw [hruns] at hcode
    simp only [List.map_cons, CodeTree.encode, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hcode
    rcases hcode with ⟨cw, hcw, _, _, rfl⟩
    cases cw with
    | nil =>
      have hmem := CodeTree.mem_codewords_of_encodeSym hcw
      simp [CodeTree.codewords] at hmem
    | cons _ _ => simp

/-- General alphabet-size compression bound for optimal Huffman + ADA: if `2 ≤ msg.dedup.length`
and `msg.dedup.length ≤ 2^d`, then for every threshold width `x`, the two-file ADA bit length
satisfies `encoded.length + adjacent.length + totalAdjCount ≤ (d + 1) * msg.length - 1`. -/
theorem ada_totalBits_le_of_alphabet_le_pow (d x : ℕ) {msg : List Char}
    (hmin : 2 ≤ msg.dedup.length) (hmax : msg.dedup.length ≤ 2 ^ d)
    {T : CodeTree Char} (hT : huffman (fun c ↦ msg.count c) msg.dedup = some T)
    {data : AdaEncoded} (henc : adaEncode T x msg = some data) :
    data.encoded.length + data.adjacent.length + totalAdjCount (adaCondition T x) msg ≤
      (d + 1) * msg.length - 1 := by
  obtain ⟨hmsg_ne, hdedup_ne, hnodup⟩ := huffman_dedup_leaves_nodup hmin hT
  have hw : ∀ c ∈ msg.dedup, 0 ≤ msg.count c := fun _ _ ↦ Nat.zero_le _
  obtain ⟨Tbal, hbal_perm, hbal_depth⟩ := exists_codeTree_maxDepth_le d msg.dedup hdedup_ne hmax
  have hopt : T.weightedPathLength (fun c ↦ msg.count c) ≤
      Tbal.weightedPathLength (fun c ↦ msg.count c) :=
    huffman_optimal hw hT Tbal hbal_perm
  have hbal_wpl : Tbal.weightedPathLength (fun c ↦ msg.count c) ≤ d * msg.length := by
    calc Tbal.weightedPathLength (fun c ↦ msg.count c)
        ≤ Tbal.maxDepth * Tbal.weight (fun c ↦ msg.count c) :=
          weightedPathLength_le_maxDepth_mul_weight _ Tbal
      _ = Tbal.maxDepth * msg.length := by rw [weight_count_eq_length hbal_perm]
      _ ≤ d * msg.length := Nat.mul_le_mul_right _ hbal_depth
  have hada := ada_totalBits_le_huffman_add_sep_sub_adj hnodup x hmsg_ne henc
  have hmsg_pos : 1 ≤ msg.length := List.length_pos_iff_ne_nil.mpr hmsg_ne
  rw [Nat.succ_mul]
  omega

/-- **Unconditional GSM 7-Bit Dominance Theorem**: for any SMS message over at most 64 distinct
characters (with at least 2 distinct characters), any optimal Huffman tree `T`, and any threshold
width `x`, the ADA two-file payload strictly uses fewer bits than traditional GSM 7-bit encoding
(`encoded.length + adjacent.length < 7 * msg.length`). -/
theorem ada_strictly_beats_gsm7_of_alphabet_le_64 (x : ℕ) {msg : List Char}
    (hmin : 2 ≤ msg.dedup.length) (hmax : msg.dedup.length ≤ 64)
    {T : CodeTree Char} (hT : huffman (fun c ↦ msg.count c) msg.dedup = some T)
    {data : AdaEncoded} (henc : adaEncode T x msg = some data) :
    data.encoded.length + data.adjacent.length < gsm7BitsPerChar * msg.length := by
  have hbound := ada_totalBits_le_of_alphabet_le_pow 6 x hmin (by simpa using hmax) hT henc
  have hmsg_pos : 1 ≤ msg.length :=
    List.length_pos_iff_ne_nil.mpr (huffman_dedup_leaves_nodup hmin hT).1
  rw [gsm7BitsPerChar_eq_val]
  omega

/-- **Unconditional >200-Character SMS Capacity Theorem**: for any message over at most 16
distinct characters (with at least 2 distinct characters), any optimal Huffman tree `T`, and any
threshold width `x`, the ADA two-file payload uses strictly fewer than 5 bits per character and
fits strictly more than 200 characters into the 1,120-bit SMS payload. -/
theorem ada_exceeds_200_chars_of_alphabet_le_16 (x : ℕ) {msg : List Char}
    (hmin : 2 ≤ msg.dedup.length) (hmax : msg.dedup.length ≤ 16)
    {T : CodeTree Char} (hT : huffman (fun c ↦ msg.count c) msg.dedup = some T)
    {data : AdaEncoded} (henc : adaEncode T x msg = some data) :
    data.encoded.length + data.adjacent.length < 5 * msg.length ∧
      bitsPerChar (data.encoded.length + data.adjacent.length) msg.length < 5 ∧
      200 < maxCharsAdjusted (data.encoded.length + data.adjacent.length) msg.length := by
  have hbound := ada_totalBits_le_of_alphabet_le_pow 4 x hmin (by simpa using hmax) hT henc
  have hmsg_pos : 1 ≤ msg.length :=
    List.length_pos_iff_ne_nil.mpr (huffman_dedup_leaves_nodup hmin hT).1
  have hlt : data.encoded.length + data.adjacent.length < 5 * msg.length := by omega
  have hpos_bits : 0 < data.encoded.length + data.adjacent.length :=
    payload_pos_of_two_le_dedup x hmin hT henc
  have hL_pos : (0 : ℝ) < (msg.length : ℝ) := by exact_mod_cast hmsg_pos
  have hB_pos : (0 : ℝ) < ((data.encoded.length + data.adjacent.length : ℕ) : ℝ) := by
    exact_mod_cast hpos_bits
  have hlt_real :
      ((data.encoded.length + data.adjacent.length : ℕ) : ℝ) < 5 * (msg.length : ℝ) := by
    exact_mod_cast hlt
  have hbpc : bitsPerChar (data.encoded.length + data.adjacent.length) msg.length < 5 := by
    rw [bitsPerChar_eq_div, div_lt_iff₀ hL_pos]
    exact hlt_real
  have hmc : 200 < maxCharsAdjusted (data.encoded.length + data.adjacent.length) msg.length := by
    rw [maxCharsAdjusted_eq_div_bitsPerChar, smsCapacityBits_eq_val, bitsPerChar_eq_div,
      div_div_eq_mul_div, lt_div_iff₀ hB_pos]
    simp only [Nat.cast_ofNat]
    linarith
  exact ⟨hlt, hbpc, hmc⟩

/-- **Header-Included GSM 7-Bit Dominance Theorem** (Equation (5)): for any SMS message over at
most 32 distinct characters (with at least 2 distinct characters), any optimal Huffman tree `T`,
any threshold width `x`, and any Huffman tree header `headerBits ≤ msg.length + totalAdjCount`,
the full Equation (5) memory `δ = δ₁ + δ₂^exact + H_T + S_N` strictly beats GSM 7-bit encoding. -/
theorem ada_totalMemoryExact_beats_gsm7_of_alphabet_le_32 (x headerBits : ℕ) {msg : List Char}
    (hmin : 2 ≤ msg.dedup.length) (hmax : msg.dedup.length ≤ 32)
    {T : CodeTree Char} (hT : huffman (fun c ↦ msg.count c) msg.dedup = some T)
    {data : AdaEncoded} (henc : adaEncode T x msg = some data)
    (hhdr : headerBits ≤ msg.length + totalAdjCount (adaCondition T x) msg) :
    totalMemoryExact T (adaCondition T x) x headerBits msg < gsm7BitsPerChar * msg.length := by
  obtain ⟨hmsg_ne, _, hnodup⟩ := huffman_dedup_leaves_nodup hmin hT
  have hbound := ada_totalBits_le_of_alphabet_le_pow 5 x hmin (by simpa using hmax) hT henc
  have hmem := totalPayloadBits_add_header_eq_totalMemoryExact
    (adaCondition T x) hnodup x headerBits henc
  have hmsg_pos : 1 ≤ msg.length := List.length_pos_iff_ne_nil.mpr hmsg_ne
  rw [gsm7BitsPerChar_eq_val]
  omega

/-- **Header-Included >200-Character SMS Capacity Theorem** (Equation (5)): for any message over
at most 16 distinct characters (with at least 2 distinct characters), any optimal Huffman tree `T`,
any threshold width `x`, and any Huffman tree header `H_T` satisfying `5 * H_T < 3 * L + 5`, the
full Equation (5) memory `δ = δ₁ + δ₂^exact + H_T + S_N` achieves strictly fewer than `5.6` bits
per character, fits strictly more than 200 characters into the 1,120-bit SMS payload, and strictly
beats GSM 7-bit encoding. -/
theorem ada_totalMemoryExact_exceeds_200_chars_of_alphabet_le_16 (x headerBits : ℕ)
    {msg : List Char} (hmin : 2 ≤ msg.dedup.length) (hmax : msg.dedup.length ≤ 16)
    {T : CodeTree Char} (hT : huffman (fun c ↦ msg.count c) msg.dedup = some T)
    {data : AdaEncoded} (henc : adaEncode T x msg = some data)
    (hhdr : 5 * headerBits < 3 * msg.length + 5) :
    5 * totalMemoryExact T (adaCondition T x) x headerBits msg < 28 * msg.length ∧
      bitsPerChar (totalMemoryExact T (adaCondition T x) x headerBits msg) msg.length < 28 / 5 ∧
      200 < maxCharsAdjusted (totalMemoryExact T (adaCondition T x) x headerBits msg) msg.length ∧
      totalMemoryExact T (adaCondition T x) x headerBits msg < gsm7BitsPerChar * msg.length := by
  obtain ⟨hmsg_ne, _, hnodup⟩ := huffman_dedup_leaves_nodup hmin hT
  have hbound := ada_totalBits_le_of_alphabet_le_pow 4 x hmin (by simpa using hmax) hT henc
  have hmem := totalPayloadBits_add_header_eq_totalMemoryExact
    (adaCondition T x) hnodup x headerBits henc
  have hpos_pay : 0 < data.encoded.length + data.adjacent.length :=
    payload_pos_of_two_le_dedup x hmin hT henc
  have hmsg_pos : 1 ≤ msg.length := List.length_pos_iff_ne_nil.mpr hmsg_ne
  have hpos_mem : 0 < totalMemoryExact T (adaCondition T x) x headerBits msg := by omega
  have h5 : 5 * totalMemoryExact T (adaCondition T x) x headerBits msg < 28 * msg.length := by
    omega
  have h7 : totalMemoryExact T (adaCondition T x) x headerBits msg <
      gsm7BitsPerChar * msg.length := by
    rw [gsm7BitsPerChar_eq_val]
    omega
  have hL_pos : (0 : ℝ) < (msg.length : ℝ) := by exact_mod_cast hmsg_pos
  have hB_pos :
      (0 : ℝ) < (totalMemoryExact T (adaCondition T x) x headerBits msg : ℝ) := by
    exact_mod_cast hpos_mem
  have h5_real :
      (5 : ℝ) * (totalMemoryExact T (adaCondition T x) x headerBits msg : ℝ) <
        28 * (msg.length : ℝ) := by
    exact_mod_cast h5
  have hbpc :
      bitsPerChar (totalMemoryExact T (adaCondition T x) x headerBits msg) msg.length <
        28 / 5 := by
    rw [bitsPerChar_eq_div, div_lt_iff₀ hL_pos]
    linarith
  have hmc :
      200 < maxCharsAdjusted (totalMemoryExact T (adaCondition T x) x headerBits msg)
        msg.length := by
    rw [maxCharsAdjusted_eq_div_bitsPerChar, smsCapacityBits_eq_val, bitsPerChar_eq_div,
      div_div_eq_mul_div, lt_div_iff₀ hB_pos]
    simp only [Nat.cast_ofNat]
    linarith
  exact ⟨h5, hbpc, hmc, h7⟩

/-! ## Table 1 and Tables 5–6 SMS Capacity and Enhancement Formulas -/

/-- Exact SMS payload and character-limit identities from Section 3.1, Table 1
(`paper.md:57-65`). -/
theorem smsCapacity_table1 :
    smsCapacityBits = smsPayloadBytes * 8 ∧
      smsCapacityBits = gsm7MaxChars * gsm7BitsPerChar ∧
      smsCapacityBits = gsm8MaxChars * gsm8BitsPerChar ∧
      smsCapacityBits = gsm16MaxChars * gsm16BitsPerChar := by
  decide

/-- Closed form `maxCharsAdjusted TB L = 1120 * L / TB` for any positive message length `L`. -/
theorem maxCharsAdjusted_eq (totalBits msgLen : ℕ) :
    maxCharsAdjusted totalBits msgLen = (1120 : ℝ) * (msgLen : ℝ) / (totalBits : ℝ) := by
  rw [maxCharsAdjusted_eq_div_bitsPerChar, smsCapacityBits_eq_val, bitsPerChar_eq_div,
    div_div_eq_mul_div]
  simp only [Nat.cast_ofNat]

/-- Exact characterization of exceeding 200 characters per 1,120-bit SMS:
`maxCharsAdjusted TB L > 200 ↔ 5 * TB < 28 * L` (strictly below `5.6` bits per character). -/
theorem maxCharsAdjusted_gt_200_iff {totalBits msgLen : ℕ}
    (hB : 0 < totalBits) :
    200 < maxCharsAdjusted totalBits msgLen ↔ 5 * totalBits < 28 * msgLen := by
  have hBr : (0 : ℝ) < (totalBits : ℝ) := by exact_mod_cast hB
  rw [maxCharsAdjusted_eq, lt_div_iff₀ hBr]
  constructor
  · intro h
    have hnat : (5 * totalBits : ℕ) < (28 * msgLen : ℕ) := by
      exact_mod_cast (show (5 * (totalBits : ℝ)) < 28 * (msgLen : ℝ) by linarith)
    exact hnat
  · intro h
    have hreal : (5 * (totalBits : ℝ)) < 28 * (msgLen : ℝ) := by exact_mod_cast h
    linarith

/-- Exact characterization of exceeding GSM 7-bit's 160-character SMS limit:
`maxCharsAdjusted TB L > 160 ↔ TB < 7 * L`. -/
theorem maxCharsAdjusted_gt_160_iff {totalBits msgLen : ℕ}
    (hB : 0 < totalBits) :
    (gsm7MaxChars : ℝ) < maxCharsAdjusted totalBits msgLen ↔
      totalBits < gsm7BitsPerChar * msgLen := by
  have hBr : (0 : ℝ) < (totalBits : ℝ) := by exact_mod_cast hB
  rw [maxCharsAdjusted_eq, lt_div_iff₀ hBr, gsm7MaxChars_eq_val, gsm7BitsPerChar_eq_val]
  simp only [Nat.cast_ofNat]
  constructor
  · intro h
    exact_mod_cast (show (totalBits : ℝ) < 7 * (msgLen : ℝ) by linarith)
  · intro h
    have hreal : (totalBits : ℝ) < 7 * (msgLen : ℝ) := by exact_mod_cast h
    linarith

/-- Closed form `charEnhancementPct TB L = (7 * L / TB - 1) * 100` (Table 6). -/
theorem charEnhancementPct_eq {totalBits msgLen : ℕ} (hB : 0 < totalBits) :
    charEnhancementPct totalBits msgLen =
      (7 * (msgLen : ℝ) / (totalBits : ℝ) - 1) * 100 := by
  have hBr : (totalBits : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  rw [charEnhancementPct_eq_pct, maxCharsAdjusted_eq, gsm7MaxChars_eq_val]
  simp only [Nat.cast_ofNat]
  field_simp
  ring

/-- Positive character enhancement over GSM 7-bit holds iff `TB < 7 * L`. -/
theorem charEnhancementPct_pos_iff {totalBits msgLen : ℕ} (hB : 0 < totalBits) :
    0 < charEnhancementPct totalBits msgLen ↔ totalBits < gsm7BitsPerChar * msgLen := by
  rw [← maxCharsAdjusted_gt_160_iff hB, charEnhancementPct_eq_pct, gsm7MaxChars_eq_val]
  simp only [Nat.cast_ofNat]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2312_12495
