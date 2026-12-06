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

public import Papers.arxiv_2312_12495.Compression
import Mathlib.Tactic.NormNum

/-!
# Worked Examples, Non-Degenerate Witnesses, and Table 5–6 Verification

Formalizes the paper's worked example `M = "Hi! good morning."` (Table 3, Figures 1–5), a
non-degenerate active-ADA witness exercising positive and negative signed distances, Condition 2
bit savings, Huffman traversal reduction, the `T = 7` vs `T = 15` threshold trade-off, and an
unconditional counterexample to literal Equation (4), plus exact verification of the ADA
bit-count congruences and capacity bounds for all ten rows of Tables 5 and 6
(`arXiv:2312.12495v1`, Sections 3.3, 4.1–4.2, 6.1–6.2).

## Main definitions

* `exampleMsg`, `exampleTree`: the 17-character SMS `"Hi! good morning."` and the exact 11-leaf
  binary Huffman tree of Figure 1 / Table 3.
* `activeWitnessMsg`, `activeWitnessTree`: a 47-character ASCII message and its Huffman-built
  code tree triggering active adjacent absorption with both positive (`+1`) and negative
  (`-1`, `-2`) ASCII distances.
* `table5Rows`: the ten empirical test-case rows of Table 5 (`T1`–`T5` at `T = 7`
  and `T = 15`).

## Main results

* `exampleTree_codewords_table3`, `exampleTree_isHuffmanBuild`, `exampleTree_optimal`: exact
  verification of all 11 codewords in Table 3, direct `IsHuffmanBuild` proof, and proof that
  `exampleTree` attains the optimal weighted path length `57`.
* `exampleMsg_adaEncode_T7`: exact verification of Figures 3–5 at `T = 7` (`x = 3`): `encoded`
  is the 57-bit Huffman stream, `adjacent` is 16 separator `'0'` bits (zero absorptions because
  every Table 3 codeword length is at most `4 < 5`), and `adaDecode` recovers `exampleMsg`.
* `activeWitnessTree_isHuffmanBuild`, `activeWitness_joint_nonvacuity`,
  `literal_eq4_counterexample`: unconditional non-degenerate joint-hypothesis witness verifying
  `IsHuffmanBuild` optimality, active ADA absorption (`k = 4` at `T = 7`, `k = 2` at `T = 15`),
  lossless round-trip, strictly reduced Huffman tree traversals (`43 < 47`), GSM 7-bit
  dominance, `T = 7` outperforming `T = 15` (`143 < 147`), and the literal Equation (4)
  counterexample (`54 < 62`, undercounting by `2 * 4 = 8` bits).
* `table5_table6_verified`, `table5_T7_strictly_better_than_T15`: exact verification of the ADA
  bit-length congruence `adj = (L - 1) + k * (x + 1)`, `> 200` maximum adjusted characters,
  `> 26%` enhancement, and `T = 7` strictly improving on `T = 15` across `T1`–`T5`.
-/

public section

namespace Papers.arxiv_2312_12495

open Cslib.Algorithms.Lean.Huffman

private theorem forall_of_all_decide {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p]
    (h : l.all (fun a ↦ decide (p a)) = true) : ∀ a ∈ l, p a :=
  fun a ha ↦ of_decide_eq_true (List.all_eq_true.mp h a ha)

private theorem perm_of_nodup_all {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h₁₂ : l₁.all (fun a ↦ decide (a ∈ l₂)) = true)
    (h₂₁ : l₂.all (fun a ↦ decide (a ∈ l₁)) = true) :
    l₁.Perm l₂ :=
  (List.perm_ext_iff_of_nodup h₁ h₂).mpr fun a ↦
    ⟨fun ha ↦ of_decide_eq_true (List.all_eq_true.mp h₁₂ a ha),
     fun ha ↦ of_decide_eq_true (List.all_eq_true.mp h₂₁ a ha)⟩

private theorem perm_cons_to_mid {α : Type*} (a : α) (l₁ l₂ : List α) :
    (a :: (l₁ ++ l₂)).Perm (l₁ ++ a :: l₂) :=
  List.perm_middle.symm

/-! ## Worked Example: `M = "Hi! good morning."` (Table 3, Figures 1–5) -/

/-- The worked SMS message `M = "Hi! good morning."` (Section 4.1, `paper.md:117`). -/
@[expose] def exampleMsg : List Char :=
  ['H', 'i', '!', ' ', 'g', 'o', 'o', 'd', ' ', 'm', 'o', 'r', 'n', 'i', 'n', 'g', '.']

/-- The 11-leaf binary Huffman tree matching Figure 1 and Table 3 (`paper.md:89-111`):
`000='i'`, `001=' '`, `010='g'`, `011='n'`, `1000='H'`, `1001='!'`, `1010='d'`, `1011='m'`,
`110='o'`, `1110='r'`, `1111='.'`. -/
@[expose] def exampleTree : CodeTree Char :=
  .branch
    (.branch
      (.branch (.leaf 'i') (.leaf ' '))
      (.branch (.leaf 'g') (.leaf 'n')))
    (.branch
      (.branch
        (.branch (.leaf 'H') (.leaf '!'))
        (.branch (.leaf 'd') (.leaf 'm')))
      (.branch
        (.leaf 'o')
        (.branch (.leaf 'r') (.leaf '.'))))

/-- Basic statistics of `exampleMsg`: length 17, 11 distinct ASCII characters. -/
theorem exampleMsg_stats :
    exampleMsg.length = 17 ∧
      exampleMsg.dedup.length = 11 ∧
      ∀ c ∈ exampleMsg, IsAscii c :=
  ⟨by decide, by decide, forall_of_all_decide exampleMsg IsAscii (by decide)⟩

/-- All 11 character frequencies and binary codewords of `exampleTree` match Table 3
(`paper.md:95-111`) identically. -/
theorem exampleTree_codewords_table3 :
    exampleMsg.count 'o' = 3 ∧ exampleTree.encodeSym 'o' = some [true, true, false] ∧
    exampleMsg.count 'g' = 2 ∧ exampleTree.encodeSym 'g' = some [false, true, false] ∧
    exampleMsg.count 'n' = 2 ∧ exampleTree.encodeSym 'n' = some [false, true, true] ∧
    exampleMsg.count 'i' = 2 ∧ exampleTree.encodeSym 'i' = some [false, false, false] ∧
    exampleMsg.count ' ' = 2 ∧ exampleTree.encodeSym ' ' = some [false, false, true] ∧
    exampleMsg.count 'H' = 1 ∧ exampleTree.encodeSym 'H' = some [true, false, false, false] ∧
    exampleMsg.count '!' = 1 ∧ exampleTree.encodeSym '!' = some [true, false, false, true] ∧
    exampleMsg.count 'd' = 1 ∧ exampleTree.encodeSym 'd' = some [true, false, true, false] ∧
    exampleMsg.count 'm' = 1 ∧ exampleTree.encodeSym 'm' = some [true, false, true, true] ∧
    exampleMsg.count 'r' = 1 ∧ exampleTree.encodeSym 'r' = some [true, true, true, false] ∧
    exampleMsg.count '.' = 1 ∧ exampleTree.encodeSym '.' = some [true, true, true, true] := by
  decide

/-- The leaves of `exampleTree` have no duplicates and form a permutation of `exampleMsg.dedup`. -/
theorem exampleTree_leaves_perm :
    exampleTree.leaves.Nodup ∧ exampleTree.leaves.Perm exampleMsg.dedup :=
  ⟨by decide,
   perm_of_nodup_all (by decide) (List.nodup_dedup exampleMsg) (by decide) (by decide)⟩

/-- Direct `IsHuffmanBuild` certificate showing that Figure 1 / Table 3 (`exampleTree`) is
produced by Huffman's minimum-pair merge algorithm on `exampleMsg.dedup`. -/
theorem exampleTree_isHuffmanBuild :
    IsHuffmanBuild (fun c ↦ exampleMsg.count c) (exampleMsg.dedup.map .leaf) exampleTree := by
  let w : Char → ℕ := fun c ↦ exampleMsg.count c
  let b1 : CodeTree Char := .branch (.leaf 'H') (.leaf '!')
  let b2 : CodeTree Char := .branch (.leaf 'd') (.leaf 'm')
  let b3 : CodeTree Char := .branch (.leaf 'r') (.leaf '.')
  let b4 : CodeTree Char := .branch (.leaf 'i') (.leaf ' ')
  let b5 : CodeTree Char := .branch (.leaf 'g') (.leaf 'n')
  let b6 : CodeTree Char := .branch b1 b2
  let b7 : CodeTree Char := .branch (.leaf 'o') b3
  let b8 : CodeTree Char := .branch b4 b5
  let b9 : CodeTree Char := .branch b6 b7
  have h10 : IsHuffmanBuild w [b8, b9] exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩ (.single exampleTree)
  have h9 : IsHuffmanBuild w [b6, b7, b8] exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩ (IsHuffmanBuild.of_perm (List.Perm.swap b8 b9 []) h10)
  have h8 : IsHuffmanBuild w [b4, b5, b6, b7] exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩
      (IsHuffmanBuild.of_perm (perm_cons_to_mid b8 [b6, b7] []) h9)
  have h7 : IsHuffmanBuild w [.leaf 'o', b3, b4, b5, b6] exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩
      (IsHuffmanBuild.of_perm (perm_cons_to_mid b7 [b4, b5, b6] []) h8)
  have h6 : IsHuffmanBuild w [b1, b2, .leaf 'o', b3, b4, b5] exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩
      (IsHuffmanBuild.of_perm (perm_cons_to_mid b6 [.leaf 'o', b3, b4, b5] []) h7)
  have h5 : IsHuffmanBuild w [.leaf 'g', .leaf 'n', b1, b2, .leaf 'o', b3, b4] exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩
      (IsHuffmanBuild.of_perm (perm_cons_to_mid b5 [b1, b2, .leaf 'o', b3, b4] []) h6)
  have h4 : IsHuffmanBuild w
      [.leaf 'i', .leaf ' ', .leaf 'g', .leaf 'n', b1, b2, .leaf 'o', b3] exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩
      (IsHuffmanBuild.of_perm
        (perm_cons_to_mid b4 [.leaf 'g', .leaf 'n', b1, b2, .leaf 'o', b3] []) h5)
  have h3 : IsHuffmanBuild w
      [.leaf 'r', .leaf '.', .leaf 'i', .leaf ' ', .leaf 'g', .leaf 'n', b1, b2, .leaf 'o']
      exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩
      (IsHuffmanBuild.of_perm
        (perm_cons_to_mid b3
          [.leaf 'i', .leaf ' ', .leaf 'g', .leaf 'n', b1, b2, .leaf 'o'] []) h4)
  have h2 : IsHuffmanBuild w
      [.leaf 'd', .leaf 'm', .leaf 'r', .leaf '.', .leaf 'i', .leaf ' ',
        .leaf 'g', .leaf 'n', b1, .leaf 'o'] exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩
      (IsHuffmanBuild.of_perm
        (perm_cons_to_mid b2
          [.leaf 'r', .leaf '.', .leaf 'i', .leaf ' ', .leaf 'g', .leaf 'n', b1]
          [.leaf 'o']) h3)
  have h1 : IsHuffmanBuild w
      (['H', '!', 'd', 'm', 'r', '.', 'i', ' ', 'g', 'n', 'o'].map .leaf) exampleTree :=
    .step ⟨List.Perm.refl _, by decide⟩
      (IsHuffmanBuild.of_perm
        (perm_cons_to_mid b1
          [.leaf 'd', .leaf 'm', .leaf 'r', .leaf '.', .leaf 'i', .leaf ' ',
            .leaf 'g', .leaf 'n'] [.leaf 'o']) h2)
  have hchars : exampleMsg.dedup.Perm ['H', '!', 'd', 'm', 'r', '.', 'i', ' ', 'g', 'n', 'o'] :=
    perm_of_nodup_all (List.nodup_dedup exampleMsg) (by decide) (by decide) (by decide)
  exact IsHuffmanBuild.of_perm (hchars.map CodeTree.leaf) h1

/-- **Table 3 Huffman Optimality**: `exampleTree` has weighted external path length `57`, which
is minimum among all full binary code trees on the 11 symbols of `"Hi! good morning."`. -/
theorem exampleTree_optimal :
    exampleTree.weightedPathLength (fun c ↦ exampleMsg.count c) = 57 ∧
      ∀ T' : CodeTree Char, T'.leaves.Perm exampleMsg.dedup →
        exampleTree.weightedPathLength (fun c ↦ exampleMsg.count c) ≤
          T'.weightedPathLength (fun c ↦ exampleMsg.count c) :=
  ⟨by decide, fun T' hT' ↦ exampleTree_isHuffmanBuild.weightedPathLength_le T' hT'⟩

/-- **Worked Example Figures 3–5 at `T = 7` (`x = 3`)** (`paper.md:195-217`):
every Table 3 codeword has length at most `4 < 5 = adjCodeLen 3`, so Section 5.1 Condition 2
absorbs `0` characters; `encoded` is the exact 57-bit Huffman stream, `adjacent` consists of
16 separator `'0'` bits, `adaDecode` recovers `exampleMsg` losslessly, and the two-file payload
(`73` bits) strictly beats GSM 7-bit (`119` bits). -/
theorem exampleMsg_adaEncode_T7 :
    ∃ data : AdaEncoded,
      adaEncode exampleTree 3 exampleMsg = some data ∧
      exampleTree.encode exampleMsg = some data.encoded ∧
      data.encoded.length = 57 ∧
      data.adjacent = List.replicate 16 false ∧
      totalAdjCount (adaCondition exampleTree 3) exampleMsg = 0 ∧
      adaDecode exampleTree 3 data = some exampleMsg ∧
      data.encoded.length + data.adjacent.length < gsm7BitsPerChar * exampleMsg.length := by
  have hsub : ∀ c ∈ exampleMsg, c ∈ exampleTree.leaves :=
    forall_of_all_decide exampleMsg (· ∈ exampleTree.leaves) (by decide)
  obtain ⟨data, hdata⟩ := exists_adaEncode_of_subset_leaves 3 hsub
  refine ⟨data, hdata, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcheck : (adaEncode exampleTree 3 exampleMsg).map AdaEncoded.encoded =
        exampleTree.encode exampleMsg := by decide
    rw [hdata] at hcheck
    exact hcheck.symm
  · have hcheck : (adaEncode exampleTree 3 exampleMsg).map (fun d ↦ d.encoded.length) =
        some 57 := by decide
    rw [hdata] at hcheck
    exact Option.some.inj hcheck
  · have hcheck : (adaEncode exampleTree 3 exampleMsg).map AdaEncoded.adjacent =
        some (List.replicate 16 false) := by decide
    rw [hdata] at hcheck
    exact Option.some.inj hcheck
  · decide
  · exact adaDecode_adaEncode _ _ 3 hdata
  · have hcheck : (adaEncode exampleTree 3 exampleMsg).map
        (fun d ↦ d.encoded.length + d.adjacent.length) = some 73 := by decide
    rw [hdata] at hcheck
    have h73 : data.encoded.length + data.adjacent.length = 73 := Option.some.inj hcheck
    have hlen : exampleMsg.length = 17 := by decide
    rw [gsm7BitsPerChar_eq_val, h73, hlen]
    omega

/-! ## Non-Degenerate Active-ADA Witness and Literal Equation (4) Counterexample -/

/-- A 47-character lowercase ASCII message with symbol counts
`'e': 20, 'a': 12, 't': 7, 'o': 4, 'n': 2, 'p': 1, 'm': 1` containing substrings `"opm"` and
`"onn"`, so that its frequency-optimal Huffman tree assigns lengths `6, 6, 5` to `'p', 'm', 'n'`
with ASCII distances `+1`, `-2`, `-1` from `'o'`. -/
@[expose] def activeWitnessMsg : List Char :=
  ['o', 'p', 'm', 'o', 'o', 'o', 'n', 'n'] ++
    List.replicate 7 't' ++ List.replicate 12 'a' ++ List.replicate 20 'e'

/-- Optimal 7-leaf binary Huffman tree for `activeWitnessMsg` with codeword lengths
`'e': 1`, `'a': 2`, `'t': 3`, `'o': 4`, `'n': 5`, `'m': 6`, `'p': 6`. -/
@[expose] def activeWitnessTree : CodeTree Char :=
  .branch
    (.branch
      (.branch
        (.branch
          (.branch (.branch (.leaf 'm') (.leaf 'p')) (.leaf 'n'))
          (.leaf 'o'))
        (.leaf 't'))
      (.leaf 'a'))
    (.leaf 'e')

/-- Direct `IsHuffmanBuild` certificate showing `activeWitnessTree` is an optimal Huffman tree
for `activeWitnessMsg`. -/
theorem activeWitnessTree_isHuffmanBuild :
    IsHuffmanBuild (fun c ↦ activeWitnessMsg.count c)
      (activeWitnessMsg.dedup.map .leaf) activeWitnessTree := by
  let w : Char → ℕ := fun c ↦ activeWitnessMsg.count c
  let t1 : CodeTree Char := .branch (.leaf 'm') (.leaf 'p')
  let t2 : CodeTree Char := .branch t1 (.leaf 'n')
  let t3 : CodeTree Char := .branch t2 (.leaf 'o')
  let t4 : CodeTree Char := .branch t3 (.leaf 't')
  let t5 : CodeTree Char := .branch t4 (.leaf 'a')
  have h6 : IsHuffmanBuild w [t5, .leaf 'e'] activeWitnessTree :=
    .step ⟨List.Perm.refl _, by decide⟩ (.single activeWitnessTree)
  have h5 : IsHuffmanBuild w [t4, .leaf 'a', .leaf 'e'] activeWitnessTree :=
    .step ⟨List.Perm.refl _, by decide⟩ h6
  have h4 : IsHuffmanBuild w [t3, .leaf 't', .leaf 'a', .leaf 'e'] activeWitnessTree :=
    .step ⟨List.Perm.refl _, by decide⟩ h5
  have h3 : IsHuffmanBuild w [t2, .leaf 'o', .leaf 't', .leaf 'a', .leaf 'e'] activeWitnessTree :=
    .step ⟨List.Perm.refl _, by decide⟩ h4
  have h2 : IsHuffmanBuild w
      [t1, .leaf 'n', .leaf 'o', .leaf 't', .leaf 'a', .leaf 'e'] activeWitnessTree :=
    .step ⟨List.Perm.refl _, by decide⟩ h3
  have h1 : IsHuffmanBuild w
      (['m', 'p', 'n', 'o', 't', 'a', 'e'].map .leaf) activeWitnessTree :=
    .step ⟨List.Perm.refl _, by decide⟩ h2
  have hchars : activeWitnessMsg.dedup.Perm ['m', 'p', 'n', 'o', 't', 'a', 'e'] :=
    perm_of_nodup_all (List.nodup_dedup activeWitnessMsg) (by decide) (by decide) (by decide)
  exact IsHuffmanBuild.of_perm (hchars.map CodeTree.leaf) h1

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness**:
on the 47-character ASCII message `activeWitnessMsg` and its optimal Huffman tree
`activeWitnessTree`:
1. `activeWitnessTree` is certified by `IsHuffmanBuild` (optimal over all prefix-free and
   uniquely decodable codes, weighted path length `103`);
2. Both positive (`'p' - 'o' = +1`) and negative (`'m' - 'o' = -2`, `'n' - 'o' = -1`) ASCII
   distances are actively absorbed (`totalAdjCount = 4` at `T = 7`, `totalAdjCount = 2` at
   `T = 15`);
3. Lossless round-trip (`adaDecode activeWitnessTree x data = some activeWitnessMsg`) holds at
   both `T = 7` and `T = 15`;
4. ADA decoding performs strictly fewer Huffman tree traversals (`43 < 47` at `T = 7`);
5. The two-file payload strictly beats GSM 7-bit (`143 < 329`) and fits `> 200` characters per
   1,120-bit SMS;
6. Threshold `T = 7` (`143` bits) strictly outperforms `T = 15` (`147` bits), illustrating
   Section 6.2's threshold trade-off;
7. Literal Equation (4) (`δ₂^lit + S_N = 54`) strictly undercounts the true `adjacent` length
   (`62`) by `2 * 4 = 8` bits (`delta2Literal + separatorCount < data7.adjacent.length`). -/
theorem activeWitness_joint_nonvacuity :
    ∃ (data7 data15 : AdaEncoded),
      (∀ c ∈ activeWitnessMsg, IsAscii c) ∧
      IsHuffmanBuild (fun c ↦ activeWitnessMsg.count c)
        (activeWitnessMsg.dedup.map .leaf) activeWitnessTree ∧
      activeWitnessTree.weightedPathLength (fun c ↦ activeWitnessMsg.count c) = 103 ∧
      adaEncode activeWitnessTree 3 activeWitnessMsg = some data7 ∧
      adaDecode activeWitnessTree 3 data7 = some activeWitnessMsg ∧
      totalAdjCount (adaCondition activeWitnessTree 3) activeWitnessMsg = 4 ∧
      adaDecodeTraversals activeWitnessTree 3 data7 = some 43 ∧
      data7.encoded.length = 81 ∧
      data7.adjacent.length = 62 ∧
      delta2Literal 3 (adaCondition activeWitnessTree 3) activeWitnessMsg +
        separatorCount (adaCondition activeWitnessTree 3) activeWitnessMsg = 54 ∧
      delta2Literal 3 (adaCondition activeWitnessTree 3) activeWitnessMsg +
        separatorCount (adaCondition activeWitnessTree 3) activeWitnessMsg <
          data7.adjacent.length ∧
      adaEncode activeWitnessTree 4 activeWitnessMsg = some data15 ∧
      adaDecode activeWitnessTree 4 data15 = some activeWitnessMsg ∧
      totalAdjCount (adaCondition activeWitnessTree 4) activeWitnessMsg = 2 ∧
      data7.encoded.length + data7.adjacent.length <
        data15.encoded.length + data15.adjacent.length ∧
      data7.encoded.length + data7.adjacent.length <
        gsm7BitsPerChar * activeWitnessMsg.length ∧
      200 < maxCharsAdjusted (data7.encoded.length + data7.adjacent.length)
        activeWitnessMsg.length := by
  have hsub : ∀ c ∈ activeWitnessMsg, c ∈ activeWitnessTree.leaves :=
    forall_of_all_decide activeWitnessMsg (· ∈ activeWitnessTree.leaves) (by decide)
  obtain ⟨data7, henc7⟩ := exists_adaEncode_of_subset_leaves 3 hsub
  obtain ⟨data15, henc15⟩ := exists_adaEncode_of_subset_leaves 4 hsub
  have hdec7 : adaDecode activeWitnessTree 3 data7 = some activeWitnessMsg :=
    adaDecode_adaEncode _ _ 3 henc7
  have hdec15 : adaDecode activeWitnessTree 4 data15 = some activeWitnessMsg :=
    adaDecode_adaEncode _ _ 4 henc15
  have hadj7 : totalAdjCount (adaCondition activeWitnessTree 3) activeWitnessMsg = 4 := by decide
  have hadj15 : totalAdjCount (adaCondition activeWitnessTree 4) activeWitnessMsg = 2 := by decide
  have hencLen7 : data7.encoded.length = 81 := by
    have h : (adaEncode activeWitnessTree 3 activeWitnessMsg).map (fun d ↦ d.encoded.length) =
        some 81 := by decide
    rw [henc7] at h
    exact Option.some.inj h
  have hadjLen7 : data7.adjacent.length = 62 := by
    have h : (adaEncode activeWitnessTree 3 activeWitnessMsg).map (fun d ↦ d.adjacent.length) =
        some 62 := by decide
    rw [henc7] at h
    exact Option.some.inj h
  have htot15 : data15.encoded.length + data15.adjacent.length = 147 := by
    have h : (adaEncode activeWitnessTree 4 activeWitnessMsg).map
        (fun d ↦ d.encoded.length + d.adjacent.length) = some 147 := by decide
    rw [henc15] at h
    exact Option.some.inj h
  have hlen : activeWitnessMsg.length = 47 := by decide
  have htrav : adaDecodeTraversals activeWitnessTree 3 data7 = some 43 := by
    have htr : adaDecodeTraversals activeWitnessTree 3 data7 =
        some (activeWitnessMsg.length -
          totalAdjCount (adaCondition activeWitnessTree 3) activeWitnessMsg) :=
      adaDecodeTraversals_adaEncodeWith _ _ 3
        (fun _ _ h ↦ charDist_le_threshold_of_adaCondition h) henc7
    rw [htr, hadj7, hlen]
  have hlit : delta2Literal 3 (adaCondition activeWitnessTree 3) activeWitnessMsg +
      separatorCount (adaCondition activeWitnessTree 3) activeWitnessMsg = 54 := by
    have h := length_adjacent_eq_delta2Literal_add_two_mul
      (adaCondition activeWitnessTree 3) activeWitnessTree 3 henc7
    omega
  have h200 : 200 < maxCharsAdjusted (data7.encoded.length + data7.adjacent.length)
      activeWitnessMsg.length := by
    rw [maxCharsAdjusted_gt_200_iff (by omega), hencLen7, hadjLen7, hlen]
    omega
  have hascii : ∀ c ∈ activeWitnessMsg, IsAscii c :=
    forall_of_all_decide activeWitnessMsg IsAscii (by decide)
  refine ⟨data7, data15, hascii, activeWitnessTree_isHuffmanBuild, by decide, henc7, hdec7,
    hadj7, htrav, hencLen7, hadjLen7, hlit, by omega, henc15, hdec15, hadj15, by omega, ?_, h200⟩
  rw [gsm7BitsPerChar_eq_val, hencLen7, hadjLen7, hlen]
  omega

/-- Standalone counterexample theorem to literal Equation (4) (`δ₂ = k * x`) from Section 4.2.1
(`paper.md:175`), demonstrating on a genuine optimal Huffman tree and ASCII message that
`delta2Literal + separatorCount ≠ data.adjacent.length` (undercounting by `2 * k` bits). -/
theorem literal_eq4_counterexample :
    ∃ data : AdaEncoded,
      IsHuffmanBuild (fun c ↦ activeWitnessMsg.count c)
        (activeWitnessMsg.dedup.map .leaf) activeWitnessTree ∧
      adaEncode activeWitnessTree 3 activeWitnessMsg = some data ∧
      0 < totalAdjCount (adaCondition activeWitnessTree 3) activeWitnessMsg ∧
      delta2Literal 3 (adaCondition activeWitnessTree 3) activeWitnessMsg +
        separatorCount (adaCondition activeWitnessTree 3) activeWitnessMsg ≠
          data.adjacent.length := by
  obtain ⟨data7, _, _, hbuild, _, henc7, _, hadj7, _, _, hadjLen7, hlit, _, _, _, _, _, _, _⟩ :=
    activeWitness_joint_nonvacuity
  exact ⟨data7, hbuild, henc7, by omega, by omega⟩

/-! ## Table 5 and Table 6 Exact Congruence and Capacity Verification -/

/-- The ten empirical rows of Table 5 (`paper.md:306-368`) for test cases `T1`–`T5` at
`T = 7` (`x = 3`) and `T = 15` (`x = 4`). -/
@[expose] def table5Rows : List Table5Row :=
  [ ⟨340, 3, 1344, 431, 23⟩, ⟨340, 4, 1308, 474, 27⟩,
    ⟨390, 3, 1463, 657, 67⟩, ⟨390, 4, 1448, 714, 65⟩,
    ⟨255, 3, 951, 370, 29⟩,  ⟨255, 4, 997, 344, 18⟩,
    ⟨267, 3, 1001, 378, 28⟩, ⟨267, 4, 1050, 341, 15⟩,
    ⟨314, 3, 1110, 513, 50⟩, ⟨314, 4, 1227, 433, 24⟩ ]

/-- Every single row of Table 5 satisfies the exact repaired ADA bit-length formula
`adjBits = (msgLen - 1) + absorbedCount * (bitWidth + 1)`, achieves strictly fewer than `5.6`
bits/char (exceeding `200` adjusted characters per 1,120-bit SMS), and strictly outperforms GSM
7-bit encoding (`> 26%` character enhancement). -/
theorem table5_table6_verified :
    ∀ row ∈ table5Rows,
      row.adjBits = (row.msgLen - 1) + row.absorbedCount * (row.bitWidth + 1) ∧
      200 < maxCharsAdjusted (row.encBits + row.adjBits) row.msgLen ∧
      26 < charEnhancementPct (row.encBits + row.adjBits) row.msgLen := by
  have hall : ∀ row ∈ table5Rows,
      row.adjBits = (row.msgLen - 1) + row.absorbedCount * (row.bitWidth + 1) ∧
      0 < row.encBits + row.adjBits ∧
      5 * (row.encBits + row.adjBits) < 28 * row.msgLen ∧
      126 * (row.encBits + row.adjBits) < 700 * row.msgLen := by
    decide
  intro row hrow
  rcases hall row hrow with ⟨h1, hB, h200_nat, h26_nat⟩
  have h200 : 200 < maxCharsAdjusted (row.encBits + row.adjBits) row.msgLen :=
    (maxCharsAdjusted_gt_200_iff hB).mpr h200_nat
  have h26 : 26 < charEnhancementPct (row.encBits + row.adjBits) row.msgLen := by
    rw [charEnhancementPct_eq hB]
    have hBr : (0 : ℝ) < ((row.encBits + row.adjBits : ℕ) : ℝ) := by exact_mod_cast hB
    have hreal : (126 : ℝ) * ((row.encBits + row.adjBits : ℕ) : ℝ) < 700 * (row.msgLen : ℝ) := by
      exact_mod_cast h26_nat
    have hdiv :
        (126 : ℝ) / 100 < 7 * (row.msgLen : ℝ) / ((row.encBits + row.adjBits : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hBr]
      linarith
    linarith
  exact ⟨h1, h200, h26⟩

/-- Across all five test cases `T1`–`T5` in Table 5 (`paper.md:308-368`), threshold `T = 7`
strictly uses fewer total bits than `T = 15` (Section 6.2, `paper.md:390`). -/
theorem table5_T7_strictly_better_than_T15 :
    (1344 + 431 < 1308 + 474) ∧
    (1463 + 657 < 1448 + 714) ∧
    (951 + 370 < 997 + 344) ∧
    (1001 + 378 < 1050 + 341) ∧
    (1110 + 513 < 1227 + 433) := by
  decide

end Papers.arxiv_2312_12495
