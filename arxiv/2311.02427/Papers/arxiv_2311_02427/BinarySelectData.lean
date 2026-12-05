module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.WordRAMBits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clark Two-Level Binary `select1` Structure and Space Bounds

This module implements Clark's (1996) two-level bit-packed binary `select1` structure inside
`Cslib.WordRAM` (`Basis.standard`), using `readBitsCode` from `WordRAMBits`.

For a bitstring `B` of length `N` (`L = max 1 (Nat.log 2 N)`, `L₂ = max 1 (Nat.log 2 L)`,
`b = max 1 (L / 2)`):
* **Superblocks** group `S₁ = L * L₂²` consecutive `true` bits; those spanning `≥ T₁ = L² * L₂³`
  bits store all `S₁` absolute positions explicitly (`O(N / log log N)` bits).
* **Short superblocks** (`span < T₁`) partition their `S₁` ones into `L` **mini-blocks** of
  `S₂ = L₂²` ones; mini-blocks spanning `≥ b` bits store relative offsets `< T₁` explicitly
  (`O(N (log log N)³ / log N)` bits), while mini-blocks spanning `< b` bits are answered directly
  from a `2^b · b`-entry Four-Russians lookup table (`O(√N · (log N)²)` bits).
* Queries execute in worst-case `O(1)` Word-RAM time (`≤ 220` instructions, zero loops, zero
  memory writes) in `N + O(N / log log N)` total bits (`o(N)` extra directory bits).

## Main definitions

* `Papers.arxiv_2311_02427.BinSelectData`, `buildBinSelectData`, `BinSelectAt`,
  `packBinSelectMem`: two-level Clark bit-packed layout for binary `select1`.
* `Papers.arxiv_2311_02427.binSelect1Code`: fixed `Cslib.WordRAM.Code .standard 24` program
  answering `bitSelect1 B k` in at most `220` Word-RAM instructions.
* `Papers.arxiv_2311_02427.bitSelect0`: complement binary `select0` specification.

## Main results

* `Papers.arxiv_2311_02427.binSelect1_spec_lookup`: exact mathematical correctness of the
  two-level Clark lookup for every `k < B.count true`.
* `Papers.arxiv_2311_02427.binSelect1Code_exec`: worst-case `O(1)` Word-RAM execution theorem.
* `Papers.arxiv_2311_02427.binSelectBits_le`: explicit `N + O(N / log log N)` bit bound.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Clark Two-Level Parameters -/

/-- Log parameter `L = max 1 (Nat.log 2 N)`. -/
@[expose] def selL (N : ℕ) : ℕ := max 1 (Nat.log 2 N)

/-- Iterated log parameter `L₂ = max 1 (Nat.log 2 (selL N))`. -/
@[expose] def selL2 (N : ℕ) : ℕ := max 1 (Nat.log 2 (selL N))

/-- Four-Russians chunk width `b = max 1 (Nat.log 2 N / 2)`. -/
@[expose] def selB (N : ℕ) : ℕ := max 1 (Nat.log 2 N / 2)

/-- Mini-block count step `S₂ = L₂²`. -/
@[expose] def selS2 (N : ℕ) : ℕ := selL2 N * selL2 N

/-- Superblock count step `S₁ = L * S₂ = L * L₂²`. -/
@[expose] def selS1 (N : ℕ) : ℕ := selL N * selS2 N

/-- Long-superblock span threshold `T₁ = L * L₂ * S₁ = L² * L₂³`. -/
@[expose] def selT1 (N : ℕ) : ℕ := selL N * selL2 N * selS1 N

/-- Helper: positive bounds on all Clark parameters. -/
theorem selParams_pos (N : ℕ) :
    1 ≤ selL N ∧ 1 ≤ selL2 N ∧ 1 ≤ selB N ∧ 1 ≤ selS2 N ∧ 1 ≤ selS1 N ∧ 1 ≤ selT1 N := by
  have hL : 1 ≤ selL N := by dsimp [selL]; omega
  have hL2 : 1 ≤ selL2 N := by dsimp [selL2]; omega
  have hB : 1 ≤ selB N := by dsimp [selB]; omega
  have hS2 : 1 ≤ selS2 N := Nat.mul_pos hL2 hL2
  have hS1 : 1 ≤ selS1 N := Nat.mul_pos hL hS2
  have hT1 : 1 ≤ selT1 N := Nat.mul_pos (Nat.mul_pos hL hL2) hS1
  exact ⟨hL, hL2, hB, hS2, hS1, hT1⟩

/-- Helper: `selS1 N ≤ selT1 N`. -/
theorem selS1_le_selT1 (N : ℕ) : selS1 N ≤ selT1 N := by
  have ⟨hL, hL2, _, _, _, _⟩ := selParams_pos N
  dsimp only [selT1]
  have h1 : 1 ≤ selL N * selL2 N := Nat.mul_pos hL hL2
  nlinarith

/-! ### Bit-Packed Clark Structure Construction -/

/-- Superblock span `bitSelect1 B (min (M - 1) ((g + 1) * S₁ - 1)) - bitSelect1 B (g * S₁)`. -/
@[expose] def superSpan (B : List Bool) (g : ℕ) : ℕ :=
  let M := B.count true
  let S1 := selS1 B.length
  bitSelect1 B (min (M - 1) ((g + 1) * S1 - 1)) - bitSelect1 B (g * S1)

/-- Whether superblock `g` is long (`superSpan B g ≥ selT1 B.length`). -/
@[expose] def isLongSuper (B : List Bool) (g : ℕ) : Bool :=
  decide (selT1 B.length ≤ superSpan B g)

/-- Mini-block span inside superblock `g` at mini-block index `m`. -/
@[expose] def miniSpan (B : List Bool) (g m : ℕ) : ℕ :=
  let M := B.count true
  let k0 := g * selS1 B.length + m * selS2 B.length
  bitSelect1 B (min (M - 1) (k0 + selS2 B.length - 1)) - bitSelect1 B k0

/-- Whether mini-block `(g, m)` is active (`k0 < M`) and long (`miniSpan B g m ≥ selB B.length`). -/
@[expose] def isLongMini (B : List Bool) (g m : ℕ) : Bool :=
  let M := B.count true
  let k0 := g * selS1 B.length + m * selS2 B.length
  decide (k0 < M ∧ selB B.length ≤ miniSpan B g m)

/-- Number of entries appended to `longSuperArr` by superblock `g`. -/
@[expose] def longSuperLen (B : List Bool) (g : ℕ) : ℕ :=
  if isLongSuper B g then min (B.count true - g * selS1 B.length) (selS1 B.length) else 0

/-- Entries appended to `longSuperArr` by superblock `g`. -/
@[expose] def longSuperChunk (B : List Bool) (g : ℕ) : List ℕ :=
  (List.range (longSuperLen B g)).map fun r ↦ bitSelect1 B (g * selS1 B.length + r)

/-- Number of entries appended to `longMiniArr` by mini-block `(g, m)`. -/
@[expose] def longMiniLen (B : List Bool) (g m : ℕ) : ℕ :=
  let k0 := g * selS1 B.length + m * selS2 B.length
  if isLongMini B g m then min (B.count true - k0) (selS2 B.length) else 0

/-- Relative-offset entries (`pos - start_g`) appended to `longMiniArr` by mini-block `(g, m)`. -/
@[expose] def longMiniChunk (B : List Bool) (g m : ℕ) : List ℕ :=
  let startG := bitSelect1 B (g * selS1 B.length)
  let k0 := g * selS1 B.length + m * selS2 B.length
  (List.range (longMiniLen B g m)).map fun r ↦ bitSelect1 B (k0 + r) - startG

/-- All `longMiniArr` entries contributed by a short superblock `g` (empty if `g` is long). -/
@[expose] def superLongMiniChunk (B : List Bool) (g : ℕ) : List ℕ :=
  if isLongSuper B g then []
  else (List.range (selL B.length)).flatMap (longMiniChunk B g)

/-- Flat 3-field mini-block directory entries contributed by a short superblock `g`. -/
@[expose] def superMiniDirChunk (B : List Bool) (g : ℕ) : List ℕ :=
  let N := B.length
  let M := B.count true
  let L := selL N
  let S1 := selS1 N
  let S2 := selS2 N
  if isLongSuper B g then []
  else
    let startG := bitSelect1 B (g * S1)
    (List.range L).flatMap fun m ↦
      let k0 := g * S1 + m * S2
      let relStart := if k0 < M then bitSelect1 B k0 - startG else 0
      let flag := if isLongMini B g m then 1 else 0
      let localPtr := ((List.range m).map (longMiniLen B g)).sum
      [relStart, flag, localPtr]

/-- Prefix sum of `longSuperLen B g'` over `g' < g`. -/
@[expose] def prefixLongSuper (B : List Bool) (g : ℕ) : ℕ :=
  ((List.range g).map (longSuperLen B)).sum

/-- Number of short superblocks `< g`. -/
@[expose] def prefixShortCount (B : List Bool) (g : ℕ) : ℕ :=
  (List.range g).countP fun g' ↦ !isLongSuper B g'

/-- Prefix sum of `(superLongMiniChunk B g').length` over `g' < g`. -/
@[expose] def prefixLongMini (B : List Bool) (g : ℕ) : ℕ :=
  ((List.range g).map fun g' ↦ (superLongMiniChunk B g').length).sum

/-- Semantic characterization of `isLongMini B g m = false` on active mini-blocks. -/
theorem miniSpan_lt_of_isLongMini_false {B : List Bool} {g m : ℕ}
    (hk0 : g * selS1 B.length + m * selS2 B.length < B.count true)
    (h : isLongMini B g m = false) : miniSpan B g m < selB B.length := by
  dsimp only [isLongMini] at h; simp only [decide_eq_false_iff_not, not_and, not_le] at h
  exact h hk0

/-- Length of `longSuperChunk B g`. -/
theorem longSuperChunk_length (B : List Bool) (g : ℕ) :
    (longSuperChunk B g).length = longSuperLen B g := by simp [longSuperChunk]

/-- Value of `longSuperLen B g` on long superblocks. -/
theorem longSuperLen_of_long {B : List Bool} {g : ℕ} (h : isLongSuper B g = true) :
    longSuperLen B g = min (B.count true - g * selS1 B.length) (selS1 B.length) := by
  simp [longSuperLen, h]

/-- Length of `longMiniChunk B g m`. -/
theorem longMiniChunk_length (B : List Bool) (g m : ℕ) :
    (longMiniChunk B g m).length = longMiniLen B g m := by simp [longMiniChunk]

/-- Value of `longMiniLen B g m` on long mini-blocks. -/
theorem longMiniLen_of_long {B : List Bool} {g m : ℕ} (h : isLongMini B g m = true) :
    longMiniLen B g m =
      min (B.count true - (g * selS1 B.length + m * selS2 B.length)) (selS2 B.length) := by
  simp [longMiniLen, h]

/-- Formula for `superLongMiniChunk B g` on short superblocks. -/
theorem superLongMiniChunk_of_short {B : List Bool} {g : ℕ} (h : isLongSuper B g = false) :
    superLongMiniChunk B g = (List.range (selL B.length)).flatMap (longMiniChunk B g) := by
  simp [superLongMiniChunk, h]

/-- Formula for `superMiniDirChunk B g` on short superblocks. -/
theorem superMiniDirChunk_of_short {B : List Bool} {g : ℕ} (h : isLongSuper B g = false) :
    superMiniDirChunk B g = (List.range (selL B.length)).flatMap fun m ↦
      let k0 := g * selS1 B.length + m * selS2 B.length
      [if k0 < B.count true then bitSelect1 B k0 - bitSelect1 B (g * selS1 B.length) else 0,
        if isLongMini B g m then 1 else 0, ((List.range m).map (longMiniLen B g)).sum] := by
  simp [superMiniDirChunk, h]

/-- Length of `superMiniDirChunk B g`. -/
theorem superMiniDirChunk_length (B : List Bool) (g : ℕ) :
    (superMiniDirChunk B g).length = if isLongSuper B g then 0 else 3 * selL B.length := by
  dsimp only [superMiniDirChunk]; split_ifs
  · simp
  · rw [List.length_flatMap]; simp [Nat.mul_comm]

/-- Count characterization of `prefixShortCount B g`. -/
theorem prefixShortCount_eq (B : List Bool) (g : ℕ) :
    prefixShortCount B g = (List.range g).countP fun g' ↦ !isLongSuper B g' := rfl

/-- Sum characterization of `prefixLongSuper B g`. -/
theorem prefixLongSuper_eq (B : List Bool) (g : ℕ) :
    prefixLongSuper B g = ((List.range g).map (longSuperLen B)).sum := rfl

/-- Number of superblocks for `B`: `0` if `M = 0`, else `(M - 1) / S₁ + 1`. -/
@[expose] def numSelectSuper (B : List Bool) : ℕ :=
  let M := B.count true
  if M = 0 then 0 else (M - 1) / selS1 B.length + 1

/-- Bit-packed Clark binary `select1` structure built from a bitstring `B : List Bool`. -/
structure BinSelectData (B : List Bool) where
  /-- Raw bitstring padded by `b` trailing `false` bits so every `b`-bit read stays in bounds. -/
  rawPadded : List Bool
  /-- Flat 4-field superblock directory (`[startG, flag, ptr1, ptr2]`, width `wN`). -/
  superDir : List ℕ
  /-- Explicit absolute positions for all long superblocks (width `wN`). -/
  longSuperArr : List ℕ
  /-- Flat 3-field mini-block directory (`[relStart, flag, localPtr]`, width `wMini`). -/
  miniDir : List ℕ
  /-- Explicit superblock-relative positions for all long mini-blocks (width `wMini`). -/
  longMiniArr : List ℕ
  /-- Four-Russians select table indexed by `word * b + rem` (`word < 2^b`, width `wB`). -/
  frSelect : List ℕ
  /-- Full concatenated bitstring. -/
  bits : List Bool

/-- Construct the concrete bit-packed Clark `BinSelectData B` for any bitstring `B`. -/
def buildBinSelectData (B : List Bool) : BinSelectData B :=
  let N := B.length
  let b := selB N
  let S1 := selS1 N
  let T1 := selT1 N
  let wN := bitWidth N
  let wMini := bitWidth T1
  let wB := bitWidth b
  let numS := numSelectSuper B
  let rawPadded := B ++ List.replicate b false
  let superDir := (List.range numS).flatMap fun g ↦
    let startG := bitSelect1 B (g * S1)
    if isLongSuper B g then [startG, 1, prefixLongSuper B g, 0]
    else [startG, 0, prefixShortCount B g, prefixLongMini B g]
  let longSuperArr := (List.range numS).flatMap (longSuperChunk B)
  let miniDir := (List.range numS).flatMap (superMiniDirChunk B)
  let longMiniArr := (List.range numS).flatMap (superLongMiniChunk B)
  let frSelect := (List.range (2 ^ b * b)).map fun idx ↦
    let word := idx / b
    let rem := idx % b
    let pos := bitSelect1 (natToBits b word) rem
    if pos < b then pos else 0
  let bits := rawPadded ++
    encodeArray wN superDir ++
    encodeArray wN longSuperArr ++
    encodeArray wMini miniDir ++
    encodeArray wMini longMiniArr ++
    encodeArray wB frSelect
  ⟨rawPadded, superDir, longSuperArr, miniDir, longMiniArr, frSelect, bits⟩

/-- Exposed field equations for `buildBinSelectData B` used by `BinarySelect.lean`. -/
theorem buildBinSelectData_spec (B : List Bool) :
    (buildBinSelectData B).rawPadded = B ++ List.replicate (selB B.length) false ∧
    (buildBinSelectData B).superDir = ((List.range (numSelectSuper B)).flatMap fun g ↦
      if isLongSuper B g then [bitSelect1 B (g * selS1 B.length), 1, prefixLongSuper B g, 0]
      else [bitSelect1 B (g * selS1 B.length), 0, prefixShortCount B g, prefixLongMini B g]) ∧
    (buildBinSelectData B).longSuperArr =
      (List.range (numSelectSuper B)).flatMap (longSuperChunk B) ∧
    (buildBinSelectData B).miniDir =
      (List.range (numSelectSuper B)).flatMap (superMiniDirChunk B) ∧
    (buildBinSelectData B).longMiniArr =
      (List.range (numSelectSuper B)).flatMap (superLongMiniChunk B) ∧
    (buildBinSelectData B).frSelect.length = 2 ^ selB B.length * selB B.length ∧
    (buildBinSelectData B).bits = (buildBinSelectData B).rawPadded ++
      encodeArray (bitWidth B.length) (buildBinSelectData B).superDir ++
      encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr ++
      encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).miniDir ++
      encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).longMiniArr ++
      encodeArray (bitWidth (selB B.length)) (buildBinSelectData B).frSelect := by
  dsimp only [buildBinSelectData]
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp, rfl⟩

/-! ### Exact Table-Indexing & Correctness Lemmas -/

/-- Helper: indexing into `((List.range n).flatMap f)` at the prefix offset of index `i < n`. -/
theorem getElem_flatMap_range {α : Type*} (f : ℕ → List α) {n i r : ℕ}
    (hi : i < n) (hr : r < (f i).length) :
    let off := ((List.range i).map fun j ↦ (f j).length).sum
    off + r < ((List.range n).flatMap f).length ∧
      ((List.range n).flatMap f)[off + r]'(by
        have hsplit : List.range n =
            List.range i ++ i :: (List.range (n - i - 1)).map (i + 1 + ·) := by
          have hn : n = i + (1 + (n - i - 1)) := by omega
          conv_lhs => rw [hn, List.range_add]
          congr 1
          rw [List.range_add]
          simp
        rw [hsplit, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
        have hlen : ((List.range i).flatMap f).length =
            ((List.range i).map fun j ↦ (f j).length).sum := by
          rw [List.length_flatMap]
        omega) = (f i)[r]'hr := by
  dsimp only
  have hsplit : List.range n = List.range i ++ i :: (List.range (n - i - 1)).map (i + 1 + ·) := by
    have hn : n = i + (1 + (n - i - 1)) := by omega
    conv_lhs => rw [hn, List.range_add]
    congr 1
    rw [List.range_add]
    simp
  have hlen : ((List.range i).flatMap f).length =
      ((List.range i).map fun j ↦ (f j).length).sum := List.length_flatMap
  have hlt : ((List.range i).map fun j ↦ (f j).length).sum + r <
      ((List.range n).flatMap f).length := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append,
      hlen]
    omega
  refine ⟨hlt, ?_⟩
  have heq : ((List.range n).flatMap f) =
      ((List.range i).flatMap f) ++
        (f i ++ ((List.range (n - i - 1)).map (i + 1 + ·)).flatMap f) := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hcast : ∀ {l₁ l₂ : List α} (h : l₁ = l₂) (k : ℕ) (hk : k < l₁.length),
      l₁[k]'hk = l₂[k]'(h ▸ hk) := by
    rintro l₁ l₂ rfl _ _; rfl
  rw [hcast heq _ hlt, List.getElem_append_right (by rw [hlen]; omega)]
  have hsub : ((List.range i).map fun j ↦ (f j).length).sum + r -
      ((List.range i).flatMap f).length = r := by omega
  simp only [hsub, List.getElem_append_left hr]

/-- Monotonicity of `bitSelect1 B`: `k₁ < k₂ < B.count true → bitSelect1 B k₁ < bitSelect1 B k₂`. -/
theorem bitSelect1_strictMono {B : List Bool} {k₁ k₂ : ℕ}
    (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < B.count true) :
    bitSelect1 B k₁ < bitSelect1 B k₂ := by
  have h1 : k₁ < (onesPositions B).length := by rw [length_onesPositions]; omega
  have h2 : k₂ < (onesPositions B).length := by rw [length_onesPositions]; omega
  have hs1 : bitSelect1 B k₁ = (onesPositions B)[k₁]'h1 := by
    rw [bitSelect1_eq, List.getD_eq_getElem?_getD]; simp [h1]
  have hs2 : bitSelect1 B k₂ = (onesPositions B)[k₂]'h2 := by
    rw [bitSelect1_eq, List.getD_eq_getElem?_getD]; simp [h2]
  rw [hs1, hs2]
  exact List.pairwise_iff_getElem.mp (pairwise_lt_onesPositions B) k₁ k₂ h1 h2 hk₁₂

/-- Monotonicity of `bitSelect1 B` (`≤`). -/
theorem bitSelect1_mono {B : List Bool} {k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < B.count true) :
    bitSelect1 B k₁ ≤ bitSelect1 B k₂ := by
  rcases eq_or_lt_of_le hk₁₂ with rfl | hlt
  · exact le_rfl
  · exact (bitSelect1_strictMono hlt hk₂).le

/-- Local `bitSelect1` inside a `b`-bit slice of `rawPadded` starting at `startM = bitSelect1 B k0`
recovers `bitSelect1 B (k0 + rem) - startM` whenever `bitSelect1 B (k0 + rem) - startM < b`. -/
theorem bitSelect1_window_eq {B : List Bool} {k0 rem b : ℕ}
    (hb : b = selB B.length)
    (hk : k0 + rem < B.count true)
    (hspan : bitSelect1 B (k0 + rem) - bitSelect1 B k0 < b) :
    let rawPadded := B ++ List.replicate b false
    let startM := bitSelect1 B k0
    let word := bitsToNat ((rawPadded.drop startM).take b)
    rem < b ∧ bitSelect1 (natToBits b word) rem = bitSelect1 B (k0 + rem) - startM := by
  dsimp only
  set raw := B ++ List.replicate b false
  set startM := bitSelect1 B k0
  set pos := bitSelect1 B (k0 + rem)
  have hpos_ge : startM ≤ pos := bitSelect1_mono (by omega) hk
  have hpos_lt : pos < B.length := (bitSelect1_spec hk).1
  have hstart_lt : startM < B.length := (bitSelect1_spec (by omega : k0 < B.count true)).1
  have hrem_lt_b : rem < b := by
    -- The `rem + 1` positions `bitSelect1 B (k0 + j)` strictly increase inside `[startM, pos]`.
    have hle : ∀ j, j ≤ rem → startM + j ≤ bitSelect1 B (k0 + j) := by
      intro j hj
      induction j with
      | zero => simp [startM]
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 := bitSelect1_strictMono (B := B) (k₁ := k0 + j) (k₂ := k0 + (j + 1))
          (by omega) (by omega)
        omega
    have := hle rem le_rfl
    omega
  refine ⟨hrem_lt_b, ?_⟩
  have hlen_slice : ((raw.drop startM).take b).length = b := by
    rw [List.length_take, List.length_drop]
    have : raw.length = B.length + b := by simp [raw]
    omega
  set word := bitsToNat ((raw.drop startM).take b)
  have hword_lt : word < 2 ^ b :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow _)
      (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
  have hnat_eq : natToBits b word = (raw.drop startM).take b := by
    have hinj : ∀ {l₁ l₂ : List Bool},
        l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ hl _; cases l₂ <;> simp_all
      | cons a as ih =>
        intro l₂ hl heq
        cases l₂ with
        | nil => simp at hl
        | cons c cs =>
          simp only [bitsToNat_cons, List.length_cons] at hl heq
          have hac : a = c := by cases a <;> cases c <;> simp_all <;> omega
          subst hac
          have htail : bitsToNat as = bitsToNat cs := by cases a <;> simp at heq <;> omega
          rw [ih (by omega) htail]
    apply hinj
    · rw [length_natToBits, hlen_slice]
    · rw [bitsToNat_natToBits_of_lt hword_lt]
  rw [hnat_eq]
  apply bitSelect1_eq_of_rank
  · rw [hlen_slice]; exact hspan
  · have hget : ((raw.drop startM).take b).getD (pos - startM) false =
        B.getD pos false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have hi1 : pos - startM < ((raw.drop startM).take b).length := by rw [hlen_slice]; exact hspan
      simp only [hi1, List.getElem?_eq_getElem, Option.getD_some, List.getElem_take,
        List.getElem_drop, hpos_lt]
      have hidx : startM + (pos - startM) = pos := by omega
      simp only [hidx, raw]
      rw [List.getElem_append_left hpos_lt]
    rw [hget]
    exact (bitSelect1_spec hk).2.1
  · -- `bitRank1 ((raw.drop startM).take b) (pos - startM) = rem`.
    rw [bitRank1_eq, List.take_take, Nat.min_eq_left hspan.le]
    have htake : (raw.drop startM).take (pos - startM) = (B.drop startM).take (pos - startM) := by
      dsimp only [raw]
      rw [List.drop_append, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rw [htake]
    have hadd := bitRank1_add B startM (pos - startM)
    rw [Nat.add_sub_cancel' hpos_ge] at hadd
    have hr1 : bitRank1 B startM = k0 := (bitSelect1_spec (by omega : k0 < B.count true)).2.2
    have hr2 : bitRank1 B pos = k0 + rem := (bitSelect1_spec hk).2.2
    omega

private lemma binSelect1_lookup_shortMini_aux (B : List Bool) {k g m rem : ℕ}
    (hk : k < B.count true) (hrem_lt : rem < selS2 B.length)
    (hk_full : g * selS1 B.length + m * selS2 B.length + rem = k)
    (hlongM_f : isLongMini B g m = false) :
    let D := buildBinSelectData B
    let b := selB B.length
    let p0 := bitSelect1 B (g * selS1 B.length + m * selS2 B.length)
    let word := bitsToNat ((D.rawPadded.drop p0).take b)
    p0 + D.frSelect.getD (word * b + rem) 0 = bitSelect1 B k := by
  dsimp only
  set b := selB B.length with hb_eq
  have hb_pos : 1 ≤ b := le_max_left _ _
  have hk0_lt : g * selS1 B.length + m * selS2 B.length < B.count true := by omega
  have hspan_lt : miniSpan B g m < b := by
    dsimp only [isLongMini] at hlongM_f
    simp only [decide_eq_false_iff_not, not_and, not_le, ← hb_eq] at hlongM_f
    exact hlongM_f hk0_lt
  have hk_le_end : k ≤ min (B.count true - 1) (g * selS1 B.length + m * selS2 B.length +
      selS2 B.length - 1) := by omega
  have hpos_le_end : bitSelect1 B k ≤
      bitSelect1 B (min (B.count true - 1) (g * selS1 B.length + m * selS2 B.length +
        selS2 B.length - 1)) := bitSelect1_mono (B := B) hk_le_end (by omega)
  have hspan_k : bitSelect1 B (g * selS1 B.length + m * selS2 B.length + rem) -
      bitSelect1 B (g * selS1 B.length + m * selS2 B.length) < b := by
    dsimp only [miniSpan] at hspan_lt
    rw [hk_full]
    omega
  have hwin := bitSelect1_window_eq (B := B) (k0 := g * selS1 B.length + m * selS2 B.length)
    (rem := rem) (b := b) rfl (by omega) hspan_k
  set p0 := bitSelect1 B (g * selS1 B.length + m * selS2 B.length)
  set word := bitsToNat (((buildBinSelectData B).rawPadded.drop p0).take b)
  have hword_lt : word < 2 ^ b :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow _)
      (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
  have hidx_lt : word * b + rem < 2 ^ b * b := by
    have h2 : (word + 1) * b ≤ 2 ^ b * b := Nat.mul_le_mul_right b hword_lt
    have h3 : (word + 1) * b = word * b + b := by ring
    omega
  have hdiv : (word * b + rem) / b = word := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hwin.1, Nat.zero_add]
  have hmod : (word * b + rem) % b = rem := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwin.1]
  have hfr_get : (buildBinSelectData B).frSelect.getD (word * b + rem) 0 =
      if bitSelect1 (natToBits b word) rem < b then
        bitSelect1 (natToBits b word) rem else 0 := by
    dsimp only [buildBinSelectData]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by rw [← hb_eq]; exact hidx_lt)]
    simp only [Option.map_some, Option.getD_some, ← hb_eq, hdiv, hmod]
  have hwin_eq : bitSelect1 (natToBits b word) rem =
      bitSelect1 B (g * selS1 B.length + m * selS2 B.length + rem) - p0 := hwin.2
  rw [hfr_get, hwin_eq, hk_full]
  have hspan_k' : bitSelect1 B k - p0 < b := by
    rw [hk_full] at hspan_k; exact hspan_k
  simp only [hspan_k', ↓reduceIte]
  exact Nat.add_sub_cancel' (bitSelect1_mono (B := B) (by omega) hk)

/-- Exact mathematical correctness of Clark's 2-level table lookup for every `k < B.count true`. -/
theorem binSelect1_lookup_eq (B : List Bool) {k : ℕ} (hk : k < B.count true) :
    let D := buildBinSelectData B
    let N := B.length
    let b := selB N
    let L := selL N
    let S1 := selS1 N
    let S2 := selS2 N
    let g := k / S1
    let r1 := k % S1
    let startG := D.superDir.getD (4 * g) 0
    let flagG := D.superDir.getD (4 * g + 1) 0
    let ptr1G := D.superDir.getD (4 * g + 2) 0
    let ptr2G := D.superDir.getD (4 * g + 3) 0
    (if flagG = 1 then
      D.longSuperArr.getD (ptr1G + r1) 0
    else
      let m := r1 / S2
      let rem := r1 % S2
      let miniIdx := ptr1G * L + m
      let relStart := D.miniDir.getD (3 * miniIdx) 0
      let flagM := D.miniDir.getD (3 * miniIdx + 1) 0
      let localPtr := D.miniDir.getD (3 * miniIdx + 2) 0
      if flagM = 1 then
        startG + D.longMiniArr.getD (ptr2G + localPtr + rem) 0
      else
        let word := bitsToNat ((D.rawPadded.drop (startG + relStart)).take b)
        startG + relStart + D.frSelect.getD (word * b + rem) 0) = bitSelect1 B k := by
  dsimp only
  set D := buildBinSelectData B with hD_eq
  set N := B.length with hN_eq
  set M := B.count true with hM_eq
  set b := selB N with hb_eq
  set L := selL N with hL_eq
  set S1 := selS1 N with hS1_eq
  set S2 := selS2 N with hS2_eq
  have ⟨hL_pos, hL2_pos, hb_pos, hS2_pos, hS1_pos, hT1_pos⟩ := selParams_pos N
  have hM_pos : 1 ≤ M := by omega
  set g := k / S1 with hg_eq
  set r1 := k % S1 with hr1_eq_def
  have hk_eq : g * S1 + r1 = k := by
    rw [hg_eq, hr1_eq_def]; linarith [Nat.div_add_mod k S1, Nat.mul_comm S1 (k / S1)]
  have hr1_lt : r1 < S1 := Nat.mod_lt k (by omega)
  have hg_lt : g < numSelectSuper B := by
    dsimp only [numSelectSuper]
    have hM_ne : M ≠ 0 := by omega
    rw [← hM_eq, ← hN_eq, ← hS1_eq]
    simp only [hM_ne, ↓reduceIte]
    have : k ≤ M - 1 := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
  -- Superblock directory entries at `4 * g + {0, 1, 2, 3}`.
  let sf : ℕ → List ℕ := fun g' ↦
    let startG' := bitSelect1 B (g' * S1)
    if isLongSuper B g' then [startG', 1, prefixLongSuper B g', 0]
    else [startG', 0, prefixShortCount B g', prefixLongMini B g']
  have hsf_len : ∀ g', (sf g').length = 4 := by
    intro g'; dsimp only [sf]; split_ifs <;> rfl
  have hsf_off : ((List.range g).map fun j ↦ (sf j).length).sum = 4 * g := by
    simp only [hsf_len, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
  have hsuperDir_eq : D.superDir = (List.range (numSelectSuper B)).flatMap sf := rfl
  have hget_sf : ∀ j (hj : j < 4),
      D.superDir.getD (4 * g + j) 0 = (sf g)[j]'(by rw [hsf_len]; exact hj) := by
    intro j hj
    rcases getElem_flatMap_range sf hg_lt (by rw [hsf_len]; exact hj : j < (sf g).length) with
      ⟨h1, h2⟩
    have h1' : 4 * g + j < D.superDir.length := by rw [hsuperDir_eq, ← hsf_off]; exact h1
    rw [List.getD_eq_getElem?_getD]
    simp only [h1', List.getElem?_eq_getElem, Option.getD_some]
    have hidx : 4 * g + j = ((List.range g).map fun x ↦ (sf x).length).sum + j := by rw [hsf_off]
    simpa only [hsuperDir_eq, hidx] using h2
  have hget0 : D.superDir.getD (4 * g) 0 = (sf g)[0]'(by rw [hsf_len]; omega) := by
    simpa using hget_sf 0 (by omega)
  rw [hget0, hget_sf 1 (by omega), hget_sf 2 (by omega), hget_sf 3 (by omega)]
  by_cases hlongG : isLongSuper B g = true
  · -- Case 1: Long superblock.
    have hsf1 : (sf g)[1]'(by rw [hsf_len]; omega) = 1 := by dsimp only [sf]; simp [hlongG]
    have hsf2 : (sf g)[2]'(by rw [hsf_len]; omega) = prefixLongSuper B g := by
      dsimp only [sf]; simp [hlongG]
    rw [hsf1, hsf2]
    simp only [↓reduceIte]
    have hr1_len : r1 < (longSuperChunk B g).length := by
      simp only [longSuperChunk, List.length_map, List.length_range, longSuperLen, hlongG,
        ↓reduceIte, ← hM_eq, ← hN_eq, ← hS1_eq]
      omega
    have hchunk_len : ∀ j, (longSuperChunk B j).length = longSuperLen B j := by
      intro j; simp [longSuperChunk]
    have hoff_eq : ((List.range g).map fun j ↦ (longSuperChunk B j).length).sum =
        prefixLongSuper B g := by
      simp only [hchunk_len, prefixLongSuper]
    rcases getElem_flatMap_range (longSuperChunk B) hg_lt hr1_len with ⟨h1, h2⟩
    have h1' : prefixLongSuper B g + r1 < D.longSuperArr.length := by
      change prefixLongSuper B g + r1 <
        ((List.range (numSelectSuper B)).flatMap (longSuperChunk B)).length
      rw [← hoff_eq]; exact h1
    change ((List.range (numSelectSuper B)).flatMap (longSuperChunk B)).getD
      (prefixLongSuper B g + r1) 0 = bitSelect1 B k
    rw [List.getD_eq_getElem?_getD]
    have h1'' : prefixLongSuper B g + r1 <
        ((List.range (numSelectSuper B)).flatMap (longSuperChunk B)).length := h1'
    simp only [h1'', List.getElem?_eq_getElem, Option.getD_some]
    have h2' : ((List.range (numSelectSuper B)).flatMap (longSuperChunk B))[
        prefixLongSuper B g + r1]'h1'' = (longSuperChunk B g)[r1]'hr1_len := by
      have hidx : prefixLongSuper B g + r1 =
          ((List.range g).map fun j ↦ (longSuperChunk B j).length).sum + r1 := by rw [hoff_eq]
      simpa only [hidx] using h2
    rw [h2']
    simp only [longSuperChunk, List.getElem_map, List.getElem_range, ← hN_eq, ← hS1_eq, hk_eq]
  · -- Case 2: Short superblock.
    have hlongG_f : isLongSuper B g = false := by cases h : isLongSuper B g <;> simp_all
    have hsf0 : (sf g)[0]'(by rw [hsf_len]; omega) = bitSelect1 B (g * S1) := by
      dsimp only [sf]; simp [hlongG_f]
    have hsf1 : (sf g)[1]'(by rw [hsf_len]; omega) = 0 := by dsimp only [sf]; simp [hlongG_f]
    have hsf2 : (sf g)[2]'(by rw [hsf_len]; omega) = prefixShortCount B g := by
      dsimp only [sf]; simp [hlongG_f]
    have hsf3 : (sf g)[3]'(by rw [hsf_len]; omega) = prefixLongMini B g := by
      dsimp only [sf]; simp [hlongG_f]
    rw [hsf0, hsf1, hsf2, hsf3]
    simp only [Nat.zero_ne_one, ↓reduceIte]
    set m := r1 / S2 with hm_eq
    set rem := r1 % S2 with hrem_eq
    have hm_lt : m < L := by
      have hS1_def : S1 = L * S2 := rfl
      rw [hS1_def] at hr1_lt
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < S2)).mpr (by linarith [Nat.mul_comm L S2])
    have hr1_eq : m * S2 + rem = r1 := by
      rw [hm_eq, hrem_eq]; linarith [Nat.div_add_mod r1 S2, Nat.mul_comm S2 (r1 / S2)]
    have hk0_lt : g * S1 + m * S2 < M := by omega
    have hk_full : g * S1 + m * S2 + rem = k := by omega
    -- Compute offset in `miniDir`.
    have hmd_len : ∀ j, (superMiniDirChunk B j).length =
        if isLongSuper B j then 0 else 3 * L := by
      intro j
      dsimp only [superMiniDirChunk]
      split_ifs
      · simp
      · rw [List.length_flatMap]
        simp only [List.length_cons, List.length_nil, List.map_const', sum_replicate_nat,
          List.length_range, ← hN_eq, ← hL_eq, Nat.mul_comm]
    have hmd_off : ((List.range g).map fun j ↦ (superMiniDirChunk B j).length).sum =
        3 * (prefixShortCount B g * L) := by
      dsimp only [prefixShortCount]
      have hgen : ∀ l : List ℕ,
          (l.map fun j ↦ if isLongSuper B j then 0 else 3 * L).sum =
            3 * (l.countP (fun j ↦ !isLongSuper B j) * L) := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          cases isLongSuper B a <;> simp
          ring
      simp only [hmd_len]
      exact hgen (List.range g)
    have hget_md : ∀ j (hj : j < 3),
        D.miniDir.getD (3 * (prefixShortCount B g * L + m) + j) 0 =
          [bitSelect1 B (g * S1 + m * S2) - bitSelect1 B (g * S1),
            if isLongMini B g m then 1 else 0,
            ((List.range m).map (longMiniLen B g)).sum][j]'(by
              simp only [List.length_cons, List.length_nil]; omega) := by
      intro j hj
      have hidx_eq : 3 * (prefixShortCount B g * L + m) + j =
          3 * (prefixShortCount B g * L) + (3 * m + j) := by omega
      have hchunk_idx : 3 * m + j < (superMiniDirChunk B g).length := by
        rw [hmd_len, hlongG_f]; simp; omega
      rcases getElem_flatMap_range (superMiniDirChunk B) hg_lt hchunk_idx with ⟨h1a, h1b⟩
      have h1a' : 3 * (prefixShortCount B g * L) + (3 * m + j) <
          ((List.range (numSelectSuper B)).flatMap (superMiniDirChunk B)).length := by
        rw [← hmd_off]; exact h1a
      change ((List.range (numSelectSuper B)).flatMap (superMiniDirChunk B)).getD _ 0 = _
      rw [hidx_eq, List.getD_eq_getElem?_getD]
      simp only [h1a', List.getElem?_eq_getElem, Option.getD_some]
      have h1b' : ((List.range (numSelectSuper B)).flatMap (superMiniDirChunk B))[
          3 * (prefixShortCount B g * L) + (3 * m + j)]'h1a' =
          (superMiniDirChunk B g)[3 * m + j]'hchunk_idx := by
        have hidx2 : 3 * (prefixShortCount B g * L) + (3 * m + j) =
            ((List.range g).map fun x ↦ (superMiniDirChunk B x).length).sum + (3 * m + j) := by
          rw [hmd_off]
        simpa only [hidx2] using h1b
      rw [h1b']
      let mf : ℕ → List ℕ := fun m' ↦
        let k0 := g * S1 + m' * S2
        let relStart := if k0 < M then bitSelect1 B k0 - bitSelect1 B (g * S1) else 0
        let flag := if isLongMini B g m' then 1 else 0
        let localPtr := ((List.range m').map (longMiniLen B g)).sum
        [relStart, flag, localPtr]
      have hmf_len : ∀ m', (mf m').length = 3 := fun _ ↦ rfl
      have hmf_off : ((List.range m).map fun j' ↦ (mf j').length).sum = 3 * m := by
        simp only [hmf_len, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
      rcases getElem_flatMap_range mf hm_lt (by rw [hmf_len]; exact hj : j < (mf m).length) with
        ⟨h2a, h2b⟩
      have hsm_eq : superMiniDirChunk B g = (List.range L).flatMap mf := by
        dsimp only [superMiniDirChunk]; simp only [hlongG_f, Bool.false_eq_true, ↓reduceIte]; rfl
      have h2a' : 3 * m + j < ((List.range L).flatMap mf).length := by rw [← hmf_off]; exact h2a
      have hsm_get : (superMiniDirChunk B g)[3 * m + j]'hchunk_idx =
          ((List.range L).flatMap mf)[3 * m + j]'h2a' := by
        have hcast : ∀ {l₁ l₂ : List ℕ} (h : l₁ = l₂) (k : ℕ) (hk : k < l₁.length),
            l₁[k]'hk = l₂[k]'(h ▸ hk) := by rintro l₁ l₂ rfl _ _; rfl
        exact hcast hsm_eq _ hchunk_idx
      rw [hsm_get]
      have h2b' : ((List.range L).flatMap mf)[3 * m + j]'h2a' =
          (mf m)[j]'(by rw [hmf_len]; exact hj) := by
        have hidx3 : 3 * m + j = ((List.range m).map fun j' ↦ (mf j').length).sum + j := by
          rw [hmf_off]
        simpa only [hidx3] using h2b
      rw [h2b']
      dsimp only [mf]
      simp only [hk0_lt, ↓reduceIte]
    have hget_md0 : D.miniDir.getD (3 * (prefixShortCount B g * L + m)) 0 =
        bitSelect1 B (g * S1 + m * S2) - bitSelect1 B (g * S1) := by
      simpa using hget_md 0 (by omega)
    rw [hget_md0, hget_md 1 (by omega), hget_md 2 (by omega)]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    have hstartG_le_m : bitSelect1 B (g * S1) ≤ bitSelect1 B (g * S1 + m * S2) :=
      bitSelect1_mono (B := B) (by omega) hk0_lt
    by_cases hlongM : isLongMini B g m = true
    · -- Case 2a: Long mini-block.
      simp only [hlongM, ↓reduceIte]
      have hrem_lt_len : rem < longMiniLen B g m := by
        simp only [longMiniLen, hlongM, ↓reduceIte, ← hM_eq, ← hN_eq, ← hS1_eq, ← hS2_eq]
        have : rem < S2 := Nat.mod_lt r1 (by omega)
        omega
      have hrem_len : rem < (longMiniChunk B g m).length := by
        simpa only [longMiniChunk, List.length_map, List.length_range] using hrem_lt_len
      have hlm_len : ∀ m', (longMiniChunk B g m').length = longMiniLen B g m' := by
        intro m'; simp [longMiniChunk]
      have hloc_off : ((List.range m).map fun m' ↦ (longMiniChunk B g m').length).sum =
          ((List.range m).map (longMiniLen B g)).sum := by
        simp only [hlm_len]
      have hgetD_fm : ∀ (f : ℕ → List ℕ) {n i k : ℕ}, i < n → k < (f i).length →
          ((List.range n).flatMap f).getD (((List.range i).map fun j ↦ (f j).length).sum + k) 0 =
            (f i).getD k 0 := by
        intro f n i k hi hk
        rcases getElem_flatMap_range f hi hk with ⟨h1, h2⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, h2,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      have hsm_eq : superLongMiniChunk B g = (List.range L).flatMap (longMiniChunk B g) := by
        dsimp only [superLongMiniChunk]
        simp only [hlongG_f, Bool.false_eq_true, ↓reduceIte, ← hN_eq, ← hL_eq]
      have hin1' : ((List.range m).map (longMiniLen B g)).sum + rem <
          ((List.range L).flatMap (longMiniChunk B g)).length := by
        rw [← hloc_off]
        exact (getElem_flatMap_range (longMiniChunk B g) hm_lt hrem_len).1
      have hsuper_lt : ((List.range m).map (longMiniLen B g)).sum + rem <
          (superLongMiniChunk B g).length := by
        rw [hsm_eq]; exact hin1'
      have hplm : prefixLongMini B g =
          ((List.range g).map fun j ↦ (superLongMiniChunk B j).length).sum := rfl
      change bitSelect1 B (g * S1) +
        ((List.range (numSelectSuper B)).flatMap (superLongMiniChunk B)).getD
          (prefixLongMini B g + ((List.range m).map (longMiniLen B g)).sum + rem) 0 =
        bitSelect1 B k
      rw [Nat.add_assoc (prefixLongMini B g), hplm,
        hgetD_fm (superLongMiniChunk B) hg_lt hsuper_lt,
        hsm_eq, ← hloc_off, hgetD_fm (longMiniChunk B g) hm_lt hrem_len]
      have hchunk_getD : (longMiniChunk B g m).getD rem 0 =
          bitSelect1 B k - bitSelect1 B (g * S1) := by
        dsimp only [longMiniChunk]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hrem_lt_len]
        simp only [Option.map_some, Option.getD_some, ← hN_eq, ← hS1_eq, ← hS2_eq, hk_full]
      rw [hchunk_getD]
      have hle : bitSelect1 B (g * S1) ≤ bitSelect1 B k := bitSelect1_mono (B := B) (by omega) hk
      exact Nat.add_sub_cancel' hle
    · -- Case 2b: Short mini-block (Four-Russians lookup).
      have hlongM_f : isLongMini B g m = false := by cases h : isLongMini B g m <;> simp_all
      simp only [hlongM_f, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
      have hstart_sum : bitSelect1 B (g * S1) + (bitSelect1 B (g * S1 + m * S2) -
          bitSelect1 B (g * S1)) = bitSelect1 B (g * S1 + m * S2) :=
        Nat.add_sub_cancel' hstartG_le_m
      rw [hstart_sum]
      exact binSelect1_lookup_shortMini_aux B hk (Nat.mod_lt r1 (by omega)) hk_full hlongM_f

/-! ### Explicit Space Bound `N + O(N / log log N)` -/

/-- Helper: disjoint spans in `[0, N)` of length `≥ T` have count at most `N / T`. -/
private lemma count_ge_of_sum_le {n T n_bound : ℕ} {f : ℕ → ℕ}
    (hsum : ((List.range n).map f).sum ≤ n_bound) :
    ((List.range n).countP fun i ↦ decide (T ≤ f i)) * T ≤ n_bound := by
  have hle : ∀ l : List ℕ, (l.countP fun i ↦ decide (T ≤ f i)) * T ≤ (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      by_cases h : T ≤ f a
      · simp only [decide_eq_true h, ↓reduceIte]
        have : (as.countP (fun i ↦ decide (T ≤ f i)) + 1) * T =
            as.countP (fun i ↦ decide (T ≤ f i)) * T + T := by ring
        omega
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
  exact (hle (List.range n)).trans hsum

/-- Telescoping bound: sum of `superSpan B g` over `g < numSelectSuper B` is `≤ B.length`. -/
theorem sum_superSpan_le (B : List Bool) :
    ((List.range (numSelectSuper B)).map (superSpan B)).sum ≤ B.length := by
  set M := B.count true with hM_eq
  set S1 := selS1 B.length with hS1_eq
  by_cases hM : M = 0
  · have h0 : numSelectSuper B = 0 := by simp [numSelectSuper, ← hM_eq, hM]
    simp [h0]
  · have hM_pos : 1 ≤ M := by omega
    have hS1_pos : 1 ≤ S1 := (selParams_pos B.length).2.2.2.2.1
    set numS := numSelectSuper B with hnumS_def
    have hnumS_eq : numS = (M - 1) / S1 + 1 := by
      simp [hnumS_def, numSelectSuper, ← hM_eq, ← hS1_eq, hM]
    have hnumS_pos : 1 ≤ numS := by rw [hnumS_eq]; exact Nat.succ_pos _
    have hind : ∀ j, 1 ≤ j → j ≤ numS →
        ((List.range j).map (superSpan B)).sum ≤ bitSelect1 B (min (M - 1) (j * S1 - 1)) := by
      intro j hj1 hjle
      induction j with
      | zero => omega
      | succ j ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add, superSpan,
            Nat.zero_mul, Nat.zero_add, Nat.one_mul, ← hM_eq, ← hS1_eq]
          exact Nat.sub_le _ _
        · have ih' := ih (by omega) (by omega)
          have hjS1_lt : j * S1 < M := by
            have : j ≤ (M - 1) / S1 := by rw [hnumS_eq] at hjle; omega
            have h1 : j * S1 ≤ (M - 1) / S1 * S1 := Nat.mul_le_mul_right S1 this
            have h2 : (M - 1) / S1 * S1 ≤ M - 1 := Nat.div_mul_le_self (M - 1) S1
            omega
          have hprev_le : bitSelect1 B (min (M - 1) (j * S1 - 1)) ≤ bitSelect1 B (j * S1) :=
            bitSelect1_mono (B := B) (by omega) (by omega)
          have hle_next : j * S1 ≤ (j + 1) * S1 - 1 := by
            have : (j + 1) * S1 = j * S1 + S1 := by ring
            omega
          have hcur_le : bitSelect1 B (j * S1) ≤
              bitSelect1 B (min (M - 1) ((j + 1) * S1 - 1)) :=
            bitSelect1_mono (B := B) (by omega) (by omega)
          have hspan_eq : superSpan B j =
              bitSelect1 B (min (M - 1) ((j + 1) * S1 - 1)) - bitSelect1 B (j * S1) := by
            dsimp only [superSpan]
          rw [hspan_eq]
          omega
    have h1 := hind numS hnumS_pos le_rfl
    have hlt : bitSelect1 B (min (M - 1) (numS * S1 - 1)) < B.length :=
      (bitSelect1_spec (B := B) (by omega)).1
    omega

/-- Telescoping bound: sum of active `miniSpan B g m` over all `(g, m)` is `≤ B.length`. -/
theorem sum_miniSpan_le (B : List Bool) :
    let L := selL B.length
    ((List.range (numSelectSuper B * L)).map fun idx ↦
      if idx * selS2 B.length < B.count true then
        miniSpan B (idx / L) (idx % L)
      else 0).sum ≤ B.length := by
  dsimp only
  set N := B.length with hN_eq
  set M := B.count true with hM_eq
  set L := selL N with hL_eq
  set S1 := selS1 N with hS1_eq
  set S2 := selS2 N with hS2_eq
  have ⟨hL_pos, _, _, hS2_pos, hS1_pos, _⟩ := selParams_pos N
  have hidx_eq : ∀ idx, (idx / L) * S1 + (idx % L) * S2 = idx * S2 := by
    intro idx
    have hS1_def : S1 = L * S2 := rfl
    rw [hS1_def, ← Nat.mul_assoc, ← Nat.add_mul]
    congr 1
    linarith [Nat.div_add_mod idx L, Nat.mul_comm L (idx / L)]
  by_cases hM : M = 0
  · have hzero : ∀ idx, (if idx * S2 < M then miniSpan B (idx / L) (idx % L) else 0) = 0 := by
      intro idx; simp [hM]
    simp only [hzero, List.map_const', sum_replicate_nat, mul_zero, Nat.zero_le]
  · have hM_pos : 1 ≤ M := by omega
    have hind : ∀ j,
        ((List.range j).map fun idx ↦
          if idx * S2 < M then miniSpan B (idx / L) (idx % L) else 0).sum ≤
          if j = 0 then 0 else bitSelect1 B (min (M - 1) (j * S2 - 1)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        by_cases hj : j * S2 < M
        · simp only [hj, ↓reduceIte]
          have hms : miniSpan B (j / L) (j % L) =
              bitSelect1 B (min (M - 1) (j * S2 + S2 - 1)) - bitSelect1 B (j * S2) := by
            dsimp only [miniSpan]; rw [← hM_eq, ← hN_eq, ← hS1_eq, ← hS2_eq, hidx_eq]
          rw [hms]
          have hnext : (j + 1) * S2 - 1 = j * S2 + S2 - 1 := by
            have : (j + 1) * S2 = j * S2 + S2 := by ring
            omega
          rw [hnext]
          by_cases hj0 : j = 0
          · subst hj0; simp only [Nat.zero_mul, Nat.zero_add, List.range_zero, List.map_nil,
              List.sum_nil]; exact Nat.sub_le _ _
          · simp only [hj0, ↓reduceIte] at ih
            have hprev_le : bitSelect1 B (min (M - 1) (j * S2 - 1)) ≤ bitSelect1 B (j * S2) :=
              bitSelect1_mono (B := B) (by omega) (by omega)
            have hcur_le : bitSelect1 B (j * S2) ≤
                bitSelect1 B (min (M - 1) (j * S2 + S2 - 1)) :=
              bitSelect1_mono (B := B) (by omega) (by omega)
            omega
        · simp only [hj, ↓reduceIte, Nat.add_zero]
          by_cases hj0 : j = 0
          · subst hj0; omega
          · simp only [hj0, ↓reduceIte] at ih
            have hle : min (M - 1) (j * S2 - 1) ≤ min (M - 1) ((j + 1) * S2 - 1) := by
              have : j * S2 ≤ (j + 1) * S2 := by nlinarith
              omega
            exact ih.trans (bitSelect1_mono (B := B) hle (by omega))
    have h := hind (numSelectSuper B * L)
    by_cases h0 : numSelectSuper B * L = 0
    · rw [h0]; simp
    · simp only [h0, ↓reduceIte] at h
      exact h.trans (bitSelect1_spec (B := B) (by omega)).1.le

/-- Helper: long mini-block count bound `longMiniArr.length * selB N ≤ N * selS2 N`. -/
private lemma longMiniArr_len_mul_le (B : List Bool) :
    (buildBinSelectData B).longMiniArr.length * selB B.length ≤
      B.length * selS2 B.length := by
  set N := B.length with hN_eq
  set L := selL N with hL_eq
  set b := selB N with hb_eq
  set S2 := selS2 N with hS2_eq
  set S1 := selS1 N with hS1_eq
  have ⟨hL_pos, _, hb_pos, hS2_pos, _, _⟩ := selParams_pos N
  let p : ℕ → Bool := fun idx ↦
    decide (b ≤ if idx * S2 < B.count true then miniSpan B (idx / L) (idx % L) else 0)
  have hcnt : ((List.range (numSelectSuper B * L)).countP p) * b ≤ N :=
    count_ge_of_sum_le (T := b)
      (f := fun idx ↦ if idx * S2 < B.count true then miniSpan B (idx / L) (idx % L) else 0)
      (by simpa [hN_eq, hL_eq, hS2_eq] using sum_miniSpan_le B)
  have hidx_eq : ∀ g m, m < L → (g * L + m) / L = g ∧ (g * L + m) % L = m := by
    intro g m hm
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hm,
      Nat.zero_add], by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]⟩
  have hrow : ∀ g, (superLongMiniChunk B g).length ≤
      ((List.range L).countP fun m ↦ p (g * L + m)) * S2 := by
    intro g
    dsimp only [superLongMiniChunk]
    split_ifs
    · simp
    · rw [List.length_flatMap, ← hN_eq, ← hL_eq]
      have hgen : ∀ l : List ℕ, (∀ m ∈ l, m < L) →
          (l.map fun m ↦ (longMiniChunk B g m).length).sum ≤
            (l.countP fun m ↦ p (g * L + m)) * S2 := by
        intro l hl
        induction l with
        | nil => simp
        | cons m ms ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          have hm : m < L := hl m (by simp)
          have ih' := ih fun x hx ↦ hl x (by simp [hx])
          obtain ⟨hd, hmo⟩ := hidx_eq g m hm
          have hprod : (g * L + m) * S2 = g * S1 + m * S2 := by
            have : S1 = L * S2 := rfl; rw [this]; ring
          have hp_eq : p (g * L + m) = isLongMini B g m := by
            dsimp only [p, isLongMini]
            rw [hd, hmo, hprod, ← hN_eq, ← hS1_eq, ← hS2_eq, ← hb_eq]
            by_cases h1 : g * S1 + m * S2 < B.count true
            · simp [h1]
            · simp only [h1, false_and, ↓reduceIte, decide_false]
              exact decide_eq_false (by omega)
          rw [hp_eq]
          have hclen : (longMiniChunk B g m).length = longMiniLen B g m := by
            simp [longMiniChunk]
          rw [hclen]
          dsimp only [longMiniLen]
          rw [← hN_eq, ← hS1_eq, ← hS2_eq]
          cases isLongMini B g m
          · simp; omega
          · simp only [↓reduceIte]
            have hmin : min (B.count true - (g * S1 + m * S2)) S2 ≤ S2 := Nat.min_le_right _ _
            have hmul : (ms.countP (fun m ↦ p (g * L + m)) + 1) * S2 =
                ms.countP (fun m ↦ p (g * L + m)) * S2 + S2 := by ring
            omega
      exact hgen (List.range L) fun m hm ↦ List.mem_range.mp hm
  have hcount_split : ∀ k : ℕ,
      ((List.range k).map fun g ↦ (List.range L).countP fun m ↦ p (g * L + m)).sum =
      (List.range (k * L)).countP p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih, Nat.succ_mul, List.range_add, List.countP_append,
        List.countP_map]
      rfl
  have hsum_row : ∀ k : ℕ,
      ((List.range k).map fun g ↦ (superLongMiniChunk B g).length).sum ≤
      (((List.range k).map fun g ↦ (List.range L).countP fun m ↦ p (g * L + m)).sum) * S2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, Nat.add_mul]
      exact Nat.add_le_add ih (hrow k)
  have hlen : (buildBinSelectData B).longMiniArr.length ≤
      ((List.range (numSelectSuper B * L)).countP p) * S2 := by
    dsimp only [buildBinSelectData]
    rw [List.length_flatMap]
    exact (hsum_row (numSelectSuper B)).trans (by rw [hcount_split])
  calc (buildBinSelectData B).longMiniArr.length * b
      ≤ ((List.range (numSelectSuper B * L)).countP p) * S2 * b := Nat.mul_le_mul_right b hlen
    _ = ((List.range (numSelectSuper B * L)).countP p) * b * S2 := by ring
    _ ≤ N * S2 := Nat.mul_le_mul_right S2 hcnt

/-- Explicit bit-length bound for `buildBinSelectData B` valid for all `N ≥ 256`:
`bits.length ≤ N + 36 * N / L₂ + 24 * N * L₂³ / L + √N * (L + 2)² + 30 * L * L₂ + 32`,
which is `N + O(N / log log N) = N + o(N)`. -/
theorem binSelectBits_le (B : List Bool) (hN : 256 ≤ B.length) :
    let N := B.length
    let L := Nat.log 2 N
    let L2 := Nat.log 2 L
    (buildBinSelectData B).bits.length ≤
      N + 36 * N / L2 + 24 * N * L2 ^ 3 / L + Nat.sqrt N * (L + 2) ^ 2 + 30 * L * L2 + 32 := by
  dsimp only
  set N := B.length with hN_eq
  set L := Nat.log 2 N with hL_eq
  set L2 := Nat.log 2 L with hL2_eq
  have hL8 : 8 ≤ L := by
    have h1 : Nat.log 2 256 ≤ Nat.log 2 N := Nat.log_mono_right hN
    have h2 : Nat.log 2 256 = 8 := by decide
    omega
  have hL2_3 : 3 ≤ L2 := by
    have h1 : Nat.log 2 8 ≤ Nat.log 2 L := Nat.log_mono_right hL8
    have h2 : Nat.log 2 8 = 3 := by decide
    omega
  have hselL : selL N = L := by dsimp [selL]; omega
  have hselL2 : selL2 N = L2 := by dsimp [selL2]; rw [hselL]; omega
  have hselB : selB N = L / 2 := by dsimp [selB]; omega
  set b := L / 2 with hb_eq
  set S2 := L2 * L2 with hS2_eq
  set S1 := L * S2 with hS1_eq
  set T1 := L * L2 * S1 with hT1_eq
  have hselS2 : selS2 N = S2 := by dsimp [selS2]; rw [hselL2]
  have hselS1 : selS1 N = S1 := by dsimp [selS1]; rw [hselL, hselS2]
  have hselT1 : selT1 N = T1 := by dsimp [selT1]; rw [hselL, hselL2, hselS1]
  have hM_le_N : B.count true ≤ N := List.count_le_length
  have hnumS_le : numSelectSuper B ≤ N / S1 + 1 := by
    dsimp only [numSelectSuper]
    rw [← hN_eq, hselS1]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  -- Bit-width upper bounds.
  have hwN_eq : bitWidth N = L + 1 := bitWidth_eq N
  have hL2_le_L : L2 ≤ L := Nat.log_le_self 2 L
  have hwMini_le : bitWidth T1 ≤ 6 * L2 := by
    rw [bitWidth_eq]
    have hL_lt : L < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by omega) L
    have hL2_lt : L2 < 2 ^ L2 := Nat.lt_two_pow_self
    have hT1_lt : T1 < 2 ^ (5 * L2 + 2) := by
      have h1 : T1 = L * L * (L2 * L2 * L2) := by rw [hT1_eq, hS1_eq, hS2_eq]; ring
      rw [h1]
      have hLL : L * L < 2 ^ (2 * L2 + 2) := by
        have := Nat.mul_lt_mul'' hL_lt hL_lt
        rw [← pow_add] at this
        have h2 : L2 + 1 + (L2 + 1) = 2 * L2 + 2 := by omega
        rwa [h2] at this
      have h3L : L2 * L2 * L2 < 2 ^ (3 * L2) := by
        have h2 := Nat.mul_lt_mul'' hL2_lt hL2_lt
        have h3 := Nat.mul_lt_mul'' h2 hL2_lt
        rw [← pow_add, ← pow_add] at h3
        have : L2 + L2 + L2 = 3 * L2 := by omega
        rwa [this] at h3
      have hmul := Nat.mul_lt_mul'' hLL h3L
      rw [← pow_add] at hmul
      have : 2 * L2 + 2 + 3 * L2 = 5 * L2 + 2 := by omega
      rwa [this] at hmul
    have hT1_ne : T1 ≠ 0 := by rw [hT1_eq, hS1_eq, hS2_eq]; positivity
    have hlog := Nat.log_lt_of_lt_pow hT1_ne hT1_lt
    omega
  -- 1. `rawPadded`
  have h1_raw : (buildBinSelectData B).rawPadded.length ≤ N + L := by
    simp only [buildBinSelectData, List.length_append, List.length_replicate, ← hN_eq, hselB]
    omega
  -- 2. `superDir`: `≤ 4 * N / L2 + 4 * L + 4`
  have h2_superDir : (encodeArray (bitWidth N) (buildBinSelectData B).superDir).length ≤
      4 * N / L2 + 4 * L + 4 := by
    rw [length_encodeArray]
    have hlen : (buildBinSelectData B).superDir.length = 4 * numSelectSuper B := by
      dsimp only [buildBinSelectData]
      rw [List.length_flatMap]
      have h4 : ∀ g, (if isLongSuper B g = true then [bitSelect1 B (g * selS1 N), 1,
          prefixLongSuper B g, 0] else [bitSelect1 B (g * selS1 N), 0, prefixShortCount B g,
          prefixLongMini B g]).length = 4 := by intro g; split_ifs <;> rfl
      simp only [← hN_eq, h4, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
    rw [hlen, hwN_eq]
    have hmul : 4 * (N / S1) * (L + 1) ≤ 4 * N / L2 := by
      have h1 : N / S1 * S1 ≤ N := Nat.div_mul_le_self N S1
      have h2 : (L + 1) * L2 ≤ S1 := by
        have ha : L + 1 ≤ 2 * L := by omega
        have hb : 2 * L2 ≤ L2 * L2 := by nlinarith
        calc (L + 1) * L2 ≤ (2 * L) * L2 := Nat.mul_le_mul_right L2 ha
          _ = L * (2 * L2) := by ring
          _ ≤ L * (L2 * L2) := Nat.mul_le_mul_left L hb
      have h3 : 4 * (N / S1) * (L + 1) * L2 ≤ 4 * N := by
        calc 4 * (N / S1) * (L + 1) * L2 = 4 * (N / S1) * ((L + 1) * L2) := by ring
          _ ≤ 4 * (N / S1) * S1 := Nat.mul_le_mul_left _ h2
          _ = 4 * (N / S1 * S1) := by ring
          _ ≤ 4 * N := Nat.mul_le_mul_left 4 h1
      exact (Nat.le_div_iff_mul_le (by omega : 0 < L2)).mpr h3
    have hstep : 4 * numSelectSuper B * (L + 1) ≤ 4 * (N / S1) * (L + 1) + 4 * (L + 1) := by
      calc 4 * numSelectSuper B * (L + 1) ≤ 4 * (N / S1 + 1) * (L + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hnumS_le)
        _ = 4 * (N / S1) * (L + 1) + 4 * (L + 1) := by ring
    omega
  -- 3. `longSuperArr`: `≤ 2 * N / L2`
  have h3_longSuper : (encodeArray (bitWidth N) (buildBinSelectData B).longSuperArr).length ≤
      2 * N / L2 := by
    rw [length_encodeArray, hwN_eq]
    have hlen : (buildBinSelectData B).longSuperArr.length ≤
        ((List.range (numSelectSuper B)).countP (isLongSuper B)) * S1 := by
      dsimp only [buildBinSelectData]
      rw [List.length_flatMap]
      have hgen : ∀ l : List ℕ, (l.map fun g ↦ (longSuperChunk B g).length).sum ≤
          l.countP (isLongSuper B) * S1 := by
        intro l
        induction l with
        | nil => simp
        | cons g gs ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          have hcl : (longSuperChunk B g).length = longSuperLen B g := by simp [longSuperChunk]
          rw [hcl]
          dsimp only [longSuperLen]
          rw [← hN_eq, hselS1]
          cases isLongSuper B g
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]; exact ih
          · simp only [↓reduceIte]
            have hmin : min (B.count true - g * S1) S1 ≤ S1 := Nat.min_le_right _ _
            have hmul : (gs.countP (isLongSuper B) + 1) * S1 =
                gs.countP (isLongSuper B) * S1 + S1 := by ring
            omega
      exact hgen _
    have hcnt := count_ge_of_sum_le (T := T1) (f := superSpan B) (sum_superSpan_le B)
    have hcnt_eq : (List.range (numSelectSuper B)).countP (isLongSuper B) =
        (List.range (numSelectSuper B)).countP (fun i ↦ decide (T1 ≤ superSpan B i)) := by
      congr 1; funext i; dsimp only [isLongSuper]; rw [← hN_eq, hselT1]
    rw [← hcnt_eq] at hcnt
    have hdiv : ((List.range (numSelectSuper B)).countP (isLongSuper B)) * S1 * (L + 1) * L2 ≤
        2 * N := by
      have h1 : L + 1 ≤ 2 * L := by omega
      calc ((List.range (numSelectSuper B)).countP (isLongSuper B)) * S1 * (L + 1) * L2
          ≤ ((List.range (numSelectSuper B)).countP (isLongSuper B)) * S1 * (2 * L) * L2 :=
            Nat.mul_le_mul_right L2 (Nat.mul_le_mul_left _ h1)
        _ = 2 * (((List.range (numSelectSuper B)).countP (isLongSuper B)) * T1) := by
            rw [hT1_eq]; ring
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 hcnt
    have hle2 : (buildBinSelectData B).longSuperArr.length * (L + 1) * L2 ≤ 2 * N :=
      (Nat.mul_le_mul_right L2 (Nat.mul_le_mul_right (L + 1) hlen)).trans hdiv
    exact (Nat.le_div_iff_mul_le (by omega : 0 < L2)).mpr hle2
  -- 4. `miniDir`: `≤ 24 * N / L2 + 18 * L * L2`
  have h4_miniDir : (encodeArray (bitWidth (selT1 N)) (buildBinSelectData B).miniDir).length ≤
      24 * N / L2 + 18 * L * L2 := by
    rw [length_encodeArray, hselT1]
    have hlen : (buildBinSelectData B).miniDir.length ≤ 3 * L * numSelectSuper B := by
      dsimp only [buildBinSelectData]
      rw [List.length_flatMap]
      have hbd : ∀ g, (superMiniDirChunk B g).length ≤ 3 * L := by
        intro g
        dsimp only [superMiniDirChunk]
        split_ifs
        · simp
        · rw [List.length_flatMap, ← hN_eq, hselL]
          simp only [List.length_cons, List.length_nil, List.map_const', sum_replicate_nat,
            List.length_range, Nat.mul_comm]
          omega
      have hgen : ∀ l : List ℕ, (l.map fun g ↦ (superMiniDirChunk B g).length).sum ≤
          3 * L * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons g gs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := hbd g
          have : 3 * L * (gs.length + 1) = 3 * L * gs.length + 3 * L := by ring
          omega
      simpa using hgen (List.range (numSelectSuper B))
    have hmul1 : 3 * L * (N / S1) * bitWidth T1 ≤ 24 * N / L2 := by
      have h1 : N / S1 * S1 ≤ N := Nat.div_mul_le_self N S1
      have h2 : 3 * L * (N / S1) * bitWidth T1 * L2 ≤ 24 * N := by
        calc 3 * L * (N / S1) * bitWidth T1 * L2
            ≤ 3 * L * (N / S1) * (6 * L2) * L2 :=
              Nat.mul_le_mul_right L2 (Nat.mul_le_mul_left _ hwMini_le)
          _ = 18 * (N / S1 * S1) := by rw [hS1_eq, hS2_eq]; ring
          _ ≤ 18 * N := Nat.mul_le_mul_left 18 h1
          _ ≤ 24 * N := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < L2)).mpr h2
    have h2 : 3 * L * numSelectSuper B * bitWidth T1 ≤
        3 * L * (N / S1) * bitWidth T1 + 3 * L * bitWidth T1 := by
      calc 3 * L * numSelectSuper B * bitWidth T1
          ≤ 3 * L * (N / S1 + 1) * bitWidth T1 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnumS_le)
        _ = 3 * L * (N / S1) * bitWidth T1 + 3 * L * bitWidth T1 := by ring
    have h3 : 3 * L * bitWidth T1 ≤ 18 * L * L2 := by
      calc 3 * L * bitWidth T1 ≤ 3 * L * (6 * L2) := Nat.mul_le_mul_left _ hwMini_le
        _ = 18 * L * L2 := by ring
    have h4 : (buildBinSelectData B).miniDir.length * bitWidth T1 ≤
        3 * L * numSelectSuper B * bitWidth T1 := Nat.mul_le_mul_right _ hlen
    omega
  -- 5. `longMiniArr`: `≤ 24 * N * L2 ^ 3 / L`
  have h5_longMini :
      (encodeArray (bitWidth (selT1 N)) (buildBinSelectData B).longMiniArr).length ≤
      24 * N * L2 ^ 3 / L := by
    rw [length_encodeArray, hselT1]
    have hlm := longMiniArr_len_mul_le B
    rw [← hN_eq, hselB, hselS2] at hlm
    have hb_ge : L ≤ 3 * b := by omega
    have hmul : (buildBinSelectData B).longMiniArr.length * bitWidth T1 * L ≤
        24 * N * L2 ^ 3 := by
      have h1 : (buildBinSelectData B).longMiniArr.length * L ≤ 3 * (N * S2) := by
        calc (buildBinSelectData B).longMiniArr.length * L
            ≤ (buildBinSelectData B).longMiniArr.length * (3 * b) := Nat.mul_le_mul_left _ hb_ge
          _ = 3 * ((buildBinSelectData B).longMiniArr.length * b) := by ring
          _ ≤ 3 * (N * S2) := Nat.mul_le_mul_left 3 hlm
      calc (buildBinSelectData B).longMiniArr.length * bitWidth T1 * L
          = ((buildBinSelectData B).longMiniArr.length * L) * bitWidth T1 := by ring
        _ ≤ (3 * (N * S2)) * (6 * L2) := Nat.mul_le_mul h1 hwMini_le
        _ = 18 * N * L2 ^ 3 := by rw [hS2_eq]; ring
        _ ≤ 24 * N * L2 ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hmul
  -- 6. `frSelect`: `≤ √N * (L + 2) ^ 2`
  have h6_fr : (encodeArray (bitWidth (selB N)) (buildBinSelectData B).frSelect).length ≤
      Nat.sqrt N * (L + 2) ^ 2 := by
    rw [length_encodeArray, hselB]
    have hlen : (buildBinSelectData B).frSelect.length = 2 ^ b * b := by
      simp [buildBinSelectData, ← hN_eq, hselB]
    rw [hlen]
    have h2b_le_sqrt : 2 ^ b ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      calc 2 ^ b * 2 ^ b = 2 ^ (b + b) := (pow_add 2 b b).symm
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hwb_le : bitWidth b ≤ L + 2 := by
      rw [bitWidth_eq]; have := Nat.log_le_self 2 b; omega
    have hb_le : b ≤ L + 2 := by omega
    calc 2 ^ b * b * bitWidth b ≤ Nat.sqrt N * (L + 2) * (L + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2b_le_sqrt hb_le) hwb_le
      _ = Nat.sqrt N * (L + 2) ^ 2 := by ring
  -- Combine all 6 bounds.
  have hbits_len : (buildBinSelectData B).bits.length =
      (buildBinSelectData B).rawPadded.length +
      (encodeArray (bitWidth N) (buildBinSelectData B).superDir).length +
      (encodeArray (bitWidth N) (buildBinSelectData B).longSuperArr).length +
      (encodeArray (bitWidth (selT1 N)) (buildBinSelectData B).miniDir).length +
      (encodeArray (bitWidth (selT1 N)) (buildBinSelectData B).longMiniArr).length +
      (encodeArray (bitWidth (selB N)) (buildBinSelectData B).frSelect).length := by
    dsimp only [buildBinSelectData]
    simp [List.length_append, Nat.add_assoc, ← hN_eq]
  have hsum_div : 4 * N / L2 + 2 * N / L2 + 24 * N / L2 ≤ 36 * N / L2 := by
    have h1 := Nat.div_mul_le_self (4 * N) L2
    have h2 := Nat.div_mul_le_self (2 * N) L2
    have h3 := Nat.div_mul_le_self (24 * N) L2
    have htot : (4 * N / L2 + 2 * N / L2 + 24 * N / L2) * L2 ≤ 36 * N := by
      have hexp : (4 * N / L2 + 2 * N / L2 + 24 * N / L2) * L2 =
          4 * N / L2 * L2 + 2 * N / L2 * L2 + 24 * N / L2 * L2 := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < L2)).mpr htot
  have hL_le : L + 4 * L + 4 + 18 * L * L2 ≤ 30 * L * L2 + 32 := by
    have h5 : 5 * L ≤ 12 * L * L2 := by
      have h1 : 5 * L ≤ 5 * L * L2 := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : 5 * L * L2 ≤ 12 * L * L2 :=
        Nat.mul_le_mul_right L2 (Nat.mul_le_mul_right L (by omega))
      exact h1.trans h2
    have h30 : 18 * L * L2 + 12 * L * L2 = 30 * L * L2 := by ring
    omega
  rw [hbits_len]
  omega


/-- Helper: every entry of `superDir` fits in `bitWidth B.length` bits (`< 2 ^ bitWidth N`). -/
theorem superDir_entry_lt {B : List Bool} {idx : ℕ}
    (hidx : idx < (buildBinSelectData B).superDir.length) :
    (buildBinSelectData B).superDir[idx]'hidx < 2 ^ bitWidth B.length := by
  apply lt_two_pow_bitWidth
  dsimp only [buildBinSelectData] at hidx ⊢
  have hmem := List.getElem_mem hidx
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨g, hg, hmem_g⟩
  have hg_lt : g < numSelectSuper B := List.mem_range.mp hg
  have hM_le : B.count true ≤ B.length := List.count_le_length
  have hS1_pos : 1 ≤ selS1 B.length := (selParams_pos B.length).2.2.2.2.1
  have hgS1_lt : g * selS1 B.length < B.count true := by
    dsimp only [numSelectSuper] at hg_lt
    split_ifs at hg_lt with hM0
    · omega
    · have : g ≤ (B.count true - 1) / selS1 B.length := by omega
      have h1 : g * selS1 B.length ≤ (B.count true - 1) / selS1 B.length * selS1 B.length :=
        Nat.mul_le_mul_right _ this
      have h2 := Nat.div_mul_le_self (B.count true - 1) (selS1 B.length)
      omega
  have hstart_le : bitSelect1 B (g * selS1 B.length) ≤ B.length :=
    (bitSelect1_spec hgS1_lt).1.le
  have hprefLS_le : prefixLongSuper B g ≤ B.length := by
    dsimp only [prefixLongSuper]
    have hgen : ∀ k, k * selS1 B.length ≤ B.count true →
        ((List.range k).map (longSuperLen B)).sum ≤ k * selS1 B.length := by
      intro k _
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Nat.succ_mul]
        have h1 : longSuperLen B k ≤ selS1 B.length := by
          dsimp only [longSuperLen]; split_ifs
          · exact Nat.min_le_right _ _
          · exact Nat.zero_le _
        have := ih (by nlinarith)
        omega
    exact (hgen g (by omega)).trans (by omega)
  have hprefSC_le : prefixShortCount B g ≤ B.length := by
    dsimp only [prefixShortCount]
    have h1 := List.countP_le_length (p := fun g' ↦ !isLongSuper B g') (l := List.range g)
    rw [List.length_range] at h1
    have h2 : g ≤ g * selS1 B.length := Nat.le_mul_of_pos_right g hS1_pos; omega
  have hmap_le : ∀ {c : ℕ} (f : ℕ → ℕ), (∀ x, f x ≤ c) →
      ∀ l : List ℕ, (l.map f).sum ≤ l.length * c := by
    intro c f hf l; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := hf a; omega
  have hprefLM_le : prefixLongMini B g ≤ B.length := by
    dsimp only [prefixLongMini]
    have hchunk_le : ∀ g', (superLongMiniChunk B g').length ≤ selS1 B.length := fun g' ↦ by
      dsimp only [superLongMiniChunk]; split_ifs
      · simp
      · rw [List.length_flatMap]
        have h1 := hmap_le (fun m ↦ (longMiniChunk B g' m).length) (fun m ↦ by
          rw [longMiniChunk_length]; dsimp only [longMiniLen]; split_ifs
          · exact Nat.min_le_right _ _
          · exact Nat.zero_le _) (List.range (selL B.length))
        simpa [List.length_range, selS1] using h1
    have h2 := hmap_le (fun g' ↦ (superLongMiniChunk B g').length) hchunk_le (List.range g)
    rw [List.length_range] at h2; exact h2.trans (by omega)
  split_ifs at hmem_g <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_g
    rcases hmem_g with h | h | h | h <;> rw [h] <;> omega

private lemma flatMap_range_entry_lt_two_pow {M m idx : ℕ} {f : ℕ → List ℕ}
    (hidx : idx < ((List.range m).flatMap f).length) (h : ∀ g < m, ∀ x ∈ f g, x ≤ M) :
    ((List.range m).flatMap f)[idx]'hidx < 2 ^ bitWidth M := by
  apply lt_two_pow_bitWidth
  obtain ⟨g, hg, hmem⟩ := List.mem_flatMap.mp (List.getElem_mem hidx)
  exact h g (List.mem_range.mp hg) _ hmem

/-- Helper: every entry of `longSuperArr` is `< 2 ^ bitWidth B.length`. -/
theorem longSuperArr_entry_lt {B : List Bool} {idx : ℕ}
    (hidx : idx < (buildBinSelectData B).longSuperArr.length) :
    (buildBinSelectData B).longSuperArr[idx]'hidx < 2 ^ bitWidth B.length := by
  dsimp only [buildBinSelectData] at hidx ⊢
  refine flatMap_range_entry_lt_two_pow hidx fun g _ x hmem_g ↦ ?_
  simp only [longSuperChunk, List.mem_map, List.mem_range] at hmem_g
  rcases hmem_g with ⟨r, hr, rfl⟩
  dsimp only [longSuperLen] at hr
  split_ifs at hr with hlg
  · exact (bitSelect1_spec (by omega : g * selS1 B.length + r < B.count true)).1.le
  · omega

private lemma short_super_rel_le {B : List Bool} {g m r : ℕ} (hlg : ¬ isLongSuper B g = true)
    (hm_lt : m < selL B.length) (hr : r < selS2 B.length)
    (hk : g * selS1 B.length + m * selS2 B.length + r < B.count true) :
    bitSelect1 B (g * selS1 B.length + m * selS2 B.length + r) -
      bitSelect1 B (g * selS1 B.length) ≤ selT1 B.length := by
  have hspan : superSpan B g < selT1 B.length := by
    dsimp only [isLongSuper] at hlg; simp only [decide_eq_true_eq, not_le] at hlg; exact hlg
  have h1 : (m + 1) * selS2 B.length ≤ selS1 B.length :=
    Nat.mul_le_mul_right _ hm_lt
  have h2 : (m + 1) * selS2 B.length = m * selS2 B.length + selS2 B.length := by ring
  have h3 : (g + 1) * selS1 B.length = g * selS1 B.length + selS1 B.length := by ring
  have hle_end : g * selS1 B.length + m * selS2 B.length + r ≤
      min (B.count true - 1) ((g + 1) * selS1 B.length - 1) := by omega
  have hm := bitSelect1_mono (B := B) hle_end (by omega)
  dsimp only [superSpan] at hspan; omega

/-- Helper: every entry of `miniDir` is `< 2 ^ bitWidth (selT1 B.length)`. -/
theorem miniDir_entry_lt {B : List Bool} {idx : ℕ}
    (hidx : idx < (buildBinSelectData B).miniDir.length) :
    (buildBinSelectData B).miniDir[idx]'hidx < 2 ^ bitWidth (selT1 B.length) := by
  dsimp only [buildBinSelectData] at hidx ⊢
  refine flatMap_range_entry_lt_two_pow hidx fun g _ x hmem_g ↦ ?_
  dsimp only [superMiniDirChunk] at hmem_g
  split_ifs at hmem_g with hlg
  · simp at hmem_g
  · rcases List.mem_flatMap.mp hmem_g with ⟨m, hm, hmem_m⟩
    have hm_lt : m < selL B.length := List.mem_range.mp hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_m
    rcases hmem_m with rfl | rfl | rfl
    · split_ifs with hk0
      · simpa using short_super_rel_le hlg hm_lt (selParams_pos B.length).2.2.2.1 (by omega)
      · exact Nat.zero_le _
    · have hT1 := (selParams_pos B.length).2.2.2.2.2; split_ifs <;> omega
    · have hgen : ∀ l : List ℕ, (l.map (longMiniLen B g)).sum ≤ l.length * selS2 B.length := by
        intro l; induction l with
        | nil => simp
        | cons y ys ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, longMiniLen]
          split_ifs <;> have := Nat.min_le_right (B.count true -
            (g * selS1 B.length + y * selS2 B.length)) (selS2 B.length) <;> omega
      have h1 := hgen (List.range m); rw [List.length_range] at h1
      exact (h1.trans (Nat.mul_le_mul_right _ hm_lt.le)).trans (selS1_le_selT1 B.length)

/-- Helper: every entry of `longMiniArr` is `< 2 ^ bitWidth (selT1 B.length)`. -/
theorem longMiniArr_entry_lt {B : List Bool} {idx : ℕ}
    (hidx : idx < (buildBinSelectData B).longMiniArr.length) :
    (buildBinSelectData B).longMiniArr[idx]'hidx < 2 ^ bitWidth (selT1 B.length) := by
  dsimp only [buildBinSelectData] at hidx ⊢
  refine flatMap_range_entry_lt_two_pow hidx fun g _ x hmem_g ↦ ?_
  dsimp only [superLongMiniChunk] at hmem_g
  split_ifs at hmem_g with hlg
  · simp at hmem_g
  · rcases List.mem_flatMap.mp hmem_g with ⟨m, hm, hmem_m⟩
    simp only [longMiniChunk, List.mem_map, List.mem_range] at hmem_m
    rcases hmem_m with ⟨r, hr, rfl⟩
    dsimp only [longMiniLen] at hr; split_ifs at hr with hlm
    · exact short_super_rel_le hlg (List.mem_range.mp hm) (by omega) (by omega)
    · omega

/-- Helper: every entry of `frSelect` is `< 2 ^ bitWidth (selB B.length)`. -/
theorem frSelect_entry_lt {B : List Bool} {idx : ℕ}
    (hidx : idx < (buildBinSelectData B).frSelect.length) :
    (buildBinSelectData B).frSelect[idx]'hidx < 2 ^ bitWidth (selB B.length) := by
  apply lt_two_pow_bitWidth
  dsimp only [buildBinSelectData] at hidx ⊢
  simp only [List.getElem_map, List.getElem_range]
  split_ifs with h
  · exact h.le
  · exact Nat.zero_le _

/-- Complement binary `select0`: 0-based position of the `k`-th `false` bit in `B`
(`bitSelect1 (B.map (!·)) k`, supported in `O(1)` time via `BinSelectAt` on `B.map (!·)`). -/
@[expose] def bitSelect0 (B : List Bool) (k : ℕ) : ℕ :=
  bitSelect1 (B.map (!·)) k

/-- `bitSelect0 B k` finds the `k`-th `false` bit with `bitRank0 B (bitSelect0 B k) = k`. -/
theorem bitSelect0_spec {B : List Bool} {k : ℕ} (hk : k < B.count false) :
    bitSelect0 B k < B.length ∧
      B.getD (bitSelect0 B k) true = false ∧
      bitRank0 B (bitSelect0 B k) = k := by
  have hcnt : ∀ l : List Bool, (l.map (!·)).count true = l.count false := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih => cases b <;> simp [ih]
  have hs := bitSelect1_spec (B := B.map (!·)) (k := k) (by rw [hcnt]; exact hk)
  have hlt : bitSelect0 B k < B.length := by simpa [bitSelect0] using hs.1
  refine ⟨hlt, ?_, ?_⟩
  · have h2 := hs.2.1
    rw [List.getD_eq_getElem?_getD] at h2 ⊢
    simp only [bitSelect0] at hlt ⊢
    simp only [List.length_map, hlt, List.getElem?_eq_getElem, Option.getD_some,
      List.getElem_map] at h2 ⊢
    cases h : B[bitSelect1 (B.map (!·)) k]'hlt <;> simp [h] at h2 ⊢
  · have hr := hs.2.2
    rw [bitRank1_eq, ← List.map_take, hcnt] at hr
    have hsum : ∀ l : List Bool, l.count false + l.count true = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons b bs ih => cases b <;> simp <;> omega
    have hadd := bitRank0_add_bitRank1 B hlt.le
    rw [bitRank1_eq] at hadd
    have htot := hsum (B.take (bitSelect0 B k))
    have hlen : (B.take (bitSelect0 B k)).length = bitSelect0 B k := List.length_take_of_le hlt.le
    dsimp only [bitSelect0] at hadd htot hlen ⊢
    omega

end Papers.arxiv_2311_02427
