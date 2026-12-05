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

public import Papers.arxiv_2311_02427.BinarySelectData
import Mathlib.Tactic.Ring

/-!
# Small-Alphabet Rank / Select / Access Data Structures (Lemma 8, Regime 1)

This module formalizes the pure data layout, lookup correctness, and bit-space bounds for
**Regime 1** (`2 ≤ A`, `A ^ 8 ≤ Nat.log 2 N`) of Lemma 8 (`lem:rankselect`, Golynski–Munro–Rao
2006): base-`A` block packing of length `b = max 1 (L / (4 * bitWidth A))`, shared Four-Russians
tables (`frAccess`, `frRank`, `frSelect`), two-level superblock/block rank directories, and a
shared-raw-block Clark two-level select directory across all symbols `c < A`.
-/

namespace Papers.arxiv_2311_02427

public section

/-! ### String Rank and Select Definitions -/

/-- Number of occurrences of symbol `c` in the prefix `S[0 .. i - 1]`. -/
@[expose] def strRank (S : List ℕ) (c i : ℕ) : ℕ :=
  (S.take i).count c

/-- `0`-indexed position of the `k`-th occurrence of symbol `c` in `S` (returns `S.length` if
fewer than `k + 1` occurrences exist). -/
@[expose] def strSelect (S : List ℕ) (c k : ℕ) : ℕ :=
  bitSelect1 (S.map (· == c)) k

/-- Indicator bitvector of symbol `c` in `S`. -/
@[expose] def symBits (S : List ℕ) (c : ℕ) : List Bool :=
  S.map (· == c)

theorem symBits_length (S : List ℕ) (c : ℕ) : (symBits S c).length = S.length := by
  simp [symBits]

theorem symBits_count_true (S : List ℕ) (c : ℕ) :
    (symBits S c).count true = S.count c := by
  induction S with
  | nil => simp [symBits]
  | cons a as ih =>
    simp only [symBits, List.map_cons, List.count_cons]
    by_cases h : a = c
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact congrArg (· + 1) ih
    · have hne : (a == c) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih

theorem strRank_eq_bitRank1 (S : List ℕ) (c i : ℕ) :
    strRank S c i = bitRank1 (symBits S c) i := by
  rw [bitRank1_eq, strRank, symBits, ← List.map_take]
  exact (symBits_count_true (S.take i) c).symm

theorem strRank_le_length (S : List ℕ) (c i : ℕ) : strRank S c i ≤ i :=
  List.count_le_length.trans (List.length_take_le i S)

theorem strRank_le_count (S : List ℕ) (c i : ℕ) : strRank S c i ≤ S.count c := by
  dsimp only [strRank]
  conv_rhs => rw [← List.take_append_drop i S, List.count_append]
  omega

theorem strRank_mono (S : List ℕ) (c : ℕ) {i j : ℕ} (hij : i ≤ j) :
    strRank S c i ≤ strRank S c j := by
  rw [strRank_eq_bitRank1, strRank_eq_bitRank1]
  exact bitRank1_mono (symBits S c) hij

theorem strSelect_lt {S : List ℕ} {c k : ℕ} (hk : k < S.count c) :
    strSelect S c k < S.length := by
  have hk' : k < (symBits S c).count true := by rwa [symBits_count_true]
  have h := (bitSelect1_spec hk').1
  rwa [symBits_length] at h

theorem strSelect_getElem {S : List ℕ} {c k : ℕ} (hk : k < S.count c) :
    S[strSelect S c k]'(strSelect_lt hk) = c := by
  have hk' : k < (symBits S c).count true := by rwa [symBits_count_true]
  have hspec := bitSelect1_spec hk'
  have hget : (symBits S c).getD (bitSelect1 (symBits S c) k) false =
      (S[strSelect S c k]'(strSelect_lt hk) == c) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hspec.1]
    simp [symBits, strSelect]
  rw [hget] at hspec
  exact beq_iff_eq.mp hspec.2.1

theorem strRank_strSelect {S : List ℕ} {c k : ℕ} (hk : k < S.count c) :
    strRank S c (strSelect S c k) = k := by
  have hk' : k < (symBits S c).count true := by rwa [symBits_count_true]
  rw [strRank_eq_bitRank1]
  exact (bitSelect1_spec hk').2.2

theorem strSelect_strictMono {S : List ℕ} {c k₁ k₂ : ℕ} (h12 : k₁ < k₂)
    (hk₂ : k₂ < S.count c) : strSelect S c k₁ < strSelect S c k₂ := by
  have hk₂' : k₂ < (symBits S c).count true := by rwa [symBits_count_true]
  exact bitSelect1_strictMono h12 hk₂'

theorem strSelect_mono {S : List ℕ} {c k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂)
    (hk₂ : k₂ < S.count c) : strSelect S c k₁ ≤ strSelect S c k₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (strSelect_strictMono hlt hk₂)

theorem strRank_add_take_drop (S : List ℕ) (c i j : ℕ) :
    strRank S c (i + j) = strRank S c i + ((S.drop i).take j).count c := by
  simp only [strRank, List.take_add, List.count_append]

theorem strSelect_eq_of_rank_and_get {S : List ℕ} {c k p : ℕ} (hp : p < S.length)
    (hget : S[p]'hp = c) (hrk : strRank S c p = k) : strSelect S c k = p := by
  change bitSelect1 (symBits S c) k = p
  apply bitSelect1_eq_of_rank (by rw [symBits_length]; exact hp)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [symBits_length]; exact hp)]
    simp [symBits, hget]
  · rw [← strRank_eq_bitRank1]; exact hrk

theorem sum_count_lt {A : ℕ} {S : List ℕ} (hS : ∀ x ∈ S, x < A) :
    ((List.range A).map fun c ↦ S.count c).sum = S.length := by
  induction S with
  | nil => simp
  | cons a as ih =>
    have ha : a < A := hS a (by simp)
    have has : ∀ x ∈ as, x < A := fun x hx ↦ hS x (by simp [hx])
    have hstep : ∀ l : List ℕ, (l.map fun c ↦ (a :: as).count c).sum =
        (l.map fun c ↦ as.count c).sum + l.count a := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihx =>
        rw [List.map_cons, List.sum_cons, ihx, List.map_cons, List.sum_cons,
          List.count_cons, List.count_cons]
        by_cases hxa : x = a
        · subst hxa; simp only [beq_self_eq_true, ↓reduceIte]; omega
        · have h1 : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
          have h2 : (x == a) = false := beq_false_of_ne hxa
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    rw [hstep, ih has]
    have hcnt : (List.range A).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    simp [hcnt]

/-! ### Base-`A` Block Packing and Four-Russians Tables -/

/-- Pack a list of digits over `Fin A` into a natural number in base `A` (LSB first). -/
@[expose] def packBaseA (A : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + A * packBaseA A ds

/-- Unpack `b` base-`A` digits (LSB first) from a natural number `v`. -/
@[expose] def unpackBaseA (A : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | b + 1, v => (v % A) :: unpackBaseA A b (v / A)

theorem unpackBaseA_length (A b v : ℕ) : (unpackBaseA A b v).length = b := by
  induction b generalizing v with
  | zero => simp [unpackBaseA]
  | succ b ih => simp [unpackBaseA, ih]

theorem packBaseA_lt {A : ℕ} (hA : 1 ≤ A) : ∀ {l : List ℕ},
    (∀ x ∈ l, x < A) → packBaseA A l < A ^ l.length
  | [], _ => by simp [packBaseA]
  | d :: ds, h => by
    have hd : d < A := h d (by simp)
    have hds : packBaseA A ds < A ^ ds.length :=
      packBaseA_lt hA (fun x hx ↦ h x (by simp [hx]))
    simp only [packBaseA, List.length_cons, pow_succ]
    have h1 : A * packBaseA A ds + A ≤ A * A ^ ds.length := by
      have := Nat.mul_le_mul_left A (Nat.succ_le_of_lt hds)
      simpa [Nat.mul_succ] using this
    calc d + A * packBaseA A ds < A + A * packBaseA A ds := Nat.add_lt_add_right hd _
      _ = A * packBaseA A ds + A := Nat.add_comm _ _
      _ ≤ A * A ^ ds.length := h1
      _ = A ^ ds.length * A := Nat.mul_comm _ _

theorem unpackBaseA_packBaseA {A : ℕ} (hA : 1 ≤ A) : ∀ {l : List ℕ},
    (∀ x ∈ l, x < A) → unpackBaseA A l.length (packBaseA A l) = l
  | [], _ => rfl
  | d :: ds, h => by
    have hd : d < A := h d (by simp)
    have hds : ∀ x ∈ ds, x < A := fun x hx ↦ h x (by simp [hx])
    simp only [List.length_cons, unpackBaseA, packBaseA]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < A), Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [unpackBaseA_packBaseA hA hds]

theorem unpackBaseA_getElem_lt {A : ℕ} (hA : 1 ≤ A) (b v i : ℕ) (hi : i < b) :
    (unpackBaseA A b v)[i]'(by rw [unpackBaseA_length]; exact hi) < A := by
  induction b generalizing v i with
  | zero => omega
  | succ b ih =>
    cases i with
    | zero => simpa [unpackBaseA] using Nat.mod_lt v (by omega : 0 < A)
    | succ i =>
      simpa [unpackBaseA] using ih (v / A) i (by omega)

/-! ### Regime 1 Parameters and Pure Data Structure -/

/-- Logarithmic scale `L = max 1 (Nat.log 2 N)`. -/
@[expose] def r1L (N : ℕ) : ℕ := max 1 (Nat.log 2 N)

/-- Double-logarithmic scale `L₂ = max 1 (Nat.log 2 (r1L N))`. -/
@[expose] def r1L2 (N : ℕ) : ℕ := max 1 (Nat.log 2 (r1L N))

/-- Base-`A` packing block length `b = max 1 (r1L N / (4 * bitWidth A))`. -/
@[expose] def r1BlockSize (A N : ℕ) : ℕ := max 1 (r1L N / (4 * bitWidth A))

/-- Bit width of one packed base-`A` block (`< A ^ b`). -/
@[expose] def r1BlockWidth (A N : ℕ) : ℕ := bitWidth (A ^ r1BlockSize A N - 1)

/-- Number of blocks per rank superblock (`L ^ 2`). -/
@[expose] def r1RankSuperK (N : ℕ) : ℕ := r1L N ^ 2

/-- Number of symbols per rank superblock (`L ^ 2 * b`). -/
@[expose] def r1RankSuperSize (A N : ℕ) : ℕ := r1RankSuperK N * r1BlockSize A N

/-- Number of packed blocks covering `N` symbols (`N / b + 1`, plus 1 guard block in storage). -/
@[expose] def r1NumBlocks (A N : ℕ) : ℕ := N / r1BlockSize A N + 1

/-- Number of rank superblocks covering `N` symbols. -/
@[expose] def r1NumRankSupers (A N : ℕ) : ℕ := N / r1RankSuperSize A N + 1

/-- Select mini-block occurrence count `S₂ = L₂ ^ 2`. -/
@[expose] def r1SelS2 (N : ℕ) : ℕ := r1L2 N ^ 2

/-- Select superblock occurrence count `S₁ = L * S₂`. -/
@[expose] def r1SelS1 (N : ℕ) : ℕ := r1L N * r1SelS2 N

/-- Select long-superblock span threshold `T₁ = L ^ 2 * S₁`. -/
@[expose] def r1SelT1 (N : ℕ) : ℕ := r1L N ^ 2 * r1SelS1 N

/-- Bit width of directory pointers (`bitWidth (N + A * L + 2)`). -/
@[expose] def r1PtrWidth (A N : ℕ) : ℕ := bitWidth (N + A * r1L N + 2)

theorem r1Params_pos (A N : ℕ) :
    1 ≤ r1L N ∧ 1 ≤ r1L2 N ∧ 1 ≤ r1BlockSize A N ∧ 1 ≤ r1RankSuperK N ∧
    1 ≤ r1RankSuperSize A N ∧ 1 ≤ r1SelS2 N ∧ 1 ≤ r1SelS1 N ∧ 1 ≤ r1SelT1 N := by
  have hL : 1 ≤ r1L N := le_max_left _ _
  have hL2 : 1 ≤ r1L2 N := le_max_left _ _
  have hb : 1 ≤ r1BlockSize A N := le_max_left _ _
  have hK : 1 ≤ r1RankSuperK N := Nat.one_le_pow 2 _ hL
  have hS : 1 ≤ r1RankSuperSize A N := Nat.mul_pos hK hb
  have hS2 : 1 ≤ r1SelS2 N := Nat.one_le_pow 2 _ hL2
  have hS1 : 1 ≤ r1SelS1 N := Nat.mul_pos hL hS2
  have hT1 : 1 ≤ r1SelT1 N := Nat.mul_pos hK hS1
  exact ⟨hL, hL2, hb, hK, hS, hS2, hS1, hT1⟩

/-! ### Per-Symbol Select Helpers for Regime 1 -/

/-- Number of select superblocks for symbol `c` in `S`. -/
@[expose] def r1NumSelSuper (S : List ℕ) (c : ℕ) : ℕ :=
  let M := S.count c
  if M = 0 then 0 else (M - 1) / r1SelS1 S.length + 1

/-- Span of select superblock `g` for symbol `c` in `S`. -/
@[expose] def r1SuperSpan (S : List ℕ) (c g : ℕ) : ℕ :=
  let S1 := r1SelS1 S.length
  let M := S.count c
  if g * S1 < M then
    strSelect S c (min (M - 1) ((g + 1) * S1 - 1)) - strSelect S c (g * S1)
  else 0

/-- Whether superblock `g` for symbol `c` is long (`span ≥ T₁`). -/
@[expose] def r1IsLongSuper (S : List ℕ) (c g : ℕ) : Bool :=
  decide (r1SelT1 S.length ≤ r1SuperSpan S c g)

/-- Number of explicit entries stored in `longSuperArr` for superblock `(c, g)`. -/
@[expose] def r1LongSuperLen (S : List ℕ) (c g : ℕ) : ℕ :=
  let S1 := r1SelS1 S.length
  if r1IsLongSuper S c g then min (S.count c - g * S1) S1 else 0

/-- Span of mini-block `(g, m)` for symbol `c` in `S`. -/
@[expose] def r1MiniSpan (S : List ℕ) (c g m : ℕ) : ℕ :=
  let S1 := r1SelS1 S.length
  let S2 := r1SelS2 S.length
  let M := S.count c
  let k0 := g * S1 + m * S2
  if k0 < M then
    strSelect S c (min (M - 1) (k0 + S2 - 1)) - strSelect S c k0
  else 0

/-- Whether mini-block `(g, m)` for symbol `c` is long (`span ≥ b`). -/
@[expose] def r1IsLongMini (A : ℕ) (S : List ℕ) (c g m : ℕ) : Bool :=
  decide (r1BlockSize A S.length ≤ r1MiniSpan S c g m)

/-- Number of explicit entries stored in `longMiniArr` for mini-block `(c, g, m)`. -/
@[expose] def r1LongMiniLen (A : ℕ) (S : List ℕ) (c g m : ℕ) : ℕ :=
  let S1 := r1SelS1 S.length
  let S2 := r1SelS2 S.length
  let k0 := g * S1 + m * S2
  if r1IsLongMini A S c g m then min (S.count c - k0) S2 else 0

/-- Total `longMiniArr` entries contributed by a short superblock `(c, g)`. -/
@[expose] def r1SuperLongMiniLen (A : ℕ) (S : List ℕ) (c g : ℕ) : ℕ :=
  if r1IsLongSuper S c g then 0
  else ((List.range (r1L S.length)).map fun m ↦ r1LongMiniLen A S c g m).sum

/-- Total `longSuperArr` entries for symbol `c`. -/
@[expose] def r1SymLongSuperLen (S : List ℕ) (c : ℕ) : ℕ :=
  ((List.range (r1NumSelSuper S c)).map fun g ↦ r1LongSuperLen S c g).sum

/-- Total short superblocks for symbol `c`. -/
@[expose] def r1SymShortSuperCount (S : List ℕ) (c : ℕ) : ℕ :=
  (List.range (r1NumSelSuper S c)).countP fun g ↦ !r1IsLongSuper S c g

/-- Total `longMiniArr` entries for symbol `c`. -/
@[expose] def r1SymLongMiniLen (A : ℕ) (S : List ℕ) (c : ℕ) : ℕ :=
  ((List.range (r1NumSelSuper S c)).map fun g ↦ r1SuperLongMiniLen A S c g).sum

/-- Prefix sum of `r1NumSelSuper` over symbols `< c`. -/
@[expose] def r1CSuperBase (S : List ℕ) (c : ℕ) : ℕ :=
  ((List.range c).map fun c' ↦ r1NumSelSuper S c').sum

/-- Global `longSuperArr` offset for `(c, g)`. -/
@[expose] def r1GlobalLongSuperOff (S : List ℕ) (c g : ℕ) : ℕ :=
  ((List.range c).map fun c' ↦ r1SymLongSuperLen S c').sum +
  ((List.range g).map fun j ↦ r1LongSuperLen S c j).sum

/-- Global short-superblock index for `(c, g)`. -/
@[expose] def r1GlobalShortSuperIdx (S : List ℕ) (c g : ℕ) : ℕ :=
  ((List.range c).map fun c' ↦ r1SymShortSuperCount S c').sum +
  (List.range g).countP (fun j ↦ !r1IsLongSuper S c j)

/-- Global `longMiniArr` offset for `(c, g)`. -/
@[expose] def r1GlobalLongMiniOff (A : ℕ) (S : List ℕ) (c g : ℕ) : ℕ :=
  ((List.range c).map fun c' ↦ r1SymLongMiniLen A S c').sum +
  ((List.range g).map fun j ↦ r1SuperLongMiniLen A S c j).sum

/-- Local `longMiniArr` offset of mini-block `m` within short superblock `(c, g)`. -/
@[expose] def r1LocalLongMiniOff (A : ℕ) (S : List ℕ) (c g m : ℕ) : ℕ :=
  ((List.range m).map fun j ↦ r1LongMiniLen A S c g j).sum

/-- Chunk of `longSuperArr` for `(c, g)`. -/
@[expose] def r1LongSuperChunk (S : List ℕ) (c g : ℕ) : List ℕ :=
  let S1 := r1SelS1 S.length
  (List.range (r1LongSuperLen S c g)).map fun r ↦ strSelect S c (g * S1 + r)

/-- Chunk of `superDir` (4 entries) for `(c, g)`. -/
@[expose] def r1SuperDirEntry (A : ℕ) (S : List ℕ) (c g : ℕ) : List ℕ :=
  let startG := strSelect S c (g * r1SelS1 S.length)
  if r1IsLongSuper S c g then
    [startG, 1, r1GlobalLongSuperOff S c g, 0]
  else
    [startG, 0, r1GlobalShortSuperIdx S c g, r1GlobalLongMiniOff A S c g]

/-- Chunk of `miniDir` (3 * L entries if short, empty if long) for `(c, g)`. -/
@[expose] def r1SuperMiniDirChunk (A : ℕ) (S : List ℕ) (c g : ℕ) : List ℕ :=
  let L := r1L S.length
  let S1 := r1SelS1 S.length
  let S2 := r1SelS2 S.length
  let startG := strSelect S c (g * S1)
  if r1IsLongSuper S c g then []
  else (List.range L).flatMap fun m ↦
    let k0 := g * S1 + m * S2
    let relStart := if k0 < S.count c then strSelect S c k0 - startG else 0
    if r1IsLongMini A S c g m then
      [relStart, 1, r1LocalLongMiniOff A S c g m]
    else
      [relStart, 0, 0]

/-- Chunk of `longMiniArr` for `(c, g)`. -/
@[expose] def r1SuperLongMiniChunk (A : ℕ) (S : List ℕ) (c g : ℕ) : List ℕ :=
  let L := r1L S.length
  let S1 := r1SelS1 S.length
  let S2 := r1SelS2 S.length
  let startG := strSelect S c (g * S1)
  if r1IsLongSuper S c g then []
  else (List.range L).flatMap fun m ↦
    (List.range (r1LongMiniLen A S c g m)).map fun r ↦
      strSelect S c (g * S1 + m * S2 + r) - startG

/-- Complete Regime 1 data structure for string `S` over `Fin A`. -/
structure R1Data where
  /-- Alphabet size `A`. -/
  A : ℕ
  /-- String length `N`. -/
  N : ℕ
  /-- Packed base-`A` blocks (`numBlocks + 1` entries, width `wBlk`). -/
  rawBlocks : List ℕ
  /-- Four-Russians access table (`A ^ b * b` entries, width `bitWidth A`). -/
  frAccess : List ℕ
  /-- Four-Russians rank table (`A ^ b * A * (b + 1)` entries, width `bitWidth b`). -/
  frRank : List ℕ
  /-- Four-Russians select table (`A ^ b * A * b` entries, width `bitWidth b`). -/
  frSelect : List ℕ
  /-- Superblock rank table (`A * numRankSupers` entries, width `bitWidth N`). -/
  superRank : List ℕ
  /-- Block rank table (`A * numBlocks` entries, width `bitWidth s1`). -/
  blockRank : List ℕ
  /-- Per-symbol base offset in `superDir` (`A` entries, width `r1PtrWidth A N`). -/
  cSuperBase : List ℕ
  /-- Global select superblock directory (4 entries/superblock, width `r1PtrWidth A N`). -/
  superDir : List ℕ
  /-- Global long-superblock positions (width `bitWidth N`). -/
  longSuperArr : List ℕ
  /-- Global mini-block directory (3 entries/mini-block, width `bitWidth T1`). -/
  miniDir : List ℕ
  /-- Global long-mini-block relative offsets (width `bitWidth T1`). -/
  longMiniArr : List ℕ
  /-- Packed flat bit representation of all 11 arrays. -/
  bits : List Bool

/-- Build the Regime 1 data structure for `S` over alphabet `Fin A`. -/
def buildR1Data (A : ℕ) (S : List ℕ) : R1Data :=
  let N := S.length
  let b := r1BlockSize A N
  let s1 := r1RankSuperSize A N
  let kBlk := r1RankSuperK N
  let nB := r1NumBlocks A N
  let nRS := r1NumRankSupers A N
  let wA := bitWidth A
  let wB := bitWidth b
  let wBlk := r1BlockWidth A N
  let wN := bitWidth N
  let wS1 := bitWidth s1
  let wPtr := r1PtrWidth A N
  let wT1 := bitWidth (r1SelT1 N)
  let rawPadded := S ++ List.replicate ((nB + 1) * b - N) 0
  let rawBlocks := (List.range (nB + 1)).map fun q ↦
    packBaseA A ((rawPadded.drop (q * b)).take b)
  let frAccess := (List.range (A ^ b)).flatMap fun blk ↦
    let dec := unpackBaseA A b blk
    (List.range b).map fun off ↦ dec.getD off 0
  let frRank := (List.range (A ^ b)).flatMap fun blk ↦
    let dec := unpackBaseA A b blk
    (List.range A).flatMap fun c ↦
      (List.range (b + 1)).map fun off ↦ (dec.take off).count c
  let frSelect := (List.range (A ^ b)).flatMap fun blk ↦
    let dec := unpackBaseA A b blk
    (List.range A).flatMap fun c ↦
      (List.range b).map fun r ↦ strSelect dec c r
  let superRank := (List.range A).flatMap fun c ↦
    (List.range nRS).map fun g ↦ strRank S c (g * s1)
  let blockRank := (List.range A).flatMap fun c ↦
    (List.range nB).map fun q ↦ strRank S c (q * b) - strRank S c ((q / kBlk) * s1)
  let cSuperBase := (List.range A).map fun c ↦ r1CSuperBase S c
  let superDir := (List.range A).flatMap fun c ↦
    (List.range (r1NumSelSuper S c)).flatMap fun g ↦ r1SuperDirEntry A S c g
  let longSuperArr := (List.range A).flatMap fun c ↦
    (List.range (r1NumSelSuper S c)).flatMap fun g ↦ r1LongSuperChunk S c g
  let miniDir := (List.range A).flatMap fun c ↦
    (List.range (r1NumSelSuper S c)).flatMap fun g ↦ r1SuperMiniDirChunk A S c g
  let longMiniArr := (List.range A).flatMap fun c ↦
    (List.range (r1NumSelSuper S c)).flatMap fun g ↦ r1SuperLongMiniChunk A S c g
  let bits :=
    encodeArray wBlk rawBlocks ++
    encodeArray wA frAccess ++
    encodeArray wB frRank ++
    encodeArray wB frSelect ++
    encodeArray wN superRank ++
    encodeArray wS1 blockRank ++
    encodeArray wPtr cSuperBase ++
    encodeArray wPtr superDir ++
    encodeArray wN longSuperArr ++
    encodeArray wT1 miniDir ++
    encodeArray wT1 longMiniArr
  { A, N, rawBlocks, frAccess, frRank, frSelect, superRank, blockRank,
    cSuperBase, superDir, longSuperArr, miniDir, longMiniArr, bits }

/-- Structural field equations for `buildR1Data` (exposed API). -/
theorem buildR1Data_spec (A : ℕ) (S : List ℕ) :
    let D := buildR1Data A S
    let N := S.length
    let b := r1BlockSize A N
    let s1 := r1RankSuperSize A N
    let kBlk := r1RankSuperK N
    let nB := r1NumBlocks A N
    let nRS := r1NumRankSupers A N
    let rawPadded := S ++ List.replicate ((nB + 1) * b - N) 0
    D.A = A ∧ D.N = N ∧
    D.rawBlocks = (List.range (nB + 1)).map (fun q ↦
      packBaseA A ((rawPadded.drop (q * b)).take b)) ∧
    D.frAccess = (List.range (A ^ b)).flatMap (fun blk ↦
      let dec := unpackBaseA A b blk
      (List.range b).map fun off ↦ dec.getD off 0) ∧
    D.frRank = (List.range (A ^ b)).flatMap (fun blk ↦
      let dec := unpackBaseA A b blk
      (List.range A).flatMap fun c ↦
        (List.range (b + 1)).map fun off ↦ (dec.take off).count c) ∧
    D.frSelect = (List.range (A ^ b)).flatMap (fun blk ↦
      let dec := unpackBaseA A b blk
      (List.range A).flatMap fun c ↦
        (List.range b).map fun r ↦ strSelect dec c r) ∧
    D.superRank = (List.range A).flatMap (fun c ↦
      (List.range nRS).map fun g ↦ strRank S c (g * s1)) ∧
    D.blockRank = (List.range A).flatMap (fun c ↦
      (List.range nB).map fun q ↦ strRank S c (q * b) - strRank S c ((q / kBlk) * s1)) ∧
    D.cSuperBase = (List.range A).map (fun c ↦ r1CSuperBase S c) ∧
    D.superDir = (List.range A).flatMap (fun c ↦
      (List.range (r1NumSelSuper S c)).flatMap fun g ↦ r1SuperDirEntry A S c g) ∧
    D.longSuperArr = (List.range A).flatMap (fun c ↦
      (List.range (r1NumSelSuper S c)).flatMap fun g ↦ r1LongSuperChunk S c g) ∧
    D.miniDir = (List.range A).flatMap (fun c ↦
      (List.range (r1NumSelSuper S c)).flatMap fun g ↦ r1SuperMiniDirChunk A S c g) ∧
    D.longMiniArr = (List.range A).flatMap (fun c ↦
      (List.range (r1NumSelSuper S c)).flatMap fun g ↦ r1SuperLongMiniChunk A S c g) ∧
    D.bits =
      encodeArray (r1BlockWidth A N) D.rawBlocks ++
      encodeArray (bitWidth A) D.frAccess ++
      encodeArray (bitWidth b) D.frRank ++
      encodeArray (bitWidth b) D.frSelect ++
      encodeArray (bitWidth N) D.superRank ++
      encodeArray (bitWidth s1) D.blockRank ++
      encodeArray (r1PtrWidth A N) D.cSuperBase ++
      encodeArray (r1PtrWidth A N) D.superDir ++
      encodeArray (bitWidth N) D.longSuperArr ++
      encodeArray (bitWidth (r1SelT1 N)) D.miniDir ++
      encodeArray (bitWidth (r1SelT1 N)) D.longMiniArr := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Helper Lemmas for Indexed FlatMap Lookups -/

private lemma getElem_flatMap_const {α : Type*} (f : ℕ → List α) (n m i j : ℕ)
    (hlen : ∀ k < n, (f k).length = m) (hi : i < n) (hj : j < m) :
    ∃ h : i * m + j < ((List.range n).flatMap f).length,
      ((List.range n).flatMap f)[i * m + j]'h = (f i)[j]'(by rw [hlen i hi]; exact hj) := by
  have h1 : ((List.range i).map fun k ↦ (f k).length).sum = i * m := by
    have hmap : (List.range i).map (fun k ↦ (f k).length) = List.replicate i m := by
      apply List.ext_getElem
      · simp
      · intro k hk1 _
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hlen k (by simp at hk1; omega)
    rw [hmap, sum_replicate_nat, Nat.mul_comm]
  have h2 : i * m + j < ((List.range n).flatMap f).length ∧
      ((List.range n).flatMap f)[i * m + j]'(by
        have h := getElem_flatMap_range f hi (by rw [hlen i hi]; exact hj)
        simpa [h1] using h.1) = (f i)[j]'(by rw [hlen i hi]; exact hj) := by
    have h := getElem_flatMap_range f hi (by rw [hlen i hi]; exact hj)
    refine ⟨by simpa [h1] using h.1, ?_⟩
    have hget := h.2
    simp only [h1] at hget
    exact hget
  exact ⟨h2.1, h2.2⟩

private lemma getElem_flatMap_range_eq {α : Type*} (f : ℕ → List α) {n i j off : ℕ}
    (hi : i < n) (hj : j < (f i).length)
    (hoff : ((List.range i).map fun k ↦ (f k).length).sum = off) :
    ∃ h : off + j < ((List.range n).flatMap f).length,
      ((List.range n).flatMap f)[off + j]'h = (f i)[j]'hj := by
  have h := getElem_flatMap_range f hi hj
  refine ⟨by simpa [hoff] using h.1, ?_⟩
  have hget := h.2
  simp only [hoff] at hget
  exact hget

private lemma getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (h : i < l.length) (d : α) :
    l.getD i d = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-! ### Exact Lookup Correctness of `buildR1Data` (Access, Rank, Select) -/

/-- The unpacked block `q` equals the `b`-element slice of padded `S` starting at `q * b`. -/
theorem r1_rawBlock_unpack {A : ℕ} {S : List ℕ} (hA : 1 ≤ A) (hS : ∀ x ∈ S, x < A)
    {q : ℕ} (hq : q < r1NumBlocks A S.length + 1) :
    let D := buildR1Data A S
    let b := r1BlockSize A S.length
    let rawPadded := S ++ List.replicate ((r1NumBlocks A S.length + 1) * b - S.length) 0
    have hq' : q < D.rawBlocks.length := by
      have h := (buildR1Data_spec A S).2.2.1; rw [h]; simpa using hq
    D.rawBlocks[q]'hq' < A ^ b ∧
    unpackBaseA A b (D.rawBlocks[q]'hq') = (rawPadded.drop (q * b)).take b := by
  intro D b rawPadded hq'
  have hraw_eq := (buildR1Data_spec A S).2.2.1
  have hb_pos : 1 ≤ b := (r1Params_pos A S.length).2.2.1
  have hN_le : S.length ≤ (r1NumBlocks A S.length + 1) * b := by
    have h1 : S.length < (S.length / b + 1) * b := by
      have hdiv := Nat.div_add_mod S.length b
      have hmod := Nat.mod_lt S.length (by omega : 0 < b)
      rw [Nat.mul_comm] at hdiv
      have : (S.length / b + 1) * b = S.length / b * b + b := by ring
      omega
    have hnr : r1NumBlocks A S.length = S.length / b + 1 := rfl
    have h2 : (r1NumBlocks A S.length) * b ≤ (r1NumBlocks A S.length + 1) * b :=
      Nat.mul_le_mul_right b (by omega)
    rw [hnr] at h2 ⊢; omega
  have hlen_pad : rawPadded.length = (r1NumBlocks A S.length + 1) * b := by
    simp only [rawPadded, List.length_append, List.length_replicate]; omega
  set sl := (rawPadded.drop (q * b)).take b
  have hsl_len : sl.length = b := by
    simp only [sl, List.length_take, List.length_drop, hlen_pad]
    have h1 : (q + 1) * b ≤ (r1NumBlocks A S.length + 1) * b :=
      Nat.mul_le_mul_right b (by omega)
    have h2 : (q + 1) * b = q * b + b := by ring
    omega
  have hsl_lt : ∀ x ∈ sl, x < A := by
    intro x hx
    have hmem : x ∈ rawPadded := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    simp only [rawPadded, List.mem_append, List.mem_replicate] at hmem
    rcases hmem with h1 | ⟨_, rfl⟩
    · exact hS x h1
    · omega
  have hval : D.rawBlocks[q]'hq' = packBaseA A sl := by
    simp only [D, buildR1Data, List.getElem_map, List.getElem_range]; rfl
  rw [hval]
  refine ⟨?_, ?_⟩
  · simpa [hsl_len] using packBaseA_lt hA hsl_lt
  · simpa [hsl_len] using unpackBaseA_packBaseA hA hsl_lt

/-- Exact lookup of `frAccess` at `(blk, off)`. -/
theorem r1_frAccess_getElem (A : ℕ) (S : List ℕ) {blk off : ℕ}
    (hblk : blk < A ^ r1BlockSize A S.length) (hoff : off < r1BlockSize A S.length) :
    let D := buildR1Data A S
    let b := r1BlockSize A S.length
    ∃ h : blk * b + off < D.frAccess.length,
      D.frAccess[blk * b + off]'h = (unpackBaseA A b blk).getD off 0 := by
  intro D b
  have hspec := (buildR1Data_spec A S).2.2.2.1
  let f : ℕ → List ℕ := fun bk ↦
    (List.range b).map fun o ↦ (unpackBaseA A b bk).getD o 0
  have hf_len : ∀ k < A ^ b, (f k).length = b := fun _ _ ↦ by simp [f]
  obtain ⟨h1, h2⟩ := getElem_flatMap_const f (A ^ b) b blk off hf_len hblk hoff
  refine ⟨by rw [hspec]; exact h1, ?_⟩
  have h2' : ((List.range (A ^ b)).flatMap f)[blk * b + off]'h1 =
      (unpackBaseA A b blk).getD off 0 := by
    rw [h2]; simp [f]
  simpa [D, buildR1Data, f] using h2'

/-- Exact lookup of `frRank` at `(blk, c, off)`. -/
theorem r1_frRank_getElem (A : ℕ) (S : List ℕ) {blk c off : ℕ}
    (hblk : blk < A ^ r1BlockSize A S.length) (hc : c < A) (hoff : off ≤ r1BlockSize A S.length) :
    let D := buildR1Data A S
    let b := r1BlockSize A S.length
    ∃ h : (blk * A + c) * (b + 1) + off < D.frRank.length,
      D.frRank[(blk * A + c) * (b + 1) + off]'h = ((unpackBaseA A b blk).take off).count c := by
  intro D b
  have hspec := (buildR1Data_spec A S).2.2.2.2.1
  let g : ℕ → ℕ → List ℕ := fun bk c' ↦
    (List.range (b + 1)).map fun o ↦ ((unpackBaseA A b bk).take o).count c'
  let f : ℕ → List ℕ := fun bk ↦ (List.range A).flatMap (g bk)
  have hg_len : ∀ bk c', (g bk c').length = b + 1 := fun _ _ ↦ by simp [g]
  have hf_len : ∀ bk < A ^ b, (f bk).length = A * (b + 1) := by
    intro bk _
    simp only [f, List.length_flatMap, hg_len, List.map_const', sum_replicate_nat,
      List.length_range]
  obtain ⟨h1, h2⟩ := getElem_flatMap_const (g blk) A (b + 1) c off
    (fun k _ ↦ hg_len blk k) hc (by omega)
  obtain ⟨h3, h4⟩ := getElem_flatMap_const f (A ^ b) (A * (b + 1)) blk (c * (b + 1) + off)
    hf_len hblk (by
      have hmul : (c + 1) * (b + 1) ≤ A * (b + 1) := Nat.mul_le_mul_right _ (by omega)
      have : (c + 1) * (b + 1) = c * (b + 1) + (b + 1) := by ring
      omega)
  have hidx : (blk * A + c) * (b + 1) + off = blk * (A * (b + 1)) + (c * (b + 1) + off) := by ring
  refine ⟨by rw [hspec, hidx]; exact h3, ?_⟩
  have heq : ((List.range (A ^ b)).flatMap f)[blk * (A * (b + 1)) + (c * (b + 1) + off)]'h3 =
      ((unpackBaseA A b blk).take off).count c := by
    rw [h4]
    have h2' := h2
    simp only [g, List.getElem_map, List.getElem_range] at h2'
    exact h2'
  simpa [D, buildR1Data, f, g, hidx] using heq

/-- Exact lookup of `frSelect` at `(blk, c, r)`. -/
theorem r1_frSelect_getElem (A : ℕ) (S : List ℕ) {blk c r : ℕ}
    (hblk : blk < A ^ r1BlockSize A S.length) (hc : c < A) (hr : r < r1BlockSize A S.length) :
    let D := buildR1Data A S
    let b := r1BlockSize A S.length
    ∃ h : (blk * A + c) * b + r < D.frSelect.length,
      D.frSelect[(blk * A + c) * b + r]'h = strSelect (unpackBaseA A b blk) c r := by
  intro D b
  have hspec := (buildR1Data_spec A S).2.2.2.2.2.1
  let g : ℕ → ℕ → List ℕ := fun bk c' ↦
    (List.range b).map fun r' ↦ strSelect (unpackBaseA A b bk) c' r'
  let f : ℕ → List ℕ := fun bk ↦ (List.range A).flatMap (g bk)
  have hg_len : ∀ bk c', (g bk c').length = b := fun _ _ ↦ by simp [g]
  have hf_len : ∀ bk < A ^ b, (f bk).length = A * b := by
    intro bk _
    simp only [f, List.length_flatMap, hg_len, List.map_const', sum_replicate_nat,
      List.length_range]
  obtain ⟨h1, h2⟩ := getElem_flatMap_const (g blk) A b c r (fun k _ ↦ hg_len blk k) hc hr
  obtain ⟨h3, h4⟩ := getElem_flatMap_const f (A ^ b) (A * b) blk (c * b + r)
    hf_len hblk (by
      have hmul : (c + 1) * b ≤ A * b := Nat.mul_le_mul_right _ (by omega)
      have : (c + 1) * b = c * b + b := by ring
      omega)
  have hidx : (blk * A + c) * b + r = blk * (A * b) + (c * b + r) := by ring
  refine ⟨by rw [hspec, hidx]; exact h3, ?_⟩
  have heq : ((List.range (A ^ b)).flatMap f)[blk * (A * b) + (c * b + r)]'h3 =
      strSelect (unpackBaseA A b blk) c r := by
    rw [h4]
    have h2' := h2
    simp only [g, List.getElem_map, List.getElem_range] at h2'
    exact h2'
  simpa [D, buildR1Data, f, g, hidx] using heq

/-- Exact lookup of `superRank` at `(c, g)`. -/
theorem r1_superRank_getElem (A : ℕ) (S : List ℕ) {c g : ℕ}
    (hc : c < A) (hg : g < r1NumRankSupers A S.length) :
    let D := buildR1Data A S
    let nRS := r1NumRankSupers A S.length
    ∃ h : c * nRS + g < D.superRank.length,
      D.superRank[c * nRS + g]'h = strRank S c (g * r1RankSuperSize A S.length) := by
  intro D nRS
  have hspec := (buildR1Data_spec A S).2.2.2.2.2.2.1
  let f : ℕ → List ℕ := fun c' ↦
    (List.range nRS).map fun g' ↦ strRank S c' (g' * r1RankSuperSize A S.length)
  have hf_len : ∀ k < A, (f k).length = nRS := fun _ _ ↦ by simp [f]
  obtain ⟨h1, h2⟩ := getElem_flatMap_const f A nRS c g hf_len hc hg
  refine ⟨by rw [hspec]; exact h1, ?_⟩
  have h2' := h2
  simp only [f, List.getElem_map, List.getElem_range] at h2'
  simpa [D, buildR1Data, f] using h2'

/-- Exact lookup of `blockRank` at `(c, q)`. -/
theorem r1_blockRank_getElem (A : ℕ) (S : List ℕ) {c q : ℕ}
    (hc : c < A) (hq : q < r1NumBlocks A S.length) :
    let D := buildR1Data A S
    let nB := r1NumBlocks A S.length
    ∃ h : c * nB + q < D.blockRank.length,
      D.blockRank[c * nB + q]'h =
        strRank S c (q * r1BlockSize A S.length) -
        strRank S c ((q / r1RankSuperK S.length) * r1RankSuperSize A S.length) := by
  intro D nB
  have hspec := (buildR1Data_spec A S).2.2.2.2.2.2.2.1
  let f : ℕ → List ℕ := fun c' ↦ (List.range nB).map fun q' ↦
    strRank S c' (q' * r1BlockSize A S.length) -
    strRank S c' ((q' / r1RankSuperK S.length) * r1RankSuperSize A S.length)
  have hf_len : ∀ k < A, (f k).length = nB := fun _ _ ↦ by simp [f]
  obtain ⟨h1, h2⟩ := getElem_flatMap_const f A nB c q hf_len hc hq
  refine ⟨by rw [hspec]; exact h1, ?_⟩
  have h2' := h2
  simp only [f, List.getElem_map, List.getElem_range] at h2'
  simpa [D, buildR1Data, f] using h2'

/-- **Regime 1 `access` exactness**: reading `rawBlocks[i / b]` and indexing `frAccess` returns
`S[i]` for every `i < S.length`. -/
theorem r1_access_lookup_eq {A : ℕ} {S : List ℕ} (hA : 1 ≤ A) (hS : ∀ x ∈ S, x < A)
    {i : ℕ} (hi : i < S.length) :
    let D := buildR1Data A S
    let b := r1BlockSize A S.length
    let q := i / b
    let off := i % b
    let blk := D.rawBlocks.getD q 0
    D.frAccess.getD (blk * b + off) 0 = S[i]'hi := by
  intro D b q off blk
  have hb_pos : 1 ≤ b := (r1Params_pos A S.length).2.2.1
  have hq : q < r1NumBlocks A S.length := by
    have : q ≤ S.length / b := Nat.div_le_div_right (le_of_lt hi)
    change q < S.length / b + 1; omega
  have hq' : q < D.rawBlocks.length := by
    rw [(buildR1Data_spec A S).2.2.1]; simp; omega
  have hoff : off < b := Nat.mod_lt i (by omega)
  have hblk_eq : blk = D.rawBlocks[q]'hq' := by
    simp [blk, List.getD_eq_getElem?_getD, hq']
  obtain ⟨hblk_lt, hunp⟩ := r1_rawBlock_unpack hA hS (q := q) (by omega)
  obtain ⟨hfr_lt, hfr_eq⟩ := r1_frAccess_getElem A S (blk := D.rawBlocks[q]'hq') (off := off)
    hblk_lt hoff
  rw [hblk_eq, getD_eq_getElem _ hfr_lt, hfr_eq, hunp]
  have hi_eq : q * b + off = i := by
    dsimp only [q, off]; rw [Nat.mul_comm, Nat.div_add_mod]
  have htake_lt : off < ((S ++ List.replicate ((r1NumBlocks A S.length + 1) * b - S.length) 0).drop
      (q * b) |>.take b).length := by
    have hlen : (S ++ List.replicate ((r1NumBlocks A S.length + 1) * b - S.length) 0).length =
        (r1NumBlocks A S.length + 1) * b := by
      simp only [List.length_append, List.length_replicate]
      have h1 : S.length < (r1NumBlocks A S.length) * b := by
        have hdiv := Nat.div_add_mod S.length b
        have hmod := Nat.mod_lt S.length (by omega : 0 < b)
        rw [Nat.mul_comm] at hdiv
        change S.length < (S.length / b + 1) * b
        have : (S.length / b + 1) * b = S.length / b * b + b := by ring
        omega
      have h2 : r1NumBlocks A S.length * b ≤ (r1NumBlocks A S.length + 1) * b :=
        Nat.mul_le_mul_right b (by omega)
      omega
    simp only [List.length_take, List.length_drop, hlen]
    have h1 : (q + 1) * b ≤ (r1NumBlocks A S.length + 1) * b :=
      Nat.mul_le_mul_right b (by omega)
    have h2 : (q + 1) * b = q * b + b := by ring
    omega
  rw [getD_eq_getElem _ htake_lt]
  simp only [List.getElem_take, List.getElem_drop, hi_eq, List.getElem_append_left hi]

/-- **Regime 1 `rank` exactness**: `superRank + blockRank + frRank` equals `strRank S c i` for
all `c < A` and `i ≤ S.length`. -/
theorem r1_rank_lookup_eq {A : ℕ} {S : List ℕ} (hA : 1 ≤ A) (hS : ∀ x ∈ S, x < A)
    {c i : ℕ} (hc : c < A) (hi : i ≤ S.length) :
    let D := buildR1Data A S
    let b := r1BlockSize A S.length
    let s1 := r1RankSuperSize A S.length
    let nB := r1NumBlocks A S.length
    let nRS := r1NumRankSupers A S.length
    let g := i / s1
    let q := i / b
    let off := i % b
    let blk := D.rawBlocks.getD q 0
    D.superRank.getD (c * nRS + g) 0 +
      D.blockRank.getD (c * nB + q) 0 +
      D.frRank.getD ((blk * A + c) * (b + 1) + off) 0 = strRank S c i := by
  intro D b s1 nB nRS g q off blk
  have ⟨_, _, hb_pos, hK_pos, hs1_pos, _, _, _⟩ := r1Params_pos A S.length
  have hq_lt : q < nB := by
    have : q ≤ S.length / b := Nat.div_le_div_right hi
    change q < S.length / b + 1; omega
  have hg_lt : g < nRS := by
    have : g ≤ S.length / s1 := Nat.div_le_div_right hi
    change g < S.length / s1 + 1; omega
  have hg_eq : q / r1RankSuperK S.length = g := by
    dsimp only [q, g, s1, r1RankSuperSize]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hq_raw : q < D.rawBlocks.length := by
    rw [(buildR1Data_spec A S).2.2.1]; simp; omega
  have hblk_eq : blk = D.rawBlocks[q]'hq_raw := by
    simp [blk, List.getD_eq_getElem?_getD, hq_raw]
  obtain ⟨hblk_lt, hunp⟩ := r1_rawBlock_unpack hA hS (q := q) (by omega)
  obtain ⟨hsr_lt, hsr_eq⟩ := r1_superRank_getElem A S hc hg_lt
  obtain ⟨hbr_lt, hbr_eq⟩ := r1_blockRank_getElem A S hc hq_lt
  have hoff_le : off ≤ b := le_of_lt (Nat.mod_lt i (by omega))
  obtain ⟨hfr_lt, hfr_eq⟩ := r1_frRank_getElem A S hblk_lt hc hoff_le
  rw [hblk_eq, getD_eq_getElem _ hsr_lt, getD_eq_getElem _ hbr_lt, getD_eq_getElem _ hfr_lt]
  rw [hsr_eq, hbr_eq, hg_eq, hfr_eq, hunp]
  have hgs_le_qb : g * s1 ≤ q * b := by
    dsimp only [s1, r1RankSuperSize]
    have h1 : g * r1RankSuperK S.length ≤ q := by
      rw [← hg_eq]; exact Nat.div_mul_le_self q (r1RankSuperK S.length)
    calc g * (r1RankSuperK S.length * b) = (g * r1RankSuperK S.length) * b := by ring
      _ ≤ q * b := Nat.mul_le_mul_right b h1
  have hmono : strRank S c (g * s1) ≤ strRank S c (q * b) := strRank_mono S c hgs_le_qb
  have hadd : strRank S c (g * s1) + (strRank S c (q * b) - strRank S c (g * s1)) =
      strRank S c (q * b) := by omega
  rw [hadd]
  have hi_eq : q * b + off = i := by
    dsimp only [q, off]; rw [Nat.mul_comm, Nat.div_add_mod]
  have htake_eq : (((S ++ List.replicate ((nB + 1) * b - S.length) 0).drop (q * b)).take b).take
      off = (S.drop (q * b)).take off := by
    rw [List.take_take, Nat.min_eq_left hoff_le]
    have hqb_le : q * b ≤ S.length := by omega
    rw [List.drop_append_of_le_length hqb_le]
    rw [List.take_append_of_le_length (by simp [List.length_drop]; omega)]
  rw [htake_eq, ← strRank_add_take_drop, hi_eq]

/-- **Regime 1 `select` exactness**: Clark 2-level directory lookup with the 2-block
`rawBlocks` + `frRank` + `frSelect` short-mini leaf equals `strSelect S c k`. -/
theorem r1_select_lookup_eq {A : ℕ} {S : List ℕ} (hA : 1 ≤ A) (hS : ∀ x ∈ S, x < A)
    {c k : ℕ} (hc : c < A) (hk : k < S.count c) :
    let D := buildR1Data A S
    let N := S.length
    let L := r1L N
    let b := r1BlockSize A N
    let S1 := r1SelS1 N
    let S2 := r1SelS2 N
    let g := k / S1
    let rem1 := k % S1
    let sIdx := D.cSuperBase.getD c 0 + g
    let startG := D.superDir.getD (4 * sIdx) 0
    let flagG := D.superDir.getD (4 * sIdx + 1) 0
    let ptr1G := D.superDir.getD (4 * sIdx + 2) 0
    let ptr2G := D.superDir.getD (4 * sIdx + 3) 0
    (if flagG = 1 then
      D.longSuperArr.getD (ptr1G + rem1) 0
    else
      let m := rem1 / S2
      let rem := rem1 % S2
      let mIdx := ptr1G * L + m
      let relStart := D.miniDir.getD (3 * mIdx) 0
      let flagM := D.miniDir.getD (3 * mIdx + 1) 0
      let ptrM := D.miniDir.getD (3 * mIdx + 2) 0
      if flagM = 1 then
        startG + D.longMiniArr.getD (ptr2G + ptrM + rem) 0
      else
        let startM := startG + relStart
        let q := startM / b
        let off := startM % b
        let blk0 := D.rawBlocks.getD q 0
        let rBefore := D.frRank.getD ((blk0 * A + c) * (b + 1) + off) 0
        let rTotal := D.frRank.getD ((blk0 * A + c) * (b + 1) + b) 0
        let inBlk0 := rTotal - rBefore
        if rem < inBlk0 then
          q * b + D.frSelect.getD ((blk0 * A + c) * b + (rBefore + rem)) 0
        else
          let blk1 := D.rawBlocks.getD (q + 1) 0
          (q + 1) * b + D.frSelect.getD ((blk1 * A + c) * b + (rem - inBlk0)) 0) =
      strSelect S c k := by
  intro D N L b S1 S2 g rem1 sIdx startG flagG ptr1G ptr2G
  have ⟨hL_pos, _, hb_pos, _, _, hS2_pos, hS1_pos, _⟩ := r1Params_pos A N
  have hM_pos : 1 ≤ S.count c := by omega
  have hg_lt : g < r1NumSelSuper S c := by
    simp only [r1NumSelSuper, show S.count c ≠ 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k ≤ S.count c - 1))
  have hkg : g * S1 + rem1 = k := by
    dsimp only [g, rem1]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hrem1_lt : rem1 < S1 := Nat.mod_lt k (by omega)
  have hcBase : D.cSuperBase.getD c 0 = r1CSuperBase S c := by
    have hlt : c < D.cSuperBase.length := by rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.1]; simpa
    rw [List.getD_eq_getElem?_getD]
    simp only [hlt, List.getElem?_eq_getElem, Option.getD_some]
    simp [D, buildR1Data]
  have hsIdx_eq : sIdx = r1CSuperBase S c + g := by dsimp only [sIdx]; rw [hcBase]
  -- Extract the 4 `superDir` fields for `(c, g)`.
  have hsd_len_c : ∀ c', ((List.range (r1NumSelSuper S c')).flatMap
      (fun g' ↦ r1SuperDirEntry A S c' g')).length = 4 * r1NumSelSuper S c' := by
    intro c'
    rw [List.length_flatMap]
    have h4 : ∀ g', (r1SuperDirEntry A S c' g').length = 4 := by
      intro g'; dsimp only [r1SuperDirEntry]; split_ifs <;> rfl
    simp only [h4, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
  have hsd_off_c : ((List.range c).map fun c' ↦ ((List.range (r1NumSelSuper S c')).flatMap
      (fun g' ↦ r1SuperDirEntry A S c' g')).length).sum = 4 * r1CSuperBase S c := by
    simp only [hsd_len_c, r1CSuperBase]
    clear * -
    induction (List.range c) with
    | nil => simp
    | cons a as ih => simp [ih]; ring
  have hsd_off_g : ((List.range g).map fun j ↦ (r1SuperDirEntry A S c j).length).sum = 4 * g := by
    have h4 : ∀ j, (r1SuperDirEntry A S c j).length = 4 := by
      intro j; dsimp only [r1SuperDirEntry]; split_ifs <;> rfl
    simp only [h4, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
  have hsd_get : ∀ j < 4, D.superDir.getD (4 * sIdx + j) 0 =
      (r1SuperDirEntry A S c g).getD j 0 := by
    intro j hj
    have hj' : j < (r1SuperDirEntry A S c g).length := by
      dsimp only [r1SuperDirEntry]; split_ifs <;> simpa using hj
    obtain ⟨hin1, heq1⟩ := getElem_flatMap_range_eq (fun g' ↦ r1SuperDirEntry A S c g')
      hg_lt hj' hsd_off_g
    obtain ⟨hin2, heq2⟩ := getElem_flatMap_range_eq
      (fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap (fun g' ↦ r1SuperDirEntry A S c' g'))
      hc hin1 hsd_off_c
    have hidx : 4 * sIdx + j = 4 * r1CSuperBase S c + (4 * g + j) := by rw [hsIdx_eq]; ring
    rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    have hin2' : 4 * r1CSuperBase S c + (4 * g + j) < D.superDir.length := by
      rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.1]; exact hin2
    simp only [hin2', hj', List.getElem?_eq_getElem, Option.getD_some]
    simpa [D, buildR1Data, ← heq1] using heq2
  have hstartG : startG = strSelect S c (g * S1) := by
    have h0 := hsd_get 0 (by omega)
    simp only [Nat.add_zero] at h0
    dsimp only [startG]; rw [h0]; dsimp only [r1SuperDirEntry]
    split_ifs <;> rfl
  by_cases hlong : r1IsLongSuper S c g = true
  · have hflagG : flagG = 1 := by
      dsimp only [flagG]; rw [hsd_get 1 (by omega)]; simp [r1SuperDirEntry, hlong]
    have hptr1G : ptr1G = r1GlobalLongSuperOff S c g := by
      dsimp only [ptr1G]; rw [hsd_get 2 (by omega)]; simp [r1SuperDirEntry, hlong]
    simp only [eq_true hflagG, ↓reduceIte, hptr1G]
    have hls_len_g : ∀ c' g', (r1LongSuperChunk S c' g').length = r1LongSuperLen S c' g' :=
      fun _ _ ↦ by simp [r1LongSuperChunk]
    have hls_len_c : ∀ c', ((List.range (r1NumSelSuper S c')).flatMap
        (fun g' ↦ r1LongSuperChunk S c' g')).length = r1SymLongSuperLen S c' := by
      intro c'; simp [List.length_flatMap, hls_len_g, r1SymLongSuperLen]
    have hrem1_in : rem1 < (r1LongSuperChunk S c g).length := by
      rw [hls_len_g, r1LongSuperLen]; simp only [hlong, ↓reduceIte]
      change rem1 < min (S.count c - g * S1) S1; omega
    obtain ⟨hin1, heq1⟩ := getElem_flatMap_range_eq (fun g' ↦ r1LongSuperChunk S c g')
      (off := ((List.range g).map fun j ↦ r1LongSuperLen S c j).sum)
      hg_lt hrem1_in (by simp only [hls_len_g])
    obtain ⟨hin2, heq2⟩ := getElem_flatMap_range_eq
      (fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap (fun g' ↦ r1LongSuperChunk S c' g'))
      (off := ((List.range c).map fun c' ↦ r1SymLongSuperLen S c').sum)
      hc hin1 (by simp only [hls_len_c])
    have hidx : r1GlobalLongSuperOff S c g + rem1 =
        ((List.range c).map fun c' ↦ r1SymLongSuperLen S c').sum +
        (((List.range g).map fun j ↦ r1LongSuperLen S c j).sum + rem1) := by
      dsimp only [r1GlobalLongSuperOff]; omega
    have hin2' : ((List.range c).map fun c' ↦ r1SymLongSuperLen S c').sum +
        (((List.range g).map fun j ↦ r1LongSuperLen S c j).sum + rem1) < D.longSuperArr.length := by
      rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.1]; exact hin2
    rw [hidx, getD_eq_getElem _ hin2']
    have hval : D.longSuperArr[((List.range c).map fun c' ↦ r1SymLongSuperLen S c').sum +
        (((List.range g).map fun j ↦ r1LongSuperLen S c j).sum + rem1)]'hin2' =
        (r1LongSuperChunk S c g)[rem1]'hrem1_in := by
      simpa [D, buildR1Data, ← heq1] using heq2
    rw [hval]
    simp only [r1LongSuperChunk, List.getElem_map, List.getElem_range]
    change strSelect S c (g * S1 + rem1) = strSelect S c k
    rw [hkg]
  · have hlong_f : r1IsLongSuper S c g = false := by
      cases h : r1IsLongSuper S c g <;> simp_all
    have hflagG : flagG = 0 := by
      dsimp only [flagG]; rw [hsd_get 1 (by omega)]; simp [r1SuperDirEntry, hlong_f]
    have hptr1G : ptr1G = r1GlobalShortSuperIdx S c g := by
      dsimp only [ptr1G]; rw [hsd_get 2 (by omega)]; simp [r1SuperDirEntry, hlong_f]
    have hptr2G : ptr2G = r1GlobalLongMiniOff A S c g := by
      dsimp only [ptr2G]; rw [hsd_get 3 (by omega)]; simp [r1SuperDirEntry, hlong_f]
    have hflagG_ne : flagG ≠ 1 := by omega
    simp only [eq_false hflagG_ne, ↓reduceIte]
    set m := rem1 / S2
    set rem := rem1 % S2
    have hmr : m * S2 + rem = rem1 := by
      dsimp only [m, rem]; rw [Nat.mul_comm, Nat.div_add_mod]
    have hrem_lt : rem < S2 := Nat.mod_lt rem1 (by omega)
    have hm_lt : m < L := by
      apply Nat.div_lt_of_lt_mul
      simpa [S1, r1SelS1, Nat.mul_comm] using hrem1_lt
    -- Extract the 3 `miniDir` fields for `(c, g, m)`.
    have hmd_len_g : ∀ c' g', (r1SuperMiniDirChunk A S c' g').length =
        if r1IsLongSuper S c' g' then 0 else 3 * L := by
      intro c' g'; dsimp only [r1SuperMiniDirChunk]
      split_ifs
      · rfl
      · rw [List.length_flatMap]
        have h3 : ∀ m', (let k0 := g' * r1SelS1 S.length + m' * r1SelS2 S.length
            let relStart := if k0 < S.count c' then
              strSelect S c' k0 - strSelect S c' (g' * r1SelS1 S.length) else 0
            if r1IsLongMini A S c' g' m' = true then
              [relStart, 1, r1LocalLongMiniOff A S c' g' m']
            else [relStart, 0, 0]).length = 3 := by
          intro m'; dsimp only; split_ifs <;> rfl
        simp only [h3, List.map_const', sum_replicate_nat, List.length_range]
        dsimp only [L, N]; ring
    have hsum_short : ∀ c' (l : List ℕ),
        (l.map fun g' ↦ if r1IsLongSuper S c' g' = true then 0 else 3 * L).sum =
          3 * (l.countP (fun g' ↦ !r1IsLongSuper S c' g') * L) := by
      intro c' l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases r1IsLongSuper S c' a
        · simp; ring
        · simp
    have hmd_len_c : ∀ c', ((List.range (r1NumSelSuper S c')).flatMap
        (fun g' ↦ r1SuperMiniDirChunk A S c' g')).length =
        3 * (r1SymShortSuperCount S c' * L) := by
      intro c'; rw [List.length_flatMap]; simp only [hmd_len_g]
      exact hsum_short c' (List.range (r1NumSelSuper S c'))
    have hmd_off_c : ((List.range c).map fun c' ↦ ((List.range (r1NumSelSuper S c')).flatMap
        (fun g' ↦ r1SuperMiniDirChunk A S c' g')).length).sum =
        3 * (((List.range c).map fun c' ↦ r1SymShortSuperCount S c').sum * L) := by
      simp only [hmd_len_c]
      clear * -
      induction (List.range c) with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    have hmd_off_g : ((List.range g).map fun j ↦ (r1SuperMiniDirChunk A S c j).length).sum =
        3 * ((List.range g).countP (fun j ↦ !r1IsLongSuper S c j) * L) := by
      simp only [hmd_len_g]; exact hsum_short c (List.range g)
    let mdEntry : ℕ → List ℕ := fun m' ↦
      let k0 := g * S1 + m' * S2
      let relStart := if k0 < S.count c then strSelect S c k0 - strSelect S c (g * S1) else 0
      if r1IsLongMini A S c g m' then [relStart, 1, r1LocalLongMiniOff A S c g m']
      else [relStart, 0, 0]
    have hmd_chunk_eq : r1SuperMiniDirChunk A S c g = (List.range L).flatMap mdEntry := by
      dsimp only [r1SuperMiniDirChunk, mdEntry, L, S1, S2, N]
      simp only [hlong_f, Bool.false_eq_true, ↓reduceIte]
    have hmd_get : ∀ j < 3, D.miniDir.getD (3 * (ptr1G * L + m) + j) 0 =
        (mdEntry m).getD j 0 := by
      intro j hj
      have hj' : j < (mdEntry m).length := by dsimp only [mdEntry]; split_ifs <;> simpa using hj
      have hmd_e_len : ∀ k < L, (mdEntry k).length = 3 := by
        intro k _; dsimp only [mdEntry]; split_ifs <;> rfl
      obtain ⟨hin0, heq0⟩ := getElem_flatMap_const mdEntry L 3 m j hmd_e_len hm_lt hj
      have hin0' : 3 * m + j < (r1SuperMiniDirChunk A S c g).length := by
        rw [hmd_chunk_eq, Nat.mul_comm]; exact hin0
      obtain ⟨hin1, heq1⟩ := getElem_flatMap_range_eq (fun g' ↦ r1SuperMiniDirChunk A S c g')
        hg_lt hin0' hmd_off_g
      obtain ⟨hin2, heq2⟩ := getElem_flatMap_range_eq
        (fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap
          (fun g' ↦ r1SuperMiniDirChunk A S c' g'))
        hc hin1 hmd_off_c
      have hidx : 3 * (ptr1G * L + m) + j =
          3 * (((List.range c).map fun c' ↦ r1SymShortSuperCount S c').sum * L) +
          (3 * ((List.range g).countP (fun j ↦ !r1IsLongSuper S c j) * L) + (3 * m + j)) := by
        rw [hptr1G]; dsimp only [r1GlobalShortSuperIdx]; ring
      have hin2' : 3 * (((List.range c).map fun c' ↦ r1SymShortSuperCount S c').sum * L) +
          (3 * ((List.range g).countP (fun j ↦ !r1IsLongSuper S c j) * L) + (3 * m + j)) <
          D.miniDir.length := by
        rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.2.1]; exact hin2
      rw [hidx, getD_eq_getElem _ hin2', getD_eq_getElem _ hj']
      have hsub : (r1SuperMiniDirChunk A S c g)[3 * m + j]'hin0' = (mdEntry m)[j]'hj' := by
        have hcomm : 3 * m + j = m * 3 + j := by ring
        simpa [hmd_chunk_eq, hcomm] using heq0
      simpa [D, buildR1Data, ← hsub, ← heq1] using heq2
    have hrelStart : D.miniDir.getD (3 * (ptr1G * L + m)) 0 =
        strSelect S c (g * S1 + m * S2) - startG := by
      have h0 := hmd_get 0 (by omega)
      simp only [Nat.add_zero] at h0; rw [h0, hstartG]
      have hk0_in : g * S1 + m * S2 < S.count c := by omega
      dsimp only [mdEntry]; simp only [hk0_in, ↓reduceIte]; split_ifs <;> rfl
    have hstartG_le_m : startG ≤ strSelect S c (g * S1 + m * S2) := by
      rw [hstartG]; exact strSelect_mono (by omega) (by omega)
    by_cases hlm : r1IsLongMini A S c g m = true
    · have hflagM : D.miniDir.getD (3 * (ptr1G * L + m) + 1) 0 = 1 := by
        rw [hmd_get 1 (by omega)]; simp [mdEntry, hlm]
      have hptrM : D.miniDir.getD (3 * (ptr1G * L + m) + 2) 0 =
          r1LocalLongMiniOff A S c g m := by
        rw [hmd_get 2 (by omega)]; simp [mdEntry, hlm]
      simp only [eq_true hflagM, ↓reduceIte, hptrM, hptr2G]
      have hlm_len_g : ∀ c' g', (r1SuperLongMiniChunk A S c' g').length =
          r1SuperLongMiniLen A S c' g' := by
        intro c' g'; dsimp only [r1SuperLongMiniChunk, r1SuperLongMiniLen]
        split_ifs
        · rfl
        · simp [List.length_flatMap]
      have hlm_len_c : ∀ c', ((List.range (r1NumSelSuper S c')).flatMap
          (fun g' ↦ r1SuperLongMiniChunk A S c' g')).length = r1SymLongMiniLen A S c' := by
        intro c'; simp [List.length_flatMap, hlm_len_g, r1SymLongMiniLen]
      let lmEntry : ℕ → List ℕ := fun m' ↦
        (List.range (r1LongMiniLen A S c g m')).map fun r ↦
          strSelect S c (g * S1 + m' * S2 + r) - strSelect S c (g * S1)
      have hlm_chunk_eq : r1SuperLongMiniChunk A S c g = (List.range L).flatMap lmEntry := by
        dsimp only [r1SuperLongMiniChunk, lmEntry, L, S1, S2, N]
        simp only [hlong_f, Bool.false_eq_true, ↓reduceIte]
      have hrem_in : rem < (lmEntry m).length := by
        simp only [lmEntry, List.length_map, List.length_range, r1LongMiniLen, hlm, ↓reduceIte]
        change rem < min (S.count c - (g * S1 + m * S2)) S2; omega
      obtain ⟨hin0, heq0⟩ := getElem_flatMap_range_eq lmEntry
        (off := r1LocalLongMiniOff A S c g m) hm_lt hrem_in (by
          simp only [lmEntry, List.length_map, List.length_range]; rfl)
      have hin0' : r1LocalLongMiniOff A S c g m + rem < (r1SuperLongMiniChunk A S c g).length := by
        rw [hlm_chunk_eq]; exact hin0
      obtain ⟨hin1, heq1⟩ := getElem_flatMap_range_eq (fun g' ↦ r1SuperLongMiniChunk A S c g')
        (off := ((List.range g).map fun j ↦ r1SuperLongMiniLen A S c j).sum)
        hg_lt hin0' (by simp only [hlm_len_g])
      obtain ⟨hin2, heq2⟩ := getElem_flatMap_range_eq
        (fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap
          (fun g' ↦ r1SuperLongMiniChunk A S c' g'))
        (off := ((List.range c).map fun c' ↦ r1SymLongMiniLen A S c').sum)
        hc hin1 (by simp only [hlm_len_c])
      have hidx : r1GlobalLongMiniOff A S c g + r1LocalLongMiniOff A S c g m + rem =
          ((List.range c).map fun c' ↦ r1SymLongMiniLen A S c').sum +
          (((List.range g).map fun j ↦ r1SuperLongMiniLen A S c j).sum +
            (r1LocalLongMiniOff A S c g m + rem)) := by
        dsimp only [r1GlobalLongMiniOff]; omega
      have hin2' : ((List.range c).map fun c' ↦ r1SymLongMiniLen A S c').sum +
          (((List.range g).map fun j ↦ r1SuperLongMiniLen A S c j).sum +
            (r1LocalLongMiniOff A S c g m + rem)) < D.longMiniArr.length := by
        rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hin2
      rw [hidx, getD_eq_getElem _ hin2']
      have hval : D.longMiniArr[((List.range c).map fun c' ↦ r1SymLongMiniLen A S c').sum +
          (((List.range g).map fun j ↦ r1SuperLongMiniLen A S c j).sum +
            (r1LocalLongMiniOff A S c g m + rem))]'hin2' =
          strSelect S c (g * S1 + m * S2 + rem) - strSelect S c (g * S1) := by
        have hsub : (r1SuperLongMiniChunk A S c g)[r1LocalLongMiniOff A S c g m + rem]'hin0' =
            (lmEntry m)[rem]'hrem_in := by
          simpa [hlm_chunk_eq] using heq0
        have hstep : D.longMiniArr[((List.range c).map fun c' ↦ r1SymLongMiniLen A S c').sum +
            (((List.range g).map fun j ↦ r1SuperLongMiniLen A S c j).sum +
              (r1LocalLongMiniOff A S c g m + rem))]'hin2' = (lmEntry m)[rem]'hrem_in := by
          simpa [D, buildR1Data, ← hsub, ← heq1] using heq2
        rw [hstep]; simp [lmEntry]
      rw [hval, hstartG]
      have hk_eq : g * S1 + m * S2 + rem = k := by omega
      rw [hk_eq]
      have hle : strSelect S c (g * S1) ≤ strSelect S c k := strSelect_mono (by omega) hk
      omega
    · have hlm_f : r1IsLongMini A S c g m = false := by
        cases h : r1IsLongMini A S c g m <;> simp_all
      have hflagM : D.miniDir.getD (3 * (ptr1G * L + m) + 1) 0 = 0 := by
        rw [hmd_get 1 (by omega)]; simp [mdEntry, hlm_f]
      have hflagM_ne : D.miniDir.getD (3 * (ptr1G * L + m) + 1) 0 ≠ 1 := by omega
      simp only [eq_false hflagM_ne, ↓reduceIte, hrelStart]
      have hstartM_eq : startG + (strSelect S c (g * S1 + m * S2) - startG) =
          strSelect S c (g * S1 + m * S2) := by omega
      rw [hstartM_eq]
      set k0 := g * S1 + m * S2
      set startM := strSelect S c k0
      set pos := strSelect S c k
      have hk0_lt : k0 < S.count c := by omega
      have hspan_lt : r1MiniSpan S c g m < b := by
        dsimp only [r1IsLongMini] at hlm_f
        exact Nat.lt_of_not_ge (of_decide_eq_false hlm_f)
      have hpos_ge : startM ≤ pos := strSelect_mono (by omega) hk
      have hpos_lt_b : pos < startM + b := by
        have hk_le_last : k ≤ min (S.count c - 1) (k0 + S2 - 1) := by omega
        have hlast_lt : min (S.count c - 1) (k0 + S2 - 1) < S.count c := by omega
        have hpos_le : pos ≤ strSelect S c (min (S.count c - 1) (k0 + S2 - 1)) :=
          strSelect_mono hk_le_last hlast_lt
        have hspan_eq : r1MiniSpan S c g m =
            strSelect S c (min (S.count c - 1) (k0 + S2 - 1)) - startM := by
          dsimp only [r1MiniSpan, k0, startM, S1, S2, N]
          have hk0' : g * r1SelS1 S.length + m * r1SelS2 S.length < S.count c := hk0_lt
          simp only [eq_true hk0', ↓reduceIte]
        omega
      have hpos_lt_N : pos < N := strSelect_lt hk
      set q := startM / b
      set off := startM % b
      have hstartM_div : q * b + off = startM := by
        dsimp only [q, off]; rw [Nat.mul_comm, Nat.div_add_mod]
      have hoff_lt : off < b := Nat.mod_lt startM (by omega)
      have hq_lt_nB : q < r1NumBlocks A N := by
        have : q ≤ N / b := Nat.div_le_div_right (by omega)
        change q < N / b + 1; omega
      have hq_raw : q < D.rawBlocks.length := by
        rw [(buildR1Data_spec A S).2.2.1]; simp only [List.length_map, List.length_range]
        change q < r1NumBlocks A N + 1; omega
      have hq1_raw : q + 1 < D.rawBlocks.length := by
        rw [(buildR1Data_spec A S).2.2.1]; simp only [List.length_map, List.length_range]
        change q + 1 < r1NumBlocks A N + 1; omega
      obtain ⟨hblk0_lt, hunp0⟩ := r1_rawBlock_unpack hA hS (q := q)
        (by change q < r1NumBlocks A N + 1; omega)
      obtain ⟨hblk1_lt, hunp1⟩ := r1_rawBlock_unpack hA hS (q := q + 1)
        (by change q + 1 < r1NumBlocks A N + 1; omega)
      set blk0 := D.rawBlocks[q]'hq_raw
      set blk1 := D.rawBlocks[q + 1]'hq1_raw
      have hget0 : D.rawBlocks.getD q 0 = blk0 := getD_eq_getElem _ hq_raw 0
      have hget1 : D.rawBlocks.getD (q + 1) 0 = blk1 := getD_eq_getElem _ hq1_raw 0
      obtain ⟨hrB_lt, hrB_eq⟩ := r1_frRank_getElem A S hblk0_lt hc (le_of_lt hoff_lt)
      obtain ⟨hrT_lt, hrT_eq⟩ := r1_frRank_getElem A S hblk0_lt hc le_rfl
      have hrb_val : D.frRank.getD ((blk0 * A + c) * (b + 1) + off) 0 =
          ((unpackBaseA A b blk0).take off).count c := by
        rw [getD_eq_getElem _ hrB_lt]; exact hrB_eq
      have hrt_val : D.frRank.getD ((blk0 * A + c) * (b + 1) + b) 0 =
          (unpackBaseA A b blk0).count c := by
        rw [getD_eq_getElem _ hrT_lt, hrT_eq,
          List.take_of_length_le (by rw [unpackBaseA_length])]
      rw [hget0, hrb_val, hrt_val]
      set dec0 := unpackBaseA A b blk0
      set dec1 := unpackBaseA A b blk1
      have hdec0_len : dec0.length = b := unpackBaseA_length A b blk0
      have hdec1_len : dec1.length = b := unpackBaseA_length A b blk1
      -- Relate counts in `dec0` before `off` to `strRank S c startM - strRank S c (q * b)`.
      have htake_dec0 : ∀ t ≤ b, q * b + t ≤ N → dec0.take t = (S.drop (q * b)).take t := by
        intro t ht hleN
        have hqb_le : q * b ≤ S.length := by change q * b ≤ N; omega
        rw [show dec0 = ((S ++ List.replicate ((r1NumBlocks A N + 1) * b - N) 0).drop
            (q * b)).take b from hunp0]
        rw [List.take_take, Nat.min_eq_left ht, List.drop_append_of_le_length hqb_le,
          List.take_append_of_le_length (by
            simp only [List.length_drop]; change t ≤ N - q * b; omega)]
      have hrB_S : (dec0.take off).count c = k0 - strRank S c (q * b) := by
        rw [htake_dec0 off (le_of_lt hoff_lt) (by omega)]
        have h1 := strRank_add_take_drop S c (q * b) off
        rw [hstartM_div, strRank_strSelect hk0_lt] at h1
        omega
      have hqb_le_k0 : strRank S c (q * b) ≤ k0 := by
        rw [← strRank_strSelect hk0_lt]; exact strRank_mono S c (by omega)
      have hq1b_eq : (q + 1) * b = q * b + b := by ring
      by_cases hcase : pos < (q + 1) * b
      · -- `pos` lies inside block `q` at offset `p0 = pos - q * b < b`.
        set p0 := pos - q * b
        have hp0_lt : p0 < b := by omega
        have hp0_ge : off ≤ p0 := by omega
        have hqbp0 : q * b + p0 = pos := by omega
        have hdec0_p0 : dec0[p0]'(by omega) = c := by
          have htake := htake_dec0 (p0 + 1) (by omega) (by omega)
          have h1 : (dec0.take (p0 + 1))[p0]'(by simp [hdec0_len]; omega) =
              ((S.drop (q * b)).take (p0 + 1))[p0]'(by simp; omega) := by
            congr 1
          simp only [List.getElem_take, List.getElem_drop, hqbp0] at h1
          rw [h1]; exact strSelect_getElem hk
        have hrk_dec0_p0 : strRank dec0 c p0 = (dec0.take off).count c + rem := by
          dsimp only [strRank]
          rw [htake_dec0 p0 (le_of_lt hp0_lt) (by omega)]
          have h1 := strRank_add_take_drop S c (q * b) p0
          rw [hqbp0, strRank_strSelect hk] at h1
          omega
        have hrem_lt_in0 : rem < dec0.count c - (dec0.take off).count c := by
          have h1 : strRank dec0 c (p0 + 1) ≤ dec0.count c := strRank_le_count dec0 c (p0 + 1)
          have h2 : strRank dec0 c (p0 + 1) = strRank dec0 c p0 + 1 := by
            rw [strRank_add_take_drop]
            have hdrop : (dec0.drop p0).take 1 = [dec0[p0]'(by omega)] := by
              rw [List.drop_eq_getElem_cons (by omega)]; rfl
            rw [hdrop, hdec0_p0]; simp
          omega
        simp only [eq_true hrem_lt_in0, ↓reduceIte]
        have hr_lt_b : (dec0.take off).count c + rem < b := by
          have h1 : (dec0.take off).count c + rem < dec0.count c := by omega
          have h2 : dec0.count c ≤ dec0.length := List.count_le_length
          omega
        obtain ⟨hfs_lt, hfs_eq⟩ := r1_frSelect_getElem A S hblk0_lt hc hr_lt_b
        rw [getD_eq_getElem _ hfs_lt, hfs_eq]
        have hsel0 : strSelect dec0 c ((dec0.take off).count c + rem) = p0 :=
          strSelect_eq_of_rank_and_get (by omega) hdec0_p0 hrk_dec0_p0
        change q * b + strSelect dec0 c ((dec0.take off).count c + rem) = pos
        rw [hsel0]; omega
      · -- `pos` lies inside block `q + 1` at offset `p1 = pos - (q + 1) * b < b`.
        have hq1b_le_pos : (q + 1) * b ≤ pos := by omega
        have hq1b_le_N : (q + 1) * b ≤ N := by omega
        have hdec0_eq : dec0 = (S.drop (q * b)).take b := by
          have h := htake_dec0 b le_rfl (by omega)
          rwa [List.take_of_length_le (by rw [hdec0_len])] at h
        have hdec0_cnt : dec0.count c = strRank S c ((q + 1) * b) - strRank S c (q * b) := by
          rw [hdec0_eq]
          have h1 := strRank_add_take_drop S c (q * b) b
          rw [← hq1b_eq] at h1; omega
        have hq1_rk_le_k : strRank S c ((q + 1) * b) ≤ k := by
          rw [← strRank_strSelect hk]; exact strRank_mono S c hq1b_le_pos
        have hnot_lt : ¬ rem < dec0.count c - (dec0.take off).count c := by omega
        simp only [eq_false hnot_lt, ↓reduceIte, hget1]
        set p1 := pos - (q + 1) * b
        have hp1_lt : p1 < b := by omega
        have hq1bp1 : (q + 1) * b + p1 = pos := by omega
        have htake_dec1 : ∀ t ≤ b, (q + 1) * b + t ≤ N →
            dec1.take t = (S.drop ((q + 1) * b)).take t := by
          intro t ht hleN
          have hq1b_le_S : (q + 1) * b ≤ S.length := by change (q + 1) * b ≤ N; omega
          rw [show dec1 = ((S ++ List.replicate ((r1NumBlocks A N + 1) * b - N) 0).drop
              ((q + 1) * b)).take b from hunp1]
          rw [List.take_take, Nat.min_eq_left ht, List.drop_append_of_le_length hq1b_le_S,
            List.take_append_of_le_length (by
              simp only [List.length_drop]; change t ≤ N - (q + 1) * b; omega)]
        have hdec1_p1 : dec1[p1]'(by omega) = c := by
          have htake := htake_dec1 (p1 + 1) (by omega) (by omega)
          have h1 : (dec1.take (p1 + 1))[p1]'(by simp [hdec1_len]; omega) =
              ((S.drop ((q + 1) * b)).take (p1 + 1))[p1]'(by simp; omega) := by
            congr 1
          simp only [List.getElem_take, List.getElem_drop, hq1bp1] at h1
          rw [h1]; exact strSelect_getElem hk
        have hrk_dec1_p1 : strRank dec1 c p1 = rem - (dec0.count c - (dec0.take off).count c) := by
          dsimp only [strRank]
          rw [htake_dec1 p1 (le_of_lt hp1_lt) (by omega)]
          have h1 := strRank_add_take_drop S c ((q + 1) * b) p1
          rw [hq1bp1, strRank_strSelect hk] at h1
          have hmono1 : strRank S c (q * b) ≤ strRank S c ((q + 1) * b) :=
            strRank_mono S c (by omega)
          have hk0_le_q1 : k0 ≤ strRank S c ((q + 1) * b) := by
            rw [← strRank_strSelect hk0_lt]; exact strRank_mono S c (by omega)
          have hk_eq : k0 + rem = k := by omega
          omega
        have hr1_lt_b : rem - (dec0.count c - (dec0.take off).count c) < b := by
          rw [← hrk_dec1_p1]
          have := strRank_le_length dec1 c p1
          omega
        obtain ⟨hfs_lt, hfs_eq⟩ := r1_frSelect_getElem A S hblk1_lt hc hr1_lt_b
        rw [getD_eq_getElem _ hfs_lt, hfs_eq]
        have hsel1 : strSelect dec1 c (rem - (dec0.count c - (dec0.take off).count c)) = p1 :=
          strSelect_eq_of_rank_and_get (by omega) hdec1_p1 hrk_dec1_p1
        change (q + 1) * b + strSelect dec1 c (rem - (dec0.count c - (dec0.take off).count c)) = pos
        rw [hsel1]; omega

/-! ### Semantic Characterization Equations for Regime 1 Parameters and Helpers -/

theorem strRank_eq (S : List ℕ) (c i : ℕ) : strRank S c i = (S.take i).count c := rfl

theorem symBits_eq (S : List ℕ) (c : ℕ) : symBits S c = S.map (· == c) := rfl

theorem r1L2_eq (N : ℕ) : r1L2 N = max 1 (Nat.log 2 (r1L N)) := rfl

theorem r1BlockSize_eq (A N : ℕ) :
    r1BlockSize A N = max 1 (r1L N / (4 * bitWidth A)) := rfl

theorem r1BlockWidth_eq (A N : ℕ) :
    r1BlockWidth A N = bitWidth (A ^ r1BlockSize A N - 1) := rfl

theorem r1RankSuperK_eq (N : ℕ) : r1RankSuperK N = r1L N ^ 2 := rfl

theorem r1RankSuperSize_eq (A N : ℕ) :
    r1RankSuperSize A N = r1RankSuperK N * r1BlockSize A N := rfl

theorem r1NumBlocks_eq (A N : ℕ) : r1NumBlocks A N = N / r1BlockSize A N + 1 := rfl

theorem r1NumRankSupers_eq (A N : ℕ) :
    r1NumRankSupers A N = N / r1RankSuperSize A N + 1 := rfl

theorem r1SelS2_eq (N : ℕ) : r1SelS2 N = r1L2 N ^ 2 := rfl

theorem r1SelS1_eq (N : ℕ) : r1SelS1 N = r1L N * r1SelS2 N := rfl

theorem r1SelT1_eq (N : ℕ) : r1SelT1 N = r1L N ^ 2 * r1SelS1 N := rfl

theorem r1PtrWidth_eq (A N : ℕ) : r1PtrWidth A N = bitWidth (N + A * r1L N + 2) := rfl

theorem r1NumSelSuper_eq (S : List ℕ) (c : ℕ) :
    r1NumSelSuper S c =
      if S.count c = 0 then 0 else (S.count c - 1) / r1SelS1 S.length + 1 := rfl

theorem r1SuperSpan_eq (S : List ℕ) (c g : ℕ) :
    r1SuperSpan S c g =
      if g * r1SelS1 S.length < S.count c then
        strSelect S c (min (S.count c - 1) ((g + 1) * r1SelS1 S.length - 1)) -
          strSelect S c (g * r1SelS1 S.length)
      else 0 := rfl

theorem r1IsLongSuper_eq (S : List ℕ) (c g : ℕ) :
    r1IsLongSuper S c g = decide (r1SelT1 S.length ≤ r1SuperSpan S c g) := rfl

theorem r1LongSuperLen_eq (S : List ℕ) (c g : ℕ) :
    r1LongSuperLen S c g =
      if r1IsLongSuper S c g then
        min (S.count c - g * r1SelS1 S.length) (r1SelS1 S.length)
      else 0 := rfl

theorem r1MiniSpan_eq (S : List ℕ) (c g m : ℕ) :
    r1MiniSpan S c g m =
      let k0 := g * r1SelS1 S.length + m * r1SelS2 S.length
      if k0 < S.count c then
        strSelect S c (min (S.count c - 1) (k0 + r1SelS2 S.length - 1)) - strSelect S c k0
      else 0 := rfl

theorem r1IsLongMini_eq (A : ℕ) (S : List ℕ) (c g m : ℕ) :
    r1IsLongMini A S c g m = decide (r1BlockSize A S.length ≤ r1MiniSpan S c g m) := rfl

theorem r1LongMiniLen_eq (A : ℕ) (S : List ℕ) (c g m : ℕ) :
    r1LongMiniLen A S c g m =
      let k0 := g * r1SelS1 S.length + m * r1SelS2 S.length
      if r1IsLongMini A S c g m then min (S.count c - k0) (r1SelS2 S.length) else 0 := rfl

theorem r1SuperLongMiniLen_eq (A : ℕ) (S : List ℕ) (c g : ℕ) :
    r1SuperLongMiniLen A S c g =
      if r1IsLongSuper S c g then 0
      else ((List.range (r1L S.length)).map fun m ↦ r1LongMiniLen A S c g m).sum := rfl

theorem r1SymLongSuperLen_eq (S : List ℕ) (c : ℕ) :
    r1SymLongSuperLen S c =
      ((List.range (r1NumSelSuper S c)).map fun g ↦ r1LongSuperLen S c g).sum := rfl

theorem r1SymShortSuperCount_eq (S : List ℕ) (c : ℕ) :
    r1SymShortSuperCount S c =
      (List.range (r1NumSelSuper S c)).countP fun g ↦ !r1IsLongSuper S c g := rfl

theorem r1SymLongMiniLen_eq (A : ℕ) (S : List ℕ) (c : ℕ) :
    r1SymLongMiniLen A S c =
      ((List.range (r1NumSelSuper S c)).map fun g ↦ r1SuperLongMiniLen A S c g).sum := rfl

theorem r1CSuperBase_eq (S : List ℕ) (c : ℕ) :
    r1CSuperBase S c = ((List.range c).map fun c' ↦ r1NumSelSuper S c').sum := rfl

theorem r1GlobalLongSuperOff_eq (S : List ℕ) (c g : ℕ) :
    r1GlobalLongSuperOff S c g =
      ((List.range c).map fun c' ↦ r1SymLongSuperLen S c').sum +
      ((List.range g).map fun j ↦ r1LongSuperLen S c j).sum := rfl

theorem r1GlobalShortSuperIdx_eq (S : List ℕ) (c g : ℕ) :
    r1GlobalShortSuperIdx S c g =
      ((List.range c).map fun c' ↦ r1SymShortSuperCount S c').sum +
      (List.range g).countP (fun j ↦ !r1IsLongSuper S c j) := rfl

theorem r1GlobalLongMiniOff_eq (A : ℕ) (S : List ℕ) (c g : ℕ) :
    r1GlobalLongMiniOff A S c g =
      ((List.range c).map fun c' ↦ r1SymLongMiniLen A S c').sum +
      ((List.range g).map fun j ↦ r1SuperLongMiniLen A S c j).sum := rfl

theorem r1LocalLongMiniOff_eq (A : ℕ) (S : List ℕ) (c g m : ℕ) :
    r1LocalLongMiniOff A S c g m =
      ((List.range m).map fun j ↦ r1LongMiniLen A S c g j).sum := rfl

theorem r1LongSuperChunk_eq (S : List ℕ) (c g : ℕ) :
    r1LongSuperChunk S c g =
      (List.range (r1LongSuperLen S c g)).map fun r ↦
        strSelect S c (g * r1SelS1 S.length + r) := rfl

theorem r1SuperDirEntry_eq (A : ℕ) (S : List ℕ) (c g : ℕ) :
    r1SuperDirEntry A S c g =
      let startG := strSelect S c (g * r1SelS1 S.length)
      if r1IsLongSuper S c g then [startG, 1, r1GlobalLongSuperOff S c g, 0]
      else [startG, 0, r1GlobalShortSuperIdx S c g, r1GlobalLongMiniOff A S c g] := rfl

theorem r1SuperMiniDirChunk_eq (A : ℕ) (S : List ℕ) (c g : ℕ) :
    r1SuperMiniDirChunk A S c g =
      let L := r1L S.length
      let S1 := r1SelS1 S.length
      let S2 := r1SelS2 S.length
      let startG := strSelect S c (g * S1)
      if r1IsLongSuper S c g then []
      else (List.range L).flatMap fun m ↦
        let k0 := g * S1 + m * S2
        let relStart := if k0 < S.count c then strSelect S c k0 - startG else 0
        if r1IsLongMini A S c g m then
          [relStart, 1, r1LocalLongMiniOff A S c g m]
        else [relStart, 0, 0] := rfl

theorem r1SuperLongMiniChunk_eq (A : ℕ) (S : List ℕ) (c g : ℕ) :
    r1SuperLongMiniChunk A S c g =
      let L := r1L S.length
      let S1 := r1SelS1 S.length
      let S2 := r1SelS2 S.length
      let startG := strSelect S c (g * S1)
      if r1IsLongSuper S c g then []
      else (List.range L).flatMap fun m ↦
        (List.range (r1LongMiniLen A S c g m)).map fun r ↦
          strSelect S c (g * S1 + m * S2 + r) - startG := rfl

end

end Papers.arxiv_2311_02427
