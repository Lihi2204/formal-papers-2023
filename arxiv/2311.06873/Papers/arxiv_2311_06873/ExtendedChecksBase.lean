module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06873.Defs

/-!
# Fast Dynamic Programming Definitions for Primorial Gap Coefficients

Bit-packed SIMD and binary-trie dynamic programming algorithm `dpEvenGapCoeff` for evaluating
`evenGapCoeff a j` across larger `a`, together with specification helpers used to prove its exact
equivalence to `evenGapCoeff`.

All definitions are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

@[expose] public section

/-- Binary trie storing SIMD-packed low-bit count buckets indexed by high-bit masks. -/
inductive HTrie : Type
  | empty : HTrie
  | leaf (val : ℕ) : HTrie
  | node (z o : HTrie) : HTrie

/-- Scale every leaf bucket of an `HTrie` by `m`. -/
def HTrie.scale (m : ℕ) : HTrie → HTrie
  | .empty => .empty
  | .leaf v => .leaf (m * v)
  | .node z o => .node (z.scale m) (o.scale m)

/-- Scale every leaf bucket of an `HTrie` by `m`, handling `0` and `1` directly. -/
def HTrie.scaleCheck (m : ℕ) (t : HTrie) : HTrie :=
  if m == 0 then .empty else if m == 1 then t else t.scale m

/-- Pointwise sum of two `HTrie`s of matching depth. -/
def HTrie.merge : HTrie → HTrie → HTrie
  | .empty, t₂ => t₂
  | t₁, .empty => t₁
  | .leaf v₁, .leaf v₂ => .leaf (v₁ + v₂)
  | .node z₁ o₁, .node z₂ o₂ => .node (z₁.merge z₂) (o₁.merge o₂)
  | t₁, _ => t₁

/-- Auxiliary doubling builder for periodic SIMD bit-clear masks. -/
def buildSimdMaskAux (stepShift : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => buildSimdMaskAux (stepShift * 2) n (acc ||| (acc <<< stepShift))

/-- Shift-and-mask specification for collapsing bit `b` across `2 ^ L` slots of width `W`. -/
def makeBitClearSpec (L W b : ℕ) : ℕ × ℕ :=
  let sh := W * (2 ^ b)
  let block := (1 <<< sh) - 1
  let mask := buildSimdMaskAux (sh * 2) (L - 1 - b) block
  (sh, mask)

/-- Extract the active SIMD bit-clear operations corresponding to set bits of `loCm`. -/
def extractBitSpecsAux : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | sp :: rest, loCm =>
    let tl := extractBitSpecsAux rest (loCm / 2)
    if loCm % 2 == 1 then sp :: tl else tl

/-- Insert or accumulate multiplicity for a low-bit mask `cm`. -/
def insertLoGroup (cm : ℕ) (sp : List (ℕ × ℕ)) :
    List (ℕ × ℕ × List (ℕ × ℕ)) → List (ℕ × ℕ × List (ℕ × ℕ))
  | [] => [(cm, 1, sp)]
  | (cm', mult, sp') :: rest =>
    if cm == cm' then (cm', mult + 1, sp') :: rest
    else (cm', mult, sp') :: insertLoGroup cm sp rest

/-- Group identical low-bit masks with their multiplicities. -/
def groupLoCmsAux :
    List (ℕ × List (ℕ × ℕ)) → List (ℕ × ℕ × List (ℕ × ℕ)) → List (ℕ × List (ℕ × ℕ))
  | [], acc => acc.map (fun x ↦ (x.2.1, x.2.2))
  | (cm, sp) :: rest, acc => groupLoCmsAux rest (insertLoGroup cm sp acc)

/-- Compiled transition plan for applying one prime's valid split masks to an `HTrie`. -/
inductive HPlanTree : Type
  | done (extraMul : ℕ) : HPlanTree
  | leaf (k0 : ℕ) (groups : List (ℕ × List (ℕ × ℕ))) : HPlanTree
  | node (k0 : ℕ) (hasC1 : Bool) (p0 p01 p1 : HPlanTree) : HPlanTree

/-- Result of splitting `(hi, lo)` mask pairs at the least significant bit of `hi`. -/
structure HSplitRes where
  /-- Multiplicity of `(0, 0)` pairs at this level. -/
  k0 : ℕ
  /-- Pairs routed along the `0`-bit branch. -/
  c0 : List (ℕ × ℕ)
  /-- Pairs routed along the `1`-bit branch. -/
  c1 : List (ℕ × ℕ)
  /-- Combined pairs routed along the `0`-or-`1` branch. -/
  c01 : List (ℕ × ℕ)

/-- Partition `(hi, lo)` mask pairs at one bit of `hi`. -/
def splitHLevelAux :
    ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → HSplitRes
  | k0, c0, c1, c01, [] => ⟨k0, c0, c1, c01⟩
  | k0, c0, c1, c01, (hi, lo) :: cms =>
    if hi == 0 && lo == 0 then
      splitHLevelAux (k0 + 1) c0 c1 c01 cms
    else
      let hi' := hi / 2
      if hi % 2 == 1 then
        splitHLevelAux k0 c0 ((hi', lo) :: c1) ((hi', lo) :: c01) cms
      else
        splitHLevelAux k0 ((hi', lo) :: c0) c1 ((hi', lo) :: c01) cms

/-- Check whether all `(hi, lo)` mask pairs in a list are `(0, 0)`. -/
def allZeroPairs : List (ℕ × ℕ) → Bool
  | [] => true
  | (hi, lo) :: rest => hi == 0 && lo == 0 && allZeroPairs rest

/-- Recursively compile a `HPlanTree` of depth `n` for `(hi, lo)` mask pairs. -/
def buildHPlanTree (specs : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → HPlanTree
  | 0, cms =>
    if allZeroPairs cms then .done cms.length
    else
      let zeros := (cms.filter (fun p ↦ p.2 == 0)).length
      let nonzeros := (cms.filter (fun p ↦ p.2 != 0)).map
        (fun p ↦ (p.2, extractBitSpecsAux specs p.2))
      .leaf zeros (groupLoCmsAux nonzeros [])
  | n + 1, cms =>
    if allZeroPairs cms then .done cms.length
    else
      match splitHLevelAux 0 [] [] [] cms with
      | ⟨k0, c0, c1, c01⟩ =>
        let p0 := buildHPlanTree specs n c0
        if c1.isEmpty then
          .node k0 false p0 p0 (.done 0)
        else
          .node k0 true p0 (buildHPlanTree specs n c01) (buildHPlanTree specs n c1)

/-- Apply a list of SIMD bit-clear operations to a packed slot word `s`. -/
def clearSimdBits (s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => s
  | (sh, mask) :: rest =>
    let s0 := s &&& mask
    clearSimdBits (s0 + ((s - s0) >>> sh)) rest

/-- Evaluate grouped low-bit mask transitions on a packed slot word `s`. -/
def evalLeafGroups (s : ℕ) : List (ℕ × List (ℕ × ℕ)) → ℕ → ℕ
  | [], acc => acc
  | (mult, bitSpecs) :: rest, acc =>
    let term := clearSimdBits s bitSpecs
    let scaled := if mult == 1 then term else mult * term
    let nextAcc := if acc == 0 then scaled else acc + scaled
    evalLeafGroups s rest nextAcc

/-- Advance an `HTrie` by one compiled prime transition plan `HPlanTree`. -/
def HTrie.step : HPlanTree → ℕ → HTrie → HTrie
  | _, _, .empty => .empty
  | .done extraMul, baseMul, t => t.scaleCheck (baseMul + extraMul)
  | .leaf k0 groups, baseMul, .leaf s =>
    let tot := baseMul + k0
    let initAcc := if tot == 0 then 0 else if tot == 1 then s else tot * s
    let res := evalLeafGroups s groups initAcc
    if res == 0 then .empty else .leaf res
  | .node k0 hasC1 p0 p01 p1, baseMul, .node z o =>
    let nb := baseMul + k0
    let oPart := HTrie.step p0 nb o
    let zPart :=
      if hasC1 then (HTrie.step p01 nb z).merge (HTrie.step p1 0 o)
      else HTrie.step p0 nb z
    match zPart, oPart with
    | .empty, .empty => .empty
    | _, _ => .node zPart oPart
  | _, _, t => t

/-- Auxiliary builder for the bitmask of interior offsets `2, 4, ..., 2 * (a - 1)` cleared by
residue `r` modulo `q`. -/
def clearedMaskAux (q r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, m2, p2 =>
    (if (r + m2) % q == 0 then p2 else 0) + clearedMaskAux q r n (m2 + 2) (p2 * 2)

/-- Bitmask of indices `i < a - 1` where `q ∣ r + 2 * (i + 1)`. -/
def clearedMask (a q r : ℕ) : ℕ :=
  clearedMaskAux q r (a - 1) 2 1

/-- Valid `(hiCm, loCm)` cleared-mask pairs modulo `q` for residues `r` coprime to `q` with
`r + 2 * a` coprime to `q`. -/
def validSplitMasks (a powK q : ℕ) : List (ℕ × ℕ) :=
  ((List.range q).filter fun r ↦ r % q != 0 && (r + 2 * a) % q != 0).map
    fun r ↦
      let cm := clearedMask a q r
      (cm % powK, cm / powK)

/-- Initialize an `HTrie` of depth `n` with a single leaf `v` at the all-ones high mask. -/
def initHTrie : ℕ → ℕ → HTrie
  | 0, v => .leaf v
  | n + 1, v => .node .empty (initHTrie n v)

/-- Pointwise addition of two `List ℕ`s, padding the shorter list with `0`. -/
def zipAddLists : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAddLists xs ys

/-- Collect leaf words of an `HTrie` grouped by the Hamming weight of their high-bit index. -/
def collectByHiOnes : HTrie → List ℕ
  | .empty => []
  | .leaf s => [s]
  | .node z o =>
    let zl := collectByHiOnes z
    let ol := collectByHiOnes o
    match ol with
    | [] => zl
    | _ => zipAddLists zl (0 :: ol)

/-- 4-bit popcount lookup table. -/
def popcount4 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | _ => 0

/-- Fuel-bounded popcount using 4-bit nibbles. -/
def popcountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 then 0 else popcount4 (n % 16) + popcountAux fuel (n / 16)

/-- Compiled plan for fusing the final prime's transition with high-bit popcount projection. -/
structure LastPrimePlan where
  /-- Count of `(0, 0)` split pairs. -/
  zeroCnt : ℕ
  /-- High-bit masks with zero low-bit mask. -/
  hiOnly : List ℕ
  /-- Grouped low-bit masks with zero high-bit mask. -/
  loOnly : List (ℕ × List (ℕ × ℕ))
  /-- Pairs having nonzero high-bit and low-bit masks. -/
  both : List (ℕ × List (ℕ × ℕ))

/-- Partition the final prime's `(hi, lo)` split masks into zero, hi-only, lo-only, and both. -/
def buildLastPrimePlan (specs : List (ℕ × ℕ)) (splits : List (ℕ × ℕ)) :
    LastPrimePlan :=
  let zeroCnt := (splits.filter (fun p ↦ p.1 == 0 && p.2 == 0)).length
  let hiOnly := (splits.filter (fun p ↦ p.1 != 0 && p.2 == 0)).map Prod.fst
  let loRaw := (splits.filter (fun p ↦ p.1 == 0 && p.2 != 0)).map
    (fun p ↦ (p.2, extractBitSpecsAux specs p.2))
  let both := (splits.filter (fun p ↦ p.1 != 0 && p.2 != 0)).map
    (fun p ↦ (p.1, extractBitSpecsAux specs p.2))
  ⟨zeroCnt, hiOnly, groupLoCmsAux loRaw [], both⟩

/-- Add `v` at index `n` of a `List ℕ`, extending with `0` if needed. -/
def addAtIdx : ℕ → ℕ → List ℕ → List ℕ
  | _, 0, acc => acc
  | 0, v, [] => [v]
  | 0, v, x :: xs => (x + v) :: xs
  | n + 1, v, [] => 0 :: addAtIdx n v []
  | n + 1, v, x :: xs => x :: addAtIdx n v xs

/-- Count hi-only mask transitions into high-bit popcount buckets. -/
def countHiTargets (fuel hiMask hiOnes : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | hi :: rest, acc =>
    let hit := hiMask &&& hi
    let tgt := if hit == 0 then hiOnes else hiOnes - popcountAux fuel hit
    countHiTargets fuel hiMask hiOnes rest (addAtIdx tgt 1 acc)

/-- Scale each entry of a `List ℕ` by `s`. -/
def scaleListNat (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => (if c == 0 then 0 else if c == 1 then s else c * s) :: scaleListNat s cs

/-- Accumulate `both` `(hiCm, bitSpecs)` transitions for a leaf word `s`. -/
def addBothLeaves (fuel s hiMask hiOnes : ℕ) :
    List (ℕ × List (ℕ × ℕ)) → List ℕ → List ℕ
  | [], acc => acc
  | (hi, bitSpecs) :: rest, acc =>
    let hit := hiMask &&& hi
    let tgt := if hit == 0 then hiOnes else hiOnes - popcountAux fuel hit
    addBothLeaves fuel s hiMask hiOnes rest (addAtIdx tgt (clearSimdBits s bitSpecs) acc)

/-- Project an `HTrie` onto high-bit popcount buckets while applying `LastPrimePlan`. -/
def applyLastPrimeTree (fuel : ℕ) (lp : LastPrimePlan) (hiMask p2 hiOnes : ℕ) :
    HTrie → List ℕ
  | .empty => []
  | .leaf s =>
    let cnts0 := if lp.zeroCnt == 0 then [] else addAtIdx hiOnes lp.zeroCnt []
    let cnts1 := countHiTargets fuel hiMask hiOnes lp.hiOnly cnts0
    let scaled := scaleListNat s cnts1
    addBothLeaves fuel s hiMask hiOnes lp.both scaled
  | .node z o =>
    let zl := applyLastPrimeTree fuel lp hiMask (p2 * 2) hiOnes z
    let ol := applyLastPrimeTree fuel lp (hiMask + p2) (p2 * 2) (hiOnes + 1) o
    zipAddLists zl ol

/-- Collapse `2 ^ L` SIMD slots of width `W` in `cur` into `L + 1` popcount slots. -/
def collapseSimdHist (W : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], cur => cur
  | (sh, mask) :: rest, cur =>
    let evenPart := cur &&& mask
    let oddPart := (cur - evenPart) >>> sh
    collapseSimdHist W rest (evenPart + (oddPart <<< W))

/-- Unpack `n` SIMD slots of width `W` from `packed` and add into `acc`. -/
def addPackedBuckets (W slotMask : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | n + 1, packed, acc =>
    if packed == 0 then acc
    else
      let v := packed &&& slotMask
      let acc' := if v == 0 then acc else acc.set 0 (acc.headD 0 + v)
      match acc' with
      | [] => []
      | h :: t => h :: addPackedBuckets W slotMask n (packed >>> W) t

/-- Merge collapsed SIMD popcount words across high-bit popcount offsets into a length-`a`
histogram. -/
def mergeCollapsedAtOffset (W slotMask L : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc
  | off, packed :: rest, acc =>
    let acc' :=
      if packed == 0 then acc
      else
        let pre := acc.take off
        let post := addPackedBuckets W slotMask (L + 1) packed (acc.drop off)
        pre ++ post
    mergeCollapsedAtOffset W slotMask L (off + 1) rest acc'

/-- Sorted list of odd primes at most `a`. -/
def oddPrimesLE (a : ℕ) : List ℕ :=
  (List.range (a + 1)).filter fun q ↦ 3 ≤ q ∧ Nat.Prime q

/-- Slot bit-width `W` chosen for parameter `a` so no bucket ever overflows `2 ^ W`. -/
def bucketWidth (a : ℕ) : ℕ :=
  if a ≤ 16 then 12
  else if a ≤ 22 then 20
  else if a ≤ 25 then 24
  else 2 * a + 2

/-- Precomputed bit-clear specifications for `(L, W) = (14, 12)`. -/
def specs14_12 : List (ℕ × ℕ) :=
  (List.range 14).map (makeBitClearSpec 14 12)

/-- Precomputed bit-clear specifications for `(L, W) = (14, 20)`. -/
def specs14_20 : List (ℕ × ℕ) :=
  (List.range 14).map (makeBitClearSpec 14 20)

/-- Precomputed bit-clear specifications for `(L, W) = (14, 24)`. -/
def specs14_24 : List (ℕ × ℕ) :=
  (List.range 14).map (makeBitClearSpec 14 24)

/-- Bit-clear specifications for `(L, W)`. -/
def getBitSpecs (L W : ℕ) : List (ℕ × ℕ) :=
  if L == 14 then
    if W == 12 then specs14_12
    else if W == 20 then specs14_20
    else if W == 24 then specs14_24
    else (List.range 14).map (makeBitClearSpec 14 W)
  else (List.range L).map (makeBitClearSpec L W)

/-- Histogram of surviving interior-offset counts over valid residues modulo `subPrimorial a`. -/
def dpEvenGapHist (a : ℕ) : List ℕ :=
  let L := min (a - 1) 14
  let K := (a - 1) - L
  let W := bucketWidth a
  let specs := getBitSpecs L W
  let powK := 2 ^ K
  let initVal := 1 <<< (W * (2 ^ L - 1))
  let initT := initHTrie K initVal
  let byHi :=
    match (oddPrimesLE a).reverse with
    | [] => collectByHiOnes initT
    | qLast :: revInit =>
      let midT := revInit.reverse.foldl
        (fun st q ↦ HTrie.step (buildHPlanTree specs K (validSplitMasks a powK q)) 0 st) initT
      let lp := buildLastPrimePlan specs (validSplitMasks a powK qLast)
      let fuel := (K + 3) / 4
      let hiPart := applyLastPrimeTree fuel lp 0 1 0 midT
      if lp.loOnly.isEmpty then hiPart
      else
        let preByHi := collectByHiOnes midT
        let loPart := preByHi.map (fun acc ↦ if acc == 0 then 0 else evalLeafGroups acc lp.loOnly 0)
        zipAddLists hiPart loPart
  let collapsed := byHi.map (collapseSimdHist W specs)
  let slotMask := (1 <<< W) - 1
  mergeCollapsedAtOffset W slotMask L 0 collapsed (List.replicate a 0)

/-- Entrywise difference of two `List ℤ`s. -/
def subIntLists : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subIntLists xs ys

/-- Advance an alternating Pascal row `[(-1)^j * C(p, j)]` to `p + 1`. -/
def nextAltPascalRow (row : List ℤ) : List ℤ :=
  subIntLists (row ++ [0]) (0 :: row)

/-- Accumulate `c * row` into `acc`. -/
def addCoeffRow (c : ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | acc, [] => acc
  | x :: xs, r :: rs => (x + c * r) :: addCoeffRow c xs rs

/-- Convert a popcount histogram into alternating binomial coefficients. -/
def coeffsFromHistAux (row acc : List ℤ) : List ℕ → List ℤ
  | [] => acc
  | c :: cs =>
    let acc' := if c == 0 then acc else addCoeffRow (c : ℤ) acc row
    coeffsFromHistAux (nextAltPascalRow row) acc' cs

/-- Dynamic programming list of `[dpEvenGapCoeff a 0, ..., dpEvenGapCoeff a (a - 1)]`. -/
def dpEvenGapCoeffs (a : ℕ) : List ℤ :=
  coeffsFromHistAux [1] (List.replicate a 0) (dpEvenGapHist a)

/-- Dynamic programming evaluation of `evenGapCoeff a j`. -/
def dpEvenGapCoeff (a j : ℕ) : ℤ :=
  (dpEvenGapCoeffs a).getD j 0

end

public section

/-! ### Semantic specification helpers for `dpEvenGapCoeff` correctness -/

/-- Extract the `W`-bit count stored in slot `lo` of `s`. -/
def slotGet (W s lo : ℕ) : ℕ :=
  (s >>> (W * lo)) % 2 ^ W

/-- Well-formedness invariant for an `HTrie` of depth `k` with `2 ^ L` slots of width `W`. -/
def TrieWF (L W : ℕ) : ℕ → HTrie → Prop
  | 0, .empty => True
  | 0, .leaf s => s < 2 ^ (W * 2 ^ L)
  | 0, .node _ _ => False
  | _ + 1, .empty => True
  | _ + 1, .leaf _ => False
  | k + 1, .node z o => TrieWF L W k z ∧ TrieWF L W k o

/-- Read the count stored at `(hi, lo)` in an `HTrie` of depth `k`. -/
def trieGet (W : ℕ) : ℕ → HTrie → ℕ → ℕ → ℕ
  | _, .empty, _, _ => 0
  | 0, .leaf s, _, lo => slotGet W s lo
  | 0, .node _ _, _, _ => 0
  | _ + 1, .leaf _, _, _ => 0
  | k + 1, .node z o, hi, lo =>
    if hi % 2 == 0 then trieGet W k z (hi / 2) lo else trieGet W k o (hi / 2) lo

/-- Total mass stored across all `(hi, lo)` entries of an `HTrie` of depth `k`. -/
def trieMass (L W : ℕ) : ℕ → HTrie → ℕ
  | 0, .empty => 0
  | 0, .leaf s => ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo
  | 0, .node _ _ => 0
  | _ + 1, .empty => 0
  | _ + 1, .leaf _ => 0
  | k + 1, .node z o => trieMass L W k z + trieMass L W k o

/-! ### Definitional and equation API lemmas -/

theorem HTrie.scale_empty (m : ℕ) : HTrie.scale m .empty = .empty := rfl
theorem HTrie.scale_leaf (m v : ℕ) : HTrie.scale m (.leaf v) = .leaf (m * v) := rfl
theorem HTrie.scale_node (m : ℕ) (z o : HTrie) :
    HTrie.scale m (.node z o) = .node (z.scale m) (o.scale m) := rfl

theorem HTrie.scaleCheck_def (m : ℕ) (t : HTrie) :
    HTrie.scaleCheck m t = if m == 0 then .empty else if m == 1 then t else t.scale m := rfl

theorem HTrie.merge_empty_left (t : HTrie) : HTrie.merge .empty t = t := rfl
theorem HTrie.merge_empty_right (t : HTrie) : HTrie.merge t .empty = t := by cases t <;> rfl
theorem HTrie.merge_leaf_leaf (v₁ v₂ : ℕ) :
    HTrie.merge (.leaf v₁) (.leaf v₂) = .leaf (v₁ + v₂) := rfl
theorem HTrie.merge_node_node (z₁ o₁ z₂ o₂ : HTrie) :
    HTrie.merge (.node z₁ o₁) (.node z₂ o₂) = .node (z₁.merge z₂) (o₁.merge o₂) := rfl

theorem buildSimdMaskAux_zero (stepShift acc : ℕ) :
    buildSimdMaskAux stepShift 0 acc = acc := rfl
theorem buildSimdMaskAux_succ (stepShift n acc : ℕ) :
    buildSimdMaskAux stepShift (n + 1) acc =
      buildSimdMaskAux (stepShift * 2) n (acc ||| (acc <<< stepShift)) := rfl

theorem makeBitClearSpec_def (L W b : ℕ) :
    makeBitClearSpec L W b =
      (W * (2 ^ b),
        buildSimdMaskAux ((W * (2 ^ b)) * 2) (L - 1 - b) ((1 <<< (W * (2 ^ b))) - 1)) := rfl

theorem extractBitSpecsAux_nil (loCm : ℕ) : extractBitSpecsAux [] loCm = [] := rfl
theorem extractBitSpecsAux_cons (sp : ℕ × ℕ) (rest : List (ℕ × ℕ)) (loCm : ℕ) :
    extractBitSpecsAux (sp :: rest) loCm =
      let tl := extractBitSpecsAux rest (loCm / 2)
      if loCm % 2 == 1 then sp :: tl else tl := rfl

theorem insertLoGroup_nil (cm : ℕ) (sp : List (ℕ × ℕ)) :
    insertLoGroup cm sp [] = [(cm, 1, sp)] := rfl
theorem insertLoGroup_cons (cm : ℕ) (sp : List (ℕ × ℕ)) (cm' mult : ℕ) (sp' : List (ℕ × ℕ))
    (rest : List (ℕ × ℕ × List (ℕ × ℕ))) :
    insertLoGroup cm sp ((cm', mult, sp') :: rest) =
      if cm == cm' then (cm', mult + 1, sp') :: rest
      else (cm', mult, sp') :: insertLoGroup cm sp rest := rfl

theorem groupLoCmsAux_nil (acc : List (ℕ × ℕ × List (ℕ × ℕ))) :
    groupLoCmsAux [] acc = acc.map (fun x ↦ (x.2.1, x.2.2)) := rfl
theorem groupLoCmsAux_cons (cm : ℕ) (sp : List (ℕ × ℕ)) (rest : List (ℕ × List (ℕ × ℕ)))
    (acc : List (ℕ × ℕ × List (ℕ × ℕ))) :
    groupLoCmsAux ((cm, sp) :: rest) acc = groupLoCmsAux rest (insertLoGroup cm sp acc) := rfl

theorem splitHLevelAux_nil (k0 : ℕ) (c0 c1 c01 : List (ℕ × ℕ)) :
    splitHLevelAux k0 c0 c1 c01 [] = ⟨k0, c0, c1, c01⟩ := rfl
theorem splitHLevelAux_cons (k0 : ℕ) (c0 c1 c01 : List (ℕ × ℕ)) (hi lo : ℕ)
    (cms : List (ℕ × ℕ)) :
    splitHLevelAux k0 c0 c1 c01 ((hi, lo) :: cms) =
      if hi == 0 && lo == 0 then
        splitHLevelAux (k0 + 1) c0 c1 c01 cms
      else
        let hi' := hi / 2
        if hi % 2 == 1 then
          splitHLevelAux k0 c0 ((hi', lo) :: c1) ((hi', lo) :: c01) cms
        else
          splitHLevelAux k0 ((hi', lo) :: c0) c1 ((hi', lo) :: c01) cms := rfl

theorem allZeroPairs_nil : allZeroPairs [] = true := rfl
theorem allZeroPairs_cons (hi lo : ℕ) (rest : List (ℕ × ℕ)) :
    allZeroPairs ((hi, lo) :: rest) = (hi == 0 && lo == 0 && allZeroPairs rest) := rfl

theorem buildHPlanTree_zero (specs cms : List (ℕ × ℕ)) :
    buildHPlanTree specs 0 cms =
      if allZeroPairs cms then .done cms.length
      else
        let zeros := (cms.filter (fun p ↦ p.2 == 0)).length
        let nonzeros := (cms.filter (fun p ↦ p.2 != 0)).map
          (fun p ↦ (p.2, extractBitSpecsAux specs p.2))
        .leaf zeros (groupLoCmsAux nonzeros []) := rfl
theorem buildHPlanTree_succ (specs : List (ℕ × ℕ)) (n : ℕ) (cms : List (ℕ × ℕ)) :
    buildHPlanTree specs (n + 1) cms =
      if allZeroPairs cms then .done cms.length
      else
        match splitHLevelAux 0 [] [] [] cms with
        | ⟨k0, c0, c1, c01⟩ =>
          let p0 := buildHPlanTree specs n c0
          if c1.isEmpty then
            .node k0 false p0 p0 (.done 0)
          else
            .node k0 true p0 (buildHPlanTree specs n c01) (buildHPlanTree specs n c1) := rfl

theorem clearSimdBits_nil (s : ℕ) : clearSimdBits s [] = s := rfl
theorem clearSimdBits_cons (s sh mask : ℕ) (rest : List (ℕ × ℕ)) :
    clearSimdBits s ((sh, mask) :: rest) =
      clearSimdBits ((s &&& mask) + ((s - (s &&& mask)) >>> sh)) rest := rfl

theorem evalLeafGroups_nil (s acc : ℕ) : evalLeafGroups s [] acc = acc := rfl
theorem evalLeafGroups_cons (s mult : ℕ) (bitSpecs : List (ℕ × ℕ))
    (rest : List (ℕ × List (ℕ × ℕ))) (acc : ℕ) :
    evalLeafGroups s ((mult, bitSpecs) :: rest) acc =
      let term := clearSimdBits s bitSpecs
      let scaled := if mult == 1 then term else mult * term
      let nextAcc := if acc == 0 then scaled else acc + scaled
      evalLeafGroups s rest nextAcc := rfl

theorem HTrie.step_empty (p : HPlanTree) (baseMul : ℕ) :
    HTrie.step p baseMul .empty = .empty := by cases p <;> rfl
theorem HTrie.step_done_leaf (extraMul baseMul s : ℕ) :
    HTrie.step (.done extraMul) baseMul (.leaf s) =
      (HTrie.leaf s).scaleCheck (baseMul + extraMul) := rfl
theorem HTrie.step_done_node (extraMul baseMul : ℕ) (z o : HTrie) :
    HTrie.step (.done extraMul) baseMul (.node z o) =
      (HTrie.node z o).scaleCheck (baseMul + extraMul) := rfl
theorem HTrie.step_leaf_leaf (k0 : ℕ) (groups : List (ℕ × List (ℕ × ℕ))) (baseMul s : ℕ) :
    HTrie.step (.leaf k0 groups) baseMul (.leaf s) =
      let tot := baseMul + k0
      let initAcc := if tot == 0 then 0 else if tot == 1 then s else tot * s
      let res := evalLeafGroups s groups initAcc
      if res == 0 then .empty else .leaf res := rfl
theorem HTrie.step_node_node (k0 : ℕ) (hasC1 : Bool) (p0 p01 p1 : HPlanTree)
    (baseMul : ℕ) (z o : HTrie) :
    HTrie.step (.node k0 hasC1 p0 p01 p1) baseMul (.node z o) =
      let nb := baseMul + k0
      let oPart := HTrie.step p0 nb o
      let zPart :=
        if hasC1 then (HTrie.step p01 nb z).merge (HTrie.step p1 0 o)
        else HTrie.step p0 nb z
      match zPart, oPart with
      | .empty, .empty => .empty
      | _, _ => .node zPart oPart := rfl

theorem clearedMaskAux_zero (q r m2 p2 : ℕ) : clearedMaskAux q r 0 m2 p2 = 0 := rfl
theorem clearedMaskAux_succ (q r n m2 p2 : ℕ) :
    clearedMaskAux q r (n + 1) m2 p2 =
      (if (r + m2) % q == 0 then p2 else 0) + clearedMaskAux q r n (m2 + 2) (p2 * 2) := rfl
theorem clearedMask_def (a q r : ℕ) :
    clearedMask a q r = clearedMaskAux q r (a - 1) 2 1 := rfl
theorem validSplitMasks_def (a powK q : ℕ) :
    validSplitMasks a powK q =
      ((List.range q).filter fun r ↦ r % q != 0 && (r + 2 * a) % q != 0).map
        fun r ↦
          let cm := clearedMask a q r
          (cm % powK, cm / powK) := rfl

theorem initHTrie_zero (v : ℕ) : initHTrie 0 v = .leaf v := rfl
theorem initHTrie_succ (n v : ℕ) : initHTrie (n + 1) v = .node .empty (initHTrie n v) := rfl

theorem zipAddLists_nil_left (ys : List ℕ) : zipAddLists [] ys = ys := rfl
theorem zipAddLists_nil_right (xs : List ℕ) : zipAddLists xs [] = xs := by cases xs <;> rfl
theorem zipAddLists_cons_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) :
    zipAddLists (x :: xs) (y :: ys) = (x + y) :: zipAddLists xs ys := rfl

theorem collectByHiOnes_empty : collectByHiOnes .empty = [] := rfl
theorem collectByHiOnes_leaf (s : ℕ) : collectByHiOnes (.leaf s) = [s] := rfl
theorem collectByHiOnes_node (z o : HTrie) :
    collectByHiOnes (.node z o) =
      let zl := collectByHiOnes z
      let ol := collectByHiOnes o
      match ol with
      | [] => zl
      | _ => zipAddLists zl (0 :: ol) := rfl

theorem popcount4_eq_ite (n : ℕ) :
    popcount4 n =
      if n < 16 then n % 2 + (n / 2) % 2 + (n / 4) % 2 + (n / 8) % 2 else 0 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n + 16 => simp [popcount4]

theorem popcountAux_zero (n : ℕ) : popcountAux 0 n = 0 := rfl
theorem popcountAux_succ (fuel n : ℕ) :
    popcountAux (fuel + 1) n =
      if n == 0 then 0 else popcount4 (n % 16) + popcountAux fuel (n / 16) := rfl

theorem buildLastPrimePlan_def (specs splits : List (ℕ × ℕ)) :
    buildLastPrimePlan specs splits =
      let zeroCnt := (splits.filter (fun p ↦ p.1 == 0 && p.2 == 0)).length
      let hiOnly := (splits.filter (fun p ↦ p.1 != 0 && p.2 == 0)).map Prod.fst
      let loRaw := (splits.filter (fun p ↦ p.1 == 0 && p.2 != 0)).map
        (fun p ↦ (p.2, extractBitSpecsAux specs p.2))
      let both := (splits.filter (fun p ↦ p.1 != 0 && p.2 != 0)).map
        (fun p ↦ (p.1, extractBitSpecsAux specs p.2))
      ⟨zeroCnt, hiOnly, groupLoCmsAux loRaw [], both⟩ := rfl

theorem addAtIdx_zero_val (n : ℕ) (acc : List ℕ) : addAtIdx n 0 acc = acc := by
  cases n <;> rfl
theorem addAtIdx_zero_nil (v : ℕ) : addAtIdx 0 v [] = (if v == 0 then [] else [v]) := by
  cases v <;> rfl
theorem addAtIdx_zero_cons (v x : ℕ) (xs : List ℕ) :
    addAtIdx 0 v (x :: xs) = (if v == 0 then x :: xs else (x + v) :: xs) := by
  cases v <;> rfl
theorem addAtIdx_succ_nil (n v : ℕ) :
    addAtIdx (n + 1) v [] = if v == 0 then [] else 0 :: addAtIdx n v [] := by
  cases v <;> rfl
theorem addAtIdx_succ_cons (n v x : ℕ) (xs : List ℕ) :
    addAtIdx (n + 1) v (x :: xs) = if v == 0 then x :: xs else x :: addAtIdx n v xs := by
  cases v <;> rfl

theorem countHiTargets_nil (fuel hiMask hiOnes : ℕ) (acc : List ℕ) :
    countHiTargets fuel hiMask hiOnes [] acc = acc := rfl
theorem countHiTargets_cons (fuel hiMask hiOnes hi : ℕ) (rest acc : List ℕ) :
    countHiTargets fuel hiMask hiOnes (hi :: rest) acc =
      let hit := hiMask &&& hi
      let tgt := if hit == 0 then hiOnes else hiOnes - popcountAux fuel hit
      countHiTargets fuel hiMask hiOnes rest (addAtIdx tgt 1 acc) := rfl

theorem scaleListNat_nil (s : ℕ) : scaleListNat s [] = [] := rfl
theorem scaleListNat_cons (s c : ℕ) (cs : List ℕ) :
    scaleListNat s (c :: cs) =
      (if c == 0 then 0 else if c == 1 then s else c * s) :: scaleListNat s cs := rfl

theorem addBothLeaves_nil (fuel s hiMask hiOnes : ℕ) (acc : List ℕ) :
    addBothLeaves fuel s hiMask hiOnes [] acc = acc := rfl
theorem addBothLeaves_cons (fuel s hiMask hiOnes hi : ℕ) (bitSpecs : List (ℕ × ℕ))
    (rest : List (ℕ × List (ℕ × ℕ))) (acc : List ℕ) :
    addBothLeaves fuel s hiMask hiOnes ((hi, bitSpecs) :: rest) acc =
      let hit := hiMask &&& hi
      let tgt := if hit == 0 then hiOnes else hiOnes - popcountAux fuel hit
      addBothLeaves fuel s hiMask hiOnes rest (addAtIdx tgt (clearSimdBits s bitSpecs) acc) := rfl

theorem applyLastPrimeTree_empty (fuel : ℕ) (lp : LastPrimePlan) (hiMask p2 hiOnes : ℕ) :
    applyLastPrimeTree fuel lp hiMask p2 hiOnes .empty = [] := rfl
theorem applyLastPrimeTree_leaf (fuel : ℕ) (lp : LastPrimePlan) (hiMask p2 hiOnes s : ℕ) :
    applyLastPrimeTree fuel lp hiMask p2 hiOnes (.leaf s) =
      let cnts0 := if lp.zeroCnt == 0 then [] else addAtIdx hiOnes lp.zeroCnt []
      let cnts1 := countHiTargets fuel hiMask hiOnes lp.hiOnly cnts0
      let scaled := scaleListNat s cnts1
      addBothLeaves fuel s hiMask hiOnes lp.both scaled := rfl
theorem applyLastPrimeTree_node (fuel : ℕ) (lp : LastPrimePlan) (hiMask p2 hiOnes : ℕ)
    (z o : HTrie) :
    applyLastPrimeTree fuel lp hiMask p2 hiOnes (.node z o) =
      zipAddLists (applyLastPrimeTree fuel lp hiMask (p2 * 2) hiOnes z)
        (applyLastPrimeTree fuel lp (hiMask + p2) (p2 * 2) (hiOnes + 1) o) := rfl

theorem collapseSimdHist_nil (W cur : ℕ) : collapseSimdHist W [] cur = cur := rfl
theorem collapseSimdHist_cons (W sh mask : ℕ) (rest : List (ℕ × ℕ)) (cur : ℕ) :
    collapseSimdHist W ((sh, mask) :: rest) cur =
      let evenPart := cur &&& mask
      let oddPart := (cur - evenPart) >>> sh
      collapseSimdHist W rest (evenPart + (oddPart <<< W)) := rfl

theorem addPackedBuckets_zero (W slotMask packed : ℕ) (acc : List ℕ) :
    addPackedBuckets W slotMask 0 packed acc = acc := rfl
theorem addPackedBuckets_succ (W slotMask n packed : ℕ) (acc : List ℕ) :
    addPackedBuckets W slotMask (n + 1) packed acc =
      if packed == 0 then acc
      else
        let v := packed &&& slotMask
        let acc' := if v == 0 then acc else acc.set 0 (acc.headD 0 + v)
        match acc' with
        | [] => []
        | h :: t => h :: addPackedBuckets W slotMask n (packed >>> W) t := rfl

theorem mergeCollapsedAtOffset_nil (W slotMask L off : ℕ) (acc : List ℕ) :
    mergeCollapsedAtOffset W slotMask L off [] acc = acc := rfl
theorem mergeCollapsedAtOffset_cons (W slotMask L off packed : ℕ) (rest acc : List ℕ) :
    mergeCollapsedAtOffset W slotMask L off (packed :: rest) acc =
      let acc' :=
        if packed == 0 then acc
        else
          let pre := acc.take off
          let post := addPackedBuckets W slotMask (L + 1) packed (acc.drop off)
          pre ++ post
      mergeCollapsedAtOffset W slotMask L (off + 1) rest acc' := rfl

theorem oddPrimesLE_def (a : ℕ) :
    oddPrimesLE a = (List.range (a + 1)).filter (fun q ↦ 3 ≤ q ∧ Nat.Prime q) := rfl
theorem bucketWidth_def (a : ℕ) :
    bucketWidth a =
      if a ≤ 16 then 12
      else if a ≤ 22 then 20
      else if a ≤ 25 then 24
      else 2 * a + 2 := rfl
theorem getBitSpecs_eq_map (L W : ℕ) :
    getBitSpecs L W = (List.range L).map (makeBitClearSpec L W) := by
  rw [getBitSpecs]; split_ifs <;> simp only [beq_iff_eq] at * <;> subst_vars <;> rfl
theorem dpEvenGapHist_def (a : ℕ) :
    dpEvenGapHist a =
      let L := min (a - 1) 14
      let K := (a - 1) - L
      let W := bucketWidth a
      let specs := getBitSpecs L W
      let powK := 2 ^ K
      let initVal := 1 <<< (W * (2 ^ L - 1))
      let initT := initHTrie K initVal
      let byHi :=
        match (oddPrimesLE a).reverse with
        | [] => collectByHiOnes initT
        | qLast :: revInit =>
          let midT := revInit.reverse.foldl
            (fun st q ↦ HTrie.step (buildHPlanTree specs K (validSplitMasks a powK q)) 0 st) initT
          let lp := buildLastPrimePlan specs (validSplitMasks a powK qLast)
          let fuel := (K + 3) / 4
          let hiPart := applyLastPrimeTree fuel lp 0 1 0 midT
          if lp.loOnly.isEmpty then hiPart
          else
            let preByHi := collectByHiOnes midT
            let loPart := preByHi.map fun acc ↦
              if acc == 0 then 0 else evalLeafGroups acc lp.loOnly 0
            zipAddLists hiPart loPart
      let collapsed := byHi.map (collapseSimdHist W specs)
      let slotMask := (1 <<< W) - 1
      mergeCollapsedAtOffset W slotMask L 0 collapsed (List.replicate a 0) := rfl

theorem subIntLists_nil_left (ys : List ℤ) : subIntLists [] ys = [] := rfl
theorem subIntLists_nil_right (xs : List ℤ) : subIntLists xs [] = xs := by cases xs <;> rfl
theorem subIntLists_cons_cons (x : ℤ) (xs : List ℤ) (y : ℤ) (ys : List ℤ) :
    subIntLists (x :: xs) (y :: ys) = (x - y) :: subIntLists xs ys := rfl
theorem nextAltPascalRow_def (row : List ℤ) :
    nextAltPascalRow row = subIntLists (row ++ [0]) (0 :: row) := rfl
theorem addCoeffRow_nil_left (c : ℤ) (rs : List ℤ) : addCoeffRow c [] rs = [] := rfl
theorem addCoeffRow_nil_right (c : ℤ) (acc : List ℤ) :
    addCoeffRow c acc [] = acc := by cases acc <;> rfl
theorem addCoeffRow_cons_cons (c x : ℤ) (xs : List ℤ) (r : ℤ) (rs : List ℤ) :
    addCoeffRow c (x :: xs) (r :: rs) = (x + c * r) :: addCoeffRow c xs rs := rfl
theorem coeffsFromHistAux_nil (row acc : List ℤ) : coeffsFromHistAux row acc [] = acc := rfl
theorem coeffsFromHistAux_cons (row acc : List ℤ) (c : ℕ) (cs : List ℕ) :
    coeffsFromHistAux row acc (c :: cs) =
      let acc' := if c == 0 then acc else addCoeffRow (c : ℤ) acc row
      coeffsFromHistAux (nextAltPascalRow row) acc' cs := rfl
theorem dpEvenGapCoeffs_def (a : ℕ) :
    dpEvenGapCoeffs a = coeffsFromHistAux [1] (List.replicate a 0) (dpEvenGapHist a) := rfl
theorem dpEvenGapCoeff_def (a j : ℕ) :
    dpEvenGapCoeff a j = (dpEvenGapCoeffs a).getD j 0 := rfl

theorem slotGet_def (W s lo : ℕ) : slotGet W s lo = (s >>> (W * lo)) % 2 ^ W := by rfl

theorem TrieWF_zero_empty (L W : ℕ) : TrieWF L W 0 .empty ↔ True := by rfl
theorem TrieWF_zero_leaf (L W s : ℕ) : TrieWF L W 0 (.leaf s) ↔ s < 2 ^ (W * 2 ^ L) := by rfl
theorem TrieWF_zero_node (L W : ℕ) (z o : HTrie) : TrieWF L W 0 (.node z o) ↔ False := by rfl
theorem TrieWF_succ_empty (L W k : ℕ) : TrieWF L W (k + 1) .empty ↔ True := by rfl
theorem TrieWF_succ_leaf (L W k s : ℕ) : TrieWF L W (k + 1) (.leaf s) ↔ False := by rfl
theorem TrieWF_succ_node (L W k : ℕ) (z o : HTrie) :
    TrieWF L W (k + 1) (.node z o) ↔ TrieWF L W k z ∧ TrieWF L W k o := by rfl

theorem trieGet_empty (W k hi lo : ℕ) : trieGet W k .empty hi lo = 0 := by cases k <;> rfl
theorem trieGet_zero_leaf (W s hi lo : ℕ) :
    trieGet W 0 (.leaf s) hi lo = slotGet W s lo := by rfl
theorem trieGet_zero_node (W : ℕ) (z o : HTrie) (hi lo : ℕ) :
    trieGet W 0 (.node z o) hi lo = 0 := by rfl
theorem trieGet_succ_leaf (W k s hi lo : ℕ) :
    trieGet W (k + 1) (.leaf s) hi lo = 0 := by rfl
theorem trieGet_succ_node (W k : ℕ) (z o : HTrie) (hi lo : ℕ) :
    trieGet W (k + 1) (.node z o) hi lo =
      if hi % 2 == 0 then trieGet W k z (hi / 2) lo else trieGet W k o (hi / 2) lo := by rfl

theorem trieMass_zero_empty (L W : ℕ) : trieMass L W 0 .empty = 0 := by rfl
theorem trieMass_zero_leaf (L W s : ℕ) :
    trieMass L W 0 (.leaf s) = ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo := by rfl
theorem trieMass_zero_node (L W : ℕ) (z o : HTrie) : trieMass L W 0 (.node z o) = 0 := by rfl
theorem trieMass_succ_empty (L W k : ℕ) : trieMass L W (k + 1) .empty = 0 := by rfl
theorem trieMass_succ_leaf (L W k s : ℕ) : trieMass L W (k + 1) (.leaf s) = 0 := by rfl
theorem trieMass_succ_node (L W k : ℕ) (z o : HTrie) :
    trieMass L W (k + 1) (.node z o) = trieMass L W k z + trieMass L W k o := by rfl

end

end Papers.arxiv_2311_06873
