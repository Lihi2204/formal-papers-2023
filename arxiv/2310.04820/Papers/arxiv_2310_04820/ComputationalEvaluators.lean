module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Exposed Decidable Kernel Evaluators for `bchDiffPoly` Block Rank Certificates

This module contains the kernel-exposed Boolean and natural-number evaluators used inside
`by decide` verification proofs for the generalized BCH families $F_7$, $F_{11}$, and $F_{13}$
in Section 5 of `arXiv:2310.04820v1`. All evaluators are kept pure and compact (using `Nat` and
`Bool` with zero `Mathlib` imports) so kernel reduction runs cleanly while their mathematical
soundness proofs reside in `ComputationalRankTheory`.

## Main declarations

- `submask4`, `submask7`, `submask11`: bounded bitwise subset (`CarrylessAddLe _ 0 _`) checks.
- `blockEntry`: decidable entry predicate for `blockMatrix n P A i j`.
- `pow2Fast`, `allSubmasks`, `bitJoin`: fast power-of-two table, binary-submask enumerator,
  and shift-join constructor for packed lookup tables.
- `checkXorColsList`, `listSubset`, `uniqueNodup`, `checkBasisBlock`: explicit `ZMod 2`
  row-basis / XOR-elimination certificate checker.
- `maskPopcount`, `blockRankBound`: finite prefix popcount of a binary bitmask.
- `checkHalfSparseChunk`: parameterized chunk evaluator verifying sparse row/column masks across
  a slice of `s = i₂ + j₂ < P` for `A = i₁ + n * i₂ ≤ half`.

## Source correspondence

Supports `main.tex` (`arXiv:2310.04820v1`), Section 5 (L876–900).
-/

@[expose] public section

namespace Papers.arxiv_2310_04820

/-- Decidable 4-bit binary submask check: `(a.testBit k = true → b.testBit k = true)` for
`k < 4`, assuming `a < 16` and `b < 16`. -/
def submask4 (a b : Nat) : Bool :=
  Nat.ble (a % 2) (b % 2) && Nat.ble ((a / 2) % 2) ((b / 2) % 2) &&
    Nat.ble ((a / 4) % 2) ((b / 4) % 2) && Nat.ble ((a / 8) % 2) ((b / 8) % 2)

/-- Decidable 7-bit binary submask check for integers `< 128` (accurate up to 8 bits). -/
def submask7 (a b : Nat) : Bool :=
  Nat.ble (a % 2) (b % 2) &&
    submask4 (a % 16) (b % 16) && submask4 (a / 16) (b / 16)

/-- Decidable 11-bit binary submask check for integers `< 2048` (accurate up to 12 bits). -/
def submask11 (a b : Nat) : Bool :=
  Nat.ble (a % 2) (b % 2) &&
    submask4 (a % 16) (b % 16) && submask4 ((a / 16) % 16) ((b / 16) % 16) &&
    submask4 (a / 256) (b / 256)

/-- Decidable block entry predicate for `bchDiffPoly n ^ (P - 1)` in block index `A` and
`(i, j) = (i₂, j₂)`: true iff `n * i ≤ A`, `n * j ≤ n * (P - 1) - A`, `i + j ≤ P - 1`,
`i ⊆ i + j` bitwise, and `(A - n * i) ⊆ n * (P - 1 - i - j)` bitwise. -/
def blockEntry (n P A i j : Nat) : Bool :=
  Nat.ble (n * i) A && Nat.ble (n * j) (n * (P - 1) - A) &&
    Nat.ble (i + j) (P - 1) && submask7 i (i + j) &&
    submask11 (A - n * i) (n * (P - 1 - i - j))

/-- Fast binary power of `2` table for small depths in `allSubmasks`. -/
def pow2Fast : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | n + 1 => 2 * pow2Fast n

/-- Recursive traversal of all bitwise submasks `cur ⊆ a` below `2 ^ d`, returning `true` iff
`p cur = true` for all such submasks. -/
def allSubmasks (a : Nat) (p : Nat → Bool) : Nat → Nat → Bool
  | 0, cur => p cur
  | d + 1, cur =>
    let bit := pow2Fast d
    allSubmasks a p d cur &&
      (if ((a / bit) % 2) == 1 then allSubmasks a p d (cur + bit) else true)

/-- Bit-shift concatenation helper `lo + (hi <<< s)` for packing dense bit-mask trees. -/
@[inline] def bitJoin (s lo hi : Nat) : Nat :=
  lo + (hi <<< s)

/-- Verifies that row `i` equals the `ZMod 2` (XOR) sum of basis rows `bs` at all columns
in `cols`. -/
def checkXorColsList (n P A : Nat) (i : Nat) (bs : List Nat) : List Nat → Bool
  | [] => true
  | j :: js =>
    (blockEntry n P A i j ==
        bs.foldl (fun acc b => acc != blockEntry n P A b j) false) &&
      checkXorColsList n P A i bs js

/-- Decidable list inclusion check `sub ⊆ sup`. -/
def listSubset (sub sup : List Nat) : Bool :=
  sub.all (fun x => sup.contains x)

/-- Decidable duplicate-free check on `List Nat`. -/
def uniqueNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueNodup xs

/-- Verifies a linear-dependency certificate for block `A` of rank at most `rk`:
`basis` has length `rk`, `actR`/`actC` have no duplicates, `basis ⊆ actR`, every row in `actR`
either belongs to `basis` or has a certified `ZMod 2`-combination from `basis`, and every
combination list is duplicate-free, contained in `basis`, and matches row `p.1` on `actC`. -/
def checkBasisBlock (n P A rk : Nat) (actR actC basis : List Nat)
    (certs : List (Nat × List Nat)) : Bool :=
  basis.length == rk &&
    uniqueNodup actR && uniqueNodup actC &&
    listSubset basis actR &&
    actR.all (fun i => basis.contains i || certs.any (fun p => p.1 == i)) &&
    certs.all (fun p => uniqueNodup p.2 && listSubset p.2 basis &&
      checkXorColsList n P A p.1 p.2 actC)

/-- Decidable popcount of bits `< B` in `mask`. -/
def maskPopcount (mask B : Nat) : Nat :=
  match B with
  | 0 => 0
  | b + 1 => maskPopcount mask b + if mask.testBit b then 1 else 0

/-- Parameterized chunk evaluator for sparse-cover bitmask tables: given `n`, `P`, `half`,
chunk shift `dS` (`P = 2 ^ d2`, `s = sHi * 2 ^ dS + sLo`), recursion depths `dS`, `d2`,
`d1` (satisfying `n * (P - 1) < 2 ^ d1`), and table lookup `rowMaskAt colMaskAt : Nat → Nat`,
checks every carryless tuple `(s, i₂, i₁)` with `i₂ ⊆ s < P`, `i₁ ⊆ n * (P - 1 - s)`, and
`A = i₁ + n * i₂ ≤ half` that `(rowMaskAt A).testBit i₂ = true` and
`(colMaskAt A).testBit (s - i₂) = true`. -/
def checkHalfSparseChunk (n P half dS d2 d1 : Nat) (rowMaskAt colMaskAt : Nat → Nat)
    (sHi : Nat) : Bool :=
  let step := pow2Fast dS
  allSubmasks (step - 1) (fun sLo =>
    let s := sHi * step + sLo
    let m := n * (P - 1 - s)
    allSubmasks s (fun i2 =>
      allSubmasks m (fun i1 =>
        let A := i1 + n * i2
        if Nat.ble A half then
          Nat.testBit (rowMaskAt A) i2 && Nat.testBit (colMaskAt A) (s - i2)
        else true) d1 0) d2 0) dS 0

/-- Rank upper bound `min (maskPopcount (rowMaskAt A) P) (maskPopcount (colMaskAt A) P)` for a
sparse bitmask pair at block `A`. -/
def blockRankBound (P : Nat) (rowMaskAt colMaskAt : Nat → Nat) (A : Nat) : Nat :=
  min (maskPopcount (rowMaskAt A) P) (maskPopcount (colMaskAt A) P)

/-- Fast packed chunk evaluator for sparse-cover bitmask tables packed inside large `Nat` words:
reads `(tblAt A).testBit (offAt A + i2)` for row coverage and
`(tblAt A).testBit (offAt A + colShift + (s - i2))` for column coverage without allocating shifted
bignums inside kernel `by decide`. -/
def checkPackedHalfSparseChunk (n P half dS d2 d1 colShift : Nat)
    (tblAt offAt : Nat → Nat) (sHi : Nat) : Bool :=
  let step := pow2Fast dS
  allSubmasks (step - 1) (fun sLo =>
    let s := sHi * step + sLo
    let m := n * (P - 1 - s)
    allSubmasks s (fun i2 =>
      allSubmasks m (fun i1 =>
        let A := i1 + n * i2
        if Nat.ble A half then
          let v := tblAt A
          let off := offAt A
          Nat.testBit v (off + i2) && Nat.testBit v (off + colShift + (s - i2))
        else true) d1 0) d2 0) dS 0

/-- Tail-recursive accumulator for `maskPopcountAt`. -/
def maskPopcountAtAux (mask off : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc => maskPopcountAtAux mask off b (if mask.testBit (off + b) then acc + 1 else acc)

/-- Decidable popcount of bits `[off .. off + B)` in `mask`. -/
def maskPopcountAt (mask off B : Nat) : Nat :=
  maskPopcountAtAux mask off B 0

/-- Fast packed rank bound using `maskPopcountAt` with zero bignum division or modulo. -/
def packedBlockRankBound (P colShift : Nat) (tblAt offAt : Nat → Nat) (A : Nat) : Nat :=
  let v := tblAt A
  let off := offAt A
  min (maskPopcountAt v off P) (maskPopcountAt v (off + colShift) P)

/-- Decidable check that every set bit `< P` in `[off .. off + P)` of `mask` is in `lst`. -/
def allBitsInList (mask off : Nat) (lst : List Nat) : Nat → Bool
  | 0 => true
  | b + 1 =>
    allBitsInList mask off lst b && (!(mask.testBit (off + b)) || lst.contains b)

/-- Decidable verification that every certificate in `certList` satisfies `b.1 ≤ half` and has
all active row/column mask bits `< P` covered by `b.2.2.1` and `b.2.2.2.1`. -/
def checkCertsBitCover (half P colShift : Nat) (tblAt offAt : Nat → Nat)
    (certList : List (Nat × Nat × List Nat × List Nat × List Nat × List (Nat × List Nat))) :
    Bool :=
  certList.all fun b =>
    let v := tblAt b.1
    let off := offAt b.1
    Nat.ble b.1 half &&
      allBitsInList v off b.2.2.1 P &&
      allBitsInList v (off + colShift) b.2.2.2.1 P

/-- Tail-recursive accumulator for `sumNat`. -/
def sumNatAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => sumNatAux f n (acc + f n)

/-- Pure `Nat` tail-recursive sum of `f 0 + ... + f (N - 1)` matching `Finset.range N` for fast
kernel reduction. -/
def sumNat (f : Nat → Nat) (n : Nat) : Nat :=
  sumNatAux f n 0

/-- Tail-recursive accumulator invariant for `maskPopcountAtAux`. -/
theorem maskPopcountAtAux_eq (mask off B acc : Nat) :
    maskPopcountAtAux mask off B acc = acc + maskPopcountAtAux mask off B 0 := by
  induction B generalizing acc with
  | zero => simp [maskPopcountAtAux]
  | succ b ih =>
    dsimp only [maskPopcountAtAux]
    rw [ih (if mask.testBit (off + b) = true then acc + 1 else acc),
      ih (if mask.testBit (off + b) = true then 0 + 1 else 0)]
    cases mask.testBit (off + b)
    · simp
    · simp [Nat.add_assoc]

/-- Tail-recursive accumulator invariant for `sumNatAux`. -/
theorem sumNatAux_eq (f : Nat → Nat) (n acc : Nat) :
    sumNatAux f n acc = acc + sumNatAux f n 0 := by
  induction n generalizing acc with
  | zero => simp [sumNatAux]
  | succ n ih =>
    dsimp only [sumNatAux]
    rw [ih (acc + f n), ih (0 + f n)]
    simp [Nat.add_assoc]

/-- Binary tree folding of `sumNat` on `2^d` terms starting at `base`: recurses only to depth
`d`, keeping kernel reduction depth `O(log N)` instead of `O(N)`. -/
def sumRangePow2 (f : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => f base
  | d + 1 => sumRangePow2 f base d + sumRangePow2 f (base + pow2Fast d) d

/-- Binary-tree popcount of `2^d` bits in `mask` starting at `off` (depth `O(d)`). -/
def maskPopcountAtPow2 (mask off : Nat) : Nat → Nat
  | 0 => if mask.testBit off then 1 else 0
  | d + 1 => maskPopcountAtPow2 mask off d + maskPopcountAtPow2 mask (off + pow2Fast d) d

/-- Structural tree-folded `packedBlockRankBound` for `P = 2 ^ d2`. -/
def packedBlockRankBoundPow2 (d2 colShift : Nat) (tblAt offAt : Nat → Nat) (A : Nat) : Nat :=
  let v := tblAt A
  let off := offAt A
  min (maskPopcountAtPow2 v off d2) (maskPopcountAtPow2 v (off + colShift) d2)

/-- Definitional expansion of `submask4`. -/
theorem submask4_def (a b : Nat) :
    submask4 a b =
      (Nat.ble (a % 2) (b % 2) && Nat.ble ((a / 2) % 2) ((b / 2) % 2) &&
        Nat.ble ((a / 4) % 2) ((b / 4) % 2) && Nat.ble ((a / 8) % 2) ((b / 8) % 2)) := rfl

/-- Definitional expansion of `submask7`. -/
theorem submask7_def (a b : Nat) :
    submask7 a b =
      (Nat.ble (a % 2) (b % 2) && submask4 (a % 16) (b % 16) && submask4 (a / 16) (b / 16)) :=
  rfl

/-- Definitional expansion of `submask11`. -/
theorem submask11_def (a b : Nat) :
    submask11 a b =
      (Nat.ble (a % 2) (b % 2) &&
        submask4 (a % 16) (b % 16) && submask4 ((a / 16) % 16) ((b / 16) % 16) &&
        submask4 (a / 256) (b / 256)) := rfl

/-- Definitional expansion of `blockEntry`. -/
theorem blockEntry_def (n P A i j : Nat) :
    blockEntry n P A i j =
      (Nat.ble (n * i) A && Nat.ble (n * j) (n * (P - 1) - A) &&
        Nat.ble (i + j) (P - 1) && submask7 i (i + j) &&
        submask11 (A - n * i) (n * (P - 1 - i - j))) := rfl

/-- Definitional expansion of `allSubmasks` at depth `0`. -/
@[simp]
theorem allSubmasks_zero (a : Nat) (p : Nat → Bool) (cur : Nat) :
    allSubmasks a p 0 cur = p cur := rfl

/-- Definitional expansion of `allSubmasks` at depth `d + 1`. -/
theorem allSubmasks_succ (a : Nat) (p : Nat → Bool) (d cur : Nat) :
    allSubmasks a p (d + 1) cur =
      (allSubmasks a p d cur &&
        if ((a / pow2Fast d) % 2) == 1 then allSubmasks a p d (cur + pow2Fast d) else true) :=
  rfl

/-- Definitional expansion of `bitJoin`. -/
theorem bitJoin_def (s lo hi : Nat) : bitJoin s lo hi = lo + (hi <<< s) := rfl

/-- Definitional expansion of `checkXorColsList` on `[]`. -/
@[simp]
theorem checkXorColsList_nil (n P A i : Nat) (bs : List Nat) :
    checkXorColsList n P A i bs [] = true := rfl

/-- Definitional expansion of `checkXorColsList` on `j :: js`. -/
theorem checkXorColsList_cons (n P A i : Nat) (bs : List Nat) (j : Nat) (js : List Nat) :
    checkXorColsList n P A i bs (j :: js) =
      ((blockEntry n P A i j ==
          bs.foldl (fun acc b => acc != blockEntry n P A b j) false) &&
        checkXorColsList n P A i bs js) := rfl

/-- Definitional expansion of `listSubset`. -/
theorem listSubset_def (sub sup : List Nat) :
    listSubset sub sup = sub.all (fun x => sup.contains x) := rfl

/-- Definitional expansion of `uniqueNodup` on `[]`. -/
@[simp]
theorem uniqueNodup_nil : uniqueNodup [] = true := rfl

/-- Definitional expansion of `uniqueNodup` on `x :: xs`. -/
theorem uniqueNodup_cons (x : Nat) (xs : List Nat) :
    uniqueNodup (x :: xs) = (!(xs.contains x) && uniqueNodup xs) := rfl

/-- Definitional expansion of `checkBasisBlock`. -/
theorem checkBasisBlock_def (n P A rk : Nat) (actR actC basis : List Nat)
    (certs : List (Nat × List Nat)) :
    checkBasisBlock n P A rk actR actC basis certs =
      (basis.length == rk &&
        uniqueNodup actR && uniqueNodup actC &&
        listSubset basis actR &&
        actR.all (fun i => basis.contains i || certs.any (fun p => p.1 == i)) &&
        certs.all (fun p => uniqueNodup p.2 && listSubset p.2 basis &&
          checkXorColsList n P A p.1 p.2 actC)) := rfl

/-- Definitional expansion of `maskPopcount` at `0`. -/
@[simp]
theorem maskPopcount_zero (mask : Nat) : maskPopcount mask 0 = 0 := rfl

/-- Definitional expansion of `maskPopcount` at `b + 1`. -/
theorem maskPopcount_succ (mask b : Nat) :
    maskPopcount mask (b + 1) =
      maskPopcount mask b + if mask.testBit b then 1 else 0 := rfl

/-- Definitional expansion of `checkPackedHalfSparseChunk`. -/
theorem checkPackedHalfSparseChunk_def (n P half dS d2 d1 colShift : Nat)
    (tblAt offAt : Nat → Nat) (sHi : Nat) :
    checkPackedHalfSparseChunk n P half dS d2 d1 colShift tblAt offAt sHi =
      allSubmasks (pow2Fast dS - 1) (fun sLo =>
        let s := sHi * pow2Fast dS + sLo
        let m := n * (P - 1 - s)
        allSubmasks s (fun i2 =>
          allSubmasks m (fun i1 =>
            let A := i1 + n * i2
            if Nat.ble A half then
              Nat.testBit (tblAt A) (offAt A + i2) &&
                Nat.testBit (tblAt A) (offAt A + colShift + (s - i2))
            else true) d1 0) d2 0) dS 0 := rfl

/-- Definitional expansion of `blockRankBound`. -/
theorem blockRankBound_def (P : Nat) (rowMaskAt colMaskAt : Nat → Nat) (A : Nat) :
    blockRankBound P rowMaskAt colMaskAt A =
      min (maskPopcount (rowMaskAt A) P) (maskPopcount (colMaskAt A) P) := rfl

/-- Definitional expansion of `maskPopcountAt` at `0`. -/
@[simp]
theorem maskPopcountAt_zero (mask off : Nat) : maskPopcountAt mask off 0 = 0 := rfl

/-- Definitional expansion of `maskPopcountAt` at `b + 1`. -/
theorem maskPopcountAt_succ (mask off b : Nat) :
    maskPopcountAt mask off (b + 1) =
      maskPopcountAt mask off b + if mask.testBit (off + b) then 1 else 0 := by
  dsimp only [maskPopcountAt, maskPopcountAtAux]
  rw [maskPopcountAtAux_eq]
  cases mask.testBit (off + b)
  · simp
  · simp [Nat.add_comm]

/-- Definitional expansion of `packedBlockRankBound`. -/
theorem packedBlockRankBound_def (P colShift : Nat) (tblAt offAt : Nat → Nat) (A : Nat) :
    packedBlockRankBound P colShift tblAt offAt A =
      min (maskPopcountAt (tblAt A) (offAt A) P)
        (maskPopcountAt (tblAt A) (offAt A + colShift) P) := rfl

/-- Definitional expansion of `allBitsInList` at `0`. -/
@[simp]
theorem allBitsInList_zero (mask off : Nat) (lst : List Nat) :
    allBitsInList mask off lst 0 = true := rfl

/-- Definitional expansion of `allBitsInList` at `b + 1`. -/
theorem allBitsInList_succ (mask off : Nat) (lst : List Nat) (b : Nat) :
    allBitsInList mask off lst (b + 1) =
      (allBitsInList mask off lst b && (!(mask.testBit (off + b)) || lst.contains b)) := rfl

/-- Definitional expansion of `sumNat` at `0`. -/
@[simp]
theorem sumNat_zero (f : Nat → Nat) : sumNat f 0 = 0 := rfl

/-- Definitional expansion of `sumNat` at `n + 1`. -/
theorem sumNat_succ (f : Nat → Nat) (n : Nat) : sumNat f (n + 1) = sumNat f n + f n := by
  dsimp only [sumNat, sumNatAux]
  rw [sumNatAux_eq]
  simp [Nat.add_comm]

/-- Split law for `sumNat` on shifted intervals. -/
theorem sumNat_add (f : Nat → Nat) (a b : Nat) :
    sumNat f (a + b) = sumNat f a + sumNat (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [sumNat, sumNatAux]
  | succ b ih =>
    rw [← Nat.add_assoc]
    change sumNat f (a + b + 1) = sumNat f a + sumNat (fun k => f (a + k)) (b + 1)
    rw [sumNat_succ, sumNat_succ, ih, Nat.add_assoc]

private theorem pow2Fast_add_self (d : Nat) :
    pow2Fast (d + 1) = pow2Fast d + pow2Fast d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 2 * pow2Fast (d + 12) = pow2Fast (d + 12) + pow2Fast (d + 12)
      exact Nat.two_mul _

/-- Congruence for `sumNat` over pointwise equal functions. -/
private theorem sumNat_congr {f g : Nat → Nat} (n : Nat) (h : ∀ k, f k = g k) :
    sumNat f n = sumNat g n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumNat_succ, sumNat_succ, ih, h n]

/-- Equivalence between `sumRangePow2 f base d` and
`sumNat (fun k ↦ f (base + k)) (pow2Fast d)`. -/
theorem sumRangePow2_eq (f : Nat → Nat) (d base : Nat) :
    sumRangePow2 f base d = sumNat (fun k => f (base + k)) (pow2Fast d) := by
  induction d generalizing base with
  | zero =>
    change f base = sumNat (fun k => f (base + k)) 1
    rw [sumNat_succ, sumNat_zero, Nat.zero_add, Nat.add_zero]
  | succ d ih =>
    change sumRangePow2 f base d + sumRangePow2 f (base + pow2Fast d) d =
      sumNat (fun k => f (base + k)) (pow2Fast (d + 1))
    rw [ih base, ih (base + pow2Fast d), pow2Fast_add_self, sumNat_add]
    congr 1
    exact sumNat_congr (pow2Fast d) fun k => congrArg f (Nat.add_assoc base _ k)

/-- Equivalence between `maskPopcountAtPow2 mask off d` and
`maskPopcountAt mask off (pow2Fast d)`. -/
theorem maskPopcountAtPow2_eq (mask off d : Nat) :
    maskPopcountAtPow2 mask off d = maskPopcountAt mask off (pow2Fast d) := by
  induction d generalizing off with
  | zero =>
    change (if mask.testBit off = true then 1 else 0) = maskPopcountAt mask off 1
    rw [maskPopcountAt_succ, maskPopcountAt_zero, Nat.zero_add, Nat.add_zero]
  | succ d ih =>
    change maskPopcountAtPow2 mask off d + maskPopcountAtPow2 mask (off + pow2Fast d) d =
      maskPopcountAt mask off (pow2Fast (d + 1))
    rw [ih off, ih (off + pow2Fast d), pow2Fast_add_self]
    have hsplit : ∀ b a : Nat,
        maskPopcountAt mask off (a + b) =
          maskPopcountAt mask off a + maskPopcountAt mask (off + a) b := by
      intro b a
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [← Nat.add_assoc, maskPopcountAt_succ, maskPopcountAt_succ, ihb, Nat.add_assoc,
          Nat.add_assoc]
    exact (hsplit (pow2Fast d) (pow2Fast d)).symm

/-- Equivalence between `packedBlockRankBoundPow2 d2` and `packedBlockRankBound (pow2Fast d2)`. -/
theorem packedBlockRankBoundPow2_eq (d2 colShift : Nat) (tblAt offAt : Nat → Nat) (A : Nat) :
    packedBlockRankBoundPow2 d2 colShift tblAt offAt A =
      packedBlockRankBound (pow2Fast d2) colShift tblAt offAt A := by
  change min (maskPopcountAtPow2 (tblAt A) (offAt A) d2)
      (maskPopcountAtPow2 (tblAt A) (offAt A + colShift) d2) =
    min (maskPopcountAt (tblAt A) (offAt A) (pow2Fast d2))
      (maskPopcountAt (tblAt A) (offAt A + colShift) (pow2Fast d2))
  rw [maskPopcountAtPow2_eq, maskPopcountAtPow2_eq]

/-- Depth-`O(log len)` tree-folded sum of `f base + ... + f (base + len - 1)`. When
`len ≤ 2 ^ fuel`, all splitting finishes before reaching `fuel = 0`. -/
def sumNatTree (f : Nat → Nat) (base len : Nat) : Nat → Nat
  | 0 => sumNat (fun k => f (base + k)) len
  | fuel + 1 =>
    match len with
    | 0 => 0
    | 1 => f base
    | _ =>
      let mid := len / 2
      sumNatTree f base mid fuel + sumNatTree f (base + mid) (len - mid) fuel

/-- Equivalence between `sumNatTree f base len fuel` and
`sumNat (fun k ↦ f (base + k)) len`. -/
theorem sumNatTree_eq (f : Nat → Nat) (fuel base len : Nat) :
    sumNatTree f base len fuel = sumNat (fun k => f (base + k)) len := by
  induction fuel generalizing base len with
  | zero => rfl
  | succ fuel ih =>
    cases len with
    | zero => rfl
    | succ len' =>
      cases len' with
      | zero =>
        change f base = sumNat (fun k => f (base + k)) 1
        rw [sumNat_succ, sumNat_zero, Nat.zero_add, Nat.add_zero]
      | succ k =>
        change sumNatTree f base ((k + 2) / 2) fuel +
            sumNatTree f (base + (k + 2) / 2) ((k + 2) - (k + 2) / 2) fuel =
          sumNat (fun j => f (base + j)) (k + 2)
        rw [ih, ih]
        have hcongr :
            sumNat (fun m => f (base + (k + 2) / 2 + m)) ((k + 2) - (k + 2) / 2) =
              sumNat (fun m => f (base + ((k + 2) / 2 + m))) ((k + 2) - (k + 2) / 2) :=
          sumNat_congr ((k + 2) - (k + 2) / 2) fun m => congrArg f (Nat.add_assoc _ _ _)
        rw [hcongr, ← sumNat_add (fun j => f (base + j)) ((k + 2) / 2) ((k + 2) - (k + 2) / 2),
          Nat.add_sub_of_le (Nat.div_le_self _ _)]

end Papers.arxiv_2310_04820
