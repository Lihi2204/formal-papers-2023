module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs

/-!
# Bitvector, Walsh–Hadamard, and Partial-Spread Kernel Helpers for Example 3

Supporting definitions, algebraic normal form and FWHT bitvector bridges, subspace coverage
checks, and RREF linear-system checks used to prove that Example 3's 8-variable bent function
lies outside $\mathcal{PS}^{\#}$ in `Papers.arxiv_2310_10162.PartialSpread`.
-/

public section

namespace Papers.arxiv_2310_10162

/-! ### 1. Bit-level Primitives and Precomputed Constants for Example 3 -/

/-- Explicit 40-monomial ANF polynomial of Example 3 in 0-indexed coordinates. -/
@[expose]
def ex45ANF (z : Fin 8 → ZMod 2) : ZMod 2 :=
  z 1 * z 3 + z 0 * z 4 + z 3 * z 4 + z 2 * z 3 * z 4 + z 5 + z 0 * z 5 + z 2 * z 5 +
  z 0 * z 3 * z 5 + z 1 * z 3 * z 5 + z 1 * z 4 * z 5 + z 3 * z 6 + z 0 * z 3 * z 6 +
  z 1 * z 3 * z 6 + z 2 * z 3 * z 6 + z 4 * z 6 + z 1 * z 4 * z 6 + z 2 * z 4 * z 6 +
  z 0 * z 3 * z 4 * z 6 + z 2 * z 3 * z 4 * z 6 + z 5 * z 6 + z 0 * z 5 * z 6 +
  z 1 * z 5 * z 6 + z 0 * z 3 * z 5 * z 6 + z 4 * z 5 * z 6 + z 0 * z 4 * z 5 * z 6 +
  z 1 * z 4 * z 5 * z 6 + z 2 * z 4 * z 5 * z 6 + z 2 * z 3 * z 7 + z 1 * z 4 * z 7 +
  z 0 * z 3 * z 4 * z 7 + z 1 * z 3 * z 4 * z 7 + z 0 * z 5 * z 7 + z 1 * z 3 * z 5 * z 7 +
  z 2 * z 3 * z 5 * z 7 + z 2 * z 4 * z 5 * z 7 + z 6 * z 7 + z 3 * z 6 * z 7 +
  z 4 * z 6 * z 7 + z 5 * z 6 * z 7 + z 4 * z 5 * z 6 * z 7

/-- Fold `f 0`, ..., `f (n - 1)` from `acc` (left-to-right on `n - 1 .. 0`). -/
@[expose]
def forNat {α : Type*} : Nat → (Nat → α → α) → α → α
  | 0, _, acc => acc
  | n + 1, f, acc => forNat n f (f n acc)

/-- Boolean conjunction of `f k` over `0 ≤ k < n`. -/
@[expose]
def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allNat n f

/-- Parity (`0` or `1`) of the lowest 8 bits of `x`. -/
@[expose]
def parity8 (x : Nat) : Nat :=
  let x1 := x ^^^ (x >>> 4)
  let x2 := x1 ^^^ (x1 >>> 2)
  (x2 ^^^ (x2 >>> 1)) &&& 1

/-- Parity (`0` or `1`) of the lowest 5 bits of `x`. -/
@[expose]
def parity5 (x : Nat) : Nat :=
  let x1 := x ^^^ (x >>> 3)
  (x1 ^^^ (x1 >>> 1) ^^^ (x1 >>> 2)) &&& 1

/-- Parity (`0` or `1`) of the lowest 12 bits of `x`. -/
@[expose]
def parity12 (x : Nat) : Nat :=
  let x1 := x ^^^ (x >>> 6)
  let x2 := x1 ^^^ (x1 >>> 3)
  let x3 := x2 ^^^ (x2 >>> 1)
  (x3 ^^^ (x2 >>> 2)) &&& 1

/-- Parity (`0` or `1`) of the lowest 20 bits of `x`. -/
@[expose]
def parity20 (x : Nat) : Nat :=
  let x1 := x ^^^ (x >>> 10)
  let x2 := x1 ^^^ (x1 >>> 5)
  let x3 := x2 ^^^ (x2 >>> 2)
  let x4 := x3 ^^^ (x3 >>> 1)
  (x4 ^^^ (x2 >>> 4)) &&& 1

/-- 3-bit dot product (`0` or `1`) of `a` and `b`. -/
@[expose]
def dot3 (a b : Nat) : Nat :=
  let x := a &&& b
  (x ^^^ (x >>> 1) ^^^ (x >>> 2)) &&& 1

/-- Bit-level evaluation (`0` or `1`) of Example 3's 40-monomial ANF on 8-bit index `z`. -/
@[expose]
def fBit (z : Nat) : Nat :=
  let z0 := z &&& 1; let z1 := (z >>> 1) &&& 1; let z2 := (z >>> 2) &&& 1
  let z3 := (z >>> 3) &&& 1; let z4 := (z >>> 4) &&& 1; let z5 := (z >>> 5) &&& 1
  let z6 := (z >>> 6) &&& 1; let z7 := (z >>> 7) &&& 1
  (z1 * z3) ^^^ (z0 * z4) ^^^ (z3 * z4) ^^^ (z2 * z3 * z4) ^^^ z5 ^^^ (z0 * z5) ^^^
  (z2 * z5) ^^^ (z0 * z3 * z5) ^^^ (z1 * z3 * z5) ^^^ (z1 * z4 * z5) ^^^ (z3 * z6) ^^^
  (z0 * z3 * z6) ^^^ (z1 * z3 * z6) ^^^ (z2 * z3 * z6) ^^^ (z4 * z6) ^^^ (z1 * z4 * z6) ^^^
  (z2 * z4 * z6) ^^^ (z0 * z3 * z4 * z6) ^^^ (z2 * z3 * z4 * z6) ^^^ (z5 * z6) ^^^
  (z0 * z5 * z6) ^^^ (z1 * z5 * z6) ^^^ (z0 * z3 * z5 * z6) ^^^ (z4 * z5 * z6) ^^^
  (z0 * z4 * z5 * z6) ^^^ (z1 * z4 * z5 * z6) ^^^ (z2 * z4 * z5 * z6) ^^^
  (z2 * z3 * z7) ^^^ (z1 * z4 * z7) ^^^ (z0 * z3 * z4 * z7) ^^^ (z1 * z3 * z4 * z7) ^^^
  (z0 * z5 * z7) ^^^ (z1 * z3 * z5 * z7) ^^^ (z2 * z3 * z5 * z7) ^^^
  (z2 * z4 * z5 * z7) ^^^ (z6 * z7) ^^^ (z3 * z6 * z7) ^^^ (z4 * z6 * z7) ^^^
  (z5 * z6 * z7) ^^^ (z4 * z5 * z6 * z7)

/-- Packed 256-bit truth table of `ex45ANF`. -/
@[expose]
def fMaskVal : Nat :=
  0xf66cc963ca555ff5a55690f33663c00ccf0553c9969a50066c30fa569aacc00

/-- Packed 32×4-bit table of Maiorana–McFarland slopes `π(w)` for `ex45ANF`. -/
@[expose]
def piPackVal : Nat := 0x43276510517423602416375036457120

/-- Packed 32-bit table of offsets `h(w)` for `ex45ANF`. -/
@[expose]
def hMaskVal : Nat := 0x87782e78

/-- Packed 256-bit sign mask of the Walsh–Hadamard transform of `ex45ANF` (`1` iff `-16`). -/
@[expose]
def whNegMaskVal : Nat :=
  0x91d73d8ba74b6d715e6016d8a2368ce8fe0a0400e6b87ad4ce42d0ac1c3a64b2

/-- Look up the 3-bit slope `π(w)` at `w ∈ [0, 32)`. -/
@[expose]
def getPi (w : Nat) : Nat := (piPackVal >>> (w <<< 2)) &&& 7

/-- Look up the offset bit `h(w)` at `w ∈ [0, 32)`. -/
@[expose]
def getH (w : Nat) : Nat := (hMaskVal >>> w) &&& 1

/-- Fast bit-level evaluation of `ex45ANF` at `(x, w) ∈ [0, 8) × [0, 32)`. -/
@[expose]
def fFast (x w : Nat) : Nat := (dot3 x (getPi w)) ^^^ (getH w)

/-- Fast Walsh–Hadamard transform on a length-`2^k` list of integers. -/
@[expose]
def fwhtList : Nat → List Int → List Int
  | 0, xs => xs
  | k + 1, xs =>
    let n := 1 <<< k
    let l0 := fwhtList k (xs.take n)
    let l1 := fwhtList k (xs.drop n)
    List.zipWith (· + ·) l0 l1 ++ List.zipWith (· - ·) l0 l1

/-- Kernel check verifying `whNegMaskVal` matches `fwhtList 8` of `fMaskVal`. -/
@[expose]
def checkWhNegByFwht : Bool :=
  let init := (List.range 256).map fun z ↦
    if ((fMaskVal >>> z) &&& 1) == 0 then (1 : Int) else -1
  let ws := fwhtList 8 init
  (List.zip ws (List.range 256)).all fun (w, c) ↦
    if ((whNegMaskVal >>> c) &&& 1) == 1 then w == -16 else w == 16

theorem bit_tables_ok :
    (forNat 256 (fun z acc ↦ acc ||| (fBit z <<< z)) 0) = fMaskVal ∧
    (forNat 32 (fun w acc ↦ acc ||| (((fMaskVal >>> (w <<< 3)) &&& 1) <<< w)) 0) = hMaskVal ∧
    (forNat 32 (fun w acc ↦
      let h := (fMaskVal >>> (w <<< 3)) &&& 1
      let p0 := ((fMaskVal >>> (1 ^^^ (w <<< 3))) &&& 1) ^^^ h
      let p1 := ((fMaskVal >>> (2 ^^^ (w <<< 3))) &&& 1) ^^^ h
      let p2 := ((fMaskVal >>> (4 ^^^ (w <<< 3))) &&& 1) ^^^ h
      acc ||| ((p0 ||| (p1 <<< 1) ||| (p2 <<< 2)) <<< (w <<< 2))) 0) = piPackVal ∧
    allNat 8 (fun x ↦ allNat 32 (fun w ↦
      fFast x w == ((fMaskVal >>> (x ||| (w <<< 3))) &&& 1))) = true ∧
    checkWhNegByFwht = true := by decide +kernel

/-! ### 2. Hyperplane, 3-Dim, and 2-Dim Subspace Enumeration -/

/-- Precomputes dual-coordinate indices and basis vectors for hyperplane `alpha ∈ [1, 32)`. -/
@[expose]
def hyperData (alpha : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let p :=
    if (alpha &&& 1) != 0 then 0 else if (alpha &&& 2) != 0 then 1
    else if (alpha &&& 4) != 0 then 2 else if (alpha &&& 8) != 0 then 3 else 4
  let j0 := if 0 < p then 0 else 1; let j1 := if 1 < p then 1 else 2
  let j2 := if 2 < p then 2 else 3; let j3 := if 3 < p then 3 else 4
  let mk (j : Nat) := (1 <<< j) ||| (if ((alpha >>> j) &&& 1) != 0 then (1 <<< p) else 0)
  (alpha, p, j0, j1, j2, j3, mk j0, mk j1, (mk j2) ||| (mk j3 <<< 8))

/-- Twenty linearly independent index pairs `(cv, cw)` generating the 4-point hyperplane system. -/
@[expose]
def pairsCW : List (Nat × Nat) :=
  [(1,2),(1,4),(1,8),(2,4),(2,8),(4,8),(1,6),(1,10),(1,12),(2,5),(2,9),(2,12),
   (4,3),(4,9),(4,10),(8,3),(8,5),(8,6),(3,5),(3,12)]

/-- Lowest set bit index in `[0, 12)` (`12` if zero). -/
@[expose]
def lowestBitIdx12 (x : Nat) : Nat :=
  if (x &&& 1) != 0 then 0 else if (x &&& 2) != 0 then 1
  else if (x &&& 4) != 0 then 2 else if (x &&& 8) != 0 then 3
  else if (x &&& 16) != 0 then 4 else if (x &&& 32) != 0 then 5
  else if (x &&& 64) != 0 then 6 else if (x &&& 128) != 0 then 7
  else if (x &&& 256) != 0 then 8 else if (x &&& 512) != 0 then 9
  else if (x &&& 1024) != 0 then 10 else if (x &&& 2048) != 0 then 11
  else 12

/-- Incremental $\mathbb{F}_2$ Gaussian elimination step inserting one packed row. -/
@[expose]
def insertRow (row : Nat) (pivs : List (Nat × Nat)) (nulls : List Nat) :
    List (Nat × Nat) × List Nat :=
  let r := pivs.foldr
    (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc) row
  let coeff := r &&& 0xfff
  if coeff == 0 then
    let rm := r >>> 12
    (pivs, if rm == 0 then nulls else rm :: nulls)
  else
    let p := lowestBitIdx12 coeff
    ((p, r) :: pivs, nulls)

/-- Back-substitution converting pivot rows `pivs` into RREF. -/
@[expose]
def backReduce : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (p, r) :: rest =>
    let rrefRest := backReduce rest
    (p, r) :: rrefRest.map fun (col, prow) ↦
      (col, if ((prow >>> p) &&& 1) != 0 then prow ^^^ r else prow)

/-- Precomputes the RREF solver and RHS masks for hyperplane `alpha` at `uw`. -/
@[expose]
def prepHyper (uw alpha : Nat) :=
  let hd := hyperData alpha
  let j0 := hd.2.2.1; let j1 := hd.2.2.2.1
  let j2 := hd.2.2.2.2.1; let j3 := hd.2.2.2.2.2.1
  let b0 := hd.2.2.2.2.2.2.1; let b1 := hd.2.2.2.2.2.2.2.1
  let b2 := hd.2.2.2.2.2.2.2.2 &&& 0xff; let b3 := hd.2.2.2.2.2.2.2.2 >>> 8
  let rec build (ps : List (Nat × Nat)) (idx : Nat) (pivs : List (Nat × Nat))
      (nulls : List Nat) (rBase m0 m1 m2 : Nat) :=
    match ps with
    | [] =>
      let rref : List (Nat × Nat) := backReduce pivs
      let rrefMasks := rref.map fun ((p, r) : Nat × Nat) ↦ (p, r >>> 12)
      let free := forNat 12 (fun i acc ↦
        if rref.any (fun ((c, _) : Nat × Nat) ↦ c == i) then acc else i :: acc) []
      let kerVecs := free.map fun fc ↦
        rref.foldl (fun (v : Nat) ((p, r) : Nat × Nat) ↦
          if ((r >>> fc) &&& 1) != 0 then v ||| (1 <<< p) else v) (1 <<< fc)
      (alpha, j0, j1, j2, j3, b0, b1, b2, b3, rrefMasks, nulls, kerVecs, rBase, m0, m1, m2)
    | (cv, cw) :: rest =>
      let v := (if (cv &&& 1) != 0 then b0 else 0) ^^^
               (if (cv &&& 2) != 0 then b1 else 0) ^^^
               (if (cv &&& 4) != 0 then b2 else 0) ^^^
               (if (cv &&& 8) != 0 then b3 else 0)
      let w := (if (cw &&& 1) != 0 then b0 else 0) ^^^
               (if (cw &&& 2) != 0 then b1 else 0) ^^^
               (if (cw &&& 4) != 0 then b2 else 0) ^^^
               (if (cw &&& 8) != 0 then b3 else 0)
      let pU := getPi uw; let pUV := getPi (uw ^^^ v)
      let pUW := getPi (uw ^^^ w); let pUVW := getPi (uw ^^^ v ^^^ w)
      let dV := pUVW ^^^ pUV; let dW := pUVW ^^^ pUW
      let lhs :=
        ((if (cv &&& 1) != 0 then dV else 0) ^^^ (if (cw &&& 1) != 0 then dW else 0)) |||
        (((if (cv &&& 2) != 0 then dV else 0) ^^^ (if (cw &&& 2) != 0 then dW else 0)) <<< 3) |||
        (((if (cv &&& 4) != 0 then dV else 0) ^^^ (if (cw &&& 4) != 0 then dW else 0)) <<< 6) |||
        (((if (cv &&& 8) != 0 then dV else 0) ^^^ (if (cw &&& 8) != 0 then dW else 0)) <<< 9)
      let row := lhs ||| (1 <<< (12 + idx))
      let (pivs', nulls') := insertRow row pivs nulls
      let hb := getH uw ^^^ getH (uw ^^^ v) ^^^ getH (uw ^^^ w) ^^^ getH (uw ^^^ v ^^^ w)
      let dUx := pU ^^^ pUV ^^^ pUW ^^^ pUVW
      build rest (idx + 1) pivs' nulls'
        (rBase ||| (hb <<< idx)) (m0 ||| ((dUx &&& 1) <<< idx))
        (m1 ||| (((dUx >>> 1) &&& 1) <<< idx)) (m2 ||| (((dUx >>> 2) &&& 1) <<< idx))
  build pairsCW 0 [] [] 0 0 0 0

/-- Recursive linear-system builder underlying `prepHyper`. -/
add_decl_doc prepHyper.build

/-- Enumerates the affine solution space encoded by `(rrefMasks, kerVecs, rhsVec)`. -/
@[expose]
def enumSolsFast (rrefMasks : List (Nat × Nat)) (kerVecs : List Nat) (rhsVec : Nat) :
    List Nat :=
  let xBase := rrefMasks.foldl (fun a (p, rm) ↦
    if parity20 (rhsVec &&& rm) != 0 then a ||| (1 <<< p) else a) 0
  let rec span : List Nat → List Nat
    | [] => [xBase]
    | v :: rest =>
      let sub := span rest
      sub ++ sub.map (· ^^^ v)
  span kerVecs

/-- Kernel-basis span helper underlying `enumSolsFast`. -/
add_decl_doc enumSolsFast.span

/-- 256-bit mask of valid frequency indices `c` compatible with a `dim = 0` hyperplane candidate. -/
@[expose]
def candCMask (u fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3 : Nat) : Nat :=
  forNat 8 (fun cx acc ↦
    let q0 := p0 ^^^ dot3 cx l0; let q1 := p1 ^^^ dot3 cx l1
    let q2 := p2 ^^^ dot3 cx l2; let q3 := p3 ^^^ dot3 cx l3
    let cw0 := (q0 <<< j0) ||| (q1 <<< j1) ||| (q2 <<< j2) ||| (q3 <<< j3)
    let c0 := cx ||| (cw0 <<< 3); let c1 := cx ||| ((cw0 ^^^ alpha) <<< 3)
    let acc1 := if ((whNegMaskVal >>> c0) &&& 1) == (fu ^^^ parity8 (c0 &&& u))
                then acc ||| (1 <<< c0) else acc
    if ((whNegMaskVal >>> c1) &&& 1) == (fu ^^^ parity8 (c1 &&& u))
    then acc1 ||| (1 <<< c1) else acc1) 0

/-- 256-bit union mask of frequency indices `c` compatible with any `dim = 3` subspace in `PS^+`. -/
@[expose]
def dim3AnyMask (u fu ux uw : Nat) : Nat :=
  let pU := getPi uw
  forNat 31 (fun w0m acc ↦
    let w0 := w0m + 1
    if getPi (uw ^^^ w0) != pU then acc
    else
      let phi_w0 := fFast ux (uw ^^^ w0) ^^^ fu
      forNat 32 (fun cw a ↦
        if parity5 (cw &&& w0) != phi_w0 then a
        else
          let c := pU ||| (cw <<< 3)
          if ((whNegMaskVal >>> c) &&& 1) == (fu ^^^ parity8 (c &&& u))
          then a ||| (1 <<< c) else a) acc) 0

/-- Checks that every bit position `c` is set in at most 2 bitmasks from `ms`. -/
@[expose]
def checkMax2 : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | m :: rest, b1, b2 =>
    if (b2 &&& m) != 0 then false else checkMax2 rest (b1 ||| m) (b2 ||| (b1 &&& m))

/-- Checks that every bit position `c` is set in at most 8 bitmasks from `ms`. -/
@[expose]
def checkMax8 : List Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _ => true
  | m :: rest, b1, b2, b4, b8 =>
    if (b8 &&& m) != 0 then false
    else
      let c1 := b1 &&& m; let b1' := b1 ^^^ m
      let c2 := b2 &&& c1; let b2' := b2 ^^^ c1
      let c4 := b4 &&& c2; let b4' := b4 ^^^ c2
      checkMax8 rest b1' b2' b4' (b8 ||| c4)

/-- Checks the 15 nonzero affine-4-point equations on the basis `(l_i, b_i, phi_i)`. -/
@[expose]
def chk15 (ux uw fu delta b0 b1 b2 b3 l0 l1 l2 l3 phi0 phi1 phi2 phi3 : Nat) : Bool :=
  allNat 15 fun m0 ↦
    let m := m0 + 1
    let lx := (if (m &&& 1) != 0 then l0 else 0) ^^^
              (if (m &&& 2) != 0 then l1 else 0) ^^^
              (if (m &&& 4) != 0 then l2 else 0) ^^^
              (if (m &&& 8) != 0 then l3 else 0)
    let bw := (if (m &&& 1) != 0 then b0 else 0) ^^^
              (if (m &&& 2) != 0 then b1 else 0) ^^^
              (if (m &&& 4) != 0 then b2 else 0) ^^^
              (if (m &&& 8) != 0 then b3 else 0)
    let ep := (if (m &&& 1) != 0 then phi0 else 0) ^^^
              (if (m &&& 2) != 0 then phi1 else 0) ^^^
              (if (m &&& 4) != 0 then phi2 else 0) ^^^
              (if (m &&& 8) != 0 then phi3 else 0)
    (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ delta) == ep

/-- Kernel verifier eliminating `PS^-` (and `dim = 0,3` for `PS^+`) across all `ux` at `uw`. -/
@[expose]
def checkGraphBothUw (uw : Nat) : Bool :=
  let hypers := forNat 31 (fun a0 acc ↦ prepHyper uw (a0 + 1) :: acc) []
  allNat 8 fun ux ↦
    let u := ux ||| (uw <<< 3)
    let fu := fFast ux uw
    let getCands (delta : Nat) :=
      let dMask := if delta == 1 then 0xfffff else 0
      hypers.foldl (fun acc (alpha, j0, j1, j2, j3, b0, b1, b2, b3, rrefMasks,
          nulls, kerVecs, rBase, m0, m1, m2) ↦
        let rVec := rBase ^^^ dMask ^^^
          (if (ux &&& 1) != 0 then m0 else 0) ^^^
          (if (ux &&& 2) != 0 then m1 else 0) ^^^
          (if (ux &&& 4) != 0 then m2 else 0)
        if nulls.any (fun nm ↦ parity20 (rVec &&& nm) != 0) then acc
        else
          (enumSolsFast rrefMasks kerVecs rVec).foldl (fun acc2 xm ↦
            let l0 := xm &&& 7; let l1 := (xm >>> 3) &&& 7
            let l2 := (xm >>> 6) &&& 7; let l3 := (xm >>> 9) &&& 7
            let phi0 := fFast (ux ^^^ l0) (uw ^^^ b0) ^^^ fu ^^^ delta
            let phi1 := fFast (ux ^^^ l1) (uw ^^^ b1) ^^^ fu ^^^ delta
            let phi2 := fFast (ux ^^^ l2) (uw ^^^ b2) ^^^ fu ^^^ delta
            let phi3 := fFast (ux ^^^ l3) (uw ^^^ b3) ^^^ fu ^^^ delta
            if chk15 ux uw fu delta b0 b1 b2 b3 l0 l1 l2 l3 phi0 phi1 phi2 phi3 then
              (alpha, j0, j1, j2, j3, l0, l1, l2, l3, phi0, phi1, phi2, phi3) :: acc2
            else acc2) acc) []
    let cMinus := getCands 1
    let msMinus := cMinus.map fun (alpha, j0, j1, j2, j3, l0, l1, l2, l3, p0, p1, p2, p3) ↦
      candCMask u fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3
    if !checkMax2 msMinus 0 0 then false
    else
      let cPlus := getCands 0
      let d3m := dim3AnyMask u fu ux uw
      if cPlus.length + (if d3m != 0 then 1 else 0) <= 8 then true
      else
        let msPlus := cPlus.map fun (alpha, j0, j1, j2, j3, l0, l1, l2, l3, p0, p1, p2, p3) ↦
          candCMask u fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3
        let msAll := if d3m != 0 then d3m :: msPlus else msPlus
        checkMax8 msAll 0 0 0 0

/-- 32-bit incidence mask of the 3-dimensional $\mathbb{F}_2$-subspace spanned by `a, b, c < 32`. -/
@[expose]
def spanMask3 (a b c : Nat) : Nat :=
  (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< (a ^^^ b)) |||
  (1 <<< (a ^^^ c)) ||| (1 <<< (b ^^^ c)) ||| (1 <<< (a ^^^ b ^^^ c))

/-- 32-bit incidence mask of the 2-dimensional $\mathbb{F}_2$-subspace spanned by `a, b < 32`. -/
@[expose]
def spanMask2 (a b : Nat) : Nat :=
  (1 <<< a) ||| (1 <<< b) ||| (1 <<< (a ^^^ b))

/-- Binary search tree of natural numbers used to index 3-dimensional subspace masks. -/
inductive NatTree where
  | leaf : NatTree
  | node : Nat → NatTree → NatTree → NatTree

/-- Inserts `x` into a `NatTree` set. -/
@[expose]
def NatTree.insert (x : Nat) : NatTree → NatTree
  | .leaf => .node x .leaf .leaf
  | .node y l r =>
    if x < y then .node y (l.insert x) r
    else if y < x then .node y l (r.insert x)
    else .node y l r

/-- Membership test for `x` in a `NatTree` set. -/
@[expose]
def NatTree.mem (x : Nat) : NatTree → Bool
  | .leaf => false
  | .node y l r =>
    if x < y then l.mem x
    else if y < x then r.mem x
    else true

/-- Explicit list of all 155 three-dimensional subspaces of $\mathbb{F}_2^5$ with RREF pivots. -/
@[expose]
def sub3List : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  let cols := [0, 1, 2, 3, 4]
  forNat 5 (fun p2 acc0 ↦
    forNat p2 (fun p1 acc1 ↦
      forNat p1 (fun p0 acc2 ↦
        let fcols := cols.filter fun col ↦ col != p0 && col != p1 && col != p2
        let q0 := fcols[0]!; let q1 := fcols[1]!
        let f0 := fcols.filter (p0 < ·)
        let f1 := fcols.filter (p1 < ·)
        let f2 := fcols.filter (p2 < ·)
        let mkChoices (p : Nat) (fs : List Nat) : List Nat :=
          fs.foldl (fun rs c ↦ rs ++ rs.map (fun r ↦ r ||| (1 <<< c))) [1 <<< p]
        (mkChoices p0 f0).foldl (fun a r0 ↦
          (mkChoices p1 f1).foldl (fun a' r1 ↦
            (mkChoices p2 f2).foldl (fun a'' r2 ↦
              (p0, p1, p2, q0, q1, r0, r1, r2, spanMask3 r0 r1 r2) :: a'') a') a) acc2
      ) acc1) acc0) []

/-- Explicit list of all 155 two-dimensional subspaces of $\mathbb{F}_2^5$ with masks. -/
@[expose]
def sub2List : List (Nat × Nat × Nat) :=
  let cols := [0, 1, 2, 3, 4]
  forNat 5 (fun p1 acc1 ↦
    forNat p1 (fun p0 acc2 ↦
      let fcols := cols.filter fun col ↦ col != p0 && col != p1
      let f0 := fcols.filter (p0 < ·)
      let f1 := fcols.filter (p1 < ·)
      let mkChoices (p : Nat) (fs : List Nat) : List Nat :=
        fs.foldl (fun rs c ↦ rs ++ rs.map (fun r ↦ r ||| (1 <<< c))) [1 <<< p]
      (mkChoices p0 f0).foldl (fun a r0 ↦
        (mkChoices p1 f1).foldl (fun a' r1 ↦
          (r0, r1, spanMask2 r0 r1) :: a') a) acc2
    ) acc1) []

/-- Search tree containing the 32-bit incidence masks of all subspaces in `sub3List`. -/
@[expose]
def sub3Tree : NatTree :=
  sub3List.foldl (fun t x ↦ t.insert x.2.2.2.2.2.2.2.2) .leaf

/-- 256-bit mask of compatible `c` for a `dim = 1` subspace candidate in `PS^-`. -/
@[expose]
def dim1CMaskExact (u fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 pa phi1 phi2 phi3 : Nat) : Nat :=
  let pax := if (ax &&& 1) != 0 then 0 else if (ax &&& 2) != 0 then 1 else 2
  let kx0 := if 0 < pax then 0 else 1
  let kx1 := if 1 < pax then 1 else 2
  let l1 := z1 &&& 7; let l2 := z2 &&& 7; let l3 := z3 &&& 7
  forNat 4 (fun mx acc0 ↦
    let xBase := ((mx &&& 1) <<< kx0) ||| (((mx >>> 1) &&& 1) <<< kx1)
    let cx := xBase ||| ((pa ^^^ dot3 xBase ax) <<< pax)
    let rhs1 := phi1 ^^^ dot3 cx l1
    let rhs2 := phi2 ^^^ dot3 cx l2
    let rhs3 := phi3 ^^^ dot3 cx l3
    forNat 4 (fun mw acc1 ↦
      let wBase := ((mw &&& 1) <<< q0) ||| (((mw >>> 1) &&& 1) <<< q1)
      let c_p2 := rhs3 ^^^ parity5 (wBase &&& w3)
      let wTmp2 := wBase ||| (c_p2 <<< p2)
      let c_p1 := rhs2 ^^^ parity5 (wTmp2 &&& w2)
      let wTmp1 := wTmp2 ||| (c_p1 <<< p1)
      let c_p0 := rhs1 ^^^ parity5 (wTmp1 &&& w1)
      let cw := wTmp1 ||| (c_p0 <<< p0)
      let c := cx ||| (cw <<< 3)
      if ((whNegMaskVal >>> c) &&& 1) == (fu ^^^ parity8 (c &&& u))
      then acc1 ||| (1 <<< c) else acc1) acc0) 0

/-- Checks that every bit position `c` is set in at most 1 bitmask from `ms`. -/
@[expose]
def chkMax1 : List Nat → Nat → Bool
  | [], _ => true
  | m :: rest, seen => if (seen &&& m) != 0 then false else chkMax1 rest (seen ||| m)

/-- Kernel verifier bounding `dim = 1` subspaces in `PS^-` at fixed `uw` across all `ux`. -/
@[expose]
def checkDim1MinusUw (uw : Nat) : Bool :=
  let s3 := sub3List
  let pU := getPi uw
  let cands3 := forNat 7 (fun ax0 acc ↦
    let ax := ax0 + 1
    let zMask := forNat 32 (fun w m ↦
      if dot3 ax (getPi (uw ^^^ w) ^^^ pU) != 0 then m ||| (1 <<< w) else m) 0
    s3.foldl (fun a (p0, p1, p2, q0, q1, w1, w2, w3, sm) ↦
      if (zMask &&& sm) == sm then (ax, p0, p1, p2, q0, q1, w1, w2, w3) :: a else a) acc) []
  if cands3.isEmpty then true
  else
    allNat 8 fun ux ↦
      let u := ux ||| (uw <<< 3)
      let fu := fFast ux uw
      let cands := cands3.foldl (fun acc (ax, p0, p1, p2, q0, q1, w1, w2, w3) ↦
        let pbit := if (ax &&& 1) != 0 then 1 else if (ax &&& 2) != 0 then 2 else 4
        let reps := forNat 8 (fun x l ↦ if (x &&& pbit) == 0 then x :: l else l) []
        let phi_ax := fFast (ux ^^^ ax) uw ^^^ fu ^^^ 1
        reps.foldl (fun acc1 l1 ↦
          let z1 := l1 ||| (w1 <<< 3); let f_z1 := fFast (ux ^^^ l1) (uw ^^^ w1)
          reps.foldl (fun acc2 l2 ↦
            let z2 := l2 ||| (w2 <<< 3); let f_z2 := fFast (ux ^^^ l2) (uw ^^^ w2)
            if (fu ^^^ f_z1 ^^^ f_z2 ^^^
                fFast (ux ^^^ l1 ^^^ l2) (uw ^^^ w1 ^^^ w2)) != 1 then acc2
            else
              reps.foldl (fun acc3 l3 ↦
                let z3 := l3 ||| (w3 <<< 3); let f_z3 := fFast (ux ^^^ l3) (uw ^^^ w3)
                if (fu ^^^ f_z1 ^^^ f_z3 ^^^
                    fFast (ux ^^^ l1 ^^^ l3) (uw ^^^ w1 ^^^ w3)) != 1 then acc3
                else if (fu ^^^ f_z2 ^^^ f_z3 ^^^
                    fFast (ux ^^^ l2 ^^^ l3) (uw ^^^ w2 ^^^ w3)) != 1 then acc3
                else
                  let phi1 := f_z1 ^^^ fu ^^^ 1; let phi2 := f_z2 ^^^ fu ^^^ 1
                  let phi3 := f_z3 ^^^ fu ^^^ 1
                  let ok := allNat 15 fun m0 ↦
                    let m := m0 + 1
                    let lx := (if (m &&& 1) != 0 then ax else 0) ^^^
                              (if (m &&& 2) != 0 then l1 else 0) ^^^
                              (if (m &&& 4) != 0 then l2 else 0) ^^^
                              (if (m &&& 8) != 0 then l3 else 0)
                    let bw := (if (m &&& 2) != 0 then w1 else 0) ^^^
                              (if (m &&& 4) != 0 then w2 else 0) ^^^
                              (if (m &&& 8) != 0 then w3 else 0)
                    let ep := (if (m &&& 1) != 0 then phi_ax else 0) ^^^
                              (if (m &&& 2) != 0 then phi1 else 0) ^^^
                              (if (m &&& 4) != 0 then phi2 else 0) ^^^
                              (if (m &&& 8) != 0 then phi3 else 0)
                    (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ 1) == ep
                  if ok then
                    (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
                      phi_ax, phi1, phi2, phi3) :: acc3
                  else acc3) acc2) acc1) acc) []
      if cands.length <= 1 then true
      else
        let cMasks := cands.map fun (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
            pa, p1', p2', p3') ↦
          dim1CMaskExact u fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 pa p1' p2' p3'
        chkMax1 cMasks 0

/-- Kernel check ruling out `dim = 1` subspaces in `PS^+` across all `(uw, ax)`. -/
@[expose]
def checkDim1Plus : Bool :=
  allNat 32 fun uw ↦
    allNat 7 fun ax0 ↦
      let ax := ax0 + 1
      let zMask := forNat 32 (fun w m ↦
        if dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
      sub3List.all fun (_, _, _, _, _, _, _, _, sm) ↦ (zMask &&& sm) != 0

/-- Kernel check ruling out `dim = 2` subspaces in `PS^+` across all `(uw, perp, ux)`. -/
@[expose]
def checkDim2Plus : Bool :=
  allNat 32 fun uw ↦
    let p0 := getPi uw
    allNat 7 fun perp0 ↦
      let perp := perp0 + 1
      let kOut := if (perp &&& 1) != 0 then 1 else if (perp &&& 2) != 0 then 2 else 4
      let okMask := forNat 32 (fun w m ↦
        let d := getPi (uw ^^^ w) ^^^ p0
        if d == 0 || d == perp then m ||| (1 <<< w) else m) 0
      sub2List.all fun (w1, w2, sm) ↦
        if (okMask &&& sm) != sm then true
        else
          allNat 8 fun ux ↦
            let fu := fFast ux uw
            let checkPair (b1 b2 : Nat) :=
              (fu ^^^ fFast (ux ^^^ b1) (uw ^^^ w1) ^^^
                fFast (ux ^^^ b2) (uw ^^^ w2) ^^^
                fFast (ux ^^^ b1 ^^^ b2) (uw ^^^ w1 ^^^ w2)) == 0
            !(checkPair 0 0 || checkPair 0 kOut || checkPair kOut 0 || checkPair kOut kOut)

/-- Combined per-`uw` kernel check for `checkGraphBothUw` and `checkDim1MinusUw`. -/
@[expose]
def checkUwAll (uw : Nat) : Bool :=
  checkGraphBothUw uw && checkDim1MinusUw uw

/-- Decodes `n` into a binary vector `Fin 8 → ZMod 2`. -/
@[expose]
def natToVec8 (n : Nat) : Fin 8 → ZMod 2 :=
  fun i ↦ (((n >>> i.1) &&& 1 : Nat) : ZMod 2)

/-- Kernel check validating hyperplane basis data `hyperData` for all `alpha ∈ [1, 32)`. -/
@[expose]
def checkHyperDataOk : Bool :=
  allNat 31 fun a0 ↦
    let alpha := a0 + 1
    let hd := hyperData alpha
    let p := hd.2.1; let j0 := hd.2.2.1; let j1 := hd.2.2.2.1
    let j2 := hd.2.2.2.2.1; let j3 := hd.2.2.2.2.2.1
    let b0 := hd.2.2.2.2.2.2.1; let b1 := hd.2.2.2.2.2.2.2.1
    let b2 := hd.2.2.2.2.2.2.2.2 &&& 0xff; let b3 := hd.2.2.2.2.2.2.2.2 >>> 8
    p < 5 && j0 < 5 && j1 < 5 && j2 < 5 && j3 < 5 &&
    b0 < 32 && b1 < 32 && b2 < 32 && b3 < 32 &&
    parity5 (alpha &&& b0) == 0 && parity5 (alpha &&& b1) == 0 &&
    parity5 (alpha &&& b2) == 0 && parity5 (alpha &&& b3) == 0 &&
    allNat 15 (fun m0 ↦
      let m := m0 + 1
      let w := (if (m &&& 1) != 0 then b0 else 0) ^^^
               (if (m &&& 2) != 0 then b1 else 0) ^^^
               (if (m &&& 4) != 0 then b2 else 0) ^^^
               (if (m &&& 8) != 0 then b3 else 0)
      w != 0) &&
    allNat 32 (fun cw ↦
      let q0 := parity5 (cw &&& b0); let q1 := parity5 (cw &&& b1)
      let q2 := parity5 (cw &&& b2); let q3 := parity5 (cw &&& b3)
      let cw0 := (q0 <<< j0) ||| (q1 <<< j1) ||| (q2 <<< j2) ||| (q3 <<< j3)
      cw == cw0 || cw == (cw0 ^^^ alpha))

/-- Kernel check validating RREF bases and incidence masks of all 155 entries in `sub3List`. -/
@[expose]
def checkSub3ListOk : Bool :=
  sub3List.all fun (p0, p1, p2, q0, q1, w1, w2, w3, sm) ↦
    p0 < 5 && p1 < 5 && p2 < 5 && q0 < 5 && q1 < 5 &&
    w1 < 32 && w2 < 32 && w3 < 32 && sm == spanMask3 w1 w2 w3 &&
    allNat 7 (fun m0 ↦
      let m := m0 + 1
      ((if (m &&& 1) != 0 then w1 else 0) ^^^
       (if (m &&& 2) != 0 then w2 else 0) ^^^
       (if (m &&& 4) != 0 then w3 else 0)) != 0) &&
    allNat 32 (fun cw ↦
      let rhs1 := parity5 (cw &&& w1)
      let rhs2 := parity5 (cw &&& w2)
      let rhs3 := parity5 (cw &&& w3)
      let mw := ((cw >>> q0) &&& 1) ||| (((cw >>> q1) &&& 1) <<< 1)
      let wBase := ((mw &&& 1) <<< q0) ||| (((mw >>> 1) &&& 1) <<< q1)
      let c_p2 := rhs3 ^^^ parity5 (wBase &&& w3)
      let wTmp2 := wBase ||| (c_p2 <<< p2)
      let c_p1 := rhs2 ^^^ parity5 (wTmp2 &&& w2)
      let wTmp1 := wTmp2 ||| (c_p1 <<< p1)
      let c_p0 := rhs1 ^^^ parity5 (wTmp1 &&& w1)
      (wTmp1 ||| (c_p0 <<< p0)) == cw)

/-- Kernel check validating spans and incidence masks of all 155 entries in `sub2List`. -/
@[expose]
def checkSub2ListOk : Bool :=
  sub2List.all fun (w1, w2, sm) ↦
    0 < w1 && w1 < 32 && 0 < w2 && w2 < 32 && w1 != w2 && sm == spanMask2 w1 w2

/-- Kernel check validating 3-bit orthogonal decomposition properties for all `ax ∈ [1, 8)`. -/
@[expose]
def checkAxPropsOk : Bool :=
  allNat 7 fun ax0 ↦
    let ax := ax0 + 1
    let pbit := if (ax &&& 1) != 0 then 1 else if (ax &&& 2) != 0 then 2 else 4
    let reps := forNat 8 (fun x l ↦ if (x &&& pbit) == 0 then x :: l else l) []
    let pax := if (ax &&& 1) != 0 then 0 else if (ax &&& 2) != 0 then 1 else 2
    let kx0 := if 0 < pax then 0 else 1
    let kx1 := if 1 < pax then 1 else 2
    (ax &&& pbit) != 0 &&
    allNat 8 (fun x ↦ reps.contains x || reps.contains (x ^^^ ax)) &&
    allNat 8 (fun cx ↦
      let mx := ((cx >>> kx0) &&& 1) ||| (((cx >>> kx1) &&& 1) <<< 1)
      let xBase := ((mx &&& 1) <<< kx0) ||| (((mx >>> 1) &&& 1) <<< kx1)
      let pa := dot3 cx ax
      (xBase ||| ((pa ^^^ dot3 xBase ax) <<< pax)) == cx)

theorem subspace_and_dim12_plus_ok :
    (allNat 31 fun b0 ↦
      let b := b0 + 1
      allNat b0 fun a0 ↦
        let a := a0 + 1
        (sub2List.map (·.2.2)).contains (spanMask2 a b)) = true ∧
    (allNat 31 fun c0 ↦
      let c := c0 + 1
      allNat c0 fun b0 ↦
        let b := b0 + 1
        allNat b0 fun a0 ↦
          let a := a0 + 1
          if (a ^^^ b) == c then true
          else sub3Tree.mem (spanMask3 a b c)) = true ∧
    (sub3List.map (·.2.2.2.2.2.2.2.2)).Nodup ∧
    checkDim1Plus = true ∧
    checkDim2Plus = true ∧
    checkHyperDataOk = true ∧
    checkSub3ListOk = true ∧
    checkSub2ListOk = true ∧
    checkAxPropsOk = true ∧
    (pairsCW.all fun (cv, cw) ↦ 0 < cv && cv < 16 && 0 < cw && cw < 16 && cv != cw) = true ∧
    (∀ z : Fin 256, ex45ANF (natToVec8 z.1) =
      (((fMaskVal >>> z.1) &&& 1 : Nat) : ZMod 2)) := by decide +kernel

/-! ### 3. Public Definitional & Equation API Lemmas -/

lemma ex45ANF_def (z : Fin 8 → ZMod 2) :
    ex45ANF z =
      z 1 * z 3 + z 0 * z 4 + z 3 * z 4 + z 2 * z 3 * z 4 + z 5 + z 0 * z 5 + z 2 * z 5 +
      z 0 * z 3 * z 5 + z 1 * z 3 * z 5 + z 1 * z 4 * z 5 + z 3 * z 6 + z 0 * z 3 * z 6 +
      z 1 * z 3 * z 6 + z 2 * z 3 * z 6 + z 4 * z 6 + z 1 * z 4 * z 6 + z 2 * z 4 * z 6 +
      z 0 * z 3 * z 4 * z 6 + z 2 * z 3 * z 4 * z 6 + z 5 * z 6 + z 0 * z 5 * z 6 +
      z 1 * z 5 * z 6 + z 0 * z 3 * z 5 * z 6 + z 4 * z 5 * z 6 + z 0 * z 4 * z 5 * z 6 +
      z 1 * z 4 * z 5 * z 6 + z 2 * z 4 * z 5 * z 6 + z 2 * z 3 * z 7 + z 1 * z 4 * z 7 +
      z 0 * z 3 * z 4 * z 7 + z 1 * z 3 * z 4 * z 7 + z 0 * z 5 * z 7 + z 1 * z 3 * z 5 * z 7 +
      z 2 * z 3 * z 5 * z 7 + z 2 * z 4 * z 5 * z 7 + z 6 * z 7 + z 3 * z 6 * z 7 +
      z 4 * z 6 * z 7 + z 5 * z 6 * z 7 + z 4 * z 5 * z 6 * z 7 := rfl

lemma forNat_zero {α : Type*} (f : Nat → α → α) (acc : α) : forNat 0 f acc = acc := rfl

lemma forNat_succ {α : Type*} (n : Nat) (f : Nat → α → α) (acc : α) :
    forNat (n + 1) f acc = forNat n f (f n acc) := rfl

lemma allNat_zero (f : Nat → Bool) : allNat 0 f = true := rfl

lemma allNat_succ (n : Nat) (f : Nat → Bool) :
    allNat (n + 1) f = (f n && allNat n f) := rfl

lemma parity8_def (x : Nat) :
    parity8 x =
      let x1 := x ^^^ (x >>> 4)
      let x2 := x1 ^^^ (x1 >>> 2)
      (x2 ^^^ (x2 >>> 1)) &&& 1 := rfl

lemma parity5_def (x : Nat) :
    parity5 x =
      let x1 := x ^^^ (x >>> 3)
      (x1 ^^^ (x1 >>> 1) ^^^ (x1 >>> 2)) &&& 1 := rfl

lemma parity12_def (x : Nat) :
    parity12 x =
      let x1 := x ^^^ (x >>> 6)
      let x2 := x1 ^^^ (x1 >>> 3)
      let x3 := x2 ^^^ (x2 >>> 1)
      (x3 ^^^ (x2 >>> 2)) &&& 1 := rfl

lemma parity20_def (x : Nat) :
    parity20 x =
      let x1 := x ^^^ (x >>> 10)
      let x2 := x1 ^^^ (x1 >>> 5)
      let x3 := x2 ^^^ (x2 >>> 2)
      let x4 := x3 ^^^ (x3 >>> 1)
      (x4 ^^^ (x2 >>> 4)) &&& 1 := rfl

lemma dot3_def (a b : Nat) :
    dot3 a b = let x := a &&& b; (x ^^^ (x >>> 1) ^^^ (x >>> 2)) &&& 1 := rfl

lemma getPi_def (w : Nat) : getPi w = (piPackVal >>> (w <<< 2)) &&& 7 := rfl

lemma getH_def (w : Nat) : getH w = (hMaskVal >>> w) &&& 1 := rfl

lemma fFast_def (x w : Nat) : fFast x w = (dot3 x (getPi w)) ^^^ (getH w) := rfl

lemma fwhtList_zero (xs : List Int) : fwhtList 0 xs = xs := rfl

lemma fwhtList_succ (k : Nat) (xs : List Int) :
    fwhtList (k + 1) xs =
      let n := 1 <<< k
      let l0 := fwhtList k (xs.take n)
      let l1 := fwhtList k (xs.drop n)
      List.zipWith (· + ·) l0 l1 ++ List.zipWith (· - ·) l0 l1 := rfl

lemma natTree_insert_leaf (x : Nat) : NatTree.insert x .leaf = .node x .leaf .leaf := rfl

lemma natTree_insert_node (x y : Nat) (l r : NatTree) :
    NatTree.insert x (.node y l r) =
      if x < y then .node y (l.insert x) r
      else if y < x then .node y l (r.insert x)
      else .node y l r := rfl

lemma natTree_mem_leaf (x : Nat) : NatTree.mem x .leaf = false := rfl

lemma natTree_mem_node (x y : Nat) (l r : NatTree) :
    NatTree.mem x (.node y l r) =
      if x < y then l.mem x else if y < x then r.mem x else true := rfl

lemma sub3Tree_def :
    sub3Tree = sub3List.foldl (fun t x ↦ t.insert x.2.2.2.2.2.2.2.2) .leaf := rfl

lemma chkMax1_nil (seen : Nat) : chkMax1 [] seen = true := rfl

lemma chkMax1_cons (m : Nat) (rest : List Nat) (seen : Nat) :
    chkMax1 (m :: rest) seen =
      if (seen &&& m) != 0 then false else chkMax1 rest (seen ||| m) := rfl

lemma checkMax2_nil (b1 b2 : Nat) : checkMax2 [] b1 b2 = true := rfl

lemma checkMax2_cons (m : Nat) (rest : List Nat) (b1 b2 : Nat) :
    checkMax2 (m :: rest) b1 b2 =
      if (b2 &&& m) != 0 then false else checkMax2 rest (b1 ||| m) (b2 ||| (b1 &&& m)) := rfl

lemma checkMax8_nil (b1 b2 b4 b8 : Nat) : checkMax8 [] b1 b2 b4 b8 = true := rfl

lemma checkMax8_cons (m : Nat) (rest : List Nat) (b1 b2 b4 b8 : Nat) :
    checkMax8 (m :: rest) b1 b2 b4 b8 =
      if (b8 &&& m) != 0 then false
      else
        let c1 := b1 &&& m; let b1' := b1 ^^^ m
        let c2 := b2 &&& c1; let b2' := b2 ^^^ c1
        let c4 := b4 &&& c2; let b4' := b4 ^^^ c2
        checkMax8 rest b1' b2' b4' (b8 ||| c4) := rfl

lemma lowestBitIdx12_def (x : Nat) :
    lowestBitIdx12 x =
      if (x &&& 1) != 0 then 0 else if (x &&& 2) != 0 then 1
      else if (x &&& 4) != 0 then 2 else if (x &&& 8) != 0 then 3
      else if (x &&& 16) != 0 then 4 else if (x &&& 32) != 0 then 5
      else if (x &&& 64) != 0 then 6 else if (x &&& 128) != 0 then 7
      else if (x &&& 256) != 0 then 8 else if (x &&& 512) != 0 then 9
      else if (x &&& 1024) != 0 then 10 else if (x &&& 2048) != 0 then 11
      else 12 := rfl

lemma insertRow_def (row : Nat) (pivs : List (Nat × Nat)) (nulls : List Nat) :
    insertRow row pivs nulls =
      let r := pivs.foldr
        (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc) row
      let coeff := r &&& 0xfff
      if coeff == 0 then
        let rm := r >>> 12
        (pivs, if rm == 0 then nulls else rm :: nulls)
      else
        let p := lowestBitIdx12 coeff
        ((p, r) :: pivs, nulls) := rfl

lemma backReduce_nil : backReduce [] = [] := rfl

lemma backReduce_cons (p r : Nat) (rest : List (Nat × Nat)) :
    backReduce ((p, r) :: rest) =
      let rrefRest := backReduce rest
      (p, r) :: rrefRest.map fun (col, prow) ↦
        (col, if ((prow >>> p) &&& 1) != 0 then prow ^^^ r else prow) := rfl

lemma enumSolsFast_def (rrefMasks : List (Nat × Nat)) (kerVecs : List Nat) (rhsVec : Nat) :
    enumSolsFast rrefMasks kerVecs rhsVec =
      let xBase := rrefMasks.foldl (fun a (p, rm) ↦
        if parity20 (rhsVec &&& rm) != 0 then a ||| (1 <<< p) else a) 0
      enumSolsFast.span xBase kerVecs := rfl

lemma prepHyper_def (uw alpha : Nat) :
    prepHyper uw alpha =
      let hd := hyperData alpha
      let j0 := hd.2.2.1; let j1 := hd.2.2.2.1
      let j2 := hd.2.2.2.2.1; let j3 := hd.2.2.2.2.2.1
      let b0 := hd.2.2.2.2.2.2.1; let b1 := hd.2.2.2.2.2.2.2.1
      let b2 := hd.2.2.2.2.2.2.2.2 &&& 0xff; let b3 := hd.2.2.2.2.2.2.2.2 >>> 8
      prepHyper.build uw alpha j0 j1 j2 j3 b0 b1 b2 b3 pairsCW 0 [] [] 0 0 0 0 := rfl

lemma spanMask3_def (a b c : Nat) :
    spanMask3 a b c =
      (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< (a ^^^ b)) |||
      (1 <<< (a ^^^ c)) ||| (1 <<< (b ^^^ c)) ||| (1 <<< (a ^^^ b ^^^ c)) := rfl

lemma spanMask2_def (a b : Nat) :
    spanMask2 a b = (1 <<< a) ||| (1 <<< b) ||| (1 <<< (a ^^^ b)) := rfl

lemma dim1CMaskExact_def (u fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 pa phi1 phi2 phi3 : Nat) :
    dim1CMaskExact u fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 pa phi1 phi2 phi3 =
      let pax := if (ax &&& 1) != 0 then 0 else if (ax &&& 2) != 0 then 1 else 2
      let kx0 := if 0 < pax then 0 else 1
      let kx1 := if 1 < pax then 1 else 2
      let l1 := z1 &&& 7; let l2 := z2 &&& 7; let l3 := z3 &&& 7
      forNat 4 (fun mx acc0 ↦
        let xBase := ((mx &&& 1) <<< kx0) ||| (((mx >>> 1) &&& 1) <<< kx1)
        let cx := xBase ||| ((pa ^^^ dot3 xBase ax) <<< pax)
        let rhs1 := phi1 ^^^ dot3 cx l1
        let rhs2 := phi2 ^^^ dot3 cx l2
        let rhs3 := phi3 ^^^ dot3 cx l3
        forNat 4 (fun mw acc1 ↦
          let wBase := ((mw &&& 1) <<< q0) ||| (((mw >>> 1) &&& 1) <<< q1)
          let c_p2 := rhs3 ^^^ parity5 (wBase &&& w3)
          let wTmp2 := wBase ||| (c_p2 <<< p2)
          let c_p1 := rhs2 ^^^ parity5 (wTmp2 &&& w2)
          let wTmp1 := wTmp2 ||| (c_p1 <<< p1)
          let c_p0 := rhs1 ^^^ parity5 (wTmp1 &&& w1)
          let cw := wTmp1 ||| (c_p0 <<< p0)
          let c := cx ||| (cw <<< 3)
          if ((whNegMaskVal >>> c) &&& 1) == (fu ^^^ parity8 (c &&& u))
          then acc1 ||| (1 <<< c) else acc1) acc0) 0 := rfl

lemma chk15_def (ux uw fu delta b0 b1 b2 b3 l0 l1 l2 l3 phi0 phi1 phi2 phi3 : Nat) :
    chk15 ux uw fu delta b0 b1 b2 b3 l0 l1 l2 l3 phi0 phi1 phi2 phi3 =
      allNat 15 fun m0 ↦
        let m := m0 + 1
        let lx := (if (m &&& 1) != 0 then l0 else 0) ^^^
                  (if (m &&& 2) != 0 then l1 else 0) ^^^
                  (if (m &&& 4) != 0 then l2 else 0) ^^^
                  (if (m &&& 8) != 0 then l3 else 0)
        let bw := (if (m &&& 1) != 0 then b0 else 0) ^^^
                  (if (m &&& 2) != 0 then b1 else 0) ^^^
                  (if (m &&& 4) != 0 then b2 else 0) ^^^
                  (if (m &&& 8) != 0 then b3 else 0)
        let ep := (if (m &&& 1) != 0 then phi0 else 0) ^^^
                  (if (m &&& 2) != 0 then phi1 else 0) ^^^
                  (if (m &&& 4) != 0 then phi2 else 0) ^^^
                  (if (m &&& 8) != 0 then phi3 else 0)
        (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ delta) == ep := rfl

lemma checkDim1Plus_def :
    checkDim1Plus =
      allNat 32 fun uw ↦
        allNat 7 fun ax0 ↦
          let ax := ax0 + 1
          let zMask := forNat 32 (fun w m ↦
            if dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
          sub3List.all fun (_, _, _, _, _, _, _, _, sm) ↦ (zMask &&& sm) != 0 := rfl

lemma checkDim2Plus_def :
    checkDim2Plus =
      allNat 32 fun uw ↦
        let p0 := getPi uw
        allNat 7 fun perp0 ↦
          let perp := perp0 + 1
          let kOut := if (perp &&& 1) != 0 then 1 else if (perp &&& 2) != 0 then 2 else 4
          let okMask := forNat 32 (fun w m ↦
            let d := getPi (uw ^^^ w) ^^^ p0
            if d == 0 || d == perp then m ||| (1 <<< w) else m) 0
          sub2List.all fun (w1, w2, sm) ↦
            if (okMask &&& sm) != sm then true
            else
              allNat 8 fun ux ↦
                let fu := fFast ux uw
                let checkPair (b1 b2 : Nat) :=
                  (fu ^^^ fFast (ux ^^^ b1) (uw ^^^ w1) ^^^
                    fFast (ux ^^^ b2) (uw ^^^ w2) ^^^
                    fFast (ux ^^^ b1 ^^^ b2) (uw ^^^ w1 ^^^ w2)) == 0
                !(checkPair 0 0 || checkPair 0 kOut || checkPair kOut 0 ||
                  checkPair kOut kOut) := rfl

lemma dim3AnyMask_def (u fu ux uw : Nat) :
    dim3AnyMask u fu ux uw =
      let pU := getPi uw
      forNat 31 (fun w0m acc ↦
        let w0 := w0m + 1
        if getPi (uw ^^^ w0) != pU then acc
        else
          let phi_w0 := fFast ux (uw ^^^ w0) ^^^ fu
          forNat 32 (fun cw a ↦
            if parity5 (cw &&& w0) != phi_w0 then a
            else
              let c := pU ||| (cw <<< 3)
              if ((whNegMaskVal >>> c) &&& 1) == (fu ^^^ parity8 (c &&& u))
              then a ||| (1 <<< c) else a) acc) 0 := rfl

lemma checkUwAll_def (uw : Nat) :
    checkUwAll uw = (checkGraphBothUw uw && checkDim1MinusUw uw) := rfl

lemma checkGraphBothUw_def (uw : Nat) :
    checkGraphBothUw uw =
      let hypers := forNat 31 (fun a0 acc ↦ prepHyper uw (a0 + 1) :: acc) []
      allNat 8 fun ux ↦
        let u := ux ||| (uw <<< 3)
        let fu := fFast ux uw
        let getCands (delta : Nat) :=
          let dMask := if delta == 1 then 0xfffff else 0
          hypers.foldl (fun acc (alpha, j0, j1, j2, j3, b0, b1, b2, b3, rrefMasks,
              nulls, kerVecs, rBase, m0, m1, m2) ↦
            let rVec := rBase ^^^ dMask ^^^
              (if (ux &&& 1) != 0 then m0 else 0) ^^^
              (if (ux &&& 2) != 0 then m1 else 0) ^^^
              (if (ux &&& 4) != 0 then m2 else 0)
            if nulls.any (fun nm ↦ parity20 (rVec &&& nm) != 0) then acc
            else
              (enumSolsFast rrefMasks kerVecs rVec).foldl (fun acc2 xm ↦
                let l0 := xm &&& 7; let l1 := (xm >>> 3) &&& 7
                let l2 := (xm >>> 6) &&& 7; let l3 := (xm >>> 9) &&& 7
                let phi0 := fFast (ux ^^^ l0) (uw ^^^ b0) ^^^ fu ^^^ delta
                let phi1 := fFast (ux ^^^ l1) (uw ^^^ b1) ^^^ fu ^^^ delta
                let phi2 := fFast (ux ^^^ l2) (uw ^^^ b2) ^^^ fu ^^^ delta
                let phi3 := fFast (ux ^^^ l3) (uw ^^^ b3) ^^^ fu ^^^ delta
                if chk15 ux uw fu delta b0 b1 b2 b3 l0 l1 l2 l3 phi0 phi1 phi2 phi3 then
                  (alpha, j0, j1, j2, j3, l0, l1, l2, l3, phi0, phi1, phi2, phi3) :: acc2
                else acc2) acc) []
        let cMinus := getCands 1
        let msMinus := cMinus.map fun (alpha, j0, j1, j2, j3, l0, l1, l2, l3, p0, p1, p2, p3) ↦
          candCMask u fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3
        if !checkMax2 msMinus 0 0 then false
        else
          let cPlus := getCands 0
          let d3m := dim3AnyMask u fu ux uw
          if cPlus.length + (if d3m != 0 then 1 else 0) <= 8 then true
          else
            let msPlus := cPlus.map fun (alpha, j0, j1, j2, j3, l0, l1, l2, l3, p0, p1, p2, p3) ↦
              candCMask u fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3
            let msAll := if d3m != 0 then d3m :: msPlus else msPlus
            checkMax8 msAll 0 0 0 0 := rfl

lemma checkDim1MinusUw_def (uw : Nat) :
    checkDim1MinusUw uw =
      let s3 := sub3List
      let pU := getPi uw
      let cands3 := forNat 7 (fun ax0 acc ↦
        let ax := ax0 + 1
        let zMask := forNat 32 (fun w m ↦
          if dot3 ax (getPi (uw ^^^ w) ^^^ pU) != 0 then m ||| (1 <<< w) else m) 0
        s3.foldl (fun a (p0, p1, p2, q0, q1, w1, w2, w3, sm) ↦
          if (zMask &&& sm) == sm then (ax, p0, p1, p2, q0, q1, w1, w2, w3) :: a else a) acc) []
      if cands3.isEmpty then true
      else
        allNat 8 fun ux ↦
          let u := ux ||| (uw <<< 3)
          let fu := fFast ux uw
          let cands := cands3.foldl (fun acc (ax, p0, p1, p2, q0, q1, w1, w2, w3) ↦
            let pbit := if (ax &&& 1) != 0 then 1 else if (ax &&& 2) != 0 then 2 else 4
            let reps := forNat 8 (fun x l ↦ if (x &&& pbit) == 0 then x :: l else l) []
            let phi_ax := fFast (ux ^^^ ax) uw ^^^ fu ^^^ 1
            reps.foldl (fun acc1 l1 ↦
              let z1 := l1 ||| (w1 <<< 3); let f_z1 := fFast (ux ^^^ l1) (uw ^^^ w1)
              reps.foldl (fun acc2 l2 ↦
                let z2 := l2 ||| (w2 <<< 3); let f_z2 := fFast (ux ^^^ l2) (uw ^^^ w2)
                if (fu ^^^ f_z1 ^^^ f_z2 ^^^
                    fFast (ux ^^^ l1 ^^^ l2) (uw ^^^ w1 ^^^ w2)) != 1 then acc2
                else
                  reps.foldl (fun acc3 l3 ↦
                    let z3 := l3 ||| (w3 <<< 3); let f_z3 := fFast (ux ^^^ l3) (uw ^^^ w3)
                    if (fu ^^^ f_z1 ^^^ f_z3 ^^^
                        fFast (ux ^^^ l1 ^^^ l3) (uw ^^^ w1 ^^^ w3)) != 1 then acc3
                    else if (fu ^^^ f_z2 ^^^ f_z3 ^^^
                        fFast (ux ^^^ l2 ^^^ l3) (uw ^^^ w2 ^^^ w3)) != 1 then acc3
                    else
                      let phi1 := f_z1 ^^^ fu ^^^ 1; let phi2 := f_z2 ^^^ fu ^^^ 1
                      let phi3 := f_z3 ^^^ fu ^^^ 1
                      let ok := allNat 15 fun m0 ↦
                        let m := m0 + 1
                        let lx := (if (m &&& 1) != 0 then ax else 0) ^^^
                                  (if (m &&& 2) != 0 then l1 else 0) ^^^
                                  (if (m &&& 4) != 0 then l2 else 0) ^^^
                                  (if (m &&& 8) != 0 then l3 else 0)
                        let bw := (if (m &&& 2) != 0 then w1 else 0) ^^^
                                  (if (m &&& 4) != 0 then w2 else 0) ^^^
                                  (if (m &&& 8) != 0 then w3 else 0)
                        let ep := (if (m &&& 1) != 0 then phi_ax else 0) ^^^
                                  (if (m &&& 2) != 0 then phi1 else 0) ^^^
                                  (if (m &&& 4) != 0 then phi2 else 0) ^^^
                                  (if (m &&& 8) != 0 then phi3 else 0)
                        (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ 1) == ep
                      if ok then
                        (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
                          phi_ax, phi1, phi2, phi3) :: acc3
                      else acc3) acc2) acc1) acc) []
          if cands.length <= 1 then true
          else
            let cMasks := cands.map fun (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
                pa, p1', p2', p3') ↦
              dim1CMaskExact u fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 pa p1' p2' p3'
            chkMax1 cMasks 0 := rfl

end Papers.arxiv_2310_10162
