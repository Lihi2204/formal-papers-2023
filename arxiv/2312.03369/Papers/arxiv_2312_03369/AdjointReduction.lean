module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bansal, Pramod Subramanyan, Satyadev
   Nandakumar, "Analysis of Linux-PRNG (Pseudo Random Number Generator)", arXiv:2312.03369,
   https://arxiv.org/abs/2312.03369. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03369.Defs

/-!
# Balanced Dual-Certificate Tree and Pure-`Nat` Adjoint Evaluator (88 Bytes)

Defines the pure-`Nat` balanced-tree dual certificate representation (`CertTree`), the `GF(2)`
adjoint evaluator (`evalCert`), and the kernel-decidable certificate checker (`checkTree`) used to
verify 88-byte output-pool injectivity (Formula-1, `eq:1`, `main.tex:350, 361`) unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2312_03369.CertTree`: balanced binary tree storing 608-bit dual masks split into
  two `≤ 320`-bit `Nat` limbs `(lo, hi)`.
* `Papers.arxiv_2312_03369.evalCert`: pure-`Nat` adjoint evaluator mapping a dual mask over
  middle steps `t = 24..42` to the induced `448`-bit linear functional on `(b[0..23], b[56..87])`.
* `Papers.arxiv_2312_03369.checkTree`: verifies that each leaf `j ∈ [lo, hi)` produces the unit
  functional `1 <<< j`.

## Main results

* `Papers.arxiv_2312_03369.exists_cert_of_checkTree`: extracts a passing `(lo, hi)` certificate
  for every coordinate `j ∈ [i, lim)` from `checkTree mode tree i lim = true`.
-/

public section

namespace Papers.arxiv_2312_03369

/-- Balanced binary tree of dual certificates, with each 19-word (608-bit) mask split into a
low 10-word limb `lo` (320 bits) and a high 9-word limb `hi` (288 bits). -/
inductive CertTree where
  /-- Leaf holding one 19-word dual mask `(lo, hi)`. -/
  | leaf (lo hi : Nat)
  /-- Internal binary split node. -/
  | node (l r : CertTree)

/-- 32-bit parity (`0` or `1`) computed via 5 XOR-folds. -/
@[expose] def parity32 (x : Nat) : Nat :=
  let x := Nat.xor x (Nat.shiftRight x 16)
  let x := Nat.xor x (Nat.shiftRight x 8)
  let x := Nat.xor x (Nat.shiftRight x 4)
  let x := Nat.xor x (Nat.shiftRight x 2)
  Nat.land (Nat.xor x (Nat.shiftRight x 1)) 1

/-- Adjoint of `twistStep1` on 32-bit words represented as `Nat`. -/
@[expose] def twist1AdjNat (a : Nat) : Nat :=
  Nat.xor (Nat.land (Nat.shiftLeft a 1) 0xffffffff) (parity32 (Nat.land a 0xedb88320))

/-- Adjoint of `twistStep` (three applications of `twist1AdjNat`). -/
@[expose] def twistAdjNat (a : Nat) : Nat :=
  twist1AdjNat (twist1AdjNat (twist1AdjNat a))

/-- Adjoint of `twistStep1Inv` on 32-bit words represented as `Nat`. -/
@[expose] def twist1InvAdjNat (a : Nat) : Nat :=
  Nat.xor (Nat.shiftRight a 1)
    (if parity32 (Nat.land a 0xdb710641) == 1 then 0x80000000 else 0)

/-- Adjoint of `twistStepInv` (three applications of `twist1InvAdjNat`). -/
@[expose] def twistInvAdjNat (a : Nat) : Nat :=
  twist1InvAdjNat (twist1InvAdjNat (twist1InvAdjNat a))

/-- 32-bit left rotation on `Nat` (`w < 2^32`). -/
@[expose] def rol32Nat (w s : Nat) : Nat :=
  let s := s % 32
  if s == 0 then Nat.land w 0xffffffff
  else Nat.land (Nat.lor (Nat.shiftLeft w s) (Nat.shiftRight w (32 - s))) 0xffffffff

/-- 32-bit right rotation on `Nat` (`w < 2^32`). -/
@[expose] def ror32Nat (w s : Nat) : Nat :=
  let s := s % 32
  if s == 0 then Nat.land w 0xffffffff
  else Nat.land (Nat.lor (Nat.shiftRight w s) (Nat.shiftLeft w (32 - s))) 0xffffffff

/-- 8-bit rotated byte window mask `rotateWord mode 0xff#32 s` as a 32-bit `Nat`. -/
@[expose] def rotWindowMask (mode : RotationMode) (s : Nat) : Nat :=
  match mode with
  | .left => rol32Nat 0xff s
  | .right => ror32Nat 0xff s

/-- Inverse / adjoint rotation on 32-bit `Nat`. -/
@[expose] def rotAdjNat (mode : RotationMode) (w s : Nat) : Nat :=
  match mode with
  | .left => ror32Nat w s
  | .right => rol32Nat w s

/-- Deterministic `input_rotate` value at step `t` for the 32-word output pool starting from
`addPtr = 0`, `inputRotate = 0`. -/
@[expose] def shiftAt (t : Nat) : Nat := (t * 7 + (t / 32) * 7) % 32

/-- Extract 32-bit word `i` from a packed multi-word `Nat`. -/
@[expose] def getWNat (cx i : Nat) : Nat :=
  Nat.land (Nat.shiftRight cx (i * 32)) 0xffffffff

/-- Word-slot bitmask for the tap terms of middle step `t ∈ [24, 42]`. -/
@[expose] def midMask (t : Nat) : Nat :=
  let m := Nat.shiftLeft 1 ((t - 1) * 32) + Nat.shiftLeft 1 ((t - 7) * 32)
    + Nat.shiftLeft 1 ((t - 14) * 32) + Nat.shiftLeft 1 ((t - 19) * 32)
  let m := if t >= 26 then m + Nat.shiftLeft 1 ((t - 26) * 32) else m
  if t >= 32 then m + Nat.shiftLeft 1 ((t - 32) * 32) else m

/-- Word-slot bitmask for the tap terms of front step `t ∈ [0, 23]`. -/
@[expose] def frontMask (t : Nat) : Nat :=
  let m := if t >= 1 then Nat.shiftLeft 1 ((t - 1) * 32) else 0
  let m := if t >= 7 then m + Nat.shiftLeft 1 ((t - 7) * 32) else m
  let m := if t >= 14 then m + Nat.shiftLeft 1 ((t - 14) * 32) else m
  if t >= 19 then m + Nat.shiftLeft 1 ((t - 19) * 32) else m

/-- Word-slot bitmask for the tap terms of backward step `t = u + 32` (`u ∈ [24, 55]`). -/
@[expose] def backMask (u : Nat) : Nat :=
  let t := u + 32
  let m := if t - 1 < 56 then Nat.shiftLeft 1 ((t - 1) * 32) else 0
  let m := if t - 7 < 56 then m + Nat.shiftLeft 1 ((t - 7) * 32) else m
  let m := if t - 14 < 56 then m + Nat.shiftLeft 1 ((t - 14) * 32) else m
  let m := if t - 19 < 56 then m + Nat.shiftLeft 1 ((t - 19) * 32) else m
  if t - 26 < 56 then m + Nat.shiftLeft 1 ((t - 26) * 32) else m

/-- Single middle-equation adjoint contribution for index `idx ∈ [0, 18]` (`t = 24 + idx`). -/
@[expose] def midContrib (mode : RotationMode) (lo hi idx : Nat) : Nat :=
  let t := 24 + idx
  let raw := if idx < 10 then getWNat lo idx else getWNat hi (idx - 10)
  let m := Nat.land raw (Nat.xor 0xffffffff (rotWindowMask mode (shiftAt t)))
  Nat.xor (Nat.shiftLeft (twistInvAdjNat m) (t * 32)) (m * midMask t)

/-- Divide-and-conquer accumulation of middle contributions for `idx ∈ [i, min(i + 2^d, lim))`. -/
@[expose] def accumMidTree (mode : RotationMode) (lo hi : Nat) : Nat → Nat → Nat → Nat
  | 0, i, lim => if i < lim then midContrib mode lo hi i else 0
  | d + 1, i, lim =>
    if i < lim then
      Nat.xor (accumMidTree mode lo hi d i lim)
        (accumMidTree mode lo hi d (i + Nat.shiftLeft 1 d) lim)
    else 0

/-- Back-propagate front dual coefficients `cx[23..0]` to extract the 24-byte functional on
`b[0..23]`. -/
@[expose] def propFront (mode : RotationMode) : Nat → Nat → Nat → Nat
  | 0, _, out => out
  | k + 1, cx, out =>
    let t := k
    let c := twistAdjNat (getWNat cx t)
    let b := Nat.land (rotAdjNat mode c (shiftAt t)) 0xff
    propFront mode k (Nat.xor cx (c * frontMask t)) (Nat.lor out (Nat.shiftLeft b (8 * t)))

/-- Forward-propagate back dual coefficients `cx[24..55]` to extract the 32-byte functional on
`b[56..87]` at byte positions `24..55` of `out`. -/
@[expose] def propBack (mode : RotationMode) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, out => out
  | rem + 1, u, cx, out =>
    let c := getWNat cx u
    let b := Nat.land (rotAdjNat mode c (shiftAt (u + 32))) 0xff
    propBack mode rem (u + 1) (Nat.xor cx (c * backMask u))
      (Nat.lor out (Nat.shiftLeft b (8 * u)))

/-- Evaluate one dual certificate `(lo, hi)` to a 448-bit functional over `(b[0..23], b[56..87])`.
-/
@[expose] def evalCert (mode : RotationMode) (lo hi : Nat) : Nat :=
  let cx := accumMidTree mode lo hi 5 0 19
  let out1 := propFront mode 24 cx 0
  propBack mode 32 24 cx out1

/-- Check that `tree` covers every coordinate `j ∈ [lo, hi)` with `evalCert mode l h = 1 <<< j`. -/
@[expose] def checkTree (mode : RotationMode) : CertTree → Nat → Nat → Bool
  | .leaf lo hi, i, lim => lim == i + 1 && evalCert mode lo hi == Nat.shiftLeft 1 i
  | .node l r, i, lim =>
    let mid := (i + lim) / 2
    checkTree mode l i mid && checkTree mode r mid lim

/-- Extract a verified certificate `(lo, hi)` for any coordinate `j ∈ [i, lim)` from a passing
`checkTree`. -/
theorem exists_cert_of_checkTree {mode : RotationMode} {tree : CertTree} {i lim j : Nat}
    (hcheck : checkTree mode tree i lim = true) (hlo : i ≤ j) (hhi : j < lim) :
    ∃ lo hi : Nat, evalCert mode lo hi = Nat.shiftLeft 1 j := by
  induction tree generalizing i lim with
  | leaf lo hi =>
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hcheck
    have hj : j = i := by omega
    subst hj
    exact ⟨lo, hi, hcheck.2⟩
  | node l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at hcheck
    by_cases hmid : j < (i + lim) / 2
    · exact ihl hcheck.1 hlo hmid
    · exact ihr hcheck.2 (by omega) hhi

/-! ### Semantic evaluation and recurrence equations -/

/-- Five-fold XOR formula for `parity32`. -/
theorem parity32_eq (x : Nat) :
    parity32 x =
      let x := Nat.xor x (Nat.shiftRight x 16)
      let x := Nat.xor x (Nat.shiftRight x 8)
      let x := Nat.xor x (Nat.shiftRight x 4)
      let x := Nat.xor x (Nat.shiftRight x 2)
      Nat.land (Nat.xor x (Nat.shiftRight x 1)) 1 := rfl

/-- Evaluation equation for `twist1AdjNat`. -/
theorem twist1AdjNat_eq (a : Nat) :
    twist1AdjNat a =
      Nat.xor (Nat.land (Nat.shiftLeft a 1) 0xffffffff) (parity32 (Nat.land a 0xedb88320)) := rfl

/-- Three-step expansion of `twistAdjNat`. -/
theorem twistAdjNat_eq (a : Nat) :
    twistAdjNat a = twist1AdjNat (twist1AdjNat (twist1AdjNat a)) := rfl

/-- Evaluation equation for `twist1InvAdjNat`. -/
theorem twist1InvAdjNat_eq (a : Nat) :
    twist1InvAdjNat a =
      Nat.xor (Nat.shiftRight a 1)
        (if parity32 (Nat.land a 0xdb710641) == 1 then 0x80000000 else 0) := rfl

/-- Three-step expansion of `twistInvAdjNat`. -/
theorem twistInvAdjNat_eq (a : Nat) :
    twistInvAdjNat a = twist1InvAdjNat (twist1InvAdjNat (twist1InvAdjNat a)) := rfl

/-- Evaluation equation for `rol32Nat`. -/
theorem rol32Nat_eq (w s : Nat) :
    rol32Nat w s =
      let s := s % 32
      if s == 0 then Nat.land w 0xffffffff
      else Nat.land (Nat.lor (Nat.shiftLeft w s) (Nat.shiftRight w (32 - s))) 0xffffffff := rfl

/-- Evaluation equation for `ror32Nat`. -/
theorem ror32Nat_eq (w s : Nat) :
    ror32Nat w s =
      let s := s % 32
      if s == 0 then Nat.land w 0xffffffff
      else Nat.land (Nat.lor (Nat.shiftRight w s) (Nat.shiftLeft w (32 - s))) 0xffffffff := rfl

/-- Left-rotation branch of `rotAdjNat`. -/
theorem rotAdjNat_left (w s : Nat) : rotAdjNat .left w s = ror32Nat w s := rfl

/-- Right-rotation branch of `rotAdjNat`. -/
theorem rotAdjNat_right (w s : Nat) : rotAdjNat .right w s = rol32Nat w s := rfl

/-- Closed-form formula for `shiftAt`. -/
theorem shiftAt_eq (t : Nat) : shiftAt t = (t * 7 + (t / 32) * 7) % 32 := rfl

/-- Extraction formula for `getWNat`. -/
theorem getWNat_eq (cx i : Nat) :
    getWNat cx i = Nat.land (Nat.shiftRight cx (i * 32)) 0xffffffff := rfl

/-- Word-mask formula for `midMask`. -/
theorem midMask_eq (t : Nat) :
    midMask t =
      let m := Nat.shiftLeft 1 ((t - 1) * 32) + Nat.shiftLeft 1 ((t - 7) * 32)
        + Nat.shiftLeft 1 ((t - 14) * 32) + Nat.shiftLeft 1 ((t - 19) * 32)
      let m := if t >= 26 then m + Nat.shiftLeft 1 ((t - 26) * 32) else m
      if t >= 32 then m + Nat.shiftLeft 1 ((t - 32) * 32) else m := rfl

/-- Word-mask formula for `frontMask`. -/
theorem frontMask_eq (t : Nat) :
    frontMask t =
      let m := if t >= 1 then Nat.shiftLeft 1 ((t - 1) * 32) else 0
      let m := if t >= 7 then m + Nat.shiftLeft 1 ((t - 7) * 32) else m
      let m := if t >= 14 then m + Nat.shiftLeft 1 ((t - 14) * 32) else m
      if t >= 19 then m + Nat.shiftLeft 1 ((t - 19) * 32) else m := rfl

/-- Word-mask formula for `backMask`. -/
theorem backMask_eq (u : Nat) :
    backMask u =
      let t := u + 32
      let m := if t - 1 < 56 then Nat.shiftLeft 1 ((t - 1) * 32) else 0
      let m := if t - 7 < 56 then m + Nat.shiftLeft 1 ((t - 7) * 32) else m
      let m := if t - 14 < 56 then m + Nat.shiftLeft 1 ((t - 14) * 32) else m
      let m := if t - 19 < 56 then m + Nat.shiftLeft 1 ((t - 19) * 32) else m
      if t - 26 < 56 then m + Nat.shiftLeft 1 ((t - 26) * 32) else m := rfl

/-- Base step of `accumMidTree`. -/
theorem accumMidTree_zero (mode : RotationMode) (lo hi i lim : Nat) :
    accumMidTree mode lo hi 0 i lim = if i < lim then midContrib mode lo hi i else 0 := rfl

/-- Recursive step of `accumMidTree`. -/
theorem accumMidTree_succ (mode : RotationMode) (lo hi d i lim : Nat) :
    accumMidTree mode lo hi (d + 1) i lim =
      if i < lim then
        Nat.xor (accumMidTree mode lo hi d i lim)
          (accumMidTree mode lo hi d (i + Nat.shiftLeft 1 d) lim)
      else 0 := rfl

/-- Base step of `propFront`. -/
theorem propFront_zero (mode : RotationMode) (cx out : Nat) :
    propFront mode 0 cx out = out := rfl

/-- Recursive step of `propFront`. -/
theorem propFront_succ (mode : RotationMode) (k cx out : Nat) :
    propFront mode (k + 1) cx out =
      let c := twistAdjNat (getWNat cx k)
      let b := Nat.land (rotAdjNat mode c (shiftAt k)) 0xff
      propFront mode k (Nat.xor cx (c * frontMask k))
        (Nat.lor out (Nat.shiftLeft b (8 * k))) := rfl

/-- Base step of `propBack`. -/
theorem propBack_zero (mode : RotationMode) (u cx out : Nat) :
    propBack mode 0 u cx out = out := rfl

/-- Recursive step of `propBack`. -/
theorem propBack_succ (mode : RotationMode) (rem u cx out : Nat) :
    propBack mode (rem + 1) u cx out =
      let c := getWNat cx u
      let b := Nat.land (rotAdjNat mode c (shiftAt (u + 32))) 0xff
      propBack mode rem (u + 1) (Nat.xor cx (c * backMask u))
        (Nat.lor out (Nat.shiftLeft b (8 * u))) := rfl

/-- Node equation for `checkTree`. -/
theorem checkTree_node (mode : RotationMode) (l r : CertTree) (i lim : Nat) :
    checkTree mode (.node l r) i lim =
      (checkTree mode l i ((i + lim) / 2) && checkTree mode r ((i + lim) / 2) lim) := rfl

end Papers.arxiv_2312_03369
