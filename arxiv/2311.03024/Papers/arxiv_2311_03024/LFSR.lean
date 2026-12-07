module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Mishra, Kanaka Raju Pandiri, Anupama
   Arjun Pandit, Lucy Sharma, "Non Deterministic Pseudorandom Generator for Quantum Key
   Distribution", arXiv:2311.03024, https://arxiv.org/abs/2311.03024. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# Four-LFSR Sequence Generation and Output-Rate Formula (`arXiv:2311.03024`, Section 3.3)

This module formalizes Section 3.3 (*LFSR Sequence Generation*, `main.tex:232-325`) of
`arXiv:2311.03024`, covering:

* **Bank layout & Formalization Note 4 (`main.tex:233-235, 243, 253`)**: Four `256`-bit LFSRs
  `L₁, L₂, L₃, L₄` (`LFSRBank`), each consisting of eight `32`-bit coefficients (`8 * 32 = 256`,
  totaling `1024` bits, leaving `7168` bits of the `8192`-bit hidden seed `b`; clarifying the
  isolated typo "seven coefficients" at `main.tex:234` since `7 * 32 ≠ 256` whereas `main.tex:243`
  and `main.tex:253` describe eight slots `L_{j7}` and `L_{ji}` for `0 ≤ i ≤ 6`).
* **Initialization Phase (`main.tex:245-286`)**: Asynchronous filling of the `32` register slots
  from the first `32` coefficients of `b`, comparing `L_{1,prev} ⊕ L_{2,prev}` against
  `L_{3,prev} ⊕ L_{4,prev}` when fewer than two registers are full, comparing previous
  coefficients when two are full, and filling the last register when three are full. We prove
  termination and exact bijective conservation (`initLFSRBank_perm`): the filled `32`-word bank
  is a permutation of the `32` input coefficients.
* **Feedback & Output Generation (`main.tex:287-325`, Equation (3))**: Master LFSR `L₄` controls
  slave shifts `L₁, L₂, L₃` by `i = k + 1` bits for each set bit `k ∈ {0, …, 31}` of its LSB
  `32`-bit word `w`, with XOR feedback, followed by shifting `L₄` by its Hamming weight
  `p = popcount32 w`. We prove the exact per-cycle bit-count identity (`lfsrCycle_output_length`):
  `(lfsrCycle st).2.length = 3 * ∑_{k : w[k] = 1} (k + 1) + popcount32 w`, together with sharp
  bounds `0 ≤ cycleBitCount w ≤ 1616` and positivity `0 < cycleBitCount w ↔ w ≠ 0`.
* **Final `7168`-bit XOR Masking (`main.tex:315-317`)**: Bitwise XOR with the remaining `7168`
  bits of `b` is involutive and preserves the uniform distribution on `{0, 1}^{7168}` (aligning
  with one-time-pad uniformity).

## Main definitions

* `Papers.arxiv_2311_03024.LFSRBank`, `packWords`, `unpackWords`
* `Papers.arxiv_2311_03024.initLFSRBank`
* `Papers.arxiv_2311_03024.popcount32`, `cycleBitCount`, `lfsrCycle`
* `Papers.arxiv_2311_03024.xorBitString`

## Main results

* `Papers.arxiv_2311_03024.lfsrCoeffCount_ne_seven`, `lfsrCoeffCount_eq_eight`
* `Papers.arxiv_2311_03024.unpackWords_packWords`
* `Papers.arxiv_2311_03024.initLFSRBank_perm`
* `Papers.arxiv_2311_03024.lfsrCycle_output_length`
* `Papers.arxiv_2311_03024.cycleBitCount_zero`, `cycleBitCount_allOnes`, `cycleBitCount_le`,
  `cycleBitCount_pos_iff`
* `Papers.arxiv_2311_03024.uniform_map_xorBitString`
-/

public section

namespace Papers.arxiv_2311_03024

open Cslib Cslib.Probability

/-! ### Section 3.3: 4-LFSR Bank Representation (`main.tex:233-256`) -/

/-- **Formalization Note 4 (`main.tex:234`)**: Seven `32`-bit coefficients give only `224` bits,
not `256` bits; `main.tex:243` and `main.tex:253` correctly use eight `32`-bit slots (`L_{j7}`
together with `L_{ji}` for `0 ≤ i ≤ 6`). -/
public theorem lfsrCoeffCount_ne_seven : 7 * 32 ≠ 256 := by decide

/-- Eight `32`-bit coefficients partition each `256`-bit LFSR (`main.tex:243, 253`). -/
public theorem lfsrCoeffCount_eq_eight : 8 * 32 = 256 := rfl

/-- State of the four `256`-bit LFSRs `L₁, L₂, L₃, L₄` (`main.tex:234, 243`). Each register holds
eight `32`-bit coefficients, with index `7` denoting the LSB slot `L_{j7}` filled first
(`main.tex:253`). -/
@[ext]
public structure LFSRBank where
  /-- Slave LFSR `L₁` (`8 × 32 = 256` bits). -/
  l1 : Fin 8 → BitVec 32
  /-- Slave LFSR `L₂` (`8 × 32 = 256` bits). -/
  l2 : Fin 8 → BitVec 32
  /-- Slave LFSR `L₃` (`8 × 32 = 256` bits). -/
  l3 : Fin 8 → BitVec 32
  /-- Master LFSR `L₄` (`8 × 32 = 256` bits). -/
  l4 : Fin 8 → BitVec 32
  deriving DecidableEq

/-- Pack eight `32`-bit words into a `256`-bit register (`BitString 256`), placing slot `7` at
LSB bits `0..31` and slot `7 - k` at bits `32 * k .. 32 * k + 31`. -/
public def packWords (words : Fin 8 → BitVec 32) : BitString 256 :=
  fun i : Fin 256 ↦ (words ⟨7 - i.val / 32, by omega⟩).getLsbD (i.val % 32)

/-- Unpack a `256`-bit register (`BitString 256`) into eight `32`-bit words (`7` = LSB word). -/
public def unpackWords (reg : BitString 256) : Fin 8 → BitVec 32 :=
  fun slot ↦
    BitVec.ofFin (BitString.equivFin 32 fun j : Fin 32 ↦
      reg ⟨32 * (7 - slot.val) + j.val, by omega⟩)

/-- Unpacking a packed `8`-word register recovers every `32`-bit word identically. -/
public theorem unpackWords_packWords (words : Fin 8 → BitVec 32) :
    unpackWords (packWords words) = words := by
  funext slot
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [unpackWords, packWords, BitVec.getLsbD_ofFin]
  rw [show j = (⟨j, hj⟩ : Fin 32).val from rfl, BitString.testBit_equivFin]
  have hslot : (⟨7 - (32 * (7 - slot.val) + j) / 32, by omega⟩ : Fin 8) = slot := by
    apply Fin.ext; dsimp; omega
  have hmod : (32 * (7 - slot.val) + j) % 32 = j := by omega
  simp only [hslot, hmod]

/-- Packing an unpacked `256`-bit register recovers the register identically. -/
public theorem packWords_unpackWords (reg : BitString 256) :
    packWords (unpackWords reg) = reg := by
  funext i
  simp only [packWords, unpackWords, BitVec.getLsbD_ofFin]
  have hmod : i.val % 32 < 32 := Nat.mod_lt i.val (by decide)
  rw [show i.val % 32 = (⟨i.val % 32, hmod⟩ : Fin 32).val from rfl, BitString.testBit_equivFin]
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- Flatten the `32` slots of an `LFSRBank` into a list of length `32`. -/
public def LFSRBank.toWordList (st : LFSRBank) : List (BitVec 32) :=
  List.ofFn st.l1 ++ List.ofFn st.l2 ++ List.ofFn st.l3 ++ List.ofFn st.l4

/-- An `LFSRBank` always flattens to `32` words (`1024` bits). -/
public theorem LFSRBank.length_toWordList (st : LFSRBank) :
    st.toWordList.length = 32 := by
  change (List.ofFn st.l1 ++ List.ofFn st.l2 ++ List.ofFn st.l3 ++ List.ofFn st.l4).length = 32
  simp

/-! ### Section 3.3.1: Asynchronous Initialization Phase (`main.tex:245-286`) -/

/-- Partial state during asynchronous LFSR filling (`main.tex:245-286`), storing the accumulated
words of each register (most recently filled word at the head) and the remaining input words. -/
private structure FillState where
  r1 : List (BitVec 32)
  r2 : List (BitVec 32)
  r3 : List (BitVec 32)
  r4 : List (BitVec 32)
  rem : List (BitVec 32)

/-- Append one word from `rem` to register `r` if `r.length < 8`. -/
private def pushOne (r rem : List (BitVec 32)) : List (BitVec 32) × List (BitVec 32) :=
  if r.length < 8 then
    match rem with
    | w :: ws => (w :: r, ws)
    | [] => (r, [])
  else (r, rem)

private theorem pushOne_perm (r rem : List (BitVec 32)) :
    let res := pushOne r rem
    (res.1 ++ res.2).Perm (r ++ rem) := by
  unfold pushOne
  split_ifs
  · cases rem with
    | nil => exact List.Perm.refl _
    | cons w ws =>
      simpa [List.cons_append] using (List.perm_middle (a := w) (l₁ := r) (l₂ := ws)).symm
  · exact List.Perm.refl _

private theorem pushOne_length_le (r rem : List (BitVec 32)) (hr : r.length ≤ 8) :
    (pushOne r rem).1.length ≤ 8 := by
  unfold pushOne
  split_ifs with hlt
  · cases rem with
    | nil => exact hr
    | cons w ws =>
      simp only [List.length_cons]
      omega
  · exact hr

private theorem pushOne_rem_length_lt {r rem : List (BitVec 32)}
    (hr : r.length < 8) (hrem : rem ≠ []) :
    (pushOne r rem).2.length < rem.length := by
  unfold pushOne
  rw [ite_eq_left hr]
  cases rem with
  | nil => exact (hrem rfl).elim
  | cons w ws => simp

private theorem pushOne_rem_length_le (r rem : List (BitVec 32)) :
    (pushOne r rem).2.length ≤ rem.length := by
  unfold pushOne
  split_ifs
  · cases rem with
    | nil => exact le_rfl
    | cons w ws => simp
  · exact le_rfl

/-- Advance the registers selected by the boolean mask `(b1, b2, b3, b4)`. -/
private def pushMask (st : FillState) (b1 b2 b3 b4 : Bool) : FillState :=
  let (r1', rem1) := if b1 then pushOne st.r1 st.rem else (st.r1, st.rem)
  let (r2', rem2) := if b2 then pushOne st.r2 rem1 else (st.r2, rem1)
  let (r3', rem3) := if b3 then pushOne st.r3 rem2 else (st.r3, rem2)
  let (r4', rem4) := if b4 then pushOne st.r4 rem3 else (st.r4, rem3)
  ⟨r1', r2', r3', r4', rem4⟩

private theorem pushMask_perm (st : FillState) (b1 b2 b3 b4 : Bool) :
    let st' := pushMask st b1 b2 b3 b4
    (st'.r1 ++ st'.r2 ++ st'.r3 ++ st'.r4 ++ st'.rem).Perm
      (st.r1 ++ st.r2 ++ st.r3 ++ st.r4 ++ st.rem) := by
  dsimp only [pushMask]
  have hstep : ∀ (r rem : List (BitVec 32)) (b : Bool),
      let p := if b then pushOne r rem else (r, rem)
      (p.1 ++ p.2).Perm (r ++ rem) := by
    intro r rem b
    cases b
    · exact List.Perm.refl _
    · exact pushOne_perm r rem
  set p1 := if b1 then pushOne st.r1 st.rem else (st.r1, st.rem)
  set p2 := if b2 then pushOne st.r2 p1.2 else (st.r2, p1.2)
  set p3 := if b3 then pushOne st.r3 p2.2 else (st.r3, p2.2)
  set p4 := if b4 then pushOne st.r4 p3.2 else (st.r4, p3.2)
  have h1 : (p1.1 ++ p1.2).Perm (st.r1 ++ st.rem) := hstep st.r1 st.rem b1
  have h2 : (p2.1 ++ p2.2).Perm (st.r2 ++ p1.2) := hstep st.r2 p1.2 b2
  have h3 : (p3.1 ++ p3.2).Perm (st.r3 ++ p2.2) := hstep st.r3 p2.2 b3
  have h4 : (p4.1 ++ p4.2).Perm (st.r4 ++ p3.2) := hstep st.r4 p3.2 b4
  have hstep1 : (p1.1 ++ p2.1 ++ p3.1 ++ p4.1 ++ p4.2).Perm
      (p1.1 ++ (p2.1 ++ (p3.1 ++ (st.r4 ++ p3.2)))) := by
    rw [show p1.1 ++ p2.1 ++ p3.1 ++ p4.1 ++ p4.2 =
      p1.1 ++ (p2.1 ++ (p3.1 ++ (p4.1 ++ p4.2))) by simp [List.append_assoc]]
    exact List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ h4))
  have hstep2 : (p1.1 ++ (p2.1 ++ (p3.1 ++ (st.r4 ++ p3.2)))).Perm
      (p1.1 ++ (p2.1 ++ (st.r4 ++ (st.r3 ++ p2.2)))) := by
    refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
    have hsw : (p3.1 ++ (st.r4 ++ p3.2)).Perm (st.r4 ++ (p3.1 ++ p3.2)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := p3.1) (l₂ := st.r4)).append_right p3.2
    exact hsw.trans (List.Perm.append_left _ h3)
  have hstep3 : (p1.1 ++ (p2.1 ++ (st.r4 ++ (st.r3 ++ p2.2)))).Perm
      (p1.1 ++ ((st.r4 ++ st.r3) ++ (st.r2 ++ p1.2))) := by
    refine List.Perm.append_left _ ?_
    have hsw : (p2.1 ++ (st.r4 ++ (st.r3 ++ p2.2))).Perm ((st.r4 ++ st.r3) ++ (p2.1 ++ p2.2)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := p2.1) (l₂ := st.r4 ++ st.r3)).append_right p2.2
    exact hsw.trans (List.Perm.append_left _ h2)
  have hstep4 : (p1.1 ++ ((st.r4 ++ st.r3) ++ (st.r2 ++ p1.2))).Perm
      ((st.r4 ++ st.r3 ++ st.r2) ++ (st.r1 ++ st.rem)) := by
    have hsw : (p1.1 ++ ((st.r4 ++ st.r3) ++ (st.r2 ++ p1.2))).Perm
        ((st.r4 ++ st.r3 ++ st.r2) ++ (p1.1 ++ p1.2)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := p1.1) (l₂ := st.r4 ++ st.r3 ++ st.r2)).append_right p1.2
    exact hsw.trans (List.Perm.append_left _ h1)
  have hrev : (st.r4 ++ st.r3 ++ st.r2 ++ st.r1).Perm
      (st.r1 ++ st.r2 ++ st.r3 ++ st.r4) := by
    have ha : (st.r4 ++ st.r3 ++ st.r2 ++ st.r1).Perm (st.r1 ++ (st.r4 ++ st.r3 ++ st.r2)) :=
      List.perm_append_comm
    have hb : (st.r1 ++ (st.r4 ++ st.r3 ++ st.r2)).Perm (st.r1 ++ (st.r2 ++ (st.r4 ++ st.r3))) :=
      List.Perm.append_left _ List.perm_append_comm
    have hc : (st.r1 ++ (st.r2 ++ (st.r4 ++ st.r3))).Perm (st.r1 ++ (st.r2 ++ (st.r3 ++ st.r4))) :=
      List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
    simpa [List.append_assoc] using (ha.trans hb).trans hc
  have hstep5 : ((st.r4 ++ st.r3 ++ st.r2) ++ (st.r1 ++ st.rem)).Perm
      (st.r1 ++ st.r2 ++ st.r3 ++ st.r4 ++ st.rem) := by
    simpa [List.append_assoc] using hrev.append_right st.rem
  exact (((hstep1.trans hstep2).trans hstep3).trans hstep4).trans hstep5

private theorem pushMask_lengths_le (st : FillState) (b1 b2 b3 b4 : Bool)
    (h1 : st.r1.length ≤ 8) (h2 : st.r2.length ≤ 8)
    (h3 : st.r3.length ≤ 8) (h4 : st.r4.length ≤ 8) :
    let st' := pushMask st b1 b2 b3 b4
    st'.r1.length ≤ 8 ∧ st'.r2.length ≤ 8 ∧ st'.r3.length ≤ 8 ∧ st'.r4.length ≤ 8 := by
  dsimp only [pushMask]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases b1 <;> simp [h1, pushOne_length_le]
  · cases b2 <;> simp [h2, pushOne_length_le]
  · cases b3 <;> simp [h3, pushOne_length_le]
  · cases b4 <;> simp [h4, pushOne_length_le]

private theorem pushMask_rem_lt {st : FillState} {b1 b2 b3 b4 : Bool}
    (hrem : st.rem ≠ [])
    (hactive : (b1 = true ∧ st.r1.length < 8) ∨ (b2 = true ∧ st.r2.length < 8) ∨
      (b3 = true ∧ st.r3.length < 8) ∨ (b4 = true ∧ st.r4.length < 8)) :
    (pushMask st b1 b2 b3 b4).rem.length < st.rem.length := by
  dsimp only [pushMask]
  set p1 := if b1 then pushOne st.r1 st.rem else (st.r1, st.rem)
  set p2 := if b2 then pushOne st.r2 p1.2 else (st.r2, p1.2)
  set p3 := if b3 then pushOne st.r3 p2.2 else (st.r3, p2.2)
  set p4 := if b4 then pushOne st.r4 p3.2 else (st.r4, p3.2)
  have hle1 : p1.2.length ≤ st.rem.length := by cases b1 <;> simp [p1, pushOne_rem_length_le]
  have hle2 : p2.2.length ≤ p1.2.length := by cases b2 <;> simp [p2, pushOne_rem_length_le]
  have hle3 : p3.2.length ≤ p2.2.length := by cases b3 <;> simp [p3, pushOne_rem_length_le]
  have hle4 : p4.2.length ≤ p3.2.length := by cases b4 <;> simp [p4, pushOne_rem_length_le]
  rcases hactive with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · have hlt : p1.2.length < st.rem.length := pushOne_rem_length_lt hr hrem
    omega
  · by_cases hp1 : p1.2 = []
    · have : p1.2.length = 0 := by simp [hp1]
      have : 0 < st.rem.length := List.length_pos_of_ne_nil hrem
      omega
    · have hlt : p2.2.length < p1.2.length := pushOne_rem_length_lt hr hp1
      omega
  · by_cases hp2 : p2.2 = []
    · have : p2.2.length = 0 := by simp [hp2]
      have : 0 < st.rem.length := List.length_pos_of_ne_nil hrem
      omega
    · have hlt : p3.2.length < p2.2.length := pushOne_rem_length_lt hr hp2
      omega
  · by_cases hp3 : p3.2 = []
    · have : p3.2.length = 0 := by simp [hp3]
      have : 0 < st.rem.length := List.length_pos_of_ne_nil hrem
      omega
    · have hlt : p4.2.length < p3.2.length := pushOne_rem_length_lt hr hp3
      omega

/-- Count how many registers are already full (length `≥ 8`). -/
private def fullRegCount (st : FillState) : ℕ :=
  (if st.r1.length < 8 then 0 else 1) + (if st.r2.length < 8 then 0 else 1) +
    (if st.r3.length < 8 then 0 else 1) + (if st.r4.length < 8 then 0 else 1)

/-- Decide which registers advance in one asynchronous fill step (`main.tex:272-286`). -/
private def chooseFillMask (st : FillState) : Bool × Bool × Bool × Bool :=
  let u1 := decide (st.r1.length < 8)
  let u2 := decide (st.r2.length < 8)
  let u3 := decide (st.r3.length < 8)
  let u4 := decide (st.r4.length < 8)
  let p1 := st.r1.headD 0
  let p2 := st.r2.headD 0
  let p3 := st.r3.headD 0
  let p4 := st.r4.headD 0
  if fullRegCount st < 2 then
    let lhs := (p1 ^^^ p2).toNat
    let rhs := (p3 ^^^ p4).toNat
    if rhs < lhs && (u1 || u2) then (u1, u2, false, false)
    else if lhs < rhs && (u3 || u4) then (false, false, u3, u4)
    else (u1, u2, u3, u4)
  else if fullRegCount st = 2 then
    let v1 := if u1 then p1.toNat else 0
    let v2 := if u2 then p2.toNat else 0
    let v3 := if u3 then p3.toNat else 0
    let v4 := if u4 then p4.toNat else 0
    let best := max (max v1 v2) (max v3 v4)
    (u1 && decide (p1.toNat = best), u2 && decide (p2.toNat = best),
      u3 && decide (p3.toNat = best), u4 && decide (p4.toNat = best))
  else
    (u1, u2, u3, u4)

private theorem chooseFillMask_active {st : FillState}
    (hunfilled : st.r1.length < 8 ∨ st.r2.length < 8 ∨ st.r3.length < 8 ∨ st.r4.length < 8) :
    let m := chooseFillMask st
    (m.1 = true ∧ st.r1.length < 8) ∨ (m.2.1 = true ∧ st.r2.length < 8) ∨
      (m.2.2.1 = true ∧ st.r3.length < 8) ∨ (m.2.2.2 = true ∧ st.r4.length < 8) := by
  dsimp only [chooseFillMask]
  set u1 := decide (st.r1.length < 8)
  set u2 := decide (st.r2.length < 8)
  set u3 := decide (st.r3.length < 8)
  set u4 := decide (st.r4.length < 8)
  have hu1_iff : u1 = true ↔ st.r1.length < 8 := decide_eq_true_iff
  have hu2_iff : u2 = true ↔ st.r2.length < 8 := decide_eq_true_iff
  have hu3_iff : u3 = true ↔ st.r3.length < 8 := decide_eq_true_iff
  have hu4_iff : u4 = true ↔ st.r4.length < 8 := decide_eq_true_iff
  by_cases hfc : fullRegCount st < 2
  · rw [ite_eq_left hfc]
    by_cases h12 : ((st.r3.headD 0 ^^^ st.r4.headD 0).toNat <
        (st.r1.headD 0 ^^^ st.r2.headD 0).toNat) && (u1 || u2)
    · rw [ite_eq_left h12]
      have hor : u1 = true ∨ u2 = true := by
        have := (Bool.and_eq_true _ _).mp h12
        exact (Bool.or_eq_true _ _).mp this.2
      rcases hor with h | h
      · exact Or.inl ⟨h, hu1_iff.mp h⟩
      · exact Or.inr (Or.inl ⟨h, hu2_iff.mp h⟩)
    · rw [ite_eq_right h12]
      by_cases h34 : ((st.r1.headD 0 ^^^ st.r2.headD 0).toNat <
          (st.r3.headD 0 ^^^ st.r4.headD 0).toNat) && (u3 || u4)
      · rw [ite_eq_left h34]
        have hor : u3 = true ∨ u4 = true := by
          have := (Bool.and_eq_true _ _).mp h34
          exact (Bool.or_eq_true _ _).mp this.2
        rcases hor with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨h, hu3_iff.mp h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h, hu4_iff.mp h⟩))
      · rw [ite_eq_right h34]
        rcases hunfilled with h | h | h | h
        · exact Or.inl ⟨hu1_iff.mpr h, h⟩
        · exact Or.inr (Or.inl ⟨hu2_iff.mpr h, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hu3_iff.mpr h, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hu4_iff.mpr h, h⟩))
  · rw [ite_eq_right hfc]
    by_cases hfc2 : fullRegCount st = 2
    · rw [ite_eq_left hfc2]
      set v1 := if u1 = true then (st.r1.headD 0).toNat else 0
      set v2 := if u2 = true then (st.r2.headD 0).toNat else 0
      set v3 := if u3 = true then (st.r3.headD 0).toNat else 0
      set v4 := if u4 = true then (st.r4.headD 0).toNat else 0
      set best := max (max v1 v2) (max v3 v4)
      have hmax : best = v1 ∨ best = v2 ∨ best = v3 ∨ best = v4 := by
        rcases max_choice (max v1 v2) (max v3 v4) with h | h
        · rcases max_choice v1 v2 with h' | h'
          · exact Or.inl (h.trans h')
          · exact Or.inr (Or.inl (h.trans h'))
        · rcases max_choice v3 v4 with h' | h'
          · exact Or.inr (Or.inr (Or.inl (h.trans h')))
          · exact Or.inr (Or.inr (Or.inr (h.trans h')))
      by_cases hbest : best = 0
      · rcases hunfilled with h | h | h | h
        · have hu : u1 = true := hu1_iff.mpr h
          have hv : v1 = 0 := by omega
          have hp : (st.r1.headD 0).toNat = best := by simp only [v1, hu, ↓reduceIte] at hv; omega
          exact Or.inl ⟨by simp only [hu, hp, decide_true, Bool.and_self], h⟩
        · have hu : u2 = true := hu2_iff.mpr h
          have hv : v2 = 0 := by omega
          have hp : (st.r2.headD 0).toNat = best := by simp only [v2, hu, ↓reduceIte] at hv; omega
          exact Or.inr (Or.inl ⟨by simp only [hu, hp, decide_true, Bool.and_self], h⟩)
        · have hu : u3 = true := hu3_iff.mpr h
          have hv : v3 = 0 := by omega
          have hp : (st.r3.headD 0).toNat = best := by simp only [v3, hu, ↓reduceIte] at hv; omega
          exact Or.inr (Or.inr (Or.inl ⟨by simp only [hu, hp, decide_true, Bool.and_self], h⟩))
        · have hu : u4 = true := hu4_iff.mpr h
          have hv : v4 = 0 := by omega
          have hp : (st.r4.headD 0).toNat = best := by simp only [v4, hu, ↓reduceIte] at hv; omega
          exact Or.inr (Or.inr (Or.inr ⟨by simp only [hu, hp, decide_true, Bool.and_self], h⟩))
      · rcases hmax with h | h | h | h
        · have hu : u1 = true := by
            by_contra hnu; simp only [v1, hnu, ↓reduceIte] at h; exact hbest h
          have hp : (st.r1.headD 0).toNat = best := by
            simp only [v1, hu, ↓reduceIte] at h; exact h.symm
          exact Or.inl ⟨by simp only [hu, hp, decide_true, Bool.and_self], hu1_iff.mp hu⟩
        · have hu : u2 = true := by
            by_contra hnu; simp only [v2, hnu, ↓reduceIte] at h; exact hbest h
          have hp : (st.r2.headD 0).toNat = best := by
            simp only [v2, hu, ↓reduceIte] at h; exact h.symm
          exact Or.inr (Or.inl ⟨by simp only [hu, hp, decide_true, Bool.and_self], hu2_iff.mp hu⟩)
        · have hu : u3 = true := by
            by_contra hnu; simp only [v3, hnu, ↓reduceIte] at h; exact hbest h
          have hp : (st.r3.headD 0).toNat = best := by
            simp only [v3, hu, ↓reduceIte] at h; exact h.symm
          exact Or.inr (Or.inr (Or.inl ⟨by simp only [hu, hp, decide_true, Bool.and_self],
            hu3_iff.mp hu⟩))
        · have hu : u4 = true := by
            by_contra hnu; simp only [v4, hnu, ↓reduceIte] at h; exact hbest h
          have hp : (st.r4.headD 0).toNat = best := by
            simp only [v4, hu, ↓reduceIte] at h; exact h.symm
          exact Or.inr (Or.inr (Or.inr ⟨by simp only [hu, hp, decide_true, Bool.and_self],
            hu4_iff.mp hu⟩))
    · rw [ite_eq_right hfc2]
      rcases hunfilled with h | h | h | h
      · exact Or.inl ⟨hu1_iff.mpr h, h⟩
      · exact Or.inr (Or.inl ⟨hu2_iff.mpr h, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hu3_iff.mpr h, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hu4_iff.mpr h, h⟩))

/-- Run asynchronous LFSR filling until all remaining words are placed (`main.tex:245-286`). -/
private def fillLoop (st : FillState) : FillState :=
  if _hrem : st.rem = [] then st
  else if _hunfilled :
      st.r1.length < 8 ∨ st.r2.length < 8 ∨ st.r3.length < 8 ∨ st.r4.length < 8 then
    let m := chooseFillMask st
    fillLoop (pushMask st m.1 m.2.1 m.2.2.1 m.2.2.2)
  else st
termination_by st.rem.length
decreasing_by exact pushMask_rem_lt _hrem (chooseFillMask_active _hunfilled)

private theorem fillLoop_spec (st : FillState)
    (h1 : st.r1.length ≤ 8) (h2 : st.r2.length ≤ 8)
    (h3 : st.r3.length ≤ 8) (h4 : st.r4.length ≤ 8)
    (htot : st.r1.length + st.r2.length + st.r3.length + st.r4.length + st.rem.length = 32) :
    let fin := fillLoop st
    fin.r1.length = 8 ∧ fin.r2.length = 8 ∧ fin.r3.length = 8 ∧ fin.r4.length = 8 ∧
      fin.rem = [] ∧
      (fin.r1 ++ fin.r2 ++ fin.r3 ++ fin.r4).Perm
        (st.r1 ++ st.r2 ++ st.r3 ++ st.r4 ++ st.rem) := by
  unfold fillLoop
  split_ifs with hrem hunfilled
  · rw [hrem] at htot
    simp only [List.length_nil, add_zero] at htot
    refine ⟨by omega, by omega, by omega, by omega, hrem, ?_⟩
    rw [hrem, List.append_nil]
  · set m := chooseFillMask st
    have hle := pushMask_lengths_le st m.1 m.2.1 m.2.2.1 m.2.2.2 h1 h2 h3 h4
    have hperm := pushMask_perm st m.1 m.2.1 m.2.2.1 m.2.2.2
    have hlen := hperm.length_eq
    simp only [List.length_append] at hlen
    have htot' : (pushMask st m.1 m.2.1 m.2.2.1 m.2.2.2).r1.length +
        (pushMask st m.1 m.2.1 m.2.2.1 m.2.2.2).r2.length +
        (pushMask st m.1 m.2.1 m.2.2.1 m.2.2.2).r3.length +
        (pushMask st m.1 m.2.1 m.2.2.1 m.2.2.2).r4.length +
        (pushMask st m.1 m.2.1 m.2.2.1 m.2.2.2).rem.length = 32 := by omega
    have ih := fillLoop_spec (pushMask st m.1 m.2.1 m.2.2.1 m.2.2.2)
      hle.1 hle.2.1 hle.2.2.1 hle.2.2.2 htot'
    exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.trans hperm⟩
  · have hzero : st.rem.length = 0 := by omega
    exact (hrem (List.eq_nil_of_length_eq_zero hzero)).elim
termination_by st.rem.length
decreasing_by exact pushMask_rem_lt hrem (chooseFillMask_active hunfilled)

/-- Convert an `8`-element list of `32`-bit words into `Fin 8 → BitVec 32`. -/
private def listToFin8 (xs : List (BitVec 32)) : Fin 8 → BitVec 32 :=
  fun i ↦ xs.getD i.val 0

private theorem ofFn_listToFin8 {xs : List (BitVec 32)} (hlen : xs.length = 8) :
    List.ofFn (listToFin8 xs) = xs := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  rw [List.getElem_ofFn]
  simp only [listToFin8, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < xs.length), Option.getD_some]

/-- Asynchronous initialization of the four `256`-bit LFSRs from the first `32` coefficients
(`1024` bits) of the hidden seed `b` (`main.tex:245-286`). -/
public def initLFSRBank (words : Fin 32 → BitVec 32) : LFSRBank :=
  let initSt : FillState :=
    { r1 := [words 0]
      r2 := [words 1]
      r3 := [words 2]
      r4 := [words 3]
      rem := (List.ofFn words).drop 4 }
  let fin := fillLoop initSt
  ⟨listToFin8 fin.r1, listToFin8 fin.r2, listToFin8 fin.r3, listToFin8 fin.r4⟩

/-- **Exact Word Conservation of LFSR Initialization (`main.tex:245-286`)**: For any `32` input
`32`-bit coefficients from `b`, `initLFSRBank words` terminates and fills all `32` register slots
(`1024` bits) with an exact permutation of the `32` input words (zero words lost or duplicated). -/
public theorem initLFSRBank_perm (words : Fin 32 → BitVec 32) :
    (initLFSRBank words).toWordList.Perm (List.ofFn words) := by
  let initSt : FillState :=
    { r1 := [words 0]
      r2 := [words 1]
      r3 := [words 2]
      r4 := [words 3]
      rem := (List.ofFn words).drop 4 }
  have hspec := fillLoop_spec initSt
    (by simp [initSt]) (by simp [initSt]) (by simp [initSt]) (by simp [initSt])
    (by simp [initSt])
  have hbank : (initLFSRBank words).toWordList =
      (fillLoop initSt).r1 ++ (fillLoop initSt).r2 ++
      (fillLoop initSt).r3 ++ (fillLoop initSt).r4 := by
    simp only [initLFSRBank, LFSRBank.toWordList]
    rw [ofFn_listToFin8 hspec.1, ofFn_listToFin8 hspec.2.1,
      ofFn_listToFin8 hspec.2.2.1, ofFn_listToFin8 hspec.2.2.2.1]
  have hinit_eq : initSt.r1 ++ initSt.r2 ++ initSt.r3 ++ initSt.r4 ++ initSt.rem =
      List.ofFn words := by
    have htake : (List.ofFn words).take 4 = [words 0, words 1, words 2, words 3] := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_ofFn, List.length_cons, List.length_nil]
        decide
      · intro i hi _
        simp only [List.length_take, List.length_ofFn, min_eq_left (by decide : 4 ≤ 32)] at hi
        rw [List.getElem_take, List.getElem_ofFn]
        interval_cases i <;> rfl
    change [words 0, words 1, words 2, words 3] ++ (List.ofFn words).drop 4 = List.ofFn words
    rw [← htake]
    exact List.take_append_drop 4 (List.ofFn words)
  rw [hbank, ← hinit_eq]
  exact hspec.2.2.2.2.2

/-! ### Section 3.3.2: Feedback, Output Generation, and Equation (3) (`main.tex:287-325`) -/

/-- Hamming weight (number of `1`-bits) of a `32`-bit coefficient (`p` in `main.tex:314`). -/
public def popcount32 (w : BitVec 32) : ℕ :=
  ∑ k : Fin 32, if w.getLsbD k.val then 1 else 0

/-- Exact per-cycle bit count generated by `L₁, L₂, L₃, L₄` for master LSB word `w`
(`main.tex:308-314`, Equation (3)): `3 * ∑_{k : w[k] = 1} (k + 1) + popcount32 w`. -/
public def cycleBitCount (w : BitVec 32) : ℕ :=
  3 * (∑ k : Fin 32, if w.getLsbD k.val then k.val + 1 else 0) + popcount32 w

/-- Shift out `k` LSB bits of a `256`-bit register (`BitString 256`) and shift `k` feedback bits
in at the MSB end. -/
public def shiftRegister (reg : BitString 256) (k : ℕ) (fb : List Bool) :
    BitString 256 × List Bool :=
  let out := List.ofFn fun j : Fin k ↦ if h : j.val < 256 then reg ⟨j.val, h⟩ else false
  let next : BitString 256 := fun j : Fin 256 ↦
    if h : j.val + k < 256 then reg ⟨j.val + k, h⟩
    else fb.getD (j.val + k - 256) false
  (next, out)

/-- Extract the lowest `k` bits of a `32`-bit word as a bit list. -/
private def lowBits32 (w : BitVec 32) (k : ℕ) : List Bool :=
  List.ofFn fun j : Fin k ↦ w.getLsbD j.val

/-- One bit-position step (`i = pos.val + 1`) of the slave LFSRs `L₁, L₂, L₃` controlled by master
word `w` (`main.tex:290-295`). -/
public def slaveBitStep (st : LFSRBank) (w : BitVec 32) (pos : Fin 32) : LFSRBank × List Bool :=
  if w.getLsbD pos.val then
    let shift := pos.val + 1
    let r1 := packWords st.l1
    let r2 := packWords st.l2
    let r3 := packWords st.l3
    let l1o := List.ofFn fun j : Fin shift ↦ r1 ⟨j.val, by omega⟩
    let l2o := List.ofFn fun j : Fin shift ↦ r2 ⟨j.val, by omega⟩
    let l3o := List.ofFn fun j : Fin shift ↦ r3 ⟨j.val, by omega⟩
    let fb1 := List.zipWith xor l1o l2o
    let fb2 := List.zipWith xor l2o l3o
    let fb3 := List.zipWith xor l3o (lowBits32 w shift)
    let r1' := (shiftRegister r1 shift fb1).1
    let r2' := (shiftRegister r2 shift fb2).1
    let r3' := (shiftRegister r3 shift fb3).1
    ({ st with
        l1 := unpackWords r1'
        l2 := unpackWords r2'
        l3 := unpackWords r3' }, l1o ++ l2o ++ l3o)
  else
    (st, [])

private theorem slaveBitStep_output_length (st : LFSRBank) (w : BitVec 32) (pos : Fin 32) :
    (slaveBitStep st w pos).2.length =
      if w.getLsbD pos.val then 3 * (pos.val + 1) else 0 := by
  unfold slaveBitStep
  split_ifs
  · simp only [List.length_append, List.length_ofFn]
    omega
  · rfl

/-- Run the slave scan across a list of bit positions of `w`. -/
private def runSlaveSteps (st : LFSRBank) (w : BitVec 32) :
    List (Fin 32) → LFSRBank × List Bool
  | [] => (st, [])
  | pos :: rest =>
    let (st1, out1) := slaveBitStep st w pos
    let (st2, out2) := runSlaveSteps st1 w rest
    (st2, out1 ++ out2)

private theorem runSlaveSteps_output_length (st : LFSRBank) (w : BitVec 32)
    (positions : List (Fin 32)) :
    (runSlaveSteps st w positions).2.length =
      (positions.map fun pos ↦ if w.getLsbD pos.val then 3 * (pos.val + 1) else 0).sum := by
  induction positions generalizing st with
  | nil => rfl
  | cons pos rest ih =>
    simp only [runSlaveSteps, List.map_cons, List.sum_cons, List.length_append,
      slaveBitStep_output_length, ih]

/-- Choose the maximum (by unsigned value) among the four current LSB coefficients
(`main.tex:304`). -/
public def maxCurrentCoeff (st : LFSRBank) : BitVec 32 :=
  let m12 := if (st.l1 7).toNat ≥ (st.l2 7).toNat then st.l1 7 else st.l2 7
  let m34 := if (st.l3 7).toNat ≥ (st.l4 7).toNat then st.l3 7 else st.l4 7
  if m12.toNat ≥ m34.toNat then m12 else m34

/-- Master LFSR `L₄` feedback and output step at the end of a cycle (`main.tex:303-305`): shift
`L₄` by `p = popcount32 w` bits with feedback `maxCurrentCoeff ⊕ l4o`. -/
public def masterCycleStep (st : LFSRBank) (w : BitVec 32) : LFSRBank × List Bool :=
  let p := popcount32 w
  let r4 := packWords st.l4
  let l4o := List.ofFn fun j : Fin p ↦ if h : j.val < 256 then r4 ⟨j.val, h⟩ else false
  let fb4 := List.zipWith xor (lowBits32 (maxCurrentCoeff st) p) l4o
  let r4' := (shiftRegister r4 p fb4).1
  ({ st with l4 := unpackWords r4' }, l4o)

/-- Parameterized one-cycle transition over a list of bit positions. -/
private def lfsrCycleWith (positions : List (Fin 32)) (st : LFSRBank) : LFSRBank × List Bool :=
  let w := st.l4 7
  let res1 := runSlaveSteps st w positions
  let res2 := masterCycleStep res1.1 w
  (res2.1, res1.2 ++ res2.2)

/-- Complete one-cycle transition and bit output of the four-LFSR generator (`main.tex:287-314`). -/
public def lfsrCycle (st : LFSRBank) : LFSRBank × List Bool :=
  lfsrCycleWith (List.finRange 32) st

private theorem sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

private theorem masterCycleStep_output_length (st : LFSRBank) (w : BitVec 32) :
    (masterCycleStep st w).2.length = popcount32 w := by
  simp only [masterCycleStep, List.length_ofFn]

private theorem lfsrCycleWith_output_length (positions : List (Fin 32)) (st : LFSRBank) :
    (lfsrCycleWith positions st).2.length =
      (positions.map fun pos ↦
        if (st.l4 7).getLsbD pos.val then 3 * (pos.val + 1) else 0).sum +
        popcount32 (st.l4 7) := by
  unfold lfsrCycleWith
  rw [List.length_append, runSlaveSteps_output_length, masterCycleStep_output_length]

/-- **Equation (3) (`main.tex:308-314`)**: The exact number of bits generated by `L₁, L₂, L₃, L₄`
in one full cycle with master LSB coefficient `w = st.l4 7` equals
`3 * ∑_{k : w[k] = 1} (k + 1) + popcount32 w`. -/
public theorem lfsrCycle_output_length (st : LFSRBank) :
    (lfsrCycle st).2.length = cycleBitCount (st.l4 7) := by
  rw [lfsrCycle, lfsrCycleWith_output_length, sum_map_finRange, cycleBitCount]
  refine congrArg (· + popcount32 (st.l4 7)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pos _ ↦ ?_
  split_ifs <;> simp

/-- All-zero master word emits `0` bits in a cycle. -/
public theorem cycleBitCount_zero : cycleBitCount 0 = 0 := by
  simp [cycleBitCount, popcount32]

/-- All-ones master word emits the maximum `3 * (32 * 33 / 2) + 32 = 1616` bits per cycle. -/
public theorem cycleBitCount_allOnes : cycleBitCount (BitVec.allOnes 32) = 1616 := by
  have hbits : ∀ k : Fin 32, (BitVec.allOnes 32).getLsbD k.val = true := fun k ↦ by
    rw [BitVec.getLsbD_eq_getElem k.isLt, BitVec.getElem_allOnes]
  simp only [cycleBitCount, popcount32, hbits, ↓reduceIte]
  have h1 : (∑ k : Fin 32, (k.val + 1)) = 528 := by decide
  have h2 : (∑ _k : Fin 32, (1 : ℕ)) = 32 := by decide
  omega

/-- Every `32`-bit master word generates at most `1616` bits per cycle. -/
public theorem cycleBitCount_le (w : BitVec 32) : cycleBitCount w ≤ 1616 := by
  have h1 : (∑ k : Fin 32, if w.getLsbD k.val then k.val + 1 else 0) ≤
      ∑ k : Fin 32, (k.val + 1) :=
    Finset.sum_le_sum fun k _ ↦ by split_ifs <;> omega
  have h2 : popcount32 w ≤ ∑ _k : Fin 32, 1 :=
    Finset.sum_le_sum fun k _ ↦ by split_ifs <;> omega
  have hmax1 : (∑ k : Fin 32, (k.val + 1)) = 528 := by decide
  have hmax2 : (∑ _k : Fin 32, (1 : ℕ)) = 32 := by decide
  unfold cycleBitCount
  omega

/-- A cycle produces strictly positive output iff the master LSB coefficient is nonzero. -/
public theorem cycleBitCount_pos_iff (w : BitVec 32) : 0 < cycleBitCount w ↔ w ≠ 0 := by
  constructor
  · intro hpos hzero
    rw [hzero, cycleBitCount_zero] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hne
    have hex : ∃ k : Fin 32, w.getLsbD k.val = true := by
      by_contra hall
      push Not at hall
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hfalse : w.getLsbD i = false := Bool.eq_false_iff.mpr (hall ⟨i, hi⟩)
      rw [hfalse]
      exact (BitVec.getLsbD_zero (w := 32) (i := i)).symm
    obtain ⟨k, hk⟩ := hex
    have hp : 0 < popcount32 w := by
      rw [popcount32]
      have hle : (if w.getLsbD k.val then 1 else 0) ≤
          ∑ j : Fin 32, if w.getLsbD j.val then 1 else 0 :=
        Finset.single_le_sum (f := fun j : Fin 32 ↦ if w.getLsbD j.val then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      simp only [hk, ↓reduceIte] at hle
      exact hle
    rw [cycleBitCount]
    exact Nat.add_pos_right _ hp

/-! ### Section 3.3.2: Final `7168`-bit XOR Masking (`main.tex:315-317`) -/

/-- Bitwise XOR of two `k`-bit strings (applied at `k = 7168` in `main.tex:315-317`). -/
public def xorBitString {k : ℕ} (a b : BitString k) : BitString k :=
  fun i ↦ xor (a i) (b i)

/-- Bitwise XOR with a fixed mask is involutive. -/
public theorem xorBitString_involutive {k : ℕ} (mask : BitString k) :
    Function.Involutive (fun x : BitString k ↦ xorBitString x mask) := by
  intro x
  funext i
  simp [xorBitString]

/-- XORing a uniform `k`-bit string with any fixed `k`-bit mask (in particular the remaining
`7168` bits of `b`, `main.tex:315-317`) preserves the uniform distribution. -/
public theorem uniform_map_xorBitString {k : ℕ} (mask : BitString k) :
    (PMF.uniformOfFintype (BitString k)).map (fun x ↦ xorBitString x mask) =
      PMF.uniformOfFintype (BitString k) := by
  let e : BitString k ≃ BitString k :=
    { toFun := fun x ↦ xorBitString x mask
      invFun := fun x ↦ xorBitString x mask
      left_inv := xorBitString_involutive mask
      right_inv := xorBitString_involutive mask }
  exact PMF.uniformOfFintype_map_equiv e

/-- One-Time Pad perfect secrecy recalled from `Cslib` (`main.tex:54, 401`). -/
public theorem otp_perfect_secrecy (n : ℕ) :
    (Cslib.Crypto.Protocols.PerfectSecrecy.otp n).PerfectlySecret :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret n

end Papers.arxiv_2311_03024
