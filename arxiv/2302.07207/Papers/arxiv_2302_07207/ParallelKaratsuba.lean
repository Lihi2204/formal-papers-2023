module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Tanmay Gupta, Sandeep S Kulkarni,
   "Tolerance to Asynchrony in Algorithms for Multiplication and Modulo", arXiv:2302.07207,
   https://arxiv.org/abs/2302.07207. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.Computability.Distributed.SelfStabilization.Basic
public import Papers.arxiv_2302_07207.LatticeLinear

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.List.Lex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallelized Karatsuba Multiplication and Lattice Linearity

This module formalizes Section 4 (`\label{section:mul-parallel}`, `main.tex:319-625`) of
*Tolerance to Asynchrony in Algorithms for Multiplication and Modulo* (`arXiv:2302.07207`):

- Section 4.1 (`\label{sububsection:idea-karatsuba}`, `main.tex:323-338`):
  the Karatsuba algebraic identity and the MSB carry-bookkeeping recurrence (`main.tex:355`),
  together with a carry-overflow witness (`11₂ × 11₂`).
- Section 4.2 (`\label{algorithm:parallel-karatsuba}`, `main.tex:340-625`):
  - A compiling counterexample (`karatsuba_bottomUpLiteral_counterexample`) showing that the literal
    `Forbidden-Multiplication-Karatsuba-BottomUp` formula (`main.tex:400-402, 451-452`) — which
    adds `+ ans.(3i+1)` instead of `+ ans.(3i)` and shifts by `shift.i` and `shift.(3i)` instead of
    `2 * shift.i` and `shift.i` — evaluates Example 1 (`0100₂ × 0100₂ = 16`) to `5` (or `4` even
    after fixing the trailing term alone).
  - The repaired parallel Karatsuba predicate and rules (with `2 * shift.i`, `shift.i`,
    `+ ans.(3i)`, and MSB carry bookkeeping per `main.tex:355`), plus equivalence between the
    parent-writes (`main.tex:377-388`) and self-updating (`main.tex:622-624`) top-down predicates.
  - Theorem 1 (`main.tex:581-589`): unique optimal state with root answer `bitVal m * bitVal n` and
    lattice linearity on the complete ternary tree of depth `d` (`3^d = |n|^{\lg 3}` leaves,
    `(3^{d+1} - 1) / 2` tree nodes).
  - Corollary 1 (`main.tex:602-604`): worst-case Dijkstra self-stabilization
    (`Cslib.Distributed.SelfStabilization.SelfStabilizing`), snap-stabilization, and fair
    asynchronous stale-read convergence from any arbitrary initial state.
  - Example 1 (`\label{example:1111times1111}`, Figure 1, `main.tex:512-579`), complexity bounds
    (`O(|n|)` parallel time and `O(|n|^{\lg 3})` work, `main.tex:509`), and a non-degenerate
    joint non-vacuity witness with carries (`13 × 11 = 143`).
-/

public section

namespace Papers.arxiv_2302_07207

open Cslib Cslib.Distributed.SelfStabilization

/-! ## Section 4.1: Karatsuba Recurrence and Carry Bookkeeping (`main.tex:323-355`) -/

/-- Exact sequential Karatsuba identity over `ℕ` (`main.tex:331-335`):
`(a * z + b) * (c * z + d) = a * c * z² + ((a + b) * (c + d) - a * c - b * d) * z + b * d`. -/
theorem karatsuba_nat_identity (a b c d z : ℕ) :
    (a * z + b) * (c * z + d) =
      a * c * z ^ 2 + ((a + b) * (c + d) - a * c - b * d) * z + b * d := by
  have hge : a * c + b * d ≤ (a + b) * (c + d) := by nlinarith
  have hsub : (a + b) * (c + d) - a * c - b * d = a * d + b * c := by
    have hexp : (a + b) * (c + d) = a * c + b * d + (a * d + b * c) := by ring
    omega
  rw [hsub]
  ring

/-- Reconstructs `(a + b) * (c + d)` from the `k`-bit low product
`prodRem = ((a + b) % 2^k) * ((c + d) % 2^k)` using only the carry bits
`qm = (a + b) / 2^k` and `qn = (c + d) / 2^k` (`main.tex:355`). -/
@[expose] def karatsubaCarryProduct (k a b c d prodRem : ℕ) : ℕ :=
  let qm := (a + b) / 2 ^ k
  let rm := (a + b) % 2 ^ k
  let qn := (c + d) / 2 ^ k
  let rn := (c + d) % 2 ^ k
  prodRem + (qm * rn + qn * rm) * 2 ^ k + qm * qn * 2 ^ (2 * k)

theorem karatsubaCarryProduct_eq (k a b c d : ℕ) :
    karatsubaCarryProduct k a b c d (((a + b) % 2 ^ k) * ((c + d) % 2 ^ k)) =
      (a + b) * (c + d) := by
  simp only [karatsubaCarryProduct]
  have hab : a + b = (a + b) / 2 ^ k * 2 ^ k + (a + b) % 2 ^ k := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (a + b) (2 ^ k)).symm
  have hcd : c + d = (c + d) / 2 ^ k * 2 ^ k + (c + d) % 2 ^ k := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (c + d) (2 ^ k)).symm
  have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  rw [hpow]
  conv_rhs => rw [hab, hcd]
  ring

/-- When no carry occurs (`a + b < 2^k` and `c + d < 2^k`), `karatsubaCarryProduct` reduces
directly to `prodRem`. -/
theorem karatsubaCarryProduct_of_lt {k a b c d prodRem : ℕ}
    (hab : a + b < 2 ^ k) (hcd : c + d < 2 ^ k) :
    karatsubaCarryProduct k a b c d prodRem = prodRem := by
  simp [karatsubaCarryProduct, Nat.div_eq_of_lt hab, Nat.div_eq_of_lt hcd]

/-- Repaired bottom-up Karatsuba combination formula with MSB carry bookkeeping
(`main.tex:353-355`): shifts `ac` left by `2 * k`, shifts `(psum - ac - bd)` left by `k`, and adds
`bd`. -/
@[expose] def karatsubaCombine (k a b c d ac bd prodRem : ℕ) : ℕ :=
  let psum := karatsubaCarryProduct k a b c d prodRem
  ac * 2 ^ (2 * k) + (psum - ac - bd) * 2 ^ k + bd

theorem karatsubaCombine_eq (k a b c d : ℕ) :
    karatsubaCombine k a b c d (a * c) (b * d) (((a + b) % 2 ^ k) * ((c + d) % 2 ^ k)) =
      (a * 2 ^ k + b) * (c * 2 ^ k + d) := by
  simp only [karatsubaCombine, karatsubaCarryProduct_eq]
  have hpow : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [two_mul, pow_add, sq]
  rw [hpow]
  exact (karatsuba_nat_identity a b c d (2 ^ k)).symm

/-- Carry-overflow witness illustrating the remark at `main.tex:355`:
for `m = 11₂ = 3` (length `2 = 2¹`), `a + b = 1 + 1 = 2 = 10₂` exceeds 1 bit, so without MSB
carry bookkeeping the right child cannot remain half-length. -/
theorem karatsuba_carry_overflow_witness :
    let m : List Bool := [true, true]
    m.length = 2 ^ 1 ∧
      bitVal (bitSlice m 1 1) + bitVal (bitSlice m 2 2) = 2 ∧
      ¬ (bitVal (bitSlice m 1 1) + bitVal (bitSlice m 2 2) < 2 ^ 1) := by
  decide

/-! ## Complete Ternary Tree Geometry (`main.tex:342-347, 517-579`) -/

/-- Total number of nodes in a complete ternary tree of depth `d` (levels `0..d`):
`1 + 3 + ⋯ + 3^d = (3^{d+1} - 1) / 2`. -/
@[expose] def ternarySize : ℕ → ℕ
  | 0 => 1
  | d + 1 => 3 * ternarySize d + 1

/-- Number of leaves at depth `d` (`3^d = (2^d)^{\lg 3} = |n|^{\lg 3}`). -/
@[expose] def ternaryLeaves (d : ℕ) : ℕ :=
  3 ^ d

theorem ternarySize_pos (d : ℕ) : 0 < ternarySize d := by
  cases d <;> simp [ternarySize]

theorem two_mul_ternarySize_add_one (d : ℕ) : 2 * ternarySize d + 1 = 3 ^ (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [ternarySize, pow_succ]
    omega

theorem ternarySize_eq_div (d : ℕ) : ternarySize d = (3 ^ (d + 1) - 1) / 2 := by
  have h := two_mul_ternarySize_add_one d
  omega

/-- Depth of 1-indexed ternary-tree node `i` (`1 ↦ 0`, children `3p-1, 3p, 3p+1 ↦ depth p + 1`). -/
@[expose] def ternaryDepth : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => ternaryDepth ((n + 3) / 3) + 1
termination_by n => n
decreasing_by omega

@[simp]
theorem ternaryDepth_one : ternaryDepth 1 = 0 := by
  rw [ternaryDepth]

theorem ternaryDepth_of_ge_two {i : ℕ} (hi : 2 ≤ i) :
    ternaryDepth i = ternaryDepth ((i + 1) / 3) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [ternaryDepth]

theorem ternaryDepth_leftChild {p : ℕ} (hp : 1 ≤ p) :
    ternaryDepth (3 * p - 1) = ternaryDepth p + 1 := by
  rw [ternaryDepth_of_ge_two (by omega)]
  have hdiv : (3 * p - 1 + 1) / 3 = p := by omega
  rw [hdiv]

theorem ternaryDepth_midChild {p : ℕ} (hp : 1 ≤ p) :
    ternaryDepth (3 * p) = ternaryDepth p + 1 := by
  rw [ternaryDepth_of_ge_two (by omega)]
  have hdiv : (3 * p + 1) / 3 = p := by omega
  rw [hdiv]

theorem ternaryDepth_rightChild {p : ℕ} (hp : 1 ≤ p) :
    ternaryDepth (3 * p + 1) = ternaryDepth p + 1 := by
  rw [ternaryDepth_of_ge_two (by omega)]
  have hdiv : (3 * p + 1 + 1) / 3 = p := by omega
  rw [hdiv]

theorem le_ternarySize_iff_depth_le (d : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    i ≤ ternarySize d ↔ ternaryDepth i ≤ d := by
  induction d generalizing i with
  | zero =>
    simp only [ternarySize, Nat.le_zero]
    constructor
    · intro hle
      have h1 : i = 1 := by omega
      subst h1; exact ternaryDepth_one
    · intro hd
      by_cases h1 : i = 1
      · omega
      · rw [ternaryDepth_of_ge_two (by omega)] at hd
        omega
  | succ d ih =>
    by_cases h1 : i = 1
    · subst h1
      simp only [ternaryDepth_one, Nat.zero_le, iff_true]
      exact ternarySize_pos (d + 1)
    · have hi2 : 2 ≤ i := by omega
      rw [ternaryDepth_of_ge_two hi2, ternarySize]
      have hp1 : 1 ≤ (i + 1) / 3 := by omega
      have hiff := ih hp1
      constructor
      · intro hle
        have : (i + 1) / 3 ≤ ternarySize d := by omega
        have := hiff.1 this
        omega
      · intro hd
        have : ternaryDepth ((i + 1) / 3) ≤ d := by omega
        have := hiff.2 this
        omega

theorem ternaryInternal_iff_depth_lt (d : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    3 * i + 1 ≤ ternarySize d ↔ ternaryDepth i < d := by
  rw [le_ternarySize_iff_depth_le d (by omega), ternaryDepth_rightChild hi]
  omega

/-- Root node (1-indexed node `1`) of the depth-`d` ternary tree. -/
@[expose] def ternaryRoot (d : ℕ) : Fin (ternarySize d) :=
  ⟨0, ternarySize_pos d⟩

/-- Left child (`3i - 1`) of an internal node `u` in the depth-`d` ternary tree. -/
@[expose] def ternaryLeftChild {d : ℕ} (u : Fin (ternarySize d))
    (hu : 3 * (u.val + 1) + 1 ≤ ternarySize d) : Fin (ternarySize d) :=
  ⟨3 * (u.val + 1) - 2, by omega⟩

/-- Middle child (`3i`) of an internal node `u` in the depth-`d` ternary tree. -/
@[expose] def ternaryMidChild {d : ℕ} (u : Fin (ternarySize d))
    (hu : 3 * (u.val + 1) + 1 ≤ ternarySize d) : Fin (ternarySize d) :=
  ⟨3 * (u.val + 1) - 1, by omega⟩

/-- Right child (`3i + 1`) of an internal node `u` in the depth-`d` ternary tree. -/
@[expose] def ternaryRightChild {d : ℕ} (u : Fin (ternarySize d))
    (hu : 3 * (u.val + 1) + 1 ≤ ternarySize d) : Fin (ternarySize d) :=
  ⟨3 * (u.val + 1), by omega⟩

private theorem ternaryChild_ids {d : ℕ} {u : Fin (ternarySize d)}
    (hu : 3 * (u.val + 1) + 1 ≤ ternarySize d) :
    (ternaryLeftChild u hu).val + 1 = 3 * (u.val + 1) - 1 ∧
    (ternaryMidChild u hu).val + 1 = 3 * (u.val + 1) ∧
    (ternaryRightChild u hu).val + 1 = 3 * (u.val + 1) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ternaryLeftChild]; omega
  · simp [ternaryMidChild]; omega
  · simp [ternaryRightChild]

/-- Parent (`(i + 1) / 3`) of a node `u` (meaningful for `u ≠ ternaryRoot d`). -/
@[expose] def ternaryParentNode {d : ℕ} (u : Fin (ternarySize d)) : Fin (ternarySize d) :=
  ⟨(u.val + 2) / 3 - 1, by
    have hlt := u.isLt
    omega⟩

/-- Which of its parent's three children (`0 = left`, `1 = mid`, `2 = right`) a non-root node is. -/
@[expose] def ternaryChildBranch {d : ℕ} (u : Fin (ternarySize d)) : Fin 3 :=
  ⟨(u.val + 2) % 3, Nat.mod_lt _ (by decide)⟩

private theorem ternaryParentNode_id {d : ℕ} {u : Fin (ternarySize d)} (hu : u.val ≠ 0) :
    (ternaryParentNode u).val + 1 = (u.val + 2) / 3 := by
  simp only [ternaryParentNode]
  omega

private theorem ternaryParentNode_internal {d : ℕ} {u : Fin (ternarySize d)} (hu : u.val ≠ 0) :
    3 * ((ternaryParentNode u).val + 1) + 1 ≤ ternarySize d := by
  have hdep : ternaryDepth (u.val + 1) ≤ d :=
    (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
  rw [ternaryDepth_of_ge_two (by omega)] at hdep
  have hadd : u.val + 1 + 1 = u.val + 2 := by omega
  rw [hadd] at hdep
  rw [ternaryInternal_iff_depth_lt d (by omega), ternaryParentNode_id hu]
  omega

/-- Computes the `(m, n)` bitstrings passed from a parent holding `(mP, nP)` to child branch
`0` (left half `a, c`), `1` (right half `b, d`), or `2` (MSB-bookkept sums `(a+b) mod 2^k`,
`(c+d) mod 2^k` per `main.tex:355`). -/
@[expose] def karatsubaChildInputs (mP nP : List Bool) (branch : Fin 3) :
    List Bool × List Bool :=
  let k := mP.length / 2
  match branch.val with
  | 0 => (bitSlice mP 1 k, bitSlice nP 1 k)
  | 1 => (bitSlice mP (k + 1) (2 * k), bitSlice nP (k + 1) (2 * k))
  | _ =>
    let a := bitVal (bitSlice mP 1 k)
    let b := bitVal (bitSlice mP (k + 1) (2 * k))
    let c := bitVal (bitSlice nP 1 k)
    let d := bitVal (bitSlice nP (k + 1) (2 * k))
    (natToBitString k (a + b), natToBitString k (c + d))

theorem karatsubaChildInputs_length {mP nP : List Bool} {k : ℕ}
    (hm : mP.length = 2 * k) (hn : nP.length = 2 * k) (branch : Fin 3) :
    (karatsubaChildInputs mP nP branch).1.length = k ∧
    (karatsubaChildInputs mP nP branch).2.length = k := by
  have hk : mP.length / 2 = k := by omega
  rcases branch with ⟨b, hb⟩
  match b, hb with
  | 0, _ =>
    simp only [karatsubaChildInputs, hk, bitSlice_first_half, List.length_take]
    omega
  | 1, _ =>
    simp only [karatsubaChildInputs, hk, bitSlice_second_half hm, bitSlice_second_half hn,
      List.length_drop]
    omega
  | 2, _ =>
    simp [karatsubaChildInputs, hk, length_natToBitString]

/-! ## Local Node State and Literal BottomUp Counterexample (`main.tex:400-402, 451-452`) -/

/-- Local state stored at each node `i` in Algorithm 1 (`\label{algorithm:parallel-karatsuba}`,
`main.tex:346-458`): operand bitstrings `mStr`, `nStr`, shift counter `shift`, and answer `ans`. -/
@[ext]
structure KaratsubaNodeState where
  /-- Local copy of the first operand bitstring `m.i`. -/
  mStr : List Bool
  /-- Local copy of the second operand bitstring `n.i`. -/
  nStr : List Bool
  /-- Shift exponent `shift.i` (`0` at leaves, `2^{h-1}` at height `h ≥ 1`). -/
  shift : ℕ
  /-- Partial product `ans.i`. -/
  ans : ℕ
deriving DecidableEq

/-- Base total order on `KaratsubaNodeState` obtained by lexicographic embedding. -/
@[instance_reducible]
def karatsubaNodeBaseOrder : LinearOrder KaratsubaNodeState :=
  let embed : KaratsubaNodeState →
      List Bool ×ₗ List Bool ×ₗ ℕ ×ₗ ℕ :=
    fun st ↦ toLex (st.mStr, toLex (st.nStr, toLex (st.shift, st.ans)))
  LinearOrder.lift' embed fun a b h ↦ by
    cases a; cases b
    simp only [embed, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Literal `BottomUp` formula printed at `main.tex:400-402` and `main.tex:451-452`:
`ans.(3i-1) << shift.i + (ans.(3i+1) - ans.(3i-1) - ans.(3i)) << shift.(3i) + ans.(3i+1)`. -/
@[expose] def karatsubaBottomUpLiteral (shiftSelf shiftMid ansL ansM ansR : ℕ) : ℕ :=
  ansL * 2 ^ shiftSelf + (ansR - ansL - ansM) * 2 ^ shiftMid + ansR

/-- Literal `BottomUp` formula with `+ ans.(3i+1)` fixed to `+ ans.(3i)` while retaining the
printed shift amounts `shift.i` and `shift.(3i)`. -/
@[expose] def karatsubaBottomUpLiteralShiftsOnly (shiftSelf shiftMid ansL ansM ansR : ℕ) : ℕ :=
  ansL * 2 ^ shiftSelf + (ansR - ansL - ansM) * 2 ^ shiftMid + ansM

/-- `Forbidden-Multiplication-Karatsuba-Shift(i)` (`main.tex:363-370, 423-429`) with mutually
exclusive `if / else if` branches. -/
def ForbiddenKaratsubaShift (d : ℕ) (s : Fin (ternarySize d) → KaratsubaNodeState)
    (u : Fin (ternarySize d)) : Prop :=
  if (s u).mStr.length = 1 ∧ (s u).nStr.length = 1 then
    (s u).shift ≠ 0
  else if hu : 3 * (u.val + 1) + 1 ≤ ternarySize d then
    let shL := (s (ternaryLeftChild u hu)).shift
    let shM := (s (ternaryMidChild u hu)).shift
    let shR := (s (ternaryRightChild u hu)).shift
    if shM = 0 ∧ shL = 0 ∧ 0 ≤ shR then
      (s u).shift ≠ 1
    else if 0 < shM ∧ shM = shL ∧ shM ≤ shR then
      (s u).shift ≠ shM * 2
    else
      False
  else
    False

/-- `Forbidden-Multiplication-Karatsuba-TopDown(i)` in parent-writes form (`main.tex:377-388`,
with MSB carry bookkeeping per `main.tex:355` and `|n.i| > 1` for the typo `n.i > 1` at
`main.tex:381`). -/
def ForbiddenKaratsubaTopDownParent (d : ℕ) (m n : List Bool)
    (s : Fin (ternarySize d) → KaratsubaNodeState) (u : Fin (ternarySize d)) : Prop :=
  (u = ternaryRoot d ∧ ((s u).mStr ≠ m ∨ (s u).nStr ≠ n)) ∨
  ∃ hu : 3 * (u.val + 1) + 1 ≤ ternarySize d,
    1 < (s u).mStr.length ∧ 1 < (s u).nStr.length ∧
    (((s (ternaryLeftChild u hu)).mStr, (s (ternaryLeftChild u hu)).nStr) ≠
        karatsubaChildInputs (s u).mStr (s u).nStr ⟨0, by decide⟩ ∨
     ((s (ternaryMidChild u hu)).mStr, (s (ternaryMidChild u hu)).nStr) ≠
        karatsubaChildInputs (s u).mStr (s u).nStr ⟨1, by decide⟩ ∨
     ((s (ternaryRightChild u hu)).mStr, (s (ternaryRightChild u hu)).nStr) ≠
        karatsubaChildInputs (s u).mStr (s u).nStr ⟨2, by decide⟩)

/-- Literal `Forbidden-Multiplication-Karatsuba-BottomUp(i)` (`main.tex:396-404`). -/
def ForbiddenKaratsubaBottomUpLiteral (d : ℕ)
    (s : Fin (ternarySize d) → KaratsubaNodeState) (u : Fin (ternarySize d)) : Prop :=
  if (s u).mStr.length = 1 ∧ (s u).nStr.length = 1 then
    (s u).ans ≠ bitVal (s u).mStr * bitVal (s u).nStr
  else if hu : 3 * (u.val + 1) + 1 ≤ ternarySize d then
    1 < (s u).mStr.length ∧ 1 < (s u).nStr.length ∧
      (s u).ans ≠ karatsubaBottomUpLiteral (s u).shift (s (ternaryMidChild u hu)).shift
        (s (ternaryLeftChild u hu)).ans (s (ternaryMidChild u hu)).ans
        (s (ternaryRightChild u hu)).ans
  else
    False

/-- Concrete 13-node state for Example 1 (`0100₂ × 0100₂ = 4 × 4 = 16`) satisfying the literal
Shift, TopDown, and BottomUp predicates while storing `ans.1 = 5 ≠ 16`. -/
private def example1LiteralState : Fin (ternarySize 2) → KaratsubaNodeState
  | ⟨0, _⟩ => ⟨[false, true, false, false], [false, true, false, false], 2, 5⟩
  | ⟨1, _⟩ => ⟨[false, true], [false, true], 1, 1⟩
  | ⟨2, _⟩ => ⟨[false, false], [false, false], 1, 0⟩
  | ⟨3, _⟩ => ⟨[false, true], [false, true], 1, 1⟩
  | ⟨4, _⟩ => ⟨[false], [false], 0, 0⟩
  | ⟨5, _⟩ => ⟨[true], [true], 0, 1⟩
  | ⟨6, _⟩ => ⟨[true], [true], 0, 1⟩
  | ⟨7, _⟩ => ⟨[false], [false], 0, 0⟩
  | ⟨8, _⟩ => ⟨[false], [false], 0, 0⟩
  | ⟨9, _⟩ => ⟨[false], [false], 0, 0⟩
  | ⟨10, _⟩ => ⟨[false], [false], 0, 0⟩
  | ⟨11, _⟩ => ⟨[true], [true], 0, 1⟩
  | ⟨12, _⟩ => ⟨[true], [true], 0, 1⟩

/-- Counterexample refuting correctness of the literal `Forbidden-Multiplication-Karatsuba-BottomUp`
formula at `main.tex:400-402` and `main.tex:451-452`:
even on Example 1 (`m = n = 0100₂ = 4`, length `4 = 2²`, carry-free at every node), there exists
a global state satisfying all three literal predicates (`∀ u, ¬ Shift ∧ ¬ TopDown ∧ ¬ BottomUp`)
whose root stores `ans.1 = 5 ≠ 16 = 4 × 4` (and fixing only `+ ans.(3i+1)` to `+ ans.(3i)` still
yields `4 ≠ 16`). -/
theorem karatsuba_bottomUpLiteral_counterexample :
    let m : List Bool := [false, true, false, false]
    let n : List Bool := [false, true, false, false]
    (m.length = 2 ^ 2 ∧ n.length = 2 ^ 2) ∧
    (∃ s : Fin (ternarySize 2) → KaratsubaNodeState,
      (∀ u, ¬ ForbiddenKaratsubaShift 2 s u ∧
            ¬ ForbiddenKaratsubaTopDownParent 2 m n s u ∧
            ¬ ForbiddenKaratsubaBottomUpLiteral 2 s u) ∧
      (s (ternaryRoot 2)).ans = 5 ∧
      bitVal m * bitVal n = 16 ∧
      (s (ternaryRoot 2)).ans ≠ bitVal m * bitVal n) ∧
    karatsubaBottomUpLiteralShiftsOnly 2 1 1 0 1 = 4 := by
  refine ⟨⟨rfl, rfl⟩, ⟨example1LiteralState, ?_, rfl, rfl, by decide⟩, rfl⟩
  have hc4 :
      karatsubaChildInputs [false, true, false, false] [false, true, false, false] 0 =
        ([false, true], [false, true]) ∧
      karatsubaChildInputs [false, true, false, false] [false, true, false, false] 1 =
        ([false, false], [false, false]) ∧
      karatsubaChildInputs [false, true, false, false] [false, true, false, false] 2 =
        ([false, true], [false, true]) := by decide
  have hc2 :
      karatsubaChildInputs [false, true] [false, true] 0 = ([false], [false]) ∧
      karatsubaChildInputs [false, true] [false, true] 1 = ([true], [true]) ∧
      karatsubaChildInputs [false, true] [false, true] 2 = ([true], [true]) ∧
      karatsubaChildInputs [false, false] [false, false] 0 = ([false], [false]) ∧
      karatsubaChildInputs [false, false] [false, false] 1 = ([false], [false]) ∧
      karatsubaChildInputs [false, false] [false, false] 2 = ([false], [false]) := by decide
  intro u
  fin_cases u <;>
    simp [example1LiteralState, ForbiddenKaratsubaShift, ForbiddenKaratsubaTopDownParent,
      ForbiddenKaratsubaBottomUpLiteral, ternaryRoot, ternaryLeftChild, ternaryMidChild,
      ternaryRightChild, karatsubaBottomUpLiteral, hc4, hc2, bitVal_nil, bitVal_cons,
      bitNat_false, bitNat_true, Fin.ext_iff]

/-! ## Repaired Algorithm 1, Theorem 1, and Corollary 1 (`main.tex:363-625`) -/

/-- Self-updating top-down predicate (`main.tex:622-624`): each node checks its own `(m.i, n.i)`
against the root input (for `i = 1`) or its parent's `(m.p, n.p)` (for `i > 1`). -/
def ForbiddenKaratsubaTopDownSelf (d : ℕ) (m n : List Bool)
    (s : Fin (ternarySize d) → KaratsubaNodeState) (u : Fin (ternarySize d)) : Prop :=
  if u.val = 0 then
    (s u).mStr ≠ m ∨ (s u).nStr ≠ n
  else
    let p := ternaryParentNode u
    1 < (s p).mStr.length ∧ 1 < (s p).nStr.length ∧
      ((s u).mStr, (s u).nStr) ≠
        karatsubaChildInputs (s p).mStr (s p).nStr (ternaryChildBranch u)

/-- Equivalence of the parent-writes (`main.tex:377-388`) and self-updating (`main.tex:622-624`)
top-down predicates on the complete ternary tree. -/
theorem karatsubaTopDown_parent_iff_self (d : ℕ) (m n : List Bool)
    (s : Fin (ternarySize d) → KaratsubaNodeState) :
    (∀ u, ¬ ForbiddenKaratsubaTopDownParent d m n s u) ↔
    (∀ u, ¬ ForbiddenKaratsubaTopDownSelf d m n s u) := by
  constructor
  · intro hp u hself
    simp only [ForbiddenKaratsubaTopDownSelf] at hself
    split_ifs at hself with hu
    · exact hp u (Or.inl ⟨Fin.ext hu, hself⟩)
    · set p := ternaryParentNode u
      have hpin : 3 * (p.val + 1) + 1 ≤ ternarySize d := ternaryParentNode_internal hu
      rcases hself with ⟨hmP, hnP, hne⟩
      refine hp p (Or.inr ⟨hpin, hmP, hnP, ?_⟩)
      have hpid : p.val + 1 = (u.val + 2) / 3 := ternaryParentNode_id hu
      have hmod : (u.val + 2) % 3 = 0 ∨ (u.val + 2) % 3 = 1 ∨ (u.val + 2) % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · left
        have heq : ternaryLeftChild p hpin = u := Fin.ext (by simp [ternaryLeftChild]; omega)
        have hbr : ternaryChildBranch u = ⟨0, by decide⟩ := Fin.ext h0
        simpa [heq, hbr] using hne
      · right; left
        have heq : ternaryMidChild p hpin = u := Fin.ext (by simp [ternaryMidChild]; omega)
        have hbr : ternaryChildBranch u = ⟨1, by decide⟩ := Fin.ext h1
        simpa [heq, hbr] using hne
      · right; right
        have heq : ternaryRightChild p hpin = u := Fin.ext (by simp [ternaryRightChild]; omega)
        have hbr : ternaryChildBranch u = ⟨2, by decide⟩ := Fin.ext h2
        simpa [heq, hbr] using hne
  · intro hs u hpar
    rcases hpar with ⟨rfl, hroot⟩ | ⟨hu, hmP, hnP, hch⟩
    · refine hs (ternaryRoot d) ?_
      simp only [ForbiddenKaratsubaTopDownSelf, ternaryRoot, ite_true]
      exact hroot
    · rcases hch with hL | hM | hR
      · let c := ternaryLeftChild u hu
        have hcne : c.val ≠ 0 := by simp [c, ternaryLeftChild]; omega
        have hp : ternaryParentNode c = u :=
          Fin.ext (by simp [ternaryParentNode, c, ternaryLeftChild]; omega)
        have hbr : ternaryChildBranch c = ⟨0, by decide⟩ :=
          Fin.ext (by simp [ternaryChildBranch, c, ternaryLeftChild]; omega)
        refine hs c ?_
        simp only [ForbiddenKaratsubaTopDownSelf, hcne, ite_false, hp, hbr]
        exact ⟨hmP, hnP, hL⟩
      · let c := ternaryMidChild u hu
        have hcne : c.val ≠ 0 := by simp [c, ternaryMidChild]; omega
        have hp : ternaryParentNode c = u :=
          Fin.ext (by simp [ternaryParentNode, c, ternaryMidChild]; omega)
        have hbr : ternaryChildBranch c = ⟨1, by decide⟩ :=
          Fin.ext (by simp [ternaryChildBranch, c, ternaryMidChild]; omega)
        refine hs c ?_
        simp only [ForbiddenKaratsubaTopDownSelf, hcne, ite_false, hp, hbr]
        exact ⟨hmP, hnP, hM⟩
      · let c := ternaryRightChild u hu
        have hcne : c.val ≠ 0 := by simp [c, ternaryRightChild]
        have hp : ternaryParentNode c = u :=
          Fin.ext (by simp [ternaryParentNode, c, ternaryRightChild]; omega)
        have hbr : ternaryChildBranch c = ⟨2, by decide⟩ :=
          Fin.ext (by simp [ternaryChildBranch, c, ternaryRightChild])
        refine hs c ?_
        simp only [ForbiddenKaratsubaTopDownSelf, hcne, ite_false, hp, hbr]
        exact ⟨hmP, hnP, hR⟩

/-- Repaired `Forbidden-Multiplication-Karatsuba-BottomUp(i)` (`main.tex:353-355, 396-404`):
uses `<< (2 * shift.i)`, `<< shift.i`, `+ ans.(3i)`, and MSB carry bookkeeping (`main.tex:355`). -/
def ForbiddenKaratsubaBottomUp (d : ℕ) (s : Fin (ternarySize d) → KaratsubaNodeState)
    (u : Fin (ternarySize d)) : Prop :=
  if (s u).mStr.length = 1 ∧ (s u).nStr.length = 1 then
    (s u).ans ≠ bitVal (s u).mStr * bitVal (s u).nStr
  else if hu : 3 * (u.val + 1) + 1 ≤ ternarySize d then
    1 < (s u).mStr.length ∧ 1 < (s u).nStr.length ∧
      let k := (s u).mStr.length / 2
      let a := bitVal (bitSlice (s u).mStr 1 k)
      let b := bitVal (bitSlice (s u).mStr (k + 1) (2 * k))
      let c := bitVal (bitSlice (s u).nStr 1 k)
      let dd := bitVal (bitSlice (s u).nStr (k + 1) (2 * k))
      (s u).ans ≠ karatsubaCombine (s u).shift a b c dd
        (s (ternaryLeftChild u hu)).ans (s (ternaryMidChild u hu)).ans
        (s (ternaryRightChild u hu)).ans
  else
    False

/-- Repaired global predicate of Theorem 1 (`main.tex:581-589`):
`∀ u, ¬ (Shift u ∨ TopDown u ∨ BottomUp u)`. -/
def KaratsubaPredicate (d : ℕ) (m n : List Bool)
    (s : Fin (ternarySize d) → KaratsubaNodeState) : Prop :=
  ∀ u, ¬ (ForbiddenKaratsubaShift d s u ∨
          ForbiddenKaratsubaTopDownParent d m n s u ∨
          ForbiddenKaratsubaBottomUp d s u)

/-- Target operand bitstrings `(m.i, n.i)` at 1-indexed node `i` computed top-down from `(m, n)`. -/
@[expose] def karatsubaTargetMN (m n : List Bool) : ℕ → List Bool × List Bool
  | 0 => (m, n)
  | 1 => (m, n)
  | k + 2 =>
    let p := karatsubaTargetMN m n ((k + 3) / 3)
    karatsubaChildInputs p.1 p.2 ⟨(k + 3) % 3, Nat.mod_lt _ (by decide)⟩
termination_by k => k
decreasing_by omega

@[simp]
theorem karatsubaTargetMN_one (m n : List Bool) : karatsubaTargetMN m n 1 = (m, n) := by
  rw [karatsubaTargetMN]

theorem karatsubaTargetMN_of_ge_two (m n : List Bool) {i : ℕ} (hi : 2 ≤ i) :
    karatsubaTargetMN m n i =
      karatsubaChildInputs (karatsubaTargetMN m n ((i + 1) / 3)).1
        (karatsubaTargetMN m n ((i + 1) / 3)).2 ⟨(i + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [karatsubaTargetMN]

theorem karatsubaTargetMN_left (m n : List Bool) {p : ℕ} (hp : 1 ≤ p) :
    karatsubaTargetMN m n (3 * p - 1) =
      karatsubaChildInputs (karatsubaTargetMN m n p).1
        (karatsubaTargetMN m n p).2 ⟨0, by decide⟩ := by
  rw [karatsubaTargetMN_of_ge_two m n (by omega)]
  have hdiv : (3 * p - 1 + 1) / 3 = p := by omega
  have hmod : (3 * p - 1 + 1) % 3 = 0 := by omega
  simp only [hdiv, hmod]

theorem karatsubaTargetMN_mid (m n : List Bool) {p : ℕ} (hp : 1 ≤ p) :
    karatsubaTargetMN m n (3 * p) =
      karatsubaChildInputs (karatsubaTargetMN m n p).1
        (karatsubaTargetMN m n p).2 ⟨1, by decide⟩ := by
  rw [karatsubaTargetMN_of_ge_two m n (by omega)]
  have hdiv : (3 * p + 1) / 3 = p := by omega
  have hmod : (3 * p + 1) % 3 = 1 := by omega
  simp only [hdiv, hmod]

theorem karatsubaTargetMN_right (m n : List Bool) {p : ℕ} (hp : 1 ≤ p) :
    karatsubaTargetMN m n (3 * p + 1) =
      karatsubaChildInputs (karatsubaTargetMN m n p).1
        (karatsubaTargetMN m n p).2 ⟨2, by decide⟩ := by
  rw [karatsubaTargetMN_of_ge_two m n (by omega)]
  have hdiv : (3 * p + 1 + 1) / 3 = p := by omega
  have hmod : (3 * p + 1 + 1) % 3 = 2 := by omega
  simp only [hdiv, hmod]

theorem karatsubaTargetMN_length {d : ℕ} {m n : List Bool}
    (hm : m.length = 2 ^ d) (hn : n.length = 2 ^ d)
    {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ ternarySize d) :
    (karatsubaTargetMN m n i).1.length = 2 ^ (d - ternaryDepth i) ∧
    (karatsubaTargetMN m n i).2.length = 2 ^ (d - ternaryDepth i) := by
  have hdep : ternaryDepth i ≤ d := (le_ternarySize_iff_depth_le d hi1).1 hid
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h1 : i = 1
    · subst h1; simpa using ⟨hm, hn⟩
    · have hi2 : 2 ≤ i := by omega
      have hp1 : 1 ≤ (i + 1) / 3 := by omega
      have hplt : (i + 1) / 3 < i := by omega
      have hdep_eq : ternaryDepth i = ternaryDepth ((i + 1) / 3) + 1 := ternaryDepth_of_ge_two hi2
      have hpdep : ternaryDepth ((i + 1) / 3) < d := by omega
      have hple : (i + 1) / 3 ≤ ternarySize d :=
        (le_ternarySize_iff_depth_le d hp1).2 (by omega)
      have hplen := ih ((i + 1) / 3) hplt hp1 hple (by omega)
      have hpow : 2 ^ (d - ternaryDepth ((i + 1) / 3)) = 2 * 2 ^ (d - ternaryDepth i) := by
        have hsub : d - ternaryDepth ((i + 1) / 3) = (d - ternaryDepth i) + 1 := by omega
        rw [hsub, pow_succ']
      rw [hpow] at hplen
      rw [karatsubaTargetMN_of_ge_two m n hi2]
      exact karatsubaChildInputs_length hplen.1 hplen.2 _

/-- Target shift value at node `i` in a depth-`d` ternary tree:
`0` at leaves (`height = 0`), `2^{h - 1}` at height `h ≥ 1`. -/
@[expose] def karatsubaTargetShift (d i : ℕ) : ℕ :=
  let h := d - ternaryDepth i
  if h = 0 then 0 else 2 ^ (h - 1)

/-- Unique optimal global state of parallel Karatsuba multiplication on depth `d` with inputs
`m, n`. -/
@[expose] def karatsubaTargetState (d : ℕ) (m n : List Bool)
    (u : Fin (ternarySize d)) : KaratsubaNodeState :=
  let mn := karatsubaTargetMN m n (u.val + 1)
  ⟨mn.1, mn.2, karatsubaTargetShift d (u.val + 1), bitVal mn.1 * bitVal mn.2⟩

/-- At the root node `1`, `karatsubaTargetState` stores the exact product `bitVal m * bitVal n`. -/
theorem karatsubaTargetState_root_ans (d : ℕ) (m n : List Bool) :
    (karatsubaTargetState d m n (ternaryRoot d)).ans = bitVal m * bitVal n := by
  simp [karatsubaTargetState, ternaryRoot]

private theorem karatsubaTargetShift_children {d i : ℕ} (hi : 1 ≤ i) :
    karatsubaTargetShift d (3 * i - 1) = karatsubaTargetShift d (3 * i) ∧
    karatsubaTargetShift d (3 * i) = karatsubaTargetShift d (3 * i + 1) := by
  simp [karatsubaTargetShift, ternaryDepth_leftChild hi, ternaryDepth_midChild hi,
    ternaryDepth_rightChild hi]

/-- Shared recurrence characterization for `karatsubaTargetShift` at an internal node `i`
(`ternaryDepth i < d`). -/
private theorem karatsubaTargetShift_internal_cases {d i : ℕ} (hi : 1 ≤ i)
    (hdep : ternaryDepth i < d) :
    (karatsubaTargetShift d (3 * i) = 0 ∧
      karatsubaTargetShift d (3 * i - 1) = 0 ∧
      karatsubaTargetShift d i = 1) ∨
    (0 < karatsubaTargetShift d (3 * i) ∧
      karatsubaTargetShift d (3 * i) = karatsubaTargetShift d (3 * i - 1) ∧
      karatsubaTargetShift d (3 * i) ≤ karatsubaTargetShift d (3 * i + 1) ∧
      karatsubaTargetShift d i = karatsubaTargetShift d (3 * i) * 2) := by
  have hcheq := karatsubaTargetShift_children (d := d) hi
  by_cases hh1 : d - ternaryDepth i = 1
  · left
    have hsub0 : d - (ternaryDepth i + 1) = 0 := by omega
    have hch0 : karatsubaTargetShift d (3 * i) = 0 := by
      simp [karatsubaTargetShift, ternaryDepth_midChild hi, hsub0]
    have hself1 : karatsubaTargetShift d i = 1 := by
      simp [karatsubaTargetShift, hh1]
    exact ⟨hch0, hcheq.1.trans hch0, hself1⟩
  · right
    have hnz1 : d - ternaryDepth i ≠ 0 := by omega
    have hnz2 : d - (ternaryDepth i + 1) ≠ 0 := by omega
    have hch_eq : karatsubaTargetShift d (3 * i) = 2 ^ (d - (ternaryDepth i + 1) - 1) := by
      simp [karatsubaTargetShift, ternaryDepth_midChild hi, hnz2]
    have hch_pos : 0 < karatsubaTargetShift d (3 * i) := by
      rw [hch_eq]; exact Nat.two_pow_pos _
    have hself_eq : karatsubaTargetShift d i = karatsubaTargetShift d (3 * i) * 2 := by
      rw [hch_eq]
      simp only [karatsubaTargetShift, hnz1, ite_false]
      have hexp : d - ternaryDepth i - 1 = (d - (ternaryDepth i + 1) - 1) + 1 := by omega
      rw [hexp, pow_succ]
    exact ⟨hch_pos, hcheq.1.symm, le_of_eq hcheq.2, hself_eq⟩

/-- Shared combination identity for `karatsubaTargetMN` at an internal node `i`. -/
private theorem karatsubaTargetCombine_eq {d : ℕ} {m n : List Bool}
    (hm : m.length = 2 ^ d) (hn : n.length = 2 ^ d)
    {i : ℕ} (hi : 1 ≤ i) (hdep : ternaryDepth i < d) :
    let mU := (karatsubaTargetMN m n i).1
    let nU := (karatsubaTargetMN m n i).2
    let k := mU.length / 2
    karatsubaCombine (karatsubaTargetShift d i)
      (bitVal (bitSlice mU 1 k)) (bitVal (bitSlice mU (k + 1) (2 * k)))
      (bitVal (bitSlice nU 1 k)) (bitVal (bitSlice nU (k + 1) (2 * k)))
      (bitVal (karatsubaTargetMN m n (3 * i - 1)).1 *
        bitVal (karatsubaTargetMN m n (3 * i - 1)).2)
      (bitVal (karatsubaTargetMN m n (3 * i)).1 *
        bitVal (karatsubaTargetMN m n (3 * i)).2)
      (bitVal (karatsubaTargetMN m n (3 * i + 1)).1 *
        bitVal (karatsubaTargetMN m n (3 * i + 1)).2) =
    bitVal mU * bitVal nU := by
  have hid : i ≤ ternarySize d := (le_ternarySize_iff_depth_le d hi).2 (by omega)
  have hlen := karatsubaTargetMN_length hm hn hi hid
  set mU := (karatsubaTargetMN m n i).1
  set nU := (karatsubaTargetMN m n i).2
  set k := 2 ^ (d - ternaryDepth i - 1)
  have hnz : d - ternaryDepth i ≠ 0 := by omega
  have hk_len : 2 ^ (d - ternaryDepth i) = 2 * k := by
    have hsub : d - ternaryDepth i = (d - ternaryDepth i - 1) + 1 := by omega
    rw [hsub, pow_succ']
  have hmU : mU.length = 2 * k := hlen.1.trans hk_len
  have hnU : nU.length = 2 * k := hlen.2.trans hk_len
  have hdiv : mU.length / 2 = k := by omega
  have hsh : karatsubaTargetShift d i = k := by simp [karatsubaTargetShift, hnz, k]
  simp only [hsh, karatsubaTargetMN_left m n hi, karatsubaTargetMN_mid m n hi,
    karatsubaTargetMN_right m n hi, karatsubaChildInputs, bitVal_natToBitString]
  change karatsubaCombine k (bitVal (bitSlice mU 1 (mU.length / 2)))
    (bitVal (bitSlice mU (mU.length / 2 + 1) (2 * (mU.length / 2))))
    (bitVal (bitSlice nU 1 (mU.length / 2)))
    (bitVal (bitSlice nU (mU.length / 2 + 1) (2 * (mU.length / 2))))
    (bitVal (bitSlice mU 1 (mU.length / 2)) * bitVal (bitSlice nU 1 (mU.length / 2)))
    (bitVal (bitSlice mU (mU.length / 2 + 1) (2 * (mU.length / 2))) *
      bitVal (bitSlice nU (mU.length / 2 + 1) (2 * (mU.length / 2))))
    (((bitVal (bitSlice mU 1 (mU.length / 2)) +
        bitVal (bitSlice mU (mU.length / 2 + 1) (2 * (mU.length / 2)))) % 2 ^ (mU.length / 2)) *
      ((bitVal (bitSlice nU 1 (mU.length / 2)) +
        bitVal (bitSlice nU (mU.length / 2 + 1) (2 * (mU.length / 2)))) % 2 ^ (mU.length / 2))) =
    bitVal mU * bitVal nU
  rw [hdiv, karatsubaCombine_eq, ← bitVal_split_halves hmU, ← bitVal_split_halves hnU]

private theorem karatsubaTargetState_satisfies {d : ℕ} {m n : List Bool}
    (hm : m.length = 2 ^ d) (hn : n.length = 2 ^ d) :
    KaratsubaPredicate d m n (karatsubaTargetState d m n) := by
  intro u
  have hlen := karatsubaTargetMN_length hm hn (i := u.val + 1) (by omega) (by omega)
  have hdep_le : ternaryDepth (u.val + 1) ≤ d :=
    (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
  push Not
  refine ⟨?_, ?_, ?_⟩
  · -- Shift
    simp only [ForbiddenKaratsubaShift, karatsubaTargetState, hlen.1, hlen.2]
    by_cases hleaf : d - ternaryDepth (u.val + 1) = 0
    · simp [karatsubaTargetShift, hleaf]
    · have hlt : ternaryDepth (u.val + 1) < d := by omega
      have hint : 3 * (u.val + 1) + 1 ≤ ternarySize d :=
        (ternaryInternal_iff_depth_lt d (by omega)).2 hlt
      have hgt1 : 1 < 2 ^ (d - ternaryDepth (u.val + 1)) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (d - ternaryDepth (u.val + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have hne1 : ¬ (2 ^ (d - ternaryDepth (u.val + 1)) = 1 ∧
          2 ^ (d - ternaryDepth (u.val + 1)) = 1) := by omega
      have ⟨hL, hM, hR⟩ := ternaryChild_ids hint
      simp only [hne1, ite_false, hint, dite_true, hL, hM, hR]
      rcases karatsubaTargetShift_internal_cases (d := d) (i := u.val + 1) (by omega) hlt with
        ⟨hM0, hL0, hS1⟩ | ⟨hMpos, hML, _, hS2⟩
      · simp [hM0, hL0, hS1]
      · have hLne : karatsubaTargetShift d (3 * (u.val + 1) - 1) ≠ 0 := by omega
        simp [hML, hLne, hS2]
  · -- TopDownParent
    rintro (⟨rfl, hroot⟩ | ⟨hu, _, _, hch⟩)
    · simp [karatsubaTargetState, ternaryRoot] at hroot
    · have hu1 : 1 ≤ u.val + 1 := by omega
      have ⟨hL, hM, hR⟩ := ternaryChild_ids hu
      simp only [karatsubaTargetState, hL, hM, hR, Prod.mk.eta,
        karatsubaTargetMN_left m n hu1, karatsubaTargetMN_mid m n hu1,
        karatsubaTargetMN_right m n hu1, ne_eq, not_true_eq_false, or_self] at hch
  · -- BottomUp
    simp only [ForbiddenKaratsubaBottomUp, karatsubaTargetState]
    by_cases hleaf : d - ternaryDepth (u.val + 1) = 0
    · simp [hlen.1, hlen.2, hleaf]
    · have hlt : ternaryDepth (u.val + 1) < d := by omega
      have hint : 3 * (u.val + 1) + 1 ≤ ternarySize d :=
        (ternaryInternal_iff_depth_lt d (by omega)).2 hlt
      have hgt1 : 1 < 2 ^ (d - ternaryDepth (u.val + 1)) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (d - ternaryDepth (u.val + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have hne1 : ¬ ((karatsubaTargetMN m n (u.val + 1)).1.length = 1 ∧
          (karatsubaTargetMN m n (u.val + 1)).2.length = 1) := by omega
      have ⟨hL, hM, hR⟩ := ternaryChild_ids hint
      simp only [hne1, ite_false, hint, dite_true, hL, hM, hR]
      rintro ⟨_, _, hneq⟩
      exact hneq (karatsubaTargetCombine_eq hm hn (by omega) hlt).symm

/-- Theorem 1 uniqueness (`main.tex:581-589`):
a global state satisfies `KaratsubaPredicate d m n` iff it equals `karatsubaTargetState d m n`. -/
theorem karatsubaPredicate_iff_eq_target {d : ℕ} {m n : List Bool}
    (hm : m.length = 2 ^ d) (hn : n.length = 2 ^ d)
    (s : Fin (ternarySize d) → KaratsubaNodeState) :
    KaratsubaPredicate d m n s ↔ s = karatsubaTargetState d m n := by
  constructor
  · intro hpred
    have hshift : ∀ u, ¬ ForbiddenKaratsubaShift d s u := fun u h ↦ hpred u (Or.inl h)
    have htopP : ∀ u, ¬ ForbiddenKaratsubaTopDownParent d m n s u :=
      fun u h ↦ hpred u (Or.inr (Or.inl h))
    have htopS : ∀ u, ¬ ForbiddenKaratsubaTopDownSelf d m n s u :=
      (karatsubaTopDown_parent_iff_self d m n s).1 htopP
    have hbot : ∀ u, ¬ ForbiddenKaratsubaBottomUp d s u :=
      fun u h ↦ hpred u (Or.inr (Or.inr h))
    -- Step 1: Top-down induction on depth shows `(s u).mStr, (s u).nStr` match target.
    have hmn : ∀ k, ∀ u : Fin (ternarySize d), ternaryDepth (u.val + 1) ≤ k →
        (s u).mStr = (karatsubaTargetMN m n (u.val + 1)).1 ∧
        (s u).nStr = (karatsubaTargetMN m n (u.val + 1)).2 := by
      intro k
      induction k with
      | zero =>
        intro u hu
        have hu0 : u.val = 0 := by
          by_contra hne
          rw [ternaryDepth_of_ge_two (by omega)] at hu
          omega
        have hnot := htopS u
        simp only [ForbiddenKaratsubaTopDownSelf, hu0, ite_true, not_or, not_ne_iff] at hnot
        have hu1 : u.val + 1 = 1 := by omega
        simpa [hu1] using hnot
      | succ k ih =>
        intro u hu
        by_cases hu0 : u.val = 0
        · have hu1 : u.val + 1 = 1 := by omega
          exact ih u (by rw [hu1]; simp)
        · set p := ternaryParentNode u
          have hpid : p.val + 1 = (u.val + 2) / 3 := ternaryParentNode_id hu0
          have hadd : u.val + 1 + 1 = u.val + 2 := by omega
          have hpdep : ternaryDepth (p.val + 1) ≤ k := by
            rw [ternaryDepth_of_ge_two (by omega), hadd] at hu
            rw [hpid]; omega
          have hpmn := ih p hpdep
          have hplen := karatsubaTargetMN_length hm hn (i := p.val + 1) (by omega) (by omega)
          have hpdep_lt : ternaryDepth (p.val + 1) < d := by
            have hdep_u : ternaryDepth (u.val + 1) ≤ d :=
              (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
            rw [ternaryDepth_of_ge_two (by omega), hadd] at hdep_u
            rw [hpid]; omega
          have hpm_gt1 : 1 < (s p).mStr.length := by
            rw [hpmn.1, hplen.1]
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (d - ternaryDepth (p.val + 1)) :=
                Nat.pow_le_pow_right (by decide) (by omega)
          have hpn_gt1 : 1 < (s p).nStr.length := by
            rw [hpmn.2, hplen.2]
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (d - ternaryDepth (p.val + 1)) :=
                Nat.pow_le_pow_right (by decide) (by omega)
          have hnot := htopS u
          simp only [ForbiddenKaratsubaTopDownSelf, hu0, ite_false, not_and, not_ne_iff] at hnot
          have heq := hnot hpm_gt1 hpn_gt1
          rw [karatsubaTargetMN_of_ge_two m n (by omega), hadd]
          have hpair : ((s u).mStr, (s u).nStr) =
              karatsubaChildInputs (karatsubaTargetMN m n ((u.val + 2) / 3)).1
                (karatsubaTargetMN m n ((u.val + 2) / 3)).2
                ⟨(u.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ := by
            simpa [p, hpmn.1, hpmn.2, hpid, ternaryChildBranch] using heq
          exact Prod.mk.inj hpair
    have hmn_all : ∀ u : Fin (ternarySize d),
        (s u).mStr = (karatsubaTargetMN m n (u.val + 1)).1 ∧
        (s u).nStr = (karatsubaTargetMN m n (u.val + 1)).2 := fun u ↦
      hmn d u ((le_ternarySize_iff_depth_le d (by omega)).1 (by omega))
    -- Step 2: Bottom-up induction on height shows `shift` and `ans` match target.
    have hsh_ans : ∀ h, ∀ u : Fin (ternarySize d), d - ternaryDepth (u.val + 1) ≤ h →
        (s u).shift = karatsubaTargetShift d (u.val + 1) ∧
        (s u).ans = bitVal (karatsubaTargetMN m n (u.val + 1)).1 *
                    bitVal (karatsubaTargetMN m n (u.val + 1)).2 := by
      intro h
      induction h with
      | zero =>
        intro u hu
        have h0 : d - ternaryDepth (u.val + 1) = 0 := Nat.le_zero.1 hu
        have hlen := karatsubaTargetMN_length hm hn (i := u.val + 1) (by omega) (by omega)
        have hm1 : (s u).mStr.length = 1 := by rw [(hmn_all u).1, hlen.1, h0]; rfl
        have hn1 : (s u).nStr.length = 1 := by rw [(hmn_all u).2, hlen.2, h0]; rfl
        have hns := hshift u
        simp only [ForbiddenKaratsubaShift, hm1, hn1, and_self, ite_true, not_ne_iff] at hns
        have hnb := hbot u
        simp only [ForbiddenKaratsubaBottomUp, hm1, hn1, and_self, ite_true, not_ne_iff] at hnb
        refine ⟨by simp [karatsubaTargetShift, h0, hns], ?_⟩
        rw [hnb, (hmn_all u).1, (hmn_all u).2]
      | succ h ih =>
        intro u hu
        by_cases hle : d - ternaryDepth (u.val + 1) ≤ h
        · exact ih u hle
        · have hht : d - ternaryDepth (u.val + 1) = h + 1 := by omega
          have hdep_lt : ternaryDepth (u.val + 1) < d := by omega
          have hint : 3 * (u.val + 1) + 1 ≤ ternarySize d :=
            (ternaryInternal_iff_depth_lt d (by omega)).2 hdep_lt
          have hlen := karatsubaTargetMN_length hm hn (i := u.val + 1) (by omega) (by omega)
          have hgt1 : 1 < 2 ^ (h + 1) := by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hml : (s u).mStr.length = 2 ^ (h + 1) := by rw [(hmn_all u).1, hlen.1, hht]
          have hnl : (s u).nStr.length = 2 ^ (h + 1) := by rw [(hmn_all u).2, hlen.2, hht]
          have ⟨hL_id, hM_id, hR_id⟩ := ternaryChild_ids hint
          have ihL := ih (ternaryLeftChild u hint) (by
            rw [hL_id, ternaryDepth_leftChild (by omega)]; omega)
          have ihM := ih (ternaryMidChild u hint) (by
            rw [hM_id, ternaryDepth_midChild (by omega)]; omega)
          have ihR := ih (ternaryRightChild u hint) (by
            rw [hR_id, ternaryDepth_rightChild (by omega)]; omega)
          have hne1 : ¬ ((s u).mStr.length = 1 ∧ (s u).nStr.length = 1) := by omega
          have hsh_u : (s u).shift = karatsubaTargetShift d (u.val + 1) := by
            have hns := hshift u
            simp only [ForbiddenKaratsubaShift, hne1, ite_false, hint, dite_true,
              ihL.1, ihM.1, ihR.1, hL_id, hM_id, hR_id] at hns
            rcases karatsubaTargetShift_internal_cases (d := d) (i := u.val + 1) (by omega)
              hdep_lt with ⟨hM0, hL0, hS1⟩ | ⟨hMpos, hML, hMR, hS2⟩
            · simp only [hM0, hL0, Nat.zero_le, and_self, ite_true, not_ne_iff] at hns
              rw [hns, hS1]
            · have hLne : karatsubaTargetShift d (3 * (u.val + 1) - 1) ≠ 0 := by omega
              rw [hML] at hMpos hMR hS2 hns
              simp only [hLne, false_and, ite_false, hMpos, hMR, and_self, ite_true,
                not_ne_iff] at hns
              rw [hns, hS2]
          have hans_u : (s u).ans = bitVal (karatsubaTargetMN m n (u.val + 1)).1 *
              bitVal (karatsubaTargetMN m n (u.val + 1)).2 := by
            have hnb := hbot u
            simp only [ForbiddenKaratsubaBottomUp, hne1, ite_false, hint, dite_true, not_and,
              not_ne_iff] at hnb
            have heq := hnb (by omega) (by omega)
            rw [heq, hsh_u, (hmn_all u).1, (hmn_all u).2, ihL.2, ihM.2, ihR.2,
              hL_id, hM_id, hR_id]
            exact karatsubaTargetCombine_eq hm hn (by omega) hdep_lt
          exact ⟨hsh_u, hans_u⟩
    funext u
    have hdep_le : ternaryDepth (u.val + 1) ≤ d :=
      (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
    have hsa := hsh_ans d u (by omega)
    exact KaratsubaNodeState.ext (hmn_all u).1 (hmn_all u).2 hsa.1 hsa.2
  · rintro rfl
    exact karatsubaTargetState_satisfies hm hn

/-- Theorem 1 (`main.tex:581-589`, repaired):
for any `d : ℕ` and `2^d`-bit inputs `m, n`, `KaratsubaPredicate d m n` is lattice linear on the
complete ternary tree (`ternarySize d = (3^{d+1} - 1) / 2` nodes, `3^d = |n|^{\lg 3}` leaves)
under the `<`-lattice whose supremum is `karatsubaTargetState d m n` (with root answer
`bitVal m * bitVal n`). -/
theorem theorem_karatsuba_latticeLinear {d : ℕ} {m n : List Bool}
    (hm : m.length = 2 ^ d) (hn : n.length = 2 ^ d) :
    let sStar := karatsubaTargetState d m n
    let ord : Fin (ternarySize d) → LinearOrder KaratsubaNodeState :=
      fun u ↦ linearOrderMoveToTop karatsubaNodeBaseOrder (sStar u)
    (sStar (ternaryRoot d)).ans = bitVal m * bitVal n ∧
      (∀ (s : Fin (ternarySize d) → KaratsubaNodeState) u,
        @LE.le KaratsubaNodeState (ord u).toLE (s u) (sStar u)) ∧
      (∀ u s, @Forbidden (Fin (ternarySize d)) (fun _ ↦ KaratsubaNodeState)
        (fun i ↦ (ord i).toPartialOrder) u s (KaratsubaPredicate d m n) ↔ s u ≠ sStar u) ∧
      @IsLatticeLinearPred (Fin (ternarySize d)) (fun _ ↦ KaratsubaNodeState) ord
        (KaratsubaPredicate d m n) ∧
      IsLatticeLinearProblem (KaratsubaPredicate d m n) := by
  have huniq := karatsubaPredicate_iff_eq_target hm hn
  have hll := isLatticeLinearPred_of_unique_optimal (fun _ ↦ karatsubaNodeBaseOrder)
    (karatsubaTargetState d m n) huniq
  exact ⟨karatsubaTargetState_root_ans d m n, hll.1, hll.2.1, hll.2.2,
    isLatticeLinearProblem_of_unique_optimal (fun _ ↦ karatsubaNodeBaseOrder)
      (karatsubaTargetState d m n) huniq⟩

/-! ## Corollary 1: Self-Stabilization and Asynchronous Convergence (`main.tex:602-604`) -/

/-- The three atomic variable slots updated by each node in Algorithm 1:
operand pair `(m.i, n.i)`, shift `shift.i`, and answer `ans.i`. -/
inductive KaratsubaSlot
  | mn
  | shift
  | ans
deriving DecidableEq

private theorem karatsubaSlot_finite : Finite KaratsubaSlot := by
  refine Finite.of_injective (fun s : KaratsubaSlot ↦
    match s with
    | .mn => (0 : Fin 3)
    | .shift => 1
    | .ans => 2) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

local instance instFiniteKaratsubaSlot : Finite KaratsubaSlot := karatsubaSlot_finite

/-- Value type stored in each coordinate `(u, slot)` of Algorithm 1. -/
abbrev KaratsubaCoordVal (d : ℕ) : Fin (ternarySize d) × KaratsubaSlot → Type
  | (_, .mn) => List Bool × List Bool
  | (_, .shift) => ℕ
  | (_, .ans) => ℕ

/-- Converts a coordinate-indexed state into a node-indexed `KaratsubaNodeState` vector. -/
@[expose] def karatsubaToNodeState {d : ℕ}
    (s : ∀ v : Fin (ternarySize d) × KaratsubaSlot, KaratsubaCoordVal d v)
    (u : Fin (ternarySize d)) : KaratsubaNodeState :=
  ⟨(s (u, .mn)).1, (s (u, .mn)).2, s (u, .shift), s (u, .ans)⟩

/-- Converts a node-indexed `KaratsubaNodeState` vector into a coordinate-indexed state. -/
@[expose] def karatsubaOfNodeState {d : ℕ}
    (s : Fin (ternarySize d) → KaratsubaNodeState) :
    ∀ v : Fin (ternarySize d) × KaratsubaSlot, KaratsubaCoordVal d v
  | (u, .mn) => ((s u).mStr, (s u).nStr)
  | (u, .shift) => (s u).shift
  | (u, .ans) => (s u).ans

@[simp]
theorem karatsubaToNodeState_ofNodeState {d : ℕ}
    (s : Fin (ternarySize d) → KaratsubaNodeState) :
    karatsubaToNodeState (karatsubaOfNodeState s) = s := by
  funext u
  simp [karatsubaToNodeState, karatsubaOfNodeState]

/-- Acyclic DAG depth for Algorithm 1 coordinates:
top-down `(u, .mn)` has depth `ternaryDepth (u.val + 1) ≤ d`;
bottom-up `(u, .shift)` has depth `(d + 1) + 2 * height`;
bottom-up `(u, .ans)` has depth `(d + 1) + 2 * height + 1`. -/
@[expose] def karatsubaDagDepth (d : ℕ) : Fin (ternarySize d) × KaratsubaSlot → ℕ
  | (u, .mn) => ternaryDepth (u.val + 1)
  | (u, .shift) => (d + 1) + 2 * (d - ternaryDepth (u.val + 1))
  | (u, .ans) => (d + 1) + 2 * (d - ternaryDepth (u.val + 1)) + 1

/-- Next value computed by a node's self-updating rule in Algorithm 1
(`main.tex:423-453, 622-624`). -/
@[expose] def karatsubaNextVal (d : ℕ) (m n : List Bool) :
    (v : Fin (ternarySize d) × KaratsubaSlot) →
    (∀ w : Fin (ternarySize d) × KaratsubaSlot, KaratsubaCoordVal d w) →
    KaratsubaCoordVal d v
  | (u, .mn), s =>
    if u.val = 0 then (m, n)
    else
      let p := ternaryParentNode u
      karatsubaChildInputs (s (p, .mn)).1 (s (p, .mn)).2 (ternaryChildBranch u)
  | (u, .shift), s =>
    if (s (u, .mn)).1.length = 1 ∧ (s (u, .mn)).2.length = 1 then 0
    else if hu : 3 * (u.val + 1) + 1 ≤ ternarySize d then
      let shL := s (ternaryLeftChild u hu, .shift)
      let shM := s (ternaryMidChild u hu, .shift)
      let shR := s (ternaryRightChild u hu, .shift)
      if shM = 0 ∧ shL = 0 ∧ 0 ≤ shR then 1
      else shM * 2
    else 0
  | (u, .ans), s =>
    if (s (u, .mn)).1.length = 1 ∧ (s (u, .mn)).2.length = 1 then
      bitVal (s (u, .mn)).1 * bitVal (s (u, .mn)).2
    else if hu : 3 * (u.val + 1) + 1 ≤ ternarySize d then
      let k := (s (u, .mn)).1.length / 2
      let a := bitVal (bitSlice (s (u, .mn)).1 1 k)
      let b := bitVal (bitSlice (s (u, .mn)).1 (k + 1) (2 * k))
      let c := bitVal (bitSlice (s (u, .mn)).2 1 k)
      let dd := bitVal (bitSlice (s (u, .mn)).2 (k + 1) (2 * k))
      karatsubaCombine (s (u, .shift)) a b c dd
        (s (ternaryLeftChild u hu, .ans)) (s (ternaryMidChild u hu, .ans))
        (s (ternaryRightChild u hu, .ans))
    else 0

/-- Guard enabling coordinate `v` in Algorithm 1 (self-updating form, `main.tex:622-624`). -/
def karatsubaEnabled (d : ℕ) (m n : List Bool) :
    (v : Fin (ternarySize d) × KaratsubaSlot) →
    (∀ w : Fin (ternarySize d) × KaratsubaSlot, KaratsubaCoordVal d w) → Prop
  | (u, .mn), s => ForbiddenKaratsubaTopDownSelf d m n (karatsubaToNodeState s) u
  | (u, .shift), s => ForbiddenKaratsubaShift d (karatsubaToNodeState s) u
  | (u, .ans), s => ForbiddenKaratsubaBottomUp d (karatsubaToNodeState s) u

private theorem karatsuba_children_ne_self {d : ℕ} {u : Fin (ternarySize d)}
    (hu : 3 * (u.val + 1) + 1 ≤ ternarySize d) (slot : KaratsubaSlot) :
    (ternaryLeftChild u hu, slot) ≠ (u, slot) ∧
    (ternaryMidChild u hu, slot) ≠ (u, slot) ∧
    (ternaryRightChild u hu, slot) ≠ (u, slot) :=
  ⟨fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; simp [ternaryLeftChild] at this; omega,
   fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; simp [ternaryMidChild] at this; omega,
   fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; simp [ternaryRightChild] at this; omega⟩

private theorem karatsuba_child_depth_lt {d : ℕ} {u : Fin (ternarySize d)}
    (hu : 3 * (u.val + 1) + 1 ≤ ternarySize d) (slot : KaratsubaSlot) (hslot : slot ≠ .mn) :
    karatsubaDagDepth d (ternaryLeftChild u hu, slot) < karatsubaDagDepth d (u, slot) ∧
    karatsubaDagDepth d (ternaryMidChild u hu, slot) < karatsubaDagDepth d (u, slot) ∧
    karatsubaDagDepth d (ternaryRightChild u hu, slot) < karatsubaDagDepth d (u, slot) := by
  have hu1 : 1 ≤ u.val + 1 := by omega
  have hlt_d : ternaryDepth (u.val + 1) < d := (ternaryInternal_iff_depth_lt d hu1).1 hu
  have ⟨hL, hM, hR⟩ := ternaryChild_ids hu
  cases slot with
  | mn => exact (hslot rfl).elim
  | shift =>
    simp only [karatsubaDagDepth, hL, hM, hR, ternaryDepth_leftChild hu1,
      ternaryDepth_midChild hu1, ternaryDepth_rightChild hu1]
    omega
  | ans =>
    simp only [karatsubaDagDepth, hL, hM, hR, ternaryDepth_leftChild hu1,
      ternaryDepth_midChild hu1, ternaryDepth_rightChild hu1]
    omega

private theorem karatsuba_parent_mn_depth_lt {d : ℕ} {u : Fin (ternarySize d)} (hu : u.val ≠ 0) :
    karatsubaDagDepth d (ternaryParentNode u, .mn) < karatsubaDagDepth d (u, .mn) := by
  have hpid := ternaryParentNode_id hu
  have hadd : u.val + 1 + 1 = u.val + 2 := by omega
  simp only [karatsubaDagDepth, hpid]
  conv_rhs => rw [ternaryDepth_of_ge_two (by omega), hadd]
  omega

/-- The repaired parallel Karatsuba algorithm packaged as a `DagFixpointSystem`. -/
def karatsubaDagSystem {d : ℕ} {m n : List Bool}
    (hm : m.length = 2 ^ d) (hn : n.length = 2 ^ d) :
    DagFixpointSystem (Fin (ternarySize d) × KaratsubaSlot) (KaratsubaCoordVal d) where
  maxDepth := 3 * d + 2
  depth := karatsubaDagDepth d
  depth_le := fun ⟨u, slot⟩ ↦ by
    have hdep : ternaryDepth (u.val + 1) ≤ d :=
      (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
    cases slot <;> simp [karatsubaDagDepth] <;> omega
  enabled := karatsubaEnabled d m n
  nextVal := karatsubaNextVal d m n
  target := karatsubaOfNodeState (karatsubaTargetState d m n)
  enabled_depends_lt := by
    rintro ⟨u, slot⟩ s₁ s₂ heq hlt
    have hdep_u : ternaryDepth (u.val + 1) ≤ d :=
      (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
    cases slot with
    | mn =>
      simp only [karatsubaEnabled, ForbiddenKaratsubaTopDownSelf, karatsubaToNodeState]
      by_cases hu : u.val = 0
      · simp [hu, heq]
      · simp [hu, heq, hlt (ternaryParentNode u, .mn) (karatsuba_parent_mn_depth_lt hu)]
    | shift =>
      have hmn_lt : karatsubaDagDepth d (u, .mn) < karatsubaDagDepth d (u, .shift) := by
        simp only [karatsubaDagDepth]; omega
      simp only [karatsubaEnabled, ForbiddenKaratsubaShift, karatsubaToNodeState,
        hlt (u, .mn) hmn_lt, heq]
      by_cases h1 : (s₂ (u, .mn)).1.length = 1 ∧ (s₂ (u, .mn)).2.length = 1
      · simp [h1]
      · by_cases hu : 3 * (u.val + 1) + 1 ≤ ternarySize d
        · have hc := karatsuba_child_depth_lt hu .shift (by decide)
          simp only [h1, ite_false, hu, dite_true, hlt _ hc.1, hlt _ hc.2.1, hlt _ hc.2.2]
          rfl
        · simp [h1, hu]
    | ans =>
      have hmn_lt : karatsubaDagDepth d (u, .mn) < karatsubaDagDepth d (u, .ans) := by
        simp only [karatsubaDagDepth]; omega
      have hsh_lt : karatsubaDagDepth d (u, .shift) < karatsubaDagDepth d (u, .ans) := by
        simp only [karatsubaDagDepth]; omega
      simp only [karatsubaEnabled, ForbiddenKaratsubaBottomUp, karatsubaToNodeState,
        hlt (u, .mn) hmn_lt, hlt (u, .shift) hsh_lt, heq]
      by_cases h1 : (s₂ (u, .mn)).1.length = 1 ∧ (s₂ (u, .mn)).2.length = 1
      · simp [h1]
      · by_cases hu : 3 * (u.val + 1) + 1 ≤ ternarySize d
        · have hc := karatsuba_child_depth_lt hu .ans (by decide)
          simp only [h1, ite_false, hu, dite_true, hlt _ hc.1, hlt _ hc.2.1, hlt _ hc.2.2]
        · simp [h1, hu]
  nextVal_depends_lt := by
    rintro ⟨u, slot⟩ s₁ s₂ hlt
    have hdep_u : ternaryDepth (u.val + 1) ≤ d :=
      (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
    cases slot with
    | mn =>
      simp only [karatsubaNextVal]
      by_cases hu : u.val = 0
      · simp [hu]
      · simp [hu, hlt (ternaryParentNode u, .mn) (karatsuba_parent_mn_depth_lt hu)]
    | shift =>
      have hmn_lt : karatsubaDagDepth d (u, .mn) < karatsubaDagDepth d (u, .shift) := by
        simp only [karatsubaDagDepth]; omega
      simp only [karatsubaNextVal, hlt (u, .mn) hmn_lt]
      by_cases h1 : (s₂ (u, .mn)).1.length = 1 ∧ (s₂ (u, .mn)).2.length = 1
      · simp [h1]
      · by_cases hu : 3 * (u.val + 1) + 1 ≤ ternarySize d
        · have hc := karatsuba_child_depth_lt hu .shift (by decide)
          simp only [h1, ite_false, hu, dite_true, hlt _ hc.1, hlt _ hc.2.1, hlt _ hc.2.2]
        · simp [h1, hu]
    | ans =>
      have hmn_lt : karatsubaDagDepth d (u, .mn) < karatsubaDagDepth d (u, .ans) := by
        simp only [karatsubaDagDepth]; omega
      have hsh_lt : karatsubaDagDepth d (u, .shift) < karatsubaDagDepth d (u, .ans) := by
        simp only [karatsubaDagDepth]; omega
      simp only [karatsubaNextVal, hlt (u, .mn) hmn_lt, hlt (u, .shift) hsh_lt]
      by_cases h1 : (s₂ (u, .mn)).1.length = 1 ∧ (s₂ (u, .mn)).2.length = 1
      · simp [h1]
      · by_cases hu : 3 * (u.val + 1) + 1 ≤ ternarySize d
        · have hc := karatsuba_child_depth_lt hu .ans (by decide)
          simp only [h1, ite_false, hu, dite_true, hlt _ hc.1, hlt _ hc.2.1, hlt _ hc.2.2]
        · simp [h1, hu]
  not_enabled_after_update := by
    intro _ v s hen
    rcases v with ⟨u, slot⟩
    cases slot with
    | mn =>
      simp only [karatsubaEnabled, ForbiddenKaratsubaTopDownSelf, karatsubaToNodeState] at hen ⊢
      by_cases hu : u.val = 0
      · simp [hu, karatsubaNextVal]
      · set p := ternaryParentNode u
        have hne : (p, KaratsubaSlot.mn) ≠ (u, KaratsubaSlot.mn) := by
          intro h
          have hpeq : p.val = u.val := congrArg (fun x ↦ x.1.val) h
          simp only [p, ternaryParentNode] at hpeq
          omega
        simp [hu, p, Function.update_of_ne hne, karatsubaNextVal]
    | shift =>
      simp only [karatsubaEnabled, ForbiddenKaratsubaShift, karatsubaToNodeState] at hen ⊢
      have hne_mn : (u, KaratsubaSlot.mn) ≠ (u, KaratsubaSlot.shift) := by intro h; cases h
      simp only [Function.update_of_ne hne_mn, Function.update_self]
      by_cases h1 : (s (u, .mn)).1.length = 1 ∧ (s (u, .mn)).2.length = 1
      · simp [h1, karatsubaNextVal]
      · by_cases hu : 3 * (u.val + 1) + 1 ≤ ternarySize d
        · have ⟨hneL, hneM, hneR⟩ := karatsuba_children_ne_self hu .shift
          simp only [h1, ite_false, hu, dite_true, Function.update_of_ne hneL,
            Function.update_of_ne hneM, Function.update_of_ne hneR, karatsubaNextVal]
          split_ifs <;> simp
        · simp [h1, hu]
    | ans =>
      simp only [karatsubaEnabled, ForbiddenKaratsubaBottomUp, karatsubaToNodeState] at hen ⊢
      have hne_mn : (u, KaratsubaSlot.mn) ≠ (u, KaratsubaSlot.ans) := by intro h; cases h
      have hne_sh : (u, KaratsubaSlot.shift) ≠ (u, KaratsubaSlot.ans) := by intro h; cases h
      simp only [Function.update_of_ne hne_mn, Function.update_of_ne hne_sh, Function.update_self]
      by_cases h1 : (s (u, .mn)).1.length = 1 ∧ (s (u, .mn)).2.length = 1
      · simp [h1, karatsubaNextVal]
      · by_cases hu : 3 * (u.val + 1) + 1 ≤ ternarySize d
        · have ⟨hneL, hneM, hneR⟩ := karatsuba_children_ne_self hu .ans
          simp [h1, hu, Function.update_of_ne hneL, Function.update_of_ne hneM,
            Function.update_of_ne hneR, karatsubaNextVal]
        · simp [h1, hu]
  enabled_at_deps_target := by
    rintro ⟨u, slot⟩ s hdeps
    have hdep_u : ternaryDepth (u.val + 1) ≤ d :=
      (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
    have hlen_u := karatsubaTargetMN_length hm hn (i := u.val + 1) (by omega) (by omega)
    cases slot with
    | mn =>
      simp only [karatsubaEnabled, ForbiddenKaratsubaTopDownSelf, karatsubaToNodeState,
        karatsubaOfNodeState, karatsubaTargetState]
      by_cases hu : u.val = 0
      · simp only [hu, ite_true, Nat.zero_add, karatsubaTargetMN_one]
        constructor
        · rintro (h | h) heq
          · exact h (congrArg Prod.fst heq)
          · exact h (congrArg Prod.snd heq)
        · intro hne
          by_contra h
          push Not at h
          exact hne (Prod.ext h.1 h.2)
      · set p := ternaryParentNode u
        have hpid : p.val + 1 = (u.val + 2) / 3 := ternaryParentNode_id hu
        have hadd : u.val + 1 + 1 = u.val + 2 := by omega
        have hpeq := hdeps (p, .mn) (karatsuba_parent_mn_depth_lt hu)
        simp only [karatsubaOfNodeState, karatsubaTargetState] at hpeq
        have hplen := karatsubaTargetMN_length hm hn (i := p.val + 1) (by omega) (by omega)
        have hpdep_lt : ternaryDepth (p.val + 1) < d := by
          rw [ternaryDepth_of_ge_two (by omega), hadd] at hdep_u
          rw [hpid]; omega
        have hgt1 : 1 < 2 ^ (d - ternaryDepth (p.val + 1)) := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (d - ternaryDepth (p.val + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        have htgt : karatsubaChildInputs (karatsubaTargetMN m n (p.val + 1)).1
            (karatsubaTargetMN m n (p.val + 1)).2 (ternaryChildBranch u) =
            karatsubaTargetMN m n (u.val + 1) := by
          conv_rhs => rw [karatsubaTargetMN_of_ge_two m n (by omega), hadd]
          simp only [hpid, ternaryChildBranch]
        simp only [hu, ite_false, hpeq, hplen.1, hplen.2, hgt1, true_and, htgt]
    | shift =>
      have hmn_lt : karatsubaDagDepth d (u, .mn) < karatsubaDagDepth d (u, .shift) := by
        simp only [karatsubaDagDepth]; omega
      have hmneq := hdeps (u, .mn) hmn_lt
      simp only [karatsubaOfNodeState, karatsubaTargetState] at hmneq ⊢
      simp only [karatsubaEnabled, ForbiddenKaratsubaShift, karatsubaToNodeState, hmneq,
        hlen_u.1, hlen_u.2]
      by_cases hleaf : d - ternaryDepth (u.val + 1) = 0
      · simp [karatsubaTargetShift, hleaf]
      · have hlt_d : ternaryDepth (u.val + 1) < d := by omega
        have hint : 3 * (u.val + 1) + 1 ≤ ternarySize d :=
          (ternaryInternal_iff_depth_lt d (by omega)).2 hlt_d
        have hgt1 : 1 < 2 ^ (d - ternaryDepth (u.val + 1)) := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (d - ternaryDepth (u.val + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        have hne1 : ¬ (2 ^ (d - ternaryDepth (u.val + 1)) = 1 ∧
            2 ^ (d - ternaryDepth (u.val + 1)) = 1) := by omega
        have hc := karatsuba_child_depth_lt hint .shift (by decide)
        have hL := hdeps _ hc.1; have hM := hdeps _ hc.2.1; have hR := hdeps _ hc.2.2
        have ⟨hL_id, hM_id, hR_id⟩ := ternaryChild_ids hint
        simp only [karatsubaOfNodeState, karatsubaTargetState, hL_id, hM_id, hR_id] at hL hM hR
        simp only [hne1, ite_false, hint, dite_true, hL, hM, hR]
        rcases karatsubaTargetShift_internal_cases (d := d) (i := u.val + 1) (by omega) hlt_d with
          ⟨hM0, hL0, hS1⟩ | ⟨hMpos, hML, hMR, hS2⟩
        · simp [hM0, hL0, hS1]
        · have hLne : karatsubaTargetShift d (3 * (u.val + 1) - 1) ≠ 0 := by omega
          rw [hML] at hMpos hMR hS2 ⊢
          simp [hLne, hMpos, hMR, hS2]
    | ans =>
      have hmn_lt : karatsubaDagDepth d (u, .mn) < karatsubaDagDepth d (u, .ans) := by
        simp only [karatsubaDagDepth]; omega
      have hsh_lt : karatsubaDagDepth d (u, .shift) < karatsubaDagDepth d (u, .ans) := by
        simp only [karatsubaDagDepth]; omega
      have hmneq := hdeps (u, .mn) hmn_lt
      have hsheq := hdeps (u, .shift) hsh_lt
      simp only [karatsubaOfNodeState, karatsubaTargetState] at hmneq hsheq ⊢
      simp only [karatsubaEnabled, ForbiddenKaratsubaBottomUp, karatsubaToNodeState,
        hmneq, hsheq]
      by_cases hleaf : d - ternaryDepth (u.val + 1) = 0
      · simp [hlen_u.1, hlen_u.2, hleaf]
      · have hlt_d : ternaryDepth (u.val + 1) < d := by omega
        have hint : 3 * (u.val + 1) + 1 ≤ ternarySize d :=
          (ternaryInternal_iff_depth_lt d (by omega)).2 hlt_d
        have hgt1 : 1 < 2 ^ (d - ternaryDepth (u.val + 1)) := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (d - ternaryDepth (u.val + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        have hne1 : ¬ ((karatsubaTargetMN m n (u.val + 1)).1.length = 1 ∧
            (karatsubaTargetMN m n (u.val + 1)).2.length = 1) := by omega
        have hc := karatsuba_child_depth_lt hint .ans (by decide)
        have hL := hdeps _ hc.1; have hM := hdeps _ hc.2.1; have hR := hdeps _ hc.2.2
        have ⟨hL_id, hM_id, hR_id⟩ := ternaryChild_ids hint
        simp only [karatsubaOfNodeState, karatsubaTargetState, hL_id, hM_id, hR_id] at hL hM hR
        simp only [hne1, ite_false, hint, dite_true, hL, hM, hR]
        rw [karatsubaTargetCombine_eq hm hn (by omega) hlt_d]
        simp [hlen_u.1, hlen_u.2, hgt1]
  nextVal_at_deps_target := by
    rintro ⟨u, slot⟩ s hdeps
    have hdep_u : ternaryDepth (u.val + 1) ≤ d :=
      (le_ternarySize_iff_depth_le d (by omega)).1 (by omega)
    have hlen_u := karatsubaTargetMN_length hm hn (i := u.val + 1) (by omega) (by omega)
    cases slot with
    | mn =>
      simp only [karatsubaNextVal, karatsubaOfNodeState, karatsubaTargetState]
      by_cases hu : u.val = 0
      · simp [hu]
      · set p := ternaryParentNode u
        have hpid : p.val + 1 = (u.val + 2) / 3 := ternaryParentNode_id hu
        have hadd : u.val + 1 + 1 = u.val + 2 := by omega
        have hpeq := hdeps (p, .mn) (karatsuba_parent_mn_depth_lt hu)
        simp only [karatsubaOfNodeState, karatsubaTargetState] at hpeq
        simp only [hu, ite_false, hpeq]
        conv_rhs => rw [karatsubaTargetMN_of_ge_two m n (by omega), hadd]
        simp only [hpid, ternaryChildBranch]
    | shift =>
      have hmn_lt : karatsubaDagDepth d (u, .mn) < karatsubaDagDepth d (u, .shift) := by
        simp only [karatsubaDagDepth]; omega
      have hmneq := hdeps (u, .mn) hmn_lt
      simp only [karatsubaOfNodeState, karatsubaTargetState] at hmneq ⊢
      simp only [karatsubaNextVal, hmneq, hlen_u.1, hlen_u.2]
      by_cases hleaf : d - ternaryDepth (u.val + 1) = 0
      · simp [karatsubaTargetShift, hleaf]
      · have hlt_d : ternaryDepth (u.val + 1) < d := by omega
        have hint : 3 * (u.val + 1) + 1 ≤ ternarySize d :=
          (ternaryInternal_iff_depth_lt d (by omega)).2 hlt_d
        have hgt1 : 1 < 2 ^ (d - ternaryDepth (u.val + 1)) := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (d - ternaryDepth (u.val + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        have hne1 : ¬ (2 ^ (d - ternaryDepth (u.val + 1)) = 1 ∧
            2 ^ (d - ternaryDepth (u.val + 1)) = 1) := by omega
        have hc := karatsuba_child_depth_lt hint .shift (by decide)
        have hL := hdeps _ hc.1; have hM := hdeps _ hc.2.1; have hR := hdeps _ hc.2.2
        have ⟨hL_id, hM_id, hR_id⟩ := ternaryChild_ids hint
        simp only [karatsubaOfNodeState, karatsubaTargetState, hL_id, hM_id, hR_id] at hL hM hR
        simp only [hne1, ite_false, hint, dite_true, hL, hM, hR]
        rcases karatsubaTargetShift_internal_cases (d := d) (i := u.val + 1) (by omega) hlt_d with
          ⟨hM0, hL0, hS1⟩ | ⟨hMpos, hML, _, hS2⟩
        · simp [hM0, hL0, hS1]
        · have hLne : karatsubaTargetShift d (3 * (u.val + 1) - 1) ≠ 0 := by omega
          rw [hML] at hS2 ⊢
          simp [hLne, hS2]
    | ans =>
      have hmn_lt : karatsubaDagDepth d (u, .mn) < karatsubaDagDepth d (u, .ans) := by
        simp only [karatsubaDagDepth]; omega
      have hsh_lt : karatsubaDagDepth d (u, .shift) < karatsubaDagDepth d (u, .ans) := by
        simp only [karatsubaDagDepth]; omega
      have hmneq := hdeps (u, .mn) hmn_lt
      have hsheq := hdeps (u, .shift) hsh_lt
      simp only [karatsubaOfNodeState, karatsubaTargetState] at hmneq hsheq ⊢
      simp only [karatsubaNextVal, hmneq, hsheq]
      by_cases hleaf : d - ternaryDepth (u.val + 1) = 0
      · simp [hlen_u.1, hlen_u.2, hleaf]
      · have hlt_d : ternaryDepth (u.val + 1) < d := by omega
        have hint : 3 * (u.val + 1) + 1 ≤ ternarySize d :=
          (ternaryInternal_iff_depth_lt d (by omega)).2 hlt_d
        have hgt1 : 1 < 2 ^ (d - ternaryDepth (u.val + 1)) := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (d - ternaryDepth (u.val + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        have hne1 : ¬ ((karatsubaTargetMN m n (u.val + 1)).1.length = 1 ∧
            (karatsubaTargetMN m n (u.val + 1)).2.length = 1) := by omega
        have hc := karatsuba_child_depth_lt hint .ans (by decide)
        have hL := hdeps _ hc.1; have hM := hdeps _ hc.2.1; have hR := hdeps _ hc.2.2
        have ⟨hL_id, hM_id, hR_id⟩ := ternaryChild_ids hint
        simp only [karatsubaOfNodeState, karatsubaTargetState, hL_id, hM_id, hR_id] at hL hM hR
        simp only [hne1, ite_false, hint, dite_true, hL, hM, hR]
        exact karatsubaTargetCombine_eq hm hn (by omega) hlt_d

/-- Corollary 1 (self-stabilization and snap-stabilization, `main.tex:602-604, 243-245`):
repaired parallel Karatsuba is worst-case self-stabilizing and snap-stabilizing to the unique
optimal state whose root holds `bitVal m * bitVal n`. -/
theorem corollary_karatsuba_selfStabilizing {d : ℕ} {m n : List Bool}
    (hm : m.length = 2 ^ d) (hn : n.length = 2 ^ d) :
    let sys := karatsubaDagSystem hm hn
    SelfStabilizing sys.toLTS {sys.target} ∧
      IsSnapStabilizing sys.toLTS sys.toLTS.Tr {sys.target} ∧
      sys.target (ternaryRoot d, .ans) = bitVal m * bitVal n :=
  ⟨(karatsubaDagSystem hm hn).selfStabilizing_toLTS,
    (karatsubaDagSystem hm hn).isSnapStabilizing_toLTS, karatsubaTargetState_root_ans d m n⟩

/-- Corollary 1 (asynchronous convergence without synchronization, `main.tex:602-604`):
starting from any arbitrary initial state, every fair, eventually-fresh asynchronous stale-read
execution of repaired parallel Karatsuba converges permanently to the target state with root
answer `bitVal m * bitVal n`. -/
theorem corollary_karatsuba_async_converges {d : ℕ} {m n : List Bool}
    (hm : m.length = 2 ^ d) (hn : n.length = 2 ^ d)
    {ss : ℕ → ∀ v, KaratsubaCoordVal d v}
    {sched : ℕ → Fin (ternarySize d) × KaratsubaSlot}
    {snap : ℕ → ∀ v, KaratsubaCoordVal d v}
    (hexec : (karatsubaDagSystem hm hn).IsAsyncExecution ss sched snap)
    (hfair : DagFixpointSystem.IsFairSchedule sched)
    (hfresh : DagFixpointSystem.IsEventuallyFresh ss snap) :
    ∃ T, ∀ t ≥ T,
      ss t = (karatsubaDagSystem hm hn).target ∧
      ss t (ternaryRoot d, .ans) = bitVal m * bitVal n := by
  obtain ⟨T, hT⟩ := (karatsubaDagSystem hm hn).async_converges hexec hfair hfresh
  exact ⟨T, fun t ht ↦ ⟨hT t ht, by rw [hT t ht]; exact karatsubaTargetState_root_ans d m n⟩⟩

/-! ## Example 1 (Figure 1), Complexity Bounds, and Non-Vacuity (`main.tex:509-579`) -/

/-- Example 1 (`\label{example:1111times1111}`, Figure 1, `main.tex:512-579`):
verifies all 13 nodes of `karatsubaTargetState` on `0100₂ × 0100₂ = 10000₂` (`4 × 4 = 16`). -/
theorem example_100_times_100 :
    let m : List Bool := [false, true, false, false]
    let n : List Bool := [false, true, false, false]
    let s := karatsubaTargetState 2 m n
    (s ⟨0, by decide⟩).ans = 16 ∧
    (s ⟨1, by decide⟩).ans = 1 ∧ (s ⟨2, by decide⟩).ans = 0 ∧ (s ⟨3, by decide⟩).ans = 1 ∧
    (s ⟨4, by decide⟩).ans = 0 ∧ (s ⟨5, by decide⟩).ans = 1 ∧ (s ⟨6, by decide⟩).ans = 1 ∧
    (s ⟨7, by decide⟩).ans = 0 ∧ (s ⟨8, by decide⟩).ans = 0 ∧ (s ⟨9, by decide⟩).ans = 0 ∧
    (s ⟨10, by decide⟩).ans = 0 ∧ (s ⟨11, by decide⟩).ans = 1 ∧ (s ⟨12, by decide⟩).ans = 1 ∧
    (s ⟨0, by decide⟩).ans = bitVal [true, false, false, false, false] := by
  set m : List Bool := [false, true, false, false]
  set n : List Bool := [false, true, false, false]
  have h1 : karatsubaTargetMN m n 1 = (m, n) := karatsubaTargetMN_one m n
  have h2 : karatsubaTargetMN m n 2 = ([false, true], [false, true]) := by
    rw [karatsubaTargetMN_left m n (p := 1) (by decide), h1]; decide
  have h3 : karatsubaTargetMN m n 3 = ([false, false], [false, false]) := by
    rw [karatsubaTargetMN_mid m n (p := 1) (by decide), h1]; decide
  have h4 : karatsubaTargetMN m n 4 = ([false, true], [false, true]) := by
    rw [karatsubaTargetMN_right m n (p := 1) (by decide), h1]; decide
  have h5 : karatsubaTargetMN m n 5 = ([false], [false]) := by
    rw [karatsubaTargetMN_left m n (p := 2) (by decide), h2]; decide
  have h6 : karatsubaTargetMN m n 6 = ([true], [true]) := by
    rw [karatsubaTargetMN_mid m n (p := 2) (by decide), h2]; decide
  have h7 : karatsubaTargetMN m n 7 = ([true], [true]) := by
    rw [karatsubaTargetMN_right m n (p := 2) (by decide), h2]; decide
  have h8 : karatsubaTargetMN m n 8 = ([false], [false]) := by
    rw [karatsubaTargetMN_left m n (p := 3) (by decide), h3]; decide
  have h9 : karatsubaTargetMN m n 9 = ([false], [false]) := by
    rw [karatsubaTargetMN_mid m n (p := 3) (by decide), h3]; decide
  have h10 : karatsubaTargetMN m n 10 = ([false], [false]) := by
    rw [karatsubaTargetMN_right m n (p := 3) (by decide), h3]; decide
  have h11 : karatsubaTargetMN m n 11 = ([false], [false]) := by
    rw [karatsubaTargetMN_left m n (p := 4) (by decide), h4]; decide
  have h12 : karatsubaTargetMN m n 12 = ([true], [true]) := by
    rw [karatsubaTargetMN_mid m n (p := 4) (by decide), h4]; decide
  have h13 : karatsubaTargetMN m n 13 = ([true], [true]) := by
    rw [karatsubaTargetMN_right m n (p := 4) (by decide), h4]; decide
  simp [karatsubaTargetState, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, m, n,
    bitVal_nil, bitVal_cons, bitNat_false, bitNat_true]

/-- Non-degenerate joint non-vacuity witness with genuine carries (`1101₂ × 1011₂ = 13 × 11 = 143`)
verifying that repaired Algorithm 1 satisfies `KaratsubaPredicate` and computes the exact product
even when `a + b ≥ 2^k` and `c + d ≥ 2^k`. -/
theorem karatsuba_nonvacuity_witness :
    let m : List Bool := [true, true, false, true]
    let n : List Bool := [true, false, true, true]
    m.length = 2 ^ 2 ∧ n.length = 2 ^ 2 ∧
      (karatsubaTargetState 2 m n (ternaryRoot 2)).ans = 143 ∧
      bitVal m * bitVal n = 143 ∧
      KaratsubaPredicate 2 m n (karatsubaTargetState 2 m n) := by
  refine ⟨rfl, rfl, ?_, rfl, karatsubaTargetState_satisfies rfl rfl⟩
  rw [karatsubaTargetState_root_ans]
  decide

/-- Parallel time recurrence `T(0) = 1`, `T(d + 1) = T(d) + 2^{d+1}` (`main.tex:509`). -/
@[expose] def karatsubaTimeRec : ℕ → ℕ
  | 0 => 1
  | d + 1 => karatsubaTimeRec d + 2 ^ (d + 1)

/-- Total work recurrence `W(0) = 1`, `W(d + 1) = 3 * W(d) + 2^{d+1}` (`main.tex:509`). -/
@[expose] def karatsubaWorkRec : ℕ → ℕ
  | 0 => 1
  | d + 1 => 3 * karatsubaWorkRec d + 2 ^ (d + 1)

/-- Parallel time complexity `T(d) = 2 * |n| - 1 = O(|n|)` (`main.tex:509`). -/
theorem karatsubaTimeRec_eq (d : ℕ) :
    karatsubaTimeRec d = 2 * 2 ^ d - 1 ∧ karatsubaTimeRec d ≤ 2 * 2 ^ d := by
  have heq : karatsubaTimeRec d + 1 = 2 * 2 ^ d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [karatsubaTimeRec, pow_succ]
      omega
  omega

/-- Total work complexity `W(d) ≤ 3 * 3^d = O(|n|^{\lg 3})` (`main.tex:509`). -/
theorem karatsubaWorkRec_le (d : ℕ) :
    karatsubaWorkRec d + 2 * 2 ^ d = 3 * 3 ^ d ∧ karatsubaWorkRec d ≤ 3 * 3 ^ d := by
  have heq : karatsubaWorkRec d + 2 * 2 ^ d = 3 * 3 ^ d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [karatsubaWorkRec, pow_succ]
      omega
  exact ⟨heq, by omega⟩

end Papers.arxiv_2302_07207
