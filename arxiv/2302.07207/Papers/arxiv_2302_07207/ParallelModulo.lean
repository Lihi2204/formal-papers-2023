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
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Log-Modulo Algorithm, Lattice Linearity, and Asynchronous Convergence

This module formalizes Section 6 (`\label{section:parallel-modulo}`, `main.tex:791-1044`) of
*Tolerance to Asynchrony in Algorithms for Multiplication and Modulo* (`arXiv:2302.07207`):

- Complete binary tree geometry with `2 * |n| / |m| = 2^{h+1}` leaves and
  `4 * |n| / |m| - 1 = 2^{h+2} - 1` nodes (`main.tex:793-795`).
- Compiling refutations of the literal discrepancies in Section 6:
  1. `logModLiteral_wrong_ans_counterexample`: under the literal threshold
     `shift.(2i) = shift.(2i+1) ≥ |m|` (`main.tex:813, 900`), even on Example 3
     (`00011011₂ mod 11₂ = 0`), a state satisfies the literal predicate with `ans.1 = 2 ≠ 0`.
  2. `logModLiteral_not_latticeLinear`: on `01000100₂ mod 11₂`, the literal predicate is not
     lattice linear under *any* `<`-lattice (even allowing arbitrary per-node total orders),
     refuted via the meet-closure necessary condition.
  3. `logModPowActionLiteral_counterexample`: Algorithm 2's `Pow` action (`main.tex:911`)
     computes `(pow.i)² mod m` instead of `(pow.(2i))² mod m`, leaving `pow.i = 0` permanently
     stuck.
- Repaired Algorithm 2 (`\label{algorithm:log-modulo}`, with threshold `≥ |m|/2`,
  `pow.i = (pow.(2i))² mod m`, and `2^{|m|/2} mod m` at level 2):
  - Theorem 2 (`main.tex:982-990`): unique optimal state with root answer `bitVal n % m` and
    lattice linearity on `4 * |n| / |m| - 1` threads.
  - Corollary 2 (`main.tex:1005-1007`, repaired from the copy-paste of Corollary 1): worst-case
    Dijkstra self-stabilization (`Cslib.Distributed.SelfStabilization.SelfStabilizing`),
    snap-stabilization, and fair asynchronous stale-read convergence to `bitVal n % m` from any
    arbitrary initial state.
  - Example 3 (Figure 4, `main.tex:933-971`), Section 6.2 time
    complexity bounds (`main.tex:1026-1044`), and a non-degenerate joint non-vacuity witness
    (`2023 mod 11 = 10` on 16-bit `n` and 4-bit `m`).
-/

public section

namespace Papers.arxiv_2302_07207

open Cslib Cslib.Distributed.SelfStabilization

/-! ## Complete Binary Tree Geometry (`main.tex:793-795`) -/

/-- Number of leaves at level 1 (`2 * |n| / |m| = 2^{h+1} ≥ 2`). -/
@[expose] def binaryLeaves (h : ℕ) : ℕ :=
  2 ^ (h + 1)

/-- Total number of nodes in the complete binary tree (`4 * |n| / |m| - 1 = 2^{h+2} - 1`). -/
@[expose] def binarySize (h : ℕ) : ℕ :=
  2 ^ (h + 2) - 1

theorem binaryLeaves_ge_two (h : ℕ) : 2 ≤ binaryLeaves h := by
  simp only [binaryLeaves]
  calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)

theorem binarySize_eq (h : ℕ) : binarySize h = 2 * binaryLeaves h - 1 := by
  simp only [binarySize, binaryLeaves, pow_succ']

theorem binarySize_pos (h : ℕ) : 0 < binarySize h := by
  have h2 := binaryLeaves_ge_two h
  rw [binarySize_eq]; omega

/-- Power-of-2 bit-length bridge (`main.tex:120, 793-795`):
for `|n| = 2^{kn}`, `|m| = 2^{km}` with `1 ≤ km ≤ kn`, setting `h = kn - km` and `w = 2^{km - 1}`
gives `|m| = 2 * w`, `|n| = 2^{h+1} * w`, `2 * |n| / |m| = binaryLeaves h`, and
`4 * |n| / |m| - 1 = binarySize h`. -/
theorem binaryTree_powerOfTwo_params {kn km : ℕ} (hkm : 1 ≤ km) (hle : km ≤ kn) :
    let h := kn - km
    let w := 2 ^ (km - 1)
    2 * w = 2 ^ km ∧
    binaryLeaves h * w = 2 ^ kn ∧
    2 * 2 ^ kn / 2 ^ km = binaryLeaves h ∧
    4 * 2 ^ kn / 2 ^ km - 1 = binarySize h := by
  have h1 : 2 * 2 ^ (km - 1) = 2 ^ km := by
    have : km = (km - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have h2 : binaryLeaves (kn - km) * 2 ^ (km - 1) = 2 ^ kn := by
    simp only [binaryLeaves, ← pow_add]
    congr 1; omega
  have hdiv2 : 2 * 2 ^ kn / 2 ^ km = binaryLeaves (kn - km) := by
    have hmul : 2 * 2 ^ kn = binaryLeaves (kn - km) * 2 ^ km := by
      simp only [binaryLeaves]
      have : 2 * 2 ^ kn = 2 ^ (kn + 1) := by rw [pow_succ']
      rw [this, ← pow_add]
      congr 1; omega
    rw [hmul, Nat.mul_div_cancel _ (Nat.two_pow_pos km)]
  have hdiv4 : 4 * 2 ^ kn / 2 ^ km = 2 * binaryLeaves (kn - km) := by
    have hmul : 4 * 2 ^ kn = (2 * binaryLeaves (kn - km)) * 2 ^ km := by
      simp only [binaryLeaves]
      have h4 : 4 * 2 ^ kn = 2 ^ (kn + 2) := by
        calc 4 * 2 ^ kn = 2 ^ 2 * 2 ^ kn := by ring
          _ = 2 ^ (2 + kn) := (pow_add 2 2 kn).symm
          _ = 2 ^ (kn + 2) := by congr 1; omega
      have hr : 2 * 2 ^ (kn - km + 1) * 2 ^ km = 2 ^ (kn + 2) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [h4, hr]
    rw [hmul, Nat.mul_div_cancel _ (Nat.two_pow_pos km)]
  exact ⟨h1, h2, hdiv2, by rw [hdiv4, binarySize_eq]⟩

/-- Depth of 1-indexed binary-tree node `i` (`1 ↦ 0`, children `2p, 2p+1 ↦ depth p + 1`). -/
@[expose] def binaryDepth : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => binaryDepth ((n + 2) / 2) + 1
termination_by n => n
decreasing_by omega

@[simp]
theorem binaryDepth_one : binaryDepth 1 = 0 := by
  rw [binaryDepth]

theorem binaryDepth_of_ge_two {i : ℕ} (hi : 2 ≤ i) :
    binaryDepth i = binaryDepth (i / 2) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [binaryDepth]

theorem binaryDepth_left {p : ℕ} (hp : 1 ≤ p) : binaryDepth (2 * p) = binaryDepth p + 1 := by
  rw [binaryDepth_of_ge_two (by omega)]
  have hdiv : 2 * p / 2 = p := by omega
  rw [hdiv]

theorem binaryDepth_right {p : ℕ} (hp : 1 ≤ p) : binaryDepth (2 * p + 1) = binaryDepth p + 1 := by
  rw [binaryDepth_of_ge_two (by omega)]
  have hdiv : (2 * p + 1) / 2 = p := by omega
  rw [hdiv]

theorem binaryDepth_eq_iff (k : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    binaryDepth i = k ↔ 2 ^ k ≤ i ∧ i < 2 ^ (k + 1) := by
  induction k generalizing i with
  | zero =>
    constructor
    · intro hd
      by_cases h1 : i = 1
      · subst h1; decide
      · rw [binaryDepth_of_ge_two (by omega)] at hd; omega
    · rintro ⟨hlo, hhi⟩
      have h1 : i = 1 := by
        simp only [pow_zero] at hlo hhi; omega
      subst h1; exact binaryDepth_one
  | succ k ih =>
    constructor
    · intro hd
      by_cases h1 : i = 1
      · subst h1; simp [binaryDepth_one] at hd
      · rw [binaryDepth_of_ge_two (by omega)] at hd
        have hp : 1 ≤ i / 2 := by omega
        have hrec := (ih hp).1 (by omega)
        rw [pow_succ', pow_succ']
        omega
    · rintro ⟨hlo, hhi⟩
      have h2 : 2 ≤ i := by
        have : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [binaryDepth_of_ge_two h2]
      rw [pow_succ'] at hlo
      rw [pow_succ', pow_succ'] at hhi
      have hp : 1 ≤ i / 2 := by
        have := Nat.two_pow_pos k; omega
      have hrec := (ih hp).2 ⟨by omega, by omega⟩
      omega

theorem binaryDepth_le_of_lt {k i : ℕ} (hi : 1 ≤ i) (hlt : i < 2 ^ (k + 1)) :
    binaryDepth i ≤ k := by
  have hbd := (binaryDepth_eq_iff (binaryDepth i) hi).1 rfl
  by_contra hgt
  push Not at hgt
  have hpow : 2 ^ (k + 1) ≤ 2 ^ binaryDepth i := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem binaryDepth_lt_iff_lt_leaves {h i : ℕ} (hi : 1 ≤ i) (hle : i ≤ binarySize h) :
    binaryDepth i < h + 1 ↔ i < binaryLeaves h := by
  have hbd := (binaryDepth_eq_iff (binaryDepth i) hi).1 rfl
  have hlt_pow : i < 2 ^ (h + 2) := by
    rw [binarySize] at hle
    have hpos := Nat.two_pow_pos (h + 2); omega
  have hle_dep : binaryDepth i ≤ h + 1 := binaryDepth_le_of_lt hi hlt_pow
  constructor
  · intro hlt
    calc i < 2 ^ (binaryDepth i + 1) := hbd.2
      _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  · intro hlt
    by_contra hge
    have heq : binaryDepth i = h + 1 := by omega
    rw [heq] at hbd
    exact (not_lt_of_ge hbd.1) hlt

theorem binaryDepth_eq_leaf_iff {h i : ℕ} (hi : 1 ≤ i) (hle : i ≤ binarySize h) :
    binaryDepth i = h + 1 ↔ binaryLeaves h ≤ i := by
  have hlt_pow : i < 2 ^ (h + 2) := by
    rw [binarySize] at hle
    have hpos := Nat.two_pow_pos (h + 2); omega
  have hle_dep : binaryDepth i ≤ h + 1 := binaryDepth_le_of_lt hi hlt_pow
  have hlt := binaryDepth_lt_iff_lt_leaves hi hle
  omega

/-- Root node (1-indexed node `1`) of the binary tree. -/
@[expose] def binaryRoot (h : ℕ) : Fin (binarySize h) :=
  ⟨0, binarySize_pos h⟩

/-- Left child (`2i`) of an internal node `u` (`u.val + 1 < binaryLeaves h`). -/
@[expose] def binaryLeftChild {h : ℕ} (u : Fin (binarySize h))
    (hu : u.val + 1 < binaryLeaves h) : Fin (binarySize h) :=
  ⟨2 * (u.val + 1) - 1, by
    have hsz := binarySize_eq h; omega⟩

/-- Right child (`2i + 1`) of an internal node `u` (`u.val + 1 < binaryLeaves h`). -/
@[expose] def binaryRightChild {h : ℕ} (u : Fin (binarySize h))
    (hu : u.val + 1 < binaryLeaves h) : Fin (binarySize h) :=
  ⟨2 * (u.val + 1), by
    have hsz := binarySize_eq h; omega⟩

/-! ## Node Bit-Coverage Slice and Optimal Target State -/

/-- The contiguous substring of `n` covered by 1-indexed binary-tree node `i`. -/
@[expose] def logModNodeSlice (h w : ℕ) (n : List Bool) (i : ℕ) : List Bool :=
  let dep := binaryDepth i
  let ht := (h + 1) - dep
  let pos := i - 2 ^ dep
  let width := 2 ^ ht * w
  bitSlice n (pos * width + 1) ((pos + 1) * width)

theorem logModNodeSlice_root {h w : ℕ} {n : List Bool} (hn : n.length = binaryLeaves h * w) :
    logModNodeSlice h w n 1 = n := by
  simp only [logModNodeSlice, binaryDepth_one, Nat.sub_zero, pow_zero, Nat.sub_self,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul, bitSlice_first_half]
  rw [List.take_of_length_le]
  rw [hn]; rfl

theorem logModNodeSlice_leaf {h w i : ℕ} (n : List Bool)
    (hi : binaryLeaves h ≤ i) (hle : i ≤ binarySize h) :
    logModNodeSlice h w n i =
      bitSlice n ((i - binaryLeaves h) * w + 1) ((i - binaryLeaves h + 1) * w) := by
  have hdep : binaryDepth i = h + 1 := (binaryDepth_eq_leaf_iff (by
    have := binaryLeaves_ge_two h; omega) hle).2 hi
  simp only [logModNodeSlice, hdep, Nat.sub_self, pow_zero, Nat.one_mul]
  rfl

theorem logModNodeSlice_internal {h w i : ℕ} (n : List Bool) (hw : 0 < w)
    (hi1 : 1 ≤ i) (hint : i < binaryLeaves h) :
    logModNodeSlice h w n (2 * i) ++ logModNodeSlice h w n (2 * i + 1) =
      logModNodeSlice h w n i := by
  have hle : i ≤ binarySize h := by rw [binarySize_eq]; omega
  have hdep_lt : binaryDepth i < h + 1 := (binaryDepth_lt_iff_lt_leaves hi1 hle).2 hint
  have hbd := (binaryDepth_eq_iff (binaryDepth i) hi1).1 rfl
  set dep := binaryDepth i
  set ht' := (h + 1) - (dep + 1)
  set width' := 2 ^ ht' * w
  have hht : (h + 1) - dep = ht' + 1 := by omega
  have hwidth : 2 ^ ((h + 1) - dep) * w = 2 * width' := by
    rw [hht, pow_succ', Nat.mul_assoc]
  have hposL : 2 * i - 2 ^ (dep + 1) = 2 * (i - 2 ^ dep) := by
    rw [pow_succ']; omega
  have hposR : 2 * i + 1 - 2 ^ (dep + 1) = 2 * (i - 2 ^ dep) + 1 := by
    rw [pow_succ']; omega
  simp only [logModNodeSlice, binaryDepth_left hi1, binaryDepth_right hi1]
  change bitSlice n ((2 * i - 2 ^ (dep + 1)) * width' + 1)
      ((2 * i - 2 ^ (dep + 1) + 1) * width') ++
    bitSlice n ((2 * i + 1 - 2 ^ (dep + 1)) * width' + 1)
      ((2 * i + 1 - 2 ^ (dep + 1) + 1) * width') =
    bitSlice n ((i - 2 ^ dep) * (2 ^ (h + 1 - dep) * w) + 1)
      ((i - 2 ^ dep + 1) * (2 ^ (h + 1 - dep) * w))
  rw [hposL, hposR, hwidth]
  have hstart : (2 * (i - 2 ^ dep)) * width' + 1 = (i - 2 ^ dep) * (2 * width') + 1 := by
    congr 1; ring
  have hend : (2 * (i - 2 ^ dep) + 1 + 1) * width' = (i - 2 ^ dep + 1) * (2 * width') := by ring
  rw [hstart, hend]
  have hwpos : 0 < width' := Nat.mul_pos (Nat.two_pow_pos ht') hw
  have hbc : (i - 2 ^ dep) * (2 * width') + 1 ≤ (2 * (i - 2 ^ dep) + 1) * width' + 1 := by
    nlinarith
  have hcd : (2 * (i - 2 ^ dep) + 1) * width' ≤ (i - 2 ^ dep + 1) * (2 * width') := by
    nlinarith
  exact bitSlice_merge_adjacent (by omega) hbc hcd

theorem length_logModNodeSlice {h w i : ℕ} {n : List Bool}
    (hn : n.length = binaryLeaves h * w) (hi1 : 1 ≤ i) (hle : i ≤ binarySize h) :
    (logModNodeSlice h w n i).length = 2 ^ ((h + 1) - binaryDepth i) * w := by
  have hbd := (binaryDepth_eq_iff (binaryDepth i) hi1).1 rfl
  have hlt_pow : i < 2 ^ (h + 2) := by
    rw [binarySize] at hle
    have hpos := Nat.two_pow_pos (h + 2); omega
  have hdep_le : binaryDepth i ≤ h + 1 := binaryDepth_le_of_lt hi1 hlt_pow
  simp only [logModNodeSlice]
  set dep := binaryDepth i
  set ht := (h + 1) - dep
  set pos := i - 2 ^ dep
  set width := 2 ^ ht * w
  have hpos_lt : pos + 1 ≤ 2 ^ dep := by
    have : i < 2 * 2 ^ dep := by simpa [pow_succ'] using hbd.2
    omega
  have hbound : (pos + 1) * width ≤ n.length := by
    rw [hn]
    simp only [binaryLeaves, width]
    have hpow : 2 ^ dep * 2 ^ ht = 2 ^ (h + 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      (pos + 1) * (2 ^ ht * w) ≤ 2 ^ dep * (2 ^ ht * w) := Nat.mul_le_mul_right _ hpos_lt
      _ = (2 ^ dep * 2 ^ ht) * w := by ring
      _ = 2 ^ (h + 1) * w := by rw [hpow]
  rw [length_bitSlice (by omega) (by nlinarith) hbound]
  have : (pos + 1) * width + 1 - (pos * width + 1) = width := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact this

/-- Target `shift.i` at 1-indexed node `i`: `0` at leaves (`ht = 0`), `2^{ht - 1} * w` at height
`ht ≥ 1` (`main.tex:798`). -/
@[expose] def logModTargetShift (h w i : ℕ) : ℕ :=
  let ht := (h + 1) - binaryDepth i
  if ht = 0 then 0 else 2 ^ (ht - 1) * w

/-- Target `pow.i` at 1-indexed node `i`: `1` at leaves, `2^{shift.i} % m` at internal nodes
(`main.tex:820, 833-839`). -/
@[expose] def logModTargetPow (h w m i : ℕ) : ℕ :=
  let ht := (h + 1) - binaryDepth i
  if ht = 0 then 1 else 2 ^ (2 ^ (ht - 1) * w) % m

/-- Target `ans.i` at 1-indexed node `i`: raw `w`-bit chunk at leaves, `bitVal (slice) % m` at
internal nodes (`main.tex:846-861`). -/
@[expose] def logModTargetAns (h w m : ℕ) (n : List Bool) (i : ℕ) : ℕ :=
  let ht := (h + 1) - binaryDepth i
  if ht = 0 then bitVal (logModNodeSlice h w n i)
  else bitVal (logModNodeSlice h w n i) % m

/-- Local state stored at each node `i` in Algorithm 2 (`\label{algorithm:log-modulo}`,
`main.tex:795`): `shift.i`, `pow.i`, and `ans.i`. -/
@[ext]
structure LogModNodeState where
  /-- Required shift exponent `shift.i`. -/
  shift : ℕ
  /-- Power `2^{shift.i} mod m` stored as `pow.i`. -/
  pow : ℕ
  /-- Partial remainder `ans.i`. -/
  ans : ℕ
deriving DecidableEq

/-- Base total order on `LogModNodeState` via lexicographic embedding into `ℕ ×ₗ ℕ ×ₗ ℕ`. -/
@[instance_reducible]
def logModNodeBaseOrder : LinearOrder LogModNodeState :=
  let embed : LogModNodeState → ℕ ×ₗ ℕ ×ₗ ℕ :=
    fun st ↦ toLex (st.shift, toLex (st.pow, st.ans))
  LinearOrder.lift' embed fun a b h ↦ by
    cases a; cases b
    simp only [embed, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- Unique optimal global state of parallel log-modulo on `binarySize h = 4|n|/|m| - 1` nodes. -/
@[expose] def logModTargetState (h w m : ℕ) (n : List Bool)
    (u : Fin (binarySize h)) : LogModNodeState :=
  ⟨logModTargetShift h w (u.val + 1),
   logModTargetPow h w m (u.val + 1),
   logModTargetAns h w m n (u.val + 1)⟩

/-- At the root node `1`, `logModTargetState` stores `bitVal n % m`. -/
theorem logModTargetState_root_ans {h w m : ℕ} {n : List Bool}
    (hn : n.length = binaryLeaves h * w) :
    (logModTargetState h w m n (binaryRoot h)).ans = bitVal n % m := by
  simp [logModTargetState, logModTargetAns, binaryRoot, logModNodeSlice_root hn]

/-- When `m ≥ 3` has canonical bit-length `|m| = 2 * w` (`2 ^ (2 * w - 1) ≤ m`, `w ≥ 1`),
every leaf chunk is `< m` (`main.tex:846`) and `2 ^ w < m` so level-2 `pow = 2 ^ w` matches
`main.tex:836` without a reduction modulo `m`. -/
theorem logModTarget_canonical_bounds {h w m : ℕ} {n : List Bool}
    (hw : 0 < w) (hm3 : 3 ≤ m) (hmsb : 2 ^ (2 * w - 1) ≤ m)
    (hn : n.length = binaryLeaves h * w) :
    2 ^ w < m ∧
    ∀ u : Fin (binarySize h), binaryLeaves h ≤ u.val + 1 →
      (logModTargetState h w m n u).ans < m := by
  have hpow_lt : 2 ^ w < m := by
    by_cases hw1 : w = 1
    · subst hw1; omega
    · have hlt : 2 ^ w < 2 ^ (2 * w - 1) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
  refine ⟨hpow_lt, fun u hu ↦ ?_⟩
  have hdep : binaryDepth (u.val + 1) = h + 1 :=
    (binaryDepth_eq_leaf_iff (by omega) (by omega)).2 hu
  have hlen := length_logModNodeSlice hn (i := u.val + 1) (by omega) (by omega)
  simp only [logModTargetState, logModTargetAns, hdep, Nat.sub_self, ite_true]
  have hlt := bitVal_lt_two_pow (logModNodeSlice h w n (u.val + 1))
  rw [hlen, hdep, Nat.sub_self, pow_zero, Nat.one_mul] at hlt
  omega

/-! ## Literal Section 6 Disproofs (`main.tex:813, 900, 911`) -/

/-- Literal `Forbidden-Log-Modulo-Shift(i)` printed at `main.tex:809-815` (with `≥ |m| = 2 * w`
in branch 3 instead of `≥ |m| / 2 = w`). -/
def ForbiddenLogModShiftLiteral (h w : ℕ) (s : Fin (binarySize h) → LogModNodeState)
    (u : Fin (binarySize h)) : Prop :=
  if hu : u.val + 1 < binaryLeaves h then
    let shL := (s (binaryLeftChild u hu)).shift
    let shR := (s (binaryRightChild u hu)).shift
    if shL = 0 ∧ shR = 0 then
      (s u).shift ≠ w
    else if shL = shR ∧ 2 * w ≤ shL then
      (s u).shift ≠ 2 * shL
    else
      False
  else
    (s u).shift ≠ 0

/-- Literal `Forbidden-Log-Modulo-Pow(i)` printed at `main.tex:833-839`. -/
def ForbiddenLogModPowLiteral (h w m : ℕ) (s : Fin (binarySize h) → LogModNodeState)
    (u : Fin (binarySize h)) : Prop :=
  if (s u).shift = 0 then
    (s u).pow ≠ 1
  else if (s u).shift = w then
    (s u).pow ≠ 2 ^ w
  else if hu : u.val + 1 < binaryLeaves h then
    (s u).pow ≠ ((s (binaryLeftChild u hu)).pow) ^ 2 % m
  else
    False

/-- `Forbidden-Log-Modulo-Ans(i)` (`main.tex:856-861`). -/
def ForbiddenLogModAns (h w m : ℕ) (n : List Bool) (s : Fin (binarySize h) → LogModNodeState)
    (u : Fin (binarySize h)) : Prop :=
  if (s u).shift = 0 then
    (s u).ans ≠ bitVal (bitSlice n ((u.val + 1 - binaryLeaves h) * w + 1)
      ((u.val + 1 - binaryLeaves h + 1) * w))
  else if hu : u.val + 1 < binaryLeaves h then
    (s u).ans ≠ ((s (binaryLeftChild u hu)).ans * (s u).pow +
      (s (binaryRightChild u hu)).ans) % m
  else
    False

/-- Literal predicate of Theorem 2 (`main.tex:982-990`) using the printed `≥ |m|` threshold. -/
def LogModPredicateLiteral (h w m : ℕ) (n : List Bool)
    (s : Fin (binarySize h) → LogModNodeState) : Prop :=
  ∀ u, ¬ (ForbiddenLogModShiftLiteral h w s u ∨
          ForbiddenLogModPowLiteral h w m s u ∨
          ForbiddenLogModAns h w m n s u)

/-- Counterexample state for Example 3 (`00011011₂ = 27`, `m = 3`) satisfying
`LogModPredicateLiteral` with incorrect root answer `ans.1 = 2 ≠ 0 = 27 % 3`. -/
private def ex3BadLiteralState : Fin (binarySize 2) → LogModNodeState
  | ⟨0, _⟩ => ⟨2, 1, 2⟩
  | ⟨1, _⟩ => ⟨1, 2, 1⟩
  | ⟨2, _⟩ => ⟨1, 2, 1⟩
  | ⟨3, _⟩ => ⟨1, 2, 0⟩
  | ⟨4, _⟩ => ⟨1, 2, 1⟩
  | ⟨5, _⟩ => ⟨1, 2, 2⟩
  | ⟨6, _⟩ => ⟨1, 2, 0⟩
  | ⟨7, _⟩ => ⟨0, 1, 0⟩
  | ⟨8, _⟩ => ⟨0, 1, 0⟩
  | ⟨9, _⟩ => ⟨0, 1, 0⟩
  | ⟨10, _⟩ => ⟨0, 1, 1⟩
  | ⟨11, _⟩ => ⟨0, 1, 1⟩
  | ⟨12, _⟩ => ⟨0, 1, 0⟩
  | ⟨13, _⟩ => ⟨0, 1, 1⟩
  | ⟨14, _⟩ => ⟨0, 1, 1⟩

/-- Disproof 1 (`main.tex:813, 900`): under the literal threshold `≥ |m|`, even on Example 3
(`n = 00011011₂ = 27`, `m = 11₂ = 3`, `|n| = 8 = 2³`, `|m| = 2 = 2¹`), `ex3BadLiteralState`
satisfies `LogModPredicateLiteral` yet stores `ans.1 = 2 ≠ 0 = 27 % 3`. -/
theorem logModLiteral_wrong_ans_counterexample :
    let n : List Bool := [false, false, false, true, true, false, true, true]
    n.length = 2 ^ 3 ∧
      ∃ s : Fin (binarySize 2) → LogModNodeState,
        LogModPredicateLiteral 2 1 3 n s ∧
        (s (binaryRoot 2)).ans = 2 ∧
        bitVal n % 3 = 0 ∧
        (s (binaryRoot 2)).ans ≠ bitVal n % 3 := by
  refine ⟨rfl, ex3BadLiteralState, ?_, rfl, rfl, by decide⟩
  set n : List Bool := [false, false, false, true, true, false, true, true]
  have hbits :
      bitVal (bitSlice n 1 1) = 0 ∧ bitVal (bitSlice n 2 2) = 0 ∧
      bitVal (bitSlice n 3 3) = 0 ∧ bitVal (bitSlice n 4 4) = 1 ∧
      bitVal (bitSlice n 5 5) = 1 ∧ bitVal (bitSlice n 6 6) = 0 ∧
      bitVal (bitSlice n 7 7) = 1 ∧ bitVal (bitSlice n 8 8) = 1 := by decide
  intro u
  fin_cases u <;>
    simp [ex3BadLiteralState, ForbiddenLogModShiftLiteral, ForbiddenLogModPowLiteral,
      ForbiddenLogModAns, binaryLeaves, binaryLeftChild, binaryRightChild, n, hbits]

/-- Helper building the 4 states used to refute lattice linearity of `LogModPredicateLiteral`
on `n = 01000100₂ = 68, m = 3` (`|n| = 8, |m| = 2`). -/
private def litFourState (st1 st2 st3 : LogModNodeState) : Fin (binarySize 2) → LogModNodeState
  | ⟨0, _⟩ => st1
  | ⟨1, _⟩ => st2
  | ⟨2, _⟩ => st3
  | ⟨3, _⟩ => ⟨1, 2, 1⟩
  | ⟨4, _⟩ => ⟨1, 2, 0⟩
  | ⟨5, _⟩ => ⟨1, 2, 1⟩
  | ⟨6, _⟩ => ⟨1, 2, 0⟩
  | ⟨7, _⟩ => ⟨0, 1, 0⟩
  | ⟨8, _⟩ => ⟨0, 1, 1⟩
  | ⟨9, _⟩ => ⟨0, 1, 0⟩
  | ⟨10, _⟩ => ⟨0, 1, 0⟩
  | ⟨11, _⟩ => ⟨0, 1, 0⟩
  | ⟨12, _⟩ => ⟨0, 1, 1⟩
  | ⟨13, _⟩ => ⟨0, 1, 0⟩
  | ⟨14, _⟩ => ⟨0, 1, 0⟩

/-- Disproof 2 (`main.tex:813, 982-990`): with the literal threshold `≥ |m|`, the predicate of
Theorem 2 is **not** lattice linear under *any* `<`-lattice (even allowing distinct total orders
per node) on `n = 01000100₂ = 68, m = 11₂ = 3` (`|n| = 8 = 2³`, `|m| = 2 = 2¹`). -/
theorem logModLiteral_not_latticeLinear :
    let n : List Bool := [false, true, false, false, false, true, false, false]
    n.length = 2 ^ 3 ∧ ¬ IsLatticeLinearProblem (LogModPredicateLiteral 2 1 3 n) := by
  refine ⟨rfl, ?_⟩
  rw [isLatticeLinearProblem_iff]
  rintro ⟨ord, hll⟩
  let _ : ∀ i : Fin (binarySize 2), LinearOrder LogModNodeState := ord
  set n : List Bool := [false, true, false, false, false, true, false, false]
  set a : LogModNodeState := ⟨1, 2, 2⟩
  set b : LogModNodeState := ⟨2, 1, 1⟩
  set z₁ : LogModNodeState := ⟨4, 1, 0⟩
  set x₁ : LogModNodeState := ⟨2, 1, 1⟩
  set y₁ : LogModNodeState := ⟨4, 1, 2⟩
  set s₁ := litFourState z₁ a b
  set s₂ := litFourState z₁ b a
  set s₃ := litFourState x₁ a a
  set s₄ := litFourState y₁ b b
  have hbits :
      bitVal (bitSlice n 1 1) = 0 ∧ bitVal (bitSlice n 2 2) = 1 ∧
      bitVal (bitSlice n 3 3) = 0 ∧ bitVal (bitSlice n 4 4) = 0 ∧
      bitVal (bitSlice n 5 5) = 0 ∧ bitVal (bitSlice n 6 6) = 1 ∧
      bitVal (bitSlice n 7 7) = 0 ∧ bitVal (bitSlice n 8 8) = 0 := by decide
  have hs₁ : LogModPredicateLiteral 2 1 3 n s₁ := by
    intro u; fin_cases u <;>
      simp [s₁, litFourState, z₁, a, b, n, ForbiddenLogModShiftLiteral,
        ForbiddenLogModPowLiteral, ForbiddenLogModAns, binaryLeaves, binaryLeftChild,
        binaryRightChild, hbits]
  have hs₂ : LogModPredicateLiteral 2 1 3 n s₂ := by
    intro u; fin_cases u <;>
      simp [s₂, litFourState, z₁, a, b, n, ForbiddenLogModShiftLiteral,
        ForbiddenLogModPowLiteral, ForbiddenLogModAns, binaryLeaves, binaryLeftChild,
        binaryRightChild, hbits]
  have hs₃ : LogModPredicateLiteral 2 1 3 n s₃ := by
    intro u; fin_cases u <;>
      simp [s₃, litFourState, x₁, a, n, ForbiddenLogModShiftLiteral,
        ForbiddenLogModPowLiteral, ForbiddenLogModAns, binaryLeaves, binaryLeftChild,
        binaryRightChild, hbits]
  have hs₄ : LogModPredicateLiteral 2 1 3 n s₄ := by
    intro u; fin_cases u <;>
      simp [s₄, litFourState, y₁, b, n, ForbiddenLogModShiftLiteral,
        ForbiddenLogModPowLiteral, ForbiddenLogModAns, binaryLeaves, binaryLeftChild,
        binaryRightChild, hbits]
  have h12 := @meet_closed_of_isLatticeLinearPred _ (fun _ ↦ LogModNodeState) ord _ hll s₁ s₂
    hs₁ hs₂
  have h34 := @meet_closed_of_isLatticeLinearPred _ (fun _ ↦ LogModNodeState) ord _ hll s₃ s₄
    hs₃ hs₄
  have hroot12 : ¬ ForbiddenLogModAns 2 1 3 n (s₁ ⊓ s₂) ⟨0, by decide⟩ :=
    fun h ↦ h12 ⟨0, by decide⟩ (Or.inr (Or.inr h))
  have hroot34 : ¬ ForbiddenLogModAns 2 1 3 n (s₃ ⊓ s₄) ⟨0, by decide⟩ :=
    fun h ↦ h34 ⟨0, by decide⟩ (Or.inr (Or.inr h))
  have hL_eq : binaryLeftChild (h := 2) ⟨0, by decide⟩ (by decide) = ⟨1, by decide⟩ := rfl
  have hR_eq : binaryRightChild (h := 2) ⟨0, by decide⟩ (by decide) = ⟨2, by decide⟩ := rfl
  have h12_0 : (s₁ ⊓ s₂) ⟨0, by decide⟩ = z₁ :=
    @min_self LogModNodeState (ord ⟨0, by decide⟩) z₁
  rcases (ord ⟨1, by decide⟩).le_total a b with hab2 | hba2 <;>
  rcases (ord ⟨2, by decide⟩).le_total a b with hab3 | hba3
  · have h12_1 : (s₁ ⊓ s₂) ⟨1, by decide⟩ = a :=
      @min_eq_left LogModNodeState (ord ⟨1, by decide⟩) a b hab2
    have h12_2 : (s₁ ⊓ s₂) ⟨2, by decide⟩ = a :=
      @min_eq_right LogModNodeState (ord ⟨2, by decide⟩) b a hab3
    simp [ForbiddenLogModAns, binaryLeaves, hL_eq, hR_eq, h12_0, h12_1, h12_2, z₁, a] at hroot12
  · have h34_1 : (s₃ ⊓ s₄) ⟨1, by decide⟩ = a :=
      @min_eq_left LogModNodeState (ord ⟨1, by decide⟩) a b hab2
    have h34_2 : (s₃ ⊓ s₄) ⟨2, by decide⟩ = b :=
      @min_eq_right LogModNodeState (ord ⟨2, by decide⟩) a b hba3
    rcases (ord ⟨0, by decide⟩).le_total x₁ y₁ with hxy | hyx
    · have h34_0 : (s₃ ⊓ s₄) ⟨0, by decide⟩ = x₁ :=
        @min_eq_left LogModNodeState (ord ⟨0, by decide⟩) x₁ y₁ hxy
      simp [ForbiddenLogModAns, binaryLeaves, hL_eq, hR_eq, h34_0, h34_1, h34_2, x₁, a, b]
        at hroot34
    · have h34_0 : (s₃ ⊓ s₄) ⟨0, by decide⟩ = y₁ :=
        @min_eq_right LogModNodeState (ord ⟨0, by decide⟩) x₁ y₁ hyx
      simp [ForbiddenLogModAns, binaryLeaves, hL_eq, hR_eq, h34_0, h34_1, h34_2, y₁, a, b]
        at hroot34
  · have h34_1 : (s₃ ⊓ s₄) ⟨1, by decide⟩ = b :=
      @min_eq_right LogModNodeState (ord ⟨1, by decide⟩) a b hba2
    have h34_2 : (s₃ ⊓ s₄) ⟨2, by decide⟩ = a :=
      @min_eq_left LogModNodeState (ord ⟨2, by decide⟩) a b hab3
    rcases (ord ⟨0, by decide⟩).le_total x₁ y₁ with hxy | hyx
    · have h34_0 : (s₃ ⊓ s₄) ⟨0, by decide⟩ = x₁ :=
        @min_eq_left LogModNodeState (ord ⟨0, by decide⟩) x₁ y₁ hxy
      simp [ForbiddenLogModAns, binaryLeaves, hL_eq, hR_eq, h34_0, h34_1, h34_2, x₁, a, b]
        at hroot34
    · have h34_0 : (s₃ ⊓ s₄) ⟨0, by decide⟩ = y₁ :=
        @min_eq_right LogModNodeState (ord ⟨0, by decide⟩) x₁ y₁ hyx
      simp [ForbiddenLogModAns, binaryLeaves, hL_eq, hR_eq, h34_0, h34_1, h34_2, y₁, a, b]
        at hroot34
  · have h12_1 : (s₁ ⊓ s₂) ⟨1, by decide⟩ = b :=
      @min_eq_right LogModNodeState (ord ⟨1, by decide⟩) a b hba2
    have h12_2 : (s₁ ⊓ s₂) ⟨2, by decide⟩ = b :=
      @min_eq_left LogModNodeState (ord ⟨2, by decide⟩) b a hba3
    simp [ForbiddenLogModAns, binaryLeaves, hL_eq, hR_eq, h12_0, h12_1, h12_2, z₁, b] at hroot12

/-- Disproof 3 (`main.tex:911`): in Algorithm 2's `Pow` action, squaring `pow.i` instead of
`pow.(2i)` leaves `pow.i = 0` permanently stuck at `0 ≠ 1 = 2² mod 3`. -/
theorem logModPowActionLiteral_counterexample :
    (0 * 0) % 3 = 0 ∧ (2 * 2) % 3 = 1 ∧ (0 * 0) % 3 ≠ (2 * 2) % 3 := by
  decide

/-! ## Repaired Algorithm 2, Theorem 2, and Corollary 2 (`main.tex:791-1007`) -/

/-- Repaired `Forbidden-Log-Modulo-Shift(i)` (`main.tex:809-815` with threshold `≥ |m|/2 = w`
instead of `≥ |m|`). -/
def ForbiddenLogModShift (h w : ℕ) (s : Fin (binarySize h) → LogModNodeState)
    (u : Fin (binarySize h)) : Prop :=
  if hu : u.val + 1 < binaryLeaves h then
    let shL := (s (binaryLeftChild u hu)).shift
    let shR := (s (binaryRightChild u hu)).shift
    if shL = 0 ∧ shR = 0 then
      (s u).shift ≠ w
    else if shL = shR ∧ w ≤ shL then
      (s u).shift ≠ 2 * shL
    else
      False
  else
    (s u).shift ≠ 0

/-- Repaired `Forbidden-Log-Modulo-Pow(i)` (`main.tex:833-839`, reducing `2 ^ w % m` at
`shift = w` so `pow.i < m` holds even for `m = 2`, while agreeing identically with `2 ^ w`
whenever `2 ^ w < m`). -/
def ForbiddenLogModPow (h w m : ℕ) (s : Fin (binarySize h) → LogModNodeState)
    (u : Fin (binarySize h)) : Prop :=
  if (s u).shift = 0 then
    (s u).pow ≠ 1
  else if (s u).shift = w then
    (s u).pow ≠ 2 ^ w % m
  else if hu : u.val + 1 < binaryLeaves h then
    (s u).pow ≠ ((s (binaryLeftChild u hu)).pow) ^ 2 % m
  else
    False

/-- Repaired global predicate of Theorem 2 (`main.tex:982-990`):
`∀ u, ¬ (Shift u ∨ Pow u ∨ Ans u)`. -/
def LogModPredicate (h w m : ℕ) (n : List Bool)
    (s : Fin (binarySize h) → LogModNodeState) : Prop :=
  ∀ u, ¬ (ForbiddenLogModShift h w s u ∨
          ForbiddenLogModPow h w m s u ∨
          ForbiddenLogModAns h w m n s u)

private theorem logModTargetShift_children {h w i : ℕ} (hi : 1 ≤ i) :
    logModTargetShift h w (2 * i) = logModTargetShift h w (2 * i + 1) := by
  simp [logModTargetShift, binaryDepth_left hi, binaryDepth_right hi]

private theorem logModTargetShift_internal_cases {h w i : ℕ}
    (hi : 1 ≤ i) (hint : i < binaryLeaves h) :
    (logModTargetShift h w (2 * i) = 0 ∧
      logModTargetShift h w (2 * i + 1) = 0 ∧
      logModTargetShift h w i = w) ∨
    (w ≤ logModTargetShift h w (2 * i) ∧
      logModTargetShift h w (2 * i) = logModTargetShift h w (2 * i + 1) ∧
      logModTargetShift h w i = 2 * logModTargetShift h w (2 * i)) := by
  have hle : i ≤ binarySize h := by rw [binarySize_eq]; omega
  have hdep_lt : binaryDepth i < h + 1 := (binaryDepth_lt_iff_lt_leaves hi hle).2 hint
  have hcheq := logModTargetShift_children (h := h) (w := w) hi
  by_cases hh1 : (h + 1) - binaryDepth i = 1
  · left
    have hsub0 : (h + 1) - (binaryDepth i + 1) = 0 := by omega
    have hch0 : logModTargetShift h w (2 * i) = 0 := by
      simp [logModTargetShift, binaryDepth_left hi, hsub0]
    have hself : logModTargetShift h w i = w := by
      simp [logModTargetShift, hh1]
    exact ⟨hch0, hcheq.symm.trans hch0, hself⟩
  · right
    have hnz1 : (h + 1) - binaryDepth i ≠ 0 := by omega
    have hnz2 : h - binaryDepth i ≠ 0 := by omega
    have hch_eq : logModTargetShift h w (2 * i) = 2 ^ (h - binaryDepth i - 1) * w := by
      simp [logModTargetShift, binaryDepth_left hi, hnz2]
    have hge_w : w ≤ logModTargetShift h w (2 * i) := by
      rw [hch_eq]
      have h1 : 1 ≤ 2 ^ (h - binaryDepth i - 1) := Nat.one_le_two_pow
      nlinarith
    have hself : logModTargetShift h w i = 2 * logModTargetShift h w (2 * i) := by
      rw [hch_eq]
      simp only [logModTargetShift, hnz1, ite_false]
      have hexp : (h + 1) - binaryDepth i - 1 = (h - binaryDepth i - 1) + 1 := by omega
      rw [hexp, pow_succ', Nat.mul_assoc]
    exact ⟨hge_w, hcheq, hself⟩

private theorem logModTargetPow_internal_eq {h w m i : ℕ} (hw : 0 < w)
    (hi : 1 ≤ i) (hint : i < binaryLeaves h) :
    logModTargetShift h w i ≠ 0 ∧
    (logModTargetShift h w i = w → logModTargetPow h w m i = 2 ^ w % m) ∧
    (logModTargetShift h w i ≠ w →
      logModTargetPow h w m i = (logModTargetPow h w m (2 * i)) ^ 2 % m) := by
  have hle : i ≤ binarySize h := by rw [binarySize_eq]; omega
  have hdep_lt : binaryDepth i < h + 1 := (binaryDepth_lt_iff_lt_leaves hi hle).2 hint
  have hnz1 : (h + 1) - binaryDepth i ≠ 0 := by omega
  have hsh_eq : logModTargetShift h w i = 2 ^ ((h + 1) - binaryDepth i - 1) * w := by
    simp [logModTargetShift, hnz1]
  have hsh_nz : logModTargetShift h w i ≠ 0 := by
    rw [hsh_eq]
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos _) hw)
  refine ⟨hsh_nz, ?_, ?_⟩
  · intro heq
    have hpow1 : 2 ^ ((h + 1) - binaryDepth i - 1) = 1 := by
      rw [hsh_eq] at heq
      nlinarith
    simp [logModTargetPow, hnz1, hpow1]
  · intro hne
    have hgt1 : 1 < (h + 1) - binaryDepth i := by
      by_contra hle1
      have hh1 : (h + 1) - binaryDepth i = 1 := by omega
      apply hne
      simp [hsh_eq, hh1]
    have hnz2 : h - binaryDepth i ≠ 0 := by omega
    have hch : logModTargetPow h w m (2 * i) =
        2 ^ (2 ^ (h - binaryDepth i - 1) * w) % m := by
      simp [logModTargetPow, binaryDepth_left hi, hnz2]
    rw [hch]
    simp only [logModTargetPow, hnz1, ite_false]
    have hexp : 2 ^ ((h + 1) - binaryDepth i - 1) * w =
        (2 ^ (h - binaryDepth i - 1) * w) * 2 := by
      have hsub : (h + 1) - binaryDepth i - 1 = (h - binaryDepth i - 1) + 1 := by omega
      rw [hsub, pow_succ, Nat.mul_right_comm]
    rw [hexp, pow_mul, Nat.pow_mod]

private theorem logModTargetAns_internal_eq {h w m i : ℕ} {n : List Bool}
    (hw : 0 < w) (hn : n.length = binaryLeaves h * w)
    (hi : 1 ≤ i) (hint : i < binaryLeaves h) :
    (logModTargetAns h w m n (2 * i) * logModTargetPow h w m i +
      logModTargetAns h w m n (2 * i + 1)) % m =
    logModTargetAns h w m n i := by
  have hle : i ≤ binarySize h := by rw [binarySize_eq]; omega
  have hdep_lt : binaryDepth i < h + 1 := (binaryDepth_lt_iff_lt_leaves hi hle).2 hint
  have hnz1 : (h + 1) - binaryDepth i ≠ 0 := by omega
  have hmerge := logModNodeSlice_internal (h := h) (w := w) n hw hi hint
  have hlenR : (logModNodeSlice h w n (2 * i + 1)).length =
      2 ^ ((h + 1) - binaryDepth i - 1) * w := by
    have hleR : 2 * i + 1 ≤ binarySize h := by rw [binarySize_eq]; omega
    rw [length_logModNodeSlice hn (by omega) hleR, binaryDepth_right hi]
    have hexp : h + 1 - (binaryDepth i + 1) = h + 1 - binaryDepth i - 1 := by omega
    rw [hexp]
  have hval : bitVal (logModNodeSlice h w n i) =
      bitVal (logModNodeSlice h w n (2 * i)) * 2 ^ (2 ^ ((h + 1) - binaryDepth i - 1) * w) +
        bitVal (logModNodeSlice h w n (2 * i + 1)) := by
    rw [← hmerge, bitVal_append, hlenR]
  have hpow : logModTargetPow h w m i = 2 ^ (2 ^ ((h + 1) - binaryDepth i - 1) * w) % m := by
    simp [logModTargetPow, hnz1]
  have hans_self : logModTargetAns h w m n i = bitVal (logModNodeSlice h w n i) % m := by
    simp [logModTargetAns, hnz1]
  have hmodL : logModTargetAns h w m n (2 * i) % m =
      bitVal (logModNodeSlice h w n (2 * i)) % m := by
    simp only [logModTargetAns]
    split_ifs <;> simp
  have hmodR : logModTargetAns h w m n (2 * i + 1) % m =
      bitVal (logModNodeSlice h w n (2 * i + 1)) % m := by
    simp only [logModTargetAns]
    split_ifs <;> simp
  rw [hans_self, hval, hpow]
  rw [Nat.add_mod, Nat.mul_mod, hmodL, Nat.mod_mod, hmodR]
  rw [← Nat.mul_mod, ← Nat.add_mod]

private theorem logModTargetState_satisfies {h w m : ℕ} {n : List Bool}
    (hw : 0 < w) (hn : n.length = binaryLeaves h * w) :
    LogModPredicate h w m n (logModTargetState h w m n) := by
  intro u
  push Not
  by_cases hint : u.val + 1 < binaryLeaves h
  · have hL : (binaryLeftChild u hint).val + 1 = 2 * (u.val + 1) := by
      simp [binaryLeftChild]; omega
    have hR : (binaryRightChild u hint).val + 1 = 2 * (u.val + 1) + 1 := by
      simp [binaryRightChild]
    have hpow_info := logModTargetPow_internal_eq (h := h) (w := w) (m := m) hw (by omega) hint
    refine ⟨?_, ?_, ?_⟩
    · simp only [ForbiddenLogModShift, hint, dite_true, logModTargetState, hL, hR]
      rcases logModTargetShift_internal_cases (h := h) (w := w) (by omega) hint with
        ⟨hL0, hR0, hSw⟩ | ⟨hLw, hLR, hS2⟩
      · simp [hL0, hR0, hSw]
      · have hRne : logModTargetShift h w (2 * (u.val + 1) + 1) ≠ 0 := by omega
        rw [hLR] at hLw hS2 ⊢
        simp [hRne, hLw, hS2]
    · simp only [ForbiddenLogModPow, logModTargetState, hpow_info.1, ite_false]
      by_cases hsw : logModTargetShift h w (u.val + 1) = w
      · simp [hsw, hpow_info.2.1 hsw]
      · simp [hsw, hint, hL, hpow_info.2.2 hsw]
    · simp only [ForbiddenLogModAns, logModTargetState, hpow_info.1, ite_false, hint, dite_true,
        hL, hR, not_ne_iff]
      exact (logModTargetAns_internal_eq hw hn (by omega) hint).symm
  · have hge : binaryLeaves h ≤ u.val + 1 := by omega
    have hdep : binaryDepth (u.val + 1) = h + 1 :=
      (binaryDepth_eq_leaf_iff (by omega) (by omega)).2 hge
    have hsh0 : logModTargetShift h w (u.val + 1) = 0 := by
      simp [logModTargetShift, hdep]
    refine ⟨?_, ?_, ?_⟩
    · simp [ForbiddenLogModShift, hint, logModTargetState, hsh0]
    · simp [ForbiddenLogModPow, logModTargetState, hsh0, logModTargetPow, hdep]
    · simp only [ForbiddenLogModAns, logModTargetState, hsh0, ite_true, logModTargetAns, hdep,
        Nat.sub_self, not_ne_iff]
      rw [logModNodeSlice_leaf n hge (by omega)]

/-- Theorem 2 uniqueness (`main.tex:982-990`, repaired):
a global state satisfies `LogModPredicate h w m n` iff it equals `logModTargetState h w m n`. -/
theorem logModPredicate_iff_eq_target {h w m : ℕ} {n : List Bool}
    (hw : 0 < w) (hn : n.length = binaryLeaves h * w)
    (s : Fin (binarySize h) → LogModNodeState) :
    LogModPredicate h w m n s ↔ s = logModTargetState h w m n := by
  constructor
  · intro hpred
    have hshift : ∀ u, ¬ ForbiddenLogModShift h w s u := fun u h ↦ hpred u (Or.inl h)
    have hpow : ∀ u, ¬ ForbiddenLogModPow h w m s u := fun u h ↦ hpred u (Or.inr (Or.inl h))
    have hans : ∀ u, ¬ ForbiddenLogModAns h w m n s u := fun u h ↦ hpred u (Or.inr (Or.inr h))
    have hbot : ∀ k, ∀ u : Fin (binarySize h), (h + 1) - binaryDepth (u.val + 1) ≤ k →
        s u = logModTargetState h w m n u := by
      intro k
      induction k with
      | zero =>
        intro u hu
        have hht0 : (h + 1) - binaryDepth (u.val + 1) = 0 := Nat.le_zero.1 hu
        have hlt_pow : u.val + 1 < 2 ^ (h + 2) := by
          have hlt : u.val < 2 ^ (h + 2) - 1 := u.isLt
          have hpos := Nat.two_pow_pos (h + 2); omega
        have hdep_le : binaryDepth (u.val + 1) ≤ h + 1 := binaryDepth_le_of_lt (by omega) hlt_pow
        have hdep : binaryDepth (u.val + 1) = h + 1 := by omega
        have hge : binaryLeaves h ≤ u.val + 1 :=
          (binaryDepth_eq_leaf_iff (by omega) (by omega)).1 hdep
        have hnot_int : ¬ (u.val + 1 < binaryLeaves h) := by omega
        have hns := hshift u
        simp only [ForbiddenLogModShift, hnot_int, dite_false, not_ne_iff] at hns
        have hnp := hpow u
        simp only [ForbiddenLogModPow, hns, ite_true, not_ne_iff] at hnp
        have hna := hans u
        simp only [ForbiddenLogModAns, hns, ite_true, not_ne_iff] at hna
        exact LogModNodeState.ext
          (by simp [logModTargetState, logModTargetShift, hdep, hns])
          (by simp [logModTargetState, logModTargetPow, hdep, hnp])
          (by
            simp only [logModTargetState, logModTargetAns, hdep, Nat.sub_self, ite_true]
            rw [logModNodeSlice_leaf n hge (by omega)]
            exact hna)
      | succ k ih =>
        intro u hu
        by_cases hle : (h + 1) - binaryDepth (u.val + 1) ≤ k
        · exact ih u hle
        · have hht : (h + 1) - binaryDepth (u.val + 1) = k + 1 := by omega
          have hdep_lt : binaryDepth (u.val + 1) < h + 1 := by omega
          have hint : u.val + 1 < binaryLeaves h :=
            (binaryDepth_lt_iff_lt_leaves (by omega) (by omega)).1 hdep_lt
          have hL_id : (binaryLeftChild u hint).val + 1 = 2 * (u.val + 1) := by
            simp [binaryLeftChild]; omega
          have hR_id : (binaryRightChild u hint).val + 1 = 2 * (u.val + 1) + 1 := by
            simp [binaryRightChild]
          have ihL := ih (binaryLeftChild u hint) (by
            rw [hL_id, binaryDepth_left (by omega)]; omega)
          have ihR := ih (binaryRightChild u hint) (by
            rw [hR_id, binaryDepth_right (by omega)]; omega)
          have hsh_u : (s u).shift = logModTargetShift h w (u.val + 1) := by
            have hns := hshift u
            simp only [ForbiddenLogModShift, hint, dite_true, ihL, ihR, logModTargetState,
              hL_id, hR_id] at hns
            rcases logModTargetShift_internal_cases (h := h) (w := w) (by omega) hint with
              ⟨hL0, hR0, hSw⟩ | ⟨hLw, hLR, hS2⟩
            · simp only [hL0, hR0, and_self, ite_true, not_ne_iff] at hns
              rw [hns, hSw]
            · have hRne : logModTargetShift h w (2 * (u.val + 1) + 1) ≠ 0 := by omega
              rw [hLR] at hLw hS2 hns
              simp only [hRne, ite_false, hLw, and_self, ite_true, not_ne_iff] at hns
              rw [hns, hS2]
          have hpow_info := logModTargetPow_internal_eq (h := h) (w := w) (m := m) hw
            (by omega) hint
          have hpow_u : (s u).pow = logModTargetPow h w m (u.val + 1) := by
            have hnp := hpow u
            simp only [ForbiddenLogModPow, hsh_u, hpow_info.1, ite_false] at hnp
            by_cases hsw : logModTargetShift h w (u.val + 1) = w
            · simp only [hsw, ite_true, not_ne_iff] at hnp
              rw [hnp, hpow_info.2.1 hsw]
            · simp only [hsw, ite_false, hint, dite_true, ihL, logModTargetState, hL_id,
                not_ne_iff] at hnp
              rw [hnp, hpow_info.2.2 hsw]
          have hans_u : (s u).ans = logModTargetAns h w m n (u.val + 1) := by
            have hna := hans u
            simp only [ForbiddenLogModAns, hsh_u, hpow_info.1, ite_false, hint, dite_true,
              ihL, ihR, hpow_u, logModTargetState, hL_id, hR_id, not_ne_iff] at hna
            rw [hna]
            exact logModTargetAns_internal_eq hw hn (by omega) hint
          exact LogModNodeState.ext hsh_u hpow_u hans_u
    funext u
    exact hbot (h + 1) u (by omega)
  · rintro rfl
    exact logModTargetState_satisfies hw hn

/-- Theorem 2 (`main.tex:982-990`, repaired):
for any `h, w, m` (`w > 0`) and bitstring `n` of length `2^{h+1} * w`, `LogModPredicate h w m n`
is lattice linear on `binarySize h = 4|n|/|m| - 1` threads under the `<`-lattice whose supremum
is `logModTargetState h w m n` (with root answer `bitVal n % m`). -/
theorem theorem_logMod_latticeLinear {h w m : ℕ} {n : List Bool}
    (hw : 0 < w) (hn : n.length = binaryLeaves h * w) :
    let sStar := logModTargetState h w m n
    let ord : Fin (binarySize h) → LinearOrder LogModNodeState :=
      fun u ↦ linearOrderMoveToTop logModNodeBaseOrder (sStar u)
    (sStar (binaryRoot h)).ans = bitVal n % m ∧
      (∀ (s : Fin (binarySize h) → LogModNodeState) u,
        @LE.le LogModNodeState (ord u).toLE (s u) (sStar u)) ∧
      (∀ u s, @Forbidden (Fin (binarySize h)) (fun _ ↦ LogModNodeState)
        (fun i ↦ (ord i).toPartialOrder) u s (LogModPredicate h w m n) ↔ s u ≠ sStar u) ∧
      @IsLatticeLinearPred (Fin (binarySize h)) (fun _ ↦ LogModNodeState) ord
        (LogModPredicate h w m n) ∧
      IsLatticeLinearProblem (LogModPredicate h w m n) := by
  have huniq := logModPredicate_iff_eq_target (m := m) hw hn
  have hll := isLatticeLinearPred_of_unique_optimal (fun _ ↦ logModNodeBaseOrder)
    (logModTargetState h w m n) huniq
  exact ⟨logModTargetState_root_ans hn, hll.1, hll.2.1, hll.2.2,
    isLatticeLinearProblem_of_unique_optimal (fun _ ↦ logModNodeBaseOrder)
      (logModTargetState h w m n) huniq⟩

/-! ## Corollary 2: Self-Stabilization and Asynchronous Convergence (`main.tex:1005-1007`) -/

/-- The three atomic variable slots updated by each node in Algorithm 2: `shift`, `pow`, `ans`. -/
inductive LogModSlot
  | shift
  | pow
  | ans
deriving DecidableEq

private theorem logModSlot_finite : Finite LogModSlot := by
  refine Finite.of_injective (fun s : LogModSlot ↦
    match s with
    | .shift => (0 : Fin 3)
    | .pow => 1
    | .ans => 2) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

local instance instFiniteLogModSlot : Finite LogModSlot := logModSlot_finite

/-- Converts a coordinate-indexed state into a node-indexed `LogModNodeState` vector. -/
@[expose] def logModToNodeState {h : ℕ}
    (s : Fin (binarySize h) × LogModSlot → ℕ)
    (u : Fin (binarySize h)) : LogModNodeState :=
  ⟨s (u, .shift), s (u, .pow), s (u, .ans)⟩

/-- Converts a node-indexed `LogModNodeState` vector into a coordinate-indexed state. -/
@[expose] def logModOfNodeState {h : ℕ}
    (s : Fin (binarySize h) → LogModNodeState) :
    Fin (binarySize h) × LogModSlot → ℕ
  | (u, .shift) => (s u).shift
  | (u, .pow) => (s u).pow
  | (u, .ans) => (s u).ans

/-- Acyclic bottom-up DAG depth for Algorithm 2 coordinates:
for node `u` at height `ht = (h + 1) - binaryDepth (u.val + 1)`:
`shift` has depth `3 * ht`, `pow` has depth `3 * ht + 1`, `ans` has depth `3 * ht + 2`. -/
@[expose] def logModDagDepth (h : ℕ) : Fin (binarySize h) × LogModSlot → ℕ
  | (u, .shift) => 3 * ((h + 1) - binaryDepth (u.val + 1))
  | (u, .pow) => 3 * ((h + 1) - binaryDepth (u.val + 1)) + 1
  | (u, .ans) => 3 * ((h + 1) - binaryDepth (u.val + 1)) + 2

/-- Next value computed by each guarded action of repaired Algorithm 2 (`main.tex:895-922`, with
`≥ |m|/2` in `Shift`, `(pow.(2i))² mod m` in `Pow`, and `2^{|m|/2} mod m` at level 2). -/
@[expose] def logModNextVal (h w m : ℕ) (n : List Bool) :
    Fin (binarySize h) × LogModSlot → (Fin (binarySize h) × LogModSlot → ℕ) → ℕ
  | (u, .shift), s =>
    if hu : u.val + 1 < binaryLeaves h then
      let shL := s (binaryLeftChild u hu, .shift)
      let shR := s (binaryRightChild u hu, .shift)
      if shL = 0 ∧ shR = 0 then w else 2 * shL
    else 0
  | (u, .pow), s =>
    if s (u, .shift) = 0 then 1
    else if s (u, .shift) = w then 2 ^ w % m
    else if hu : u.val + 1 < binaryLeaves h then
      (s (binaryLeftChild u hu, .pow)) ^ 2 % m
    else 0
  | (u, .ans), s =>
    if s (u, .shift) = 0 then
      bitVal (bitSlice n ((u.val + 1 - binaryLeaves h) * w + 1)
        ((u.val + 1 - binaryLeaves h + 1) * w))
    else if hu : u.val + 1 < binaryLeaves h then
      (s (binaryLeftChild u hu, .ans) * s (u, .pow) + s (binaryRightChild u hu, .ans)) % m
    else 0

/-- Guard enabling coordinate `v` in repaired Algorithm 2. -/
def logModEnabled (h w m : ℕ) (n : List Bool) :
    Fin (binarySize h) × LogModSlot → (Fin (binarySize h) × LogModSlot → ℕ) → Prop
  | (u, .shift), s => ForbiddenLogModShift h w (logModToNodeState s) u
  | (u, .pow), s => ForbiddenLogModPow h w m (logModToNodeState s) u
  | (u, .ans), s => ForbiddenLogModAns h w m n (logModToNodeState s) u

private theorem logMod_child_depth_lt {h : ℕ} {u : Fin (binarySize h)}
    (hu : u.val + 1 < binaryLeaves h) (slot : LogModSlot) :
    logModDagDepth h (binaryLeftChild u hu, slot) < logModDagDepth h (u, slot) ∧
    logModDagDepth h (binaryRightChild u hu, slot) < logModDagDepth h (u, slot) := by
  have hu1 : 1 ≤ u.val + 1 := by omega
  have hdep_lt : binaryDepth (u.val + 1) < h + 1 :=
    (binaryDepth_lt_iff_lt_leaves hu1 (by omega)).2 hu
  have hL : (binaryLeftChild u hu).val + 1 = 2 * (u.val + 1) := by
    simp [binaryLeftChild]; omega
  have hR : (binaryRightChild u hu).val + 1 = 2 * (u.val + 1) + 1 := by
    simp [binaryRightChild]
  cases slot <;>
    simp only [logModDagDepth, hL, hR, binaryDepth_left hu1, binaryDepth_right hu1] <;> omega

/-- Repaired Algorithm 2 packaged as a `DagFixpointSystem`. -/
def logModDagSystem {h w m : ℕ} {n : List Bool}
    (hw : 0 < w) (hn : n.length = binaryLeaves h * w) :
    DagFixpointSystem (Fin (binarySize h) × LogModSlot) (fun _ ↦ ℕ) where
  maxDepth := 3 * (h + 1) + 2
  depth := logModDagDepth h
  depth_le := fun ⟨u, slot⟩ ↦ by cases slot <;> simp [logModDagDepth] <;> omega
  enabled := logModEnabled h w m n
  nextVal := logModNextVal h w m n
  target := logModOfNodeState (logModTargetState h w m n)
  enabled_depends_lt := by
    rintro ⟨u, slot⟩ s₁ s₂ heq hlt
    cases slot with
    | shift =>
      simp only [logModEnabled, ForbiddenLogModShift, logModToNodeState, heq]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hc := logMod_child_depth_lt hu .shift
        simp only [hu, dite_true, hlt _ hc.1, hlt _ hc.2]
        rfl
      · simp [hu]
    | pow =>
      have hsh_lt : logModDagDepth h (u, .shift) < logModDagDepth h (u, .pow) := by
        simp [logModDagDepth]
      simp only [logModEnabled, ForbiddenLogModPow, logModToNodeState, hlt _ hsh_lt, heq]
      by_cases h0 : s₂ (u, .shift) = 0
      · simp [h0]
      · by_cases hw' : s₂ (u, .shift) = w
        · simp [hw']
        · by_cases hu : u.val + 1 < binaryLeaves h
          · have hc := logMod_child_depth_lt hu .pow
            simp [h0, hw', hu, hlt _ hc.1]
          · simp [h0, hw', hu]
    | ans =>
      have hsh_lt : logModDagDepth h (u, .shift) < logModDagDepth h (u, .ans) := by
        simp [logModDagDepth]
      have hpw_lt : logModDagDepth h (u, .pow) < logModDagDepth h (u, .ans) := by
        simp [logModDagDepth]
      simp only [logModEnabled, ForbiddenLogModAns, logModToNodeState, hlt _ hsh_lt,
        hlt _ hpw_lt, heq]
      by_cases h0 : s₂ (u, .shift) = 0
      · simp [h0]
      · by_cases hu : u.val + 1 < binaryLeaves h
        · have hc := logMod_child_depth_lt hu .ans
          simp [h0, hu, hlt _ hc.1, hlt _ hc.2]
        · simp [h0, hu]
  nextVal_depends_lt := by
    rintro ⟨u, slot⟩ s₁ s₂ hlt
    cases slot with
    | shift =>
      simp only [logModNextVal]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hc := logMod_child_depth_lt hu .shift
        simp [hu, hlt _ hc.1, hlt _ hc.2]
      · simp [hu]
    | pow =>
      have hsh_lt : logModDagDepth h (u, .shift) < logModDagDepth h (u, .pow) := by
        simp [logModDagDepth]
      simp only [logModNextVal, hlt _ hsh_lt]
      by_cases h0 : s₂ (u, .shift) = 0
      · simp [h0]
      · by_cases hw' : s₂ (u, .shift) = w
        · simp [hw']
        · by_cases hu : u.val + 1 < binaryLeaves h
          · have hc := logMod_child_depth_lt hu .pow
            simp [h0, hw', hu, hlt _ hc.1]
          · simp [h0, hw', hu]
    | ans =>
      have hsh_lt : logModDagDepth h (u, .shift) < logModDagDepth h (u, .ans) := by
        simp [logModDagDepth]
      have hpw_lt : logModDagDepth h (u, .pow) < logModDagDepth h (u, .ans) := by
        simp [logModDagDepth]
      simp only [logModNextVal, hlt _ hsh_lt, hlt _ hpw_lt]
      by_cases h0 : s₂ (u, .shift) = 0
      · simp [h0]
      · by_cases hu : u.val + 1 < binaryLeaves h
        · have hc := logMod_child_depth_lt hu .ans
          simp [h0, hu, hlt _ hc.1, hlt _ hc.2]
        · simp [h0, hu]
  not_enabled_after_update := by
    intro _ v s hen
    rcases v with ⟨u, slot⟩
    cases slot with
    | shift =>
      simp only [logModEnabled, ForbiddenLogModShift, logModToNodeState, Function.update_self]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hneL : (binaryLeftChild u hu, LogModSlot.shift) ≠ (u, LogModSlot.shift) := by
          intro he; have := congrArg (fun x ↦ x.1.val) he; simp [binaryLeftChild] at this; omega
        have hneR : (binaryRightChild u hu, LogModSlot.shift) ≠ (u, LogModSlot.shift) := by
          intro he; have := congrArg (fun x ↦ x.1.val) he; simp [binaryRightChild] at this; omega
        simp only [hu, dite_true, Function.update_of_ne hneL, Function.update_of_ne hneR,
          logModNextVal]
        split_ifs <;> simp
      · simp [hu, logModNextVal]
    | pow =>
      have hne_sh : (u, LogModSlot.shift) ≠ (u, LogModSlot.pow) := by intro h; cases h
      simp only [logModEnabled, ForbiddenLogModPow, logModToNodeState, Function.update_self,
        Function.update_of_ne hne_sh]
      by_cases h0 : s (u, .shift) = 0
      · simp [h0, logModNextVal]
      · by_cases hw' : s (u, .shift) = w
        · have hw0 : w ≠ 0 := by omega
          simp [hw', hw0, logModNextVal]
        · by_cases hu : u.val + 1 < binaryLeaves h
          · have hneL : (binaryLeftChild u hu, LogModSlot.pow) ≠ (u, LogModSlot.pow) := by
              intro he; have := congrArg (fun x ↦ x.1.val) he
              simp [binaryLeftChild] at this; omega
            simp [h0, hw', hu, Function.update_of_ne hneL, logModNextVal]
          · simp [h0, hw', hu]
    | ans =>
      have hne_sh : (u, LogModSlot.shift) ≠ (u, LogModSlot.ans) := by intro h; cases h
      have hne_pw : (u, LogModSlot.pow) ≠ (u, LogModSlot.ans) := by intro h; cases h
      simp only [logModEnabled, ForbiddenLogModAns, logModToNodeState, Function.update_self,
        Function.update_of_ne hne_sh, Function.update_of_ne hne_pw]
      by_cases h0 : s (u, .shift) = 0
      · simp [h0, logModNextVal]
      · by_cases hu : u.val + 1 < binaryLeaves h
        · have hneL : (binaryLeftChild u hu, LogModSlot.ans) ≠ (u, LogModSlot.ans) := by
            intro he; have := congrArg (fun x ↦ x.1.val) he; simp [binaryLeftChild] at this; omega
          have hneR : (binaryRightChild u hu, LogModSlot.ans) ≠ (u, LogModSlot.ans) := by
            intro he; have := congrArg (fun x ↦ x.1.val) he; simp [binaryRightChild] at this; omega
          simp [h0, hu, Function.update_of_ne hneL, Function.update_of_ne hneR, logModNextVal]
        · simp [h0, hu]
  enabled_at_deps_target := by
    rintro ⟨u, slot⟩ s hdeps
    cases slot with
    | shift =>
      simp only [logModEnabled, ForbiddenLogModShift, logModToNodeState, logModOfNodeState,
        logModTargetState]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hc := logMod_child_depth_lt hu .shift
        have hL := hdeps _ hc.1
        have hR := hdeps _ hc.2
        have hL_id : (binaryLeftChild u hu).val + 1 = 2 * (u.val + 1) := by
          simp [binaryLeftChild]; omega
        have hR_id : (binaryRightChild u hu).val + 1 = 2 * (u.val + 1) + 1 := by
          simp [binaryRightChild]
        simp only [logModOfNodeState, logModTargetState, hL_id, hR_id] at hL hR
        simp only [hu, dite_true, hL, hR]
        rcases logModTargetShift_internal_cases (h := h) (w := w) (by omega) hu with
          ⟨hL0, hR0, hSw⟩ | ⟨hLw, hLR, hS2⟩
        · simp [hL0, hR0, hSw]
        · have hRne : logModTargetShift h w (2 * (u.val + 1) + 1) ≠ 0 := by omega
          rw [hLR] at hLw hS2 ⊢
          simp [hRne, hLw, hS2]
      · have hdep : binaryDepth (u.val + 1) = h + 1 :=
          (binaryDepth_eq_leaf_iff (by omega) (by omega)).2 (by omega)
        simp [hu, logModTargetShift, hdep]
    | pow =>
      have hsh_lt : logModDagDepth h (u, .shift) < logModDagDepth h (u, .pow) := by
        simp [logModDagDepth]
      have hsheq := hdeps _ hsh_lt
      simp only [logModOfNodeState, logModTargetState] at hsheq ⊢
      simp only [logModEnabled, ForbiddenLogModPow, logModToNodeState, hsheq]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hpow_info := logModTargetPow_internal_eq (h := h) (w := w) (m := m) hw (by omega) hu
        simp only [hpow_info.1, ite_false]
        by_cases hsw : logModTargetShift h w (u.val + 1) = w
        · simp [hsw, hpow_info.2.1 hsw]
        · have hc := logMod_child_depth_lt hu .pow
          have hL := hdeps _ hc.1
          have hL_id : (binaryLeftChild u hu).val + 1 = 2 * (u.val + 1) := by
            simp [binaryLeftChild]; omega
          simp only [logModOfNodeState, logModTargetState, hL_id] at hL
          simp [hsw, hu, hL, hpow_info.2.2 hsw]
      · have hdep : binaryDepth (u.val + 1) = h + 1 :=
          (binaryDepth_eq_leaf_iff (by omega) (by omega)).2 (by omega)
        simp [logModTargetShift, logModTargetPow, hdep]
    | ans =>
      have hsh_lt : logModDagDepth h (u, .shift) < logModDagDepth h (u, .ans) := by
        simp [logModDagDepth]
      have hpw_lt : logModDagDepth h (u, .pow) < logModDagDepth h (u, .ans) := by
        simp [logModDagDepth]
      have hsheq := hdeps _ hsh_lt
      have hpweq := hdeps _ hpw_lt
      simp only [logModOfNodeState, logModTargetState] at hsheq hpweq ⊢
      simp only [logModEnabled, ForbiddenLogModAns, logModToNodeState, hsheq, hpweq]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hpow_info := logModTargetPow_internal_eq (h := h) (w := w) (m := m) hw (by omega) hu
        have hc := logMod_child_depth_lt hu .ans
        have hL := hdeps _ hc.1
        have hR := hdeps _ hc.2
        have hL_id : (binaryLeftChild u hu).val + 1 = 2 * (u.val + 1) := by
          simp [binaryLeftChild]; omega
        have hR_id : (binaryRightChild u hu).val + 1 = 2 * (u.val + 1) + 1 := by
          simp [binaryRightChild]
        simp only [logModOfNodeState, logModTargetState, hL_id, hR_id] at hL hR
        simp [hpow_info.1, hu, hL, hR, logModTargetAns_internal_eq hw hn (by omega) hu]
      · have hge : binaryLeaves h ≤ u.val + 1 := by omega
        have hdep : binaryDepth (u.val + 1) = h + 1 :=
          (binaryDepth_eq_leaf_iff (by omega) (by omega)).2 hge
        simp only [logModTargetShift, logModTargetAns, hdep, Nat.sub_self, ite_true]
        rw [logModNodeSlice_leaf n hge (by omega)]
  nextVal_at_deps_target := by
    rintro ⟨u, slot⟩ s hdeps
    cases slot with
    | shift =>
      simp only [logModNextVal, logModOfNodeState, logModTargetState]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hc := logMod_child_depth_lt hu .shift
        have hL := hdeps _ hc.1
        have hR := hdeps _ hc.2
        have hL_id : (binaryLeftChild u hu).val + 1 = 2 * (u.val + 1) := by
          simp [binaryLeftChild]; omega
        have hR_id : (binaryRightChild u hu).val + 1 = 2 * (u.val + 1) + 1 := by
          simp [binaryRightChild]
        simp only [logModOfNodeState, logModTargetState, hL_id, hR_id] at hL hR
        simp only [hu, dite_true, hL, hR]
        rcases logModTargetShift_internal_cases (h := h) (w := w) (by omega) hu with
          ⟨hL0, hR0, hSw⟩ | ⟨hLw, hLR, hS2⟩
        · simp [hL0, hR0, hSw]
        · have hRne : logModTargetShift h w (2 * (u.val + 1) + 1) ≠ 0 := by omega
          rw [hLR] at hS2 ⊢
          simp [hRne, hS2]
      · have hdep : binaryDepth (u.val + 1) = h + 1 :=
          (binaryDepth_eq_leaf_iff (by omega) (by omega)).2 (by omega)
        simp [hu, logModTargetShift, hdep]
    | pow =>
      have hsh_lt : logModDagDepth h (u, .shift) < logModDagDepth h (u, .pow) := by
        simp [logModDagDepth]
      have hsheq := hdeps _ hsh_lt
      simp only [logModOfNodeState, logModTargetState] at hsheq ⊢
      simp only [logModNextVal, hsheq]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hpow_info := logModTargetPow_internal_eq (h := h) (w := w) (m := m) hw (by omega) hu
        simp only [hpow_info.1, ite_false]
        by_cases hsw : logModTargetShift h w (u.val + 1) = w
        · simp [hsw, hpow_info.2.1 hsw]
        · have hc := logMod_child_depth_lt hu .pow
          have hL := hdeps _ hc.1
          have hL_id : (binaryLeftChild u hu).val + 1 = 2 * (u.val + 1) := by
            simp [binaryLeftChild]; omega
          simp only [logModOfNodeState, logModTargetState, hL_id] at hL
          simp [hsw, hu, hL, hpow_info.2.2 hsw]
      · have hdep : binaryDepth (u.val + 1) = h + 1 :=
          (binaryDepth_eq_leaf_iff (by omega) (by omega)).2 (by omega)
        simp [logModTargetShift, logModTargetPow, hdep]
    | ans =>
      have hsh_lt : logModDagDepth h (u, .shift) < logModDagDepth h (u, .ans) := by
        simp [logModDagDepth]
      have hpw_lt : logModDagDepth h (u, .pow) < logModDagDepth h (u, .ans) := by
        simp [logModDagDepth]
      have hsheq := hdeps _ hsh_lt
      have hpweq := hdeps _ hpw_lt
      simp only [logModOfNodeState, logModTargetState] at hsheq hpweq ⊢
      simp only [logModNextVal, hsheq, hpweq]
      by_cases hu : u.val + 1 < binaryLeaves h
      · have hpow_info := logModTargetPow_internal_eq (h := h) (w := w) (m := m) hw (by omega) hu
        have hc := logMod_child_depth_lt hu .ans
        have hL := hdeps _ hc.1
        have hR := hdeps _ hc.2
        have hL_id : (binaryLeftChild u hu).val + 1 = 2 * (u.val + 1) := by
          simp [binaryLeftChild]; omega
        have hR_id : (binaryRightChild u hu).val + 1 = 2 * (u.val + 1) + 1 := by
          simp [binaryRightChild]
        simp only [logModOfNodeState, logModTargetState, hL_id, hR_id] at hL hR
        simp [hpow_info.1, hu, hL, hR, logModTargetAns_internal_eq hw hn (by omega) hu]
      · have hge : binaryLeaves h ≤ u.val + 1 := by omega
        have hdep : binaryDepth (u.val + 1) = h + 1 :=
          (binaryDepth_eq_leaf_iff (by omega) (by omega)).2 hge
        simp only [logModTargetShift, logModTargetAns, hdep, Nat.sub_self, ite_true]
        rw [logModNodeSlice_leaf n hge (by omega)]

/-- Corollary 2 (self-stabilization and snap-stabilization, `main.tex:1005-1007`, repaired from
the copy-paste of Corollary 1): repaired Algorithm 2 computes `bitVal n % m` on
`binarySize h = 4|n|/|m| - 1` threads and is worst-case self-stabilizing and snap-stabilizing. -/
theorem corollary_logMod_selfStabilizing {h w m : ℕ} {n : List Bool}
    (hw : 0 < w) (hn : n.length = binaryLeaves h * w) :
    let sys := logModDagSystem (m := m) hw hn
    SelfStabilizing sys.toLTS {sys.target} ∧
      IsSnapStabilizing sys.toLTS sys.toLTS.Tr {sys.target} ∧
      sys.target (binaryRoot h, .ans) = bitVal n % m :=
  ⟨(logModDagSystem hw hn).selfStabilizing_toLTS,
    (logModDagSystem hw hn).isSnapStabilizing_toLTS, logModTargetState_root_ans hn⟩

/-- Corollary 2 (asynchronous convergence without synchronization, `main.tex:1005-1007`, repaired):
starting from any arbitrary initial state, every fair, eventually-fresh asynchronous stale-read
execution of repaired Algorithm 2 on `4|n|/|m| - 1` threads converges permanently to the target
state whose root stores `bitVal n % m`. -/
theorem corollary_logMod_async_converges {h w m : ℕ} {n : List Bool}
    (hw : 0 < w) (hn : n.length = binaryLeaves h * w)
    {ss : ℕ → Fin (binarySize h) × LogModSlot → ℕ}
    {sched : ℕ → Fin (binarySize h) × LogModSlot}
    {snap : ℕ → Fin (binarySize h) × LogModSlot → ℕ}
    (hexec : (logModDagSystem (m := m) hw hn).IsAsyncExecution ss sched snap)
    (hfair : DagFixpointSystem.IsFairSchedule sched)
    (hfresh : DagFixpointSystem.IsEventuallyFresh ss snap) :
    ∃ T, ∀ t ≥ T,
      ss t = (logModDagSystem (m := m) hw hn).target ∧
      ss t (binaryRoot h, .ans) = bitVal n % m := by
  obtain ⟨T, hT⟩ := (logModDagSystem hw hn).async_converges hexec hfair hfresh
  exact ⟨T, fun t ht ↦ ⟨hT t ht, by rw [hT t ht]; exact logModTargetState_root_ans hn⟩⟩

/-! ## Example 3 (Figure 4), Time Complexity Bounds, and Non-Vacuity (`main.tex:933-1044`) -/

/-- Example 3 (Figure 4, `main.tex:933-971`):
verifies all 15 nodes (`shift`, `pow`, `ans`) of `logModTargetState` for `00011011₂ mod 11₂ = 0`
(`27 mod 3 = 0`). -/
theorem example_11011_mod_11 :
    let n : List Bool := [false, false, false, true, true, false, true, true]
    let s := logModTargetState 2 1 3 n
    (s ⟨0, by decide⟩ = ⟨4, 1, 0⟩) ∧
    (s ⟨1, by decide⟩ = ⟨2, 1, 1⟩) ∧ (s ⟨2, by decide⟩ = ⟨2, 1, 2⟩) ∧
    (s ⟨3, by decide⟩ = ⟨1, 2, 0⟩) ∧ (s ⟨4, by decide⟩ = ⟨1, 2, 1⟩) ∧
    (s ⟨5, by decide⟩ = ⟨1, 2, 2⟩) ∧ (s ⟨6, by decide⟩ = ⟨1, 2, 0⟩) ∧
    (s ⟨7, by decide⟩ = ⟨0, 1, 0⟩) ∧ (s ⟨8, by decide⟩ = ⟨0, 1, 0⟩) ∧
    (s ⟨9, by decide⟩ = ⟨0, 1, 0⟩) ∧ (s ⟨10, by decide⟩ = ⟨0, 1, 1⟩) ∧
    (s ⟨11, by decide⟩ = ⟨0, 1, 1⟩) ∧ (s ⟨12, by decide⟩ = ⟨0, 1, 0⟩) ∧
    (s ⟨13, by decide⟩ = ⟨0, 1, 1⟩) ∧ (s ⟨14, by decide⟩ = ⟨0, 1, 1⟩) := by
  have hd1 : binaryDepth 1 = 0 := binaryDepth_one
  have hd2 : binaryDepth 2 = 1 := (binaryDepth_eq_iff 1 (by decide)).2 (by decide)
  have hd3 : binaryDepth 3 = 1 := (binaryDepth_eq_iff 1 (by decide)).2 (by decide)
  have hd4 : binaryDepth 4 = 2 := (binaryDepth_eq_iff 2 (by decide)).2 (by decide)
  have hd5 : binaryDepth 5 = 2 := (binaryDepth_eq_iff 2 (by decide)).2 (by decide)
  have hd6 : binaryDepth 6 = 2 := (binaryDepth_eq_iff 2 (by decide)).2 (by decide)
  have hd7 : binaryDepth 7 = 2 := (binaryDepth_eq_iff 2 (by decide)).2 (by decide)
  have hd8 : binaryDepth 8 = 3 := (binaryDepth_eq_iff 3 (by decide)).2 (by decide)
  have hd9 : binaryDepth 9 = 3 := (binaryDepth_eq_iff 3 (by decide)).2 (by decide)
  have hd10 : binaryDepth 10 = 3 := (binaryDepth_eq_iff 3 (by decide)).2 (by decide)
  have hd11 : binaryDepth 11 = 3 := (binaryDepth_eq_iff 3 (by decide)).2 (by decide)
  have hd12 : binaryDepth 12 = 3 := (binaryDepth_eq_iff 3 (by decide)).2 (by decide)
  have hd13 : binaryDepth 13 = 3 := (binaryDepth_eq_iff 3 (by decide)).2 (by decide)
  have hd14 : binaryDepth 14 = 3 := (binaryDepth_eq_iff 3 (by decide)).2 (by decide)
  have hd15 : binaryDepth 15 = 3 := (binaryDepth_eq_iff 3 (by decide)).2 (by decide)
  simp only [logModTargetState, logModTargetShift, logModTargetPow, logModTargetAns,
    logModNodeSlice, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13,
    hd14, hd15]
  decide

/-- Non-degenerate joint non-vacuity witness (`|n| = 16 = 2⁴`, `|m| = 4 = 2²`, `n = 2023`,
`m = 11`, `2023 % 11 = 10`, `w = 2`, `2^w = 4 < 11`). -/
theorem logMod_nonvacuity_witness :
    let n : List Bool := natToBitString 16 2023
    n.length = binaryLeaves 2 * 2 ∧
      (logModTargetState 2 2 11 n (binaryRoot 2)).ans = 10 ∧
      bitVal n % 11 = 10 ∧
      LogModPredicate 2 2 11 n (logModTargetState 2 2 11 n) := by
  refine ⟨by decide, ?_, by decide, logModTargetState_satisfies (by decide) (by decide)⟩
  rw [logModTargetState_root_ans (by decide)]
  decide

/-- Section 6.2 (`main.tex:1026-1044`) parallel tree depth and operand-width bounds:
for `|n| = 2^{kn}`, `|m| = 2^{km}` with `km ≤ kn` and `h = kn - km`:
1. Every node has depth at most `h + 1`, attained at the last leaf `binarySize h`.
2. `2 ^ (h + 1) = 2 * |n| / |m|`, giving `h + 1 = lg (2|n|/|m|)` internal levels, so per-level
   costs `|m|²` (long division), `|m|` (DFA `M`), and `1` (precomputed `δ_sum`/`δ_mul`) yield
   total parallel times `O(|m|² lg(|n|/|m|))`, `O(|m| lg(|n|/|m|))`, and `O(lg(|n|/|m|))`.
3. Every intermediate product `x * y` of residues `x, y < m ≤ 2^{|m|}` has at most `2|m|` bits
   (`x * y < 2 ^ (2 * |m|)`, `main.tex:1034, 1040`). -/
theorem logMod_level_time_bounds {kn km : ℕ} (hle : km ≤ kn) :
    let h := kn - km
    let mLen := 2 ^ km
    (∀ u : Fin (binarySize h), binaryDepth (u.val + 1) ≤ h + 1) ∧
    binaryDepth (binarySize h) = h + 1 ∧
    2 ^ (h + 1) = 2 * 2 ^ kn / mLen ∧
    (∀ x y m : ℕ, x < m → y < m → m ≤ 2 ^ mLen → x * y < 2 ^ (2 * mLen)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    have hlt : u.val < 2 ^ (kn - km + 1 + 1) - 1 := u.isLt
    have hpos := Nat.two_pow_pos (kn - km + 1 + 1)
    exact binaryDepth_le_of_lt (by omega) (by omega)
  · refine (binaryDepth_eq_iff (kn - km + 1) (binarySize_pos (kn - km))).2 ⟨?_, ?_⟩
    · rw [binarySize_eq, binaryLeaves]
      have hpos := Nat.two_pow_pos (kn - km + 1); omega
    · rw [binarySize_eq, binaryLeaves, pow_succ']
      have hpos := Nat.two_pow_pos (kn - km + 1); omega
  · have hmul : 2 * 2 ^ kn = 2 ^ km * 2 ^ (kn - km + 1) := by
      rw [pow_succ', ← Nat.mul_left_comm, ← pow_add]
      congr 2; omega
    rw [hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos km)]
  · intro x y m hx hy hm
    calc x * y < 2 ^ (2 ^ km) * 2 ^ (2 ^ km) :=
        Nat.mul_lt_mul'' (lt_of_lt_of_le hx hm) (lt_of_lt_of_le hy hm)
      _ = 2 ^ (2 * 2 ^ km) := by rw [← pow_add, two_mul]

end Papers.arxiv_2302_07207
