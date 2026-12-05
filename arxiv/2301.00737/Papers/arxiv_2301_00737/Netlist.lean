module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Govindankutty, Sudarshan K.
   Srinivasan, Nimish Mathure, "Rotational Abstractions for Verification of Quantum Fourier
   Transform Circuits", arXiv:2301.00737, https://arxiv.org/abs/2301.00737, DOI:
   https://doi.org/10.1049/qtc2.12055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00737.Soundness
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstracted QFT Netlists and Binary-Representation Uniqueness (`arXiv:2301.00737`, §3–§4)

This module formalizes the acyclic gate-netlist (DAG) representation of abstracted QFT circuits
from Sections 3 and 4 of Govindankutty, Srinivasan, and Mathure, *Rotational Abstractions for
Verification of Quantum Fourier Transform Circuits* (`arXiv:2301.00737`,
`main.tex:386-429, 533-678`), together with traced data chains,
the binary-representation uniqueness theorem for distinct rotation orders, and the canonical
`m`-qubit QFT netlist.

## Main definitions

* `Papers.arxiv_2301_00737.WireRef`, `Papers.arxiv_2301_00737.NetGate`,
  `Papers.arxiv_2301_00737.QFTNetlist`: topologically ordered (acyclic) abstracted QFT netlists.
* `Papers.arxiv_2301_00737.NetlistWellTyped`, `Papers.arxiv_2301_00737.evalNetlistWT`,
  `Papers.arxiv_2301_00737.evalNetlist`: static typing and bit-vector evaluation of netlists.
* `Papers.arxiv_2301_00737.DataChain`, `Papers.arxiv_2301_00737.extractOutputChain`:
  traced data chains `(hCtrl, rots)` for well-typed netlist outputs.
* `Papers.arxiv_2301_00737.QFTNetlist.ofChains`, `Papers.arxiv_2301_00737.qftNetlist`:
  concrete netlist builder and canonical `m`-qubit abstracted QFT netlist.

## Main results

* `Papers.arxiv_2301_00737.DataChain.satisfies_qftTarget_iff_of_nodup`: binary-representation
  uniqueness theorem for distinct `R_n` orders in `{2, …, m}`.
* `Papers.arxiv_2301_00737.DataChain.satisfies_qftTarget_iff_indicator`: multiset indicator
  characterization of Property 1.
* `Papers.arxiv_2301_00737.qftNetlist_wellTyped`,
  `Papers.arxiv_2301_00737.qftNetlist_satisfiesProperty1`: verification of the canonical
  `m`-qubit abstracted QFT netlist.
-/

public section

namespace Papers.arxiv_2301_00737

open Finset

/-! ### Abstract QFT Netlists (DAGs) -/

/-- A wire reference in an `m`-qubit abstracted QFT netlist with `k` preceding gates:
either a primary Boolean input `b_j` (`WireType.ctrl`) or the `BitVec m` output of an earlier
gate `idx < k` (`WireType.data`). -/
inductive WireRef (m k : ℕ) where
  /-- Primary Boolean input qubit `j`. -/
  | input (j : Fin m)
  /-- Bit-vector data output of gate `idx`. -/
  | gate (idx : Fin k)
  deriving DecidableEq

/-- Static wire type (`ctrl` or `data`) of a `WireRef`. -/
def WireRef.wireType {m k : ℕ} : WireRef m k → WireType
  | .input _ => .ctrl
  | .gate _ => .data

/-- A primary input wire has type `ctrl`. -/
@[simp]
theorem WireRef.wireType_input {m k : ℕ} (j : Fin m) :
    (WireRef.input j : WireRef m k).wireType = .ctrl := by
  rfl

/-- A gate output wire has type `data`. -/
@[simp]
theorem WireRef.wireType_gate {m k : ℕ} (idx : Fin k) :
    (WireRef.gate idx : WireRef m k).wireType = .data := by
  rfl

/-- A gate node at topological position `k` of an `m`-qubit abstracted QFT netlist, referencing
only primary inputs and earlier gates `0, …, k - 1` (acyclic by construction). -/
inductive NetGate (m k : ℕ) where
  /-- Abstract Hadamard gate with wire reference `inp`. -/
  | hadamard (inp : WireRef m k)
  /-- Abstract `R_{order}` gate with control reference `ctrl` and data reference `data`. -/
  | rot (order : ℕ) (ctrl data : WireRef m k)
  deriving DecidableEq

/-- An `m`-qubit abstracted QFT netlist (acyclic DAG of `H` and `R_n` gates with `m` output
wires, matching the `QF_BV` encoding in `main.tex:386-429`). -/
structure QFTNetlist (m : ℕ) where
  /-- Total number of gates in the netlist. -/
  numGates : ℕ
  /-- Topologically ordered gate definitions (`gates k` references only earlier gates `< k`). -/
  gates : (k : Fin numGates) → NetGate m k.val
  /-- Designated output wire for each qubit `i : Fin m`. -/
  outputs : Fin m → WireRef m numGates

/-- Static well-typedness of a single `NetGate m k`:
an `H` gate must take a Boolean `input` wire, and an `R_n` gate must have `2 ≤ n ≤ m`, a Boolean
`input` control wire, and a bit-vector `gate` data wire. -/
def NetGate.WellTyped {m k : ℕ} : NetGate m k → Prop
  | .hadamard (.input _) => True
  | .hadamard (.gate _) => False
  | .rot n (.input _) (.gate _) => 2 ≤ n ∧ n ≤ m
  | .rot _ _ _ => False

/-- Decidability of `NetGate.WellTyped`. -/
instance {m k : ℕ} (g : NetGate m k) : Decidable g.WellTyped :=
  match g with
  | .hadamard (.input _) => isTrue (by simp [NetGate.WellTyped])
  | .hadamard (.gate _) => isFalse (by simp [NetGate.WellTyped])
  | .rot n (.input _) (.gate _) =>
    if h : 2 ≤ n ∧ n ≤ m then
      isTrue (by simpa [NetGate.WellTyped] using h)
    else
      isFalse (by simpa [NetGate.WellTyped] using h)
  | .rot _ (.gate _) _ => isFalse (by simp [NetGate.WellTyped])
  | .rot _ (.input _) (.input _) => isFalse (by simp [NetGate.WellTyped])

/-- Static well-typedness of an `m`-qubit abstracted QFT netlist: every gate is well-typed and
every output qubit carries a `BitVec m` (`data`) wire (`main.tex:388, 411`). -/
def NetlistWellTyped {m : ℕ} (N : QFTNetlist m) : Prop :=
  (∀ k : Fin N.numGates, (N.gates k).WellTyped) ∧
    (∀ i : Fin m, (N.outputs i).wireType = .data)

/-- Decidability of `NetlistWellTyped`. -/
instance {m : ℕ} (N : QFTNetlist m) : Decidable (NetlistWellTyped N) :=
  if h : (∀ k : Fin N.numGates, (N.gates k).WellTyped) ∧
      (∀ i : Fin m, (N.outputs i).wireType = .data) then
    isTrue (by exact h)
  else
    isFalse (by exact h)

/-- Every gate in a well-typed netlist is well-typed. -/
theorem NetlistWellTyped.gate_wellTyped {m : ℕ} {N : QFTNetlist m} (hwt : NetlistWellTyped N)
    (k : Fin N.numGates) : (N.gates k).WellTyped := by
  exact hwt.1 k

/-- Every output wire in a well-typed netlist has type `data`. -/
theorem NetlistWellTyped.output_data {m : ℕ} {N : QFTNetlist m} (hwt : NetlistWellTyped N)
    (i : Fin m) : (N.outputs i).wireType = .data := by
  exact hwt.2 i

/-- A Hadamard gate receiving a bit-vector (`gate`) wire is not well-typed. -/
theorem NetGate.not_wellTyped_hadamard_gate {m k : ℕ} (idx : Fin k) :
    ¬ (NetGate.hadamard (.gate idx) : NetGate m k).WellTyped := by
  simp [NetGate.WellTyped]

/-- A rotation gate receiving a bit-vector (`gate`) wire as control is not well-typed. -/
theorem NetGate.not_wellTyped_rot_gate_ctrl {m k : ℕ} (n : ℕ) (idx : Fin k) (data : WireRef m k) :
    ¬ (NetGate.rot n (.gate idx) data : NetGate m k).WellTyped := by
  simp [NetGate.WellTyped]

/-- A rotation gate receiving a Boolean (`input`) wire as data is not well-typed. -/
theorem NetGate.not_wellTyped_rot_input_data {m k : ℕ} (n : ℕ) (ctrl : WireRef m k) (j : Fin m) :
    ¬ (NetGate.rot n ctrl (.input j) : NetGate m k).WellTyped := by
  cases ctrl <;> simp [NetGate.WellTyped]

/-- Bit-vector evaluation of gate `k` in a well-typed `QFTNetlist m` on Boolean input `b`. -/
def evalGateWT {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (k : Fin N.numGates) (b : Fin m → Bool) : BitVec m :=
  match hg : N.gates k with
  | .hadamard (.input c) => absH m (b c)
  | .hadamard (.gate _) => False.elim (by have h := hwt.1 k; rw [hg] at h; exact h)
  | .rot n (.input c) (.gate prev) =>
    absR m n (b c) (evalGateWT N hwt ⟨prev.val, by omega⟩ b)
  | .rot _ (.gate _) _ => False.elim (by have h := hwt.1 k; rw [hg] at h; exact h)
  | .rot _ (.input _) (.input _) => False.elim (by have h := hwt.1 k; rw [hg] at h; exact h)
termination_by k.val

/-- Bit-vector evaluation of output qubit `i : Fin m` in a well-typed `QFTNetlist m`. -/
def evalNetlistWT {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (i : Fin m) (b : Fin m → Bool) : BitVec m :=
  match ho : N.outputs i with
  | .gate idx => evalGateWT N hwt idx b
  | .input _ =>
    False.elim (by
      have h := hwt.2 i
      rw [ho] at h
      cases h)

/-- Full abstract verification evaluation of a `QFTNetlist m`: returns `none` iff the netlist
generates a type error (`¬ NetlistWellTyped N`), and `some (evalNetlistWT N hwt · b)` otherwise. -/
def evalNetlist {m : ℕ} (N : QFTNetlist m) (b : Fin m → Bool) : Option (Fin m → BitVec m) :=
  if hwt : NetlistWellTyped N then
    some fun i ↦ evalNetlistWT N hwt i b
  else
    none

/-- `evalNetlist N b` succeeds without a type error iff `NetlistWellTyped N`. -/
theorem evalNetlist_isSome_iff {m : ℕ} (N : QFTNetlist m) (b : Fin m → Bool) :
    (evalNetlist N b).isSome ↔ NetlistWellTyped N := by
  unfold evalNetlist
  split_ifs with h <;> simp [h]

/-! ### Data Chains and Binary-Representation Uniqueness -/

/-- The traced data chain feeding a well-typed bit-vector wire in an `m`-qubit QFT netlist:
one originating Hadamard gate with control input `hCtrl`, followed by a list of `(order, ctrl)`
pairs for all `R_n` gates applied along the data chain. -/
structure DataChain (m : ℕ) where
  /-- Control input to the originating Hadamard gate. -/
  hCtrl : Fin m
  /-- Ordered list of `(n, c)` pairs denoting `R_n` controlled by `b_c`. -/
  rots : List (ℕ × Fin m)
  deriving DecidableEq

/-- Evaluate a `DataChain m` on Boolean input `b : Fin m → Bool`. -/
def DataChain.eval {m : ℕ} (ch : DataChain m) (b : Fin m → Bool) : BitVec m :=
  ch.rots.foldl (fun acc p ↦ absR m p.1 (b p.2) acc) (absH m (b ch.hCtrl))

/-- Replacing `(n, c)` in a data chain by two `(n + 1, c)` rotations (`1 ≤ n < m`) preserves
`DataChain.eval` on every Boolean input. -/
theorem DataChain.eval_replace_two_succ {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n < m)
    (hCtrl c : Fin m) (pre post : List (ℕ × Fin m)) (b : Fin m → Bool) :
    (DataChain.mk hCtrl (pre ++ (n + 1, c) :: (n + 1, c) :: post)).eval b =
      (DataChain.mk hCtrl (pre ++ (n, c) :: post)).eval b := by
  simp only [DataChain.eval, List.foldl_append, List.foldl_cons]
  rw [absR_succ_twice_eq hn1 hnm]

/-- Trace the unique `DataChain m` feeding gate `k` of a well-typed `QFTNetlist m`. -/
def extractGateChain {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (k : Fin N.numGates) : DataChain m :=
  match hg : N.gates k with
  | .hadamard (.input c) => ⟨c, []⟩
  | .hadamard (.gate _) => False.elim (by have h := hwt.1 k; rw [hg] at h; exact h)
  | .rot n (.input c) (.gate prev) =>
    let ch := extractGateChain N hwt ⟨prev.val, by omega⟩
    ⟨ch.hCtrl, ch.rots ++ [(n, c)]⟩
  | .rot _ (.gate _) _ => False.elim (by have h := hwt.1 k; rw [hg] at h; exact h)
  | .rot _ (.input _) (.input _) => False.elim (by have h := hwt.1 k; rw [hg] at h; exact h)
termination_by k.val

/-- Trace the `DataChain m` feeding output qubit `i : Fin m` of a well-typed `QFTNetlist m`. -/
def extractOutputChain {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (i : Fin m) : DataChain m :=
  match ho : N.outputs i with
  | .gate idx => extractGateChain N hwt idx
  | .input _ =>
    False.elim (by
      have h := hwt.2 i
      rw [ho] at h
      cases h)

private theorem extractGateChain_hadamard {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (k : Fin N.numGates) (c : Fin m) (hg : N.gates k = .hadamard (.input c)) :
    extractGateChain N hwt k = ⟨c, []⟩ := by
  rw [extractGateChain]
  split
  · rename_i c' hg'
    rw [hg] at hg'
    injection hg' with hc
    injection hc with hc'
    subst hc'
    rfl
  · rename_i hg'; rw [hg] at hg'; cases hg'
  · rename_i hg'; rw [hg] at hg'; cases hg'
  · rename_i hg'; rw [hg] at hg'; cases hg'
  · rename_i hg'; rw [hg] at hg'; cases hg'

private theorem extractGateChain_rot {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (k : Fin N.numGates) (n : ℕ) (c : Fin m) (prev : Fin k.val)
    (hg : N.gates k = .rot n (.input c) (.gate prev)) :
    extractGateChain N hwt k =
      let ch := extractGateChain N hwt ⟨prev.val, by omega⟩
      ⟨ch.hCtrl, ch.rots ++ [(n, c)]⟩ := by
  rw [extractGateChain]
  split
  · rename_i hg'; rw [hg] at hg'; cases hg'
  · rename_i hg'; rw [hg] at hg'; cases hg'
  · rename_i n' c' prev' hg'
    rw [hg] at hg'
    injection hg' with hn hc hd
    injection hc with hc'
    injection hd with hprev
    subst hn hc' hprev
    rfl
  · rename_i hg'; rw [hg] at hg'; cases hg'
  · rename_i hg'; rw [hg] at hg'; cases hg'

private theorem extractOutputChain_gate {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (i : Fin m) (idx : Fin N.numGates) (ho : N.outputs i = .gate idx) :
    extractOutputChain N hwt i = extractGateChain N hwt idx := by
  unfold extractOutputChain
  split
  · rename_i idx' ho'
    rw [ho] at ho'
    injection ho' with hidx
    subst hidx
    rfl
  · rename_i ho'; rw [ho] at ho'; cases ho'

/-- Evaluating gate `k` in a well-typed netlist agrees with evaluating its traced `DataChain`. -/
theorem evalGateWT_eq_extractGateChain {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (k : Fin N.numGates) (b : Fin m → Bool) :
    evalGateWT N hwt k b = (extractGateChain N hwt k).eval b := by
  rw [evalGateWT, extractGateChain]
  split
  · rfl
  · rename_i hg; exfalso; have h := hwt.1 k; rw [hg] at h; exact h
  · rename_i n c prev hg
    dsimp only [DataChain.eval]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := evalGateWT_eq_extractGateChain N hwt ⟨prev.val, by omega⟩ b
    rw [ih]
    rfl
  · rename_i hg; exfalso; have h := hwt.1 k; rw [hg] at h; exact h
  · rename_i hg; exfalso; have h := hwt.1 k; rw [hg] at h; exact h
termination_by k.val

/-- Evaluating output `i` in a well-typed netlist agrees with evaluating `extractOutputChain`. -/
theorem evalNetlistWT_eq_extractOutputChain {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (i : Fin m) (b : Fin m → Bool) :
    evalNetlistWT N hwt i b = (extractOutputChain N hwt i).eval b := by
  unfold evalNetlistWT extractOutputChain
  split
  · exact evalGateWT_eq_extractGateChain N hwt _ b
  · rename_i ho; exfalso; have h := hwt.2 i; rw [ho] at h; cases h

/-- Every rotation gate in `extractGateChain N hwt k` has order `2 ≤ n ≤ m`. -/
theorem extractGateChain_bounds {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (k : Fin N.numGates) :
    ∀ p ∈ (extractGateChain N hwt k).rots, 2 ≤ p.1 ∧ p.1 ≤ m := by
  rw [extractGateChain]
  split
  · simp
  · rename_i hg; exfalso; have h := hwt.1 k; rw [hg] at h; exact h
  · rename_i n c prev hg
    intro p hp
    dsimp only at hp
    rw [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact extractGateChain_bounds N hwt ⟨prev.val, by omega⟩ p hp
    · have h := hwt.1 k
      rw [hg] at h
      exact h
  · rename_i hg; exfalso; have h := hwt.1 k; rw [hg] at h; exact h
  · rename_i hg; exfalso; have h := hwt.1 k; rw [hg] at h; exact h
termination_by k.val

/-- Every rotation gate in `extractOutputChain N hwt i` has order `2 ≤ n ≤ m`. -/
theorem extractOutputChain_bounds {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (i : Fin m) :
    ∀ p ∈ (extractOutputChain N hwt i).rots, 2 ≤ p.1 ∧ p.1 ≤ m := by
  unfold extractOutputChain
  split
  · exact extractGateChain_bounds N hwt _
  · rename_i ho; exfalso; have h := hwt.2 i; rw [ho] at h; cases h

private theorem foldl_absR_toNat {m : ℕ} (rots : List (ℕ × Fin m))
    (hord : ∀ p ∈ rots, 1 ≤ p.1 ∧ p.1 ≤ m) (b : Fin m → Bool) (init : BitVec m) :
    (rots.foldl (fun acc p ↦ absR m p.1 (b p.2) acc) init).toNat =
      (init.toNat + (rots.map fun p ↦ if b p.2 then 2 ^ (m - p.1) else 0).sum) % 2 ^ m := by
  induction rots generalizing init with
  | nil => simp [Nat.mod_eq_of_lt init.isLt]
  | cons p tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hp := hord p (by simp)
    rw [ih (fun q hq ↦ hord q (by simp [hq]))]
    cases hb : b p.2 with
    | false => simp [absR_false]
    | true =>
      simp only [absR_true, BitVec.toNat_add, toNat_rotMask hp.1 hp.2, ↓reduceIte]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Modular unsigned integer formula for `DataChain.eval`. -/
theorem DataChain.toNat_eval {m : ℕ} (hm : 0 < m) (ch : DataChain m)
    (hord : ∀ p ∈ ch.rots, 1 ≤ p.1 ∧ p.1 ≤ m) (b : Fin m → Bool) :
    (ch.eval b).toNat =
      ((if b ch.hCtrl then 2 ^ (m - 1) else 0) +
        (ch.rots.map fun p ↦ if b p.2 then 2 ^ (m - p.1) else 0).sum) % 2 ^ m := by
  rw [DataChain.eval, foldl_absR_toNat ch.rots hord b, toNat_absH hm]

/-- Indicator Boolean vector `e_j : Fin m → Bool` that is `true` only at `j`. -/
def indicatorBits {m : ℕ} (j : Fin m) : Fin m → Bool :=
  fun k ↦ decide (k = j)

/-- Evaluating `indicatorBits j` at `k` yields `decide (k = j)`. -/
@[simp]
theorem indicatorBits_apply {m : ℕ} (j k : Fin m) : indicatorBits j k = decide (k = j) := by
  rfl

/-- Evaluating `qftTarget m i` on the indicator vector `indicatorBits j`. -/
theorem toNat_qftTarget_indicator {m : ℕ} (i j : Fin m) :
    (qftTarget m i (indicatorBits j)).toNat =
      if i.val ≤ j.val then 2 ^ (m - 1 - (j.val - i.val)) else 0 := by
  rw [toNat_qftTarget, Finset.sum_eq_single j]
  · simp [indicatorBits]
  · intro k _ hkj
    simp [indicatorBits, hkj]
  · intro hmem
    exact absurd (mem_univ j) hmem

private theorem sum_two_pow_range (r : ℕ) : ∑ k ∈ Finset.range r, 2 ^ k = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

private theorem sum_two_pow_lt {S : Finset ℕ} {m : ℕ} (hS : ∀ k ∈ S, k < m) :
    ∑ k ∈ S, 2 ^ k < 2 ^ m := by
  have hsub : S ⊆ Finset.range m := fun k hk ↦ Finset.mem_range.mpr (hS k hk)
  have hle : ∑ k ∈ S, 2 ^ k ≤ ∑ k ∈ Finset.range m, 2 ^ k :=
    Finset.sum_le_sum_of_subset hsub
  rw [sum_two_pow_range] at hle
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  omega

private theorem testBit_sum_two_pow (S : Finset ℕ) (r : ℕ) :
    (∑ k ∈ S, 2 ^ k).testBit r = decide (r ∈ S) := by
  let Slt := S.filter (fun k ↦ k < r)
  let Seq := S.filter (fun k ↦ k = r)
  let Sgt := S.filter (fun k ↦ r < k)
  have hsplit : ∑ k ∈ S, 2 ^ k =
      (∑ k ∈ Slt, 2 ^ k) + (∑ k ∈ Seq, 2 ^ k) + (∑ k ∈ Sgt, 2 ^ k) := by
    have h1 : ∑ k ∈ S, 2 ^ k = (∑ k ∈ S.filter (fun k ↦ k ≤ r), 2 ^ k) +
        ∑ k ∈ S.filter (fun k ↦ ¬ k ≤ r), 2 ^ k :=
      (Finset.sum_filter_add_sum_filter_not S (fun k ↦ k ≤ r) (fun k ↦ 2 ^ k)).symm
    have h2 : ∑ k ∈ S.filter (fun k ↦ k ≤ r), 2 ^ k =
        (∑ k ∈ (S.filter (fun k ↦ k ≤ r)).filter (fun k ↦ k < r), 2 ^ k) +
        ∑ k ∈ (S.filter (fun k ↦ k ≤ r)).filter (fun k ↦ ¬ k < r), 2 ^ k :=
      (Finset.sum_filter_add_sum_filter_not _ (fun k ↦ k < r) (fun k ↦ 2 ^ k)).symm
    have hlt_eq : (S.filter (fun k ↦ k ≤ r)).filter (fun k ↦ k < r) = Slt := by
      ext k; simp only [Slt, mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Nat.le_of_lt h2⟩, h2⟩⟩
    have heq_eq : (S.filter (fun k ↦ k ≤ r)).filter (fun k ↦ ¬ k < r) = Seq := by
      ext k; simp only [Seq, mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, le_antisymm h2 (Nat.not_lt.mp h3)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ le_rfl⟩, h2 ▸ lt_irrefl r⟩⟩
    have hgt_eq : S.filter (fun k ↦ ¬ k ≤ r) = Sgt := by
      ext k; simp only [Sgt, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_of_not_ge h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.not_le_of_gt h2⟩⟩
    rw [h1, h2, hlt_eq, heq_eq, hgt_eq]
  have hlow : ∑ k ∈ Slt, 2 ^ k < 2 ^ r :=
    sum_two_pow_lt (fun k hk ↦ (mem_filter.mp hk).2)
  have hmid : ∑ k ∈ Seq, 2 ^ k = (if r ∈ S then 1 else 0) * 2 ^ r := by
    by_cases hr : r ∈ S
    · have hseq : Seq = {r} := by
        ext k
        simp only [Seq, mem_filter, mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hr, h⟩⟩
      simp [hseq, hr]
    · have hseq : Seq = ∅ := by
        ext k
        simp only [Seq, mem_filter, notMem_empty, iff_false, not_and]
        intro hk hkr
        subst hkr
        exact hr hk
      simp [hseq, hr]
  have hhigh : ∃ q : ℕ, ∑ k ∈ Sgt, 2 ^ k = 2 ^ r * (2 * q) := by
    refine ⟨∑ k ∈ Sgt, 2 ^ (k - (r + 1)), ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : r < k := (mem_filter.mp hk).2
    have hexp : k = r + 1 + (k - (r + 1)) := by omega
    conv_lhs => rw [hexp, pow_add, pow_succ]
    ring
  rcases hhigh with ⟨q, hq⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, hsplit, hmid, hq]
  have h2r : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
  have htotal : (∑ k ∈ Slt, 2 ^ k) + (if r ∈ S then 1 else 0) * 2 ^ r + 2 ^ r * (2 * q) =
      (∑ k ∈ Slt, 2 ^ k) + 2 ^ r * ((if r ∈ S then 1 else 0) + 2 * q) := by
    ring
  rw [htotal, Nat.add_mul_div_left _ _ h2r, Nat.div_eq_of_lt hlow, zero_add]
  by_cases hr : r ∈ S <;> simp [hr]

/-- **Core Binary-Representation Uniqueness Theorem**:
for any data chain `ch : DataChain m` whose rotation orders are pairwise distinct and lie in
`{2, …, m}`, `ch.eval` matches `qftTarget m i` on all Boolean inputs iff:
1. the Hadamard gate takes input `b_i` (`ch.hCtrl = i`),
2. the set of rotation orders equals `{2, …, m - i}`, and
3. every `R_n` gate on the chain has control `b_{i + n - 1}`. -/
theorem DataChain.satisfies_qftTarget_iff_of_nodup {m : ℕ} (i : Fin m) (ch : DataChain m)
    (hbounds : ∀ p ∈ ch.rots, 2 ≤ p.1 ∧ p.1 ≤ m)
    (hnodup : (ch.rots.map Prod.fst).Nodup) :
    (∀ b : Fin m → Bool, ch.eval b = qftTarget m i b) ↔
      ch.hCtrl = i ∧
      (∀ n : ℕ, (∃ c, (n, c) ∈ ch.rots) ↔ 2 ≤ n ∧ n ≤ m - i.val) ∧
      (∀ n c, (n, c) ∈ ch.rots → c.val = i.val + n - 1) := by
  have hm : 0 < m := Fin.pos i
  have hord1 : ∀ p ∈ ch.rots, 1 ≤ p.1 ∧ p.1 ≤ m :=
    fun p hp ↦ ⟨by have := (hbounds p hp).1; omega, (hbounds p hp).2⟩
  -- For each Boolean input `b`, the active bit positions in `ch.eval b` form a Finset in `< m`.
  have hbits_active : ∀ (b : Fin m → Bool),
      ∃ S : Finset ℕ, (∀ k ∈ S, k < m) ∧
        (ch.eval b).toNat = ∑ k ∈ S, 2 ^ k ∧
        (∀ r : ℕ, r < m →
          (r ∈ S ↔
            (r = m - 1 ∧ b ch.hCtrl = true) ∨
            (∃ n c, (n, c) ∈ ch.rots ∧ r = m - n ∧ b c = true))) := by
    intro b
    let Srot : Finset ℕ := (ch.rots.filter (fun p ↦ b p.2)).map (fun p ↦ m - p.1) |>.toFinset
    let S : Finset ℕ := if b ch.hCtrl then insert (m - 1) Srot else Srot
    have hSrot_lt : ∀ k ∈ Srot, k < m - 1 := by
      intro k hk
      simp only [Srot, List.mem_toFinset, List.mem_map, List.mem_filter] at hk
      rcases hk with ⟨p, ⟨hp, _⟩, rfl⟩
      have hb := hbounds p hp
      omega
    have hS_lt : ∀ k ∈ S, k < m := by
      intro k hk
      by_cases hb0 : b ch.hCtrl
      · simp only [S, hb0, ↓reduceIte, mem_insert] at hk
        rcases hk with rfl | hk
        · omega
        · have := hSrot_lt k hk; omega
      · simp only [S, hb0, Bool.false_eq_true, ↓reduceIte] at hk
        have := hSrot_lt k hk; omega
    have hnodup_map : ((ch.rots.filter (fun p ↦ b p.2)).map (fun p ↦ m - p.1)).Nodup := by
      have hfilt_nodup : (ch.rots.filter (fun p ↦ b p.2)).Nodup :=
        (hnodup.of_map Prod.fst).sublist List.filter_sublist
      rw [List.nodup_map_iff_inj_on hfilt_nodup]
      intro p hp q hq heq
      have hp' := List.mem_filter.mp hp
      have hq' := List.mem_filter.mp hq
      have hbp := hbounds p hp'.1
      have hbq := hbounds q hq'.1
      have hfst : p.1 = q.1 := by omega
      have hpair : ∀ (l : List (ℕ × Fin m)), (l.map Prod.fst).Nodup →
          ∀ x y, x ∈ l → y ∈ l → x.1 = y.1 → x = y := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          intro x y hx hy hxy
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exfalso; exact hl.1 (by rw [hxy]; exact List.mem_map_of_mem hy')
          · exfalso; exact hl.1 (by rw [← hxy]; exact List.mem_map_of_mem hx')
          · exact ih hl.2 x y hx' hy' hxy
      exact hpair ch.rots hnodup p q hp'.1 hq'.1 hfst
    have hsum_rot : (ch.rots.map fun p ↦ if b p.2 then 2 ^ (m - p.1) else 0).sum =
        ∑ k ∈ Srot, 2 ^ k := by
      have h1 : (ch.rots.map fun p ↦ if b p.2 then 2 ^ (m - p.1) else 0).sum =
          ((ch.rots.filter (fun p ↦ b p.2)).map (fun p ↦ 2 ^ (m - p.1))).sum := by
        clear hnodup_map hS_lt hSrot_lt
        induction ch.rots with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases hb : b a.2 <;> simp [ih]
      rw [h1]
      have h2 : ((ch.rots.filter (fun p ↦ b p.2)).map (fun p ↦ 2 ^ (m - p.1))).sum =
          (((ch.rots.filter (fun p ↦ b p.2)).map (fun p ↦ m - p.1)).map (2 ^ ·)).sum := by
        rw [List.map_map]
        rfl
      rw [h2, ← List.sum_toFinset _ hnodup_map]
    have hsum_all : (if b ch.hCtrl then 2 ^ (m - 1) else 0) +
        (ch.rots.map fun p ↦ if b p.2 then 2 ^ (m - p.1) else 0).sum =
        ∑ k ∈ S, 2 ^ k := by
      rw [hsum_rot]
      by_cases hb0 : b ch.hCtrl
      · have hnotmem : m - 1 ∉ Srot := fun h ↦ by have := hSrot_lt (m - 1) h; omega
        simp [S, hb0, Finset.sum_insert hnotmem]
      · simp [S, hb0]
    refine ⟨S, hS_lt, ?_, ?_⟩
    · rw [DataChain.toNat_eval hm ch hord1 b, hsum_all, Nat.mod_eq_of_lt (sum_two_pow_lt hS_lt)]
    · intro r _
      by_cases hb0 : b ch.hCtrl
      · simp only [S, hb0, ↓reduceIte, mem_insert, Srot, List.mem_toFinset, List.mem_map,
          List.mem_filter, Prod.exists, and_true]
        constructor
        · rintro (rfl | ⟨n, c, ⟨hmem, hbc⟩, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨n, c, hmem, rfl, hbc⟩
        · rintro (rfl | ⟨n, c, hmem, rfl, hbc⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨n, c, ⟨hmem, hbc⟩, rfl⟩
      · simp only [S, hb0, Bool.false_eq_true, ↓reduceIte, Srot, List.mem_toFinset, List.mem_map,
          List.mem_filter, Prod.exists, and_false, false_or]
        constructor
        · rintro ⟨n, c, ⟨hmem, hbc⟩, rfl⟩
          exact ⟨n, c, hmem, rfl, hbc⟩
        · rintro ⟨n, c, hmem, rfl, hbc⟩
          exact ⟨n, c, ⟨hmem, hbc⟩, rfl⟩
  constructor
  · intro hsat
    -- Evaluate `hsat` on indicator vectors `indicatorBits j` and compare bits via `testBit`.
    have hbit_eq : ∀ (j : Fin m) (r : ℕ), r < m →
        (((r = m - 1 ∧ ch.hCtrl = j) ∨ (∃ n, (n, j) ∈ ch.rots ∧ r = m - n)) ↔
          (i.val ≤ r ∧ i.val + (m - 1 - r) = j.val)) := by
      intro j r hr
      rcases hbits_active (indicatorBits j) with ⟨S, _, hsum, hmem⟩
      have heq := congrArg (fun v : BitVec m ↦ v.getLsbD r) (hsat (indicatorBits j))
      have hlsb : (ch.eval (indicatorBits j)).getLsbD r =
          (ch.eval (indicatorBits j)).toNat.testBit r := rfl
      rw [hlsb, hsum, testBit_sum_two_pow,
        getLsbD_qftTarget m i (indicatorBits j) r hr] at heq
      have hmem_r : r ∈ S ↔
          (r = m - 1 ∧ ch.hCtrl = j) ∨ (∃ n, (n, j) ∈ ch.rots ∧ r = m - n) := by
        rw [hmem r hr]
        simp only [indicatorBits, decide_eq_true_eq]
        constructor
        · rintro (h | ⟨n, c, hnc, hrn, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨n, hnc, hrn⟩
        · rintro (h | ⟨n, hnj, hrn⟩)
          · exact Or.inl h
          · exact Or.inr ⟨n, j, hnj, hrn, rfl⟩
      rw [← hmem_r]
      have hbool : (decide (r ∈ S) = true) ↔ (r ∈ S) := decide_eq_true_iff
      rw [← hbool, heq]
      split_ifs with hir
      · simp only [indicatorBits, decide_eq_true_eq, Fin.ext_iff, hir, true_and]
      · simp [hir]
    have hhCtrl : ch.hCtrl = i := by
      have h := (hbit_eq i (m - 1) (by omega)).mpr ⟨by omega, by omega⟩
      rcases h with ⟨_, hc⟩ | ⟨n, hni, hmn⟩
      · exact hc
      · have hb := hbounds (n, i) hni; omega
    have hrot_ctrl : ∀ n c, (n, c) ∈ ch.rots → c.val = i.val + n - 1 ∧ n ≤ m - i.val := by
      intro n c hnc
      have hb := hbounds (n, c) hnc
      have h := (hbit_eq c (m - n) (by omega)).mp (Or.inr ⟨n, hnc, rfl⟩)
      omega
    refine ⟨hhCtrl, ?_, fun n c hnc ↦ (hrot_ctrl n c hnc).1⟩
    intro n
    constructor
    · rintro ⟨c, hnc⟩
      exact ⟨(hbounds (n, c) hnc).1, (hrot_ctrl n c hnc).2⟩
    · rintro ⟨hn2, hni⟩
      let j : Fin m := ⟨i.val + n - 1, by omega⟩
      have h := (hbit_eq j (m - n) (by omega)).mpr ⟨by omega, by dsimp [j]; omega⟩
      rcases h with ⟨hmn, _⟩ | ⟨n', hn'j, hmn⟩
      · omega
      · have hb' := hbounds (n', j) hn'j
        have hnn' : n' = n := by omega
        subst hnn'
        exact ⟨j, hn'j⟩
  · rintro ⟨hhCtrl, hset, hctrl⟩ b
    rcases hbits_active b with ⟨S, _, hsum, hmem⟩
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    have hlsb : (ch.eval b).getLsbD r = (ch.eval b).toNat.testBit r := rfl
    rw [hlsb, hsum, testBit_sum_two_pow,
      getLsbD_qftTarget m i b r hr]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hmem r hr]
    by_cases hir : i.val ≤ r
    · simp only [hir, ↓reduceDIte]
      by_cases htop : r = m - 1
      · subst htop
        have hidx : (⟨i.val + (m - 1 - (m - 1)), by omega⟩ : Fin m) = i := by
          ext; dsimp only; omega
        rw [hidx, hhCtrl]
        constructor
        · rintro (⟨_, hbi⟩ | ⟨n, c, hnc, hmn, _⟩)
          · exact hbi
          · have hb := hbounds (n, c) hnc; omega
        · intro hbi
          exact Or.inl ⟨rfl, hbi⟩
      · let n := m - r
        have hn2 : 2 ≤ n := by omega
        have hni : n ≤ m - i.val := by omega
        rcases (hset n).mpr ⟨hn2, hni⟩ with ⟨c₀, hc₀⟩
        have hc₀val : c₀.val = i.val + (m - 1 - r) := by
          have := hctrl n c₀ hc₀
          omega
        have hc₀eq : c₀ = ⟨i.val + (m - 1 - r), by omega⟩ := Fin.ext hc₀val
        constructor
        · rintro (⟨h1, _⟩ | ⟨n', c', hnc', hrn', hbc'⟩)
          · exact absurd h1 htop
          · have hb' := hbounds (n', c') hnc'
            have hnn' : n' = n := by omega
            subst hnn'
            have hc'eq : c' = ⟨i.val + (m - 1 - r), by omega⟩ :=
              Fin.ext (by have := hctrl n c' hnc'; omega)
            rw [← hc'eq]
            exact hbc'
        · intro hbc
          refine Or.inr ⟨n, c₀, hc₀, by omega, ?_⟩
          rw [hc₀eq]
          exact hbc
    · simp only [hir, ↓reduceDIte, Bool.false_eq_true, iff_false]
      rintro (⟨rfl, _⟩ | ⟨n, c, hnc, rfl, _⟩)
      · exact hir (by omega)
      · have hle := ((hset n).mp ⟨c, hnc⟩).2
        exact hir (by omega)

/-- **Multiset Basis Characterization**:
for ANY `DataChain m` (even with repeated `R_n` orders!), `ch.eval` matches `qftTarget m i` on
all `2^m` Boolean inputs iff it matches `qftTarget m i` on the `m` indicator vectors
`indicatorBits j`. -/
theorem DataChain.satisfies_qftTarget_iff_indicator {m : ℕ} (i : Fin m) (ch : DataChain m)
    (hord : ∀ p ∈ ch.rots, 1 ≤ p.1 ∧ p.1 ≤ m) :
    (∀ b : Fin m → Bool, ch.eval b = qftTarget m i b) ↔
      ∀ j : Fin m, ch.eval (indicatorBits j) = qftTarget m i (indicatorBits j) := by
  have hm : 0 < m := Fin.pos i
  constructor
  · intro h j
    exact h (indicatorBits j)
  · intro hind b
    apply BitVec.eq_of_toNat_eq
    have hch_lin : (ch.eval b).toNat =
        (∑ j : Fin m, if b j then (ch.eval (indicatorBits j)).toNat else 0) % 2 ^ m := by
      have hdecomp : ∀ (l : List (ℕ × Fin m)),
          (l.map fun p ↦ if b p.2 then 2 ^ (m - p.1) else 0).sum =
            ∑ j : Fin m, if b j then
              (l.map fun p ↦ if indicatorBits j p.2 then 2 ^ (m - p.1) else 0).sum else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          have hsingle : (if b p.2 then 2 ^ (m - p.1) else 0) =
              ∑ j : Fin m, if b j then
                (if indicatorBits j p.2 then 2 ^ (m - p.1) else 0) else 0 := by
            rw [Finset.sum_eq_single p.2]
            · simp [indicatorBits]
            · intro j _ hjp
              simp [indicatorBits, hjp.symm]
            · intro hmem; exact absurd (mem_univ _) hmem
          rw [hsingle, ← Finset.sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> omega
      have hhead : (if b ch.hCtrl then 2 ^ (m - 1) else 0) =
          ∑ j : Fin m, if b j then
            (if indicatorBits j ch.hCtrl then 2 ^ (m - 1) else 0) else 0 := by
        rw [Finset.sum_eq_single ch.hCtrl]
        · simp [indicatorBits]
        · intro j _ hjc
          simp [indicatorBits, hjc.symm]
        · intro hmem; exact absurd (mem_univ _) hmem
      have hsum_mod : (∑ j : Fin m, if b j then (ch.eval (indicatorBits j)).toNat else 0) % 2 ^ m =
          (∑ j : Fin m, if b j then
            ((if indicatorBits j ch.hCtrl then 2 ^ (m - 1) else 0) +
              (ch.rots.map fun p ↦ if indicatorBits j p.2 then 2 ^ (m - p.1) else 0).sum)
            else 0) % 2 ^ m := by
        have hstep (s : Finset (Fin m)) :
            (∑ j ∈ s, if b j then (ch.eval (indicatorBits j)).toNat else 0) % 2 ^ m =
            (∑ j ∈ s, if b j then
              ((if indicatorBits j ch.hCtrl then 2 ^ (m - 1) else 0) +
                (ch.rots.map fun p ↦ if indicatorBits j p.2 then 2 ^ (m - p.1) else 0).sum)
              else 0) % 2 ^ m := by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih]
            by_cases hba : b a
            · simp only [hba, ↓reduceIte, DataChain.toNat_eval hm ch hord (indicatorBits a),
                Nat.mod_mod, ← Nat.add_mod]
            · simp only [hba, Bool.false_eq_true, ↓reduceIte, zero_add, Nat.zero_mod, Nat.mod_mod]
        exact hstep univ
      rw [hsum_mod, DataChain.toNat_eval hm ch hord b, hhead, hdecomp ch.rots,
        ← Finset.sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> omega
    have htar_lin : (qftTarget m i b).toNat =
        (∑ j : Fin m, if b j then (qftTarget m i (indicatorBits j)).toNat else 0) % 2 ^ m := by
      have heq : (qftTarget m i b).toNat =
          ∑ j : Fin m, if b j then (qftTarget m i (indicatorBits j)).toNat else 0 := by
        rw [toNat_qftTarget]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [toNat_qftTarget_indicator]
        by_cases hij : i.val ≤ j.val <;> cases b j <;> simp [hij]
      rw [← heq, Nat.mod_eq_of_lt (qftTarget m i b).isLt]
    rw [hch_lin, htar_lin]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · exact congrArg BitVec.toNat (hind j)
    · rfl

/-! ### Building Concrete Netlists from Chains -/

private def chainGateCount {m : ℕ} (ch : DataChain m) : ℕ :=
  1 + ch.rots.length

private def prefixOffset {m : ℕ} (chains : Fin m → DataChain m) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < i), chainGateCount (chains j)

private theorem prefixOffset_mono {m : ℕ} (chains : Fin m → DataChain m) {a b : ℕ} (hab : a ≤ b) :
    prefixOffset chains a ≤ prefixOffset chains b := by
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  omega

private theorem prefixOffset_succ {m : ℕ} (chains : Fin m → DataChain m) (i : Fin m) :
    prefixOffset chains (i.val + 1) = prefixOffset chains i.val + chainGateCount (chains i) := by
  have hfilter : univ.filter (fun j : Fin m ↦ j.val < i.val + 1) =
      insert i (univ.filter (fun j : Fin m ↦ j.val < i.val)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ univ.filter (fun j : Fin m ↦ j.val < i.val) := by
    simp
  rw [prefixOffset, hfilter, Finset.sum_insert hnotmem, Nat.add_comm]
  rfl

/-- Construct a concrete acyclic `QFTNetlist m` implementing one `DataChain m` per output qubit
`i : Fin m` (each chain consists of one `H` gate followed by its sequence of `R_n` gates). -/
noncomputable def QFTNetlist.ofChains {m : ℕ} (chains : Fin m → DataChain m) : QFTNetlist m where
  numGates := prefixOffset chains m
  gates k :=
    if h : ∃ i : Fin m, prefixOffset chains i.val ≤ k.val ∧
        k.val < prefixOffset chains (i.val + 1) then
      let i := Classical.choose h
      have hi : prefixOffset chains i.val ≤ k.val ∧ k.val < prefixOffset chains (i.val + 1) :=
        Classical.choose_spec h
      if h0 : k.val = prefixOffset chains i.val then
        .hadamard (.input (chains i).hCtrl)
      else
        have hidx : k.val - prefixOffset chains i.val - 1 < (chains i).rots.length := by
          have := prefixOffset_succ chains i
          simp only [chainGateCount] at this
          omega
        let p := (chains i).rots[k.val - prefixOffset chains i.val - 1]'hidx
        .rot p.1 (.input p.2) (.gate ⟨k.val - 1, by omega⟩)
    else
      .hadamard (.input ⟨0, by
        by_contra hm0
        have hmz : m = 0 := by omega
        subst hmz
        have h0 : prefixOffset chains 0 = 0 := by simp [prefixOffset]
        exact absurd k.isLt (by omega)⟩)
  outputs i :=
    .gate ⟨prefixOffset chains (i.val + 1) - 1, by
      have h1 := prefixOffset_succ chains i
      have h2 := prefixOffset_mono chains (show i.val + 1 ≤ m by omega)
      simp only [chainGateCount] at h1
      omega⟩

private theorem exists_chain_block {m : ℕ} (chains : Fin m → DataChain m) (k : ℕ)
    (hk : k < prefixOffset chains m) :
    ∃! i : Fin m, prefixOffset chains i.val ≤ k ∧ k < prefixOffset chains (i.val + 1) := by
  have hex : ∀ r ≤ m, k < prefixOffset chains r →
      ∃ i : Fin m, i.val < r ∧ prefixOffset chains i.val ≤ k ∧
        k < prefixOffset chains (i.val + 1) := by
    intro r hr hkr
    induction r with
    | zero =>
      have h0 : prefixOffset chains 0 = 0 := by simp [prefixOffset]
      omega
    | succ r ih =>
      by_cases hlt : k < prefixOffset chains r
      · rcases ih (by omega) hlt with ⟨i, hir, h1, h2⟩
        exact ⟨i, by omega, h1, h2⟩
      · exact ⟨⟨r, hr⟩, by dsimp only; omega, by dsimp only; omega, hkr⟩
  rcases hex m le_rfl hk with ⟨i, _, hi1, hi2⟩
  refine ⟨i, ⟨hi1, hi2⟩, fun j ⟨hj1, hj2⟩ ↦ ?_⟩
  by_contra hji
  rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun h ↦ hji (Fin.ext h)) with hlt | hgt
  · have hmono := prefixOffset_mono chains (Nat.succ_le_of_lt hlt)
    exact Nat.lt_irrefl k (hj2.trans_le (hmono.trans hi1))
  · have hmono := prefixOffset_mono chains (Nat.succ_le_of_lt hgt)
    exact Nat.lt_irrefl k (hi2.trans_le (hmono.trans hj1))

/-- `QFTNetlist.ofChains chains` is well-typed whenever all rotation orders lie in `{2, …, m}`. -/
theorem QFTNetlist.ofChains_wellTyped {m : ℕ} (chains : Fin m → DataChain m)
    (hbounds : ∀ i p, p ∈ (chains i).rots → 2 ≤ p.1 ∧ p.1 ≤ m) :
    NetlistWellTyped (QFTNetlist.ofChains chains) := by
  refine ⟨fun k ↦ ?_, fun i ↦ rfl⟩
  dsimp only [QFTNetlist.ofChains]
  rcases exists_chain_block chains k.val k.isLt with ⟨i₀, hi₀, _⟩
  have hex : ∃ i : Fin m, prefixOffset chains i.val ≤ k.val ∧
      k.val < prefixOffset chains (i.val + 1) := ⟨i₀, hi₀⟩
  simp only [hex, ↓reduceDIte]
  split_ifs with h0
  · trivial
  · exact hbounds _ _ (List.getElem_mem _)

/-- Tracing output `i` of `QFTNetlist.ofChains chains` recovers `chains i` identically. -/
theorem extractOutputChain_ofChains {m : ℕ} (chains : Fin m → DataChain m)
    (hbounds : ∀ i p, p ∈ (chains i).rots → 2 ≤ p.1 ∧ p.1 ≤ m) (i : Fin m) :
    extractOutputChain (QFTNetlist.ofChains chains)
      (QFTNetlist.ofChains_wellTyped chains hbounds) i = chains i := by
  have hwt := QFTNetlist.ofChains_wellTyped chains hbounds
  have hstep : ∀ (t : ℕ) (ht : t ≤ (chains i).rots.length),
      extractGateChain (QFTNetlist.ofChains chains) hwt
        ⟨prefixOffset chains i.val + t, by
          change prefixOffset chains i.val + t < prefixOffset chains m
          have h1 := prefixOffset_succ chains i
          have h2 := prefixOffset_mono chains (show i.val + 1 ≤ m by omega)
          simp only [chainGateCount] at h1
          omega⟩ =
      ⟨(chains i).hCtrl, (chains i).rots.take t⟩ := by
    intro t ht
    induction t with
    | zero =>
      have hlt0 : prefixOffset chains i.val + 0 < (QFTNetlist.ofChains chains).numGates := by
        change prefixOffset chains i.val + 0 < prefixOffset chains m
        have h1 := prefixOffset_succ chains i
        have h2 := prefixOffset_mono chains (show i.val + 1 ≤ m by omega)
        simp only [chainGateCount] at h1
        omega
      have hi_blk : prefixOffset chains i.val ≤ prefixOffset chains i.val + 0 ∧
          prefixOffset chains i.val + 0 < prefixOffset chains (i.val + 1) := by
        have := prefixOffset_succ chains i
        simp only [chainGateCount] at this
        omega
      have hex : ∃ j : Fin m, prefixOffset chains j.val ≤ prefixOffset chains i.val + 0 ∧
          prefixOffset chains i.val + 0 < prefixOffset chains (j.val + 1) := ⟨i, hi_blk⟩
      rcases exists_chain_block chains (prefixOffset chains i.val + 0) hlt0 with ⟨j₀, _, huniq⟩
      have hch : Classical.choose hex = i :=
        (huniq _ (Classical.choose_spec hex)).trans (huniq i hi_blk).symm
      have hgate : (QFTNetlist.ofChains chains).gates ⟨prefixOffset chains i.val + 0, hlt0⟩ =
          .hadamard (.input (chains i).hCtrl) := by
        dsimp only [QFTNetlist.ofChains]
        simp only [hex, ↓reduceDIte, hch]
        simp
      rw [extractGateChain_hadamard _ hwt _ _ hgate, List.take_zero]
    | succ t ih =>
      have hltS : prefixOffset chains i.val + (t + 1) < (QFTNetlist.ofChains chains).numGates := by
        change prefixOffset chains i.val + (t + 1) < prefixOffset chains m
        have h1 := prefixOffset_succ chains i
        have h2 := prefixOffset_mono chains (show i.val + 1 ≤ m by omega)
        simp only [chainGateCount] at h1
        omega
      have hblk : prefixOffset chains i.val ≤ prefixOffset chains i.val + (t + 1) ∧
          prefixOffset chains i.val + (t + 1) < prefixOffset chains (i.val + 1) := by
        have := prefixOffset_succ chains i
        simp only [chainGateCount] at this
        omega
      have hex : ∃ j : Fin m, prefixOffset chains j.val ≤ prefixOffset chains i.val + (t + 1) ∧
          prefixOffset chains i.val + (t + 1) < prefixOffset chains (j.val + 1) := ⟨i, hblk⟩
      rcases exists_chain_block chains (prefixOffset chains i.val + (t + 1)) hltS with
        ⟨j₀, _, huniq⟩
      have hch : Classical.choose hex = i :=
        (huniq _ (Classical.choose_spec hex)).trans (huniq i hblk).symm
      have hgate : (QFTNetlist.ofChains chains).gates ⟨prefixOffset chains i.val + (t + 1), hltS⟩ =
          .rot ((chains i).rots[t]'(by omega)).1 (.input ((chains i).rots[t]'(by omega)).2)
            (.gate ⟨prefixOffset chains i.val + t, by dsimp only; omega⟩) := by
        dsimp only [QFTNetlist.ofChains]
        simp only [hex, ↓reduceDIte, hch]
        have hne : prefixOffset chains i.val + (t + 1) ≠ prefixOffset chains i.val := by omega
        simp only [hne, ↓reduceDIte]
        have hidx_eq : prefixOffset chains i.val + (t + 1) - prefixOffset chains i.val - 1 = t := by
          omega
        have hprev_eq : (⟨prefixOffset chains i.val + (t + 1) - 1, by omega⟩ :
            Fin (prefixOffset chains i.val + (t + 1))) =
            ⟨prefixOffset chains i.val + t, by omega⟩ := by
          ext; dsimp only; omega
        simp only [hidx_eq, hprev_eq]
      rw [extractGateChain_rot _ hwt _ _ _ _ hgate]
      dsimp only
      have hih := ih (by omega)
      rw [hih, List.take_succ_eq_append_getElem (by omega : t < (chains i).rots.length)]
  have hlen := hstep (chains i).rots.length le_rfl
  rw [List.take_length] at hlen
  have hidx_eq : prefixOffset chains (i.val + 1) - 1 =
      prefixOffset chains i.val + (chains i).rots.length := by
    have := prefixOffset_succ chains i
    simp only [chainGateCount] at this
    omega
  have hout : (QFTNetlist.ofChains chains).outputs i =
      .gate ⟨prefixOffset chains i.val + (chains i).rots.length, by
        change prefixOffset chains i.val + (chains i).rots.length < prefixOffset chains m
        have h1 := prefixOffset_succ chains i
        have h2 := prefixOffset_mono chains (show i.val + 1 ≤ m by omega)
        simp only [chainGateCount] at h1
        omega⟩ := by
    dsimp only [QFTNetlist.ofChains]
    congr 1
    exact Fin.ext hidx_eq
  rw [extractOutputChain_gate _ hwt i _ hout]
  exact hlen

/-- Canonical QFT `DataChain m` for qubit `i : Fin m`:
`H(b_i)` followed by `R_2(b_{i+1}), …, R_{m - i}(b_{m-1})`. -/
def canonicalQFTChain (m : ℕ) (i : Fin m) : DataChain m where
  hCtrl := i
  rots := (List.finRange m).filterMap fun j ↦
    if i.val < j.val then some (j.val - i.val + 1, j) else none

/-- Canonical `m`-qubit abstracted QFT netlist (`main.tex:386-398`, Figure 1(d)). -/
noncomputable def qftNetlist (m : ℕ) : QFTNetlist m :=
  QFTNetlist.ofChains (canonicalQFTChain m)

/-- Every rotation gate in `canonicalQFTChain m i` has order `2 ≤ n ≤ m`. -/
theorem canonicalQFTChain_bounds (m : ℕ) (i : Fin m) :
    ∀ p ∈ (canonicalQFTChain m i).rots, 2 ≤ p.1 ∧ p.1 ≤ m := by
  intro p hp
  simp only [canonicalQFTChain, List.mem_filterMap] at hp
  rcases hp with ⟨j, _, hj⟩
  split_ifs at hj with hlt
  simp only [Option.some.injEq] at hj
  subst hj
  omega

/-- The rotation orders along `canonicalQFTChain m i` are pairwise distinct. -/
theorem canonicalQFTChain_nodup (m : ℕ) (i : Fin m) :
    ((canonicalQFTChain m i).rots.map Prod.fst).Nodup := by
  have hmem : ∀ l : List (Fin m), l.Nodup →
      ((l.filterMap fun j : Fin m ↦
        if i.val < j.val then some (j.val - i.val + 1, j) else none).map Prod.fst).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      simp only [List.filterMap_cons]
      split_ifs with hlt
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2⟩
        intro hmem'
        simp only [List.mem_map, List.mem_filterMap, Prod.exists] at hmem'
        rcases hmem' with ⟨n, c, ⟨j, hjtl, hj⟩, hn⟩
        split_ifs at hj with hjlt
        simp only [Option.some.injEq, Prod.mk.injEq] at hj
        have haj : a = j := Fin.ext (by omega)
        exact hl.1 (haj ▸ hjtl)
      · exact ih hl.2
  exact hmem (List.finRange m) (List.nodup_finRange m)

/-- The canonical `m`-qubit abstracted QFT netlist is statically well-typed. -/
theorem qftNetlist_wellTyped (m : ℕ) : NetlistWellTyped (qftNetlist m) :=
  QFTNetlist.ofChains_wellTyped (canonicalQFTChain m) (canonicalQFTChain_bounds m)

/-- Tracing output `i` of `qftNetlist m` recovers `canonicalQFTChain m i`. -/
theorem extractOutputChain_qftNetlist (m : ℕ) (hwt : NetlistWellTyped (qftNetlist m)) (i : Fin m) :
    extractOutputChain (qftNetlist m) hwt i = canonicalQFTChain m i :=
  extractOutputChain_ofChains (canonicalQFTChain m) (canonicalQFTChain_bounds m) i

/-- The canonical `m`-qubit abstracted QFT netlist satisfies Property 1. -/
theorem qftNetlist_satisfiesProperty1 (m : ℕ) :
    SatisfiesProperty1 (evalNetlistWT (qftNetlist m) (qftNetlist_wellTyped m)) := by
  rw [satisfiesProperty1_iff]
  intro b i
  rw [evalNetlistWT_eq_extractOutputChain, extractOutputChain_qftNetlist]
  have hiff := (DataChain.satisfies_qftTarget_iff_of_nodup i (canonicalQFTChain m i)
    (canonicalQFTChain_bounds m i) (canonicalQFTChain_nodup m i)).mpr
  refine hiff ⟨rfl, ?_, ?_⟩ b
  · intro n
    simp only [canonicalQFTChain, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨c, j, hj⟩
      split_ifs at hj with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      omega
    · rintro ⟨hn2, hni⟩
      let j : Fin m := ⟨i.val + n - 1, by omega⟩
      refine ⟨j, j, ?_⟩
      have hlt : i.val < j.val := by dsimp [j]; omega
      simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
      dsimp [j]
      omega
  · intro n c hnc
    simp only [canonicalQFTChain, List.mem_filterMap, List.mem_finRange, true_and] at hnc
    rcases hnc with ⟨j, hj⟩
    split_ifs at hj with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, rfl⟩
    omega

end Papers.arxiv_2301_00737
