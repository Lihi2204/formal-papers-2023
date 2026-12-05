module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuheng Su, Zhili Chen, "Secure and
   Scalable Circuit-based Protocol for Multi-Party Private Set Intersection", arXiv:2309.07406,
   https://arxiv.org/abs/2309.07406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Ring.BooleanRing
public import Papers.arxiv_2309_07406.Defs
import CslibFrontier.Languages.Probabilistic.Vector
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Multi-Party Bitwise-AND (mBWA) Circuit and Delegated Semi-Honest MPC Security

This module formalizes Section 2.4 (Secret Sharing), Section 3 and Figure 2 (Multi-party
Bitwise-AND Protocol, `mBWA`), and the 2-server delegated MPC security architecture shared by
`mBWA` and `mSCS` in `arXiv:2309.07406`.

## Main definitions

* `Papers.arxiv_2309_07406.setBitVector`: characteristic bit-vector of length `2 ^ σ` for a
  party's input set `S : Finset (BitString σ)`.
* `Papers.arxiv_2309_07406.mbwaCircuit`: XOR–AND Boolean circuit over
  `Cslib.Crypto.Garbling.HalfGates.signature` reconstructing `m` secret-shared bit-vectors via
  `m * 2 ^ σ` XOR gates and computing their bitwise AND via `(m - 1) * 2 ^ σ` AND gates.
* `Papers.arxiv_2309_07406.twoPCSpec`, `twoPCWorld`, `delegatedProtocol`, `delegatedSim`:
  genuine `Cslib.Crypto.Protocols.MPC.Protocol` modeling `m`-party additive secret sharing to
  computing servers `P₁` (`0`) and `P₂` (`1`) followed by ideal 2PC reconstruction and evaluation.

## Main results

* `Papers.arxiv_2309_07406.eval_mbwaCircuit_eq_true`: exact correctness of `mbwaCircuit` on
  additive XOR shares of `m` input sets.
* `Papers.arxiv_2309_07406.xorCount_mbwaCircuit`,
  `Papers.arxiv_2309_07406.andCount_mbwaCircuit`: exact gate counts `m * 2 ^ σ` XOR gates and
  `(m - 1) * 2 ^ σ` AND gates (Section 3, L632, L652).
* `Papers.arxiv_2309_07406.card_slot_mbwaCircuit`: exact Half-Gates ciphertext count
  `2 * ((m - 1) * 2 ^ σ)` via `Cslib.Crypto.Garbling.HalfGates.card_slot` (Section 2.3, L590).
* `Papers.arxiv_2309_07406.twoPartyAdditiveShare_private`: 2-out-of-2 additive sharing privacy
  via `Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme`.
* `Papers.arxiv_2309_07406.delegatedProtocol_private_nonColluding`: perfect semi-honest
  privacy of the 2-server delegated protocol against every coalition not containing both `P₁`
  and `P₂`, with corollary `perfectSemiHonestPrivateLe_one_delegatedProtocol`.
-/

public section

namespace Papers.arxiv_2309_07406

open Cslib Cslib.Circuits Cslib.Crypto.Garbling Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing

/-! ### Bit-vector set representation and XOR–AND gate weights (`HalfGates.signature`) -/

/-- Characteristic bit-vector of length `2 ^ σ` for an input set `S : Finset (BitString σ)`
(Figure 2, Preparation). -/
def setBitVector {σ : ℕ} (S : Finset (BitString σ)) : BitString (2 ^ σ) :=
  fun idx => decide ((bitStringEquivFin σ).symm idx ∈ S)

/-- Reading `setBitVector S` at the encoding of `x` tests membership `x ∈ S`. -/
@[simp]
theorem setBitVector_apply_equiv {σ : ℕ} (S : Finset (BitString σ)) (x : BitString σ) :
    setBitVector S (bitStringEquivFin σ x) = decide (x ∈ S) := by
  simp only [setBitVector, Equiv.symm_apply_apply]

/-- XOR-gate weight on `HalfGates.signature`. -/
def hgXorCost : HalfGates.Op → ℕ
  | .xor => 1
  | .and => 0

/-- AND-gate weight on `HalfGates.signature`. -/
def hgAndCost : HalfGates.Op → ℕ
  | .xor => 0
  | .and => 1

/-- `hgXorCost .xor = 1`. -/
@[simp] theorem hgXorCost_xor : hgXorCost .xor = 1 := by rfl

/-- `hgXorCost .and = 0`. -/
@[simp] theorem hgXorCost_and : hgXorCost .and = 0 := by rfl

/-- `hgAndCost .xor = 0`. -/
@[simp] theorem hgAndCost_xor : hgAndCost .xor = 0 := by rfl

/-- `hgAndCost .and = 1`. -/
@[simp] theorem hgAndCost_and : hgAndCost .and = 1 := by rfl

/-- The `hgAndCost` of any `HalfGates` circuit equals the number of `.and` gates in its program. -/
theorem cost_hgAndCost_eq_card_and {n o : ℕ} (C : Circuit HalfGates.signature n o) :
    C.program.cost hgAndCost =
      (Finset.univ.filter fun g : Fin C.size => HalfGates.op C g = .and).card := by
  rw [Program.cost_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  cases h : (C.program.lines g).op <;> simp [HalfGates.op, h]

/-! ### Multi-party Bitwise-AND (`mBWA`) circuit (Section 3, Figure 2) -/

/-- Single binary XOR gate in `HalfGates.signature`. -/
def hgXor2Circuit : Circuit HalfGates.signature 2 1 :=
  Circuit.oneGate (σ := HalfGates.signature) .xor id

/-- Single binary AND gate in `HalfGates.signature`. -/
def hgAnd2Circuit : Circuit HalfGates.signature 2 1 :=
  Circuit.oneGate (σ := HalfGates.signature) .and id

/-- Evaluating `hgXor2Circuit` returns `x 0 + x 1` (Boolean XOR). -/
@[simp]
theorem eval_hgXor2Circuit (x : BitString 2) (j : Fin 1) :
    hgXor2Circuit.eval HalfGates.interpretation x j = x 0 + x 1 := by
  simp only [hgXor2Circuit, Circuit.eval_oneGate, HalfGates.interpretation, id_eq]

/-- Evaluating `hgAnd2Circuit` returns `x 0 * x 1` (Boolean AND). -/
@[simp]
theorem eval_hgAnd2Circuit (x : BitString 2) (j : Fin 1) :
    hgAnd2Circuit.eval HalfGates.interpretation x j = x 0 * x 1 := by
  simp only [hgAnd2Circuit, Circuit.eval_oneGate, HalfGates.interpretation, id_eq]

/-- `(k + 1)`-ary AND-fold circuit in `HalfGates.signature` using `k` AND gates and `0` XOR
gates. -/
def hgAndFoldCircuit : (k : ℕ) → Circuit HalfGates.signature (k + 1) 1
  | 0 => Circuit.id HalfGates.signature 1
  | k + 1 =>
    let sel : Fin (1 + (k + 1)) → Fin (k + 2) := Fin.addCases (fun _ => 0) Fin.succ
    hgAnd2Circuit.comp (((Circuit.id HalfGates.signature 1).parallel (hgAndFoldCircuit k)).comp
      (Circuit.wiring HalfGates.signature sel))

/-- `hgAndFoldCircuit k` evaluates to `true` iff every input bit is `true`. -/
theorem eval_hgAndFoldCircuit_eq_true :
    {k : ℕ} → (x : BitString (k + 1)) →
      ((hgAndFoldCircuit k).eval HalfGates.interpretation x 0 = true ↔
        ∀ i : Fin (k + 1), x i = true)
  | 0, x => by
    simp only [hgAndFoldCircuit, Circuit.eval_wiring, Function.comp_apply, id_eq]
    exact ⟨fun h i => by fin_cases i; exact h, fun h => h 0⟩
  | k + 1, x => by
    have ih := eval_hgAndFoldCircuit_eq_true (k := k) (x ∘ Fin.succ)
    simp only [hgAndFoldCircuit, Circuit.eval_comp, eval_hgAnd2Circuit, Circuit.eval_parallel,
      Circuit.eval_wiring]
    let sel : Fin (1 + (k + 1)) → Fin (k + 2) :=
      Fin.addCases (fun _ : Fin 1 => (0 : Fin (k + 2))) Fin.succ
    have h0 : Fin.append (((x ∘ sel) ∘ Fin.castAdd (k + 1)) ∘ id)
        ((hgAndFoldCircuit k).eval HalfGates.interpretation
          ((x ∘ sel) ∘ Fin.natAdd 1)) 0 = x 0 := by
      rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from Fin.ext rfl, Fin.append_left]
      simp only [sel, Function.comp_apply, id_eq, Fin.addCases_left]
    have h1 : Fin.append (((x ∘ sel) ∘ Fin.castAdd (k + 1)) ∘ id)
        ((hgAndFoldCircuit k).eval HalfGates.interpretation ((x ∘ sel) ∘ Fin.natAdd 1)) 1 =
        (hgAndFoldCircuit k).eval HalfGates.interpretation (x ∘ Fin.succ) 0 := by
      rw [show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from Fin.ext (by simp), Fin.append_right]
      congr 1
      funext i
      simp only [sel, Function.comp_apply, Fin.addCases_right]
    change (Fin.append (((x ∘ sel) ∘ Fin.castAdd (k + 1)) ∘ id)
        ((hgAndFoldCircuit k).eval HalfGates.interpretation
          ((x ∘ sel) ∘ Fin.natAdd 1)) 0 *
      Fin.append (((x ∘ sel) ∘ Fin.castAdd (k + 1)) ∘ id)
        ((hgAndFoldCircuit k).eval HalfGates.interpretation
          ((x ∘ sel) ∘ Fin.natAdd 1)) 1 = true) ↔ _
    rw [h0, h1]
    have hmul (a b : Bool) : (a * b = true) ↔ (a = true ∧ b = true) := by
      cases a <;> cases b <;> decide
    rw [hmul, ih]
    exact ⟨fun ⟨hx0, hxs⟩ i => Fin.cases hx0 hxs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- `hgAndFoldCircuit k` uses `k` AND gates. -/
@[simp]
theorem andCount_hgAndFoldCircuit : (k : ℕ) → (hgAndFoldCircuit k).program.cost hgAndCost = k
  | 0 => by simp only [hgAndFoldCircuit, Circuit.cost_program_wiring]
  | k + 1 => by
    simp only [hgAndFoldCircuit, Circuit.cost_program_comp, Circuit.cost_program_parallel,
      Circuit.cost_program_wiring, andCount_hgAndFoldCircuit k, hgAnd2Circuit,
      Circuit.cost_program_oneGate, hgAndCost_and, zero_add]

/-- `hgAndFoldCircuit k` uses `0` XOR gates. -/
@[simp]
theorem xorCount_hgAndFoldCircuit : (k : ℕ) → (hgAndFoldCircuit k).program.cost hgXorCost = 0
  | 0 => by simp only [hgAndFoldCircuit, Circuit.cost_program_wiring]
  | k + 1 => by
    simp only [hgAndFoldCircuit, Circuit.cost_program_comp, Circuit.cost_program_parallel,
      Circuit.cost_program_wiring, xorCount_hgAndFoldCircuit k, hgAnd2Circuit,
      Circuit.cost_program_oneGate, hgXorCost_and, add_zero]

/-- Single-coordinate `mBWA` gadget for `m + 1` parties: takes `m + 1` share pairs
`(r_i, r'_i)` (packed as `(m + 1) * 2` bits), reconstructs `v_i = r_i ⊕ r'_i` using `m + 1` XOR
gates, and computes `v_0 ∧ ... ∧ v_m` using `m` AND gates. -/
def mbwaCoordCircuit (m : ℕ) : Circuit HalfGates.signature ((m + 1) * 2) 1 :=
  (hgAndFoldCircuit m).comp (hgXor2Circuit.replicateScalar (m + 1))

/-- Evaluating `mbwaCoordCircuit m` returns `true` iff every party's reconstructed bit is `true`. -/
theorem eval_mbwaCoordCircuit_eq_true (m : ℕ) (x : BitString ((m + 1) * 2)) :
    (mbwaCoordCircuit m).eval HalfGates.interpretation x 0 = true ↔
      ∀ i : Fin (m + 1), BitString.block x i 0 + BitString.block x i 1 = true := by
  simp only [mbwaCoordCircuit, Circuit.eval_comp, eval_hgAndFoldCircuit_eq_true,
    Circuit.eval_replicateScalar, directProduct, eval_hgXor2Circuit]

/-- `mbwaCoordCircuit m` uses `m + 1` XOR gates. -/
@[simp]
theorem xorCount_mbwaCoordCircuit (m : ℕ) :
    (mbwaCoordCircuit m).program.cost hgXorCost = m + 1 := by
  simp only [mbwaCoordCircuit, Circuit.cost_program_comp, Circuit.cost_program_replicateScalar,
    xorCount_hgAndFoldCircuit, hgXor2Circuit, Circuit.cost_program_oneGate, hgXorCost_xor,
    mul_one, add_zero]

/-- `mbwaCoordCircuit m` uses `m` AND gates. -/
@[simp]
theorem andCount_mbwaCoordCircuit (m : ℕ) :
    (mbwaCoordCircuit m).program.cost hgAndCost = m := by
  simp only [mbwaCoordCircuit, Circuit.cost_program_comp, Circuit.cost_program_replicateScalar,
    andCount_hgAndFoldCircuit, hgXor2Circuit, Circuit.cost_program_oneGate, hgAndCost_xor,
    mul_zero, zero_add]

/-- Input packing for `mbwaCircuit`: given `P₁`'s shares `r` and `P₂`'s shares `r'` for `m + 1`
parties over a `2 ^ σ`-element universe, packs them into
`BitString ((m + 1) * 2 ^ σ + (m + 1) * 2 ^ σ)`. -/
def mbwaPackShares {m σ : ℕ} (r r' : Fin (m + 1) → BitString (2 ^ σ)) :
    BitString ((m + 1) * 2 ^ σ + (m + 1) * 2 ^ σ) :=
  Fin.append (BitString.blocksEquiv.symm r) (BitString.blocksEquiv.symm r')

/-- Full Multi-party Bitwise-AND (`mBWA`) circuit for `m + 1` parties over `σ`-bit elements
(Section 3, Figure 2): takes `P₁`'s shares `{r_i}` and `P₂`'s shares `{r'_i}` and outputs the
`2 ^ σ`-bit characteristic vector of the intersection. -/
def mbwaCircuit (m σ : ℕ) :
    Circuit HalfGates.signature ((m + 1) * 2 ^ σ + (m + 1) * 2 ^ σ) (2 ^ σ) :=
  let gather : Fin (2 ^ σ * ((m + 1) * 2)) → Fin ((m + 1) * 2 ^ σ + (m + 1) * 2 ^ σ) :=
    fun idx =>
      let ub := finProdFinEquiv.symm idx
      let ip := finProdFinEquiv.symm ub.2
      match ip.2 with
      | ⟨0, _⟩ => Fin.castAdd ((m + 1) * 2 ^ σ) (finProdFinEquiv (ip.1, ub.1))
      | ⟨1, _⟩ => Fin.natAdd ((m + 1) * 2 ^ σ) (finProdFinEquiv (ip.1, ub.1))
  ((mbwaCoordCircuit m).replicateScalar (2 ^ σ)).comp (Circuit.wiring HalfGates.signature gather)

/-- Exact correctness of `mbwaCircuit` (Figure 2, Steps 2–4): if `r i + r' i = setBitVector (S i)`
for every party `i`, the output wire for element `x : BitString σ` is `true` iff `x` belongs to
the multi-party intersection `S₁ ∩ ... ∩ S_{m+1}`. -/
theorem eval_mbwaCircuit_eq_true (m σ : ℕ)
    (S : Fin (m + 1) → Finset (BitString σ))
    (r r' : Fin (m + 1) → BitString (2 ^ σ))
    (hshare : ∀ i, r i + r' i = setBitVector (S i))
    (x : BitString σ) :
    (mbwaCircuit m σ).eval HalfGates.interpretation (mbwaPackShares r r')
        (bitStringEquivFin σ x) = true ↔
      x ∈ multiPartyIntersection (Nat.succ_pos m) S := by
  let g : Fin (2 ^ σ * ((m + 1) * 2)) → Fin ((m + 1) * 2 ^ σ + (m + 1) * 2 ^ σ) :=
    fun idx =>
      let ub := finProdFinEquiv.symm idx
      let ip := finProdFinEquiv.symm ub.2
      match ip.2 with
      | ⟨0, _⟩ => Fin.castAdd ((m + 1) * 2 ^ σ) (finProdFinEquiv (ip.1, ub.1))
      | ⟨1, _⟩ => Fin.natAdd ((m + 1) * 2 ^ σ) (finProdFinEquiv (ip.1, ub.1))
  have hread (i : Fin (m + 1)) :
      BitString.block (BitString.block (mbwaPackShares r r' ∘ g)
        (bitStringEquivFin σ x)) i 0 = r i (bitStringEquivFin σ x) ∧
      BitString.block (BitString.block (mbwaPackShares r r' ∘ g)
        (bitStringEquivFin σ x)) i 1 = r' i (bitStringEquivFin σ x) := by
    constructor <;>
      simp only [BitString.block_apply, Function.comp_apply, g, Equiv.symm_apply_apply,
        mbwaPackShares, Fin.append_left, Fin.append_right, BitString.blocksEquiv_symm_apply]
  simp only [mbwaCircuit, Circuit.eval_comp, Circuit.eval_replicateScalar, directProduct,
    Circuit.eval_wiring, eval_mbwaCoordCircuit_eq_true, mem_multiPartyIntersection]
  refine forall_congr' fun i => ?_
  rw [(hread i).1, (hread i).2]
  have hsum := congrFun (hshare i) (bitStringEquivFin σ x)
  simp only [Pi.add_apply, setBitVector_apply_equiv] at hsum
  rw [hsum, decide_eq_true_eq]

/-- `mbwaCircuit m σ` uses exactly `(m + 1) * 2 ^ σ` binary XOR gates (Section 3, L632, L652). -/
@[simp]
theorem xorCount_mbwaCircuit (m σ : ℕ) :
    (mbwaCircuit m σ).program.cost hgXorCost = (m + 1) * 2 ^ σ := by
  simp only [mbwaCircuit, Circuit.cost_program_comp, Circuit.cost_program_replicateScalar,
    Circuit.cost_program_wiring, xorCount_mbwaCoordCircuit, zero_add, Nat.mul_comm]

/-- `mbwaCircuit m σ` uses exactly `m * 2 ^ σ` binary AND gates (i.e. `(M - 1) * 2 ^ σ` for
`M = m + 1` parties; Section 3, L652). -/
@[simp]
theorem andCount_mbwaCircuit (m σ : ℕ) :
    (mbwaCircuit m σ).program.cost hgAndCost = m * 2 ^ σ := by
  simp only [mbwaCircuit, Circuit.cost_program_comp, Circuit.cost_program_replicateScalar,
    Circuit.cost_program_wiring, andCount_mbwaCoordCircuit, zero_add, Nat.mul_comm]

/-- Exact Half-Gates ciphertext count for `mbwaCircuit m σ` (Section 2.3 L590 + Section 3 L652):
free XOR costs `0` ciphertexts and each of the `m * 2 ^ σ` AND gates costs `2` ciphertexts. -/
theorem card_slot_mbwaCircuit (m σ : ℕ) :
    Fintype.card (HalfGates.Slot (mbwaCircuit m σ)) = 2 * (m * 2 ^ σ) := by
  rw [HalfGates.card_slot, ← cost_hgAndCost_eq_card_and, andCount_mbwaCircuit]

/-! ### 2-out-of-2 additive secret sharing privacy (Section 2.4, L594–600) -/

/-- Each party's 2-out-of-2 additive secret sharing into `P₁` and `P₂` is perfectly private against
either computing party alone, directly instantiating `additiveUniformAccessScheme 1 G`. -/
theorem twoPartyAdditiveShare_private (G : Type*) [AddCommGroup G] [Fintype G] [Nonempty G]
    (s : Finset (Fin 2)) (hs : s ≠ Finset.univ) (secret : G) :
    (additiveUniformAccessScheme 1 G).viewDist
        (Cslib.Probability.PMF.uniformOfFintype (Fin 1 → G)) s secret =
      Cslib.Probability.PMF.uniformOfFintype (s → G) := by
  refine additiveUniform_viewDist_eq 1 G ?_ secret
  rw [additiveAccessStructure_authorized_iff]
  exact hs

/-! ### Delegated 2-server semi-honest MPC protocol (Figures 2 & 3, Section 2.4) -/

/-- Ideal 2-party computation oracle specification: computing servers `P₁` (`0`) and `P₂` (`1`)
submit additive share vectors `Fin m → G` and both receive `F (s₁ + s₂) : Out`. -/
abbrev twoPCSpec (m : ℕ) (G Out : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ _ := Fin m → G
  Answer _ _ := Out

/-- Ideal deterministic 2PC oracle world evaluating `F` on reconstructed inputs `s₁ + s₂`. -/
def twoPCWorld (m : ℕ) {G Out : Type} [AddCommGroup G]
    (F : (Fin m → G) → Out) : MultiOracleWorld (twoPCSpec m G Out) :=
  fun () q => pure fun _ => F (q 0 + q 1)

/-- Embedding of the two computing servers `{P₁, P₂} = {0, 1}` into `Fin (m + 2)`. -/
def serverPairEmb (m : ℕ) : Fin 2 ↪ Fin (m + 2) where
  toFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
  inj' a b h := by
    fin_cases a <;> fin_cases b <;> simp_all

/-- Server `P₁` (`0 : Fin (m + 2)`). -/
abbrev serverOne (m : ℕ) : Fin (m + 2) := ⟨0, by omega⟩

/-- Server `P₂` (`1 : Fin (m + 2)`). -/
abbrev serverTwo (m : ℕ) : Fin (m + 2) := ⟨1, by omega⟩

/-- Message schedule where every party in `senders` sends a `Msg` to `recv`. -/
def sendListSchedule {n : ℕ} {spec : MultiOracleSpec}
    (senders : List (Fin n)) (recv : Fin n) (Msg : Type) : Schedule n spec :=
  match senders with
  | [] => []
  | s :: rest => Round.message s recv Msg :: sendListSchedule rest recv Msg

/-- Message schedule where `sender` broadcasts a `Msg` to every party in `receivers`. -/
def bcastListSchedule {n : ℕ} {spec : MultiOracleSpec}
    (sender : Fin n) (receivers : List (Fin n)) (Msg : Type) : Schedule n spec :=
  match receivers with
  | [] => []
  | r :: rest => Round.message sender r Msg :: bcastListSchedule sender rest Msg

/-- Full schedule of the 2-server delegated multi-party protocol:
1. every party sends its first additive share to `P₁`,
2. every party sends its second additive share to `P₂`,
3. `P₁` and `P₂` invoke the ideal 2PC oracle,
4. `P₁` broadcasts the result to all parties. -/
abbrev delegatedSchedule (m : ℕ) (G Out : Type) : Schedule (m + 2) (twoPCSpec (m + 2) G Out) :=
  sendListSchedule (List.finRange (m + 2)) (serverOne m) G ++
    (sendListSchedule (List.finRange (m + 2)) (serverTwo m) G ++
      ([Round.oracle () (serverPairEmb m)] ++
        bcastListSchedule (serverOne m) (List.finRange (m + 2)) Out))

/-- Local state accumulating shares received by `recv` from a list of senders. -/
private def sendSharesSteps {n : ℕ} {spec : MultiOracleSpec} {G : Type}
    (recv : Fin n) (msgOf : Fin n → G × G → G) :
    (senders : List (Fin n)) →
    Steps (fun _ : Fin n => (G × G) × (Fin n → G))
      (fun _ : Fin n => (G × G) × (Fin n → G))
      (sendListSchedule (spec := spec) senders recv G)
  | [] => Steps.done fun _ st => st
  | s :: rest =>
    Steps.message (sender := s) (receiver := recv) (fun st => msgOf s st.1) <|
      (sendSharesSteps recv msgOf rest).mapState fun i ⟨st, r⟩ =>
        if h : i = recv then (st.1, Function.update st.2 s (r h)) else st

/-- Deterministic transcript delivered during `sendSharesSteps`. -/
private def sendSharesRecv {n : ℕ} {spec : MultiOracleSpec} {G : Type}
    (recv : Fin n) (msg : Fin n → G) :
    (senders : List (Fin n)) → (i : Fin n) →
      (sendListSchedule (spec := spec) senders recv G).Received i
  | [], _ => ()
  | s :: rest, i => (Round.deliverMessage (msg s) i, sendSharesRecv recv msg rest i)

private theorem evalWith_sendSharesSteps {n : ℕ} {spec : MultiOracleSpec} {G : Type}
    (W : MultiOracleWorld spec) (recv : Fin n) (msgOf : Fin n → G × G → G)
    (senders : List (Fin n)) (st : (i : Fin n) → (G × G) × (Fin n → G)) :
    (sendSharesSteps (spec := spec) recv msgOf senders).evalWith W st =
      PMF.pure (sendSharesRecv (spec := spec) recv (fun s => msgOf s (st s).1) senders) := by
  induction senders generalizing st with
  | nil =>
    exact Steps.evalWith_done _ W st
  | cons s rest ih =>
    change (Steps.message (sender := s) (receiver := recv) (fun st => msgOf s st.1)
      ((sendSharesSteps (spec := spec) recv msgOf rest).mapState fun i ⟨st, r⟩ =>
        if h : i = recv then (st.1, Function.update st.2 s (r h)) else st)).evalWith W st = _
    rw [Steps.evalWith_message, Steps.evalWith_mapState, ih, PMF.pure_map]
    congr 1
    funext i
    simp only [sendSharesRecv]
    congr 1
    have hst : (fun k => msgOf k (if h : k = recv then ((st k).1,
        Function.update (st k).2 s
          (Round.deliverMessage (spec := spec) (sender := s) (msgOf s (st s).1) k h))
        else st k).1) =
        fun k => msgOf k (st k).1 := by
      funext k
      split_ifs <;> rfl
    rw [hst]

private theorem outputAt_sendSharesSteps_fst {n : ℕ} {spec : MultiOracleSpec} {G : Type}
    (recv : Fin n) (msgOf : Fin n → G × G → G)
    (senders : List (Fin n)) (i : Fin n) (st : (G × G) × (Fin n → G)) (msg : Fin n → G) :
    ((sendSharesSteps (spec := spec) recv msgOf senders).outputAt i st
        (sendSharesRecv (spec := spec) recv msg senders i)).1 = st.1 := by
  induction senders generalizing st with
  | nil => rfl
  | cons s rest ih =>
    unfold sendSharesSteps sendSharesRecv
    simp only [Steps.outputAt, Steps.outputAt_mapState]
    rw [ih]
    split_ifs <;> rfl

private theorem outputAt_sendSharesSteps_acc {n : ℕ} {spec : MultiOracleSpec} {G : Type}
    (recv : Fin n) (msgOf : Fin n → G × G → G)
    (senders : List (Fin n)) (st : (G × G) × (Fin n → G)) (msg : Fin n → G) (k : Fin n)
    (hk : k ∈ senders) :
    ((sendSharesSteps (spec := spec) recv msgOf senders).outputAt recv st
        (sendSharesRecv (spec := spec) recv msg senders recv)).2 k = msg k := by
  induction senders generalizing st with
  | nil => cases hk
  | cons s rest ih =>
    unfold sendSharesSteps sendSharesRecv
    simp only [Steps.outputAt, Steps.outputAt_mapState, ↓reduceDIte, Round.deliverMessage_apply]
    by_cases hkr : k ∈ rest
    · exact ih (st.1, Function.update st.2 s (msg s)) hkr
    · have hks : k = s := by simpa [hkr] using hk
      subst hks
      have hpres : ∀ (l : List (Fin n)) (acc : Fin n → G), k ∉ l →
          ((sendSharesSteps (spec := spec) recv msgOf l).outputAt recv (st.1, acc)
            (sendSharesRecv (spec := spec) recv msg l recv)).2 k = acc k := by
        intro l
        induction l with
        | nil => intro acc _; rfl
        | cons a tl ihl =>
          intro acc hnot
          have hka : k ≠ a := fun h => hnot (by simp [h])
          have hktl : k ∉ tl := fun h => hnot (by simp [h])
          unfold sendSharesSteps sendSharesRecv
          simp only [Steps.outputAt, Steps.outputAt_mapState, ↓reduceDIte,
            Round.deliverMessage_apply]
          rw [ihl _ hktl, Function.update_of_ne hka]
      rw [hpres rest (Function.update st.2 k (msg k)) hkr, Function.update_self]

private theorem outputAt_sendSharesSteps_ne {n : ℕ} {spec : MultiOracleSpec} {G : Type}
    (recv : Fin n) (msgOf : Fin n → G × G → G) (senders : List (Fin n))
    (i : Fin n) (hne : i ≠ recv) (st : (G × G) × (Fin n → G)) (msg : Fin n → G) :
    (sendSharesSteps (spec := spec) recv msgOf senders).outputAt i st
        (sendSharesRecv (spec := spec) recv msg senders i) = st := by
  induction senders generalizing st with
  | nil => rfl
  | cons a tl ih =>
    unfold sendSharesSteps sendSharesRecv
    simp only [Steps.outputAt, Steps.outputAt_mapState, hne, ↓reduceDIte]
    exact ih st

/-- Broadcast step where `sender` sends its stored `Out` to every party in `receivers`. -/
private def bcastSteps {n : ℕ} {spec : MultiOracleSpec} {Out : Type}
    (sender : Fin n) :
    (receivers : List (Fin n)) →
    Steps (fun _ : Fin n => Out) (fun _ : Fin n => Out)
      (bcastListSchedule (spec := spec) sender receivers Out)
  | [] => Steps.done fun _ st => st
  | r :: rest =>
    Steps.message (sender := sender) (receiver := r) (fun st => st) <|
      (bcastSteps sender rest).mapState fun i ⟨st, msg⟩ =>
        if h : i = r then msg h else st

/-- Deterministic transcript delivered during `bcastSteps`. -/
private def bcastRecv {n : ℕ} {spec : MultiOracleSpec} {Out : Type}
    (sender : Fin n) (y : Out) :
    (receivers : List (Fin n)) → (i : Fin n) →
      (bcastListSchedule (spec := spec) sender receivers Out).Received i
  | [], _ => ()
  | _ :: rest, i => (Round.deliverMessage y i, bcastRecv sender y rest i)

private theorem evalWith_bcastSteps {n : ℕ} {spec : MultiOracleSpec} {Out : Type}
    (W : MultiOracleWorld spec) (sender : Fin n) (receivers : List (Fin n))
    (y : Out) (st : (i : Fin n) → Out) (hs : st sender = y) :
    (bcastSteps (spec := spec) sender receivers).evalWith W st =
      PMF.pure (bcastRecv (spec := spec) sender y receivers) := by
  induction receivers generalizing st with
  | nil => exact Steps.evalWith_done _ W st
  | cons r rest ih =>
    change (Steps.message (sender := sender) (receiver := r) (fun st => st)
      ((bcastSteps (spec := spec) sender rest).mapState fun i ⟨st, msg⟩ =>
        if h : i = r then msg h else st)).evalWith W st = _
    rw [Steps.evalWith_message, Steps.evalWith_mapState, hs]
    have hs' : (if h : sender = r then
        Round.deliverMessage (spec := spec) (sender := sender) y sender h else st sender) = y := by
      split_ifs with h
      · exact Round.deliverMessage_apply y h
      · exact hs
    rw [ih _ hs', PMF.pure_map]
    rfl

private theorem outputAt_bcastSteps {n : ℕ} {spec : MultiOracleSpec} {Out : Type}
    (sender : Fin n) (receivers : List (Fin n)) (y : Out) (i : Fin n) (st : Out)
    (hi : i ∈ receivers) :
    (bcastSteps (spec := spec) sender receivers).outputAt i st
      (bcastRecv (spec := spec) sender y receivers i) = y := by
  induction receivers generalizing st with
  | nil => cases hi
  | cons r rest ih =>
    unfold bcastSteps bcastRecv
    simp only [Steps.outputAt, Steps.outputAt_mapState]
    by_cases hrest : i ∈ rest
    · exact ih _ hrest
    · have hir : i = r := by simpa [hrest] using hi
      subst hir
      simp only [↓reduceDIte, Round.deliverMessage_apply]
      have hpres : ∀ (l : List (Fin n)), i ∉ l →
          (bcastSteps (spec := spec) sender l).outputAt i y
            (bcastRecv (spec := spec) sender y l i) = y := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a tl ihl =>
          intro hnot
          have hia : i ≠ a := fun h => hnot (by simp [h])
          have hitl : i ∉ tl := fun h => hnot (by simp [h])
          unfold bcastSteps bcastRecv
          simp only [Steps.outputAt, Steps.outputAt_mapState, hia, ↓reduceDIte]
          exact ihl hitl
      exact hpres rest hrest

/-- Full interactive steps of the 2-server delegated protocol over additive group `G`. -/
private def delegatedSteps (m : ℕ) (G Out : Type) [AddCommGroup G] [Inhabited Out] :
    Steps (fun _ : Fin (m + 2) => G × G) (fun _ : Fin (m + 2) => Out)
      (delegatedSchedule m G Out) :=
  let initZero : (i : Fin (m + 2)) → G × G → (G × G) × (Fin (m + 2) → G) :=
    fun _ st => (st, fun _ => 0)
  let phase1 := (sendSharesSteps (spec := twoPCSpec (m + 2) G Out)
      (serverOne m) (fun _ st => st.2) (List.finRange (m + 2))).mapState initZero
  let phase2 := sendSharesSteps (spec := twoPCSpec (m + 2) G Out)
      (serverTwo m) (fun _ st => st.1 - st.2) (List.finRange (m + 2))
  let phase3 : Steps (spec := twoPCSpec (m + 2) G Out)
      (fun _ : Fin (m + 2) => (G × G) × (Fin (m + 2) → G))
      (fun _ : Fin (m + 2) => Out) [Round.oracle () (serverPairEmb m)] :=
    Steps.oracle (spec := twoPCSpec (m + 2) G Out) (op := ()) (parties := serverPairEmb m)
      (fun _ st => st.2)
      (Steps.done fun i ⟨_, ans⟩ =>
        if h : i = serverOne m then ans 0 (by rw [h]; rfl) else default)
  let phase4 := bcastSteps (spec := twoPCSpec (m + 2) G Out)
      (serverOne m) (List.finRange (m + 2))
  phase1.append (phase2.append (phase3.append phase4))

/-- The `(m + 2)`-party 2-server delegated protocol (Section 2.4, Figures 2 & 3): each party
samples a uniform additive mask `r_i ∈ G`, sends `r_i` to `P₁` and `x_i - r_i` to `P₂`,
`P₁` and `P₂` run the ideal 2PC oracle on their received share vectors, and `P₁` broadcasts the
output to all parties. -/
noncomputable def delegatedProtocol (m : ℕ) (G Out : Type)
    [AddCommGroup G] [Fintype G] [Nonempty G] [Inhabited Out] :
    Protocol (m + 2) (twoPCSpec (m + 2) G Out) (delegatedSchedule m G Out)
      (fun _ => G) (fun _ => G) (fun _ => Out) where
  sampleCoins _ := ProbComp.uniform G
  steps := delegatedSteps m G Out

/-- Deterministic received transcript of party `i` in `delegatedProtocol` given share vectors
`s₁, s₂ : Fin (m + 2) → G` and functionality output `y : Out`. -/
def delegatedRecvOf {m : ℕ} {G Out : Type}
    (s₁ s₂ : Fin (m + 2) → G) (y : Out) (i : Fin (m + 2)) :
    (delegatedSchedule m G Out).Received i :=
  Schedule.Received.append
    (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) s₁ (List.finRange (m + 2)) i)
    (Schedule.Received.append
      (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverTwo m) s₂ (List.finRange (m + 2)) i)
      (Schedule.Received.append
        (Round.deliverOracle (spec := twoPCSpec (m + 2) G Out)
          (op := ()) (serverPairEmb m) (fun _ => y) i, ())
        (bcastRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) y (List.finRange (m + 2)) i)))

private theorem serverOne_ne_serverTwo (m : ℕ) : serverOne m ≠ serverTwo m := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

private theorem delegatedRecvOf_congr_nonServers {m : ℕ} {G Out : Type}
    {s₁ s₁' s₂ s₂' : Fin (m + 2) → G} {y : Out} {i : Fin (m + 2)}
    (h1 : i ≠ serverOne m) (h2 : i ≠ serverTwo m) :
    delegatedRecvOf s₁ s₂ y i = delegatedRecvOf s₁' s₂' y i := by
  have hsend : ∀ (recv : Fin (m + 2)) (f g : Fin (m + 2) → G) (l : List (Fin (m + 2))),
      i ≠ recv →
      sendSharesRecv (spec := twoPCSpec (m + 2) G Out) recv f l i =
        sendSharesRecv (spec := twoPCSpec (m + 2) G Out) recv g l i := by
    intro recv f g l hne
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [sendSharesRecv]
      exact Prod.ext (Round.received_message_eq_of_ne hne _ _) ih
  unfold delegatedRecvOf
  rw [hsend (serverOne m) s₁ s₁' _ h1, hsend (serverTwo m) s₂ s₂' _ h2]

private theorem delegatedRecvOf_congr_serverOne {m : ℕ} {G Out : Type}
    {s₁ s₂ s₂' : Fin (m + 2) → G} {y : Out} :
    delegatedRecvOf s₁ s₂ y (serverOne m) = delegatedRecvOf s₁ s₂' y (serverOne m) := by
  have hne := serverOne_ne_serverTwo m
  have hsend : ∀ (f g : Fin (m + 2) → G) (l : List (Fin (m + 2))),
      sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverTwo m) f l (serverOne m) =
        sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverTwo m) g l (serverOne m) := by
    intro f g l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [sendSharesRecv]
      exact Prod.ext (Round.received_message_eq_of_ne hne _ _) ih
  unfold delegatedRecvOf
  rw [hsend s₂ s₂']

private theorem delegatedRecvOf_congr_serverTwo {m : ℕ} {G Out : Type}
    {s₁ s₁' s₂ : Fin (m + 2) → G} {y : Out} :
    delegatedRecvOf s₁ s₂ y (serverTwo m) = delegatedRecvOf s₁' s₂ y (serverTwo m) := by
  have hne := (serverOne_ne_serverTwo m).symm
  have hsend : ∀ (f g : Fin (m + 2) → G) (l : List (Fin (m + 2))),
      sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) f l (serverTwo m) =
        sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) g l (serverTwo m) := by
    intro f g l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [sendSharesRecv]
      exact Prod.ext (Round.received_message_eq_of_ne hne _ _) ih
  unfold delegatedRecvOf
  rw [hsend s₁ s₁']

private theorem evalWith_delegatedSteps (m : ℕ) {G Out : Type}
    [AddCommGroup G] [Inhabited Out] (F : (Fin (m + 2) → G) → Out)
    (x r : Fin (m + 2) → G) :
    (delegatedSteps m G Out).evalWith (twoPCWorld (m + 2) F) (fun i => (x i, r i)) =
      PMF.pure (delegatedRecvOf r (fun i => x i - r i) (F x)) := by
  dsimp only [delegatedSteps]
  rw [Steps.evalWith_append, Steps.evalWith_mapState, evalWith_sendSharesSteps, PMF.pure_bind]
  rw [Steps.evalWith_append, evalWith_sendSharesSteps]
  have hp1_fst (i : Fin (m + 2)) :
      ((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverOne m) (fun _ st => st.2)
          (List.finRange (m + 2))).outputAt i ((x i, r i), fun _ => 0)
          (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) r
            (List.finRange (m + 2)) i)).1 = (x i, r i) :=
    outputAt_sendSharesSteps_fst (serverOne m) _ _ i _ _
  have hp2_msg : (fun s =>
      (((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverOne m) (fun _ st => st.2)
          (List.finRange (m + 2))).mapState (fun _ st => (st, fun _ => 0))).outputAt s (x s, r s)
          (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) r
            (List.finRange (m + 2)) s)).1.1 -
      (((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverOne m) (fun _ st => st.2)
          (List.finRange (m + 2))).mapState (fun _ st => (st, fun _ => 0))).outputAt s (x s, r s)
          (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) r
            (List.finRange (m + 2)) s)).1.2) = fun s => x s - r s := by
    funext s
    rw [Steps.outputAt_mapState, hp1_fst s]
  rw [hp2_msg, PMF.pure_bind, Steps.evalWith_append, Steps.evalWith_oracle]
  have h1_stay :
      ((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverTwo m) (fun _ st => st.1 - st.2)
          (List.finRange (m + 2))).outputAt (serverOne m)
          (((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverOne m) (fun _ st => st.2)
            (List.finRange (m + 2))).mapState (fun _ st => (st, fun _ => 0))).outputAt
            (serverOne m) (x (serverOne m), r (serverOne m))
            (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) r
              (List.finRange (m + 2)) (serverOne m)))
          (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverTwo m) (fun i => x i - r i)
            (List.finRange (m + 2)) (serverOne m))).2 = r := by
    rw [outputAt_sendSharesSteps_ne (serverTwo m) _ _ (serverOne m) (serverOne_ne_serverTwo m),
      Steps.outputAt_mapState]
    funext k
    exact outputAt_sendSharesSteps_acc (serverOne m) _ _ _ _ k (List.mem_finRange k)
  have h2_val :
      ((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverTwo m) (fun _ st => st.1 - st.2)
          (List.finRange (m + 2))).outputAt (serverTwo m)
          (((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverOne m) (fun _ st => st.2)
            (List.finRange (m + 2))).mapState (fun _ st => (st, fun _ => 0))).outputAt
            (serverTwo m) (x (serverTwo m), r (serverTwo m))
            (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) r
              (List.finRange (m + 2)) (serverTwo m)))
          (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverTwo m) (fun i => x i - r i)
            (List.finRange (m + 2)) (serverTwo m))).2 = fun k => x k - r k := by
    funext k
    exact outputAt_sendSharesSteps_acc (serverTwo m) _ _ _ _ k (List.mem_finRange k)
  have hq0 :
      ((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverTwo m) (fun _ st => st.1 - st.2)
          (List.finRange (m + 2))).outputAt (serverPairEmb m 0)
          (((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverOne m) (fun _ st => st.2)
            (List.finRange (m + 2))).mapState (fun _ st => (st, fun _ => 0))).outputAt
            (serverPairEmb m 0) (x (serverPairEmb m 0), r (serverPairEmb m 0))
            (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) r
              (List.finRange (m + 2)) (serverPairEmb m 0)))
          (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverTwo m) (fun i => x i - r i)
            (List.finRange (m + 2)) (serverPairEmb m 0))).2 = r := h1_stay
  have hq1 :
      ((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverTwo m) (fun _ st => st.1 - st.2)
          (List.finRange (m + 2))).outputAt (serverPairEmb m 1)
          (((sendSharesSteps (spec := twoPCSpec (m + 2) G Out) (serverOne m) (fun _ st => st.2)
            (List.finRange (m + 2))).mapState (fun _ st => (st, fun _ => 0))).outputAt
            (serverPairEmb m 1) (x (serverPairEmb m 1), r (serverPairEmb m 1))
            (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverOne m) r
              (List.finRange (m + 2)) (serverPairEmb m 1)))
          (sendSharesRecv (spec := twoPCSpec (m + 2) G Out) (serverTwo m) (fun i => x i - r i)
            (List.finRange (m + 2)) (serverPairEmb m 1))).2 = fun k => x k - r k := h2_val
  have hsum : r + (fun k => x k - r k) = x := by
    funext k
    simp only [Pi.add_apply, add_sub_cancel]
  simp only [twoPCWorld, hq0, hq1, hsum, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_done,
    PMF.pure_map, Steps.outputAt]
  have hbcast := evalWith_bcastSteps (spec := twoPCSpec (m + 2) G Out) (twoPCWorld (m + 2) F)
    (serverOne m) (List.finRange (m + 2)) (F x)
    (fun i => if h : i = serverOne m then
      Round.deliverOracle (spec := twoPCSpec (m + 2) G Out) (op := ())
        (serverPairEmb m) (fun _ => F x) i 0 (by rw [h]; rfl) else default)
    (by simp only [↓reduceDIte, Round.deliverOracle_apply])
  rw [hbcast, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  rfl

private theorem outputOfView_delegatedProtocol (m : ℕ) {G Out : Type}
    [AddCommGroup G] [Fintype G] [Nonempty G] [Inhabited Out]
    (s₁ s₂ : Fin (m + 2) → G) (y : Out) (i : Fin (m + 2)) (xi ri : G) :
    (delegatedProtocol m G Out).outputOfView i ⟨xi, ri, delegatedRecvOf s₁ s₂ y i⟩ = y := by
  dsimp only [Protocol.outputOfView, delegatedProtocol, delegatedSteps, delegatedRecvOf]
  rw [Steps.outputAt_append, Steps.outputAt_append, Steps.outputAt_append]
  exact outputAt_bcastSteps (serverOne m) (List.finRange (m + 2)) y i _ (List.mem_finRange i)

/-- Coalition simulator for `delegatedProtocol` (for coalitions not containing both `P₁` and `P₂`):
samples fresh uniform masks `r : Fin (m + 2) → G` (using coalition inputs for `P₂`'s shares of
corrupted parties and independent uniform values for honest parties) and plugs in the output `y`. -/
noncomputable def delegatedSim (m : ℕ) (G Out : Type)
    [AddCommGroup G] [Fintype G] [Nonempty G] [Inhabited Out]
    (I : Finset (Fin (m + 2))) :
    CoalitionSimulator (delegatedSchedule m G Out) (fun _ => G) (fun _ => G) (fun _ => Out) I :=
  fun xI yI => do
    let r ← ProbComp.uniform (Fin (m + 2) → G)
    let y : Out := if h : ∃ _ : I, True then yI h.choose else default
    let s₂ : Fin (m + 2) → G := fun j =>
      if hj : j ∈ I then xI ⟨j, hj⟩ - r j else r j
    return fun i => ⟨xI i, r i.1, delegatedRecvOf r s₂ y i.1⟩

/-- Exact execution distribution of `delegatedProtocol` in `twoPCWorld F`: samples uniform masks
`r : Fin (m + 2) → G` and delivers `delegatedRecvOf r (x - r) (F x)` with output `F x` to every
party. -/
theorem evalWith_delegatedProtocol (m : ℕ) {G Out : Type}
    [AddCommGroup G] [Fintype G] [Nonempty G] [Inhabited Out]
    (F : (Fin (m + 2) → G) → Out) (x : Fin (m + 2) → G) :
    (delegatedProtocol m G Out).evalWith (twoPCWorld (m + 2) F) x =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 2) → G)).map fun r =>
        (fun i => ⟨x i, r i, delegatedRecvOf r (fun j => x j - r j) (F x) i⟩,
          fun _ => F x) := by
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (delegatedProtocol m G Out).sampleCoins) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (m + 2) → G) := by
    simpa only [delegatedProtocol] using
      Cslib.ProbComp.eval_pi_uniform (m := m + 2) (α := fun _ => G)
  rw [hpi]
  have hstep : ∀ r : Fin (m + 2) → G,
      ((delegatedProtocol m G Out).steps.evalWith (twoPCWorld (m + 2) F)
        (fun i => (x i, r i))).map (fun recv =>
          (fun i => (⟨x i, r i, recv i⟩ :
            PartyView (fun _ => G) (fun _ => G) (delegatedSchedule m G Out) i),
          fun i => (delegatedProtocol m G Out).outputOfView i ⟨x i, r i, recv i⟩)) =
      PMF.pure
        (fun i => ⟨x i, r i, delegatedRecvOf r (fun j => x j - r j) (F x) i⟩,
          fun _ => F x) := by
    intro r
    change ((delegatedSteps m G Out).evalWith (twoPCWorld (m + 2) F)
        (fun i => (x i, r i))).map _ = _
    rw [evalWith_delegatedSteps, PMF.pure_map]
    congr 1
    refine Prod.ext rfl ?_
    funext i
    exact outputOfView_delegatedProtocol m r (fun j => x j - r j) (F x) i (x i) (r i)
  simp only [hstep]
  rfl

/-- **Perfect semi-honest privacy of the 2-server delegated MPC protocol** (Section 2.4, Figures
2 & 3): for every static coalition `I` that does not contain both computing servers `P₁` and `P₂`
(`¬ (serverOne m ∈ I ∧ serverTwo m ∈ I)`), the ideal joint view-and-output distribution equals
the real joint distribution in the 2PC-hybrid model `twoPCWorld F`. -/
theorem delegatedProtocol_private_nonColluding (m : ℕ) {G Out : Type}
    [AddCommGroup G] [Fintype G] [Nonempty G] [Inhabited Out]
    (F : (Fin (m + 2) → G) → Out)
    (I : Finset (Fin (m + 2))) (hI : ¬ (serverOne m ∈ I ∧ serverTwo m ∈ I))
    (x : Fin (m + 2) → G) :
    ProbComp.eval (idealJoint (Functionality.ofDeterministic fun u _ => F u) I
        (delegatedSim m G Out I) x) =
      (delegatedProtocol m G Out).realJoint (twoPCWorld (m + 2) F) I x := by
  have hreal : (delegatedProtocol m G Out).realJoint (twoPCWorld (m + 2) F) I x =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (m + 2) → G)).map fun r =>
        (fun i : I => ⟨x i.1, r i.1, delegatedRecvOf r (fun j => x j - r j) (F x) i.1⟩,
          fun _ => F x) := by
    simp only [Protocol.realJoint, evalWith_delegatedProtocol, PMF.map_comp]
    rfl
  rw [hreal]
  simp only [idealJoint, Functionality.ofDeterministic, pure_bind, bind_pure_comp,
    ProbComp.eval_map, delegatedSim, ProbComp.eval_uniform, PMF.map_comp]
  by_cases hIempty : I = ∅
  · subst hIempty
    congr 1
    funext r
    refine Prod.ext ?_ rfl
    funext i
    exact False.elim (Finset.notMem_empty i.1 i.2)
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hIempty
    have hex : ∃ _ : I, True := ⟨⟨i₀, hi₀⟩, trivial⟩
    have hy : (if h : ∃ _ : I, True then (I.restrict (fun _ => F x)) h.choose else default) =
        F x := by
      simp only [hex, ↓reduceDIte]
      rfl
    by_cases h2 : serverTwo m ∈ I
    · have h1 : serverOne m ∉ I := fun h => hI ⟨h, h2⟩
      let φ : Equiv.Perm (Fin (m + 2) → G) :=
        { toFun := fun r j => if j ∈ I then r j else x j - r j
          invFun := fun r j => if j ∈ I then r j else x j - r j
          left_inv := fun r => by
            funext j
            by_cases hj : j ∈ I <;> simp [hj]
          right_inv := fun r => by
            funext j
            by_cases hj : j ∈ I <;> simp [hj] }
      have hmap := Cslib.Probability.PMF.uniformOfFintype_map_equiv φ
      conv_rhs => rw [← hmap, PMF.map_comp]
      congr 1
      funext r
      simp only [Function.comp_apply, hy]
      refine Prod.ext ?_ rfl
      funext i
      have hri : φ r i.1 = r i.1 := by simp [φ, i.2]
      have hsub : (fun j => x j - φ r j) =
          fun j => if hj : j ∈ I then x j - r j else r j := by
        funext j
        by_cases hj : j ∈ I <;> simp [φ, hj]
      have hrecv : delegatedRecvOf r (fun j => if hj : j ∈ I then x j - r j else r j) (F x) i.1 =
          delegatedRecvOf (φ r) (fun j => x j - φ r j) (F x) i.1 := by
        rw [hsub]
        by_cases hi2 : i.1 = serverTwo m
        · rw [hi2]
          exact delegatedRecvOf_congr_serverTwo
        · have hi1 : i.1 ≠ serverOne m := fun h => h1 (h ▸ i.2)
          exact delegatedRecvOf_congr_nonServers hi1 hi2
      exact PartyView.ext rfl hri.symm hrecv
    · congr 1
      funext r
      simp only [Function.comp_apply, hy]
      refine Prod.ext ?_ rfl
      funext i
      have hi2 : i.1 ≠ serverTwo m := fun h => h2 (h ▸ i.2)
      have hrecv : delegatedRecvOf r (fun j => if hj : j ∈ I then x j - r j else r j) (F x) i.1 =
          delegatedRecvOf r (fun j => x j - r j) (F x) i.1 := by
        by_cases hi1 : i.1 = serverOne m
        · rw [hi1]
          exact delegatedRecvOf_congr_serverOne
        · exact delegatedRecvOf_congr_nonServers hi1 hi2
      exact PartyView.ext rfl rfl hrecv

/-- Corollary: `delegatedProtocol` satisfies `PerfectSemiHonestPrivateLe 1` (single-party
semi-honest privacy against any individual corrupted party `P_i`). -/
theorem perfectSemiHonestPrivateLe_one_delegatedProtocol (m : ℕ) {G Out : Type}
    [AddCommGroup G] [Fintype G] [Nonempty G] [Inhabited Out]
    (F : (Fin (m + 2) → G) → Out) :
    PerfectSemiHonestPrivateLe 1 (delegatedProtocol m G Out) (twoPCWorld (m + 2) F)
      (Functionality.ofDeterministic fun u _ => F u) (delegatedSim m G Out) := by
  intro I hcard x
  refine delegatedProtocol_private_nonColluding m F I ?_ x
  rintro ⟨h1, h2⟩
  have hne := serverOne_ne_serverTwo m
  have htwo : ({serverOne m, serverTwo m} : Finset (Fin (m + 2))) ⊆ I := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hle := Finset.card_le_card htwo
  rw [Finset.card_pair hne] at hle
  omega

/-- End-to-end non-degenerate `mBWA` witness (`m = 3` parties, `σ = 4`-bit universe):
three distinct non-empty sets with non-empty intersection, verifying exact XOR count `3 * 16 = 48`,
AND count `2 * 16 = 32`, and Half-Gates slot count `64`. -/
theorem mbwa_nonvacuity_witness :
    let σ := 4
    let m := 2
    let x0 : BitString σ := natToBitString σ 3
    let x1 : BitString σ := natToBitString σ 5
    let x2 : BitString σ := natToBitString σ 7
    let S : Fin (m + 1) → Finset (BitString σ) :=
      ![{x0, x1}, {x0, x2}, {x0, x1, x2}]
    let r : Fin (m + 1) → BitString (2 ^ σ) := fun _ => fun _ => false
    let r' : Fin (m + 1) → BitString (2 ^ σ) := fun i => setBitVector (S i)
    (∀ i, r i + r' i = setBitVector (S i)) ∧
      ((mbwaCircuit m σ).eval HalfGates.interpretation (mbwaPackShares r r')
          (bitStringEquivFin σ x0) = true) ∧
      ((mbwaCircuit m σ).eval HalfGates.interpretation (mbwaPackShares r r')
          (bitStringEquivFin σ x1) = false) ∧
      (mbwaCircuit m σ).program.cost hgXorCost = 48 ∧
      (mbwaCircuit m σ).program.cost hgAndCost = 32 ∧
      Fintype.card (HalfGates.Slot (mbwaCircuit m σ)) = 64 := by
  dsimp only
  let S : Fin 3 → Finset (BitString 4) :=
    ![{natToBitString 4 3, natToBitString 4 5},
      {natToBitString 4 3, natToBitString 4 7},
      {natToBitString 4 3, natToBitString 4 5, natToBitString 4 7}]
  have hsh : ∀ i : Fin 3, (fun _ => false) + setBitVector (S i) = setBitVector (S i) := by
    intro i; funext j; exact Bool.false_xor _
  have hne53 : natToBitString 4 5 ≠ natToBitString 4 3 := by
    intro h
    have := congrArg bitStringToNat h
    simp [bitStringToNat_natToBitString] at this
  have hne57 : natToBitString 4 5 ≠ natToBitString 4 7 := by
    intro h
    have := congrArg bitStringToNat h
    simp [bitStringToNat_natToBitString] at this
  refine ⟨hsh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_mbwaCircuit_eq_true 2 4 S _ _ hsh]
    rw [mem_multiPartyIntersection]
    intro i
    fin_cases i <;> simp [S]
  · by_contra h
    have ht : (mbwaCircuit 2 4).eval HalfGates.interpretation
        (mbwaPackShares (fun _ _ => false) fun i => setBitVector (S i))
        (bitStringEquivFin 4 (natToBitString 4 5)) = true := by
      cases hval : (mbwaCircuit 2 4).eval HalfGates.interpretation
          (mbwaPackShares (fun _ _ => false) fun i => setBitVector (S i))
          (bitStringEquivFin 4 (natToBitString 4 5)) with
      | true => rfl
      | false => exact False.elim (h hval)
    have hmem := (eval_mbwaCircuit_eq_true 2 4 S _ _ hsh (natToBitString 4 5)).mp ht
    have h1 := (mem_multiPartyIntersection.mp hmem) 1
    simp [S, hne53, hne57] at h1
  · simp [xorCount_mbwaCircuit]
  · simp [andCount_mbwaCircuit]
  · rw [card_slot_mbwaCircuit]
    decide

end Papers.arxiv_2309_07406
