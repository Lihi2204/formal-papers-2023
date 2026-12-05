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
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Basis
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Wiring
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Free-XOR Boolean Circuit Gadgets for Multi-Party Circuit PSI

This module defines the multi-party private set intersection functionality `F_{mPSI,f}`
(Section 1, Figure 1; Section 2.1 of `arXiv:2309.07406`), unsigned bitstring encodings, and
foundational Boolean circuit gadgets over the Zhegalkin basis `{1, ⊕, ∧}`
(`Cslib.Circuits.Boolean.Zhegalkin.signature`) where XOR and constant-1 gates are free
(`andCost = 0`) and AND gates have unit non-free cost (`andCost = 1`).

## Main definitions

* `Papers.arxiv_2309_07406.multiPartyIntersection`, `psiFunctionality`: multi-party set
  intersection and symmetric functionality `F_{mPSI,f}` (Figure 1).
* `Papers.arxiv_2309_07406.bitStringToNat`, `natToBitString`: unsigned little-endian
  encoding between `BitString σ` and `Fin (2 ^ σ)`.
* `Papers.arxiv_2309_07406.eqBitStringCircuit`, `maskBitStringCircuit`: `σ`-bit equality
  (`σ - 1` non-free gates) and masking (`σ` non-free gates) circuits.
* `Papers.arxiv_2309_07406.gtBitStringCircuit`, `condSwapCircuit`, `twoSorterCircuit`:
  `σ`-bit comparator (`σ` non-free gates), conditional swap (`σ` non-free gates), and 2-Sorter
  (`2 * σ` non-free gates; Section 4.1, Figure 4).

## Main results

* `Papers.arxiv_2309_07406.andCost_eqBitStringCircuit`: exact non-free gate count `σ - 1`.
* `Papers.arxiv_2309_07406.andCost_gtBitStringCircuit`: exact non-free gate count `σ`.
* `Papers.arxiv_2309_07406.andCost_condSwapCircuit`: exact non-free gate count `σ`.
* `Papers.arxiv_2309_07406.andCost_twoSorterCircuit`: exact non-free gate count `2 * σ`.
* `Papers.arxiv_2309_07406.eval_twoSorterCircuit`: exact compare-exchange semantics.
-/

public section

namespace Papers.arxiv_2309_07406

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Zhegalkin

/-! ### Multi-party PSI functionality (`F_{mPSI,f}`, Figure 1) -/

/-- Multi-party set intersection `S₁ ∩ S₂ ∩ ... ∩ Sₘ` for `m > 0` parties (Section 2.1). -/
def multiPartyIntersection {m : ℕ} {α : Type*} [DecidableEq α]
    (hm : 0 < m) (S : Fin m → Finset α) : Finset α :=
  (S ⟨0, hm⟩).filter fun x => ∀ i : Fin m, x ∈ S i

/-- Membership in `multiPartyIntersection` holds iff an element belongs to every party's set. -/
@[simp]
theorem mem_multiPartyIntersection {m : ℕ} {α : Type*} [DecidableEq α]
    {hm : 0 < m} {S : Fin m → Finset α} {x : α} :
    x ∈ multiPartyIntersection hm S ↔ ∀ i : Fin m, x ∈ S i := by
  simp only [multiPartyIntersection, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h ⟨0, hm⟩, h⟩⟩

/-- Ideal functionality `F_{mPSI,f}` evaluating a symmetric function `f` on the intersection
`S₁ ∩ ... ∩ Sₘ` (Section 1, Figure 1). -/
def psiFunctionality {m : ℕ} {α β : Type*} [DecidableEq α]
    (hm : 0 < m) (f : Finset α → β) (S : Fin m → Finset α) : β :=
  f (multiPartyIntersection hm S)

/-- `psiFunctionality` depends only on the intersection set. -/
theorem psiFunctionality_eq_of_inter_eq {m : ℕ} {α β : Type*} [DecidableEq α]
    {hm : 0 < m} (f : Finset α → β) {S T : Fin m → Finset α}
    (h : multiPartyIntersection hm S = multiPartyIntersection hm T) :
    psiFunctionality hm f S = psiFunctionality hm f T := by
  simp only [psiFunctionality, h]

/-! ### Unsigned bitstring encoding (`BitString σ ≃ Fin (2 ^ σ)`) -/

/-- Unsigned little-endian integer value of a `σ`-bit string `x : BitString σ`. -/
def bitStringToNat : {σ : ℕ} → BitString σ → ℕ
  | 0, _ => 0
  | σ + 1, x => bitStringToNat (Fin.init x) + if x (Fin.last σ) then 2 ^ σ else 0

/-- Every `σ`-bit string encodes a natural number strictly smaller than `2 ^ σ`. -/
theorem bitStringToNat_lt : {σ : ℕ} → (x : BitString σ) → bitStringToNat x < 2 ^ σ
  | 0, _ => by simp [bitStringToNat]
  | σ + 1, x => by
    have ih := bitStringToNat_lt (Fin.init x)
    simp only [bitStringToNat, Nat.pow_succ]
    split_ifs <;> omega

/-- `bitStringToNat` at `σ = 0` is `0`. -/
@[simp]
theorem bitStringToNat_zero (x : BitString 0) : bitStringToNat x = 0 := by rfl

/-- Recursive decomposition of `bitStringToNat` isolating the most significant bit. -/
theorem bitStringToNat_succ {σ : ℕ} (x : BitString (σ + 1)) :
    bitStringToNat x = bitStringToNat (Fin.init x) + if x (Fin.last σ) then 2 ^ σ else 0 := by rfl

/-- `bitStringToNat` is injective on `BitString σ`. -/
theorem bitStringToNat_injective : {σ : ℕ} → Function.Injective (bitStringToNat (σ := σ))
  | 0, x, y, _ => funext fun i => i.elim0
  | σ + 1, x, y, h => by
    have hx := bitStringToNat_lt (Fin.init x)
    have hy := bitStringToNat_lt (Fin.init y)
    simp only [bitStringToNat] at h
    have hlast : x (Fin.last σ) = y (Fin.last σ) := by
      cases hx' : x (Fin.last σ) <;> cases hy' : y (Fin.last σ) <;> simp_all
      omega
    have hinit : bitStringToNat (Fin.init x) = bitStringToNat (Fin.init y) := by
      rw [hlast] at h
      omega
    have heq := bitStringToNat_injective hinit
    funext i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact congrFun heq j

/-- Unsigned little-endian encoding of a natural number as a `σ`-bit string. -/
def natToBitString (σ n : ℕ) : BitString σ :=
  fun i => n.testBit i.val

/-- Round-trip: `bitStringToNat (natToBitString σ n) = n % 2 ^ σ`. -/
theorem bitStringToNat_natToBitString :
    {σ : ℕ} → (n : ℕ) → bitStringToNat (natToBitString σ n) = n % 2 ^ σ
  | 0, n => by simp [bitStringToNat, Nat.mod_one]
  | σ + 1, n => by
    have ih := bitStringToNat_natToBitString (σ := σ) n
    have hinit : Fin.init (natToBitString (σ + 1) n) = natToBitString σ n := by
      funext i
      rfl
    rw [bitStringToNat_succ, hinit, ih]
    have hbit : natToBitString (σ + 1) n (Fin.last σ) = decide ((n / 2 ^ σ) % 2 = 1) := by
      simp only [natToBitString, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
    rw [hbit]
    have hdiv : n % 2 ^ (σ + 1) = n % 2 ^ σ + 2 ^ σ * ((n / 2 ^ σ) % 2) := by
      have h1 := Nat.div_add_mod n (2 ^ σ)
      have h2 := Nat.div_add_mod (n / 2 ^ σ) 2
      have hlt : n % 2 ^ σ + 2 ^ σ * ((n / 2 ^ σ) % 2) < 2 ^ (σ + 1) := by
        have hm1 : n % 2 ^ σ < 2 ^ σ := Nat.mod_lt n (by positivity)
        have hm2 : (n / 2 ^ σ) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [Nat.pow_succ]
        nlinarith
      have hdecomp : n = 2 ^ (σ + 1) * (n / 2 ^ σ / 2) +
          (n % 2 ^ σ + 2 ^ σ * ((n / 2 ^ σ) % 2)) := by
        calc n = 2 ^ σ * (n / 2 ^ σ) + n % 2 ^ σ := h1.symm
          _ = 2 ^ σ * (2 * (n / 2 ^ σ / 2) + (n / 2 ^ σ) % 2) + n % 2 ^ σ := by rw [h2]
          _ = 2 ^ (σ + 1) * (n / 2 ^ σ / 2) + (n % 2 ^ σ + 2 ^ σ * ((n / 2 ^ σ) % 2)) := by
            rw [Nat.pow_succ]; ring
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ σ) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Equivalence between `BitString σ` and `Fin (2 ^ σ)` via unsigned binary encoding. -/
def bitStringEquivFin (σ : ℕ) : BitString σ ≃ Fin (2 ^ σ) where
  toFun x := ⟨bitStringToNat x, bitStringToNat_lt x⟩
  invFun n := natToBitString σ n.val
  left_inv x := bitStringToNat_injective (by
    rw [bitStringToNat_natToBitString, Nat.mod_eq_of_lt (bitStringToNat_lt x)])
  right_inv n := Fin.ext (by
    simp only [bitStringToNat_natToBitString, Nat.mod_eq_of_lt n.isLt])

/-- Underlying natural number of `bitStringEquivFin σ x` is `bitStringToNat x`. -/
@[simp]
theorem bitStringEquivFin_val (σ : ℕ) (x : BitString σ) :
    (bitStringEquivFin σ x).val = bitStringToNat x := by rfl

/-- Strict comparison of `bitStringToNat` splits at the most significant bit. -/
theorem bitStringToNat_lt_iff_succ {σ : ℕ} (a b : BitString (σ + 1)) :
    bitStringToNat b < bitStringToNat a ↔
      (a (Fin.last σ) = true ∧ b (Fin.last σ) = false) ∨
        (a (Fin.last σ) = b (Fin.last σ) ∧
          bitStringToNat (Fin.init b) < bitStringToNat (Fin.init a)) := by
  have ha := bitStringToNat_lt (Fin.init a)
  have hb := bitStringToNat_lt (Fin.init b)
  simp only [bitStringToNat]
  cases ha' : a (Fin.last σ) <;> cases hb' : b (Fin.last σ) <;> simp <;> omega

/-- Zero (dummy) bitstring `0^σ` of length `σ`. -/
def zeroBitString (σ : ℕ) : BitString σ :=
  fun _ => false

/-- Every coordinate of `zeroBitString σ` is `false`. -/
@[simp]
theorem zeroBitString_apply (σ : ℕ) (i : Fin σ) : zeroBitString σ i = false := by rfl

/-! ### Cost functions on the Zhegalkin basis `{1, ⊕, ∧}` -/

/-- XOR-gate weight on the Zhegalkin basis: `1` for `.xor`, `0` for `.one` and `.and`. -/
def xorCost : Zhegalkin.Op → ℕ
  | .xor => 1
  | .one | .and => 0

/-- An XOR gate has `xorCost` equal to `1`. -/
@[simp] theorem xorCost_xor : xorCost .xor = 1 := by rfl

/-- An AND gate has `xorCost` equal to `0`. -/
@[simp] theorem xorCost_and : xorCost .and = 0 := by rfl

/-- A constant-`1` gate has `xorCost` equal to `0`. -/
@[simp] theorem xorCost_one : xorCost .one = 0 := by rfl

/-! ### Elementary XOR–AND circuit gadgets -/

/-- Constant-`true` circuit with `n` inputs and `0` non-free gates. -/
def constTrueCircuit (n : ℕ) : Circuit Zhegalkin.signature n 1 :=
  Circuit.oneGate (σ := Zhegalkin.signature) .one Fin.elim0

/-- Evaluating `constTrueCircuit n` always yields `true`. -/
@[simp]
theorem eval_constTrueCircuit (n : ℕ) (x : BitString n) (j : Fin 1) :
    (constTrueCircuit n).eval Zhegalkin.interpretation x j = true := by
  simp only [constTrueCircuit, Circuit.eval_oneGate, interpretation_one]

/-- `constTrueCircuit` uses `0` non-free AND gates. -/
@[simp]
theorem andCost_constTrueCircuit (n : ℕ) :
    (constTrueCircuit n).program.cost andCost = 0 := by
  simp only [constTrueCircuit, Circuit.cost_program_oneGate, andCost_one]

/-- Binary XOR gate as a `2`-input, `1`-output circuit (`0` non-free gates, `1` XOR gate). -/
def xor2Circuit : Circuit Zhegalkin.signature 2 1 :=
  Circuit.oneGate (σ := Zhegalkin.signature) .xor id

/-- Evaluating `xor2Circuit` returns `x 0 ^^ x 1`. -/
@[simp]
theorem eval_xor2Circuit (x : BitString 2) (j : Fin 1) :
    xor2Circuit.eval Zhegalkin.interpretation x j = (x 0 ^^ x 1) := by
  simp only [xor2Circuit, Circuit.eval_oneGate, interpretation_xor, id_eq]

/-- `xor2Circuit` uses `0` non-free AND gates. -/
@[simp]
theorem andCost_xor2Circuit : xor2Circuit.program.cost andCost = 0 := by
  simp only [xor2Circuit, Circuit.cost_program_oneGate, andCost_xor]

/-- `xor2Circuit` uses `1` XOR gate. -/
@[simp]
theorem xorCost_xor2Circuit : xor2Circuit.program.cost xorCost = 1 := by
  simp only [xor2Circuit, Circuit.cost_program_oneGate, xorCost_xor]

/-- Binary AND gate as a `2`-input, `1`-output circuit (`1` non-free gate). -/
def and2Circuit : Circuit Zhegalkin.signature 2 1 :=
  Circuit.oneGate (σ := Zhegalkin.signature) .and id

/-- Evaluating `and2Circuit` returns `x 0 && x 1`. -/
@[simp]
theorem eval_and2Circuit (x : BitString 2) (j : Fin 1) :
    and2Circuit.eval Zhegalkin.interpretation x j = (x 0 && x 1) := by
  simp only [and2Circuit, Circuit.eval_oneGate, interpretation_and, id_eq]

/-- `and2Circuit` uses `1` non-free AND gate. -/
@[simp]
theorem andCost_and2Circuit : and2Circuit.program.cost andCost = 1 := by
  simp only [and2Circuit, Circuit.cost_program_oneGate, andCost_and]

/-- `and2Circuit` uses `0` XOR gates. -/
@[simp]
theorem xorCost_and2Circuit : and2Circuit.program.cost xorCost = 0 := by
  simp only [and2Circuit, Circuit.cost_program_oneGate, xorCost_and]

private theorem append_one_zero {α : Type*} {n : ℕ} (u : Fin 1 → α) (v : Fin n → α) :
    Fin.append u v (0 : Fin (1 + n)) = u 0 := by
  rw [show (0 : Fin (1 + n)) = Fin.castAdd n 0 from Fin.ext rfl]
  exact Fin.append_left u v 0

private theorem append_one_one {α : Type*} {n : ℕ} (u : Fin 1 → α) (v : Fin (n + 1) → α) :
    Fin.append u v (1 : Fin (1 + (n + 1))) = v 0 := by
  rw [show (1 : Fin (1 + (n + 1))) = Fin.natAdd 1 0 from Fin.ext (by simp [Nat.mod_eq_of_lt])]
  exact Fin.append_right u v 0

private theorem append_one_two {α : Type*} {n : ℕ} (u : Fin 1 → α) (v : Fin (n + 2) → α) :
    Fin.append u v (2 : Fin (1 + (n + 2))) = v 1 := by
  rw [show (2 : Fin (1 + (n + 2))) = Fin.natAdd 1 1 from
    Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < 1 + (n + 2) by omega)])]
  exact Fin.append_right u v 1

/-- Constant-`false` circuit `1 ⊕ 1` with `n` inputs and `0` non-free gates. -/
def constFalseCircuit (n : ℕ) : Circuit Zhegalkin.signature n 1 :=
  xor2Circuit.comp ((constTrueCircuit n).append (constTrueCircuit n))

/-- Evaluating `constFalseCircuit n` always yields `false`. -/
@[simp]
theorem eval_constFalseCircuit (n : ℕ) (x : BitString n) (j : Fin 1) :
    (constFalseCircuit n).eval Zhegalkin.interpretation x j = false := by
  simp only [constFalseCircuit, Circuit.eval_comp, eval_xor2Circuit, Circuit.eval_append]
  have h0 : Fin.append ((constTrueCircuit n).eval Zhegalkin.interpretation x)
      ((constTrueCircuit n).eval Zhegalkin.interpretation x) 0 = true := by
    simpa only [eval_constTrueCircuit] using append_one_zero
      ((constTrueCircuit n).eval Zhegalkin.interpretation x)
      ((constTrueCircuit n).eval Zhegalkin.interpretation x)
  have h1 : Fin.append ((constTrueCircuit n).eval Zhegalkin.interpretation x)
      ((constTrueCircuit n).eval Zhegalkin.interpretation x) 1 = true := by
    simpa only [eval_constTrueCircuit] using append_one_one
      ((constTrueCircuit n).eval Zhegalkin.interpretation x)
      ((constTrueCircuit n).eval Zhegalkin.interpretation x)
  rw [h0, h1]
  rfl

/-- `constFalseCircuit` uses `0` non-free AND gates. -/
@[simp]
theorem andCost_constFalseCircuit (n : ℕ) :
    (constFalseCircuit n).program.cost andCost = 0 := by
  simp only [constFalseCircuit, Circuit.cost_program_comp, Circuit.cost_program_append,
    andCost_constTrueCircuit, andCost_xor2Circuit]

/-- Free Boolean NOT gate `x ⊕ 1` (`0` non-free gates). -/
def not1Circuit : Circuit Zhegalkin.signature 1 1 :=
  xor2Circuit.comp ((Circuit.id Zhegalkin.signature 1).append (constTrueCircuit 1))

/-- Evaluating `not1Circuit` returns `!x 0`. -/
@[simp]
theorem eval_not1Circuit (x : BitString 1) (j : Fin 1) :
    not1Circuit.eval Zhegalkin.interpretation x j = !(x 0) := by
  simp only [not1Circuit, Circuit.eval_comp, eval_xor2Circuit, Circuit.eval_append]
  have h0 : Fin.append ((Circuit.id Zhegalkin.signature 1).eval Zhegalkin.interpretation x)
      ((constTrueCircuit 1).eval Zhegalkin.interpretation x) 0 = x 0 := by
    simpa only [Circuit.eval_wiring, Function.comp_apply, id_eq] using append_one_zero
      ((Circuit.id Zhegalkin.signature 1).eval Zhegalkin.interpretation x)
      ((constTrueCircuit 1).eval Zhegalkin.interpretation x)
  have h1 : Fin.append ((Circuit.id Zhegalkin.signature 1).eval Zhegalkin.interpretation x)
      ((constTrueCircuit 1).eval Zhegalkin.interpretation x) 1 = true := by
    simpa only [eval_constTrueCircuit] using append_one_one
      ((Circuit.id Zhegalkin.signature 1).eval Zhegalkin.interpretation x)
      ((constTrueCircuit 1).eval Zhegalkin.interpretation x)
  rw [h0, h1, Bool.xor_true]

/-- `not1Circuit` uses `0` non-free AND gates. -/
@[simp]
theorem andCost_not1Circuit : not1Circuit.program.cost andCost = 0 := by
  simp only [not1Circuit, Circuit.cost_program_comp, Circuit.cost_program_append,
    Circuit.cost_program_wiring, andCost_constTrueCircuit, andCost_xor2Circuit]

/-- Free binary XNOR (bit equality) gate `!(x 0 ^^ x 1)` (`0` non-free gates). -/
def xnor2Circuit : Circuit Zhegalkin.signature 2 1 :=
  not1Circuit.comp xor2Circuit

/-- Evaluating `xnor2Circuit` tests bit equality `x 0 == x 1`. -/
@[simp]
theorem eval_xnor2Circuit (x : BitString 2) (j : Fin 1) :
    xnor2Circuit.eval Zhegalkin.interpretation x j = (x 0 == x 1) := by
  simp only [xnor2Circuit, Circuit.eval_comp, eval_not1Circuit, eval_xor2Circuit]
  cases x 0 <;> cases x 1 <;> rfl

/-- `xnor2Circuit` uses `0` non-free AND gates. -/
@[simp]
theorem andCost_xnor2Circuit : xnor2Circuit.program.cost andCost = 0 := by
  simp only [xnor2Circuit, Circuit.cost_program_comp, andCost_xor2Circuit, andCost_not1Circuit]

/-- Binary OR gate `!(!x 0 && !x 1)` using `1` non-free AND gate. -/
def or2Circuit : Circuit Zhegalkin.signature 2 1 :=
  not1Circuit.comp (and2Circuit.comp (not1Circuit.parallel not1Circuit))

/-- Evaluating `or2Circuit` returns `x 0 || x 1`. -/
@[simp]
theorem eval_or2Circuit (x : BitString 2) (j : Fin 1) :
    or2Circuit.eval Zhegalkin.interpretation x j = (x 0 || x 1) := by
  simp only [or2Circuit, Circuit.eval_comp, eval_not1Circuit, eval_and2Circuit,
    Circuit.eval_parallel]
  have h0 : Fin.append (not1Circuit.eval Zhegalkin.interpretation (x ∘ Fin.castAdd 1))
      (not1Circuit.eval Zhegalkin.interpretation (x ∘ Fin.natAdd 1)) 0 = !(x 0) := by
    have hcast : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
    simpa only [eval_not1Circuit, Function.comp_apply, hcast] using append_one_zero
      (not1Circuit.eval Zhegalkin.interpretation (x ∘ Fin.castAdd 1))
      (not1Circuit.eval Zhegalkin.interpretation (x ∘ Fin.natAdd 1))
  have h1 : Fin.append (not1Circuit.eval Zhegalkin.interpretation (x ∘ Fin.castAdd 1))
      (not1Circuit.eval Zhegalkin.interpretation (x ∘ Fin.natAdd 1)) 1 = !(x 1) := by
    have hnat : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
    simpa only [eval_not1Circuit, Function.comp_apply, hnat] using append_one_one
      (not1Circuit.eval Zhegalkin.interpretation (x ∘ Fin.castAdd 1))
      (not1Circuit.eval Zhegalkin.interpretation (x ∘ Fin.natAdd 1))
  rw [h0, h1]
  cases x 0 <;> cases x 1 <;> rfl

/-- `or2Circuit` uses `1` non-free AND gate. -/
@[simp]
theorem andCost_or2Circuit : or2Circuit.program.cost andCost = 1 := by
  simp only [or2Circuit, Circuit.cost_program_comp, Circuit.cost_program_parallel,
    andCost_not1Circuit, andCost_and2Circuit]

/-! ### Conjunction and disjunction fold circuits -/

/-- `(k + 1)`-ary AND-fold circuit using `k` non-free AND gates. -/
def andFoldCircuit : (k : ℕ) → Circuit Zhegalkin.signature (k + 1) 1
  | 0 => Circuit.id Zhegalkin.signature 1
  | k + 1 =>
    let sel : Fin (1 + (k + 1)) → Fin (k + 2) :=
      Fin.addCases (fun _ => 0) Fin.succ
    and2Circuit.comp (((Circuit.id Zhegalkin.signature 1).parallel (andFoldCircuit k)).comp
      (Circuit.wiring Zhegalkin.signature sel))

/-- `andFoldCircuit k` evaluates to `true` iff every input bit is `true`. -/
theorem eval_andFoldCircuit_eq_true :
    {k : ℕ} → (x : BitString (k + 1)) →
      ((andFoldCircuit k).eval Zhegalkin.interpretation x 0 = true ↔ ∀ i : Fin (k + 1), x i = true)
  | 0, x => by
    simp only [andFoldCircuit, Circuit.eval_wiring, Function.comp_apply, id_eq]
    exact ⟨fun h i => by fin_cases i; exact h, fun h => h 0⟩
  | k + 1, x => by
    have ih := eval_andFoldCircuit_eq_true (k := k) (x ∘ Fin.succ)
    simp only [andFoldCircuit, Circuit.eval_comp, eval_and2Circuit, Circuit.eval_parallel,
      Circuit.eval_wiring, Bool.and_eq_true]
    have h0 : ((Circuit.id Zhegalkin.signature 1).eval Zhegalkin.interpretation
        ((x ∘ Fin.addCases (fun _ => (0 : Fin (k + 2))) Fin.succ) ∘ Fin.castAdd (k + 1)) 0) =
        x 0 := by
      simp only [Circuit.eval_wiring, Function.comp_apply, id_eq, Fin.addCases_left]
    have h1 : (x ∘ Fin.addCases (fun _ => (0 : Fin (k + 2))) Fin.succ) ∘ Fin.natAdd 1 =
        x ∘ Fin.succ := by
      funext i
      simp only [Function.comp_apply, Fin.addCases_right]
    change (((Circuit.id Zhegalkin.signature 1).eval Zhegalkin.interpretation
        ((x ∘ Fin.addCases (fun _ => (0 : Fin (k + 2))) Fin.succ) ∘ Fin.castAdd (k + 1)) 0 = true) ∧
      ((andFoldCircuit k).eval Zhegalkin.interpretation
        ((x ∘ Fin.addCases (fun _ => (0 : Fin (k + 2))) Fin.succ) ∘ Fin.natAdd 1) 0 = true)) ↔ _
    rw [h0, h1, ih]
    exact ⟨fun ⟨hx0, hxs⟩ i => Fin.cases hx0 hxs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- `andFoldCircuit k` uses exactly `k` non-free AND gates. -/
@[simp]
theorem andCost_andFoldCircuit : (k : ℕ) → (andFoldCircuit k).program.cost andCost = k
  | 0 => by simp only [andFoldCircuit, Circuit.cost_program_wiring]
  | k + 1 => by
    simp only [andFoldCircuit, Circuit.cost_program_comp, Circuit.cost_program_parallel,
      Circuit.cost_program_wiring, andCost_andFoldCircuit k, andCost_and2Circuit,
      zero_add]

/-- `(k + 1)`-ary OR-fold circuit using `k` non-free AND gates. -/
def orFoldCircuit : (k : ℕ) → Circuit Zhegalkin.signature (k + 1) 1
  | 0 => Circuit.id Zhegalkin.signature 1
  | k + 1 =>
    let sel : Fin (1 + (k + 1)) → Fin (k + 2) :=
      Fin.addCases (fun _ => 0) Fin.succ
    or2Circuit.comp (((Circuit.id Zhegalkin.signature 1).parallel (orFoldCircuit k)).comp
      (Circuit.wiring Zhegalkin.signature sel))

/-- `orFoldCircuit k` evaluates to `true` iff some input bit is `true`. -/
theorem eval_orFoldCircuit_eq_true :
    {k : ℕ} → (x : BitString (k + 1)) →
      ((orFoldCircuit k).eval Zhegalkin.interpretation x 0 = true ↔ ∃ i : Fin (k + 1), x i = true)
  | 0, x => by
    simp only [orFoldCircuit, Circuit.eval_wiring, Function.comp_apply, id_eq]
    exact ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by fin_cases i; exact hi⟩
  | k + 1, x => by
    have ih := eval_orFoldCircuit_eq_true (k := k) (x ∘ Fin.succ)
    simp only [orFoldCircuit, Circuit.eval_comp, eval_or2Circuit, Circuit.eval_parallel,
      Circuit.eval_wiring, Bool.or_eq_true]
    have h0 : ((Circuit.id Zhegalkin.signature 1).eval Zhegalkin.interpretation
        ((x ∘ Fin.addCases (fun _ => (0 : Fin (k + 2))) Fin.succ) ∘ Fin.castAdd (k + 1)) 0) =
        x 0 := by
      simp only [Circuit.eval_wiring, Function.comp_apply, id_eq, Fin.addCases_left]
    have h1 : (x ∘ Fin.addCases (fun _ => (0 : Fin (k + 2))) Fin.succ) ∘ Fin.natAdd 1 =
        x ∘ Fin.succ := by
      funext i
      simp only [Function.comp_apply, Fin.addCases_right]
    change (((Circuit.id Zhegalkin.signature 1).eval Zhegalkin.interpretation
        ((x ∘ Fin.addCases (fun _ => (0 : Fin (k + 2))) Fin.succ) ∘ Fin.castAdd (k + 1)) 0 = true) ∨
      ((orFoldCircuit k).eval Zhegalkin.interpretation
        ((x ∘ Fin.addCases (fun _ => (0 : Fin (k + 2))) Fin.succ) ∘ Fin.natAdd 1) 0 = true)) ↔ _
    rw [h0, h1, ih]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi

/-- `orFoldCircuit k` uses exactly `k` non-free AND gates. -/
@[simp]
theorem andCost_orFoldCircuit : (k : ℕ) → (orFoldCircuit k).program.cost andCost = k
  | 0 => by simp only [orFoldCircuit, Circuit.cost_program_wiring]
  | k + 1 => by
    simp only [orFoldCircuit, Circuit.cost_program_comp, Circuit.cost_program_parallel,
      Circuit.cost_program_wiring, andCost_orFoldCircuit k, andCost_or2Circuit,
      zero_add]

/-! ### `σ`-bit equality and masking circuits -/

/-- Bitwise XNOR layer comparing `a` and `b` bit-by-bit (`0` non-free gates). -/
def bitEqLayerCircuit (σ : ℕ) : Circuit Zhegalkin.signature (σ + σ) σ :=
  Circuit.pi fun j =>
    xnor2Circuit.comp (Circuit.wiring Zhegalkin.signature ![Fin.castAdd σ j, Fin.natAdd σ j])

/-- Evaluating `bitEqLayerCircuit σ` returns the bit-by-bit equality vector. -/
@[simp]
theorem eval_bitEqLayerCircuit (σ : ℕ) (a b : BitString σ) (j : Fin σ) :
    (bitEqLayerCircuit σ).eval Zhegalkin.interpretation (Fin.append a b) j = (a j == b j) := by
  simp only [bitEqLayerCircuit, Circuit.eval_pi, Circuit.eval_comp, eval_xnor2Circuit,
    Circuit.eval_wiring, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.append_left, Fin.append_right]

/-- `bitEqLayerCircuit σ` uses `0` non-free AND gates. -/
@[simp]
theorem andCost_bitEqLayerCircuit (σ : ℕ) :
    (bitEqLayerCircuit σ).program.cost andCost = 0 := by
  simp only [bitEqLayerCircuit, Circuit.cost_program_pi, Circuit.cost_program_comp,
    Circuit.cost_program_wiring, andCost_xnor2Circuit, add_zero, Finset.sum_const_zero]

/-- `σ`-bit equality circuit comparing two `σ`-bit strings using `σ - 1` non-free AND gates. -/
def eqBitStringCircuit : (σ : ℕ) → Circuit Zhegalkin.signature (σ + σ) 1
  | 0 => constTrueCircuit 0
  | k + 1 => (andFoldCircuit k).comp (bitEqLayerCircuit (k + 1))

/-- `eqBitStringCircuit σ` evaluates to `true` iff its two `σ`-bit inputs are equal. -/
theorem eval_eqBitStringCircuit_eq_true :
    {σ : ℕ} → (a b : BitString σ) →
      ((eqBitStringCircuit σ).eval Zhegalkin.interpretation (Fin.append a b) 0 = true ↔ a = b)
  | 0, a, b => by
    simp only [eqBitStringCircuit, eval_constTrueCircuit, true_iff]
    funext i
    exact i.elim0
  | k + 1, a, b => by
    simp only [eqBitStringCircuit, Circuit.eval_comp, eval_andFoldCircuit_eq_true,
      eval_bitEqLayerCircuit, beq_iff_eq, funext_iff]

/-- Exact evaluation of `eqBitStringCircuit σ` as `decide (a = b)`. -/
@[simp]
theorem eval_eqBitStringCircuit (σ : ℕ) (a b : BitString σ) :
    (eqBitStringCircuit σ).eval Zhegalkin.interpretation (Fin.append a b) 0 = decide (a = b) := by
  cases h : (eqBitStringCircuit σ).eval Zhegalkin.interpretation (Fin.append a b) 0 with
  | true =>
    have hab := (eval_eqBitStringCircuit_eq_true a b).mp h
    simp [hab]
  | false =>
    have hne : a ≠ b := fun hab => by
      have ht := (eval_eqBitStringCircuit_eq_true a b).mpr hab
      rw [h] at ht
      cases ht
    simp [hne]

/-- `eqBitStringCircuit σ` uses exactly `σ - 1` non-free AND gates. -/
@[simp]
theorem andCost_eqBitStringCircuit :
    (σ : ℕ) → (eqBitStringCircuit σ).program.cost andCost = σ - 1
  | 0 => by simp only [eqBitStringCircuit, andCost_constTrueCircuit, Nat.zero_sub]
  | k + 1 => by
    simp only [eqBitStringCircuit, Circuit.cost_program_comp, andCost_bitEqLayerCircuit,
      andCost_andFoldCircuit, zero_add, Nat.add_sub_cancel]

/-- `σ`-bit masking circuit `(flag, x) ↦ if flag then x else 0^σ` using `σ` non-free AND gates. -/
def maskBitStringCircuit (σ : ℕ) : Circuit Zhegalkin.signature (1 + σ) σ :=
  Circuit.pi fun j =>
    and2Circuit.comp (Circuit.wiring Zhegalkin.signature ![Fin.castAdd σ 0, Fin.natAdd 1 j])

/-- Evaluating `maskBitStringCircuit σ` returns `x` when `flag = true` and `0^σ` otherwise. -/
@[simp]
theorem eval_maskBitStringCircuit (σ : ℕ) (flag : Bool) (x : BitString σ) :
    (maskBitStringCircuit σ).eval Zhegalkin.interpretation (Fin.append ![flag] x) =
      if flag then x else zeroBitString σ := by
  funext j
  simp only [maskBitStringCircuit, Circuit.eval_pi, Circuit.eval_comp, eval_and2Circuit,
    Circuit.eval_wiring, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.append_left, Fin.append_right]
  cases flag <;> rfl

/-- `maskBitStringCircuit σ` uses exactly `σ` non-free AND gates. -/
@[simp]
theorem andCost_maskBitStringCircuit (σ : ℕ) :
    (maskBitStringCircuit σ).program.cost andCost = σ := by
  simp only [maskBitStringCircuit, Circuit.cost_program_pi, Circuit.cost_program_comp,
    Circuit.cost_program_wiring, andCost_and2Circuit, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-! ### 1-bit and `σ`-bit Comparator, CondSwap, and 2-Sorter (Section 4.1, Figure 4) -/

/-- 1-bit CondSwap circuit (Figure 4c): on `(s, a, b)` computes `t = s ∧ (a ⊕ b)` and outputs
`(a ⊕ t, b ⊕ t)`, using `1` non-free AND gate. -/
def condSwapBitCircuit : Circuit Zhegalkin.signature 3 2 :=
  let xorAB : Circuit Zhegalkin.signature 3 1 :=
    xor2Circuit.comp (Circuit.wiring Zhegalkin.signature ![1, 2])
  let sAndXor : Circuit Zhegalkin.signature 3 1 :=
    and2Circuit.comp ((Circuit.wiring Zhegalkin.signature ![0]).append xorAB)
  let stage1 : Circuit Zhegalkin.signature 3 3 :=
    sAndXor.append (Circuit.wiring Zhegalkin.signature ![1, 2])
  let outA : Circuit Zhegalkin.signature 3 1 :=
    xor2Circuit.comp (Circuit.wiring Zhegalkin.signature ![1, 0])
  let outB : Circuit Zhegalkin.signature 3 1 :=
    xor2Circuit.comp (Circuit.wiring Zhegalkin.signature ![2, 0])
  (outA.append outB).comp stage1

/-- Evaluating `condSwapBitCircuit` swaps `(a, b)` iff `s = true`. -/
@[simp]
theorem eval_condSwapBitCircuit (s a b : Bool) :
    condSwapBitCircuit.eval Zhegalkin.interpretation ![s, a, b] =
      if s then ![b, a] else ![a, b] := by
  have hst :
      ((and2Circuit.comp ((Circuit.wiring Zhegalkin.signature ![0]).append
        (xor2Circuit.comp (Circuit.wiring Zhegalkin.signature ![1, 2])))).append
        (Circuit.wiring Zhegalkin.signature ![1, 2])).eval Zhegalkin.interpretation ![s, a, b] =
        ![s && (a ^^ b), a, b] := by
    funext i
    simp only [Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring]
    cases i using Fin.addCases with
    | left k =>
      fin_cases k
      rw [Fin.append_left, eval_and2Circuit]
      change (Fin.append (![s, a, b] ∘ ![0])
          (xor2Circuit.eval Zhegalkin.interpretation (![s, a, b] ∘ ![1, 2])) 0 &&
        Fin.append (![s, a, b] ∘ ![0])
          (xor2Circuit.eval Zhegalkin.interpretation (![s, a, b] ∘ ![1, 2])) 1) = _
      rw [append_one_zero, append_one_one, eval_xor2Circuit]
      rfl
    | right k =>
      rw [Fin.append_right]
      fin_cases k <;> rfl
  funext j
  simp only [condSwapBitCircuit, Circuit.eval_comp, hst, Circuit.eval_append]
  cases j using Fin.addCases (m := 1) (n := 1) with
  | left k =>
    fin_cases k
    rw [Fin.append_left]
    simp only [eval_xor2Circuit, Circuit.eval_wiring, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    cases s <;> cases a <;> cases b <;> rfl
  | right k =>
    fin_cases k
    rw [Fin.append_right]
    simp only [eval_xor2Circuit, Circuit.eval_wiring, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases s <;> cases a <;> cases b <;> rfl

/-- `condSwapBitCircuit` uses exactly `1` non-free AND gate. -/
@[simp]
theorem andCost_condSwapBitCircuit :
    condSwapBitCircuit.program.cost andCost = 1 := by
  simp only [condSwapBitCircuit, Circuit.cost_program_comp, Circuit.cost_program_append,
    Circuit.cost_program_wiring, andCost_xor2Circuit, andCost_and2Circuit]

/-- `σ`-bit CondSwap circuit (Figure 4c): conditionally swaps two `σ`-bit strings using `σ`
non-free AND gates. -/
def condSwapCircuit (σ : ℕ) : Circuit Zhegalkin.signature (1 + (σ + σ)) (σ + σ) :=
  let gather : Fin (σ * 3) → Fin (1 + (σ + σ)) := fun idx =>
    let p := finProdFinEquiv.symm idx
    match p.2 with
    | ⟨0, _⟩ => Fin.castAdd (σ + σ) 0
    | ⟨1, _⟩ => Fin.natAdd 1 (Fin.castAdd σ p.1)
    | ⟨2, _⟩ => Fin.natAdd 1 (Fin.natAdd σ p.1)
  let scatter : Fin (σ + σ) → Fin (σ * 2) :=
    Fin.addCases (fun j => finProdFinEquiv (j, 0)) (fun j => finProdFinEquiv (j, 1))
  (Circuit.wiring Zhegalkin.signature scatter).comp
    ((condSwapBitCircuit.replicate σ).comp (Circuit.wiring Zhegalkin.signature gather))

/-- Evaluating `condSwapCircuit σ` swaps `a` and `b` iff `s = true`. -/
@[simp]
theorem eval_condSwapCircuit (σ : ℕ) (s : Bool) (a b : BitString σ) :
    (condSwapCircuit σ).eval Zhegalkin.interpretation (Fin.append ![s] (Fin.append a b)) =
      if s then Fin.append b a else Fin.append a b := by
  have hblk (j : Fin σ) :
      BitString.block (Fin.append ![s] (Fin.append a b) ∘ fun idx : Fin (σ * 3) =>
        let p := finProdFinEquiv.symm idx
        match p.2 with
        | ⟨0, _⟩ => Fin.castAdd (σ + σ) 0
        | ⟨1, _⟩ => Fin.natAdd 1 (Fin.castAdd σ p.1)
        | ⟨2, _⟩ => Fin.natAdd 1 (Fin.natAdd σ p.1)) j = ![s, a j, b j] := by
    funext k
    simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.append_left, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.append_right, Fin.append_left, Matrix.cons_val_one,
        Matrix.cons_val_zero]
    · simp only [Fin.reduceFinMk, Fin.append_right, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
  funext i
  cases i using Fin.addCases with
  | left j =>
    simp only [condSwapCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Fin.addCases_left, Circuit.eval_replicate_apply, hblk, eval_condSwapBitCircuit]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Matrix.cons_val_zero, Fin.append_left]
  | right j =>
    simp only [condSwapCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Fin.addCases_right, Circuit.eval_replicate_apply, hblk, eval_condSwapBitCircuit]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.append_right]

/-- `condSwapCircuit σ` uses exactly `σ` non-free AND gates. -/
@[simp]
theorem andCost_condSwapCircuit (σ : ℕ) :
    (condSwapCircuit σ).program.cost andCost = σ := by
  simp only [condSwapCircuit, Circuit.cost_program_comp, Circuit.cost_program_replicate,
    Circuit.cost_program_wiring, andCost_condSwapBitCircuit, zero_add, add_zero, mul_one]

/-- 1-bit Comparator cell (Figure 4b): on `(c, a, b)` computes `c ⊕ ((a ⊕ c) ∧ ((¬b) ⊕ c))`
using `1` non-free AND gate. -/
def gtBitCircuit : Circuit Zhegalkin.signature 3 1 :=
  let aXorC : Circuit Zhegalkin.signature 3 1 :=
    xor2Circuit.comp (Circuit.wiring Zhegalkin.signature ![1, 0])
  let notB : Circuit Zhegalkin.signature 3 1 :=
    not1Circuit.comp (Circuit.wiring Zhegalkin.signature ![2])
  let notBXorC : Circuit Zhegalkin.signature 3 1 :=
    xor2Circuit.comp (notB.append (Circuit.wiring Zhegalkin.signature ![0]))
  let midAnd : Circuit Zhegalkin.signature 3 1 :=
    and2Circuit.comp (aXorC.append notBXorC)
  xor2Circuit.comp ((Circuit.wiring Zhegalkin.signature ![0]).append midAnd)

/-- Evaluating `gtBitCircuit` returns `(a && !b) || ((a == b) && c)`. -/
@[simp]
theorem eval_gtBitCircuit (c a b : Bool) :
    gtBitCircuit.eval Zhegalkin.interpretation ![c, a, b] 0 =
      ((a && !b) || ((a == b) && c)) := by
  simp only [gtBitCircuit, Circuit.eval_comp, eval_xor2Circuit, Circuit.eval_append]
  rw [append_one_zero, append_one_one]
  simp only [eval_and2Circuit, Circuit.eval_wiring]
  rw [append_one_zero, append_one_one]
  simp only [eval_xor2Circuit]
  rw [append_one_zero, append_one_one]
  simp only [eval_not1Circuit]
  cases c <;> cases a <;> cases b <;> rfl

/-- `gtBitCircuit` uses exactly `1` non-free AND gate. -/
@[simp]
theorem andCost_gtBitCircuit : gtBitCircuit.program.cost andCost = 1 := by
  simp only [gtBitCircuit, Circuit.cost_program_comp, Circuit.cost_program_append,
    Circuit.cost_program_wiring, andCost_xor2Circuit, andCost_not1Circuit, andCost_and2Circuit]

/-- `σ`-bit unsigned comparator circuit (Figure 4b): evaluates `bitStringToNat b < bitStringToNat a`
using `σ` non-free AND gates. -/
def gtBitStringCircuit : (σ : ℕ) → Circuit Zhegalkin.signature (σ + σ) 1
  | 0 => constFalseCircuit 0
  | σ + 1 =>
    let lowSel : Fin (σ + σ) → Fin ((σ + 1) + (σ + 1)) :=
      Fin.addCases (fun j => Fin.castAdd (σ + 1) j.castSucc)
        (fun j => Fin.natAdd (σ + 1) j.castSucc)
    let lowGt : Circuit Zhegalkin.signature ((σ + 1) + (σ + 1)) 1 :=
      (gtBitStringCircuit σ).comp (Circuit.wiring Zhegalkin.signature lowSel)
    let msbSel : Fin 2 → Fin ((σ + 1) + (σ + 1)) :=
      ![Fin.castAdd (σ + 1) (Fin.last σ), Fin.natAdd (σ + 1) (Fin.last σ)]
    gtBitCircuit.comp (lowGt.append (Circuit.wiring Zhegalkin.signature msbSel))

/-- `gtBitStringCircuit σ` computes `decide (bitStringToNat b < bitStringToNat a)`. -/
@[simp]
theorem eval_gtBitStringCircuit :
    {σ : ℕ} → (a b : BitString σ) →
      (gtBitStringCircuit σ).eval Zhegalkin.interpretation (Fin.append a b) 0 =
        decide (bitStringToNat b < bitStringToNat a)
  | 0, a, b => by
    simp [gtBitStringCircuit, bitStringToNat]
  | σ + 1, a, b => by
    have ih := eval_gtBitStringCircuit (Fin.init a) (Fin.init b)
    have hlow : (Fin.append a b ∘ Fin.addCases (fun j : Fin σ => Fin.castAdd (σ + 1) j.castSucc)
        (fun j : Fin σ => Fin.natAdd (σ + 1) j.castSucc)) =
        Fin.append (Fin.init a) (Fin.init b) := by
      funext i
      cases i using Fin.addCases with
      | left j =>
        simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, Fin.init]
      | right j =>
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, Fin.init]
    have hvec : Fin.append
        ((gtBitStringCircuit σ).eval Zhegalkin.interpretation
          (Fin.append (Fin.init a) (Fin.init b)))
        (Fin.append a b ∘
          ![Fin.castAdd (σ + 1) (Fin.last σ), Fin.natAdd (σ + 1) (Fin.last σ)]) =
        ![decide (bitStringToNat (Fin.init b) < bitStringToNat (Fin.init a)),
          a (Fin.last σ), b (Fin.last σ)] := by
      funext i
      fin_cases i
      · change ((gtBitStringCircuit σ).eval Zhegalkin.interpretation
          (Fin.append (Fin.init a) (Fin.init b))) 0 = _
        exact ih
      · change Fin.append a b (Fin.castAdd (σ + 1) (Fin.last σ)) = a (Fin.last σ)
        exact Fin.append_left a b (Fin.last σ)
      · change Fin.append a b (Fin.natAdd (σ + 1) (Fin.last σ)) = b (Fin.last σ)
        exact Fin.append_right a b (Fin.last σ)
    simp only [gtBitStringCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
      hlow, hvec, eval_gtBitCircuit]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq, bitStringToNat_lt_iff_succ]

/-- `gtBitStringCircuit σ` uses exactly `σ` non-free AND gates. -/
@[simp]
theorem andCost_gtBitStringCircuit :
    (σ : ℕ) → (gtBitStringCircuit σ).program.cost andCost = σ
  | 0 => by simp only [gtBitStringCircuit, andCost_constFalseCircuit]
  | σ + 1 => by
    simp only [gtBitStringCircuit, Circuit.cost_program_comp, Circuit.cost_program_append,
      Circuit.cost_program_wiring, andCost_gtBitStringCircuit σ, andCost_gtBitCircuit,
      zero_add, add_zero]

/-- `σ`-bit 2-Sorter circuit (Section 4.1, Figure 4a): combines `gtBitStringCircuit σ` and
`condSwapCircuit σ` to order two `σ`-bit strings using `2 * σ` non-free AND gates. -/
def twoSorterCircuit (σ : ℕ) : Circuit Zhegalkin.signature (σ + σ) (σ + σ) :=
  (condSwapCircuit σ).comp ((gtBitStringCircuit σ).append (Circuit.id Zhegalkin.signature (σ + σ)))

/-- Evaluating `twoSorterCircuit σ` outputs `(a, b)` in ascending `bitStringToNat` order. -/
@[simp]
theorem eval_twoSorterCircuit (σ : ℕ) (a b : BitString σ) :
    (twoSorterCircuit σ).eval Zhegalkin.interpretation (Fin.append a b) =
      if bitStringToNat b < bitStringToNat a then Fin.append b a else Fin.append a b := by
  have hflag :
      (gtBitStringCircuit σ).eval Zhegalkin.interpretation (Fin.append a b) =
        ![decide (bitStringToNat b < bitStringToNat a)] := by
    funext i
    fin_cases i
    exact eval_gtBitStringCircuit a b
  have hid : (Circuit.id Zhegalkin.signature (σ + σ)).eval Zhegalkin.interpretation
      (Fin.append a b) = Fin.append a b := by
    simp only [Circuit.eval_wiring, Function.comp_id]
  simp only [twoSorterCircuit, Circuit.eval_comp, Circuit.eval_append, hflag, hid,
    eval_condSwapCircuit, decide_eq_true_eq]

/-- `twoSorterCircuit σ` uses exactly `2 * σ` non-free AND gates (Section 4.1, L692). -/
@[simp]
theorem andCost_twoSorterCircuit (σ : ℕ) :
    (twoSorterCircuit σ).program.cost andCost = 2 * σ := by
  simp only [twoSorterCircuit, Circuit.cost_program_comp, Circuit.cost_program_append,
    Circuit.cost_program_wiring, andCost_gtBitStringCircuit, andCost_condSwapCircuit,
    add_zero]
  omega

end Papers.arxiv_2309_07406
