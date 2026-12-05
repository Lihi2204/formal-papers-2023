module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.StackStepCircuits
public import Papers.arxiv_2310_17762.StretchAvoid
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.EncLen

/-!
# Uniform Truth-Table Generators `TTOracle` and `TT`

Unrolls the stack-machine step circuits from `StackStepCircuits.lean` to construct the uniform
relativized truth-table generator `TTOracle n s` and the plain De Morgan truth-table generator
`TT n s` (`Definition [CHR23, §2.3]`, `ECCC_4_4_2024.tex:692-694`), proves their polynomial-time
uniformity in unary `(N, n, s)`, and proves that every circuit of size at most `s` has its truth
table in the image of `TTOracle n s` (respectively `TT n s`).

## Main definitions

* `bitsToNatLE`, `cappedTwoPow`, `cappedBitsToNat`: little-endian bit-vector indexing and
  polynomial-time capped helpers.
* `TTOracleAux`, `TTOracle`: relativized truth-table generator circuit over `oracleSignature`
  mapping `stackOracleLen n s`-bit stack programs to `2 ^ n`-bit truth tables.
* `TTAux`, `TT`: plain De Morgan truth-table generator circuit over `signature` mapping
  `stackPlainLen n s = (s + 1)(7 + ⌈log₂(n + s)⌉)`-bit stack programs to `2 ^ n`-bit truth tables.

## Main results

* `computableCircuitCode_TTOracleAux`, `computableCircuitCode_TTAux`: uniform polynomial-time
  construction of `TTOracleAux N n s` and `TTAux N n s` in unary `(N, n, s)` (hence `poly(2 ^ n)`
  when `N = 2 ^ n`).
* `TTOracle_covers_oracleCircuit`, `TT_covers_plainCircuit`: every circuit of size at most `s` has
  its truth table in the image of `TTOracle n s` (respectively `TT n s`).
* `computableInPolyTime_TTOracleInst`, `computableInPolyTime_TTInst`: uniform polynomial-time
  construction of the full `OracleCircuitInst` and `CircuitInst` truth-table instances.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Filter

/-! ### Bit-Vector / Index Arithmetic Helpers -/

/-- Little-endian natural value of a bit list (`b₀ + 2 b₁ + ...`). -/
@[expose] def bitsToNatLE : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNatLE bs

/-- Little-endian natural value of a length-`n` bit vector is strictly less than `2 ^ n`. -/
theorem bitsToNatLE_lt {l : List Bool} : bitsToNatLE l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNatLE]
  | cons b bs ih =>
    simp only [bitsToNatLE, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Bit `i` of `bitsToNatLE (List.ofFn x)` equals `x i`. -/
theorem testBit_bitsToNatLE_ofFn {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (bitsToNatLE (List.ofFn x)).testBit i.val = x i := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rw [List.ofFn_succ, bitsToNatLE]
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases x 0 <;> simp
    | succ j =>
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if x 0 then 1 else 0) + 2 * bitsToNatLE (List.ofFn fun k : Fin m => x k.succ)) /
          2 = bitsToNatLE (List.ofFn fun k : Fin m => x k.succ) := by
        cases x 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      rw [hdiv]
      exact ih (fun k => x k.succ) j

/-- Capped power of two `min (2 ^ n) cap`, computable in unary polynomial time in `(n, cap)`. -/
@[expose] def cappedTwoPow (n cap : ℕ) : ℕ :=
  (fun cur => min (2 * cur) cap)^[n] (min 1 cap)

/-- `cappedTwoPow n cap` equals `min (2 ^ n) cap`. -/
theorem cappedTwoPow_eq (n cap : ℕ) : cappedTwoPow n cap = min (2 ^ n) cap := by
  unfold cappedTwoPow
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]
    omega

/-- `cappedTwoPow` is computable in polynomial time from unary `(n, cap)`. -/
theorem computableInPolyTime_cappedTwoPow {α : Type} {enc : α ↪ List Bool}
    {n cap : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hcap : ComputableInPolyTime cap enc encUnary) :
    ComputableInPolyTime (fun a => cappedTwoPow (n a) (cap a)) enc encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => min (2 * p.2) p.1)
      (encPair encUnary encUnary) encUnary := by
    have h1 := ComputableInPolyTime.fst encUnary encUnary
    have h2 := ComputableInPolyTime.snd encUnary encUnary
    exact ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_mul' (.const 2) h2).prod h1)
  have hinit : ComputableInPolyTime (fun a => min 1 (cap a)) enc encUnary :=
    ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.const 1).prod hcap)
  have hboundPoly : PolyBounded (fun a => (enc a).length) (fun a => (encUnary (cap a)).length) :=
    hcap.polyBounded.mono fun a => by
      have : (encUnary (cap a)).length = cap a := List.length_replicate; omega
  refine ComputableInPolyTime.iterateWith
    (step := fun c => fun cur => min (2 * cur) c)
    hcap hn hinit hstep hboundPoly fun a i _ => ?_
  have hle : ((fun cur => min (2 * cur) (cap a))^[i] (min 1 (cap a))) ≤ cap a := by
    cases i with
    | zero => simp
    | succ j => rw [Function.iterate_succ_apply']; exact Nat.min_le_right _ _
  have h1 : (encUnary ((fun cur => min (2 * cur) (cap a))^[i] (min 1 (cap a)))).length =
      ((fun cur => min (2 * cur) (cap a))^[i] (min 1 (cap a))) := List.length_replicate
  have h2 : (encUnary (cap a)).length = cap a := List.length_replicate
  omega

/-- Capped little-endian natural value of a bit list, computed in unary via MSB-first fold. -/
private def cappedBitsToNatStep (cap : ℕ) (st : List Bool × ℕ) : List Bool × ℕ :=
  match st.1 with
  | [] => ([], st.2)
  | b :: bs => (bs, min (2 * st.2 + if b then 1 else 0) cap)

/-- `cappedBitsToNat x cap` equals `min (bitsToNatLE x) cap`. -/
def cappedBitsToNat (x : List Bool) (cap : ℕ) : ℕ :=
  ((cappedBitsToNatStep cap)^[x.length] (x.reverse, 0)).2

/-- Exact value of `cappedBitsToNat x cap`. -/
theorem cappedBitsToNat_eq (x : List Bool) (cap : ℕ) :
    cappedBitsToNat x cap = min (bitsToNatLE x) cap := by
  have haux : ∀ (l : List Bool) (acc : ℕ), acc ≤ cap →
      ((cappedBitsToNatStep cap)^[l.length] (l, acc)).2 =
        min (2 ^ l.length * acc + bitsToNatLE l.reverse) cap := by
    intro l
    induction l with
    | nil =>
      intro acc hacc
      have h0 : bitsToNatLE ([] : List Bool) = 0 := rfl
      simp [h0, Nat.min_eq_left hacc]
    | cons b bs ih =>
      intro acc _
      rw [List.length_cons, Function.iterate_succ_apply]
      dsimp only [cappedBitsToNatStep]
      rw [ih (min (2 * acc + if b then 1 else 0) cap) (Nat.min_le_right _ _)]
      have hrev : bitsToNatLE (b :: bs).reverse =
          bitsToNatLE bs.reverse + 2 ^ bs.length * (if b then 1 else 0) := by
        have happ : ∀ (u v : List Bool),
            bitsToNatLE (u ++ v) = bitsToNatLE u + 2 ^ u.length * bitsToNatLE v := by
          intro u v
          induction u with
          | nil => simp [bitsToNatLE]
          | cons c cs ihu =>
            simp only [List.cons_append, bitsToNatLE, List.length_cons, Nat.pow_succ, ihu]
            ring
        rw [List.reverse_cons, happ, List.length_reverse]
        simp [bitsToNatLE]
      rw [hrev, Nat.pow_succ]
      by_cases hle : 2 * acc + (if b then 1 else 0) ≤ cap
      · rw [Nat.min_eq_left hle]
        congr 1; ring
      · rw [Nat.min_eq_right (le_of_not_ge hle)]
        have hpos : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
        have h1 : cap ≤ 2 ^ bs.length * cap + bitsToNatLE bs.reverse := by nlinarith
        have h2 : cap ≤ 2 ^ bs.length * 2 * acc +
            (bitsToNatLE bs.reverse + 2 ^ bs.length * if b then 1 else 0) := by nlinarith
        rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
  unfold cappedBitsToNat
  have h := haux x.reverse 0 (Nat.zero_le cap)
  rw [List.length_reverse, List.reverse_reverse, Nat.mul_zero, Nat.zero_add] at h
  exact h

/-- `cappedBitsToNat` is computable in polynomial time from `(x, cap)`. -/
theorem computableInPolyTime_cappedBitsToNat {α : Type} {enc : α ↪ List Bool}
    {x : α → List Bool} {cap : α → ℕ}
    (hx : ComputableInPolyTime x enc encBits)
    (hcap : ComputableInPolyTime cap enc encUnary) :
    ComputableInPolyTime (fun a => cappedBitsToNat (x a) (cap a)) enc encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × (List Bool × ℕ) => cappedBitsToNatStep p.1 p.2)
      (encPair encUnary (encPair encBits encUnary)) (encPair encBits encUnary) := by
    let encP := encPair encUnary (encPair encBits encUnary)
    have hcapP := ComputableInPolyTime.fst encUnary (encPair encBits encUnary)
    have hstP := ComputableInPolyTime.snd encUnary (encPair encBits encUnary)
    have hl := hstP.fst'
    have hacc := hstP.snd'
    have hnil := ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits_comp hl)
      (.const 0)
    have hhead := ComputableInPolyTime.bitsGetDWithInput hl (.const 0) false
    have htail := ComputableInPolyTime.bitsDropWithInput hl (.const 1)
    have hbitU : ComputableInPolyTime
        (fun p : ℕ × (List Bool × ℕ) => if p.2.1.getD 0 false then 1 else 0) encP encUnary :=
      ComputableInPolyTime.ite' hhead (.const 1) (.const 0)
    have hnextAcc : ComputableInPolyTime
        (fun p : ℕ × (List Bool × ℕ) =>
          min (2 * p.2.2 + if p.2.1.getD 0 false then 1 else 0) p.1) encP encUnary :=
      ComputableInPolyTime.unary_min.comp
        ((ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 2) hacc) hbitU).prod hcapP)
    have hres := ComputableInPolyTime.ite' hnil hstP (htail.prod hnextAcc)
    refine hres.of_enc_eq fun p => congrArg (encPair encBits encUnary) ?_
    rcases p with ⟨c, l, acc⟩
    cases l with
    | nil => simp [cappedBitsToNatStep]
    | cons b bs => simp [cappedBitsToNatStep]
  have hrev : ComputableInPolyTime (fun a => (x a).reverse) enc encBits :=
    ComputableInPolyTime.bitsReverse.comp hx
  have hinit : ComputableInPolyTime (fun a => ((x a).reverse, 0)) enc (encPair encBits encUnary) :=
    hrev.prod (.const 0)
  have hcnt : ComputableInPolyTime (fun a => (x a).length) enc encUnary :=
    ComputableInPolyTime.length_bits_comp hx
  have hboundPoly : PolyBounded (fun a => (enc a).length)
      (fun a => 2 * (x a).length + 1 + cap a) :=
    (((PolyBounded.const 2).mul hcnt.polyBounded).add (.const 1)).add hcap.polyBounded
  have hiter := ComputableInPolyTime.iterateWith
    (step := fun c => cappedBitsToNatStep c)
    hcap hcnt hinit hstep hboundPoly fun a i _ => by
      have hinv : ∀ k,
          (((cappedBitsToNatStep (cap a))^[k] ((x a).reverse, 0)).1.length ≤ (x a).length) ∧
          (((cappedBitsToNatStep (cap a))^[k] ((x a).reverse, 0)).2 ≤ cap a) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          rcases hst : (cappedBitsToNatStep (cap a))^[k] ((x a).reverse, 0) with ⟨l, acc⟩
          rw [hst] at ihk
          cases l with
          | nil => exact ihk
          | cons b bs =>
            dsimp only [cappedBitsToNatStep]
            exact ⟨by simp at ihk ⊢; omega, Nat.min_le_right _ _⟩
      obtain ⟨hlLe, haLe⟩ := hinv i
      rw [length_encPair]
      have h1 : (encBits ((cappedBitsToNatStep (cap a))^[i] ((x a).reverse, 0)).1).length =
          ((cappedBitsToNatStep (cap a))^[i] ((x a).reverse, 0)).1.length := rfl
      have h2 : (encUnary ((cappedBitsToNatStep (cap a))^[i] ((x a).reverse, 0)).2).length =
          ((cappedBitsToNatStep (cap a))^[i] ((x a).reverse, 0)).2 := List.length_replicate
      omega
  exact (ComputableInPolyTime.snd encBits encUnary).comp hiter

/-! ### Initial Hardware-State Circuit and Polymorphic Step Unrolling -/

/-- Constant-bit circuit producing the initial hardware state `encodeHState n s W (init n s x)`. -/
@[expose] def initHStateCircuit (m n s W : ℕ) (x : Fin n → Bool) :
    Circuit signature m (stateWidth n s W) :=
  Circuit.pi fun idx : Fin (stateWidth n s W) =>
    constBitCircuit m (encodeHState n s W (StackMachineState.init n s x) idx)

/-- `initHStateCircuit` always evaluates to `encodeHState n s W (StackMachineState.init n s x)`. -/
theorem eval_initHStateCircuit (m n s W : ℕ) (x : Fin n → Bool) (w : Fin m → Bool) :
    (initHStateCircuit m n s W x).eval interpretation w =
      encodeHState n s W (StackMachineState.init n s x) := by
  funext idx
  simp [initHStateCircuit, Circuit.eval_pi, eval_constBitCircuit]

/-- Polynomial-time code generation for `initHStateCircuit` evaluated at bit expansion of `j`. -/
private theorem computableCircuitCode_initHStateCircuit {α : Type} {enc : α ↪ List Bool}
    {m n s W j : α → ℕ}
    (hm : ComputableInPolyTime m enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    Circuit.ComputableCircuitCode
      (fun a => initHStateCircuit (m a) (n a) (s a) (W a) fun i : Fin (n a) =>
        (j a).testBit i.val)
      enc Boolean.encOp := by
  unfold initHStateCircuit
  have hstU : ComputableInPolyTime (fun a => stateWidth (n a) (s a) (W a)) enc encUnary := by
    simp_rw [stateWidth_eq]; fun_prop
  apply Circuit.computableCircuitCode_pi hm hstU
  let encQ := Circuit.encWithFinUnary enc fun a => stateWidth (n a) (s a) (W a)
  have hfst := Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := encQ))
  have hidxU := Circuit.computableInPolyTime_withFinUnary_val
    (ComputableInPolyTime.id' (encIn := encQ))
  have hmQ := hm.comp hfst
  have hnQ := hn.comp hfst
  have hsQ := hs.comp hfst
  have hWQ := hW.comp hfst
  have hjQ := hj.comp hfst
  have hltU : ∀ {f g : (Σ a, Fin (stateWidth (n a) (s a) (W a))) → ℕ},
      ComputableInPolyTime f encQ encUnary → ComputableInPolyTime g encQ encUnary →
      ComputableInPolyTime (fun q => decide (f q < g q)) encQ encBool := fun hf hg =>
    (ComputableInPolyTime.unary_lt.comp (hf.prod hg)).of_enc_eq fun _ => rfl
  have heqU : ∀ {f g : (Σ a, Fin (stateWidth (n a) (s a) (W a))) → ℕ},
      ComputableInPolyTime f encQ encUnary → ComputableInPolyTime g encQ encUnary →
      ComputableInPolyTime (fun q => decide (f q = g q)) encQ encBool := fun {f g} hf hg =>
    (ComputableInPolyTime.unary_beq hf hg).of_enc_eq fun q =>
      congrArg encBool (by cases h : f q == g q <;> simp_all)
  have hnotLtW : ComputableInPolyTime (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
      !decide (q.2.val < W q.1)) encQ encBool :=
    ComputableInPolyTime.bool_not.comp (hltU hidxU hWQ)
  have hltWn : ComputableInPolyTime (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
      decide (q.2.val < W q.1 + n q.1)) encQ encBool :=
    hltU hidxU (ComputableInPolyTime.unary_add' hWQ hnQ)
  have hinM : ComputableInPolyTime (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
      !decide (q.2.val < W q.1) && decide (q.2.val < W q.1 + n q.1)) encQ encBool :=
    ComputableInPolyTime.bool_and.comp (hnotLtW.prod hltWn)
  have htb : ComputableInPolyTime (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
      (j q.1).testBit (q.2.val - W q.1)) encQ encBool :=
    ComputableInPolyTime.unary_testBit' hjQ (ComputableInPolyTime.unary_sub' hidxU hWQ)
  have hmp0 := heqU hidxU (by fun_prop : ComputableInPolyTime
    (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) => W q.1 + (n q.1 + s q.1)) encQ encUnary)
  have hap0 := heqU hidxU (by fun_prop : ComputableInPolyTime
    (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
      W q.1 + (n q.1 + s q.1) + (s q.1 + 1)) encQ encUnary)
  have hqp0 := heqU hidxU (by fun_prop : ComputableInPolyTime
    (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
      W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1) encQ encUnary)
  have hptr : ComputableInPolyTime (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
      (decide (q.2.val = W q.1 + (n q.1 + s q.1)) ||
        decide (q.2.val = W q.1 + (n q.1 + s q.1) + (s q.1 + 1))) ||
      decide (q.2.val = W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1))
      encQ encBool :=
    ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.bool_or.comp (hmp0.prod hap0)).prod hqp0)
  have hbit : ComputableInPolyTime
      (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
        decide (encodeHState (n q.1) (s q.1) (W q.1)
          (StackMachineState.init (n q.1) (s q.1) fun i => (j q.1).testBit i.val) q.2 = true))
      encQ encBool := by
    have hcalc := ComputableInPolyTime.ite' hinM htb hptr
    refine hcalc.of_enc_eq fun q => congrArg encBool ?_
    rw [encodeHState_eq]
    simp only [StackMachineState.init_stack, StackMachineState.init_mem,
      StackMachineState.init_mPtr, StackMachineState.init_aPtr, StackMachineState.init_qBuf]
    by_cases h1 : q.2.val < W q.1
    · have hne1 : q.2.val ≠ W q.1 + (n q.1 + s q.1) := by omega
      have hne2 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) := by omega
      have hne3 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 := by omega
      simp [h1, hne1, hne2, hne3]
    · by_cases h2 : q.2.val < W q.1 + n q.1
      · have h2' : q.2.val < W q.1 + (n q.1 + s q.1) := by omega
        have hi : q.2.val - W q.1 < n q.1 := by omega
        simp only [h1, h2, h2', ↓reduceIte, decide_true, Bool.decide_eq_true]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi]),
          List.getElem?_eq_getElem (by simp [hi]), List.getElem_ofFn]
        rfl
      · by_cases h3 : q.2.val < W q.1 + (n q.1 + s q.1)
        · have hne1 : q.2.val ≠ W q.1 + (n q.1 + s q.1) := by omega
          have hne2 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) := by omega
          have hne3 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 := by
            omega
          simp only [h1, h2, h3, hne1, hne2, hne3, ↓reduceIte, decide_false, Bool.not_false,
            Bool.and_false, Bool.false_eq_true, Bool.or_self, Bool.decide_eq_true]
          have hge : (List.ofFn fun i : Fin (n q.1) => (j q.1).testBit i.val).length ≤
              q.2.val - W q.1 := by simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
          simp only [List.getElem?_replicate]
          split_ifs <;> rfl
        · by_cases h4 : q.2.val < W q.1 + (n q.1 + s q.1) + (s q.1 + 1)
          · have hne2 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) := by omega
            have hne3 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 := by
              omega
            have heq : (q.2.val - (W q.1 + (n q.1 + s q.1)) = 0) ↔
                (q.2.val = W q.1 + (n q.1 + s q.1)) := by omega
            simp [h1, h2, h3, h4, hne2, hne3, heq]
          · by_cases h5 : q.2.val < W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2)
            · have hne1 : q.2.val ≠ W q.1 + (n q.1 + s q.1) := by omega
              have hne3 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 :=
                by omega
              have heq : (q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1)) = 0) ↔
                  (q.2.val = W q.1 + (n q.1 + s q.1) + (s q.1 + 1)) := by omega
              simp [h1, h2, h3, h4, h5, hne1, hne3, heq]
            · by_cases h6 : q.2.val < W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1
              · have hne1 : q.2.val ≠ W q.1 + (n q.1 + s q.1) := by omega
                have hne2 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) := by omega
                have hne3 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 :=
                  by omega
                simp [h1, h2, h3, h4, h5, h6, hne1, hne2, hne3]
              · have hne1 : q.2.val ≠ W q.1 + (n q.1 + s q.1) := by omega
                have hne2 : q.2.val ≠ W q.1 + (n q.1 + s q.1) + (s q.1 + 1) := by omega
                have heq : (q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) +
                    s q.1) = 0) ↔
                    (q.2.val = W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1) := by
                  omega
                simp [h1, h2, h3, h4, h5, h6, hne1, hne2, heq]
  have hite := Circuit.computableCircuitCode_ite hbit
    (computableCircuitCode_constBit true hmQ) (computableCircuitCode_constBit false hmQ)
  refine Circuit.computableCircuitCode_of_computableInPolyTime
    (hite.computableInPolyTime.of_enc_eq fun q => ?_)
  cases h : encodeHState (n q.1) (s q.1) (W q.1)
      (StackMachineState.init (n q.1) (s q.1) fun i => (j q.1).testBit i.val) q.2 <;> simp

/-- Polymorphic sequential unrolling of a one-step transition circuit `stepCore` for `t` steps,
reading a `K`-bit opcode starting at `K * step` and a fixed `bAddr`-bit address tape at
`addrOff`. -/
def unrollStepCircuit {σ : Signature} (K L bAddr stateW : ℕ) (hL : 0 < L)
    (stepCore : Circuit σ (K + bAddr + stateW) stateW)
    (initC : Circuit σ L stateW)
    (addrOff : ℕ) (haddr : addrOff + bAddr ≤ L) : ℕ → Circuit σ L stateW
  | 0 => initC
  | t + 1 =>
    let opW : Circuit σ L K :=
      Circuit.wiring σ fun k : Fin K => ⟨min (K * t + k.val) (L - 1), by omega⟩
    let addrW : Circuit σ L bAddr :=
      Circuit.wiring σ fun j : Fin bAddr => ⟨addrOff + j.val, by omega⟩
    stepCore.comp ((opW.append addrW).append
      (unrollStepCircuit K L bAddr stateW hL stepCore initC addrOff haddr t))

private theorem size_unrollStepCircuit {σ : Signature} (K L bAddr stateW : ℕ) (hL : 0 < L)
    (stepCore : Circuit σ (K + bAddr + stateW) stateW)
    (initC : Circuit σ L stateW) (addrOff : ℕ) (haddr : addrOff + bAddr ≤ L) (t : ℕ) :
    (unrollStepCircuit K L bAddr stateW hL stepCore initC addrOff haddr t).size =
      initC.size + t * stepCore.size := by
  induction t with
  | zero => simp [unrollStepCircuit]
  | succ t ih =>
    simp only [unrollStepCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, ih]
    ring

private theorem mem_ops_unrollStepCircuit {σ : Signature} (K L bAddr stateW : ℕ) (hL : 0 < L)
    (stepCore : Circuit σ (K + bAddr + stateW) stateW)
    (initC : Circuit σ L stateW) (addrOff : ℕ) (haddr : addrOff + bAddr ≤ L) (t : ℕ) :
    ∀ g ∈ (unrollStepCircuit K L bAddr stateW hL stepCore initC addrOff haddr t).code.1,
      (∃ g₀ ∈ initC.code.1, g.1 = g₀.1 ∧ g.2.length = g₀.2.length) ∨
      (∃ g₀ ∈ stepCore.code.1, g.1 = g₀.1 ∧ g.2.length = g₀.2.length) := by
  induction t with
  | zero =>
    intro g hg
    exact Or.inl ⟨g, hg, rfl, rfl⟩
  | succ t ih =>
    intro g hg
    simp only [unrollStepCircuit, Circuit.code_comp, Circuit.code_append, Circuit.code_wiring,
      Circuit.compCode, Circuit.appendCode, List.map_nil, List.nil_append,
      List.append_nil, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g1, hg1, rfl⟩ | ⟨g1, hg1, rfl⟩
    · rcases ih g1 hg1 with ⟨g₀, hg₀, h1, h2⟩ | ⟨g₀, hg₀, h1, h2⟩
      · exact Or.inl ⟨g₀, hg₀, h1, by simp [h2]⟩
      · exact Or.inr ⟨g₀, hg₀, h1, by simp [h2]⟩
    · exact Or.inr ⟨g1, hg1, rfl, by simp⟩

/-- Raw circuit-code iteration step matching `unrollStepCircuit`. -/
private def unrollCodeStep (K : ℕ) {Op : Type*} (L : ℕ)
    (stepCode addrCode : List (Op × List ℕ) × List ℕ)
    (st : ℕ × (List (Op × List ℕ) × List ℕ)) : ℕ × (List (Op × List ℕ) × List ℕ) :=
  let opOuts := List.ofFn fun k : Fin K => min (K * st.1 + k.val) (L - 1)
  (st.1 + 1,
    Circuit.compCode L stepCode
      (Circuit.appendCode L (Circuit.appendCode L ([], opOuts) addrCode) st.2))

/-- Bundled-parameter wrapper for `unrollCodeStep` matching `ComputableInPolyTime.iterateWith`. -/
private def unrollCodeStepP (K : ℕ) {Op : Type*}
    (par : (ℕ × (List (Op × List ℕ) × List ℕ)) × (List (Op × List ℕ) × List ℕ))
    (st : ℕ × (List (Op × List ℕ) × List ℕ)) : ℕ × (List (Op × List ℕ) × List ℕ) :=
  unrollCodeStep K par.1.1 par.1.2 par.2 st

private def addrWiring (σ : Signature) (L bAddr addrOff : ℕ) (haddr : addrOff + bAddr ≤ L) :
    Circuit σ L bAddr :=
  Circuit.wiring σ fun j : Fin bAddr => ⟨addrOff + j.val, by omega⟩

private theorem unrollCodeStep_iterate {σ : Signature} (K L bAddr stateW : ℕ) (hL : 0 < L)
    (stepCore : Circuit σ (K + bAddr + stateW) stateW)
    (initC : Circuit σ L stateW) (addrOff : ℕ) (haddr : addrOff + bAddr ≤ L) (t : ℕ) :
    (unrollCodeStepP K ((L, stepCore.code), (addrWiring σ L bAddr addrOff haddr).code))^[t]
      (0, initC.code) =
      (t, (unrollStepCircuit K L bAddr stateW hL stepCore initC addrOff haddr t).code) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [unrollCodeStepP, unrollCodeStep, unrollStepCircuit, addrWiring, Circuit.code_comp,
      Circuit.code_append, Circuit.code_wiring]

private theorem program_code_wires_lt' {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    ∀ gate ∈ p.code, ∀ w ∈ gate.2, w < n + g := by
  induction p with
  | empty => intro gate hg; simp [Program.code] at hg
  | @gate g p line ih =>
    intro gate hg w hw
    rw [Program.code_gate, List.mem_append, List.mem_singleton] at hg
    rcases hg with hprev | rfl
    · exact Nat.lt_succ_of_lt (ih gate hprev w hw)
    · simp only [Line.code, List.mem_ofFn] at hw
      obtain ⟨a, rfl⟩ := hw
      cases line.wires a with
      | input i => simp [Wire.toNat]; omega
      | gate j => simp [Wire.toNat]

private theorem length_encCode_circuit_le {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {n m : ℕ} (D : Circuit σ n m) {Eop : ℕ}
    (hop : ∀ g ∈ D.code.1, (encOp g.1).length ≤ Eop ∧ g.2.length ≤ Eop) :
    (Circuit.encCode encOp D.code).length ≤
      2 * (D.size * (2 * (2 * Eop + 1 + Eop * (2 * (n + D.size) + 1)) + 1)) + 1 +
        m * (2 * (n + D.size) + 1) := by
  let encGate := encPair encOp (encList encNat)
  have hwireLt : ∀ w : Wire n D.size, w.toNat < n + D.size := fun w => by
    cases w with
    | input i => simp [Wire.toNat]; omega
    | gate j => simp [Wire.toNat]
  have hgateWireLe : ∀ g ∈ D.code.1, ∀ w ∈ g.2, (encNat w).length ≤ n + D.size := fun g hg w hw =>
    (length_bits_le_self w).trans (le_of_lt (program_code_wires_lt' D.program g hg w hw))
  have houtWireLe : ∀ w ∈ D.code.2, (encNat w).length ≤ n + D.size := by
    intro w hw
    simp only [Circuit.code, List.mem_ofFn] at hw
    obtain ⟨j, rfl⟩ := hw
    exact (length_bits_le_self _).trans (le_of_lt (hwireLt _))
  have hgates : (encList encGate D.code.1).length ≤
      D.size * (2 * (2 * Eop + 1 + Eop * (2 * (n + D.size) + 1)) + 1) := by
    have h1 := length_encList_le encGate D.code.1
      (b := 2 * Eop + 1 + Eop * (2 * (n + D.size) + 1)) fun g hg => by
        obtain ⟨hE, hA⟩ := hop g hg
        change (encPair encOp (encList encNat) g).length ≤ _
        rw [length_encPair]
        have hws := length_encList_le encNat g.2 (b := n + D.size) (hgateWireLe g hg)
        have hws' : g.2.length * (2 * (n + D.size) + 1) ≤ Eop * (2 * (n + D.size) + 1) :=
          Nat.mul_le_mul_right _ hA
        omega
    have hlen : D.code.1.length = D.size := Program.length_code D.program
    rwa [hlen] at h1
  have houts : (encList encNat D.code.2).length ≤ m * (2 * (n + D.size) + 1) := by
    have h1 := length_encList_le encNat D.code.2 (b := n + D.size) houtWireLe
    have hlen : D.code.2.length = m := by simp [Circuit.code]
    rwa [hlen] at h1
  change (encPair (encList encGate) (encList encNat) D.code).length ≤ _
  rw [length_encPair]
  omega

private def unrollLenBound (M : ℕ) : ℕ :=
  60 * (M + 1) * (M + 1) * (M + 1) * (M + 1) * (M + 1)

private theorem unrollLenBound_ge (M : ℕ) :
    2 * M + 1 +
      (2 * ((M + M * M) * (2 * (2 * M + 1 + M * (2 * (M + (M + M * M)) + 1)) + 1)) + 1 +
        M * (2 * (M + (M + M * M)) + 1)) ≤ unrollLenBound M := by
  have h1 : 2 * (M + (M + M * M)) + 1 ≤ 4 * ((M + 1) * (M + 1)) := by nlinarith
  have h2 : 2 * M + 1 + M * (2 * (M + (M + M * M)) + 1) ≤
      6 * ((M + 1) * (M + 1) * (M + 1)) := by
    have hM : M * (2 * (M + (M + M * M)) + 1) ≤ M * (4 * ((M + 1) * (M + 1))) :=
      Nat.mul_le_mul_left M h1
    nlinarith
  have h3 : 2 * (2 * M + 1 + M * (2 * (M + (M + M * M)) + 1)) + 1 ≤
      13 * ((M + 1) * (M + 1) * (M + 1)) := by nlinarith
  have h4 : (M + M * M) * (2 * (2 * M + 1 + M * (2 * (M + (M + M * M)) + 1)) + 1) ≤
      (M + 1) * (M + 1) * (13 * ((M + 1) * (M + 1) * (M + 1))) :=
    Nat.mul_le_mul (by nlinarith) h3
  have h5 : M * (2 * (M + (M + M * M)) + 1) ≤ (M + 1) * (4 * ((M + 1) * (M + 1))) :=
    Nat.mul_le_mul (by omega) h1
  have h6 : 1 ≤ (M + 1) * (M + 1) := by nlinarith
  have h7 : (M + 1) * (M + 1) * (M + 1) ≤
      (M + 1) * (M + 1) * (M + 1) * (M + 1) * (M + 1) := by nlinarith
  unfold unrollLenBound
  nlinarith

private theorem computableInPolyTime_unrollCodeStep {Op : Type} (encOp : Op ↪ List Bool) (K : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × (List (Op × List ℕ) × List ℕ)) × (List (Op × List ℕ) × List ℕ)) ×
          (ℕ × (List (Op × List ℕ) × List ℕ)) =>
        unrollCodeStepP K p.1 p.2)
      (encPair (encPair (encPair encNat (Circuit.encCode encOp)) (Circuit.encCode encOp))
        (encPair encUnary (Circuit.encCode encOp)))
      (encPair encUnary (Circuit.encCode encOp)) := by
  let encC := Circuit.encCode encOp
  let encPar := encPair (encPair encNat encC) encC
  let encSt := encPair encUnary encC
  let encP := encPair encPar encSt
  have hpar := ComputableInPolyTime.fst encPar encSt
  have hst := ComputableInPolyTime.snd encPar encSt
  have hLB := hpar.fst'.fst'
  have hstepC := hpar.fst'.snd'
  have haddrC := hpar.snd'
  have htU := hst.fst'
  have hcur := hst.snd'
  have htB := ComputableInPolyTime.unary_to_binary.comp htU
  have hopOuts : ComputableInPolyTime
      (fun p : ((ℕ × (List (Op × List ℕ) × List ℕ)) × (List (Op × List ℕ) × List ℕ)) ×
          (ℕ × (List (Op × List ℕ) × List ℕ)) =>
        List.ofFn fun k : Fin K => min (K * p.2.1 + k.val) (p.1.1.1 - 1))
      encP (encList encNat) := by
    apply Circuit.computableInPolyTime_ofFn_unary (.const K)
    let encK := Circuit.encWithFinUnary encP fun _ => K
    have hfstK := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := encK))
    have hkB := Circuit.computableInPolyTime_withFinUnary_val_binary
      (ComputableInPolyTime.id' (encIn := encK))
    have hA : ComputableInPolyTime
        (fun q : Σ _ : ((ℕ × (List (Op × List ℕ) × List ℕ)) × (List (Op × List ℕ) × List ℕ)) ×
            (ℕ × (List (Op × List ℕ) × List ℕ)), Fin K =>
          K * q.1.2.1 + q.2.val) encK encNat := by
      have h1 := htB.comp hfstK
      fun_prop
    have hB : ComputableInPolyTime
        (fun q : Σ _ : ((ℕ × (List (Op × List ℕ) × List ℕ)) × (List (Op × List ℕ) × List ℕ)) ×
            (ℕ × (List (Op × List ℕ) × List ℕ)), Fin K =>
          q.1.1.1.1 - 1) encK encNat := by
      have h1 := hLB.comp hfstK
      fun_prop
    exact (by fun_prop : ComputableInPolyTime (fun q => (K * q.1.2.1 + q.2.val) -
      ((K * q.1.2.1 + q.2.val) - (q.1.1.1.1 - 1))) encK encNat).of_enc_eq fun q =>
        congrArg encNat (by omega)
  have hnextCode := Circuit.computableInPolyTime_compCode hLB hstepC
    (Circuit.computableInPolyTime_appendCode hLB
      (Circuit.computableInPolyTime_appendCode hLB ((ComputableInPolyTime.const []).prod hopOuts)
        haddrC)
      hcur)
  exact (ComputableInPolyTime.unary_add' htU (.const 1)).prod hnextCode

private theorem unrollStep_arith_le {L SW Dsz i M codeLen : ℕ}
    (hcode : codeLen ≤ 2 * (Dsz * (2 * (2 * M + 1 + M * (2 * (L + Dsz) + 1)) + 1)) + 1 +
      SW * (2 * (L + Dsz) + 1))
    (hiM : i ≤ M) (hLM : L ≤ M) (hSWM : SW ≤ M) (hDszLe : Dsz ≤ M + M * M) :
    2 * i + 1 + codeLen ≤ unrollLenBound M := by
  have hstep1 : 2 * (L + Dsz) + 1 ≤ 2 * (M + (M + M * M)) + 1 := by omega
  have hstep2 : 2 * M + 1 + M * (2 * (L + Dsz) + 1) ≤
      2 * M + 1 + M * (2 * (M + (M + M * M)) + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left M hstep1) _
  have hstep3 : Dsz * (2 * (2 * M + 1 + M * (2 * (L + Dsz) + 1)) + 1) ≤
      (M + M * M) * (2 * (2 * M + 1 + M * (2 * (M + (M + M * M)) + 1)) + 1) :=
    Nat.mul_le_mul hDszLe (by omega)
  have hstep4 : SW * (2 * (L + Dsz) + 1) ≤ M * (2 * (M + (M + M * M)) + 1) :=
    Nat.mul_le_mul hSWM hstep1
  have hge := unrollLenBound_ge M
  omega

private theorem unrollStep_encLen_le {σ : Signature} {encOp : σ.Op ↪ List Bool}
    (K L bAddr stateW addrOff T i : ℕ) (hLpos : 0 < L) (haddr : addrOff + bAddr ≤ L)
    (stepCore : Circuit σ (K + bAddr + stateW) stateW) (initC : Circuit σ L stateW)
    (hi : i ≤ T) :
    (encPair encUnary (Circuit.encCode encOp)
      (i, (unrollStepCircuit K L bAddr stateW hLpos stepCore initC addrOff haddr i).code)).length ≤
      unrollLenBound (L + stateW + T + (Circuit.encCode encOp initC.code).length +
        (Circuit.encCode encOp stepCore.code).length) := by
  let encC := Circuit.encCode encOp
  let M := L + stateW + T + (encC initC.code).length + (encC stepCore.code).length
  change (encPair encUnary encC
    (i, (unrollStepCircuit K L bAddr stateW hLpos stepCore initC addrOff haddr i).code)).length ≤
    unrollLenBound M
  let encGate := encPair encOp (encList encNat)
  set D := unrollStepCircuit K L bAddr stateW hLpos stepCore initC addrOff haddr i
  have hgateBound : ∀ {p q : ℕ} (C : Circuit σ p q) (g : σ.Op × List ℕ),
      g ∈ C.code.1 → (encOp g.1).length ≤ (encC C.code).length ∧
        g.2.length ≤ (encC C.code).length := by
    intro p q C g hg
    have hmem : (encGate g).length ≤ (C.code.1.map fun x => (encGate x).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hg)
    have hsum := sum_length_le_length_encList (enc := encGate) C.code.1
    have hp : (encList encGate C.code.1).length ≤ (encC C.code).length := by
      change _ ≤ (encPair (encList encGate) (encList encNat) C.code).length
      rw [length_encPair]; omega
    have hdecomp : (encGate g).length =
        2 * (encOp g.1).length + 1 + (encList encNat g.2).length := length_encPair g
    have hws := length_le_length_encList encNat g.2
    omega
  have hopBound : ∀ g ∈ D.code.1, (encOp g.1).length ≤ M ∧ g.2.length ≤ M := by
    intro g hg
    rcases mem_ops_unrollStepCircuit K L bAddr stateW hLpos stepCore initC addrOff haddr i g hg with
      ⟨g₀, hg₀, h1, h2⟩ | ⟨g₀, hg₀, h1, h2⟩
    · obtain ⟨hE, hA⟩ := hgateBound initC g₀ hg₀
      rw [h1, h2]; exact ⟨by omega, by omega⟩
    · obtain ⟨hE, hA⟩ := hgateBound stepCore g₀ hg₀
      rw [h1, h2]; exact ⟨by omega, by omega⟩
  have hszLe : ∀ {p q : ℕ} (C : Circuit σ p q), C.size ≤ (encC C.code).length := by
    intro p q C
    have h1 := length_le_length_encList encGate C.code.1
    have h2 : (encList encGate C.code.1).length ≤ (encC C.code).length := by
      change _ ≤ (encPair (encList encGate) (encList encNat) C.code).length
      rw [length_encPair]; omega
    have h3 : C.code.1.length = C.size := Program.length_code C.program
    omega
  have hDcode := length_encCode_circuit_le (encOp := encOp) D hopBound
  have hDsz : D.size = initC.size + i * stepCore.size :=
    size_unrollStepCircuit K L bAddr stateW hLpos stepCore initC addrOff haddr i
  have hDszLe : D.size ≤ M + M * M := by
    have h1 : initC.size ≤ M := (hszLe initC).trans (by omega)
    have h2 : stepCore.size ≤ M := (hszLe stepCore).trans (by omega)
    have h3 : i ≤ M := hi.trans (by omega)
    have h4 : i * stepCore.size ≤ M * M := Nat.mul_le_mul h3 h2
    omega
  rw [length_encPair]
  dsimp only
  have hencI : (encUnary i).length = i := List.length_replicate
  rw [hencI]
  exact unrollStep_arith_le hDcode (hi.trans (by omega)) (by omega) (by omega) hDszLe

private theorem polyBounded_unrollLenBound {α : Type} {sz M : α → ℕ}
    (hM : PolyBounded sz M) : PolyBounded sz (fun a => unrollLenBound (M a)) := by
  have h1 : PolyBounded sz (fun a => M a + 1) := hM.add (.const 1)
  have h2 : PolyBounded sz (fun a => 60 * (M a + 1)) := (PolyBounded.const 60).mul h1
  have h3 : PolyBounded sz (fun a => 60 * (M a + 1) * (M a + 1)) := h2.mul h1
  have h4 : PolyBounded sz (fun a => 60 * (M a + 1) * (M a + 1) * (M a + 1)) := h3.mul h1
  have h5 : PolyBounded sz (fun a => 60 * (M a + 1) * (M a + 1) * (M a + 1) * (M a + 1)) :=
    h4.mul h1
  exact h5.mul h1

private theorem computableCircuitCode_addrWiring {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {α : Type} {enc : α ↪ List Bool} {L bAddr addrOff : α → ℕ}
    (haddr : ∀ a, addrOff a + bAddr a ≤ L a)
    (hbU : ComputableInPolyTime bAddr enc encUnary)
    (hOffB : ComputableInPolyTime addrOff enc encNat) :
    Circuit.ComputableCircuitCode
      (fun a => addrWiring σ (L a) (bAddr a) (addrOff a) (haddr a)) enc encOp := by
  unfold addrWiring
  apply Circuit.computableCircuitCode_wiring hbU
  let encJ := Circuit.encWithFinUnary enc bAddr
  have hfstJ := Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := encJ))
  have hjB := Circuit.computableInPolyTime_withFinUnary_val_binary
    (ComputableInPolyTime.id' (encIn := encJ))
  exact ComputableInPolyTime.binary_add' (hOffB.comp hfstJ) hjB

private theorem computableInPolyTime_unrollStep_iter {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {α : Type} {enc : α ↪ List Bool} (K : ℕ)
    {L bAddr stateW addrOff T : α → ℕ}
    (hLpos : ∀ a, 0 < L a)
    (haddr : ∀ a, addrOff a + bAddr a ≤ L a)
    {stepCore : (a : α) → Circuit σ (K + bAddr a + stateW a) (stateW a)}
    {initC : (a : α) → Circuit σ (L a) (stateW a)}
    (hLU : ComputableInPolyTime L enc encUnary)
    (hbU : ComputableInPolyTime bAddr enc encUnary)
    (hSWU : ComputableInPolyTime stateW enc encUnary)
    (hOffB : ComputableInPolyTime addrOff enc encNat)
    (hTU : ComputableInPolyTime T enc encUnary)
    (hStep : Circuit.ComputableCircuitCode stepCore enc encOp)
    (hInit : Circuit.ComputableCircuitCode initC enc encOp) :
    ComputableInPolyTime
      (fun a => (unrollCodeStepP K ((L a, (stepCore a).code),
        (addrWiring σ (L a) (bAddr a) (addrOff a) (haddr a)).code))^[T a] (0, (initC a).code))
      enc (encPair encUnary (Circuit.encCode encOp)) := by
  have hLB : ComputableInPolyTime L enc encNat := ComputableInPolyTime.unary_to_binary.comp hLU
  have hAddrW := computableCircuitCode_addrWiring (σ := σ) (encOp := encOp) haddr hbU hOffB
  have hpar : ComputableInPolyTime
      (fun a => ((L a, (stepCore a).code),
        (addrWiring σ (L a) (bAddr a) (addrOff a) (haddr a)).code))
      enc (encPair (encPair encNat (Circuit.encCode encOp)) (Circuit.encCode encOp)) :=
    (hLB.prod hStep.computableInPolyTime).prod hAddrW.computableInPolyTime
  have hinitSt : ComputableInPolyTime (fun a => (0, (initC a).code))
      enc (encPair encUnary (Circuit.encCode encOp)) :=
    (ComputableInPolyTime.const 0).prod hInit.computableInPolyTime
  have hMPoly : PolyBounded (fun a => (enc a).length)
      (fun a => L a + stateW a + T a + (Circuit.encCode encOp (initC a).code).length +
        (Circuit.encCode encOp (stepCore a).code).length) := by
    have h4 := (ComputableInPolyTime.length_bits_comp
      hInit.computableInPolyTime.encoding_comp).polyBounded
    have h5 := (ComputableInPolyTime.length_bits_comp
      hStep.computableInPolyTime.encoding_comp).polyBounded
    exact (((hLU.polyBounded.add hSWU.polyBounded).add hTU.polyBounded).add h4).add h5
  exact ComputableInPolyTime.iterateWith
    (step := unrollCodeStepP K)
    hpar hTU hinitSt (computableInPolyTime_unrollCodeStep encOp K)
    (polyBounded_unrollLenBound hMPoly)
    fun a i hi =>
      (congrArg (fun p => (encPair encUnary (Circuit.encCode encOp) p).length)
        (unrollCodeStep_iterate K (L a) (bAddr a) (stateW a) (hLpos a)
          (stepCore a) (initC a) (addrOff a) (haddr a) i)).trans_le
        (unrollStep_encLen_le K (L a) (bAddr a) (stateW a) (addrOff a) (T a) i
          (hLpos a) (haddr a) (stepCore a) (initC a) hi)

private theorem computableCircuitCode_unrollStepCircuit {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {α : Type} {enc : α ↪ List Bool} (K : ℕ)
    {L bAddr stateW addrOff T : α → ℕ}
    (hLpos : ∀ a, 0 < L a)
    (haddr : ∀ a, addrOff a + bAddr a ≤ L a)
    {stepCore : (a : α) → Circuit σ (K + bAddr a + stateW a) (stateW a)}
    {initC : (a : α) → Circuit σ (L a) (stateW a)}
    (hLU : ComputableInPolyTime L enc encUnary)
    (hbU : ComputableInPolyTime bAddr enc encUnary)
    (hSWU : ComputableInPolyTime stateW enc encUnary)
    (hOffB : ComputableInPolyTime addrOff enc encNat)
    (hTU : ComputableInPolyTime T enc encUnary)
    (hStep : Circuit.ComputableCircuitCode stepCore enc encOp)
    (hInit : Circuit.ComputableCircuitCode initC enc encOp) :
    Circuit.ComputableCircuitCode
      (fun a => unrollStepCircuit K (L a) (bAddr a) (stateW a) (hLpos a)
        (stepCore a) (initC a) (addrOff a) (haddr a) (T a))
      enc encOp := by
  have hiter := computableInPolyTime_unrollStep_iter K hLpos haddr hLU hbU hSWU hOffB hTU
    hStep hInit
  have hsnd := (ComputableInPolyTime.snd encUnary (Circuit.encCode encOp)).comp hiter
  have hEq : (fun a => ((unrollCodeStepP K ((L a, (stepCore a).code),
      (addrWiring σ (L a) (bAddr a) (addrOff a) (haddr a)).code))^[T a] (0, (initC a).code)).2) =
      (fun a => (unrollStepCircuit K (L a) (bAddr a) (stateW a) (hLpos a)
        (stepCore a) (initC a) (addrOff a) (haddr a) (T a)).code) :=
    funext fun a => congrArg Prod.snd (unrollCodeStep_iterate K (L a) (bAddr a) (stateW a)
      (hLpos a) (stepCore a) (initC a) (addrOff a) (haddr a) (T a))
  exact Circuit.computableCircuitCode_of_computableInPolyTime (hEq ▸ hsnd)

/-! ### Truth-Table Generator Circuits `TTOracle` and `TT` (`Definition [CHR23, §2.3]`) -/

private theorem stackOracleLen_pos (n s : ℕ) : 0 < stackOracleLen n s := by
  rw [stackOracleLen_eq]; omega

private theorem stackOracleAddr_le (n s : ℕ) :
    4 * stackOracleSteps s + (s + 1) * Nat.clog 2 (n + s) ≤ stackOracleLen n s := by
  rw [stackOracleLen_eq, stackOracleSteps_eq]; omega

private theorem stateWidth_oracle_pos (n s : ℕ) :
    0 < stateWidth n s (stackOracleSteps s) := by
  rw [stateWidth_eq, stackOracleSteps_eq]; omega

private theorem stackPlainLen_pos (n s : ℕ) : 0 < stackPlainLen n s := by
  rw [stackPlainLen_eq]
  have : 1 ≤ (s + 1) * (7 + Nat.clog 2 (n + s)) := Nat.mul_pos (Nat.succ_pos s) (by omega)
  omega

private theorem stackPlainAddr_le (n s : ℕ) :
    3 * stackPlainSteps s + (s + 1) * Nat.clog 2 (n + s) ≤ stackPlainLen n s := by
  rw [stackPlainLen_eq, stackPlainSteps_eq]
  have : (s + 1) * (7 + Nat.clog 2 (n + s)) =
      (s + 1) * 7 + (s + 1) * Nat.clog 2 (n + s) := Nat.mul_add _ _ _
  omega

private theorem stateWidth_plain_pos (n s : ℕ) :
    0 < stateWidth n s (stackPlainSteps s) := by
  rw [stateWidth_eq, stackPlainSteps_eq]; omega

/-- Relativized stack-program evaluator circuit on fixed input `x : Fin n → Bool`. -/
def evalStackOracleCircuit (n s : ℕ) (x : Fin n → Bool) :
    Circuit oracleSignature (stackOracleLen n s) 1 :=
  (Circuit.wiring oracleSignature fun _ : Fin 1 =>
      ⟨0, stateWidth_oracle_pos n s⟩).comp
    (unrollStepCircuit 4 (stackOracleLen n s) ((s + 1) * Nat.clog 2 (n + s))
      (stateWidth n s (stackOracleSteps s))
      (stackOracleLen_pos n s)
      (oracleStepCore n s)
      ((initHStateCircuit (stackOracleLen n s) n s (stackOracleSteps s) x).mapOp toOracle)
      (4 * stackOracleSteps s) (stackOracleAddr_le n s) (stackOracleSteps s))

/-- Relativized `N`-output truth-table generator circuit `TTOracleAux N n s`. -/
def TTOracleAux (N n s : ℕ) : Circuit oracleSignature (stackOracleLen n s) N :=
  Circuit.pi fun j : Fin N =>
    evalStackOracleCircuit n s fun i : Fin n => j.val.testBit i.val

/-- Relativized truth-table generator circuit `TTOracle n s : {0,1}^{stackOracleLen n s} →
{0,1}^{2 ^ n}` mapping an `s`-gate oracle stack program to its full truth table. -/
@[expose] def TTOracle (n s : ℕ) : Circuit oracleSignature (stackOracleLen n s) (2 ^ n) :=
  TTOracleAux (2 ^ n) n s

/-- Plain De Morgan stack-program evaluator circuit on fixed input `x : Fin n → Bool`. -/
def evalStackPlainCircuit (n s : ℕ) (x : Fin n → Bool) :
    Circuit signature (stackPlainLen n s) 1 :=
  (Circuit.wiring signature fun _ : Fin 1 =>
      ⟨0, stateWidth_plain_pos n s⟩).comp
    (unrollStepCircuit 3 (stackPlainLen n s) ((s + 1) * Nat.clog 2 (n + s))
      (stateWidth n s (stackPlainSteps s))
      (stackPlainLen_pos n s)
      (plainStepCore n s)
      (initHStateCircuit (stackPlainLen n s) n s (stackPlainSteps s) x)
      (3 * stackPlainSteps s) (stackPlainAddr_le n s) (stackPlainSteps s))

/-- Plain De Morgan `N`-output truth-table generator circuit `TTAux N n s`. -/
def TTAux (N n s : ℕ) : Circuit signature (stackPlainLen n s) N :=
  Circuit.pi fun j : Fin N =>
    evalStackPlainCircuit n s fun i : Fin n => j.val.testBit i.val

/-- **Truth-table generator circuit `TT_{n,s}`** (`Definition [CHR23, §2.3]`,
`ECCC_4_4_2024.tex:692-694`): maps a plain stack program of bit length
`L_{n,s} = (s + 1)(7 + ⌈log₂(n + s)⌉)` to its `2 ^ n`-bit truth table. -/
@[expose] def TT (n s : ℕ) : Circuit signature (stackPlainLen n s) (2 ^ n) :=
  TTAux (2 ^ n) n s

/-- Bit-vector encoding of an oracle stack program `(ops, addrs)` of length `stackOracleLen n s`. -/
@[expose] def packOracleProgram (n s : ℕ) (ops : List StackOp) (addrs : List ℕ)
    (idx : Fin (stackOracleLen n s)) : Bool :=
  let T := stackOracleSteps s
  let b := Nat.clog 2 (n + s)
  if h0 : idx.val < 4 * T then
    encodeStackOp4 (ops.getD (idx.val / 4) .nop) ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩
  else
    let pos := idx.val - 4 * T
    (addrs.getD (pos / b) 0).testBit (pos % b)

/-- Bit-vector encoding of a plain stack program `(ops, addrs)` of length `stackPlainLen n s`. -/
@[expose] def packPlainProgram (n s : ℕ) (ops : List StackOp) (addrs : List ℕ)
    (idx : Fin (stackPlainLen n s)) : Bool :=
  let T := stackPlainSteps s
  let b := Nat.clog 2 (n + s)
  if h0 : idx.val < 3 * T then
    encodeStackOp3 (ops.getD (idx.val / 3) .nop) ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  else if h1 : idx.val < 3 * T + (s + 1) * b then
    let pos := idx.val - 3 * T
    (addrs.getD (pos / b) 0).testBit (pos % b)
  else
    false

private theorem execSafe_prefix {A : Language Bool} {n W s : ℕ} {addrs : ℕ → ℕ}
    {ops₁ ops₂ : List StackOp} {st : StackMachineState}
    (h : ExecSafe A n W s addrs (ops₁ ++ ops₂) st) :
    ExecSafe A n W s addrs ops₁ st := by
  induction ops₁ generalizing st with
  | nil =>
    cases ops₂ with
    | nil => exact h
    | cons _ _ => exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1⟩
  | cons op rest ih =>
    exact ⟨h.1, ih h.2⟩

private theorem execStackOps_mem_length (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (ops : List StackOp) (st : StackMachineState) :
    (execStackOps A n addrs ops st).mem.length = st.mem.length := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    rw [execStackOps_cons, ih]
    cases op <;> simp [execStackOp_eq]

private theorem eval_evalStackOracleCircuit (A : Language Bool) (n s : ℕ) (x : Fin n → Bool)
    (ops : List StackOp) (addrs : List ℕ)
    (hops : ops.length = stackOracleSteps s)
    (haddrs : ∀ j < s + 1, addrs.getD j 0 < n + s)
    (hsafe : ExecSafe A n (stackOracleSteps s) s (fun i => addrs.getD i 0) ops
      (StackMachineState.init n s x)) :
    (evalStackOracleCircuit n s x).eval (oracleInterpretation A)
        (packOracleProgram n s ops addrs) 0 =
      (execStackOps A n (fun i => addrs.getD i 0) ops
        (StackMachineState.init n s x)).stack.headD false := by
  set T := stackOracleSteps s
  set b := Nat.clog 2 (n + s)
  set w := packOracleProgram n s ops addrs
  set st₀ := StackMachineState.init n s x
  have hmem0 : st₀.mem.length = n + s := by simp [st₀]
  have hstep : ∀ t ≤ T,
      (unrollStepCircuit 4 (stackOracleLen n s) ((s + 1) * b) (stateWidth n s T)
        (stackOracleLen_pos n s)
        (oracleStepCore n s)
        ((initHStateCircuit (stackOracleLen n s) n s T x).mapOp toOracle)
        (4 * T) (stackOracleAddr_le n s) t).eval
        (oracleInterpretation A) w =
      encodeHState n s T (execStackOps A n (fun i => addrs.getD i 0) (ops.take t) st₀) := by
    intro t ht
    induction t with
    | zero =>
      simp only [unrollStepCircuit, List.take_zero, execStackOps_nil]
      rw [Circuit.eval_mapOp (I := interpretation) (J := oracleInterpretation A)]
      exact eval_initHStateCircuit (stackOracleLen n s) n s T x w
    | succ t ih =>
      have htLt : t < T := by omega
      have htake : ops.take (t + 1) = ops.take t ++ [ops[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hprefSafe : ExecSafe A n T s (fun i => addrs.getD i 0) (ops.take (t + 1)) st₀ := by
        have hsplit : ops = ops.take (t + 1) ++ ops.drop (t + 1) := (List.take_append_drop _ _).symm
        rw [hsplit] at hsafe
        exact execSafe_prefix hsafe
      rw [htake] at hprefSafe
      have hstepSafe : StackStepSafe T s (ops[t]'(by omega))
          (execStackOps A n (fun i => addrs.getD i 0) (ops.take t) st₀) := by
        have hdrop : ∀ (u : List StackOp) (op : StackOp) (s0 : StackMachineState),
            ExecSafe A n T s (fun i => addrs.getD i 0) (u ++ [op]) s0 →
            StackStepSafe T s op (execStackOps A n (fun i => addrs.getD i 0) u s0) := by
          intro u op
          induction u with
          | nil => intro s0 h; exact h.1
          | cons a as ihu => intro s0 h; exact ihu _ h.2
        exact hdrop (ops.take t) (ops[t]'(by omega)) st₀ hprefSafe
      rw [htake, execStackOps_append, execStackOps_cons, execStackOps_nil]
      simp only [unrollStepCircuit]
      refine (Circuit.eval_comp _ _ _).trans ?_
      rw [← eval_oracleStepCore A n s (ops[t]'(by omega)) (fun i => addrs.getD i 0)
        (execStackOps A n (fun i => addrs.getD i 0) (ops.take t) st₀)
        (by rw [execStackOps_mem_length, hmem0]) haddrs hstepSafe]
      congr 1
      funext idx
      refine Eq.trans ?_ (packOracleStepIn_eq n s _ _ _ idx).symm
      by_cases h0 : idx.val < 4
      · have h1 : idx = Fin.castAdd (stateWidth n s T)
            (Fin.castAdd ((s + 1) * b) ⟨idx.val, h0⟩) := Fin.ext rfl
        conv_lhs => rw [h1]
        rw [Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_left,
          Circuit.eval_wiring, Function.comp_apply]
        dsimp only [w, packOracleProgram]
        have hmin : min (4 * t + idx.val) (stackOracleLen n s - 1) = 4 * t + idx.val :=
          Nat.min_eq_left (by
            dsimp only [T] at htLt; rw [stackOracleSteps_eq] at htLt
            rw [stackOracleLen_eq]; omega)
        have hlt4T : 4 * t + idx.val < 4 * stackOracleSteps s := by
          dsimp only [T] at htLt; omega
        simp only [h0, hmin, hlt4T, ↓reduceDIte]
        have hdiv : (4 * t + idx.val) / 4 = t := by omega
        have hmod : (4 * t + idx.val) % 4 = idx.val := by omega
        rw [hdiv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact congrArg (encodeStackOp4 (ops[t]'(by omega))) (Fin.ext hmod)
      · by_cases h1 : idx.val < 4 + (s + 1) * b
        · have h2 : idx = Fin.castAdd (stateWidth n s T)
              (Fin.natAdd 4 ⟨idx.val - 4, by omega⟩) := Fin.ext (by simp; omega)
          conv_lhs => rw [h2]
          rw [Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_right,
            Circuit.eval_wiring, Function.comp_apply]
          dsimp only [w, packOracleProgram]
          have hge4T : ¬4 * T + (idx.val - 4) < 4 * stackOracleSteps s := by
            dsimp only [T]; omega
          have h1' : idx.val < 4 + (s + 1) * Nat.clog 2 (n + s) := h1
          simp only [h0, h1', hge4T, ↓reduceDIte]
          have hsub : 4 * T + (idx.val - 4) - 4 * stackOracleSteps s = idx.val - 4 := by
            dsimp only [T]; omega
          rw [hsub]
        · have h2 : idx = Fin.natAdd (4 + (s + 1) * b)
              ⟨idx.val - (4 + (s + 1) * b), by have := idx.isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          conv_lhs => rw [h2]
          rw [Circuit.eval_append, Fin.append_right, ih (by omega)]
          dsimp only
          have h1' : ¬idx.val < 4 + (s + 1) * Nat.clog 2 (n + s) := h1
          simp only [h0, h1', ↓reduceDIte]
          rfl
  unfold evalStackOracleCircuit
  rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
  have hT := hstep T le_rfl
  rw [List.take_of_length_le (by omega)] at hT
  rw [hT, encodeHState_S _ 0 (by dsimp only [T]; rw [stackOracleSteps_eq]; omega)]
  cases (execStackOps A n (fun i => addrs.getD i 0) ops st₀).stack <;> rfl

private theorem eval_evalStackPlainCircuit (n s : ℕ) (x : Fin n → Bool)
    (ops : List StackOp) (addrs : List ℕ)
    (hops : ops.length = stackPlainSteps s)
    (hplain : ∀ op ∈ ops, op.isPlain = true)
    (haddrs : ∀ j < s + 1, addrs.getD j 0 < n + s)
    (hsafe : ExecSafe (0 : Language Bool) n (stackPlainSteps s) s (fun i => addrs.getD i 0) ops
      (StackMachineState.init n s x)) :
    (evalStackPlainCircuit n s x).eval interpretation (packPlainProgram n s ops addrs) 0 =
      (execStackOps (0 : Language Bool) n (fun i => addrs.getD i 0) ops
        (StackMachineState.init n s x)).stack.headD false := by
  set T := stackPlainSteps s
  set b := Nat.clog 2 (n + s)
  set w := packPlainProgram n s ops addrs
  set st₀ := StackMachineState.init n s x
  have hmem0 : st₀.mem.length = n + s := by simp [st₀]
  have hstep : ∀ t ≤ T,
      (unrollStepCircuit 3 (stackPlainLen n s) ((s + 1) * b) (stateWidth n s T)
        (stackPlainLen_pos n s)
        (plainStepCore n s)
        (initHStateCircuit (stackPlainLen n s) n s T x)
        (3 * T) (stackPlainAddr_le n s) t).eval interpretation w =
      encodeHState n s T
        (execStackOps (0 : Language Bool) n (fun i => addrs.getD i 0) (ops.take t) st₀) := by
    intro t ht
    induction t with
    | zero =>
      simp only [unrollStepCircuit, List.take_zero, execStackOps_nil]
      exact eval_initHStateCircuit (stackPlainLen n s) n s T x w
    | succ t ih =>
      have htLt : t < T := by omega
      have htake : ops.take (t + 1) = ops.take t ++ [ops[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hprefSafe : ExecSafe (0 : Language Bool) n T s (fun i => addrs.getD i 0)
          (ops.take (t + 1)) st₀ := by
        have hsplit : ops = ops.take (t + 1) ++ ops.drop (t + 1) := (List.take_append_drop _ _).symm
        rw [hsplit] at hsafe
        exact execSafe_prefix hsafe
      rw [htake] at hprefSafe
      have hstepSafe : StackStepSafe T s (ops[t]'(by omega))
          (execStackOps (0 : Language Bool) n (fun i => addrs.getD i 0) (ops.take t) st₀) := by
        have hdrop : ∀ (u : List StackOp) (op : StackOp) (s0 : StackMachineState),
            ExecSafe (0 : Language Bool) n T s (fun i => addrs.getD i 0) (u ++ [op]) s0 →
            StackStepSafe T s op
              (execStackOps (0 : Language Bool) n (fun i => addrs.getD i 0) u s0) := by
          intro u op
          induction u with
          | nil => intro s0 h; exact h.1
          | cons a as ihu => intro s0 h; exact ihu _ h.2
        exact hdrop (ops.take t) (ops[t]'(by omega)) st₀ hprefSafe
      rw [htake, execStackOps_append, execStackOps_cons, execStackOps_nil]
      simp only [unrollStepCircuit]
      refine (Circuit.eval_comp _ _ _).trans ?_
      rw [← eval_plainStepCore n s (ops[t]'(by omega)) (hplain _ (List.getElem_mem _))
        (fun i => addrs.getD i 0)
        (execStackOps (0 : Language Bool) n (fun i => addrs.getD i 0) (ops.take t) st₀)
        (by rw [execStackOps_mem_length, hmem0]) haddrs hstepSafe]
      congr 1
      funext idx
      refine Eq.trans ?_ (packPlainStepIn_eq n s _ _ _ idx).symm
      by_cases h0 : idx.val < 3
      · have h1 : idx = Fin.castAdd (stateWidth n s T)
            (Fin.castAdd ((s + 1) * b) ⟨idx.val, h0⟩) := Fin.ext rfl
        conv_lhs => rw [h1]
        rw [Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_left,
          Circuit.eval_wiring, Function.comp_apply]
        dsimp only [w, packPlainProgram]
        have hmin : min (3 * t + idx.val) (stackPlainLen n s - 1) = 3 * t + idx.val :=
          Nat.min_eq_left (by
            dsimp only [T, b] at htLt; rw [stackPlainSteps_eq] at htLt
            rw [stackPlainLen_eq]
            have : (s + 1) * (7 + Nat.clog 2 (n + s)) =
                (s + 1) * 7 + (s + 1) * Nat.clog 2 (n + s) := Nat.mul_add _ _ _
            omega)
        have hlt3T : 3 * t + idx.val < 3 * stackPlainSteps s := by
          dsimp only [T] at htLt; omega
        simp only [h0, hmin, hlt3T, ↓reduceDIte]
        have hdiv : (3 * t + idx.val) / 3 = t := by omega
        have hmod : (3 * t + idx.val) % 3 = idx.val := by omega
        rw [hdiv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact congrArg (encodeStackOp3 (ops[t]'(by omega))) (Fin.ext hmod)
      · by_cases h1 : idx.val < 3 + (s + 1) * b
        · have h2 : idx = Fin.castAdd (stateWidth n s T)
              (Fin.natAdd 3 ⟨idx.val - 3, by omega⟩) := Fin.ext (by simp; omega)
          conv_lhs => rw [h2]
          rw [Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_right,
            Circuit.eval_wiring, Function.comp_apply]
          dsimp only [w, packPlainProgram]
          have hge3T : ¬3 * T + (idx.val - 3) < 3 * stackPlainSteps s := by
            dsimp only [T]; omega
          have hltAddr : 3 * T + (idx.val - 3) <
              3 * stackPlainSteps s + (s + 1) * Nat.clog 2 (n + s) := by
            dsimp only [T, b] at h1 ⊢; omega
          have h1' : idx.val < 3 + (s + 1) * Nat.clog 2 (n + s) := h1
          simp only [h0, h1', hge3T, hltAddr, ↓reduceDIte]
          have hsub : 3 * T + (idx.val - 3) - 3 * stackPlainSteps s = idx.val - 3 := by
            dsimp only [T]; omega
          rw [hsub]
        · have h2 : idx = Fin.natAdd (3 + (s + 1) * b)
              ⟨idx.val - (3 + (s + 1) * b), by have := idx.isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          conv_lhs => rw [h2]
          rw [Circuit.eval_append, Fin.append_right, ih (by omega)]
          dsimp only
          have h1' : ¬idx.val < 3 + (s + 1) * Nat.clog 2 (n + s) := h1
          simp only [h0, h1', ↓reduceDIte]
          rfl
  unfold evalStackPlainCircuit
  rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
  have hT := hstep T le_rfl
  rw [List.take_of_length_le (by omega)] at hT
  rw [hT, encodeHState_S _ 0 (by dsimp only [T]; rw [stackPlainSteps_eq]; omega)]
  cases (execStackOps (0 : Language Bool) n (fun i => addrs.getD i 0) ops st₀).stack <;> rfl

/-- **Covering theorem for `TTOracle`**: every `n`-input `A`-oracle circuit of wire-weighted size
at most `s` has its truth table realized by some input `w` to `TTOracle n s`. -/
theorem TTOracle_covers_oracleCircuit (A : Language Bool) {n s : ℕ}
    (C : Circuit oracleSignature n 1) (hs : oracleCircuitSize C ≤ s) :
    ∃ w : Fin (stackOracleLen n s) → Bool,
      ∀ x : Fin n → Bool,
        (TTOracle n s).eval (oracleInterpretation A) w
            ⟨bitsToNatLE (List.ofFn x), by simpa using bitsToNatLE_lt (l := List.ofFn x)⟩ =
          C.eval (oracleInterpretation A) x 0 := by
  obtain ⟨ops, addrs, hops, haddLen, haddLt, hexec⟩ := exists_oracle_stack_program C hs
  refine ⟨packOracleProgram n s ops addrs, fun x => ?_⟩
  have haddrGetD : ∀ j < s + 1, addrs.getD j 0 < n + s := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact haddLt _ (List.getElem_mem _)
  unfold TTOracle TTOracleAux
  rw [Circuit.eval_pi]
  dsimp only
  have hxEq : (fun i : Fin n => (bitsToNatLE (List.ofFn x)).testBit i.val) = x :=
    funext (testBit_bitsToNatLE_ofFn x)
  rw [hxEq]
  obtain ⟨hSafe, hEval⟩ := hexec A x
  exact (eval_evalStackOracleCircuit A n s x ops addrs hops haddrGetD hSafe).trans hEval

/-- **Covering theorem for `TT`** (`[FM05]`, `ECCC_4_4_2024.tex:714`): every `n`-input De Morgan
circuit of size at most `s` has its truth table realized by some input `w` to `TT n s`. -/
theorem TT_covers_plainCircuit {n s : ℕ} (C : Circuit signature n 1) (hs : C.size ≤ s) :
    ∃ w : Fin (stackPlainLen n s) → Bool,
      ∀ x : Fin n → Bool,
        (TT n s).eval interpretation w
            ⟨bitsToNatLE (List.ofFn x), by simpa using bitsToNatLE_lt (l := List.ofFn x)⟩ =
          C.eval interpretation x 0 := by
  obtain ⟨ops, addrs, hops, hplain, haddLen, haddLt, hexec⟩ := exists_plain_stack_program C hs
  refine ⟨packPlainProgram n s ops addrs, fun x => ?_⟩
  have haddrGetD : ∀ j < s + 1, addrs.getD j 0 < n + s := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact haddLt _ (List.getElem_mem _)
  unfold TT TTAux
  rw [Circuit.eval_pi]
  dsimp only
  have hxEq : (fun i : Fin n => (bitsToNatLE (List.ofFn x)).testBit i.val) = x :=
    funext (testBit_bitsToNatLE_ofFn x)
  rw [hxEq]
  obtain ⟨hSafe, hEval⟩ := hexec x
  exact (eval_evalStackPlainCircuit n s x ops addrs hops hplain haddrGetD hSafe).trans hEval

/-! ### Uniform Polynomial-Time Construction of `TTOracleAux` and `TTAux` -/

private theorem computableInPolyTime_ttTriple_clog :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => Nat.clog 2 (p.1.2 + p.2))
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
  (ComputableInPolyTime.unary_clog_const 2).comp (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).snd'
    (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary))

private theorem computableInPolyTime_stackOracleLen_triple :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stackOracleLen p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have hs := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 3) hs) (.const 1))
      (.const 4))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hs (.const 1))
      computableInPolyTime_ttTriple_clog)

private theorem computableInPolyTime_stackPlainLen_triple :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stackPlainLen p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have hs := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hs (.const 1))
    (ComputableInPolyTime.unary_add' (.const 7) computableInPolyTime_ttTriple_clog)

/-- `TTOracleAux N n s` is uniformly constructible in time polynomial in unary `(N, n, s)`. -/
theorem computableCircuitCode_TTOracleAux :
    Circuit.ComputableCircuitCode
      (fun p : (ℕ × ℕ) × ℕ => TTOracleAux p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encOracleOp := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  have hN := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).fst'
  have hn := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).snd'
  have hs := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hb := computableInPolyTime_ttTriple_clog
  have hLU := computableInPolyTime_stackOracleLen_triple
  have hLB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stackOracleLen p.1.2 p.2) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hLU
  unfold TTOracleAux
  apply Circuit.computableCircuitCode_pi hLB hN
  let encQ := Circuit.encWithFinUnary encP fun p => p.1.1
  have hfst := Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := encQ))
  have hjU := Circuit.computableInPolyTime_withFinUnary_val
    (ComputableInPolyTime.id' (encIn := encQ))
  have hnQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 => q.1.1.2)
      encQ encUnary := hn.comp hfst
  have hsQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 => q.1.2)
      encQ encUnary := hs.comp hfst
  have hbQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      Nat.clog 2 (q.1.1.2 + q.1.2)) encQ encUnary := hb.comp hfst
  have hLUQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      stackOracleLen q.1.1.2 q.1.2) encQ encUnary := hLU.comp hfst
  have hLBQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      stackOracleLen q.1.1.2 q.1.2) encQ encNat := hLB.comp hfst
  have hTQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      stackOracleSteps q.1.2) encQ encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 3) hsQ) (.const 1)
  have hbAddrQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      (q.1.2 + 1) * Nat.clog 2 (q.1.1.2 + q.1.2)) encQ encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hsQ (.const 1)) hbQ
  have hSWQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      stateWidth q.1.1.2 q.1.2 (stackOracleSteps q.1.2)) encQ encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hTQ (ComputableInPolyTime.unary_add' hnQ hsQ))
            (ComputableInPolyTime.unary_add' hsQ (.const 1)))
          (ComputableInPolyTime.unary_add' hsQ (.const 2)))
        hsQ)
      (ComputableInPolyTime.unary_add' hsQ (.const 1))
  have hOffQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      4 * stackOracleSteps q.1.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (.const 4) hTQ)
  have hInit := computableCircuitCode_mapOp_toOracle
    (computableCircuitCode_initHStateCircuit hLBQ hnQ hsQ hTQ hjU)
  have hStep := computableCircuitCode_oracleStepCore hnQ hsQ
  have hUnroll := computableCircuitCode_unrollStepCircuit 4
    (fun q => stackOracleLen_pos q.1.1.2 q.1.2)
    (fun q => stackOracleAddr_le q.1.1.2 q.1.2)
    (stepCore := fun q => oracleStepCore q.1.1.2 q.1.2)
    (initC := fun q => (initHStateCircuit (stackOracleLen q.1.1.2 q.1.2) q.1.1.2 q.1.2
      (stackOracleSteps q.1.2) fun i => q.2.val.testBit i.val).mapOp toOracle)
    hLUQ hbAddrQ hSWQ hOffQ hTQ hStep hInit
  have hProj : Circuit.ComputableCircuitCode
      (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
        Circuit.wiring oracleSignature fun _ : Fin 1 =>
          (⟨0, stateWidth_oracle_pos q.1.1.2 q.1.2⟩ :
            Fin (stateWidth q.1.1.2 q.1.2 (stackOracleSteps q.1.2)))) encQ encOracleOp := by
    apply Circuit.computableCircuitCode_wiring (.const 1)
    exact ComputableInPolyTime.const 0
  unfold evalStackOracleCircuit
  exact Circuit.computableCircuitCode_comp hLBQ hProj hUnroll

/-- `TTAux N n s` is uniformly constructible in time polynomial in unary `(N, n, s)` (matching
`Definition [CHR23, §2.3]`, `ECCC_4_4_2024.tex:692-694`, where `N = 2 ^ n` gives `poly(2 ^ n)`
construction time). -/
theorem computableCircuitCode_TTAux :
    Circuit.ComputableCircuitCode
      (fun p : (ℕ × ℕ) × ℕ => TTAux p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  have hN := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).fst'
  have hn := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).snd'
  have hs := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hb := computableInPolyTime_ttTriple_clog
  have hLU := computableInPolyTime_stackPlainLen_triple
  have hLB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stackPlainLen p.1.2 p.2) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hLU
  unfold TTAux
  apply Circuit.computableCircuitCode_pi hLB hN
  let encQ := Circuit.encWithFinUnary encP fun p => p.1.1
  have hfst := Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := encQ))
  have hjU := Circuit.computableInPolyTime_withFinUnary_val
    (ComputableInPolyTime.id' (encIn := encQ))
  have hnQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 => q.1.1.2)
      encQ encUnary := hn.comp hfst
  have hsQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 => q.1.2)
      encQ encUnary := hs.comp hfst
  have hbQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      Nat.clog 2 (q.1.1.2 + q.1.2)) encQ encUnary := hb.comp hfst
  have hLUQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      stackPlainLen q.1.1.2 q.1.2) encQ encUnary := hLU.comp hfst
  have hLBQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      stackPlainLen q.1.1.2 q.1.2) encQ encNat := hLB.comp hfst
  have hTQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      stackPlainSteps q.1.2) encQ encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hsQ) (.const 1)
  have hbAddrQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      (q.1.2 + 1) * Nat.clog 2 (q.1.1.2 + q.1.2)) encQ encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hsQ (.const 1)) hbQ
  have hSWQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      stateWidth q.1.1.2 q.1.2 (stackPlainSteps q.1.2)) encQ encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hTQ (ComputableInPolyTime.unary_add' hnQ hsQ))
            (ComputableInPolyTime.unary_add' hsQ (.const 1)))
          (ComputableInPolyTime.unary_add' hsQ (.const 2)))
        hsQ)
      (ComputableInPolyTime.unary_add' hsQ (.const 1))
  have hOffQ : ComputableInPolyTime (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
      3 * stackPlainSteps q.1.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (.const 3) hTQ)
  have hInit := computableCircuitCode_initHStateCircuit hLBQ hnQ hsQ hTQ hjU
  have hStep := computableCircuitCode_plainStepCore hnQ hsQ
  have hUnroll := computableCircuitCode_unrollStepCircuit 3
    (fun q => stackPlainLen_pos q.1.1.2 q.1.2)
    (fun q => stackPlainAddr_le q.1.1.2 q.1.2)
    (stepCore := fun q => plainStepCore q.1.1.2 q.1.2)
    (initC := fun q => initHStateCircuit (stackPlainLen q.1.1.2 q.1.2) q.1.1.2 q.1.2
      (stackPlainSteps q.1.2) fun i => q.2.val.testBit i.val)
    hLUQ hbAddrQ hSWQ hOffQ hTQ hStep hInit
  have hProj : Circuit.ComputableCircuitCode
      (fun q : Σ p : (ℕ × ℕ) × ℕ, Fin p.1.1 =>
        Circuit.wiring signature fun _ : Fin 1 =>
          (⟨0, stateWidth_plain_pos q.1.1.2 q.1.2⟩ :
            Fin (stateWidth q.1.1.2 q.1.2 (stackPlainSteps q.1.2)))) encQ Boolean.encOp := by
    apply Circuit.computableCircuitCode_wiring (.const 1)
    exact ComputableInPolyTime.const 0
  unfold evalStackPlainCircuit
  exact Circuit.computableCircuitCode_comp hLBQ hProj hUnroll

/-- Constructing the full `OracleCircuitInst` for `TTOracleAux N n s` is computable in polynomial
time from unary `((N, n), s)`. -/
theorem computableInPolyTime_TTOracleInst :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        (⟨(stackOracleLen p.1.2 p.2, p.1.1), TTOracleAux p.1.1 p.1.2 p.2⟩ : OracleCircuitInst))
      (encPair (encPair encUnary encUnary) encUnary) encOracleCircuitInst := by
  have hN := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).fst'
  have hbuild := (computableInPolyTime_stackOracleLen_triple.prod hN).prod
    computableCircuitCode_TTOracleAux.computableInPolyTime
  exact hbuild.of_enc_eq fun _ => rfl

/-- Constructing the full `CircuitInst` for `TTAux N n s` is computable in polynomial time from
unary `((N, n), s)`. -/
theorem computableInPolyTime_TTInst :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        (⟨(stackPlainLen p.1.2 p.2, p.1.1), TTAux p.1.1 p.1.2 p.2⟩ : CircuitInst))
      (encPair (encPair encUnary encUnary) encUnary) encCircuitInst := by
  have hN := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).fst'
  have hbuild := (computableInPolyTime_stackPlainLen_triple.prod hN).prod
    computableCircuitCode_TTAux.computableInPolyTime
  exact hbuild.of_enc_eq fun _ => rfl

end Papers.arxiv_2310_17762
