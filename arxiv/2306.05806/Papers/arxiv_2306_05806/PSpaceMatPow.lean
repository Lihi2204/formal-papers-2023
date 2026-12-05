module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.NewtonCsanky
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Space Modular Matrix Powering and Csanky Determinant

This module implements polynomial-space modular matrix powering and Csanky determinant evaluation
on implicitly represented exponential-dimension (`N ≤ 2^{poly(n)}`) integer matrices:

* `matPowEntryMod`, `matPowEntryMod_spec`, `matPowEntryMod_polySpace`: explicit-stack
  divide-and-conquer evaluation of `((M ^ k) i j).val` in `ZMod p` using `O(log k)` stack depth.
* `tracePowMod`, `tracePowMod_spec`, `tracePowMod_polySpace`: modular trace `((M ^ k).trace).val`.
* `detModPrime`, `detModPrime_spec`, `detModPrime_polySpace`: modular determinant
  `(A.det : ZMod p).val` for every prime `p > N` via `det_zmod_eq_csanky`.
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM

/-! ### Part 1: Explicit-Stack Modular Matrix Powering -/

/-- Call frame for divide-and-conquer modular matrix powering `(M^k)_{i,j} mod p`. -/
structure PowFrame where
  /-- Exponent `k ≥ 2` being split into `k / 2` and `k - k / 2`. -/
  k : ℕ
  /-- Row index `i`. -/
  i : ℕ
  /-- Column index `j`. -/
  j : ℕ
  /-- Current summation index `t ∈ {0, ..., N - 1}`. -/
  t : ℕ
  /-- Running sum modulo `p`. -/
  acc : ℕ
  /-- `false` while evaluating `(M^{k/2})_{i,t}`; `true` while evaluating `(M^{k - k/2})_{t,j}`. -/
  phase : Bool
  /-- Cached left factor `(M^{k/2})_{i,t} mod p` when `phase = true`. -/
  leftVal : ℕ
  deriving Inhabited, DecidableEq

/-- Binary encoding of `PowFrame`. -/
enc_structure encPowFrame : PowFrame where
  k : encNat,
  i : encNat,
  j : encNat,
  t : encNat,
  acc : encNat,
  phase : encBool,
  leftVal : encNat

/-- Machine state for explicit-stack divide-and-conquer modular matrix powering. -/
structure PowState where
  /-- Pending parent frames. -/
  stack : List PowFrame
  /-- `true` when invoking `(curK, curI, curJ)`; `false` when returning `curVal`. -/
  isCall : Bool
  /-- Active call exponent. -/
  curK : ℕ
  /-- Active call row index. -/
  curI : ℕ
  /-- Active call column index. -/
  curJ : ℕ
  /-- Active return value modulo `p`. -/
  curVal : ℕ
  deriving Inhabited, DecidableEq

/-- Binary encoding of `PowState`. -/
enc_structure encPowState : PowState where
  stack : (encList encPowFrame),
  isCall : encBool,
  curK : encNat,
  curI : encNat,
  curJ : encNat,
  curVal : encNat

/-- Initial call state for computing `(M^k)_{i, j} mod p`. -/
@[expose] def powInitState (k i j : ℕ) : PowState :=
  { stack := [], isCall := true, curK := k, curI := i, curJ := j, curVal := 0 }

/-- Single step of the explicit-stack modular matrix-powering machine. -/
@[expose] def powStep (N p : ℕ) (entry : ℕ → ℕ → ℕ) (st : PowState) : PowState :=
  if p = 0 then
    { stack := [], isCall := false, curK := 0, curI := 0, curJ := 0, curVal := 0 }
  else if st.isCall then
    if st.curK = 0 then
      { stack := st.stack, isCall := false, curK := 0, curI := 0, curJ := 0,
        curVal := if st.curI = st.curJ then 1 % p else 0 }
    else if st.curK = 1 then
      { stack := st.stack, isCall := false, curK := 0, curI := 0, curJ := 0,
        curVal := entry st.curI st.curJ % p }
    else if N = 0 then
      { stack := st.stack, isCall := false, curK := 0, curI := 0, curJ := 0, curVal := 0 }
    else
      let f : PowFrame :=
        { k := st.curK, i := st.curI, j := st.curJ, t := 0, acc := 0,
          phase := false, leftVal := 0 }
      { stack := f :: st.stack, isCall := true, curK := st.curK / 2,
        curI := st.curI, curJ := 0, curVal := 0 }
  else if st.stack.isEmpty then
    st
  else
    let f := st.stack.headD default
    let rest := st.stack.tail
    if !f.phase then
      let f' : PowFrame :=
        { k := f.k, i := f.i, j := f.j, t := f.t, acc := f.acc,
          phase := true, leftVal := st.curVal }
      { stack := f' :: rest, isCall := true, curK := f.k - f.k / 2,
        curI := f.t, curJ := f.j, curVal := 0 }
    else
      let acc' := (f.acc + f.leftVal * st.curVal) % p
      let t' := f.t + 1
      if t' < N then
        let f' : PowFrame :=
          { k := f.k, i := f.i, j := f.j, t := t', acc := acc',
            phase := false, leftVal := 0 }
        { stack := f' :: rest, isCall := true, curK := f.k / 2,
          curI := f.i, curJ := t', curVal := 0 }
      else
        { stack := rest, isCall := false, curK := 0, curI := 0, curJ := 0, curVal := acc' }

/-- Exact number of steps taken by `powStep` to evaluate a call of exponent `k` on dimension `N`. -/
def powSteps (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
      let k1 := (k + 2) / 2
      let k2 := (k + 2) - k1
      1 + N * (powSteps N k1 + 1 + powSteps N k2 + 1)
termination_by k => k

/-- Polynomial-bit-length clock upper bound `2 ^ ((N.size + 3) * (k.size + 1))`. -/
@[expose] def powClock (N k : ℕ) : ℕ :=
  2 ^ ((N.size + 3) * (k.size + 1))

/-- Explicit-stack modular matrix-powering entry evaluator `((M^k) i j).val`. -/
@[expose] def matPowEntryMod (N p : ℕ) (entry : ℕ → ℕ → ℕ) (k i j : ℕ) : ℕ :=
  ((powStep N p entry)^[powClock N k] (powInitState k i j)).curVal

private theorem clog_two_div_two_lt {k : ℕ} (hk : 2 ≤ k) :
    Nat.clog 2 (k / 2) + 1 ≤ Nat.clog 2 k ∧ Nat.clog 2 (k - k / 2) + 1 ≤ Nat.clog 2 k := by
  have hd : 1 ≤ Nat.clog 2 k := by
    by_contra h
    have h0 : Nat.clog 2 k ≤ 0 := by omega
    have hle0 := (Nat.clog_le_iff_le_pow (by omega)).mp h0
    simp at hle0
    omega
  have hle : k ≤ 2 ^ Nat.clog 2 k := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
  have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
    conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ']
  have hhalf2 : k - k / 2 ≤ 2 ^ (Nat.clog 2 k - 1) := by omega
  have hhalf1 : k / 2 ≤ 2 ^ (Nat.clog 2 k - 1) := by omega
  have hc1 : Nat.clog 2 (k / 2) ≤ Nat.clog 2 k - 1 := Nat.clog_le_of_le_pow hhalf1
  have hc2 : Nat.clog 2 (k - k / 2) ≤ Nat.clog 2 k - 1 := Nat.clog_le_of_le_pow hhalf2
  omega

private theorem clog_two_le_size (k : ℕ) : Nat.clog 2 k ≤ k.size :=
  Nat.clog_le_of_le_pow (Nat.lt_size_self k).le

private theorem powSteps_le_two_pow_clog (N : ℕ) :
    ∀ k : ℕ, powSteps N k ≤ 2 ^ ((N.size + 3) * (Nat.clog 2 k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [powSteps]
      exact Nat.one_le_two_pow
    | 1 =>
      simp only [powSteps]
      exact Nat.one_le_two_pow
    | k + 2 =>
      set n := k + 2
      have hn : 2 ≤ n := by omega
      have hclog := clog_two_div_two_lt hn
      have hk1_lt : n / 2 < n := by omega
      have hk2_lt : n - n / 2 < n := by omega
      have ih1 := ih (n / 2) hk1_lt
      have ih2 := ih (n - n / 2) hk2_lt
      have hE : (N.size + 3) * (Nat.clog 2 (n / 2) + 1) ≤ (N.size + 3) * Nat.clog 2 n :=
        Nat.mul_le_mul_left _ hclog.1
      have hE2 : (N.size + 3) * (Nat.clog 2 (n - n / 2) + 1) ≤ (N.size + 3) * Nat.clog 2 n :=
        Nat.mul_le_mul_left _ hclog.2
      set P := 2 ^ ((N.size + 3) * Nat.clog 2 n)
      have hP_pos : 1 ≤ P := Nat.one_le_two_pow
      have h1 : powSteps N (n / 2) ≤ P := ih1.trans (Nat.pow_le_pow_right (by omega) hE)
      have h2 : powSteps N (n - n / 2) ≤ P := ih2.trans (Nat.pow_le_pow_right (by omega) hE2)
      have hNlt : N < 2 ^ N.size := Nat.lt_size_self N
      have h4N : 1 + 4 * N ≤ 2 ^ (N.size + 3) := by
        have h8 : 2 ^ (N.size + 3) = 8 * 2 ^ N.size := by rw [pow_add]; ring
        omega
      have hstep_eq :
          powSteps N n = 1 + N * (powSteps N (n / 2) + 1 + powSteps N (n - n / 2) + 1) := by
        simp only [n, powSteps]
      rw [hstep_eq]
      calc 1 + N * (powSteps N (n / 2) + 1 + powSteps N (n - n / 2) + 1)
          ≤ 1 + N * (4 * P) := by
            have : powSteps N (n / 2) + 1 + powSteps N (n - n / 2) + 1 ≤ 4 * P := by omega
            exact Nat.add_le_add_left (Nat.mul_le_mul_left N this) 1
        _ ≤ (1 + 4 * N) * P := by nlinarith
        _ ≤ 2 ^ (N.size + 3) * P := Nat.mul_le_mul_right P h4N
        _ = 2 ^ ((N.size + 3) * (Nat.clog 2 n + 1)) := by
            dsimp only [P]
            rw [← pow_add]
            congr 1
            ring

/-- `powClock N k` always dominates the exact recursion step count `powSteps N k`. -/
theorem powSteps_le_powClock (N k : ℕ) : powSteps N k ≤ powClock N k :=
  (powSteps_le_two_pow_clog N k).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (clog_two_le_size k) 1)))

private theorem powStep_fixed_halted (N p : ℕ) (entry : ℕ → ℕ → ℕ) (hp : 0 < p) (v : ℕ) :
    ∀ t : ℕ,
      (powStep N p entry)^[t]
        { stack := [], isCall := false, curK := 0, curI := 0, curJ := 0, curVal := v } =
      { stack := [], isCall := false, curK := 0, curI := 0, curJ := 0, curVal := v } := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [powStep, hp.ne']

/-- Exact recursive evaluator matching the stack machine for arbitrary `N, p, entry, k, i, j`. -/
private def matPowRef (N p : ℕ) (entry : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i = j then 1 % p else 0
  | 1, i, j => entry i j % p
  | k + 2, i, j =>
      let k1 := (k + 2) / 2
      let k2 := (k + 2) - k1
      N.fold (fun t _ acc =>
        (acc + matPowRef N p entry k1 i t * matPowRef N p entry k2 t j) % p) 0
termination_by k => k

private theorem matPowRef_lt {N p : ℕ} (hp : 0 < p) (entry : ℕ → ℕ → ℕ) :
    ∀ k i j, matPowRef N p entry k i j < p := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i j
    match k with
    | 0 =>
      simp only [matPowRef]
      split_ifs
      · exact Nat.mod_lt _ hp
      · exact hp
    | 1 =>
      simp only [matPowRef]
      exact Nat.mod_lt _ hp
    | k + 2 =>
      simp only [matPowRef]
      cases N with
      | zero => simpa using hp
      | succ m =>
        rw [Nat.fold_succ]
        exact Nat.mod_lt _ hp

/-- Unconditional execution specification and stack/value bounds for `powStep`. -/
private theorem powStep_spec_uncond (N p : ℕ) (hp : 0 < p) (entry : ℕ → ℕ → ℕ) :
    ∀ (k i j : ℕ) (rest : List PowFrame),
      let init : PowState :=
        { stack := rest, isCall := true, curK := k, curI := i, curJ := j, curVal := 0 }
      (powStep N p entry)^[powSteps N k] init =
        { stack := rest, isCall := false, curK := 0, curI := 0, curJ := 0,
          curVal := matPowRef N p entry k i j } ∧
      ∀ s ≤ powSteps N k,
        let st := (powStep N p entry)^[s] init
        ∃ extra : List PowFrame,
          st.stack = extra ++ rest ∧
          extra.length ≤ Nat.clog 2 k ∧
          (∀ f ∈ extra,
            f.k ≤ k ∧ f.i ≤ max i (max j N) ∧ f.j ≤ max i (max j N) ∧
            f.t ≤ N ∧ f.acc < p ∧ f.leftVal < p) ∧
          st.curK ≤ k ∧ st.curI ≤ max i (max j N) ∧ st.curJ ≤ max i (max j N) ∧
          st.curVal < p := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i j rest
    set M := max i (max j N)
    have hiM : i ≤ M := le_max_left _ _
    have hjM : j ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hNM : N ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    match k with
    | 0 =>
      refine ⟨?_, ?_⟩
      · simp [powSteps, powStep, hp.ne', matPowRef]
      · intro s hs
        have h01 : s = 0 ∨ s = 1 := by simp only [powSteps] at hs; omega
        rcases h01 with rfl | rfl
        · exact ⟨[], by simp, by simp, by simp, le_rfl, hiM, hjM, hp⟩
        · refine ⟨[], by simp [powStep, hp.ne'], by simp, by simp, by simp [powStep, hp.ne'],
            by simp [powStep, hp.ne'], by simp [powStep, hp.ne'], ?_⟩
          simp only [Function.iterate_one, powStep, hp.ne', ↓reduceIte]
          split_ifs
          · exact Nat.mod_lt _ hp
          · exact hp
    | 1 =>
      refine ⟨?_, ?_⟩
      · simp [powSteps, powStep, hp.ne', matPowRef]
      · intro s hs
        have h01 : s = 0 ∨ s = 1 := by simp only [powSteps] at hs; omega
        rcases h01 with rfl | rfl
        · exact ⟨[], by simp, by simp, by simp, le_rfl, hiM, hjM, hp⟩
        · exact ⟨[], by simp [powStep, hp.ne'], by simp, by simp, by simp [powStep, hp.ne'],
            by simp [powStep, hp.ne'], by simp [powStep, hp.ne'],
            by simp [powStep, hp.ne', Nat.mod_lt _ hp]⟩
    | k + 2 =>
      set n := k + 2
      set k1 := n / 2
      set k2 := n - k1
      have hn : 2 ≤ n := by omega
      have hclog := clog_two_div_two_lt hn
      have hk1_clog : Nat.clog 2 k1 + 1 ≤ Nat.clog 2 n := hclog.1
      have hk2_clog : Nat.clog 2 k2 + 1 ≤ Nat.clog 2 n := hclog.2
      have hk1_lt : k1 < n := by omega
      have hk2_lt : k2 < n := by omega
      have hN0 : N = 0 ∨ 0 < N := Nat.eq_zero_or_pos N
      rcases hN0 with rfl | hNpos
      · refine ⟨?_, ?_⟩
        · simp [powSteps, powStep, hp.ne', matPowRef, n]
        · intro s hs
          have h01 : s = 0 ∨ s = 1 := by
            have hps0 : powSteps 0 n = 1 := by simp only [n, powSteps]; simp
            omega
          rcases h01 with rfl | rfl
          · exact ⟨[], by simp, by simp, by simp, le_rfl, hiM, hjM, hp⟩
          · exact ⟨[], by simp [powStep, hp.ne', n], by simp, by simp,
              by simp [powStep, hp.ne', n], by simp [powStep, hp.ne', n],
              by simp [powStep, hp.ne', n], by simp [powStep, hp.ne', n, hp]⟩
      · set L1 := powSteps N k1
        set L2 := powSteps N k2
        set stride := L1 + 1 + L2 + 1
        let accOf : ℕ → ℕ := fun t =>
          t.fold (fun u _ acc =>
            (acc + matPowRef N p entry k1 i u * matPowRef N p entry k2 u j) % p) 0
        have hacc_lt : ∀ t, accOf t < p := fun t => by
          cases t with
          | zero => simpa [accOf] using hp
          | succ m =>
            simp only [accOf, Nat.fold_succ]
            exact Nat.mod_lt _ hp
        let frmOf : ℕ → PowFrame := fun t =>
          { k := n, i := i, j := j, t := t, acc := accOf t, phase := false, leftVal := 0 }
        let loopSt : ℕ → PowState := fun t =>
          if t < N then
            { stack := frmOf t :: rest, isCall := true, curK := k1, curI := i, curJ := t,
              curVal := 0 }
          else
            { stack := rest, isCall := false, curK := 0, curI := 0, curJ := 0,
              curVal := accOf N }
        have hstep0 :
            powStep N p entry
              { stack := rest, isCall := true, curK := n, curI := i, curJ := j, curVal := 0 } =
            loopSt 0 := by
          simp [powStep, hp.ne', hNpos.ne', loopSt, hNpos, frmOf, accOf, k1, n]
        have hloop_step : ∀ t < N,
            (powStep N p entry)^[stride] (loopSt t) = loopSt (t + 1) ∧
            ∀ r ≤ stride,
              let st := (powStep N p entry)^[r] (loopSt t)
              ∃ extra : List PowFrame,
                st.stack = extra ++ rest ∧
                extra.length ≤ Nat.clog 2 n ∧
                (∀ f ∈ extra,
                  f.k ≤ n ∧ f.i ≤ M ∧ f.j ≤ M ∧ f.t ≤ N ∧ f.acc < p ∧ f.leftVal < p) ∧
                st.curK ≤ n ∧ st.curI ≤ M ∧ st.curJ ≤ M ∧ st.curVal < p := by
          intro t ht
          have htM : t ≤ M := ht.le.trans hNM
          have hst_t : loopSt t =
              { stack := frmOf t :: rest, isCall := true, curK := k1, curI := i, curJ := t,
                curVal := 0 } := by
            simp [loopSt, ht]
          have h1 := ih k1 hk1_lt i t (frmOf t :: rest)
          have hM1 : max i (max t N) ≤ M := max_le hiM (max_le htM hNM)
          set v1 := matPowRef N p entry k1 i t
          have hv1_lt : v1 < p := matPowRef_lt hp entry k1 i t
          let f' : PowFrame :=
            { k := n, i := i, j := j, t := t, acc := accOf t, phase := true, leftVal := v1 }
          have hmid1 :
              powStep N p entry
                { stack := frmOf t :: rest, isCall := false, curK := 0, curI := 0, curJ := 0,
                  curVal := v1 } =
              { stack := f' :: rest, isCall := true, curK := k2, curI := t, curJ := j,
                curVal := 0 } := by
            simp [powStep, hp.ne', frmOf, f', k2, k1]
          have h2 := ih k2 hk2_lt t j (f' :: rest)
          have hM2 : max t (max j N) ≤ M := max_le htM (max_le hjM hNM)
          set v2 := matPowRef N p entry k2 t j
          have hv2_lt : v2 < p := matPowRef_lt hp entry k2 t j
          have hacc_succ : (accOf t + v1 * v2) % p = accOf (t + 1) := by
            simp [accOf, Nat.fold_succ, v1, v2]
          have hmid2 :
              powStep N p entry
                { stack := f' :: rest, isCall := false, curK := 0, curI := 0, curJ := 0,
                  curVal := v2 } =
              loopSt (t + 1) := by
            by_cases ht1 : t + 1 < N
            · simp [powStep, hp.ne', f', hacc_succ, loopSt, ht1, frmOf, k1]
            · have heqN : t + 1 = N := by omega
              simp [powStep, hp.ne', f', hacc_succ, loopSt, heqN]
          have hrun_L1 : (powStep N p entry)^[L1] (loopSt t) =
              { stack := frmOf t :: rest, isCall := false, curK := 0, curI := 0, curJ := 0,
                curVal := v1 } := by
            rw [hst_t]; exact h1.1
          have hrun_L1_1 : (powStep N p entry)^[L1 + 1] (loopSt t) =
              { stack := f' :: rest, isCall := true, curK := k2, curI := t, curJ := j,
                curVal := 0 } := by
            rw [Function.iterate_succ_apply', hrun_L1, hmid1]
          have hrun_L1_1_L2 : (powStep N p entry)^[L1 + 1 + L2] (loopSt t) =
              { stack := f' :: rest, isCall := false, curK := 0, curI := 0, curJ := 0,
                curVal := v2 } := by
            rw [add_comm (L1 + 1) L2, Function.iterate_add_apply, hrun_L1_1]
            exact h2.1
          have hrun_full : (powStep N p entry)^[stride] (loopSt t) = loopSt (t + 1) := by
            rw [show stride = (L1 + 1 + L2) + 1 from rfl, Function.iterate_succ_apply',
              hrun_L1_1_L2, hmid2]
          refine ⟨hrun_full, fun r hr => ?_⟩
          by_cases hr1 : r ≤ L1
          · rw [hst_t]
            obtain ⟨ex, hex_st, hex_len, hex_mem, hck, hci, hcj, hcv⟩ := h1.2 r hr1
            refine ⟨ex ++ [frmOf t], by simp [hex_st], by simp; omega, ?_,
              by omega, hci.trans hM1, hcj.trans hM1, hcv⟩
            intro f hf
            simp only [List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · obtain ⟨a, b, c, d, e, g⟩ := hex_mem f hf
              exact ⟨by omega, b.trans hM1, c.trans hM1, d, e, g⟩
            · exact ⟨le_rfl, hiM, hjM, ht.le, hacc_lt t, hp⟩
          · by_cases hr2 : r ≤ L1 + 1 + L2
            · have hr_eq : r = (r - (L1 + 1)) + (L1 + 1) := by omega
              rw [hr_eq, Function.iterate_add_apply, hrun_L1_1]
              obtain ⟨ex, hex_st, hex_len, hex_mem, hck, hci, hcj, hcv⟩ :=
                h2.2 (r - (L1 + 1)) (by omega)
              refine ⟨ex ++ [f'], by simp [hex_st], by simp; omega, ?_,
                by omega, hci.trans hM2, hcj.trans hM2, hcv⟩
              intro f hf
              simp only [List.mem_append, List.mem_singleton] at hf
              rcases hf with hf | rfl
              · obtain ⟨a, b, c, d, e, g⟩ := hex_mem f hf
                exact ⟨by omega, b.trans hM2, c.trans hM2, d, e, g⟩
              · exact ⟨le_rfl, hiM, hjM, ht.le, hacc_lt t, hv1_lt⟩
            · have hr_eq : r = stride := by omega
              rw [hr_eq, hrun_full]
              by_cases ht1 : t + 1 < N
              · refine ⟨[frmOf (t + 1)], by simp [loopSt, ht1], by simp; omega, ?_,
                  by simp only [loopSt, ht1, ↓reduceIte]; omega, by simp [loopSt, ht1, hiM],
                  by simp only [loopSt, ht1, ↓reduceIte]; exact ht1.le.trans hNM,
                  by simp [loopSt, ht1, hp]⟩
                intro f hf
                simp only [List.mem_singleton] at hf
                subst hf
                exact ⟨le_rfl, hiM, hjM, ht1.le, hacc_lt (t + 1), hp⟩
              · refine ⟨[], by simp [loopSt, ht1], by simp, by simp,
                  by simp [loopSt, ht1], by simp [loopSt, ht1], by simp [loopSt, ht1],
                  by simp [loopSt, ht1, hacc_lt N]⟩
        have hloop_iter : ∀ t ≤ N,
            (powStep N p entry)^[t * stride] (loopSt 0) = loopSt t := by
          intro t ht
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Nat.succ_mul, add_comm (t * stride) stride, Function.iterate_add_apply,
              iht (by omega)]
            exact (hloop_step t (by omega)).1
        have hps_eq : powSteps N n = 1 + N * stride := by
          simp only [n, powSteps, stride, L1, L2, k1, k2]
        refine ⟨?_, ?_⟩
        · rw [hps_eq, add_comm 1 (N * stride), Function.iterate_add_apply,
            Function.iterate_one, hstep0, hloop_iter N le_rfl]
          simp [loopSt, accOf, matPowRef, k1, k2, n]
        · intro s hs
          by_cases hs0 : s = 0
          · subst hs0
            exact ⟨[], by simp, by simp, by simp, le_rfl, hiM, hjM, hp⟩
          · have hs1 : s = (s - 1) + 1 := by omega
            have hs_le : s - 1 ≤ N * stride := by rw [hps_eq] at hs; omega
            have hstride_pos : 0 < stride := by omega
            by_cases hfull : s - 1 = N * stride
            · rw [hs1, Function.iterate_add_apply, Function.iterate_one, hstep0, hfull,
                hloop_iter N le_rfl]
              exact ⟨[], by simp [loopSt], by simp, by simp,
                by simp [loopSt], by simp [loopSt], by simp [loopSt],
                by simp [loopSt, hacc_lt N]⟩
            · have hs_lt : s - 1 < N * stride := by omega
              set t := (s - 1) / stride
              set r := (s - 1) % stride
              have ht_lt : t < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              have hr_le : r ≤ stride := (Nat.mod_lt _ hstride_pos).le
              have hs_decomp : s - 1 = r + t * stride := by
                have hdm : stride * t + r = s - 1 := Nat.div_add_mod (s - 1) stride
                rw [mul_comm] at hdm
                omega
              rw [hs1, Function.iterate_add_apply, Function.iterate_one, hstep0, hs_decomp,
                Function.iterate_add_apply, hloop_iter t ht_lt.le]
              exact (hloop_step t ht_lt).2 r hr_le

/-- `matPowRef` agrees with `((M ^ k) i j).val` in `ZMod p`. -/
private theorem matPowRef_eq_matrix_pow {N p : ℕ} (hp : 0 < p) (entry : ℕ → ℕ → ℕ)
    (M : Matrix (Fin N) (Fin N) (ZMod p))
    (hM : ∀ (i j : Fin N), ((entry i.1 j.1 % p : ℕ) : ZMod p) = M i j) :
    ∀ (k : ℕ) (i j : Fin N), matPowRef N p entry k i.1 j.1 = ((M ^ k) i j).val := by
  have : NeZero p := ⟨hp.ne'⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i j
    match k with
    | 0 =>
      simp only [matPowRef, pow_zero]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Matrix.one_apply_eq]
        rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast]
      · have hval : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hval, Matrix.one_apply_ne hij]
    | 1 =>
      simp only [matPowRef, pow_one]
      have h := congrArg ZMod.val (hM i j)
      simpa [ZMod.val_natCast, Nat.mod_mod] using h
    | k + 2 =>
      set n := k + 2
      set k1 := n / 2
      set k2 := n - k1
      have hk1_lt : k1 < n := by omega
      have hk2_lt : k2 < n := by omega
      have hfold_cast : ∀ t (ht : t ≤ N),
          ((t.fold (fun u _ acc =>
              (acc + matPowRef N p entry k1 i.1 u * matPowRef N p entry k2 u j.1) % p) 0 : ℕ) :
              ZMod p) =
            ∑ u ∈ (Finset.univ : Finset (Fin N)).filter (fun u : Fin N => u.1 < t),
              (M ^ k1) i u * (M ^ k2) u j := by
        intro t ht
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.fold_succ]
          have hlt : t < N := by omega
          have hcast :
              (((t.fold (fun u _ acc =>
                  (acc + matPowRef N p entry k1 i.1 u * matPowRef N p entry k2 u j.1) % p) 0 +
                matPowRef N p entry k1 i.1 t * matPowRef N p entry k2 t j.1) % p : ℕ) : ZMod p) =
              ((t.fold (fun u _ acc =>
                  (acc + matPowRef N p entry k1 i.1 u * matPowRef N p entry k2 u j.1) % p) 0 : ℕ) :
                  ZMod p) +
                ((matPowRef N p entry k1 i.1 t : ℕ) : ZMod p) *
                  ((matPowRef N p entry k2 t j.1 : ℕ) : ZMod p) := by
            rw [ZMod.natCast_mod]
            push_cast
            rfl
          rw [hcast, iht (by omega)]
          have h1 := ih k1 hk1_lt i ⟨t, hlt⟩
          have h2 := ih k2 hk2_lt ⟨t, hlt⟩ j
          rw [h1, h2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hset :
              (Finset.univ : Finset (Fin N)).filter (fun u : Fin N => u.1 < t + 1) =
                insert ⟨t, hlt⟩
                  ((Finset.univ : Finset (Fin N)).filter (fun u : Fin N => u.1 < t)) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hset, Finset.sum_insert (by simp), add_comm]
      have hfull := hfold_cast N le_rfl
      have hfilt :
          (Finset.univ : Finset (Fin N)).filter (fun u : Fin N => u.1 < N) = Finset.univ := by
        ext u; simp
      rw [hfilt, ← Matrix.mul_apply, ← pow_add, show k1 + k2 = n by omega] at hfull
      have hlt_ref : matPowRef N p entry n i.1 j.1 < p := matPowRef_lt hp entry n i.1 j.1
      have hval := congrArg ZMod.val hfull
      have href_eq : matPowRef N p entry n i.1 j.1 =
          N.fold (fun u _ acc =>
            (acc + matPowRef N p entry k1 i.1 u * matPowRef N p entry k2 u j.1) % p) 0 := by
        simp only [n, matPowRef, k1, k2]
      rw [← href_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_ref] at hval
      exact hval

/-- Exact correctness of `matPowEntryMod`: for every `p > 0` and matrix `M` over `ZMod p`,
`matPowEntryMod N p entry k i j = ((M ^ k) i j).val`. -/
theorem matPowEntryMod_spec {N p : ℕ} (hp : 0 < p) (entry : ℕ → ℕ → ℕ)
    (M : Matrix (Fin N) (Fin N) (ZMod p))
    (hM : ∀ (i j : Fin N), ((entry i.1 j.1 % p : ℕ) : ZMod p) = M i j)
    (k : ℕ) (i j : Fin N) :
    matPowEntryMod N p entry k i.1 j.1 = ((M ^ k) i j).val := by
  unfold matPowEntryMod powInitState
  have hle : powSteps N k ≤ powClock N k := powSteps_le_powClock N k
  have hdecomp : powClock N k = (powClock N k - powSteps N k) + powSteps N k := by omega
  rw [hdecomp, Function.iterate_add_apply, (powStep_spec_uncond N p hp entry k i.1 j.1 []).1,
    powStep_fixed_halted N p entry hp]
  exact matPowRef_eq_matrix_pow hp entry M hM k i j

/-! ### Polynomial-Space Certificate for `matPowEntryMod` -/

private theorem length_encBool_eq (b : Bool) : (encBool b).length = 1 := by
  cases b <;> rfl

private theorem length_encPowFrame_le (f : PowFrame) {B : ℕ}
    (hk : f.k.size ≤ B) (hi : f.i.size ≤ B) (hj : f.j.size ≤ B)
    (ht : f.t.size ≤ B) (ha : f.acc.size ≤ B) (hl : f.leftVal.size ≤ B) :
    (encPowFrame f).length ≤ 128 * (B + 1) := by
  have hlen : (encPowFrame f).length =
      2 * (encNat f.k).length + 1 +
        (2 * (encNat f.i).length + 1 +
          (2 * (encNat f.j).length + 1 +
            (2 * (encNat f.t).length + 1 +
              (2 * (encNat f.acc).length + 1 +
                (2 * (encBool f.phase).length + 1 + (encNat f.leftVal).length))))) := by
    simp only [encPowFrame, encPowFrameFields, Function.Embedding.trans_apply, length_encPair]
    rfl
  rw [hlen, length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size,
    length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size, length_encBool_eq]
  omega

private theorem length_encPowState_le (st : PowState) {D B : ℕ}
    (hlen : st.stack.length ≤ D)
    (hmem : ∀ f ∈ st.stack,
      f.k.size ≤ B ∧ f.i.size ≤ B ∧ f.j.size ≤ B ∧
      f.t.size ≤ B ∧ f.acc.size ≤ B ∧ f.leftVal.size ≤ B)
    (hck : st.curK.size ≤ B) (hci : st.curI.size ≤ B)
    (hcj : st.curJ.size ≤ B) (hcv : st.curVal.size ≤ B) :
    (encPowState st).length ≤ 600 * (D + 1) * (B + 1) := by
  have hlist : (encList encPowFrame st.stack).length ≤ D * (2 * (128 * (B + 1)) + 1) :=
    (length_encList_le encPowFrame st.stack (b := 128 * (B + 1)) fun f hf => by
      obtain ⟨a, b, c, d, e, g⟩ := hmem f hf
      exact length_encPowFrame_le f a b c d e g).trans
      (Nat.mul_le_mul_right _ hlen)
  have hst : (encPowState st).length =
      2 * (encList encPowFrame st.stack).length + 1 +
        (2 * (encBool st.isCall).length + 1 +
          (2 * (encNat st.curK).length + 1 +
            (2 * (encNat st.curI).length + 1 +
              (2 * (encNat st.curJ).length + 1 + (encNat st.curVal).length)))) := by
    simp only [encPowState, encPowStateFields, Function.Embedding.trans_apply, length_encPair]
    rfl
  rw [hst, length_encBool_eq, length_encNat_eq_size, length_encNat_eq_size,
    length_encNat_eq_size, length_encNat_eq_size]
  nlinarith

private theorem nat_size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := by
  rw [← length_encNat_eq_size, ← length_encNat_eq_size]
  exact length_encNat_mono h

section PolySpaceCerts

open scoped Papers.arxiv_2306_05806

private theorem binary_eq' {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) encIn encBool :=
  ComputableInPolyTime.decide_eq' hf hg

/-- **Generic PSPACE Matrix Powering**: if the dimension `dim`, modulus `modP`, and entry oracle
`entry` are computable in `PolyTime`/`PolySpace`, then `matPowEntryMod` is `ComputableInPolySpace`.
-/
theorem matPowEntryMod_polySpace {α : Type} [Inhabited α] {encIn : α ↪ List Bool}
    {dim modP : α → ℕ} {entry : α × ℕ × ℕ → ℕ}
    (hdim : ComputableInPolyTime dim encIn encNat)
    (hmod : ComputableInPolyTime modP encIn encNat)
    (hentry : ComputableInPolySpace entry (encPair encIn (encPair encNat encNat)) encNat) :
    ComputableInPolySpace
      (fun q : α × ℕ × ℕ × ℕ =>
        matPowEntryMod (dim q.1) (modP q.1) (fun i j => entry (q.1, i, j)) q.2.1 q.2.2.1 q.2.2.2)
      (encPair encIn (encPair encNat (encPair encNat encNat))) encNat := by
  let encQ := encPair encIn (encPair encNat (encPair encNat encNat))
  let encS := encPair encIn encPowState
  have hdimQ : ComputableInPolyTime (fun q : α × ℕ × ℕ × ℕ => dim q.1) encQ encNat :=
    hdim.comp (ComputableInPolyTime.fst _ _)
  have hkQ : ComputableInPolyTime (fun q : α × ℕ × ℕ × ℕ => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hiQ : ComputableInPolyTime (fun q : α × ℕ × ℕ × ℕ => q.2.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hjQ : ComputableInPolyTime (fun q : α × ℕ × ℕ × ℕ => q.2.2.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hclock : ComputableInPolyTime
      (fun q : α × ℕ × ℕ × ℕ => powClock (dim q.1) q.2.1) encQ encNat := by
    unfold powClock
    have hsN : ComputableInPolyTime (fun q : α × ℕ × ℕ × ℕ => (dim q.1).size + 3) encQ encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hdimQ)
        (ComputableInPolyTime.const 3)
    have hsk : ComputableInPolyTime (fun q : α × ℕ × ℕ × ℕ => q.2.1.size + 1) encQ encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hkQ)
        (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_mul' hsN hsk)
  have hinit : ComputableInPolySpace
      (fun q : α × ℕ × ℕ × ℕ => (q.1, powInitState q.2.1 q.2.2.1 q.2.2.2)) encQ encS :=
    ComputableInPolySpace.of_polyTime
      ((ComputableInPolyTime.fst _ _).prod
        (encPowState_mk_polyTime (ComputableInPolyTime.const []) (ComputableInPolyTime.const true)
          hkQ hiQ hjQ (ComputableInPolyTime.const 0)))
  have hstep : ComputableInPolySpace
      (fun p : α × PowState =>
        (p.1, powStep (dim p.1) (modP p.1) (fun i j => entry (p.1, i, j)) p.2))
      encS encS := by
    have ha : ComputableInPolyTime (fun p : α × PowState => p.1) encS encIn :=
      ComputableInPolyTime.fst _ _
    have hst : ComputableInPolyTime (fun p : α × PowState => p.2) encS encPowState :=
      ComputableInPolyTime.snd _ _
    have hN := hdim.comp ha
    have hP := hmod.comp ha
    have hstk := encPowState_stack_polyTime hst
    have hisCall := encPowState_isCall_polyTime hst
    have hcurK := encPowState_curK_polyTime hst
    have hcurI := encPowState_curI_polyTime hst
    have hcurJ := encPowState_curJ_polyTime hst
    have hcurVal := encPowState_curVal_polyTime hst
    have hentryVal : ComputableInPolySpace
        (fun p : α × PowState => entry (p.1, p.2.curI, p.2.curJ) % modP p.1) encS encNat :=
      (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
        ((hentry.comp (ComputableInPolySpace.of_polyTime (ha.prod (hcurI.prod hcurJ)))).prod
          (ComputableInPolySpace.of_polyTime hP))
    have hbrK1 : ComputableInPolySpace
        (fun p : α × PowState =>
          PowState.mk p.2.stack false 0 0 0 (entry (p.1, p.2.curI, p.2.curJ) % modP p.1))
        encS encPowState :=
      (ComputableInPolySpace.of_polyTime (encPowState_mk_polyTime
        (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.const false)
        (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.snd _ _))).comp
        ((ComputableInPolySpace.of_polyTime hstk).prod hentryVal)
    have hbrP0 : ComputableInPolyTime
        (fun _ : α × PowState => PowState.mk [] false 0 0 0 0) encS encPowState :=
      ComputableInPolyTime.const _
    have hbrK0 := encPowState_mk_polyTime hstk (.const false) (.const 0) (.const 0) (.const 0)
      ((binary_eq' hcurI hcurJ).ite
        (ComputableInPolyTime.binary_mod' (.const 1) hP) (.const 0))
    have hbrN0 : ComputableInPolyTime
        (fun p : α × PowState => PowState.mk p.2.stack false 0 0 0 0) encS encPowState :=
      encPowState_mk_polyTime hstk (.const false) (.const 0) (.const 0) (.const 0) (.const 0)
    have hbrPush : ComputableInPolyTime
        (fun p : α × PowState =>
          PowState.mk
            (PowFrame.mk p.2.curK p.2.curI p.2.curJ 0 0 false 0 :: p.2.stack)
            true (p.2.curK / 2) p.2.curI 0 0) encS encPowState :=
      encPowState_mk_polyTime
        (ComputableInPolyTime.cons'
          (encPowFrame_mk_polyTime hcurK hcurI hcurJ (.const 0) (.const 0)
            (.const false) (.const 0)) hstk)
        (.const true)
        (ComputableInPolyTime.binary_div' hcurK (.const 2))
        hcurI (.const 0) (.const 0)
    have hhead : ComputableInPolyTime (fun p : α × PowState => p.2.stack.headD default)
        encS encPowFrame :=
      ComputableInPolyTime.listHeadDWithInput hstk (.const default)
    have htail : ComputableInPolyTime (fun p : α × PowState => p.2.stack.tail)
        encS (encList encPowFrame) :=
      (ComputableInPolyTime.listTail encPowFrame).comp hstk
    have hfk := encPowFrame_k_polyTime hhead
    have hfi := encPowFrame_i_polyTime hhead
    have hfj := encPowFrame_j_polyTime hhead
    have hft := encPowFrame_t_polyTime hhead
    have hfacc := encPowFrame_acc_polyTime hhead
    have hfph := encPowFrame_phase_polyTime hhead
    have hflv := encPowFrame_leftVal_polyTime hhead
    have hacc' : ComputableInPolyTime
        (fun p : α × PowState =>
          let f := p.2.stack.headD default
          (f.acc + f.leftVal * p.2.curVal) % modP p.1) encS encNat :=
      ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_add' hfacc
          (ComputableInPolyTime.binary_mul.comp (hflv.prod hcurVal))) hP
    have ht' : ComputableInPolyTime
        (fun p : α × PowState => (p.2.stack.headD default).t + 1) encS encNat :=
      ComputableInPolyTime.binary_add' hft (.const 1)
    have hbrRet :=
      ((ComputableInPolyTime.listIsEmpty' encPowFrame).comp hstk).ite hst
        ((ComputableInPolyTime.bool_not.comp hfph).ite
          (encPowState_mk_polyTime
            (ComputableInPolyTime.cons'
              (encPowFrame_mk_polyTime hfk hfi hfj hft hfacc (.const true) hcurVal) htail)
            (.const true)
            (ComputableInPolyTime.binary_sub' hfk
              (ComputableInPolyTime.binary_div' hfk (.const 2)))
            hft hfj (.const 0))
          ((ComputableInPolyTime.binary_lt' ht' hN).ite
            (encPowState_mk_polyTime
              (ComputableInPolyTime.cons'
                (encPowFrame_mk_polyTime hfk hfi hfj ht' hacc' (.const false) (.const 0)) htail)
              (.const true)
              (ComputableInPolyTime.binary_div' hfk (.const 2))
              hfi ht' (.const 0))
            (encPowState_mk_polyTime htail (.const false) (.const 0) (.const 0) (.const 0) hacc')))
    have hstepSt : ComputableInPolySpace
        (fun p : α × PowState => powStep (dim p.1) (modP p.1) (fun i j => entry (p.1, i, j)) p.2)
        encS encPowState :=
      ((ComputableInPolySpace.of_polyTime (binary_eq' hP (.const 0))).ite
        (ComputableInPolySpace.of_polyTime hbrP0)
        ((ComputableInPolySpace.of_polyTime hisCall).ite
          ((ComputableInPolySpace.of_polyTime (binary_eq' hcurK (.const 0))).ite
            (ComputableInPolySpace.of_polyTime hbrK0)
            ((ComputableInPolySpace.of_polyTime (binary_eq' hcurK (.const 1))).ite
              hbrK1
              ((ComputableInPolySpace.of_polyTime (binary_eq' hN (.const 0))).ite
                (ComputableInPolySpace.of_polyTime hbrN0)
                (ComputableInPolySpace.of_polyTime hbrPush))))
          (ComputableInPolySpace.of_polyTime hbrRet))).congr fun p => by
        simp [powStep]
    exact (ComputableInPolySpace.of_polyTime ha).prod hstepSt
  have h1 : PolyBounded (fun q : α × ℕ × ℕ × ℕ => (encQ q).length)
      (fun q => (encIn q.1).length) :=
    (ComputableInPolyTime.fst _ _).polyBounded_length
  have h2 : PolyBounded (fun q : α × ℕ × ℕ × ℕ => (encQ q).length)
      (fun q => (encNat q.2.1).length) := hkQ.polyBounded_length
  have h3 : PolyBounded (fun q : α × ℕ × ℕ × ℕ => (encQ q).length)
      (fun q => (encNat q.2.2.1).length) := hiQ.polyBounded_length
  have h4 : PolyBounded (fun q : α × ℕ × ℕ × ℕ => (encQ q).length)
      (fun q => (encNat q.2.2.2).length) := hjQ.polyBounded_length
  have h5 : PolyBounded (fun q : α × ℕ × ℕ × ℕ => (encQ q).length)
      (fun q => (encNat (dim q.1)).length) := hdimQ.polyBounded_length
  have h6 : PolyBounded (fun q : α × ℕ × ℕ × ℕ => (encQ q).length)
      (fun q => (encNat (modP q.1)).length) :=
    (hmod.comp (ComputableInPolyTime.fst _ _)).polyBounded_length
  have hB : PolyBounded (fun q : α × ℕ × ℕ × ℕ => (encQ q).length)
      (fun q =>
        2 * (encIn q.1).length + 1 +
          600 * ((encNat q.2.1).length + 1) *
            ((encNat q.2.1).length + (encNat q.2.2.1).length + (encNat q.2.2.2).length +
              (encNat (dim q.1)).length + (encNat (modP q.1)).length + 2)) :=
    (((PolyBounded.const 2).mul h1).add (PolyBounded.const 1)).add
      (((PolyBounded.const 600).mul (h2.add (PolyBounded.const 1))).mul
        (((((h2.add h3).add h4).add h5).add h6).add (PolyBounded.const 2)))
  have hiter_eq : ∀ (a : α) (st : PowState) (s : ℕ),
      (fun p : α × PowState =>
        (p.1, powStep (dim p.1) (modP p.1) (fun i j => entry (p.1, i, j)) p.2))^[s] (a, st) =
      (a, (powStep (dim a) (modP a) (fun i j => entry (a, i, j)))^[s] st) := by
    intro a st s
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
  have hrun := ComputableInPolySpace.iterate hclock hinit hstep hB (fun q s hs => by
    rw [hiter_eq, length_encPair]
    set a := q.1
    set k := q.2.1
    set i := q.2.2.1
    set j := q.2.2.2
    set N := dim a
    set p := modP a
    set B0 := k.size + i.size + j.size + N.size + p.size + 1
    have hB0_eq :
        (encNat k).length + (encNat i).length + (encNat j).length +
          (encNat N).length + (encNat p).length + 2 = B0 + 1 := by
      simp only [length_encNat_eq_size, B0]
    rw [hB0_eq, length_encNat_eq_size]
    refine Nat.add_le_add_left ?_ _
    dsimp only [powInitState]
    by_cases hp0 : p = 0
    · cases s with
      | zero =>
        refine length_encPowState_le _ (D := k.size) (B := B0)
          (by simp) (by simp)
          (by simp only [Function.iterate_zero_apply, B0]; omega)
          (by simp only [Function.iterate_zero_apply, B0]; omega)
          (by simp only [Function.iterate_zero_apply, B0]; omega)
          (by simp only [Function.iterate_zero_apply, Nat.size_zero, B0]; omega)
      | succ s' =>
        have hz : (powStep N p (fun u v => entry (a, u, v)))^[s' + 1]
            { stack := [], isCall := true, curK := k, curI := i, curJ := j, curVal := 0 } =
            { stack := [], isCall := false, curK := 0, curI := 0, curJ := 0, curVal := 0 } := by
          rw [Function.iterate_succ_apply']
          simp [powStep, hp0]
        rw [hz]
        exact length_encPowState_le _ (D := k.size) (B := B0)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
      have hspec := powStep_spec_uncond N p hp_pos (fun u v => entry (a, u, v)) k i j []
      have hmax_sz : (max i (max j N)).size ≤ B0 := by
        have hi_le : i.size ≤ B0 := by omega
        have hj_le : j.size ≤ B0 := by omega
        have hN_le : N.size ≤ B0 := by omega
        rcases max_choice i (max j N) with h1 | h1
        · rw [h1]; exact hi_le
        · rw [h1]
          rcases max_choice j N with h2 | h2
          · rw [h2]; exact hj_le
          · rw [h2]; exact hN_le
      by_cases hs_le : s ≤ powSteps N k
      · obtain ⟨ex, hex_st, hex_len, hex_mem, hck, hci, hcj, hcv⟩ := hspec.2 s hs_le
        refine length_encPowState_le _ (D := k.size) (B := B0) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hex_st, List.append_nil]; exact hex_len.trans (clog_two_le_size k)
        · intro f hf
          rw [hex_st, List.append_nil] at hf
          obtain ⟨fk, fi, fj, ft, fa, fl⟩ := hex_mem f hf
          exact ⟨(nat_size_le_of_le fk).trans (by omega),
            (nat_size_le_of_le fi).trans hmax_sz,
            (nat_size_le_of_le fj).trans hmax_sz,
            (nat_size_le_of_le ft).trans (by omega),
            (nat_size_le_of_le fa.le).trans (by omega),
            (nat_size_le_of_le fl.le).trans (by omega)⟩
        · exact (nat_size_le_of_le hck).trans (by omega)
        · exact (nat_size_le_of_le hci).trans hmax_sz
        · exact (nat_size_le_of_le hcj).trans hmax_sz
        · exact (nat_size_le_of_le hcv.le).trans (by omega)
      · have hdecomp : s = (s - powSteps N k) + powSteps N k := by omega
        rw [hdecomp, Function.iterate_add_apply, hspec.1,
          powStep_fixed_halted N p _ hp_pos]
        exact length_encPowState_le _ (D := k.size) (B := B0)
          (by simp) (by simp) (by simp) (by simp) (by simp)
          ((nat_size_le_of_le (matPowRef_lt hp_pos _ k i j).le).trans (by omega)))
  have hextract := (ComputableInPolySpace.of_polyTime
    (encPowState_curVal_polyTime (ComputableInPolyTime.snd _ _))).comp hrun
  exact hextract.congr fun q => by
    simp only [hiter_eq, matPowEntryMod]

private theorem matPowEntryMod_zero (N : ℕ) (entry : ℕ → ℕ → ℕ) (k i j : ℕ) :
    matPowEntryMod N 0 entry k i j = 0 := by
  unfold matPowEntryMod
  have hpos : 0 < powClock N k := Nat.two_pow_pos _
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hc, Function.iterate_succ_apply']
  simp [powStep]

attribute [local irreducible] powStep powClock matPowEntryMod

/-! ### Part 2: Trace of Powers and Modular Csanky Determinant in `PolySpace` -/

/-- Compute `((A ^ k).trace : ZMod p).val` in `PolySpace` by summing diagonal entries of
`matPowEntryMod`. -/
@[expose] def tracePowMod (N p : ℕ) (entry : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  if p = 0 then 0
  else N.fold (fun i _ acc => (acc + matPowEntryMod N p entry k i i) % p) 0

/-- Exact correctness of `tracePowMod`: for `p > 0`, `tracePowMod` returns `((M ^ k).trace).val`.
-/
theorem tracePowMod_spec {N p : ℕ} (hp : 0 < p) (entry : ℕ → ℕ → ℕ)
    (M : Matrix (Fin N) (Fin N) (ZMod p))
    (hM : ∀ (i j : Fin N), ((entry i.1 j.1 % p : ℕ) : ZMod p) = M i j) (k : ℕ) :
    tracePowMod N p entry k = ((M ^ k).trace).val := by
  have : NeZero p := ⟨hp.ne'⟩
  have hfold : ∀ t (ht : t ≤ N),
      ((t.fold (fun i _ acc => (acc + matPowEntryMod N p entry k i i) % p) 0 : ℕ) : ZMod p) =
        ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i : Fin N => i.1 < t), (M ^ k) i i := by
    intro t ht
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Nat.fold_succ]
      have hlt : t < N := by omega
      rw [ZMod.natCast_mod]
      push_cast
      rw [iht (by omega), matPowEntryMod_spec hp entry M hM k ⟨t, hlt⟩ ⟨t, hlt⟩,
        ZMod.natCast_zmod_val]
      have hset :
          (Finset.univ : Finset (Fin N)).filter (fun i : Fin N => i.1 < t + 1) =
            insert ⟨t, hlt⟩
              ((Finset.univ : Finset (Fin N)).filter (fun i : Fin N => i.1 < t)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
  have hfull := hfold N le_rfl
  have hfilt : (Finset.univ : Finset (Fin N)).filter (fun i : Fin N => i.1 < N) = Finset.univ := by
    ext u; simp
  rw [hfilt] at hfull
  have hlt_tr : tracePowMod N p entry k < p := by
    unfold tracePowMod
    simp only [hp.ne', ↓reduceIte]
    cases N with
    | zero => simpa using hp
    | succ m => rw [Nat.fold_succ]; exact Nat.mod_lt _ hp
  have hval := congrArg ZMod.val hfull
  have heq : tracePowMod N p entry k =
      N.fold (fun i _ acc => (acc + matPowEntryMod N p entry k i i) % p) 0 := by
    simp [tracePowMod, hp.ne']
  rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_tr] at hval
  simpa [Matrix.trace, Matrix.diag] using hval

/-- `tracePowMod` is computable in `PolySpace`. -/
theorem tracePowMod_polySpace {α : Type} [Inhabited α] {encIn : α ↪ List Bool}
    {dim modP : α → ℕ} {entry : α × ℕ × ℕ → ℕ}
    (hdim : ComputableInPolyTime dim encIn encNat)
    (hmod : ComputableInPolyTime modP encIn encNat)
    (hentry : ComputableInPolySpace entry (encPair encIn (encPair encNat encNat)) encNat) :
    ComputableInPolySpace
      (fun q : α × ℕ => tracePowMod (dim q.1) (modP q.1) (fun i j => entry (q.1, i, j)) q.2)
      (encPair encIn encNat) encNat := by
  let encQ := encPair encIn encNat
  have ha : ComputableInPolyTime (fun q : α × ℕ => q.1) encQ encIn :=
    ComputableInPolyTime.fst _ _
  have hN : ComputableInPolyTime (fun q : α × ℕ => dim q.1) encQ encNat := hdim.comp ha
  have hP : ComputableInPolyTime (fun q : α × ℕ => modP q.1) encQ encNat := hmod.comp ha
  have hpow := matPowEntryMod_polySpace hdim hmod hentry
  let encStepIn := encPair encQ (encPair encNat encNat)
  have hstep : ComputableInPolySpace
      (fun r : (α × ℕ) × ℕ × ℕ =>
        (r.2.2 + matPowEntryMod (dim r.1.1) (modP r.1.1)
          (fun i j => entry (r.1.1, i, j)) r.1.2 r.2.1 r.2.1) % modP r.1.1)
      encStepIn encNat := by
    have hq : ComputableInPolyTime (fun r : (α × ℕ) × ℕ × ℕ => r.1) encStepIn encQ :=
      ComputableInPolyTime.fst _ _
    have hi : ComputableInPolyTime (fun r : (α × ℕ) × ℕ × ℕ => r.2.1) encStepIn encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hacc : ComputableInPolyTime (fun r : (α × ℕ) × ℕ × ℕ => r.2.2) encStepIn encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hdiag : ComputableInPolySpace
        (fun r : (α × ℕ) × ℕ × ℕ =>
          matPowEntryMod (dim r.1.1) (modP r.1.1)
            (fun i j => entry (r.1.1, i, j)) r.1.2 r.2.1 r.2.1)
        encStepIn encNat :=
      hpow.comp (ComputableInPolySpace.of_polyTime
        ((ha.comp hq).prod (((ComputableInPolyTime.snd _ _).comp hq).prod (hi.prod hi))))
    exact (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_add).comp
          ((ComputableInPolySpace.of_polyTime hacc).prod hdiag)).prod
        (ComputableInPolySpace.of_polyTime (hP.comp hq)))
  have hfold := (ComputableInPolySpace.natFold_spec
    (step := fun (q : α × ℕ) i acc =>
      (acc + matPowEntryMod (dim q.1) (modP q.1) (fun u v => entry (q.1, u, v)) q.2 i i) %
        modP q.1)
    (init := fun _ => 0) (count := fun q => dim q.1)
    (bound := fun q => (encNat (modP q.1)).length + 1)
    hN (ComputableInPolySpace.of_polyTime (.const 0)) hstep
    (fun q _ acc => acc ≤ modP q.1)
    (fun _ => Nat.zero_le _)
    (fun q _ acc _ hle => by
      by_cases hp0 : modP q.1 = 0
      · simp [hp0, matPowEntryMod_zero]; omega
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le)
    (hP.polyBounded_length.add (PolyBounded.const 1))
    (fun q _ acc _ hle => (length_encNat_mono hle).trans (by omega))).1
  have hP0 := ComputableInPolySpace.of_polyTime (binary_eq' hP (.const 0))
  exact (hP0.ite (ComputableInPolySpace.of_polyTime (.const 0)) hfold).congr fun q => by
    simp [tracePowMod]

attribute [local irreducible] tracePowMod

/-- Entry `(r, c)` of `-csankyLowerMat A` modulo prime `p`: equals
`(p - (tr(A^{r - c}) * r^{p - 2}) % p) % p` for `c < r` and `0` otherwise. -/
@[expose] def csankyNegEntry (N p : ℕ) (entry : ℕ → ℕ → ℕ) (r c : ℕ) : ℕ :=
  if c < r then
    let tr := tracePowMod N p entry (r - c)
    let invR := powMod p r (p - 2)
    let posVal := (tr * invR) % p
    (p - posVal) % p
  else 0

private theorem csankyNegEntry_eq_zmod {N p : ℕ} [Fact p.Prime] (hNp : N < p)
    (entry : ℕ → ℕ → ℕ) (M : Matrix (Fin N) (Fin N) (ZMod p))
    (hM : ∀ (i j : Fin N), ((entry i.1 j.1 % p : ℕ) : ZMod p) = M i j)
    (r c : Fin (N + 1)) :
    ((csankyNegEntry N p entry r.1 c.1 % p : ℕ) : ZMod p) = (-csankyLowerMat M) r c := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  simp only [csankyNegEntry, Matrix.neg_apply, csankyLowerMat_apply]
  by_cases hcr : c.1 < r.1
  · simp only [hcr, ↓reduceIte]
    have hr_pos : 0 < r.1 := by omega
    have hr_lt : r.1 < p := lt_of_le_of_lt (Nat.le_of_lt_succ r.2) hNp
    have hr_ne : (r.1 : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hr_pos hr_lt
    have hpow : ((powMod p r.1 (p - 2) : ℕ) : ZMod p) = (r.1 : ZMod p)⁻¹ := by
      rw [powMod_of_ne_zero hp_pos.ne', ZMod.natCast_mod, Nat.cast_pow]
      apply mul_left_cancel₀ hr_ne
      rw [mul_inv_cancel₀ hr_ne, ← pow_succ', show (p - 2) + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hr_ne
    have htr : ((tracePowMod N p entry (r.1 - c.1) : ℕ) : ZMod p) = (M ^ (r.1 - c.1)).trace := by
      rw [tracePowMod_spec hp_pos entry M hM (r.1 - c.1), ZMod.natCast_zmod_val]
    set posVal := (tracePowMod N p entry (r.1 - c.1) * powMod p r.1 (p - 2)) % p
    have hpos_le : posVal ≤ p := (Nat.mod_lt _ hp_pos).le
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hpos_le, ZMod.natCast_self, zero_sub]
    rw [ZMod.natCast_mod, Nat.cast_mul, htr, hpow]
  · simp [hcr]

/-- Modular determinant `(A.det : ZMod p).val` via Csanky's formula over `ZMod p` (`p > N`). -/
@[expose] def detModPrime (N p : ℕ) (entry : ℕ → ℕ → ℕ) : ℕ :=
  if p = 0 then 0
  else
    let s := (N + 1).fold (fun m _ acc =>
      (acc + matPowEntryMod (N + 1) p (csankyNegEntry N p entry) m N 0) % p) 0
    if N % 2 = 0 then s % p else (p - s % p) % p

/-- Exact correctness of `detModPrime`: for every prime `p > N` and integer matrix `A`,
`detModPrime N p entry = (A.det : ZMod p).val`. -/
theorem detModPrime_spec {N p : ℕ} [Fact p.Prime] (hNp : N < p) (entry : ℕ → ℕ → ℕ)
    (A : Matrix (Fin N) (Fin N) ℤ)
    (hA : ∀ (i j : Fin N), ((entry i.1 j.1 % p : ℕ) : ZMod p) = (A i j : ZMod p)) :
    detModPrime N p entry = (A.det : ZMod p).val := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  let M : Matrix (Fin N) (Fin N) (ZMod p) := A.map (Int.castRingHom (ZMod p))
  have hM : ∀ i j : Fin N, ((entry i.1 j.1 % p : ℕ) : ZMod p) = M i j := hA
  have hL : ∀ r c : Fin (N + 1),
      ((csankyNegEntry N p entry r.1 c.1 % p : ℕ) : ZMod p) = (-csankyLowerMat M) r c :=
    csankyNegEntry_eq_zmod hNp entry M hM
  have hfold : ∀ t (ht : t ≤ N + 1),
      ((t.fold (fun m _ acc =>
          (acc + matPowEntryMod (N + 1) p (csankyNegEntry N p entry) m N 0) % p) 0 : ℕ) :
          ZMod p) =
        ∑ m ∈ Finset.range t, ((-csankyLowerMat M) ^ m) (Fin.last N) 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Nat.fold_succ, Finset.sum_range_succ, ZMod.natCast_mod]
      push_cast
      have hmat : matPowEntryMod (N + 1) p (csankyNegEntry N p entry) t N 0 =
          (((-csankyLowerMat M) ^ t) (Fin.last N) 0).val := by
        simpa [Fin.val_last] using
          matPowEntryMod_spec hp_pos (csankyNegEntry N p entry) (-csankyLowerMat M) hL t
            (Fin.last N) 0
      rw [iht (by omega), hmat, ZMod.natCast_zmod_val]
  set s := (N + 1).fold (fun m _ acc =>
    (acc + matPowEntryMod (N + 1) p (csankyNegEntry N p entry) m N 0) % p) 0
  have hs_cast : (s : ZMod p) =
      ∑ m ∈ Finset.range (N + 1), ((-csankyLowerMat M) ^ m) (Fin.last N) 0 :=
    hfold (N + 1) le_rfl
  have hdet := intCast_det_eq_csanky hNp A
  have hlt : detModPrime N p entry < p := by
    unfold detModPrime
    simp only [hp_pos.ne', ↓reduceIte]
    split_ifs <;> exact Nat.mod_lt _ hp_pos
  have hcast : ((detModPrime N p entry : ℕ) : ZMod p) = (A.det : ZMod p) := by
    unfold detModPrime
    simp only [hp_pos.ne', ↓reduceIte]
    rw [hdet]
    by_cases hev : N % 2 = 0
    · have hsign : (-1 : ZMod p) ^ N = 1 := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hev
        rw [hq, pow_mul]; norm_num
      simp only [hev, ↓reduceIte, ZMod.natCast_mod, hs_cast, hsign, one_mul, M, s]
    · have hsign : (-1 : ZMod p) ^ N = -1 := by
        have hodd : N = 2 * (N / 2) + 1 := by omega
        rw [hodd, pow_succ, pow_mul]; norm_num
      have hsle : s % p ≤ p := (Nat.mod_lt _ hp_pos).le
      simp only [hev, ↓reduceIte, ZMod.natCast_mod, Nat.cast_sub hsle, ZMod.natCast_self,
        zero_sub, hs_cast, hsign, neg_one_mul, M, s]
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
  exact hv

private theorem csankyNegEntry_polySpace {α : Type} [Inhabited α] {encIn : α ↪ List Bool}
    {dim modP : α → ℕ} {entry : α × ℕ × ℕ → ℕ}
    (hdim : ComputableInPolyTime dim encIn encNat)
    (hmod : ComputableInPolyTime modP encIn encNat)
    (hentry : ComputableInPolySpace entry (encPair encIn (encPair encNat encNat)) encNat) :
    ComputableInPolySpace
      (fun q : α × ℕ × ℕ =>
        csankyNegEntry (dim q.1) (modP q.1) (fun i j => entry (q.1, i, j)) q.2.1 q.2.2)
      (encPair encIn (encPair encNat encNat)) encNat := by
  let encE := encPair encIn (encPair encNat encNat)
  have htr := tracePowMod_polySpace hdim hmod hentry
  have ha : ComputableInPolyTime (fun q : α × ℕ × ℕ => q.1) encE encIn :=
    ComputableInPolyTime.fst _ _
  have hr : ComputableInPolyTime (fun q : α × ℕ × ℕ => q.2.1) encE encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hc : ComputableInPolyTime (fun q : α × ℕ × ℕ => q.2.2) encE encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hP : ComputableInPolyTime (fun q : α × ℕ × ℕ => modP q.1) encE encNat := hmod.comp ha
  have htrVal : ComputableInPolySpace
      (fun q : α × ℕ × ℕ =>
        tracePowMod (dim q.1) (modP q.1) (fun i j => entry (q.1, i, j)) (q.2.1 - q.2.2))
      encE encNat :=
    htr.comp (ComputableInPolySpace.of_polyTime
      (ha.prod (ComputableInPolyTime.binary_sub' hr hc)))
  have hinvR : ComputableInPolyTime
      (fun q : α × ℕ × ℕ => powMod (modP q.1) q.2.1 (modP q.1 - 2)) encE encNat :=
    computableInPolyTime_powMod hP hr (ComputableInPolyTime.binary_sub' hP (.const 2))
  have hposVal : ComputableInPolySpace
      (fun q : α × ℕ × ℕ =>
        (tracePowMod (dim q.1) (modP q.1) (fun i j => entry (q.1, i, j)) (q.2.1 - q.2.2) *
          powMod (modP q.1) q.2.1 (modP q.1 - 2)) % modP q.1) encE encNat :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mul).comp
          (htrVal.prod (ComputableInPolySpace.of_polyTime hinvR))).prod
        (ComputableInPolySpace.of_polyTime hP))
  have hnegVal : ComputableInPolySpace
      (fun q : α × ℕ × ℕ =>
        (modP q.1 -
          (tracePowMod (dim q.1) (modP q.1) (fun i j => entry (q.1, i, j)) (q.2.1 - q.2.2) *
            powMod (modP q.1) q.2.1 (modP q.1 - 2)) % modP q.1) % modP q.1)
      encE encNat :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (((ComputableInPolySpace.of_polyTime
          (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.fst _ _)
            (ComputableInPolyTime.snd _ _))).comp
          ((ComputableInPolySpace.of_polyTime hP).prod hposVal)).prod
        (ComputableInPolySpace.of_polyTime hP))
  exact ((ComputableInPolySpace.of_polyTime (ComputableInPolyTime.binary_lt' hc hr)).ite
    hnegVal (ComputableInPolySpace.of_polyTime (.const 0))).congr fun q => by
    simp [csankyNegEntry]

attribute [local irreducible] csankyNegEntry

/-- `detModPrime` is computable in `PolySpace`. -/
theorem detModPrime_polySpace {α : Type} [Inhabited α] {encIn : α ↪ List Bool}
    {dim modP : α → ℕ} {entry : α × ℕ × ℕ → ℕ}
    (hdim : ComputableInPolyTime dim encIn encNat)
    (hmod : ComputableInPolyTime modP encIn encNat)
    (hentry : ComputableInPolySpace entry (encPair encIn (encPair encNat encNat)) encNat) :
    ComputableInPolySpace
      (fun a : α => detModPrime (dim a) (modP a) (fun i j => entry (a, i, j)))
      encIn encNat := by
  have hcsankyEntry := csankyNegEntry_polySpace hdim hmod hentry
  have hdim1 : ComputableInPolyTime (fun a => dim a + 1) encIn encNat :=
    ComputableInPolyTime.binary_add' hdim (.const 1)
  have hpowL := matPowEntryMod_polySpace hdim1 hmod hcsankyEntry
  let encFoldIn := encPair encIn (encPair encNat encNat)
  have hfoldStep : ComputableInPolySpace
      (fun r : α × ℕ × ℕ =>
        (r.2.2 + matPowEntryMod (dim r.1 + 1) (modP r.1)
          (csankyNegEntry (dim r.1) (modP r.1) (fun i j => entry (r.1, i, j)))
          r.2.1 (dim r.1) 0) % modP r.1)
      encFoldIn encNat := by
    have ha : ComputableInPolyTime (fun r : α × ℕ × ℕ => r.1) encFoldIn encIn :=
      ComputableInPolyTime.fst _ _
    have hm : ComputableInPolyTime (fun r : α × ℕ × ℕ => r.2.1) encFoldIn encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hacc : ComputableInPolyTime (fun r : α × ℕ × ℕ => r.2.2) encFoldIn encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hval : ComputableInPolySpace
        (fun r : α × ℕ × ℕ =>
          matPowEntryMod (dim r.1 + 1) (modP r.1)
            (csankyNegEntry (dim r.1) (modP r.1) (fun i j => entry (r.1, i, j)))
            r.2.1 (dim r.1) 0)
        encFoldIn encNat :=
      hpowL.comp (ComputableInPolySpace.of_polyTime
        (ha.prod (hm.prod ((hdim.comp ha).prod (.const 0)))))
    exact (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_add).comp
          ((ComputableInPolySpace.of_polyTime hacc).prod hval)).prod
        (ComputableInPolySpace.of_polyTime (hmod.comp ha)))
  have hsum := (ComputableInPolySpace.natFold_spec
    (step := fun (a : α) m acc =>
      (acc + matPowEntryMod (dim a + 1) (modP a)
        (csankyNegEntry (dim a) (modP a) (fun i j => entry (a, i, j))) m (dim a) 0) % modP a)
    (init := fun _ => 0) (count := fun a => dim a + 1)
    (bound := fun a => (encNat (modP a)).length + 1)
    hdim1 (ComputableInPolySpace.of_polyTime (.const 0)) hfoldStep
    (fun a _ acc => acc ≤ modP a)
    (fun _ => Nat.zero_le _)
    (fun a _ acc _ hle => by
      by_cases hp0 : modP a = 0
      · simp [hp0, matPowEntryMod_zero]; omega
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le)
    (hmod.polyBounded_length.add (PolyBounded.const 1))
    (fun a _ acc _ hle => (length_encNat_mono hle).trans (by omega))).1
  have hmodS : ComputableInPolySpace
      (fun a : α =>
        ((dim a + 1).fold (fun m _ acc =>
          (acc + matPowEntryMod (dim a + 1) (modP a)
            (csankyNegEntry (dim a) (modP a) (fun i j => entry (a, i, j))) m (dim a) 0) %
            modP a) 0) % modP a)
      encIn encNat :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (hsum.prod (ComputableInPolySpace.of_polyTime hmod))
  have hnegS : ComputableInPolySpace
      (fun a : α =>
        (modP a -
          ((dim a + 1).fold (fun m _ acc =>
            (acc + matPowEntryMod (dim a + 1) (modP a)
              (csankyNegEntry (dim a) (modP a) (fun i j => entry (a, i, j))) m (dim a) 0) %
              modP a) 0) % modP a) % modP a)
      encIn encNat :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (((ComputableInPolySpace.of_polyTime
          (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.fst _ _)
            (ComputableInPolyTime.snd _ _))).comp
          ((ComputableInPolySpace.of_polyTime hmod).prod hmodS)).prod
        (ComputableInPolySpace.of_polyTime hmod))
  have hev := ComputableInPolySpace.of_polyTime
    (binary_eq' (ComputableInPolyTime.binary_mod' hdim (.const 2)) (.const 0))
  have hp0 := ComputableInPolySpace.of_polyTime (binary_eq' hmod (.const 0))
  exact (hp0.ite (ComputableInPolySpace.of_polyTime (.const 0)) (hev.ite hmodS hnegS)).congr
    fun a => by simp [detModPrime]

end PolySpaceCerts

end Papers.arxiv_2306_05806
