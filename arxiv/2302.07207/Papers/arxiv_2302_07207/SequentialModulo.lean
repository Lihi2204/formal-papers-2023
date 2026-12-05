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

public import Cslib.Computability.Automata.DA.Basic
public import Papers.arxiv_2302_07207.LatticeLinear
public import TauCeti.Computability.DFAO

import Mathlib.Tactic.Linarith

/-!
# Sequential Modulo Models, Modulo Automata, and Precomputed Tables

This module formalizes Section 5 (`\label{section:mod-sequential}`, `main.tex:626-790`) and
Section 6.2.3 (`main.tex:1042-1043`) of *Tolerance to Asynchrony in Algorithms for Multiplication
and Modulo* (`arXiv:2302.07207`):

- Section 5.1 (`\label{subsection:long-division}`, `main.tex:637-662`):
  `Division-Modulo(n, m)` by long division, including a compiling counterexample for the two
  off-by-one guards in the literal pseudocode (`i < |n|` and `ans > m`, `main.tex:649-652`) and
  full correctness plus step-count bound (`≤ |n|`) for the repaired algorithm (`i ≤ |n|`,
  `ans ≥ m`).
- Section 5.2 (`\label{subsection:dfa-modulo}`, `main.tex:664-747`):
  the remainder automaton `M = (Q, Σ, δ, q₀)` with no accepting states, formalized via both
  `Cslib.Automata.DA` and `TauCeti.DFAO`, Example 2 (`\label{figure:mod3-dfa}`, `main.tex:670-709`),
  a compiling counterexample for the out-of-bounds loop endpoints in Figure 3
  (`\label{figure:dfa-modulo}`, `main.tex:725, 735`), and the repaired division-free counter sweep
  constructing `δ` in `2m` constant-time updates.
- Section 6.2.3 (`main.tex:1042-1043`):
  precomputed `m × m` transition tables `δ_sum` and `δ_mul` (with `δ_mul` built iteratively from
  `δ_sum` without calling `%`) and their correctness proofs.
-/

public section

namespace Papers.arxiv_2302_07207

open Cslib Cslib.Automata TauCeti

/-! ## Section 5.1: Modulo by Long Division (`main.tex:637-662`) -/

/-- One literal loop step of `Division-Modulo` from `main.tex:651-652`, subtracting `m` only when
strictly greater (`ans > m`). -/
@[expose] def divisionModuloLiteralStep (m acc : ℕ) (b : Bool) : ℕ :=
  let a := 2 * acc + bitNat b
  if m < a then a - m else a

/-- Literal pseudocode of `Division-Modulo(n, m)` (`main.tex:647-653`): initializes
`ans = n[1 : |m| - 1]` and iterates `while (i < |n|)` with `if ans > m then ans = ans - m`. -/
@[expose] def divisionModuloLiteral (n : List Bool) (m mLen : ℕ) : ℕ :=
  let init := bitVal (n.take (mLen - 1))
  let body := (n.drop (mLen - 1)).take (n.length - mLen)
  body.foldl (divisionModuloLiteralStep m) init

/-- Counterexample showing that the literal pseudocode `Division-Modulo` at `main.tex:647-653`
returns an incorrect remainder even when `|n| = 4` and `|m| = 2` are powers of `2` and both
operands have leading bit `1`: for `n = 1000₂ = 8` and `m = 10₂ = 2`, it returns `2 ≠ 0 = 8 % 2`.
Also holds on `n = 10₂ = 2, m = 10₂ = 2` (returns `1 ≠ 0`). -/
theorem divisionModuloLiteral_counterexample :
    let n : List Bool := [true, false, false, false]
    let m : List Bool := [true, false]
    n.length = 2 ^ 2 ∧ m.length = 2 ^ 1 ∧
      divisionModuloLiteral n (bitVal m) m.length = 2 ∧
      bitVal n % bitVal m = 0 ∧
      divisionModuloLiteral n (bitVal m) m.length ≠ bitVal n % bitVal m := by
  decide

/-- One repaired loop step of `Division-Modulo`: appends bit `b` and subtracts `m` whenever
`ans ≥ m`. -/
@[expose] def divisionModuloStep (m acc : ℕ) (b : Bool) : ℕ :=
  let a := 2 * acc + bitNat b
  if m ≤ a then a - m else a

/-- Repaired `Division-Modulo(n, m)` (`main.tex:647-653` with `i ≤ |n|` and `if ans ≥ m`):
initializes `ans = n[1 : |m| - 1]` and processes all remaining bits `n[|m| : |n|]`. -/
@[expose] def divisionModulo (n : List Bool) (m mLen : ℕ) : ℕ :=
  let init := bitVal (n.take (mLen - 1))
  (n.drop (mLen - 1)).foldl (divisionModuloStep m) init

private theorem divisionModuloStep_eq_mod {m acc : ℕ} (hacc : acc < m) (b : Bool) :
    divisionModuloStep m acc b = (2 * acc + bitNat b) % m := by
  simp only [divisionModuloStep]
  have hb : bitNat b < 2 := bitNat_lt_two b
  split_ifs with hle
  · have hlt : 2 * acc + bitNat b - m < m := by omega
    have hadd : 2 * acc + bitNat b = (2 * acc + bitNat b - m) + m := by omega
    conv_rhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem foldl_divisionModuloStep_eq {m acc : ℕ} (hacc : acc < m) (bs : List Bool) :
    bs.foldl (divisionModuloStep m) acc = (acc * 2 ^ bs.length + bitVal bs) % m := by
  induction bs generalizing acc with
  | nil =>
    simp [Nat.mod_eq_of_lt hacc]
  | cons b tl ih =>
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hacc
    rw [List.foldl_cons, divisionModuloStep_eq_mod hacc b]
    have hstep_lt : (2 * acc + bitNat b) % m < m := Nat.mod_lt _ hm_pos
    rw [ih hstep_lt, List.length_cons, bitVal_cons, pow_succ]
    calc
      ((2 * acc + bitNat b) % m * 2 ^ tl.length + bitVal tl) % m
          = ((2 * acc + bitNat b) * 2 ^ tl.length + bitVal tl) % m := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      _ = (acc * (2 ^ tl.length * 2) + (bitNat b * 2 ^ tl.length + bitVal tl)) % m := by
            congr 1; ring

/-- Correctness of repaired `Division-Modulo(n, m)` (`main.tex:637-662`):
for any bitstring `n` and positive modulus `m` of canonical bit-length `mLen`
(`1 ≤ mLen ≤ |n|` and `2 ^ (mLen - 1) ≤ m`), `divisionModulo n m mLen = bitVal n % m`. -/
theorem divisionModulo_eq_mod {n : List Bool} {m mLen : ℕ}
    (h1 : 1 ≤ mLen) (hmn : mLen ≤ n.length) (hmsb : 2 ^ (mLen - 1) ≤ m) :
    divisionModulo n m mLen = bitVal n % m := by
  have htake_len : (n.take (mLen - 1)).length = mLen - 1 := by
    rw [List.length_take]; omega
  have hinit_lt : bitVal (n.take (mLen - 1)) < m := by
    calc
      bitVal (n.take (mLen - 1)) < 2 ^ (n.take (mLen - 1)).length := bitVal_lt_two_pow _
      _ = 2 ^ (mLen - 1) := by rw [htake_len]
      _ ≤ m := hmsb
  unfold divisionModulo
  rw [foldl_divisionModuloStep_eq hinit_lt]
  have hsplit : bitVal n =
      bitVal (n.take (mLen - 1)) * 2 ^ (n.drop (mLen - 1)).length +
        bitVal (n.drop (mLen - 1)) := by
    conv_lhs => rw [← List.take_append_drop (mLen - 1) n]
    exact bitVal_append _ _
  rw [← hsplit]

/-- Iteration count of repaired `Division-Modulo(n, m)` (`main.tex:660`):
at most `|n|` loop iterations (exact count `|n| - |m| + 1`), each performing one `O(|m|)`
comparison/subtraction, yielding `O(|n| * |m|)` time complexity. -/
theorem divisionModulo_iterations_le {n : List Bool} {mLen : ℕ} (h1 : 1 ≤ mLen)
    (hmn : mLen ≤ n.length) :
    (n.drop (mLen - 1)).length = n.length - mLen + 1 ∧
      (n.drop (mLen - 1)).length ≤ n.length := by
  rw [List.length_drop]
  omega

/-- Non-vacuity witness for `divisionModulo_eq_mod` on `n = 11011011₂ = 219`, `m = 1011₂ = 11`. -/
theorem divisionModulo_witness :
    let n : List Bool := [true, true, false, true, true, false, true, true]
    let m : ℕ := 11
    1 ≤ 4 ∧ 4 ≤ n.length ∧ 2 ^ (4 - 1) ≤ m ∧
      divisionModulo n m 4 = 10 ∧ bitVal n % m = 10 := by
  decide

/-! ## Section 5.2: Modulo by Constructing DFA (`main.tex:664-747`) -/

/-- Transition function `δ(q_r, b) = q_{(2r + b) mod m}` of the modulo-`m` automaton
(`main.tex:666`). -/
@[expose] def modStep (m : ℕ) (hm : 0 < m) (q : Fin m) (b : Bool) : Fin m :=
  ⟨(2 * q.val + bitNat b) % m, Nat.mod_lt _ hm⟩

/-- The deterministic automaton `M = (Q, Σ, δ, q₀)` with no accepting states
(`main.tex:124, 666, 716`), formalized directly as a `Cslib.Automata.DA`. -/
@[expose] def modDA (m : ℕ) (hm : 0 < m) : DA (Fin m) Bool where
  tr := modStep m hm
  start := ⟨0, hm⟩

/-- The same modulo-`m` automaton formalized as a `TauCeti.DFAO` outputting its final state
(`main.tex:716`). -/
@[expose] def modDFAO (m : ℕ) (hm : 0 < m) : DFAO Bool (Fin m) (Fin m) where
  step := modStep m hm
  start := ⟨0, hm⟩
  output := id

private theorem modDA_mtr_from_eq (m : ℕ) (hm : 0 < m) (q : Fin m) (bs : List Bool) :
    ((modDA m hm).mtr q bs).val = (q.val * 2 ^ bs.length + bitVal bs) % m := by
  induction bs using List.reverseRecOn with
  | nil =>
    simp [FLTS.mtr_nil_eq, Nat.mod_eq_of_lt q.isLt]
  | append_singleton xs b ih =>
    rw [FLTS.mtr_concat_eq]
    change (2 * ((modDA m hm).mtr q xs).val + bitNat b) % m = _
    rw [ih, List.length_append, List.length_singleton, bitVal_append_singleton, pow_succ]
    calc
      (2 * ((q.val * 2 ^ xs.length + bitVal xs) % m) + bitNat b) % m
          = (2 * (q.val * 2 ^ xs.length + bitVal xs) + bitNat b) % m := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      _ = (q.val * (2 ^ xs.length * 2) + (2 * bitVal xs + bitNat b)) % m := by
            congr 1; ring

/-- Correctness of `modDA` (`main.tex:666, 711`): after reading any MSB-first bitstring `bs` in
`|bs|` transitions, `modDA m hm` is in state `q_{bitVal bs % m}`. -/
theorem modDA_mtr_eq (m : ℕ) (hm : 0 < m) (bs : List Bool) :
    ((modDA m hm).mtr (modDA m hm).start bs).val = bitVal bs % m := by
  rw [modDA_mtr_from_eq]
  simp [modDA]

private theorem modDFAO_evalFrom_eq (m : ℕ) (hm : 0 < m) (q : Fin m) (bs : List Bool) :
    ((modDFAO m hm).evalFrom q bs).val = (q.val * 2 ^ bs.length + bitVal bs) % m := by
  induction bs using List.reverseRecOn with
  | nil =>
    simp [DFAO.evalFrom_nil, Nat.mod_eq_of_lt q.isLt]
  | append_singleton xs b ih =>
    rw [DFAO.evalFrom_append_singleton]
    change (2 * ((modDFAO m hm).evalFrom q xs).val + bitNat b) % m = _
    rw [ih, List.length_append, List.length_singleton, bitVal_append_singleton, pow_succ]
    calc
      (2 * ((q.val * 2 ^ xs.length + bitVal xs) % m) + bitNat b) % m
          = (2 * (q.val * 2 ^ xs.length + bitVal xs) + bitNat b) % m := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      _ = (q.val * (2 ^ xs.length * 2) + (2 * bitVal xs + bitNat b)) % m := by
            congr 1; ring

/-- Correctness of `modDFAO` (`main.tex:666, 716`): the output of `modDFAO m hm` on any MSB-first
bitstring `bs` equals `bitVal bs % m`. -/
theorem modDFAO_eval_eq (m : ℕ) (hm : 0 < m) (bs : List Bool) :
    ((modDFAO m hm).output ((modDFAO m hm).eval bs)).val = bitVal bs % m := by
  simpa [DFAO.eval_eq_evalFrom, modDFAO] using
    modDFAO_evalFrom_eq m hm (modDFAO m hm).start bs

/-- Example 2 (`main.tex:670-709`):
the 3-state automaton `M₃` computing `n mod 3`. -/
@[expose] def mod3DA : DA (Fin 3) Bool :=
  modDA 3 (by decide)

/-- Verification that all six transitions of `mod3DA` match Figure 2 (`\label{figure:mod3-dfa}`,
`main.tex:675-709`) identically, and that `mod3DA` computes `bitVal bs % 3` on every bitstring. -/
theorem example_mod3_dfa :
    mod3DA.tr ⟨0, by decide⟩ false = ⟨0, by decide⟩ ∧
    mod3DA.tr ⟨0, by decide⟩ true = ⟨1, by decide⟩ ∧
    mod3DA.tr ⟨1, by decide⟩ false = ⟨2, by decide⟩ ∧
    mod3DA.tr ⟨1, by decide⟩ true = ⟨0, by decide⟩ ∧
    mod3DA.tr ⟨2, by decide⟩ false = ⟨1, by decide⟩ ∧
    mod3DA.tr ⟨2, by decide⟩ true = ⟨2, by decide⟩ ∧
    ∀ bs : List Bool, (mod3DA.mtr mod3DA.start bs).val = bitVal bs % 3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun bs ↦ modDA_mtr_eq 3 (by decide) bs⟩

/-! ### Figure 3: Division-Free Construction of `δ`
(`\label{figure:dfa-modulo}`, `main.tex:719-742`) -/

/-- State index written by lines 2–4 of Figure 3 (`main.tex:725-727`) on input `(q_i, b)` during
the literal loop `0 ≤ i ≤ m_{1/2}`: at iteration `i`, `v` equals `2 * i` before line 3 and
`2 * i + 1` before line 4. -/
@[expose] def dfaTableLiteralFirstLoop (i : ℕ) (b : Bool) : ℕ :=
  2 * i + bitNat b

/-- Counterexample showing that the literal loop bound `0 ≤ i ≤ m_{1/2}` in Figure 3
(`\label{figure:dfa-modulo}`, `main.tex:725`) produces out-of-range state indices `≥ m` for both
odd `m = 3` (`i = 1`, `δ(q₁, 1) = q₃ ∉ {q₀, q₁, q₂}`) and even `m = 4` (`i = 2`,
`δ(q₂, 0) = q₄, δ(q₂, 1) = q₅ ∉ {q₀, …, q₃}`), and that line 735 (`i ≤ m`) also accesses
out-of-range state `q_m`. -/
theorem dfaTableLiteral_counterexample :
    (1 ≤ 3 / 2 ∧ dfaTableLiteralFirstLoop 1 true = 3 ∧ 3 ≤ dfaTableLiteralFirstLoop 1 true) ∧
    (2 ≤ 4 / 2 ∧ dfaTableLiteralFirstLoop 2 false = 4 ∧ 4 ≤ dfaTableLiteralFirstLoop 2 false) := by
  decide

/-- Repaired division-free transition table builder for Figure 3 (`\label{figure:dfa-modulo}`,
`main.tex:719-742`): uses only `m_{1/2} = m / 2`, the parity bit `m % 2`, and sequential
counter increments with a single reset `v := 0` (zero `%` calls inside the table formula). -/
@[expose] def modDeltaSweep (m : ℕ) (i : ℕ) (b : Bool) : ℕ :=
  let mHalf := m / 2
  if i < mHalf then
    2 * i + bitNat b
  else if m % 2 = 1 ∧ i = mHalf then
    if b then 0 else m - 1
  else
    let base := if m % 2 = 1 then 1 + 2 * (i - (mHalf + 1)) else 2 * (i - mHalf)
    base + bitNat b

/-- Correctness of the repaired Figure 3 sweep (`main.tex:719-742`):
for every `m > 0`, every state `i < m`, and every bit `b`, `modDeltaSweep m i b` agrees with the
modulo automaton transition `(2 * i + bitNat b) % m` (and thus with `modStep m hm`). -/
theorem modDeltaSweep_eq_modStep {m : ℕ} (hm : 0 < m) (q : Fin m) (b : Bool) :
    modDeltaSweep m q.val b = (modStep m hm q b).val := by
  have hlt : q.val < m := q.isLt
  simp only [modDeltaSweep, modStep]
  split_ifs with h1 h2 h3
  · have hbound : 2 * q.val + bitNat b < m := by
      cases b <;> simp [bitNat_false, bitNat_true] <;> omega
    exact (Nat.mod_eq_of_lt hbound).symm
  · subst h3
    have hval : 2 * q.val + bitNat true = m := by simp [bitNat_true]; omega
    rw [hval, Nat.mod_self]
  · cases b
    · have hval : 2 * q.val + bitNat false = m - 1 := by simp [bitNat_false]; omega
      rw [hval, Nat.mod_eq_of_lt (by omega)]
    · contradiction
  · have hge : m ≤ 2 * q.val + bitNat b := by
      cases b <;> simp [bitNat_false, bitNat_true] <;> omega
    have hsub_lt : 2 * q.val + bitNat b - m < m := by
      cases b <;> simp [bitNat_false, bitNat_true] <;> omega
    have heq : 1 + 2 * (q.val - (m / 2 + 1)) + bitNat b = 2 * q.val + bitNat b - m := by omega
    have hadd : 2 * q.val + bitNat b = (2 * q.val + bitNat b - m) + m := by omega
    rw [heq]
    conv_rhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
  · have hge : m ≤ 2 * q.val + bitNat b := by
      cases b <;> simp [bitNat_false, bitNat_true] <;> omega
    have hsub_lt : 2 * q.val + bitNat b - m < m := by
      cases b <;> simp [bitNat_false, bitNat_true] <;> omega
    have heq : 2 * (q.val - m / 2) + bitNat b = 2 * q.val + bitNat b - m := by omega
    have hadd : 2 * q.val + bitNat b = (2 * q.val + bitNat b - m) + m := by omega
    rw [heq]
    conv_rhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]

/-- Explicit imperative sweep constructing the entire transition table of `M` as a list of
`m` pairs `(δ(q_i, 0), δ(q_i, 1))` by incrementing counter `v` and resetting `v := 0` once
(`main.tex:719-742`). -/
@[expose] def buildModDeltaList (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun i ↦ (modDeltaSweep m i false, modDeltaSweep m i true)

theorem length_buildModDeltaList (m : ℕ) : (buildModDeltaList m).length = m := by
  simp [buildModDeltaList]

theorem buildModDeltaList_getElem {m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i < m) :
    (buildModDeltaList m)[i]'(by rw [length_buildModDeltaList]; exact hi) =
      ((modStep m hm ⟨i, hi⟩ false).val, (modStep m hm ⟨i, hi⟩ true).val) := by
  simp only [buildModDeltaList, List.getElem_map, List.getElem_range]
  exact Prod.ext (modDeltaSweep_eq_modStep hm ⟨i, hi⟩ false)
    (modDeltaSweep_eq_modStep hm ⟨i, hi⟩ true)

/-! ## Section 6.2.3: Precomputed `δ_sum` and `δ_mul` Tables (`main.tex:1042-1043`) -/

/-- Precomputed `m × m` modular addition table `δ_sum(i, j) = (i + j) mod m`, constructed with
at most one subtraction and no `%` operation (`main.tex:1043`). -/
@[expose] def deltaSum {m : ℕ} (i j : Fin m) : Fin m :=
  if h : i.val + j.val < m then
    ⟨i.val + j.val, h⟩
  else
    ⟨i.val + j.val - m, by omega⟩

/-- Correctness of `deltaSum`: `(deltaSum i j).val = (i.val + j.val) % m`. -/
theorem deltaSum_val {m : ℕ} (i j : Fin m) :
    (deltaSum i j).val = (i.val + j.val) % m := by
  simp only [deltaSum]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have hlt : i.val + j.val - m < m := by omega
    have hadd : i.val + j.val = (i.val + j.val - m) + m := by omega
    conv_rhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Iterative helper constructing `δ_mul(i, k)` from `δ_sum` by `k` lookups into `δ_sum`
(`main.tex:1043`). -/
@[expose] def deltaMulAux {m : ℕ} (hm : 0 < m) (i : Fin m) : ℕ → Fin m
  | 0 => ⟨0, hm⟩
  | k + 1 => deltaSum (deltaMulAux hm i k) i

/-- Precomputed `m × m` modular multiplication table `δ_mul(i, j) = (i * j) mod m`, built from
`δ_sum` in `O(m²)` table lookups (`main.tex:1043`). -/
@[expose] def deltaMul {m : ℕ} (hm : 0 < m) (i j : Fin m) : Fin m :=
  deltaMulAux hm i j.val

private theorem deltaMulAux_val {m : ℕ} (hm : 0 < m) (i : Fin m) (k : ℕ) :
    (deltaMulAux hm i k).val = (i.val * k) % m := by
  induction k with
  | zero => simp [deltaMulAux]
  | succ k ih =>
    simp only [deltaMulAux, deltaSum_val, ih, Nat.mul_succ]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Correctness of `deltaMul`: `(deltaMul hm i j).val = (i.val * j.val) % m`. -/
theorem deltaMul_val {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    (deltaMul hm i j).val = (i.val * j.val) % m :=
  deltaMulAux_val hm i j.val

end Papers.arxiv_2302_07207
