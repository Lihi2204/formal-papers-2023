module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Bagherimehrab, Alan Aspuru-Guzik,
   "Efficient Quantum Algorithm for All Quantum Wavelet Transforms", arXiv:2309.09350,
   https://arxiv.org/abs/2309.09350, DOI: https://doi.org/10.1088/2058-9565/ad3d7f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09350.Amplification
public import Papers.arxiv_2309_09350.Reflect
public import Papers.arxiv_2309_09350.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `SELECT` Oracle Circuit (`arXiv:2309.09350`, Section 4.1 Lemma 2)

This module formalizes Section 4.1 Lemma 2 of Bagherimehrab and Aspuru-Guzik,
*Efficient Quantum Algorithm for All Quantum Wavelet Transforms* (`arXiv:2309.09350`):

For `1 ≤ m ≤ n`, the LCU `SELECT` unitary `∑_{ℓ=0}^{2^m-1} U_ℓ ⊗ |ℓ⟩⟨ℓ|` on `n + m` qubits is
implemented over `CliffordToffoliGates = {H, NOT, CNOT, Toffoli}` using `O(n)` gates (`≤ 125 n`),
exact `2` Hadamard gates, `1` clean ancilla qubit, and `0` external borrowed qubits (hence also
matching Lemma 2's statement with `1` borrowed qubit by leaving that wire untouched).

## Construction

1. Compute the parity equality bit `par := (j_0 == ℓ_0)` onto the clean ancilla `n + m` via two
   CNOTs and one NOT (`3` gates).
2. Perform conditional modular subtraction (`par = 1`) / addition (`par = 0`) on the `n`-qubit
   system register via `ctrlNotLayerCodes par sys ++ addMToNCodes anc sys par ++ ctrlNotLayerCodes
   par sys`, borrowing `par` cleanly inside `addMToNCodes`.
3. Uncompute `par` back to `0` using `CNOT(0 → par)` and `NOT(par)`, exploiting that the result
   is even when `par = 1` and odd when `par = 0`.
4. Cyclically right-shift the `n` system qubits via `n - 1` adjacent 3-CNOT SWAPs (`shuffleCodes`),
   mapping `|j⟩|ℓ⟩` to `|P_ℓ(j)⟩|ℓ⟩`.
5. Apply a `|0⟩`-controlled `Z` gate from `anc_0` (wire `n`) to `sys_{n-1}` (wire `n - 1`) using
   `X(n) · H(n-1) · CNOT(n → n-1) · H(n-1) · X(n)` (exact `2` Hadamards), yielding the exact
   phase `(-1)^{(ℓ + 1) · (i ≥ 2^{n-1})}` of `U_ℓ`.

## Main definitions

* `swapWireCodes`, `shuffleCodes`: adjacent SWAP and cyclic right-shift circuits.
* `selectBodyCodes`, `selectPhaseCodes`, `selectCodes`: explicit `GateCode` `SELECT` circuit.

## Main results

* `eval_zeroCtrlZCode_ket`: exact phase action of `X(c) H(t) CNOT(c → t) H(t) X(c)`.
* `selectCodes_implements`: full correctness and exact `2`-Hadamard / `≤ 125 n` gate bound for
  any `b` untouched borrowed qubits.
* `lemma_select_no_borr`: `0`-borrowed-qubit `SELECT` implementation (`1` ancilla).
* `lemma_select`: Lemma 2 matching `1` ancilla and `1` borrowed qubit.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### Wire SWAP and cyclic bit-shift circuits -/

/-- Three-CNOT SWAP between wires `a` and `b`. -/
def swapWireCodes (a b : ℕ) : List GateCode :=
  [(false, b, [a]), (false, a, [b]), (false, b, [a])]

private theorem swapWireCodes_isClassical {N a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    IsClassical N (swapWireCodes a b) := by
  intro g hg
  simp only [swapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp, by simp [Ne.symm hab], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption⟩
  · exact ⟨rfl, by simp, by simp [hab], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption⟩
  · exact ⟨rfl, by simp, by simp [Ne.symm hab], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption⟩

private theorem classicalRun_swapWireCodes {N a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (x : Fin N → Bool) (p : Fin N) :
    classicalRun (swapWireCodes a b) x p =
      if p.val = a then x ⟨b, hb⟩ else if p.val = b then x ⟨a, ha⟩ else x p := by
  have hab_fin : (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Fin.val h)
  have hba_fin : (⟨b, hb⟩ : Fin N) ≠ ⟨a, ha⟩ := Ne.symm hab_fin
  simp only [swapWireCodes, classicalRun, List.foldl_cons, List.foldl_nil, classicalStep,
    target, controls, ha, hb, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true,
    readBit_of_lt]
  by_cases hpa : p = ⟨a, ha⟩
  · subst hpa
    simp only [↓reduceIte, Function.update_of_ne hab_fin, Function.update_self,
      Function.update_of_ne hba_fin]
    cases x ⟨a, ha⟩ <;> cases x ⟨b, hb⟩ <;> rfl
  · by_cases hpb : p = ⟨b, hb⟩
    · subst hpb
      have hba : b ≠ a := Ne.symm hab
      simp only [hba, ↓reduceIte, Function.update_self, Function.update_of_ne hab_fin,
        Function.update_of_ne hba_fin]
      cases x ⟨a, ha⟩ <;> cases x ⟨b, hb⟩ <;> rfl
    · have hpa' : p.val ≠ a := fun h => hpa (Fin.ext h)
      have hpb' : p.val ≠ b := fun h => hpb (Fin.ext h)
      simp [hpa, hpb, hpa', hpb']

/-- Auxiliary right-shift moving wire `i` up to wire `i + k` and shifting `i+1..i+k` down by 1. -/
def shuffleCodesAux : ℕ → ℕ → List GateCode
  | _, 0 => []
  | i, k + 1 => swapWireCodes i (i + 1) ++ shuffleCodesAux (i + 1) k

private theorem shuffleCodesAux_length (i k : ℕ) : (shuffleCodesAux i k).length = 3 * k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [shuffleCodesAux, List.length_append, swapWireCodes, List.length_cons,
      List.length_nil, ih (i + 1)]
    omega

private theorem shuffleCodesAux_isClassical {N i k : ℕ} (hik : i + k < N) :
    IsClassical N (shuffleCodesAux i k) := by
  induction k generalizing i with
  | zero => exact fun _ h => nomatch h
  | succ k ih =>
    simp only [shuffleCodesAux, IsClassical.append]
    exact ⟨swapWireCodes_isClassical (by omega) (by omega) (by omega), ih (by omega)⟩

private theorem classicalRun_shuffleCodesAux {N i k : ℕ} (hik : i + k < N) (x : Fin N → Bool)
    (p : Fin N) :
    classicalRun (shuffleCodesAux i k) x p =
      if hp : i ≤ p.val ∧ p.val < i + k then x ⟨p.val + 1, by omega⟩
      else if p.val = i + k then x ⟨i, by omega⟩
      else x p := by
  induction k generalizing i x with
  | zero =>
    simp only [shuffleCodesAux, classicalRun_nil, add_zero]
    split_ifs with h1 h2
    · omega
    · congr 1; exact Fin.ext h2
    · rfl
  | succ k ih =>
    rw [shuffleCodesAux, classicalRun_append, ih (by omega)]
    have hsw := classicalRun_swapWireCodes (N := N) (a := i) (b := i + 1) (by omega) (by omega)
      (by omega) x
    split_ifs with h1 h2 h3 h4 h5
    · rw [hsw]
      have hne1 : p.val + 1 ≠ i := by omega
      have hne2 : p.val ≠ i := by omega
      simp [hne1, hne2]
    · omega
    · omega
    · omega
    · rw [hsw]
      simp
    · omega
    · rw [hsw]
      have hpi : p.val = i := by omega
      simp only [hpi, ↓reduceIte]
    · omega
    · rw [hsw]
      have hne1 : p.val ≠ i := by omega
      have hne2 : p.val ≠ i + 1 := by omega
      simp [hne1, hne2]

/-- Cyclic right-shift on the `n`-qubit system register `[0, 1, ..., n - 1]`:
moves bit `0` to MSB `n - 1` and shifts bits `1 .. n - 1` down to `0 .. n - 2`. -/
def shuffleCodes (n : ℕ) : List GateCode :=
  shuffleCodesAux 0 (n - 1)

private theorem shuffleCodes_length (n : ℕ) : (shuffleCodes n).length = 3 * (n - 1) :=
  shuffleCodesAux_length 0 (n - 1)

private theorem shuffleCodes_isClassical {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    IsClassical N (shuffleCodes n) :=
  shuffleCodesAux_isClassical (by omega)

private theorem classicalRun_shuffleCodes {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    (x : Fin N → Bool) (p : Fin N) :
    classicalRun (shuffleCodes n) x p =
      if hp : p.val < n - 1 then x ⟨p.val + 1, by omega⟩
      else if p.val = n - 1 then x ⟨0, by omega⟩
      else x p := by
  have h := classicalRun_shuffleCodesAux (N := N) (i := 0) (k := n - 1) (by omega) x p
  simpa [shuffleCodes] using h

private theorem regVal_shuffleCodes {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (x : Fin N → Bool) :
    regVal (List.range n) (classicalRun (shuffleCodes n) x) =
      regVal (List.range n) x / 2 +
        if regVal (List.range n) x % 2 = 1 then 2 ^ (n - 1) else 0 := by
  have hlt_x : regVal (List.range n) x < 2 ^ n := by simpa using regVal_lt (List.range n) x
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ', two_mul]
  have hrhs_lt : regVal (List.range n) x / 2 +
      (if regVal (List.range n) x % 2 = 1 then 2 ^ (n - 1) else 0) < 2 ^ (List.range n).length := by
    rw [List.length_range]
    split_ifs <;> omega
  refine regVal_eq_of_testBit hrhs_lt fun i hi => ?_
  rw [List.length_range] at hi
  have hget : (List.range n).getD i 0 = i := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hget, readBit_of_lt _ (by omega), classicalRun_shuffleCodes hn hnN]
  have htb_x : ∀ k (hk : k < n),
      x ⟨k, by omega⟩ = (regVal (List.range n) x).testBit k := fun k hk => by
    have h1 := regVal_testBit (List.range n) x k (by simp [hk])
    have hgetk : (List.range n).getD k 0 = k := by simp [List.getD_eq_getElem?_getD, hk]
    rw [hgetk, readBit_of_lt _ (by omega)] at h1
    exact h1.symm
  by_cases hi1 : i < n - 1
  · simp only [hi1, ↓reduceDIte]
    rw [htb_x (i + 1) (by omega), Nat.testBit_succ]
    split_ifs with hodd
    · have hdiv : (regVal (List.range n) x / 2 + 2 ^ (n - 1)) / 2 ^ i =
          (regVal (List.range n) x / 2) / 2 ^ i + 2 ^ (n - 1 - i) := by
        have hpowi : 2 ^ (n - 1) = 2 ^ i * 2 ^ (n - 1 - i) := by
          rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
        rw [hpowi, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        hdiv, Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
      have heven : 2 ∣ 2 ^ (n - 1 - i) := dvd_pow_self 2 (by omega)
      obtain ⟨q, hq⟩ := heven
      rw [hq, Nat.add_mul_mod_self_left]
    · simp
  · have hieq : i = n - 1 := by omega
    subst hieq
    have hnot : ¬ (n - 1 < n - 1) := by omega
    simp only [hnot, ↓reduceDIte, ↓reduceIte]
    rw [htb_x 0 (by omega), Nat.testBit_zero]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hdiv_lt : regVal (List.range n) x / 2 < 2 ^ (n - 1) := by omega
    split_ifs with hodd
    · rw [Nat.add_div_right _ (Nat.two_pow_pos (n - 1)), Nat.div_eq_of_lt hdiv_lt]
      simp [hodd]
    · rw [add_zero, Nat.div_eq_of_lt hdiv_lt]
      simp [hodd]

/-! ### `|0⟩`-controlled `Z` phase gate (`exact 2 Hadamards`) -/

/-- Action of `H(t) · CNOT(c → t) · H(t)` (controlled-`Z`) on any basis state `|x⟩`:
applies phase `-1` iff both `x c` and `x t` are `true`. -/
theorem eval_czCode_ket {N c t : ℕ} (hc : c < N) (ht : t < N) (hct : c ≠ t) (x : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N [(true, t, []), (false, t, [c]), (true, t, [])]) (ket x) =
      (if x ⟨c, hc⟩ && x ⟨t, ht⟩ then (-1 : ℂ) else 1) • ket x := by
  have hct_fin : (⟨c, hc⟩ : Fin N) ≠ ⟨t, ht⟩ := fun h => hct (congrArg Fin.val h)
  have hcls_cx : IsClassical N [(false, t, [c])] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp [Ne.symm hct], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption⟩
  have hcx : ∀ b : Bool,
      Circuit.eval (Circuit.ofCodes N [(false, t, [c])]) (ket (Function.update x ⟨t, ht⟩ b)) =
        ket (Function.update x ⟨t, ht⟩ (b ^^ x ⟨c, hc⟩)) := fun b => by
    rw [Circuit.eval_ofCodes_ket hcls_cx]
    congr 1
    simp only [classicalRun, List.foldl_cons, List.foldl_nil, classicalStep, target, controls, ht,
      ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ hc,
      Function.update_of_ne hct_fin, Function.update_self, Function.update_idem]
  have hsplit : Circuit.ofCodes N [(true, t, []), (false, t, [c]), (true, t, [])] =
      Circuit.ofCodes N [(true, t, [])] ++ Circuit.ofCodes N [(false, t, [c])] ++
        Circuit.ofCodes N [(true, t, [])] := by
    change Circuit.ofCodes N ([(true, t, [])] ++ [(false, t, [c])] ++ [(true, t, [])]) = _
    simp only [Circuit.ofCodes, List.filterMap_append]
  rw [hsplit, Circuit.eval_append, Circuit.eval_append, eval_hadamardCode_ket ht x,
    map_add, map_smul, map_smul, hcx false, hcx true, map_add, map_smul, map_smul,
    eval_hadamardCode_ket ht, eval_hadamardCode_ket ht]
  simp only [Function.update_self, Function.update_idem]
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases hxc : x ⟨c, hc⟩ <;> cases hxt : x ⟨t, ht⟩
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul, Bool.xor_false,
      smul_add, smul_smul, mul_neg, hs2]
    have hupd : Function.update x ⟨t, ht⟩ false = x := by
      funext j; by_cases hj : j = ⟨t, ht⟩ <;> simp [hj, hxt]
    rw [hupd]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul, Bool.xor_false,
      smul_add, smul_smul, mul_neg, neg_mul, neg_neg, hs2]
    have hupd : Function.update x ⟨t, ht⟩ true = x := by
      funext j; by_cases hj : j = ⟨t, ht⟩ <;> simp [hj, hxt]
    rw [hupd]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_smul, Bool.false_xor,
      Bool.true_xor, Bool.not_true, smul_add, smul_smul, mul_neg, hs2]
    have hupd : Function.update x ⟨t, ht⟩ false = x := by
      funext j; by_cases hj : j = ⟨t, ht⟩ <;> simp [hj, hxt]
    rw [hupd]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [Bool.true_and, ↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.false_eq_true, smul_add, smul_smul, mul_neg, neg_mul, hs2]
    have hupd : Function.update x ⟨t, ht⟩ true = x := by
      funext j; by_cases hj : j = ⟨t, ht⟩ <;> simp [hj, hxt]
    rw [hupd]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Action of `X(c) · H(t) · CNOT(c → t) · H(t) · X(c)` (`|0⟩`-controlled `Z`) on `|x⟩`:
applies phase `-1` iff `x c = false` and `x t = true`. -/
theorem eval_zeroCtrlZCode_ket {N c t : ℕ} (hc : c < N) (ht : t < N) (hct : c ≠ t)
    (x : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N
      [(false, c, []), (true, t, []), (false, t, [c]), (true, t, []), (false, c, [])]) (ket x) =
      (if !x ⟨c, hc⟩ && x ⟨t, ht⟩ then (-1 : ℂ) else 1) • ket x := by
  have htc_fin : (⟨t, ht⟩ : Fin N) ≠ ⟨c, hc⟩ := fun h => hct (congrArg Fin.val h).symm
  have hcls_x : IsClassical N [(false, c, [])] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp, fun q hq => by
      simp only [List.mem_singleton] at hq; rw [hq]; exact hc⟩
  have hx_eval : ∀ y : Fin N → Bool,
      Circuit.eval (Circuit.ofCodes N [(false, c, [])]) (ket y) =
        ket (Function.update y ⟨c, hc⟩ (!y ⟨c, hc⟩)) := fun y => by
    rw [Circuit.eval_ofCodes_ket hcls_x]
    simp [classicalStep, hc]
  have hsplit : Circuit.ofCodes N
      [(false, c, []), (true, t, []), (false, t, [c]), (true, t, []), (false, c, [])] =
      Circuit.ofCodes N [(false, c, [])] ++
        Circuit.ofCodes N [(true, t, []), (false, t, [c]), (true, t, [])] ++
        Circuit.ofCodes N [(false, c, [])] := by
    change Circuit.ofCodes N ([(false, c, [])] ++
      [(true, t, []), (false, t, [c]), (true, t, [])] ++ [(false, c, [])]) = _
    simp only [Circuit.ofCodes, List.filterMap_append]
  rw [hsplit, Circuit.eval_append, Circuit.eval_append, hx_eval x, eval_czCode_ket hc ht hct,
    map_smul, hx_eval]
  simp only [Function.update_self, Function.update_of_ne htc_fin, Function.update_idem,
    Bool.not_not]
  have hupd : Function.update x ⟨c, hc⟩ (x ⟨c, hc⟩) = x := by
    funext j; by_cases hj : j = ⟨c, hc⟩ <;> simp [hj]
  rw [hupd]

/-! ### Explicit `SELECT` circuit and Lemma 2 -/

/-- Classical permutation part of `SELECT` on `n + m` system+index qubits plus `1` clean ancilla
`par = n + m`: computes `|j⟩|ℓ⟩|0⟩ ↦ |P_ℓ(j)⟩|ℓ⟩|0⟩`. -/
def selectBodyCodes (n m : ℕ) : List GateCode :=
  let sys := List.range n
  let anc := (List.range m).map (· + n)
  let par := n + m
  [(false, par, [0]), (false, par, [n]), (false, par, [])] ++
    ctrlNotLayerCodes par sys ++
    addMToNCodes anc sys par ++
    ctrlNotLayerCodes par sys ++
    [(false, par, [0]), (false, par, [])] ++
    shuffleCodes n

/-- Phase part of `SELECT`: `|0⟩`-controlled `Z` from `anc_0` (wire `n`) to `sys_{n-1}`
(wire `n - 1`), using exact `2` Hadamard gates. -/
def selectPhaseCodes (n : ℕ) : List GateCode :=
  [(false, n, []), (true, n - 1, []), (false, n - 1, [n]), (true, n - 1, []), (false, n, [])]

/-- Full `SELECT` circuit (`arXiv:2309.09350`, Section 4.1 Lemma 2) on `n + m` data qubits,
`1` clean ancilla (`n + m`), and arbitrary untouched borrowed qubits. -/
def selectCodes (n m : ℕ) : List GateCode :=
  selectBodyCodes n m ++ selectPhaseCodes n

private theorem permMatrixEll_eq_ite (n l : ℕ) (hn : 1 ≤ n) (i j : Fin (2 ^ n)) :
    permMatrixEll n l i j = if i = permEllEquiv n l hn j then 1 else 0 := by
  have h := congrFun (permMatrixEll_mulVec_single n l hn j) i
  rw [mulVec, dotProduct, Finset.sum_eq_single j] at h
  · simpa [Pi.single_apply] using h
  · intro k _ hk; simp [hk]
  · simp

private theorem permEllEquiv_val_eq {n l j : ℕ} (hn : 1 ≤ n) (hj : j < 2 ^ n) (hl : l < 2 ^ n) :
    (permEllEquiv n l hn ⟨j, hj⟩).val =
      if j % 2 = l % 2 then
        ((j + 2 ^ n - l) % 2 ^ n) / 2
      else
        ((j + l) % 2 ^ n) / 2 + 2 ^ (n - 1) := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h2n_ev : (2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
  split_ifs with hpar
  · let t : Fin (2 ^ n) := ⟨((j + 2 ^ n - l) % 2 ^ n) / 2, by
      have := Nat.mod_lt (j + 2 ^ n - l) hN; omega⟩
    have hlt_half : t.val < 2 ^ (n - 1) := by
      dsimp [t]; have := Nat.mod_lt (j + 2 ^ n - l) hN; omega
    have h1 : permMatrixEll n l t ⟨j, hj⟩ = 1 := by
      rw [permMatrixEll_apply_lt n l t ⟨j, hj⟩ hlt_half]
      have hev : ((j + 2 ^ n - l) % 2 ^ n) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
      have h2t : 2 * t.val = (j + 2 ^ n - l) % 2 ^ n := by dsimp [t]; omega
      have heq : j = (2 * t.val + l) % 2 ^ n := by
        rw [h2t, Nat.mod_add_mod, show j + 2 ^ n - l + l = j + 2 ^ n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      simp [heq]
    rw [permMatrixEll_eq_ite n l hn] at h1
    by_cases hteq : t = permEllEquiv n l hn ⟨j, hj⟩
    · exact congrArg Fin.val hteq.symm
    · simp [hteq] at h1
  · let t : Fin (2 ^ n) := ⟨((j + l) % 2 ^ n) / 2 + 2 ^ (n - 1), by
      have := Nat.mod_lt (j + l) hN; omega⟩
    have hge_half : 2 ^ (n - 1) ≤ t.val := by dsimp [t]; omega
    have h1 : permMatrixEll n l t ⟨j, hj⟩ = 1 := by
      rw [permMatrixEll_apply_ge n l t ⟨j, hj⟩ hge_half]
      have hodd : ((j + l) % 2 ^ n) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
      have h2t : 2 * (t.val - 2 ^ (n - 1)) + 1 = (j + l) % 2 ^ n := by
        dsimp [t]; rw [Nat.add_sub_cancel]; omega
      rw [h2t, Nat.mod_mod]
      simp
    rw [permMatrixEll_eq_ite n l hn] at h1
    by_cases hteq : t = permEllEquiv n l hn ⟨j, hj⟩
    · exact congrArg Fin.val hteq.symm
    · simp [hteq] at h1

/-- Full correctness and exact resource bounds for `selectCodes n m` with `1` clean ancilla and
any `b : ℕ` untouched borrowed qubits (`≤ 125 n` gates in `CliffordToffoliGates`, exact `2`
Hadamards). -/
theorem selectCodes_implements {n m b : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let N := (n + m) + 1 + b
    let hn : 1 ≤ n := by omega
    Circuit.IsOver CliffordToffoliGates (Circuit.ofCodes N (selectCodes n m)) ∧
    countGate Gate.hadamard (Circuit.ofCodes N (selectCodes n m)) = 2 ∧
    (Circuit.ofCodes N (selectCodes n m)).length ≤ 125 * n ∧
    ImplementsWithAncillaBorrowed (n + m) 1 b (selectGate m hn)
      (Circuit.ofCodes N (selectCodes n m)) := by
  intro N hn
  let sys := List.range n
  let anc := (List.range m).map (· + n)
  let par := n + m
  have hpar_lt : par < N := by dsimp [par, N]; omega
  have h0_lt : 0 < N := by dsimp [N]; omega
  have hn_lt : n < N := by dsimp [N]; omega
  have hnm1_lt : n - 1 < N := by dsimp [N]; omega
  have hnd : (par :: (anc ++ sys)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, List.nodup_range.map (fun _ _ h => by omega), List.nodup_range, ?_⟩
    · simp only [par, anc, sys, List.mem_append, List.mem_map, List.mem_range, not_or]
      exact ⟨fun ⟨k, hk, h⟩ => by omega, fun h => by omega⟩
    · intro x hx y hy hxy
      simp only [anc, sys, List.mem_map, List.mem_range] at hx hy
      obtain ⟨k, _, rfl⟩ := hx; omega
  have hlt : ∀ q ∈ par :: (anc ++ sys), q < N := by
    intro q hq
    simp only [par, anc, sys, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨k, hk, rfl⟩ | h <;> dsimp [N] <;> omega
  have hnd_sys : sys.Nodup := List.nodup_range
  have hlt_sys : ∀ q ∈ sys, q < N := fun q hq => hlt q (by simp [hq])
  have hpar_nsys : par ∉ sys := by simp [par, sys]
  have hcls_par1 : IsClassical N [(false, par, [0]), (false, par, [n]), (false, par, [])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨rfl, by simp, by simp [par]; omega, fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> assumption⟩
    · exact ⟨rfl, by simp, by simp [par]; omega, fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> assumption⟩
    · exact ⟨rfl, by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact hpar_lt⟩
  have hcls_par2 : IsClassical N [(false, par, [0]), (false, par, [])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨rfl, by simp, by simp [par]; omega, fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> assumption⟩
    · exact ⟨rfl, by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact hpar_lt⟩
  have hcls_cnl : IsClassical N (ctrlNotLayerCodes par sys) :=
    ctrlNotLayerCodes_isClassical hpar_lt hpar_nsys hlt_sys
  have hcls_add : IsClassical N (addMToNCodes anc sys par) :=
    addMToNCodes_isClassical (by simp [anc]; omega) (by simp [anc, sys]; omega) hnd hlt
  have hcls_shuf : IsClassical N (shuffleCodes n) :=
    shuffleCodes_isClassical hn (by dsimp [N]; omega)
  have hcls_body : IsClassical N (selectBodyCodes n m) := by
    simp only [selectBodyCodes, IsClassical.append]
    exact ⟨⟨⟨⟨⟨hcls_par1, hcls_cnl⟩, hcls_add⟩, hcls_cnl⟩, hcls_par2⟩, hcls_shuf⟩
  have hwf_phase : ∀ g ∈ selectPhaseCodes n, WellFormed N g := by
    intro g hg
    simp only [selectPhaseCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact hn_lt⟩
    · exact ⟨hnm1_lt, rfl⟩
    · exact ⟨by simp, by simp; omega, fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> assumption⟩
    · exact ⟨hnm1_lt, rfl⟩
    · exact ⟨by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact hn_lt⟩
  have hwf_full : ∀ g ∈ selectCodes n m, WellFormed N g := by
    intro g hg
    simp only [selectCodes, List.mem_append] at hg
    rcases hg with h | h
    · exact (hcls_body g h).2
    · exact hwf_phase g h
  have hcount_H : countGate Gate.hadamard (Circuit.ofCodes N (selectCodes n m)) = 2 := by
    rw [countGate_ofCodes_hadamard hwf_full]
    simp only [selectCodes, List.countP_append]
    have h0 : (selectBodyCodes n m).countP (fun g => g.1) = 0 := by
      rw [List.countP_eq_zero]; intro g hg; simp [(hcls_body g hg).1]
    rw [h0, zero_add]
    rfl
  have hlen : (Circuit.ofCodes N (selectCodes n m)).length ≤ 125 * n := by
    rw [length_ofCodes_of_wf hwf_full]
    simp only [selectCodes, selectBodyCodes, selectPhaseCodes, List.length_append,
      List.length_cons, List.length_nil, ctrlNotLayerCodes_length, shuffleCodes_length]
    have hadd_len : (addMToNCodes anc sys par).length ≤ 110 * n := by
      simpa [sys] using addMToNCodes_length anc sys par (by simp [anc]; omega)
        (by simp [anc, sys]; omega)
    have hsys_len : sys.length = n := List.length_range
    dsimp only [sys, anc, par] at hadd_len hsys_len ⊢
    omega
  refine ⟨isOver_ofCodes_cliffordToffoli _, hcount_H, hlen, ?_⟩
  rw [implementsWithAncillaBorrowed_iff]
  intro x g
  set st := combineRegs x (fun _ : Fin 1 => false) g
  have hsplit : Circuit.ofCodes N (selectCodes n m) =
      Circuit.ofCodes N (selectBodyCodes n m) ++ Circuit.ofCodes N (selectPhaseCodes n) := by
    simp [selectCodes, Circuit.ofCodes]
  rw [hsplit, Circuit.eval_append, Circuit.eval_ofCodes_ket hcls_body]
  -- Analyze the classical state `st_body := classicalRun (selectBodyCodes n m) st`.
  let j_bits := sysBits x
  let l_bits := ancBits x
  let j := bitsToNat j_bits
  let l := bitsToNat l_bits
  have hj_lt : j < 2 ^ n := bitsToNat_lt j_bits
  have hl_lt_2m : l < 2 ^ m := bitsToNat_lt l_bits
  have hl_lt : l < 2 ^ n := lt_of_lt_of_le hl_lt_2m (Nat.pow_le_pow_right (by norm_num) hmn)
  have hpar_bit0 : st ⟨par, hpar_lt⟩ = false := by
    dsimp only [st]
    have := combineRegs_anc x (fun _ : Fin 1 => false) g ⟨0, by omega⟩
    simpa [par] using this
  have hsys_st : ∀ i (hi : i < n), st ⟨i, by omega⟩ = j_bits ⟨i, hi⟩ := fun i hi => by
    dsimp only [st]
    rw [combineRegs_sys x _ g ⟨i, by omega⟩]
    exact (sysBits_apply x ⟨i, hi⟩).symm
  have hanc_st : ∀ i (hi : i < m), st ⟨n + i, by omega⟩ = l_bits ⟨i, hi⟩ := fun i hi => by
    dsimp only [st]
    rw [combineRegs_sys x _ g ⟨n + i, by omega⟩]
    exact (ancBits_apply x ⟨i, hi⟩).symm
  have hreg_sys0 : regVal sys st = j := by
    refine regVal_eq_of_testBit (by simp [sys, hj_lt]) fun i hi => ?_
    simp only [sys, List.length_range] at hi
    have hget : sys.getD i 0 = i := by simp [sys, List.getD_eq_getElem?_getD, hi]
    rw [hget, readBit_of_lt _ (by omega), hsys_st i hi]
    exact (testBit_bitsToNat j_bits ⟨i, hi⟩).symm
  have hreg_anc0 : regVal anc st = l := by
    refine regVal_eq_of_testBit (by simp [anc, hl_lt_2m]) fun i hi => ?_
    simp only [anc, List.length_map, List.length_range] at hi
    have hget : anc.getD i 0 = n + i := by simp [anc, List.getD_eq_getElem?_getD, hi]; omega
    rw [hget, readBit_of_lt _ (by omega), hanc_st i hi]
    exact (testBit_bitsToNat l_bits ⟨i, hi⟩).symm
  let eqPar : Bool := !(j_bits ⟨0, hn⟩ ^^ l_bits ⟨0, hm⟩)
  have heqPar_iff : eqPar = true ↔ j % 2 = l % 2 := by
    have hj2 : j % 2 = if j_bits ⟨0, hn⟩ then 1 else 0 := bitsToNat_mod_two hn j_bits
    have hl2 : l % 2 = if l_bits ⟨0, hm⟩ then 1 else 0 := bitsToNat_mod_two hm l_bits
    dsimp only [eqPar]
    cases hjb : j_bits ⟨0, hn⟩ <;> cases hlb : l_bits ⟨0, hm⟩ <;> simp [hj2, hl2, hjb, hlb]
  -- Step 1: parity setup sets `par := eqPar` and leaves all other wires unchanged.
  set st₁ := classicalRun [(false, par, [0]), (false, par, [n]), (false, par, [])] st
  have hst1 : ∀ p : Fin N, st₁ p = if p.val = par then eqPar else st p := by
    intro p
    have hpar_lt' : par < n + m + 1 + b := hpar_lt
    have h0_lt' : 0 < n + m + 1 + b := h0_lt
    have hn_lt' : n < n + m + 1 + b := hn_lt
    simp only [st₁, classicalRun, List.foldl_cons, List.foldl_nil, classicalStep, target, controls,
      hpar_lt', ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ h0_lt',
      readBit_of_lt _ hn_lt']
    have h0_ne : (⟨0, h0_lt⟩ : Fin N) ≠ ⟨par, hpar_lt⟩ := fun h => by
      have := congrArg Fin.val h; dsimp [par] at this; omega
    have hn_ne : (⟨n, hn_lt⟩ : Fin N) ≠ ⟨par, hpar_lt⟩ := fun h => by
      have := congrArg Fin.val h; dsimp [par] at this; omega
    by_cases hp : p = ⟨par, hpar_lt⟩
    · subst hp
      simp only [↓reduceIte, Function.update_self, Function.update_of_ne hn_ne, hpar_bit0,
        Bool.false_xor]
      have h0s : st ⟨0, h0_lt⟩ = j_bits ⟨0, hn⟩ := hsys_st 0 hn
      have hns : st ⟨n, hn_lt⟩ = l_bits ⟨0, hm⟩ := by simpa using hanc_st 0 hm
      rw [h0s, hns]
      dsimp only [eqPar]
      cases j_bits ⟨0, hn⟩ <;> cases l_bits ⟨0, hm⟩ <;> rfl
    · have hp' : p.val ≠ par := fun h => hp (Fin.ext h)
      simp [hp, hp']
  have h1_par : readBit st₁ par = eqPar := by
    rw [readBit_of_lt _ hpar_lt, hst1 ⟨par, hpar_lt⟩]; simp
  have h1_sys : regVal sys st₁ = j := by
    rw [← hreg_sys0]
    refine regVal_congr fun q hq => ?_
    have hqN : q < N := hlt_sys q hq
    have hqne : q ≠ par := fun h => hpar_nsys (h ▸ hq)
    rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, hst1 ⟨q, hqN⟩]; simp [hqne]
  have h1_anc : regVal anc st₁ = l := by
    rw [← hreg_anc0]
    refine regVal_congr fun q hq => ?_
    have hqN : q < N := hlt q (by simp [hq])
    have hqne : q ≠ par := fun h => (List.nodup_cons.mp hnd).1 (by simp [h ▸ hq])
    rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, hst1 ⟨q, hqN⟩]; simp [hqne]
  -- Step 2: conditional NOT + add + conditional NOT on `sys`.
  set st₂ := classicalRun (ctrlNotLayerCodes par sys) st₁
  set st₃ := classicalRun (addMToNCodes anc sys par) st₂
  set st₄ := classicalRun (ctrlNotLayerCodes par sys) st₃
  have h2_bit : ∀ p : Fin N, st₂ p = if p.val ∈ sys then (st₁ p ^^ eqPar) else st₁ p :=
    fun p => by simpa [h1_par] using classicalRun_ctrlNotLayerCodes hpar_nsys hnd_sys hlt_sys st₁ p
  have h2_sys : regVal sys st₂ = if eqPar then 2 ^ n - 1 - j else j := by
    cases hep : eqPar
    · simp only [Bool.false_eq_true, ↓reduceIte, ← h1_sys]
      refine regVal_congr fun q hq => ?_
      have hqN := hlt_sys q hq
      rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h2_bit ⟨q, hqN⟩, hep]; simp
    · simp only [↓reduceIte]
      have hflip : ∀ p : Fin N, st₂ p = if p.val ∈ sys then !st₁ p else st₁ p := fun p => by
        rw [h2_bit p, hep]; split_ifs <;> simp
      have hnl : st₂ = classicalRun (notLayerCodes sys) st₁ := funext fun p => by
        rw [hflip p, classicalRun_notLayerCodes hnd_sys hlt_sys]
      rw [hnl, regVal_notLayer hnd_sys hlt_sys, List.length_range, h1_sys]
  have h2_anc : regVal anc st₂ = l := by
    rw [← h1_anc]
    refine regVal_congr fun q hq => ?_
    have hqN : q < N := hlt q (by simp [hq])
    have hqns : q ∉ sys := fun hs =>
      (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 q hq q hs rfl
    rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h2_bit ⟨q, hqN⟩]; simp [hqns]
  have h2_par : readBit st₂ par = eqPar := by
    rw [readBit_of_lt _ hpar_lt, h2_bit ⟨par, hpar_lt⟩]
    simp [hpar_nsys, ← readBit_of_lt st₁ hpar_lt, h1_par]
  obtain ⟨h3_sys, h3_out⟩ := classicalRun_addMToNCodes (by simp [anc]; omega)
    (by simp [anc, sys]; omega) hnd hlt st₂
  have h3_par : readBit st₃ par = eqPar := (h3_out par hpar_nsys).trans h2_par
  have h4_bit : ∀ p : Fin N, st₄ p = if p.val ∈ sys then (st₃ p ^^ eqPar) else st₃ p :=
    fun p => by simpa [h3_par] using classicalRun_ctrlNotLayerCodes hpar_nsys hnd_sys hlt_sys st₃ p
  have h4_sys : regVal sys st₄ = if eqPar then (j + 2 ^ n - l) % 2 ^ n else (j + l) % 2 ^ n := by
    have hlen_sys : sys.length = n := List.length_range
    cases hep : eqPar
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : regVal sys st₄ = regVal sys st₃ := regVal_congr fun q hq => by
        have hqN := hlt_sys q hq
        rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h4_bit ⟨q, hqN⟩, hep]; simp
      rw [heq, h3_sys, hlen_sys, h2_sys, hep, h2_anc]
      simp
    · simp only [↓reduceIte]
      have hnl : st₄ = classicalRun (notLayerCodes sys) st₃ := funext fun p => by
        rw [h4_bit p, hep, classicalRun_notLayerCodes hnd_sys hlt_sys]; split_ifs <;> simp
      rw [hnl, regVal_notLayer hnd_sys hlt_sys, hlen_sys, h3_sys, hlen_sys, h2_sys, hep, h2_anc]
      simp only [↓reduceIte]
      set v := (2 ^ n - 1 - j + l) % 2 ^ n
      have hv_lt : v < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
      -- Show `2^n - 1 - ((2^n - 1 - j + l) % 2^n) = (j + 2^n - l) % 2^n`.
      have hsum_mod : (v + (j + 2 ^ n - l)) % 2 ^ n = 2 ^ n - 1 := by
        dsimp only [v]
        rw [Nat.mod_add_mod,
          show 2 ^ n - 1 - j + l + (j + 2 ^ n - l) = (2 ^ n - 1) + 2 ^ n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos n; omega)]
      have hsum_mod2 : (v + (j + 2 ^ n - l) % 2 ^ n) % 2 ^ n = 2 ^ n - 1 := by
        rw [Nat.add_mod_mod, hsum_mod]
      have hw_lt : (j + 2 ^ n - l) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
      by_cases hlt_s : v + (j + 2 ^ n - l) % 2 ^ n < 2 ^ n
      · rw [Nat.mod_eq_of_lt hlt_s] at hsum_mod2; omega
      · have hmod_sub : (v + (j + 2 ^ n - l) % 2 ^ n) % 2 ^ n =
            v + (j + 2 ^ n - l) % 2 ^ n - 2 ^ n := by
          conv_lhs =>
            rw [show v + (j + 2 ^ n - l) % 2 ^ n =
              (v + (j + 2 ^ n - l) % 2 ^ n - 2 ^ n) + 2 ^ n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_sub] at hsum_mod2; omega
  have h4_out : ∀ p : Fin N, p.val ∉ sys → st₄ p = if p.val = par then eqPar else st p := by
    intro p hp
    rw [h4_bit p]; simp only [hp, ↓reduceIte]
    have h3p : st₃ p = st₂ p := by
      have := h3_out p.val hp
      rwa [readBit_of_lt _ p.isLt, readBit_of_lt _ p.isLt] at this
    rw [h3p, h2_bit p]; simp only [hp, ↓reduceIte]
    exact hst1 p
  -- Step 3: uncompute `par` back to `false`, since bit 0 of `st₄` equals `!eqPar`.
  have h4_bit0 : st₄ ⟨0, h0_lt⟩ = !eqPar := by
    have htb := regVal_testBit sys st₄ 0 (by simp [sys]; omega)
    have hget0 : sys.getD 0 0 = 0 := by
      have h0n : 0 < n := hn
      simp [sys, List.getD_eq_getElem?_getD, h0n]
    rw [hget0, readBit_of_lt _ h0_lt, h4_sys, Nat.testBit_zero] at htb
    have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    rw [← htb]
    cases hep : eqPar
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, decide_eq_true_eq]
      have hne : j % 2 ≠ l % 2 := fun h => by have := heqPar_iff.mpr h; simp [hep] at this
      rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
    · simp only [↓reduceIte, Bool.not_true, decide_eq_false_iff_not]
      have heq : j % 2 = l % 2 := heqPar_iff.mp hep
      rw [Nat.mod_mod_of_dvd _ h2dvd]
      have h2n_ev : (2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
      omega
  set st₅ := classicalRun [(false, par, [0]), (false, par, [])] st₄
  have h5_bit : ∀ p : Fin N, st₅ p = if p.val = par then false else st₄ p := by
    intro p
    have hpar_lt' : par < n + m + 1 + b := hpar_lt
    have h0_lt' : 0 < n + m + 1 + b := h0_lt
    simp only [st₅, classicalRun, List.foldl_cons, List.foldl_nil, classicalStep, target, controls,
      hpar_lt', ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ h0_lt']
    have h0_ne : (⟨0, h0_lt⟩ : Fin N) ≠ ⟨par, hpar_lt⟩ := fun h => by
      have := congrArg Fin.val h; dsimp [par] at this; omega
    by_cases hp : p = ⟨par, hpar_lt⟩
    · subst hp
      simp only [↓reduceIte, Function.update_self]
      have h4par : st₄ ⟨par, hpar_lt⟩ = eqPar := by simpa using h4_out ⟨par, hpar_lt⟩ hpar_nsys
      rw [h4par, h4_bit0]
      cases eqPar <;> rfl
    · have hp' : p.val ≠ par := fun h => hp (Fin.ext h)
      simp [hp, hp']
  have h5_sys : regVal sys st₅ = regVal sys st₄ := regVal_congr fun q hq => by
    have hqN := hlt_sys q hq
    have hqne : q ≠ par := fun h => hpar_nsys (h ▸ hq)
    rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h5_bit ⟨q, hqN⟩]; simp [hqne]
  -- Step 4: cyclic right-shift `shuffleCodes n` turns `sys` into `permEllEquiv n l hn j`.
  let i_fin : Fin (2 ^ n) := permEllEquiv n l hn (bitsEquivFin n j_bits)
  let y_sys : Fin n → Bool := natToBits n i_fin.val
  let y : Fin (n + m) → Bool := combine2 y_sys l_bits
  have hbody_eq : classicalRun (selectBodyCodes n m) st =
      combineRegs y (fun _ : Fin 1 => false) g := by
    have hstep : classicalRun (selectBodyCodes n m) st = classicalRun (shuffleCodes n) st₅ := by
      simp [selectBodyCodes, classicalRun_append, st₅, st₄, st₃, st₂, st₁, sys, anc, par]
    rw [hstep]
    have hshuf_val : regVal sys (classicalRun (shuffleCodes n) st₅) = i_fin.val := by
      have hreg := regVal_shuffleCodes hn (by dsimp [N]; omega : n ≤ N) st₅
      dsimp only [sys] at h5_sys h4_sys ⊢
      rw [hreg, h5_sys, h4_sys]
      have hi_eq := permEllEquiv_val_eq hn hj_lt hl_lt
      have hfin_eq : (bitsEquivFin n j_bits) = ⟨j, hj_lt⟩ :=
        Fin.ext (bitsEquivFin_apply_val n j_bits)
      rw [show i_fin = permEllEquiv n l hn ⟨j, hj_lt⟩ by rw [← hfin_eq], hi_eq]
      have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h2n_ev : (2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
      cases hep : eqPar
      · have hne : j % 2 ≠ l % 2 := fun h => by have := heqPar_iff.mpr h; simp [hep] at this
        have hodd : ((j + l) % 2 ^ n) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
        simp [hne, hodd]
      · have heq : j % 2 = l % 2 := heqPar_iff.mp hep
        have hev : ((j + 2 ^ n - l) % 2 ^ n) % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
        simp [heq, hev]
    funext p
    by_cases hp : p.val < n
    · have htb := regVal_testBit sys (classicalRun (shuffleCodes n) st₅) p.val (by simp [sys, hp])
      have hget : sys.getD p.val 0 = p.val := by simp [sys, List.getD_eq_getElem?_getD, hp]
      rw [hget, readBit_of_lt _ p.isLt, hshuf_val] at htb
      rw [← htb, combineRegs_sys y _ g ⟨p.val, by omega⟩]
      have hcomb : y ⟨p.val, by omega⟩ = y_sys ⟨p.val, hp⟩ := by
        dsimp only [y]
        rw [← sysBits_apply (combine2 y_sys l_bits) ⟨p.val, hp⟩, sysBits_combine2]
      rw [hcomb]
      dsimp only [y_sys]
      rw [natToBits_apply]
    · rw [classicalRun_shuffleCodes hn (by omega)]
      have h1 : ¬ (p.val < n - 1) := by omega
      have h2 : p.val ≠ n - 1 := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte, h5_bit p]
      have hp_nsys : p.val ∉ sys := by simp [sys, hp]
      rw [h4_out p hp_nsys]
      by_cases hpa : p.val < n + m
      · have hp_ne_par : p.val ≠ par := by dsimp [par]; omega
        simp only [hp_ne_par, ↓reduceIte]
        have hcomb_y : combineRegs y (fun _ : Fin 1 => false) g p = y ⟨p.val, hpa⟩ :=
          combineRegs_sys y _ g ⟨p.val, hpa⟩
        have hcomb_x : st p = x ⟨p.val, hpa⟩ := combineRegs_sys x _ g ⟨p.val, hpa⟩
        rw [hcomb_y, hcomb_x]
        let idx : Fin m := ⟨p.val - n, by omega⟩
        have hpeq : (⟨p.val, hpa⟩ : Fin (n + m)) = ⟨n + idx.val, by dsimp [idx]; omega⟩ :=
          Fin.ext (by dsimp [idx]; omega)
        rw [hpeq]
        have hy_a : y ⟨n + idx.val, by dsimp [idx]; omega⟩ = l_bits idx := by
          dsimp only [y]
          rw [← ancBits_apply (combine2 y_sys l_bits) idx, ancBits_combine2]
        rw [hy_a, ← ancBits_apply x idx]
      · by_cases hpp : p.val = par
        · simp only [hpp, ↓reduceIte]
          have hpeq : p = ⟨(n + m) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ :=
            Fin.ext (by dsimp [par] at hpp; omega)
          rw [hpeq, combineRegs_anc]
        · simp only [hpp, ↓reduceIte]
          let idx : Fin b := ⟨p.val - ((n + m) + 1), by dsimp [par] at hpp; omega⟩
          have hpeq : p = ⟨(n + m) + 1 + idx.val, by dsimp [idx]; omega⟩ :=
            Fin.ext (by dsimp [idx, par] at hpp ⊢; omega)
          dsimp only [st]
          rw [hpeq, combineRegs_borr, combineRegs_borr]
  -- Step 5: apply `selectPhaseCodes n` (`|0⟩`-controlled `Z` from wire `n` to wire `n - 1`).
  rw [hbody_eq]
  change Circuit.eval (Circuit.ofCodes N
      [(false, n, []), (true, n - 1, []), (false, n - 1, [n]), (true, n - 1, []), (false, n, [])])
    (ket (combineRegs y (fun _ : Fin 1 => false) g)) = _
  rw [eval_zeroCtrlZCode_ket hn_lt hnm1_lt (by omega)]
  have hbit_n : combineRegs y (fun _ : Fin 1 => false) g ⟨n, hn_lt⟩ = l_bits ⟨0, hm⟩ := by
    rw [combineRegs_sys y _ g ⟨n, by omega⟩]
    have hidx : (⟨n, by omega⟩ : Fin (n + m)) = ⟨n + (⟨0, hm⟩ : Fin m).val, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx]
    dsimp only [y]
    rw [← ancBits_apply (combine2 y_sys l_bits) ⟨0, hm⟩, ancBits_combine2]
  have hbit_nm1 :
      combineRegs y (fun _ : Fin 1 => false) g ⟨n - 1, hnm1_lt⟩ = y_sys ⟨n - 1, by omega⟩ := by
    rw [combineRegs_sys y _ g ⟨n - 1, by omega⟩]
    dsimp only [y]
    rw [← sysBits_apply (combine2 y_sys l_bits) ⟨n - 1, by omega⟩, sysBits_combine2]
  rw [hbit_n, hbit_nm1]
  -- Match the exact phase against `selectGate m hn` matrix entry `(y, x)`.
  symm
  rw [Finset.sum_eq_single y]
  · rw [selectGate_coe, selectMatrix_apply]
    have hanc_y : ancBits y = l_bits := ancBits_combine2 y_sys l_bits
    have hsys_y : sysBits y = y_sys := sysBits_combine2 y_sys l_bits
    simp only [hanc_y, hsys_y, l_bits, ↓reduceIte, ofFinMatrix_apply, lcuUnitary_apply,
      permMatrixEll_eq_ite _ _ hn]
    have hy_fin : bitsEquivFin n y_sys = i_fin := by
      apply Fin.ext
      rw [bitsEquivFin_apply_val, bitsToNat_natToBits_of_lt i_fin.isLt]
    rw [hy_fin]
    simp only [i_fin, j_bits, l, l_bits, ↓reduceIte, mul_one]
    have hl2 : l % 2 = if l_bits ⟨0, hm⟩ then 1 else 0 := bitsToNat_mod_two hm l_bits
    have hi_msb : y_sys ⟨n - 1, by omega⟩ = decide (2 ^ (n - 1) ≤ i_fin.val) := by
      dsimp only [y_sys]
      rw [natToBits_apply, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm,
        Nat.and_one_is_mod]
      have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ', two_mul]
      have hilt := i_fin.isLt
      by_cases h : i_fin.val < 2 ^ (n - 1)
      · have hnot : ¬ (2 ^ (n - 1) ≤ i_fin.val) := by omega
        rw [Nat.div_eq_of_lt h]; simp [hnot]
      · have hge : 2 ^ (n - 1) ≤ i_fin.val := by omega
        have hdiv : i_fin.val / 2 ^ (n - 1) = 1 := by
          rw [show i_fin.val = (i_fin.val - 2 ^ (n - 1)) + 2 ^ (n - 1) by omega,
            Nat.add_div_right _ (Nat.two_pow_pos (n - 1)), Nat.div_eq_of_lt (by omega)]
        rw [hdiv]; simp [hge]
    rw [hi_msb]
    by_cases hi : i_fin.val < 2 ^ (n - 1)
    · have hnot : ¬ (2 ^ (n - 1) ≤ i_fin.val) := by omega
      dsimp only [i_fin, l, l_bits, j_bits] at hi hnot ⊢
      simp [hi, hnot]
    · have hge : 2 ^ (n - 1) ≤ i_fin.val := by omega
      dsimp only [i_fin, l, l_bits, j_bits] at hi hge hl2 ⊢
      simp only [hi, hge, ↓reduceIte, decide_true, Bool.and_true, hl2]
      clear hi hge hl2
      rcases Bool.eq_false_or_eq_true (ancBits x ⟨0, hm⟩) with hb | hb <;> simp [hb]
  · intro z _ hz
    rw [selectGate_coe, selectMatrix_apply]
    by_cases ha : ancBits z = ancBits x
    · simp only [ha, ↓reduceIte, ofFinMatrix_apply, lcuUnitary_apply,
        permMatrixEll_eq_ite _ _ hn]
      have hne : bitsEquivFin n (sysBits z) ≠ i_fin := fun h => by
        apply hz
        have hs : sysBits z = y_sys := by
          have hy_fin : bitsEquivFin n y_sys = i_fin :=
            Fin.ext (by rw [bitsEquivFin_apply_val, bitsToNat_natToBits_of_lt i_fin.isLt])
          exact (bitsEquivFin n).injective (h.trans hy_fin.symm)
        rw [← combine2_sysBits_ancBits z, hs, ha]
      simp [hne, i_fin, l, l_bits, j_bits]
    · simp [ha]
  · simp

/-- **Zero-borrowed-qubit variant of Lemma 2**: implements `SELECT` on `n + m` qubits (`1 ≤ m ≤ n`)
using `1` clean ancilla, `0` external borrowed qubits, `≤ 125 n` gates in `CliffordToffoliGates`,
and exact `2` Hadamard gates. -/
theorem lemma_select_no_borr {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let hn : 1 ≤ n := by omega
    ∃ C : Circuit ((n + m) + 1 + 0),
      Circuit.IsOver CliffordToffoliGates C ∧
      countGate Gate.hadamard C = 2 ∧
      C.length ≤ 125 * n ∧
      ImplementsWithAncillaBorrowed (n + m) 1 0 (selectGate m hn) C :=
  ⟨Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m), selectCodes_implements hm hmn⟩

/-- **Section 4.1 Lemma 2 of `arXiv:2309.09350`**: implements `SELECT` on `n + m` qubits
(`1 ≤ m ≤ n`) using `1` clean ancilla, `1` borrowed qubit, `≤ 125 n` gates in
`CliffordToffoliGates`, and exact `2` Hadamard gates. -/
theorem lemma_select {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let hn : 1 ≤ n := by omega
    ∃ C : Circuit ((n + m) + 1 + 1),
      Circuit.IsOver CliffordToffoliGates C ∧
      countGate Gate.hadamard C = 2 ∧
      C.length ≤ 125 * n ∧
      ImplementsWithAncillaBorrowed (n + m) 1 1 (selectGate m hn) C :=
  ⟨Circuit.ofCodes ((n + m) + 1 + 1) (selectCodes n m), selectCodes_implements hm hmn⟩

end Papers.arxiv_2309_09350
