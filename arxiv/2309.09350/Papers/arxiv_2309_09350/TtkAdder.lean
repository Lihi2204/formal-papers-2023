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

public import Papers.arxiv_2309_09350.MultiToffoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zero-Ancilla TTK09 Quantum Adder, Subtractor & Carry (`arXiv:2309.09350`)

This module constructs and verifies the Takahashi–Tani–Kunihiro (TTK09) zero-ancilla,
zero-borrowed-qubit classical reversible arithmetic primitives (over
`ClassicalGates = {NOT, CNOT, Toffoli}`):

* `regVal`: little-endian natural-number interpretation of an arbitrary list of qubit wires.
* `ctrlNotLayerCodes`: controlled NOT layer `CNOT(c → q)` across a wire register.
* `ttkAddCodes` & `ttkSubCodes`: zero-ancilla, zero-borrowed in-place `k`-bit modular adder
  (`≤ 7k` gates) and subtractor (`≤ 9k` gates).
* `ttkCarryCodes`: zero-ancilla, zero-borrowed carry-out circuit (`≤ 6k + 2` gates).

## Main definitions

* `regVal`, `ctrlNotLayerCodes`.
* `ttkAddCodes`, `ttkSubCodes`, `ttkCarryCodes`.

## Main results

* `classicalRun_ttkAddCodes`, `classicalRun_ttkSubCodes`, `classicalRun_ttkCarryCodes`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode

/-! ### Little-endian register value `regVal` and controlled NOT layer -/

/-- Helper: in-bounds `getD` agrees with `getElem`. -/
private theorem getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Little-endian natural number value of a wire list `qs` on state `x : Fin N → Bool`. -/
def regVal {N : ℕ} (qs : List ℕ) (x : Fin N → Bool) : ℕ :=
  match qs with
  | [] => 0
  | q :: qs => (if readBit x q then 1 else 0) + 2 * regVal qs x

@[simp] theorem regVal_nil {N : ℕ} (x : Fin N → Bool) : regVal [] x = 0 := by
  rfl

theorem regVal_cons {N : ℕ} (q : ℕ) (qs : List ℕ) (x : Fin N → Bool) :
    regVal (q :: qs) x = (if readBit x q then 1 else 0) + 2 * regVal qs x := by
  rfl

theorem regVal_lt {N : ℕ} (qs : List ℕ) (x : Fin N → Bool) : regVal qs x < 2 ^ qs.length := by
  induction qs with
  | nil => simp [regVal]
  | cons q qs ih =>
    rw [regVal_cons, List.length_cons, pow_succ']
    split_ifs <;> omega

theorem regVal_append {N : ℕ} (qs₁ qs₂ : List ℕ) (x : Fin N → Bool) :
    regVal (qs₁ ++ qs₂) x = regVal qs₁ x + 2 ^ qs₁.length * regVal qs₂ x := by
  induction qs₁ with
  | nil => simp [regVal]
  | cons q qs₁ ih =>
    rw [List.cons_append, regVal_cons, regVal_cons, List.length_cons, pow_succ', ih]
    ring

theorem regVal_congr {N : ℕ} {qs : List ℕ} {x y : Fin N → Bool}
    (h : ∀ q ∈ qs, readBit x q = readBit y q) : regVal qs x = regVal qs y := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [regVal_cons, regVal_cons, h q (List.mem_cons_self ..),
      ih fun r hr => h r (List.mem_cons_of_mem _ hr)]

theorem regVal_testBit {N : ℕ} (qs : List ℕ) (x : Fin N → Bool) :
    ∀ i < qs.length, (regVal qs x).testBit i = readBit x (qs.getD i 0) := by
  induction qs with
  | nil => intro i hi; simp at hi
  | cons q qs ih =>
    intro i hi
    rcases i with _ | i
    · rw [regVal_cons, Nat.testBit_zero]
      cases hq : readBit x q <;> simp [hq]
    · rw [regVal_cons, Nat.testBit_succ]
      have hdiv : ((if readBit x q then 1 else 0) + 2 * regVal qs x) / 2 = regVal qs x := by
        split_ifs <;> omega
      rw [hdiv]
      simpa using ih i (by simp at hi; omega)

theorem regVal_eq_of_testBit {N : ℕ} {qs : List ℕ} {x : Fin N → Bool} {v : ℕ}
    (hv : v < 2 ^ qs.length)
    (hbit : ∀ i < qs.length, readBit x (qs.getD i 0) = v.testBit i) :
    regVal qs x = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < qs.length
  · rw [regVal_testBit qs x i hi, hbit i hi]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (regVal_lt qs x)
        (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem regVal_range_eq_bitsToNat {n a b : ℕ}
    (x : Fin n → Bool) (y : Fin a → Bool) (z : Fin b → Bool) :
    regVal (List.range n) (combineRegs x y z) = bitsToNat x := by
  refine regVal_eq_of_testBit (by simp [bitsToNat_lt]) fun i hi => ?_
  rw [List.length_range] at hi
  have hget : (List.range n).getD i 0 = i := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hget, readBit_of_lt _ (by omega), combineRegs_sys x y z ⟨i, hi⟩]
  exact (testBit_bitsToNat x ⟨i, hi⟩).symm

theorem regVal_range_shift_eq_bitsToNat {n a b : ℕ}
    (x : Fin n → Bool) (y : Fin a → Bool) (z : Fin b → Bool) :
    regVal ((List.range a).map (· + n)) (combineRegs x y z) = bitsToNat y := by
  refine regVal_eq_of_testBit (by simp [bitsToNat_lt]) fun i hi => ?_
  simp only [List.length_map, List.length_range] at hi
  have hget : ((List.range a).map (· + n)).getD i 0 = n + i := by
    simp [List.getD_eq_getElem?_getD, hi]; omega
  rw [hget, readBit_of_lt _ (by omega), combineRegs_anc x y z ⟨i, hi⟩]
  exact (testBit_bitsToNat y ⟨i, hi⟩).symm

theorem regVal_all_eq_true_iff {N : ℕ} {qs : List ℕ} {x : Fin N → Bool} :
    qs.all (readBit x) = true ↔ regVal qs x = 2 ^ qs.length - 1 := by
  induction qs with
  | nil => simp [regVal]
  | cons q qs ih =>
    rw [List.all_cons, Bool.and_eq_true, regVal_cons, List.length_cons, pow_succ']
    have hlt := regVal_lt qs x
    have hpos : 1 ≤ 2 ^ qs.length := Nat.one_le_two_pow
    constructor
    · rintro ⟨hq, hqs⟩
      rw [hq, ih.mp hqs]; simp; omega
    · intro h
      cases hq : readBit x q
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, zero_add] at h; omega
      · simp only [hq, ↓reduceIte] at h
        exact ⟨rfl, ih.mpr (by omega)⟩

theorem regVal_notLayer {N : ℕ} {qs : List ℕ} (hnd : qs.Nodup) (hlt : ∀ q ∈ qs, q < N)
    (x : Fin N → Bool) :
    regVal qs (classicalRun (notLayerCodes qs) x) = 2 ^ qs.length - 1 - regVal qs x := by
  have hsum : regVal qs (classicalRun (notLayerCodes qs) x) + regVal qs x =
      2 ^ qs.length - 1 := by
    have hgen : ∀ (l : List ℕ) (y : Fin N → Bool),
        (∀ r ∈ l, readBit y r = !readBit x r) → regVal l y + regVal l x = 2 ^ l.length - 1 := by
      intro l y hy
      induction l with
      | nil => simp [regVal]
      | cons r rs ihr =>
        rw [regVal_cons, regVal_cons, List.length_cons, pow_succ',
          hy r (List.mem_cons_self ..)]
        have hrec := ihr fun s hs => hy s (List.mem_cons_of_mem _ hs)
        have hpos : 1 ≤ 2 ^ rs.length := Nat.one_le_two_pow
        cases readBit x r <;> simp <;> omega
    refine hgen qs _ fun r hr => ?_
    have hr_lt : r < N := hlt r hr
    rw [readBit_of_lt _ hr_lt, readBit_of_lt _ hr_lt,
      classicalRun_notLayerCodes hnd hlt x ⟨r, hr_lt⟩]
    simp [hr]
  have hlt_v := regVal_lt qs x
  omega

/-- Controlled NOT layer: applies `CNOT(c → q)` for each `q ∈ qs`. -/
def ctrlNotLayerCodes (c : ℕ) (qs : List ℕ) : List GateCode :=
  qs.map fun q => (false, q, [c])

theorem ctrlNotLayerCodes_length (c : ℕ) (qs : List ℕ) :
    (ctrlNotLayerCodes c qs).length = qs.length := by
  simp [ctrlNotLayerCodes]

theorem ctrlNotLayerCodes_isClassical {N c : ℕ} {qs : List ℕ}
    (hc : c < N) (hnot : c ∉ qs) (hlt : ∀ q ∈ qs, q < N) :
    IsClassical N (ctrlNotLayerCodes c qs) := by
  intro g hg
  simp only [ctrlNotLayerCodes, List.mem_map] at hg
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨rfl, by simp, ?_, ?_⟩
  · have hne : q ≠ c := fun h => hnot (h ▸ hq)
    simp [hne]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hlt _ hq
    · exact hc

theorem classicalRun_ctrlNotLayerCodes {N c : ℕ} {qs : List ℕ}
    (hnot : c ∉ qs) (hnd : qs.Nodup) (hlt : ∀ q ∈ qs, q < N)
    (x : Fin N → Bool) (p : Fin N) :
    classicalRun (ctrlNotLayerCodes c qs) x p =
      if p.val ∈ qs then (x p ^^ readBit x c) else x p := by
  induction qs generalizing x with
  | nil => simp [ctrlNotLayerCodes]
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    have hq_lt : q < N := hlt q (List.mem_cons_self ..)
    have hqs_lt : ∀ r ∈ qs, r < N := fun r hr => hlt r (List.mem_cons_of_mem _ hr)
    have hqc : q ≠ c := fun h => hnot (by simp [h])
    have hc_not_qs : c ∉ qs := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [show ctrlNotLayerCodes c (q :: qs) = (false, q, [c]) :: ctrlNotLayerCodes c qs from rfl,
      classicalRun_cons, ih hc_not_qs hnd.2 hqs_lt]
    have hstep_c : readBit (classicalStep (false, q, [c]) x) c = readBit x c := by
      rw [readBit_classicalStep]; simp [Ne.symm hqc]
    have hstep_p : classicalStep (false, q, [c]) x p =
        if p.val = q then (x p ^^ readBit x c) else x p := by
      simp only [classicalStep, target_mk, controls_mk, hq_lt, ↓reduceDIte, List.all_cons,
        List.all_nil, Bool.and_true, Function.update_apply]
      by_cases h : p.val = q
      · have hp : p = ⟨q, hq_lt⟩ := Fin.ext h
        simp [hp]
      · have hp : p ≠ ⟨q, hq_lt⟩ := fun heq => h (congrArg Fin.val heq)
        simp [hp, h]
    rw [hstep_c, hstep_p]
    by_cases hpq : p.val = q
    · simp [hpq, hnd.1]
    · simp [hpq]

theorem regVal_ctrlNotLayer {N c : ℕ} {qs : List ℕ}
    (hnot : c ∉ qs) (hnd : qs.Nodup) (hlt : ∀ q ∈ qs, q < N)
    (x : Fin N → Bool) :
    regVal qs (classicalRun (ctrlNotLayerCodes c qs) x) =
      if readBit x c then 2 ^ qs.length - 1 - regVal qs x else regVal qs x := by
  by_cases hcb : readBit x c = true
  · simp only [hcb, ↓reduceIte]
    have hsame : regVal qs (classicalRun (ctrlNotLayerCodes c qs) x) =
        regVal qs (classicalRun (notLayerCodes qs) x) := by
      refine regVal_congr fun q hq => ?_
      have hq_lt : q < N := hlt q hq
      rw [readBit_of_lt _ hq_lt, readBit_of_lt _ hq_lt,
        classicalRun_ctrlNotLayerCodes hnot hnd hlt,
        classicalRun_notLayerCodes hnd hlt]
      simp [hq, hcb]
    rw [hsame, regVal_notLayer hnd hlt]
  · have hcf : readBit x c = false := by cases h : readBit x c <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    refine regVal_congr fun q hq => ?_
    have hq_lt : q < N := hlt q hq
    rw [readBit_of_lt _ hq_lt, readBit_of_lt _ hq_lt,
      classicalRun_ctrlNotLayerCodes hnot hnd hlt]
    simp [hq, hcf]

/-! ### Bit-level carry characterization of natural-number addition -/

/-- The carry bit into position `i` when adding `A` and `B` in binary. -/
def carryBit (A B i : ℕ) : Bool :=
  decide (2 ^ i ≤ A % 2 ^ i + B % 2 ^ i)

@[simp] theorem carryBit_zero (A B : ℕ) : carryBit A B 0 = false := by
  simp [carryBit, Nat.mod_one]

/-- Boolean majority function `MAJ(x, y, c)`. -/
def majBool (x y c : Bool) : Bool :=
  (x && y) || ((x ^^ y) && c)

private theorem testBit_eq_decide_mod (n i : ℕ) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  cases h : (n / 2 ^ i) % 2 with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; simp

theorem carryBit_succ (A B i : ℕ) :
    carryBit A B (i + 1) = majBool (A.testBit i) (B.testBit i) (carryBit A B i) := by
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hmod_step : ∀ n : ℕ, n % (2 * 2 ^ i) = n % 2 ^ i + 2 ^ i * ((n / 2 ^ i) % 2) := fun n => by
    have h := Nat.mod_mul_right_div_self n (2 ^ i) 2
    rw [Nat.mul_comm (2 ^ i) 2] at h
    have h1 := (Nat.div_add_mod (n % (2 * 2 ^ i)) (2 ^ i)).symm
    rw [Nat.mod_mul_left_mod, h] at h1
    omega
  have hAmod := hmod_step A
  have hBmod := hmod_step B
  have hrA : A % 2 ^ i < 2 ^ i := Nat.mod_lt A hpos
  have hrB : B % 2 ^ i < 2 ^ i := Nat.mod_lt B hpos
  have hqA : (A / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hqB : (B / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [carryBit, majBool, hpow, hAmod, hBmod, testBit_eq_decide_mod, testBit_eq_decide_mod,
    carryBit]
  have ha0 : (A / 2 ^ i) % 2 = 0 ∨ (A / 2 ^ i) % 2 = 1 := by omega
  have hb0 : (B / 2 ^ i) % 2 = 0 ∨ (B / 2 ^ i) % 2 = 1 := by omega
  rcases ha0 with ha0 | ha0 <;> rcases hb0 with hb0 | hb0 <;>
    rw [ha0, hb0] <;>
    by_cases h3 : 2 ^ i ≤ A % 2 ^ i + B % 2 ^ i <;>
    simp [h3] <;> omega

theorem add_testBit_eq (A B i : ℕ) :
    (A + B).testBit i = (A.testBit i ^^ B.testBit i ^^ carryBit A B i) := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hA := (Nat.div_add_mod A (2 ^ i)).symm
  have hB := (Nat.div_add_mod B (2 ^ i)).symm
  have hrA : A % 2 ^ i < 2 ^ i := Nat.mod_lt A hpos
  have hrB : B % 2 ^ i < 2 ^ i := Nat.mod_lt B hpos
  have hdiv : (A + B) / 2 ^ i =
      A / 2 ^ i + B / 2 ^ i + if 2 ^ i ≤ A % 2 ^ i + B % 2 ^ i then 1 else 0 := by
    have hsum : A + B = (A % 2 ^ i + B % 2 ^ i) + 2 ^ i * (A / 2 ^ i + B / 2 ^ i) := by
      linarith
    rw [hsum, Nat.add_mul_div_left _ _ hpos]
    by_cases hge : 2 ^ i ≤ A % 2 ^ i + B % 2 ^ i
    · have hq : (A % 2 ^ i + B % 2 ^ i) / 2 ^ i = 1 := by
        have hlt : A % 2 ^ i + B % 2 ^ i - 2 ^ i < 2 ^ i := by omega
        conv_lhs =>
          rw [show A % 2 ^ i + B % 2 ^ i = (A % 2 ^ i + B % 2 ^ i - 2 ^ i) + 2 ^ i by omega]
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
      simp [hge, hq]; omega
    · have hq : (A % 2 ^ i + B % 2 ^ i) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hq]
  rw [testBit_eq_decide_mod, testBit_eq_decide_mod, testBit_eq_decide_mod, carryBit, hdiv]
  have ha2 : (A / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hb2 : (B / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h1 : (A / 2 ^ i) % 2 = 1 <;> by_cases h2 : (B / 2 ^ i) % 2 = 1 <;>
    by_cases h3 : 2 ^ i ≤ A % 2 ^ i + B % 2 ^ i <;> simp [h1, h2, h3] <;> omega

/-! ### TTK09 Zero-Ancilla Modular Adder and Carry Circuit -/

/-- Stage 1 of TTK09: `CNOT(a[i] → b[i])` for `i = 1 .. t - 1`. -/
def ttkS1 (a b : List ℕ) : ℕ → List GateCode
  | 0 => []
  | 1 => []
  | t + 2 => ttkS1 a b (t + 1) ++ [(false, b.getD (t + 1) 0, [a.getD (t + 1) 0])]

/-- Stage 2 of TTK09: `CNOT(a[i] → a[i+1])` for `i = t - 2` down to `1`. -/
def ttkS2 (a : List ℕ) : ℕ → List GateCode
  | 0 => []
  | 1 => []
  | 2 => []
  | t + 3 => (false, a.getD (t + 2) 0, [a.getD (t + 1) 0]) :: ttkS2 a (t + 2)

/-- Stage 3 of TTK09: `TOF(a[i], b[i] → a[i+1])` for `i = 0 .. t - 2`. -/
def ttkS3 (a b : List ℕ) : ℕ → List GateCode
  | 0 => []
  | 1 => []
  | t + 2 => ttkS3 a b (t + 1) ++ [(false, a.getD (t + 1) 0, [a.getD t 0, b.getD t 0])]

/-- Stage 5 of TTK09: downward carry uncompute + `b[i]` update for `i = t - 2` down to `0`. -/
def ttkS5 (a b : List ℕ) : ℕ → List GateCode
  | 0 => []
  | 1 => []
  | 2 => [(false, a.getD 1 0, [a.getD 0 0, b.getD 0 0])]
  | t + 3 =>
    (false, a.getD (t + 2) 0, [a.getD (t + 1) 0, b.getD (t + 1) 0]) ::
      (false, b.getD (t + 1) 0, [a.getD (t + 1) 0]) :: ttkS5 a b (t + 2)

/-- Pre-carry sweep of TTK09 (Stages 1–3) on registers `a`, `b` of length `k ≥ 2`. -/
def ttkPre (a b : List ℕ) : List GateCode :=
  ttkS1 a b a.length ++ ttkS2 a a.length ++ ttkS3 a b a.length

/-- **TTK09 Zero-Ancilla Modular Adder**: maps `(A, B) ↦ (A, (A + B) mod 2^k)` in place using
`≤ 7k` `{CNOT, Toffoli}` gates, `0` ancillas, and `0` borrowed qubits. -/
def ttkAddCodes (a b : List ℕ) : List GateCode :=
  let k := a.length
  if k = 0 then []
  else if k = 1 then [(false, b.getD 0 0, [a.getD 0 0])]
  else
    ttkPre a b ++
      [(false, b.getD (k - 1) 0, [a.getD (k - 1) 0])] ++
      ttkS5 a b k ++
      (ttkS2 a k).reverse ++
      ttkS1 a b k ++
      [(false, b.getD 0 0, [a.getD 0 0])]

/-- **TTK09 Zero-Ancilla Carry-Out**: flips `cout` iff `regVal a x + regVal b x ≥ 2^k`, leaving
`a`, `b`, and all other qubits unchanged (`≤ 6k` gates, `0` ancillas, `0` borrowed qubits). -/
def ttkCarryCodes (a b : List ℕ) (cout : ℕ) : List GateCode :=
  let k := a.length
  if k = 0 then []
  else if k = 1 then [(false, cout, [a.getD 0 0, b.getD 0 0])]
  else
    let pre := ttkPre a b
    pre ++ [(false, cout, [a.getD (k - 1) 0, b.getD (k - 1) 0])] ++
      pre.reverse ++ [(false, cout, [a.getD (k - 1) 0])]

/-- Zero-ancilla modular subtractor: `B ↦ (B + 2^k - A) mod 2^k` via `NOT(b); ADD(a, b); NOT(b)`. -/
def ttkSubCodes (a b : List ℕ) : List GateCode :=
  notLayerCodes b ++ ttkAddCodes a b ++ notLayerCodes b

private theorem ttkS1_length (a b : List ℕ) (t : ℕ) : (ttkS1 a b t).length ≤ t - 1 := by
  induction t with
  | zero => simp [ttkS1]
  | succ t ih =>
    cases t with
    | zero => simp [ttkS1]
    | succ t => simp [ttkS1] at ih ⊢; omega

private theorem ttkS2_length (a : List ℕ) (t : ℕ) : (ttkS2 a t).length ≤ t - 2 := by
  induction t with
  | zero => simp [ttkS2]
  | succ t ih =>
    cases t with
    | zero => simp [ttkS2]
    | succ t =>
      cases t with
      | zero => simp [ttkS2]
      | succ t =>
        rw [show t + 1 + 1 = t + 2 from rfl] at ih
        simp only [ttkS2, List.length_cons]
        omega

private theorem ttkS3_length (a b : List ℕ) (t : ℕ) : (ttkS3 a b t).length ≤ t - 1 := by
  induction t with
  | zero => simp [ttkS3]
  | succ t ih =>
    cases t with
    | zero => simp [ttkS3]
    | succ t => simp [ttkS3] at ih ⊢; omega

private theorem ttkS5_length (a b : List ℕ) (t : ℕ) : (ttkS5 a b t).length ≤ 2 * t := by
  induction t with
  | zero => simp [ttkS5]
  | succ t ih =>
    cases t with
    | zero => simp [ttkS5]
    | succ t =>
      cases t with
      | zero => simp [ttkS5]
      | succ t =>
        rw [show t + 1 + 1 = t + 2 from rfl] at ih
        simp only [ttkS5, List.length_cons]
        omega

theorem ttkAddCodes_length (a b : List ℕ) : (ttkAddCodes a b).length ≤ 7 * a.length := by
  dsimp only [ttkAddCodes, ttkPre]
  split_ifs with h0 h1
  · simp
  · simp [h1]
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
    have h1' := ttkS1_length a b a.length
    have h2' := ttkS2_length a a.length
    have h3' := ttkS3_length a b a.length
    have h5' := ttkS5_length a b a.length
    omega

theorem ttkCarryCodes_length (a b : List ℕ) (cout : ℕ) :
    (ttkCarryCodes a b cout).length ≤ 6 * a.length + 2 := by
  dsimp only [ttkCarryCodes, ttkPre]
  split_ifs with h0 h1
  · simp
  · simp [h1]
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
    have h1' := ttkS1_length a b a.length
    have h2' := ttkS2_length a a.length
    have h3' := ttkS3_length a b a.length
    omega

theorem ttkSubCodes_length (a b : List ℕ) (hlab : a.length = b.length) :
    (ttkSubCodes a b).length ≤ 9 * a.length := by
  unfold ttkSubCodes
  simp only [List.length_append, notLayerCodes_length, ← hlab]
  have := ttkAddCodes_length a b
  omega

/-- Helper: distinctness of `getD` elements in a `Nodup` list. -/
private theorem getD_ne_of_nodup {l : List ℕ} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) : l.getD i 0 ≠ l.getD j 0 := by
  rw [getD_eq_getElem hi, getD_eq_getElem hj]
  intro h
  exact hij ((List.Nodup.getElem_inj_iff hnd).mp h)

private theorem getD_mem {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [getD_eq_getElem hi]; exact List.getElem_mem hi

private theorem getD_disj {a b : List ℕ} (hnd : (a ++ b).Nodup) {i j : ℕ}
    (hi : i < a.length) (hj : j < b.length) : a.getD i 0 ≠ b.getD j 0 := by
  have hdisj := (List.nodup_append.mp hnd).2.2
  exact hdisj _ (getD_mem hi) _ (getD_mem hj)

private theorem ttkS1_isClassical {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) :
    ∀ t ≤ a.length, IsClassical N (ttkS1 a b t) := by
  intro t
  induction t with
  | zero => intro _ _ h; simp [ttkS1] at h
  | succ t ih =>
    intro ht
    cases t with
    | zero => intro _ h; simp [ttkS1] at h
    | succ t =>
      simp only [ttkS1, IsClassical.append]
      refine ⟨ih (by omega), fun g hg => ?_⟩
      simp only [List.mem_singleton] at hg; subst hg
      have hne : b.getD (t + 1) 0 ≠ a.getD (t + 1) 0 :=
        Ne.symm (getD_disj hnd (by omega) (by omega))
      refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, hne], fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hlt _ (List.mem_append_right _ (getD_mem (by omega)))
      · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))

private theorem ttkS2_isClassical {N : ℕ} {a : List ℕ}
    (hnd : a.Nodup) (hlt : ∀ q ∈ a, q < N) :
    ∀ t ≤ a.length, IsClassical N (ttkS2 a t) := by
  intro t
  induction t with
  | zero => intro _ _ h; simp [ttkS2] at h
  | succ t ih =>
    intro ht
    cases t with
    | zero => intro _ h; simp [ttkS2] at h
    | succ t =>
      cases t with
      | zero => intro _ h; simp [ttkS2] at h
      | succ t =>
        simp only [ttkS2, IsClassical.cons]
        refine ⟨⟨trivial, by simp, ?_, ?_⟩, ih (by omega)⟩
        · have hne : a.getD (t + 2) 0 ≠ a.getD (t + 1) 0 :=
            getD_ne_of_nodup hnd (by omega) (by omega) (by omega)
          simp [-List.getD_eq_getElem?_getD, hne]
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> exact hlt _ (getD_mem (by omega))

private theorem ttkS3_isClassical {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) :
    ∀ t ≤ a.length, IsClassical N (ttkS3 a b t) := by
  have hnda : a.Nodup := (List.nodup_append.mp hnd).1
  intro t
  induction t with
  | zero => intro _ _ h; simp [ttkS3] at h
  | succ t ih =>
    intro ht
    cases t with
    | zero => intro _ h; simp [ttkS3] at h
    | succ t =>
      simp only [ttkS3, IsClassical.append]
      refine ⟨ih (by omega), fun g hg => ?_⟩
      simp only [List.mem_singleton] at hg; subst hg
      have h1 : a.getD (t + 1) 0 ≠ a.getD t 0 :=
        getD_ne_of_nodup hnda (by omega) (by omega) (by omega)
      have h2 : a.getD (t + 1) 0 ≠ b.getD t 0 := getD_disj hnd (by omega) (by omega)
      have h3 : a.getD t 0 ≠ b.getD t 0 := getD_disj hnd (by omega) (by omega)
      refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, h1, h2, h3], fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
      · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
      · exact hlt _ (List.mem_append_right _ (getD_mem (by omega)))

private theorem ttkS5_isClassical {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) :
    ∀ t ≤ a.length, IsClassical N (ttkS5 a b t) := by
  have hnda : a.Nodup := (List.nodup_append.mp hnd).1
  intro t
  induction t with
  | zero => intro _ _ h; simp [ttkS5] at h
  | succ t ih =>
    intro ht
    cases t with
    | zero => intro _ h; simp [ttkS5] at h
    | succ t =>
      cases t with
      | zero =>
        intro g hg
        simp only [ttkS5, List.mem_singleton] at hg; subst hg
        have h1 : a.getD 1 0 ≠ a.getD 0 0 :=
          getD_ne_of_nodup hnda (by omega) (by omega) (by omega)
        have h2 : a.getD 1 0 ≠ b.getD 0 0 := getD_disj hnd (by omega) (by omega)
        have h3 : a.getD 0 0 ≠ b.getD 0 0 := getD_disj hnd (by omega) (by omega)
        refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, h1, h2, h3], fun q hq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
        · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
        · exact hlt _ (List.mem_append_right _ (getD_mem (by omega)))
      | succ t =>
        simp only [ttkS5, IsClassical.cons]
        have h1 : a.getD (t + 2) 0 ≠ a.getD (t + 1) 0 :=
          getD_ne_of_nodup hnda (by omega) (by omega) (by omega)
        have h2 : a.getD (t + 2) 0 ≠ b.getD (t + 1) 0 := getD_disj hnd (by omega) (by omega)
        have h3 : a.getD (t + 1) 0 ≠ b.getD (t + 1) 0 := getD_disj hnd (by omega) (by omega)
        refine ⟨⟨trivial, by simp, by simp [-List.getD_eq_getElem?_getD, h1, h2, h3],
          fun q hq => ?_⟩,
          ⟨trivial, by simp, by simp [-List.getD_eq_getElem?_getD, Ne.symm h3],
            fun q hq => ?_⟩, ih (by omega)⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
          · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
          · exact hlt _ (List.mem_append_right _ (getD_mem (by omega)))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hlt _ (List.mem_append_right _ (getD_mem (by omega)))
          · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))

theorem ttkPre_isClassical {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) :
    IsClassical N (ttkPre a b) := by
  simp only [ttkPre, IsClassical.append]
  refine ⟨⟨ttkS1_isClassical hlab hnd hlt _ le_rfl,
    ttkS2_isClassical (List.nodup_append.mp hnd).1
      (fun q hq => hlt q (List.mem_append_left _ hq)) _ le_rfl⟩,
    ttkS3_isClassical hlab hnd hlt _ le_rfl⟩

theorem ttkAddCodes_isClassical {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) :
    IsClassical N (ttkAddCodes a b) := by
  dsimp only [ttkAddCodes]
  split_ifs with h0 h1
  · intro _ h; simp at h
  · intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    have hne : b.getD 0 0 ≠ a.getD 0 0 := Ne.symm (getD_disj hnd (by omega) (by omega))
    refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, hne], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hlt _ (List.mem_append_right _ (getD_mem (by omega)))
    · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
  · simp only [IsClassical.append]
    have hpre := ttkPre_isClassical hlab hnd hlt
    have hs1 := ttkS1_isClassical hlab hnd hlt _ le_rfl
    have hs2 := ttkS2_isClassical (List.nodup_append.mp hnd).1
      (fun q hq => hlt q (List.mem_append_left _ hq)) _ le_rfl
    have hs5 := ttkS5_isClassical hlab hnd hlt _ le_rfl
    have hrev : IsClassical N (ttkS2 a a.length).reverse := fun g hg =>
      hs2 g (List.mem_reverse.mp hg)
    have hlast : IsClassical N [(false, b.getD (a.length - 1) 0, [a.getD (a.length - 1) 0])] := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      have hne : b.getD (a.length - 1) 0 ≠ a.getD (a.length - 1) 0 :=
        Ne.symm (getD_disj hnd (by omega) (by omega))
      refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, hne], fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hlt _ (List.mem_append_right _ (getD_mem (by omega)))
      · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
    have hfirst : IsClassical N [(false, b.getD 0 0, [a.getD 0 0])] := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      have hne : b.getD 0 0 ≠ a.getD 0 0 := Ne.symm (getD_disj hnd (by omega) (by omega))
      refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, hne], fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hlt _ (List.mem_append_right _ (getD_mem (by omega)))
      · exact hlt _ (List.mem_append_left _ (getD_mem (by omega)))
    exact ⟨⟨⟨⟨⟨hpre, hlast⟩, hs5⟩, hrev⟩, hs1⟩, hfirst⟩

theorem ttkSubCodes_isClassical {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) :
    IsClassical N (ttkSubCodes a b) := by
  have hnb : IsClassical N (notLayerCodes b) :=
    notLayerCodes_isClassical fun q hq => hlt q (List.mem_append_right _ hq)
  simp only [ttkSubCodes, IsClassical.append]
  exact ⟨⟨hnb, ttkAddCodes_isClassical hlab hnd hlt⟩, hnb⟩

theorem ttkCarryCodes_isClassical {N : ℕ} {a b : List ℕ} {cout : ℕ} (hlab : a.length = b.length)
    (hnd : (cout :: (a ++ b)).Nodup) (hlt : ∀ q ∈ cout :: (a ++ b), q < N) :
    IsClassical N (ttkCarryCodes a b cout) := by
  have hnd_ab : (a ++ b).Nodup := (List.nodup_cons.mp hnd).2
  have hlt_ab : ∀ q ∈ a ++ b, q < N := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
  have hcout_lt : cout < N := hlt cout (List.mem_cons_self ..)
  have hcout_not : cout ∉ a ++ b := (List.nodup_cons.mp hnd).1
  dsimp only [ttkCarryCodes]
  split_ifs with h0 h1
  · intro _ h; simp at h
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    have hca : cout ≠ a.getD 0 0 := fun h =>
      hcout_not (h ▸ List.mem_append_left _ (getD_mem (by omega)))
    have hcb : cout ≠ b.getD 0 0 := fun h =>
      hcout_not (h ▸ List.mem_append_right _ (getD_mem (by omega)))
    have hab : a.getD 0 0 ≠ b.getD 0 0 := getD_disj hnd_ab (by omega) (by omega)
    refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, hca, hcb, hab], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hcout_lt
    · exact hlt_ab _ (List.mem_append_left _ (getD_mem (by omega)))
    · exact hlt_ab _ (List.mem_append_right _ (getD_mem (by omega)))
  · simp only [IsClassical.append]
    have hpre := ttkPre_isClassical hlab hnd_ab hlt_ab
    have hrev : IsClassical N (ttkPre a b).reverse := fun g hg => hpre g (List.mem_reverse.mp hg)
    have hca : cout ≠ a.getD (a.length - 1) 0 := fun h =>
      hcout_not (h ▸ List.mem_append_left _ (getD_mem (by omega)))
    have hcb : cout ≠ b.getD (a.length - 1) 0 := fun h =>
      hcout_not (h ▸ List.mem_append_right _ (getD_mem (by omega)))
    have hab : a.getD (a.length - 1) 0 ≠ b.getD (a.length - 1) 0 :=
      getD_disj hnd_ab (by omega) (by omega)
    have htof : IsClassical N
        [(false, cout, [a.getD (a.length - 1) 0, b.getD (a.length - 1) 0])] := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, hca, hcb, hab], fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hcout_lt
      · exact hlt_ab _ (List.mem_append_left _ (getD_mem (by omega)))
      · exact hlt_ab _ (List.mem_append_right _ (getD_mem (by omega)))
    have hcnot : IsClassical N [(false, cout, [a.getD (a.length - 1) 0])] := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      refine ⟨rfl, by simp, by simp [-List.getD_eq_getElem?_getD, hca], fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hcout_lt
      · exact hlt_ab _ (List.mem_append_left _ (getD_mem (by omega)))
    exact ⟨⟨⟨hpre, htof⟩, hrev⟩, hcnot⟩

/-! ### Exact stage-by-stage semantics of TTK09 -/

private theorem ttkS2_target_mem (a : List ℕ) :
    ∀ t ≤ a.length, ∀ g ∈ ttkS2 a t, target g ∈ a := by
  intro t
  induction t with
  | zero => intro _ _ h; simp [ttkS2] at h
  | succ t ih =>
    intro ht g hg
    cases t with
    | zero => simp [ttkS2] at hg
    | succ t =>
      cases t with
      | zero => simp [ttkS2] at hg
      | succ t =>
        simp only [ttkS2, List.mem_cons] at hg
        rcases hg with rfl | h
        · exact getD_mem (by omega)
        · exact ih (by omega) g h

private theorem ttkPre_wires_mem (a b : List ℕ) (hlab : a.length = b.length) :
    ∀ g ∈ ttkPre a b, target g ∈ a ++ b ∧ ∀ q ∈ controls g, q ∈ a ++ b := by
  have h1 : ∀ t ≤ a.length, ∀ g ∈ ttkS1 a b t,
      target g ∈ a ++ b ∧ ∀ q ∈ controls g, q ∈ a ++ b := by
    intro t
    induction t with
    | zero => intro _ _ h; simp [ttkS1] at h
    | succ t ih =>
      intro ht g hg
      cases t with
      | zero => simp [ttkS1] at hg
      | succ t =>
        simp only [ttkS1, List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact ih (by omega) g h
        · refine ⟨List.mem_append_right _ (getD_mem (by omega)), fun q hq => ?_⟩
          simp only [controls_mk, List.mem_singleton] at hq; subst hq
          exact List.mem_append_left _ (getD_mem (by omega))
  have h2 : ∀ t ≤ a.length, ∀ g ∈ ttkS2 a t,
      target g ∈ a ++ b ∧ ∀ q ∈ controls g, q ∈ a ++ b := by
    intro t
    induction t with
    | zero => intro _ _ h; simp [ttkS2] at h
    | succ t ih =>
      intro ht g hg
      cases t with
      | zero => simp [ttkS2] at hg
      | succ t =>
        cases t with
        | zero => simp [ttkS2] at hg
        | succ t =>
          simp only [ttkS2, List.mem_cons] at hg
          rcases hg with rfl | h
          · refine ⟨List.mem_append_left _ (getD_mem (by omega)), fun q hq => ?_⟩
            simp only [controls_mk, List.mem_singleton] at hq; subst hq
            exact List.mem_append_left _ (getD_mem (by omega))
          · exact ih (by omega) g h
  have h3 : ∀ t ≤ a.length, ∀ g ∈ ttkS3 a b t,
      target g ∈ a ++ b ∧ ∀ q ∈ controls g, q ∈ a ++ b := by
    intro t
    induction t with
    | zero => intro _ _ h; simp [ttkS3] at h
    | succ t ih =>
      intro ht g hg
      cases t with
      | zero => simp [ttkS3] at hg
      | succ t =>
        simp only [ttkS3, List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact ih (by omega) g h
        · refine ⟨List.mem_append_left _ (getD_mem (by omega)), fun q hq => ?_⟩
          simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact List.mem_append_left _ (getD_mem (by omega))
          · exact List.mem_append_right _ (getD_mem (by omega))
  intro g hg
  simp only [ttkPre, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact h1 _ le_rfl g hg
  · exact h2 _ le_rfl g hg
  · exact h3 _ le_rfl g hg

private theorem classicalRun_ttkS1 {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) (x : Fin N → Bool) :
    ∀ t ≤ a.length,
      (∀ i < a.length, readBit (classicalRun (ttkS1 a b t) x) (a.getD i 0) =
        readBit x (a.getD i 0)) ∧
      (∀ i < a.length, readBit (classicalRun (ttkS1 a b t) x) (b.getD i 0) =
        if 1 ≤ i ∧ i < t then (readBit x (b.getD i 0) ^^ readBit x (a.getD i 0))
        else readBit x (b.getD i 0)) ∧
      (∀ q, q ∉ a ++ b → readBit (classicalRun (ttkS1 a b t) x) q = readBit x q) := by
  have hndb : b.Nodup := (List.nodup_append.mp hnd).2.1
  intro t
  induction t with
  | zero => intro _; refine ⟨fun _ _ => rfl, fun i _ => by simp [ttkS1], fun _ _ => rfl⟩
  | succ t ih =>
    intro ht
    cases t with
    | zero =>
      refine ⟨fun _ _ => rfl, fun i _ => ?_, fun _ _ => rfl⟩
      simp [ttkS1]
      omega
    | succ t =>
      obtain ⟨ha, hb, hout⟩ := ih (by omega)
      simp only [ttkS1, classicalRun_append, classicalRun_cons, classicalRun_nil]
      have hbt_lt : b.getD (t + 1) 0 < N := hlt _ (List.mem_append_right _ (getD_mem (by omega)))
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun q hq => ?_⟩
      · rw [readBit_classicalStep]
        have hne : a.getD i 0 ≠ b.getD (t + 1) 0 := getD_disj hnd hi (by omega)
        simp [-List.getD_eq_getElem?_getD, hne, ha i hi]
      · rw [readBit_classicalStep]
        by_cases hit : i = t + 1
        · subst hit
          simp only [target_mk, controls_mk, hbt_lt, and_true, decide_true, Bool.true_and,
            List.all_cons, List.all_nil, Bool.and_true, ha (t + 1) (by omega),
            hb (t + 1) (by omega)]
          have hyes : 1 ≤ t + 1 ∧ t + 1 < t + 2 := by omega
          simp [hyes]
        · have hne : b.getD i 0 ≠ b.getD (t + 1) 0 :=
            getD_ne_of_nodup hndb (by omega) (by omega) hit
          simp only [target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false,
            hb i hi]
          have hiff : (1 ≤ i ∧ i < t + 1) ↔ (1 ≤ i ∧ i < t + 2) := by omega
          rw [if_congr hiff rfl rfl]
      · rw [readBit_classicalStep]
        have hne : q ≠ b.getD (t + 1) 0 := fun h =>
          hq (h ▸ List.mem_append_right _ (getD_mem (by omega)))
        simp [-List.getD_eq_getElem?_getD, hne, hout q hq]

private theorem classicalRun_ttkS2 {N : ℕ} {a : List ℕ}
    (hnd : a.Nodup) (hlt : ∀ q ∈ a, q < N) (x : Fin N → Bool) :
    ∀ t ≤ a.length,
      (∀ i < a.length, readBit (classicalRun (ttkS2 a t) x) (a.getD i 0) =
        if 2 ≤ i ∧ i < t then (readBit x (a.getD i 0) ^^ readBit x (a.getD (i - 1) 0))
        else readBit x (a.getD i 0)) ∧
      (∀ q, q ∉ a → readBit (classicalRun (ttkS2 a t) x) q = readBit x q) := by
  intro t
  induction t generalizing x with
  | zero => intro _; exact ⟨fun _ _ => by simp [ttkS2], fun _ _ => rfl⟩
  | succ t ih =>
    intro ht
    cases t with
    | zero =>
      refine ⟨fun i _ => ?_, fun _ _ => rfl⟩
      simp [ttkS2]
      omega
    | succ t =>
      cases t with
      | zero =>
        refine ⟨fun i _ => ?_, fun _ _ => rfl⟩
        simp [ttkS2]
        omega
      | succ t =>
        set x₁ := classicalStep (false, a.getD (t + 2) 0, [a.getD (t + 1) 0]) x
        have hat_lt : a.getD (t + 2) 0 < N := hlt _ (getD_mem (by omega))
        have hx₁_eq : ∀ i < a.length, readBit x₁ (a.getD i 0) =
            if i = t + 2 then (readBit x (a.getD (t + 2) 0) ^^ readBit x (a.getD (t + 1) 0))
            else readBit x (a.getD i 0) := fun i hi => by
          rw [readBit_classicalStep]
          by_cases hit : i = t + 2
          · subst hit; simp [-List.getD_eq_getElem?_getD, hat_lt]
          · have hne : a.getD i 0 ≠ a.getD (t + 2) 0 :=
              getD_ne_of_nodup hnd hi (by omega) hit
            simp [-List.getD_eq_getElem?_getD, hne, hit]
        obtain ⟨ha, hout⟩ := ih x₁ (by omega)
        simp only [ttkS2, classicalRun_cons]
        refine ⟨fun i hi => ?_, fun q hq => ?_⟩
        · rw [ha i hi]
          by_cases hit : i = t + 2
          · subst hit
            have h0 : 2 ≤ t + 2 := by omega
            have h1 : ¬ (t + 2 < t + 1 + 1) := by omega
            have h2 : t + 2 < t + 1 + 1 + 1 := by omega
            simp only [h0, h1, h2, true_and, and_false, ↓reduceIte, hx₁_eq (t + 2) (by omega),
              show t + 2 - 1 = t + 1 by omega]
          · have hiff : (2 ≤ i ∧ i < t + 1 + 1) ↔ (2 ≤ i ∧ i < t + 1 + 1 + 1) := by omega
            rw [if_congr hiff rfl rfl]
            by_cases hcond : 2 ≤ i ∧ i < t + 1 + 1 + 1
            · have hi1 : i - 1 ≠ t + 2 := by omega
              simp only [hcond, ↓reduceIte, hx₁_eq i hi, hx₁_eq (i - 1) (by omega), hit, hi1]
            · simp only [hcond, ↓reduceIte, hx₁_eq i hi, hit]
        · rw [hout q hq, readBit_classicalStep]
          have hne : q ≠ a.getD (t + 2) 0 := fun h => hq (h ▸ getD_mem (by omega))
          simp [-List.getD_eq_getElem?_getD, hne]

/-- Exact state after `ttkPre a b`: for `A = regVal a x`, `B = regVal b x` (`k = a.length ≥ 2`),
every wire `a[i]` holds `A.testBit i ^^ carryBit A B i`, every wire `b[i]` holds
`if i = 0 then B.testBit 0 else A.testBit i ^^ B.testBit i`, and all other wires are unchanged. -/
theorem classicalRun_ttkPre {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (h2 : 2 ≤ a.length) (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N)
    (x : Fin N → Bool) :
    let A := regVal a x
    let B := regVal b x
    let y := classicalRun (ttkPre a b) x
    (∀ i < a.length, readBit y (a.getD i 0) = (A.testBit i ^^ carryBit A B i)) ∧
    (∀ i < a.length, readBit y (b.getD i 0) =
      if i = 0 then B.testBit 0 else (A.testBit i ^^ B.testBit i)) ∧
    (∀ q, q ∉ a ++ b → readBit y q = readBit x q) := by
  intro A B y
  have hnda : a.Nodup := (List.nodup_append.mp hnd).1
  have hlta : ∀ q ∈ a, q < N := fun q hq => hlt q (List.mem_append_left _ hq)
  set x₁ := classicalRun (ttkS1 a b a.length) x
  set x₂ := classicalRun (ttkS2 a a.length) x₁
  obtain ⟨h1a, h1b, h1o⟩ := classicalRun_ttkS1 hlab hnd hlt x a.length le_rfl
  obtain ⟨h2a, h2o⟩ := classicalRun_ttkS2 hnda hlta x₁ a.length le_rfl
  have h2b : ∀ i < a.length, readBit x₂ (b.getD i 0) =
      if i = 0 then B.testBit 0 else (A.testBit i ^^ B.testBit i) := fun i hi => by
    have hnot : b.getD i 0 ∉ a := fun hm =>
      (List.nodup_append.mp hnd).2.2 _ hm _ (getD_mem (by omega)) rfl
    rw [h2o _ hnot, h1b i hi, ← regVal_testBit a x i hi, ← regVal_testBit b x i (by omega)]
    dsimp only [A, B]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hcond : 1 ≤ i ∧ i < a.length := by omega
      simp [hi0, hcond, Bool.xor_comm]
  have h2a' : ∀ i < a.length, readBit x₂ (a.getD i 0) =
      if 2 ≤ i then (A.testBit i ^^ A.testBit (i - 1)) else A.testBit i := fun i hi => by
    rw [h2a i hi, h1a i hi, ← regVal_testBit a x i hi]
    dsimp only [A]
    by_cases hge : 2 ≤ i
    · have hcond : 2 ≤ i ∧ i < a.length := by omega
      rw [h1a (i - 1) (by omega), ← regVal_testBit a x (i - 1) (by omega)]
      simp [hge, hcond]
    · simp [hge]
  have h2o' : ∀ q, q ∉ a ++ b → readBit x₂ q = readBit x q := fun q hq => by
    have hna : q ∉ a := fun h => hq (List.mem_append_left _ h)
    rw [h2o q hna, h1o q hq]
  have hs3 : ∀ t ≤ a.length, 1 ≤ t →
      (∀ i < a.length, readBit (classicalRun (ttkS3 a b t) x₂) (a.getD i 0) =
        if i < t then (A.testBit i ^^ carryBit A B i)
        else if 2 ≤ i then (A.testBit i ^^ A.testBit (i - 1)) else A.testBit i) ∧
      (∀ i < a.length, readBit (classicalRun (ttkS3 a b t) x₂) (b.getD i 0) =
        if i = 0 then B.testBit 0 else (A.testBit i ^^ B.testBit i)) ∧
      (∀ q, q ∉ a ++ b → readBit (classicalRun (ttkS3 a b t) x₂) q = readBit x q) := by
    intro t
    induction t with
    | zero => intro _ h1; omega
    | succ t ih =>
      intro ht _
      cases t with
      | zero =>
        refine ⟨fun i hi => ?_, h2b, h2o'⟩
        simp only [ttkS3, classicalRun_nil, h2a' i hi]
        by_cases hi0 : i < 1
        · have hi' : i = 0 := by omega
          subst hi'; simp
        · simp [hi0]
      | succ t =>
        obtain ⟨ha, hb, ho⟩ := ih (by omega) (by omega)
        simp only [ttkS3, classicalRun_append, classicalRun_cons, classicalRun_nil]
        have hat_lt : a.getD (t + 1) 0 < N := hlta _ (getD_mem (by omega))
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun q hq => ?_⟩
        · rw [readBit_classicalStep]
          by_cases hit : i = t + 1
          · subst hit
            simp only [target_mk, controls_mk, hat_lt, and_true, decide_true, Bool.true_and,
              List.all_cons, List.all_nil, Bool.and_true, ha (t + 1) (by omega), ha t (by omega),
              hb t (by omega)]
            have hnt : ¬ (t + 1 < t + 1) := by omega
            have hlt1 : t < t + 1 := by omega
            have hlt2 : t + 1 < t + 2 := by omega
            simp only [hnt, hlt1, hlt2, ↓reduceIte, carryBit_succ, majBool]
            cases ht0 : t
            · simp only [zero_add, show ¬ (2 ≤ 1) by decide, ↓reduceIte, carryBit_zero,
                Bool.xor_false, Bool.and_false, Bool.or_false]
            · rename_i t'
              have h2le : 2 ≤ t' + 2 := by omega
              have hne0 : t' + 1 ≠ 0 := by omega
              simp only [h2le, hne0, ↓reduceIte, Nat.add_sub_cancel]
              cases A.testBit (t' + 2) <;> cases A.testBit (t' + 1) <;>
                cases B.testBit (t' + 1) <;> cases carryBit A B (t' + 1) <;> rfl
          · have hne : a.getD i 0 ≠ a.getD (t + 1) 0 :=
              getD_ne_of_nodup hnda hi (by omega) hit
            simp only [target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false,
              ha i hi]
            have hiff : i < t + 1 ↔ i < t + 2 := by omega
            rw [if_congr hiff rfl rfl]
        · rw [readBit_classicalStep]
          have hne : b.getD i 0 ≠ a.getD (t + 1) 0 :=
            Ne.symm (getD_disj hnd (by omega) (by omega))
          simp [-List.getD_eq_getElem?_getD, hne, hb i hi]
        · rw [readBit_classicalStep]
          have hne : q ≠ a.getD (t + 1) 0 := fun h =>
            hq (h ▸ List.mem_append_left _ (getD_mem (by omega)))
          simp [-List.getD_eq_getElem?_getD, hne, ho q hq]
  obtain ⟨ha, hb, ho⟩ := hs3 a.length le_rfl (by omega)
  have hy_eq : y = classicalRun (ttkS3 a b a.length) x₂ := by
    simp [y, ttkPre, classicalRun_append, x₂, x₁]
  rw [hy_eq]
  exact ⟨fun i hi => by simpa [hi] using ha i hi, hb, ho⟩

/-- **Exact semantics of `ttkCarryCodes`**: flips `cout` iff `regVal a x + regVal b x ≥ 2^k`
(where `k = a.length = b.length`), leaving every other wire untouched. -/
theorem classicalRun_ttkCarryCodes {N : ℕ} {a b : List ℕ} {cout : ℕ}
    (hlab : a.length = b.length)
    (hnd : (cout :: (a ++ b)).Nodup) (hlt : ∀ q ∈ cout :: (a ++ b), q < N)
    (x : Fin N → Bool) :
    classicalRun (ttkCarryCodes a b cout) x =
      Function.update x ⟨cout, hlt cout (List.mem_cons_self ..)⟩
        (x ⟨cout, hlt cout (List.mem_cons_self ..)⟩ ^^
          decide (2 ^ a.length ≤ regVal a x + regVal b x)) := by
  have hnd_ab : (a ++ b).Nodup := (List.nodup_cons.mp hnd).2
  have hlt_ab : ∀ q ∈ a ++ b, q < N := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
  have hcout_lt : cout < N := hlt cout (List.mem_cons_self ..)
  have hcout_not : cout ∉ a ++ b := (List.nodup_cons.mp hnd).1
  dsimp only [ttkCarryCodes]
  split_ifs with h0 h1
  · have ha0 : a = [] := List.eq_nil_of_length_eq_zero h0
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0 hb0
    simp [regVal]
  · have ha1 : ∃ a₀, a = [a₀] := List.length_eq_one_iff.mp h1
    have hb1 : ∃ b₀, b = [b₀] := List.length_eq_one_iff.mp (by omega)
    obtain ⟨a₀, rfl⟩ := ha1
    obtain ⟨b₀, rfl⟩ := hb1
    simp only [List.length_cons, regVal_cons, regVal_nil, mul_zero,
      add_zero, classicalRun_cons, classicalRun_nil, classicalStep, target_mk, controls_mk,
      hcout_lt, ↓reduceDIte, List.getD_cons_zero, List.all_cons, List.all_nil, Bool.and_true]
    congr 1
    cases readBit x a₀ <;> cases readBit x b₀ <;> rfl
  · have h2 : 2 ≤ a.length := by omega
    set k := a.length
    set A := regVal a x
    set B := regVal b x
    set pre := ttkPre a b
    have hpre_cls : IsClassical N pre := ttkPre_isClassical hlab hnd_ab hlt_ab
    have hrev_nt : ∀ u ∈ pre.reverse, target u ≠ cout := fun u hu h =>
      hcout_not (h ▸ (ttkPre_wires_mem a b hlab u (List.mem_reverse.mp hu)).1)
    have hrev_nc : ∀ u ∈ pre.reverse, cout ∉ controls u := fun u hu h =>
      hcout_not ((ttkPre_wires_mem a b hlab u (List.mem_reverse.mp hu)).2 cout h)
    obtain ⟨hpa, hpb, hpo⟩ := classicalRun_ttkPre hlab h2 hnd_ab hlt_ab x
    set y := classicalRun pre x
    have hy_cout : y ⟨cout, hcout_lt⟩ = x ⟨cout, hcout_lt⟩ := by
      have := hpo cout hcout_not
      rwa [readBit_of_lt _ hcout_lt, readBit_of_lt _ hcout_lt] at this
    have hstep1 : classicalStep (false, cout, [a.getD (k - 1) 0, b.getD (k - 1) 0]) y =
        Function.update y ⟨cout, hcout_lt⟩
          (x ⟨cout, hcout_lt⟩ ^^
            (readBit y (a.getD (k - 1) 0) && readBit y (b.getD (k - 1) 0))) := by
      simp [classicalStep, hcout_lt, hy_cout]
    simp only [classicalRun_append, classicalRun_cons, classicalRun_nil]
    rw [show classicalRun pre x = y from rfl, hstep1,
      classicalRun_update_comm hcout_lt hrev_nt hrev_nc,
      classicalRun_reverse_eq_unrun, classicalUnrun_classicalRun hpre_cls]
    have ha_last_ne : a.getD (k - 1) 0 ≠ cout := fun h =>
      hcout_not (h ▸ List.mem_append_left _ (getD_mem (by omega)))
    have ha_last_lt : a.getD (k - 1) 0 < N :=
      hlt_ab _ (List.mem_append_left _ (getD_mem (by omega)))
    have hread_last : readBit (Function.update x ⟨cout, hcout_lt⟩
        (x ⟨cout, hcout_lt⟩ ^^ (readBit y (a.getD (k - 1) 0) && readBit y (b.getD (k - 1) 0))))
        (a.getD (k - 1) 0) = A.testBit (k - 1) := by
      rw [readBit_of_lt _ ha_last_lt,
        Function.update_of_ne (fun h => ha_last_ne (congrArg Fin.val h)),
        ← readBit_of_lt x ha_last_lt, ← regVal_testBit a x (k - 1) (by omega)]
    simp only [classicalStep, target_mk, controls_mk, hcout_lt, ↓reduceDIte, List.all_cons,
      List.all_nil, Bool.and_true, hread_last, Function.update_self, Function.update_idem]
    congr 1
    have hcarry_eq : decide (2 ^ k ≤ A + B) = carryBit A B k := by
      have hAlt : A < 2 ^ k := regVal_lt a x
      have hBlt : B < 2 ^ k := by rw [hlab]; exact regVal_lt b x
      simp only [carryBit, Nat.mod_eq_of_lt hAlt, Nat.mod_eq_of_lt hBlt]
    have hpa' : readBit y (a.getD (k - 1) 0) = (A.testBit (k - 1) ^^ carryBit A B (k - 1)) :=
      hpa (k - 1) (by omega)
    have hpb' : readBit y (b.getD (k - 1) 0) =
        if k - 1 = 0 then B.testBit 0 else (A.testBit (k - 1) ^^ B.testBit (k - 1)) :=
      hpb (k - 1) (by omega)
    have hne0 : k - 1 ≠ 0 := by omega
    rw [hpa', hpb']
    simp only [hne0, ↓reduceIte]
    rw [show decide (2 ^ k ≤ A + B) = carryBit A B ((k - 1) + 1) by
      rw [hcarry_eq, show (k - 1) + 1 = k by omega], carryBit_succ, majBool]
    cases x ⟨cout, hcout_lt⟩ <;> cases A.testBit (k - 1) <;> cases B.testBit (k - 1) <;>
      cases carryBit A B (k - 1) <;> rfl

/-- **Exact semantics of `ttkAddCodes`**: preserves `a` and all wires outside `b`, and replaces
`b` with `(regVal a x + regVal b x) mod 2^k`. -/
theorem classicalRun_ttkAddCodes {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) (x : Fin N → Bool) :
    let y := classicalRun (ttkAddCodes a b) x
    regVal a y = regVal a x ∧
    regVal b y = (regVal a x + regVal b x) % 2 ^ a.length ∧
    (∀ q, q ∉ b → readBit y q = readBit x q) := by
  have hnda : a.Nodup := (List.nodup_append.mp hnd).1
  have hndb : b.Nodup := (List.nodup_append.mp hnd).2.1
  have hlta : ∀ q ∈ a, q < N := fun q hq => hlt q (List.mem_append_left _ hq)
  dsimp only [ttkAddCodes]
  split_ifs with h0 h1
  · have ha0 : a = [] := List.eq_nil_of_length_eq_zero h0
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0 hb0; simp [regVal]
  · have ha1 : ∃ a₀, a = [a₀] := List.length_eq_one_iff.mp h1
    have hb1 : ∃ b₀, b = [b₀] := List.length_eq_one_iff.mp (by omega)
    obtain ⟨a₀, rfl⟩ := ha1
    obtain ⟨b₀, rfl⟩ := hb1
    have hab : a₀ ≠ b₀ := by simpa using getD_disj hnd (i := 0) (j := 0) (by simp) (by simp)
    have hb0_lt : b₀ < N := hlt b₀ (by simp)
    refine ⟨?_, ?_, ?_⟩
    · simp [regVal, readBit_classicalStep, hab]
    · simp only [List.length_cons, List.length_nil, regVal_cons, regVal_nil, mul_zero,
        add_zero, classicalRun_cons, classicalRun_nil, List.getD_cons_zero, readBit_classicalStep,
        target_mk, controls_mk, hb0_lt, and_true, decide_true, Bool.true_and, List.all_cons,
        List.all_nil, Bool.and_true]
      cases readBit x a₀ <;> cases readBit x b₀ <;> decide
    · intro q hq
      have hqb : q ≠ b₀ := fun h => hq (by simp [h])
      simp [readBit_classicalStep, hqb]
  · have h2 : 2 ≤ a.length := by omega
    set k := a.length
    set A := regVal a x
    set B := regVal b x
    set x₃ := classicalRun (ttkPre a b) x
    obtain ⟨h3a, h3b, h3o⟩ := classicalRun_ttkPre hlab h2 hnd hlt x
    change ∀ i < k, readBit x₃ (a.getD i 0) = (A.testBit i ^^ carryBit A B i) at h3a
    change ∀ i < k, readBit x₃ (b.getD i 0) =
      if i = 0 then B.testBit 0 else (A.testBit i ^^ B.testBit i) at h3b
    change ∀ q, q ∉ a ++ b → readBit x₃ q = readBit x q at h3o
    set x₄ := classicalStep (false, b.getD (k - 1) 0, [a.getD (k - 1) 0]) x₃
    have hbk_lt : b.getD (k - 1) 0 < N := hlt _ (List.mem_append_right _ (getD_mem (by omega)))
    have h4a : ∀ i < k, readBit x₄ (a.getD i 0) = (A.testBit i ^^ carryBit A B i) := fun i hi => by
      rw [readBit_classicalStep]
      have hne : a.getD i 0 ≠ b.getD (k - 1) 0 := getD_disj hnd hi (by omega)
      simp [-List.getD_eq_getElem?_getD, hne, h3a i hi]
    have h4b : ∀ i < k, readBit x₄ (b.getD i 0) =
        if i = k - 1 then (B.testBit i ^^ carryBit A B i)
        else if i = 0 then B.testBit 0 else (A.testBit i ^^ B.testBit i) := fun i hi => by
      rw [readBit_classicalStep]
      by_cases hik : i = k - 1
      · subst hik
        have hne0 : k - 1 ≠ 0 := by omega
        simp only [target_mk, controls_mk, hbk_lt, and_true, decide_true, Bool.true_and,
          List.all_cons, List.all_nil, Bool.and_true, h3a (k - 1) (by omega),
          h3b (k - 1) (by omega), hne0, ↓reduceIte]
        cases A.testBit (k - 1) <;> cases B.testBit (k - 1) <;>
          cases carryBit A B (k - 1) <;> rfl
      · have hne : b.getD i 0 ≠ b.getD (k - 1) 0 :=
          getD_ne_of_nodup hndb (by omega) (by omega) hik
        simp [-List.getD_eq_getElem?_getD, hne, hik, h3b i hi]
    have h4o : ∀ q, q ∉ a ++ b → readBit x₄ q = readBit x q := fun q hq => by
      rw [readBit_classicalStep]
      have hne : q ≠ b.getD (k - 1) 0 := fun h =>
        hq (h ▸ List.mem_append_right _ (getD_mem (by omega)))
      simp [-List.getD_eq_getElem?_getD, hne, h3o q hq]
    -- Stage 5 induction: for `2 ≤ t ≤ k`, running `ttkS5 a b t` from state where
    -- `a[i]` holds `x_i ⊕ c_i` for `i < t` and Stage-2 value for `i ≥ t`,
    -- `b[i]` holds `(if i = 0 then y_0 else x_i ⊕ y_i)` for `i < t - 1`
    -- and `y_i ⊕ c_i` for `i ≥ t - 1`,
    -- produces `a[i]` = Stage-2 value for all `i`, `b[i]` = `(if i = 0 then y_0 else y_i ⊕ c_i)`!
    have hs5 : ∀ t ≤ k, 2 ≤ t → ∀ z : Fin N → Bool,
        (∀ i < k, readBit z (a.getD i 0) =
          if i < t then (A.testBit i ^^ carryBit A B i)
          else if 2 ≤ i then (A.testBit i ^^ A.testBit (i - 1)) else A.testBit i) →
        (∀ i < k, readBit z (b.getD i 0) =
          if t - 1 ≤ i then (B.testBit i ^^ carryBit A B i)
          else if i = 0 then B.testBit 0 else (A.testBit i ^^ B.testBit i)) →
        (∀ q, q ∉ a ++ b → readBit z q = readBit x q) →
        let z' := classicalRun (ttkS5 a b t) z
        (∀ i < k, readBit z' (a.getD i 0) =
          if 2 ≤ i then (A.testBit i ^^ A.testBit (i - 1)) else A.testBit i) ∧
        (∀ i < k, readBit z' (b.getD i 0) =
          if i = 0 then B.testBit 0 else (B.testBit i ^^ carryBit A B i)) ∧
        (∀ q, q ∉ a ++ b → readBit z' q = readBit x q) := by
      intro t
      induction t with
      | zero => intro _ h2'; omega
      | succ t ih =>
        intro ht _ z hza hzb hzo
        cases t with
        | zero => omega
        | succ t =>
          cases t with
          | zero =>
            simp only [ttkS5, classicalRun_cons, classicalRun_nil]
            have ha1_lt : a.getD 1 0 < N := hlta _ (getD_mem (by omega))
            refine ⟨fun i hi => ?_, fun i hi => ?_, fun q hq => ?_⟩
            · rw [readBit_classicalStep]
              by_cases hi1 : i = 1
              · subst hi1
                simp only [target_mk, controls_mk, ha1_lt, and_true, decide_true, Bool.true_and,
                  List.all_cons, List.all_nil, Bool.and_true, hza 1 (by omega), hza 0 (by omega),
                  hzb 0 (by omega), show (1 : ℕ) < 2 by decide, show (0 : ℕ) < 2 by decide,
                  show ¬ (2 - 1 ≤ 0) by decide, show ¬ (2 ≤ 1) by decide, ↓reduceIte,
                  carryBit_zero, Bool.xor_false]
                rw [show (1 : ℕ) = 0 + 1 from rfl, carryBit_succ, majBool]
                simp only [carryBit_zero, Bool.and_false, Bool.or_false]
                cases A.testBit 1 <;> cases A.testBit 0 <;> cases B.testBit 0 <;> rfl
              · have hne : a.getD i 0 ≠ a.getD 1 0 :=
                  getD_ne_of_nodup hnda hi (by omega) hi1
                simp only [target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false,
                  hza i hi]
                by_cases hi0 : i = 0
                · subst hi0; simp
                · have hnot : ¬ (i < 2) := by omega
                  simp [hnot]
            · rw [readBit_classicalStep]
              have hne : b.getD i 0 ≠ a.getD 1 0 :=
                Ne.symm (getD_disj hnd (by omega) (by omega))
              simp only [target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false,
                hzb i hi]
              by_cases hi0 : i = 0
              · subst hi0; simp
              · have hge : 2 - 1 ≤ i := by omega
                simp [hi0, hge]
            · rw [readBit_classicalStep]
              have hne : q ≠ a.getD 1 0 := fun h =>
                hq (h ▸ List.mem_append_left _ (getD_mem (by omega)))
              simp [-List.getD_eq_getElem?_getD, hne, hzo q hq]
          | succ t =>
            set m := t + 2
            have hat_lt : a.getD m 0 < N := hlta _ (getD_mem (by omega))
            have hbm_lt : b.getD (m - 1) 0 < N :=
              hlt _ (List.mem_append_right _ (getD_mem (by omega)))
            set z₁ := classicalStep (false, a.getD m 0, [a.getD (m - 1) 0, b.getD (m - 1) 0]) z
            set z₂ := classicalStep (false, b.getD (m - 1) 0, [a.getD (m - 1) 0]) z₁
            have hz₁a : ∀ i < k, readBit z₁ (a.getD i 0) =
                if i < m then (A.testBit i ^^ carryBit A B i)
                else if 2 ≤ i then (A.testBit i ^^ A.testBit (i - 1)) else A.testBit i :=
              fun i hi => by
              rw [readBit_classicalStep]
              by_cases him : i = m
              · subst him
                have hm2 : 2 ≤ m := by omega
                have hne0 : m - 1 ≠ 0 := by omega
                have hlt1 : m - 1 < m + 1 := by omega
                have hlt2 : m < m + 1 := by omega
                have hnm : ¬ (m < m) := by omega
                have hnb : ¬ (m + 1 - 1 ≤ m - 1) := by omega
                have hcm : carryBit A B m =
                    majBool (A.testBit (m - 1)) (B.testBit (m - 1)) (carryBit A B (m - 1)) := by
                  conv_lhs => rw [show m = (m - 1) + 1 by omega]
                  exact carryBit_succ A B (m - 1)
                simp only [target_mk, controls_mk, hat_lt, and_true, decide_true, Bool.true_and,
                  List.all_cons, List.all_nil, Bool.and_true, hza m hi, hza (m - 1) (by omega),
                  hzb (m - 1) (by omega), hlt1, hlt2, hnm, hm2, hne0, hnb, ↓reduceIte, hcm,
                  majBool]
                cases A.testBit m <;> cases A.testBit (m - 1) <;>
                  cases B.testBit (m - 1) <;> cases carryBit A B (m - 1) <;> rfl
              · have hne : a.getD i 0 ≠ a.getD m 0 :=
                  getD_ne_of_nodup hnda hi (by omega) him
                simp only [target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false,
                  hza i hi]
                have hiff : i < m + 1 ↔ i < m := by omega
                rw [if_congr hiff rfl rfl]
            have hz₁b : ∀ i < k, readBit z₁ (b.getD i 0) = readBit z (b.getD i 0) := fun i hi => by
              rw [readBit_classicalStep]
              have hne : b.getD i 0 ≠ a.getD m 0 := Ne.symm (getD_disj hnd (by omega) (by omega))
              simp [-List.getD_eq_getElem?_getD, hne]
            have hz₁o : ∀ q, q ∉ a ++ b → readBit z₁ q = readBit x q := fun q hq => by
              rw [readBit_classicalStep]
              have hne : q ≠ a.getD m 0 := fun h =>
                hq (h ▸ List.mem_append_left _ (getD_mem (by omega)))
              simp [-List.getD_eq_getElem?_getD, hne, hzo q hq]
            have hz₂a : ∀ i < k, readBit z₂ (a.getD i 0) =
                if i < m then (A.testBit i ^^ carryBit A B i)
                else if 2 ≤ i then (A.testBit i ^^ A.testBit (i - 1)) else A.testBit i :=
              fun i hi => by
              rw [readBit_classicalStep]
              have hne : a.getD i 0 ≠ b.getD (m - 1) 0 := getD_disj hnd hi (by omega)
              simp [-List.getD_eq_getElem?_getD, hne, hz₁a i hi]
            have hz₂b : ∀ i < k, readBit z₂ (b.getD i 0) =
                if m - 1 ≤ i then (B.testBit i ^^ carryBit A B i)
                else if i = 0 then B.testBit 0 else (A.testBit i ^^ B.testBit i) := fun i hi => by
              rw [readBit_classicalStep]
              by_cases him : i = m - 1
              · subst him
                have hne0 : m - 1 ≠ 0 := by omega
                have hnb : ¬ (m + 1 - 1 ≤ m - 1) := by omega
                have hlt1 : m - 1 < m := by omega
                simp only [target_mk, controls_mk, hbm_lt, and_true, decide_true, Bool.true_and,
                  List.all_cons, List.all_nil, Bool.and_true, hz₁a (m - 1) (by omega),
                  hz₁b (m - 1) (by omega), hzb (m - 1) (by omega), hlt1, hne0, hnb, le_refl,
                  ↓reduceIte]
                cases A.testBit (m - 1) <;> cases B.testBit (m - 1) <;>
                  cases carryBit A B (m - 1) <;> rfl
              · have hne : b.getD i 0 ≠ b.getD (m - 1) 0 :=
                  getD_ne_of_nodup hndb (by omega) (by omega) him
                simp only [target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false,
                  hz₁b i hi, hzb i hi]
                have hiff : (m + 1 - 1 ≤ i) ↔ m - 1 ≤ i := by omega
                rw [if_congr hiff rfl rfl]
            have hz₂o : ∀ q, q ∉ a ++ b → readBit z₂ q = readBit x q := fun q hq => by
              rw [readBit_classicalStep]
              have hne : q ≠ b.getD (m - 1) 0 := fun h =>
                hq (h ▸ List.mem_append_right _ (getD_mem (by omega)))
              simp [-List.getD_eq_getElem?_getD, hne, hz₁o q hq]
            simpa [ttkS5, classicalRun_cons, m, z₂, z₁] using
              ih (by omega) (by omega) z₂ hz₂a hz₂b hz₂o
    obtain ⟨h5a, h5b, h5o⟩ := hs5 k le_rfl h2 x₄
      (fun i hi => by rw [h4a i hi]; simp [hi])
      (fun i hi => by
        rw [h4b i hi]
        have hiff : i = k - 1 ↔ k - 1 ≤ i := by omega
        rw [if_congr hiff rfl rfl])
      h4o
    set x₅ := classicalRun (ttkS5 a b k) x₄
    -- Stage 6: `(ttkS2 a k).reverse` restores `a` to `A.testBit i` while leaving `b` unchanged.
    set x₆ := classicalRun (ttkS2 a k).reverse x₅
    have h6a : ∀ i < k, readBit x₆ (a.getD i 0) = A.testBit i := by
      -- Compare `x₅` with `classicalRun (ttkS2 a k) x` on all wires of `a`!
      have hs2_cls : IsClassical N (ttkS2 a k) := ttkS2_isClassical hnda hlta k le_rfl
      let x₀' : Fin N → Bool := fun p =>
        if p.val ∈ a then x p else x₅ p
      have hx₀'_a : ∀ i < k, readBit x₀' (a.getD i 0) = A.testBit i := fun i hi => by
        have hlt_i := hlta _ (getD_mem hi)
        rw [readBit_of_lt _ hlt_i]
        dsimp only [x₀', A]
        simp only [getD_mem hi, ↓reduceIte, ← readBit_of_lt x hlt_i, ← regVal_testBit a x i hi]
      have hx₅_eq : x₅ = classicalRun (ttkS2 a k) x₀' := by
        obtain ⟨h2a', h2o'⟩ := classicalRun_ttkS2 hnda hlta x₀' k le_rfl
        apply funext_readBit
        intro q
        by_cases hqa : q ∈ a
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqa
          have hget : a.getD i 0 = a[i] := getD_eq_getElem hi
          rw [← hget, h5a i hi, h2a' i hi, hx₀'_a i hi]
          by_cases h2i : 2 ≤ i
          · rw [hx₀'_a (i - 1) (by omega)]
            simp only [h2i, show i < k from hi, and_self, ↓reduceIte]
          · simp only [h2i, false_and, ↓reduceIte]
        · rw [h2o' q hqa]
          by_cases hql : q < N
          · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]; simp [x₀', hqa]
          · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
      have hx₆_eq : x₆ = x₀' := by
        rw [show x₆ = classicalRun (ttkS2 a k).reverse x₅ from rfl, hx₅_eq,
          classicalRun_reverse_eq_unrun, classicalUnrun_classicalRun hs2_cls]
      intro i hi
      rw [hx₆_eq, hx₀'_a i hi]
    have h6b : ∀ i < k, readBit x₆ (b.getD i 0) =
        if i = 0 then B.testBit 0 else (B.testBit i ^^ carryBit A B i) := fun i hi => by
      have hnb : ∀ g ∈ (ttkS2 a k).reverse, target g ≠ b.getD i 0 := fun g hg heq => by
        have hm := ttkS2_target_mem a k le_rfl g (List.mem_reverse.mp hg)
        exact (List.nodup_append.mp hnd).2.2 _ hm _ (getD_mem (by omega)) heq
      rw [readBit_classicalRun_of_forall_ne hnb x₅, h5b i hi]
    have h6o : ∀ q, q ∉ a ++ b → readBit x₆ q = readBit x q := fun q hq => by
      have hno : ∀ g ∈ (ttkS2 a k).reverse, target g ≠ q := fun g hg heq => by
        have hm := ttkS2_target_mem a k le_rfl g (List.mem_reverse.mp hg)
        exact hq (heq ▸ List.mem_append_left _ hm)
      rw [readBit_classicalRun_of_forall_ne hno x₅, h5o q hq]
    -- Stage 7: `ttkS1 a b k ++ [CNOT(a[0] → b[0])]`
    obtain ⟨h7a, h7b, h7o⟩ := classicalRun_ttkS1 hlab hnd hlt x₆ k le_rfl
    set x₇ := classicalRun (ttkS1 a b k) x₆
    set y := classicalStep (false, b.getD 0 0, [a.getD 0 0]) x₇
    have hb0_lt : b.getD 0 0 < N := hlt _ (List.mem_append_right _ (getD_mem (by omega)))
    have hy_a : ∀ i < k, readBit y (a.getD i 0) = A.testBit i := fun i hi => by
      rw [readBit_classicalStep]
      have hne : a.getD i 0 ≠ b.getD 0 0 := getD_disj hnd hi (by omega)
      simp [-List.getD_eq_getElem?_getD, hne, h7a i hi, h6a i hi]
    have hy_b : ∀ i < k, readBit y (b.getD i 0) = ((A + B) % 2 ^ k).testBit i := fun i hi => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, add_testBit_eq,
        readBit_classicalStep]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [target_mk, controls_mk, hb0_lt, and_true, decide_true, Bool.true_and,
          List.all_cons, List.all_nil, Bool.and_true, h7a 0 (by omega), h7b 0 (by omega),
          h6a 0 (by omega), h6b 0 (by omega), carryBit_zero, Bool.xor_false,
          show ¬ (1 ≤ 0 ∧ 0 < k) by omega, ↓reduceIte]
        exact Bool.xor_comm _ _
      · have hne : b.getD i 0 ≠ b.getD 0 0 := getD_ne_of_nodup hndb (by omega) (by omega) hi0
        have hcond : 1 ≤ i ∧ i < k := by omega
        simp only [target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false,
          h7b i hi, hcond, ↓reduceIte, h6a i hi, h6b i hi, hi0]
        cases A.testBit i <;> cases B.testBit i <;> cases carryBit A B i <;> rfl
    have hy_o : ∀ q, q ∉ b → readBit y q = readBit x q := fun q hqb => by
      by_cases hqa : q ∈ a
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqa
        have hget : a.getD i 0 = a[i] := getD_eq_getElem hi
        rw [← hget, hy_a i hi, regVal_testBit a x i hi]
      · have hqab : q ∉ a ++ b := fun h => (List.mem_append.mp h).elim hqa hqb
        rw [readBit_classicalStep]
        have hne : q ≠ b.getD 0 0 := fun h => hqb (h ▸ getD_mem (by omega))
        simp [-List.getD_eq_getElem?_getD, hne, h7o q hqab, h6o q hqab]
    have hrun_eq : classicalRun (ttkPre a b ++ [(false, b.getD (k - 1) 0, [a.getD (k - 1) 0])] ++
        ttkS5 a b k ++ (ttkS2 a k).reverse ++ ttkS1 a b k ++
        [(false, b.getD 0 0, [a.getD 0 0])]) x = y := by
      simp [y, x₇, x₆, x₅, x₄, x₃, classicalRun_append, classicalRun_cons, classicalRun_nil]
    rw [hrun_eq]
    refine ⟨?_, ?_, hy_o⟩
    · exact regVal_congr fun q hq => hy_o q fun hb' =>
        (List.nodup_append.mp hnd).2.2 q hq q hb' rfl
    · refine regVal_eq_of_testBit (by rw [← hlab]; exact Nat.mod_lt _ (Nat.two_pow_pos k))
        fun i hi => hy_b i (by omega)

/-- Exact semantics of `ttkSubCodes`: preserves `a` and all wires outside `b`, and replaces `b`
with `(regVal b x + 2^k - regVal a x) mod 2^k`. -/
theorem classicalRun_ttkSubCodes {N : ℕ} {a b : List ℕ} (hlab : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hlt : ∀ q ∈ a ++ b, q < N) (x : Fin N → Bool) :
    let y := classicalRun (ttkSubCodes a b) x
    regVal a y = regVal a x ∧
    regVal b y = (regVal b x + 2 ^ a.length - regVal a x) % 2 ^ a.length ∧
    (∀ q, q ∉ b → readBit y q = readBit x q) := by
  have hndb : b.Nodup := (List.nodup_append.mp hnd).2.1
  have hltb : ∀ q ∈ b, q < N := fun q hq => hlt q (List.mem_append_right _ hq)
  set x₁ := classicalRun (notLayerCodes b) x
  set x₂ := classicalRun (ttkAddCodes a b) x₁
  set y := classicalRun (notLayerCodes b) x₂
  have h1_out : ∀ q, q ∉ b → readBit x₁ q = readBit x q := fun q hqb => by
    by_cases hql : q < N
    · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]
      dsimp only [x₁]
      rw [classicalRun_notLayerCodes hndb hltb]; simp [hqb]
    · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
  have h1a : regVal a x₁ = regVal a x := regVal_congr fun q hq =>
    h1_out q fun hb => (List.nodup_append.mp hnd).2.2 q hq q hb rfl
  have h1b : regVal b x₁ = 2 ^ a.length - 1 - regVal b x := by
    rw [hlab]; exact regVal_notLayer hndb hltb x
  obtain ⟨_, h2b, h2o⟩ := classicalRun_ttkAddCodes hlab hnd hlt x₁
  have h3_out : ∀ q, q ∉ b → readBit y q = readBit x₂ q := fun q hqb => by
    by_cases hql : q < N
    · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]
      dsimp only [y]
      rw [classicalRun_notLayerCodes hndb hltb]; simp [hqb]
    · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
  have h3b : regVal b y = 2 ^ a.length - 1 - regVal b x₂ := by
    rw [hlab]; exact regVal_notLayer hndb hltb x₂
  have hy_eq : classicalRun (ttkSubCodes a b) x = y := by
    simp [ttkSubCodes, classicalRun_append, y, x₂, x₁]
  rw [hy_eq]
  have hyo : ∀ q, q ∉ b → readBit y q = readBit x q := fun q hqb => by
    rw [h3_out q hqb, h2o q hqb, h1_out q hqb]
  refine ⟨regVal_congr fun q hq => hyo q fun hb => (List.nodup_append.mp hnd).2.2 q hq q hb rfl,
    ?_, hyo⟩
  rw [h3b, h2b, h1a, h1b]
  set M := 2 ^ a.length
  have hA : regVal a x < M := regVal_lt a x
  have hB : regVal b x < M := by dsimp [M]; rw [hlab]; exact regVal_lt b x
  by_cases hle : regVal a x ≤ regVal b x
  · have hmod : (regVal a x + (M - 1 - regVal b x)) % M = regVal a x + (M - 1 - regVal b x) :=
      Nat.mod_eq_of_lt (by omega)
    have hmod2 : (regVal b x + M - regVal a x) % M = regVal b x - regVal a x := by
      conv_lhs => rw [show regVal b x + M - regVal a x = (regVal b x - regVal a x) + M by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hmod2]; omega
  · have hmod : (regVal a x + (M - 1 - regVal b x)) % M = regVal a x - regVal b x - 1 := by
      conv_lhs =>
        rw [show regVal a x + (M - 1 - regVal b x) = (regVal a x - regVal b x - 1) + M by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (regVal b x + M - regVal a x) % M = regVal b x + M - regVal a x :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod, hmod2]; omega


end Papers.arxiv_2309_09350
