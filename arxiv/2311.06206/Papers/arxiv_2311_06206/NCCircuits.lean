module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import CslibFrontier.Computability.Circuit.Pi
public import Mathlib.Logic.Relation

import Mathlib.Data.Nat.Log

/-!
# Boolean Circuit Combinators for `NC` Iteration and Transitive Closure

This helper module provides explicit De Morgan (fan-in-2) Boolean circuit combinators over
`Cslib.Circuits.Boolean.signature` used in Sections 5 and 7 of Vijay K. Garg and Robert P. Streit,
*Parallel Algorithms for Equilevel Predicates* (`arXiv:2311.06206`):

* `iterateCircuit`, `depth_wiring_eq_zero`, and `mem_NC_of_polylog_rounds`: sequential composition
  of `O((log n)^k)` polylog-depth parallel step circuits yields membership in
  `Cslib.Circuits.Boolean.NC (j + k)` (used for Theorem `thm:equi-independent` and
  Theorem `thm:antimono`).
* `eval_oneGate_const`, `eval_oneGate_not`, `eval_oneGate_and`, and `eval_oneGate_or`: semantic
  evaluation rules for single De Morgan Boolean gates over `Cslib.Circuits.Boolean.interpretation`.
* `orTree`: balanced binary OR tree of depth `≤ max D 1 + ⌈log₂ k⌉` and linear size.
* `boolMatSquareCircuit`, `boolMatTransClosureCircuit`, and `boolMatReflTransClosureCircuit`:
  explicit `NC 2` circuits (polynomial size `O(N³ log N)`, depth `O((log N)²)`) computing exact
  `Relation.TransGen` and `Relation.ReflTransGen` of an `N × N` Boolean adjacency matrix
  (used in Section 7 for `LLPwithRejection` and graph transitive closure `B_closure`).
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Iterate an `m`-input, `m`-output circuit `r` times sequentially using `Circuit.comp`. -/
def iterateCircuit {σ : Signature} {m : ℕ} : (r : ℕ) → Circuit σ m m → Circuit σ m m
  | 0, _ => Circuit.wiring σ id
  | r + 1, c => c.comp (iterateCircuit r c)

@[simp]
theorem eval_iterateCircuit {σ : Signature} {U : Type*} {I : Interpretation σ U} {m : ℕ}
    (r : ℕ) (c : Circuit σ m m) (x : Fin m → U) :
    (iterateCircuit r c).eval I x = (c.eval I)^[r] x := by
  induction r with
  | zero =>
    funext i
    exact congrFun (Circuit.wiring_computes (σ := σ) id I x) i
  | succ r ih =>
    rw [iterateCircuit, Circuit.eval_comp, ih, Function.iterate_succ_apply']

@[simp]
theorem size_iterateCircuit {σ : Signature} {m : ℕ} (r : ℕ) (c : Circuit σ m m) :
    (iterateCircuit r c).size = r * c.size := by
  induction r with
  | zero => simp [iterateCircuit, Circuit.wiring]
  | succ r ih =>
    rw [iterateCircuit, Circuit.size_comp, ih, Nat.succ_mul]

/-- A pure wiring circuit has depth `0`. -/
theorem depth_wiring_eq_zero {σ : Signature} {n m : ℕ} (select : Fin m → Fin n) :
    (Circuit.wiring σ select).depth = 0 :=
  Nat.eq_zero_of_le_zero ((Circuit.wiring σ select).depth_le_size.trans_eq rfl)

/-- Evaluating a single constant Boolean gate returns that constant. -/
theorem eval_oneGate_const {n : ℕ} (b : Bool) (w : Fin 0 → Fin n) (x : Fin n → Bool) :
    (Circuit.oneGate (σ := signature) (.const b) w).eval interpretation x 0 = b := by
  rw [Circuit.eval_oneGate]
  rfl

/-- Evaluating a single Boolean NOT gate negates its input wire. -/
theorem eval_oneGate_not {n : ℕ} (w : Fin 1 → Fin n) (x : Fin n → Bool) :
    (Circuit.oneGate (σ := signature) .not w).eval interpretation x 0 = !(x (w 0)) := by
  rw [Circuit.eval_oneGate]
  rfl

/-- Evaluating a single Boolean AND gate conjoins its two input wires. -/
theorem eval_oneGate_and {n : ℕ} (w : Fin 2 → Fin n) (x : Fin n → Bool) :
    (Circuit.oneGate (σ := signature) .and w).eval interpretation x 0 =
      (x (w 0) && x (w 1)) := by
  rw [Circuit.eval_oneGate]
  rfl

/-- Evaluating a single Boolean OR gate disjoins its two input wires. -/
theorem eval_oneGate_or {n : ℕ} (w : Fin 2 → Fin n) (x : Fin n → Bool) :
    (Circuit.oneGate (σ := signature) .or w).eval interpretation x 0 =
      (x (w 0) || x (w 1)) := by
  rw [Circuit.eval_oneGate]
  rfl

/-- Iterating a circuit `r` times multiplies its depth by at most `r`. -/
theorem depth_iterateCircuit_le {σ : Signature} {m : ℕ} (r : ℕ) (c : Circuit σ m m) :
    (iterateCircuit r c).depth ≤ r * c.depth := by
  induction r with
  | zero =>
    rw [iterateCircuit, depth_wiring_eq_zero]
    exact Nat.zero_le _
  | succ r ih =>
    calc (iterateCircuit (r + 1) c).depth
        ≤ c.depth + (iterateCircuit r c).depth := Circuit.depth_comp_le c _
      _ ≤ c.depth + r * c.depth := Nat.add_le_add_left ih _
      _ = (r + 1) * c.depth := by ring

/-- **General `NC` Iteration Theorem**: if a language `L : Language Bool` is decided at each
input length `n` by initializing state via `initC n`, iterating `stepC n` (carrying input `x`) for
`rounds n ≤ c_r * (⌊log₂ n⌋ + 1)^k` rounds, and extracting 1 output bit via `outC n`, with
polynomial sizes and depth `O((⌊log₂ n⌋ + 1)^j)`, then `L ∈ NC (j + k)`. -/
theorem mem_NC_of_polylog_rounds {L : Language Bool} {j k : ℕ}
    (w : ℕ → ℕ)
    (initC : ∀ n, Circuit signature n (w n))
    (stepC : ∀ n, Circuit signature (n + w n) (w n))
    (outC : ∀ n, Circuit signature (n + w n) 1)
    (rounds : ℕ → ℕ)
    (sInit sStep sOut : ℕ → ℕ)
    (hsInit : PolynomiallyBounded sInit)
    (hsStep : PolynomiallyBounded sStep)
    (hsOut : PolynomiallyBounded sOut)
    (dInit dStep dOut cRounds : ℕ)
    (hsizeInit : ∀ n, (initC n).size ≤ sInit n)
    (hsizeStep : ∀ n, (stepC n).size ≤ sStep n)
    (hsizeOut : ∀ n, (outC n).size ≤ sOut n)
    (hdepthInit : ∀ n, (initC n).depth ≤ dInit * (Nat.log 2 n + 1) ^ j)
    (hdepthStep : ∀ n, (stepC n).depth ≤ dStep * (Nat.log 2 n + 1) ^ j)
    (hdepthOut : ∀ n, (outC n).depth ≤ dOut * (Nat.log 2 n + 1) ^ j)
    (hrounds : ∀ n, rounds n ≤ cRounds * (Nat.log 2 n + 1) ^ k)
    (hcorrect : ∀ (n : ℕ) (x : Fin n → Bool),
      let stepFn : (Fin (n + w n) → Bool) → (Fin (n + w n) → Bool) := fun y =>
        Fin.append (y ∘ Fin.castAdd (w n)) ((stepC n).eval interpretation y)
      (outC n).eval interpretation (stepFn^[rounds n]
        (Fin.append x ((initC n).eval interpretation x))) 0 = L.slice n x) :
    L ∈ NC (j + k) := by
  let sTotal : ℕ → ℕ := fun n =>
    sInit n + (cRounds * (Nat.log 2 n + 1) ^ k) * sStep n + sOut n
  have hsLog : PolynomiallyBounded (fun n => Nat.log 2 n + 1) := by
    refine PolynomiallyBounded.of_forall_le 1 1 fun n => ?_
    have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    simp only [pow_one, one_mul]
    omega
  have hsRounds : PolynomiallyBounded (fun n => cRounds * (Nat.log 2 n + 1) ^ k) :=
    (PolynomiallyBounded.const cRounds).mul (hsLog.pow k)
  have hsTotal : PolynomiallyBounded sTotal :=
    (hsInit.add (hsRounds.mul hsStep)).add hsOut
  refine ⟨dOut + cRounds * dStep + dInit, sTotal, hsTotal, fun n => ?_⟩
  let initWithInput : Circuit signature n (n + w n) :=
    (Circuit.wiring signature id).append (initC n)
  let stepWithInput : Circuit signature (n + w n) (n + w n) :=
    (Circuit.wiring signature (Fin.castAdd (w n))).append (stepC n)
  let fullC : Circuit signature n 1 :=
    (outC n).comp ((iterateCircuit (rounds n) stepWithInput).comp initWithInput)
  refine ⟨fullC, ?_, ?_, ?_⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0]
    dsimp only [fullC]
    rw [Circuit.eval_comp, Circuit.eval_comp, eval_iterateCircuit]
    have hinit_eval : initWithInput.eval interpretation x =
        Fin.append x ((initC n).eval interpretation x) := by
      dsimp only [initWithInput]
      rw [Circuit.eval_append, Circuit.wiring_computes]
      rfl
    have hstep_eval : stepWithInput.eval interpretation =
        fun y => Fin.append (y ∘ Fin.castAdd (w n)) ((stepC n).eval interpretation y) := by
      funext y
      dsimp only [stepWithInput]
      rw [Circuit.eval_append, Circuit.wiring_computes]
    rw [hinit_eval, hstep_eval]
    exact hcorrect n x
  · have hstep_d : stepWithInput.depth ≤ (stepC n).depth := by
      refine (Circuit.depth_append_le _ _).trans ?_
      rw [depth_wiring_eq_zero, Nat.zero_max]
    have hinit_d : initWithInput.depth ≤ (initC n).depth := by
      refine (Circuit.depth_append_le _ _).trans ?_
      rw [depth_wiring_eq_zero, Nat.zero_max]
    have hpow_le : (Nat.log 2 n + 1) ^ j ≤ (Nat.log 2 n + 1) ^ (j + k) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right j k)
    have h1 : (outC n).depth ≤ dOut * (Nat.log 2 n + 1) ^ (j + k) :=
      (hdepthOut n).trans (Nat.mul_le_mul_left dOut hpow_le)
    have h2 : (initC n).depth ≤ dInit * (Nat.log 2 n + 1) ^ (j + k) :=
      (hdepthInit n).trans (Nat.mul_le_mul_left dInit hpow_le)
    have h3 : rounds n * (stepC n).depth ≤ cRounds * dStep * (Nat.log 2 n + 1) ^ (j + k) := by
      calc rounds n * (stepC n).depth
          ≤ (cRounds * (Nat.log 2 n + 1) ^ k) * (dStep * (Nat.log 2 n + 1) ^ j) :=
            Nat.mul_le_mul (hrounds n) (hdepthStep n)
        _ = cRounds * dStep * ((Nat.log 2 n + 1) ^ j * (Nat.log 2 n + 1) ^ k) := by ring
        _ = cRounds * dStep * (Nat.log 2 n + 1) ^ (j + k) := by rw [← pow_add]
    calc fullC.depth
        ≤ (outC n).depth + ((iterateCircuit (rounds n) stepWithInput).comp initWithInput).depth :=
          Circuit.depth_comp_le _ _
      _ ≤ (outC n).depth +
            ((iterateCircuit (rounds n) stepWithInput).depth + initWithInput.depth) :=
          Nat.add_le_add_left (Circuit.depth_comp_le _ _) _
      _ ≤ (outC n).depth + (rounds n * stepWithInput.depth + (initC n).depth) :=
          Nat.add_le_add_left (Nat.add_le_add (depth_iterateCircuit_le _ _) hinit_d) _
      _ ≤ (outC n).depth + (rounds n * (stepC n).depth + (initC n).depth) :=
          Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hstep_d) _) _
      _ ≤ dOut * (Nat.log 2 n + 1) ^ (j + k) +
            (cRounds * dStep * (Nat.log 2 n + 1) ^ (j + k) +
              dInit * (Nat.log 2 n + 1) ^ (j + k)) :=
          Nat.add_le_add h1 (Nat.add_le_add h3 h2)
      _ = (dOut + cRounds * dStep + dInit) * (Nat.log 2 n + 1) ^ (j + k) := by ring
  · have hinit_s : initWithInput.size = (initC n).size := by
      simp [initWithInput, Circuit.wiring]
    have hstep_s : stepWithInput.size = (stepC n).size := by
      simp [stepWithInput, Circuit.wiring]
    have hfull_s : fullC.size = (initC n).size + rounds n * (stepC n).size + (outC n).size := by
      simp [fullC, hinit_s, hstep_s]
    rw [hfull_s]
    exact Nat.add_le_add
      (Nat.add_le_add (hsizeInit n) (Nat.mul_le_mul (hrounds n) (hsizeStep n)))
      (hsizeOut n)

/-- Balanced binary OR tree on `2^h` single-output Boolean circuits. -/
def orTreePow {m : ℕ} : (h : ℕ) → (Fin (2 ^ h) → Circuit signature m 1) → Circuit signature m 1
  | 0, cs => cs ⟨0, by norm_num⟩
  | h + 1, cs =>
    let left : Fin (2 ^ h) → Circuit signature m 1 := fun i =>
      cs ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ h))⟩
    let right : Fin (2 ^ h) → Circuit signature m 1 := fun i =>
      cs ⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩
    (Circuit.oneGate (σ := signature) .or id).comp ((orTreePow h left).append (orTreePow h right))

theorem eval_orTreePow {m : ℕ} (h : ℕ) (cs : Fin (2 ^ h) → Circuit signature m 1)
    (x : Fin m → Bool) :
    (orTreePow h cs).eval interpretation x 0 = true ↔
      ∃ i : Fin (2 ^ h), (cs i).eval interpretation x 0 = true := by
  induction h with
  | zero =>
    simp only [orTreePow]
    constructor
    · intro h0; exact ⟨⟨0, by norm_num⟩, h0⟩
    · rintro ⟨i, hi⟩
      have hi0 : i = ⟨0, by norm_num⟩ := Fin.ext (by omega)
      exact hi0 ▸ hi
  | succ h ih =>
    dsimp only [orTreePow]
    rw [Circuit.eval_comp, Circuit.eval_oneGate]
    change (((orTreePow h _).append (orTreePow h _)).eval interpretation x 0 ||
        ((orTreePow h _).append (orTreePow h _)).eval interpretation x 1) = true ↔ _
    rw [Circuit.eval_append]
    let left : Fin (2 ^ h) → Circuit signature m 1 := fun i =>
      cs ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ h))⟩
    let right : Fin (2 ^ h) → Circuit signature m 1 := fun i =>
      cs ⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩
    have h0 : Fin.append ((orTreePow h left).eval interpretation x)
        ((orTreePow h right).eval interpretation x) 0 =
        (orTreePow h left).eval interpretation x 0 :=
      Fin.append_left _ _ 0
    have h1 : Fin.append ((orTreePow h left).eval interpretation x)
        ((orTreePow h right).eval interpretation x) 1 =
        (orTreePow h right).eval interpretation x 0 :=
      Fin.append_right _ _ 0
    change (Fin.append ((orTreePow h left).eval interpretation x)
        ((orTreePow h right).eval interpretation x) 0 ||
      Fin.append ((orTreePow h left).eval interpretation x)
        ((orTreePow h right).eval interpretation x) 1) = true ↔ _
    rw [h0, h1, Bool.or_eq_true, ih left, ih right]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ h))⟩, hi⟩
      · exact ⟨⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩, hi⟩
    · rintro ⟨⟨k, hk⟩, hval⟩
      by_cases hlt : k < 2 ^ h
      · exact Or.inl ⟨⟨k, hlt⟩, hval⟩
      · refine Or.inr ⟨⟨k - 2 ^ h, by rw [pow_succ] at hk; omega⟩, ?_⟩
        have heq : 2 ^ h + (k - 2 ^ h) = k := by omega
        simpa [right, heq] using hval

theorem size_orTreePow_le {m : ℕ} (h : ℕ) (cs : Fin (2 ^ h) → Circuit signature m 1) {S : ℕ}
    (hS : ∀ i, (cs i).size ≤ S) :
    (orTreePow h cs).size + 1 ≤ 2 ^ h * (S + 1) := by
  induction h with
  | zero =>
    dsimp only [orTreePow]
    have h0 := hS ⟨0, by norm_num⟩
    simp only [pow_zero, one_mul]
    omega
  | succ h ih =>
    dsimp only [orTreePow]
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_oneGate]
    have hL := ih (fun i : Fin (2 ^ h) =>
      cs ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ h))⟩)
      (fun i => hS _)
    have hR := ih (fun i : Fin (2 ^ h) =>
      cs ⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩) (fun i => hS _)
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
    nlinarith

theorem depth_orTreePow_le {m : ℕ} (h : ℕ) (cs : Fin (2 ^ h) → Circuit signature m 1) {D : ℕ}
    (hD : ∀ i, (cs i).depth ≤ D) :
    (orTreePow h cs).depth ≤ D + h := by
  induction h with
  | zero =>
    dsimp only [orTreePow]
    simpa using hD ⟨0, by norm_num⟩
  | succ h ih =>
    dsimp only [orTreePow]
    let left : Fin (2 ^ h) → Circuit signature m 1 := fun i =>
      cs ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ h))⟩
    let right : Fin (2 ^ h) → Circuit signature m 1 := fun i =>
      cs ⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩
    have hL : (orTreePow h left).depth ≤ D + h := ih left (fun i => hD _)
    have hR : (orTreePow h right).depth ≤ D + h := ih right (fun i => hD _)
    calc ((Circuit.oneGate (σ := signature) .or id).comp
            ((orTreePow h left).append (orTreePow h right))).depth
        ≤ (Circuit.oneGate (σ := signature) .or id).depth +
            ((orTreePow h left).append (orTreePow h right)).depth := Circuit.depth_comp_le _ _
      _ ≤ 1 + max (orTreePow h left).depth (orTreePow h right).depth := by
          rw [Circuit.depth_oneGate]
          exact Nat.add_le_add_left (Circuit.depth_append_le _ _) 1
      _ ≤ 1 + (D + h) := Nat.add_le_add_left (max_le hL hR) 1
      _ = D + (h + 1) := by omega

/-- Balanced binary OR tree on `k` single-output Boolean circuits (depth `≤ max D 1 + ⌈log₂ k⌉`). -/
def orTree {m : ℕ} (k : ℕ) (cs : Fin k → Circuit signature m 1) : Circuit signature m 1 :=
  orTreePow (Nat.clog 2 k) fun i =>
    if h : i.val < k then cs ⟨i.val, h⟩
    else Circuit.oneGate (σ := signature) (.const false) Fin.elim0

theorem eval_orTree {m : ℕ} (k : ℕ) (cs : Fin k → Circuit signature m 1) (x : Fin m → Bool) :
    (orTree k cs).eval interpretation x 0 = true ↔
      ∃ i : Fin k, (cs i).eval interpretation x 0 = true := by
  unfold orTree
  rw [eval_orTreePow]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hlt
    · exact ⟨⟨i.val, hlt⟩, hi⟩
    · rw [eval_oneGate_const] at hi
      exact absurd hi (by decide)
  · rintro ⟨i, hi⟩
    have hlt : i.val < 2 ^ Nat.clog 2 k := lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by omega) k)
    refine ⟨⟨i.val, hlt⟩, ?_⟩
    simp only [i.isLt, ↓reduceDIte]
    exact hi

theorem size_orTree_le {m : ℕ} (k : ℕ) (cs : Fin k → Circuit signature m 1) {S : ℕ}
    (hS : ∀ i, (cs i).size ≤ S) :
    (orTree k cs).size ≤ (2 * k + 1) * (S + 2) := by
  unfold orTree
  have hbound : ∀ i : Fin (2 ^ Nat.clog 2 k),
      (if h : i.val < k then cs ⟨i.val, h⟩
        else Circuit.oneGate (σ := signature) (.const false) Fin.elim0).size ≤ S + 1 := by
    intro i
    split_ifs with h
    · exact (hS _).trans (Nat.le_succ S)
    · simp only [Circuit.size_oneGate]; omega
  have h1 := size_orTreePow_le (Nat.clog 2 k) _ hbound
  have hpow : 2 ^ Nat.clog 2 k ≤ 2 * k + 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hclog : Nat.clog 2 k ≤ Nat.log 2 k + 1 :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2
          (Nat.lt_pow_succ_log_self (by omega) k).le
      calc 2 ^ Nat.clog 2 k ≤ 2 ^ (Nat.log 2 k + 1) :=
            Nat.pow_le_pow_right (by omega) hclog
        _ = 2 * 2 ^ Nat.log 2 k := by rw [pow_succ, mul_comm]
        _ ≤ 2 * k := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
        _ ≤ 2 * k + 1 := Nat.le_succ _
  calc (orTreePow (Nat.clog 2 k) _).size
      ≤ 2 ^ Nat.clog 2 k * (S + 1 + 1) := Nat.le_of_succ_le h1
    _ ≤ (2 * k + 1) * (S + 2) := Nat.mul_le_mul_right _ hpow

theorem depth_orTree_le {m : ℕ} (k : ℕ) (cs : Fin k → Circuit signature m 1) {D : ℕ}
    (hD : ∀ i, (cs i).depth ≤ D) :
    (orTree k cs).depth ≤ max D 1 + Nat.clog 2 k := by
  unfold orTree
  refine depth_orTreePow_le (Nat.clog 2 k) _ fun i => ?_
  split_ifs with h
  · exact (hD _).trans (le_max_left D 1)
  · rw [Circuit.depth_oneGate]; exact le_max_right D 1

/-- Flat index `(i, j) ↦ i * N + j` for `N × N` Boolean matrices. -/
@[expose] def matIdx {N : ℕ} (i j : Fin N) : Fin (N * N) :=
  ⟨i.val * N + j.val, by
    calc i.val * N + j.val < i.val * N + N := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N i.isLt⟩

/-- Decode a flat matrix index `idx : Fin (N * N)` back to `(row, col) : Fin N × Fin N`. -/
@[expose] def matUnidx {N : ℕ} (idx : Fin (N * N)) : Fin N × Fin N :=
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd idx.isLt (by simp)
    · exact h
  (⟨idx.val / N, Nat.div_lt_of_lt_mul idx.isLt⟩, ⟨idx.val % N, Nat.mod_lt _ hN⟩)

@[simp]
theorem matUnidx_matIdx {N : ℕ} (i j : Fin N) : matUnidx (matIdx i j) = (i, j) := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (i.val * N + j.val) / N = i.val
    rw [mul_comm i.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · change (i.val * N + j.val) % N = j.val
    exact Nat.mul_add_mod_of_lt j.isLt

@[simp]
theorem matIdx_matUnidx {N : ℕ} (idx : Fin (N * N)) :
    matIdx (matUnidx idx).1 (matUnidx idx).2 = idx := by
  apply Fin.ext
  change idx.val / N * N + idx.val % N = idx.val
  rw [mul_comm]
  exact Nat.div_add_mod idx.val N

/-- Boolean matrix squaring step circuit computing `M ∨ M²` on an `N × N` Boolean matrix in depth
`O(log N)` and size `O(N³)`. -/
def boolMatSquareCircuit (N : ℕ) : Circuit signature (N * N) (N * N) :=
  Circuit.pi fun idx =>
    let p := matUnidx idx
    let edgeWire : Circuit signature (N * N) 1 :=
      Circuit.wiring signature (fun _ : Fin 1 => matIdx p.1 p.2)
    let paths : Circuit signature (N * N) 1 :=
      orTree N fun k =>
        Circuit.oneGate (σ := signature) .and fun a =>
          if a = 0 then matIdx p.1 k else matIdx k p.2
    (Circuit.oneGate (σ := signature) .or id).comp (edgeWire.append paths)

theorem eval_boolMatSquareCircuit (N : ℕ) (M : Fin (N * N) → Bool) (i j : Fin N) :
    (boolMatSquareCircuit N).eval interpretation M (matIdx i j) = true ↔
      M (matIdx i j) = true ∨ ∃ k : Fin N, M (matIdx i k) = true ∧ M (matIdx k j) = true := by
  unfold boolMatSquareCircuit
  rw [Circuit.eval_pi]
  dsimp only
  rw [matUnidx_matIdx, Circuit.eval_comp, Circuit.eval_oneGate]
  change ((Circuit.wiring signature (fun _ : Fin 1 => matIdx i j)).append _).eval
      interpretation M 0 ||
    ((Circuit.wiring signature (fun _ : Fin 1 => matIdx i j)).append _).eval
      interpretation M 1 = true ↔ _
  rw [Circuit.eval_append]
  have h0 : Fin.append ((Circuit.wiring signature (fun _ : Fin 1 => matIdx i j)).eval
      interpretation M)
      ((orTree N fun k => Circuit.oneGate (σ := signature) .and fun a =>
        if a = 0 then matIdx i k else matIdx k j).eval interpretation M) (0 : Fin 2) =
      M (matIdx i j) :=
    (Fin.append_left _ _ 0).trans (congrFun (Circuit.wiring_computes _ interpretation M) 0)
  have h1 : Fin.append ((Circuit.wiring signature (fun _ : Fin 1 => matIdx i j)).eval
      interpretation M)
      ((orTree N fun k => Circuit.oneGate (σ := signature) .and fun a =>
        if a = 0 then matIdx i k else matIdx k j).eval interpretation M) (1 : Fin 2) =
      (orTree N fun k => Circuit.oneGate (σ := signature) .and fun a =>
        if a = 0 then matIdx i k else matIdx k j).eval interpretation M 0 :=
    Fin.append_right _ _ 0
  rw [h0, h1, Bool.or_eq_true]
  simp only [eval_orTree, eval_oneGate_and, Fin.isValue, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, Bool.and_eq_true, decide_eq_true_eq]

theorem size_boolMatSquareCircuit_le (N : ℕ) :
    (boolMatSquareCircuit N).size ≤ N * N * (3 * (2 * N + 1) + 1) := by
  unfold boolMatSquareCircuit
  rw [Circuit.size_pi]
  have hcell : ∀ idx : Fin (N * N),
      ((Circuit.oneGate (σ := signature) .or id).comp
        ((Circuit.wiring signature
          (fun _ : Fin 1 => matIdx (matUnidx idx).1 (matUnidx idx).2)).append
          (orTree N fun k => Circuit.oneGate (σ := signature) .and fun a =>
            if a = 0 then matIdx (matUnidx idx).1 k else matIdx k (matUnidx idx).2))).size ≤
        3 * (2 * N + 1) + 1 := by
    intro idx
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_oneGate]
    have hw : (Circuit.wiring signature
        (fun _ : Fin 1 => matIdx (matUnidx idx).1 (matUnidx idx).2)).size = 0 := rfl
    have hor : (orTree N fun k => Circuit.oneGate (σ := signature) .and fun a =>
        if a = 0 then matIdx (matUnidx idx).1 k else matIdx k (matUnidx idx).2).size ≤
        (2 * N + 1) * (1 + 2) :=
      size_orTree_le N _ fun _ => by simp
    omega
  calc ∑ idx : Fin (N * N), _ ≤ ∑ _idx : Fin (N * N), (3 * (2 * N + 1) + 1) :=
        Finset.sum_le_sum fun idx _ => hcell idx
    _ = N * N * (3 * (2 * N + 1) + 1) := by simp

theorem depth_boolMatSquareCircuit_le (N : ℕ) :
    (boolMatSquareCircuit N).depth ≤ Nat.clog 2 N + 2 := by
  unfold boolMatSquareCircuit
  refine Circuit.depth_pi_le _ fun idx => ?_
  have hor : (orTree N fun k => Circuit.oneGate (σ := signature) .and fun a =>
      if a = 0 then matIdx (matUnidx idx).1 k else matIdx k (matUnidx idx).2).depth ≤
      1 + Nat.clog 2 N := by
    simpa using depth_orTree_le N (D := 1) _ fun _ => by simp
  calc ((Circuit.oneGate (σ := signature) .or id).comp _).depth
      ≤ (Circuit.oneGate (σ := signature) .or id).depth +
          ((Circuit.wiring signature _).append _).depth := Circuit.depth_comp_le _ _
    _ ≤ 1 + max (Circuit.wiring signature _).depth (orTree N _).depth := by
        rw [Circuit.depth_oneGate]
        exact Nat.add_le_add_left (Circuit.depth_append_le _ _) 1
    _ ≤ 1 + (1 + Nat.clog 2 N) := by
        rw [depth_wiring_eq_zero, Nat.zero_max]
        exact Nat.add_le_add_left hor 1
    _ = Nat.clog 2 N + 2 := by omega

private def HasPathLe {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, _, _ => False
  | k + 1, a, b => R a b ∨ ∃ c, R a c ∧ HasPathLe R k c b

private theorem hasPathLe_mono {α : Type*} {R : α → α → Prop} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) {a b : α} (h : HasPathLe R k₁ a b) : HasPathLe R k₂ a b := by
  induction k₁ generalizing k₂ a with
  | zero => exact h.elim
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      rcases h with hab | ⟨c, hac, hcb⟩
      · exact Or.inl hab
      · exact Or.inr ⟨c, hac, ih (by omega) hcb⟩

private theorem hasPathLe_trans {α : Type*} {R : α → α → Prop} {k₁ k₂ : ℕ} {a b c : α}
    (h1 : HasPathLe R k₁ a b) (h2 : HasPathLe R k₂ b c) : HasPathLe R (k₁ + k₂) a c := by
  induction k₁ generalizing a with
  | zero => exact h1.elim
  | succ k₁ ih =>
    rw [Nat.succ_add]
    rcases h1 with hab | ⟨d, had, hdb⟩
    · exact Or.inr ⟨b, hab, hasPathLe_mono (Nat.le_add_left k₂ k₁) h2⟩
    · exact Or.inr ⟨d, had, ih hdb⟩

private theorem hasPathLe_split {α : Type*} {R : α → α → Prop} {k : ℕ} {a b : α}
    (h : HasPathLe R (2 * k) a b) :
    HasPathLe R k a b ∨ ∃ c, HasPathLe R k a c ∧ HasPathLe R k c b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h.elim
  · have haux : ∀ m, 1 ≤ m → ∀ n a b, HasPathLe R (m + n) a b →
        HasPathLe R m a b ∨ ∃ c, HasPathLe R m a c ∧ HasPathLe R n c b := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        intro n a b hmn
        rw [Nat.succ_add] at hmn
        rcases hmn with hab | ⟨d, had, hdb⟩
        · exact Or.inl (Or.inl hab)
        · rcases Nat.eq_zero_or_pos m with rfl | hm'
          · exact Or.inr ⟨d, Or.inl had, by simpa using hdb⟩
          · rcases ih hm' n d b hdb with h1 | ⟨c, h1, h2⟩
            · exact Or.inl (Or.inr ⟨d, had, h1⟩)
            · exact Or.inr ⟨c, Or.inr ⟨d, had, h1⟩, h2⟩
    rw [two_mul] at h
    exact haux k hk k a b h

private theorem hasPathLe_imp_transGen {α : Type*} {R : α → α → Prop} {k : ℕ} {a b : α}
    (h : HasPathLe R k a b) : Relation.TransGen R a b := by
  induction k generalizing a with
  | zero => exact h.elim
  | succ k ih =>
    rcases h with hab | ⟨c, hac, hcb⟩
    · exact Relation.TransGen.single hab
    · exact Relation.TransGen.head hac (ih hcb)

private theorem transGen_iff_hasPathLe_card {N : ℕ} (R : Fin N → Fin N → Prop) (a b : Fin N) :
    Relation.TransGen R a b ↔ HasPathLe R N a b := by
  classical
  constructor
  · intro h
    let S : ℕ → Finset (Fin N) := fun k => Finset.univ.filter fun x => HasPathLe R k a x
    have hmono : ∀ k, S k ⊆ S (k + 1) := by
      intro k x hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hasPathLe_mono (Nat.le_succ k) (Finset.mem_filter.1 hx).2⟩
    have hex1 : ∃ c, R a c := by
      induction h with
      | single hab => exact ⟨_, hab⟩
      | tail _ _ ih => exact ih
    have hstab : ∃ k, 1 ≤ k ∧ k ≤ N ∧ S k = S (k + 1) := by
      by_contra hno
      push Not at hno
      have hcard : ∀ k, k ≤ N + 1 → k ≤ (S k).card := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hle
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · obtain ⟨c, hac⟩ := hex1
            exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl hac⟩⟩
          · have hlt : S k ⊂ S (k + 1) :=
              Finset.ssubset_iff_subset_ne.2 ⟨hmono k, hno k hkpos (by omega)⟩
            have h1 := Finset.card_lt_card hlt
            have h2 := ih (by omega)
            omega
      have hbad := hcard (N + 1) le_rfl
      have hleN : (S (N + 1)).card ≤ N := by simpa using Finset.card_le_univ (S (N + 1))
      omega
    obtain ⟨k, hk1, hkN, heq⟩ := hstab
    have hclosed : ∀ x y, HasPathLe R k a x → R x y → HasPathLe R k a y := by
      intro x y hx hxy
      have hy : y ∈ S (k + 1) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hasPathLe_trans hx (Or.inl hxy)⟩
      rw [← heq] at hy
      exact (Finset.mem_filter.1 hy).2
    have hreach_k : ∀ y, Relation.TransGen R a y → HasPathLe R k a y := by
      intro y hy
      induction hy with
      | single hay => exact hasPathLe_mono hk1 (Or.inl hay)
      | tail _ hxy ih => exact hclosed _ _ ih hxy
    exact hasPathLe_mono hkN (hreach_k b h)
  · exact hasPathLe_imp_transGen

/-- Boolean matrix transitive closure circuit (`M⁺`) by `⌈log₂ N⌉` repeated squarings (`NC 2`). -/
def boolMatTransClosureCircuit (N : ℕ) : Circuit signature (N * N) (N * N) :=
  iterateCircuit (Nat.clog 2 N) (boolMatSquareCircuit N)

theorem eval_boolMatTransClosureCircuit (N : ℕ) (M : Fin (N * N) → Bool) (i j : Fin N) :
    (boolMatTransClosureCircuit N).eval interpretation M (matIdx i j) = true ↔
      Relation.TransGen (fun u v : Fin N => M (matIdx u v) = true) i j := by
  have hiter : ∀ r a b,
      (((boolMatSquareCircuit N).eval interpretation)^[r] M) (matIdx a b) = true ↔
        HasPathLe (fun u v : Fin N => M (matIdx u v) = true) (2 ^ r) a b := by
    intro r
    induction r with
    | zero =>
      intro a b
      simp [HasPathLe]
    | succ r ih =>
      intro a b
      rw [Function.iterate_succ_apply', eval_boolMatSquareCircuit]
      simp only [ih]
      rw [pow_succ, mul_comm]
      constructor
      · rintro (h | ⟨c, h1, h2⟩)
        · exact hasPathLe_mono (by omega) h
        · rw [two_mul]; exact hasPathLe_trans h1 h2
      · intro h
        exact hasPathLe_split h
  unfold boolMatTransClosureCircuit
  rw [eval_iterateCircuit, hiter]
  constructor
  · exact hasPathLe_imp_transGen
  · intro h
    exact hasPathLe_mono (Nat.le_pow_clog (by omega) N)
      ((transGen_iff_hasPathLe_card _ i j).1 h)

theorem size_boolMatTransClosureCircuit_le (N : ℕ) :
    (boolMatTransClosureCircuit N).size ≤ Nat.clog 2 N * (N * N * (3 * (2 * N + 1) + 1)) := by
  unfold boolMatTransClosureCircuit
  rw [size_iterateCircuit]
  exact Nat.mul_le_mul_left _ (size_boolMatSquareCircuit_le N)

theorem depth_boolMatTransClosureCircuit_le (N : ℕ) :
    (boolMatTransClosureCircuit N).depth ≤ Nat.clog 2 N * (Nat.clog 2 N + 2) := by
  unfold boolMatTransClosureCircuit
  exact (depth_iterateCircuit_le _ _).trans
    (Nat.mul_le_mul_left _ (depth_boolMatSquareCircuit_le N))

/-- Boolean matrix reflexive-transitive closure circuit (`M*`) in `NC 2`: sets diagonal bits to
`true` in depth 1 and then runs `boolMatTransClosureCircuit N`. -/
def boolMatReflTransClosureCircuit (N : ℕ) : Circuit signature (N * N) (N * N) :=
  let addDiag : Circuit signature (N * N) (N * N) :=
    Circuit.pi fun idx =>
      let p := matUnidx idx
      if p.1 = p.2 then Circuit.oneGate (σ := signature) (.const true) Fin.elim0
      else Circuit.wiring signature (fun _ : Fin 1 => idx)
  (boolMatTransClosureCircuit N).comp addDiag

theorem eval_boolMatReflTransClosureCircuit (N : ℕ) (M : Fin (N * N) → Bool) (i j : Fin N) :
    (boolMatReflTransClosureCircuit N).eval interpretation M (matIdx i j) = true ↔
      Relation.ReflTransGen (fun u v : Fin N => M (matIdx u v) = true) i j := by
  unfold boolMatReflTransClosureCircuit
  rw [Circuit.eval_comp, eval_boolMatTransClosureCircuit]
  have hdiag : ∀ u v : Fin N,
      (Circuit.pi fun idx : Fin (N * N) =>
        let p := matUnidx idx
        if p.1 = p.2 then Circuit.oneGate (σ := signature) (.const true) Fin.elim0
        else Circuit.wiring signature (fun _ : Fin 1 => idx)).eval interpretation M (matIdx u v) =
        true ↔ u = v ∨ M (matIdx u v) = true := by
    intro u v
    rw [Circuit.eval_pi]
    dsimp only
    rw [matUnidx_matIdx]
    split_ifs with heq
    · dsimp only at heq
      rw [eval_oneGate_const]
      simp [heq]
    · dsimp only at heq
      rw [Circuit.wiring_computes]
      exact ⟨Or.inr, fun h => h.resolve_left heq⟩
  simp only [hdiag]
  constructor
  · intro h
    induction h with
    | single h1 =>
      rcases h1 with rfl | hM
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single hM
    | tail _ h2 ih =>
      rcases h2 with rfl | hM
      · exact ih
      · exact ih.tail hM
  · intro h
    induction h with
    | refl => exact Relation.TransGen.single (Or.inl rfl)
    | tail _ hM ih => exact ih.tail (Or.inr hM)

theorem size_boolMatReflTransClosureCircuit_le (N : ℕ) :
    (boolMatReflTransClosureCircuit N).size ≤
      N * N + Nat.clog 2 N * (N * N * (3 * (2 * N + 1) + 1)) := by
  unfold boolMatReflTransClosureCircuit
  rw [Circuit.size_comp, Circuit.size_pi]
  have hadd : (∑ idx : Fin (N * N),
      (if (matUnidx idx).1 = (matUnidx idx).2 then
        Circuit.oneGate (σ := signature) (.const true) Fin.elim0
      else Circuit.wiring signature (fun _ : Fin 1 => idx)).size) ≤ N * N := by
    calc ∑ idx : Fin (N * N), _ ≤ ∑ _idx : Fin (N * N), 1 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          split_ifs <;> simp [Circuit.wiring]
      _ = N * N := by simp
  exact Nat.add_le_add hadd (size_boolMatTransClosureCircuit_le N)

theorem depth_boolMatReflTransClosureCircuit_le (N : ℕ) :
    (boolMatReflTransClosureCircuit N).depth ≤ Nat.clog 2 N * (Nat.clog 2 N + 2) + 1 := by
  unfold boolMatReflTransClosureCircuit
  have hadd : (Circuit.pi fun idx : Fin (N * N) =>
      if (matUnidx idx).1 = (matUnidx idx).2 then
        Circuit.oneGate (σ := signature) (.const true) Fin.elim0
      else Circuit.wiring signature (fun _ : Fin 1 => idx)).depth ≤ 1 := by
    refine Circuit.depth_pi_le _ fun idx => ?_
    split_ifs
    · rw [Circuit.depth_oneGate]
    · rw [depth_wiring_eq_zero]; omega
  exact (Circuit.depth_comp_le _ _).trans
    (Nat.add_le_add (depth_boolMatTransClosureCircuit_le N) hadd)

end Papers.arxiv_2311_06206
