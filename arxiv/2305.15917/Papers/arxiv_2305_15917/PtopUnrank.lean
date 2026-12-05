module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.Counterexamples
public import Papers.arxiv_2305_15917.RankOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time PTOP Counting and Surjective Unranking

This module constructs:
- `numPTOPs n`: exact PTOP count `n! / 2^(n / 2)` (`main.tex:749-752`), proved computable in
  polynomial time from `encUnary` to binary `encNat`.
- `unrankPTOP n r`: polynomial-time surjective unranker from `(n, r)` (`encUnary × encNat`) to a
  layer list `cls : List ℕ` (`encList encUnary`) such that:
  1. `isPTOP_unrankPTOP`: for every `n` and `r`,
     `poOfLayer (fun i => (unrankPTOP n r).getD i.val 0)` is a PTOP (`IsPTOP`).
  2. `unrankPTOP_surjective`: for every `P : PartialOrder (Fin n)` satisfying `IsPTOP P`, there
     exists `r < numPTOPs n` with `poOfLayer (fun i => (unrankPTOP n r).getD i.val 0) = P`.
-/

public section

namespace Papers.arxiv_2305_15917

open Turing.MultiTapeTM

/-! ### Unary Division and Remainder Helpers -/

private theorem computableInPolyTime_unary_div :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2) (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have hid : ComputableInPolyTime (fun p : ℕ × ℕ => p) encP encP :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h := ComputableInPolyTime.binary_min_unary' hid.fst'
    (ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.unary_to_binary.comp hid.fst')
      (ComputableInPolyTime.unary_to_binary.comp hid.snd'))
  exact h.of_enc_eq fun p => congrArg encUnary (Nat.min_eq_right (Nat.div_le_self p.1 p.2)).symm

private theorem computableInPolyTime_unary_mod :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2) (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have hid : ComputableInPolyTime (fun p : ℕ × ℕ => p) encP encP :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h := ComputableInPolyTime.binary_min_unary' hid.fst'
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.unary_to_binary.comp hid.fst')
      (ComputableInPolyTime.unary_to_binary.comp hid.snd'))
  exact h.of_enc_eq fun p => congrArg encUnary (Nat.min_eq_right (Nat.mod_le p.1 p.2)).symm

private theorem computableInPolyTime_unary_div' {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => f a / g a) enc encUnary :=
  computableInPolyTime_unary_div.comp (hf.prod hg)

private theorem computableInPolyTime_unary_mod' {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a => f a % g a) enc encUnary :=
  computableInPolyTime_unary_mod.comp (hf.prod hg)

/-! ### Exact PTOP Count `numPTOPs n = n! / 2^(n / 2)` -/

/-- Bounded step for `numPTOPs` keeping the per-iteration growth bounded by `O(n^2)` for all
states. -/
private def numPTOPsStepBounded (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let k := min p.2 n
  (p.1 * (k * (k - 1) / 2), p.2 - 2)

/-- Unbounded mathematical step for `numPTOPs`. -/
private def numPTOPsStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * (p.2 * (p.2 - 1) / 2), p.2 - 2)

/-- Exact number of PTOPs on `n` elements: `∏_{t=0}^{n/2 - 1} C(n - 2t, 2) = n! / 2^(n / 2)`. -/
public def numPTOPs (n : ℕ) : ℕ :=
  ((numPTOPsStepBounded n)^[n / 2] (1, n)).1

private theorem iterate_numPTOPsStepBounded_eq (n : ℕ) :
    ∀ (t a k : ℕ), k ≤ n →
      (numPTOPsStepBounded n)^[t] (a, k) = numPTOPsStep^[t] (a, k) := by
  intro t
  induction t with
  | zero => intro a k _; rfl
  | succ t ih =>
    intro a k hk
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [numPTOPsStepBounded, numPTOPsStep, Nat.min_eq_left hk]
    exact ih _ _ (by omega)

private theorem iterate_numPTOPsStep_mul (a k t : ℕ) :
    (numPTOPsStep^[t] (a, k)).1 = a * (numPTOPsStep^[t] (1, k)).1 := by
  induction t generalizing a k with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [numPTOPsStep, one_mul]
    rw [ih (a * (k * (k - 1) / 2)) (k - 2), ih (k * (k - 1) / 2) (k - 2)]
    ring

private theorem numPTOPs_eq_unbounded (n : ℕ) :
    numPTOPs n = (numPTOPsStep^[n / 2] (1, n)).1 := by
  unfold numPTOPs
  rw [iterate_numPTOPsStepBounded_eq n (n / 2) 1 n le_rfl]

private theorem numPTOPs_add_two (n : ℕ) :
    numPTOPs (n + 2) = ((n + 2) * (n + 1) / 2) * numPTOPs n := by
  rw [numPTOPs_eq_unbounded, numPTOPs_eq_unbounded]
  have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [hdiv, Function.iterate_succ_apply]
  simp only [numPTOPsStep, one_mul, Nat.add_sub_cancel]
  exact iterate_numPTOPsStep_mul ((n + 2) * (n + 1) / 2) n (n / 2)

private theorem numPTOPs_zero : numPTOPs 0 = 1 := rfl
private theorem numPTOPs_one : numPTOPs 1 = 1 := rfl

private theorem numPTOPs_eq_and_dvd :
    ∀ n : ℕ, numPTOPs n = n.factorial / 2 ^ (n / 2) ∧ 2 ^ (n / 2) ∣ n.factorial ∧ 0 < numPTOPs n
  | 0 => ⟨by decide, by decide, by decide⟩
  | 1 => ⟨by decide, by decide, by decide⟩
  | n + 2 => by
    obtain ⟨heq, hdvd, hpos⟩ := numPTOPs_eq_and_dvd n
    have h2 : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact ⟨(n / 2 + 1) * (n + 1), by
          set m := n / 2
          have : n = 2 * m := by omega
          rw [this]; ring⟩
      · exact ⟨(n + 2) * (n / 2 + 1), by
          have : n + 1 = 2 * (n / 2 + 1) := by omega
          rw [this]; ring⟩
    rcases h2 with ⟨q, hq⟩
    rcases hdvd with ⟨r, hr⟩
    have hq_pos : 0 < q := by nlinarith
    have hr_pos : 0 < r := by
      have hf : 0 < n.factorial := Nat.factorial_pos n
      have hp : 0 < 2 ^ (n / 2) := Nat.two_pow_pos _
      nlinarith
    have hdiv_step : (n + 2) / 2 = n / 2 + 1 := by omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1) * n.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    have hpow : 2 ^ ((n + 2) / 2) = 2 * 2 ^ (n / 2) := by
      rw [hdiv_step, pow_succ']
    have hdvd_new : 2 ^ ((n + 2) / 2) ∣ (n + 2).factorial := by
      refine ⟨q * r, ?_⟩
      rw [hfac, hpow, hq, hr]
      ring
    have heq_new : numPTOPs (n + 2) = (n + 2).factorial / 2 ^ ((n + 2) / 2) := by
      rw [numPTOPs_add_two, heq, hfac, hpow, hq, hr]
      have h1 : 2 * q / 2 = q := Nat.mul_div_cancel_left q (by omega)
      have h2' : 2 ^ (n / 2) * r / 2 ^ (n / 2) = r :=
        Nat.mul_div_cancel_left r (Nat.two_pow_pos _)
      have h3 : 2 * q * (2 ^ (n / 2) * r) = 2 * 2 ^ (n / 2) * (q * r) := by ring
      rw [h1, h2', h3, Nat.mul_div_cancel_left (q * r) (by positivity)]
    refine ⟨heq_new, hdvd_new, ?_⟩
    rw [numPTOPs_add_two, hq, Nat.mul_div_cancel_left q (by omega)]
    exact Nat.mul_pos hq_pos hpos

/-- Exact formula `numPTOPs n = n! / 2^(n / 2)` (`main.tex:752`). -/
public theorem numPTOPs_eq_factorial_div_pow (n : ℕ) :
    numPTOPs n = n.factorial / 2 ^ (n / 2) :=
  (numPTOPs_eq_and_dvd n).1

/-- `2^(n / 2)` divides `n!`. -/
public theorem two_pow_dvd_factorial (n : ℕ) : 2 ^ (n / 2) ∣ n.factorial :=
  (numPTOPs_eq_and_dvd n).2.1

/-- `numPTOPs n` is always positive. -/
public theorem numPTOPs_pos (n : ℕ) : 0 < numPTOPs n :=
  (numPTOPs_eq_and_dvd n).2.2

/-- `numPTOPs` is computable in polynomial time from unary `n` to binary `encNat`. -/
public theorem computableInPolyTime_numPTOPs :
    ComputableInPolyTime numPTOPs encUnary encNat := by
  have hcount : ComputableInPolyTime (fun n : ℕ => n / 2) encUnary encUnary :=
    computableInPolyTime_unary_div' (by fun_prop) (ComputableInPolyTime.const 2)
  have hinit : ComputableInPolyTime (fun n : ℕ => (1, n)) encUnary (encPair encNat encUnary) :=
    (ComputableInPolyTime.const 1).prod (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => numPTOPsStepBounded q.1 q.2)
      (encPair encUnary (encPair encNat encUnary)) (encPair encNat encUnary) := by
    unfold numPTOPsStepBounded
    let encQ := encPair encUnary (encPair encNat encUnary)
    have hid : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q) encQ encQ :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hk : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => min q.2.2 q.1) encQ encUnary :=
      ComputableInPolyTime.unary_min.comp (hid.snd'.snd'.prod hid.fst')
    have hc_u : ComputableInPolyTime
        (fun q : ℕ × (ℕ × ℕ) => min q.2.2 q.1 * (min q.2.2 q.1 - 1) / 2) encQ encUnary :=
      computableInPolyTime_unary_div'
        (ComputableInPolyTime.unary_mul' hk
          (ComputableInPolyTime.unary_sub.comp (hk.prod (ComputableInPolyTime.const 1))))
        (ComputableInPolyTime.const 2)
    have hfst := ComputableInPolyTime.binary_mul' hid.snd'.fst'
      (ComputableInPolyTime.unary_to_binary.comp hc_u)
    have hsnd := ComputableInPolyTime.unary_sub.comp
      (hid.snd'.snd'.prod (ComputableInPolyTime.const 2))
    exact hfst.prod hsnd
  have hgrowth : ComputableInPolyTime (fun n : ℕ => 2 * (n * n) + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_mul' (by fun_prop) (by fun_prop)))
      (ComputableInPolyTime.const 2)
  have hiter := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    hcount hinit hstep (growth := fun n => 2 * (n * n) + 2) ⟨hgrowth.polyBounded, fun n p => by
      simp only [numPTOPsStepBounded, length_encPair, length_encNat_eq_size, encUnary_apply,
        List.length_replicate]
      set k := min p.2 n
      set c := k * (k - 1) / 2
      have hmul : (p.1 * c).size ≤ p.1.size + c.size := Nat.size_mul_le p.1 c
      have hcs : c.size ≤ c := Nat.size_le_self c
      have hk_le : k ≤ n := Nat.min_le_right p.2 n
      have hc_le : c ≤ n * n := by
        calc c ≤ k * (k - 1) := Nat.div_le_self _ _
          _ ≤ n * n := Nat.mul_le_mul hk_le (le_trans (Nat.sub_le k 1) hk_le)
      omega⟩
  exact (by fun_prop : ComputableInPolyTime Prod.fst (encPair encNat encUnary) encNat).comp hiter

/-! ### Folding Bijection for Unordered Pairs `{u, v}` from `{0, ..., k - 1}` -/

/-- Exact folding unranker for unordered pairs from `{0, ..., k - 1}` (`k ≥ 2`, `q < C(k, 2)`),
using only division, remainder, addition, and subtraction. -/
public def unrankPairIdx (k q : ℕ) : ℕ × ℕ :=
  if k % 2 == 0 then
    let a := q / (k - 1)
    let b := q % (k - 1)
    let j := if b < a then b else b + 1
    if a < j then (a, j) else (k - 1 - a, k - 1 - j)
  else
    let m := k / 2
    let a := q / m
    let b := q % m
    (a, (a + b + 1) % k)

/-- `unrankPairIdx k q` produces two distinct indices `< k` whenever `k ≥ 2` and `q < C(k, 2)`. -/
public theorem unrankPairIdx_spec (k q : ℕ) (hk : 2 ≤ k) (hq : q < k * (k - 1) / 2) :
    (unrankPairIdx k q).1 < k ∧ (unrankPairIdx k q).2 < k ∧
    (unrankPairIdx k q).1 ≠ (unrankPairIdx k q).2 := by
  unfold unrankPairIdx
  by_cases hev : k % 2 = 0
  · have hbe : (k % 2 == 0) = true := beq_iff_eq.mpr hev
    simp only [hbe, ↓reduceIte]
    have hk1_pos : 0 < k - 1 := by omega
    have hdiv_eq : k * (k - 1) / 2 = (k / 2) * (k - 1) := by
      have hk2 : k = 2 * (k / 2) := by omega
      calc k * (k - 1) / 2 = (2 * (k / 2)) * (k - 1) / 2 := by rw [← hk2]
        _ = (k / 2) * (k - 1) := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    have ha_lt : q / (k - 1) < k / 2 := (Nat.div_lt_iff_lt_mul hk1_pos).mpr (by omega)
    have hb_lt : q % (k - 1) < k - 1 := Nat.mod_lt q hk1_pos
    split_ifs <;> omega
  · have hbe : (k % 2 == 0) = false := beq_false_of_ne hev
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hm_pos : 0 < k / 2 := by omega
    have hdiv_eq : k * (k - 1) / 2 = k * (k / 2) := by
      have hk1 : k - 1 = 2 * (k / 2) := by omega
      rw [hk1, ← mul_assoc, mul_comm k 2, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    have ha_lt : q / (k / 2) < k := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
    have hb_lt : q % (k / 2) < k / 2 := Nat.mod_lt q hm_pos
    refine ⟨ha_lt, Nat.mod_lt _ (by omega), ?_⟩
    intro heq
    have hsum : q / (k / 2) + q % (k / 2) + 1 < k ∨
        (k ≤ q / (k / 2) + q % (k / 2) + 1 ∧ q / (k / 2) + q % (k / 2) + 1 < 2 * k) := by omega
    rcases hsum with hlt | ⟨hge, hlt⟩
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have hmod : (q / (k / 2) + q % (k / 2) + 1) % k = q / (k / 2) + q % (k / 2) + 1 - k := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at heq; omega

private theorem unrankPairIdx_surjective_lt (k u v : ℕ) (hk : 2 ≤ k) (huv : u < v) (hv : v < k) :
    ∃ q < k * (k - 1) / 2, unrankPairIdx k q = (u, v) ∨ unrankPairIdx k q = (v, u) := by
  by_cases hev : k % 2 = 0
  · have hbe : (k % 2 == 0) = true := beq_iff_eq.mpr hev
    have hdiv_eq : k * (k - 1) / 2 = (k / 2) * (k - 1) := by
      have hk2 : k = 2 * (k / 2) := by omega
      calc k * (k - 1) / 2 = (2 * (k / 2)) * (k - 1) / 2 := by rw [← hk2]
        _ = (k / 2) * (k - 1) := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    by_cases hu_half : u < k / 2
    · refine ⟨u * (k - 1) + (v - 1), ?_, Or.inl ?_⟩
      · rw [hdiv_eq]
        have : u + 1 ≤ k / 2 := by omega
        have : v - 1 < k - 1 := by omega
        nlinarith
      · unfold unrankPairIdx
        simp only [hbe, ↓reduceIte]
        have hk1 : 0 < k - 1 := by omega
        have hq_div : (u * (k - 1) + (v - 1)) / (k - 1) = u := by
          rw [mul_comm, Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega), add_zero]
        have hq_mod : (u * (k - 1) + (v - 1)) % (k - 1) = v - 1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hq_div, hq_mod]
        have hnot : ¬ (v - 1 < u) := by omega
        have hlt : u < v - 1 + 1 := by omega
        simp only [hnot, ↓reduceIte, hlt]
        exact Prod.ext rfl (by omega)
    · let a := k - 1 - u
      let b := k - 1 - v
      refine ⟨a * (k - 1) + b, ?_, Or.inl ?_⟩
      · rw [hdiv_eq]
        have ha_lt : a < k / 2 := by omega
        have : a + 1 ≤ k / 2 := by omega
        have : b < k - 1 := by omega
        nlinarith
      · unfold unrankPairIdx
        simp only [hbe, ↓reduceIte]
        have hk1 : 0 < k - 1 := by omega
        have hb_lt_a : b < a := by omega
        have hq_div : (a * (k - 1) + b) / (k - 1) = a := by
          rw [mul_comm, Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega), add_zero]
        have hq_mod : (a * (k - 1) + b) % (k - 1) = b := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hq_div, hq_mod]
        have hnot : ¬ (a < b) := by omega
        simp only [hb_lt_a, ↓reduceIte, hnot]
        exact Prod.ext (by omega) (by omega)
  · have hbe : (k % 2 == 0) = false := beq_false_of_ne hev
    have hm_pos : 0 < k / 2 := by omega
    have hdiv_eq : k * (k - 1) / 2 = k * (k / 2) := by
      have hk1 : k - 1 = 2 * (k / 2) := by omega
      rw [hk1, ← mul_assoc, mul_comm k 2, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    let m := k / 2
    by_cases hd : v - u ≤ m
    · refine ⟨u * m + (v - u - 1), ?_, Or.inl ?_⟩
      · rw [hdiv_eq]
        have : u + 1 ≤ k := by omega
        have : v - u - 1 < m := by omega
        dsimp only [m] at this ⊢
        nlinarith
      · unfold unrankPairIdx
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        have hq_div : (u * m + (v - u - 1)) / m = u := by
          rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt (by omega), add_zero]
        have hq_mod : (u * m + (v - u - 1)) % m = v - u - 1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hq_div, hq_mod]
        have hsum : u + (v - u - 1) + 1 = v := by omega
        rw [hsum, Nat.mod_eq_of_lt hv]
    · refine ⟨v * m + (k - (v - u) - 1), ?_, Or.inr ?_⟩
      · rw [hdiv_eq]
        have : v + 1 ≤ k := by omega
        have : k - (v - u) - 1 < m := by omega
        dsimp only [m] at this ⊢
        nlinarith
      · unfold unrankPairIdx
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        have hb_lt : k - (v - u) - 1 < m := by omega
        have hq_div : (v * m + (k - (v - u) - 1)) / m = v := by
          rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hb_lt, add_zero]
        have hq_mod : (v * m + (k - (v - u) - 1)) % m = k - (v - u) - 1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
        rw [hq_div, hq_mod]
        have hsum : v + (k - (v - u) - 1) + 1 = u + k := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Surjectivity of `unrankPairIdx` onto unordered pairs of distinct indices `< k`. -/
public theorem unrankPairIdx_surjective (k u v : ℕ) (hk : 2 ≤ k) (hu : u < k) (hv : v < k)
    (huv : u ≠ v) :
    ∃ q < k * (k - 1) / 2, unrankPairIdx k q = (u, v) ∨ unrankPairIdx k q = (v, u) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact unrankPairIdx_surjective_lt k u v hk hlt hv
  · obtain ⟨q, hq, hor⟩ := unrankPairIdx_surjective_lt k v u hk hgt hu
    exact ⟨q, hq, hor.symm⟩

/-- `unrankPairIdx` is computable in polynomial time on unary pairs. -/
public theorem computableInPolyTime_unrankPairIdx :
    ComputableInPolyTime (fun p : ℕ × ℕ => unrankPairIdx p.1 p.2)
      (encPair encUnary encUnary) (encPair encUnary encUnary) := by
  unfold unrankPairIdx
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hq : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have hk1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_sub.comp (hk.prod (ComputableInPolyTime.const 1))
  have hev : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 % 2 == 0))
      (encPair encUnary encUnary) encBool :=
    (computableInPolyTime_unary_mod' hk (ComputableInPolyTime.const 2)).beq
      (ComputableInPolyTime.const 0)
  have ha_e : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 / (p.1 - 1))
      (encPair encUnary encUnary) encUnary :=
    computableInPolyTime_unary_div' hq hk1
  have hb_e : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % (p.1 - 1))
      (encPair encUnary encUnary) encUnary :=
    computableInPolyTime_unary_mod' hq hk1
  have hj_e : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if p.2 % (p.1 - 1) < p.2 / (p.1 - 1) then p.2 % (p.1 - 1) else p.2 % (p.1 - 1) + 1)
      (encPair encUnary encUnary) encUnary :=
    ((ComputableInPolyTime.unary_lt' hb_e ha_e).ite hb_e
      (ComputableInPolyTime.unary_add' hb_e (ComputableInPolyTime.const 1))).of_enc_eq fun p => by
        simp
  have hbranch_e : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        let a := p.2 / (p.1 - 1)
        let b := p.2 % (p.1 - 1)
        let j := if b < a then b else b + 1
        if a < j then (a, j) else (p.1 - 1 - a, p.1 - 1 - j))
      (encPair encUnary encUnary) (encPair encUnary encUnary) :=
    ((ComputableInPolyTime.unary_lt' ha_e hj_e).ite (ha_e.prod hj_e)
      ((ComputableInPolyTime.unary_sub.comp (hk1.prod ha_e)).prod
        (ComputableInPolyTime.unary_sub.comp (hk1.prod hj_e)))).of_enc_eq fun p => by
      simp
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / 2)
      (encPair encUnary encUnary) encUnary :=
    computableInPolyTime_unary_div' hk (ComputableInPolyTime.const 2)
  have ha_o : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 / (p.1 / 2))
      (encPair encUnary encUnary) encUnary :=
    computableInPolyTime_unary_div' hq hm
  have hb_o : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % (p.1 / 2))
      (encPair encUnary encUnary) encUnary :=
    computableInPolyTime_unary_mod' hq hm
  have hbranch_o : ComputableInPolyTime
      (fun p : ℕ × ℕ => (p.2 / (p.1 / 2), (p.2 / (p.1 / 2) + p.2 % (p.1 / 2) + 1) % p.1))
      (encPair encUnary encUnary) (encPair encUnary encUnary) :=
    ha_o.prod (computableInPolyTime_unary_mod'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' ha_o hb_o)
        (ComputableInPolyTime.const 1))
      hk)
  exact hev.ite hbranch_e hbranch_o

/-! ### Polynomial-Time Surjective PTOP Unranker `unrankPTOP` -/

/-- State of `unrankPTOP`: `(((r_rem, t), avail), cls)`. -/
private abbrev UnrankState := ((ℕ × ℕ) × List ℕ) × List ℕ

private abbrev encUnrankState : UnrankState ↪ List Bool :=
  encPair (encPair (encPair encNat encUnary) (encList encUnary)) (encList encUnary)

/-- One bounded step of `unrankPTOP`. -/
private def unrankPTOPStep (n : ℕ) (s : UnrankState) : UnrankState :=
  let r := s.1.1.1
  let t := s.1.1.2
  let avail := s.1.2
  let cls := s.2
  let k := min avail.length n
  let c := k * (k - 1) / 2
  let q := min c (r % c)
  let r' := r / c
  let uv := unrankPairIdx k q
  let x := avail.getD uv.1 0
  let y := avail.getD uv.2 0
  let avail' := (avail.take n).filter fun w => (w != x) && (w != y)
  let cls' := ((cls.take n).zipIdx).map fun p =>
    if (p.2 == x) || (p.2 == y) then min t n else min p.1 n
  (((r', min (t + 1) n), avail'), cls')

/-- Polynomial-time surjective PTOP unranker producing a layer list `cls : List ℕ` for `(n, r)`. -/
public def unrankPTOP (n r : ℕ) : List ℕ :=
  ((unrankPTOPStep n)^[n / 2] (((r, 0), List.range n), List.replicate n (n / 2))).2

private theorem computableInPolyTime_unrankPTOPStep :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState => unrankPTOPStep q.1.1 q.2)
      (encPair (encPair encUnary encNat) encUnrankState) encUnrankState := by
  unfold unrankPTOPStep
  let encQ := encPair (encPair encUnary encNat) encUnrankState
  have hidQ : ComputableInPolyTime (fun q : (ℕ × ℕ) × UnrankState => q) encQ encQ :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × UnrankState => q.1.1) encQ encUnary :=
    hidQ.fst'.fst'
  have hr : ComputableInPolyTime (fun q : (ℕ × ℕ) × UnrankState => q.2.1.1.1) encQ encNat :=
    hidQ.snd'.fst'.fst'.fst'
  have ht : ComputableInPolyTime (fun q : (ℕ × ℕ) × UnrankState => q.2.1.1.2) encQ encUnary :=
    hidQ.snd'.fst'.fst'.snd'
  have hav : ComputableInPolyTime (fun q : (ℕ × ℕ) × UnrankState => q.2.1.2)
      encQ (encList encUnary) := hidQ.snd'.fst'.snd'
  have hcl : ComputableInPolyTime (fun q : (ℕ × ℕ) × UnrankState => q.2.2)
      encQ (encList encUnary) := hidQ.snd'.snd'
  have hk : ComputableInPolyTime (fun q : (ℕ × ℕ) × UnrankState => min q.2.1.2.length q.1.1)
      encQ encUnary :=
    ComputableInPolyTime.unary_min.comp
      (((ComputableInPolyTime.length encUnary).comp hav).prod hn)
  have hc : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        min q.2.1.2.length q.1.1 * (min q.2.1.2.length q.1.1 - 1) / 2) encQ encUnary :=
    computableInPolyTime_unary_div'
      (ComputableInPolyTime.unary_mul' hk
        (ComputableInPolyTime.unary_sub.comp (hk.prod (ComputableInPolyTime.const 1))))
      (ComputableInPolyTime.const 2)
  have hc_bin : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        min q.2.1.2.length q.1.1 * (min q.2.1.2.length q.1.1 - 1) / 2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp hc
  have hq_u : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        let k := min q.2.1.2.length q.1.1
        let c := k * (k - 1) / 2
        min c (q.2.1.1.1 % c)) encQ encUnary :=
    ComputableInPolyTime.binary_min_unary' hc (ComputableInPolyTime.binary_mod' hr hc_bin)
  have hr' : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        let k := min q.2.1.2.length q.1.1
        let c := k * (k - 1) / 2
        q.2.1.1.1 / c) encQ encNat :=
    ComputableInPolyTime.binary_div' hr hc_bin
  have huv : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        let k := min q.2.1.2.length q.1.1
        let c := k * (k - 1) / 2
        unrankPairIdx k (min c (q.2.1.1.1 % c)))
      encQ (encPair encUnary encUnary) :=
    (computableInPolyTime_unrankPairIdx.comp (hk.prod hq_u)).of_enc_eq fun _ =>
      congrArg (encPair encUnary encUnary) rfl
  have hx : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        let k := min q.2.1.2.length q.1.1
        let c := k * (k - 1) / 2
        q.2.1.2.getD (unrankPairIdx k (min c (q.2.1.1.1 % c))).1 0) encQ encUnary :=
    ComputableInPolyTime.listGetDWithInput hav huv.fst' 0
  have hy : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        let k := min q.2.1.2.length q.1.1
        let c := k * (k - 1) / 2
        q.2.1.2.getD (unrankPairIdx k (min c (q.2.1.1.1 % c))).2 0) encQ encUnary :=
    ComputableInPolyTime.listGetDWithInput hav huv.snd' 0
  have hav_take : ComputableInPolyTime (fun q : (ℕ × ℕ) × UnrankState => q.2.1.2.take q.1.1)
      encQ (encList encUnary) :=
    ComputableInPolyTime.listTakeWithInput hav hn
  have hav' : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        let k := min q.2.1.2.length q.1.1
        let c := k * (k - 1) / 2
        let uv := unrankPairIdx k (min c (q.2.1.1.1 % c))
        let x := q.2.1.2.getD uv.1 0
        let y := q.2.1.2.getD uv.2 0
        (q.2.1.2.take q.1.1).filter fun w => (w != x) && (w != y))
      encQ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hav_take ?_
    let encF := encPair encQ encUnary
    have hidF : ComputableInPolyTime (fun r : ((ℕ × ℕ) × UnrankState) × ℕ => r) encF encF :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hw : ComputableInPolyTime (fun r : ((ℕ × ℕ) × UnrankState) × ℕ => r.2)
        encF encUnary := hidF.snd'
    have hx' := hx.comp hidF.fst'
    have hy' := hy.comp hidF.fst'
    exact (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp (hw.beq hx')).prod
        (ComputableInPolyTime.bool_not.comp (hw.beq hy')))).of_enc_eq fun _ =>
          congrArg encBool rfl
  have hcl_zip : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState => (q.2.2.take q.1.1).zipIdx)
      encQ (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.zipIdx encUnary).comp
      (ComputableInPolyTime.listTakeWithInput hcl hn)
  have hcl' : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState =>
        let k := min q.2.1.2.length q.1.1
        let c := k * (k - 1) / 2
        let uv := unrankPairIdx k (min c (q.2.1.1.1 % c))
        let x := q.2.1.2.getD uv.1 0
        let y := q.2.1.2.getD uv.2 0
        ((q.2.2.take q.1.1).zipIdx).map fun p =>
          if (p.2 == x) || (p.2 == y) then min q.2.1.1.2 q.1.1 else min p.1 q.1.1)
      encQ (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput hcl_zip ?_
    let encR := encPair encQ (encPair encUnary encUnary)
    have hidR : ComputableInPolyTime (fun r : ((ℕ × ℕ) × UnrankState) × (ℕ × ℕ) => r)
        encR encR := ComputableInPolyTime.of_eq fun _ => rfl
    have hp1 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × UnrankState) × (ℕ × ℕ) => r.2.1)
        encR encUnary := hidR.snd'.fst'
    have hp2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × UnrankState) × (ℕ × ℕ) => r.2.2)
        encR encUnary := hidR.snd'.snd'
    have hn' := hn.comp hidR.fst'
    have ht' := ht.comp hidR.fst'
    have hx' := hx.comp hidR.fst'
    have hy' := hy.comp hidR.fst'
    have hcond := ComputableInPolyTime.bool_or.comp ((hp2.beq hx').prod (hp2.beq hy'))
    exact (hcond.ite (ComputableInPolyTime.unary_min.comp (ht'.prod hn'))
      (ComputableInPolyTime.unary_min.comp (hp1.prod hn'))).of_enc_eq fun _ =>
        congrArg encUnary rfl
  have ht' : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × UnrankState => min (q.2.1.1.2 + 1) q.1.1) encQ encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)).prod hn)
  exact (((hr'.prod ht').prod hav').prod hcl').of_enc_eq fun _ =>
    congrArg encUnrankState rfl

private theorem unrankPTOPStep_growth (p : ℕ × ℕ) (s : UnrankState) :
    (encUnrankState (unrankPTOPStep p.1 s)).length ≤
      (encUnrankState s).length + (4 * p.1 + p.1 * (2 * p.1 + 1) + 10) := by
  simp only [unrankPTOPStep, encUnrankState, length_encPair, length_encNat_eq_size,
    encUnary_apply, List.length_replicate]
  set n := p.1
  set r := s.1.1.1
  set t := s.1.1.2
  set avail := s.1.2
  set cls := s.2
  set k := min avail.length n
  set c := k * (k - 1) / 2
  have hr_le : (r / c).size ≤ r.size := Nat.size_le_size (Nat.div_le_self r c)
  have ht_le : min (t + 1) n ≤ n := Nat.min_le_right _ _
  have hav_le : (encList encUnary
      ((avail.take n).filter fun w => (w != avail.getD (unrankPairIdx k (min c (r % c))).1 0)
        && (w != avail.getD (unrankPairIdx k (min c (r % c))).2 0))).length ≤
      (encList encUnary avail).length :=
    length_encList_sublist encUnary ((List.filter_sublist).trans (List.take_sublist n avail))
  have hcl_le : (encList encUnary
      (((cls.take n).zipIdx).map fun q =>
        if (q.2 == avail.getD (unrankPairIdx k (min c (r % c))).1 0) ||
           (q.2 == avail.getD (unrankPairIdx k (min c (r % c))).2 0)
        then min t n else min q.1 n)).length ≤ n * (2 * n + 1) := by
    have h1 := length_encList_le encUnary
      (((cls.take n).zipIdx).map fun q =>
        if (q.2 == avail.getD (unrankPairIdx k (min c (r % c))).1 0) ||
           (q.2 == avail.getD (unrankPairIdx k (min c (r % c))).2 0)
        then min t n else min q.1 n) (b := n) (fun a ha => by
        rcases List.mem_map.mp ha with ⟨q, _, rfl⟩
        simp only [encUnary_apply, List.length_replicate]
        split_ifs <;> exact Nat.min_le_right _ _)
    have hlen : (((cls.take n).zipIdx).map fun q =>
        if (q.2 == avail.getD (unrankPairIdx k (min c (r % c))).1 0) ||
           (q.2 == avail.getD (unrankPairIdx k (min c (r % c))).2 0)
        then min t n else min q.1 n).length ≤ n := by
      simp only [List.length_map, List.length_zipIdx, List.length_take]
      exact Nat.min_le_left _ _
    exact h1.trans (Nat.mul_le_mul_right _ hlen)
  omega

/-- `unrankPTOP` is computable in polynomial time from `(encUnary, encNat)` to
`encList encUnary`. -/
public theorem computableInPolyTime_unrankPTOP :
    ComputableInPolyTime (fun p : ℕ × ℕ => unrankPTOP p.1 p.2)
      (encPair encUnary encNat) (encList encUnary) := by
  let encI := encPair encUnary encNat
  have hidI : ComputableInPolyTime (fun p : ℕ × ℕ => p) encI encI :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encI encUnary := hidI.fst'
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encI encNat := hidI.snd'
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / 2) encI encUnary :=
    computableInPolyTime_unary_div' hn (ComputableInPolyTime.const 2)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × ℕ => (((p.2, 0), List.range p.1), List.replicate p.1 (p.1 / 2)))
      encI encUnrankState := by
    have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
        encI (encList encUnary) := ComputableInPolyTime.unary_range' hn
    have hrep : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 (p.1 / 2))
        encI (encList encUnary) := ComputableInPolyTime.replicate hn hcount
    exact (((hr.prod (ComputableInPolyTime.const 0)).prod hrange).prod hrep).of_enc_eq fun _ =>
      congrArg encUnrankState rfl
  have hgrowth : ComputableInPolyTime
      (fun p : ℕ × ℕ => 4 * p.1 + p.1 * (2 * p.1 + 1) + 10) encI encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hn)
        (ComputableInPolyTime.unary_mul' hn
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
            (ComputableInPolyTime.const 1))))
      (ComputableInPolyTime.const 10)
  have hiter := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (encIn := encI) (encState := encUnrankState)
    (step := fun p => unrankPTOPStep p.1)
    hcount hinit computableInPolyTime_unrankPTOPStep
    (growth := fun p => 4 * p.1 + p.1 * (2 * p.1 + 1) + 10)
    ⟨hgrowth.polyBounded, unrankPTOPStep_growth⟩
  exact (hiter.snd').of_enc_eq fun _ => congrArg (encList encUnary) rfl

/-! ### Soundness: `unrankPTOP n r` Always Produces a PTOP -/

/-- Structural invariant of `unrankPTOPStep` after `t ≤ n / 2` steps. -/
private def UnrankInv (n t : ℕ) (s : UnrankState) : Prop :=
  s.1.1.2 = t ∧
  s.1.2.Nodup ∧
  s.1.2.length = n - 2 * t ∧
  (∀ w ∈ s.1.2, w < n) ∧
  s.2.length = n ∧
  (∀ i < n, i ∈ s.1.2 → s.2.getD i 0 = n / 2) ∧
  (∀ i < n, i ∉ s.1.2 → s.2.getD i 0 < t) ∧
  (∀ l < t, ∃ x y, x < n ∧ y < n ∧ x ≠ y ∧
    ∀ i < n, s.2.getD i 0 = l ↔ i = x ∨ i = y)

private theorem list_filter_two_nodup_length {l : List ℕ} (hnodup : l.Nodup) {x y : ℕ}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    (l.filter fun w => (w != x) && (w != y)).length = l.length - 2 := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · have hcond : ((x != x) && (x != y)) = false := by simp
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : rest.filter (fun w => (w != x) && (w != y)) = rest.filter (fun w => w != y) := by
        refine List.filter_congr fun w hw => ?_
        have hwx : w ≠ x := fun h => hnodup.1 (h ▸ hw)
        simp [hwx]
      rw [h1]
      have hlen1 : (rest.filter fun w => w != y).length = rest.length - 1 := by
        have hnd := hnodup.2
        clear h1 ih hnodup hx hy hcond
        induction rest with
        | nil => simp at hy'
        | cons b rs ihs =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hy' with rfl | hy''
          · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have h2 : rs.filter (fun w => w != y) = rs :=
              List.filter_eq_self.mpr fun w hw => bne_iff_ne.mpr fun h => hnd.1 (h ▸ hw)
            rw [h2]; omega
          · have hby : (b != y) = true := bne_iff_ne.mpr fun h => hnd.1 (h ▸ hy'')
            rw [hby]; simp only [↓reduceIte, List.length_cons]
            have hpos : 1 ≤ rs.length := List.length_pos_of_mem hy''
            rw [ihs hy'' hnd.2]; omega
      have hpos : 1 ≤ rest.length := List.length_pos_of_mem hy'
      omega
    · have hcond : ((y != x) && (y != y)) = false := by simp
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : rest.filter (fun w => (w != x) && (w != y)) = rest.filter (fun w => w != x) := by
        refine List.filter_congr fun w hw => ?_
        have hwy : w ≠ y := fun h => hnodup.1 (h ▸ hw)
        simp [hwy]
      rw [h1]
      have hlen1 : (rest.filter fun w => w != x).length = rest.length - 1 := by
        have hnd := hnodup.2
        clear h1 ih hnodup hx hy hcond
        induction rest with
        | nil => simp at hx'
        | cons b rs ihs =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hx' with rfl | hx''
          · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have h2 : rs.filter (fun w => w != x) = rs :=
              List.filter_eq_self.mpr fun w hw => bne_iff_ne.mpr fun h => hnd.1 (h ▸ hw)
            rw [h2]; omega
          · have hbx : (b != x) = true := bne_iff_ne.mpr fun h => hnd.1 (h ▸ hx'')
            rw [hbx]; simp only [↓reduceIte, List.length_cons]
            have hpos : 1 ≤ rs.length := List.length_pos_of_mem hx''
            rw [ihs hx'' hnd.2]; omega
      have hpos : 1 ≤ rest.length := List.length_pos_of_mem hx'
      omega
    · have hax : a ≠ x := fun h => hnodup.1 (h ▸ hx')
      have hay : a ≠ y := fun h => hnodup.1 (h ▸ hy')
      have hcond : ((a != x) && (a != y)) = true := by simp [hax, hay]
      rw [hcond]; simp only [↓reduceIte, List.length_cons]
      have hpos : 2 ≤ rest.length := by
        have hsub : [x, y].Subperm rest :=
          (List.nodup_cons.mpr ⟨by simp [hxy], List.nodup_singleton y⟩).subperm
            (fun z hz => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> assumption)
        simpa using hsub.length_le
      rw [ih hnodup.2 hx' hy']; omega

private theorem unrankPTOPStep_preserves_inv (n t : ℕ) (ht : t < n / 2) (s : UnrankState)
    (hinv : UnrankInv n t s) :
    UnrankInv n (t + 1) (unrankPTOPStep n s) := by
  rcases hinv with ⟨ht_eq, hnodup, hlen_av, hlt_av, hlen_cls, hcls_in, hcls_out, hlayers⟩
  set avail := s.1.2
  set cls := s.2
  have hk_eq : min avail.length n = n - 2 * t := by omega
  have hk_ge2 : 2 ≤ n - 2 * t := by omega
  set c := (n - 2 * t) * (n - 2 * t - 1) / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 1 ≤ n - 2 * t - 1 := by omega
    have h2 : 2 ≤ (n - 2 * t) * (n - 2 * t - 1) := by nlinarith
    omega
  set q := min c (s.1.1.1 % c)
  have hq_lt : q < c := by
    dsimp only [q]
    rw [Nat.min_eq_right (Nat.mod_lt _ hc_pos).le]
    exact Nat.mod_lt _ hc_pos
  have huv_spec := unrankPairIdx_spec (n - 2 * t) q hk_ge2 hq_lt
  set uIdx := (unrankPairIdx (n - 2 * t) q).1
  set vIdx := (unrankPairIdx (n - 2 * t) q).2
  set x := avail.getD uIdx 0
  set y := avail.getD vIdx 0
  have hu_lt : uIdx < avail.length := by omega
  have hv_lt : vIdx < avail.length := by omega
  have hx_eq : x = avail[uIdx] := by
    dsimp only [x]; rw [List.getD, List.getElem?_eq_getElem hu_lt]; rfl
  have hy_eq : y = avail[vIdx] := by
    dsimp only [y]; rw [List.getD, List.getElem?_eq_getElem hv_lt]; rfl
  have hx_mem : x ∈ avail := hx_eq ▸ List.getElem_mem hu_lt
  have hy_mem : y ∈ avail := hy_eq ▸ List.getElem_mem hv_lt
  have hxy_ne : x ≠ y := by
    rw [hx_eq, hy_eq]
    intro heq
    exact huv_spec.2.2 ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hx_lt : x < n := hlt_av x hx_mem
  have hy_lt : y < n := hlt_av y hy_mem
  have hav_take : avail.take n = avail := List.take_of_length_le (by omega)
  have hcls_take : cls.take n = cls := List.take_of_length_le (by omega)
  have hget_cls' : ∀ i < n,
      (((cls.take n).zipIdx).map fun p =>
        if (p.2 == x) || (p.2 == y) then min s.1.1.2 n else min p.1 n).getD i 0 =
      if i = x ∨ i = y then t else cls.getD i 0 := by
    intro i hi
    have hlen_m : (((cls.take n).zipIdx).map fun p =>
        if (p.2 == x) || (p.2 == y) then min s.1.1.2 n else min p.1 n).length = n := by
      rw [List.length_map, List.length_zipIdx, hcls_take, hlen_cls]
    rw [List.getD, List.getElem?_eq_getElem (by omega)]
    dsimp only [Option.getD]
    rw [List.getElem_map, List.getElem_zipIdx, zero_add]
    have hci : (cls.take n)[i]'(by rw [hcls_take, hlen_cls]; exact hi) = cls.getD i 0 := by
      simp only [hcls_take]
      rw [List.getD, List.getElem?_eq_getElem (by rw [hlen_cls]; exact hi)]
      rfl
    rw [hci, ht_eq]
    have htn : min t n = t := Nat.min_eq_left (by omega)
    have hcn : min (cls.getD i 0) n = cls.getD i 0 := by
      by_cases hmem : i ∈ avail
      · rw [hcls_in i hi hmem]; exact Nat.min_eq_left (by omega)
      · have := hcls_out i hi hmem; exact Nat.min_eq_left (by omega)
    by_cases hor : i = x ∨ i = y
    · rcases hor with rfl | rfl <;> simp [htn]
    · push Not at hor
      have hbx : (i == x) = false := beq_false_of_ne hor.1
      have hby : (i == y) = false := beq_false_of_ne hor.2
      have hnot : ¬ (i = x ∨ i = y) := by tauto
      simp only [hbx, hby, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcn, hnot]
  have hav'_eq : (s.1.2.take n).filter (fun w =>
      (w != s.1.2.getD (unrankPairIdx (min s.1.2.length n)
        (min (min s.1.2.length n * (min s.1.2.length n - 1) / 2)
          (s.1.1.1 % (min s.1.2.length n * (min s.1.2.length n - 1) / 2)))).1 0) &&
      (w != s.1.2.getD (unrankPairIdx (min s.1.2.length n)
        (min (min s.1.2.length n * (min s.1.2.length n - 1) / 2)
          (s.1.1.1 % (min s.1.2.length n * (min s.1.2.length n - 1) / 2)))).2 0)) =
      avail.filter (fun w => (w != x) && (w != y)) := by
    change (avail.take n).filter _ = _
    rw [hav_take, hk_eq]
  have hcls'_eq : ((s.2.take n).zipIdx).map (fun p =>
      if (p.2 == s.1.2.getD (unrankPairIdx (min s.1.2.length n)
          (min (min s.1.2.length n * (min s.1.2.length n - 1) / 2)
            (s.1.1.1 % (min s.1.2.length n * (min s.1.2.length n - 1) / 2)))).1 0) ||
         (p.2 == s.1.2.getD (unrankPairIdx (min s.1.2.length n)
          (min (min s.1.2.length n * (min s.1.2.length n - 1) / 2)
            (s.1.1.1 % (min s.1.2.length n * (min s.1.2.length n - 1) / 2)))).2 0)
      then min s.1.1.2 n else min p.1 n) =
      ((cls.take n).zipIdx).map (fun p =>
        if (p.2 == x) || (p.2 == y) then min s.1.1.2 n else min p.1 n) := by
    change ((cls.take n).zipIdx).map _ = _
    rw [hk_eq]
  dsimp only [UnrankInv, unrankPTOPStep]
  rw [hav'_eq, hcls'_eq]
  refine ⟨by rw [ht_eq]; omega,
    hnodup.filter _,
    by rw [list_filter_two_nodup_length hnodup hx_mem hy_mem hxy_ne, hlen_av]; omega,
    fun w hw => hlt_av w (List.mem_filter.mp hw).1,
    by rw [List.length_map, List.length_zipIdx, hcls_take, hlen_cls],
    ?_, ?_, ?_⟩
  · intro i hi hmem
    have hf := List.mem_filter.mp hmem
    have hix : i ≠ x := by intro h; subst h; simp at hf
    have hiy : i ≠ y := by intro h; subst h; simp at hf
    have hnot : ¬ (i = x ∨ i = y) := by tauto
    rw [hget_cls' i hi]
    simp only [hnot, ↓reduceIte]
    exact hcls_in i hi hf.1
  · intro i hi hnot
    rw [hget_cls' i hi]
    by_cases hor : i = x ∨ i = y
    · simp [hor]
    · simp only [hor, ↓reduceIte]
      have hna : i ∉ avail := by
        intro ha; apply hnot; rw [List.mem_filter]; push Not at hor
        exact ⟨ha, by simp [hor.1, hor.2]⟩
      exact Nat.lt_succ_of_lt (hcls_out i hi hna)
  · intro l hl
    by_cases hlt : l < t
    · obtain ⟨a, b, ha, hb, hab, hiff⟩ := hlayers l hlt
      refine ⟨a, b, ha, hb, hab, fun i hi => ?_⟩
      rw [hget_cls' i hi]
      by_cases hor : i = x ∨ i = y
      · simp only [hor, ↓reduceIte]
        constructor
        · intro heq; omega
        · intro hiab
          have hcl_eq : cls.getD i 0 = l := (hiff i hi).mpr hiab
          have hcl_half : cls.getD i 0 = n / 2 := by
            rcases hor with rfl | rfl
            · exact hcls_in x hx_lt hx_mem
            · exact hcls_in y hy_lt hy_mem
          omega
      · simp only [hor, ↓reduceIte]
        exact hiff i hi
    · have hle : l = t := by omega
      subst hle
      refine ⟨x, y, hx_lt, hy_lt, hxy_ne, fun i hi => ?_⟩
      rw [hget_cls' i hi]
      by_cases hor : i = x ∨ i = y
      · simp [hor]
      · simp only [hor, ↓reduceIte]
        constructor
        · intro heq
          by_cases ha : i ∈ avail
          · have := hcls_in i hi ha; omega
          · have := hcls_out i hi ha; omega
        · intro h; exact False.elim h

private theorem unrankPTOP_inv (n r : ℕ) :
    UnrankInv n (n / 2)
      ((unrankPTOPStep n)^[n / 2] (((r, 0), List.range n), List.replicate n (n / 2))) := by
  have hstep : ∀ t ≤ n / 2,
      UnrankInv n t ((unrankPTOPStep n)^[t] (((r, 0), List.range n),
        List.replicate n (n / 2))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl, List.nodup_range, by simp, fun w hw => List.mem_range.mp hw, by simp,
        fun i hi _ => by simp [List.getD, hi],
        fun i hi hnot => absurd (List.mem_range.mpr hi) hnot,
        fun l hl => by omega⟩
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply']
      exact unrankPTOPStep_preserves_inv n t (by omega) _ (ih (by omega))
  exact hstep (n / 2) le_rfl

/-- Every output of `unrankPTOP n r` induces a genuine PTOP on `Fin n`. -/
public theorem isPTOP_unrankPTOP (n r : ℕ) :
    IsPTOP (poOfLayer fun i : Fin n => (unrankPTOP n r).getD i.val 0) := by
  have hinv := unrankPTOP_inv n r
  rcases hinv with ⟨_, _, hlen_av, _, _, hcls_in, hcls_out, hlayers⟩
  set s := (unrankPTOPStep n)^[n / 2] (((r, 0), List.range n), List.replicate n (n / 2))
  set cls := s.2
  change IsPTOP (poOfLayer fun i : Fin n => cls.getD i.val 0)
  have hTOP : IsTOP (poOfLayer fun i : Fin n => cls.getD i.val 0) := by
    refine isTOP_poOfLayer (fun i : Fin n => cls.getD i.val 0) fun a b c hab hac h1 h2 => ?_
    by_cases ha_in : a.val ∈ s.1.2
    · have hb_in : b.val ∈ s.1.2 := by
        by_contra hnot
        have := hcls_out b.val b.isLt hnot
        have := hcls_in a.val a.isLt ha_in
        omega
      have ha_eq_b : a.val = b.val := by
        have hlen1 : s.1.2.length ≤ 1 := by omega
        obtain ⟨u, hu⟩ : ∃ u, s.1.2 = [u] := by
          cases h : s.1.2 with
          | nil => rw [h] at ha_in; simp at ha_in
          | cons u rest =>
            rw [h] at hlen1
            cases rest with
            | nil => exact ⟨u, rfl⟩
            | cons _ _ => simp at hlen1
        rw [hu] at ha_in hb_in
        simp only [List.mem_singleton] at ha_in hb_in
        exact ha_in.trans hb_in.symm
      exact absurd (Fin.ext ha_eq_b.symm) hab
    · have hlt : cls.getD a.val 0 < n / 2 := hcls_out a.val a.isLt ha_in
      obtain ⟨x, y, _, _, _, hiff⟩ := hlayers (cls.getD a.val 0) hlt
      have ha_xy := (hiff a.val a.isLt).mp rfl
      have hb_xy := (hiff b.val b.isLt).mp h1.symm
      have hc_xy := (hiff c.val c.isLt).mp h2.symm
      rcases ha_xy with ha' | ha' <;> rcases hb_xy with hb' | hb' <;>
        rcases hc_xy with hc' | hc'
      · exact absurd (Fin.ext (hb'.trans ha'.symm)) hab
      · exact absurd (Fin.ext (hb'.trans ha'.symm)) hab
      · exact absurd (Fin.ext (hc'.trans ha'.symm)) hac
      · exact Fin.ext (hb'.trans hc'.symm)
      · exact Fin.ext (hb'.trans hc'.symm)
      · exact absurd (Fin.ext (hc'.trans ha'.symm)) hac
      · exact absurd (Fin.ext (hb'.trans ha'.symm)) hab
      · exact absurd (Fin.ext (hb'.trans ha'.symm)) hab
  refine ⟨hTOP, fun u => ?_⟩
  by_cases hu_in : u.val ∈ s.1.2
  · right
    intro v hvu
    rw [inducedRel_poOfLayer]
    have hv_not : v.val ∉ s.1.2 := by
      intro hv_in
      have hlen1 : s.1.2.length ≤ 1 := by omega
      obtain ⟨w, hw⟩ : ∃ w, s.1.2 = [w] := by
        cases h : s.1.2 with
        | nil => rw [h] at hu_in; simp at hu_in
        | cons w rest =>
          rw [h] at hlen1
          cases rest with
          | nil => exact ⟨w, rfl⟩
          | cons _ _ => simp at hlen1
      rw [hw] at hu_in hv_in
      simp only [List.mem_singleton] at hu_in hv_in
      exact hvu (Fin.ext (hv_in.trans hu_in.symm))
    have hlt_v := hcls_out v.val v.isLt hv_not
    have heq_u := hcls_in u.val u.isLt hu_in
    simp only [hvu, ↓reduceIte, show cls.getD v.val 0 < cls.getD u.val 0 by omega]
  · left
    have hlt := hcls_out u.val u.isLt hu_in
    obtain ⟨x, y, hx, hy, hxy, hiff⟩ := hlayers (cls.getD u.val 0) hlt
    have hu_xy := (hiff u.val u.isLt).mp rfl
    rcases hu_xy with hux | huy
    · refine ⟨⟨y, hy⟩, ⟨fun h => hxy (hux.symm.trans (congrArg Fin.val h).symm), ?_⟩, ?_⟩
      · rw [inducedRel_poOfLayer]
        have hne : u ≠ ⟨y, hy⟩ := fun h => hxy (hux.symm.trans (congrArg Fin.val h))
        have hcy : cls.getD y 0 = cls.getD u.val 0 := (hiff y hy).mpr (Or.inr rfl)
        simp only [hne, ↓reduceIte]
        rw [hcy]; simp
      · rintro z ⟨hzu, hpar⟩
        rw [inducedRel_poOfLayer] at hpar
        simp only [hzu.symm, ↓reduceIte] at hpar
        split_ifs at hpar with c1 c2
        have hcz : cls.getD z.val 0 = cls.getD u.val 0 := by omega
        rcases (hiff z.val z.isLt).mp hcz with hzx | hzy
        · exact absurd (Fin.ext (hzx.trans hux.symm)) hzu
        · exact Fin.ext hzy
    · refine ⟨⟨x, hx⟩, ⟨fun h => hxy ((congrArg Fin.val h).trans huy), ?_⟩, ?_⟩
      · rw [inducedRel_poOfLayer]
        have hne : u ≠ ⟨x, hx⟩ := fun h => hxy ((congrArg Fin.val h).symm.trans huy)
        have hcx : cls.getD x 0 = cls.getD u.val 0 := (hiff x hx).mpr (Or.inl rfl)
        simp only [hne, ↓reduceIte]
        rw [hcx]; simp
      · rintro z ⟨hzu, hpar⟩
        rw [inducedRel_poOfLayer] at hpar
        simp only [hzu.symm, ↓reduceIte] at hpar
        split_ifs at hpar with c1 c2
        have hcz : cls.getD z.val 0 = cls.getD u.val 0 := by omega
        rcases (hiff z.val z.isLt).mp hcz with hzx | hzy
        · exact Fin.ext hzx
        · exact absurd (Fin.ext (hzy.trans huy.symm)) hzu

/-! ### Surjectivity: Every PTOP on `Fin n` is Hit by Some `r < numPTOPs n` -/

private theorem unrankPTOP_surjective_aux {n : ℕ} (rank : Fin n → Fin n)
    (hr : Function.Injective rank) :
    ∀ (m t : ℕ), t + m = n / 2 →
      ∀ (avail cls : List ℕ),
        avail.Nodup →
        avail.length = n - 2 * t →
        (∀ w ∈ avail, w < n) →
        (∀ i : Fin n, i.val ∈ avail ↔ 2 * t ≤ (rank i).val) →
        cls.length = n →
        (∀ i : Fin n, i.val ∈ avail → cls.getD i.val 0 = n / 2) →
        (∀ i : Fin n, i.val ∉ avail → cls.getD i.val 0 = (rank i).val / 2) →
        ∃ r < (numPTOPsStep^[m] (1, n - 2 * t)).1,
          ∀ i : Fin n,
            (((unrankPTOPStep n)^[m] (((r, t), avail), cls)).2).getD i.val 0 =
              (rank i).val / 2 := by
  have hbij : Function.Bijective rank := Finite.injective_iff_bijective.mp hr
  intro m
  induction m with
  | zero =>
    intro t ht avail cls hnodup hlen_av hlt_av hav_iff hlen_cls hcls_in hcls_out
    refine ⟨0, by simp, fun i => ?_⟩
    simp only [Function.iterate_zero_apply]
    by_cases hmem : i.val ∈ avail
    · rw [hcls_in i hmem]
      have hge : 2 * t ≤ (rank i).val := (hav_iff i).mp hmem
      have hlt : (rank i).val < n := (rank i).isLt
      omega
    · exact hcls_out i hmem
  | succ m ih =>
    intro t ht avail cls hnodup hlen_av hlt_av hav_iff hlen_cls hcls_in hcls_out
    have ht_lt : t < n / 2 := by omega
    set k := n - 2 * t
    have hk_ge2 : 2 ≤ k := by omega
    set c := k * (k - 1) / 2
    have hc_pos : 0 < c := by
      dsimp only [c]
      have : 1 ≤ k - 1 := by omega
      have : 2 ≤ k * (k - 1) := by nlinarith
      omega
    have h2t_lt : 2 * t < n := by omega
    have h2t1_lt : 2 * t + 1 < n := by omega
    obtain ⟨u₀, hu₀⟩ := hbij.2 ⟨2 * t, h2t_lt⟩
    obtain ⟨v₀, hv₀⟩ := hbij.2 ⟨2 * t + 1, h2t1_lt⟩
    have huv_ne : u₀.val ≠ v₀.val := by
      intro heq
      have : u₀ = v₀ := Fin.ext heq
      subst this
      rw [hu₀] at hv₀
      have hval := congrArg Fin.val hv₀
      dsimp only at hval
      omega
    have hu_mem : u₀.val ∈ avail := (hav_iff u₀).mpr (by rw [hu₀])
    have hv_mem : v₀.val ∈ avail := (hav_iff v₀).mpr (by rw [hv₀]; exact Nat.le_succ _)
    set iu := avail.idxOf u₀.val
    set iv := avail.idxOf v₀.val
    have hiu_lt : iu < k := by rw [← hlen_av]; exact List.idxOf_lt_length_of_mem hu_mem
    have hiv_lt : iv < k := by rw [← hlen_av]; exact List.idxOf_lt_length_of_mem hv_mem
    have hiuv_ne : iu ≠ iv := by
      intro heq
      have h1 : avail[iu]'(by omega) = u₀.val := List.getElem_idxOf (by omega)
      have h2 : avail[iv]'(by omega) = v₀.val := List.getElem_idxOf (by omega)
      have h3 : avail[iu]'(by omega) = avail[iv]'(by omega) := by congr 1
      rw [h1, h2] at h3
      exact huv_ne h3
    obtain ⟨q, hq_lt, hq_eq⟩ := unrankPairIdx_surjective k iu iv hk_ge2 hiu_lt hiv_lt hiuv_ne
    have hav_take : avail.take n = avail := List.take_of_length_le (by omega)
    have hcls_take : cls.take n = cls := List.take_of_length_le (by omega)
    set avail' := avail.filter fun w => (w != u₀.val) && (w != v₀.val)
    set cls' := ((cls.take n).zipIdx).map fun p =>
      if (p.2 == u₀.val) || (p.2 == v₀.val) then min t n else min p.1 n
    have hget_cls' : ∀ i : Fin n,
        cls'.getD i.val 0 = if i.val = u₀.val ∨ i.val = v₀.val then t else cls.getD i.val 0 := by
      intro i
      have hlen_m : cls'.length = n := by
        dsimp only [cls']; rw [List.length_map, List.length_zipIdx, hcls_take, hlen_cls]
      rw [List.getD, List.getElem?_eq_getElem (by rw [hlen_m]; exact i.isLt)]
      dsimp only [Option.getD, cls']
      rw [List.getElem_map, List.getElem_zipIdx, zero_add]
      have hci : (cls.take n)[i.val]'(by rw [hcls_take, hlen_cls]; exact i.isLt) =
          cls.getD i.val 0 := by
        simp only [hcls_take, List.getD, List.getElem?_eq_getElem (by rw [hlen_cls]; exact i.isLt),
          Option.getD]
      rw [hci]
      have htn : min t n = t := Nat.min_eq_left (by omega)
      have hcn : min (cls.getD i.val 0) n = cls.getD i.val 0 := by
        by_cases hmem : i.val ∈ avail
        · rw [hcls_in i hmem]; exact Nat.min_eq_left (by omega)
        · rw [hcls_out i hmem]; have := (rank i).isLt; exact Nat.min_eq_left (by omega)
      by_cases hor : i.val = u₀.val ∨ i.val = v₀.val
      · rcases hor with h | h <;> simp [h, htn]
      · push Not at hor
        have hbu : (i.val == u₀.val) = false := beq_false_of_ne hor.1
        have hbv : (i.val == v₀.val) = false := beq_false_of_ne hor.2
        have hnot : ¬ (i.val = u₀.val ∨ i.val = v₀.val) := by tauto
        simp only [hbu, hbv, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcn, hnot]
    have hav'_iff : ∀ i : Fin n, i.val ∈ avail' ↔ 2 * (t + 1) ≤ (rank i).val := by
      intro i
      simp only [avail', List.mem_filter, Bool.and_eq_true, bne_iff_ne, hav_iff]
      constructor
      · rintro ⟨hge, hnu, hnv⟩
        have h1 : (rank i).val ≠ 2 * t :=
          fun h => hnu (congrArg Fin.val (hr (Fin.ext (h.trans (congrArg Fin.val hu₀).symm))))
        have h2 : (rank i).val ≠ 2 * t + 1 :=
          fun h => hnv (congrArg Fin.val (hr (Fin.ext (h.trans (congrArg Fin.val hv₀).symm))))
        omega
      · intro hge
        refine ⟨by omega, ?_, ?_⟩
        · intro heq
          have : i = u₀ := Fin.ext heq; subst this; rw [hu₀] at hge; dsimp only at hge; omega
        · intro heq
          have : i = v₀ := Fin.ext heq; subst this; rw [hv₀] at hge; dsimp only at hge; omega
    obtain ⟨r_next, hr_next_lt, hih⟩ := ih (t + 1) (by omega) avail' cls'
      (hnodup.filter _)
      (by rw [list_filter_two_nodup_length hnodup hu_mem hv_mem huv_ne, hlen_av]; omega)
      (fun w hw => hlt_av w (List.mem_filter.mp hw).1)
      hav'_iff
      (by dsimp only [cls']; rw [List.length_map, List.length_zipIdx, hcls_take, hlen_cls])
      (fun i hi => by
        rw [hget_cls' i]
        have hf := List.mem_filter.mp hi
        have hnu : i.val ≠ u₀.val := fun h => by rw [h] at hf; simp at hf
        have hnv : i.val ≠ v₀.val := fun h => by rw [h] at hf; simp at hf
        have hnot : ¬ (i.val = u₀.val ∨ i.val = v₀.val) := by tauto
        simp only [hnot, ↓reduceIte]
        exact hcls_in i hf.1)
      (fun i hi => by
        rw [hget_cls' i]
        by_cases hor : i.val = u₀.val ∨ i.val = v₀.val
        · simp only [hor, ↓reduceIte]
          rcases hor with h | h
          · have : i = u₀ := Fin.ext h; subst this; rw [hu₀]; dsimp only; omega
          · have : i = v₀ := Fin.ext h; subst this; rw [hv₀]; dsimp only; omega
        · simp only [hor, ↓reduceIte]
          have hna : i.val ∉ avail := by
            intro ha; apply hi; simp only [avail', List.mem_filter]
            push Not at hor; exact ⟨ha, by simp [hor.1, hor.2]⟩
          exact hcls_out i hna)
    refine ⟨q + c * r_next, ?_, fun i => ?_⟩
    · rw [Function.iterate_succ_apply]
      simp only [numPTOPsStep, one_mul]
      have hk2 : k - 2 = n - 2 * (t + 1) := by omega
      rw [iterate_numPTOPsStep_mul c (k - 2) m, hk2]
      change q + c * r_next < c * (numPTOPsStep^[m] (1, n - 2 * (t + 1))).1
      have hq_lt' : q < c := hq_lt
      have hrn : r_next + 1 ≤ (numPTOPsStep^[m] (1, n - 2 * (t + 1))).1 := by omega
      nlinarith [hq_lt', hrn]
    · rw [Function.iterate_succ_apply]
      have hstep_eq : unrankPTOPStep n (((q + c * r_next, t), avail), cls) =
          (((r_next, t + 1), avail'), cls') := by
        unfold unrankPTOPStep
        have hk_min : min avail.length n = k := by omega
        have hmod : (q + c * r_next) % c = q := by
          rw [mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq_lt]
        have hdiv : (q + c * r_next) / c = r_next := by
          rw [mul_comm, Nat.add_mul_div_right _ _ hc_pos, Nat.div_eq_of_lt hq_lt, zero_add]
        have hq_min : min c q = q := Nat.min_eq_right hq_lt.le
        have ht_min : min (t + 1) n = t + 1 := Nat.min_eq_left (by omega)
        have hxy_pair :
            (avail.getD (unrankPairIdx k q).1 0 = u₀.val ∧
              avail.getD (unrankPairIdx k q).2 0 = v₀.val) ∨
            (avail.getD (unrankPairIdx k q).1 0 = v₀.val ∧
              avail.getD (unrankPairIdx k q).2 0 = u₀.val) := by
          have hgu : avail.getD iu 0 = u₀.val := by
            rw [List.getD, List.getElem?_eq_getElem (by rw [hlen_av]; exact hiu_lt)]
            exact List.getElem_idxOf (by rw [hlen_av]; exact hiu_lt)
          have hgv : avail.getD iv 0 = v₀.val := by
            rw [List.getD, List.getElem?_eq_getElem (by rw [hlen_av]; exact hiv_lt)]
            exact List.getElem_idxOf (by rw [hlen_av]; exact hiv_lt)
          rcases hq_eq with heq | heq <;> rw [heq]
          · exact Or.inl ⟨hgu, hgv⟩
          · exact Or.inr ⟨hgv, hgu⟩
        simp only [hk_min]
        change (((((q + c * r_next) / c, min (t + 1) n),
          (avail.take n).filter fun w =>
            (w != avail.getD (unrankPairIdx k (min c ((q + c * r_next) % c))).1 0) &&
            (w != avail.getD (unrankPairIdx k (min c ((q + c * r_next) % c))).2 0)),
          ((cls.take n).zipIdx).map fun p =>
            if (p.2 == avail.getD (unrankPairIdx k (min c ((q + c * r_next) % c))).1 0) ||
               (p.2 == avail.getD (unrankPairIdx k (min c ((q + c * r_next) % c))).2 0)
            then min t n else min p.1 n)) = (((r_next, t + 1), avail'), cls')
        rw [hdiv, hmod, hq_min, ht_min, hav_take]
        rcases hxy_pair with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]
        · rw [hx, hy]
          congr 1
          · congr 1
            refine List.filter_congr fun w _ => ?_
            exact Bool.and_comm _ _
          · refine List.map_congr_left fun p _ => ?_
            rw [Bool.or_comm]
      rw [hstep_eq]
      exact hih i

/-- **Surjectivity of `unrankPTOP`**: Every PTOP `P` on `Fin n` is realized by `unrankPTOP n r`
for some `r < numPTOPs n`. -/
public theorem unrankPTOP_surjective {n : ℕ} (P : PartialOrder (Fin n)) (hPTOP : IsPTOP P) :
    ∃ r < numPTOPs n,
      poOfLayer (fun i : Fin n => (unrankPTOP n r).getD i.val 0) = P := by
  let g : RelNet (Fin n) := fun x y => if x = y then .eq else .par
  have hg : IsConsistentRelNet g := by
    rw [isConsistentRelNet_iff]
    refine ⟨fun x => by simp [g], fun x y => by by_cases h : x = y <;> simp [g, h, Ne.symm], ?_⟩
    intro x y z hxy hyz
    have hx : x = y := by by_cases h : x = y <;> [exact h; simp [g, h] at hxy]
    have hy : y = z := by by_cases h : y = z <;> [exact h; simp [g, h] at hyz]
    subst hx; subst hy
    simp [g]
  have hnogt : ∀ u v : Fin n, P.lt u v → g u v ≠ .gt := by
    intro u v _
    dsimp only [g]
    split_ifs <;> decide
  let T : LinearOrder (Fin n) := linearOrderOfTOP P hPTOP.1 g hg hnogt
  have hext : ∀ u v, P.le u v → T.le u v := linearOrderOfTOP_extends P hPTOP.1 g hg hnogt
  have hP_eq : ptopOfRank (rankOfLinearOrder T) (rankOfLinearOrder_injective T) = P :=
    ptopOfRank_rankOfLinearOrder_eq hPTOP T hext
  obtain ⟨r, hr_lt, hcls_eq⟩ := unrankPTOP_surjective_aux (rankOfLinearOrder T)
    (rankOfLinearOrder_injective T) (n / 2) 0 (zero_add _)
    (List.range n) (List.replicate n (n / 2))
    List.nodup_range (by simp) (fun w hw => List.mem_range.mp hw)
    (fun i => by simp [i.isLt]) (by simp)
    (fun i _ => by simp [List.getD, i.isLt])
    (fun i hi => absurd (List.mem_range.mpr i.isLt) hi)
  refine ⟨r, by rw [numPTOPs_eq_unbounded]; simpa using hr_lt, ?_⟩
  rw [← hP_eq]
  apply PartialOrder.ext
  intro u v
  rw [@le_iff_eq_or_lt _ (poOfLayer fun i : Fin n => (unrankPTOP n r).getD i.val 0),
    @le_iff_eq_or_lt _ (ptopOfRank (rankOfLinearOrder T) (rankOfLinearOrder_injective T)),
    ptopOfRank_lt_iff]
  change (u = v ∨ (unrankPTOP n r).getD u.val 0 < (unrankPTOP n r).getD v.val 0) ↔
    (u = v ∨ (rankOfLinearOrder T u).val / 2 < (rankOfLinearOrder T v).val / 2)
  rw [show (unrankPTOP n r).getD u.val 0 = (rankOfLinearOrder T u).val / 2 from hcls_eq u,
    show (unrankPTOP n r).getD v.val 0 = (rankOfLinearOrder T v).val / 2 from hcls_eq v]

end Papers.arxiv_2305_15917
