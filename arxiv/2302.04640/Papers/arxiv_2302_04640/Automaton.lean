module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Prefixes of the Fibonacci
   word", arXiv:2302.04640, https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit,
"Prefixes of the Fibonacci word", arXiv:2302.04640 (v1),
https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2302_04640/README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Computability.DFA
public import Papers.arxiv_2302_04640.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walnut First-Order Predicates and the 12-State Fibonacci Automaton

This module formalizes the first-order Walnut predicates and the 12-state deterministic finite
automaton in Fibonacci (`msd_fib`) numeration from Section 2 and Figure 1 of Jeffrey Shallit,
*Prefixes of the Fibonacci word* (`arXiv:2302.04640v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04640.IsEvenFibPos`, `Papers.arxiv_2302_04640.IsAdjFib`,
  `Papers.arxiv_2302_04640.FibFactorEq`, `Papers.arxiv_2302_04640.hasPeriodicSuffix_iff_walnut`
- `Papers.arxiv_2302_04640.WalnutPhi2n`, `Papers.arxiv_2302_04640.walnutPhi2n_iff_eq_floor`,
  `Papers.arxiv_2302_04640.WalnutGood`, `Papers.arxiv_2302_04640.walnutGood_iff_mem_goodSet`
- `Papers.arxiv_2302_04640.IsValidMsdFib`, `Papers.arxiv_2302_04640.msdFibVal`,
  `Papers.arxiv_2302_04640.zeckendorfToMsdFib`, `Papers.arxiv_2302_04640.goodDfa`,
  `Papers.arxiv_2302_04640.goodDfaAccepts`,
  `Papers.arxiv_2302_04640.goodDfaAccepts_iff_not_mem_badSet`,
  `Papers.arxiv_2302_04640.mem_goodDfa_accepts_iff_valid_and_not_mem_badSet`,
  `Papers.arxiv_2302_04640.goodDfaAccepts_zeckendorfToMsdFib_iff`

## Source correspondence

Corresponds to Section 2 and Figure 1 of `arXiv:2302.04640v1`
(`mprop6.tex` and `good.pdf`):
- Section 2, lines 167–202 — `IsEvenFibPos` (`evenfib`), `IsAdjFib` (`adjfib`), `FibFactorEq`
  (`ffactoreq`), `hasPeriodicSuffix_iff_walnut` (`suff`), `WalnutPhi2n` and
  `walnutPhi2n_iff_eq_floor` (`phi2n`), `WalnutGood` and `walnutGood_iff_mem_goodSet` (`good`).
- Section 2, lines 204–245 and Figure 1 (`good.pdf`, ) — `IsValidMsdFib`,
  `msdFibPair`, `msdFibVal`, `zeckendorfToMsdFib`, `goodDfaAccept`, `goodDfaStep`, `goodDfaRun`,
  `goodDfaAccepts`, `goodDfa`, `goodDfa_eval_eq_goodDfaRun`,
  `mem_goodDfa_accepts_iff_goodDfaAccepts`, `goodDfaAccepts_iff_not_mem_badSet`,
  `mem_goodDfa_accepts_iff_valid_and_not_mem_badSet`, `goodDfaAccepts_zeckendorfToMsdFib_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04640

section WalnutPredicates

/-- Predicate asserting that `x` is a positive even-indexed Fibonacci number (`x = F_{2k}` for
some `k ≥ 1`). -/
def IsEvenFibPos (x : ℕ) : Prop := ∃ k ≥ 1, x = Nat.fib (2 * k)
theorem isEvenFibPos_def (x : ℕ) : IsEvenFibPos x = (∃ k ≥ 1, x = Nat.fib (2 * k)) := by rfl
@[simp, grind =]
theorem isEvenFibPos_iff {x : ℕ} : IsEvenFibPos x ↔ ∃ k ≥ 1, x = Nat.fib (2 * k) := by rfl

/-- Predicate asserting that `(x, y)` is a pair of adjacent Fibonacci numbers `(F_{k+1}, F_k)` for
some `k ≥ 1`. -/
def IsAdjFib (x y : ℕ) : Prop := ∃ k ≥ 1, x = Nat.fib (k + 1) ∧ y = Nat.fib k
theorem isAdjFib_def (x y : ℕ) : IsAdjFib x y = (∃ k ≥ 1, x = Nat.fib (k + 1) ∧ y = Nat.fib k) := by
  rfl
@[simp, grind =]
theorem isAdjFib_iff {x y : ℕ} : IsAdjFib x y ↔ ∃ k ≥ 1, x = Nat.fib (k + 1) ∧ y = Nat.fib k := by
  rfl

/-- Factor-equality predicate asserting that the length-`n` factors of the infinite Fibonacci word
starting at indices `i` and `j` coincide. -/
def FibFactorEq (i j n : ℕ) : Prop :=
  ∀ t < n, List.fibonacciWord (i + t) = List.fibonacciWord (j + t)
theorem fibFactorEq_def (i j n : ℕ) :
    FibFactorEq i j n = (∀ t < n, List.fibonacciWord (i + t) = List.fibonacciWord (j + t)) := by rfl
@[simp, grind =]
theorem fibFactorEq_iff {i j n : ℕ} :
    FibFactorEq i j n ↔ ∀ t < n, List.fibonacciWord (i + t) = List.fibonacciWord (j + t) := by rfl

/-- First-order characterization of `HasPeriodicSuffix` in terms of `FibFactorEq`. -/
theorem hasPeriodicSuffix_iff_walnut {n x y : ℕ} :
    HasPeriodicSuffix n x y ↔
      x ≤ n ∧ y ≤ x ∧ 1 ≤ y ∧ FibFactorEq (n - x) (n + y - x) (x - y) := by
  rw [hasPeriodicSuffix_iff, List.hasBoundedPeriod_iff_getElem, fibFactorEq_iff]
  constructor
  · rintro ⟨hxn, hy1, hylen, hper⟩
    simp only [List.length_drop, length_fibPrefix] at hylen hper
    refine ⟨hxn, by omega, hy1, fun t ht ↦ ?_⟩
    have heq := hper t (by omega)
    rw [List.getElem_drop, List.getElem_drop, getElem_fibPrefix, getElem_fibPrefix] at heq
    simpa only [show n - x + (t + y) = n + y - x + t by omega] using heq
  · rintro ⟨hxn, hyx, hy1, hfac⟩
    refine ⟨hxn, hy1, by simp only [List.length_drop, length_fibPrefix]; omega, fun t ht ↦ ?_⟩
    simp only [List.length_drop, length_fibPrefix] at ht
    rw [List.getElem_drop, List.getElem_drop, getElem_fibPrefix, getElem_fibPrefix]
    simpa only [show n + y - x + t = n - x + (t + y) by omega] using hfac t (by omega)

/-- First-order Fibonacci-shift predicate computing `s = ⌊φ^2 * n⌋₊` via two applications of the
Fibonacci successor-shift operator `Nat.fibSuccShift`. -/
def WalnutPhi2n (n s : ℕ) : Prop :=
  (s = 0 ∧ n = 0) ∨
    (1 ≤ n ∧ ∃ x y : ℕ, x = Nat.fibSuccShift (n - 1) ∧ y = Nat.fibSuccShift x ∧ s = y + 2)
theorem walnutPhi2n_def (n s : ℕ) :
    WalnutPhi2n n s = ((s = 0 ∧ n = 0) ∨
      (1 ≤ n ∧ ∃ x y : ℕ, x = Nat.fibSuccShift (n - 1) ∧ y = Nat.fibSuccShift x ∧ s = y + 2)) := by
  rfl
@[simp, grind =]
theorem walnutPhi2n_iff {n s : ℕ} :
    WalnutPhi2n n s ↔ (s = 0 ∧ n = 0) ∨
      (1 ≤ n ∧ ∃ x y : ℕ, x = Nat.fibSuccShift (n - 1) ∧ y = Nat.fibSuccShift x ∧ s = y + 2) := by
  rfl

private lemma fib_add_two_sub_goldenRatio_sq_mul_fib (k : ℕ) :
    (Nat.fib (k + 2) : ℝ) - Real.goldenRatio ^ 2 * (Nat.fib k : ℝ) = Real.goldenConj ^ k := by
  have h1 := Real.fib_succ_sub_goldenRatio_mul_fib k
  have h2 := Real.fib_succ_sub_goldenRatio_mul_fib (k + 1)
  calc (Nat.fib (k + 2) : ℝ) - Real.goldenRatio ^ 2 * (Nat.fib k : ℝ)
      = ((Nat.fib (k + 2) : ℝ) - Real.goldenRatio * (Nat.fib (k + 1) : ℝ)) +
        Real.goldenRatio * ((Nat.fib (k + 1) : ℝ) - Real.goldenRatio * (Nat.fib k : ℝ)) := by ring
    _ = (Real.goldenRatio + Real.goldenConj) * Real.goldenConj ^ k := by rw [h2, h1, pow_succ]; ring
    _ = Real.goldenConj ^ k := by rw [Real.goldenRatio_add_goldenConj, one_mul]
private lemma sum_map_fib_add_two_sub_goldenRatio_sq : ∀ l : List ℕ,
    (((l.map fun k ↦ Nat.fib (k + 2)).sum : ℕ) : ℝ) -
      Real.goldenRatio ^ 2 * (((l.map Nat.fib).sum : ℕ) : ℝ) =
      (l.map fun k ↦ Real.goldenConj ^ k).sum
  | [] => by simp
  | k :: t => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith [fib_add_two_sub_goldenRatio_sq_mul_fib k, sum_map_fib_add_two_sub_goldenRatio_sq t]
private lemma goldenConj_pow_even_pos (m : ℕ) : 0 < Real.goldenConj ^ (2 * m + 2) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]
  exact pow_pos (sq_pos_of_ne_zero Real.goldenConj_ne_zero) (m + 1)
private lemma goldenConj_pow_odd_neg (m : ℕ) : Real.goldenConj ^ (2 * m + 1) < 0 := by
  rw [pow_succ, pow_mul]
  exact mul_neg_of_pos_of_neg
    (pow_pos (sq_pos_of_ne_zero Real.goldenConj_ne_zero) m) Real.goldenConj_neg
private lemma goldenConj_pow_add_two (k : ℕ) :
    Real.goldenConj ^ (k + 2) = Real.goldenConj ^ k + Real.goldenConj ^ (k + 1) := by
  rw [pow_add, Real.goldenConj_sq, pow_succ]; ring
private lemma le_foldr_max_of_mem : ∀ {l : List ℕ} {b k : ℕ}, k ∈ l → k ≤ l.foldr max b
  | _ :: _, _, _, List.Mem.head _ => Nat.le_max_left _ _
  | _ :: _, _, _, List.Mem.tail _ hkt => (le_foldr_max_of_mem hkt).trans (Nat.le_max_right _ _)
private lemma sum_goldenConj_pow_bounds_aux (m : ℕ) :
    ∀ {l : List ℕ}, l.IsZeckendorfRep → (∀ k ∈ l, k ≤ 2 * m + 1) →
      Real.goldenConj ^ (2 * m + 2) - Real.goldenConj ^ 2 ≤
          (l.map fun k ↦ Real.goldenConj ^ k).sum ∧
        (l.map fun k ↦ Real.goldenConj ^ k).sum ≤
          Real.goldenConj ^ (2 * m + 1) - Real.goldenConj := by
  induction m with
  | zero =>
    rintro (_ | ⟨a, t⟩) hl hb; · simp
    have := hl.two_le_of_mem List.mem_cons_self; have := hb a List.mem_cons_self; omega
  | succ m ih =>
    intro l hl hb
    have he := goldenConj_pow_even_pos m; have ho := goldenConj_pow_odd_neg (m + 1)
    rw [Nat.mul_succ] at hb ho ⊢
    have hr1 := goldenConj_pow_add_two (2 * m + 1); have hr2 := goldenConj_pow_add_two (2 * m + 2)
    by_cases hsmall : ∀ k ∈ l, k ≤ 2 * m + 1
    · obtain ⟨h1, h2⟩ := ih hl hsmall; exact ⟨by linarith, by linarith⟩
    · rcases l with _ | ⟨a, t⟩; · exact (hsmall (by simp)).elim
      have ha_le : a ≤ 2 * m + 3 := hb a List.mem_cons_self
      have ht_le : ∀ k ∈ t, k ≤ 2 * m + 1 := fun k hk ↦ by
        have := (List.pairwise_cons.mp hl.pairwise_add_two_le).1 k hk; omega
      have ha_gt : 2 * m + 1 < a := by
        by_contra hle
        exact hsmall fun k hk ↦ (List.mem_cons.mp hk).elim (fun _ ↦ by omega) (ht_le k)
      obtain ⟨h1, h2⟩ := ih hl.of_cons ht_le; simp only [List.map_cons, List.sum_cons]
      rcases (show a = 2 * m + 2 ∨ a = 2 * m + 3 by omega) with rfl | rfl <;>
        exact ⟨by linarith, by linarith⟩
private lemma sum_goldenConj_pow_bounds {l : List ℕ} (hl : l.IsZeckendorfRep) :
    -Real.goldenConj ^ 2 < (l.map fun k ↦ Real.goldenConj ^ k).sum ∧
      (l.map fun k ↦ Real.goldenConj ^ k).sum < -Real.goldenConj := by
  set m := l.foldr max 0
  obtain ⟨h1, h2⟩ := sum_goldenConj_pow_bounds_aux m hl fun k hk ↦ by
    have := le_foldr_max_of_mem (b := 0) hk; omega
  exact ⟨by linarith [goldenConj_pow_even_pos m], by linarith [goldenConj_pow_odd_neg m]⟩

/-- Equivalence between the Fibonacci-shift relation `WalnutPhi2n n s` and the floor formula
`s = ⌊φ^2 * n⌋₊`. -/
theorem walnutPhi2n_iff_eq_floor (n s : ℕ) :
    WalnutPhi2n n s ↔ s = ⌊Real.goldenRatio ^ 2 * (n : ℝ)⌋₊ := by
  rw [walnutPhi2n_iff]; rcases eq_zero_or_pos n with rfl | hn; · simp
  let m := n - 1; let y := Nat.fibSuccShift (Nat.fibSuccShift m)
  suffices hfloor : ⌊Real.goldenRatio ^ 2 * (n : ℝ)⌋₊ = y + 2 by
    rw [hfloor]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ (hn.ne' h0.2).elim)
      (fun ⟨_, _, _, hx, hy, hs⟩ ↦ by subst hx hy; exact hs),
      fun hs ↦ Or.inr ⟨hn, _, _, rfl, rfl, hs⟩⟩
  have hy_sum : y = (m.zeckendorf.map fun k ↦ Nat.fib (k + 2)).sum := by
    dsimp only [y]
    rw [Nat.fibSuccShift_def, Nat.zeckendorf_fibSuccShift, List.map_map, Function.comp_def]
  have hdiff := sum_map_fib_add_two_sub_goldenRatio_sq m.zeckendorf
  rw [← hy_sum, Nat.sum_zeckendorf_fib] at hdiff
  obtain ⟨hlow, hhigh⟩ := sum_goldenConj_pow_bounds (Nat.isZeckendorfRep_zeckendorf m)
  rw [Nat.floor_eq_iff (by positivity), show n = m + 1 by omega]; push_cast
  constructor <;>
    linarith [Real.goldenRatio_sq, Real.goldenConj_sq, Real.goldenRatio_add_goldenConj]

/-- First-order Walnut predicate asserting that `fibPrefix n` has a suffix of length `x` and
period `y` with `⌊φ^2 * y⌋₊ < x`. -/
def WalnutGood (n : ℕ) : Prop :=
  ∃ x y z : ℕ, HasPeriodicSuffix n x y ∧ WalnutPhi2n y z ∧ z < x
theorem walnutGood_def (n : ℕ) :
    WalnutGood n = (∃ x y z : ℕ, HasPeriodicSuffix n x y ∧ WalnutPhi2n y z ∧ z < x) := by rfl
@[simp, grind =]
theorem walnutGood_iff {n : ℕ} :
    WalnutGood n ↔ ∃ x y z : ℕ, HasPeriodicSuffix n x y ∧ WalnutPhi2n y z ∧ z < x := by rfl

/-- Equivalence between the first-order Walnut predicate `WalnutGood n` and membership
`n ∈ goodSet`. -/
theorem walnutGood_iff_mem_goodSet (n : ℕ) : WalnutGood n ↔ n ∈ goodSet := by
  rw [walnutGood_iff, mem_goodSet_iff_exists_hasPeriodicSuffix]
  refine exists_congr fun x ↦ exists_congr fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨z, hxy, hz, hzx⟩; rw [walnutPhi2n_iff_eq_floor] at hz; subst hz
    have hy_pos : 0 < (y : ℝ) := Nat.cast_pos.mpr (hasPeriodicSuffix_iff.mp hxy).2.pos
    exact ⟨hxy, (lt_div_iff₀ hy_pos).mpr ((Nat.floor_lt (by positivity)).mp hzx)⟩
  · rintro ⟨hxy, hlt⟩
    have hy_pos : 0 < (y : ℝ) := Nat.cast_pos.mpr (hasPeriodicSuffix_iff.mp hxy).2.pos
    exact ⟨_, hxy, (walnutPhi2n_iff_eq_floor _ _).mpr rfl,
      (Nat.floor_lt (by positivity)).mpr ((lt_div_iff₀ hy_pos).mp hlt)⟩

end WalnutPredicates

section FibonacciAutomaton

private lemma fib_step (a b c : ℕ) (hb : b = a + 1) (hc : c = a + 2) :
    Nat.fib c = Nat.fib a + Nat.fib b := by subst hb hc; exact Nat.fib_add_two
private lemma fib_succ_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    Nat.fib (i + 1) = Nat.fib (i - 1) + Nat.fib i :=
  fib_step (i - 1) i (i + 1) (by omega) (by omega)

/-- A bitstring `w : List Bool` is a valid `msd_fib` representation if it contains no two adjacent
`true` bits. -/
def IsValidMsdFib (w : List Bool) : Prop := w.IsChain (fun a b ↦ ¬(a = true ∧ b = true))
theorem isValidMsdFib_def (w : List Bool) :
    IsValidMsdFib w = w.IsChain (fun a b ↦ ¬(a = true ∧ b = true)) := by rfl
@[grind =]
theorem isValidMsdFib_iff {w : List Bool} :
    IsValidMsdFib w ↔ w.IsChain (fun a b ↦ ¬(a = true ∧ b = true)) := by rfl

/-- Decidability of `IsValidMsdFib w`. -/
instance instDecidableIsValidMsdFib (w : List Bool) : Decidable (IsValidMsdFib w) := by
  rw [isValidMsdFib_def]; infer_instance

@[simp] theorem isValidMsdFib_nil : IsValidMsdFib [] := by simp [isValidMsdFib_iff]
@[simp] theorem isValidMsdFib_singleton (b : Bool) : IsValidMsdFib [b] := by cases b <;> decide

private lemma isValidMsdFib_cons_iff {b : Bool} {w : List Bool} :
    IsValidMsdFib (b :: w) ↔ IsValidMsdFib w ∧ (b = true → w.head? ≠ some true) := by
  rw [isValidMsdFib_iff, isValidMsdFib_iff, List.isChain_cons]
  rcases w with _ | ⟨c, t⟩; · simp
  simp only [List.head?_cons, Option.mem_some_iff, ne_eq, Option.some.injEq, forall_eq']; tauto
private lemma isValidMsdFib_append_singleton_iff {w : List Bool} {b : Bool} :
    IsValidMsdFib (w ++ [b]) ↔ IsValidMsdFib w ∧ (b = true → w.getLast? ≠ some true) := by
  induction w with
  | nil => simp [isValidMsdFib_iff]
  | cons a t ih =>
    rw [List.cons_append, isValidMsdFib_cons_iff, ih, isValidMsdFib_cons_iff]
    rcases t with _ | ⟨c, u⟩
    · simp only [List.nil_append, List.head?_cons, List.head?_nil, List.getLast?_singleton,
        ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true, implies_true, and_true,
        isValidMsdFib_nil, true_and]; tauto
    · simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; tauto

/-- Pair evaluation `(v₀, v₁)` of a Fibonacci bitstring `w : List Bool` computed left-to-right,
where `v₀` weights bit `i` by `F_{|w| + 1 - i}` and `v₁` weights bit `i` by `F_{|w| - i}`. -/
@[expose]
def msdFibPair (w : List Bool) : ℕ × ℕ :=
  w.foldl (fun p b ↦ (p.1 + p.2 + b.toNat, p.1 + b.toNat)) (0, 0)
theorem msdFibPair_def (w : List Bool) :
    msdFibPair w = w.foldl (fun p b ↦ (p.1 + p.2 + b.toNat, p.1 + b.toNat)) (0, 0) := rfl
@[simp] theorem msdFibPair_nil : msdFibPair [] = (0, 0) := rfl
theorem msdFibPair_append_singleton (w : List Bool) (b : Bool) :
    msdFibPair (w ++ [b]) =
      ((msdFibPair w).1 + (msdFibPair w).2 + b.toNat, (msdFibPair w).1 + b.toNat) := by
  simp [msdFibPair_def]

/-- Most-significant-digit-first Fibonacci value `\sum_{i < |w|} w_i F_{|w| + 1 - i}` of a
bitstring `w : List Bool`. -/
def msdFibVal (w : List Bool) : ℕ :=
  ∑ i : Fin w.length, if w[i] then Nat.fib (w.length + 1 - i.1) else 0
theorem msdFibVal_def (w : List Bool) :
    msdFibVal w = ∑ i : Fin w.length, if w[i] then Nat.fib (w.length + 1 - i.1) else 0 := by rfl
@[simp] theorem msdFibVal_nil : msdFibVal [] = 0 := by simp [msdFibVal_def]

private lemma msdFibVal_eq_sum_range (w : List Bool) :
    msdFibVal w = ∑ i ∈ Finset.range w.length,
      if w[i]? = some true then Nat.fib (w.length + 1 - i) else 0 := by
  rw [msdFibVal_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.getElem?_eq_getElem i.2]; cases w[i] <;> simp

theorem msdFibVal_cons (b : Bool) (w : List Bool) :
    msdFibVal (b :: w) = (if b then Nat.fib (w.length + 2) else 0) + msdFibVal w := by
  rw [msdFibVal_eq_sum_range, msdFibVal_eq_sum_range, List.length_cons,
    Finset.sum_range_succ', add_comm]
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ, Nat.sub_zero]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [show w.length + 1 + 1 - (i + 1) = w.length + 1 - i by omega])

private def msdFibSnd (w : List Bool) : ℕ :=
  ∑ i ∈ Finset.range w.length, if w[i]? = some true then Nat.fib (w.length - i) else 0
private lemma msdFibPair_eq_sums (w : List Bool) :
    msdFibPair w = (msdFibVal w, msdFibSnd w) := by
  induction w using List.reverseRecOn with
  | nil => simp [msdFibVal_def, msdFibSnd]
  | append_singleton w b ih =>
    rw [msdFibPair_append_singleton, ih, msdFibVal_eq_sum_range, msdFibVal_eq_sum_range]
    unfold msdFibSnd
    ext <;> dsimp only <;>
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    · rw [show w.length + 1 + 1 - w.length = 2 by omega, ← Finset.sum_add_distrib]
      have hb : (if some b = some true then Nat.fib 2 else 0) = b.toNat := by cases b <;> rfl
      rw [hb]; apply congrArg (· + b.toNat); symm; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < w.length := Finset.mem_range.mp hi
      rw [List.getElem?_append_left hi']; split_ifs
      · rw [show w.length + 1 + 1 - i = (w.length - i) + 2 by omega, Nat.fib_add_two,
          show w.length - i + 1 = w.length + 1 - i by omega, Nat.add_comm]
      · rfl
    · rw [Nat.add_sub_cancel_left]
      have hb : (if some b = some true then Nat.fib 1 else 0) = b.toNat := by cases b <;> rfl
      rw [hb]; apply congrArg (· + b.toNat); symm; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [List.getElem?_append_left (Finset.mem_range.mp hi)]

/-- The first component of `msdFibPair w` equals `msdFibVal w`. -/
theorem fst_msdFibPair_eq_msdFibVal (w : List Bool) : (msdFibPair w).1 = msdFibVal w := by
  rw [msdFibPair_eq_sums]

private lemma msdFibVal_lt_fib_length_add_two :
    ∀ {w : List Bool}, IsValidMsdFib w → msdFibVal w < Nat.fib (w.length + 2)
  | [], _ => by simp
  | [b], _ => by rw [msdFibVal_cons, msdFibVal_nil]; cases b <;> decide
  | b :: c :: t, hw => by
    rw [isValidMsdFib_cons_iff] at hw; cases b
    · rw [msdFibVal_cons]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact (msdFibVal_lt_fib_length_add_two hw.1).trans_le (Nat.fib_mono (by simp))
    · have hc : c = false := by simpa using hw.2 rfl
      subst hc; rw [isValidMsdFib_cons_iff] at hw
      have iht := msdFibVal_lt_fib_length_add_two hw.1.1
      rw [msdFibVal_cons, msdFibVal_cons]
      simp only [↓reduceIte, Bool.false_eq_true, zero_add, List.length_cons]
      have := fib_step (t.length + 2) (t.length + 1 + 2) (t.length + 1 + 1 + 2) rfl (by omega)
      omega
private lemma eq_of_msdFibVal_eq_of_length_eq {w₁ w₂ : List Bool}
    (hw₁ : IsValidMsdFib w₁) (hw₂ : IsValidMsdFib w₂)
    (hlen : w₁.length = w₂.length) (hval : msdFibVal w₁ = msdFibVal w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ <;> simp_all
  | cons b₁ t₁ ih =>
    rcases w₂ with _ | ⟨b₂, t₂⟩; · simp at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [isValidMsdFib_cons_iff] at hw₁ hw₂; rw [msdFibVal_cons, msdFibVal_cons, hlen] at hval
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval; rw [ih hw₁.1 hw₂.1 hlen hval]
    · have ht := msdFibVal_lt_fib_length_add_two hw₁.1; rw [hlen] at ht
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval; omega
    · have ht := msdFibVal_lt_fib_length_add_two hw₂.1
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval; omega
    · simp only [↓reduceIte, Nat.add_left_cancel_iff] at hval; rw [ih hw₁.1 hw₂.1 hlen hval]
private lemma msdFibVal_pos_of_normalized {b : Bool} {t : List Bool}
    (h : (b :: t).head? ≠ some false) : b = true ∧ 0 < msdFibVal (b :: t) := by
  cases b; · exact (h rfl).elim
  refine ⟨rfl, ?_⟩; simp only [msdFibVal_cons, ↓reduceIte]
  have := Nat.fib_pos.mpr (show 0 < t.length + 2 by omega); omega
private lemma eq_of_msdFibVal_eq_of_normalized {w₁ w₂ : List Bool}
    (hw₁ : IsValidMsdFib w₁) (hw₂ : IsValidMsdFib w₂)
    (h1 : w₁.head? ≠ some false) (h2 : w₂.head? ≠ some false)
    (hval : msdFibVal w₁ = msdFibVal w₂) : w₁ = w₂ := by
  rcases w₁ with _ | ⟨b₁, t₁⟩ <;> rcases w₂ with _ | ⟨b₂, t₂⟩
  · rfl
  · have := (msdFibVal_pos_of_normalized h2).2; simp [msdFibVal_nil] at hval; omega
  · have := (msdFibVal_pos_of_normalized h1).2; simp [msdFibVal_nil] at hval; omega
  · obtain ⟨rfl, _⟩ := msdFibVal_pos_of_normalized h1
    obtain ⟨rfl, _⟩ := msdFibVal_pos_of_normalized h2
    have hu₁ := msdFibVal_lt_fib_length_add_two hw₁
    have hu₂ := msdFibVal_lt_fib_length_add_two hw₂
    have hv₁ : Nat.fib (t₁.length + 2) ≤ msdFibVal (true :: t₁) := by simp [msdFibVal_cons]
    have hv₂ : Nat.fib (t₂.length + 2) ≤ msdFibVal (true :: t₂) := by simp [msdFibVal_cons]
    simp only [List.length_cons] at hu₁ hu₂
    have hlen : t₁.length = t₂.length := by
      rcases lt_trichotomy t₁.length t₂.length with hlt | heq | hgt
      · have := Nat.fib_mono (show t₁.length + 1 + 2 ≤ t₂.length + 2 by omega); omega
      · exact heq
      · have := Nat.fib_mono (show t₂.length + 1 + 2 ≤ t₁.length + 2 by omega); omega
    exact eq_of_msdFibVal_eq_of_length_eq hw₁ hw₂ (by simp [hlen]) hval
private lemma exists_replicate_false_append_normalized {w : List Bool} (hw : IsValidMsdFib w) :
    ∃ k : ℕ, ∃ w' : List Bool,
      w = List.replicate k false ++ w' ∧ IsValidMsdFib w' ∧ w'.head? ≠ some false := by
  induction w with
  | nil => exact ⟨0, [], by simp, isValidMsdFib_nil, by simp⟩
  | cons b t ih =>
    rw [isValidMsdFib_cons_iff] at hw; cases b
    · obtain ⟨k, w', rfl, hw', hhead⟩ := ih hw.1
      exact ⟨k + 1, w', by simp [List.replicate_succ], hw', hhead⟩
    · exact ⟨0, true :: t, by simp, isValidMsdFib_cons_iff.mpr hw, by simp⟩

/-- Canonical encoder sending `n : ℕ` to its normalized `msd_fib` bitstring of length
`n.greatestFib - 1` via `n.zeckendorf`. -/
def zeckendorfToMsdFib (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin (n.greatestFib - 1) ↦ decide ((n.greatestFib - i.1) ∈ n.zeckendorf)
theorem zeckendorfToMsdFib_def (n : ℕ) : zeckendorfToMsdFib n =
    List.ofFn fun i : Fin (n.greatestFib - 1) ↦ decide ((n.greatestFib - i.1) ∈ n.zeckendorf) := by
  rfl

private lemma not_mem_and_succ_mem_of_pairwise :
    ∀ {l : List ℕ}, l.Pairwise (fun a b ↦ b + 2 ≤ a) → ∀ {x : ℕ}, x ∈ l → x + 1 ∈ l → False
  | [], _, _, hx, _ => by simp at hx
  | a :: t, hl, x, hx, hx1 => by
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hx1 with h1 | hx1t
    · omega
    · have := hl.1 (x + 1) hx1t; omega
    · have := hl.1 x hxt; omega
    · exact not_mem_and_succ_mem_of_pairwise hl.2 hxt hx1t

/-- For every `n : ℕ`, `zeckendorfToMsdFib n` is a valid `msd_fib` bitstring. -/
@[simp]
theorem isValidMsdFib_zeckendorfToMsdFib (n : ℕ) : IsValidMsdFib (zeckendorfToMsdFib n) := by
  rw [isValidMsdFib_iff, List.isChain_iff_getElem]; intro i hi
  simp only [zeckendorfToMsdFib_def, List.length_ofFn, List.getElem_ofFn, decide_eq_true_eq] at hi ⊢
  rintro ⟨h0, h1⟩; rw [show n.greatestFib - i = (n.greatestFib - (i + 1)) + 1 by omega] at h0
  exact not_mem_and_succ_mem_of_pairwise
    (Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le h1 h0

private lemma sum_range_fib_mem_eq_sum_map {N : ℕ} :
    ∀ {l : List ℕ}, l.Nodup → (∀ k ∈ l, 2 ≤ k ∧ k ≤ N) →
      (∑ i ∈ Finset.range (N - 1), if N - i ∈ l then Nat.fib (N - i) else 0) =
        (l.map Nat.fib).sum
  | [], _, _ => by simp
  | a :: t, hnodup, hbounds => by
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha2, haN⟩ := hbounds a List.mem_cons_self
    have hi₀ : N - a ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hi₀, show N - (N - a) = a by omega,
      ite_eq_left_iff.mpr (fun h ↦ (h List.mem_cons_self).elim), List.map_cons, List.sum_cons,
      ← sum_range_fib_mem_eq_sum_map hnodup.2 fun k hk ↦ hbounds k (List.mem_cons_of_mem a hk)]
    congr 1; conv_rhs => rw [← Finset.add_sum_erase _ _ hi₀]
    rw [show N - (N - a) = a by omega, ite_eq_right_iff.mpr (fun h ↦ (hnodup.1 h).elim), zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hne, hi_lt⟩ := Finset.mem_erase.mp hi; have := Finset.mem_range.mp hi_lt
    simp [show N - i ≠ a by omega]

/-- Evaluating `msdFibVal` on `zeckendorfToMsdFib n` recovers `n`. -/
@[simp]
theorem msdFibVal_zeckendorfToMsdFib (n : ℕ) : msdFibVal (zeckendorfToMsdFib n) = n := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp [zeckendorfToMsdFib_def, Nat.greatestFib_eq_zero.mpr rfl]
  · have hgf : 2 ≤ n.greatestFib := Nat.le_greatestFib.mpr hn
    have hrep := Nat.isZeckendorfRep_zeckendorf n
    rw [msdFibVal_eq_sum_range, zeckendorfToMsdFib_def, List.length_ofFn]
    trans ∑ i ∈ Finset.range (n.greatestFib - 1),
        if n.greatestFib - i ∈ n.zeckendorf then Nat.fib (n.greatestFib - i) else 0
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi'), List.getElem_ofFn]
      simp [show n.greatestFib - 1 + 1 - i = n.greatestFib - i by omega]
    · rw [sum_range_fib_mem_eq_sum_map hrep.nodup fun k hk ↦ ⟨hrep.two_le_of_mem hk,
        Nat.le_greatestFib.mpr <| by
          rw [← Nat.sum_zeckendorf_fib n]; exact List.le_sum_of_mem (List.mem_map_of_mem hk)⟩,
        Nat.sum_zeckendorf_fib]

/-- Accepting-state predicate of the 12-state Fibonacci DFA (`{8, 9, 11}`). -/
@[expose]
def goodDfaAccept (q : Fin 12) : Bool :=
  match q.1 with | 8 | 9 | 11 => true | _ => false

/-- Partial transition function of the 12-state Fibonacci DFA recognizing valid `msd_fib`
representations of elements of `goodSet`. -/
@[expose]
def goodDfaStep (q : Fin 12) (b : Bool) : Option (Fin 12) :=
  match q.1, b with
  | 0, false => some 0 | 0, true => some 1 | 1, false => some 2 | 1, true => none
  | 2, false => some 3 | 2, true => some 1 | 3, false => some 4 | 3, true => some 5
  | 4, false => some 6 | 4, true => some 7 | 5, false => some 4 | 5, true => none
  | 6, false => some 8 | 6, true => some 9 | 7, false => some 10 | 7, true => none
  | 8, false => some 6 | 8, true => some 9 | 9, false => some 11 | 9, true => none
  | 10, false => some 11 | 10, true => some 7 | 11, false => some 11 | 11, true => some 9
  | _, _ => none

/-- Execution of the 12-state Fibonacci DFA from initial state `0` on a bitstring `w`. -/
@[expose] def goodDfaRun (w : List Bool) : Option (Fin 12) := w.foldlM goodDfaStep 0

/-- Boolean acceptance predicate of the 12-state Fibonacci DFA on a bitstring `w`. -/
@[expose]
def goodDfaAccepts (w : List Bool) : Bool :=
  match goodDfaRun w with | some q => goodDfaAccept q | none => false

private lemma goodDfaRun_nil : goodDfaRun [] = some 0 := rfl
private lemma goodDfaRun_cons_false (w : List Bool) : goodDfaRun (false :: w) = goodDfaRun w := rfl
private lemma goodDfaRun_append_singleton (w : List Bool) (b : Bool) :
    goodDfaRun (w ++ [b]) = (goodDfaRun w).bind fun q ↦ goodDfaStep q b := by simp [goodDfaRun]
private lemma goodDfaRun_replicate_false_append :
    ∀ (k : ℕ) (w : List Bool), goodDfaRun (List.replicate k false ++ w) = goodDfaRun w
  | 0, _ => by simp
  | k + 1, w => by
    rw [List.replicate_succ, List.cons_append, goodDfaRun_cons_false,
      goodDfaRun_replicate_false_append]
private lemma msdFibVal_replicate_false_append :
    ∀ (k : ℕ) (w : List Bool), msdFibVal (List.replicate k false ++ w) = msdFibVal w
  | 0, _ => by simp
  | k + 1, w => by
    rw [List.replicate_succ, List.cons_append, msdFibVal_cons]
    simpa using msdFibVal_replicate_false_append k w
private lemma goodDfaRun_valid {w : List Bool} (hw : IsValidMsdFib w) :
    ∃ q : Fin 12,
      goodDfaRun w = some q ∧ (q ∈ ({1, 5, 7, 9} : Set (Fin 12)) ↔ w.getLast? = some true) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, rfl, by decide⟩
  | append_singleton w b ih =>
    rw [isValidMsdFib_append_singleton_iff] at hw; obtain ⟨q, hrun, hlast⟩ := ih hw.1
    rw [goodDfaRun_append_singleton, hrun, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_singleton]
    cases b
    · fin_cases q <;> exact ⟨_, rfl, by decide⟩
    · have hnot : q ∉ ({1, 5, 7, 9} : Set (Fin 12)) := fun hq ↦ hw.2 rfl (hlast.mp hq)
      fin_cases q <;> first | exact ⟨_, rfl, by decide⟩ | exact (hnot (by simp)).elim

private def goodDfaInv (q : Fin 12) (v₀ v₁ : ℕ) : Prop :=
  match q.1 with
  | 0 => v₀ = 0 ∧ v₁ = 0
  | 1 => ∃ m ≥ 1, v₀ + 1 = Nat.fib (2 * m + 1) ∧ v₁ = Nat.fib (2 * m)
  | 2 => ∃ m ≥ 1, v₀ + 1 = Nat.fib (2 * m + 2) ∧ v₁ + 1 = Nat.fib (2 * m + 1)
  | 3 => ∃ m ≥ 1, v₀ + 2 = Nat.fib (2 * m + 3) ∧ v₁ + 1 = Nat.fib (2 * m + 2)
  | 4 => ∃ i ≥ 6, v₀ + 3 = Nat.fib i ∧ v₁ + 2 = Nat.fib (i - 1)
  | 5 => ∃ m ≥ 1, v₀ + 2 = Nat.fib (2 * m + 4) ∧ v₁ + 1 = Nat.fib (2 * m + 3)
  | 6 => ∃ j ≥ 2, ∃ i ≥ 2 * j + 3,
      v₀ + Nat.fib (2 * j + 1) = Nat.fib i ∧ v₁ + Nat.fib (2 * j) = Nat.fib (i - 1)
  | 7 => ∃ m ≥ 1, ∃ i ≥ 2 * m + 5,
      v₀ + Nat.fib (2 * m + 2) + 1 = Nat.fib i ∧ v₁ + Nat.fib (2 * m + 1) = Nat.fib (i - 1)
  | 8 => ∃ j ≥ 2, ∃ i ≥ 2 * j + 4,
      v₀ + Nat.fib (2 * j + 2) = Nat.fib i ∧ v₁ + Nat.fib (2 * j + 1) = Nat.fib (i - 1)
  | 10 => ∃ m ≥ 1, ∃ i ≥ 2 * m + 6,
      v₀ + Nat.fib (2 * m + 3) + 1 = Nat.fib i ∧ v₁ + Nat.fib (2 * m + 2) + 1 = Nat.fib (i - 1)
  | _ => True
private lemma goodDfaStep_inv {q q' : Fin 12} {b : Bool} {v₀ v₁ : ℕ}
    (hinv : goodDfaInv q v₀ v₁) (hstep : goodDfaStep q b = some q') :
    goodDfaInv q' (v₀ + v₁ + b.toNat) (v₀ + b.toNat) := by
  fin_cases q <;> cases b <;> simp only [goodDfaStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;> try trivial
  · rcases hinv with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases hinv with ⟨rfl, rfl⟩; exact ⟨1, le_rfl, by decide, by decide⟩
  · rcases hinv with ⟨m, hm, hv0, hv1⟩; have := fib_step (2 * m) (2 * m + 1) (2 * m + 2) rfl rfl
    exact ⟨m, hm, by simp; omega, by simpa using hv0⟩
  · rcases hinv with ⟨m, hm, hv0, hv1⟩
    have := fib_step (2 * m + 1) (2 * m + 2) (2 * m + 3) rfl rfl
    exact ⟨m, hm, by simp; omega, by simpa using hv0⟩
  · rcases hinv with ⟨m, hm, hv0, hv1⟩
    have := fib_step (2 * m + 1) (2 * m + 2) (2 * m + 3) rfl rfl
    exact ⟨m + 1, by omega, by rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; simp; omega,
      by rw [show 2 * (m + 1) = 2 * m + 2 by omega]; simp; omega⟩
  · rcases hinv with ⟨m, hm, hv0, hv1⟩
    have := fib_step (2 * m + 2) (2 * m + 3) (2 * m + 4) rfl rfl
    exact ⟨2 * m + 4, by omega, by simp; omega,
      by rw [show 2 * m + 4 - 1 = 2 * m + 3 by omega]; simp; omega⟩
  · rcases hinv with ⟨m, hm, hv0, hv1⟩
    have := fib_step (2 * m + 2) (2 * m + 3) (2 * m + 4) rfl rfl
    exact ⟨m, hm, by simp; omega, by simp; omega⟩
  · rcases hinv with ⟨i, hi, hv0, hv1⟩; have := fib_succ_of_two_le (i := i) (by omega)
    exact ⟨2, le_rfl, i + 1, by omega, by change (v₀ + v₁ + 0) + 5 = Nat.fib (i + 1); omega,
      by change (v₀ + 0) + 3 = Nat.fib i; omega⟩
  · rcases hinv with ⟨i, hi, hv0, hv1⟩; have := fib_succ_of_two_le (i := i) (by omega)
    exact ⟨1, le_rfl, i + 1, by omega, by change (v₀ + v₁ + 1) + 3 + 1 = Nat.fib (i + 1); omega,
      by change (v₀ + 1) + 2 = Nat.fib i; omega⟩
  · rcases hinv with ⟨m, hm, hv0, hv1⟩
    have := fib_step (2 * m + 3) (2 * m + 4) (2 * m + 5) rfl rfl
    exact ⟨2 * m + 5, by omega, by simp; omega,
      by rw [show 2 * m + 5 - 1 = 2 * m + 4 by omega]; simp; omega⟩
  · rcases hinv with ⟨j, hj, i, hi, hv0, hv1⟩; have := fib_succ_of_two_le (i := i) (by omega)
    have := fib_step (2 * j) (2 * j + 1) (2 * j + 2) rfl rfl
    exact ⟨j, hj, i + 1, by omega, by simp; omega, by simp; omega⟩
  · rcases hinv with ⟨m, hm, i, hi, hv0, hv1⟩; have := fib_succ_of_two_le (i := i) (by omega)
    have := fib_step (2 * m + 1) (2 * m + 2) (2 * m + 3) rfl rfl
    exact ⟨m, hm, i + 1, by omega, by simp; omega, by simp; omega⟩
  · rcases hinv with ⟨j, hj, i, hi, hv0, hv1⟩; have := fib_succ_of_two_le (i := i) (by omega)
    have := fib_step (2 * j + 1) (2 * j + 2) (2 * j + 3) rfl rfl
    exact ⟨j + 1, by omega, i + 1, by omega,
      by rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]; simp; omega,
      by rw [show 2 * (j + 1) = 2 * j + 2 by omega]; simp; omega⟩
  · rcases hinv with ⟨m, hm, i, hi, hv0, hv1⟩; have := fib_succ_of_two_le (i := i) (by omega)
    have := fib_step (2 * m + 2) (2 * m + 3) (2 * m + 4) rfl rfl
    exact ⟨m + 1, by omega, i + 1, by omega,
      by rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega]; simp; omega,
      by rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; simp; omega⟩
private lemma goodDfaRun_inv {w : List Bool} {q : Fin 12} (hrun : goodDfaRun w = some q) :
    goodDfaInv q (msdFibPair w).1 (msdFibPair w).2 := by
  induction w using List.reverseRecOn generalizing q with
  | nil => rw [goodDfaRun_nil, Option.some.injEq] at hrun; subst hrun; exact ⟨rfl, rfl⟩
  | append_singleton w b ih =>
    rw [goodDfaRun_append_singleton] at hrun
    rcases h : goodDfaRun w with _ | q₀ <;> rw [h] at hrun
    · simp at hrun
    · rw [msdFibPair_append_singleton]; exact goodDfaStep_inv (ih h) hrun
private lemma bad_of_goodDfaInv_reject {q : Fin 12} {v₀ v₁ : ℕ}
    (hrej : goodDfaAccept q = false) (hinv : goodDfaInv q v₀ v₁) :
    v₀ < 2 ∨ v₀ ∈ badSet1 ∨ v₀ ∈ badSet2 := by
  have b1 (i j : ℕ) (hj : 3 ≤ j) (hji : j + 2 ≤ i) (h : v₀ = Nat.fib i - Nat.fib j - 1) :
      v₀ < 2 ∨ v₀ ∈ badSet1 ∨ v₀ ∈ badSet2 :=
    Or.inr (Or.inl (mem_badSet1_iff.mpr ⟨i, by omega, j, hj, by omega, h⟩))
  have b2 (i j : ℕ) (hj : 1 ≤ j) (hji : 2 * j + 3 ≤ i)
      (h : v₀ = Nat.fib i - Nat.fib (2 * j + 1)) : v₀ < 2 ∨ v₀ ∈ badSet1 ∨ v₀ ∈ badSet2 :=
    Or.inr (Or.inr (mem_badSet2_iff.mpr ⟨i, by omega, j, hj, by omega, h⟩))
  fin_cases q <;> simp only [goodDfaAccept, Bool.true_eq_false] at hrej
  · rcases hinv with ⟨rfl, _⟩; exact Or.inl (by omega)
  · rcases hinv with ⟨m, hm, hv0, _⟩; rcases eq_or_lt_of_le hm with rfl | hm2
    · change v₀ + 1 = 2 at hv0; exact Or.inl (by omega)
    · have := fib_step (2 * m) (2 * m + 1) (2 * m + 2) rfl rfl
      exact b1 (2 * m + 2) (2 * m) (by omega) (by omega) (by omega)
  · rcases hinv with ⟨m, hm, hv0, _⟩; have := fib_step (2 * m + 1) (2 * m + 2) (2 * m + 3) rfl rfl
    exact b1 (2 * m + 3) (2 * m + 1) (by omega) (by omega) (by omega)
  · rcases hinv with ⟨m, _, hv0, _⟩
    exact b2 (2 * m + 3) 1 le_rfl (by omega) (by change v₀ = Nat.fib (2 * m + 3) - 2; omega)
  · rcases hinv with ⟨i, hi, hv0, _⟩
    exact b1 i 3 le_rfl (by omega) (by change v₀ = Nat.fib i - 2 - 1; omega)
  · rcases hinv with ⟨m, _, hv0, _⟩
    exact b2 (2 * m + 4) 1 le_rfl (by omega) (by change v₀ = Nat.fib (2 * m + 4) - 2; omega)
  · rcases hinv with ⟨j, hj, i, hi, hv0, _⟩; exact b2 i j (by omega) hi (by omega)
  · rcases hinv with ⟨m, hm, i, hi, hv0, _⟩; exact b1 i (2 * m + 2) (by omega) (by omega) (by omega)
  · rcases hinv with ⟨m, hm, i, hi, hv0, _⟩; exact b1 i (2 * m + 3) (by omega) (by omega) (by omega)

private def ValidRunAdd (w : List Bool) (q : Fin 12) (c₀ a₀ c₁ a₁ : ℕ) : Prop :=
  IsValidMsdFib w ∧ goodDfaRun w = some q ∧
    (msdFibPair w).1 + c₀ = Nat.fib a₀ ∧ (msdFibPair w).2 + c₁ = Nat.fib a₁
private lemma ValidRunAdd.of_eq {w : List Bool} {q : Fin 12} {c₀ a₀ c₁ a₁ c₀' a₀' c₁' a₁' : ℕ}
    (h : ValidRunAdd w q c₀ a₀ c₁ a₁) (hc0 : c₀ = c₀') (ha0 : a₀ = a₀') (hc1 : c₁ = c₁')
    (ha1 : a₁ = a₁') : ValidRunAdd w q c₀' a₀' c₁' a₁' := by subst hc0 ha0 hc1 ha1; exact h
private lemma step_false {w : List Bool} {q : Fin 12} {c₀ a c₁ : ℕ} (q' : Fin 12)
    (h : ValidRunAdd w q c₀ (a + 1) c₁ a) (hs : goodDfaStep q false = some q') :
    ValidRunAdd (w ++ [false]) q' (c₀ + c₁) (a + 2) c₀ (a + 1) := by
  rcases h with ⟨hw, hr, hv0, hv1⟩
  refine ⟨isValidMsdFib_append_singleton_iff.mpr ⟨hw, by simp⟩,
    by simp [goodDfaRun_append_singleton, hr, hs], ?_, ?_⟩ <;>
    rw [msdFibPair_append_singleton] <;> have := Nat.fib_add_two (n := a) <;> simp <;> omega
private lemma step_true {w : List Bool} {q : Fin 12} {c₀ a c₁ : ℕ} (q' : Fin 12)
    (h : ValidRunAdd w q (c₀ + 1) (a + 1) c₁ a) (hlast : w.getLast? = some false)
    (hs : goodDfaStep q true = some q') :
    ValidRunAdd (w ++ [true]) q' (c₀ + c₁) (a + 2) c₀ (a + 1) := by
  rcases h with ⟨hw, hr, hv0, hv1⟩
  refine ⟨isValidMsdFib_append_singleton_iff.mpr ⟨hw, fun _ ↦ by rw [hlast]; decide⟩,
    by simp [goodDfaRun_append_singleton, hr, hs], ?_, ?_⟩ <;>
    rw [msdFibPair_append_singleton] <;> have := Nat.fib_add_two (n := a) <;> simp <;> omega

private def wordState1 : ℕ → List Bool
  | 0 => [true]
  | k + 1 => (wordState1 k ++ [false]) ++ [true]
private lemma wordState1_spec (k : ℕ) :
    ValidRunAdd (wordState1 k) 1 1 (2 * k + 3) 0 (2 * k + 2) := by
  induction k with
  | zero => exact ⟨by decide, rfl, by decide, by decide⟩
  | succ k ih =>
    rw [wordState1]; have h2 := step_false 2 ih rfl
    refine (step_true 1 (c₀ := 0) h2 (by simp) rfl).of_eq ?_ ?_ ?_ ?_ <;> omega
private def wordState4 (i₀ : ℕ) : List Bool :=
  if i₀ % 2 = 0 then (((wordState1 ((i₀ - 6) / 2) ++ [false]) ++ [false]) ++ [false])
  else ((((wordState1 ((i₀ - 7) / 2) ++ [false]) ++ [false]) ++ [true]) ++ [false])
private lemma wordState4_spec {i₀ : ℕ} (hi₀ : 6 ≤ i₀) :
    ValidRunAdd (wordState4 i₀) 4 3 i₀ 2 (i₀ - 1) ∧ (wordState4 i₀).getLast? = some false := by
  unfold wordState4; split_ifs with heven
  · refine ⟨(step_false 4 (step_false 3 (step_false 2 (wordState1_spec ((i₀ - 6) / 2)) rfl) rfl)
      rfl).of_eq rfl ?_ rfl ?_, by simp⟩ <;> omega
  · have h3 := step_false 3 (step_false 2 (wordState1_spec ((i₀ - 7) / 2)) rfl) rfl
    refine ⟨(step_false 4 (step_true 5 (c₀ := 1) h3 (by simp) rfl) rfl).of_eq rfl ?_ rfl ?_,
      by simp⟩ <;> omega
private def wordState6 (i₀ : ℕ) : ℕ → List Bool
  | 0 => wordState4 i₀ ++ [false]
  | d + 1 => (wordState6 i₀ d ++ [false]) ++ [false]
private lemma wordState6_spec {i₀ : ℕ} (hi₀ : 6 ≤ i₀) (d : ℕ) :
    ValidRunAdd (wordState6 i₀ d) 6
      (Nat.fib (2 * d + 5)) (i₀ + 2 * d + 1) (Nat.fib (2 * d + 4)) (i₀ + 2 * d) := by
  induction d with
  | zero =>
    rw [wordState6]
    have h4 := (wordState4_spec hi₀).1.of_eq rfl (a₀' := (i₀ - 1) + 1) (by omega) rfl rfl
    refine (step_false 6 h4 rfl).of_eq rfl ?_ rfl ?_ <;> omega
  | succ d ih =>
    rw [wordState6]
    have := fib_step (2 * d + 4) (2 * d + 5) (2 * (d + 1) + 4) rfl (by omega)
    have := fib_step (2 * d + 5) (2 * (d + 1) + 4) (2 * (d + 1) + 5) (by omega) (by omega)
    refine (step_false 6 (step_false 8 ih rfl) rfl).of_eq ?_ ?_ ?_ ?_ <;> omega
private def wordState7 (i₀ : ℕ) : ℕ → List Bool
  | 0 => wordState4 i₀ ++ [true]
  | d + 1 => (wordState7 i₀ d ++ [false]) ++ [true]
private lemma wordState7_spec {i₀ : ℕ} (hi₀ : 6 ≤ i₀) (d : ℕ) :
    ValidRunAdd (wordState7 i₀ d) 7
      (Nat.fib (2 * d + 4) + 1) (i₀ + 2 * d + 1) (Nat.fib (2 * d + 3)) (i₀ + 2 * d) := by
  induction d with
  | zero =>
    rw [wordState7]; obtain ⟨h4, hlast4⟩ := wordState4_spec hi₀
    have h4' := h4.of_eq rfl (a₀' := (i₀ - 1) + 1) (by omega) rfl rfl
    refine (step_true 7 (c₀ := 2) h4' hlast4 rfl).of_eq rfl ?_ rfl ?_ <;> omega
  | succ d ih =>
    rw [wordState7]
    have := fib_step (2 * d + 3) (2 * d + 4) (2 * (d + 1) + 3) rfl (by omega)
    have := fib_step (2 * d + 4) (2 * (d + 1) + 3) (2 * (d + 1) + 4) (by omega) (by omega)
    have h10 := (step_false 10 ih rfl).of_eq
      (c₀' := (Nat.fib (2 * d + 4) + Nat.fib (2 * d + 3)) + 1) (by omega) rfl rfl rfl
    refine (step_true 7 h10 (by simp) rfl).of_eq ?_ ?_ ?_ ?_ <;> omega
private lemma mk_reject_of_add {w : List Bool} {q : Fin 12} {c₀ a₀ c₁ a₁ n : ℕ}
    (h : ValidRunAdd w q c₀ a₀ c₁ a₁) (hrej : goodDfaAccept q = false)
    (hn : n = Nat.fib a₀ - c₀) :
    ∃ w : List Bool, IsValidMsdFib w ∧ msdFibVal w = n ∧ goodDfaAccepts w = false := by
  rcases h with ⟨hw, hr, hv0, _⟩
  exact ⟨w, hw, by rw [← fst_msdFibPair_eq_msdFibVal]; omega, by simp [goodDfaAccepts, hr, hrej]⟩
private lemma exists_rejecting_valid_word {n : ℕ} (hbad : n < 2 ∨ n ∈ badSet1 ∨ n ∈ badSet2) :
    ∃ w : List Bool, IsValidMsdFib w ∧ msdFibVal w = n ∧ goodDfaAccepts w = false := by
  rcases hbad with hlt2 | hb1 | hb2
  · interval_cases n
    · exact ⟨[], isValidMsdFib_nil, msdFibVal_nil, rfl⟩
    · exact ⟨[true], by decide, by decide, rfl⟩
  · rcases mem_badSet1_iff.mp hb1 with ⟨i, hi, j, hj3, hji, rfl⟩
    rcases eq_or_lt_of_le hji with rfl | hjlt
    · have hij : Nat.fib i - Nat.fib (i - 2) - 1 = Nat.fib (i - 1) - 1 := by
        have := fib_step (i - 2) (i - 1) i (by omega) (by omega); omega
      rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact mk_reject_of_add (wordState1_spec (m - 2)) rfl
          (by rw [hij, show 2 * (m - 2) + 3 = m + m - 1 by omega])
      · exact mk_reject_of_add (step_false 2 (wordState1_spec (m - 2)) rfl) rfl
          (by rw [hij, show 2 * (m - 2) + 4 = 2 * m + 1 - 1 by omega])
    · rcases eq_or_lt_of_le hj3 with rfl | hj4
      · exact mk_reject_of_add (wordState4_spec (i₀ := i) (by omega)).1 rfl
          (by change Nat.fib i - 2 - 1 = Nat.fib i - 3; omega)
      · set i₀ := i + 3 - j; have hi₀ : 6 ≤ i₀ := by omega
        rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact mk_reject_of_add (wordState7_spec hi₀ (m - 2)) rfl
            (by rw [show i₀ + 2 * (m - 2) + 1 = i by omega,
              show 2 * (m - 2) + 4 = m + m by omega]; omega)
        · have h10 := step_false 10 (wordState7_spec hi₀ (m - 2)) rfl
          have := fib_step (2 * (m - 2) + 3) (2 * (m - 2) + 4) (2 * m + 1) (by omega) (by omega)
          exact mk_reject_of_add h10 rfl (by rw [show i₀ + 2 * (m - 2) + 2 = i by omega]; omega)
  · rcases mem_badSet2_iff.mp hb2 with ⟨i, hi, j, hj1, hji, rfl⟩
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h3 := step_false 3 (step_false 2 (wordState1_spec (m - 3)) rfl) rfl
        exact mk_reject_of_add (step_true 5 (c₀ := 1) h3 (by simp) rfl) rfl
          (by change Nat.fib (m + m) - 2 = _; rw [show 2 * (m - 3) + 6 = m + m by omega])
      · have h3 := step_false 3 (step_false 2 (wordState1_spec (m - 2)) rfl) rfl
        exact mk_reject_of_add h3 rfl
          (by change Nat.fib (2 * m + 1) - 2 = _; rw [show 2 * (m - 2) + 5 = 2 * m + 1 by omega])
    · exact mk_reject_of_add (wordState6_spec (i₀ := i + 3 - 2 * j) (by omega) (j - 2)) rfl
        (by rw [show i + 3 - 2 * j + 2 * (j - 2) + 1 = i by omega,
          show 2 * (j - 2) + 5 = 2 * j + 1 by omega])

/-- Characterization of the 12-state Fibonacci DFA on valid `msd_fib` bitstrings: `goodDfaAccepts w`
is `true` if and only if `msdFibVal w ≥ 2` and `msdFibVal w` lies in neither `badSet1` nor
`badSet2`. -/
theorem goodDfaAccepts_iff_not_mem_badSet {w : List Bool} (hw : IsValidMsdFib w) :
    goodDfaAccepts w = true ↔
      2 ≤ msdFibVal w ∧ msdFibVal w ∉ badSet1 ∧ msdFibVal w ∉ badSet2 := by
  constructor
  · intro hacc; by_contra hnot
    have hbad : msdFibVal w < 2 ∨ msdFibVal w ∈ badSet1 ∨ msdFibVal w ∈ badSet2 := by
      rw [← not_le]; tauto
    obtain ⟨u, hu, huval, hurej⟩ := exists_rejecting_valid_word hbad
    obtain ⟨k₁, w', rfl, hw', hhead₁⟩ := exists_replicate_false_append_normalized hw
    obtain ⟨k₂, u', rfl, hu', hhead₂⟩ := exists_replicate_false_append_normalized hu
    rw [msdFibVal_replicate_false_append] at huval
    have heq : w' = u' := eq_of_msdFibVal_eq_of_normalized hw' hu' hhead₁ hhead₂
      (by rw [← msdFibVal_replicate_false_append k₁ w', huval])
    have hacc_eq : goodDfaAccepts (List.replicate k₁ false ++ w') =
        goodDfaAccepts (List.replicate k₂ false ++ u') := by
      simp only [goodDfaAccepts, goodDfaRun_replicate_false_append, heq]
    rw [hacc_eq, hurej] at hacc; exact Bool.false_ne_true hacc
  · rintro ⟨h2, hb1, hb2⟩
    obtain ⟨q, hrun, _⟩ := goodDfaRun_valid hw
    have hinv := goodDfaRun_inv hrun; rw [fst_msdFibPair_eq_msdFibVal] at hinv
    simp only [goodDfaAccepts, hrun]
    rcases hacc : goodDfaAccept q with _ | _
    · rcases bad_of_goodDfaInv_reject hacc hinv with hlt | hmem1 | hmem2
      · omega
      · exact (hb1 hmem1).elim
      · exact (hb2 hmem2).elim
    · rfl

/-- On canonical Zeckendorf bitstrings `zeckendorfToMsdFib n`, the 12-state Fibonacci DFA accepts
if and only if `2 ≤ n`, `n ∉ badSet1`, and `n ∉ badSet2`. -/
theorem goodDfaAccepts_zeckendorfToMsdFib_iff (n : ℕ) :
    goodDfaAccepts (zeckendorfToMsdFib n) = true ↔
      2 ≤ n ∧ n ∉ badSet1 ∧ n ∉ badSet2 := by
  simpa using goodDfaAccepts_iff_not_mem_badSet (isValidMsdFib_zeckendorfToMsdFib n)

/-- The 12-state Figure 1 automaton as a canonical Mathlib `DFA` over `Bool` with state space
`Option (Fin 12)` (`some q` for the 12 states of Figure 1 and `none` for the rejecting sink on
invalid `11` transitions). -/
def goodDfa : DFA Bool (Option (Fin 12)) where
  step s b := s.bind fun q ↦ goodDfaStep q b
  start := some 0
  accept := {s | ∃ q, s = some q ∧ goodDfaAccept q = true}

/-- Evaluating `goodDfa` on any bitstring `w` coincides with `goodDfaRun w`. -/
theorem goodDfa_eval_eq_goodDfaRun (w : List Bool) :
    goodDfa.eval w = goodDfaRun w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [DFA.eval_append_singleton, ih, goodDfaRun_append_singleton]
    rfl

/-- Acceptance by the Mathlib `DFA` `goodDfa` agrees with the Boolean predicate `goodDfaAccepts`. -/
theorem mem_goodDfa_accepts_iff_goodDfaAccepts (w : List Bool) :
    w ∈ goodDfa.accepts ↔ goodDfaAccepts w = true := by
  rw [DFA.mem_accepts, goodDfa_eval_eq_goodDfaRun]
  cases h : goodDfaRun w <;> simp [goodDfa, goodDfaAccepts, h]

private lemma isValidMsdFib_of_goodDfaRun_isSome {w : List Bool} {q : Fin 12}
    (hrun : goodDfaRun w = some q) : IsValidMsdFib w := by
  induction w using List.reverseRecOn generalizing q with
  | nil => exact isValidMsdFib_nil
  | append_singleton w b ih =>
    rw [goodDfaRun_append_singleton] at hrun
    rcases hw : goodDfaRun w with _ | q₀ <;> rw [hw] at hrun
    · simp at hrun
    · have hval : IsValidMsdFib w := ih hw
      rw [isValidMsdFib_append_singleton_iff]
      refine ⟨hval, fun hb hlast ↦ ?_⟩
      subst hb
      obtain ⟨q₁, hrun₁, hlast₁⟩ := goodDfaRun_valid hval
      rw [hw, Option.some.injEq] at hrun₁
      subst hrun₁
      have hmem : q₀ ∈ ({1, 5, 7, 9} : Set (Fin 12)) := hlast₁.mpr hlast
      rcases hmem with rfl | rfl | rfl | rfl <;> simp [goodDfaStep] at hrun

/-- Unconditional language characterization of `goodDfa`: a bitstring `w : List Bool` is accepted
by `goodDfa` if and only if `w` is a valid `msd_fib` representation of an integer `n ≥ 2` lying in
neither `badSet1` nor `badSet2`. -/
theorem mem_goodDfa_accepts_iff_valid_and_not_mem_badSet (w : List Bool) :
    w ∈ goodDfa.accepts ↔
      IsValidMsdFib w ∧ 2 ≤ msdFibVal w ∧ msdFibVal w ∉ badSet1 ∧ msdFibVal w ∉ badSet2 := by
  rw [mem_goodDfa_accepts_iff_goodDfaAccepts]
  constructor
  · intro hacc
    rcases hrun : goodDfaRun w with _ | q
    · simp [goodDfaAccepts, hrun] at hacc
    · have hw : IsValidMsdFib w := isValidMsdFib_of_goodDfaRun_isSome hrun
      exact ⟨hw, (goodDfaAccepts_iff_not_mem_badSet hw).mp hacc⟩
  · rintro ⟨hw, hrest⟩
    exact (goodDfaAccepts_iff_not_mem_badSet hw).mpr hrest

end FibonacciAutomaton

end Papers.arxiv_2302_04640
