module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proving properties of
   some greedily-defined integer recurrences via automata theory", arXiv:2308.06544,
   https://arxiv.org/abs/2308.06544, DOI: https://doi.org/10.1016/j.tcs.2023.114363. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.Synchronized
public import PaperLib.NumberTheory.Beatty.Zeckendorf

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Hofstadter's Married Functions: Fibonacci Automata and Stoll's Closed Forms

In *Gödel, Escher, Bach* (1979), Douglas Hofstadter introduced the coupled "married" sequences
$a, b : \mathbb{N} \to \mathbb{N}$ (OEIS A005378 and A005379) via $a(0) = 1$, $b(0) = 0$, and
$$b(n) = n - a(b(n - 1)), \qquad a(n) = n - b(a(n - 1)) \qquad (n \ge 1).$$

Following Section 6.1 of Jeffrey Shallit, *Proving properties of some greedily-defined integer
recurrences via automata theory* (`arXiv:2308.06544`), this module constructs `hofstadterA`
and `hofstadterB` directly from their step-by-step mutual recurrence, proves Stoll's closed
forms $a(n) = \lfloor (n + 1)\alpha \rfloor + \varepsilon_1(n)$ and
$b(n) = \lfloor (n + 1)\alpha \rfloor - \varepsilon_2(n)$ for $\alpha = (\sqrt{5} - 1)/2$, derives
monotonicity, surjectivity, and the shifted Zeckendorf evaluation `hofstadterA_sub_two_add_two`,
and verifies under standard Lean axioms that the Fibonacci automata `ha` and `hb` compute $a(n)$
and $b(n)$ in synchronized Zeckendorf numeration, along with initial values ($0 \le n \le 18$).

## Main declarations

* `hofstadterA`, `hofstadterB`, `hofstadterA_zero`, `hofstadterB_zero`,
  `hofstadterB_succ`, `hofstadterA_succ`, `hofstadterB_of_pos`,
  `hofstadterA_of_pos`, `hofstadterA_hofstadterB_le_succ`,
  `hofstadterB_hofstadterA_le_succ`, `hofstadterB_intCast_of_pos`,
  `hofstadterA_intCast_of_pos`: genuine mutual recurrence, non-truncation guards, and exact
  $\mathbb{Z}$-valued recurrences.
* `stollEps1`, `stollEps2`, `stollEps2_le_fibPredShift`,
  `hofstadterA_eq_fibPredShift_add_stollEps1`, `hofstadterB_eq_fibPredShift_sub_stollEps2`,
  `hofstadterA_eq_natFloor_add_stollEps1`, `hofstadterB_eq_natFloor_sub_stollEps2`,
  `hofstadterA_eq_floor_add_stollEps1`, `hofstadterB_eq_floor_sub_stollEps2`: Stoll's
  Fibonacci indicators and closed forms.
* `hofstadterA_mono`, `hofstadterB_mono`, `hofstadterA_succ_eq_or`,
  `hofstadterB_succ_eq_or`, `hofstadterA_surjective_pos`, `hofstadterB_surjective`,
  `hofstadterA_sub_two_add_two`: structural properties and Zeckendorf formula for
  $a(n - 2) + 2$.
* `hofstadterHaDFA`, `computesZeckendorfFun_hofstadterHaDFA`, `hofstadterHbDFA`,
  `computesZeckendorfFun_hofstadterHbDFA`, `hofstadterA_table_values`,
  `hofstadterB_table_values`: verified Fibonacci-synchronized automata and initial values.

## Source correspondence

* `arXiv:2308.06544` (`venkat2.tex`), Section 6.1:
  * Mutual recurrence system (lines 575–582): `hofstadterA`, `hofstadterB`,
    `hofstadterB_of_pos`, `hofstadterA_of_pos`, `hofstadterB_intCast_of_pos`,
    `hofstadterA_intCast_of_pos`.
  * Table 3 (`\label{tab10}`, lines 584–595): `hofstadterA_table_values`,
    `hofstadterB_table_values`.
  * Figure 5 (`\label{fig5}`, `ha.pdf` and `hb.pdf`, lines 597–608): `hofstadterHaDFA`,
    `computesZeckendorfFun_hofstadterHaDFA`, `hofstadterHbDFA`,
    `computesZeckendorfFun_hofstadterHbDFA`.
  * Stoll's closed-form theorem (lines 610–647): `stollEps1`, `stollEps2`,
    `hofstadterA_eq_floor_add_stollEps1`, `hofstadterB_eq_floor_sub_stollEps2`,
    `hofstadterA_eq_natFloor_add_stollEps1`, `hofstadterB_eq_natFloor_sub_stollEps2`,
    `hofstadterA_eq_fibPredShift_add_stollEps1`,
    `hofstadterB_eq_fibPredShift_sub_stollEps2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06544

open Automata Nat

/-! ### Genuine mutual recurrence construction of Hofstadter's married functions -/

private def hofstadterHistory : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 0)]
  | n + 1 =>
    let h := hofstadterHistory n; let p := h[n]?.getD (1, 0)
    let bNext := (n + 1) - (h[p.snd]?.getD (1, 0)).fst; let h' := h ++ [(0, bNext)]
    h ++ [((n + 1) - (h'[p.fst]?.getD (1, 0)).snd, bNext)]

/-- Hofstadter's married sequence $a(n)$ (OEIS A005378), defined by $a(0) = 1$, $b(0) = 0$, and
$b(n) = n - a(b(n - 1))$, $a(n) = n - b(a(n - 1))$ for $n \ge 1$. -/
def hofstadterA (n : ℕ) : ℕ := ((hofstadterHistory n)[n]?.getD (1, 0)).fst
/-- Hofstadter's married sequence $b(n)$ (OEIS A005379), defined by $a(0) = 1$, $b(0) = 0$, and
$b(n) = n - a(b(n - 1))$, $a(n) = n - b(a(n - 1))$ for $n \ge 1$. -/
def hofstadterB (n : ℕ) : ℕ := ((hofstadterHistory n)[n]?.getD (1, 0)).snd

private lemma length_hofstadterHistory (n : ℕ) : (hofstadterHistory n).length = n + 1 := by
  induction n with | zero => rfl | succ n ih => simp [hofstadterHistory, ih]
private lemma hofstadterHistory_prefix {m n : ℕ} (hmn : m ≤ n) :
    hofstadterHistory m <+: hofstadterHistory n := by
  induction n with
  | zero => exact (by omega : m = 0) ▸ List.prefix_rfl
  | succ n ih => exact (eq_or_lt_of_le hmn).elim (fun h ↦ h ▸ List.prefix_rfl) fun _ ↦
      (ih (by omega)).trans (List.prefix_append _ _)
private lemma getElem?_hofstadterHistory_self (n : ℕ) :
    (hofstadterHistory n)[n]? = some (hofstadterA n, hofstadterB n) := by
  have hlt : n < (hofstadterHistory n).length := by rw [length_hofstadterHistory]; omega
  rw [hofstadterA, hofstadterB, List.getElem?_eq_getElem hlt]; rfl
private lemma getElem?_hofstadterHistory {m n : ℕ} (hmn : m ≤ n) :
    (hofstadterHistory n)[m]? = some (hofstadterA m, hofstadterB m) := by
  obtain ⟨t, ht⟩ := hofstadterHistory_prefix hmn
  have hlt : m < (hofstadterHistory m).length := by rw [length_hofstadterHistory]; omega
  rw [← ht, List.getElem?_append_left hlt, getElem?_hofstadterHistory_self]

/-- Initial value `hofstadterA 0 = 1`. -/
@[simp, grind =] theorem hofstadterA_zero : hofstadterA 0 = 1 := by rfl
/-- Initial value `hofstadterB 0 = 0`. -/
@[simp, grind =] theorem hofstadterB_zero : hofstadterB 0 = 0 := by rfl

/-- Upper bound `hofstadterB n ≤ n` for every natural number `n`. -/
theorem hofstadterB_le (n : ℕ) : hofstadterB n ≤ n := by
  rcases n with _ | m; · simp
  dsimp only [hofstadterB, hofstadterHistory]
  rw [List.getElem?_append_right (by rw [length_hofstadterHistory]),
    length_hofstadterHistory, Nat.sub_self]; exact Nat.sub_le (m + 1) _
/-- For `1 ≤ n`, `hofstadterA n ≤ n`. -/
theorem hofstadterA_le_of_pos {n : ℕ} (hn : 1 ≤ n) : hofstadterA n ≤ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; dsimp only [hofstadterA, hofstadterHistory]
  rw [List.getElem?_append_right (by rw [length_hofstadterHistory]),
    length_hofstadterHistory, Nat.sub_self]; exact Nat.sub_le (m + 1) _
/-- Upper bound `hofstadterA n ≤ n + 1` for every natural number `n`. -/
theorem hofstadterA_le_succ (n : ℕ) : hofstadterA n ≤ n + 1 :=
  (Nat.eq_zero_or_pos n).elim (fun h ↦ by simp [h]) fun hn ↦
    (hofstadterA_le_of_pos hn).trans (Nat.le_succ n)

private lemma hofstadterHistory_succ (n : ℕ) : hofstadterHistory (n + 1) =
    let bNext := n + 1 - hofstadterA (hofstadterB n); let h' := hofstadterHistory n ++ [(0, bNext)]
    hofstadterHistory n ++ [(n + 1 - (h'[hofstadterA n]?.getD (1, 0)).snd, bNext)] := by
  dsimp only [hofstadterHistory]; rw [getElem?_hofstadterHistory_self n, Option.getD_some,
    getElem?_hofstadterHistory (hofstadterB_le n), Option.getD_some]

/-- Successor recurrence `hofstadterB (n + 1) = n + 1 - hofstadterA (hofstadterB n)`. -/
@[simp] theorem hofstadterB_succ (n : ℕ) :
    hofstadterB (n + 1) = n + 1 - hofstadterA (hofstadterB n) := by
  rw [hofstadterB, hofstadterHistory_succ]; dsimp only
  rw [List.getElem?_append_right (by rw [length_hofstadterHistory]),
    length_hofstadterHistory, Nat.sub_self]; rfl
/-- Successor recurrence `hofstadterA (n + 1) = n + 1 - hofstadterB (hofstadterA n)`. -/
@[simp] theorem hofstadterA_succ (n : ℕ) :
    hofstadterA (n + 1) = n + 1 - hofstadterB (hofstadterA n) := by
  rw [hofstadterA, hofstadterHistory_succ]; dsimp only
  rw [List.getElem?_append_right (by rw [length_hofstadterHistory]),
    length_hofstadterHistory, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rcases lt_or_eq_of_le (hofstadterA_le_succ n) with hlt | heq
  · rw [List.getElem?_append_left (by rw [length_hofstadterHistory]; exact hlt),
      getElem?_hofstadterHistory (by omega)]; rfl
  · rw [heq, List.getElem?_append_right (by rw [length_hofstadterHistory]),
      length_hofstadterHistory, Nat.sub_self, hofstadterB_succ]; rfl

/-- Explicit recursive characterization of `hofstadterA`. -/
theorem hofstadterA_def (n : ℕ) :
    hofstadterA n = match n with | 0 => 1 | m + 1 => m + 1 - hofstadterB (hofstadterA m) := by
  cases n with | zero => rfl | succ m => exact hofstadterA_succ m
/-- Explicit recursive characterization of `hofstadterB`. -/
theorem hofstadterB_def (n : ℕ) :
    hofstadterB n = match n with | 0 => 0 | m + 1 => m + 1 - hofstadterA (hofstadterB m) := by
  cases n with | zero => rfl | succ m => exact hofstadterB_succ m
/-- Recurrence equation $b(n) = n - a(b(n - 1))$ for $1 \le n$. -/
theorem hofstadterB_of_pos {n : ℕ} (hn : 1 ≤ n) :
    hofstadterB n = n - hofstadterA (hofstadterB (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp
/-- Recurrence equation $a(n) = n - b(a(n - 1))$ for $1 \le n$. -/
theorem hofstadterA_of_pos {n : ℕ} (hn : 1 ≤ n) :
    hofstadterA n = n - hofstadterB (hofstadterA (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp

end Papers.arxiv_2308_06544

end

public section

namespace Papers.arxiv_2308_06544

open Automata Nat

/-! ### Stoll's indicator functions and closed-form identities -/

/-- Computable decidability of `∃ k ≥ 1, n = fib (2 * k) - 1` via `k < n + 2`. -/
scoped instance instDecidableExistsEvenFibSubOne (n : ℕ) :
    Decidable (∃ k ≥ 1, n = fib (2 * k) - 1) :=
  decidable_of_iff (∃ k < n + 2, 1 ≤ k ∧ n = fib (2 * k) - 1) ⟨fun ⟨k, _, hk1, hnk⟩ ↦ ⟨k, hk1, hnk⟩,
    fun ⟨k, hk1, hnk⟩ ↦ ⟨k, by have := le_fib_add_one (2 * k); omega, hk1, hnk⟩⟩
/-- Computable decidability of `∃ k ≥ 1, n = fib (2 * k + 1) - 1` via `k < n + 2`. -/
scoped instance instDecidableExistsOddFibSubOne (n : ℕ) :
    Decidable (∃ k ≥ 1, n = fib (2 * k + 1) - 1) :=
  decidable_of_iff (∃ k < n + 2, 1 ≤ k ∧ n = fib (2 * k + 1) - 1)
    ⟨fun ⟨k, _, hk1, hnk⟩ ↦ ⟨k, hk1, hnk⟩,
      fun ⟨k, hk1, hnk⟩ ↦ ⟨k, by have := le_fib_add_one (2 * k + 1); omega, hk1, hnk⟩⟩

/-- Stoll's first Fibonacci indicator $\varepsilon_1(n)$, equal to $1$ if $n = F_{2k} - 1$ for
some $k \ge 1$ and $0$ otherwise. -/
def stollEps1 (n : ℕ) : ℕ := if ∃ k ≥ 1, n = fib (2 * k) - 1 then 1 else 0
/-- Definitional unfolding of `stollEps1`. -/
theorem stollEps1_def (n : ℕ) : stollEps1 n = if ∃ k ≥ 1, n = fib (2 * k) - 1 then 1 else 0 := by
  rfl
/-- `stollEps1 n = 1` iff `n = fib (2 * k) - 1` for some `k ≥ 1`. -/
theorem stollEps1_eq_one_iff {n : ℕ} : stollEps1 n = 1 ↔ ∃ k ≥ 1, n = fib (2 * k) - 1 := by
  rw [stollEps1_def]; split_ifs with h <;> simp [h]
/-- `stollEps1 n = 0` iff `n` is not of the form `fib (2 * k) - 1` (`k ≥ 1`). -/
theorem stollEps1_eq_zero_iff {n : ℕ} : stollEps1 n = 0 ↔ ¬ ∃ k ≥ 1, n = fib (2 * k) - 1 := by
  rw [stollEps1_def]; split_ifs with h <;> simp [h]
/-- `stollEps1 n` is at most `1`. -/
theorem stollEps1_le_one (n : ℕ) : stollEps1 n ≤ 1 := by rw [stollEps1_def]; split_ifs <;> omega

/-- Stoll's second Fibonacci indicator $\varepsilon_2(n)$, equal to $1$ if $n = F_{2k + 1} - 1$ for
some $k \ge 1$ and $0$ otherwise. -/
def stollEps2 (n : ℕ) : ℕ := if ∃ k ≥ 1, n = fib (2 * k + 1) - 1 then 1 else 0
/-- Definitional unfolding of `stollEps2`. -/
theorem stollEps2_def (n : ℕ) :
    stollEps2 n = if ∃ k ≥ 1, n = fib (2 * k + 1) - 1 then 1 else 0 := by rfl
/-- `stollEps2 n = 1` iff `n = fib (2 * k + 1) - 1` for some `k ≥ 1`. -/
theorem stollEps2_eq_one_iff {n : ℕ} : stollEps2 n = 1 ↔ ∃ k ≥ 1, n = fib (2 * k + 1) - 1 := by
  rw [stollEps2_def]; split_ifs with h <;> simp [h]
/-- `stollEps2 n = 0` iff `n` is not of the form `fib (2 * k + 1) - 1` (`k ≥ 1`). -/
theorem stollEps2_eq_zero_iff {n : ℕ} : stollEps2 n = 0 ↔ ¬ ∃ k ≥ 1, n = fib (2 * k + 1) - 1 := by
  rw [stollEps2_def]; split_ifs with h <;> simp [h]
/-- `stollEps2 n` is at most `1`. -/
theorem stollEps2_le_one (n : ℕ) : stollEps2 n ≤ 1 := by rw [stollEps2_def]; split_ifs <;> omega
/-- Non-truncation bound `stollEps2 n ≤ fibPredShift n` for all `n : ℕ`. -/
theorem stollEps2_le_fibPredShift (n : ℕ) : stollEps2 n ≤ fibPredShift n := by
  rw [stollEps2_def]; split_ifs with h
  · rcases h with ⟨k, hk, rfl⟩
    rw [fibPredShift_fib_two_mul_add_one_sub_one]; exact fib_pos.mpr (by omega)
  · exact Nat.zero_le _

private lemma pos_of_mem_zeckendorf {n k : ℕ} (h : k ∈ n.zeckendorf) : 1 ≤ n :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
private lemma two_le_of_fib_two_mul_sub_one_pos {k : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ fib (2 * k) - 1) :
    2 ≤ k := by
  by_contra hlt; have hk1 : k = 1 := by omega
  simp [hk1] at hp
private lemma stollEps1_eq_zero_of_ne_one {n : ℕ} (h : stollEps1 n ≠ 1) : stollEps1 n = 0 := by
  have := stollEps1_le_one n; omega
private lemma stollEps2_eq_zero_of_ne_one {n : ℕ} (h : stollEps2 n ≠ 1) : stollEps2 n = 0 := by
  have := stollEps2_le_one n; omega
private lemma fibSuccShift_fib_two_mul_add_one_sub_one (m : ℕ) :
    fibSuccShift (fib (2 * m + 1) - 1) = fib (2 * (m + 1)) - 1 := by
  apply zeckendorfOrderIso.injective; ext1
  rw [coe_zeckendorfOrderIso_apply, coe_zeckendorfOrderIso_apply, zeckendorf_fibSuccShift,
    zeckendorf_fib_two_mul_add_one_sub_one, zeckendorf_fib_two_mul_sub_one (by omega),
    List.map_reverse, List.map_map]; simp [Function.comp_def]
private lemma two_notMem_zeckendorf_fib_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    2 ∉ (fib (2 * m) - 1).zeckendorf := by
  rw [zeckendorf_fib_two_mul_sub_one hm]
  simp only [List.mem_reverse, List.mem_map, List.mem_range, not_exists, not_and]; omega
private lemma fibSuccShift_fib_two_mul_sub_one_add_one {m : ℕ} (hm : 1 ≤ m) :
    fibSuccShift (fib (2 * m) - 1) + 1 = fib (2 * m + 1) - 1 := by
  apply zeckendorfOrderIso.injective; ext1
  rw [coe_zeckendorfOrderIso_apply, coe_zeckendorfOrderIso_apply,
    zeckendorf_fibSuccShift_add_one (two_notMem_zeckendorf_fib_two_mul_sub_one hm),
    zeckendorf_fib_two_mul_sub_one hm, zeckendorf_fib_two_mul_add_one_sub_one]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show r + 1 - 1 = r by omega, List.range_succ_eq_map]
  simp [List.map_reverse, List.map_map, Function.comp_def, Nat.mul_add]
private lemma two_notMem_zeckendorf_of_stollEps1_eq_one {n : ℕ} (h : stollEps1 n = 1) :
    2 ∉ n.zeckendorf :=
  let ⟨_, hk, hnk⟩ := stollEps1_eq_one_iff.mp h; hnk ▸ two_notMem_zeckendorf_fib_two_mul_sub_one hk
private lemma two_mem_zeckendorf_of_stollEps2_eq_one {n : ℕ} (h : stollEps2 n = 1) :
    2 ∈ n.zeckendorf := by
  rcases stollEps2_eq_one_iff.mp h with ⟨k, hk, rfl⟩
  rw [zeckendorf_fib_two_mul_add_one_sub_one, List.mem_reverse, List.mem_map]
  exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
private lemma stollEps1_eq_zero_of_two_mem {n : ℕ} (h2 : 2 ∈ n.zeckendorf) : stollEps1 n = 0 :=
  stollEps1_eq_zero_of_ne_one fun h1 ↦ two_notMem_zeckendorf_of_stollEps1_eq_one h1 h2
private lemma stollEps2_eq_zero_of_two_notMem {n : ℕ} (h2 : 2 ∉ n.zeckendorf) : stollEps2 n = 0 :=
  stollEps2_eq_zero_of_ne_one fun h1 ↦ h2 (two_mem_zeckendorf_of_stollEps2_eq_one h1)
private lemma stollEps2_eq_zero_of_stollEps1_eq_one {n : ℕ} (h : stollEps1 n = 1) :
    stollEps2 n = 0 := stollEps2_eq_zero_of_two_notMem (two_notMem_zeckendorf_of_stollEps1_eq_one h)
private lemma stollEps1_eq_zero_of_stollEps2_eq_one {n : ℕ} (h : stollEps2 n = 1) :
    stollEps1 n = 0 := stollEps1_eq_zero_of_two_mem (two_mem_zeckendorf_of_stollEps2_eq_one h)
private lemma stollEps2_fib_of_three_le {m : ℕ} (hm : 3 ≤ m) : stollEps2 (fib m) = 0 := by
  refine stollEps2_eq_zero_of_two_notMem ?_
  rw [zeckendorf_fib (by omega)]; simp [show 2 ≠ m by omega]

private lemma stollEps1_fibSuccShift_eq_one_iff {n : ℕ} :
    stollEps1 (fibSuccShift n) = 1 ↔ n = 0 ∨ stollEps2 n = 1 := by
  rw [stollEps1_eq_one_iff, stollEps2_eq_one_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨1, le_rfl, by simp [h0]⟩)
    fun ⟨k, hk, hnk⟩ ↦ ⟨k + 1, by omega, hnk ▸ fibSuccShift_fib_two_mul_add_one_sub_one k⟩⟩
  rintro ⟨_ | m, hk, hnk⟩; · omega
  rw [← fibSuccShift_fib_two_mul_add_one_sub_one m] at hnk
  have heq := fibSuccShift_injective hnk
  exact match m with | 0 => Or.inl (by simpa using heq) | r + 1 => Or.inr ⟨r + 1, by omega, heq⟩
private lemma stollEps1_fibSuccShift_of_ne_zero {t : ℕ} (ht : t ≠ 0) :
    stollEps1 (fibSuccShift t) = stollEps2 t := by
  rcases eq_or_ne (stollEps2 t) 1 with h1 | h0
  · rw [h1]; exact stollEps1_fibSuccShift_eq_one_iff.mpr (Or.inr h1)
  · rw [stollEps2_eq_zero_of_ne_one h0]; exact stollEps1_eq_zero_of_ne_one fun h1 ↦
      (stollEps1_fibSuccShift_eq_one_iff.mp h1).elim ht h0
private lemma stollEps2_fibSuccShift (n : ℕ) : stollEps2 (fibSuccShift n) = 0 :=
  stollEps2_eq_zero_of_two_notMem (mem_range_fibSuccShift_iff.mp ⟨n, rfl⟩)
private lemma stollEps2_fibSuccShift_add_one (n : ℕ) :
    stollEps2 (fibSuccShift n + 1) = stollEps1 n := by
  rcases eq_or_ne (stollEps1 n) 1 with h1 | h0
  · rcases stollEps1_eq_one_iff.mp h1 with ⟨k, hk, rfl⟩
    exact h1.symm ▸ stollEps2_eq_one_iff.mpr ⟨k, hk, fibSuccShift_fib_two_mul_sub_one_add_one hk⟩
  · rw [stollEps1_eq_zero_of_ne_one h0, stollEps2_eq_zero_iff]; rintro ⟨k, hk, hnk⟩
    rw [← fibSuccShift_fib_two_mul_sub_one_add_one hk] at hnk
    exact h0 (stollEps1_eq_one_iff.mpr ⟨k, hk, fibSuccShift_injective (by omega)⟩)
private lemma stollEps1_fibSuccShift_add_one (n : ℕ) :
    stollEps1 (fibSuccShift n + 1) = 0 := by
  rw [stollEps1_eq_zero_iff]; rintro ⟨k, hk, hnk⟩
  by_cases h2 : 2 ∈ n.zeckendorf
  · rw [← fibSuccShift_add_one_of_two_mem h2] at hnk; rcases k with _ | _ | r
    · omega
    · have := fibSuccShift_injective (hnk.trans fibSuccShift_zero.symm); omega
    · rw [← fibSuccShift_fib_two_mul_add_one_sub_one (r + 1)] at hnk
      have heq := fibSuccShift_injective hnk
      have hsub : fibSuccShift (fib (2 * (r + 1)) - 1) = n := by
        have := fibSuccShift_fib_two_mul_sub_one_add_one (m := r + 1) (by omega); omega
      exact (mem_range_fibSuccShift_iff.mp ⟨_, hsub⟩) h2
  · exact two_notMem_zeckendorf_fib_two_mul_sub_one hk
      (hnk ▸ by rw [zeckendorf_fibSuccShift_add_one h2]; simp)

private lemma two_notMem_succ_zeckendorf_of_two_mem {x : ℕ} (h2 : 2 ∈ x.zeckendorf) :
    2 ∉ (x + 1).zeckendorf :=
  mem_range_fibSuccShift_iff.mp ⟨fibPredShift x, fibSuccShift_fibPredShift_of_two_mem h2⟩
private lemma exists_fibSuccShift_of_two_mem {n : ℕ} (h2 : 2 ∈ n.zeckendorf) :
    ∃ q, 2 ∉ q.zeckendorf ∧ fibSuccShift q = n - 1 ∧ n.zeckendorf = (n - 1).zeckendorf ++ [2] := by
  have hn1 := pos_of_mem_zeckendorf h2
  have hnot2 : 2 ∉ (n - 1).zeckendorf := fun hm ↦ by
    have h := two_notMem_succ_zeckendorf_of_two_mem hm; rw [Nat.sub_add_cancel hn1] at h; exact h h2
  obtain ⟨q, hq⟩ := mem_range_fibSuccShift_iff.mpr hnot2
  have hnot2q : 2 ∉ q.zeckendorf := fun h2q ↦ (mem_range_fibSuccShift_iff.mp ⟨q + 1, by
    rw [fibSuccShift_add_one_of_two_mem h2q, hq, Nat.sub_add_cancel hn1]⟩) h2
  refine ⟨q, hnot2q, hq, ?_⟩; nth_rw 1 [show n = fibSuccShift q + 1 by omega]
  rw [zeckendorf_fibSuccShift_add_one hnot2q, ← zeckendorf_fibSuccShift, hq]
private lemma odd_getLast_succ_of_two_mem {x : ℕ} (h2 : 2 ∈ x.zeckendorf) :
    ∀ k ∈ (x + 1).zeckendorf.getLast?, Odd k := by
  obtain ⟨_, _, _, hzx⟩ := exists_fibSuccShift_of_two_mem h2
  have hx_low : x ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 := by
    rw [Beatty.mem_natSeq_goldenRatio_pos_iff (pos_of_mem_zeckendorf h2), hzx]; simp
  have hx1_not_low : x + 1 ∉ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 := by
    rintro ⟨s, _, hs⟩; rcases hx_low with ⟨r, _, hr⟩
    have h := fibPredShift_add_one_of_two_mem h2
    rw [← hs, ← hr, Beatty.fibPredShift_natSeq_goldenRatio,
      Beatty.fibPredShift_natSeq_goldenRatio] at h; subst h; omega
  have hcov : x + 1 ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [Beatty.natSeq_pos_union Beatty.holderConjugate_goldenRatio Real.goldenRatio_irrational]
    exact Set.mem_Ioi.mpr (by omega)
  exact (Beatty.mem_natSeq_goldenRatio_sq_pos_iff (by omega)).mp (hcov.resolve_left hx1_not_low)
private lemma two_notMem_zeckendorf_fib_two_mul_add_one_sub_three {k : ℕ} (hk : 2 ≤ k) :
    2 ∉ (fib (2 * k + 1) - 3).zeckendorf := fun h2 ↦ by
  have hodd := odd_getLast_succ_of_two_mem h2
  have hge5 : 5 ≤ fib (2 * k + 1) := by
    have : fib 5 ≤ fib (2 * k + 1) := fib_mono (by omega); have : fib 5 = 5 := rfl; omega
  have hsucc : fib (2 * k + 1) - 3 + 1 = fibSuccShift (fib (2 * k) - 1) := by
    have := fibSuccShift_fib_two_mul_sub_one_add_one (m := k) (by omega); omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hlast : (fibSuccShift (fib (2 * (r + 2)) - 1)).zeckendorf.getLast? = some 4 := by
    rw [zeckendorf_fibSuccShift, zeckendorf_fib_two_mul_sub_one (by omega),
      List.getLast?_map, List.getLast?_reverse, show r + 2 - 1 = r + 1 by omega,
      List.range_succ_eq_map]; rfl
  rw [hsucc, hlast] at hodd; exact (by decide : ¬ Odd 4) (hodd 4 rfl)

private def stollA (n : ℕ) : ℕ := fibPredShift n + stollEps1 n
private def stollB (n : ℕ) : ℕ := fibPredShift n - stollEps2 n
private lemma stollA_fib_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    stollA (fib (2 * k) - 1) = fib (2 * k - 1) := by
  have he1 : stollEps1 (fib (2 * k) - 1) = 1 := stollEps1_eq_one_iff.mpr ⟨k, hk, rfl⟩
  have := fib_pos.mpr (show 0 < 2 * k - 1 by omega)
  rw [stollA, fibPredShift_fib_two_mul_sub_one hk, he1]; omega
private lemma stollB_fib_of_three_le {m : ℕ} (hm : 3 ≤ m) : stollB (fib m) = fib (m - 1) := by
  rw [stollB, fibPredShift_fib (by omega), stollEps2_fib_of_three_le hm, Nat.sub_zero]

private lemma stollA_stollB_add_stollB_succ (n : ℕ) :
    stollA (stollB n) + stollB (n + 1) = n + 1 := by
  rcases eq_or_ne (stollEps2 n) 1 with he2 | hne2
  · rcases stollEps2_eq_one_iff.mp he2 with ⟨k, hk, rfl⟩
    have hb_eq : stollB (fib (2 * k + 1) - 1) = fib (2 * k) - 1 := by
      rw [stollB, fibPredShift_fib_two_mul_add_one_sub_one, he2]
    have hn1 : fib (2 * k + 1) - 1 + 1 = fib (2 * k + 1) := by
      have := fib_pos.mpr (show 0 < 2 * k + 1 by omega); omega
    have hfib := @fib_add_two (2 * k - 1)
    rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * k - 1 + 1 = 2 * k by omega] at hfib
    rw [hb_eq, stollA_fib_two_mul_sub_one hk, hn1, stollB_fib_of_three_le (by omega),
      show 2 * k + 1 - 1 = 2 * k by omega]; omega
  · have hb_eq : stollB n = fibPredShift n := by simp [stollB, stollEps2_eq_zero_of_ne_one hne2]
    have hsplit := fibSuccShift_eq_add_fibPredShift (fibPredShift n)
    by_cases h2 : 2 ∈ n.zeckendorf
    · have hst := fibSuccShift_fibPredShift_of_two_mem h2
      have he2_succ : stollEps2 (n + 1) = 0 := hst ▸ stollEps2_fibSuccShift (fibPredShift n)
      have he1_t : stollEps1 (fibPredShift n) = 0 := stollEps1_eq_zero_of_ne_one fun h1 ↦ by
        rcases stollEps1_eq_one_iff.mp h1 with ⟨k, hk, htk⟩
        have ht_pos : 1 ≤ fibPredShift n := by
          by_contra h0; rw [show fibPredShift n = 0 by omega, fibSuccShift_zero] at hst; omega
        have hk2 := two_le_of_fib_two_mul_sub_one_pos hk (htk ▸ ht_pos)
        have hn_eq : n = fib (2 * k + 1) - 3 := by
          have h := fibSuccShift_fib_two_mul_sub_one_add_one hk; rw [← htk, hst] at h; omega
        exact two_notMem_zeckendorf_fib_two_mul_add_one_sub_three hk2 (hn_eq ▸ h2)
      rw [hb_eq, stollA, stollB, fibPredShift_add_one_of_two_mem h2, he2_succ, he1_t]; omega
    · have hst := fibSuccShift_fibPredShift_of_two_notMem h2
      have he2_succ : stollEps2 (n + 1) = stollEps1 (fibPredShift n) := by
        nth_rw 1 [← hst]; exact stollEps2_fibSuccShift_add_one _
      have := stollEps1_le_one (fibPredShift n)
      rw [hb_eq, stollA, stollB, fibPredShift_add_one_of_two_notMem h2, he2_succ]; omega

private lemma stollB_stollA_add_stollA_succ (n : ℕ) :
    stollB (stollA n) + stollA (n + 1) = n + 1 := by
  rcases eq_or_ne (stollEps1 n) 1 with he1 | hne1
  · rcases stollEps1_eq_one_iff.mp he1 with ⟨k, hk, rfl⟩; rcases eq_or_lt_of_le hk with rfl | hk2
    · have he1_0 : stollEps1 0 = 1 := stollEps1_eq_one_iff.mpr ⟨1, le_rfl, by decide⟩
      have he2_1 : stollEps2 1 = 1 := stollEps2_eq_one_iff.mpr ⟨1, le_rfl, by decide⟩
      change stollB (stollA 0) + stollA 1 = 1
      rw [stollA, fibPredShift_zero, he1_0, zero_add, stollB, fibPredShift_one, he2_1,
        stollA, fibPredShift_one, stollEps1_eq_zero_of_stollEps2_eq_one he2_1]
    · have hn1 : fib (2 * k) - 1 + 1 = fib (2 * k) := by
        have := fib_pos.mpr (show 0 < 2 * k by omega); omega
      have he1' : stollEps1 (fib (2 * k)) = 0 := by
        rw [stollEps1_eq_zero_iff]; rintro ⟨j, hj, hjk⟩
        have hmem : 2 * k ∈ (fib (2 * k)).zeckendorf := by rw [zeckendorf_fib (by omega)]; simp
        rw [hjk, zeckendorf_fib_two_mul_sub_one hj] at hmem
        simp only [List.mem_reverse, List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨i, _, hi⟩; omega
      have hfib := @fib_add_two (2 * k - 2)
      rw [show 2 * k - 2 + 2 = 2 * k by omega, show 2 * k - 2 + 1 = 2 * k - 1 by omega] at hfib
      rw [stollA_fib_two_mul_sub_one hk, stollB_fib_of_three_le (by omega), hn1,
        show 2 * k - 1 - 1 = 2 * k - 2 by omega, stollA, fibPredShift_fib (by omega), he1']; omega
  · have ha_eq : stollA n = fibPredShift n := by simp [stollA, stollEps1_eq_zero_of_ne_one hne1]
    have hsplit := fibSuccShift_eq_add_fibPredShift (fibPredShift n)
    have hle_t := stollEps2_le_fibPredShift (fibPredShift n)
    by_cases h2 : 2 ∈ n.zeckendorf
    · have hst := fibSuccShift_fibPredShift_of_two_mem h2
      have ht_ne : fibPredShift n ≠ 0 := fun h0 ↦ by rw [h0, fibSuccShift_zero] at hst; omega
      have he1_succ : stollEps1 (n + 1) = stollEps2 (fibPredShift n) := by
        nth_rw 1 [← hst]; exact stollEps1_fibSuccShift_of_ne_zero ht_ne
      rw [ha_eq, stollB, stollA, fibPredShift_add_one_of_two_mem h2, he1_succ]; omega
    · have hst := fibSuccShift_fibPredShift_of_two_notMem h2
      have he1_succ : stollEps1 (n + 1) = 0 := by rw [← hst, stollEps1_fibSuccShift_add_one]
      have he2_t : stollEps2 (fibPredShift n) = 0 := stollEps2_eq_zero_of_ne_one fun h1 ↦
        hne1 (hst ▸ stollEps1_fibSuccShift_eq_one_iff.mpr (Or.inr h1))
      rw [ha_eq, stollB, stollA, fibPredShift_add_one_of_two_notMem h2, he1_succ, he2_t]; omega

private lemma hofstadterAB_eq_stoll (n : ℕ) :
    hofstadterA n = stollA n ∧ hofstadterB n = stollB n := by
  induction n using Nat.strongRecOn with | ind n ih => ?_
  rcases n with _ | m
  · have he1_0 : stollEps1 0 = 1 := stollEps1_eq_one_iff.mpr ⟨1, le_rfl, by decide⟩
    simp [stollA, stollB, he1_0, stollEps2_eq_zero_of_stollEps1_eq_one he1_0]
  · have ihm := ih m (Nat.lt_succ_self m)
    have ih_bm := (ih (stollB m) (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (fibPredShift_le m)))).1
    have hsum_b := stollA_stollB_add_stollB_succ m
    have hb : hofstadterB (m + 1) = stollB (m + 1) := by rw [hofstadterB_succ, ihm.2, ih_bm]; omega
    have ham_le : stollA m ≤ m + 1 := Nat.add_le_add (fibPredShift_le m) (stollEps1_le_one m)
    have hb_am : hofstadterB (stollA m) = stollB (stollA m) :=
      (lt_or_eq_of_le ham_le).elim (fun hlt ↦ (ih _ hlt).2) (fun heq ↦ heq ▸ hb)
    have hsum_a := stollB_stollA_add_stollA_succ m
    exact ⟨by rw [hofstadterA_succ, ihm.1, hb_am]; omega, hb⟩

/-- Stoll's Zeckendorf closed form for $a(n)$: `hofstadterA n = fibPredShift n + stollEps1 n`. -/
theorem hofstadterA_eq_fibPredShift_add_stollEps1 (n : ℕ) :
    hofstadterA n = fibPredShift n + stollEps1 n := (hofstadterAB_eq_stoll n).1
/-- Stoll's Zeckendorf closed form for $b(n)$: `hofstadterB n = fibPredShift n - stollEps2 n`. -/
theorem hofstadterB_eq_fibPredShift_sub_stollEps2 (n : ℕ) :
    hofstadterB n = fibPredShift n - stollEps2 n := (hofstadterAB_eq_stoll n).2

/-- Explicit non-truncation bound `hofstadterA (hofstadterB n) ≤ n + 1` in the `b`-recurrence. -/
theorem hofstadterA_hofstadterB_le_succ (n : ℕ) : hofstadterA (hofstadterB n) ≤ n + 1 := by
  have h := stollA_stollB_add_stollB_succ n
  rw [← (hofstadterAB_eq_stoll n).2, ← (hofstadterAB_eq_stoll (hofstadterB n)).1,
    ← (hofstadterAB_eq_stoll (n + 1)).2] at h; omega
/-- Explicit non-truncation bound `hofstadterB (hofstadterA n) ≤ n + 1` in the `a`-recurrence. -/
theorem hofstadterB_hofstadterA_le_succ (n : ℕ) : hofstadterB (hofstadterA n) ≤ n + 1 := by
  have h := stollB_stollA_add_stollA_succ n
  rw [← (hofstadterAB_eq_stoll n).1, ← (hofstadterAB_eq_stoll (hofstadterA n)).2,
    ← (hofstadterAB_eq_stoll (n + 1)).1] at h; omega

/-- Exact integer recurrence $(b(n) : \mathbb{Z}) = n - a(b(n - 1))$ for $1 \le n$. -/
theorem hofstadterB_intCast_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (hofstadterB n : ℤ) = (n : ℤ) - (hofstadterA (hofstadterB (n - 1)) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [hofstadterB_succ]
  simp only [Nat.add_sub_cancel, Nat.cast_sub (hofstadterA_hofstadterB_le_succ m),
    Nat.cast_add, Nat.cast_one]
/-- Exact integer recurrence $(a(n) : \mathbb{Z}) = n - b(a(n - 1))$ for $1 \le n$. -/
theorem hofstadterA_intCast_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (hofstadterA n : ℤ) = (n : ℤ) - (hofstadterB (hofstadterA (n - 1)) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [hofstadterA_succ]
  simp only [Nat.add_sub_cancel, Nat.cast_sub (hofstadterB_hofstadterA_le_succ m),
    Nat.cast_add, Nat.cast_one]

private lemma alpha_eq_inv_goldenRatio : (Real.sqrt 5 - 1) / 2 = Real.goldenRatio⁻¹ := by
  rw [Real.inv_goldenRatio, Real.goldenConj]; ring
private lemma natFloor_succ_mul_alpha_eq_fibPredShift (n : ℕ) :
    ⌊((n + 1 : ℕ) : ℝ) * ((Real.sqrt 5 - 1) / 2)⌋₊ = fibPredShift n := by
  rw [alpha_eq_inv_goldenRatio, ← Beatty.natSeq_def, Beatty.natSeq_inv_goldenRatio_succ]
private lemma floor_succ_mul_alpha_eq_fibPredShift (n : ℕ) :
    ⌊((n + 1 : ℕ) : ℝ) * ((Real.sqrt 5 - 1) / 2)⌋ = (fibPredShift n : ℤ) := by
  have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * ((Real.sqrt 5 - 1) / 2) := by
    rw [alpha_eq_inv_goldenRatio]
    exact mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr Real.goldenRatio_pos.le)
  rw [← Int.natCast_floor_eq_floor hnn, natFloor_succ_mul_alpha_eq_fibPredShift]

/-- **Stoll's natural-floor closed form for $a(n)$**:
$a(n) = \lfloor (n + 1)((\sqrt{5} - 1)/2) \rfloor_+ + \varepsilon_1(n)$. -/
theorem hofstadterA_eq_natFloor_add_stollEps1 (n : ℕ) :
    hofstadterA n = ⌊((n + 1 : ℕ) : ℝ) * ((Real.sqrt 5 - 1) / 2)⌋₊ + stollEps1 n := by
  rw [natFloor_succ_mul_alpha_eq_fibPredShift, hofstadterA_eq_fibPredShift_add_stollEps1]
/-- **Stoll's natural-floor closed form for $b(n)$**:
$b(n) = \lfloor (n + 1)((\sqrt{5} - 1)/2) \rfloor_+ - \varepsilon_2(n)$. -/
theorem hofstadterB_eq_natFloor_sub_stollEps2 (n : ℕ) :
    hofstadterB n = ⌊((n + 1 : ℕ) : ℝ) * ((Real.sqrt 5 - 1) / 2)⌋₊ - stollEps2 n := by
  rw [natFloor_succ_mul_alpha_eq_fibPredShift, hofstadterB_eq_fibPredShift_sub_stollEps2]
/-- **Stoll's integer-floor closed form for $a(n)$**:
$(a(n) : \mathbb{Z}) = \lfloor (n + 1)((\sqrt{5} - 1)/2) \rfloor + \varepsilon_1(n)$. -/
theorem hofstadterA_eq_floor_add_stollEps1 (n : ℕ) : (hofstadterA n : ℤ) =
    ⌊((n + 1 : ℕ) : ℝ) * ((Real.sqrt 5 - 1) / 2)⌋ + (stollEps1 n : ℤ) := by
  rw [floor_succ_mul_alpha_eq_fibPredShift, hofstadterA_eq_fibPredShift_add_stollEps1, Nat.cast_add]
/-- **Stoll's integer-floor closed form for $b(n)$**:
$(b(n) : \mathbb{Z}) = \lfloor (n + 1)((\sqrt{5} - 1)/2) \rfloor - \varepsilon_2(n)$. -/
theorem hofstadterB_eq_floor_sub_stollEps2 (n : ℕ) : (hofstadterB n : ℤ) =
    ⌊((n + 1 : ℕ) : ℝ) * ((Real.sqrt 5 - 1) / 2)⌋ - (stollEps2 n : ℤ) := by
  rw [floor_succ_mul_alpha_eq_fibPredShift, hofstadterB_eq_fibPredShift_sub_stollEps2,
    Nat.cast_sub (stollEps2_le_fibPredShift n)]

/-! ### Monotonicity, step bounds, surjectivity, and shifted Zeckendorf evaluation -/

/-- `hofstadterA n` is strictly positive (`1 ≤ hofstadterA n`) for every `n : ℕ`. -/
theorem hofstadterA_pos (n : ℕ) : 1 ≤ hofstadterA n := by
  rcases n with _ | m; · simp
  rw [hofstadterA_eq_fibPredShift_add_stollEps1]
  have : 1 ≤ fibPredShift (m + 1) := by simpa using fibPredShift_mono (Nat.succ_pos m)
  omega
/-- Every unit increment `n ↦ n + 1` increases `hofstadterA` by `0` or `1`. -/
theorem hofstadterA_succ_eq_or (n : ℕ) :
    hofstadterA (n + 1) = hofstadterA n ∨ hofstadterA (n + 1) = hofstadterA n + 1 := by
  rw [hofstadterA_eq_fibPredShift_add_stollEps1 (n + 1),
    hofstadterA_eq_fibPredShift_add_stollEps1 n]
  by_cases h2 : 2 ∈ n.zeckendorf
  · have := stollEps1_le_one (n + 1)
    rw [fibPredShift_add_one_of_two_mem h2, stollEps1_eq_zero_of_two_mem h2]; omega
  · obtain ⟨m, rfl⟩ := mem_range_fibSuccShift_iff.mpr h2; have := stollEps1_le_one (fibSuccShift m)
    rw [fibPredShift_add_one_of_two_notMem h2, stollEps1_fibSuccShift_add_one]; omega
/-- Every unit increment `n ↦ n + 1` increases `hofstadterB` by `0` or `1`. -/
theorem hofstadterB_succ_eq_or (n : ℕ) :
    hofstadterB (n + 1) = hofstadterB n ∨ hofstadterB (n + 1) = hofstadterB n + 1 := by
  rw [hofstadterB_eq_fibPredShift_sub_stollEps2 (n + 1),
    hofstadterB_eq_fibPredShift_sub_stollEps2 n]
  by_cases h2 : 2 ∈ n.zeckendorf
  · have he2_succ : stollEps2 (n + 1) = 0 := by
      rw [stollEps2_eq_zero_iff]; rintro ⟨k, hk, hnk⟩
      rw [← fibSuccShift_fib_two_mul_sub_one_add_one hk] at hnk
      exact (mem_range_fibSuccShift_iff.mp ⟨_, (by omega : fibSuccShift (fib (2 * k) - 1) = n)⟩) h2
    have := stollEps2_le_fibPredShift n; have := stollEps2_le_one n
    rw [fibPredShift_add_one_of_two_mem h2, he2_succ]; omega
  · have := stollEps2_le_one (n + 1)
    rw [fibPredShift_add_one_of_two_notMem h2, stollEps2_eq_zero_of_two_notMem h2]; omega
/-- `hofstadterA` is monotone on `ℕ`. -/
theorem hofstadterA_mono : Monotone hofstadterA :=
  monotone_nat_of_le_succ fun n ↦ by rcases hofstadterA_succ_eq_or n with h | h <;> omega
/-- `hofstadterB` is monotone on `ℕ`. -/
theorem hofstadterB_mono : Monotone hofstadterB :=
  monotone_nat_of_le_succ fun n ↦ by rcases hofstadterB_succ_eq_or n with h | h <;> omega

private lemma exists_eq_of_unit_step (f : ℕ → ℕ) (hs : ∀ n, f (n + 1) = f n ∨ f (n + 1) = f n + 1) :
    ∀ m y : ℕ, f 0 ≤ y → y ≤ f m → ∃ n, f n = y
  | 0, y, h0, hm => ⟨0, by omega⟩
  | m + 1, y, h0, hm => (le_or_gt y (f m)).elim (exists_eq_of_unit_step f hs m y h0) fun _ ↦
      ⟨m + 1, by rcases hs m with h | h <;> omega⟩
/-- Every positive natural number `1 ≤ y` belongs to the image of `hofstadterA`. -/
theorem hofstadterA_surjective_pos {y : ℕ} (hy : 1 ≤ y) : ∃ n : ℕ, hofstadterA n = y :=
  exists_eq_of_unit_step hofstadterA hofstadterA_succ_eq_or (fibSuccShift y) y (by simpa using hy)
    (by rw [hofstadterA_eq_fibPredShift_add_stollEps1, fibPredShift_fibSuccShift]; omega)
/-- `hofstadterB` is surjective onto `ℕ`. -/
theorem hofstadterB_surjective (y : ℕ) : ∃ n : ℕ, hofstadterB n = y :=
  exists_eq_of_unit_step hofstadterB hofstadterB_succ_eq_or (fibSuccShift (y + 1)) y (by simp)
    (by rw [hofstadterB_eq_fibPredShift_sub_stollEps2, fibPredShift_fibSuccShift,
      stollEps2_fibSuccShift]; omega)

/-- **Shifted Zeckendorf evaluation for $a(n - 2) + 2$ ($n \ge 3$).** For $n \ge 3$,
`hofstadterA (n - 2) + 2` equals `fibPredShift n` when `3 ≤ n.zeckendorf.length`,
`2 ∈ n.zeckendorf`, and `(n.zeckendorf.dropLast).getLast?` is even, and `fibPredShift n + 1`
otherwise. -/
theorem hofstadterA_sub_two_add_two {n : ℕ} (hn : 3 ≤ n) : hofstadterA (n - 2) + 2 =
    if 3 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Even k
    then fibPredShift n else fibPredShift n + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn; set m := d + 1
  rw [show d + 3 - 2 = m by omega, show d + 3 = m + 2 by omega,
    hofstadterA_eq_fibPredShift_add_stollEps1]
  by_cases h2m : 2 ∈ m.zeckendorf
  · have htau : fibPredShift (m + 2) = fibPredShift m + 1 := by
      rw [show m + 2 = (m + 1) + 1 by omega,
        fibPredShift_add_one_of_two_notMem (two_notMem_succ_zeckendorf_of_two_mem h2m),
        fibPredShift_add_one_of_two_mem h2m]
    split_ifs with hcond
    · obtain ⟨_, _, _, hzn⟩ := exists_fibSuccShift_of_two_mem hcond.2.1; have hev := hcond.2.2
      rw [hzn, List.dropLast_concat, show m + 2 - 1 = m + 1 by omega] at hev
      have hne : (m + 1).zeckendorf ≠ [] := by rw [zeckendorf_of_pos (by omega)]; simp
      have hk₀ := List.getLast?_eq_some_getLast hne
      exact False.elim ((Nat.not_odd_iff_even.mpr (hev _ hk₀))
        (odd_getLast_succ_of_two_mem h2m _ hk₀))
    · rw [htau, stollEps1_eq_zero_of_two_mem h2m]
  · by_cases h2m1 : 2 ∈ (m + 1).zeckendorf
    · have hnot2n : 2 ∉ (m + 2).zeckendorf := by
        simpa [show (m + 1) + 1 = m + 2 by omega] using two_notMem_succ_zeckendorf_of_two_mem h2m1
      have he1m : stollEps1 m = 0 := by
        rw [stollEps1_eq_zero_iff]; rintro ⟨k, hk, hmk⟩
        have hk2 := two_le_of_fib_two_mul_sub_one_pos hk (hmk ▸ Nat.succ_pos d)
        have hm1_eq : m + 1 = fib (2 * k) := by have := fib_pos.mpr (show 0 < 2 * k by omega); omega
        rw [hm1_eq, zeckendorf_fib (by omega)] at h2m1; simp [show 2 ≠ 2 * k by omega] at h2m1
      have htau : fibPredShift (m + 2) = fibPredShift m + 1 := by
        rw [show m + 2 = (m + 1) + 1 by omega, fibPredShift_add_one_of_two_mem h2m1,
          fibPredShift_add_one_of_two_notMem h2m]
      split_ifs with hcond <;> [exact False.elim (hnot2n hcond.2.1); rw [htau, he1m]]
    · have htau : fibPredShift (m + 2) = fibPredShift m + 2 := by
        rw [show m + 2 = (m + 1) + 1 by omega, fibPredShift_add_one_of_two_notMem h2m1,
          fibPredShift_add_one_of_two_notMem h2m]
      obtain ⟨r, hr_eq⟩ := mem_range_fibSuccShift_iff.mpr h2m
      have h2r : 2 ∈ r.zeckendorf := by
        by_contra hnot2r; exact h2m1 (by rw [← hr_eq, zeckendorf_fibSuccShift_add_one hnot2r]; simp)
      have hzn : (m + 2).zeckendorf = ((r + 1).zeckendorf.map (· + 1)) ++ [2] := by
        rw [show m + 2 = (m + 1) + 1 by omega, ← hr_eq, ← fibSuccShift_add_one_of_two_mem h2r]
        exact zeckendorf_fibSuccShift_add_one (two_notMem_succ_zeckendorf_of_two_mem h2r)
      have h2n : 2 ∈ (m + 2).zeckendorf := by rw [hzn]; simp
      have hev_drop : ∀ k ∈ ((m + 2).zeckendorf.dropLast).getLast?, Even k := by
        rw [hzn, List.dropLast_concat]; intro k hk
        rw [List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
        rcases hk with ⟨k₀, hk₀, rfl⟩; have hodd := odd_getLast_succ_of_two_mem h2r k₀ hk₀
        exact Nat.even_iff.mpr (by rw [Nat.odd_iff] at hodd; omega)
      have he1_eq : stollEps1 m = stollEps2 r :=
        hr_eq ▸ stollEps1_fibSuccShift_of_ne_zero (Nat.ne_of_gt (pos_of_mem_zeckendorf h2r))
      rcases eq_or_ne (stollEps2 r) 1 with he2r | hne2r
      · rcases stollEps2_eq_one_iff.mp he2r with ⟨k, hk, rfl⟩
        have hr1 : fib (2 * k + 1) - 1 + 1 = fib (2 * k + 1) := by
          have := fib_pos.mpr (show 0 < 2 * k + 1 by omega); omega
        have hlen_n : (m + 2).zeckendorf.length = 2 := by
          rw [hzn, hr1, zeckendorf_fib (by omega)]; simp
        split_ifs with hcond <;> [(have := hcond.1; omega); rw [htau, he1_eq, he2r]]
      · have hlen_r1 : 2 ≤ (r + 1).zeckendorf.length := by
          by_contra hlt
          have hne_nil : (r + 1).zeckendorf ≠ [] := by rw [zeckendorf_of_pos (Nat.succ_pos r)]; simp
          obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp
            (by have := List.length_pos_iff.mpr hne_nil; omega : (r + 1).zeckendorf.length = 1)
          obtain ⟨k, rfl⟩ := odd_getLast_succ_of_two_mem h2r j (by rw [hj]; simp)
          have hk1 : 1 ≤ k := by
            have := (isZeckendorfRep_zeckendorf (r + 1)).two_le_of_mem
              (k := 2 * k + 1) (by rw [hj]; simp); omega
          have hr1_fib : r + 1 = fib (2 * k + 1) := by
            have hs := sum_zeckendorf_fib (r + 1); rw [hj] at hs; simpa using hs.symm
          exact hne2r (stollEps2_eq_one_iff.mpr ⟨k, hk1, by omega⟩)
        have hlen_n : 3 ≤ (m + 2).zeckendorf.length := by
          rw [hzn, List.length_append, List.length_map, List.length_singleton]; omega
        split_ifs with hcond <;>
          [rw [htau, he1_eq, stollEps2_eq_zero_of_ne_one hne2r];
            exact False.elim (hcond ⟨hlen_n, h2n, hev_drop⟩)]

/-! ### Synchronized Fibonacci automata (`ha` and `hb`) and initial values -/

/-- The $11$-state incomplete Fibonacci automaton `ha` computing `hofstadterA` in synchronized
most-significant-digit Zeckendorf numeration. -/
@[expose] def hofstadterHaDFA : PartialFinDFA (Bool × Bool) where
  stateCount := 11
  step q p := match q.val, p with
    | 0, (false, false) => some 0 | 0, (true, false) => some 1
    | 0, (false, true) => some 2 | 0, (true, true) => some 3
    | 1, (false, true) => some 4 | 3, (false, false) => some 5
    | 4, (true, false) => some 1 | 4, (false, false) => some 6
    | 5, (true, false) => some 3 | 6, (false, false) => some 6
    | 6, (true, false) => some 7 | 6, (true, true) => some 8
    | 7, (false, true) => some 9 | 8, (false, false) => some 10
    | 9, (false, false) => some 6 | 9, (true, false) => some 7
    | 10, (true, false) => some 8 | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([2, 3, 5, 6, 8, 9] : List ℕ))

/-- The $8$-state incomplete Fibonacci automaton `hb` computing `hofstadterB` in synchronized
most-significant-digit Zeckendorf numeration. -/
@[expose] def hofstadterHbDFA : PartialFinDFA (Bool × Bool) where
  stateCount := 8
  step q p := match q.val, p with
    | 0, (false, false) => some 0 | 0, (true, false) => some 1
    | 1, (false, true) => some 2 | 2, (true, false) => some 1
    | 2, (false, false) => some 3 | 3, (false, false) => some 3
    | 3, (true, false) => some 4 | 3, (true, true) => some 5
    | 4, (false, true) => some 6 | 5, (false, false) => some 7
    | 6, (false, false) => some 3 | 6, (true, false) => some 4
    | 7, (true, false) => some 5 | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 1, 2, 3, 5, 6] : List ℕ))

private abbrev OddFibM1 (n : ℕ) : Prop := stollEps2 n = 1
private abbrev EvenFibM1 (n : ℕ) : Prop := stollEps1 n = 1

private lemma two_notMem_of_three_mem_zeckendorf {n : ℕ} (h3 : 3 ∈ n.zeckendorf) :
    2 ∉ n.zeckendorf := fun h2 ↦ by
  obtain ⟨q, hnot2q, hq, hzn⟩ := exists_fibSuccShift_of_two_mem h2
  rw [hzn, ← hq, zeckendorf_fibSuccShift, List.mem_append, List.mem_map, List.mem_singleton] at h3
  rcases h3 with ⟨k, hk, hk3⟩ | h32 <;> [exact hnot2q ((by omega : k = 2) ▸ hk); omega]
private lemma fibSuccShift_fibPredShift_add_one_of_three_mem {n : ℕ} (h3 : 3 ∈ n.zeckendorf) :
    fibSuccShift (fibPredShift n + 1) = n + 1 := by
  obtain ⟨m, rfl⟩ := mem_range_fibSuccShift_iff.mpr (two_notMem_of_three_mem_zeckendorf h3)
  rw [zeckendorf_fibSuccShift, List.mem_map] at h3; rcases h3 with ⟨k, hk, hk3⟩
  rw [fibPredShift_fibSuccShift, fibSuccShift_add_one_of_two_mem ((by omega : k = 2) ▸ hk)]
private lemma three_mem_zeckendorf_of_two_le_evenFibM1 {n : ℕ} (hn : 2 ≤ n) (he : EvenFibM1 n) :
    3 ∈ n.zeckendorf := by
  rcases stollEps1_eq_one_iff.mp he with ⟨k, hk, rfl⟩
  have hk2 := two_le_of_fib_two_mul_sub_one_pos hk (by omega)
  rw [zeckendorf_fib_two_mul_sub_one hk, List.mem_reverse, List.mem_map]
  exact ⟨0, List.mem_range.mpr (by omega), rfl⟩

private lemma step_to_six {n : ℕ} (h3 : 3 ≤ fibSuccShift n) (hno : ¬ OddFibM1 n)
    (hnot2 : 2 ∉ n.zeckendorf) :
    3 ≤ fibSuccShift n ∧ ¬ OddFibM1 (fibSuccShift n) ∧ ¬ EvenFibM1 (fibSuccShift n) ∧
      2 ∉ (fibSuccShift n).zeckendorf ∧
      fibSuccShift (fibPredShift n) = fibPredShift (fibSuccShift n) := by
  refine ⟨h3, by simp [OddFibM1, stollEps2_fibSuccShift], ?_,
    mem_range_fibSuccShift_iff.mp ⟨n, rfl⟩,
    by rw [fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift]⟩
  rw [EvenFibM1, stollEps1_fibSuccShift_eq_one_iff]; rintro (rfl | h) <;> [simp at h3; exact hno h]
private lemma step_to_seven_eight {n : ℕ} (hne : ¬ EvenFibM1 n) (hnot2 : 2 ∉ n.zeckendorf) :
    ¬ OddFibM1 (fibSuccShift n + 1) ∧ 2 ∈ (fibSuccShift n + 1).zeckendorf ∧
      fibSuccShift (fibPredShift n) + 1 = fibPredShift (fibSuccShift n + 1) :=
  ⟨by rw [OddFibM1, stollEps2_fibSuccShift_add_one]; exact hne,
    by rw [zeckendorf_fibSuccShift_add_one hnot2]; simp,
    by rw [fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift_add_one]⟩
private lemma step_two_mem_head {n : ℕ} (hno : ¬ OddFibM1 n) (h2n : 2 ∈ n.zeckendorf) :
    ¬ EvenFibM1 (fibSuccShift n) ∧ 3 ∈ (fibSuccShift n).zeckendorf := by
  have hn := Nat.ne_of_gt (pos_of_mem_zeckendorf h2n)
  refine ⟨?_, by rw [zeckendorf_fibSuccShift, List.mem_map]; exact ⟨2, h2n, rfl⟩⟩
  rw [EvenFibM1, stollEps1_fibSuccShift_eq_one_iff]; exact not_or.mpr ⟨hn, hno⟩
private lemma three_le_fibSuccShift_of_three_mem {n : ℕ} (hne : ¬ EvenFibM1 n)
    (h3n : 3 ∈ n.zeckendorf) : 3 ≤ fibSuccShift n := by
  have hle := List.le_sum_of_mem (List.mem_map.mpr ⟨3, h3n, rfl⟩ : fib 3 ∈ _)
  rw [sum_zeckendorf_fib] at hle; have : fib 3 = 2 := rfl
  have hne2 : n ≠ 2 := fun h2 ↦ hne (h2 ▸ stollEps1_eq_one_iff.mpr ⟨2, by decide, by decide⟩)
  have := le_fibSuccShift n; omega

private def haInv (q : Fin 11) (n x : ℕ) : Prop := match q.val with
  | 0 => n = 0 ∧ x = 0 | 2 => n = 0 ∧ x = 1
  | 1 => 1 ≤ n ∧ OddFibM1 n ∧ x + 1 = fibPredShift n | 3 => 1 ≤ n ∧ OddFibM1 n ∧ x = fibPredShift n
  | 4 => 2 ≤ n ∧ EvenFibM1 n ∧ x = fibPredShift n
  | 5 => 2 ≤ n ∧ EvenFibM1 n ∧ x = fibPredShift n + 1
  | 6 => 3 ≤ n ∧ ¬ OddFibM1 n ∧ ¬ EvenFibM1 n ∧ 2 ∉ n.zeckendorf ∧ x = fibPredShift n
  | 7 => ¬ OddFibM1 n ∧ 2 ∈ n.zeckendorf ∧ x + 1 = fibPredShift n
  | 8 => ¬ OddFibM1 n ∧ 2 ∈ n.zeckendorf ∧ x = fibPredShift n
  | 9 => ¬ EvenFibM1 n ∧ 3 ∈ n.zeckendorf ∧ x = fibPredShift n
  | _ => ¬ EvenFibM1 n ∧ 3 ∈ n.zeckendorf ∧ x = fibPredShift n + 1

private lemma haInv_step (q : Fin 11) (a b : Bool) (q' : Fin 11) (n x : ℕ)
    (hinv : haInv q n x) (hstep : hofstadterHaDFA.step q (a, b) = some q')
    (_ : a = true → 2 ∉ n.zeckendorf) (hb : b = true → 2 ∉ x.zeckendorf) :
    haInv q' (fibSuccShift n + a.toNat) (fibSuccShift x + b.toNat) := by
  fin_cases q <;> cases a <;> cases b <;> dsimp only [hofstadterHaDFA] at hstep <;>
    cases hstep <;> simp only [haInv, Fin.isValue, Fin.val_zero, Fin.val_one,
      Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hinv ⊢
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩
    exact ⟨by simp, by simpa using stollEps2_eq_one_iff.mpr ⟨1, le_rfl, by decide⟩, by simp⟩
  · rcases hinv with ⟨rfl, rfl⟩
    exact ⟨by simp, by simpa using stollEps2_eq_one_iff.mpr ⟨1, le_rfl, by decide⟩, by simp⟩
  · rcases hinv with ⟨hn1, ho, hx⟩
    have := lt_fibSuccShift hn1; have hsx := fibSuccShift_add_one_of_two_notMem (hb rfl)
    have := fibSuccShift_fibPredShift_of_two_mem (two_mem_zeckendorf_of_stollEps2_eq_one ho)
    rw [fibPredShift_fibSuccShift]; rw [hx] at hsx
    exact ⟨by omega, stollEps1_fibSuccShift_eq_one_iff.mpr (Or.inr ho), by omega⟩
  · rcases hinv with ⟨hn1, ho, rfl⟩; have := lt_fibSuccShift hn1
    rw [fibSuccShift_fibPredShift_of_two_mem (two_mem_zeckendorf_of_stollEps2_eq_one ho),
      fibPredShift_fibSuccShift]
    exact ⟨by omega, stollEps1_fibSuccShift_eq_one_iff.mpr (Or.inr ho), rfl⟩
  · rcases hinv with ⟨hn2, he, rfl⟩; have := lt_fibSuccShift (by omega : 1 ≤ n)
    have hno : ¬ OddFibM1 n := by rw [OddFibM1, stollEps2_eq_zero_of_stollEps1_eq_one he]; decide
    exact step_to_six (by omega) hno (two_notMem_zeckendorf_of_stollEps1_eq_one he)
  · rcases hinv with ⟨_, he, rfl⟩
    rw [fibSuccShift_fibPredShift_of_two_notMem (two_notMem_zeckendorf_of_stollEps1_eq_one he),
      fibPredShift_fibSuccShift_add_one]
    exact ⟨by omega, (stollEps2_fibSuccShift_add_one n).trans he, rfl⟩
  · rcases hinv with ⟨hn2, he, rfl⟩
    rw [fibSuccShift_fibPredShift_add_one_of_three_mem
        (three_mem_zeckendorf_of_two_le_evenFibM1 hn2 he), fibPredShift_fibSuccShift_add_one]
    exact ⟨by omega, (stollEps2_fibSuccShift_add_one n).trans he, rfl⟩
  · rcases hinv with ⟨hn3, hno, _, hnot2, rfl⟩
    have := le_fibSuccShift n; exact step_to_six (by omega) hno hnot2
  · rcases hinv with ⟨_, _, hne, hnot2, rfl⟩; exact step_to_seven_eight hne hnot2
  · rcases hinv with ⟨_, _, hne, hnot2, rfl⟩; exact step_to_seven_eight hne hnot2
  · rcases hinv with ⟨hno, h2n, hx⟩; have hsx := fibSuccShift_add_one_of_two_notMem (hb rfl)
    have := fibSuccShift_fibPredShift_of_two_mem h2n; rw [hx] at hsx
    rcases step_two_mem_head hno h2n with ⟨h1, h2⟩
    exact ⟨h1, h2, by rw [fibPredShift_fibSuccShift]; omega⟩
  · rcases hinv with ⟨hno, h2n, rfl⟩; rcases step_two_mem_head hno h2n with ⟨h1, h2⟩
    exact ⟨h1, h2, by rw [fibSuccShift_fibPredShift_of_two_mem h2n, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hne, h3n, rfl⟩; have hnot2 := two_notMem_of_three_mem_zeckendorf h3n
    exact step_to_six (three_le_fibSuccShift_of_three_mem hne h3n)
      (fun ho ↦ hnot2 (two_mem_zeckendorf_of_stollEps2_eq_one ho)) hnot2
  · rcases hinv with ⟨hne, h3n, rfl⟩
    exact step_to_seven_eight hne (two_notMem_of_three_mem_zeckendorf h3n)
  · rcases hinv with ⟨hne, h3n, rfl⟩; have hnot2 := two_notMem_of_three_mem_zeckendorf h3n
    refine ⟨by rw [OddFibM1, stollEps2_fibSuccShift_add_one]; exact hne,
      by rw [zeckendorf_fibSuccShift_add_one hnot2]; simp,
      by rw [fibSuccShift_fibPredShift_add_one_of_three_mem h3n, fibPredShift_fibSuccShift_add_one]⟩

/-- **Automaton theorem for $a(n)$.** The $11$-state Fibonacci automaton `hofstadterHaDFA`
computes `hofstadterA` in synchronized Zeckendorf numeration. -/
theorem computesZeckendorfFun_hofstadterHaDFA :
    hofstadterHaDFA.ComputesZeckendorfFun hofstadterA := by
  let cert : List (Bool × List (Fin 11)) := [(false, [0, 2]), (true, [1, 3]), (false, [4, 5]),
    (false, [6]), (true, [7, 8]), (false, [9, 10])]
  refine PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant (cert := cert) (by decide)
    haInv ⟨rfl, rfl⟩ haInv_step ?_
  intro q n x hacc hinv; rw [hofstadterA_eq_fibPredShift_add_stollEps1]
  fin_cases q <;> dsimp only [hofstadterHaDFA] at hacc
  all_goals try (simp at hacc; done)
  all_goals dsimp only [haInv] at hinv
  · rcases hinv with ⟨rfl, rfl⟩
    have he1_0 : stollEps1 0 = 1 := stollEps1_eq_one_iff.mpr ⟨1, le_rfl, by decide⟩; simp [he1_0]
  · rcases hinv with ⟨_, ho, rfl⟩; rw [stollEps1_eq_zero_of_stollEps2_eq_one ho]; omega
  · rcases hinv with ⟨_, he, rfl⟩; rw [he]
  · rcases hinv with ⟨_, _, hne, _, rfl⟩; rw [stollEps1_eq_zero_of_ne_one hne]; omega
  · rcases hinv with ⟨_, h2n, rfl⟩; rw [stollEps1_eq_zero_of_two_mem h2n]; omega
  · rcases hinv with ⟨hne, _, rfl⟩; rw [stollEps1_eq_zero_of_ne_one hne]; omega

private def hbToHaState (q : Fin 8) : Fin 11 := match q.val with
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 9 | _ => 10
private lemma hofstadterHaDFA_step_hbToHaState {q q' : Fin 8} {a b : Bool}
    (h : hofstadterHbDFA.step q (a, b) = some q') :
    hofstadterHaDFA.step (hbToHaState q) (a, b) = some (hbToHaState q') := by
  fin_cases q <;> cases a <;> cases b <;> dsimp only [hofstadterHbDFA] at h <;> cases h <;> rfl

/-- **Automaton theorem for $b(n)$.** The $8$-state Fibonacci automaton `hofstadterHbDFA`
computes `hofstadterB` in synchronized Zeckendorf numeration. -/
theorem computesZeckendorfFun_hofstadterHbDFA :
    hofstadterHbDFA.ComputesZeckendorfFun hofstadterB := by
  let cert : List (Bool × List (Fin 8)) :=
    [(false, [0]), (true, [1]), (false, [2]), (false, [3]), (true, [4, 5]), (false, [6, 7])]
  refine PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant (cert := cert) (by decide)
    (fun q n x ↦ haInv (hbToHaState q) n x) ⟨rfl, rfl⟩
    (fun q a b q' n x hinv hstep ha hb ↦
      haInv_step _ a b _ n x hinv (hofstadterHaDFA_step_hbToHaState hstep) ha hb) ?_
  intro q n x hacc hinv; rw [hofstadterB_eq_fibPredShift_sub_stollEps2]
  fin_cases q <;> dsimp only [hofstadterHbDFA] at hacc
  all_goals try (simp at hacc; done)
  all_goals dsimp only [hbToHaState, haInv] at hinv
  · rcases hinv with ⟨rfl, rfl⟩
    have he1_0 : stollEps1 0 = 1 := stollEps1_eq_one_iff.mpr ⟨1, le_rfl, by decide⟩
    rw [stollEps2_eq_zero_of_stollEps1_eq_one he1_0]; simp
  · rcases hinv with ⟨_, ho, hx⟩; rw [ho]; omega
  · rcases hinv with ⟨_, he, rfl⟩; rw [stollEps2_eq_zero_of_stollEps1_eq_one he]; omega
  · rcases hinv with ⟨_, hno, _, _, rfl⟩; rw [stollEps2_eq_zero_of_ne_one hno]; omega
  · rcases hinv with ⟨hno, _, rfl⟩; rw [stollEps2_eq_zero_of_ne_one hno]; omega
  · rcases hinv with ⟨_, h3n, rfl⟩
    rw [stollEps2_eq_zero_of_two_notMem (two_notMem_of_three_mem_zeckendorf h3n)]; omega

/-- Initial values of `hofstadterA` for $0 \le n \le 18$. -/
theorem hofstadterA_table_values : (List.range 19).map hofstadterA =
    [1, 1, 2, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 11, 11] := by decide
/-- Initial values of `hofstadterB` for $0 \le n \le 18$. -/
theorem hofstadterB_table_values : (List.range 19).map hofstadterB =
    [0, 0, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11] := by decide

end Papers.arxiv_2308_06544
end
