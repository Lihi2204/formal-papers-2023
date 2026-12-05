module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Patrick Bachmann, Ignaz Rutter, Peter
   Stumpf, "On 3-Coloring Circle Graphs", arXiv:2309.02258, https://arxiv.org/abs/2309.02258.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Logic.Relation
public import Papers.arxiv_2309_02258.BookEmbedding
public import Papers.arxiv_2309_02258.CounterexampleExt

/-!
# Cycle CNF Encoding and Counterexample to Unger's Backtracking Algorithm (Section 4, Appendix C)

This module formalizes:
1. Unger's recursive characterization `cycleH` and linear-size CNF formula `cycleCNF k` for induced
   cycles $C_k$ ($k \ge 5$) (`main.tex:746-801`), proving exact equivalence with realizability of
   auxiliary coloring functions on `SimpleGraph.cycleGraph k`.
2. The fact that `SimpleGraph.cycleGraph 5` is a connected, $K_4$-free, 3-colorable circle graph
   whose unique important subgraph is itself (`main.tex:736-745`).
3. A faithful operational formalization of Unger's modified backtracking algorithm
   (`main.tex:373-383, 809-828`) under both the per-node and global-tree readings of property (2)
   (`main.tex:377-380`).
4. An explicit valid execution trace on `cycleCNF 5` under the paper's variable ordering
   (`main.tex:806-807`) that terminates at a falsified clause with zero eligible jump variables and
   incorrectly reports unsatisfiability (`main.tex:391-395, 743-744, 829-870`).

## Main definitions

- `cycleH`, `CycleVar`, `cycleCNF`: Unger's recursive $h$-function and CNF formula $\Phi(C_k)$ for
  $k \ge 5$ (`main.tex:751-801`).
- `StackFrame`, `BacktrackState`, `partialAssign`, `ClauseFalsified`, `EligibleJump`,
  `GlobalEligibleJump`, `UngerStep`, `UngerReportsUnsat`, `UngerGlobalReportsUnsat`: formal model
  of Unger's modified backtracking algorithm (`main.tex:373-382, 809-827`).
- `c5VarOrder`: the variable ordering from `main.tex:806-807`.

## Main results

- `cycle_realizable_iff_cycleH`: Unger's characterization of realizable auxiliary coloring
  functions on $C_k$ for all $k \ge 5$ (`main.tex:766-771`).
- `cycleCNF_eval_iff_cycleH`, `cycleCNF_satisfiable_iff_realizable`, `cycleCNF_satisfiable`:
  exactness and satisfiability of $\Phi(C_k)$ for all $k \ge 5$.
- `cycle5_only_important_subgraph`: `cycleGraph 5` is its own unique important subgraph
  (`main.tex:745`).
- `ungerReportsUnsat_imp_global`: any state where Unger's algorithm reports UNSAT under the
  per-node reading of property (2) also reports UNSAT under the global-tree reading.
- `refutation_unger_backtracking_c5`: headline refutation of Unger's Claim (2) on $C_5$
  (`main.tex:391-395, 743-744, 869-870`).
- `table5_clause10_typo_satisfied`: Formalization Notes witness for the literal clause printed in
  Table 5 row (10) (`main.tex:863`).
-/

public section

namespace Papers.arxiv_2309_02258

open SimpleGraph
open Cslib.Logic.PL

/-! ### 1. Unger's Recursive Characterization and CNF Encoding for $C_k$ ($k \ge 5$) -/

section CycleEncoding

private def cyclePair {k : ℕ} (f : Sym2 (Fin k) → Bool) (a b : ℕ) : Bool :=
  if h : a < k ∧ b < k then f s(⟨a, h.1⟩, ⟨b, h.2⟩) else false

/-- Unger's recursive Boolean function $h(v_x, v_i)$ (`main.tex:751-765`, 0-based `x ∈ {0, 1}`
corresponding to $v_1, v_2$ and `i` corresponding to $v_{i+1}$). -/
def cycleH {k : ℕ} (f : Sym2 (Fin k) → Bool) (x : Fin 2) : ℕ → Bool
  | i =>
    if i ≤ x.1 then decide (i = x.1)
    else if i = x.1 + 1 then false
    else if i = x.1 + 2 then cyclePair f x.1 (x.1 + 2)
    else
      if cyclePair f (i - 2) i = true then cycleH f x (i - 2)
      else !cycleH f x (i - 2) && !cycleH f x (i - 1)

/-- Base equation $h(v_x, v_{x+1}) = \mathtt{false}$ (`main.tex:754`). -/
theorem cycleH_add_one {k : ℕ} (f : Sym2 (Fin k) → Bool) (x : Fin 2) :
    cycleH f x (x.1 + 1) = false := by
  rw [cycleH]
  have h1 : ¬ x.1 + 1 ≤ x.1 := by lia
  simp [h1]

/-- Base equation $h(v_x, v_{x+2}) = c_{\mathrm{aux}}(v_x, v_{x+2})$ (`main.tex:756`). -/
theorem cycleH_add_two {k : ℕ} (f : Sym2 (Fin k) → Bool) (x : Fin 2) (hx : x.1 + 2 < k) :
    cycleH f x (x.1 + 2) = f s(⟨x.1, by lia⟩, ⟨x.1 + 2, hx⟩) := by
  rw [cycleH]
  have h1 : ¬ x.1 + 2 ≤ x.1 := by lia
  have h2 : ¬ x.1 + 2 = x.1 + 1 := by lia
  simp only [h1, h2, ↓reduceIte, cyclePair]
  have hlt : x.1 < k ∧ x.1 + 2 < k := ⟨by lia, hx⟩
  simp [hlt]

/-- Recurrence equation for $h(v_x, v_i)$ when $x + 3 \le i < k$ (`main.tex:757-765`). -/
theorem cycleH_step {k : ℕ} (f : Sym2 (Fin k) → Bool) (x : Fin 2) {i : ℕ}
    (hi : x.1 + 3 ≤ i) (hik : i < k) :
    cycleH f x i =
      if f s(⟨i - 2, by lia⟩, ⟨i, hik⟩) = true then cycleH f x (i - 2)
      else !cycleH f x (i - 2) && !cycleH f x (i - 1) := by
  rw [cycleH]
  have h1 : ¬ i ≤ x.1 := by lia
  have h2 : ¬ i = x.1 + 1 := by lia
  have h3 : ¬ i = x.1 + 2 := by lia
  have hlt : i - 2 < k ∧ i < k := ⟨by lia, hik⟩
  simp [h1, h2, h3, cyclePair, hlt]

private lemma fin3_third_ne_left (a b : Fin 3) (h : a ≠ b) : -(a + b) ≠ a := by
  revert h; fin_cases a <;> fin_cases b <;> decide

private lemma fin3_third_ne_right (a b : Fin 3) (h : a ≠ b) : -(a + b) ≠ b := by
  revert h; fin_cases a <;> fin_cases b <;> decide

private lemma fin3_eq_third_iff (a b c : Fin 3) (h : a ≠ b) :
    c = -(a + b) ↔ c ≠ a ∧ c ≠ b := by
  revert h; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma fin3_decide_eq_third (a b c : Fin 3) (h : a ≠ b) :
    (!decide (a = c) && !decide (b = c)) = decide (-(a + b) = c) := by
  revert h; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private def cyclePathColor {k : ℕ} (f : Sym2 (Fin k) → Bool) : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if cyclePair f n (n + 2) = true then cyclePathColor f n
    else -(cyclePathColor f n + cyclePathColor f (n + 1))

private lemma cyclePathColor_adj_ne {k : ℕ} (f : Sym2 (Fin k) → Bool) (n : ℕ) :
    cyclePathColor f n ≠ cyclePathColor f (n + 1) := by
  induction n with
  | zero => simp [cyclePathColor]
  | succ m ih =>
    simp only [cyclePathColor]
    split_ifs
    · exact ih.symm
    · exact (fin3_third_ne_right _ _ ih).symm

private lemma cyclePathColor_dist2_iff {k : ℕ} (f : Sym2 (Fin k) → Bool) {n : ℕ}
    (hn : n + 2 < k) :
    cyclePathColor f n = cyclePathColor f (n + 2) ↔
      f s(⟨n, by lia⟩, ⟨n + 2, hn⟩) = true := by
  have hlt : n < k ∧ n + 2 < k := ⟨by lia, hn⟩
  simp only [cyclePathColor, cyclePair, hlt, and_self, ↓reduceDIte]
  split_ifs with h
  · simp [h]
  · have hne : cyclePathColor f n ≠ cyclePathColor f (n + 1) := cyclePathColor_adj_ne f n
    have hneq := (fin3_third_ne_left _ _ hne).symm
    have hff : f s(⟨n, by lia⟩, ⟨n + 2, hn⟩) = false := Bool.eq_false_iff.mpr h
    simp only [hff, Bool.false_eq_true, iff_false]
    exact hneq

private lemma cycleH_eq_decide_cyclePathColor {k : ℕ} (f : Sym2 (Fin k) → Bool) (x : Fin 2) :
    ∀ i : ℕ, x.1 + 1 ≤ i → i < k →
      cycleH f x i = decide (cyclePathColor f i = cyclePathColor f x.1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hlo hik
    by_cases h1 : i = x.1 + 1
    · subst h1
      rw [cycleH_add_one]
      have hne := (cyclePathColor_adj_ne f x.1).symm
      simp [hne]
    · by_cases h2 : i = x.1 + 2
      · subst h2
        rw [cycleH_add_two f x hik]
        have hiff := cyclePathColor_dist2_iff f hik
        rw [eq_comm] at hiff
        cases hf : f s(⟨x.1, by lia⟩, ⟨x.1 + 2, hik⟩) <;> simp_all
      · have h3 : x.1 + 3 ≤ i := by lia
        rw [cycleH_step f x h3 hik]
        have ih2 := ih (i - 2) (by lia) (by lia) (by lia)
        have ih1 := ih (i - 1) (by lia) (by lia) (by lia)
        have hi2 : (i - 2) + 2 = i := by lia
        have hcol_ne : cyclePathColor f (i - 2) ≠ cyclePathColor f (i - 1) := by
          simpa only [show i - 2 + 1 = i - 1 by lia] using cyclePathColor_adj_ne f (i - 2)
        have hstep_col : cyclePathColor f i =
            if f s(⟨i - 2, by lia⟩, ⟨i, hik⟩) = true then cyclePathColor f (i - 2)
            else -(cyclePathColor f (i - 2) + cyclePathColor f (i - 1)) := by
          conv_lhs => rw [← hi2]
          simp only [cyclePathColor, cyclePair, hi2]
          have hlt : i - 2 < k ∧ i < k := ⟨by lia, hik⟩
          simp [hlt, show i - 2 + 1 = i - 1 by lia]
        rw [hstep_col, ih2, ih1]
        split_ifs with hf
        · rfl
        · exact fin3_decide_eq_third (cyclePathColor f (i - 2)) (cyclePathColor f (i - 1))
            (cyclePathColor f x.1) hcol_ne

private lemma cycleGraph_adj_consecutive {k : ℕ} (hk : 5 ≤ k) {i : ℕ} (hi : i + 1 < k) :
    (SimpleGraph.cycleGraph k).Adj ⟨i, by lia⟩ ⟨i + 1, hi⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [Fin.sub_def]
  simp only [show k - i + (i + 1) = k + 1 by lia, Nat.add_mod_left,
    Nat.mod_eq_of_lt (show 1 < k by lia)]

private lemma cycleGraph_adj_wrap {k : ℕ} (hk : 5 ≤ k) :
    (SimpleGraph.cycleGraph k).Adj ⟨0, by lia⟩ ⟨k - 1, by lia⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  left
  rw [Fin.sub_def]
  simp only [show k - (k - 1) + 0 = 1 by lia, Nat.mod_eq_of_lt (show 1 < k by lia)]

private lemma cycleGraph_not_adj_dist2 {k : ℕ} (hk : 5 ≤ k) {i : ℕ} (hi : i + 2 < k) :
    ¬ (SimpleGraph.cycleGraph k).Adj ⟨i, by lia⟩ ⟨i + 2, hi⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  rintro (h | h) <;> rw [Fin.sub_def] at h
  · have : (k - (i + 2) + i) % k = k - 2 := by
      rw [show k - (i + 2) + i = k - 2 by lia, Nat.mod_eq_of_lt (by lia)]
    lia
  · have : (k - i + (i + 2)) % k = 2 := by
      rw [show k - i + (i + 2) = k + 2 by lia, Nat.add_mod_left, Nat.mod_eq_of_lt (by lia)]
    lia

private lemma cycleGraph_mem_P_dist2 {k : ℕ} (hk : 5 ≤ k) {i : ℕ} (hi : i + 2 < k) :
    s((⟨i, by lia⟩ : Fin k), ⟨i + 2, hi⟩) ∈ commonNeighborPairs (SimpleGraph.cycleGraph k) := by
  rw [mem_commonNeighborPairs_mk]
  refine ⟨by intro h; have := congrArg Fin.val h; lia,
    cycleGraph_not_adj_dist2 hk hi, ⟨i + 1, by lia⟩,
    cycleGraph_adj_consecutive hk (by lia),
    (cycleGraph_adj_consecutive hk hi).symm⟩

private lemma cycleGraph_mem_P_wrap0 {k : ℕ} (hk : 5 ≤ k) :
    s((⟨0, by lia⟩ : Fin k), ⟨k - 2, by lia⟩) ∈
      commonNeighborPairs (SimpleGraph.cycleGraph k) := by
  rw [mem_commonNeighborPairs_mk]
  refine ⟨by intro h; have := congrArg Fin.val h; lia, ?_, ⟨k - 1, by lia⟩,
    cycleGraph_adj_wrap hk, ?_⟩
  · rw [SimpleGraph.cycleGraph_adj']
    rintro (h | h) <;> rw [Fin.sub_def] at h
    · have : (k - (k - 2) + 0) % k = 2 := by
        rw [show k - (k - 2) + 0 = 2 by lia, Nat.mod_eq_of_lt (by lia)]
      lia
    · have : (k - 0 + (k - 2)) % k = k - 2 := by
        rw [show k - 0 + (k - 2) = k + (k - 2) by lia, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by lia)]
      lia
  · have hcon := cycleGraph_adj_consecutive hk (i := k - 2) (by lia)
    simpa only [show k - 2 + 1 = k - 1 by lia] using hcon

private lemma cycleGraph_mem_P_wrap1 {k : ℕ} (hk : 5 ≤ k) :
    s((⟨1, by lia⟩ : Fin k), ⟨k - 1, by lia⟩) ∈
      commonNeighborPairs (SimpleGraph.cycleGraph k) := by
  rw [mem_commonNeighborPairs_mk]
  refine ⟨by intro h; have := congrArg Fin.val h; lia, ?_, ⟨0, by lia⟩,
    (cycleGraph_adj_consecutive hk (i := 0) (by lia)).symm,
    (cycleGraph_adj_wrap hk).symm⟩
  · rw [SimpleGraph.cycleGraph_adj']
    rintro (h | h) <;> rw [Fin.sub_def] at h
    · have : (k - (k - 1) + 1) % k = 2 := by
        rw [show k - (k - 1) + 1 = 2 by lia, Nat.mod_eq_of_lt (by lia)]
      lia
    · have : (k - 1 + (k - 1)) % k = k - 2 := by
        rw [show k - 1 + (k - 1) = k + (k - 2) by lia, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by lia)]
      lia

private lemma cycleGraph_adj_iff_nat {k : ℕ} (hk : 5 ≤ k) {a b : Fin k} :
    (SimpleGraph.cycleGraph k).Adj a b ↔
      a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 ∨ (a.1 = 0 ∧ b.1 = k - 1) ∨ (b.1 = 0 ∧ a.1 = k - 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ p q : Fin k, (p - q).1 = 1 ↔ q.1 + 1 = p.1 ∨ (p.1 = 0 ∧ q.1 = k - 1) := by
    intro p q
    have hp := p.2; have hq := q.2
    rw [Fin.sub_def]
    dsimp only
    by_cases hle : q.1 ≤ p.1
    · have : (k - q.1 + p.1) % k = p.1 - q.1 := by
        rw [show k - q.1 + p.1 = k + (p.1 - q.1) by lia, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by lia)]
      rw [this]; constructor <;> intro h <;> lia
    · have : (k - q.1 + p.1) % k = k - q.1 + p.1 := Nat.mod_eq_of_lt (by lia)
      rw [this]; constructor <;> intro h <;> lia
  rw [hsub a b, hsub b a]
  tauto

private lemma cycleGraph_mem_P_cases {k : ℕ} (hk : 5 ≤ k) {u v : Fin k}
    (h : s(u, v) ∈ commonNeighborPairs (SimpleGraph.cycleGraph k)) :
    u.1 + 2 = v.1 ∨ v.1 + 2 = u.1 ∨
    (u.1 = 0 ∧ v.1 = k - 2) ∨ (v.1 = 0 ∧ u.1 = k - 2) ∨
    (u.1 = 1 ∧ v.1 = k - 1) ∨ (v.1 = 1 ∧ u.1 = k - 1) := by
  rw [mem_commonNeighborPairs_mk] at h
  rcases h with ⟨hne, _, w, huw, hvw⟩
  rw [cycleGraph_adj_iff_nat hk] at huw hvw
  have hu := u.2; have hv := v.2; have hw := w.2
  have hne' : u.1 ≠ v.1 := fun heq ↦ hne (Fin.ext heq)
  lia

/-- **Unger's Cycle Realizability Theorem (`main.tex:766-771`)**:
For every cycle $C_k$ with $k \ge 5$, an auxiliary coloring function `f` on $\mathcal{P}(C_k)$ is
realizable if and only if $h(v_1, v_k) = \mathtt{false}$, $h(v_1, v_{k-1}) = f(v_1, v_{k-1})$, and
$h(v_2, v_k) = f(v_2, v_k)$. -/
theorem cycle_realizable_iff_cycleH {k : ℕ} (hk : 5 ≤ k) (f : Sym2 (Fin k) → Bool) :
    IsRealizable (SimpleGraph.cycleGraph k)
        (commonNeighborPairs (SimpleGraph.cycleGraph k)) (fun p ↦ f p.1) ↔
      cycleH f 0 (k - 1) = false ∧
      cycleH f 0 (k - 2) = f s(⟨0, by lia⟩, ⟨k - 2, by lia⟩) ∧
      cycleH f 1 (k - 1) = f s(⟨1, by lia⟩, ⟨k - 1, by lia⟩) := by
  rw [isRealizable_iff]
  constructor
  · rintro ⟨col, hcol⟩
    have htrack : ∀ x : Fin 2, ∀ i : ℕ, x.1 + 1 ≤ i → (hik : i < k) →
        cycleH f x i = decide (col ⟨i, hik⟩ = col ⟨x.1, by lia⟩) := by
      intro x i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hlo hik
        by_cases h1 : i = x.1 + 1
        · subst h1
          rw [cycleH_add_one]
          have hne : col ⟨x.1 + 1, hik⟩ ≠ col ⟨x.1, by lia⟩ :=
            (col.valid (cycleGraph_adj_consecutive hk hik)).symm
          simp [hne]
        · by_cases h2 : i = x.1 + 2
          · subst h2
            rw [cycleH_add_two f x hik]
            have hspec := hcol ⟨s(⟨x.1, by lia⟩, ⟨x.1 + 2, hik⟩),
              cycleGraph_mem_P_dist2 hk hik⟩
            rw [sameColor_mk, eq_comm] at hspec
            cases hf : f s(⟨x.1, by lia⟩, ⟨x.1 + 2, hik⟩) <;> simp_all
          · have h3 : x.1 + 3 ≤ i := by lia
            rw [cycleH_step f x h3 hik]
            have ih2 := ih (i - 2) (by lia) (by lia) (by lia)
            have ih1 := ih (i - 1) (by lia) (by lia) (by lia)
            have hi2 : (i - 2) + 2 = i := by lia
            have hpair := hcol ⟨s(⟨i - 2, by lia⟩, ⟨i, hik⟩), by
              simpa only [hi2] using cycleGraph_mem_P_dist2 hk (i := i - 2) (by lia)⟩
            rw [sameColor_mk] at hpair
            have hne1 : col ⟨i - 2, by lia⟩ ≠ col ⟨i - 1, by lia⟩ := by
              have hcon := cycleGraph_adj_consecutive hk (i := i - 2) (by lia)
              exact col.valid (by simpa only [show i - 2 + 1 = i - 1 by lia] using hcon)
            have hne2 : col ⟨i - 1, by lia⟩ ≠ col ⟨i, hik⟩ := by
              have hcon := cycleGraph_adj_consecutive hk (i := i - 1) (by lia)
              exact col.valid (by simpa only [show i - 1 + 1 = i by lia] using hcon)
            rw [ih2, ih1]
            split_ifs with hf
            · have heq : col ⟨i - 2, by lia⟩ = col ⟨i, hik⟩ := hpair.mpr hf
              rw [heq]
            · have hne3 : col ⟨i, hik⟩ ≠ col ⟨i - 2, by lia⟩ := fun heq ↦
                hf (hpair.mp heq.symm)
              have hcol_eq : col ⟨i, hik⟩ =
                  -(col ⟨i - 2, by lia⟩ + col ⟨i - 1, by lia⟩) :=
                (fin3_eq_third_iff _ _ _ hne1).mpr ⟨hne3, hne2.symm⟩
              rw [hcol_eq]
              exact fin3_decide_eq_third (col ⟨i - 2, by lia⟩) (col ⟨i - 1, by lia⟩)
                (col ⟨x.1, by lia⟩) hne1
    refine ⟨?_, ?_, ?_⟩
    · rw [htrack 0 (k - 1) (by lia) (by lia)]
      have hne : col ⟨k - 1, by lia⟩ ≠ col ⟨0, by lia⟩ :=
        (col.valid (cycleGraph_adj_wrap hk)).symm
      simp [hne]
    · rw [htrack 0 (k - 2) (by lia) (by lia)]
      have hspec := hcol ⟨_, cycleGraph_mem_P_wrap0 hk⟩
      rw [sameColor_mk, eq_comm] at hspec
      cases hf : f s(⟨0, by lia⟩, ⟨k - 2, by lia⟩) <;> simp_all
    · rw [htrack 1 (k - 1) (by lia) (by lia)]
      have hspec := hcol ⟨_, cycleGraph_mem_P_wrap1 hk⟩
      rw [sameColor_mk, eq_comm] at hspec
      cases hf : f s(⟨1, by lia⟩, ⟨k - 1, by lia⟩) <;> simp_all
  · rintro ⟨hwrap, h0k2, h1k1⟩
    rw [cycleH_eq_decide_cyclePathColor f 0 (k - 1) (by lia) (by lia)] at hwrap
    rw [cycleH_eq_decide_cyclePathColor f 0 (k - 2) (by lia) (by lia)] at h0k2
    rw [cycleH_eq_decide_cyclePathColor f 1 (k - 1) (by lia) (by lia)] at h1k1
    have hwrap_ne : cyclePathColor f 0 ≠ cyclePathColor f (k - 1) := by
      intro heq
      rw [heq.symm] at hwrap
      simp at hwrap
    let col : (SimpleGraph.cycleGraph k).Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk (fun v : Fin k ↦ cyclePathColor f v.1) (by
        intro u v huv
        rw [cycleGraph_adj_iff_nat hk] at huv
        rcases huv with h1 | h2 | ⟨h0, hk1⟩ | ⟨h0, hk1⟩
        · rw [← h1]; exact cyclePathColor_adj_ne f u.1
        · rw [← h2]; exact (cyclePathColor_adj_ne f v.1).symm
        · rw [h0, hk1]; exact hwrap_ne
        · rw [h0, hk1]; exact hwrap_ne.symm)
    refine ⟨col, fun p ↦ ?_⟩
    rcases p with ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ u v =>
      rw [sameColor_mk]
      change cyclePathColor f u.1 = cyclePathColor f v.1 ↔ f s(u, v) = true
      rcases cycleGraph_mem_P_cases hk hq with
          h1 | h2 | ⟨hu0, hv2⟩ | ⟨hv0, hu2⟩ | ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩
      · have hiff := cyclePathColor_dist2_iff f (n := u.1) (by lia)
        have hv_eq : (⟨u.1 + 2, by lia⟩ : Fin k) = v := Fin.ext h1
        have hu_eq : (⟨u.1, by lia⟩ : Fin k) = u := Fin.ext rfl
        rw [← h1]
        simpa only [hv_eq, hu_eq] using hiff
      · have hiff := cyclePathColor_dist2_iff f (n := v.1) (by lia)
        have hu_eq : (⟨v.1 + 2, by lia⟩ : Fin k) = u := Fin.ext h2
        have hv_eq : (⟨v.1, by lia⟩ : Fin k) = v := Fin.ext rfl
        rw [eq_comm, Sym2.eq_swap, ← h2]
        simpa only [hu_eq, hv_eq] using hiff
      · have hu_eq : u = ⟨0, by lia⟩ := Fin.ext hu0
        have hv_eq : v = ⟨k - 2, by lia⟩ := Fin.ext hv2
        rw [hu_eq, hv_eq, eq_comm, ← h0k2]
        simp
      · have hu_eq : u = ⟨k - 2, by lia⟩ := Fin.ext hu2
        have hv_eq : v = ⟨0, by lia⟩ := Fin.ext hv0
        rw [hu_eq, hv_eq, Sym2.eq_swap, ← h0k2]
        simp
      · have hu_eq : u = ⟨1, by lia⟩ := Fin.ext hu1
        have hv_eq : v = ⟨k - 1, by lia⟩ := Fin.ext hv1
        rw [hu_eq, hv_eq, eq_comm, ← h1k1]
        simp
      · have hu_eq : u = ⟨k - 1, by lia⟩ := Fin.ext hu1
        have hv_eq : v = ⟨1, by lia⟩ := Fin.ext hv1
        rw [hu_eq, hv_eq, Sym2.eq_swap, ← h1k1]
        simp

/-- Variables of Unger's cycle CNF formula $\Phi(C_k)$ (`main.tex:772-801`):
`pair p` represents $c_{\mathrm{aux}}(p)$, and `hVar x i` represents $h(v_x, v_i)$. -/
inductive CycleVar (k : ℕ) where
  /-- Auxiliary coloring variable $c_{\mathrm{aux}}(p)$ for a pair $p \in \binom{V(C_k)}{2}$. -/
  | pair (p : Sym2 (Fin k))
  /-- Recursive tracking variable $h(v_x, v_i)$ for $x \in \{0, 1\}$, $i \in \mathrm{Fin}\,k$. -/
  | hVar (x : Fin 2) (i : Fin k)
  deriving DecidableEq

/-- The 5 recurrence clauses encoding $h(v_x, v_i) = \text{ite}(c(v_{i-2}, v_i), h(v_x, v_{i-2}),
\neg h(v_x, v_{i-2}) \wedge \neg h(v_x, v_{i-1}))$ (`main.tex:784-799`). -/
def cycleStepClauses {k : ℕ} (x : Fin 2) (i : ℕ) (hi : 2 ≤ i) (hik : i < k) :
    CNF (CycleVar k) :=
  let cVar : CycleVar k := .pair s(⟨i - 2, by lia⟩, ⟨i, hik⟩)
  let hiVar : CycleVar k := .hVar x ⟨i, hik⟩
  let hi2Var : CycleVar k := .hVar x ⟨i - 2, by lia⟩
  let hi1Var : CycleVar k := .hVar x ⟨i - 1, by lia⟩
  [ [(cVar, false), (hiVar, false), (hi2Var, true)],
    [(cVar, false), (hiVar, true), (hi2Var, false)],
    [(cVar, true), (hiVar, false), (hi2Var, false)],
    [(cVar, true), (hiVar, false), (hi1Var, false)],
    [(cVar, true), (hiVar, true), (hi2Var, true), (hi1Var, true)] ]

private lemma cycleStepClauses_eval_iff {k : ℕ} (x : Fin 2) (i : ℕ) (hi : 2 ≤ i) (hik : i < k)
    (σ : CycleVar k → Bool) :
    (cycleStepClauses x i hi hik).eval σ = true ↔
      σ (.hVar x ⟨i, hik⟩) =
        if σ (.pair s(⟨i - 2, by lia⟩, ⟨i, hik⟩)) = true then σ (.hVar x ⟨i - 2, by lia⟩)
        else !σ (.hVar x ⟨i - 2, by lia⟩) && !σ (.hVar x ⟨i - 1, by lia⟩) := by
  simp only [cycleStepClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ (.pair s(⟨i - 2, by lia⟩, ⟨i, hik⟩)) <;>
    cases σ (.hVar x ⟨i, hik⟩) <;>
    cases σ (.hVar x ⟨i - 2, by lia⟩) <;>
    cases σ (.hVar x ⟨i - 1, by lia⟩) <;> decide

private def iffClauses {V : Type*} (a b : V) : CNF V :=
  [[(a, true), (b, false)], [(a, false), (b, true)]]

private lemma iffClauses_eval_iff {V : Type*} (a b : V) (σ : V → Bool) :
    (iffClauses a b).eval σ = true ↔ σ a = σ b := by
  simp only [iffClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ a <;> cases σ b <;> decide

/-- Unger's linear-size CNF formula $\Phi(C_k)$ for $k \ge 5$ (`main.tex:772-801`). -/
def cycleCNF (k : ℕ) (hk : 5 ≤ k) : CNF (CycleVar k) :=
  [ [(.hVar 0 ⟨1, by lia⟩, false)],
    [(.hVar 1 ⟨2, by lia⟩, false)],
    [(.hVar 0 ⟨k - 1, by lia⟩, false)] ] ++
  iffClauses (.hVar 0 ⟨2, by lia⟩) (.pair s(⟨0, by lia⟩, ⟨2, by lia⟩)) ++
  iffClauses (.hVar 1 ⟨3, by lia⟩) (.pair s(⟨1, by lia⟩, ⟨3, by lia⟩)) ++
  iffClauses (.hVar 0 ⟨k - 2, by lia⟩) (.pair s(⟨0, by lia⟩, ⟨k - 2, by lia⟩)) ++
  iffClauses (.hVar 1 ⟨k - 1, by lia⟩) (.pair s(⟨1, by lia⟩, ⟨k - 1, by lia⟩)) ++
  (List.finRange k).flatMap (fun i ↦
    if h : 3 ≤ i.1 then cycleStepClauses 0 i.1 (by lia) i.2 else []) ++
  (List.finRange k).flatMap (fun j ↦
    if h : 4 ≤ j.1 then cycleStepClauses 1 j.1 (by lia) j.2 else [])

/-- Exact characterization of the satisfying assignments of `cycleCNF k hk` (`main.tex:766-801`). -/
theorem cycleCNF_eval_iff_cycleH {k : ℕ} (hk : 5 ≤ k) (σ : CycleVar k → Bool) :
    (cycleCNF k hk).eval σ = true ↔
      (∀ (x : Fin 2) (i : Fin k), x.1 + 1 ≤ i.1 →
        σ (.hVar x i) = cycleH (fun p ↦ σ (.pair p)) x i.1) ∧
      cycleH (fun p ↦ σ (.pair p)) 0 (k - 1) = false ∧
      cycleH (fun p ↦ σ (.pair p)) 0 (k - 2) = σ (.pair s(⟨0, by lia⟩, ⟨k - 2, by lia⟩)) ∧
      cycleH (fun p ↦ σ (.pair p)) 1 (k - 1) = σ (.pair s(⟨1, by lia⟩, ⟨k - 1, by lia⟩)) := by
  let f : Sym2 (Fin k) → Bool := fun p ↦ σ (.pair p)
  have hraw : (cycleCNF k hk).eval σ = true ↔
      σ (.hVar 0 ⟨1, by lia⟩) = false ∧
      σ (.hVar 1 ⟨2, by lia⟩) = false ∧
      σ (.hVar 0 ⟨k - 1, by lia⟩) = false ∧
      σ (.hVar 0 ⟨2, by lia⟩) = f s(⟨0, by lia⟩, ⟨2, by lia⟩) ∧
      σ (.hVar 1 ⟨3, by lia⟩) = f s(⟨1, by lia⟩, ⟨3, by lia⟩) ∧
      σ (.hVar 0 ⟨k - 2, by lia⟩) = f s(⟨0, by lia⟩, ⟨k - 2, by lia⟩) ∧
      σ (.hVar 1 ⟨k - 1, by lia⟩) = f s(⟨1, by lia⟩, ⟨k - 1, by lia⟩) ∧
      (∀ (i : Fin k) (hi : 3 ≤ i.1),
        σ (.hVar 0 i) =
          if f s(⟨i.1 - 2, by lia⟩, i) = true then σ (.hVar 0 ⟨i.1 - 2, by lia⟩)
          else !σ (.hVar 0 ⟨i.1 - 2, by lia⟩) && !σ (.hVar 0 ⟨i.1 - 1, by lia⟩)) ∧
      (∀ (j : Fin k) (hj : 4 ≤ j.1),
        σ (.hVar 1 j) =
          if f s(⟨j.1 - 2, by lia⟩, j) = true then σ (.hVar 1 ⟨j.1 - 2, by lia⟩)
          else !σ (.hVar 1 ⟨j.1 - 2, by lia⟩) && !σ (.hVar 1 ⟨j.1 - 1, by lia⟩)) := by
    simp only [cycleCNF, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
      Clause.eval_nil, Literal.eval_mk, Bool.and_eq_true, Bool.and_true, Bool.or_false,
      iffClauses_eval_iff, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_imp_iff,
      beq_iff_eq]
    have hstep0 : (∀ i : Fin k,
        (if h : 3 ≤ i.1 then cycleStepClauses 0 i.1 (by lia) i.2 else []).eval σ = true) ↔
        ∀ (i : Fin k) (hi : 3 ≤ i.1),
          σ (.hVar 0 i) =
            if f s(⟨i.1 - 2, by lia⟩, i) = true then σ (.hVar 0 ⟨i.1 - 2, by lia⟩)
            else !σ (.hVar 0 ⟨i.1 - 2, by lia⟩) && !σ (.hVar 0 ⟨i.1 - 1, by lia⟩) := by
      constructor
      · intro h i hi
        have h' := h i
        simp only [hi, ↓reduceDIte, cycleStepClauses_eval_iff] at h'
        exact h'
      · intro h i
        split_ifs with hi
        · rw [cycleStepClauses_eval_iff]; exact h i hi
        · rfl
    have hstep1 : (∀ j : Fin k,
        (if h : 4 ≤ j.1 then cycleStepClauses 1 j.1 (by lia) j.2 else []).eval σ = true) ↔
        ∀ (j : Fin k) (hj : 4 ≤ j.1),
          σ (.hVar 1 j) =
            if f s(⟨j.1 - 2, by lia⟩, j) = true then σ (.hVar 1 ⟨j.1 - 2, by lia⟩)
            else !σ (.hVar 1 ⟨j.1 - 2, by lia⟩) && !σ (.hVar 1 ⟨j.1 - 1, by lia⟩) := by
      constructor
      · intro h j hj
        have h' := h j
        simp only [hj, ↓reduceDIte, cycleStepClauses_eval_iff] at h'
        exact h'
      · intro h j
        split_ifs with hj
        · rw [cycleStepClauses_eval_iff]; exact h j hj
        · rfl
    rw [hstep0, hstep1]
    tauto
  rw [hraw]
  constructor
  · rintro ⟨h01, h12, h0k1, h02, h13, h0k2, h1k1, hs0, hs1⟩
    have htrack : ∀ (x : Fin 2) (n : ℕ) (hn : n < k), x.1 + 1 ≤ n →
        σ (.hVar x ⟨n, hn⟩) = cycleH f x n := by
      intro x n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn hlo
        have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        rcases hx with rfl | rfl
        · by_cases h1 : n = 1
          · subst h1; rw [h01]; exact (cycleH_add_one f 0).symm
          · by_cases h2 : n = 2
            · subst h2; rw [h02]; exact (cycleH_add_two f 0 (by lia)).symm
            · have h3 : 3 ≤ n := by lia
              rw [hs0 ⟨n, hn⟩ h3, cycleH_step f 0 h3 hn,
                ih (n - 2) (by lia) (by lia) (by lia), ih (n - 1) (by lia) (by lia) (by lia)]
        · by_cases h1 : n = 2
          · subst h1; rw [h12]; exact (cycleH_add_one f 1).symm
          · by_cases h2 : n = 3
            · subst h2; rw [h13]; exact (cycleH_add_two f 1 (by lia)).symm
            · have h4 : 4 ≤ n := by lia
              rw [hs1 ⟨n, hn⟩ h4, cycleH_step f 1 h4 hn,
                ih (n - 2) (by lia) (by lia) (by lia), ih (n - 1) (by lia) (by lia) (by lia)]
    refine ⟨fun x i hi ↦ htrack x i.1 i.2 hi, ?_, ?_, ?_⟩
    · rw [← htrack 0 (k - 1) (by lia) (by lia)]; exact h0k1
    · rw [← htrack 0 (k - 2) (by lia) (by lia)]; exact h0k2
    · rw [← htrack 1 (k - 1) (by lia) (by lia)]; exact h1k1
  · rintro ⟨htrack, hwrap, h0k2, h1k1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrack 0 ⟨1, by lia⟩ (by lia)]; exact cycleH_add_one _ 0
    · rw [htrack 1 ⟨2, by lia⟩ (by lia)]; exact cycleH_add_one _ 1
    · rw [htrack 0 ⟨k - 1, by lia⟩ (by lia)]; exact hwrap
    · rw [htrack 0 ⟨2, by lia⟩ (by lia)]; exact cycleH_add_two _ 0 (by lia)
    · rw [htrack 1 ⟨3, by lia⟩ (by lia)]; exact cycleH_add_two _ 1 (by lia)
    · rw [htrack 0 ⟨k - 2, by lia⟩ (by lia)]; exact h0k2
    · rw [htrack 1 ⟨k - 1, by lia⟩ (by lia)]; exact h1k1
    · intro i hi
      rw [htrack 0 i (by lia), htrack 0 ⟨i.1 - 2, by lia⟩ (by lia),
        htrack 0 ⟨i.1 - 1, by lia⟩ (by lia), cycleH_step f 0 hi i.2]
    · intro j hj
      rw [htrack 1 j (by lia), htrack 1 ⟨j.1 - 2, by lia⟩ (by lia),
        htrack 1 ⟨j.1 - 1, by lia⟩ (by lia), cycleH_step f 1 hj j.2]

/-- An auxiliary coloring function `f` on $C_k$ ($k \ge 5$) is realizable if and only if it
extends to a satisfying truth assignment of Unger's CNF formula `cycleCNF k hk`
(`main.tex:167-169, 766-801`). -/
theorem cycleCNF_satisfiable_iff_realizable {k : ℕ} (hk : 5 ≤ k) (f : Sym2 (Fin k) → Bool) :
    (∃ σ : CycleVar k → Bool, (∀ p, σ (.pair p) = f p) ∧ (cycleCNF k hk).eval σ = true) ↔
      IsRealizable (SimpleGraph.cycleGraph k)
        (commonNeighborPairs (SimpleGraph.cycleGraph k)) (fun p ↦ f p.1) := by
  rw [cycle_realizable_iff_cycleH hk]
  constructor
  · rintro ⟨σ, hσ, hev⟩
    rw [cycleCNF_eval_iff_cycleH] at hev
    have hfun : (fun p ↦ σ (.pair p)) = f := funext hσ
    rw [hfun] at hev
    exact ⟨hev.2.1, by simpa only [hσ] using hev.2.2.1, by simpa only [hσ] using hev.2.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    let σ : CycleVar k → Bool
      | .pair p => f p
      | .hVar x i => cycleH f x i.1
    refine ⟨σ, fun _ ↦ rfl, (cycleCNF_eval_iff_cycleH hk σ).mpr ⟨fun _ _ _ ↦ rfl, h1, h2, h3⟩⟩

/-- For every `k ≥ 5`, Unger's CNF formula `cycleCNF k hk` is satisfiable (since $C_k$ is
3-colorable). -/
theorem cycleCNF_satisfiable {k : ℕ} (hk : 5 ≤ k) : (cycleCNF k hk).Satisfiable := by
  obtain ⟨col⟩ := cycleGraph_colorable_three (by lia : 3 ≤ k)
  let f : Sym2 (Fin k) → Bool :=
    Sym2.lift ⟨fun u v ↦ decide (col u = col v), fun _ _ ↦ by simp [eq_comm]⟩
  have hreal : IsRealizable (SimpleGraph.cycleGraph k)
      (commonNeighborPairs (SimpleGraph.cycleGraph k)) (fun p ↦ f p.1) :=
    isRealizable_of_coloring (SimpleGraph.cycleGraph k) _ col
  obtain ⟨σ, _, hev⟩ := (cycleCNF_satisfiable_iff_realizable hk f).mpr hreal
  exact ⟨σ, hev⟩

end CycleEncoding

/-! ### 2. $C_5$ Is Its Own Unique Important Subgraph (`main.tex:745`) -/

section Cycle5Important

/-- For `cycleGraph 5` with its chord placement `(cycleChordL 5, cycleChordR 5)`, `Set.univ` is the
only important subgraph (`main.tex:745`). -/
theorem cycle5_only_important_subgraph :
    importantSubgraphsExt (SimpleGraph.cycleGraph 5) (cycleChordL 5) (cycleChordR 5)
      (peelingLevel (cycleChordL 5) (cycleChordR 5)) = {Set.univ} := by
  have hp1 : ∀ x : Fin 5, x ∈ peeledUpTo (cycleChordL 5) (cycleChordR 5) 1 ↔
      x = 0 ∨ x = 3 ∨ x = 4 := by
    intro x
    rw [mem_peeledUpTo_succ, peeledUpTo_zero]
    simp only [Set.mem_empty_iff_false, false_or, imp_false,
      encases_cycleChord_iff (by lia : 4 ≤ 5)]
    fin_cases x <;> decide
  have hp2 : ∀ x : Fin 5, x ∈ peeledUpTo (cycleChordL 5) (cycleChordR 5) 2 := by
    intro x
    rw [mem_peeledUpTo_succ]
    simp only [hp1, encases_cycleChord_iff (by lia : 4 ≤ 5)]
    fin_cases x <;> decide
  have hsub12 : (Set.univ : Set (Fin 5)) ⊆
      peelingLevel (cycleChordL 5) (cycleChordR 5) 1 ∪
        peelingLevel (cycleChordL 5) (cycleChordR 5) 2 := by
    intro x _
    by_cases h1 : x ∈ peeledUpTo (cycleChordL 5) (cycleChordR 5) 1
    · left; rw [mem_peelingLevel_succ, peeledUpTo_zero]; exact ⟨h1, id⟩
    · right; rw [mem_peelingLevel_succ]; exact ⟨hp2 x, h1⟩
  ext S
  simp only [mem_importantSubgraphsExt_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨⟨k, hk, ⟨e⟩⟩, _⟩ | ⟨hsmall, _⟩)
    · classical
      have hcard : S.toFinset.card = k := by
        have h1 := Fintype.card_congr e.toEquiv
        rw [Fintype.card_fin] at h1
        simpa only [Set.toFinset_card] using h1
      have hle : S.toFinset.card ≤ 5 := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ S.toFinset
      have heq : S.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; lia)
      ext x
      simp only [Set.mem_univ, iff_true]
      exact Set.mem_toFinset.mp (heq ▸ Finset.mem_univ x)
    · exfalso
      rcases hsmall with h | h | h
      · obtain ⟨e⟩ := h
        exact cycleGraph_no_triangle (k := 5) (by lia)
          (e.symm 1 : Fin 5) (e.symm 2 : Fin 5) (e.symm 3 : Fin 5)
          (e.symm.map_adj_iff.mpr (by decide : pawGraph.Adj 1 2))
          (e.symm.map_adj_iff.mpr (by decide : pawGraph.Adj 2 3))
          (e.symm.map_adj_iff.mpr (by decide : pawGraph.Adj 3 1))
      · obtain ⟨e⟩ := h
        exact cycleGraph_no_triangle (k := 5) (by lia)
          (e.symm 0 : Fin 5) (e.symm 1 : Fin 5) (e.symm 2 : Fin 5)
          (e.symm.map_adj_iff.mpr (by decide : diamondGraph.Adj 0 1))
          (e.symm.map_adj_iff.mpr (by decide : diamondGraph.Adj 1 2))
          (e.symm.map_adj_iff.mpr (by decide : diamondGraph.Adj 2 0))
      · obtain ⟨e⟩ := h
        have hno4 : ∀ a b c d : Fin 5,
            a ≠ c → b ≠ d →
            (SimpleGraph.cycleGraph 5).Adj a b → (SimpleGraph.cycleGraph 5).Adj b c →
            (SimpleGraph.cycleGraph 5).Adj c d → (SimpleGraph.cycleGraph 5).Adj d a → False := by
          decide
        exact hno4 (e.symm 0) (e.symm 1) (e.symm 2) (e.symm 3)
          (fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective (Subtype.ext h)))
          (fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h)))
          (e.symm.map_adj_iff.mpr (by decide)) (e.symm.map_adj_iff.mpr (by decide))
          (e.symm.map_adj_iff.mpr (by decide)) (e.symm.map_adj_iff.mpr (by decide))
  · rintro rfl
    exact Or.inl ⟨⟨5, le_rfl, ⟨SimpleGraph.induceUnivIso (SimpleGraph.cycleGraph 5)⟩⟩,
      1, le_rfl, hsub12⟩

end Cycle5Important

/-! ### 3. Operational Formalization of Unger's Modified Backtracking Algorithm -/

section UngerBacktracking

variable {V : Type*}

/-- A single decision frame on the current root-to-leaf path of Unger's backtracking tree:
`var` is the assigned variable, `val` is its current truth value, and `triedBoth` records whether
both child branches (`true` and `false`) at this tree node have already been explored
(`main.tex:374-380, 811-818`). -/
@[ext]
structure StackFrame (V : Type*) where
  /-- Variable assigned at this node. -/
  var : V
  /-- Currently assigned Boolean value. -/
  val : Bool
  /-- Whether both truth values have been explored at this node. -/
  triedBoth : Bool
  deriving DecidableEq

/-- Full state of Unger's modified backtracking search: `stack` is the current path from the
deepest assigned node back to the root (head = most recently assigned), and `explored` logs all
`(var, val)` assignments explored anywhere in the backtracking tree (`main.tex:379-380`). -/
@[ext]
structure BacktrackState (V : Type*) where
  /-- Current active path (head = deepest node). -/
  stack : List (StackFrame V)
  /-- All `(var, val)` assignments visited anywhere in the backtracking tree so far. -/
  explored : List (V × Bool)
  deriving DecidableEq

/-- Partial Boolean assignment induced by a backtracking path `stack`. -/
def partialAssign [DecidableEq V] : List (StackFrame V) → V → Option Bool
  | [], _ => none
  | fr :: rest, v => if fr.var = v then some fr.val else partialAssign rest v

/-- A clause `c` is falsified by `stack` if every literal `(v, b) ∈ c` is assigned `!b`
(`main.tex:374-375, 813-814`). -/
def ClauseFalsified [DecidableEq V] (stack : List (StackFrame V)) (c : Clause V) : Prop :=
  ∀ l ∈ c, partialAssign stack l.1 = some (!l.2)

/-- Decidability of `ClauseFalsified`. -/
instance instDecidableClauseFalsified [DecidableEq V] (stack : List (StackFrame V))
    (c : Clause V) : Decidable (ClauseFalsified stack c) :=
  inferInstanceAs (Decidable (∀ l ∈ c, partialAssign stack l.1 = some (!l.2)))

/-- A CNF formula `φ` currently has a falsified clause under `stack`. -/
def FormulaHasFalsifiedClause [DecidableEq V] (stack : List (StackFrame V)) (φ : CNF V) : Prop :=
  ∃ c ∈ φ, ClauseFalsified stack c

/-- Decidability of `FormulaHasFalsifiedClause`. -/
instance instDecidableFormulaHasFalsifiedClause [DecidableEq V] (stack : List (StackFrame V))
    (φ : CNF V) : Decidable (FormulaHasFalsifiedClause stack φ) :=
  inferInstanceAs (Decidable (∃ c ∈ φ, ClauseFalsified stack c))

/-- Variable `v` is an *eligible jump target* for falsified clause `c` under the authors'
per-node reading of Unger's properties (1) and (2) (`main.tex:376-378, 816-818`):
`v` lies on the active path, flipping `v` satisfies a literal of `c`, and the opposite child edge
at that node has not yet been entered (`triedBoth = false`). -/
def EligibleJump (stack : List (StackFrame V)) (c : Clause V) (v : V) : Prop :=
  ∃ fr ∈ stack, fr.var = v ∧ fr.triedBoth = false ∧ (v, !fr.val) ∈ c

/-- Variable `v` is an *eligible jump target* under Unger's literal wording (`main.tex:379-380`,
"the new value of [the variable] is not already included in the backtracking tree"):
`(v, !fr.val)` has never appeared anywhere in `st.explored`. -/
def GlobalEligibleJump (st : BacktrackState V) (c : Clause V) (v : V) : Prop :=
  ∃ fr ∈ st.stack, fr.var = v ∧ (v, !fr.val) ∉ st.explored ∧ (v, !fr.val) ∈ c

/-- First unassigned variable in `order` with respect to `stack`. -/
def nextUnassigned [DecidableEq V] (stack : List (StackFrame V)) : List V → Option V
  | [] => none
  | v :: rest => if (partialAssign stack v).isNone then some v else nextUnassigned stack rest

/-- One valid step of Unger's modified backtracking algorithm on formula `φ` with variable order
`order` (`main.tex:373-382, 809-827`). -/
inductive UngerStep [DecidableEq V] (φ : CNF V) (order : List V) :
    BacktrackState V → BacktrackState V → Prop where
  /-- When no clause is falsified, assign the next unassigned variable `v` in `order` to `b`. -/
  | assign (st : BacktrackState V) (v : V) (b : Bool)
      (hno : ¬ FormulaHasFalsifiedClause st.stack φ)
      (hnext : nextUnassigned st.stack order = some v) :
      UngerStep φ order st ⟨⟨v, b, false⟩ :: st.stack, (v, b) :: st.explored⟩
  /-- When a clause `c ∈ φ` is falsified, jump to an ancestor frame `⟨v, val, false⟩` on the
  current path such that flipping `v` sets a literal of `c` to `true`, flip `v` to `!val`, and
  mark `triedBoth := true`. -/
  | jump (st : BacktrackState V) (c : Clause V) (pre suf : List (StackFrame V))
      (v : V) (val : Bool)
      (hc : c ∈ φ)
      (hfals : ClauseFalsified st.stack c)
      (hstack : st.stack = pre ++ ⟨v, val, false⟩ :: suf)
      (hlit : (v, !val) ∈ c) :
      UngerStep φ order st ⟨⟨v, !val, true⟩ :: suf, (v, !val) :: st.explored⟩

/-- Invariant: every frame on `st.stack` has its current value in `st.explored`, and every frame
with `triedBoth = true` also has its opposite value in `st.explored`. -/
def ExploredInvariant (st : BacktrackState V) : Prop :=
  ∀ fr ∈ st.stack, (fr.var, fr.val) ∈ st.explored ∧
    (fr.triedBoth = true → (fr.var, !fr.val) ∈ st.explored)

/-- `ExploredInvariant` holds for the initial empty state. -/
theorem exploredInvariant_init : ExploredInvariant (⟨[], []⟩ : BacktrackState V) := by
  intro _ h
  exact False.elim (List.not_mem_nil h)

/-- `UngerStep` preserves `ExploredInvariant`. -/
theorem ExploredInvariant.step [DecidableEq V] {φ : CNF V} {order : List V}
    {st st' : BacktrackState V} (hinv : ExploredInvariant st) (hstep : UngerStep φ order st st') :
    ExploredInvariant st' := by
  cases hstep with
  | assign v b _ _ =>
    intro fr hfr
    simp only [List.mem_cons] at hfr
    rcases hfr with rfl | hmem
    · exact ⟨List.mem_cons_self, fun h ↦ Bool.noConfusion h⟩
    · have h := hinv fr hmem
      exact ⟨List.mem_cons_of_mem _ h.1, fun ht ↦ List.mem_cons_of_mem _ (h.2 ht)⟩
  | jump c pre suf v val _ _ hstack _ =>
    intro fr hfr
    simp only [List.mem_cons] at hfr
    rcases hfr with rfl | hmem
    · have hprev : ⟨v, val, false⟩ ∈ st.stack := by rw [hstack]; simp
      have hval : (v, val) ∈ st.explored := (hinv _ hprev).1
      refine ⟨List.mem_cons_self, fun _ ↦ ?_⟩
      simpa only [Bool.not_not] using List.mem_cons_of_mem (v, !val) hval
    · have hprev : fr ∈ st.stack := by rw [hstack]; simp [hmem]
      have h := hinv fr hprev
      exact ⟨List.mem_cons_of_mem _ h.1, fun ht ↦ List.mem_cons_of_mem _ (h.2 ht)⟩

/-- `ExploredInvariant` holds for every state reachable from `⟨[], []⟩`. -/
theorem exploredInvariant_of_reachable [DecidableEq V] {φ : CNF V} {order : List V}
    {st : BacktrackState V}
    (hreach : Relation.ReflTransGen (UngerStep φ order) ⟨[], []⟩ st) :
    ExploredInvariant st := by
  induction hreach with
  | refl => exact exploredInvariant_init
  | tail _ hstep ih => exact ih.step hstep

/-- Unger's backtracking algorithm terminates and reports UNSAT at state `st` when a clause
`c ∈ φ` is falsified and no variable satisfies properties (1) and (2) (`main.tex:381, 826-827`). -/
def UngerReportsUnsat [DecidableEq V] (φ : CNF V) (st : BacktrackState V) : Prop :=
  ∃ c ∈ φ, ClauseFalsified st.stack c ∧ ∀ v : V, ¬ EligibleJump st.stack c v

/-- Global-tree reading of UNSAT termination (`main.tex:379-380`). -/
def UngerGlobalReportsUnsat [DecidableEq V] (φ : CNF V) (st : BacktrackState V) : Prop :=
  ∃ c ∈ φ, ClauseFalsified st.stack c ∧ ∀ v : V, ¬ GlobalEligibleJump st c v

/-- On any reachable state, reporting UNSAT under the per-node reading implies reporting UNSAT
under the global-tree reading as well (`main.tex:379-380`). -/
theorem ungerGlobalReportsUnsat_of_reportsUnsat [DecidableEq V] {φ : CNF V} {order : List V}
    {st : BacktrackState V}
    (hreach : Relation.ReflTransGen (UngerStep φ order) ⟨[], []⟩ st)
    (hunsat : UngerReportsUnsat φ st) :
    UngerGlobalReportsUnsat φ st := by
  have hinv := exploredInvariant_of_reachable hreach
  rcases hunsat with ⟨c, hc, hfals, hno⟩
  refine ⟨c, hc, hfals, fun v hglob ↦ ?_⟩
  rcases hglob with ⟨fr, hfr, rfl, hnotexp, hlit⟩
  cases htb : fr.triedBoth
  · exact hno fr.var ⟨fr, hfr, rfl, htb, hlit⟩
  · exact hnotexp ((hinv fr hfr).2 htb)

end UngerBacktracking

/-! ### 4. Explicit Counterexample Execution on $C_5$ (`main.tex:803-870`) -/

section C5BacktrackingCounterexample

private abbrev c5Phi : CNF (CycleVar 5) := cycleCNF 5 (by lia)

private abbrev vH25 : CycleVar 5 := .hVar 1 4
private abbrev vH14 : CycleVar 5 := .hVar 0 3
private abbrev vH24 : CycleVar 5 := .hVar 1 3
private abbrev vH13 : CycleVar 5 := .hVar 0 2
private abbrev vH15 : CycleVar 5 := .hVar 0 4
private abbrev vH23 : CycleVar 5 := .hVar 1 2
private abbrev vH12 : CycleVar 5 := .hVar 0 1
private abbrev vC35 : CycleVar 5 := .pair s(2, 4)
private abbrev vC24 : CycleVar 5 := .pair s(1, 3)
private abbrev vC13 : CycleVar 5 := .pair s(0, 2)
private abbrev vC14 : CycleVar 5 := .pair s(0, 3)
private abbrev vC25 : CycleVar 5 := .pair s(1, 4)

/-- The exact variable ordering from Appendix C (`main.tex:806-807`), extended with the remaining
three variables of `cycleCNF 5`. -/
def c5VarOrder : List (CycleVar 5) :=
  [vH25, vH14, vH24, vH13, vH15, vH23, vH12, vC35, vC24, vC13, vC14, vC25]

private inductive TraceAction where
  | assignTrue (v : CycleVar 5)
  | jump (c : Clause (CycleVar 5)) (pre suf : List (StackFrame (CycleVar 5)))
      (v : CycleVar 5) (val : Bool)

private def checkTraceStep (st : BacktrackState (CycleVar 5)) :
    TraceAction → Option (BacktrackState (CycleVar 5))
  | .assignTrue v =>
    if ¬ FormulaHasFalsifiedClause st.stack c5Phi ∧
       nextUnassigned st.stack c5VarOrder = some v then
      some ⟨⟨v, true, false⟩ :: st.stack, (v, true) :: st.explored⟩
    else none
  | .jump c pre suf v val =>
    if c ∈ c5Phi ∧ ClauseFalsified st.stack c ∧
       st.stack = pre ++ ⟨v, val, false⟩ :: suf ∧ (v, !val) ∈ c then
      some ⟨⟨v, !val, true⟩ :: suf, (v, !val) :: st.explored⟩
    else none

private def runTrace (st : BacktrackState (CycleVar 5)) :
    List TraceAction → Option (BacktrackState (CycleVar 5))
  | [] => some st
  | a :: rest => (checkTraceStep st a).bind (fun st' ↦ runTrace st' rest)

private lemma runTrace_sound {st st' : BacktrackState (CycleVar 5)} {acts : List TraceAction}
    (h : runTrace st acts = some st') :
    Relation.ReflTransGen (UngerStep c5Phi c5VarOrder) st st' := by
  induction acts generalizing st with
  | nil =>
    simp only [runTrace, Option.some.injEq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | cons a rest ih =>
    simp only [runTrace] at h
    cases hstep : checkTraceStep st a with
    | none => simp [hstep] at h
    | some mid =>
      simp only [hstep, Option.bind_some] at h
      have h1 : UngerStep c5Phi c5VarOrder st mid := by
        cases a with
        | assignTrue v =>
          simp only [checkTraceStep] at hstep
          split_ifs at hstep with hcond
          simp only [Option.some.injEq] at hstep
          subst hstep
          exact UngerStep.assign st v true hcond.1 hcond.2
        | jump c pre suf v val =>
          simp only [checkTraceStep] at hstep
          split_ifs at hstep with hcond
          simp only [Option.some.injEq] at hstep
          subst hstep
          exact UngerStep.jump st c pre suf v val hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
      exact Relation.ReflTransGen.head h1 (ih h)

private abbrev cl1 : Clause (CycleVar 5) := [(vH15, false)]
private abbrev cl2 : Clause (CycleVar 5) := [(vH23, false)]
private abbrev cl3 : Clause (CycleVar 5) := [(vH12, false)]
private abbrev cl4 : Clause (CycleVar 5) := [(vC35, false), (vH25, false), (vH23, true)]
private abbrev cl5 : Clause (CycleVar 5) := [(vC35, true), (vH25, false), (vH24, false)]
private abbrev cl6 : Clause (CycleVar 5) := [(vC35, false), (vH15, true), (vH13, false)]
private abbrev cl7 : Clause (CycleVar 5) := [(vC24, false), (vH14, false), (vH12, true)]
private abbrev cl8 : Clause (CycleVar 5) := [(vC24, true), (vH14, false), (vH13, false)]
private abbrev cl9 : Clause (CycleVar 5) := [(vH24, false), (vC24, true)]

/-- The falsified 4-literal clause `(v₃,v₅) ∨ h(v₂,v₅) ∨ h(v₂,v₃) ∨ h(v₂,v₄)` from `main.tex:798`
(with `j = 5`) at which Unger's backtracking algorithm runs out of eligible jump variables. -/
def c5DeadEndClause : Clause (CycleVar 5) :=
  [(vC35, true), (vH25, true), (vH23, true), (vH24, true)]

private def fT (v : CycleVar 5) : StackFrame (CycleVar 5) := ⟨v, true, false⟩
private def fF (v : CycleVar 5) : StackFrame (CycleVar 5) := ⟨v, false, true⟩

/-- Exact backtracking trace following Table 5 (`main.tex:838-868`), including all nine jumps
(1)–(9) and ending at the dead-end state for clause (10). -/
private def c5Table5Trace : List TraceAction :=
  let sBase1 := [fT vH13, fT vH24, fT vH14, fT vH25]
  let sBase2 := [fT vH13, fT vH24, fT vH14, fF vH25]
  let sBase3 := [fF vH13, fT vH24, fT vH14, fF vH25]
  let sBase4 := [fF vH24, fT vH14, fF vH25]
  [ -- Branch 1: h25=T, h14=T, h24=T, h13=T; conflicts (1)-(5)
    .assignTrue vH25, .assignTrue vH14, .assignTrue vH24, .assignTrue vH13,
    .assignTrue vH15, .jump cl1 [] sBase1 vH15 true,
    .assignTrue vH23, .jump cl2 [] (fF vH15 :: sBase1) vH23 true,
    .assignTrue vH12, .jump cl3 [] (fF vH23 :: fF vH15 :: sBase1) vH12 true,
    .assignTrue vC35, .jump cl4 [] (fF vH12 :: fF vH23 :: fF vH15 :: sBase1) vC35 true,
    .jump cl5 [fF vC35, fF vH12, fF vH23, fF vH15, fT vH13, fT vH24, fT vH14] [] vH25 true,
    -- Branch 2: h25=F, h14=T, h24=T, h13=T; conflicts (6)-(8)
    .assignTrue vH14, .assignTrue vH24, .assignTrue vH13,
    .assignTrue vH15, .jump cl1 [] sBase2 vH15 true,
    .assignTrue vH23, .jump cl2 [] (fF vH15 :: sBase2) vH23 true,
    .assignTrue vH12, .jump cl3 [] (fF vH23 :: fF vH15 :: sBase2) vH12 true,
    .assignTrue vC35, .jump cl6 [] (fF vH12 :: fF vH23 :: fF vH15 :: sBase2) vC35 true,
    .assignTrue vC24,
    .jump cl7 [] (fF vC35 :: fF vH12 :: fF vH23 :: fF vH15 :: sBase2) vC24 true,
    .jump cl8 [fF vC24, fF vC35, fF vH12, fF vH23, fF vH15]
      [fT vH24, fT vH14, fF vH25] vH13 true,
    -- Branch 3: h25=F, h14=T, h24=T, h13=F; conflict (9)
    .assignTrue vH15, .jump cl1 [] sBase3 vH15 true,
    .assignTrue vH23, .jump cl2 [] (fF vH15 :: sBase3) vH23 true,
    .assignTrue vH12, .jump cl3 [] (fF vH23 :: fF vH15 :: sBase3) vH12 true,
    .assignTrue vC35, .assignTrue vC24,
    .jump cl7 [] (fT vC35 :: fF vH12 :: fF vH23 :: fF vH15 :: sBase3) vC24 true,
    .jump cl9 [fF vC24, fT vC35, fF vH12, fF vH23, fF vH15, fF vH13]
      [fT vH14, fF vH25] vH24 true,
    -- Branch 4: h25=F, h14=T, h24=F, h13=T; dead end at conflict (10)
    .assignTrue vH13,
    .assignTrue vH15, .jump cl1 [] (fT vH13 :: sBase4) vH15 true,
    .assignTrue vH23, .jump cl2 [] (fF vH15 :: fT vH13 :: sBase4) vH23 true,
    .assignTrue vH12, .jump cl3 [] (fF vH23 :: fF vH15 :: fT vH13 :: sBase4) vH12 true,
    .assignTrue vC35,
    .jump cl6 [] (fF vH12 :: fF vH23 :: fF vH15 :: fT vH13 :: sBase4) vC35 true ]

/-- The dead-end stack reached by `c5Table5Trace`. -/
def c5DeadEndStack : List (StackFrame (CycleVar 5)) :=
  [fF vC35, fF vH12, fF vH23, fF vH15, fT vH13, fF vH24, fT vH14, fF vH25]

private lemma c5Table5Trace_exec :
    ∃ exp : List (CycleVar 5 × Bool),
      runTrace ⟨[], []⟩ c5Table5Trace = some ⟨c5DeadEndStack, exp⟩ := by
  refine ⟨(runTrace ⟨[], []⟩ c5Table5Trace).elim [] (·.explored), ?_⟩
  decide

private lemma c5DeadEnd_clause_mem : c5DeadEndClause ∈ c5Phi := by
  decide

private lemma c5DeadEnd_clause_falsified : ClauseFalsified c5DeadEndStack c5DeadEndClause := by
  decide

private lemma c5DeadEnd_no_eligible_jump :
    ∀ v : CycleVar 5, ¬ EligibleJump c5DeadEndStack c5DeadEndClause v := by
  rintro v ⟨fr, hfr, rfl, htb, hlit⟩
  have hcheck : ∀ f ∈ c5DeadEndStack, f.triedBoth = false → (f.var, !f.val) ∉ c5DeadEndClause :=
    by decide
  exact hcheck fr hfr htb hlit

/-- **Headline Refutation of Unger's Claim (2) — Backtracking Counterexample on $C_5$
(Section 4 & Appendix C, `main.tex:391-395, 733-870`)**:
The 5-cycle `cycleGraph 5` is a connected, $K_4$-free, 3-colorable circle graph whose unique
important subgraph is itself and whose CNF formula `cycleCNF 5` is satisfiable; yet under the
variable order `c5VarOrder` (`main.tex:806-807`), there is a valid execution of Unger's modified
backtracking algorithm starting from the empty tree that terminates and reports UNSAT (under both
the per-node and global-tree interpretations of property (2)). -/
theorem refutation_unger_backtracking_c5 :
    IsCircleChordGraph (SimpleGraph.cycleGraph 5) ∧
    (SimpleGraph.cycleGraph 5).Connected ∧
    (SimpleGraph.cycleGraph 5).CliqueFree 4 ∧
    (SimpleGraph.cycleGraph 5).Colorable 3 ∧
    importantSubgraphsExt (SimpleGraph.cycleGraph 5) (cycleChordL 5) (cycleChordR 5)
      (peelingLevel (cycleChordL 5) (cycleChordR 5)) = {Set.univ} ∧
    (cycleCNF 5 (by lia)).Satisfiable ∧
    ∃ st : BacktrackState (CycleVar 5),
      Relation.ReflTransGen (UngerStep (cycleCNF 5 (by lia)) c5VarOrder) ⟨[], []⟩ st ∧
      UngerReportsUnsat (cycleCNF 5 (by lia)) st ∧
      UngerGlobalReportsUnsat (cycleCNF 5 (by lia)) st := by
  have hcol : (SimpleGraph.cycleGraph 5).Colorable 3 := cycleGraph_colorable_three (by lia)
  obtain ⟨exp, hexec⟩ := c5Table5Trace_exec
  have hreach := runTrace_sound hexec
  have hunsat : UngerReportsUnsat c5Phi ⟨c5DeadEndStack, exp⟩ :=
    ⟨c5DeadEndClause, c5DeadEnd_clause_mem, c5DeadEnd_clause_falsified,
      c5DeadEnd_no_eligible_jump⟩
  exact ⟨cycleGraph_isCircleChordGraph (by lia),
    SimpleGraph.connected_cycleGraph_add_one,
    hcol.cliqueFree (by lia),
    hcol,
    cycle5_only_important_subgraph,
    cycleCNF_satisfiable (by lia),
    ⟨c5DeadEndStack, exp⟩,
    hreach,
    hunsat,
    ungerGlobalReportsUnsat_of_reportsUnsat hreach hunsat⟩

/-- Formalization note witness (`main.tex:798, 863`): at the Table 5 dead-end state
`c5DeadEndStack`, the clause `(v₃,v₅) ∨ h(v₂,v₅) ∨ h(v₂,v₃) ∨ h(v₁,v₄)` printed in Table 5
row (10) is not falsified (since `h(v₁, v₄)` is assigned `true`), whereas `c5DeadEndClause`
from `main.tex:798` (`j = 5`) with `h(v₂, v₄)` is falsified with no eligible jump variable. -/
theorem table5_clause10_typo_satisfied :
    partialAssign c5DeadEndStack (CycleVar.hVar 0 3) = some true ∧
    ¬ ClauseFalsified c5DeadEndStack
        [(CycleVar.pair s(2, 4), true), (CycleVar.hVar 1 4, true),
         (CycleVar.hVar 1 2, true), (CycleVar.hVar 0 3, true)] ∧
    ClauseFalsified c5DeadEndStack c5DeadEndClause := by
  decide

end C5BacktrackingCounterexample

end Papers.arxiv_2309_02258
