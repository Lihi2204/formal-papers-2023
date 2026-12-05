module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad T. Anaqreh, Boglárka G. -Tóth, Tamás
   Vinkó, "Exact Methods for the Longest Induced Cycle Problem", arXiv:2311.15899,
   https://arxiv.org/abs/2311.15899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15899.CycleEliminationModel
public import Papers.arxiv_2311_15899.Defs
public import Papers.arxiv_2311_15899.SubtourModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2311_15899.CycleStructure

/-!
# Cut-Generation Algorithms 1 and 2 (`arXiv:2311.15899`, Section 3.2)

This module formalizes the two lazy-cut branch-and-cut strategies of Section 3.2 of
Ahmad T. Anaqreh, Boglárka G. -Tóth, and Tamás Vinkó,
*"Exact Methods for the Longest Induced Cycle Problem"* (`arXiv:2311.15899`):
Algorithm 1 (`Cut_Generation1`, "Soft approach", `main.tex:330–366`) and
Algorithm 2 (`Cut_Generation2`, "Tough approach", `main.tex:368–400`).

## Formalization Notes on Algorithm 1 (`Cut_Generation1`, `main.tex:335–366`)

In `Cut_Generation1`, whenever an integer solution `S` of the relaxed `cec` or repaired `ILP_cut`
model is encountered and DFS extracts a cycle `C`, a cut is added only if `|C| ≤ best`; otherwise
`best` is updated to `|C|` and **no cut is added**. On the `10`-vertex simple graph
`softCounterexampleGraph` (an induced `C₃`, a vertex-disjoint induced `C₄`, and an induced `C₅`
meeting both `C₃` and `C₄` at one vertex each), `longestInducedCycleLen = 5`, yet the unique
optimal relaxed integer solution is `S* = C₃ ∪ C₄` of objective `7`. Whether DFS checks a single
component of `S*` (`alg1_soft_fails_single_component`) or all components `[C₃, C₄]` in order
(`alg1_soft_fails_all_components`), zero cuts are added, so the solver accepts `S*` as optimal
and terminates with `best ≤ 4 < 5`. Requiring a cut whenever `S` is disconnected repairs the soft
approach (`cutGen1Repaired_terminates_exact`).

## Main definitions

- `Papers.arxiv_2311_15899.softCounterexampleGraph`: `10`-vertex counterexample for Algorithm 1.
- `Papers.arxiv_2311_15899.alg1CallbackDecision`, `alg1RunComponents`: Algorithm 1 callback.
- `Papers.arxiv_2311_15899.CutModel`, `CutGen2State`, `CutGen2Feasible`, `CutGen2Inv`,
  `CutGen2Step`: state-transition semantics of Algorithm 2 for both `cec` (`$cec$:c4`) and
  repaired `ILP_cut` (`ilp:c4`).

## Main results

- `Papers.arxiv_2311_15899.softCounterexample_longestInducedCycleLen` and
  `Papers.arxiv_2311_15899.alg1_soft_fails_single_component`,
  `Papers.arxiv_2311_15899.alg1_soft_fails_all_components`: refutation of Algorithm 1 exactness.
- `Papers.arxiv_2311_15899.cutGen2Step_preserves_inv`,
  `Papers.arxiv_2311_15899.cutGen2Step_strict_progress`,
  `Papers.arxiv_2311_15899.cutGen2_terminal_exact`,
  `Papers.arxiv_2311_15899.cutGen2_exact_from_zero`,
  `Papers.arxiv_2311_15899.cutGen2_exact_from_lisc`: complete soundness, termination, and
  exactness of Algorithm 2 (for both `cec2` and `ILP_cut2`, including `LISC` warm-start from
  `main.tex:498`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2311_15899

/-! ### 1. Algorithm 1 (`Cut_Generation1`, Soft Approach) and `10`-Vertex Counterexample -/

section SoftApproach

/-- Edge predicate for the `10`-vertex counterexample graph `softCounterexampleGraph`:
induced `C₃ = {0, 1, 2}`, vertex-disjoint induced `C₄ = {3, 4, 5, 6}`, and induced
`C₅ = {0, 7, 3, 8, 9}` sharing `0` with `C₃` and `3` with `C₄`. -/
@[expose] def softAdjBool (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 0 && b == 2) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 6) || (a == 3 && b == 6) ||
  (a == 0 && b == 7) || (a == 3 && b == 7) || (a == 3 && b == 8) || (a == 8 && b == 9) ||
  (a == 0 && b == 9)

/-- The `10`-vertex simple graph refuting exactness of Algorithm 1 (`Cut_Generation1`). -/
@[expose] def softCounterexampleGraph : SimpleGraph (Fin 10) where
  Adj u v := softAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelSoftCounterexampleGraph : DecidableRel softCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (softAdjBool u v = true))

/-- The triangle `C₃ = {0, 1, 2}` in `softCounterexampleGraph`. -/
def softC3 : Finset (Fin 10) := {0, 1, 2}

/-- The square `C₄ = {3, 4, 5, 6}` in `softCounterexampleGraph`. -/
def softC4 : Finset (Fin 10) := {3, 4, 5, 6}

/-- The pentagon `C₅ = {0, 7, 3, 8, 9}` in `softCounterexampleGraph`. -/
def softC5 : Finset (Fin 10) := {0, 7, 3, 8, 9}

/-- The disjoint union `S* = C₃ ∪ C₄ = {0, 1, 2, 3, 4, 5, 6}` of cardinality `7`. -/
def softUnion : Finset (Fin 10) := {0, 1, 2, 3, 4, 5, 6}

/-- Exact `2`-regular induced-subgraph classification of `softCounterexampleGraph`:
the only `2`-regular induced vertex sets are `∅`, `softC3`, `softC4`, `softC5`, and `softUnion`.
-/
theorem softCounterexample_isInducedCycleUnion_iff {S : Finset (Fin 10)} :
    IsInducedCycleUnion softCounterexampleGraph S ↔
      S = ∅ ∨ S = softC3 ∨ S = softC4 ∨ S = softC5 ∨ S = softUnion := by
  rw [isInducedCycleUnion_iff]
  have hdeg_eq : ∀ (T : Finset (Fin 10)) (v : ↥(T : Set (Fin 10))),
      (softCounterexampleGraph.induce (T : Set (Fin 10))).degree v =
        (T.filter fun w ↦ softCounterexampleGraph.Adj v.1 w).card := by
    intro T v
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp w.2,
        (mem_neighborFinset (softCounterexampleGraph.induce (T : Set (Fin 10))) v w).mp hw⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro w hw
      obtain ⟨hwT, hadj⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨w, Finset.mem_coe.mpr hwT⟩,
        (mem_neighborFinset (softCounterexampleGraph.induce (T : Set (Fin 10))) v _).mpr hadj, rfl⟩
  constructor
  · intro hreg
    have hdeg : ∀ v ∈ S, (S.filter fun w ↦ softCounterexampleGraph.Adj v w).card = 2 :=
      fun v hv ↦ (hdeg_eq S ⟨v, Finset.mem_coe.mpr hv⟩).symm.trans
        (hreg ⟨v, Finset.mem_coe.mpr hv⟩)
    -- Helper: if vertex `v ∈ S` has only two neighbors `{a, b}` in the whole graph,
    -- then `a, b ∈ S`.
    have hforced : ∀ (v a b : Fin 10),
        (∀ w : Fin 10, softCounterexampleGraph.Adj v w → w = a ∨ w = b) →
        a ≠ b → v ∈ S → a ∈ S ∧ b ∈ S := by
      intro v a b hnbr hab hv
      have hsub : (S.filter fun w ↦ softCounterexampleGraph.Adj v w) ⊆ {a, b} := by
        intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        rcases hnbr w hadj with rfl | rfl <;> simp
      have heq : (S.filter fun w ↦ softCounterexampleGraph.Adj v w) = {a, b} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hdeg v hv, Finset.card_pair hab])
      have ha : a ∈ S.filter fun w ↦ softCounterexampleGraph.Adj v w := by rw [heq]; simp
      have hb : b ∈ S.filter fun w ↦ softCounterexampleGraph.Adj v w := by rw [heq]; simp
      exact ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩
    -- Neighbor lists of all vertices in `softCounterexampleGraph`.
    have hn0 : ∀ w : Fin 10,
        softCounterexampleGraph.Adj 0 w → w = 1 ∨ w = 2 ∨ w = 7 ∨ w = 9 := by decide
    have hn1 : ∀ w : Fin 10, softCounterexampleGraph.Adj 1 w → w = 0 ∨ w = 2 := by decide
    have hn2 : ∀ w : Fin 10, softCounterexampleGraph.Adj 2 w → w = 0 ∨ w = 1 := by decide
    have hn3 : ∀ w : Fin 10,
        softCounterexampleGraph.Adj 3 w → w = 4 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by decide
    have hn4 : ∀ w : Fin 10, softCounterexampleGraph.Adj 4 w → w = 3 ∨ w = 5 := by decide
    have hn5 : ∀ w : Fin 10, softCounterexampleGraph.Adj 5 w → w = 4 ∨ w = 6 := by decide
    have hn6 : ∀ w : Fin 10, softCounterexampleGraph.Adj 6 w → w = 3 ∨ w = 5 := by decide
    have hn7 : ∀ w : Fin 10, softCounterexampleGraph.Adj 7 w → w = 0 ∨ w = 3 := by decide
    have hn8 : ∀ w : Fin 10, softCounterexampleGraph.Adj 8 w → w = 3 ∨ w = 9 := by decide
    have hn9 : ∀ w : Fin 10, softCounterexampleGraph.Adj 9 w → w = 0 ∨ w = 8 := by decide
    -- Helper: if vertex `v ∈ S` already has two distinct neighbors `a, b ∈ S`, no third neighbor
    -- `c` of `v` can lie in `S`.
    have hexclude : ∀ (v a b c : Fin 10),
        softCounterexampleGraph.Adj v a → softCounterexampleGraph.Adj v b →
        softCounterexampleGraph.Adj v c → a ≠ b → c ≠ a → c ≠ b →
        v ∈ S → a ∈ S → b ∈ S → c ∉ S := by
      intro v a b c hva hvb hvc hab hca hcb hv ha hb hc
      have hsub : ({a, b, c} : Finset (Fin 10)) ⊆
          S.filter fun w ↦ softCounterexampleGraph.Adj v w := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      have h3 : ({a, b, c} : Finset (Fin 10)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact hcb.symm
        · simp [hab, hca.symm]
      have hle := Finset.card_le_card hsub
      rw [h3, hdeg v hv] at hle
      omega
    -- Deduce propagation of `C3`, `C4`, `C5`.
    have h1_iff : (1 : Fin 10) ∈ S ↔ (2 : Fin 10) ∈ S :=
      ⟨fun h1 ↦ (hforced 1 0 2 hn1 (by decide) h1).2,
       fun h2 ↦ (hforced 2 0 1 hn2 (by decide) h2).2⟩
    have h4_imp : (4 : Fin 10) ∈ S → (3 : Fin 10) ∈ S ∧ (5 : Fin 10) ∈ S ∧ (6 : Fin 10) ∈ S := by
      intro h4
      obtain ⟨h3, h5⟩ := hforced 4 3 5 hn4 (by decide) h4
      obtain ⟨_, h6⟩ := hforced 5 4 6 hn5 (by decide) h5
      exact ⟨h3, h5, h6⟩
    have h5_imp : (5 : Fin 10) ∈ S → (4 : Fin 10) ∈ S :=
      fun h5 ↦ (hforced 5 4 6 hn5 (by decide) h5).1
    have h6_imp : (6 : Fin 10) ∈ S → (4 : Fin 10) ∈ S := fun h6 ↦
      h5_imp (hforced 6 3 5 hn6 (by decide) h6).2
    have h8_imp : (8 : Fin 10) ∈ S → (0 : Fin 10) ∈ S ∧ (3 : Fin 10) ∈ S ∧ (9 : Fin 10) ∈ S := by
      intro h8
      obtain ⟨h3, h9⟩ := hforced 8 3 9 hn8 (by decide) h8
      obtain ⟨h0, _⟩ := hforced 9 0 8 hn9 (by decide) h9
      exact ⟨h0, h3, h9⟩
    have h9_imp : (9 : Fin 10) ∈ S → (8 : Fin 10) ∈ S :=
      fun h9 ↦ (hforced 9 0 8 hn9 (by decide) h9).2
    -- Case split on `(7 : Fin 10) ∈ S ∨ (8 : Fin 10) ∈ S ∨ (9 : Fin 10) ∈ S`.
    by_cases h5part : (7 : Fin 10) ∈ S ∨ (8 : Fin 10) ∈ S ∨ (9 : Fin 10) ∈ S
    · -- Must be `softC5`.
      have h789 : (0 : Fin 10) ∈ S ∧ (3 : Fin 10) ∈ S ∧ (7 : Fin 10) ∈ S ∧
          (8 : Fin 10) ∈ S ∧ (9 : Fin 10) ∈ S := by
        rcases h5part with h7 | h8 | h9
        · obtain ⟨h0, h3⟩ := hforced 7 0 3 hn7 (by decide) h7
          -- Vertex 0 cannot have both 1 and 2 since 7 is already in S!
          have hnot1 : (1 : Fin 10) ∉ S := fun h1 ↦ by
            have h2 := h1_iff.mp h1
            exact hexclude 0 1 2 7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) h0 h1 h2 h7
          have hnot2 : (2 : Fin 10) ∉ S := fun h2 ↦ hnot1 (h1_iff.mpr h2)
          -- Remaining neighbors of 0 are `{7, 9}`, so `9 ∈ S`, hence `8 ∈ S`.
          have h0nbr : ∀ w : Fin 10, w ∈ S → softCounterexampleGraph.Adj 0 w → w = 7 ∨ w = 9 := by
            intro w hw hadj
            rcases hn0 w hadj with rfl | rfl | rfl | rfl
            · exact (hnot1 hw).elim
            · exact (hnot2 hw).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hsub0 : (S.filter fun w ↦ softCounterexampleGraph.Adj 0 w) ⊆ {7, 9} := by
            intro w hw
            obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
            rcases h0nbr w hwS hadj with rfl | rfl <;> simp
          have heq0 := Finset.eq_of_subset_of_card_le hsub0
            (by rw [hdeg 0 h0, Finset.card_pair (by decide)])
          have h9 : (9 : Fin 10) ∈ S := (Finset.mem_filter.mp (by rw [heq0]; simp)).1
          exact ⟨h0, h3, h7, h9_imp h9, h9⟩
        · obtain ⟨h0, h3, h9⟩ := h8_imp h8
          have hnot1 : (1 : Fin 10) ∉ S := fun h1 ↦ by
            have h2 := h1_iff.mp h1
            exact hexclude 0 1 2 9 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) h0 h1 h2 h9
          have hnot2 : (2 : Fin 10) ∉ S := fun h2 ↦ hnot1 (h1_iff.mpr h2)
          have h0nbr : ∀ w : Fin 10, w ∈ S → softCounterexampleGraph.Adj 0 w → w = 7 ∨ w = 9 := by
            intro w hw hadj
            rcases hn0 w hadj with rfl | rfl | rfl | rfl
            · exact (hnot1 hw).elim
            · exact (hnot2 hw).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hsub0 : (S.filter fun w ↦ softCounterexampleGraph.Adj 0 w) ⊆ {7, 9} := by
            intro w hw
            obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
            rcases h0nbr w hwS hadj with rfl | rfl <;> simp
          have heq0 := Finset.eq_of_subset_of_card_le hsub0
            (by rw [hdeg 0 h0, Finset.card_pair (by decide)])
          have h7 : (7 : Fin 10) ∈ S := (Finset.mem_filter.mp (by rw [heq0]; simp)).1
          exact ⟨h0, h3, h7, h8, h9⟩
        · have h8 := h9_imp h9
          obtain ⟨h0, h3, _⟩ := h8_imp h8
          have hnot1 : (1 : Fin 10) ∉ S := fun h1 ↦ by
            have h2 := h1_iff.mp h1
            exact hexclude 0 1 2 9 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) h0 h1 h2 h9
          have hnot2 : (2 : Fin 10) ∉ S := fun h2 ↦ hnot1 (h1_iff.mpr h2)
          have h0nbr : ∀ w : Fin 10, w ∈ S → softCounterexampleGraph.Adj 0 w → w = 7 ∨ w = 9 := by
            intro w hw hadj
            rcases hn0 w hadj with rfl | rfl | rfl | rfl
            · exact (hnot1 hw).elim
            · exact (hnot2 hw).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hsub0 : (S.filter fun w ↦ softCounterexampleGraph.Adj 0 w) ⊆ {7, 9} := by
            intro w hw
            obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
            rcases h0nbr w hwS hadj with rfl | rfl <;> simp
          have heq0 := Finset.eq_of_subset_of_card_le hsub0
            (by rw [hdeg 0 h0, Finset.card_pair (by decide)])
          have h7 : (7 : Fin 10) ∈ S := (Finset.mem_filter.mp (by rw [heq0]; simp)).1
          exact ⟨h0, h3, h7, h8, h9⟩
      obtain ⟨h0, h3, h7, h8, h9⟩ := h789
      have hnot1 : (1 : Fin 10) ∉ S :=
        hexclude 0 7 9 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h7 h9
      have hnot2 : (2 : Fin 10) ∉ S := fun h2 ↦ hnot1 (h1_iff.mpr h2)
      have hnot4 : (4 : Fin 10) ∉ S :=
        hexclude 3 7 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h3 h7 h8
      have hnot5 : (5 : Fin 10) ∉ S := fun h5 ↦ hnot4 (h5_imp h5)
      have hnot6 : (6 : Fin 10) ∉ S := fun h6 ↦ hnot4 (h6_imp h6)
      right; right; right; left
      ext x
      fin_cases x <;> simp [softC5, h0, h3, h7, h8, h9, hnot1, hnot2, hnot4, hnot5, hnot6]
    · push Not at h5part
      obtain ⟨hnot7, hnot8, hnot9⟩ := h5part
      have h0_imp : (0 : Fin 10) ∈ S → (1 : Fin 10) ∈ S ∧ (2 : Fin 10) ∈ S := by
        intro h0
        have hsub : (S.filter fun w ↦ softCounterexampleGraph.Adj 0 w) ⊆ {1, 2} := by
          intro w hw
          obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
          rcases hn0 w hadj with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact (hnot7 hwS).elim
          · exact (hnot9 hwS).elim
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [hdeg 0 h0, Finset.card_pair (by decide)])
        exact ⟨(Finset.mem_filter.mp (by rw [heq]; simp)).1,
          (Finset.mem_filter.mp (by rw [heq]; simp)).1⟩
      have h3_imp : (3 : Fin 10) ∈ S → (4 : Fin 10) ∈ S ∧ (6 : Fin 10) ∈ S := by
        intro h3
        have hsub : (S.filter fun w ↦ softCounterexampleGraph.Adj 3 w) ⊆ {4, 6} := by
          intro w hw
          obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
          rcases hn3 w hadj with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact (hnot7 hwS).elim
          · exact (hnot8 hwS).elim
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [hdeg 3 h3, Finset.card_pair (by decide)])
        exact ⟨(Finset.mem_filter.mp (by rw [heq]; simp)).1,
          (Finset.mem_filter.mp (by rw [heq]; simp)).1⟩
      by_cases h1 : (1 : Fin 10) ∈ S
      · obtain ⟨h0, h2⟩ := hforced 1 0 2 hn1 (by decide) h1
        by_cases h4 : (4 : Fin 10) ∈ S
        · obtain ⟨h3, h5, h6⟩ := h4_imp h4
          right; right; right; right
          ext x
          fin_cases x <;> simp [softUnion, h0, h1, h2, h3, h4, h5, h6, hnot7, hnot8, hnot9]
        · have hnot3 : (3 : Fin 10) ∉ S := fun h3 ↦ h4 (h3_imp h3).1
          have hnot5 : (5 : Fin 10) ∉ S := fun h5 ↦ h4 (h5_imp h5)
          have hnot6 : (6 : Fin 10) ∉ S := fun h6 ↦ h4 (h6_imp h6)
          right; left
          ext x
          fin_cases x <;> simp [softC3, h0, h1, h2, hnot3, h4, hnot5, hnot6, hnot7, hnot8, hnot9]
      · have hnot0 : (0 : Fin 10) ∉ S := fun h0 ↦ h1 (h0_imp h0).1
        have hnot2 : (2 : Fin 10) ∉ S := fun h2 ↦ h1 (h1_iff.mpr h2)
        by_cases h4 : (4 : Fin 10) ∈ S
        · obtain ⟨h3, h5, h6⟩ := h4_imp h4
          right; right; left
          ext x
          fin_cases x <;> simp [softC4, hnot0, h1, hnot2, h3, h4, h5, h6, hnot7, hnot8, hnot9]
        · have hnot3 : (3 : Fin 10) ∉ S := fun h3 ↦ h4 (h3_imp h3).1
          have hnot5 : (5 : Fin 10) ∉ S := fun h5 ↦ h4 (h5_imp h5)
          have hnot6 : (6 : Fin 10) ∉ S := fun h6 ↦ h4 (h6_imp h6)
          left
          ext x
          fin_cases x <;> simp [hnot0, h1, hnot2, hnot3, h4, hnot5, hnot6, hnot7, hnot8, hnot9]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · intro v; exact (Finset.notMem_empty v.1 v.2).elim
    · intro v
      rw [hdeg_eq]
      have h : ∀ u ∈ softC3, (softC3.filter fun w ↦ softCounterexampleGraph.Adj u w).card = 2 := by
        decide
      exact h v.1 (Finset.mem_coe.mp v.2)
    · intro v
      rw [hdeg_eq]
      have h : ∀ u ∈ softC4, (softC4.filter fun w ↦ softCounterexampleGraph.Adj u w).card = 2 := by
        decide
      exact h v.1 (Finset.mem_coe.mp v.2)
    · intro v
      rw [hdeg_eq]
      have h : ∀ u ∈ softC5, (softC5.filter fun w ↦ softCounterexampleGraph.Adj u w).card = 2 := by
        decide
      exact h v.1 (Finset.mem_coe.mp v.2)
    · intro v
      rw [hdeg_eq]
      have h : ∀ u ∈ softUnion,
          (softUnion.filter fun w ↦ softCounterexampleGraph.Adj u w).card = 2 := by decide
      exact h v.1 (Finset.mem_coe.mp v.2)

private lemma softC3_induced : IsInducedCycleVerts softCounterexampleGraph softC3 := by
  rw [isInducedCycleVerts_iff_connected_twoRegular]
  refine ⟨?_, isInducedCycleUnion_iff.mp
    (softCounterexample_isInducedCycleUnion_iff.mpr (Or.inr (Or.inl rfl)))⟩
  have h01 : (softCounterexampleGraph.induce (softC3 : Set (Fin 10))).Adj
      ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  have h12 : (softCounterexampleGraph.induce (softC3 : Set (Fin 10))).Adj
      ⟨1, by decide⟩ ⟨2, by decide⟩ := by decide
  have hr : ∀ a : ↥(softC3 : Set (Fin 10)),
      (softCounterexampleGraph.induce (softC3 : Set (Fin 10))).Reachable ⟨0, by decide⟩ a := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ softC3 := Finset.mem_coe.mp hx
    fin_cases x
    · exact Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    all_goals simp [softC3] at hx'
  exact { preconnected := fun a b ↦ (hr a).symm.trans (hr b), nonempty := ⟨⟨0, by decide⟩⟩ }

private lemma softC4_induced : IsInducedCycleVerts softCounterexampleGraph softC4 := by
  rw [isInducedCycleVerts_iff_connected_twoRegular]
  refine ⟨?_, isInducedCycleUnion_iff.mp
    (softCounterexample_isInducedCycleUnion_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))⟩
  have h34 : (softCounterexampleGraph.induce (softC4 : Set (Fin 10))).Adj
      ⟨3, by decide⟩ ⟨4, by decide⟩ := by decide
  have h45 : (softCounterexampleGraph.induce (softC4 : Set (Fin 10))).Adj
      ⟨4, by decide⟩ ⟨5, by decide⟩ := by decide
  have h56 : (softCounterexampleGraph.induce (softC4 : Set (Fin 10))).Adj
      ⟨5, by decide⟩ ⟨6, by decide⟩ := by decide
  have hr : ∀ a : ↥(softC4 : Set (Fin 10)),
      (softCounterexampleGraph.induce (softC4 : Set (Fin 10))).Reachable ⟨3, by decide⟩ a := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ softC4 := Finset.mem_coe.mp hx
    fin_cases x
    · simp [softC4] at hx'
    · simp [softC4] at hx'
    · simp [softC4] at hx'
    · exact Reachable.refl _
    · exact h34.reachable
    · exact h34.reachable.trans h45.reachable
    · exact (h34.reachable.trans h45.reachable).trans h56.reachable
    all_goals simp [softC4] at hx'
  exact { preconnected := fun a b ↦ (hr a).symm.trans (hr b), nonempty := ⟨⟨3, by decide⟩⟩ }

private lemma softC5_induced : IsInducedCycleVerts softCounterexampleGraph softC5 := by
  rw [isInducedCycleVerts_iff_connected_twoRegular]
  refine ⟨?_, isInducedCycleUnion_iff.mp
    (softCounterexample_isInducedCycleUnion_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  have h07 : (softCounterexampleGraph.induce (softC5 : Set (Fin 10))).Adj
      ⟨0, by decide⟩ ⟨7, by decide⟩ := by decide
  have h73 : (softCounterexampleGraph.induce (softC5 : Set (Fin 10))).Adj
      ⟨7, by decide⟩ ⟨3, by decide⟩ := by decide
  have h38 : (softCounterexampleGraph.induce (softC5 : Set (Fin 10))).Adj
      ⟨3, by decide⟩ ⟨8, by decide⟩ := by decide
  have h89 : (softCounterexampleGraph.induce (softC5 : Set (Fin 10))).Adj
      ⟨8, by decide⟩ ⟨9, by decide⟩ := by decide
  have hr : ∀ a : ↥(softC5 : Set (Fin 10)),
      (softCounterexampleGraph.induce (softC5 : Set (Fin 10))).Reachable ⟨0, by decide⟩ a := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ softC5 := Finset.mem_coe.mp hx
    fin_cases x
    · exact Reachable.refl _
    · simp [softC5] at hx'
    · simp [softC5] at hx'
    · exact h07.reachable.trans h73.reachable
    · simp [softC5] at hx'
    · simp [softC5] at hx'
    · simp [softC5] at hx'
    · exact h07.reachable
    · exact (h07.reachable.trans h73.reachable).trans h38.reachable
    · exact ((h07.reachable.trans h73.reachable).trans h38.reachable).trans h89.reachable
  exact { preconnected := fun a b ↦ (hr a).symm.trans (hr b), nonempty := ⟨⟨0, by decide⟩⟩ }

private lemma not_softUnion_induced : ¬ IsInducedCycleVerts softCounterexampleGraph softUnion := by
  intro h
  have hconn := h.connected
  obtain ⟨p⟩ := hconn.preconnected ⟨0, by decide⟩ ⟨3, by decide⟩
  have hno : ∀ a ∈ softC3, ∀ b ∈ softUnion \ softC3, ¬ softCounterexampleGraph.Adj a b := by decide
  have hwalk : ∀ {x y : ↥(softUnion : Set (Fin 10))}
      (q : (softCounterexampleGraph.induce (softUnion : Set (Fin 10))).Walk x y),
      x.1 ∈ softC3 → y.1 ∈ softC3 := by
    intro x y q hx
    induction q with
    | nil => exact hx
    | @cons u v w hadj q' ih =>
      apply ih
      by_contra hv
      exact hno u.1 hx v.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp v.2, hv⟩) hadj
  have h3in : (3 : Fin 10) ∈ softC3 := hwalk p (by decide)
  revert h3in
  decide

/-- The exact longest induced cycle length of `softCounterexampleGraph` is `5`. -/
theorem softCounterexample_longestInducedCycleLen :
    longestInducedCycleLen softCounterexampleGraph = 5 := by
  have hge5 : 5 ≤ longestInducedCycleLen softCounterexampleGraph := by
    have := card_le_longestInducedCycleLen softC5_induced
    have hc5 : softC5.card = 5 := by decide
    omega
  have hle5 : longestInducedCycleLen softCounterexampleGraph ≤ 5 := by
    refine longestInducedCycleLen_le fun S hcyc ↦ ?_
    have hunion := softCounterexample_isInducedCycleUnion_iff.mp hcyc.isInducedCycleUnion
    rcases hunion with rfl | rfl | rfl | rfl | rfl
    · simp
    · decide
    · decide
    · decide
    · exact (not_softUnion_induced hcyc).elim
  omega

/-- `softUnion = C₃ ∪ C₄` (objective `7`) is the unique maximum-cardinality feasible solution of
relaxed `cec` (and repaired relaxed `ILP_cut`) on `softCounterexampleGraph`. -/
theorem softCounterexample_unique_relaxed_opt :
    IsInducedCycleUnion softCounterexampleGraph softUnion ∧
    softUnion.card = 7 ∧
    ∀ S : Finset (Fin 10), IsInducedCycleUnion softCounterexampleGraph S → S ≠ softUnion →
      S.card ≤ 5 := by
  refine ⟨softCounterexample_isInducedCycleUnion_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
    by decide, fun S hS hne ↦ ?_⟩
  rcases softCounterexample_isInducedCycleUnion_iff.mp hS with rfl | rfl | rfl | rfl | rfl
  · simp
  · decide
  · decide
  · decide
  · exact (hne rfl).elim

/-- Literal callback decision of Algorithm 1 (`Cut_Generation1`, `main.tex:351–359`):
returns `(true, best)` (cut added) if `C.card ≤ best`, and `(false, C.card)` (no cut added,
incumbent updated) otherwise. -/
def alg1CallbackDecision {V : Type*} (best : ℕ) (C : Finset V) : Bool × ℕ :=
  if C.card ≤ best then (true, best) else (false, C.card)

/-- Running Algorithm 1's callback sequentially across a list of DFS subtours, recording whether
any cut was added and the final `longest_induced_cycle` value. -/
def alg1RunComponents {V : Type*} : ℕ → List (Finset V) → Bool × ℕ
  | best, [] => (false, best)
  | best, C :: rest =>
    let (cut1, best1) := alg1CallbackDecision best C
    let (cut2, best2) := alg1RunComponents best1 rest
    (cut1 || cut2, best2)

/-- Disproof of Algorithm 1 (`Cut_Generation1`, `main.tex:335–366`) under single-subtour DFS:
on the unique optimal relaxed integer solution `softUnion = C₃ ∪ C₄` (obj `7`) starting from
`best = 0`, whichever component `C ∈ [softC3, softC4]` DFS returns, Algorithm 1 adds zero cuts
and sets `best ≤ 4 < 5 = longestInducedCycleLen softCounterexampleGraph`. -/
theorem alg1_soft_fails_single_component :
    (alg1CallbackDecision 0 softC3).1 = false ∧
    (alg1CallbackDecision 0 softC3).2 < longestInducedCycleLen softCounterexampleGraph ∧
    (alg1CallbackDecision 0 softC4).1 = false ∧
    (alg1CallbackDecision 0 softC4).2 < longestInducedCycleLen softCounterexampleGraph := by
  rw [softCounterexample_longestInducedCycleLen]
  decide

/-- Disproof of Algorithm 1 (`Cut_Generation1`, `main.tex:335–366`) even under all-components DFS:
processing both components `[softC3, softC4]` of `softUnion` in order from `best = 0` adds zero
cuts (`fst = false`) and returns `4 < 5 = longestInducedCycleLen softCounterexampleGraph`. -/
theorem alg1_soft_fails_all_components :
    (alg1RunComponents 0 [softC3, softC4]).1 = false ∧
    (alg1RunComponents 0 [softC3, softC4]).2 < longestInducedCycleLen softCounterexampleGraph := by
  rw [softCounterexample_longestInducedCycleLen]
  decide

end SoftApproach

/-! ### 2. Algorithm 2 (`Cut_Generation2`, Tough Approach) Soundness, Termination & Exactness -/

section ToughApproach

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Which base ILP cut family is used in Algorithm 2 (`main.tex:388`):
`cec` (`$cec$:c4`) or repaired `ILP_cut` (`ilp:c4`). -/
inductive CutModel : Type where
  | cec
  | ilpCut
  deriving DecidableEq

/-- State of Algorithm 2 (`Cut_Generation2`, `main.tex:372–400`): accumulated subtour cuts `cuts`
and incumbent lower bound `best` (`longest_induced_cycle`). -/
@[ext]
structure CutGen2State (V : Type*) where
  /-- Set of subtour cycles for which cut (`ilp:c4` or `$cec$:c4`) has been added. -/
  cuts : Finset (Finset V)
  /-- Largest induced cycle length recorded so far (`longest_induced_cycle`). -/
  best : ℕ

/-- Whether a relaxed integer solution `S` (representing `(edgeIndicator G S, vertIndicator S)` in
`cec` or `dartIndicator G S` in repaired `ILP_cut`) is feasible for the cut-augmented ILP of
Algorithm 2 (`main.tex:388, 394`), including `ObjVal ≥ best + 1`. -/
def CutGen2Feasible (G : SimpleGraph V) [DecidableRel G.Adj] (m : CutModel)
    (st : CutGen2State V) (S : Finset V) : Prop :=
  IsInducedCycleUnion G S ∧
  st.best + 1 ≤ S.card ∧
  ∀ C ∈ st.cuts, match m with
    | .cec => CECCut (vertIndicator S) C
    | .ilpCut => ILPCutCut G (dartIndicator G S) C

/-- Invariant maintained by Algorithm 2 (`Cut_Generation2`):
1. Every cut `C ∈ st.cuts` is an induced cycle of `G` with `C.card ≤ st.best`;
2. `st.best ≤ longestInducedCycleLen G`;
3. If `0 < st.best`, then `st.best` is attained by some induced cycle of `G`. -/
structure CutGen2Inv (G : SimpleGraph V) (st : CutGen2State V) : Prop where
  /-- Every added cut is an induced cycle of length at most `st.best`. -/
  cuts_valid : ∀ C ∈ st.cuts, IsInducedCycleVerts G C ∧ C.card ≤ st.best
  /-- `st.best` never exceeds the true optimum. -/
  best_le : st.best ≤ longestInducedCycleLen G
  /-- Whenever `st.best > 0`, it is realized by an induced cycle of `G`. -/
  best_attained : 0 < st.best → ∃ C : Finset V, IsInducedCycleVerts G C ∧ C.card = st.best

/-- One iteration of Algorithm 2 (`Cut_Generation2`, `main.tex:385–395`):
given an admissible integer solution `S`, DFS extracts an isolated induced cycle component
`C ⊆ S`, adds the cut for `C`, and updates `best := max st.best C.card`. -/
def CutGen2Step (G : SimpleGraph V) [DecidableRel G.Adj] (m : CutModel)
    (st st' : CutGen2State V) : Prop :=
  ∃ S C : Finset V,
    CutGen2Feasible G m st S ∧
    C ⊆ S ∧ IsInducedCycleVerts G C ∧ (∀ u ∈ C, ∀ v ∈ S \ C, ¬ G.Adj u v) ∧
    st' = ⟨insert C st.cuts, max st.best C.card⟩

/-- Reflexive-transitive closure of `CutGen2Step`. -/
inductive CutGen2Reach (G : SimpleGraph V) [DecidableRel G.Adj] (m : CutModel) :
    CutGen2State V → CutGen2State V → Prop where
  | refl (st : CutGen2State V) : CutGen2Reach G m st st
  | step {st₁ st₂ st₃ : CutGen2State V} :
      CutGen2Step G m st₁ st₂ → CutGen2Reach G m st₂ st₃ → CutGen2Reach G m st₁ st₃

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The initial state `(∅, 0)` satisfies `CutGen2Inv` (`main.tex:382`). -/
theorem cutGen2Inv_init : CutGen2Inv G ⟨∅, 0⟩ where
  cuts_valid := fun _ h ↦ (Finset.notMem_empty _ h).elim
  best_le := Nat.zero_le _
  best_attained := fun h ↦ (Nat.lt_irrefl 0 h).elim

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The `LISC`-warm-started initial state `(∅, longestIsometricCycleLen G)` satisfies
`CutGen2Inv` (`main.tex:498`). -/
theorem cutGen2Inv_init_lisc : CutGen2Inv G ⟨∅, longestIsometricCycleLen G⟩ where
  cuts_valid := fun _ h ↦ (Finset.notMem_empty _ h).elim
  best_le := longestIsometricCycleLen_le_longestInducedCycleLen
  best_attained := fun hpos ↦ by
    have hiso := exists_hasIsometricCycle_of_pos (G := G) hpos
    have h3 : 3 ≤ longestIsometricCycleLen G := hiso.le_card.1
    exact (hasInducedCycle_iff_exists_isInducedCycleVerts h3).mp
      (hasInducedCycle_of_hasIsometricCycle hiso)

/-- Algorithm 2 preserves `CutGen2Inv` across every iteration. -/
theorem cutGen2Step_preserves_inv {m : CutModel} {st st' : CutGen2State V}
    (hinv : CutGen2Inv G st) (hstep : CutGen2Step G m st st') :
    CutGen2Inv G st' := by
  obtain ⟨S, C, _, _, hC_cyc, _, rfl⟩ := hstep
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hDold
    · exact ⟨hC_cyc, le_max_right _ _⟩
    · obtain ⟨hD_cyc, hD_le⟩ := hinv.cuts_valid D hDold
      exact ⟨hD_cyc, hD_le.trans (le_max_left _ _)⟩
  · exact max_le hinv.best_le (card_le_longestInducedCycleLen hC_cyc)
  · intro hpos
    by_cases hle : st.best ≤ C.card
    · rw [max_eq_right hle]
      exact ⟨C, hC_cyc, rfl⟩
    · rw [max_eq_left (by omega)]
      exact hinv.best_attained (by omega)

/-- Every Algorithm 2 step adds a strictly new cycle `C ∉ st.cuts`, strictly increasing
`st.cuts.card`. -/
theorem cutGen2Step_strict_progress {m : CutModel} {st st' : CutGen2State V}
    (hstep : CutGen2Step G m st st') :
    st.cuts.card < st'.cuts.card := by
  obtain ⟨S, C, ⟨hS_reg, _, hcuts⟩, hCS, hC_cyc, hiso, rfl⟩ := hstep
  have hnotMem : C ∉ st.cuts := by
    intro hmem
    have hcut := hcuts C hmem
    cases m with
    | cec => exact cec_c4_cuts_subset hCS hcut
    | ilpCut => exact ilpCut_c4_cuts_component hS_reg hCS hC_cyc hiso hcut
  simp [Finset.card_insert_of_notMem hnotMem]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Upper bound on the number of accumulated cuts in any reachable state. -/
theorem cutGen2Inv_cuts_card_le {st : CutGen2State V} (hinv : CutGen2Inv G st) :
    st.cuts.card ≤ (by classical exact (Finset.univ.filter (IsInducedCycleVerts G)).card) := by
  classical
  refine Finset.card_le_card fun C hC ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ C, (hinv.cuts_valid C hC).1⟩

/-- Every induced cycle of length strictly larger than `st.best` remains feasible for Algorithm 2's
cut-augmented ILP (for both `cec` and repaired `ILP_cut`). -/
theorem cutGen2Feasible_of_gt_best {m : CutModel} {st : CutGen2State V} (hinv : CutGen2Inv G st)
    {S : Finset V} (hS : IsInducedCycleVerts G S) (hgt : st.best < S.card) :
    CutGen2Feasible G m st S := by
  refine ⟨hS.isInducedCycleUnion, hgt, fun C hC ↦ ?_⟩
  obtain ⟨hC_cyc, hC_le⟩ := hinv.cuts_valid C hC
  have hne : C ≠ S := fun hEq ↦ by rw [hEq] at hC_le; omega
  cases m with
  | cec =>
    obtain ⟨u, c, hc, _, hsup⟩ := isInducedCycleVerts_iff_exists_chordless_cycle.mp hC_cyc
    rw [← hsup] at hne ⊢
    exact cec_c4_valid_for_other_induced_cycle hc hS hne
  | ilpCut =>
    exact ilpCut_c4_valid_for_other_induced_cycle hC_cyc hS hne

/-- Terminal exactness of Algorithm 2 (`main.tex:370`): when the cut-augmented ILP with
`ObjVal ≥ best + 1` becomes infeasible, `st.best` equals `longestInducedCycleLen G`. -/
theorem cutGen2_terminal_exact {m : CutModel} {st : CutGen2State V} (hinv : CutGen2Inv G st)
    (hterm : ∀ S : Finset V, ¬ CutGen2Feasible G m st S) :
    st.best = longestInducedCycleLen G := by
  refine le_antisymm hinv.best_le ?_
  by_contra hlt
  push Not at hlt
  have hpos : 0 < longestInducedCycleLen G := by omega
  obtain ⟨S, hS, hScard⟩ := exists_isInducedCycleVerts_of_pos (G := G) hpos
  exact hterm S (cutGen2Feasible_of_gt_best hinv hS (by omega))

/-- Termination and exactness of Algorithm 2 from any state satisfying `CutGen2Inv`:
there exists a finite execution ending in a terminal state with `best = longestInducedCycleLen G`.
-/
theorem cutGen2_terminates_exact {m : CutModel} (st : CutGen2State V) (hinv : CutGen2Inv G st) :
    ∃ stFin : CutGen2State V,
      CutGen2Reach G m st stFin ∧
      (∀ S : Finset V, ¬ CutGen2Feasible G m stFin S) ∧
      stFin.best = longestInducedCycleLen G := by
  classical
  let bound := (Finset.univ.filter (IsInducedCycleVerts G)).card
  suffices h : ∀ k : ℕ, ∀ s : CutGen2State V, CutGen2Inv G s → bound - s.cuts.card ≤ k →
      ∃ stFin : CutGen2State V,
        CutGen2Reach G m s stFin ∧
        (∀ S : Finset V, ¬ CutGen2Feasible G m stFin S) ∧
        stFin.best = longestInducedCycleLen G by
    exact h (bound - st.cuts.card) st hinv le_rfl
  intro k
  induction k with
  | zero =>
    intro s hs hrem
    by_cases hex : ∃ S : Finset V, CutGen2Feasible G m s S
    · exfalso
      obtain ⟨S, hS_feas⟩ := hex
      have hSne : S.Nonempty := Finset.card_pos.mp (by have := hS_feas.2.1; omega)
      obtain ⟨C, hCS, hC_cyc, hiso⟩ :=
        exists_inducedCycleComponent_of_isInducedCycleUnion hS_feas.1 hSne
      let s' : CutGen2State V := ⟨insert C s.cuts, max s.best C.card⟩
      have hstep : CutGen2Step G m s s' := ⟨S, C, hS_feas, hCS, hC_cyc, hiso, rfl⟩
      have hlt := cutGen2Step_strict_progress hstep
      have hle' : s'.cuts.card ≤ bound := by
        simpa [bound] using cutGen2Inv_cuts_card_le (cutGen2Step_preserves_inv hs hstep)
      omega
    · push Not at hex
      exact ⟨s, CutGen2Reach.refl s, hex, cutGen2_terminal_exact hs hex⟩
  | succ k ih =>
    intro s hs hrem
    by_cases hex : ∃ S : Finset V, CutGen2Feasible G m s S
    · obtain ⟨S, hS_feas⟩ := hex
      have hSne : S.Nonempty := Finset.card_pos.mp (by have := hS_feas.2.1; omega)
      obtain ⟨C, hCS, hC_cyc, hiso⟩ :=
        exists_inducedCycleComponent_of_isInducedCycleUnion hS_feas.1 hSne
      let s' : CutGen2State V := ⟨insert C s.cuts, max s.best C.card⟩
      have hstep : CutGen2Step G m s s' := ⟨S, C, hS_feas, hCS, hC_cyc, hiso, rfl⟩
      have hinv' := cutGen2Step_preserves_inv hs hstep
      have hlt := cutGen2Step_strict_progress hstep
      have hle' : s'.cuts.card ≤ bound := by
        simpa [bound] using cutGen2Inv_cuts_card_le hinv'
      obtain ⟨stFin, hreach, hterm, hopt⟩ := ih s' hinv' (by omega)
      exact ⟨stFin, CutGen2Reach.step hstep hreach, hterm, hopt⟩
    · push Not at hex
      exact ⟨s, CutGen2Reach.refl s, hex, cutGen2_terminal_exact hs hex⟩

/-- End-to-end exactness of Algorithm 2 (`Cut_Generation2`) initialized from `best = 0`
(`main.tex:382–399`), for both `cec2` and `ILP_cut2`. -/
theorem cutGen2_exact_from_zero (m : CutModel) :
    ∃ stFin : CutGen2State V,
      CutGen2Reach G m ⟨∅, 0⟩ stFin ∧
      (∀ S : Finset V, ¬ CutGen2Feasible G m stFin S) ∧
      stFin.best = longestInducedCycleLen G :=
  cutGen2_terminates_exact ⟨∅, 0⟩ cutGen2Inv_init

/-- End-to-end exactness of Algorithm 2 (`Cut_Generation2`) warm-started with
`best = longestIsometricCycleLen G` (`main.tex:498`), for both `cec2` and `ILP_cut2`. -/
theorem cutGen2_exact_from_lisc (m : CutModel) :
    ∃ stFin : CutGen2State V,
      CutGen2Reach G m ⟨∅, longestIsometricCycleLen G⟩ stFin ∧
      (∀ S : Finset V, ¬ CutGen2Feasible G m stFin S) ∧
      stFin.best = longestInducedCycleLen G :=
  cutGen2_terminates_exact ⟨∅, longestIsometricCycleLen G⟩ cutGen2Inv_init_lisc

/-- Concrete non-vacuity witness: Algorithm 2 on `softCounterexampleGraph` terminates with exact
value `5` (unlike Algorithm 1, which stopped at `≤ 4`). -/
theorem cutGen2_exact_on_softCounterexample (m : CutModel) :
    ∃ stFin : CutGen2State (Fin 10),
      CutGen2Reach softCounterexampleGraph m ⟨∅, 0⟩ stFin ∧
      (∀ S : Finset (Fin 10), ¬ CutGen2Feasible softCounterexampleGraph m stFin S) ∧
      stFin.best = 5 := by
  obtain ⟨stFin, hr, ht, hopt⟩ := cutGen2_exact_from_zero (G := softCounterexampleGraph) m
  exact ⟨stFin, hr, ht, hopt.trans softCounterexample_longestInducedCycleLen⟩

end ToughApproach

section RepairedSoftApproach

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sharp repair of Algorithm 1 (`Cut_Generation1`, `main.tex:335–366`):
if the relaxed integer solution `S` is itself a single induced cycle (`C = S`), raise
`best := S.card` without adding a cut; if `S` is disconnected (`C ≠ S`), add the cut for
component `C` and update `best := max st.best C.card`. -/
def CutGen1RepairedStep (G : SimpleGraph V) [DecidableRel G.Adj] (m : CutModel)
    (st st' : CutGen2State V) : Prop :=
  ∃ (S C : Finset V),
    CutGen2Feasible G m st S ∧
    C ⊆ S ∧ IsInducedCycleVerts G C ∧ (∀ u ∈ C, ∀ v ∈ S \ C, ¬ G.Adj u v) ∧
    ((C = S ∧ st' = ⟨st.cuts, S.card⟩) ∨
     (C ≠ S ∧ st' = ⟨insert C st.cuts, max st.best C.card⟩))

/-- Reflexive-transitive closure of `CutGen1RepairedStep`. -/
inductive CutGen1RepairedReach (G : SimpleGraph V) [DecidableRel G.Adj] (m : CutModel) :
    CutGen2State V → CutGen2State V → Prop where
  | refl (st : CutGen2State V) : CutGen1RepairedReach G m st st
  | step {st₁ st₂ st₃ : CutGen2State V} :
      CutGen1RepairedStep G m st₁ st₂ →
      CutGen1RepairedReach G m st₂ st₃ →
      CutGen1RepairedReach G m st₁ st₃

/-- Termination and exactness of repaired Algorithm 1 (`CutGen1RepairedStep`): requiring a cut
whenever the relaxed solution `S` is disconnected guarantees termination at
`best = longestInducedCycleLen G`. -/
theorem cutGen1Repaired_terminates_exact {G : SimpleGraph V} [DecidableRel G.Adj] {m : CutModel}
    (st : CutGen2State V) (hinv : CutGen2Inv G st) :
    ∃ stFin : CutGen2State V,
      CutGen1RepairedReach G m st stFin ∧
      (∀ S : Finset V, ¬ CutGen2Feasible G m stFin S) ∧
      stFin.best = longestInducedCycleLen G := by
  classical
  let bound := (Finset.univ.filter (IsInducedCycleVerts G)).card
  let maxLen := Fintype.card V
  suffices h : ∀ k : ℕ, ∀ s : CutGen2State V, CutGen2Inv G s →
      (bound - s.cuts.card) + (maxLen - s.best) ≤ k →
      ∃ stFin : CutGen2State V,
        CutGen1RepairedReach G m s stFin ∧
        (∀ S : Finset V, ¬ CutGen2Feasible G m stFin S) ∧
        stFin.best = longestInducedCycleLen G by
    exact h ((bound - st.cuts.card) + (maxLen - st.best)) st hinv le_rfl
  intro k
  induction k with
  | zero =>
    intro s hs hrem
    by_cases hex : ∃ S : Finset V, CutGen2Feasible G m s S
    · exfalso
      obtain ⟨S, hS_feas⟩ := hex
      have hSne : S.Nonempty := Finset.card_pos.mp (by have := hS_feas.2.1; omega)
      obtain ⟨C, hCS, hC_cyc, hiso⟩ :=
        exists_inducedCycleComponent_of_isInducedCycleUnion hS_feas.1 hSne
      by_cases hEq : C = S
      · have hleV : S.card ≤ maxLen := Finset.card_le_univ S
        have hgt : s.best < S.card := hS_feas.2.1
        omega
      · let s' : CutGen2State V := ⟨insert C s.cuts, max s.best C.card⟩
        have hstep2 : CutGen2Step G m s s' := ⟨S, C, hS_feas, hCS, hC_cyc, hiso, rfl⟩
        have hlt := cutGen2Step_strict_progress hstep2
        have hle' : s'.cuts.card ≤ bound := by
          simpa [bound] using cutGen2Inv_cuts_card_le (cutGen2Step_preserves_inv hs hstep2)
        omega
    · push Not at hex
      exact ⟨s, CutGen1RepairedReach.refl s, hex, cutGen2_terminal_exact hs hex⟩
  | succ k ih =>
    intro s hs hrem
    by_cases hex : ∃ S : Finset V, CutGen2Feasible G m s S
    · obtain ⟨S, hS_feas⟩ := hex
      have hSne : S.Nonempty := Finset.card_pos.mp (by have := hS_feas.2.1; omega)
      obtain ⟨C, hCS, hC_cyc, hiso⟩ :=
        exists_inducedCycleComponent_of_isInducedCycleUnion hS_feas.1 hSne
      by_cases hEq : C = S
      · let s' : CutGen2State V := ⟨s.cuts, S.card⟩
        have hstep : CutGen1RepairedStep G m s s' :=
          ⟨S, C, hS_feas, hCS, hC_cyc, hiso, Or.inl ⟨hEq, rfl⟩⟩
        have hS_cyc : IsInducedCycleVerts G S := hEq ▸ hC_cyc
        have hinv' : CutGen2Inv G s' := by
          refine ⟨fun D hD ↦ ?_, card_le_longestInducedCycleLen hS_cyc, fun _ ↦ ⟨S, hS_cyc, rfl⟩⟩
          obtain ⟨hD_cyc, hD_le⟩ := hs.cuts_valid D hD
          exact ⟨hD_cyc, le_trans hD_le (le_of_lt hS_feas.2.1)⟩
        have hleV : S.card ≤ maxLen := Finset.card_le_univ S
        have hgt : s.best < S.card := hS_feas.2.1
        obtain ⟨stFin, hreach, hterm, hopt⟩ := ih s' hinv' (by dsimp [s']; omega)
        exact ⟨stFin, CutGen1RepairedReach.step hstep hreach, hterm, hopt⟩
      · let s' : CutGen2State V := ⟨insert C s.cuts, max s.best C.card⟩
        have hstep : CutGen1RepairedStep G m s s' :=
          ⟨S, C, hS_feas, hCS, hC_cyc, hiso, Or.inr ⟨hEq, rfl⟩⟩
        have hstep2 : CutGen2Step G m s s' := ⟨S, C, hS_feas, hCS, hC_cyc, hiso, rfl⟩
        have hinv' := cutGen2Step_preserves_inv hs hstep2
        have hlt := cutGen2Step_strict_progress hstep2
        have hle' : s'.cuts.card ≤ bound := by
          simpa [bound] using cutGen2Inv_cuts_card_le hinv'
        have hbest_le : s.best ≤ s'.best := le_max_left _ _
        obtain ⟨stFin, hreach, hterm, hopt⟩ := ih s' hinv' (by omega)
        exact ⟨stFin, CutGen1RepairedReach.step hstep hreach, hterm, hopt⟩
    · push Not at hex
      exact ⟨s, CutGen1RepairedReach.refl s, hex, cutGen2_terminal_exact hs hex⟩

end RepairedSoftApproach

end Papers.arxiv_2311_15899
