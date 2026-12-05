module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joni Driessen, Joost de Kruijf, Joachim
   Arts, Geert-Jan van Houtum, "Optimal Design of Lines Replaceable Units", arXiv:2308.03388 (v1),
   https://arxiv.org/abs/2308.03388. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03388.AlgorithmsAndVariants
public import Papers.arxiv_2308_03388.CycleExample
public import Papers.arxiv_2308_03388.CycleIntegrality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified Counterexamples for Compiled Source Discrepancies

This module provides compiling counterexamples on genuine carriers for each discrepancy documented
in `README.md#formalization-notes` against `main4.tex`
(`arXiv:2308.03388v1`):

1. **`main4.tex:411` (`empty_failure_rate_inconsistent`)**: typing `λ : 2^V → ℝ_+` with
   `ℝ_+ = {x > 0}` alongside superadditivity on all disjoint pairs gives `2 λ(∅) ≤ λ(∅)` at
   `R = T = ∅`.
2. **`main4.tex:417` (`diamond_successorEdges_has_two_paths`)**: a 4-part connected graph
   `diamondGraph` and acyclic adjacent-edge precedence digraph `diamondPrec` whose successor set
   `H({0, 1})` forms a directed diamond rather than a directed tree.
3. **`main4.tex:1691, 1774` (`k13_triple_inter_nonempty`, `k13_removal_path_fails`,
   `k14Cycle_minimal`, `k14_triple_inter_nonempty`, `k14_removal_path_fails`)**: refutations of the
   triple-intersection claim `Q_{i-1} ∩ Q_i ∩ Q_{i+1} = ∅` and of the first and third inclusions
   of Lemma 5 at both `n = 3` (`K_{1,3}`) and minimal `n = 4`
   (`K_{1,4}`).
4. **`main4.tex:691, 699, 714, 727, 739, 1022` (`k13_optimal_has_lruCycle`,
   `k13_all_splits_increase_cost`, `k4_all_splits_increase_cost`,
   `k13_overwrite_split_infeasible`)**: an **optimal** connected-support `LPM` solution
   `k13ConnThirdVec` on `K_{1,3}` (`w ≡ 1 > 0`, `ℓ ≡ 1/10 > 0`, superadditive `k13SuperLam`) whose
   support contains the minimal 3-LRU cycle `k13Cycle` and whose active support submatrix is not
   totally balanced (directly refuting Theorem 2 at `main4.tex:691` and the `Z*` total-balancedness
   claim at `main4.tex:1022`), plus additive-failure-rate witnesses (`k13ConnThirdVec` on `K_{1,3}`
   and the extreme point `k4ThirdVec` on `K_4`) where every single-LRU cycle split strictly
   increases `lpmObj`, and an `LPM`-feasible solution where overwriting `x'_{Q_i ∩ Q_{i+1}} :=
   x_{Q_i}` breaks feasibility.
5. **`main4.tex:880` (`ex1_extraDisassembly_erratum`)**: `{2, 12}` lies in `Γ(Q_{i+1})` and is
   absent from `F(Q_i ∩ Q_{i+1}, Q_{i+1})` in Example 1.
6. **`main4.tex:1667` (`coverLRU_literal_fails_partition`)**: the literal `C-LRU` condition
   restricting disjointness to `F_Q ≠ F_{Q'}` permits duplicate failure sets as well as empty
   failure sets.

## Main declarations

- `Papers.arxiv_2308_03388.empty_failure_rate_inconsistent`
- `Papers.arxiv_2308_03388.diamondGraph`, `Papers.arxiv_2308_03388.diamondPrec`,
  `Papers.arxiv_2308_03388.diamond_successorEdges_has_two_paths`
- `Papers.arxiv_2308_03388.k13Graph`, `Papers.arxiv_2308_03388.k13Cycle`,
  `Papers.arxiv_2308_03388.k13ConnThirdVec`, `Papers.arxiv_2308_03388.k13SuperLam`,
  `Papers.arxiv_2308_03388.k4ThirdVec`,
  `Papers.arxiv_2308_03388.k13_removal_path_fails`,
  `Papers.arxiv_2308_03388.k13_all_splits_increase_cost`,
  `Papers.arxiv_2308_03388.k13_optimal_has_lruCycle`,
  `Papers.arxiv_2308_03388.k4_all_splits_increase_cost`,
  `Papers.arxiv_2308_03388.k13_overwrite_split_infeasible`
- `Papers.arxiv_2308_03388.k14Graph`, `Papers.arxiv_2308_03388.k14Cycle`,
  `Papers.arxiv_2308_03388.k14Cycle_minimal`,
  `Papers.arxiv_2308_03388.k14_removal_path_fails`
- `Papers.arxiv_2308_03388.ex1_extraDisassembly_erratum`
- `Papers.arxiv_2308_03388.coverLRU_literal_fails_partition`

## Source correspondence

- `main4.tex` (`arXiv:2308.03388v1`): lines 411, 417, 691, 699,
  714, 727, 739, 880, 1022, 1667, 1691, and 1774.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context on each item above.
-/

@[expose] public section

namespace Papers.arxiv_2308_03388

open Finset Relation

/-! ### Section 2.2 (`main4.tex:411`): Empty-set failure-rate inconsistency -/

/-- Requiring `0 < lam Q` on all subsets `Q` (including `∅`) is inconsistent with superadditivity
`lam R + lam T ≤ lam (R ∪ T)` on disjoint pairs `R, T` (instantiated at `R = T = ∅`). -/
theorem empty_failure_rate_inconsistent {V : Type*} [DecidableEq V] (lam : Finset V → ℝ)
    (hpos : ∀ Q : Finset V, 0 < lam Q)
    (hsup : ∀ R T : Finset V, Disjoint R T → lam R + lam T ≤ lam (R ∪ T)) : False := by
  have h := hsup ∅ ∅ (Finset.disjoint_empty_left ∅)
  rw [Finset.empty_union] at h
  linarith [hpos ∅]

/-! ### Section 2.2 (`main4.tex:417`): `H(e)` need not be a directed tree -/

section DiamondPrecedence

/-- Decidable adjacency predicate for `diamondGraph`. -/
def diamondAdjBool (u v : Fin 4) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 1 && b == 3) || (a == 2 && b == 3)

/-- 4-vertex connected graph (`{0,1}`, `{1,2}`, `{1,3}`, `{2,3}`). -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := diamondAdjBool u v = true
  symm := ⟨fun u v h ↦ by
    simpa [diamondAdjBool, min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (diamondAdjBool u v = true))

/-- `diamondGraph` is connected. -/
theorem isConnected_diamondGraph : diamondGraph.Connected := by
  have e01 : diamondGraph.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have e12 : diamondGraph.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
  have e13 : diamondGraph.Reachable 1 3 := SimpleGraph.Adj.reachable (by decide)
  have hwalk : ∀ v : Fin 4, diamondGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .refl 0
    · exact e01
    · exact e01.trans e12
    · exact e01.trans e13
  exact ⟨fun u v ↦ (hwalk u).symm.trans (hwalk v)⟩

/-- Edge `{0, 1}` in `diamondGraph`. -/
def diamondE01 : diamondGraph.edgeSet := ⟨s(0, 1), diamondGraph.mem_edgeSet.mpr (by decide)⟩
/-- Edge `{1, 2}` in `diamondGraph`. -/
def diamondE12 : diamondGraph.edgeSet := ⟨s(1, 2), diamondGraph.mem_edgeSet.mpr (by decide)⟩
/-- Edge `{1, 3}` in `diamondGraph`. -/
def diamondE13 : diamondGraph.edgeSet := ⟨s(1, 3), diamondGraph.mem_edgeSet.mpr (by decide)⟩
/-- Edge `{2, 3}` in `diamondGraph`. -/
def diamondE23 : diamondGraph.edgeSet := ⟨s(2, 3), diamondGraph.mem_edgeSet.mpr (by decide)⟩

/-- Acyclic adjacent-edge precedence digraph on `diamondGraph` with two parallel directed paths
`{0,1} → {1,2} → {2,3}` and `{0,1} → {1,3} → {2,3}`. -/
def diamondPrec : Digraph diamondGraph.edgeSet where
  Adj e₁ e₂ :=
    (e₁ = diamondE01 ∧ (e₂ = diamondE12 ∨ e₂ = diamondE13)) ∨
      ((e₁ = diamondE12 ∨ e₁ = diamondE13) ∧ e₂ = diamondE23)

private def diamondEdgeRank (e : Sym2 (Fin 4)) : ℕ :=
  if e = s(0, 1) then 0
  else if e = s(1, 2) ∨ e = s(1, 3) then 1
  else 2

private lemma diamond_ne_01_12 : diamondE01 ≠ diamondE12 := by
  intro h; have hv := congrArg Subtype.val h; simp [diamondE01, diamondE12] at hv

private lemma diamond_ne_01_13 : diamondE01 ≠ diamondE13 := by
  intro h; have hv := congrArg Subtype.val h; simp [diamondE01, diamondE13] at hv

private lemma diamond_ne_12_13 : diamondE12 ≠ diamondE13 := by
  intro h; have hv := congrArg Subtype.val h; simp [diamondE12, diamondE13] at hv

private lemma diamond_ne_12_23 : diamondE12 ≠ diamondE23 := by
  intro h; have hv := congrArg Subtype.val h; simp [diamondE12, diamondE23] at hv

private lemma diamond_ne_13_23 : diamondE13 ≠ diamondE23 := by
  intro h; have hv := congrArg Subtype.val h; simp [diamondE13, diamondE23] at hv

/-- `diamondPrec` satisfies `IsAdjacentEdgePrecedence`. -/
theorem isAdjacentEdgePrecedence_diamond :
    IsAdjacentEdgePrecedence diamondGraph diamondPrec := by
  rintro e₁ e₂ (⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩)
  · exact ⟨diamond_ne_01_12, 1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  · exact ⟨diamond_ne_01_13, 1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  · exact ⟨diamond_ne_12_23, 2, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  · exact ⟨diamond_ne_13_23, 3, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

/-- `diamondPrec` is acyclic. -/
theorem isAcyclic_diamondPrec : diamondPrec.IsAcyclic := by
  have hrank : ∀ ⦃a b : diamondGraph.edgeSet⦄, TransGen diamondPrec.Adj a b →
      diamondEdgeRank a.1 < diamondEdgeRank b.1 := by
    intro a b hab
    induction hab with
    | single h =>
      rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
        simp [diamondEdgeRank, diamondE01, diamondE12, diamondE13, diamondE23]
    | @tail c d _ hbc ih =>
      have hstep : diamondEdgeRank c.1 < diamondEdgeRank d.1 := by
        rcases hbc with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
          simp [diamondEdgeRank, diamondE01, diamondE12, diamondE13, diamondE23]
      exact ih.trans hstep
  rw [Digraph.isAcyclic_iff]
  intro e hee
  exact (hrank hee).false

/-- On the connected 4-part graph `diamondGraph` with acyclic adjacent-edge precedence digraph
`diamondPrec`, the successor edge set `successorEdges diamondPrec diamondE01` contains two distinct
intermediate edges `diamondE12` and `diamondE13` both preceding `diamondE23`, forming a directed
diamond rather than a directed tree. -/
theorem diamond_successorEdges_has_two_paths :
    diamondE12 ≠ diamondE13 ∧
      diamondPrec.Adj diamondE01 diamondE12 ∧ diamondPrec.Adj diamondE12 diamondE23 ∧
      diamondPrec.Adj diamondE01 diamondE13 ∧ diamondPrec.Adj diamondE13 diamondE23 ∧
      diamondE12 ∈ successorEdges diamondPrec diamondE01 ∧
      diamondE13 ∈ successorEdges diamondPrec diamondE01 ∧
      diamondE23 ∈ successorEdges diamondPrec diamondE01 := by
  have h012 : diamondPrec.Adj diamondE01 diamondE12 := Or.inl ⟨rfl, Or.inl rfl⟩
  have h123 : diamondPrec.Adj diamondE12 diamondE23 := Or.inr ⟨Or.inl rfl, rfl⟩
  have h013 : diamondPrec.Adj diamondE01 diamondE13 := Or.inl ⟨rfl, Or.inr rfl⟩
  have h133 : diamondPrec.Adj diamondE13 diamondE23 := Or.inr ⟨Or.inr rfl, rfl⟩
  refine ⟨diamond_ne_12_13, h012, h123, h013, h133, ?_, ?_, ?_⟩
  · exact mem_successorEdges_iff.mpr (ReflTransGen.single h012)
  · exact mem_successorEdges_iff.mpr (ReflTransGen.single h013)
  · exact mem_successorEdges_iff.mpr ((ReflTransGen.single h012).tail h123)

end DiamondPrecedence

/-! ### `K_{1,3}` (`n = 3`) counterexamples for Theorem 2 (`main4.tex:691–739`), Theorem 4 proof
(`main4.tex:1022`), and Lemma 5 (`main4.tex:1691, 1774`) -/

section K13Counterexample

/-- Star graph `K_{1,3}` on `Fin 4` centered at `0`. -/
def k13Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelK13GraphAdj : DecidableRel k13Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0)))

/-- `k13Graph` is connected. -/
theorem isConnected_k13Graph : k13Graph.Connected := by
  have hwalk : ∀ v : Fin 4, k13Graph.Reachable 0 v := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; exact .refl 0
    · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hv h.symm, Or.inl rfl⟩
  exact ⟨fun u v ↦ (hwalk u).symm.trans (hwalk v)⟩

/-- Minimal 3-LRU cycle on `K_{1,3}` sharing hub `0`: `{0,1,2}`, `{0,2,3}`, `{0,1,3}`. -/
def k13Cycle : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1, 2}
  | 1 => {0, 2, 3}
  | 2 => {0, 1, 3}

/-- `k13Cycle` is an `IsLRUCycle` of connected subgraphs of `k13Graph`. -/
theorem isLRUCycle_k13Cycle : IsLRUCycle k13Graph k13Cycle := by
  have hconn : ∀ i : Fin 3, (k13Graph.induce (k13Cycle i : Set (Fin 4))).Connected := by
    intro i
    have h0 : (0 : Fin 4) ∈ k13Cycle i := by fin_cases i <;> decide
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨0, h0⟩⟩ }
    have r0 : ∀ x (hx : x ∈ k13Cycle i),
        (k13Graph.induce (k13Cycle i : Set (Fin 4))).Reachable ⟨0, h0⟩ ⟨x, hx⟩ := by
      intro x _
      by_cases hx0 : x = 0
      · subst hx0; exact .refl _
      · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hx0 h.symm, Or.inl rfl⟩
    exact (r0 u hu).symm.trans (r0 v hv)
  refine ⟨le_rfl, fun a b hab ↦ ?_, hconn, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide

/-- Connected-support `1/3` vector on `K_{1,3}` containing `k13Cycle` together with the three
singleton leaves `{1}`, `{2}`, `{3}`. -/
noncomputable def k13ConnThirdVec : Finset (Fin 4) → ℝ := fun Q ↦
  if Q = {0, 1, 2} ∨ Q = {0, 2, 3} ∨ Q = {0, 1, 3} ∨ Q = {1} ∨ Q = {2} ∨ Q = {3}
  then (1 / 3 : ℝ) else 0

/-- `k13ConnThirdVec` is `LPM`-feasible, every set in its support induces a connected subgraph of
`k13Graph`, and `k13Cycle` lies in its support. -/
theorem k13ConnThirdVec_feasible_connected :
    IsLPMFeasible k13ConnThirdVec ∧
      (∀ Q ∈ lpmSupport k13ConnThirdVec, (k13Graph.induce (Q : Set (Fin 4))).Connected) ∧
      ∀ j : Fin 3, k13Cycle j ∈ lpmSupport k13ConnThirdVec := by
  let S : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 2, 3}, {0, 1, 3}, {1}, {2}, {3}}
  have hmem_S (Q : Finset (Fin 4)) :
      Q ∈ S ↔ Q = {0, 1, 2} ∨ Q = {0, 2, 3} ∨ Q = {0, 1, 3} ∨
        Q = {1} ∨ Q = {2} ∨ Q = {3} := by
    simp [S, Finset.mem_insert, Finset.mem_singleton]
  have sum_S (f : Finset (Fin 4) → ℝ) :
      ∑ Q ∈ S, f Q = f {0, 1, 2} + (f {0, 2, 3} + (f {0, 1, 3} +
        (f {1} + (f {2} + f {3})))) := by
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have hk_in : ∀ Q ∈ S, k13ConnThirdVec Q = 1 / 3 := fun Q hQ ↦ by
    unfold k13ConnThirdVec
    split_ifs with h
    · rfl
    · exact absurd ((hmem_S Q).mp hQ) h
  have hk012 : k13ConnThirdVec {0, 1, 2} = 1 / 3 := hk_in _ (by decide)
  have hk023 : k13ConnThirdVec {0, 2, 3} = 1 / 3 := hk_in _ (by decide)
  have hk013 : k13ConnThirdVec {0, 1, 3} = 1 / 3 := hk_in _ (by decide)
  have hk1 : k13ConnThirdVec {1} = 1 / 3 := hk_in _ (by decide)
  have hk2 : k13ConnThirdVec {2} = 1 / 3 := hk_in _ (by decide)
  have hk3 : k13ConnThirdVec {3} = 1 / 3 := hk_in _ (by decide)
  have hk_out : ∀ Q, Q ∉ S → k13ConnThirdVec Q = 0 := fun Q hQ ↦ by
    unfold k13ConnThirdVec
    split_ifs with h
    · exact absurd ((hmem_S Q).mpr h) hQ
    · rfl
  have hfeas : IsLPMFeasible k13ConnThirdVec := by
    rw [isLPMFeasible_iff]
    refine ⟨fun v ↦ ?_, fun Q ↦ ?_⟩
    · have hsub : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin 4))),
          Q ∉ S → (if v ∈ Q then k13ConnThirdVec Q else 0) = 0 := fun Q _ hQ ↦ by
        simp [hk_out Q hQ]
      rw [← Finset.sum_subset (Finset.subset_univ S) hsub, sum_S]
      have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [hk012, hk023, hk013, hk1, hk2, hk3, Finset.mem_insert, Finset.mem_singleton] <;>
        norm_num
    · simp only [k13ConnThirdVec]; split_ifs <;> norm_num
  have hconn_supp : ∀ Q ∈ lpmSupport k13ConnThirdVec,
      (k13Graph.induce (Q : Set (Fin 4))).Connected := by
    intro Q hQ
    rw [mem_lpmSupport_iff] at hQ
    have hQS : Q ∈ S := by
      by_contra hnot
      have hk0 := hk_out Q hnot
      linarith
    have hsing : ∀ a : Fin 4, (k13Graph.induce (({a} : Finset (Fin 4)) : Set (Fin 4))).Connected :=
      fun a ↦
        { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
            have hu' : u = a := Finset.mem_singleton.mp hu
            have hv' : v = a := Finset.mem_singleton.mp hv
            subst hu'; subst hv'; exact .refl _
          nonempty := ⟨⟨a, Finset.mem_singleton_self a⟩⟩ }
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQS
    rcases hQS with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isLRUCycle_k13Cycle.connected 0
    · exact isLRUCycle_k13Cycle.connected 1
    · exact isLRUCycle_k13Cycle.connected 2
    · exact hsing 1
    · exact hsing 2
    · exact hsing 3
  refine ⟨hfeas, hconn_supp, fun j ↦ ?_⟩
  rw [mem_lpmSupport_iff]
  fin_cases j
  · change k13ConnThirdVec {0, 1, 2} > 0; rw [hk012]; norm_num
  · change k13ConnThirdVec {0, 2, 3} > 0; rw [hk023]; norm_num
  · change k13ConnThirdVec {0, 1, 3} > 0; rw [hk013]; norm_num

private lemma isConnected_top_induce {Q : Finset (Fin 4)} (hQ : Q.Nonempty) :
    ((⊤ : SimpleGraph (Fin 4)).induce (Q : Set (Fin 4))).Connected := by
  refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨hQ.choose, hQ.choose_spec⟩⟩ }
  by_cases huv : u = v
  · subst huv; exact .refl _
  · exact SimpleGraph.Adj.reachable huv

/-- `k13Cycle` is also an `IsLRUCycle` on the complete graph `K_4 = ⊤` on `Fin 4`. -/
theorem isLRUCycle_k4Cycle : IsLRUCycle (⊤ : SimpleGraph (Fin 4)) k13Cycle :=
  ⟨le_rfl, isLRUCycle_k13Cycle.injective,
    fun i ↦ isConnected_top_induce (by fin_cases i <;> decide),
    isLRUCycle_k13Cycle.inter_nonempty,
    isLRUCycle_k13Cycle.sdiff_next_nonempty,
    isLRUCycle_k13Cycle.sdiff_prev_nonempty⟩

/-- Extreme feasible `1/3` vector on `Fin 4` supported on `k13Cycle` plus `{1, 2, 3}`. -/
noncomputable def k4ThirdVec : Finset (Fin 4) → ℝ := fun Q ↦
  if Q = {0, 1, 2} ∨ Q = {0, 2, 3} ∨ Q = {0, 1, 3} ∨ Q = {1, 2, 3} then (1 / 3 : ℝ) else 0

/-- `k4ThirdVec` is an extreme point of the `LPM` polyhedron on `Fin 4`, every set in its support
is connected in `K_4 = ⊤`, and `k13Cycle` lies in its support. -/
theorem k4ThirdVec_mem_extremePoints_lpm :
    k4ThirdVec ∈ Set.extremePoints ℝ {x : Finset (Fin 4) → ℝ | IsLPMFeasible x} ∧
      (∀ Q ∈ lpmSupport k4ThirdVec,
        ((⊤ : SimpleGraph (Fin 4)).induce (Q : Set (Fin 4))).Connected) ∧
      ∀ j : Fin 3, k13Cycle j ∈ lpmSupport k4ThirdVec := by
  let S : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 2, 3}, {0, 1, 3}, {1, 2, 3}}
  have hmem_S (Q : Finset (Fin 4)) :
      Q ∈ S ↔ Q = {0, 1, 2} ∨ Q = {0, 2, 3} ∨ Q = {0, 1, 3} ∨ Q = {1, 2, 3} := by
    simp [S, Finset.mem_insert, Finset.mem_singleton]
  have sum_S (f : Finset (Fin 4) → ℝ) :
      ∑ Q ∈ S, f Q = f {0, 1, 2} + (f {0, 2, 3} + (f {0, 1, 3} + f {1, 2, 3})) := by
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have hk_in : ∀ Q ∈ S, k4ThirdVec Q = 1 / 3 := fun Q hQ ↦ by
    unfold k4ThirdVec
    split_ifs with h
    · rfl
    · exact absurd ((hmem_S Q).mp hQ) h
  have hk012 : k4ThirdVec {0, 1, 2} = 1 / 3 := hk_in _ (by decide)
  have hk023 : k4ThirdVec {0, 2, 3} = 1 / 3 := hk_in _ (by decide)
  have hk013 : k4ThirdVec {0, 1, 3} = 1 / 3 := hk_in _ (by decide)
  have hk123 : k4ThirdVec {1, 2, 3} = 1 / 3 := hk_in _ (by decide)
  have hk_out : ∀ Q, Q ∉ S → k4ThirdVec Q = 0 := fun Q hQ ↦ by
    unfold k4ThirdVec
    split_ifs with h
    · exact absurd ((hmem_S Q).mpr h) hQ
    · rfl
  have hfeas : IsLPMFeasible k4ThirdVec := by
    rw [isLPMFeasible_iff]
    refine ⟨fun v ↦ ?_, fun Q ↦ ?_⟩
    · have hsub : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin 4))),
          Q ∉ S → (if v ∈ Q then k4ThirdVec Q else 0) = 0 := fun Q _ hQ ↦ by
        simp [hk_out Q hQ]
      rw [← Finset.sum_subset (Finset.subset_univ S) hsub, sum_S]
      have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [hk012, hk023, hk013, hk123, Finset.mem_insert, Finset.mem_singleton] <;>
        norm_num
    · simp only [k4ThirdVec]; split_ifs <;> norm_num
  have hext : k4ThirdVec ∈ Set.extremePoints ℝ {x : Finset (Fin 4) → ℝ | IsLPMFeasible x} := by
    refine ⟨hfeas, ?_⟩
    rintro y hy z hz ⟨a, b, ha, hb, hab, heq⟩
    have hy0 : ∀ Q, Q ∉ S → y Q = 0 := fun Q hQ ↦ by
      have hmid := congrFun heq Q
      have hx0 := hk_out Q hQ
      have hy_ge := (hy.2 Q).1
      have hz_ge := (hz.2 Q).1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0] at hmid
      nlinarith
    have hrow_sum (v : Fin 4) :
        (if v ∈ ({0, 1, 2} : Finset (Fin 4)) then y {0, 1, 2} else 0) +
          ((if v ∈ ({0, 2, 3} : Finset (Fin 4)) then y {0, 2, 3} else 0) +
          ((if v ∈ ({0, 1, 3} : Finset (Fin 4)) then y {0, 1, 3} else 0) +
           (if v ∈ ({1, 2, 3} : Finset (Fin 4)) then y {1, 2, 3} else 0))) = 1 := by
      have h1 := hy.1 v
      have hsub : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin 4))),
          Q ∉ S → (if v ∈ Q then y Q else 0) = 0 := fun Q _ hQ ↦ by simp [hy0 Q hQ]
      rw [← Finset.sum_subset (Finset.subset_univ S) hsub, sum_S] at h1
      exact h1
    have r0 := hrow_sum 0
    have r1 := hrow_sum 1
    have r2 := hrow_sum 2
    have r3 := hrow_sum 3
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue] at r0 r1 r2 r3
    norm_num at r0 r1 r2 r3
    ext Q
    by_cases hQ : Q ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl <;>
        simp [hk012, hk023, hk013, hk123] <;> linarith
    · rw [hy0 Q hQ, hk_out Q hQ]
  have hconn_supp : ∀ Q ∈ lpmSupport k4ThirdVec,
      ((⊤ : SimpleGraph (Fin 4)).induce (Q : Set (Fin 4))).Connected := by
    intro Q hQ
    rw [mem_lpmSupport_iff] at hQ
    have hQS : Q ∈ S := by
      by_contra hnot
      have hk0 := hk_out Q hnot
      linarith
    apply isConnected_top_induce
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQS
    rcases hQS with rfl | rfl | rfl | rfl <;> decide
  refine ⟨hext, hconn_supp, fun j ↦ ?_⟩
  rw [mem_lpmSupport_iff]
  fin_cases j
  · change k4ThirdVec {0, 1, 2} > 0; rw [hk012]; norm_num
  · change k4ThirdVec {0, 2, 3} > 0; rw [hk023]; norm_num
  · change k4ThirdVec {0, 1, 3} > 0; rw [hk013]; norm_num

/-- At cycle length `n = 3` on `k13Graph`, hub `0` belongs to the triple intersection
`k13Cycle (cycPrev 0) ∩ k13Cycle 0 ∩ k13Cycle (cycNext 0)`. -/
theorem k13_triple_inter_nonempty :
    (k13Cycle (cycPrev 0) ∩ k13Cycle 0 ∩ k13Cycle (cycNext 0)).Nonempty :=
  ⟨0, by decide⟩

private lemma k13_boundary_bot {Q : Finset (Fin 4)} {u v : Fin 4}
    (hadj : k13Graph.Adj u v) (hu : u ∈ Q) (hv : v ∉ Q) :
    ⟨s(u, v), k13Graph.mem_edgeSet.mpr hadj⟩ ∈
      disassemblyEdges k13Graph (⊥ : Digraph k13Graph.edgeSet) Q := by
  exact boundaryEdges_subset_disassemblyEdges k13Graph ⊥ Q
    (mem_boundaryEdges_iff.mpr ⟨u, v, rfl, hu, hv⟩)

private lemma k13_not_mem_disassembly_bot {Q : Finset (Fin 4)} {u v : Fin 4}
    (hadj : k13Graph.Adj u v) (hsame : (u ∈ Q ↔ v ∈ Q)) :
    ⟨s(u, v), k13Graph.mem_edgeSet.mpr hadj⟩ ∉
      disassemblyEdges k13Graph (⊥ : Digraph k13Graph.edgeSet) Q := by
  intro hmem
  rw [mem_disassemblyEdges_iff] at hmem
  obtain ⟨b, hb, heb⟩ := hmem
  rw [successorEdges_bot, Finset.mem_singleton] at heb
  subst heb
  obtain ⟨x, y, hxy, hx, hy⟩ := mem_boundaryEdges_iff.mp hb
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hy (hsame.mp hx)
  · exact hy (hsame.mpr hx)

/-- On `k13Graph` (`n = 3`) with empty precedence `⊥`, both intersection relative-disassembly
inclusions fail for `k13Cycle` when the triple intersection is nonempty. -/
theorem k13_removal_path_fails :
    ¬ (disassemblyEdges k13Graph (⊥ : Digraph k13Graph.edgeSet) (k13Cycle 0 ∩ k13Cycle 1) \
          extraDisassemblyEdges k13Graph ⊥ (k13Cycle 0 ∩ k13Cycle 1) (k13Cycle 0) ⊆
        disassemblyEdges k13Graph ⊥ (k13Cycle 0) \
          extraDisassemblyEdges k13Graph ⊥ (k13Cycle 0 ∩ k13Cycle 2) (k13Cycle 2)) ∧
      ¬ (disassemblyEdges k13Graph (⊥ : Digraph k13Graph.edgeSet) (k13Cycle 0 ∩ k13Cycle 2) \
          extraDisassemblyEdges k13Graph ⊥ (k13Cycle 0 ∩ k13Cycle 2) (k13Cycle 0) ⊆
        disassemblyEdges k13Graph ⊥ (k13Cycle 0) \
          extraDisassemblyEdges k13Graph ⊥ (k13Cycle 0 ∩ k13Cycle 1) (k13Cycle 1)) := by
  have a03 : k13Graph.Adj 0 3 := ⟨by decide, Or.inl rfl⟩
  let e03 : k13Graph.edgeSet := ⟨s(0, 3), k13Graph.mem_edgeSet.mpr a03⟩
  constructor
  · intro hsub
    have hlhs : e03 ∈
        disassemblyEdges k13Graph ⊥ (k13Cycle 0 ∩ k13Cycle 1) \
          extraDisassemblyEdges k13Graph ⊥ (k13Cycle 0 ∩ k13Cycle 1) (k13Cycle 0) := by
      refine Finset.mem_sdiff.mpr ⟨k13_boundary_bot a03 (by decide) (by decide), ?_⟩
      rw [mem_extraDisassemblyEdges_iff, not_and_or]
      exact Or.inr (not_not.mpr (k13_boundary_bot a03 (by decide) (by decide)))
    have hrhs := Finset.mem_sdiff.mp (hsub hlhs)
    apply hrhs.2
    rw [mem_extraDisassemblyEdges_iff]
    exact ⟨k13_boundary_bot a03 (by decide) (by decide),
      k13_not_mem_disassembly_bot a03 (by decide)⟩
  · intro hsub
    have hlhs : e03 ∈
        disassemblyEdges k13Graph ⊥ (k13Cycle 0 ∩ k13Cycle 2) \
          extraDisassemblyEdges k13Graph ⊥ (k13Cycle 0 ∩ k13Cycle 2) (k13Cycle 0) := by
      refine Finset.mem_sdiff.mpr ⟨k13_boundary_bot a03 (by decide) (by decide), ?_⟩
      rw [mem_extraDisassemblyEdges_iff, not_and_or]
      exact Or.inr (not_not.mpr (k13_boundary_bot a03 (by decide) (by decide)))
    have hrhs := Finset.mem_sdiff.mp (hsub hlhs)
    apply hrhs.2
    rw [mem_extraDisassemblyEdges_iff]
    exact ⟨k13_boundary_bot a03 (by decide) (by decide),
      k13_not_mem_disassembly_bot a03 (by decide)⟩

/-- Exact disassembly set formula on `K_{1,3}` for sets containing `0` and any subset of leaves. -/
private lemma k13_disassemblyEdges_of_zero {Q : Finset (Fin 4)} (h0 : (0 : Fin 4) ∈ Q) :
    disassemblyEdges k13Graph (⊥ : Digraph k13Graph.edgeSet) Q =
      (Finset.univ.filter fun e : k13Graph.edgeSet ↦ ∃ v ∉ Q, e.1 = s(0, v)) := by
  ext e
  rw [mem_disassemblyEdges_iff]
  constructor
  · rintro ⟨b, hb, heb⟩
    rw [successorEdges_bot, Finset.mem_singleton] at heb
    subst heb
    obtain ⟨u, v, huv, hu, hv⟩ := mem_boundaryEdges_iff.mp hb
    have hadj := k13Graph.mem_edgeSet.mp (huv ▸ e.2)
    rcases hadj.2 with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, huv⟩
    · exact False.elim (hv h0)
  · intro h
    obtain ⟨_, v, hv, hev⟩ := Finset.mem_filter.mp h
    have hadj : k13Graph.Adj 0 v := k13Graph.mem_edgeSet.mp (hev ▸ e.2)
    have he_eq : e = ⟨s(0, v), k13Graph.mem_edgeSet.mpr hadj⟩ := Subtype.ext hev
    rw [← mem_disassemblyEdges_iff]
    exact he_eq ▸ k13_boundary_bot hadj h0 hv

private lemma k13_disassemblyCost_eq {Q : Finset (Fin 4)} (h0 : (0 : Fin 4) ∈ Q) :
    disassemblyCost k13Graph (⊥ : Digraph k13Graph.edgeSet) (fun _ ↦ (1 : ℝ)) Q =
      ((Finset.univ \ Q).card : ℝ) := by
  rw [disassemblyCost_def, k13_disassemblyEdges_of_zero h0, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 1
  refine Finset.card_bij
    (t := Finset.univ \ Q)
    (fun (e : k13Graph.edgeSet)
        (he : e ∈ Finset.univ.filter fun e' : k13Graph.edgeSet ↦ ∃ v ∉ Q, e'.1 = s(0, v)) ↦
      Classical.choose (Finset.mem_filter.mp he).2)
    (fun e he ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (Classical.choose_spec (Finset.mem_filter.mp he).2).1⟩)
    (fun e₁ (he₁ : e₁ ∈ Finset.univ.filter fun e' : k13Graph.edgeSet ↦ ∃ v ∉ Q, e'.1 = s(0, v))
        e₂ (he₂ : e₂ ∈ Finset.univ.filter fun e' : k13Graph.edgeSet ↦ ∃ v ∉ Q, e'.1 = s(0, v))
        heq ↦ ?_)
    (fun v hv ↦ ?_)
  · have h1 := (Classical.choose_spec (Finset.mem_filter.mp he₁).2).2
    have h2 := (Classical.choose_spec (Finset.mem_filter.mp he₂).2).2
    exact Subtype.ext (h1.trans (heq ▸ h2.symm))
  · have hvQ : v ∉ Q := (Finset.mem_sdiff.mp hv).2
    have hv0 : v ≠ 0 := fun h ↦ hvQ (h ▸ h0)
    have hadj : k13Graph.Adj 0 v := ⟨hv0.symm, Or.inl rfl⟩
    let e : k13Graph.edgeSet := ⟨s(0, v), k13Graph.mem_edgeSet.mpr hadj⟩
    have he_mem : e ∈ Finset.univ.filter fun e' : k13Graph.edgeSet ↦ ∃ w ∉ Q, e'.1 = s(0, w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvQ, rfl⟩
    refine ⟨e, he_mem, ?_⟩
    have hw := (Classical.choose_spec (Finset.mem_filter.mp he_mem).2).2
    rcases Sym2.eq_iff.mp hw with ⟨_, h⟩ | ⟨_, hvz⟩
    · exact h.symm
    · exact False.elim (hv0 hvz)

private lemma k13_disassemblyCost_leaf {v : Fin 4} (hv : v ≠ 0) :
    disassemblyCost k13Graph (⊥ : Digraph k13Graph.edgeSet) (fun _ ↦ (1 : ℝ)) {v} = 1 := by
  have hadj : k13Graph.Adj v 0 := ⟨hv, Or.inr rfl⟩
  let ev : k13Graph.edgeSet := ⟨s(v, 0), k13Graph.mem_edgeSet.mpr hadj⟩
  have hdis : disassemblyEdges k13Graph ⊥ ({v} : Finset (Fin 4)) = {ev} := by
    ext e
    rw [mem_disassemblyEdges_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨b, hb, heb⟩
      rw [successorEdges_bot, Finset.mem_singleton] at heb
      subst heb
      obtain ⟨x, y, hxy, hx, _⟩ := mem_boundaryEdges_iff.mp hb
      have hx_eq : x = v := Finset.mem_singleton.mp hx
      rw [hx_eq] at hxy
      have hadj_xy : k13Graph.Adj v y := k13Graph.mem_edgeSet.mp (hxy ▸ e.2)
      rcases hadj_xy.2 with h0 | rfl
      · exact False.elim (hv h0)
      · exact Subtype.ext hxy
    · rintro rfl
      exact ⟨ev, mem_boundaryEdges_iff.mpr ⟨v, 0, rfl, Finset.mem_singleton_self v,
        Finset.mem_singleton.not.mpr hv.symm⟩, self_mem_successorEdges ⊥ ev⟩
  rw [disassemblyCost_def, hdis, Finset.sum_singleton]

private lemma lpm_split_identity {V' : Type*} [Fintype V'] [DecidableEq V']
    {G : SimpleGraph V'} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V' → ℝ} {lam : Finset V' → ℝ}
    {x : Finset V' → ℝ} (hx : IsLPMFeasible x) {A P₁ P₂ : Finset V'}
    (hP₁_ne : P₁.Nonempty) (hP₂_ne : P₂.Nonempty)
    (hP₁_neA : P₁ ≠ A) (hP₂_neA : P₂ ≠ A) (hP₁₂ : P₁ ≠ P₂)
    (hdisj : Disjoint P₁ P₂) (hunion : P₁ ∪ P₂ = A) :
    let x' : Finset V' → ℝ := fun R ↦
      if R = A then 0 else if R = P₁ then x P₁ + x A else if R = P₂ then x P₂ + x A else x R
    IsLPMFeasible x' ∧
      lpmObj G D w ell lam x' = lpmObj G D w ell lam x +
        x A * (lruCost G D w ell lam P₁ + lruCost G D w ell lam P₂ - lruCost G D w ell lam A) := by
  intro x'
  have hx'0 : ∀ R, 0 ≤ x' R := fun R ↦ by
    dsimp only [x']; split_ifs <;> linarith [(hx.2 R).1, (hx.2 A).1, (hx.2 P₁).1, (hx.2 P₂).1]
  have hx'_row : ∀ v : V', ∑ R : Finset V', (if v ∈ R then x' R else 0) = 1 := fun v ↦ by
    have hsplit : ∀ R : Finset V', (if v ∈ R then x' R else 0) =
        (if v ∈ R then x R else 0) - (if R = A then (if v ∈ A then x A else 0) else 0) +
          (if R = P₁ then (if v ∈ P₁ then x A else 0) else 0) +
          (if R = P₂ then (if v ∈ P₂ then x A else 0) else 0) := fun R ↦ by
      dsimp only [x']
      by_cases hRA : R = A
      · simp [hRA, hP₁_neA.symm, hP₂_neA.symm]
      · by_cases hR1 : R = P₁
        · simp [hR1, hP₁_neA, hP₁₂]; split_ifs <;> simp
        · by_cases hR2 : R = P₂
          · simp [hR2, hP₂_neA, hP₁₂.symm]; split_ifs <;> simp
          · simp [hRA, hR1, hR2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hx.1 v]
    by_cases hvA : v ∈ A
    · rcases Finset.mem_union.mp (hunion ▸ hvA) with hv1 | hv2
      · have hv2n : v ∉ P₂ := fun hv2 ↦ Finset.disjoint_left.mp hdisj hv1 hv2
        simp [hvA, hv1, hv2n]
      · have hv1n : v ∉ P₁ := fun hv1 ↦ Finset.disjoint_left.mp hdisj hv1 hv2
        simp [hvA, hv1n, hv2]
    · have hv1n : v ∉ P₁ := fun hv1 ↦ hvA (hunion ▸ Finset.mem_union_left P₂ hv1)
      have hv2n : v ∉ P₂ := fun hv2 ↦ hvA (hunion ▸ Finset.mem_union_right P₁ hv2)
      simp [hvA, hv1n, hv2n]
  have hx'_feas : IsLPMFeasible x' := by
    refine ⟨hx'_row, fun R ↦ ⟨hx'0 R, ?_⟩⟩
    rcases R.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have hA_ne : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hunion ▸ hP₁_ne.inl)
      have hx'emp : x' ∅ = x ∅ := by
        simp [x', hA_ne.symm, hP₁_ne.ne_empty.symm, hP₂_ne.ne_empty.symm]
      rw [hx'emp]; exact (hx.2 ∅).2
    · have hle : x' R ≤ ∑ T : Finset V', (if v ∈ T then x' T else 0) := by
        calc x' R = (if v ∈ R then x' R else 0) := by simp [hv]
          _ ≤ _ := Finset.single_le_sum
              (f := fun T : Finset V' ↦ if v ∈ T then x' T else 0)
              (fun T _ ↦ by split_ifs <;> [exact hx'0 T; exact le_rfl])
              (Finset.mem_univ R)
      linarith [hx'_row v]
  refine ⟨hx'_feas, ?_⟩
  simp only [lpmObj_def]
  have hsplit : ∀ R : Finset V', lruCost G D w ell lam R * x' R =
      lruCost G D w ell lam R * x R -
        (if R = A then lruCost G D w ell lam A * x A else 0) +
        (if R = P₁ then lruCost G D w ell lam P₁ * x A else 0) +
        (if R = P₂ then lruCost G D w ell lam P₂ * x A else 0) := fun R ↦ by
    dsimp only [x']
    by_cases hRA : R = A
    · simp [hRA, hP₁_neA.symm, hP₂_neA.symm]
    · by_cases hR1 : R = P₁
      · simp [hR1, hP₁_neA, hP₁₂]; ring
      · by_cases hR2 : R = P₂
        · simp [hR2, hP₂_neA, hP₁₂.symm]; ring
        · simp [hRA, hR1, hR2]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- On `k13Graph` with `w ≡ 1`, `ell ≡ 1 / 10 > 0`, and additive `lam Q = Q.card`,
`k13ConnThirdVec` is a connected-support feasible `LPM` point containing the minimal 3-LRU cycle
`k13Cycle`, yet for every index `i` and both cyclic neighbors `j ∈ {cycNext i, cycPrev i}`,
`disassemblyCost ... (k13Cycle i) < disassemblyCost ... (k13Cycle i ∩ k13Cycle j)` (`1 < 2`) and
splitting `k13Cycle i` into `k13Cycle i ∩ k13Cycle j` and `k13Cycle i \ k13Cycle j` strictly
increases `lpmObj`. -/
theorem k13_all_splits_increase_cost :
    let w : k13Graph.edgeSet → ℝ := fun _ ↦ 1
    let ell : Fin 4 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let lam : Finset (Fin 4) → ℝ := fun Q ↦ (Q.card : ℝ)
    IsAdditiveFailureRate lam ∧ IsFailureRateFn lam ∧ (∀ e, 0 ≤ w e) ∧ (∀ v, 0 < ell v) ∧
      ∀ (i : Fin 3) (b : Bool),
        let j := if b then cycNext i else cycPrev i
        let x' : Finset (Fin 4) → ℝ := fun Q ↦
          if Q = k13Cycle i then 0
          else if Q = k13Cycle i ∩ k13Cycle j then k13ConnThirdVec (k13Cycle i ∩ k13Cycle j) +
            k13ConnThirdVec (k13Cycle i)
          else if Q = k13Cycle i \ k13Cycle j then k13ConnThirdVec (k13Cycle i \ k13Cycle j) +
            k13ConnThirdVec (k13Cycle i)
          else k13ConnThirdVec Q
        disassemblyCost k13Graph ⊥ w (k13Cycle i) <
          disassemblyCost k13Graph ⊥ w (k13Cycle i ∩ k13Cycle j) ∧
        IsLPMFeasible x' ∧
        lpmObj k13Graph ⊥ w ell lam k13ConnThirdVec < lpmObj k13Graph ⊥ w ell lam x' := by
  intro w ell lam
  have hadd : IsAdditiveFailureRate lam := fun Q ↦ by simp [lam]
  have hlam : IsFailureRateFn lam := hadd.isFailureRateFn (fun v ↦ by simp [lam])
  refine ⟨hadd, hlam, fun _ ↦ zero_le_one, fun _ ↦ by norm_num, fun i b ↦ ?_⟩
  let j := if b then cycNext i else cycPrev i
  let A := k13Cycle i ∩ k13Cycle j
  let B := k13Cycle i \ k13Cycle j
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
  have hAB_union : A ∪ B = k13Cycle i := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hA_ne : A ≠ k13Cycle i := fun h ↦ by fin_cases i <;> cases b <;> revert h <;> decide
  have hB_ne : B ≠ k13Cycle i := fun h ↦ by fin_cases i <;> cases b <;> revert h <;> decide
  have hAB_ne : A ≠ B := fun h ↦ by fin_cases i <;> cases b <;> revert h <;> decide
  have hA_nonempty : A.Nonempty := by fin_cases i <;> cases b <;> decide
  have hB_nonempty : B.Nonempty := by fin_cases i <;> cases b <;> decide
  have hQi_val : k13ConnThirdVec (k13Cycle i) = 1 / 3 := by
    fin_cases i <;> simp [k13Cycle, k13ConnThirdVec]
  obtain ⟨hx'_feas, hobj_eq⟩ := lpm_split_identity (D := (⊥ : Digraph k13Graph.edgeSet))
    (w := w) (ell := ell) (lam := lam) k13ConnThirdVec_feasible_connected.1
    hA_nonempty hB_nonempty hA_ne hB_ne hAB_ne hAB_disj hAB_union
  have h0Q : (0 : Fin 4) ∈ k13Cycle i := by fin_cases i <;> decide
  have h0A : (0 : Fin 4) ∈ A := by fin_cases i <;> cases b <;> decide
  have hcard_cQ : (Finset.univ \ k13Cycle i).card = 1 := by fin_cases i <;> decide
  have hcard_cA : (Finset.univ \ A).card = 2 := by fin_cases i <;> cases b <;> decide
  have hgQ : disassemblyCost k13Graph ⊥ w (k13Cycle i) = 1 := by
    rw [k13_disassemblyCost_eq h0Q, hcard_cQ]; norm_num
  have hgA : disassemblyCost k13Graph ⊥ w A = 2 := by
    rw [k13_disassemblyCost_eq h0A, hcard_cA]; norm_num
  have hB_leaf : ∃ vb : Fin 4, vb ≠ 0 ∧ B = {vb} := by
    fin_cases i <;> cases b <;>
      first
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨3, by decide, by decide⟩
  obtain ⟨vb, hvb0, hBeq⟩ := hB_leaf
  have hgB : disassemblyCost k13Graph ⊥ w B = 1 := by
    rw [hBeq]; exact k13_disassemblyCost_leaf hvb0
  have hcQ : lruCost k13Graph ⊥ w ell lam (k13Cycle i) = 39 / 10 := by
    rw [lruCost_def, hgQ]
    have hc : (k13Cycle i).card = 3 := by fin_cases i <;> decide
    simp only [lam, ell, hc, Finset.sum_const, nsmul_eq_mul]
    norm_num
  have hcA : lruCost k13Graph ⊥ w ell lam A = 44 / 10 := by
    rw [lruCost_def, hgA]
    have hc : A.card = 2 := by fin_cases i <;> cases b <;> decide
    simp only [lam, ell, hc, Finset.sum_const, nsmul_eq_mul]
    norm_num
  have hcB : lruCost k13Graph ⊥ w ell lam B = 11 / 10 := by
    rw [lruCost_def, hgB]
    have hc : B.card = 1 := by rw [hBeq, Finset.card_singleton]
    simp only [lam, ell, hc, Finset.sum_const, nsmul_eq_mul]
    norm_num
  refine ⟨by linarith, hx'_feas, ?_⟩
  rw [hobj_eq, hcQ, hcA, hcB, hQi_val]
  linarith

/-- Superadditive failure rate function on `Fin 4` equal to `Q.card` on proper subsets and `100`
on the grand coalition `Finset.univ`. -/
def k13SuperLam (Q : Finset (Fin 4)) : ℝ :=
  if Q.card = 4 then 100 else (Q.card : ℝ)

/-- `k13SuperLam` satisfies `IsFailureRateFn`: `k13SuperLam ∅ = 0`, `0 < k13SuperLam Q` on
nonempty `Q`, and `k13SuperLam R + k13SuperLam T ≤ k13SuperLam (R ∪ T)` on disjoint `R, T`. -/
theorem isFailureRateFn_k13SuperLam : IsFailureRateFn k13SuperLam where
  map_empty := by simp [k13SuperLam]
  pos_of_nonempty := fun {Q} hQ ↦ by
    simp only [k13SuperLam]
    split_ifs with h4
    · norm_num
    · exact Nat.cast_pos.mpr hQ.card_pos
  superadditive := fun {R T} hdisj ↦ by
    have hR_le : R.card ≤ 4 := (Finset.card_le_univ R).trans_eq (Fintype.card_fin 4)
    have hT_le : T.card ≤ 4 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 4)
    have hRT_eq : (R ∪ T).card = R.card + T.card := Finset.card_union_of_disjoint hdisj
    have hRT_le : (R ∪ T).card ≤ 4 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    by_cases hR4 : R.card = 4
    · have hT0 : T.card = 0 := by omega
      have hRT4 : (R ∪ T).card = 4 := by omega
      simp [k13SuperLam, hR4, hT0, hRT4]
    · by_cases hT4 : T.card = 4
      · have hR0 : R.card = 0 := by omega
        have hRT4 : (R ∪ T).card = 4 := by omega
        simp [k13SuperLam, hR0, hT4, hRT4]
      · by_cases hRT4 : (R ∪ T).card = 4
        · have hR_r : (R.card : ℝ) ≤ 4 := by exact_mod_cast hR_le
          have hT_r : (T.card : ℝ) ≤ 4 := by exact_mod_cast hT_le
          simp only [k13SuperLam, hR4, hT4, hRT4, ↓reduceIte]
          linarith
        · have hRT_r : ((R ∪ T).card : ℝ) = (R.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hRT_eq
          simp only [k13SuperLam, hR4, hT4, hRT4, ↓reduceIte]
          linarith

/-- Global-optimality counterexample on `k13Graph` (`Fin 4`) with acyclic adjacent-edge empty
precedence `⊥`, positive edge weights `w ≡ 1`, positive part costs `ell ≡ 1 / 10`, and
superadditive failure rate `k13SuperLam`: `k13ConnThirdVec` is an **optimal** solution to `LPM`
whose support consists of connected sets, contains the 3-LRU cycle `k13Cycle`, and induces a
non-totally-balanced active column submatrix of `lruIncidenceMatrix (Fin 4)`. -/
theorem k13_optimal_has_lruCycle :
    let w : k13Graph.edgeSet → ℝ := fun _ ↦ 1
    let ell : Fin 4 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let S_pos := (lpmSupport k13ConnThirdVec).erase ∅
    k13Graph.Connected ∧
      Digraph.IsAcyclic (⊥ : Digraph k13Graph.edgeSet) ∧
      IsAdjacentEdgePrecedence k13Graph ⊥ ∧
      (∀ e, 0 < w e) ∧ (∀ v, 0 < ell v) ∧ IsFailureRateFn k13SuperLam ∧
      IsLPMOptimal k13Graph ⊥ w ell k13SuperLam k13ConnThirdVec ∧
      IsLRUCycle k13Graph k13Cycle ∧
      (∀ j : Fin 3, k13Cycle j ∈ lpmSupport k13ConnThirdVec) ∧
      ¬ ((lruIncidenceMatrix (Fin 4)).submatrix id
          (Subtype.val : S_pos → Finset (Fin 4))).IsTotallyBalanced := by
  intro w ell S_pos
  have hac : Digraph.IsAcyclic (⊥ : Digraph k13Graph.edgeSet) := by
    rw [Digraph.isAcyclic_iff]
    intro e h
    cases h with
    | single ha => exact ha
    | tail _ ha => exact ha
  have hadj : IsAdjacentEdgePrecedence k13Graph (⊥ : Digraph k13Graph.edgeSet) :=
    fun _ _ h ↦ False.elim h
  let r : Fin 4 → ℝ := fun v ↦ if v = 0 then (17 / 10 : ℝ) else (11 / 10 : ℝ)
  have hr_sum_univ : ∑ v : Fin 4, r v = 5 := by
    rw [Fin.sum_univ_four]
    simp only [r]
    norm_num
  have hr_bound : ∀ Q : Finset (Fin 4),
      ∑ v ∈ Q, r v ≤ lruCost k13Graph ⊥ w ell k13SuperLam Q := fun Q ↦ by
    have hcard_le : Q.card ≤ 4 := (Finset.card_le_univ Q).trans_eq (Fintype.card_fin 4)
    have hell_sum : ∑ u ∈ Q, ell u = (Q.card : ℝ) * (1 / 10) := by
      simp [ell, Finset.sum_const, nsmul_eq_mul]
    by_cases h0 : (0 : Fin 4) ∈ Q
    · have hrQ : ∑ v ∈ Q, r v = 17 / 10 + ((Q.card - 1 : ℕ) : ℝ) * (11 / 10) := by
        rw [← Finset.add_sum_erase Q r h0]
        have heq : ∑ v ∈ Q.erase 0, r v = ∑ _v ∈ Q.erase 0, (11 / 10 : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ by simp [r, (Finset.mem_erase.mp hv).1]
        rw [heq, Finset.sum_const, Finset.card_erase_of_mem h0, nsmul_eq_mul]
        simp [r]
      have hgQ : disassemblyCost k13Graph ⊥ w Q = ((4 - Q.card : ℕ) : ℝ) := by
        rw [k13_disassemblyCost_eq h0, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
      have hpos_card : 1 ≤ Q.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hcases : Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 ∨ Q.card = 4 := by omega
      rw [lruCost_def, hrQ, hgQ, hell_sum]
      simp only [k13SuperLam]
      rcases hcases with hc | hc | hc | hc <;> simp [hc] <;> norm_num
    · have hrQ : ∑ v ∈ Q, r v = (Q.card : ℝ) * (11 / 10) := by
        have heq : ∑ v ∈ Q, r v = ∑ _v ∈ Q, (11 / 10 : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ by
            have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
            simp [r, hv0]
        rw [heq, Finset.sum_const, nsmul_eq_mul]
      have h0c : (0 : Fin 4) ∈ Finset.univ \ Q :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, h0⟩
      have hcc : Finset.univ \ (Finset.univ \ Q) = Q := by
        ext v; simp
      have hgQ : disassemblyCost k13Graph ⊥ w Q = (Q.card : ℝ) := by
        rw [← disassemblyCost_compl k13Graph ⊥ w Q, k13_disassemblyCost_eq h0c, hcc]
      have hcard_lt : Q.card < 4 := by
        by_contra hge
        have h4 : Q.card = 4 := by omega
        have hQ_univ : Q = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ Q)
          (by rw [Finset.card_univ, Fintype.card_fin, h4])
        exact h0 (hQ_univ ▸ Finset.mem_univ 0)
      have hcases : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 := by omega
      rw [lruCost_def, hrQ, hgQ, hell_sum]
      simp only [k13SuperLam]
      rcases hcases with hc | hc | hc | hc <;> simp [hc] <;> norm_num
  have hobj_val : lpmObj k13Graph ⊥ w ell k13SuperLam k13ConnThirdVec = 5 := by
    let S : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 2, 3}, {0, 1, 3}, {1}, {2}, {3}}
    have hk_out : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin 4))),
        Q ∉ S → lruCost k13Graph ⊥ w ell k13SuperLam Q * k13ConnThirdVec Q = 0 := fun Q _ hQ ↦ by
      have h0v : k13ConnThirdVec Q = 0 := by
        unfold k13ConnThirdVec
        split_ifs with h
        · exfalso; apply hQ; simp [S, h]
        · rfl
      rw [h0v, mul_zero]
    rw [lpmObj_def, ← Finset.sum_subset (Finset.subset_univ S) hk_out]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc3 : ∀ Q : Finset (Fin 4), (0 : Fin 4) ∈ Q → Q.card = 3 →
        lruCost k13Graph ⊥ w ell k13SuperLam Q = 39 / 10 := fun Q h0 hc ↦ by
      have hsc : (Finset.univ \ Q).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc]
      rw [lruCost_def, k13_disassemblyCost_eq h0, hsc]
      simp only [k13SuperLam, ell, hc, Finset.sum_const, nsmul_eq_mul]
      norm_num
    have hc1 : ∀ v : Fin 4, v ≠ 0 →
        lruCost k13Graph ⊥ w ell k13SuperLam {v} = 11 / 10 := fun v hv ↦ by
      rw [lruCost_def, k13_disassemblyCost_leaf hv]
      simp only [k13SuperLam, ell, Finset.card_singleton, Finset.sum_singleton]
      norm_num
    have hv012 : k13ConnThirdVec {0, 1, 2} = 1 / 3 := by simp [k13ConnThirdVec]
    have hv023 : k13ConnThirdVec {0, 2, 3} = 1 / 3 := by simp [k13ConnThirdVec]
    have hv013 : k13ConnThirdVec {0, 1, 3} = 1 / 3 := by simp [k13ConnThirdVec]
    have hv1 : k13ConnThirdVec {1} = 1 / 3 := by simp [k13ConnThirdVec]
    have hv2 : k13ConnThirdVec {2} = 1 / 3 := by simp [k13ConnThirdVec]
    have hv3 : k13ConnThirdVec {3} = 1 / 3 := by simp [k13ConnThirdVec]
    rw [hc3 {0, 1, 2} (by decide) (by decide), hc3 {0, 2, 3} (by decide) (by decide),
      hc3 {0, 1, 3} (by decide) (by decide), hc1 1 (by decide), hc1 2 (by decide),
      hc1 3 (by decide), hv012, hv023, hv013, hv1, hv2, hv3]
    norm_num
  have hopt : IsLPMOptimal k13Graph ⊥ w ell k13SuperLam k13ConnThirdVec := by
    refine ⟨k13ConnThirdVec_feasible_connected.1, fun y hy ↦ ?_⟩
    rw [hobj_val, ← hr_sum_univ, lpmObj_def]
    have hrow : ∑ v : Fin 4, r v =
        ∑ Q : Finset (Fin 4), (∑ v ∈ Q, r v) * y Q := by
      calc ∑ v : Fin 4, r v
          = ∑ v : Fin 4, r v * ∑ Q : Finset (Fin 4), (if v ∈ Q then y Q else 0) := by
              refine Finset.sum_congr rfl fun v _ ↦ by rw [hy.1 v, mul_one]
        _ = ∑ v : Fin 4, ∑ Q : Finset (Fin 4), (if v ∈ Q then r v * y Q else 0) :=
              Finset.sum_congr rfl fun v _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun Q _ ↦ by split_ifs <;> ring
        _ = ∑ Q : Finset (Fin 4), ∑ v : Fin 4, (if v ∈ Q then r v * y Q else 0) :=
              Finset.sum_comm
        _ = ∑ Q : Finset (Fin 4), (∑ v ∈ Q, r v) * y Q :=
              Finset.sum_congr rfl fun Q _ ↦ by
                rw [Finset.sum_mul, ← Finset.sum_filter]
                congr 1; ext v; simp
    rw [hrow]
    exact Finset.sum_le_sum fun Q _ ↦ mul_le_mul_of_nonneg_right (hr_bound Q) (hy.2 Q).1
  have hnot_TB : ¬ ((lruIncidenceMatrix (Fin 4)).submatrix id
      (Subtype.val : S_pos → Finset (Fin 4))).IsTotallyBalanced := by
    intro hTB
    have hmem_Spos (j : Fin 3) : k13Cycle j ∈ S_pos :=
      Finset.mem_erase.mpr ⟨by fin_cases j <;> decide, k13ConnThirdVec_feasible_connected.2.2 j⟩
    let rowMap : Fin 3 → Fin 4 := ![1, 2, 3]
    let colMap : Fin 3 → S_pos := fun j ↦ ⟨k13Cycle j, hmem_Spos j⟩
    have hrow_inj : Function.Injective rowMap := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp only [rowMap] at hab <;>
        first | rfl | exact absurd hab (by decide)
    have hcol_inj : Function.Injective colMap := fun a b hab ↦
      isLRUCycle_k13Cycle.injective (congrArg Subtype.val hab)
    refine hTB.2 3 (le_rfl) rowMap colMap hrow_inj hcol_inj ?_ ?_ ?_
    · intro c₁ c₂ hne hfun
      fin_cases c₁ <;> fin_cases c₂
      all_goals try exact False.elim (hne rfl)
      · have h0 := congrFun hfun 0
        simp [rowMap, colMap, k13Cycle, lruIncidenceMatrix_apply] at h0
      · have h1 := congrFun hfun 1
        simp [rowMap, colMap, k13Cycle, lruIncidenceMatrix_apply] at h1
      · have h0 := congrFun hfun 0
        simp [rowMap, colMap, k13Cycle, lruIncidenceMatrix_apply] at h0
      · have h0 := congrFun hfun 0
        simp [rowMap, colMap, k13Cycle, lruIncidenceMatrix_apply] at h0
      · have h1 := congrFun hfun 1
        simp [rowMap, colMap, k13Cycle, lruIncidenceMatrix_apply] at h1
      · have h0 := congrFun hfun 0
        simp [rowMap, colMap, k13Cycle, lruIncidenceMatrix_apply] at h0
    · intro i
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp [rowMap, colMap, k13Cycle, lruIncidenceMatrix_apply]
    · intro j
      rw [Fin.sum_univ_three]
      fin_cases j <;> simp [rowMap, colMap, k13Cycle, lruIncidenceMatrix_apply]
  exact ⟨isConnected_k13Graph, hac, hadj, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num,
    isFailureRateFn_k13SuperLam, hopt, isLRUCycle_k13Cycle,
    k13ConnThirdVec_feasible_connected.2.2, hnot_TB⟩

private lemma disassemblyEdges_bot_eq_boundaryEdges {V' : Type*} [Fintype V']
    (G : SimpleGraph V') (Q : Finset V') :
    disassemblyEdges G (⊥ : Digraph G.edgeSet) Q = boundaryEdges G Q := by
  ext e
  rw [mem_disassemblyEdges_iff]
  constructor
  · rintro ⟨b, hb, heb⟩
    rw [successorEdges_bot, Finset.mem_singleton] at heb
    exact heb ▸ hb
  · intro he
    exact ⟨e, he, self_mem_successorEdges ⊥ e⟩

/-- Edge weight on `K_4 = ⊤` assigning `1` to hub-incident edges and `1 / 100` to leaf edges. -/
noncomputable def k4Weight : (⊤ : SimpleGraph (Fin 4)).edgeSet → ℝ := fun e ↦
  if (0 : Fin 4) ∈ (e : Sym2 (Fin 4)) then (1 : ℝ) else (1 / 100 : ℝ)

private lemma k4_disassemblyCost_eq (Q : Finset (Fin 4)) :
    disassemblyCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight Q =
      (if (0 : Fin 4) ∈ Q ↔ (1 : Fin 4) ∉ Q then (1 : ℝ) else 0) +
      ((if (0 : Fin 4) ∈ Q ↔ (2 : Fin 4) ∉ Q then (1 : ℝ) else 0) +
      ((if (0 : Fin 4) ∈ Q ↔ (3 : Fin 4) ∉ Q then (1 : ℝ) else 0) +
      ((if (1 : Fin 4) ∈ Q ↔ (2 : Fin 4) ∉ Q then (1 / 100 : ℝ) else 0) +
      ((if (1 : Fin 4) ∈ Q ↔ (3 : Fin 4) ∉ Q then (1 / 100 : ℝ) else 0) +
       (if (2 : Fin 4) ∈ Q ↔ (3 : Fin 4) ∉ Q then (1 / 100 : ℝ) else 0))))) := by
  let mk4 (u v : Fin 4) (h : u ≠ v) : (⊤ : SimpleGraph (Fin 4)).edgeSet :=
    ⟨s(u, v), (⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mpr h⟩
  let e01 := mk4 0 1 (by decide)
  let e02 := mk4 0 2 (by decide)
  let e03 := mk4 0 3 (by decide)
  let e12 := mk4 1 2 (by decide)
  let e13 := mk4 1 3 (by decide)
  let e23 := mk4 2 3 (by decide)
  have huniv : (Finset.univ : Finset ((⊤ : SimpleGraph (Fin 4)).edgeSet)) =
      {e01, e02, e03, e12, e13, e23} := by
    ext ⟨es, hes⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    induction es using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := (⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mp hes
      have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first
        | exact False.elim (hne rfl)
        | simp [e01, e02, e03, e12, e13, e23, mk4, Sym2.eq_swap]
  have hmem (u v : Fin 4) (h : u ≠ v) :
      mk4 u v h ∈ boundaryEdges (⊤ : SimpleGraph (Fin 4)) Q ↔ (u ∈ Q ↔ v ∉ Q) := by
    rw [mem_boundaryEdges_iff]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb]
    · intro hiff
      by_cases hu : u ∈ Q
      · exact ⟨u, v, rfl, hu, hiff.mp hu⟩
      · exact ⟨v, u, Sym2.eq_swap, not_not.mp fun hvn ↦ hu (hiff.mpr hvn), hu⟩
  have hfilt : boundaryEdges (⊤ : SimpleGraph (Fin 4)) Q =
      Finset.univ.filter (· ∈ boundaryEdges (⊤ : SimpleGraph (Fin 4)) Q) := by
    ext e; simp
  rw [disassemblyCost_def, disassemblyEdges_bot_eq_boundaryEdges, hfilt, Finset.sum_filter,
    huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [e01, e02, e03, e12, e13, e23, hmem]
  simp only [k4Weight, mk4,
    show (0 : Fin 4) ∈ s(0, 1) by decide, show (0 : Fin 4) ∈ s(0, 2) by decide,
    show (0 : Fin 4) ∈ s(0, 3) by decide, show (0 : Fin 4) ∉ s(1, 2) by decide,
    show (0 : Fin 4) ∉ s(1, 3) by decide, show (0 : Fin 4) ∉ s(2, 3) by decide,
    ↓reduceIte]

/-- Extreme connected-support witness on `K_4 = ⊤` with strictly positive `k4Weight`:
`k4ThirdVec` is an extreme point of `LPM` whose entire support is connected and contains the
minimal 3-LRU cycle `k13Cycle`, yet every split strictly increases `lpmObj`. -/
theorem k4_all_splits_increase_cost :
    let ell : Fin 4 → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let lam : Finset (Fin 4) → ℝ := fun Q ↦ (Q.card : ℝ)
    IsAdditiveFailureRate lam ∧ IsFailureRateFn lam ∧ (∀ e, 0 < k4Weight e) ∧
      (∀ v, 0 < ell v) ∧
      ∀ (i : Fin 3) (b : Bool),
        let j := if b then cycNext i else cycPrev i
        let x' : Finset (Fin 4) → ℝ := fun Q ↦
          if Q = k13Cycle i then 0
          else if Q = k13Cycle i ∩ k13Cycle j then k4ThirdVec (k13Cycle i ∩ k13Cycle j) +
            k4ThirdVec (k13Cycle i)
          else if Q = k13Cycle i \ k13Cycle j then k4ThirdVec (k13Cycle i \ k13Cycle j) +
            k4ThirdVec (k13Cycle i)
          else k4ThirdVec Q
        disassemblyCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight (k13Cycle i) <
          disassemblyCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight (k13Cycle i ∩ k13Cycle j) ∧
        IsLPMFeasible x' ∧
        lpmObj (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight ell lam k4ThirdVec <
          lpmObj (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight ell lam x' := by
  intro ell lam
  have hadd : IsAdditiveFailureRate lam := fun Q ↦ by simp [lam]
  have hlam : IsFailureRateFn lam := hadd.isFailureRateFn (fun v ↦ by simp [lam])
  have hwpos : ∀ e, 0 < k4Weight e := fun e ↦ by
    simp only [k4Weight]; split_ifs <;> norm_num
  refine ⟨hadd, hlam, hwpos, fun _ ↦ by norm_num, fun i b ↦ ?_⟩
  let j := if b then cycNext i else cycPrev i
  let A := k13Cycle i ∩ k13Cycle j
  let B := k13Cycle i \ k13Cycle j
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
  have hAB_union : A ∪ B = k13Cycle i := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hA_ne : A ≠ k13Cycle i := fun h ↦ by fin_cases i <;> cases b <;> revert h <;> decide
  have hB_ne : B ≠ k13Cycle i := fun h ↦ by fin_cases i <;> cases b <;> revert h <;> decide
  have hAB_ne : A ≠ B := fun h ↦ by fin_cases i <;> cases b <;> revert h <;> decide
  have hA_nonempty : A.Nonempty := by fin_cases i <;> cases b <;> decide
  have hB_nonempty : B.Nonempty := by fin_cases i <;> cases b <;> decide
  have hQi_val : k4ThirdVec (k13Cycle i) = 1 / 3 := by
    fin_cases i <;> simp [k13Cycle, k4ThirdVec]
  obtain ⟨hx'_feas, hobj_eq⟩ :=
    lpm_split_identity (D := (⊥ : Digraph (⊤ : SimpleGraph (Fin 4)).edgeSet))
      (w := k4Weight) (ell := ell) (lam := lam) k4ThirdVec_mem_extremePoints_lpm.1.1
      hA_nonempty hB_nonempty hA_ne hB_ne hAB_ne hAB_disj hAB_union
  have hQ_cases : k13Cycle i = {0, 1, 2} ∨ k13Cycle i = {0, 2, 3} ∨
      k13Cycle i = {0, 1, 3} := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hA_cases : A = {0, 1} ∨ A = {0, 2} ∨ A = {0, 3} := by
    fin_cases i <;> cases b <;> first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (by decide))
  have hB_cases : B = {1} ∨ B = {2} ∨ B = {3} := by
    fin_cases i <;> cases b <;> first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (by decide))
  have hgQ : disassemblyCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight (k13Cycle i) = 102 / 100 := by
    rw [k4_disassemblyCost_eq]
    rcases hQ_cases with h | h | h <;>
      rw [h] <;> simp [Finset.mem_insert, Finset.mem_singleton] <;> norm_num
  have hgA : disassemblyCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight A = 202 / 100 := by
    rw [k4_disassemblyCost_eq]
    rcases hA_cases with h | h | h <;>
      rw [h] <;> simp [Finset.mem_insert, Finset.mem_singleton] <;> norm_num
  have hgB : disassemblyCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight B = 102 / 100 := by
    rw [k4_disassemblyCost_eq]
    rcases hB_cases with h | h | h <;>
      rw [h] <;> simp [Finset.mem_singleton] <;> norm_num
  have hcQ : lruCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight ell lam (k13Cycle i) = 396 / 100 := by
    rw [lruCost_def, hgQ]
    have hc : (k13Cycle i).card = 3 := by fin_cases i <;> decide
    simp only [lam, ell, hc, Finset.sum_const, nsmul_eq_mul]
    norm_num
  have hcA : lruCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight ell lam A = 444 / 100 := by
    rw [lruCost_def, hgA]
    have hc : A.card = 2 := by fin_cases i <;> cases b <;> decide
    simp only [lam, ell, hc, Finset.sum_const, nsmul_eq_mul]
    norm_num
  have hcB : lruCost (⊤ : SimpleGraph (Fin 4)) ⊥ k4Weight ell lam B = 112 / 100 := by
    rw [lruCost_def, hgB]
    have hc : B.card = 1 := by fin_cases i <;> cases b <;> decide
    simp only [lam, ell, hc, Finset.sum_const, nsmul_eq_mul]
    norm_num
  refine ⟨by linarith, hx'_feas, ?_⟩
  rw [hobj_eq, hcQ, hcA, hcB, hQi_val]
  linarith

/-- Fractional vector on `k13Graph` where both `k13Cycle` and `k13Cycle 0 ∩ k13Cycle 1 = {0, 2}`
have positive weight, witnessing that overwriting rather than adding split weights breaks
`IsLPMFeasible`. -/
noncomputable def k13OverlapVec : Finset (Fin 4) → ℝ := fun Q ↦
  if Q = {0, 1, 2} ∨ Q = {0, 2, 3} ∨ Q = {0, 1, 3} ∨ Q = {0, 2} ∨ Q = {2} then (1 / 4 : ℝ)
  else if Q = {1} ∨ Q = {3} then (1 / 2 : ℝ)
  else 0

/-- Overwriting `k13Cycle 0 ∩ k13Cycle 1` and `k13Cycle 0 \ k13Cycle 1` with
`k13OverlapVec (k13Cycle 0)` instead of adding `k13OverlapVec (k13Cycle 0)` violates
`IsLPMFeasible`. -/
theorem k13_overwrite_split_infeasible :
    IsLPMFeasible k13OverlapVec ∧ (∀ i : Fin 3, k13Cycle i ∈ lpmSupport k13OverlapVec) ∧
      k13Cycle 0 ∩ k13Cycle 1 ∈ lpmSupport k13OverlapVec ∧
      ¬ IsLPMFeasible (fun Q : Finset (Fin 4) ↦
        if Q = k13Cycle 0 then 0
        else if Q = k13Cycle 0 ∩ k13Cycle 1 then k13OverlapVec (k13Cycle 0)
        else if Q = k13Cycle 0 \ k13Cycle 1 then k13OverlapVec (k13Cycle 0)
        else k13OverlapVec Q) := by
  let S : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 2, 3}, {0, 1, 3}, {0, 2}, {1}, {2}, {3}}
  have sum_S (f : Finset (Fin 4) → ℝ) :
      ∑ Q ∈ S, f Q = f {0, 1, 2} + (f {0, 2, 3} + (f {0, 1, 3} + (f {0, 2} +
        (f {1} + (f {2} + f {3}))))) := by
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hk012 : k13OverlapVec {0, 1, 2} = 1 / 4 := by
    unfold k13OverlapVec; split_ifs with h <;> first | rfl | exact absurd (by decide) h
  have hk023 : k13OverlapVec {0, 2, 3} = 1 / 4 := by
    unfold k13OverlapVec; split_ifs with h <;> first | rfl | exact absurd (by decide) h
  have hk013 : k13OverlapVec {0, 1, 3} = 1 / 4 := by
    unfold k13OverlapVec; split_ifs with h <;> first | rfl | exact absurd (by decide) h
  have hk02 : k13OverlapVec {0, 2} = 1 / 4 := by
    unfold k13OverlapVec; split_ifs with h <;> first | rfl | exact absurd (by decide) h
  have hk2 : k13OverlapVec {2} = 1 / 4 := by
    unfold k13OverlapVec; split_ifs with h <;> first | rfl | exact absurd (by decide) h
  have hk1 : k13OverlapVec {1} = 1 / 2 := by
    unfold k13OverlapVec; split_ifs with h1 h2
    · exact absurd h1 (by decide)
    · rfl
    · exact absurd (by decide) h2
  have hk3 : k13OverlapVec {3} = 1 / 2 := by
    unfold k13OverlapVec; split_ifs with h1 h2
    · exact absurd h1 (by decide)
    · rfl
    · exact absurd (by decide) h2
  have hfeas : IsLPMFeasible k13OverlapVec := by
    rw [isLPMFeasible_iff]
    refine ⟨fun v ↦ ?_, fun Q ↦ ?_⟩
    · have hsub : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin 4))),
          Q ∉ S → (if v ∈ Q then k13OverlapVec Q else 0) = 0 := fun Q _ hQ ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
        simp [k13OverlapVec, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1,
          hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ S) hsub, sum_S]
      have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [hk012, hk023, hk013, hk02, hk1, hk2, hk3, Finset.mem_insert, Finset.mem_singleton] <;>
        norm_num
    · simp only [k13OverlapVec]; split_ifs <;> norm_num
  refine ⟨hfeas, fun i ↦ ?_, ?_, fun hbad ↦ ?_⟩
  · rw [mem_lpmSupport_iff]
    fin_cases i
    · change k13OverlapVec {0, 1, 2} > 0; rw [hk012]; norm_num
    · change k13OverlapVec {0, 2, 3} > 0; rw [hk023]; norm_num
    · change k13OverlapVec {0, 1, 3} > 0; rw [hk013]; norm_num
  · rw [mem_lpmSupport_iff]
    have h01 : k13Cycle 0 ∩ k13Cycle 1 = {0, 2} := by decide
    rw [h01, hk02]; norm_num
  · let xbad : Finset (Fin 4) → ℝ := fun Q ↦
      if Q = k13Cycle 0 then 0
      else if Q = k13Cycle 0 ∩ k13Cycle 1 then k13OverlapVec (k13Cycle 0)
      else if Q = k13Cycle 0 \ k13Cycle 1 then k13OverlapVec (k13Cycle 0)
      else k13OverlapVec Q
    have hc0 : k13Cycle 0 = {0, 1, 2} := rfl
    have hc01 : k13Cycle 0 ∩ k13Cycle 1 = {0, 2} := by decide
    have hc01d : k13Cycle 0 \ k13Cycle 1 = {1} := by decide
    have hrow1 := hbad.1 1
    have hsub : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin 4))),
        Q ∉ S → (if (1 : Fin 4) ∈ Q then xbad Q else 0) = 0 := fun Q _ hQ ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
      have hx0 : k13OverlapVec Q = 0 := by
        simp [k13OverlapVec, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1,
          hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2]
      dsimp only [xbad]
      rw [hc01, hc01d, hc0]
      simp only [hQ.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hx0, ↓reduceIte, ite_self]
    rw [← Finset.sum_subset (Finset.subset_univ S) hsub, sum_S] at hrow1
    dsimp only [xbad] at hrow1
    rw [hc01, hc01d, hc0] at hrow1
    simp only [show (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
      show (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) by decide,
      show (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide,
      show (1 : Fin 4) ∉ ({0, 2} : Finset (Fin 4)) by decide,
      show (1 : Fin 4) ∈ ({1} : Finset (Fin 4)) by decide,
      show (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) by decide,
      show (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {1} by decide,
      show ({1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({1} : Finset (Fin 4)) ≠ {0, 2} by decide,
      ↓reduceIte, hk012, hk013] at hrow1
    norm_num at hrow1

end K13Counterexample

/-! ### Minimal `n = 4` counterexample (`K_{1,4}`) for Lemma 5 (`main4.tex:1691, 1774`) -/

section K14Counterexample

/-- Star graph `K_{1,4}` on `Fin 5` centered at `0`. -/
def k14Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelK14GraphAdj : DecidableRel k14Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0)))

/-- 4-LRU cycle on `K_{1,4}` sharing hub `0`: `{0,1,2}`, `{0,2,3}`, `{0,3,4}`, `{0,1,4}`. -/
def k14Cycle : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {0, 2, 3}
  | 2 => {0, 3, 4}
  | 3 => {0, 1, 4}

/-- `k14Cycle` is an `IsLRUCycle` on `k14Graph`. -/
theorem isLRUCycle_k14Cycle : IsLRUCycle k14Graph k14Cycle := by
  have hconn : ∀ i : Fin 4, (k14Graph.induce (k14Cycle i : Set (Fin 5))).Connected := by
    intro i
    have h0 : (0 : Fin 5) ∈ k14Cycle i := by fin_cases i <;> decide
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨0, h0⟩⟩ }
    have r0 : ∀ x (hx : x ∈ k14Cycle i),
        (k14Graph.induce (k14Cycle i : Set (Fin 5))).Reachable ⟨0, h0⟩ ⟨x, hx⟩ := by
      intro x _
      by_cases hx0 : x = 0
      · subst hx0; exact .refl _
      · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hx0 h.symm, Or.inl rfl⟩
    exact (r0 u hu).symm.trans (r0 v hv)
  refine ⟨by omega, fun a b hab ↦ ?_, hconn, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide

private lemma k14_no_three_cycle :
    ∀ (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
      ¬ (((k14Cycle a ∩ k14Cycle b) \ (k14Cycle b ∩ k14Cycle c)).Nonempty ∧
         ((k14Cycle b ∩ k14Cycle c) \ (k14Cycle a ∩ k14Cycle b)).Nonempty ∧
         ((k14Cycle b ∩ k14Cycle c) \ (k14Cycle c ∩ k14Cycle a)).Nonempty ∧
         ((k14Cycle c ∩ k14Cycle a) \ (k14Cycle b ∩ k14Cycle c)).Nonempty ∧
         ((k14Cycle c ∩ k14Cycle a) \ (k14Cycle a ∩ k14Cycle b)).Nonempty ∧
         ((k14Cycle a ∩ k14Cycle b) \ (k14Cycle c ∩ k14Cycle a)).Nonempty) := by
  decide

/-- No 3-element subset of `Set.range k14Cycle` forms an `IsLRUCycle`, so `n = 4` is strictly
minimal among cycles supported in `Set.range k14Cycle`. -/
theorem k14Cycle_minimal :
    ¬ ∃ (m : ℕ) (P : Fin m → Finset (Fin 5)),
      m < 4 ∧ IsLRUCycle k14Graph P ∧ ∀ r : Fin m, P r ∈ Set.range k14Cycle := by
  rintro ⟨m, P, hm4, hP, hrange⟩
  have hm3 : m = 3 := by have := hP.three_le; omega
  subst hm3
  obtain ⟨a, ha⟩ := hrange 0
  obtain ⟨b, hb⟩ := hrange 1
  obtain ⟨c, hc⟩ := hrange 2
  have hab : a ≠ b := fun h ↦ by
    have : P 0 = P 1 := ha.symm.trans (h ▸ hb)
    exact (by decide : (0 : Fin 3) ≠ 1) (hP.injective this)
  have hac : a ≠ c := fun h ↦ by
    have : P 0 = P 2 := ha.symm.trans (h ▸ hc)
    exact (by decide : (0 : Fin 3) ≠ 2) (hP.injective this)
  have hbc : b ≠ c := fun h ↦ by
    have : P 1 = P 2 := hb.symm.trans (h ▸ hc)
    exact (by decide : (1 : Fin 3) ≠ 2) (hP.injective this)
  have hn0 : cycNext (0 : Fin 3) = 1 := by simp
  have hn1 : cycNext (1 : Fin 3) = 2 := by simp
  have hn2 : cycNext (2 : Fin 3) = 0 := by simp
  refine k14_no_three_cycle a b c hab hac hbc ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ha, hb, hc, hn0] using hP.sdiff_next_nonempty 0
  · simpa [ha, hb, hc, hn0] using hP.sdiff_prev_nonempty 0
  · simpa [ha, hb, hc, hn1] using hP.sdiff_next_nonempty 1
  · simpa [ha, hb, hc, hn1] using hP.sdiff_prev_nonempty 1
  · simpa [ha, hb, hc, hn2] using hP.sdiff_next_nonempty 2
  · simpa [ha, hb, hc, hn2] using hP.sdiff_prev_nonempty 2

/-- Even at minimal cycle length `n = 4`, hub `0` belongs to the triple intersection
`k14Cycle (cycPrev 0) ∩ k14Cycle 0 ∩ k14Cycle (cycNext 0)`. -/
theorem k14_triple_inter_nonempty :
    (k14Cycle (cycPrev 0) ∩ k14Cycle 0 ∩ k14Cycle (cycNext 0)).Nonempty :=
  ⟨0, by decide⟩

private lemma k14_boundary_bot {Q : Finset (Fin 5)} {u v : Fin 5}
    (hadj : k14Graph.Adj u v) (hu : u ∈ Q) (hv : v ∉ Q) :
    ⟨s(u, v), k14Graph.mem_edgeSet.mpr hadj⟩ ∈
      disassemblyEdges k14Graph (⊥ : Digraph k14Graph.edgeSet) Q :=
  boundaryEdges_subset_disassemblyEdges k14Graph ⊥ Q
    (mem_boundaryEdges_iff.mpr ⟨u, v, rfl, hu, hv⟩)

private lemma k14_not_mem_disassembly_bot {Q : Finset (Fin 5)} {u v : Fin 5}
    (hadj : k14Graph.Adj u v) (hsame : (u ∈ Q ↔ v ∈ Q)) :
    ⟨s(u, v), k14Graph.mem_edgeSet.mpr hadj⟩ ∉
      disassemblyEdges k14Graph (⊥ : Digraph k14Graph.edgeSet) Q := by
  intro hmem
  rw [mem_disassemblyEdges_iff] at hmem
  obtain ⟨b, hb, heb⟩ := hmem
  rw [successorEdges_bot, Finset.mem_singleton] at heb
  subst heb
  obtain ⟨x, y, hxy, hx, hy⟩ := mem_boundaryEdges_iff.mp hb
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hy (hsame.mp hx)
  · exact hy (hsame.mpr hx)

/-- At minimal cycle length `n = 4` on `k14Graph`, both intersection relative-disassembly
inclusions fail for `k14Cycle`. -/
theorem k14_removal_path_fails :
    ¬ (disassemblyEdges k14Graph (⊥ : Digraph k14Graph.edgeSet) (k14Cycle 0 ∩ k14Cycle 1) \
          extraDisassemblyEdges k14Graph ⊥ (k14Cycle 0 ∩ k14Cycle 1) (k14Cycle 0) ⊆
        disassemblyEdges k14Graph ⊥ (k14Cycle 0) \
          extraDisassemblyEdges k14Graph ⊥ (k14Cycle 0 ∩ k14Cycle 3) (k14Cycle 3)) ∧
      ¬ (disassemblyEdges k14Graph (⊥ : Digraph k14Graph.edgeSet) (k14Cycle 0 ∩ k14Cycle 3) \
          extraDisassemblyEdges k14Graph ⊥ (k14Cycle 0 ∩ k14Cycle 3) (k14Cycle 0) ⊆
        disassemblyEdges k14Graph ⊥ (k14Cycle 0) \
          extraDisassemblyEdges k14Graph ⊥ (k14Cycle 0 ∩ k14Cycle 1) (k14Cycle 1)) := by
  have a04 : k14Graph.Adj 0 4 := ⟨by decide, Or.inl rfl⟩
  have a03 : k14Graph.Adj 0 3 := ⟨by decide, Or.inl rfl⟩
  let e04 : k14Graph.edgeSet := ⟨s(0, 4), k14Graph.mem_edgeSet.mpr a04⟩
  let e03 : k14Graph.edgeSet := ⟨s(0, 3), k14Graph.mem_edgeSet.mpr a03⟩
  constructor
  · intro hsub
    have hlhs : e04 ∈
        disassemblyEdges k14Graph ⊥ (k14Cycle 0 ∩ k14Cycle 1) \
          extraDisassemblyEdges k14Graph ⊥ (k14Cycle 0 ∩ k14Cycle 1) (k14Cycle 0) := by
      refine Finset.mem_sdiff.mpr ⟨k14_boundary_bot a04 (by decide) (by decide), ?_⟩
      rw [mem_extraDisassemblyEdges_iff, not_and_or]
      exact Or.inr (not_not.mpr (k14_boundary_bot a04 (by decide) (by decide)))
    have hrhs := Finset.mem_sdiff.mp (hsub hlhs)
    apply hrhs.2
    rw [mem_extraDisassemblyEdges_iff]
    exact ⟨k14_boundary_bot a04 (by decide) (by decide),
      k14_not_mem_disassembly_bot a04 (by decide)⟩
  · intro hsub
    have hlhs : e03 ∈
        disassemblyEdges k14Graph ⊥ (k14Cycle 0 ∩ k14Cycle 3) \
          extraDisassemblyEdges k14Graph ⊥ (k14Cycle 0 ∩ k14Cycle 3) (k14Cycle 0) := by
      refine Finset.mem_sdiff.mpr ⟨k14_boundary_bot a03 (by decide) (by decide), ?_⟩
      rw [mem_extraDisassemblyEdges_iff, not_and_or]
      exact Or.inr (not_not.mpr (k14_boundary_bot a03 (by decide) (by decide)))
    have hrhs := Finset.mem_sdiff.mp (hsub hlhs)
    apply hrhs.2
    rw [mem_extraDisassemblyEdges_iff]
    exact ⟨k14_boundary_bot a03 (by decide) (by decide),
      k14_not_mem_disassembly_bot a03 (by decide)⟩

end K14Counterexample

/-! ### Example 1 (`main4.tex:880`) and Appendix C (`main4.tex:1667`) errata -/

section ExampleAndCoverErrata

/-- On `(ex1Graph, ex1Prec)`, edge `ex1E_2_12` does not belong to
`extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 1) (ex1Cycle 1)` (which equals
`{ex1E_2_13}` rather than `{ex1E_2_12, ex1E_2_13}`). -/
theorem ex1_extraDisassembly_erratum :
    ex1E_2_12 ∉
        extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 1) (ex1Cycle 1) ∧
      extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 1) (ex1Cycle 1) ≠
        {ex1E_2_12, ex1E_2_13} := by
  have h12_in : ex1E_2_12 ∈ disassemblyEdges ex1Graph ex1Prec (ex1Cycle 1) := by
    rw [disassemblyEdges_ex1_Qnext]
    simp
  have h13_extra : ex1E_2_13 ∈
      extraDisassemblyEdges ex1Graph ex1Prec (ex1Cycle 0 ∩ ex1Cycle 1) (ex1Cycle 1) := by
    rw [extraDisassemblyEdges_ex1_inter_next_right]
    exact Finset.mem_singleton_self _
  have hne : ex1E_2_12 ≠ ex1E_2_13 := fun h ↦ by
    rw [← h, mem_extraDisassemblyEdges_iff] at h13_extra
    exact h13_extra.2 h12_in
  rw [extraDisassemblyEdges_ex1_inter_next_right, Finset.mem_singleton]
  refine ⟨hne, fun h ↦ ?_⟩
  have hmem : ex1E_2_12 ∈ ({ex1E_2_13} : Finset ex1Graph.edgeSet) :=
    h ▸ Finset.mem_insert_self _ _
  exact hne (Finset.mem_singleton.mp hmem)

/-- Restricting failure-set disjointness to pairs with `Q.failureSet ≠ Q'.failureSet` alongside
`Q.replacementSet.Nonempty` permits both distinct covering LRUs sharing an identical nonempty
failure set and covering LRUs with `Q.failureSet = ∅`, violating `IsCoverLRUDesign`. -/
theorem coverLRU_literal_fails_partition :
    (∃ S_dup : Finset (CoverLRU (Fin 2)),
      (∀ Q ∈ S_dup, Q.replacementSet.Nonempty) ∧
      (∀ Q ∈ S_dup, ∀ Q' ∈ S_dup,
        Q.failureSet ≠ Q'.failureSet → Disjoint Q.failureSet Q'.failureSet) ∧
      S_dup.biUnion CoverLRU.failureSet = Finset.univ ∧
      ¬ IsCoverLRUDesign S_dup) ∧
    (∃ S_emp : Finset (CoverLRU (Fin 2)),
      (∀ Q ∈ S_emp, Q.replacementSet.Nonempty) ∧
      (∀ Q ∈ S_emp, ∀ Q' ∈ S_emp,
        Q.failureSet ≠ Q'.failureSet → Disjoint Q.failureSet Q'.failureSet) ∧
      S_emp.biUnion CoverLRU.failureSet = Finset.univ ∧
      ¬ IsCoverLRUDesign S_emp) := by
  let q0 : CoverLRU (Fin 2) := ⟨{0}, {0}, Finset.Subset.refl _⟩
  let q01 : CoverLRU (Fin 2) := ⟨{0, 1}, {0}, by intro x hx; simp_all⟩
  let q1 : CoverLRU (Fin 2) := ⟨{1}, {1}, Finset.Subset.refl _⟩
  let qe : CoverLRU (Fin 2) := ⟨{0}, ∅, Finset.empty_subset _⟩
  let qall : CoverLRU (Fin 2) := ⟨{0, 1}, {0, 1}, Finset.Subset.refl _⟩
  refine ⟨⟨{q0, q01, q1}, ?_, ?_, ?_, ?_⟩, ⟨{qe, qall}, ?_, ?_, ?_, ?_⟩⟩
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl <;> simp [q0, q01, q1]
  · intro Q hQ Q' hQ' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ hQ'
    rcases hQ with rfl | rfl | rfl <;> rcases hQ' with rfl | rfl | rfl <;>
      simp_all [q0, q01, q1]
  · ext v
    fin_cases v <;>
      simp [Finset.mem_insert, Finset.mem_singleton, q0, q01, q1]
  · intro hdes
    have hne : q0 ≠ q01 := fun h ↦ by
      have hr := congrArg CoverLRU.replacementSet h
      simp only [q0, q01] at hr
      exact absurd hr (by decide)
    have hdisj := hdes.2.1 (by simp) (by simp) hne
    have h0 : (0 : Fin 2) ∈ q0.failureSet := by simp [q0]
    exact Finset.disjoint_left.mp hdisj h0 (by simp [q01])
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl <;> simp [qe, qall]
  · intro Q hQ Q' hQ' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ hQ'
    rcases hQ with rfl | rfl <;> rcases hQ' with rfl | rfl <;>
      simp_all [qe, qall]
  · ext v
    fin_cases v <;>
      simp [Finset.mem_insert, Finset.mem_singleton, qe, qall]
  · intro hdes
    exact (hdes.1 qe (by simp)).ne_empty rfl

end ExampleAndCoverErrata

end Papers.arxiv_2308_03388
