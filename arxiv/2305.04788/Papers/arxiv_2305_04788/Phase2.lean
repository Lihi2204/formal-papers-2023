module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Jugal Garg, Kurt Mehlhorn, Ruta Mehta, "Fair and Efficient Allocation of Indivisible Chores
   with Surplus", arXiv:2305.04788, https://arxiv.org/abs/2305.04788. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2305_04788.Phase1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Phase 2 of Algorithm 1 (`fairAndEfficient`) and Observations 3–6

This module formalizes Phase 2 of Algorithm 1 (`\label{existence-alg}`, `main.tex:342-364`)
together with Observations 3–6 (`\label{complete-aloc}`, `main.tex:406-438`) of *Fair and
Efficient Allocation of Indivisible Chores
with Surplus* (`arXiv:2305.04788`), including the counterexample witness showing that the
literal strict inequality `< 1 - ε` in Observation 6 fails when Step 2 uses `> 1 - ε`.

## Main definitions

* `Papers.arxiv_2305_04788.phase2`: BFS tree-rounding phase on the acyclic post-Phase-1
  payment graph.
* `Papers.arxiv_2305_04788.surplusCount`: number of copied (surplus) chores in a bundle
  family `Y : Fin n → Finset (Fin m)`.

## Main results

* `Papers.arxiv_2305_04788.phase2_master_spec`: combined Phase 2 specification (neighbor
  inclusion plus Observations 3–6).
* `Papers.arxiv_2305_04788.phase2_complete_alloc`: Observation 3.
* `Papers.arxiv_2305_04788.phase2_surplus_le`: Observation 4.
* `Papers.arxiv_2305_04788.phase2_payment_ge`: Observation 5.
* `Papers.arxiv_2305_04788.phase2_exists_erase_payment_le`: Observation 6
  with the sharp weak inequality `p(Y_i \ {c}) ≤ 1 - ε`.
* `Papers.arxiv_2305_04788.phase2_strict_upper_counterexample`: counterexample witness for
  literal strict `< 1 - ε` in Observation 6.
-/

public section

namespace Papers.arxiv_2305_04788

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Rooting an acyclic bipartite payment graph -/

/-- Root agent of a connected component `C` of `paymentGraph y` (minimum agent index in `C`,
when every chore has at least one neighbor so every component contains an agent). -/
private noncomputable def compRootOfComp {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    (C : (paymentGraph y).ConnectedComponent) : Fin n := by
  classical
  let G := paymentGraph y
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ G.connectedComponentMk (Sum.inl i) = C
  have hS : S.Nonempty := by
    obtain ⟨v, hv⟩ := C.exists_rep
    cases v with
    | inl i => exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    | inr c =>
      obtain ⟨i, hi⟩ := hcov c
      have hadj : G.Adj (Sum.inl i) (Sum.inr c) :=
        (paymentGraph_adj_inl_inr y i c).mpr (mem_choreNeighbors.mp hi)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hv⟩⟩
  exact S.min' hS

/-- Canonical root agent of the connected component containing vertex `v`. -/
private noncomputable def compRoot {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (v : Fin n ⊕ Fin m) : Fin n :=
  compRootOfComp hcov ((paymentGraph y).connectedComponentMk v)

private lemma compRootOfComp_mem {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    (C : (paymentGraph y).ConnectedComponent) :
    (paymentGraph y).connectedComponentMk (Sum.inl (compRootOfComp hcov C)) = C := by
  classical
  dsimp only [compRootOfComp]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun i : Fin n ↦ (paymentGraph y).connectedComponentMk (Sum.inl i) = C)
    _)).2

private lemma compRoot_reachable {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (v : Fin n ⊕ Fin m) :
    (paymentGraph y).Reachable (Sum.inl (compRoot hcov v)) v :=
  SimpleGraph.ConnectedComponent.eq.mp (compRootOfComp_mem hcov _)

private lemma compRoot_eq_of_adj {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    {u v : Fin n ⊕ Fin m} (hadj : (paymentGraph y).Adj u v) :
    compRoot hcov u = compRoot hcov v :=
  congrArg (compRootOfComp hcov) (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)

private lemma compRoot_idempotent {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (v : Fin n ⊕ Fin m) :
    compRoot hcov (Sum.inl (compRoot hcov v)) = compRoot hcov v :=
  congrArg (compRootOfComp hcov) (compRootOfComp_mem hcov _)

/-- Unique simple path from `Sum.inl (compRoot hcov v)` to `v`. -/
private noncomputable def rootPath {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    (v : Fin n ⊕ Fin m) : (paymentGraph y).Path (Sum.inl (compRoot hcov v)) v := by
  classical
  have hex := (compRoot_reachable hcov v).exists_isPath
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- Tree depth of vertex `v` from its component root. -/
private noncomputable def treeDepth {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (v : Fin n ⊕ Fin m) : ℕ :=
  (rootPath hcov v).1.length

private lemma walk_adj_penultimate {V : Type*} {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hne : ¬ q.Nil) : G.Adj q.penultimate v :=
  q.toSubgraph.adj_sub (q.toSubgraph_adj_penultimate hne)

/-- Generic edge-relation lemma for two paths from the same root `r` in an acyclic graph. -/
private lemma acyclic_paths_adj_aux {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {r u v : V} (pu : G.Path r u) (pv : G.Path r v) (hadj : G.Adj u v) :
    (pv.1.length = pu.1.length + 1 ∧ pv.1.penultimate = u) ∨
    (pu.1.length = pv.1.length + 1 ∧ pu.1.penultimate = v) := by
  by_cases hu_mem : u ∈ pv.1.support
  · left
    have hcat : pv.1 = pu.1.concat hadj := hacyc.path_concat pu.2 pv.2 hadj hu_mem
    exact ⟨by rw [hcat, SimpleGraph.Walk.length_concat],
      by rw [hcat, SimpleGraph.Walk.penultimate_concat]⟩
  · right
    have hv_mem : v ∈ pu.1.support :=
      hacyc.mem_support_of_ne_mem_support_of_adj_of_isPath pu.2 pv.2 hadj hu_mem
    have hcat : pu.1 = pv.1.concat hadj.symm := hacyc.path_concat pv.2 pu.2 hadj.symm hv_mem
    exact ⟨by rw [hcat, SimpleGraph.Walk.length_concat],
      by rw [hcat, SimpleGraph.Walk.penultimate_concat]⟩

private lemma acyclic_paths_adj_of_penultimate {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {r u v : V} (pu : G.Path r u) (pv : G.Path r v)
    (hadj : G.Adj u v) (hnotnil : ¬ pv.1.Nil) (hpen : pv.1.penultimate = u) :
    pv.1.length = pu.1.length + 1 := by
  have hu_mem : u ∈ pv.1.support := by
    rw [← hpen]
    exact List.mem_of_mem_dropLast (pv.1.penultimate_mem_dropLast_support hnotnil)
  have hcat : pv.1 = pu.1.concat hadj := hacyc.path_concat pu.2 pv.2 hadj hu_mem
  rw [hcat, SimpleGraph.Walk.length_concat]

/-- Transporting `rootPath hcov v` along `hroot : r = compRoot hcov v` preserves length and
penultimate vertex. -/
private lemma acyclic_edge_parent_child {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hacyc : (paymentGraph y).IsAcyclic)
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    {u v : Fin n ⊕ Fin m} (hadj : (paymentGraph y).Adj u v) :
    (treeDepth hcov v = treeDepth hcov u + 1 ∧ (rootPath hcov v).1.penultimate = u) ∨
    (treeDepth hcov u = treeDepth hcov v + 1 ∧ (rootPath hcov u).1.penultimate = v) := by
  have hroot : compRoot hcov u = compRoot hcov v := compRoot_eq_of_adj hcov hadj
  have hgen : ∀ (r₁ r₂ : Fin n) (h : r₁ = r₂)
      (pu : (paymentGraph y).Path (Sum.inl r₁) u)
      (pv : (paymentGraph y).Path (Sum.inl r₂) v),
      (pv.1.length = pu.1.length + 1 ∧ pv.1.penultimate = u) ∨
      (pu.1.length = pv.1.length + 1 ∧ pu.1.penultimate = v) := by
    rintro r₁ _ rfl pu pv
    exact acyclic_paths_adj_aux hacyc pu pv hadj
  exact hgen _ _ hroot (rootPath hcov u) (rootPath hcov v)

/-- Parent agent of chore `c` in the rooted forest `paymentGraph y`. -/
private noncomputable def parentAgent {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (c : Fin m) : Fin n :=
  match (rootPath hcov (Sum.inr c)).1.penultimate with
  | Sum.inl i => i
  | Sum.inr _ => compRoot hcov (Sum.inr c)

private lemma parentAgent_spec {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hacyc : (paymentGraph y).IsAcyclic)
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (c : Fin m) :
    (rootPath hcov (Sum.inr c)).1.penultimate = Sum.inl (parentAgent hcov c) ∧
    0 < y (parentAgent hcov c) c ∧
    treeDepth hcov (Sum.inr c) = treeDepth hcov (Sum.inl (parentAgent hcov c)) + 1 := by
  have hnotnil : ¬ (rootPath hcov (Sum.inr c)).1.Nil := fun hnil ↦
    Sum.inl_ne_inr (SimpleGraph.Walk.Nil.eq hnil)
  have hadj := walk_adj_penultimate (rootPath hcov (Sum.inr c)).1 hnotnil
  cases hpen : (rootPath hcov (Sum.inr c)).1.penultimate with
  | inr c' =>
    rw [hpen] at hadj
    exact False.elim (not_paymentGraph_adj_inr_inr y c' c hadj)
  | inl i =>
    have hpa : parentAgent hcov c = i := by simp [parentAgent, hpen]
    rw [hpa]
    have hadj' : (paymentGraph y).Adj (Sum.inl i) (Sum.inr c) := hpen ▸ hadj
    have hpos : 0 < y i c := (paymentGraph_adj_inl_inr y i c).mp hadj'
    refine ⟨rfl, hpos, ?_⟩
    have hroot : compRoot hcov (Sum.inl i) = compRoot hcov (Sum.inr c) :=
      compRoot_eq_of_adj hcov hadj'
    have hgen : ∀ (r₁ r₂ : Fin n) (h : r₁ = r₂)
        (pu : (paymentGraph y).Path (Sum.inl r₁) (Sum.inl i))
        (pv : (paymentGraph y).Path (Sum.inl r₂) (Sum.inr c)),
        ¬ pv.1.Nil → pv.1.penultimate = Sum.inl i → pv.1.length = pu.1.length + 1 := by
      rintro r₁ _ rfl pu pv hnn hp'
      exact acyclic_paths_adj_of_penultimate hacyc pu pv hadj' hnn hp'
    exact hgen _ _ hroot (rootPath hcov (Sum.inl i)) (rootPath hcov (Sum.inr c)) hnotnil hpen

/-- Parent chore of a non-root agent `i` (`i ≠ compRoot hcov (Sum.inl i)`). -/
private noncomputable def parentChore {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    (hm : 0 < m) (i : Fin n) : Fin m :=
  match (rootPath hcov (Sum.inl i)).1.penultimate with
  | Sum.inr c => c
  | Sum.inl _ => ⟨0, hm⟩

private lemma parentChore_spec {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hacyc : (paymentGraph y).IsAcyclic)
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    (hm : 0 < m) {i : Fin n} (hnonroot : i ≠ compRoot hcov (Sum.inl i)) :
    (rootPath hcov (Sum.inl i)).1.penultimate = Sum.inr (parentChore hcov hm i) ∧
    0 < y i (parentChore hcov hm i) ∧
    treeDepth hcov (Sum.inl i) = treeDepth hcov (Sum.inr (parentChore hcov hm i)) + 1 := by
  have hnotnil : ¬ (rootPath hcov (Sum.inl i)).1.Nil := fun hnil ↦
    hnonroot (Sum.inl.inj (SimpleGraph.Walk.Nil.eq hnil)).symm
  have hadj := walk_adj_penultimate (rootPath hcov (Sum.inl i)).1 hnotnil
  cases hpen : (rootPath hcov (Sum.inl i)).1.penultimate with
  | inl j =>
    rw [hpen] at hadj
    exact False.elim (not_paymentGraph_adj_inl_inl y j i hadj)
  | inr c =>
    have hpc : parentChore hcov hm i = c := by simp [parentChore, hpen]
    rw [hpc]
    have hadj' : (paymentGraph y).Adj (Sum.inr c) (Sum.inl i) := hpen ▸ hadj
    have hpos : 0 < y i c := (paymentGraph_adj_inr_inl y c i).mp hadj'
    refine ⟨rfl, hpos, ?_⟩
    have hroot : compRoot hcov (Sum.inr c) = compRoot hcov (Sum.inl i) :=
      compRoot_eq_of_adj hcov hadj'
    have hgen : ∀ (r₁ r₂ : Fin n) (h : r₁ = r₂)
        (pc : (paymentGraph y).Path (Sum.inl r₁) (Sum.inr c))
        (pi : (paymentGraph y).Path (Sum.inl r₂) (Sum.inl i)),
        ¬ pi.1.Nil → pi.1.penultimate = Sum.inr c → pi.1.length = pc.1.length + 1 := by
      rintro r₁ _ rfl pc pi hnn hp'
      exact acyclic_paths_adj_of_penultimate hacyc pc pi hadj' hnn hp'
    exact hgen _ _ hroot (rootPath hcov (Sum.inr c)) (rootPath hcov (Sum.inl i)) hnotnil hpen

private lemma treeDepth_root_eq_zero {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hacyc : (paymentGraph y).IsAcyclic)
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    {i : Fin n} (hroot : i = compRoot hcov (Sum.inl i)) :
    treeDepth hcov (Sum.inl i) = 0 := by
  have hgen : ∀ (r : Fin n) (h : i = r)
      (p : (paymentGraph y).Path (Sum.inl r) (Sum.inl i)), p.1.length = 0 := by
    rintro _ rfl p
    have heq := (hacyc.subsingleton_path (Sum.inl i) (Sum.inl i)).elim p
      ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩
    rw [heq]; rfl
  exact hgen _ hroot (rootPath hcov (Sum.inl i))

/-- Fundamental edge dichotomy in the rooted bipartite forest. -/
private lemma edge_parent_or_child {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hacyc : (paymentGraph y).IsAcyclic)
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    (hm : 0 < m) {i : Fin n} {c : Fin m} (hpos : 0 < y i c) :
    (parentAgent hcov c = i ∧ treeDepth hcov (Sum.inr c) = treeDepth hcov (Sum.inl i) + 1) ∨
    (i ≠ compRoot hcov (Sum.inl i) ∧ parentChore hcov hm i = c ∧
      treeDepth hcov (Sum.inl i) = treeDepth hcov (Sum.inr c) + 1) := by
  have hadj : (paymentGraph y).Adj (Sum.inl i) (Sum.inr c) :=
    (paymentGraph_adj_inl_inr y i c).mpr hpos
  rcases acyclic_edge_parent_child hacyc hcov hadj with ⟨hdep, hpen⟩ | ⟨hdep, hpen⟩
  · left
    exact ⟨by simp [parentAgent, hpen], hdep⟩
  · right
    have hnonroot : i ≠ compRoot hcov (Sum.inl i) := by
      intro heq
      have h0 := treeDepth_root_eq_zero hacyc hcov heq
      omega
    exact ⟨hnonroot, by simp [parentChore, hpen], hdep⟩

/-! ### Greedy children addition and Phase 2 BFS sweep -/

/-- Children chores of agent `i` in the rooted forest `paymentGraph y`. -/
private noncomputable def childrenChores {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (i : Fin n) : Finset (Fin m) := by
  classical
  exact (agentNeighbors y i).filter fun c ↦ parentAgent hcov c = i

/-- Greedily insert chores from list `L` into `S` as long as `bundlePayment p S < 1 - ε`
(`main.tex:352-356`). -/
private noncomputable def greedyAdd {m : ℕ} (p : Fin m → ℝ) (ε : ℝ) :
    List (Fin m) → Finset (Fin m) → Finset (Fin m)
  | [], S => S
  | c :: L, S => by
    classical
    exact if bundlePayment p S < 1 - ε then greedyAdd p ε L (insert c S) else S

private lemma greedyAdd_spec {m : ℕ} (p : Fin m → ℝ) (ε : ℝ) :
    ∀ (L : List (Fin m)) (S : Finset (Fin m)),
      L.Nodup → (∀ c ∈ L, c ∉ S) →
      let T := greedyAdd p ε L S
      S ⊆ T ∧
      T ⊆ S ∪ L.toFinset ∧
      (1 - ε ≤ bundlePayment p T ∨ T = S ∪ L.toFinset) ∧
      (T = S ∨ ∃ c ∈ T, bundlePayment p (T.erase c) < 1 - ε)
  | [], S, _, _ => by
    dsimp only [greedyAdd]
    exact ⟨Finset.Subset.refl S, by simp, Or.inr (by simp), Or.inl rfl⟩
  | c :: L, S, hnd, hdisj => by
    dsimp only [greedyAdd]
    have hnd_L : L.Nodup := (List.nodup_cons.mp hnd).2
    have hc_not_L : c ∉ L := (List.nodup_cons.mp hnd).1
    have hc_not_S : c ∉ S := hdisj c List.mem_cons_self
    have hdisj' : ∀ c' ∈ L, c' ∉ insert c S := by
      intro c' hc' hmem
      rcases Finset.mem_insert.mp hmem with rfl | hS
      · exact hc_not_L hc'
      · exact hdisj c' (List.mem_cons_of_mem c hc') hS
    split_ifs with hlt
    · have ih := greedyAdd_spec p ε L (insert c S) hnd_L hdisj'
      have hunion : insert c S ∪ L.toFinset = S ∪ (c :: L).toFinset := by
        ext x; simp
      refine ⟨(Finset.subset_insert c S).trans ih.1,
        ih.2.1.trans (by rw [hunion]), ?_, Or.inr ?_⟩
      · rcases ih.2.2.1 with hge | heq
        · exact Or.inl hge
        · exact Or.inr (heq.trans hunion)
      · rcases ih.2.2.2 with heq | hex
        · refine ⟨c, by rw [heq]; exact Finset.mem_insert_self c S, ?_⟩
          rw [heq, Finset.erase_insert hc_not_S]
          exact hlt
        · exact hex
    · exact ⟨Finset.Subset.refl S, Finset.subset_union_left, Or.inl (not_lt.mp hlt), Or.inl rfl⟩

/-- BFS ordering of all agents `Fin n` in non-decreasing order of `treeDepth`, breaking ties
by agent index `i ≤ j`. -/
private noncomputable def bfsAgents {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) : List (Fin n) := by
  classical
  exact (List.finRange n).mergeSort fun i j ↦
    decide (treeDepth hcov (Sum.inl i) < treeDepth hcov (Sum.inl j) ∨
      (treeDepth hcov (Sum.inl i) = treeDepth hcov (Sum.inl j) ∧ i ≤ j))

private lemma bfsAgents_perm {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) :
    (bfsAgents hcov).Perm (List.finRange n) := by
  classical
  exact List.mergeSort_perm _ _

private lemma bfsAgents_nodup {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) :
    (bfsAgents hcov).Nodup :=
  (bfsAgents_perm hcov).nodup_iff.mpr (List.nodup_finRange n)

private lemma mem_bfsAgents {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (i : Fin n) :
    i ∈ bfsAgents hcov :=
  (bfsAgents_perm hcov).mem_iff.mpr (List.mem_finRange i)

private lemma bfsAgents_pairwise_lex {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) :
    (bfsAgents hcov).Pairwise fun i j ↦
      treeDepth hcov (Sum.inl i) < treeDepth hcov (Sum.inl j) ∨
      (treeDepth hcov (Sum.inl i) = treeDepth hcov (Sum.inl j) ∧ i ≤ j) := by
  classical
  have hsorted := List.pairwise_mergeSort
    (le := fun i j : Fin n ↦
      decide (treeDepth hcov (Sum.inl i) < treeDepth hcov (Sum.inl j) ∨
        (treeDepth hcov (Sum.inl i) = treeDepth hcov (Sum.inl j) ∧ i ≤ j)))
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      rcases hab with h1 | ⟨he1, hle1⟩ <;> rcases hbc with h2 | ⟨he2, hle2⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (he2 ▸ h1)
      · exact Or.inl (he1.symm ▸ h2)
      · exact Or.inr ⟨he1.trans he2, le_trans hle1 hle2⟩)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases lt_trichotomy (treeDepth hcov (Sum.inl a)) (treeDepth hcov (Sum.inl b)) with
        hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases le_total a b with hab | hba
        · exact Or.inl (Or.inr ⟨heq, hab⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
      · exact Or.inr (Or.inl hgt))
    (List.finRange n)
  exact hsorted.imp fun h ↦ of_decide_eq_true h

private lemma bfsAgents_pairwise {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) :
    (bfsAgents hcov).Pairwise fun i j ↦
      treeDepth hcov (Sum.inl i) ≤ treeDepth hcov (Sum.inl j) :=
  (bfsAgents_pairwise_lex hcov).imp fun h ↦ by
    rcases h with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-- Single agent update during Phase 2 (`main.tex:345-360`). -/
private noncomputable def phase2AgentStep {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty) (hm : 0 < m)
    (p : Fin m → ℝ) (ε : ℝ) (Y : Fin n → Finset (Fin m)) (i : Fin n) :
    Fin n → Finset (Fin m) := by
  classical
  let childList : Finset (Fin m) → List (Fin m) := fun S ↦
    (List.finRange m).filter fun c ↦ c ∈ childrenChores hcov i ∧ c ∉ S
  let newBundle : Finset (Fin m) :=
    if i = compRoot hcov (Sum.inl i) then
      greedyAdd p ε (childList (Y i)) (Y i)
    else
      let ci := parentChore hcov hm i
      let S1 := if ∀ j : Fin n, ci ∉ Y j then insert ci (Y i) else Y i
      let S2 := greedyAdd p ε (childList S1) S1
      if bundlePayment p S2 < 1 - ε then insert ci S2 else S2
  exact fun j ↦ if j = i then newBundle else Y j

/-- Complete Phase 2 of Algorithm 1 (`main.tex:342-362`): processes all agents in BFS order of
their rooted forest components starting from the Phase 1 output `Y₀`. -/
noncomputable def phase2 {n m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (ε : ℝ)
    {y : Fin n → Fin m → ℝ} (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    (Y₀ : Fin n → Finset (Fin m)) : Fin n → Finset (Fin m) :=
  (bfsAgents hcov).foldl (phase2AgentStep hcov hm p ε) Y₀

/-! ### Surplus counting and Phase 2 invariants -/

/-- Number of copied (surplus) chores in a bundle family `Y : Fin n → Finset (Fin m)`:
`(∑ i, |Y i|) - |⋃ i, Y i|`. -/
@[expose] def surplusCount {n m : ℕ} (Y : Fin n → Finset (Fin m)) : ℕ :=
  (∑ i : Fin n, (Y i).card) - (Finset.univ.biUnion Y).card

private lemma surplusCount_insert_unallocated {n m : ℕ} (Y : Fin n → Finset (Fin m))
    (i : Fin n) (c : Fin m) (hunalloc : ∀ j : Fin n, c ∉ Y j) :
    surplusCount (fun j ↦ if j = i then insert c (Y i) else Y j) = surplusCount Y := by
  classical
  let Y' : Fin n → Finset (Fin m) := fun j ↦ if j = i then insert c (Y i) else Y j
  have hsum : ∑ j : Fin n, (Y' j).card = (∑ j : Fin n, (Y j).card) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (Y' j).card) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (Y j).card) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (Y' j).card =
        ∑ j ∈ Finset.univ.erase i, (Y j).card := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Y', (Finset.mem_erase.mp hj).1]
    rw [hrest]
    simp [Y', Finset.card_insert_of_notMem (hunalloc i)]
    omega
  have hunion : Finset.univ.biUnion Y' = insert c (Finset.univ.biUnion Y) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨j, hj⟩
      dsimp only [Y'] at hj
      split_ifs at hj with hji
      · rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr ⟨i, hmem⟩
      · exact Or.inr ⟨j, hj⟩
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨i, by simp [Y']⟩
      · refine ⟨j, ?_⟩
        dsimp only [Y']
        split_ifs with hji
        · exact Finset.mem_insert_of_mem (hji ▸ hj)
        · exact hj
  have hc_not_union : c ∉ Finset.univ.biUnion Y := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact hunalloc
  have hcard_u : (Finset.univ.biUnion Y').card = (Finset.univ.biUnion Y).card + 1 := by
    rw [hunion, Finset.card_insert_of_notMem hc_not_union]
  change (∑ j : Fin n, (Y' j).card) - (Finset.univ.biUnion Y').card =
    (∑ j : Fin n, (Y j).card) - (Finset.univ.biUnion Y).card
  rw [hsum, hcard_u]
  omega

private lemma surplusCount_insert_le_succ {n m : ℕ} (Y : Fin n → Finset (Fin m))
    (i : Fin n) (c : Fin m) :
    surplusCount (fun j ↦ if j = i then insert c (Y i) else Y j) ≤ surplusCount Y + 1 := by
  classical
  let Y' : Fin n → Finset (Fin m) := fun j ↦ if j = i then insert c (Y i) else Y j
  have hsum : ∑ j : Fin n, (Y' j).card ≤ (∑ j : Fin n, (Y j).card) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (Y' j).card) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (Y j).card) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (Y' j).card =
        ∑ j ∈ Finset.univ.erase i, (Y j).card := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Y', (Finset.mem_erase.mp hj).1]
    rw [hrest]
    have hcard_i : (Y' i).card ≤ (Y i).card + 1 := by
      simpa [Y'] using Finset.card_insert_le c (Y i)
    omega
  have hsub_u : Finset.univ.biUnion Y ⊆ Finset.univ.biUnion Y' := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨j, hj⟩ := hx
    refine ⟨j, ?_⟩
    dsimp only [Y']
    split_ifs with hji
    · exact Finset.mem_insert_of_mem (hji ▸ hj)
    · exact hj
  have hcard_u : (Finset.univ.biUnion Y).card ≤ (Finset.univ.biUnion Y').card :=
    Finset.card_le_card hsub_u
  change (∑ j : Fin n, (Y' j).card) - (Finset.univ.biUnion Y').card ≤
    (∑ j : Fin n, (Y j).card) - (Finset.univ.biUnion Y).card + 1
  omega

private lemma surplusCount_greedyAdd_unallocated {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ) :
    ∀ (L : List (Fin m)) (Y : Fin n → Finset (Fin m)) (i : Fin n),
      L.Nodup → (∀ c ∈ L, ∀ j : Fin n, c ∉ Y j) →
      surplusCount (fun j ↦ if j = i then greedyAdd p ε L (Y i) else Y j) = surplusCount Y
  | [], Y, i, _, _ => by
    have : (fun j ↦ if j = i then greedyAdd p ε [] (Y i) else Y j) = Y := by
      funext j; dsimp only [greedyAdd]; split_ifs with h <;> [rw [h]; rfl]
    rw [this]
  | c :: L, Y, i, hnd, hunalloc => by
    dsimp only [greedyAdd]
    split_ifs with hlt
    · let Y1 : Fin n → Finset (Fin m) := fun j ↦ if j = i then insert c (Y i) else Y j
      have hnd_L := (List.nodup_cons.mp hnd).2
      have hc_not_L := (List.nodup_cons.mp hnd).1
      have hunalloc1 : ∀ c' ∈ L, ∀ j : Fin n, c' ∉ Y1 j := by
        intro c' hc' j hj
        dsimp only [Y1] at hj
        split_ifs at hj with hji
        · rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact hc_not_L hc'
          · exact hunalloc c' (List.mem_cons_of_mem c hc') i hmem
        · exact hunalloc c' (List.mem_cons_of_mem c hc') j hj
      have h1 : (fun j ↦ if j = i then greedyAdd p ε L (insert c (Y i)) else Y j) =
          (fun j ↦ if j = i then greedyAdd p ε L (Y1 i) else Y1 j) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [Y1]
        · simp [Y1, hji]
      rw [h1, surplusCount_greedyAdd_unallocated p ε L Y1 i hnd_L hunalloc1,
        surplusCount_insert_unallocated Y i c (hunalloc c List.mem_cons_self)]
    · have : (fun j ↦ if j = i then Y i else Y j) = Y := by
        funext j; split_ifs with h <;> [rw [h]; rfl]
      rw [this]

/-- Invariant maintained across prefixes of the BFS agent list during Phase 2. -/
private structure Phase2PrefixInv {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ)
    {y : Fin n → Fin m → ℝ} (hcov : ∀ c : Fin m, (choreNeighbors y c).Nonempty)
    (Y₀ : Fin n → Finset (Fin m)) (processed : Finset (Fin n))
    (Y : Fin n → Finset (Fin m)) : Prop where
  unprocessed_eq : ∀ i ∉ processed, Y i = Y₀ i
  subset_orig : ∀ i, Y₀ i ⊆ Y i
  subset_neighbors : ∀ i, Y i ⊆ agentNeighbors y i
  processed_payment_ge : ∀ i ∈ processed, 1 - ε ≤ bundlePayment p (Y i)
  processed_exists_erase_le : ∀ i ∈ processed,
    ∃ c ∈ Y i, bundlePayment p ((Y i).erase c) ≤ 1 - ε
  parent_allocated : ∀ i ∈ processed, i ≠ compRoot hcov (Sum.inl i) →
    ∀ hm : 0 < m, ∃ j : Fin n, parentChore hcov hm i ∈ Y j
  surplus_le : surplusCount Y ≤ (processed.filter fun i ↦ i ≠ compRoot hcov (Sum.inl i)).card

private lemma phase2_fold_inv {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p)
    (hx₀_acyc : (paymentGraph x₀).IsAcyclic) :
    let sEnd := phase1 p ε x₀
    let hcov := phase1_choreNeighbors_nonempty hn hm hε hceei
    ∀ (rem : List (Fin n)) (processed : Finset (Fin n)) (Y : Fin n → Finset (Fin m)),
      rem.Nodup →
      (∀ i ∈ rem, i ∉ processed) →
      rem.Pairwise (fun i j ↦ treeDepth hcov (Sum.inl i) ≤ treeDepth hcov (Sum.inl j)) →
      (∀ i ∈ processed, ∀ j ∈ rem, treeDepth hcov (Sum.inl i) ≤ treeDepth hcov (Sum.inl j)) →
      Phase2PrefixInv p ε hcov sEnd.Y processed Y →
      Phase2PrefixInv p ε hcov sEnd.Y (processed ∪ rem.toFinset)
        (rem.foldl (phase2AgentStep hcov hm p ε) Y) := by
  classical
  intro sEnd hcov
  have hspec := phase1_spec hn hm hε hceei
  have hinv1 : Phase1Inv p ε x₀ sEnd := hspec.1
  have hno_del : ∀ i c, 0 < sEnd.y i c → ¬ step2Cond p ε sEnd.Y i c := hspec.2.2
  have hacyc : (paymentGraph sEnd.y).IsAcyclic := by
    refine hx₀_acyc.anti ?_
    intro u v hadj
    cases u with
    | inl i =>
      cases v with
      | inl j => exact False.elim (not_paymentGraph_adj_inl_inl sEnd.y i j hadj)
      | inr c =>
        exact (paymentGraph_adj_inl_inr x₀ i c).mpr
          (hinv1.support_sub i c ((paymentGraph_adj_inl_inr sEnd.y i c).mp hadj))
    | inr c =>
      cases v with
      | inr c' => exact False.elim (not_paymentGraph_adj_inr_inr sEnd.y c c' hadj)
      | inl i =>
        exact (paymentGraph_adj_inr_inl x₀ c i).mpr
          (hinv1.support_sub i c ((paymentGraph_adj_inr_inl sEnd.y c i).mp hadj))
  have hε_lt : ε < 1 := lt_of_le_of_lt (hε.trans (surplusEps_le_one_fifth hn hm)) (by norm_num)
  have hp_nn : ∀ c, 0 ≤ p c := fun c ↦ (hceei.price_pos c).le
  have hall_neighbors_ge : ∀ (i : Fin n) (S : Finset (Fin m)),
      sEnd.Y i ⊆ S → agentNeighbors sEnd.y i ⊆ S → 1 - ε ≤ bundlePayment p S := by
    intro i S hYsub hNsub
    by_cases hdel : ∃ c, 0 < x₀ i c ∧ ¬ 0 < sEnd.y i c
    · exact le_trans (hinv1.deleted_implies_bundle_gt i hdel).le (bundlePayment_mono hp_nn hYsub)
    · push Not at hdel
      have hpay_ge_inc : income p x₀ i ≤ bundlePayment p (agentNeighbors sEnd.y i) := by
        calc
          income p x₀ i = ∑ c : Fin m, x₀ i c * p c := rfl
          _ = ∑ c ∈ agentNeighbors sEnd.y i, x₀ i c * p c := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc_not ↦ ?_
              have hnot_s : ¬ 0 < sEnd.y i c := fun hp' ↦ hc_not (mem_agentNeighbors.mpr hp')
              have hnot_x : ¬ 0 < x₀ i c := fun hx' ↦ hnot_s (hdel c hx')
              have hx0 : x₀ i c = 0 :=
                le_antisymm (not_lt.mp hnot_x) (hceei.isFractional.nonneg i c)
              simp [hx0]
          _ ≤ ∑ c ∈ agentNeighbors sEnd.y i, p c := by
              refine Finset.sum_le_sum fun c _ ↦ ?_
              have hle1 : x₀ i c ≤ 1 := by
                have h1 := Finset.single_le_sum (fun j _ ↦ hceei.isFractional.nonneg j c)
                  (Finset.mem_univ i)
                linarith [hceei.isFractional.clears c]
              nlinarith [hceei.price_pos c]
      exact (hceei.income_ge i).trans (hpay_ge_inc.trans (bundlePayment_mono hp_nn hNsub))
  intro rem
  induction rem with
  | nil =>
    intro processed Y _ _ _ _ hinv
    simpa using hinv
  | cons i rest ih =>
    intro processed Y hnd hdisj hpw horder hinv
    have hi_not_proc : i ∉ processed := hdisj i List.mem_cons_self
    have hi_not_rest : i ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hpw_rest : rest.Pairwise (fun a b ↦ treeDepth hcov (Sum.inl a) ≤
        treeDepth hcov (Sum.inl b)) := (List.pairwise_cons.mp hpw).2
    have hi_le_rest : ∀ j ∈ rest, treeDepth hcov (Sum.inl i) ≤ treeDepth hcov (Sum.inl j) :=
      (List.pairwise_cons.mp hpw).1
    have hYi_eq : Y i = sEnd.Y i := hinv.unprocessed_eq i hi_not_proc
    have hchild_unalloc : ∀ c ∈ childrenChores hcov i, c ∉ sEnd.Y i → ∀ j : Fin n, c ∉ Y j := by
      intro c hc_child hc_not_Yi j hcj
      have hc_adj : 0 < sEnd.y i c :=
        mem_agentNeighbors.mp (Finset.mem_filter.mp hc_child).1
      have hc_pa : parentAgent hcov c = i := (Finset.mem_filter.mp hc_child).2
      have hdep_c : treeDepth hcov (Sum.inr c) = treeDepth hcov (Sum.inl i) + 1 := by
        have hpa_sp := parentAgent_spec hacyc hcov c
        rw [hc_pa] at hpa_sp
        exact hpa_sp.2.2
      by_cases hj_proc : j ∈ processed
      · have hdep_le : treeDepth hcov (Sum.inl j) ≤ treeDepth hcov (Sum.inl i) :=
          horder j hj_proc i List.mem_cons_self
        have hj_adj : 0 < sEnd.y j c :=
          mem_agentNeighbors.mp (hinv.subset_neighbors j hcj)
        rcases edge_parent_or_child hacyc hcov hm hj_adj with ⟨hpa_j, _⟩ | ⟨_, _, hdep_j⟩
        · have hji : j = i := hpa_j.symm.trans hc_pa
          exact hi_not_proc (hji ▸ hj_proc)
        · omega
      · rw [hinv.unprocessed_eq j hj_proc] at hcj
        have hj1 : sEnd.y j c = 1 := hinv1.bundle_eq_one j c hcj
        have hsingle := choreNeighbors_eq_singleton_of_eq_one hinv1.isFractional hj1
        have hi_mem : i ∈ choreNeighbors sEnd.y c := mem_choreNeighbors.mpr hc_adj
        rw [hsingle, Finset.mem_singleton] at hi_mem
        exact hc_not_Yi (hi_mem ▸ hcj)
    let Y' := phase2AgentStep hcov hm p ε Y i
    let proc' := insert i processed
    have hinv' : Phase2PrefixInv p ε hcov sEnd.Y proc' Y' := by
      let childList : Finset (Fin m) → List (Fin m) := fun S ↦
        (List.finRange m).filter fun c ↦ c ∈ childrenChores hcov i ∧ c ∉ S
      have hchildList_nodup : ∀ S, (childList S).Nodup := fun S ↦
        (List.nodup_finRange m).filter _
      have hchildList_mem : ∀ S c, c ∈ childList S ↔ c ∈ childrenChores hcov i ∧ c ∉ S := by
        intro S c
        simp only [childList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      have hchildList_toFinset : ∀ S, (childList S).toFinset = childrenChores hcov i \ S := by
        intro S; ext c; rw [List.mem_toFinset, hchildList_mem, Finset.mem_sdiff]
      have hY'_other : ∀ j, j ≠ i → Y' j = Y j := fun j hji ↦ by
        dsimp only [Y', phase2AgentStep]
        exact ite_eq_right hji
      by_cases hroot : i = compRoot hcov (Sum.inl i)
      · -- ROOT AGENT CASE
        have hY'_i : Y' i = greedyAdd p ε (childList (Y i)) (Y i) := by
          dsimp only [Y', phase2AgentStep]
          rw [ite_eq_left rfl, ite_eq_left hroot]
        have hgd := greedyAdd_spec p ε (childList (Y i)) (Y i) (hchildList_nodup (Y i))
          (fun c hc ↦ ((hchildList_mem (Y i) c).mp hc).2)
        have hN_eq_child : agentNeighbors sEnd.y i ⊆ childrenChores hcov i := by
          intro c hc
          have hpos := mem_agentNeighbors.mp hc
          rcases edge_parent_or_child hacyc hcov hm hpos with ⟨hpa, _⟩ | ⟨hnr, _, _⟩
          · exact Finset.mem_filter.mpr ⟨hc, hpa⟩
          · exact absurd hroot hnr
        have hY'_pay_ge : 1 - ε ≤ bundlePayment p (Y' i) := by
          rw [hY'_i]
          rcases hgd.2.2.1 with hge | heq
          · exact hge
          · rw [heq, hchildList_toFinset]
            have hNsub : agentNeighbors sEnd.y i ⊆ Y i ∪ (childrenChores hcov i \ Y i) := by
              intro c hc
              have hc' := hN_eq_child hc
              by_cases hmem : c ∈ Y i
              · exact Finset.mem_union_left _ hmem
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc', hmem⟩)
            exact hall_neighbors_ge i _ (hYi_eq ▸ Finset.subset_union_left) hNsub
        have hY'_erase_le : ∃ c ∈ Y' i, bundlePayment p ((Y' i).erase c) ≤ 1 - ε := by
          rw [hY'_i]
          rcases hgd.2.2.2 with heq | ⟨c, hc, hlt⟩
          · have hYi_ne : (sEnd.Y i).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have h0 : bundlePayment p (Y' i) = 0 := by
                rw [hY'_i, heq, hYi_eq, hempty, bundlePayment_empty]
              linarith
            obtain ⟨c, hc, hlt⟩ := hinv1.exists_erase_bundle_lt hn hm hp_nn hceei.eps_nonneg hε
              hceei.isFractional hceei.income_le hYi_ne
            exact ⟨c, heq.symm ▸ hYi_eq.symm ▸ hc, by rw [heq, hYi_eq]; exact hlt.le⟩
          · exact ⟨c, hc, hlt.le⟩
        have hsurp_eq : surplusCount Y' = surplusCount Y := by
          have hY'_fun :
              Y' = fun j ↦ if j = i then greedyAdd p ε (childList (Y i)) (Y i) else Y j := by
            funext j
            by_cases hji : j = i
            · subst hji; simpa using hY'_i
            · rw [hY'_other j hji, ite_eq_right hji]
          rw [hY'_fun]
          exact surplusCount_greedyAdd_unallocated p ε (childList (Y i)) Y i
            (hchildList_nodup (Y i)) fun c hc j ↦
              hchild_unalloc c ((hchildList_mem (Y i) c).mp hc).1
                (hYi_eq ▸ ((hchildList_mem (Y i) c).mp hc).2) j
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i processed)
          rw [hY'_other j hji]
          exact hinv.unprocessed_eq j (fun hp' ↦ hj (Finset.mem_insert_of_mem hp'))
        · intro j
          by_cases hji : j = i
          · subst hji; rw [hY'_i]; exact (hinv.subset_orig j).trans hgd.1
          · rw [hY'_other j hji]; exact hinv.subset_orig j
        · intro j
          by_cases hji : j = i
          · subst hji
            rw [hY'_i]
            refine hgd.2.1.trans (Finset.union_subset (hinv.subset_neighbors j) ?_)
            rw [hchildList_toFinset]
            exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
          · rw [hY'_other j hji]; exact hinv.subset_neighbors j
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact hY'_pay_ge
          · have hji : j ≠ i := fun h ↦ hi_not_proc (h ▸ hmem)
            rw [hY'_other j hji]; exact hinv.processed_payment_ge j hmem
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact hY'_erase_le
          · have hji : j ≠ i := fun h ↦ hi_not_proc (h ▸ hmem)
            rw [hY'_other j hji]; exact hinv.processed_exists_erase_le j hmem
        · intro j hj hnr hm'
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact absurd hroot hnr
          · obtain ⟨k, hk⟩ := hinv.parent_allocated j hmem hnr hm'
            refine ⟨k, ?_⟩
            by_cases hki : k = i
            · subst hki; rw [hY'_i]; exact hgd.1 hk
            · rw [hY'_other k hki]; exact hk
        · rw [hsurp_eq]
          exact hinv.surplus_le.trans (Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_insert i processed)))
      · -- NON-ROOT AGENT CASE
        set ci := parentChore hcov hm i
        have hci_spec := parentChore_spec hacyc hcov hm hroot
        have hci_adj : 0 < sEnd.y i ci := hci_spec.2.1
        set S1 : Finset (Fin m) := if ∀ j : Fin n, ci ∉ Y j then insert ci (Y i) else Y i
        set S2 : Finset (Fin m) := greedyAdd p ε (childList S1) S1
        set S3 : Finset (Fin m) := if bundlePayment p S2 < 1 - ε then insert ci S2 else S2
        have hY'_i : Y' i = S3 := by
          dsimp only [Y', phase2AgentStep]
          rw [ite_eq_left rfl, ite_eq_right hroot]
        have hS1_sub_N : S1 ⊆ agentNeighbors sEnd.y i := by
          dsimp only [S1]
          split_ifs
          · exact Finset.insert_subset (mem_agentNeighbors.mpr hci_adj) (hinv.subset_neighbors i)
          · exact hinv.subset_neighbors i
        have hYi_sub_S1 : Y i ⊆ S1 := by
          dsimp only [S1]
          split_ifs
          · exact Finset.subset_insert ci (Y i)
          · exact Finset.Subset.refl _
        have hgd := greedyAdd_spec p ε (childList S1) S1 (hchildList_nodup S1)
          (fun c hc ↦ ((hchildList_mem S1 c).mp hc).2)
        have hS2_sub_S3 : S2 ⊆ S3 := by
          dsimp only [S3]
          split_ifs
          · exact Finset.subset_insert ci S2
          · exact Finset.Subset.refl _
        have hS3_sub_N : S3 ⊆ agentNeighbors sEnd.y i := by
          have hS2_sub_N : S2 ⊆ agentNeighbors sEnd.y i := by
            refine hgd.2.1.trans (Finset.union_subset hS1_sub_N ?_)
            rw [hchildList_toFinset]
            exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
          dsimp only [S3]
          split_ifs
          · exact Finset.insert_subset (mem_agentNeighbors.mpr hci_adj) hS2_sub_N
          · exact hS2_sub_N
        have hN_sub : agentNeighbors sEnd.y i ⊆ insert ci (childrenChores hcov i) := by
          intro c hc
          have hpos := mem_agentNeighbors.mp hc
          rcases edge_parent_or_child hacyc hcov hm hpos with ⟨hpa, _⟩ | ⟨_, hpc, _⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hpa⟩)
          · rw [← hpc]; exact Finset.mem_insert_self _ _
        have hS3_pay_ge : 1 - ε ≤ bundlePayment p S3 := by
          dsimp only [S3]
          split_ifs with hlt2
          · have hS2_eq : S2 = S1 ∪ (childrenChores hcov i \ S1) := by
              rcases hgd.2.2.1 with hge | heq
              · linarith
              · rwa [hchildList_toFinset] at heq
            have hN_in : agentNeighbors sEnd.y i ⊆ insert ci S2 := by
              intro c hc
              rcases Finset.mem_insert.mp (hN_sub hc) with rfl | hch
              · exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem ?_
                rw [hS2_eq]
                by_cases hmem : c ∈ S1
                · exact Finset.mem_union_left _ hmem
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hch, hmem⟩)
            exact hall_neighbors_ge i (insert ci S2)
              ((hYi_eq ▸ hYi_sub_S1).trans (hgd.1.trans (Finset.subset_insert _ _))) hN_in
          · exact not_lt.mp hlt2
        have hS3_erase_le : ∃ c ∈ S3, bundlePayment p (S3.erase c) ≤ 1 - ε := by
          dsimp only [S3]
          split_ifs with hlt2
          · have hci_not_S2 : ci ∉ S2 := by
              intro hmem
              have hS2_eq : S2 = S1 ∪ (childrenChores hcov i \ S1) := by
                rcases hgd.2.2.1 with hge | heq
                · linarith
                · rwa [hchildList_toFinset] at heq
              have hN_in : agentNeighbors sEnd.y i ⊆ S2 := by
                intro c hc
                rcases Finset.mem_insert.mp (hN_sub hc) with rfl | hch
                · exact hmem
                · rw [hS2_eq]
                  by_cases h1 : c ∈ S1
                  · exact Finset.mem_union_left _ h1
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hch, h1⟩)
              have hge := hall_neighbors_ge i S2 ((hYi_eq ▸ hYi_sub_S1).trans hgd.1) hN_in
              linarith
            refine ⟨ci, Finset.mem_insert_self ci S2, ?_⟩
            rw [Finset.erase_insert hci_not_S2]
            exact hlt2.le
          · rcases hgd.2.2.2 with hS2_eq_S1 | ⟨c, hc, hlt⟩
            · have hS2_eq : S2 = S1 := hS2_eq_S1
              rw [hS2_eq]
              dsimp only [S1]
              split_ifs with hstep2a
              · obtain ⟨c', hc', hle⟩ := not_step2Cond_iff.mp (hno_del i ci hci_adj)
                exact ⟨c', hYi_eq.symm ▸ hc', hYi_eq.symm ▸ hle⟩
              · have hYi_ne : (sEnd.Y i).Nonempty := by
                  by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty] at hempty
                  have h0 : bundlePayment p S2 = 0 := by
                    rw [hS2_eq]; dsimp only [S1]
                    rw [ite_eq_right hstep2a, hYi_eq, hempty, bundlePayment_empty]
                  linarith
                obtain ⟨c, hc, hlt⟩ := hinv1.exists_erase_bundle_lt hn hm hp_nn hceei.eps_nonneg
                  hε hceei.isFractional hceei.income_le hYi_ne
                exact ⟨c, hYi_eq.symm ▸ hc, hYi_eq.symm ▸ hlt.le⟩
            · exact ⟨c, hc, hlt.le⟩
        have hsurp_le : surplusCount Y' ≤ surplusCount Y + 1 := by
          let Y1 : Fin n → Finset (Fin m) := fun j ↦ if j = i then S1 else Y j
          let Y2 : Fin n → Finset (Fin m) := fun j ↦ if j = i then S2 else Y1 j
          have hsurp1 : surplusCount Y1 = surplusCount Y := by
            dsimp only [Y1, S1]
            split_ifs with hun
            · exact surplusCount_insert_unallocated Y i ci hun
            · have : (fun j ↦ if j = i then Y i else Y j) = Y := by
                funext j; split_ifs with h <;> [rw [h]; rfl]
              rw [this]
          have hsurp2 : surplusCount Y2 = surplusCount Y1 := by
            have hY2_eq :
                Y2 = fun j ↦ if j = i then greedyAdd p ε (childList S1) (Y1 i) else Y1 j := by
              funext j; by_cases hji : j = i <;> simp [Y2, Y1, S2, hji]
            rw [hY2_eq]
            refine surplusCount_greedyAdd_unallocated p ε (childList S1) Y1 i
              (hchildList_nodup S1) fun c hc j hcj ↦ ?_
            have hc_ch : c ∈ childrenChores hcov i := ((hchildList_mem S1 c).mp hc).1
            have hc_not_S1 : c ∉ S1 := ((hchildList_mem S1 c).mp hc).2
            have hc_not_Yi : c ∉ sEnd.Y i := fun hmem ↦
              hc_not_S1 (hYi_sub_S1 (hYi_eq.symm ▸ hmem))
            dsimp only [Y1] at hcj
            split_ifs at hcj with hji
            · exact hc_not_S1 hcj
            · exact hchild_unalloc c hc_ch hc_not_Yi j hcj
          have hY'_eq_Y2 : Y' = fun j ↦ if j = i then S3 else Y2 j := by
            funext j
            by_cases hji : j = i
            · subst hji; simpa using hY'_i
            · rw [hY'_other j hji, ite_eq_right hji]; simp [Y2, Y1, hji]
          have hsurp3 : surplusCount Y' ≤ surplusCount Y2 + 1 := by
            rw [hY'_eq_Y2]
            dsimp only [S3]
            split_ifs
            · have h1 : (fun j ↦ if j = i then insert ci S2 else Y2 j) =
                  fun j ↦ if j = i then insert ci (Y2 i) else Y2 j := by
                funext j; by_cases hji : j = i <;> simp [Y2, hji]
              rw [h1]
              exact surplusCount_insert_le_succ Y2 i ci
            · have h1 : (fun j ↦ if j = i then S2 else Y2 j) = Y2 := by
                funext j; by_cases hji : j = i <;> simp [Y2, hji]
              rw [h1]
              exact Nat.le_succ _
          omega
        have hci_alloc : ∃ j : Fin n, ci ∈ Y' j := by
          by_cases hun : ∀ j : Fin n, ci ∉ Y j
          · refine ⟨i, ?_⟩
            rw [hY'_i]
            have hmem1 : ci ∈ S1 := by
              dsimp only [S1]; rw [ite_eq_left hun]; exact Finset.mem_insert_self _ _
            exact hS2_sub_S3 (hgd.1 hmem1)
          · push Not at hun
            obtain ⟨j, hj⟩ := hun
            refine ⟨j, ?_⟩
            by_cases hji : j = i
            · subst hji; rw [hY'_i]; exact hS2_sub_S3 (hgd.1 (hYi_sub_S1 hj))
            · rw [hY'_other j hji]; exact hj
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i processed)
          rw [hY'_other j hji]
          exact hinv.unprocessed_eq j (fun hp' ↦ hj (Finset.mem_insert_of_mem hp'))
        · intro j
          by_cases hji : j = i
          · subst hji; rw [hY'_i]
            exact (hinv.subset_orig j).trans (hYi_sub_S1.trans (hgd.1.trans hS2_sub_S3))
          · rw [hY'_other j hji]; exact hinv.subset_orig j
        · intro j
          by_cases hji : j = i
          · subst hji; rw [hY'_i]; exact hS3_sub_N
          · rw [hY'_other j hji]; exact hinv.subset_neighbors j
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · rw [hY'_i]; exact hS3_pay_ge
          · have hji : j ≠ i := fun h ↦ hi_not_proc (h ▸ hmem)
            rw [hY'_other j hji]; exact hinv.processed_payment_ge j hmem
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · rw [hY'_i]; exact hS3_erase_le
          · have hji : j ≠ i := fun h ↦ hi_not_proc (h ▸ hmem)
            rw [hY'_other j hji]; exact hinv.processed_exists_erase_le j hmem
        · intro j hj hnr hm'
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact hci_alloc
          · obtain ⟨k, hk⟩ := hinv.parent_allocated j hmem hnr hm'
            refine ⟨k, ?_⟩
            by_cases hki : k = i
            · subst hki; rw [hY'_i]; exact hS2_sub_S3 (hgd.1 (hYi_sub_S1 hk))
            · rw [hY'_other k hki]; exact hk
        · have hfilt : (proc'.filter fun j ↦ j ≠ compRoot hcov (Sum.inl j)) =
              insert i (processed.filter fun j ↦ j ≠ compRoot hcov (Sum.inl j)) := by
            ext j
            simp only [proc', Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hp', hnr⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hp', hnr⟩
            · rintro (rfl | ⟨hp', hnr⟩)
              · exact ⟨Or.inl rfl, hroot⟩
              · exact ⟨Or.inr hp', hnr⟩
          have hnot_filt : i ∉ processed.filter fun j ↦ j ≠ compRoot hcov (Sum.inl j) :=
            fun hmem ↦ hi_not_proc (Finset.mem_filter.mp hmem).1
          rw [hfilt, Finset.card_insert_of_notMem hnot_filt]
          have hprev := hinv.surplus_le
          omega
    have hdisj' : ∀ j ∈ rest, j ∉ proc' := by
      intro j hj hmem
      rcases Finset.mem_insert.mp hmem with rfl | hproc
      · exact hi_not_rest hj
      · exact hdisj j (List.mem_cons_of_mem i hj) hproc
    have horder' : ∀ a ∈ proc', ∀ b ∈ rest,
        treeDepth hcov (Sum.inl a) ≤ treeDepth hcov (Sum.inl b) := by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | hproc
      · exact hi_le_rest b hb
      · exact horder a hproc b (List.mem_cons_of_mem i hb)
    have hunion_eq : processed ∪ (i :: rest).toFinset = proc' ∪ rest.toFinset := by
      ext x; simp [proc']
    rw [hunion_eq]
    exact ih proc' Y' hnd_rest hdisj' hpw_rest horder' hinv'

/-- Master post-Phase-2 specification combining active-neighbor inclusion with Observations 3–6. -/
theorem phase2_master_spec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p)
    (hx₀_acyc : (paymentGraph x₀).IsAcyclic) :
    let sEnd := phase1 p ε x₀
    let hcov := phase1_choreNeighbors_nonempty hn hm hε hceei
    let Y := phase2 hm p ε hcov sEnd.Y
    (∀ i, Y i ⊆ agentNeighbors sEnd.y i) ∧
    (∀ c : Fin m, ∃ i : Fin n, c ∈ Y i) ∧
    surplusCount Y ≤ n - 1 ∧
    (∀ i : Fin n, 1 - ε ≤ bundlePayment p (Y i)) ∧
    (∀ i : Fin n, ∃ c ∈ Y i, bundlePayment p ((Y i).erase c) ≤ 1 - ε) := by
  classical
  intro sEnd hcov Y
  have hspec := phase1_spec hn hm hε hceei
  have hinv1 := hspec.1
  have hacyc : (paymentGraph sEnd.y).IsAcyclic := by
    refine hx₀_acyc.anti ?_
    intro u v hadj
    cases u with
    | inl i =>
      cases v with
      | inl j => exact False.elim (not_paymentGraph_adj_inl_inl sEnd.y i j hadj)
      | inr c =>
        exact (paymentGraph_adj_inl_inr x₀ i c).mpr
          (hinv1.support_sub i c ((paymentGraph_adj_inl_inr sEnd.y i c).mp hadj))
    | inr c =>
      cases v with
      | inr c' => exact False.elim (not_paymentGraph_adj_inr_inr sEnd.y c c' hadj)
      | inl i =>
        exact (paymentGraph_adj_inr_inl x₀ c i).mpr
          (hinv1.support_sub i c ((paymentGraph_adj_inr_inl sEnd.y c i).mp hadj))
  have hinit : Phase2PrefixInv p ε hcov sEnd.Y ∅ sEnd.Y :=
    { unprocessed_eq := fun _ _ ↦ rfl
      subset_orig := fun _ ↦ Finset.Subset.refl _
      subset_neighbors := fun i c hc ↦
        mem_agentNeighbors.mpr (by rw [hinv1.bundle_eq_one i c hc]; norm_num)
      processed_payment_ge := fun _ h ↦ absurd h (Finset.notMem_empty _)
      processed_exists_erase_le := fun _ h ↦ absurd h (Finset.notMem_empty _)
      parent_allocated := fun _ h ↦ absurd h (Finset.notMem_empty _)
      surplus_le := by
        have hdisj := hinv1.bundles_pairwiseDisjoint
        have hcard : (Finset.univ.biUnion sEnd.Y).card = ∑ i : Fin n, (sEnd.Y i).card :=
          Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij
        simp [surplusCount, hcard] }
  have hfinal := phase2_fold_inv hn hm hε hceei hx₀_acyc (bfsAgents hcov) ∅ sEnd.Y
    (bfsAgents_nodup hcov) (fun _ _ ↦ Finset.notMem_empty _) (bfsAgents_pairwise hcov)
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) hinit
  have hall_proc : ∅ ∪ (bfsAgents hcov).toFinset = Finset.univ := by
    ext i; simp [mem_bfsAgents]
  rw [hall_proc] at hfinal
  refine ⟨hfinal.subset_neighbors, ?_, ?_,
    fun i ↦ hfinal.processed_payment_ge i (Finset.mem_univ i),
    fun i ↦ hfinal.processed_exists_erase_le i (Finset.mem_univ i)⟩
  · intro c
    by_cases halloc1 : ∃ i : Fin n, c ∈ sEnd.Y i
    · obtain ⟨i, hi⟩ := halloc1
      exact ⟨i, hfinal.subset_orig i hi⟩
    · push Not at halloc1
      have hdeg2 : 2 ≤ (choreNeighbors sEnd.y c).card :=
        phase1_unallocated_choreNeighbors_ge_two hn hm hε hceei halloc1
      have hcard_er : 1 ≤ ((choreNeighbors sEnd.y c).erase (parentAgent hcov c)).card := by
        have h1 : (choreNeighbors sEnd.y c).card - 1 ≤
            ((choreNeighbors sEnd.y c).erase (parentAgent hcov c)).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp
        (by omega : 0 < ((choreNeighbors sEnd.y c).erase (parentAgent hcov c)).card)
      have hi_ne : i ≠ parentAgent hcov c := (Finset.mem_erase.mp hi).1
      have hi_adj : 0 < sEnd.y i c := mem_choreNeighbors.mp (Finset.mem_erase.mp hi).2
      rcases edge_parent_or_child hacyc hcov hm hi_adj with ⟨hpa, _⟩ | ⟨hnr, hpc, _⟩
      · exact absurd hpa.symm hi_ne
      · rw [← hpc]
        exact hfinal.parent_allocated i (Finset.mem_univ i) hnr hm
  · let r0 : Fin n := compRoot hcov (Sum.inl ⟨0, hn⟩)
    have hr0_root : r0 = compRoot hcov (Sum.inl r0) := (compRoot_idempotent hcov _).symm
    have hnot_mem : r0 ∉ Finset.univ.filter fun i : Fin n ↦ i ≠ compRoot hcov (Sum.inl i) := by
      intro hmem
      exact (Finset.mem_filter.mp hmem).2 hr0_root
    have hsub : (Finset.univ.filter fun i : Fin n ↦ i ≠ compRoot hcov (Sum.inl i)) ⊆
        Finset.univ.erase r0 := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hnot_mem (heq ▸ hi), Finset.mem_univ i⟩
    have hcard_le : (Finset.univ.filter fun i : Fin n ↦ i ≠ compRoot hcov (Sum.inl i)).card ≤
        n - 1 := by
      calc
        (Finset.univ.filter fun i : Fin n ↦ i ≠ compRoot hcov (Sum.inl i)).card
            ≤ (Finset.univ.erase r0).card := Finset.card_le_card hsub
        _ = n - 1 := by simp [Finset.card_erase_of_mem]
    exact hfinal.surplus_le.trans hcard_le

/-! ### Observations 3, 4, 5, 6 and strict-inequality counterexample -/

/-- Observation 3 (`main.tex:406-411`): every chore `c ∈ M` is allocated
to at least one agent in the output of Phase 2. -/
theorem phase2_complete_alloc {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p)
    (hx₀_acyc : (paymentGraph x₀).IsAcyclic) (c : Fin m) :
    ∃ i : Fin n, c ∈ phase2 hm p ε (phase1_choreNeighbors_nonempty hn hm hε hceei)
      (phase1 p ε x₀).Y i :=
  (phase2_master_spec hn hm hε hceei hx₀_acyc).2.1 c

/-- Observation 4 (`main.tex:413-418`): the number of copied (surplus) chores
in the output of Phase 2 is at most `n - 1`. -/
theorem phase2_surplus_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p)
    (hx₀_acyc : (paymentGraph x₀).IsAcyclic) :
    surplusCount (phase2 hm p ε (phase1_choreNeighbors_nonempty hn hm hε hceei)
      (phase1 p ε x₀).Y) ≤ n - 1 :=
  (phase2_master_spec hn hm hε hceei hx₀_acyc).2.2.1

/-- Observation 5 (`main.tex:420-425`): every agent `i` earns at least
`1 - ε` in the output of Phase 2 (`p(Y_i) ≥ 1 - ε`). -/
theorem phase2_payment_ge {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p)
    (hx₀_acyc : (paymentGraph x₀).IsAcyclic) (i : Fin n) :
    1 - ε ≤ bundlePayment p (phase2 hm p ε (phase1_choreNeighbors_nonempty hn hm hε hceei)
      (phase1 p ε x₀).Y i) :=
  (phase2_master_spec hn hm hε hceei hx₀_acyc).2.2.2.1 i

/-- Observation 6 (`main.tex:427-438`, sharp weak inequality): for every agent
`i`, there exists a chore `c ∈ Y_i` such that `p(Y_i \ {c}) ≤ 1 - ε`. (See
`phase2_strict_upper_counterexample` for a witness showing literal strict `< 1 - ε` fails.) -/
theorem phase2_exists_erase_payment_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p)
    (hx₀_acyc : (paymentGraph x₀).IsAcyclic) (i : Fin n) :
    ∃ c ∈ phase2 hm p ε (phase1_choreNeighbors_nonempty hn hm hε hceei) (phase1 p ε x₀).Y i,
      bundlePayment p ((phase2 hm p ε (phase1_choreNeighbors_nonempty hn hm hε hceei)
        (phase1 p ε x₀).Y i).erase c) ≤ 1 - ε :=
  (phase2_master_spec hn hm hε hceei hx₀_acyc).2.2.2.2 i

/-- Helper: in any cycle `q`, `q.getVert` is injective on `{1, ..., q.length}`. -/
private lemma cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {v : V} {q : G.Walk v v}
    (hq : q.IsCycle) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ q.length)
    (hk₂ : 1 ≤ k₂) (hk₂' : k₂ ≤ q.length) (heq : q.getVert k₁ = q.getVert k₂) : k₁ = k₂ := by
  have hnd : q.support.tail.Nodup := hq.support_nodup
  have hlen_t : q.support.tail.length = q.length := by
    simp [SimpleGraph.Walk.length_support]
  have h1 : q.support.tail[k₁ - 1]'(by omega) = q.getVert k₁ := by
    rw [List.getElem_tail, q.getVert_eq_support_getElem (by omega)]
    congr 1; omega
  have h2 : q.support.tail[k₂ - 1]'(by omega) = q.getVert k₂ := by
    rw [List.getElem_tail, q.getVert_eq_support_getElem (by omega)]
    congr 1; omega
  have hidx := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨k₁ - 1, by omega⟩) (a₂ := ⟨k₂ - 1, by omega⟩) (by simpa [h1, h2] using heq)
  have := Fin.mk.inj hidx
  omega

/-- Counterexample witnessing that literal strict `< 1 - ε` in Observation 6 (`\label{upper-1}`,
`main.tex:428`) fails for Algorithm 1 as written (where Step 2 tests `> 1 - ε`): on a 3-agent,
4-chore positive additive instance with `ε = 1 / 60`, `p = (59/60, 59/60, 59/60, 4/60)`, and an
acyclic `(1 - ε)`-CEEI `x₀`, agent `1` ends Phase 2 with bundle `{1, 2}` whose single-chore
removals both have payment `59/60 = 1 - ε`. -/
theorem phase2_strict_upper_counterexample :
    ∃ (d : AdditiveValuation 3 4 ℝ) (x₀ : Fin 3 → Fin 4 → ℝ) (p : Fin 4 → ℝ)
      (hceei : IsApproxCEEI (by decide : 0 < 4) d (surplusEps 3 4) x₀ p)
      (_hacyc : (paymentGraph x₀).IsAcyclic),
      (∀ i c, 0 < d.weight i c) ∧
      ∃ i : Fin 3, ∀ c ∈ phase2 (by decide : 0 < 4) p (surplusEps 3 4)
        (phase1_choreNeighbors_nonempty (by decide) (by decide) le_rfl hceei)
        (phase1 p (surplusEps 3 4) x₀).Y i,
        ¬ bundlePayment p ((phase2 (by decide : 0 < 4) p (surplusEps 3 4)
          (phase1_choreNeighbors_nonempty (by decide) (by decide) le_rfl hceei)
          (phase1 p (surplusEps 3 4) x₀).Y i).erase c) < 1 - surplusEps 3 4 := by
  classical
  have hn : 0 < 3 := by decide
  have hm : 0 < 4 := by decide
  let ε : ℝ := surplusEps 3 4
  have hε_val : ε = 1 / 60 := by
    have hmul := surplusEps_mul_five_nm hn hm
    dsimp only [ε]
    norm_num at hmul
    linarith
  let p : Fin 4 → ℝ := ![59 / 60, 59 / 60, 59 / 60, 4 / 60]
  have hp_pos : ∀ c : Fin 4, 0 < p c := fun c ↦ by fin_cases c <;> norm_num [p]
  let d : AdditiveValuation 3 4 ℝ :=
    { weight := fun _ c ↦ p c
      weight_nonneg := fun _ c ↦ (hp_pos c).le }
  let x₀ : Fin 3 → Fin 4 → ℝ :=
    ![![1, 2 / 59, 0, 0],
      ![0, 2 / 59, 1, 0],
      ![0, 55 / 59, 0, 1]]
  have hx₀_frac : IsFractionalAllocation x₀ := by
    refine ⟨fun i c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases i <;> fin_cases c <;> norm_num [x₀]
    · fin_cases c <;> norm_num [x₀, Fin.sum_univ_three]
  have hmpb1 : ∀ i : Fin 3, mpb hm d p i = 1 := fun i ↦ by
    apply mpb_eq_of_le_of_exists hm d p i
    · intro c; rw [le_painPerBuck_iff d (hp_pos c)]; dsimp only [d]; linarith
    · exact ⟨0, (painPerBuck_eq_iff d (hp_pos 0).ne').mpr (by dsimp only [d]; linarith)⟩
  have hceei : IsApproxCEEI hm d ε x₀ p := by
    refine ⟨by rw [hε_val]; norm_num, by rw [hε_val]; norm_num, hp_pos, hx₀_frac, ?_, ?_, ?_⟩
    · intro i; rw [income_fin_four]; fin_cases i <;> norm_num [x₀, p, hε_val]
    · intro i; rw [income_fin_four]; fin_cases i <;> norm_num [x₀, p, hε_val]
    · intro i c _
      rw [hmpb1 i, painPerBuck_eq_iff d (hp_pos c).ne']
      dsimp only [d]; linarith
  have hacyc : (paymentGraph x₀).IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v q hq
    have hdeg : ∀ (u : Fin 3 ⊕ Fin 4), u ≠ Sum.inr 1 → ∀ w₁ w₂ : Fin 3 ⊕ Fin 4,
        (paymentGraph x₀).Adj u w₁ → (paymentGraph x₀).Adj u w₂ →
        w₁ ≠ w₂ → w₁ = Sum.inr 1 ∨ w₂ = Sum.inr 1 := by
      intro u hu w₁ w₂ h1 h2 hne
      cases u with
      | inl i =>
        cases w₁ with
        | inl j => exact False.elim (not_paymentGraph_adj_inl_inl x₀ i j h1)
        | inr c₁ =>
          cases w₂ with
          | inl j => exact False.elim (not_paymentGraph_adj_inl_inl x₀ i j h2)
          | inr c₂ =>
            have hp1 := (paymentGraph_adj_inl_inr x₀ i c₁).mp h1
            have hp2 := (paymentGraph_adj_inl_inr x₀ i c₂).mp h2
            have hcne : c₁ ≠ c₂ := fun h ↦ hne (congrArg Sum.inr h)
            fin_cases i <;> fin_cases c₁ <;> fin_cases c₂ <;> simp_all [x₀]
      | inr c =>
        cases w₁ with
        | inr c' => exact False.elim (not_paymentGraph_adj_inr_inr x₀ c c' h1)
        | inl i₁ =>
          cases w₂ with
          | inr c' => exact False.elim (not_paymentGraph_adj_inr_inr x₀ c c' h2)
          | inl i₂ =>
            have hp1 := (paymentGraph_adj_inr_inl x₀ c i₁).mp h1
            have hp2 := (paymentGraph_adj_inr_inl x₀ c i₂).mp h2
            have hine : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
            fin_cases c <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [x₀]
    have hlen3 : 3 ≤ q.length := hq.three_le_length
    have hlen4 : 4 ≤ q.length := by
      by_contra hlt
      have hL3 : q.length = 3 := by omega
      have ha01 := q.adj_getVert_succ (i := 0) (by omega)
      have ha12 := q.adj_getVert_succ (i := 1) (by omega)
      have ha23 := q.adj_getVert_succ (i := 2) (by omega)
      have h30 : q.getVert 3 = q.getVert 0 := by
        calc
          q.getVert 3 = q.getVert q.length := congrArg q.getVert hL3.symm
          _ = q.getVert 0 := by
            rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      rw [h30] at ha23
      cases h0 : q.getVert 0 <;> cases h1 : q.getVert 1 <;> cases h2 : q.getVert 2 <;>
        rw [h0, h1] at ha01 <;> rw [h1, h2] at ha12 <;> rw [h2, h0] at ha23
      all_goals first
        | exact not_paymentGraph_adj_inl_inl x₀ _ _ ha01
        | exact not_paymentGraph_adj_inr_inr x₀ _ _ ha01
        | exact not_paymentGraph_adj_inl_inl x₀ _ _ ha12
        | exact not_paymentGraph_adj_inr_inr x₀ _ _ ha12
        | exact not_paymentGraph_adj_inl_inl x₀ _ _ ha23
        | exact not_paymentGraph_adj_inr_inr x₀ _ _ ha23
    have h0_eq_L : q.getVert 0 = q.getVert q.length := by
      rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    have hne_13 : q.getVert 1 ≠ q.getVert 3 := fun h ↦ by
      have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega) h; omega
    have hne_24 : q.getVert 2 ≠ q.getVert 4 := fun h ↦ by
      have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega) h; omega
    have hne_02 : q.getVert 0 ≠ q.getVert 2 := fun h ↦ by
      rw [h0_eq_L] at h
      have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega) h; omega
    have ha01 := q.adj_getVert_succ (i := 0) (by omega)
    have ha12 := q.adj_getVert_succ (i := 1) (by omega)
    have ha23 := q.adj_getVert_succ (i := 2) (by omega)
    have ha34 := q.adj_getVert_succ (i := 3) (by omega)
    by_cases h1 : q.getVert 1 = Sum.inr 1
    · have h2_ne : q.getVert 2 ≠ Sum.inr 1 := fun h ↦ by
        have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega)
          (h1.trans h.symm)
        omega
      have h3_ne : q.getVert 3 ≠ Sum.inr 1 := fun h ↦ by
        have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega)
          (h1.trans h.symm)
        omega
      have h4_ne : q.getVert 4 ≠ Sum.inr 1 := fun h ↦ by
        have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega)
          (h1.trans h.symm)
        omega
      rcases hdeg (q.getVert 3) h3_ne (q.getVert 2) (q.getVert 4) ha23.symm ha34 hne_24 with
        heq | heq
      · exact h2_ne heq
      · exact h4_ne heq
    · rcases hdeg (q.getVert 1) h1 (q.getVert 0) (q.getVert 2) ha01.symm ha12 hne_02 with
        h0eq | h2eq
      · have hLeq : q.getVert q.length = Sum.inr 1 := h0_eq_L.symm.trans h0eq
        have h2_ne : q.getVert 2 ≠ Sum.inr 1 := fun h ↦ by
          have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega)
            (hLeq.trans h.symm)
          omega
        have h3_ne : q.getVert 3 ≠ Sum.inr 1 := fun h ↦ by
          have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega)
            (hLeq.trans h.symm)
          omega
        rcases hdeg (q.getVert 2) h2_ne (q.getVert 1) (q.getVert 3) ha12.symm ha23 hne_13 with
          heq | heq
        · exact h1 heq
        · exact h3_ne heq
      · have h0_ne : q.getVert 0 ≠ Sum.inr 1 := fun h ↦ by
          have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega)
            (h2eq.trans (h0_eq_L.symm.trans h).symm); omega
        have hlast_ne : q.getVert (q.length - 1) ≠ Sum.inr 1 := fun h ↦ by
          have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega)
            (h2eq.trans h.symm)
          omega
        have ha_last : (paymentGraph x₀).Adj (q.getVert (q.length - 1)) (q.getVert 0) := by
          have h1' := q.adj_getVert_succ (i := q.length - 1) (by omega)
          have hidx : q.length - 1 + 1 = q.length := by omega
          rw [hidx, SimpleGraph.Walk.getVert_length] at h1'
          rw [SimpleGraph.Walk.getVert_zero]
          exact h1'
        have h1_last_ne : q.getVert 1 ≠ q.getVert (q.length - 1) := fun h ↦ by
          have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega) h; omega
        rcases hdeg (q.getVert 0) h0_ne (q.getVert 1) (q.getVert (q.length - 1))
          ha01 ha_last.symm h1_last_ne with heq | heq
        · exact h1 heq
        · exact hlast_ne heq
  refine ⟨d, x₀, p, hceei, hacyc, fun _ c ↦ hp_pos c, 1, ?_⟩
  let hcov := phase1_choreNeighbors_nonempty hn hm le_rfl hceei
  let sEnd := phase1 p ε x₀
  let Y := phase2 hm p ε hcov sEnd.Y
  have hY1_init : ∀ i : Fin 3, (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩).Y i =
      if i = 0 then {0} else if i = 1 then {2} else {3} := by
    intro i; fin_cases i <;>
      (ext c; rw [mem_phase1Step1_Y]; fin_cases c <;> norm_num [x₀])
  have hno_step2 : ∀ i c, ¬ step2Cond p ε (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩).Y i c := by
    intro i c hcond
    have h1 := hcond c (Finset.mem_insert_self c _)
    have hsub : (insert c ((phase1Step1 ⟨x₀, fun _ ↦ ∅⟩).Y i)).erase c ⊆
        (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩).Y i := by
      intro x hx
      have h1' := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp h1'.2).resolve_left h1'.1
    have h2 : bundlePayment p
        ((insert c ((phase1Step1 ⟨x₀, fun _ ↦ ∅⟩).Y i)).erase c) ≤ 1 - ε := by
      calc
        bundlePayment p ((insert c ((phase1Step1 ⟨x₀, fun _ ↦ ∅⟩).Y i)).erase c)
            ≤ bundlePayment p ((phase1Step1 ⟨x₀, fun _ ↦ ∅⟩).Y i) :=
              bundlePayment_mono (fun c' ↦ (hp_pos c').le) hsub
        _ ≤ 1 - ε := by
              rw [hY1_init i]
              fin_cases i <;> norm_num [bundlePayment_singleton, p, hε_val]
    linarith
  have hstep2_id : phase1Step2 p ε (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩) = phase1Step1 ⟨x₀, fun _ ↦ ∅⟩ :=
    phase1Step2_eq_of_forall_not_step2Cond p ε _ hno_step2
  have hhas1 : hasUnallocatedUnitChore ⟨x₀, fun _ ↦ ∅⟩ := by
    refine ⟨0, fun _ ↦ Finset.notMem_empty _, ?_⟩
    have hcn : choreNeighbors x₀ 0 = {0} := by
      ext i; fin_cases i <;> simp [mem_choreNeighbors, x₀]
    rw [hcn]; rfl
  have hno_has2 : ¬ hasUnallocatedUnitChore (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩) := by
    rintro ⟨c, hc_un, hc_deg⟩
    fin_cases c
    · exact hc_un 0 (by rw [hY1_init 0]; simp)
    · have hcn : choreNeighbors x₀ 1 = Finset.univ := by
        ext i; fin_cases i <;> norm_num [mem_choreNeighbors, x₀]
      change (choreNeighbors (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩).y 1).card = 1 at hc_deg
      rw [phase1Step1_y, hcn] at hc_deg
      exact absurd hc_deg (by decide)
    · exact hc_un 1 (by rw [hY1_init 1]; simp)
    · exact hc_un 2 (by rw [hY1_init 2]; simp)
  have hsEnd_eq : sEnd = phase1Step1 ⟨x₀, fun _ ↦ ∅⟩ := by
    have hno_has2' :
        ¬ hasUnallocatedUnitChore (phase1Step2 p ε (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩)) := by
      rwa [hstep2_id]
    exact (phase1_eq_of_one_step hm p ε x₀ hhas1 hno_has2').trans hstep2_id
  have hsEnd_y : sEnd.y = x₀ := by rw [hsEnd_eq, phase1Step1_y]
  have hroot_all : ∀ v : Fin 3 ⊕ Fin 4, compRoot hcov v = 0 := by
    have h01 : (paymentGraph sEnd.y).Adj (Sum.inl 0) (Sum.inr 1) := by
      rw [paymentGraph_adj_inl_inr, hsEnd_y]; norm_num [x₀]
    have h11 : (paymentGraph sEnd.y).Adj (Sum.inl 1) (Sum.inr 1) := by
      rw [paymentGraph_adj_inl_inr, hsEnd_y]; norm_num [x₀]
    have h21 : (paymentGraph sEnd.y).Adj (Sum.inl 2) (Sum.inr 1) := by
      rw [paymentGraph_adj_inl_inr, hsEnd_y]; norm_num [x₀]
    have h00 : (paymentGraph sEnd.y).Adj (Sum.inl 0) (Sum.inr 0) := by
      rw [paymentGraph_adj_inl_inr, hsEnd_y]; norm_num [x₀]
    have h12 : (paymentGraph sEnd.y).Adj (Sum.inl 1) (Sum.inr 2) := by
      rw [paymentGraph_adj_inl_inr, hsEnd_y]; norm_num [x₀]
    have h23 : (paymentGraph sEnd.y).Adj (Sum.inl 2) (Sum.inr 3) := by
      rw [paymentGraph_adj_inl_inr, hsEnd_y]; norm_num [x₀]
    have hr0 : compRoot hcov (Sum.inl 0) = 0 := by
      have hle : compRoot hcov (Sum.inl 0) ≤ 0 := by
        dsimp only [compRoot, compRootOfComp]
        apply Finset.min'_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 3), rfl⟩
      exact Fin.le_zero_iff.mp hle
    intro v
    cases v with
    | inl i =>
      fin_cases i
      · exact hr0
      · exact (compRoot_eq_of_adj hcov h11).trans ((compRoot_eq_of_adj hcov h01).symm.trans hr0)
      · exact (compRoot_eq_of_adj hcov h21).trans ((compRoot_eq_of_adj hcov h01).symm.trans hr0)
    | inr c =>
      fin_cases c
      · exact (compRoot_eq_of_adj hcov h00.symm).trans hr0
      · exact (compRoot_eq_of_adj hcov h01.symm).trans hr0
      · exact (compRoot_eq_of_adj hcov h12.symm).trans
          ((compRoot_eq_of_adj hcov h11).trans ((compRoot_eq_of_adj hcov h01).symm.trans hr0))
      · exact (compRoot_eq_of_adj hcov h23.symm).trans
          ((compRoot_eq_of_adj hcov h21).trans ((compRoot_eq_of_adj hcov h01).symm.trans hr0))
  have hacyc_s : (paymentGraph sEnd.y).IsAcyclic := hsEnd_y ▸ hacyc
  have hdep0 : treeDepth hcov (Sum.inl 0) = 0 :=
    treeDepth_root_eq_zero hacyc_s hcov (hroot_all (Sum.inl 0)).symm
  have hdep_c1 : treeDepth hcov (Sum.inr 1) = 1 := by
    have h01 : 0 < sEnd.y 0 1 := by rw [hsEnd_y]; norm_num [x₀]
    rcases edge_parent_or_child hacyc_s hcov hm h01 with ⟨_, hdep⟩ | ⟨hnr, _, _⟩
    · omega
    · exact absurd (hroot_all (Sum.inl 0)).symm hnr
  have hpc1 : parentChore hcov hm 1 = 1 ∧ treeDepth hcov (Sum.inl 1) = 2 := by
    have h11 : 0 < sEnd.y 1 1 := by rw [hsEnd_y]; norm_num [x₀]
    rcases edge_parent_or_child hacyc_s hcov hm h11 with ⟨_, hdep⟩ | ⟨_, hpc, hdep⟩
    · have h0 : treeDepth hcov (Sum.inl 1) = 0 := by omega
      have hnil := SimpleGraph.Walk.length_eq_zero_iff.mp h0
      have heq := SimpleGraph.Walk.Nil.eq hnil
      rw [hroot_all (Sum.inl 1)] at heq
      exact absurd (Sum.inl.inj heq) (by decide)
    · exact ⟨hpc, by omega⟩
  have hdep2 : treeDepth hcov (Sum.inl 2) = 2 := by
    have h21 : 0 < sEnd.y 2 1 := by rw [hsEnd_y]; norm_num [x₀]
    rcases edge_parent_or_child hacyc_s hcov hm h21 with ⟨_, hdep⟩ | ⟨_, _, hdep⟩
    · have h0 : treeDepth hcov (Sum.inl 2) = 0 := by omega
      have hnil := SimpleGraph.Walk.length_eq_zero_iff.mp h0
      have heq := SimpleGraph.Walk.Nil.eq hnil
      rw [hroot_all (Sum.inl 2)] at heq
      exact absurd (Sum.inl.inj heq) (by decide)
    · omega
  have hbfs : bfsAgents hcov = [0, 1, 2] := by
    have hfin : List.finRange 3 = [0, 1, 2] := by decide
    have hperm : (bfsAgents hcov).Perm [0, 1, 2] := hfin ▸ bfsAgents_perm hcov
    have hpw012 : ([0, 1, 2] : List (Fin 3)).Pairwise fun i j ↦
        treeDepth hcov (Sum.inl i) < treeDepth hcov (Sum.inl j) ∨
        (treeDepth hcov (Sum.inl i) = treeDepth hcov (Sum.inl j) ∧ i ≤ j) := by
      simp [hdep0, hpc1.2, hdep2]
    refine hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ ?_) (bfsAgents_pairwise_lex hcov) hpw012
    rcases hab with h1 | ⟨_, hle1⟩ <;> rcases hba with h2 | ⟨he2, hle2⟩
    · omega
    · omega
    · omega
    · exact le_antisymm hle1 hle2
  have hstep0 : phase2AgentStep hcov hm p ε sEnd.Y 0 = sEnd.Y := by
    funext j
    dsimp only [phase2AgentStep]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, ite_eq_left (hroot_all (Sum.inl 0)).symm]
      have hge : ¬ bundlePayment p (sEnd.Y 0) < 1 - ε := by
        rw [hsEnd_eq, hY1_init 0, ite_eq_left rfl, bundlePayment_singleton]
        norm_num [p, hε_val]
      cases hL : ((List.finRange 4).filter fun c ↦ c ∈ childrenChores hcov 0 ∧ c ∉ sEnd.Y 0) with
      | nil => rfl
      | cons c rest =>
        dsimp only [greedyAdd]
        rw [ite_eq_right hge]
    · rw [ite_eq_right hj0]
  have hY1_final : Y 1 = {1, 2} := by
    have hY_eq : Y = phase2AgentStep hcov hm p ε
        (phase2AgentStep hcov hm p ε (phase2AgentStep hcov hm p ε sEnd.Y 0) 1) 2 := by
      simp [Y, phase2, hbfs]
    rw [hY_eq, hstep0]
    have h2ne1 : (1 : Fin 3) ≠ 2 := by decide
    have hstep2_1 : (phase2AgentStep hcov hm p ε
        (phase2AgentStep hcov hm p ε sEnd.Y 1) 2) 1 =
        (phase2AgentStep hcov hm p ε sEnd.Y 1) 1 := by
      dsimp only [phase2AgentStep]; rw [ite_eq_right h2ne1]
    rw [hstep2_1]
    dsimp only [phase2AgentStep]
    rw [ite_eq_left rfl, ite_eq_right (by rw [hroot_all (Sum.inl 1)]; decide)]
    rw [hpc1.1]
    have hc1_unalloc : ∀ j : Fin 3, (1 : Fin 4) ∉ sEnd.Y j := by
      intro j; rw [hsEnd_eq, hY1_init j]; fin_cases j <;> decide
    rw [ite_eq_left hc1_unalloc]
    have hS1_eq : insert (1 : Fin 4) (sEnd.Y 1) = {1, 2} := by
      rw [hsEnd_eq, hY1_init 1]; decide
    rw [hS1_eq]
    have hge12 : ¬ bundlePayment p ({1, 2} : Finset (Fin 4)) < 1 - ε := by
      rw [bundlePayment_pair p (by decide : (1 : Fin 4) ≠ 2)]
      norm_num [p, hε_val]
    have hS2_eq : greedyAdd p ε
        ((List.finRange 4).filter fun c ↦
          c ∈ childrenChores hcov 1 ∧ c ∉ ({1, 2} : Finset (Fin 4)))
        ({1, 2} : Finset (Fin 4)) = {1, 2} := by
      cases hL : ((List.finRange 4).filter fun c ↦
          c ∈ childrenChores hcov 1 ∧ c ∉ ({1, 2} : Finset (Fin 4))) with
      | nil => rfl
      | cons c rest => dsimp only [greedyAdd]; rw [ite_eq_right hge12]
    rw [hS2_eq, ite_eq_right hge12]
  intro c hc
  change c ∈ Y 1 at hc
  change ¬ bundlePayment p ((Y 1).erase c) < 1 - ε
  rw [hY1_final] at hc ⊢
  rcases Finset.mem_insert.mp hc with rfl | hc2
  · have her : ({1, 2} : Finset (Fin 4)).erase 1 = {2} := by decide
    rw [her, bundlePayment_singleton]
    norm_num [p, hε_val]
  · rw [Finset.mem_singleton.mp hc2]
    have her : ({1, 2} : Finset (Fin 4)).erase 2 = {1} := by decide
    rw [her, bundlePayment_singleton]
    norm_num [p, hε_val]

/-- For any covering bundle family `Y`, `surplusCount Y = (∑ i, (Y i).card) - m`. -/
theorem surplusCount_of_complete {n m : ℕ} {Y : Fin n → Finset (Fin m)}
    (hcov : ∀ c : Fin m, ∃ i : Fin n, c ∈ Y i) :
    surplusCount Y = (∑ i : Fin n, (Y i).card) - m := by
  have huniv : Finset.univ.biUnion Y = Finset.univ := by ext c; simp [hcov c]
  simp only [surplusCount, huniv, Finset.card_univ, Fintype.card_fin]

end Papers.arxiv_2305_04788
