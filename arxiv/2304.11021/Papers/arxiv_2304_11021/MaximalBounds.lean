module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Edge-Maximality Bounds and Order-8 4-Regular Graphs for arXiv:2304.11021

This module formalizes the first part of Section 2 (`sec:maximal`) of G. Erskine, T. Griggs,
R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`), together with
reusable closed-Eulerian-circuit visit-counting lemmas and concrete `walkFromList` circuit
verification helpers:

1. **Visit-counting along closed Eulerian trails**:
   - `two_mul_card_getVert_eq_degree`: an Eulerian circuit visits every vertex `v` exactly
     `G.degree v / 2` times across `Fin C.length`.
   - `two_mul_card_interior_getVert_eq_degree_of_ne` and
     `two_mul_card_interior_getVert_add_two_eq_degree`: interior visit counts on
     `Finset.Ico 1 C.length`.
2. **Concrete `walkFromList` verification helpers**:
   - `isEulerian_walkFromList_of_checks` and `areAvoidingWalks_walkFromList_of_checks` verify
     explicit circuits and avoiding pairs directly via boolean step checks.
3. **Edge-maximality upper bounds**:
   - `oddnvaln_one`: no doubly Eulerian graph of odd order `n ≥ 3` has a vertex of valency `n - 1`
     (with corollary `degree_le_sub_three_of_isDoublyEulerian_of_odd`).
   - `evennvaln_two`: no doubly Eulerian graph of even order `n ≥ 4` has a vertex of valency
     `n - 2` (with corollary `degree_le_sub_four_of_isDoublyEulerian_of_even`).
4. **4-regular graphs of order 8**:
   - `doublyOrder8_a_isRegularOfDegree_four`..`doublyOrder8_e_isDoublyEulerian` (Figure
     `fig:doubly_8`, including `doublyOrder8_e ≃g completeEquipartiteGraph 2 4`).
   - `complementCube_isRegularOfDegree_four`, `complementCube_isEulerianGraph`, and
     `not_isDoublyEulerian_complementCube` (Figure `fig:notdoubly_8`).

## Main declarations

- `Papers.arxiv_2304_11021.two_mul_card_getVert_eq_degree`
- `Papers.arxiv_2304_11021.oddnvaln_one`,
  `Papers.arxiv_2304_11021.degree_le_sub_three_of_isDoublyEulerian_of_odd`
- `Papers.arxiv_2304_11021.evennvaln_two`,
  `Papers.arxiv_2304_11021.degree_le_sub_four_of_isDoublyEulerian_of_even`
- `Papers.arxiv_2304_11021.doublyOrder8_a_isDoublyEulerian`,
  `Papers.arxiv_2304_11021.doublyOrder8_b_isDoublyEulerian`,
  `Papers.arxiv_2304_11021.doublyOrder8_c_isDoublyEulerian`,
  `Papers.arxiv_2304_11021.doublyOrder8_d_isDoublyEulerian`,
  `Papers.arxiv_2304_11021.doublyOrder8_e_isDoublyEulerian`,
  `Papers.arxiv_2304_11021.doublyOrder8_e_iso_completeEquipartiteGraph`
- `Papers.arxiv_2304_11021.complementCube_isEulerianGraph`,
  `Papers.arxiv_2304_11021.not_isDoublyEulerian_complementCube`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 103-141):
- `\label{oddnvaln-1}`: `Papers.arxiv_2304_11021.oddnvaln_one`.
- `\label{evennvaln-2}`: `Papers.arxiv_2304_11021.evennvaln_two`.
- `\label{fig:doubly_8}`: `doublyOrder8_a..e` regularity and doubly Eulerian proofs.
- `\label{fig:notdoubly_8}`: `complementCube` regularity, Eulerianity, and non-doubly-Eulerian
  proof (`not_isDoublyEulerian_complementCube`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Visit-counting along closed Eulerian trails -/

section VisitCounting

private lemma card_filter_succ_getVert {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (C : G.Walk u u) (hpos : 0 < C.length) (v : V) :
    (Finset.univ.filter fun i : Fin C.length ↦ C.getVert (i.1 + 1) = v).card =
      (Finset.univ.filter fun i : Fin C.length ↦ C.getVert i.1 = v).card := by
  have hget : ∀ i : Fin C.length, C.getVert ((i.1 + 1) % C.length) = C.getVert (i.1 + 1) :=
    fun i ↦ by
      by_cases hlt : i.1 + 1 < C.length
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show i.1 + 1 = C.length by omega, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
  refine Finset.card_bij
    (fun i _ ↦ (⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ : Fin C.length))
    (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_) fun j hj ↦ ?_
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by dsimp only; rw [hget i]; exact hi.2⟩
  · have hval : (i.1 + 1) % C.length = (j.1 + 1) % C.length := congrArg Fin.val hij
    refine Fin.ext ?_
    by_cases hi : i.1 + 1 < C.length <;> by_cases hj : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
    · rw [Nat.mod_eq_of_lt hi, show j.1 + 1 = C.length by omega, Nat.mod_self] at hval; omega
    · rw [show i.1 + 1 = C.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
    · omega
  · rw [Finset.mem_filter] at hj
    let i : Fin C.length := ⟨if j.1 = 0 then C.length - 1 else j.1 - 1, by split_ifs <;> omega⟩
    have hstep : (i.1 + 1) % C.length = j.1 := by
      dsimp only [i]; split_ifs with hj0
      · rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self, hj0]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hstep⟩
    rw [← hget i, hstep]; exact hj.2

/-- Along any closed Eulerian circuit `C : G.Walk u u`, the number of indices `i : Fin C.length`
with `C.getVert i.1 = v` satisfies `2 * count = G.degree v`. -/
theorem two_mul_card_getVert_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {C : G.Walk u u} (hC : C.IsEulerian)
    (v : V) :
    2 * (Finset.univ.filter fun i : Fin C.length ↦ C.getVert i.1 = v).card = G.degree v := by
  by_cases hlen0 : C.length = 0
  · have hnil : C = Walk.nil := by
      cases C with
      | nil => rfl
      | cons _ _ => simp at hlen0
    have hbot : G = ⊥ := hC.nil_iff.mp (by subst hnil; simp)
    have hdeg0 : G.degree v = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      rw [hbot] at hadj
      exact hadj
    simp [hlen0, hdeg0]
  · have hpos : 0 < C.length := Nat.pos_of_ne_zero hlen0
    have hnd : C.edges.Nodup := hC.isTrail.edges_nodup
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin C.length ↦ C.getVert i.1 = v)
        (Finset.univ.filter fun i : Fin C.length ↦ C.getVert (i.1 + 1) = v) :=
      Finset.disjoint_left.mpr fun i hiA hiB ↦ by
        rw [Finset.mem_filter] at hiA hiB
        have hadj := C.adj_getVert_succ i.2
        rw [hiA.2, hiB.2] at hadj
        exact G.loopless.irrefl v hadj
    have hbij :
        ((Finset.univ.filter fun i : Fin C.length ↦ C.getVert i.1 = v) ∪
          (Finset.univ.filter fun i : Fin C.length ↦ C.getVert (i.1 + 1) = v)).card =
          G.degree v := by
      rw [← card_incidenceFinset_eq_degree]
      refine Finset.card_bij
        (fun i _ ↦ C.edges[i.1]'(by rw [Walk.length_edges]; exact i.2))
        (fun i hi ↦ ?_)
        (fun _ _ _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij))
        fun e he ↦ ?_
      · rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hi
        have hmem_e : C.edges[i.1]'(by rw [Walk.length_edges]; exact i.2) ∈ G.edgeSet :=
          C.edges_subset_edgeSet (List.getElem_mem _)
        have hv_in : v ∈ C.edges[i.1]'(by rw [Walk.length_edges]; exact i.2) := by
          rw [Walk.getElem_edges]
          rcases hi with ⟨_, h1⟩ | ⟨_, h2⟩
          exacts [h1 ▸ Sym2.mem_mk_left _ _, h2 ▸ Sym2.mem_mk_right _ _]
        rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]
        exact ⟨hmem_e, hv_in⟩
      · rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset] at he
        let i : Fin C.length := ⟨C.edges.idxOf e, by
          rw [← Walk.length_edges]
          exact List.idxOf_lt_length_of_mem (hC.mem_edges_iff.mpr he.1)⟩
        have he_eq : C.edges[i.1]'(by rw [Walk.length_edges]; exact i.2) = e := List.getElem_idxOf _
        have hv_mem : v ∈ s(C.getVert i.1, C.getVert (i.1 + 1)) := by
          rw [← Walk.getElem_edges (by rw [Walk.length_edges]; exact i.2), he_eq]
          exact he.2
        refine ⟨i, ?_, he_eq⟩
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases Sym2.mem_iff.mp hv_mem with hv1 | hv2
        exacts [Or.inl ⟨Finset.mem_univ _, hv1.symm⟩, Or.inr ⟨Finset.mem_univ _, hv2.symm⟩]
    rw [Finset.card_union_of_disjoint hdisj, card_filter_succ_getVert C hpos v] at hbij
    omega

private lemma card_interior_getVert_eq_fin_of_ne {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (C : G.Walk u u) (hne : v ≠ u) :
    ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = v).card =
      (Finset.univ.filter fun i : Fin C.length ↦ C.getVert i.1 = v).card := by
  refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    fun j hj ↦ ?_
  have hjv : C.getVert j.1 = v := (Finset.mem_filter.mp hj).2
  have hj0 : j.1 ≠ 0 := fun h0 ↦ hne (by rw [← hjv, h0, Walk.getVert_zero])
  exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, j.2⟩, hjv⟩,
    Fin.ext rfl⟩

private lemma card_interior_getVert_add_one_eq_fin_self {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} (C : G.Walk u u) (hpos : 0 < C.length) :
    ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = u).card + 1 =
      (Finset.univ.filter fun i : Fin C.length ↦ C.getVert i.1 = u).card := by
  let S := Finset.univ.filter fun i : Fin C.length ↦ C.getVert i.1 = u
  have h0_mem : (⟨0, hpos⟩ : Fin C.length) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hcard_erase : (S.erase ⟨0, hpos⟩).card =
      ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = u).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) fun i hi ↦ ?_
    · obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp hj
      have hj0 : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj0, j.2⟩, (Finset.mem_filter.mp hmem).2⟩
    · obtain ⟨hi_ico, hiu⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi_ico
      refine ⟨⟨i, hilt⟩, Finset.mem_erase.mpr ⟨fun h0 ↦ ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu⟩⟩, rfl⟩
      have : i = 0 := congrArg Fin.val h0
      omega
  rw [← hcard_erase, Finset.card_erase_add_one h0_mem]

/-- For `v ≠ u`, twice the number of interior steps `i ∈ [1, C.length)` where an Eulerian circuit
`C : G.Walk u u` visits `v` equals `G.degree v`. -/
theorem two_mul_card_interior_getVert_eq_degree_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {C : G.Walk u u} (hC : C.IsEulerian)
    (hne : v ≠ u) :
    2 * ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = v).card = G.degree v := by
  rw [card_interior_getVert_eq_fin_of_ne C hne]
  exact two_mul_card_getVert_eq_degree hC v

/-- For the base vertex `u`, twice the number of interior visits plus two equals `G.degree u`
whenever `0 < C.length`. -/
theorem two_mul_card_interior_getVert_add_two_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {C : G.Walk u u} (hC : C.IsEulerian)
    (hpos : 0 < C.length) :
    2 * ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = u).card + 2 = G.degree u := by
  have h := card_interior_getVert_add_one_eq_fin_self C hpos
  have hd := two_mul_card_getVert_eq_degree hC u
  omega

/-- An Eulerian circuit `C : G.Walk u u` visits every vertex `v ≠ u` of positive degree at some
interior step `1 ≤ i < C.length`. -/
theorem exists_interior_getVert_eq_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {C : G.Walk u u} (hC : C.IsEulerian)
    (hne : v ≠ u) (hdeg : 0 < G.degree v) :
    ∃ i : ℕ, 1 ≤ i ∧ i < C.length ∧ C.getVert i = v := by
  have hcard := two_mul_card_interior_getVert_eq_degree_of_ne hC hne
  have hpos : 0 < ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = v).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨hi_ico, hiv⟩ := Finset.mem_filter.mp hi
  obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi_ico
  exact ⟨i, hi1, hilt, hiv⟩

/-- An Eulerian circuit `C : G.Walk u u` visits its base vertex `u` at some interior step
`1 ≤ i < C.length` whenever `4 ≤ G.degree u`. -/
theorem exists_interior_getVert_eq_self {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {C : G.Walk u u} (hC : C.IsEulerian)
    (hdeg : 4 ≤ G.degree u) :
    ∃ i : ℕ, 1 ≤ i ∧ i < C.length ∧ C.getVert i = u := by
  have hpos : 0 < C.length := by
    rw [hC.length_eq_card_edgeFinset]
    exact Finset.card_pos.mpr (by
      have hne := (G.degree_pos_iff_exists_adj u).mp (by omega)
      obtain ⟨w, hw⟩ := hne
      exact ⟨s(u, w), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩)
  have hcard := two_mul_card_interior_getVert_add_two_eq_degree hC hpos
  have hcpos : 0 < ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = u).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcpos
  obtain ⟨hi_ico, hiu⟩ := Finset.mem_filter.mp hi
  obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi_ico
  exact ⟨i, hi1, hilt, hiu⟩

end VisitCounting

/-! ### Fast `O(m log m)` `walkFromList` Eulerian & avoiding verification helpers -/

section WalkListCheckers

/-- Linear check that `u :: vs` is a chain of edges for a boolean adjacency predicate `adj`. -/
@[expose] def adjChain {V : Type*} (adj : V → V → Bool) : V → List V → Bool
  | _, [] => true
  | u, v :: vs => adj u v && adjChain adj v vs

theorem adjChain_to_hadj {V : Type*} {G : SimpleGraph V} (adj : V → V → Bool)
    (hadj_iff : ∀ a b, adj a b = true → G.Adj a b) :
    ∀ (u : V) (vs : List V), adjChain adj u vs = true →
      ∀ i (hi : i < vs.length), G.Adj ((u :: vs)[i]'(by simp; omega)) (vs[i]'hi)
  | _, [], _ => fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
  | u, v :: vs, h => by
    simp only [adjChain, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact hadj_iff u v h.1
    | succ i' => exact adjChain_to_hadj adj hadj_iff v vs h.2 i' (Nat.lt_of_succ_lt_succ hi)

/-- Check whether the unordered pair `{a, b}` appears as an edge step along `u :: vs`. -/
@[expose] def hasEdgeStep {V : Type*} (eqb : V → V → Bool) (a b : V) : V → List V → Bool
  | _, [] => false
  | u, v :: vs => ((eqb a u && eqb b v) || (eqb a v && eqb b u)) || hasEdgeStep eqb a b v vs

private lemma hasEdgeStep_false_of_mem {V : Type*} (eqb : V → V → Bool)
    (heqb : ∀ x : V, eqb x x = true) (a b : V) :
    ∀ (u : V) (vs : List V), hasEdgeStep eqb a b u vs = false →
      ∀ p ∈ (u :: vs).zip vs, s(a, b) ≠ s(p.1, p.2)
  | _, [], _, _, hp => by simp at hp
  | u, v :: vs, h, p, hp => by
    simp only [hasEdgeStep, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
    rcases List.mem_cons.mp hp with rfl | hp'
    · intro hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h.1.1 with ha | hb
        · exact Bool.false_ne_true (ha ▸ heqb a)
        · exact Bool.false_ne_true (hb ▸ heqb b)
      · rcases h.1.2 with ha | hb
        · exact Bool.false_ne_true (ha ▸ heqb a)
        · exact Bool.false_ne_true (hb ▸ heqb b)
    · exact hasEdgeStep_false_of_mem eqb heqb a b v vs h.2 p hp'

/-- Check that `u :: vs` traverses pairwise distinct unordered edges. -/
@[expose] def walkEdgesNodup {V : Type*} (eqb : V → V → Bool) : V → List V → Bool
  | _, [] => true
  | u, v :: vs => !(hasEdgeStep eqb u v v vs) && walkEdgesNodup eqb v vs

private lemma nodup_edges_of_walkEdgesNodup {V : Type*} (eqb : V → V → Bool)
    (heqb : ∀ x : V, eqb x x = true) :
    ∀ (u : V) (vs : List V), walkEdgesNodup eqb u vs = true →
      (((u :: vs).zip vs).map fun p ↦ s(p.1, p.2)).Nodup
  | _, [], _ => List.nodup_nil
  | u, v :: vs, h => by
    simp only [walkEdgesNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, nodup_edges_of_walkEdgesNodup eqb heqb v vs h.2⟩
    rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
    exact hasEdgeStep_false_of_mem eqb heqb u v v vs h.1 p hp hpeq.symm

private lemma isEulerian_copy_local {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v u' v' : V} {p : G.Walk u v} (hp : p.IsEulerian) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsEulerian := by
  subst hu; subst hv; exact hp

/-- Check that `walkFromList vs u hadj` is a closed Eulerian trail starting and ending at `u`,
provided `vs.length = G.edgeFinset.card`. -/
theorem isEulerian_walkFromList_of_checks {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (eqb : V → V → Bool)
    (heqb : ∀ x : V, eqb x x = true) (u : V) (vs : List V)
    (hadj : ∀ i (hi : i < vs.length), G.Adj ((u :: vs)[i]'(by simp; omega)) (vs[i]'hi))
    (hlast : vs.getLastD u = u)
    (hlen : vs.length = G.edgeFinset.card)
    (hnd : walkEdgesNodup eqb u vs = true) :
    ((walkFromList vs u hadj).copy rfl hlast).IsEulerian := by
  let p := walkFromList vs u hadj
  have hnd_edges : p.edges.Nodup := by
    rw [walkFromList_edges u vs hadj]
    exact nodup_edges_of_walkEdgesNodup eqb heqb u vs hnd
  have htrail : p.IsTrail := ⟨hnd_edges⟩
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hcard : G.edgeFinset.card ≤ p.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd_edges, p.length_edges, walkFromList_length, hlen]
  have heq_set : p.edges.toFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have heul : p.IsEulerian := htrail.isEulerian_of_forall_mem fun e he ↦ by
    have he' : e ∈ p.edges.toFinset := heq_set ▸ mem_edgeFinset.mpr he
    exact List.mem_toFinset.mp he'
  exact isEulerian_copy_local heul rfl hlast

/-- Linear check that two vertex lists have the same length and satisfy `avoid a b = true` at
every interior index (excluding the final position `[_], [_]`). -/
@[expose] def listAvoiding {V : Type*} (avoid : V → V → Bool) : List V → List V → Bool
  | [_], [_] => true
  | a :: as, b :: bs => avoid a b && listAvoiding avoid as bs
  | _, _ => false

private lemma listAvoiding_spec {V : Type*} (avoid : V → V → Bool) :
    ∀ (l₁ l₂ : List V), listAvoiding avoid l₁ l₂ = true →
      l₁.length = l₂.length ∧
        ∀ j (hj₁ : j + 1 < l₁.length) (hj₂ : j < l₂.length),
          avoid (l₁[j]'(by omega)) (l₂[j]'hj₂) = true
  | [_], [_], _ => ⟨rfl, fun j hj₁ _ ↦ by simp at hj₁⟩
  | a :: x :: as, b :: y :: bs, h => by
    simp only [listAvoiding, Bool.and_eq_true] at h
    obtain ⟨hlen, hrest⟩ := listAvoiding_spec avoid (x :: as) (y :: bs) h.2
    refine ⟨by simp [hlen], fun j hj₁ hj₂ ↦ ?_⟩
    cases j with
    | zero => exact h.1
    | succ j' =>
      exact hrest j' (by simp only [List.length_cons] at hj₁ ⊢; omega)
        (by simp only [List.length_cons] at hj₂ ⊢; omega)
  | [], [], h => by simp [listAvoiding] at h
  | [], _ :: _, h => by simp [listAvoiding] at h
  | _ :: _, [], h => by simp [listAvoiding] at h
  | [_], _ :: _ :: _, h => by simp [listAvoiding] at h
  | _ :: _ :: _, [_], h => by simp [listAvoiding] at h

/-- Verify in linear `O(m)` kernel time that two `walkFromList` walks avoid one another. -/
theorem areAvoidingWalks_walkFromList_of_checks {V : Type*} {G : SimpleGraph V}
    (avoid : V → V → Bool)
    (havoid : ∀ a b, avoid a b = true → a ≠ b ∧ ¬ G.Adj a b)
    (u : V) (vs₁ vs₂ : List V)
    (hadj₁ : ∀ i (hi : i < vs₁.length), G.Adj ((u :: vs₁)[i]'(by simp; omega)) (vs₁[i]'hi))
    (hadj₂ : ∀ i (hi : i < vs₂.length), G.Adj ((u :: vs₂)[i]'(by simp; omega)) (vs₂[i]'hi))
    (hlast₁ : vs₁.getLastD u = u) (hlast₂ : vs₂.getLastD u = u)
    (hcheck : listAvoiding avoid vs₁ vs₂ = true) :
    G.AreAvoidingWalks
      ((walkFromList vs₁ u hadj₁).copy rfl hlast₁)
      ((walkFromList vs₂ u hadj₂).copy rfl hlast₂) := by
  obtain ⟨hlen, hspec⟩ := listAvoiding_spec avoid vs₁ vs₂ hcheck
  refine ⟨by simp [hlen], fun i hi1 hi2 ↦ ?_⟩
  simp only [Walk.length_copy, walkFromList_length] at hi2
  have hget1 : ((walkFromList vs₁ u hadj₁).copy rfl hlast₁).getVert i =
      vs₁[i - 1]'(by omega) := by
    rw [Walk.getVert_copy, walkFromList_getVert u vs₁ hadj₁ i (by omega)]
    cases i with
    | zero => omega
    | succ j => simp
  have hget2 : ((walkFromList vs₂ u hadj₂).copy rfl hlast₂).getVert i =
      vs₂[i - 1]'(by omega) := by
    rw [Walk.getVert_copy, walkFromList_getVert u vs₂ hadj₂ i (by omega)]
    cases i with
    | zero => omega
    | succ j => simp
  rw [hget1, hget2]
  exact havoid _ _ (hspec (i - 1) (by omega) (by omega))

end WalkListCheckers

/-! ### Edge-maximality upper bounds (`oddnvaln-1` and `evennvaln-2`) -/

section MaximalDegreeBounds

/-- **Lemma `oddnvaln-1`**: there exists no doubly Eulerian graph of order `n ≥ 3` (in particular
odd order `n ≥ 3`) containing a vertex of valency `n - 1`. -/
theorem oddnvaln_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card V)
    {v : V} (hv : G.degree v = Fintype.card V - 1) : ¬ G.IsDoublyEulerian := by
  intro hdoub
  have huniv : G.IsUniversal v := by
    intro x hx
    by_contra hnot
    have hsub : G.neighborFinset v ⊆ ({v, x} : Finset V)ᶜ := by
      intro y hy
      rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_neighborFinset] at hy
      rintro (h1 | h2)
      · exact G.loopless.irrefl v (h1 ▸ hy)
      · exact hnot (h2 ▸ hy)
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_compl, Finset.card_pair hx] at hcard
    omega
  have hne_exists : ∃ w : V, w ≠ v := by
    by_contra! hall
    have hcard1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by
      rw [hall a, hall b]
    omega
  obtain ⟨w, hwv⟩ := hne_exists
  obtain ⟨C₁, C₂, h1, -, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 w
  have hpos : 0 < G.degree v := by omega
  obtain ⟨i, hi1, hilt, hget⟩ := exists_interior_getVert_eq_of_ne h1 hwv.symm hpos
  have hnot := hav.2 i hi1 hilt
  rw [hget] at hnot
  exact hnot.2 (huniv hnot.1)

/-- Every vertex of a doubly Eulerian graph of odd order `n ≥ 3` has degree at most `n - 3`. -/
theorem degree_le_sub_three_of_isDoublyEulerian_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDoublyEulerian)
    (hodd : Odd (Fintype.card V)) (h3 : 3 ≤ Fintype.card V) (v : V) :
    G.degree v ≤ Fintype.card V - 3 := by
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  have hne : G.degree v ≠ Fintype.card V - 1 := fun h ↦ oddnvaln_one h3 h hG
  have hev_deg : Even (G.degree v) := hG.1.even_degree v
  have hev_sub : Even (Fintype.card V - 1) := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  have hne2 : G.degree v ≠ Fintype.card V - 2 := fun h ↦ by
    rw [h] at hev_deg
    obtain ⟨a, ha⟩ := hev_deg
    obtain ⟨b, hb⟩ := hodd
    omega
  omega

/-- Edge-maximality upper bound for odd order `n ≥ 3`: `2 * |E(G)| ≤ n * (n - 3)`. -/
theorem two_mul_card_edgeFinset_le_of_isDoublyEulerian_of_odd {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDoublyEulerian)
    (hodd : Odd (Fintype.card V)) (h3 : 3 ≤ Fintype.card V) :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 3) := by
  rw [← sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 3) :=
        Finset.sum_le_sum fun v _ ↦ degree_le_sub_three_of_isDoublyEulerian_of_odd hG hodd h3 v
    _ = Fintype.card V * (Fintype.card V - 3) := by simp

private lemma exists_unique_non_adj_of_degree_eq_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : 2 ≤ Fintype.card V)
    {u : V} (hu : G.degree u = Fintype.card V - 2) :
    ∃ v : V, v ≠ u ∧ ¬ G.Adj u v ∧ ∀ x : V, x ≠ u → ¬ G.Adj u x → x = v := by
  let : DecidableEq V := Classical.decEq V
  let S : Finset V := (G.neighborFinset u)ᶜ.erase u
  have hu_mem : u ∈ (G.neighborFinset u)ᶜ := by simp [mem_neighborFinset]
  have hS_card : S.card = 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hu_mem, Finset.card_compl, card_neighborFinset_eq_degree, hu]
    omega
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hS_card
  have hv_mem : v ∈ S := by rw [hv_eq]; exact Finset.mem_singleton_self v
  have hne : v ≠ u := (Finset.mem_erase.mp hv_mem).1
  have hnadj : ¬ G.Adj u v := by
    have := Finset.mem_compl.mp (Finset.mem_erase.mp hv_mem).2
    simpa [mem_neighborFinset] using this
  refine ⟨v, hne, hnadj, fun x hxu hxadj ↦ ?_⟩
  have hx_mem : x ∈ S := Finset.mem_erase.mpr
    ⟨hxu, Finset.mem_compl.mpr (by simpa [mem_neighborFinset] using hxadj)⟩
  rw [hv_eq, Finset.mem_singleton] at hx_mem
  exact hx_mem

/-- **Lemma `evennvaln-2`**: there exists no doubly Eulerian graph of order `n ≥ 4` (in particular
even order `n ≥ 4`) containing a vertex of valency `n - 2`. -/
theorem evennvaln_two {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h4 : 4 ≤ Fintype.card V)
    {u : V} (hu : G.degree u = Fintype.card V - 2) : ¬ G.IsDoublyEulerian := by
  intro hdoub
  obtain ⟨v, hvu, hv_nadj, hv_uniq⟩ := exists_unique_non_adj_of_degree_eq_sub_two (by omega) hu
  have hw_exists : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra! hall
    have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun x _ ↦ by
      by_cases hxu : x = u
      · simp [hxu]
      · simp [hall x hxu]
    have hcard := Finset.card_le_card hsub
    have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨w, hwu, hwv⟩ := hw_exists
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 w
  have hlen12 : C₁.length = C₂.length := hav.1
  let I₁ := (Finset.Ico 1 C₁.length).filter fun i ↦ C₁.getVert i = u
  let I₂ := (Finset.Ico 1 C₂.length).filter fun i ↦ C₂.getVert i = v
  have hsub12 : I₁ ⊆ I₂ := by
    intro i hi
    obtain ⟨hi_ico, hget1⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi_ico
    have hnot := hav.2 i hi1 hilt
    rw [hget1] at hnot
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hi1, hlen12 ▸ hilt⟩, hv_uniq _ hnot.1.symm hnot.2⟩
  have hle_deg : G.degree u ≤ G.degree v := by
    have hc := Finset.card_le_card hsub12
    dsimp only [I₁, I₂] at hc
    have hd1 := two_mul_card_interior_getVert_eq_degree_of_ne h1 hwu.symm
    have hd2 := two_mul_card_interior_getVert_eq_degree_of_ne h2 hwv.symm
    omega
  have hv_le : G.degree v ≤ Fintype.card V - 2 := by
    have hsub : G.neighborFinset v ⊆ ({v, u} : Finset V)ᶜ := by
      intro y hy
      rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_neighborFinset] at hy
      rintro (h1 | h2)
      · exact G.loopless.irrefl v (h1 ▸ hy)
      · exact hv_nadj (h2 ▸ hy).symm
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_compl, Finset.card_pair hvu] at hcard
    omega
  have hv_deg : G.degree v = Fintype.card V - 2 := by omega
  obtain ⟨u', hu'v, _, hu'_uniq⟩ := exists_unique_non_adj_of_degree_eq_sub_two (by omega) hv_deg
  have hu'_eq : u' = u := (hu'_uniq u hvu.symm fun hadj ↦ hv_nadj hadj.symm).symm
  rcases hu'_eq with rfl
  obtain ⟨D₁, D₂, hD1, hD2, hDav⟩ := (isDoublyEulerian_iff.mp hdoub).2 u'
  have hDlen : D₁.length = D₂.length := hDav.1
  let J₁ := (Finset.Ico 1 D₁.length).filter fun i ↦ D₁.getVert i = v
  let J₂ := (Finset.Ico 1 D₂.length).filter fun i ↦ D₂.getVert i = u'
  have hJ_sub : J₁ ⊆ J₂ := by
    intro i hi
    obtain ⟨hi_ico, hget1⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi_ico
    have hnot := hDav.2 i hi1 hilt
    rw [hget1] at hnot
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hi1, hDlen ▸ hilt⟩, hu'_uniq _ hnot.1.symm hnot.2⟩
  have hD2_pos : 0 < D₂.length := by
    rw [hD2.length_eq_card_edgeFinset]
    have hex : 0 < G.degree u' := by omega
    obtain ⟨x, hx⟩ := (G.degree_pos_iff_exists_adj u').mp hex
    exact Finset.card_pos.mpr ⟨s(u', x), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hx)⟩
  have hcJ := Finset.card_le_card hJ_sub
  dsimp only [J₁, J₂] at hcJ
  have hdJ1 := two_mul_card_interior_getVert_eq_degree_of_ne hD1 hvu
  have hdJ2 := two_mul_card_interior_getVert_add_two_eq_degree hD2 hD2_pos
  omega

/-- Every vertex of a doubly Eulerian graph of even order `n ≥ 4` has degree at most `n - 4`. -/
theorem degree_le_sub_four_of_isDoublyEulerian_of_even {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDoublyEulerian)
    (heven : Even (Fintype.card V)) (h4 : 4 ≤ Fintype.card V) (v : V) :
    G.degree v ≤ Fintype.card V - 4 := by
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  have hev_deg : Even (G.degree v) := hG.1.even_degree v
  have hodd_sub1 : Odd (Fintype.card V - 1) := by
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - 1, by omega⟩
  have hne1 : G.degree v ≠ Fintype.card V - 1 := fun h ↦ by
    rw [h] at hev_deg
    exact Nat.not_even_iff_odd.mpr hodd_sub1 hev_deg
  have hne2 : G.degree v ≠ Fintype.card V - 2 := fun h ↦ evennvaln_two h4 h hG
  have hodd_sub3 : Odd (Fintype.card V - 3) := by
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - 2, by omega⟩
  have hne3 : G.degree v ≠ Fintype.card V - 3 := fun h ↦ by
    rw [h] at hev_deg
    exact Nat.not_even_iff_odd.mpr hodd_sub3 hev_deg
  omega

/-- Edge-maximality upper bound for even order `n ≥ 4`: `2 * |E(G)| ≤ n * (n - 4)`. -/
theorem two_mul_card_edgeFinset_le_of_isDoublyEulerian_of_even {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDoublyEulerian)
    (heven : Even (Fintype.card V)) (h4 : 4 ≤ Fintype.card V) :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 4) := by
  rw [← sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 4) :=
        Finset.sum_le_sum fun v _ ↦ degree_le_sub_four_of_isDoublyEulerian_of_even hG heven h4 v
    _ = Fintype.card V * (Fintype.card V - 4) := by simp

end MaximalDegreeBounds

/-! ### Order-8 4-regular graphs (`fig:doubly_8` and `fig:notdoubly_8`) -/

section OrderEightGraphs

/-- Decidable adjacency instance for `doublyOrder8_a`. -/
local instance instMaximalBoundsDoublyOrder8aAdj : DecidableRel doublyOrder8_a.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `doublyOrder8_b`. -/
local instance instMaximalBoundsDoublyOrder8bAdj : DecidableRel doublyOrder8_b.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `doublyOrder8_c`. -/
local instance instMaximalBoundsDoublyOrder8cAdj : DecidableRel doublyOrder8_c.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `doublyOrder8_d`. -/
local instance instMaximalBoundsDoublyOrder8dAdj : DecidableRel doublyOrder8_d.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `doublyOrder8_e`. -/
local instance instMaximalBoundsDoublyOrder8eAdj : DecidableRel doublyOrder8_e.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `complementCube`. -/
local instance instMaximalBoundsComplementCubeAdj : DecidableRel complementCube.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

private lemma fin8_isEulerianGraph_of_checks {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hconn : ∀ v : Fin 8, G.Reachable 0 v) : G.IsEulerianGraph := by
  rw [isEulerianGraph_iff]
  refine ⟨⟨fun u v ↦ (hconn u).symm.trans (hconn v)⟩, fun v ↦ ?_⟩
  rw [hreg v]
  exact ⟨2, rfl⟩

private lemma fin8_avoidingPair_from_lists {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hcard : G.edgeFinset.card = 16) (u : Fin 8) (vs₁ vs₂ : List (Fin 8))
    (hchain₁ : adjChain (fun a b ↦ decide (G.Adj a b)) u vs₁ = true)
    (hchain₂ : adjChain (fun a b ↦ decide (G.Adj a b)) u vs₂ = true)
    (hlast₁ : vs₁.getLastD u = u) (hlast₂ : vs₂.getLastD u = u)
    (hlen₁ : vs₁.length = 16) (hlen₂ : vs₂.length = 16)
    (hnd₁ : walkEdgesNodup (· == ·) u vs₁ = true)
    (hnd₂ : walkEdgesNodup (· == ·) u vs₂ = true)
    (hav : listAvoiding (fun a b ↦ decide (a ≠ b ∧ ¬ G.Adj a b)) vs₁ vs₂ = true) :
    ∃ C₁ C₂ : G.Walk u u, G.IsAvoidingPair C₁ C₂ := by
  have hadj₁ := adjChain_to_hadj (G := G) (fun a b ↦ decide (G.Adj a b))
    (fun _ _ h ↦ of_decide_eq_true h) u vs₁ hchain₁
  have hadj₂ := adjChain_to_hadj (G := G) (fun a b ↦ decide (G.Adj a b))
    (fun _ _ h ↦ of_decide_eq_true h) u vs₂ hchain₂
  refine ⟨(walkFromList vs₁ u hadj₁).copy rfl hlast₁,
    (walkFromList vs₂ u hadj₂).copy rfl hlast₂, ?_, ?_, ?_⟩
  · exact isEulerian_walkFromList_of_checks (· == ·)
      (fun _ ↦ beq_self_eq_true _) u vs₁ hadj₁ hlast₁ (hlen₁.trans hcard.symm) hnd₁
  · exact isEulerian_walkFromList_of_checks (· == ·)
      (fun _ ↦ beq_self_eq_true _) u vs₂ hadj₂ hlast₂ (hlen₂.trans hcard.symm) hnd₂
  · exact areAvoidingWalks_walkFromList_of_checks
      (fun a b ↦ decide (a ≠ b ∧ ¬ G.Adj a b)) (fun _ _ h ↦ of_decide_eq_true h)
      u vs₁ vs₂ hadj₁ hadj₂ hlast₁ hlast₂ hav

private lemma fin8_avoidingPair_via_aut {G : SimpleGraph (Fin 8)}
    {u v : Fin 8} (huv : ∃ C₁ C₂ : G.Walk u u, G.IsAvoidingPair C₁ C₂)
    (f : Fin 8 → Fin 8) (hf_inv : ∀ x : Fin 8, f (f x) = x)
    (hf_adj : ∀ a b : Fin 8, G.Adj (f a) (f b) ↔ G.Adj a b)
    (hf_u : f u = v) :
    ∃ C₁ C₂ : G.Walk v v, G.IsAvoidingPair C₁ C₂ := by
  let φ : G ≃g G :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_rel_iff' := @hf_adj }
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := huv
  refine ⟨(C₁.map φ.toHom).copy hf_u hf_u, (C₂.map φ.toHom).copy hf_u hf_u, ?_, ?_, ?_⟩
  · have h := h1.map_iso φ; cases hf_u; exact h
  · have h := h2.map_iso φ; cases hf_u; exact h
  · have h := hav.map_iso φ; cases hf_u; exact h

private lemma fin8_doubly_of_table {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hdiam2 : ∀ v : Fin 8, v = 0 ∨ G.Adj 0 v ∨ ∃ w : Fin 8, G.Adj 0 w ∧ G.Adj w v)
    (hcard : G.edgeFinset.card = 16)
    (pairs : List (Fin 8 × List (Fin 8) × List (Fin 8)))
    (hpairs : ∀ p ∈ pairs,
      adjChain (fun a b ↦ decide (G.Adj a b)) p.1 p.2.1 = true ∧
      adjChain (fun a b ↦ decide (G.Adj a b)) p.1 p.2.2 = true ∧
      p.2.1.getLastD p.1 = p.1 ∧ p.2.2.getLastD p.1 = p.1 ∧
      p.2.1.length = 16 ∧ p.2.2.length = 16 ∧
      walkEdgesNodup (· == ·) p.1 p.2.1 = true ∧
      walkEdgesNodup (· == ·) p.1 p.2.2 = true ∧
      listAvoiding (fun a b ↦ decide (a ≠ b ∧ ¬ G.Adj a b)) p.2.1 p.2.2 = true)
    (aut : Fin 8 → Fin 8 × (Fin 8 → Fin 8))
    (haut : ∀ v : Fin 8, ∃ p ∈ pairs, p.1 = (aut v).1 ∧
      (∀ x : Fin 8, (aut v).2 ((aut v).2 x) = x) ∧
      (∀ a b : Fin 8, G.Adj ((aut v).2 a) ((aut v).2 b) ↔ G.Adj a b) ∧
      (aut v).2 (aut v).1 = v) :
    G.IsDoublyEulerian := by
  have hconn : ∀ v : Fin 8, G.Reachable 0 v := fun v ↦ by
    rcases hdiam2 v with rfl | h0v | ⟨w, h0w, hwv⟩
    · exact .rfl
    · exact h0v.reachable
    · exact h0w.reachable.trans hwv.reachable
  refine ⟨fin8_isEulerianGraph_of_checks hreg hconn, fun v ↦ ?_⟩
  obtain ⟨p, hp_mem, hp_u, hinv, hadj, hmap⟩ := haut v
  obtain ⟨hc1, hc2, hl1, hl2, hlen1, hlen2, hnd1, hnd2, hav⟩ := hpairs p hp_mem
  have hbase : ∃ C₁ C₂ : G.Walk p.1 p.1, G.IsAvoidingPair C₁ C₂ :=
    fin8_avoidingPair_from_lists hcard p.1 p.2.1 p.2.2 hc1 hc2 hl1 hl2 hlen1 hlen2 hnd1 hnd2 hav
  rw [hp_u] at hbase
  exact fin8_avoidingPair_via_aut hbase (aut v).2 hinv hadj hmap

/-- Figure `fig:doubly_8` (a): `doublyOrder8_a` is 4-regular. -/
theorem doublyOrder8_a_isRegularOfDegree_four : doublyOrder8_a.IsRegularOfDegree 4 := by
  intro v; fin_cases v <;> decide

/-- Figure `fig:doubly_8` (a): `doublyOrder8_a` is doubly Eulerian. -/
theorem doublyOrder8_a_isDoublyEulerian : doublyOrder8_a.IsDoublyEulerian :=
  fin8_doubly_of_table doublyOrder8_a_isRegularOfDegree_four (by decide) (by decide)
    [ (0, [3, 5, 0, 4, 1, 5, 2, 4, 7, 1, 6, 3, 7, 2, 6, 0],
          [4, 7, 1, 5, 2, 4, 1, 6, 0, 3, 7, 2, 6, 3, 5, 0]),
      (1, [4, 0, 3, 5, 0, 6, 1, 5, 2, 4, 7, 2, 6, 3, 7, 1],
          [5, 2, 4, 7, 1, 4, 0, 6, 3, 5, 0, 3, 7, 2, 6, 1]) ]
    (by decide)
    (fun v ↦ match v with
      | 0 => (0, id)
      | 1 => (1, id)
      | 2 => (1, ![0, 2, 1, 3, 4, 5, 6, 7])
      | 3 => (0, ![3, 1, 2, 0, 7, 5, 6, 4])
      | 4 => (0, ![4, 5, 6, 7, 0, 1, 2, 3])
      | 5 => (1, ![4, 5, 6, 7, 0, 1, 2, 3])
      | 6 => (1, ![4, 6, 5, 7, 0, 2, 1, 3])
      | 7 => (0, ![7, 5, 6, 4, 3, 1, 2, 0]))
    (by decide)

/-- Figure `fig:doubly_8` (b): `doublyOrder8_b` is 4-regular. -/
theorem doublyOrder8_b_isRegularOfDegree_four : doublyOrder8_b.IsRegularOfDegree 4 := by
  intro v; fin_cases v <;> decide

/-- Figure `fig:doubly_8` (b): `doublyOrder8_b` is doubly Eulerian. -/
theorem doublyOrder8_b_isDoublyEulerian : doublyOrder8_b.IsDoublyEulerian :=
  fin8_doubly_of_table doublyOrder8_b_isRegularOfDegree_four (by decide) (by decide)
    [ (0, [3, 1, 5, 0, 4, 3, 6, 1, 7, 2, 5, 7, 4, 2, 6, 0],
          [5, 2, 4, 7, 1, 5, 7, 2, 6, 0, 3, 6, 1, 3, 4, 0]),
      (1, [3, 0, 4, 2, 5, 0, 6, 1, 5, 7, 4, 3, 6, 2, 7, 1],
          [5, 2, 6, 0, 3, 1, 7, 2, 4, 0, 5, 7, 4, 3, 6, 1]),
      (3, [0, 4, 2, 5, 1, 3, 6, 2, 7, 1, 6, 0, 5, 7, 4, 3],
          [1, 5, 0, 3, 4, 2, 7, 1, 6, 2, 5, 7, 4, 0, 6, 3]) ]
    (by decide)
    (fun v ↦ match v with
      | 0 => (0, id)
      | 1 => (1, id)
      | 2 => (0, ![2, 1, 0, 7, 4, 6, 5, 3])
      | 3 => (3, id)
      | 4 => (1, ![5, 4, 6, 7, 1, 0, 2, 3])
      | 5 => (0, ![5, 4, 6, 7, 1, 0, 2, 3])
      | 6 => (0, ![6, 4, 5, 3, 1, 2, 0, 7])
      | 7 => (3, ![2, 1, 0, 7, 4, 6, 5, 3]))
    (by decide)

/-- Figure `fig:doubly_8` (c): `doublyOrder8_c` is 4-regular. -/
theorem doublyOrder8_c_isRegularOfDegree_four : doublyOrder8_c.IsRegularOfDegree 4 := by
  intro v; fin_cases v <;> decide

/-- Figure `fig:doubly_8` (c): `doublyOrder8_c` is doubly Eulerian. -/
theorem doublyOrder8_c_isDoublyEulerian : doublyOrder8_c.IsDoublyEulerian :=
  fin8_doubly_of_table doublyOrder8_c_isRegularOfDegree_four (by decide) (by decide)
    [ (0, [3, 1, 5, 0, 4, 2, 7, 1, 6, 3, 4, 6, 2, 5, 7, 0],
          [5, 2, 4, 6, 1, 3, 6, 2, 7, 5, 1, 7, 0, 3, 4, 0]),
      (3, [0, 4, 2, 5, 7, 0, 5, 1, 6, 3, 4, 6, 2, 7, 1, 3],
          [1, 5, 0, 3, 6, 2, 4, 0, 7, 2, 5, 7, 1, 6, 4, 3]),
      (5, [0, 3, 4, 6, 1, 3, 6, 2, 5, 7, 0, 4, 2, 7, 1, 5],
          [1, 7, 5, 0, 4, 2, 7, 0, 3, 4, 6, 1, 3, 6, 2, 5]) ]
    (by decide)
    (fun v ↦ match v with
      | 0 => (0, id)
      | 1 => (0, ![1, 0, 2, 3, 6, 5, 4, 7])
      | 2 => (0, ![2, 1, 0, 6, 4, 5, 3, 7])
      | 3 => (3, id)
      | 4 => (3, ![0, 2, 1, 4, 3, 5, 6, 7])
      | 5 => (5, id)
      | 6 => (3, ![2, 1, 0, 6, 4, 5, 3, 7])
      | 7 => (5, ![0, 1, 2, 3, 4, 7, 6, 5]))
    (by decide)

/-- Figure `fig:doubly_8` (d): `doublyOrder8_d` is 4-regular. -/
theorem doublyOrder8_d_isRegularOfDegree_four : doublyOrder8_d.IsRegularOfDegree 4 := by
  intro v; fin_cases v <;> decide

/-- Figure `fig:doubly_8` (d): `doublyOrder8_d` is doubly Eulerian. -/
theorem doublyOrder8_d_isDoublyEulerian : doublyOrder8_d.IsDoublyEulerian :=
  fin8_doubly_of_table doublyOrder8_d_isRegularOfDegree_four (by decide) (by decide)
    [ (0, [2, 4, 0, 6, 1, 3, 6, 4, 1, 7, 3, 5, 2, 7, 5, 0],
          [6, 3, 1, 7, 5, 2, 7, 3, 5, 0, 2, 4, 1, 6, 4, 0]) ]
    (by decide)
    (fun v ↦ match v with
      | 0 => (0, id)
      | 1 => (0, ![1, 0, 3, 2, 6, 7, 4, 5])
      | 2 => (0, ![2, 3, 0, 1, 5, 4, 7, 6])
      | 3 => (0, ![3, 2, 1, 0, 7, 6, 5, 4])
      | 4 => (0, ![4, 5, 6, 7, 0, 1, 2, 3])
      | 5 => (0, ![5, 1, 2, 6, 7, 0, 3, 4])
      | 6 => (0, ![6, 2, 1, 5, 4, 3, 0, 7])
      | 7 => (0, ![7, 6, 5, 4, 3, 2, 1, 0]))
    (by decide)

/-- Graph isomorphism between `doublyOrder8_e` (`fig:doubly_8` (e)) and
`completeEquipartiteGraph 2 4` ($K_{4,4}$). -/
def doublyOrder8_e_iso_completeEquipartiteGraph :
    doublyOrder8_e ≃g completeEquipartiteGraph 2 4 where
  toFun := ![((0 : Fin 2), (0 : Fin 4)), (1, 0), (1, 1), (0, 1),
    (1, 2), (0, 2), (0, 3), (1, 3)]
  invFun p := if p.1 = 0 then ![0, 3, 5, 6] p.2 else ![1, 2, 4, 7] p.2
  left_inv x := by fin_cases x <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  map_rel_iff' := by
    intro a b
    rw [completeEquipartiteGraph_adj]
    fin_cases a <;> fin_cases b <;> decide

/-- Figure `fig:doubly_8` (e): `doublyOrder8_e` is 4-regular. -/
theorem doublyOrder8_e_isRegularOfDegree_four : doublyOrder8_e.IsRegularOfDegree 4 := by
  intro v; fin_cases v <;> decide

/-- Figure `fig:doubly_8` (e): `doublyOrder8_e` is doubly Eulerian. -/
theorem doublyOrder8_e_isDoublyEulerian : doublyOrder8_e.IsDoublyEulerian :=
  fin8_doubly_of_table doublyOrder8_e_isRegularOfDegree_four (by decide) (by decide)
    [ (0, [1, 3, 2, 0, 4, 3, 7, 5, 1, 6, 2, 5, 4, 6, 7, 0],
          [2, 5, 1, 3, 2, 6, 1, 0, 7, 3, 4, 6, 7, 5, 4, 0]) ]
    (by decide)
    (fun v ↦ match v with
      | 0 => (0, id)
      | 1 => (0, ![1, 0, 3, 2, 5, 4, 7, 6])
      | 2 => (0, ![2, 3, 0, 1, 6, 7, 4, 5])
      | 3 => (0, ![3, 1, 2, 0, 4, 5, 6, 7])
      | 4 => (0, ![4, 3, 5, 1, 0, 2, 7, 6])
      | 5 => (0, ![5, 1, 2, 3, 4, 0, 6, 7])
      | 6 => (0, ![6, 1, 2, 3, 4, 5, 0, 7])
      | 7 => (0, ![7, 3, 5, 1, 6, 2, 4, 0]))
    (by decide)

/-- Figure `fig:notdoubly_8`: `complementCube` (complement of $Q_3$) is 4-regular. -/
theorem complementCube_isRegularOfDegree_four : complementCube.IsRegularOfDegree 4 := by
  intro v; fin_cases v <;> decide

/-- Figure `fig:notdoubly_8`: `complementCube` is Eulerian. -/
theorem complementCube_isEulerianGraph : complementCube.IsEulerianGraph := by
  refine fin8_isEulerianGraph_of_checks complementCube_isRegularOfDegree_four fun v ↦ ?_
  fin_cases v
  · exact .rfl
  · exact (by decide : complementCube.Adj 0 6).reachable.trans
      (by decide : complementCube.Adj 6 1).reachable
  · exact (by decide : complementCube.Adj 0 5).reachable.trans
      (by decide : complementCube.Adj 5 2).reachable
  · exact (by decide : complementCube.Adj 0 3).reachable
  · exact (by decide : complementCube.Adj 0 3).reachable.trans
      (by decide : complementCube.Adj 3 4).reachable
  · exact (by decide : complementCube.Adj 0 5).reachable
  · exact (by decide : complementCube.Adj 0 6).reachable
  · exact (by decide : complementCube.Adj 0 7).reachable

/-- Figure `fig:notdoubly_8`: `complementCube` is not doubly Eulerian. The complement $Q_3$ is
bipartite with parts `A = {0, 3, 5, 6}` and `B = {1, 2, 4, 7}`, each inducing $K_4$ in
`complementCube`. Any Eulerian circuit from `0 ∈ A` spends only `7` of the `15` interior steps
in `A`, so two Eulerian circuits from `0` must share an interior step where both lie in `B` and are
therefore equal or adjacent. -/
theorem not_isDoublyEulerian_complementCube : ¬ complementCube.IsDoublyEulerian := by
  intro hdoub
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 0
  have hcard : complementCube.edgeFinset.card = 16 := by decide
  have hlen1 : C₁.length = 16 := h1.length_eq_card_edgeFinset.trans hcard
  have hlen2 : C₂.length = 16 := h2.length_eq_card_edgeFinset.trans hcard
  let A : Finset (Fin 8) := {0, 3, 5, 6}
  let B : Finset (Fin 8) := {1, 2, 4, 7}
  have hAB : ∀ x : Fin 8, x ∈ A ∨ x ∈ B := by decide
  have hB_clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → complementCube.Adj x y := by decide
  have hA_count : ∀ {C : complementCube.Walk 0 0}, C.IsEulerian → C.length = 16 →
      ((Finset.Ico 1 16).filter fun i ↦ C.getVert i ∈ A).card = 7 := by
    intro C hC hlen
    have hpart : (Finset.Ico 1 16).filter (fun i ↦ C.getVert i ∈ A) =
        A.biUnion fun a ↦ (Finset.Ico 1 C.length).filter (fun i ↦ C.getVert i = a) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨hi, hget⟩
        exact ⟨C.getVert i, hget, ⟨hlen ▸ hi, rfl⟩⟩
      · rintro ⟨a, ha, hi, rfl⟩
        exact ⟨hlen ▸ hi, ha⟩
    have hdisj : Set.PairwiseDisjoint (A : Set (Fin 8))
        (fun a ↦ (Finset.Ico 1 C.length).filter (fun i ↦ C.getVert i = a)) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i ha_mem hb_mem
      exact hab ((Finset.mem_filter.mp ha_mem).2.symm.trans (Finset.mem_filter.mp hb_mem).2)
    rw [hpart, Finset.card_biUnion hdisj]
    have h0 : ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = 0).card = 1 := by
      have hc := two_mul_card_interior_getVert_add_two_eq_degree hC (by omega)
      have hdeg := complementCube_isRegularOfDegree_four 0
      omega
    have h3 : ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = 3).card = 2 := by
      have hc := two_mul_card_interior_getVert_eq_degree_of_ne hC (by decide : (3 : Fin 8) ≠ 0)
      have hdeg := complementCube_isRegularOfDegree_four 3
      omega
    have h5 : ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = 5).card = 2 := by
      have hc := two_mul_card_interior_getVert_eq_degree_of_ne hC (by decide : (5 : Fin 8) ≠ 0)
      have hdeg := complementCube_isRegularOfDegree_four 5
      omega
    have h6 : ((Finset.Ico 1 C.length).filter fun i ↦ C.getVert i = 6).card = 2 := by
      have hc := two_mul_card_interior_getVert_eq_degree_of_ne hC (by decide : (6 : Fin 8) ≠ 0)
      have hdeg := complementCube_isRegularOfDegree_four 6
      omega
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert,
      Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    omega
  let S₁ := (Finset.Ico 1 16).filter fun i ↦ C₁.getVert i ∈ A
  let S₂ := (Finset.Ico 1 16).filter fun i ↦ C₂.getVert i ∈ A
  have hc1 : S₁.card = 7 := hA_count h1 hlen1
  have hc2 : S₂.card = 7 := hA_count h2 hlen2
  have hlt : (S₁ ∪ S₂).card < (Finset.Ico 1 16).card := by
    have hle := Finset.card_union_le S₁ S₂
    have hico : (Finset.Ico 1 16).card = 15 := by decide
    omega
  have hsub : S₁ ∪ S₂ ⊆ Finset.Ico 1 16 := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h <;> exact (Finset.mem_filter.mp h).1
  obtain ⟨i, hi_ico, hi_not⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩)
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi_ico).1
  have hilt : i < C₁.length := hlen1 ▸ (Finset.mem_Ico.mp hi_ico).2
  have hn1 : C₁.getVert i ∉ A := fun h ↦ hi_not (Finset.mem_union_left S₂ (Finset.mem_filter.mpr
    ⟨hi_ico, h⟩))
  have hn2 : C₂.getVert i ∉ A := fun h ↦ hi_not (Finset.mem_union_right S₁ (Finset.mem_filter.mpr
    ⟨hi_ico, h⟩))
  have hB1 : C₁.getVert i ∈ B := (hAB _).resolve_left hn1
  have hB2 : C₂.getVert i ∈ B := (hAB _).resolve_left hn2
  have hnot := hav.2 i hi1 hilt
  exact hnot.2 (hB_clique _ hB1 _ hB2 hnot.1)

end OrderEightGraphs

end Papers.arxiv_2304_11021
