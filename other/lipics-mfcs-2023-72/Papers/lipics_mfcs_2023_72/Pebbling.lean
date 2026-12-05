module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Ovcharov, "OBDD(Join) Proofs Cannot Be
   Balanced", lipics-mfcs-2023-72, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2023.72. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_72.OBDDProof
public import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Pebbling CNF Formulas and Tree-Like `π-OBDD(∧)` Refutations

This module formalizes pebbling CNF formulas `Peb(G)` for finite directed acyclic graphs
(Definition 4), proves that every finite nonempty DAG admits a tree-like `π-OBDD(∧)` refutation
of size `O(|V|²)` and depth `O(|V|)` for every variable order `π` (Lemma 5), and proves that
`Peb(G)` is minimally unsatisfiable whenever `G` has a unique sink (Lemma 8).

## Main definitions

* `Papers.«lipics-mfcs-2023-72».IsSink`: predicate characterizing sinks of a directed graph.
* `Papers.«lipics-mfcs-2023-72».firstTypeClause`,
  `Papers.«lipics-mfcs-2023-72».secondTypeClause`,
  `Papers.«lipics-mfcs-2023-72».pebblingCNF`: Definition 4.

## Main results

* `Papers.«lipics-mfcs-2023-72».pebblingCNF_unsat`: `Peb(G)` is unsatisfiable for every finite
  nonempty DAG `G`.
* `Papers.«lipics-mfcs-2023-72».exists_treeLike_obddJoin_refutation_pebbling`: Lemma 5.
* `Papers.«lipics-mfcs-2023-72».pebblingCNF_minimal_unsat`: Lemma 8.
-/

public section

namespace Papers.lipics_mfcs_2023_72

open Cslib.Logic.PL

variable {V : Type*}

/-- A vertex `v` is a sink of `G` if it has no outgoing edges. -/
@[expose] def IsSink (G : Digraph V) (v : V) : Prop :=
  ∀ w : V, ¬ G.Adj v w

/-- The first-type pebbling clause `(u₁, ..., u_k → v)` for vertex `v` in `G` (Definition 4):
`¬u₁ ∨ ... ∨ ¬u_k ∨ v`, where `u₁, ..., u_k` are all immediate predecessors of `v`. -/
noncomputable def firstTypeClause [Fintype V] (G : Digraph V) (v : V) : Clause V := by
  classical
  exact ((Finset.univ.filter fun u => G.Adj u v).toList.map fun u => (u, false)) ++ [(v, true)]

/-- The second-type pebbling clause `(¬v)` for a sink `v` (Definition 4). -/
def secondTypeClause (v : V) : Clause V :=
  [(v, false)]

/-- Semantics of a second-type clause: it holds under `σ` iff `σ v = false`. -/
theorem eval_secondTypeClause_eq_true_iff (v : V) (σ : V → Bool) :
    (secondTypeClause v).eval σ = true ↔ σ v = false := by
  simp [secondTypeClause]

/-- The pebbling CNF formula `Peb(G)` for a finite directed graph `G` (Definition 4): all
first-type clauses for vertices of `G`, together with second-type clauses for all sinks of `G`. -/
noncomputable def pebblingCNF [Fintype V] (G : Digraph V) : CNF V := by
  classical
  exact (Finset.univ.toList.map (firstTypeClause G)) ++
    ((Finset.univ.filter fun v => IsSink G v).toList.map secondTypeClause)

section PebblingSemantics

variable [Fintype V] {G : Digraph V}

/-- Semantics of a first-type clause: it holds under `σ` iff all predecessors being `true` implies
`σ v = true`. -/
theorem eval_firstTypeClause_eq_true_iff (v : V) (σ : V → Bool) :
    (firstTypeClause G v).eval σ = true ↔ ((∀ u, G.Adj u v → σ u = true) → σ v = true) := by
  classical
  rw [Clause.eval_eq_true_iff]
  unfold firstTypeClause
  simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_singleton]
  constructor
  · rintro ⟨l, ⟨u, huv, rfl⟩ | rfl, hl⟩ hall
    · exfalso
      have h1 := hall u huv
      simp [h1] at hl
    · exact hl
  · intro himp
    by_cases hv : σ v = true
    · exact ⟨(v, true), Or.inr rfl, hv⟩
    · by_contra hno
      push Not at hno
      have hall : ∀ u, G.Adj u v → σ u = true := by
        intro u huv
        have hne : σ u ≠ false := hno (u, false) (Or.inl ⟨u, huv, rfl⟩)
        cases hsu : σ u
        · exact absurd hsu hne
        · rfl
      exact hv (himp hall)

/-- Every first-type clause belongs to `pebblingCNF G`. -/
theorem firstTypeClause_mem_pebblingCNF (v : V) :
    firstTypeClause G v ∈ pebblingCNF G := by
  classical
  unfold pebblingCNF
  exact List.mem_append_left _
    (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩)

/-- Every sink's second-type clause belongs to `pebblingCNF G`. -/
theorem secondTypeClause_mem_pebblingCNF {v : V} (hv : IsSink G v) :
    secondTypeClause v ∈ pebblingCNF G := by
  classical
  unfold pebblingCNF
  refine List.mem_append_right _ (List.mem_map.mpr ⟨v, ?_, rfl⟩)
  exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

/-- Membership characterization for `pebblingCNF G`. -/
theorem mem_pebblingCNF_iff {c : Clause V} :
    c ∈ pebblingCNF G ↔
      (∃ v, c = firstTypeClause G v) ∨ (∃ v, IsSink G v ∧ c = secondTypeClause v) := by
  classical
  unfold pebblingCNF
  simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    Finset.mem_filter]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩

/-- Distinct vertices have distinct first-type clauses. -/
theorem firstTypeClause_injective : Function.Injective (firstTypeClause G) := by
  intro v₁ v₂ h
  have hmem : (v₁, true) ∈ firstTypeClause G v₂ := by
    rw [← h]
    unfold firstTypeClause
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  unfold firstTypeClause at hmem
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq, Bool.false_eq_true, and_false,
    exists_false, List.mem_singleton, false_or, and_true] at hmem
  exact hmem

/-- A first-type clause never equals a second-type clause. -/
theorem firstTypeClause_ne_secondTypeClause (v₁ v₂ : V) :
    firstTypeClause G v₁ ≠ secondTypeClause v₂ := by
  intro h
  have hmem : (v₁, true) ∈ secondTypeClause v₂ := by
    rw [← h]
    unfold firstTypeClause
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  simp [secondTypeClause] at hmem

/-- Length of a first-type clause in an irreflexive graph is at most `Fintype.card V`. -/
theorem length_firstTypeClause_le (hirr : ∀ v, ¬ G.Adj v v) (v : V) :
    (firstTypeClause G v).length ≤ Fintype.card V := by
  classical
  unfold firstTypeClause
  rw [List.length_append, List.length_map, List.length_singleton, Finset.length_toList]
  have hsub : Finset.univ.filter (fun u => G.Adj u v) ⊆ Finset.univ.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    intro heq
    subst heq
    exact hirr u hu.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

end PebblingSemantics

/-! ### Topological Sort for Finite Acyclic Graphs -/

section TopoSort

/-- Every finite directed acyclic graph (`WellFounded G.Adj`) admits a topological ordering
`topo : Fin (Fintype.card V) ≃ V` such that every edge goes from a smaller index to a larger one. -/
theorem exists_topological_order [Fintype V] (G : Digraph V) (hG : WellFounded G.Adj) :
    ∃ topo : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), G.Adj (topo i) (topo j) → i < j := by
  classical
  suffices ∀ n : ℕ, ∀ (W : Type _) [Fintype W] (H : Digraph W),
      Fintype.card W = n → WellFounded H.Adj →
      ∃ topo : Fin n ≃ W, ∀ i j : Fin n, H.Adj (topo i) (topo j) → i < j by
    exact this (Fintype.card V) V G rfl hG
  intro n
  induction n with
  | zero =>
    intro W _ H hcard _
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) W, fun i => i.elim0⟩
  | succ n ih =>
    intro W _ H hcard hH
    have hne : (Set.univ : Set W).Nonempty := by
      have hpos : 0 < Fintype.card W := by omega
      obtain ⟨w⟩ := Fintype.card_pos_iff.mp hpos
      exact ⟨w, Set.mem_univ w⟩
    obtain ⟨w₀, _, hmin⟩ := hH.has_min Set.univ hne
    let W' := { w : W // w ≠ w₀ }
    let H' : Digraph W' := ⟨fun a b => H.Adj a.1 b.1⟩
    have hH' : WellFounded H'.Adj := InvImage.wf Subtype.val hH
    have hcard' : Fintype.card W' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    obtain ⟨topo', htopo'⟩ := ih W' H' hcard' hH'
    let e : Fin (n + 1) ≃ W :=
      { toFun := Fin.cases w₀ (fun i => (topo' i).1)
        invFun := fun w => if hw : w = w₀ then 0 else (topo'.symm ⟨w, hw⟩).succ
        left_inv := fun i => by
          induction i using Fin.cases with
          | zero => simp
          | succ j =>
            have hne' : (topo' j).1 ≠ w₀ := (topo' j).2
            simp [hne']
        right_inv := fun w => by
          by_cases hw : w = w₀
          · simp [hw]
          · simp [hw] }
    refine ⟨e, fun i j hadj => ?_⟩
    induction j using Fin.cases with
    | zero =>
      exfalso
      exact hmin (e i) (Set.mem_univ _) hadj
    | succ j' =>
      induction i using Fin.cases with
      | zero => exact Fin.succ_pos j'
      | succ i' =>
        exact Fin.succ_lt_succ_iff.mpr (htopo' i' j' hadj)

/-- Every finite nonempty acyclic digraph has at least one sink. -/
theorem exists_sink_of_wellFounded [Finite V] [Nonempty V] (G : Digraph V)
    (hG : WellFounded G.Adj) : ∃ t : V, IsSink G t := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨topo, htopo⟩ := exists_topological_order G hG
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨topo ⟨Fintype.card V - 1, by omega⟩, fun w hadj => ?_⟩
  have hlt := htopo ⟨Fintype.card V - 1, by omega⟩ (topo.symm w) (by simpa using hadj)
  have : (topo.symm w).val < Fintype.card V := (topo.symm w).isLt
  simp only [Fin.lt_def] at hlt
  omega

/-- For every finite nonempty directed acyclic graph `G`, `Peb(G)` is unsatisfiable
(Definition 4). -/
theorem pebblingCNF_unsat [Fintype V] [Nonempty V] (G : Digraph V) (hG : WellFounded G.Adj) :
    ¬ (pebblingCNF G).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have hall : ∀ v : V, σ v = true := by
    intro v
    induction v using hG.induction with
    | h v ih =>
      have hcl := hσ (firstTypeClause G v) (firstTypeClause_mem_pebblingCNF v)
      rw [eval_firstTypeClause_eq_true_iff] at hcl
      exact hcl fun u huv => ih u huv
  obtain ⟨t, ht⟩ := exists_sink_of_wellFounded G hG
  have hsink := hσ (secondTypeClause t) (secondTypeClause_mem_pebblingCNF ht)
  rw [eval_secondTypeClause_eq_true_iff] at hsink
  rw [hall t] at hsink
  cases hsink

end TopoSort

/-! ### Lemma 5: Tree-Like `π-OBDD(∧)` Refutation of `Peb(G)` -/

section Lemma5

/-- Step layout for the caterpillar tree-like `π-OBDD(∧)` refutation of `Peb(G)` with `N = |V|`
vertices (`2 * N + 1` nodes total). -/
private noncomputable def pebStep [Fintype V] (G : Digraph V)
    (topo : Fin (Fintype.card V) ≃ V) (hN : 1 ≤ Fintype.card V)
    (ht_sink : IsSink G (topo ⟨Fintype.card V - 1, by omega⟩))
    (i : Fin (2 * Fintype.card V + 1)) : RefutationStep (pebblingCNF G) i.val :=
  let N := Fintype.card V
  if h1 : i.val < N then
    .clause (firstTypeClause G (topo ⟨i.val, h1⟩)) (firstTypeClause_mem_pebblingCNF _)
  else if h2 : i.val = N then
    .clause (secondTypeClause (topo ⟨N - 1, by omega⟩))
      (secondTypeClause_mem_pebblingCNF ht_sink)
  else if h3 : i.val < 2 * N then
    .join (if i.val - N = 1 then ⟨0, by omega⟩ else ⟨i.val - 1, by omega⟩)
      ⟨i.val - N, by omega⟩
  else
    .join (if N = 1 then ⟨0, by omega⟩ else ⟨2 * N - 1, by omega⟩) ⟨N, by omega⟩

private theorem pebStep_lt [Fintype V] (G : Digraph V)
    (topo : Fin (Fintype.card V) ≃ V) (hN : 1 ≤ Fintype.card V)
    (ht_sink : IsSink G (topo ⟨Fintype.card V - 1, by omega⟩))
    (i : Fin (2 * Fintype.card V + 1)) (h1 : i.val < Fintype.card V) :
    pebStep G topo hN ht_sink i =
      .clause (firstTypeClause G (topo ⟨i.val, h1⟩)) (firstTypeClause_mem_pebblingCNF _) := by
  unfold pebStep
  simp only [h1, ↓reduceDIte]

private theorem pebStep_eq [Fintype V] (G : Digraph V)
    (topo : Fin (Fintype.card V) ≃ V) (hN : 1 ≤ Fintype.card V)
    (ht_sink : IsSink G (topo ⟨Fintype.card V - 1, by omega⟩))
    (i : Fin (2 * Fintype.card V + 1)) (h2 : i.val = Fintype.card V) :
    pebStep G topo hN ht_sink i =
      .clause (secondTypeClause (topo ⟨Fintype.card V - 1, by omega⟩))
        (secondTypeClause_mem_pebblingCNF ht_sink) := by
  unfold pebStep
  simp only [h2, Nat.lt_irrefl, ↓reduceDIte]

private theorem pebStep_mid_one [Fintype V] (G : Digraph V)
    (topo : Fin (Fintype.card V) ≃ V) (hN : 1 ≤ Fintype.card V)
    (ht_sink : IsSink G (topo ⟨Fintype.card V - 1, by omega⟩))
    (i : Fin (2 * Fintype.card V + 1))
    (hlo : i.val = Fintype.card V + 1) (hhi : i.val < 2 * Fintype.card V) :
    pebStep G topo hN ht_sink i =
      .join ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  unfold pebStep
  have h1 : ¬ i.val < Fintype.card V := by omega
  have h2 : ¬ i.val = Fintype.card V := by omega
  have hm : i.val - Fintype.card V = 1 := by omega
  simp only [h1, h2, hhi, hm, ↓reduceDIte, ↓reduceIte]

private theorem pebStep_mid_succ [Fintype V] (G : Digraph V)
    (topo : Fin (Fintype.card V) ≃ V) (hN : 1 ≤ Fintype.card V)
    (ht_sink : IsSink G (topo ⟨Fintype.card V - 1, by omega⟩))
    (i : Fin (2 * Fintype.card V + 1))
    (hlo : Fintype.card V + 1 < i.val) (hhi : i.val < 2 * Fintype.card V) :
    pebStep G topo hN ht_sink i =
      .join ⟨i.val - 1, by omega⟩ ⟨i.val - Fintype.card V, by omega⟩ := by
  unfold pebStep
  have h1 : ¬ i.val < Fintype.card V := by omega
  have h2 : ¬ i.val = Fintype.card V := by omega
  have hm : i.val - Fintype.card V ≠ 1 := by omega
  simp only [h1, h2, hhi, hm, ↓reduceDIte, ↓reduceIte]

private theorem pebStep_top_one [Fintype V] (G : Digraph V)
    (topo : Fin (Fintype.card V) ≃ V) (hN : 1 ≤ Fintype.card V)
    (ht_sink : IsSink G (topo ⟨Fintype.card V - 1, by omega⟩))
    (hN1 : Fintype.card V = 1) (i : Fin (2 * Fintype.card V + 1)) (hi : i.val = 2) :
    pebStep G topo hN ht_sink i =
      .join ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  simp [pebStep, hN1, hi]

private theorem pebStep_top_gt [Fintype V] (G : Digraph V)
    (topo : Fin (Fintype.card V) ≃ V) (hN : 1 ≤ Fintype.card V)
    (ht_sink : IsSink G (topo ⟨Fintype.card V - 1, by omega⟩))
    (hN1 : 1 < Fintype.card V) (i : Fin (2 * Fintype.card V + 1))
    (hi : i.val = 2 * Fintype.card V) :
    pebStep G topo hN ht_sink i =
      .join ⟨2 * Fintype.card V - 1, by omega⟩ ⟨Fintype.card V, by omega⟩ := by
  unfold pebStep
  have h1 : ¬ i.val < Fintype.card V := by omega
  have h2 : ¬ i.val = Fintype.card V := by omega
  have h3 : ¬ i.val < 2 * Fintype.card V := by omega
  have hne1 : Fintype.card V ≠ 1 := by omega
  simp only [h1, h2, h3, hne1, ↓reduceDIte, ↓reduceIte]

/-- Indegree contribution of node `i` to node `u` in `pebStep`. -/
private def pebEdgeContrib (N : ℕ) (i u : Fin (2 * N + 1)) : ℕ :=
  if i.val < N then 0
  else if i.val = N then 0
  else if i.val < 2 * N then
    (if (if i.val - N = 1 then 0 else i.val - 1) = u.val then 1 else 0) +
    (if i.val - N = u.val then 1 else 0)
  else
    (if (if N = 1 then 0 else 2 * N - 1) = u.val then 1 else 0) +
    (if N = u.val then 1 else 0)

private theorem pebEdgeContrib_root_eq_zero {N : ℕ} (hN : 1 ≤ N) (i : Fin (2 * N + 1)) :
    pebEdgeContrib N i ⟨2 * N, by omega⟩ = 0 := by
  simp only [pebEdgeContrib]
  have hi := i.isLt
  split_ifs <;> omega

private theorem sum_pebEdgeContrib_eq_one {N : ℕ} (hN : 1 ≤ N)
    (u : Fin (2 * N + 1)) (hu : u ≠ ⟨2 * N, by omega⟩) :
    ∑ i : Fin (2 * N + 1), pebEdgeContrib N i u = 1 := by
  have hu_lt : u.val < 2 * N := by
    have hne : u.val ≠ 2 * N := fun h => hu (Fin.ext h)
    have := u.isLt
    omega
  let pval : ℕ :=
    if u.val = 0 then (if N = 1 then 2 * N else N + 1)
    else if u.val < N then N + u.val
    else if u.val = N then 2 * N
    else u.val + 1
  have hp_lt : pval < 2 * N + 1 := by dsimp [pval]; split_ifs <;> omega
  let p : Fin (2 * N + 1) := ⟨pval, hp_lt⟩
  rw [Finset.sum_eq_single p]
  · simp only [pebEdgeContrib, p, pval]
    split_ifs <;> omega
  · intro i _ hip
    have hip' : i.val ≠ pval := fun h => hip (Fin.ext h)
    have hi := i.isLt
    clear hu hip p hp_lt
    simp only [pebEdgeContrib]
    dsimp only [pval] at hip'
    split_ifs at hip' ⊢ <;> omega
  · intro hp_mem
    exact absurd (Finset.mem_univ p) hp_mem

/-- **Lemma 5**: For every finite nonempty directed acyclic graph `G` and every variable order `π`,
`Peb(G)` has a tree-like `π-OBDD(∧)` refutation of depth `|V|` (i.e. `O(|V|)`) and size at most
`7 * |V|²` (i.e. `O(|V|²)`). -/
theorem exists_treeLike_obddJoin_refutation_pebbling [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : WellFounded G.Adj) (π : LinearOrder V) :
    ∃ R : OBDDRefutation V (pebblingCNF G),
      R.IsTreeLike ∧ R.IsPiOBDDJoin π ∧
      R.depth = Fintype.card V ∧ R.size ≤ 7 * (Fintype.card V) ^ 2 := by
  classical
  let N : ℕ := Fintype.card V
  have hN : 1 ≤ N := Fintype.card_pos
  have hirr : ∀ v : V, ¬ G.Adj v v := fun v hv => hG.irrefl.irrefl v hv
  obtain ⟨topo, htopo⟩ := exists_topological_order G hG
  let t : V := topo ⟨N - 1, by omega⟩
  have ht_sink : IsSink G t := by
    intro w hadj
    have hlt := Fin.lt_def.mp (htopo ⟨N - 1, by omega⟩ (topo.symm w) (by simpa using hadj))
    have := (topo.symm w).isLt
    dsimp at hlt
    omega
  have hleaf : ∀ k : Fin N, ∃ D : OBDD V, D.order = π ∧ D.size ≤ N + 2 ∧
      ∀ x : V → Bool, D.eval x = (firstTypeClause G (topo k)).eval x := by
    intro k
    obtain ⟨D, hord, hsz, hev⟩ := exists_obdd_clause π (firstTypeClause G (topo k))
    have hlen : (firstTypeClause G (topo k)).length ≤ N := length_firstTypeClause_le hirr (topo k)
    exact ⟨D, hord, by omega, hev⟩
  have hsink : ∃ D : OBDD V, D.order = π ∧ D.size ≤ N + 2 ∧
      ∀ x : V → Bool, D.eval x = (secondTypeClause t).eval x := by
    obtain ⟨D, hord, hsz, hev⟩ := exists_obdd_clause π (secondTypeClause t)
    have hlen : (secondTypeClause t).length = 1 := rfl
    exact ⟨D, hord, by omega, hev⟩
  have hconj : ∀ m : ℕ, m < N → ∃ D : OBDD V, D.order = π ∧ D.size ≤ N + 2 ∧
      ∀ x : V → Bool, D.eval x = true ↔ ∀ j : Fin N, j.val ≤ m → x (topo j) = true := by
    intro m hm
    let Y : Finset V := Finset.univ.filter fun v => (topo.symm v).val ≤ m
    obtain ⟨D, hord, hsz, hev⟩ := exists_obdd_conj π Y
    have hcard : Y.card ≤ N := by
      calc Y.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
        _ = N := Finset.card_univ
    refine ⟨D, hord, by omega, fun x => ?_⟩
    rw [hev x]
    constructor
    · intro h j hj
      exact h (topo j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩)
    · intro h v hv
      have hle : (topo.symm v).val ≤ m := (Finset.mem_filter.mp hv).2
      simpa using h (topo.symm v) hle
  let obddFn (i : Fin (2 * N + 1)) : OBDD V :=
    if h1 : i.val < N then (hleaf ⟨i.val, h1⟩).choose
    else if h2 : i.val = N then hsink.choose
    else if h3 : i.val < 2 * N then (hconj (i.val - N) (by omega)).choose
    else OBDD.const π false
  have hobdd_lt : ∀ (i : Fin (2 * N + 1)) (h1 : i.val < N),
      obddFn i = (hleaf ⟨i.val, h1⟩).choose := fun i h1 => by simp only [obddFn, h1, ↓reduceDIte]
  have hobdd_eq : ∀ (i : Fin (2 * N + 1)) (h2 : i.val = N),
      obddFn i = hsink.choose := fun i h2 => by
    simp only [obddFn, h2, Nat.lt_irrefl, ↓reduceDIte]
  have hobdd_mid : ∀ (i : Fin (2 * N + 1)) (hlo : N < i.val) (hhi : i.val < 2 * N),
      obddFn i = (hconj (i.val - N) (by omega)).choose := fun i hlo hhi => by
    have h1 : ¬ i.val < N := by omega
    have h2 : ¬ i.val = N := by omega
    simp only [obddFn, h1, h2, hhi, ↓reduceDIte]
  have hobdd_top : obddFn ⟨2 * N, by omega⟩ = OBDD.const π false := by
    have h1 : ¬ 2 * N < N := by omega
    have h2 : ¬ 2 * N = N := by omega
    have h3 : ¬ 2 * N < 2 * N := by omega
    simp only [obddFn, h1, h2, h3, ↓reduceDIte]
  have hord_all : ∀ i : Fin (2 * N + 1), (obddFn i).order = π := by
    intro i
    by_cases h1 : i.val < N
    · rw [hobdd_lt i h1]; exact (hleaf ⟨i.val, h1⟩).choose_spec.1
    · by_cases h2 : i.val = N
      · rw [hobdd_eq i h2]; exact hsink.choose_spec.1
      · by_cases h3 : i.val < 2 * N
        · rw [hobdd_mid i (by omega) h3]; exact (hconj (i.val - N) (by omega)).choose_spec.1
        · have hi : i = ⟨2 * N, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hi, hobdd_top, OBDD.order_const]
  have hsz_all : ∀ i : Fin (2 * N + 1), (obddFn i).size ≤ N + 2 := by
    intro i
    by_cases h1 : i.val < N
    · rw [hobdd_lt i h1]; exact (hleaf ⟨i.val, h1⟩).choose_spec.2.1
    · by_cases h2 : i.val = N
      · rw [hobdd_eq i h2]; exact hsink.choose_spec.2.1
      · by_cases h3 : i.val < 2 * N
        · rw [hobdd_mid i (by omega) h3]; exact (hconj (i.val - N) (by omega)).choose_spec.2.1
        · have hi : i = ⟨2 * N, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hi, hobdd_top, OBDD.size_const]; omega
  have hev_zero : ∀ x : V → Bool, (obddFn ⟨0, by omega⟩).eval x = true ↔
      ∀ j : Fin N, j.val ≤ 0 → x (topo j) = true := by
    intro x
    rw [hobdd_lt ⟨0, by omega⟩ (by dsimp; omega), (hleaf ⟨0, by omega⟩).choose_spec.2.2 x,
      eval_firstTypeClause_eq_true_iff]
    have hsrc : ∀ u : V, ¬ G.Adj u (topo ⟨0, by omega⟩) := fun u hu => by
      have hlt := Fin.lt_def.mp (htopo (topo.symm u) ⟨0, by omega⟩ (by simpa using hu))
      dsimp at hlt
      omega
    constructor
    · intro h j hj
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hj)
      rw [hj0]
      exact h fun u hu => absurd hu (hsrc u)
    · intro h _
      exact h ⟨0, by omega⟩ le_rfl
  let stepFn := pebStep G topo hN ht_sink
  have hvalid : ∀ i : Fin (2 * N + 1), ValidStep obddFn i (stepFn i) := by
    intro i
    by_cases h1 : i.val < N
    · change ValidStep obddFn i (pebStep G topo hN ht_sink i)
      rw [pebStep_lt G topo hN ht_sink i h1]
      intro x
      rw [hobdd_lt i h1]
      exact (hleaf ⟨i.val, h1⟩).choose_spec.2.2 x
    · by_cases h2 : i.val = N
      · change ValidStep obddFn i (pebStep G topo hN ht_sink i)
        rw [pebStep_eq G topo hN ht_sink i h2]
        intro x
        rw [hobdd_eq i h2]
        exact hsink.choose_spec.2.2 x
      · by_cases h3 : i.val < 2 * N
        · change ValidStep obddFn i (pebStep G topo hN ht_sink i)
          by_cases hm1 : i.val = N + 1
          · rw [pebStep_mid_one G topo hN ht_sink i hm1 h3]
            refine ⟨by rw [hord_all, hord_all], by rw [hord_all, hord_all], fun x => ?_⟩
            rw [Bool.eq_iff_iff, Bool.and_eq_true, hobdd_mid i (by omega) h3,
              (hconj (i.val - N) (by omega)).choose_spec.2.2 x]
            have hright : (obddFn ⟨1, by omega⟩).eval x =
                (firstTypeClause G (topo ⟨1, by omega⟩)).eval x := by
              rw [hobdd_lt ⟨1, by omega⟩ (by dsimp; omega)]
              exact (hleaf ⟨1, by omega⟩).choose_spec.2.2 x
            have hleft : (obddFn ⟨0, by omega⟩).eval x = true ↔
                ∀ j : Fin N, j.val ≤ 0 → x (topo j) = true := hev_zero x
            have hsub : i.val - N = 1 := by omega
            rw [hleft, hright, eval_firstTypeClause_eq_true_iff, hsub]
            constructor
            · intro hall
              refine ⟨fun j hj => hall j (by omega), fun _ => hall ⟨1, by omega⟩ le_rfl⟩
            · rintro ⟨hprev, hcur⟩ j hj
              rcases eq_or_lt_of_le hj with hjeq | hjlt
              · have hjfin : j = ⟨1, by omega⟩ := Fin.ext hjeq
                rw [hjfin]
                refine hcur fun u hu => ?_
                have hlt := Fin.lt_def.mp
                  (htopo (topo.symm u) ⟨1, by omega⟩ (by simpa using hu))
                simpa using hprev (topo.symm u) (by omega)
              · exact hprev j (by omega)
          · rw [pebStep_mid_succ G topo hN ht_sink i (by omega) h3]
            refine ⟨by rw [hord_all, hord_all], by rw [hord_all, hord_all], fun x => ?_⟩
            rw [Bool.eq_iff_iff, Bool.and_eq_true, hobdd_mid i (by omega) h3,
              (hconj (i.val - N) (by omega)).choose_spec.2.2 x]
            have hright : (obddFn ⟨i.val - N, by omega⟩).eval x =
                (firstTypeClause G (topo ⟨i.val - N, by omega⟩)).eval x := by
              rw [hobdd_lt ⟨i.val - N, by omega⟩ (by dsimp; omega)]
              exact (hleaf ⟨i.val - N, by omega⟩).choose_spec.2.2 x
            have hleft : (obddFn ⟨i.val - 1, by omega⟩).eval x = true ↔
                ∀ j : Fin N, j.val ≤ i.val - N - 1 → x (topo j) = true := by
              rw [hobdd_mid ⟨i.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
                (hconj (i.val - 1 - N) (by omega)).choose_spec.2.2 x]
              have hsub : i.val - 1 - N = i.val - N - 1 := by omega
              rw [hsub]
            rw [hleft, hright, eval_firstTypeClause_eq_true_iff]
            constructor
            · intro hall
              refine ⟨fun j hj => hall j (by omega),
                fun _ => hall ⟨i.val - N, by omega⟩ le_rfl⟩
            · rintro ⟨hprev, hcur⟩ j hj
              rcases eq_or_lt_of_le hj with hjeq | hjlt
              · have hjfin : j = ⟨i.val - N, by omega⟩ := Fin.ext hjeq
                rw [hjfin]
                refine hcur fun u hu => ?_
                have hlt := Fin.lt_def.mp
                  (htopo (topo.symm u) ⟨i.val - N, by omega⟩ (by simpa using hu))
                simpa using hprev (topo.symm u) (by omega)
              · exact hprev j (by omega)
        · have hi_eq : i.val = 2 * N := by have := i.isLt; omega
          change ValidStep obddFn i (pebStep G topo hN ht_sink i)
          have hobdd_i : obddFn i = OBDD.const π false := by
            rw [← hobdd_top]
            exact congrArg obddFn (Fin.ext hi_eq)
          by_cases hN1 : N = 1
          · have hi2 : i.val = 2 := by rw [hi_eq, hN1]
            rw [pebStep_top_one G topo hN ht_sink hN1 i hi2]
            refine ⟨by rw [hord_all, hord_all], by rw [hord_all, hord_all], fun x => ?_⟩
            rw [hobdd_i, OBDD.eval_const]
            symm
            rw [Bool.and_eq_false_iff]
            have hr : (obddFn ⟨1, by omega⟩).eval x = (secondTypeClause t).eval x := by
              rw [hobdd_eq ⟨1, by omega⟩ (by dsimp; omega)]
              exact hsink.choose_spec.2.2 x
            have hl : (obddFn ⟨0, by omega⟩).eval x = true ↔
                ∀ j : Fin N, x (topo j) = true := by
              rw [hev_zero x]
              exact ⟨fun h j => h j (by omega), fun h j _ => h j⟩
            by_cases hxt : x t = true
            · right
              erw [hr, Bool.eq_false_iff]
              intro h
              rw [eval_secondTypeClause_eq_true_iff, hxt] at h
              cases h
            · left
              rw [Bool.eq_false_iff]
              intro h
              have h' : (obddFn ⟨0, by omega⟩).eval x = true := h
              rw [hl] at h'
              exact hxt (h' ⟨N - 1, by omega⟩)
          · rw [pebStep_top_gt G topo hN ht_sink (by omega) i hi_eq]
            refine ⟨by rw [hord_all, hord_all], by rw [hord_all, hord_all], fun x => ?_⟩
            rw [hobdd_i, OBDD.eval_const]
            symm
            rw [Bool.and_eq_false_iff]
            have hr : (obddFn ⟨N, by omega⟩).eval x = (secondTypeClause t).eval x := by
              rw [hobdd_eq ⟨N, by omega⟩ rfl]
              exact hsink.choose_spec.2.2 x
            have hl : (obddFn ⟨2 * N - 1, by omega⟩).eval x = true ↔
                ∀ j : Fin N, x (topo j) = true := by
              rw [hobdd_mid ⟨2 * N - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
                (hconj (2 * N - 1 - N) (by omega)).choose_spec.2.2 x]
              exact ⟨fun h j => h j (by omega), fun h j _ => h j⟩
            by_cases hxt : x t = true
            · right
              erw [hr, Bool.eq_false_iff]
              intro h
              rw [eval_secondTypeClause_eq_true_iff, hxt] at h
              cases h
            · left
              rw [Bool.eq_false_iff]
              intro h
              have h' : (obddFn ⟨2 * N - 1, by omega⟩).eval x = true := h
              rw [hl] at h'
              exact hxt (h' ⟨N - 1, by omega⟩)
  let R : OBDDRefutation V (pebblingCNF G) :=
    { len := 2 * N + 1
      root := ⟨2 * N, by omega⟩
      obdd := obddFn
      step := stepFn
      valid := hvalid
      root_false := fun x => by rw [hobdd_top, OBDD.eval_const] }
  have hcontrib : ∀ i u : Fin (2 * N + 1), R.edgeContrib i u = pebEdgeContrib N i u := by
    intro i u
    unfold pebEdgeContrib
    by_cases h1 : i.val < N
    · rw [R.edgeContrib_clause (pebStep_lt G topo hN ht_sink i h1)]
      simp only [h1, ↓reduceIte]
    · by_cases h2 : i.val = N
      · rw [R.edgeContrib_clause (pebStep_eq G topo hN ht_sink i h2)]
        simp only [h2, Nat.lt_irrefl, ↓reduceIte]
      · by_cases h3 : i.val < 2 * N
        · by_cases hm1 : i.val = N + 1
          · rw [R.edgeContrib_join (pebStep_mid_one G topo hN ht_sink i hm1 h3)]
            have hm : i.val - N = 1 := by omega
            simp only [h1, h2, h3, hm, ↓reduceIte]
          · rw [R.edgeContrib_join (pebStep_mid_succ G topo hN ht_sink i (by omega) h3)]
            have hm : i.val - N ≠ 1 := by omega
            simp only [h1, h2, h3, hm, ↓reduceIte]
            rfl
        · have hi_eq : i.val = 2 * N := by have := i.isLt; omega
          by_cases hN1 : N = 1
          · rw [R.edgeContrib_join (pebStep_top_one G topo hN ht_sink hN1 i (by rw [hi_eq, hN1]))]
            have hi2 : i.val = 2 := by rw [hi_eq, hN1]
            simp only [hi2, hN1]
            split_ifs <;> omega
          · rw [R.edgeContrib_join (pebStep_top_gt G topo hN ht_sink (by omega) i hi_eq)]
            simp only [hi_eq]
            split_ifs <;> omega
  have htree : R.IsTreeLike := by
    refine ⟨?_, fun u hu => ?_⟩
    · have hrt : R.root = (⟨2 * N, by dsimp [R]; omega⟩ : Fin R.len) := rfl
      rw [hrt]
      change ∑ i : Fin (2 * N + 1), R.edgeContrib i ⟨2 * N, by dsimp [R]; omega⟩ = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hcontrib, pebEdgeContrib_root_eq_zero hN i]
    · change ∑ i : Fin (2 * N + 1), R.edgeContrib i u = 1
      have hsum : ∑ i : Fin (2 * N + 1), R.edgeContrib i u =
          ∑ i : Fin (2 * N + 1), pebEdgeContrib N i u :=
        Finset.sum_congr rfl fun i _ => hcontrib i u
      rw [hsum]
      exact sum_pebEdgeContrib_eq_one hN u hu
  have hpi : R.IsPiOBDDJoin π := by
    refine ⟨hord_all, fun i => ?_⟩
    dsimp only [R, stepFn]
    by_cases h1 : i.val < N
    · rw [pebStep_lt G topo hN ht_sink i h1]; trivial
    · by_cases h2 : i.val = N
      · rw [pebStep_eq G topo hN ht_sink i h2]; trivial
      · by_cases h3 : i.val < 2 * N
        · by_cases hm1 : i.val = N + 1
          · rw [pebStep_mid_one G topo hN ht_sink i hm1 h3]; trivial
          · rw [pebStep_mid_succ G topo hN ht_sink i (by omega) h3]; trivial
        · have hi_eq : i.val = 2 * N := by have := i.isLt; dsimp [R] at this; omega
          by_cases hN1 : N = 1
          · rw [pebStep_top_one G topo hN ht_sink hN1 i (by rw [hi_eq, hN1])]; trivial
          · rw [pebStep_top_gt G topo hN ht_sink (by omega) i hi_eq]; trivial
  have hdep_leaf : ∀ k : Fin (2 * N + 1), k.val ≤ N → R.nodeDepth k = 0 := by
    intro k hk
    rcases lt_or_eq_of_le hk with hlt | heq
    · exact R.nodeDepth_clause (pebStep_lt G topo hN ht_sink k hlt)
    · exact R.nodeDepth_clause (pebStep_eq G topo hN ht_sink k heq)
  have hdep_mid : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N),
      R.nodeDepth (⟨N + m, by dsimp [R]; omega⟩ : Fin R.len) = m := by
    intro m hm1 hmN
    induction m with
    | zero => omega
    | succ m' ih =>
      let idx : Fin (2 * N + 1) := ⟨N + (m' + 1), by omega⟩
      change R.nodeDepth idx = m' + 1
      cases m' with
      | zero =>
        have hlo : idx.val = Fintype.card V + 1 := by dsimp [idx, N]
        have hhi : idx.val < 2 * Fintype.card V := by dsimp [idx, N]; omega
        have hs := pebStep_mid_one G topo hN ht_sink idx hlo hhi
        rw [R.nodeDepth_join hs]
        have hl0 : R.nodeDepth (⟨0, by dsimp [R]; omega⟩ : Fin R.len) = 0 :=
          hdep_leaf ⟨0, by omega⟩ (Nat.zero_le _)
        have hr0 : R.nodeDepth (⟨1, by dsimp [R]; omega⟩ : Fin R.len) = 0 :=
          hdep_leaf ⟨1, by omega⟩ (by dsimp; omega)
        rw [hl0, hr0]
        rfl
      | succ m'' =>
        have hlo : Fintype.card V + 1 < idx.val := by dsimp [idx, N]; omega
        have hhi : idx.val < 2 * Fintype.card V := by dsimp [idx, N]; omega
        have hs := pebStep_mid_succ G topo hN ht_sink idx hlo hhi
        rw [R.nodeDepth_join hs]
        have hr0 : R.nodeDepth (⟨idx.val - Fintype.card V, by dsimp [R, idx]; omega⟩ : Fin R.len) =
            0 := hdep_leaf ⟨idx.val - N, by omega⟩ (by dsimp [idx]; omega)
        have heq_l : (⟨idx.val - 1, by dsimp [R, idx]; omega⟩ : Fin R.len) =
            ⟨N + (m'' + 1), by dsimp [R]; omega⟩ := Fin.ext (by simp [idx])
        rw [heq_l, ih (by omega) (by omega), hr0]
        simp
  have hdepth : R.depth = N := by
    rw [R.depth_eq]
    by_cases hN1 : N = 1
    · have hs := pebStep_top_one G topo hN ht_sink hN1 ⟨2 * N, by omega⟩ (by dsimp [N]; omega)
      have hrt : R.root = (⟨2 * N, by dsimp [R]; omega⟩ : Fin R.len) := rfl
      rw [hrt, R.nodeDepth_join hs]
      have hl0 : R.nodeDepth (⟨0, by dsimp [R]; omega⟩ : Fin R.len) = 0 :=
        hdep_leaf ⟨0, by omega⟩ (Nat.zero_le _)
      have hr0 : R.nodeDepth (⟨1, by dsimp [R]; omega⟩ : Fin R.len) = 0 :=
        hdep_leaf ⟨1, by omega⟩ (by dsimp; omega)
      rw [hl0, hr0]
      omega
    · have hs := pebStep_top_gt G topo hN ht_sink (by omega) ⟨2 * N, by omega⟩ rfl
      have hrt : R.root = (⟨2 * N, by dsimp [R]; omega⟩ : Fin R.len) := rfl
      rw [hrt, R.nodeDepth_join hs]
      have hr0 : R.nodeDepth (⟨Fintype.card V, by dsimp [R]; omega⟩ : Fin R.len) = 0 :=
        hdep_leaf ⟨N, by omega⟩ (by dsimp; omega)
      have heq_l : (⟨2 * Fintype.card V - 1, by dsimp [R]; omega⟩ : Fin R.len) =
          ⟨N + (N - 1), by dsimp [R]; omega⟩ := Fin.ext (by dsimp [R, N]; omega)
      rw [heq_l, hdep_mid (N - 1) (by omega) (by omega), hr0]
      omega
  have hsize : R.size ≤ 7 * N ^ 2 := by
    change ∑ i : Fin (2 * N + 1), (obddFn i).size ≤ 7 * N ^ 2
    have hsplit : ∑ i : Fin (2 * N + 1), (obddFn i).size =
        (obddFn ⟨2 * N, by omega⟩).size +
        ∑ i ∈ Finset.univ.erase ⟨2 * N, by omega⟩, (obddFn i).size :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
    have hrest : ∑ i ∈ Finset.univ.erase ⟨2 * N, by omega⟩, (obddFn i).size ≤
        ∑ _i ∈ Finset.univ.erase (⟨2 * N, by omega⟩ : Fin (2 * N + 1)), (N + 2) :=
      Finset.sum_le_sum fun i _ => hsz_all i
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at hrest
    change _ ≤ (2 * N + 1 - 1) * (N + 2) at hrest
    have hbound : 1 + 2 * N * (N + 2) ≤ 7 * N ^ 2 := by nlinarith
    rw [hsplit, hobdd_top, OBDD.size_const]
    have hsub : 2 * N + 1 - 1 = 2 * N := by omega
    rw [hsub] at hrest
    omega
  exact ⟨R, htree, hpi, hdepth, hsize⟩

end Lemma5

/-! ### Lemma 8: Minimal Unsatisfiability of `Peb(G)` for Unique-Sink DAGs -/

section Lemma8

/-- In a finite directed acyclic graph with a unique sink `t`, every vertex `v` has a directed
path to `t` (represented by a `List V` starting at `v` and ending at `t`). -/
private theorem exists_path_to_unique_sink [Finite V] (G : Digraph V) (hG : WellFounded G.Adj)
    {t : V} (ht : ∀ v : V, IsSink G v ↔ v = t) (v : V) :
    ∃ p : List V, v ∈ p ∧ t ∈ p ∧
      ∀ w ∈ p, w ≠ v → ∃ u ∈ p, G.Adj u w := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨topo, htopo⟩ := exists_topological_order G hG
  let N := Fintype.card V
  suffices ∀ d : ℕ, ∀ v : V, N - 1 - (topo.symm v).val = d →
      ∃ p : List V, v ∈ p ∧ t ∈ p ∧ ∀ w ∈ p, w ≠ v → ∃ u ∈ p, G.Adj u w by
    exact this (N - 1 - (topo.symm v).val) v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hd
    by_cases hvt : v = t
    · subst hvt
      exact ⟨[v], List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl,
        fun w hw hne => absurd (List.mem_singleton.mp hw) hne⟩
    · have hnot : ¬ IsSink G v := fun hs => hvt ((ht v).mp hs)
      unfold IsSink at hnot
      push Not at hnot
      obtain ⟨w, hvw⟩ := hnot
      have hlt : (topo.symm v).val < (topo.symm w).val :=
        Fin.lt_def.mp (htopo (topo.symm v) (topo.symm w) (by simpa using hvw))
      have hltN : (topo.symm w).val < N := (topo.symm w).isLt
      have hd' : N - 1 - (topo.symm w).val < d := by omega
      obtain ⟨p, hwp, htp, hpred⟩ := ih _ hd' w rfl
      refine ⟨v :: p, List.mem_cons_self, List.mem_cons_of_mem v htp, fun x hx hxv => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxp
      · exact absurd rfl hxv
      · by_cases hxw : x = w
        · subst hxw
          exact ⟨v, List.mem_cons_self, hvw⟩
        · obtain ⟨u, hup, hux⟩ := hpred x hxp hxw
          exact ⟨u, List.mem_cons_of_mem v hup, hux⟩

/-- **Lemma 8**: Let `G` be a finite directed acyclic graph with a unique sink `t`. Then `Peb(G)`
is minimally unsatisfiable: every proper subset `S ⊂ Peb(G)` of its clauses is satisfiable. -/
theorem pebblingCNF_minimal_unsat [Fintype V] [DecidableEq V] (G : Digraph V)
    (hG : WellFounded G.Adj) {t : V} (ht : ∀ v : V, IsSink G v ↔ v = t)
    (S : Finset (Clause V)) (hSsub : S ⊂ (pebblingCNF G).toFinset) :
    ∃ σ : V → Bool, ∀ c ∈ S, c.eval σ = true := by
  classical
  obtain ⟨c₀, hc₀_mem, hc₀_not⟩ := Finset.exists_of_ssubset hSsub
  have hc₀_peb : c₀ ∈ pebblingCNF G := List.mem_toFinset.mp hc₀_mem
  rcases mem_pebblingCNF_iff.mp hc₀_peb with ⟨v, rfl⟩ | ⟨s, hs, rfl⟩
  · -- Case 2: a first-type clause for `v` is missing from `S`
    obtain ⟨p, hvp, htp, hpred⟩ := exists_path_to_unique_sink G hG ht v
    refine ⟨fun w => decide (w ∉ p), fun c hc => ?_⟩
    have hc_peb : c ∈ pebblingCNF G := List.mem_toFinset.mp (hSsub.1 hc)
    rcases mem_pebblingCNF_iff.mp hc_peb with ⟨w, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [eval_firstTypeClause_eq_true_iff]
      intro hall
      by_cases hwp : w ∈ p
      · have hwv : w ≠ v := fun heq => hc₀_not (heq ▸ hc)
        obtain ⟨u, hup, huw⟩ := hpred w hwp hwv
        have hsu := hall u huw
        rw [decide_eq_true_eq] at hsu
        exact absurd hup hsu
      · exact decide_eq_true hwp
    · have hst : s = t := (ht s).mp hs
      rw [hst, eval_secondTypeClause_eq_true_iff]
      exact decide_eq_false (not_not.mpr htp)
  · -- Case 1: the unique second-type clause `(¬t)` is missing from `S`
    have hst : s = t := (ht s).mp hs
    refine ⟨fun _ => true, fun c hc => ?_⟩
    have hc_peb : c ∈ pebblingCNF G := List.mem_toFinset.mp (hSsub.1 hc)
    rcases mem_pebblingCNF_iff.mp hc_peb with ⟨w, rfl⟩ | ⟨s', hs', rfl⟩
    · rw [eval_firstTypeClause_eq_true_iff]
      intro _
      rfl
    · have hs't : s' = t := (ht s').mp hs'
      rw [hs't, ← hst] at hc
      exact absurd hc hc₀_not

/-- Corollary of Lemma 8: in any `OBDD(∧, reordering)` refutation of `Peb(G)` for a unique-sink
DAG `G`, the root node's clause set equals the entire set of clauses of `Peb(G)`. -/
theorem nodeClauses_root_eq_pebblingCNF [Fintype V] [DecidableEq V] (G : Digraph V)
    (hG : WellFounded G.Adj) {t : V} (ht : ∀ v : V, IsSink G v ↔ v = t)
    (R : OBDDRefutation V (pebblingCNF G)) :
    R.nodeClauses R.root = (pebblingCNF G).toFinset := by
  have hsub : R.nodeClauses R.root ⊆ (pebblingCNF G).toFinset := fun c hc =>
    List.mem_toFinset.mpr (R.mem_of_mem_nodeClauses R.root c hc)
  by_contra hne
  have hssub : R.nodeClauses R.root ⊂ (pebblingCNF G).toFinset := lt_of_le_of_ne hsub hne
  obtain ⟨σ, hσ⟩ := pebblingCNF_minimal_unsat G hG ht (R.nodeClauses R.root) hssub
  exact R.nodeClauses_root_unsat σ hσ

end Lemma8

end Papers.lipics_mfcs_2023_72
