module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v2,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2306_04173.LocalFanInequality
public import Papers.arxiv_2306_04173.MultigraphWitnesses
public import Papers.arxiv_2306_04173.SimpleWitnesses

import PaperLib.Combinatorics.Graph.Bipartite
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Discrete

/-!
# Local Vizing's Theorem for Multigraphs and Acyclic Maximum-Degree Colouring

Formalization of the main existence theorems of Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
*"Local version of Vizing's theorem for multi-graphs"* (`arXiv:2306.04173v2`), proved directly from
the Local Fan Inequality on Mathlib's multigraph carrier `Graph α β` and simple-graph carrier
`SimpleGraph α`, strictly isolated in `namespace Papers.arxiv_2306_04173`.

## Main declarations

- `isProperLocalKColoring_empty`, `coloredDegree_empty`, `safeColors_empty`,
  `card_safeColors_empty`, `card_safeColors_le`, `potential_le_mul_card`,
  `potential_empty_le_mul_card`, `potential_empty_le_sq_of_simple`,
  `potential_empty_maxIncidenceCount_add_one_le_sq`, `potential_le_four_mul_card_edges`,
  `potential_empty_le_four_mul_card_edges`: empty partial colourings, $O(|V|^2)$ bounds, and
  sharp $4|E| = O(|E|)$ upper bounds on $\Phi(\phi)$ and $\Phi(\phi_\emptyset)$.
- `IsImprovingVizingStep`, `isImprovingVizingStep_def`, `isImprovingVizingStep_iff`,
  `exists_no_improving_vizing_chain_within_potential`,
  `exists_no_improving_vizing_chain_from_empty`,
  `exists_no_improving_vizing_chain_from_empty_le_four_mul_card_edges`,
  `exists_total_local_coloring_from_empty_within_four_mul_card_edges`: one-step improving
  Vizing-chain transitions and iterative descent trajectories terminating within at most
  $\Phi(\phi_\emptyset) \le 4|E|$ steps.
- `isSome_of_no_improving_vizing_chain`, `exists_isLocalEdgeColoring`,
  `IsLocalEdgeColoring.coe_le_maxIncidenceCount_add_maxMultiplicity`,
  `exists_isLocalEdgeColoring_of_simple`, `simpleGraph_exists_isLocalEdgeColoring`,
  `simpleGraph_exists_edgeColoring_le_max_degree_add_one`,
  `simpleGraph_exists_edgeLabeling_le_max_degree_add_one`: every loopless finite-edge multigraph
  admits a proper local edge colouring, refining Vizing's $\Delta + \pi$ bound and specializing to
  Christiansen's $\max\{d(x), d(y)\} + 1$ bound on simple graphs.
- `IsMinPotentialUncoloredPair`, `isMinPotentialUncoloredPair_def`,
  `isMinPotentialUncoloredPair_iff`, `no_improving_vizing_of_isMinPotentialUncoloredPair`,
  `exists_isMinPotentialUncoloredPair_of_not_exists`,
  `exists_two_degree_eq_of_isMinPotentialUncoloredPair`,
  `exists_isLink_degree_eq_of_isMinPotentialUncoloredPair`: minimum-potential partial colourings
  with an uncoloured edge and existence of two distinct degree-$k$ shifting neighbours.
- `exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq`,
  `simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_ofSimpleGraph_degree_eq`,
  `simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq`,
  `simpleGraph_exists_isLocalEdgeColoring_le_maxDegree_of_isAcyclic`,
  `simpleGraph_exists_edgeLabeling_le_of_isAcyclic_degree_eq`,
  `simpleGraph_exists_edgeLabeling_le_maxDegree_of_isAcyclic`: every finite simple graph of
  maximum degree at most $k$ whose degree-$k$ vertices induce an acyclic subgraph admits a proper
  local edge colouring into $\{1, \dots, k\}$.

## Source correspondence

- Sec. 1, line 103 (Christiansen's local edge-colouring theorem for simple graphs):
  `exists_isLocalEdgeColoring_of_simple`, `simpleGraph_exists_isLocalEdgeColoring`,
  `simpleGraph_exists_edgeColoring_le_max_degree_add_one`,
  `simpleGraph_exists_edgeLabeling_le_max_degree_add_one`.
- Theorem 1 (Sec. 1, line 112; proof in Sec. 3, lines 327–333):
  `isSome_of_no_improving_vizing_chain`, `exists_isLocalEdgeColoring`,
  `IsLocalEdgeColoring.coe_le_maxIncidenceCount_add_maxMultiplicity`.
- Sec. 3, lines 327–335 (potential descent from $\phi_\emptyset$ in at most
  $\Phi(\phi_\emptyset) \le 4|E| = O(|E|)$ steps): `isProperLocalKColoring_empty`,
  `IsImprovingVizingStep`, `exists_no_improving_vizing_chain_within_potential`,
  `exists_no_improving_vizing_chain_from_empty`,
  `exists_no_improving_vizing_chain_from_empty_le_four_mul_card_edges`,
  `exists_total_local_coloring_from_empty_within_four_mul_card_edges`,
  `potential_le_four_mul_card_edges`, `potential_empty_le_four_mul_card_edges`,
  `potential_empty_le_mul_card`, `potential_empty_le_sq_of_simple`,
  `potential_empty_maxIncidenceCount_add_one_le_sq`.
- Claim 2 (Sec. 3, lines 347–353): `IsMinPotentialUncoloredPair`,
  `no_improving_vizing_of_isMinPotentialUncoloredPair`,
  `exists_two_degree_eq_of_isMinPotentialUncoloredPair`,
  `exists_isLink_degree_eq_of_isMinPotentialUncoloredPair`.
- Theorem 2 (Sec. 1, line 124; proof in Sec. 3, lines 344–356):
  `exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq`,
  `simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_ofSimpleGraph_degree_eq`,
  `simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq`,
  `simpleGraph_exists_isLocalEdgeColoring_le_maxDegree_of_isAcyclic`,
  `simpleGraph_exists_edgeLabeling_le_of_isAcyclic_degree_eq`,
  `simpleGraph_exists_edgeLabeling_le_maxDegree_of_isAcyclic`.
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set
open scoped Graph Sym2

/-! ### 1. Empty Partial Colouring, Potential Bounds, and Iterative Potential Descent -/

section PotentialDescent

variable {α β : Type*} {G : Graph α β}

private lemma finite_edgeSet_of_simple (G : Graph α β) [G.Simple] [Finite V(G)] : Finite E(G) := by
  let endpts : E(G) → V(G) × V(G) := fun e ↦
    let h := G.exists_isLink_of_mem_edgeSet e.2
    (⟨h.choose, h.choose_spec.choose_spec.left_mem⟩,
      ⟨h.choose_spec.choose, h.choose_spec.choose_spec.right_mem⟩)
  refine Finite.of_injective endpts fun e₁ e₂ heq ↦ Subtype.ext ?_
  have h₁ : G.IsLink e₁.1 (endpts e₁).1.1 (endpts e₁).2.1 :=
    (G.exists_isLink_of_mem_edgeSet e₁.2).choose_spec.choose_spec
  have h₂ : G.IsLink e₂.1 (endpts e₂).1.1 (endpts e₂).2.1 :=
    (G.exists_isLink_of_mem_edgeSet e₂.2).choose_spec.choose_spec
  have hx : (endpts e₁).1.1 = (endpts e₂).1.1 := congrArg (Subtype.val ∘ Prod.fst) heq
  have hy : (endpts e₁).2.1 = (endpts e₂).2.1 := congrArg (Subtype.val ∘ Prod.snd) heq
  rw [← hx, ← hy] at h₂
  exact h₁.eq h₂

/-- The empty partial edge colouring `fun _ ↦ none` is a proper local `[k]`-colouring for every
bound `k : ℕ`. -/
theorem isProperLocalKColoring_empty (G : Graph α β) (k : ℕ) :
    IsProperLocalKColoring G k (fun _ ↦ none) :=
  isProperLocalKColoring_iff.mpr
    ⟨isProperPartialColoring_iff.mpr (fun _ _ _ _ _ _ hc _ ↦ by cases hc),
      isLocalPartialColoring_iff.mpr (fun _ _ hc ↦ by cases hc),
      fun _ _ hc ↦ by cases hc⟩

/-- Under the empty partial colouring `fun _ ↦ none`, every vertex has coloured degree `0`. -/
@[simp, grind =]
theorem coloredDegree_empty (G : Graph α β) (z : α) :
    coloredDegree G (fun _ ↦ none) z = 0 := by
  rw [coloredDegree_def]
  have hemp : {e : E(G) | ((fun _ : E(G) ↦ (none : Option ℕ+)) e).isSome ∧ G.Inc e.1 z} = ∅ := by
    ext e; simp
  rw [hemp, Set.ncard_empty]

/-- Under the empty partial colouring `fun _ ↦ none`, the safe colours at `z` are precisely the
integers in `[1, min k (G.degree z + maxMultiplicityAt G z)]`. -/
@[simp, grind =]
theorem safeColors_empty (G : Graph α β) (k : ℕ) (z : α) :
    safeColors G k (fun _ ↦ none) z =
      Finset.Icc 1 (min k (G.degree z + maxMultiplicityAt G z)) := by
  ext c
  rw [mem_safeColors_iff, Finset.mem_Icc, le_min_iff]
  simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true]

/-- Under the empty partial colouring `fun _ ↦ none`, the number of safe colours at `z` equals
`min k (G.degree z + maxMultiplicityAt G z)`. -/
@[grind =]
theorem card_safeColors_empty (G : Graph α β) (k : ℕ) (z : α) :
    (safeColors G k (fun _ ↦ none) z).card = min k (G.degree z + maxMultiplicityAt G z) := by
  rw [safeColors_empty, Nat.card_Icc]; omega

/-- At every vertex `z`, at most `k` colours belong to `safeColors G k ϕ z`. -/
theorem card_safeColors_le (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (z : α) :
    (safeColors G k ϕ z).card ≤ k := by
  have hsub : safeColors G k ϕ z ⊆ Finset.Icc 1 k := fun c hc ↦ by
    obtain ⟨h1, hk, _, _⟩ := mem_safeColors_iff.mp hc
    exact Finset.mem_Icc.mpr ⟨h1, hk⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]; omega

/-- On a finite-vertex multigraph, the potential `potential G k ϕ` of any partial colouring `ϕ` is
at most `k * Nat.card V(G)`. -/
theorem potential_le_mul_card (G : Graph α β) [Finite V(G)] (k : ℕ) (ϕ : E(G) → Option ℕ+) :
    potential G k ϕ ≤ k * Nat.card V(G) := by
  have _ := Fintype.ofFinite V(G)
  rw [potential_def, tsum_fintype, Nat.card_eq_fintype_card]
  calc
    ∑ x : V(G), (safeColors G k ϕ x.1).card ≤ ∑ _x : V(G), k :=
      Finset.sum_le_sum fun x _ ↦ card_safeColors_le G k ϕ x.1
    _ = k * Fintype.card V(G) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- On a finite-vertex multigraph, the initial potential `potential G k (fun _ ↦ none)` is at most
`k * Nat.card V(G)`. -/
theorem potential_empty_le_mul_card (G : Graph α β) [Finite V(G)] (k : ℕ) :
    potential G k (fun _ ↦ none) ≤ k * Nat.card V(G) :=
  potential_le_mul_card G k (fun _ ↦ none)

private lemma degree_add_maxMultiplicityAt_le_card_of_simple (G : Graph α β) [G.Simple]
    [Finite V(G)] (x : V(G)) :
    G.degree x.1 + maxMultiplicityAt G x.1 ≤ Nat.card V(G) := by
  classical
  have _ := Fintype.ofFinite V(G)
  have _ : Finite E(G) := finite_edgeSet_of_simple G
  have hdeg : G.degree x.1 ≤ Fintype.card V(G) - 1 := by
    rw [degree_eq_sum_edgeMultiplicity_erase x]
    calc
      ∑ y ∈ Finset.univ.erase x, G.edgeMultiplicity x.1 y.1 ≤
          ∑ _y ∈ Finset.univ.erase x, 1 :=
        Finset.sum_le_sum fun y _ ↦ G.edgeMultiplicity_le_one x.1 y.1
      _ = Fintype.card V(G) - 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hmult : maxMultiplicityAt G x.1 ≤ 1 := maxMultiplicityAt_le_one_of_simple x.1
  have hpos : 1 ≤ Fintype.card V(G) := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [Nat.card_eq_fintype_card]; omega

/-- On a simple finite-vertex graph, the empty partial colouring has potential at most
`Nat.card V(G) ^ 2` for every palette bound `k : ℕ`. -/
theorem potential_empty_le_sq_of_simple (G : Graph α β) [G.Simple] [Finite V(G)] (k : ℕ) :
    potential G k (fun _ ↦ none) ≤ Nat.card V(G) ^ 2 := by
  have _ := Fintype.ofFinite V(G)
  rw [potential_def, tsum_fintype]
  calc
    ∑ x : V(G), (safeColors G k (fun _ ↦ none) x.1).card ≤
        ∑ _x : V(G), Nat.card V(G) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [card_safeColors_empty]
      exact (min_le_right _ _).trans (degree_add_maxMultiplicityAt_le_card_of_simple G x)
    _ = Nat.card V(G) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, sq]

/-- On a simple finite-vertex graph, the initial potential at palette bound
`G.maxIncidenceCount + 1` is at most `Nat.card V(G) ^ 2`. -/
theorem potential_empty_maxIncidenceCount_add_one_le_sq (G : Graph α β) [G.Simple]
    [Finite V(G)] :
    potential G (G.maxIncidenceCount + 1) (fun _ ↦ none) ≤ Nat.card V(G) ^ 2 :=
  potential_empty_le_sq_of_simple G (G.maxIncidenceCount + 1)

private noncomputable def mainIncidentVertexFinset (G : Graph α β) [Finite E(G)] :
    Finset V(G) := by
  classical
  have _ := Fintype.ofFinite E(G)
  exact Finset.univ.biUnion fun e : E(G) ↦
    let h := G.exists_isLink_of_mem_edgeSet e.2
    {⟨h.choose, h.choose_spec.choose_spec.left_mem⟩,
      ⟨h.choose_spec.choose, h.choose_spec.choose_spec.right_mem⟩}

private lemma mem_mainIncidentVertexFinset_of_inc {G : Graph α β} [Finite E(G)] {e : E(G)}
    {x : V(G)} (hinc : G.Inc e.1 x.1) : x ∈ mainIncidentVertexFinset G := by
  unfold mainIncidentVertexFinset
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨e, (hinc.eq_or_eq_of_isLink
    (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec).imp
    Subtype.ext Subtype.ext⟩

private lemma card_safeColors_eq_zero_of_notMem_mainIncident (G : Graph α β) [Finite E(G)]
    (k : ℕ) (ϕ : E(G) → Option ℕ+) {x : V(G)} (hx : x ∉ mainIncidentVertexFinset G) :
    (safeColors G k ϕ x.1).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  apply safeColors_eq_empty_of_incidenceSet_eq_empty
  ext b
  simp only [Graph.mem_incidenceSet, mem_empty_iff_false, iff_false]
  intro hinc
  exact hx (mem_mainIncidentVertexFinset_of_inc (e := ⟨b, hinc.edge_mem⟩) hinc)

private lemma sum_degree_mainIncidentVertexFinset (G : Graph α β) [G.Loopless] [Finite E(G)] :
    ∑ x ∈ mainIncidentVertexFinset G, G.degree x.1 = 2 * Nat.card E(G) := by
  classical
  have _ := Fintype.ofFinite E(G)
  have hdeg_eq : ∀ x : V(G),
      G.degree x.1 = ∑ e : E(G), if G.Inc e.1 x.1 then 1 else 0 := fun x ↦ by
    rw [G.degree_eq_incidenceCount, ← G.card_filter_inc_eq_incidenceCount x.1,
      Finset.card_filter]
  calc
    ∑ x ∈ mainIncidentVertexFinset G, G.degree x.1
        = ∑ x ∈ mainIncidentVertexFinset G, ∑ e : E(G), if G.Inc e.1 x.1 then 1 else 0 :=
      Finset.sum_congr rfl fun x _ ↦ hdeg_eq x
    _ = ∑ e : E(G), ∑ x ∈ mainIncidentVertexFinset G, if G.Inc e.1 x.1 then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ e : E(G), (mainIncidentVertexFinset G |>.filter fun x : V(G) ↦ G.Inc e.1 x.1).card :=
      Finset.sum_congr rfl fun e _ ↦ by rw [Finset.card_filter]
    _ = ∑ _e : E(G), 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet e.2
      let xa : V(G) := ⟨a, hab.left_mem⟩
      let xb : V(G) := ⟨b, hab.right_mem⟩
      have hne : xa ≠ xb := fun heq ↦ hab.ne (congrArg Subtype.val heq)
      have hxa_mem : xa ∈ mainIncidentVertexFinset G :=
        mem_mainIncidentVertexFinset_of_inc hab.inc_left
      have hxb_mem : xb ∈ mainIncidentVertexFinset G :=
        mem_mainIncidentVertexFinset_of_inc hab.inc_right
      have hfilt :
          (mainIncidentVertexFinset G |>.filter fun x : V(G) ↦ G.Inc e.1 x.1) = {xa, xb} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hinc⟩
          exact (hinc.eq_or_eq_of_isLink hab).imp Subtype.ext Subtype.ext
        · rintro (rfl | rfl)
          · exact ⟨hxa_mem, hab.inc_left⟩
          · exact ⟨hxb_mem, hab.inc_right⟩
      rw [hfilt, Finset.card_pair hne]
    _ = 2 * Nat.card E(G) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- On any loopless finite-edge multigraph, the potential `potential G k ϕ` of any partial
colouring `ϕ` is at most `4 * Nat.card E(G)` (`O(|E|)`). -/
theorem potential_le_four_mul_card_edges (G : Graph α β) [G.Loopless] [Finite E(G)]
    (k : ℕ) (ϕ : E(G) → Option ℕ+) :
    potential G k ϕ ≤ 4 * Nat.card E(G) := by
  have hpot : potential G k ϕ =
      ∑ x ∈ mainIncidentVertexFinset G, (safeColors G k ϕ x.1).card := by
    rw [potential_def]
    exact tsum_eq_sum fun x hx ↦ card_safeColors_eq_zero_of_notMem_mainIncident G k ϕ hx
  have hle : ∀ x ∈ mainIncidentVertexFinset G,
      (safeColors G k ϕ x.1).card ≤ 2 * G.degree x.1 := fun x _ ↦ by
    have hsub : safeColors G k ϕ x.1 ⊆
        Finset.Icc 1 (G.degree x.1 + maxMultiplicityAt G x.1) := fun c hc ↦ by
      obtain ⟨h1, _, hloc, _⟩ := mem_safeColors_iff.mp hc
      exact Finset.mem_Icc.mpr ⟨h1, hloc⟩
    have hcard : (safeColors G k ϕ x.1).card ≤ G.degree x.1 + maxMultiplicityAt G x.1 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Icc]; omega
    have hmult := maxMultiplicityAt_le_degree (G := G) x.1
    omega
  calc
    potential G k ϕ = ∑ x ∈ mainIncidentVertexFinset G, (safeColors G k ϕ x.1).card := hpot
    _ ≤ ∑ x ∈ mainIncidentVertexFinset G, 2 * G.degree x.1 := Finset.sum_le_sum hle
    _ = 2 * ∑ x ∈ mainIncidentVertexFinset G, G.degree x.1 := (Finset.mul_sum ..).symm
    _ = 4 * Nat.card E(G) := by
      rw [sum_degree_mainIncidentVertexFinset G]; omega

/-- On any loopless finite-edge multigraph, the initial potential `potential G k (fun _ ↦ none)`
is at most `4 * Nat.card E(G)` (`O(|E|)`). -/
theorem potential_empty_le_four_mul_card_edges (G : Graph α β) [G.Loopless] [Finite E(G)]
    (k : ℕ) :
    potential G k (fun _ ↦ none) ≤ 4 * Nat.card E(G) :=
  potential_le_four_mul_card_edges G k (fun _ ↦ none)

/-- A partial colouring `ϕ'` is obtained from `ϕ` in one **improving Vizing-chain step** if there
exists a `ϕ`-safe Vizing chain `C` such that either `ϕ' = chainShift ϕ C` strictly decreases the
potential, or `ϕ'` extends `chainShift ϕ C` by colouring the final uncoloured edge `C.getLast _`
with some colour `c : ℕ+` while remaining a proper local `[k]`-colouring. -/
@[expose, nolint defsWithUnderscore]
def IsImprovingVizingStep (G : Graph α β) (k : ℕ) (ϕ ϕ' : E(G) → Option ℕ+) : Prop :=
  ∃ (C : List E(G)), IsVizingChain G ϕ C ∧ ∃ (hC : IsSafeChain G ϕ C),
    (ϕ' = chainShift ϕ C ∧ potential G k ϕ' < potential G k ϕ) ∨
      ∃ c : ℕ+, ϕ' = (by
        classical exact Function.update (chainShift ϕ C) (C.getLast hC.1.1) (some c)) ∧
        IsProperLocalKColoring G k ϕ'

theorem isImprovingVizingStep_def (G : Graph α β) (k : ℕ) (ϕ ϕ' : E(G) → Option ℕ+) :
    IsImprovingVizingStep G k ϕ ϕ' =
      (∃ (C : List E(G)), IsVizingChain G ϕ C ∧ ∃ (hC : IsSafeChain G ϕ C),
        (ϕ' = chainShift ϕ C ∧ potential G k ϕ' < potential G k ϕ) ∨
          ∃ c : ℕ+, ϕ' = (by
            classical exact Function.update (chainShift ϕ C) (C.getLast hC.1.1) (some c)) ∧
            IsProperLocalKColoring G k ϕ') := rfl

@[grind =]
theorem isImprovingVizingStep_iff {G : Graph α β} {k : ℕ} {ϕ ϕ' : E(G) → Option ℕ+} :
    IsImprovingVizingStep G k ϕ ϕ' ↔
      ∃ (C : List E(G)), IsVizingChain G ϕ C ∧ ∃ (hC : IsSafeChain G ϕ C),
        (ϕ' = chainShift ϕ C ∧ potential G k ϕ' < potential G k ϕ) ∨
          ∃ c : ℕ+, ϕ' = (by
            classical exact Function.update (chainShift ϕ C) (C.getLast hC.1.1) (some c)) ∧
            IsProperLocalKColoring G k ϕ' := Iff.rfl

/-- An improving Vizing-chain step preserves `IsProperLocalKColoring G k`. -/
theorem IsImprovingVizingStep.isProperLocalKColoring [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ ϕ' : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ)
    (hstep : IsImprovingVizingStep G k ϕ ϕ') : IsProperLocalKColoring G k ϕ' := by
  obtain ⟨C, _, hC, ⟨rfl, _⟩ | ⟨_, _, hupd⟩⟩ := hstep
  · exact isProperLocalKColoring_chainShift_of_isSafeChain hϕ hC
  · exact hupd

/-- An improving Vizing-chain step from a proper local `[k]`-colouring strictly decreases the
potential `potential G k`. -/
theorem IsImprovingVizingStep.potential_lt [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ ϕ' : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ)
    (hstep : IsImprovingVizingStep G k ϕ ϕ') : potential G k ϕ' < potential G k ϕ := by
  classical
  obtain ⟨C, _, hC, ⟨rfl, hlt⟩ | ⟨c, hupd_eq, hupd⟩⟩ := hstep
  · exact hlt
  · rw [hupd_eq] at hupd ⊢
    exact (potential_update_some_lt (chainShift_getLast ϕ hC.1.1) hupd).trans_le
      (potential_chainShift_le_of_isSafeChain hϕ hC)

/-- Every improving Vizing chain yields a one-step improving Vizing-chain transition. -/
theorem exists_isImprovingVizingStep_of_exists_improving_vizing {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (h : ∃ C, IsVizingChain G ϕ C ∧ IsImprovingChain G k ϕ C) :
    ∃ ϕ', IsImprovingVizingStep G k ϕ ϕ' := by
  obtain ⟨C, hV, hC, hlt | ⟨c, hupd⟩⟩ := h
  · exact ⟨chainShift ϕ C, C, hV, hC, Or.inl ⟨rfl, hlt⟩⟩
  · exact ⟨_, C, hV, hC, Or.inr ⟨c, rfl, hupd⟩⟩

/-- Starting from any proper local `[k]`-colouring `ϕ₀` of a loopless finite-edge multigraph,
iteratively applying improving Vizing chains along a concrete trajectory `seq` of length `steps`
terminates in `steps ≤ potential G k ϕ₀` steps at a proper local `[k]`-colouring `ϕ` with
`potential G k ϕ + steps ≤ potential G k ϕ₀` admitting no improving Vizing chain. -/
theorem exists_no_improving_vizing_chain_within_potential [G.Loopless] [Finite E(G)] (k : ℕ)
    {ϕ₀ : E(G) → Option ℕ+} (hϕ₀ : IsProperLocalKColoring G k ϕ₀) :
    ∃ (steps : ℕ) (ϕ : E(G) → Option ℕ+)
      (seq : Fin (steps + 1) → (E(G) → Option ℕ+)),
      seq 0 = ϕ₀ ∧ seq (Fin.last steps) = ϕ ∧
      (∀ t : Fin steps, IsImprovingVizingStep G k (seq t.castSucc) (seq t.succ)) ∧
      steps ≤ potential G k ϕ₀ ∧ IsProperLocalKColoring G k ϕ ∧
      potential G k ϕ + steps ≤ potential G k ϕ₀ ∧
      ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C := by
  suffices ∀ (m : ℕ) (ϕ₀ : E(G) → Option ℕ+),
      IsProperLocalKColoring G k ϕ₀ → potential G k ϕ₀ = m →
      ∃ (steps : ℕ) (ϕ : E(G) → Option ℕ+)
        (seq : Fin (steps + 1) → (E(G) → Option ℕ+)),
        seq 0 = ϕ₀ ∧ seq (Fin.last steps) = ϕ ∧
        (∀ t : Fin steps, IsImprovingVizingStep G k (seq t.castSucc) (seq t.succ)) ∧
        steps ≤ potential G k ϕ₀ ∧ IsProperLocalKColoring G k ϕ ∧
        potential G k ϕ + steps ≤ potential G k ϕ₀ ∧
        ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C from
    this (potential G k ϕ₀) ϕ₀ hϕ₀ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ϕ₀ hϕ₀ hm
    by_cases hex : ∃ C, IsVizingChain G ϕ₀ C ∧ IsImprovingChain G k ϕ₀ C
    · obtain ⟨ϕ₁, hstep⟩ := exists_isImprovingVizingStep_of_exists_improving_vizing hex
      have hϕ₁ : IsProperLocalKColoring G k ϕ₁ := hstep.isProperLocalKColoring hϕ₀
      have hlt : potential G k ϕ₁ < potential G k ϕ₀ := hstep.potential_lt hϕ₀
      obtain ⟨steps, ϕ, seq, h0, hlast, hseq, hsteps, hϕ, hpot, hno⟩ :=
        ih (potential G k ϕ₁) (hm ▸ hlt) ϕ₁ hϕ₁ rfl
      refine ⟨steps + 1, ϕ, Fin.cons ϕ₀ seq, Fin.cons_zero _ _, ?_, ?_,
        by omega, hϕ, by omega, hno⟩
      · simpa [Fin.succ_last] using hlast
      · intro t
        refine Fin.cases ?_ (fun t₀ ↦ ?_) t
        · simpa [Fin.cons_zero, Fin.cons_succ, h0] using hstep
        · simpa [Fin.castSucc_succ, Fin.cons_succ] using hseq t₀
    · exact ⟨0, ϕ₀, fun _ ↦ ϕ₀, rfl, rfl, fun t ↦ Fin.elim0 t, Nat.zero_le _, hϕ₀,
        by omega, fun C hV hI ↦ hex ⟨C, hV, hI⟩⟩

/-- Starting from the empty colouring `fun _ ↦ none` of a loopless finite-edge multigraph, there
exists a proper local `[k]`-colouring admitting no improving Vizing chain reached along a trajectory
of at most `potential G k (fun _ ↦ none)` improving Vizing-chain steps. -/
theorem exists_no_improving_vizing_chain_from_empty (G : Graph α β) [G.Loopless] [Finite E(G)]
    (k : ℕ) :
    ∃ (steps : ℕ) (ϕ : E(G) → Option ℕ+)
      (seq : Fin (steps + 1) → (E(G) → Option ℕ+)),
      seq 0 = (fun _ ↦ none) ∧ seq (Fin.last steps) = ϕ ∧
      (∀ t : Fin steps, IsImprovingVizingStep G k (seq t.castSucc) (seq t.succ)) ∧
      steps ≤ potential G k (fun _ ↦ none) ∧ IsProperLocalKColoring G k ϕ ∧
      potential G k ϕ + steps ≤ potential G k (fun _ ↦ none) ∧
      ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C :=
  exists_no_improving_vizing_chain_within_potential k (isProperLocalKColoring_empty G k)

/-- Starting from the empty colouring `fun _ ↦ none` of a loopless finite-edge multigraph,
potential descent along improving Vizing-chain steps terminates in at most `4 * Nat.card E(G)`
(`O(|E|)`) steps. -/
theorem exists_no_improving_vizing_chain_from_empty_le_four_mul_card_edges
    (G : Graph α β) [G.Loopless] [Finite E(G)] (k : ℕ) :
    ∃ (steps : ℕ) (ϕ : E(G) → Option ℕ+)
      (seq : Fin (steps + 1) → (E(G) → Option ℕ+)),
      seq 0 = (fun _ ↦ none) ∧ seq (Fin.last steps) = ϕ ∧
      (∀ t : Fin steps, IsImprovingVizingStep G k (seq t.castSucc) (seq t.succ)) ∧
      steps ≤ 4 * Nat.card E(G) ∧ IsProperLocalKColoring G k ϕ ∧
      potential G k ϕ + steps ≤ potential G k (fun _ ↦ none) ∧
      ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C := by
  obtain ⟨steps, ϕ, seq, h0, hlast, hseq, hsteps, hϕ, hpot, hno⟩ :=
    exists_no_improving_vizing_chain_from_empty G k
  exact ⟨steps, ϕ, seq, h0, hlast, hseq,
    hsteps.trans (potential_empty_le_four_mul_card_edges G k), hϕ, hpot, hno⟩

end PotentialDescent

/-! ### 2. Local Version of Vizing's Theorem for Multigraphs and Simple-Graph Specializations -/

section LocalVizingTheorem

/-- If `G.degree z + maxMultiplicityAt G z ≤ k` for every `z ∈ V(G)` and `ϕ` is a proper local
`[k]`-colouring admitting no improving Vizing chain, then `ϕ` colours every edge of `G`. -/
theorem isSome_of_no_improving_vizing_chain {α β : Type*} {G : Graph α β} [G.Loopless]
    [Finite E(G)] {k : ℕ} (hk : ∀ z ∈ V(G), G.degree z + maxMultiplicityAt G z ≤ k)
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C) (e : E(G)) :
    (ϕ e).isSome := by
  rw [← Option.ne_none_iff_isSome]
  intro he
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
  obtain ⟨F, hF⟩ := exists_isMaximalMultiFan k ϕ hxy.inc_left
  have hΔ : G.maxIncidenceCount ≤ k :=
    maxIncidenceCount_le_iff_degree_le.mpr fun z hz ↦ (Nat.le_add_right _ _).trans (hk z hz)
  have hsum := local_fan_inequality_sum hΔ hϕ hno_imp he hF
  have hF_fan : IsMultiFan G k ϕ e x F := (isMaximalMultiFan_iff.mp hF).1
  have hF_links := (isMultiFan_iff.mp hF_fan).2.2.2.1
  have hle_zero : ∑ z ∈ multiFanVertexFinset F,
      (((multiFanGraph G F).edgeMultiplicity x z : ℤ) -
        (min k (G.degree z + maxMultiplicityAt G z) : ℤ) + (coloredDegree G ϕ z : ℤ)) ≤ 0 := by
    refine Finset.sum_nonpos fun z hz ↦ ?_
    obtain ⟨p, hp, rfl⟩ := mem_multiFanVertexFinset_iff.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hlink_i := hF_links i hi
    have hkx : G.degree (F[i]'hi).2 + maxMultiplicityAt G (F[i]'hi).2 ≤ k :=
      hk (F[i]'hi).2 hlink_i.right_mem
    have hmult_le : (multiFanGraph G F).edgeMultiplicity x (F[i]'hi).2 ≤
        maxMultiplicityAt G (F[i]'hi).2 :=
      (edgeMultiplicity_multiFanGraph_le F x (F[i]'hi).2).trans
        (G.edgeMultiplicity_symm x (F[i]'hi).2 ▸
          edgeMultiplicity_le_maxMultiplicityAt hxy.left_mem hlink_i.ne)
    have hcd_le : coloredDegree G ϕ (F[i]'hi).2 ≤ G.degree (F[i]'hi).2 :=
      coloredDegree_le_degree ϕ (F[i]'hi).2
    omega
  omega

/-- Algorithmic potential descent from the empty colouring `fun _ ↦ none` with palette bound
`k ≥ max_{z ∈ V(G)} (d(z) + π(z))` reaches a total proper local `[k]`-colouring along a
concrete trajectory of at most `4 * Nat.card E(G)` (`O(|E|)`) improving Vizing-chain steps
(`main.tex:335`). -/
theorem exists_total_local_coloring_from_empty_within_four_mul_card_edges {α β : Type*}
    (G : Graph α β) [G.Loopless] [Finite E(G)] {k : ℕ}
    (hk : ∀ z ∈ V(G), G.degree z + maxMultiplicityAt G z ≤ k) :
    ∃ (steps : ℕ) (ϕ : E(G) → Option ℕ+)
      (seq : Fin (steps + 1) → (E(G) → Option ℕ+)),
      seq 0 = (fun _ ↦ none) ∧ seq (Fin.last steps) = ϕ ∧
      (∀ t : Fin steps, IsImprovingVizingStep G k (seq t.castSucc) (seq t.succ)) ∧
      steps ≤ 4 * Nat.card E(G) ∧ IsProperLocalKColoring G k ϕ ∧
      (∀ e : E(G), (ϕ e).isSome) ∧
      potential G k ϕ + steps ≤ potential G k (fun _ ↦ none) := by
  obtain ⟨steps, ϕ, seq, h0, hlast, hseq, hsteps, hϕ, hpot, hno_imp⟩ :=
    exists_no_improving_vizing_chain_from_empty_le_four_mul_card_edges G k
  exact ⟨steps, ϕ, seq, h0, hlast, hseq, hsteps, hϕ,
    isSome_of_no_improving_vizing_chain hk hϕ hno_imp, hpot⟩

/-- **Local Vizing's theorem for multigraphs**: every loopless multigraph with finitely many edges
admits a proper local edge colouring into `ℕ+`. -/
theorem exists_isLocalEdgeColoring {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)] :
    ∃ ϕ : G.EdgeColoring ℕ+, IsLocalEdgeColoring G ϕ := by
  let S : Set ℕ := (fun z ↦ G.degree z + maxMultiplicityAt G z) '' V(G)
  have hbdd : BddAbove S := by
    refine ⟨2 * E(G).ncard, ?_⟩
    rintro _ ⟨z, -, rfl⟩
    have hdeg_le : G.degree z ≤ E(G).ncard := by
      rw [G.degree_eq_incidenceCount, G.incidenceCount_def]
      exact Set.ncard_le_ncard (G.incidenceSet_subset_edgeSet z) (Set.toFinite E(G))
    have hmult_le : maxMultiplicityAt G z ≤ G.degree z := maxMultiplicityAt_le_degree z
    dsimp only; omega
  let k : ℕ := sSup S
  have hk : ∀ z ∈ V(G), G.degree z + maxMultiplicityAt G z ≤ k :=
    fun z hz ↦ le_csSup hbdd ⟨z, hz, rfl⟩
  obtain ⟨_, ϕ, _, _, _, _, _, hϕ, _, hno_imp⟩ :=
    exists_no_improving_vizing_chain_within_potential k (isProperLocalKColoring_empty G k)
  have htotal : ∀ e : E(G), (ϕ e).isSome :=
    isSome_of_no_improving_vizing_chain hk hϕ hno_imp
  exact ⟨hϕ.toEdgeColoring htotal, hϕ.isLocalEdgeColoring_toEdgeColoring htotal⟩

/-- Every proper local edge colouring of a loopless finite-vertex multigraph takes values at most
the global Vizing bound `G.maxIncidenceCount + G.maxMultiplicity`. -/
theorem IsLocalEdgeColoring.coe_le_maxIncidenceCount_add_maxMultiplicity {α β : Type*}
    {G : Graph α β} [G.Loopless] [Finite V(G)] {ϕ : G.EdgeColoring ℕ+}
    (hϕ : IsLocalEdgeColoring G ϕ) (e : E(G)) :
    (ϕ e : ℕ) ≤ G.maxIncidenceCount + G.maxMultiplicity := by
  obtain ⟨x, _, hle⟩ := isLocalEdgeColoring_iff_exists_inc.mp hϕ e
  have hdeg : G.degree x ≤ G.maxIncidenceCount := by
    rw [G.degree_eq_incidenceCount]
    exact G.incidenceCount_le_maxIncidenceCount x
  exact hle.trans (Nat.add_le_add hdeg (maxMultiplicityAt_le_maxMultiplicity x))

/-- **Christiansen's local edge-colouring theorem on simple multigraphs**: every simple graph with
finitely many edges admits a proper edge colouring `ϕ : G.EdgeColoring ℕ+` satisfying
`(ϕ e : ℕ) ≤ max (G.degree x) (G.degree y) + 1` on every link `G.IsLink e.1 x y`. -/
theorem exists_isLocalEdgeColoring_of_simple {α β : Type*} (G : Graph α β) [G.Simple]
    [Finite E(G)] :
    ∃ ϕ : G.EdgeColoring ℕ+,
      ∀ ⦃e : E(G)⦄ ⦃x y : α⦄, G.IsLink e.1 x y → (ϕ e : ℕ) ≤ max (G.degree x) (G.degree y) + 1 := by
  obtain ⟨ϕ, hϕ⟩ := exists_isLocalEdgeColoring G
  exact ⟨ϕ, isLocalEdgeColoring_iff_of_simple.mp hϕ⟩

/-- **Christiansen's local edge-colouring theorem on `SimpleGraph α`**: every simple graph with
finitely many edges admits a proper local edge colouring of `Graph.ofSimpleGraph H`. -/
theorem simpleGraph_exists_isLocalEdgeColoring {α : Type*} (H : SimpleGraph α)
    [Finite H.edgeSet] :
    ∃ ϕ : (Graph.ofSimpleGraph H).EdgeColoring ℕ+,
      IsLocalEdgeColoring (Graph.ofSimpleGraph H) ϕ :=
  have _ : Finite E(Graph.ofSimpleGraph H) := by
    rw [Graph.edgeSet_ofSimpleGraph]
    infer_instance
  exists_isLocalEdgeColoring (Graph.ofSimpleGraph H)

/-- Explicit degree-bound form of Christiansen's theorem on a finite `SimpleGraph α`: every edge
`e = s(x, y)` with `H.Adj x y` receives a proper colour at most `max (H.degree x) (H.degree y) + 1`.
-/
theorem simpleGraph_exists_edgeColoring_le_max_degree_add_one {α : Type*} [Fintype α]
    (H : SimpleGraph α) [DecidableRel H.Adj] :
    ∃ ϕ : (Graph.ofSimpleGraph H).EdgeColoring ℕ+,
      ∀ (e : E(Graph.ofSimpleGraph H)) {x y : α},
        e.1 = s(x, y) → (ϕ e : ℕ) ≤ max (H.degree x) (H.degree y) + 1 := by
  obtain ⟨ϕ, hϕ⟩ := exists_isLocalEdgeColoring_of_simple (Graph.ofSimpleGraph H)
  refine ⟨ϕ, fun ⟨b, hb⟩ {x y} he ↦ ?_⟩
  have hb_mem : b ∈ H.edgeSet := by rwa [Graph.edgeSet_ofSimpleGraph] at hb
  have hlink : (Graph.ofSimpleGraph H).IsLink b x y := by
    rw [Graph.ofSimpleGraph_isLink]; exact ⟨he, hb_mem⟩
  simpa [Graph.degree_ofSimpleGraph] using hϕ (e := ⟨b, hb⟩) hlink

private lemma isProperEdgeColoring_of_ofSimpleGraph {α : Type*} (H : SimpleGraph α)
    (ϕ : (Graph.ofSimpleGraph H).EdgeColoring ℕ+) :
    H.IsProperEdgeColoring
      (show H.EdgeLabeling ℕ+ from
        fun e ↦ ϕ ⟨e.1, (Graph.edgeSet_ofSimpleGraph H).symm ▸ e.2⟩) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  by_contra hne
  let e₁ : E(Graph.ofSimpleGraph H) := ⟨s(v, w₁), (Graph.edgeSet_ofSimpleGraph H).symm ▸ h₁⟩
  let e₂ : E(Graph.ofSimpleGraph H) := ⟨s(v, w₂), (Graph.edgeSet_ofSimpleGraph H).symm ▸ h₂⟩
  have he_ne : e₁ ≠ e₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨hvw₂, _⟩
    · exact hne rfl
    · exact h₂.ne hvw₂
  exact ϕ.ne_of_inc (x := v) he_ne (by simp [e₁, Graph.inc_ofSimpleGraph, h₁])
    (by simp [e₂, Graph.inc_ofSimpleGraph, h₂]) hcol

/-- Direct `SimpleGraph.EdgeLabeling` form of Christiansen's theorem on a finite `SimpleGraph α`.
-/
theorem simpleGraph_exists_edgeLabeling_le_max_degree_add_one {α : Type*} [Fintype α]
    (H : SimpleGraph α) [DecidableRel H.Adj] :
    ∃ c : H.EdgeLabeling ℕ+, H.IsProperEdgeColoring c ∧
      ∀ (e : H.edgeSet) {x y : α},
        e.1 = s(x, y) → (c e : ℕ) ≤ max (H.degree x) (H.degree y) + 1 := by
  obtain ⟨ϕ, hϕ⟩ := simpleGraph_exists_edgeColoring_le_max_degree_add_one H
  exact ⟨(show H.EdgeLabeling ℕ+ from
      fun e ↦ ϕ ⟨e.1, (Graph.edgeSet_ofSimpleGraph H).symm ▸ e.2⟩),
    isProperEdgeColoring_of_ofSimpleGraph H ϕ,
    fun ⟨b, hb⟩ {x y} he ↦ hϕ ⟨b, (Graph.edgeSet_ofSimpleGraph H).symm ▸ hb⟩ he⟩

end LocalVizingTheorem

/-! ### 3. Minimum-Potential Uncoloured Pairs and Acyclic Maximum-Degree Colouring -/

section AcyclicMaxDegree

section MinPotentialPairs

variable {α β : Type*} {G : Graph α β}

/-- A pair `(ϕ, e)` belongs to the minimum-potential uncoloured class for bound `k` if `ϕ` is a
proper local `[k]`-colouring minimizing `potential G k` among all proper local `[k]`-colourings
and leaving edge `e` uncoloured (`ϕ e = none`). -/
@[expose, nolint defsWithUnderscore]
def IsMinPotentialUncoloredPair (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (e : E(G)) :
    Prop :=
  IsProperLocalKColoring G k ϕ ∧
    (∀ ψ, IsProperLocalKColoring G k ψ → potential G k ϕ ≤ potential G k ψ) ∧
    ϕ e = none

/-- Definitional expansion of `IsMinPotentialUncoloredPair`. -/
theorem isMinPotentialUncoloredPair_def (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+)
    (e : E(G)) :
    IsMinPotentialUncoloredPair G k ϕ e =
      (IsProperLocalKColoring G k ϕ ∧
        (∀ ψ, IsProperLocalKColoring G k ψ → potential G k ϕ ≤ potential G k ψ) ∧
        ϕ e = none) := rfl

/-- Logical characterization of `IsMinPotentialUncoloredPair`. -/
@[grind =]
theorem isMinPotentialUncoloredPair_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+}
    {e : E(G)} :
    IsMinPotentialUncoloredPair G k ϕ e ↔
      IsProperLocalKColoring G k ϕ ∧
        (∀ ψ, IsProperLocalKColoring G k ψ → potential G k ϕ ≤ potential G k ψ) ∧
        ϕ e = none := Iff.rfl

/-- No improving Vizing chain exists for the partial colouring of a minimum-potential uncoloured
pair `(ϕ, e)`. -/
theorem no_improving_vizing_of_isMinPotentialUncoloredPair [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} {e : E(G)} (hC : IsMinPotentialUncoloredPair G k ϕ e) :
    ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C := by
  obtain ⟨hϕ, hmin, _⟩ := isMinPotentialUncoloredPair_iff.mp hC
  intro C hV himp
  obtain ⟨ϕ', hϕ', hlt⟩ :=
    exists_properLocal_potential_lt_of_exists_improving_vizing hϕ ⟨C, hV, himp⟩
  exact absurd (hmin ϕ' hϕ') (not_le_of_gt hlt)

/-- If no total proper local edge colouring of `G` with colours at most `k` exists, then there
exists a minimum-potential uncoloured pair `(ϕ, e)`. -/
theorem exists_isMinPotentialUncoloredPair_of_not_exists (G : Graph α β) (k : ℕ)
    (hno : ¬ ∃ ϕ : G.EdgeColoring ℕ+, IsLocalEdgeColoring G ϕ ∧ ∀ e : E(G), (ϕ e : ℕ) ≤ k) :
    ∃ (ϕ : E(G) → Option ℕ+) (e : E(G)), IsMinPotentialUncoloredPair G k ϕ e := by
  let S : Set ℕ := (potential G k) '' {ψ : E(G) → Option ℕ+ | IsProperLocalKColoring G k ψ}
  have hne : S.Nonempty := ⟨potential G k (fun _ ↦ none), fun _ ↦ none,
    isProperLocalKColoring_empty G k, rfl⟩
  obtain ⟨m, ⟨ϕ, hϕ, rfl⟩, hmin_m⟩ := WellFounded.has_min Nat.lt_wfRel.wf S hne
  have hmin : ∀ ψ, IsProperLocalKColoring G k ψ → potential G k ϕ ≤ potential G k ψ :=
    fun ψ hψ ↦ not_lt.mp (hmin_m (potential G k ψ) ⟨ψ, hψ, rfl⟩)
  by_cases htotal : ∀ e : E(G), (ϕ e).isSome
  · exact False.elim (hno ⟨hϕ.toEdgeColoring htotal,
      hϕ.isLocalEdgeColoring_toEdgeColoring htotal, hϕ.coe_toEdgeColoring_le htotal⟩)
  · push Not at htotal
    obtain ⟨e, he⟩ := htotal
    exact ⟨ϕ, e, isMinPotentialUncoloredPair_iff.mpr
      ⟨hϕ, hmin, Option.not_isSome_iff_eq_none.mp he⟩⟩

private lemma exists_link_and_minPotential_of_mem_multiFanVertexFinset [G.Loopless] [Finite E(G)]
    {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)} {x y : α} {F : List (E(G) × α)}
    (hC : IsMinPotentialUncoloredPair G k ϕ e) (hF : IsMultiFan G k ϕ e x F)
    (hy : y ∈ multiFanVertexFinset F) :
    ∃ (f : E(G)) (ϕ' : E(G) → Option ℕ+),
      G.IsLink f.1 x y ∧ IsMinPotentialUncoloredPair G k ϕ' f := by
  obtain ⟨hϕ, hmin, he⟩ := isMinPotentialUncoloredPair_iff.mp hC
  obtain ⟨p, hp, rfl⟩ := mem_multiFanVertexFinset_iff.mp hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨m, idx, _, hidx0, _, hC_safe⟩ := exists_safeChain_of_isMultiFan hϕ.proper he hF hi
  let C := List.ofFn fun r : Fin (m + 1) ↦ (F[(idx r.rev).1]'(idx r.rev).2).1
  have hC_ne : C ≠ [] := (isPhiChain_iff.mp (isSafeChain_iff.mp hC_safe).1).1
  have hlast : C.getLast hC_ne = (F[i]'hi).1 := by
    rw [List.getLast_eq_getElem]
    simp only [C, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
    have hrev : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).rev = 0 := Fin.rev_last m
    simp [hrev, hidx0]
  let ϕ' := chainShift ϕ C
  have hϕ' : IsProperLocalKColoring G k ϕ' :=
    isProperLocalKColoring_chainShift_of_isSafeChain hϕ hC_safe
  have hpot_le : potential G k ϕ' ≤ potential G k ϕ :=
    potential_chainShift_le_of_isSafeChain hϕ hC_safe
  have hnone' : ϕ' (F[i]'hi).1 = none := hlast ▸ chainShift_getLast ϕ hC_ne
  exact ⟨(F[i]'hi).1, ϕ', (isMultiFan_iff.mp hF).2.2.2.1 i hi,
    isMinPotentialUncoloredPair_iff.mpr ⟨hϕ', fun ψ hψ ↦ hpot_le.trans (hmin ψ hψ), hnone'⟩⟩

/-- In a simple finite-edge graph of maximum degree at most `k`, for every minimum-potential
uncoloured pair `(ϕ, e)` and every endpoint `x` of `e`, there exist two distinct incident edges
`f₁ ≠ f₂` linking `x` to distinct vertices `y₁ ≠ y₂` of degree `k` together with minimum-potential
uncoloured pairs `(ϕ₁, f₁)` and `(ϕ₂, f₂)`. -/
theorem exists_two_degree_eq_of_isMinPotentialUncoloredPair [G.Simple] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} {e : E(G)} {x : α} (hΔ : G.maxIncidenceCount ≤ k)
    (hC : IsMinPotentialUncoloredPair G k ϕ e) (hx : G.Inc e.1 x) :
    ∃ (f₁ f₂ : E(G)) (y₁ y₂ : α) (ϕ₁ ϕ₂ : E(G) → Option ℕ+),
      f₁ ≠ f₂ ∧ y₁ ≠ y₂ ∧ G.IsLink f₁.1 x y₁ ∧ G.IsLink f₂.1 x y₂ ∧
      G.degree y₁ = k ∧ G.degree y₂ = k ∧
      IsMinPotentialUncoloredPair G k ϕ₁ f₁ ∧ IsMinPotentialUncoloredPair G k ϕ₂ f₂ := by
  classical
  obtain ⟨hϕ, _, he⟩ := isMinPotentialUncoloredPair_iff.mp hC
  have hno_imp := no_improving_vizing_of_isMinPotentialUncoloredPair hC
  have hk2 : 2 ≤ k := two_le_of_no_improving_vizing_chain hΔ hϕ hno_imp he hx
  obtain ⟨F, hF⟩ := exists_isMaximalMultiFan k ϕ hx
  have hF_fan : IsMultiFan G k ϕ e x F := (isMaximalMultiFan_iff.mp hF).1
  have hF_def := isMultiFan_iff.mp hF_fan
  have h0 : 0 < F.length := List.length_pos_of_ne_nil hF_def.1
  let y₀ : α := (F[0]'h0).2
  have hy₀_link : G.IsLink e.1 x y₀ := hF_fan.isLink_head
  have hy₀_mem : y₀ ∈ multiFanVertexFinset F :=
    mem_multiFanVertexFinset_iff.mpr ⟨F[0]'h0, List.getElem_mem h0, rfl⟩
  have hy₀_cd : coloredDegree G ϕ y₀ + 1 ≤ G.degree y₀ :=
    coloredDegree_add_one_le_degree_of_none hy₀_link.inc_right he
  have hsum := local_fan_inequality_of_simple hΔ hϕ hno_imp he hF
  let K : Finset α := (multiFanVertexFinset F).filter fun z ↦ G.degree z = k
  have hsum_le : ∑ z ∈ multiFanVertexFinset F,
      ((coloredDegree G ϕ z : ℤ) - (min (k - 1) (G.degree z) : ℤ)) ≤ (K.card : ℤ) - 1 := by
    have hpt : ∀ z ∈ multiFanVertexFinset F,
        ((coloredDegree G ϕ z : ℤ) - (min (k - 1) (G.degree z) : ℤ)) ≤
          (if G.degree z = k then (1 : ℤ) else 0) + (if z = y₀ then (-1 : ℤ) else 0) := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_multiFanVertexFinset_iff.mp hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hz_deg : G.degree (F[i]'hi).2 ≤ k :=
        maxIncidenceCount_le_iff_degree_le.mp hΔ _ (hF_def.2.2.2.1 i hi).right_mem
      have hz_cd : coloredDegree G ϕ (F[i]'hi).2 ≤ G.degree (F[i]'hi).2 :=
        coloredDegree_le_degree ϕ (F[i]'hi).2
      by_cases hzy : (F[i]'hi).2 = y₀
      · rw [hzy] at hz_deg ⊢; split_ifs <;> omega
      · simp only [hzy, ↓reduceIte]; split_ifs <;> omega
    have h1 : ∑ z ∈ multiFanVertexFinset F, (if G.degree z = k then (1 : ℤ) else 0) =
        (K.card : ℤ) := by simp [K, Finset.sum_boole]
    have h2 : ∑ z ∈ multiFanVertexFinset F, (if z = y₀ then (-1 : ℤ) else 0) = -1 := by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hy₀_mem h]
    calc
      ∑ z ∈ multiFanVertexFinset F,
          ((coloredDegree G ϕ z : ℤ) - (min (k - 1) (G.degree z) : ℤ)) ≤
          ∑ z ∈ multiFanVertexFinset F,
            ((if G.degree z = k then (1 : ℤ) else 0) + (if z = y₀ then (-1 : ℤ) else 0)) :=
        Finset.sum_le_sum hpt
      _ = (K.card : ℤ) - 1 := by rw [Finset.sum_add_distrib, h1, h2]; omega
  have hK_gt_one : 1 < K.card := by omega
  obtain ⟨y₁, hy₁_K, y₂, hy₂_K, hy₁₂⟩ := Finset.one_lt_card.mp hK_gt_one
  obtain ⟨hy₁_F, hdeg₁⟩ := Finset.mem_filter.mp hy₁_K
  obtain ⟨hy₂_F, hdeg₂⟩ := Finset.mem_filter.mp hy₂_K
  obtain ⟨f₁, ϕ₁, hlink₁, hC₁⟩ :=
    exists_link_and_minPotential_of_mem_multiFanVertexFinset hC hF_fan hy₁_F
  obtain ⟨f₂, ϕ₂, hlink₂, hC₂⟩ :=
    exists_link_and_minPotential_of_mem_multiFanVertexFinset hC hF_fan hy₂_F
  have hf₁₂ : f₁ ≠ f₂ := fun heq ↦ hy₁₂ (hlink₁.right_unique (heq ▸ hlink₂))
  exact ⟨f₁, f₂, y₁, y₂, ϕ₁, ϕ₂, hf₁₂, hy₁₂, hlink₁, hlink₂, hdeg₁, hdeg₂, hC₁, hC₂⟩

/-- Applying `exists_two_degree_eq_of_isMinPotentialUncoloredPair` twice yields a minimum-potential
uncoloured pair `(ϕ₁, e₁)` whose uncoloured edge links two vertices both of degree `k`. -/
theorem exists_isLink_degree_eq_of_isMinPotentialUncoloredPair [G.Simple] [Finite E(G)] {k : ℕ}
    {ϕ₀ : E(G) → Option ℕ+} {e₀ : E(G)} (hΔ : G.maxIncidenceCount ≤ k)
    (hC₀ : IsMinPotentialUncoloredPair G k ϕ₀ e₀) :
    ∃ (ϕ₁ : E(G) → Option ℕ+) (e₁ : E(G)) (x₁ x₂ : α),
      G.IsLink e₁.1 x₁ x₂ ∧ G.degree x₁ = k ∧ G.degree x₂ = k ∧
      IsMinPotentialUncoloredPair G k ϕ₁ e₁ := by
  obtain ⟨u₀, _, huv₀⟩ := G.exists_isLink_of_mem_edgeSet e₀.2
  obtain ⟨g₁, _, x₁, _, ψ₁, _, _, _, hg₁_link, _, hx₁_deg, _, hC_ψ₁, _⟩ :=
    exists_two_degree_eq_of_isMinPotentialUncoloredPair hΔ hC₀ huv₀.inc_left
  obtain ⟨e₁, _, x₂, _, ϕ₁, _, _, _, he₁_link, _, hx₂_deg, _, hC₁, _⟩ :=
    exists_two_degree_eq_of_isMinPotentialUncoloredPair hΔ hC_ψ₁ hg₁_link.inc_right
  exact ⟨ϕ₁, e₁, x₁, x₂, he₁_link, hx₁_deg, hx₂_deg, hC₁⟩

end MinPotentialPairs

private lemma exists_edgeColoring_le_zero_of_maxIncidenceCount_le_zero {α β : Type*}
    (G : Graph α β) [G.Loopless] [Finite E(G)] (hΔ : G.maxIncidenceCount ≤ 0) :
    ∃ ϕ : G.EdgeColoring ℕ+, IsLocalEdgeColoring G ϕ ∧ ∀ e : E(G), (ϕ e : ℕ) ≤ 0 := by
  have hemp : IsEmpty E(G) := ⟨fun e ↦ by
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have h0 : G.degree x ≤ 0 := maxIncidenceCount_le_iff_degree_le.mp hΔ x hxy.left_mem
    have h1 : coloredDegree G (fun _ ↦ none) x + 1 ≤ G.degree x :=
      coloredDegree_add_one_le_degree_of_none hxy.inc_left rfl
    omega⟩
  exact ⟨Graph.EdgeColoring.mk isEmptyElim (fun e ↦ isEmptyElim e),
    isLocalEdgeColoring_iff.mpr (fun e ↦ isEmptyElim e), fun e ↦ isEmptyElim e⟩

private lemma exists_edgeColoring_le_one_of_maxIncidenceCount_le_one {α β : Type*}
    (G : Graph α β) [G.Loopless] [Finite E(G)] (hΔ : G.maxIncidenceCount ≤ 1) :
    ∃ ϕ : G.EdgeColoring ℕ+, IsLocalEdgeColoring G ϕ ∧ ∀ e : E(G), (ϕ e : ℕ) ≤ 1 := by
  let ϕ : G.EdgeColoring ℕ+ := Graph.EdgeColoring.mk (fun _ ↦ 1) <| by
    intro e₁ e₂ x hne h₁ h₂ _
    have hne_val : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
    have hsub : ({e₁.1, e₂.1} : Set β) ⊆ G.incidenceSet x := by
      intro b hb
      rcases Set.mem_insert_iff.mp hb with rfl | hb₂
      · exact (G.mem_incidenceSet x e₁.1).mpr h₁
      · rw [Set.mem_singleton_iff.mp hb₂]
        exact (G.mem_incidenceSet x e₂.1).mpr h₂
    have hfin_inc : (G.incidenceSet x).Finite :=
      (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet x)
    have h2 : 2 ≤ G.incidenceCount x := by
      rw [G.incidenceCount_def, ← Set.ncard_pair hne_val]
      exact Set.ncard_le_ncard hsub hfin_inc
    have hle1 : G.incidenceCount x ≤ 1 := by
      rw [← G.degree_eq_incidenceCount]
      exact maxIncidenceCount_le_iff_degree_le.mp hΔ x h₁.vertex_mem
    omega
  have hval : ∀ e : E(G), (ϕ e : ℕ) = 1 := fun e ↦
    congrArg PNat.val (congrFun (Graph.EdgeColoring.coe_mk _ _) e)
  refine ⟨ϕ, isLocalEdgeColoring_iff.mpr fun e x _ hxy ↦ ?_, fun e ↦ (hval e).le⟩
  have h2 := two_le_degree_add_maxMultiplicityAt_of_inc hxy.inc_left
  rw [hval e]
  exact le_trans (by omega) (le_max_left _ _)

/-- **Acyclic maximum-degree local colouring theorem on `Graph α β`**: if `G` is a finite-vertex
simple graph of maximum degree at most `k` and the vertices of degree `k` induce an acyclic
subgraph of `G.toSimpleGraph`, then `G` admits a proper local edge colouring taking values in
`{1, ..., k}`. -/
theorem exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq {α β : Type*}
    (G : Graph α β) [G.Simple] [Finite V(G)] {k : ℕ}
    (hΔ : G.maxIncidenceCount ≤ k)
    (hacyc : (G.toSimpleGraph.induce {v : V(G) | G.degree v.1 = k}).IsAcyclic) :
    ∃ ϕ : G.EdgeColoring ℕ+, IsLocalEdgeColoring G ϕ ∧ ∀ e : E(G), (ϕ e : ℕ) ≤ k := by
  classical
  have _ : Finite E(G) := finite_edgeSet_of_simple G
  rcases k with _ | _ | k₀
  · exact exists_edgeColoring_le_zero_of_maxIncidenceCount_le_zero G hΔ
  · exact exists_edgeColoring_le_one_of_maxIncidenceCount_le_one G hΔ
  · let k := k₀ + 2
    by_contra hno
    obtain ⟨ϕ₀, e₀, hC₀⟩ := exists_isMinPotentialUncoloredPair_of_not_exists G k hno
    obtain ⟨ϕ₁, e₁, x₁, x₂, he₁_link, hx₁_deg, hx₂_deg, hC₁⟩ :=
      exists_isLink_degree_eq_of_isMinPotentialUncoloredPair hΔ hC₀
    let K_set : Set V(G) := {v : V(G) | G.degree v.1 = k}
    let H_k : SimpleGraph K_set := G.toSimpleGraph.induce K_set
    have mkAdj : ∀ {u w : K_set} {f : E(G)}, G.IsLink f.1 u.1.1 w.1.1 → H_k.Adj u w :=
      fun {u w f} hlink ↦ ⟨fun h ↦ hlink.ne (congrArg Subtype.val h), hlink.adj⟩
    let u₁ : K_set := ⟨⟨x₁, he₁_link.left_mem⟩, hx₁_deg⟩
    let u₂ : K_set := ⟨⟨x₂, he₁_link.right_mem⟩, hx₂_deg⟩
    have hadj₁₂ : H_k.Adj u₁ u₂ := mkAdj he₁_link
    have hchain : ∀ n : ℕ, ∃ (v w u : K_set) (hvw : H_k.Adj v w) (q : H_k.Walk w u)
        (ϕ : E(G) → Option ℕ+) (e : E(G)),
        (SimpleGraph.Walk.cons hvw q).IsPath ∧
        (SimpleGraph.Walk.cons hvw q).length = n + 1 ∧
        G.IsLink e.1 v.1.1 w.1.1 ∧ IsMinPotentialUncoloredPair G k ϕ e := by
      intro n
      induction n with
      | zero =>
        refine ⟨u₁, u₂, u₂, hadj₁₂, .nil, ϕ₁, e₁, ?_, rfl, he₁_link, hC₁⟩
        exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj₁₂.ne])
      | succ n ih =>
        obtain ⟨v, w, u, hvw, q, ϕ, e, hp, hlen, hlink, hC⟩ := ih
        obtain ⟨f₁, f₂, y₁, y₂, ψ₁, ψ₂, _, hy₁₂, hf₁, hf₂, hd₁, hd₂, hC_ψ₁, hC_ψ₂⟩ :=
          exists_two_degree_eq_of_isMinPotentialUncoloredPair hΔ hC hlink.inc_left
        let z₁ : K_set := ⟨⟨y₁, hf₁.right_mem⟩, hd₁⟩
        let z₂ : K_set := ⟨⟨y₂, hf₂.right_mem⟩, hd₂⟩
        have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hy₁₂ (congrArg (Subtype.val ∘ Subtype.val) h)
        have hex_next : ∃ (z : K_set) (f : E(G)) (ψ : E(G) → Option ℕ+),
            z ≠ w ∧ G.IsLink f.1 v.1.1 z.1.1 ∧ IsMinPotentialUncoloredPair G k ψ f := by
          by_cases hzw : z₁ = w
          · exact ⟨z₂, f₂, ψ₂, fun h ↦ hz₁₂ (hzw.trans h.symm), hf₂, hC_ψ₂⟩
          · exact ⟨z₁, f₁, ψ₁, hzw, hf₁, hC_ψ₁⟩
        obtain ⟨z, f, ψ, hzw, hvf, hC_ψ⟩ := hex_next
        have hzv_link : G.IsLink f.1 z.1.1 v.1.1 := hvf.symm
        have hzv : H_k.Adj z v := mkAdj hzv_link
        have hz_not_mem : z ∉ (SimpleGraph.Walk.cons hvw q).support := fun hsupp ↦ by
          have heq := hacyc.eq_snd_of_adj_start hp hzv.symm hsupp
          rw [SimpleGraph.Walk.snd_cons] at heq
          exact hzw heq
        exact ⟨z, v, u, hzv, .cons hvw q, ψ, f, hp.cons hz_not_mem,
          congrArg Nat.succ hlen, hzv_link, hC_ψ⟩
    obtain ⟨v, w, u, hvw, q, _, _, hp, hlen, _, _⟩ := hchain (Nat.card V(G))
    let L : List V(G) := (SimpleGraph.Walk.cons hvw q).support.map Subtype.val
    have hL_nd : L.Nodup := hp.support_nodup.map Subtype.val_injective
    have hL_len : L.length = Nat.card V(G) + 2 := by
      rw [List.length_map, SimpleGraph.Walk.length_support, hlen]
    have _ := Fintype.ofFinite V(G)
    have hcard_le : L.toFinset.card ≤ Nat.card V(G) := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hL_nd, hL_len] at hcard_le
    omega

/-- **Acyclic maximum-degree local colouring theorem on `SimpleGraph α`** (without decidability
assumptions, stated via `Graph.ofSimpleGraph H` degrees and maximum incidence count). -/
theorem simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_ofSimpleGraph_degree_eq
    {α : Type*} [Finite α] (H : SimpleGraph α) {k : ℕ}
    (hΔ : (Graph.ofSimpleGraph H).maxIncidenceCount ≤ k)
    (hacyc : (H.induce {v : α | (Graph.ofSimpleGraph H).degree v = k}).IsAcyclic) :
    ∃ ϕ : (Graph.ofSimpleGraph H).EdgeColoring ℕ+,
      IsLocalEdgeColoring (Graph.ofSimpleGraph H) ϕ ∧
        ∀ e : E(Graph.ofSimpleGraph H), (ϕ e : ℕ) ≤ k := by
  let G := Graph.ofSimpleGraph H
  have _ : Finite V(G) := by rw [Graph.vertexSet_ofSimpleGraph]; exact Set.toFinite _
  let f : G.toSimpleGraph.induce {v : V(G) | G.degree v.1 = k} →g
      H.induce {v : α | G.degree v = k} :=
    { toFun := fun v ↦ ⟨v.1.1, v.2⟩
      map_rel' := fun {_ _} hadj ↦ (Graph.ofSimpleGraph_adj_iff (G := H) _ _).mp hadj.2 }
  have hinj : Function.Injective f := fun u v h ↦
    Subtype.ext (Subtype.ext (show u.1.1 = v.1.1 from congrArg (fun z ↦ z.1) h))
  exact exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq G hΔ (hacyc.comap f hinj)

/-- **Acyclic maximum-degree local colouring theorem on `SimpleGraph α`**: if `H` has maximum
degree at most `k` and `{v | H.degree v = k}` induces an acyclic subgraph, then
`Graph.ofSimpleGraph H` admits a proper local edge colouring taking values in `{1, ..., k}`. -/
theorem simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq {α : Type*}
    [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] {k : ℕ} (hΔ : H.maxDegree ≤ k)
    (hacyc : (H.induce {v : α | H.degree v = k}).IsAcyclic) :
    ∃ ϕ : (Graph.ofSimpleGraph H).EdgeColoring ℕ+,
      IsLocalEdgeColoring (Graph.ofSimpleGraph H) ϕ ∧
        ∀ e : E(Graph.ofSimpleGraph H), (ϕ e : ℕ) ≤ k := by
  have _ : Finite V(Graph.ofSimpleGraph H) := by
    rw [Graph.vertexSet_ofSimpleGraph]; exact Set.toFinite _
  have hΔ' : (Graph.ofSimpleGraph H).maxIncidenceCount ≤ k := by
    rw [(Graph.ofSimpleGraph H).maxIncidenceCount_le_iff]
    intro x _
    rw [← (Graph.ofSimpleGraph H).degree_eq_incidenceCount, Graph.degree_ofSimpleGraph]
    exact (H.degree_le_maxDegree x).trans hΔ
  have hset : {v : α | (Graph.ofSimpleGraph H).degree v = k} = {v : α | H.degree v = k} := by
    ext v; change (Graph.ofSimpleGraph H).degree v = k ↔ H.degree v = k
    rw [Graph.degree_ofSimpleGraph]
  exact simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_ofSimpleGraph_degree_eq
    H hΔ' (hset ▸ hacyc)

/-- Specialization of `simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq` at
`k = H.maxDegree`. -/
theorem simpleGraph_exists_isLocalEdgeColoring_le_maxDegree_of_isAcyclic {α : Type*}
    [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (hacyc : (H.induce {v : α | H.degree v = H.maxDegree}).IsAcyclic) :
    ∃ ϕ : (Graph.ofSimpleGraph H).EdgeColoring ℕ+,
      IsLocalEdgeColoring (Graph.ofSimpleGraph H) ϕ ∧
        ∀ e : E(Graph.ofSimpleGraph H), (ϕ e : ℕ) ≤ H.maxDegree :=
  simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq H le_rfl hacyc

/-- Direct `SimpleGraph.EdgeLabeling` form of the acyclic maximum-degree local colouring theorem:
if `H` has maximum degree at most `k` and `{v | H.degree v = k}` induces an acyclic subgraph, then
`H` admits a proper edge colouring into `{1, ..., k}` satisfying
`(c e : ℕ) ≤ max (H.degree x) (H.degree y) + 1`. -/
theorem simpleGraph_exists_edgeLabeling_le_of_isAcyclic_degree_eq {α : Type*} [Fintype α]
    (H : SimpleGraph α) [DecidableRel H.Adj] {k : ℕ} (hΔ : H.maxDegree ≤ k)
    (hacyc : (H.induce {v : α | H.degree v = k}).IsAcyclic) :
    ∃ c : H.EdgeLabeling ℕ+, H.IsProperEdgeColoring c ∧
      (∀ (e : H.edgeSet) {x y : α},
        e.1 = s(x, y) → (c e : ℕ) ≤ max (H.degree x) (H.degree y) + 1) ∧
      ∀ e : H.edgeSet, (c e : ℕ) ≤ k := by
  obtain ⟨ϕ, hloc, hle⟩ :=
    simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq H hΔ hacyc
  have hloc' := isLocalEdgeColoring_iff_of_simple.mp hloc
  refine ⟨(show H.EdgeLabeling ℕ+ from
      fun e ↦ ϕ ⟨e.1, (Graph.edgeSet_ofSimpleGraph H).symm ▸ e.2⟩),
    isProperEdgeColoring_of_ofSimpleGraph H ϕ, fun ⟨b, hb⟩ {x y} he ↦ ?_,
    fun ⟨b, hb⟩ ↦ hle ⟨b, (Graph.edgeSet_ofSimpleGraph H).symm ▸ hb⟩⟩
  have hlink : (Graph.ofSimpleGraph H).IsLink b x y := by
    rw [Graph.ofSimpleGraph_isLink]; exact ⟨he, hb⟩
  simpa [Graph.degree_ofSimpleGraph] using
    hloc' (e := ⟨b, (Graph.edgeSet_ofSimpleGraph H).symm ▸ hb⟩) hlink

/-- Specialization of `simpleGraph_exists_edgeLabeling_le_of_isAcyclic_degree_eq` at
`k = H.maxDegree`. -/
theorem simpleGraph_exists_edgeLabeling_le_maxDegree_of_isAcyclic {α : Type*} [Fintype α]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (hacyc : (H.induce {v : α | H.degree v = H.maxDegree}).IsAcyclic) :
    ∃ c : H.EdgeLabeling ℕ+, H.IsProperEdgeColoring c ∧
      (∀ (e : H.edgeSet) {x y : α},
        e.1 = s(x, y) → (c e : ℕ) ≤ max (H.degree x) (H.degree y) + 1) ∧
      ∀ e : H.edgeSet, (c e : ℕ) ≤ H.maxDegree :=
  simpleGraph_exists_edgeLabeling_le_of_isAcyclic_degree_eq H le_rfl hacyc

end AcyclicMaxDegree

end Papers.arxiv_2306_04173
