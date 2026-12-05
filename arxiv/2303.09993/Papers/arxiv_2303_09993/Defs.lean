module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Julien Portier, "Bounds for the
   competition-independence game on trees", arXiv:2303.09993, https://arxiv.org/abs/2303.09993,
   DOI: https://doi.org/10.1016/j.disc.2023.113827. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.CompetitionIndependence
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Competition-Independence Game Quantities and Greedy Sweller Strategy (`arXiv:2303.09993`, §3.1)

Formalizes the move-level and round-level graph quantities and Sweller's greedy strategy from
Section 3.1 of Jan Petr and Julien Portier, *Bounds for the Competition-Independence game on trees*
(`arXiv:2303.09993`, *Discrete Mathematics* 2024), under standard Lean axioms.

## Main declarations (in `namespace Papers.«arxiv-2303.09993»`)

- **Move quantities (§3.1)**: `isolatedCount` ($K(G)$), `removedVertices` ($v(u) = |N[u]|$),
  `removedEdges` ($e(u) = |E(G)| - |E(G - N[u])|$), `isolatedIncrement`
  ($k(u) = K(G - N[u]) - K(G) \in \mathbb{Z}$), `swellerAlpha` ($\alpha = 3/8$),
  `swellerBeta` ($\beta = 13/8$), and `moveScore`
  ($m(u) = (1 - \beta) k(u) + v(u) - \alpha e(u)$).
- **Greedy Sweller strategy (Strategy 3.2)**: `IsGreedySwellerMove`, `exists_isGreedySwellerMove`,
  `greedySwellerMove`, `isGreedySwellerMove_greedySwellerMove`.
- **Two-ply round increments (§3.1)**: `roundRemovedVertices` ($v_i$), `roundRemovedEdges` ($e_i$),
  `roundIsolatedIncrement` ($k_i$), `roundMoveScore` ($m_i$), and exact additivity
  `roundMoveScore_eq_add` ($m_i = m_i^S(w_i^S) + m_i^D(w_i^D)$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.09993`), Section 3.1
(lines 150–183), including Strategy 3.2 (lines 160–162).
-/

public section

namespace Papers.arxiv_2303_09993

open SimpleGraph

section MoveQuantities
variable {V W : Type*}

/-- Number of isolated vertices $K(G) = |\{x \in V(G) \mid \deg_G(x) = 0\}|$ in a simple graph
`G`. -/
noncomputable def isolatedCount (G : SimpleGraph V) : ℕ :=
  {x : V | G.IsIsolated x}.ncard

lemma isolatedCount_def (G : SimpleGraph V) :
    isolatedCount G = {x : V | G.IsIsolated x}.ncard := by
  exact Eq.symm rfl

@[simp] lemma isolatedCount_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    isolatedCount G = 0 := by
  rw [isolatedCount_def, Set.eq_empty_of_isEmpty {x : V | G.IsIsolated x}, Set.ncard_empty]

/-- Graph isomorphisms preserve `isolatedCount`. -/
theorem isolatedCount_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    isolatedCount G = isolatedCount H := by
  rw [isolatedCount_def, isolatedCount_def]
  have himg : e '' {x : V | G.IsIsolated x} = {y : W | H.IsIsolated y} := by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩ z hadj
      exact hx (e.symm z) (e.map_adj_iff.mp (by simpa using hadj))
    · intro hy
      refine ⟨e.symm y, fun z hadj ↦ ?_, by simp⟩
      have hadj' : H.Adj y (e z) := by simpa using e.map_adj_iff.mpr hadj
      exact hy (e z) hadj'
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Number of vertices $v(u) = |N_G[u]|$ removed when vertex `u` is played in `G`. -/
noncomputable def removedVertices (G : SimpleGraph V) (u : V) : ℕ :=
  (G.closedNeighborSet u).ncard

lemma removedVertices_def (G : SimpleGraph V) (u : V) :
    removedVertices G u = (G.closedNeighborSet u).ncard := by
  exact Eq.symm rfl

lemma one_le_removedVertices [Finite V] (G : SimpleGraph V) (u : V) :
    1 ≤ removedVertices G u := by
  rw [removedVertices_def]
  exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨u, G.self_mem_closedNeighborSet u⟩

lemma removedVertices_eq_one_add_ncard_neighborSet [Finite V] (G : SimpleGraph V) (u : V) :
    removedVertices G u = 1 + (G.neighborSet u).ncard := by
  rw [removedVertices_def, G.closedNeighborSet_def,
    Set.ncard_insert_of_notMem G.notMem_neighborSet_self (Set.toFinite _), Nat.add_comm]

lemma removedVertices_add_nat_card_deleteClosedNeighborhood [Finite V] (G : SimpleGraph V)
    (u : V) :
    removedVertices G u + Nat.card {v : V // v ∉ G.closedNeighborSet u} = Nat.card V := by
  have hcoe : Nat.card {v : V // v ∉ G.closedNeighborSet u} = ((G.closedNeighborSet u)ᶜ).ncard :=
    Nat.card_coe_set_eq ((G.closedNeighborSet u)ᶜ)
  rw [removedVertices_def, hcoe, Nat.add_comm]
  exact Set.ncard_compl_add_ncard (G.closedNeighborSet u) (Set.toFinite _)

lemma removedVertices_eq_one_iff_isIsolated [Finite V] (G : SimpleGraph V) (u : V) :
    removedVertices G u = 1 ↔ G.IsIsolated u := by
  rw [removedVertices_eq_one_add_ncard_neighborSet]
  have hiff : (G.neighborSet u).ncard = 0 ↔ G.neighborSet u = ∅ :=
    Set.ncard_eq_zero (hs := Set.toFinite _)
  have hiso : G.neighborSet u = ∅ ↔ G.IsIsolated u := by
    rw [Set.eq_empty_iff_forall_notMem]
    rfl
  refine ⟨fun h ↦ hiso.mp (hiff.mp (by omega)), fun h ↦ ?_⟩
  rw [hiff.mpr (hiso.mpr h)]

lemma two_le_removedVertices_iff_not_isIsolated [Finite V] (G : SimpleGraph V) (u : V) :
    2 ≤ removedVertices G u ↔ ¬ G.IsIsolated u := by
  have h1 := one_le_removedVertices G u
  rw [← removedVertices_eq_one_iff_isIsolated]
  omega

/-- Graph isomorphisms preserve `removedVertices`. -/
theorem removedVertices_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    removedVertices G u = removedVertices H (e u) := by
  rw [removedVertices_def, removedVertices_def, ← e.image_closedNeighborSet u,
    Set.ncard_image_of_injective _ e.injective]

/-- Number of edges $e(u) = |E(G)| - |E(G - N_G[u])|$ removed when vertex `u` is played in `G`. -/
noncomputable def removedEdges (G : SimpleGraph V) (u : V) : ℕ :=
  G.edgeSet.ncard - (G.deleteClosedNeighborhood u).edgeSet.ncard

lemma removedEdges_def (G : SimpleGraph V) (u : V) :
    removedEdges G u = G.edgeSet.ncard - (G.deleteClosedNeighborhood u).edgeSet.ncard := by
  exact Eq.symm rfl

private lemma edgeMap_deleteClosedNeighborhood_inj (G : SimpleGraph V) (u : V) :
    Function.Injective (Sym2.map (Subtype.val : {v : V // v ∉ G.closedNeighborSet u} → V)) :=
  Sym2.map.injective Subtype.val_injective

private lemma image_edgeSet_deleteClosedNeighborhood (G : SimpleGraph V) (u : V) :
    Sym2.map (Subtype.val : {v : V // v ∉ G.closedNeighborSet u} → V) ''
        (G.deleteClosedNeighborhood u).edgeSet =
      {e ∈ G.edgeSet | ∀ v ∈ G.closedNeighborSet u, v ∉ e} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Set.mem_image, mem_edgeSet, Set.mem_sep_iff, Sym2.mem_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, deleteClosedNeighborhood_adj] at he₀
        change s(x.1, y.1) = s(a, b) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he₀, fun v hv hmem ↦ hmem.elim (fun h ↦ x.2 (h ▸ hv)) (fun h ↦ y.2 (h ▸ hv))⟩
        · exact ⟨he₀.symm, fun v hv hmem ↦ hmem.elim (fun h ↦ y.2 (h ▸ hv)) (fun h ↦ x.2 (h ▸ hv))⟩
    · rintro ⟨hadj, hno⟩
      have ha : a ∉ G.closedNeighborSet u := fun ha ↦ hno a ha (Or.inl rfl)
      have hb : b ∉ G.closedNeighborSet u := fun hb ↦ hno b hb (Or.inr rfl)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hadj, rfl⟩

lemma ncard_edgeSet_deleteClosedNeighborhood_le [Finite V] (G : SimpleGraph V) (u : V) :
    (G.deleteClosedNeighborhood u).edgeSet.ncard ≤ G.edgeSet.ncard := by
  rw [← Set.ncard_image_of_injective _ (edgeMap_deleteClosedNeighborhood_inj G u),
    image_edgeSet_deleteClosedNeighborhood]
  exact Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)

lemma removedEdges_add_ncard_edgeSet_deleteClosedNeighborhood [Finite V] (G : SimpleGraph V)
    (u : V) :
    removedEdges G u + (G.deleteClosedNeighborhood u).edgeSet.ncard = G.edgeSet.ncard := by
  rw [removedEdges_def]
  exact Nat.sub_add_cancel (ncard_edgeSet_deleteClosedNeighborhood_le G u)

/-- Exact set-cardinality characterization of `removedEdges`: the number of edges of `G` with at
least one endpoint in `G.closedNeighborSet u`. -/
theorem removedEdges_eq_ncard_incidentEdges [Finite V] (G : SimpleGraph V) (u : V) :
    removedEdges G u = {e ∈ G.edgeSet | ∃ v ∈ G.closedNeighborSet u, v ∈ e}.ncard := by
  have hpart : {e ∈ G.edgeSet | ∃ v ∈ G.closedNeighborSet u, v ∈ e} ∪
      {e ∈ G.edgeSet | ∀ v ∈ G.closedNeighborSet u, v ∉ e} = G.edgeSet := by
    ext e; simp only [Set.mem_union, Set.mem_sep_iff]
    by_cases h : ∃ v ∈ G.closedNeighborSet u, v ∈ e
    · exact ⟨fun _ ↦ by tauto, fun he ↦ Or.inl ⟨he, h⟩⟩
    · push Not at h
      exact ⟨fun _ ↦ by tauto, fun he ↦ Or.inr ⟨he, h⟩⟩
  have hdisj : Disjoint {e ∈ G.edgeSet | ∃ v ∈ G.closedNeighborSet u, v ∈ e}
      {e ∈ G.edgeSet | ∀ v ∈ G.closedNeighborSet u, v ∉ e} := by
    rw [Set.disjoint_left]
    rintro e ⟨_, v, hv, hve⟩ ⟨_, hall⟩
    exact hall v hv hve
  have hunion := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [hpart, ← image_edgeSet_deleteClosedNeighborhood,
    Set.ncard_image_of_injective _ (edgeMap_deleteClosedNeighborhood_inj G u)] at hunion
  have hadd := removedEdges_add_ncard_edgeSet_deleteClosedNeighborhood G u
  omega

lemma ncard_neighborSet_le_removedEdges [Finite V] (G : SimpleGraph V) (u : V) :
    (G.neighborSet u).ncard ≤ removedEdges G u := by
  rw [removedEdges_eq_ncard_incidentEdges]
  let f : G.neighborSet u → Sym2 V := fun y ↦ s(u, y.1)
  have hinj : Function.Injective f := fun y₁ y₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, _⟩
    · exact Subtype.ext h
    · exfalso
      have hyu : y₂.1 ∈ G.neighborSet u := y₂.2
      rw [← h₁] at hyu
      exact G.notMem_neighborSet_self hyu
  have hsub : Set.range f ⊆ {e ∈ G.edgeSet | ∃ v ∈ G.closedNeighborSet u, v ∈ e} := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y.2, u, G.self_mem_closedNeighborSet u, Sym2.mem_mk_left u y.1⟩
  have hcard : (Set.range f).ncard = (G.neighborSet u).ncard := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

lemma removedEdges_eq_zero_of_isIsolated [Finite V] {G : SimpleGraph V} {u : V}
    (hu : G.IsIsolated u) : removedEdges G u = 0 := by
  rw [removedEdges_eq_ncard_incidentEdges]
  have hempty : {e ∈ G.edgeSet | ∃ v ∈ G.closedNeighborSet u, v ∈ e} = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_sep_iff, mem_edgeSet, mem_closedNeighborSet, Sym2.mem_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      rintro hadj v (rfl | huv) (rfl | rfl)
      · exact hu b hadj
      · exact hu a hadj.symm
      · exact hu v huv
      · exact hu v huv
  rw [hempty, Set.ncard_empty]

private lemma ncard_edgeSet_congr {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map φ '' G.edgeSet = H.edgeSet := by
    ext d
    induction d using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_image, mem_edgeSet]
      refine ⟨?_, fun h ↦ ⟨s(φ.symm a, φ.symm b), ?_, by simp⟩⟩
      · rintro ⟨c, hc, heq⟩
        induction c using Sym2.ind with
        | _ x y =>
          change s(φ x, φ y) = s(a, b) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact φ.map_adj_iff.mpr hc
          · exact (φ.map_adj_iff.mpr hc).symm
      · exact φ.map_adj_iff.mp (by simpa using h)
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

/-- Graph isomorphisms preserve `removedEdges`. -/
theorem removedEdges_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    removedEdges G u = removedEdges H (e u) := by
  rw [removedEdges_def, removedEdges_def, ncard_edgeSet_congr e,
    ncard_edgeSet_congr (e.deleteClosedNeighborhood u)]

/-- Signed increment $k(u) = K(G - N_G[u]) - K(G) \in \mathbb{Z}$ in the number of isolated
vertices when `u` is played in `G`. -/
noncomputable def isolatedIncrement (G : SimpleGraph V) (u : V) : ℤ :=
  (isolatedCount (G.deleteClosedNeighborhood u) : ℤ) - (isolatedCount G : ℤ)

lemma isolatedIncrement_def (G : SimpleGraph V) (u : V) :
    isolatedIncrement G u =
      (isolatedCount (G.deleteClosedNeighborhood u) : ℤ) - (isolatedCount G : ℤ) := by
  exact Eq.symm rfl

/-- Graph isomorphisms preserve `isolatedIncrement`. -/
theorem isolatedIncrement_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    isolatedIncrement G u = isolatedIncrement H (e u) := by
  rw [isolatedIncrement_def, isolatedIncrement_def, isolatedCount_congr e,
    isolatedCount_congr (e.deleteClosedNeighborhood u)]

/-- Playing an isolated vertex decreases the isolated-vertex count by $1$: $k(u) = -1$. -/
theorem isolatedIncrement_of_isIsolated [Finite V] {G : SimpleGraph V} {u : V}
    (hu : G.IsIsolated u) : isolatedIncrement G u = -1 := by
  rw [isolatedIncrement_def, isolatedCount_def, isolatedCount_def]
  have hclosed : G.closedNeighborSet u = {u} := by
    ext x; simp only [mem_closedNeighborSet, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim id fun hadj ↦ absurd hadj (hu x), Or.inl⟩
  have himg : Subtype.val '' {x : {v : V // v ∉ G.closedNeighborSet u} |
      (G.deleteClosedNeighborhood u).IsIsolated x} =
      {x : V | G.IsIsolated x} \ {u} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy⟩, hyiso, rfl⟩
      have hyu : y ≠ u := by simpa [hclosed] using hy
      refine ⟨fun z hadj ↦ ?_, hyu⟩
      have hzu : z ≠ u := by
        rintro rfl
        exact hu y hadj.symm
      have hzmem : z ∉ G.closedNeighborSet u := by simpa [hclosed] using hzu
      exact hyiso ⟨z, hzmem⟩ hadj
    · rintro ⟨hxiso, hxu⟩
      have hxmem : x ∉ G.closedNeighborSet u := by simpa [hclosed] using hxu
      exact ⟨⟨x, hxmem⟩, fun ⟨z, _⟩ hadj ↦ hxiso z hadj, rfl⟩
  have hncard := Set.ncard_image_of_injective
    {x : {v : V // v ∉ G.closedNeighborSet u} | (G.deleteClosedNeighborhood u).IsIsolated x}
    Subtype.val_injective
  rw [himg] at hncard
  have hmem : u ∈ {x : V | G.IsIsolated x} := hu
  have hdiff := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
  omega

/-- Lower-bound principle for `isolatedIncrement`: when `u` is not isolated in `G`, every
previously non-isolated vertex `y ∉ N_G[u]` whose neighbors all lie in `N_G[u]` contributes $+1$
to $k(u)$. -/
theorem ncard_le_isolatedIncrement_of_subset [Finite V] {G : SimpleGraph V} {u : V}
    (hu : ¬ G.IsIsolated u) {S : Set V}
    (hS : ∀ y ∈ S, ¬ G.IsIsolated y ∧ y ∉ G.closedNeighborSet u ∧
      G.neighborSet y ⊆ G.closedNeighborSet u) :
    (S.ncard : ℤ) ≤ isolatedIncrement G u := by
  rw [isolatedIncrement_def, isolatedCount_def, isolatedCount_def]
  have hsub : S ∪ {x : V | G.IsIsolated x} ⊆
      Subtype.val '' {x : {v : V // v ∉ G.closedNeighborSet u} |
        (G.deleteClosedNeighborhood u).IsIsolated x} := by
    rintro y (hyS | hyIso)
    · obtain ⟨_, hynot, hsubN⟩ := hS y hyS
      exact ⟨⟨y, hynot⟩, fun ⟨z, hz⟩ hadj ↦ hz (hsubN hadj), rfl⟩
    · have hynot : y ∉ G.closedNeighborSet u := by
        rw [mem_closedNeighborSet]
        rintro (rfl | hadj)
        · exact hu hyIso
        · exact hyIso u hadj.symm
      exact ⟨⟨y, hynot⟩, fun ⟨z, _⟩ hadj ↦ hyIso z hadj, rfl⟩
  have hdisj : Disjoint S {x : V | G.IsIsolated x} := by
    rw [Set.disjoint_left]
    exact fun y hyS hyIso ↦ (hS y hyS).1 hyIso
  have hunion := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
    (Set.ncard_image_of_injective _ Subtype.val_injective)
  omega

lemma zero_le_isolatedIncrement_of_not_isIsolated [Finite V] {G : SimpleGraph V} {u : V}
    (hu : ¬ G.IsIsolated u) : 0 ≤ isolatedIncrement G u := by
  simpa using ncard_le_isolatedIncrement_of_subset hu (S := ∅) (by simp)

lemma zero_le_isolatedIncrement_of_two_le_removedVertices [Finite V] {G : SimpleGraph V} {u : V}
    (hu : 2 ≤ removedVertices G u) : 0 ≤ isolatedIncrement G u := by
  exact zero_le_isolatedIncrement_of_not_isIsolated
    ((two_le_removedVertices_iff_not_isIsolated G u).mp hu)

/-- Edge-weight parameter $\alpha = 3 / 8$ in Sweller's greedy move score. -/
noncomputable def swellerAlpha : ℝ := 3 / 8

/-- Isolated-vertex parameter $\beta = 13 / 8$ in Sweller's greedy move score. -/
noncomputable def swellerBeta : ℝ := 13 / 8

lemma swellerAlpha_def : swellerAlpha = (3 : ℝ) / 8 := by exact Eq.symm rfl
lemma swellerBeta_def : swellerBeta = (13 : ℝ) / 8 := by exact Eq.symm rfl

lemma one_sub_swellerBeta : 1 - swellerBeta = -(5 : ℝ) / 8 := by
  rw [swellerBeta_def]; norm_num

lemma two_mul_swellerBeta : 2 * swellerBeta = (13 : ℝ) / 4 := by
  rw [swellerBeta_def]; norm_num

/-- Sweller's move evaluation function $m(u) = (1 - \beta) k(u) + v(u) - \alpha e(u)$. -/
noncomputable def moveScore (G : SimpleGraph V) (u : V) : ℝ :=
  (1 - swellerBeta) * (isolatedIncrement G u : ℝ) + (removedVertices G u : ℝ) -
    swellerAlpha * (removedEdges G u : ℝ)

lemma moveScore_def (G : SimpleGraph V) (u : V) :
    moveScore G u = (1 - swellerBeta) * (isolatedIncrement G u : ℝ) + (removedVertices G u : ℝ) -
      swellerAlpha * (removedEdges G u : ℝ) := by
  exact Eq.symm rfl

/-- Graph isomorphisms preserve `moveScore`. -/
theorem moveScore_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    moveScore G u = moveScore H (e u) := by
  rw [moveScore_def, moveScore_def, isolatedIncrement_congr e u, removedVertices_congr e u,
    removedEdges_congr e u]

/-- Playing an isolated vertex `u` yields exact score $m(u) = \beta = 13 / 8$. -/
theorem moveScore_of_isIsolated [Finite V] {G : SimpleGraph V} {u : V} (hu : G.IsIsolated u) :
    moveScore G u = swellerBeta := by
  rw [moveScore_def, isolatedIncrement_of_isIsolated hu,
    (removedVertices_eq_one_iff_isIsolated G u).mpr hu, removedEdges_eq_zero_of_isIsolated hu,
    swellerAlpha_def, swellerBeta_def]
  norm_num

/-- Playing a leaf `u` (`(G.neighborSet u).ncard = 1`) yields $m(u) \le \beta = 13 / 8$. -/
theorem moveScore_le_swellerBeta_of_ncard_neighborSet_eq_one [Finite V] {G : SimpleGraph V}
    {u : V} (hu : (G.neighborSet u).ncard = 1) : moveScore G u ≤ swellerBeta := by
  have hv : removedVertices G u = 2 := by
    rw [removedVertices_eq_one_add_ncard_neighborSet, hu]
  have he : 1 ≤ removedEdges G u := hu ▸ ncard_neighborSet_le_removedEdges G u
  have hk : (0 : ℝ) ≤ (isolatedIncrement G u : ℝ) := by
    exact_mod_cast zero_le_isolatedIncrement_of_two_le_removedVertices (by omega)
  have heR : (1 : ℝ) ≤ (removedEdges G u : ℝ) := by exact_mod_cast he
  rw [moveScore_def, hv, swellerAlpha_def, swellerBeta_def]
  push_cast
  linarith

/-- Vertex `w` is a greedy Sweller move in `G` if `w` minimizes `moveScore G` over `V`. -/
def IsGreedySwellerMove (G : SimpleGraph V) (w : V) : Prop :=
  ∀ u : V, moveScore G w ≤ moveScore G u

lemma isGreedySwellerMove_def (G : SimpleGraph V) (w : V) :
    IsGreedySwellerMove G w = ∀ u : V, moveScore G w ≤ moveScore G u := by
  exact propext Iff.rfl

@[simp, grind =] lemma isGreedySwellerMove_iff (G : SimpleGraph V) (w : V) :
    IsGreedySwellerMove G w ↔ ∀ u : V, moveScore G w ≤ moveScore G u := by rfl

lemma IsGreedySwellerMove.moveScore_le {G : SimpleGraph V} {w : V}
    (hw : IsGreedySwellerMove G w) (u : V) : moveScore G w ≤ moveScore G u := by
  exact (isGreedySwellerMove_iff G w).mp hw u

/-- Every nonempty finite simple graph admits a greedy Sweller move minimizing `moveScore`. -/
theorem exists_isGreedySwellerMove [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ w : V, IsGreedySwellerMove G w := by
  let _ := Fintype.ofFinite V
  obtain ⟨w, _, hw⟩ := Finset.exists_min_image Finset.univ (moveScore G) Finset.univ_nonempty
  exact ⟨w, (isGreedySwellerMove_iff G w).mpr fun u ↦ hw u (Finset.mem_univ u)⟩

/-- Canonical choice of a greedy Sweller move on a nonempty finite graph `G`. -/
noncomputable def greedySwellerMove [Finite V] [Nonempty V] (G : SimpleGraph V) : V :=
  (exists_isGreedySwellerMove G).choose

lemma isGreedySwellerMove_greedySwellerMove [Finite V] [Nonempty V] (G : SimpleGraph V) :
    IsGreedySwellerMove G (greedySwellerMove G) := by
  exact (exists_isGreedySwellerMove G).choose_spec

/-- Graph isomorphisms preserve `IsGreedySwellerMove`. -/
theorem isGreedySwellerMove_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (w : V) :
    IsGreedySwellerMove G w ↔ IsGreedySwellerMove H (e w) := by
  rw [isGreedySwellerMove_iff, isGreedySwellerMove_iff]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · simpa [moveScore_congr e (e.symm u)] using (moveScore_congr e w).symm.trans_le (h (e.symm u))
  · exact (moveScore_congr e w).trans_le ((h (e u)).trans_eq (moveScore_congr e u).symm)
end MoveQuantities

section RoundQuantities
variable {V : Type*}

/-- Combined vertices $v_i = |V(F_{i-1}^D)| - |V(F_i^D)|$ removed over one Sweller move `wS` and
one Diminisher reply `wD`. -/
noncomputable def roundRemovedVertices (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) : ℕ :=
  Nat.card V - Nat.card {x : {v : V // v ∉ G.closedNeighborSet wS} //
    x ∉ (G.deleteClosedNeighborhood wS).closedNeighborSet wD}

lemma roundRemovedVertices_def (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundRemovedVertices G wS wD =
      Nat.card V - Nat.card {x : {v : V // v ∉ G.closedNeighborSet wS} //
        x ∉ (G.deleteClosedNeighborhood wS).closedNeighborSet wD} := by
  exact Eq.symm rfl

/-- Additivity $v_i = v_i^S(w_i^S) + v_i^D(w_i^D)$ of vertices removed in round $i$. -/
theorem roundRemovedVertices_eq_add [Finite V] (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundRemovedVertices G wS wD =
      removedVertices G wS + removedVertices (G.deleteClosedNeighborhood wS) wD := by
  have h1 := removedVertices_add_nat_card_deleteClosedNeighborhood G wS
  have h2 :=
    removedVertices_add_nat_card_deleteClosedNeighborhood (G.deleteClosedNeighborhood wS) wD
  rw [roundRemovedVertices_def]
  omega

/-- Combined edges $e_i = |E(F_{i-1}^D)| - |E(F_i^D)|$ removed over one Sweller move `wS` and one
Diminisher reply `wD`. -/
noncomputable def roundRemovedEdges (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) : ℕ :=
  G.edgeSet.ncard -
    ((G.deleteClosedNeighborhood wS).deleteClosedNeighborhood wD).edgeSet.ncard

lemma roundRemovedEdges_def (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundRemovedEdges G wS wD = G.edgeSet.ncard -
      ((G.deleteClosedNeighborhood wS).deleteClosedNeighborhood wD).edgeSet.ncard := by
  exact Eq.symm rfl

/-- Additivity $e_i = e_i^S(w_i^S) + e_i^D(w_i^D)$ of edges removed in round $i$. -/
theorem roundRemovedEdges_eq_add [Finite V] (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundRemovedEdges G wS wD =
      removedEdges G wS + removedEdges (G.deleteClosedNeighborhood wS) wD := by
  have h1 := removedEdges_add_ncard_edgeSet_deleteClosedNeighborhood G wS
  have h2 :=
    removedEdges_add_ncard_edgeSet_deleteClosedNeighborhood (G.deleteClosedNeighborhood wS) wD
  rw [roundRemovedEdges_def]
  omega

/-- Combined isolated-vertex increment $k_i = K(F_i^D) - K(F_{i-1}^D) \in \mathbb{Z}$ over one
Sweller move `wS` and one Diminisher reply `wD`. -/
noncomputable def roundIsolatedIncrement (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) : ℤ :=
  (isolatedCount ((G.deleteClosedNeighborhood wS).deleteClosedNeighborhood wD) : ℤ) -
    (isolatedCount G : ℤ)

lemma roundIsolatedIncrement_def (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundIsolatedIncrement G wS wD =
      (isolatedCount ((G.deleteClosedNeighborhood wS).deleteClosedNeighborhood wD) : ℤ) -
        (isolatedCount G : ℤ) := by
  exact Eq.symm rfl

/-- Additivity $k_i = k_i^S(w_i^S) + k_i^D(w_i^D)$ of isolated increments in round $i$. -/
theorem roundIsolatedIncrement_eq_add (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundIsolatedIncrement G wS wD =
      isolatedIncrement G wS + isolatedIncrement (G.deleteClosedNeighborhood wS) wD := by
  rw [roundIsolatedIncrement_def, isolatedIncrement_def, isolatedIncrement_def]
  ring

/-- Combined round score $m_i = (1 - \beta) k_i + v_i - \alpha e_i$. -/
noncomputable def roundMoveScore (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) : ℝ :=
  (1 - swellerBeta) * (roundIsolatedIncrement G wS wD : ℝ) +
    (roundRemovedVertices G wS wD : ℝ) - swellerAlpha * (roundRemovedEdges G wS wD : ℝ)

lemma roundMoveScore_def (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundMoveScore G wS wD =
      (1 - swellerBeta) * (roundIsolatedIncrement G wS wD : ℝ) +
        (roundRemovedVertices G wS wD : ℝ) - swellerAlpha * (roundRemovedEdges G wS wD : ℝ) := by
  exact Eq.symm rfl

/-- Exact round-score decomposition $m_i = m_i^S(w_i^S) + m_i^D(w_i^D)$. -/
theorem roundMoveScore_eq_add [Finite V] (G : SimpleGraph V) (wS : V)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundMoveScore G wS wD = moveScore G wS + moveScore (G.deleteClosedNeighborhood wS) wD := by
  rw [roundMoveScore_def, moveScore_def, moveScore_def, roundIsolatedIncrement_eq_add,
    roundRemovedVertices_eq_add, roundRemovedEdges_eq_add]
  push_cast
  ring
end RoundQuantities

end Papers.arxiv_2303_09993
