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

public import Papers.arxiv_2306_04173.BichromaticPaths
public import Papers.arxiv_2306_04173.SafeShifts

/-!
# Multi-Fans, Improving Vizing Chains, and Safe Fan Chains

Formalization of multi-fans, multi-fan subgraphs, maximal multi-fans, improving chains, Vizing
chains, the automatic lower bound $2 \le k$, safe-chain / alternating-trail shift lemmas, and
Theorem 4(a) from Section 3 of Clinton T. Conley, Jan Grebík, and Oleg
Pikhurko, *"Local version of Vizing's theorem for multi-graphs"* (`arXiv:2306.04173v2`), proved
under standard Lean axioms on Mathlib's multigraph carrier `Graph α β`.

## Main declarations

- `IsMultiFan`, `multiFanVertexFinset`, `multiFanGraph`, `IsMaximalMultiFan`: multi-fans at a
  pivot vertex `x`, vertex set $V(F)$, subgraph restriction $F \le G$ with multiplicity identity
  $\sum_{z \in V(F)} \pi_F(x, z) = |F|$, and maximal multi-fans.
- `IsImprovingChain`, `IsVizingChain`,
  `exists_properLocal_potential_lt_of_isImprovingChain`,
  `exists_properLocal_potential_lt_of_exists_improving_vizing`: improving chains, Vizing chains,
  and strict decrease of potential $\Phi(\phi)$.
- `maxIncidenceCount_le_iff_degree_le`, `coloredDegree_le_degree`,
  `two_le_of_no_improving_vizing_chain`: degree characterization of `maxIncidenceCount ≤ k` and
  automatic lower bound $2 \le k$ when no improving Vizing chain exists.
- `exists_safeChain_of_isMultiFan`, `isVizingChain_of_fanChain`: safe chains extracted from
  increasing subsequences of a multi-fan (Theorem 4(a), Sec. 3, lines 229–230).
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set
open scoped Graph

/-! ### 1. Multi-Fans, Vertex Sets, Multi-Fan Subgraphs, and Maximal Multi-Fans -/

section MultiFanDefs

variable {α β : Type*} {G : Graph α β}

/-- A **multi-fan** at pivot vertex `x` with respect to edge `e`, partial colouring `ϕ`, and bound
`k` is a nonempty list `F : List (E(G) × α)` of distinct incident edges `e_0, ..., e_{p-1}` and
their opposite endpoints `y_0, ..., y_{p-1}` with `e_0 = e`, `G.IsLink e_i x y_i`, and such that
every `e_i` for `i ≥ 1` has a colour `ϕ e_i = some c` belonging to `safeColors G k ϕ y_j` for some
earlier index `j < i`. -/
@[expose, nolint defsWithUnderscore]
def IsMultiFan (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (e : E(G)) (x : α)
    (F : List (E(G) × α)) : Prop :=
  F ≠ [] ∧ (F.map Prod.fst).Nodup ∧
    (∀ hne : F ≠ [], (F[0]'(List.length_pos_of_ne_nil hne)).1 = e) ∧
    (∀ (i : ℕ) (hi : i < F.length), G.IsLink (F[i]'hi).1.1 x (F[i]'hi).2) ∧
    ∀ (i : ℕ) (hi : i < F.length), 0 < i →
      ∃ (j : ℕ) (hj : j < i) (c : ℕ+),
        ϕ (F[i]'hi).1 = some c ∧ (c : ℕ) ∈ safeColors G k ϕ (F[j]'(hj.trans hi)).2

theorem isMultiFan_def (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (e : E(G)) (x : α)
    (F : List (E(G) × α)) :
    IsMultiFan G k ϕ e x F = (F ≠ [] ∧ (F.map Prod.fst).Nodup ∧
      (∀ hne : F ≠ [], (F[0]'(List.length_pos_of_ne_nil hne)).1 = e) ∧
      (∀ (i : ℕ) (hi : i < F.length), G.IsLink (F[i]'hi).1.1 x (F[i]'hi).2) ∧
      ∀ (i : ℕ) (hi : i < F.length), 0 < i →
        ∃ (j : ℕ) (hj : j < i) (c : ℕ+),
          ϕ (F[i]'hi).1 = some c ∧ (c : ℕ) ∈ safeColors G k ϕ (F[j]'(hj.trans hi)).2) := rfl

@[grind =]
theorem isMultiFan_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)}
    {x : α} {F : List (E(G) × α)} :
    IsMultiFan G k ϕ e x F ↔ F ≠ [] ∧ (F.map Prod.fst).Nodup ∧
      (∀ hne : F ≠ [], (F[0]'(List.length_pos_of_ne_nil hne)).1 = e) ∧
      (∀ (i : ℕ) (hi : i < F.length), G.IsLink (F[i]'hi).1.1 x (F[i]'hi).2) ∧
      ∀ (i : ℕ) (hi : i < F.length), 0 < i →
        ∃ (j : ℕ) (hj : j < i) (c : ℕ+),
          ϕ (F[i]'hi).1 = some c ∧ (c : ℕ) ∈ safeColors G k ϕ (F[j]'(hj.trans hi)).2 := Iff.rfl

/-- Any single link `G.IsLink e.1 x y` forms a singleton multi-fan `[(e, y)]`. -/
theorem isMultiFan_singleton {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)} {x y : α}
    (hxy : G.IsLink e.1 x y) : IsMultiFan G k ϕ e x [(e, y)] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun _ ↦ rfl,
    fun i hi ↦ by obtain rfl : i = 0 := by simp at hi; omega
                  exact hxy,
    fun i hi hpos ↦ by simp at hi; omega⟩

/-- The initial edge `e` of a multi-fan `F` links `x` to `(F[0]).2`. -/
theorem IsMultiFan.isLink_head {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)} {x : α}
    {F : List (E(G) × α)} (hF : IsMultiFan G k ϕ e x F) :
    G.IsLink e.1 x (F[0]'(List.length_pos_of_ne_nil hF.1)).2 := by
  simpa [hF.2.2.1 hF.1] using hF.2.2.2.1 0 (List.length_pos_of_ne_nil hF.1)

/-- The initial edge `e` of a multi-fan `F` at `x` is incident to `x`. -/
theorem IsMultiFan.inc_head {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)} {x : α}
    {F : List (E(G) × α)} (hF : IsMultiFan G k ϕ e x F) : G.Inc e.1 x :=
  hF.isLink_head.inc_left

/-- Distinct indices in a multi-fan `F` carry distinct edges. -/
theorem IsMultiFan.fst_inj {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)} {x : α}
    {F : List (E(G) × α)} (hF : IsMultiFan G k ϕ e x F) {a b : ℕ}
    (ha : a < F.length) (hb : b < F.length) (heq : (F[a]'ha).1 = (F[b]'hb).1) : a = b := by
  have ha' : a < (F.map Prod.fst).length := by simp [ha]
  have hb' : b < (F.map Prod.fst).length := by simp [hb]
  exact (List.Nodup.getElem_inj_iff hF.2.1).mp
    (show (F.map Prod.fst)[a]'ha' = (F.map Prod.fst)[b]'hb' by simpa using heq)

/-- The finite set $V(F) := \{y_0, \dots, y_{p-1}\}$ of non-pivot endpoints of `F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def multiFanVertexFinset (F : List (E(G) × α)) : Finset α := by
  classical exact (F.map Prod.snd).toFinset

theorem multiFanVertexFinset_def (F : List (E(G) × α)) :
    multiFanVertexFinset F = (by classical exact (F.map Prod.snd).toFinset) := rfl

@[simp, grind =]
theorem mem_multiFanVertexFinset_iff {F : List (E(G) × α)} {z : α} :
    z ∈ multiFanVertexFinset F ↔ ∃ p ∈ F, p.2 = z := by
  classical simp [multiFanVertexFinset]

/-- Index characterization of membership in `multiFanVertexFinset F`. -/
theorem mem_multiFanVertexFinset_iff_getElem {F : List (E(G) × α)} {z : α} :
    z ∈ multiFanVertexFinset F ↔ ∃ (i : ℕ) (hi : i < F.length), (F[i]'hi).2 = z := by
  rw [mem_multiFanVertexFinset_iff]
  exact ⟨fun ⟨_, hp, hz⟩ ↦ let ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp; ⟨i, hi, hpi ▸ hz⟩,
    fun ⟨i, hi, hz⟩ ↦ ⟨F[i]'hi, List.getElem_mem hi, hz⟩⟩

/-- In a loopless multigraph, the pivot vertex `x` does not belong to `multiFanVertexFinset F`. -/
theorem notMem_multiFanVertexFinset [G.Loopless] {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)}
    {x : α} {F : List (E(G) × α)} (hF : IsMultiFan G k ϕ e x F) :
    x ∉ multiFanVertexFinset F := by
  rw [mem_multiFanVertexFinset_iff_getElem]
  exact fun ⟨i, hi, hxi⟩ ↦ (hF.2.2.2.1 i hi).ne hxi.symm

/-- The subgraph restriction of `G` to the edges appearing in the multi-fan `F`, so that
`(multiFanGraph G F).edgeMultiplicity x z` equals $\pi_F(x, z)$. -/
@[expose, nolint defsWithUnderscore]
def multiFanGraph (G : Graph α β) (F : List (E(G) × α)) : Graph α β :=
  G.restrict {b : β | ∃ p ∈ F, p.1.1 = b}

theorem multiFanGraph_def (G : Graph α β) (F : List (E(G) × α)) :
    multiFanGraph G F = G.restrict {b : β | ∃ p ∈ F, p.1.1 = b} := rfl

/-- The multi-fan subgraph `multiFanGraph G F` is a subgraph of `G`. -/
@[simp]
theorem multiFanGraph_le (G : Graph α β) (F : List (E(G) × α)) :
    multiFanGraph G F ≤ G := Graph.restrict_le

@[simp, grind =]
theorem multiFanGraph_vertexSet (G : Graph α β) (F : List (E(G) × α)) :
    V(multiFanGraph G F) = V(G) := by
  simp [multiFanGraph_def]

@[simp, grind =]
theorem multiFanGraph_edgeSet (G : Graph α β) (F : List (E(G) × α)) :
    E(multiFanGraph G F) = {b : β | ∃ p ∈ F, p.1.1 = b} := by
  ext b
  simp only [multiFanGraph_def, Graph.edgeSet_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨And.right, fun ⟨p, hp, hb⟩ ↦ ⟨hb ▸ p.1.2, p, hp, hb⟩⟩

@[simp, grind =]
theorem multiFanGraph_isLink (G : Graph α β) (F : List (E(G) × α)) (b : β) (x y : α) :
    (multiFanGraph G F).IsLink b x y ↔ (∃ p ∈ F, p.1.1 = b) ∧ G.IsLink b x y := by
  simp [multiFanGraph_def]

/-- On a finite-edge multigraph, edge multiplicities in `multiFanGraph G F` never exceed those in
`G`. -/
theorem edgeMultiplicity_multiFanGraph_le [Finite E(G)] (F : List (E(G) × α)) (x z : α) :
    (multiFanGraph G F).edgeMultiplicity x z ≤ G.edgeMultiplicity x z :=
  G.edgeMultiplicity_mono (multiFanGraph_le G F) (Set.toFinite E(G)) x z

private lemma ncard_biUnion_finset_local {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd
      (hfin a (Finset.mem_insert_self a s)) (s.finite_toSet.biUnion fun i hi ↦
        hfin i (Finset.mem_insert_of_mem hi)),
      ih (hdisj.subset (by simp)) fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)]

/-- For any multi-fan `F` at `x`, the sum of `(multiFanGraph G F).edgeMultiplicity x z` over
`z ∈ multiFanVertexFinset F` equals `F.length`. -/
theorem sum_edgeMultiplicity_multiFanGraph_eq_length {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)}
    {x : α} {F : List (E(G) × α)} (hF : IsMultiFan G k ϕ e x F) :
    ∑ z ∈ multiFanVertexFinset F, (multiFanGraph G F).edgeMultiplicity x z = F.length := by
  classical
  let H := multiFanGraph G F
  let E₀ : Set β := {b : β | ∃ p ∈ F, p.1.1 = b}
  have hE₀_eq : E₀ = Subtype.val '' {f : E(G) | f ∈ F.map Prod.fst} := by
    ext b; simp only [E₀, Set.mem_ofPred_eq, Set.mem_image, List.mem_map]
    exact ⟨fun ⟨p, hp, hb⟩ ↦ ⟨p.1, ⟨p, hp, rfl⟩, hb⟩, fun ⟨_, ⟨p, hp, rfl⟩, hb⟩ ↦ ⟨p, hp, hb⟩⟩
  have hE₀_fin : E₀.Finite := by
    rw [hE₀_eq]; exact ((F.map Prod.fst).toFinset.finite_toSet.subset (by simp)).image _
  have hunion : (⋃ z ∈ multiFanVertexFinset F, H.linkEdgeSet x z) = E₀ := by
    ext b; simp only [Set.mem_iUnion, Graph.mem_linkEdgeSet_iff, H, multiFanGraph_isLink]
    refine ⟨fun ⟨_, _, hb, _⟩ ↦ hb, fun ⟨p, hp, hb⟩ ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨(F[i]'hi).2, mem_multiFanVertexFinset_iff_getElem.mpr ⟨i, hi, rfl⟩,
      ⟨F[i]'hi, List.getElem_mem hi, hb⟩, hb ▸ hF.2.2.2.1 i hi⟩
  have hsum : ∑ z ∈ multiFanVertexFinset F, H.edgeMultiplicity x z = E₀.ncard := by
    simp_rw [Graph.edgeMultiplicity_def]
    rw [← ncard_biUnion_finset_local (multiFanVertexFinset F) (H.linkEdgeSet x)
      (fun _ _ _ _ hne ↦ H.disjoint_linkEdgeSet_of_ne_right x hne)
      (fun z _ ↦ hE₀_fin.subset fun b hb ↦ ((H.mem_linkEdgeSet_iff x z b).mp hb).1), hunion]
  have hcard : E₀.ncard = F.length := by
    rw [hE₀_eq, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hset : {f : E(G) | f ∈ F.map Prod.fst} = ↑((F.map Prod.fst).toFinset) := by ext; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hF.2.1, List.length_map]
  exact hsum.trans hcard

/-- In a simple graph, every vertex `z ∈ multiFanVertexFinset F` has multiplicity `1` in
`multiFanGraph G F` with `x`. -/
theorem edgeMultiplicity_multiFanGraph_eq_one_of_simple [G.Simple] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} {e : E(G)} {x z : α} {F : List (E(G) × α)}
    (hF : IsMultiFan G k ϕ e x F) (hz : z ∈ multiFanVertexFinset F) :
    (multiFanGraph G F).edgeMultiplicity x z = 1 := by
  obtain ⟨i, hi, rfl⟩ := mem_multiFanVertexFinset_iff_getElem.mp hz
  rw [Graph.edgeMultiplicity_def, show (multiFanGraph G F).linkEdgeSet x (F[i]'hi).2 =
      {(F[i]'hi).1.1} from by
    ext b
    simp only [Graph.mem_linkEdgeSet_iff, multiFanGraph_isLink, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hlink⟩ ↦ hlink.eq (hF.2.2.2.1 i hi),
      fun hb ↦ ⟨⟨F[i]'hi, List.getElem_mem hi, hb.symm⟩, hb ▸ hF.2.2.2.1 i hi⟩⟩,
    Set.ncard_singleton]

/-- A multi-fan `F` at `x` with respect to `e`, `ϕ`, and `k` is **maximal** if it cannot be
extended by appending another incident edge-vertex pair `(e', y')`. -/
@[expose, nolint defsWithUnderscore]
def IsMaximalMultiFan (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (e : E(G)) (x : α)
    (F : List (E(G) × α)) : Prop :=
  IsMultiFan G k ϕ e x F ∧ ∀ (e' : E(G)) (y' : α), ¬ IsMultiFan G k ϕ e x (F ++ [(e', y')])

theorem isMaximalMultiFan_def (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (e : E(G)) (x : α)
    (F : List (E(G) × α)) :
    IsMaximalMultiFan G k ϕ e x F = (IsMultiFan G k ϕ e x F ∧
      ∀ (e' : E(G)) (y' : α), ¬ IsMultiFan G k ϕ e x (F ++ [(e', y')])) := rfl

@[grind =]
theorem isMaximalMultiFan_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+}
    {e : E(G)} {x : α} {F : List (E(G) × α)} :
    IsMaximalMultiFan G k ϕ e x F ↔ IsMultiFan G k ϕ e x F ∧
      ∀ (e' : E(G)) (y' : α), ¬ IsMultiFan G k ϕ e x (F ++ [(e', y')]) := Iff.rfl

/-- If `F` is a maximal multi-fan at `x` and an edge `e'` linking `x` to `y'` has colour
`ϕ e' = some c` with `(c : ℕ) ∈ safeColors G k ϕ z` for some `z ∈ multiFanVertexFinset F`, then
`e'` already belongs to `F.map Prod.fst`. -/
theorem mem_of_isMaximalMultiFan {k : ℕ} {ϕ : E(G) → Option ℕ+} {e e' : E(G)} {x y' z : α}
    {c : ℕ+} {F : List (E(G) × α)} (hF : IsMaximalMultiFan G k ϕ e x F)
    (hlink : G.IsLink e'.1 x y') (hcol : ϕ e' = some c) (hz : z ∈ multiFanVertexFinset F)
    (hsafe : (c : ℕ) ∈ safeColors G k ϕ z) : e' ∈ F.map Prod.fst := by
  by_contra hnot
  obtain ⟨j₀, hj₀, rfl⟩ := mem_multiFanVertexFinset_iff_getElem.mp hz
  have hlen_pos : 0 < F.length := List.length_pos_of_ne_nil hF.1.1
  apply hF.2 e' y'
  refine ⟨List.append_ne_nil_of_right_ne_nil F (List.cons_ne_nil _ _), ?_,
    fun _ ↦ by rw [List.getElem_append_left hlen_pos]; exact hF.1.2.2.1 hF.1.1,
    fun i hi ↦ ?_, fun i hi hpos ↦ ?_⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hF.1.2.1, List.nodup_singleton e', fun a ha b hb hab ↦ ?_⟩
    subst hab; rw [List.mem_singleton.mp hb] at ha; exact hnot ha
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < F.length
    · rw [List.getElem_append_left hlt]; exact hF.1.2.2.2.1 i hlt
    · obtain rfl : i = F.length := by omega
      simpa using hlink
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < F.length
    · obtain ⟨j, hj, c₀, hc₀, hs₀⟩ := hF.1.2.2.2.2 i hlt hpos
      exact ⟨j, hj, c₀, by rwa [List.getElem_append_left hlt],
        by rwa [List.getElem_append_left (hj.trans hlt)]⟩
    · obtain rfl : i = F.length := by omega
      exact ⟨j₀, hj₀, c, by simpa using hcol, by rwa [List.getElem_append_left hj₀]⟩

private lemma isMultiFan_length_le_card [Finite E(G)] {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)}
    {x : α} {F : List (E(G) × α)} (hF : IsMultiFan G k ϕ e x F) : F.length ≤ Nat.card E(G) := by
  have _ := Fintype.ofFinite E(G)
  rw [Nat.card_eq_fintype_card, ← List.length_map (f := Prod.fst)]
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : Fin (F.map Prod.fst).length ↦ (F.map Prod.fst)[i.1]'i.2)
    fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hF.2.1).mp hij)

/-- Every edge `e` incident to `x` in a finite-edge multigraph extends to a maximal multi-fan at
`x`. -/
theorem exists_isMaximalMultiFan [Finite E(G)] (k : ℕ) (ϕ : E(G) → Option ℕ+) {e : E(G)} {x : α}
    (hx : G.Inc e.1 x) : ∃ F, IsMaximalMultiFan G k ϕ e x F := by
  suffices ∀ (m : ℕ) (F : List (E(G) × α)),
      IsMultiFan G k ϕ e x F → Nat.card E(G) - F.length ≤ m →
      ∃ F', IsMaximalMultiFan G k ϕ e x F' by
    obtain ⟨y, hxy⟩ := hx
    exact this (Nat.card E(G)) [(e, y)] (isMultiFan_singleton hxy) (Nat.sub_le _ _)
  intro m; induction m with
  | zero =>
    intro F hF hm; refine ⟨F, hF, fun e' y' hF' ↦ ?_⟩
    have hle := isMultiFan_length_le_card hF
    have hle' := isMultiFan_length_le_card hF'
    rw [List.length_append, List.length_singleton] at hle'; omega
  | succ m ih =>
    intro F hF hm
    by_cases hex : ∃ (e' : E(G)) (y' : α), IsMultiFan G k ϕ e x (F ++ [(e', y')])
    · obtain ⟨e', y', hF'⟩ := hex
      have hle' := isMultiFan_length_le_card hF'
      rw [List.length_append, List.length_singleton] at hle'
      exact ih (F ++ [(e', y')]) hF' (by rw [List.length_append, List.length_singleton]; omega)
    · push Not at hex; exact ⟨F, hF, hex⟩

end MultiFanDefs

/-! ### 2. Improving Chains, Vizing Chains, Maximum Degree Bound, and Automatic `2 ≤ k` -/

section ImprovingAndVizingChains

variable {α β : Type*} {G : Graph α β}

/-- A chain `C : List E(G)` is **improving** for `(k, ϕ)` if `C` is `ϕ`-safe and either
`chainShift ϕ C` has strictly smaller potential than `ϕ`, or extending `chainShift ϕ C` on its
final uncoloured edge by some colour `c : ℕ+` yields a proper local `[k]`-colouring. -/
@[expose, nolint defsWithUnderscore]
def IsImprovingChain (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (C : List E(G)) : Prop :=
  ∃ hC : IsSafeChain G ϕ C, potential G k (chainShift ϕ C) < potential G k ϕ ∨
    ∃ c : ℕ+, IsProperLocalKColoring G k
      (by classical exact Function.update (chainShift ϕ C) (C.getLast hC.1.1) (some c))

theorem isImprovingChain_def (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (C : List E(G)) :
    IsImprovingChain G k ϕ C =
      (∃ hC : IsSafeChain G ϕ C, potential G k (chainShift ϕ C) < potential G k ϕ ∨
        ∃ c : ℕ+, IsProperLocalKColoring G k
          (by classical exact Function.update (chainShift ϕ C) (C.getLast hC.1.1) (some c))) := rfl

@[grind =]
theorem isImprovingChain_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+}
    {C : List E(G)} :
    IsImprovingChain G k ϕ C ↔
      ∃ hC : IsSafeChain G ϕ C, potential G k (chainShift ϕ C) < potential G k ϕ ∨
        ∃ c : ℕ+, IsProperLocalKColoring G k
          (by classical exact Function.update (chainShift ϕ C) (C.getLast hC.1.1) (some c)) :=
  Iff.rfl

/-- Applying an improving chain to a proper local `[k]`-colouring `ϕ` produces a proper local
`[k]`-colouring `ϕ'` with strictly smaller potential. -/
theorem exists_properLocal_potential_lt_of_isImprovingChain [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} {C : List E(G)} (hϕ : IsProperLocalKColoring G k ϕ)
    (himp : IsImprovingChain G k ϕ C) :
    ∃ ϕ', IsProperLocalKColoring G k ϕ' ∧ potential G k ϕ' < potential G k ϕ := by
  classical
  obtain ⟨hC, hlt | ⟨c, hupd⟩⟩ := himp
  · exact ⟨chainShift ϕ C, isProperLocalKColoring_chainShift_of_isSafeChain hϕ hC, hlt⟩
  · exact ⟨Function.update (chainShift ϕ C) (C.getLast hC.1.1) (some c), hupd,
      (potential_update_some_lt (chainShift_getLast ϕ hC.1.1) hupd).trans_le
        (potential_chainShift_le_of_isSafeChain hϕ hC)⟩

/-- A `ϕ`-chain `C` is a **Vizing chain** if it consists of a nonempty fan segment `F_seg` of edges
incident to a common vertex `z` whose last edge links `z` to `y ≠ z`, followed by a (possibly
empty) initial segment `(bichromaticPath G ϕ y α₀ β₀).take r` for distinct colours `α₀ ≠ β₀` with
`β₀` missing at `y`. -/
@[expose, nolint defsWithUnderscore]
def IsVizingChain (G : Graph α β) (ϕ : E(G) → Option ℕ+) (C : List E(G)) : Prop :=
  IsPhiChain G ϕ C ∧
    ∃ (F_seg : List E(G)) (hne : F_seg ≠ []) (z y : α),
      (∀ f ∈ F_seg, G.Inc f.1 z) ∧ G.IsLink (F_seg.getLast hne).1 z y ∧ y ≠ z ∧
      (C = F_seg ∨ ∃ (α₀ β₀ : ℕ+) (r : ℕ),
        α₀ ≠ β₀ ∧ IsColorMissing G ϕ y β₀ ∧ C = F_seg ++ (bichromaticPath G ϕ y α₀ β₀).take r)

theorem isVizingChain_def (G : Graph α β) (ϕ : E(G) → Option ℕ+) (C : List E(G)) :
    IsVizingChain G ϕ C = (IsPhiChain G ϕ C ∧
      ∃ (F_seg : List E(G)) (hne : F_seg ≠ []) (z y : α),
        (∀ f ∈ F_seg, G.Inc f.1 z) ∧ G.IsLink (F_seg.getLast hne).1 z y ∧ y ≠ z ∧
        (C = F_seg ∨ ∃ (α₀ β₀ : ℕ+) (r : ℕ),
          α₀ ≠ β₀ ∧ IsColorMissing G ϕ y β₀ ∧
          C = F_seg ++ (bichromaticPath G ϕ y α₀ β₀).take r)) := rfl

@[grind =]
theorem isVizingChain_iff {G : Graph α β} {ϕ : E(G) → Option ℕ+} {C : List E(G)} :
    IsVizingChain G ϕ C ↔ IsPhiChain G ϕ C ∧
      ∃ (F_seg : List E(G)) (hne : F_seg ≠ []) (z y : α),
        (∀ f ∈ F_seg, G.Inc f.1 z) ∧ G.IsLink (F_seg.getLast hne).1 z y ∧ y ≠ z ∧
        (C = F_seg ∨ ∃ (α₀ β₀ : ℕ+) (r : ℕ),
          α₀ ≠ β₀ ∧ IsColorMissing G ϕ y β₀ ∧
          C = F_seg ++ (bichromaticPath G ϕ y α₀ β₀).take r) := Iff.rfl

/-- An uncoloured link `G.IsLink e.1 x y` with `y ≠ x` forms a singleton Vizing chain `[e]`. -/
theorem isVizingChain_singleton_of_isLink {ϕ : E(G) → Option ℕ+} {e : E(G)} {x y : α}
    (he : ϕ e = none) (hxy : G.IsLink e.1 x y) (hyx : y ≠ x) : IsVizingChain G ϕ [e] :=
  ⟨isPhiChain_singleton_iff.mpr he, [e], List.cons_ne_nil _ _, x, y,
    fun _ hf ↦ (List.mem_singleton.mp hf) ▸ hxy.inc_left, hxy, hyx, Or.inl rfl⟩

/-- If an improving Vizing chain exists for a proper local `[k]`-colouring `ϕ`, then there exists a
proper local `[k]`-colouring `ϕ'` with strictly smaller potential. -/
theorem exists_properLocal_potential_lt_of_exists_improving_vizing [G.Loopless] [Finite E(G)]
    {k : ℕ} {ϕ : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ)
    (h : ∃ C, IsVizingChain G ϕ C ∧ IsImprovingChain G k ϕ C) :
    ∃ ϕ', IsProperLocalKColoring G k ϕ' ∧ potential G k ϕ' < potential G k ϕ :=
  let ⟨_, _, himp⟩ := h
  exists_properLocal_potential_lt_of_isImprovingChain hϕ himp

/-- In a loopless finite-edge multigraph, `G.maxIncidenceCount ≤ k` is equivalent to
`∀ z ∈ V(G), G.degree z ≤ k` (even without assuming `V(G)` is finite). -/
theorem maxIncidenceCount_le_iff_degree_le [G.Loopless] [Finite E(G)] {k : ℕ} :
    G.maxIncidenceCount ≤ k ↔ ∀ z ∈ V(G), G.degree z ≤ k := by
  have hbdd : BddAbove (G.incidenceCount '' V(G)) := ⟨E(G).ncard, by
    rintro _ ⟨z, -, rfl⟩; rw [G.incidenceCount_def]
    exact Set.ncard_le_ncard (fun _ hb ↦ hb.edge_mem) (Set.toFinite E(G))⟩
  rw [G.maxIncidenceCount_def]
  exact ⟨fun hk z hz ↦ G.degree_eq_incidenceCount z ▸ (le_csSup hbdd ⟨z, hz, rfl⟩).trans hk,
    fun h ↦ csSup_le' (by rintro _ ⟨z, hz, rfl⟩; exact G.degree_eq_incidenceCount z ▸ h z hz)⟩

/-- On a finite-edge multigraph, the coloured degree `coloredDegree G ϕ z` never exceeds
`G.degree z`. -/
theorem coloredDegree_le_degree [Finite E(G)] (ϕ : E(G) → Option ℕ+) (z : α) :
    coloredDegree G ϕ z ≤ G.degree z := by
  have hinc_eq : {f : E(G) | G.Inc f.1 z}.ncard = G.incidenceCount z := by
    rw [G.incidenceCount_def,
      show G.incidenceSet z = Subtype.val '' {f : E(G) | G.Inc f.1 z} from by
        ext b; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Graph.mem_incidenceSet]
        exact ⟨fun h ↦ ⟨b, h.edge_mem, h, rfl⟩, fun ⟨_, _, h, rfl⟩ ↦ h⟩,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [coloredDegree_def, G.degree_eq_incidenceCount_add_ncard_loopSet_of_finite, ← hinc_eq]
  exact (Set.ncard_le_ncard (fun _ hf ↦ And.right hf) (Set.toFinite _)).trans (Nat.le_add_right _ _)

/-- If `G.maxIncidenceCount ≤ k`, `ϕ` is a proper local `[k]`-colouring admitting no improving
Vizing chain, and `e` is an uncoloured edge incident to `x`, then automatically `2 ≤ k`. -/
theorem two_le_of_no_improving_vizing_chain [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hΔ : G.maxIncidenceCount ≤ k) (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} (hx : G.Inc e.1 x) : 2 ≤ k := by
  classical
  obtain ⟨y, hxy⟩ := hx
  have hdeg_x := maxIncidenceCount_le_iff_degree_le.mp hΔ x hxy.left_mem
  have hdeg_y := maxIncidenceCount_le_iff_degree_le.mp hΔ y hxy.right_mem
  have h1_x := coloredDegree_add_one_le_degree_of_none hxy.inc_left he
  by_contra hlt2
  obtain rfl : k = 1 := by omega
  obtain ⟨nx, hnx⟩ := safeColors_nonempty_of_none hdeg_x hxy.inc_left he
  obtain ⟨ny, hny⟩ := safeColors_nonempty_of_none hdeg_y hxy.inc_right he
  obtain ⟨h1x, hkx, _, _⟩ := mem_safeColors_iff.mp hnx
  obtain ⟨h1y, hky, _, _⟩ := mem_safeColors_iff.mp hny
  obtain rfl : nx = 1 := by omega
  obtain rfl : ny = 1 := by omega
  let c₁ : ℕ+ := ⟨1, Nat.one_pos⟩
  have hcx := coe_mem_safeColors_iff.mp (show (c₁ : ℕ) ∈ safeColors G 1 ϕ x from hnx)
  have hcy := coe_mem_safeColors_iff.mp (show (c₁ : ℕ) ∈ safeColors G 1 ϕ y from hny)
  refine hno_imp [e] (isVizingChain_singleton_of_isLink he hxy hxy.ne.symm)
    ⟨isSafeChain_singleton_iff.mpr he, Or.inr ⟨c₁, ?_⟩⟩
  simpa [chainShift_singleton_of_none he] using
    hϕ.update_some hxy hcx.2.2 hcy.2.2 (le_max_of_le_left hcx.2.1) hcx.1

end ImprovingAndVizingChains

/-! ### 3. Safe-Chain and Alternating-Trail Shift Helpers -/

section ChainHelpers

variable {α β : Type*} {G : Graph α β}

/-- In a `Nodup` list `L`, `L[k]` does not appear in `L.take m` whenever `m ≤ k`. -/
theorem getElem_notMem_take {γ : Type*} {L : List γ} (hnd : L.Nodup)
    {k m : ℕ} (hk : k < L.length) (hmk : m ≤ k) : L[k]'hk ∉ L.take m := by
  intro hm; obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hm
  rw [List.length_take] at hj; rw [List.getElem_take] at heq
  have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega

/-- The two edges of a $\phi$-safe 2-chain share a unique common vertex. -/
theorem existsUnique_shared_of_isSafeTwoChain [G.Loopless] {ϕ : E(G) → Option ℕ+}
    {e e' : E(G)} (h : IsSafeTwoChain G ϕ e e') : ∃! w : α, G.Inc e.1 w ∧ G.Inc e'.1 w := by
  obtain ⟨x, _, _, _, hxy, hxz, hyz, _, _, _, _⟩ := isSafeTwoChain_iff.mp h
  refine ⟨x, ⟨hxy.inc_left, hxz.inc_left⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
  rcases hw1.eq_or_eq_of_isLink hxy with rfl | rfl; · rfl
  rcases hw2.eq_or_eq_of_isLink hxz with rfl | rfl
  · exact absurd rfl hxy.ne
  · exact absurd rfl hyz

/-- Appending a fresh edge `e'` that forms a safe 2-chain with `C.getLast` under `chainShift ϕ C`
extends a $\phi$-safe chain `C`. -/
theorem isSafeChain_append_singleton [G.Loopless] {ϕ : E(G) → Option ℕ+}
    {C : List E(G)} (hC : IsSafeChain G ϕ C) {e' : E(G)} (hnotMem : e' ∉ C)
    (hsafe : IsSafeTwoChain G (chainShift ϕ C) (C.getLast hC.1.1) e') :
    IsSafeChain G ϕ (C ++ [e']) := by
  rw [isSafeChain_iff, isPhiChain_iff]
  have hphi := isPhiChain_iff.mp hC.1
  have hlen_pos : 0 < C.length := List.length_pos_of_ne_nil hC.1.1
  obtain ⟨_, _, _, c, _, _, _, _, hce', _, _⟩ := isSafeTwoChain_iff.mp hsafe
  rw [chainShift_of_notMem ϕ C hnotMem] at hce'
  refine ⟨⟨List.append_ne_nil_of_right_ne_nil C (List.cons_ne_nil _ _), ?_,
    fun _ ↦ by rw [List.getElem_append_left hlen_pos]; exact hphi.2.2.1 hC.1.1,
    fun i hi hpos ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [List.nodup_append]
    refine ⟨hphi.2.1, List.nodup_singleton e', fun a ha b hb hab ↦ ?_⟩
    subst hab; rw [List.mem_singleton.mp hb] at ha; exact hnotMem ha
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < C.length
    · rw [List.getElem_append_left hlt]; exact hphi.2.2.2.1 i hlt hpos
    · obtain rfl : i = C.length := by omega
      simp [hce']
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < C.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
      exact hphi.2.2.2.2 i hlt
    · have h2 : (C ++ [e'])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
          C.getLast hC.1.1 := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
      have h3 : (C ++ [e'])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) =
          e' := by
        rw [List.getElem_append_right (by omega)]; simp [show i + 1 - C.length = 0 by omega]
      rw [h2, h3]; exact existsUnique_shared_of_isSafeTwoChain hsafe
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < C.length
    · rw [List.take_append_of_le_length (by omega),
        List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
      exact (isSafeChain_iff.mp hC).2 i hlt
    · have h1 : (C ++ [e']).take (i + 1) = C := by
        rw [show i + 1 = C.length by omega, List.take_append_of_le_length le_rfl, List.take_length]
      have h2 : (C ++ [e'])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
          C.getLast hC.1.1 := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
      have h3 : (C ++ [e'])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) =
          e' := by
        rw [List.getElem_append_right (by omega)]; simp [show i + 1 - C.length = 0 by omega]
      rwa [h1, h2, h3]

/-- Gluing two edge-disjoint $\phi$-safe chains `L₁ ++ [e]` and `e :: L₂` across `e`. -/
theorem isSafeChain_append_cons_of_disjoint [G.Loopless] {ϕ : E(G) → Option ℕ+}
    {L₁ : List E(G)} {e : E(G)} {L₂ : List E(G)} (hdisj : ∀ a ∈ L₁, a ∉ e :: L₂)
    (h1 : IsSafeChain G ϕ (L₁ ++ [e]))
    (h2 : IsSafeChain G (chainShift ϕ (L₁ ++ [e])) (e :: L₂)) :
    IsSafeChain G ϕ (L₁ ++ e :: L₂) := by
  induction L₁ generalizing ϕ with
  | nil =>
    simp only [List.nil_append] at h1 h2 ⊢
    rwa [chainShift_singleton_of_none (isSafeChain_singleton_iff.mp h1)] at h2
  | cons a rest ih =>
    simp only [List.cons_append] at h1 h2 ⊢
    cases rest with
    | nil =>
      rw [List.nil_append] at h1 h2 ⊢
      exact isSafeChain_cons_cons_iff.mpr ⟨hdisj a List.mem_cons_self,
        isSafeChain_pair_iff.mp h1, by rwa [← chainShift_pair]⟩
    | cons b rest' =>
      obtain ⟨hnot1, hsafe_ab, htail1⟩ := isSafeChain_cons_cons_iff.mp h1
      have htail2 : IsSafeChain G (chainShift (stepShift ϕ a b) (b :: rest' ++ [e])) (e :: L₂) :=
        by simpa [chainShift_cons_cons] using h2
      refine isSafeChain_cons_cons_iff.mpr ⟨fun hmem ↦ ?_, hsafe_ab,
        ih (fun u hu ↦ hdisj u (List.mem_cons_of_mem a hu)) htail1 htail2⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnot1 List.mem_cons_self
      · exact (List.mem_append.mp hmem').elim
          (fun hb ↦ hnot1 (List.mem_cons_of_mem b (List.mem_append_left _ hb)))
          (hdisj a List.mem_cons_self)

/-- Exact colour characterization of `chainShift ϕ C f = some c` for a nonempty `Nodup` list `C`. -/
theorem chainShift_eq_some_iff_of_nodup {ϕ : E(G) → Option ℕ+} {C : List E(G)}
    (hC : C ≠ []) (hnd : C.Nodup) {f : E(G)} {c : ℕ+} :
    chainShift ϕ C f = some c ↔ (f ∉ C ∧ ϕ f = some c) ∨
      ∃ (r : ℕ) (hr : r + 1 < C.length),
        C[r]'(Nat.lt_of_succ_lt hr) = f ∧ ϕ (C[r + 1]'hr) = some c := by
  by_cases hfC : f ∈ C
  · obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hfC
    by_cases hr1 : r + 1 < C.length
    · rw [chainShift_getElem_of_lt ϕ hnd hr1]
      refine ⟨fun hc ↦ Or.inr ⟨r, hr1, rfl, hc⟩, fun h ↦ h.elim (fun ⟨hn, _⟩ ↦
        absurd (List.getElem_mem hr_lt) hn) fun ⟨r', _, heq, hc⟩ ↦ ?_⟩
      obtain rfl : r' = r := (List.Nodup.getElem_inj_iff hnd).mp heq; exact hc
    · have hlast : C[r]'hr_lt = C.getLast hC := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast, chainShift_getLast ϕ hC]
      simp only [reduceCtorEq, false_iff, not_or, not_and, not_exists]
      refine ⟨fun hn ↦ absurd (List.getLast_mem hC) hn, fun r' hr'1 heq _ ↦ ?_⟩
      rw [List.getLast_eq_getElem] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  · rw [chainShift_of_notMem ϕ C hfC]
    exact ⟨fun hc ↦ Or.inl ⟨hfC, hc⟩, fun h ↦ h.elim And.right
      fun ⟨_, hr1, heq, _⟩ ↦ absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt hr1)) hfC⟩

/-- Along an alternating path `P' := e_i :: P` with vertex list `U' := x :: U` (`U'.Nodup`,
`P'.Nodup`) under a proper partial colouring `ϕ'`, the next colour `if Even s then α₀ else β₀` is
missing at `U'[s]` after shifting `P'.take (s + 1)`, and every prefix whose steps satisfy locality
is `ϕ'`-safe. -/
theorem alternating_prepended_missing_and_safe [G.Loopless] {ϕ' : E(G) → Option ℕ+}
    (hproper : IsProperPartialColoring G ϕ') {e_i : E(G)} {P : List E(G)} {U' : List α}
    {α₀ β₀ : ℕ+} (hne_αβ : α₀ ≠ β₀) (hP_pos : 0 < P.length)
    (hnone0 : ϕ' e_i = none) (hP'_nd : (e_i :: P).Nodup)
    (hU'_len : U'.length = P.length + 2) (hU'_nd : U'.Nodup)
    (hlink : ∀ s (hs : s < P.length + 1),
      G.IsLink ((e_i :: P)[s]'(by simp; omega)).1 (U'[s]'(by omega)) (U'[s + 1]'(by omega)))
    (hcol : ∀ s (hs : s < P.length),
      ϕ' ((e_i :: P)[s + 1]'(by simp; omega)) = some (if Even s then α₀ else β₀))
    (hmiss0 : IsColorMissing G ϕ' (U'[0]'(by omega)) α₀)
    (hmiss1 : IsColorMissing G ϕ' (U'[1]'(by omega)) β₀) :
    (∀ s (hs : s ≤ P.length),
      IsColorMissing G (chainShift ϕ' ((e_i :: P).take (s + 1))) (U'[s]'(by omega))
        (if Even s then α₀ else β₀)) ∧
    ∀ r (hr : r ≤ P.length),
      (∀ t (ht : t < r), ((if Even t then α₀ else β₀ : ℕ+) : ℕ) ≤
        G.degree (U'[t]'(by omega)) + maxMultiplicityAt G (U'[t]'(by omega))) →
      IsSafeChain G ϕ' ((e_i :: P).take (r + 1)) := by
  let P' := e_i :: P
  let cStep : ℕ → ℕ+ := fun s ↦ if Even s then α₀ else β₀
  have hP'_len : P'.length = P.length + 1 := rfl
  have hcStep_ne_succ : ∀ s, cStep s ≠ cStep (s + 1) := fun s ↦ by
    dsimp only [cStep]; by_cases hev : Even s <;> simp [Nat.even_add_one, hev, hne_αβ, hne_αβ.symm]
  have hcStep_add_two : ∀ s, cStep (s + 2) = cStep s := fun s ↦ by
    dsimp only [cStep]
    have h2 : Even (s + 2) ↔ Even s := by rw [Nat.even_add_one, Nat.even_add_one, not_not]
    simp [h2]
  have hmiss : ∀ s (hs : s ≤ P.length),
      IsColorMissing G (chainShift ϕ' (P'.take (s + 1))) (U'[s]'(by omega)) (cStep s) := by
    intro s hs
    have htake_ne : P'.take (s + 1) ≠ [] := by simp [P']
    have htake_nd : (P'.take (s + 1)).Nodup := hP'_nd.take
    have htake_len : (P'.take (s + 1)).length = s + 1 := by rw [List.length_take, hP'_len]; omega
    rcases s with _ | _ | s₀
    · simpa [P', cStep, chainShift_singleton_of_none hnone0] using hmiss0
    · rw [isColorMissing_iff]; intro f hf hfc
      have hc1 : cStep 1 = β₀ := by simp [cStep]
      rw [hc1] at hfc
      rcases (chainShift_eq_some_iff_of_nodup htake_ne htake_nd).mp hfc with
        ⟨_, hfc'⟩ | ⟨r, hr1, _, hcr1⟩
      · exact hmiss1 hf hfc'
      · rw [htake_len] at hr1; obtain rfl : r = 0 := by omega
        rw [List.getElem_take] at hcr1
        have hcol0 : ϕ' ((e_i :: P)[1]'(by simp; omega)) = some α₀ := by
          simpa using hcol 0 hP_pos
        exact hne_αβ (Option.some.inj (hcol0.symm.trans hcr1))
    · rw [isColorMissing_iff]; intro f hf hfc
      rcases (chainShift_eq_some_iff_of_nodup htake_ne htake_nd).mp hfc with
        ⟨hfnot, hfc'⟩ | ⟨r, hr1, hrf, hcr1⟩
      · have hprev_link := hlink (s₀ + 1) (by omega)
        have hprev_col : ϕ' ((e_i :: P)[s₀ + 1]'(by simp; omega)) = some (cStep (s₀ + 2)) := by
          rw [hcStep_add_two]; exact hcol s₀ (by omega)
        have hfeq := isProperPartialColoring_iff.mp hproper hf hprev_link.inc_right hfc' hprev_col
        have hmem_take : (e_i :: P)[s₀ + 1]'(by simp; omega) ∈ P'.take (s₀ + 3) :=
          List.mem_iff_getElem.mpr
            ⟨s₀ + 1, by rw [htake_len]; omega, by simp [P', List.getElem_take]⟩
        exact hfnot (hfeq ▸ hmem_take)
      · rw [htake_len] at hr1; rw [List.getElem_take] at hrf hcr1; subst hrf
        have hidx : r = s₀ + 2 ∨ r + 1 = s₀ + 2 :=
          (hf.eq_or_eq_of_isLink (hlink r (by omega))).imp
            (fun h ↦ (List.Nodup.getElem_inj_iff hU'_nd).mp h.symm)
            (fun h ↦ (List.Nodup.getElem_inj_iff hU'_nd).mp h.symm)
        obtain rfl : r = s₀ + 1 := by omega
        exact hcStep_ne_succ (s₀ + 1)
          (Option.some.inj ((hcol (s₀ + 1) (by omega)).symm.trans hcr1))
  refine ⟨hmiss, fun r ↦ ?_⟩
  induction r with
  | zero => intro _ _; simpa [P'] using isSafeChain_singleton_iff.mpr hnone0
  | succ r ih =>
    intro hr hloc_all
    have hprev := ih (Nat.le_of_succ_le hr) fun t ht ↦ hloc_all t (Nat.lt_succ_of_lt ht)
    rw [List.take_succ_eq_append_getElem (by rw [hP'_len]; omega)]
    have hnotMem := getElem_notMem_take hP'_nd (by rw [hP'_len]; omega) (le_refl (r + 1))
    have hlast_take : (P'.take (r + 1)).getLast hprev.1.1 = P'[r]'(by rw [hP'_len]; omega) := by
      rw [List.getLast_eq_getElem]
      simp only [List.length_take, hP'_len, List.getElem_take]; congr 1; omega
    refine isSafeChain_append_singleton hprev hnotMem ?_
    rw [hlast_take, isSafeTwoChain_iff]
    have hne_u : U'[r]'(by omega) ≠ U'[r + 2]'(by omega) := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hU'_nd).mp h; omega
    refine ⟨U'[r + 1]'(by omega), U'[r]'(by omega), U'[r + 2]'(by omega), cStep r,
      (hlink r (by omega)).symm, hlink (r + 1) (by omega), hne_u,
      hlast_take ▸ chainShift_getLast ϕ' hprev.1.1, ?_,
      hloc_all r (Nat.lt_succ_self r), hmiss r (Nat.le_of_succ_le hr)⟩
    rw [chainShift_of_notMem ϕ' _ hnotMem]; exact hcol r hr

/-- Strict potential drop when a prefix `P'.take s` of a `Nodup` list `P'` reaches a step whose
colour `γ` exceeds `G.degree z₀ + maxMultiplicityAt G z₀`. -/
theorem potential_chainShift_take_lt [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ' : E(G) → Option ℕ+} {P' : List E(G)} (hP'_nd : P'.Nodup) {s : ℕ} (hs2 : 2 ≤ s)
    (hs_len : s ≤ P'.length) (hsafe_s : IsSafeChain G ϕ' (P'.take s))
    (hψ : IsProperLocalKColoring G k (chainShift ϕ' (P'.take (s - 1))))
    {x₀ y₀ z₀ : α} {γ : ℕ+}
    (hlink_a : G.IsLink (P'[s - 2]'(by omega)).1 x₀ y₀)
    (hlink_b : G.IsLink (P'[s - 1]'(by omega)).1 x₀ z₀)
    (hcol_b : ϕ' (P'[s - 1]'(by omega)) = some γ)
    (hgt : G.degree z₀ + maxMultiplicityAt G z₀ < (γ : ℕ)) :
    potential G k (chainShift ϕ' (P'.take s)) <
      potential G k (chainShift ϕ' (P'.take (s - 1))) := by
  let ψ := chainShift ϕ' (P'.take (s - 1))
  let e_a := P'[s - 2]'(by omega)
  let e_b := P'[s - 1]'(by omega)
  have hdecomp_s1 : P'.take (s - 1) = P'.take (s - 2) ++ [e_a] := by
    conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega]
    exact List.take_succ_eq_append_getElem (by omega)
  have hdecomp_s : P'.take s = P'.take (s - 2) ++ e_a :: [e_b] := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [List.take_succ_eq_append_getElem (by omega), hdecomp_s1,
      List.append_assoc, List.singleton_append]
  have hsafe_ab : IsSafeChain G ψ [e_a, e_b] := by
    have hsplit := (isSafeChain_append_cons (hdecomp_s ▸ hsafe_s)).2
    rwa [← hdecomp_s1] at hsplit
  have hψ_eb : ψ e_b = some γ := by
    change chainShift ϕ' (P'.take (s - 1)) e_b = some γ
    rwa [chainShift_of_notMem ϕ' _ (getElem_notMem_take hP'_nd (by omega) (le_refl (s - 1)))]
  rw [hdecomp_s, chainShift_append_cons, ← hdecomp_s1]
  exact (goodShift_lt_iff hψ hsafe_ab hlink_a hlink_b).mpr ⟨γ, hψ_eb, hgt⟩

end ChainHelpers

/-! ### 4. Safe Fan Chains -/

section FanChains

variable {α β : Type*} {G : Graph α β}

/-- Every vertex index `i < F.length` in a multi-fan `F` at `x` admits a strictly decreasing index
sequence `i = i_0 > i_1 > ... > i_m = 0` whose reversed edge sequence
`[e_{i_m}, ..., e_{i_0}]` is a `ϕ`-safe chain. -/
theorem exists_safeChain_of_isMultiFan [G.Loopless] {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (hϕ : IsProperPartialColoring G ϕ) {e : E(G)} (he : ϕ e = none) {x : α}
    {F : List (E(G) × α)} (hF : IsMultiFan G k ϕ e x F) {i : ℕ} (hi : i < F.length) :
    ∃ (m : ℕ) (idx : Fin (m + 1) → Fin F.length),
      StrictAnti idx ∧ idx 0 = ⟨i, hi⟩ ∧
      idx (Fin.last m) = ⟨0, Nat.zero_lt_of_lt hi⟩ ∧
      IsSafeChain G ϕ (List.ofFn fun r : Fin (m + 1) ↦ (F[(idx r.rev).1]'(idx r.rev).2).1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · refine ⟨0, fun _ ↦ ⟨0, hi⟩, fun _ _ hab ↦ by omega, rfl, rfl, ?_⟩
      simpa [hF.2.2.1 hF.1] using isSafeChain_singleton_iff.mpr he
    · obtain ⟨j, hj, c, hce_i, hsafe_j⟩ := hF.2.2.2.2 i hi hi_pos
      have hj_lt : j < F.length := hj.trans hi
      obtain ⟨m', idx', hanti', h0', hlast', hC'⟩ := ih j hj hj_lt
      let idx : Fin (m' + 2) → Fin F.length := Fin.cons ⟨i, hi⟩ idx'
      have hanti : StrictAnti idx := fun a b hab ↦ by
        cases a using Fin.cases with
        | zero => cases b using Fin.cases with
          | zero => omega
          | succ b' =>
            simp only [idx, Fin.cons_zero, Fin.cons_succ]
            rcases eq_or_lt_of_le (Fin.zero_le b') with rfl | hb'_pos
            · rw [h0']; exact hj
            · exact (hanti' hb'_pos).trans (by rw [h0']; exact hj)
        | succ a' => cases b using Fin.cases with
          | zero => exact absurd hab (Nat.not_lt_zero _)
          | succ b' => exact hanti' (Fin.succ_lt_succ_iff.mp hab)
      let C' := List.ofFn fun r : Fin (m' + 1) ↦ (F[(idx' r.rev).1]'(idx' r.rev).2).1
      have hofFn_eq : (List.ofFn fun r : Fin (m' + 2) ↦ (F[(idx r.rev).1]'(idx r.rev).2).1) =
          C' ++ [(F[i]'hi).1] := by
        rw [List.ofFn_succ', List.concat_eq_append]; congr 1
        · exact congrArg List.ofFn (funext fun r ↦ by simp [idx, Fin.rev_castSucc])
        · simp [idx]
      have hnotMem : (F[i]'hi).1 ∉ C' := by
        intro hmem; rw [List.mem_ofFn] at hmem; obtain ⟨r, hr_eq⟩ := hmem
        have hidx_eq : (idx' r.rev).1 = i := hF.fst_inj (idx' r.rev).2 hi hr_eq
        have hle_j : idx' r.rev ≤ idx' 0 :=
          (eq_or_lt_of_le (Fin.zero_le r.rev)).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hanti' h).le)
        rw [h0'] at hle_j
        have hle_nat : (idx' r.rev).1 ≤ j := hle_j
        omega
      have hlast_C' : C'.getLast hC'.1.1 = (F[j]'hj_lt).1 := by
        rw [List.getLast_eq_getElem]
        simp only [C', List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
        have hrev_last : (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)).rev = 0 := Fin.rev_last m'
        simp [hrev_last, h0']
      obtain ⟨_, hloc_j, hmiss_j⟩ := coe_mem_safeColors_iff.mp hsafe_j
      have hy_ne : (F[j]'hj_lt).2 ≠ (F[i]'hi).2 := fun heq ↦
        hmiss_j (heq ▸ (hF.2.2.2.1 i hi).inc_right) hce_i
      have hmiss_shift : IsColorMissing G (chainShift ϕ C') (F[j]'hj_lt).2 c := by
        rw [isColorMissing_iff]; intro f hf hfc
        rcases (chainShift_eq_some_iff_of_nodup hC'.1.1 (isPhiChain_iff.mp hC'.1).2.1).mp hfc with
          ⟨_, hfc0⟩ | ⟨r, hr1, _, hcr1⟩
        · exact hmiss_j hf hfc0
        · have hinc_r1 : G.Inc (C'[r + 1]'hr1).1 x := by
            simp only [C', List.getElem_ofFn]; exact (hF.2.2.2.1 _ _).inc_left
          exact hnotMem ((isProperPartialColoring_iff.mp hϕ hinc_r1
            (hF.2.2.2.1 i hi).inc_left hcr1 hce_i) ▸ List.getElem_mem hr1)
      refine ⟨m' + 1, idx, hanti, rfl, ?_, ?_⟩
      · change idx (Fin.last m').succ = _; simp [idx, hlast']
      · rw [hofFn_eq]; refine isSafeChain_append_singleton hC' hnotMem ?_
        rw [hlast_C', isSafeTwoChain_iff]
        exact ⟨x, (F[j]'hj_lt).2, (F[i]'hi).2, c, hF.2.2.2.1 j hj_lt, hF.2.2.2.1 i hi, hy_ne,
          hlast_C' ▸ chainShift_getLast ϕ hC'.1.1,
          (chainShift_of_notMem ϕ C' hnotMem).trans hce_i, hloc_j, hmiss_shift⟩

/-- Any safe fan chain extracted from a multi-fan `F` at `x` ending at index `i` has last edge
`(F[i]).1`, all edges incident to `x`, and is a Vizing chain. -/
theorem isVizingChain_of_fanChain [G.Loopless] {k : ℕ} {ϕ : E(G) → Option ℕ+} {e : E(G)}
    {x : α} {F : List (E(G) × α)} (hF : IsMultiFan G k ϕ e x F) {i : ℕ} (hi : i < F.length)
    {m : ℕ} {idx : Fin (m + 1) → Fin F.length} (hidx0 : idx 0 = ⟨i, hi⟩)
    (hC : IsSafeChain G ϕ (List.ofFn fun r : Fin (m + 1) ↦ (F[(idx r.rev).1]'(idx r.rev).2).1)) :
    let C := List.ofFn fun r : Fin (m + 1) ↦ (F[(idx r.rev).1]'(idx r.rev).2).1
    C.getLast hC.1.1 = (F[i]'hi).1 ∧ (∀ f ∈ C, G.Inc f.1 x) ∧ IsVizingChain G ϕ C := by
  intro C
  have hlast : C.getLast hC.1.1 = (F[i]'hi).1 := by
    rw [List.getLast_eq_getElem]
    simp only [C, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
    have hrev : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).rev = 0 := Fin.rev_last m
    simp [hrev, hidx0]
  have hinc_all : ∀ f ∈ C, G.Inc f.1 x := fun f hf ↦ by
    rw [List.mem_ofFn] at hf; obtain ⟨r, rfl⟩ := hf; exact (hF.2.2.2.1 _ _).inc_left
  exact ⟨hlast, hinc_all, (isSafeChain_iff.mp hC).1, C, hC.1.1, x, (F[i]'hi).2, hinc_all,
    hlast ▸ hF.2.2.2.1 i hi, (hF.2.2.2.1 i hi).ne.symm, Or.inl rfl⟩

end FanChains

end Papers.arxiv_2306_04173
