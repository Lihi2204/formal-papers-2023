module
/-
Source paper attribution (adapted work):
Authors: Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Title: "Hypergraphs defined on algebraic structures", arXiv:2303.00546 (v1),
https://arxiv.org/abs/2303.00546v1
Copyright (c) 2023 Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Source paper licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
of CC BY 4.0.
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source
preprint. No endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.Algebra.Module.ZMod
public import Papers.arxiv_2303_00546.Basic

import TauCeti.Algebra.Module.ZMod.Span.Basic

/-!
# Generating Hypergraphs of Semigroups and Groups and Matroid Basis Theorems

This module formalizes Section 5 ("Generating hypergraphs") of Cameron, Lakshmanan, and Ajith
(`arXiv:2303.00546v1`) inside `namespace Papers.arxiv_2303_00546`:

1. **Semigroup generating hypergraphs and finite group bridge**:
   `Papers.arxiv_2303_00546.generatingHypergraph` (inclusion-minimal semigroup generating sets),
   `Papers.arxiv_2303_00546.minimumGeneratingHypergraph` (generating sets of minimum cardinality),
   equivalence between `Subsemigroup.closure` and `Subgroup.closure` on nonempty subsets of finite
   groups, the nontrivial and subsingleton group characterizations, the Klein four-group
   `Multiplicative (ZMod 2 × ZMod 2)`, and non-uniformity on `Multiplicative (ZMod 6)`.
2. **Finite `p`-group matroid basis theorem**: Burnside's coset-lift characterization of minimal
   generating sets modulo `frattini G`
   (`Papers.arxiv_2303_00546.minimal_closure_eq_top_iff_quotient_frattini`), the canonical
   `(ZMod p)`-vector matroid `Papers.arxiv_2303_00546.frattiniVectorMatroid` on `G` via
   `Additive (G ⧸ frattini G)`, identification of its bases with minimal subgroup
   generating sets, and `Papers.arxiv_2303_00546.exists_matroid_generatingHypergraph_of_isPGroup`
   together with the prime-power order form
   `Papers.arxiv_2303_00546.exists_matroid_generatingHypergraph_of_card_eq_prime_pow`.
3. **Symmetric group `S₃` witness**: `Equiv.Perm (Fin 3)` has non-prime-power order `6`, yet its
   generating hypergraph consists of all `2`-element subsets of non-identity permutations other
   than `{σ | orderOf σ = 3}` and arises as the basis hypergraph of a `(ZMod 3)`-vector matroid.
4. **Basis-exchange counterexample on `ℤ₆ × ℤ₆`**: on `Multiplicative (ZMod 6 × ZMod 6)`, neither
   `Papers.arxiv_2303_00546.generatingHypergraph` nor
   `Papers.arxiv_2303_00546.minimumGeneratingHypergraph` is the basis hypergraph of a matroid.

## Main declarations

- `Papers.arxiv_2303_00546.generatingHypergraph`,
  `Papers.arxiv_2303_00546.minimumGeneratingHypergraph`
- `Papers.arxiv_2303_00546.subsemigroup_closure_eq_top_iff_subgroup_closure_eq_top`,
  `Papers.arxiv_2303_00546.mem_generatingHypergraph_iff_minimal_closure`,
  `Papers.arxiv_2303_00546.generatingHypergraph_edgeSet_of_subsingleton`,
  `Papers.arxiv_2303_00546.mem_generatingHypergraph_kleinFour_iff`,
  `Papers.arxiv_2303_00546.not_isUniform_generatingHypergraph_zmod_six`
- `Papers.arxiv_2303_00546.minimal_closure_eq_top_iff_quotient_frattini`,
  `Papers.arxiv_2303_00546.quotientFrattiniModule`,
  `Papers.arxiv_2303_00546.frattiniVectorMatroid`,
  `Papers.arxiv_2303_00546.frattiniVectorMatroid_isBase_iff`,
  `Papers.arxiv_2303_00546.exists_matroid_generatingHypergraph_of_isPGroup`,
  `Papers.arxiv_2303_00546.exists_matroid_generatingHypergraph_of_card_eq_prime_pow`
- `Papers.arxiv_2303_00546.not_isPrimePow_natCard_perm_fin_three`,
  `Papers.arxiv_2303_00546.mem_generatingHypergraph_perm_fin_three_iff`,
  `Papers.arxiv_2303_00546.exists_matroid_generatingHypergraph_perm_fin_three`
- `Papers.arxiv_2303_00546.not_mem_closure_zmod_six_prod_exchange`,
  `Papers.arxiv_2303_00546.not_exists_matroid_generatingHypergraph_zmod_six_prod`,
  `Papers.arxiv_2303_00546.not_exists_matroid_minimumGeneratingHypergraph_zmod_six_prod`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 5, Definition (line 393): `Papers.arxiv_2303_00546.generatingHypergraph`,
    `Papers.arxiv_2303_00546.subsemigroup_closure_eq_top_iff_subgroup_closure_eq_top`,
    `Papers.arxiv_2303_00546.mem_generatingHypergraph_iff_minimal_closure`,
    `Papers.arxiv_2303_00546.generatingHypergraph_edgeSet_of_subsingleton`.
  - Section 5, Klein `4`-group & non-uniformity (lines 404–416):
    `Papers.arxiv_2303_00546.mem_generatingHypergraph_kleinFour_iff`,
    `Papers.arxiv_2303_00546.not_isUniform_generatingHypergraph_zmod_six`.
  - Section 5, Prime-power order theorem & proof (lines 419–439):
    `Papers.arxiv_2303_00546.minimal_closure_eq_top_iff_quotient_frattini`,
    `Papers.arxiv_2303_00546.quotientFrattiniModule`,
    `Papers.arxiv_2303_00546.frattiniVectorMatroid`,
    `Papers.arxiv_2303_00546.frattiniVectorMatroid_isBase_iff`,
    `Papers.arxiv_2303_00546.exists_matroid_generatingHypergraph_of_isPGroup`,
    `Papers.arxiv_2303_00546.exists_matroid_generatingHypergraph_of_card_eq_prime_pow`.
  - Section 5, `S₃` example (lines 442–450):
    `Papers.arxiv_2303_00546.not_isPrimePow_natCard_perm_fin_three`,
    `Papers.arxiv_2303_00546.mem_generatingHypergraph_perm_fin_three_iff`,
    `Papers.arxiv_2303_00546.exists_matroid_generatingHypergraph_perm_fin_three`.
  - Section 5, Minimum generating sets & `ℤ₆ × ℤ₆` example (lines 453–463):
    `Papers.arxiv_2303_00546.minimumGeneratingHypergraph`,
    `Papers.arxiv_2303_00546.not_mem_closure_zmod_six_prod_exchange`,
    `Papers.arxiv_2303_00546.not_exists_matroid_generatingHypergraph_zmod_six_prod`,
    `Papers.arxiv_2303_00546.not_exists_matroid_minimumGeneratingHypergraph_zmod_six_prod`.

## Formalization Notes

None in Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2303_00546

open scoped Hypergraph

/-! ### 1. Semigroup Generating Hypergraphs and Minimum Generating Hypergraphs -/

section GeneratingHypergraph

variable {S : Type*} [Semigroup S]

variable (S) in
/-- The *generating hypergraph* $\mathrm{Gen}_H(S)$ of a semigroup `S`: vertex set `Set.univ` and
hyperedges given by inclusion-minimal subsets `E ⊆ S` satisfying `Subsemigroup.closure E = ⊤`. -/
def generatingHypergraph : Hypergraph S where
  vertexSet := Set.univ
  edgeSet := {E : Set S | Minimal (fun s : Set S ↦ Subsemigroup.closure s = ⊤) E}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

variable (S) in
lemma generatingHypergraph_def :
    generatingHypergraph S =
      ⟨Set.univ, {E : Set S | Minimal (fun s : Set S ↦ Subsemigroup.closure s = ⊤) E},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem generatingHypergraph_vertexSet : V(generatingHypergraph S) = Set.univ := rfl

/-- The hyperedge set of `Papers.arxiv_2303_00546.generatingHypergraph S` consists of
inclusion-minimal generating subsets of `S`. -/
theorem generatingHypergraph_edgeSet :
    E(generatingHypergraph S) =
      {E : Set S | Minimal (fun s : Set S ↦ Subsemigroup.closure s = ⊤) E} := rfl

@[simp, grind =]
theorem mem_generatingHypergraph_edgeSet_iff {E : Set S} :
    E ∈ E(generatingHypergraph S) ↔
      Minimal (fun s : Set S ↦ Subsemigroup.closure s = ⊤) E := Iff.rfl

/-- Explicit proper-subset formulation of membership in
`E(Papers.arxiv_2303_00546.generatingHypergraph S)`: `E` generates `S` and no proper subset
`s ⊂ E` generates `S`. -/
theorem mem_generatingHypergraph_iff_closure_eq_top_and_forall_ssubset {E : Set S} :
    E ∈ E(generatingHypergraph S) ↔
      Subsemigroup.closure E = ⊤ ∧ ∀ s ⊂ E, Subsemigroup.closure s ≠ ⊤ := by
  rw [mem_generatingHypergraph_edgeSet_iff, Minimal]
  refine and_congr_right fun _ ↦ ⟨fun hmin s hs hcl ↦ hs.2 (hmin hcl hs.1), fun h s hcl hsE ↦ ?_⟩
  by_contra hEs
  exact h s ⟨hsE, hEs⟩ hcl

/-- On any nonempty semigroup `S`, every hyperedge of
`Papers.arxiv_2303_00546.generatingHypergraph S` is nonempty. -/
theorem generatingHypergraph_hasNonemptyEdges [Nonempty S] :
    (generatingHypergraph S).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_iff_empty_notMem, mem_generatingHypergraph_edgeSet_iff]
  rintro ⟨hemp, -⟩
  rw [Subsemigroup.closure_empty] at hemp
  obtain ⟨x⟩ := ‹Nonempty S›
  have hx : x ∈ (⊤ : Subsemigroup S) := Subsemigroup.mem_top x
  rw [← hemp] at hx
  exact hx

end GeneratingHypergraph

section MinimumGeneratingHypergraph

/-- Every generating subset `s` of a finite semigroup `S` contains a hyperedge of
`Papers.arxiv_2303_00546.generatingHypergraph S`. -/
theorem exists_mem_generatingHypergraph_subset {S : Type*} [Semigroup S] [Finite S]
    {s : Set S} (hs : Subsemigroup.closure s = ⊤) :
    ∃ E ∈ E(generatingHypergraph S), E ⊆ s := by
  obtain ⟨E, ⟨hEcl, hEs⟩, hmin⟩ :=
    (InvImage.wf Set.ncard Nat.lt_wfRel.wf).has_min
      {t : Set S | Subsemigroup.closure t = ⊤ ∧ t ⊆ s} ⟨s, hs, Set.Subset.rfl⟩
  refine ⟨E, ⟨hEcl, fun t ht htE ↦ ?_⟩, hEs⟩
  by_contra hEt
  exact hmin t ⟨ht, htE.trans hEs⟩ (Set.ncard_lt_ncard ⟨htE, hEt⟩ (Set.toFinite E))

/-- For any finite semigroup `S`, `E(Papers.arxiv_2303_00546.generatingHypergraph S)` is
nonempty. -/
theorem generatingHypergraph_edgeSet_nonempty (S : Type*) [Semigroup S] [Finite S] :
    E(generatingHypergraph S).Nonempty := by
  have huniv : Subsemigroup.closure (Set.univ : Set S) = ⊤ :=
    top_unique fun x _ ↦ Subsemigroup.subset_closure (Set.mem_univ x)
  obtain ⟨E, hE, -⟩ := exists_mem_generatingHypergraph_subset huniv
  exact ⟨E, hE⟩

/-- The *minimum-size generating hypergraph* of a semigroup `S`: vertex set `Set.univ` and
hyperedges given by generating subsets `E ⊆ S` of minimum extended cardinality (`Set.encard`)
among all generating sets of `S`. -/
def minimumGeneratingHypergraph (S : Type*) [Semigroup S] : Hypergraph S where
  vertexSet := Set.univ
  edgeSet := {E : Set S |
    Subsemigroup.closure E = ⊤ ∧ ∀ F : Set S, Subsemigroup.closure F = ⊤ → E.encard ≤ F.encard}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma minimumGeneratingHypergraph_def (S : Type*) [Semigroup S] :
    minimumGeneratingHypergraph S =
      ⟨Set.univ,
        {E : Set S | Subsemigroup.closure E = ⊤ ∧
          ∀ F : Set S, Subsemigroup.closure F = ⊤ → E.encard ≤ F.encard},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem minimumGeneratingHypergraph_vertexSet {S : Type*} [Semigroup S] :
    V(minimumGeneratingHypergraph S) = Set.univ := rfl

/-- The hyperedge set of `Papers.arxiv_2303_00546.minimumGeneratingHypergraph S` consists of
generating subsets of minimum extended cardinality. -/
theorem minimumGeneratingHypergraph_edgeSet {S : Type*} [Semigroup S] :
    E(minimumGeneratingHypergraph S) =
      {E : Set S | Subsemigroup.closure E = ⊤ ∧
        ∀ F : Set S, Subsemigroup.closure F = ⊤ → E.encard ≤ F.encard} := rfl

@[simp, grind =]
theorem mem_minimumGeneratingHypergraph_edgeSet_iff {S : Type*} [Semigroup S]
    {E : Set S} :
    E ∈ E(minimumGeneratingHypergraph S) ↔
      Subsemigroup.closure E = ⊤ ∧
        ∀ F : Set S, Subsemigroup.closure F = ⊤ → E.encard ≤ F.encard := Iff.rfl

/-- For a finite semigroup `S`, `E ∈ E(minimumGeneratingHypergraph S)` holds if and only if `E`
is a generating subset of minimum `Set.ncard` cardinality. -/
theorem mem_minimumGeneratingHypergraph_edgeSet_iff_ncard {S : Type*} [Semigroup S] [Finite S]
    {E : Set S} :
    E ∈ E(minimumGeneratingHypergraph S) ↔
      Subsemigroup.closure E = ⊤ ∧
        ∀ F : Set S, Subsemigroup.closure F = ⊤ → E.ncard ≤ F.ncard := by
  simp only [mem_minimumGeneratingHypergraph_edgeSet_iff,
    (Set.toFinite E).encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card E]
  refine and_congr_right fun _ ↦ forall₂_congr fun F _ ↦ ?_
  rw [(Set.toFinite F).encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card F, Nat.cast_le]

/-- Every minimum-size generating set of a semigroup `S` is an inclusion-minimal generating
set, so `E(minimumGeneratingHypergraph S) ⊆ E(generatingHypergraph S)`. -/
theorem minimumGeneratingHypergraph_edgeSet_subset {S : Type*} [Semigroup S] [Finite S] :
    E(minimumGeneratingHypergraph S) ⊆ E(generatingHypergraph S) := by
  intro E hE
  rw [mem_minimumGeneratingHypergraph_edgeSet_iff_ncard] at hE
  refine ⟨hE.1, fun F hF hFE ↦ ?_⟩
  exact (Set.eq_of_subset_of_ncard_le hFE (hE.2 F hF) (Set.toFinite E)).symm.subset

/-- Every finite semigroup admits at least one minimum-size generating set. -/
theorem minimumGeneratingHypergraph_edgeSet_nonempty (S : Type*) [Semigroup S] [Finite S] :
    E(minimumGeneratingHypergraph S).Nonempty := by
  have huniv : Subsemigroup.closure (Set.univ : Set S) = ⊤ :=
    top_unique fun x _ ↦ Subsemigroup.subset_closure (Set.mem_univ x)
  obtain ⟨E, hE, hmin⟩ :=
    (InvImage.wf Set.ncard Nat.lt_wfRel.wf).has_min
      {F : Set S | Subsemigroup.closure F = ⊤} ⟨Set.univ, huniv⟩
  refine ⟨E, (mem_minimumGeneratingHypergraph_edgeSet_iff_ncard).mpr ⟨hE, fun F hF ↦ ?_⟩⟩
  by_contra! hlt
  exact hmin F hF hlt

end MinimumGeneratingHypergraph

/-! ### 2. Finite Group Generating Bridge, Klein `4`-Group, and Non-Uniformity -/

section FiniteGroupBridge

private lemma subsemigroup_pow_mem {G : Type*} [Group G] {U : Subsemigroup G} {u : G}
    (hu : u ∈ U) : ∀ {n : ℕ}, n ≠ 0 → u ^ n ∈ U
  | 0, hn => (hn rfl).elim
  | 1, _ => by simpa using hu
  | n + 2, _ => by rw [pow_succ]; exact U.mul_mem (subsemigroup_pow_mem hu (Nat.succ_ne_zero n)) hu

/-- For any nonempty subset `s` of a finite group `G`, `s` generates `G` as a subsemigroup if and
only if `s` generates `G` as a subgroup. -/
theorem subsemigroup_closure_eq_top_iff_subgroup_closure_eq_top {G : Type*} [Group G] [Finite G]
    {s : Set G} (hs : s.Nonempty) :
    Subsemigroup.closure s = ⊤ ↔ Subgroup.closure s = ⊤ := by
  refine ⟨fun h ↦ top_unique fun g _ ↦ ?_, fun h ↦ top_unique fun g _ ↦ ?_⟩
  · have hle : Subsemigroup.closure s ≤ (Subgroup.closure s).toSubsemigroup :=
      Subsemigroup.closure_le.mpr Subgroup.subset_closure
    exact hle (h.symm ▸ Subsemigroup.mem_top g)
  · obtain ⟨x₀, hx₀⟩ := hs
    let U := Subsemigroup.closure s
    have hx₀U : x₀ ∈ U := Subsemigroup.subset_closure hx₀
    have hpos : ∀ u : G, 0 < orderOf u := fun u ↦ (isOfFinOrder_of_finite u).orderOf_pos
    have hone : (1 : G) ∈ U := by
      rw [← pow_orderOf_eq_one x₀]
      exact subsemigroup_pow_mem hx₀U (hpos x₀).ne'
    have hinv : ∀ {u : G}, u ∈ U → u⁻¹ ∈ U := by
      intro u hu
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hpos u)) with h1 | hgt
      · have hu1 : u = 1 := orderOf_eq_one_iff.mp h1.symm
        simpa [hu1] using hone
      · have hmul : u * u ^ (orderOf u - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
        rw [inv_eq_of_mul_eq_one_right hmul]
        exact subsemigroup_pow_mem hu (by omega)
    let H : Subgroup G :=
      { carrier := U
        mul_mem' := U.mul_mem
        one_mem' := hone
        inv_mem' := hinv }
    have htop : (⊤ : Subgroup G) ≤ H := h ▸ (Subgroup.closure_le H).mpr Subsemigroup.subset_closure
    exact htop (Subgroup.mem_top g)

/-- In any nontrivial finite group `G`, `Subsemigroup.closure s = ⊤` agrees with
`Subgroup.closure s = ⊤` for all subsets `s : Set G` (including `s = ∅`). -/
theorem subsemigroup_closure_eq_top_iff_of_nontrivial {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {s : Set G} :
    Subsemigroup.closure s = ⊤ ↔ Subgroup.closure s = ⊤ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [Subsemigroup.closure_empty] at h
      have h1 : (1 : G) ∈ (⊤ : Subsemigroup G) := Subsemigroup.mem_top 1
      rw [← h] at h1
      exact False.elim h1
    · rw [Subgroup.closure_empty] at h
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have hg' : g ∈ (⊤ : Subgroup G) := Subgroup.mem_top g
      rw [← h] at hg'
      exact False.elim (hg (Subgroup.mem_bot.mp hg'))
  · exact subsemigroup_closure_eq_top_iff_subgroup_closure_eq_top hs

/-- In a nontrivial finite group `G`, the hyperedges of
`Papers.arxiv_2303_00546.generatingHypergraph G` are precisely the inclusion-minimal subgroup
generating sets of `G`. -/
theorem mem_generatingHypergraph_iff_minimal_closure {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {E : Set G} :
    E ∈ E(generatingHypergraph G) ↔
      Minimal (fun s : Set G ↦ Subgroup.closure s = ⊤) E := by
  simp_rw [mem_generatingHypergraph_edgeSet_iff,
    subsemigroup_closure_eq_top_iff_of_nontrivial]

/-- In a nontrivial finite group `G`, the hyperedges of
`Papers.arxiv_2303_00546.minimumGeneratingHypergraph G` are the subgroup generating sets of
minimum cardinality. -/
theorem mem_minimumGeneratingHypergraph_iff_closure {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {E : Set G} :
    E ∈ E(minimumGeneratingHypergraph G) ↔
      Subgroup.closure E = ⊤ ∧
        ∀ F : Set G, Subgroup.closure F = ⊤ → E.ncard ≤ F.ncard := by
  simp_rw [mem_minimumGeneratingHypergraph_edgeSet_iff_ncard,
    subsemigroup_closure_eq_top_iff_of_nontrivial]

/-- For a subsingleton group `G`, `Set.univ` (`= {1}`) is the unique minimal semigroup generating
set of `G`, since `Subsemigroup.closure ∅ = ⊥` has empty carrier. -/
theorem generatingHypergraph_edgeSet_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    E(generatingHypergraph G) = {Set.univ} := by
  ext E
  rw [mem_generatingHypergraph_edgeSet_iff, Set.mem_singleton_iff]
  have huniv : Subsemigroup.closure (Set.univ : Set G) = ⊤ :=
    top_unique fun x _ ↦ Subsemigroup.subset_closure (Set.mem_univ x)
  have hnot_empty : Subsemigroup.closure (∅ : Set G) ≠ ⊤ := fun h ↦ by
    rw [Subsemigroup.closure_empty] at h
    have h1 : (1 : G) ∈ (⊤ : Subsemigroup G) := Subsemigroup.mem_top 1
    rw [← h] at h1
    exact h1
  have heq_univ : ∀ {s : Set G}, Subsemigroup.closure s = ⊤ → s = Set.univ := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact (hnot_empty hs).elim
    · exact Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
  exact ⟨fun h ↦ heq_univ h.prop,
    fun hE ↦ hE ▸ ⟨huniv, fun s hs _ ↦ (heq_univ hs).symm.subset⟩⟩

private lemma closure_sdiff_singleton_one {G : Type*} [Group G] (E : Set G) :
    Subgroup.closure (E \ {1}) = Subgroup.closure E := by
  refine le_antisymm (Subgroup.closure_mono Set.sdiff_subset)
    ((Subgroup.closure_le _).mpr fun x hx ↦ ?_)
  by_cases hx1 : x = 1
  · subst hx1; exact one_mem _
  · exact Subgroup.subset_closure ⟨hx, hx1⟩

private lemma one_notMem_of_minimal_closure {G : Type*} [Group G] {E : Set G}
    (hE : Minimal (fun s : Set G ↦ Subgroup.closure s = ⊤) E) : (1 : G) ∉ E := by
  intro h1
  have hcl : Subgroup.closure (E \ {1}) = ⊤ := (closure_sdiff_singleton_one E).trans hE.prop
  exact (hE.2 hcl Set.sdiff_subset h1).2 rfl

/-- **Generating Hypergraph of the Klein Four-Group**: on `Multiplicative (ZMod 2 × ZMod 2)`, the
hyperedges of `Papers.arxiv_2303_00546.generatingHypergraph` are precisely the `2`-element
subsets not containing the identity `1`. -/
theorem mem_generatingHypergraph_kleinFour_iff
    {E : Set (Multiplicative (ZMod 2 × ZMod 2))} :
    E ∈ E(generatingHypergraph (Multiplicative (ZMod 2 × ZMod 2))) ↔
      E.ncard = 2 ∧ (1 : Multiplicative (ZMod 2 × ZMod 2)) ∉ E := by
  let K4 := Multiplicative (ZMod 2 × ZMod 2)
  have : Nontrivial K4 := ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  have hspan_k4 : ∀ a b x : K4, a ≠ b → a ≠ 1 → b ≠ 1 →
      x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by decide
  have hle1 : ∀ {s : Set K4}, s.ncard ≤ 1 → Subgroup.closure s ≠ ⊤ := by
    intro s hs htop
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
    · rw [(Set.ncard_eq_zero (s := s)).mp h0, Subgroup.closure_empty] at htop
      obtain ⟨g, hg⟩ := exists_ne (1 : K4)
      have hg' : g ∈ (⊤ : Subgroup K4) := Subgroup.mem_top g
      rw [← htop] at hg'
      exact hg (Subgroup.mem_bot.mp hg')
    · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
      rw [← Subgroup.zpowers_eq_closure] at htop
      have hcard : Nat.card (Subgroup.zpowers x) = Nat.card (⊤ : Subgroup K4) := by rw [htop]
      rw [Nat.card_zpowers, Subgroup.card_top,
        show Nat.card K4 = 4 by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]] at hcard
      have hsq : ∀ y : K4, y ^ 2 = 1 := by decide
      have hle2 : orderOf x ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (hsq x))
      omega
  rw [mem_generatingHypergraph_iff_minimal_closure]
  refine ⟨fun hE ↦ ⟨?_, one_notMem_of_minimal_closure hE⟩, fun ⟨hcard2, h1⟩ ↦ ?_⟩
  · classical
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let S := (Set.toFinite E).toFinset
    have hcoe : (S : Set K4) = E := Set.Finite.coe_toFinset _
    have hminS : Minimal (fun T : Finset K4 ↦ Subgroup.closure (T : Set K4) = ⊤) S := by
      refine ⟨by dsimp only; rw [hcoe]; exact hE.prop, fun T hT hTS ↦ ?_⟩
      exact Finset.coe_subset.mp (hcoe ▸ hE.2 hT ((Finset.coe_subset.mpr hTS).trans hcoe.subset))
    rw [Set.ncard_eq_toFinset_card E,
      isPGroup_two_multiplicative_zmod_two_prod.card_eq_rank_of_minimal_closure_eq_top hminS,
      rank_multiplicative_zmod_two_prod]
  · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard2
    have ha1 : a ≠ 1 := fun h ↦ h1 (h ▸ Set.mem_insert a {b})
    have hb1 : b ≠ 1 := fun h ↦ h1 (h ▸ Set.mem_insert_of_mem a rfl)
    have hcl : Subgroup.closure ({a, b} : Set K4) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      rcases hspan_k4 a b x hab ha1 hb1 with hx | hx | hx | hx <;> rw [hx]
      · exact one_mem _
      · exact Subgroup.subset_closure (Set.mem_insert a {b})
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)
      · exact mul_mem (Subgroup.subset_closure (Set.mem_insert a {b}))
          (Subgroup.subset_closure (Set.mem_insert_of_mem a rfl))
    refine ⟨hcl, fun s hs hsE ↦ ?_⟩
    by_contra hEs
    have hlt : s.ncard < ({a, b} : Set K4).ncard :=
      Set.ncard_lt_ncard ⟨hsE, hEs⟩ (Set.toFinite _)
    rw [Set.ncard_pair hab] at hlt
    exact hle1 (by omega) hs

/-- **Non-Uniformity of Generating Hypergraphs in General**: on the cyclic group
`Multiplicative (ZMod 6)`, `{ofAdd 1}` (cardinality `1`) and `{ofAdd 2, ofAdd 3}` (cardinality `2`)
are both hyperedges of `Papers.arxiv_2303_00546.generatingHypergraph`, so
`Papers.arxiv_2303_00546.generatingHypergraph` is not `r`-uniform for any `r : ℕ`. -/
theorem not_isUniform_generatingHypergraph_zmod_six (r : ℕ) :
    ¬ (generatingHypergraph (Multiplicative (ZMod 6))).IsUniform r := by
  let C6 := Multiplicative (ZMod 6)
  have : Nontrivial C6 := ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hpow1 : ∀ x : C6, (Multiplicative.ofAdd (1 : ZMod 6)) ^ x.toAdd.val = x := by decide
  let E₁ : Set C6 := {Multiplicative.ofAdd 1}
  let E₂ : Set C6 := {Multiplicative.ofAdd 2, Multiplicative.ofAdd 3}
  have hE₁ : E₁ ∈ E(generatingHypergraph C6) := by
    rw [mem_generatingHypergraph_iff_minimal_closure]
    refine ⟨(Subgroup.eq_top_iff' _).mpr fun x ↦ ?_, fun s hs hsE ↦ ?_⟩
    · rw [← Subgroup.zpowers_eq_closure]
      exact ⟨x.toAdd.val, hpow1 x⟩
    · rcases Set.subset_singleton_iff_eq.mp hsE with rfl | rfl
      · rw [Subgroup.closure_empty] at hs
        have hmem : Multiplicative.ofAdd (1 : ZMod 6) ∈ (⊤ : Subgroup C6) := Subgroup.mem_top _
        rw [← hs] at hmem
        exact False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 6) ≠ 1)
          (Subgroup.mem_bot.mp hmem))
      · exact Set.Subset.rfl
  have hE₂ : E₂ ∈ E(generatingHypergraph C6) := by
    rw [mem_generatingHypergraph_iff_minimal_closure]
    have hcl : Subgroup.closure E₂ = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      have h1 : Multiplicative.ofAdd (1 : ZMod 6) ∈ Subgroup.closure E₂ := by
        have h3 : Multiplicative.ofAdd (3 : ZMod 6) ∈ Subgroup.closure E₂ :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        have h2 : Multiplicative.ofAdd (2 : ZMod 6) ∈ Subgroup.closure E₂ :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have heq : Multiplicative.ofAdd (3 : ZMod 6) * (Multiplicative.ofAdd 2)⁻¹ =
            Multiplicative.ofAdd 1 := by decide
        exact heq ▸ mul_mem h3 (inv_mem h2)
      exact hpow1 x ▸ pow_mem h1 _
    refine ⟨hcl, fun s hs hsE ↦ ?_⟩
    by_contra hEs
    have hlt : s.ncard < E₂.ncard := Set.ncard_lt_ncard ⟨hsE, hEs⟩ (Set.toFinite _)
    rw [Set.ncard_pair (by decide)] at hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
    · rw [(Set.ncard_eq_zero (s := s)).mp h0, Subgroup.closure_empty] at hs
      have hmem : Multiplicative.ofAdd (1 : ZMod 6) ∈ (⊤ : Subgroup C6) := Subgroup.mem_top _
      rw [← hs] at hmem
      exact (by decide : Multiplicative.ofAdd (1 : ZMod 6) ≠ 1) (Subgroup.mem_bot.mp hmem)
    · obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp h1
      have hy : y = Multiplicative.ofAdd 2 ∨ y = Multiplicative.ofAdd 3 := by
        simpa [E₂] using hsE (Set.mem_singleton y)
      rw [← Subgroup.zpowers_eq_closure] at hs
      have hcard : Nat.card (Subgroup.zpowers y) = Nat.card (⊤ : Subgroup C6) := by rw [hs]
      rw [Nat.card_zpowers, Subgroup.card_top,
        show Nat.card C6 = 6 by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]] at hcard
      rcases hy with rfl | rfl
      · have hle := Nat.le_of_dvd (by decide)
          (orderOf_dvd_of_pow_eq_one (by decide : (Multiplicative.ofAdd (2 : ZMod 6)) ^ 3 = 1))
        omega
      · have hle := Nat.le_of_dvd (by decide)
          (orderOf_dvd_of_pow_eq_one (by decide : (Multiplicative.ofAdd (3 : ZMod 6)) ^ 2 = 1))
        omega
  intro hunif
  have hr1 : E₁.ncard = r := hunif.ncard_eq hE₁
  have hr2 : E₂.ncard = r := hunif.ncard_eq hE₂
  rw [Set.ncard_singleton] at hr1
  rw [Set.ncard_pair (by decide)] at hr2
  omega

end FiniteGroupBridge

/-! ### 3. Finite `p`-Group Matroid Basis Theorem -/

section FrattiniVectorMatroid

/-- **Burnside's Coset-Lift Characterization of Minimal Generating Sets**: when `Subgroup G` is
coatomic (in particular when `G` is finite), a subset `S ⊆ G` is a minimal generating set of `G` if
and only if `QuotientGroup.mk' (frattini G)` is injective on `S` and maps `S` onto a
minimal generating set of `G ⧸ frattini G`. -/
theorem minimal_closure_eq_top_iff_quotient_frattini {G : Type*} [Group G]
    [IsCoatomic (Subgroup G)] {S : Set G} :
    Minimal (fun E : Set G ↦ Subgroup.closure E = ⊤) S ↔
      Set.InjOn (QuotientGroup.mk' (frattini G)) S ∧
        Minimal (fun T : Set (G ⧸ frattini G) ↦ Subgroup.closure T = ⊤)
          (QuotientGroup.mk' (frattini G) '' S) := by
  let π := QuotientGroup.mk' (frattini G)
  constructor
  · intro hS
    have hinj : Set.InjOn π S := by
      intro x hx y hy hxy
      by_contra hne
      have himg : π '' (S \ {y}) = π '' S := by
        ext q
        simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun ⟨z, ⟨hzS, _⟩, hzq⟩ ↦ ⟨z, hzS, hzq⟩, fun ⟨z, hzS, hzq⟩ ↦ ?_⟩
        by_cases hzy : z = y
        · subst hzy
          exact ⟨x, ⟨hx, hne⟩, hxy.trans hzq⟩
        · exact ⟨z, ⟨hzS, hzy⟩, hzq⟩
      have hcl : Subgroup.closure (S \ {y}) = ⊤ :=
        (Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mpr
          (himg.symm ▸ (Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mp hS.prop)
      exact (hS.2 hcl Set.sdiff_subset hy).2 rfl
    refine ⟨hinj, (Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mp hS.prop,
      fun T hT hTS ↦ ?_⟩
    let S' : Set G := S ∩ π ⁻¹' T
    have himg' : π '' S' = T := by
      ext q
      simp only [S', Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun ⟨z, ⟨_, hzT⟩, hzq⟩ ↦ hzq ▸ hzT, fun hqT ↦ ?_⟩
      obtain ⟨z, hzS, rfl⟩ := hTS hqT
      exact ⟨z, ⟨hzS, hqT⟩, rfl⟩
    have hclS' : Subgroup.closure S' = ⊤ :=
      (Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mpr (himg' ▸ hT)
    have hSS' : S ⊆ S' := hS.2 hclS' Set.inter_subset_left
    rintro _ ⟨z, hzS, rfl⟩
    exact (hSS' hzS).2
  · rintro ⟨hinj, hmin⟩
    refine ⟨(Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mpr hmin.prop,
      fun E hE hES ↦ ?_⟩
    have hπE : Subgroup.closure (π '' E) = ⊤ :=
      (Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mp hE
    have himg_sub : π '' S ⊆ π '' E := hmin.2 hπE (Set.image_mono hES)
    intro x hxS
    obtain ⟨y, hyE, hyx⟩ := himg_sub (Set.mem_image_of_mem π hxS)
    exact hinj (hES hyE) hxS hyx ▸ hyE

open scoped IsMulCommutative

private lemma vectorMatroid_isBase_iff_minimal_span_eq_top {α K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {v : α → V} (hspan : Submodule.span K (v '' Set.univ) = ⊤)
    {B : Set α} :
    (Matroid.vectorMatroid K v Set.univ).IsBase B ↔
      Minimal (fun E : Set α ↦ Submodule.span K (v '' E) = ⊤) B := by
  constructor
  · intro hB
    have hBspan : Submodule.span K (v '' B) = ⊤ := by
      refine top_unique (hspan ▸ Submodule.span_le.mpr ?_)
      rintro _ ⟨x, -, rfl⟩
      have hxcl : x ∈ (Matroid.vectorMatroid K v Set.univ).closure B := by
        rw [hB.closure_eq, Matroid.vectorMatroid_ground]
        exact Set.mem_univ x
      rw [Matroid.mem_vectorMatroid_closure_iff, Set.inter_univ] at hxcl
      exact hxcl.2
    refine ⟨hBspan, fun E hE hEB x hxB ↦ ?_⟩
    by_contra hxE
    have hsub : E ⊆ B \ {x} := fun z hz ↦ ⟨hEB hz, fun hzx ↦ hxE (hzx ▸ hz)⟩
    have hvx : v x ∈ Submodule.span K (v '' (B \ {x})) :=
      Submodule.span_mono (Set.image_mono hsub) (hE.symm ▸ Submodule.mem_top)
    exact (linearIndepOn_iff_notMem_span.mp hB.indep.2 x hxB) hvx
  · intro hmin
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨⟨Set.subset_univ B, linearIndepOn_iff_notMem_span.mpr fun x hxB hvx ↦ ?_⟩,
      fun I hI hBI x hxI ↦ ?_⟩
    · have himg : v '' B ⊆ Submodule.span K (v '' (B \ {x})) := by
        rintro _ ⟨y, hyB, rfl⟩
        by_cases hyx : y = x
        · exact hyx ▸ hvx
        · exact Submodule.subset_span (Set.mem_image_of_mem v ⟨hyB, hyx⟩)
      have htop : Submodule.span K (v '' (B \ {x})) = ⊤ :=
        top_unique (hmin.prop ▸ Submodule.span_le.mpr himg)
      exact (hmin.2 htop Set.sdiff_subset hxB).2 rfl
    · by_contra hxB
      have hsub : B ⊆ I \ {x} := fun z hz ↦ ⟨hBI hz, fun hzx ↦ hxB (hzx ▸ hz)⟩
      have hvx : v x ∈ Submodule.span K (v '' (I \ {x})) :=
        Submodule.span_mono (Set.image_mono hsub) (hmin.prop.symm ▸ Submodule.mem_top)
      exact (linearIndepOn_iff_notMem_span.mp hI.2 x hxI) hvx

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- The canonical `Module (ZMod p)` structure on `Additive (G ⧸ frattini G)` for a finite
`p`-group `G` (`p` prime), viewing the elementary abelian `p`-quotient `G ⧸ frattini G`
as an `𝔽_p`-vector space. -/
@[instance_reducible]
def quotientFrattiniModule (hG : IsPGroup p G) :
    have _ : IsMulCommutative (G ⧸ frattini G) := hG.isMulCommutative_quotient_frattini
    Module (ZMod p) (Additive (G ⧸ frattini G)) :=
  have _ : IsMulCommutative (G ⧸ frattini G) := hG.isMulCommutative_quotient_frattini
  AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hG.quotient_frattini_pow_eq_one, ofMul_one]

/-- The canonical `(ZMod p)`-vector matroid on a finite `p`-group `G` induced by the Frattini
quotient projection `G → G ⧸ frattini G`, viewing `Additive (G ⧸ frattini G)`
as an `𝔽_p`-vector space via `Papers.arxiv_2303_00546.quotientFrattiniModule`. Each element of
`G ⧸ frattini G` is represented by `|frattini G|` parallel elements in `G`
(and the identity coset `frattini G` consists of loops). -/
noncomputable def frattiniVectorMatroid (hG : IsPGroup p G) : Matroid G :=
  have _ : IsMulCommutative (G ⧸ frattini G) := hG.isMulCommutative_quotient_frattini
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := quotientFrattiniModule hG
  Matroid.vectorMatroid (ZMod p)
    (fun g : G ↦ Additive.ofMul (QuotientGroup.mk' (frattini G) g)) Set.univ

lemma frattiniVectorMatroid_def (hG : IsPGroup p G) :
    frattiniVectorMatroid hG =
      (have _ : IsMulCommutative (G ⧸ frattini G) := hG.isMulCommutative_quotient_frattini
      let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := quotientFrattiniModule hG
      Matroid.vectorMatroid (ZMod p)
        (fun g : G ↦ Additive.ofMul (QuotientGroup.mk' (frattini G) g)) Set.univ) := rfl

@[simp, grind =]
theorem frattiniVectorMatroid_ground (hG : IsPGroup p G) :
    (frattiniVectorMatroid hG).E = Set.univ := rfl

/-- The Frattini vector matroid of a finite `p`-group `G` is linearly representable over
`ZMod p`. -/
theorem frattiniVectorMatroid_isRepresentableOver (hG : IsPGroup p G) :
    (frattiniVectorMatroid hG).IsRepresentableOver (ZMod p) := by
  rw [frattiniVectorMatroid_def]
  have _ : IsMulCommutative (G ⧸ frattini G) := hG.isMulCommutative_quotient_frattini
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := quotientFrattiniModule hG
  exact Matroid.vectorMatroid_isRepresentableOver (ZMod p) _ Set.univ

/-- For any finite `p`-group `G`, a subset `B ⊆ G` is a basis of
`Papers.arxiv_2303_00546.frattiniVectorMatroid hG` if and only if `B` is an inclusion-minimal
subgroup generating set of `G`. -/
theorem frattiniVectorMatroid_isBase_iff (hG : IsPGroup p G) {B : Set G} :
    (frattiniVectorMatroid hG).IsBase B ↔
      Minimal (fun E : Set G ↦ Subgroup.closure E = ⊤) B := by
  have _ : IsMulCommutative (G ⧸ frattini G) := hG.isMulCommutative_quotient_frattini
  let _ : Module (ZMod p) (Additive (G ⧸ frattini G)) := quotientFrattiniModule hG
  let π := QuotientGroup.mk' (frattini G)
  let v : G → Additive (G ⧸ frattini G) := fun g ↦ Additive.ofMul (π g)
  have hv_surj : Function.Surjective v :=
    Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective (frattini G))
  have hspan_univ : Submodule.span (ZMod p) (v '' Set.univ) = ⊤ := by
    rw [Set.image_univ, Set.range_eq_univ.mpr hv_surj, Submodule.span_univ]
  have hcl_iff : ∀ E : Set G, Subgroup.closure E = ⊤ ↔ Submodule.span (ZMod p) (v '' E) = ⊤ := by
    intro E
    rw [Subgroup.closure_eq_top_iff_quotient_frattini]
    have hpre : Additive.toMul ⁻¹' (π '' E) = v '' E := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, v]
      exact ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨g, hg, Additive.toMul.injective hgx⟩,
        fun ⟨g, hg, hgx⟩ ↦ ⟨g, hg, by rw [← hgx]; rfl⟩⟩
    calc Subgroup.closure (π '' E) = ⊤
        ↔ (Subgroup.closure (π '' E)).toAddSubgroup = ⊤ :=
          ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Subgroup.toAddSubgroup.injective h⟩
      _ ↔ AddSubgroup.closure (v '' E) = ⊤ := by rw [Subgroup.toAddSubgroup_closure, hpre]
      _ ↔ (Submodule.span (ZMod p) (v '' E)).toAddSubgroup = ⊤ := by
          rw [Set.span_zmod_eq_addSubgroupClosure]
      _ ↔ Submodule.span (ZMod p) (v '' E) = ⊤ := Submodule.toAddSubgroup_eq_top
  have hfun : (fun E : Set G ↦ Submodule.span (ZMod p) (v '' E) = ⊤) =
      (fun E : Set G ↦ Subgroup.closure E = ⊤) :=
    funext fun E ↦ propext (hcl_iff E).symm
  rw [frattiniVectorMatroid_def]
  exact (vectorMatroid_isBase_iff_minimal_span_eq_top (B := B) hspan_univ).trans (by rw [hfun])

/-- For any nontrivial finite `p`-group `G`, `Papers.arxiv_2303_00546.generatingHypergraph G`
equals the basis hypergraph of `Papers.arxiv_2303_00546.frattiniVectorMatroid hG`. -/
theorem generatingHypergraph_eq_frattiniVectorMatroid_basisHypergraph [Nontrivial G]
    (hG : IsPGroup p G) :
    generatingHypergraph G = basisHypergraph (frattiniVectorMatroid hG) := by
  ext x
  · rfl
  · rw [mem_generatingHypergraph_iff_minimal_closure, mem_basisHypergraph_edgeSet_iff,
      frattiniVectorMatroid_isBase_iff hG]

end FrattiniVectorMatroid

/-- **Matroid Basis Theorem for Finite `p`-Groups**: for any finite `p`-group `G` (`p` prime), the
generating hypergraph `Papers.arxiv_2303_00546.generatingHypergraph G` is the basis hypergraph
of a matroid on `G` (moreover representable over `ZMod p`). -/
theorem exists_matroid_generatingHypergraph_of_isPGroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    ∃ M : Matroid G, generatingHypergraph G = basisHypergraph M := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · refine ⟨Matroid.freeOn Set.univ, ?_⟩
    ext x
    · rfl
    · have hx : x ∈ E(generatingHypergraph G) ↔ x = Set.univ := by
        rw [generatingHypergraph_edgeSet_of_subsingleton, Set.mem_singleton_iff]
      rw [hx, mem_basisHypergraph_edgeSet_iff, Matroid.freeOn_isBase_iff]
  · exact ⟨frattiniVectorMatroid hG,
      generatingHypergraph_eq_frattiniVectorMatroid_basisHypergraph hG⟩

/-- **Prime-Power Order Matroid Basis Theorem**: if `G` is a finite group whose order is a power
`p ^ k` of a prime `p`, then the generating hypergraph of `G` is the basis hypergraph of a
matroid. -/
theorem exists_matroid_generatingHypergraph_of_card_eq_prime_pow {G : Type*} [Group G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ k) :
    ∃ M : Matroid G, generatingHypergraph G = basisHypergraph M := by
  have : Fact p.Prime := ⟨hp⟩
  exact exists_matroid_generatingHypergraph_of_isPGroup (IsPGroup.of_card hcard)

/-! ### 4. Symmetric Group `S₃` Example (Non-Prime-Power Order) -/

section SymmetricThree

/-- The symmetric group `Equiv.Perm (Fin 3)` has order `6`. -/
theorem natCard_perm_fin_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The order `6` of `Equiv.Perm (Fin 3)` is not a prime power. -/
theorem not_isPrimePow_natCard_perm_fin_three :
    ¬ IsPrimePow (Nat.card (Equiv.Perm (Fin 3))) := by
  rw [natCard_perm_fin_three]
  decide

private def permFinThreeEnum : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 2 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 3 => Equiv.swap 1 2
  | 4 => Equiv.swap 0 2
  | 5 => Equiv.swap 0 1

private lemma permFinThreeEnum_bijective : Function.Bijective permFinThreeEnum := by
  have hinj_eval : ∀ i j : Fin 6,
      (permFinThreeEnum i) 0 = (permFinThreeEnum j) 0 →
        (permFinThreeEnum i) 1 = (permFinThreeEnum j) 1 → i = j := by decide
  have hinj : Function.Injective permFinThreeEnum := fun i j h ↦
    hinj_eval i j (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h)
      (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 1) h)
  exact hinj.bijective_of_nat_card_le (by rw [natCard_perm_fin_three, Nat.card_fin])

private def permFinThreeVec (σ : Equiv.Perm (Fin 3)) : ZMod 3 × ZMod 3 :=
  if σ = 1 then (0, 0)
  else if σ 0 ≠ 0 ∧ σ 1 ≠ 1 ∧ σ 2 ≠ 2 then (1, 0)
  else if σ 0 = 0 then (0, 1)
  else if σ 1 = 1 then (1, 1)
  else (1, 2)

private lemma fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide

private lemma orderOf_perm_fin_three_eq_three_iff (σ : Equiv.Perm (Fin 3)) :
    orderOf σ = 3 ↔ σ = permFinThreeEnum 1 ∨ σ = permFinThreeEnum 2 := by
  obtain ⟨i, rfl⟩ := permFinThreeEnum_bijective.surjective σ
  have h12 : ∀ j : Fin 6, (j = 1 ∨ j = 2) ↔
      (permFinThreeEnum j = permFinThreeEnum 1 ∨ permFinThreeEnum j = permFinThreeEnum 2) :=
    fun j ↦ ⟨fun h ↦ h.imp (congrArg _) (congrArg _),
      fun h ↦ h.imp (permFinThreeEnum_bijective.injective ·)
        (permFinThreeEnum_bijective.injective ·)⟩
  rw [← h12 i]
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permFinThreeEnum]
  · exact iff_of_true (orderOf_eq_prime (by decide) (by decide)) (Or.inl rfl)
  · exact iff_of_true (orderOf_eq_prime (by decide) (by decide)) (Or.inr rfl)
  · have h2 : orderOf (permFinThreeEnum 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [h2]; decide
  · have h2 : orderOf (permFinThreeEnum 4) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [h2]; decide
  · have h2 : orderOf (permFinThreeEnum 5) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [h2]; decide

private lemma perm_fin_three_not_closure_le_one {s : Set (Equiv.Perm (Fin 3))}
    (hs : s.ncard ≤ 1) : Subgroup.closure s ≠ ⊤ := by
  intro htop
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
  · rw [(Set.ncard_eq_zero (s := s)).mp h0, Subgroup.closure_empty] at htop
    obtain ⟨g, hg⟩ := exists_ne (1 : Equiv.Perm (Fin 3))
    have hg' : g ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := Subgroup.mem_top g
    rw [← htop] at hg'
    exact hg (Subgroup.mem_bot.mp hg')
  · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
    obtain ⟨i, rfl⟩ := permFinThreeEnum_bijective.surjective x
    rw [← Subgroup.zpowers_eq_closure] at htop
    have hcard : Nat.card (Subgroup.zpowers (permFinThreeEnum i)) =
        Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by rw [htop]
    rw [Nat.card_zpowers, Subgroup.card_top, natCard_perm_fin_three] at hcard
    have hpow23 : ∀ j : Fin 6, permFinThreeEnum j ^ 2 = 1 ∨ permFinThreeEnum j ^ 3 = 1 := by
      intro j; fin_cases j <;> [exact Or.inl (by decide); exact Or.inr (by decide);
        exact Or.inr (by decide); exact Or.inl (by decide); exact Or.inl (by decide);
        exact Or.inl (by decide)]
    rcases hpow23 i with h2 | h3
    · have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h2); omega
    · have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h3); omega

private lemma perm_fin_three_closure_pair_eq_top_iff {a b : Equiv.Perm (Fin 3)} (hab : a ≠ b) :
    Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3))) = ⊤ ↔
      a ≠ 1 ∧ b ≠ 1 ∧
        ({a, b} : Set (Equiv.Perm (Fin 3))) ≠ {σ : Equiv.Perm (Fin 3) | orderOf σ = 3} := by
  have hord_set : {σ : Equiv.Perm (Fin 3) | orderOf σ = 3} =
      {permFinThreeEnum 1, permFinThreeEnum 2} := by
    ext σ
    rw [Set.mem_ofPred_eq, orderOf_perm_fin_three_eq_three_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  rw [hord_set]
  constructor
  · intro htop
    refine ⟨fun ha1 ↦ ?_, fun hb1 ↦ ?_, fun hpair ↦ ?_⟩
    · subst ha1
      have h := closure_sdiff_singleton_one ({1, b} : Set (Equiv.Perm (Fin 3)))
      have hsdiff : ({1, b} : Set (Equiv.Perm (Fin 3))) \ {1} = {b} := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hz, h1⟩ ↦ hz.resolve_left h1, fun hzb ↦ ⟨Or.inr hzb, hzb ▸ hab.symm⟩⟩
      rw [hsdiff, htop] at h
      exact perm_fin_three_not_closure_le_one (by simp) h
    · subst hb1
      have h := closure_sdiff_singleton_one ({a, 1} : Set (Equiv.Perm (Fin 3)))
      have hsdiff : ({a, 1} : Set (Equiv.Perm (Fin 3))) \ {1} = {a} := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hz, h1⟩ ↦ hz.resolve_right h1, fun hza ↦ ⟨Or.inl hza, hza ▸ hab⟩⟩
      rw [hsdiff, htop] at h
      exact perm_fin_three_not_closure_le_one (by simp) h
    · rw [hpair] at htop
      have hc₂ : permFinThreeEnum 2 = permFinThreeEnum 1 ^ 2 := by decide
      have hsub : ({permFinThreeEnum 1, permFinThreeEnum 2} : Set (Equiv.Perm (Fin 3))) ⊆
          Subgroup.zpowers (permFinThreeEnum 1) := by
        rintro x (rfl | rfl)
        · exact Subgroup.mem_zpowers _
        · rw [hc₂]; exact pow_mem (Subgroup.mem_zpowers _) 2
      have hztop : Subgroup.zpowers (permFinThreeEnum 1) = ⊤ :=
        top_unique (htop ▸ (Subgroup.closure_le _).mpr hsub)
      rw [Subgroup.zpowers_eq_closure] at hztop
      exact perm_fin_three_not_closure_le_one (by simp) hztop
  · rintro ⟨ha1, hb1, hne_c⟩
    obtain ⟨i, rfl⟩ := permFinThreeEnum_bijective.surjective a
    obtain ⟨j, rfl⟩ := permFinThreeEnum_bijective.surjective b
    have hij : i ≠ j := fun h ↦ hab (congrArg _ h)
    have hi0 : i ≠ 0 := fun h ↦ ha1 (h ▸ rfl)
    have hj0 : j ≠ 0 := fun h ↦ hb1 (h ▸ rfl)
    have hnot12 : ¬ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne_c rfl
      · exact hne_c (by ext z; simp [or_comm])
    let H := Subgroup.closure ({permFinThreeEnum i, permFinThreeEnum j} : Set (Equiv.Perm (Fin 3)))
    have hiH : permFinThreeEnum i ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
    have hjH : permFinThreeEnum j ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have hgen_swaps : Equiv.swap (0 : Fin 3) 1 ∈ H ∧ Equiv.swap (1 : Fin 3) 2 ∈ H := by
      have hword : ∀ u v : Fin 6, u ≠ v → u ≠ 0 → v ≠ 0 →
          ¬ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) →
          (∃ p q : Fin 3,
            Equiv.swap (0 : Fin 3) 1 = permFinThreeEnum u ^ (p : ℕ) *
              permFinThreeEnum v ^ (q : ℕ) * permFinThreeEnum u ∨
            Equiv.swap (0 : Fin 3) 1 = permFinThreeEnum u ^ (p : ℕ) *
              permFinThreeEnum v ^ (q : ℕ)) ∧
          (∃ p q : Fin 3,
            Equiv.swap (1 : Fin 3) 2 = permFinThreeEnum u ^ (p : ℕ) *
              permFinThreeEnum v ^ (q : ℕ) * permFinThreeEnum u ∨
            Equiv.swap (1 : Fin 3) 2 = permFinThreeEnum u ^ (p : ℕ) *
              permFinThreeEnum v ^ (q : ℕ)) := by decide
      obtain ⟨⟨p₁, q₁, h₁⟩, ⟨p₂, q₂, h₂⟩⟩ := hword i j hij hi0 hj0 hnot12
      refine ⟨?_, ?_⟩
      · rcases h₁ with h₁ | h₁ <;> rw [h₁]
        · exact mul_mem (mul_mem (pow_mem hiH _) (pow_mem hjH _)) hiH
        · exact mul_mem (pow_mem hiH _) (pow_mem hjH _)
      · rcases h₂ with h₂ | h₂ <;> rw [h₂]
        · exact mul_mem (mul_mem (pow_mem hiH _) (pow_mem hjH _)) hiH
        · exact mul_mem (pow_mem hiH _) (pow_mem hjH _)
    rw [Subgroup.eq_top_iff']
    intro x
    obtain ⟨k, rfl⟩ := permFinThreeEnum_bijective.surjective x
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem H
    · exact mul_mem hgen_swaps.1 hgen_swaps.2
    · exact mul_mem hgen_swaps.2 hgen_swaps.1
    · exact hgen_swaps.2
    · have h02 : permFinThreeEnum 4 =
          Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
      rw [h02]
      exact mul_mem (mul_mem hgen_swaps.1 hgen_swaps.2) hgen_swaps.1
    · exact hgen_swaps.1

/-- **Generating Hypergraph of `S₃`**: on `Equiv.Perm (Fin 3)`, the hyperedges of
`Papers.arxiv_2303_00546.generatingHypergraph` are precisely the `2`-element subsets of
non-identity permutations other than the pair `{σ | orderOf σ = 3}` of `3`-cycles. -/
theorem mem_generatingHypergraph_perm_fin_three_iff {E : Set (Equiv.Perm (Fin 3))} :
    E ∈ E(generatingHypergraph (Equiv.Perm (Fin 3))) ↔
      E.ncard = 2 ∧ (1 : Equiv.Perm (Fin 3)) ∉ E ∧
        E ≠ {σ : Equiv.Perm (Fin 3) | orderOf σ = 3} := by
  have hord_set : {σ : Equiv.Perm (Fin 3) | orderOf σ = 3} =
      {permFinThreeEnum 1, permFinThreeEnum 2} := by
    ext σ
    rw [Set.mem_ofPred_eq, orderOf_perm_fin_three_eq_three_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  rw [mem_generatingHypergraph_iff_minimal_closure]
  constructor
  · intro hE
    have h1 : (1 : Equiv.Perm (Fin 3)) ∉ E := one_notMem_of_minimal_closure hE
    have hge2 : 2 ≤ E.ncard := by
      by_contra! hlt
      exact perm_fin_three_not_closure_le_one (by omega) hE.prop
    have hle2 : E.ncard ≤ 2 := by
      by_contra! hgt
      have hnot_sub : ¬ E ⊆ {1, permFinThreeEnum 1, permFinThreeEnum 2} := by
        intro hsub
        have hc₂ : permFinThreeEnum 2 = permFinThreeEnum 1 ^ 2 := by decide
        have hzsub : ({1, permFinThreeEnum 1, permFinThreeEnum 2} : Set (Equiv.Perm (Fin 3))) ⊆
            Subgroup.zpowers (permFinThreeEnum 1) := by
          rintro x (rfl | rfl | rfl)
          · exact one_mem _
          · exact Subgroup.mem_zpowers _
          · rw [hc₂]; exact pow_mem (Subgroup.mem_zpowers _) 2
        have hztop : Subgroup.zpowers (permFinThreeEnum 1) = ⊤ :=
          top_unique (hE.prop ▸ (Subgroup.closure_le _).mpr (hsub.trans hzsub))
        rw [Subgroup.zpowers_eq_closure] at hztop
        exact perm_fin_three_not_closure_le_one (by simp) hztop
      obtain ⟨t, htE, ht_not⟩ := Set.not_subset.mp hnot_sub
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_not
      have hex_y : (E \ {t}).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem htE]
        omega
      obtain ⟨y, hyE, hyt0⟩ := hex_y
      have hty : t ≠ y := fun h ↦ hyt0 (h ▸ rfl)
      have hy1 : y ≠ 1 := fun h ↦ h1 (h ▸ hyE)
      have hpair_ne : ({t, y} : Set (Equiv.Perm (Fin 3))) ≠
          {σ : Equiv.Perm (Fin 3) | orderOf σ = 3} := by
        rw [hord_set]
        intro heq
        have ht_mem : t ∈ ({permFinThreeEnum 1, permFinThreeEnum 2} : Set (Equiv.Perm (Fin 3))) :=
          heq ▸ Set.mem_insert t {y}
        rcases ht_mem with rfl | rfl
        · exact ht_not.2.1 rfl
        · exact ht_not.2.2 rfl
      have hcl_pair : Subgroup.closure ({t, y} : Set (Equiv.Perm (Fin 3))) = ⊤ :=
        (perm_fin_three_closure_pair_eq_top_iff hty).mpr ⟨ht_not.1, hy1, hpair_ne⟩
      have hsub_pair : ({t, y} : Set (Equiv.Perm (Fin 3))) ⊆ E :=
        Set.insert_subset htE (Set.singleton_subset_iff.mpr hyE)
      have hEq : E = {t, y} := Set.Subset.antisymm (hE.2 hcl_pair hsub_pair) hsub_pair
      have hcard_eq : E.ncard = 2 := hEq ▸ Set.ncard_pair hty
      omega
    have hcard2 : E.ncard = 2 := le_antisymm hle2 hge2
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard2
    have hcond := (perm_fin_three_closure_pair_eq_top_iff hab).mp hE.prop
    exact ⟨Set.ncard_pair hab, h1, hcond.2.2⟩
  · rintro ⟨hcard2, h1, hne_c⟩
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard2
    have ha1 : a ≠ 1 := fun h ↦ h1 (h ▸ Set.mem_insert a {b})
    have hb1 : b ≠ 1 := fun h ↦ h1 (h ▸ Set.mem_insert_of_mem a rfl)
    refine ⟨(perm_fin_three_closure_pair_eq_top_iff hab).mpr ⟨ha1, hb1, hne_c⟩, fun s hs hsE ↦ ?_⟩
    by_contra hEs
    have hlt : s.ncard < ({a, b} : Set (Equiv.Perm (Fin 3))).ncard :=
      Set.ncard_lt_ncard ⟨hsE, hEs⟩ (Set.toFinite _)
    rw [Set.ncard_pair hab] at hlt
    exact perm_fin_three_not_closure_le_one (by omega) hs

/-- **Matroid Representability of `Gen_H(S₃)`**: despite `|S₃| = 6` not being a prime power,
`Papers.arxiv_2303_00546.generatingHypergraph (Equiv.Perm (Fin 3))` is the basis hypergraph of a
`(ZMod 3)`-vector matroid (obtained from `U_{2,4}` by adding `1` as a loop and representing the two
`3`-cycles as a parallel pair). -/
theorem exists_matroid_generatingHypergraph_perm_fin_three :
    ∃ M : Matroid (Equiv.Perm (Fin 3)),
      generatingHypergraph (Equiv.Perm (Fin 3)) = basisHypergraph M := by
  let M : Matroid (Equiv.Perm (Fin 3)) := Matroid.vectorMatroid (ZMod 3) permFinThreeVec Set.univ
  have hspan : Submodule.span (ZMod 3) (permFinThreeVec '' Set.univ) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ -
    have h10 : ((1, 0) : ZMod 3 × ZMod 3) ∈ Submodule.span (ZMod 3) (permFinThreeVec '' Set.univ) :=
      Submodule.subset_span ⟨permFinThreeEnum 1, Set.mem_univ _, by decide⟩
    have h01 : ((0, 1) : ZMod 3 × ZMod 3) ∈ Submodule.span (ZMod 3) (permFinThreeVec '' Set.univ) :=
      Submodule.subset_span ⟨permFinThreeEnum 3, Set.mem_univ _, by decide⟩
    have hxy : (x, y) = x • ((1, 0) : ZMod 3 × ZMod 3) + y • ((0, 1) : ZMod 3 × ZMod 3) := by
      ext <;> simp
    rw [hxy]
    exact add_mem (Submodule.smul_mem _ x h10) (Submodule.smul_mem _ y h01)
  have hrk : M.rank = 2 := by
    rw [Matroid.vectorMatroid_rank_eq_finrank (ZMod 3) permFinThreeVec Set.univ, hspan,
      finrank_top, Module.finrank_prod, Module.finrank_self]
  have hli_pair : ∀ {a b : Equiv.Perm (Fin 3)}, a ≠ b →
      (LinearIndepOn (ZMod 3) permFinThreeVec ({a, b} : Set (Equiv.Perm (Fin 3))) ↔
        a ≠ 1 ∧ b ≠ 1 ∧
          ({a, b} : Set (Equiv.Perm (Fin 3))) ≠ {σ : Equiv.Perm (Fin 3) | orderOf σ = 3}) := by
    intro a b hab
    obtain ⟨i, rfl⟩ := permFinThreeEnum_bijective.surjective a
    obtain ⟨j, rfl⟩ := permFinThreeEnum_bijective.surjective b
    have hij : i ≠ j := fun h ↦ hab (congrArg _ h)
    have hord_set : {σ : Equiv.Perm (Fin 3) | orderOf σ = 3} =
        {permFinThreeEnum 1, permFinThreeEnum 2} := by
      ext σ
      rw [Set.mem_ofPred_eq, orderOf_perm_fin_three_eq_three_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
    rw [hord_set, linearIndepOn_insert (Set.mem_singleton_iff.not.mpr hab),
      Set.image_singleton, Submodule.mem_span_singleton]
    have hsingle : LinearIndepOn (ZMod 3) permFinThreeVec ({permFinThreeEnum j} : Set _) ↔
        permFinThreeVec (permFinThreeEnum j) ≠ 0 :=
      ⟨fun h h0 ↦ h.ne_zero (Set.mem_singleton _) h0, LinearIndepOn.singleton⟩
    rw [hsingle]
    have hspan_fin : (∃ r : ZMod 3,
          r • permFinThreeVec (permFinThreeEnum j) = permFinThreeVec (permFinThreeEnum i)) ↔
        ∃ r : Fin 3, (r.val : ZMod 3) • permFinThreeVec (permFinThreeEnum j) =
          permFinThreeVec (permFinThreeEnum i) :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.val, r.val_lt⟩, by simpa using hr⟩,
        fun ⟨r, hr⟩ ↦ ⟨(r.val : ZMod 3), hr⟩⟩
    rw [hspan_fin]
    have hdet : ∀ u v : Fin 6, u ≠ v →
        ((permFinThreeVec (permFinThreeEnum v) ≠ 0 ∧
            ¬ ∃ r : Fin 3, (r.val : ZMod 3) • permFinThreeVec (permFinThreeEnum v) =
              permFinThreeVec (permFinThreeEnum u)) ↔
          (u ≠ 0 ∧ v ≠ 0 ∧ ¬ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))) := by
      decide
    rw [hdet i j hij]
    have hi0 : i ≠ 0 ↔ permFinThreeEnum i ≠ 1 :=
      ⟨fun h heq ↦ h (permFinThreeEnum_bijective.injective heq), fun h heq ↦ h (heq ▸ rfl)⟩
    have hj0 : j ≠ 0 ↔ permFinThreeEnum j ≠ 1 :=
      ⟨fun h heq ↦ h (permFinThreeEnum_bijective.injective heq), fun h heq ↦ h (heq ▸ rfl)⟩
    rw [hi0, hj0]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ not_congr ?_
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · ext z; simp [or_comm]
    · intro heq
      have hi_mem : permFinThreeEnum i ∈ ({permFinThreeEnum 1, permFinThreeEnum 2} : Set _) :=
        heq ▸ Set.mem_insert _ _
      have hj_mem : permFinThreeEnum j ∈ ({permFinThreeEnum 1, permFinThreeEnum 2} : Set _) :=
        heq ▸ Set.mem_insert_of_mem _ rfl
      rcases hi_mem with hi1 | hi2 <;> rcases hj_mem with hj1 | hj2
      · exact (hij ((permFinThreeEnum_bijective.injective hi1).trans
          (permFinThreeEnum_bijective.injective hj1).symm)).elim
      · exact Or.inl ⟨permFinThreeEnum_bijective.injective hi1,
          permFinThreeEnum_bijective.injective (Set.mem_singleton_iff.mp hj2)⟩
      · exact Or.inr ⟨permFinThreeEnum_bijective.injective (Set.mem_singleton_iff.mp hi2),
          permFinThreeEnum_bijective.injective hj1⟩
      · exact (hij ((permFinThreeEnum_bijective.injective (Set.mem_singleton_iff.mp hi2)).trans
          (permFinThreeEnum_bijective.injective (Set.mem_singleton_iff.mp hj2)).symm)).elim
  refine ⟨M, ?_⟩
  ext E
  · rfl
  · rw [mem_generatingHypergraph_perm_fin_three_iff, mem_basisHypergraph_edgeSet_iff]
    constructor
    · rintro ⟨hcard2, h1, hne_c⟩
      obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard2
      have ha1 : a ≠ 1 := fun h ↦ h1 (h ▸ Set.mem_insert a {b})
      have hb1 : b ≠ 1 := fun h ↦ h1 (h ▸ Set.mem_insert_of_mem a rfl)
      have hind : M.Indep ({a, b} : Set (Equiv.Perm (Fin 3))) :=
        ⟨Set.subset_univ _, (hli_pair hab).mpr ⟨ha1, hb1, hne_c⟩⟩
      obtain ⟨B, hB, hsub⟩ := hind.exists_isBase_superset
      have hEq : ({a, b} : Set (Equiv.Perm (Fin 3))) = B :=
        Set.eq_of_subset_of_ncard_le hsub
          (by rw [hB.ncard_eq_rank, hrk, Set.ncard_pair hab]) (Set.toFinite B)
      exact hEq ▸ hB
    · intro hB
      have hcard2 : E.ncard = 2 := hB.ncard_eq_rank.trans hrk
      obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard2
      obtain ⟨ha1, hb1, hne_c⟩ := (hli_pair hab).mp hB.indep.2
      refine ⟨Set.ncard_pair hab, ?_, hne_c⟩
      rintro (rfl | h1b)
      · exact ha1 rfl
      · exact hb1 (Set.mem_singleton_iff.mp h1b).symm

end SymmetricThree

/-! ### 5. Counterexample `ℤ₆ × ℤ₆` for Minimal and Minimum Generating Hypergraphs -/

section ZModSixProdCounterexample

private abbrev zmodSixProdGenA : Set (Multiplicative (ZMod 6 × ZMod 6)) :=
  {Multiplicative.ofAdd (5, 0), Multiplicative.ofAdd (0, 5)}

private abbrev zmodSixProdGenB : Set (Multiplicative (ZMod 6 × ZMod 6)) :=
  {Multiplicative.ofAdd (2, 3), Multiplicative.ofAdd (3, 2)}

private lemma two_le_ncard_of_closure_zmod_six_prod_eq_top
    {F : Set (Multiplicative (ZMod 6 × ZMod 6))}
    (hF : Subgroup.closure F = ⊤) : 2 ≤ F.ncard := by
  let G6 := Multiplicative (ZMod 6 × ZMod 6)
  have hcardG : Nat.card G6 = 36 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  by_contra! hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
  · rw [(Set.ncard_eq_zero (s := F)).mp h0, Subgroup.closure_empty] at hF
    have hcard : Nat.card (⊥ : Subgroup G6) = Nat.card (⊤ : Subgroup G6) := by rw [hF]
    rw [Subgroup.card_bot, Subgroup.card_top, hcardG] at hcard
    omega
  · obtain ⟨g, rfl⟩ := Set.ncard_eq_one.mp h1
    rw [← Subgroup.zpowers_eq_closure] at hF
    have hcard : Nat.card (Subgroup.zpowers g) = Nat.card (⊤ : Subgroup G6) := by rw [hF]
    rw [Nat.card_zpowers, Subgroup.card_top, hcardG] at hcard
    have hpow6 : g ^ 6 = 1 := by
      rw [← ofAdd_toAdd g, ← ofAdd_nsmul]
      have h0 : (6 : ℕ) • g.toAdd = 0 := Prod.ext (ZModModule.char_nsmul_eq_zero 6 _)
        (ZModModule.char_nsmul_eq_zero 6 _)
      rw [h0, ofAdd_zero]
    have hle6 : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow6)
    omega

private lemma closure_zmodSixProdGenA_eq_top : Subgroup.closure zmodSixProdGenA = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have h10 : Multiplicative.ofAdd ((1, 0) : ZMod 6 × ZMod 6) ∈
      Subgroup.closure zmodSixProdGenA := by
    have h50 : Multiplicative.ofAdd ((5, 0) : ZMod 6 × ZMod 6) ∈
        Subgroup.closure zmodSixProdGenA :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have heq : (Multiplicative.ofAdd ((5, 0) : ZMod 6 × ZMod 6))⁻¹ =
        Multiplicative.ofAdd (1, 0) := by decide
    exact heq ▸ inv_mem h50
  have h01 : Multiplicative.ofAdd ((0, 1) : ZMod 6 × ZMod 6) ∈
      Subgroup.closure zmodSixProdGenA := by
    have h05 : Multiplicative.ofAdd ((0, 5) : ZMod 6 × ZMod 6) ∈
        Subgroup.closure zmodSixProdGenA :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have heq : (Multiplicative.ofAdd ((0, 5) : ZMod 6 × ZMod 6))⁻¹ =
        Multiplicative.ofAdd (0, 1) := by decide
    exact heq ▸ inv_mem h05
  have hg : (Multiplicative.ofAdd ((1, 0) : ZMod 6 × ZMod 6)) ^ g.toAdd.1.val *
      (Multiplicative.ofAdd ((0, 1) : ZMod 6 × ZMod 6)) ^ g.toAdd.2.val = g := by
    have hfst : ∀ a : ZMod 6, a.val • (1 : ZMod 6) = a := by decide
    apply Multiplicative.toAdd.injective
    simp [toAdd_mul, toAdd_pow, Prod.smul_mk, hfst]
  exact hg ▸ mul_mem (pow_mem h10 _) (pow_mem h01 _)

private lemma closure_zmodSixProdGenB_eq_top : Subgroup.closure zmodSixProdGenB = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have h23 : Multiplicative.ofAdd ((2, 3) : ZMod 6 × ZMod 6) ∈ Subgroup.closure zmodSixProdGenB :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have h32 : Multiplicative.ofAdd ((3, 2) : ZMod 6 × ZMod 6) ∈ Subgroup.closure zmodSixProdGenB :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have h10 : Multiplicative.ofAdd ((1, 0) : ZMod 6 × ZMod 6) ∈
      Subgroup.closure zmodSixProdGenB := by
    have heq : (Multiplicative.ofAdd ((3, 2) : ZMod 6 × ZMod 6)) ^ 3 *
        (Multiplicative.ofAdd ((2, 3) : ZMod 6 × ZMod 6)) ^ 2 =
        Multiplicative.ofAdd (1, 0) := by decide
    exact heq ▸ mul_mem (pow_mem h32 3) (pow_mem h23 2)
  have h01 : Multiplicative.ofAdd ((0, 1) : ZMod 6 × ZMod 6) ∈
      Subgroup.closure zmodSixProdGenB := by
    have heq : (Multiplicative.ofAdd ((2, 3) : ZMod 6 × ZMod 6)) ^ 3 *
        (Multiplicative.ofAdd ((3, 2) : ZMod 6 × ZMod 6)) ^ 2 =
        Multiplicative.ofAdd (0, 1) := by decide
    exact heq ▸ mul_mem (pow_mem h23 3) (pow_mem h32 2)
  have hg : (Multiplicative.ofAdd ((1, 0) : ZMod 6 × ZMod 6)) ^ g.toAdd.1.val *
      (Multiplicative.ofAdd ((0, 1) : ZMod 6 × ZMod 6)) ^ g.toAdd.2.val = g := by
    have hfst : ∀ a : ZMod 6, a.val • (1 : ZMod 6) = a := by decide
    apply Multiplicative.toAdd.injective
    simp [toAdd_mul, toAdd_pow, Prod.smul_mk, hfst]
  exact hg ▸ mul_mem (pow_mem h10 _) (pow_mem h01 _)

/-- Both `{(5, 0), (0, 5)}` and `{(2, 3), (3, 2)}` are minimum-size (and hence minimal) generating
sets of `Multiplicative (ZMod 6 × ZMod 6)`. -/
theorem mem_minimumGeneratingHypergraph_zmod_six_prod_pairs :
    ({Multiplicative.ofAdd (5, 0), Multiplicative.ofAdd (0, 5)} :
        Set (Multiplicative (ZMod 6 × ZMod 6))) ∈
      E(minimumGeneratingHypergraph (Multiplicative (ZMod 6 × ZMod 6))) ∧
    ({Multiplicative.ofAdd (2, 3), Multiplicative.ofAdd (3, 2)} :
        Set (Multiplicative (ZMod 6 × ZMod 6))) ∈
      E(minimumGeneratingHypergraph (Multiplicative (ZMod 6 × ZMod 6))) := by
  have : Nontrivial (Multiplicative (ZMod 6 × ZMod 6)) :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  rw [mem_minimumGeneratingHypergraph_iff_closure, mem_minimumGeneratingHypergraph_iff_closure]
  refine ⟨⟨closure_zmodSixProdGenA_eq_top, fun F hF ↦ ?_⟩,
    ⟨closure_zmodSixProdGenB_eq_top, fun F hF ↦ ?_⟩⟩
  · rw [Set.ncard_pair (by decide)]; exact two_le_ncard_of_closure_zmod_six_prod_eq_top hF
  · rw [Set.ncard_pair (by decide)]; exact two_le_ncard_of_closure_zmod_six_prod_eq_top hF

/-- Both `{(5, 0), (0, 5)}` and `{(2, 3), (3, 2)}` belong to
`E(Papers.arxiv_2303_00546.generatingHypergraph G)` for `G = Multiplicative (ZMod 6 × ZMod 6)`. -/
theorem mem_generatingHypergraph_zmod_six_prod_pairs :
    ({Multiplicative.ofAdd (5, 0), Multiplicative.ofAdd (0, 5)} :
        Set (Multiplicative (ZMod 6 × ZMod 6))) ∈
      E(generatingHypergraph (Multiplicative (ZMod 6 × ZMod 6))) ∧
    ({Multiplicative.ofAdd (2, 3), Multiplicative.ofAdd (3, 2)} :
        Set (Multiplicative (ZMod 6 × ZMod 6))) ∈
      E(generatingHypergraph (Multiplicative (ZMod 6 × ZMod 6))) :=
  ⟨minimumGeneratingHypergraph_edgeSet_subset
      mem_minimumGeneratingHypergraph_zmod_six_prod_pairs.1,
    minimumGeneratingHypergraph_edgeSet_subset
      mem_minimumGeneratingHypergraph_zmod_six_prod_pairs.2⟩

/-- **Exchange Failure Witness on `ℤ₆ × ℤ₆`**: the subgroup of `Multiplicative (ZMod 6 × ZMod 6)`
generated by `{(5, 0), (2, 3)}` does not contain `(0, 2)`. -/
theorem not_mem_closure_zmod_six_prod_exchange :
    Multiplicative.ofAdd ((0, 2) : ZMod 6 × ZMod 6) ∉
      Subgroup.closure
        ({Multiplicative.ofAdd (5, 0), Multiplicative.ofAdd (2, 3)} :
          Set (Multiplicative (ZMod 6 × ZMod 6))) := by
  let ψ : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  let φ : Multiplicative (ZMod 6 × ZMod 6) →* Multiplicative (ZMod 3) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ψ g.toAdd.2)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, ← ofAdd_add] }
  have hle : Subgroup.closure
      ({Multiplicative.ofAdd (5, 0), Multiplicative.ofAdd (2, 3)} :
        Set (Multiplicative (ZMod 6 × ZMod 6))) ≤ φ.ker := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;> change φ _ = 1 <;> decide
  intro hmem
  have hker : φ (Multiplicative.ofAdd (0, 2)) = 1 := hle hmem
  revert hker
  decide

private lemma not_closure_eq_top_zmod_six_prod_second_exchange :
    Subgroup.closure
        ({Multiplicative.ofAdd (2, 3), Multiplicative.ofAdd (0, 5)} :
          Set (Multiplicative (ZMod 6 × ZMod 6))) ≠ ⊤ := by
  let ψ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
  let φ : Multiplicative (ZMod 6 × ZMod 6) →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ψ g.toAdd.1)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, ← ofAdd_add] }
  have hle : Subgroup.closure
      ({Multiplicative.ofAdd (2, 3), Multiplicative.ofAdd (0, 5)} :
        Set (Multiplicative (ZMod 6 × ZMod 6))) ≤ φ.ker := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;> change φ _ = 1 <;> decide
  intro htop
  have hmem : Multiplicative.ofAdd ((1, 0) : ZMod 6 × ZMod 6) ∈ φ.ker :=
    hle (htop.symm ▸ Subgroup.mem_top _)
  change φ (Multiplicative.ofAdd (1, 0)) = 1 at hmem
  revert hmem
  decide

private lemma not_closure_eq_top_of_mem_zmodSixProdGenA {a : Multiplicative (ZMod 6 × ZMod 6)}
    (haA : a ∈ zmodSixProdGenA) :
    Subgroup.closure (insert (Multiplicative.ofAdd (2, 3)) (zmodSixProdGenA \ {a})) ≠ ⊤ := by
  rcases haA with rfl | ha05
  · have hset : insert (Multiplicative.ofAdd (2, 3))
        (zmodSixProdGenA \ {Multiplicative.ofAdd (5, 0)}) =
        ({Multiplicative.ofAdd (2, 3), Multiplicative.ofAdd (0, 5)} :
          Set (Multiplicative (ZMod 6 × ZMod 6))) := by
      ext x
      simp only [zmodSixProdGenA, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim Or.inl fun ⟨h', hne⟩ ↦ Or.inr (h'.resolve_left hne),
        fun h ↦ h.elim Or.inl fun h' ↦ Or.inr ⟨Or.inr h', h' ▸ by decide⟩⟩
    exact hset ▸ not_closure_eq_top_zmod_six_prod_second_exchange
  · rw [Set.mem_singleton_iff] at ha05
    subst ha05
    have hset : insert (Multiplicative.ofAdd (2, 3))
        (zmodSixProdGenA \ {Multiplicative.ofAdd (0, 5)}) =
        ({Multiplicative.ofAdd (5, 0), Multiplicative.ofAdd (2, 3)} :
          Set (Multiplicative (ZMod 6 × ZMod 6))) := by
      ext x
      simp only [zmodSixProdGenA, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim Or.inr fun ⟨h', hne⟩ ↦ Or.inl (h'.resolve_right hne),
        fun h ↦ h.elim (fun h' ↦ Or.inr ⟨Or.inl h', h' ▸ by decide⟩) Or.inl⟩
    rw [hset]
    intro htop
    exact not_mem_closure_zmod_six_prod_exchange (htop.symm ▸ Subgroup.mem_top _)

/-- **Non-Matroidality of `Papers.arxiv_2303_00546.minimumGeneratingHypergraph` on `ℤ₆ × ℤ₆`**:
the minimum-size generating sets of `Multiplicative (ZMod 6 × ZMod 6)` do not form the bases of
any matroid. -/
theorem not_exists_matroid_minimumGeneratingHypergraph_zmod_six_prod :
    ¬ ∃ M : Matroid (Multiplicative (ZMod 6 × ZMod 6)),
      minimumGeneratingHypergraph (Multiplicative (ZMod 6 × ZMod 6)) =
        basisHypergraph M := by
  have : Nontrivial (Multiplicative (ZMod 6 × ZMod 6)) :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  rintro ⟨M, hM⟩
  obtain ⟨hA, hB⟩ := mem_minimumGeneratingHypergraph_zmod_six_prod_pairs
  rw [hM] at hA hB
  have hb : Multiplicative.ofAdd ((2, 3) : ZMod 6 × ZMod 6) ∈ zmodSixProdGenB \ zmodSixProdGenA :=
    ⟨Set.mem_insert _ _, by decide⟩
  obtain ⟨a, ⟨haA, _⟩, hins⟩ := basisHypergraph_exchange hA hB hb
  rw [← hM, mem_minimumGeneratingHypergraph_iff_closure] at hins
  exact not_closure_eq_top_of_mem_zmodSixProdGenA haA hins.1

/-- **Non-Matroidality of `Papers.arxiv_2303_00546.generatingHypergraph` on `ℤ₆ × ℤ₆`**: the
generating hypergraph of `Multiplicative (ZMod 6 × ZMod 6)` is not the basis hypergraph of any
matroid. -/
theorem not_exists_matroid_generatingHypergraph_zmod_six_prod :
    ¬ ∃ M : Matroid (Multiplicative (ZMod 6 × ZMod 6)),
      generatingHypergraph (Multiplicative (ZMod 6 × ZMod 6)) =
        basisHypergraph M := by
  have : Nontrivial (Multiplicative (ZMod 6 × ZMod 6)) :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  rintro ⟨M, hM⟩
  obtain ⟨hA0, hB0⟩ := mem_generatingHypergraph_zmod_six_prod_pairs
  obtain ⟨a, ⟨haA, _⟩, hins⟩ := basisHypergraph_exchange (hM ▸ hA0) (hM ▸ hB0)
    (b := Multiplicative.ofAdd (2, 3)) ⟨Set.mem_insert _ _, by decide⟩
  rw [← hM, mem_generatingHypergraph_iff_minimal_closure] at hins
  exact not_closure_eq_top_of_mem_zmodSixProdGenA haA hins.prop

end ZModSixProdCounterexample

end Papers.arxiv_2303_00546
