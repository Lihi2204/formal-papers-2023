module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Arras, Felix Joos, "Independent
   Sets in Discrete Tori of Odd Sidelength", arXiv:2310.02747, https://arxiv.org/abs/2310.02747,
   DOI: https://doi.org/10.1137/24m1703288. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02747.Preliminaries
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases

/-!
# Polymer Model, Independent-Set Bijection, and Cluster Expansion Foundations

This module formalizes the polymer model $\mathcal{P}(G, I)$, the bijection between independent
sets in $G[\overline{I}]$ and sets of pairwise compatible polymers, the Merrifield–Simmons index
factorization $|\mathcal{I}(G)| = 2^{|I|} Z_{\mathcal{P}(G, I)}$, and the cluster and Ursell
function definitions from Sections 4.1–4.2 of Patrick Arras and Felix Joos, *Independent Sets in
Discrete Tori of Odd Sidelength* (`arXiv:2310.02747`), proved under standard Lean axioms.

## Main declarations

- **Polymer model**: `isTwoLinked`, `isTwoLinked_def`, `Polymer`, `Polymer.Compatible`,
  `Polymer.weight`, `polymerPartitionFunction`, `polymerPartitionFunction_def`.
- **Independent-set bijection and partition-function identity**: `indepComplToPolymers`,
  `polymersToIndepCompl`, `indepComplPolymersEquiv`,
  `merrifieldSimmonsIndex_eq_two_pow_mul_polymerPartitionFunction`.
- **Cluster expansion and Ursell functions**: `incompatGraph`, `ursellFunction`,
  `PolymerCluster`, `PolymerClusterAt`, `clusterExpansionTerm`.

## Source correspondence

Corresponds to `indepsets_odd_tori.tex` (`arXiv:2310.02747`),
Section 4 (`L598–686`):
- Section 4.1 (`The polymer model`): `isTwoLinked`, `Polymer`, `Polymer.Compatible`,
  `Polymer.weight`, `polymerPartitionFunction`.
- `\label{claim: indepsets<->polymers}`: `indepComplToPolymers`, `polymersToIndepCompl`,
  `indepComplPolymersEquiv`.
- `\label{lem: indepsets polymer model}`:
  `merrifieldSimmonsIndex_eq_two_pow_mul_polymerPartitionFunction`.
- Section 4.2 (`Cluster expansion`, definitions): `incompatGraph`, `ursellFunction`,
  `PolymerCluster`, `PolymerClusterAt`, `clusterExpansionTerm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_02747

/-! ### 1. The Polymer Model $\mathcal{P}(G, I)$ -/

section PolymerModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `S` is `(2, I)`-linked in `G` if `G[S ∪ N_G(S, I)]` is connected. -/
noncomputable def isTwoLinked (G : SimpleGraph V) (I S : Finset V) : Prop :=
  (G.induce ((S ∪ relNeighborFinset G S I : Finset V) : Set V)).Connected

/-- Definitional unfolding of `isTwoLinked`. -/
lemma isTwoLinked_def (G : SimpleGraph V) (I S : Finset V) :
    isTwoLinked G I S =
      (G.induce ((S ∪ relNeighborFinset G S I : Finset V) : Set V)).Connected := by rfl

/-- Set-level connectivity characterization of `isTwoLinked`. -/
@[simp, grind =]
lemma isTwoLinked_iff (G : SimpleGraph V) (I S : Finset V) :
    isTwoLinked G I S ↔ (G.induce ((S : Set V) ∪ relNeighborSet G S I)).Connected := by
  rw [isTwoLinked_def, Finset.coe_union, coe_relNeighborFinset]

lemma not_isTwoLinked_empty (G : SimpleGraph V) (I : Finset V) : ¬ isTwoLinked G I ∅ := by
  intro h
  rw [isTwoLinked_def, relNeighborFinset_empty_left, Finset.empty_union, Finset.coe_empty] at h
  exact IsEmpty.false h.nonempty.some

lemma isTwoLinked.nonempty {G : SimpleGraph V} {I S : Finset V} (h : isTwoLinked G I S) :
    S.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  exact not_isTwoLinked_empty G I (hemp ▸ h)

lemma isTwoLinked_singleton (G : SimpleGraph V) (I : Finset V) (v : V) :
    isTwoLinked G I {v} := by
  rw [isTwoLinked_def]
  have hv : v ∈ (({v} ∪ relNeighborFinset G {v} I : Finset V) : Set V) := by simp
  refine SimpleGraph.Connected.of_isUniversal (v := ⟨v, hv⟩) fun ⟨w, hw⟩ hne ↦ ?_
  simp only [SimpleGraph.induce_adj, Finset.coe_union, Finset.coe_singleton, Set.mem_union,
    Set.mem_singleton_iff, Finset.mem_coe, mem_relNeighborFinset, Finset.mem_singleton,
    exists_eq_left] at hw ⊢
  rcases hw with rfl | ⟨hadj, _, _⟩
  · exact False.elim (hne rfl)
  · exact hadj

/-- A polymer of $\mathcal{P}(G, I)$: a `(2, I)`-linked independent subset of $V(G) \setminus I$.
-/
@[ext]
structure Polymer (G : SimpleGraph V) (I : Finset V) where
  /-- The underlying vertex set of the polymer in $V(G) \setminus I$. -/
  val : Finset V
  /-- Containment in $V(G) \setminus I$. -/
  subset_compl : val ⊆ Finset.univ \ I
  /-- Independence in $G$. -/
  isIndep : G.IsIndepSet (val : Set V)
  /-- `(2, I)`-linkedness in $G$. -/
  twoLinked : isTwoLinked G I val

instance instDecidableEqPolymer (G : SimpleGraph V) (I : Finset V) :
    DecidableEq (Polymer G I) := fun S T ↦
  decidable_of_iff (S.val = T.val) Polymer.ext_iff.symm

noncomputable instance instFintypePolymer (G : SimpleGraph V) (I : Finset V) :
    Fintype (Polymer G I) := by
  classical
  exact Fintype.ofEquiv
    {S : Finset V // S ⊆ Finset.univ \ I ∧ G.IsIndepSet (S : Set V) ∧ isTwoLinked G I S}
    { toFun := fun ⟨S, h₁, h₂, h₃⟩ ↦ ⟨S, h₁, h₂, h₃⟩
      invFun := fun S ↦ ⟨S.val, S.subset_compl, S.isIndep, S.twoLinked⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

namespace Polymer

lemma val_injective {G : SimpleGraph V} {I : Finset V} :
    Function.Injective (Polymer.val : Polymer G I → Finset V) := fun _ _ h ↦ Polymer.ext h

lemma nonempty {G : SimpleGraph V} {I : Finset V} (S : Polymer G I) : S.val.Nonempty :=
  S.twoLinked.nonempty

lemma card_pos {G : SimpleGraph V} {I : Finset V} (S : Polymer G I) : 0 < S.val.card :=
  Finset.card_pos.mpr S.nonempty

lemma disjoint_left {G : SimpleGraph V} {I : Finset V} (S : Polymer G I) : Disjoint S.val I :=
  Finset.disjoint_left.mpr fun _ hv ↦ (Finset.mem_sdiff.mp (S.subset_compl hv)).2

lemma mem_compl {G : SimpleGraph V} {I : Finset V} {S : Polymer G I} {v : V} (hv : v ∈ S.val) :
    v ∉ I :=
  (Finset.mem_sdiff.mp (S.subset_compl hv)).2

/-- Two polymers $S, T \in \mathcal{P}(G, I)$ are compatible ($S \sim T$) if $S \cup T$ is
independent in $G$ and not $(2, I)$-linked. -/
noncomputable def Compatible {G : SimpleGraph V} {I : Finset V} (S T : Polymer G I) : Prop :=
  G.IsIndepSet ((S.val ∪ T.val : Finset V) : Set V) ∧ ¬ isTwoLinked G I (S.val ∪ T.val)

/-- Definitional unfolding of `Polymer.Compatible`. -/
lemma compatible_def {G : SimpleGraph V} {I : Finset V} (S T : Polymer G I) :
    S.Compatible T =
      (G.IsIndepSet ((S.val ∪ T.val : Finset V) : Set V) ∧
        ¬ isTwoLinked G I (S.val ∪ T.val)) := by
  rfl

/-- Logical characterization of `Polymer.Compatible`. -/
@[simp, grind =]
lemma compatible_iff {G : SimpleGraph V} {I : Finset V} (S T : Polymer G I) :
    S.Compatible T ↔
      G.IsIndepSet ((S.val : Set V) ∪ (T.val : Set V)) ∧ ¬ isTwoLinked G I (S.val ∪ T.val) := by
  rw [compatible_def, Finset.coe_union]

lemma compatible_irrefl {G : SimpleGraph V} {I : Finset V} (S : Polymer G I) :
    ¬ S.Compatible S := fun h ↦ by
  rw [compatible_def, Finset.union_idempotent] at h; exact h.2 S.twoLinked

lemma compatible_symm {G : SimpleGraph V} {I : Finset V} {S T : Polymer G I}
    (h : S.Compatible T) : T.Compatible S := by
  rw [compatible_def] at h ⊢; simpa [Finset.union_comm] using h

private lemma union_relNeighbor_coe {G : SimpleGraph V} {I : Finset V} (S T : Polymer G I) :
    ((S.val ∪ T.val ∪ relNeighborFinset G (S.val ∪ T.val) I : Finset V) : Set V) =
      ((S.val ∪ relNeighborFinset G S.val I : Finset V) : Set V) ∪
        ((T.val ∪ relNeighborFinset G T.val I : Finset V) : Set V) := by
  rw [relNeighborFinset_union_left G S.disjoint_left T.disjoint_left]
  ext v; simp [or_left_comm, or_assoc]

lemma compatible_disjoint_union_relNeighborFinset {G : SimpleGraph V} {I : Finset V}
    {S T : Polymer G I} (h : S.Compatible T) :
    Disjoint (S.val ∪ relNeighborFinset G S.val I) (T.val ∪ relNeighborFinset G T.val I) := by
  rw [Finset.disjoint_left]
  intro u huS huT; apply h.2
  rw [isTwoLinked_def, union_relNeighbor_coe S T]
  exact SimpleGraph.induce_union_connected S.twoLinked.preconnected T.twoLinked.preconnected
    ⟨u, huS, huT⟩

lemma compatible_disjoint {G : SimpleGraph V} {I : Finset V} {S T : Polymer G I}
    (h : S.Compatible T) : Disjoint S.val T.val :=
  (compatible_disjoint_union_relNeighborFinset h).mono
    Finset.subset_union_left Finset.subset_union_left

lemma compatible_disjoint_relNeighborFinset {G : SimpleGraph V} {I : Finset V}
    {S T : Polymer G I} (h : S.Compatible T) :
    Disjoint (relNeighborFinset G S.val I) (relNeighborFinset G T.val I) :=
  (compatible_disjoint_union_relNeighborFinset h).mono
    Finset.subset_union_right Finset.subset_union_right

lemma not_adj_of_compatible {G : SimpleGraph V} {I : Finset V} {S T : Polymer G I}
    (h : S.Compatible T) {u v : V} (hu : u ∈ S.val ∪ relNeighborFinset G S.val I)
    (hv : v ∈ T.val ∪ relNeighborFinset G T.val I) : ¬ G.Adj u v := fun hadj ↦ by
  apply h.2; rw [isTwoLinked_def, union_relNeighbor_coe S T]
  exact SimpleGraph.connected_induce_union S.twoLinked.preconnected T.twoLinked.preconnected
    hu hv hadj

alias Compatible.irrefl := compatible_irrefl
alias Compatible.symm := compatible_symm
alias Compatible.disjoint := compatible_disjoint
alias Compatible.disjoint_relNeighborFinset := compatible_disjoint_relNeighborFinset

/-- The polymer weight $w(S) = 2^{-|N_G(S, I)|}$. -/
noncomputable def weight (G : SimpleGraph V) (I : Finset V) (S : Polymer G I) : ℝ :=
  (2 : ℝ)⁻¹ ^ (relNeighborFinset G S.val I).card

/-- Definitional unfolding of `Polymer.weight`. -/
lemma weight_def (G : SimpleGraph V) (I : Finset V) (S : Polymer G I) :
    weight G I S = (2 : ℝ)⁻¹ ^ (relNeighborFinset G S.val I).card := by rfl

lemma weight_pos (G : SimpleGraph V) (I : Finset V) (S : Polymer G I) :
    0 < weight G I S := by rw [weight_def]; positivity

end Polymer

noncomputable instance instFintypeCompatiblePolymers (G : SimpleGraph V) (I : Finset V) :
    Fintype
      {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible} := by
  classical exact Subtype.fintype _

/-- The partition function $Z_{\mathcal{P}(G, I)} = \sum_{\mathcal{S}} \prod_{S \in \mathcal{S}}
w(S)$, summed over all finsets $\mathcal{S}$ of pairwise compatible polymers. -/
noncomputable def polymerPartitionFunction (G : SimpleGraph V) (I : Finset V) : ℝ :=
  ∑ 𝒮 : {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible},
    ∏ S ∈ 𝒮.1, Polymer.weight G I S

/-- Definitional unfolding of `polymerPartitionFunction`. -/
lemma polymerPartitionFunction_def (G : SimpleGraph V) (I : Finset V) :
    polymerPartitionFunction G I =
      ∑ 𝒮 : {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible},
        ∏ S ∈ 𝒮.1, Polymer.weight G I S := by rfl

end PolymerModel

/-! ### 2. Independent-Set Bijection and Merrifield–Simmons Factorization -/

section Bijection

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma indepFinset_map_subset_compl {G : SimpleGraph V} {I : Finset V}
    (A : (G.induce (Iᶜ : Set V)).indepFinsets) :
    A.1.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.univ \ I := fun _ hv ↦ by
  rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩

private lemma indepFinset_map_isIndep {G : SimpleGraph V} {I : Finset V}
    (A : (G.induce (Iᶜ : Set V)).indepFinsets) :
    G.IsIndepSet ((A.1.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  intro _ hu _ hv huv hadj
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
  exact ((SimpleGraph.mem_indepFinsets _ _).mp A.2) hx hy
    (fun h ↦ huv (congrArg Subtype.val h)) hadj

private lemma relNeighborFinset_biUnion_polymer (G : SimpleGraph V) (I : Finset V)
    (𝒮 : Finset (Polymer G I)) :
    relNeighborFinset G (𝒮.biUnion Polymer.val) I =
      𝒮.biUnion fun S ↦ relNeighborFinset G S.val I := by
  classical
  have h1 : 𝒮.biUnion Polymer.val = (𝒮.image Polymer.val).biUnion id := by ext; simp
  have h2 : (𝒮.image Polymer.val).biUnion (fun S ↦ relNeighborFinset G S I) =
      𝒮.biUnion fun S ↦ relNeighborFinset G S.val I := by ext; simp
  rw [h1, relNeighborFinset_biUnion_left G (𝒮.image Polymer.val) I fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨S, _, rfl⟩; exact S.disjoint_left, h2]

private noncomputable def compVal (G : SimpleGraph V) (I A₀ : Finset V)
    (c : (G.induce ((A₀ ∪ relNeighborFinset G A₀ I : Finset V) : Set V)).ConnectedComponent) :
    Finset V := by
  classical
  exact A₀.filter fun v ↦ ∃ hv : v ∈ A₀ ∪ relNeighborFinset G A₀ I,
    (G.induce ((A₀ ∪ relNeighborFinset G A₀ I : Finset V) : Set V)).connectedComponentMk
      ⟨v, hv⟩ = c

private lemma mem_compVal {G : SimpleGraph V} {I A₀ : Finset V}
    {c : (G.induce ((A₀ ∪ relNeighborFinset G A₀ I : Finset V) : Set V)).ConnectedComponent}
    {v : V} :
    v ∈ compVal G I A₀ c ↔ ∃ hv : v ∈ A₀,
      (G.induce ((A₀ ∪ relNeighborFinset G A₀ I : Finset V) : Set V)).connectedComponentMk
        ⟨v, Finset.mem_union_left _ hv⟩ = c := by
  classical
  simp only [compVal, Finset.mem_filter]
  exact ⟨fun ⟨hvA, _, hc⟩ ↦ ⟨hvA, hc⟩, fun ⟨hvA, hc⟩ ↦ ⟨hvA, Finset.mem_union_left _ hvA, hc⟩⟩

private lemma compVal_subset {G : SimpleGraph V} {I A₀ : Finset V}
    (c : (G.induce ((A₀ ∪ relNeighborFinset G A₀ I : Finset V) : Set V)).ConnectedComponent) :
    compVal G I A₀ c ⊆ A₀ := by classical exact Finset.filter_subset _ _

private lemma compVal_isTwoLinked {G : SimpleGraph V} {I A₀ : Finset V}
    (hAsub : A₀ ⊆ Finset.univ \ I)
    (c : (G.induce ((A₀ ∪ relNeighborFinset G A₀ I : Finset V) : Set V)).ConnectedComponent) :
    isTwoLinked G I (compVal G I A₀ c) := by
  classical
  let U := A₀ ∪ relNeighborFinset G A₀ I
  let H := G.induce (U : Set V)
  let Cverts := U.filter fun v ↦ ∃ hv : v ∈ U, H.connectedComponentMk ⟨v, hv⟩ = c
  have hsupp : compVal G I A₀ c ∪ relNeighborFinset G (compVal G I A₀ c) I = Cverts := by
    ext u; rw [Finset.mem_union, mem_compVal, mem_relNeighborFinset, Finset.mem_filter]
    constructor
    · rintro (⟨huA, hmk⟩ | ⟨⟨v, hvS, hadj⟩, _, huI⟩)
      · exact ⟨Finset.mem_union_left _ huA, Finset.mem_union_left _ huA, hmk⟩
      · obtain ⟨hvA, hmk⟩ := mem_compVal.mp hvS
        have huU : u ∈ U := Finset.mem_union_right _ <| (mem_relNeighborFinset G A₀ I u).mpr
          ⟨⟨v, hvA, hadj⟩, fun huA ↦ (Finset.mem_sdiff.mp (hAsub huA)).2 huI, huI⟩
        have hadjH : H.Adj ⟨v, Finset.mem_union_left _ hvA⟩ ⟨u, huU⟩ := hadj
        exact ⟨huU, huU,
          hmk ▸ (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjH).symm⟩
    · rintro ⟨huU, _, hmk⟩
      rcases Finset.mem_union.mp huU with huA | huN
      · exact Or.inl ⟨huA, hmk⟩
      · right
        obtain ⟨⟨v, hvA, hadj⟩, _, huI⟩ := (mem_relNeighborFinset G A₀ I u).mp huN
        have hadjH : H.Adj ⟨v, Finset.mem_union_left _ hvA⟩ ⟨u, huU⟩ := hadj
        have hmkv : H.connectedComponentMk ⟨v, Finset.mem_union_left _ hvA⟩ = c :=
          hmk ▸ SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjH
        exact ⟨⟨v, mem_compVal.mpr ⟨hvA, hmkv⟩, hadj⟩,
          fun h ↦ (Finset.mem_sdiff.mp (hAsub (compVal_subset c h))).2 huI, huI⟩
  rw [isTwoLinked_def, hsupp]
  let e : c.toSimpleGraph ≃g G.induce (Cverts : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨x.1.2, x.1.2, x.2⟩)⟩
      invFun := fun y ↦
        ⟨⟨y.1, (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).1⟩,
          (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2.choose_spec⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact (SimpleGraph.Iso.connected_iff e).mp c.connected_toSimpleGraph

private noncomputable def compPolymer (G : SimpleGraph V) (I : Finset V)
    (A : (G.induce (Iᶜ : Set V)).indepFinsets)
    (c : (G.induce ((A.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      relNeighborFinset G (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) I : Finset V) :
        Set V)).ConnectedComponent) : Polymer G I :=
  ⟨compVal G I (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) c,
    (compVal_subset c).trans (indepFinset_map_subset_compl A),
    (indepFinset_map_isIndep A).mono (Finset.coe_subset.mpr (compVal_subset c)),
    compVal_isTwoLinked (indepFinset_map_subset_compl A) c⟩

/-- The forward map $\Phi$ mapping an independent set $A \in \mathcal{I}(G[\overline{I}])$ to
the finset of pairwise compatible polymers given by the connected components of
$G[A \cup N_G(A, I)]$. -/
noncomputable def indepComplToPolymers (G : SimpleGraph V) (I : Finset V)
    (A : (G.induce (Iᶜ : Set V)).indepFinsets) :
    {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible} := by
  classical
  let A₀ := A.1.map ⟨Subtype.val, Subtype.val_injective⟩
  let U := A₀ ∪ relNeighborFinset G A₀ I
  refine ⟨Finset.univ.image (compPolymer G I A), ?_⟩
  intro S hS T hT hne
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hS hT
  rcases hS with ⟨c₁, rfl⟩; rcases hT with ⟨c₂, rfl⟩
  have hcne : c₁ ≠ c₂ := fun h ↦ hne (congrArg (compPolymer G I A) h)
  refine ⟨(indepFinset_map_isIndep A).mono (Finset.coe_subset.mpr
    (Finset.union_subset (compVal_subset c₁) (compVal_subset c₂))), ?_⟩
  intro htwo
  obtain ⟨v₁, hv₁⟩ := (compPolymer G I A c₁).nonempty
  obtain ⟨v₂, hv₂⟩ := (compPolymer G I A c₂).nonempty
  obtain ⟨hv₁A, hmk₁⟩ := mem_compVal.mp hv₁
  obtain ⟨hv₂A, hmk₂⟩ := mem_compVal.mp hv₂
  let W := (compVal G I A₀ c₁ ∪ compVal G I A₀ c₂) ∪
    relNeighborFinset G (compVal G I A₀ c₁ ∪ compVal G I A₀ c₂) I
  have hWU : (W : Set V) ⊆ (U : Set V) := fun x hx ↦ by
    simp only [Finset.mem_coe, W, Finset.mem_union] at hx
    rcases hx with (hx₁ | hx₂) | hxN
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (compVal_subset c₁ hx₁))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (compVal_subset c₂ hx₂))
    · obtain ⟨⟨v, hv, hadj⟩, _, hxI⟩ := (mem_relNeighborFinset G _ I x).mp hxN
      have hvA : v ∈ A₀ := (Finset.mem_union.mp hv).elim
        (fun h ↦ compVal_subset c₁ h) (fun h ↦ compVal_subset c₂ h)
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        ((mem_relNeighborFinset G A₀ I x).mpr ⟨⟨v, hvA, hadj⟩,
          fun h ↦ (Finset.mem_sdiff.mp (indepFinset_map_subset_compl A h)).2 hxI, hxI⟩))
  have hreachW : (G.induce (W : Set V)).Reachable
      ⟨v₁, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hv₁))⟩
      ⟨v₂, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hv₂))⟩ :=
    htwo.preconnected _ _
  exact hcne (hmk₁.symm.trans ((SimpleGraph.ConnectedComponent.sound
    (hreachW.map (SimpleGraph.induceHomOfLE G hWU).toHom)).trans hmk₂))

/-- The inverse map $\Psi$ mapping a finset $\mathcal{S}$ of pairwise compatible polymers to
their union $\bigcup_{S \in \mathcal{S}} S$ as an independent set in $G[\overline{I}]$. -/
noncomputable def polymersToIndepCompl (G : SimpleGraph V) (I : Finset V)
    (𝒮 : {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible}) :
    (G.induce (Iᶜ : Set V)).indepFinsets :=
  ⟨(𝒮.1.biUnion Polymer.val).subtype (· ∈ (Iᶜ : Set V)), by
    rw [SimpleGraph.mem_indepFinsets]
    intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_biUnion] at hx hy
    obtain ⟨S, hS, hxS⟩ := hx; obtain ⟨T, hT, hyT⟩ := hy
    by_cases hST : S = T
    · subst hST; exact S.isIndep hxS hyT (Subtype.coe_ne_coe.mpr hxy) hadj
    · exact (𝒮.2 hS hT hST).1 (Finset.mem_coe.mpr (Finset.mem_union_left _ hxS))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ hyT)) (Subtype.coe_ne_coe.mpr hxy) hadj⟩

lemma polymersToIndepCompl_val (G : SimpleGraph V) (I : Finset V)
    (𝒮 : {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible}) :
    (polymersToIndepCompl G I 𝒮).1 =
      (𝒮.1.biUnion Polymer.val).subtype (· ∈ (Iᶜ : Set V)) := by rfl

@[simp]
lemma polymersToIndepCompl_map_val (G : SimpleGraph V) (I : Finset V)
    (𝒮 : {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible}) :
    (polymersToIndepCompl G I 𝒮).1.map ⟨Subtype.val, Subtype.val_injective⟩ =
      𝒮.1.biUnion Polymer.val := by
  ext v
  simp only [polymersToIndepCompl, Finset.mem_map, Finset.mem_subtype,
    Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right,
    Finset.mem_biUnion]
  exact ⟨fun ⟨_, S, hS, hvS⟩ ↦ ⟨S, hS, hvS⟩,
    fun ⟨S, hS, hvS⟩ ↦ ⟨S.mem_compl hvS, S, hS, hvS⟩⟩

private lemma walk_stay_in_polymer_support {G : SimpleGraph V} {I : Finset V}
    {𝒮 : {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible}}
    {S : Polymer G I} (hS : S ∈ 𝒮.1)
    {x y : ↥((𝒮.1.biUnion Polymer.val ∪
      relNeighborFinset G (𝒮.1.biUnion Polymer.val) I : Finset V) : Set V)}
    (p : (G.induce ((𝒮.1.biUnion Polymer.val ∪
      relNeighborFinset G (𝒮.1.biUnion Polymer.val) I : Finset V) : Set V)).Walk x y)
    (hx : x.1 ∈ S.val ∪ relNeighborFinset G S.val I) :
    y.1 ∈ S.val ∪ relNeighborFinset G S.val I := by
  induction p with
  | nil => exact hx
  | @cons a b c hadj p' ih =>
    refine ih ?_
    have hbU := b.2
    rw [Finset.mem_coe, Finset.mem_union] at hbU
    obtain ⟨T, hT, hbT⟩ : ∃ T ∈ 𝒮.1, b.1 ∈ T.val ∪ relNeighborFinset G T.val I := by
      rcases hbU with hbA | hbN
      · obtain ⟨T, hT, hbT⟩ := Finset.mem_biUnion.mp hbA
        exact ⟨T, hT, Finset.mem_union_left _ hbT⟩
      · have hbN' : b.1 ∈ 𝒮.1.biUnion fun S ↦ relNeighborFinset G S.val I :=
          relNeighborFinset_biUnion_polymer G I 𝒮.1 ▸ hbN
        obtain ⟨T, hT, hbT⟩ := Finset.mem_biUnion.mp hbN'
        exact ⟨T, hT, Finset.mem_union_right _ hbT⟩
    by_cases hST : S = T
    · exact hST ▸ hbT
    · exact False.elim (Polymer.not_adj_of_compatible (𝒮.2 hS hT hST) hx hbT hadj)

private lemma compPolymer_eq_of_mem {G : SimpleGraph V} {I : Finset V}
    {𝒮 : {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible}}
    {S : Polymer G I} (hS : S ∈ 𝒮.1) {v₀ : V} (hv₀ : v₀ ∈ S.val) :
    let A := polymersToIndepCompl G I 𝒮
    let A₀ := A.1.map ⟨Subtype.val, Subtype.val_injective⟩
    let U := A₀ ∪ relNeighborFinset G A₀ I
    compPolymer G I A ((G.induce (U : Set V)).connectedComponentMk
      ⟨v₀, Finset.mem_union_left _ (by
        dsimp only [A₀]; rw [polymersToIndepCompl_map_val]
        exact Finset.mem_biUnion.mpr ⟨S, hS, hv₀⟩)⟩) = S := by
  intro A A₀ U
  have hA₀ : A₀ = 𝒮.1.biUnion Polymer.val := polymersToIndepCompl_map_val G I 𝒮
  have hv₀U : v₀ ∈ U := Finset.mem_union_left _ (hA₀ ▸ Finset.mem_biUnion.mpr ⟨S, hS, hv₀⟩)
  refine Polymer.ext (Finset.ext fun v ↦ ?_)
  change v ∈ compVal G I A₀ ((G.induce (U : Set V)).connectedComponentMk ⟨v₀, hv₀U⟩) ↔ v ∈ S.val
  rw [mem_compVal]
  constructor
  · rintro ⟨hvA, hmk⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hmk.symm
    have hU : (U : Set V) ⊆ ((𝒮.1.biUnion Polymer.val ∪
        relNeighborFinset G (𝒮.1.biUnion Polymer.val) I : Finset V) : Set V) := by
      intro x hx; rw [Finset.mem_coe] at hx ⊢; dsimp only [U] at hx; rwa [hA₀] at hx
    let p' := p.map (SimpleGraph.induceHomOfLE G hU).toHom
    rcases Finset.mem_union.mp (walk_stay_in_polymer_support hS p' (Finset.mem_union_left _ hv₀))
        with hvS | hvN
    · exact hvS
    · obtain ⟨T, _, hvT⟩ := Finset.mem_biUnion.mp (hA₀ ▸ hvA)
      exact False.elim (T.mem_compl hvT ((relNeighborFinset_subset_right G S.val I) hvN))
  · intro hvS
    refine ⟨hA₀ ▸ Finset.mem_biUnion.mpr ⟨S, hS, hvS⟩, ?_⟩
    have hBU : ((S.val ∪ relNeighborFinset G S.val I : Finset V) : Set V) ⊆ (U : Set V) :=
      fun x hx ↦ by
        rw [Finset.mem_coe, Finset.mem_union] at hx
        refine Finset.mem_coe.mpr ?_
        dsimp only [U]; rw [hA₀]
        rcases hx with hxS | hxN
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS, hxS⟩)
        · rw [Finset.mem_union, relNeighborFinset_biUnion_polymer]
          exact Or.inr (Finset.mem_biUnion.mpr ⟨S, hS, hxN⟩)
    have hreachB : (G.induce ((S.val ∪ relNeighborFinset G S.val I : Finset V) : Set V)).Reachable
        ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ hvS)⟩
        ⟨v₀, Finset.mem_coe.mpr (Finset.mem_union_left _ hv₀)⟩ := S.twoLinked.preconnected _ _
    exact SimpleGraph.ConnectedComponent.sound
      (hreachB.map (SimpleGraph.induceHomOfLE G hBU).toHom)

/-- Bijection between independent sets in $G[\overline{I}]$ and finsets of pairwise compatible
polymers in $\mathcal{P}(G, I)$. -/
noncomputable def indepComplPolymersEquiv (G : SimpleGraph V) (I : Finset V) :
    (G.induce (Iᶜ : Set V)).indepFinsets ≃
      {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible} where
  toFun := indepComplToPolymers G I
  invFun := polymersToIndepCompl G I
  left_inv A := by
    classical
    refine Subtype.ext (Finset.ext fun x ↦ ?_)
    simp only [polymersToIndepCompl, Finset.mem_subtype, Finset.mem_biUnion]
    change (∃ S ∈ (indepComplToPolymers G I A).1, x.1 ∈ S.val) ↔ x ∈ A.1
    simp only [indepComplToPolymers, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    constructor
    · rintro ⟨c, hx⟩
      rcases Finset.mem_map.mp (compVal_subset c hx) with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    · intro hxA
      let A₀ := A.1.map ⟨Subtype.val, Subtype.val_injective⟩
      have hxA₀ : x.1 ∈ A₀ := Finset.mem_map.mpr ⟨x, hxA, rfl⟩
      exact ⟨(G.induce ((A₀ ∪ relNeighborFinset G A₀ I : Finset V) : Set V)).connectedComponentMk
        ⟨x.1, Finset.mem_union_left _ hxA₀⟩, mem_compVal.mpr ⟨hxA₀, rfl⟩⟩
  right_inv 𝒮 := by
    classical
    refine Subtype.ext (Finset.ext fun R ↦ ?_)
    let A := polymersToIndepCompl G I 𝒮
    let A₀ := A.1.map ⟨Subtype.val, Subtype.val_injective⟩
    let U := A₀ ∪ relNeighborFinset G A₀ I
    have hA₀ : A₀ = 𝒮.1.biUnion Polymer.val := polymersToIndepCompl_map_val G I 𝒮
    change R ∈ Finset.univ.image (compPolymer G I A) ↔ R ∈ 𝒮.1
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c, _, rfl⟩
      obtain ⟨v₀, hv₀⟩ := (compPolymer G I A c).nonempty
      obtain ⟨hv₀A, hc⟩ := mem_compVal.mp hv₀
      have hv₀S' : v₀ ∈ 𝒮.1.biUnion Polymer.val := by rwa [← hA₀]
      obtain ⟨S, hS, hv₀S⟩ := Finset.mem_biUnion.mp hv₀S'
      have hceq : c = (G.induce (U : Set V)).connectedComponentMk
          ⟨v₀, Finset.mem_union_left _ (by
            dsimp only [A₀]; rw [polymersToIndepCompl_map_val]
            exact Finset.mem_biUnion.mpr ⟨S, hS, hv₀S⟩)⟩ := hc.symm
      rw [hceq, compPolymer_eq_of_mem hS hv₀S]
      exact hS
    · intro hS
      obtain ⟨v₀, hv₀⟩ := R.nonempty
      refine ⟨(G.induce (U : Set V)).connectedComponentMk
        ⟨v₀, Finset.mem_union_left _ (by rw [hA₀]; exact Finset.mem_biUnion.mpr ⟨R, hS, hv₀⟩)⟩,
        Finset.mem_univ _, compPolymer_eq_of_mem hS hv₀⟩

@[simp, grind =]
lemma indepComplPolymersEquiv_apply (G : SimpleGraph V) (I : Finset V)
    (A : (G.induce (Iᶜ : Set V)).indepFinsets) :
    indepComplPolymersEquiv G I A = indepComplToPolymers G I A := by rfl

@[simp, grind =]
lemma indepComplPolymersEquiv_symm_apply (G : SimpleGraph V) (I : Finset V)
    (𝒮 : {𝒮 : Finset (Polymer G I) // (𝒮 : Set (Polymer G I)).Pairwise Polymer.Compatible}) :
    (indepComplPolymersEquiv G I).symm 𝒮 = polymersToIndepCompl G I 𝒮 := by rfl

/-- Partition-function identity: for any independent set $I$ of $G$,
$|\mathcal{I}(G)| = 2^{|I|} Z_{\mathcal{P}(G, I)}$. -/
theorem merrifieldSimmonsIndex_eq_two_pow_mul_polymerPartitionFunction (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (G.merrifieldSimmonsIndex : ℝ) = (2 : ℝ) ^ I.card * polymerPartitionFunction G I := by
  rw [merrifieldSimmonsIndex_eq_sum_indep_compl_real G hI, polymerPartitionFunction_def,
    ← Finset.sum_coe_sort ((G.induce (Iᶜ : Set V)).indepFinsets), Finset.mul_sum]
  refine Fintype.sum_equiv (indepComplPolymersEquiv G I) _ _ fun A ↦ ?_
  have hA₀ : A.1.map ⟨Subtype.val, Subtype.val_injective⟩ =
      (indepComplPolymersEquiv G I A).1.biUnion Polymer.val := by
    conv_lhs => rw [← Equiv.symm_apply_apply (indepComplPolymersEquiv G I) A]
    rw [indepComplPolymersEquiv_symm_apply, polymersToIndepCompl_map_val]
  have hcard : (relNeighborFinset G (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) I).card =
      ∑ S ∈ (indepComplPolymersEquiv G I A).1, (relNeighborFinset G S.val I).card := by
    rw [hA₀, relNeighborFinset_biUnion_polymer, Finset.card_biUnion]
    exact fun S hS T hT hST ↦
      Polymer.compatible_disjoint_relNeighborFinset ((indepComplPolymersEquiv G I A).2 hS hT hST)
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv,
    ← inv_pow, hcard, ← Finset.prod_pow_eq_pow_sum]
  congr 1

end Bijection

/-! ### 3. Incompatibility Graph, Ursell Function, and Clusters -/

section ClusterExpansionDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The incompatibility graph $H_\Gamma$ on `Fin k` associated with a polymer tuple $\Gamma$:
$i \neq j$ are adjacent iff $\Gamma_i \not\sim \Gamma_j$. -/
noncomputable def incompatGraph {G : SimpleGraph V} {I : Finset V} {k : ℕ}
    (Γ : Fin k → Polymer G I) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ ¬ Polymer.Compatible (Γ i) (Γ j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ h.2 hc.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma incompatGraph_adj {G : SimpleGraph V} {I : Finset V} {k : ℕ}
    (Γ : Fin k → Polymer G I) (i j : Fin k) :
    (incompatGraph Γ).Adj i j ↔ i ≠ j ∧ ¬ Polymer.Compatible (Γ i) (Γ j) := by rfl

/-- The Ursell function $\phi(H) = \frac{1}{|V(H)|!} \sum_{F \subseteq H} (-1)^{|E(F)|}$, summed
over all spanning connected subgraphs $F$ of $H$. -/
noncomputable def ursellFunction {W : Type*} [Fintype W] (H : SimpleGraph W) : ℝ := by
  classical
  exact (1 / ((Fintype.card W).factorial : ℝ)) *
    ∑ E ∈ H.edgeFinset.powerset.filter (fun E : Finset (Sym2 W) ↦
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 W))).Connected), (-1 : ℝ) ^ E.card

/-- Definitional unfolding of `ursellFunction`. -/
lemma ursellFunction_def {W : Type*} [Fintype W] (H : SimpleGraph W) [Fintype H.edgeSet]
    [DecidablePred fun E : Finset (Sym2 W) ↦
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 W))).Connected] :
    ursellFunction H =
      (1 / ((Fintype.card W).factorial : ℝ)) *
        ∑ E ∈ H.edgeFinset.powerset.filter (fun E : Finset (Sym2 W) ↦
          (SimpleGraph.fromEdgeSet (E : Set (Sym2 W))).Connected), (-1 : ℝ) ^ E.card := by
  classical
  dsimp [ursellFunction]
  congr 2; ext E
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    SimpleGraph.mem_edgeFinset]

private def fromEdgeSet_map_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (E : Finset (Sym2 W₁)) :
    SimpleGraph.fromEdgeSet (E : Set (Sym2 W₁)) ≃g
      SimpleGraph.fromEdgeSet ((E.map e.toEquiv.toEmbedding.sym2Map : Finset (Sym2 W₂)) :
        Set (Sym2 W₂)) where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.sym2Map_apply, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨⟨x, hx, hxy⟩, hne⟩
      have hmk : Sym2.map e x = Sym2.map e s(u, v) := hxy.trans (Sym2.map_mk e u v).symm
      rw [(Sym2.map.injective e.injective).eq_iff] at hmk
      exact ⟨hmk ▸ hx, fun huv ↦ hne (congrArg e huv)⟩
    · rintro ⟨hmem, hne⟩
      exact ⟨⟨s(u, v), hmem, Sym2.map_mk e u v⟩, e.injective.ne hne⟩

/-- Graph isomorphisms preserve `ursellFunction`. -/
lemma ursellFunction_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    ursellFunction H₁ = ursellFunction H₂ := by
  classical
  rw [ursellFunction_def, ursellFunction_def, e.card_eq]
  congr 1
  have hinv : ∀ z : Sym2 W₂,
      Sym2.map (e.toEquiv.toEmbedding : W₁ → W₂)
        (Sym2.map (e.symm.toEquiv.toEmbedding : W₂ → W₁) z) = z := fun z ↦ by
    induction z with | h a b => simp
  have hsym2_id : ∀ F : Finset (Sym2 W₂),
      (F.map e.symm.toEquiv.toEmbedding.sym2Map).map e.toEquiv.toEmbedding.sym2Map = F :=
    fun F ↦ by
      ext x
      simp only [Finset.mem_map, Function.Embedding.sym2Map_apply]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hy2⟩ ↦ by rw [← hy2, hinv]; exact hy,
        fun hx ↦ ⟨Sym2.map e.symm.toEquiv.toEmbedding x, ⟨x, hx, rfl⟩, hinv x⟩⟩
  refine Finset.sum_bij (fun E _ ↦ E.map e.toEquiv.toEmbedding.sym2Map) ?_ ?_ ?_ ?_
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE ⊢
    refine ⟨fun x hx ↦ ?_, (SimpleGraph.Iso.connected_iff (fromEdgeSet_map_iso e E)).mp hE.2⟩
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr
      (e.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp (hE.1 hy)))
  · exact fun _ _ _ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding.sym2Map h
  · intro F hF
    rw [Finset.mem_filter, Finset.mem_powerset] at hF
    refine ⟨F.map e.symm.toEquiv.toEmbedding.sym2Map, ?_, hsym2_id F⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr
        (e.symm.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp (hF.1 hy)))
    · have hiso := fromEdgeSet_map_iso e (F.map e.symm.toEquiv.toEmbedding.sym2Map)
      rw [hsym2_id F] at hiso
      exact (SimpleGraph.Iso.connected_iff hiso).mpr hF.2
  · exact fun E _ ↦ by rw [Finset.card_map]

lemma ursellFunction_not_connected {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : ¬ H.Connected) : ursellFunction H = 0 := by
  classical
  rw [ursellFunction_def]
  have hemp : H.edgeFinset.powerset.filter
      (fun E : Finset (Sym2 W) ↦ (SimpleGraph.fromEdgeSet (E : Set (Sym2 W))).Connected) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro E hE hconn
    have hle : SimpleGraph.fromEdgeSet (E : Set (Sym2 W)) ≤ H := by
      rw [SimpleGraph.fromEdgeSet_le]
      intro e he
      exact SimpleGraph.mem_edgeFinset.mp ((Finset.mem_powerset.mp hE) (Finset.mem_coe.mp he.1))
    exact hH (hconn.mono hle)
  rw [hemp, Finset.sum_empty, mul_zero]

lemma ursellFunction_subsingleton {W : Type*} [Fintype W] [Subsingleton W] [Nonempty W]
    (H : SimpleGraph W) : ursellFunction H = 1 := by
  classical
  rw [ursellFunction_def]
  have hcard : Fintype.card W = 1 :=
    (Fintype.card_le_one_iff_subsingleton.mpr ‹_›).antisymm Fintype.card_pos
  have hedge : H.edgeFinset = ∅ := SimpleGraph.edgeFinset_eq_empty.mpr (Subsingleton.elim H ⊥)
  have hconn : (⊥ : SimpleGraph W).Connected := SimpleGraph.Connected.of_subsingleton
  rw [hedge, Finset.powerset_empty, Finset.filter_singleton, hcard]
  simp [hconn]

@[simp]
lemma ursellFunction_fin_one (H : SimpleGraph (Fin 1)) : ursellFunction H = 1 :=
  ursellFunction_subsingleton H

@[simp]
lemma ursellFunction_top_fin_two : ursellFunction (⊤ : SimpleGraph (Fin 2)) = -1 / 2 := by
  classical
  rw [ursellFunction_def]
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
    ext e
    induction e with | h a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
      Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide
  have hpow : ({s(0, 1)} : Finset (Sym2 (Fin 2))).powerset = {∅, {s(0, 1)}} := by decide
  have hnot : ¬ (⊥ : SimpleGraph (Fin 2)).Connected := SimpleGraph.not_connected_bot
  have hconn : (SimpleGraph.fromEdgeSet ({s(0, 1)} : Set (Sym2 (Fin 2)))).Connected := by
    have htop : SimpleGraph.fromEdgeSet ({s(0, 1)} : Set (Sym2 (Fin 2))) = ⊤ := by
      ext a b
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, SimpleGraph.top_adj]
      fin_cases a <;> fin_cases b <;> decide
    rw [htop]; exact SimpleGraph.connected_top
  rw [hedge, hpow, Finset.filter_insert, Finset.filter_singleton]
  simp [hnot, hconn]
  norm_num

lemma ursellFunction_eq_neg_half_of_card_two {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hcard : Fintype.card W = 2) (hconn : H.Connected) : ursellFunction H = -1 / 2 := by
  classical
  have htop : H = ⊤ := by
    rw [eq_top_iff]; intro u v huv
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact False.elim (huv rfl)
    | @cons _ w _ hadj p' =>
      have hwv : w = v := by
        have huniv : ({u, v} : Finset W) = Finset.univ := Finset.eq_of_subset_of_card_le
          (Finset.subset_univ _) (by rw [Finset.card_pair huv, Finset.card_univ, hcard])
        have hmem : w ∈ ({u, v} : Finset W) := huniv ▸ Finset.mem_univ w
        rcases Finset.mem_insert.mp hmem with rfl | hw'
        · exact False.elim (H.ne_of_adj hadj rfl)
        · exact Finset.mem_singleton.mp hw'
      exact hwv ▸ hadj
  let e : H ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Fintype.equivFinOfCardEq hcard
      map_rel_iff' := fun {u v} ↦ by rw [htop]; simp }
  rw [ursellFunction_congr e, ursellFunction_top_fin_two]

/-- A cluster of $\mathcal{P}(G, I)$: a nonempty tuple $\Gamma = (S_1, \ldots, S_k)$ of polymers
whose incompatibility graph $H_\Gamma$ is connected. -/
structure PolymerCluster (G : SimpleGraph V) (I : Finset V) where
  /-- Length $k \ge 1$ of the polymer tuple. -/
  len : {k : ℕ // 1 ≤ k}
  /-- The polymer tuple $\Gamma : \mathrm{Fin}\, k \to \mathcal{P}(G, I)$. -/
  polymers : Fin len.1 → Polymer G I
  /-- Connectivity of the incompatibility graph $H_\Gamma$. -/
  connected : (incompatGraph polymers).Connected

namespace PolymerCluster

@[ext (iff := false)]
lemma ext {G : SimpleGraph V} {I : Finset V} {Γ₁ Γ₂ : PolymerCluster G I}
    (hlen : Γ₁.len.1 = Γ₂.len.1)
    (hpoly : ∀ i : Fin Γ₁.len.1, Γ₁.polymers i = Γ₂.polymers (Fin.cast hlen i)) :
    Γ₁ = Γ₂ := by
  rcases Γ₁ with ⟨⟨k₁, hk₁⟩, p₁, hc₁⟩; rcases Γ₂ with ⟨⟨k₂, hk₂⟩, p₂, hc₂⟩
  dsimp only at hlen hpoly; subst hlen
  have hp : p₁ = p₂ := funext fun i ↦ by simpa using hpoly i
  subst hp; rfl

/-- The size $\|\Gamma\| = \sum_{i=1}^k |S_i|$ of a polymer cluster. -/
noncomputable def size {G : SimpleGraph V} {I : Finset V} (Γ : PolymerCluster G I) : ℕ :=
  ∑ i : Fin Γ.len.1, (Γ.polymers i).val.card

lemma size_def {G : SimpleGraph V} {I : Finset V} (Γ : PolymerCluster G I) :
    Γ.size = ∑ i : Fin Γ.len.1, (Γ.polymers i).val.card := by rfl

lemma len_le_size {G : SimpleGraph V} {I : Finset V} (Γ : PolymerCluster G I) :
    Γ.len.1 ≤ Γ.size := by
  rw [size_def]
  calc Γ.len.1 = ∑ _i : Fin Γ.len.1, 1 := by simp
    _ ≤ ∑ i : Fin Γ.len.1, (Γ.polymers i).val.card :=
      Finset.sum_le_sum fun i _ ↦ (Γ.polymers i).card_pos

end PolymerCluster

/-- A size-`r` cluster $\Gamma \in \mathcal{C}_r(\mathcal{P}(G, I))$ represented with bounded
tuple length $1 \le k \le r$ so the family admits a `Fintype` instance. -/
structure PolymerClusterAt (G : SimpleGraph V) (I : Finset V) (r : ℕ) where
  /-- Length $k$ with $1 \le k \le r$. -/
  len : {k : ℕ // 1 ≤ k ∧ k ≤ r}
  /-- The polymer tuple $\Gamma : \mathrm{Fin}\, k \to \mathcal{P}(G, I)$. -/
  polymers : Fin len.1 → Polymer G I
  /-- Connectivity of the incompatibility graph $H_\Gamma$. -/
  connected : (incompatGraph polymers).Connected
  /-- Total size $\sum_{i=1}^k |S_i| = r$. -/
  size_eq : ∑ i : Fin len.1, (polymers i).val.card = r

namespace PolymerClusterAt

@[ext (iff := false)]
lemma ext {G : SimpleGraph V} {I : Finset V} {r : ℕ}
    {Γ₁ Γ₂ : PolymerClusterAt G I r} (hlen : Γ₁.len.1 = Γ₂.len.1)
    (hpoly : ∀ i : Fin Γ₁.len.1, Γ₁.polymers i = Γ₂.polymers (Fin.cast hlen i)) :
    Γ₁ = Γ₂ := by
  rcases Γ₁ with ⟨⟨k₁, hk₁⟩, p₁, hc₁, hs₁⟩; rcases Γ₂ with ⟨⟨k₂, hk₂⟩, p₂, hc₂, hs₂⟩
  dsimp only at hlen hpoly; subst hlen
  have hp : p₁ = p₂ := funext fun i ↦ by simpa using hpoly i
  subst hp; rfl

lemma ext_iff {G : SimpleGraph V} {I : Finset V} {r : ℕ} {Γ₁ Γ₂ : PolymerClusterAt G I r} :
    Γ₁ = Γ₂ ↔ ∃ hlen : Γ₁.len.1 = Γ₂.len.1,
      ∀ i : Fin Γ₁.len.1, Γ₁.polymers i = Γ₂.polymers (Fin.cast hlen i) :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, fun ⟨hlen, hpoly⟩ ↦ ext hlen hpoly⟩

lemma sigma_eq_iff {G : SimpleGraph V} {I : Finset V} {r : ℕ}
    (Γ₁ Γ₂ : PolymerClusterAt G I r) :
    (⟨Γ₁.len.1, Γ₁.polymers⟩ : Σ k : ℕ, (Fin k → Polymer G I)) =
      ⟨Γ₂.len.1, Γ₂.polymers⟩ ↔ Γ₁ = Γ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hlen : Γ₁.len.1 = Γ₂.len.1 := congrArg Sigma.fst h
  refine ext hlen fun i ↦ ?_
  rcases Γ₁ with ⟨⟨k₁, hk₁⟩, p₁, hc₁, hs₁⟩; rcases Γ₂ with ⟨⟨k₂, hk₂⟩, p₂, hc₂, hs₂⟩
  dsimp at h hlen ⊢; subst hlen
  have hp : p₁ = p₂ := eq_of_heq (Sigma.ext_iff.mp h).2
  subst hp; rfl

instance instDecidableEqPolymerClusterAt (G : SimpleGraph V) (I : Finset V) (r : ℕ) :
    DecidableEq (PolymerClusterAt G I r) := fun Γ₁ Γ₂ ↦
  decidable_of_iff
    ((⟨Γ₁.len.1, Γ₁.polymers⟩ : Σ k : ℕ, (Fin k → Polymer G I)) = ⟨Γ₂.len.1, Γ₂.polymers⟩)
    (sigma_eq_iff Γ₁ Γ₂)

noncomputable instance instFintypePolymerClusterAt (G : SimpleGraph V) (I : Finset V) (r : ℕ) :
    Fintype (PolymerClusterAt G I r) := by
  classical
  exact Fintype.ofEquiv
    {p : Σ k : Finset.Icc 1 r, (Fin k.1 → Polymer G I) //
      (incompatGraph p.2).Connected ∧ ∑ i : Fin p.1.1, (p.2 i).val.card = r}
    { toFun := fun p ↦ ⟨⟨p.1.1.1, Finset.mem_Icc.mp p.1.1.2⟩, p.1.2, p.2.1, p.2.2⟩
      invFun := fun Γ ↦
        ⟨⟨⟨Γ.len.1, Finset.mem_Icc.mpr Γ.len.2⟩, Γ.polymers⟩, Γ.connected, Γ.size_eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The cluster weight $\phi(H_\Gamma) \prod_{i=1}^k w(S_i)$ appearing in
$L_r(\mathcal{P}(G, I))$. -/
noncomputable def weight {G : SimpleGraph V} {I : Finset V} {r : ℕ}
    (Γ : PolymerClusterAt G I r) : ℝ :=
  ursellFunction (incompatGraph Γ.polymers) * ∏ i : Fin Γ.len.1, Polymer.weight G I (Γ.polymers i)

/-- Definitional unfolding of `PolymerClusterAt.weight`. -/
lemma weight_def {G : SimpleGraph V} {I : Finset V} {r : ℕ} (Γ : PolymerClusterAt G I r) :
    Γ.weight =
      ursellFunction (incompatGraph Γ.polymers) *
        ∏ i : Fin Γ.len.1, Polymer.weight G I (Γ.polymers i) := by rfl

end PolymerClusterAt

/-- Canonical bijection between `PolymerClusterAt G I r` and size-`r` arbitrary-length clusters
`{Γ : PolymerCluster G I // Γ.size = r}`. -/
def polymerClusterAtEquivPolymerCluster (G : SimpleGraph V) (I : Finset V) (r : ℕ) :
    PolymerClusterAt G I r ≃ {Γ : PolymerCluster G I // Γ.size = r} where
  toFun Γ := ⟨⟨⟨Γ.len.1, Γ.len.2.1⟩, Γ.polymers, Γ.connected⟩, Γ.size_eq⟩
  invFun Γ :=
    ⟨⟨Γ.1.len.1, Γ.1.len.2, Γ.1.len_le_size.trans_eq Γ.2⟩,
      Γ.1.polymers, Γ.1.connected, Γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma polymerClusterAtEquivPolymerCluster_apply (G : SimpleGraph V) (I : Finset V) (r : ℕ)
    (Γ : PolymerClusterAt G I r) :
    (polymerClusterAtEquivPolymerCluster G I r Γ).1 =
      ⟨⟨Γ.len.1, Γ.len.2.1⟩, Γ.polymers, Γ.connected⟩ := by rfl

/-- Canonical bijection between `PolymerClusterAt G I r` and arbitrary-length connected polymer
tuples of total size `r`. -/
def polymerClusterAtEquivTuple (G : SimpleGraph V) (I : Finset V) (r : ℕ) :
    PolymerClusterAt G I r ≃
      {p : Σ k : {k : ℕ // 1 ≤ k}, (Fin k.1 → Polymer G I) //
        (incompatGraph p.2).Connected ∧ ∑ i : Fin p.1.1, (p.2 i).val.card = r} where
  toFun Γ := ⟨⟨⟨Γ.len.1, Γ.len.2.1⟩, Γ.polymers⟩, Γ.connected, Γ.size_eq⟩
  invFun p :=
    have hk : p.1.1.1 ≤ r := by
      calc p.1.1.1 = ∑ _i : Fin p.1.1.1, 1 := by simp
        _ ≤ ∑ i : Fin p.1.1.1, (p.1.2 i).val.card :=
          Finset.sum_le_sum fun i _ ↦ (p.1.2 i).card_pos
        _ = r := p.2.2
    ⟨⟨p.1.1.1, p.1.1.2, hk⟩, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The $r$-th cluster expansion term
$L_r(\mathcal{P}(G, I)) = \sum_{\Gamma \in \mathcal{C}_r} \phi(H_\Gamma) \prod_{i=1}^k w(S_i)$.
-/
noncomputable def clusterExpansionTerm (G : SimpleGraph V) (I : Finset V) (r : ℕ) : ℝ :=
  ∑ Γ : PolymerClusterAt G I r,
    ursellFunction (incompatGraph Γ.polymers) *
      ∏ i : Fin Γ.len.1, Polymer.weight G I (Γ.polymers i)

/-- Definitional unfolding of `clusterExpansionTerm`. -/
lemma clusterExpansionTerm_def (G : SimpleGraph V) (I : Finset V) (r : ℕ) :
    clusterExpansionTerm G I r =
      ∑ Γ : PolymerClusterAt G I r,
        ursellFunction (incompatGraph Γ.polymers) *
          ∏ i : Fin Γ.len.1, Polymer.weight G I (Γ.polymers i) := by rfl

lemma clusterExpansionTerm_eq_sum_weight (G : SimpleGraph V) (I : Finset V) (r : ℕ) :
    clusterExpansionTerm G I r = ∑ Γ : PolymerClusterAt G I r, Γ.weight := by rfl

@[simp]
lemma clusterExpansionTerm_zero (G : SimpleGraph V) (I : Finset V) :
    clusterExpansionTerm G I 0 = 0 := by
  have : IsEmpty (PolymerClusterAt G I 0) := ⟨fun Γ ↦ by have := Γ.len.2; omega⟩
  rw [clusterExpansionTerm_def, Fintype.sum_empty]

end ClusterExpansionDefs

/-! ### 4. Graph Isomorphism Transport for Polymers and Cluster Expansion Terms -/

section IsoTransport

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma relNeighborFinset_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S I : Finset V) :
    relNeighborFinset H (S.map e.toEquiv.toEmbedding) (I.map e.toEquiv.toEmbedding) =
      (relNeighborFinset G S I).map e.toEquiv.toEmbedding := by
  ext w
  simp only [mem_relNeighborFinset, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨⟨v', ⟨v, hvS, rfl⟩, hadj⟩, hwS, ⟨u, huI, rfl⟩⟩
    exact ⟨u, ⟨⟨v, hvS, e.map_adj_iff.mp hadj⟩, fun huS ↦ hwS ⟨u, huS, rfl⟩, huI⟩, rfl⟩
  · rintro ⟨u, ⟨⟨v, hvS, hadj⟩, huS, huI⟩, rfl⟩
    exact ⟨⟨e v, ⟨v, hvS, rfl⟩, e.map_adj_iff.mpr hadj⟩,
      fun ⟨x, hxS, hxe⟩ ↦ huS (e.injective hxe ▸ hxS), ⟨u, huI, rfl⟩⟩

private lemma isTwoLinked_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I S : Finset V) :
    isTwoLinked H (I.map e.toEquiv.toEmbedding) (S.map e.toEquiv.toEmbedding) ↔
      isTwoLinked G I S := by
  rw [isTwoLinked_def, isTwoLinked_def, relNeighborFinset_map e S I, ← Finset.map_union]
  have hbij : Set.BijOn e ((S ∪ relNeighborFinset G S I : Finset V) : Set V)
      (((S ∪ relNeighborFinset G S I).map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    rw [Finset.coe_map]; exact e.toEquiv.injective.injOn.bijOn_image
  exact (SimpleGraph.Iso.connected_iff (e.induce hbij)).symm

private lemma finset_map_symm_map {V' W' : Type*} {G : SimpleGraph V'} {H : SimpleGraph W'}
    (e : G ≃g H) (S : Finset V') :
    (S.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = S := by
  ext v
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  refine ⟨fun ⟨_, ⟨u, hu, rfl⟩, huv⟩ ↦ ?_, fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
  simp only [RelIso.symm_apply_apply] at huv
  exact huv ▸ hu

private lemma finset_symm_map_map {V' W' : Type*} {G : SimpleGraph V'} {H : SimpleGraph W'}
    (e : G ≃g H) (T : Finset W') :
    (T.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = T := by
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  refine ⟨fun ⟨_, ⟨u, hu, rfl⟩, huw⟩ ↦ ?_,
    fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
  simp only [RelIso.apply_symm_apply] at huw
  exact huw ▸ hu

/-- Transport of polymers along a graph isomorphism $e : G \simeq_g H$. -/
noncomputable def Iso.polymerEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) : Polymer G I ≃ Polymer H (I.map e.toEquiv.toEmbedding) where
  toFun S :=
    ⟨S.val.map e.toEquiv.toEmbedding,
      fun w hw ↦ by
        rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvI ↦ ?_⟩
        rcases Finset.mem_map.mp hvI with ⟨u, huI, hue⟩
        exact S.mem_compl hv (e.injective hue ▸ huI),
      fun _ hx _ hy hxy hadj ↦ by
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
        exact S.isIndep ha hb (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj),
      (isTwoLinked_map_iff e I S.val).mpr S.twoLinked⟩
  invFun T :=
    ⟨T.val.map e.symm.toEquiv.toEmbedding,
      fun v hv ↦ by
        rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvI ↦
          T.mem_compl hw (Finset.mem_map.mpr ⟨e.symm w, hvI, e.apply_symm_apply w⟩)⟩,
      fun _ hx _ hy hxy hadj ↦ by
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
        exact T.isIndep ha hb (fun h ↦ hxy (congrArg e.symm h)) (e.symm.map_adj_iff.mp hadj),
      by
        have h2 :=
          (isTwoLinked_map_iff e.symm (I.map e.toEquiv.toEmbedding) T.val).mpr T.twoLinked
        rwa [finset_map_symm_map e I] at h2⟩
  left_inv S := Polymer.ext (finset_map_symm_map e S.val)
  right_inv T := Polymer.ext (finset_symm_map_map e T.val)

@[simp]
lemma Iso.polymerEquiv_val {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) (S : Polymer G I) :
    (Iso.polymerEquiv e I S).val = S.val.map e.toEquiv.toEmbedding := by rfl

@[simp]
lemma Iso.polymerEquiv_symm_val {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) (T : Polymer H (I.map e.toEquiv.toEmbedding)) :
    ((Iso.polymerEquiv e I).symm T).val = T.val.map e.symm.toEquiv.toEmbedding := by rfl

lemma Iso.polymerEquiv_compatible_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) (S T : Polymer G I) :
    (Iso.polymerEquiv e I S).Compatible (Iso.polymerEquiv e I T) ↔ S.Compatible T := by
  rw [Polymer.compatible_def, Polymer.compatible_def, Iso.polymerEquiv_val, Iso.polymerEquiv_val,
    ← Finset.map_union, isTwoLinked_map_iff e I (S.val ∪ T.val)]
  refine and_congr_left fun _ ↦ ⟨fun h a ha b hb hab hadj ↦ ?_, fun h x hx y hy hxy hadj ↦ ?_⟩
  · exact h (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, Finset.mem_coe.mp ha, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, Finset.mem_coe.mp hb, rfl⟩))
      (e.injective.ne hab) (e.map_adj_iff.mpr hadj)
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact h ha hb (fun h' ↦ hxy (congrArg e h')) (e.map_adj_iff.mp hadj)

@[simp]
lemma Iso.polymerEquiv_weight {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) (S : Polymer G I) :
    Polymer.weight H (I.map e.toEquiv.toEmbedding) (Iso.polymerEquiv e I S) =
      Polymer.weight G I S := by
  rw [Polymer.weight_def, Polymer.weight_def, Iso.polymerEquiv_val,
    relNeighborFinset_map e S.val I, Finset.card_map]

private lemma incompatGraph_polymerEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) {k : ℕ} (p : Fin k → Polymer G I) :
    incompatGraph (fun i ↦ Iso.polymerEquiv e I (p i)) = incompatGraph p := by
  ext i j; simp only [incompatGraph_adj, Iso.polymerEquiv_compatible_iff]

/-- Transport of size-`r` clusters along a graph isomorphism $e : G \simeq_g H$. -/
noncomputable def Iso.polymerClusterAtEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) (r : ℕ) :
    PolymerClusterAt G I r ≃ PolymerClusterAt H (I.map e.toEquiv.toEmbedding) r where
  toFun Γ :=
    { len := Γ.len
      polymers := fun i ↦ Iso.polymerEquiv e I (Γ.polymers i)
      connected := by rw [incompatGraph_polymerEquiv]; exact Γ.connected
      size_eq := by simpa [Iso.polymerEquiv_val, Finset.card_map] using Γ.size_eq }
  invFun Γ :=
    { len := Γ.len
      polymers := fun i ↦ (Iso.polymerEquiv e I).symm (Γ.polymers i)
      connected := by
        have hgr : incompatGraph (fun i ↦ (Iso.polymerEquiv e I).symm (Γ.polymers i)) =
            incompatGraph Γ.polymers := by
          ext i j; simp only [incompatGraph_adj]
          refine and_congr_right fun _ ↦ not_congr ?_
          rw [← Iso.polymerEquiv_compatible_iff e I, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
        rw [hgr]; exact Γ.connected
      size_eq := by
        have hcard : ∀ i : Fin Γ.len.1,
            ((Iso.polymerEquiv e I).symm (Γ.polymers i)).val.card = (Γ.polymers i).val.card :=
          fun i ↦ by
            have h := congrArg (fun S : Polymer H _ ↦ S.val.card)
              ((Iso.polymerEquiv e I).apply_symm_apply (Γ.polymers i))
            rwa [Iso.polymerEquiv_val, Finset.card_map] at h
        simp_rw [hcard]; exact Γ.size_eq }
  left_inv Γ := PolymerClusterAt.ext rfl fun i ↦ by simp
  right_inv Γ := PolymerClusterAt.ext rfl fun i ↦ by simp

@[simp]
lemma Iso.polymerClusterAtEquiv_len {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) (r : ℕ) (Γ : PolymerClusterAt G I r) :
    (Iso.polymerClusterAtEquiv e I r Γ).len = Γ.len := by rfl

lemma Iso.polymerClusterAtEquiv_polymers {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) (r : ℕ) (Γ : PolymerClusterAt G I r)
    (i : Fin (Iso.polymerClusterAtEquiv e I r Γ).len.1) :
    (Iso.polymerClusterAtEquiv e I r Γ).polymers i =
      Iso.polymerEquiv e I
        (Γ.polymers (i.cast (congrArg Subtype.val (Iso.polymerClusterAtEquiv_len e I r Γ)))) := by
  rfl

/-- Graph isomorphisms preserve the $r$-th cluster expansion term $L_r(\mathcal{P}(G, I))$. -/
lemma Iso.clusterExpansionTerm_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset V) (r : ℕ) :
    clusterExpansionTerm G I r = clusterExpansionTerm H (I.map e.toEquiv.toEmbedding) r := by
  rw [clusterExpansionTerm_def, clusterExpansionTerm_def]
  refine Fintype.sum_equiv (Iso.polymerClusterAtEquiv e I r) _ _ fun Γ ↦ ?_
  have hterm :
      ursellFunction (incompatGraph (Iso.polymerClusterAtEquiv e I r Γ).polymers) *
        ∏ i : Fin (Iso.polymerClusterAtEquiv e I r Γ).len.1,
          Polymer.weight H (I.map e.toEquiv.toEmbedding)
            ((Iso.polymerClusterAtEquiv e I r Γ).polymers i) =
      ursellFunction (incompatGraph (fun i ↦ Iso.polymerEquiv e I (Γ.polymers i))) *
        ∏ i : Fin Γ.len.1,
          Polymer.weight H (I.map e.toEquiv.toEmbedding)
            (Iso.polymerEquiv e I (Γ.polymers i)) := rfl
  rw [hterm, incompatGraph_polymerEquiv]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ (Iso.polymerEquiv_weight e I (Γ.polymers i)).symm

end IsoTransport

end Papers.arxiv_2310_02747
