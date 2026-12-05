module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A contraction-recursive
   algorithm for treewidth", arXiv:2307.01318, https://arxiv.org/abs/2307.01318. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2307_01318.Triangulations

import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Bouchitté–Todinca Dynamic Programming and Recurrence (1)

This module formalizes the Bouchitté–Todinca (BT) dynamic programming framework on subsets
`P ⊆ Π(G)` of potential maximal cliques (Section 2, `main.tex:433-494`).

## Main definitions

- `Papers.arxiv_2307_01318.IsBlock`, `IsCap`, `AdmitsTD`, `IsPartialTD`
- `Papers.arxiv_2307_01318.weightedWidth`, `pmcWeightedTreewidth`, `pmcTreewidth`,
  `blockWeightedTreewidth`, `blockTreewidth`

## Main results

- `Papers.arxiv_2307_01318.pmcTreewidth_pmcs_eq`: `tw_{Π(G)}(G) = tw(G)` (`main.tex:442`).
- `Papers.arxiv_2307_01318.IsPartialTD.restrict_component`: PMC tree-decomposition component
  separation lemma.
- `Papers.arxiv_2307_01318.blockWeightedTreewidth_eq_iInf` and `blockTreewidth_eq_iInf`:
  Bouchitté–Todinca Recurrence (1) (`eqn:recurrence`, `main.tex:476-480`) in weighted and
  unweighted forms.
-/

public section

namespace Papers.arxiv_2307_01318

open SimpleGraph

/-! ### 1. Blocks, Caps, Partial Tree-Decompositions, and Weighted Treewidth -/

section BTDefinitions

variable {V : Type*}

/-- A vertex subset `B ⊆ V` is a **block** of `G` if `G[B]` is connected and `N_G(B)` is either
a minimal separator of `G` or empty (Section 2, `main.tex:451-453`). -/
def IsBlock (G : SimpleGraph V) (B : Set V) : Prop :=
  (G.induce B).Connected ∧ (IsMinimalSeparator G (openNeighborhood G B) ∨ openNeighborhood G B = ∅)

/-- Characterization of `IsBlock`. -/
theorem isBlock_iff {G : SimpleGraph V} {B : Set V} :
    IsBlock G B ↔
      (G.induce B).Connected ∧
        (IsMinimalSeparator G (openNeighborhood G B) ∨ openNeighborhood G B = ∅) := Iff.rfl

/-- Every block induces a connected subgraph. -/
theorem IsBlock.connected {G : SimpleGraph V} {B : Set V} (hB : IsBlock G B) :
    (G.induce B).Connected := hB.1

/-- Every block is nonempty. -/
theorem IsBlock.nonempty {G : SimpleGraph V} {B : Set V} (hB : IsBlock G B) : B.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := hB.1.nonempty; exact ⟨v, hv⟩

/-- For a connected graph `G`, `Set.univ` is a block. -/
theorem isBlock_univ {G : SimpleGraph V} (hG : G.Connected) : IsBlock G Set.univ := by
  refine ⟨?_, Or.inr (openNeighborhood_univ G)⟩
  let e : G.induce Set.univ ≃g G :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  exact e.connected_iff.mpr hG

/-- A PMC `X ∈ P` of `G` is a **cap** of a block `B` in `P` (`X ∈ B_P(B)`) if
`N_G(B) ⊆ X` and `X ⊆ B ∪ N_G(B)` (Section 2, `main.tex:467-473`). -/
def IsCap (G : SimpleGraph V) (P : Set (Set V)) (B X : Set V) : Prop :=
  X ∈ P ∧ IsPMC G X ∧ openNeighborhood G B ⊆ X ∧ X ⊆ B ∪ openNeighborhood G B

/-- Characterization of `IsCap`. -/
theorem isCap_iff {G : SimpleGraph V} {P : Set (Set V)} {B X : Set V} :
    IsCap G P B X ↔
      X ∈ P ∧ IsPMC G X ∧ openNeighborhood G B ⊆ X ∧ X ⊆ B ∪ openNeighborhood G B := Iff.rfl

/-- If `X` is a cap of a block `B` in a finite graph `G`, then `N_G(B) ⊂ X`, so `X` meets `B`. -/
theorem IsCap.openNeighborhood_ssubset [Finite V] {G : SimpleGraph V} {P : Set (Set V)}
    {B X : Set V} (hB : IsBlock G B) (hX : IsCap G P B X) :
    openNeighborhood G B ⊂ X := by
  refine ⟨hX.2.2.1, fun hsub ↦ ?_⟩
  have hXeq : X = openNeighborhood G B := Set.Subset.antisymm hsub hX.2.2.1
  have hBcomp : IsConnectedComponentOf G Xᶜ B := by
    rw [hXeq]; exact isConnectedComponentOf_compl_openNeighborhood hB.connected
  exact (hX.2.1.openNeighborhood_ssubset hBcomp).2 hXeq.le

/-- Every cap `X` of a block `B` in a finite graph `G` meets `B`, so `B \ X ⊂ B`. -/
theorem IsCap.inter_nonempty [Finite V] {G : SimpleGraph V} {P : Set (Set V)}
    {B X : Set V} (hB : IsBlock G B) (hX : IsCap G P B X) :
    (X ∩ B).Nonempty := by
  obtain ⟨x, hxX, hxNB⟩ := Set.exists_of_ssubset (hX.openNeighborhood_ssubset hB)
  exact ⟨x, hxX, (hX.2.2.2 hxX).resolve_right hxNB⟩

/-- Every connected component `C` of `G[B \ X]` for a cap `X` of `B` is also a connected component
of `G[Xᶜ]`. -/
theorem IsCap.isConnectedComponentOf_compl {G : SimpleGraph V} {P : Set (Set V)}
    {B X C : Set V} (hX : IsCap G P B X) (hC : IsConnectedComponentOf G (B \ X) C) :
    IsConnectedComponentOf G Xᶜ C := by
  refine isConnectedComponentOf_iff.mpr
    ⟨fun _ hx ↦ (hC.subset hx).2, hC.connected,
      isAntiCompleteBetween_iff.mpr fun a ha b hb hab ↦ ?_⟩
  have haB : a ∈ B := (hC.subset ha).1
  by_cases hbB : b ∈ B
  · exact hC.antiComplete.not_adj ha ⟨⟨hbB, hb.1⟩, hb.2⟩ hab
  · have hbNB : b ∈ openNeighborhood G B := mem_openNeighborhood_iff.mpr ⟨hbB, a, haB, hab⟩
    exact hb.1 (hX.2.2.1 hbNB)

/-- Every connected component `C` of `G[B \ X]` for a cap `X` of `B` in a finite graph `G` is a
block of `G` whose open neighborhood is contained in `X`. -/
theorem IsCap.isBlock_of_component [Finite V] {G : SimpleGraph V} {P : Set (Set V)}
    {B X C : Set V} (hX : IsCap G P B X) (hC : IsConnectedComponentOf G (B \ X) C) :
    IsBlock G C ∧ openNeighborhood G C ⊆ X := by
  have hCX := hX.isConnectedComponentOf_compl hC
  exact ⟨⟨hC.connected, Or.inl (hX.2.1.isMinimalSeparator_openNeighborhood hCX)⟩,
    hCX.openNeighborhood_subset⟩

/-- `P` **admits** a tree-decomposition `(T, bag)` of `G` (`T ∈ T_P(G)`) if `(T, bag)` is a
tree-decomposition of `G` and every bag belongs to `P` (Section 2, `main.tex:434-437`). -/
def AdmitsTD (G : SimpleGraph V) (P : Set (Set V)) {I : Type*}
    (T : SimpleGraph I) (bag : I → Set V) : Prop :=
  G.IsTreeDecomposition T bag ∧ ∀ i : I, bag i ∈ P

/-- Characterization of `AdmitsTD`. -/
theorem admitsTD_iff {G : SimpleGraph V} {P : Set (Set V)} {I : Type*}
    {T : SimpleGraph I} {bag : I → Set V} :
    AdmitsTD G P T bag ↔ G.IsTreeDecomposition T bag ∧ ∀ i : I, bag i ∈ P := Iff.rfl

/-- An admitted tree-decomposition is a tree-decomposition of `G`. -/
theorem AdmitsTD.isTreeDecomposition {G : SimpleGraph V} {P : Set (Set V)} {I : Type*}
    {T : SimpleGraph I} {bag : I → Set V} (h : AdmitsTD G P T bag) :
    G.IsTreeDecomposition T bag := h.1

/-- Every bag of an admitted tree-decomposition belongs to `P`. -/
theorem AdmitsTD.bag_mem {G : SimpleGraph V} {P : Set (Set V)} {I : Type*}
    {T : SimpleGraph I} {bag : I → Set V} (h : AdmitsTD G P T bag) (i : I) :
    bag i ∈ P := h.2 i

/-- `(T, bag)` is a **partial tree-decomposition** of a block `B` in `G` admitted by `P`
(`T ∈ P_P(B, G)`) if `(T, bag)` is a tree-decomposition of `G[B ∪ N_G(B)]` with every bag in `P`
and contained in `B ∪ N_G(B)`, and some root bag contains `N_G(B)` (Section 2,
`main.tex:454-462`). -/
def IsPartialTD (G : SimpleGraph V) (P : Set (Set V)) (B : Set V) {I : Type*}
    (T : SimpleGraph I) (bag : I → Set V) : Prop :=
  (G.induce (B ∪ openNeighborhood G B)).IsTreeDecomposition T (fun i ↦ Subtype.val ⁻¹' bag i) ∧
    (∀ i : I, bag i ∈ P) ∧ (∀ i : I, bag i ⊆ B ∪ openNeighborhood G B) ∧
    ∃ r : I, openNeighborhood G B ⊆ bag r

/-- Characterization of `IsPartialTD`. -/
theorem isPartialTD_iff {G : SimpleGraph V} {P : Set (Set V)} {B : Set V} {I : Type*}
    {T : SimpleGraph I} {bag : I → Set V} :
    IsPartialTD G P B T bag ↔
      (G.induce (B ∪ openNeighborhood G B)).IsTreeDecomposition T (fun i ↦ Subtype.val ⁻¹' bag i) ∧
        (∀ i : I, bag i ∈ P) ∧ (∀ i : I, bag i ⊆ B ∪ openNeighborhood G B) ∧
        ∃ r : I, openNeighborhood G B ⊆ bag r := Iff.rfl

/-- A partial tree-decomposition of `B = Set.univ` is equivalent to an admitted tree-decomposition
of `G` (`main.tex:457-458`). -/
theorem isPartialTD_univ_iff {G : SimpleGraph V} {P : Set (Set V)} {I : Type*}
    {T : SimpleGraph I} {bag : I → Set V} :
    IsPartialTD G P Set.univ T bag ↔ AdmitsTD G P T bag := by
  constructor
  · rintro ⟨hTD, hP, -, -⟩
    refine ⟨⟨hTD.isTree, ?_, ?_, ?_⟩, hP⟩
    · ext v
      have hv : (⟨v, Or.inl trivial⟩ : ↥((Set.univ : Set V) ∪ openNeighborhood G Set.univ)) ∈
          ⋃ i, Subtype.val ⁻¹' bag i := by rw [hTD.iUnion_eq_univ]; trivial
      simpa using hv
    · intro u v huv
      exact hTD.exists_bag_of_adj (u := ⟨u, Or.inl trivial⟩) (v := ⟨v, Or.inl trivial⟩) huv
    · intro v
      exact hTD.preconnected_fiber ⟨v, Or.inl trivial⟩
  · rintro ⟨hTD, hP⟩
    obtain ⟨r⟩ := hTD.isTree.connected.nonempty
    refine ⟨⟨hTD.isTree, ?_, ?_, ?_⟩, hP, fun _ _ _ ↦ Or.inl trivial, r, by simp⟩
    · ext ⟨v, _⟩
      have hv : v ∈ ⋃ i, bag i := by rw [hTD.iUnion_eq_univ]; trivial
      simpa using hv
    · intro ⟨u, _⟩ ⟨v, _⟩ huv
      exact hTD.exists_bag_of_adj huv
    · intro ⟨v, _⟩
      exact hTD.preconnected_fiber v

/-- The **weighted width** `w(T, ω) = sup_i ω(bag i)` of a bag family `bag : I → Set V` with
respect to a bag weight function `ω : Set V → ℕ` (Section 6, `main.tex:831-835`). -/
noncomputable def weightedWidth (ω : Set V → ℕ) {I : Type*} (bag : I → Set V) : ℕ∞ :=
  ⨆ i : I, (ω (bag i) : ℕ∞)

/-- `weightedWidth ω bag ≤ k` iff every bag satisfies `ω (bag i) ≤ k`. -/
theorem weightedWidth_le_iff {ω : Set V → ℕ} {I : Type*} {bag : I → Set V} {k : ℕ∞} :
    weightedWidth ω bag ≤ k ↔ ∀ i : I, (ω (bag i) : ℕ∞) ≤ k :=
  iSup_le_iff

/-- Every bag weight is at most the weighted width. -/
theorem le_weightedWidth {ω : Set V → ℕ} {I : Type*} (bag : I → Set V) (i : I) :
    (ω (bag i) : ℕ∞) ≤ weightedWidth ω bag :=
  le_iSup (fun j : I ↦ (ω (bag j) : ℕ∞)) i

/-- On a finite index type, `weightedWidth ω bag` is finite (strictly less than `⊤`). -/
theorem weightedWidth_lt_top {I : Type*} [Finite I] (ω : Set V → ℕ)
    (bag : I → Set V) : weightedWidth ω bag < ⊤ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hle : weightedWidth ω bag ≤ ↑(Finset.univ.sup fun i : I ↦ ω (bag i)) := by
    rw [weightedWidth_le_iff]
    intro i
    exact_mod_cast Finset.le_sup (f := fun i : I ↦ ω (bag i)) (Finset.mem_univ i)
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)

/-- The weighted PMC treewidth `tw_P(G, ω)` over finite tree-decompositions admitted by `P`,
equal to `⊤` (`∞`) when `T_P(G)` is empty (Section 2, `main.tex:438-439`; Section 6,
`main.tex:831-835`). -/
noncomputable def pmcWeightedTreewidth (G : SimpleGraph V) (P : Set (Set V))
    (ω : Set V → ℕ) : ℕ∞ :=
  ⨅ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set V) (_ : AdmitsTD G P T bag),
    weightedWidth ω bag

/-- The unweighted PMC treewidth `tw_P(G)` (`ω(U) = |U| - 1`, `main.tex:438-440`). -/
noncomputable def pmcTreewidth (G : SimpleGraph V) (P : Set (Set V)) : ℕ∞ :=
  pmcWeightedTreewidth G P (fun U ↦ U.ncard - 1)

/-- The weighted block treewidth `tw_P(G, B, ω)` over partial tree-decompositions in `P_P(B, G)`,
equal to `⊤` (`∞`) when `P_P(B, G)` is empty (Section 2, `main.tex:460-466`). -/
noncomputable def blockWeightedTreewidth (G : SimpleGraph V) (P : Set (Set V))
    (ω : Set V → ℕ) (B : Set V) : ℕ∞ :=
  ⨅ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set V) (_ : IsPartialTD G P B T bag),
    weightedWidth ω bag

/-- The unweighted block treewidth `tw_P(G, B)` (`ω(U) = |U| - 1`, `main.tex:463-466`). -/
noncomputable def blockTreewidth (G : SimpleGraph V) (P : Set (Set V)) (B : Set V) : ℕ∞ :=
  blockWeightedTreewidth G P (fun U ↦ U.ncard - 1) B

/-- Monotonicity of `pmcWeightedTreewidth` in `P`: enlarging `P` cannot increase `tw_P(G, ω)`. -/
theorem pmcWeightedTreewidth_anti {G : SimpleGraph V} {P₁ P₂ : Set (Set V)} (hsub : P₁ ⊆ P₂)
    (ω : Set V → ℕ) :
    pmcWeightedTreewidth G P₂ ω ≤ pmcWeightedTreewidth G P₁ ω := by
  refine le_iInf fun m ↦ le_iInf fun T ↦ le_iInf fun bag ↦ le_iInf fun hA ↦ ?_
  have hA₂ : AdmitsTD G P₂ T bag := ⟨hA.1, fun i ↦ hsub (hA.2 i)⟩
  exact iInf_le_of_le m (iInf_le_of_le T (iInf_le_of_le bag (iInf_le _ hA₂)))

/-- Monotonicity of `pmcTreewidth` in `P`. -/
theorem pmcTreewidth_anti {G : SimpleGraph V} {P₁ P₂ : Set (Set V)} (hsub : P₁ ⊆ P₂) :
    pmcTreewidth G P₂ ≤ pmcTreewidth G P₁ :=
  pmcWeightedTreewidth_anti hsub _

/-- For `B = Set.univ`, `blockWeightedTreewidth` coincides with `pmcWeightedTreewidth`
(`main.tex:482`). -/
theorem blockWeightedTreewidth_univ (G : SimpleGraph V) (P : Set (Set V)) (ω : Set V → ℕ) :
    blockWeightedTreewidth G P ω Set.univ = pmcWeightedTreewidth G P ω := by
  simp only [blockWeightedTreewidth, pmcWeightedTreewidth, isPartialTD_univ_iff]

/-- For `B = Set.univ`, `blockTreewidth` coincides with `pmcTreewidth` (`main.tex:482`). -/
theorem blockTreewidth_univ (G : SimpleGraph V) (P : Set (Set V)) :
    blockTreewidth G P Set.univ = pmcTreewidth G P :=
  blockWeightedTreewidth_univ G P _

/-- Any admitted tree-decomposition yields an upper bound on `pmcWeightedTreewidth`. -/
theorem pmcWeightedTreewidth_le_of_admitsTD {G : SimpleGraph V} {P : Set (Set V)} {ω : Set V → ℕ}
    {m : ℕ} {T : SimpleGraph (Fin m)} {bag : Fin m → Set V} (hA : AdmitsTD G P T bag) :
    pmcWeightedTreewidth G P ω ≤ weightedWidth ω bag :=
  iInf_le_of_le m (iInf_le_of_le T (iInf_le_of_le bag (iInf_le _ hA)))

/-- Any admitted tree-decomposition yields an upper bound on `pmcTreewidth`. -/
theorem pmcTreewidth_le_of_admitsTD {G : SimpleGraph V} {P : Set (Set V)}
    {m : ℕ} {T : SimpleGraph (Fin m)} {bag : Fin m → Set V} (hA : AdmitsTD G P T bag) :
    pmcTreewidth G P ≤ weightedWidth (fun U ↦ U.ncard - 1) bag :=
  pmcWeightedTreewidth_le_of_admitsTD hA

/-- Any partial tree-decomposition yields an upper bound on `blockWeightedTreewidth`. -/
theorem blockWeightedTreewidth_le_of_isPartialTD {G : SimpleGraph V} {P : Set (Set V)}
    {ω : Set V → ℕ} {B : Set V} {m : ℕ} {T : SimpleGraph (Fin m)} {bag : Fin m → Set V}
    (hP : IsPartialTD G P B T bag) :
    blockWeightedTreewidth G P ω B ≤ weightedWidth ω bag :=
  iInf_le_of_le m (iInf_le_of_le T (iInf_le_of_le bag (iInf_le _ hP)))

/-- Reindexing an admitted tree-decomposition along an equivalence `e : I ≃ J` preserves
`AdmitsTD` and `weightedWidth`. -/
theorem AdmitsTD.reindex {G : SimpleGraph V} {P : Set (Set V)} {ω : Set V → ℕ} {I J : Type*}
    {T : SimpleGraph I} {bag : I → Set V} (hA : AdmitsTD G P T bag) (e : I ≃ J) :
    AdmitsTD G P (T.map e) (bag ∘ e.symm) ∧
      weightedWidth ω (bag ∘ e.symm) = weightedWidth ω bag := by
  let hIso : T ≃g T.map e := Iso.map e T
  refine ⟨⟨hA.1.comap_treeIso hIso.symm, fun j ↦ hA.2 (e.symm j)⟩, ?_⟩
  apply le_antisymm
  · exact iSup_le fun j ↦ le_iSup_of_le (e.symm j) le_rfl
  · exact iSup_le fun i ↦ le_iSup_of_le (e i) (by simp)

/-- Whenever `pmcWeightedTreewidth G P ω < ⊤`, the infimum is attained by an explicit finite
tree-decomposition `(m, T, bag)` admitted by `P`. -/
theorem exists_admitsTD_of_pmcWeightedTreewidth_lt_top {G : SimpleGraph V} {P : Set (Set V)}
    {ω : Set V → ℕ} (hlt : pmcWeightedTreewidth G P ω < ⊤) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set V),
      AdmitsTD G P T bag ∧ weightedWidth ω bag = pmcWeightedTreewidth G P ω := by
  set S : Set ℕ∞ :=
    {w | ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set V),
      AdmitsTD G P T bag ∧ weightedWidth ω bag = w}
  have hEq : pmcWeightedTreewidth G P ω = sInf S := by
    apply le_antisymm
    · refine le_sInf fun w hw ↦ ?_
      obtain ⟨m, T, bag, hA, rfl⟩ := hw
      exact pmcWeightedTreewidth_le_of_admitsTD hA
    · refine le_iInf fun m ↦ le_iInf fun T ↦ le_iInf fun bag ↦ le_iInf fun hA ↦ ?_
      exact sInf_le ⟨m, T, bag, hA, rfl⟩
  have hSne : S.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hEq, hE, sInf_empty] at hlt
    exact lt_irrefl ⊤ hlt
  have hmem : sInf S ∈ S := csInf_mem hSne
  rw [← hEq] at hmem
  exact hmem

/-- Whenever `pmcTreewidth G P < ⊤`, the infimum is attained by an explicit finite
tree-decomposition `(m, T, bag)` admitted by `P`. -/
theorem exists_admitsTD_of_pmcTreewidth_lt_top {G : SimpleGraph V} {P : Set (Set V)}
    (hlt : pmcTreewidth G P < ⊤) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set V),
      AdmitsTD G P T bag ∧ weightedWidth (fun U ↦ U.ncard - 1) bag = pmcTreewidth G P :=
  exists_admitsTD_of_pmcWeightedTreewidth_lt_top hlt

/-- Whenever `blockWeightedTreewidth G P ω B < ⊤`, the infimum is attained by an explicit finite
partial tree-decomposition `(m, T, bag)` in `P_P(B, G)`. -/
theorem exists_isPartialTD_of_blockWeightedTreewidth_lt_top {G : SimpleGraph V} {P : Set (Set V)}
    {ω : Set V → ℕ} {B : Set V} (hlt : blockWeightedTreewidth G P ω B < ⊤) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set V),
      IsPartialTD G P B T bag ∧ weightedWidth ω bag = blockWeightedTreewidth G P ω B := by
  set S : Set ℕ∞ :=
    {w | ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set V),
      IsPartialTD G P B T bag ∧ weightedWidth ω bag = w}
  have hEq : blockWeightedTreewidth G P ω B = sInf S := by
    apply le_antisymm
    · refine le_sInf fun w hw ↦ ?_
      obtain ⟨m, T, bag, hP, rfl⟩ := hw
      exact blockWeightedTreewidth_le_of_isPartialTD hP
    · refine le_iInf fun m ↦ le_iInf fun T ↦ le_iInf fun bag ↦ le_iInf fun hP ↦ ?_
      exact sInf_le ⟨m, T, bag, hP, rfl⟩
  have hSne : S.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hEq, hE, sInf_empty] at hlt
    exact lt_irrefl ⊤ hlt
  have hmem : sInf S ∈ S := csInf_mem hSne
  rw [← hEq] at hmem
  exact hmem

/-- For any finite graph `G` and `P ⊆ Set.univ`, `G.treewidth ≤ pmcTreewidth G P`. -/
theorem treewidth_le_pmcTreewidth [Finite V] (G : SimpleGraph V) (P : Set (Set V)) :
    (G.treewidth : ℕ∞) ≤ pmcTreewidth G P := by
  refine le_iInf fun m ↦ le_iInf fun T ↦ le_iInf fun bag ↦ le_iInf fun hA ↦ ?_
  have : Nonempty (Fin m) := hA.1.isTree.connected.nonempty
  obtain ⟨k, hk⟩ : ∃ k : ℕ, weightedWidth (fun U ↦ U.ncard - 1) bag = k :=
    (ENat.ne_top_iff_exists.mp (weightedWidth_lt_top _ bag).ne).imp fun _ h ↦ h.symm
  rw [hk]
  have hTDw : G.IsTreeDecompositionOfWidthLe T bag k := by
    refine ⟨hA.1, fun i ↦ ⟨Set.toFinite _, ?_⟩⟩
    have hi : ((bag i).ncard - 1 : ℕ) ≤ k := by
      have hle : (((bag i).ncard - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
        rw [← hk]; exact le_iSup (fun j : Fin m ↦ (((bag j).ncard - 1 : ℕ) : ℕ∞)) i
      exact_mod_cast hle
    omega
  exact_mod_cast G.treewidth_le_iff.mpr ⟨m, T, bag, hTDw⟩

/-- **Bouchitté–Todinca fundamental identity**: `tw_{Π(G)}(G) = tw(G)` (`main.tex:442`). -/
theorem pmcTreewidth_pmcs_eq [Finite V] (G : SimpleGraph V) :
    pmcTreewidth G (pmcs G) = (G.treewidth : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨m, T, bag, hmin, hW⟩ := exists_isMinimalTreeDecomposition_treewidth G
    have hA : AdmitsTD G (pmcs G) T bag := hmin.isTreeDecomposition_and_mem_pmcs
    refine (pmcWeightedTreewidth_le_of_admitsTD hA).trans ?_
    rw [weightedWidth_le_iff]
    intro i
    have hcard : (bag i).ncard ≤ G.treewidth + 1 := (hW.2 i).2
    exact_mod_cast (show (bag i).ncard - 1 ≤ G.treewidth by omega)
  · exact treewidth_le_pmcTreewidth G (pmcs G)

end BTDefinitions

/-! ### 2. Closest Subtree Ancestor and PMC Component Separation -/

section ComponentSeparation

variable {V I : Type*}

/-- In any tree `T` with root `r`, every nonempty connected subset `F ⊆ I` has a unique root
element `t* ∈ F` that is an ancestor of every `t ∈ F` (and lies on the unique path from `r` to
every `t ∈ F`). -/
private lemma exists_closest_ancestor_in_connected_subset {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) {F : Set I} (hF : (T.induce F).Connected) :
    ∃ t₀ ∈ F, ∀ t ∈ F, t₀ ∈ (hT.uniquePath r t).support := by
  classical
  obtain ⟨⟨u₀, hu₀⟩⟩ := hF.nonempty
  have hex : ∃ d : ℕ, ∃ t ∈ F, T.dist r t = d := ⟨T.dist r u₀, u₀, hu₀, rfl⟩
  let d₀ := Nat.find hex
  obtain ⟨t₀, ht₀F, ht₀d⟩ := Nat.find_spec hex
  have hmin : ∀ t ∈ F, d₀ ≤ T.dist r t := fun t ht ↦ Nat.find_min' hex ⟨t, ht, rfl⟩
  refine ⟨t₀, ht₀F, fun t htF ↦ ?_⟩
  obtain ⟨pF⟩ := hF.preconnected ⟨t₀, ht₀F⟩ ⟨t, htF⟩
  let qF := pF.bypass
  have hqF_path : qF.IsPath := pF.bypass_isPath
  let q : T.Walk t₀ t := qF.map (Embedding.induce F).toHom
  have hq_path : q.IsPath := hqF_path.map Subtype.val_injective
  have hq_supp : ∀ w ∈ q.support, w ∈ F := fun w hw ↦ by
    have hq_eq : q.support = qF.support.map Subtype.val :=
      Walk.support_map (Embedding.induce F).toHom qF
    rw [hq_eq, List.mem_map] at hw
    obtain ⟨z, _, rfl⟩ := hw
    exact z.2
  let pr : T.Walk r t₀ := hT.uniquePath r t₀
  have hpr_path : pr.IsPath := hT.uniquePath_isPath r t₀
  have hpr_disj : ∀ w ∈ pr.support, w ≠ t₀ → w ∉ F := by
    intro w hw hne hwF
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
    have hpos : 0 < T.dist w t₀ := by
      by_contra h0; push Not at h0
      have hd0 : T.dist w t₀ = 0 := Nat.le_zero.mp h0
      exact hne ((hT.connected.dist_eq_zero_iff).mp hd0)
    have hle := hmin w hwF
    omega
  have happ_path : (pr.append q).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnodup_l : pr.support.Nodup := hpr_path.support_nodup
    have hnodup_r : q.support.tail.Nodup := hq_path.support_nodup.tail
    refine List.nodup_append.mpr ⟨hnodup_l, hnodup_r, fun w hwl w' hwr hEq ↦ ?_⟩
    subst hEq
    have hne : w ≠ t₀ := by
      intro hwt
      subst hwt
      have hnd := hq_path.support_nodup
      generalize hq_def : q = q' at hnd hwr
      cases q' with
      | nil => simp at hwr
      | cons _ _ =>
        simp only [Walk.support_cons, List.nodup_cons, List.tail_cons] at hnd hwr
        exact hnd.1 hwr
    exact hpr_disj w hwl hne (hq_supp w (List.mem_of_mem_tail hwr))
  have hEq : pr.append q = hT.uniquePath r t := hT.uniquePath_eq_of_isPath happ_path
  rw [← hEq, Walk.mem_support_append_iff]
  exact Or.inl pr.end_mem_support

/-- For a connected subset `F` of a tree `T`, the unique path in `T` between any two vertices of
`F` stays entirely inside `F`. -/
private lemma uniquePath_subset_of_connected_induce {T : SimpleGraph I} (hT : T.IsTree)
    {F : Set I} (hF : (T.induce F).Connected) {u v : I} (hu : u ∈ F) (hv : v ∈ F) :
    ∀ w ∈ (hT.uniquePath u v).support, w ∈ F := by
  classical
  obtain ⟨p⟩ := hF.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  let q : T.Walk u v := p.bypass.map (Embedding.induce F).toHom
  have hq_path : q.IsPath := p.bypass_isPath.map Subtype.val_injective
  have hEq : q = hT.uniquePath u v := hT.uniquePath_eq_of_isPath hq_path
  rw [← hEq]
  intro w hw
  have hq_eq : q.support = p.bypass.support.map Subtype.val :=
    Walk.support_map (Embedding.induce F).toHom p.bypass
  rw [hq_eq, List.mem_map] at hw
  obtain ⟨z, _, rfl⟩ := hw
  exact z.2

/-- **PMC Tree-Decomposition Component Separation Lemma**: given a partial tree-decomposition
`(T, bag)` of a block `B` with bags in `P ⊆ pmcs G`, root `r` (so `X := bag r` is a cap of `B`),
and a connected component `C` of `G[B \ X]`, the restriction of `(T, bag)` to the `C`-fiber
`F_C = {t | (bag t ∩ C).Nonempty}` is a partial tree-decomposition of `C` admitted by `P` with
all bags contained in `C ∪ N_G(C)`. -/
theorem IsPartialTD.restrict_component {G : SimpleGraph V} {P : Set (Set V)}
    (hPsub : P ⊆ pmcs G) {B : Set V} {T : SimpleGraph I} {bag : I → Set V}
    (hP : IsPartialTD G P B T bag) {r : I} (hr : openNeighborhood G B ⊆ bag r)
    {C : Set V} (hC : IsConnectedComponentOf G (B \ bag r) C) :
    let F : Set I := {t : I | (bag t ∩ C).Nonempty}
    (∀ t ∈ F, bag t ⊆ C ∪ openNeighborhood G C) ∧
      IsPartialTD G P C (T.induce F) (fun t : F ↦ bag t.1) := by
  classical
  obtain ⟨hTD, hbagP, hbagSub, -⟩ := hP
  have hT : T.IsTree := hTD.isTree
  let U : Set V := B ∪ openNeighborhood G B
  let X : Set V := bag r
  have hXpmc : IsPMC G X := mem_pmcs_iff.mp (hPsub (hbagP r))
  have hXcap : IsCap G P B X := ⟨hbagP r, hXpmc, hr, hbagSub r⟩
  have hCX : IsConnectedComponentOf G Xᶜ C := hXcap.isConnectedComponentOf_compl hC
  have hfiber_conn : ∀ D : Set V, IsConnectedComponentOf G (B \ X) D →
      (T.induce {t : I | (bag t ∩ D).Nonempty}).Connected := by
    intro D hD
    have hDsubU : D ⊆ U := fun _ hx ↦ Or.inl (hD.subset hx).1
    let D' : Set U := Subtype.val ⁻¹' D
    have hD'_conn : ((G.induce U).induce D').Connected := by
      let e : G.induce D ≃g (G.induce U).induce D' :=
        { toEquiv :=
            { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, hDsubU hv⟩, hv⟩
              invFun := fun ⟨⟨v, _⟩, hv⟩ ↦ ⟨v, hv⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      exact e.connected_iff.mp hD.connected
    have hEqF : {t : I | (bag t ∩ D).Nonempty} = bagFiber (fun i ↦ Subtype.val ⁻¹' bag i) D' := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_bagFiber_iff, Set.Nonempty, Set.mem_inter_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨v, hvt, hvD⟩ ↦ ⟨⟨v, hDsubU hvD⟩, hvt, hvD⟩,
        fun ⟨⟨v, _⟩, hvt, hvD⟩ ↦ ⟨v, hvt, hvD⟩⟩
    rw [hEqF]
    exact hTD.connected_bagFiber hD'_conn
  have hclosest_sub : ∀ D : Set V, IsConnectedComponentOf G (B \ X) D →
      ∃ tD ∈ {t : I | (bag t ∩ D).Nonempty},
        (∀ t ∈ {t : I | (bag t ∩ D).Nonempty}, tD ∈ (hT.uniquePath r t).support) ∧
        openNeighborhood G D ⊆ bag tD ∧ bag tD ⊆ D ∪ openNeighborhood G D := by
    intro D hD
    have hFD_conn := hfiber_conn D hD
    obtain ⟨tD, htD_F, htD_anc⟩ := exists_closest_ancestor_in_connected_subset hT r hFD_conn
    have hDX : IsConnectedComponentOf G Xᶜ D := hXcap.isConnectedComponentOf_compl hD
    have hND_sub : openNeighborhood G D ⊆ bag tD := by
      intro s hs
      have hsX : s ∈ X := hDX.openNeighborhood_subset hs
      obtain ⟨_, d, hdD, hds⟩ := mem_openNeighborhood_iff.mp hs
      have hdU : d ∈ U := Or.inl (hD.subset hdD).1
      have hsU : s ∈ U := hbagSub r hsX
      obtain ⟨t, hdt, hst⟩ := hTD.exists_bag_of_adj (u := ⟨d, hdU⟩) (v := ⟨s, hsU⟩) hds
      have htF : t ∈ {t : I | (bag t ∩ D).Nonempty} := ⟨d, hdt, hdD⟩
      exact hTD.inter_subset_of_mem_path (hT.uniquePath_isPath r t) (htD_anc t htF)
        (show (⟨s, hsU⟩ : U) ∈ Subtype.val ⁻¹' bag r ∩ Subtype.val ⁻¹' bag t from ⟨hsX, hst⟩)
    have htD_sub : bag tD ⊆ D ∪ openNeighborhood G D :=
      (mem_pmcs_iff.mp (hPsub (hbagP tD))).subset_union_openNeighborhood
        (isConnectedComponentOf_compl_openNeighborhood hD.connected) hND_sub htD_F
    exact ⟨tD, htD_F, htD_anc, hND_sub, htD_sub⟩
  obtain ⟨tC, htC_F, htC_anc, hNC_sub, htC_sub⟩ := hclosest_sub C hC
  let F : Set I := {t : I | (bag t ∩ C).Nonempty}
  have hF_conn : (T.induce F).Connected := hfiber_conn C hC
  have hbag_sub_C : ∀ t ∈ F, bag t ⊆ C ∪ openNeighborhood G C := by
    intro t htF y hy
    by_cases hyX : y ∈ X
    · have hyU : y ∈ U := hbagSub r hyX
      have hy_tC : y ∈ bag tC :=
        hTD.inter_subset_of_mem_path (hT.uniquePath_isPath r t) (htC_anc t htF)
          (show (⟨y, hyU⟩ : U) ∈ Subtype.val ⁻¹' bag r ∩ Subtype.val ⁻¹' bag t from ⟨hyX, hy⟩)
      exact htC_sub hy_tC
    · have hyBX : y ∈ B \ X := ⟨(hbagSub t hy).resolve_right fun hNB ↦ hyX (hr hNB), hyX⟩
      let D := connectedComponentOf G (B \ X) y hyBX
      have hD : IsConnectedComponentOf G (B \ X) D :=
        isConnectedComponentOf_connectedComponentOf G (B \ X) hyBX
      have hyD : y ∈ D := self_mem_connectedComponentOf G (B \ X) hyBX
      rcases hC.eq_or_disjoint hD with hEq | hdisj
      · exact Or.inl (hEq ▸ hyD)
      · exfalso
        have hFD_conn := hfiber_conn D hD
        obtain ⟨tD, htD_F, htD_anc, -, htD_sub⟩ := hclosest_sub D hD
        have ht_FD : t ∈ {t : I | (bag t ∩ D).Nonempty} := ⟨y, hy, hyD⟩
        have htC_on : tC ∈ (hT.uniquePath r t).support := htC_anc t htF
        have htD_on : tD ∈ (hT.uniquePath r t).support := htD_anc t ht_FD
        have hsplitC := hT.uniquePath_append_of_mem_support htC_on
        have hsplitD := hT.uniquePath_append_of_mem_support htD_on
        by_cases hC_le_D : tC ∈ (hT.uniquePath r tD).support
        · have htD_on_Ct : tD ∈ (hT.uniquePath tC t).support := by
            have h1 := hT.uniquePath_append_of_mem_support hC_le_D
            have h2 : (hT.uniquePath tC tD).append (hT.uniquePath tD t) = hT.uniquePath tC t := by
              have hpath : ((hT.uniquePath r tC).append
                  ((hT.uniquePath tC tD).append (hT.uniquePath tD t))).IsPath := by
                rw [Walk.append_assoc, h1, hsplitD]; exact hT.uniquePath_isPath r t
              exact hT.uniquePath_eq_of_isPath (Walk.IsPath.of_append_right hpath)
            rw [← h2, Walk.mem_support_append_iff]
            exact Or.inr (Walk.start_mem_support _)
          have htD_in_FC : tD ∈ F := uniquePath_subset_of_connected_induce hT hF_conn htC_F htF _
            htD_on_Ct
          obtain ⟨c, hc_tD, hcC⟩ := htD_in_FC
          rcases htD_sub hc_tD with hcD | hcND
          · exact Set.disjoint_left.mp hdisj hcC hcD
          · exact (hC.subset hcC).2 ((hXcap.isConnectedComponentOf_compl hD).openNeighborhood_subset
              hcND)
        · have htD_on_rC : tD ∈ (hT.uniquePath r tC).support := by
            have hmem := htD_on
            rw [← hsplitC, Walk.mem_support_append_iff] at hmem
            rcases hmem with h1 | h2
            · exact h1
            · exfalso
              have h3 : tC ∈ (hT.uniquePath r tD).support := by
                have hpath : ((hT.uniquePath r tC).append (hT.uniquePath tC tD)).IsPath := by
                  have htake := hT.uniquePath_append_of_mem_support h2
                  have hfull : ((hT.uniquePath r tC).append (hT.uniquePath tC tD)).append
                      (hT.uniquePath tD t) = hT.uniquePath r t := by
                    rw [← Walk.append_assoc, htake, hsplitC]
                  exact Walk.IsPath.of_append_left (hfull.symm ▸ hT.uniquePath_isPath r t)
                rw [← hT.uniquePath_eq_of_isPath hpath, Walk.mem_support_append_iff]
                exact Or.inl (Walk.end_mem_support _)
              exact hC_le_D h3
          have htC_on_Dt : tC ∈ (hT.uniquePath tD t).support := by
            have h1 := hT.uniquePath_append_of_mem_support htD_on_rC
            have h2 : (hT.uniquePath tD tC).append (hT.uniquePath tC t) = hT.uniquePath tD t := by
              have hpath : ((hT.uniquePath r tD).append
                  ((hT.uniquePath tD tC).append (hT.uniquePath tC t))).IsPath := by
                rw [Walk.append_assoc, h1, hsplitC]; exact hT.uniquePath_isPath r t
              exact hT.uniquePath_eq_of_isPath (Walk.IsPath.of_append_right hpath)
            rw [← h2, Walk.mem_support_append_iff]
            exact Or.inr (Walk.start_mem_support _)
          have htC_in_FD : tC ∈ {t : I | (bag t ∩ D).Nonempty} :=
            uniquePath_subset_of_connected_induce hT hFD_conn htD_F ht_FD _ htC_on_Dt
          obtain ⟨d, hd_tC, hdD⟩ := htC_in_FD
          rcases htC_sub hd_tC with hdC | hdNC
          · exact Set.disjoint_left.mp hdisj hdC hdD
          · exact (hD.subset hdD).2 (hCX.openNeighborhood_subset hdNC)
  refine ⟨hbag_sub_C, ?_, fun t ↦ hbagP t.1, fun t ↦ hbag_sub_C t.1 t.2, ⟨tC, htC_F⟩, hNC_sub⟩
  have hFTree : (T.induce F).IsTree :=
    ⟨hF_conn, fun _ c hc ↦ hT.isAcyclic (c.map (Embedding.induce F).toHom)
      (hc.map Subtype.val_injective)⟩
  have hCU : C ∪ openNeighborhood G C ⊆ U := fun _ hv ↦ hv.elim (fun h ↦ Or.inl (hC.subset h).1)
    fun h ↦ hbagSub r (hCX.openNeighborhood_subset h)
  refine ⟨hFTree, ?_, ?_, ?_⟩
  · ext ⟨v, hv⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    rcases hv with hvC | hvNC
    · have hvU : (⟨v, Or.inl (hC.subset hvC).1⟩ : U) ∈ ⋃ i, Subtype.val ⁻¹' bag i := by
        rw [hTD.iUnion_eq_univ]; trivial
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hvU
      exact ⟨⟨t, ⟨v, ht, hvC⟩⟩, ht⟩
    · exact ⟨⟨tC, htC_F⟩, hNC_sub hvNC⟩
  · intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    rcases hu with huC | huNC
    · obtain ⟨t, hut, hvt⟩ :=
        hTD.exists_bag_of_adj (u := ⟨u, hCU (Or.inl huC)⟩) (v := ⟨v, hCU hv⟩) huv
      exact ⟨⟨t, ⟨u, hut, huC⟩⟩, hut, hvt⟩
    · rcases hv with hvC | hvNC
      · obtain ⟨t, hut, hvt⟩ :=
          hTD.exists_bag_of_adj (u := ⟨u, hCU (Or.inr huNC)⟩) (v := ⟨v, hCU (Or.inl hvC)⟩) huv
        exact ⟨⟨t, ⟨v, hvt, hvC⟩⟩, hut, hvt⟩
      · exact ⟨⟨tC, htC_F⟩, hNC_sub huNC, hNC_sub hvNC⟩
  · intro ⟨v, hv⟩ ⟨⟨t₁, ht₁F⟩, hvt₁⟩ ⟨⟨t₂, ht₂F⟩, hvt₂⟩
    have hvU : v ∈ U := hCU hv
    have hvfiber : (T.induce {t : I | v ∈ bag t}).Connected := by
      rw [connected_iff]
      refine ⟨hTD.preconnected_fiber ⟨v, hvU⟩, ⟨⟨t₁, hvt₁⟩⟩⟩
    have hpathF := uniquePath_subset_of_connected_induce hT hF_conn ht₁F ht₂F
    have hpathV := uniquePath_subset_of_connected_induce hT hvfiber hvt₁ hvt₂
    refine reachable_induce_iff.mpr ?_
    have hpF : ∀ w ∈ (hT.uniquePath t₁ t₂).support, w ∈ F := hpathF
    refine ⟨(hT.uniquePath t₁ t₂).induce F hpF, fun w hw ↦ ?_⟩
    have hw_orig : w.1 ∈ (hT.uniquePath t₁ t₂).support := by
      have h1 : w.1 ∈ (((hT.uniquePath t₁ t₂).induce F hpF).map
          (Embedding.induce F).toHom).support := by
        rw [Walk.support_map, List.mem_map]; exact ⟨w, hw, rfl⟩
      rwa [Walk.map_induce] at h1
    exact hpathV w.1 hw_orig

end ComponentSeparation

/-! ### 3. Bouchitté–Todinca Recurrence (1) (`eqn:recurrence`, `main.tex:476-480`) -/

section BTRecurrence

variable {V : Type*}

/-- Gluing a family of trees `Tc c` (`c : κ`) with distinguished roots `rc c` onto a single new hub
node `none` produces a tree on `Option (Σ c : κ, J c)`. -/
private def starTree {κ : Type*} {J : κ → Type*} (Tc : ∀ c, SimpleGraph (J c))
    (rc : ∀ c, J c) : SimpleGraph (Option (Σ c : κ, J c)) where
  Adj x y :=
    match x, y with
    | none, some ⟨c, j⟩ => j = rc c
    | some ⟨c, j⟩, none => j = rc c
    | some ⟨c₁, j₁⟩, some ⟨c₂, j₂⟩ => ∃ h : c₁ = c₂, (Tc c₂).Adj (h ▸ j₁) j₂
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨c₁, j₁⟩) (_ | ⟨c₂, j₂⟩) h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, hadj⟩; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨c, j⟩) h
    · exact h
    · rcases h with ⟨_, hadj⟩; exact hadj.ne rfl⟩

private lemma starTree_isTree {κ : Type*} {J : κ → Type*} {Tc : ∀ c, SimpleGraph (J c)}
    (hTc : ∀ c, (Tc c).IsTree) (rc : ∀ c, J c) : (starTree Tc rc).IsTree := by
  classical
  let S := starTree Tc rc
  let homC (c : κ) : Tc c →g S :=
    { toFun := fun j ↦ some ⟨c, j⟩
      map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
  have hconn : S.Connected := by
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨none⟩⟩
    have hto_none : ∀ z : Option (Σ c : κ, J c), S.Reachable z none := by
      rintro (_ | ⟨c, j⟩)
      · exact .refl _
      · obtain ⟨p⟩ := (hTc c).connected j (rc c)
        exact (p.map (homC c)).reachable.trans
          (Adj.reachable (show S.Adj (some ⟨c, rc c⟩) none from rfl))
    exact (hto_none x).trans (hto_none y).symm
  refine ⟨hconn, fun u c hc ↦ ?_⟩
  by_cases hnone : none ∈ c.support
  · let cr := c.rotate none hnone
    have hcr : cr.IsCycle := hc.rotate hnone
    have h3 : 3 ≤ cr.length := hcr.three_le_length
    have hadj01 : S.Adj none (cr.getVert 1) := by
      have := cr.adj_getVert_succ (i := 0) (by omega)
      simpa [Walk.getVert_zero] using this
    cases h1 : cr.getVert 1 with
    | none => rw [h1] at hadj01; exact hadj01
    | some p₁ =>
      rcases p₁ with ⟨c₁, j₁⟩
      rw [h1] at hadj01
      have hj₁ : j₁ = rc c₁ := hadj01
      have hstay : ∀ k : ℕ, 1 ≤ k → k < cr.length →
          ∃ j : J c₁, cr.getVert k = some ⟨c₁, j⟩ := by
        intro k hk1 hkL
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; exact ⟨j₁, h1⟩
          · obtain ⟨jm, hm_eq⟩ := ih (by omega) (by omega)
            have hadjm : S.Adj (some ⟨c₁, jm⟩) (cr.getVert (m + 1)) := by
              rw [← hm_eq]; exact cr.adj_getVert_succ (by omega)
            cases hnext : cr.getVert (m + 1) with
            | none =>
              have hne_end := (hcr.getVert_endpoint_iff (i := m + 1) (by omega)).mp hnext
              omega
            | some p' =>
              rcases p' with ⟨c', j'⟩
              rw [hnext] at hadjm
              rcases hadjm with ⟨rfl, _⟩
              exact ⟨j', rfl⟩
      obtain ⟨jL, hpen_eq⟩ := hstay (cr.length - 1) (by omega) (by omega)
      have hadjL : S.Adj (some ⟨c₁, jL⟩) none := by
        have := cr.adj_getVert_succ (i := cr.length - 1) (by omega)
        rw [hpen_eq, show cr.length - 1 + 1 = cr.length by omega, Walk.getVert_length] at this
        exact this
      have hjL : jL = rc c₁ := hadjL
      have hEq1L : cr.getVert 1 = cr.getVert (cr.length - 1) := by
        rw [h1, hpen_eq, hj₁, hjL]
      have h1_lt : (1 : ℕ) ≤ cr.length - 1 := by omega
      have := hcr.getVert_injOn' h1_lt (le_refl (cr.length - 1)) hEq1L
      omega
  · cases hu : u with
    | none => exact hnone (hu ▸ c.start_mem_support)
    | some p₀ =>
      rcases p₀ with ⟨c₀, j₀⟩
      subst hu
      have hstay : ∀ w ∈ c.support, ∃ j : J c₀, w = some ⟨c₀, j⟩ := by
        have hstep : ∀ {x y : Option (Σ c : κ, J c)} (p : S.Walk x y),
            (∀ w ∈ p.support, w ≠ none) → (∃ j, x = some ⟨c₀, j⟩) →
            ∀ w ∈ p.support, ∃ j : J c₀, w = some ⟨c₀, j⟩ := by
          intro x y p
          induction p with
          | nil =>
            intro _ hx w hw
            simp only [Walk.support_nil, List.mem_singleton] at hw
            rwa [hw]
          | @cons a b _ hab _ ih =>
            intro hno ⟨ja, ha⟩ w hw
            have hb_ne : b ≠ none := hno b (by simp)
            cases hb : b with
            | none => exact (hb_ne hb).elim
            | some pb =>
              rcases pb with ⟨cb, jb⟩
              rw [ha, hb] at hab
              rcases hab with ⟨rfl, _⟩
              rw [Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact ⟨ja, ha⟩
              · exact ih (fun z hz ↦ hno z (by simp [hz])) ⟨jb, hb⟩ w hw'
        exact hstep c (fun w hw hEq ↦ hnone (hEq ▸ hw)) ⟨j₀, rfl⟩
      have hproj_aux : ∀ {a b : Option (Σ c : κ, J c)} (p : S.Walk a b),
          (∀ w ∈ p.support, ∃ j : J c₀, w = some ⟨c₀, j⟩) →
          ∀ (x y : J c₀) (ha : a = some ⟨c₀, x⟩) (hb : b = some ⟨c₀, y⟩),
            ∃ q : (Tc c₀).Walk x y, p.copy ha hb = q.map (homC c₀) := by
        intro a b p
        induction p with
        | nil =>
          intro _ x y ha hb
          have hxy : x = y := by
            have := ha.symm.trans hb
            injection this with h1
            exact eq_of_heq (Sigma.mk.inj h1).2
          subst hxy ha
          exact ⟨.nil, rfl⟩
        | @cons u₁ v₁ _ huv p' ih =>
          intro hall x y ha hb
          obtain ⟨j₁, hv₁⟩ := hall v₁ (by simp)
          have hadj : (Tc c₀).Adj x j₁ := by
            rw [ha, hv₁] at huv
            rcases huv with ⟨_, h⟩
            exact h
          obtain ⟨q', hq'⟩ := ih (fun w hw ↦ hall w (by simp [hw])) j₁ y hv₁ hb
          refine ⟨.cons hadj q', ?_⟩
          subst ha hb hv₁
          exact congrArg (Walk.cons huv) (by simpa using hq')
      obtain ⟨q, hq⟩ := hproj_aux c hstay j₀ j₀ rfl rfl
      have hq' : c = q.map (homC c₀) := by simpa using hq
      have hq_cyc : q.IsCycle := by
        rw [Walk.isCycle_def]
        refine ⟨?_, ?_, ?_⟩
        · rw [Walk.isTrail_def]
          have htr := hc.isTrail.edges_nodup
          rw [hq', Walk.edges_map] at htr
          exact List.Nodup.of_map _ htr
        · intro hnil
          rw [hnil, Walk.map_nil] at hq'
          exact hc.ne_nil hq'
        · have hnd := hc.support_nodup
          cases q with
          | nil => exact (hc.ne_nil (by simpa using hq')).elim
          | cons _ q' =>
            rw [hq', Walk.map_cons, Walk.support_cons, List.tail_cons, Walk.support_map] at hnd
            simpa [Walk.support_cons] using List.Nodup.of_map _ hnd
      exact (hTc c₀).isAcyclic q hq_cyc

/-- **Bouchitté–Todinca Recurrence (1)** (weighted form, `eqn:recurrence`, `main.tex:476-480`):
for any finite graph `G`, subset `P ⊆ Π(G)`, weight function `ω : Set V → ℕ`, and vertex subset
`B ⊆ V` (in particular, every block `B` of `G`),
`tw_P(G, B, ω) = min_{X ∈ B_P(B)} max(ω(X), max_{C ∈ C(B \ X)} tw_P(G, C, ω))`. -/
theorem blockWeightedTreewidth_eq_iInf [Finite V] {G : SimpleGraph V} {P : Set (Set V)}
    (hPsub : P ⊆ pmcs G) (ω : Set V → ℕ) (B : Set V) :
    blockWeightedTreewidth G P ω B =
      ⨅ (X : Set V) (_ : IsCap G P B X),
        max (ω X : ℕ∞)
          (⨆ (C : Set V) (_ : IsConnectedComponentOf G (B \ X) C),
            blockWeightedTreewidth G P ω C) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  apply le_antisymm
  · refine le_iInf fun X ↦ le_iInf fun hX ↦ ?_
    by_cases htop :
        (⨆ (C : Set V) (_ : IsConnectedComponentOf G (B \ X) C),
          blockWeightedTreewidth G P ω C) = ⊤
    · rw [htop, max_top_right]; exact le_top
    · set κ := {C : Set V // IsConnectedComponentOf G (B \ X) C}
      have : Finite κ := Subtype.finite
      have hC_lt : ∀ c : κ, blockWeightedTreewidth G P ω c.1 < ⊤ := fun c ↦ by
        refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr htop)
        exact le_iSup_of_le c.1 (le_iSup_of_le c.2 le_rfl)
      choose mC TC bagC hPC hWC using fun c : κ ↦
        exists_isPartialTD_of_blockWeightedTreewidth_lt_top (hC_lt c)
      choose rC hrC using fun c : κ ↦ (hPC c).2.2.2
      let I := Option (Σ c : κ, Fin (mC c))
      have : Finite I := inferInstance
      let _ : Fintype I := Fintype.ofFinite I
      let S : SimpleGraph I := starTree TC rC
      let bag : I → Set V := fun x ↦ match x with
        | none => X
        | some ⟨c, j⟩ => bagC c j
      have hSTree : S.IsTree := starTree_isTree (fun c ↦ (hPC c).1.isTree) rC
      let U : Set V := B ∪ openNeighborhood G B
      have hC_sub_U : ∀ c : κ, c.1 ∪ openNeighborhood G c.1 ⊆ U := fun c v hv ↦ by
        rcases hv with hvC | hvNC
        · exact Or.inl (c.2.subset hvC).1
        · exact hX.2.2.2 ((hX.isBlock_of_component c.2).2 hvNC)
      have hbag_sub_U : ∀ x : I, bag x ⊆ U := by
        rintro (_ | ⟨c, j⟩)
        · exact hX.2.2.2
        · exact ((hPC c).2.2.1 j).trans (hC_sub_U c)
      have hP_S : IsPartialTD G P B S bag := by
        refine ⟨⟨hSTree, ?_, ?_, ?_⟩, ?_, hbag_sub_U, none, hX.2.2.1⟩
        · ext ⟨v, hv⟩
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
          by_cases hvX : v ∈ X
          · exact ⟨none, hvX⟩
          · have hvBX : v ∈ B \ X := ⟨hv.resolve_right fun hNB ↦ hvX (hX.2.2.1 hNB), hvX⟩
            let c : κ := ⟨connectedComponentOf G (B \ X) v hvBX,
              isConnectedComponentOf_connectedComponentOf G (B \ X) hvBX⟩
            have hvc : v ∈ c.1 := self_mem_connectedComponentOf G (B \ X) hvBX
            have hmem : (⟨v, Or.inl hvc⟩ : ↥(c.1 ∪ openNeighborhood G c.1)) ∈
                ⋃ j, Subtype.val ⁻¹' bagC c j := by
              rw [(hPC c).1.iUnion_eq_univ]; trivial
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
            exact ⟨some ⟨c, j⟩, hj⟩
        · intro ⟨u, hu⟩ ⟨v, hv⟩ huv
          by_cases huX : u ∈ X
          · by_cases hvX : v ∈ X
            · exact ⟨none, huX, hvX⟩
            · have hvBX : v ∈ B \ X := ⟨hv.resolve_right fun hNB ↦ hvX (hX.2.2.1 hNB), hvX⟩
              let c : κ := ⟨connectedComponentOf G (B \ X) v hvBX,
                isConnectedComponentOf_connectedComponentOf G (B \ X) hvBX⟩
              have hvc : v ∈ c.1 := self_mem_connectedComponentOf G (B \ X) hvBX
              have huNc : u ∈ openNeighborhood G c.1 := mem_openNeighborhood_iff.mpr
                ⟨fun huc ↦ (c.2.subset huc).2 huX, v, hvc, huv.symm⟩
              obtain ⟨j, huj, hvj⟩ := (hPC c).1.exists_bag_of_adj
                (u := ⟨u, Or.inr huNc⟩) (v := ⟨v, Or.inl hvc⟩) huv
              exact ⟨some ⟨c, j⟩, huj, hvj⟩
          · have huBX : u ∈ B \ X := ⟨hu.resolve_right fun hNB ↦ huX (hX.2.2.1 hNB), huX⟩
            let c : κ := ⟨connectedComponentOf G (B \ X) u huBX,
              isConnectedComponentOf_connectedComponentOf G (B \ X) huBX⟩
            have huc : u ∈ c.1 := self_mem_connectedComponentOf G (B \ X) huBX
            have hv_in : v ∈ c.1 ∪ openNeighborhood G c.1 := by
              by_cases hvc : v ∈ c.1
              · exact Or.inl hvc
              · exact Or.inr (mem_openNeighborhood_iff.mpr ⟨hvc, u, huc, huv⟩)
            obtain ⟨j, huj, hvj⟩ := (hPC c).1.exists_bag_of_adj
              (u := ⟨u, Or.inl huc⟩) (v := ⟨v, hv_in⟩) huv
            exact ⟨some ⟨c, j⟩, huj, hvj⟩
        · intro ⟨v, hv⟩ x y
          by_cases hvX : v ∈ X
          · have hto_none : ∀ z : {i : I | v ∈ bag i},
                (S.induce {i : I | v ∈ bag i}).Reachable z ⟨none, hvX⟩ := by
              rintro ⟨_ | ⟨c, j⟩, hzv⟩
              · exact .refl _
              · have hvNc : v ∈ openNeighborhood G c.1 :=
                  ((hPC c).2.2.1 j hzv).resolve_left fun hvc ↦ (c.2.subset hvc).2 hvX
                have hvr : v ∈ bagC c (rC c) := hrC c hvNc
                obtain ⟨p⟩ := (hPC c).1.preconnected_fiber ⟨v, Or.inr hvNc⟩ ⟨j, hzv⟩ ⟨rC c, hvr⟩
                let f : (TC c).induce {t | (⟨v, Or.inr hvNc⟩ : ↥(c.1 ∪ openNeighborhood G c.1)) ∈
                    Subtype.val ⁻¹' bagC c t} →g S.induce {i : I | v ∈ bag i} :=
                  { toFun := fun z ↦ ⟨some ⟨c, z.1⟩, z.2⟩
                    map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
                have hp_S : (S.induce {i : I | v ∈ bag i}).Reachable
                    ⟨some ⟨c, j⟩, hzv⟩ ⟨some ⟨c, rC c⟩, hvr⟩ :=
                  Walk.reachable (p.map f)
                exact hp_S.trans (Adj.reachable (G := S.induce {i : I | v ∈ bag i})
                  (show S.Adj (some ⟨c, rC c⟩) none from rfl))
            exact (hto_none x).trans (hto_none y).symm
          · have hvBX : v ∈ B \ X := ⟨hv.resolve_right fun hNB ↦ hvX (hX.2.2.1 hNB), hvX⟩
            let c₀ : κ := ⟨connectedComponentOf G (B \ X) v hvBX,
              isConnectedComponentOf_connectedComponentOf G (B \ X) hvBX⟩
            have hvc₀ : v ∈ c₀.1 := self_mem_connectedComponentOf G (B \ X) hvBX
            have honly : ∀ z : {i : I | v ∈ bag i}, ∃ j : Fin (mC c₀), z.1 = some ⟨c₀, j⟩ := by
              rintro ⟨_ | ⟨c, j⟩, hzv⟩
              · exact (hvX hzv).elim
              · have hvc : v ∈ c.1 :=
                  ((hPC c).2.2.1 j hzv).resolve_right fun hNc ↦
                    hvX ((hX.isBlock_of_component c.2).2 hNc)
                have hceq : c = c₀ := Subtype.ext (c.2.eq_of_mem c₀.2 hvc hvc₀)
                subst hceq; exact ⟨j, rfl⟩
            obtain ⟨jx, hjx⟩ := honly x
            obtain ⟨jy, hjy⟩ := honly y
            have hxv : v ∈ bagC c₀ jx := by
              have := x.2; rw [hjx] at this; exact this
            have hyv : v ∈ bagC c₀ jy := by
              have := y.2; rw [hjy] at this; exact this
            obtain ⟨p⟩ := (hPC c₀).1.preconnected_fiber ⟨v, Or.inl hvc₀⟩ ⟨jx, hxv⟩ ⟨jy, hyv⟩
            let f : (TC c₀).induce {t | (⟨v, Or.inl hvc₀⟩ : ↥(c₀.1 ∪ openNeighborhood G c₀.1)) ∈
                Subtype.val ⁻¹' bagC c₀ t} →g S.induce {i : I | v ∈ bag i} :=
              { toFun := fun z ↦ ⟨some ⟨c₀, z.1⟩, z.2⟩
                map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
            have hreach : (S.induce {i : I | v ∈ bag i}).Reachable
                ⟨some ⟨c₀, jx⟩, hxv⟩ ⟨some ⟨c₀, jy⟩, hyv⟩ :=
              Walk.reachable (p.map f)
            have hx_eq : x = ⟨some ⟨c₀, jx⟩, hxv⟩ := Subtype.ext hjx
            have hy_eq : y = ⟨some ⟨c₀, jy⟩, hyv⟩ := Subtype.ext hjy
            rwa [hx_eq, hy_eq]
        · rintro (_ | ⟨c, j⟩)
          · exact hX.1
          · exact (hPC c).2.1 j
      let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
      let S' : SimpleGraph (Fin (Fintype.card I)) := S.map e
      let bag' : Fin (Fintype.card I) → Set V := bag ∘ e.symm
      have hP' : IsPartialTD G P B S' bag' := by
        let hIso : S ≃g S' := Iso.map e S
        exact ⟨hP_S.1.comap_treeIso hIso.symm, fun k ↦ hP_S.2.1 (e.symm k),
          fun k ↦ hP_S.2.2.1 (e.symm k), e none, by simpa [bag'] using hX.2.2.1⟩
      refine (blockWeightedTreewidth_le_of_isPartialTD hP').trans ?_
      rw [weightedWidth_le_iff]
      intro k
      cases hk : e.symm k with
      | none =>
        have hEq : bag' k = X := by simp [bag', hk, bag]
        rw [hEq]; exact le_max_left _ _
      | some p =>
        rcases p with ⟨c, j⟩
        have hEq : bag' k = bagC c j := by simp [bag', hk, bag]
        rw [hEq]
        refine le_trans ?_ (le_max_right _ _)
        refine le_trans ?_ (le_iSup_of_le c.1 (le_iSup_of_le c.2 le_rfl))
        rw [← hWC c]
        exact le_iSup (fun j' : Fin (mC c) ↦ (ω (bagC c j') : ℕ∞)) j
  · refine le_iInf fun m ↦ le_iInf fun T ↦ le_iInf fun bag ↦ le_iInf fun hP ↦ ?_
    obtain ⟨r, hr⟩ := hP.2.2.2
    have hXcap : IsCap G P B (bag r) :=
      ⟨hP.2.1 r, mem_pmcs_iff.mp (hPsub (hP.2.1 r)), hr, hP.2.2.1 r⟩
    refine iInf_le_of_le (bag r) (iInf_le_of_le hXcap ?_)
    refine max_le (le_iSup (fun i : Fin m ↦ (ω (bag i) : ℕ∞)) r) ?_
    refine iSup_le fun C ↦ iSup_le fun hC ↦ ?_
    obtain ⟨-, hPC⟩ := hP.restrict_component hPsub hr hC
    let F : Set (Fin m) := {t : Fin m | (bag t ∩ C).Nonempty}
    let _ : Fintype F := Fintype.ofFinite F
    let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
    let TC' : SimpleGraph (Fin (Fintype.card F)) := (T.induce F).map e
    let bagC' : Fin (Fintype.card F) → Set V := fun k ↦ bag (e.symm k).1
    have hPC' : IsPartialTD G P C TC' bagC' := by
      let hIso : T.induce F ≃g TC' := Iso.map e (T.induce F)
      obtain ⟨rC, hrC⟩ := hPC.2.2.2
      exact ⟨hPC.1.comap_treeIso hIso.symm, fun k ↦ hPC.2.1 (e.symm k),
        fun k ↦ hPC.2.2.1 (e.symm k), e rC, by simpa [bagC'] using hrC⟩
    refine (blockWeightedTreewidth_le_of_isPartialTD hPC').trans ?_
    rw [weightedWidth_le_iff]
    intro k
    exact le_iSup (fun i : Fin m ↦ (ω (bag i) : ℕ∞)) (e.symm k).1

/-- **Bouchitté–Todinca Recurrence (1)** (unweighted form, `eqn:recurrence`, `main.tex:476-480`):
`tw_P(G, B) = min_{X ∈ B_P(B)} max(|X| - 1, max_{C ∈ C(B \ X)} tw_P(G, C))`. -/
theorem blockTreewidth_eq_iInf [Finite V] {G : SimpleGraph V} {P : Set (Set V)}
    (hPsub : P ⊆ pmcs G) (B : Set V) :
    blockTreewidth G P B =
      ⨅ (X : Set V) (_ : IsCap G P B X),
        max ((X.ncard - 1 : ℕ) : ℕ∞)
          (⨆ (C : Set V) (_ : IsConnectedComponentOf G (B \ X) C), blockTreewidth G P C) :=
  blockWeightedTreewidth_eq_iInf hPsub (fun U ↦ U.ncard - 1) B

end BTRecurrence

end Papers.arxiv_2307_01318
