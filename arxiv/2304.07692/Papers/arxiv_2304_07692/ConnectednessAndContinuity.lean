module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Topological properties of
   some classes of submodules", arXiv:2304.07692 (v1), https://arxiv.org/abs/2304.07692. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07692.StructureSpace

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Connectedness and Continuity of Structure Spaces (Subsections 2.3 and 2.4)

This module formalizes Subsections 2.3 (`main.tex:362-395`) and 2.4 (`main.tex:396-430`) of
Amartya Goswami, *Topological properties of some classes of submodules* (`arXiv:2304.07692v1`).

## Main declarations

- `Papers.arxiv_2304_07692.StronglyDisconnects`: a closed subbasis (or closed basis) $\mathcal{S}$
  strongly disconnects a space $X$ when there exist nonempty disjoint $A, B \in \mathcal{S}$
  covering $X$.
- `Papers.arxiv_2304_07692.StructureSpace.closedBasis`: the canonical closed basis of finite
  unions of subbasis closed sets $\mathcal{C}(N)$ in `StructureSpace D`, together with closure
  under binary intersections (`StructureSpace.inter_mem_closedBasis`).
- `Papers.arxiv_2304_07692.stronglyDisconnects_of_compactSpace_of_not_connectedSpace`: every
  closed basis closed under binary intersections strongly disconnects any nonempty quasi-compact
  disconnected space (Lemma 2.20).
- `Papers.arxiv_2304_07692.not_connectedSpace_iff_stronglyDisconnects_closedBasis`: a nonempty
  quasi-compact structure space `StructureSpace D` is disconnected if and only if its closed
  basis strongly disconnects it (Theorem 2.21).
- `Papers.arxiv_2304_07692.connectedSpace_of_bot_mem`,
  `Papers.arxiv_2304_07692.connectedSpace_properClass`,
  `Papers.arxiv_2304_07692.connectedSpace_fgProperClass`, and
  `Papers.arxiv_2304_07692.connectedSpace_cyclicProperClass`: connectedness of `StructureSpace D`
  whenever $0 \in \mathcal{D}(M)$, and applications to proper, finitely generated, and cyclic
  submodules (Theorem 2.22 and Corollary 2.23).
- `Papers.arxiv_2304_07692.HasContractionProperty`,
  `Papers.arxiv_2304_07692.pullbackMap`,
  `Papers.arxiv_2304_07692.continuous_pullbackMap`,
  `Papers.arxiv_2304_07692.isEmbedding_pullbackMap_of_surjective`,
  `Papers.arxiv_2304_07692.homeomorphSubbasisClosedKerOfSurjective`,
  `Papers.arxiv_2304_07692.closure_range_pullbackMap_of_bot_mem`,
  `Papers.arxiv_2304_07692.denseRange_pullbackMap_iff`, and
  `Papers.arxiv_2304_07692.homeomorphSubbasisClosedMkQ`: continuity, closed-embedding / quotient
  homeomorphism, and dense-range criteria for the contraction map $\phi_! : \mathcal{D}(M') \to
  \mathcal{D}(M)$ induced by a module homomorphism $\phi : M \to M'$ (Proposition 2.24 and
  Corollary 2.25).

## Source correspondence

- Lemma 2.20 (`main.tex:369-371`):
  `stronglyDisconnects_of_compactSpace_of_not_connectedSpace`,
  `StructureSpace.inter_mem_closedBasis`.
- Theorem 2.21 (`main.tex:376-378`):
  `not_connectedSpace_iff_stronglyDisconnects_closedBasis`.
- Theorem 2.22 (`main.tex:383-385`): `connectedSpace_of_bot_mem`.
- Corollary 2.23 (`main.tex:392-394`): `connectedSpace_properClass`,
  `connectedSpace_fgProperClass`, `connectedSpace_cyclicProperClass`.
- Proposition 2.24 (`main.tex:403-413`):
  `continuous_pullbackMap` (`(1)`), `isEmbedding_pullbackMap_of_surjective` and
  `homeomorphSubbasisClosedKerOfSurjective` (`(2)`),
  `closure_range_pullbackMap_of_bot_mem` and `denseRange_pullbackMap_iff` (`(3)`).
- Corollary 2.25 (`main.tex:426-429`): `homeomorphSubbasisClosedMkQ`,
  `homeomorphSubbasisClosedProperClassMkQ`, `homeomorphSubbasisClosedPrimeClassMkQ`.

## Formalization notes

- In Lemma 2.20 (`main.tex:369-371`) and Theorem 2.21 (`main.tex:376-378`), `[Nonempty X]` and
  `[Nonempty (StructureSpace D)]` are included because Mathlib's `ConnectedSpace` requires
  nonemptiness (so the empty space satisfies `¬ ConnectedSpace ∅` while admitting no nonempty
  covering subsets $A, B$). Lemma 2.20 also weakens closure under finite intersections to closure
  under binary intersections. Likewise, Corollary 2.23 (`main.tex:392-394`) includes
  `[Nontrivial M]` so that `⊥ ≠ ⊤` and the structure spaces are nonempty.
- In `arXiv:2304.07692v1`, Proposition 2.24(2) (`main.tex:409-410`) states that
  for a surjective homomorphism $\phi : M \to M'$ with the contraction property,
  $\mathcal{D}(M') \cong \mathcal{C}(\ker \phi)$ without assuming that submodules in
  $\mathcal{D}(M)$ containing $\ker \phi$ push forward into $\mathcal{D}(M')$; for
  $M = \mathbb{Z}$, $M' = \mathbb{Z}/4\mathbb{Z}$,
  $\mathcal{D}(M) = \mathrm{properClass}(\mathbb{Z})$, and
  $\mathcal{D}(M') = \mathrm{maximalClass}(\mathbb{Z}/4\mathbb{Z})$, $\phi$ satisfies the
  contraction property while $\mathcal{D}(M')$ has size $1$ and $\mathcal{C}(\ker \phi)$ has
  size $2$ (`Errata.lean`).
- Similarly, Proposition 2.24(3) (`main.tex:411-412`) states that
  $\phi_!(\mathcal{D}(M'))$ is dense in $\mathcal{D}(M)$ iff $\ker \phi \subseteq \bigcap_{L \in
  \mathcal{D}(M)} L$, using the closure formula $\overline{\phi_!(\mathcal{D}(M'))} =
  \mathcal{C}(\ker \phi)$ (`main.tex:422`), which requires an additional hypothesis such as
  $0 \in \mathcal{D}(M')$ (note that $\bigcap_{L' \in \mathcal{D}(M')} \phi^{-1}(L') = \ker \phi$
  alone does not suffice when closed sets are intersections of finite unions of subbasis closed
  sets). For $\phi = \mathrm{id}_{\mathbb{Z}}$, $\mathcal{D}(M) = \mathrm{properClass}(\mathbb{Z})$,
  and $\mathcal{D}(M') = \{2\mathbb{Z}\}$, one has
  $\ker \phi = 0 \subseteq \bigcap_{L \in \mathcal{D}(M)} L$ while
  $\overline{\phi_!(\mathcal{D}(M'))} = \{2\mathbb{Z}\} \neq \mathcal{D}(M)$ (`Errata.lean`).
-/

public section

namespace Papers.arxiv_2304_07692

open Submodule Topology TopologicalSpace

/-! ### Subsection 2.3: Strong disconnection, closed basis, and connectedness -/

section Connectedness

/-- A family $\mathcal{S}$ of subsets of a topological space $X$ **strongly disconnects** $X$ if
there exist two nonempty disjoint members $A, B \in \mathcal{S}$ whose union is all of $X$. -/
@[expose]
def StronglyDisconnects {X : Type*} (S : Set (Set X)) : Prop :=
  ∃ A ∈ S, ∃ B ∈ S, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B

/-- If a family $\mathcal{S}$ of closed sets strongly disconnects $X$, then $X$ is disconnected. -/
theorem not_connectedSpace_of_stronglyDisconnects {X : Type*} [TopologicalSpace X]
    {S : Set (Set X)} (hclosed : ∀ A ∈ S, IsClosed A) (hdisc : StronglyDisconnects S) :
    ¬ ConnectedSpace X := by
  obtain ⟨A, hAS, B, hBS, hAne, hBne, huniv, hdisj⟩ := hdisc
  intro hconn
  have : ConnectedSpace X := hconn
  have hcompl : Aᶜ = B := by
    ext x
    simp only [Set.mem_compl_iff]
    refine ⟨fun hxA ↦ ?_, fun hxB hxA ↦ Set.disjoint_left.mp hdisj hxA hxB⟩
    rcases (Set.ext_iff.mp huniv x).mpr trivial with hx | hx
    · exact absurd hx hxA
    · exact hx
  have hAopen : IsOpen A := by
    rw [← isClosed_compl_iff, hcompl]
    exact hclosed B hBS
  have hclopen : IsClopen A := ⟨hclosed A hAS, hAopen⟩
  rcases isClopen_iff.mp hclopen with hAempty | hAuniv
  · exact hAne.ne_empty hAempty
  · obtain ⟨b, hb⟩ := hBne
    have hbA : b ∈ A := hAuniv.symm ▸ trivial
    exact Set.disjoint_left.mp hdisj hbA hb

/-- **Lemma 2.20 (general topological form)**: if a nonempty quasi-compact space $X$ is
disconnected, then every closed basis $\mathcal{B}$ of $X$ that is closed under binary
intersections strongly disconnects $X$. -/
theorem stronglyDisconnects_of_compactSpace_of_not_connectedSpace
    {X : Type*} [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    (hdisc : ¬ ConnectedSpace X) {B : Set (Set X)}
    (hclosed : ∀ K ∈ B, IsClosed K)
    (hbasis : ∀ E : Set X, IsClosed E → E = ⋂₀ {K ∈ B | E ⊆ K})
    (hinter : ∀ K₁ ∈ B, ∀ K₂ ∈ B, K₁ ∩ K₂ ∈ B) :
    StronglyDisconnects B := by
  classical
  have hnotpre : ¬ IsPreconnected (Set.univ : Set X) := fun hpre ↦
    hdisc { toPreconnectedSpace := ⟨hpre⟩, toNonempty := inferInstance }
  rw [@isPreconnected_iff_subset_of_fully_disjoint_closed _ _ _ isClosed_univ] at hnotpre
  push Not at hnotpre
  obtain ⟨U, V, hUclosed, hVclosed, huniv, hdisjUV, hnotU, hnotV⟩ := hnotpre
  have hUne : U.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hUempty
    apply hnotV
    intro x _
    rcases huniv trivial with hxU | hxV
    · rw [hUempty] at hxU
      exact False.elim hxU
    · exact hxV
  have hVne : V.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hVempty
    apply hnotU
    intro x _
    rcases huniv trivial with hxU | hxV
    · exact hxU
    · rw [hVempty] at hxV
      exact False.elim hxV
  let I : Set (Set X) := {K ∈ B | U ⊆ K}
  let J : Set (Set X) := {L ∈ B | V ⊆ L}
  have hUeq : U = ⋂₀ I := hbasis U hUclosed
  have hVeq : V = ⋂₀ J := hbasis V hVclosed
  have hIne : I.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hUall : U = Set.univ := by
      rw [hUeq, hempty, Set.sInter_empty]
    obtain ⟨v, hv⟩ := hVne
    have hvU : v ∈ U := hUall.symm ▸ trivial
    exact Set.disjoint_left.mp hdisjUV hvU hv
  have hJne : J.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hVall : V = Set.univ := by
      rw [hVeq, hempty, Set.sInter_empty]
    obtain ⟨u, hu⟩ := hUne
    have huV : u ∈ V := hVall.symm ▸ trivial
    exact Set.disjoint_left.mp hdisjUV hu huV
  let fam : I ⊕ J → Set X := Sum.elim Subtype.val Subtype.val
  have hfam_closed : ∀ i : I ⊕ J, IsClosed (fam i) := by
    rintro (⟨K, hKB, _⟩ | ⟨L, hLB, _⟩)
    · exact hclosed K hKB
    · exact hclosed L hLB
  have hinter_empty : (⋂ i : I ⊕ J, fam i) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Sum.forall, fam, Sum.elim_inl, Sum.elim_inr,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hxI hxJ
    have hxU : x ∈ U := hUeq.symm ▸ Set.mem_sInter.mpr fun K hK ↦ hxI ⟨K, hK⟩
    have hxV : x ∈ V := hVeq.symm ▸ Set.mem_sInter.mpr fun L hL ↦ hxJ ⟨L, hL⟩
    exact Set.disjoint_left.mp hdisjUV hxU hxV
  have hcomp_univ : IsCompact (Set.univ : Set X) := CompactSpace.isCompact_univ
  have huniv_sub : (Set.univ : Set X) ⊆ ⋃ i : I ⊕ J, (fam i)ᶜ := by
    intro x _
    have hxnot : x ∉ ⋂ i : I ⊕ J, fam i := by
      rw [hinter_empty]
      exact Set.notMem_empty x
    simp only [Set.mem_iInter, not_forall] at hxnot
    obtain ⟨i, hi⟩ := hxnot
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨F, hF⟩ := hcomp_univ.elim_finite_subcover (fun i ↦ (fam i)ᶜ)
    (fun i ↦ (hfam_closed i).isOpen_compl) huniv_sub
  obtain ⟨K₀, hK₀I⟩ := hIne
  obtain ⟨L₀, hL₀J⟩ := hJne
  let F₁ : Finset I := insert ⟨K₀, hK₀I⟩ (F.preimage Sum.inl Sum.inl_injective.injOn)
  let F₂ : Finset J := insert ⟨L₀, hL₀J⟩ (F.preimage Sum.inr Sum.inr_injective.injOn)
  have hF₁ne : F₁.Nonempty := Finset.insert_nonempty _ _
  have hF₂ne : F₂.Nonempty := Finset.insert_nonempty _ _
  have hfin_inter_mem : ∀ (S : Finset (Set X)), S.Nonempty → (∀ K ∈ S, K ∈ B) →
      (⋂ K ∈ S, K) ∈ B := by
    intro S hSne
    induction hSne using Finset.Nonempty.cons_induction with
    | singleton a =>
      intro ha
      simpa using ha a (Finset.mem_singleton_self a)
    | cons a s ha hs ih =>
      intro hall
      have hcons : (⋂ K ∈ Finset.cons a s ha, K) = a ∩ ⋂ K ∈ s, K := by
        ext x
        simp
      rw [hcons]
      exact hinter a (hall a (Finset.mem_cons_self a s)) _
        (ih fun K hKs ↦ hall K (Finset.mem_cons_of_mem hKs))
  let S₁ : Finset (Set X) := F₁.image Subtype.val
  let S₂ : Finset (Set X) := F₂.image Subtype.val
  let A : Set X := ⋂ K ∈ S₁, K
  let B' : Set X := ⋂ L ∈ S₂, L
  have hAB : A ∈ B := hfin_inter_mem S₁ (hF₁ne.image _) (by
    intro K hKS₁
    obtain ⟨⟨K', hK'I⟩, _, rfl⟩ := Finset.mem_image.mp hKS₁
    exact hK'I.1)
  have hB'B : B' ∈ B := hfin_inter_mem S₂ (hF₂ne.image _) (by
    intro L hLS₂
    obtain ⟨⟨L', hL'J⟩, _, rfl⟩ := Finset.mem_image.mp hLS₂
    exact hL'J.1)
  have hUA : U ⊆ A := by
    intro u hu
    simp only [A, Set.mem_iInter]
    intro K hKS₁
    obtain ⟨⟨K', hK'I⟩, _, rfl⟩ := Finset.mem_image.mp hKS₁
    exact hK'I.2 hu
  have hVB' : V ⊆ B' := by
    intro v hv
    simp only [B', Set.mem_iInter]
    intro L hLS₂
    obtain ⟨⟨L', hL'J⟩, _, rfl⟩ := Finset.mem_image.mp hLS₂
    exact hL'J.2 hv
  have hAne : A.Nonempty := hUne.mono hUA
  have hB'ne : B'.Nonempty := hVne.mono hVB'
  have hAB'univ : A ∪ B' = Set.univ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases huniv trivial with hxU | hxV
    · exact Or.inl (hUA hxU)
    · exact Or.inr (hVB' hxV)
  have hdisjAB' : Disjoint A B' := by
    rw [Set.disjoint_left]
    intro x hxA hxB'
    have hxF : x ∈ ⋃ i ∈ F, (fam i)ᶜ := hF trivial
    simp only [Set.mem_iUnion, Set.mem_compl_iff] at hxF
    obtain ⟨i, hiF, hxi⟩ := hxF
    rcases i with i₁ | i₂
    · apply hxi
      have hi₁F₁ : i₁ ∈ F₁ := Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hiF)
      have hi₁S₁ : i₁.val ∈ S₁ := Finset.mem_image_of_mem _ hi₁F₁
      exact Set.mem_iInter₂.mp hxA i₁.val hi₁S₁
    · apply hxi
      have hi₂F₂ : i₂ ∈ F₂ := Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hiF)
      have hi₂S₂ : i₂.val ∈ S₂ := Finset.mem_image_of_mem _ hi₂F₂
      exact Set.mem_iInter₂.mp hxB' i₂.val hi₂S₂
  exact ⟨A, hAB, B', hB'B, hAne, hB'ne, hAB'univ, hdisjAB'⟩

section StructureSpaceClosedBasis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical closed basis of `StructureSpace D`, consisting of all finite unions of subbasis
closed sets $\mathcal{C}(N)$. -/
@[expose]
def StructureSpace.closedBasis (D : Set (Submodule R M)) : Set (Set (StructureSpace D)) :=
  {K : Set (StructureSpace D) | ∃ s : Finset (Submodule R M),
    K = ⋃ N ∈ s, StructureSpace.subbasisClosed D N}

/-- Every member of `StructureSpace.closedBasis D` is closed in `StructureSpace D`. -/
theorem StructureSpace.isClosed_of_mem_closedBasis {D : Set (Submodule R M)}
    {K : Set (StructureSpace D)} (hK : K ∈ StructureSpace.closedBasis D) :
    IsClosed K := by
  obtain ⟨s, rfl⟩ := hK
  exact s.finite_toSet.isClosed_biUnion fun N _ ↦ StructureSpace.isClosed_subbasisClosed N

/-- **Lemma 2.20 (second part)**: for any structure space `StructureSpace D`, the closed basis
`StructureSpace.closedBasis D` is closed under binary intersections. -/
theorem StructureSpace.inter_mem_closedBasis {D : Set (Submodule R M)}
    {K₁ K₂ : Set (StructureSpace D)}
    (hK₁ : K₁ ∈ StructureSpace.closedBasis D) (hK₂ : K₂ ∈ StructureSpace.closedBasis D) :
    K₁ ∩ K₂ ∈ StructureSpace.closedBasis D := by
  classical
  obtain ⟨s₁, rfl⟩ := hK₁
  obtain ⟨s₂, rfl⟩ := hK₂
  refine ⟨(s₁ ×ˢ s₂).image (fun p ↦ p.1 ⊔ p.2), ?_⟩
  ext L
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_image, Finset.mem_product,
    exists_prop, StructureSpace.mem_subbasisClosed_iff]
  refine ⟨fun ⟨⟨N₁, hN₁, hL₁⟩, ⟨N₂, hN₂, hL₂⟩⟩ ↦ ?_,
    fun ⟨N, ⟨⟨N₁, N₂⟩, ⟨hN₁, hN₂⟩, hN⟩, hLN⟩ ↦ ?_⟩
  · exact ⟨N₁ ⊔ N₂, ⟨⟨N₁, N₂⟩, ⟨hN₁, hN₂⟩, rfl⟩, sup_le hL₁ hL₂⟩
  · rw [← hN, sup_le_iff] at hLN
    exact ⟨⟨N₁, hN₁, hLN.1⟩, ⟨N₂, hN₂, hLN.2⟩⟩

/-- Every closed subset of `StructureSpace D` is an intersection of members of
`StructureSpace.closedBasis D`. -/
theorem StructureSpace.eq_sInter_closedBasis_of_isClosed {D : Set (Submodule R M)}
    {E : Set (StructureSpace D)} (hE : IsClosed E) :
    E = ⋂₀ {K ∈ StructureSpace.closedBasis D | E ⊆ K} := by
  classical
  have hsubbasis : (inferInstance : TopologicalSpace (StructureSpace D)) =
      TopologicalSpace.generateFrom
        {U : Set (StructureSpace D) |
          ∃ S ∈ Set.range (StructureSpace.subbasisClosed D), Sᶜ = U} := by
    rw [StructureSpace.topologicalSpace_eq_generateFrom]
    congr 1
    ext U
    simp
  have hEeq := hE.eq_sInter_sUnion_of_closedSubbasis hsubbasis
  refine le_antisymm (Set.subset_sInter fun K hK ↦ hK.2) fun x hx ↦ ?_
  rw [hEeq, Set.mem_sInter]
  intro U hU
  obtain ⟨F, hFsub, hFfin, hFU, hEU⟩ := hU
  have hUmem : U ∈ StructureSpace.closedBasis D := by
    have hchoose : ∀ S ∈ F, ∃ N : Submodule R M, StructureSpace.subbasisClosed D N = S := by
      intro S hSF
      exact hFsub hSF
    choose f hf using hchoose
    let Ffin : Finset (Set (StructureSpace D)) := hFfin.toFinset
    refine ⟨Ffin.attach.image (fun S ↦ f S.1 (hFfin.mem_toFinset.mp S.2)), ?_⟩
    rw [← hFU]
    ext y
    simp only [Set.mem_sUnion, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, exists_prop, Ffin, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨S, hSF, hyS⟩ ↦ ⟨f S hSF, ⟨S, hSF, rfl⟩, ?_⟩,
      fun ⟨N, ⟨S, hSF, hN⟩, hyN⟩ ↦ ⟨S, hSF, ?_⟩⟩
    · rwa [hf S hSF]
    · rwa [← hf S hSF, hN]
  exact Set.mem_sInter.mp hx U ⟨hUmem, hEU⟩

/-- **Theorem 2.21**: if `StructureSpace D` is nonempty and quasi-compact, then `StructureSpace D`
is disconnected if and only if its closed basis `StructureSpace.closedBasis D` strongly
disconnects it. -/
theorem not_connectedSpace_iff_stronglyDisconnects_closedBasis
    (D : Set (Submodule R M)) [Nonempty (StructureSpace D)]
    [CompactSpace (StructureSpace D)] :
    ¬ ConnectedSpace (StructureSpace D) ↔
      StronglyDisconnects (StructureSpace.closedBasis D) :=
  ⟨fun hdisc ↦ stronglyDisconnects_of_compactSpace_of_not_connectedSpace hdisc
      (fun _ hK ↦ StructureSpace.isClosed_of_mem_closedBasis hK)
      (fun _ hE ↦ StructureSpace.eq_sInter_closedBasis_of_isClosed hE)
      (fun _ hK₁ _ hK₂ ↦ StructureSpace.inter_mem_closedBasis hK₁ hK₂),
   not_connectedSpace_of_stronglyDisconnects
      (fun _ hK ↦ StructureSpace.isClosed_of_mem_closedBasis hK)⟩

/-- **Theorem 2.22**: if the zero submodule `⊥` belongs to $D$, then `StructureSpace D` is
connected. -/
theorem connectedSpace_of_bot_mem {D : Set (Submodule R M)}
    (hbot : (⊥ : Submodule R M) ∈ D) :
    ConnectedSpace (StructureSpace D) := by
  let x₀ : StructureSpace D := ⟨⊥, hbot⟩
  have huniv : (Set.univ : Set (StructureSpace D)) = closure ({x₀} : Set (StructureSpace D)) := by
    rw [StructureSpace.closure_singleton_eq_subbasisClosed, StructureSpace.subbasisClosed_bot]
  have hirr : IsIrreducible (Set.univ : Set (StructureSpace D)) := by
    rw [huniv]
    exact isIrreducible_singleton.closure
  exact { toPreconnectedSpace := ⟨hirr.2.isPreconnected⟩, toNonempty := ⟨x₀⟩ }

end StructureSpaceClosedBasis

/-- **Corollary 2.23(1)**: for any nontrivial module $M$, the structure space of all proper
submodules of $M$ is connected. -/
theorem connectedSpace_properClass (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Nontrivial M] :
    ConnectedSpace (StructureSpace (properClass R M)) :=
  connectedSpace_of_bot_mem bot_ne_top

/-- **Corollary 2.23(2)**: for any nontrivial module $M$, the structure space of finitely
generated proper submodules of $M$ is connected. -/
theorem connectedSpace_fgProperClass (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Nontrivial M] :
    ConnectedSpace (StructureSpace (fgProperClass R M)) :=
  connectedSpace_of_bot_mem ⟨bot_ne_top, ⟨∅, by simp⟩⟩

/-- **Corollary 2.23(3)**: for any nontrivial module $M$, the structure space of cyclic proper
submodules of $M$ is connected. -/
theorem connectedSpace_cyclicProperClass (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Nontrivial M] :
    ConnectedSpace (StructureSpace (cyclicProperClass R M)) :=
  connectedSpace_of_bot_mem ⟨bot_ne_top, 0, (Submodule.span_singleton_eq_bot.mpr rfl).symm⟩

end Connectedness

/-! ### Subsection 2.4: Contraction property, continuity, and quotient homeomorphisms -/

section Continuity

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- A module homomorphism $\phi : M \to M'$ has the **contraction property** from $D'$ to $D$
when $\phi^{-1}(L') \in D$ for every $L' \in D'$. -/
@[expose]
def HasContractionProperty (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') : Prop :=
  ∀ L' ∈ D', L'.comap φ ∈ D

/-- The contraction map $\phi_! : \mathcal{D}(M') \to \mathcal{D}(M)$, $L' \mapsto \phi^{-1}(L')$,
associated to a module homomorphism $\phi : M \to M'$ with the contraction property. -/
@[expose]
def pullbackMap (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ) :
    StructureSpace D' → StructureSpace D :=
  fun L' ↦ ⟨L'.val.comap φ, hφ L'.val L'.property⟩

@[simp] theorem val_pullbackMap (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ) (L' : StructureSpace D') :
    (pullbackMap D D' φ hφ L').val = L'.val.comap φ := rfl

/-- Preimage of a subbasis closed set $\mathcal{C}(N)$ under $\phi_!$ equals
$\mathcal{C}(\langle \phi(N) \rangle)$. -/
theorem pullbackMap_preimage_subbasisClosed
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ) (N : Submodule R M) :
    (pullbackMap D D' φ hφ) ⁻¹' (StructureSpace.subbasisClosed D N) =
      StructureSpace.subbasisClosed D' (N.map φ) := by
  ext L'
  simp only [Set.mem_preimage, StructureSpace.mem_subbasisClosed_iff, val_pullbackMap,
    Submodule.map_le_iff_le_comap]

/-- **Proposition 2.24(1)**: for any module homomorphism $\phi : M \to M'$ with the contraction
property, the induced map $\phi_! : \mathcal{D}(M') \to \mathcal{D}(M)$ is continuous. -/
theorem continuous_pullbackMap
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ) :
    Continuous (pullbackMap D D' φ hφ) := by
  have htop : (Submodule.StructureSpace.instTopologicalSpace D) =
      TopologicalSpace.generateFrom
        (Set.range fun N : Submodule R M ↦ (StructureSpace.subbasisClosed D N)ᶜ) :=
    StructureSpace.topologicalSpace_eq_generateFrom D
  rw [htop, continuous_generateFrom_iff]
  rintro _ ⟨N, rfl⟩
  rw [Set.preimage_compl, pullbackMap_preimage_subbasisClosed]
  exact StructureSpace.isOpen_compl_subbasisClosed (N.map φ)

/-- When $\phi : M \to M'$ is surjective, $\phi_! : \mathcal{D}(M') \to \mathcal{D}(M)$ is
injective. -/
theorem pullbackMap_injective_of_surjective
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ)
    (hsurj : Function.Surjective φ) :
    Function.Injective (pullbackMap D D' φ hφ) := by
  intro L₁' L₂' heq
  apply StructureSpace.ext
  have hval : L₁'.val.comap φ = L₂'.val.comap φ := congrArg StructureSpace.val heq
  rw [← Submodule.map_comap_eq_of_surjective hsurj L₁'.val,
    ← Submodule.map_comap_eq_of_surjective hsurj L₂'.val, hval]

/-- When $\phi : M \to M'$ is surjective, the image under $\phi_!$ of any subbasis closed set
$\mathcal{C}(N')$ is $\mathrm{range}(\phi_!) \cap \mathcal{C}(\phi^{-1}(N'))$. -/
theorem pullbackMap_image_subbasisClosed_of_surjective
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ)
    (hsurj : Function.Surjective φ) (N' : Submodule R M') :
    (pullbackMap D D' φ hφ) '' (StructureSpace.subbasisClosed D' N') =
      Set.range (pullbackMap D D' φ hφ) ∩
        StructureSpace.subbasisClosed D (N'.comap φ) := by
  ext L
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range,
    StructureSpace.mem_subbasisClosed_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨L', hN'L', rfl⟩
    exact ⟨⟨L', rfl⟩, Submodule.comap_mono hN'L'⟩
  · rintro ⟨⟨L', rfl⟩, hNL⟩
    refine ⟨L', ?_, rfl⟩
    change N'.comap φ ≤ L'.val.comap φ at hNL
    have hmap := Submodule.map_mono (f := φ) hNL
    rwa [Submodule.map_comap_eq_of_surjective hsurj N',
      Submodule.map_comap_eq_of_surjective hsurj L'.val] at hmap

/-- **Proposition 2.24(2) (embedding form)**: for any surjective module homomorphism
$\phi : M \to M'$ with the contraction property, $\phi_! : \mathcal{D}(M') \to \mathcal{D}(M)$
is a topological embedding. -/
theorem isEmbedding_pullbackMap_of_surjective
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ)
    (hsurj : Function.Surjective φ) :
    IsEmbedding (pullbackMap D D' φ hφ) where
  injective := pullbackMap_injective_of_surjective D D' φ hφ hsurj
  eq_induced := by
    refine le_antisymm
      (continuous_iff_le_induced.mp (continuous_pullbackMap D D' φ hφ)) ?_
    have htop : (Submodule.StructureSpace.instTopologicalSpace D') =
        TopologicalSpace.generateFrom
          (Set.range fun N' : Submodule R M' ↦ (StructureSpace.subbasisClosed D' N')ᶜ) :=
      StructureSpace.topologicalSpace_eq_generateFrom D'
    rw [htop, le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨N', rfl⟩
    refine ⟨(StructureSpace.subbasisClosed D (N'.comap φ))ᶜ,
      StructureSpace.isOpen_compl_subbasisClosed (N'.comap φ), ?_⟩
    ext L'
    simp only [Set.mem_preimage, Set.mem_compl_iff, StructureSpace.mem_subbasisClosed_iff,
      val_pullbackMap, not_iff_not]
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.comap_mono h⟩
    have hmap := Submodule.map_mono (f := φ) h
    rwa [Submodule.map_comap_eq_of_surjective hsurj N',
      Submodule.map_comap_eq_of_surjective hsurj L'.val] at hmap

/-- When $\phi : M \to M'$ pushes forward all members of $D$ containing $\ker \phi$ into $D'$,
the image of $\phi_!$ is the closed set $\mathcal{C}(\ker \phi)$. -/
theorem range_pullbackMap_eq_subbasisClosed_ker
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ)
    (hmap : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D') :
    Set.range (pullbackMap D D' φ hφ) =
      StructureSpace.subbasisClosed D (LinearMap.ker φ) := by
  ext L
  simp only [Set.mem_range, StructureSpace.mem_subbasisClosed_iff]
  refine ⟨?_, fun hker ↦ ?_⟩
  · rintro ⟨L', rfl⟩
    exact Submodule.comap_mono bot_le
  · refine ⟨⟨L.val.map φ, hmap L.val L.property hker⟩, ?_⟩
    apply StructureSpace.ext
    change (L.val.map φ).comap φ = L.val
    rw [Submodule.comap_map_eq]
    exact sup_of_le_left hker

/-- **Proposition 2.24(2) (repaired quotient homeomorphism)**: if $\phi : M \to M'$ is
surjective, has the contraction property from $D'$ to $D$, and sends every member of $D$
containing $\ker \phi$ into $D'$, then $\phi_!$ induces a homeomorphism
$\mathcal{D}(M') \simeq_t \mathcal{C}(\ker \phi)$. -/
noncomputable def homeomorphSubbasisClosedKerOfSurjective
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ)
    (hsurj : Function.Surjective φ)
    (hmap : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D') :
    StructureSpace D' ≃ₜ StructureSpace.subbasisClosed D (LinearMap.ker φ) :=
  (IsEmbedding.toHomeomorph (isEmbedding_pullbackMap_of_surjective D D' φ hφ hsurj)).trans
    (Homeomorph.setCongr (range_pullbackMap_eq_subbasisClosed_ker D D' φ hφ hmap))

@[simp] theorem homeomorphSubbasisClosedKerOfSurjective_apply
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ)
    (hsurj : Function.Surjective φ)
    (hmap : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D') (L' : StructureSpace D') :
    ((homeomorphSubbasisClosedKerOfSurjective D D' φ hφ hsurj hmap L' :
        StructureSpace.subbasisClosed D (LinearMap.ker φ)) : StructureSpace D) =
      pullbackMap D D' φ hφ L' := by
  rfl

/-- **Proposition 2.24(3) (repaired closure formula)**: when the zero submodule belongs to $D'$,
the closure of the image $\phi_!(\mathcal{D}(M'))$ in $\mathcal{D}(M)$ equals
$\mathcal{C}(\ker \phi)$. -/
theorem closure_range_pullbackMap_of_bot_mem
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ)
    (hbot : (⊥ : Submodule R M') ∈ D') :
    closure (Set.range (pullbackMap D D' φ hφ)) =
      StructureSpace.subbasisClosed D (LinearMap.ker φ) := by
  refine le_antisymm ?_ ?_
  · rw [(StructureSpace.isClosed_subbasisClosed (LinearMap.ker φ)).closure_subset_iff]
    rintro _ ⟨L', rfl⟩
    exact Submodule.comap_mono bot_le
  · let L₀ : StructureSpace D := pullbackMap D D' φ hφ ⟨⊥, hbot⟩
    have hL₀ : L₀ ∈ Set.range (pullbackMap D D' φ hφ) := ⟨⟨⊥, hbot⟩, rfl⟩
    have hcl : closure ({L₀} : Set (StructureSpace D)) =
        StructureSpace.subbasisClosed D (LinearMap.ker φ) :=
      StructureSpace.closure_singleton_eq_subbasisClosed L₀
    rw [← hcl]
    exact closure_mono (Set.singleton_subset_iff.mpr hL₀)

/-- **Proposition 2.24(3) (repaired density criterion)**: when the zero submodule belongs to $D'$,
the image $\phi_!(\mathcal{D}(M'))$ is dense in $\mathcal{D}(M)$ if and only if
$\ker \phi \subseteq \bigcap_{L \in \mathcal{D}(M)} L$. -/
theorem denseRange_pullbackMap_iff
    (D : Set (Submodule R M)) (D' : Set (Submodule R M'))
    (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ)
    (hbot : (⊥ : Submodule R M') ∈ D') :
    DenseRange (pullbackMap D D' φ hφ) ↔
      LinearMap.ker φ ≤ sInf D := by
  rw [denseRange_iff_closure_range, closure_range_pullbackMap_of_bot_mem D D' φ hφ hbot]
  refine ⟨fun huniv ↦ le_sInf fun L hLD ↦ ?_, fun hle ↦ ?_⟩
  · have hmem : (⟨L, hLD⟩ : StructureSpace D) ∈
        StructureSpace.subbasisClosed D (LinearMap.ker φ) := by
      rw [huniv]
      trivial
    exact hmem
  · ext L
    simp only [StructureSpace.mem_subbasisClosed_iff, Set.mem_univ, iff_true]
    exact hle.trans (sInf_le L.property)

/-- **Corollary 2.25 (general quotient correspondence)**: for any submodule $N \le M$ and classes
$D \subseteq \mathcal{S}(M)$, $D' \subseteq \mathcal{S}(M / N)$ compatible under $N.\mathrm{mkQ}$,
the structure space $\mathcal{D}(M / N)$ is homeomorphic to the closed subspace $\mathcal{C}(N)$
of $\mathcal{D}(M)$. -/
noncomputable def homeomorphSubbasisClosedMkQ
    (D : Set (Submodule R M)) (N : Submodule R M)
    (D' : Set (Submodule R (M ⧸ N)))
    (hφ : HasContractionProperty D D' N.mkQ)
    (hmap : ∀ L ∈ D, N ≤ L → L.map N.mkQ ∈ D') :
    StructureSpace D' ≃ₜ StructureSpace.subbasisClosed D N :=
  have hker : LinearMap.ker N.mkQ = N := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  (homeomorphSubbasisClosedKerOfSurjective D D' N.mkQ hφ (Submodule.mkQ_surjective N)
      fun L hLD hk ↦ hmap L hLD (hker ▸ hk)).trans
    (Homeomorph.setCongr (by rw [hker]))

@[simp] theorem homeomorphSubbasisClosedMkQ_apply
    (D : Set (Submodule R M)) (N : Submodule R M)
    (D' : Set (Submodule R (M ⧸ N)))
    (hφ : HasContractionProperty D D' N.mkQ)
    (hmap : ∀ L ∈ D, N ≤ L → L.map N.mkQ ∈ D') (L' : StructureSpace D') :
    ((homeomorphSubbasisClosedMkQ D N D' hφ hmap L' :
        StructureSpace.subbasisClosed D N) : StructureSpace D) =
      pullbackMap D D' N.mkQ hφ L' := by
  rfl

/-- **Corollary 2.25 (proper submodules)**: for any submodule $N \le M$, the structure space of
proper submodules of $M / N$ is homeomorphic to $\mathcal{C}(N)$ in the structure space of
proper submodules of $M$. -/
noncomputable def homeomorphSubbasisClosedProperClassMkQ (N : Submodule R M) :
    StructureSpace (properClass R (M ⧸ N)) ≃ₜ
      StructureSpace.subbasisClosed (properClass R M) N :=
  homeomorphSubbasisClosedMkQ (properClass R M) N (properClass R (M ⧸ N))
    (fun _ hL' ↦ mem_properClass_comap_mkQ_iff.mpr hL')
    (fun _ hL hNL ↦ (mem_properClass_map_mkQ_iff hNL).mpr hL)

@[simp] theorem homeomorphSubbasisClosedProperClassMkQ_apply (N : Submodule R M)
    (L' : StructureSpace (properClass R (M ⧸ N))) :
    ((homeomorphSubbasisClosedProperClassMkQ N L' :
        StructureSpace.subbasisClosed (properClass R M) N) :
        StructureSpace (properClass R M)).val = L'.val.comap N.mkQ := by
  rfl

/-- **Corollary 2.25 (prime submodules)**: for any submodule $N \le M$, the structure space of
prime submodules of $M / N$ is homeomorphic to $\mathcal{C}(N)$ in the structure space of
prime submodules of $M$. -/
noncomputable def homeomorphSubbasisClosedPrimeClassMkQ (N : Submodule R M) :
    StructureSpace (primeClass R (M ⧸ N)) ≃ₜ
      StructureSpace.subbasisClosed (primeClass R M) N :=
  homeomorphSubbasisClosedMkQ (primeClass R M) N (primeClass R (M ⧸ N))
    (fun _ hL' ↦ mem_primeClass_comap_mkQ_iff.mpr hL')
    (fun _ hL hNL ↦ (mem_primeClass_map_mkQ_iff hNL).mpr hL)

@[simp] theorem homeomorphSubbasisClosedPrimeClassMkQ_apply (N : Submodule R M)
    (L' : StructureSpace (primeClass R (M ⧸ N))) :
    ((homeomorphSubbasisClosedPrimeClassMkQ N L' :
        StructureSpace.subbasisClosed (primeClass R M) N) :
        StructureSpace (primeClass R M)).val = L'.val.comap N.mkQ := by
  rfl

end Continuity

end Papers.arxiv_2304_07692
