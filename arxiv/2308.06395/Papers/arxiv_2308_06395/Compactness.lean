module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "On ideals in quantales, II", arXiv:2308.06395v1 (2023-08-11; Appl. Gen. Topol.
26(1), 2025, pp. 483-499), https://arxiv.org/abs/2308.06395. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2308_06395.Topology

/-!
# Quasi-Compactness of Quantale Spaces

This module formalizes the quasi-compactness theory for quantale spaces `QuantaleSpace 𝒮`
equipped with the quantale topology: Alexander subbasis compactness when `𝒮` contains all maximal
ideals, specialization-chain upper bounds in compact spaces, the maximal-element characterization
of quasi-compactness, necessity of finitely generated maximal ideals for the space of finitely
generated proper ideals, the Noetherian ascending-chain-condition characterization via compactness
of all quantale spaces, compactness of the space of regular ideals of a local quantale, and
concrete positive and sharpness witnesses on `Ideal ℤ`, `ChainThreeNil`,
`OfFrame ChainThreeNil`, and `OfFrame (Set ℕ)`.

All paper-specific declarations live in `namespace Papers.arxiv_2308_06395`.

## Main declarations

- `compactSpace_of_maximal_subset`: Alexander subbasis compactness of `QuantaleSpace 𝒮` whenever
  every maximal ideal belongs to `𝒮`.
- `compactSpace_proper`, `compactSpace_maximal`, `compactSpace_mulPrime`,
  `compactSpace_mulRadical`, `compactSpace_mulPrimary`, `compactSpace_stronglyIrred_proper`,
  `compactSpace_stronglyIrred`, `compactSpace_irred_proper`, `compactSpace_irred`:
  quasi-compactness of the seven distinguished ideal spaces.
- `QuantaleSpace.specializes_iff_le`, `exists_upperBound_specializes_of_isChain`: equivalence of
  specialization with ideal inclusion and upper bounds of nonempty specialization chains in compact
  spaces.
- `maximalIdealElements`, `maximalInClass`, `maximalIdealElementsHomeomorph`,
  `compactSpace_iff_forall_le_maximal_and_isCompact`,
  `compactSpace_iff_forall_le_maximalInClass_and_compactSpace`: characterization of quasi-compact
  quantale spaces in terms of maximal elements.
- `isFinitelyGenerated_of_isMaximal_of_compactSpace`, `maximal_subset_fg_of_compactSpace`:
  compactness of the space of finitely generated proper ideals implies every maximal ideal is
  finitely generated.
- `wellFoundedGT_ideal_iff_forall_compactSpace`,
  `wellFoundedGT_ideal_iff_forall_proper_compactSpace`: Noetherian characterization via
  quasi-compactness of all quantale spaces.
- `compactSpace_regularIdeals_of_isLocalQuantale`: quasi-compactness of the space of regular
  ideals of a local quantale.
- Concrete nontrivial positive and sharpness witnesses on `Ideal ℤ`, `ChainThreeNil`,
  `OfFrame ChainThreeNil`, and `OfFrame (Set ℕ)`.

## Source correspondence

Formalizes Section 4 of Amartya Goswami, "On ideals in quantales, II",
`arXiv:2308.06395v1`:

- `\label{csb}`: `compactSpace_of_maximal_subset`
- `\label{ciqc}`: `compactSpace_proper`, `compactSpace_maximal`, `compactSpace_mulPrime`,
  `compactSpace_mulRadical`, `compactSpace_mulPrimary`, `compactSpace_stronglyIrred_proper`,
  `compactSpace_stronglyIrred`, `compactSpace_irred_proper`, `compactSpace_irred`
- `\label{upper-bound}`: `exists_upperBound_specializes_of_isChain`,
  `QuantaleSpace.specializes_iff_le`
- `\label{cqc}`: `maximalIdealElements`, `maximalInClass`, `maximalIdealElementsHomeomorph`,
  `compactSpace_iff_forall_le_maximal_and_isCompact`,
  `compactSpace_iff_forall_le_maximalInClass_and_compactSpace`
- Unlabelled Proposition (`main.tex:294-300`):
  `isFinitelyGenerated_of_isMaximal_of_compactSpace`, `maximal_subset_fg_of_compactSpace`
- Unlabelled Theorem (`main.tex:304-317`): `wellFoundedGT_ideal_iff_forall_compactSpace`,
  `wellFoundedGT_ideal_iff_forall_proper_compactSpace`
- Unlabelled Proposition (`main.tex:322-333`): `compactSpace_regularIdeals_of_isLocalQuantale`
-/

@[expose] public section

open Set TopologicalSpace Topology
open scoped Topology PaperLib.Order.Ideal PaperLib.Ideal PaperLib.MultiplicativeLattice.OfFrame
open scoped PaperLib.MultiplicativeLattice.MulLatticeHom

namespace Papers.arxiv_2308_06395

open PaperLib.Quantale
open MultiplicativeLattice (OfFrame)

namespace QuantaleSpace

section Specialization
variable {Q : Type*} [SemilatticeSup Q] [OrderBot Q] {𝒮 : Set (Order.Ideal Q)}

/-- Specialization `I ⤳ J` in the quantale topology on `QuantaleSpace 𝒮` is equivalent to
ideal inclusion `I.val ≤ J.val`. -/
theorem specializes_iff_le {I J : QuantaleSpace 𝒮} : I ⤳ J ↔ I.val ≤ J.val := by
  rw [specializes_iff_mem_closure, closure_singleton, mem_upArrow_singleton]

end Specialization

end QuantaleSpace

/-! ### Alexander subbasis compactness and the seven distinguished spaces -/

section SubbasisHelper
variable {Q : Type*} [SemilatticeSup Q] [OrderBot Q]

private lemma exists_singleton_upArrow_compl_eq {𝒮 : Set (Order.Ideal Q)}
    {P : Set (Set (QuantaleSpace 𝒮))} (hP : P ⊆ compl '' subbasicCloseds 𝒮)
    (huniv : Set.univ ∉ P) {U : Set (QuantaleSpace 𝒮)} (hUP : U ∈ P) :
    ∃ I : Order.Ideal Q, (upArrow 𝒮 {I})ᶜ = U := by
  obtain ⟨B, ⟨X, rfl⟩, rfl⟩ := hP hUP
  by_cases hX : X.Nonempty
  · exact ⟨sInf X, by rw [upArrow_eq_upArrow_singleton_sInf hX]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hX, upArrow_empty, Set.compl_empty] at hUP
    exact absurd hUP huniv

end SubbasisHelper

section MaximalCompactness
variable {Q : Type*} [SemilatticeSup Q] [OrderBot Q] [OrderTop Q]

/-- If `𝒮 : Set (Order.Ideal Q)` contains every maximal ideal of `Q`, then `QuantaleSpace 𝒮` is
quasi-compact. -/
theorem compactSpace_of_maximal_subset {𝒮 : Set (Order.Ideal Q)}
    (hMax : ∀ M : Order.Ideal Q, M.IsMaximal → M ∈ 𝒮) : CompactSpace (QuantaleSpace 𝒮) := by
  refine compactSpace_generateFrom (quantaleTopology_def 𝒮) fun P hP hPuniv ↦ ?_
  by_cases huniv : Set.univ ∈ P
  · exact ⟨{Set.univ}, Set.singleton_subset_iff.mpr huniv, Set.finite_singleton _,
      Set.sUnion_singleton _⟩
  · have hne_top : ∀ J : QuantaleSpace 𝒮, J.val ≠ ⊤ := by
      intro J hJtop
      have hJmem : J ∈ ⋃₀ P := hPuniv ▸ Set.mem_univ J
      obtain ⟨U, hUP, hJU⟩ := Set.mem_sUnion.mp hJmem
      obtain ⟨I, rfl⟩ := exists_singleton_upArrow_compl_eq hP huniv hUP
      exact hJU (mem_upArrow_singleton.mpr (hJtop ▸ le_top))
    let 𝒦 : Set (Order.Ideal Q) := {I : Order.Ideal Q | (upArrow 𝒮 {I})ᶜ ∈ P}
    have hsup : sSup 𝒦 = ⊤ := by
      by_contra hne
      obtain ⟨M, hKM, hMmax⟩ := (Order.Ideal.isProper_of_ne_top hne).exists_le_maximal
      let J₀ : QuantaleSpace 𝒮 := QuantaleSpace.mk M (hMax M hMmax)
      obtain ⟨U, hUP, hJU⟩ := Set.mem_sUnion.mp (hPuniv ▸ Set.mem_univ J₀)
      obtain ⟨I, rfl⟩ := exists_singleton_upArrow_compl_eq hP huniv hUP
      have hIK : I ∈ 𝒦 := hUP
      exact hJU (mem_upArrow_singleton.mpr ((le_sSup hIK).trans hKM))
    have htop_mem : (⊤ : Q) ∈ sSup 𝒦 := by rw [hsup]; exact Set.mem_univ _
    obtain ⟨s, hs, hstop⟩ := PaperLib.Order.Ideal.mem_sSup_iff.mp htop_mem
    classical
    let Iof : s → Order.Ideal Q := fun a ↦ (hs a.1 a.2).choose
    have hIof_mem : ∀ a : s, Iof a ∈ 𝒦 ∧ a.1 ∈ Iof a :=
      fun a ↦ (hs a.1 a.2).choose_spec
    let Qsub : Set (Set (QuantaleSpace 𝒮)) := Set.range fun a : s ↦ (upArrow 𝒮 {Iof a})ᶜ
    refine ⟨Qsub, ?_, Set.finite_range _, Set.eq_univ_iff_forall.mpr fun J ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (hIof_mem a).1
    · by_contra hJnot
      have hsJ : ∀ x ∈ s, x ∈ J.val := by
        intro x hx
        have hJnot_a : J ∉ (upArrow 𝒮 {Iof ⟨x, hx⟩})ᶜ :=
          fun hmem ↦ hJnot (Set.mem_sUnion.mpr ⟨_, ⟨⟨x, hx⟩, rfl⟩, hmem⟩)
        rw [Set.mem_compl_iff, not_not, mem_upArrow_singleton] at hJnot_a
        exact hJnot_a (hIof_mem ⟨x, hx⟩).2
      have hsupJ : s.sup id ∈ J.val := (Order.Ideal.finsetSup_mem_iff J.val).mpr hsJ
      have htopJ : (⊤ : Q) ∈ J.val := J.val.lower hstop hsupJ
      exact hne_top J (Order.Ideal.top_mem_iff_eq_top.mp htopJ)

private lemma isIrred_of_isMaximal {M : Order.Ideal Q} (hM : M.IsMaximal) : IsIrred M := by
  rw [isIrred_iff]
  intro J₁ J₂ hEq
  have hle₁ : M ≤ J₁ := hEq ▸ inf_le_left
  have hle₂ : M ≤ J₂ := hEq ▸ inf_le_right
  rcases eq_or_lt_of_le hle₁ with h | hlt
  · exact Or.inl h.symm
  · have htop : J₁ = ⊤ := hM.isCoatom.2 J₁ hlt
    rw [htop, top_inf_eq] at hEq
    exact Or.inr hEq

/-- The quantale space of proper order ideals of `Q` is quasi-compact. -/
theorem compactSpace_proper :
    CompactSpace (QuantaleSpace {I : Order.Ideal Q | I.IsProper}) :=
  compactSpace_of_maximal_subset fun _ hM ↦ hM.toIsProper

/-- The quantale space of maximal order ideals of `Q` is quasi-compact. -/
theorem compactSpace_maximal :
    CompactSpace (QuantaleSpace {M : Order.Ideal Q | M.IsMaximal}) :=
  compactSpace_of_maximal_subset fun _ hM ↦ hM

/-- The quantale space of proper irreducible order ideals of `Q` is quasi-compact. -/
theorem compactSpace_irred_proper :
    CompactSpace (QuantaleSpace {I : Order.Ideal Q | I.IsProper ∧ IsIrred I}) :=
  compactSpace_of_maximal_subset fun _ hM ↦ ⟨hM.toIsProper, isIrred_of_isMaximal hM⟩

/-- The quantale space of irreducible order ideals of `Q` is quasi-compact. -/
theorem compactSpace_irred :
    CompactSpace (QuantaleSpace {I : Order.Ideal Q | IsIrred I}) :=
  compactSpace_of_maximal_subset fun _ hM ↦ isIrred_of_isMaximal hM

end MaximalCompactness

section IntegralMaximalCompactness
variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [MultiplicativeLattice.IsIntegral Q]

/-- The quantale space of multiplicatively prime ideals of an integral quantale is
quasi-compact. -/
theorem compactSpace_mulPrime :
    CompactSpace (QuantaleSpace {P : Order.Ideal Q | IsMulPrime P}) :=
  compactSpace_of_maximal_subset fun _ hM ↦ PaperLib.Order.Ideal.IsMaximal.isMulPrime hM

/-- The quantale space of multiplicatively radical ideals of an integral quantale is
quasi-compact. -/
theorem compactSpace_mulRadical :
    CompactSpace (QuantaleSpace {I : Order.Ideal Q | IsMulRadical I}) :=
  compactSpace_of_maximal_subset fun _ hM ↦ PaperLib.Order.Ideal.IsMaximal.isMulRadical hM

/-- The quantale space of multiplicatively primary ideals of an integral quantale is
quasi-compact. -/
theorem compactSpace_mulPrimary :
    CompactSpace (QuantaleSpace {I : Order.Ideal Q | IsMulPrimary I}) :=
  compactSpace_of_maximal_subset fun _ hM ↦ PaperLib.Order.Ideal.IsMaximal.isMulPrimary hM

/-- The quantale space of proper strongly irreducible ideals of an integral quantale is
quasi-compact. -/
theorem compactSpace_stronglyIrred_proper :
    CompactSpace (QuantaleSpace {I : Order.Ideal Q | I.IsProper ∧ IsStronglyIrred I}) :=
  compactSpace_of_maximal_subset fun _ hM ↦
    ⟨hM.toIsProper, PaperLib.Order.Ideal.IsMaximal.isStronglyIrred hM⟩

/-- The quantale space of strongly irreducible ideals of an integral quantale is
quasi-compact. -/
theorem compactSpace_stronglyIrred :
    CompactSpace (QuantaleSpace {I : Order.Ideal Q | IsStronglyIrred I}) :=
  compactSpace_of_maximal_subset fun _ hM ↦ PaperLib.Order.Ideal.IsMaximal.isStronglyIrred hM

end IntegralMaximalCompactness

/-! ### Specialization chains and characterization of quasi-compactness -/

section ChainUpperBound

/-- In any compact topological space (in particular, any quasi-compact $T_0$-space), every nonempty
specialization chain admits a specialization upper bound. -/
theorem exists_upperBound_specializes_of_isChain {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {K : Set X} (hKne : K.Nonempty)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ⤳ y ∨ y ⤳ x) : ∃ z : X, ∀ x ∈ K, x ⤳ z := by
  have : Nonempty K := hKne.to_subtype
  let t : K → Set X := fun k ↦ closure ({k.1} : Set X)
  have htd : Directed (· ⊇ ·) t := by
    intro k₁ k₂
    rcases hK k₁.1 k₁.2 k₂.1 k₂.2 with h₁₂ | h₂₁
    · exact ⟨k₂, specializes_iff_closure_subset.mp h₁₂, subset_rfl⟩
    · exact ⟨k₁, subset_rfl, specializes_iff_closure_subset.mp h₂₁⟩
  have htn : ∀ k : K, (t k).Nonempty := fun k ↦ ⟨k.1, subset_closure (Set.mem_singleton k.1)⟩
  have htcl : ∀ k : K, IsClosed (t k) := fun _ ↦ isClosed_closure
  have htc : ∀ k : K, IsCompact (t k) := fun k ↦ (htcl k).isCompact
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  refine ⟨z, fun x hx ↦ ?_⟩
  exact specializes_iff_mem_closure.mpr (Set.mem_iInter.mp hz ⟨x, hx⟩)

end ChainUpperBound

section MaximalElementCharacterization

section Preorder
variable {Q : Type*} [Preorder Q]

/-- The set of maximal elements of `QuantaleSpace 𝒮` with respect to ideal inclusion. -/
def maximalIdealElements (𝒮 : Set (Order.Ideal Q)) : Set (QuantaleSpace 𝒮) :=
  {I : QuantaleSpace 𝒮 | ∀ J : QuantaleSpace 𝒮, I.val ≤ J.val → I = J}

theorem maximalIdealElements_def (𝒮 : Set (Order.Ideal Q)) :
    maximalIdealElements 𝒮 =
      {I : QuantaleSpace 𝒮 | ∀ J : QuantaleSpace 𝒮, I.val ≤ J.val → I = J} :=
  rfl

@[simp, grind =]
theorem mem_maximalIdealElements_iff {𝒮 : Set (Order.Ideal Q)} {I : QuantaleSpace 𝒮} :
    I ∈ maximalIdealElements 𝒮 ↔ ∀ J : QuantaleSpace 𝒮, I.val ≤ J.val → I = J :=
  Iff.rfl

/-- The subset of `𝒮` consisting of ideals maximal within `𝒮` with respect to ideal inclusion. -/
def maximalInClass (𝒮 : Set (Order.Ideal Q)) : Set (Order.Ideal Q) :=
  {I ∈ 𝒮 | ∀ J ∈ 𝒮, I ≤ J → I = J}

theorem maximalInClass_def (𝒮 : Set (Order.Ideal Q)) :
    maximalInClass 𝒮 = {I ∈ 𝒮 | ∀ J ∈ 𝒮, I ≤ J → I = J} :=
  rfl

@[simp, grind =]
theorem mem_maximalInClass_iff {𝒮 : Set (Order.Ideal Q)} {I : Order.Ideal Q} :
    I ∈ maximalInClass 𝒮 ↔ I ∈ 𝒮 ∧ ∀ J ∈ 𝒮, I ≤ J → I = J :=
  Iff.rfl

/-- A point `I : QuantaleSpace 𝒮` belongs to `maximalIdealElements 𝒮` if and only if its
underlying ideal `I.val` belongs to `maximalInClass 𝒮`. -/
theorem val_mem_maximalInClass_iff {𝒮 : Set (Order.Ideal Q)} {I : QuantaleSpace 𝒮} :
    I.val ∈ maximalInClass 𝒮 ↔ I ∈ maximalIdealElements 𝒮 := by
  rw [mem_maximalInClass_iff, mem_maximalIdealElements_iff]
  refine ⟨fun ⟨_, hmax⟩ J hIJ ↦ QuantaleSpace.ext (hmax J.val J.mem hIJ),
    fun hmax ↦ ⟨I.mem, fun J hJ hIJ ↦ congrArg QuantaleSpace.val
      (hmax (QuantaleSpace.mk J hJ) (by simpa using hIJ))⟩⟩

end Preorder

section SemilatticeSupOrderBot
variable {Q : Type*} [SemilatticeSup Q] [OrderBot Q]

/-- Canonical homeomorphism between the subspace `maximalIdealElements 𝒮` of `QuantaleSpace 𝒮`
and the quantale space `QuantaleSpace (maximalInClass 𝒮)`. -/
noncomputable def maximalIdealElementsHomeomorph (𝒮 : Set (Order.Ideal Q)) :
    maximalIdealElements 𝒮 ≃ₜ QuantaleSpace (maximalInClass 𝒮) where
  toFun I := QuantaleSpace.mk I.1.val (val_mem_maximalInClass_iff.mpr I.2)
  invFun I := ⟨QuantaleSpace.mk I.val I.mem.1,
    val_mem_maximalInClass_iff.mp (by simpa using I.mem)⟩
  left_inv I := by ext; simp
  right_inv I := by ext; simp
  continuous_toFun := by
    rw [(QuantaleSpace.isInducing_toWithLower (maximalInClass 𝒮)).continuous_iff]
    exact (QuantaleSpace.isInducing_toWithLower 𝒮).continuous.comp continuous_subtype_val
  continuous_invFun := by
    rw [IsInducing.subtypeVal.continuous_iff,
      (QuantaleSpace.isInducing_toWithLower 𝒮).continuous_iff]
    exact (QuantaleSpace.isInducing_toWithLower (maximalInClass 𝒮)).continuous

@[simp, grind =]
theorem maximalIdealElementsHomeomorph_apply {𝒮 : Set (Order.Ideal Q)}
    (I : maximalIdealElements 𝒮) :
    maximalIdealElementsHomeomorph 𝒮 I =
      QuantaleSpace.mk I.1.val (val_mem_maximalInClass_iff.mpr I.2) :=
  rfl

@[simp, grind =]
theorem maximalIdealElementsHomeomorph_symm_apply {𝒮 : Set (Order.Ideal Q)}
    (I : QuantaleSpace (maximalInClass 𝒮)) :
    (maximalIdealElementsHomeomorph 𝒮).symm I =
      ⟨QuantaleSpace.mk I.val I.mem.1,
        val_mem_maximalInClass_iff.mp (by simpa using I.mem)⟩ :=
  rfl

/-- A quantale space `QuantaleSpace 𝒮` is quasi-compact if and only if every point in
`QuantaleSpace 𝒮` lies below a maximal element of `QuantaleSpace 𝒮` and the subspace
`maximalIdealElements 𝒮` is compact. -/
theorem compactSpace_iff_forall_le_maximal_and_isCompact (𝒮 : Set (Order.Ideal Q)) :
    CompactSpace (QuantaleSpace 𝒮) ↔
      (∀ I : QuantaleSpace 𝒮, ∃ J ∈ maximalIdealElements 𝒮, I.val ≤ J.val) ∧
        IsCompact (maximalIdealElements 𝒮) := by
  constructor
  · intro hcomp
    have hforall : ∀ I : QuantaleSpace 𝒮, ∃ J ∈ maximalIdealElements 𝒮, I.val ≤ J.val := by
      intro I
      let instPO : Preorder (QuantaleSpace 𝒮) := Preorder.lift QuantaleSpace.val
      have hIc : IsCompact (upArrow 𝒮 {I.val}) := (isClosed_upArrow 𝒮 {I.val}).isCompact
      have hIcs : CompactSpace ↥(upArrow 𝒮 {I.val}) := isCompact_iff_compactSpace.mp hIc
      have hz := @zorn_le_nonempty₀ (QuantaleSpace 𝒮) instPO (upArrow 𝒮 {I.val}) ?_ I
        (mem_upArrow_singleton.mpr le_rfl)
      · obtain ⟨J, hIJ, hJmem, hJmax⟩ := hz
        refine ⟨J, mem_maximalIdealElements_iff.mpr fun K hJK ↦ ?_, hIJ⟩
        have hKmem : K ∈ upArrow 𝒮 {I.val} :=
          mem_upArrow_singleton.mpr (le_trans (mem_upArrow_singleton.mp hJmem) hJK)
        exact QuantaleSpace.ext (le_antisymm hJK (@hJmax K hKmem hJK))
      · intro c hcs hc y hy
        let c' : Set ↥(upArrow 𝒮 {I.val}) := Subtype.val ⁻¹' c
        have hc'ne : c'.Nonempty := ⟨⟨y, hcs hy⟩, hy⟩
        have hc'chain :
            ∀ x₁ ∈ c', ∀ x₂ ∈ c', x₁ ⤳ x₂ ∨ x₂ ⤳ x₁ := by
          intro x₁ hx₁ x₂ hx₂
          by_cases heq : x₁.1 = x₂.1
          · exact Or.inl (specializes_of_eq (Subtype.ext heq))
          · rcases hc hx₁ hx₂ heq with hle | hle
            · exact Or.inl ((subtype_specializes_iff x₁ x₂).mpr
                (QuantaleSpace.specializes_iff_le.mpr hle))
            · exact Or.inr ((subtype_specializes_iff x₂ x₁).mpr
                (QuantaleSpace.specializes_iff_le.mpr hle))
        obtain ⟨ub, hub⟩ :=
          @exists_upperBound_specializes_of_isChain _ _ hIcs c' hc'ne hc'chain
        refine ⟨ub.1, ub.2, fun z hz ↦ ?_⟩
        exact QuantaleSpace.specializes_iff_le.mp
          ((subtype_specializes_iff ⟨z, hcs hz⟩ ub).mp (hub ⟨z, hcs hz⟩ hz))
    refine ⟨hforall, ?_⟩
    refine isCompact_univ.of_subset_of_specializes (Set.subset_univ _) fun I _ ↦ ?_
    obtain ⟨J, hJm, hIJ⟩ := hforall I
    exact ⟨J, hJm, QuantaleSpace.specializes_iff_le.mpr hIJ⟩
  · rintro ⟨hforall, hmcomp⟩
    refine ⟨isCompact_of_finite_subcover fun U hUo hUcov ↦ ?_⟩
    have hm_cov : maximalIdealElements 𝒮 ⊆ ⋃ i, U i :=
      fun J _ ↦ hUcov (Set.mem_univ J)
    obtain ⟨t, ht⟩ := hmcomp.elim_finite_subcover U hUo hm_cov
    refine ⟨t, fun I _ ↦ ?_⟩
    obtain ⟨J, hJm, hIJ⟩ := hforall I
    obtain ⟨i, hi, hJi⟩ := Set.mem_iUnion₂.mp (ht hJm)
    exact Set.mem_iUnion₂.mpr
      ⟨i, hi, (QuantaleSpace.specializes_iff_le.mpr hIJ).mem_open (hUo i) hJi⟩

/-- Class-membership formulation of `compactSpace_iff_forall_le_maximal_and_isCompact`. -/
theorem compactSpace_iff_forall_le_maximalInClass_and_compactSpace (𝒮 : Set (Order.Ideal Q)) :
    CompactSpace (QuantaleSpace 𝒮) ↔
      (∀ I ∈ 𝒮, ∃ J ∈ maximalInClass 𝒮, I ≤ J) ∧
        CompactSpace (QuantaleSpace (maximalInClass 𝒮)) := by
  rw [compactSpace_iff_forall_le_maximal_and_isCompact 𝒮]
  refine and_congr ?_ ?_
  · constructor
    · intro h I hI
      obtain ⟨J, hJm, hIJ⟩ := h (QuantaleSpace.mk I hI)
      exact ⟨J.val, val_mem_maximalInClass_iff.mpr hJm, by simpa using hIJ⟩
    · intro h I
      obtain ⟨J, hJm, hIJ⟩ := h I.val I.mem
      exact ⟨QuantaleSpace.mk J hJm.1, val_mem_maximalInClass_iff.mp (by simpa using hJm),
        by simpa using hIJ⟩
  · rw [isCompact_iff_compactSpace]
    let e := maximalIdealElementsHomeomorph 𝒮
    exact ⟨fun _ ↦ e.surjective.compactSpace e.continuous,
      fun _ ↦ e.symm.surjective.compactSpace e.symm.continuous⟩

end SemilatticeSupOrderBot
end MaximalElementCharacterization

/-! ### Finitely generated proper ideals and Noetherian quantales -/

section FinitelyGeneratedAndNoetherian
variable {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
  [MultiplicativeLattice.IsIntegral Q]

/-- If the quantale space of finitely generated proper ideals of an integral commutative quantale
is quasi-compact, then every maximal ideal of `Q` is finitely generated. -/
theorem isFinitelyGenerated_of_isMaximal_of_compactSpace
    (hcomp : CompactSpace
      (QuantaleSpace {I : Order.Ideal Q | I.IsProper ∧ IsFinitelyGenerated I})) :
    ∀ M : Order.Ideal Q, M.IsMaximal → IsFinitelyGenerated M := by
  have _ : (1 : Q) * ⊤ = 1 := MultiplicativeLattice.mul_top (1 : Q)
  have _ := @IsQuantale.mul_sSup_distrib Q _ _ _
  intro M hM
  let 𝒮 : Set (Order.Ideal Q) := {I : Order.Ideal Q | I.IsProper ∧ IsFinitelyGenerated I}
  let t : M → Set (QuantaleSpace 𝒮) := fun x ↦ upArrow 𝒮 {Order.Ideal.principal x.1}
  have htcl : ∀ x : M, IsClosed (t x) := fun _ ↦ isClosed_upArrow 𝒮 _
  have hfip : ∀ s : Finset M, (⋂ x ∈ s, t x).Nonempty := by
    intro s
    let a : Q := s.sup Subtype.val
    have haM : a ∈ M := by
      classical
      rw [Order.Ideal.finsetSup_mem_iff]
      intro x _
      exact x.2
    have haprop : (Order.Ideal.principal a).IsProper :=
      Order.Ideal.isProper_principal_iff.mpr fun htop ↦
        hM.toIsProper.top_notMem (M.lower htop.ge haM)
    have hafg : IsFinitelyGenerated (Order.Ideal.principal a) :=
      isFinitelyGenerated_iff_isPrincipal.mpr ⟨a, rfl⟩
    refine ⟨QuantaleSpace.mk (Order.Ideal.principal a) ⟨haprop, hafg⟩, ?_⟩
    rw [Set.mem_iInter₂]
    intro x hx
    rw [mem_upArrow_singleton, QuantaleSpace.val_mk, Order.Ideal.principal_le_iff,
      Order.Ideal.mem_principal]
    exact Finset.le_sup (f := Subtype.val) hx
  obtain ⟨J, hJ⟩ := CompactSpace.iInter_nonempty htcl hfip
  have hMJ : M ≤ J.val := by
    intro x hx
    have hJx := mem_upArrow_singleton.mp (Set.mem_iInter.mp hJ ⟨x, hx⟩)
    exact Order.Ideal.principal_le_iff.mp hJx
  have heq : M = J.val := le_antisymm hMJ (by
    rcases eq_or_lt_of_le hMJ with h | hlt
    · exact h.ge
    · exact absurd (hM.maximal_proper hlt) J.mem.1.ne_univ)
  exact heq ▸ J.mem.2

/-- If the quantale space of finitely generated proper ideals of an integral commutative quantale
is quasi-compact, then every maximal ideal belongs to that class. -/
theorem maximal_subset_fg_of_compactSpace
    (hcomp : CompactSpace
      (QuantaleSpace {I : Order.Ideal Q | I.IsProper ∧ IsFinitelyGenerated I})) :
    ∀ M : Order.Ideal Q, M.IsMaximal →
      M ∈ {I : Order.Ideal Q | I.IsProper ∧ IsFinitelyGenerated I} :=
  fun M hM ↦ ⟨hM.toIsProper, isFinitelyGenerated_of_isMaximal_of_compactSpace hcomp M hM⟩

private lemma compactSpace_of_wellFoundedGT (hwf : WellFoundedGT (Order.Ideal Q))
    (𝒮 : Set (Order.Ideal Q)) : CompactSpace (QuantaleSpace 𝒮) := by
  have _ : (1 : Q) * ⊤ = 1 := MultiplicativeLattice.mul_top (1 : Q)
  have _ := @IsQuantale.mul_sSup_distrib Q _ _ _
  refine compactSpace_generateFrom (quantaleTopology_def 𝒮) fun P hP hPuniv ↦ ?_
  by_cases huniv : Set.univ ∈ P
  · exact ⟨{Set.univ}, Set.singleton_subset_iff.mpr huniv, Set.finite_singleton _,
      Set.sUnion_singleton _⟩
  · let 𝒦 : Set (Order.Ideal Q) := {I : Order.Ideal Q | (upArrow 𝒮 {I})ᶜ ∈ P}
    have hfg : IsFinitelyGenerated (sSup 𝒦) :=
      wellFoundedGT_ideal_iff_forall_isFinitelyGenerated.mp hwf (sSup 𝒦)
    obtain ⟨α, hJ⟩ := isFinitelyGenerated_iff_isPrincipal.mp hfg
    have hα : α ∈ sSup 𝒦 := hJ ▸ Order.Ideal.mem_principal_self
    obtain ⟨s, hs, hαs⟩ := PaperLib.Order.Ideal.mem_sSup_iff.mp hα
    classical
    let Iof : s → Order.Ideal Q := fun a ↦ (hs a.1 a.2).choose
    have hIof_mem : ∀ a : s, Iof a ∈ 𝒦 ∧ a.1 ∈ Iof a :=
      fun a ↦ (hs a.1 a.2).choose_spec
    let Qsub : Set (Set (QuantaleSpace 𝒮)) := Set.range fun a : s ↦ (upArrow 𝒮 {Iof a})ᶜ
    refine ⟨Qsub, ?_, Set.finite_range _, Set.eq_univ_iff_forall.mpr fun K ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (hIof_mem a).1
    · by_contra hKnot
      have hsK : ∀ x ∈ s, x ∈ K.val := by
        intro x hx
        have hKnot_a : K ∉ (upArrow 𝒮 {Iof ⟨x, hx⟩})ᶜ :=
          fun hmem ↦ hKnot (Set.mem_sUnion.mpr ⟨_, ⟨⟨x, hx⟩, rfl⟩, hmem⟩)
        rw [Set.mem_compl_iff, not_not, mem_upArrow_singleton] at hKnot_a
        exact hKnot_a (hIof_mem ⟨x, hx⟩).2
      have hsupK : s.sup id ∈ K.val := (Order.Ideal.finsetSup_mem_iff K.val).mpr hsK
      have hαK : α ∈ K.val := K.val.lower hαs hsupK
      have hJK : sSup 𝒦 ≤ K.val := hJ ▸ Order.Ideal.principal_le_iff.mpr hαK
      obtain ⟨U, hUP, hKU⟩ := Set.mem_sUnion.mp (hPuniv ▸ Set.mem_univ K)
      obtain ⟨I, rfl⟩ := exists_singleton_upArrow_compl_eq hP huniv hUP
      exact hKU (mem_upArrow_singleton.mpr ((le_sSup (show I ∈ 𝒦 from hUP)).trans hJK))

private lemma forall_isFinitelyGenerated_of_compactSpace_proper_fg_le
    (hcomp : ∀ 𝒮 : Set (Order.Ideal Q),
      (∀ I ∈ 𝒮, I.IsProper) → CompactSpace (QuantaleSpace 𝒮)) :
    ∀ I : Order.Ideal Q, IsFinitelyGenerated I := by
  have _ : (1 : Q) * ⊤ = 1 := MultiplicativeLattice.mul_top (1 : Q)
  have _ := @IsQuantale.mul_sSup_distrib Q _ _ _
  intro I
  by_cases hI : I = ⊤
  · rw [hI]
    exact isFinitelyGenerated_iff_isPrincipal.mpr ⟨⊤, Order.Ideal.principal_top.symm⟩
  · have hIprop : I.IsProper := Order.Ideal.isProper_of_ne_top hI
    let 𝒮 : Set (Order.Ideal Q) := {J : Order.Ideal Q | IsFinitelyGenerated J ∧ J ≤ I}
    have h𝒮prop : ∀ J ∈ 𝒮, J.IsProper := fun J hJ ↦
      Order.Ideal.isProper_of_notMem fun htop ↦ hIprop.top_notMem (hJ.2 htop)
    have hcomp𝒮 : CompactSpace (QuantaleSpace 𝒮) := hcomp 𝒮 h𝒮prop
    let t : I → Set (QuantaleSpace 𝒮) := fun i ↦ upArrow 𝒮 {Order.Ideal.principal i.1}
    have htcl : ∀ i : I, IsClosed (t i) := fun _ ↦ isClosed_upArrow 𝒮 _
    have hfip : ∀ s : Finset I, (⋂ i ∈ s, t i).Nonempty := by
      intro s
      let a : Q := s.sup Subtype.val
      have haI : a ∈ I := by
        classical
        rw [Order.Ideal.finsetSup_mem_iff]
        intro i _
        exact i.2
      have hmem𝒮 : Order.Ideal.principal a ∈ 𝒮 :=
        ⟨isFinitelyGenerated_iff_isPrincipal.mpr ⟨a, rfl⟩,
          Order.Ideal.principal_le_iff.mpr haI⟩
      refine ⟨QuantaleSpace.mk (Order.Ideal.principal a) hmem𝒮, ?_⟩
      rw [Set.mem_iInter₂]
      intro i hi
      rw [mem_upArrow_singleton, QuantaleSpace.val_mk, Order.Ideal.principal_le_iff,
        Order.Ideal.mem_principal]
      exact Finset.le_sup (f := Subtype.val) hi
    obtain ⟨J, hJ⟩ := CompactSpace.iInter_nonempty htcl hfip
    have hIJ : I ≤ J.val := fun x hx ↦
      Order.Ideal.principal_le_iff.mp (mem_upArrow_singleton.mp (Set.mem_iInter.mp hJ ⟨x, hx⟩))
    exact (le_antisymm hIJ J.mem.2) ▸ J.mem.1

/-- An integral commutative quantale is Noetherian (`WellFoundedGT (Order.Ideal Q)`) if and only
if every quantale space `QuantaleSpace 𝒮` is quasi-compact. -/
theorem wellFoundedGT_ideal_iff_forall_compactSpace :
    WellFoundedGT (Order.Ideal Q) ↔
      ∀ 𝒮 : Set (Order.Ideal Q), CompactSpace (QuantaleSpace 𝒮) := by
  constructor
  · exact fun hwf ↦ compactSpace_of_wellFoundedGT hwf
  · intro hcomp
    rw [wellFoundedGT_ideal_iff_forall_isFinitelyGenerated]
    exact forall_isFinitelyGenerated_of_compactSpace_proper_fg_le fun 𝒮 _ ↦ hcomp 𝒮

/-- An integral commutative quantale is Noetherian if and only if every quantale space of proper
ideals is quasi-compact. -/
theorem wellFoundedGT_ideal_iff_forall_proper_compactSpace :
    WellFoundedGT (Order.Ideal Q) ↔
      ∀ 𝒮 : Set (Order.Ideal Q), (∀ I ∈ 𝒮, I.IsProper) → CompactSpace (QuantaleSpace 𝒮) := by
  constructor
  · exact fun hwf 𝒮 _ ↦ compactSpace_of_wellFoundedGT hwf 𝒮
  · intro hcomp
    rw [wellFoundedGT_ideal_iff_forall_isFinitelyGenerated]
    exact forall_isFinitelyGenerated_of_compactSpace_proper_fg_le hcomp

end FinitelyGeneratedAndNoetherian

/-! ### Regular ideals of local quantales -/

section LocalQuantaleRegular
variable {Q : Type*} [Mul Q] [SemilatticeSup Q] [OrderBot Q] [OrderTop Q]

/-- If `Q` is a local quantale, then the quantale space of regular ideals of `Q` is
quasi-compact. -/
theorem compactSpace_regularIdeals_of_isLocalQuantale (hloc : IsLocalQuantale Q) :
    CompactSpace (QuantaleSpace {I : Order.Ideal Q | IsRegularIdeal I}) := by
  obtain ⟨M, hM, huniq⟩ := hloc
  by_cases hreg : IsRegularIdeal M
  · refine compactSpace_of_maximal_subset fun K hK ↦ ?_
    exact (huniq K hK).symm ▸ hreg
  · have hno : ∀ x ∈ M, ¬ IsRegularElem x := fun x hx hxreg ↦
      hreg (isRegularIdeal_iff.mpr ⟨hM.toIsProper, x, hx, hxreg⟩)
    have hnone :=
      IsLocalQuantale.not_exists_isRegularIdeal_of_forall_not_isRegularElem
        ⟨M, hM, huniq⟩ hM hno
    have hempty : IsEmpty (QuantaleSpace {I : Order.Ideal Q | IsRegularIdeal I}) :=
      ⟨fun I ↦ hnone ⟨I.val, I.mem⟩⟩
    exact Subsingleton.compactSpace

end LocalQuantaleRegular

/-! ### Concrete nontrivial positive and sharpness witnesses -/

section ConcreteWitnesses

/-- Positive `[Nontrivial]` witness: the quantale space `{I : Order.Ideal (Ideal ℤ) | I.IsProper}`
is quasi-compact. -/
theorem compactSpace_proper_ideal_int :
    CompactSpace (QuantaleSpace {I : Order.Ideal (Ideal ℤ) | I.IsProper}) :=
  compactSpace_proper

/-- Positive `[Nontrivial]` witness: the Zariski-type quantale space
`{P : Order.Ideal (Ideal ℤ) | IsMulPrime P}` is quasi-compact. -/
theorem compactSpace_mulPrime_ideal_int :
    CompactSpace (QuantaleSpace {P : Order.Ideal (Ideal ℤ) | IsMulPrime P}) :=
  compactSpace_mulPrime

/-- The ideal lattice `Order.Ideal ChainThreeNil` satisfies the ascending chain condition. -/
theorem wellFoundedGT_ideal_chainThreeNil : WellFoundedGT (Order.Ideal ChainThreeNil) := by
  rw [wellFoundedGT_ideal_iff_forall_isPrincipal]
  intro I
  classical
  by_cases htop : ChainThreeNil.top ∈ I
  · exact ⟨ChainThreeNil.top, le_antisymm
      (fun _ _ ↦ Order.Ideal.mem_principal.mpr (le_top))
      (Order.Ideal.principal_le_iff.mpr htop)⟩
  · by_cases hmid : ChainThreeNil.mid ∈ I
    · refine ⟨ChainThreeNil.mid, le_antisymm (fun x hx ↦ ?_)
        (Order.Ideal.principal_le_iff.mpr hmid)⟩
      cases x with
      | bot => exact Order.Ideal.mem_principal.mpr bot_le
      | mid => exact Order.Ideal.mem_principal.mpr le_rfl
      | top => exact absurd hx htop
    · refine ⟨ChainThreeNil.bot, le_antisymm (fun x hx ↦ ?_) bot_le⟩
      cases x with
      | bot => exact Order.Ideal.mem_principal.mpr le_rfl
      | mid => exact absurd hx hmid
      | top => exact absurd hx htop

/-- Every quantale space over `ChainThreeNil` is quasi-compact. -/
theorem forall_compactSpace_chainThreeNil :
    ∀ 𝒮 : Set (Order.Ideal ChainThreeNil), CompactSpace (QuantaleSpace 𝒮) :=
  wellFoundedGT_ideal_iff_forall_compactSpace.mp wellFoundedGT_ideal_chainThreeNil

private lemma isMaximal_principal_mid_chainThreeNil :
    (Order.Ideal.principal ChainThreeNil.mid).IsMaximal := by
  refine Order.Ideal.isMaximal_iff_isCoatom.mpr ⟨?_, fun J hJ ↦ ?_⟩
  · exact Order.Ideal.isProper_iff_ne_top.mp
      (Order.Ideal.isProper_principal_iff.mpr (fun h ↦ by cases h))
  · by_contra hne
    have hnot : (ChainThreeNil.top : ChainThreeNil) ∉ J :=
      Order.Ideal.top_notMem_iff_ne_top.mpr hne
    have hle : J ≤ Order.Ideal.principal ChainThreeNil.mid := by
      intro x hx
      cases x with
      | bot => exact Order.Ideal.mem_principal.mpr bot_le
      | mid => exact Order.Ideal.mem_principal.mpr le_rfl
      | top => exact absurd hx hnot
    exact not_lt_of_ge hle hJ

/-- `ChainThreeNil` is a local quantale whose unique maximal ideal is
`Order.Ideal.principal ChainThreeNil.mid`. -/
theorem isLocalQuantale_chainThreeNil : IsLocalQuantale ChainThreeNil := by
  refine ⟨Order.Ideal.principal ChainThreeNil.mid, isMaximal_principal_mid_chainThreeNil, ?_⟩
  intro K hK
  by_contra hne
  have hKtop : ChainThreeNil.top ∉ K := hK.toIsProper.top_notMem
  have hKle : K ≤ Order.Ideal.principal ChainThreeNil.mid := by
    intro x hx
    cases x with
    | bot => exact Order.Ideal.mem_principal.mpr bot_le
    | mid => exact Order.Ideal.mem_principal.mpr le_rfl
    | top => exact absurd hx hKtop
  have hKlt : K < Order.Ideal.principal ChainThreeNil.mid := lt_of_le_of_ne hKle hne
  exact isMaximal_principal_mid_chainThreeNil.toIsProper.ne_univ (hK.maximal_proper hKlt)

/-- Concrete local-quantale witness (empty regular-ideal case): the quantale space of regular
ideals of `ChainThreeNil` is quasi-compact. -/
theorem compactSpace_regularIdeals_chainThreeNil :
    CompactSpace (QuantaleSpace {I : Order.Ideal ChainThreeNil | IsRegularIdeal I}) :=
  compactSpace_regularIdeals_of_isLocalQuantale isLocalQuantale_chainThreeNil

/-- `Order.Frame` structure on the finite linear lattice `ChainThreeNil`. -/
noncomputable scoped instance instOrderFrameChainThreeNil : Order.Frame ChainThreeNil :=
  Order.Frame.ofMinimalAxioms ⟨fun a s ↦ by
    classical
    by_cases htop : ChainThreeNil.top ∈ s
    · exact (inf_le_left : a ⊓ sSup s ≤ a).trans
        (le_trans (le_of_eq (inf_top_eq a).symm) (le_biSup (fun b ↦ a ⊓ b) htop))
    · by_cases hmid : ChainThreeNil.mid ∈ s
      · have hsle : sSup s ≤ ChainThreeNil.mid := sSup_le fun y hy ↦ by
          cases y with
          | bot => exact bot_le
          | mid => exact le_rfl
          | top => exact absurd hy htop
        exact (inf_le_inf_left a hsle).trans (le_biSup (fun b ↦ a ⊓ b) hmid)
      · have hsbot : sSup s = ChainThreeNil.bot := le_antisymm (sSup_le fun y hy ↦ by
          cases y with
          | bot => exact le_rfl
          | mid => exact absurd hy hmid
          | top => exact absurd hy htop) bot_le
        have hmin : min a (sSup s) = ⊥ := by
          rw [hsbot]
          exact inf_bot_eq a
        rw [hmin]
        exact bot_le⟩

private lemma ofFrame_chainThreeNil_mid_ne_top :
    OfFrame.toOfFrame ChainThreeNil.mid ≠ ⊤ :=
  fun h ↦ by cases congrArg OfFrame.of h

private lemma isMaximal_principal_mid_ofFrame_chainThreeNil :
    (Order.Ideal.principal (OfFrame.toOfFrame ChainThreeNil.mid)).IsMaximal := by
  refine Order.Ideal.isMaximal_iff_isCoatom.mpr
    ⟨Order.Ideal.isProper_iff_ne_top.mp
      (Order.Ideal.isProper_principal_iff.mpr ofFrame_chainThreeNil_mid_ne_top), fun J hJ ↦ ?_⟩
  by_contra hne
  have hnot : (⊤ : OfFrame ChainThreeNil) ∉ J := Order.Ideal.top_notMem_iff_ne_top.mpr hne
  have hle : J ≤ Order.Ideal.principal (OfFrame.toOfFrame ChainThreeNil.mid) := by
    rintro ⟨x⟩ hx
    rw [Order.Ideal.mem_principal, ← OfFrame.of_le_of]
    cases x with
    | bot => exact bot_le
    | mid => exact le_rfl
    | top => exact absurd hx hnot
  exact not_lt_of_ge hle hJ

/-- `OfFrame ChainThreeNil` is a local quantale whose unique maximal ideal is regular. -/
theorem isLocalQuantale_ofFrame_chainThreeNil :
    IsLocalQuantale (OfFrame ChainThreeNil) := by
  refine ⟨Order.Ideal.principal (OfFrame.toOfFrame ChainThreeNil.mid),
    isMaximal_principal_mid_ofFrame_chainThreeNil, ?_⟩
  intro K hK
  by_contra hne
  have hKtop : (⊤ : OfFrame ChainThreeNil) ∉ K := hK.toIsProper.top_notMem
  have hKle : K ≤ Order.Ideal.principal (OfFrame.toOfFrame ChainThreeNil.mid) := by
    rintro ⟨x⟩ hx
    rw [Order.Ideal.mem_principal, ← OfFrame.of_le_of]
    cases x with
    | bot => exact bot_le
    | mid => exact le_rfl
    | top => exact absurd hx hKtop
  have hKlt : K < Order.Ideal.principal (OfFrame.toOfFrame ChainThreeNil.mid) :=
    lt_of_le_of_ne hKle hne
  exact isMaximal_principal_mid_ofFrame_chainThreeNil.toIsProper.ne_univ
    (hK.maximal_proper hKlt)

/-- Concrete witness for the regular-maximal case of local-quantale compactness: the unique
maximal ideal of `OfFrame ChainThreeNil` is a regular ideal. -/
theorem isRegularIdeal_mid_ofFrame_chainThreeNil :
    IsRegularIdeal (Order.Ideal.principal (OfFrame.toOfFrame ChainThreeNil.mid)) := by
  refine isRegularIdeal_iff.mpr
    ⟨?_, OfFrame.toOfFrame ChainThreeNil.mid, Order.Ideal.mem_principal_self, ?_⟩
  · exact Order.Ideal.isProper_principal_iff.mpr ofFrame_chainThreeNil_mid_ne_top
  · rw [isRegularElem_iff]
    intro y hy
    have hy' : ChainThreeNil.mid ⊓ y.of = ChainThreeNil.bot :=
      ((OfFrame.of_mul (OfFrame.toOfFrame ChainThreeNil.mid) y).symm.trans
        (congrArg OfFrame.of hy)).trans OfFrame.of_bot
    cases hyy : y.of with
    | bot => exact OfFrame.ext hyy
    | mid => rw [hyy, inf_idem] at hy'; cases hy'
    | top =>
      have htop : min ChainThreeNil.mid ChainThreeNil.top = ChainThreeNil.mid :=
        inf_top_eq ChainThreeNil.mid
      rw [hyy, htop] at hy'
      cases hy'

/-- Concrete local-quantale witness (regular-maximal case): the quantale space of regular ideals
of `OfFrame ChainThreeNil` is quasi-compact. -/
theorem compactSpace_regularIdeals_ofFrame_chainThreeNil :
    CompactSpace
      (QuantaleSpace {I : Order.Ideal (OfFrame ChainThreeNil) | IsRegularIdeal I}) :=
  compactSpace_regularIdeals_of_isLocalQuantale isLocalQuantale_ofFrame_chainThreeNil

/-- Sharpness witness for the sufficiency condition `Max ⊆ 𝒮`: `{⊥}` in `ChainThreeNil` omits
the unique maximal ideal yet its quantale space is still quasi-compact. -/
theorem compactSpace_bot_chainThreeNil :
    CompactSpace (QuantaleSpace ({⊥} : Set (Order.Ideal ChainThreeNil))) :=
  forall_compactSpace_chainThreeNil {⊥}

private noncomputable def finiteSetsIdealNat : Order.Ideal (OfFrame (Set ℕ)) :=
  PaperLib.Order.Ideal.ofSupClosed
    {s : OfFrame (Set ℕ) | s.of.Finite}
    ⟨OfFrame.toOfFrame ∅, Set.finite_empty⟩
    (fun _ _ hxy hy ↦ hy.subset hxy)
    (fun _ hx _ hy ↦ hx.union hy)

private lemma finiteSetsIdealNat_isProper : finiteSetsIdealNat.IsProper := by
  refine Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦ ?_
  change (⊤ : OfFrame (Set ℕ)).of.Finite at htop
  rw [OfFrame.of_top] at htop
  exact Set.infinite_univ htop

private lemma not_isFinitelyGenerated_of_le_finiteSetsIdealNat
    {M : Order.Ideal (OfFrame (Set ℕ))} (hMprop : M.IsProper)
    (hIM : finiteSetsIdealNat ≤ M) : ¬ IsFinitelyGenerated M := by
  intro hfg
  obtain ⟨a, ha⟩ := isFinitelyGenerated_iff_isPrincipal.mp hfg
  have hne_top : a ≠ ⊤ := fun htop ↦
    hMprop.top_notMem (ha ▸ Order.Ideal.mem_principal.mpr htop.ge)
  have hne_univ : a.of ≠ Set.univ := fun heq ↦
    hne_top (OfFrame.ext (heq.trans OfFrame.of_top.symm))
  obtain ⟨n, hn⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne_univ
  have hmem_fin : OfFrame.toOfFrame ({n} : Set ℕ) ∈ finiteSetsIdealNat :=
    Set.finite_singleton n
  have hmem_prin : OfFrame.toOfFrame ({n} : Set ℕ) ∈ Order.Ideal.principal a :=
    ha ▸ hIM hmem_fin
  have hsub : ({n} : Set ℕ) ⊆ a.of := Order.Ideal.mem_principal.mp hmem_prin
  exact hn (hsub (Set.mem_singleton n))

/-- Positive `[Nontrivial]` check for the sharpness domain: the quantale space of finitely
generated proper ideals of `OfFrame (Set ℕ)` is nontrivial (containing `⊥` and
`Order.Ideal.principal (OfFrame.toOfFrame ({0} : Set ℕ))`). -/
theorem nontrivial_quantaleSpace_proper_fg_ofFrame_set_nat :
    Nontrivial
      (QuantaleSpace {I : Order.Ideal (OfFrame (Set ℕ)) |
        I.IsProper ∧ IsFinitelyGenerated I}) := by
  let 𝒮 : Set (Order.Ideal (OfFrame (Set ℕ))) :=
    {I : Order.Ideal (OfFrame (Set ℕ)) | I.IsProper ∧ IsFinitelyGenerated I}
  have hbot : (⊥ : Order.Ideal (OfFrame (Set ℕ))) ∈ 𝒮 :=
    ⟨Order.Ideal.isProper_principal_iff.mpr bot_ne_top,
      isFinitelyGenerated_iff_isPrincipal.mpr ⟨⊥, Order.Ideal.principal_bot.symm⟩⟩
  let a0 : OfFrame (Set ℕ) := OfFrame.toOfFrame ({0} : Set ℕ)
  have ha0_ne : a0 ≠ ⊤ := fun h ↦ by
    have h01 : ({0} : Set ℕ) = Set.univ :=
      (congrArg OfFrame.of h).trans OfFrame.of_top
    exact (Set.ne_univ_iff_exists_notMem {0}).mpr ⟨1, by simp⟩ h01
  have h0 : Order.Ideal.principal a0 ∈ 𝒮 :=
    ⟨Order.Ideal.isProper_principal_iff.mpr ha0_ne,
      isFinitelyGenerated_iff_isPrincipal.mpr ⟨a0, rfl⟩⟩
  refine ⟨⟨QuantaleSpace.mk ⊥ hbot, QuantaleSpace.mk (Order.Ideal.principal a0) h0, fun h ↦ ?_⟩⟩
  have heq : (⊥ : Order.Ideal (OfFrame (Set ℕ))) = Order.Ideal.principal a0 :=
    congrArg QuantaleSpace.val h
  have hmem : a0 ∈ (⊥ : Order.Ideal (OfFrame (Set ℕ))) :=
    heq ▸ Order.Ideal.mem_principal_self
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff] at hmem
  have hsub : ({0} : Set ℕ) ⊆ ∅ :=
    (OfFrame.of_le_of.mpr hmem.le).trans_eq OfFrame.of_bot
  exact hsub (Set.mem_singleton 0)

/-- Sharpness counterexample: in `OfFrame (Set ℕ)`, the quantale space of finitely generated
proper ideals omits non-principal maximal ideals extending `finiteSetsIdealNat`, and fails
`CompactSpace`. -/
theorem not_compactSpace_proper_fg_ofFrame_set_nat :
    ¬ CompactSpace
      (QuantaleSpace {I : Order.Ideal (OfFrame (Set ℕ)) |
        I.IsProper ∧ IsFinitelyGenerated I}) := by
  intro hcomp
  obtain ⟨M, hIM, hMmax⟩ := finiteSetsIdealNat_isProper.exists_le_maximal
  exact not_isFinitelyGenerated_of_le_finiteSetsIdealNat hMmax.toIsProper hIM
    (isFinitelyGenerated_of_isMaximal_of_compactSpace hcomp M hMmax)

/-- Negative witness: `Order.Ideal (OfFrame (Set ℕ))` is not Noetherian (`WellFoundedGT`
fails). -/
theorem not_wellFoundedGT_ideal_ofFrame_set_nat :
    ¬ WellFoundedGT (Order.Ideal (OfFrame (Set ℕ))) := by
  intro hwf
  exact not_compactSpace_proper_fg_ofFrame_set_nat
    (wellFoundedGT_ideal_iff_forall_compactSpace.mp hwf _)

/-- Positive `[Nontrivial]` check for the `⊥`-omitted and `Max`-omitted sharpness space over
`OfFrame (Set ℕ)`. -/
theorem nontrivial_quantaleSpace_proper_fg_ne_bot_ofFrame_set_nat :
    Nontrivial
      (QuantaleSpace {I : Order.Ideal (OfFrame (Set ℕ)) |
        I.IsProper ∧ IsFinitelyGenerated I ∧ I ≠ ⊥}) := by
  let a0 : OfFrame (Set ℕ) := OfFrame.toOfFrame ({0} : Set ℕ)
  let a1 : OfFrame (Set ℕ) := OfFrame.toOfFrame ({1} : Set ℕ)
  have h01 : a0 ≠ a1 := fun h ↦ by
    have hsub : ({0} : Set ℕ) ⊆ ({1} : Set ℕ) := OfFrame.of_le_of.mpr h.le
    simp at hsub
  have h0prop : (Order.Ideal.principal a0).IsProper :=
    Order.Ideal.isProper_principal_iff.mpr fun h ↦ by
      have huniv : ({0} : Set ℕ) = Set.univ :=
        (congrArg OfFrame.of h).trans OfFrame.of_top
      exact (Set.ne_univ_iff_exists_notMem {0}).mpr ⟨1, by simp⟩ huniv
  have h1prop : (Order.Ideal.principal a1).IsProper :=
    Order.Ideal.isProper_principal_iff.mpr fun h ↦ by
      have huniv : ({1} : Set ℕ) = Set.univ :=
        (congrArg OfFrame.of h).trans OfFrame.of_top
      exact (Set.ne_univ_iff_exists_notMem {1}).mpr ⟨0, by simp⟩ huniv
  have h0ne : Order.Ideal.principal a0 ≠ ⊥ := fun h ↦ by
    have hmem : a0 ∈ (⊥ : Order.Ideal (OfFrame (Set ℕ))) :=
      h ▸ Order.Ideal.mem_principal_self
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff] at hmem
    exact ((OfFrame.of_le_of.mpr hmem.le).trans_eq OfFrame.of_bot) (Set.mem_singleton 0)
  have h1ne : Order.Ideal.principal a1 ≠ ⊥ := fun h ↦ by
    have hmem : a1 ∈ (⊥ : Order.Ideal (OfFrame (Set ℕ))) :=
      h ▸ Order.Ideal.mem_principal_self
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff] at hmem
    exact ((OfFrame.of_le_of.mpr hmem.le).trans_eq OfFrame.of_bot) (Set.mem_singleton 1)
  refine ⟨⟨QuantaleSpace.mk (Order.Ideal.principal a0)
      ⟨h0prop, isFinitelyGenerated_iff_isPrincipal.mpr ⟨a0, rfl⟩, h0ne⟩,
    QuantaleSpace.mk (Order.Ideal.principal a1)
      ⟨h1prop, isFinitelyGenerated_iff_isPrincipal.mpr ⟨a1, rfl⟩, h1ne⟩,
    fun h ↦ h01 (le_antisymm ?_ ?_)⟩⟩
  · have heq : Order.Ideal.principal a0 = Order.Ideal.principal a1 := congrArg QuantaleSpace.val h
    exact Order.Ideal.mem_principal.mp (heq ▸ Order.Ideal.mem_principal_self)
  · have heq : Order.Ideal.principal a1 = Order.Ideal.principal a0 :=
      (congrArg QuantaleSpace.val h).symm
    exact Order.Ideal.mem_principal.mp (heq ▸ Order.Ideal.mem_principal_self)

/-- Sharpness witness (`⊥`-omitted and `Max`-omitted): the quantale space of nonzero finitely
generated proper ideals of `OfFrame (Set ℕ)` fails `CompactSpace`. -/
theorem not_compactSpace_proper_fg_ne_bot_ofFrame_set_nat :
    ¬ CompactSpace
      (QuantaleSpace {I : Order.Ideal (OfFrame (Set ℕ)) |
        I.IsProper ∧ IsFinitelyGenerated I ∧ I ≠ ⊥}) := by
  intro hcomp
  let 𝒮 : Set (Order.Ideal (OfFrame (Set ℕ))) :=
    {I : Order.Ideal (OfFrame (Set ℕ)) | I.IsProper ∧ IsFinitelyGenerated I ∧ I ≠ ⊥}
  obtain ⟨M, hIM, hMmax⟩ := finiteSetsIdealNat_isProper.exists_le_maximal
  let t : (OfFrame.of ⁻¹' {s : Set ℕ | s.Finite}) → Set (QuantaleSpace 𝒮) :=
    fun s ↦ upArrow 𝒮 {Order.Ideal.principal s.1}
  have htcl : ∀ s, IsClosed (t s) := fun _ ↦ isClosed_upArrow 𝒮 _
  have hfip : ∀ u : Finset (OfFrame.of ⁻¹' {s : Set ℕ | s.Finite}),
      (⋂ s ∈ u, t s).Nonempty := by
    intro u
    let a : OfFrame (Set ℕ) :=
      u.sup Subtype.val ⊔ OfFrame.toOfFrame ({0} : Set ℕ)
    have ha_fin : a.of.Finite := by
      classical
      have hsup_fin : (u.sup Subtype.val).of.Finite := by
        induction u using Finset.induction_on with
        | empty => rw [Finset.sup_empty, OfFrame.of_bot]; exact Set.finite_empty
        | insert x u _ ih =>
          rw [Finset.sup_insert, OfFrame.of_sup]
          exact x.2.union ih
      exact hsup_fin.union (Set.finite_singleton 0)
    have ha_mem : a ∈ finiteSetsIdealNat := ha_fin
    have haprop : (Order.Ideal.principal a).IsProper :=
      Order.Ideal.isProper_principal_iff.mpr fun htop ↦
        hMmax.toIsProper.top_notMem (M.lower htop.ge (hIM ha_mem))
    have hane : Order.Ideal.principal a ≠ ⊥ := fun h ↦ by
      have hmem : a ∈ (⊥ : Order.Ideal (OfFrame (Set ℕ))) :=
        h ▸ Order.Ideal.mem_principal_self
      rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff] at hmem
      have hsub : ({0} : Set ℕ) ⊆ ∅ := by
        calc ({0} : Set ℕ) ⊆ a.of :=
              (OfFrame.of_le_of.mpr le_sup_right).trans_eq rfl
          _ ⊆ ∅ := (OfFrame.of_le_of.mpr hmem.le).trans_eq OfFrame.of_bot
      exact hsub (Set.mem_singleton 0)
    refine ⟨QuantaleSpace.mk (Order.Ideal.principal a)
      ⟨haprop, isFinitelyGenerated_iff_isPrincipal.mpr ⟨a, rfl⟩, hane⟩, ?_⟩
    rw [Set.mem_iInter₂]
    intro x hx
    rw [mem_upArrow_singleton, QuantaleSpace.val_mk, Order.Ideal.principal_le_iff,
      Order.Ideal.mem_principal]
    exact (Finset.le_sup (f := Subtype.val) hx).trans le_sup_left
  obtain ⟨J, hJ⟩ := CompactSpace.iInter_nonempty htcl hfip
  have hfinJ : finiteSetsIdealNat ≤ J.val := fun s hs ↦
    Order.Ideal.principal_le_iff.mp (mem_upArrow_singleton.mp (Set.mem_iInter.mp hJ ⟨s, hs⟩))
  exact not_isFinitelyGenerated_of_le_finiteSetsIdealNat J.mem.1 hfinJ J.mem.2.1

/-- Sharpness witness via Proposition `compactSpace_iff_forall_le_maximal_and_isCompact`: the
strictly ascending chain `{Order.Ideal.principal (OfFrame.toOfFrame (Set.Iio n)) | n : ℕ}` in
`Order.Ideal (OfFrame (Set ℕ))` has no maximal elements and fails `CompactSpace`. -/
theorem not_compactSpace_chain_ofFrame_set_nat :
    ¬ CompactSpace
      (QuantaleSpace {J : Order.Ideal (OfFrame (Set ℕ)) |
        ∃ n : ℕ, J = Order.Ideal.principal (OfFrame.toOfFrame (Set.Iio n))}) := by
  intro hcomp
  let 𝒮 : Set (Order.Ideal (OfFrame (Set ℕ))) :=
    {J : Order.Ideal (OfFrame (Set ℕ)) |
      ∃ n : ℕ, J = Order.Ideal.principal (OfFrame.toOfFrame (Set.Iio n))}
  have h0 : Order.Ideal.principal (OfFrame.toOfFrame (Set.Iio 0)) ∈ 𝒮 := ⟨0, rfl⟩
  obtain ⟨J, hJm, _⟩ :=
    ((compactSpace_iff_forall_le_maximal_and_isCompact 𝒮).mp hcomp).1 (QuantaleSpace.mk _ h0)
  obtain ⟨n, hn⟩ := J.mem
  let K : Order.Ideal (OfFrame (Set ℕ)) :=
    Order.Ideal.principal (OfFrame.toOfFrame (Set.Iio (n + 1)))
  have hKmem : K ∈ 𝒮 := ⟨n + 1, rfl⟩
  have hJK : J.val ≤ K := by
    rw [hn, Order.Ideal.principal_le_iff, Order.Ideal.mem_principal]
    exact OfFrame.of_le_of.mp fun k hk ↦ Nat.lt_succ_of_lt hk
  have heq : J = QuantaleSpace.mk K hKmem := (mem_maximalIdealElements_iff.mp hJm) _ hJK
  have hKeqJ : K = Order.Ideal.principal (OfFrame.toOfFrame (Set.Iio n)) :=
    (congrArg QuantaleSpace.val heq).symm.trans hn
  have hle : OfFrame.toOfFrame (Set.Iio (n + 1)) ≤ OfFrame.toOfFrame (Set.Iio n) :=
    Order.Ideal.mem_principal.mp (hKeqJ ▸ Order.Ideal.mem_principal_self)
  exact lt_irrefl n ((OfFrame.of_le_of.mpr hle) (Nat.lt_succ_self n))

end ConcreteWitnesses

end Papers.arxiv_2308_06395

end
