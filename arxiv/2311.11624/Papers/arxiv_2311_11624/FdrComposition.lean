module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11624.FdrEmbedding

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-!
# Ambient AR Replacement and Composition of FDR-Embeddings

This module formalizes §3 Part 2 (Lemma 3.7 through Proposition 3.10) of Vladislav Zemlyanoy,
*Fine shape of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`,
`fSh_frac.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ambient AR replacement** (Lemma 3.7 `fdr_ar_change`, Corollary 3.8 `fdr_ar_property` and
   `exists_fdrWitness_additive_sub`): replacing the sub-AR `L ⊇ A` of an FDR-embedding
   `i : A ↪ X` by any prescribed ambient AR `L' ⊇ A` in which `A` is closed and
   deformation-negligible, in particular one with an additive deformation-negligible embedding.
2. **Closure under composition** (Proposition 3.10 `isFdrEmbedding_id`,
   `IsFdrEmbedding.of_homeomorph`, `IsFdrEmbedding.comp`): identities, homeomorphisms, and
   compositions of FDR-embeddings are FDR-embeddings.

## Source correspondence

- `fSh_frac.tex:1103-1120` (Lemma 3.7 `fdr_AR_change`, Corollary 3.8 `fdr_AR_property`):
  `fdr_ar_change`, `fdr_ar_property`, `exists_fdrWitness_additive_sub`
- `fSh_frac.tex:1155-1176` (Proposition 3.10 `fdr_closed`): `isFdrEmbedding_id`,
  `IsFdrEmbedding.of_homeomorph`, `IsFdrEmbedding.comp`
-/

namespace Papers.arxiv_2311_11624

open Filter Set Topology TopologicalSpace
open scoped unitInterval

universe u

public section

/-! ### 1. Gluing and Concatenation Helpers for Approaching Deformations -/

private lemma continuous_of_closed_cover_comp {Z N : Type*} [TopologicalSpace Z]
    [TopologicalSpace N] {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = Set.univ) {g : Z → N} (hgA : ContinuousOn g A) (hgB : ContinuousOn g B) :
    Continuous g := by
  rw [continuous_iff_isClosed]; intro K hK
  have heq : g ⁻¹' K = (A ∩ g ⁻¹' K) ∪ (B ∩ g ⁻¹' K) := by
    rw [← union_inter_distrib_right, hcov, univ_inter]
  exact heq ▸ (hgA.preimage_isClosed_of_isClosed hA hK).union
    (hgB.preimage_isClosed_of_isClosed hB hK)

private def glueHomotopy {L M₁ M₂ Z : Type*} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace Z] {i₁ : L → M₁} {i₂ : L → M₂}
    (F₁ : C(M₁ × unitInterval, Z)) (F₂ : C(M₂ × unitInterval, Z))
    (hagree : ∀ (l : L) (t : unitInterval), F₁ (i₁ l, t) = F₂ (i₂ l, t)) :
    C(ClosedGluing i₁ i₂ × unitInterval, Z) :=
  (ClosedGluing.lift F₁.curry F₂.curry fun l ↦ ContinuousMap.ext fun t ↦ hagree l t).uncurry

private lemma glueHomotopy_inl {L M₁ M₂ Z : Type*} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace Z] {i₁ : L → M₁} {i₂ : L → M₂}
    (F₁ : C(M₁ × unitInterval, Z)) (F₂ : C(M₂ × unitInterval, Z))
    (hagree : ∀ (l : L) (t : unitInterval), F₁ (i₁ l, t) = F₂ (i₂ l, t))
    (m₁ : M₁) (t : unitInterval) :
    glueHomotopy F₁ F₂ hagree (ClosedGluing.inl m₁, t) = F₁ (m₁, t) := by
  simp [glueHomotopy]

private lemma glueHomotopy_inr {L M₁ M₂ Z : Type*} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace Z] {i₁ : L → M₁} {i₂ : L → M₂}
    (F₁ : C(M₁ × unitInterval, Z)) (F₂ : C(M₂ × unitInterval, Z))
    (hagree : ∀ (l : L) (t : unitInterval), F₁ (i₁ l, t) = F₂ (i₂ l, t))
    (m₂ : M₂) (t : unitInterval) :
    glueHomotopy F₁ F₂ hagree (ClosedGluing.inr m₂, t) = F₂ (m₂, t) := by
  simp [glueHomotopy]

private lemma glueComplementHomotopy {L M₁ M₂ : Type*} [TopologicalSpace L] [TopologicalSpace M₁]
    [TopologicalSpace M₂] {i₁ : L → M₁} {i₂ : L → M₂}
    (hi₁ : Topology.IsClosedEmbedding i₁) (hi₂ : Topology.IsClosedEmbedding i₂)
    {X₁ : Set M₁} (hX₁ : IsClosed X₁) {X₂ : Set M₂}
    (hpre₂ : ∀ m₂ : M₂, (ClosedGluing.inr m₂ : ClosedGluing i₁ i₂) ∈ ClosedGluing.inl '' X₁ ↔
      m₂ ∈ X₂)
    (Φ₁ : C(↥(X₁ᶜ) × unitInterval, ↥(X₁ᶜ))) (Φ₂ : C(↥(X₂ᶜ) × unitInterval, ↥(X₂ᶜ)))
    (hcompat : ∀ (l : L) (hm₁ : i₁ l ∈ X₁ᶜ) (hm₂ : i₂ l ∈ X₂ᶜ) (t : unitInterval),
      (ClosedGluing.inl (Φ₁ (⟨i₁ l, hm₁⟩, t)).1 : ClosedGluing i₁ i₂) =
        ClosedGluing.inr (Φ₂ (⟨i₂ l, hm₂⟩, t)).1) :
    ∃ Ψ : C(↥(((ClosedGluing.inl '' X₁ : Set (ClosedGluing i₁ i₂))ᶜ)) × unitInterval,
        ↥(((ClosedGluing.inl '' X₁ : Set (ClosedGluing i₁ i₂))ᶜ))),
      (∀ (m₁ : M₁) (hm₁ : m₁ ∈ X₁ᶜ)
        (h : (ClosedGluing.inl m₁ : ClosedGluing i₁ i₂) ∈ (ClosedGluing.inl '' X₁)ᶜ)
        (t : unitInterval),
        (Ψ (⟨ClosedGluing.inl m₁, h⟩, t)).1 = ClosedGluing.inl (Φ₁ (⟨m₁, hm₁⟩, t)).1) ∧
      (∀ (m₂ : M₂) (hm₂ : m₂ ∈ X₂ᶜ)
        (h : (ClosedGluing.inr m₂ : ClosedGluing i₁ i₂) ∈ (ClosedGluing.inl '' X₁)ᶜ)
        (t : unitInterval),
        (Ψ (⟨ClosedGluing.inr m₂, h⟩, t)).1 = ClosedGluing.inr (Φ₂ (⟨m₂, hm₂⟩, t)).1) := by
  classical
  let G := ClosedGluing i₁ i₂
  let X' : Set G := ClosedGluing.inl '' X₁
  have hinj₁ := ClosedGluing.inl_injective hi₁.injective hi₂.injective
  have hinj₂ := ClosedGluing.inr_injective hi₁.injective hi₂.injective
  have hX'_cl : IsClosed X' := (ClosedGluing.isClosedEmbedding_inl hi₁ hi₂).isClosedMap X₁ hX₁
  have hpre₁ : ∀ m₁ : M₁, (ClosedGluing.inl m₁ : G) ∈ X' ↔ m₁ ∈ X₁ := fun m₁ ↦
    ⟨fun ⟨_, hx, heq⟩ ↦ hinj₁ heq ▸ hx, fun hx ↦ ⟨m₁, hx, rfl⟩⟩
  let inlC : C(↥(X₁ᶜ), ↥(X'ᶜ)) :=
    ⟨fun x ↦ ⟨ClosedGluing.inl x.1, fun h ↦ x.2 ((hpre₁ x.1).mp h)⟩,
      (ClosedGluing.continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
  let inrC : C(↥(X₂ᶜ), ↥(X'ᶜ)) :=
    ⟨fun y ↦ ⟨ClosedGluing.inr y.1, fun h ↦ y.2 ((hpre₂ y.1).mp h)⟩,
      (ClosedGluing.continuous_inr.comp continuous_subtype_val).subtype_mk _⟩
  have hmem_inl : ∀ (u : ↥(X'ᶜ)) (m₁ : M₁), ClosedGluing.inl m₁ = u.1 → m₁ ∈ X₁ᶜ :=
    fun u m₁ heq hm₁ ↦ u.2 (heq ▸ (hpre₁ m₁).mpr hm₁)
  have hmem_inr : ∀ (u : ↥(X'ᶜ)) (m₂ : M₂), ClosedGluing.inr m₂ = u.1 → m₂ ∈ X₂ᶜ :=
    fun u m₂ heq hm₂ ↦ u.2 (heq ▸ (hpre₂ m₂).mpr hm₂)
  have h_or : ∀ u : ↥(X'ᶜ), u.1 ∉ Set.range (ClosedGluing.inl : M₁ → G) →
      ∃ m₂ : M₂, ClosedGluing.inr m₂ = u.1 := fun u hnot ↦ by
    have huniv : u.1 ∈ Set.range (ClosedGluing.inl : M₁ → G) ∪
        Set.range (ClosedGluing.inr : M₂ → G) := by
      rw [ClosedGluing.range_inl_union_range_inr]; exact mem_univ _
    exact huniv.resolve_left hnot
  let gFun : ↥(X'ᶜ) → C(unitInterval, ↥(X'ᶜ)) := fun u ↦
    if h1 : ∃ m₁ : M₁, ClosedGluing.inl m₁ = u.1 then
      (inlC.comp Φ₁).curry ⟨h1.choose, hmem_inl u h1.choose h1.choose_spec⟩
    else
      (inrC.comp Φ₂).curry ⟨(h_or u h1).choose, hmem_inr u _ (h_or u h1).choose_spec⟩
  have hg_inl : ∀ x : ↥(X₁ᶜ), gFun (inlC x) = (inlC.comp Φ₁).curry x := fun x ↦ by
    dsimp [gFun]
    split_ifs with h1
    · have hch : h1.choose = x.1 := hinj₁ h1.choose_spec
      congr 1; exact Subtype.ext hch
    · exact absurd ⟨x.1, rfl⟩ h1
  have hg_inr : ∀ y : ↥(X₂ᶜ), gFun (inrC y) = (inrC.comp Φ₂).curry y := fun y ↦ by
    dsimp [gFun]
    split_ifs with h1
    · let m₁ := h1.choose
      have hm₁ : ClosedGluing.inl m₁ = (inrC y).1 := h1.choose_spec
      obtain ⟨l, hl₁, hl₂⟩ := (ClosedGluing.inl_eq_inr_iff hi₁.injective hi₂.injective).mp hm₁
      have hm₁' : m₁ ∈ X₁ᶜ := hmem_inl (inrC y) m₁ hm₁
      have hl₁' : i₁ l ∈ X₁ᶜ := hl₁.symm ▸ hm₁'
      have hl₂' : i₂ l ∈ X₂ᶜ := hl₂.symm ▸ y.2
      ext t
      have harg : (⟨h1.choose, hmem_inl (inrC y) h1.choose h1.choose_spec⟩ : ↥(X₁ᶜ)) =
          ⟨i₁ l, hl₁'⟩ := Subtype.ext hl₁.symm
      have hyarg : (⟨i₂ l, hl₂'⟩ : ↥(X₂ᶜ)) = y := Subtype.ext hl₂
      change (inlC (Φ₁ (⟨h1.choose, _⟩, t))).1 = (inrC (Φ₂ (y, t))).1
      rw [harg, ← hyarg]; exact hcompat l hl₁' hl₂' t
    · have hch : (h_or (inrC y) h1).choose = y.1 := hinj₂ (h_or (inrC y) h1).choose_spec
      congr 1; exact Subtype.ext hch
  let U : Set G := X'ᶜ
  let qU := U.restrictPreimage (ClosedGluing.mk (i₁ := i₁) (i₂ := i₂))
  have hqU : Topology.IsQuotientMap qU :=
    ClosedGluing.isQuotientMap_mk.restrictPreimage_isOpen hX'_cl.isOpen_compl
  let sFun : ↥(X₁ᶜ) ⊕ ↥(X₂ᶜ) → ↥((ClosedGluing.mk (i₁ := i₁) (i₂ := i₂)) ⁻¹' U)
    | Sum.inl x => ⟨Sum.inl x.1, fun h ↦ x.2 ((hpre₁ x.1).mp h)⟩
    | Sum.inr y => ⟨Sum.inr y.1, fun h ↦ y.2 ((hpre₂ y.1).mp h)⟩
  have hs_cont : Continuous sFun := by
    refine continuous_sum_dom.mpr ⟨?_, ?_⟩
    · exact (continuous_inl.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_inr.comp continuous_subtype_val).subtype_mk _
  have hcomp_eq : gFun ∘ (qU ∘ sFun) =
      Sum.elim (fun x ↦ (inlC.comp Φ₁).curry x) (fun y ↦ (inrC.comp Φ₂).curry y) := by
    funext s; rcases s with x | y
    · have hq_inl : qU (sFun (Sum.inl x)) = inlC x := Subtype.ext (ClosedGluing.mk_inl x.1)
      change gFun (qU (sFun (Sum.inl x))) = (inlC.comp Φ₁).curry x
      rw [hq_inl, hg_inl]
    · have hq_inr : qU (sFun (Sum.inr y)) = inrC y := Subtype.ext (ClosedGluing.mk_inr y.1)
      change gFun (qU (sFun (Sum.inr y))) = (inrC.comp Φ₂).curry y
      rw [hq_inr, hg_inr]
  have hsurj : Function.Surjective (qU ∘ sFun) := fun ⟨z, hz⟩ ↦ by
    induction z using ClosedGluing.ind with
    | h₁ m₁ =>
      refine ⟨Sum.inl ⟨m₁, fun h ↦ hz ((hpre₁ m₁).mpr h)⟩, Subtype.ext ?_⟩
      exact ClosedGluing.mk_inl m₁
    | h₂ m₂ =>
      refine ⟨Sum.inr ⟨m₂, fun h ↦ hz ((hpre₂ m₂).mpr h)⟩, Subtype.ext ?_⟩
      exact ClosedGluing.mk_inr m₂
  have hq_all : Topology.IsQuotientMap (qU ∘ sFun) := by
    refine ⟨Topology.IsCoinducing.of_isOpen_preimage_iff_isOpen fun V ↦ ?_, hsurj⟩
    rw [Set.preimage_comp, ← hqU.isOpen_preimage]
    constructor
    · intro hV
      have heqV : Subtype.val ⁻¹'
          ((Sum.inl '' (Subtype.val '' (Sum.inl ⁻¹' (sFun ⁻¹' (qU ⁻¹' V))))) ∪
           (Sum.inr '' (Subtype.val '' (Sum.inr ⁻¹' (sFun ⁻¹' (qU ⁻¹' V)))))) = qU ⁻¹' V := by
        ext ⟨w, hw⟩; constructor
        · rintro (⟨m₁, ⟨x, hx, rfl⟩, heq⟩ | ⟨m₂, ⟨y, hy, rfl⟩, heq⟩)
          · have hsub : (⟨w, hw⟩ : ↥((ClosedGluing.mk (i₁ := i₁) (i₂ := i₂)) ⁻¹' U)) =
                sFun (Sum.inl x) := Subtype.ext heq.symm
            rw [hsub]; exact hx
          · have hsub : (⟨w, hw⟩ : ↥((ClosedGluing.mk (i₁ := i₁) (i₂ := i₂)) ⁻¹' U)) =
                sFun (Sum.inr y) := Subtype.ext heq.symm
            rw [hsub]; exact hy
        · intro hmem
          cases w with
          | inl m₁ =>
            have hm₁ : m₁ ∈ X₁ᶜ := fun h ↦ hw ((hpre₁ m₁).mpr h)
            refine Or.inl ⟨m₁, ⟨⟨m₁, hm₁⟩, ?_, rfl⟩, rfl⟩
            exact hmem
          | inr m₂ =>
            have hm₂ : m₂ ∈ X₂ᶜ := fun h ↦ hw ((hpre₂ m₂).mpr h)
            refine Or.inr ⟨m₂, ⟨⟨m₂, hm₂⟩, ?_, rfl⟩, rfl⟩
            exact hmem
      rw [isOpen_induced_iff]
      refine ⟨(Sum.inl '' (Subtype.val '' (Sum.inl ⁻¹' (sFun ⁻¹' (qU ⁻¹' V))))) ∪
          (Sum.inr '' (Subtype.val '' (Sum.inr ⁻¹' (sFun ⁻¹' (qU ⁻¹' V))))), ?_, heqV⟩
      refine IsOpen.union ?_ ?_
      · exact isOpenMap_inl _ ((hX₁.isOpen_compl.isOpenMap_subtype_val) _
          (hV.preimage continuous_inl))
      · have hX₂_cl : IsClosed X₂ := by
          have heqX₂ : X₂ = ClosedGluing.inr ⁻¹' X' := Set.ext fun m₂ ↦ (hpre₂ m₂).symm
          rw [heqX₂]; exact hX'_cl.preimage ClosedGluing.continuous_inr
        exact isOpenMap_inr _ ((hX₂_cl.isOpen_compl.isOpenMap_subtype_val) _
          (hV.preimage continuous_inr))
    · intro hV; exact hV.preimage hs_cont
  have hg_cont : Continuous gFun := by
    rw [hq_all.continuous_iff, hcomp_eq]
    exact continuous_sum_dom.mpr ⟨(inlC.comp Φ₁).curry.continuous, (inrC.comp Φ₂).curry.continuous⟩
  let Ψ : C(↥(X'ᶜ) × unitInterval, ↥(X'ᶜ)) := (⟨gFun, hg_cont⟩ : C(↥(X'ᶜ), _)).uncurry
  refine ⟨Ψ, fun m₁ hm₁ h t ↦ ?_, fun m₂ hm₂ h t ↦ ?_⟩
  · have hsub : (⟨ClosedGluing.inl m₁, h⟩ : ↥(X'ᶜ)) = inlC ⟨m₁, hm₁⟩ := rfl
    rw [hsub]; change (gFun (inlC ⟨m₁, hm₁⟩) t).1 = _; rw [hg_inl]; rfl
  · have hsub : (⟨ClosedGluing.inr m₂, h⟩ : ↥(X'ᶜ)) = inrC ⟨m₂, hm₂⟩ := rfl
    rw [hsub]; change (gFun (inrC ⟨m₂, hm₂⟩) t).1 = _; rw [hg_inr]; rfl

private lemma compose_approaching_sdr {M : Type*} [TopologicalSpace M]
    {X K L : Set M} (hLK : L ⊆ K)
    (Φ₁ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)))
    (hΦ₁_zero : ∀ m : ↥(Xᶜ), Φ₁ (m, 0) = m)
    (hΦ₁_one : ∀ m : ↥(Xᶜ), (Φ₁ (m, 1)).1 ∈ K)
    (hΦ₁_fixed : ∀ (m : ↥(Xᶜ)) (t : unitInterval), m.1 ∈ K → Φ₁ (m, t) = m)
    (hΦ₁_appr : ∀ (m : ℕ → ↥(Xᶜ)) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) →
      ∃ y ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ₁ (m (ns k), t (ns k)) : M)) atTop (𝓝 y))
    (Φ₂ : C(↥({m : ↥(Xᶜ) | m.1 ∈ K}) × unitInterval, ↥({m : ↥(Xᶜ) | m.1 ∈ K})))
    (hΦ₂_zero : ∀ k : ↥({m : ↥(Xᶜ) | m.1 ∈ K}), Φ₂ (k, 0) = k)
    (hΦ₂_one : ∀ k : ↥({m : ↥(Xᶜ) | m.1 ∈ K}), (Φ₂ (k, 1)).1.1 ∈ L)
    (hΦ₂_fixed : ∀ (k : ↥({m : ↥(Xᶜ) | m.1 ∈ K})) (t : unitInterval), k.1.1 ∈ L → Φ₂ (k, t) = k)
    (hΦ₂_appr : ∀ (u : ℕ → ↥({m : ↥(Xᶜ) | m.1 ∈ K})) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) →
      ∃ y ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ₂ (u (ns k), t (ns k)) : M)) atTop (𝓝 y)) :
    ∃ Φ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)),
      IsApproachingMap (X ×ˢ (Set.univ : Set unitInterval)) X
        (Φ.comp ((complProdUnivHomeomorph X).symm :
          C(↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(Xᶜ) × unitInterval))) ∧
      (∀ m : ↥(Xᶜ), Φ (m, 0) = m) ∧
      (∀ m : ↥(Xᶜ), (Φ (m, 1)).1 ∈ L) ∧
      (∀ (m : ↥(Xᶜ)) (t : unitInterval), m.1 ∈ L → Φ (m, t) = m) := by
  classical
  let K' : Set ↥(Xᶜ) := {m : ↥(Xᶜ) | m.1 ∈ K}
  let dblI : unitInterval → unitInterval := fun t ↦
    ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  have hdbl_cont : Continuous dblI :=
    ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _
  have hdbl_le : ∀ {t : unitInterval}, (t : ℝ) ≤ 1 / 2 → (dblI t : ℝ) = 2 * (t : ℝ) :=
    fun ht ↦ min_eq_left (by linarith)
  have hdbl_half : dblI ⟨1 / 2, by norm_num, by norm_num⟩ = 1 :=
    Subtype.ext (by simp [dblI])
  let shfI : unitInterval → unitInterval := fun t ↦
    ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  have hshf_cont : Continuous shfI :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const |>.max
      continuous_const).subtype_mk _
  have hshf_ge : ∀ {t : unitInterval}, 1 / 2 ≤ (t : ℝ) → (shfI t : ℝ) = 2 * (t : ℝ) - 1 :=
    fun ht ↦ max_eq_left (by linarith)
  have hshf_half : shfI ⟨1 / 2, by norm_num, by norm_num⟩ = 0 :=
    Subtype.ext (by simp [shfI])
  let term₁ : ↥(Xᶜ) → ↥K' := fun m ↦ ⟨Φ₁ (m, 1), hΦ₁_one m⟩
  have hterm₁_cont : Continuous term₁ :=
    (Φ₁.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  let br₁ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)) :=
    ⟨fun p ↦ Φ₁ (p.1, dblI p.2),
      Φ₁.continuous.comp (continuous_fst.prodMk (hdbl_cont.comp continuous_snd))⟩
  let br₂ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)) :=
    ⟨fun p ↦ (Φ₂ (term₁ p.1, shfI p.2)).1,
      continuous_subtype_val.comp (Φ₂.continuous.comp
        ((hterm₁_cont.comp continuous_fst).prodMk (hshf_cont.comp continuous_snd)))⟩
  let A_cov : Set (↥(Xᶜ) × unitInterval) := {p | (p.2 : ℝ) ≤ 1 / 2}
  let B_cov : Set (↥(Xᶜ) × unitInterval) := {p | 1 / 2 ≤ (p.2 : ℝ)}
  have hA_cl : IsClosed A_cov :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hB_cl : IsClosed B_cov :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hcov : A_cov ∪ B_cov = Set.univ := Set.ext fun p ↦
    ⟨fun _ ↦ trivial, fun _ ↦ (le_total (p.2 : ℝ) (1 / 2)).imp id id⟩
  let Φfun : ↥(Xᶜ) × unitInterval → ↥(Xᶜ) := fun p ↦
    if (p.2 : ℝ) ≤ 1 / 2 then br₁ p else br₂ p
  have hagree : ∀ p : ↥(Xᶜ) × unitInterval, (p.2 : ℝ) = 1 / 2 → br₁ p = br₂ p := fun p hp ↦ by
    have hp_eq : p.2 = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hp
    change Φ₁ (p.1, dblI p.2) = (Φ₂ (term₁ p.1, shfI p.2)).1
    rw [hp_eq, hdbl_half, hshf_half, hΦ₂_zero]
  have hΦ_cont : Continuous Φfun := by
    refine continuous_of_closed_cover_comp hA_cl hB_cl hcov ?_ ?_
    · exact br₁.continuous.continuousOn.congr fun p hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd hp h
    · refine br₂.continuous.continuousOn.congr fun p hp ↦ ?_
      dsimp [Φfun]; split_ifs with hle
      · exact hagree p (le_antisymm hle hp)
      · rfl
  let Φ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)) := ⟨Φfun, hΦ_cont⟩
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]
    intro m t x hx hm
    by_cases hfreq : ∃ᶠ k in atTop, (t k : ℝ) ≤ 1 / 2
    · obtain ⟨ns₁, hns₁, hle⟩ := extraction_of_frequently_atTop hfreq
      have hm₁ : Tendsto (fun k ↦ (m (ns₁ k) : M)) atTop (𝓝 x) :=
        hm.comp hns₁.tendsto_atTop
      obtain ⟨y, hyX, ns₂, hns₂, hlim⟩ :=
        hΦ₁_appr (fun k ↦ m (ns₁ k)) (fun k ↦ dblI (t (ns₁ k))) x hx hm₁
      refine ⟨y, hyX, ns₁ ∘ ns₂, hns₁.comp hns₂, hlim.congr fun j ↦ ?_⟩
      change (Φ₁ (m (ns₁ (ns₂ j)), dblI (t (ns₁ (ns₂ j)))) : M) =
        (Φfun (m (ns₁ (ns₂ j)), t (ns₁ (ns₂ j))) : M)
      dsimp [Φfun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hle (ns₂ j)) h]; rfl
    · have hev : ∀ᶠ k in atTop, ¬ (t k : ℝ) ≤ 1 / 2 := not_frequently.mp hfreq
      obtain ⟨ns₁, hns₁, hgt⟩ := extraction_of_frequently_atTop hev.frequently
      have hm₁ : Tendsto (fun k ↦ (m (ns₁ k) : M)) atTop (𝓝 x) :=
        hm.comp hns₁.tendsto_atTop
      obtain ⟨y₁, hy₁X, ns₂, hns₂, hlim₁⟩ :=
        hΦ₁_appr (fun k ↦ m (ns₁ k)) (fun _ ↦ 1) x hx hm₁
      let u : ℕ → ↥K' := fun j ↦ term₁ (m (ns₁ (ns₂ j)))
      have hu_lim : Tendsto (fun j ↦ (u j : M)) atTop (𝓝 y₁) := hlim₁
      obtain ⟨y₂, hy₂X, ns₃, hns₃, hlim₂⟩ :=
        hΦ₂_appr u (fun j ↦ shfI (t (ns₁ (ns₂ j)))) y₁ hy₁X hu_lim
      refine ⟨y₂, hy₂X, ns₁ ∘ ns₂ ∘ ns₃, hns₁.comp (hns₂.comp hns₃), hlim₂.congr fun r ↦ ?_⟩
      change ((Φ₂ (term₁ (m (ns₁ (ns₂ (ns₃ r)))), shfI (t (ns₁ (ns₂ (ns₃ r)))))).1 : M) =
        (Φfun (m (ns₁ (ns₂ (ns₃ r))), t (ns₁ (ns₂ (ns₃ r)))) : M)
      dsimp [Φfun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hgt (ns₂ (ns₃ r)))]; rfl
  · intro m
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then br₁ (m, 0) else br₂ (m, 0)) = m
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2) h]
    have hd0 : dblI 0 = 0 := Subtype.ext (by simp [dblI])
    change Φ₁ (m, dblI 0) = m; rw [hd0, hΦ₁_zero]
  · intro m
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then br₁ (m, 1) else br₂ (m, 1)).1 ∈ L
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
    have hs1 : shfI 1 = 1 := Subtype.ext (by dsimp [shfI]; norm_num)
    change (Φ₂ (term₁ m, shfI 1)).1.1 ∈ L; rw [hs1]; exact hΦ₂_one (term₁ m)
  · intro m t hmL; change Φfun (m, t) = m
    have hmK : m.1 ∈ K := hLK hmL
    dsimp [Φfun]; split_ifs with hle
    · exact hΦ₁_fixed m (dblI t) hmK
    · have hterm : term₁ m = ⟨m, hmK⟩ := Subtype.ext (hΦ₁_fixed m 1 hmK)
      change (Φ₂ (term₁ m, shfI t)).1 = m
      rw [hterm, hΦ₂_fixed ⟨m, hmK⟩ (shfI t) hmL]

/-! ### 2. Relative Mapping Cylinder Deformation -/

private noncomputable def relCylDeformation {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) (h : C(M, unitInterval)) :
    C(ScaledRelativeCylinder f h × unitInterval, ScaledRelativeCylinder f h) :=
  ⟨fun p ↦ ScaledRelativeCylinder.retractFromCylinder f h
      (MetrizableCylinder.deformation f (p.1.toCylinder, p.2)),
    (ScaledRelativeCylinder.retractFromCylinder f h).continuous.comp
      ((MetrizableCylinder.deformation f).continuous.comp
        ((ScaledRelativeCylinder.isEmbedding_toCylinder.continuous.comp
          continuous_fst).prodMk continuous_snd))⟩

private lemma relCylDeformation_zero {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) (h : C(M, unitInterval))
    (z : ScaledRelativeCylinder f h) :
    relCylDeformation f h (z, 0) = z := by
  dsimp [relCylDeformation]
  rw [MetrizableCylinder.deformation_zero,
    ScaledRelativeCylinder.retractFromCylinder_toCylinder]

private lemma relCylDeformation_one_mem {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) (h : C(M, unitInterval))
    (z : ScaledRelativeCylinder f h) :
    relCylDeformation f h (z, 1) ∈
      Set.range (ScaledRelativeCylinder.mkBase (f := f) (h := h)) := by
  dsimp [relCylDeformation]
  rw [MetrizableCylinder.deformation_one, ScaledRelativeCylinder.retractFromCylinder_mkBase]
  exact ⟨MetrizableCylinder.proj f z.toCylinder, rfl⟩

private lemma relCylDeformation_mkBase {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) (h : C(M, unitInterval))
    (n : N) (t : unitInterval) :
    relCylDeformation f h (ScaledRelativeCylinder.mkBase n, t) =
      ScaledRelativeCylinder.mkBase n := by
  dsimp [relCylDeformation]
  rw [ScaledRelativeCylinder.toCylinder_mkBase, MetrizableCylinder.deformation_mkBase,
    ScaledRelativeCylinder.retractFromCylinder_mkBase]

private lemma relCylDeformation_preimage_image_mkBase {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) {X : Set M} {Y : Set N} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) (hpre : f ⁻¹' Y = X) :
    relCylDeformation f h ⁻¹'
      (ScaledRelativeCylinder.mkBase (f := f) (h := h) '' Y) =
      (ScaledRelativeCylinder.mkBase (f := f) (h := h) '' Y) ×ˢ
        (Set.univ : Set unitInterval) := by
  ext ⟨z, t⟩; simp only [mem_preimage, mem_prod, mem_univ, and_true]
  constructor
  · rintro ⟨y, hy, heq⟩
    have heq' : ScaledRelativeCylinder.retractFromCylinder f h
        (MetrizableCylinder.deformation f (z.toCylinder, t)) =
        ScaledRelativeCylinder.mkBase y := heq.symm
    induction hz : z using ScaledRelativeCylinder.ind with
    | base n =>
      rw [hz, ScaledRelativeCylinder.toCylinder_mkBase, MetrizableCylinder.deformation_mkBase,
        ScaledRelativeCylinder.retractFromCylinder_mkBase,
        ScaledRelativeCylinder.mkBase_inj] at heq'
      subst heq'
      exact ⟨n, hy, rfl⟩
    | cyl m s hs =>
      exfalso
      rw [hz] at heq'
      have hmem : MetrizableCylinder.deformation f
          ((ScaledRelativeCylinder.mkCyl (f := f) (h := h) s hs).toCylinder, t) ∈
          relativeMetrizableCylinderSet f h := by
        rw [ScaledRelativeCylinder.toCylinder_mkCyl, MetrizableCylinder.deformation_mkCyl,
          mkPair_mem_relativeMetrizableCylinderSet_iff]
        exact le_trans (mul_le_of_le_one_left (mem_Ioc.mp s.2).1.le (σ t).2.2) hs
      have hcyl_eq : (ScaledRelativeCylinder.retractFromCylinder f h
          (MetrizableCylinder.deformation f
            ((ScaledRelativeCylinder.mkCyl (f := f) (h := h) s hs).toCylinder, t))).toCylinder =
          MetrizableCylinder.mkPair m
            (σ t * ⟨s.1, (mem_Ioc.mp s.2).1.le, (mem_Ioc.mp s.2).2⟩) := by
        rw [ScaledRelativeCylinder.toCylinder_retractFromCylinder,
          ScaledRelativeCylinder.cylinderDeformation_fixed hmem 1,
          ScaledRelativeCylinder.toCylinder_mkCyl, MetrizableCylinder.deformation_mkCyl]
      have hproj := congrArg (MetrizableCylinder.proj f)
        (hcyl_eq.symm.trans (congrArg ScaledRelativeCylinder.toCylinder heq'))
      rw [MetrizableCylinder.proj_mkPair, ScaledRelativeCylinder.toCylinder_mkBase,
        MetrizableCylinder.proj_mkBase] at hproj
      have hmX : m ∈ X := by
        rw [← hpre]; change f m ∈ Y; rw [hproj]; exact hy
      have hm_not : m ∉ X := (hh.pos_iff m).mp (lt_of_lt_of_le (mem_Ioc.mp s.2).1 hs)
      exact hm_not hmX
  · rintro ⟨y, hy, rfl⟩
    rw [relCylDeformation_mkBase]
    exact ⟨y, hy, rfl⟩

/-! ### 3. Lemma 3.7 and Corollary 3.8 (Ambient AR Replacement) -/

/-- Lemma 3.7 (`fdr_AR_change`): given a closed embedding `i : C(A, X)` with FDR-witness
`w : FdrWitness i` and any ambient AR embedding `E' : AmbientArEmbedding A` (with ambient AR
`L' = E'.ambient` containing `A` as a closed deformation-negligible subset), there exist an
FDR-witness `w' : FdrWitness i` and a homeomorphism `eSub : E'.ambient ≃ₜ ↥w'.subAr` identifying
`E'.incl` with the inclusion of `A` into `w'.subAr ⊆ w'.ambient`. -/
theorem fdr_ar_change {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] {i : C(A, X)}
    (hi : Topology.IsClosedEmbedding i) (w : FdrWitness i) (E' : AmbientArEmbedding A) :
    ∃ (w' : FdrWitness i) (eSub : E'.ambient ≃ₜ ↥w'.subAr),
      ∀ a : A, (eSub (E'.incl a) : w'.ambient) = w'.inclX (i a) := by
  let : MetrizableSpace E'.ambient := E'.isAr.metrizableSpace
  obtain ⟨idBar, hpre, hid⟩ := (w.embA hi).exists_idBar E'
  let A_L : Set ↥w.subAr := Set.range w.inclA
  have hpre_AL : idBar ⁻¹' Set.range E'.incl = A_L := by rw [hpre, w.embA_incl hi]
  have hA_closed : IsClosed A_L := (w.isClosedEmbedding_inclA hi).isClosed_range
  let eA : A ≃ₜ ↥A_L := (w.isClosedEmbedding_inclA hi).isEmbedding.toHomeomorph
  have hdom_eq : A_L.domRestrict idBar = E'.incl ∘ eA.symm := by
    ext x
    obtain ⟨a, rfl⟩ := eA.surjective x
    simp only [domRestrict_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact hid a
  have hdom_ce : Topology.IsClosedEmbedding (A_L.domRestrict idBar) := by
    rw [hdom_eq]; exact E'.isClosedEmbedding_incl.comp eA.symm.isClosedEmbedding
  have hf_proper : IsProperMap (A_L.domRestrict idBar) := hdom_ce.isProperMap
  have hinj : Set.InjOn idBar A_L := fun x hx y hy hxy ↦
    congrArg Subtype.val (hdom_ce.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  let hScale := canonicalScale idBar hA_closed hf_proper
  let hhScale := isCoerciveScale_canonicalScale idBar hA_closed hf_proper
  let R := ScaledRelativeCylinder idBar hScale
  have hR_ar : IsAbsoluteRetractForMetrizable R :=
    (RelativeMetrizableCylinder.isAbsoluteRetractForMetrizable w.isAr_subAr E'.isAr idBar
      hA_closed hf_proper).of_homeomorph (RelativeMetrizableCylinder.homeomorphScaled hhScale)
  let i₁ : C(↥w.subAr, w.ambient) := ⟨Subtype.val, continuous_subtype_val⟩
  let i₂ : C(↥w.subAr, R) := ScaledRelativeCylinder.inclDom idBar hScale
  have hi₁ : Topology.IsClosedEmbedding i₁ := w.isClosed_subAr.isClosedEmbedding_subtypeVal
  have hi₂ : Topology.IsClosedEmbedding i₂ :=
    ScaledRelativeCylinder.isClosedEmbedding_inclDom hhScale hinj
  let M' := ClosedGluing i₁ i₂
  let : MetrizableSpace M' := ClosedGluing.metrizableSpace hi₁ hi₂
  have hM'_ar : IsAbsoluteRetractForMetrizable M' :=
    ClosedGluing.isAbsoluteRetractForMetrizable hi₁ hi₂ w.isAr_subAr w.isAr hR_ar
  have hinj_inl := ClosedGluing.inl_injective hi₁.injective hi₂.injective
  have hinj_inr := ClosedGluing.inr_injective hi₁.injective hi₂.injective
  let inclX' : C(X, M') := ⟨fun x ↦ ClosedGluing.inl (w.inclX x),
    ClosedGluing.continuous_inl.comp w.inclX.continuous⟩
  have hiX' : Topology.IsClosedEmbedding inclX' :=
    (ClosedGluing.isClosedEmbedding_inl hi₁ hi₂).comp w.isClosedEmbedding_inclX
  let X' : Set M' := Set.range inclX'
  have hX'_eq : X' = ClosedGluing.inl '' Set.range w.inclX := by
    ext z; simp [X', inclX']
  have hX'_iff : ∀ z : M', z ∈ X' ↔ z ∈ ClosedGluing.inl '' Set.range w.inclX :=
    fun z ↦ by rw [hX'_eq]
  let A_R : Set R :=
    ScaledRelativeCylinder.mkBase (f := idBar) (h := hScale) '' Set.range E'.incl
  have hA_R_closed : IsClosed A_R :=
    ScaledRelativeCylinder.isClosedEmbedding_mkBase.isClosedMap _
      E'.isClosedEmbedding_incl.isClosed_range
  have hpre_R : ∀ r : R, (ClosedGluing.inr r : M') ∈ ClosedGluing.inl '' Set.range w.inclX ↔
      r ∈ A_R := fun r ↦ by
    simp only [mem_image, ClosedGluing.inl_eq_inr_iff hi₁.injective hi₂.injective]
    constructor
    · rintro ⟨_, hlX, l, rfl, rfl⟩
      have hlA : l ∈ A_L := by
        have hsub := w.subtypeVal_preimage_range_inclX
        have hl_mem : l ∈
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥w.subAr, w.ambient)) ⁻¹'
              Set.range w.inclX := hlX
        rwa [hsub] at hl_mem
      obtain ⟨a, rfl⟩ := hlA
      refine ⟨E'.incl a, ⟨a, rfl⟩, ?_⟩
      rw [← hid a, w.embA_incl hi]
      exact (ScaledRelativeCylinder.inclDom_of_mem hhScale (m := w.inclA a) ⟨a, rfl⟩).symm
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨w.inclX (i a), ⟨i a, rfl⟩, w.inclA a, w.inclA_apply_coe a, ?_⟩
      rw [← hid a, w.embA_incl hi]
      exact ScaledRelativeCylinder.inclDom_of_mem hhScale (m := w.inclA a) ⟨a, rfl⟩
  -- Prove X' is deformation-negligible in M' using Cor. 3.4, Lem. 3.6, Prop. 3.3, and glueHomotopy.
  have hnegX' : IsDeformationNegligible X' := by
    obtain ⟨F, hF0, hFpos, hFL⟩ := w.exists_joint_homotopy
    let F_L : C(↥w.subAr × unitInterval, ↥w.subAr) :=
      ⟨fun p ↦ ⟨F (p.1.1, p.2), hFL p.1 p.2⟩,
        (F.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)).subtype_mk _⟩
    let L_R : Set R := Set.range i₂
    let eL_R : ↥w.subAr ≃ₜ ↥L_R := hi₂.isEmbedding.toHomeomorph
    let G_L : C(↥L_R × unitInterval, ↥L_R) :=
      ⟨fun p ↦ eL_R (F_L (eL_R.symm p.1, p.2)),
        eL_R.continuous.comp (F_L.continuous.comp
          ((eL_R.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩
    have hGL0 : ∀ q : ↥L_R, G_L (q, 0) = q := fun q ↦ by
      dsimp [G_L]
      have h0 : F_L (eL_R.symm q, 0) = eL_R.symm q := Subtype.ext (hF0 (eL_R.symm q).1)
      rw [h0, Homeomorph.apply_symm_apply]
    have hGLpos : ∀ (q : ↥L_R) (t : unitInterval), 0 < (t : ℝ) → (G_L (q, t) : R) ∉ L_R ∩ A_R :=
      fun q t ht ⟨_, hmemA⟩ ↦ by
        have hval : (G_L (q, t) : R) = i₂ (F_L (eL_R.symm q, t)) := rfl
        rw [hval] at hmemA
        have hlA : F_L (eL_R.symm q, t) ∈ A_L := by
          have hpre_i₂ := ScaledRelativeCylinder.inclDom_preimage_image_mkBase hhScale hpre_AL
          have hmem_pre : F_L (eL_R.symm q, t) ∈
              ScaledRelativeCylinder.inclDom idBar hScale ⁻¹' A_R := hmemA
          rwa [hpre_i₂] at hmem_pre
        have hlX : (F_L (eL_R.symm q, t)).1 ∈ Set.range w.inclX := by
          have hsub := w.subtypeVal_preimage_range_inclX
          have hlA' : F_L (eL_R.symm q, t) ∈ Set.range w.inclA := hlA
          rwa [← hsub] at hlA'
        exact hFpos (eL_R.symm q).1 t ht hlX
    have hA_R_neg : IsDeformationNegligible A_R :=
      ScaledRelativeCylinder.isDeformationNegligible_image_mkBase E'.negligible hpre_AL
        hhScale.eq_zero_iff
    obtain ⟨G, hG0, hGpos⟩ := hA_R_neg.exists_homotopy
    obtain ⟨F', hF'0, hF'pos, hF'L⟩ :=
      h_extend_homotopy hR_ar hi₂.isClosed_range G hG0 hGpos G_L hGL0 hGLpos
    let F₁ : C(w.ambient × unitInterval, M') :=
      ⟨fun p ↦ ClosedGluing.inl (F p), ClosedGluing.continuous_inl.comp F.continuous⟩
    let F₂ : C(R × unitInterval, M') :=
      ⟨fun p ↦ ClosedGluing.inr (F' p), ClosedGluing.continuous_inr.comp F'.continuous⟩
    have hagree : ∀ (l : ↥w.subAr) (t : unitInterval), F₁ (i₁ l, t) = F₂ (i₂ l, t) :=
      fun l t ↦ by
        have hq : (⟨i₂ l, ⟨l, rfl⟩⟩ : ↥L_R) = eL_R l := rfl
        have hF'eq := hF'L ⟨i₂ l, ⟨l, rfl⟩⟩ t
        rw [hq] at hF'eq
        have hGLeq : (G_L (eL_R l, t) : R) = i₂ ⟨F (l.1, t), hFL l t⟩ := by
          dsimp [G_L]; rw [Homeomorph.symm_apply_apply]; rfl
        change ClosedGluing.inl (F (l.1, t)) = ClosedGluing.inr (F' (↑(eL_R l), t))
        rw [hF'eq, hGLeq]
        exact ClosedGluing.inl_apply_eq_inr_apply (i₁ := i₁) (i₂ := i₂) ⟨F (l.1, t), hFL l t⟩
    let F'' := glueHomotopy F₁ F₂ hagree
    rw [isDeformationNegligible_iff]
    refine ⟨hiX'.isClosed_range, F'', fun m' ↦ ?_, fun m' t ht hmX' ↦ ?_⟩
    · induction m' using ClosedGluing.ind with
      | h₁ m => rw [glueHomotopy_inl]; exact congrArg ClosedGluing.inl (hF0 m)
      | h₂ r => rw [glueHomotopy_inr]; exact congrArg ClosedGluing.inr (hF'0 r)
    · rw [hX'_eq] at hmX'
      induction m' using ClosedGluing.ind with
      | h₁ m =>
        rw [glueHomotopy_inl] at hmX'
        obtain ⟨_, hx, heq⟩ := hmX'
        exact hFpos m t ht (hinj_inl heq ▸ hx)
      | h₂ r =>
        rw [glueHomotopy_inr] at hmX'
        exact hF'pos r t ht ((hpre_R (F' (r, t))).mp hmX')
  -- Sub-AR subspace L' ⊆ M' homeomorphic to E'.ambient.
  let subAr' : Set M' :=
    Set.range (ClosedGluing.inr ∘ ScaledRelativeCylinder.mkBase (f := idBar) (h := hScale))
  have hsub_ce : Topology.IsClosedEmbedding
      (ClosedGluing.inr ∘ ScaledRelativeCylinder.mkBase (f := idBar) (h := hScale)) :=
    (ClosedGluing.isClosedEmbedding_inr hi₁ hi₂).comp
      ScaledRelativeCylinder.isClosedEmbedding_mkBase
  have hsub_cl : IsClosed subAr' := hsub_ce.isClosed_range
  let eSub : E'.ambient ≃ₜ ↥subAr' := hsub_ce.isEmbedding.toHomeomorph
  have hsub_ar : IsAbsoluteRetractForMetrizable ↥subAr' := E'.isAr.of_homeomorph eSub
  have heSub_incl : ∀ a : A, (eSub (E'.incl a) : M') = inclX' (i a) := fun a ↦ by
    change ClosedGluing.inr (ScaledRelativeCylinder.mkBase (f := idBar) (h := hScale)
      (E'.incl a)) = ClosedGluing.inl (w.inclX (i a))
    rw [← hid a, w.embA_incl hi,
      ← ScaledRelativeCylinder.inclDom_of_mem hhScale (m := w.inclA a) ⟨a, rfl⟩]
    have hcoe : i₁ (w.inclA a) = w.inclX (i a) := w.inclA_apply_coe a
    rw [← hcoe]
    exact (ClosedGluing.inl_apply_eq_inr_apply (i₁ := i₁) (i₂ := i₂) (w.inclA a)).symm
  have hinter : subAr' ∩ Set.range inclX' = Set.range (inclX'.comp i) := by
    ext z; constructor
    · rintro ⟨⟨n, hn_eq⟩, ⟨x, hx⟩⟩
      dsimp only [Function.comp_apply] at hn_eq
      have hnr : (ScaledRelativeCylinder.mkBase (f := idBar) (h := hScale) n) ∈ A_R :=
        (hpre_R _).mp ⟨w.inclX x, ⟨x, rfl⟩, hn_eq.symm ▸ hx⟩
      obtain ⟨_, ⟨a, rfl⟩, heq⟩ := hnr
      have hn : n = E'.incl a := ScaledRelativeCylinder.mkBase_inj.mp heq.symm
      subst hn
      exact ⟨a, (heSub_incl a).symm.trans hn_eq⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨E'.incl a, heSub_incl a⟩, ⟨i a, rfl⟩⟩
  have hnegA' :
      IsDeformationNegligible (Subtype.val ⁻¹' Set.range (inclX'.comp i) : Set ↥subAr') := by
    have himg : eSub '' Set.range E'.incl =
        (Subtype.val ⁻¹' Set.range (inclX'.comp i) : Set ↥subAr') := by
      ext ⟨z, hz⟩; simp only [mem_image, mem_range, mem_preimage]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, heq⟩
        exact ⟨a, (heSub_incl a).symm.trans (congrArg Subtype.val heq)⟩
      · rintro ⟨a, ha⟩
        exact ⟨E'.incl a, ⟨a, rfl⟩, Subtype.ext ((heSub_incl a).trans ha)⟩
    rw [← himg]; exact E'.negligible.of_homeomorph eSub
  -- Construct approaching SDR Φ' of M' \ X' onto subAr' \ X' in two stages.
  have hΦ₁_ex := glueComplementHomotopy hi₁ hi₂ w.isClosedEmbedding_inclX.isClosed_range hpre_R
    w.Phi (ContinuousMap.fst) fun l hm₁ hm₂ t ↦ by
      have hfix := w.Phi_fixed ⟨l.1, hm₁⟩ t l.2
      change (ClosedGluing.inl (w.Phi (⟨l.1, hm₁⟩, t)).1 : M') = ClosedGluing.inr (i₂ l)
      rw [hfix]; exact ClosedGluing.inl_apply_eq_inr_apply l
  obtain ⟨Φ₁_raw, hΦ₁_inl, hΦ₁_inr⟩ := hΦ₁_ex
  let eComplX : ↥(X'ᶜ) ≃ₜ ↥(((ClosedGluing.inl '' Set.range w.inclX : Set M')ᶜ)) :=
    Homeomorph.setCongr (congrArg compl hX'_eq)
  let Φ₁ : C(↥(X'ᶜ) × unitInterval, ↥(X'ᶜ)) :=
    ⟨fun p ↦ eComplX.symm (Φ₁_raw (eComplX p.1, p.2)),
      eComplX.symm.continuous.comp (Φ₁_raw.continuous.comp
        ((eComplX.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  let K : Set M' := Set.range (ClosedGluing.inr : R → M')
  have hK_cl : IsClosed K := (ClosedGluing.isClosedEmbedding_inr hi₁ hi₂).isClosed_range
  have hLK : subAr' ⊆ K := by
    rintro z ⟨n, rfl⟩; exact ⟨_, rfl⟩
  let K' : Set ↥(X'ᶜ) := {m : ↥(X'ᶜ) | m.1 ∈ K}
  let d_R := relCylDeformation idBar hScale
  have hd_R_pre := relCylDeformation_preimage_image_mkBase idBar hhScale hpre_AL
  let d_R_compl : C(↥(A_Rᶜ) × unitInterval, ↥(A_Rᶜ)) :=
    ⟨fun p ↦ ⟨d_R (p.1.1, p.2), fun h ↦ by
        have hp : (p.1.1, p.2) ∈ d_R ⁻¹' A_R := h
        rw [hd_R_pre] at hp; exact p.1.2 hp.1⟩,
      (d_R.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _⟩
  let eInr := (ClosedGluing.isClosedEmbedding_inr hi₁ hi₂).isEmbedding.toHomeomorph
  let eK : ↥(A_Rᶜ) ≃ₜ ↥K' :=
    { toFun := fun r ↦ ⟨⟨ClosedGluing.inr r.1, fun h ↦ r.2 ((hpre_R r.1).mp ((hX'_iff _).mp h))⟩,
        ⟨r.1, rfl⟩⟩
      invFun := fun k ↦ ⟨k.2.choose, fun h ↦ k.1.2 ((hX'_iff _).mpr <| by
        rw [← k.2.choose_spec]; exact (hpre_R _).mpr h)⟩
      left_inv := fun r ↦ Subtype.ext (hinj_inr (⟨r.1, rfl⟩ : ClosedGluing.inr r.1 ∈ K).choose_spec)
      right_inv := fun k ↦ Subtype.ext (Subtype.ext k.2.choose_spec)
      continuous_toFun :=
        ((ClosedGluing.continuous_inr.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := by
        have hinv_eq : (fun k : ↥K' ↦ k.2.choose) =
            eInr.symm ∘ fun k : ↥K' ↦ (⟨k.1.1, k.2⟩ : ↥K) := by
          funext k
          apply hinj_inr
          have h1 : ClosedGluing.inr (eInr.symm ⟨k.1.1, k.2⟩) = k.1.1 :=
            congrArg Subtype.val (eInr.apply_symm_apply ⟨k.1.1, k.2⟩)
          exact k.2.choose_spec.trans h1.symm
        refine Continuous.subtype_mk ?_ _
        rw [hinv_eq]
        exact eInr.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }
  let Φ₂ : C(↥K' × unitInterval, ↥K') :=
    ⟨fun p ↦ eK (d_R_compl (eK.symm p.1, p.2)),
      eK.continuous.comp (d_R_compl.continuous.comp
        ((eK.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  obtain ⟨Φ', hΦ'_appr, hΦ'_zero, hΦ'_one, hΦ'_fixed⟩ := compose_approaching_sdr hLK
    Φ₁
    (fun m ↦ by
      dsimp [Φ₁]; apply eComplX.injective; rw [Homeomorph.apply_symm_apply]
      induction hm_eq : m.1 using ClosedGluing.ind with
      | h₁ m₁ =>
        have hm₁ : m₁ ∈ (Set.range w.inclX)ᶜ :=
          fun h ↦ m.2 ((hX'_iff m.1).mpr ⟨m₁, h, hm_eq.symm⟩)
        apply Subtype.ext
        have hsub : eComplX m =
            ⟨ClosedGluing.inl m₁, fun h ↦ m.2 ((hX'_iff m.1).mpr (hm_eq ▸ h))⟩ :=
          Subtype.ext hm_eq
        rw [hsub, hΦ₁_inl m₁ hm₁ _ 0, w.Phi_zero]
      | h₂ r =>
        have hr : r ∈ A_Rᶜ :=
          fun h ↦ m.2 ((hX'_iff m.1).mpr (hm_eq ▸ (hpre_R r).mpr h))
        apply Subtype.ext
        have hsub : eComplX m =
            ⟨ClosedGluing.inr r, fun h ↦ m.2 ((hX'_iff m.1).mpr (hm_eq ▸ h))⟩ :=
          Subtype.ext hm_eq
        rw [hsub, hΦ₁_inr r hr _ 0, ContinuousMap.fst_apply])
    (fun m ↦ by
      dsimp [Φ₁]
      induction hm_eq : m.1 using ClosedGluing.ind with
      | h₁ m₁ =>
        have hm₁ : m₁ ∈ (Set.range w.inclX)ᶜ :=
          fun h ↦ m.2 ((hX'_iff m.1).mpr ⟨m₁, h, hm_eq.symm⟩)
        have hsub : eComplX m =
            ⟨ClosedGluing.inl m₁, fun h ↦ m.2 ((hX'_iff m.1).mpr (hm_eq ▸ h))⟩ :=
          Subtype.ext hm_eq
        change (Φ₁_raw (eComplX m, 1)).1 ∈ K
        rw [hsub, hΦ₁_inl m₁ hm₁ _ 1]
        exact ⟨i₂ ⟨(w.Phi (⟨m₁, hm₁⟩, 1)).1, w.Phi_one_mem_subAr ⟨m₁, hm₁⟩⟩,
          (ClosedGluing.inl_apply_eq_inr_apply (i₁ := i₁) (i₂ := i₂) _).symm⟩
      | h₂ r =>
        have hr : r ∈ A_Rᶜ :=
          fun h ↦ m.2 ((hX'_iff m.1).mpr (hm_eq ▸ (hpre_R r).mpr h))
        have hsub : eComplX m =
            ⟨ClosedGluing.inr r, fun h ↦ m.2 ((hX'_iff m.1).mpr (hm_eq ▸ h))⟩ :=
          Subtype.ext hm_eq
        change (Φ₁_raw (eComplX m, 1)).1 ∈ K
        rw [hsub, hΦ₁_inr r hr _ 1, ContinuousMap.fst_apply]; exact ⟨r, rfl⟩)
    (fun m t ⟨r, hr⟩ ↦ by
      dsimp [Φ₁]; apply eComplX.injective; rw [Homeomorph.apply_symm_apply]
      have hrr : r ∈ A_Rᶜ :=
        fun h ↦ m.2 ((hX'_iff m.1).mpr (hr ▸ (hpre_R r).mpr h))
      apply Subtype.ext
      have hsub : eComplX m =
          ⟨ClosedGluing.inr r, fun h ↦ m.2 ((hX'_iff m.1).mpr (hr ▸ h))⟩ :=
        Subtype.ext hr.symm
      rw [hsub, hΦ₁_inr r hrr _ t, ContinuousMap.fst_apply])
    (fun m t x' hx' hm ↦ by
      obtain ⟨x, rfl⟩ := hx'
      by_cases hfreq : ∃ᶠ k in atTop, (m k).1 ∈ Set.range (ClosedGluing.inl : w.ambient → M')
      · obtain ⟨ns₁, hns₁, hinl⟩ := extraction_of_frequently_atTop hfreq
        let u : ℕ → ↥((Set.range w.inclX)ᶜ) := fun j ↦
          ⟨(hinl j).choose, fun h ↦
            (m (ns₁ j)).2 ((hX'_iff _).mpr ⟨_, h, (hinl j).choose_spec⟩)⟩
        have hu_lim : Tendsto (fun j ↦ (u j : w.ambient)) atTop (𝓝 (w.inclX x)) := by
          rw [(ClosedGluing.isClosedEmbedding_inl hi₁ hi₂).isEmbedding.tendsto_nhds_iff]
          exact (hm.comp hns₁.tendsto_atTop).congr fun j ↦ (hinl j).choose_spec.symm
        obtain ⟨y, hyX, ns₂, hns₂, hlim⟩ :=
          (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff w.Phi).mp w.approaching_Phi
            u (fun j ↦ t (ns₁ j)) (w.inclX x) ⟨x, rfl⟩ hu_lim
        refine ⟨ClosedGluing.inl y, (hX'_iff _).mpr ⟨y, hyX, rfl⟩, ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
        refine (ClosedGluing.continuous_inl.continuousAt.tendsto.comp hlim).congr fun r ↦ ?_
        have hsub : eComplX (m (ns₁ (ns₂ r))) =
            ⟨ClosedGluing.inl (u (ns₂ r)).1, fun h ↦
              (m (ns₁ (ns₂ r))).2 ((hX'_iff _).mpr ((hinl (ns₂ r)).choose_spec ▸ h))⟩ :=
          Subtype.ext (hinl (ns₂ r)).choose_spec.symm
        change ClosedGluing.inl (w.Phi (u (ns₂ r), t (ns₁ (ns₂ r)))).1 =
          (Φ₁_raw (eComplX (m (ns₁ (ns₂ r))), t (ns₁ (ns₂ r)))).1
        rw [hsub, hΦ₁_inl]
      · have hev : ∀ᶠ k in atTop, ¬ (m k).1 ∈ Set.range (ClosedGluing.inl : w.ambient → M') :=
          not_frequently.mp hfreq
        refine ⟨inclX' x, ⟨x, rfl⟩, id, strictMono_id, hm.congr' (hev.mono fun k hk ↦ ?_)⟩
        have huniv : (m k).1 ∈ Set.range (ClosedGluing.inl : w.ambient → M') ∪
            Set.range (ClosedGluing.inr : R → M') := by
          rw [ClosedGluing.range_inl_union_range_inr]; exact mem_univ _
        obtain ⟨r, hr⟩ := huniv.resolve_left hk
        have hrr : r ∈ A_Rᶜ :=
          fun h ↦ (m k).2 ((hX'_iff _).mpr (hr ▸ (hpre_R r).mpr h))
        have hsub : eComplX (m k) =
            ⟨ClosedGluing.inr r, fun h ↦ (m k).2 ((hX'_iff _).mpr (hr ▸ h))⟩ :=
          Subtype.ext hr.symm
        change (m k).1 = (Φ₁_raw (eComplX (m k), t k)).1
        rw [hsub, hΦ₁_inr r hrr _ (t k), ContinuousMap.fst_apply]; exact hr.symm)
    Φ₂
    (fun k ↦ by
      dsimp [Φ₂]
      have h0 : d_R_compl (eK.symm k, 0) = eK.symm k := Subtype.ext (relCylDeformation_zero _ _ _)
      rw [h0, Homeomorph.apply_symm_apply])
    (fun k ↦ by
      dsimp [Φ₂]
      obtain ⟨n, hn⟩ := relCylDeformation_one_mem idBar hScale (eK.symm k).1
      change ClosedGluing.inr (d_R ((eK.symm k).1, 1)) ∈ subAr'
      rw [← hn]; exact ⟨n, rfl⟩)
    (fun k t ⟨n, hn⟩ ↦ by
      dsimp [Φ₂]
      have hk_eq : (eK.symm k).1 = ScaledRelativeCylinder.mkBase n := by
        apply hinj_inr
        have h1 : ClosedGluing.inr (eK.symm k).1 = k.1.1 :=
          congrArg (fun u : ↥K' ↦ u.1.1) (eK.apply_symm_apply k)
        exact h1.trans hn.symm
      have hd : d_R_compl (eK.symm k, t) = eK.symm k := Subtype.ext <| by
        change d_R ((eK.symm k).1, t) = (eK.symm k).1
        rw [hk_eq]; exact relCylDeformation_mkBase _ _ n t
      rw [hd, Homeomorph.apply_symm_apply])
    (fun u t x' hx' hu ↦ by
      obtain ⟨x, rfl⟩ := hx'
      have hx_inr : inclX' x ∈ K :=
        hK_cl.mem_of_tendsto hu (Eventually.of_forall fun j ↦ (u j).2)
      obtain ⟨r₀, hr₀⟩ := hx_inr
      have hr₀A : r₀ ∈ A_R := (hpre_R r₀).mp ((hX'_iff _).mp (hr₀ ▸ ⟨x, rfl⟩))
      have huR : Tendsto (fun j ↦ (eK.symm (u j)).1) atTop (𝓝 r₀) := by
        rw [(ClosedGluing.isClosedEmbedding_inr hi₁ hi₂).isEmbedding.tendsto_nhds_iff, hr₀]
        refine hu.congr fun j ↦ ?_
        exact (congrArg (fun v : ↥K' ↦ v.1.1) (eK.apply_symm_apply (u j))).symm
      have happr_R : IsApproachingMap (A_R ×ˢ (Set.univ : Set unitInterval)) A_R
          (d_R_compl.comp ((complProdUnivHomeomorph A_R).symm :
            C(↥((A_R ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(A_Rᶜ) × unitInterval))) :=
        isApproachingMap_of_ambient_extension d_R
          (fun q ↦ by
            change d_R q.1 = d_R ((((complProdUnivHomeomorph A_R).symm q).1 : R),
              ((complProdUnivHomeomorph A_R).symm q).2)
            rw [complProdUnivHomeomorph_symm_apply_fst_coe, complProdUnivHomeomorph_symm_apply_snd])
          (fun p hp ↦ by
            have hmem : p ∈ d_R ⁻¹' A_R := hd_R_pre.symm ▸ hp
            exact hmem)
      obtain ⟨yR, hyR, ns, hns, hlimR⟩ :=
        (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff d_R_compl).mp happr_R
          (fun j ↦ eK.symm (u j)) t r₀ hr₀A huR
      refine ⟨ClosedGluing.inr yR, (hX'_iff _).mpr ((hpre_R yR).mpr hyR), ns, hns, ?_⟩
      exact ClosedGluing.continuous_inr.continuousAt.tendsto.comp hlimR)
  exact ⟨⟨M', hM'_ar, inclX', hiX', hnegX', subAr', hsub_cl, hsub_ar, hinter, hnegA',
    Φ', hΦ'_appr, hΦ'_zero, hΦ'_one, hΦ'_fixed⟩, eSub, heSub_incl⟩

/-- Corollary 3.8 (`fdr_AR_property`): if every metrizable space `B` admits an
`AmbientArEmbedding B` satisfying a homeomorphism-invariant property `P`, then every FDR-embedding
`i : C(A, X)` admits an `FdrWitness i` whose induced `AmbientArEmbedding A`
(`w'.embA hi.isClosedEmbedding`) satisfies `P`. -/
theorem fdr_ar_property {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] {i : C(A, X)}
    (hi : IsFdrEmbedding i)
    (P : ∀ {B : Type u} [TopologicalSpace B], AmbientArEmbedding B → Prop)
    (hP_homeo : ∀ {B : Type u} [TopologicalSpace B] {E₁ E₂ : AmbientArEmbedding B}
      (e : E₁.ambient ≃ₜ E₂.ambient), (∀ b : B, e (E₁.incl b) = E₂.incl b) → P E₁ → P E₂)
    (hP_exists : ∃ E' : AmbientArEmbedding A, P E') :
    ∃ w' : FdrWitness i, P (w'.embA hi.isClosedEmbedding) := by
  obtain ⟨hce, ⟨w⟩⟩ := (isFdrEmbedding_iff i).mp hi
  obtain ⟨E', hPE'⟩ := hP_exists
  obtain ⟨w', eSub, heSub⟩ := fdr_ar_change hce w E'
  exact ⟨w', hP_homeo eSub (fun a ↦ Subtype.ext ((heSub a).trans (w'.inclA_apply_coe a).symm))
    hPE'⟩

/-- Corollary 3.8 (`fdr_AR_property`, additive deformation-negligible specialization): every
FDR-embedding `i : C(A, X)` with metrizable `A` admits an `FdrWitness i` in which `A` is
additively deformation-negligible in the sub-AR `w'.subAr`. -/
theorem exists_fdrWitness_additive_sub {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [MetrizableSpace A] {i : C(A, X)} (hi : IsFdrEmbedding i) :
    ∃ w' : FdrWitness i,
      IsAdditiveDeformationNegligible
        (Subtype.val ⁻¹' Set.range (w'.inclX.comp i) : Set ↥w'.subAr) := by
  obtain ⟨w', hadd⟩ := fdr_ar_property hi
    (fun E ↦ IsAdditiveDeformationNegligible (Set.range E.incl))
    (fun {B} _ {E₁ E₂} e he hE ↦ by
      have himg : e '' Set.range E₁.incl = Set.range E₂.incl := by
        ext z; simp only [mem_image, mem_range]
        exact ⟨fun ⟨_, ⟨b, rfl⟩, h⟩ ↦ ⟨b, (he b).symm.trans h⟩,
          fun ⟨b, hb⟩ ↦ ⟨E₁.incl b, ⟨b, rfl⟩, (he b).trans hb⟩⟩
      rw [← himg]; exact hE.of_homeomorph e)
    (AmbientArEmbedding.exists_additive A)
  rw [w'.embA_incl, w'.range_inclA] at hadd
  exact ⟨w', hadd⟩

/-! ### 4. Proposition 3.10 (Identities, Homeomorphisms, and Composition of FDR-Embeddings) -/

/-- Proposition 3.10 (`fdr_closed`, identity part): every identity map on a metrizable space is an
FDR-embedding. -/
theorem isFdrEmbedding_id (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    IsFdrEmbedding (ContinuousMap.id X) := by
  obtain ⟨E⟩ := AmbientArEmbedding.exists X
  let subAr : Set E.ambient := Set.univ
  let eSub : E.ambient ≃ₜ ↥subAr := (Homeomorph.Set.univ E.ambient).symm
  have hinter : subAr ∩ Set.range E.incl = Set.range (E.incl.comp (ContinuousMap.id X)) := by
    rw [univ_inter]; rfl
  have hnegA : IsDeformationNegligible
      (Subtype.val ⁻¹' Set.range (E.incl.comp (ContinuousMap.id X)) : Set ↥subAr) := by
    have himg : eSub '' Set.range E.incl =
        (Subtype.val ⁻¹' Set.range (E.incl.comp (ContinuousMap.id X)) : Set ↥subAr) := by
      ext ⟨z, _⟩; simp only [mem_image, mem_range, mem_preimage, eSub]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨x, congrArg Subtype.val h⟩,
        fun ⟨x, hx⟩ ↦ ⟨E.incl x, ⟨x, rfl⟩, Subtype.ext hx⟩⟩
    rw [← himg]; exact E.negligible.of_homeomorph eSub
  let Phi : C(↥((Set.range E.incl)ᶜ) × unitInterval, ↥((Set.range E.incl)ᶜ)) := ContinuousMap.fst
  have happr : IsApproachingMap ((Set.range E.incl) ×ˢ (Set.univ : Set unitInterval))
      (Set.range E.incl)
      (Phi.comp ((complProdUnivHomeomorph (Set.range E.incl)).symm :
        C(↥(((Set.range E.incl) ×ˢ (Set.univ : Set unitInterval))ᶜ),
          ↥((Set.range E.incl)ᶜ) × unitInterval))) := by
    rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]
    intro m _ x hx hm
    exact ⟨x, hx, id, strictMono_id, hm⟩
  exact (isFdrEmbedding_iff _).mpr ⟨Topology.IsClosedEmbedding.id,
    ⟨⟨E.ambient, E.isAr, E.incl, E.isClosedEmbedding_incl, E.negligible, subAr, isClosed_univ,
      E.isAr.of_homeomorph eSub, hinter, hnegA, Phi, happr,
      fun _ ↦ rfl, fun _ ↦ mem_univ _, fun _ _ _ ↦ rfl⟩⟩⟩

/-- Every homeomorphism between metrizable spaces is an FDR-embedding. -/
theorem IsFdrEmbedding.of_homeomorph {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [MetrizableSpace X] (e : A ≃ₜ X) :
    IsFdrEmbedding (e : C(A, X)) := by
  obtain ⟨E⟩ := AmbientArEmbedding.exists X
  let subAr : Set E.ambient := Set.univ
  let eSub : E.ambient ≃ₜ ↥subAr := (Homeomorph.Set.univ E.ambient).symm
  have hcomp_rg : Set.range (E.incl.comp (e : C(A, X))) = Set.range E.incl := by
    ext z; simp only [mem_range, ContinuousMap.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨x, hx⟩ ↦ ⟨e.symm x, by simpa using hx⟩⟩
  have hinter : subAr ∩ Set.range E.incl = Set.range (E.incl.comp (e : C(A, X))) := by
    rw [univ_inter, hcomp_rg]
  have hnegA : IsDeformationNegligible
      (Subtype.val ⁻¹' Set.range (E.incl.comp (e : C(A, X))) : Set ↥subAr) := by
    have himg : eSub '' Set.range E.incl =
        (Subtype.val ⁻¹' Set.range (E.incl.comp (e : C(A, X))) : Set ↥subAr) := by
      rw [hcomp_rg]
      ext ⟨z, _⟩; simp only [mem_image, mem_range, mem_preimage, eSub]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨x, congrArg Subtype.val h⟩,
        fun ⟨x, hx⟩ ↦ ⟨E.incl x, ⟨x, rfl⟩, Subtype.ext hx⟩⟩
    rw [← himg]; exact E.negligible.of_homeomorph eSub
  let Phi : C(↥((Set.range E.incl)ᶜ) × unitInterval, ↥((Set.range E.incl)ᶜ)) := ContinuousMap.fst
  have happr : IsApproachingMap ((Set.range E.incl) ×ˢ (Set.univ : Set unitInterval))
      (Set.range E.incl)
      (Phi.comp ((complProdUnivHomeomorph (Set.range E.incl)).symm :
        C(↥(((Set.range E.incl) ×ˢ (Set.univ : Set unitInterval))ᶜ),
          ↥((Set.range E.incl)ᶜ) × unitInterval))) := by
    rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]
    intro m _ x hx hm
    exact ⟨x, hx, id, strictMono_id, hm⟩
  exact (isFdrEmbedding_iff _).mpr ⟨e.isClosedEmbedding,
    ⟨⟨E.ambient, E.isAr, E.incl, E.isClosedEmbedding_incl, E.negligible, subAr, isClosed_univ,
      E.isAr.of_homeomorph eSub, hinter, hnegA, Phi, happr,
      fun _ ↦ rfl, fun _ ↦ mem_univ _, fun _ _ _ ↦ rfl⟩⟩⟩

/-- Proposition 3.10 (`fdr_closed`, composition part): if `i : C(X, Y)` and `j : C(Y, Z)` are
FDR-embeddings, then so is `j.comp i : C(X, Z)`. -/
theorem IsFdrEmbedding.comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {i : C(X, Y)} {j : C(Y, Z)}
    (hi : IsFdrEmbedding i) (hj : IsFdrEmbedding j) :
    IsFdrEmbedding (j.comp i) := by
  obtain ⟨hi_ce, ⟨w₁⟩⟩ := (isFdrEmbedding_iff i).mp hi
  obtain ⟨hj_ce, ⟨w₂⟩⟩ := (isFdrEmbedding_iff j).mp hj
  obtain ⟨w₂', eN, heN⟩ := fdr_ar_change hj_ce w₂ w₁.embX
  let L'' := w₂'.ambient
  let inclZ'' := w₂'.inclX
  let N_sub : Set L'' := w₂'.subAr
  let embN : C(w₁.ambient, L'') :=
    ⟨fun n ↦ (eN n).1, continuous_subtype_val.comp eN.continuous⟩
  have hembN_ce : Topology.IsClosedEmbedding embN :=
    w₂'.isClosed_subAr.isClosedEmbedding_subtypeVal.comp eN.isClosedEmbedding
  let eEmbN := hembN_ce.isEmbedding.toHomeomorph
  let M_sub : Set L'' := embN '' w₁.subAr
  have hM_cl : IsClosed M_sub := hembN_ce.isClosedMap w₁.subAr w₁.isClosed_subAr
  let eM : ↥w₁.subAr ≃ₜ ↥M_sub :=
    { toFun := fun m ↦ ⟨embN m.1, ⟨m.1, m.2, rfl⟩⟩
      invFun := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
      left_inv := fun m ↦ Subtype.ext (hembN_ce.injective
        (⟨m.1, m.2, rfl⟩ : embN m.1 ∈ M_sub).choose_spec.2)
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec.2
      continuous_toFun := (hembN_ce.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have hinv : (fun z : ↥M_sub ↦ z.2.choose) =
            eEmbN.symm ∘ fun z : ↥M_sub ↦
              (⟨z.1, ⟨z.2.choose, z.2.choose_spec.2⟩⟩ : ↥(Set.range embN)) := by
          ext z
          apply hembN_ce.injective
          have h1 : embN (eEmbN.symm
              ⟨z.1, ⟨z.2.choose, z.2.choose_spec.2⟩⟩) = z.1 :=
            congrArg Subtype.val (eEmbN.apply_symm_apply
              ⟨z.1, ⟨z.2.choose, z.2.choose_spec.2⟩⟩)
          exact z.2.choose_spec.2.trans h1.symm
        refine Continuous.subtype_mk ?_ _
        rw [hinv]
        exact eEmbN.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _) }
  have hM_ar : IsAbsoluteRetractForMetrizable ↥M_sub := w₁.isAr_subAr.of_homeomorph eM
  have hinter : M_sub ∩ Set.range inclZ'' = Set.range (inclZ''.comp (j.comp i)) := by
    ext z; constructor
    · rintro ⟨⟨n, hnM, rfl⟩, ⟨z₀, hz₀⟩⟩
      have hN : embN n ∈ N_sub ∩ Set.range inclZ'' := ⟨(eN n).2, ⟨z₀, hz₀⟩⟩
      rw [w₂'.subAr_inter_range] at hN
      obtain ⟨y, hy⟩ := hN
      have hn_eq : w₁.inclX y = n := hembN_ce.injective ((heN y).trans hy)
      have hn_inter : n ∈ w₁.subAr ∩ Set.range w₁.inclX := ⟨hnM, ⟨y, hn_eq⟩⟩
      rw [w₁.subAr_inter_range] at hn_inter
      obtain ⟨x, hx⟩ := hn_inter
      have hx' : w₁.inclX (i x) = n := hx
      exact ⟨x, (heN (i x)).symm.trans (congrArg embN hx')⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨w₁.inclX (i x), w₁.inclX_comp_mem_subAr x, heN (i x)⟩, ⟨j (i x), rfl⟩⟩
  have hnegA : IsDeformationNegligible
      (Subtype.val ⁻¹' Set.range (inclZ''.comp (j.comp i)) : Set ↥M_sub) := by
    have himg : eM '' (Subtype.val ⁻¹' Set.range (w₁.inclX.comp i) : Set ↥w₁.subAr) =
        (Subtype.val ⁻¹' Set.range (inclZ''.comp (j.comp i)) : Set ↥M_sub) := by
      ext ⟨z, hz⟩; simp only [mem_image, mem_preimage, mem_range]
      constructor
      · rintro ⟨m, ⟨x, hx⟩, hm_eq⟩
        have hx' : w₁.inclX (i x) = m.1 := hx
        exact ⟨x, (heN (i x)).symm.trans ((congrArg embN hx').trans (congrArg Subtype.val hm_eq))⟩
      · rintro ⟨x, hx⟩
        refine ⟨⟨w₁.inclX (i x), w₁.inclX_comp_mem_subAr x⟩, ⟨x, rfl⟩, Subtype.ext ?_⟩
        exact (heN (i x)).trans hx
    rw [← himg]; exact w₁.negA.of_homeomorph eM
  -- Compose w₂'.Phi (deforming L'' \ Z onto N_sub \ Y) with conjugated w₁.Phi.
  let X'' : Set L'' := Set.range inclZ''
  let K' : Set ↥(X''ᶜ) := {u : ↥(X''ᶜ) | u.1 ∈ N_sub}
  have hML : M_sub ⊆ N_sub := by rintro _ ⟨n, _, rfl⟩; exact (eN n).2
  have hembN_pre : ∀ n : w₁.ambient, embN n ∈ X'' ↔ n ∈ Set.range w₁.inclX := fun n ↦ by
    constructor
    · intro h
      have hN : embN n ∈ N_sub ∩ Set.range inclZ'' := ⟨(eN n).2, h⟩
      rw [w₂'.subAr_inter_range] at hN
      obtain ⟨y, hy⟩ := hN
      exact ⟨y, hembN_ce.injective ((heN y).trans hy)⟩
    · rintro ⟨y, rfl⟩; exact ⟨j y, (heN y).symm⟩
  let eK' : ↥((Set.range w₁.inclX)ᶜ) ≃ₜ ↥K' :=
    { toFun := fun n ↦ ⟨⟨embN n.1, fun h ↦ n.2 ((hembN_pre n.1).mp h)⟩, (eN n.1).2⟩
      invFun := fun u ↦ ⟨eN.symm ⟨u.1.1, u.2⟩, fun h ↦ u.1.2 <| by
        have h1 : embN (eN.symm ⟨u.1.1, u.2⟩) = u.1.1 :=
          congrArg Subtype.val (eN.apply_symm_apply ⟨u.1.1, u.2⟩)
        rw [← h1]
        exact (hembN_pre _).mpr h⟩
      left_inv := fun n ↦ Subtype.ext <| by
        apply eN.injective; rw [eN.apply_symm_apply]; rfl
      right_inv := fun u ↦ by
        have h1 : embN (eN.symm ⟨u.1.1, u.2⟩) = u.1.1 :=
          congrArg Subtype.val (eN.apply_symm_apply ⟨u.1.1, u.2⟩)
        have h2 : (⟨embN (eN.symm ⟨u.1.1, u.2⟩), fun h ↦ u.1.2 (by rwa [h1] at h)⟩ : ↥(X''ᶜ)) =
            u.1 := Subtype.ext h1
        exact Subtype.ext h2
      continuous_toFun :=
        ((hembN_ce.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        (eN.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) _ }
  let Φ₂ : C(↥K' × unitInterval, ↥K') :=
    ⟨fun p ↦ eK' (w₁.Phi (eK'.symm p.1, p.2)),
      eK'.continuous.comp (w₁.Phi.continuous.comp
        ((eK'.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  obtain ⟨Φ_comp, happr_comp, hzero_comp, hone_comp, hfixed_comp⟩ := compose_approaching_sdr
    hML w₂'.Phi w₂'.Phi_zero w₂'.Phi_one_mem_subAr w₂'.Phi_fixed
    ((isApproachingMap_comp_complProdUnivHomeomorph_symm_iff w₂'.Phi).mp w₂'.approaching_Phi)
    Φ₂
    (fun u ↦ by dsimp [Φ₂]; rw [w₁.Phi_zero, eK'.apply_symm_apply])
    (fun u ↦ by
      dsimp [Φ₂]; change embN (w₁.Phi (eK'.symm u, 1)).1 ∈ M_sub
      exact ⟨(w₁.Phi (eK'.symm u, 1)).1, w₁.Phi_one_mem_subAr (eK'.symm u), rfl⟩)
    (fun u t ⟨n, hnL, hn_eq⟩ ↦ by
      dsimp [Φ₂]
      have hsub : (eK'.symm u).1 ∈ w₁.subAr := by
        have heq_n : (eK'.symm u).1 = n := hembN_ce.injective <| by
          have h1 : embN (eK'.symm u).1 = u.1.1 :=
            congrArg (fun v : ↥K' ↦ v.1.1) (eK'.apply_symm_apply u)
          exact h1.trans hn_eq.symm
        exact heq_n.symm ▸ hnL
      rw [w₁.Phi_fixed (eK'.symm u) t hsub, eK'.apply_symm_apply])
    (fun u t z'' hz'' hu ↦ by
      obtain ⟨z₀, rfl⟩ := hz''
      have hz_N : inclZ'' z₀ ∈ N_sub ∩ Set.range inclZ'' := by
        refine ⟨w₂'.isClosed_subAr.mem_of_tendsto hu (Eventually.of_forall fun k ↦ (u k).2),
          ⟨z₀, rfl⟩⟩
      rw [w₂'.subAr_inter_range] at hz_N
      obtain ⟨y, hy⟩ := hz_N
      dsimp only [ContinuousMap.comp_apply] at hy
      have hu_w₁ : Tendsto (fun k ↦ (eK'.symm (u k)).1) atTop (𝓝 (w₁.inclX y)) := by
        rw [hembN_ce.isEmbedding.tendsto_nhds_iff]
        have hlim : Tendsto (fun k ↦ embN (eK'.symm (u k)).1) atTop (𝓝 (inclZ'' z₀)) :=
          hu.congr fun k ↦ (congrArg (fun v : ↥K' ↦ v.1.1) (eK'.apply_symm_apply (u k))).symm
        rwa [← hy, ← heN y] at hlim
      obtain ⟨y₁, hy₁, ns, hns, hlim₁⟩ :=
        (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff w₁.Phi).mp w₁.approaching_Phi
          (fun k ↦ eK'.symm (u k)) t (w₁.inclX y) ⟨y, rfl⟩ hu_w₁
      obtain ⟨y', rfl⟩ := hy₁
      refine ⟨inclZ'' (j y'), ⟨j y', rfl⟩, ns, hns, ?_⟩
      have hlim_emb := hembN_ce.continuous.continuousAt.tendsto.comp hlim₁
      rwa [show embN (w₁.inclX y') = inclZ'' (j y') from heN y'] at hlim_emb)
  exact (isFdrEmbedding_iff _).mpr ⟨hj_ce.comp hi_ce,
    ⟨⟨L'', w₂'.isAr, inclZ'', w₂'.isClosedEmbedding_inclX, w₂'.negX, M_sub, hM_cl, hM_ar,
      hinter, hnegA, Φ_comp, happr_comp, hzero_comp, hone_comp, hfixed_comp⟩⟩⟩

end

end Papers.arxiv_2311_11624
