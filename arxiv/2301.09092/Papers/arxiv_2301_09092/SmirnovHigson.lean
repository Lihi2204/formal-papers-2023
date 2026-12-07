module
/- Copyright (c) 2026 Google DeepMind.
   Released under Apache 2.0 license (see LICENSE).
   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahab Kalantari, "A concept for
   resemblance in large scale geometry", arXiv:2301.09092v1, https://arxiv.org/abs/2301.09092.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2301_09092.Preliminaries
public import Papers.arxiv_2301_09092.AsymptoticResemblance

/-!
# Smirnov Compactification, AS.R Proximity, and the Higson Homeomorphism

This module formalizes the Smirnov compactification of Efremovič proximity spaces and the
identification of the Higson compactification of an asymptotically normal proper coarse space with
the Smirnov compactification of its induced asymptotic-resemblance proximity, following §2.1–2.2 of
Shahab Kalantari, *"A concept for resemblance in large scale geometry"* (`arXiv:2301.09092v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09092.SmirnovCompactification`, `Papers.arxiv_2301_09092.smirnovRel`,
  `Papers.arxiv_2301_09092.smirnovEfremovicProximity`,
  `Papers.arxiv_2301_09092.smirnovUnit`: the Smirnov compactification $(\mathfrak{X}, \delta^*)$
  of an Efremovič proximity space $(X, \delta)$, its compact Hausdorff topology, point-cluster
  embedding, absorption law `mem_closure_image_smirnovUnit_iff`, Hausdorff compactification
  theorem `isHausdorffCompactification_smirnovUnit`, and open-range characterization
  `isOpen_range_smirnovUnit_iff_locallyCompactSpace` with counterexample
  `not_isOpen_range_smirnovUnit_ratUnitInterval`.
- `Papers.arxiv_2301_09092.asrProximityRel`, `Papers.arxiv_2301_09092.asrProximity`,
  `Papers.arxiv_2301_09092.isSeparatedProximity_asrProximity`,
  `Papers.arxiv_2301_09092.toTopologicalSpace_asrProximity_eq`,
  `Papers.arxiv_2301_09092.le_topologicalCoarseSpace_smirnovUnit_asrProximity`,
  `Papers.arxiv_2301_09092.finFourTwoCompCoarse`,
  `Papers.arxiv_2301_09092.not_union_iff_asrProximityRel_finFourTwoCompCoarse`,
  `Papers.arxiv_2301_09092.not_isSeparatedProximity_asrProximity_indiscreteBool`: the separated
  topology-compatible Efremovič proximity $\delta$ on an asymptotically normal, connected, proper,
  compatible Hausdorff normal coarse space, whose topological coarse structure dominates the
  ambient coarse structure, together with sharpness counterexamples without coarse connectedness or
  Hausdorff separation.
- `Papers.arxiv_2301_09092.higson_closure_inter_nonempty_iff_asrProximity`,
  `Papers.arxiv_2301_09092.higsonHomeomorphSmirnov`,
  `Papers.arxiv_2301_09092.smirnovHomeomorphHigson`: homeomorphism between the Higson
  compactification of $X$ and the Smirnov compactification of $(X, \delta)$, together with corona
  and closure characterizations for downstream examples.

## Source correspondence

- `main.tex`, Section 2.1 (§2.1, line 87):
  `SmirnovCompactification`, `smirnovRel`, `smirnovEfremovicProximity`,
  `isSeparatedProximity_smirnovEfremovicProximity`, `instT2SpaceSmirnovCompactification`,
  `instCompactSpaceSmirnovCompactification`, `smirnovUnit`,
  `mem_closure_image_smirnovUnit_iff`, `isHausdorffCompactification_smirnovUnit`,
  `isOpen_range_smirnovUnit`, `isOpen_range_smirnovUnit_iff_locallyCompactSpace`,
  `not_isOpen_range_smirnovUnit_ratUnitInterval`.
- `main.tex`, Definition 2.10 (§2.2, lines 128–132) and
  Kalantari–Honari `[me]` §5: `asrProximityRel`, `asrProximity`,
  `isSeparatedProximity_asrProximity`, `toTopologicalSpace_asrProximity_eq`,
  `le_topologicalCoarseSpace_smirnovUnit_asrProximity`, `finFourTwoCompCoarse`,
  `not_union_iff_asrProximityRel_finFourTwoCompCoarse`,
  `not_isSeparatedProximity_asrProximity_indiscreteBool`,
  `higson_closure_inter_nonempty_iff_asrProximity`, `higsonHomeomorphSmirnov`,
  `smirnovHomeomorphHigson`.
-/

public section

namespace Papers.arxiv_2301_09092

open Set Filter Function Topology BoundedContinuousFunction
open scoped SetRel Topology BoundedContinuousFunction

universe u

/-! ### 1. Smirnov compactification of an Efremovič proximity space -/

section SmirnovCompactification

/-- The **Smirnov compactification** $\mathfrak{X}$ of an Efremovič proximity space $(X, \delta)$,
consisting of all proximity clusters in $(X, \delta)$. -/
@[expose] def SmirnovCompactification {X : Type u} (δ : EfremovicProximity X) : Type u :=
  {𝒞 : Set (Set X) // IsProximityCluster δ 𝒞}

theorem smirnovCompactification_def {X : Type u} (δ : EfremovicProximity X) :
    SmirnovCompactification δ = {𝒞 : Set (Set X) // IsProximityCluster δ 𝒞} := rfl

namespace SmirnovCompactification

variable {X : Type u} {δ : EfremovicProximity X}

/-- Underlying subset family of a cluster in `SmirnovCompactification δ`. -/
@[expose] def val (𝒞 : SmirnovCompactification δ) : Set (Set X) := Subtype.val 𝒞

/-- Coercion viewing a point of `SmirnovCompactification δ` as its underlying subset family. -/
instance instCoeOut : CoeOut (SmirnovCompactification δ) (Set (Set X)) := ⟨val⟩

/-- Extensionality for points of `SmirnovCompactification δ`. -/
@[ext] theorem ext {𝒞₁ 𝒞₂ : SmirnovCompactification δ} (h : 𝒞₁.1 = 𝒞₂.1) : 𝒞₁ = 𝒞₂ :=
  Subtype.ext h

/-- Every point of `SmirnovCompactification δ` is a proximity cluster in $(X, \delta)$. -/
theorem isProximityCluster (𝒞 : SmirnovCompactification δ) : IsProximityCluster δ 𝒞.1 := 𝒞.2

/-- Equality between the coercion `(𝒞 : Set (Set X))` and `𝒞.1`. -/
theorem coe_eq_val (𝒞 : SmirnovCompactification δ) : (𝒞 : Set (Set X)) = 𝒞.1 := rfl

end SmirnovCompactification

/-- The Smirnov proximity relation $\mathfrak{A} \delta^* \mathfrak{B}$ on subsets of
`SmirnovCompactification δ`, holding when any subsets $A$ common to all clusters in $\mathfrak{A}$
and $B$ common to all clusters in $\mathfrak{B}$ satisfy $A \delta B$. -/
@[expose] def smirnovRel {X : Type u} (δ : EfremovicProximity X)
    (𝔄 𝔅 : Set (SmirnovCompactification δ)) : Prop :=
  ∀ ⦃A B : Set X⦄, (∀ 𝒞 ∈ 𝔄, A ∈ 𝒞.1) → (∀ 𝒞 ∈ 𝔅, B ∈ 𝒞.1) → δ.Rel A B

theorem smirnovRel_def {X : Type u} (δ : EfremovicProximity X)
    (𝔄 𝔅 : Set (SmirnovCompactification δ)) :
    smirnovRel δ 𝔄 𝔅 =
      (∀ ⦃A B : Set X⦄, (∀ 𝒞 ∈ 𝔄, A ∈ 𝒞.1) → (∀ 𝒞 ∈ 𝔅, B ∈ 𝒞.1) → δ.Rel A B) := rfl

@[simp, grind =] theorem smirnovRel_iff {X : Type u} {δ : EfremovicProximity X}
    {𝔄 𝔅 : Set (SmirnovCompactification δ)} :
    smirnovRel δ 𝔄 𝔅 ↔
      ∀ ⦃A B : Set X⦄, (∀ 𝒞 ∈ 𝔄, A ∈ 𝒞.1) → (∀ 𝒞 ∈ 𝔅, B ∈ 𝒞.1) → δ.Rel A B := Iff.rfl

private lemma compl_mem_of_notMem {X : Type u} {δ : EfremovicProximity X}
    {𝒞 : SmirnovCompactification δ} {E : Set X} (hE : E ∉ 𝒞.1) : Eᶜ ∈ 𝒞.1 := by
  have huniv : E ∪ Eᶜ ∈ 𝒞.1 := by rw [union_compl_self]; exact 𝒞.2.univ_mem
  exact ((𝒞.2.union_iff E Eᶜ).mp huniv).resolve_left hE

private lemma compl_sdiff_mem_of_not_rel {X : Type u} {δ : EfremovicProximity X}
    {A₁ A₂ E₁ E₂ : Set X} {𝒞 : SmirnovCompactification δ}
    (hA₁ : A₁ ∈ 𝒞.1) (hA₂ : A₂ ∈ 𝒞.1) (h₁ : ¬ δ.Rel A₁ E₁) (h₂ : ¬ δ.Rel A₂ E₂) :
    E₁ᶜ \ E₂ ∈ 𝒞.1 := by
  have hE₁ : E₁ ∉ 𝒞.1 := fun hmem ↦ h₁ (𝒞.2.rel hA₁ hmem)
  have hE₂ : E₂ ∉ 𝒞.1 := fun hmem ↦ h₂ (𝒞.2.rel hA₂ hmem)
  have hun : (E₁ᶜ \ E₂) ∪ E₂ ∈ 𝒞.1 := by
    rw [sdiff_union_self]; exact 𝒞.2.mono (compl_mem_of_notMem hE₁) subset_union_left
  exact ((𝒞.2.union_iff (E₁ᶜ \ E₂) E₂).mp hun).resolve_right hE₂

/-- The canonical **Smirnov Efremovič proximity** $\delta^*$ on `SmirnovCompactification δ`. -/
@[expose] def smirnovEfremovicProximity {X : Type u} (δ : EfremovicProximity X) :
    EfremovicProximity (SmirnovCompactification δ) where
  Rel := smirnovRel δ
  symm' := fun _ _ h _ _ hA hB ↦ δ.symm (h hB hA)
  union_iff' := fun 𝔄 𝔅₁ 𝔅₂ ↦ by
    refine ⟨fun hun ↦ ?_, fun hor _ _ hA hB ↦ hor.elim
      (fun h₁ ↦ h₁ hA fun 𝒞 h𝒞 ↦ hB 𝒞 (Or.inl h𝒞))
      (fun h₂ ↦ h₂ hA fun 𝒞 h𝒞 ↦ hB 𝒞 (Or.inr h𝒞))⟩
    by_contra! hnot; rcases hnot with ⟨h₁, h₂⟩
    rw [smirnovRel_iff] at h₁ h₂; push Not at h₁ h₂
    rcases h₁ with ⟨A₁, B₁, hA₁, hB₁, hnot₁⟩; rcases h₂ with ⟨A₂, B₂, hA₂, hB₂, hnot₂⟩
    obtain ⟨E₁, hA₁E₁, hE₁cB₁⟩ := δ.exists_split hnot₁
    obtain ⟨E₂, hA₂E₂, hE₂cB₂⟩ := δ.exists_split hnot₂
    have hdiff_mem : ∀ 𝒞 ∈ 𝔄, E₁ᶜ \ E₂ ∈ 𝒞.1 := fun 𝒞 h𝒞 ↦
      compl_sdiff_mem_of_not_rel (hA₁ 𝒞 h𝒞) (hA₂ 𝒞 h𝒞) hA₁E₁ hA₂E₂
    have hun_mem : ∀ 𝒞 ∈ 𝔅₁ ∪ 𝔅₂, B₁ ∪ B₂ ∈ 𝒞.1 := fun 𝒞 h𝒞 ↦
      h𝒞.elim (fun h ↦ 𝒞.2.mono (hB₁ 𝒞 h) subset_union_left)
        (fun h ↦ 𝒞.2.mono (hB₂ 𝒞 h) subset_union_right)
    rcases δ.union_iff.mp (hun hdiff_mem hun_mem) with hrel₁ | hrel₂
    · exact hE₁cB₁ (hrel₁.mono sdiff_subset Subset.rfl)
    · exact hE₂cB₂ (hrel₂.mono (fun _ hx ↦ hx.2) Subset.rfl)
  nonempty_of_rel' := fun 𝔄 𝔅 h ↦ by
    refine ⟨nonempty_iff_ne_empty.mpr fun h𝔄 ↦ ?_, nonempty_iff_ne_empty.mpr fun h𝔅 ↦ ?_⟩
    · subst h𝔄
      exact δ.empty_left (h (fun _ hc ↦ hc.elim) (fun 𝒞 _ ↦ 𝒞.2.univ_mem))
    · subst h𝔅
      exact δ.empty_right (h (fun 𝒞 _ ↦ 𝒞.2.univ_mem) (fun _ hc ↦ hc.elim))
  rel_of_inter_nonempty' := fun _ _ ⟨𝒞, h𝒞𝔄, h𝒞𝔅⟩ _ _ hA hB ↦ 𝒞.2.rel (hA 𝒞 h𝒞𝔄) (hB 𝒞 h𝒞𝔅)
  exists_sep' := fun 𝔄 𝔅 h ↦ by
    rw [smirnovRel_iff] at h; push Not at h
    rcases h with ⟨A, B, hA, hB, hnot⟩
    obtain ⟨E, hAE, hEcB⟩ := δ.exists_split hnot
    let 𝔇 : Set (SmirnovCompactification δ) := {𝒞 | E ∈ 𝒞.1}
    refine ⟨𝔇ᶜ, 𝔇, ?_, ?_, disjoint_compl_left⟩
    · rw [compl_compl, smirnovRel_iff]; push Not
      exact ⟨A, E, hA, fun _ h𝒞 ↦ h𝒞, hAE⟩
    · rw [smirnovRel_iff]; push Not
      exact ⟨Eᶜ, B, fun _ h𝒞 ↦ compl_mem_of_notMem h𝒞, hB, hEcB⟩

theorem smirnovEfremovicProximity_rel_def {X : Type u} (δ : EfremovicProximity X) :
    (smirnovEfremovicProximity δ).Rel = smirnovRel δ := rfl

theorem rel_smirnovEfremovicProximity_iff {X : Type u} {δ : EfremovicProximity X}
    {𝔄 𝔅 : Set (SmirnovCompactification δ)} :
    (smirnovEfremovicProximity δ).Rel 𝔄 𝔅 ↔ smirnovRel δ 𝔄 𝔅 := Iff.rfl

/-- Canonical topology on `SmirnovCompactification δ` induced by `smirnovEfremovicProximity δ`. -/
instance instTopologicalSpaceSmirnovCompactification {X : Type u}
    (δ : EfremovicProximity X) : TopologicalSpace (SmirnovCompactification δ) :=
  (smirnovEfremovicProximity δ).toTopologicalSpace

/-- The Smirnov proximity `smirnovEfremovicProximity δ` is always separated. -/
theorem isSeparatedProximity_smirnovEfremovicProximity {X : Type u} (δ : EfremovicProximity X) :
    IsSeparatedProximity (smirnovEfremovicProximity δ) := by
  intro 𝒞₁ 𝒞₂ hrel
  rw [rel_smirnovEfremovicProximity_iff, smirnovRel_iff] at hrel
  have hsub : 𝒞₂.1 ⊆ 𝒞₁.1 := fun B hB ↦ 𝒞₁.2.mem_of_forall_rel fun A hA ↦
    δ.symm (hrel (fun _ h ↦ (mem_singleton_iff.mp h) ▸ hA)
      (fun _ h ↦ (mem_singleton_iff.mp h) ▸ hB))
  exact SmirnovCompactification.ext (𝒞₂.2.eq_of_subset 𝒞₁.2 hsub).symm

/-- Every separated Efremovič proximity induces a Hausdorff ($T_2$) topology. -/
theorem t2Space_toTopologicalSpace_of_isSeparatedProximity {Y : Type*} {δ : EfremovicProximity Y}
    (hsep : IsSeparatedProximity δ) : @T2Space Y δ.toTopologicalSpace := by
  let _ : TopologicalSpace Y := δ.toTopologicalSpace
  refine t2Space_iff_disjoint_nhds.mpr fun {x y} hne ↦ ?_
  have hnot : ¬ δ.Rel {x} {y} := fun h ↦ hne (hsep h)
  obtain ⟨C, D, hxC, hDy, hCD⟩ := δ.exists_sep hnot
  have hCx : δ.IsNhds x C := EfremovicProximity.isNhds_iff.mpr hxC
  have hDy' : δ.IsNhds y D := EfremovicProximity.isNhds_iff.mpr fun h ↦ hDy (δ.symm h)
  exact Filter.disjoint_iff.mpr ⟨C, EfremovicProximity.isNhds_iff_mem_nhds.mp hCx,
    D, EfremovicProximity.isNhds_iff_mem_nhds.mp hDy', hCD⟩

/-- `SmirnovCompactification δ` is a Hausdorff ($T_2$) space. -/
instance instT2SpaceSmirnovCompactification {X : Type u} (δ : EfremovicProximity X) :
    T2Space (SmirnovCompactification δ) :=
  t2Space_toTopologicalSpace_of_isSeparatedProximity
    (isSeparatedProximity_smirnovEfremovicProximity δ)

private def smirnovUltrafilterCluster {X : Type u} (δ : EfremovicProximity X)
    (𝒰 : Ultrafilter (SmirnovCompactification δ)) : Set (Set X) :=
  {A : Set X | ∀ B : Set X, {𝒞 : SmirnovCompactification δ | B ∈ 𝒞.1} ∈ 𝒰 → δ.Rel A B}

private lemma isProximityCluster_smirnovUltrafilterCluster {X : Type u} (δ : EfremovicProximity X)
    (𝒰 : Ultrafilter (SmirnovCompactification δ)) :
    IsProximityCluster δ (smirnovUltrafilterCluster δ 𝒰) := by
  let 𝔓 : Set X → Set (SmirnovCompactification δ) := fun B ↦ {𝒞 | B ∈ 𝒞.1}
  refine ⟨fun A₁ hA₁ A₂ hA₂ ↦ ?_, fun A₁ A₂ ↦ ⟨fun hun ↦ ?_, fun hor B hB ↦ ?_⟩,
    fun A hA B hB ↦ hA B fun C hC ↦ ?_⟩
  · by_contra hnot
    obtain ⟨E, hA₁E, hEcA₂⟩ := δ.exists_split hnot
    rcases 𝒰.mem_or_compl_mem (𝔓 E) with hE | hEc
    · exact hA₁E (hA₁ E hE)
    · have hEc_mem : 𝔓 Eᶜ ∈ 𝒰 := Filter.mem_of_superset hEc fun 𝒞 h𝒞 ↦ compl_mem_of_notMem h𝒞
      exact hEcA₂ (δ.symm (hA₂ Eᶜ hEc_mem))
  · by_contra! hnot; rcases hnot with ⟨h₁, h₂⟩
    change ¬ ∀ B, 𝔓 B ∈ 𝒰 → δ.Rel A₁ B at h₁
    change ¬ ∀ B, 𝔓 B ∈ 𝒰 → δ.Rel A₂ B at h₂
    push Not at h₁ h₂
    rcases h₁ with ⟨B₁, hB₁, hnot₁⟩; rcases h₂ with ⟨B₂, hB₂, hnot₂⟩
    obtain ⟨E₁, hB₁E₁, hE₁cA₁⟩ := δ.exists_split fun h ↦ hnot₁ (δ.symm h)
    obtain ⟨E₂, hB₂E₂, hE₂cA₂⟩ := δ.exists_split fun h ↦ hnot₂ (δ.symm h)
    have hdiff_mem : 𝔓 (E₁ᶜ \ E₂) ∈ 𝒰 :=
      Filter.mem_of_superset (Filter.inter_mem hB₁ hB₂) fun 𝒞 ⟨h₁, h₂⟩ ↦
        compl_sdiff_mem_of_not_rel h₁ h₂ hB₁E₁ hB₂E₂
    rcases δ.union_left_iff.mp (hun (E₁ᶜ \ E₂) hdiff_mem) with hrel₁ | hrel₂
    · exact hE₁cA₁ (δ.symm (hrel₁.mono Subset.rfl sdiff_subset))
    · exact hE₂cA₂ (δ.symm (hrel₂.mono Subset.rfl fun _ hx ↦ hx.2))
  · rw [δ.union_left_iff]
    exact hor.elim (fun h ↦ Or.inl (h B hB)) (fun h ↦ Or.inr (h B hB))
  · obtain ⟨𝒞, h𝒞B, h𝒞C⟩ := Filter.nonempty_of_mem (Filter.inter_mem hB hC)
    exact 𝒞.2.rel h𝒞B h𝒞C

/-- `SmirnovCompactification δ` is a compact topological space. -/
instance instCompactSpaceSmirnovCompactification {X : Type u} (δ : EfremovicProximity X) :
    CompactSpace (SmirnovCompactification δ) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun 𝒰 _ ↦ ?_⟩
  let 𝒞₀ : SmirnovCompactification δ :=
    ⟨smirnovUltrafilterCluster δ 𝒰, isProximityCluster_smirnovUltrafilterCluster δ 𝒰⟩
  refine ⟨𝒞₀, mem_univ 𝒞₀, fun 𝔘 h𝔘 ↦ ?_⟩
  have hnhds : (smirnovEfremovicProximity δ).IsNhds 𝒞₀ 𝔘 :=
    EfremovicProximity.isNhds_iff_mem_nhds.mpr h𝔘
  rw [EfremovicProximity.isNhds_iff, rel_smirnovEfremovicProximity_iff, smirnovRel_iff] at hnhds
  push Not at hnhds
  rcases hnhds with ⟨A, B, hA, hB, hAB⟩
  have hA₀ : A ∈ 𝒞₀.1 := hA 𝒞₀ rfl
  have hB_not : {𝒞 : SmirnovCompactification δ | B ∈ 𝒞.1} ∉ 𝒰 := fun hmem ↦ hAB (hA₀ B hmem)
  have hBc : {𝒞 : SmirnovCompactification δ | B ∈ 𝒞.1}ᶜ ∈ 𝒰 :=
    (𝒰.mem_or_compl_mem _).resolve_left hB_not
  exact Filter.mem_of_superset hBc fun 𝒞 h𝒞 ↦ by_contra fun hnot ↦ h𝒞 (hB 𝒞 hnot)

/-- The canonical map $\sigma : X \to \mathfrak{X}$ sending each point $x \in X$ to its point
cluster $\sigma_x = \{A \subseteq X \mid \{x\} \delta A\}$. -/
@[expose] def smirnovUnit {X : Type u} (δ : EfremovicProximity X) (x : X) :
    SmirnovCompactification δ :=
  ⟨pointCluster δ x, isProximityCluster_pointCluster δ x⟩

theorem smirnovUnit_def {X : Type u} (δ : EfremovicProximity X) (x : X) :
    smirnovUnit δ x = ⟨pointCluster δ x, isProximityCluster_pointCluster δ x⟩ := rfl

/-- Underlying cluster of `smirnovUnit δ x`. -/
theorem val_smirnovUnit {X : Type u} (δ : EfremovicProximity X) (x : X) :
    (smirnovUnit δ x).1 = pointCluster δ x := rfl

@[simp, grind =] theorem mem_smirnovUnit_iff {X : Type u} {δ : EfremovicProximity X}
    {x : X} {A : Set X} : A ∈ (smirnovUnit δ x).1 ↔ δ.Rel {x} A := by
  rw [val_smirnovUnit, mem_pointCluster_iff]

/-- **Fundamental Smirnov absorption law**: a cluster $\mathcal{C} \in \mathfrak{X}$ lies in
the closure of $\sigma(A)$ if and only if $A \in \mathcal{C}$. -/
theorem mem_closure_image_smirnovUnit_iff {X : Type u} {δ : EfremovicProximity X}
    {A : Set X} {𝒞 : SmirnovCompactification δ} :
    𝒞 ∈ closure (smirnovUnit δ '' A) ↔ A ∈ 𝒞.1 := by
  change 𝒞 ∈ @_root_.closure (SmirnovCompactification δ)
    (smirnovEfremovicProximity δ).toTopologicalSpace (smirnovUnit δ '' A) ↔ A ∈ 𝒞.1
  rw [EfremovicProximity.closure_toTopologicalSpace_eq, EfremovicProximity.mem_closure_iff,
    rel_smirnovEfremovicProximity_iff, smirnovRel_iff]
  constructor
  · intro hrel
    refine 𝒞.2.mem_of_forall_rel fun B hB ↦ δ.symm (hrel ?_ ?_)
    · intro 𝒞' h𝒞'; exact (mem_singleton_iff.mp h𝒞') ▸ hB
    · rintro _ ⟨a, ha, rfl⟩
      rw [mem_smirnovUnit_iff]
      exact δ.rel_of_inter_nonempty ⟨a, mem_singleton a, ha⟩
  · intro hA B C hB hC
    have hBC : δ.Rel B A := 𝒞.2.rel (hB 𝒞 rfl) hA
    by_contra hnot
    obtain ⟨E, hBE, hEcC⟩ := δ.exists_split hnot
    have hAE : A ⊆ E := fun a ha ↦ by_contra fun haE ↦
      hEcC ((mem_smirnovUnit_iff.mp (hC (smirnovUnit δ a) ⟨a, ha, rfl⟩)).mono
        (singleton_subset_iff.mpr haE) Subset.rfl)
    exact hBE (hBC.mono Subset.rfl hAE)

/-- `smirnovUnit δ : X → SmirnovCompactification δ` has dense range. -/
theorem denseRange_smirnovUnit {X : Type u} (δ : EfremovicProximity X) :
    DenseRange (smirnovUnit δ) := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun 𝒞 ↦ ?_
  rw [← image_univ, mem_closure_image_smirnovUnit_iff]
  exact 𝒞.2.univ_mem

/-- A cluster $\mathcal{C} \in \mathfrak{X}$ equals the point cluster `smirnovUnit δ x` if and only
if $\{x\} \in \mathcal{C}$. -/
theorem eq_smirnovUnit_iff_singleton_mem {X : Type u} {δ : EfremovicProximity X}
    {𝒞 : SmirnovCompactification δ} {x : X} : 𝒞 = smirnovUnit δ x ↔ {x} ∈ 𝒞.1 := by
  refine ⟨fun h ↦ h ▸ mem_smirnovUnit_iff.mpr
    (δ.rel_of_inter_nonempty ⟨x, mem_singleton x, mem_singleton x⟩), fun hx ↦ ?_⟩
  have hsub : 𝒞.1 ⊆ (smirnovUnit δ x).1 := fun A hA ↦
    mem_smirnovUnit_iff.mpr (𝒞.2.rel hx hA)
  exact SmirnovCompactification.ext (𝒞.2.eq_of_subset (smirnovUnit δ x).2 hsub)

/-- A cluster $\mathcal{C} \in \mathfrak{X}$ lies in the compactification remainder of
`smirnovUnit δ` if and only if $\{x\} \notin \mathcal{C}$ for every $x \in X$. -/
theorem mem_compactificationRemainder_smirnovUnit_iff {X : Type u} {δ : EfremovicProximity X}
    {𝒞 : SmirnovCompactification δ} :
    𝒞 ∈ TopologicalSpace.compactificationRemainder (smirnovUnit δ) ↔ ∀ x : X, {x} ∉ 𝒞.1 := by
  rw [TopologicalSpace.mem_compactificationRemainder_iff, Set.mem_range, not_exists]
  refine forall_congr' fun x ↦ not_congr ?_
  rw [eq_comm, eq_smirnovUnit_iff_singleton_mem]

/-- Distinct clusters in `SmirnovCompactification δ` admit non-proximal members. -/
theorem exists_not_rel_of_ne_smirnov {X : Type u} {δ : EfremovicProximity X}
    {𝒞₁ 𝒞₂ : SmirnovCompactification δ} (hne : 𝒞₁ ≠ 𝒞₂) :
    ∃ A ∈ 𝒞₁.1, ∃ B ∈ 𝒞₂.1, ¬ δ.Rel A B := by
  by_contra! hall
  exact hne (SmirnovCompactification.ext
    (𝒞₁.2.eq_of_subset 𝒞₂.2 fun A hA ↦ 𝒞₂.2.mem_of_forall_rel fun B hB ↦ hall A hA B hB))

/-- `smirnovUnit δ` is continuous from `δ.toTopologicalSpace` into `SmirnovCompactification δ`. -/
theorem continuous_smirnovUnit_toTopologicalSpace {X : Type u} (δ : EfremovicProximity X) :
    @Continuous X (SmirnovCompactification δ) δ.toTopologicalSpace _ (smirnovUnit δ) := by
  let _ : TopologicalSpace X := δ.toTopologicalSpace
  refine continuous_iff_isClosed.mpr fun 𝔉 h𝔉 ↦
    (δ.isClosed_toTopologicalSpace_iff_subset _).mpr fun x hx ↦ ?_
  rw [EfremovicProximity.mem_closure_iff, ← mem_smirnovUnit_iff,
    ← mem_closure_image_smirnovUnit_iff] at hx
  exact h𝔉.closure_subset_iff.mpr (image_preimage_subset (smirnovUnit δ) 𝔉) hx

/-- `smirnovUnit δ` is topologically inducing from `δ.toTopologicalSpace`. -/
theorem isInducing_smirnovUnit_toTopologicalSpace {X : Type u} (δ : EfremovicProximity X) :
    @IsInducing X (SmirnovCompactification δ) δ.toTopologicalSpace _ (smirnovUnit δ) := by
  let _ : TopologicalSpace X := δ.toTopologicalSpace
  refine ⟨?_⟩
  rw [TopologicalSpace.ext_iff]; intro U
  rw [isOpen_induced_iff]
  refine ⟨fun hU ↦ ⟨(closure (smirnovUnit δ '' Uᶜ))ᶜ, isClosed_closure.isOpen_compl, ?_⟩, ?_⟩
  · ext x
    simp only [mem_preimage, mem_compl_iff, mem_closure_image_smirnovUnit_iff,
      mem_smirnovUnit_iff, ← EfremovicProximity.mem_closure_iff,
      ← δ.closure_toTopologicalSpace_eq, hU.isClosed_compl.closure_eq, not_not]
  · rintro ⟨𝔘, h𝔘, rfl⟩
    exact h𝔘.preimage (continuous_smirnovUnit_toTopologicalSpace δ)

/-- When $\delta$ is separated, `smirnovUnit δ : X → SmirnovCompactification δ` is injective. -/
theorem injective_smirnovUnit_of_isSeparatedProximity {X : Type u} {δ : EfremovicProximity X}
    (hsep : IsSeparatedProximity δ) : Function.Injective (smirnovUnit δ) := fun x y hxy ↦ by
  have hy : {y} ∈ (smirnovUnit δ x).1 := by
    rw [hxy, mem_smirnovUnit_iff]
    exact δ.rel_of_inter_nonempty ⟨y, mem_singleton y, mem_singleton y⟩
  exact hsep (mem_smirnovUnit_iff.mp hy)

/-- When $X$ carries the topology induced by a separated Efremovič proximity $\delta$,
`smirnovUnit δ` is a Hausdorff compactification of $X$. -/
theorem isHausdorffCompactification_smirnovUnit {X : Type u} [TopologicalSpace X]
    {δ : EfremovicProximity X} (hτ : ‹TopologicalSpace X› = δ.toTopologicalSpace)
    (hsep : IsSeparatedProximity δ) :
    TopologicalSpace.IsHausdorffCompactification (smirnovUnit δ) := by
  subst hτ
  let _ : TopologicalSpace X := δ.toTopologicalSpace
  exact ⟨inferInstance, inferInstance,
    { toIsInducing := isInducing_smirnovUnit_toTopologicalSpace δ
      dense := denseRange_smirnovUnit δ
      injective := injective_smirnovUnit_of_isSeparatedProximity hsep }⟩

/-- For a separated Efremovič proximity $\delta$ inducing the topology of $X$, the image of
`smirnovUnit δ` is open in `SmirnovCompactification δ` if and only if $X$ is locally compact. -/
theorem isOpen_range_smirnovUnit_iff_locallyCompactSpace {X : Type u} [TopologicalSpace X]
    {δ : EfremovicProximity X} (hτ : ‹TopologicalSpace X› = δ.toTopologicalSpace)
    (hsep : IsSeparatedProximity δ) :
    IsOpen (Set.range (smirnovUnit δ)) ↔ LocallyCompactSpace X :=
  (isHausdorffCompactification_smirnovUnit hτ hsep).isOpen_range_iff_locallyCompactSpace

/-- When $X$ is locally compact with topology induced by a separated Efremovič proximity $\delta$,
the image of `smirnovUnit δ` is open in `SmirnovCompactification δ`. -/
theorem isOpen_range_smirnovUnit {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    {δ : EfremovicProximity X} (hτ : ‹TopologicalSpace X› = δ.toTopologicalSpace)
    (hsep : IsSeparatedProximity δ) : IsOpen (Set.range (smirnovUnit δ)) :=
  (isOpen_range_smirnovUnit_iff_locallyCompactSpace hτ hsep).mpr inferInstance

/-- **Counterexample without local compactness**: on $\mathbb{Q} \cap [0, 1]$
(`TopologicalSpace.RatUnitInterval`), `EfremovicProximity.ofNormalSpace` is a separated proximity
inducing the ambient metric topology, yet `Set.range (smirnovUnit δ)` is not open in
`SmirnovCompactification δ`. -/
theorem not_isOpen_range_smirnovUnit_ratUnitInterval :
    let δ := EfremovicProximity.ofNormalSpace TopologicalSpace.RatUnitInterval
    IsSeparatedProximity δ ∧
      δ.toTopologicalSpace =
        (inferInstance : TopologicalSpace TopologicalSpace.RatUnitInterval) ∧
      ¬ IsOpen (Set.range (smirnovUnit δ)) := by
  let δ := EfremovicProximity.ofNormalSpace TopologicalSpace.RatUnitInterval
  have hsep : IsSeparatedProximity δ := fun x y hxy ↦ by
    rcases EfremovicProximity.rel_ofNormalSpace_iff.mp hxy with ⟨z, hzx, hzy⟩
    rw [closure_singleton] at hzx hzy
    exact (mem_singleton_iff.mp hzx).symm.trans (mem_singleton_iff.mp hzy)
  have hτ : δ.toTopologicalSpace =
      (inferInstance : TopologicalSpace TopologicalSpace.RatUnitInterval) :=
    EfremovicProximity.toTopologicalSpace_ofNormalSpace_of_regularSpace
  refine ⟨hsep, hτ, fun hopen ↦
    TopologicalSpace.not_weaklyLocallyCompactSpace_ratUnitInterval ?_⟩
  have _ : LocallyCompactSpace TopologicalSpace.RatUnitInterval :=
    (isOpen_range_smirnovUnit_iff_locallyCompactSpace hτ.symm hsep).mp hopen
  infer_instance

/-- No subset with compact closure can belong to a cluster in the Smirnov remainder. -/
theorem notMem_of_isCompact_closure_of_notMem_singleton {X : Type u} [TopologicalSpace X]
    {δ : EfremovicProximity X} (hτ : ‹TopologicalSpace X› = δ.toTopologicalSpace)
    (hsep : IsSeparatedProximity δ) {𝒞 : SmirnovCompactification δ}
    (h𝒞 : ∀ x : X, {x} ∉ 𝒞.1) {A : Set X} (hA : IsCompact (closure A)) : A ∉ 𝒞.1 := by
  have hcomp := isHausdorffCompactification_smirnovUnit hτ hsep
  intro hA𝒞
  have hcl_A : 𝒞 ∈ closure (smirnovUnit δ '' A) := mem_closure_image_smirnovUnit_iff.mpr hA𝒞
  have hclosed_K : IsClosed (smirnovUnit δ '' closure A) :=
    (hA.image hcomp.continuous).isClosed
  have hmem_K : 𝒞 ∈ smirnovUnit δ '' closure A :=
    hclosed_K.closure_subset_iff.mpr (image_mono subset_closure) hcl_A
  rcases hmem_K with ⟨x, _, hEq⟩
  exact h𝒞 x (eq_smirnovUnit_iff_singleton_mem.mp hEq.symm)

end SmirnovCompactification

/-! ### 2. Proximity on asymptotically normal proper coarse spaces -/

section ASRProximity

/-- The asymptotic-resemblance proximity relation on a topological coarse space $X$, declaring
$A \delta B$ iff $\overline{A} \cap \overline{B} \neq \emptyset$ or $A$ and $B$ are not
asymptotically disjoint in `asrOfCoarse X`. -/
@[expose] def asrProximityRel (X : Type u) [TopologicalSpace X] [CoarseSpace X]
    (A B : Set X) : Prop :=
  (closure A ∩ closure B).Nonempty ∨ ¬ AreAsymptoticallyDisjoint (asrOfCoarse X) A B

theorem asrProximityRel_def (X : Type u) [TopologicalSpace X] [CoarseSpace X] (A B : Set X) :
    asrProximityRel X A B =
      ((closure A ∩ closure B).Nonempty ∨ ¬ AreAsymptoticallyDisjoint (asrOfCoarse X) A B) := rfl

@[simp, grind =] theorem asrProximityRel_iff {X : Type u} [TopologicalSpace X] [CoarseSpace X]
    {A B : Set X} :
    asrProximityRel X A B ↔
      (closure A ∩ closure B).Nonempty ∨ ¬ AreAsymptoticallyDisjoint (asrOfCoarse X) A B :=
  Iff.rfl

private lemma exists_isOpen_symm_id_subset_isControlled {X : Type*} [TopologicalSpace X]
    [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] :
    ∃ U₀ : SetRel X X, IsOpen U₀ ∧ U₀.IsSymm ∧ SetRel.id ⊆ U₀ ∧ CoarseSpace.IsControlled U₀ := by
  obtain ⟨U₁, hU₁_open, hU₁_id, hU₁_ctrl⟩ :=
    CoarseSpace.IsProperCoarseSpace.exists_isOpen_id_subset (X := X)
  have hU₁_inv_open : IsOpen U₁.inv := hU₁_open.preimage continuous_swap
  refine ⟨U₁ ∩ U₁.inv, hU₁_open.inter hU₁_inv_open, ⟨fun x y ⟨hxy, hyx⟩ ↦ ⟨hyx, hxy⟩⟩,
    fun p hp ↦ ⟨hU₁_id hp, ?_⟩, hU₁_ctrl.mono inter_subset_left⟩
  change (p.2, p.1) ∈ U₁; rw [SetRel.mem_id.mp hp]; exact hU₁_id rfl

private lemma closure_subset_image_of_isOpen_id_subset {X : Type*} [TopologicalSpace X]
    {U₀ : SetRel X X} (hU₀_open : IsOpen U₀) (hU₀_id : SetRel.id ⊆ U₀) (A : Set X) :
    closure A ⊆ U₀.image A := fun x hx ↦ by
  let V : Set X := {y : X | (y, x) ∈ U₀}
  have hV_open : IsOpen V := hU₀_open.preimage (continuous_id.prodMk continuous_const)
  have hxV : x ∈ V := hU₀_id rfl
  obtain ⟨a, haV, haA⟩ := mem_closure_iff.mp hx V hV_open hxV
  exact ⟨a, haA, haV⟩

/-- In a proper topological coarse space, every set $A$ is asymptotically alike to $\overline{A}$
in `asrOfCoarse X`. -/
theorem rel_closure_asrOfCoarse (X : Type*) [TopologicalSpace X] [CoarseSpace X]
    [CoarseSpace.IsProperCoarseSpace X] (A : Set X) : (asrOfCoarse X).Rel A (closure A) := by
  obtain ⟨U₀, hU₀_open, _, hU₀_id, hU₀_ctrl⟩ := exists_isOpen_symm_id_subset_isControlled (X := X)
  rw [asrOfCoarse_rel_iff]
  exact ⟨U₀, hU₀_ctrl, fun a ha ↦ ⟨a, subset_closure ha, hU₀_id rfl⟩,
    closure_subset_image_of_isOpen_id_subset hU₀_open hU₀_id A⟩

/-- In a proper topological coarse space, asymptotic disjointness in `asrOfCoarse X` is invariant
under passing to topological closures. -/
theorem areAsymptoticallyDisjoint_closure_iff (X : Type*) [TopologicalSpace X] [CoarseSpace X]
    [CoarseSpace.IsProperCoarseSpace X] {A B : Set X} :
    AreAsymptoticallyDisjoint (asrOfCoarse X) (closure A) (closure B) ↔
      AreAsymptoticallyDisjoint (asrOfCoarse X) A B := by
  refine ⟨fun h ↦ h.mono subset_closure subset_closure, fun h L₁ L₂ hL₁ hL₂ hub₁ hub₂ hrel ↦ ?_⟩
  obtain ⟨U₀, hU₀_open, hU₀_symm, hU₀_id, hU₀_ctrl⟩ :=
    exists_isOpen_symm_id_subset_isControlled (X := X)
  have thick : ∀ {S L : Set X}, L ⊆ closure S →
      (asrOfCoarse X).Rel L (S ∩ U₀.image L) := fun {S L} hLS ↦ by
    rw [asrOfCoarse_rel_iff]
    refine ⟨U₀, hU₀_ctrl, fun x hx ↦ ?_, inter_subset_right⟩
    obtain ⟨s, hsS, hsx⟩ := closure_subset_image_of_isOpen_id_subset hU₀_open hU₀_id S (hLS hx)
    exact ⟨s, ⟨hsS, x, hx, hU₀_symm.symm s x hsx⟩, hsx⟩
  have h₁ := thick hL₁
  have h₂ := thick hL₂
  exact h inter_subset_left inter_subset_left
    (fun hb ↦ hub₁ (hb.of_rel (AsymptoticResemblance.symm h₁)))
    (fun hb ↦ hub₂ (hb.of_rel (AsymptoticResemblance.symm h₂)))
    (AsymptoticResemblance.trans (AsymptoticResemblance.symm h₁)
      (AsymptoticResemblance.trans hrel h₂))

private lemma isBounded_closure_of_isBounded {X : Type*} [TopologicalSpace X] [CoarseSpace X]
    [CoarseSpace.IsProperCoarseSpace X] {S : Set X} (hS : CoarseSpace.IsBounded S) :
    CoarseSpace.IsBounded (closure S) := by
  obtain ⟨U₀, hU₀_open, _, hU₀_id, hU₀_ctrl⟩ := exists_isOpen_symm_id_subset_isControlled (X := X)
  exact (hS.image_isControlled hU₀_ctrl).mono
    (closure_subset_image_of_isOpen_id_subset hU₀_open hU₀_id S)

/-- The **Efremovič proximity induced by an asymptotically normal proper connected coarse space**
$(X, \mathcal{E})$. -/
@[expose] def asrProximity (X : Type u) [TopologicalSpace X] [NormalSpace X] [CoarseSpace X]
    [CoarseSpace.IsProperCoarseSpace X] [CoarseSpace.IsConnected X]
    (hnorm : IsAsymptoticallyNormal (asrOfCoarse X)) : EfremovicProximity X where
  Rel := asrProximityRel X
  symm' := fun _ _ h ↦ h.elim (fun ⟨x, hxA, hxB⟩ ↦ Or.inl ⟨x, hxB, hxA⟩)
    (fun hdisj ↦ Or.inr fun hba ↦ hdisj hba.symm)
  union_iff' := fun A B C ↦ by
    simp only [asrProximityRel_iff, closure_union, inter_union_distrib_left, union_nonempty]
    constructor
    · rintro ((hAB | hAC) | hnot)
      · exact Or.inl (Or.inl hAB)
      · exact Or.inr (Or.inl hAC)
      · by_cases hB : AreAsymptoticallyDisjoint (asrOfCoarse X) A B
        · by_cases hC : AreAsymptoticallyDisjoint (asrOfCoarse X) A C
          · exact False.elim (hnot (hB.union_right isASRConnected_asrOfCoarse hC))
          · exact Or.inr (Or.inr hC)
        · exact Or.inl (Or.inr hB)
    · rintro ((hAB | hnotB) | (hAC | hnotC))
      · exact Or.inl (Or.inl hAB)
      · exact Or.inr fun hBC ↦ hnotB (hBC.mono Subset.rfl subset_union_left)
      · exact Or.inl (Or.inr hAC)
      · exact Or.inr fun hBC ↦ hnotC (hBC.mono Subset.rfl subset_union_right)
  nonempty_of_rel' := fun A B h ↦ by
    refine ⟨nonempty_iff_ne_empty.mpr fun hA ↦ ?_, nonempty_iff_ne_empty.mpr fun hB ↦ ?_⟩
    · subst hA; rw [asrProximityRel_iff, closure_empty, empty_inter] at h
      rcases h with ⟨x, hx⟩ | hnot
      · exact hx
      · exact hnot (AreAsymptoticallyDisjoint.of_isASRBounded_left (isASRBounded_empty _) B)
    · subst hB; rw [asrProximityRel_iff, closure_empty, inter_empty] at h
      rcases h with ⟨x, hx⟩ | hnot
      · exact hx
      · exact hnot (AreAsymptoticallyDisjoint.of_isASRBounded_right A (isASRBounded_empty _))
  rel_of_inter_nonempty' := fun _ _ ⟨x, hxA, hxB⟩ ↦
    Or.inl ⟨x, subset_closure hxA, subset_closure hxB⟩
  exists_sep' := fun A B h ↦ by
    rw [asrProximityRel_iff] at h; push Not at h
    rcases h with ⟨hdisj_ne, hdisj_as⟩
    have hdisj_cl : Disjoint (closure A) (closure B) :=
      disjoint_iff_inter_eq_empty.mpr hdisj_ne
    have hdisj_as_cl : AreAsymptoticallyDisjoint (asrOfCoarse X) (closure A) (closure B) :=
      (areAsymptoticallyDisjoint_closure_iff X).mpr hdisj_as
    obtain ⟨X₁, X₂, hX_univ, hX₁A, hX₂B⟩ := hnorm hdisj_as_cl
    have hclX₁A : AreAsymptoticallyDisjoint (asrOfCoarse X) (closure X₁) (closure A) :=
      (areAsymptoticallyDisjoint_closure_iff X).mpr
        (hX₁A.mono Subset.rfl subset_closure).symm |>.symm
    have hclX₂B : AreAsymptoticallyDisjoint (asrOfCoarse X) (closure X₂) (closure B) :=
      (areAsymptoticallyDisjoint_closure_iff X).mpr
        (hX₂B.mono Subset.rfl subset_closure).symm |>.symm
    obtain ⟨V_A, V_B, hVA_open, hVB_open, hAVA, hBVB, hV_disj⟩ :=
      normal_separation isClosed_closure isClosed_closure hdisj_cl
    obtain ⟨U₀, hU₀_open, _, hU₀_id, hU₀_ctrl⟩ :=
      exists_isOpen_symm_id_subset_isControlled (X := X)
    have isOpen_img : ∀ S : Set X, IsOpen (U₀.image S) := fun S ↦ by
      have heq : U₀.image S = ⋃ s ∈ S, (fun y : X ↦ (s, y)) ⁻¹' U₀ := by
        ext y; simp [SetRel.mem_image]
      rw [heq]
      exact isOpen_biUnion fun s _ ↦ hU₀_open.preimage (continuous_const.prodMk continuous_id)
    have bdd_of_disj : ∀ {S T : Set X},
        AreAsymptoticallyDisjoint (asrOfCoarse X) S T →
        IsASRBounded (asrOfCoarse X) (T ∩ S) := fun {S T} hST ↦ by
      by_contra hunb
      exact hST inter_subset_right inter_subset_left hunb hunb ((asrOfCoarse X).refl _)
    let K₁ : Set X := closure A ∩ closure X₁
    let W₁ : Set X := V_A ∩ U₀.image K₁
    have hW₁_open : IsOpen W₁ := hVA_open.inter (isOpen_img K₁)
    have hW₁_bdd : IsASRBounded (asrOfCoarse X) (closure W₁) := by
      have hK₁_cbdd : CoarseSpace.IsBounded K₁ :=
        isASRBounded_asrOfCoarse_iff.mp (bdd_of_disj hclX₁A)
      have hW₁_cbdd : CoarseSpace.IsBounded W₁ :=
        (hK₁_cbdd.image_isControlled hU₀_ctrl).mono inter_subset_right
      exact isASRBounded_asrOfCoarse_iff.mpr (isBounded_closure_of_isBounded hW₁_cbdd)
    let M₂ : Set X := closure X₂ ∪ closure W₁
    have hM₂_disj : AreAsymptoticallyDisjoint (asrOfCoarse X) M₂ (closure B) :=
      hclX₂B.union_left isASRConnected_asrOfCoarse
        (AreAsymptoticallyDisjoint.of_isASRBounded_left hW₁_bdd (closure B))
    let K₂ : Set X := closure B ∩ M₂
    let W₂ : Set X := V_B ∩ U₀.image K₂
    have hW₂_open : IsOpen W₂ := hVB_open.inter (isOpen_img K₂)
    have hW₂_bdd : IsASRBounded (asrOfCoarse X) W₂ := by
      have hK₂_cbdd : CoarseSpace.IsBounded K₂ :=
        isASRBounded_asrOfCoarse_iff.mp (bdd_of_disj hM₂_disj)
      have hW₂_cbdd : CoarseSpace.IsBounded W₂ :=
        (hK₂_cbdd.image_isControlled hU₀_ctrl).mono inter_subset_right
      exact isASRBounded_asrOfCoarse_iff.mpr hW₂_cbdd
    let D : Set X := (closure X₁ \ W₁) ∪ W₂
    refine ⟨Dᶜ, D, ?_, ?_, disjoint_compl_left⟩
    · rw [compl_compl, asrProximityRel_iff]; push Not
      refine ⟨disjoint_iff_inter_eq_empty.mp ?_, ?_⟩
      · rw [disjoint_left]; intro x hxA hxD
        rw [closure_union] at hxD
        rcases hxD with hx₁ | hx₂
        · have hsub₁ : closure (closure X₁ \ W₁) ⊆ closure X₁ ∩ W₁ᶜ :=
            closure_minimal Subset.rfl (isClosed_closure.inter hW₁_open.isClosed_compl)
          obtain ⟨hxcl₁, hxW₁⟩ := hsub₁ hx₁
          have hx_img : x ∈ U₀.image K₁ := ⟨x, ⟨hxA, hxcl₁⟩, hU₀_id rfl⟩
          exact hxW₁ ⟨hAVA hxA, hx_img⟩
        · have hsub₂ : closure W₂ ⊆ V_Aᶜ :=
            closure_minimal (inter_subset_left.trans hV_disj.subset_compl_left)
              hVA_open.isClosed_compl
          exact hsub₂ hx₂ (hAVA hxA)
      · exact ((hclX₁A.symm.mono subset_closure Subset.rfl).union_right
          isASRConnected_asrOfCoarse
          (AreAsymptoticallyDisjoint.of_isASRBounded_right A hW₂_bdd)).mono
          Subset.rfl (union_subset_union_left W₂ sdiff_subset)
    · rw [asrProximityRel_iff]; push Not
      have hDc_sub : Dᶜ ⊆ M₂ \ W₂ := fun x hx ↦ ⟨?_, fun hx₂ ↦ hx (Or.inr hx₂)⟩
      · have hM₂_closed : IsClosed M₂ := isClosed_closure.union isClosed_closure
        have hsub : closure Dᶜ ⊆ M₂ ∩ W₂ᶜ :=
          closure_minimal hDc_sub (hM₂_closed.inter hW₂_open.isClosed_compl)
        refine ⟨disjoint_iff_inter_eq_empty.mp ?_,
          (hM₂_disj.mono Subset.rfl subset_closure).mono
            (hDc_sub.trans sdiff_subset) Subset.rfl⟩
        rw [disjoint_left]; intro x hxD hxB
        obtain ⟨hxM₂, hxW₂⟩ := hsub hxD
        exact hxW₂ ⟨hBVB hxB, ⟨x, ⟨hxB, hxM₂⟩, hU₀_id rfl⟩⟩
      · by_cases hcl₁ : x ∈ closure X₁
        · have hxW₁ : x ∈ W₁ := by_contra fun hnot ↦ hx (Or.inl ⟨hcl₁, hnot⟩)
          exact Or.inr (subset_closure hxW₁)
        · have hxX₁ : x ∉ X₁ := fun hx₁ ↦ hcl₁ (subset_closure hx₁)
          have hxX₂ : x ∈ X₂ := ((eq_univ_iff_forall.mp hX_univ) x).resolve_left hxX₁
          exact Or.inl (subset_closure hxX₂)

theorem rel_asrProximity_iff (X : Type u) [TopologicalSpace X] [NormalSpace X] [CoarseSpace X]
    [CoarseSpace.IsProperCoarseSpace X] [CoarseSpace.IsConnected X]
    (hnorm : IsAsymptoticallyNormal (asrOfCoarse X)) {A B : Set X} :
    (asrProximity X hnorm).Rel A B ↔ asrProximityRel X A B := Iff.rfl

private lemma inf_cobounded_neBot_of_unbounded {X : Type*} [CoarseSpace X]
    [CoarseSpace.IsConnected X] {L : Set X} (hub : ¬ IsASRBounded (asrOfCoarse X) L) :
    (CoarseSpace.cobounded X ⊓ 𝓟 L).NeBot :=
  Filter.inf_principal_neBot_iff.mpr fun S hS ↦ by
    by_contra hempty
    have hL_sub : L ⊆ Sᶜ := fun x hx hxS ↦ hempty ⟨x, hxS, hx⟩
    exact hub (isASRBounded_asrOfCoarse_iff.mpr ((CoarseSpace.mem_cobounded_iff.mp hS).mono hL_sub))

section ASRProximityHausdorff

variable (X : Type u) [TopologicalSpace X] [T2Space X] [NormalSpace X] [CoarseSpace X]
  [CoarseSpace.IsProperCoarseSpace X] [CoarseSpace.IsConnected X]
  (hnorm : IsAsymptoticallyNormal (asrOfCoarse X))

/-- Under `[T2Space X]`, `asrProximity X hnorm` is a separated Efremovič proximity. -/
theorem isSeparatedProximity_asrProximity : IsSeparatedProximity (asrProximity X hnorm) := by
  intro x y hxy
  rw [rel_asrProximity_iff, asrProximityRel_iff] at hxy
  rcases hxy with hne | hnot
  · rw [closure_singleton, closure_singleton] at hne
    rcases hne with ⟨z, rfl, hzy⟩
    exact mem_singleton_iff.mp hzy
  · exact False.elim (hnot (AreAsymptoticallyDisjoint.of_isASRBounded_left
      (isASRBounded_singleton _ x) {y}))

/-- Under `[T2Space X]`, the proximity closure of `asrProximity X hnorm` coincides with ambient
topological closure on $X$. -/
theorem closure_asrProximity_eq (A : Set X) :
    (asrProximity X hnorm).closure A = closure A := by
  ext x
  rw [EfremovicProximity.mem_closure_iff, rel_asrProximity_iff, asrProximityRel_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl ⟨x, subset_closure rfl, hx⟩⟩
  rcases h with ⟨y, hyx, hyA⟩ | hnot
  · rw [closure_singleton, mem_singleton_iff] at hyx
    exact hyx ▸ hyA
  · exact False.elim (hnot (AreAsymptoticallyDisjoint.of_isASRBounded_left
      (isASRBounded_singleton _ x) A))

/-- Under `[T2Space X]`, `asrProximity X hnorm` induces the ambient topology on $X$. -/
theorem toTopologicalSpace_asrProximity_eq :
    (asrProximity X hnorm).toTopologicalSpace = ‹TopologicalSpace X› := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [EfremovicProximity.isOpen_toTopologicalSpace_iff, closure_asrProximity_eq,
    closure_eq_iff_isClosed, isClosed_compl_iff]

/-- The Smirnov embedding `smirnovUnit (asrProximity X hnorm)` is a Hausdorff compactification of
$X$. -/
theorem isHausdorffCompactification_smirnovUnit_asrProximity :
    TopologicalSpace.IsHausdorffCompactification (smirnovUnit (asrProximity X hnorm)) :=
  isHausdorffCompactification_smirnovUnit (toTopologicalSpace_asrProximity_eq X hnorm).symm
    (isSeparatedProximity_asrProximity X hnorm)

/-- The image of `smirnovUnit (asrProximity X hnorm)` is open in
`SmirnovCompactification (asrProximity X hnorm)`. -/
theorem isOpen_range_smirnovUnit_asrProximity :
    IsOpen (Set.range (smirnovUnit (asrProximity X hnorm))) :=
  isOpen_range_smirnovUnit (toTopologicalSpace_asrProximity_eq X hnorm).symm
    (isSeparatedProximity_asrProximity X hnorm)

/-- If $\mathcal{U}$ is an ultrafilter on $X$ finer than `CoarseSpace.cobounded X`, then the
induced cluster `ultrafilterProximityCluster (asrProximity X hnorm) 𝒰` contains no singletons. -/
theorem singleton_notMem_ultrafilterProximityCluster_asrProximity {𝒰 : Ultrafilter X}
    (h𝒰 : (𝒰 : Filter X) ≤ CoarseSpace.cobounded X) (x : X) :
    {x} ∉ ultrafilterProximityCluster (asrProximity X hnorm) 𝒰 := by
  intro hmem
  obtain ⟨K, hK_compact, hK_nhds⟩ := exists_compact_mem_nhds x
  have hKc_𝒰 : Kᶜ ∈ 𝒰 := h𝒰 (CoarseSpace.mem_cobounded_iff.mpr
    (by rw [compl_compl]; exact hK_compact.isCoarseBounded))
  have hrel := mem_ultrafilterProximityCluster_iff.mp hmem Kᶜ hKc_𝒰
  rw [rel_asrProximity_iff, asrProximityRel_iff] at hrel
  rcases hrel with ⟨y, hyx, hyKc⟩ | hnot
  · rw [closure_singleton, mem_singleton_iff] at hyx
    subst hyx
    have hsub : closure Kᶜ ⊆ (interior K)ᶜ :=
      closure_minimal (compl_subset_compl.mpr interior_subset) isOpen_interior.isClosed_compl
    exact hsub hyKc (mem_interior_iff_mem_nhds.mpr hK_nhds)
  · exact hnot (AreAsymptoticallyDisjoint.of_isASRBounded_left (isASRBounded_singleton _ x) Kᶜ)

omit [T2Space X] in
private lemma exists_cluster_mem_of_not_areAsymptoticallyDisjoint {A B : Set X}
    (hnot : ¬ AreAsymptoticallyDisjoint (asrOfCoarse X) A B) :
    ∃ 𝒞 : SmirnovCompactification (asrProximity X hnorm), A ∈ 𝒞.1 ∧ B ∈ 𝒞.1 := by
  rw [areAsymptoticallyDisjoint_iff] at hnot; push Not at hnot
  rcases hnot with ⟨L₁, L₂, hL₁A, hL₂B, hub₁, _, hrel⟩
  let ℱ : Filter X := CoarseSpace.cobounded X ⊓ 𝓟 L₁
  have hℱ_ne : ℱ.NeBot := inf_cobounded_neBot_of_unbounded hub₁
  let 𝒰 : Ultrafilter X := Ultrafilter.of ℱ
  have hL₁_𝒰 : L₁ ∈ 𝒰 :=
    Ultrafilter.of_le ℱ (Filter.mem_inf_of_right (mem_principal_self L₁))
  have hcob_𝒰 : (𝒰 : Filter X) ≤ CoarseSpace.cobounded X :=
    (Ultrafilter.of_le ℱ).trans inf_le_left
  let 𝒞 : SmirnovCompactification (asrProximity X hnorm) :=
    ⟨ultrafilterProximityCluster (asrProximity X hnorm) 𝒰,
      isProximityCluster_ultrafilterProximityCluster (asrProximity X hnorm) 𝒰⟩
  refine ⟨𝒞, 𝒞.2.mono (subset_ultrafilterProximityCluster _ 𝒰 hL₁_𝒰) hL₁A,
    𝒞.2.mono ?_ hL₂B⟩
  rw [mem_ultrafilterProximityCluster_iff]; intro S hS
  have hL₁S_unb : ¬ IsASRBounded (asrOfCoarse X) (L₁ ∩ S) := fun hbdd ↦ by
    have hSc : (L₁ ∩ S)ᶜ ∈ 𝒰 :=
      hcob_𝒰 (CoarseSpace.mem_cobounded_iff.mpr
        (by rw [compl_compl]; exact isASRBounded_asrOfCoarse_iff.mp hbdd))
    exact 𝒰.empty_notMem (compl_inter_self (L₁ ∩ S) ▸ Filter.inter_mem hSc
      (Filter.inter_mem hL₁_𝒰 hS))
  obtain ⟨M₂, hM₂L₂, hrelM⟩ :=
    (asrOfCoarse X).exists_subset_rel_of_subset_rel inter_subset_left hrel
  have hM₂_unb : ¬ IsASRBounded (asrOfCoarse X) M₂ := fun hbdd ↦
    hL₁S_unb (hbdd.of_rel (AsymptoticResemblance.symm hrelM))
  exact Or.inr fun hdisj ↦ hdisj hM₂L₂ inter_subset_right hM₂_unb hL₁S_unb
    (AsymptoticResemblance.symm hrelM)

omit [T2Space X] in
/-- Two subsets $A, B \subseteq X$ have intersecting closures in
`SmirnovCompactification (asrProximity X hnorm)` if and only if `asrProximityRel X A B`. -/
theorem smirnov_closure_inter_nonempty_iff_asrProximity {A B : Set X} :
    (closure (smirnovUnit (asrProximity X hnorm) '' A) ∩
      closure (smirnovUnit (asrProximity X hnorm) '' B)).Nonempty ↔ asrProximityRel X A B := by
  constructor
  · rintro ⟨𝒞, h𝒞A, h𝒞B⟩
    rw [mem_closure_image_smirnovUnit_iff] at h𝒞A h𝒞B
    exact (rel_asrProximity_iff X hnorm).mp (𝒞.2.rel h𝒞A h𝒞B)
  · intro hrel
    rcases hrel with ⟨x, hxA, hxB⟩ | hnot
    · refine ⟨smirnovUnit (asrProximity X hnorm) x, ?_, ?_⟩
      · rw [mem_closure_image_smirnovUnit_iff, mem_smirnovUnit_iff, rel_asrProximity_iff]
        exact Or.inl ⟨x, subset_closure rfl, hxA⟩
      · rw [mem_closure_image_smirnovUnit_iff, mem_smirnovUnit_iff, rel_asrProximity_iff]
        exact Or.inl ⟨x, subset_closure rfl, hxB⟩
    · obtain ⟨𝒞, h𝒞A, h𝒞B⟩ := exists_cluster_mem_of_not_areAsymptoticallyDisjoint X hnorm hnot
      exact ⟨𝒞, mem_closure_image_smirnovUnit_iff.mpr h𝒞A,
        mem_closure_image_smirnovUnit_iff.mpr h𝒞B⟩

/-- The ambient coarse structure on $X$ is contained in the topological coarse structure associated
with the Smirnov compactification of `(X, asrProximity X hnorm)`. -/
theorem le_topologicalCoarseSpace_smirnovUnit_asrProximity :
    (inferInstance : CoarseSpace X) ≤
      topologicalCoarseSpace (isHausdorffCompactification_smirnovUnit_asrProximity X hnorm) := by
  let ι := smirnovUnit (asrProximity X hnorm)
  have hι := isHausdorffCompactification_smirnovUnit_asrProximity X hnorm
  rw [CoarseSpace.le_def]; intro E hE
  rw [isControlled_topologicalCoarseSpace_iff hι,
    isTopologicallyControlled_iff_closure_subset hι]
  rintro ⟨w₁, w₂⟩ ⟨hcl, hnot_prod⟩
  by_contra hne
  obtain ⟨f, hfw₁, hfw₂, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hne)
  let G₁ : Set (SmirnovCompactification (asrProximity X hnorm)) := {w | f w < 1 / 3}
  let G₂ : Set (SmirnovCompactification (asrProximity X hnorm)) := {w | 2 / 3 < f w}
  let N₁ : Set (SmirnovCompactification (asrProximity X hnorm)) := {w | f w ≤ 1 / 3}
  let N₂ : Set (SmirnovCompactification (asrProximity X hnorm)) := {w | 2 / 3 ≤ f w}
  have hG₁_open : IsOpen G₁ := isOpen_lt f.continuous continuous_const
  have hG₂_open : IsOpen G₂ := isOpen_lt continuous_const f.continuous
  have hN₁_closed : IsClosed N₁ := isClosed_le f.continuous continuous_const
  have hN₂_closed : IsClosed N₂ := isClosed_le continuous_const f.continuous
  have hw₁_G₁ : w₁ ∈ G₁ := by change f w₁ < 1 / 3; rw [hfw₁ rfl]; norm_num
  have hw₂_G₂ : w₂ ∈ G₂ := by change 2 / 3 < f w₂; rw [hfw₂ rfl]; norm_num
  have hN_disj : Disjoint N₁ N₂ := disjoint_left.mpr fun _ h₁ h₂ ↦ by
    change f _ ≤ 1 / 3 at h₁; change 2 / 3 ≤ f _ at h₂; linarith
  let S₁ : Set X := ι ⁻¹' G₁
  let S₂ : Set X := ι ⁻¹' G₂
  let P : Set (X × X) := E ∩ (S₁ ×ˢ S₂)
  let L₁ : Set X := Prod.fst '' P
  let L₂ : Set X := Prod.snd '' P
  have hcl_P : (w₁, w₂) ∈ closure (Prod.map ι ι '' P) := mem_closure_iff.mpr fun W hW hwW ↦ by
    obtain ⟨_, ⟨⟨hW', ⟨hw₁', hw₂'⟩⟩, ⟨x, y⟩, hxyE, rfl⟩⟩ :=
      mem_closure_iff.mp hcl (W ∩ (G₁ ×ˢ G₂)) (hW.inter (hG₁_open.prod hG₂_open))
        ⟨hwW, hw₁_G₁, hw₂_G₂⟩
    exact ⟨(ι x, ι y), hW', ⟨(x, y), ⟨hxyE, hw₁', hw₂'⟩, rfl⟩⟩
  have unb_of_proj : ∀ {L : Set X}, L = L₁ ∨ L = L₂ → ¬ CoarseSpace.IsBounded L := by
    intro L hL hL_bdd
    have hboth : CoarseSpace.IsBounded L₁ ∧ CoarseSpace.IsBounded L₂ := by
      rcases hL with rfl | rfl
      · refine ⟨hL_bdd, (hL_bdd.image_isControlled hE).mono ?_⟩
        rintro y ⟨⟨x, y⟩, hxyP, rfl⟩; exact ⟨x, ⟨(x, y), hxyP, rfl⟩, hxyP.1⟩
      · refine ⟨(hL_bdd.image_isControlled hE.inv).mono ?_, hL_bdd⟩
        rintro x ⟨⟨x, y⟩, hxyP, rfl⟩; exact ⟨y, ⟨(x, y), hxyP, rfl⟩, hxyP.1⟩
    obtain ⟨K₁, hK₁, hL₁K₁⟩ :=
      CoarseSpace.IsProperCoarseSpace.isBounded_iff_subset_isCompact.mp hboth.1
    obtain ⟨K₂, hK₂, hL₂K₂⟩ :=
      CoarseSpace.IsProperCoarseSpace.isBounded_iff_subset_isCompact.mp hboth.2
    have hK_closed : IsClosed ((ι '' K₁) ×ˢ (ι '' K₂)) :=
      ((hK₁.image hι.continuous).prod (hK₂.image hι.continuous)).isClosed
    have hPK : Prod.map ι ι '' P ⊆ (ι '' K₁) ×ˢ (ι '' K₂) := by
      rintro _ ⟨⟨x, y⟩, hxyP, rfl⟩
      exact ⟨⟨x, hL₁K₁ ⟨(x, y), hxyP, rfl⟩, rfl⟩, ⟨y, hL₂K₂ ⟨(x, y), hxyP, rfl⟩, rfl⟩⟩
    have hmem := hK_closed.closure_subset_iff.mpr hPK hcl_P
    exact hnot_prod ⟨image_subset_range _ _ hmem.1, image_subset_range _ _ hmem.2⟩
  have hrel_L : (asrOfCoarse X).Rel L₁ L₂ := by
    rw [asrOfCoarse_rel_iff]
    refine ⟨E ∪ E.inv, hE.union hE.inv, ?_, ?_⟩
    · rintro _ ⟨⟨x, y⟩, hxyP, rfl⟩
      exact ⟨y, ⟨(x, y), hxyP, rfl⟩, Or.inr hxyP.1⟩
    · rintro _ ⟨⟨x, y⟩, hxyP, rfl⟩
      exact ⟨x, ⟨(x, y), hxyP, rfl⟩, Or.inl hxyP.1⟩
  have hprox : asrProximityRel X S₁ S₂ := Or.inr fun hdisj ↦ hdisj
    (by rintro _ ⟨⟨x, _⟩, hxyP, rfl⟩; exact hxyP.2.1)
    (by rintro _ ⟨⟨_, y⟩, hxyP, rfl⟩; exact hxyP.2.2)
    (fun hb ↦ unb_of_proj (Or.inl rfl) (isASRBounded_asrOfCoarse_iff.mp hb))
    (fun hb ↦ unb_of_proj (Or.inr rfl) (isASRBounded_asrOfCoarse_iff.mp hb))
    hrel_L
  obtain ⟨𝒞, h𝒞₁, h𝒞₂⟩ := (smirnov_closure_inter_nonempty_iff_asrProximity X hnorm).mpr hprox
  have hS₁_N₁ : closure (ι '' S₁) ⊆ N₁ :=
    hN₁_closed.closure_subset_iff.mpr
      ((image_preimage_subset ι G₁).trans fun w (hw : w ∈ G₁) ↦
        show f w ≤ 1 / 3 from le_of_lt hw)
  have hS₂_N₂ : closure (ι '' S₂) ⊆ N₂ :=
    hN₂_closed.closure_subset_iff.mpr
      ((image_preimage_subset ι G₂).trans fun w (hw : w ∈ G₂) ↦
        show 2 / 3 ≤ f w from le_of_lt hw)
  exact disjoint_left.mp hN_disj (hS₁_N₁ h𝒞₁) (hS₂_N₂ h𝒞₂)

end ASRProximityHausdorff

section ASRProximitySharpness

/-- Two-component coarse structure on `Fin 4` separating `{0, 1}` from `{2, 3}`. -/
@[expose, instance_reducible]
def finFourTwoCompCoarse : CoarseSpace (Fin 4) :=
  CoarseSpace.ofIsControlled
    {E : SetRel (Fin 4) (Fin 4) | ∀ p ∈ E, (p.1.val < 2 ↔ p.2.val < 2)}
    (fun _ hp ↦ SetRel.mem_id.mp hp ▸ Iff.rfl)
    (fun _ _ hE hFE _ hp ↦ hE _ (hFE hp))
    (fun _ _ hE hF p hp ↦ hp.elim (hE p) (hF p))
    (fun _ hE _ hp ↦ (hE _ hp).symm)
    (fun _ _ hE hF _ ⟨_, h₁, h₂⟩ ↦ (hE _ h₁).trans (hF _ h₂))

@[simp, grind =] theorem isControlled_finFourTwoCompCoarse_iff {E : SetRel (Fin 4) (Fin 4)} :
    @CoarseSpace.IsControlled (Fin 4) finFourTwoCompCoarse E ↔
      ∀ p ∈ E, (p.1.val < 2 ↔ p.2.val < 2) := Iff.rfl

private lemma isASRBounded_finFourTwoCompCoarse_iff {S : Set (Fin 4)} :
    IsASRBounded (@asrOfCoarse (Fin 4) finFourTwoCompCoarse) S ↔
      (∀ x ∈ S, x.val < 2) ∨ (∀ x ∈ S, 2 ≤ x.val) := by
  let _ : CoarseSpace (Fin 4) := finFourTwoCompCoarse
  constructor
  · rintro (rfl | ⟨y, E, hE, hSy, _⟩)
    · exact Or.inl fun _ hx ↦ hx.elim
    · by_cases hy : y.val < 2
      · refine Or.inl fun x hx ↦ ?_
        obtain ⟨u, hu, hux⟩ := hSy hx
        rw [mem_singleton_iff.mp hu] at hux
        exact ((isControlled_finFourTwoCompCoarse_iff.mp hE (y, x) hux).mp hy)
      · refine Or.inr fun x hx ↦ ?_
        obtain ⟨u, hu, hux⟩ := hSy hx
        rw [mem_singleton_iff.mp hu] at hux
        have hnot : ¬ x.val < 2 :=
          fun hx' ↦ hy ((isControlled_finFourTwoCompCoarse_iff.mp hE (y, x) hux).mpr hx')
        omega
  · intro hor
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · exact isASRBounded_empty _
    · refine Or.inr ⟨s₀, {p : Fin 4 × Fin 4 | p.1.val < 2 ↔ p.2.val < 2},
        isControlled_finFourTwoCompCoarse_iff.mpr fun _ h ↦ h,
        fun s hs ↦ ⟨s₀, mem_singleton s₀, ?_⟩,
        fun u hu ↦ ⟨s₀, hs₀, mem_singleton_iff.mp hu ▸ Iff.rfl⟩⟩
      change s₀.val < 2 ↔ s.val < 2
      rcases hor with hlt | hge
      · exact iff_of_true (hlt s₀ hs₀) (hlt s hs)
      · exact iff_of_false (Nat.not_lt.mpr (hge s₀ hs₀)) (Nat.not_lt.mpr (hge s hs))

/-- **Counterexample to Definition 2.10 without coarse connectedness**: on `Fin 4`
with the discrete topology (`T2Space`, `NormalSpace`) and `finFourTwoCompCoarse`, the coarse
structure is proper and compatible and its induced AS.R is asymptotically normal, yet
`asrProximityRel` violates `A δ (B ∪ C) ↔ A δ B ∨ A δ C` on `A = {0, 2}`, `B = {1}`, `C = {3}`. -/
theorem not_union_iff_asrProximityRel_finFourTwoCompCoarse :
    let _ : CoarseSpace (Fin 4) := finFourTwoCompCoarse
    T2Space (Fin 4) ∧ NormalSpace (Fin 4) ∧ CoarseSpace.IsProperCoarseSpace (Fin 4) ∧
      IsAsymptoticallyNormal (asrOfCoarse (Fin 4)) ∧ ¬ CoarseSpace.IsConnected (Fin 4) ∧
      ∃ A B C : Set (Fin 4),
        asrProximityRel (Fin 4) A (B ∪ C) ∧
          ¬ (asrProximityRel (Fin 4) A B ∨ asrProximityRel (Fin 4) A C) := by
  let _ : CoarseSpace (Fin 4) := finFourTwoCompCoarse
  have hproper : CoarseSpace.IsProperCoarseSpace (Fin 4) :=
    { exists_isOpen_id_subset := ⟨SetRel.id, isOpen_discrete _, Subset.rfl,
        CoarseSpace.isControlled_id⟩
      toBornology_eq_inCompact := Bornology.ext_iff_isBounded.mpr fun S ↦ by
        rw [CoarseSpace.isBounded_toBornology_iff, Bornology.inCompact.isBounded_iff]
        exact ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, subset_univ _⟩,
          fun _ ↦ CoarseSpace.IsBounded.of_finite S.toFinite⟩ }
  have hnorm : IsAsymptoticallyNormal (asrOfCoarse (Fin 4)) := by
    intro A B hdisj
    by_cases hA : IsASRBounded (asrOfCoarse (Fin 4)) A
    · exact ⟨Set.univ, ∅, union_empty _, AreAsymptoticallyDisjoint.of_isASRBounded_right _ hA,
        AreAsymptoticallyDisjoint.of_isASRBounded_left (isASRBounded_empty _) _⟩
    · by_cases hB : IsASRBounded (asrOfCoarse (Fin 4)) B
      · exact ⟨∅, Set.univ, empty_union _,
          AreAsymptoticallyDisjoint.of_isASRBounded_left (isASRBounded_empty _) _,
          AreAsymptoticallyDisjoint.of_isASRBounded_right _ hB⟩
      · exfalso
        have splitUnb : ∀ {S : Set (Fin 4)}, ¬ IsASRBounded (asrOfCoarse (Fin 4)) S →
            (∃ x ∈ S, x.val < 2) ∧ (∃ y ∈ S, 2 ≤ y.val) := fun {S} hS ↦ by
          rw [isASRBounded_finFourTwoCompCoarse_iff] at hS; push Not at hS
          exact ⟨⟨hS.2.choose, hS.2.choose_spec.1, by have := hS.2.choose_spec.2; omega⟩,
            ⟨hS.1.choose, hS.1.choose_spec.1, by have := hS.1.choose_spec.2; omega⟩⟩
        obtain ⟨⟨a₀, ha₀, ha₀'⟩, ⟨a₂, ha₂, ha₂'⟩⟩ := splitUnb hA
        obtain ⟨⟨b₀, hb₀, hb₀'⟩, ⟨b₂, hb₂, hb₂'⟩⟩ := splitUnb hB
        refine hdisj Subset.rfl Subset.rfl hA hB
          ⟨{p : Fin 4 × Fin 4 | p.1.val < 2 ↔ p.2.val < 2},
            isControlled_finFourTwoCompCoarse_iff.mpr fun _ h ↦ h, fun a _ ↦ ?_, fun b _ ↦ ?_⟩
        · by_cases ha : a.val < 2
          · exact ⟨b₀, hb₀, iff_of_true hb₀' ha⟩
          · exact ⟨b₂, hb₂, iff_of_false (Nat.not_lt.mpr hb₂') ha⟩
        · by_cases hb : b.val < 2
          · exact ⟨a₀, ha₀, iff_of_true ha₀' hb⟩
          · exact ⟨a₂, ha₂, iff_of_false (Nat.not_lt.mpr ha₂') hb⟩
  have hnot_conn : ¬ CoarseSpace.IsConnected (Fin 4) := fun hc ↦ by
    have h := isControlled_finFourTwoCompCoarse_iff.mp
      (@CoarseSpace.isControlled_singleton (Fin 4) _ hc (0, 2)) (0, 2) (mem_singleton _)
    have h0 : ((0 : Fin 4) : ℕ) < 2 := by decide
    have h2 : ¬ ((2 : Fin 4) : ℕ) < 2 := by decide
    exact h2 (h.mp h0)
  refine ⟨inferInstance, inferInstance, hproper, hnorm, hnot_conn,
    ({0, 2} : Set (Fin 4)), {1}, {3}, ?_, ?_⟩
  · refine Or.inr fun hdisj ↦ ?_
    have hunbA : ¬ IsASRBounded (asrOfCoarse (Fin 4)) ({0, 2} : Set (Fin 4)) := by
      rw [isASRBounded_finFourTwoCompCoarse_iff]; push Not
      refine ⟨⟨2, Or.inr rfl, by decide⟩, ⟨0, Or.inl rfl, by decide⟩⟩
    have hunbBC : ¬ IsASRBounded (asrOfCoarse (Fin 4)) ({1} ∪ {3} : Set (Fin 4)) := by
      rw [isASRBounded_finFourTwoCompCoarse_iff]; push Not
      refine ⟨⟨3, Or.inr rfl, by decide⟩, ⟨1, Or.inl rfl, by decide⟩⟩
    refine hdisj Subset.rfl Subset.rfl hunbA hunbBC
      ⟨{p : Fin 4 × Fin 4 | p.1.val < 2 ↔ p.2.val < 2},
        isControlled_finFourTwoCompCoarse_iff.mpr fun _ h ↦ h, ?_, ?_⟩
    · rintro a (rfl | ha)
      · exact ⟨1, Or.inl rfl, by decide⟩
      · rw [mem_singleton_iff.mp ha]; exact ⟨3, Or.inr rfl, by decide⟩
    · rintro b (hb | hb)
      · rw [mem_singleton_iff.mp hb]; exact ⟨0, Or.inl rfl, by decide⟩
      · rw [mem_singleton_iff.mp hb]; exact ⟨2, Or.inr rfl, by decide⟩
  · rintro ((⟨x, hxA, hxB⟩ | hdisjB) | (⟨x, hxA, hxC⟩ | hdisjC))
    · rw [IsClosed.closure_eq (isClosed_discrete _)] at hxA
      rw [IsClosed.closure_eq (isClosed_discrete _)] at hxB
      rw [mem_singleton_iff.mp hxB] at hxA; revert hxA; decide
    · exact hdisjB (AreAsymptoticallyDisjoint.of_isASRBounded_right _ (isASRBounded_singleton _ 1))
    · rw [IsClosed.closure_eq (isClosed_discrete _)] at hxA
      rw [IsClosed.closure_eq (isClosed_discrete _)] at hxC
      rw [mem_singleton_iff.mp hxC] at hxA; revert hxA; decide
    · exact hdisjC (AreAsymptoticallyDisjoint.of_isASRBounded_right _ (isASRBounded_singleton _ 3))

/-- **Sharpness of Hausdorff separation (`[T2Space X]`)**: on `Bool` equipped with the
indiscrete topology `⊤` (`NormalSpace`, `CompactSpace`) and the connected proper coarse structure
`⊤`, `asrProximity` is well-defined and asymptotically normal, yet fails `IsSeparatedProximity`. -/
theorem not_isSeparatedProximity_asrProximity_indiscreteBool :
    let _ : CoarseSpace (WithTopology Bool ⊤) := ⊤
    ∃ (hP : CoarseSpace.IsProperCoarseSpace (WithTopology Bool ⊤))
      (hC : CoarseSpace.IsConnected (WithTopology Bool ⊤))
      (hnorm : IsAsymptoticallyNormal (asrOfCoarse (WithTopology Bool ⊤))),
      ¬ IsSeparatedProximity
        (@asrProximity (WithTopology Bool ⊤) _ inferInstance ⊤ hP hC hnorm) := by
  let _ : CoarseSpace (WithTopology Bool ⊤) := ⊤
  have hproper : CoarseSpace.IsProperCoarseSpace (WithTopology Bool ⊤) :=
    { exists_isOpen_id_subset := ⟨Set.univ, isOpen_univ, subset_univ _, trivial⟩
      toBornology_eq_inCompact := Bornology.ext_iff_isBounded.mpr fun S ↦ by
        rw [CoarseSpace.isBounded_toBornology_iff, Bornology.inCompact.isBounded_iff]
        exact ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, subset_univ _⟩,
          fun _ ↦ CoarseSpace.IsBounded.of_finite S.toFinite⟩ }
  have hconn : CoarseSpace.IsConnected (WithTopology Bool ⊤) :=
    CoarseSpace.minConnected_le_iff_isConnected.mp le_top
  have hnorm : IsAsymptoticallyNormal (asrOfCoarse (WithTopology Bool ⊤)) := fun A B _ ↦ by
    have huniv : IsASRBounded (asrOfCoarse (WithTopology Bool ⊤)) Set.univ :=
      isASRBounded_asrOfCoarse_iff.mpr (CoarseSpace.IsBounded.of_finite finite_univ)
    exact ⟨Set.univ, ∅, union_empty _,
      AreAsymptoticallyDisjoint.of_isASRBounded_right _ (huniv.mono (subset_univ A)),
      AreAsymptoticallyDisjoint.of_isASRBounded_left (isASRBounded_empty _) B⟩
  refine ⟨hproper, hconn, hnorm, fun hsep ↦ ?_⟩
  let bf : WithTopology Bool ⊤ := WithTopology.toTopology ⊤ false
  let bt : WithTopology Bool ⊤ := WithTopology.toTopology ⊤ true
  have hcl_f : bt ∈ closure ({bf} : Set (WithTopology Bool ⊤)) :=
    mem_closure_iff.mpr fun W hW hbtW ↦ by
      rw [WithTopology.isOpen_iff, TopologicalSpace.isOpen_top_iff] at hW
      rcases hW with he | hu
      · exfalso; have hmem : true ∈ WithTopology.toTopology ⊤ ⁻¹' W := hbtW
        rw [he] at hmem; exact hmem
      · refine ⟨bf, ?_, rfl⟩
        change false ∈ WithTopology.toTopology ⊤ ⁻¹' W; rw [hu]; trivial
  have hrel : (@asrProximity (WithTopology Bool ⊤) _ inferInstance ⊤ hproper hconn hnorm).Rel
      {bf} {bt} := Or.inl ⟨bt, hcl_f, subset_closure rfl⟩
  have heq : false = true := (WithTopology.toTopology_inj ⊤).mp (hsep hrel)
  cases heq

end ASRProximitySharpness

end ASRProximity

/-! ### 3. Homeomorphism between the Higson and Smirnov compactifications -/

section HigsonSmirnovHomeomorphism

private noncomputable def higsonToSmirnov (X : Type u) [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    [CoarseSpace.IsConnected X] (hnorm : IsAsymptoticallyNormal (asrOfCoarse X)) :
    CoarseSpace.HigsonCompactification X → SmirnovCompactification (asrProximity X hnorm) :=
  Classical.choose
    (existsUnique_continuous_higsonCompactification_lift X
      (isHausdorffCompactification_smirnovUnit_asrProximity X hnorm)
      (le_topologicalCoarseSpace_smirnovUnit_asrProximity X hnorm)).exists

private lemma continuous_higsonToSmirnov (X : Type u) [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    [CoarseSpace.IsConnected X] (hnorm : IsAsymptoticallyNormal (asrOfCoarse X)) :
    Continuous (higsonToSmirnov X hnorm) :=
  (Classical.choose_spec
    (existsUnique_continuous_higsonCompactification_lift X
      (isHausdorffCompactification_smirnovUnit_asrProximity X hnorm)
      (le_topologicalCoarseSpace_smirnovUnit_asrProximity X hnorm)).exists).1

private lemma higsonToSmirnov_comp_higsonUnit (X : Type u) [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    [CoarseSpace.IsConnected X] (hnorm : IsAsymptoticallyNormal (asrOfCoarse X)) :
    higsonToSmirnov X hnorm ∘ CoarseSpace.higsonUnit = smirnovUnit (asrProximity X hnorm) :=
  (Classical.choose_spec
    (existsUnique_continuous_higsonCompactification_lift X
      (isHausdorffCompactification_smirnovUnit_asrProximity X hnorm)
      (le_topologicalCoarseSpace_smirnovUnit_asrProximity X hnorm)).exists).2

private lemma mem_closure_image_higsonUnit_of_clusterPt {X : Type u} [TopologicalSpace X]
    [CoarseSpace X] {ℱ : Filter X} {χ : CoarseSpace.HigsonCompactification X}
    (hχ : ClusterPt χ (Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ))
    {S : Set X} (hS : S ∈ ℱ) : χ ∈ closure (CoarseSpace.higsonUnit '' S) :=
  mem_closure_iff.mpr fun W hW hwW ↦ by
    have := hχ.neBot
    exact Filter.nonempty_of_mem (Filter.inter_mem
      (Filter.mem_inf_of_left (hW.mem_nhds hwW))
      (Filter.mem_inf_of_right (Filter.image_mem_map hS)))

/-- Two subsets $A, B \subseteq X$ have intersecting closures in the Higson compactification if
and only if `asrProximityRel X A B`. -/
theorem higson_closure_inter_nonempty_iff_asrProximity (X : Type u) [TopologicalSpace X]
    [T2Space X] [NormalSpace X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    [CoarseSpace.IsConnected X] (hnorm : IsAsymptoticallyNormal (asrOfCoarse X))
    {A B : Set X} :
    (closure (CoarseSpace.higsonUnit '' A) ∩
      closure (CoarseSpace.higsonUnit '' B)).Nonempty ↔ asrProximityRel X A B := by
  constructor
  · rintro ⟨χ, hχA, hχB⟩
    have hq_cont := continuous_higsonToSmirnov X hnorm
    have hq_comp := higsonToSmirnov_comp_higsonUnit X hnorm
    have himg : ∀ S : Set X,
        higsonToSmirnov X hnorm '' (CoarseSpace.higsonUnit '' S) =
          smirnovUnit (asrProximity X hnorm) '' S := fun S ↦ by
      rw [← image_comp, hq_comp]
    have hqA : higsonToSmirnov X hnorm χ ∈ closure (smirnovUnit (asrProximity X hnorm) '' A) := by
      rw [← himg A]; exact image_closure_subset_closure_image hq_cont ⟨χ, hχA, rfl⟩
    have hqB : higsonToSmirnov X hnorm χ ∈ closure (smirnovUnit (asrProximity X hnorm) '' B) := by
      rw [← himg B]; exact image_closure_subset_closure_image hq_cont ⟨χ, hχB, rfl⟩
    exact (smirnov_closure_inter_nonempty_iff_asrProximity X hnorm).mp ⟨_, hqA, hqB⟩
  · rintro (⟨x, hxA, hxB⟩ | hnot)
    · refine ⟨CoarseSpace.higsonUnit x, ?_, ?_⟩
      · exact image_closure_subset_closure_image CoarseSpace.continuous_higsonUnit ⟨x, hxA, rfl⟩
      · exact image_closure_subset_closure_image CoarseSpace.continuous_higsonUnit ⟨x, hxB, rfl⟩
    · rw [areAsymptoticallyDisjoint_iff] at hnot; push Not at hnot
      rcases hnot with ⟨L₁, L₂, hL₁A, hL₂B, hub₁, _, E, hE, hL₁E, _⟩
      let ℱ : Filter X := CoarseSpace.cobounded X ⊓ 𝓟 L₁
      have hℱ_ne : ℱ.NeBot := inf_cobounded_neBot_of_unbounded hub₁
      have : (Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ).NeBot := hℱ_ne.map _
      obtain ⟨χ, hχ⟩ := exists_clusterPt_of_compactSpace
        (Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ)
      have hχL₁ : χ ∈ closure (CoarseSpace.higsonUnit '' L₁) :=
        mem_closure_image_higsonUnit_of_clusterPt hχ
          (Filter.mem_inf_of_right (mem_principal_self L₁))
      have hχL₂ : χ ∈ closure (CoarseSpace.higsonUnit '' L₂) := by
        by_contra hnot_cl
        obtain ⟨g₀, hg₀_χ, hg₀_cl, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
          isClosed_closure (Set.disjoint_singleton_left.mpr hnot_cl)
        let g : C(CoarseSpace.HigsonCompactification X, ℂ) :=
          ⟨Complex.ofReal ∘ g₀, Complex.continuous_ofReal.comp g₀.continuous⟩
        let f : X →ᵇ ℂ := (BoundedContinuousFunction.mkOfCompact g).compContinuous
          ⟨CoarseSpace.higsonUnit, CoarseSpace.continuous_higsonUnit⟩
        have hf_var : CoarseSpace.HasVanishingVariation (f : X → ℂ) :=
          CoarseSpace.isHigsonFunction_iff_exists_continuous_extension.mpr ⟨g, fun _ ↦ rfl⟩
        obtain ⟨B, hB, hfB⟩ :=
          (CoarseSpace.hasVanishingVariation_def _).mp hf_var hE.inv (1 / 2) (by norm_num)
        let W : Set (CoarseSpace.HigsonCompactification X) := {ξ | dist (g ξ) 0 < 1 / 2}
        have hW_open : IsOpen W := isOpen_lt (g.continuous.dist continuous_const) continuous_const
        have hχW : χ ∈ W := by
          change dist ((g₀ χ : ℂ)) 0 < 1 / 2
          rw [hg₀_χ rfl, Pi.zero_apply, Complex.ofReal_zero, dist_self]; norm_num
        have hS_ℱ : L₁ ∩ Bᶜ ∈ ℱ := Filter.inter_mem
          (Filter.mem_inf_of_right (mem_principal_self L₁))
          (Filter.mem_inf_of_left (CoarseSpace.mem_cobounded_iff.mpr
            (by rw [compl_compl]; exact hB)))
        have hW_int : (W ∩ (CoarseSpace.higsonUnit '' (L₁ ∩ Bᶜ))).Nonempty := by
          have := hχ.neBot
          exact Filter.nonempty_of_mem (Filter.inter_mem
            (Filter.mem_inf_of_left (hW_open.mem_nhds hχW))
            (Filter.mem_inf_of_right (Filter.image_mem_map hS_ℱ)))
        rcases hW_int with ⟨_, hξW, x, ⟨hxL₁, hxB⟩, rfl⟩
        obtain ⟨y, hyL₂, hyx⟩ := hL₁E hxL₁
        have hnotB : (x, y) ∉ B ×ˢ B := fun hprod ↦ hxB hprod.1
        have hdist_xy : dist (f x) (f y) < 1 / 2 := hfB hyx hnotB
        have hfy : f y = 1 := by
          change ((g₀ (CoarseSpace.higsonUnit y) : ℂ)) = 1
          rw [hg₀_cl (subset_closure ⟨y, hyL₂, rfl⟩), Pi.one_apply, Complex.ofReal_one]
        have hfx : dist (f x) 0 < 1 / 2 := hξW
        rw [hfy] at hdist_xy
        have htri := dist_triangle (0 : ℂ) (f x) 1
        rw [dist_comm (0 : ℂ) (f x)] at htri
        have h01 : dist (0 : ℂ) 1 = 1 := by simp
        linarith
      exact ⟨χ, closure_mono (image_mono hL₁A) hχL₁, closure_mono (image_mono hL₂B) hχL₂⟩

private lemma bijective_higsonToSmirnov (X : Type u) [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    [CoarseSpace.IsConnected X] (hnorm : IsAsymptoticallyNormal (asrOfCoarse X)) :
    Function.Bijective (higsonToSmirnov X hnorm) := by
  refine ⟨fun χ₁ χ₂ hEq ↦ ?_,
    (higsonUnit_isHausdorffCompactification X).surjective_of_continuous_comp_eq
      (isHausdorffCompactification_smirnovUnit_asrProximity X hnorm)
      (continuous_higsonToSmirnov X hnorm) (higsonToSmirnov_comp_higsonUnit X hnorm)⟩
  by_contra hne
  obtain ⟨f, hf₁, hf₂, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hne)
  let U₁ : Set (CoarseSpace.HigsonCompactification X) := {ξ | f ξ < 1 / 3}
  let U₂ : Set (CoarseSpace.HigsonCompactification X) := {ξ | 2 / 3 < f ξ}
  have hU₁_open : IsOpen U₁ := isOpen_lt f.continuous continuous_const
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const f.continuous
  have hχ₁_U₁ : χ₁ ∈ U₁ := by change f χ₁ < 1 / 3; rw [hf₁ rfl]; norm_num
  have hχ₂_U₂ : χ₂ ∈ U₂ := by change 2 / 3 < f χ₂; rw [hf₂ rfl]; norm_num
  let A₁ : Set X := CoarseSpace.higsonUnit ⁻¹' U₁
  let A₂ : Set X := CoarseSpace.higsonUnit ⁻¹' U₂
  have hcl₁ : χ₁ ∈ closure (CoarseSpace.higsonUnit '' A₁) := by
    rw [Set.image_preimage_eq_inter_range, Set.inter_comm]
    refine hU₁_open.closure_inter ⟨?_, hχ₁_U₁⟩
    rw [CoarseSpace.denseRange_higsonUnit.closure_range]; trivial
  have hcl₂ : χ₂ ∈ closure (CoarseSpace.higsonUnit '' A₂) := by
    rw [Set.image_preimage_eq_inter_range, Set.inter_comm]
    refine hU₂_open.closure_inter ⟨?_, hχ₂_U₂⟩
    rw [CoarseSpace.denseRange_higsonUnit.closure_range]; trivial
  have hdisj : Disjoint (closure (CoarseSpace.higsonUnit '' A₁))
      (closure (CoarseSpace.higsonUnit '' A₂)) := by
    refine disjoint_left.mpr fun ξ hξ₁ hξ₂ ↦ ?_
    have h₁ : f ξ ≤ 1 / 3 := (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
      (by rintro _ ⟨x, hx, rfl⟩; exact le_of_lt hx) hξ₁
    have h₂ : 2 / 3 ≤ f ξ := (isClosed_le continuous_const f.continuous).closure_subset_iff.mpr
      (by rintro _ ⟨x, hx, rfl⟩; exact le_of_lt hx) hξ₂
    linarith
  have hnot_prox : ¬ asrProximityRel X A₁ A₂ := by
    rw [← higson_closure_inter_nonempty_iff_asrProximity X hnorm]
    exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hdisj)
  have hq_cont := continuous_higsonToSmirnov X hnorm
  have hq_comp := higsonToSmirnov_comp_higsonUnit X hnorm
  have himg : ∀ S : Set X,
      higsonToSmirnov X hnorm '' (CoarseSpace.higsonUnit '' S) =
        smirnovUnit (asrProximity X hnorm) '' S := fun S ↦ by
    rw [← image_comp, hq_comp]
  have hq₁ : higsonToSmirnov X hnorm χ₁ ∈ closure (smirnovUnit (asrProximity X hnorm) '' A₁) := by
    rw [← himg A₁]; exact image_closure_subset_closure_image hq_cont ⟨χ₁, hcl₁, rfl⟩
  have hq₂ : higsonToSmirnov X hnorm χ₁ ∈ closure (smirnovUnit (asrProximity X hnorm) '' A₂) := by
    rw [← himg A₂, hEq]; exact image_closure_subset_closure_image hq_cont ⟨χ₂, hcl₂, rfl⟩
  exact hnot_prox ((smirnov_closure_inter_nonempty_iff_asrProximity X hnorm).mp ⟨_, hq₁, hq₂⟩)

variable (X : Type u) [TopologicalSpace X] [T2Space X] [NormalSpace X] [CoarseSpace X]
  [CoarseSpace.IsProperCoarseSpace X] [CoarseSpace.IsConnected X]
  (hnorm : IsAsymptoticallyNormal (asrOfCoarse X))

/-- **Kalantari–Honari homeomorphism**: on a Hausdorff normal connected proper coarse space $X$
whose induced AS.R is asymptotically normal, the Higson compactification is homeomorphic to the
Smirnov compactification of `(X, asrProximity X hnorm)`, identifying `CoarseSpace.higsonUnit` with
`smirnovUnit (asrProximity X hnorm)`. -/
noncomputable def higsonHomeomorphSmirnov :
    CoarseSpace.HigsonCompactification X ≃ₜ SmirnovCompactification (asrProximity X hnorm) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (Classical.choose
        (existsUnique_continuous_higsonCompactification_lift X
          (isHausdorffCompactification_smirnovUnit_asrProximity X hnorm)
          (le_topologicalCoarseSpace_smirnovUnit_asrProximity X hnorm)).exists)
      (by exact bijective_higsonToSmirnov X hnorm))
    (by exact continuous_higsonToSmirnov X hnorm)

/-- Inverse homeomorphism `SmirnovCompactification (asrProximity X hnorm) ≃ₜ
CoarseSpace.HigsonCompactification X` of `higsonHomeomorphSmirnov`. -/
@[expose] noncomputable def smirnovHomeomorphHigson :
    SmirnovCompactification (asrProximity X hnorm) ≃ₜ CoarseSpace.HigsonCompactification X :=
  (higsonHomeomorphSmirnov X hnorm).symm

theorem smirnovHomeomorphHigson_def :
    smirnovHomeomorphHigson X hnorm = (higsonHomeomorphSmirnov X hnorm).symm := rfl

@[simp, grind =] theorem higsonHomeomorphSmirnov_higsonUnit (x : X) :
    higsonHomeomorphSmirnov X hnorm (CoarseSpace.higsonUnit x) =
      smirnovUnit (asrProximity X hnorm) x := by
  change higsonToSmirnov X hnorm (CoarseSpace.higsonUnit x) = smirnovUnit (asrProximity X hnorm) x
  exact congrFun (higsonToSmirnov_comp_higsonUnit X hnorm) x

@[simp, grind =] theorem smirnovHomeomorphHigson_smirnovUnit (x : X) :
    smirnovHomeomorphHigson X hnorm (smirnovUnit (asrProximity X hnorm) x) =
      CoarseSpace.higsonUnit x := by
  rw [smirnovHomeomorphHigson_def, Homeomorph.symm_apply_eq, higsonHomeomorphSmirnov_higsonUnit]

theorem higsonHomeomorphSmirnov_comp_higsonUnit :
    (higsonHomeomorphSmirnov X hnorm : CoarseSpace.HigsonCompactification X →
      SmirnovCompactification (asrProximity X hnorm)) ∘ CoarseSpace.higsonUnit =
      smirnovUnit (asrProximity X hnorm) :=
  funext (higsonHomeomorphSmirnov_higsonUnit X hnorm)

theorem smirnovHomeomorphHigson_comp_smirnovUnit :
    (smirnovHomeomorphHigson X hnorm : SmirnovCompactification (asrProximity X hnorm) →
      CoarseSpace.HigsonCompactification X) ∘ smirnovUnit (asrProximity X hnorm) =
      CoarseSpace.higsonUnit :=
  funext (smirnovHomeomorphHigson_smirnovUnit X hnorm)

/-- `higsonHomeomorphSmirnov` maps the Higson corona onto the Smirnov remainder. -/
@[simp] theorem image_higsonCorona_higsonHomeomorphSmirnov :
    higsonHomeomorphSmirnov X hnorm '' CoarseSpace.higsonCorona X =
      TopologicalSpace.compactificationRemainder (smirnovUnit (asrProximity X hnorm)) := by
  rw [CoarseSpace.higsonCorona_def]
  exact (higsonUnit_isHausdorffCompactification X).image_compactificationRemainder_eq
    (isHausdorffCompactification_smirnovUnit_asrProximity X hnorm)
    (higsonHomeomorphSmirnov X hnorm).continuous
    (higsonHomeomorphSmirnov_comp_higsonUnit X hnorm)

/-- Preimage of the Higson corona under `smirnovHomeomorphHigson` is the Smirnov remainder. -/
theorem preimage_higsonCorona_smirnovHomeomorphHigson :
    smirnovHomeomorphHigson X hnorm ⁻¹' CoarseSpace.higsonCorona X =
      TopologicalSpace.compactificationRemainder (smirnovUnit (asrProximity X hnorm)) := by
  ext 𝒞
  rw [mem_preimage, smirnovHomeomorphHigson_def, ← image_higsonCorona_higsonHomeomorphSmirnov]
  exact ⟨fun h ↦ ⟨_, h, (higsonHomeomorphSmirnov X hnorm).apply_symm_apply 𝒞⟩,
    fun ⟨ξ, h, hEq⟩ ↦ by rw [← hEq, (higsonHomeomorphSmirnov X hnorm).symm_apply_apply ξ]; exact h⟩

/-- A cluster $\mathcal{C}$ maps into `Set.range CoarseSpace.higsonUnit` under
`smirnovHomeomorphHigson` if and only if $\{x\} \in \mathcal{C}$ for some $x \in X$. -/
@[grind =] theorem smirnovHomeomorphHigson_mem_range_higsonUnit_iff
    {𝒞 : SmirnovCompactification (asrProximity X hnorm)} :
    smirnovHomeomorphHigson X hnorm 𝒞 ∈ Set.range (CoarseSpace.higsonUnit (X := X)) ↔
      ∃ x : X, {x} ∈ 𝒞.1 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
  · have hEq : 𝒞 = smirnovUnit (asrProximity X hnorm) x := by
      rw [← smirnovHomeomorphHigson_smirnovUnit X hnorm x] at hx
      exact (smirnovHomeomorphHigson X hnorm).injective hx.symm
    exact eq_smirnovUnit_iff_singleton_mem.mp hEq
  · rw [eq_smirnovUnit_iff_singleton_mem.mpr hx]
    exact (smirnovHomeomorphHigson_smirnovUnit X hnorm x).symm

/-- A cluster $\mathcal{C}$ maps into the Higson corona under `smirnovHomeomorphHigson` if and only
if $\{x\} \notin \mathcal{C}$ for every $x \in X$. -/
@[grind =] theorem smirnovHomeomorphHigson_mem_higsonCorona_iff
    {𝒞 : SmirnovCompactification (asrProximity X hnorm)} :
    smirnovHomeomorphHigson X hnorm 𝒞 ∈ CoarseSpace.higsonCorona X ↔ ∀ x : X, {x} ∉ 𝒞.1 := by
  have hpre : 𝒞 ∈ smirnovHomeomorphHigson X hnorm ⁻¹' CoarseSpace.higsonCorona X ↔
      𝒞 ∈ TopologicalSpace.compactificationRemainder (smirnovUnit (asrProximity X hnorm)) := by
    rw [preimage_higsonCorona_smirnovHomeomorphHigson]
  simpa only [mem_preimage] using
    hpre.trans mem_compactificationRemainder_smirnovUnit_iff

/-- A cluster $\mathcal{C}$ maps into $\overline{\eta_X(A)}$ under `smirnovHomeomorphHigson` if
and only if $A \in \mathcal{C}$. -/
@[simp, grind =] theorem smirnovHomeomorphHigson_mem_closure_higsonUnit_iff {A : Set X}
    {𝒞 : SmirnovCompactification (asrProximity X hnorm)} :
    smirnovHomeomorphHigson X hnorm 𝒞 ∈ closure (CoarseSpace.higsonUnit '' A) ↔ A ∈ 𝒞.1 := by
  have himg_cl : higsonHomeomorphSmirnov X hnorm '' closure (CoarseSpace.higsonUnit '' A) =
      closure (smirnovUnit (asrProximity X hnorm) '' A) := by
    rw [Homeomorph.image_closure, ← image_comp, higsonHomeomorphSmirnov_comp_higsonUnit]
  rw [← mem_closure_image_smirnovUnit_iff, ← himg_cl, smirnovHomeomorphHigson_def]
  exact ⟨fun h ↦ ⟨_, h, (higsonHomeomorphSmirnov X hnorm).apply_symm_apply 𝒞⟩,
    fun ⟨ξ, h, hEq⟩ ↦ by rw [← hEq, (higsonHomeomorphSmirnov X hnorm).symm_apply_apply ξ]; exact h⟩

/-- Uniqueness of `higsonHomeomorphSmirnov` among continuous maps extending `smirnovUnit` along
`CoarseSpace.higsonUnit`. -/
theorem higsonHomeomorphSmirnov_eq_of_continuous_comp_eq
    {q : CoarseSpace.HigsonCompactification X → SmirnovCompactification (asrProximity X hnorm)}
    (hq_cont : Continuous q)
    (hq_comp : q ∘ CoarseSpace.higsonUnit = smirnovUnit (asrProximity X hnorm)) :
    q = higsonHomeomorphSmirnov X hnorm :=
  (higsonUnit_isHausdorffCompactification X).eq_of_continuous_comp_eq
    (isHausdorffCompactification_smirnovUnit_asrProximity X hnorm)
    hq_cont (higsonHomeomorphSmirnov X hnorm).continuous
    hq_comp (higsonHomeomorphSmirnov_comp_higsonUnit X hnorm)

end HigsonSmirnovHomeomorphism

end Papers.arxiv_2301_09092
