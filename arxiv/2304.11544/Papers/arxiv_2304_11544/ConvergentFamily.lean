/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfgang Herfort, Karl H. Hofmann,
   Francesco G. Russo, "A short note on coproducts of abelian pro-Lie groups", arXiv:2304.11544
   (v1), https://arxiv.org/abs/2304.11544v1, DOI: https://doi.org/10.1007/s00605-023-01915-1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11544.Defs
import all PaperLib.Topology.TopologicalGroup.ProLieGroup.TopGrpCat

/-!
# Convergent Families of Continuous Group Homomorphisms (`arXiv:2304.11544v1`)

This module develops the theory and canonical examples of convergent families of continuous group
homomorphisms from `cond-3.tex` (`arXiv:2304.11544v1`,
2023-04-23), strictly inside `namespace Papers.arxiv_2304_11544`:

1. **Convergent families (`Papers.arxiv_2304_11544.IsConvergentFamily`)**: equivalent
   elementwise and `Filter.cofinite` characterizations, finiteness and constant-identity base
   cases, and closure under postcomposition, precomposition, and finite-fiber reindexing.
2. **Canonical product embeddings (`Papers.arxiv_2304_11544.isConvergentFamily_mulSingle`)**:
   for every family $(A_j)_{j \in J}$ of topological groups, the coordinate embeddings
   $\tau_j \colon A_j \to \prod_{k \in J} A_k$ (`ContinuousMonoidHom.mulSingle`) form a convergent
   family for the product topology.
3. **Categorical predicates (`IsConvergentInTopGrp`, `IsConvergentInSub`,
   `IsConvergentInAbProLie`)**: composition, finiteness, subcategory equivalence, and canonical
   coordinate embeddings `AbProLieGrpCat.piEmbedding`, together with
   positive and negative witnesses on `Circle`, `AbProLieGrpCat.circle`, and
   `AbProLieGrpCat.cantorGroup`.

## Main declarations

- `Papers.arxiv_2304_11544.isConvergentFamily_iff_finite_not_mem`,
  `Papers.arxiv_2304_11544.isConvergentFamily_iff_eventually_cofinite`,
  `Papers.arxiv_2304_11544.IsConvergentFamily.finite_not_subset`,
  `Papers.arxiv_2304_11544.IsConvergentFamily.eventually_subset_of_nhds`,
  `Papers.arxiv_2304_11544.isConvergentFamily_of_finite`,
  `Papers.arxiv_2304_11544.isConvergentFamily_one`,
  `Papers.arxiv_2304_11544.IsConvergentFamily.comp_right`,
  `Papers.arxiv_2304_11544.IsConvergentFamily.comp_left`,
  `Papers.arxiv_2304_11544.IsConvergentFamily.comp_reindex`
- `Papers.arxiv_2304_11544.isConvergentFamily_mulSingle`
- `Papers.arxiv_2304_11544.IsConvergentInTopGrp.comp_right`,
  `Papers.arxiv_2304_11544.IsConvergentInTopGrp.comp_left`,
  `Papers.arxiv_2304_11544.isConvergentInTopGrp_of_finite`,
  `Papers.arxiv_2304_11544.IsConvergentInSub.comp_right`,
  `Papers.arxiv_2304_11544.IsConvergentInSub.comp_left`,
  `Papers.arxiv_2304_11544.isConvergentInSub_of_finite`,
  `Papers.arxiv_2304_11544.isConvergentInAbProLie_iff_sub`,
  `Papers.arxiv_2304_11544.IsConvergentInAbProLie.comp_right`,
  `Papers.arxiv_2304_11544.IsConvergentInAbProLie.comp_left`,
  `Papers.arxiv_2304_11544.isConvergentInAbProLie_of_finite`,
  `Papers.arxiv_2304_11544.isConvergentInAbProLie_piEmbedding`
- `Papers.arxiv_2304_11544.isConvergentFamily_finCutoff_circle`,
  `Papers.arxiv_2304_11544.not_isConvergentFamily_const_id_circle`,
  `Papers.arxiv_2304_11544.not_isConvergentInAbProLie_const_id_circle`,
  `Papers.arxiv_2304_11544.isConvergentInAbProLie_piEmbedding_natCircle`,
  `Papers.arxiv_2304_11544.isConvergentInAbProLie_piEmbedding_natCantorGroup`

## Source correspondence

- `cond-3.tex` (`arXiv:2304.11544v1`, 2023-04-23):
  - `\label{d:convergent}` (`cond-3.tex:138-148`): characterizations and closure properties of
    `Papers.arxiv_2304_11544.IsConvergentFamily`,
    `Papers.arxiv_2304_11544.IsConvergentInTopGrp`,
    `Papers.arxiv_2304_11544.IsConvergentInSub`, and
    `Papers.arxiv_2304_11544.IsConvergentInAbProLie`
  - `\label{ex:P-convergent}` (`cond-3.tex:150-167`):
    `Papers.arxiv_2304_11544.isConvergentFamily_mulSingle`,
    `Papers.arxiv_2304_11544.isConvergentInAbProLie_piEmbedding`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11544

open CategoryTheory Filter PaperLib TopologicalSpace
open scoped Topology

universe v u

section ConvergentProperties

/-- Elementwise formulation of `IsConvergentFamily`. -/
theorem isConvergentFamily_iff_finite_not_mem {J : Type*} {A : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    (φ : ∀ j : J, A j →ₜ* H) :
    IsConvergentFamily φ ↔ ∀ U ∈ 𝓝 (1 : H), {j : J | ∃ a : A j, φ j a ∉ U}.Finite := by
  simp only [isConvergentFamily_iff, Set.range_subset_iff, not_forall]

/-- Filter formulation of `IsConvergentFamily` using `Filter.cofinite`. -/
theorem isConvergentFamily_iff_eventually_cofinite {J : Type*} {A : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    (φ : ∀ j : J, A j →ₜ* H) :
    IsConvergentFamily φ ↔
      ∀ U ∈ 𝓝 (1 : H), ∀ᶠ j in Filter.cofinite, Set.range (φ j) ⊆ U := by
  simp [isConvergentFamily_iff, Filter.eventually_cofinite]

/-- For any convergent family `φ`, only finitely many indices fail to map into a given identity
neighborhood `U`. -/
theorem IsConvergentFamily.finite_not_subset {J : Type*} {A : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    {φ : ∀ j : J, A j →ₜ* H} (hφ : IsConvergentFamily φ) {U : Set H} (hU : U ∈ 𝓝 (1 : H)) :
    {j : J | ¬ Set.range (φ j) ⊆ U}.Finite :=
  (isConvergentFamily_iff φ).mp hφ U hU

/-- For any convergent family `φ`, cofinally all indices map into a given identity neighborhood. -/
theorem IsConvergentFamily.eventually_subset_of_nhds {J : Type*} {A : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    {φ : ∀ j : J, A j →ₜ* H} (hφ : IsConvergentFamily φ) {U : Set H} (hU : U ∈ 𝓝 (1 : H)) :
    ∀ᶠ j in Filter.cofinite, Set.range (φ j) ⊆ U :=
  (isConvergentFamily_iff_eventually_cofinite φ).mp hφ U hU

/-- Any family of continuous homomorphisms indexed by a finite type is convergent. -/
theorem isConvergentFamily_of_finite {J : Type*} [Finite J] {A : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    (φ : ∀ j : J, A j →ₜ* H) :
    IsConvergentFamily φ := by
  rw [isConvergentFamily_iff]
  exact fun _ _ ↦ Set.toFinite _

/-- The family of trivial homomorphisms `1 : A j →ₜ* H` is always convergent. -/
theorem isConvergentFamily_one {J : Type*} (A : J → Type*) (H : Type*) [∀ j, Group (A j)]
    [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H] :
    IsConvergentFamily (fun j : J ↦ (1 : A j →ₜ* H)) := by
  rw [isConvergentFamily_iff]
  intro U hU
  have hemp : {j : J | ¬ Set.range (1 : A j →ₜ* H) ⊆ U} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    rintro _ ⟨a, rfl⟩
    exact mem_of_mem_nhds hU
  rw [hemp]
  exact Set.finite_empty

/-- Postcomposing a convergent family with a continuous homomorphism preserves convergence. -/
theorem IsConvergentFamily.comp_right {J : Type*} {A : J → Type*} {H K : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H] [Group K]
    [TopologicalSpace K] {φ : ∀ j : J, A j →ₜ* H} (hφ : IsConvergentFamily φ) (g : H →ₜ* K) :
    IsConvergentFamily fun j ↦ g.comp (φ j) := by
  rw [isConvergentFamily_iff] at hφ ⊢
  intro V hV
  have hpre : g ⁻¹' V ∈ 𝓝 (1 : H) :=
    g.continuous_toFun.continuousAt.preimage_mem_nhds (by simpa [map_one g] using hV)
  refine (hφ _ hpre).subset fun j hj hsub ↦ hj ?_
  rintro _ ⟨a, rfl⟩
  exact hsub ⟨a, rfl⟩

/-- Precomposing each member of a convergent family with continuous homomorphisms preserves
convergence. -/
theorem IsConvergentFamily.comp_left {J : Type*} {A B : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [∀ j, Group (B j)]
    [∀ j, TopologicalSpace (B j)] [Group H] [TopologicalSpace H] {φ : ∀ j : J, A j →ₜ* H}
    (hφ : IsConvergentFamily φ) (k : ∀ j : J, B j →ₜ* A j) :
    IsConvergentFamily fun j ↦ (φ j).comp (k j) := by
  rw [isConvergentFamily_iff] at hφ ⊢
  intro U hU
  refine (hφ U hU).subset fun j hj hsub ↦ hj ?_
  rintro _ ⟨b, rfl⟩
  exact hsub ⟨k j b, rfl⟩

/-- Reindexing a convergent family along a finite-fiber map preserves convergence. -/
theorem IsConvergentFamily.comp_reindex {J J' : Type*} {A : J → Type*} {H : Type*}
    [∀ j, Group (A j)] [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H]
    {φ : ∀ j : J, A j →ₜ* H} (hφ : IsConvergentFamily φ) {σ : J' → J}
    (hσ : ∀ j : J, (σ ⁻¹' {j}).Finite) :
    IsConvergentFamily fun j' ↦ φ (σ j') := by
  rw [isConvergentFamily_iff] at hφ ⊢
  intro U hU
  have hsub :
      {j' : J' | ¬ Set.range (φ (σ j')) ⊆ U} ⊆
        ⋃ j ∈ {j : J | ¬ Set.range (φ j) ⊆ U}, σ ⁻¹' {j} := fun j' hj' ↦ by
    exact Set.mem_biUnion hj' rfl
  exact ((hφ U hU).biUnion fun j _ ↦ hσ j).subset hsub

end ConvergentProperties

section ProductExample

/-- For any family $(A_j)_{j \in J}$ of topological groups, the natural coordinate embeddings
$\tau_j \colon A_j \to \prod_{k \in J} A_k$ (`ContinuousMonoidHom.mulSingle`) form a convergent
family for the product topology. -/
theorem isConvergentFamily_mulSingle {J : Type*} (A : J → Type*) [∀ j, Group (A j)]
    [∀ j, TopologicalSpace (A j)] :
    IsConvergentFamily (ContinuousMonoidHom.mulSingle A) := by
  rw [isConvergentFamily_iff]
  intro U hU
  have h1 : (1 : ∀ j, A j) = fun _ ↦ 1 := rfl
  rw [h1, nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨s, t, ht_nhds, htsub⟩ := hU
  refine s.finite_toSet.subset fun j hj ↦ ?_
  by_contra hjs
  refine hj ?_
  rintro _ ⟨a, rfl⟩
  refine htsub fun k hk ↦ ?_
  have hkj : k ≠ j := fun h ↦ hjs (h ▸ hk)
  rw [ContinuousMonoidHom.mulSingle_apply_of_ne A hkj a]
  exact mem_of_mem_nhds (ht_nhds k)

end ProductExample

section CategoricalConvergent

/-- Postcomposing a convergent family in `TopGrpCat` preserves convergence. -/
theorem IsConvergentInTopGrp.comp_right {J : Type v} {A : J → TopGrpCat.{u}} {H K : TopGrpCat.{u}}
    {φ : ∀ j : J, A j ⟶ H} (hφ : IsConvergentInTopGrp φ) (g : H ⟶ K) :
    IsConvergentInTopGrp fun j ↦ φ j ≫ g := by
  rw [isConvergentInTopGrp_def] at hφ ⊢
  simpa only [TopGrpCat.toContinuousMonoidHom_comp] using
    hφ.comp_right (TopGrpCat.toContinuousMonoidHom g)

/-- Precomposing each member of a convergent family in `TopGrpCat` preserves convergence. -/
theorem IsConvergentInTopGrp.comp_left {J : Type v} {A B : J → TopGrpCat.{u}} {H : TopGrpCat.{u}}
    {φ : ∀ j : J, A j ⟶ H} (hφ : IsConvergentInTopGrp φ) (k : ∀ j : J, B j ⟶ A j) :
    IsConvergentInTopGrp fun j ↦ k j ≫ φ j := by
  rw [isConvergentInTopGrp_def] at hφ ⊢
  simpa only [TopGrpCat.toContinuousMonoidHom_comp] using
    hφ.comp_left fun j ↦ TopGrpCat.toContinuousMonoidHom (k j)

/-- A finite family of morphisms in `TopGrpCat` is convergent. -/
theorem isConvergentInTopGrp_of_finite {J : Type v} [Finite J] {A : J → TopGrpCat.{u}}
    {H : TopGrpCat.{u}} (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInTopGrp φ := by
  rw [isConvergentInTopGrp_def]
  exact isConvergentFamily_of_finite _

/-- Postcomposing a convergent family in `P.FullSubcategory` preserves convergence. -/
theorem IsConvergentInSub.comp_right {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {H K : P.FullSubcategory} {φ : ∀ j : J, A j ⟶ H}
    (hφ : IsConvergentInSub φ) (g : H ⟶ K) :
    IsConvergentInSub fun j ↦ φ j ≫ g := by
  rw [isConvergentInSub_iff] at hφ ⊢
  simpa only [TopGrpCat.fullSubcategoryToHom_comp] using
    hφ.comp_right (TopGrpCat.fullSubcategoryToHom g)

/-- Precomposing a convergent family in `P.FullSubcategory` preserves convergence. -/
theorem IsConvergentInSub.comp_left {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A B : J → P.FullSubcategory} {H : P.FullSubcategory} {φ : ∀ j : J, A j ⟶ H}
    (hφ : IsConvergentInSub φ) (k : ∀ j : J, B j ⟶ A j) :
    IsConvergentInSub fun j ↦ k j ≫ φ j := by
  rw [isConvergentInSub_iff] at hφ ⊢
  simpa only [TopGrpCat.fullSubcategoryToHom_comp] using
    hφ.comp_left fun j ↦ TopGrpCat.fullSubcategoryToHom (k j)

/-- A finite family of morphisms in any full subcategory `P.FullSubcategory` of `TopGrpCat` is
convergent. -/
theorem isConvergentInSub_of_finite {P : ObjectProperty TopGrpCat.{u}} {J : Type v} [Finite J]
    {A : J → P.FullSubcategory} {H : P.FullSubcategory} (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInSub φ := by
  rw [isConvergentInSub_iff]
  exact isConvergentFamily_of_finite _

/-- Equivalence between `IsConvergentInAbProLie` and the full-subcategory predicate
`IsConvergentInSub`. -/
theorem isConvergentInAbProLie_iff_sub {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {H : AbProLieGrpCat.{u}} (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInAbProLie φ ↔ IsConvergentInSub (P := TopGrpCat.isAbelianProLieProp) φ := by
  have heq :
      (fun j ↦ AbProLieGrpCat.toContinuousMonoidHom (φ j)) =
        fun j ↦ TopGrpCat.fullSubcategoryToHom (P := TopGrpCat.isAbelianProLieProp) (φ j) :=
    funext fun _ ↦ ContinuousMonoidHom.ext fun _ ↦ rfl
  rw [isConvergentInAbProLie_iff, isConvergentInSub_iff, heq]

/-- Postcomposing a convergent family in `AbProLieGrpCat` preserves convergence. -/
theorem IsConvergentInAbProLie.comp_right {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {H K : AbProLieGrpCat.{u}} {φ : ∀ j : J, A j ⟶ H} (hφ : IsConvergentInAbProLie φ)
    (g : H ⟶ K) :
    IsConvergentInAbProLie fun j ↦ φ j ≫ g := by
  rw [isConvergentInAbProLie_iff] at hφ ⊢
  simpa only [AbProLieGrpCat.toContinuousMonoidHom_comp] using
    hφ.comp_right (AbProLieGrpCat.toContinuousMonoidHom g)

/-- Precomposing a convergent family in `AbProLieGrpCat` preserves convergence. -/
theorem IsConvergentInAbProLie.comp_left {J : Type v} {A B : J → AbProLieGrpCat.{u}}
    {H : AbProLieGrpCat.{u}} {φ : ∀ j : J, A j ⟶ H} (hφ : IsConvergentInAbProLie φ)
    (k : ∀ j : J, B j ⟶ A j) :
    IsConvergentInAbProLie fun j ↦ k j ≫ φ j := by
  rw [isConvergentInAbProLie_iff] at hφ ⊢
  simpa only [AbProLieGrpCat.toContinuousMonoidHom_comp] using
    hφ.comp_left fun j ↦ AbProLieGrpCat.toContinuousMonoidHom (k j)

/-- Any finite family of morphisms in `AbProLieGrpCat` is convergent. -/
theorem isConvergentInAbProLie_of_finite {J : Type v} [Finite J] {A : J → AbProLieGrpCat.{u}}
    {H : AbProLieGrpCat.{u}} (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInAbProLie φ := by
  rw [isConvergentInAbProLie_iff]
  exact isConvergentFamily_of_finite _

/-- The canonical coordinate embeddings `AbProLieGrpCat.piEmbedding A` into
`AbProLieGrpCat.piObj A` form a convergent family in `AbProLieGrpCat`. -/
theorem isConvergentInAbProLie_piEmbedding {J : Type v} (A : J → AbProLieGrpCat.{max u v}) :
    IsConvergentInAbProLie (AbProLieGrpCat.piEmbedding A) := by
  rw [isConvergentInAbProLie_iff, isConvergentFamily_iff]
  intro U hU
  have hU' : (U : Set (∀ k, A k)) ∈ 𝓝 (1 : ∀ k, A k) := hU
  refine ((isConvergentFamily_iff _).mp (isConvergentFamily_mulSingle fun k ↦ A k) U hU').subset
    ?_
  intro j hj hsub
  refine hj ?_
  rintro _ ⟨a, rfl⟩
  have hpt : AbProLieGrpCat.toContinuousMonoidHom (AbProLieGrpCat.piEmbedding A j) a =
      ContinuousMonoidHom.mulSingle (fun k ↦ A k) j a := by
    funext k
    rw [AbProLieGrpCat.toContinuousMonoidHom_apply]
    by_cases hk : k = j
    · subst hk
      rw [AbProLieGrpCat.piEmbedding_apply_same, ContinuousMonoidHom.mulSingle_apply_same]
    · rw [AbProLieGrpCat.piEmbedding_apply_of_ne A hk,
        ContinuousMonoidHom.mulSingle_apply_of_ne _ hk]
  exact hpt ▸ hsub ⟨a, rfl⟩

end CategoricalConvergent

section Witnesses

/-- Positive witness: an eventually trivial family of endomorphisms on `Circle` is convergent. -/
theorem isConvergentFamily_finCutoff_circle :
    IsConvergentFamily (fun n : ℕ ↦ if n < 3 then ContinuousMonoidHom.id Circle else 1) := by
  rw [isConvergentFamily_iff]
  intro U hU
  refine (Set.finite_lt_nat 3).subset fun n hn ↦ ?_
  by_contra hge
  have hnot : ¬ n < 3 := hge
  refine hn ?_
  simp only [hnot, ↓reduceIte]
  rintro _ ⟨a, rfl⟩
  exact mem_of_mem_nhds hU

/-- Negative witness: the constant identity family on `Circle` indexed by `ℕ` fails to be
convergent. -/
theorem not_isConvergentFamily_const_id_circle :
    ¬ IsConvergentFamily (fun _ : ℕ ↦ ContinuousMonoidHom.id Circle) := by
  rw [isConvergentFamily_iff]
  intro hconv
  have h1ne : (1 : Circle) ≠ -1 := by
    intro h
    have hC : (1 : ℂ) = -1 := congrArg (Subtype.val : Circle → ℂ) h
    norm_num at hC
  have hU : ({(-1 : Circle)}ᶜ : Set Circle) ∈ 𝓝 (1 : Circle) :=
    isClosed_singleton.isOpen_compl.mem_nhds h1ne
  have hfin := hconv _ hU
  have huniv : {n : ℕ | ¬ Set.range (ContinuousMonoidHom.id Circle) ⊆ {(-1 : Circle)}ᶜ} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro hsub
    exact hsub ⟨(-1 : Circle), rfl⟩ rfl
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Negative witness in `AbProLieGrpCat`: the constant identity family on `AbProLieGrpCat.circle`
indexed by `ℕ` is not convergent. -/
theorem not_isConvergentInAbProLie_const_id_circle :
    ¬ IsConvergentInAbProLie (fun _ : ℕ ↦ 𝟙 AbProLieGrpCat.circle) := by
  intro hconv
  have heq :
      (fun _ : ℕ ↦ AbProLieGrpCat.toContinuousMonoidHom (𝟙 AbProLieGrpCat.circle)) =
        fun _ : ℕ ↦ ContinuousMonoidHom.id Circle :=
    funext fun _ ↦ AbProLieGrpCat.toContinuousMonoidHom_id AbProLieGrpCat.circle
  rw [isConvergentInAbProLie_iff, heq] at hconv
  exact not_isConvergentFamily_const_id_circle hconv

/-- Positive intended-domain witness: the canonical coordinate embeddings into the countable
product of `AbProLieGrpCat.circle` form a convergent family in `AbProLieGrpCat`. -/
theorem isConvergentInAbProLie_piEmbedding_natCircle :
    IsConvergentInAbProLie (AbProLieGrpCat.piEmbedding fun _ : ℕ ↦ AbProLieGrpCat.circle) :=
  isConvergentInAbProLie_piEmbedding fun _ : ℕ ↦ AbProLieGrpCat.circle

/-- Positive intended-domain witness: the canonical coordinate embeddings into the countable
product of `AbProLieGrpCat.cantorGroup` form a convergent family of compact non-Lie profinite
groups in `AbProLieGrpCat`. -/
theorem isConvergentInAbProLie_piEmbedding_natCantorGroup :
    IsConvergentInAbProLie (AbProLieGrpCat.piEmbedding fun _ : ℕ ↦ AbProLieGrpCat.cantorGroup) :=
  isConvergentInAbProLie_piEmbedding fun _ : ℕ ↦ AbProLieGrpCat.cantorGroup

end Witnesses

end Papers.arxiv_2304_11544
