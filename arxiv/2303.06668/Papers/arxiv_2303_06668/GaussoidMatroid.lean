module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.GaussoidDirectSum
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Connectivity

/-!
# Classification of Gaussoid Matroids

This module completes the formalization of Section 4 of Chen (`arXiv:2303.06668`, lines 343–363):

1. The canonical direct sum `u11u12DirectSum m₁ m₂` (`U_{1,1}^{⊕ m₁} ⊕ U_{1,2}^{⊕ m₂}`), its
   finiteness, looplessness, block separators, and proof that `[[U_{1,1}^{⊕ m₁} ⊕ U_{1,2}^{⊕ m₂}]]`
   is a gaussoid (`isGaussoid_matroidCI_u11u12DirectSum`, paper lines 349–352).
2. **Section 4 Proposition** (`matroidCI_isGaussoid_iff`, paper lines 345–363): for a finite
   loopless matroid `M`, `[[M]]` is a gaussoid if and only if `M` is isomorphic to
   `U_{1,1}^{⊕ m₁} ⊕ U_{1,2}^{⊕ m₂}` for some `m₁, m₂ : ℕ`.
3. Confirmation of the connected-matroid observation from paper lines 343–344
   (`not_isGaussoid_matroidCI_of_connected`): no connected loopless finite matroid on `≥ 3`
   elements has a gaussoid CI-structure, witnessed concretely on `U_{2,3}` versus
   `U_{1,1} ⊕ U_{1,2}` (`unif_two_three_not_isGaussoid`, `u11u12DirectSum_one_one_isGaussoid`).

## Main declarations

- `Papers.«arxiv-2303.06668».u11u12DirectSum`,
  `Papers.«arxiv-2303.06668».instLooplessU11U12DirectSum`,
  `Papers.«arxiv-2303.06668».isGaussoid_matroidCI_u11u12DirectSum`:
  canonical direct sum `U_{1,1}^{⊕ m₁} ⊕ U_{1,2}^{⊕ m₂}` and gaussoid property of its CI-structure.
- `Papers.«arxiv-2303.06668».matroidCI_isGaussoid_iff`:
  Section 4 characterization of gaussoid matroids.
- `Papers.«arxiv-2303.06668».not_isGaussoid_matroidCI_of_connected`,
  `Papers.«arxiv-2303.06668».unif_two_three_not_isGaussoid`,
  `Papers.«arxiv-2303.06668».u11u12DirectSum_one_one_isGaussoid`:
  non-gaussoidness of connected loopless matroids on `≥ 3` elements and concrete `3`-element
  witnesses.

## Source correspondence

In `matroidci.tex`:

- Section 4 (lines 343–363): `u11u12DirectSum`, `isGaussoid_matroidCI_u11u12DirectSum`,
  `matroidCI_isGaussoid_iff`, `not_isGaussoid_matroidCI_of_connected`,
  `unif_two_three_not_isGaussoid`, `u11u12DirectSum_one_one_isGaussoid`.
-/

public section

open Set Matroid
open scoped Function

namespace Papers.arxiv_2303_06668

/-! ### 1. Canonical Direct Sum `U_{1,1}^{⊕ m₁} ⊕ U_{1,2}^{⊕ m₂}` and Gaussoid Necessity -/

section CanonicalDirectSum

private def u11u12Blocks (m₁ m₂ : ℕ) :
    Fin m₁ ⊕ Fin m₂ → Set ((Fin m₁ × Fin 1) ⊕ (Fin m₂ × Fin 2)) :=
  Sum.elim (fun i : Fin m₁ ↦ {Sum.inl (i, 0)})
    (fun j : Fin m₂ ↦ {Sum.inr (j, 0), Sum.inr (j, 1)})

private lemma pairwise_disjoint_u11u12Blocks (m₁ m₂ : ℕ) :
    Pairwise (Disjoint on u11u12Blocks m₁ m₂) := by
  rintro (i₁ | j₁) (i₂ | j₂) hne
  · dsimp only [Function.onFun, u11u12Blocks, Sum.elim_inl]
    exact disjoint_singleton.mpr fun h ↦
      hne (congr_arg Sum.inl (congr_arg Prod.fst (Sum.inl.inj h)))
  · exact disjoint_left.mpr fun _ hx h2 ↦ by rcases hx; simp [u11u12Blocks] at h2
  · exact disjoint_right.mpr fun _ hx h1 ↦ by rcases hx; simp [u11u12Blocks] at h1
  · refine disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [u11u12Blocks, Sum.elim_inr, mem_insert_iff, mem_singleton_iff] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      exact hne (congr_arg Sum.inr (congr_arg Prod.fst (Sum.inr.inj h)))

private lemma univ_subset_iUnion_u11u12Blocks (m₁ m₂ : ℕ) :
    (Set.univ : Set ((Fin m₁ × Fin 1) ⊕ (Fin m₂ × Fin 2))) ⊆ ⋃ b, u11u12Blocks m₁ m₂ b := by
  rintro (⟨i, k⟩ | ⟨j, k⟩) -
  · exact mem_iUnion.mpr ⟨Sum.inl i, by fin_cases k; simp [u11u12Blocks]⟩
  · exact mem_iUnion.mpr ⟨Sum.inr j, by fin_cases k <;> simp [u11u12Blocks]⟩

/-- Canonical direct sum `U_{1,1}^{⊕ m₁} ⊕ U_{1,2}^{⊕ m₂}` realized as a unit-capacity
partition matroid on `(Fin m₁ × Fin 1) ⊕ (Fin m₂ × Fin 2)` (paper line 346). -/
def u11u12DirectSum (m₁ m₂ : ℕ) : Matroid ((Fin m₁ × Fin 1) ⊕ (Fin m₂ × Fin 2)) :=
  Matroid.partitionMatroid Set.univ (u11u12Blocks m₁ m₂) (fun _ ↦ 1)
    (pairwise_disjoint_u11u12Blocks m₁ m₂)

/-- Ground set of `u11u12DirectSum m₁ m₂`. -/
@[simp]
lemma u11u12DirectSum_ground (m₁ m₂ : ℕ) :
    (u11u12DirectSum m₁ m₂).E = Set.univ := by
  rw [u11u12DirectSum, Matroid.partitionMatroid_ground]

/-- Independence characterization in `u11u12DirectSum m₁ m₂`: every singleton and doubleton block
contains at most one element of `I`. -/
lemma u11u12DirectSum_indep_iff (m₁ m₂ : ℕ)
    (I : Set ((Fin m₁ × Fin 1) ⊕ (Fin m₂ × Fin 2))) :
    (u11u12DirectSum m₁ m₂).Indep I ↔
      (∀ i : Fin m₁, (I ∩ {Sum.inl (i, 0)}).encard ≤ 1) ∧
        (∀ j : Fin m₂, (I ∩ {Sum.inr (j, 0), Sum.inr (j, 1)}).encard ≤ 1) := by
  simp only [u11u12DirectSum,
    Matroid.partitionMatroid_indep_iff_of_subset (univ_subset_iUnion_u11u12Blocks m₁ m₂),
    subset_univ, true_and, Nat.cast_one]
  exact ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩,
    fun ⟨h₁, h₂⟩ b ↦ Sum.rec h₁ h₂ b⟩

/-- `u11u12DirectSum m₁ m₂` is a finite matroid. -/
instance instFiniteU11U12DirectSum (m₁ m₂ : ℕ) : (u11u12DirectSum m₁ m₂).Finite :=
  inferInstance

/-- `u11u12DirectSum m₁ m₂` is loopless for all `m₁, m₂ : ℕ`. -/
instance instLooplessU11U12DirectSum (m₁ m₂ : ℕ) : (u11u12DirectSum m₁ m₂).Loopless := by
  refine ⟨eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  rw [← isLoop_iff, ← singleton_dep, dep_iff] at hx
  refine hx.1 ?_
  rw [u11u12DirectSum_indep_iff]
  exact ⟨fun _ ↦ (encard_le_encard inter_subset_left).trans (by simp),
    fun _ ↦ (encard_le_encard inter_subset_left).trans (by simp)⟩

private lemma disjoint_mapEmbedding_inl_inr {γ₁ γ₂ : Type*}
    (M₁ : Matroid γ₁) (M₂ : Matroid γ₂) :
    Disjoint (M₁.mapEmbedding Function.Embedding.inl).E
      (M₂.mapEmbedding Function.Embedding.inr).E := by
  rw [Matroid.mapEmbedding_ground_eq, Matroid.mapEmbedding_ground_eq, disjoint_left]
  rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
  simp at h

private noncomputable def matroidSum {γ₁ γ₂ : Type*}
    (M₁ : Matroid γ₁) (M₂ : Matroid γ₂) : Matroid (γ₁ ⊕ γ₂) :=
  (M₁.mapEmbedding Function.Embedding.inl).disjointSum
    (M₂.mapEmbedding Function.Embedding.inr)
    (disjoint_mapEmbedding_inl_inr M₁ M₂)

private lemma matroidSum_ground {γ₁ γ₂ : Type*} {M₁ : Matroid γ₁} {M₂ : Matroid γ₂}
    (h₁ : M₁.E = Set.univ) (h₂ : M₂.E = Set.univ) :
    (matroidSum M₁ M₂).E = Set.univ := by
  simp only [matroidSum, disjointSum_ground_eq, Matroid.mapEmbedding_ground_eq,
    h₁, h₂, image_univ]
  ext (x | y) <;> simp

private lemma matroidSum_indep_iff {γ₁ γ₂ : Type*} {M₁ : Matroid γ₁} {M₂ : Matroid γ₂}
    (h₁ : M₁.E = Set.univ) (h₂ : M₂.E = Set.univ) (J : Set (γ₁ ⊕ γ₂)) :
    (matroidSum M₁ M₂).Indep J ↔
      M₁.Indep (Sum.inl ⁻¹' J) ∧ M₂.Indep (Sum.inr ⁻¹' J) := by
  have hEU : (M₁.mapEmbedding Function.Embedding.inl).E ∪
      (M₂.mapEmbedding Function.Embedding.inr).E = Set.univ := by
    simpa [matroidSum, disjointSum_ground_eq] using matroidSum_ground h₁ h₂
  rw [matroidSum, Matroid.disjointSum_indep_iff, hEU, and_iff_left (subset_univ J)]
  have hL : (M₁.mapEmbedding Function.Embedding.inl).Indep
      (J ∩ (M₁.mapEmbedding Function.Embedding.inl).E) ↔ M₁.Indep (Sum.inl ⁻¹' J) := by
    rw [Matroid.mapEmbedding_indep_iff, Matroid.mapEmbedding_ground_eq, h₁, image_univ]
    have hinl : Function.Embedding.inl ⁻¹' (J ∩ range Function.Embedding.inl) =
        Sum.inl ⁻¹' J := by ext x; simp
    rw [hinl, and_iff_left inter_subset_right]
  have hR : (M₂.mapEmbedding Function.Embedding.inr).Indep
      (J ∩ (M₂.mapEmbedding Function.Embedding.inr).E) ↔ M₂.Indep (Sum.inr ⁻¹' J) := by
    rw [Matroid.mapEmbedding_indep_iff, Matroid.mapEmbedding_ground_eq, h₂, image_univ]
    have hinr : Function.Embedding.inr ⁻¹' (J ∩ range Function.Embedding.inr) =
        Sum.inr ⁻¹' J := by ext y; simp
    rw [hinr, and_iff_left inter_subset_right]
  rw [hL, hR]

private lemma isGaussoid_of_equiv_sum {γ₁ γ₂ δ : Type*} [Finite γ₁] [Finite γ₂]
    {M₁ : Matroid γ₁} {M₂ : Matroid γ₂} {N : Matroid δ}
    (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ) (hEN : N.E = Set.univ)
    (e : (γ₁ ⊕ γ₂) ≃ δ)
    (hind : ∀ I : Set δ,
      (M₁.Indep ((fun x ↦ e (Sum.inl x)) ⁻¹' I) ∧ M₂.Indep ((fun y ↦ e (Sum.inr y)) ⁻¹' I)) ↔
        N.Indep I)
    (hG₁ : (matroidCI M₁).IsGaussoid) (hG₂ : (matroidCI M₂).IsGaussoid) :
    (matroidCI N).IsGaussoid := by
  have hpreL : ∀ I : Set δ, Sum.inl ⁻¹' (e.symm '' I) = (fun x ↦ e (Sum.inl x)) ⁻¹' I := fun I ↦ by
    ext x; simp only [mem_preimage, mem_image]
    refine ⟨fun ⟨y, hyI, hy⟩ ↦ ?_, fun hx ↦ ⟨e (Sum.inl x), hx, e.symm_apply_apply _⟩⟩
    have h := congr_arg e hy; rw [e.apply_symm_apply] at h; exact h ▸ hyI
  have hpreR : ∀ I : Set δ, Sum.inr ⁻¹' (e.symm '' I) = (fun y ↦ e (Sum.inr y)) ⁻¹' I := fun I ↦ by
    ext y; simp only [mem_preimage, mem_image]
    refine ⟨fun ⟨z, hzI, hz⟩ ↦ ?_, fun hy ↦ ⟨e (Sum.inr y), hy, e.symm_apply_apply _⟩⟩
    have h := congr_arg e hz; rw [e.apply_symm_apply] at h; exact h ▸ hzI
  have hmap : (matroidSum M₁ M₂).mapEquiv e = N := by
    refine ext_indep ?_ fun I _ ↦ ?_
    · rw [Matroid.mapEquiv_ground_eq, matroidSum_ground hE₁ hE₂, image_univ,
        e.surjective.range_eq, hEN]
    · rw [Matroid.mapEquiv_indep_iff, matroidSum_indep_iff hE₁ hE₂, hpreL, hpreR, hind]
  exact isGaussoid_matroidCI_of_isIso ⟨Matroid.Iso.ofEquiv hmap⟩
    (isGaussoid_matroidCI_disjointSum (disjoint_mapEmbedding_inl_inr M₁ M₂)
      (isGaussoid_matroidCI_mapEmbedding _ hG₁) (isGaussoid_matroidCI_mapEmbedding _ hG₂))

private lemma encard_preimage_inter_eq {γ δ : Type*} {g : γ → δ} (hg : Function.Injective g)
    (I : Set δ) (B : Set γ) :
    (g ⁻¹' I ∩ B).encard = (I ∩ g '' B).encard := by
  rw [← hg.encard_image]
  congr 1; ext y; simp only [mem_image, mem_inter_iff, mem_preimage]
  exact ⟨fun ⟨x, ⟨hxI, hxB⟩, hxy⟩ ↦ ⟨hxy ▸ hxI, x, hxB, hxy⟩,
    fun ⟨hyI, x, hxB, hxy⟩ ↦ ⟨x, ⟨hxy.symm ▸ hyI, hxB⟩, hxy⟩⟩

/-- Every canonical direct sum `U_{1,1}^{⊕ m₁} ⊕ U_{1,2}^{⊕ m₂}` has a gaussoid CI-structure
(paper lines 349–352). -/
theorem isGaussoid_matroidCI_u11u12DirectSum (m₁ m₂ : ℕ) :
    (matroidCI (u11u12DirectSum m₁ m₂)).IsGaussoid := by
  induction m₁ with
  | zero =>
    induction m₂ with
    | zero =>
      refine CIStructure.isGaussoid_of_subsingleton_or_pair fun i _ _ _ _ _ ↦ ?_
      rcases i with ⟨i, _⟩ | ⟨i, _⟩ <;> exact Fin.elim0 i
    | succ m₂ ih =>
      let e₀ : ((Fin 0 × Fin 1) ⊕ (Fin m₂ × Fin 2)) ⊕ Fin 2 ≃
          (Fin 0 × Fin 1) ⊕ (Fin (m₂ + 1) × Fin 2) :=
        { toFun := Sum.elim (Sum.elim (fun p ↦ Fin.elim0 p.1) fun p ↦ Sum.inr (p.1.castSucc, p.2))
            fun k ↦ Sum.inr (Fin.last m₂, k)
          invFun := Sum.elim (fun p ↦ Fin.elim0 p.1) fun p ↦
            Fin.lastCases (Sum.inr p.2) (fun j' ↦ Sum.inl (Sum.inr (j', p.2))) p.1
          left_inv := fun
            | Sum.inl (Sum.inl (i, _)) => Fin.elim0 i
            | Sum.inl (Sum.inr (_, _)) | Sum.inr _ => by simp
          right_inv := fun
            | Sum.inl (i, _) => Fin.elim0 i
            | Sum.inr (j, _) => Fin.lastCases (by simp) (fun _ ↦ by simp) j }
      refine isGaussoid_of_equiv_sum (u11u12DirectSum_ground 0 m₂) (unif_ground 1 2)
        (u11u12DirectSum_ground 0 (m₂ + 1)) e₀ (fun I ↦ ?_) ih isGaussoid_matroidCI_unif_one_two
      rw [u11u12DirectSum_indep_iff, u11u12DirectSum_indep_iff, Matroid.unif_indep_iff]
      have hgL : Function.Injective (fun x ↦ e₀ (Sum.inl x)) :=
        e₀.injective.comp Sum.inl_injective
      have hgR : Function.Injective (fun y ↦ e₀ (Sum.inr y)) :=
        e₀.injective.comp Sum.inr_injective
      have hlast_img : (fun y : Fin 2 ↦ e₀ (Sum.inr y)) '' Set.univ =
          {Sum.inr (Fin.last m₂, 0), Sum.inr (Fin.last m₂, 1)} := by
        ext z; simp only [mem_image, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨k, hk⟩ ↦ by subst hk; fin_cases k <;> simp [e₀],
          fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
      have hcast_img : ∀ j' : Fin m₂,
          (fun x ↦ e₀ (Sum.inl x)) '' {Sum.inr (j', 0), Sum.inr (j', 1)} =
            {Sum.inr (j'.castSucc, 0), Sum.inr (j'.castSucc, 1)} := fun _ ↦ by ext z; simp [e₀]
      have hR_eq : ((fun y ↦ e₀ (Sum.inr y)) ⁻¹' I).encard =
          (I ∩ {Sum.inr (Fin.last m₂, 0), Sum.inr (Fin.last m₂, 1)}).encard := by
        rw [← inter_univ (_ ⁻¹' I), encard_preimage_inter_eq hgR, hlast_img]
      constructor
      · rintro ⟨⟨_, hcap₁⟩, hcap₂⟩
        refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.lastCases (by rwa [← hR_eq]) (fun j' ↦ ?_) j⟩
        rw [← hcast_img j', ← encard_preimage_inter_eq hgL]; exact hcap₁ j'
      · rintro ⟨_, hcap⟩
        refine ⟨⟨fun i ↦ Fin.elim0 i, fun j' ↦ ?_⟩, by rw [hR_eq]; exact hcap (Fin.last m₂)⟩
        rw [encard_preimage_inter_eq hgL, hcast_img j']; exact hcap j'.castSucc
  | succ m₁ ih =>
    let e₁ : ((Fin m₁ × Fin 1) ⊕ (Fin m₂ × Fin 2)) ⊕ Fin 1 ≃
        (Fin (m₁ + 1) × Fin 1) ⊕ (Fin m₂ × Fin 2) :=
      { toFun := Sum.elim (Sum.elim (fun p ↦ Sum.inl (p.1.castSucc, p.2)) Sum.inr)
          fun k ↦ Sum.inl (Fin.last m₁, k)
        invFun := Sum.elim
          (fun p ↦ Fin.lastCases (Sum.inr p.2) (fun i' ↦ Sum.inl (Sum.inl (i', p.2))) p.1)
          (Sum.inl ∘ Sum.inr)
        left_inv := fun
          | Sum.inl (Sum.inl (_, _)) | Sum.inl (Sum.inr (_, _)) | Sum.inr _ => by simp
        right_inv := fun
          | Sum.inl (i, _) => Fin.lastCases (by simp) (fun _ ↦ by simp) i
          | Sum.inr (_, _) => by simp }
    refine isGaussoid_of_equiv_sum (u11u12DirectSum_ground m₁ m₂) (unif_ground 1 1)
      (u11u12DirectSum_ground (m₁ + 1) m₂) e₁ (fun I ↦ ?_) ih isGaussoid_matroidCI_unif_one_one
    rw [u11u12DirectSum_indep_iff, u11u12DirectSum_indep_iff, Matroid.unif_indep_iff]
    have hgL : Function.Injective (fun x ↦ e₁ (Sum.inl x)) :=
      e₁.injective.comp Sum.inl_injective
    have hgR : Function.Injective (fun y ↦ e₁ (Sum.inr y)) :=
      e₁.injective.comp Sum.inr_injective
    have hlast_img : (fun y : Fin 1 ↦ e₁ (Sum.inr y)) '' Set.univ =
        {Sum.inl (Fin.last m₁, 0)} := by
      ext z; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ by subst hk; fin_cases k; rfl, fun h ↦ ⟨0, h.symm⟩⟩
    have hcast_img : ∀ i' : Fin m₁,
        (fun x ↦ e₁ (Sum.inl x)) '' {Sum.inl (i', 0)} = {Sum.inl (i'.castSucc, 0)} :=
      fun _ ↦ by simp [e₁]
    have hdoub_img : ∀ j : Fin m₂,
        (fun x ↦ e₁ (Sum.inl x)) '' {Sum.inr (j, 0), Sum.inr (j, 1)} =
          {Sum.inr (j, 0), Sum.inr (j, 1)} := fun _ ↦ by ext z; simp [e₁]
    have hR_eq : ((fun y ↦ e₁ (Sum.inr y)) ⁻¹' I).encard =
        (I ∩ {Sum.inl (Fin.last m₁, 0)}).encard := by
      rw [← inter_univ (_ ⁻¹' I), encard_preimage_inter_eq hgR, hlast_img]
    constructor
    · rintro ⟨⟨hcap₁, hcap₂⟩, hcapR⟩
      refine ⟨?_, fun j ↦ ?_⟩
      · intro i; refine Fin.lastCases (by rwa [← hR_eq]) (fun i' ↦ ?_) i
        rw [← hcast_img i', ← encard_preimage_inter_eq hgL]; exact hcap₁ i'
      · rw [← hdoub_img j, ← encard_preimage_inter_eq hgL]; exact hcap₂ j
    · rintro ⟨hcap₁, hcap₂⟩
      refine ⟨⟨?_, ?_⟩, by rw [hR_eq]; exact hcap₁ (Fin.last m₁)⟩
      · intro i'; rw [encard_preimage_inter_eq hgL, hcast_img i']; exact hcap₁ i'.castSucc
      · intro j; rw [encard_preimage_inter_eq hgL, hdoub_img j]; exact hcap₂ j

end CanonicalDirectSum

/-! ### 2. Section 4 Proposition: Classification of Gaussoid Matroids -/

section Classification

variable {α : Type*}

/-- **Section 4 Proposition** (paper lines 345–363): for a finite loopless matroid `M`, `[[M]]`
is a gaussoid if and only if `M` is isomorphic to a direct sum `U_{1,1}^{⊕ m₁} ⊕ U_{1,2}^{⊕ m₂}`
of copies of the uniform matroids `U_{1,1}` and `U_{1,2}`. -/
theorem matroidCI_isGaussoid_iff (M : Matroid α) [M.Finite] [M.Loopless] :
    (matroidCI M).IsGaussoid ↔ ∃ m₁ m₂ : ℕ, M.IsIso (u11u12DirectSum m₁ m₂) := by
  classical
  constructor
  · intro hG
    have hMat : (matroidCI M).IsMatroidCI := matroidCI_isMatroidCI M
    let R : α → α → Prop := fun x y ↦ x ∈ M.E ∧ y ∈ M.E ∧ (x = y ∨ (matroidCI M).Dep x y ∅)
    have hR_trans : ∀ {x y z : α}, R x y → R y z → R x z := by
      rintro x y z ⟨hxE, hyE, rfl | hxy_dep⟩ ⟨_, hzE, rfl | hyz_dep⟩
      · exact ⟨hxE, hyE, Or.inl rfl⟩
      · exact ⟨hxE, hzE, Or.inr hyz_dep⟩
      · exact ⟨hxE, hyE, Or.inr hxy_dep⟩
      · refine ⟨hxE, hzE, Or.inl (by_contra fun hxz ↦ hyz_dep.2 ?_)⟩
        exact gaussoid_claim3 hMat hG.2.1 (mem_ciStatements_mkStmt_iff.mp hxy_dep.1).1.symm
          (mem_ciStatements_mkStmt_iff.mp hyz_dep.1).1 hxz hyE hxE hzE
          (((matroidCI M).dep_comm x y ∅).mp hxy_dep)
    let cls : α → Finset α := fun x ↦ M.ground_finite.toFinset.filter fun y ↦ R x y
    have hcls_mem : ∀ {x y : α}, y ∈ cls x ↔ R x y := fun {x y} ↦ by
      simp only [cls, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩
    have hcls_card : ∀ x ∈ M.E, (cls x).card = 1 ∨ (cls x).card = 2 := by
      intro x hxE
      have hx_in : x ∈ cls x := hcls_mem.mpr ⟨hxE, hxE, Or.inl rfl⟩
      by_cases hother : ∃ y ∈ cls x, y ≠ x
      · obtain ⟨y, hy_in, hyx⟩ := hother
        have hcls_eq : cls x = {x, y} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (· ▸ hx_in) (· ▸ hy_in)⟩
          obtain ⟨_, hzE, rfl | hxz_dep⟩ := hcls_mem.mp hz
          · exact Or.inl rfl
          · obtain ⟨_, hyE, hxy⟩ := hcls_mem.mp hy_in
            refine Or.inr (by_contra fun hzy ↦ hxz_dep.2 ?_)
            exact gaussoid_claim3 hMat hG.2.1 hyx.symm
              (mem_ciStatements_mkStmt_iff.mp hxz_dep.1).1 (Ne.symm hzy) hxE hyE hzE
              (hxy.resolve_left hyx.symm)
        exact Or.inr (hcls_eq ▸ Finset.card_pair hyx.symm)
      · push Not at hother
        have hcls_eq : cls x = {x} := Finset.ext fun z ↦
          ⟨fun hz ↦ Finset.mem_singleton.mpr (hother z hz),
            fun hz ↦ Finset.mem_singleton.mp hz ▸ hx_in⟩
        exact Or.inl (hcls_eq ▸ Finset.card_singleton x)
    let blocks : Finset (Finset α) := M.ground_finite.toFinset.image cls
    let singletons : Finset (Finset α) := blocks.filter fun B ↦ B.card = 1
    let doubletons : Finset (Finset α) := blocks.filter fun B ↦ B.card = 2
    have hblocks_eq : blocks = singletons ∪ doubletons := by
      ext B
      simp only [blocks, singletons, doubletons, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image, Set.Finite.mem_toFinset]
      exact ⟨fun ⟨x, hxE, hB⟩ ↦ (hcls_card x hxE).elim
        (fun h1 ↦ Or.inl ⟨⟨x, hxE, hB⟩, hB ▸ h1⟩) (fun h2 ↦ Or.inr ⟨⟨x, hxE, hB⟩, hB ▸ h2⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hcls_eq_of_mem : ∀ {x y : α}, y ∈ cls x → cls y = cls x := fun {x y} hy ↦ by
      ext z; rw [hcls_mem, hcls_mem]
      have hxy := hcls_mem.mp hy
      have hyx : R y x := ⟨hxy.2.1, hxy.1, hxy.2.2.elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr (((matroidCI M).dep_comm x y ∅).mp h))⟩
      exact ⟨fun hyz ↦ hR_trans hxy hyz, fun hxz ↦ hR_trans hyx hxz⟩
    have hblock_sub : ∀ B ∈ blocks, ∀ x ∈ B, x ∈ M.E := fun B hB x hxB ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB; exact (hcls_mem.mp hxB).2.1
    have hindep_of_cap_one : ∀ (n : ℕ) (I : Finset α), I.card = n →
        (I : Set α) ⊆ M.E → (∀ B ∈ blocks, (I ∩ B).card ≤ 1) → M.Indep (I : Set α) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro I hIcard hIE hcap
        rcases le_or_gt n 1 with hle1 | hgt1
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
          · rw [Finset.card_eq_zero.mp hIcard]; simp
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hIcard
            simp only [Finset.coe_singleton] at hIE ⊢
            exact (M.isNonloop_of_loopless (hIE (mem_singleton x))).indep
        · obtain ⟨i, hiI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
          obtain ⟨j, hjI'⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem hiI]; omega : 0 < (I.erase i).card)
          have hij : i ≠ j := (Finset.ne_of_mem_erase hjI').symm
          have hjI : j ∈ I := Finset.mem_of_mem_erase hjI'
          let K := (I.erase i).erase j
          have hI_eq : I = insert i (insert j K) := by
            simp only [K]; rw [Finset.insert_erase hjI', Finset.insert_erase hiI]
          have hiK : i ∉ K := by simp [K]
          have hjK : j ∉ K := by simp [K]
          have hKcard : K.card + 2 = n := by
            rw [hI_eq, Finset.card_insert_of_notMem (by simp [hij, hiK]),
              Finset.card_insert_of_notMem hjK] at hIcard; omega
          have hiE : i ∈ M.E := hIE (Finset.mem_coe.mpr hiI)
          have hjE : j ∈ M.E := hIE (Finset.mem_coe.mpr hjI)
          have hKE : (K : Set α) ⊆ M.E := fun x hx ↦ hIE (Finset.mem_coe.mpr
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          have hsub_ind : ∀ S : Finset α, S ⊆ I → S.card < n → M.Indep (S : Set α) :=
            fun S hSI hlt ↦ ih S.card hlt S rfl (fun x hx ↦ hIE (Finset.mem_coe.mpr (hSI hx)))
              fun B hB ↦ (Finset.card_le_card (Finset.inter_subset_inter_right hSI)).trans
                (hcap B hB)
          have hK_ind : M.Indep (K : Set α) := hsub_ind K (fun x hx ↦ hI_eq ▸
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) (by omega)
          have hiK_ind : M.Indep (insert i (K : Set α)) := by
            simpa using hsub_ind (insert i K) (fun x hx ↦ by
              rw [hI_eq]; simp only [Finset.mem_insert] at hx ⊢
              exact hx.elim Or.inl (Or.inr ∘ Or.inr))
              (by rw [Finset.card_insert_of_notMem hiK]; omega)
          have hjK_ind : M.Indep (insert j (K : Set α)) := by
            simpa using hsub_ind (insert j K) (fun x hx ↦ hI_eq ▸ Finset.mem_insert_of_mem hx)
              (by rw [Finset.card_insert_of_notMem hjK]; omega)
          have hij_empty : (matroidCI M).Indep i j ∅ := by
            have hmem := mem_ciStatements_mkStmt_iff.mpr
              ⟨hij, hiE, hjE, empty_subset _, notMem_empty _, notMem_empty _⟩
            by_contra hnot
            have hB_mem : cls i ∈ blocks :=
              Finset.mem_image.mpr ⟨i, M.ground_finite.mem_toFinset.mpr hiE, rfl⟩
            have hsub2 : ({i, j} : Finset α) ⊆ I ∩ cls i := fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_inter.mpr ⟨hiI, hcls_mem.mpr ⟨hiE, hiE, Or.inl rfl⟩⟩
              · rw [Finset.mem_singleton.mp hx']
                exact Finset.mem_inter.mpr ⟨hjI, hcls_mem.mpr ⟨hiE, hjE, Or.inr ⟨hmem, hnot⟩⟩⟩
            have hle := (Finset.card_le_card hsub2).trans (hcap (cls i) hB_mem)
            rw [Finset.card_pair hij] at hle; omega
          have hij_K : (matroidCI M).Indep i j (K : Set α) :=
            (gaussoid_indep_of_finite_iff_indep_empty hMat hG.2.1 hG.2.2.1 K.finite_toSet
              hij hiE hjE hKE (by simpa using hiK) (by simpa using hjK)).mpr hij_empty
          rw [matroidCI_indep_iff] at hij_K
          have hrk_K := hK_ind.rk_eq_ncard
          have hrk_iK := hiK_ind.rk_eq_ncard
          have hrk_jK := hjK_ind.rk_eq_ncard
          rw [ncard_insert_of_notMem (by simpa using hiK) K.finite_toSet] at hrk_iK
          rw [ncard_insert_of_notMem (by simpa using hjK) K.finite_toSet] at hrk_jK
          have h1 : (I : Set α) = insert i (insert j (K : Set α)) := by
            rw [hI_eq, Finset.coe_insert, Finset.coe_insert]
          have hncard_I : (I : Set α).ncard = (K : Set α).ncard + 2 := by
            rw [h1, ncard_insert_of_notMem (by simp [hij, hiK]) (K.finite_toSet.insert j),
              ncard_insert_of_notMem (by simpa using hjK) K.finite_toSet]
          have hrk_I : M.rk (I : Set α) = (I : Set α).ncard := by
            rw [hncard_I, h1]; have := hij_K.2; omega
          obtain ⟨J, hJ⟩ := M.exists_isBasis (I : Set α) hIE
          have hJ_eq : J = (I : Set α) := eq_of_subset_of_ncard_le hJ.subset
            (by rw [← hJ.rk_eq_ncard, hrk_I]) I.finite_toSet
          exact hJ_eq ▸ hJ.indep
    have hcap_one_of_indep : ∀ {I : Set α}, M.Indep I →
        ∀ B ∈ blocks, (I ∩ (B : Set α)).encard ≤ 1 := by
      intro I hI B hB
      rw [encard_le_one_iff]
      rintro x y ⟨hxI, hxB⟩ ⟨hyI, hyB⟩
      by_contra hxy
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
      rw [← hcls_eq_of_mem (Finset.mem_coe.mp hxB)] at hyB
      obtain ⟨hxE, hyE, hRxy⟩ := hcls_mem.mp (Finset.mem_coe.mp hyB)
      have hrk := (hI.subset (pair_subset hxI hyI)).rk_eq_ncard
      rw [ncard_pair hxy] at hrk
      have hnot : ¬ (matroidCI M).Indep x y ∅ := (hRxy.resolve_left hxy).2
      apply hnot
      rw [matroidCI_indep_iff, mem_ciStatements_mkStmt_iff]
      refine ⟨⟨hxy, hxE, hyE, empty_subset _, notMem_empty _, notMem_empty _⟩, ?_⟩
      rw [insert_empty_eq x, insert_empty_eq y, show insert x ({y} : Set α) = {x, y} from rfl, hrk,
        ((M.isNonloop_of_loopless hxE).indep).rk_eq_ncard,
        ((M.isNonloop_of_loopless hyE).indep).rk_eq_ncard,
        ncard_singleton, ncard_singleton, M.rk_empty]
    let m₁ := singletons.card
    let m₂ := doubletons.card
    let eSing : singletons ≃ Fin m₁ := singletons.equivFin
    let eDoub : doubletons ≃ Fin m₂ := doubletons.equivFin
    have hB_sing_mem : ∀ B ∈ singletons, B ∈ blocks := fun B hB ↦
      hblocks_eq ▸ Finset.mem_union_left _ hB
    have hB_doub_mem : ∀ B ∈ doubletons, B ∈ blocks := fun B hB ↦
      hblocks_eq ▸ Finset.mem_union_right _ hB
    have hsing_ex : ∀ B : singletons, ∃ a, B.1 = {a} := fun B ↦
      Finset.card_eq_one.mp (Finset.mem_filter.mp B.2).2
    let singElem : singletons → M.E := fun B ↦
      let a := (hsing_ex B).choose
      have ha : B.1 = {a} := (hsing_ex B).choose_spec
      ⟨a, hblock_sub B.1 (hB_sing_mem B.1 B.2) a (ha ▸ Finset.mem_singleton_self a)⟩
    have hsing_eq : ∀ B : singletons, B.1 = {(singElem B).1} := fun B ↦ (hsing_ex B).choose_spec
    have hdoub_ex : ∀ B : doubletons, ∃ a b, a ≠ b ∧ B.1 = {a, b} := fun B ↦
      Finset.card_eq_two.mp (Finset.mem_filter.mp B.2).2
    let doubElem : doubletons → Fin 2 → M.E := fun B k ↦
      let a := (hdoub_ex B).choose
      let b := (hdoub_ex B).choose_spec.choose
      have hBeq : B.1 = {a, b} := (hdoub_ex B).choose_spec.choose_spec.2
      if k = 0 then
        ⟨a, hblock_sub B.1 (hB_doub_mem B.1 B.2) a (hBeq ▸ Finset.mem_insert_self a {b})⟩
      else
        ⟨b, hblock_sub B.1 (hB_doub_mem B.1 B.2) b
          (hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
    have hdoub_eq : ∀ B : doubletons, B.1 = {(doubElem B 0).1, (doubElem B 1).1} := fun B ↦ by
      simpa [doubElem] using (hdoub_ex B).choose_spec.choose_spec.2
    have hdoub_ne : ∀ B : doubletons, doubElem B 0 ≠ doubElem B 1 := fun B h ↦
      (hdoub_ex B).choose_spec.choose_spec.1 (by simpa [doubElem] using congr_arg Subtype.val h)
    let fTo : M.E → (u11u12DirectSum m₁ m₂).E := fun x ↦
      let B := cls x.1
      have hB_blk : B ∈ blocks :=
        Finset.mem_image.mpr ⟨x.1, M.ground_finite.mem_toFinset.mpr x.2, rfl⟩
      if h1 : B.card = 1 then
        ⟨Sum.inl (eSing ⟨B, Finset.mem_filter.mpr ⟨hB_blk, h1⟩⟩, 0),
          (u11u12DirectSum_ground m₁ m₂).symm ▸ mem_univ _⟩
      else
        let h2 : B.card = 2 := (hcls_card x.1 x.2).resolve_left h1
        let Bd : doubletons := ⟨B, Finset.mem_filter.mpr ⟨hB_blk, h2⟩⟩
        let k : Fin 2 := if x = doubElem Bd 0 then 0 else 1
        ⟨Sum.inr (eDoub Bd, k), (u11u12DirectSum_ground m₁ m₂).symm ▸ mem_univ _⟩
    let fInv : (u11u12DirectSum m₁ m₂).E → M.E
      | ⟨Sum.inl (i, _), _⟩ => singElem (eSing.symm i)
      | ⟨Sum.inr (j, k), _⟩ => doubElem (eDoub.symm j) k
    let f : M.E ≃ (u11u12DirectSum m₁ m₂).E :=
      { toFun := fTo
        invFun := fInv
        left_inv := fun x ↦ by
          dsimp only [fTo]
          set B := cls x.1
          have hB_blk : B ∈ blocks :=
            Finset.mem_image.mpr ⟨x.1, M.ground_finite.mem_toFinset.mpr x.2, rfl⟩
          have hxB : x.1 ∈ B := hcls_mem.mpr ⟨x.2, x.2, Or.inl rfl⟩
          split_ifs with h1 hx0
          · dsimp only [fInv]; rw [Equiv.symm_apply_apply eSing]
            let Bs : singletons := ⟨B, Finset.mem_filter.mpr ⟨hB_blk, h1⟩⟩
            have hse := hsing_eq Bs; change x.1 ∈ Bs.1 at hxB
            rw [hse, Finset.mem_singleton] at hxB; exact Subtype.ext hxB.symm
          · dsimp only [fInv]; rw [Equiv.symm_apply_apply eDoub]; exact hx0.symm
          · dsimp only [fInv]; rw [Equiv.symm_apply_apply eDoub]
            set Bd : doubletons :=
              ⟨B, Finset.mem_filter.mpr ⟨hB_blk, (hcls_card x.1 x.2).resolve_left h1⟩⟩
            have hde := hdoub_eq Bd; change x.1 ∈ Bd.1 at hxB
            rw [hde, Finset.mem_insert, Finset.mem_singleton] at hxB
            exact hxB.elim (fun hx0' ↦ (hx0 (Subtype.ext hx0')).elim)
              (fun hx1' ↦ Subtype.ext hx1'.symm)
        right_inv := fun y ↦ by
          rcases y with ⟨⟨i, k⟩ | ⟨j, k⟩, _⟩
          · fin_cases k; dsimp only [fTo, fInv]; set B := eSing.symm i
            have hcls_B : cls (singElem B).1 = B.1 := by
              have hsing_mem : (singElem B).1 ∈ B.1 := (hsing_eq B) ▸ Finset.mem_singleton_self _
              obtain ⟨z, _, hz_eq⟩ := Finset.mem_image.mp (hB_sing_mem B.1 B.2)
              exact (hcls_eq_of_mem (hz_eq ▸ hsing_mem)).trans hz_eq
            have h1 : (cls (singElem B).1).card = 1 := hcls_B ▸ (Finset.mem_filter.mp B.2).2
            simp only [h1, ↓reduceDIte]
            have hBeq : ∀ p, (⟨cls (singElem B).1, p⟩ : singletons) = B :=
              fun _ ↦ Subtype.ext hcls_B
            ext; simp only [Sum.inl.injEq, Prod.mk.injEq]
            exact ⟨by rw [hBeq, Equiv.apply_symm_apply], rfl⟩
          · dsimp only [fTo, fInv]; set B := eDoub.symm j
            have hcls_B : cls (doubElem B k).1 = B.1 := by
              have hdoub_mem : (doubElem B k).1 ∈ B.1 := by rw [hdoub_eq B]; fin_cases k <;> simp
              obtain ⟨z, _, hz_eq⟩ := Finset.mem_image.mp (hB_doub_mem B.1 B.2)
              exact (hcls_eq_of_mem (hz_eq ▸ hdoub_mem)).trans hz_eq
            have h2 : (cls (doubElem B k).1).card = 2 := hcls_B ▸ (Finset.mem_filter.mp B.2).2
            have h1 : ¬ (cls (doubElem B k).1).card = 1 := by omega
            simp only [h1, ↓reduceDIte]
            have hBeq : ∀ p, (⟨cls (doubElem B k).1, p⟩ : doubletons) = B :=
              fun _ ↦ Subtype.ext hcls_B
            ext; simp only [Sum.inr.injEq, Prod.mk.injEq]
            refine ⟨by rw [hBeq, Equiv.apply_symm_apply], ?_⟩
            rw [hBeq]; fin_cases k
            · simp
            · simp [Ne.symm (hdoub_ne B)] }
    have hmemE : ∀ z, z ∈ (u11u12DirectSum m₁ m₂).E :=
      fun z ↦ (u11u12DirectSum_ground m₁ m₂).symm ▸ mem_univ z
    have hf_sing : ∀ B : singletons, f (singElem B) = ⟨Sum.inl (eSing B, 0), hmemE _⟩ :=
      fun B ↦ by simpa [f, fInv] using f.right_inv ⟨Sum.inl (eSing B, 0), hmemE _⟩
    have hf_doub : ∀ (B : doubletons) (k : Fin 2),
        f (doubElem B k) = ⟨Sum.inr (eDoub B, k), hmemE _⟩ :=
      fun B k ↦ by simpa [f, fInv] using f.right_inv ⟨Sum.inr (eDoub B, k), hmemE _⟩
    refine ⟨m₁, m₂, ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩⟩
    have hI_sub : ((↑) '' I : Set α) ⊆ M.E := by rintro _ ⟨x, _, rfl⟩; exact x.2
    rw [u11u12DirectSum_indep_iff]
    constructor
    · intro hI
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · let B := eSing.symm i
        have hB_img : (Subtype.val '' (f '' I)) ∩ {Sum.inl (i, 0)} ⊆
            (fun _ : α ↦ Sum.inl (i, 0)) '' (((↑) '' I : Set α) ∩ (B.1 : Set α)) := by
          rintro z ⟨⟨_, ⟨x, hxI, rfl⟩, rfl⟩, hzB⟩
          simp only [mem_singleton_iff] at hzB
          have hx_eq : x = singElem B := (f.symm_apply_apply x).symm.trans
            (congr_arg f.symm (Subtype.ext hzB : f x = ⟨Sum.inl (i, 0), hmemE _⟩))
          exact ⟨x.1, ⟨⟨x, hxI, rfl⟩, hx_eq ▸ hsing_eq B ▸ Finset.mem_singleton_self _⟩,
            hzB.symm⟩
        exact (encard_le_encard hB_img).trans
          ((encard_image_le _ _).trans (hcap_one_of_indep hI B.1 (hB_sing_mem B.1 B.2)))
      · let B := eDoub.symm j
        have hB_img : (Subtype.val '' (f '' I)) ∩ {Sum.inr (j, 0), Sum.inr (j, 1)} ⊆
            (fun z : M.E ↦ (f z).1) '' (I ∩ {x : M.E | x.1 ∈ B.1}) := by
          rintro z ⟨⟨_, ⟨x, hxI, rfl⟩, rfl⟩, hzB⟩
          refine ⟨x, ⟨hxI, ?_⟩, rfl⟩
          rcases mem_insert_iff.mp hzB with h0 | h1'
          · have hx_eq : x = doubElem B 0 := (f.symm_apply_apply x).symm.trans
              (congr_arg f.symm (Subtype.ext h0 : f x = ⟨Sum.inr (j, 0), hmemE _⟩))
            rw [hx_eq, hdoub_eq B]; simp
          · have h1 := mem_singleton_iff.mp h1'
            have hx_eq : x = doubElem B 1 := (f.symm_apply_apply x).symm.trans
              (congr_arg f.symm (Subtype.ext h1 : f x = ⟨Sum.inr (j, 1), hmemE _⟩))
            rw [hx_eq, hdoub_eq B]; simp
        have hsub_cap : (I ∩ {x : M.E | x.1 ∈ B.1}).encard ≤
            (((↑) '' I : Set α) ∩ (B.1 : Set α)).encard := by
          rw [← Subtype.val_injective.encard_image]
          refine encard_le_encard ?_; rintro _ ⟨x, ⟨hxI, hxB⟩, rfl⟩; exact ⟨⟨x, hxI, rfl⟩, hxB⟩
        exact (encard_le_encard hB_img).trans ((encard_image_le _ _).trans
          (hsub_cap.trans (hcap_one_of_indep hI B.1 (hB_doub_mem B.1 B.2))))
    · rintro ⟨hcap₁, hcap₂⟩
      have hIfin : ((↑) '' I : Set α).Finite := M.ground_finite.subset hI_sub
      rw [← hIfin.coe_toFinset]
      apply hindep_of_cap_one hIfin.toFinset.card hIfin.toFinset rfl (by rwa [hIfin.coe_toFinset])
      intro B hB
      rcases Finset.mem_union.mp (hblocks_eq ▸ hB) with hB1 | hB2
      · let Bs : singletons := ⟨B, hB1⟩
        have hmap : ((hIfin.toFinset ∩ B : Finset α) : Set α) ⊆
            (fun _ : (Fin m₁ × Fin 1) ⊕ (Fin m₂ × Fin 2) ↦ (singElem Bs).1) ''
              (((↑) '' (f '' I) : Set _) ∩ {Sum.inl (eSing Bs, 0)}) := by
          intro z hz
          simp only [Finset.coe_inter, Set.Finite.coe_toFinset, mem_inter_iff] at hz
          obtain ⟨⟨x, hxI, rfl⟩, hzB⟩ := hz
          change x.1 ∈ Bs.1 at hzB; rw [hsing_eq Bs, Finset.mem_singleton] at hzB
          exact ⟨Sum.inl (eSing Bs, 0),
            ⟨⟨f x, ⟨x, hxI, rfl⟩, by rw [Subtype.ext hzB, hf_sing Bs]⟩, mem_singleton _⟩, hzB.symm⟩
        have henc : ((hIfin.toFinset ∩ B : Finset α) : Set α).encard ≤ 1 :=
          (encard_le_encard hmap).trans ((encard_image_le _ _).trans (hcap₁ (eSing Bs)))
        rwa [encard_coe_eq_coe_finsetCard, Nat.cast_le_one] at henc
      · let Bd : doubletons := ⟨B, hB2⟩
        have hmap : ((hIfin.toFinset ∩ B : Finset α) : Set α) ⊆
            (fun y : (Fin m₁ × Fin 1) ⊕ (Fin m₂ × Fin 2) ↦ (f.symm ⟨y, hmemE _⟩).1) ''
              (((↑) '' (f '' I) : Set _) ∩ {Sum.inr (eDoub Bd, 0), Sum.inr (eDoub Bd, 1)}) := by
          intro z hz
          simp only [Finset.coe_inter, Set.Finite.coe_toFinset, mem_inter_iff] at hz
          obtain ⟨⟨x, hxI, rfl⟩, hzB⟩ := hz
          change x.1 ∈ Bd.1 at hzB
          rw [hdoub_eq Bd, Finset.mem_insert, Finset.mem_singleton] at hzB
          rcases hzB with hz0 | hz1
          · refine ⟨Sum.inr (eDoub Bd, 0),
              ⟨⟨f x, ⟨x, hxI, rfl⟩, by rw [Subtype.ext hz0, hf_doub Bd 0]⟩, mem_insert _ _⟩, ?_⟩
            dsimp only; rw [← hf_doub Bd 0, f.symm_apply_apply]; exact hz0.symm
          · refine ⟨Sum.inr (eDoub Bd, 1),
              ⟨⟨f x, ⟨x, hxI, rfl⟩, by rw [Subtype.ext hz1, hf_doub Bd 1]⟩,
                mem_insert_of_mem _ (mem_singleton _)⟩, ?_⟩
            dsimp only; rw [← hf_doub Bd 1, f.symm_apply_apply]; exact hz1.symm
        have henc : ((hIfin.toFinset ∩ B : Finset α) : Set α).encard ≤ 1 :=
          (encard_le_encard hmap).trans ((encard_image_le _ _).trans (hcap₂ (eDoub Bd)))
        rwa [encard_coe_eq_coe_finsetCard, Nat.cast_le_one] at henc
  · rintro ⟨m₁, m₂, hIso⟩
    exact isGaussoid_matroidCI_of_isIso hIso.symm (isGaussoid_matroidCI_u11u12DirectSum m₁ m₂)

end Classification

/-! ### 3. Connected Matroids on `≥ 3` Elements and Concrete Witnesses -/

section ConnectedAndWitnesses

private lemma isSeparator_u11u12Blocks (m₁ m₂ : ℕ) (b₀ : Fin m₁ ⊕ Fin m₂) :
    (u11u12DirectSum m₁ m₂).IsSeparator (u11u12Blocks m₁ m₂ b₀) := by
  rw [Matroid.isSeparator_iff_indep, u11u12DirectSum_ground]
  refine ⟨subset_univ _, fun I ↦ ⟨fun hI ↦ ⟨hI.subset inter_subset_left, hI.subset sdiff_subset⟩,
    fun ⟨h1, h2⟩ ↦ ?_⟩⟩
  simp only [u11u12DirectSum,
    Matroid.partitionMatroid_indep_iff_of_subset (univ_subset_iUnion_u11u12Blocks m₁ m₂),
    subset_univ, true_and] at h1 h2 ⊢
  intro b
  by_cases hbb₀ : b = b₀
  · subst hbb₀
    have heq : (I ∩ u11u12Blocks m₁ m₂ b) ∩ u11u12Blocks m₁ m₂ b = I ∩ u11u12Blocks m₁ m₂ b :=
      inter_eq_left.mpr inter_subset_right
    simpa [heq] using h1 b
  · have hdisj : Disjoint (u11u12Blocks m₁ m₂ b) (u11u12Blocks m₁ m₂ b₀) :=
      pairwise_disjoint_u11u12Blocks m₁ m₂ hbb₀
    have heq : (I \ u11u12Blocks m₁ m₂ b₀) ∩ u11u12Blocks m₁ m₂ b = I ∩ u11u12Blocks m₁ m₂ b := by
      ext x
      simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨⟨hxI, _⟩, hxB⟩ ↦ ⟨hxI, hxB⟩,
        fun ⟨hxI, hxB⟩ ↦ ⟨⟨hxI, disjoint_left.mp hdisj hxB⟩, hxB⟩⟩
    simpa [heq] using h2 b

private lemma ncard_u11u12Blocks_le_two (m₁ m₂ : ℕ) (b₀ : Fin m₁ ⊕ Fin m₂) :
    (u11u12Blocks m₁ m₂ b₀).ncard ≤ 2 := by
  rcases b₀ with i | j
  · simp [u11u12Blocks]
  · dsimp only [u11u12Blocks, Sum.elim_inr]
    exact (ncard_insert_le _ _).trans (by simp)

/-- **Connected-matroid corollary** (confirming Mohammadi et al. and paper lines 343–344 for all
`n ≥ 3`): no connected loopless finite matroid `M` on `≥ 3` elements has a gaussoid CI-structure. -/
theorem not_isGaussoid_matroidCI_of_connected {α : Type*} (M : Matroid α)
    [M.Finite] [M.Loopless] [M.Connected] (hcard : 3 ≤ M.E.ncard) :
    ¬ (matroidCI M).IsGaussoid := by
  intro hG
  obtain ⟨m₁, m₂, ⟨e⟩⟩ := (matroidCI_isGaussoid_iff M).mp hG
  have hconn : (u11u12DirectSum m₁ m₂).Connected := e.connected_iff.mp ‹M.Connected›
  have hcard' : 3 ≤ (u11u12DirectSum m₁ m₂).E.ncard := by
    rwa [← e.image_ground, e.ncard_image Subset.rfl]
  have hne : (u11u12DirectSum m₁ m₂).E.Nonempty :=
    (ncard_pos (u11u12DirectSum m₁ m₂).ground_finite).mp (by omega)
  obtain ⟨x, -⟩ := hne
  obtain ⟨b₀, hxb₀⟩ := mem_iUnion.mp (univ_subset_iUnion_u11u12Blocks m₁ m₂ (mem_univ x))
  rcases hconn.eq_empty_or_eq_ground_of_isSeparator (isSeparator_u11u12Blocks m₁ m₂ b₀) with
    hemp | hgr
  · exact notMem_empty x (hemp ▸ hxb₀)
  · have hle := ncard_u11u12Blocks_le_two m₁ m₂ b₀
    rw [hgr] at hle
    omega

/-- The uniform matroid `U_{2,3}` is loopless. -/
theorem unif_two_three_loopless : (Matroid.unif 2 3).Loopless := by
  refine ⟨eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  rw [← isLoop_iff, ← singleton_dep, dep_iff, Matroid.unif_indep_iff] at hx
  exact hx.1 (by simp)

/-- The uniform matroid `U_{2,3}` is connected. -/
private lemma unif_two_three_connected : (Matroid.unif 2 3).Connected :=
  Matroid.unif_connected_iff.mpr (Or.inr ⟨by omega, by omega⟩)

/-- Concrete non-vacuity and sharpness witness on `3` elements (paper lines 343–346): `U_{2,3}` is
finite, loopless, and connected with `¬ [[U_{2,3}]].IsGaussoid`. -/
theorem unif_two_three_not_isGaussoid :
    (Matroid.unif 2 3).Finite ∧ (Matroid.unif 2 3).Loopless ∧
      (Matroid.unif 2 3).Connected ∧ ¬ (matroidCI (Matroid.unif 2 3)).IsGaussoid := by
  let _ : (Matroid.unif 2 3).Loopless := unif_two_three_loopless
  let _ : (Matroid.unif 2 3).Connected := unif_two_three_connected
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  apply not_isGaussoid_matroidCI_of_connected (Matroid.unif 2 3)
  simp [unif_ground]

/-- Concrete positive witness on `3` elements: `u11u12DirectSum 1 1` (`U_{1,1} ⊕ U_{1,2}`) is
finite, loopless, disconnected, and satisfies `(matroidCI (u11u12DirectSum 1 1)).IsGaussoid`. -/
theorem u11u12DirectSum_one_one_isGaussoid :
    (u11u12DirectSum 1 1).Finite ∧ (u11u12DirectSum 1 1).Loopless ∧
      ¬ (u11u12DirectSum 1 1).Connected ∧ (matroidCI (u11u12DirectSum 1 1)).IsGaussoid := by
  refine ⟨inferInstance, inferInstance, fun hconn ↦ ?_, isGaussoid_matroidCI_u11u12DirectSum 1 1⟩
  let _ : (u11u12DirectSum 1 1).Connected := hconn
  have hcard : 3 ≤ (u11u12DirectSum 1 1).E.ncard := by
    rw [u11u12DirectSum_ground, ncard_univ, Nat.card_eq_fintype_card]
    decide
  exact not_isGaussoid_matroidCI_of_connected (u11u12DirectSum 1 1) hcard
    (isGaussoid_matroidCI_u11u12DirectSum 1 1)

end ConnectedAndWitnesses

end Papers.arxiv_2303_06668
