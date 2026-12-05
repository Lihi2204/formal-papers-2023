module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.HyperplaneRestriction

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2308_09885.NBCAndZaslavsky
import Papers.arxiv_2308_09885.Zaslavsky

/-!
# Monotonicity of Whitney Numbers and Region Counts under Restriction

Formalization of Corollary 6.2 (`\label{restriction1}`, lines 804–848) of Hang Cai, Houshan Fu,
and Suijie Wang, *One-element Extensions of Hyperplane Arrangements* (`arXiv:2308.09885`), under
standard Lean axioms:

- **Whitney number monotonicity**: `corollary_6_2_whitney` proving
  `w_i^+(A / H_{α, a}) ≤ w_i^+(A / H_{α', a'})` and `W_i(A / H_{α, a}) ≤ W_i(A / H_{α', a'})`
  whenever `A` is essential and `X_{(α, a)} ⊆ X_{(α', a')}` in `L(Ã)`.
- **Region-count monotonicity**: `corollary_6_2_regionCount` proving
  `r(A / H_{α, a}) ≤ r(A / H_{α', a'})` over `ℝ`.
- **Combined Corollary 6.2**: `corollary_6_2` combining all three inequalities.

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`,
lines 804–848).
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### Corollary 6.2 (`\label{restriction1}`, lines 804–848) -/

section Corollary62

variable {F : Type*} [Field F] {d m : ℕ}

private lemma subset_hyp_of_subset_hyp'
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (j : Fin m) (hsub' : affineHyperplaneSet (hypPair α' a') ⊆ affineHyperplaneSet (A j)) :
    affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A j) := by
  by_cases hj0 : (A j).1 = 0
  · obtain ⟨x₀, hx₀⟩ := nonempty_affineHyperplaneSet_of_ne_zero
      (show dotForm α' ≠ 0 by rwa [ne_eq, dotForm_eq_zero_iff]) a'
    have hx₀' : x₀ ∈ affineHyperplaneSet (hypPair α' a') := by rwa [hypPair_def]
    have hx₀j := mem_affineHyperplaneSet_iff.mp (hsub' hx₀')
    rw [hj0, LinearMap.zero_apply] at hx₀j
    intro x _; rw [mem_affineHyperplaneSet_iff, hj0, LinearMap.zero_apply, hx₀j]
  · let Hj : AffineFlat A := flatOfHyperplane A j hj0
    have hdir_le : LinearMap.ker (dotForm α') ≤ dirSubspace Hj := by
      intro v hv
      obtain ⟨x₀, hx₀⟩ := nonempty_affineHyperplaneSet_of_ne_zero
        (show dotForm α' ≠ 0 by rwa [ne_eq, dotForm_eq_zero_iff]) a'
      have hx₀' : x₀ ∈ affineHyperplaneSet (hypPair α' a') := by rwa [hypPair_def]
      have hx₀_Hj : x₀ ∈ Hj.set := by
        dsimp only [Hj]; rw [set_flatOfHyperplane]; exact hsub' hx₀'
      have hx₀v' : x₀ + v ∈ affineHyperplaneSet (hypPair α' a') := by
        rw [hypPair_def, mem_affineHyperplaneSet_iff] at hx₀' ⊢
        rw [map_add, hx₀', LinearMap.mem_ker.mp hv, add_zero]
      have hx₀v_Hj : x₀ + v ∈ Hj.set := by
        dsimp only [Hj]; rw [set_flatOfHyperplane]; exact hsub' hx₀v'
      rw [dirSubspace_def]
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx₀v_Hj hx₀_Hj
    have hfin_Hj : finrank F (dirSubspace Hj) + 1 = d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (A j).1
      obtain ⟨w, hw⟩ : ∃ w : Fin d → F, (A j).1 w ≠ 0 := by
        by_contra h; push Not at h; exact hj0 (LinearMap.ext h)
      have htop : LinearMap.range (A j).1 = ⊤ :=
        Submodule.eq_top_iff'.mpr fun c ↦
          ⟨(c / (A j).1 w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
      rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
      have hdirHj : dirSubspace Hj = LinearMap.ker (A j).1 := by
        ext v
        rw [mem_dirSubspace_iff Hj, LinearMap.mem_ker]
        have hb : (A j).1 (basePoint Hj) = (A j).2 := by
          have hb0 : basePoint Hj ∈ Hj.set := basePoint_mem Hj
          dsimp only [Hj] at hb0
          rw [set_flatOfHyperplane, mem_affineHyperplaneSet_iff] at hb0
          exact hb0
        dsimp only [Hj]
        rw [set_flatOfHyperplane, mem_affineHyperplaneSet_iff, map_add, hb]
        exact ⟨fun h ↦ add_left_cancel (h.trans (add_zero _).symm), fun h ↦ by rw [h, add_zero]⟩
      rw [hdirHj]; omega
    have hfin_α' : finrank F (LinearMap.ker (dotForm α')) + 1 = d := by
      have h2 := finrank_dirSubspace_hypFlatInExtendArr A α' a' hα'
      rwa [dirSubspace_hypFlatInExtendArr] at h2
    have hdir_eq_α' : dirSubspace Hj = LinearMap.ker (dotForm α') :=
      (Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)).symm
    have hHj_eq : Hj.set = affineHyperplaneSet (hypPair α' a') := by
      refine Set.Subset.antisymm (fun x hxHj ↦ ?_) (by dsimp only [Hj]; rwa [set_flatOfHyperplane])
      obtain ⟨x₀, hx₀⟩ := nonempty_affineHyperplaneSet_of_ne_zero
        (show dotForm α' ≠ 0 by rwa [ne_eq, dotForm_eq_zero_iff]) a'
      have hx₀' : x₀ ∈ affineHyperplaneSet (hypPair α' a') := by rwa [hypPair_def]
      have hx₀_Hj : x₀ ∈ Hj.set := by
        dsimp only [Hj]; rw [set_flatOfHyperplane]; exact hsub' hx₀'
      have hxv_ker : x - x₀ ∈ LinearMap.ker (dotForm α') := by
        rw [← hdir_eq_α', dirSubspace_def]
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hxHj hx₀_Hj
      rw [hypPair_def, mem_affineHyperplaneSet_iff] at hx₀' ⊢
      have hk := LinearMap.mem_ker.mp hxv_ker
      rw [map_sub, sub_eq_zero] at hk
      exact hk.trans hx₀'
    have hdir_eq : dirSubspace Hj = ⨅ i ∈ arrLocalize A Hj, LinearMap.ker (A i).1 := by
      rw [dirSubspace_def]
      exact vectorSpan_affineFlat_eq_iInf_ker Hj.set_nonempty (iInter_arrLocalize_eq Hj)
    have hmem_span' :
        α' ∈ Submodule.span F (normalVec A '' (arrLocalize A Hj : Set (Fin m))) := by
      rw [mem_span_normalVec_iff_iInf_ker_le]; simp only [Finset.mem_coe]
      rw [← hdir_eq, hdir_eq_α']
    have hrank := lemma_3_1 hA hle Hj
    have hsup : Submodule.span F ((normalVec A '' (arrLocalize A Hj : Set (Fin m))) ∪ {α'}) =
        Submodule.span F (normalVec A '' (arrLocalize A Hj : Set (Fin m))) := by
      rw [Submodule.span_union, sup_eq_left, Submodule.span_singleton_le_iff_mem]; exact hmem_span'
    rw [hsup] at hrank
    have hmem_span := mem_span_normalVec_of_finrank_union_le hα hrank
    rw [mem_span_normalVec_iff_iInf_ker_le] at hmem_span; simp only [Finset.mem_coe] at hmem_span
    rw [← hdir_eq, hdir_eq_α'] at hmem_span
    have hfin_α : finrank F (LinearMap.ker (dotForm α)) + 1 = d := by
      have h2 := finrank_dirSubspace_hypFlatInExtendArr A α a hα
      rwa [dirSubspace_hypFlatInExtendArr] at h2
    have hker_eq : LinearMap.ker (dotForm α') = LinearMap.ker (dotForm α) :=
      Submodule.eq_of_le_of_finrank_eq hmem_span (by omega)
    obtain ⟨v₀, hv₀_zero, hv₀_Hj⟩ := exists_zeroFlat_mem_of_isEssentialArr hA Hj
    have hv₀_H : v₀ ∈ affineHyperplaneSet (hypPair α a) :=
      (lemma_3_2 hle ⟨hHj_eq ▸ hv₀_Hj, hv₀_zero⟩).1
    intro x hxH
    have hx_ker : x - v₀ ∈ LinearMap.ker (dotForm α') := by
      rw [hker_eq, LinearMap.mem_ker, map_sub]
      rw [mem_affineHyperplaneSet_hypPair] at hxH hv₀_H
      rw [dotForm_apply, dotForm_apply, hxH, hv₀_H, sub_self]
    have hv₀_H' : v₀ ∈ affineHyperplaneSet (hypPair α' a') := hHj_eq ▸ hv₀_Hj
    have hx_H' : x ∈ affineHyperplaneSet (hypPair α' a') := by
      rw [mem_affineHyperplaneSet_hypPair] at hv₀_H' ⊢
      have hk := LinearMap.mem_ker.mp hx_ker
      rw [dotForm_apply] at hk
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hk
      linear_combination hk + hv₀_H'
    exact hsub' hx_H'

private lemma directRestrictHyp_iInter_image_eq
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) (hα : α ≠ 0)
    (I : Finset {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}) :
    (fun v : ↥(dirSubspace (hypFlatInExtendArr A α a hα)) ↦
      basePoint (hypFlatInExtendArr A α a hα) + v.1) ''
      (⋂ r ∈ I, affineHyperplaneSet (directRestrictHyp A α a hα r)) =
    affineHyperplaneSet (hypPair α a) ∩ ⋂ r ∈ I, affineHyperplaneSet (A r.1) := by
  let H := hypFlatInExtendArr A α a hα
  have hHset : H.set = affineHyperplaneSet (hypPair α a) := set_hypFlatInExtendArr A α a hα
  ext x
  simp only [Set.mem_image, Set.mem_iInter, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨hHset ▸ (mem_affineFlat_set_iff_add_dirSubspace H).mpr ⟨v, rfl⟩, fun r hr ↦ ?_⟩
    have hvr := hv r hr
    rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply, mem_affineHyperplaneSet_arrRestrict,
      directToRestrictHypEquiv_apply, extendArr_castSucc] at hvr
    exact hvr
  · rintro ⟨hxH, hxI⟩
    obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace H).mp (hHset.symm ▸ hxH)
    refine ⟨v, fun r hr ↦ ?_, rfl⟩
    rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply, mem_affineHyperplaneSet_arrRestrict,
      directToRestrictHypEquiv_apply, extendArr_castSucc]
    exact hxI r hr

private lemma directRestrictHyp_iInter_finrank_eq
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) (hα : α ≠ 0)
    (I : Finset {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}) :
    finrank F (vectorSpan F (⋂ r ∈ I, affineHyperplaneSet (directRestrictHyp A α a hα r))) =
      finrank F (vectorSpan F (affineHyperplaneSet (hypPair α a) ∩
        ⋂ r ∈ I, affineHyperplaneSet (A r.1))) := by
  let H := hypFlatInExtendArr A α a hα
  have himg := directRestrictHyp_iInter_image_eq A α a hα I
  have hmap : (vectorSpan F (⋂ r ∈ I, affineHyperplaneSet (directRestrictHyp A α a hα r))).map
      (dirSubspace H).subtype =
      vectorSpan F (affineHyperplaneSet (hypPair α a) ∩ ⋂ r ∈ I, affineHyperplaneSet (A r.1)) := by
    rw [← himg]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change u.1 - v.1 ∈ vectorSpan F _
      rw [show u.1 - v.1 = (basePoint H + u.1) - (basePoint H + v.1) by abel]
      exact vsub_mem_vectorSpan F (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      change (basePoint H + u.1) - (basePoint H + v.1) ∈ _
      rw [show (basePoint H + u.1) - (basePoint H + v.1) = u.1 - v.1 by abel]
      exact ⟨u - v, vsub_mem_vectorSpan F hu hv, rfl⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (dirSubspace H).subtype (Submodule.injective_subtype _)
      (vectorSpan F (⋂ r ∈ I, affineHyperplaneSet (directRestrictHyp A α a hα r))))
  rw [hmap] at hfin
  exact hfin

private lemma directRestrictHyp_isAffinelyIndep_iff
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) (hα : α ≠ 0)
    (I : Finset {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}) :
    IsAffinelyIndep (directRestrictHyp A α a hα) I ↔
      (affineHyperplaneSet (hypPair α a) ∩
        ⋂ r ∈ I, affineHyperplaneSet (A r.1)).Nonempty ∧
      (d - 1) - finrank F (vectorSpan F (affineHyperplaneSet (hypPair α a) ∩
        ⋂ r ∈ I, affineHyperplaneSet (A r.1))) = I.card := by
  have hdimH : finrank F (dirSubspace (hypFlatInExtendArr A α a hα)) = d - 1 := by
    have h1 := finrank_dirSubspace_hypFlatInExtendArr A α a hα; omega
  have hne_iff : (⋂ r ∈ I, affineHyperplaneSet (directRestrictHyp A α a hα r)).Nonempty ↔
      (affineHyperplaneSet (hypPair α a) ∩ ⋂ r ∈ I, affineHyperplaneSet (A r.1)).Nonempty := by
    rw [← directRestrictHyp_iInter_image_eq A α a hα I]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨_, ⟨v, hv, rfl⟩⟩, fun ⟨_, ⟨v, hv, _⟩⟩ ↦ ⟨v, hv⟩⟩
  rw [isAffinelyIndep_def, hne_iff, hdimH, directRestrictHyp_iInter_finrank_eq]

private noncomputable def affineFlatOfSubtypeInter
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) {P : Fin m → Prop}
    (I : Finset {i : Fin m // P i})
    (hne : (⋂ r ∈ I, affineHyperplaneSet (A r.1)).Nonempty) :
    AffineFlat A := by
  classical
  let S : Finset (Fin m) := (I.image Subtype.val).filter fun i ↦ (A i).1 ≠ 0
  have hSeq : (⋂ i ∈ S, affineHyperplaneSet (A i)) =
      ⋂ r ∈ I, affineHyperplaneSet (A r.1) := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_image, Set.mem_iInter]
    refine ⟨fun h r hr ↦ ?_, fun h i ⟨⟨r, hr, hri⟩, _⟩ ↦ hri ▸ h r hr⟩
    by_cases hr0 : (A r.1).1 = 0
    · obtain ⟨w₀, hw₀⟩ := hne
      have hwr := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hw₀ r hr)
      rw [hr0, LinearMap.zero_apply] at hwr
      rw [mem_affineHyperplaneSet_iff, hr0, LinearMap.zero_apply, hwr]
    · exact h r.1 ⟨⟨r, hr, rfl⟩, hr0⟩
  exact ⟨OrderDual.toDual (⋂ r ∈ I, affineHyperplaneSet (A r.1)),
    mem_affineFlatFinset_iff.mpr ⟨hne, S, fun i hi ↦ (Finset.mem_filter.mp hi).2, hSeq⟩⟩

private lemma set_affineFlatOfSubtypeInter
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) {P : Fin m → Prop}
    (I : Finset {i : Fin m // P i})
    (hne : (⋂ r ∈ I, affineHyperplaneSet (A r.1)).Nonempty) :
    (affineFlatOfSubtypeInter A I hne).set = ⋂ r ∈ I, affineHyperplaneSet (A r.1) := by
  rw [AffineFlat.set_def]
  dsimp only [affineFlatOfSubtypeInter]
  rfl

private lemma affineFlatDim_affineFlatOfSubtypeInter_ge
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) {P : Fin m → Prop}
    (I : Finset {i : Fin m // P i})
    (hne : (⋂ r ∈ I, affineHyperplaneSet (A r.1)).Nonempty) :
    d - I.card ≤ affineFlatDim (affineFlatOfSubtypeInter A I hne) := by
  classical
  let S : Finset (Fin m) := (I.image Subtype.val).filter fun i ↦ (A i).1 ≠ 0
  have hSeq : (⋂ i ∈ S, affineHyperplaneSet (A i)) =
      (affineFlatOfSubtypeInter A I hne).set := by
    rw [set_affineFlatOfSubtypeInter]
    ext x; simp only [S, Finset.mem_filter, Finset.mem_image, Set.mem_iInter]
    refine ⟨fun h r hr ↦ ?_, fun h i ⟨⟨r, hr, hri⟩, _⟩ ↦ hri ▸ h r hr⟩
    by_cases hr0 : (A r.1).1 = 0
    · obtain ⟨w₀, hw₀⟩ := hne
      have hwr := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hw₀ r hr)
      rw [hr0, LinearMap.zero_apply] at hwr
      rw [mem_affineHyperplaneSet_iff, hr0, LinearMap.zero_apply, hwr]
    · exact h r.1 ⟨⟨r, hr, rfl⟩, hr0⟩
  have hsr : subsetRank A S ≤ I.card := by
    rw [subsetRank_def]
    have hle1 : finrank F ↥(Submodule.span F (normalVec A '' (S : Set (Fin m)))) ≤
        (normalVec A '' (S : Set (Fin m))).toFinset.card := by
      simpa using finrank_span_le_card (normalVec A '' (S : Set (Fin m)))
    have hsub_img : (normalVec A '' (S : Set (Fin m))).toFinset ⊆ S.image (normalVec A) := by
      intro v hv; rw [Set.mem_toFinset] at hv; simpa using hv
    have hle2 : (S.image (normalVec A)).card ≤ S.card := Finset.card_image_le
    have hle3 : S.card ≤ (I.image Subtype.val).card := Finset.card_filter_le _ _
    have hle4 : (I.image Subtype.val).card ≤ I.card := Finset.card_image_le
    have hle5 : (normalVec A '' (S : Set (Fin m))).toFinset.card ≤ (S.image (normalVec A)).card :=
      Finset.card_le_card hsub_img
    omega
  rw [subsetRank_eq_flatRank_of_iInter_eq hSeq, flatRank_def, Module.finrank_fin_fun] at hsr
  have hbd : affineFlatDim (affineFlatOfSubtypeInter A I hne) ≤ d := by
    rw [affineFlatDim_def]
    simpa [Module.finrank_fin_fun] using
      Submodule.finrank_le (vectorSpan F (affineFlatOfSubtypeInter A I hne).set)
  omega

private lemma subset_hypPair_of_dirSubspace_le
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (Y : AffineFlat A)
    {α : Fin d → F} {a : F} {x₀ : Fin d → F}
    (hx₀Y : x₀ ∈ Y.set) (hx₀H : x₀ ∈ affineHyperplaneSet (hypPair α a))
    (hle : dirSubspace Y ≤ LinearMap.ker (dotForm α)) :
    Y.set ⊆ affineHyperplaneSet (hypPair α a) := by
  intro y hy
  obtain ⟨⟨v, hv⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hy
  obtain ⟨⟨v₀, hv₀⟩, hxv₀⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hx₀Y
  rw [← hxv₀, hypPair_def, mem_affineHyperplaneSet_iff, map_add,
    LinearMap.mem_ker.mp (hle hv₀), add_zero] at hx₀H
  rw [hypPair_def, mem_affineHyperplaneSet_iff, map_add,
    LinearMap.mem_ker.mp (hle hv), add_zero, hx₀H]

private lemma vectorSpan_inter_hypPair_le_ker (α : Fin d → F) (a : F) (S : Set (Fin d → F)) :
    vectorSpan F (affineHyperplaneSet (hypPair α a) ∩ S) ≤ LinearMap.ker (dotForm α) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  dsimp only
  rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, map_sub, dotForm_apply, dotForm_apply,
    mem_affineHyperplaneSet_hypPair.mp hy₁.1,
    mem_affineHyperplaneSet_hypPair.mp hy₂.1, sub_self]

private lemma directRestrictHyp_isAffinelyIndep_mono
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (I : Finset {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)})
    (hind : IsAffinelyIndep (directRestrictHyp A α a hα) I) :
    IsAffinelyIndep (directRestrictHyp A α' a' hα')
      (I.map ⟨fun r ↦ ⟨r.1, fun hsub' ↦ r.2 (subset_hyp_of_subset_hyp' hA hα hα' hle r.1 hsub')⟩,
        fun _ _ h ↦ by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩) := by
  classical
  by_cases hI_empty : I = ∅
  · subst hI_empty
    rw [Finset.map_empty, directRestrictHyp_isAffinelyIndep_iff]
    obtain ⟨x₀, hx₀H⟩ := (hypFlatInExtendArr A α' a' hα').set_nonempty
    rw [set_hypFlatInExtendArr] at hx₀H
    have hinter_empty : (⋂ r ∈ (∅ : Finset
        {i : Fin m // ¬ affineHyperplaneSet (hypPair α' a') ⊆ affineHyperplaneSet (A i)}),
        affineHyperplaneSet (A r.1)) = Set.univ := by simp
    rw [hinter_empty, Set.inter_univ, Finset.card_empty]
    refine ⟨⟨x₀, hx₀H⟩, ?_⟩
    have h1 := finrank_dirSubspace_hypFlatInExtendArr A α' a' hα'
    rw [dirSubspace_def, set_hypFlatInExtendArr] at h1
    omega
  have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI_empty)
  let emb : {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)} ↪
      {i : Fin m // ¬ affineHyperplaneSet (hypPair α' a') ⊆ affineHyperplaneSet (A i)} :=
    ⟨fun r ↦ ⟨r.1, fun hsub' ↦ r.2 (subset_hyp_of_subset_hyp' hA hα hα' hle r.1 hsub')⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  rw [directRestrictHyp_isAffinelyIndep_iff] at hind ⊢
  obtain ⟨⟨x₀, hx₀H, hx₀I⟩, hcard⟩ := hind
  have hinter_map : (⋂ r ∈ I.map emb, affineHyperplaneSet (A r.1)) =
      ⋂ r ∈ I, affineHyperplaneSet (A r.1) := by
    ext x
    simp only [Finset.mem_map, Set.mem_iInter, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    rfl
  rw [hinter_map, Finset.card_map]
  let Y := affineFlatOfSubtypeInter A I ⟨x₀, hx₀I⟩
  have hYset : Y.set = ⋂ r ∈ I, affineHyperplaneSet (A r.1) :=
    set_affineFlatOfSubtypeInter A I ⟨x₀, hx₀I⟩
  have hY_not_le : ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α) := by
    intro hle_dir
    have hY_sub_H := subset_hypPair_of_dirSubspace_le Y (hYset.symm ▸ hx₀I) hx₀H hle_dir
    have hinter_eq : affineHyperplaneSet (hypPair α a) ∩ Y.set = Y.set :=
      Set.inter_eq_right.mpr hY_sub_H
    have hdimY_le : d - I.card ≤ affineFlatDim Y :=
      affineFlatDim_affineFlatOfSubtypeInter_ge A I ⟨x₀, hx₀I⟩
    rw [← hYset, hinter_eq, ← affineFlatDim_def Y] at hcard
    have hdimY_bd : affineFlatDim Y ≤ d := by
      rw [affineFlatDim_def]
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (vectorSpan F Y.set)
    omega
  obtain ⟨_, _, hdim_drop⟩ := inter_hypPair_mem_affineFlatFinset hY_not_le a
  rw [← hYset] at hcard ⊢
  have hY_not_le' : ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α') := by
    intro hle_dir'
    have hdir_eq : dirSubspace Y = ⨅ i ∈ arrLocalize A Y, LinearMap.ker (A i).1 := by
      rw [dirSubspace_def]
      exact vectorSpan_affineFlat_eq_iInf_ker Y.set_nonempty (iInter_arrLocalize_eq Y)
    have hmem_span' :
        α' ∈ Submodule.span F (normalVec A '' (arrLocalize A Y : Set (Fin m))) := by
      rw [mem_span_normalVec_iff_iInf_ker_le]; simp only [Finset.mem_coe]
      rw [← hdir_eq]; exact hle_dir'
    have hrank := lemma_3_1 hA hle Y
    have hsup : Submodule.span F ((normalVec A '' (arrLocalize A Y : Set (Fin m))) ∪ {α'}) =
        Submodule.span F (normalVec A '' (arrLocalize A Y : Set (Fin m))) := by
      rw [Submodule.span_union, sup_eq_left, Submodule.span_singleton_le_iff_mem]; exact hmem_span'
    rw [hsup] at hrank
    have hmem_span := mem_span_normalVec_of_finrank_union_le hα hrank
    rw [mem_span_normalVec_iff_iInf_ker_le] at hmem_span; simp only [Finset.mem_coe] at hmem_span
    rw [← hdir_eq] at hmem_span
    exact hY_not_le hmem_span
  obtain ⟨hne', _, hdim_drop'⟩ := inter_hypPair_mem_affineFlatFinset hY_not_le' a'
  rw [Set.inter_comm] at hne' hdim_drop hdim_drop'
  refine ⟨hne', ?_⟩
  omega

private lemma exists_affineBasis_of_affineFlat {V ι : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] [Module.Finite F V] (B : ι → (V →ₗ[F] F) × F) (Y : AffineFlat B) :
    ∃ I : Finset ι, IsAffinelyIndep B I ∧ I.card = finrank F V - affineFlatDim Y ∧
      (⋂ i ∈ I, affineHyperplaneSet (B i)) = Y.set := by
  classical
  let J := arrLocalize B Y
  have hJ_eq : (⋂ i ∈ J, affineHyperplaneSet (B i)) = Y.set := iInter_arrLocalize_eq Y
  have h_aux : ∀ (n : ℕ) (I : Finset ι),
      IsAffinelyIndep B I → I ⊆ J →
      finrank F (vectorSpan F (⋂ i ∈ I, affineHyperplaneSet (B i))) - affineFlatDim Y = n →
      ∃ I' : Finset ι, IsAffinelyIndep B I' ∧ I'.card = finrank F V - affineFlatDim Y ∧
        (⋂ i ∈ I', affineHyperplaneSet (B i)) = Y.set := by
    intro n
    induction n with
    | zero =>
      intro I hind hIJ hn0
      have hsub : Y.set ⊆ ⋂ i ∈ I, affineHyperplaneSet (B i) := by
        rw [← hJ_eq]; exact Set.biInter_subset_biInter_left hIJ
      have hle_dim : affineFlatDim Y ≤
          finrank F (vectorSpan F (⋂ i ∈ I, affineHyperplaneSet (B i))) := by
        rw [affineFlatDim_def]; exact Submodule.finrank_mono (vectorSpan_mono F hsub)
      have heq_dim : finrank F (vectorSpan F (⋂ i ∈ I, affineHyperplaneSet (B i))) =
          affineFlatDim Y := by omega
      have hdir_eq : vectorSpan F Y.set = vectorSpan F (⋂ i ∈ I, affineHyperplaneSet (B i)) :=
        Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono F hsub)
          (by simpa [affineFlatDim_def] using heq_dim.symm)
      have hset_eq : (⋂ i ∈ I, affineHyperplaneSet (B i)) = Y.set := by
        refine Set.Subset.antisymm (fun x hx ↦ ?_) hsub
        obtain ⟨y₀, hy₀⟩ := Y.set_nonempty
        have hvw : x - y₀ ∈ dirSubspace Y := by
          have hv1 : x - y₀ ∈ vectorSpan F Y.set := by
            rw [hdir_eq]; simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx (hsub hy₀)
          obtain ⟨⟨u, hu⟩, hyu⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hy₀
          have hxu : (x - y₀) + u ∈ dirSubspace Y := by
            obtain ⟨_, SY, _, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
            have hdirY : dirSubspace Y = ⨅ i ∈ SY, LinearMap.ker (B i).1 := by
              rw [dirSubspace_def]
              exact vectorSpan_affineFlat_eq_iInf_ker Y.set_nonempty hSY
            have hv2 : x - y₀ ∈ ⨅ i ∈ SY, LinearMap.ker (B i).1 := by
              rw [← vectorSpan_affineFlat_eq_iInf_ker Y.set_nonempty hSY]; exact hv1
            rw [hdirY] at hu ⊢; exact (⨅ i ∈ SY, LinearMap.ker (B i).1).add_mem hv2 hu
          simpa using (dirSubspace Y).sub_mem hxu hu
        obtain ⟨⟨u, hu⟩, hyu⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hy₀
        exact (mem_affineFlat_set_iff_add_dirSubspace Y).mpr
          ⟨⟨u + (x - y₀), (dirSubspace Y).add_mem hu hvw⟩, by rw [← add_assoc, hyu, add_sub_cancel]⟩
      refine ⟨I, hind, ?_, hset_eq⟩
      have hc := ((isAffinelyIndep_def B I).mp hind).2
      rw [hset_eq, ← affineFlatDim_def] at hc
      exact hc.symm
    | succ n ih =>
      intro I hind hIJ hn
      have hnot_sub : ¬ (⋂ i ∈ I, affineHyperplaneSet (B i)) ⊆ Y.set := by
        intro hsub_le
        have hdim_le : finrank F (vectorSpan F (⋂ i ∈ I, affineHyperplaneSet (B i))) ≤
            affineFlatDim Y := by
          rw [affineFlatDim_def]; exact Submodule.finrank_mono (vectorSpan_mono F hsub_le)
        omega
      obtain ⟨j, hjJ, hj_not⟩ : ∃ j ∈ J, ¬ (⋂ i ∈ I, affineHyperplaneSet (B i)) ⊆
          affineHyperplaneSet (B j) := by
        by_contra hall; push Not at hall
        apply hnot_sub; intro x hx; rw [← hJ_eq]
        exact Set.mem_iInter₂.mpr fun j hj ↦ hall j hj hx
      have hj_not_I : j ∉ I := fun hjI ↦ hj_not (Set.biInter_subset_of_mem hjI)
      have hj_lin : (B j).1 ≠ 0 := fun h0 ↦ by
        obtain ⟨y₀, hy₀⟩ := Y.set_nonempty
        have hy₀j := mem_affineHyperplaneSet_iff.mp ((mem_arrLocalize_iff.mp hjJ) hy₀)
        rw [h0, LinearMap.zero_apply] at hy₀j
        exact hj_not fun x _ ↦ by rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply, hy₀j]
      let K_I : Submodule F V := ⨅ i ∈ I, LinearMap.ker (B i).1
      have hK_not_le : ¬ K_I ≤ LinearMap.ker (B j).1 := by
        intro hle
        apply hj_not; intro x hx
        obtain ⟨y₀, hy₀⟩ := Y.set_nonempty
        have hy₀I : y₀ ∈ ⋂ i ∈ I, affineHyperplaneSet (B i) :=
          Set.biInter_subset_biInter_left hIJ (hJ_eq.symm ▸ hy₀)
        have hxy : x - y₀ ∈ K_I := by
          rw [Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro hi
          rw [LinearMap.mem_ker, map_sub,
            mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx i hi),
            mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hy₀I i hi), sub_self]
        have hkj := LinearMap.mem_ker.mp (hle hxy)
        rw [map_sub, sub_eq_zero] at hkj
        rw [mem_affineHyperplaneSet_iff, hkj]
        exact mem_affineHyperplaneSet_iff.mp ((mem_arrLocalize_iff.mp hjJ) hy₀)
      have hinf_insert : (⨅ i ∈ insert j I, LinearMap.ker (B i).1) =
          LinearMap.ker (B j).1 ⊓ K_I := by
        ext v; simp [K_I]
      have hpred : finrank F ↥(LinearMap.ker (B j).1 ⊓ K_I) + 1 = finrank F K_I := by
        obtain ⟨v, hvK, hhv⟩ : ∃ v ∈ K_I, (B j).1 v ≠ 0 := by
          by_contra h0; push Not at h0; exact hK_not_le fun x hx ↦ LinearMap.mem_ker.mpr (h0 x hx)
        let g : K_I →ₗ[F] F := (B j).1.comp K_I.subtype
        have htop : LinearMap.range g = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
          ⟨(r / (B j).1 v) • ⟨v, hvK⟩, by
            simp only [g, LinearMap.comp_apply, map_smul, smul_eq_mul]
            exact div_mul_cancel₀ _ hhv⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker g
        rw [htop, finrank_top, Module.finrank_self] at hrn
        have hmap : (LinearMap.ker g).map K_I.subtype = LinearMap.ker (B j).1 ⊓ K_I := by
          ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
            Submodule.mem_inf, g, LinearMap.comp_apply]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨hy, y.2⟩, fun ⟨hfx, hxK⟩ ↦ ⟨⟨x, hxK⟩, hfx, rfl⟩⟩
        have hfin := LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective K_I.subtype (Submodule.injective_subtype K_I)
            (LinearMap.ker g)).symm
        rw [hmap] at hfin; omega
      have hne_ins : (⋂ i ∈ insert j I, affineHyperplaneSet (B i)).Nonempty :=
        ⟨Y.set_nonempty.some, Set.biInter_subset_biInter_left (Finset.insert_subset hjJ hIJ)
          (hJ_eq.symm ▸ Y.set_nonempty.some_mem)⟩
      have hind_ins : IsAffinelyIndep B (insert j I) := by
        rw [isAffinelyIndep_def]
        refine ⟨hne_ins, ?_⟩
        rw [vectorSpan_affineFlat_eq_iInf_ker hne_ins rfl, hinf_insert,
          Finset.card_insert_of_notMem hj_not_I]
        have hind' := (isAffinelyIndep_def B I).mp hind
        have hc := hind'.2
        rw [vectorSpan_affineFlat_eq_iInf_ker hind'.1 rfl] at hc
        change finrank F V - finrank F K_I = I.card at hc
        have hKV : finrank F K_I ≤ finrank F V := Submodule.finrank_le K_I
        have hKV' : finrank F ↥(LinearMap.ker (B j).1 ⊓ K_I) ≤ finrank F V := Submodule.finrank_le _
        omega
      have hind' := (isAffinelyIndep_def B I).mp hind
      have hdim_ins : finrank F (vectorSpan F (⋂ i ∈ insert j I, affineHyperplaneSet (B i))) + 1 =
          finrank F (vectorSpan F (⋂ i ∈ I, affineHyperplaneSet (B i))) := by
        rw [vectorSpan_affineFlat_eq_iInf_ker hne_ins rfl, hinf_insert,
          vectorSpan_affineFlat_eq_iInf_ker hind'.1 rfl]
        exact hpred
      have hle_Y : affineFlatDim Y ≤
          finrank F (vectorSpan F (⋂ i ∈ insert j I, affineHyperplaneSet (B i))) := by
        rw [affineFlatDim_def]
        exact Submodule.finrank_mono (vectorSpan_mono F
          (hJ_eq ▸ Set.biInter_subset_biInter_left (Finset.insert_subset hjJ hIJ)))
      exact ih (insert j I) hind_ins (Finset.insert_subset hjJ hIJ) (by omega)
  have h0_dim : finrank F (vectorSpan F (⋂ i ∈ (∅ : Finset ι), affineHyperplaneSet (B i))) =
      finrank F V := by
    have huniv : (⋂ i ∈ (∅ : Finset ι), affineHyperplaneSet (B i)) = Set.univ := by simp
    rw [huniv]
    have htop : vectorSpan F (Set.univ : Set V) = ⊤ := by
      rw [eq_top_iff]; intro v _
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan F (Set.mem_univ v) (Set.mem_univ (0 : V))
    rw [htop, finrank_top]
  have h0_ind : IsAffinelyIndep B ∅ := by
    rw [isAffinelyIndep_def]
    exact ⟨⟨0, by simp⟩, by rw [h0_dim, Nat.sub_self, Finset.card_empty]⟩
  have hY_le : affineFlatDim Y ≤ finrank F V := by
    rw [affineFlatDim_def]; exact Submodule.finrank_le _
  exact h_aux (finrank F V - affineFlatDim Y) ∅ h0_ind (Finset.empty_subset _) (by omega)

private lemma exists_circuit_subset_of_not_isAffinelyIndep
    {V ι : Type*} [AddCommGroup V] [Module F V]
    {A : ι → (V →ₗ[F] F) × F} {I : Finset ι}
    (hne : (⋂ i ∈ I, affineHyperplaneSet (A i)).Nonempty)
    (hnot : ¬ IsAffinelyIndep A I) :
    ∃ C ⊆ I, IsAffineCircuit A C := by
  induction hn : I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hmin : ∀ J ⊂ I, IsAffinelyIndep A J
    · exact ⟨I, Finset.Subset.refl I, (isAffineCircuit_def A I).mpr ⟨hne, hnot, hmin⟩⟩
    · push Not at hmin
      obtain ⟨J, hJ_ssub, hJ_not⟩ := hmin
      have hJ_ne : (⋂ i ∈ J, affineHyperplaneSet (A i)).Nonempty :=
        hne.mono (Set.biInter_subset_biInter_left hJ_ssub.subset)
      obtain ⟨C, hCJ, hC_circ⟩ := ih J.card (hn ▸ Finset.card_lt_card hJ_ssub) hJ_ne hJ_not rfl
      exact ⟨C, hCJ.trans hJ_ssub.subset, hC_circ⟩

private lemma mem_affineNBCSet_iff {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype ι]
    {A : ι → (V →ₗ[F] F) × F} {ord : LinearOrder ι} {k : ℕ} {S : Finset ι} :
    S ∈ affineNBCSet A ord k ↔
      S.card = k ∧ (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty ∧
        ∀ B, IsAffineBrokenCircuit A ord B → ¬ B ⊆ S := by
  classical
  rw [affineNBCSet_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ S)

/-- **Corollary 6.2** (`\label{restriction1}`, lines 804–848): if `A` is essential and
`X_{(α, a)} ⊆ X_{(α', a')}` in `L(Ã)` with `α ≠ 0` and `α' ≠ 0`, then for every `i : ℕ`,
`w_i^+(A / H_{α, a}) ≤ w_i^+(A / H_{α', a'})` and `W_i(A / H_{α, a}) ≤ W_i(A / H_{α', a'})`. -/
theorem corollary_6_2_whitney
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}]
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α' a' hα').set ⊆
      affineHyperplaneSet (extendArr A α' a' k)}]
    (i : ℕ) :
    whitneyFirstUnsigned (arrRestrictHyp A α a hα) i ≤
      whitneyFirstUnsigned (arrRestrictHyp A α' a' hα') i ∧
    whitneySecond (arrRestrictHyp A α a hα) i ≤
      whitneySecond (arrRestrictHyp A α' a' hα') i := by
  classical
  let U := {j : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A j)}
  let U' := {j : Fin m // ¬ affineHyperplaneSet (hypPair α' a') ⊆ affineHyperplaneSet (A j)}
  have _ : Fintype U := Subtype.fintype _
  have _ : Fintype U' := Subtype.fintype _
  let emb : U ↪ U' :=
    ⟨fun r ↦ ⟨r.1, fun hsub' ↦ r.2 (subset_hyp_of_subset_hyp' hA hα hα' hle r.1 hsub')⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let B := directRestrictHyp A α a hα
  let B' := directRestrictHyp A α' a' hα'
  rw [← whitneyFirstUnsigned_directRestrictHyp_eq A α a hα i,
    ← whitneyFirstUnsigned_directRestrictHyp_eq A α' a' hα' i,
    ← whitneySecond_directRestrictHyp_eq A α a hα i,
    ← whitneySecond_directRestrictHyp_eq A α' a' hα' i]
  have hdim_B : finrank F (dirSubspace (hypFlatInExtendArr A α a hα)) = d - 1 := by
    have h1 := finrank_dirSubspace_hypFlatInExtendArr A α a hα; omega
  have hdim_B' : finrank F (dirSubspace (hypFlatInExtendArr A α' a' hα')) = d - 1 := by
    have h1 := finrank_dirSubspace_hypFlatInExtendArr A α' a' hα'; omega
  refine ⟨?_, ?_⟩
  · -- Part 1: `w_i^+(A / H) ≤ w_i^+(A / H')` via Affine NBC Theorem
    have h_le_of_le : ∀ k ≤ d - 1, whitneyFirstUnsigned B k ≤ whitneyFirstUnsigned B' k := by
      intro k hk
      have hd_pos : 1 ≤ d := by
        by_contra hd0; push Not at hd0; have hd_eq : d = 0 := by omega
        exact hα (funext fun j ↦ Fin.elim0 (hd_eq ▸ j))
      let key : U' → ℕ := fun r ↦
        (if affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A r.1) then m else 0) + r.1.1
      have hkey_inj : Function.Injective key := fun r₁ r₂ h ↦ by
        dsimp only [key] at h
        have h1 := r₁.1.isLt; have h2 := r₂.1.isLt
        split_ifs at h <;> exact Subtype.ext (Fin.ext (by omega))
      let ord' : LinearOrder U' := LinearOrder.lift' key hkey_inj
      let ord : LinearOrder U := LinearOrder.lift' (fun r : U ↦ emb r) emb.injective
      have hord_compat :
          ∀ r₁ r₂ : U, @LE.le U ord.toLE r₁ r₂ ↔ @LE.le U' ord'.toLE (emb r₁) (emb r₂) :=
        fun _ _ ↦ Iff.rfl
      rw [affine_nbc_theorem B ord (by rw [hdim_B]; exact hk),
        affine_nbc_theorem B' ord' (by rw [hdim_B']; exact hk)]
      refine Finset.card_le_card_of_injOn (fun S ↦ S.map emb) (fun S hS ↦ ?_)
        (fun _ _ _ _ h ↦ Finset.map_injective emb h)
      simp only [Finset.mem_coe, mem_affineNBCSet_iff] at hS ⊢
      obtain ⟨hcard, hne, hnbc⟩ := hS
      have hSind : IsAffinelyIndep B S := isAffinelyIndep_of_mem_affineNBCSet
        (mem_affineNBCSet_iff.mpr ⟨hcard, hne, hnbc⟩)
      have hS'ind : IsAffinelyIndep B' (S.map emb) :=
        directRestrictHyp_isAffinelyIndep_mono hA hα hα' hle S hSind
      refine ⟨by simp [hcard], ((isAffinelyIndep_def B' _).mp hS'ind).1, fun C' hC' hC'S ↦ ?_⟩
      obtain ⟨I', hI'ne, hI'circ, rfl⟩ := (isAffineBrokenCircuit_def B' ord' C').mp hC'
      rw [isAffineCircuit_def] at hI'circ
      let k' := @Finset.min' U' ord' I' hI'ne
      have hk'_mem : k' ∈ I' := @Finset.min'_mem U' ord' I' hI'ne
      have hk'_in_U : ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A k'.1) := by
        intro hk'_sub
        by_cases hI'_sing : I' = {k'}
        · rw [hI'_sing] at hI'circ
          apply hI'circ.2.1
          rw [isAffinelyIndep_iff_linearIndependent]
          refine ⟨hI'circ.1, linearIndependent_unique_iff.mpr fun h0 ↦ k'.2 ?_⟩
          have h0k' : (B' k').1 = 0 := by
            have hdef : (default : ({k'} : Finset U')).1 = k' :=
              Finset.mem_singleton.mp (default : ({k'} : Finset U')).2
            rwa [hdef] at h0
          obtain ⟨v₀, hv₀⟩ := hI'circ.1
          have hv₀' := mem_affineHyperplaneSet_iff.mp
            (Set.mem_iInter₂.mp hv₀ k' (Finset.mem_singleton_self k'))
          rw [h0k', LinearMap.zero_apply] at hv₀'
          intro x hxH'
          have hxH'' : x ∈ (hypFlatInExtendArr A α' a' hα').set := by rwa [set_hypFlatInExtendArr]
          obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace _).mp hxH''
          have hmem : v ∈ affineHyperplaneSet (B' k') := by
            rw [mem_affineHyperplaneSet_iff, h0k', LinearMap.zero_apply, hv₀']
          dsimp only [B'] at hmem
          rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply,
            mem_affineHyperplaneSet_arrRestrict] at hmem
          simpa using hmem
        · obtain ⟨b', hb'I', hb'_ne⟩ : ∃ b' ∈ I', b' ≠ k' := by
            by_contra hall; push Not at hall
            exact hI'_sing (Finset.ext fun x ↦
              ⟨fun hx ↦ Finset.mem_singleton.mpr (hall x hx),
               fun hx ↦ Finset.mem_singleton.mp hx ▸ hk'_mem⟩)
          have hb'_in_S : b' ∈ S.map emb :=
            hC'S ((@Finset.mem_erase U' ord'.toDecidableEq b' k' I').mpr ⟨hb'_ne, hb'I'⟩)
          obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hb'_in_S
          have hle_ord : @LE.le U' ord'.toLE k' (emb b) := @Finset.min'_le U' ord' I' (emb b) hb'I'
          change key k' ≤ key (emb b) at hle_ord
          dsimp only [key] at hle_ord
          have hite1 : (if affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A k'.1)
              then m else 0) = m := ite_eq_left_iff.mpr fun h ↦ absurd hk'_sub h
          have hite2 : (if affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A (emb b).1)
              then m else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h b.2
          rw [hite1, hite2, zero_add] at hle_ord
          have hb_lt := b.1.isLt
          omega
      let k₀ : U := ⟨k'.1, hk'_in_U⟩
      have hk₀_emb : emb k₀ = k' := Subtype.ext rfl
      let I₀ : Finset U := I'.preimage emb emb.injective.injOn
      have hI₀_map : I₀.map emb = I' := by
        ext r; simp only [I₀, Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨u, hu, hur⟩ ↦ hur ▸ hu, fun hr ↦ ?_⟩
        by_cases hrk : r = k'
        · subst hrk; exact ⟨k₀, by rw [hk₀_emb]; exact hk'_mem, hk₀_emb⟩
        · have hrS : r ∈ S.map emb :=
            hC'S ((@Finset.mem_erase U' ord'.toDecidableEq r k' I').mpr ⟨hrk, hr⟩)
          obtain ⟨u, _, hur⟩ := Finset.mem_map.mp hrS
          exact ⟨u, hur ▸ hr, hur⟩
      have hI₀_not_ind : ¬ IsAffinelyIndep B I₀ := fun hind₀ ↦
        hI'circ.2.1 (hI₀_map ▸ directRestrictHyp_isAffinelyIndep_mono hA hα hα' hle I₀ hind₀)
      have hI₀_ne : (⋂ r ∈ I₀, affineHyperplaneSet (B r)).Nonempty := by
        let E := @Finset.erase U' ord'.toDecidableEq I' k'
        have hE_ssub : E ⊂ I' := @Finset.erase_ssubset U' ord'.toDecidableEq k' I' hk'_mem
        have hE_ind : IsAffinelyIndep B' E := hI'circ.2.2 E hE_ssub
        rw [directRestrictHyp_isAffinelyIndep_iff] at hE_ind hI'circ
        obtain ⟨v₁, hv₁⟩ := hI'circ.1
        let x₁ := basePoint (hypFlatInExtendArr A α' a' hα') + v₁.1
        have hx₁H' : x₁ ∈ affineHyperplaneSet (hypPair α' a') :=
          (set_hypFlatInExtendArr A α' a' hα') ▸
            (mem_affineFlat_set_iff_add_dirSubspace _).mpr ⟨v₁, rfl⟩
        have hx₁I' : x₁ ∈ ⋂ r ∈ I', affineHyperplaneSet (A r.1) := by
          refine Set.mem_iInter₂.mpr fun r hr ↦ ?_
          have hvr := Set.mem_iInter₂.mp hv₁ r hr
          dsimp only [B'] at hvr
          rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply,
            mem_affineHyperplaneSet_arrRestrict, directToRestrictHypEquiv_apply,
            extendArr_castSucc] at hvr
          exact hvr
        have hI'_not := hI'circ.2.1
        have hE_sub : E ⊆ S.map emb := hC'S
        let P' := E.preimage emb emb.injective.injOn
        have hP'_sub_S : P' ⊆ S := fun u hu ↦ by
          obtain ⟨u', hu', heq⟩ := Finset.mem_map.mp (hE_sub (Finset.mem_preimage.mp hu))
          exact emb.injective heq ▸ hu'
        have hP'_map : P'.map emb = E := by
          ext r; simp only [P', Finset.mem_map, Finset.mem_preimage]
          refine ⟨fun ⟨u, hu, hur⟩ ↦ hur ▸ hu, fun hr ↦ ?_⟩
          obtain ⟨u, _, hur⟩ := Finset.mem_map.mp (hE_sub hr)
          exact ⟨u, hur ▸ hr, hur⟩
        have hP'_ind : IsAffinelyIndep B P' := by
          rw [isAffinelyIndep_iff_linearIndependent] at hSind ⊢
          exact ⟨hSind.1.mono (Set.biInter_subset_biInter_left hP'_sub_S),
            hSind.2.comp (fun i : P' ↦ ⟨i.1, hP'_sub_S i.2⟩)
              fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        let ZI₀ := affineFlatOfSubtypeInter A I₀ ⟨x₁, Set.mem_iInter₂.mpr fun r hr ↦
          Set.mem_iInter₂.mp hx₁I' (emb r) (hI₀_map ▸ Finset.mem_map_of_mem _ hr)⟩
        have hZI₀_set : ZI₀.set = ⋂ r ∈ I₀, affineHyperplaneSet (A r.1) :=
          set_affineFlatOfSubtypeInter A I₀ _
        have hP'_ind' := directRestrictHyp_isAffinelyIndep_mono hA hα hα' hle P' hP'_ind
        rw [hP'_map] at hP'_ind'
        have hemb_val : ∀ r : U, (emb r).1 = r.1 := fun _ ↦ rfl
        have hI'_int : (⋂ r ∈ I', affineHyperplaneSet (A r.1)) = ZI₀.set := by
          rw [← hI₀_map, hZI₀_set]; ext x
          simp only [Finset.mem_map, Set.mem_iInter, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, hemb_val]
        have hE_int : (⋂ r ∈ E, affineHyperplaneSet (A r.1)) =
            ⋂ r ∈ P', affineHyperplaneSet (A r.1) := by
          rw [← hP'_map]; ext x
          simp only [Finset.mem_map, Set.mem_iInter, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, hemb_val]
        have hdim_I' :
            finrank F (vectorSpan F (affineHyperplaneSet (hypPair α' a') ∩ ZI₀.set)) =
            (d - 1) - E.card := by
          have hle_I' : (d - 1) - finrank F (vectorSpan F
              (affineHyperplaneSet (hypPair α' a') ∩ ZI₀.set)) ≤ I'.card := by
            rw [← hI'_int]
            let YI' := affineFlatOfSubtypeInter A I' ⟨x₁, hx₁I'⟩
            have hYI'_set : YI'.set = ⋂ r ∈ I', affineHyperplaneSet (A r.1) :=
              set_affineFlatOfSubtypeInter A I' ⟨x₁, hx₁I'⟩
            have hYI'_rk := affineFlatDim_affineFlatOfSubtypeInter_ge A I' ⟨x₁, hx₁I'⟩
            change d - I'.card ≤ affineFlatDim YI' at hYI'_rk
            have hdim_int : affineFlatDim YI' ≤
                finrank F (vectorSpan F (affineHyperplaneSet (hypPair α' a') ∩ YI'.set)) +
                  1 := by
              by_cases hle_k : dirSubspace YI' ≤ LinearMap.ker (dotForm α')
              · have hsubH := subset_hypPair_of_dirSubspace_le YI' hx₁I' hx₁H' hle_k
                rw [Set.inter_eq_right.mpr hsubH, ← affineFlatDim_def]; omega
              · obtain ⟨_, _, hd⟩ := inter_hypPair_mem_affineFlatFinset hle_k a'
                rw [Set.inter_comm] at hd
                omega
            have hYI'_bd : affineFlatDim YI' ≤ d := by
              rw [affineFlatDim_def]
              simpa [Module.finrank_fin_fun] using Submodule.finrank_le (vectorSpan F YI'.set)
            rw [← hYI'_set]
            omega
          have hsub_int : affineHyperplaneSet (hypPair α' a') ∩ ZI₀.set ⊆
              affineHyperplaneSet (hypPair α' a') ∩ ⋂ r ∈ E, affineHyperplaneSet (A r.1) := by
            rw [← hI'_int]
            exact Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left
              (@Finset.erase_subset U' ord'.toDecidableEq k' I'))
          have hle_E :
              finrank F (vectorSpan F (affineHyperplaneSet (hypPair α' a') ∩ ZI₀.set)) ≤
              finrank F (vectorSpan F (affineHyperplaneSet (hypPair α' a') ∩
                ⋂ r ∈ E, affineHyperplaneSet (A r.1))) :=
            Submodule.finrank_mono (vectorSpan_mono F hsub_int)
          have hcard_I' : I'.card = E.card + 1 := by
            let _ := ord'.toDecidableEq
            exact (Finset.card_erase_add_one hk'_mem).symm
          have hE_eq : (d - 1) - finrank F (vectorSpan F (affineHyperplaneSet (hypPair α' a') ∩
              ⋂ r ∈ E, affineHyperplaneSet (A r.1))) = E.card := hE_ind.2
          have hbd_E : finrank F (vectorSpan F (affineHyperplaneSet (hypPair α' a') ∩
              ⋂ r ∈ E, affineHyperplaneSet (A r.1))) ≤ d - 1 := by
            have h3 := Submodule.finrank_mono
              (vectorSpan_inter_hypPair_le_ker α' a' (⋂ r ∈ E, affineHyperplaneSet (A r.1)))
            have h4 := finrank_dirSubspace_hypFlatInExtendArr A α' a' hα'
            rw [dirSubspace_hypFlatInExtendArr] at h4
            omega
          have hE_le : E.card ≤ d - 1 := by omega
          have hne_I' : (affineHyperplaneSet (hypPair α' a') ∩
              ⋂ r ∈ I', affineHyperplaneSet (A r.1)).Nonempty := ⟨x₁, hx₁H', hx₁I'⟩
          have hnot_eq : (d - 1) - finrank F (vectorSpan F
              (affineHyperplaneSet (hypPair α' a') ∩ ZI₀.set)) ≠ I'.card := fun heq ↦
            hI'_not ⟨hne_I', by rwa [hI'_int]⟩
          omega
        have hE_le : E.card ≤ d - 1 := by
          have hP'_card_eq : P'.card = E.card := by rw [← hP'_map, Finset.card_map]
          have hP'_le_S : P'.card ≤ S.card := Finset.card_le_card hP'_sub_S
          omega
        have hsub_P' : ZI₀.set ⊆ ⋂ r ∈ P', affineHyperplaneSet (A r.1) := by
          intro x hx
          rw [← hE_int]; refine Set.mem_iInter₂.mpr fun r hr ↦ ?_
          have hx' : x ∈ ⋂ r ∈ I', affineHyperplaneSet (A r.1) := by rwa [hI'_int]
          exact Set.mem_iInter₂.mp hx' r
            (@Finset.mem_of_mem_erase U' ord'.toDecidableEq _ _ _ hr)
        obtain ⟨w₀, hw₀⟩ := hne.mono (Set.biInter_subset_biInter_left hP'_sub_S)
        have hxw₀ : basePoint (hypFlatInExtendArr A α a hα) + w₀.1 ∈
            ⋂ r ∈ P', affineHyperplaneSet (A r.1) := by
          refine Set.mem_iInter₂.mpr fun r hr ↦ ?_
          have hwr := Set.mem_iInter₂.mp hw₀ r hr
          dsimp only [B] at hwr
          rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply,
            mem_affineHyperplaneSet_arrRestrict, directToRestrictHypEquiv_apply,
            extendArr_castSucc] at hwr
          exact hwr
        let YP' := affineFlatOfSubtypeInter A P' ⟨_, hxw₀⟩
        have hYP'_set : YP'.set = ⋂ r ∈ P', affineHyperplaneSet (A r.1) :=
          set_affineFlatOfSubtypeInter A P' ⟨_, hxw₀⟩
        have hP'_dim : finrank F (vectorSpan F (⋂ r ∈ P', affineHyperplaneSet (A r.1))) =
            d - E.card := by
          have hP'_ind_B := (directRestrictHyp_isAffinelyIndep_iff A α a hα P').mp hP'_ind
          have hYP'_rk := affineFlatDim_affineFlatOfSubtypeInter_ge A P' ⟨_, hxw₀⟩
          change d - P'.card ≤ affineFlatDim YP' at hYP'_rk
          have hP'_card_eq : P'.card = E.card := by rw [← hP'_map, Finset.card_map]
          have hbd : affineFlatDim YP' ≤ d := by
            rw [affineFlatDim_def]
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (vectorSpan F YP'.set)
          have hYP'_not_le : ¬ dirSubspace YP' ≤ LinearMap.ker (dotForm α) := by
            intro hle_dir
            have hxw₀H : basePoint (hypFlatInExtendArr A α a hα) + w₀.1 ∈
                affineHyperplaneSet (hypPair α a) :=
              (set_hypFlatInExtendArr A α a hα) ▸
                (mem_affineFlat_set_iff_add_dirSubspace _).mpr ⟨w₀, rfl⟩
            have hsubH :=
              subset_hypPair_of_dirSubspace_le YP' (hYP'_set.symm ▸ hxw₀) hxw₀H hle_dir
            have h1 := hP'_ind_B.2
            rw [← hYP'_set, Set.inter_comm, Set.inter_eq_left.mpr hsubH,
              ← affineFlatDim_def] at h1
            have hYP'_le_ker : affineFlatDim YP' ≤ d - 1 := by
              have h3 := Submodule.finrank_mono hle_dir
              have h4 := finrank_dirSubspace_hypFlatInExtendArr A α a hα
              rw [dirSubspace_hypFlatInExtendArr] at h4
              rw [affineFlatDim_def, vectorSpan_eq_dirSubspace]
              omega
            omega
          obtain ⟨_, _, hd⟩ := inter_hypPair_mem_affineFlatFinset hYP'_not_le a
          rw [Set.inter_comm] at hd
          have h1 := hP'_ind_B.2
          rw [← hYP'_set] at h1
          rw [← hYP'_set, ← affineFlatDim_def]
          omega
        by_cases hsubH' : ZI₀.set ⊆ affineHyperplaneSet (hypPair α' a')
        · obtain ⟨v₀, hv₀_zero, hv₀_Z⟩ := exists_zeroFlat_mem_of_isEssentialArr hA ZI₀
          have hv₀_H : v₀ ∈ affineHyperplaneSet (hypPair α a) :=
            (lemma_3_2 hle ⟨hsubH' hv₀_Z, hv₀_zero⟩).1
          have hv₀_H' : v₀ ∈ (hypFlatInExtendArr A α a hα).set := by
            rw [set_hypFlatInExtendArr]; exact hv₀_H
          obtain ⟨w, hw⟩ := (mem_affineFlat_set_iff_add_dirSubspace _).mp hv₀_H'
          refine ⟨w, Set.mem_iInter₂.mpr fun r hr ↦ ?_⟩
          dsimp only [B]
          rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply,
            mem_affineHyperplaneSet_arrRestrict, directToRestrictHypEquiv_apply,
            extendArr_castSucc, hw]
          exact Set.mem_iInter₂.mp (hZI₀_set ▸ hv₀_Z) r hr
        · have hx₁Z : x₁ ∈ ZI₀.set := by rw [← hI'_int]; exact hx₁I'
          have hZI₀_not_le : ¬ dirSubspace ZI₀ ≤ LinearMap.ker (dotForm α') := fun hle_k ↦
            hsubH' (subset_hypPair_of_dirSubspace_le ZI₀ hx₁Z hx₁H' hle_k)
          obtain ⟨_, _, hd⟩ := inter_hypPair_mem_affineFlatFinset hZI₀_not_le a'
          rw [Set.inter_comm] at hd
          have hZI₀_dim : affineFlatDim ZI₀ = d - E.card := by omega
          have hsub_YP' : ZI₀.set ⊆ YP'.set := hYP'_set.symm ▸ hsub_P'
          have hdir_eq : vectorSpan F ZI₀.set = vectorSpan F YP'.set :=
            Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono F hsub_YP')
              (by rw [← affineFlatDim_def, ← affineFlatDim_def, hZI₀_dim, affineFlatDim_def,
                hYP'_set, hP'_dim])
          have hYP'_eq_ZI₀ : YP'.set = ZI₀.set := by
            refine Set.Subset.antisymm (fun x hx ↦ ?_) hsub_YP'
            have hvw : x - x₁ ∈ dirSubspace ZI₀ := by
              rw [← vectorSpan_eq_dirSubspace ZI₀, hdir_eq]
              simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx (hsub_YP' hx₁Z)
            obtain ⟨⟨u, hu⟩, hxu⟩ := (mem_affineFlat_set_iff_add_dirSubspace ZI₀).mp hx₁Z
            exact (mem_affineFlat_set_iff_add_dirSubspace ZI₀).mpr
              ⟨⟨u + (x - x₁), (dirSubspace ZI₀).add_mem hu hvw⟩,
                by rw [← add_assoc, hxu, add_sub_cancel]⟩
          refine ⟨w₀, Set.mem_iInter₂.mpr fun r hr ↦ ?_⟩
          dsimp only [B]
          rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply,
            mem_affineHyperplaneSet_arrRestrict, directToRestrictHypEquiv_apply,
            extendArr_castSucc]
          exact Set.mem_iInter₂.mp (hZI₀_set ▸ hYP'_eq_ZI₀ ▸ hYP'_set.symm ▸ hxw₀) r hr
      obtain ⟨C₀, hC₀_sub, hC₀_circ⟩ :=
        exists_circuit_subset_of_not_isAffinelyIndep hI₀_ne hI₀_not_ind
      have hC₀_circ' := (isAffineCircuit_def _ _).mp hC₀_circ
      have hC₀_ne : C₀.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
        apply hC₀_circ'.2.1
        rw [isAffinelyIndep_iff_linearIndependent]
        exact ⟨⟨0, by simp⟩, linearIndependent_empty_type⟩
      let m₀ := @Finset.min' U ord C₀ hC₀_ne
      have hm₀_mem : m₀ ∈ C₀ := @Finset.min'_mem U ord C₀ hC₀_ne
      have hm₀_le : @LE.le U ord.toLE k₀ m₀ := by
        rw [hord_compat, hk₀_emb]
        exact @Finset.min'_le U' ord' I' (emb m₀)
          (hI₀_map ▸ Finset.mem_map_of_mem _ (hC₀_sub hm₀_mem))
      have hm₀_ge : @LE.le U ord.toLE m₀ k₀ :=
        @Finset.min'_le U ord C₀ k₀ (by
          by_contra hk₀_not
          have hC₀_sub_E : C₀ ⊆ (@Finset.erase U' ord'.toDecidableEq I' k').preimage emb
              emb.injective.injOn := fun u hu ↦ by
            rw [Finset.mem_preimage, @Finset.mem_erase U' ord'.toDecidableEq]
            exact ⟨fun heq ↦ hk₀_not (emb.injective (heq.trans hk₀_emb.symm) ▸ hu),
              hI₀_map ▸ Finset.mem_map_of_mem _ (hC₀_sub hu)⟩
          have hE_pre_sub : ((@Finset.erase U' ord'.toDecidableEq I' k').preimage emb
              emb.injective.injOn) ⊆ S := fun u hu ↦ by
            obtain ⟨u', hu', heq⟩ := Finset.mem_map.mp (hC'S (Finset.mem_preimage.mp hu))
            exact emb.injective heq ▸ hu'
          have hC₀_ind : IsAffinelyIndep B C₀ := by
            have hC₀_sub_S : C₀ ⊆ S := hC₀_sub_E.trans hE_pre_sub
            rw [isAffinelyIndep_iff_linearIndependent] at hSind ⊢
            exact ⟨hSind.1.mono (Set.biInter_subset_biInter_left hC₀_sub_S),
              hSind.2.comp (fun i : C₀ ↦ ⟨i.1, hC₀_sub_S i.2⟩)
                fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
          exact hC₀_circ'.2.1 hC₀_ind)
      have hm₀_eq_k₀ : m₀ = k₀ := @le_antisymm U ord.toPartialOrder m₀ k₀ hm₀_ge hm₀_le
      refine hnbc (@Finset.erase U ord.toDecidableEq C₀ m₀)
        ((isAffineBrokenCircuit_def B ord _).mpr ⟨C₀, hC₀_ne, hC₀_circ, rfl⟩) fun u hu ↦ ?_
      rw [@Finset.mem_erase U ord.toDecidableEq, hm₀_eq_k₀] at hu
      have hu_in_I' : emb u ∈ I' := hI₀_map ▸ Finset.mem_map_of_mem _ (hC₀_sub hu.2)
      have hu_ne_k' : emb u ≠ k' := fun h ↦ hu.1 (emb.injective (h.trans hk₀_emb.symm))
      have hu_in_Smap : emb u ∈ S.map emb :=
        hC'S ((@Finset.mem_erase U' ord'.toDecidableEq (emb u) k' I').mpr ⟨hu_ne_k', hu_in_I'⟩)
      obtain ⟨u', hu'S, heq⟩ := Finset.mem_map.mp hu_in_Smap
      exact emb.injective heq ▸ hu'S
    by_cases hi : i ≤ d - 1
    · exact h_le_of_le i hi
    · have hd_pos : 1 ≤ d := by
        by_contra hd0; push Not at hd0; have hd_eq : d = 0 := by omega
        subst hd_eq; exact hα (funext fun j ↦ Fin.elim0 j)
      have hB_eq : whitneyFirstUnsigned B i = whitneyFirstUnsigned B (d - 1) := by
        rw [whitneyFirstUnsigned_def, whitneyFirstUnsigned_def, hdim_B,
          show (d - 1) - i = 0 by omega, Nat.sub_self]
      have hB'_eq : whitneyFirstUnsigned B' i = whitneyFirstUnsigned B' (d - 1) := by
        rw [whitneyFirstUnsigned_def, whitneyFirstUnsigned_def, hdim_B',
          show (d - 1) - i = 0 by omega, Nat.sub_self]
      rw [hB_eq, hB'_eq]
      exact h_le_of_le (d - 1) le_rfl
  · -- Part 2: `W_i(A / H) ≤ W_i(A / H')` via rank-preserving injection
    let H := hypFlatInExtendArr A α a hα
    let H' := hypFlatInExtendArr A α' a' hα'
    have hHset : H.set = affineHyperplaneSet (hypPair α a) := set_hypFlatInExtendArr A α a hα
    have hH'set : H'.set = affineHyperplaneSet (hypPair α' a') := set_hypFlatInExtendArr A α' a' hα'
    let basisOf : AffineFlat B → Finset U := fun Y ↦
      (exists_affineBasis_of_affineFlat B Y).choose
    have hbasis_ind : ∀ Y : AffineFlat B, IsAffinelyIndep B (basisOf Y) := fun Y ↦
      (exists_affineBasis_of_affineFlat B Y).choose_spec.1
    have hbasis_card : ∀ Y : AffineFlat B, (basisOf Y).card = (d - 1) - affineFlatDim Y :=
      fun Y ↦ hdim_B ▸ (exists_affineBasis_of_affineFlat B Y).choose_spec.2.1
    have hbasis_set : ∀ Y : AffineFlat B,
        (⋂ r ∈ basisOf Y, affineHyperplaneSet (B r)) = Y.set := fun Y ↦
      (exists_affineBasis_of_affineFlat B Y).choose_spec.2.2
    have hmap_ind : ∀ Y : AffineFlat B, IsAffinelyIndep B' ((basisOf Y).map emb) := fun Y ↦
      directRestrictHyp_isAffinelyIndep_mono hA hα hα' hle (basisOf Y) (hbasis_ind Y)
    let θ : AffineFlat B → AffineFlat B' := fun Y ↦
      let hne' := ((isAffinelyIndep_def B' _).mp (hmap_ind Y)).1
      let S' := ((basisOf Y).map emb).filter fun r' ↦ (B' r').1 ≠ 0
      ⟨OrderDual.toDual (⋂ r' ∈ (basisOf Y).map emb, affineHyperplaneSet (B' r')),
        mem_affineFlatFinset_iff.mpr ⟨hne', S', fun r' hr' ↦ (Finset.mem_filter.mp hr').2, by
          refine Set.ext fun v ↦ ?_
          rw [OrderDual.ofDual_toDual, Set.mem_iInter₂, Set.mem_iInter₂]
          refine ⟨fun h r' hr' ↦ ?_, fun h r' hr' ↦ h r' (Finset.mem_filter.mp hr').1⟩
          by_cases hr0 : (B' r').1 = 0
          · obtain ⟨v₀, hv₀⟩ := hne'
            have hvr := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hv₀ r' hr')
            rw [hr0, LinearMap.zero_apply] at hvr
            rw [mem_affineHyperplaneSet_iff, hr0, LinearMap.zero_apply, hvr]
          · exact h r' (Finset.mem_filter.mpr ⟨hr', hr0⟩)⟩⟩
    have hθ_set : ∀ Y : AffineFlat B,
        (θ Y).set = ⋂ r' ∈ (basisOf Y).map emb, affineHyperplaneSet (B' r') := fun _ ↦ rfl
    have hθ_dim : ∀ Y : AffineFlat B, affineFlatDim (θ Y) = affineFlatDim Y := fun Y ↦ by
      have hc1 := ((isAffinelyIndep_def B' _).mp (hmap_ind Y)).2
      rw [hdim_B', ← hθ_set Y, ← affineFlatDim_def, Finset.card_map, hbasis_card Y] at hc1
      have hle1 : affineFlatDim (θ Y) ≤ d - 1 := by
        rw [affineFlatDim_def, ← hdim_B']; exact Submodule.finrank_le _
      have hle2 : affineFlatDim Y ≤ d - 1 := by
        rw [affineFlatDim_def, ← hdim_B]; exact Submodule.finrank_le _
      omega
    have hθ_sub_of_eq : ∀ Y₁ Y₂ : AffineFlat B, θ Y₁ = θ Y₂ → Y₁.set ⊆ Y₂.set := by
      intro Y₁ Y₂ heq
      by_contra hnot_sub
      rw [← hbasis_set Y₂] at hnot_sub
      obtain ⟨r₀, hr₀_I₂, hr₀_not⟩ :
          ∃ r₀ ∈ basisOf Y₂, ¬ Y₁.set ⊆ affineHyperplaneSet (B r₀) := by
        by_contra hall; push Not at hall
        apply hnot_sub; intro v hv; exact Set.mem_iInter₂.mpr fun r hr ↦ hall r hr hv
      have hθ_eq_set : (θ Y₁).set = (θ Y₂).set := congrArg AffineFlat.set heq
      let affY₁ := affineHyperplaneSet (hypPair α a) ∩
        ⋂ r ∈ basisOf Y₁, affineHyperplaneSet (A r.1)
      let affY' := affineHyperplaneSet (hypPair α' a') ∩
        ⋂ r ∈ basisOf Y₁, affineHyperplaneSet (A r.1)
      have haffY₁_img :
          (fun v : ↥(dirSubspace H) ↦ basePoint H + v.1) '' Y₁.set = affY₁ := by
        rw [← hbasis_set Y₁]
        exact directRestrictHyp_iInter_image_eq A α a hα (basisOf Y₁)
      have haffY'_img :
          (fun v : ↥(dirSubspace H') ↦ basePoint H' + v.1) '' (θ Y₁).set = affY' := by
        have himg := directRestrictHyp_iInter_image_eq A α' a' hα' ((basisOf Y₁).map emb)
        have hinter_emb : (⋂ r' ∈ (basisOf Y₁).map emb, affineHyperplaneSet (A r'.1)) =
            ⋂ r ∈ basisOf Y₁, affineHyperplaneSet (A r.1) := by
          ext x
          simp only [Finset.mem_map, Set.mem_iInter, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂]
          rfl
        rw [hθ_set Y₁, himg, hinter_emb]
      have haffY'_sub_r₀ : affY' ⊆ affineHyperplaneSet (A r₀.1) := by
        rw [← haffY'_img, hθ_eq_set, hθ_set Y₂]
        rintro _ ⟨v, hv, rfl⟩
        have hvr := Set.mem_iInter₂.mp hv (emb r₀) (Finset.mem_map_of_mem _ hr₀_I₂)
        dsimp only [B'] at hvr
        rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply,
          mem_affineHyperplaneSet_arrRestrict, directToRestrictHypEquiv_apply,
          extendArr_castSucc] at hvr
        exact hvr
      have hne_affY' : affY'.Nonempty := by
        rw [← haffY'_img]; exact (θ Y₁).set_nonempty.image _
      let Z₁ := affineFlatOfSubtypeInter A (basisOf Y₁) ⟨hne_affY'.choose, hne_affY'.choose_spec.2⟩
      have hZ₁_set : Z₁.set = ⋂ r ∈ basisOf Y₁, affineHyperplaneSet (A r.1) :=
        set_affineFlatOfSubtypeInter A (basisOf Y₁) _
      have hr₀_lin : (A r₀.1).1 ≠ 0 := fun h0 ↦ by
        obtain ⟨x', hx'⟩ := hne_affY'
        have hx'r := mem_affineHyperplaneSet_iff.mp (haffY'_sub_r₀ hx')
        rw [h0, LinearMap.zero_apply] at hx'r
        apply r₀.2; intro x _
        rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply, hx'r]
      have hZ₁_not_le_r₀ : ¬ dirSubspace Z₁ ≤ LinearMap.ker (A r₀.1).1 := by
        intro hle_r₀
        have hZ₁_sub_r₀ : Z₁.set ⊆ affineHyperplaneSet (A r₀.1) := by
          intro x hx
          obtain ⟨⟨v, hv⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Z₁).mp hx
          obtain ⟨⟨v₀, hv₀⟩, hxv₀⟩ :=
            (mem_affineFlat_set_iff_add_dirSubspace Z₁).mp (hZ₁_set ▸ hne_affY'.choose_spec.2)
          have hxr₀ := mem_affineHyperplaneSet_iff.mp (haffY'_sub_r₀ hne_affY'.choose_spec)
          rw [← hxv₀, map_add, LinearMap.mem_ker.mp (hle_r₀ hv₀), add_zero] at hxr₀
          rw [mem_affineHyperplaneSet_iff, map_add, LinearMap.mem_ker.mp (hle_r₀ hv),
            add_zero, hxr₀]
        apply hr₀_not; intro v hv
        have hmem_aff : basePoint H + v.1 ∈ affY₁ := haffY₁_img ▸ ⟨v, hv, rfl⟩
        have hmem_r₀ : basePoint H + v.1 ∈ affineHyperplaneSet (A r₀.1) :=
          hZ₁_sub_r₀ (hZ₁_set.symm ▸ hmem_aff.2)
        dsimp only [B]
        rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply, mem_affineHyperplaneSet_arrRestrict,
          directToRestrictHypEquiv_apply, extendArr_castSucc]
        exact hmem_r₀
      have hZ₁_not_le_r₀' : ¬ dirSubspace Z₁ ≤ LinearMap.ker (dotForm (normalVec A r₀.1)) := by
        simpa using hZ₁_not_le_r₀
      obtain ⟨hne_Z₁', hmem_Z₁', hdim_Z₁'⟩ :=
        inter_hypPair_mem_affineFlatFinset hZ₁_not_le_r₀' (A r₀.1).2
      have hhyp_r₀ : hypPair (normalVec A r₀.1) (A r₀.1).2 = A r₀.1 := by
        rw [hypPair_def, dotForm_normalVec]
      rw [hhyp_r₀] at hne_Z₁' hmem_Z₁' hdim_Z₁'
      have hmem_Z₁'_A : Z₁.set ∩ affineHyperplaneSet (A r₀.1) ∈ affineFlatFinset A := by
        obtain ⟨_, S₁, hS₁, hS₁_eq⟩ := mem_affineFlatFinset_iff.mp Z₁.2
        refine mem_affineFlatFinset_iff.mpr ⟨hne_Z₁', insert r₀.1 S₁,
          fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hr₀_lin) (hS₁ j), ?_⟩
        ext x; simp only [Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
        refine ⟨fun h ↦ ⟨?_, h r₀.1 (Or.inl rfl)⟩, fun ⟨hxZ, hxr⟩ j hj ↦ ?_⟩
        · rw [AffineFlat.set_def, ← hS₁_eq]
          exact Set.mem_iInter₂.mpr fun j hjS ↦ h j (Or.inr hjS)
        · rcases hj with rfl | hjS
          · exact hxr
          · rw [AffineFlat.set_def, ← hS₁_eq] at hxZ
            exact Set.mem_iInter₂.mp hxZ j hjS
      let Z₁' : AffineFlat A :=
        ⟨OrderDual.toDual (Z₁.set ∩ affineHyperplaneSet (A r₀.1)), hmem_Z₁'_A⟩
      have hZ₁'_set : Z₁'.set = Z₁.set ∩ affineHyperplaneSet (A r₀.1) := rfl
      have haffY'_eq_inter' : affY' = affineHyperplaneSet (hypPair α' a') ∩ Z₁'.set := by
        ext x; simp only [affY', hZ₁'_set, hZ₁_set, Set.mem_inter_iff]
        exact ⟨fun ⟨hxH', hxZ⟩ ↦ ⟨hxH', hxZ, haffY'_sub_r₀ ⟨hxH', hxZ⟩⟩,
          fun ⟨hxH', hxZ, _⟩ ↦ ⟨hxH', hxZ⟩⟩
      have haffY'_dim : finrank F (vectorSpan F affY') = (d - 1) - (basisOf Y₁).card := by
        have h1 := (directRestrictHyp_isAffinelyIndep_iff A α a hα (basisOf Y₁)).mp (hbasis_ind Y₁)
        have h2 := (directRestrictHyp_isAffinelyIndep_iff A α' a' hα' ((basisOf Y₁).map emb)).mp
          (hmap_ind Y₁)
        have hinter_emb : (⋂ r' ∈ (basisOf Y₁).map emb, affineHyperplaneSet (A r'.1)) =
            ⋂ r ∈ basisOf Y₁, affineHyperplaneSet (A r.1) := by
          ext x
          simp only [Finset.mem_map, Set.mem_iInter, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂]
          rfl
        rw [hinter_emb, Finset.card_map] at h2
        have h2' : (d - 1) - finrank F (vectorSpan F affY') = (basisOf Y₁).card := h2.2
        have hle_bd : (basisOf Y₁).card ≤ d - 1 := by
          rw [hbasis_card Y₁]; exact Nat.sub_le _ _
        have hle_fin : finrank F (vectorSpan F affY') ≤ d - 1 := by
          have h3 := Submodule.finrank_mono (vectorSpan_inter_hypPair_le_ker α' a'
            (⋂ r ∈ basisOf Y₁, affineHyperplaneSet (A r.1)))
          change finrank F (vectorSpan F affY') ≤ _ at h3
          have h4 := finrank_dirSubspace_hypFlatInExtendArr A α' a' hα'
          rw [dirSubspace_hypFlatInExtendArr] at h4
          omega
        omega
      have hd_pos : 0 < d := by
        by_contra hd0; push Not at hd0; have hd_eq : d = 0 := by omega
        subst hd_eq; exact hα (funext fun i ↦ Fin.elim0 i)
      have hZ₁'_dim_eq : affineFlatDim Z₁' = (d - 1) - (basisOf Y₁).card := by
        have hle1 : finrank F (vectorSpan F affY') ≤ affineFlatDim Z₁' := by
          rw [affineFlatDim_def, haffY'_eq_inter']
          exact Submodule.finrank_mono (vectorSpan_mono F Set.inter_subset_right)
        rw [haffY'_dim] at hle1
        have hdimZ₁'_pred : affineFlatDim Z₁' + 1 = affineFlatDim Z₁ := by
          rw [affineFlatDim_def, hZ₁'_set]; exact hdim_Z₁'
        have h1 := (directRestrictHyp_isAffinelyIndep_iff A α a hα (basisOf Y₁)).mp (hbasis_ind Y₁)
        have h1_card : (d - 1) - finrank F (vectorSpan F affY₁) = (basisOf Y₁).card := h1.2
        have hZ₁_le_affY₁ : affineFlatDim Z₁ ≤ finrank F (vectorSpan F affY₁) + 1 := by
          have haffY₁_eq : affY₁ = Z₁.set ∩ affineHyperplaneSet (hypPair α a) := by
            rw [hZ₁_set, Set.inter_comm]
          by_cases hle_H : dirSubspace Z₁ ≤ LinearMap.ker (dotForm α)
          · have hZ₁_sub_H : Z₁.set ⊆ affineHyperplaneSet (hypPair α a) :=
              subset_hypPair_of_dirSubspace_le Z₁
                (hZ₁_set.symm ▸ h1.1.choose_spec.2) h1.1.choose_spec.1 hle_H
            have heq_set : affY₁ = Z₁.set := by
              rw [haffY₁_eq]; exact Set.inter_eq_left.mpr hZ₁_sub_H
            rw [affineFlatDim_def, ← heq_set]; omega
          · obtain ⟨_, _, hdrop⟩ := inter_hypPair_mem_affineFlatFinset hle_H a
            rw [← haffY₁_eq] at hdrop
            omega
        clear h1
        have hle_bd : (basisOf Y₁).card ≤ d - 1 := by
          rw [hbasis_card Y₁]; exact Nat.sub_le _ _
        have hle_fin : finrank F (vectorSpan F affY₁) ≤ d - 1 := by
          have h3 := Submodule.finrank_mono (vectorSpan_inter_hypPair_le_ker α a
            (⋂ r ∈ basisOf Y₁, affineHyperplaneSet (A r.1)))
          change finrank F (vectorSpan F affY₁) ≤ _ at h3
          have h4 := finrank_dirSubspace_hypFlatInExtendArr A α a hα
          rw [dirSubspace_hypFlatInExtendArr] at h4
          omega
        omega
      have hZ₁'_eq_affY' : Z₁'.set = affY' := by
        refine Set.Subset.antisymm (fun x hx ↦ ?_) (haffY'_eq_inter' ▸ Set.inter_subset_right)
        obtain ⟨y₀, hy₀⟩ := hne_affY'
        have hy₀Z : y₀ ∈ Z₁'.set := (haffY'_eq_inter' ▸ Set.inter_subset_right) hy₀
        have hdir_eq : vectorSpan F affY' = vectorSpan F Z₁'.set :=
          Submodule.eq_of_le_of_finrank_eq
            (vectorSpan_mono F (haffY'_eq_inter' ▸ Set.inter_subset_right))
            (by rw [← affineFlatDim_def, haffY'_dim, hZ₁'_dim_eq])
        have hv_aff : x - y₀ ∈ vectorSpan F affY' := by
          rw [hdir_eq]; simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx hy₀Z
        have hvw : x - y₀ ∈ dirSubspace Z₁' := by
          rw [← vectorSpan_eq_dirSubspace Z₁', ← hdir_eq]; exact hv_aff
        obtain ⟨⟨u, hu⟩, hyu⟩ := (mem_affineFlat_set_iff_add_dirSubspace Z₁').mp hy₀Z
        have hx_in : x ∈ Z₁'.set := (mem_affineFlat_set_iff_add_dirSubspace Z₁').mpr
          ⟨⟨u + (x - y₀), (dirSubspace Z₁').add_mem hu hvw⟩,
            by rw [← add_assoc, hyu, add_sub_cancel]⟩
        rw [haffY'_eq_inter'] at hy₀ ⊢
        refine ⟨?_, hx_in⟩
        have hvw_ker : x - y₀ ∈ LinearMap.ker (dotForm α') :=
          vectorSpan_inter_hypPair_le_ker α' a' _ hv_aff
        have hy₀H := mem_affineHyperplaneSet_hypPair.mp hy₀.1
        rw [mem_affineHyperplaneSet_hypPair]
        have hk := LinearMap.mem_ker.mp hvw_ker
        rw [dotForm_apply] at hk
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hk
        linear_combination hk + hy₀H
      obtain ⟨v₀, hv₀_zero, hv₀_Z₁'⟩ := exists_zeroFlat_mem_of_isEssentialArr hA Z₁'
      have hv₀_H : v₀ ∈ affineHyperplaneSet (hypPair α a) :=
        (lemma_3_2 hle ⟨(hZ₁'_eq_affY' ▸ hv₀_Z₁').1, hv₀_zero⟩).1
      have hZ₁'_not_sub_H : ¬ Z₁'.set ⊆ affineHyperplaneSet (hypPair α a) := by
        intro hsubH
        have hZ₁'_sub_affY₁ : Z₁'.set ⊆ affY₁ := fun x hx ↦ ⟨hsubH hx, hx.1⟩
        have haffY₁_dim : finrank F (vectorSpan F affY₁) = (d - 1) - (basisOf Y₁).card := by
          have h1 :=
            (directRestrictHyp_isAffinelyIndep_iff A α a hα (basisOf Y₁)).mp (hbasis_ind Y₁)
          have h1' : (d - 1) - finrank F (vectorSpan F affY₁) = (basisOf Y₁).card := h1.2
          have hle_bd : (basisOf Y₁).card ≤ d - 1 := by
            rw [hbasis_card Y₁]; exact Nat.sub_le _ _
          have hle_fin : finrank F (vectorSpan F affY₁) ≤ d - 1 := by
            have h3 := Submodule.finrank_mono (vectorSpan_inter_hypPair_le_ker α a
              (⋂ r ∈ basisOf Y₁, affineHyperplaneSet (A r.1)))
            change finrank F (vectorSpan F affY₁) ≤ _ at h3
            have h4 := finrank_dirSubspace_hypFlatInExtendArr A α a hα
            rw [dirSubspace_hypFlatInExtendArr] at h4
            omega
          omega
        have hZ₁'_eq_affY₁ : Z₁'.set = affY₁ := by
          refine Set.Subset.antisymm hZ₁'_sub_affY₁ (fun x hx ↦ ?_)
          have hdir_eq : vectorSpan F Z₁'.set = vectorSpan F affY₁ :=
            Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono F hZ₁'_sub_affY₁)
              (by rw [← affineFlatDim_def, hZ₁'_dim_eq, haffY₁_dim])
          obtain ⟨y₀, hy₀⟩ := Z₁'.set_nonempty
          have hvw : x - y₀ ∈ dirSubspace Z₁' := by
            rw [← vectorSpan_eq_dirSubspace Z₁', hdir_eq]
            simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx (hZ₁'_sub_affY₁ hy₀)
          obtain ⟨⟨u, hu⟩, hyu⟩ := (mem_affineFlat_set_iff_add_dirSubspace Z₁').mp hy₀
          exact (mem_affineFlat_set_iff_add_dirSubspace Z₁').mpr
            ⟨⟨u + (x - y₀), (dirSubspace Z₁').add_mem hu hvw⟩,
              by rw [← add_assoc, hyu, add_sub_cancel]⟩
        apply hr₀_not; intro v hv
        have hmem_aff : basePoint H + v.1 ∈ affY₁ := haffY₁_img ▸ ⟨v, hv, rfl⟩
        have hmem_r₀ : basePoint H + v.1 ∈ affineHyperplaneSet (A r₀.1) :=
          (hZ₁'_eq_affY₁ ▸ hmem_aff).2
        dsimp only [B]
        rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply, mem_affineHyperplaneSet_arrRestrict,
          directToRestrictHypEquiv_apply, extendArr_castSucc]
        exact hmem_r₀
      have hZ₁'_not_le_H : ¬ dirSubspace Z₁' ≤ LinearMap.ker (dotForm α) := fun hle_k ↦
        hZ₁'_not_sub_H (subset_hypPair_of_dirSubspace_le Z₁' hv₀_Z₁' hv₀_H hle_k)
      obtain ⟨hne_ins, _, hdim_ins⟩ := inter_hypPair_mem_affineFlatFinset hZ₁'_not_le_H a
      rw [Set.inter_comm] at hne_ins hdim_ins
      have hr₀_not_I₁ : r₀ ∉ basisOf Y₁ := fun hr₀_in ↦
        hr₀_not fun v hv ↦ Set.mem_iInter₂.mp (hbasis_set Y₁ ▸ hv) r₀ hr₀_in
      have hinter_ins_eq : affineHyperplaneSet (hypPair α a) ∩ Z₁'.set =
          affineHyperplaneSet (hypPair α a) ∩
            ⋂ r ∈ insert r₀ (basisOf Y₁), affineHyperplaneSet (A r.1) := by
        ext x; simp only [hZ₁'_set, hZ₁_set, Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
        exact ⟨fun ⟨hxH, hxZ, hxr⟩ ↦ ⟨hxH, fun r hr ↦ hr.elim (fun h ↦ h ▸ hxr) (hxZ r)⟩,
          fun ⟨hxH, hx⟩ ↦ ⟨hxH, fun r hr ↦ hx r (Or.inr hr), hx r₀ (Or.inl rfl)⟩⟩
      have hins_ind : IsAffinelyIndep B (insert r₀ (basisOf Y₁)) := by
        rw [directRestrictHyp_isAffinelyIndep_iff, ← hinter_ins_eq]
        refine ⟨hne_ins, ?_⟩
        rw [Finset.card_insert_of_notMem hr₀_not_I₁]
        have hle_bd : (basisOf Y₁).card + 1 ≤ d - 1 := by
          have h3 := Submodule.finrank_mono (vectorSpan_inter_hypPair_le_ker α a Z₁'.set)
          have h4 := finrank_dirSubspace_hypFlatInExtendArr A α a hα
          rw [dirSubspace_hypFlatInExtendArr] at h4
          omega
        omega
      have hins_ind' := directRestrictHyp_isAffinelyIndep_mono hA hα hα' hle
        (insert r₀ (basisOf Y₁)) hins_ind
      have hsub_θ : (θ Y₁).set ⊆
          ⋂ r' ∈ (insert r₀ (basisOf Y₁)).map emb, affineHyperplaneSet (B' r') := by
        intro v hv
        rw [Finset.map_insert]
        refine Set.mem_iInter₂.mpr fun r' hr' ↦ ?_
        rcases Finset.mem_insert.mp hr' with rfl | hr'_I₁
        · rw [hθ_eq_set, hθ_set Y₂] at hv
          exact Set.mem_iInter₂.mp hv (emb r₀) (Finset.mem_map_of_mem _ hr₀_I₂)
        · rw [hθ_set Y₁] at hv
          exact Set.mem_iInter₂.mp hv r' hr'_I₁
      have hdim_le_ins' : affineFlatDim (θ Y₁) ≤
          finrank F (vectorSpan F
            (⋂ r' ∈ (insert r₀ (basisOf Y₁)).map emb, affineHyperplaneSet (B' r'))) := by
        rw [affineFlatDim_def]; exact Submodule.finrank_mono (vectorSpan_mono F hsub_θ)
      have hc_ins' := ((isAffinelyIndep_def B' _).mp hins_ind').2
      rw [hdim_B', Finset.card_map, Finset.card_insert_of_notMem hr₀_not_I₁] at hc_ins'
      change (d - 1) - finrank F (vectorSpan F
        (⋂ r' ∈ (insert r₀ (basisOf Y₁)).map emb, affineHyperplaneSet (B' r'))) =
        (basisOf Y₁).card + 1 at hc_ins'
      have hθ_dim_eq : affineFlatDim (θ Y₁) = (d - 1) - (basisOf Y₁).card := by
        rw [hθ_dim Y₁, hbasis_card Y₁]
        have hle2 : affineFlatDim Y₁ ≤ d - 1 := by
          rw [affineFlatDim_def, ← hdim_B]; exact Submodule.finrank_le _
        omega
      omega
    have hθ_inj : Function.Injective θ := fun Y₁ Y₂ heq ↦
      AffineFlat.ext (Set.Subset.antisymm (hθ_sub_of_eq Y₁ Y₂ heq) (hθ_sub_of_eq Y₂ Y₁ heq.symm))
    rw [whitneySecond_def, whitneySecond_def]
    refine Finset.card_le_card_of_injOn θ (fun Y hY ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun _ _ _ _ h ↦ hθ_inj h)
    rw [hdim_B', hθ_dim Y]
    rw [Finset.mem_coe, Finset.mem_filter, hdim_B] at hY
    exact hY.2

/-- Region-count monotonicity in **Corollary 6.2** (`\label{restriction1}`, lines 804–848):
when `F = ℝ`, `r(A / H_{α, a}) ≤ r(A / H_{α', a'})`. -/
theorem corollary_6_2_regionCount
    {A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hA : IsEssentialArr A)
    {α α' : Fin d → ℝ} {a a' : ℝ} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}]
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α' a' hα').set ⊆
      affineHyperplaneSet (extendArr A α' a' k)}] :
    regionCount (arrRestrictHyp A α a hα) ≤ regionCount (arrRestrictHyp A α' a' hα') := by
  classical
  have hsum : ∀ (β : Fin d → ℝ) (b : ℝ) (hβ : β ≠ 0)
      [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A β b hβ).set ⊆
        affineHyperplaneSet (extendArr A β b k)}],
      (regionCount (arrRestrictHyp A β b hβ) : ℤ) =
        ∑ i ∈ Finset.range d, (whitneyFirstUnsigned (arrRestrictHyp A β b hβ) i : ℤ) := by
    intro β b hβ _
    rw [regionCount_eq_eval_neg_one]
    have hdim : finrank ℝ (dirSubspace (hypFlatInExtendArr A β b hβ)) = d - 1 := by
      have h1 := finrank_dirSubspace_hypFlatInExtendArr A β b hβ; omega
    have hnotA := not_hasAmbientHyperplane_arrRestrictHyp A β b hβ
    have hdeg : (charPolyExt (arrRestrictHyp A β b hβ)).natDegree < d := by
      rw [charPolyExt_of_not_hasAmbientHyperplane hnotA]
      refine Nat.lt_of_le_of_lt (m := d - 1)
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) ?_
      · rw [charPolyAffine_def, ← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun X _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have hle_X : affineFlatDim X ≤ d - 1 := by
          rw [affineFlatDim_def, ← hdim]; exact Submodule.finrank_le _
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hle_X) (not_le_of_gt hn)
      · have hd_pos : 0 < d := by
          by_contra hd0; push Not at hd0; have hd_eq : d = 0 := by omega
          subst hd_eq; exact hβ (funext fun i ↦ Fin.elim0 i)
        omega
    rw [hdim, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hcoeff := neg_one_pow_mul_coeff_charPolyExt hnotA (by rw [hdim]; omega : i ≤ _)
    rw [hdim] at hcoeff
    have hpow : (-1 : ℤ) ^ (d - 1) * (-1 : ℤ) ^ (d - 1 - i) = (-1 : ℤ) ^ i := by
      rw [← pow_add, show d - 1 + (d - 1 - i) = 2 * (d - 1 - i) + i by omega, pow_add, pow_mul]
      norm_num
    calc (-1 : ℤ) ^ (d - 1) * ((charPolyExt (arrRestrictHyp A β b hβ)).coeff (d - 1 - i) *
          (-1 : ℤ) ^ (d - 1 - i))
        = ((-1 : ℤ) ^ (d - 1) * (-1 : ℤ) ^ (d - 1 - i)) *
            (charPolyExt (arrRestrictHyp A β b hβ)).coeff (d - 1 - i) := by ring
      _ = (-1 : ℤ) ^ i * (charPolyExt (arrRestrictHyp A β b hβ)).coeff (d - 1 - i) := by rw [hpow]
      _ = (whitneyFirstUnsigned (arrRestrictHyp A β b hβ) i : ℤ) := hcoeff
  zify
  rw [hsum α a hα, hsum α' a' hα']
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Nat.cast_le.mpr (corollary_6_2_whitney hA hα hα' hle i).1

/-- Combined **Corollary 6.2** (`\label{restriction1}`, lines 804–848): if `A` is essential over
`ℝ` and `X_{(α, a)} ⊆ X_{(α', a')}` in `L(Ã)` with `α ≠ 0` and `α' ≠ 0`, then for every
`i : ℕ`, `w_i^+(A / H_{α, a}) ≤ w_i^+(A / H_{α', a'})`,
`W_i(A / H_{α, a}) ≤ W_i(A / H_{α', a'})`, and `r(A / H_{α, a}) ≤ r(A / H_{α', a'})`. -/
theorem corollary_6_2
    {A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hA : IsEssentialArr A)
    {α α' : Fin d → ℝ} {a a' : ℝ} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}]
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α' a' hα').set ⊆
      affineHyperplaneSet (extendArr A α' a' k)}]
    (i : ℕ) :
    whitneyFirstUnsigned (arrRestrictHyp A α a hα) i ≤
      whitneyFirstUnsigned (arrRestrictHyp A α' a' hα') i ∧
    whitneySecond (arrRestrictHyp A α a hα) i ≤
      whitneySecond (arrRestrictHyp A α' a' hα') i ∧
    regionCount (arrRestrictHyp A α a hα) ≤
      regionCount (arrRestrictHyp A α' a' hα') :=
  ⟨(corollary_6_2_whitney hA hα hα' hle i).1,
   (corollary_6_2_whitney hA hα hα' hle i).2,
   corollary_6_2_regionCount hA hα hα' hle⟩

end Corollary62

end Papers.arxiv_2308_09885
