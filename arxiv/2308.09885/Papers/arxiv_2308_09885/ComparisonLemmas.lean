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

public import Papers.arxiv_2308_09885.Classification
public import Papers.arxiv_2308_09885.NBCAndZaslavsky

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Flat Transfer and Rank Monotonicity Lemmas for One-Element Extensions

Formalization of Section 4.1 (`\label{SEC3}`, lines 590–666) of Hang Cai, Houshan Fu, and Suijie
Wang, *One-element Extensions of Hyperplane Arrangements* (`arXiv:2308.09885`), under standard
Lean axioms:

- **Affine subset rank monotonicity**: `lemma_4_2` and
  `affSubsetRank_extendArr_le`.
- **Flat transfer & Whitney numbers of the second kind**:
  `chosenAffineBasisOf`, `transferFlat`, `affineFlatDim_transferFlat`, `lemma_4_3_part1`,
  `lemma_4_3_part2`, and `whitneySecond_extendArr_le`.
- **Restriction subset rank**: `restrictSubset` and `lemma_4_4`.

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`, Section 4.1
`\label{NBC-lemma1}`).

## Formalization Notes

None in these sections.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### 1. Affine subset rank, bases, and Lemma 4.2 -/

section AffineRankMonotonicity

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

lemma affSubsetRank_le_card (A : ι → (V →ₗ[F] F) × F) (J : Finset ι) :
    affSubsetRank A J ≤ J.card := by
  classical
  rw [affSubsetRank_def]
  refine Finset.sup_le fun I hI ↦ ?_
  exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)

lemma le_affSubsetRank_of_subset {A : ι → (V →ₗ[F] F) × F} {I J : Finset ι}
    (hIJ : I ⊆ J) (hI : IsAffinelyIndep A I) : I.card ≤ affSubsetRank A J := by
  classical
  rw [affSubsetRank_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIJ, hI⟩)

lemma isAffinelyIndep_empty' (A : ι → (V →ₗ[F] F) × F) : IsAffinelyIndep A ∅ := by
  rw [isAffinelyIndep_def]
  refine ⟨⟨0, by simp⟩, ?_⟩
  have htop : vectorSpan F (⋂ i ∈ (∅ : Finset ι), affineHyperplaneSet (A i)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hmem : ∀ x : V, x ∈ ⋂ i ∈ (∅ : Finset ι), affineHyperplaneSet (A i) := fun _ ↦ by simp
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan F (hmem v) (hmem 0)
  rw [htop, finrank_top, Finset.card_empty, Nat.sub_self]

lemma isAffinelyIndep_subset' [Module.Finite F V] {A : ι → (V →ₗ[F] F) × F}
    {S T : Finset ι} (hS : IsAffinelyIndep A S) (hTS : T ⊆ S) :
    IsAffinelyIndep A T := by
  rw [isAffinelyIndep_iff_linearIndependent] at hS ⊢
  refine ⟨hS.1.mono (Set.biInter_subset_biInter_left hTS), ?_⟩
  exact hS.2.comp (fun i : T ↦ ⟨i.1, hTS i.2⟩) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

lemma isAffinelyIndep_of_affSubsetRank_eq {A : ι → (V →ₗ[F] F) × F} {J : Finset ι}
    (h : affSubsetRank A J = J.card) : IsAffinelyIndep A J := by
  classical
  by_cases hJ : J = ∅
  · subst hJ; exact isAffinelyIndep_empty' A
  · let S := J.powerset.filter fun I ↦ IsAffinelyIndep A I
    have hSne : S.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset J, isAffinelyIndep_empty' A⟩⟩
    obtain ⟨I, hIS, hmax⟩ := Finset.exists_max_image S Finset.card hSne
    obtain ⟨hIJ, hIind⟩ := Finset.mem_filter.mp hIS
    rw [Finset.mem_powerset] at hIJ
    have hsup : affSubsetRank A J ≤ I.card := by
      rw [affSubsetRank_def]
      exact Finset.sup_le fun I' hI' ↦ hmax I' hI'
    have hEq : I = J := Finset.eq_of_subset_of_card_le hIJ (by omega)
    rwa [← hEq]

private lemma exists_isAffineBasisOf (A : ι → (V →ₗ[F] F) × F) (J : Finset ι) :
    ∃ I, IsAffineBasisOf A I J := by
  classical
  let S := J.powerset.filter fun I ↦ IsAffinelyIndep A I
  have hSne : S.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset J, isAffinelyIndep_empty' A⟩⟩
  obtain ⟨I, hIS, hmax⟩ := Finset.exists_max_image S Finset.card hSne
  obtain ⟨hIJ, hIind⟩ := Finset.mem_filter.mp hIS
  rw [Finset.mem_powerset] at hIJ
  have hle1 : affSubsetRank A J ≤ I.card := by
    rw [affSubsetRank_def]
    exact Finset.sup_le fun I' hI' ↦ hmax I' hI'
  have hle2 : I.card ≤ affSubsetRank A J := le_affSubsetRank_of_subset hIJ hIind
  exact ⟨I, (isAffineBasisOf_def _ _ _).mpr ⟨hIJ, hIind, le_antisymm hle2 hle1⟩⟩

lemma finrank_ker_inf_pred [Module.Finite F V]
    (h : V →ₗ[F] F) (K : Submodule F V) (hnot : ¬ K ≤ LinearMap.ker h) :
    finrank F ↥(LinearMap.ker h ⊓ K) + 1 = finrank F K := by
  obtain ⟨v, hvK, hhv⟩ : ∃ v ∈ K, h v ≠ 0 := by
    by_contra h0; push Not at h0; exact hnot fun x hx ↦ LinearMap.mem_ker.mpr (h0 x hx)
  let g : K →ₗ[F] F := h.comp K.subtype
  have htop : LinearMap.range g = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / h v) • ⟨v, hvK⟩, by
      simp only [g, LinearMap.comp_apply, map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ hhv⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [htop, finrank_top, Module.finrank_self] at hrn
  have hmap : (LinearMap.ker g).map K.subtype = LinearMap.ker h ⊓ K := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf, g, LinearMap.comp_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨hy, y.2⟩, fun ⟨hfx, hxK⟩ ↦ ⟨⟨x, hxK⟩, hfx, rfl⟩⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective K.subtype (Submodule.injective_subtype K) (LinearMap.ker g)).symm
  rw [hmap] at hfin; omega

lemma iInter_eq_of_isAffineBasisOf [Module.Finite F V]
    {A : ι → (V →ₗ[F] F) × F} {I J : Finset ι}
    (hIJ : IsAffineBasisOf A I J) (hne : (⋂ j ∈ J, affineHyperplaneSet (A j)).Nonempty) :
    (⋂ i ∈ I, affineHyperplaneSet (A i)) = ⋂ j ∈ J, affineHyperplaneSet (A j) := by
  classical
  have hIJ' := (isAffineBasisOf_def _ _ _).mp hIJ
  let SI := ⋂ i ∈ I, affineHyperplaneSet (A i)
  let SJ := ⋂ j ∈ J, affineHyperplaneSet (A j)
  have hsub : SJ ⊆ SI := Set.biInter_subset_biInter_left hIJ'.1
  have hIind := (isAffinelyIndep_def A I).mp hIJ'.2.1
  have hkerI : vectorSpan F SI = ⨅ i ∈ I, LinearMap.ker (A i).1 :=
    vectorSpan_affineFlat_eq_iInf_ker hIind.1 rfl
  have hkerJ : vectorSpan F SJ = ⨅ j ∈ J, LinearMap.ker (A j).1 :=
    vectorSpan_affineFlat_eq_iInf_ker hne rfl
  have hker_le : vectorSpan F SJ ≤ vectorSpan F SI := vectorSpan_mono F hsub
  have hker_eq : vectorSpan F SJ = vectorSpan F SI := by
    refine Submodule.eq_of_le_of_finrank_eq hker_le ?_
    by_contra hlt
    have hlt' : finrank F (vectorSpan F SJ) < finrank F (vectorSpan F SI) :=
      lt_of_le_of_ne (Submodule.finrank_mono hker_le) hlt
    have hex : ∃ j₀ ∈ J, ¬ (vectorSpan F SI ≤ LinearMap.ker (A j₀).1) := by
      by_contra hall; push Not at hall
      have hle' : vectorSpan F SI ≤ vectorSpan F SJ := by
        rw [hkerJ]; exact le_iInf fun j ↦ le_iInf fun hj ↦ hall j hj
      exact not_lt_of_ge (Submodule.finrank_mono hle') hlt'
    obtain ⟨j₀, hj₀J, hj₀_not⟩ := hex
    have hj₀I : j₀ ∉ I := fun hj₀I ↦ hj₀_not fun v hv ↦ by
      rw [hkerI, Submodule.mem_iInf] at hv
      exact (Submodule.mem_iInf _).mp (hv j₀) hj₀I
    have hne_ins : (⋂ i ∈ insert j₀ I, affineHyperplaneSet (A i)).Nonempty :=
      hne.mono (Set.biInter_subset_biInter_left (Finset.insert_subset_iff.mpr ⟨hj₀J, hIJ'.1⟩))
    have hker_ins : vectorSpan F (⋂ i ∈ insert j₀ I, affineHyperplaneSet (A i)) =
        LinearMap.ker (A j₀).1 ⊓ vectorSpan F SI := by
      rw [vectorSpan_affineFlat_eq_iInf_ker hne_ins rfl, hkerI]
      ext v; simp
    have hpred := finrank_ker_inf_pred (A j₀).1 (vectorSpan F SI) hj₀_not
    have hleV : finrank F (vectorSpan F SI) ≤ finrank F V := Submodule.finrank_le _
    have hleSJ : finrank F (vectorSpan F SJ) ≤ finrank F V := Submodule.finrank_le _
    have hind_ins : IsAffinelyIndep A (insert j₀ I) := by
      rw [isAffinelyIndep_def]
      refine ⟨hne_ins, ?_⟩
      have hdimI := hIind.2
      change finrank F V - finrank F (vectorSpan F SI) = I.card at hdimI
      rw [hker_ins, Finset.card_insert_of_notMem hj₀I]; omega
    have hcard_le := le_affSubsetRank_of_subset
      (Finset.insert_subset_iff.mpr ⟨hj₀J, hIJ'.1⟩) hind_ins
    rw [Finset.card_insert_of_notMem hj₀I, ← hIJ'.2.2] at hcard_le
    omega
  refine Set.Subset.antisymm (fun x hx ↦ ?_) hsub
  obtain ⟨x₀, hx₀⟩ := hne
  have hx_ker : x - x₀ ∈ ⨅ j ∈ J, LinearMap.ker (A j).1 := by
    rw [← hkerJ, hker_eq, hkerI, Submodule.mem_iInf]
    intro i; rw [Submodule.mem_iInf]; intro hi
    rw [LinearMap.mem_ker, map_sub,
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx i hi),
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp (hsub hx₀) i hi), sub_self]
  refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
  rw [Submodule.mem_iInf] at hx_ker
  have hj_ker : (A j).1 (x - x₀) = 0 := LinearMap.mem_ker.mp
    ((Submodule.mem_iInf (fun _ : j ∈ J ↦ LinearMap.ker (A j).1)).mp (hx_ker j) hj)
  rw [map_sub, sub_eq_zero] at hj_ker
  rw [mem_affineHyperplaneSet_iff, hj_ker]
  exact mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ j hj)

lemma mem_affineFlatFinset_of_isAffinelyIndep [Fintype ι] [Module.Finite F V]
    {A : ι → (V →ₗ[F] F) × F} {I : Finset ι} (hI : IsAffinelyIndep A I) :
    (⋂ i ∈ I, affineHyperplaneSet (A i)) ∈ affineFlatFinset A := by
  classical
  have hI' := (isAffinelyIndep_def A I).mp hI
  refine mem_affineFlatFinset_iff.mpr ⟨hI'.1, I, fun i hi h0 ↦ ?_, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hI'.1
  have hc0 : (A i).2 = 0 := by
    have hm := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ i hi)
    rw [h0, LinearMap.zero_apply] at hm; exact hm.symm
  have hinter : (⋂ j ∈ I, affineHyperplaneSet (A j)) =
      ⋂ j ∈ I.erase i, affineHyperplaneSet (A j) := by
    ext x; simp only [Set.mem_iInter, Finset.mem_erase]
    refine ⟨fun h j hj ↦ h j hj.2, fun h j hj ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply, hc0]
    · exact h j ⟨hji, hj⟩
  have hsub := (isAffinelyIndep_def A (I.erase i)).mp
    (isAffinelyIndep_subset' hI (Finset.erase_subset i I))
  have h1 := hI'.2
  have h2 := hsub.2
  rw [hinter] at h1
  have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
  rw [Finset.card_erase_of_mem hi] at h2
  omega

private lemma flatRank_eq_of_isAffineBasisOf [Fintype ι] [Module.Finite F V]
    {A : ι → (V →ₗ[F] F) × F} {I : Finset ι} {Y : AffineFlat A}
    (hIY : IsAffineBasisOf A I (arrLocalize A Y)) :
    I.card = finrank F V - affineFlatDim Y := by
  have hinter : (⋂ i ∈ I, affineHyperplaneSet (A i)) = Y.set :=
    (iInter_eq_of_isAffineBasisOf hIY
      (by rw [iInter_arrLocalize_eq]; exact Y.set_nonempty)).trans (iInter_arrLocalize_eq Y)
  have h1 := ((isAffinelyIndep_def A I).mp ((isAffineBasisOf_def _ _ _).mp hIY).2.1).2
  rw [hinter, ← affineFlatDim_def] at h1
  exact h1.symm

private lemma isAffinelyIndep_extendArr_castSucc_iff {d m : ℕ}
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) (I : Finset (Fin m)) :
    IsAffinelyIndep (extendArr A α a) (I.map Fin.castSuccEmb) ↔ IsAffinelyIndep A I := by
  have hinter : (⋂ k ∈ I.map Fin.castSuccEmb, affineHyperplaneSet (extendArr A α a k)) =
      ⋂ i ∈ I, affineHyperplaneSet (A i) := by
    ext x; simp only [Set.mem_iInter, Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun h i hi ↦ by simpa using h i.castSucc ⟨i, ⟨hi, rfl⟩⟩,
      by rintro h _ ⟨i, hi, rfl⟩; simpa using h i hi⟩
  rw [isAffinelyIndep_def, isAffinelyIndep_def, hinter, Finset.card_map]

private lemma map_castSucc_preimage_eq {m : ℕ} {S : Finset (Fin (m + 1))} (h : Fin.last m ∉ S) :
    (S.preimage Fin.castSucc Fin.castSuccEmb.injective.injOn).map Fin.castSuccEmb = S := by
  ext k; cases k using Fin.lastCases with
  | last => simp [h]
  | cast i =>
    simp only [Finset.mem_map, _root_.Fin.castSuccEmb_apply, _root_.Fin.castSucc_inj,
      exists_eq_right]
    exact ⟨fun hi ↦ Finset.mem_preimage.mp hi, fun hi ↦ Finset.mem_preimage.mpr hi⟩

/-- **Lemma 4.2**: if `A` is essential and `X_{(α, a)} ⊆ X_{(α', a')}` in
`L(Ã)`, then `rank_{A + H_{α, a}}(J ⊔ {m + 1}) ≤ rank_{A + H_{α', a'}}(J ⊔ {m + 1})` for every
`J : Finset (Fin m)`. -/
theorem lemma_4_2 {d m : ℕ} {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) (J : Finset (Fin m)) :
    affSubsetRank (extendArr A α a) (insert (Fin.last m) (J.map Fin.castSuccEmb)) ≤
      affSubsetRank (extendArr A α' a') (insert (Fin.last m) (J.map Fin.castSuccEmb)) := by
  classical
  let A₁ := extendArr A α a
  let A₂ := extendArr A α' a'
  let K := insert (Fin.last m) (J.map Fin.castSuccEmb)
  rw [affSubsetRank_def]
  refine Finset.sup_le fun I hI ↦ ?_
  obtain ⟨hIK, hIind⟩ := Finset.mem_filter.mp hI
  rw [Finset.mem_powerset] at hIK
  by_cases hlast : Fin.last m ∈ I
  · let I₀ : Finset (Fin m) :=
      (I.erase (Fin.last m)).preimage Fin.castSucc Fin.castSuccEmb.injective.injOn
    have hIeq : insert (Fin.last m) (I₀.map Fin.castSuccEmb) = I := by
      have hm : I₀.map Fin.castSuccEmb = I.erase (Fin.last m) :=
        map_castSucc_preimage_eq (Finset.notMem_erase _ _)
      rw [hm, Finset.insert_erase hlast]
    have hIcard : I.card = I₀.card + 1 := by
      rw [← hIeq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
    have hI₀J : I₀ ⊆ J := fun i hi ↦ by
      have hm : i.castSucc ∈ K := hIK (hIeq ▸ Finset.mem_insert_of_mem
        (Finset.mem_map_of_mem _ hi))
      rcases Finset.mem_insert.mp hm with h0 | hm'
      · exact absurd h0 (Fin.castSucc_ne_last i)
      · obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hm'
        exact Fin.castSucc_inj.mp hji ▸ hj
    have hI₀ind : IsAffinelyIndep A I₀ := by
      rw [← isAffinelyIndep_extendArr_castSucc_iff A α a]
      exact isAffinelyIndep_subset' hIind (hIeq ▸ Finset.subset_insert _ _)
    let Y : AffineFlat A := ⟨OrderDual.toDual (⋂ i ∈ I₀, affineHyperplaneSet (A i)),
      mem_affineFlatFinset_of_isAffinelyIndep hI₀ind⟩
    have hYset : Y.set = ⋂ i ∈ I₀, affineHyperplaneSet (A i) := rfl
    have hYdim : finrank F (Fin d → F) - affineFlatDim Y = I₀.card := by
      rw [affineFlatDim_def, hYset]; exact ((isAffinelyIndep_def A I₀).mp hI₀ind).2
    have hYloc : subsetRank A (arrLocalize A Y) = I₀.card := by
      rw [← flatRank_eq_subsetRank_arrLocalize, flatRank_def, hYdim]
    have hI₁_eq : (⋂ k ∈ insert (Fin.last m) ((arrLocalize A Y).map Fin.castSuccEmb),
        affineHyperplaneSet (A₁ k)) = ⋂ k ∈ I, affineHyperplaneSet (A₁ k) := by
      rw [← hIeq]
      ext x; simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
      · rcases hk with rfl | ⟨i, hi, rfl⟩
        · exact h (Fin.last m) (Or.inl rfl)
        · have hi_loc : i ∈ arrLocalize A Y := mem_arrLocalize_iff.mpr fun y hy ↦ by
            rw [hYset] at hy; exact Set.mem_iInter₂.mp hy i hi
          exact h i.castSucc (Or.inr ⟨i, hi_loc, rfl⟩)
      · rcases hk with rfl | ⟨i, hi, rfl⟩
        · exact h (Fin.last m) (Or.inl rfl)
        · have hxY : x ∈ Y.set := by
            rw [hYset]; exact Set.mem_iInter₂.mpr fun j hj ↦ by
              simpa [A₁] using h j.castSucc (Or.inr ⟨j, hj, rfl⟩)
          simpa [A₁] using mem_arrLocalize_iff.mp hi hxY
    have hI₁_flat : (⋂ k ∈ insert (Fin.last m) ((arrLocalize A Y).map Fin.castSuccEmb),
        affineHyperplaneSet (A₁ k)) ∈ affineFlatFinset A₁ := by
      rw [hI₁_eq]; exact mem_affineFlatFinset_of_isAffinelyIndep hIind
    let Z₁ : AffineFlat A₁ :=
      ⟨OrderDual.toDual (⋂ k ∈ insert (Fin.last m) ((arrLocalize A Y).map Fin.castSuccEmb),
        affineHyperplaneSet (A₁ k)), hI₁_flat⟩
    have hZ₁_rank : subsetRank A₁ (insert (Fin.last m) ((arrLocalize A Y).map Fin.castSuccEmb)) =
        I.card := by
      rw [subsetRank_eq_flatRank_of_iInter_eq (X := Z₁) rfl, flatRank_def, affineFlatDim_def]
      change finrank F (Fin d → F) -
        finrank F (vectorSpan F (⋂ k ∈ insert (Fin.last m) ((arrLocalize A Y).map Fin.castSuccEmb),
          affineHyperplaneSet (A₁ k))) = I.card
      rw [hI₁_eq]; exact ((isAffinelyIndep_def A₁ I).mp hIind).2
    have hrank_le := subsetRank_extendArr_localize_le hA hle Y
    change subsetRank A₁ _ ≤ subsetRank A₂ _ at hrank_le
    rw [hZ₁_rank, hIcard] at hrank_le
    have hnot_dir' : ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α') := by
      intro hdir'
      have hdir_eq : dirSubspace Y = ⨅ i ∈ arrLocalize A Y, LinearMap.ker (A i).1 :=
        (vectorSpan_eq_dirSubspace Y).symm.trans
          (vectorSpan_affineFlat_eq_iInf_ker Y.set_nonempty (iInter_arrLocalize_eq Y))
      have hα'_span : α' ∈ Submodule.span F (normalVec A '' (arrLocalize A Y : Set (Fin m))) := by
        rw [mem_span_normalVec_iff_iInf_ker_le]
        change (⨅ i ∈ arrLocalize A Y, LinearMap.ker (A i).1) ≤ LinearMap.ker (dotForm α')
        exact hdir_eq ▸ hdir'
      have hlast_vec : normalVec A₂ (Fin.last m) = α' := funext fun c ↦ by
        have hd := LinearMap.congr_fun (dotForm_normalVec A₂ (Fin.last m)) (Pi.single c 1)
        simp only [A₂, extendArr_last, hypPair_def, dotForm_apply] at hd
        simpa [Pi.single_apply] using hd
      have hcast_vec : ∀ i : Fin m, normalVec A₂ i.castSucc = normalVec A i := fun i ↦
        funext fun c ↦ by
          have hd1 := LinearMap.congr_fun (dotForm_normalVec A₂ i.castSucc) (Pi.single c 1)
          have hd2 := LinearMap.congr_fun (dotForm_normalVec A i) (Pi.single c 1)
          simp only [A₂, extendArr_castSucc] at hd1
          have hd := hd1.trans hd2.symm
          rw [dotForm_apply, dotForm_apply] at hd
          simpa [Pi.single_apply] using hd
      have himg : normalVec A₂ ''
          ((insert (Fin.last m) ((arrLocalize A Y).map Fin.castSuccEmb) : Finset (Fin (m + 1))) :
            Set (Fin (m + 1))) =
          (normalVec A '' (arrLocalize A Y : Set (Fin m))) ∪ {α'} := by
        ext x; simp only [Finset.coe_insert, Finset.coe_map, Fin.castSuccEmb_apply, Set.mem_image,
          Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨k, rfl | ⟨i, hi, rfl⟩, rfl⟩
                  · exact Or.inr hlast_vec
                  · exact Or.inl ⟨i, hi, (hcast_vec i).symm⟩,
          by rintro (⟨i, hi, rfl⟩ | rfl)
             · exact ⟨i.castSucc, Or.inr ⟨i, hi, rfl⟩, hcast_vec i⟩
             · exact ⟨Fin.last m, Or.inl rfl, hlast_vec⟩⟩
      have hspan_eq : Submodule.span F (normalVec A₂ ''
          ((insert (Fin.last m) ((arrLocalize A Y).map Fin.castSuccEmb) : Finset (Fin (m + 1))) :
            Set (Fin (m + 1)))) =
          Submodule.span F (normalVec A '' (arrLocalize A Y : Set (Fin m))) := by
        rw [himg, Submodule.span_union, sup_eq_left, Submodule.span_singleton_le_iff_mem]
        exact hα'_span
      have hsub_rk : subsetRank A₂
          (insert (Fin.last m) ((arrLocalize A Y).map Fin.castSuccEmb)) = I₀.card := by
        rw [subsetRank_def, hspan_eq, ← subsetRank_def, hYloc]
      omega
    obtain ⟨hne', _, hdim'⟩ := inter_hypPair_mem_affineFlatFinset hnot_dir' a'
    have hinter_eq' : (⋂ k ∈ insert (Fin.last m) (I₀.map Fin.castSuccEmb),
        affineHyperplaneSet (A₂ k)) = Y.set ∩ affineHyperplaneSet (hypPair α' a') := by
      ext x; simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨?_, by simpa [A₂] using h (Fin.last m) (Or.inl rfl)⟩,
        fun ⟨hxY, hxH⟩ k hk ↦ ?_⟩
      · rw [hYset]; exact Set.mem_iInter₂.mpr fun i hi ↦ by
          simpa [A₂] using h i.castSucc (Or.inr ⟨i, hi, rfl⟩)
      · rcases hk with rfl | ⟨i, hi, rfl⟩
        · simpa [A₂] using hxH
        · rw [hYset] at hxY; simpa [A₂] using Set.mem_iInter₂.mp hxY i hi
    have hind₂ : IsAffinelyIndep A₂ (insert (Fin.last m) (I₀.map Fin.castSuccEmb)) := by
      rw [isAffinelyIndep_def]
      refine ⟨hinter_eq'.symm ▸ hne', ?_⟩
      rw [hinter_eq', Finset.card_insert_of_notMem (by simp), Finset.card_map]
      have hY_le : affineFlatDim Y ≤ finrank F (Fin d → F) := by
        rw [affineFlatDim_def]; exact Submodule.finrank_le _
      omega
    have hsubK : insert (Fin.last m) (I₀.map Fin.castSuccEmb) ⊆ K :=
      Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hI₀J)
    have hle_sup := le_affSubsetRank_of_subset hsubK hind₂
    rw [hIeq] at hle_sup
    exact hle_sup
  · exact le_affSubsetRank_of_subset hIK (by
      rw [← map_castSucc_preimage_eq hlast, isAffinelyIndep_extendArr_castSucc_iff] at hIind ⊢
      exact hIind)

/-- Generalization of Lemma 4.2 to arbitrary index subsets
`J : Finset (Fin (m + 1))`. -/
theorem affSubsetRank_extendArr_le {d m : ℕ} {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) (J : Finset (Fin (m + 1))) :
    affSubsetRank (extendArr A α a) J ≤ affSubsetRank (extendArr A α' a') J := by
  classical
  by_cases hlast : Fin.last m ∈ J
  · let J₀ : Finset (Fin m) :=
      (J.erase (Fin.last m)).preimage Fin.castSucc Fin.castSuccEmb.injective.injOn
    have hJeq : insert (Fin.last m) (J₀.map Fin.castSuccEmb) = J := by
      rw [map_castSucc_preimage_eq (Finset.notMem_erase _ _), Finset.insert_erase hlast]
    rw [← hJeq]
    exact lemma_4_2 hA hle J₀
  · rw [affSubsetRank_def]
    refine Finset.sup_le fun I hI ↦ ?_
    obtain ⟨hIJ, hIind⟩ := Finset.mem_filter.mp hI
    rw [Finset.mem_powerset] at hIJ
    have hIlast : Fin.last m ∉ I := fun hm ↦ hlast (hIJ hm)
    have hIind₂ : IsAffinelyIndep (extendArr A α' a') I := by
      rw [← map_castSucc_preimage_eq hIlast, isAffinelyIndep_extendArr_castSucc_iff] at hIind ⊢
      exact hIind
    exact le_affSubsetRank_of_subset hIJ hIind₂

end AffineRankMonotonicity

/-! ### 2. Flat transfer construction and Lemma 4.3 -/

section FlatTransfer

variable {F : Type*} [Field F] {d m : ℕ}

/-- Chosen affine basis `I_Y` of `arrLocalize (extendArr A α a) Y` in `extendArr A α a`
(Section 4.1, line 613). -/
noncomputable def chosenAffineBasisOf {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} {a : F} (Y : AffineFlat (extendArr A α a)) : Finset (Fin (m + 1)) :=
  (exists_isAffineBasisOf (extendArr A α a) (arrLocalize (extendArr A α a) Y)).choose

theorem isAffineBasisOf_chosenAffineBasisOf {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} {a : F} (Y : AffineFlat (extendArr A α a)) :
    IsAffineBasisOf (extendArr A α a) (chosenAffineBasisOf Y)
      (arrLocalize (extendArr A α a) Y) :=
  (exists_isAffineBasisOf (extendArr A α a) (arrLocalize (extendArr A α a) Y)).choose_spec

theorem isAffinelyIndep_transfer_chosenAffineBasisOf
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) :
    IsAffinelyIndep (extendArr A α' a') (chosenAffineBasisOf Y) := by
  have hB := (isAffineBasisOf_def _ _ _).mp (isAffineBasisOf_chosenAffineBasisOf Y)
  have hle1 : (chosenAffineBasisOf Y).card ≤
      affSubsetRank (extendArr A α a) (chosenAffineBasisOf Y) :=
    le_affSubsetRank_of_subset (Finset.Subset.refl _) hB.2.1
  have hle2 := affSubsetRank_extendArr_le hA hle (chosenAffineBasisOf Y)
  have hle3 := affSubsetRank_le_card (extendArr A α' a') (chosenAffineBasisOf Y)
  exact isAffinelyIndep_of_affSubsetRank_eq (by omega)

/-- The transferred flat `Y' = ⋂_{i ∈ I_Y} H_{α'_i, a'_i} ∈ L(A + H_{α', a'})` associated with a
chosen basis `I_Y` of `J_Y` (Section 4.1, line 613). -/
noncomputable def transferFlat {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) : AffineFlat (extendArr A α' a') :=
  ⟨OrderDual.toDual (⋂ i ∈ chosenAffineBasisOf Y,
      affineHyperplaneSet (extendArr A α' a' i)),
    mem_affineFlatFinset_of_isAffinelyIndep
      (isAffinelyIndep_transfer_chosenAffineBasisOf hA hle Y)⟩

theorem set_transferFlat {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) :
    (transferFlat hA hle Y).set =
      ⋂ i ∈ chosenAffineBasisOf Y, affineHyperplaneSet (extendArr A α' a' i) := by
  unfold transferFlat; rfl

theorem isAffineBasisOf_transferFlat {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) :
    IsAffineBasisOf (extendArr A α' a') (chosenAffineBasisOf Y)
      (arrLocalize (extendArr A α' a') (transferFlat hA hle Y)) := by
  have hind := isAffinelyIndep_transfer_chosenAffineBasisOf hA hle Y
  have hsub : chosenAffineBasisOf Y ⊆
      arrLocalize (extendArr A α' a') (transferFlat hA hle Y) := fun i hi ↦
    mem_arrLocalize_iff.mpr fun x hx ↦ Set.mem_iInter₂.mp hx i hi
  refine (isAffineBasisOf_def _ _ _).mpr
    ⟨hsub, hind, le_antisymm (le_affSubsetRank_of_subset hsub hind) ?_⟩
  classical
  rw [affSubsetRank_def]
  refine Finset.sup_le fun I hI ↦ ?_
  obtain ⟨hIloc, hIind⟩ := Finset.mem_filter.mp hI
  rw [Finset.mem_powerset] at hIloc
  have hsub_set : (transferFlat hA hle Y).set ⊆
      ⋂ i ∈ I, affineHyperplaneSet (extendArr A α' a' i) := fun x hx ↦
    Set.mem_iInter₂.mpr fun i hi ↦ mem_arrLocalize_iff.mp (hIloc hi) hx
  have hfin_mono : finrank F (vectorSpan F (transferFlat hA hle Y).set) ≤
      finrank F (vectorSpan F (⋂ i ∈ I, affineHyperplaneSet (extendArr A α' a' i))) :=
    Submodule.finrank_mono (vectorSpan_mono F hsub_set)
  have h1 := ((isAffinelyIndep_def _ _).mp hind).2
  have h2 := ((isAffinelyIndep_def _ _).mp hIind).2
  rw [← set_transferFlat hA hle Y] at h1
  omega

private lemma affineFlatDim_le {V ι : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [Fintype ι] {A : ι → (V →ₗ[F] F) × F} (Y : AffineFlat A) : affineFlatDim Y ≤ finrank F V := by
  rw [affineFlatDim_def]; exact Submodule.finrank_le _

/-- `transferFlat` preserves affine dimension (`dim Y' = dim Y`). -/
theorem affineFlatDim_transferFlat {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) :
    affineFlatDim (transferFlat hA hle Y) = affineFlatDim Y := by
  have h1 := flatRank_eq_of_isAffineBasisOf (isAffineBasisOf_chosenAffineBasisOf Y)
  have h2 := flatRank_eq_of_isAffineBasisOf (isAffineBasisOf_transferFlat hA hle Y)
  have hle1 := affineFlatDim_le Y; have hle2 := affineFlatDim_le (transferFlat hA hle Y)
  omega

lemma mem_affineFlatFinset_of_not_mem_last {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} {a : F} {S : Finset (Fin (m + 1))} (hlast : Fin.last m ∉ S)
    (hne : (⋂ i ∈ S, affineHyperplaneSet (extendArr A α a i)).Nonempty)
    (hlin : ∀ i ∈ S, (extendArr A α a i).1 ≠ 0) :
    (⋂ i ∈ S, affineHyperplaneSet (extendArr A α a i)) ∈ affineFlatFinset A := by
  let S₀ : Finset (Fin m) :=
    S.preimage Fin.castSucc Fin.castSuccEmb.injective.injOn
  refine mem_affineFlatFinset_iff.mpr ⟨hne, S₀, fun i hi ↦ ?_, ?_⟩
  · simpa using hlin i.castSucc (Finset.mem_preimage.mp hi)
  · ext x; rw [← map_castSucc_preimage_eq hlast]
    simp only [Set.mem_iInter, Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun h _ ⟨i, hi, hk⟩ ↦ hk ▸ by simpa using h i hi,
      fun h i hi ↦ by simpa using h i.castSucc ⟨i, hi, rfl⟩⟩

lemma finrank_sub_dim_inter_hyp_eq_succ {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {Y : AffineFlat A} {α : Fin d → F} {a : F}
    (hne : (Y.set ∩ affineHyperplaneSet (hypPair α a)).Nonempty)
    (hnot : ¬ Y.set ⊆ affineHyperplaneSet (hypPair α a)) :
    finrank F (vectorSpan F (Y.set ∩ affineHyperplaneSet (hypPair α a))) + 1 =
      affineFlatDim Y := by
  have hnot_dir : ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α) := by
    intro hle; apply hnot; intro y hy
    obtain ⟨z₀, hz₀Y, hz₀H⟩ := hne
    obtain ⟨⟨v, hv⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hy
    obtain ⟨⟨v₀, hv₀⟩, hzv₀⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hz₀Y
    rw [← hzv₀, hypPair_def, mem_affineHyperplaneSet_iff, map_add,
      LinearMap.mem_ker.mp (hle hv₀), add_zero] at hz₀H
    rw [hypPair_def, mem_affineHyperplaneSet_iff, map_add,
      LinearMap.mem_ker.mp (hle hv), add_zero, hz₀H]
  exact (inter_hypPair_mem_affineFlatFinset hnot_dir a).2.2

/-- **Lemma 4.3 (i)**: `J_{Y'} ⊆ J_Y`, i.e.,
`arrLocalize (extendArr A α' a') (transferFlat hA hle Y) ⊆ arrLocalize (extendArr A α a) Y`. -/
theorem lemma_4_3_part1 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) :
    arrLocalize (extendArr A α' a') (transferFlat hA hle Y) ⊆
      arrLocalize (extendArr A α a) Y := by
  classical
  let A₁ := extendArr A α a
  let A₂ := extendArr A α' a'
  let IY := chosenAffineBasisOf Y
  let Y' := transferFlat hA hle Y
  have hIY := (isAffineBasisOf_def _ _ _).mp (isAffineBasisOf_chosenAffineBasisOf Y)
  have hIY' := (isAffineBasisOf_def _ _ _).mp (isAffineBasisOf_transferFlat hA hle Y)
  have hIY_ind := (isAffinelyIndep_def A₁ IY).mp hIY.2.1
  have hIY'_ind := (isAffinelyIndep_def A₂ IY).mp hIY'.2.1
  have hYset : (⋂ i ∈ IY, affineHyperplaneSet (A₁ i)) = Y.set :=
    (iInter_eq_of_isAffineBasisOf (isAffineBasisOf_chosenAffineBasisOf Y)
      (by rw [iInter_arrLocalize_eq]; exact Y.set_nonempty)).trans (iInter_arrLocalize_eq Y)
  intro k hk'
  by_contra hk
  have hkIY : k ∉ IY := fun hm ↦ hk (hIY.1 hm)
  have hY'k : Y'.set ⊆ affineHyperplaneSet (A₂ k) := mem_arrLocalize_iff.mp hk'
  have hYk_not : ¬ Y.set ⊆ affineHyperplaneSet (A₁ k) := fun hs ↦ hk (mem_arrLocalize_iff.mpr hs)
  have hrank₂_le : affSubsetRank A₂ (insert k IY) ≤ IY.card := by
    rw [affSubsetRank_def]
    refine Finset.sup_le fun I hI ↦ ?_
    obtain ⟨hIsub, hIind⟩ := Finset.mem_filter.mp hI
    rw [Finset.mem_powerset] at hIsub
    have hY'_sub_I : Y'.set ⊆ ⋂ i ∈ I, affineHyperplaneSet (A₂ i) := fun x hx ↦
      Set.mem_iInter₂.mpr fun i hi ↦ by
        rcases Finset.mem_insert.mp (hIsub hi) with rfl | hiIY
        · exact hY'k hx
        · exact Set.mem_iInter₂.mp hx i hiIY
    have hfin := Submodule.finrank_mono (vectorSpan_mono F hY'_sub_I)
    have h1 := hIY'_ind.2
    have h2 := ((isAffinelyIndep_def A₂ I).mp hIind).2
    have hle_V : finrank F (vectorSpan F (⋂ i ∈ I, affineHyperplaneSet (A₂ i))) ≤
        finrank F (Fin d → F) := Submodule.finrank_le _
    rw [← set_transferFlat hA hle Y] at h1
    change finrank F (Fin d → F) - finrank F (vectorSpan F Y'.set) = IY.card at h1
    omega
  suffices hind₁ : IsAffinelyIndep A₁ (insert k IY) by
    have h1 := le_affSubsetRank_of_subset (Finset.Subset.refl _) hind₁
    have h2 : affSubsetRank A₁ (insert k IY) ≤ affSubsetRank A₂ (insert k IY) :=
      affSubsetRank_extendArr_le hA hle (insert k IY)
    rw [Finset.card_insert_of_notMem hkIY] at h1
    omega
  by_cases hlast : Fin.last m ∈ IY
  · have hkne : k ≠ Fin.last m := fun h ↦ hkIY (h ▸ hlast)
    cases k using Fin.lastCases with
    | last => exact absurd rfl hkne
    | cast j₀ =>
    let I₀ := IY.erase (Fin.last m)
    have hI₀_not_last : Fin.last m ∉ I₀ := Finset.notMem_erase _ _
    have hI₀_ind : IsAffinelyIndep A₁ I₀ :=
      isAffinelyIndep_subset' hIY.2.1 (Finset.erase_subset _ _)
    have hI₀_ind' := (isAffinelyIndep_def A₁ I₀).mp hI₀_ind
    have hI₀_flat : (⋂ i ∈ I₀, affineHyperplaneSet (A₁ i)) ∈ affineFlatFinset A := by
      refine mem_affineFlatFinset_of_not_mem_last hI₀_not_last hI₀_ind'.1 fun i hi h0 ↦ ?_
      obtain ⟨x₀, hx₀⟩ := hI₀_ind'.1
      have hc0 : (A₁ i).2 = 0 := by
        have hm := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ i hi)
        rw [h0, LinearMap.zero_apply] at hm; exact hm.symm
      have hinter : (⋂ j ∈ I₀, affineHyperplaneSet (A₁ j)) =
          ⋂ j ∈ I₀.erase i, affineHyperplaneSet (A₁ j) := by
        ext x; simp only [Set.mem_iInter, Finset.mem_erase]
        refine ⟨fun h j hj ↦ h j hj.2, fun h j hj ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply, hc0]
        · exact h j ⟨hji, hj⟩
      have hsub := (isAffinelyIndep_def A₁ (I₀.erase i)).mp
        (isAffinelyIndep_subset' hI₀_ind (Finset.erase_subset i I₀))
      have h1 := hI₀_ind'.2
      have h2 := hsub.2
      rw [hinter] at h1
      have hpos : 0 < I₀.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Finset.card_erase_of_mem hi] at h2
      omega
    let Z : AffineFlat A := ⟨OrderDual.toDual (⋂ i ∈ I₀, affineHyperplaneSet (A₁ i)), hI₀_flat⟩
    have hZset : Z.set = ⋂ i ∈ I₀, affineHyperplaneSet (A₁ i) := rfl
    have hZset₂ : Z.set = ⋂ i ∈ I₀, affineHyperplaneSet (A₂ i) := by
      rw [hZset]; refine Set.iInter₂_congr fun i hi ↦ ?_
      cases i using Fin.lastCases with
      | last => exact absurd hi hI₀_not_last
      | cast j => simp [A₁, A₂]
    have hY_eq_Z : Y.set = Z.set ∩ affineHyperplaneSet (hypPair α a) := by
      rw [← hYset, hZset, ← Finset.insert_erase hlast]
      ext x; simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inr hi), by simpa [A₁] using h (Fin.last m) (Or.inl rfl)⟩,
        fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun hm ↦ by subst hm; simpa [A₁] using h2) (h1 i)⟩
    have hY'_eq_Z : Y'.set = Z.set ∩ affineHyperplaneSet (hypPair α' a') := by
      rw [set_transferFlat, hZset₂]
      change (⋂ i ∈ IY, affineHyperplaneSet (A₂ i)) = _
      rw [← Finset.insert_erase hlast]
      ext x; simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inr hi), by simpa [A₂] using h (Fin.last m) (Or.inl rfl)⟩,
        fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun hm ↦ by subst hm; simpa [A₂] using h2) (h1 i)⟩
    have hZ_not_j₀ : ¬ Z.set ⊆ affineHyperplaneSet (A j₀) := fun hs ↦
      hYk_not (fun x hx ↦ by simpa [A₁] using hs (hY_eq_Z ▸ hx).1)
    have hY'_sub_j₀ : Y'.set ⊆ Z.set ∩ affineHyperplaneSet (A j₀) := fun x hx ↦
      ⟨(hY'_eq_Z ▸ hx).1, by simpa [A₂] using hY'k hx⟩
    have hZj₀_flat : Z.set ∩ affineHyperplaneSet (A j₀) ∈ affineFlatFinset A := by
      have hj₀_ne : (A j₀).1 ≠ 0 := fun h0 ↦ by
        obtain ⟨y₀, hy₀⟩ := Y'.set_nonempty
        have hm := mem_affineHyperplaneSet_iff.mp (hY'_sub_j₀ hy₀).2
        rw [h0, LinearMap.zero_apply] at hm
        exact hZ_not_j₀ fun x _ ↦ by simp [mem_affineHyperplaneSet_iff, h0, hm]
      obtain ⟨_, SZ, hSZ_ne, hSZ⟩ := mem_affineFlatFinset_iff.mp Z.2
      refine mem_affineFlatFinset_iff.mpr ⟨Y'.set_nonempty.mono hY'_sub_j₀, insert j₀ SZ,
        fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hj₀_ne) (hSZ_ne j), ?_⟩
      ext x; simp only [Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨?_, h j₀ (Or.inl rfl)⟩, fun ⟨hxZ, hxj⟩ j hj ↦ ?_⟩
      · rw [AffineFlat.set_def, ← hSZ]; exact Set.mem_iInter₂.mpr fun j hjS ↦ h j (Or.inr hjS)
      · rcases hj with rfl | hjS
        · exact hxj
        · rw [AffineFlat.set_def, ← hSZ] at hxZ; exact Set.mem_iInter₂.mp hxZ j hjS
    let W : AffineFlat A := ⟨OrderDual.toDual (Z.set ∩ affineHyperplaneSet (A j₀)), hZj₀_flat⟩
    have hj₀_hypA : affineHyperplaneSet (A j₀) =
        affineHyperplaneSet (hypPair (normalVec A j₀) (A j₀).2) := by
      ext x; simp [hypPair_def, dotForm_normalVec]
    have hdim_drop := finrank_sub_dim_inter_hyp_eq_succ
      (hj₀_hypA ▸ Y'.set_nonempty.mono hY'_sub_j₀) (hj₀_hypA ▸ hZ_not_j₀)
    rw [← hj₀_hypA] at hdim_drop
    have hdimY'_eq : affineFlatDim Y' = affineFlatDim Z - 1 := by
      rw [affineFlatDim_transferFlat hA hle Y, affineFlatDim_def, affineFlatDim_def, hZset]
      have h2 : finrank F (Fin d → F) - finrank F (vectorSpan F Y.set) = IY.card := by
        have := hIY_ind.2; rwa [hYset] at this
      have h3 := hI₀_ind'.2
      rw [Finset.card_erase_of_mem hlast] at h3
      have hpos : 0 < IY.card := Finset.card_pos.mpr ⟨Fin.last m, hlast⟩
      have hY_le : finrank F (vectorSpan F Y.set) ≤ finrank F (Fin d → F) :=
        Submodule.finrank_le _
      have hZ_le : finrank F (vectorSpan F (⋂ i ∈ I₀, affineHyperplaneSet (A₁ i))) ≤
          finrank F (Fin d → F) := Submodule.finrank_le _
      omega
    have hdimW_eq : affineFlatDim W = affineFlatDim Y' := by
      rw [affineFlatDim_def]
      change finrank F (vectorSpan F (Z.set ∩ affineHyperplaneSet (A j₀))) = _
      omega
    have hWY'_eq : W.set = Y'.set := by
      have hdir_eq : vectorSpan F Y'.set = vectorSpan F W.set :=
        Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono F hY'_sub_j₀)
          (by simpa [affineFlatDim_def] using hdimW_eq.symm)
      obtain ⟨y₀, hy₀⟩ := Y'.set_nonempty
      ext x; refine ⟨fun hxW ↦ ?_, fun hxY' ↦ hY'_sub_j₀ hxY'⟩
      have hvw : x - y₀ ∈ dirSubspace Y' := by
        rw [← vectorSpan_eq_dirSubspace Y', hdir_eq]
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hxW (hY'_sub_j₀ hy₀)
      obtain ⟨⟨u, hu⟩, hyu⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y').mp hy₀
      exact (mem_affineFlat_set_iff_add_dirSubspace Y').mpr
        ⟨⟨u + (x - y₀), (dirSubspace Y').add_mem hu hvw⟩, by rw [← add_assoc, hyu, add_sub_cancel]⟩
    obtain ⟨v₀, hv₀_zero, hv₀_W⟩ := exists_zeroFlat_mem_of_isEssentialArr hA W
    have hv₀_Y' : v₀ ∈ Y'.set := hWY'_eq ▸ hv₀_W
    have hv₀_H : v₀ ∈ affineHyperplaneSet (hypPair α a) :=
      (lemma_3_2 hle ⟨(hY'_eq_Z ▸ hv₀_Y').2, hv₀_zero⟩).1
    have hv₀_Yk : v₀ ∈ Y.set ∩ affineHyperplaneSet (A₁ j₀.castSucc) :=
      ⟨hY_eq_Z.symm ▸ ⟨(hY'_eq_Z ▸ hv₀_Y').1, hv₀_H⟩, by simpa [A₁] using hv₀_W.2⟩
    have hinter_eq : (⋂ i ∈ insert j₀.castSucc IY, affineHyperplaneSet (A₁ i)) =
        Y.set ∩ affineHyperplaneSet (A₁ j₀.castSucc) := by
      ext x; simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff, ← hYset]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inr hi), h j₀.castSucc (Or.inl rfl)⟩,
        fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun hm ↦ hm ▸ h2) (h1 i)⟩
    have hj₀_hyp : affineHyperplaneSet (A₁ j₀.castSucc) =
        affineHyperplaneSet (hypPair (normalVec A j₀) (A j₀).2) := by
      ext x; simp [A₁, hypPair_def, dotForm_normalVec]
    have hdim_drop₁ := finrank_sub_dim_inter_hyp_eq_succ
      (hj₀_hyp ▸ ⟨v₀, hv₀_Yk⟩) (hj₀_hyp ▸ hYk_not)
    rw [isAffinelyIndep_def]
    refine ⟨hinter_eq.symm ▸ ⟨v₀, hv₀_Yk⟩, ?_⟩
    rw [hinter_eq, hj₀_hyp, Finset.card_insert_of_notMem hkIY]
    have h1 := hIY_ind.2
    rw [hYset, ← affineFlatDim_def] at h1
    have hY_le := affineFlatDim_le Y
    omega
  · have hYY'_eq : Y'.set = Y.set := by
      rw [set_transferFlat, ← hYset]; refine Set.iInter₂_congr fun i hi ↦ ?_
      cases i using Fin.lastCases with
      | last => exact absurd hi hlast
      | cast j => simp [A₁]
    cases k using Fin.lastCases with
    | cast j =>
      exfalso
      have hsub₁ : Y.set ⊆ affineHyperplaneSet (A₁ j.castSucc) := by
        rw [← hYY'_eq]; simpa [A₁, A₂] using hY'k
      exact hYk_not hsub₁
    | last =>
    have hY_flat : Y.set ∈ affineFlatFinset A := by
      rw [← hYset]
      refine mem_affineFlatFinset_of_not_mem_last hlast hIY_ind.1 fun i hi h0 ↦ ?_
      obtain ⟨x₀, hx₀⟩ := hIY_ind.1
      have hc0 : (A₁ i).2 = 0 := by
        have hm := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ i hi)
        rw [h0, LinearMap.zero_apply] at hm; exact hm.symm
      have hinter : (⋂ j ∈ IY, affineHyperplaneSet (A₁ j)) =
          ⋂ j ∈ IY.erase i, affineHyperplaneSet (A₁ j) := by
        ext x; simp only [Set.mem_iInter, Finset.mem_erase]
        refine ⟨fun h j hj ↦ h j hj.2, fun h j hj ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply, hc0]
        · exact h j ⟨hji, hj⟩
      have hsub := (isAffinelyIndep_def A₁ (IY.erase i)).mp
        (isAffinelyIndep_subset' hIY.2.1 (Finset.erase_subset i IY))
      have h1 := hIY_ind.2
      have h2 := hsub.2
      rw [hinter] at h1
      have hpos : 0 < IY.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Finset.card_erase_of_mem hi] at h2
      omega
    let YA : AffineFlat A := ⟨OrderDual.toDual Y.set, hY_flat⟩
    obtain ⟨v₀, hv₀_zero, hv₀_Y⟩ := exists_zeroFlat_mem_of_isEssentialArr hA YA
    have hv₀_H' : v₀ ∈ affineHyperplaneSet (hypPair α' a') := by
      have hv₀_Y' : v₀ ∈ Y'.set := hYY'_eq.symm ▸ hv₀_Y
      simpa [A₂] using hY'k hv₀_Y'
    have hv₀_H : v₀ ∈ affineHyperplaneSet (hypPair α a) :=
      (lemma_3_2 hle ⟨hv₀_H', hv₀_zero⟩).1
    have hinter_eq : (⋂ i ∈ insert (Fin.last m) IY, affineHyperplaneSet (A₁ i)) =
        YA.set ∩ affineHyperplaneSet (hypPair α a) := by
      ext x; simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
      have hYA : x ∈ YA.set ↔ x ∈ Y.set := Iff.rfl
      rw [hYA, ← hYset, Set.mem_iInter₂]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inr hi), by simpa [A₁] using h (Fin.last m) (Or.inl rfl)⟩,
        fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun hm ↦ by subst hm; simpa [A₁] using h2) (h1 i)⟩
    have hdim_drop₁ := finrank_sub_dim_inter_hyp_eq_succ
      (⟨v₀, hv₀_Y, hv₀_H⟩ : (YA.set ∩ affineHyperplaneSet (hypPair α a)).Nonempty)
      (fun hs ↦ hYk_not fun x hx ↦ by simpa [A₁] using hs hx)
    rw [isAffinelyIndep_def]
    refine ⟨hinter_eq.symm ▸ ⟨v₀, hv₀_Y, hv₀_H⟩, ?_⟩
    rw [hinter_eq, Finset.card_insert_of_notMem hkIY]
    have h1 := hIY_ind.2
    rw [hYset] at h1
    have hYA_dim : affineFlatDim YA = finrank F (vectorSpan F Y.set) := affineFlatDim_def YA
    have hY_le : finrank F (vectorSpan F Y.set) ≤ finrank F (Fin d → F) := Submodule.finrank_le _
    omega

/-- **Lemma 4.3 (ii)**: `transferFlat` is injective on flats of equal
dimension. -/
theorem lemma_4_3_part2 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    {Y₁ Y₂ : AffineFlat (extendArr A α a)} (hdim : affineFlatDim Y₁ = affineFlatDim Y₂)
    (hne : Y₁ ≠ Y₂) :
    transferFlat hA hle Y₁ ≠ transferFlat hA hle Y₂ := by
  intro heq
  apply hne
  have hloc_eq : arrLocalize (extendArr A α' a') (transferFlat hA hle Y₁) =
      arrLocalize (extendArr A α' a') (transferFlat hA hle Y₂) := by rw [heq]
  have hIY₂_sub : chosenAffineBasisOf Y₂ ⊆ arrLocalize (extendArr A α a) Y₁ :=
    (((isAffineBasisOf_def _ _ _).mp (isAffineBasisOf_transferFlat hA hle Y₂)).1.trans
      (hloc_eq.symm.subset)).trans (lemma_4_3_part1 hA hle Y₁)
  have hY₂_set : (⋂ i ∈ chosenAffineBasisOf Y₂, affineHyperplaneSet (extendArr A α a i)) = Y₂.set :=
    (iInter_eq_of_isAffineBasisOf (isAffineBasisOf_chosenAffineBasisOf Y₂)
      (by rw [iInter_arrLocalize_eq]; exact Y₂.set_nonempty)).trans (iInter_arrLocalize_eq Y₂)
  have hY₁_sub_Y₂ : Y₁.set ⊆ Y₂.set := fun x hx ↦ by
    rw [← hY₂_set]; exact Set.mem_iInter₂.mpr fun i hi ↦ mem_arrLocalize_iff.mp (hIY₂_sub hi) hx
  apply AffineFlat.ext
  have hdir_eq : vectorSpan F Y₁.set = vectorSpan F Y₂.set :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono F hY₁_sub_Y₂)
      (by simpa [affineFlatDim_def] using hdim)
  obtain ⟨y₀, hy₀⟩ := Y₁.set_nonempty
  ext x; refine ⟨fun hx ↦ hY₁_sub_Y₂ hx, fun hx ↦ ?_⟩
  have hvw : x - y₀ ∈ dirSubspace Y₁ := by
    rw [← vectorSpan_eq_dirSubspace Y₁, hdir_eq]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx (hY₁_sub_Y₂ hy₀)
  obtain ⟨⟨u, hu⟩, hyu⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y₁).mp hy₀
  exact (mem_affineFlat_set_iff_add_dirSubspace Y₁).mpr
    ⟨⟨u + (x - y₀), (dirSubspace Y₁).add_mem hu hvw⟩, by rw [← add_assoc, hyu, add_sub_cancel]⟩

/-- Monotonicity of the Whitney numbers of the second kind:
`W_i(A + H_{α, a}) ≤ W_i(A + H_{α', a'})` for all `i : ℕ`. -/
theorem whitneySecond_extendArr_le {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) (i : ℕ) :
    whitneySecond (extendArr A α a) i ≤ whitneySecond (extendArr A α' a') i := by
  classical
  rw [whitneySecond_def, whitneySecond_def]
  refine Finset.card_le_card_of_injOn (transferFlat hA hle)
    (fun Y hY ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [affineFlatDim_transferFlat]; exact (Finset.mem_filter.mp hY).2⟩)
    (fun Y₁ hY₁ Y₂ hY₂ heq ↦ ?_)
  by_contra hne
  have hd1 := (Finset.mem_filter.mp hY₁).2
  have hd2 := (Finset.mem_filter.mp hY₂).2
  have hle1 := affineFlatDim_le Y₁
  have hle2 := affineFlatDim_le Y₂
  exact lemma_4_3_part2 hA hle (by omega) hne heq

end FlatTransfer

/-! ### 3. Restriction subset rank (Lemma 4.4) -/

section RestrictRank

variable {F : Type*} [Field F] {d m : ℕ}

/-- Lift a subset `J : Finset (Fin (m + 1))` disjoint from `arrLocalize B Y` to the index type
of `arrRestrict B Y`. -/
def restrictSubset (B : Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F) (Y : AffineFlat B)
    (J : Finset (Fin (m + 1))) (hJ : Disjoint J (arrLocalize B Y)) :
    Finset {i : Fin (m + 1) // ¬ Y.set ⊆ affineHyperplaneSet (B i)} :=
  J.attach.image fun j ↦
    ⟨j.1, fun hsub ↦ Finset.disjoint_left.mp hJ j.2 (mem_arrLocalize_iff.mpr hsub)⟩

@[simp, grind =]
theorem mem_restrictSubset_iff (B : Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F) (Y : AffineFlat B)
    (J : Finset (Fin (m + 1))) (hJ : Disjoint J (arrLocalize B Y))
    (r : {i : Fin (m + 1) // ¬ Y.set ⊆ affineHyperplaneSet (B i)}) :
    r ∈ restrictSubset B Y J hJ ↔ r.1 ∈ J := by
  simp only [restrictSubset, Finset.mem_image, Finset.mem_attach, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ congrArg Subtype.val hx ▸ x.2, fun hrJ ↦ ⟨⟨r.1, hrJ⟩, Subtype.ext rfl⟩⟩

@[simp]
theorem image_val_restrictSubset (B : Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F) (Y : AffineFlat B)
    (J : Finset (Fin (m + 1))) (hJ : Disjoint J (arrLocalize B Y)) :
    (restrictSubset B Y J hJ).image Subtype.val = J := by
  ext j; simp only [restrictSubset, Finset.mem_image, Finset.mem_attach, true_and]
  exact ⟨fun ⟨_, ⟨x, hx⟩, haj⟩ ↦ haj ▸ congrArg Subtype.val hx ▸ x.2,
    fun hj ↦ ⟨⟨j, fun hsub ↦ Finset.disjoint_left.mp hJ hj (mem_arrLocalize_iff.mpr hsub)⟩,
      ⟨⟨j, hj⟩, rfl⟩, rfl⟩⟩

@[simp]
theorem card_restrictSubset (B : Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F) (Y : AffineFlat B)
    (J : Finset (Fin (m + 1))) (hJ : Disjoint J (arrLocalize B Y)) :
    (restrictSubset B Y J hJ).card = J.card :=
  calc (restrictSubset B Y J hJ).card
      = ((restrictSubset B Y J hJ).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ = J.card := congrArg Finset.card (image_val_restrictSubset B Y J hJ)

lemma restrictSubset_image_val {B : Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F}
    {Y : AffineFlat B}
    (S : Finset {i : Fin (m + 1) // ¬ Y.set ⊆ affineHyperplaneSet (B i)})
    (hJ : Disjoint (S.image Subtype.val) (arrLocalize B Y)) :
    restrictSubset B Y (S.image Subtype.val) hJ = S := by
  ext r; simp only [restrictSubset, Finset.mem_image, Finset.mem_attach, true_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hr ↦ ⟨⟨r.1, Finset.mem_image_of_mem _ hr⟩, Subtype.ext rfl⟩⟩
  obtain ⟨s, hsS, hsx⟩ := Finset.mem_image.mp x.2
  exact Subtype.ext ((congrArg Subtype.val hx).symm.trans hsx.symm) ▸ hsS

lemma disjoint_image_val_arrLocalize {B : Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F}
    {Y : AffineFlat B}
    (S : Finset {i : Fin (m + 1) // ¬ Y.set ⊆ affineHyperplaneSet (B i)}) :
    Disjoint (S.image Subtype.val) (arrLocalize B Y) := by
  rw [Finset.disjoint_left]; intro j hj hloc
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
  exact r.2 (mem_arrLocalize_iff.mp hloc)

lemma isAffinelyIndep_arrRestrict_iff {B : Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F}
    {Y : AffineFlat B} {IY : Finset (Fin (m + 1))}
    (hIY : IsAffineBasisOf B IY (arrLocalize B Y))
    {I : Finset (Fin (m + 1))} (hI : Disjoint I (arrLocalize B Y)) :
    IsAffinelyIndep (arrRestrict B Y) (restrictSubset B Y I hI) ↔ IsAffinelyIndep B (I ∪ IY) := by
  classical
  rw [isAffinelyIndep_def, isAffinelyIndep_def]
  have hYset : (⋂ i ∈ IY, affineHyperplaneSet (B i)) = Y.set :=
    (iInter_eq_of_isAffineBasisOf hIY
      (by rw [iInter_arrLocalize_eq]; exact Y.set_nonempty)).trans (iInter_arrLocalize_eq Y)
  have himg_eq : (fun v : ↥(dirSubspace Y) ↦ basePoint Y + v.1) ''
      (⋂ r ∈ restrictSubset B Y I hI, affineHyperplaneSet (arrRestrict B Y r)) =
      ⋂ i ∈ I ∪ IY, affineHyperplaneSet (B i) := by
    ext x; simp only [Set.mem_image, Set.mem_iInter, mem_affineHyperplaneSet_arrRestrict,
      Finset.mem_union]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨v, hv, rfl⟩ i (hiI | hiIY)
      · exact hv _ ((mem_restrictSubset_iff B Y I hI
          ⟨i, fun hs ↦ Finset.disjoint_left.mp hI hiI (mem_arrLocalize_iff.mpr hs)⟩).mpr hiI)
      · have hxY : basePoint Y + v.1 ∈ Y.set :=
          (mem_affineFlat_set_iff_add_dirSubspace Y).mpr ⟨v, rfl⟩
        exact Set.mem_iInter₂.mp (hYset.symm ▸ hxY) i hiIY
    · have hxY : x ∈ Y.set := by
        rw [← hYset]; exact Set.mem_iInter₂.mpr fun i hi ↦ hx i (Or.inr hi)
      obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hxY
      refine ⟨v, fun r hr ↦ ?_, rfl⟩
      have hrI : r.1 ∈ I := image_val_restrictSubset B Y I hI ▸ Finset.mem_image_of_mem _ hr
      exact hx r.1 (Or.inl hrI)
  have hinter_iff :
      (⋂ r ∈ restrictSubset B Y I hI, affineHyperplaneSet (arrRestrict B Y r)).Nonempty ↔
        (⋂ i ∈ I ∪ IY, affineHyperplaneSet (B i)).Nonempty := by
    rw [← himg_eq]; exact Set.image_nonempty.symm
  have hmap : (vectorSpan F (⋂ r ∈ restrictSubset B Y I hI,
      affineHyperplaneSet (arrRestrict B Y r))).map (dirSubspace Y).subtype =
      vectorSpan F (⋂ i ∈ I ∪ IY, affineHyperplaneSet (B i)) := by
    rw [← himg_eq]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change u.1 - v.1 ∈ vectorSpan F _
      rw [show u.1 - v.1 = (basePoint Y + u.1) - (basePoint Y + v.1) by abel]
      exact vsub_mem_vectorSpan F (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      change (basePoint Y + u.1) - (basePoint Y + v.1) ∈ _
      rw [show (basePoint Y + u.1) - (basePoint Y + v.1) = u.1 - v.1 by abel]
      exact ⟨u - v, vsub_mem_vectorSpan F hu hv, rfl⟩
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (dirSubspace Y).subtype (Submodule.injective_subtype _)
      (vectorSpan F (⋂ r ∈ restrictSubset B Y I hI, affineHyperplaneSet (arrRestrict B Y r))))
  rw [hmap] at hfin
  have hdisj_IY : Disjoint I IY := hI.mono_right ((isAffineBasisOf_def _ _ _).mp hIY).1
  have hcard_union : (I ∪ IY).card = I.card + IY.card := Finset.card_union_of_disjoint hdisj_IY
  have hIY_card := flatRank_eq_of_isAffineBasisOf hIY
  have hdir_dim : finrank F (dirSubspace Y) = affineFlatDim Y := by
    rw [affineFlatDim_def]
    exact congrArg (fun S : Submodule F (Fin d → F) ↦ finrank F ↥S)
      (vectorSpan_eq_dirSubspace Y).symm
  have hY_le := affineFlatDim_le Y
  have hle_dir : finrank F (vectorSpan F (⋂ i ∈ I ∪ IY, affineHyperplaneSet (B i))) ≤
      affineFlatDim Y := by
    rw [affineFlatDim_def, ← hYset]
    exact Submodule.finrank_mono (vectorSpan_mono F
      (Set.biInter_subset_biInter_left Finset.subset_union_right))
  refine and_congr hinter_iff ?_
  rw [card_restrictSubset, hdir_dim, ← hfin, hcard_union, hIY_card]
  omega

/-- **Lemma 4.4**: for `J : Finset (Fin (m + 1))` disjoint from `J_Y`,
`rank_{(A + H_{α, a}) / Y}(J) ≤ rank_{(A + H_{α', a'}) / Y'}(J)`. -/
theorem lemma_4_4 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) {J : Finset (Fin (m + 1))}
    (hJ : Disjoint J (arrLocalize (extendArr A α a) Y)) :
    affSubsetRank (arrRestrict (extendArr A α a) Y)
        (restrictSubset (extendArr A α a) Y J hJ) ≤
      affSubsetRank (arrRestrict (extendArr A α' a') (transferFlat hA hle Y))
        (restrictSubset (extendArr A α' a') (transferFlat hA hle Y) J
          (hJ.mono_right (lemma_4_3_part1 hA hle Y))) := by
  classical
  let A₁ := extendArr A α a
  let A₂ := extendArr A α' a'
  let Y' := transferFlat hA hle Y
  have hJ' : Disjoint J (arrLocalize A₂ Y') := hJ.mono_right (lemma_4_3_part1 hA hle Y)
  rw [affSubsetRank_def]
  refine Finset.sup_le fun Ires hIres ↦ ?_
  obtain ⟨hIsub, hIind⟩ := Finset.mem_filter.mp hIres
  rw [Finset.mem_powerset] at hIsub
  let I := Ires.image Subtype.val
  have hIJ : I ⊆ J := image_val_restrictSubset A₁ Y J hJ ▸ Finset.image_subset_image hIsub
  have hIdisj : Disjoint I (arrLocalize A₁ Y) := hJ.mono_left hIJ
  have hIdisj' : Disjoint I (arrLocalize A₂ Y') := hJ'.mono_left hIJ
  have hIres_eq : restrictSubset A₁ Y I hIdisj = Ires := restrictSubset_image_val Ires hIdisj
  rw [← hIres_eq, isAffinelyIndep_arrRestrict_iff (isAffineBasisOf_chosenAffineBasisOf Y) hIdisj]
    at hIind
  have hIind₂ : IsAffinelyIndep A₂ (I ∪ chosenAffineBasisOf Y) :=
    isAffinelyIndep_of_affSubsetRank_eq (le_antisymm (affSubsetRank_le_card _ _)
      ((le_affSubsetRank_of_subset (Finset.Subset.refl _) hIind).trans
        (affSubsetRank_extendArr_le hA hle _)))
  have hIres₂ : IsAffinelyIndep (arrRestrict A₂ Y') (restrictSubset A₂ Y' I hIdisj') :=
    (isAffinelyIndep_arrRestrict_iff (isAffineBasisOf_transferFlat hA hle Y) hIdisj').mpr hIind₂
  have hsub₂ : restrictSubset A₂ Y' I hIdisj' ⊆ restrictSubset A₂ Y' J hJ' := fun r hr ↦
    (mem_restrictSubset_iff _ _ _ _ r).mpr (hIJ ((mem_restrictSubset_iff _ _ _ _ r).mp hr))
  have hle_sup := le_affSubsetRank_of_subset hsub₂ hIres₂
  rw [card_restrictSubset, Finset.card_image_of_injective _ Subtype.val_injective] at hle_sup
  exact hle_sup

end RestrictRank

end Papers.arxiv_2308_09885
