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

public import Papers.arxiv_2308_09885.ComparisonLemmas
public import Papers.arxiv_2308_09885.LinearClassification
public import Papers.arxiv_2308_09885.Zaslavsky

import Mathlib.Order.Prod.Lex.Basic

/-!
# Uniform Comparisons for One-Element Extensions of Hyperplane Arrangements

Formalization of Section 4.1 (`\label{SEC3}`, lines 667–704) and Theorem 2.2
(`\label{comparison-1}`, lines 333–338) of Hang Cai, Houshan Fu, and Suijie Wang, *One-element
Extensions of Hyperplane Arrangements* (`arXiv:2308.09885`), under standard Lean axioms:

- **NBC preservation**: `transferLinearOrder`, `restrictIndexEmb`,
  `map_mem_affineNBCSet_transfer`, and `lemma_4_5`.
- **Main uniform comparison theorem & corollaries**: `comparison_1`,
  `comparison_1_real`, `comparison_2`, `comparison_2_real`, `comparison_3`, `comparison_3_real`,
  `comparison_4`, and `comparison_4_real`.

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`, Theorem 2.2
`\label{comparison-1}` and Section 4 `\label{SEC3}`: `\label{NBC-lemma4}`).

## Formalization Notes

None in these sections.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### 1. NBC preservation under flat transfer (Lemma 4.5) -/

section RestrictNBC

variable {F : Type*} [Field F] {d m : ℕ}

/-- Total order on `Fin (m + 1)` placing all indices outside `J_Y \ J_{Y'}` strictly before all
indices in `J_Y \ J_{Y'}` (Section 4.1, line 667). -/
@[instance_reducible]
noncomputable def transferLinearOrder {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) : LinearOrder (Fin (m + 1)) := by
  classical
  let D := arrLocalize (extendArr A α a) Y \
    arrLocalize (extendArr A α' a') (transferFlat hA hle Y)
  exact LinearOrder.lift' (fun k : Fin (m + 1) ↦ toLex (decide (k ∈ D), k))
    fun k₁ k₂ h ↦ congrArg (fun p ↦ (ofLex p).2) h

theorem transferLinearOrder_lt_of_notMem_of_mem {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) {k k' : Fin (m + 1)}
    (hk : k ∉ arrLocalize (extendArr A α a) Y \
      arrLocalize (extendArr A α' a') (transferFlat hA hle Y))
    (hk' : k' ∈ arrLocalize (extendArr A α a) Y \
      arrLocalize (extendArr A α' a') (transferFlat hA hle Y)) :
    (transferLinearOrder hA hle Y).lt k k' := by
  classical
  change toLex (decide (k ∈ _), k) < toLex (decide (k' ∈ _), k')
  simp only [decide_eq_false hk, decide_eq_true hk']
  exact Prod.Lex.left _ _ (by decide : false < true)

/-- Canonical index embedding from hyperplanes outside `Y` in `A + H_{α, a}` into hyperplanes
outside `Y'` in `A + H_{α', a'}` induced by `J_{Y'} ⊆ J_Y`. -/
noncomputable def restrictIndexEmb {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) :
    {i : Fin (m + 1) // ¬ Y.set ⊆ affineHyperplaneSet (extendArr A α a i)} ↪
      {i : Fin (m + 1) //
        ¬ (transferFlat hA hle Y).set ⊆ affineHyperplaneSet (extendArr A α' a' i)} where
  toFun r := ⟨r.1, fun hsub ↦ r.2 (mem_arrLocalize_iff.mp
    (lemma_4_3_part1 hA hle Y (mem_arrLocalize_iff.mpr hsub)))⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

private lemma ne_zero_of_mem_isAffinelyIndep {V ι : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {B : ι → (V →ₗ[F] F) × F} {I : Finset ι}
    (hI : IsAffinelyIndep B I) {i : ι} (hi : i ∈ I) : (B i).1 ≠ 0 := by
  classical
  intro h0
  have hI' := (isAffinelyIndep_def B I).mp hI
  obtain ⟨x₀, hx₀⟩ := hI'.1
  have hc0 : (B i).2 = 0 := by
    have hm := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ i hi)
    rw [h0, LinearMap.zero_apply] at hm; exact hm.symm
  have hinter : (⋂ j ∈ I, affineHyperplaneSet (B j)) =
      ⋂ j ∈ I.erase i, affineHyperplaneSet (B j) := by
    ext x; simp only [Set.mem_iInter, Finset.mem_erase]
    refine ⟨fun h j hj ↦ h j hj.2, fun h j hj ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply, hc0]
    · exact h j ⟨hji, hj⟩
  have hsub := (isAffinelyIndep_def B (I.erase i)).mp
    (isAffinelyIndep_subset' hI (Finset.erase_subset i I))
  have h1 := hI'.2; have h2 := hsub.2
  rw [hinter] at h1
  rw [Finset.card_erase_of_mem hi] at h2
  have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

private lemma exists_inter_nonempty_of_circuit_transfer
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    {Y : AffineFlat (extendArr A α a)}
    {I : Finset (Fin (m + 1))} {k : Fin (m + 1)} (hkI : k ∈ I)
    (hne₂ : (⋂ i ∈ I ∪ chosenAffineBasisOf Y,
      affineHyperplaneSet (extendArr A α' a' i)).Nonempty)
    (heq₂ : (⋂ i ∈ I ∪ chosenAffineBasisOf Y,
      affineHyperplaneSet (extendArr A α' a' i)) =
        ⋂ i ∈ (I ∪ chosenAffineBasisOf Y).erase k,
          affineHyperplaneSet (extendArr A α' a' i))
    (hind₁_erase : IsAffinelyIndep (extendArr A α a)
      ((I ∪ chosenAffineBasisOf Y).erase k)) :
    (⋂ i ∈ I ∪ chosenAffineBasisOf Y,
      affineHyperplaneSet (extendArr A α a i)).Nonempty := by
  classical
  let A₁ := extendArr A α a
  let A₂ := extendArr A α' a'
  let IY := chosenAffineBasisOf Y
  let U := I ∪ IY
  have hkU : k ∈ U := Finset.mem_union_left _ hkI
  have hind₁_erase' := (isAffinelyIndep_def A₁ (U.erase k)).mp hind₁_erase
  by_cases hlastU : Fin.last m ∈ U
  · by_cases hklast : k = Fin.last m
    · subst hklast
      have hnot_last : Fin.last m ∉ U.erase (Fin.last m) := Finset.notMem_erase _ _
      have hW_flat : (⋂ i ∈ U.erase (Fin.last m), affineHyperplaneSet (A₁ i)) ∈
          affineFlatFinset A :=
        mem_affineFlatFinset_of_not_mem_last hnot_last hind₁_erase'.1
          fun i hi ↦ ne_zero_of_mem_isAffinelyIndep hind₁_erase hi
      let W : AffineFlat A :=
        ⟨OrderDual.toDual (⋂ i ∈ U.erase (Fin.last m), affineHyperplaneSet (A₁ i)), hW_flat⟩
      have hW_eq₂ : W.set = ⋂ i ∈ U.erase (Fin.last m), affineHyperplaneSet (A₂ i) := by
        change (⋂ i ∈ U.erase (Fin.last m), affineHyperplaneSet (A₁ i)) = _
        refine Set.iInter₂_congr fun i hi ↦ ?_
        cases i using Fin.lastCases with
        | last => exact absurd hi hnot_last
        | cast j => simp [A₁, A₂]
      have hW_sub_H' : W.set ⊆ affineHyperplaneSet (hypPair α' a') := by
        intro x hxW
        have hx_er : x ∈ ⋂ i ∈ U.erase (Fin.last m), affineHyperplaneSet (A₂ i) :=
          hW_eq₂ ▸ hxW
        rw [← heq₂] at hx_er
        simpa [A₂] using Set.mem_iInter₂.mp hx_er (Fin.last m) hkU
      obtain ⟨v₀, hv₀_zero, hv₀_W⟩ := exists_zeroFlat_mem_of_isEssentialArr hA W
      have hv₀_H : v₀ ∈ affineHyperplaneSet (hypPair α a) :=
        (lemma_3_2 hle ⟨hW_sub_H' hv₀_W, hv₀_zero⟩).1
      change (⋂ i ∈ U, affineHyperplaneSet (A₁ i)).Nonempty
      rw [← Finset.insert_erase hkU]
      refine ⟨v₀, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi_er
      · simpa [A₁] using hv₀_H
      · exact Set.mem_iInter₂.mp hv₀_W i hi_er
    · obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin m, k = j₀.castSucc := by
        cases k using Fin.lastCases with
        | last => exact absurd rfl hklast
        | cast j => exact ⟨j, rfl⟩
      have hlast_er : Fin.last m ∈ U.erase j₀.castSucc :=
        Finset.mem_erase.mpr ⟨Ne.symm hklast, hlastU⟩
      let S₀ := (U.erase j₀.castSucc).erase (Fin.last m)
      have hS₀_not_last : Fin.last m ∉ S₀ := Finset.notMem_erase _ _
      have hS₀_ind : IsAffinelyIndep A₁ S₀ :=
        isAffinelyIndep_subset' hind₁_erase (Finset.erase_subset _ _)
      have hS₀_ind' := (isAffinelyIndep_def A₁ S₀).mp hS₀_ind
      have hS₀_flat : (⋂ i ∈ S₀, affineHyperplaneSet (A₁ i)) ∈ affineFlatFinset A :=
        mem_affineFlatFinset_of_not_mem_last hS₀_not_last hS₀_ind'.1
          fun i hi ↦ ne_zero_of_mem_isAffinelyIndep hS₀_ind hi
      let W : AffineFlat A := ⟨OrderDual.toDual (⋂ i ∈ S₀, affineHyperplaneSet (A₁ i)), hS₀_flat⟩
      have hW_eq₂ : W.set = ⋂ i ∈ S₀, affineHyperplaneSet (A₂ i) := by
        change (⋂ i ∈ S₀, affineHyperplaneSet (A₁ i)) = _
        refine Set.iInter₂_congr fun i hi ↦ ?_
        cases i using Fin.lastCases with
        | last => exact absurd hi hS₀_not_last
        | cast j => simp [A₁, A₂]
      have hU_erase_eq₁ : (⋂ i ∈ U.erase j₀.castSucc, affineHyperplaneSet (A₁ i)) =
          W.set ∩ affineHyperplaneSet (hypPair α a) := by
        rw [show W.set = ⋂ i ∈ S₀, affineHyperplaneSet (A₁ i) from rfl]
        conv_lhs => rw [← Finset.insert_erase hlast_er]
        ext x
        simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inr hi),
            by simpa [A₁] using h (Fin.last m) (Or.inl rfl)⟩,
          fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun hm ↦ by subst hm; simpa [A₁] using h2) (h1 i)⟩
      have hU_erase_eq₂ : (⋂ i ∈ U.erase j₀.castSucc, affineHyperplaneSet (A₂ i)) =
          W.set ∩ affineHyperplaneSet (hypPair α' a') := by
        rw [hW_eq₂]; conv_lhs => rw [← Finset.insert_erase hlast_er]
        ext x
        simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inr hi),
            by simpa [A₂] using h (Fin.last m) (Or.inl rfl)⟩,
          fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun hm ↦ by subst hm; simpa [A₂] using h2) (h1 i)⟩
      have hU_eq₁ : (⋂ i ∈ U, affineHyperplaneSet (A₁ i)) =
          (⋂ i ∈ U.erase j₀.castSucc, affineHyperplaneSet (A₁ i)) ∩
            affineHyperplaneSet (A j₀) := by
        conv_lhs => rw [← Finset.insert_erase hkU]
        ext x
        simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inr hi), by simpa [A₁] using h j₀.castSucc (Or.inl rfl)⟩,
          fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun hm ↦ by subst hm; simpa [A₁] using h2) (h1 i)⟩
      by_cases hWj₀ : W.set ⊆ affineHyperplaneSet (A j₀)
      · obtain ⟨x₀, hx₀⟩ := hind₁_erase'.1
        rw [hU_erase_eq₁] at hx₀
        rw [hU_eq₁, hU_erase_eq₁]
        exact ⟨x₀, hx₀, hWj₀ hx₀.1⟩
      · have hW_sub_j₀ : W.set ∩ affineHyperplaneSet (hypPair α' a') ⊆
            W.set ∩ affineHyperplaneSet (A j₀) := by
          rintro x ⟨hxW, hxH'⟩
          refine ⟨hxW, ?_⟩
          have hx_er : x ∈ ⋂ i ∈ U.erase j₀.castSucc, affineHyperplaneSet (A₂ i) :=
            hU_erase_eq₂.symm ▸ ⟨hxW, hxH'⟩
          rw [← heq₂] at hx_er
          simpa [A₂] using Set.mem_iInter₂.mp hx_er j₀.castSucc hkU
        have hne_er : (⋂ i ∈ U.erase j₀.castSucc, affineHyperplaneSet (A₂ i)).Nonempty := by
          have hne₂' : (⋂ i ∈ U, affineHyperplaneSet (A₂ i)).Nonempty := hne₂
          rwa [heq₂] at hne₂'
        have hWj₀_flat : W.set ∩ affineHyperplaneSet (A j₀) ∈ affineFlatFinset A := by
          have hj₀_ne : (A j₀).1 ≠ 0 := fun h0 ↦ by
            obtain ⟨x₀, hx₀⟩ := hne_er
            rw [hU_erase_eq₂] at hx₀
            have hm := mem_affineHyperplaneSet_iff.mp (hW_sub_j₀ hx₀).2
            rw [h0, LinearMap.zero_apply] at hm
            exact hWj₀ fun x _ ↦ by simp [mem_affineHyperplaneSet_iff, h0, hm]
          obtain ⟨_, SW, hSW_ne, hSW⟩ := mem_affineFlatFinset_iff.mp W.2
          refine mem_affineFlatFinset_iff.mpr
            ⟨(hU_erase_eq₂ ▸ hne_er).mono hW_sub_j₀, insert j₀ SW,
              fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hj₀_ne) (hSW_ne j), ?_⟩
          ext x; simp only [Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
          refine ⟨fun h ↦ ⟨?_, h j₀ (Or.inl rfl)⟩, fun ⟨hxW, hxj⟩ j hj ↦ ?_⟩
          · rw [AffineFlat.set_def, ← hSW]; exact Set.mem_iInter₂.mpr fun j hjS ↦ h j (Or.inr hjS)
          · rcases hj with rfl | hjS
            · exact hxj
            · rw [AffineFlat.set_def, ← hSW] at hxW; exact Set.mem_iInter₂.mp hxW j hjS
        let W' : AffineFlat A := ⟨OrderDual.toDual (W.set ∩ affineHyperplaneSet (A j₀)), hWj₀_flat⟩
        have hhyp_eq : hypPair (normalVec A j₀) (A j₀).2 = A j₀ := by
          rw [hypPair_def, dotForm_normalVec]
        have hdim_drop := finrank_sub_dim_inter_hyp_eq_succ
          (hhyp_eq.symm ▸ (mem_affineFlatFinset_iff.mp hWj₀_flat).1)
          (hhyp_eq.symm ▸ hWj₀)
        rw [hhyp_eq] at hdim_drop
        have hdim_inter' : finrank F (vectorSpan F (W.set ∩ affineHyperplaneSet (hypPair α' a'))) ≤
            finrank F (vectorSpan F (W.set ∩ affineHyperplaneSet (A j₀))) :=
          Submodule.finrank_mono (vectorSpan_mono F hW_sub_j₀)
        have hdimW : finrank F (dirSubspace W) = affineFlatDim W := by
          rw [dirSubspace_def, ← affineFlatDim_def]
        have hW_le : finrank F (dirSubspace W) ≤ finrank F (Fin d → F) := Submodule.finrank_le _
        have hdim_ge : affineFlatDim W ≤
            finrank F (vectorSpan F (W.set ∩ affineHyperplaneSet (hypPair α' a'))) + 1 := by
          rw [← hdimW]
          have hker_inter : vectorSpan F (W.set ∩ affineHyperplaneSet (hypPair α' a')) =
              dirSubspace W ⊓ LinearMap.ker (dotForm α') := by
            have hne_w : (W.set ∩ affineHyperplaneSet (hypPair α' a')).Nonempty := by
              rw [← hU_erase_eq₂]; exact hne_er
            obtain ⟨_, SW, _, hSW⟩ := mem_affineFlatFinset_iff.mp W.2
            have hS_eq : (⋂ k ∈ insert (Fin.last m) (SW.map Fin.castSuccEmb),
                affineHyperplaneSet (A₂ k)) = W.set ∩ affineHyperplaneSet (hypPair α' a') := by
              ext x; simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
                Set.mem_iInter, Set.mem_inter_iff]
              refine ⟨fun h ↦ ⟨?_, by simpa [A₂] using h (Fin.last m) (Or.inl rfl)⟩,
                fun ⟨hxW, hxH⟩ k hk ↦ ?_⟩
              · rw [AffineFlat.set_def, ← hSW]; exact Set.mem_iInter₂.mpr fun j hj ↦ by
                  simpa [A₂] using h j.castSucc (Or.inr ⟨j, hj, rfl⟩)
              · rcases hk with rfl | ⟨j, hj, rfl⟩
                · simpa [A₂] using hxH
                · rw [AffineFlat.set_def, ← hSW] at hxW
                  simpa [A₂] using Set.mem_iInter₂.mp hxW j hj
            rw [vectorSpan_affineFlat_eq_iInf_ker hne_w hS_eq, ← vectorSpan_eq_dirSubspace W,
              vectorSpan_affineFlat_eq_iInf_ker W.set_nonempty hSW]
            ext v; simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
              Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker]
            exact ⟨fun h ↦ ⟨fun j hj ↦ by simpa [A₂] using h j.castSucc (Or.inr ⟨j, hj, rfl⟩),
                by simpa [A₂, hypPair_def] using h (Fin.last m) (Or.inl rfl)⟩,
              fun ⟨h1, h2⟩ k hk ↦ hk.elim (fun hm ↦ by subst hm; simpa [A₂, hypPair_def] using h2)
                (fun ⟨j, hj, hm⟩ ↦ by subst hm; simpa [A₂] using h1 j hj)⟩
          rw [hker_inter]
          by_cases hle_k : dirSubspace W ≤ LinearMap.ker (dotForm α')
          · rw [inf_of_le_left hle_k]; exact Nat.le_add_right _ 1
          · have hpred := finrank_ker_inf_pred (dotForm α') (dirSubspace W) hle_k
            rw [inf_comm]; omega
        have hW'_eq : W'.set = W.set ∩ affineHyperplaneSet (hypPair α' a') := by
          have hdir_eq : vectorSpan F (W.set ∩ affineHyperplaneSet (hypPair α' a')) =
              vectorSpan F W'.set :=
            Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono F hW_sub_j₀) (by
              change finrank F (vectorSpan F _) = finrank F (vectorSpan F (W.set ∩ _))
              omega)
          obtain ⟨y₀, hy₀⟩ : (W.set ∩ affineHyperplaneSet (hypPair α' a')).Nonempty := by
            rw [← hU_erase_eq₂]; exact hne_er
          ext x; refine ⟨fun hxW' ↦ ?_, fun hx ↦ hW_sub_j₀ hx⟩
          have hvw : x - y₀ ∈ vectorSpan F (W.set ∩ affineHyperplaneSet (hypPair α' a')) := by
            rw [hdir_eq]; simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hxW' (hW_sub_j₀ hy₀)
          have hxW : x ∈ W.set := hxW'.1
          have hxH' : x ∈ affineHyperplaneSet (hypPair α' a') := by
            have hker_mem : x - y₀ ∈ LinearMap.ker (dotForm α') := by
              have hsub_ker : vectorSpan F (W.set ∩ affineHyperplaneSet (hypPair α' a')) ≤
                  LinearMap.ker (dotForm α') := by
                rw [vectorSpan_def, Submodule.span_le]
                rintro _ ⟨u, hu, v, hv, rfl⟩
                have hu_eq : dotForm α' u = a' := by
                  simpa [hypPair_def] using mem_affineHyperplaneSet_iff.mp hu.2
                have hv_eq : dotForm α' v = a' := by
                  simpa [hypPair_def] using mem_affineHyperplaneSet_iff.mp hv.2
                change u - v ∈ LinearMap.ker (dotForm α')
                rw [LinearMap.mem_ker, map_sub, hu_eq, hv_eq, sub_self]
              exact hsub_ker hvw
            have hy₀_eq : dotForm α' y₀ = a' := by
              simpa [hypPair_def] using mem_affineHyperplaneSet_iff.mp hy₀.2
            rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hy₀_eq] at hker_mem
            exact mem_affineHyperplaneSet_iff.mpr (by simpa [hypPair_def] using hker_mem)
          exact ⟨hxW, hxH'⟩
        obtain ⟨v₀, hv₀_zero, hv₀_W'⟩ := exists_zeroFlat_mem_of_isEssentialArr hA W'
        have hv₀_H : v₀ ∈ affineHyperplaneSet (hypPair α a) :=
          (lemma_3_2 hle ⟨(hW'_eq ▸ hv₀_W').2, hv₀_zero⟩).1
        rw [hU_eq₁, hU_erase_eq₁]
        exact ⟨v₀, ⟨hv₀_W'.1, hv₀_H⟩, hv₀_W'.2⟩
  · have heq_U : (⋂ i ∈ U, affineHyperplaneSet (A₁ i)) =
        ⋂ i ∈ U, affineHyperplaneSet (A₂ i) := by
      refine Set.iInter₂_congr fun i hi ↦ ?_
      cases i using Fin.lastCases with
      | last => exact absurd hi hlastU
      | cast j => simp [A₁, A₂]
    rwa [heq_U]

private lemma affineCircuit_inter_eq_inter_erase' {V ι : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {B : ι → (V →ₗ[F] F) × F} {I : Finset ι} (hIc : IsAffineCircuit B I)
    (hI : I.Nonempty) (ord : LinearOrder ι) :
    (⋂ j ∈ I, affineHyperplaneSet (B j)) =
      ⋂ j ∈ @Finset.erase _ ord.toDecidableEq I (@Finset.min' _ ord I hI),
        affineHyperplaneSet (B j) := by
  have hIc' := (isAffineCircuit_def _ _).mp hIc
  let m₀ := @Finset.min' _ ord I hI
  have hm₀ : m₀ ∈ I := @Finset.min'_mem _ ord I hI
  let I_er := @Finset.erase _ ord.toDecidableEq I m₀
  have hmem_er : ∀ x, x ∈ I_er ↔ x ≠ m₀ ∧ x ∈ I := fun x ↦
    @Finset.mem_erase _ ord.toDecidableEq _ _ _
  have hsub_er : I_er ⊆ I := fun x hx ↦ ((hmem_er x).mp hx).2
  have hnotmem_er : m₀ ∉ I_er := fun hx ↦ ((hmem_er m₀).mp hx).1 rfl
  have hB_ind : IsAffinelyIndep B I_er := by
    refine hIc'.2.2 I_er ?_
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨hsub_er, fun heq ↦ hnotmem_er (heq.symm ▸ hm₀)⟩
  have hB_ind' := (isAffinelyIndep_def B I_er).mp hB_ind
  have hker_le : (⨅ j ∈ I, LinearMap.ker (B j).1) ≤
      ⨅ j ∈ I_er, LinearMap.ker (B j).1 :=
    le_iInf₂ fun j hj ↦ iInf₂_le j (hsub_er hj)
  have hker_eq : (⨅ j ∈ I, LinearMap.ker (B j).1) =
      ⨅ j ∈ I_er, LinearMap.ker (B j).1 := by
    by_cases hle : (⨅ j ∈ I_er, LinearMap.ker (B j).1) ≤ LinearMap.ker (B m₀).1
    · refine le_antisymm hker_le (le_iInf₂ fun j hj ↦ ?_)
      by_cases hjm : j = m₀
      · exact hjm ▸ hle
      · exact iInf₂_le j ((hmem_er j).mpr ⟨hjm, hj⟩)
    · exfalso
      have hinf_eq : (⨅ j ∈ I, LinearMap.ker (B j).1) =
          LinearMap.ker (B m₀).1 ⊓ ⨅ j ∈ I_er, LinearMap.ker (B j).1 := by
        refine le_antisymm (le_inf (iInf₂_le m₀ hm₀) hker_le) (le_iInf₂ fun j hj ↦ ?_)
        by_cases hjm : j = m₀
        · exact hjm ▸ inf_le_left
        · exact inf_le_of_right_le (iInf₂_le j ((hmem_er j).mpr ⟨hjm, hj⟩))
      have hpred := finrank_ker_inf_pred (B m₀).1 (⨅ j ∈ I_er, LinearMap.ker (B j).1) hle
      rw [← hinf_eq] at hpred
      have h1 := hB_ind'.2
      have hcard_er : I_er.card + 1 = I.card :=
        @Finset.card_erase_add_one _ I m₀ ord.toDecidableEq hm₀
      rw [vectorSpan_affineFlat_eq_iInf_ker hB_ind'.1 rfl] at h1
      have hle2 : finrank F ↥(⨅ j ∈ I_er, LinearMap.ker (B j).1) ≤ finrank F V :=
        Submodule.finrank_le _
      exact hIc'.2.1 ((isAffinelyIndep_def B I).mpr ⟨hIc'.1, by
        rw [vectorSpan_affineFlat_eq_iInf_ker hIc'.1 rfl]; omega⟩)
  refine Set.Subset.antisymm (Set.biInter_subset_biInter_left fun x hx ↦
    hsub_er hx) fun x hx ↦ ?_
  obtain ⟨y₀, hy₀⟩ := hIc'.1
  have hx_ker : x - y₀ ∈ ⨅ j ∈ I, LinearMap.ker (B j).1 := by
    rw [hker_eq, Submodule.mem_iInf]; intro j; rw [Submodule.mem_iInf]; intro hj
    rw [LinearMap.mem_ker, map_sub,
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx j hj),
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hy₀ j (hsub_er hj)), sub_self]
  refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
  rw [Submodule.mem_iInf] at hx_ker
  have hj_ker := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hx_ker j) hj)
  rw [map_sub, sub_eq_zero] at hj_ker
  rw [mem_affineHyperplaneSet_iff, hj_ker]
  exact mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hy₀ j hj)

/-- Embedding of `NBC_j((A + H_{α, a}) / Y)` into `NBC_j((A + H_{α', a'}) / Y')` with respect to
`transferLinearOrder` (Lemma 4.5). -/
theorem map_mem_affineNBCSet_transfer {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) {j : ℕ}
    [Fintype {i : Fin (m + 1) // ¬ Y.set ⊆ affineHyperplaneSet (extendArr A α a i)}]
    [Fintype {i : Fin (m + 1) //
      ¬ (transferFlat hA hle Y).set ⊆ affineHyperplaneSet (extendArr A α' a' i)}]
    {S : Finset {i : Fin (m + 1) // ¬ Y.set ⊆ affineHyperplaneSet (extendArr A α a i)}}
    (hS : S ∈ affineNBCSet (arrRestrict (extendArr A α a) Y)
      (@Subtype.instLinearOrder _ (transferLinearOrder hA hle Y) _) j) :
    S.map (restrictIndexEmb hA hle Y) ∈
      affineNBCSet (arrRestrict (extendArr A α' a') (transferFlat hA hle Y))
        (@Subtype.instLinearOrder _ (transferLinearOrder hA hle Y) _) j := by
  classical
  let A₁ := extendArr A α a
  let A₂ := extendArr A α' a'
  let Y' := transferFlat hA hle Y
  let S' := S.map (restrictIndexEmb hA hle Y)
  have hS_ind : IsAffinelyIndep (arrRestrict A₁ Y) S :=
    isAffinelyIndep_of_mem_affineNBCSet hS
  simp only [affineNBCSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  obtain ⟨hScard, _, hSnbc⟩ := hS
  let J := S.image Subtype.val
  have hJ_disj : Disjoint J (arrLocalize A₁ Y) := disjoint_image_val_arrLocalize S
  have hJ_disj' : Disjoint J (arrLocalize A₂ Y') := hJ_disj.mono_right (lemma_4_3_part1 hA hle Y)
  have hS'_img : S'.image Subtype.val = J := by
    ext x
    simp only [S', J, Finset.mem_image, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨restrictIndexEmb hA hle Y r, ⟨r, hr, rfl⟩, rfl⟩
  have hS_eq_res : restrictSubset A₁ Y J hJ_disj = S := restrictSubset_image_val S hJ_disj
  have hS'_eq_res : restrictSubset A₂ Y' J hJ_disj' = S' := by
    have h1 := restrictSubset_image_val S' (hS'_img.symm ▸ hJ_disj')
    ext r
    rw [← h1, mem_restrictSubset_iff, mem_restrictSubset_iff, hS'_img]
  have hS'_ind : IsAffinelyIndep (arrRestrict A₂ Y') S' := by
    have hle1 : S.card ≤ affSubsetRank (arrRestrict A₁ Y) (restrictSubset A₁ Y J hJ_disj) := by
      rw [hS_eq_res]; exact le_affSubsetRank_of_subset (Finset.Subset.refl _) hS_ind
    have hle2 : affSubsetRank (arrRestrict A₁ Y) (restrictSubset A₁ Y J hJ_disj) ≤
        affSubsetRank (arrRestrict A₂ Y') (restrictSubset A₂ Y' J hJ_disj') :=
      lemma_4_4 hA hle Y hJ_disj
    have hle3 := affSubsetRank_le_card (arrRestrict A₂ Y') S'
    have hScard_eq : S'.card = S.card := Finset.card_map _
    rw [hS'_eq_res] at hle2
    exact isAffinelyIndep_of_affSubsetRank_eq (by omega)
  have hS'_ind' := (isAffinelyIndep_def (arrRestrict A₂ Y') S').mp hS'_ind
  refine ⟨by simp [hScard], hS'_ind'.1, ?_⟩
  let ord := transferLinearOrder hA hle Y
  let ordY := @Subtype.instLinearOrder _ ord
    (fun i ↦ ¬ Y.set ⊆ affineHyperplaneSet (A₁ i))
  let ordY' := @Subtype.instLinearOrder _ ord
    (fun i ↦ ¬ Y'.set ⊆ affineHyperplaneSet (A₂ i))
  intro B' hB' hB'S'
  obtain ⟨C', hC'ne, hC'circ, rfl⟩ := (isAffineBrokenCircuit_def _ _ _).mp hB'
  have hC'circ' := (isAffineCircuit_def _ _).mp hC'circ
  let r₀' := @Finset.min' _ ordY' C' hC'ne
  have hr₀'C' : r₀' ∈ C' := @Finset.min'_mem _ ordY' C' hC'ne
  let k := r₀'.1
  let I := C'.image Subtype.val
  have hkI : k ∈ I := Finset.mem_image_of_mem _ hr₀'C'
  have hI_er_sub_J : I.erase k ⊆ J := fun x hx ↦ by
    obtain ⟨hne_k, hxI⟩ := Finset.mem_erase.mp hx
    obtain ⟨r, hrC', rfl⟩ := Finset.mem_image.mp hxI
    have hner : r ≠ r₀' := fun h ↦ hne_k (congrArg Subtype.val h)
    have hrB' : r ∈ @Finset.erase _ ordY'.toDecidableEq C' r₀' :=
      (@Finset.mem_erase _ ordY'.toDecidableEq _ _ _).mpr ⟨hner, hrC'⟩
    rw [← hS'_img]
    exact Finset.mem_image_of_mem _ (hB'S' hrB')
  have hC'_notsing : (I.erase k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hC'_sing : C' = {r₀'} := by
      ext r; refine ⟨fun hr ↦ Finset.mem_singleton.mpr (Subtype.ext ?_), fun hr ↦ ?_⟩
      · by_contra hne_k
        have hm : r.1 ∈ I.erase k := Finset.mem_erase.mpr ⟨hne_k, Finset.mem_image_of_mem _ hr⟩
        rw [hemp] at hm; exact Finset.notMem_empty _ hm
      · rw [Finset.mem_singleton.mp hr]; exact hr₀'C'
    have hC'sing_circ := (isAffineCircuit_def _ _).mp (hC'_sing ▸ hC'circ)
    have hlin0 : (arrRestrict A₂ Y' r₀').1 = 0 := by
      rw [isAffinelyIndep_iff_linearIndependent] at hC'sing_circ
      by_contra hne0
      exact hC'sing_circ.2.1 ⟨hC'sing_circ.1, linearIndependent_unique_iff.mpr hne0⟩
    have hc0 : (arrRestrict A₂ Y' r₀').2 = 0 := by
      obtain ⟨v, hv⟩ := hC'sing_circ.1
      have hm := mem_affineHyperplaneSet_iff.mp
        (Set.mem_iInter₂.mp hv r₀' (Finset.mem_singleton_self _))
      rw [hlin0, LinearMap.zero_apply] at hm; exact hm.symm
    exact not_hasAmbientHyperplane_arrRestrict A₂ Y'
      ((hasAmbientHyperplane_def _).mpr ⟨r₀', Prod.ext hlin0 hc0⟩)
  obtain ⟨k', hk'⟩ := hC'_notsing
  have hk'_not_D : k' ∉ arrLocalize A₁ Y \ arrLocalize A₂ Y' := fun hD ↦
    Finset.disjoint_left.mp hJ_disj (hI_er_sub_J hk') (Finset.mem_sdiff.mp hD).1
  have hk_lt_k' : ord.lt k k' := by
    obtain ⟨hne_k, hk'I⟩ := Finset.mem_erase.mp hk'
    obtain ⟨r', hr'C', hr'eq⟩ := Finset.mem_image.mp hk'I
    have hner' : r₀' ≠ r' := fun h ↦ hne_k (hr'eq ▸ congrArg Subtype.val h.symm)
    have hle_r := @Finset.min'_le _ ordY' C' r' hr'C'
    have hlt_r : ordY'.lt r₀' r' :=
      @lt_of_le_of_ne _ ordY'.toPartialOrder _ _ hle_r hner'
    exact hr'eq ▸ hlt_r
  have hk_not_D : k ∉ arrLocalize A₁ Y \ arrLocalize A₂ Y' := fun hkD ↦
    @lt_asymm _ ord.toPreorder _ _ hk_lt_k'
      (transferLinearOrder_lt_of_notMem_of_mem hA hle Y hk'_not_D hkD)
  have hk_not_loc₁ : k ∉ arrLocalize A₁ Y := fun hk1 ↦
    hk_not_D (Finset.mem_sdiff.mpr ⟨hk1, fun hk2 ↦ r₀'.2 (mem_arrLocalize_iff.mp hk2)⟩)
  have hI_disj : Disjoint I (arrLocalize A₁ Y) := by
    rw [Finset.disjoint_left]; intro x hx hxloc
    by_cases hxk : x = k
    · exact hk_not_loc₁ (hxk ▸ hxloc)
    · exact Finset.disjoint_left.mp hJ_disj
        (hI_er_sub_J (Finset.mem_erase.mpr ⟨hxk, hx⟩)) hxloc
  have hI_disj' : Disjoint I (arrLocalize A₂ Y') := hI_disj.mono_right (lemma_4_3_part1 hA hle Y)
  have hC'_eq : restrictSubset A₂ Y' I hI_disj' = C' := restrictSubset_image_val C' hI_disj'
  have hC'_er_ind : IsAffinelyIndep (arrRestrict A₂ Y')
      (@Finset.erase _ ordY'.toDecidableEq C' r₀') :=
    hC'circ'.2.2 _ (by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun r hr ↦ ((@Finset.mem_erase _ ordY'.toDecidableEq _ _ _).mp hr).2, fun heq ↦ ?_⟩
      exact ((@Finset.mem_erase _ ordY'.toDecidableEq _ _ _).mp (heq ▸ hr₀'C')).1 rfl)
  have hC'_er_eq : restrictSubset A₂ Y' (I.erase k) (hI_disj'.mono_left (Finset.erase_subset _ _)) =
      @Finset.erase _ ordY'.toDecidableEq C' r₀' := by
    ext r
    simp only [mem_restrictSubset_iff, Finset.mem_erase, @Finset.mem_erase _ ordY'.toDecidableEq]
    refine ⟨fun ⟨hnek, hrI⟩ ↦ ?_, fun ⟨hner, hrC'⟩ ↦ ?_⟩
    · obtain ⟨r₁, hr₁C', r₁eq⟩ := Finset.mem_image.mp hrI
      have hr_eq : r = r₁ := Subtype.ext r₁eq.symm
      exact ⟨fun h ↦ hnek (congrArg Subtype.val h), hr_eq ▸ hr₁C'⟩
    · exact ⟨fun h ↦ hner (Subtype.ext h), Finset.mem_image_of_mem _ hrC'⟩
  have hIY := isAffineBasisOf_chosenAffineBasisOf Y
  have hIY_def := (isAffineBasisOf_def _ _ _).mp hIY
  have hIY' := isAffineBasisOf_transferFlat hA hle Y
  have hU_ind₂ : IsAffinelyIndep A₂ (I ∪ chosenAffineBasisOf Y) ↔
      IsAffinelyIndep (arrRestrict A₂ Y') C' := by
    rw [← hC'_eq, isAffinelyIndep_arrRestrict_iff hIY' hI_disj']
  have hU_er_eq : (I ∪ chosenAffineBasisOf Y).erase k = I.erase k ∪ chosenAffineBasisOf Y := by
    ext x; simp only [Finset.mem_erase, Finset.mem_union]
    refine ⟨fun ⟨hnek, hx⟩ ↦ hx.elim (fun hxI ↦ Or.inl ⟨hnek, hxI⟩) Or.inr,
      fun hx ↦ hx.elim (fun ⟨hnek, hxI⟩ ↦ ⟨hnek, Or.inl hxI⟩) fun hxIY ↦
        ⟨fun h ↦ hk_not_loc₁ (h ▸ hIY_def.1 hxIY), Or.inr hxIY⟩⟩
  have hU_er_ind₁ : IsAffinelyIndep A₁ ((I ∪ chosenAffineBasisOf Y).erase k) := by
    rw [hU_er_eq, ← isAffinelyIndep_arrRestrict_iff hIY
      (hI_disj.mono_left (Finset.erase_subset _ _))]
    have hsubS :
        restrictSubset A₁ Y (I.erase k) (hI_disj.mono_left (Finset.erase_subset _ _)) ⊆ S := by
      intro r hr
      have hrJ : r.1 ∈ J := hI_er_sub_J ((mem_restrictSubset_iff _ _ _ _ r).mp hr)
      rw [← hS_eq_res]
      exact (mem_restrictSubset_iff _ _ _ _ r).mpr hrJ
    exact isAffinelyIndep_subset' hS_ind hsubS
  have hinter₂_ne : (⋂ i ∈ I ∪ chosenAffineBasisOf Y, affineHyperplaneSet (A₂ i)).Nonempty := by
    obtain ⟨v, hv⟩ := hC'circ'.1
    have hY'set : (⋂ i ∈ chosenAffineBasisOf Y, affineHyperplaneSet (A₂ i)) = Y'.set :=
      (iInter_eq_of_isAffineBasisOf hIY'
        (by rw [iInter_arrLocalize_eq]; exact Y'.set_nonempty)).trans (iInter_arrLocalize_eq Y')
    refine ⟨basePoint Y' + v.1, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    rcases Finset.mem_union.mp hi with hiI | hiIY
    · obtain ⟨r, hrC', rfl⟩ := Finset.mem_image.mp hiI
      exact mem_affineHyperplaneSet_arrRestrict.mp (Set.mem_iInter₂.mp hv r hrC')
    · have hxY' : basePoint Y' + v.1 ∈ Y'.set :=
        (mem_affineFlat_set_iff_add_dirSubspace Y').mpr ⟨v, rfl⟩
      rw [← hY'set] at hxY'
      exact Set.mem_iInter₂.mp hxY' i hiIY
  have hinter₂_eq : (⋂ i ∈ I ∪ chosenAffineBasisOf Y, affineHyperplaneSet (A₂ i)) =
      ⋂ i ∈ (I ∪ chosenAffineBasisOf Y).erase k, affineHyperplaneSet (A₂ i) := by
    have hcirc_eq := affineCircuit_inter_eq_inter_erase' hC'circ hC'ne ordY'
    have hY'set : (⋂ i ∈ chosenAffineBasisOf Y, affineHyperplaneSet (A₂ i)) = Y'.set :=
      (iInter_eq_of_isAffineBasisOf hIY'
        (by rw [iInter_arrLocalize_eq]; exact Y'.set_nonempty)).trans (iInter_arrLocalize_eq Y')
    ext x; simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_erase]
    refine ⟨fun h i hi ↦ h i hi.2, fun h i hi ↦ ?_⟩
    by_cases hxi : x ∈ Y'.set
    · obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y').mp hxi
      have hv_er : v ∈ ⋂ r ∈ @Finset.erase _ ordY'.toDecidableEq C' r₀',
          affineHyperplaneSet (arrRestrict A₂ Y' r) := by
        rw [← hC'_er_eq]; refine Set.mem_iInter₂.mpr fun r hr ↦ ?_
        rw [mem_affineHyperplaneSet_arrRestrict]
        have hrI : r.1 ∈ I.erase k := (mem_restrictSubset_iff _ _ _ _ r).mp hr
        have hnek := (Finset.mem_erase.mp hrI).1
        exact h r.1 ⟨hnek, Or.inl (Finset.mem_erase.mp hrI).2⟩
      rw [← hcirc_eq] at hv_er
      rcases hi with hiI | hiIY
      · obtain ⟨r, hrC', rfl⟩ := Finset.mem_image.mp hiI
        exact mem_affineHyperplaneSet_arrRestrict.mp (Set.mem_iInter₂.mp hv_er r hrC')
      · rw [← hY'set] at hxi; exact Set.mem_iInter₂.mp hxi i hiIY
    · exfalso; apply hxi; rw [← hY'set]; refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
      exact h j ⟨fun hjk ↦ hk_not_loc₁ (hjk ▸ hIY_def.1 hj), Or.inr hj⟩
  have hinter₁_ne :=
    exists_inter_nonempty_of_circuit_transfer hA hle hkI hinter₂_ne hinter₂_eq hU_er_ind₁
  let C := restrictSubset A₁ Y I hI_disj
  have hC_ne_inter : (⋂ r ∈ C, affineHyperplaneSet (arrRestrict A₁ Y r)).Nonempty := by
    obtain ⟨x₁, hx₁⟩ := hinter₁_ne
    have hYset : (⋂ i ∈ chosenAffineBasisOf Y, affineHyperplaneSet (A₁ i)) = Y.set :=
      (iInter_eq_of_isAffineBasisOf hIY
        (by rw [iInter_arrLocalize_eq]; exact Y.set_nonempty)).trans (iInter_arrLocalize_eq Y)
    have hx₁Y : x₁ ∈ Y.set := by
      rw [← hYset]; exact Set.mem_iInter₂.mpr fun i hi ↦
        Set.mem_iInter₂.mp hx₁ i (Finset.mem_union_right _ hi)
    obtain ⟨v₁, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hx₁Y
    refine ⟨v₁, Set.mem_iInter₂.mpr fun r hr ↦ ?_⟩
    rw [mem_affineHyperplaneSet_arrRestrict]
    have hrI : r.1 ∈ I := (mem_restrictSubset_iff _ _ _ _ r).mp hr
    exact Set.mem_iInter₂.mp hx₁ r.1 (Finset.mem_union_left _ hrI)
  have hC_not_ind : ¬ IsAffinelyIndep (arrRestrict A₁ Y) C := by
    intro hCind
    have hle1 : C.card ≤ affSubsetRank (arrRestrict A₁ Y) C :=
      le_affSubsetRank_of_subset (Finset.Subset.refl _) hCind
    have hle2 : affSubsetRank (arrRestrict A₁ Y) C ≤ affSubsetRank (arrRestrict A₂ Y') C' := by
      have h := lemma_4_4 hA hle Y hI_disj
      rw [hC'_eq] at h; exact h
    have hle3 := affSubsetRank_le_card (arrRestrict A₂ Y') C'
    have hCcard : C.card = C'.card := by
      rw [card_restrictSubset, ← Finset.card_image_of_injective _ Subtype.val_injective]
    have hC'ind : IsAffinelyIndep (arrRestrict A₂ Y') C' :=
      isAffinelyIndep_of_affSubsetRank_eq (by omega)
    exact hC'circ'.2.1 hC'ind
  obtain ⟨C₀, hC₀C, hC₀circ⟩ : ∃ C₀ ⊆ C, IsAffineCircuit (arrRestrict A₁ Y) C₀ := by
    let P := C.powerset.filter fun J ↦ ¬ IsAffinelyIndep (arrRestrict A₁ Y) J
    have hCP : C ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self C, hC_not_ind⟩
    obtain ⟨C₀, hC₀P, hmin⟩ := P.exists_min_image Finset.card ⟨C, hCP⟩
    obtain ⟨hC₀sub, hC₀not⟩ := Finset.mem_filter.mp hC₀P
    rw [Finset.mem_powerset] at hC₀sub
    refine ⟨C₀, hC₀sub, (isAffineCircuit_def _ _).mpr
      ⟨hC_ne_inter.mono (Set.biInter_subset_biInter_left hC₀sub), hC₀not, fun J hJC₀ ↦ ?_⟩⟩
    by_contra hJnot
    exact not_lt_of_ge (hmin J (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hJC₀.le.trans hC₀sub), hJnot⟩)) (Finset.card_lt_card hJC₀)
  have hC₀circ' := (isAffineCircuit_def _ _).mp hC₀circ
  have hC₀ne : C₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    exact hC₀circ'.2.1 (isAffinelyIndep_empty' _)
  let r₀ := @Finset.min' _ ordY C₀ hC₀ne
  have hr₀C₀ : r₀ ∈ C₀ := @Finset.min'_mem _ ordY C₀ hC₀ne
  have hr₀_eq_k : r₀.1 = k := by
    have hr₀I : r₀.1 ∈ I := (mem_restrictSubset_iff _ _ _ _ r₀).mp (hC₀C hr₀C₀)
    by_contra hnek
    have hC₀_sub_S : C₀ ⊆ S := by
      intro r hr
      have hrI : r.1 ∈ I := (mem_restrictSubset_iff _ _ _ _ r).mp (hC₀C hr)
      have hrek : r.1 ≠ k := by
        intro hreq
        have hle_r := @Finset.min'_le _ ordY C₀ r hr
        have hlt_r : ordY.lt r₀ r :=
          @lt_of_le_of_ne _ ordY.toPartialOrder _ _ hle_r
            (fun h ↦ hnek (hreq ▸ congrArg Subtype.val h))
        obtain ⟨r', hr'C', hr'eq⟩ := Finset.mem_image.mp hr₀I
        have hle_r' := @Finset.min'_le _ ordY' C' r' hr'C'
        have hlt_r' : ordY'.lt r₀' r' :=
          @lt_of_le_of_ne _ ordY'.toPartialOrder _ _ hle_r'
            (fun h ↦ hnek (hr'eq ▸ congrArg Subtype.val h.symm))
        exact @lt_asymm _ ord.toPreorder _ _ hlt_r (hr'eq ▸ hreq ▸ hlt_r')
      have hrJ : r.1 ∈ J := hI_er_sub_J (Finset.mem_erase.mpr ⟨hrek, hrI⟩)
      rw [← hS_eq_res]
      exact (mem_restrictSubset_iff _ _ _ _ r).mpr hrJ
    exact hC₀circ'.2.1 (isAffinelyIndep_subset' hS_ind hC₀_sub_S)
  refine hSnbc (@Finset.erase _ ordY.toDecidableEq C₀ r₀)
    ((isAffineBrokenCircuit_def _ _ _).mpr ⟨C₀, hC₀ne, hC₀circ, rfl⟩) fun r hr ↦ ?_
  obtain ⟨hner, hrC₀⟩ := (@Finset.mem_erase _ ordY.toDecidableEq _ _ _).mp hr
  have hrI : r.1 ∈ I := (mem_restrictSubset_iff _ _ _ _ r).mp (hC₀C hrC₀)
  have hrek : r.1 ≠ k := fun h ↦ hner (Subtype.ext (h.trans hr₀_eq_k.symm))
  have hrJ : r.1 ∈ J := hI_er_sub_J (Finset.mem_erase.mpr ⟨hrek, hrI⟩)
  rw [← hS_eq_res]
  exact (mem_restrictSubset_iff _ _ _ _ r).mpr hrJ

/-- **Lemma 4.5**:
`#NBC_j((A + H_{α, a}) / Y) ≤ #NBC_j((A + H_{α', a'}) / Y')` for all `j : ℕ`. -/
theorem lemma_4_5 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat (extendArr A α a)) (j : ℕ)
    [Fintype {i : Fin (m + 1) // ¬ Y.set ⊆ affineHyperplaneSet (extendArr A α a i)}]
    [Fintype {i : Fin (m + 1) //
      ¬ (transferFlat hA hle Y).set ⊆ affineHyperplaneSet (extendArr A α' a' i)}] :
    (affineNBCSet (arrRestrict (extendArr A α a) Y)
        (@Subtype.instLinearOrder _ (transferLinearOrder hA hle Y) _) j).card ≤
      (affineNBCSet (arrRestrict (extendArr A α' a') (transferFlat hA hle Y))
        (@Subtype.instLinearOrder _ (transferLinearOrder hA hle Y) _) j).card := by
  refine Finset.card_le_card_of_injOn (fun S ↦ S.map (restrictIndexEmb hA hle Y))
    (fun _ hS ↦ map_mem_affineNBCSet_transfer hA hle Y hS)
    (fun _ _ _ _ h ↦ Finset.map_injective _ h)

end RestrictNBC

/-! ### 2. Main uniform comparison theorem (Theorem 2.2) -/

section UniformComparisonTheorems

variable {F : Type*} [Field F] {d m : ℕ}

private lemma not_hasAmbientHyperplane_transfer {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (hnot : ¬ hasAmbientHyperplane (extendArr A α a)) :
    ¬ hasAmbientHyperplane (extendArr A α' a') := by
  intro hamp
  obtain ⟨k, hk⟩ := (hasAmbientHyperplane_def _).mp hamp
  refine Fin.lastCases (fun hlast ↦ ?_) (fun i hi ↦ ?_) k hk
  · have hα'0 : α' = 0 := by
      have hd : dotForm α' = 0 := by
        simpa [extendArr_last, hypPair_def] using congrArg Prod.fst hlast
      exact dotForm_eq_zero_iff.mp hd
    have ha'0 : a' = 0 := by simpa [extendArr_last, hypPair_def] using congrArg Prod.snd hlast
    have hα0 : α = 0 := by
      let T : AffineFlat A :=
        ⟨OrderDual.toDual (⋂ i ∈ (∅ : Finset (Fin m)), affineHyperplaneSet (A i)),
          mem_affineFlatFinset_iff.mpr ⟨⟨0, by simp⟩, ∅, by simp, rfl⟩⟩
      have htop_span : Submodule.span F (normalVec A '' (arrLocalize A T : Set (Fin m))) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨i, hi, rfl⟩
        have hsub : T.set ⊆ affineHyperplaneSet (A i) := mem_arrLocalize_iff.mp hi
        have huniv : ∀ x : Fin d → F, x ∈ T.set := fun _ ↦ by
          rw [AffineFlat.set_def]
          exact Set.mem_iInter₂.mpr fun _ h ↦ (Finset.notMem_empty _ h).elim
        have hlin0 : (A i).1 = 0 := LinearMap.ext fun x ↦ by
          have hx := mem_affineHyperplaneSet_iff.mp (hsub (huniv x))
          have h0 := mem_affineHyperplaneSet_iff.mp (hsub (huniv 0))
          rw [map_zero] at h0
          rw [LinearMap.zero_apply]
          exact hx.trans h0.symm
        exact dotForm_eq_zero_iff.mp ((dotForm_normalVec A i).trans hlin0)
      have hrk := lemma_3_1 hA hle T
      have hspan' : Submodule.span F ((normalVec A '' (arrLocalize A T : Set (Fin m))) ∪ {α'}) =
          ⊥ := by
        simp only [Submodule.span_union, htop_span, bot_sup_eq, hα'0,
          Submodule.span_singleton_eq_bot]
      have hspan : Submodule.span F ((normalVec A '' (arrLocalize A T : Set (Fin m))) ∪ {α}) =
          Submodule.span F ({α} : Set (Fin d → F)) := by
        rw [Submodule.span_union, htop_span, bot_sup_eq]
      rw [hspan, hspan', finrank_bot, Nat.le_zero] at hrk
      exact Submodule.span_singleton_eq_bot.mp (Submodule.finrank_eq_zero.mp hrk)
    have ha0 : a = 0 := by
      obtain ⟨v, hv0, _⟩ := exists_zeroFlat_mem_of_isEssentialArr hA ⊥
      have hne0 : (inducedAdjointArr A (Sum.inl ⟨v, hv0⟩)).1 ≠ 0 := by
        rw [inducedAdjointArr_inl, inducedAdjointZero_apply, hypPair_def, ne_eq,
          dotForm_eq_zero_iff]
        intro h0; have hl := congr_fun h0 (Fin.last d); simp at hl
      have hmem' : Fin.snoc α' a' ∈
          affineHyperplaneSet (inducedAdjointArr A (Sum.inl ⟨v, hv0⟩)) := by
        rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero]
        simp [hα'0, ha'0]
      have hmem := stratumFlat_set_subset_of_mem_of_ne_zero hne0 hmem'
        ((AffineFlat.le_iff.mp hle) (mem_stratumFlat_set _ _))
      rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero] at hmem
      simpa [hα0] using hmem.symm
    exact hnot ((hasAmbientHyperplane_def _).mpr
      ⟨Fin.last m, by simp [extendArr_last, hypPair_def, hα0, ha0]⟩)
  · exact hnot
      ((hasAmbientHyperplane_def _).mpr ⟨i.castSucc, by simpa [extendArr_castSucc] using hi⟩)

private lemma whitneyFirstUnsigned_eq_min {V ι : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] (B : ι → (V →ₗ[F] F) × F) (k : ℕ) :
    whitneyFirstUnsigned B k = whitneyFirstUnsigned B (min k (finrank F V)) := by
  rw [whitneyFirstUnsigned_def, whitneyFirstUnsigned_def]
  congr 2; omega

/-- Monotonicity of the doubly indexed Whitney polynomial coefficients:
`c_{ij}(A + H_{α, a}) ≤ c_{ij}(A + H_{α', a'})` for all `i j : ℕ`. -/
theorem whitneyCoeff_extendArr_le {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) (i j : ℕ) :
    whitneyCoeff (extendArr A α a) i j ≤ whitneyCoeff (extendArr A α' a') i j := by
  classical
  let A₁ := extendArr A α a
  let A₂ := extendArr A α' a'
  by_cases hamp₁ : hasAmbientHyperplane A₁
  · rw [whitneyCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hamp₁ h)]; exact Nat.zero_le _
  · have hamp₂ : ¬ hasAmbientHyperplane A₂ := not_hasAmbientHyperplane_transfer hA hle hamp₁
    rw [whitneyCoeff_def, whitneyCoeff_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hamp₁),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hamp₂)]
    refine Finset.sum_le_sum_of_injOn (transferFlat hA hle)
      (fun Y₁ hY₁ Y₂ hY₂ heq ↦ by
        by_contra hne
        exact lemma_4_3_part2 hA hle
          ((Finset.mem_filter.mp hY₁).2.trans (Finset.mem_filter.mp hY₂).2.symm) hne heq)
      (fun Y' hY' ↦ by
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [affineFlatDim_transferFlat]; exact (Finset.mem_filter.mp hY).2⟩)
      (fun Y hY ↦ ?_)
      (fun _ _ _ ↦ Nat.zero_le _)
    have hYdim : affineFlatDim Y = i := (Finset.mem_filter.mp hY).2
    have hY'dim : affineFlatDim (transferFlat hA hle Y) = i := by
      rw [affineFlatDim_transferFlat]; exact hYdim
    let j' := min j i
    have hj'i : j' ≤ i := Nat.min_le_right j i
    have hfr1 : finrank F (dirSubspace Y) = i := by
      rw [dirSubspace_def, ← affineFlatDim_def]; exact hYdim
    have hfr2 : finrank F (dirSubspace (transferFlat hA hle Y)) = i := by
      rw [dirSubspace_def, ← affineFlatDim_def]; exact hY'dim
    have hj'Y : j' ≤ finrank F (dirSubspace Y) := by omega
    have hj'Y' : j' ≤ finrank F (dirSubspace (transferFlat hA hle Y)) := by omega
    have h1 := whitneyFirstUnsigned_eq_min (arrRestrict A₁ Y) j
    have h2 := whitneyFirstUnsigned_eq_min (arrRestrict A₂ (transferFlat hA hle Y)) j
    rw [hfr1] at h1; rw [hfr2] at h2
    rw [h1, h2]
    let ord := transferLinearOrder hA hle Y
    let ordY := @Subtype.instLinearOrder _ ord
      (fun r ↦ ¬ Y.set ⊆ affineHyperplaneSet (A₁ r))
    let ordY' := @Subtype.instLinearOrder _ ord
      (fun r ↦ ¬ (transferFlat hA hle Y).set ⊆ affineHyperplaneSet (A₂ r))
    rw [affine_nbc_theorem (arrRestrict A₁ Y) ordY hj'Y,
      affine_nbc_theorem (arrRestrict A₂ (transferFlat hA hle Y)) ordY' hj'Y']
    exact lemma_4_5 hA hle Y j'

/-- Monotonicity of the unsigned Whitney numbers of the first kind:
`w_i^+(A + H_{α, a}) ≤ w_i^+(A + H_{α', a'})` for all `i : ℕ`. -/
theorem whitneyFirstUnsigned_extendArr_le {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) (i : ℕ) :
    whitneyFirstUnsigned (extendArr A α a) i ≤ whitneyFirstUnsigned (extendArr A α' a') i := by
  rw [whitneyFirstUnsigned_eq_whitneyCoeff_top, whitneyFirstUnsigned_eq_whitneyCoeff_top]
  exact whitneyCoeff_extendArr_le hA hle _ i

/-- Monotonicity of the face counts over `ℝ`:
`f_i(A + H_{α, a}) ≤ f_i(A + H_{α', a'})` for all `i : ℕ`. -/
theorem faceCount_extendArr_le {A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsEssentialArr A) {α α' : Fin d → ℝ} {a a' : ℝ}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) (i : ℕ) :
    faceCount (extendArr A α a) i ≤ faceCount (extendArr A α' a') i := by
  rw [faceCount_eq_sum_whitneyCoeff, faceCount_eq_sum_whitneyCoeff]
  exact Finset.sum_le_sum fun j _ ↦ whitneyCoeff_extendArr_le hA hle i j

/-- Monotonicity of the region counts over `ℝ`:
`r(A + H_{α, a}) ≤ r(A + H_{α', a'})`. -/
theorem regionCount_extendArr_le {A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsEssentialArr A) {α α' : Fin d → ℝ} {a a' : ℝ}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) :
    regionCount (extendArr A α a) ≤ regionCount (extendArr A α' a') := by
  rw [regionCount_def, regionCount_def]
  exact faceCount_extendArr_le hA hle _

/-- **Theorem 2.2** (`\label{comparison-1}`, lines 333–338 & 671–681): if `A` is essential and
`X_{(α, a)} ⊆ X_{(α', a')}` in `L(Ã)`, then `c_{ij}`, `w_i^+`, and `W_i` are order-preserving
from `A + H_{α, a}` to `A + H_{α', a'}`. -/
theorem comparison_1 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) :
    (∀ i j : ℕ, whitneyCoeff (extendArr A α a) i j ≤ whitneyCoeff (extendArr A α' a') i j) ∧
      (∀ i : ℕ, whitneyFirstUnsigned (extendArr A α a) i ≤
        whitneyFirstUnsigned (extendArr A α' a') i) ∧
      (∀ i : ℕ, whitneySecond (extendArr A α a) i ≤ whitneySecond (extendArr A α' a') i) :=
  ⟨whitneyCoeff_extendArr_le hA hle, whitneyFirstUnsigned_extendArr_le hA hle,
    whitneySecond_extendArr_le hA hle⟩

/-- Real specialization of **Theorem 2.2**: over `ℝ`, face counts `f_i`
and region counts `r` are also order-preserving from `A + H_{α, a}` to `A + H_{α', a'}`. -/
theorem comparison_1_real {A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hA : IsEssentialArr A)
    {α α' : Fin d → ℝ} {a a' : ℝ}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) :
    (∀ i : ℕ, faceCount (extendArr A α a) i ≤ faceCount (extendArr A α' a') i) ∧
      regionCount (extendArr A α a) ≤ regionCount (extendArr A α' a') :=
  ⟨faceCount_extendArr_le hA hle, regionCount_extendArr_le hA hle⟩

end UniformComparisonTheorems

/-! ### 3. Special uniform comparisons (Corollaries 4.6, 4.7, and 4.8) -/

section SpecialUniformComparisons

variable {F : Type*} [Field F] {d m : ℕ}

private lemma stratumFlat_le_of_forall_mem' {V ι : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] {A : ι → (V →ₗ[F] F) × F} {x y : V}
    (h : ∀ i : ι, (A i).1 ≠ 0 → x ∈ affineHyperplaneSet (A i) →
      y ∈ affineHyperplaneSet (A i)) :
    stratumFlat A x ≤ stratumFlat A y := by
  rw [le_stratumFlat_iff]
  obtain ⟨_, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp (stratumFlat A x).2
  have hxS : x ∈ ⋂ i ∈ S, affineHyperplaneSet (A i) := hSX.symm ▸ mem_stratumFlat_set A x
  rw [AffineFlat.set_def, ← hSX]
  exact Set.mem_iInter₂.mpr fun i hi ↦ h i (hS i hi) (Set.mem_iInter₂.mp hxS i hi)

private lemma stratumFlat_inducedAdjointArr_zero_le_of_adjointArr_le
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A) {α α' : Fin d → F}
    (hle : stratumFlat (adjointArr A) α' ≤ stratumFlat (adjointArr A) α) :
    stratumFlat (inducedAdjointArr A) (Fin.snoc α' 0) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α 0) := by
  have hz0 := zeroFlats_eq_singleton_zero hA hlin
  refine stratumFlat_le_of_forall_mem' fun k _ hmem ↦ ?_
  rcases k with v | L
  · have hv0 : v.1 = 0 := Finset.mem_singleton.mp (hz0 ▸ v.2)
    rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero]
    simp [hv0]
  · rw [inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne] at hmem ⊢
    have hL_ne : (adjointArr A L).1 ≠ 0 := by
      rw [adjointArr_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
      exact oneFlatGen_ne_zero A L
    have hmem' : α' ∈ affineHyperplaneSet (adjointArr A L) := by
      rw [adjointArr_apply, mem_affineHyperplaneSet_hypPair]
      simpa [mul_comm] using hmem
    have hmem'' := stratumFlat_set_subset_of_mem_of_ne_zero hL_ne hmem'
      ((AffineFlat.le_iff.mp hle) (mem_stratumFlat_set _ _))
    rw [adjointArr_apply, mem_affineHyperplaneSet_hypPair] at hmem''
    simpa [mul_comm] using hmem''

private lemma stratumFlat_inducedAdjointArr_le_zero_of_ne_zero
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A) (α : Fin d → F) {a : F} (ha : a ≠ 0) :
    stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α 0) := by
  have hz0 := zeroFlats_eq_singleton_zero hA hlin
  refine stratumFlat_le_of_forall_mem' fun k _ hmem ↦ ?_
  rcases k with v | L
  · have hv0 : v.1 = 0 := Finset.mem_singleton.mp (hz0 ▸ v.2)
    rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero] at hmem
    simp [hv0, eq_comm, ha] at hmem
  · rw [inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne] at hmem ⊢
    exact hmem

private lemma stratumFlat_inducedAdjointArr_le_of_adjointArr_le
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A) {α α' : Fin d → F}
    (hle : stratumFlat (adjointArr A) α' ≤ stratumFlat (adjointArr A) α)
    {a a' : F} (ha' : a' ≠ 0) :
    stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a) := by
  have hz0 := zeroFlats_eq_singleton_zero hA hlin
  refine stratumFlat_le_of_forall_mem' fun k _ hmem ↦ ?_
  rcases k with v | L
  · have hv0 : v.1 = 0 := Finset.mem_singleton.mp (hz0 ▸ v.2)
    rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero] at hmem
    simp [hv0, eq_comm, ha'] at hmem
  · rw [inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne] at hmem ⊢
    have hL_ne : (adjointArr A L).1 ≠ 0 := by
      rw [adjointArr_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
      exact oneFlatGen_ne_zero A L
    have hmem' : α' ∈ affineHyperplaneSet (adjointArr A L) := by
      rw [adjointArr_apply, mem_affineHyperplaneSet_hypPair]
      simpa [mul_comm] using hmem
    have hmem'' := stratumFlat_set_subset_of_mem_of_ne_zero hL_ne hmem'
      ((AffineFlat.le_iff.mp hle) (mem_stratumFlat_set _ _))
    rw [adjointArr_apply, mem_affineHyperplaneSet_hypPair] at hmem''
    simpa [mul_comm] using hmem''

private lemma stratumFlat_inducedAdjointArr_zero_le_of_barAdjointArr_le
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} {α α' : Fin d → F}
    (hle : stratumFlat (barAdjointArr A) α' ≤ stratumFlat (barAdjointArr A) α) :
    stratumFlat (inducedAdjointArr A) (Fin.snoc α' 0) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α 0) := by
  have hmem_bar_iff : ∀ (β : Fin d → F) (k : zeroFlats A ⊕ oneFlats A),
      Fin.snoc β 0 ∈ affineHyperplaneSet (inducedAdjointArr A k) ↔
        β ∈ affineHyperplaneSet (barAdjointArr A k) := by
    intro β k; rcases k with v | L
    · rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero,
        barAdjointArr_inl, mem_affineHyperplaneSet_hypPair]
    · rw [inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne,
        barAdjointArr_inr, adjointArr_apply, mem_affineHyperplaneSet_hypPair]
  refine stratumFlat_le_of_forall_mem' fun k _ hmem ↦ ?_
  rw [hmem_bar_iff α' k] at hmem
  rw [hmem_bar_iff α k]
  by_cases hk0 : (barAdjointArr A k).1 = 0
  · rw [mem_affineHyperplaneSet_iff, hk0, LinearMap.zero_apply] at hmem ⊢
    exact hmem
  · exact stratumFlat_set_subset_of_mem_of_ne_zero hk0 hmem
      ((AffineFlat.le_iff.mp hle) (mem_stratumFlat_set _ _))

/-- **Corollary 4.6** (`\label{comparison-2}`, lines 683–691): for an essential linear
arrangement `A`, if `X_α ⊆ X_{α'}` in `L(σA)`, then `c_{ij}`, `w_i^+`, and `W_i` are
order-preserving from `A + H_α` to `A + H_{α'}`. -/
theorem comparison_2 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A) {α α' : Fin d → F}
    (hle : stratumFlat (adjointArr A) α' ≤ stratumFlat (adjointArr A) α) :
    (∀ i j : ℕ, whitneyCoeff (extendArr A α 0) i j ≤ whitneyCoeff (extendArr A α' 0) i j) ∧
      (∀ i : ℕ, whitneyFirstUnsigned (extendArr A α 0) i ≤
        whitneyFirstUnsigned (extendArr A α' 0) i) ∧
      (∀ i : ℕ, whitneySecond (extendArr A α 0) i ≤ whitneySecond (extendArr A α' 0) i) :=
  comparison_1 hA (stratumFlat_inducedAdjointArr_zero_le_of_adjointArr_le hA hlin hle)

/-- Real specialization of **Corollary 4.6**: over `ℝ`, face counts `f_i`
and region counts `r` are also order-preserving from `A + H_α` to `A + H_{α'}`. -/
theorem comparison_2_real {A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A) {α α' : Fin d → ℝ}
    (hle : stratumFlat (adjointArr A) α' ≤ stratumFlat (adjointArr A) α) :
    (∀ i : ℕ, faceCount (extendArr A α 0) i ≤ faceCount (extendArr A α' 0) i) ∧
      regionCount (extendArr A α 0) ≤ regionCount (extendArr A α' 0) :=
  comparison_1_real hA (stratumFlat_inducedAdjointArr_zero_le_of_adjointArr_le hA hlin hle)

/-- **Corollary 4.7** (`\label{comparison-3}`, lines 693–698): for an essential linear
arrangement `A`, `X_α ⊆ X_{α'}` in `L(σA)`, and nonzero `a, a' ∈ F \ {0}`, `c_{ij}`, `w_i^+`,
and `W_i` satisfy `INV(A + H_α) ≤ INV(A + H_{α'})`, `INV(A + H_α) ≤ INV(A + H_{α, a})`, and
`INV(A + H_{α, a}) ≤ INV(A + H_{α', a'})`. -/
theorem comparison_3 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A) {α α' : Fin d → F}
    (hle : stratumFlat (adjointArr A) α' ≤ stratumFlat (adjointArr A) α)
    {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ((∀ i j : ℕ, whitneyCoeff (extendArr A α 0) i j ≤ whitneyCoeff (extendArr A α' 0) i j) ∧
      (∀ i : ℕ, whitneyFirstUnsigned (extendArr A α 0) i ≤
        whitneyFirstUnsigned (extendArr A α' 0) i) ∧
      (∀ i : ℕ, whitneySecond (extendArr A α 0) i ≤ whitneySecond (extendArr A α' 0) i)) ∧
    ((∀ i j : ℕ, whitneyCoeff (extendArr A α 0) i j ≤ whitneyCoeff (extendArr A α a) i j) ∧
      (∀ i : ℕ, whitneyFirstUnsigned (extendArr A α 0) i ≤
        whitneyFirstUnsigned (extendArr A α a) i) ∧
      (∀ i : ℕ, whitneySecond (extendArr A α 0) i ≤ whitneySecond (extendArr A α a) i)) ∧
    ((∀ i j : ℕ, whitneyCoeff (extendArr A α a) i j ≤ whitneyCoeff (extendArr A α' a') i j) ∧
      (∀ i : ℕ, whitneyFirstUnsigned (extendArr A α a) i ≤
        whitneyFirstUnsigned (extendArr A α' a') i) ∧
      (∀ i : ℕ, whitneySecond (extendArr A α a) i ≤ whitneySecond (extendArr A α' a') i)) :=
  ⟨comparison_2 hA hlin hle,
    comparison_1 hA (stratumFlat_inducedAdjointArr_le_zero_of_ne_zero hA hlin α ha),
    comparison_1 hA (stratumFlat_inducedAdjointArr_le_of_adjointArr_le hA hlin hle ha')⟩

/-- Real specialization of **Corollary 4.7**: over `ℝ`, face counts `f_i`
and region counts `r` satisfy all three comparison chains. -/
theorem comparison_3_real {A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A) {α α' : Fin d → ℝ}
    (hle : stratumFlat (adjointArr A) α' ≤ stratumFlat (adjointArr A) α)
    {a a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ((∀ i : ℕ, faceCount (extendArr A α 0) i ≤ faceCount (extendArr A α' 0) i) ∧
      regionCount (extendArr A α 0) ≤ regionCount (extendArr A α' 0)) ∧
    ((∀ i : ℕ, faceCount (extendArr A α 0) i ≤ faceCount (extendArr A α a) i) ∧
      regionCount (extendArr A α 0) ≤ regionCount (extendArr A α a)) ∧
    ((∀ i : ℕ, faceCount (extendArr A α a) i ≤ faceCount (extendArr A α' a') i) ∧
      regionCount (extendArr A α a) ≤ regionCount (extendArr A α' a')) :=
  ⟨comparison_2_real hA hlin hle,
    comparison_1_real hA (stratumFlat_inducedAdjointArr_le_zero_of_ne_zero hA hlin α ha),
    comparison_1_real hA (stratumFlat_inducedAdjointArr_le_of_adjointArr_le hA hlin hle ha')⟩

/-- **Corollary 4.8** (`\label{comparison-4}`, lines 699–704): for an essential arrangement `A`, if
`X_α ⊆ X_{α'}` in `L(Ā)`, then `c_{ij}`, `w_i^+`, and `W_i` are order-preserving from
`A + H_α` to `A + H_{α'}`. -/
theorem comparison_4 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F}
    (hle : stratumFlat (barAdjointArr A) α' ≤ stratumFlat (barAdjointArr A) α) :
    (∀ i j : ℕ, whitneyCoeff (extendArr A α 0) i j ≤ whitneyCoeff (extendArr A α' 0) i j) ∧
      (∀ i : ℕ, whitneyFirstUnsigned (extendArr A α 0) i ≤
        whitneyFirstUnsigned (extendArr A α' 0) i) ∧
      (∀ i : ℕ, whitneySecond (extendArr A α 0) i ≤ whitneySecond (extendArr A α' 0) i) :=
  comparison_1 hA (stratumFlat_inducedAdjointArr_zero_le_of_barAdjointArr_le hle)

/-- Real specialization of **Corollary 4.8**: over `ℝ`, face counts `f_i`
and region counts `r` are also order-preserving from `A + H_α` to `A + H_{α'}`. -/
theorem comparison_4_real {A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hA : IsEssentialArr A)
    {α α' : Fin d → ℝ}
    (hle : stratumFlat (barAdjointArr A) α' ≤ stratumFlat (barAdjointArr A) α) :
    (∀ i : ℕ, faceCount (extendArr A α 0) i ≤ faceCount (extendArr A α' 0) i) ∧
      regionCount (extendArr A α 0) ≤ regionCount (extendArr A α' 0) :=
  comparison_1_real hA (stratumFlat_inducedAdjointArr_zero_le_of_barAdjointArr_le hle)

end SpecialUniformComparisons

end Papers.arxiv_2308_09885
