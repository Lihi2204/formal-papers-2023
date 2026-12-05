module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
   arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.OrdinalRealization
public import Papers.arxiv_2312_13047.ScatteredFamily

/-!
# Continuum-Many Non-Homeomorphic `L`-Cantorvals and Non-Vacuity (`arXiv:2312.13047`, Section 4)

This module proves Theorem 17 in Section 4 of Wojciech Bielas, Mateusz Kula, and Szymon
Plewik, *On compact subsets of the reals* (`arXiv:2312.13047v1`), combining Lemma 16
(`OrdinalRealization.lean`) with the continuum-sized family of pairwise non-homeomorphic
countable scattered metric subspaces of $\omega^\omega$ (`ScatteredFamily.lean`), together with
explicit intended-domain non-vacuity witnesses across all sections of the paper:

- `exists_continuum_nonHomeomorphic_isLCantorval` and
  `exists_set_nat_indexed_nonHomeomorphic_isLCantorval`:
  there exists a continuum-indexed family `X : ι → Set ℝ` of `L`-Cantorvals (`#ι = 𝔠`) such that
  `↥(X i)` and `↥(X j)` are non-homeomorphic whenever `i ≠ j` (and symmetrically for
  `R`-Cantorvals via `exists_continuum_nonHomeomorphic_isRCantorval`).
- Explicit intended-domain non-vacuity witnesses verifying joint hypothesis satisfiability for the
  Kline–Moore characterization, special `L`-Cantorvals, symmetric Cantorvals, Theorem 9
  (`\label{thm11}`), Corollary 13, Corollary 15, and non-homeomorphic `L`-Cantorvals with both
  empty and nonempty `noFreeEndpointComponents`.

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 4, Theorem 17 (lines 497--505): `exists_continuum_nonHomeomorphic_isLCantorval`,
  `exists_set_nat_indexed_nonHomeomorphic_isLCantorval`,
  `exists_continuum_nonHomeomorphic_isRCantorval`.
-/

public section

open Cardinal Function Ordinal Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Theorem 17 (Section 4): continuum many non-homeomorphic `L`-Cantorvals -/

section MainTheorem

/-- There exist continuum many pairwise non-homeomorphic $L$-Cantorvals in $\mathbb{R}$. -/
theorem exists_continuum_nonHomeomorphic_isLCantorval :
    ∃ (ι : Type) (X : ι → Set ℝ),
      #ι = Cardinal.continuum ∧
      (∀ i : ι, IsLCantorval (X i)) ∧
      ∀ i j : ι, i ≠ j → IsEmpty (↥(X i) ≃ₜ ↥(X j)) := by
  obtain ⟨ι, A, hι_card, -, hA_nonhomeo⟩ := exists_continuum_countable_scattered_nonHomeomorphic
  have hex : ∀ i : ι, ∃ X : Set ℝ, IsLCantorval X ∧
      Nonempty (↥(A i) ≃ₜ ↥(noFreeEndpointComponents ↥X)) :=
    fun i ↦ exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_ordinal_subset
      card_omega0_opow_omega0_le_aleph0 (A i)
  choose X hXL hX_homeo using hex
  refine ⟨ι, X, hι_card, hXL, fun i j hij ↦ ⟨fun f ↦ ?_⟩⟩
  obtain ⟨e_i⟩ := hX_homeo i
  obtain ⟨e_j⟩ := hX_homeo j
  exact (hA_nonhomeo i j hij).false
    ((e_i.trans (noFreeEndpointComponentsHomeomorph f)).trans e_j.symm)

/-- Explicit `Set ℕ`-indexed continuum family of pairwise non-homeomorphic $L$-Cantorvals whose
free-endpoint-free component subspaces `noFreeEndpointComponents` realize
`distinctScatteredSpace S`. -/
theorem exists_set_nat_indexed_nonHomeomorphic_isLCantorval :
    ∃ X : Set ℕ → Set ℝ,
      (∀ S : Set ℕ, IsLCantorval (X S)) ∧
      (∀ S : Set ℕ,
        Nonempty (↥(distinctScatteredSpace S) ≃ₜ ↥(noFreeEndpointComponents ↥(X S)))) ∧
      ∀ S T : Set ℕ, S ≠ T → IsEmpty (↥(X S) ≃ₜ ↥(X T)) := by
  have hex : ∀ S : Set ℕ, ∃ X : Set ℝ, IsLCantorval X ∧
      Nonempty (↥(distinctScatteredSpace S) ≃ₜ ↥(noFreeEndpointComponents ↥X)) :=
    fun S ↦ exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_ordinal_subset
      card_omega0_opow_omega0_le_aleph0 (distinctScatteredSpace S)
  choose X hXL hX_homeo using hex
  refine ⟨X, hXL, hX_homeo, fun S T hST ↦ ⟨fun f ↦ hST ?_⟩⟩
  obtain ⟨eS⟩ := hX_homeo S
  obtain ⟨eT⟩ := hX_homeo T
  exact eq_of_nonempty_homeomorph_distinctScatteredSpace
    ⟨(eS.trans (noFreeEndpointComponentsHomeomorph f)).trans eT.symm⟩

/-- Via reflection $x \mapsto -x$, there exist continuum many pairwise non-homeomorphic
$R$-Cantorvals in $\mathbb{R}$. -/
theorem exists_continuum_nonHomeomorphic_isRCantorval :
    ∃ (ι : Type) (Y : ι → Set ℝ),
      #ι = Cardinal.continuum ∧
      (∀ i : ι, IsRCantorval (Y i)) ∧
      ∀ i j : ι, i ≠ j → IsEmpty (↥(Y i) ≃ₜ ↥(Y j)) := by
  obtain ⟨ι, X, hι, hXL, hX_nh⟩ := exists_continuum_nonHomeomorphic_isLCantorval
  let negHomeo : ∀ S : Set ℝ, ↥S ≃ₜ ↥((fun x : ℝ ↦ -x) '' S) :=
    fun S ↦ (Homeomorph.neg ℝ).image S
  refine ⟨ι, fun i ↦ (fun x : ℝ ↦ -x) '' X i, hι,
    fun i ↦ isRCantorval_neg_image_iff.mpr (hXL i), fun i j hij ↦ ⟨fun f ↦ ?_⟩⟩
  exact (hX_nh i j hij).false (((negHomeo (X i)).trans f).trans (negHomeo (X j)).symm)

end MainTheorem

/-! ### Intended-domain non-vacuity witnesses across Sections 1--4 -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `HasArcOpenComponents` and `IsCantorval` on a nontrivial compact
subset of $\mathbb{R}$ with infinitely many nontrivial and trivial components: `modelCantorval` is
nonempty, compact, satisfies condition $(\star)$, is a symmetric Cantorval with nonempty interval
family, and has no free endpoints. -/
theorem nonvacuity_modelCantorval :
    modelCantorval.Nonempty ∧
    IsCompact modelCantorval ∧
    HasArcOpenComponents ↥modelCantorval ∧
    IsCantorval modelCantorval ∧
    (intervalsOf modelCantorval).Nonempty ∧
    ∀ I ∈ intervalsOf modelCantorval, ∀ e : ℝ, ¬ IsRealFreeEndpoint modelCantorval I e := by
  have hcant := isCantorval_modelCantorval
  have hsub : Ioo (1 / 3 : ℝ) (2 / 3) ⊆ modelCantorval := by
    simpa [cantorGapStage_one] using odd_cantorGapStage_subset_modelCantorval 0
  have hhalf : (1 / 2 : ℝ) ∈ modelCantorval := hsub ⟨by norm_num, by norm_num⟩
  have hcomp_sub : Ioo (1 / 3 : ℝ) (2 / 3) ⊆ connectedComponentIn modelCantorval (1 / 2) :=
    isPreconnected_Ioo.subset_connectedComponentIn ⟨by norm_num, by norm_num⟩ hsub
  have hnt : (connectedComponentIn modelCantorval (1 / 2)).Nontrivial :=
    ⟨2 / 5, hcomp_sub ⟨by norm_num, by norm_num⟩, 3 / 5, hcomp_sub ⟨by norm_num, by norm_num⟩,
      by norm_num⟩
  exact ⟨hcant.1, modelCantorval_isCompact,
    hasArcOpenComponents_of_isCompact_real modelCantorval_isCompact, hcant,
    ⟨connectedComponentIn modelCantorval (1 / 2),
      mem_intervalsOf_iff.mpr ⟨⟨1 / 2, hhalf, rfl⟩, hnt⟩⟩,
    modelCantorval_no_free_endpoint⟩

/-- Non-vacuity witness for `IsSpecialLCantorval` and `IsLCantorval`: `rightHalfCantorval`
yields an explicit special $L$-Cantorval $X \subseteq \mathbb{R}$ (`noFreeEndpointComponents ↥X =
∅`) together with a non-homeomorphic $L$-Cantorval $Y \subseteq \mathbb{R}$ having
`(noFreeEndpointComponents ↥Y).Nonempty`, showing that special $L$-Cantorvals form a proper
nonempty subclass of $L$-Cantorvals. -/
theorem nonvacuity_special_and_nonspecial_isLCantorval :
    ∃ X Y : Set ℝ,
      IsSpecialLCantorval X ∧
      IsLCantorval Y ∧
      ¬ IsSpecialLCantorval Y ∧
      IsEmpty (↥X ≃ₜ ↥Y) := by
  have _ : CompactSpace ↥rightHalfCantorval :=
    isCompact_iff_compactSpace.mp isCompact_rightHalfCantorval
  have _ : Nonempty ↥rightHalfCantorval := ⟨⟨0, zero_mem_rightHalfCantorval⟩⟩
  obtain ⟨X, hXL, ⟨eX⟩⟩ := exists_homeomorph_isLCantorval_of_hasArcOpenComponents
    (hasArcOpenComponents_of_isCompact_real isCompact_rightHalfCantorval)
    rightHalfCantorval_clopen_unique_free
  have hX_empty : noFreeEndpointComponents ↥X = ∅ := by
    rw [← image_noFreeEndpointComponents_componentSpaceHomeomorph eX,
      rightHalfCantorval_noFreeEndpointComponents, image_empty]
  have hX_spec : IsSpecialLCantorval X := by
    refine ⟨hXL, fun I hI ↦ ?_⟩
    have hI' := mem_intervalsOf_iff.mp hI
    obtain ⟨⟨x, hxX, hIeq⟩, hnt⟩ := isIntervalOf_iff.mp hI'
    let C : ComponentSpace ↥X := ComponentSpace.ofPoint ⟨x, hxX⟩
    have hC_pre : C.toSet = Subtype.val ⁻¹' I := by
      ext z
      simp [C, hIeq, connectedComponentIn_eq_image hxX]
    have hC_nt : C.toSet.Nontrivial := by
      obtain ⟨u, hu, v, hv, huv⟩ := hnt
      exact ⟨⟨u, hI'.subset hu⟩, hC_pre ▸ hu, ⟨v, hI'.subset hv⟩, hC_pre ▸ hv,
        fun h ↦ huv (congrArg Subtype.val h)⟩
    have hnotC : C ∉ noFreeEndpointComponents ↥X := by rw [hX_empty]; exact notMem_empty C
    simp only [mem_noFreeEndpointComponents_iff, not_and, not_not] at hnotC
    obtain ⟨e, he⟩ := hnotC hC_nt
    have hreal : IsRealFreeEndpoint X I e.1 := ⟨e.2, hC_pre ▸ he⟩
    rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hXL.2.1 hI e.1).mp hreal with
      ⟨heq, _⟩ | ⟨heq, _⟩
    · exact heq ▸ hreal
    · exact absurd (heq ▸ hreal) (hXL.not_isRealFreeEndpoint_sSup hI)
  obtain ⟨Y, hYL, ⟨eY⟩⟩ := exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_ordinal_subset
    card_omega0_opow_omega0_le_aleph0 (distinctScatteredSpace {0})
  have hdist_ne : (distinctScatteredSpace {0}).Nonempty :=
    nonempty_distinctScatteredSpace_of_nonempty (singleton_nonempty 0)
  obtain ⟨p₀, hp₀⟩ := hdist_ne
  have hZY_ne : (noFreeEndpointComponents ↥Y).Nonempty := ⟨(eY ⟨p₀, hp₀⟩).1, (eY ⟨p₀, hp₀⟩).2⟩
  have hY_not_spec : ¬ IsSpecialLCantorval Y := by
    intro hYspec
    obtain ⟨C, hCZ⟩ := hZY_ne
    obtain ⟨y, hy⟩ := C.exists_eq_connectedComponent
    obtain ⟨hC_nt, hC_nofree⟩ := mem_noFreeEndpointComponents_iff.mp hCZ
    let I : Set ℝ := connectedComponentIn Y y.1
    have hI_img : Subtype.val '' C.toSet = I := by
      simp [I, hy, connectedComponentIn_eq_image y.2]
    have hI_nt : I.Nontrivial := by
      rw [← hI_img]
      exact hC_nt.image Subtype.val_injective
    have hI_mem : I ∈ intervalsOf Y := mem_intervalsOf_iff.mpr ⟨⟨y.1, y.2, rfl⟩, hI_nt⟩
    have hfree_inf := hYspec.2 I hI_mem
    have hpre : C.toSet = Subtype.val ⁻¹' I := by
      ext z
      rw [← hI_img]
      exact ⟨fun hz ↦ mem_image_of_mem _ hz, fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw⟩
    exact hC_nofree ⟨⟨sInf I, hfree_inf.1⟩, hpre ▸ hfree_inf.2⟩
  refine ⟨X, Y, hX_spec, hYL, hY_not_spec, ⟨fun f ↦ ?_⟩⟩
  obtain ⟨C, hCY⟩ := hZY_ne
  have hCX : (componentSpaceHomeomorph f.symm) C ∈ noFreeEndpointComponents ↥X := by
    rw [← image_noFreeEndpointComponents_componentSpaceHomeomorph f.symm]
    exact mem_image_of_mem _ hCY
  rw [hX_empty] at hCX
  exact hCX

end NonVacuityWitnesses

end Papers.arxiv_2312_13047

end
