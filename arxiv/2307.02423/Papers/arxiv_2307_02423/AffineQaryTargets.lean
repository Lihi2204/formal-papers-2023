module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Mizell, James Oxley, "Matroids
   Arising From Nested Sequences of Flats In Projective And Affine Geometries",
   arXiv:2307.02423, https://arxiv.org/abs/2307.02423, DOI: https://doi.org/10.37236/12183.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2307_02423.AffineGrid
public import PaperLib.Combinatorics.MatroidRelaxation.Whirl
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Excluded-Induced-Restriction Characterizations for Affine Targets (arXiv:2307.02423)

Formalization of Section 4.4 (`main.tex`, lines 92–99 and 477–523)
of Matthew Mizell and James Oxley (`arXiv:2307.02423`) under standard Lean axioms:
ternary rank-$3$ dichotomy (`ternaryAffGeom_rank_three_dichotomy`), ternary sublemmas
(`ternaryAffMinimalNonTarget_sublemma_case1` `\label{affineq3case1}`,
`ternaryAffMinimalNonTarget_sublemma_not_two_same_color` `\label{q32h}`), Theorem 1.4
(`not_ternaryAffMinimalNonTarget`, `ternaryAffTarget_iff` `\label{affinetargetq3}`), $q$-ary
($q \ge 4$) sublemmas and Theorem 1.5 (`qaryAffTarget_not_hasInducedRestriction`,
`qaryAffMinimalNonTarget_sublemma_mixed_Y` `\label{affinesame}`,
`qaryAffMinimalNonTarget_sublemma_not_two_green_two_red_Y` `\label{2green2red}`,
`qaryAffMinimalNonTarget_sublemma_not_unique_color_Y` `\label{affineq41h}`,
`not_qaryAffMinimalNonTarget`, `qaryAffTarget_iff` `\label{affinetargetsq4}`), and
$\mathrm{AG}(2,3)$ / $\mathrm{AG}(2,5)$ witnesses (`ternaryAffTarget_affGeom_three_witness`,
`qaryAffTarget_affGeom_three_witness`).

-/

public section

namespace Papers.arxiv_2307_02423

open Set Function Matroid

/-! ### 1. Shared Induced-Restriction, Rank, Line, and Minimal-Non-Target Helpers -/

section SharedHelpers

private lemma isFlatTarget_iso_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {S : Set α} (hS : IsFlatTarget M S) : IsFlatTarget N (e.image S) := by
  obtain ⟨k, F, hF, rfl⟩ := isFlatTarget_iff.mp hS
  have hiu (k : ℕ) : e.image (nestedUnion F k) = nestedUnion (fun i ↦ e.image (F i)) k := by
    induction k with | zero => simp [e.image_empty] | succ _ ih =>
      rw [nestedUnion_succ, nestedUnion_succ]; split_ifs <;> simp [ih]
  exact isFlatTarget_iff.mpr ⟨k, fun i ↦ e.image (F i), isNestedFlatSeq_iff.mpr
    ⟨by simp [hF.zero_eq], by simp [hF.last_eq], fun _ _ h1 h2 ↦ e.image_mono (hF.mono h1 h2),
    fun _ hi ↦ (e.isFlat_image_iff (hF.subset_ground hi)).mpr (hF.isFlat hi)⟩, hiu k⟩
private lemma iso_isMinimalNonTarget_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {A : Set α} (hmin : IsMinimalNonTarget M A) :
    IsMinimalNonTarget N (e.image A) := by
  refine isMinimalNonTarget_iff.mpr ⟨e.image_subset_ground A, fun ht ↦ hmin.not_isFlatTarget <|
    by simpa [e.symm_image_image hmin.subset_ground] using isFlatTarget_iso_image e.symm ht,
    fun K hK hKs ↦ ?_⟩
  let K₀ := e.symm.image K
  have hK₀E := e.symm.image_subset_ground K; have heK₀ := e.image_symm_image hK.subset_ground
  have himg : (e.restrict hK₀E).image (A ∩ K₀) = e.image (A ∩ K₀) := by
    ext y; simp only [Iso.image_def]; constructor <;> rintro ⟨_, ⟨⟨x, _⟩, hA, rfl⟩, rfl⟩ <;>
      exact ⟨_, ⟨⟨x, by first | exact hK₀E ‹_› | exact hA.2⟩, hA, rfl⟩, rfl⟩
  have ht₁ := isFlatTarget_iso_image (e.restrict hK₀E) (hmin.inter_flat ((e.symm.isFlat_image_iff
    hK.subset_ground).mpr hK) (hK₀E.ssubset_of_ne fun hEq ↦ hKs.ne (heK₀ ▸ hEq ▸ e.image_ground)))
  rwa [himg, e.image_inter, heK₀] at ht₁
private lemma exists_minimalNonTarget_affGeom_of_not_isFlatTarget {K : Type*} [Field K] {r : ℕ}
    {G : Set (Fin (r - 1) → K)} (hnot : ¬ IsFlatTarget (affGeom K r) G) :
    ∃ (d : ℕ) (G' R' : Set (Fin (d - 1) → K)), TwoColoring (affGeom K d) G' R' ∧
      IsMinimalNonTarget (affGeom K d) G' ∧
      ((affGeom K r) ↾ G).HasInducedRestriction ((affGeom K d) ↾ G') := by
  let M := affGeom K r
  have hrec : ∀ n {F}, M.IsFlat F → ¬ IsFlatTarget (M ↾ F) (G ∩ F) → M.rk F = n →
      ∃ L, M.IsFlat L ∧ IsMinimalNonTarget (M ↾ L) (G ∩ L) := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
      intro F hF hnF hrk; by_cases hmin : IsMinimalNonTarget (M ↾ F) (G ∩ F)
      · exact ⟨F, hF, hmin⟩
      rw [isMinimalNonTarget_iff] at hmin; push Not at hmin
      obtain ⟨L, hLF, hLss, hnL⟩ := hmin (restrict_ground_eq.symm ▸ inter_subset_right) hnF
      rw [restrict_ground_eq] at hLss; have hL := hF.of_isFlat_restrict hLF
      rw [restrict_restrict_eq _ hLss.subset, inter_assoc,
        inter_eq_self_of_subset_right hLss.subset] at hnL
      obtain ⟨e, heF, heL⟩ := exists_of_ssubset hLss
      have hlt := lt_of_le_of_ne (M.rk_mono (subset_insert e L)) fun hEq ↦ heL <| hL.closure ▸
        (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set L) (hF.subset_ground heF)).mpr hEq.symm
      exact ih (M.rk L) (hrk ▸ hlt.trans_le (M.rk_mono (insert_subset heF hLss.subset)))
        hL hnL rfl
  obtain ⟨F, hF, hminF⟩ := hrec (M.rk M.E) M.ground_isFlat
    (by rwa [restrict_ground_eq_self, affGeom_ground, inter_univ]) rfl
  have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hminF.not_isFlatTarget <| by
    have := (restrict_isRestriction M F hF.subset_ground).loopless
    rw [show G ∩ F = ∅ by simp [h0]]; exact isFlatTarget_empty_of_loopless _
  let e := affGeomRestrictIso hF hFne
  refine ⟨_, _, _, TwoColoring.of_compl_left (M := affGeom K _) (subset_univ _),
    iso_isMinimalNonTarget_image e hminF, hasInducedRestriction_iff.mpr ⟨G ∩ F,
      hF.restrict_inter (subset_univ G), ⟨by rw [restrict_restrict_eq _ inter_subset_left,
        ← restrict_restrict_eq _ inter_subset_right]; exact e.restrict (by simp)⟩⟩⟩
private lemma twoColoring_iso_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {G R : Set α} (hc : TwoColoring M G R) :
    TwoColoring N (e.image G) (e.image R) := twoColoring_iff.mpr
  ⟨by rw [← e.image_union, hc.union_eq, e.image_ground],
   by rw [Set.disjoint_iff_inter_eq_empty, ← e.image_inter, hc.disjoint.inter_eq, e.image_empty]⟩
private lemma exists_affGeom_restriction_of_hasInducedRestriction {K : Type*} [Field K]
    [Fintype K] {β : Type*} {r d : ℕ} (hq : 3 ≤ Fintype.card K) {G R : Set (Fin (r - 1) → K)}
    {N : Matroid β} (hc : TwoColoring (affGeom K r) G R) (hG : IsFlatTarget (affGeom K r) G)
    (hN : N.rank = d) (hd : 1 ≤ d) (hIR : ((affGeom K r) ↾ G).HasInducedRestriction N) :
    ∃ G' R' : Set (Fin (d - 1) → K), TwoColoring (affGeom K d) G' R' ∧
      ((affGeom K d) ↾ G').IsIso N ∧ (affGeom K d).rk R' < d := by
  let M := affGeom K r; obtain ⟨F, hF, ⟨eN⟩⟩ := (hasInducedRestriction_restrict_iff
    (subset_univ G)).mp hIR
  let F' := M.closure (G ∩ F); have hF' := M.isFlat_closure (G ∩ F)
  have hGF' : G ∩ F' = G ∩ F := Subset.antisymm (inter_subset_inter_right G
    ((M.closure_subset_closure inter_subset_right).trans hF.closure.subset))
    fun _ hx ↦ ⟨hx.1, M.subset_closure _ (subset_univ _) hx⟩
  have hrkGF' : M.rk (G ∩ F') = d := by
    have h1 := eN.rank_eq.trans hN
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl, ← hGF'] at h1
  have hrkF' : M.rk F' = d := (M.rk_closure_eq _).trans (hGF' ▸ hrkGF')
  have hF'ne : F'.Nonempty := affGeom_rk_pos_iff_nonempty.mp (hrkF'.symm ▸ hd)
  have hrkRF'_lt : M.rk (R ∩ F') < d := lt_of_le_of_ne ((M.rk_mono inter_subset_right).trans
    hrkF'.le) fun hEq ↦ (qaryAffRestrictTarget_fullRank_dichotomy hq hc hF' hF'ne
    (hG.inter_flat hF')).elim (·.2 (isRedFlat_iff.mpr ⟨hF', hEq.trans hrkF'.symm⟩))
    (·.2 (isGreenFlat_iff.mpr ⟨hF', hrkGF'.trans hrkF'.symm⟩))
  let eF := (affGeomRestrictIso hF' hF'ne).trans
    (by rw [hrkF']; exact Iso.refl _ : (affGeom K (M.rk F')).Iso (affGeom K d))
  have hsub {C : Set _} : C ∩ F' ⊆ (M ↾ F').E := restrict_ground_eq.symm ▸ inter_subset_right
  refine ⟨_, _, twoColoring_iso_image eF (hc.restrict_flat (subset_univ F')), IsIso.trans
    ⟨(restrict_restrict_eq _ inter_subset_right ▸ eF.restrict hsub).symm⟩ ⟨hGF'.symm ▸ eN⟩,
    by rwa [(eF.rk_image hsub).trans (restrict_rk_eq M inter_subset_right)]⟩
private lemma affGeom_line_ncard {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {L : Set (Fin (r - 1) → K)} (hL : (affGeom K r).IsFlat L) (hrkL : (affGeom K r).rk L = 2) :
    L.ncard = Fintype.card K := by
  obtain ⟨S, rfl⟩ := affGeomMatroid_isFlat_iff.mp hL
  have hSne : (S : Set (Fin (r - 1) → K)).Nonempty := affGeom_rk_pos_iff_nonempty.mp (by omega)
  have := affGeomMatroid_rk_affineSubspace hSne; change (affGeom K r).rk (S : Set _) = _ at this
  rw [affGeomMatroid_ncard_affineSubspace hSne, show Module.finrank K S.direction = 1 by omega,
    pow_one]
private lemma affGeom_rk_pair {K : Type*} [DivisionRing K] {r : ℕ} {x y : Fin (r - 1) → K}
    (hxy : x ≠ y) : (affGeom K r).rk {x, y} = 2 := by
  rw [((affGeom K r).indep_of_encard_le_two (subset_univ _) (encard_pair hxy).le).rk_eq_ncard,
    ncard_pair hxy]
private lemma affGeom_rk_triple_of_notMem_flat {K : Type*} [Field K] {r : ℕ}
    {F : Set (Fin (r - 1) → K)} (hF : (affGeom K r).IsFlat F) {a b c : Fin (r - 1) → K}
    (haF : a ∈ F) (hbF : b ∈ F) (hab : a ≠ b) (hcF : c ∉ F) : (affGeom K r).rk {a, b, c} = 3 := by
  have hne : (affGeom K r).rk (insert c {a, b}) ≠ (affGeom K r).rk {a, b} := fun hEq ↦ hcF
    (((affGeom K r).closure_subset_closure (pair_subset haF hbF)).trans hF.closure.subset
      (((affGeom K r).mem_closure_iff_rk_insert_eq ((affGeom K r).isRkFinite_set _)
        (mem_univ c)).mpr hEq))
  rw [show ({a, b, c} : Set _) = insert c {a, b} by ext; simp [or_comm, or_left_comm]]
  have := (affGeom K r).rk_mono (subset_insert c {a, b}); have := ncard_insert_le c {a, b}
  have := affGeom_rk_pair hab (K := K) (r := r); have := ncard_pair hab
  have := (affGeom K r).rk_le_ncard (((finite_singleton b).insert a).insert c); omega
private lemma isGreenFlat_of_subflat_mem_sdiff {α : Type*} {M : Matroid α} [RankFinite M]
    {C A B : Set α} (hB : M.IsFlat B) (hGr : IsGreenFlat M C A) (hAB : A ⊆ B)
    (hrkAB : M.rk A + 1 = M.rk B) {x : α} (hxC : x ∈ C) (hxB : x ∈ B) (hxA : x ∉ A) :
    IsGreenFlat M C B := by
  have hne : M.rk (insert x (C ∩ A)) ≠ M.rk (C ∩ A) := fun hEq ↦ hxA (hGr.isFlat.closure ▸
    M.closure_subset_closure inter_subset_right ((M.mem_closure_iff_rk_insert_eq
      (M.isRkFinite_set _) (hB.subset_ground hxB)).mpr hEq))
  have := lt_of_le_of_ne (M.rk_mono (subset_insert x _)) hne.symm; have := hGr.rk_inter_eq
  have := M.rk_mono (insert_subset (⟨hxC, hxB⟩ : x ∈ C ∩ B) (inter_subset_inter_right C hAB))
  have := M.rk_mono (inter_subset_right (s := C) (t := B))
  exact isGreenFlat_iff.mpr ⟨hB, by omega⟩
private lemma indep_ground_eq_unifOn {α : Type*} (M : Matroid α) [RankFinite M]
    (h : M.Indep M.E) : M = unifOn M.E M.rank := ext_indep rfl fun I hIE ↦ by
  rw [unifOn_indep_iff, and_iff_right hIE]; exact ⟨fun hI ↦ hI.eRk_eq_encard ▸
    (M.eRk_le_eRank I).trans (by rw [← M.cast_rank_eq]), fun _ ↦ h.subset hIE⟩
private lemma unifOn_isIso_unif {α : Type*} {E : Set α} (hE : E.Finite) (k : ℕ) :
    (unifOn E k).IsIso (unif k E.ncard) := by
  let f : (unifOn E k).E ≃ (unif k E.ncard).E := (Equiv.subtypeEquivRight fun _ ↦ by
    rw [unifOn_ground]).trans ((@Fintype.equivFinOfCardEq _ hE.fintype E.ncard
      (by rw [@Fintype.card_eq_nat_card _ hE.fintype]; rfl)).trans (Equiv.Set.univ _).symm)
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hIE : Subtype.val '' I ⊆ E := fun _ ⟨x, _, hx⟩ ↦ hx ▸ (unifOn_ground E k).subset x.2
  rw [unifOn_indep_iff, unif_indep_iff, and_iff_right hIE, Subtype.val_injective.encard_image I,
    Subtype.val_injective.encard_image (f '' I), f.injective.encard_image I]
private lemma affGeom_rk_two_isIso_unif {K : Type*} [Field K] {r : ℕ}
    {S : Set (Fin (r - 1) → K)} (hS : S.Finite) (hrk : (affGeom K r).rk S = 2) :
    ((affGeom K r) ↾ S).IsIso (unif 2 S.ncard) := by
  have hunif : (affGeom K r) ↾ S = unifOn S 2 := ext_indep restrict_ground_eq fun I hIE ↦ by
    rw [restrict_ground_eq] at hIE; rw [unifOn_indep_iff, and_iff_right hIE]
    refine ⟨fun hI ↦ ?_, fun hle ↦ restrict_indep_iff.mpr
      ⟨(affGeom K r).indep_of_encard_le_two (subset_univ _) hle, hIE⟩⟩
    exact (restrict_indep_iff.mp hI).1.eRk_eq_encard ▸ ((affGeom K r).eRk_mono hIE).trans
      (by rw [← Matroid.cast_rk_eq ((affGeom K r).isRkFinite_set S), hrk])
  exact hunif ▸ unifOn_isIso_unif hS 2
private lemma univ_fin_ncard (n : ℕ) : (Set.univ : Set (Fin n)).ncard = n := by
  rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
private lemma affGeom_hyperplane_rk {K : Type*} [DivisionRing K] {r : ℕ} (hr : 1 ≤ r)
    {H : Set (Fin (r - 1) → K)} (hH : (affGeom K r).IsHyperplane H) :
    (affGeom K r).rk H + 1 = r :=
  (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2.trans (affGeom_rank K hr)
private lemma affGeom_hyperplane_nonempty {K : Type*} [DivisionRing K] {r : ℕ} (hr : 2 ≤ r)
    {H : Set (Fin (r - 1) → K)} (hH : (affGeom K r).IsHyperplane H) : H.Nonempty :=
  affGeom_rk_pos_iff_nonempty.mp (by have := affGeom_hyperplane_rk (by omega) hH; omega)
private lemma part_notMem {K : Type*} [Field K] {r : ℕ} {X : Set (Set (Fin (r - 1) → K))}
    (hX : IsHyperplanePartition K r X) {A B : Set (Fin (r - 1) → K)} (hA : A ∈ X) (hB : B ∈ X)
    (hne : A ≠ B) {p : Fin (r - 1) → K} (hpA : p ∈ A) : p ∉ B :=
  disjoint_left.mp (hX.disjoint_of_ne hA hB hne) hpA
private lemma twoColoring_inter_ncard_add {K : Type*} [DivisionRing K] [Finite K] {r : ℕ}
    {G R L : Set (Fin (r - 1) → K)} (hc : TwoColoring (affGeom K r) G R) :
    (G ∩ L).ncard + (R ∩ L).ncard = L.ncard := by
  rw [← ncard_union_eq (hc.disjoint.mono inter_subset_left inter_subset_left) (toFinite _)
    (toFinite _), ← union_inter_distrib_right, hc.union_eq, affGeom_ground, univ_inter]

section
variable {K : Type*} [Field K] [Fintype K] {r : ℕ} {G R : Set (Fin (r - 1) → K)}

private lemma twoColoring_ncard_add (hc : TwoColoring (affGeom K r) G R) :
    G.ncard + R.ncard = Fintype.card K ^ (r - 1) := by
  rw [← ncard_union_eq hc.disjoint (toFinite _) (toFinite _), hc.union_eq, affGeom_def,
    affGeomMatroid_ncard_ground, Module.finrank_fin_fun]
private lemma twoColoring_line_no_unif_two {L : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hno : ∀ m, 2 ≤ m → m + 2 ≤ Fintype.card K →
      ¬ ((affGeom K r) ↾ G).HasInducedRestriction (unif 2 m)) (hL : (affGeom K r).IsFlat L)
    (hrkL : (affGeom K r).rk L = 2) (hG2 : 2 ≤ (G ∩ L).ncard) (hR2 : 2 ≤ (R ∩ L).ncard) :
    False := by
  have hLc := affGeom_line_ncard hL hrkL; have hadd := twoColoring_inter_ncard_add (L := L) hc
  obtain ⟨g₁, hg1, g₂, hg2, hg12⟩ := (one_lt_ncard (toFinite (G ∩ L))).mp (by omega)
  have hrkGL : (affGeom K r).rk (G ∩ L) = 2 := le_antisymm (hrkL ▸ (affGeom K r).rk_mono
    inter_subset_right) (affGeom_rk_pair hg12 ▸ (affGeom K r).rk_mono (pair_subset hg1 hg2))
  exact hno (G ∩ L).ncard hG2 (by omega) ((hasInducedRestriction_restrict_iff
    (subset_univ G)).mpr ⟨L, hL, affGeom_rk_two_isIso_unif (toFinite _) hrkGL⟩)
private lemma not_two_green_two_red_closure_pair (hc : TwoColoring (affGeom K r) G R)
    (hno : ∀ m, 2 ≤ m → m + 2 ≤ Fintype.card K →
      ¬ ((affGeom K r) ↾ G).HasInducedRestriction (unif 2 m))
    (x y : Fin (r - 1) → K) {g₁ g₂ r₁ r₂ : Fin (r - 1) → K} (hxy : x ≠ y) (hg1G : g₁ ∈ G)
    (hg1L : g₁ ∈ (affGeom K r).closure {x, y}) (hg2G : g₂ ∈ G)
    (hg2L : g₂ ∈ (affGeom K r).closure {x, y}) (hg12 : g₁ ≠ g₂) (hr1R : r₁ ∈ R)
    (hr1L : r₁ ∈ (affGeom K r).closure {x, y}) (hr2R : r₂ ∈ R)
    (hr2L : r₂ ∈ (affGeom K r).closure {x, y}) (hr12 : r₁ ≠ r₂) : False :=
  twoColoring_line_no_unif_two hc hno ((affGeom K r).isFlat_closure _)
    (((affGeom K r).rk_closure_eq _).trans (affGeom_rk_pair hxy))
    (ncard_pair hg12 ▸ ncard_le_ncard (pair_subset (⟨hg1G, hg1L⟩ : g₁ ∈ G ∩ _) ⟨hg2G, hg2L⟩)
      (toFinite _)) (ncard_pair hr12 ▸ ncard_le_ncard
      (pair_subset (⟨hr1R, hr1L⟩ : r₁ ∈ R ∩ _) ⟨hr2R, hr2L⟩) (toFinite _))
private lemma twoColoring_compl_no_unif_two (hc : TwoColoring (affGeom K r) G R)
    (hno : ∀ m, 2 ≤ m → m + 2 ≤ Fintype.card K →
      ¬ ((affGeom K r) ↾ G).HasInducedRestriction (unif 2 m)) :
    ∀ m, 2 ≤ m → m + 2 ≤ Fintype.card K →
      ¬ ((affGeom K r) ↾ R).HasInducedRestriction (unif 2 m) := fun m hm2 hmq hIR ↦ by
  obtain ⟨F, hF, ⟨eU⟩⟩ := (hasInducedRestriction_restrict_iff (subset_univ R)).mp hIR
  let L := (affGeom K r).closure (R ∩ F)
  have hRL : R ∩ L = R ∩ F := Subset.antisymm (inter_subset_inter_right R
    (((affGeom K r).closure_subset_closure inter_subset_right).trans hF.closure.subset))
    fun _ hx ↦ ⟨hx.1, (affGeom K r).subset_closure _ (subset_univ _) hx⟩
  have hrkL : (affGeom K r).rk L = 2 := ((affGeom K r).rk_closure_eq _).trans <| by
    have h1 := eU.rank_eq.trans ((unif_rank_eq 2 m).trans (Nat.min_eq_right hm2))
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (affGeom K r) Subset.rfl] at h1
  have hRLc := (eU.ncard_image Subset.rfl).symm
  rw [eU.image_ground, restrict_ground_eq, unif_ground, univ_fin_ncard, ← hRL] at hRLc
  have hLc := affGeom_line_ncard (L := L) ((affGeom K r).isFlat_closure _) hrkL
  have hadd := twoColoring_inter_ncard_add (L := L) hc
  exact twoColoring_line_no_unif_two (L := L) hc hno ((affGeom K r).isFlat_closure _) hrkL
    (by omega) (by omega)

section
variable (hq : 3 ≤ Fintype.card K) (hc : TwoColoring (affGeom K r) G R)
  (hG : IsMinimalNonTarget (affGeom K r) G)
include hq hc hG

private lemma minNonTarget_hyperplane_dich (hr2 : 2 ≤ r) {H : Set (Fin (r - 1) → K)}
    (hH : (affGeom K r).IsHyperplane H) :
    (IsGreenFlat (affGeom K r) G H ∧ ¬ IsRedFlat (affGeom K r) R H) ∨
      (IsRedFlat (affGeom K r) R H ∧ ¬ IsGreenFlat (affGeom K r) G H) :=
  qaryAffRestrictTarget_fullRank_dichotomy hq hc hH.isFlat (affGeom_hyperplane_nonempty hr2 hH)
    (hG.inter_flat hH.isFlat hH.ssubset_ground)
private lemma minNonTarget_hyperplane_red_of_not_green (hr2 : 2 ≤ r) {H : Set (Fin (r - 1) → K)}
    (hH : (affGeom K r).IsHyperplane H) (hng : ¬ IsGreenFlat (affGeom K r) G H) :
    IsRedFlat (affGeom K r) R H :=
  (Or.resolve_left (minNonTarget_hyperplane_dich hq hc hG hr2 hH) fun h ↦ hng h.1).1
private lemma partition_green_red_split {Y : Set (Set (Fin (r - 1) → K))}
    (hY : IsHyperplanePartition K r Y) : {H ∈ Y | IsGreenFlat (affGeom K r) G H}.ncard +
      {H ∈ Y | IsRedFlat (affGeom K r) R H}.ncard = Fintype.card K := by
  classical
  have hd H (hH : H ∈ Y) := minNonTarget_hyperplane_dich hq hc hG hY.two_le_r (hY.isHyperplane hH)
  have hdisj : Disjoint {H ∈ Y | IsGreenFlat (affGeom K r) G H}
      {H ∈ Y | IsRedFlat (affGeom K r) R H} := Set.disjoint_left.mpr fun H h1 h2 ↦
    (hd H h1.1).elim (·.2 h2.2) (·.2 h1.2)
  rw [← ncard_union_eq hdisj (toFinite _) (toFinite _), show
    {H ∈ Y | IsGreenFlat (affGeom K r) G H} ∪ {H ∈ Y | IsRedFlat (affGeom K r) R H} = Y from
    Subset.antisymm (union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)) fun H hHY ↦
      (hd H hHY).elim (fun h ↦ .inl ⟨hHY, h.1⟩) (fun h ↦ .inr ⟨hHY, h.1⟩), hY.ncard_eq]
section
variable {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
  (hY : IsHyperplanePartition K r Y) (hXY : Disjoint X Y)
include hX hY hXY
private lemma minNonTarget_cell_dich {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X)
    (hH₂ : H₂ ∈ Y) :
    (IsGreenFlat (affGeom K r) G (H₁ ∩ H₂) ∧ ¬ IsRedFlat (affGeom K r) R (H₁ ∩ H₂)) ∨
      (IsRedFlat (affGeom K r) R (H₁ ∩ H₂) ∧ ¬ IsGreenFlat (affGeom K r) G (H₁ ∩ H₂)) :=
  let ⟨hne, hfl, _⟩ := hX.cell_nonempty_and_rk hY hXY hH₁ hH₂
  qaryAffRestrictTarget_fullRank_dichotomy hq hc hfl hne
    (hG.inter_flat hfl (inter_subset_left.trans_ssubset (hX.isHyperplane hH₁).ssubset_ground))
private lemma minNonTarget_cell_sdiff_right_red {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X)
    (hH₂ : H₂ ∈ Y) (hH₂_rd : IsRedFlat (affGeom K r) R H₂)
    (hgr : IsGreenFlat (affGeom K r) G (H₁ ∩ H₂)) : H₂ \ H₁ ⊆ R := fun _ ⟨hp2, hp1⟩ ↦ by
  have := hX.three_le_r_of_disjoint hY hXY; have := affGeom_hyperplane_rk (by omega)
    (hY.isHyperplane hH₂); have := (hX.cell_nonempty_and_rk hY hXY hH₁ hH₂).2.2
  exact qaryAffRestrictTarget_sdiff_subset_red_of_isGreenFlat hq hc
    (hG.inter_flat (hY.isHyperplane hH₂).isFlat (hY.isHyperplane hH₂).ssubset_ground)
    hH₂_rd hgr inter_subset_right (by omega) ⟨hp2, fun hm ↦ hp1 hm.1⟩
private lemma minNonTarget_cell_sdiff_right_green {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X)
    (hH₂ : H₂ ∈ Y) (hH₂_gr : IsGreenFlat (affGeom K r) G H₂)
    (hrd : IsRedFlat (affGeom K r) R (H₁ ∩ H₂)) : H₂ \ H₁ ⊆ G :=
  minNonTarget_cell_sdiff_right_red hq hc.symm (hc.isMinimalNonTarget_affGeom_iff.mp hG) hX hY
    hXY hH₁ hH₂ (isRedFlat_iff_isGreenFlat.mpr hH₂_gr) (isRedFlat_iff_isGreenFlat.mp hrd)
private lemma minNonTarget_cell_sdiff_left_red {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X)
    (hH₂ : H₂ ∈ Y) (hH₁_rd : IsRedFlat (affGeom K r) R H₁)
    (hgr : IsGreenFlat (affGeom K r) G (H₁ ∩ H₂)) : H₁ \ H₂ ⊆ R :=
  minNonTarget_cell_sdiff_right_red hq hc hG hY hX hXY.symm hH₂ hH₁ hH₁_rd
    (inter_comm H₁ H₂ ▸ hgr)
private lemma minNonTarget_cell_green_of_red_adj {H₁ H₂ H₂' : Set (Fin (r - 1) → K)}
    (hH₁ : H₁ ∈ X) (hH₂ : H₂ ∈ Y) (hH₂' : H₂' ∈ Y) (hne : H₂ ≠ H₂')
    (hH₁_gr : IsGreenFlat (affGeom K r) G H₁) (hred' : IsRedFlat (affGeom K r) R (H₁ ∩ H₂')) :
    IsGreenFlat (affGeom K r) G (H₁ ∩ H₂) :=
  (Or.resolve_right (minNonTarget_cell_dich hq hc hG hX hY hXY hH₁ hH₂) fun ⟨hr, _⟩ ↦ by
    have := hX.three_le_r_of_disjoint hY hXY; have := (hX.cell_nonempty_and_rk hY hXY hH₁ hH₂).2.2
    have := affGeom_hyperplane_rk (by omega) (hX.isHyperplane hH₁)
    exact qaryAffRestrictTarget_not_both_isRedFlat_of_isGreenFlat hq hc
      (hG.inter_flat (hX.isHyperplane hH₁).isFlat (hX.isHyperplane hH₁).ssubset_ground)
      hH₁_gr inter_subset_left inter_subset_left
      ((hY.disjoint_of_ne hH₂ hH₂' hne).mono inter_subset_right inter_subset_right)
      (hX.cell_nonempty_and_rk hY hXY hH₁ hH₂').1 (by omega) hr hred').1
private lemma minNonTarget_cell_red_of_green_adj {H₁ H₂ H₂' : Set (Fin (r - 1) → K)}
    (hH₁ : H₁ ∈ X) (hH₂ : H₂ ∈ Y) (hH₂' : H₂' ∈ Y) (hne : H₂ ≠ H₂')
    (hH₁_rd : IsRedFlat (affGeom K r) R H₁) (hgr' : IsGreenFlat (affGeom K r) G (H₁ ∩ H₂')) :
    IsRedFlat (affGeom K r) R (H₁ ∩ H₂) :=
  isRedFlat_iff_isGreenFlat.mpr (minNonTarget_cell_green_of_red_adj hq hc.symm
    (hc.isMinimalNonTarget_affGeom_iff.mp hG) hX hY hXY hH₁ hH₂ hH₂' hne
    (isRedFlat_iff_isGreenFlat.mp hH₁_rd) (isRedFlat_iff_isGreenFlat.mpr hgr'))
end
end
end

private lemma line_inter_sdiff_mem_of_not_mem {α : Type*} {L Hx : Set α} {x p : α}
    (hxL : x ∈ L) (hxHx : x ∈ Hx) (hL_Hx : (L ∩ Hx).ncard = 1) (hpL : p ∈ L) (hpx : p ≠ x) :
    p ∉ Hx := fun hpHx ↦ by
  have := ncard_le_ncard (pair_subset (s := L ∩ Hx) ⟨hxL, hxHx⟩ ⟨hpL, hpHx⟩)
    (finite_of_ncard_ne_zero (by omega : (L ∩ Hx).ncard ≠ 0))
  rw [ncard_pair hpx.symm, hL_Hx] at this; omega
private lemma grid_line_pt_Y {K : Type*} [Field K] {r : ℕ} {X Y : Set (Set (Fin (r - 1) → K))}
    (hX : IsHyperplanePartition K r X) (hY : IsHyperplanePartition K r Y)
    {Ha Hb Ya Yb H₂ : Set (Fin (r - 1) → K)} (hHa : Ha ∈ X) (hHb : Hb ∈ X) (hHab : Ha ≠ Hb)
    (hYa : Ya ∈ Y) (hYb : Yb ∈ Y) (hYab : Ya ≠ Yb) {e f : Fin (r - 1) → K} (he : e ∈ Ha ∧ e ∈ Ya)
    (hf : f ∈ Hb ∧ f ∈ Yb) (h2 : H₂ ∈ Y) (hne1 : H₂ ≠ Ya) (hne2 : H₂ ≠ Yb) :
    ∃ p ∈ (affGeom K r).closure {e, f}, p ∈ H₂ ∧ p ∉ Ha ∧ p ∉ Hb := by
  have hline {H₁ H₂} (h1 : H₁ ∈ X) (h2' : H₂ ∈ Y) := affGeom_grid_line_inter_ncard_of_mem_cells
    hX hY hHa hHb hHab hYa hYb hYab he hf h1 h2'
  obtain ⟨p, hpL, hpH₂⟩ :=
    nonempty_of_ncard_ne_zero (by rw [(hline hHa h2).2]; omega : (_ ∩ H₂).ncard ≠ 0)
  have hcl := (affGeom K r).subset_closure {e, f} (subset_univ _)
  exact ⟨p, hpL, hpH₂, line_inter_sdiff_mem_of_not_mem (hcl (mem_insert e _)) he.1
    (hline hHa h2).1 hpL (fun h ↦ part_notMem hY h2 hYa hne1 hpH₂ (h ▸ he.2)),
    line_inter_sdiff_mem_of_not_mem (hcl (mem_insert_of_mem e rfl)) hf.1 (hline hHb h2).1 hpL
    (fun h ↦ part_notMem hY h2 hYb hne2 hpH₂ (h ▸ hf.2))⟩
private lemma minNonTarget_cell_green_pt {K : Type*} [Field K] {r : ℕ} {G : Set (Fin (r - 1) → K)}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) (hXY : Disjoint X Y) {H₁ H₂ : Set (Fin (r - 1) → K)}
    (hH₁ : H₁ ∈ X) (hH₂ : H₂ ∈ Y) (hgr : IsGreenFlat (affGeom K r) G (H₁ ∩ H₂)) :
    ∃ p ∈ G, p ∈ H₁ ∧ p ∈ H₂ := by
  have := hX.three_le_r_of_disjoint hY hXY; have := (hX.cell_nonempty_and_rk hY hXY hH₁ hH₂).2.2
  exact affGeom_rk_pos_iff_nonempty.mp (by rw [hgr.rk_inter_eq]; omega)
private lemma exists_mem_notMem_of_rk_lt {α : Type*} {M : Matroid α} [RankFinite M]
    {C A : Set α} (hlt : M.rk A < M.rk C) : ∃ p ∈ C, p ∉ A :=
  not_subset.mp fun hs ↦ by have := M.rk_mono hs; omega
private lemma minNonTarget_exists_mem_notMem_hyperplane {K : Type*} [Field K] {r : ℕ}
    {G R H : Set (Fin (r - 1) → K)} (hc : TwoColoring (affGeom K r) G R)
    (hG : IsMinimalNonTarget (affGeom K r) G) (hr2 : 2 ≤ r) (hH : (affGeom K r).IsHyperplane H) :
    ∃ p ∈ G, p ∉ H := exists_mem_notMem_of_rk_lt (M := affGeom K r) <| by
  have := (affMinimalNonTarget_rk_compl_eq hc hG).2.1
  have := affGeom_hyperplane_rk (by omega) hH; omega
private lemma exists_mem_sdiff_of_ncard_lt {α : Type*} (S T : Set α) (hT : T.Finite)
    (hlt : T.ncard < S.ncard) : ∃ a ∈ S, a ∉ T := nonempty_of_ncard_ne_zero (s := S \ T) fun h0 ↦
  by have := ncard_le_ncard_sdiff_add_ncard S T hT; omega
private lemma exists_two_mem_sdiff_of_ncard_lt {α : Type*} (S T : Set α) (hS : S.Finite)
    (hT : T.Finite) (hlt : T.ncard + 1 < S.ncard) : ∃ a ∈ S \ T, ∃ b ∈ S \ T, a ≠ b :=
  (one_lt_ncard hS.sdiff).mp (by have := ncard_le_ncard_sdiff_add_ncard S T hT; omega)
private lemma affGeom_zmod3_three_hyperplane_iff {x y z : Fin 2 → ZMod 3}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (affGeom (ZMod 3) 3).IsHyperplane {x, y, z} ↔ x + y + z = 0 := by
  let M := affGeom (ZMod 3) 3
  have hcl_nc := affGeom_line_ncard (M.isFlat_closure {x, y})
    ((M.rk_closure_eq _).trans (affGeom_rk_pair hxy)); rw [ZMod.card 3] at hcl_nc
  have htri_nc : ({x, y, z} : Set (Fin 2 → ZMod 3)).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hxy, hxz]) (toFinite _), ncard_pair hyz]
  have h2 (a b : Fin 2 → ZMod 3) : a + (2 : ZMod 3) • (b - a) = -(a + b) :=
    funext fun i ↦ (by decide : ∀ u v : ZMod 3, u + 2 * (v - u) = -(u + v)) (a i) (b i)
  have hmem : z ∈ M.closure {x, y} ↔ x + y + z = 0 := by
    rw [affGeom_closure_pair_eq, mem_range]; refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hsum ↦ ⟨2, ?_⟩⟩
    · rcases (by decide : ∀ s : ZMod 3, s = 0 ∨ s = 1 ∨ s = 2) t with rfl | rfl | rfl
      exacts [(hxz (by simpa using ht)).elim, (hyz (by simpa using ht)).elim,
        by rw [← ht, h2]; abel]
    · rw [h2]; exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm, ← hsum]; abel)
  refine ⟨fun hH ↦ hmem.mp <| (eq_of_subset_of_ncard_le ((M.closure_subset_closure
      (pair_subset (mem_insert x _) (mem_insert_of_mem x (mem_insert y _)))).trans
      hH.isFlat.closure.subset) (by omega) (toFinite _)) ▸ by simp, fun hsum ↦ ?_⟩
  have heq : ({x, y, z} : Set _) = M.closure {x, y} := eq_of_subset_of_ncard_le (by
    rintro p (rfl | rfl | rfl); exacts [M.subset_closure _ (subset_univ _) (by simp),
      M.subset_closure _ (subset_univ _) (by simp), hmem.mpr hsum]) (by omega) (toFinite _)
  rw [heq]; exact isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨M.isFlat_closure _, by
    rw [M.rk_closure_eq, affGeom_rk_pair hxy, affGeom_rank (ZMod 3) (by omega)]⟩
private lemma affGeom_zmod3_three_not_indep_iff {x y z : Fin 2 → ZMod 3}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (affGeom (ZMod 3) 3).Indep {x, y, z} ↔ (affGeom (ZMod 3) 3).IsHyperplane {x, y, z} := by
  let M := affGeom (ZMod 3) 3
  have hnc : ({x, y, z} : Set (Fin 2 → ZMod 3)).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hxy, hxz]) (toFinite _), ncard_pair hyz]
  refine ⟨fun hni ↦ ?_, fun hH hind ↦ by
    have := affGeom_hyperplane_rk (by omega) hH; have := hind.rk_eq_ncard; omega⟩
  have hrk2 : M.rk {x, y} = 2 := affGeom_rk_pair hxy
  have := M.rk_mono (pair_subset (mem_insert x {y, z}) (mem_insert_of_mem x (mem_insert y {z})))
  have hlt : M.rk {x, y, z} < 3 := by_contra fun hge ↦ hni <| by
    have := M.rk_le_ncard (toFinite {x, y, z})
    have h := M.rk_add_nullity (X := {x, y, z}) (toFinite _)
    rw [affGeom_ground, inter_univ, hnc] at h
    exact (nullity_eq_zero_iff_indep (M := M) (subset_univ _) (toFinite _)).mp (by omega)
  have hH : M.IsHyperplane (M.closure {x, y, z}) := isHyperplane_iff_rk_add_one_eq_rank.mpr
    ⟨M.isFlat_closure _, by rw [M.rk_closure_eq, affGeom_rank (ZMod 3) (by omega)]; omega⟩
  have hHc := affGeom_hyperplane_ncard (by omega : 2 ≤ 3) hH; rw [ZMod.card 3] at hHc
  rwa [← eq_of_subset_of_ncard_le (M.subset_closure _ (subset_univ _))
    (by omega) (toFinite _)] at hH

end SharedHelpers

/-! ### 2. Ternary Rank-3 Classification, Sublemmas, and Theorem 1.4 (`affinetargetq3`) -/

section TernaryTargets

private lemma ternary_rank3_restriction_hyp {β : Type*} {r : ℕ}
    {G R : Set (Fin (r - 1) → ZMod 3)} {N : Matroid β}
    (hc : TwoColoring (affGeom (ZMod 3) r) G R) (hG : IsFlatTarget (affGeom (ZMod 3) r) G)
    (hNrk : N.rank = 3) (hIR : ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction N) :
    ∃ (G' R' H : Set (Fin 2 → ZMod 3)), TwoColoring (affGeom (ZMod 3) 3) G' R' ∧
      ((affGeom (ZMod 3) 3) ↾ G').IsIso N ∧ G'.ncard = N.E.ncard ∧
      G'.ncard + R'.ncard = 9 ∧ (affGeom (ZMod 3) 3).IsHyperplane H ∧ R' ⊆ H ∧ H.ncard = 3 := by
  let A := affGeom (ZMod 3) 3
  obtain ⟨G', R', hc', ⟨e⟩, hrkR'⟩ := exists_affGeom_restriction_of_hasInducedRestriction
    (by decide : 3 ≤ Fintype.card (ZMod 3)) hc hG hNrk (by omega) hIR
  have hG'c : G'.ncard = N.E.ncard := by
    have h := (e.ncard_image Subset.rfl).symm; rwa [e.image_ground, restrict_ground_eq] at h
  have hsum := twoColoring_ncard_add hc'; rw [ZMod.card 3] at hsum; norm_num at hsum
  obtain ⟨I, hI⟩ := A.exists_isBasis' R'; obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  have hlt : I.ncard < B.ncard := by
    rw [← hI.rk_eq_ncard, hB.ncard_eq_rank, affGeom_rank (ZMod 3) (by omega)]; exact hrkR'
  obtain ⟨p, hpB, hpI⟩ := exists_of_ssubset (hIB.ssubset_of_ne fun h ↦ hlt.ne (congr_arg _ h))
  let H := A.closure (B \ {p})
  have hH : A.IsHyperplane H := isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨A.isFlat_closure _, by
    rw [A.rk_closure_eq, (hB.indep.subset sdiff_subset).rk_eq_ncard,
      ncard_sdiff_singleton_of_mem hpB, hB.ncard_eq_rank, affGeom_rank (ZMod 3) (by omega)]⟩
  refine ⟨G', R', H, hc', ⟨e⟩, hG'c, hsum, hH, (A.subset_closure R' (subset_univ _)).trans
    (hI.closure_eq_closure.symm.subset.trans (A.closure_subset_closure (subset_sdiff_singleton hIB
      hpI))), by simpa [ZMod.card 3] using affGeom_hyperplane_ncard (by omega : 2 ≤ 3) hH⟩
private lemma not_hasInducedRestriction_whirl_three {r : ℕ}
    {G R : Set (Fin (r - 1) → ZMod 3)} (hc : TwoColoring (affGeom (ZMod 3) r) G R)
    (hG : IsFlatTarget (affGeom (ZMod 3) r) G) :
    ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction (whirl 3) := fun hIR ↦ by
  obtain ⟨G', R', H, hc', ⟨e⟩, hG'c, hsum, hH, hRH, hHc⟩ :=
    ternary_rank3_restriction_hyp hc hG (whirl_rank 3) hIR
  rw [whirl_ground, univ_fin_ncard] at hG'c
  have hGEq : G' = Set.univ \ H := by rw [← affGeom_ground (ZMod 3) 3, hc'.compl_right,
    eq_of_subset_of_ncard_le hRH (by omega) (toFinite H)]
  obtain ⟨Hc, hHc0, hHc, hdisj, -⟩ :=
    exists_parallel_hyperplane_partition hH (affGeom_hyperplane_nonempty (by omega : 2 ≤ 3) hH)
  have himg c (hc0 : c ≠ 0) : e.image (Hc c) = {0, 1, 2} ∨ e.image (Hc c) = {2, 3, 4} ∨
      e.image (Hc c) = {4, 5, 0} := by
    have hE : Hc c ⊆ ((affGeom (ZMod 3) 3) ↾ G').E := by
      rw [restrict_ground_eq, hGEq, ← hHc0]
      exact fun _ hp ↦ ⟨mem_univ _, fun hp0 ↦ disjoint_left.mp (hdisj hc0) hp hp0⟩
    have hnc : (Hc c).ncard = 3 := by
      simpa [ZMod.card 3] using affGeom_hyperplane_ncard (by omega : 2 ≤ 3) (hHc c)
    refine (whirl_three_three_dep_iff ((e.ncard_image hE).trans hnc)).mp
      ((e.dep_image_iff hE).mpr (dep_iff.mpr ⟨fun hind ↦ ?_, hE⟩))
    have := affGeom_hyperplane_rk (r := 3) (by omega) (hHc c)
    have := (restrict_indep_iff.mp hind).1.rk_eq_ncard; omega
  have hTdisj : Disjoint (e.image (Hc 1)) (e.image (Hc 2)) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← e.image_inter,
      (hdisj (by decide : (1 : ZMod 3) ≠ 2)).inter_eq, e.image_empty]
  rcases himg 1 (by decide) with h1 | h1 | h1 <;> rcases himg 2 (by decide) with h2 | h2 | h2 <;>
    (rw [Set.disjoint_left, h1, h2] at hTdisj; first
    | exact hTdisj (a := 0) (by decide) (by decide)
    | exact hTdisj (a := 2) (by decide) (by decide)
    | exact hTdisj (a := 4) (by decide) (by decide))
private lemma small_ternary_obstruction_ranks :
    (((unif 2 3).sum (unif 1 1)).rank = 3 ∧ ((unif 2 3).sum (unif 1 1)).E.ncard ≤ 5) ∧
    ((twoSumSum (unif 2 3) (unif 2 4) 0 0).rank = 3 ∧
      (twoSumSum (unif 2 3) (unif 2 4) 0 0).E.ncard ≤ 5) ∧
    ((parallelConnSum (unif 2 3) (unif 2 3) 0 0).rank = 3 ∧
      (parallelConnSum (unif 2 3) (unif 2 3) 0 0).E.ncard ≤ 5) := by
  have hnl2 (n : ℕ) [NeZero n] : (unif 2 n).IsNonloop (0 : Fin n) := by
    rw [← indep_singleton, unif_indep_iff, encard_singleton]; simp
  refine ⟨?_, ?_, ?_⟩
  · let S : Set (Fin 3 ⊕ Fin 1) := {Sum.inl 0, Sum.inl 1, Sum.inr 0}
    have hB : ((unif 2 3).sum (unif 1 1)).IsBase S := by
      rw [sum_isBase_iff, unif_isBase_iff (by omega), unif_isBase_iff (by omega),
        show Sum.inl ⁻¹' S = {0, 1} by ext i; fin_cases i <;> simp [S],
        show Sum.inr ⁻¹' S = {0} by ext i; fin_cases i; simp [S],
        encard_pair (by decide), encard_singleton]; exact ⟨rfl, rfl⟩
    exact ⟨by rw [← hB.ncard_eq_rank, ncard_insert_of_notMem (by decide) (toFinite _),
      ncard_pair (by decide)], (ncard_le_ncard (subset_univ _) finite_univ).trans
      (by rw [ncard_univ, Nat.card_sum]; simp)⟩
  · have hnc1 : ¬ (unif 2 3).IsColoop (0 : Fin 3) := fun hco ↦ by
      simpa using (isColoop_iff_forall_mem_isBase.mp hco) (B := ({1, 2} : Set (Fin 3)))
        ((unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; rfl))
    have hrk := twoSumSum_rank (hnl2 3) (hnl2 4) (Or.inl hnc1)
    rw [unif_rank_eq, unif_rank_eq] at hrk
    have hnc := twoSumSum_ncard_ground (N₁ := unif 2 3) (N₂ := unif 2 4) (mem_univ 0) (mem_univ 0)
    simp only [unif_ground, univ_fin_ncard] at hnc; exact ⟨by omega, by omega⟩
  · let e₁ := Function.Embedding.inl (α := Fin 3) (β := Fin 3)
    let e₂ := parallelConnRightEmb (0 : Fin 3) (0 : Fin 3)
    have hemb (emb : Fin 3 ↪ Fin 3 ⊕ Fin 3) : ((unif 2 3).mapEmbedding emb).IsNonloop (emb 0) ∧
        ((unif 2 3).mapEmbedding emb).rank = 2 :=
      have hB : (unif 2 3).IsBase ({0, 1} : Set (Fin 3)) :=
        (unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; rfl)
      ⟨by rw [← indep_singleton, mapEmbedding_indep_iff, show emb ⁻¹' {emb 0} = {0} by
          ext i; simp [emb.injective.eq_iff], unif_indep_iff, encard_singleton]; simp,
        by rw [← (hB.mapEmbedding emb).ncard_eq_rank, ncard_image_of_injective _ emb.injective,
          ncard_pair (by decide)]⟩
    have hrk := parallelConn_rank_add_one (parallelConnSum_inter_ground (mem_univ 0) (mem_univ 0))
      (hemb e₁).1 <| by rw [← parallelConnRightEmb_self (0 : Fin 3) 0]; exact (hemb e₂).1
    rw [← parallelConnSum_def, (hemb e₁).2, (hemb e₂).2] at hrk
    have hnot : Sum.inr (0 : Fin 3) ∉ (parallelConnSum (unif 2 3) (unif 2 3) 0 0).E := by
      rw [parallelConnSum_def, parallelConn_ground, mapEmbedding_ground_eq,
        mapEmbedding_ground_eq]
      rintro (⟨_, _, hi⟩ | ⟨j, _, hj⟩); · exact Sum.inl_ne_inr hi
      by_cases hj0 : j = 0
      · rw [hj0, parallelConnRightEmb_self] at hj; exact Sum.inl_ne_inr hj
      · exact hj0 (Sum.inr.inj ((parallelConnRightEmb_of_ne 0 hj0).symm.trans hj))
    have h1 := ncard_sdiff_singleton_add_one (mem_univ (Sum.inr 0 : Fin 3 ⊕ Fin 3)) finite_univ
    rw [ncard_univ, Nat.card_sum, Nat.card_fin] at h1
    exact ⟨by omega, (ncard_le_ncard (subset_sdiff_singleton (subset_univ _) hnot)
      finite_univ.sdiff).trans (by omega)⟩
private lemma no_five_cap_ag23 (G : Set (Fin 2 → ZMod 3)) (hGc : G.ncard = 5) :
    ∃ L ⊆ G, (affGeom (ZMod 3) 3).IsHyperplane L := by
  by_contra hnone; push Not at hnone
  obtain ⟨p, hpG⟩ := nonempty_of_ncard_ne_zero (by omega : G.ncard ≠ 0)
  let t := AffineEquiv.constVAdd (ZMod 3) (Fin 2 → ZMod 3) (-p); let G' := t '' G
  have h0G' : (0 : Fin 2 → ZMod 3) ∈ G' := ⟨p, hpG, by simp [t]⟩
  have hG'c : G'.ncard = 5 := (ncard_image_of_injective G t.injective).trans hGc
  have hG'4 : (G' \ {0}).ncard = 4 := by
    have := ncard_sdiff_singleton_add_one h0G' (toFinite G'); omega
  have hnoG' L (hLG' : L ⊆ G') (hLH : (affGeom (ZMod 3) 3).IsHyperplane L) : False := by
    let e := affGeomMatroidIsoOfAffineEquiv t.symm
    refine hnone (t.symm '' L) (fun _ ⟨_, hy, hEq⟩ ↦ hEq ▸
      let ⟨_, hx, hxt⟩ := hLG' hy; hxt ▸ by simpa using hx) ?_
    rw [← affGeomMatroidIsoOfAffineEquiv_image t.symm L]
    exact isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨(e.isFlat_image_iff (subset_univ L)).mpr
      hLH.isFlat, by rw [e.rk_image (subset_univ L),
        (isHyperplane_iff_rk_add_one_eq_rank.mp hLH).2, e.rank_eq]⟩
  have hneg_not {u : Fin 2 → ZMod 3} (hu : u ∈ G' \ {0}) : -u ∈ Set.univ \ G' :=
    ⟨mem_univ _, fun hnu ↦ hnoG' {0, u, -u}
      (by rintro z (rfl | rfl | rfl) <;> first | exact h0G' | exact hu.1 | exact hnu)
      ((affGeom_zmod3_three_hyperplane_iff (Ne.symm hu.2) (fun h ↦ hu.2 (neg_eq_zero.mp h.symm))
        fun hEq ↦ hu.2 (funext fun i ↦ (by decide : ∀ x : ZMod 3, x + x = 0 → x = 0) (u i)
          (congrFun (eq_neg_iff_add_eq_zero.mp hEq) i))).mpr (by simp))⟩
  have hneg_eq : Neg.neg '' (G' \ {0}) = Set.univ \ G' := by
    refine eq_of_subset_of_ncard_le (by rintro _ ⟨u, hu, rfl⟩; exact hneg_not hu) ?_ (toFinite _)
    have hs := ncard_union_eq (s := Set.univ \ G') (t := G')
      (Set.disjoint_left.mpr fun _ hx ↦ hx.2) finite_univ.sdiff (toFinite G')
    rw [sdiff_union_of_subset (subset_univ G'), ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, ZMod.card] at hs
    rw [ncard_image_of_injective _ neg_injective, hG'4]; norm_num at hs; omega
  have hsum_mem {a b : Fin 2 → ZMod 3} (ha : a ∈ G' \ {0}) (hb : b ∈ G' \ {0}) (hab : a ≠ b) :
      a + b ∈ G' \ {0} := by
    have hinv {x y : Fin 2 → ZMod 3} (h : -(x + y) = x) : x = y := funext fun i ↦
      (by decide : ∀ u v : ZMod 3, -(u + v) = u → u = v) (x i) (y i) (congrFun h i)
    have hnot : -(a + b) ∈ Set.univ \ G' := ⟨mem_univ _, fun hm ↦ hnoG' {a, b, -(a + b)}
      (by rintro z (rfl | rfl | rfl) <;> first | exact ha.1 | exact hb.1 | exact hm)
      ((affGeom_zmod3_three_hyperplane_iff hab (fun h ↦ hab (hinv h.symm))
        fun h ↦ hab.symm (hinv (by rw [add_comm]; exact h.symm))).mpr (by abel))⟩
    rw [← hneg_eq] at hnot; obtain ⟨u, hu, huEq⟩ := hnot; exact neg_injective huEq ▸ hu
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard (toFinite (G' \ {0}))).mp (by omega)
  have hc := hsum_mem ha hb hab; have hd := hsum_mem hc ha fun h ↦ hb.2 (by simpa using h)
  have hneg_b : (a + b) + ((a + b) + a) = -b := funext fun i ↦
    (by decide : ∀ u v : ZMod 3, (u + v) + ((u + v) + u) = -v) (a i) (b i)
  exact (hneg_not hb).2 (hneg_b ▸ hsum_mem hc hd fun h ↦ ha.2 (by simpa using h.symm)).1
private lemma ternary_rank3_iso_whirl_three {G R : Set (Fin 2 → ZMod 3)}
    (hc : TwoColoring (affGeom (ZMod 3) 3) G R) (hGc : G.ncard = 6)
    (hrkR : (affGeom (ZMod 3) 3).rk R = 3) : ((affGeom (ZMod 3) 3) ↾ G).IsIso (whirl 3) := by
  let A := affGeom (ZMod 3) 3
  have hsum := twoColoring_ncard_add hc; rw [ZMod.card 3] at hsum; norm_num at hsum
  have hR_ind : A.Indep R := (nullity_eq_zero_iff_indep (M := A) (subset_univ _)
    (toFinite _)).mp <| by
    have h := A.rk_add_nullity (X := R) (toFinite _)
    rw [affGeom_ground, inter_univ] at h; change A.rk R = 3 at hrkR; omega
  obtain ⟨r₀, r₁, r₂, h01, h02, h12, rfl⟩ := ncard_eq_three.mp (by omega : R.ncard = 3)
  let u := r₁ - r₀; let v := r₂ - r₀
  have hsum_ne : r₀ + r₁ + r₂ ≠ 0 := fun h ↦ (affGeom_zmod3_three_not_indep_iff h01 h02 h12).mpr
    ((affGeom_zmod3_three_hyperplane_iff h01 h02 h12).mpr h) hR_ind
  have huv_sum : r₀ + r₁ + r₂ = u + v := funext fun i ↦
    (by decide : ∀ a b c : ZMod 3, a + b + c = (b - a) + (c - a)) (r₀ i) (r₁ i) (r₂ i)
  have hne2 {a b : Fin 2 → ZMod 3} (h : a ≠ b) : a 0 ≠ b 0 ∨ a 1 ≠ b 1 :=
    not_and_or.mp fun ⟨h0, h1⟩ ↦ h (funext fun i ↦ by fin_cases i <;> assumption)
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 :=
    (by decide : ∀ x0 x1 y0 y1 : ZMod 3, (x0 ≠ 0 ∨ x1 ≠ 0) → (y0 ≠ 0 ∨ y1 ≠ 0) →
        (x0 ≠ y0 ∨ x1 ≠ y1) → (x0 + y0 ≠ 0 ∨ x1 + y1 ≠ 0) → x0 * y1 - x1 * y0 ≠ 0)
      (u 0) (u 1) (v 0) (v 1) (hne2 (sub_ne_zero.mpr h01.symm)) (hne2 (sub_ne_zero.mpr h02.symm))
      (hne2 (show u ≠ v from fun h ↦ h12 (sub_left_inj.mp h))) (hne2 (huv_sum ▸ hsum_ne))
  let Lfun : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
    { toFun := fun x ↦ x 0 • u + x 1 • v, map_add' := fun _ _ ↦ by simp [add_smul]; abel,
      map_smul' := fun _ _ ↦ by simp [smul_smul, smul_add] }
  have hL_inj : Function.Injective Lfun := fun x y hxy ↦ by
    have h0 := congrFun hxy 0; have h1 := congrFun hxy 1; dsimp [Lfun] at h0 h1
    have hsub {a b : ZMod 3} (h : (u 0 * v 1 - u 1 * v 0) * (a - b) = 0) : a = b :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hdet)
    have h0x : x 0 = y 0 := hsub (by linear_combination v 1 * h0 - v 0 * h1)
    have h1x : x 1 = y 1 := hsub (by linear_combination u 0 * h1 - u 1 * h0)
    exact funext fun i ↦ by fin_cases i <;> assumption
  let ψ := (LinearEquiv.ofInjectiveEndo Lfun hL_inj).toAffineEquiv.trans
    (AffineEquiv.vaddConst (ZMod 3) r₀)
  let e := affGeomMatroidIsoOfAffineEquiv ψ.symm
  let G₀ : Set (Fin 2 → ZMod 3) := Set.univ \ {![0, 0], ![1, 0], ![0, 1]}
  have heG : e.image G = G₀ := by
    have hφ w z (hz : ψ z = w) : ψ.symm w = z := by rw [← hz, ψ.symm_apply_apply]
    have heR : e.image {r₀, r₁, r₂} = {![0, 0], ![1, 0], ![0, 1]} := by
      rw [affGeomMatroidIsoOfAffineEquiv_image, image_insert_eq, image_insert_eq, image_singleton,
        hφ r₀ ![0, 0] (by simp [ψ, Lfun]), hφ r₁ ![1, 0] (by simp [ψ, Lfun, u]),
        hφ r₂ ![0, 1] (by simp [ψ, Lfun, v])]
    rw [(twoColoring_iso_image e hc).compl_right, heR]; rfl
  let M₀ := A ↾ G₀; have _ : M₀.Finite := ⟨toFinite _⟩
  have _ : M₀.Simple := ⟨fun _ hIE hI ↦ restrict_indep_iff.mpr
    ⟨A.indep_of_encard_le_two (subset_univ _) hI, by rwa [restrict_ground_eq] at hIE⟩⟩
  have hM₀_card : M₀.E.ncard = 6 := by
    rw [restrict_ground_eq, ← heG, e.ncard_image (subset_univ G), hGc]
  let f6 : Fin 6 → Fin 2 → ZMod 3 := fun
    | 0 => ![2, 0] | 1 => ![2, 1] | 2 => ![2, 2] | 3 => ![1, 2] | 4 => ![0, 2] | 5 => ![1, 1]
  have hf6_mem (i : Fin 6) : f6 i ∈ M₀.E := restrict_ground_eq (M := A) (R := G₀) ▸ ⟨mem_univ _,
    by simp only [mem_insert_iff, mem_singleton_iff, not_or]; fin_cases i <;> decide⟩
  have hf6_inj : Function.Injective f6 := by decide
  have hf6_surj x (hx : x ∈ G₀) : ∃ i : Fin 6, f6 i = x := by
    have hx' := hx.2; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx'
    exact (by decide : ∀ v : Fin 2 → ZMod 3, v ≠ ![0, 0] → v ≠ ![1, 0] → v ≠ ![0, 1] →
      ∃ i : Fin 6, f6 i = v) x hx'.1 hx'.2.1 hx'.2.2
  have hM₀_dep_iff {x y z : Fin 2 → ZMod 3} (hsub : ({x, y, z} : Set _) ⊆ M₀.E)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : M₀.Dep {x, y, z} ↔ x + y + z = 0 := by
    rw [dep_iff, and_iff_left hsub, restrict_indep_iff, and_iff_left (by simpa [M₀] using hsub),
      affGeom_zmod3_three_not_indep_iff hxy hxz hyz,
      affGeom_zmod3_three_hyperplane_iff hxy hxz hyz]
  have hM₀_rank : M₀.rank = 3 := by
    have hsub : ({f6 0, f6 2, f6 4} : Set _) ⊆ M₀.E := by simp [insert_subset_iff, hf6_mem]
    have ha024 : M₀.Indep {f6 0, f6 2, f6 4} := by_contra fun hni ↦ absurd
      ((hM₀_dep_iff hsub (by decide) (by decide) (by decide)).mp ((not_indep_iff hsub).mp hni))
      (by decide)
    have := ha024.rk_eq_ncard ▸ M₀.rk_le_rank {f6 0, f6 2, f6 4}
    rw [ncard_insert_of_notMem (by decide) (toFinite _), ncard_pair (by decide)] at this
    have : M₀.rank ≤ 3 := by
      rw [← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl]
      exact (A.rk_le_rank G₀).trans_eq (affGeom_rank (ZMod 3) (by omega))
    omega
  have hdec6 : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → (f6 i + f6 j + f6 k = 0 ↔
      ({i, j, k} : Finset (Fin 6)) = {0, 1, 2} ∨ ({i, j, k} : Finset (Fin 6)) = {2, 3, 4} ∨
      ({i, j, k} : Finset (Fin 6)) = {4, 5, 0}) := by decide
  have htri {i j k u v w : Fin 6} : ({f6 i, f6 j, f6 k} : Set (Fin 2 → ZMod 3)) =
      {f6 u, f6 v, f6 w} ↔ ({i, j, k} : Finset (Fin 6)) = {u, v, w} := by
    simp only [← image_singleton, ← image_insert_eq, image_eq_image hf6_inj,
      ← Finset.coe_singleton, ← Finset.coe_insert, Finset.coe_inj]
  refine IsIso.trans ⟨by dsimp [M₀]; rw [← heG]; exact e.restrict (subset_univ G)⟩
    (isIso_whirl_three_of_three_dep hM₀_rank hM₀_card ⟨f6 0, f6 1, f6 2, f6 3, f6 4, f6 5,
      hf6_mem 0, hf6_mem 1, hf6_mem 2, hf6_mem 3, hf6_mem 4, hf6_mem 5, by decide,
      fun T hTE hTc ↦ ?_⟩)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := ncard_eq_three.mp hTc
  have hG0 : ({x, y, z} : Set _) ⊆ G₀ := by simpa [M₀] using hTE
  obtain ⟨i, rfl⟩ := hf6_surj x (hG0 (by simp)); obtain ⟨j, rfl⟩ := hf6_surj y (hG0 (by simp))
  obtain ⟨k, rfl⟩ := hf6_surj z (hG0 (by simp))
  rw [hM₀_dep_iff hTE hxy hxz hyz, hdec6 i j k (fun h ↦ hxy (congrArg f6 h))
    (fun h ↦ hxz (congrArg f6 h)) (fun h ↦ hyz (congrArg f6 h))]; simp only [htri]

/-- **Rank-`3` Ternary Affine Classification**: in any `2`-coloring `(G, R)` of
`affGeom (ZMod 3) 3` where both `G` and `R` have full rank `3`, `(affGeom (ZMod 3) 3) ↾ G` is
isomorphic to one of `unif 3 3`, `unif 3 4`, `(unif 2 3).sum (unif 1 1)`,
`twoSumSum (unif 2 3) (unif 2 4) 0 0`, `parallelConnSum (unif 2 3) (unif 2 3) 0 0`, or
`whirl 3`. -/
theorem ternaryAffGeom_rank_three_dichotomy {G R : Set (Fin 2 → ZMod 3)}
    (hc : TwoColoring (affGeom (ZMod 3) 3) G R) (hrkG : (affGeom (ZMod 3) 3).rk G = 3)
    (hrkR : (affGeom (ZMod 3) 3).rk R = 3) :
    ((affGeom (ZMod 3) 3) ↾ G).IsIso (unif 3 3) ∨ ((affGeom (ZMod 3) 3) ↾ G).IsIso (unif 3 4) ∨
    ((affGeom (ZMod 3) 3) ↾ G).IsIso ((unif 2 3).sum (unif 1 1)) ∨
    ((affGeom (ZMod 3) 3) ↾ G).IsIso (twoSumSum (unif 2 3) (unif 2 4) 0 0) ∨
    ((affGeom (ZMod 3) 3) ↾ G).IsIso (parallelConnSum (unif 2 3) (unif 2 3) 0 0) ∨
    ((affGeom (ZMod 3) 3) ↾ G).IsIso (whirl 3) := by
  let A := affGeom (ZMod 3) 3; let M := A ↾ G; have _ : M.Finite := ⟨toFinite _⟩
  have hME : M.E = G := restrict_ground_eq
  have _ : M.Simple := ⟨fun _ hIE hI ↦ restrict_indep_iff.mpr
    ⟨A.indep_of_encard_le_two (subset_univ _) hI, by rwa [hME] at hIE⟩⟩
  have hMrk : M.rank = 3 := by rw [← rk_ground, hME, restrict_rk_eq A Subset.rfl]; exact hrkG
  have hsum := twoColoring_ncard_add hc; rw [ZMod.card 3] at hsum; norm_num at hsum
  have := (affGeom (ZMod 3) 3).rk_le_ncard (toFinite G)
  have := (affGeom (ZMod 3) 3).rk_le_ncard (toFinite R)
  have hline_nc {L : Set _} (hL : A.IsHyperplane L) : L.ncard = 3 := by
    simpa [ZMod.card 3] using affGeom_hyperplane_ncard (by omega : 2 ≤ 3) hL
  have hinter_le {L₁ L₂ : Set _} (hL₁ : A.IsHyperplane L₁) (hL₂ : A.IsHyperplane L₂)
      (hne : L₁ ≠ L₂) : (L₁ ∩ L₂).ncard ≤ 1 := by
    by_contra hlt
    obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard (toFinite (L₁ ∩ L₂))).mp (by omega)
    have hcl := affGeom_line_ncard (A.isFlat_closure {a, b})
      ((A.rk_closure_eq _).trans (affGeom_rk_pair hab)); rw [ZMod.card 3] at hcl
    have hsub {L : Set _} (hL : A.IsHyperplane L) (haL : a ∈ L) (hbL : b ∈ L) :=
      eq_of_subset_of_ncard_le ((A.closure_subset_closure (pair_subset haL hbL)).trans
        hL.isFlat.closure.subset) (by rw [hline_nc hL, hcl]) (toFinite L)
    exact hne ((hsub hL₁ ha.1 hb.1).symm.trans (hsub hL₂ ha.2 hb.2))
  have hdep_iff {T : Set _} (hTG : T ⊆ G) (hTc : T.ncard = 3) : M.Dep T ↔ A.IsHyperplane T := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ncard_eq_three.mp hTc
    rw [dep_iff, and_iff_left (hME ▸ hTG), restrict_indep_iff, and_iff_left hTG,
      affGeom_zmod3_three_not_indep_iff hab hac hbc]
  rcases show G.ncard = 3 ∨ G.ncard = 4 ∨ G.ncard = 5 ∨ G.ncard = 6 by omega with
      hGc | hGc | hGc | hGc
  · have hn := M.rk_add_nullity (X := M.E) (toFinite _)
    rw [inter_self, rk_ground, hMrk, show M.E.ncard = 3 from hME ▸ hGc] at hn
    have hunif := indep_ground_eq_unifOn M
      ((nullity_eq_zero_iff_indep (M := M) Subset.rfl (toFinite M.E)).mp (by omega))
    rw [hME, hMrk] at hunif
    exact .inl (by have h2 := unifOn_isIso_unif (toFinite G) 3; rwa [← hunif, hGc] at h2)
  · by_cases hℒ : ∃ L, A.IsHyperplane L ∧ L ⊆ G
    · obtain ⟨L, hLH, hLG⟩ := hℒ
      refine .inr (.inr (.inl (isIso_unif_two_three_sum_unif_one_one_of_unique_three_dep
        hMrk (by rw [hME, hGc]) ⟨L, hME ▸ hLG, hline_nc hLH, fun T hTE hTc ↦ ?_⟩)))
      rw [hdep_iff (hME ▸ hTE) hTc]; refine ⟨fun hTH ↦ by_contra fun hne ↦ ?_, (· ▸ hLH)⟩
      have := hinter_le hTH hLH hne
      have := ncard_union_add_ncard_inter T L (toFinite T) (toFinite L)
      have := ncard_le_ncard (union_subset (hME ▸ hTE) hLG) (toFinite G)
      rw [hTc, hline_nc hLH] at *; omega
    · have hunif : M = unifOn G 3 := ext_indep hME fun I hIG ↦ by
        rw [hME] at hIG; rw [unifOn_indep_iff, and_iff_right hIG]
        refine ⟨fun hI ↦ hI.eRk_eq_encard ▸ (M.eRk_le_eRank I).trans
          (by rw [← M.cast_rank_eq, hMrk]), fun hle ↦ by_contra fun hni ↦ ?_⟩
        have hI3 : I.ncard ≤ 3 := Nat.cast_le.mp ((toFinite I).cast_ncard_eq ▸ hle)
        rcases eq_or_lt_of_le hI3 with hIc | hIlt
        · exact hℒ ⟨I, (hdep_iff hIG hIc).mp ((not_indep_iff (hME ▸ hIG)).mp hni), hIG⟩
        · exact hni (restrict_indep_iff.mpr ⟨A.indep_of_encard_le_two (subset_univ _) (by
            rw [← (toFinite I).cast_ncard_eq]; exact_mod_cast (by omega : I.ncard ≤ 2)), hIG⟩)
      exact .inr (.inl (by have h2 := unifOn_isIso_unif (toFinite G) 3; rwa [← hunif, hGc] at h2))
  · obtain ⟨L₁, hL₁G, hL₁H⟩ := no_five_cap_ag23 G hGc
    by_cases hℒ₂ : ∃ L₂, A.IsHyperplane L₂ ∧ L₂ ⊆ G ∧ L₂ ≠ L₁
    · obtain ⟨L₂, hL₂H, hL₂G, h12⟩ := hℒ₂
      have ⟨hinter1, hun_eq⟩ : (L₁ ∩ L₂).ncard = 1 ∧ L₁ ∪ L₂ = G := by
        have := hinter_le hL₁H hL₂H h12.symm
        have := ncard_union_add_ncard_inter L₁ L₂ (toFinite L₁) (toFinite L₂)
        have := ncard_le_ncard (union_subset hL₁G hL₂G) (toFinite G)
        rw [hline_nc hL₁H, hline_nc hL₂H] at *; exact ⟨by omega,
          eq_of_subset_of_ncard_le (union_subset hL₁G hL₂G) (by omega) (toFinite G)⟩
      refine .inr (.inr (.inr (.inr (.inl (isIso_parallelConnSum_unif_two_three_of_two_three_dep
        hMrk (by rw [hME, hGc]) ⟨L₁, L₂, hME ▸ hL₁G, hME ▸ hL₂G, hline_nc hL₁H, hline_nc hL₂H,
          hinter1, fun T hTE hTc ↦ ?_⟩)))))
      rw [hdep_iff (hME ▸ hTE) hTc]
      refine ⟨fun hTH ↦ by_contra fun hnot ↦ ?_, fun hEq ↦ hEq.elim (· ▸ hL₁H) (· ▸ hL₂H)⟩
      rw [not_or] at hnot
      have hi1 := hinter_le hTH hL₁H hnot.1; have hi2 := hinter_le hTH hL₂H hnot.2
      have := (ncard_le_ncard (show T ⊆ (T ∩ L₁) ∪ (T ∩ L₂) from by
        rw [← inter_union_distrib_left, hun_eq]; exact subset_inter Subset.rfl (hME ▸ hTE))
        (toFinite _)).trans (ncard_union_le (T ∩ L₁) (T ∩ L₂)); omega
    · push Not at hℒ₂; refine .inr (.inr (.inr (.inl
        (isIso_twoSumSum_unif_two_three_unif_two_four_of_unique_three_dep hMrk (by rw [hME, hGc])
          ⟨L₁, hME ▸ hL₁G, hline_nc hL₁H, fun T hTE hTc ↦ ?_⟩))))
      rw [hdep_iff (hME ▸ hTE) hTc]
      exact ⟨fun hTH ↦ by_contra fun hne ↦ hne (hℒ₂ T hTH (hME ▸ hTE)), (· ▸ hL₁H)⟩
  · exact .inr (.inr (.inr (.inr (.inr (ternary_rank3_iso_whirl_three hc hGc hrkR)))))

section
variable {r : ℕ} (hr : 4 ≤ r) {G R : Set (Fin (r - 1) → ZMod 3)}
  (hc : TwoColoring (affGeom (ZMod 3) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 3) r) G)
  {X Y : Set (Set (Fin (r - 1) → ZMod 3))} (hX : IsHyperplanePartition (ZMod 3) r X)
  (hY : IsHyperplanePartition (ZMod 3) r Y) (hXY : Disjoint X Y)
include hr hc hG hX hY hXY
private lemma ternary_plane_grid_pt_contradiction {X₁ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 3)}
    (hX₁ : X₁ ∈ X) (hY₁ : Y₁ ∈ Y) (hY₂ : Y₂ ∈ Y) (h12 : Y₁ ≠ Y₂) {e f g : Fin (r - 1) → ZMod 3}
    (heX₁ : e ∉ X₁) (hfX₁ : f ∈ X₁) (hfY₁ : f ∈ Y₁) (hgX₁ : g ∈ X₁) (hgY₂ : g ∈ Y₂)
    (hcon : (affGeom (ZMod 3) r).rk {e, f, g} = 3 → (∀ {H₁ H₂}, H₁ ∈ X → H₂ ∈ Y →
        ((affGeom (ZMod 3) r).closure {e, f, g} ∩ (H₁ ∩ H₂)).Nonempty) →
      ∃ g₁ g₂ g₃ r₁ r₂ r₃ : Fin (r - 1) → ZMod 3, ({g₁, g₂, g₃} : Set _) ⊆ G ∧
        ({g₁, g₂, g₃} : Set _) ⊆ (affGeom (ZMod 3) r).closure {e, f, g} ∧
        (affGeom (ZMod 3) r).rk {g₁, g₂, g₃} = 3 ∧ ({r₁, r₂, r₃} : Set _) ⊆ R ∧
        ({r₁, r₂, r₃} : Set _) ⊆ (affGeom (ZMod 3) r).closure {e, f, g} ∧
        (affGeom (ZMod 3) r).rk {r₁, r₂, r₃} = 3) : False := by
  let A := affGeom (ZMod 3) r; obtain ⟨Xe, ⟨hXe, heXe⟩, _⟩ := hX.exists_unique_mem e
  have hXe_ne : Xe ≠ X₁ := fun h ↦ heX₁ (h ▸ heXe)
  have hfg : f ≠ g := fun h ↦ part_notMem hY hY₁ hY₂ h12 hfY₁ (h ▸ hgY₂)
  have hrk_efg : A.rk {e, f, g} = 3 := by
    rw [show ({e, f, g} : Set _) = {f, g, e} by ext; simp [or_comm, or_left_comm]]
    exact affGeom_rk_triple_of_notMem_flat (hX.isHyperplane hX₁).isFlat hfX₁ hgX₁ hfg heX₁
  have hcell_le : ∀ H₁ ∈ X, ∀ H₂ ∈ Y, (({e, f, g} : Set _) ∩ (H₁ ∩ H₂)).ncard ≤ 1 := by
    intro H₁ hH₁ H₂ hH₂; by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ :=
      (one_lt_ncard (toFinite (({e, f, g} : Set _) ∩ (H₁ ∩ H₂)))).mp (by omega : 1 < _)
    have hnx {p q} (hp1 : p ∈ H₁) (hq1 : q ∈ H₁) (hpe : p = e) (hqfg : q = f ∨ q = g) : False :=
      hXe_ne <| ((hX.exists_unique_mem p).unique ⟨hXe, hpe.symm ▸ heXe⟩ ⟨hH₁, hp1⟩).trans
        ((hX.exists_unique_mem q).unique ⟨hH₁, hq1⟩ ⟨hX₁, hqfg.elim (· ▸ hfX₁) (· ▸ hgX₁)⟩)
    have hny {p q} (hp2 : p ∈ H₂) (hq2 : q ∈ H₂) (hpf : p = f) (hqg : q = g) : False := h12 <|
      ((hY.exists_unique_mem p).unique ⟨hY₁, hpf.symm ▸ hfY₁⟩ ⟨hH₂, hp2⟩).trans
        ((hY.exists_unique_mem q).unique ⟨hH₂, hq2⟩ ⟨hY₂, hqg.symm ▸ hgY₂⟩)
    rcases hu.1 with rfl | rfl | rfl <;> rcases hv.1 with rfl | rfl | rfl
    exacts [huv rfl, hnx hu.2.1 hv.2.1 rfl (.inl rfl), hnx hu.2.1 hv.2.1 rfl (.inr rfl),
      hnx hv.2.1 hu.2.1 rfl (.inl rfl), huv rfl, hny hu.2.2 hv.2.2 rfl rfl,
      hnx hv.2.1 hu.2.1 rfl (.inr rfl), hny hv.2.2 hu.2.2 rfl rfl, huv rfl]
  have h2_fg : (X₁ ∩ {e, f, g}).ncard = 2 := by rw [show X₁ ∩ {e, f, g} = {f, g} from
    Subset.antisymm (fun _ ⟨hpH, hp⟩ ↦ hp.elim (fun h ↦ (heX₁ (h ▸ hpH)).elim) id)
      (fun _ hp ↦ ⟨hp.elim (· ▸ hfX₁) (· ▸ hgX₁), Or.inr hp⟩), ncard_pair hfg]
  have hcell {H₁ H₂} (h1 : H₁ ∈ X) (h2 : H₂ ∈ Y) := nonempty_of_ncard_ne_zero (by rw
    [affGeom_grid_plane_inter_ncard hX hY hXY hrk_efg hcell_le ⟨X₁, hX₁, h2_fg⟩ h1 h2]; decide)
  obtain ⟨g₁, g₂, g₃, r₁, r₂, r₃, hgG, hgP, hrkG3, hrR, hrP, hrkR3⟩ := hcon hrk_efg hcell
  let P := A.closure {e, f, g}; have hPfl := A.isFlat_closure {e, f, g}
  have hrkP : A.rk P = 3 := (A.rk_closure_eq _).trans hrk_efg
  have hrk_eq {C : Set _} {a b c : Fin (r - 1) → ZMod 3} (hC : ({a, b, c} : Set _) ⊆ C)
      (hP : ({a, b, c} : Set _) ⊆ P) (hrk3 : A.rk {a, b, c} = 3) : A.rk (C ∩ P) = 3 :=
    le_antisymm ((A.rk_mono inter_subset_right).trans hrkP.le)
      (hrk3.ge.trans (A.rk_mono (subset_inter hC hP)))
  have hPss : P ⊂ A.E := (subset_univ P).ssubset_of_ne fun hEq ↦ by
    have h1 := congrArg A.rk hEq; rw [← affGeom_ground (ZMod 3) r, rk_ground,
      affGeom_rank (ZMod 3) (by omega), hrkP] at h1; omega
  exact (qaryAffRestrictTarget_fullRank_dichotomy (by decide) hc hPfl
      ⟨e, A.subset_closure _ (subset_univ _) (mem_insert e _)⟩ (hG.inter_flat hPfl hPss)).elim
    (·.2 (isRedFlat_iff.mpr ⟨hPfl, (hrk_eq hrR hrP hrkR3).trans hrkP.symm⟩))
    (·.2 (isGreenFlat_iff.mpr ⟨hPfl, (hrk_eq hgG hgP hrkG3).trans hrkP.symm⟩))

/-- **Ternary Affine Sublemma (`\label{affineq3case1}`)**: in a rank-`r` (`4 ≤ r`) minimal
non-target `2`-coloring `(G, R)` of `affGeom (ZMod 3) r` with disjoint hyperplane partitions
`X` and `Y`, if `X₁ ∈ X` and distinct `Y₁, Y₂ ∈ Y` have both `X₁ ∩ Y₁` and `X₁ ∩ Y₂` green, then
at least one of `Y₁` or `Y₂` is green. -/
theorem ternaryAffMinimalNonTarget_sublemma_case1 {X₁ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 3)}
    (hX₁ : X₁ ∈ X) (hY₁ : Y₁ ∈ Y) (hY₂ : Y₂ ∈ Y) (h12 : Y₁ ≠ Y₂)
    (hF₁₁ : IsGreenFlat (affGeom (ZMod 3) r) G (X₁ ∩ Y₁))
    (hF₁₂ : IsGreenFlat (affGeom (ZMod 3) r) G (X₁ ∩ Y₂)) :
    IsGreenFlat (affGeom (ZMod 3) r) G Y₁ ∨ IsGreenFlat (affGeom (ZMod 3) r) G Y₂ := by
  classical
  have hq : 3 ≤ Fintype.card (ZMod 3) := (by decide)
  by_contra hneither; push Not at hneither
  have hsR {Yi} (hYi : Yi ∈ Y) (hng : ¬ IsGreenFlat (affGeom (ZMod 3) r) G Yi)
      (hF : IsGreenFlat (affGeom (ZMod 3) r) G (X₁ ∩ Yi)) :=
    minNonTarget_cell_sdiff_right_red hq hc hG hX hY hXY hX₁ hYi
      (minNonTarget_hyperplane_red_of_not_green hq hc hG (by omega) (hY.isHyperplane hYi) hng) hF
  have hY₁_R := hsR hY₁ hneither.1 hF₁₁; have hY₂_R := hsR hY₂ hneither.2 hF₁₂
  obtain ⟨X₂, ⟨hX₂, hX₂_ne⟩, X₃, ⟨hX₃, hX₃_ne⟩, hX23⟩ := exists_two_mem_sdiff_of_ncard_lt X {X₁}
    (toFinite X) (toFinite _) (by rw [hX.ncard_eq, ZMod.card 3, ncard_singleton]; omega)
  obtain ⟨e, heG, heX₁⟩ :=
    minNonTarget_exists_mem_notMem_hyperplane hc hG (by omega) (hX.isHyperplane hX₁)
  obtain ⟨f, hfG, hfX₁, hfY₁⟩ := minNonTarget_cell_green_pt hX hY hXY hX₁ hY₁ hF₁₁
  obtain ⟨g, hgG, hgX₁, hgY₂⟩ := minNonTarget_cell_green_pt hX hY hXY hX₁ hY₂ hF₁₂
  refine ternary_plane_grid_pt_contradiction hr hc hG hX hY hXY hX₁ hY₁ hY₂ h12 heX₁ hfX₁
    hfY₁ hgX₁ hgY₂ fun hrk_efg hcell ↦ ?_
  obtain ⟨p21, hp21P, hp21X, hp21Y⟩ := hcell hX₂ hY₁
  obtain ⟨p22, hp22P, hp22X, hp22Y⟩ := hcell hX₂ hY₂
  obtain ⟨p32, hp32P, hp32X, hp32Y⟩ := hcell hX₃ hY₂
  refine ⟨e, f, g, p21, p22, p32, by rintro q (rfl | rfl | rfl) <;> assumption,
    (affGeom (ZMod 3) r).subset_closure _ (subset_univ _), hrk_efg, by
      rintro q (rfl | rfl | rfl)
      exacts [hY₁_R ⟨hp21Y, part_notMem hX hX₂ hX₁ hX₂_ne hp21X⟩,
        hY₂_R ⟨hp22Y, part_notMem hX hX₂ hX₁ hX₂_ne hp22X⟩,
        hY₂_R ⟨hp32Y, part_notMem hX hX₃ hX₁ hX₃_ne hp32X⟩],
    by rintro q (rfl | rfl | rfl) <;> assumption,
    affGeom_rk_triple_of_notMem_flat (hX.isHyperplane hX₂).isFlat hp21X hp22X (fun h ↦
      part_notMem hY hY₁ hY₂ h12 hp21Y (h ▸ hp22Y)) (part_notMem hX hX₃ hX₂ hX23.symm hp32X)⟩

private lemma ternary_not_two_red_Y {X₁ : Set (Fin (r - 1) → ZMod 3)} (hX₁ : X₁ ∈ X)
    (hX₁_green : IsGreenFlat (affGeom (ZMod 3) r) G X₁) :
    ¬ 2 ≤ {H ∈ Y | IsRedFlat (affGeom (ZMod 3) r) R H}.ncard := by
  classical
  intro hge2; have hq : 3 ≤ Fintype.card (ZMod 3) := (by decide)
  obtain ⟨Y₁, ⟨hY₁, hY₁_red⟩, Y₂, ⟨hY₂, hY₂_red⟩, h12⟩ :=
    (one_lt_ncard (toFinite {H ∈ Y | IsRedFlat (affGeom (ZMod 3) r) R H})).mp (by omega)
  obtain ⟨Y₃, hY₃, hY₃_ne⟩ := exists_mem_sdiff_of_ncard_lt Y {Y₁, Y₂} (toFinite _)
    (by rw [hY.ncard_eq, ZMod.card 3, ncard_pair h12]; omega)
  have h13 : Y₁ ≠ Y₃ := (hY₃_ne <| .inl ·.symm); have h23 : Y₂ ≠ Y₃ := (hY₃_ne <| .inr ·.symm)
  obtain ⟨X₂, ⟨hX₂, hX₂_ne⟩, X₃, ⟨hX₃, hX₃_ne⟩, hX23⟩ := exists_two_mem_sdiff_of_ncard_lt X {X₁}
    (toFinite X) (toFinite _) (by rw [hX.ncard_eq, ZMod.card 3, ncard_singleton]; omega)
  obtain ⟨g, hgG, hgX₁⟩ :=
    minNonTarget_exists_mem_notMem_hyperplane hc hG (by omega) (hX.isHyperplane hX₁)
  have hcore {Ya Yb : Set _} (hYa : Ya ∈ Y) (hYb : Yb ∈ Y) (hab : Ya ≠ Yb) (ha3 : Ya ≠ Y₃)
      (hb3 : Yb ≠ Y₃) (hYa_red : IsRedFlat (affGeom (ZMod 3) r) R Ya)
      (hF1b_red : IsRedFlat (affGeom (ZMod 3) r) R (X₁ ∩ Yb)) : False := by
    have hF1a_gr := minNonTarget_cell_green_of_red_adj hq hc hG hX hY hXY hX₁ hYa hYb hab
      hX₁_green hF1b_red
    have hX₁_G := minNonTarget_cell_sdiff_left_red hq hc.symm
      (hc.isMinimalNonTarget_affGeom_iff.mp hG) hX hY hXY hX₁ hYb
      (isRedFlat_iff_isGreenFlat.mpr hX₁_green) (isRedFlat_iff_isGreenFlat.mp hF1b_red)
    have hYa_R := minNonTarget_cell_sdiff_right_red hq hc hG hX hY hXY hX₁ hYa hYa_red hF1a_gr
    obtain ⟨e, heG, heX₁, heYa⟩ := minNonTarget_cell_green_pt hX hY hXY hX₁ hYa hF1a_gr
    obtain ⟨f, hfR, hfX₁, hfYb⟩ := minNonTarget_cell_green_pt hX hY hXY hX₁ hYb
      (isRedFlat_iff_isGreenFlat.mp hF1b_red)
    refine ternary_plane_grid_pt_contradiction hr hc hG hX hY hXY hX₁ hYa hYb hab hgX₁ heX₁
      heYa hfX₁ hfYb fun _ hcell ↦ ?_
    obtain ⟨p2a, hp2aP, hp2aX, hp2aY⟩ := hcell hX₂ hYa
    obtain ⟨p3a, hp3aP, hp3aX, hp3aY⟩ := hcell hX₃ hYa
    obtain ⟨p13, hp13P, hp13X, hp13Y⟩ := hcell hX₁ hY₃
    have hcl := (affGeom (ZMod 3) r).subset_closure {g, e, f} (subset_univ _)
    refine ⟨g, e, p13, p2a, p3a, f,
      by rintro q (rfl | rfl | rfl); exacts [hgG, heG,
        hX₁_G ⟨hp13X, part_notMem hY hY₃ hYb hb3.symm hp13Y⟩],
      by rintro q (rfl | rfl | rfl); exacts [hcl (by simp), hcl (by simp), hp13P], ?_,
      by rintro q (rfl | rfl | rfl); exacts [hYa_R ⟨hp2aY, part_notMem hX hX₂ hX₁ hX₂_ne hp2aX⟩,
        hYa_R ⟨hp3aY, part_notMem hX hX₃ hX₁ hX₃_ne hp3aX⟩, hfR],
      by rintro q (rfl | rfl | rfl); exacts [hp2aP, hp3aP, hcl (by simp)],
      affGeom_rk_triple_of_notMem_flat (hY.isHyperplane hYa).isFlat hp2aY hp3aY
        (fun h ↦ part_notMem hX hX₂ hX₃ hX23 hp2aX (h ▸ hp3aX))
        (part_notMem hY hYb hYa hab.symm hfYb)⟩
    · rw [show ({g, e, p13} : Set _) = {e, p13, g} by ext; simp [or_comm, or_left_comm]]
      exact affGeom_rk_triple_of_notMem_flat (hX.isHyperplane hX₁).isFlat heX₁ hp13X
        (fun h ↦ part_notMem hY hYa hY₃ ha3 heYa (h ▸ hp13Y)) hgX₁
  have hnotg {Yi} (hYi : Yi ∈ Y) (hRd : IsRedFlat (affGeom (ZMod 3) r) R Yi)
      (hGr : IsGreenFlat (affGeom (ZMod 3) r) G Yi) : False :=
    (minNonTarget_hyperplane_dich hq hc hG (by omega) (hY.isHyperplane hYi)).elim
      (·.2 hRd) (·.2 hGr)
  rcases minNonTarget_cell_dich hq hc hG hX hY hXY hX₁ hY₁ with ⟨hg1, _⟩ | ⟨hr1, _⟩
  · refine hcore hY₁ hY₂ h12 h13 h23 hY₁_red (Or.resolve_left (minNonTarget_cell_dich hq hc hG hX
      hY hXY hX₁ hY₂) fun ⟨hg2, _⟩ ↦ (ternaryAffMinimalNonTarget_sublemma_case1 hr hc hG hX hY
        hXY hX₁ hY₁ hY₂ h12 hg1 hg2).elim (hnotg hY₁ hY₁_red) (hnotg hY₂ hY₂_red)).1
  · exact hcore hY₂ hY₁ h12.symm h23 h13 hY₂_red hr1

/-- **Ternary Affine Sublemma (`\label{q32h}`)**: in a rank-`r` (`4 ≤ r`) minimal non-target
`2`-coloring `(G, R)` of `affGeom (ZMod 3) r` with disjoint hyperplane partitions `X` and `Y`
such that `X₁ ∈ X` is green and `X₂ ∈ X` is red, `Y` cannot contain at least two red hyperplanes
and cannot contain at least two green hyperplanes. -/
theorem ternaryAffMinimalNonTarget_sublemma_not_two_same_color
    {X₁ X₂ : Set (Fin (r - 1) → ZMod 3)}
    (hX₁ : X₁ ∈ X) (hX₂ : X₂ ∈ X) (hX₁_green : IsGreenFlat (affGeom (ZMod 3) r) G X₁)
    (hX₂_red : IsRedFlat (affGeom (ZMod 3) r) R X₂) :
    ¬ 2 ≤ {H ∈ Y | IsRedFlat (affGeom (ZMod 3) r) R H}.ncard ∧
      ¬ 2 ≤ {H ∈ Y | IsGreenFlat (affGeom (ZMod 3) r) G H}.ncard :=
  ⟨ternary_not_two_red_Y hr hc hG hX hY hXY hX₁ hX₁_green, by
    simpa only [isRedFlat_iff_isGreenFlat] using ternary_not_two_red_Y hr hc.symm
      (hc.isMinimalNonTarget_affGeom_iff.mp hG) hX hY hXY hX₂
      (isRedFlat_iff_isGreenFlat.mp hX₂_red)⟩
end

/-- No `2`-coloring `(G, R)` of `affGeom (ZMod 3) r` whose green restriction avoids the six
rank-`3` obstructions `unif 3 3`, `unif 3 4`, `(unif 2 3).sum (unif 1 1)`,
`twoSumSum (unif 2 3) (unif 2 4) 0 0`, `parallelConnSum (unif 2 3) (unif 2 3) 0 0`, and
`whirl 3` as induced restrictions can make `G` a minimal non-target. -/
theorem not_ternaryAffMinimalNonTarget {r : ℕ} {G R : Set (Fin (r - 1) → ZMod 3)}
    (hc : TwoColoring (affGeom (ZMod 3) r) G R)
    (h1 : ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction (unif 3 3))
    (h2 : ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction (unif 3 4))
    (h3 : ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction ((unif 2 3).sum (unif 1 1)))
    (h4 : ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction
      (twoSumSum (unif 2 3) (unif 2 4) 0 0))
    (h5 : ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction
      (parallelConnSum (unif 2 3) (unif 2 3) 0 0))
    (h6 : ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction (whirl 3)) :
    ¬ IsMinimalNonTarget (affGeom (ZMod 3) r) G := by
  intro hG; rcases eq_or_lt_of_le (ternaryAffMinimalNonTarget_three_le_r hG) with rfl | hr4
  · obtain ⟨_, hrkG, hrkR⟩ := affMinimalNonTarget_rk_compl_eq hc hG
    rcases ternaryAffGeom_rank_three_dichotomy hc hrkG hrkR with h | h | h | h | h | h
    exacts [h1 h.hasInducedRestriction, h2 h.hasInducedRestriction, h3 h.hasInducedRestriction,
      h4 h.hasInducedRestriction, h5 h.hasInducedRestriction, h6 h.hasInducedRestriction]
  · have hq : 3 ≤ Fintype.card (ZMod 3) := by decide
    obtain ⟨X₁, X₂, hX₁, hX₂, hX₁_red, hX₂_green, hdisjX⟩ :=
      qaryAffMinimalNonTarget_exists_disjoint_red_green_hyperplanes hq hc hG
    obtain ⟨X, hX, hX₁X, hX₂X⟩ := exists_hyperplanePartition_of_disjoint_hyperplanes hX₁ hX₂
      (affGeom_hyperplane_nonempty (by omega) hX₁) (affGeom_hyperplane_nonempty (by omega) hX₂)
      hdisjX
    obtain ⟨Y, hY, hXY⟩ := exists_disjoint_hyperplanePartition (by omega : 3 ≤ r) hX
    have := partition_green_red_split hq hc hG hY; rw [ZMod.card 3] at this
    obtain ⟨hnr, hng⟩ := ternaryAffMinimalNonTarget_sublemma_not_two_same_color hr4 hc hG
      hX hY hXY hX₂X hX₁X hX₂_green hX₁_red; omega

/-- **Theorem 1.4 (`\label{affinetargetq3}`)**: for any `2`-coloring `(G, R)` of
`affGeom (ZMod 3) r`, `G` is an affine target iff `(affGeom (ZMod 3) r) ↾ G` avoids `unif 3 3`,
`unif 3 4`, `(unif 2 3).sum (unif 1 1)`, `twoSumSum (unif 2 3) (unif 2 4) 0 0`,
`parallelConnSum (unif 2 3) (unif 2 3) 0 0`, and `whirl 3` as induced restrictions. -/
theorem ternaryAffTarget_iff {r : ℕ} {G R : Set (Fin (r - 1) → ZMod 3)}
    (hc : TwoColoring (affGeom (ZMod 3) r) G R) :
    IsFlatTarget (affGeom (ZMod 3) r) G ↔
      ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction (unif 3 3) ∧
      ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction (unif 3 4) ∧
      ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction ((unif 2 3).sum (unif 1 1)) ∧
      ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction (twoSumSum (unif 2 3) (unif 2 4) 0 0) ∧
      ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction
        (parallelConnSum (unif 2 3) (unif 2 3) 0 0) ∧
      ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction (whirl 3) := by
  refine ⟨fun hG ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by_contra fun hnot ↦ ?_⟩
  · obtain ⟨⟨hr3, hc3⟩, ⟨hr4, hc4⟩, ⟨hr5, hc5⟩⟩ := small_ternary_obstruction_ranks
    let f {β : Type} (N : Matroid β) (hN : N.rank = 3) (hNc : N.E.ncard ≤ 5) :
        ¬ ((affGeom (ZMod 3) r) ↾ G).HasInducedRestriction N := fun hIR ↦ by
      obtain ⟨_, _, H, _, _, _, _, _, hRH, _⟩ := ternary_rank3_restriction_hyp hc hG hN hIR
      have := ncard_le_ncard hRH (toFinite H); omega
    exact ⟨f (unif 3 3) (by simp) (by rw [unif_ground, univ_fin_ncard]; decide),
      f (unif 3 4) (by simp) (by rw [unif_ground, univ_fin_ncard]; decide),
      f _ hr3 hc3, f _ hr4 hc4, f _ hr5 hc5, not_hasInducedRestriction_whirl_three hc hG⟩
  · obtain ⟨d, G', R', hc', hmin', hIR⟩ :=
      exists_minimalNonTarget_affGeom_of_not_isFlatTarget hnot
    exact not_ternaryAffMinimalNonTarget hc' (h1 ∘ hIR.trans) (h2 ∘ hIR.trans) (h3 ∘ hIR.trans)
      (h4 ∘ hIR.trans) (h5 ∘ hIR.trans) (h6 ∘ hIR.trans) hmin'

end TernaryTargets

/-! ### 3. `q`-ary (`|K| ≥ 4`) Affine Sublemmas and Theorem 1.5 (`affinetargetsq4`) -/

section QaryTargets

/-- If `G` is an affine target of `affGeom K r` over a finite field `K` (`4 ≤ Fintype.card K`),
then `(affGeom K r) ↾ G` does not have `unif 2 m` as an induced restriction for any `m` with
`2 ≤ m` and `m + 2 ≤ Fintype.card K`. -/
theorem qaryAffTarget_not_hasInducedRestriction {K : Type*} [Field K] [Fintype K]
    (hq : 4 ≤ Fintype.card K) {r m : ℕ} {G R : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hG : IsFlatTarget (affGeom K r) G)
    (hm2 : 2 ≤ m) (hmq : m + 2 ≤ Fintype.card K) :
    ¬ ((affGeom K r) ↾ G).HasInducedRestriction (unif 2 m) := fun hIR ↦ by
  obtain ⟨G', R', hc', ⟨e⟩, hrkR'⟩ := exists_affGeom_restriction_of_hasInducedRestriction
    (d := 2) (by omega) hc hG (by rw [unif_rank_eq]; omega) (by omega) hIR
  have hG'c := (e.ncard_image Subset.rfl).symm
  rw [e.image_ground, restrict_ground_eq, unif_ground, univ_fin_ncard] at hG'c
  have hsum := twoColoring_ncard_add hc'; simp at hsum
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard (toFinite R')).mp (by omega : 1 < R'.ncard)
  have := affGeom_rk_pair (K := K) (r := 2) hab
  have := (affGeom K 2).rk_mono (pair_subset ha hb); omega
section
variable {K : Type*} [Field K] [Fintype K] (hq : 4 ≤ Fintype.card K) {r : ℕ}
  {G R : Set (Fin (r - 1) → K)} (hc : TwoColoring (affGeom K r) G R)
  (hG : IsMinimalNonTarget (affGeom K r) G) (hno : ∀ m, 2 ≤ m → m + 2 ≤ Fintype.card K →
    ¬ ((affGeom K r) ↾ G).HasInducedRestriction (unif 2 m))
  {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
  (hY : IsHyperplanePartition K r Y) (hXY : Disjoint X Y)
include hq hc hG hno hX hY hXY
private lemma qary_mixed_Y_has_green {X₂ : Set (Fin (r - 1) → K)} (hX₂ : X₂ ∈ X)
    (hX₂_green : IsGreenFlat (affGeom K r) G X₂) :
    ∃ H ∈ Y, IsGreenFlat (affGeom K r) G H := by
  classical
  have hr3 := hX.three_le_r_of_disjoint hY hXY
  have hq3 : 3 ≤ Fintype.card K := by omega
  by_contra hnoG; push Not at hnoG
  have hY_red H (hH : H ∈ Y) := minNonTarget_hyperplane_red_of_not_green hq3 hc hG (by omega)
    (hY.isHyperplane hH) (hnoG H hH)
  obtain ⟨e, heG, heX₂⟩ :=
    minNonTarget_exists_mem_notMem_hyperplane hc hG (by omega) (hX.isHyperplane hX₂)
  obtain ⟨Xe, ⟨hXe, heXe⟩, _⟩ := hX.exists_unique_mem e
  obtain ⟨Yq, ⟨hYq, heYq⟩, _⟩ := hY.exists_unique_mem e
  have hX₂Yq_red : IsRedFlat (affGeom K r) R (X₂ ∩ Yq) :=
    ((minNonTarget_cell_dich hq3 hc hG hX hY hXY hX₂ hYq).resolve_left fun ⟨hgr, _⟩ ↦
      hc.disjoint.le_bot ⟨heG, minNonTarget_cell_sdiff_right_red hq3 hc hG hX hY hXY hX₂ hYq
        (hY_red Yq hYq) hgr ⟨heYq, heX₂⟩⟩).1
  have hY_sdiff_R H (hH : H ∈ Y) (hne : H ≠ Yq) :=
    let hgr := minNonTarget_cell_green_of_red_adj hq3 hc hG hX hY hXY hX₂ hH hYq hne hX₂_green
      hX₂Yq_red
    And.intro hgr (minNonTarget_cell_sdiff_right_red hq3 hc hG hX hY hXY hX₂ hH (hY_red H hH) hgr)
  obtain ⟨Y₁, hY₁, h1q⟩ := exists_mem_sdiff_of_ncard_lt Y {Yq} (toFinite _)
    (by rw [hY.ncard_eq, ncard_singleton]; omega)
  obtain ⟨f, hfG, hfX₂, hfY₁⟩ :=
    minNonTarget_cell_green_pt hX hY hXY hX₂ hY₁ (hY_sdiff_R Y₁ hY₁ h1q).1
  obtain ⟨Y₂, ⟨hY₂, hY₂_ne⟩, Y₃, ⟨hY₃, hY₃_ne⟩, h23⟩ := exists_two_mem_sdiff_of_ncard_lt Y
    {Yq, Y₁} (toFinite Y) (toFinite _) (by rw [hY.ncard_eq, ncard_pair (Ne.symm h1q)]; omega)
  have hpt {Yt} (hYt : Yt ∈ Y) (hne : Yt ∉ ({Yq, Y₁} : Set _)) := grid_line_pt_Y hX hY hXe hX₂
    (fun h ↦ heX₂ (h ▸ heXe)) hYq hY₁ (Ne.symm h1q) ⟨heXe, heYq⟩ ⟨hfX₂, hfY₁⟩ hYt
    (fun h ↦ hne (.inl h)) fun h ↦ hne (.inr h)
  obtain ⟨r₂, hr₂L, hr₂Y₂, -, hr₂n⟩ := hpt hY₂ hY₂_ne
  obtain ⟨r₃, hr₃L, hr₃Y₃, -, hr₃n⟩ := hpt hY₃ hY₃_ne
  have hcl := (affGeom K r).subset_closure {e, f} (subset_univ _)
  exact not_two_green_two_red_closure_pair hc hno e f (fun h ↦ heX₂ (h ▸ hfX₂)) heG
    (hcl (mem_insert e _)) hfG (hcl (mem_insert_of_mem e rfl)) (fun h ↦ heX₂ (h ▸ hfX₂))
    ((hY_sdiff_R Y₂ hY₂ (fun h ↦ hY₂_ne (.inl h))).2 ⟨hr₂Y₂, hr₂n⟩) hr₂L
    ((hY_sdiff_R Y₃ hY₃ (fun h ↦ hY₃_ne (.inl h))).2 ⟨hr₃Y₃, hr₃n⟩) hr₃L
    fun h ↦ part_notMem hY hY₂ hY₃ h23 hr₂Y₂ (h ▸ hr₃Y₃)

/-- **$q$-ary Affine Sublemma (`\label{affinesame}`)**: in a `q`-ary (`4 ≤ Fintype.card K`)
minimal affine-non-target `2`-coloring `(G, R)` with disjoint hyperplane partitions `X` and `Y`
where `X₁ ∈ X` is red and `X₂ ∈ X` is green, `Y` contains at least one green hyperplane and at
least one red hyperplane. -/
theorem qaryAffMinimalNonTarget_sublemma_mixed_Y {X₁ X₂ : Set (Fin (r - 1) → K)}
    (hX₁ : X₁ ∈ X) (hX₂ : X₂ ∈ X) (hX₁_red : IsRedFlat (affGeom K r) R X₁)
    (hX₂_green : IsGreenFlat (affGeom K r) G X₂) :
    (∃ H ∈ Y, IsGreenFlat (affGeom K r) G H) ∧ (∃ H ∈ Y, IsRedFlat (affGeom K r) R H) :=
  ⟨qary_mixed_Y_has_green hq hc hG hno hX hY hXY hX₂ hX₂_green, by
    simpa only [isRedFlat_iff_isGreenFlat] using qary_mixed_Y_has_green hq hc.symm
      (hc.isMinimalNonTarget_affGeom_iff.mp hG) (twoColoring_compl_no_unif_two hc hno)
      hX hY hXY hX₁ (isRedFlat_iff_isGreenFlat.mp hX₁_red)⟩

private lemma qary_2green2red_helper {X₁ X₂ Y₁ Y₂ Y₃ Y₄ : Set (Fin (r - 1) → K)}
    (hX₁ : X₁ ∈ X) (hX₂ : X₂ ∈ X) (hX12 : X₁ ≠ X₂) (hY₁ : Y₁ ∈ Y) (hY₂ : Y₂ ∈ Y)
    (hY₃ : Y₃ ∈ Y) (hY₄ : Y₄ ∈ Y) (h12 : Y₁ ≠ Y₂) (h13 : Y₁ ≠ Y₃) (h14 : Y₁ ≠ Y₄)
    (h24 : Y₂ ≠ Y₄) (h34 : Y₃ ≠ Y₄) (hX₁_red : IsRedFlat (affGeom K r) R X₁)
    (hY₁_green : IsGreenFlat (affGeom K r) G Y₁) (hY₂_green : IsGreenFlat (affGeom K r) G Y₂)
    (hY₃_red : IsRedFlat (affGeom K r) R Y₃) (hF12_red : IsRedFlat (affGeom K r) R (X₁ ∩ Y₂))
    (hF23_gr : IsGreenFlat (affGeom K r) G (X₂ ∩ Y₃)) : Y₁ \ (X₁ ∪ X₂) ⊆ G := by
  have hq3 : 3 ≤ Fintype.card K := by omega
  have hY₂_G := minNonTarget_cell_sdiff_right_green hq3 hc hG hX hY hXY hX₁ hY₂ hY₂_green hF12_red
  have hY₃_R := minNonTarget_cell_sdiff_right_red hq3 hc hG hX hY hXY hX₂ hY₃ hY₃_red hF23_gr
  have hnot_both : ¬ (IsGreenFlat (affGeom K r) G (X₁ ∩ Y₁) ∧
      IsGreenFlat (affGeom K r) G (X₂ ∩ Y₁)) := fun ⟨hF11_gr, hF21_gr⟩ ↦ by
    obtain ⟨⟨e, heX₁, heY₄⟩, -, -⟩ := hX.cell_nonempty_and_rk hY hXY hX₁ hY₄
    have heR : e ∈ R := minNonTarget_cell_sdiff_left_red hq3 hc hG hX hY hXY hX₁ hY₁ hX₁_red
      hF11_gr ⟨heX₁, part_notMem hY hY₄ hY₁ h14.symm heY₄⟩
    obtain ⟨f, hfG, hfX₂, hfY₁⟩ := minNonTarget_cell_green_pt hX hY hXY hX₂ hY₁ hF21_gr
    have hpt {H₂ : Set _} :=
      grid_line_pt_Y hX hY hX₁ hX₂ hX12 hY₄ hY₁ h14.symm ⟨heX₁, heY₄⟩ ⟨hfX₂, hfY₁⟩ (H₂ := H₂)
    obtain ⟨g, hgL, hgY₂, hg_nX₁, -⟩ := hpt hY₂ h24 h12.symm
    obtain ⟨r₀, hr₀L, hr₀Y₃, -, hr₀_nX₂⟩ := hpt hY₃ h34 h13.symm
    have hcl := (affGeom K r).subset_closure {e, f} (subset_univ _)
    exact not_two_green_two_red_closure_pair hc hno e f
      (fun h ↦ part_notMem hX hX₁ hX₂ hX12 heX₁ (h ▸ hfX₂))
      (hY₂_G ⟨hgY₂, hg_nX₁⟩) hgL hfG (hcl (mem_insert_of_mem e rfl))
      (fun h ↦ part_notMem hY hY₂ hY₁ h12.symm hgY₂ (h ▸ hfY₁))
      (hY₃_R ⟨hr₀Y₃, hr₀_nX₂⟩) hr₀L heR (hcl (mem_insert e _))
      fun h ↦ part_notMem hY hY₃ hY₄ h34 hr₀Y₃ (h ▸ heY₄)
  have hsub_G {H₁ : Set _} (hH₁ : H₁ ∈ X) (hng : ¬ IsGreenFlat (affGeom K r) G (H₁ ∩ Y₁)) :
      Y₁ \ H₁ ⊆ G := minNonTarget_cell_sdiff_right_green hq3 hc hG hX hY hXY hH₁ hY₁ hY₁_green
    (Or.resolve_left (minNonTarget_cell_dich hq3 hc hG hX hY hXY hH₁ hY₁) fun h ↦ hng h.1).1
  by_cases hF11 : IsGreenFlat (affGeom K r) G (X₁ ∩ Y₁)
  · exact fun _ ⟨h1, hU⟩ ↦ hsub_G hX₂ (fun h ↦ hnot_both ⟨hF11, h⟩) ⟨h1, fun hm ↦ hU (.inr hm)⟩
  · exact fun _ ⟨h1, hU⟩ ↦ hsub_G hX₁ hF11 ⟨h1, fun hm ↦ hU (.inl hm)⟩

/-- **$q$-ary Affine Sublemma (`\label{2green2red}`)**: in a `q`-ary (`4 ≤ Fintype.card K`)
minimal affine-non-target `2`-coloring `(G, R)` with disjoint hyperplane partitions `X` and `Y`
where `X₁ ∈ X` is red and `X₂ ∈ X` is green, `Y` cannot contain at least two green hyperplanes
and at least two red hyperplanes simultaneously. -/
theorem qaryAffMinimalNonTarget_sublemma_not_two_green_two_red_Y {X₁ X₂ : Set (Fin (r - 1) → K)}
    (hX₁ : X₁ ∈ X) (hX₂ : X₂ ∈ X) (hX₁_red : IsRedFlat (affGeom K r) R X₁)
    (hX₂_green : IsGreenFlat (affGeom K r) G X₂) :
    ¬ (2 ≤ {H ∈ Y | IsGreenFlat (affGeom K r) G H}.ncard ∧
        2 ≤ {H ∈ Y | IsRedFlat (affGeom K r) R H}.ncard) := by
  classical
  rintro ⟨hG2, hR2⟩
  have hr3 := hX.three_le_r_of_disjoint hY hXY; have hq3 : 3 ≤ Fintype.card K := by omega
  have hX12 : X₁ ≠ X₂ := fun hEq ↦ (minNonTarget_hyperplane_dich hq3 hc hG (by omega)
    (hX.isHyperplane hX₁)).elim (·.2 hX₁_red) (·.2 (hEq ▸ hX₂_green))
  obtain ⟨Ya, ⟨hYa, hYa_gr⟩, Yb, ⟨hYb, hYb_gr⟩, hab⟩ :=
    (one_lt_ncard (toFinite {H ∈ Y | IsGreenFlat (affGeom K r) G H})).mp (by omega)
  obtain ⟨Yc, ⟨hYc, hYc_rd⟩, Yd, ⟨hYd, hYd_rd⟩, hcd⟩ :=
    (one_lt_ncard (toFinite {H ∈ Y | IsRedFlat (affGeom K r) R H})).mp (by omega)
  have hY_disj {Ha Hb : Set _} (hHa : Ha ∈ Y) (hGr : IsGreenFlat (affGeom K r) G Ha)
      (hRd : IsRedFlat (affGeom K r) R Hb) : Ha ≠ Hb := fun hEq ↦
    (minNonTarget_hyperplane_dich hq3 hc hG (by omega) (hY.isHyperplane hHa)).elim
      (·.2 (hEq ▸ hRd)) (·.2 hGr)
  obtain ⟨Y₁, Y₂, hY₁, hY₂, h12, hY₁_gr, hY₂_gr, hF12_red⟩ : ∃ Y₁ Y₂, Y₁ ∈ Y ∧ Y₂ ∈ Y ∧
      Y₁ ≠ Y₂ ∧ IsGreenFlat (affGeom K r) G Y₁ ∧ IsGreenFlat (affGeom K r) G Y₂ ∧
      IsRedFlat (affGeom K r) R (X₁ ∩ Y₂) :=
    (minNonTarget_cell_dich hq3 hc hG hX hY hXY hX₁ hYb).elim
      (fun h ↦ ⟨Yb, Ya, hYb, hYa, hab.symm, hYb_gr, hYa_gr,
        minNonTarget_cell_red_of_green_adj hq3 hc hG hX hY hXY hX₁ hYa hYb hab hX₁_red h.1⟩)
      (fun h ↦ ⟨Ya, Yb, hYa, hYb, hab, hYa_gr, hYb_gr, h.1⟩)
  obtain ⟨Y₃, Y₄, hY₃, hY₄, h34, hY₃_rd, hY₄_rd, hF23_gr⟩ : ∃ Y₃ Y₄, Y₃ ∈ Y ∧ Y₄ ∈ Y ∧
      Y₃ ≠ Y₄ ∧ IsRedFlat (affGeom K r) R Y₃ ∧ IsRedFlat (affGeom K r) R Y₄ ∧
      IsGreenFlat (affGeom K r) G (X₂ ∩ Y₃) :=
    (minNonTarget_cell_dich hq3 hc hG hX hY hXY hX₂ hYc).elim
      (fun h ↦ ⟨Yc, Yd, hYc, hYd, hcd, hYc_rd, hYd_rd, h.1⟩)
      (fun h ↦ ⟨Yd, Yc, hYd, hYc, hcd.symm, hYd_rd, hYc_rd,
        minNonTarget_cell_green_of_red_adj hq3 hc hG hX hY hXY hX₂ hYd hYc hcd.symm
          hX₂_green h.1⟩)
  have h13 := hY_disj hY₁ hY₁_gr hY₃_rd; have h14 := hY_disj hY₁ hY₁_gr hY₄_rd
  have h24 := hY_disj hY₂ hY₂_gr hY₄_rd
  have hY₁_G := qary_2green2red_helper hq hc hG hno hX hY hXY hX₁ hX₂ hX12 hY₁ hY₂ hY₃ hY₄
    h12 h13 h14 h24 h34 hX₁_red hY₁_gr hY₂_gr hY₃_rd hF12_red hF23_gr
  have hY₄_R : Y₄ \ (X₂ ∪ X₁) ⊆ R := qary_2green2red_helper hq hc.symm
    (hc.isMinimalNonTarget_affGeom_iff.mp hG) (twoColoring_compl_no_unif_two hc hno) hX hY hXY
    hX₂ hX₁ hX12.symm hY₄ hY₃ hY₂ hY₁ h34.symm h24.symm h14.symm h13.symm h12.symm
    (isRedFlat_iff_isGreenFlat.mpr hX₂_green) (isRedFlat_iff_isGreenFlat.mp hY₄_rd)
    (isRedFlat_iff_isGreenFlat.mp hY₃_rd) (isRedFlat_iff_isGreenFlat.mpr hY₂_gr)
    (isRedFlat_iff_isGreenFlat.mpr hF23_gr) (isRedFlat_iff_isGreenFlat.mp hF12_red)
  obtain ⟨X₃, hX₃, hX₃_ne⟩ := exists_mem_sdiff_of_ncard_lt X {X₁, X₂} (toFinite _)
    (by rw [hX.ncard_eq, ncard_pair hX12]; omega)
  have hX31 : X₃ ≠ X₁ := fun h ↦ hX₃_ne (.inl h); have hX32 : X₃ ≠ X₂ := fun h ↦ hX₃_ne (.inr h)
  have hrkX₃ := affGeom_hyperplane_rk (by omega) (hX.isHyperplane hX₃)
  have hX₃_color {C D : Set _} (hcD : TwoColoring (affGeom K r) C D)
      (hCD : IsMinimalNonTarget (affGeom K r) C) {Ya Yb Xb : Set _} (hYa : Ya ∈ Y)
      (hYb : Yb ∈ Y) (hab : Ya ≠ Yb) (hXb : Xb ∈ X) (h3b : X₃ ≠ Xb)
      (hYa_C : Ya \ (X₁ ∪ X₂) ⊆ C) (hYb_C : IsGreenFlat (affGeom K r) C Yb)
      (hF_D : IsRedFlat (affGeom K r) D (Xb ∩ Yb)) : IsGreenFlat (affGeom K r) C X₃ := by
    obtain ⟨_, hfl, hrk⟩ := hX.cell_nonempty_and_rk hY hXY hX₃ hYa
    obtain ⟨⟨p, hpX₃, hpYb⟩, _, _⟩ := hX.cell_nonempty_and_rk hY hXY hX₃ hYb
    exact isGreenFlat_of_subflat_mem_sdiff (hX.isHyperplane hX₃).isFlat
      (IsGreenFlat.of_subset hfl fun _ ⟨hx3, hxa⟩ ↦ hYa_C ⟨hxa, fun hm ↦ hm.elim
        (part_notMem hX hX₃ hX₁ hX31 hx3) (part_notMem hX hX₃ hX₂ hX32 hx3)⟩)
      inter_subset_left (by omega) (minNonTarget_cell_sdiff_right_green hq3 hcD hCD hX hY hXY hXb
        hYb hYb_C hF_D ⟨hpYb, part_notMem hX hX₃ hXb h3b hpX₃⟩)
      hpX₃ fun hm ↦ part_notMem hY hYb hYa hab.symm hpYb hm.2
  have hX₃_gr := hX₃_color hc hG hY₁ hY₂ h12 hX₁ hX31 hY₁_G hY₂_gr hF12_red
  have hX₃_rd := isRedFlat_iff_isGreenFlat.mpr (hX₃_color hc.symm
    (hc.isMinimalNonTarget_affGeom_iff.mp hG) hY₄ hY₃ h34.symm hX₂ hX32
    (fun _ ⟨h4, hU⟩ ↦ hY₄_R ⟨h4, fun hm ↦ hU hm.symm⟩)
    (isRedFlat_iff_isGreenFlat.mp hY₃_rd) (isRedFlat_iff_isGreenFlat.mpr hF23_gr))
  exact (minNonTarget_hyperplane_dich hq3 hc hG (by omega) (hX.isHyperplane hX₃)).elim
    (·.2 hX₃_rd) (·.2 hX₃_gr)

private lemma qary_not_unique_red_Y {X₁ : Set (Fin (r - 1) → K)} (hX₁ : X₁ ∈ X)
    (hX₁_red : IsRedFlat (affGeom K r) R X₁) :
    {H ∈ Y | IsRedFlat (affGeom K r) R H}.ncard ≠ 1 := by
  classical
  intro hc1; have hr3 := hX.three_le_r_of_disjoint hY hXY
  have hq3 : 3 ≤ Fintype.card K := by omega
  obtain ⟨Y₁, hY₁_eq⟩ := ncard_eq_one.mp hc1
  obtain ⟨hY₁, hY₁_red⟩ : Y₁ ∈ {H ∈ Y | IsRedFlat (affGeom K r) R H} := hY₁_eq ▸ mem_singleton Y₁
  have hY_green H (hH : H ∈ Y) (hne : H ≠ Y₁) : IsGreenFlat (affGeom K r) G H :=
    (Or.resolve_right (minNonTarget_hyperplane_dich hq3 hc hG (by omega) (hY.isHyperplane hH))
      fun h ↦ hne (mem_singleton_iff.mp (hY₁_eq ▸ ⟨hH, h.1⟩))).1
  by_cases hhex : ∃ Y₂ ∈ Y \ {Y₁}, IsGreenFlat (affGeom K r) G (X₁ ∩ Y₂)
  · obtain ⟨Y₂, ⟨hY₂, hY₂_ne⟩, hF12_gr⟩ := hhex; have h12 : Y₁ ≠ Y₂ := fun h ↦ hY₂_ne h.symm
    have hX₁_R := minNonTarget_cell_sdiff_left_red hq3 hc hG hX hY hXY hX₁ hY₂ hX₁_red hF12_gr
    have hYk_G Yk (hYk : Yk ∈ Y) (hne1 : Yk ≠ Y₁) (hne2 : Yk ≠ Y₂) :=
      minNonTarget_cell_sdiff_right_green hq3 hc hG hX hY hXY hX₁ hYk (hY_green Yk hYk hne1)
        (minNonTarget_cell_red_of_green_adj hq3 hc hG hX hY hXY hX₁ hYk hY₂ hne2 hX₁_red hF12_gr)
    have hgrid {Ha Hb Ya Yb : Set _} (hHa : Ha ∈ X) (hHb : Hb ∈ X) (hHab : Ha ≠ Hb)
        (hYa : Ya ∈ Y) (hYb : Yb ∈ Y) (hYab : Ya ≠ Yb)
        (hYp : Ya = Y₁ ∧ Yb = Y₂ ∨ Ya = Y₂ ∧ Yb = Y₁) {e f : Fin (r - 1) → K}
        (heR : e ∈ R) (he : e ∈ Ha ∧ e ∈ Ya) (heX₁ : e ∉ X₁)
        (hfG : f ∈ G) (hf : f ∈ Hb ∧ f ∈ Yb) (hfX₁ : f ∉ X₁) : False := by
      have hline {H₁ H₂} (h1 : H₁ ∈ X) (h2 : H₂ ∈ Y) := affGeom_grid_line_inter_ncard_of_mem_cells
        hX hY hHa hHb hHab hYa hYb hYab he hf h1 h2
      obtain ⟨p₁, hp₁L, hp₁X₁, hp₁_nYa, hp₁_nYb⟩ := grid_line_pt_Y hY hX hYa hYb hYab hHa hHb
        hHab ⟨he.2, he.1⟩ ⟨hf.2, hf.1⟩ hX₁ (fun h ↦ heX₁ (h ▸ he.1)) fun h ↦ hfX₁ (h ▸ hf.1)
      obtain ⟨Yp', ⟨hYp', hp₁Yp'⟩, _⟩ := hY.exists_unique_mem p₁
      obtain ⟨Yk, hYk, hYk_ne⟩ := exists_mem_sdiff_of_ncard_lt Y {Ya, Yb, Yp'} (toFinite _) <| by
        have := (ncard_insert_le Ya {Yb, Yp'}).trans (Nat.succ_le_succ (ncard_insert_le Yb {Yp'}))
        rw [ncard_singleton] at this; rw [hY.ncard_eq]; omega
      have hkb : Yk ≠ Yb := fun h ↦ hYk_ne (.inr (.inl h))
      obtain ⟨qk, hqkL, hqkYk⟩ := nonempty_of_ncard_ne_zero
        (by rw [(hline hHa hYk).2]; omega : (_ ∩ Yk).ncard ≠ 0)
      have hqk_nX₁ := line_inter_sdiff_mem_of_not_mem hp₁L hp₁X₁ (hline hX₁ hYk).1 hqkL
        fun h ↦ part_notMem hY hYk hYp' (fun h' ↦ hYk_ne (.inr (.inr h'))) hqkYk (h ▸ hp₁Yp')
      have hne12 : Yk ≠ Y₁ ∧ Yk ≠ Y₂ := hYp.elim (fun h ↦ ⟨h.1 ▸ (hYk_ne <| .inl ·),
        h.2 ▸ hkb⟩) (fun h ↦ ⟨h.2 ▸ hkb, h.1 ▸ (hYk_ne <| .inl ·)⟩)
      have hcl := (affGeom K r).subset_closure {e, f} (subset_univ _)
      exact not_two_green_two_red_closure_pair hc hno e f
        (fun h ↦ part_notMem hY hYa hYb hYab he.2 (h ▸ hf.2))
        (hYk_G Yk hYk hne12.1 hne12.2 ⟨hqkYk, hqk_nX₁⟩) hqkL hfG (hcl (mem_insert_of_mem e rfl))
        (fun h ↦ part_notMem hY hYk hYb hkb hqkYk (h ▸ hf.2))
        (hX₁_R ⟨hp₁X₁, hYp.elim (fun h ↦ h.2 ▸ hp₁_nYb) (fun h ↦ h.1 ▸ hp₁_nYa)⟩)
        hp₁L heR (hcl (mem_insert e _)) fun h ↦ heX₁ (h ▸ hp₁X₁)
    by_cases hdiff : ∃ e ∈ R ∩ (Y₁ \ X₁), ∃ f ∈ G ∩ (Y₂ \ X₁), ∀ H ∈ X, ¬ ({e, f} : Set _) ⊆ H
    · obtain ⟨e, ⟨heR, heY₁, heX₁⟩, f, ⟨hfG, hfY₂, hfX₁⟩, hnotX⟩ := hdiff
      obtain ⟨He, ⟨hHe, heHe⟩, _⟩ := hX.exists_unique_mem e
      obtain ⟨Hf, ⟨hHf, hfHf⟩, _⟩ := hX.exists_unique_mem f
      exact hgrid hHe hHf (fun h ↦ hnotX He hHe (pair_subset heHe (h ▸ hfHf))) hY₁ hY₂ h12
        (.inl ⟨rfl, rfl⟩) heR ⟨heHe, heY₁⟩ heX₁ hfG ⟨hfHf, hfY₂⟩ hfX₁
    · push Not at hdiff
      have hpt {C Yi} (hYi : Yi ∈ Y) (hC : (affGeom K r).rk (C ∩ Yi) = (affGeom K r).rk Yi) :
          ∃ q ∈ C, q ∈ Yi ∧ q ∉ X₁ := by
        have := (hX.cell_nonempty_and_rk hY hXY hX₁ hYi).2.2
        have := affGeom_hyperplane_rk (by omega) (hY.isHyperplane hYi)
        obtain ⟨q, ⟨h1, h2⟩, h3⟩ := exists_mem_notMem_of_rk_lt (M := affGeom K r) (C := C ∩ Yi)
          (A := X₁ ∩ Yi) (by omega); exact ⟨q, h1, h2, fun hx ↦ h3 ⟨hx, h2⟩⟩
      obtain ⟨e₀, he₀R, he₀Y₁, he₀X₁⟩ := hpt hY₁ hY₁_red.rk_inter_eq
      obtain ⟨f₀, hf₀G, hf₀Y₂, hf₀X₁⟩ := hpt hY₂ (hY_green Y₂ hY₂ h12.symm).rk_inter_eq
      obtain ⟨H₀, hH₀, hsub0⟩ := hdiff e₀ ⟨he₀R, he₀Y₁, he₀X₁⟩ f₀ ⟨hf₀G, hf₀Y₂, hf₀X₁⟩
      have hH₀_ne : H₀ ≠ X₁ := fun h ↦ he₀X₁ (h ▸ hsub0 (mem_insert e₀ _))
      obtain ⟨Ha, ⟨hHa, hHa_ne⟩, Hb, ⟨hHb, hHb_ne⟩, hHab⟩ := exists_two_mem_sdiff_of_ncard_lt
        X {X₁, H₀} (toFinite X) (toFinite _) (by rw [hX.ncard_eq, ncard_pair hH₀_ne.symm]; omega)
      obtain ⟨⟨e', he'Ha, he'Y₂⟩, -, -⟩ := hX.cell_nonempty_and_rk hY hXY hHa hY₂
      obtain ⟨⟨f', hf'Hb, hf'Y₁⟩, -, -⟩ := hX.cell_nonempty_and_rk hY hXY hHb hY₁
      have he'X₁ := part_notMem hX hHa hX₁ (fun h ↦ hHa_ne (.inl h)) he'Ha
      have hf'X₁ := part_notMem hX hHb hX₁ (fun h ↦ hHb_ne (.inl h)) hf'Hb
      have huniq {H' Hu : _} (u a : _) (hH' : H' ∈ X) (hHu : Hu ∈ X) (hne : H' ≠ H₀)
          (h0 : a ∈ H₀) (ha : a ∈ Hu) (hu : u ∈ Hu) (hu' : u ∈ H') := part_notMem hX hH' hH₀ hne
        hu' (((hX.exists_unique_mem a).unique ⟨hHu, ha⟩ ⟨hH₀, h0⟩) ▸ hu)
      exact hgrid hHa hHb hHab hY₂ hY₁ h12.symm (.inr ⟨rfl, rfl⟩)
        ((hc.mem_or_mem (mem_univ e')).resolve_left fun hG' ↦
          let ⟨Hf, hHf, hs⟩ := hdiff e₀ ⟨he₀R, he₀Y₁, he₀X₁⟩ e' ⟨hG', he'Y₂, he'X₁⟩
          huniq e' e₀ hHa hHf (fun h ↦ hHa_ne (.inr h)) (hsub0 (by simp)) (hs (by simp))
            (hs (by simp)) he'Ha) ⟨he'Ha, he'Y₂⟩ he'X₁
        ((hc.mem_or_mem (mem_univ f')).resolve_right fun hR' ↦
          let ⟨He, hHe, hs⟩ := hdiff f' ⟨hR', hf'Y₁, hf'X₁⟩ f₀ ⟨hf₀G, hf₀Y₂, hf₀X₁⟩
          huniq f' f₀ hHb hHe (fun h ↦ hHb_ne (.inr h)) (hsub0 (by simp)) (hs (by simp))
            (hs (by simp)) hf'Hb) ⟨hf'Hb, hf'Y₁⟩ hf'X₁
  · push Not at hhex
    have hYk_G Yk (hYk : Yk ∈ Y) (hne1 : Yk ≠ Y₁) : Yk \ X₁ ⊆ G :=
      minNonTarget_cell_sdiff_right_green hq3 hc hG hX hY hXY hX₁ hYk (hY_green Yk hYk hne1)
        (Or.resolve_left (minNonTarget_cell_dich hq3 hc hG hX hY hXY hX₁ hYk)
          fun h ↦ hhex Yk ⟨hYk, hne1⟩ h.1).1
    obtain ⟨e, heR, heX₁⟩ := minNonTarget_exists_mem_notMem_hyperplane hc.symm
      (hc.isMinimalNonTarget_affGeom_iff.mp hG) (by omega) (hX.isHyperplane hX₁)
    obtain ⟨He, ⟨hHe, heHe⟩, _⟩ := hX.exists_unique_mem e
    have hHe_ne : He ≠ X₁ := fun h ↦ heX₁ (h ▸ heHe)
    obtain ⟨Ye, ⟨hYe, heYe⟩, _⟩ := hY.exists_unique_mem e
    have heY₁ : e ∈ Y₁ := by_contra fun hnot ↦ disjoint_left.mp hc.disjoint
      (hYk_G Ye hYe (fun h ↦ hnot (h ▸ heYe)) ⟨heYe, heX₁⟩) heR
    obtain ⟨Y₂, hY₂, hY₂_ne⟩ := exists_mem_sdiff_of_ncard_lt Y {Y₁} (toFinite _)
      (by rw [hY.ncard_eq, ncard_singleton]; omega)
    obtain ⟨f, hfR, hfX₁, hfY₂⟩ := minNonTarget_cell_green_pt hX hY hXY hX₁ hY₂
      (isRedFlat_iff_isGreenFlat.mp (Or.resolve_left (minNonTarget_cell_dich hq3 hc hG hX hY hXY
        hX₁ hY₂) fun h ↦ hhex Y₂ ⟨hY₂, hY₂_ne⟩ h.1).1)
    have hline {H₁ H₂} (h1 : H₁ ∈ X) (h2 : H₂ ∈ Y) := affGeom_grid_line_inter_ncard_of_mem_cells
      hX hY hHe hX₁ hHe_ne hY₁ hY₂ (fun h ↦ hY₂_ne h.symm) ⟨heHe, heY₁⟩ ⟨hfX₁, hfY₂⟩ h1 h2
    obtain ⟨X₃, ⟨hX₃, hX₃_ne⟩, X₄, ⟨hX₄, hX₄_ne⟩, hX34⟩ := exists_two_mem_sdiff_of_ncard_lt
      X {X₁, He} (toFinite X) (toFinite _) (by rw [hX.ncard_eq, ncard_pair hHe_ne.symm]; omega)
    have hcl := (affGeom K r).subset_closure {e, f} (subset_univ _)
    have hptG {H₁ : Set _} (hH₁ : H₁ ∈ X) (hH₁_ne : H₁ ∉ ({X₁, He} : Set _)) :
        ∃ g ∈ G, g ∈ (affGeom K r).closure {e, f} ∧ g ∈ H₁ := by
      obtain ⟨g, hgL, hgH₁⟩ :=
        nonempty_of_ncard_ne_zero (by rw [(hline hH₁ hY₁).1]; omega : (_ ∩ H₁).ncard ≠ 0)
      have hg_nY₁ := line_inter_sdiff_mem_of_not_mem (hcl (mem_insert e _)) heY₁ (hline hHe hY₁).2
        hgL fun h ↦ part_notMem hX hH₁ hHe (fun h' ↦ hH₁_ne (.inr h')) hgH₁ (h ▸ heHe)
      obtain ⟨Yg, ⟨hYg, hgYg⟩, _⟩ := hY.exists_unique_mem g
      exact ⟨g, hYk_G Yg hYg (fun h ↦ hg_nY₁ (h ▸ hgYg))
        ⟨hgYg, part_notMem hX hH₁ hX₁ (fun h ↦ hH₁_ne (.inl h)) hgH₁⟩, hgL, hgH₁⟩
    obtain ⟨g₃, hg₃G, hg₃L, hg₃X₃⟩ := hptG hX₃ hX₃_ne
    obtain ⟨g₄, hg₄G, hg₄L, hg₄X₄⟩ := hptG hX₄ hX₄_ne
    exact not_two_green_two_red_closure_pair hc hno e f (fun h ↦ heX₁ (h ▸ hfX₁)) hg₃G hg₃L
      hg₄G hg₄L (fun h ↦ part_notMem hX hX₃ hX₄ hX34 hg₃X₃ (h ▸ hg₄X₄)) heR
      (hcl (mem_insert e _)) hfR (hcl (mem_insert_of_mem e rfl)) fun h ↦ heX₁ (h ▸ hfX₁)

/-- **$q$-ary Affine Sublemma (`\label{affineq41h}`)**: in a `q`-ary (`4 ≤ Fintype.card K`)
minimal affine-non-target `2`-coloring `(G, R)` with disjoint hyperplane partitions `X` and `Y`
where `X₁ ∈ X` is red and `X₂ ∈ X` is green, `Y` cannot have exactly one red hyperplane and
cannot have exactly one green hyperplane. -/
theorem qaryAffMinimalNonTarget_sublemma_not_unique_color_Y {X₁ X₂ : Set (Fin (r - 1) → K)}
    (hX₁ : X₁ ∈ X) (hX₂ : X₂ ∈ X) (hX₁_red : IsRedFlat (affGeom K r) R X₁)
    (hX₂_green : IsGreenFlat (affGeom K r) G X₂) :
    {H ∈ Y | IsRedFlat (affGeom K r) R H}.ncard ≠ 1 ∧
      {H ∈ Y | IsGreenFlat (affGeom K r) G H}.ncard ≠ 1 :=
  ⟨qary_not_unique_red_Y hq hc hG hno hX hY hXY hX₁ hX₁_red, by
    simpa only [isRedFlat_iff_isGreenFlat] using qary_not_unique_red_Y hq hc.symm
      (hc.isMinimalNonTarget_affGeom_iff.mp hG) (twoColoring_compl_no_unif_two hc hno)
      hX hY hXY hX₂ (isRedFlat_iff_isGreenFlat.mpr hX₂_green)⟩
end

/-- Over a finite field `K` (`4 ≤ Fintype.card K`), no `2`-coloring `(G, R)` of `affGeom K r`
whose green restriction avoids `unif 2 m` (`2 ≤ m`, `m + 2 ≤ Fintype.card K`) as an induced
restriction can make `G` a minimal non-target. -/
theorem not_qaryAffMinimalNonTarget {K : Type*} [Field K] [Fintype K]
    (hq : 4 ≤ Fintype.card K) {r : ℕ} {G R : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R)
    (hno : ∀ m, 2 ≤ m → m + 2 ≤ Fintype.card K →
      ¬ ((affGeom K r) ↾ G).HasInducedRestriction (unif 2 m)) :
    ¬ IsMinimalNonTarget (affGeom K r) G := by
  intro hG; have hr2 := qaryAffMinimalNonTarget_two_le_r hG
  have hr3 : 3 ≤ r := by_contra fun hlt ↦ by
    obtain rfl : r = 2 := by omega
    obtain ⟨_, hrkG, hrkR⟩ := affMinimalNonTarget_rk_compl_eq hc hG
    have := (affGeom K 2).rk_le_ncard (toFinite G); have := (affGeom K 2).rk_le_ncard (toFinite R)
    have hsum := twoColoring_ncard_add hc; simp at hsum
    exact hno G.ncard (by omega) (by omega)
      (affGeom_rk_two_isIso_unif (toFinite G) hrkG).hasInducedRestriction
  obtain ⟨X₁, X₂, hX₁, hX₂, hX₁_red, hX₂_green, hdisjX⟩ :=
    qaryAffMinimalNonTarget_exists_disjoint_red_green_hyperplanes (by omega) hc hG
  obtain ⟨X, hX, hX₁X, hX₂X⟩ := exists_hyperplanePartition_of_disjoint_hyperplanes hX₁ hX₂
    (affGeom_hyperplane_nonempty (by omega) hX₁)
    (affGeom_hyperplane_nonempty (by omega) hX₂) hdisjX
  obtain ⟨Y, hY, hXY⟩ := exists_disjoint_hyperplanePartition hr3 hX
  have := partition_green_red_split (by omega : 3 ≤ Fintype.card K) hc hG hY
  obtain ⟨⟨H_g, hHgY, hHg_gr⟩, ⟨H_r, hHrY, hHr_rd⟩⟩ :=
    qaryAffMinimalNonTarget_sublemma_mixed_Y hq hc hG hno hX hY hXY hX₁X hX₂X hX₁_red hX₂_green
  have := (ncard_pos (toFinite {H ∈ Y | IsGreenFlat (affGeom K r) G H})).mpr ⟨H_g, hHgY, hHg_gr⟩
  have := (ncard_pos (toFinite {H ∈ Y | IsRedFlat (affGeom K r) R H})).mpr ⟨H_r, hHrY, hHr_rd⟩
  have := qaryAffMinimalNonTarget_sublemma_not_two_green_two_red_Y hq hc hG hno hX hY hXY
    hX₁X hX₂X hX₁_red hX₂_green
  obtain ⟨_, _⟩ := qaryAffMinimalNonTarget_sublemma_not_unique_color_Y hq hc hG hno
    hX hY hXY hX₁X hX₂X hX₁_red hX₂_green; omega

/-- **Theorem 1.5 (`\label{affinetargetsq4}`)**: over any finite field `K` (`4 ≤ Fintype.card K`),
for any `2`-coloring `(G, R)` of `affGeom K r`, `G` is an affine target if and only if
`(affGeom K r) ↾ G` contains none of `unif 2 m` (`2 ≤ m`, `m + 2 ≤ Fintype.card K`) as an induced
restriction. -/
theorem qaryAffTarget_iff {K : Type*} [Field K] [Fintype K]
    (hq : 4 ≤ Fintype.card K) {r : ℕ} {G R : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) :
    IsFlatTarget (affGeom K r) G ↔
      ∀ m, 2 ≤ m → m + 2 ≤ Fintype.card K →
        ¬ ((affGeom K r) ↾ G).HasInducedRestriction (unif 2 m) := by
  refine ⟨fun hG m hm2 hmq ↦ qaryAffTarget_not_hasInducedRestriction hq hc hG hm2 hmq,
    fun hno ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨d, G', R', hc', hmin', hIR⟩ := exists_minimalNonTarget_affGeom_of_not_isFlatTarget hnot
  exact not_qaryAffMinimalNonTarget hq hc' (fun m hm2 hmq h ↦ hno m hm2 hmq (hIR.trans h)) hmin'

end QaryTargets

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma affGeom_three_line_compl_target (K : Type*) [Field K] :
    ∃ G R : Set (Fin 2 → K), TwoColoring (affGeom K 3) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      IsFlatTarget (affGeom K 3) G :=
  let S := AffineSubspace.mk' (0 : Fin 2 → K) (LinearMap.ker (LinearMap.proj (R := K) 0))
  ⟨_, (S : Set _), TwoColoring.of_compl_right (M := affGeom K 3) (subset_univ _),
    ⟨![1, 0], mem_univ _, fun hm ↦ by simp [S] at hm⟩, fun hEq ↦ (hEq ▸ mem_univ 0 :
      _ ∈ (affGeom K 3).E \ S).2 (AffineSubspace.self_mem_mk' _ _),
    (isFlatTarget_compl_iff (subset_univ _)).mp (IsFlat.isFlatTarget (affGeom_isFlat_empty K 3)
      (affGeom_def K 3 ▸ affGeomMatroid_isFlat_iff.mpr ⟨S, rfl⟩))⟩

/-- Concrete intended-domain witness in `affGeom (ZMod 3) 3` (`AG(2, 3)`) exhibiting both a
nontrivial affine target avoiding all six forbidden induced restrictions and a nontrivial
non-target `2`-coloring realizing `unif 3 3` as an induced restriction. -/
theorem ternaryAffTarget_affGeom_three_witness :
    (∃ G R : Set (Fin 2 → ZMod 3),
      TwoColoring (affGeom (ZMod 3) 3) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      IsFlatTarget (affGeom (ZMod 3) 3) G ∧
      ¬ ((affGeom (ZMod 3) 3) ↾ G).HasInducedRestriction (unif 3 3) ∧
      ¬ ((affGeom (ZMod 3) 3) ↾ G).HasInducedRestriction (unif 3 4) ∧
      ¬ ((affGeom (ZMod 3) 3) ↾ G).HasInducedRestriction ((unif 2 3).sum (unif 1 1)) ∧
      ¬ ((affGeom (ZMod 3) 3) ↾ G).HasInducedRestriction (twoSumSum (unif 2 3) (unif 2 4) 0 0) ∧
      ¬ ((affGeom (ZMod 3) 3) ↾ G).HasInducedRestriction
        (parallelConnSum (unif 2 3) (unif 2 3) 0 0) ∧
      ¬ ((affGeom (ZMod 3) 3) ↾ G).HasInducedRestriction (whirl 3)) ∧
    (∃ G R : Set (Fin 2 → ZMod 3),
      TwoColoring (affGeom (ZMod 3) 3) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      ((affGeom (ZMod 3) 3) ↾ G).HasInducedRestriction (unif 3 3) ∧
      ¬ IsFlatTarget (affGeom (ZMod 3) 3) G) := by
  obtain ⟨_, _, hc_t, hne, hnu, ht⟩ := affGeom_three_line_compl_target (ZMod 3)
  let G_n : Set (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![0, 1]}
  have hGc : G_n.ncard = 3 := by
    rw [ncard_insert_of_notMem (by decide) (toFinite _), ncard_pair (by decide)]
  have hG_ind : (affGeom (ZMod 3) 3).Indep G_n := by_contra fun hni ↦ absurd
    ((affGeom_zmod3_three_hyperplane_iff (by decide) (by decide) (by decide)).mp
      ((affGeom_zmod3_three_not_indep_iff (x := ![0, 0]) (y := ![1, 0]) (z := ![0, 1])
        (by decide) (by decide) (by decide)).mp hni)) (by decide)
  have := (restrict_isRestriction (affGeom (ZMod 3) 3) G_n (subset_univ G_n)).rankFinite
  have hIso3 : ((affGeom (ZMod 3) 3) ↾ G_n).IsIso (unif 3 3) := by
    have h := indep_ground_eq_unifOn ((affGeom (ZMod 3) 3) ↾ G_n)
      (restrict_indep_iff.mpr ⟨by simpa [restrict_ground_eq] using hG_ind, by simp⟩)
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl, hG_ind.rk_eq_ncard] at h
    have h2 := unifOn_isIso_unif (toFinite G_n) G_n.ncard; rwa [← h, hGc] at h2
  let hc_n := TwoColoring.of_compl_left (M := affGeom (ZMod 3) 3) (subset_univ G_n)
  exact ⟨⟨_, _, hc_t, hne, hnu, ht, (ternaryAffTarget_iff hc_t).mp ht⟩, ⟨G_n, _, hc_n,
    ⟨![0, 0], mem_insert _ _⟩, fun hEq ↦ (by decide : (![1, 1] : Fin 2 → ZMod 3) ∉ G_n)
      (hEq ▸ mem_univ _), hIso3.hasInducedRestriction,
    fun ht' ↦ ((ternaryAffTarget_iff hc_n).mp ht').1 hIso3.hasInducedRestriction⟩⟩

/-- Concrete intended-domain witness in `affGeom (ZMod 5) 3` (`AG(2, 5)`, where
`4 ≤ Fintype.card (ZMod 5)`) exhibiting both a nontrivial affine target avoiding `unif 2 m` for
`2 ≤ m ≤ 3` and a nontrivial non-target `2`-coloring realizing `unif 2 2` as an induced
restriction. -/
theorem qaryAffTarget_affGeom_three_witness :
    4 ≤ Fintype.card (ZMod 5) ∧
    (∃ G R : Set (Fin 2 → ZMod 5),
      TwoColoring (affGeom (ZMod 5) 3) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      IsFlatTarget (affGeom (ZMod 5) 3) G ∧
      ∀ m, 2 ≤ m → m + 2 ≤ Fintype.card (ZMod 5) →
        ¬ ((affGeom (ZMod 5) 3) ↾ G).HasInducedRestriction (unif 2 m)) ∧
    (∃ G R : Set (Fin 2 → ZMod 5),
      TwoColoring (affGeom (ZMod 5) 3) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      ((affGeom (ZMod 5) 3) ↾ G).HasInducedRestriction (unif 2 2) ∧
      ¬ IsFlatTarget (affGeom (ZMod 5) 3) G) := by
  have hq : 4 ≤ Fintype.card (ZMod 5) := by decide
  obtain ⟨_, _, hc_t, hne, hnu, ht⟩ := affGeom_three_line_compl_target (ZMod 5)
  let G_n : Set (Fin 2 → ZMod 5) := {![0, 0], ![1, 0]}
  have h01 : (![0, 0] : Fin 2 → ZMod 5) ≠ ![1, 0] := by decide
  have hIso2 : ((affGeom (ZMod 5) 3) ↾ G_n).IsIso (unif 2 2) :=
    ncard_pair h01 ▸ affGeom_rk_two_isIso_unif (K := ZMod 5) (r := 3) (toFinite G_n)
      (affGeom_rk_pair h01)
  let hc_n := TwoColoring.of_compl_left (M := affGeom (ZMod 5) 3) (subset_univ G_n)
  exact ⟨hq, ⟨_, _, hc_t, hne, hnu, ht, (qaryAffTarget_iff hq hc_t).mp ht⟩, ⟨G_n, _, hc_n,
    ⟨![0, 0], mem_insert _ _⟩, fun hEq ↦ (by decide : (![0, 1] : Fin 2 → ZMod 5) ∉ G_n)
      (hEq ▸ mem_univ _), hIso2.hasInducedRestriction, fun ht' ↦
      (qaryAffTarget_iff hq hc_n).mp ht' 2 (by omega) (by decide) hIso2.hasInducedRestriction⟩⟩
end NonVacuityWitnesses
end Papers.arxiv_2307_02423
