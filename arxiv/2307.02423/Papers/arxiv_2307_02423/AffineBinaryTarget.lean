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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Excluded Induced-Restriction Characterization of Binary Affine Targets (arXiv:2307.02423)

This module formalizes Section 4.3 (`main.tex`, lines 89–91 and
420–475) of Matthew Mizell and James Oxley (`arXiv:2307.02423`), establishing Theorem 1.3
(`\label{affinetargetq2}`) together with all four numbered sublemmas (`\label{affinebinarydiag}`,
`\label{notmonogreen}`, `\label{notred}`, `\label{notgreen}`) and an intended-domain witness in
`AG(3, 2)` under standard Lean axioms.

## Main declarations

- **Forward necessity and rank-`5` minimal non-target bound**:
  `Papers.«arxiv-2307.02423».ag32_compl_isIso_unif_four_four`,
  `Papers.«arxiv-2307.02423».binaryAffTarget_not_hasInducedRestriction_unif_four_four`,
  `Papers.«arxiv-2307.02423».binaryAff_compl_not_hasInducedRestriction_unif_four_four`,
  `Papers.«arxiv-2307.02423».binaryAffMinimalNonTarget_five_le_r_of_no_unif_four_four`.
- **Binary grid sublemmas (`affinebinarydiag`, `notmonogreen`, `notred`, `notgreen`)**:
  `Papers.«arxiv-2307.02423».affGeom_binary_diag_isHyperplane`,
  `Papers.«arxiv-2307.02423».binaryAffMinimalNonTarget_F22_not_subset_green`,
  `Papers.«arxiv-2307.02423».binaryAffMinimalNonTarget_diag_not_isRedFlat`,
  `Papers.«arxiv-2307.02423».binaryAffMinimalNonTarget_diag_not_isGreenFlat`.
- **Theorem 1.3 and witness**:
  `Papers.«arxiv-2307.02423».not_binaryAffMinimalNonTarget_of_no_unif_four_four`,
  `Papers.«arxiv-2307.02423».binaryAffTarget_iff`,
  `Papers.«arxiv-2307.02423».binaryAffTarget_affGeom_four_witness`.

-/

public section

namespace Papers.arxiv_2307_02423

open Set Function Matroid

/-! ### 1. Forward Necessity, `AG(3, 2)` Complement Duality, and Rank-`5` Bound -/

section ForwardNecessity

private lemma zmod2_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := funext fun i ↦ by
  change v i + v i = 0; rcases zmod2_eq_zero_or_one (v i) with h | h <;> rw [h] <;> decide

private lemma zmod2_neg {n : ℕ} (v : Fin n → ZMod 2) : -v = v :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_add_self v)

private lemma zmod2_add_cancel_two {n : ℕ} (a b c : Fin n → ZMod 2) :
    a + b + (a + b + c) = c := by
  rw [show a + b + (a + b + c) = (a + a) + (b + b) + c by abel,
    zmod2_add_self, zmod2_add_self, zero_add, zero_add]

private lemma zmod2_ne_add_left {n : ℕ} {a b : Fin n → ZMod 2} (hab : a ≠ b)
    (c : Fin n → ZMod 2) : c ≠ a + b + c := fun hEq ↦ hab <| by
  rw [eq_neg_of_add_eq_zero_left (add_right_cancel
    (by simpa [add_assoc] using hEq.symm : a + b + c = 0 + c)), zmod2_neg]

private lemma zmod2_prod_add_self (q : ZMod 2 × ZMod 2) : q + q = 0 := by
  rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_prod_eq_of_add_eq_zero {u w : ZMod 2 × ZMod 2} (h : u + w = 0) : u = w := by
  simpa [← add_assoc, zmod2_prod_add_self] using (congr_arg (u + ·) h).symm

private lemma indep_ground_eq_unifOn {α : Type*} (M : Matroid α) [RankFinite M]
    (h : M.Indep M.E) : M = unifOn M.E M.rank :=
  ext_indep rfl fun I hIE ↦ by
    rw [unifOn_indep_iff, and_iff_right hIE]
    exact ⟨fun hI ↦ hI.eRk_eq_encard ▸ (M.eRk_le_eRank I).trans (by rw [← M.cast_rank_eq]),
      fun _ ↦ h.subset hIE⟩

private lemma unifOn_isIso_unif {α : Type*} {E : Set α} (hE : E.Finite) (k : ℕ) :
    (unifOn E k).IsIso (unif k E.ncard) := by
  have : Fintype E := hE.fintype
  let f₀ : E ≃ Fin E.ncard :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq])
  let f : (unifOn E k).E ≃ (unif k E.ncard).E := f₀.trans (Equiv.Set.univ (Fin E.ncard)).symm
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  rw [unifOn_indep_iff, unif_indep_iff, and_iff_right (by rintro _ ⟨x, _, rfl⟩; exact x.2),
    Subtype.val_injective.encard_image I, Subtype.val_injective.encard_image (f '' I),
    f.injective.encard_image I]

private lemma eq_of_isFlat_subset_of_rk_eq {α : Type*} {M : Matroid α} [RankFinite M]
    {A B : Set α} (hA : M.IsFlat A) (hAB : A ⊆ B) (hBE : B ⊆ M.E) (hrk : M.rk B = M.rk A) :
    B = A :=
  Subset.antisymm (fun x hxB ↦ hA.closure ▸ (M.mem_closure_iff_rk_insert_eq
    (M.isRkFinite_set A) (hBE hxB)).mpr <| le_antisymm
      (hrk ▸ M.rk_mono (insert_subset hxB hAB)) (M.rk_mono (subset_insert x A))) hAB

private lemma iso_twoColoring_image {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    {G R : Set α} (hc : TwoColoring M G R) : TwoColoring N (e.image G) (e.image R) :=
  twoColoring_iff.mpr ⟨by rw [← e.image_union, hc.union_eq, e.image_ground],
    by rw [Set.disjoint_iff_inter_eq_empty, ← e.image_inter, hc.disjoint.inter_eq, e.image_empty]⟩

private lemma iso_isHyperplane_image_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    [RankFinite M] [RankFinite N] (e : M.Iso N) {H : Set α} (hH : H ⊆ M.E) :
    N.IsHyperplane (e.image H) ↔ M.IsHyperplane H := by
  rw [isHyperplane_iff_rk_add_one_eq_rank, isHyperplane_iff_rk_add_one_eq_rank,
    e.isFlat_image_iff hH, e.rk_image hH, e.rank_eq]

private lemma affGeom_hyperplane_rk {K : Type*} [DivisionRing K] {r : ℕ} (hr : 1 ≤ r)
    {H : Set (Fin (r - 1) → K)} (hH : (affGeom K r).IsHyperplane H) :
    (affGeom K r).rk H + 1 = r :=
  (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2.trans (affGeom_rank K hr)

private lemma affGeom_hyperplane_nonempty {K : Type*} [DivisionRing K] {r : ℕ} (hr : 2 ≤ r)
    {H : Set (Fin (r - 1) → K)} (hH : (affGeom K r).IsHyperplane H) : H.Nonempty :=
  affGeom_rk_pos_iff_nonempty.mp (by have := affGeom_hyperplane_rk (by omega) hH; omega)

private lemma affGeom_rk_eq_four_of_isIso_unif44 {r : ℕ} {S : Set (Fin (r - 1) → ZMod 2)}
    (hS : ((affGeom (ZMod 2) r) ↾ S).IsIso (unif 4 4)) : (affGeom (ZMod 2) r).rk S = 4 := by
  obtain ⟨e⟩ := hS; have h1 := e.rank_eq.trans ((unif_rank_eq 4 4).trans (min_self 4))
  rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (affGeom (ZMod 2) r) Subset.rfl] at h1

private lemma affGeom_isIso_unif_four_four_iff {r : ℕ} {S : Set (Fin (r - 1) → ZMod 2)}
    (hS : S.ncard = 4) :
    ((affGeom (ZMod 2) r) ↾ S).IsIso (unif 4 4) ↔ (affGeom (ZMod 2) r).rk S = 4 := by
  refine ⟨affGeom_rk_eq_four_of_isIso_unif44, fun hrkS ↦ ?_⟩
  have hSfin : S.Finite := toFinite S
  have hind : (affGeom (ZMod 2) r).Indep S := by
    rw [← nullity_eq_zero_iff_indep (subset_univ S) hSfin]
    have h := (affGeom (ZMod 2) r).rk_add_nullity (by simpa using hSfin)
    rw [affGeom_ground, inter_univ] at h; omega
  have : RankFinite ((affGeom (ZMod 2) r) ↾ S) :=
    (restrict_isRestriction (affGeom (ZMod 2) r) S (subset_univ S)).rankFinite
  have hrk_res : ((affGeom (ZMod 2) r) ↾ S).rank = 4 := by
    rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (affGeom (ZMod 2) r) Subset.rfl]
  rw [indep_ground_eq_unifOn _ (restrict_indep_iff.mpr
      ⟨by simpa [restrict_ground_eq] using hind, by simp⟩), restrict_ground_eq, hrk_res]
  exact hS ▸ unifOn_isIso_unif hSfin 4

private lemma ag32_ncard_compl_eq_eight (A : Set (Fin 3 → ZMod 2)) :
    A.ncard + (Set.univ \ A).ncard = 8 := by
  rw [← ncard_union_eq disjoint_sdiff_right, union_sdiff_cancel (subset_univ A),
    ← affGeom_ground (ZMod 2) 4, affGeom_def, affGeomMatroid_ncard_ground, ZMod.card 2,
    Module.finrank_fin_fun]; norm_num

/-- **AG(3, 2) Complement Duality for `U_{4, 4}`**: in `affGeom (ZMod 2) 4`, a subset `A`
realizes `unif 4 4` as a restriction if and only if its complement `Set.univ \ A` does. -/
theorem ag32_compl_isIso_unif_four_four {A : Set (Fin 3 → ZMod 2)} :
    ((affGeom (ZMod 2) 4) ↾ A).IsIso (unif 4 4) ↔
      ((affGeom (ZMod 2) 4) ↾ (Set.univ \ A)).IsIso (unif 4 4) := by
  suffices hmp : ∀ {B : Set (Fin 3 → ZMod 2)}, ((affGeom (ZMod 2) 4) ↾ B).IsIso (unif 4 4) →
      ((affGeom (ZMod 2) 4) ↾ (Set.univ \ B)).IsIso (unif 4 4) from
    ⟨hmp, fun h ↦ by simpa [sdiff_sdiff_cancel_left (subset_univ A)] using hmp h⟩
  intro B ⟨e⟩
  have hBc : B.ncard = 4 := by
    have h := (e.ncard_image Subset.rfl).symm
    rwa [e.image_ground, restrict_ground_eq, unif_ground, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hsum := ag32_ncard_compl_eq_eight B
  have heq := affGeom_binary_rk_eq_of_ncard_eq
    (TwoColoring.of_compl_left (M := affGeom (ZMod 2) 4) (subset_univ B))
    (by rw [affGeom_ground]; omega)
  rw [affGeom_ground] at heq
  exact (affGeom_isIso_unif_four_four_iff (by omega)).mpr
    (heq.symm.trans ((affGeom_isIso_unif_four_four_iff hBc).mp ⟨e⟩))

private lemma hasInducedRestriction_unif_four_four_symm {r : ℕ}
    {G R : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hIR : ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4)) :
    ∃ F', (affGeom (ZMod 2) r).IsFlat F' ∧ F'.Nonempty ∧ (affGeom (ZMod 2) r).rk F' = 4 ∧
      (affGeom (ZMod 2) r).rk (G ∩ F') = 4 ∧ (affGeom (ZMod 2) r).rk (R ∩ F') = 4 ∧
      ((affGeom (ZMod 2) r) ↾ (R ∩ F')).IsIso (unif 4 4) := by
  obtain ⟨F, hF, hIsoF⟩ := (hasInducedRestriction_restrict_iff hc.subset_left).mp hIR
  let F' := (affGeom (ZMod 2) r).closure (G ∩ F)
  have hF' : (affGeom (ZMod 2) r).IsFlat F' := (affGeom (ZMod 2) r).isFlat_closure _
  have hGF' : G ∩ F' = G ∩ F := Subset.antisymm (inter_subset_inter_right G
    (((affGeom (ZMod 2) r).closure_subset_closure inter_subset_right).trans hF.closure.subset))
    fun _ hx ↦ ⟨hx.1, (affGeom (ZMod 2) r).subset_closure _ (subset_univ _) hx⟩
  have hIsoGF' : ((affGeom (ZMod 2) r) ↾ (G ∩ F')).IsIso (unif 4 4) := hGF'.symm ▸ hIsoF
  have hrkGF' := affGeom_rk_eq_four_of_isIso_unif44 hIsoGF'
  have hrkF' : (affGeom (ZMod 2) r).rk F' = 4 :=
    ((affGeom (ZMod 2) r).rk_closure_eq (G ∩ F)).trans (hGF' ▸ hrkGF')
  have hF'ne : F'.Nonempty := affGeom_rk_pos_iff_nonempty.mp (by omega)
  let e := affGeomRestrictIso hF' hF'ne
  have hsub (X : Set _) : X ∩ F' ⊆ ((affGeom (ZMod 2) r) ↾ F').E :=
    restrict_ground_eq.symm ▸ inter_subset_right
  have hIsoG' : ((affGeom (ZMod 2) ((affGeom (ZMod 2) r).rk F')) ↾
      e.image (G ∩ F')).IsIso (unif 4 4) := IsIso.trans (by
    rw [← restrict_restrict_eq (affGeom (ZMod 2) r) (inter_subset_right (s := G))]
    exact ⟨(e.restrict (hsub G)).symm⟩) hIsoGF'
  have hcompl_eq : Set.univ \ e.image (G ∩ F') = e.image (R ∩ F') := by
    have heq := (iso_twoColoring_image e (hc.restrict_flat hF'.subset_ground)).compl_left
    rw [affGeom_ground] at heq; exact heq.symm
  have hIsoR' : ((affGeom (ZMod 2) ((affGeom (ZMod 2) r).rk F')) ↾
      e.image (R ∩ F')).IsIso (unif 4 4) := hcompl_eq ▸
    (show ∀ d (_ : d = 4) {A : Set (Fin (d - 1) → ZMod 2)},
      ((affGeom (ZMod 2) d) ↾ A).IsIso (unif 4 4) →
        ((affGeom (ZMod 2) d) ↾ (Set.univ \ A)).IsIso (unif 4 4) from
      fun d hd ↦ by subst hd; exact ag32_compl_isIso_unif_four_four.mp) _ hrkF' hIsoG'
  have hIsoR : ((affGeom (ZMod 2) r) ↾ (R ∩ F')).IsIso (unif 4 4) := IsIso.trans (by
    rw [← restrict_restrict_eq (affGeom (ZMod 2) r) (inter_subset_right (s := R))]
    exact ⟨e.restrict (hsub R)⟩) hIsoR'
  exact ⟨F', hF', hF'ne, hrkF', hrkGF', affGeom_rk_eq_four_of_isIso_unif44 hIsoR, hIsoR⟩

/-- **Forward Necessity (`affinetargetq2`)**: if `G` is a binary affine target in
`affGeom (ZMod 2) r`, then `(affGeom (ZMod 2) r) ↾ G` does not contain `unif 4 4` as an induced
restriction. -/
theorem binaryAffTarget_not_hasInducedRestriction_unif_four_four {r : ℕ}
    {G R : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hG : IsFlatTarget (affGeom (ZMod 2) r) G) :
    ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4) := by
  intro hIR
  obtain ⟨F', hF', hF'ne, hrkF', hrkGF', hrkRF', -⟩ :=
    hasInducedRestriction_unif_four_four_symm hc hIR
  have hgr := isGreenFlat_iff.mpr ⟨hF', hrkGF'.trans hrkF'.symm⟩
  have hrd := isRedFlat_iff.mpr ⟨hF', hrkRF'.trans hrkF'.symm⟩
  rcases (binaryAffTarget_rank_dichotomy hc hG hF' hF'ne).1 with ⟨_, hnr⟩ | ⟨_, hng⟩ | hh
  exacts [hnr hrd, hng hgr, hh.not_isGreenFlat hgr]

/-- **Color Symmetry of Avoiding `U_{4, 4}`**: in a `2`-coloring `(G, R)` of `affGeom (ZMod 2) r`,
if `G` avoids `unif 4 4` as an induced restriction, then `R` also avoids `unif 4 4`. -/
theorem binaryAff_compl_not_hasInducedRestriction_unif_four_four {r : ℕ}
    {G R : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hno : ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4)) :
    ¬ ((affGeom (ZMod 2) r) ↾ R).HasInducedRestriction (unif 4 4) := by
  intro hIR
  obtain ⟨F', hF', -, -, -, -, hIsoG⟩ := hasInducedRestriction_unif_four_four_symm hc.symm hIR
  exact hno ((hasInducedRestriction_restrict_iff hc.subset_left).mpr ⟨F', hF', hIsoG⟩)

/-- **Rank-`5` Lower Bound**: every binary minimal affine-non-target `G` of `affGeom (ZMod 2) r`
avoiding `unif 4 4` as an induced restriction satisfies `5 ≤ r`. -/
theorem binaryAffMinimalNonTarget_five_le_r_of_no_unif_four_four {r : ℕ}
    {G : Set (Fin (r - 1) → ZMod 2)} (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hno : ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4)) : 5 ≤ r := by
  have hr4 := binaryAffMinimalNonTarget_four_le_r hG
  by_contra hlt; obtain rfl : r = 4 := by omega
  have hc := TwoColoring.of_compl_left (M := affGeom (ZMod 2) 4) hG.subset_ground
  obtain ⟨-, hrkG, hrkR⟩ := affMinimalNonTarget_rk_compl_eq hc hG
  have hG4 := hrkG ▸ (affGeom (ZMod 2) 4).rk_le_ncard (toFinite G)
  have hR4 := (affGeom (ZMod 2) 4).rk_le_ncard (toFinite (Set.univ \ G))
  rw [affGeom_ground] at hrkR
  have hsum := ag32_ncard_compl_eq_eight G
  exact hno ((hasInducedRestriction_restrict_iff hG.subset_ground).mpr
    ⟨Set.univ, affGeom_ground (ZMod 2) 4 ▸ (affGeom (ZMod 2) 4).ground_isFlat,
      by rw [inter_univ]; exact (affGeom_isIso_unif_four_four_iff (by omega)).mpr hrkG⟩)

end ForwardNecessity

/-! ### 2. Binary Grid Infrastructure, Diagonal Hyperplane, and Two-Plane `U_{4, 4}` Builder -/

section GridAndDiagonal

private lemma isGreenFlat_of_subflat_mem_sdiff {α : Type*} {M : Matroid α} [RankFinite M]
    {C A B : Set α} (hB : M.IsFlat B) (hGr : IsGreenFlat M C A) (hAB : A ⊆ B)
    (hrkAB : M.rk A + 1 = M.rk B) {x : α} (hxC : x ∈ C) (hxB : x ∈ B) (hxA : x ∉ A) :
    IsGreenFlat M C B := by
  have hcl : M.closure (C ∩ A) = A := (eq_of_isFlat_subset_of_rk_eq (M.isFlat_closure _)
    ((M.closure_subset_closure inter_subset_right).trans_eq hGr.isFlat.closure)
    hGr.isFlat.subset_ground (hGr.rk_inter_eq.symm.trans (M.rk_closure_eq _).symm)).symm
  have hne : M.rk (insert x (C ∩ A)) ≠ M.rk (C ∩ A) := fun hEq ↦ (hcl.symm ▸ hxA)
    ((M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hB.subset_ground hxB)).mpr hEq)
  have := lt_of_le_of_ne (M.rk_mono (subset_insert x _)) hne.symm
  have := M.rk_mono (insert_subset (⟨hxC, hxB⟩ : x ∈ C ∩ B) (inter_subset_inter_right C hAB))
  have := M.rk_mono (inter_subset_right (s := C) (t := B))
  exact isGreenFlat_iff.mpr ⟨hB, by have := hGr.rk_inter_eq; omega⟩

private lemma isRedFlat_of_subflat_mem_sdiff {α : Type*} {M : Matroid α} [RankFinite M]
    {C A B : Set α} (hB : M.IsFlat B) (hRd : IsRedFlat M C A) (hAB : A ⊆ B)
    (hrkAB : M.rk A + 1 = M.rk B) {x : α} (hxC : x ∈ C) (hxB : x ∈ B) (hxA : x ∉ A) :
    IsRedFlat M C B :=
  isRedFlat_iff_isGreenFlat.mpr
    (isGreenFlat_of_subflat_mem_sdiff hB (isRedFlat_iff_isGreenFlat.mp hRd) hAB hrkAB hxC hxB hxA)

private lemma nonempty_inter_of_rk_inter_eq_of_union {α : Type*} {M : Matroid α} [RankFinite M]
    {C H A B : Set α} (hun : A ∪ B = H) (hrkCH : M.rk (C ∩ H) = M.rk H)
    (hrkA : M.rk A < M.rk H) : (C ∩ B).Nonempty := by
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have := M.rk_mono (show C ∩ H ⊆ A by
    rw [← hun, inter_union_distrib_left, hemp, union_empty]; exact inter_subset_right); omega

private lemma binary_flat_ncard_of_rk {r : ℕ} {F : Set (Fin (r - 1) → ZMod 2)}
    (hF : (affGeom (ZMod 2) r).IsFlat F) (hFne : F.Nonempty) :
    F.ncard = 2 ^ ((affGeom (ZMod 2) r).rk F - 1) := by
  obtain ⟨S, rfl⟩ := affGeomMatroid_isFlat_iff.mp hF
  have hrk := affGeomMatroid_rk_affineSubspace hFne
  change (affGeom (ZMod 2) r).rk (S : Set _) = _ at hrk
  rw [affGeomMatroid_ncard_affineSubspace hFne, ZMod.card 2,
    show Module.finrank (ZMod 2) S.direction = (affGeom (ZMod 2) r).rk (S : Set _) - 1 by omega]

private lemma binary_flat_hyperplane_coset_sum {r : ℕ} {H W : Set (Fin (r - 1) → ZMod 2)}
    (hH : (affGeom (ZMod 2) r).IsFlat H) (hW : (affGeom (ZMod 2) r).IsFlat W)
    (hWH : W ⊆ H) (hrk : (affGeom (ZMod 2) r).rk W + 1 = (affGeom (ZMod 2) r).rk H)
    {a b c : Fin (r - 1) → ZMod 2} (ha : a ∈ W) (hbH : b ∈ H) (hbW : b ∉ W)
    (hcH : c ∈ H) (hcW : c ∉ W) : a + b + c ∈ W := by
  obtain ⟨SH, rfl⟩ := affGeomMatroid_isFlat_iff.mp hH
  obtain ⟨SW, rfl⟩ := affGeomMatroid_isFlat_iff.mp hW
  have hWleH : SW.direction ≤ SH.direction := AffineSubspace.direction_le fun _ hx ↦ hWH hx
  have hdim : Module.finrank (ZMod 2) SW.direction + 1 =
      Module.finrank (ZMod 2) SH.direction := by
    have h1 := affGeomMatroid_rk_affineSubspace (K := ZMod 2) ⟨a, ha⟩
    have h2 := affGeomMatroid_rk_affineSubspace (K := ZMod 2) ⟨b, hbH⟩
    rw [← affGeom_def] at h1 h2; omega
  have hmem_dir {x : Fin (r - 1) → ZMod 2} (hxH : x ∈ SH) : x -ᵥ a ∈ SH.direction :=
    AffineSubspace.vsub_mem_direction hxH (hWH ha)
  have hnot_dir {x : Fin (r - 1) → ZMod 2} (hxW : x ∉ (SW : Set _)) : x -ᵥ a ∉ SW.direction :=
    fun hm ↦ hxW <| by simpa using AffineSubspace.vadd_mem_of_mem_direction hm ha
  let U := SW.direction ⊔ Submodule.span (ZMod 2) {b -ᵥ a}
  have hUH : U ≤ SH.direction :=
    sup_le hWleH (Submodule.span_le.mpr (singleton_subset_iff.mpr (hmem_dir hbH)))
  have hU_eq : U = SH.direction := Submodule.eq_of_le_of_finrank_eq hUH <| by
    have hlt : SW.direction < U := lt_of_le_of_ne le_sup_left fun hEq ↦ hnot_dir hbW <|
      hEq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (b -ᵥ a))
    have := Submodule.finrank_lt_finrank_of_lt hlt; have := Submodule.finrank_mono hUH; omega
  obtain ⟨u, hu, _, hz', huv⟩ := Submodule.mem_sup.mp (hU_eq.symm ▸ hmem_dir hcH)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · rw [zero_smul, add_zero] at huv; exact (hnot_dir hcW (huv ▸ hu)).elim
  · have hsum : a + b + c -ᵥ a = u := by
      simp only [vsub_eq_sub, one_smul] at huv ⊢
      rw [show a + b + c - a = c + b by abel, show c + b = c - b by
        rw [sub_eq_add_neg, zmod2_neg], show c - b = c - a - (b - a) by abel, ← huv]; abel
    have hm := AffineSubspace.vadd_mem_of_mem_direction (hsum ▸ hu) ha; rwa [vsub_vadd] at hm

private lemma binary_flat_disjoint_hyperplanes_union {r : ℕ}
    {F W₁ W₂ : Set (Fin (r - 1) → ZMod 2)} (hF : (affGeom (ZMod 2) r).IsFlat F)
    (hW₁ : (affGeom (ZMod 2) r).IsFlat W₁) (hW₂ : (affGeom (ZMod 2) r).IsFlat W₂)
    (h1F : W₁ ⊆ F) (h2F : W₂ ⊆ F) (hdisj : Disjoint W₁ W₂) (hrk2 : 2 ≤ (affGeom (ZMod 2) r).rk F)
    (hrk1 : (affGeom (ZMod 2) r).rk W₁ + 1 = (affGeom (ZMod 2) r).rk F)
    (hrk2' : (affGeom (ZMod 2) r).rk W₂ + 1 = (affGeom (ZMod 2) r).rk F) : W₁ ∪ W₂ = F := by
  have hFc := binary_flat_ncard_of_rk hF (affGeom_rk_pos_iff_nonempty.mp (by omega))
  have h1c := binary_flat_ncard_of_rk hW₁ (affGeom_rk_pos_iff_nonempty.mp (by omega))
  have h2c := binary_flat_ncard_of_rk hW₂ (affGeom_rk_pos_iff_nonempty.mp (by omega))
  refine eq_of_subset_of_ncard_le (union_subset h1F h2F) (Eq.ge ?_) (toFinite F)
  rw [ncard_union_eq hdisj (toFinite W₁) (toFinite W₂), h1c, h2c, hFc,
    show (affGeom (ZMod 2) r).rk W₁ - 1 = (affGeom (ZMod 2) r).rk F - 2 by omega,
    show (affGeom (ZMod 2) r).rk W₂ - 1 = (affGeom (ZMod 2) r).rk F - 2 by omega,
    ← two_mul, ← pow_succ']
  congr 1; omega

private lemma binary_restrict_isHyperplane {r : ℕ} {F H : Set (Fin (r - 1) → ZMod 2)}
    (hF : (affGeom (ZMod 2) r).IsFlat F) (hH : (affGeom (ZMod 2) r).IsFlat H)
    (hHF : H ⊆ F) (hrk : (affGeom (ZMod 2) r).rk H + 1 = (affGeom (ZMod 2) r).rk F) :
    ((affGeom (ZMod 2) r) ↾ F).IsHyperplane H := by
  rw [isHyperplane_iff_rk_add_one_eq_rank]
  refine ⟨by simpa [inter_eq_self_of_subset_right hHF] using hH.restrict_inter hF.subset_ground,
    ?_⟩
  rwa [restrict_rk_eq _ hHF, ← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl]

private lemma binary_flat_hyperplane_inter_rk {r : ℕ} {F A B : Set (Fin (r - 1) → ZMod 2)}
    (hF : (affGeom (ZMod 2) r).IsFlat F) (hA : (affGeom (ZMod 2) r).IsFlat A)
    (hB : (affGeom (ZMod 2) r).IsFlat B) (hAF : A ⊆ F) (hBF : B ⊆ F) (hne : A ≠ B)
    (hABne : (A ∩ B).Nonempty) (hrk3 : 3 ≤ (affGeom (ZMod 2) r).rk F)
    (hrkA : (affGeom (ZMod 2) r).rk A + 1 = (affGeom (ZMod 2) r).rk F)
    (hrkB : (affGeom (ZMod 2) r).rk B + 1 = (affGeom (ZMod 2) r).rk F) :
    (affGeom (ZMod 2) r).rk (A ∩ B) + 2 = (affGeom (ZMod 2) r).rk F := by
  let e := affGeomRestrictIso hF (affGeom_rk_pos_iff_nonempty.mp (by omega))
  have hsub {X : Set _} (hXF : X ⊆ F) : X ⊆ ((affGeom (ZMod 2) r) ↾ F).E :=
    restrict_ground_eq.symm ▸ hXF
  have hHyp {X : Set _} (hX : (affGeom (ZMod 2) r).IsFlat X) (hXF : X ⊆ F)
      (hrkX : (affGeom (ZMod 2) r).rk X + 1 = (affGeom (ZMod 2) r).rk F) :
      (affGeom (ZMod 2) ((affGeom (ZMod 2) r).rk F)).IsHyperplane (e.image X) :=
    (iso_isHyperplane_image_iff e (hsub hXF)).mpr (binary_restrict_isHyperplane hF hX hXF hrkX)
  have hinter_ne : (e.image A ∩ e.image B).Nonempty := by
    rw [← e.image_inter]; obtain ⟨x, hx⟩ := hABne
    exact ⟨_, by rw [Iso.image_def]; exact ⟨_, ⟨⟨x, hsub (inter_subset_left.trans hAF) hx⟩,
      hx, rfl⟩, rfl⟩⟩
  have hdich := ((affGeom_hyperplane_inter_rk (by omega) (hHyp hA hAF hrkA) (hHyp hB hBF hrkB)
    fun hEq ↦ hne (by rw [← e.symm_image_image (hsub hAF), hEq,
      e.symm_image_image (hsub hBF)])).resolve_left fun h ↦ hinter_ne.ne_empty h.1).2
  rwa [← e.image_inter, e.rk_image (hsub (inter_subset_left.trans hAF)),
    restrict_rk_eq _ (inter_subset_left.trans hAF)] at hdich

private lemma binary_distinct_hyperplanes_of_union {r : ℕ}
    {F F₁ F₂ W : Set (Fin (r - 1) → ZMod 2)} (hF : (affGeom (ZMod 2) r).IsFlat F)
    (hF₁ : (affGeom (ZMod 2) r).IsFlat F₁) (hF₂ : (affGeom (ZMod 2) r).IsFlat F₂)
    (hW : (affGeom (ZMod 2) r).IsFlat W) (hun : F₁ ∪ F₂ = F) (hWF : W ⊆ F)
    (hne₁ : W ≠ F₁) (hne₂ : W ≠ F₂) (hrk3 : 3 ≤ (affGeom (ZMod 2) r).rk F)
    (hrkF₁ : (affGeom (ZMod 2) r).rk F₁ + 1 = (affGeom (ZMod 2) r).rk F)
    (hrkF₂ : (affGeom (ZMod 2) r).rk F₂ + 1 = (affGeom (ZMod 2) r).rk F)
    (hrkW : (affGeom (ZMod 2) r).rk W + 1 = (affGeom (ZMod 2) r).rk F) :
    (W ∩ F₁).Nonempty ∧ (affGeom (ZMod 2) r).rk (W ∩ F₁) + 2 = (affGeom (ZMod 2) r).rk F ∧
    (W ∩ F₂).Nonempty ∧ (affGeom (ZMod 2) r).rk (W ∩ F₂) + 2 = (affGeom (ZMod 2) r).rk F := by
  have hinter {A B : Set (Fin (r - 1) → ZMod 2)} (hAB : A ∪ B = F) (hneB : W ≠ B)
      (hrkB : (affGeom (ZMod 2) r).rk B + 1 = (affGeom (ZMod 2) r).rk F) : (W ∩ A).Nonempty :=
    nonempty_iff_ne_empty.mpr fun h0 ↦ hneB (eq_of_isFlat_subset_of_rk_eq hW (fun x hxW ↦
      (hAB ▸ hWF hxW).elim (fun hxA ↦ (h0 ▸ ⟨hxW, hxA⟩ : x ∈ (∅ : Set _)).elim) id)
      (subset_univ _) (by omega)).symm
  have hne1 := hinter hun hne₂ hrkF₂
  have hne2 := hinter (union_comm F₁ F₂ ▸ hun) hne₁ hrkF₁
  exact ⟨hne1, binary_flat_hyperplane_inter_rk hF hW hF₁ hWF (hun ▸ subset_union_left)
      hne₁ hne1 hrk3 hrkW hrkF₁, hne2, binary_flat_hyperplane_inter_rk hF hW hF₂ hWF
      (hun ▸ subset_union_right) hne₂ hne2 hrk3 hrkW hrkF₂⟩

private lemma affGeom_binary_hyperplane_of_surjective {r : ℕ}
    {φ : (Fin (r - 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hsurj : Function.Surjective φ)
    (c : ZMod 2) : (affGeom (ZMod 2) r).IsHyperplane {v | φ v = c} := by
  obtain ⟨p, rfl⟩ := hsurj c
  have hker : Module.finrank (ZMod 2) (LinearMap.ker φ) + 1 = r - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h; omega
  have hfib : (AffineSubspace.mk' p (LinearMap.ker φ) : Set _) = {v | φ v = φ p} := by
    ext v; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
      map_sub, sub_eq_zero]; rfl
  rw [affGeom_def, ← hfib]
  exact affGeomMatroid_isHyperplane_iff.mpr ⟨⟨_, rfl⟩, by
    rw [affGeomMatroid_rk_affineSubspace ⟨p, AffineSubspace.self_mem_mk' _ _⟩,
      AffineSubspace.direction_mk', Module.finrank_fin_fun]; exact hker⟩

private lemma affGeom_binary_diag_coords {r : ℕ} {X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂) :
    3 ≤ r ∧ ∃ φX φY : (Fin (r - 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2, ∃ a₁ b₁ : ZMod 2,
      X₁ = {v | φX v = a₁} ∧ X₂ = {v | φX v = a₁ + 1} ∧
      Y₁ = {v | φY v = b₁} ∧ Y₂ = {v | φY v = b₁ + 1} ∧
      Function.Surjective (LinearMap.prod φX φY) ∧
      ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)) = {v | (φX + φY) v = a₁ + b₁ + 1} := by
  obtain ⟨hr3, φX, φY, hX_eq, -, hY_eq, -, hsurj⟩ := hX.exists_joint_coords hY hXY
  obtain ⟨a₁, ha₁⟩ := hX_eq ▸ (mem_insert X₁ _ : X₁ ∈ ({X₁, X₂} : Set _))
  obtain ⟨a₂, ha₂⟩ := hX_eq ▸ (mem_insert_of_mem X₁ rfl : X₂ ∈ ({X₁, X₂} : Set _))
  obtain ⟨b₁, hb₁⟩ := hY_eq ▸ (mem_insert Y₁ _ : Y₁ ∈ ({Y₁, Y₂} : Set _))
  obtain ⟨b₂, hb₂⟩ := hY_eq ▸ (mem_insert_of_mem Y₁ rfl : Y₂ ∈ ({Y₁, Y₂} : Set _))
  have hz2_add {u v : ZMod 2} (hne : u ≠ v) : v = u + 1 := by
    rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl <;> first | exact (hne rfl).elim | decide
  obtain rfl : a₂ = a₁ + 1 := hz2_add fun h ↦ hneX (ha₁.symm.trans (h ▸ ha₂))
  obtain rfl : b₂ = b₁ + 1 := hz2_add fun h ↦ hneY (hb₁.symm.trans (h ▸ hb₂))
  refine ⟨hr3, φX, φY, a₁, b₁, ha₁.symm, ha₂.symm, hb₁.symm, hb₂.symm, hsurj, ?_⟩
  ext v; rw [← ha₁, ← ha₂, ← hb₁, ← hb₂]
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq, LinearMap.add_apply]
  rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one (φX v) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (φY v) with h2 | h2 <;> rw [h1, h2] <;> decide

/-- **Diagonal Hyperplane Sublemma (`affinebinarydiag`)**: for two disjoint hyperplane
partitions `{X₁, X₂}` (`X₁ ≠ X₂`) and `{Y₁, Y₂}` (`Y₁ ≠ Y₂`) of `affGeom (ZMod 2) r`, the
diagonal union `(X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)` is a hyperplane of `affGeom (ZMod 2) r`. -/
theorem affGeom_binary_diag_isHyperplane {r : ℕ} {X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂) :
    (affGeom (ZMod 2) r).IsHyperplane ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)) := by
  obtain ⟨-, φX, φY, a₁, b₁, -, -, -, -, hsurj, hdiag⟩ :=
    affGeom_binary_diag_coords hX hY hXY hneX hneY
  refine hdiag ▸ affGeom_binary_hyperplane_of_surjective (fun c ↦ ?_) (a₁ + b₁ + 1)
  obtain ⟨v, hv⟩ := hsurj (c, 0)
  exact ⟨v, by simpa [LinearMap.prod_apply] using congr_arg (fun p ↦ p.1 + p.2) hv⟩

private lemma affGeom_binary_indep_four_of_sum_ne_zero {r : ℕ}
    {g₁ g₂ g₃ g₄ : Fin (r - 1) → ZMod 2} (h12 : g₁ ≠ g₂) (h13 : g₁ ≠ g₃) (h23 : g₂ ≠ g₃)
    (h14 : g₁ ≠ g₄) (h24 : g₂ ≠ g₄) (h34 : g₃ ≠ g₄) (hsum : g₁ + g₂ + g₃ + g₄ ≠ 0) :
    ((affGeom (ZMod 2) r) ↾ {g₁, g₂, g₃, g₄}).IsIso (unif 4 4) := by
  obtain ⟨hcl, hrk3, -⟩ := affGeom_binary_plane_eq_four h12 h13 h23
  have hg4_not : g₄ ∉ (affGeom (ZMod 2) r).closure {g₁, g₂, g₃} := hcl ▸ by
    rintro (rfl | rfl | rfl | heq)
    exacts [h14 rfl, h24 rfl, h34 rfl, hsum <| by rw [heq]; exact zmod2_add_self _]
  have hne_rk : (affGeom (ZMod 2) r).rk (insert g₄ {g₁, g₂, g₃}) ≠ 3 := hrk3 ▸ fun heq ↦
    hg4_not (((affGeom (ZMod 2) r).mem_closure_iff_rk_insert_eq
      ((affGeom (ZMod 2) r).isRkFinite_set _) (mem_univ g₄)).mpr heq)
  have hS_eq : ({g₁, g₂, g₃, g₄} : Set (Fin (r - 1) → ZMod 2)) = insert g₄ {g₁, g₂, g₃} := by
    ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have hSc : ({g₁, g₂, g₃, g₄} : Set (Fin (r - 1) → ZMod 2)).ncard = 4 := by
    rw [ncard_insert_of_notMem (by simp [h12, h13, h14]),
      ncard_insert_of_notMem (by simp [h23, h24]), ncard_pair h34]
  have hlt : 3 < (affGeom (ZMod 2) r).rk {g₁, g₂, g₃, g₄} := hS_eq ▸
    lt_of_le_of_ne (hrk3 ▸ (affGeom (ZMod 2) r).rk_mono (subset_insert g₄ _)) hne_rk.symm
  have hle := hSc ▸ (affGeom (ZMod 2) r).rk_le_ncard (toFinite _)
  exact (affGeom_isIso_unif_four_four_iff hSc).mpr (by omega)

private abbrev IsGridCell {α : Type*} (X₁ X₂ Y₁ Y₂ C : Set α) : Prop :=
  ∃ H₁ ∈ ({X₁, X₂} : Set _), ∃ H₂ ∈ ({Y₁, Y₂} : Set _), C = H₁ ∩ H₂

private lemma hasInducedRestriction_unif_four_four_of_two_planes {r : ℕ}
    {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    {C₀ C₁ C₂ C₃ : Set (Fin (r - 1) → ZMod 2)} (hC₀ : IsGridCell X₁ X₂ Y₁ Y₂ C₀)
    (hC₁ : IsGridCell X₁ X₂ Y₁ Y₂ C₁) (hC₂ : IsGridCell X₁ X₂ Y₁ Y₂ C₂)
    (hC₃ : IsGridCell X₁ X₂ Y₁ Y₂ C₃) (hne01 : C₀ ≠ C₁) (hne02 : C₀ ≠ C₂) (hne03 : C₀ ≠ C₃)
    (hne12 : C₁ ≠ C₂) (hne13 : C₁ ≠ C₃) (hne23 : C₂ ≠ C₃) (hC₃_red : C₃ ⊆ R)
    {y z w e u₁ u₂ g₁ g₂ g₃ g₄ : Fin (r - 1) → ZMod 2}
    (hy : y ∈ C₀) (hz : z ∈ C₀) (hyz : y ≠ z) (hw : w ∈ C₁) (he : e ∈ C₂)
    (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (hg₃ : g₃ ∈ G) (hg₄ : g₄ ∈ G) (hu₁ : u₁ ∈ R) (hu₂ : u₂ ∈ R)
    (hset : ({w, y + z + w, y, z, e, y + z + e} : Set _) = {g₁, g₂, g₃, g₄, u₁, u₂})
    {C_a C_b C_c : Set (Fin (r - 1) → ZMod 2)} (hCa : IsGridCell X₁ X₂ Y₁ Y₂ C_a)
    (hCb : IsGridCell X₁ X₂ Y₁ Y₂ C_b) (hCc : IsGridCell X₁ X₂ Y₁ Y₂ C_c)
    (hab : C_a ≠ C_b) (hac : C_a ≠ C_c) (hbc : C_b ≠ C_c)
    (hg₁a : g₁ ∈ C_a) (hg₂a : g₂ ∈ C_a) (hg₁₂ : g₁ ≠ g₂) (hg₃b : g₃ ∈ C_b) (hg₄c : g₄ ∈ C_c) :
    ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4) := by
  classical
  obtain ⟨-, φX, φY, a₁, b₁, hX₁, hX₂, hY₁, hY₂, -, -⟩ :=
    affGeom_binary_diag_coords hX hY hXY hneX hneY
  let π := LinearMap.prod φX φY
  have hcell_fib {C : Set (Fin (r - 1) → ZMod 2)} (hC : IsGridCell X₁ X₂ Y₁ Y₂ C) :
      ∃ q : ZMod 2 × ZMod 2, C = {v | π v = q} := by
    obtain ⟨H₁, h1, H₂, h2, rfl⟩ := hC
    have hmem {A B : Set _} {a b : ZMod 2} (hA : A = {v | φX v = a}) (hB : B = {v | φY v = b}) :
        A ∩ B = {v | π v = (a, b)} := by rw [hA, hB]; ext v; simp [π, Prod.ext_iff]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [⟨(a₁, b₁), hmem hX₁ hY₁⟩, ⟨(a₁, b₁ + 1), hmem hX₁ hY₂⟩,
      ⟨(a₁ + 1, b₁), hmem hX₂ hY₁⟩, ⟨(a₁ + 1, b₁ + 1), hmem hX₂ hY₂⟩]
  obtain ⟨q₀, hC₀_eq⟩ := hcell_fib hC₀; obtain ⟨q₁, hC₁_eq⟩ := hcell_fib hC₁
  obtain ⟨q₂, hC₂_eq⟩ := hcell_fib hC₂; obtain ⟨q₃, hC₃_eq⟩ := hcell_fib hC₃
  obtain ⟨qa, hCa_eq⟩ := hcell_fib hCa; obtain ⟨qb, hCb_eq⟩ := hcell_fib hCb
  obtain ⟨qc, hCc_eq⟩ := hcell_fib hCc
  have hπ {C : Set _} {q} (hC : C = {v | π v = q}) {u} (hu : u ∈ C) : π u = q := by rwa [hC] at hu
  have hne_cell {A B : Set _} {qa qb : ZMod 2 × ZMod 2} (hA : A = {v | π v = qa})
      (hB : B = {v | π v = qb}) (hab_ne : A ≠ B) {p q : Fin (r - 1) → ZMod 2}
      (hp : p ∈ A) (hq : q ∈ B) : p ≠ q := fun hEq ↦ hab_ne <| by
    rw [hA, hB, show qa = qb from (hπ hA hp).symm.trans (hEq ▸ hπ hB hq)]
  have hsum_cell {C : Set _} {q} (hC : C = {v | π v = q}) {t} (ht : t ∈ C) : y + z + t ∈ C := by
    rw [hC]; change π (y + z + t) = q; rw [map_add, map_add, hπ hC₀_eq hy, hπ hC₀_eq hz,
      hπ hC ht, add_assoc, ← add_assoc q₀ q₀ q, zmod2_prod_add_self q₀, zero_add]
  have hx_mem := hsum_cell hC₁_eq hw; have hf_mem := hsum_cell hC₂_eq he
  have hxw := (zmod2_ne_add_left hyz w).symm; have hfe := (zmod2_ne_add_left hyz e).symm
  obtain ⟨hcl₁, hrk₁, -⟩ := affGeom_binary_plane_eq_four hyz
    (hne_cell hC₀_eq hC₁_eq hne01 hy hw) (hne_cell hC₀_eq hC₁_eq hne01 hz hw)
  obtain ⟨hcl₂, hrk₂, -⟩ := affGeom_binary_plane_eq_four hyz
    (hne_cell hC₀_eq hC₂_eq hne02 hy he) (hne_cell hC₀_eq hC₂_eq hne02 hz he)
  have hP₁_eq : ({w, y + z + w, y, z} : Set _) = (affGeom (ZMod 2) r).closure {y, z, w} := by
    rw [hcl₁]; ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have hP₂_eq : ({e, y + z + e, y, z} : Set _) = (affGeom (ZMod 2) r).closure {y, z, e} := by
    rw [hcl₂]; ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  obtain ⟨hF_flat, -, -, hcell⟩ := affGeom_binary_grid_two_planes_three_cells hX hY hXY
    hC₀ hC₁ hC₂ hne01 hne02 hne12 hy hz hw hx_mem he hf_mem
    (hP₁_eq ▸ (affGeom (ZMod 2) r).isFlat_closure _)
    (by rw [hP₁_eq, (affGeom (ZMod 2) r).rk_closure_eq, hrk₁])
    (hP₂_eq ▸ (affGeom (ZMod 2) r).isFlat_closure _)
    (by rw [hP₂_eq, (affGeom (ZMod 2) r).rk_closure_eq, hrk₂])
  let F := (affGeom (ZMod 2) r).closure ({w, y + z + w, y, z} ∪ {e, y + z + e, y, z})
  have hmemF {p} (hp : p ∈ ({w, y + z + w, y, z} : Set _) ∪ {e, y + z + e, y, z}) : p ∈ F :=
    (affGeom (ZMod 2) r).subset_closure _ (subset_univ _) hp
  have hFC (C : Set _) (hC : IsGridCell X₁ X₂ Y₁ Y₂ C) {a b : Fin (r - 1) → ZMod 2}
      (hab_ne : a ≠ b) (ha : a ∈ F ∩ C) (hb : b ∈ F ∩ C) : F ∩ C = {a, b} := by
    obtain ⟨H₁, h1, H₂, h2, rfl⟩ := hC
    exact (eq_of_subset_of_ncard_le (pair_subset ha hb)
      (by rw [ncard_pair hab_ne, hcell H₁ h1 H₂ h2]) (toFinite _)).symm
  have hFC₀ := hFC C₀ hC₀ hyz ⟨hmemF (by simp), hy⟩ ⟨hmemF (by simp), hz⟩
  have hFC₁ := hFC C₁ hC₁ hxw.symm ⟨hmemF (by simp), hw⟩ ⟨hmemF (by simp), hx_mem⟩
  have hFC₂ := hFC C₂ hC₂ hfe.symm ⟨hmemF (by simp), he⟩ ⟨hmemF (by simp), hf_mem⟩
  have hcov (p) : p ∈ C₀ ∨ p ∈ C₁ ∨ p ∈ C₂ ∨ p ∈ C₃ := by
    have hq {A B : Set _} {qa qb : ZMod 2 × ZMod 2} (hA : A = {v | π v = qa})
        (hB : B = {v | π v = qb}) (hne : A ≠ B) : qa ≠ qb := fun h ↦ hne (hA.trans (h ▸ hB.symm))
    let T : Finset (ZMod 2 × ZMod 2) := {q₀, q₁, q₂, q₃}
    have hmem : π p ∈ T := (Finset.eq_univ_of_card T (by
      rw [Finset.card_insert_of_notMem (by simp [hq hC₀_eq hC₁_eq hne01, hq hC₀_eq hC₂_eq hne02,
          hq hC₀_eq hC₃_eq hne03]),
        Finset.card_insert_of_notMem (by simp [hq hC₁_eq hC₂_eq hne12, hq hC₁_eq hC₃_eq hne13]),
        Finset.card_pair (hq hC₂_eq hC₃_eq hne23)]; decide)) ▸ Finset.mem_univ _
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    exacts [Or.inl (hC₀_eq ▸ h), Or.inr (Or.inl (hC₁_eq ▸ h)),
      Or.inr (Or.inr (Or.inl (hC₂_eq ▸ h))), Or.inr (Or.inr (Or.inr (hC₃_eq ▸ h)))]
  have hFG_eq : G ∩ F = {g₁, g₂, g₃, g₄} := by
    have hsub6 : ({w, y + z + w, y, z, e, y + z + e} : Set _) ⊆ F := fun p hp ↦ hmemF <| by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    ext p; refine ⟨fun ⟨hpG, hpF⟩ ↦ ?_, fun hp4 ↦ ⟨?_, hsub6 (hset ▸ by
      rcases hp4 with rfl | rfl | rfl | rfl <;> simp)⟩⟩
    · have hp6 : p ∈ ({w, y + z + w, y, z, e, y + z + e} : Set _) := by
        rcases hcov p with hpC | hpC | hpC | hpC
        · rcases (hFC₀ ▸ ⟨hpF, hpC⟩ : p ∈ ({y, z} : Set _)) with rfl | rfl <;> simp
        · rcases (hFC₁ ▸ ⟨hpF, hpC⟩ : p ∈ ({w, y + z + w} : Set _)) with rfl | rfl <;> simp
        · rcases (hFC₂ ▸ ⟨hpF, hpC⟩ : p ∈ ({e, y + z + e} : Set _)) with rfl | rfl <;> simp
        · exact (disjoint_left.mp hc.disjoint hpG (hC₃_red hpC)).elim
      rcases hset ▸ hp6 with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | (simp; done)
        | exact (disjoint_left.mp hc.disjoint hpG hu₁).elim
        | exact (disjoint_left.mp hc.disjoint hpG hu₂).elim
    · rcases hp4 with rfl | rfl | rfl | rfl <;> assumption
  have hsum_ne : g₁ + g₂ + g₃ + g₄ ≠ 0 := fun h0 ↦ hbc <| by
    have hπ0 := congr_arg π h0
    rw [map_add, map_add, map_add, map_zero, hπ hCa_eq hg₁a, hπ hCa_eq hg₂a, hπ hCb_eq hg₃b,
      hπ hCc_eq hg₄c, zmod2_prod_add_self qa, zero_add] at hπ0
    rw [hCb_eq, hCc_eq, zmod2_prod_eq_of_add_eq_zero hπ0]
  exact (hasInducedRestriction_restrict_iff hc.subset_left).mpr ⟨F, hF_flat, hFG_eq ▸
    affGeom_binary_indep_four_of_sum_ne_zero hg₁₂ (hne_cell hCa_eq hCb_eq hab hg₁a hg₃b)
      (hne_cell hCa_eq hCb_eq hab hg₂a hg₃b) (hne_cell hCa_eq hCc_eq hac hg₁a hg₄c)
      (hne_cell hCa_eq hCc_eq hac hg₂a hg₄c) (hne_cell hCb_eq hCc_eq hbc hg₃b hg₄c) hsum_ne⟩

end GridAndDiagonal

/-! ### 3. Three Grid Sublemmas (`notmonogreen`, `notred`, `notgreen`) -/

section GridSublemmas

private lemma zmod2_fiber_sum_left {V : Type*} [AddCommMonoid V] (φ : V →+ ZMod 2)
    {a b : ZMod 2} {p q s : V} (hp : φ p = a) (hq : φ q = a) (hs : φ s = b) :
    φ (p + q + s) = b := by
  rw [map_add, map_add, hp, hq, hs]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma binary_grid_cell_sum_left {r : ℕ}
    {X₁ X₂ Y₁ Y₂ C_same C_other : Set (Fin (r - 1) → ZMod 2)}
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hSame : IsGridCell X₁ X₂ Y₁ Y₂ C_same) (hOther : IsGridCell X₁ X₂ Y₁ Y₂ C_other)
    {p q s : Fin (r - 1) → ZMod 2} (hp : p ∈ C_same) (hq : q ∈ C_same) (hs : s ∈ C_other) :
    p + q + s ∈ C_other := by
  obtain ⟨-, φX, φY, a₁, b₁, hX₁, hX₂, hY₁, hY₂, -⟩ :=
    affGeom_binary_diag_coords hX hY hXY hneX hneY
  have hfib {C : Set (Fin (r - 1) → ZMod 2)} (hC : IsGridCell X₁ X₂ Y₁ Y₂ C) :
      ∃ a b, C = {v | φX v = a} ∩ {v | φY v = b} := by
    obtain ⟨H₁, h1, H₂, h2, rfl⟩ := hC
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [⟨a₁, b₁, by rw [hX₁, hY₁]⟩, ⟨a₁, b₁ + 1, by rw [hX₁, hY₂]⟩,
      ⟨a₁ + 1, b₁, by rw [hX₂, hY₁]⟩, ⟨a₁ + 1, b₁ + 1, by rw [hX₂, hY₂]⟩]
  obtain ⟨ax, ay, rfl⟩ := hfib hSame; obtain ⟨bx, by_, rfl⟩ := hfib hOther
  exact ⟨zmod2_fiber_sum_left φX.toAddMonoidHom hp.1 hq.1 hs.1,
    zmod2_fiber_sum_left φY.toAddMonoidHom hp.2 hq.2 hs.2⟩

private lemma binary_flat_sum_three_mem {r : ℕ} {F : Set (Fin (r - 1) → ZMod 2)}
    (hF : (affGeom (ZMod 2) r).IsFlat F) {a b c : Fin (r - 1) → ZMod 2}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) : a + b + c ∈ F := by
  obtain ⟨S, rfl⟩ := affGeomMatroid_isFlat_iff.mp hF
  simpa [vadd_eq_add, vsub_eq_sub, sub_eq_add_neg, zmod2_neg, add_comm b a] using
    AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hb ha) hc

private lemma binary_flat_sdiff_nonempty_of_rk_eq {r : ℕ}
    {A B : Set (Fin (r - 1) → ZMod 2)} (hA : (affGeom (ZMod 2) r).IsFlat A)
    (hrk : (affGeom (ZMod 2) r).rk A = (affGeom (ZMod 2) r).rk B)
    (hne : A ≠ B) : (A \ B).Nonempty :=
  nonempty_iff_ne_empty.mpr fun h0 ↦ hne
    (eq_of_isFlat_subset_of_rk_eq hA (Set.sdiff_eq_empty.mp h0) (subset_univ _) hrk.symm).symm

private lemma binary_grid_cell_ne {r : ℕ} {X₁ X₂ Y₁ Y₂ H₁ H₂ K₁ K₂ : Set (Fin (r - 1) → ZMod 2)}
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂})
    (hH₁ : H₁ ∈ ({X₁, X₂} : Set _)) (hH₂ : H₂ ∈ ({Y₁, Y₂} : Set _))
    (hK₁ : K₁ ∈ ({X₁, X₂} : Set _)) (hK₂ : K₂ ∈ ({Y₁, Y₂} : Set _))
    (hne : H₁ ≠ K₁ ∨ H₂ ≠ K₂) : H₁ ∩ H₂ ≠ K₁ ∩ K₂ := by
  obtain ⟨⟨p, hp⟩, -⟩ := hX.cell_nonempty_and_rk hY hXY hH₁ hH₂
  rcases hne with h1 | h2
  · exact fun hEq ↦ disjoint_left.mp (hX.disjoint_of_ne hH₁ hK₁ h1) hp.1 (hEq ▸ hp).1
  · exact fun hEq ↦ disjoint_left.mp (hY.disjoint_of_ne hH₂ hK₂ h2) hp.2 (hEq ▸ hp).2

private lemma cell12 {α : Type*} (X₁ X₂ Y₁ Y₂ : Set α) : IsGridCell X₁ X₂ Y₁ Y₂ (X₁ ∩ Y₂) :=
  ⟨X₁, mem_insert _ _, Y₂, mem_insert_of_mem _ rfl, rfl⟩
private lemma cell21 {α : Type*} (X₁ X₂ Y₁ Y₂ : Set α) : IsGridCell X₁ X₂ Y₁ Y₂ (X₂ ∩ Y₁) :=
  ⟨X₂, mem_insert_of_mem _ rfl, Y₁, mem_insert _ _, rfl⟩
private lemma cell22 {α : Type*} (X₁ X₂ Y₁ Y₂ : Set α) : IsGridCell X₁ X₂ Y₁ Y₂ (X₂ ∩ Y₂) :=
  ⟨X₂, mem_insert_of_mem _ rfl, Y₂, mem_insert_of_mem _ rfl, rfl⟩

private lemma binary_grid_cells_ne {r : ℕ} {X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂) :
    X₂ ∩ Y₁ ≠ X₂ ∩ Y₂ ∧ X₂ ∩ Y₁ ≠ X₁ ∩ Y₂ ∧ X₂ ∩ Y₂ ≠ X₁ ∩ Y₂ :=
  ⟨binary_grid_cell_ne hX hY hXY (mem_insert_of_mem _ rfl) (mem_insert _ _)
      (mem_insert_of_mem _ rfl) (mem_insert_of_mem _ rfl) (Or.inr hneY),
    binary_grid_cell_ne hX hY hXY (mem_insert_of_mem _ rfl) (mem_insert _ _)
      (mem_insert _ _) (mem_insert_of_mem _ rfl) (Or.inl hneX.symm),
    binary_grid_cell_ne hX hY hXY (mem_insert_of_mem _ rfl) (mem_insert_of_mem _ rfl)
      (mem_insert _ _) (mem_insert_of_mem _ rfl) (Or.inl hneX.symm)⟩

private lemma binary_flat_compl_hyperplane {r : ℕ} {C S : Set (Fin (r - 1) → ZMod 2)}
    (hC : (affGeom (ZMod 2) r).IsFlat C) (hS : (affGeom (ZMod 2) r).IsFlat S)
    (hSC : S ⊆ C) (hrk2 : 2 ≤ (affGeom (ZMod 2) r).rk C)
    (hrkS : (affGeom (ZMod 2) r).rk S + 1 = (affGeom (ZMod 2) r).rk C) :
    (affGeom (ZMod 2) r).IsFlat (C \ S) ∧
      (affGeom (ZMod 2) r).rk (C \ S) + 1 = (affGeom (ZMod 2) r).rk C := by
  let e := affGeomRestrictIso hC (affGeom_rk_pos_iff_nonempty.mp (by omega))
  have hSE : S ⊆ ((affGeom (ZMod 2) r) ↾ C).E := restrict_ground_eq.symm ▸ hSC
  have hF_hyp := (iso_isHyperplane_image_iff e.symm sdiff_subset).mpr
    (affGeom_binary_compl_isHyperplane hrk2
      ((iso_isHyperplane_image_iff e hSE).mpr (binary_restrict_isHyperplane hC hS hSC hrkS)))
  rw [e.symm.image_sdiff, e.symm.image_ground, restrict_ground_eq,
    e.symm_image_image hSE] at hF_hyp
  exact ⟨hC.of_isFlat_restrict hF_hyp.isFlat, by
    simpa [restrict_rk_eq _ sdiff_subset, ← rk_ground, restrict_ground_eq,
      restrict_rk_eq _ Subset.rfl] using (isHyperplane_iff_rk_add_one_eq_rank.mp hF_hyp).2⟩

private lemma not_isRedFlat_of_green_subhyperplane {r : ℕ}
    {G R C S : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hC : (affGeom (ZMod 2) r).IsFlat C) (hS : (affGeom (ZMod 2) r).IsFlat S)
    (hSC : S ⊆ C) (hSG : S ⊆ G) (hrk2 : 2 ≤ (affGeom (ZMod 2) r).rk C)
    (hrkS : (affGeom (ZMod 2) r).rk S + 1 = (affGeom (ZMod 2) r).rk C) :
    ¬ IsRedFlat (affGeom (ZMod 2) r) R C := fun hRed ↦ by
  obtain ⟨-, hrkComp⟩ := binary_flat_compl_hyperplane hC hS hSC hrk2 hrkS
  have hle := (affGeom (ZMod 2) r).rk_mono (show R ∩ C ⊆ C \ S from fun _ ⟨hxR, hxC⟩ ↦
    ⟨hxC, fun hxS ↦ disjoint_left.mp hc.disjoint (hSG hxS) hxR⟩)
  have := hRed.rk_inter_eq; omega

private lemma binary_restrictTarget_compl_subset_flat_or {r : ℕ}
    {G R D : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hD : (affGeom (ZMod 2) r).IsFlat D) (hrkD : 2 ≤ (affGeom (ZMod 2) r).rk D)
    (hGD : IsFlatTarget ((affGeom (ZMod 2) r) ↾ D) (G ∩ D)) :
    ∃ F, (affGeom (ZMod 2) r).IsFlat F ∧ F ⊆ D ∧
      (affGeom (ZMod 2) r).rk F + 1 = (affGeom (ZMod 2) r).rk D ∧
      (G ∩ D ⊆ F ∨ R ∩ D ⊆ F) := by
  rcases (binaryAffRestrictTarget_rank_dichotomy hc hD
    (affGeom_rk_pos_iff_nonempty.mp (by omega)) hGD).1 with ⟨hgr, -⟩ | ⟨hred, -⟩ | hhalf
  · obtain ⟨Z, hZ, hZG, hrkZ⟩ :=
      affRestrictTarget_exists_monochromatic_subflat_of_isGreenFlat hgr hrkD hGD
    obtain ⟨hDZ, hrkDZ⟩ :=
      binary_flat_compl_hyperplane hD hZ (hZG.trans inter_subset_right) hrkD hrkZ
    exact ⟨D \ Z, hDZ, sdiff_subset, hrkDZ, Or.inr fun _ ⟨hxR, hxD⟩ ↦
      ⟨hxD, fun hxZ ↦ disjoint_left.mp hc.disjoint (hZG hxZ).1 hxR⟩⟩
  · obtain ⟨Z, hZ, hZR, hrkZ⟩ := affRestrictTarget_exists_monochromatic_subflat_of_isRedFlat
      hred hrkD ((hc.restrict_flat hD.subset_ground).isFlatTarget_iff.mp hGD)
    obtain ⟨hDZ, hrkDZ⟩ :=
      binary_flat_compl_hyperplane hD hZ (hZR.trans inter_subset_right) hrkD hrkZ
    exact ⟨D \ Z, hDZ, sdiff_subset, hrkDZ, Or.inl fun _ ⟨hxG, hxD⟩ ↦
      ⟨hxD, fun hxZ ↦ disjoint_left.mp hc.disjoint hxG (hZR hxZ).1⟩⟩
  · exact ⟨G ∩ D, hhalf.isFlat_green, inter_subset_right, hhalf.rk_green_add_one,
      Or.inl Subset.rfl⟩

private lemma u44_of_grid_caseA {r : ℕ} {G R X₁ X₂ Y₁ Y₂ C₀ C₁ C₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hC₀ : IsGridCell X₁ X₂ Y₁ Y₂ C₀) (hC₁ : IsGridCell X₁ X₂ Y₁ Y₂ C₁)
    (hC₂ : IsGridCell X₁ X₂ Y₁ Y₂ C₂) (hne01 : C₀ ≠ C₁) (hne02 : C₀ ≠ C₂) (hne12 : C₁ ≠ C₂)
    (hF11_red : X₁ ∩ Y₁ ⊆ R) {y z w w' e e' : Fin (r - 1) → ZMod 2}
    (hy : y ∈ C₀) (hz : z ∈ C₀) (hyG : y ∈ G) (hzR : z ∈ R) (hw : w ∈ C₁) (hw' : w' ∈ C₁)
    (hwG : w ∈ G) (hw'G : w' ∈ G) (hww' : y + z + w = w') (he : e ∈ C₂) (he' : e' ∈ C₂)
    (heR : e ∈ R) (he'G : e' ∈ G) (hee' : y + z + e = e') :
    ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4) := by
  have hyz : y ≠ z := fun hEq ↦ disjoint_left.mp hc.disjoint hyG (hEq ▸ hzR)
  exact hasInducedRestriction_unif_four_four_of_two_planes hc hX hY hXY hneX hneY
    hC₀ hC₁ hC₂ ⟨X₁, mem_insert _ _, Y₁, mem_insert _ _, rfl⟩
    hne01 hne02 (fun h ↦ disjoint_left.mp hc.disjoint hyG (hF11_red (h ▸ hy)))
    hne12 (fun h ↦ disjoint_left.mp hc.disjoint hwG (hF11_red (h ▸ hw)))
    (fun h ↦ disjoint_left.mp hc.disjoint he'G (hF11_red (h ▸ he'))) hF11_red
    hy hz hyz hw he hwG hw'G hyG he'G hzR heR
    (by rw [hww', hee']; ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
    hC₁ hC₀ hC₂ hne01.symm hne12 hne02 hw hw'
    (fun hEq ↦ zmod2_ne_add_left hyz w (hEq.trans hww'.symm)) hy he'

private lemma binary_grid_cell_flats_and_rks {r : ℕ} {X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hr5 : 5 ≤ r) (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂) :
    (affGeom (ZMod 2) r).IsFlat (X₁ ∩ Y₂) ∧ (affGeom (ZMod 2) r).rk (X₁ ∩ Y₂) + 2 = r ∧
    (affGeom (ZMod 2) r).IsFlat (X₂ ∩ Y₁) ∧ (affGeom (ZMod 2) r).rk (X₂ ∩ Y₁) + 2 = r ∧
    (affGeom (ZMod 2) r).IsFlat (X₂ ∩ Y₂) ∧ (affGeom (ZMod 2) r).rk (X₂ ∩ Y₂) + 2 = r ∧
    (affGeom (ZMod 2) r).rk X₂ + 1 = r ∧ (affGeom (ZMod 2) r).rk Y₂ + 1 = r ∧
    (affGeom (ZMod 2) r).rk ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)) + 1 = r := by
  obtain ⟨-, hfl12, hrk12⟩ :=
    hX.cell_nonempty_and_rk hY hXY (mem_insert _ _) (mem_insert_of_mem _ rfl)
  obtain ⟨-, hfl21, hrk21⟩ :=
    hX.cell_nonempty_and_rk hY hXY (mem_insert_of_mem _ rfl) (mem_insert _ _)
  obtain ⟨-, hfl22, hrk22⟩ :=
    hX.cell_nonempty_and_rk hY hXY (mem_insert_of_mem _ rfl) (mem_insert_of_mem _ rfl)
  exact ⟨hfl12, hrk12, hfl21, hrk21, hfl22, hrk22,
    affGeom_hyperplane_rk (by omega) (hX.isHyperplane (mem_insert_of_mem X₁ rfl)),
    affGeom_hyperplane_rk (by omega) (hY.isHyperplane (mem_insert_of_mem Y₁ rfl)),
    affGeom_hyperplane_rk (by omega) (affGeom_binary_diag_isHyperplane hX hY hXY hneX hneY)⟩

private lemma binary_grid_exists_green_in_F12 {r : ℕ}
    {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hr5 : 5 ≤ r)
    (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hF11_red : X₁ ∩ Y₁ ⊆ R) : ∃ h ∈ G, h ∈ X₁ ∩ Y₂ := by
  obtain ⟨-, hrkG, -⟩ := affMinimalNonTarget_rk_compl_eq hc hG
  have hrkX₂ := affGeom_hyperplane_rk (by omega) (hX.isHyperplane (mem_insert_of_mem X₁ rfl))
  obtain ⟨h, hhG, hhX₂⟩ := not_subset.mp fun (hsub : G ⊆ X₂) ↦ by
    have := (affGeom (ZMod 2) r).rk_mono hsub; omega
  have hhX₁ : h ∈ X₁ := ((by rw [← sUnion_pair, hX.sUnion_eq] : X₁ ∪ X₂ = Set.univ) ▸
    mem_univ h).resolve_right hhX₂
  exact ⟨h, hhG, hhX₁, ((by rw [← sUnion_pair, hY.sUnion_eq] : Y₁ ∪ Y₂ = Set.univ) ▸
    mem_univ h).resolve_left fun hm ↦ disjoint_left.mp hc.disjoint hhG (hF11_red ⟨hhX₁, hm⟩)⟩

private lemma binary_grid_red_in_F12 {r : ℕ} {R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hr5 : 5 ≤ r) (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂})
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁) : ∃ u₂ ∈ R, u₂ ∈ X₁ ∩ Y₂ := by
  have hrkX₁ := affGeom_hyperplane_rk (by omega) (hX.isHyperplane (mem_insert X₁ _))
  obtain ⟨-, -, hrk11⟩ := hX.cell_nonempty_and_rk hY hXY (mem_insert X₁ _) (mem_insert Y₁ _)
  exact nonempty_inter_of_rk_inter_eq_of_union (by rw [← inter_union_distrib_left, ← sUnion_pair,
    hY.sUnion_eq, inter_univ]) hX₁_red.rk_inter_eq (by omega)

private lemma binary_grid_red_in_F21 {r : ℕ} {R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hr5 : 5 ≤ r) (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂})
    (hY₁_red : IsRedFlat (affGeom (ZMod 2) r) R Y₁) : ∃ u₀ ∈ R, u₀ ∈ X₂ ∩ Y₁ := by
  simpa only [inter_comm] using binary_grid_red_in_F12 hr5 hY hX hXY.symm hY₁_red

private lemma binary_grid_Z_ranks {r : ℕ} {G R X₁ X₂ Y₁ Y₂ Z : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hr5 : 5 ≤ r)
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hZ : (affGeom (ZMod 2) r).IsFlat Z) (hZGD : Z ⊆ G ∩ ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)))
    (hrkZ : (affGeom (ZMod 2) r).rk Z + 1 = (affGeom (ZMod 2) r).rk ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)))
    {u₂ u₀ : Fin (r - 1) → ZMod 2} (hu₂R : u₂ ∈ R) (hu₂12 : u₂ ∈ X₁ ∩ Y₂)
    (hu₀R : u₀ ∈ R) (hu₀21 : u₀ ∈ X₂ ∩ Y₁) :
    (affGeom (ZMod 2) r).rk (Z ∩ (X₁ ∩ Y₂)) + 3 = r ∧
      (affGeom (ZMod 2) r).rk (Z ∩ (X₂ ∩ Y₁)) + 3 = r := by
  obtain ⟨hfl12, hrk12, hfl21, hrk21, -, -, -, -, hrkD⟩ :=
    binary_grid_cell_flats_and_rks hr5 hX hY hXY hneX hneY
  obtain ⟨-, hrkZ12, -, hrkZ21⟩ := binary_distinct_hyperplanes_of_union
    (affGeom_binary_diag_isHyperplane hX hY hXY hneX hneY).isFlat hfl12 hfl21 hZ rfl
    (hZGD.trans inter_subset_right) (fun h ↦ disjoint_left.mp hc.disjoint (hZGD (h ▸ hu₂12)).1
      hu₂R) (fun h ↦ disjoint_left.mp hc.disjoint (hZGD (h ▸ hu₀21)).1 hu₀R)
    (by omega) (by omega) (by omega) hrkZ
  exact ⟨by omega, by omega⟩

private lemma binary_grid_V_data {r : ℕ} {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hr5 : 5 ≤ r) (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hX₂_green : IsGreenFlat (affGeom (ZMod 2) r) G X₂) {u₀ u₁ : Fin (r - 1) → ZMod 2}
    (hu₀R : u₀ ∈ R) (hu₀21 : u₀ ∈ X₂ ∩ Y₁) (hu₁R : u₁ ∈ R) (hu₁22 : u₁ ∈ X₂ ∩ Y₂) :
    ∃ V, (affGeom (ZMod 2) r).IsFlat V ∧ V ⊆ G ∩ X₂ ∧
      (affGeom (ZMod 2) r).rk V + 1 = (affGeom (ZMod 2) r).rk X₂ ∧
      (affGeom (ZMod 2) r).rk (V ∩ (X₂ ∩ Y₁)) + 3 = r ∧
      (affGeom (ZMod 2) r).rk (V ∩ (X₂ ∩ Y₂)) + 3 = r ∧ (V ∩ (X₂ ∩ Y₂)).Nonempty := by
  have hX₂_hyp := hX.isHyperplane (mem_insert_of_mem X₁ rfl)
  obtain ⟨-, -, hfl21, hrk21, hfl22, hrk22, hrkX₂, -, -⟩ :=
    binary_grid_cell_flats_and_rks hr5 hX hY hXY hneX hneY
  have hX₂_un : (X₂ ∩ Y₁) ∪ (X₂ ∩ Y₂) = X₂ := by
    rw [← inter_union_distrib_left, ← sUnion_pair, hY.sUnion_eq, inter_univ]
  obtain ⟨V, hV, hVGX₂, hrkV⟩ := affRestrictTarget_exists_monochromatic_subflat_of_isGreenFlat
    hX₂_green (by omega) (hG.inter_flat hX₂_hyp.isFlat hX₂_hyp.ssubset_ground)
  obtain ⟨-, hrkV21, hneV22, hrkV22⟩ := binary_distinct_hyperplanes_of_union hX₂_hyp.isFlat
    hfl21 hfl22 hV hX₂_un (hVGX₂.trans inter_subset_right)
    (fun hEq ↦ disjoint_left.mp hc.disjoint (hVGX₂ (hEq ▸ hu₀21)).1 hu₀R)
    (fun hEq ↦ disjoint_left.mp hc.disjoint (hVGX₂ (hEq ▸ hu₁22)).1 hu₁R)
    (by omega) (by omega) (by omega) hrkV
  exact ⟨V, hV, hVGX₂, hrkV, by omega, by omega, hneV22⟩

private lemma notmonogreen_aux {r : ℕ} {G R X₁ X₂ Y₁ Y₂ F : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hno : ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4))
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hX₂_green : IsGreenFlat (affGeom (ZMod 2) r) G X₂)
    (hF11_red : X₁ ∩ Y₁ ⊆ R) (hF22_green : X₂ ∩ Y₂ ⊆ G) (hF_flat : (affGeom (ZMod 2) r).IsFlat F)
    (hrkF : (affGeom (ZMod 2) r).rk F + 1 = (affGeom (ZMod 2) r).rk ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)))
    (hGD_sub : G ∩ ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)) ⊆ F) : False := by
  have hr5 := binaryAffMinimalNonTarget_five_le_r_of_no_unif_four_four hG hno
  obtain ⟨hfl12, hrk12, -, -, -, hrk22, hrkX₂, -, hrkD⟩ :=
    binary_grid_cell_flats_and_rks hr5 hX hY hXY hneX hneY
  obtain ⟨hne22, -, -⟩ :=
    hX.cell_nonempty_and_rk hY hXY (mem_insert_of_mem X₁ rfl) (mem_insert_of_mem Y₁ rfl)
  have hdisjX := hX.disjoint_of_ne (mem_insert _ _) (mem_insert_of_mem _ rfl) hneX
  have hX₂_un : (X₂ ∩ Y₂) ∪ (X₂ ∩ Y₁) = X₂ := by
    rw [← inter_union_distrib_left, union_comm Y₂ Y₁, ← sUnion_pair, hY.sUnion_eq, inter_univ]
  obtain ⟨f, hfG, hf21⟩ :=
    nonempty_inter_of_rk_inter_eq_of_union hX₂_un hX₂_green.rk_inter_eq (by omega)
  obtain ⟨h, hhG, hh12⟩ := binary_grid_exists_green_in_F12 hc hr5 hG hX hY hF11_red
  have hne12F : X₁ ∩ Y₂ ≠ F := fun hEq ↦
    disjoint_left.mp hdisjX (hEq ▸ hGD_sub ⟨hfG, Or.inr hf21⟩).1 hf21.1
  obtain ⟨x, hx12, hxF⟩ := binary_flat_sdiff_nonempty_of_rk_eq hfl12 (by omega) hne12F
  have hxR : x ∈ R := (hc.mem_or_mem (mem_univ x)).resolve_left fun hxG ↦
    hxF (hGD_sub ⟨hxG, Or.inl hx12⟩)
  let y := f + h + x
  have hy21 : y ∈ X₂ ∩ Y₁ := (show h + x + f = y by dsimp [y]; abel) ▸
    binary_grid_cell_sum_left hX hY hXY hneX hneY
      (cell12 X₁ X₂ Y₁ Y₂) (cell21 X₁ X₂ Y₁ Y₂) hh12 hx12 hf21
  have hyF : y ∉ F := fun hy ↦ hxF <| by
    have hsum := binary_flat_sum_three_mem hF_flat
      (hGD_sub ⟨hfG, Or.inr hf21⟩) (hGD_sub ⟨hhG, Or.inl hh12⟩) hy
    rwa [show f + h + y = f + h + (f + h + x) from rfl, zmod2_add_cancel_two] at hsum
  have hyR : y ∈ R := (hc.mem_or_mem (mem_univ y)).resolve_left fun hyG ↦
    hyF (hGD_sub ⟨hyG, Or.inr hy21⟩)
  obtain ⟨g, hg22⟩ := hne22
  have hg'22 : f + y + g ∈ X₂ ∩ Y₂ := binary_grid_cell_sum_left hX hY hXY hneX hneY
    (cell21 X₁ X₂ Y₁ Y₂) (cell22 X₁ X₂ Y₁ Y₂) hf21 hy21 hg22
  have hne := binary_grid_cells_ne hX hY hXY hneX hneY
  exact hno <| u44_of_grid_caseA hc hX hY hXY hneX hneY (cell21 X₁ X₂ Y₁ Y₂)
    (cell22 X₁ X₂ Y₁ Y₂) (cell12 X₁ X₂ Y₁ Y₂) hne.1 hne.2.1 hne.2.2 hF11_red hf21 hy21
    hfG hyR hg22 hg'22 (hF22_green hg22) (hF22_green hg'22) rfl hx12 hh12 hxR hhG
    (by rw [show f + y + x = (f + x) + (f + x + h) by dsimp [y]; abel, zmod2_add_cancel_two])

/-- **Sublemma (`notmonogreen`)**: in the binary grid configuration of Theorem 1.3
(`affinetargetq2`), the diagonal-opposite cell `X₂ ∩ Y₂` cannot be monochromatic green. -/
theorem binaryAffMinimalNonTarget_F22_not_subset_green {r : ℕ}
    {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hno : ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4))
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁)
    (hX₂_green : IsGreenFlat (affGeom (ZMod 2) r) G X₂)
    (hF11_red : X₁ ∩ Y₁ ⊆ R) :
    ¬ (X₂ ∩ Y₂ ⊆ G) := by
  intro hF22_green
  have hr5 := binaryAffMinimalNonTarget_five_le_r_of_no_unif_four_four hG hno
  obtain ⟨-, -, -, -, hfl22, hrk22, _, hrkY₂, hrkD⟩ :=
    binary_grid_cell_flats_and_rks hr5 hX hY hXY hneX hneY
  have hD_hyp := affGeom_binary_diag_isHyperplane hX hY hXY hneX hneY
  obtain ⟨h, hhG, hh12⟩ := binary_grid_exists_green_in_F12 hc hr5 hG hX hY hF11_red
  have hY₂_green : IsGreenFlat (affGeom (ZMod 2) r) G Y₂ :=
    isGreenFlat_of_subflat_mem_sdiff (hY.isHyperplane (mem_insert_of_mem Y₁ rfl)).isFlat
      (isGreenFlat_iff.mpr ⟨hfl22, by rw [inter_eq_self_of_subset_right hF22_green]⟩)
      inter_subset_right (by omega) hhG hh12.2 fun hm ↦
        disjoint_left.mp (hX.disjoint_of_ne (mem_insert _ _) (mem_insert_of_mem _ rfl) hneX)
          hh12.1 hm.1
  obtain ⟨F, hF_flat, _, hrkF, hGD_or⟩ := binary_restrictTarget_compl_subset_flat_or hc
    hD_hyp.isFlat (by omega) (hG.inter_flat hD_hyp.isFlat hD_hyp.ssubset_ground)
  rcases hGD_or with hGF | hRF
  · exact notmonogreen_aux hc hG hno hX hY hXY hneX hneY hX₂_green hF11_red hF22_green
      hF_flat hrkF hGF
  · have hD_eq := union_comm (X₁ ∩ Y₂) (X₂ ∩ Y₁)
    exact notmonogreen_aux hc.symm (hc.isMinimalNonTarget_affGeom_iff.mp hG)
      (binaryAff_compl_not_hasInducedRestriction_unif_four_four hc hno)
      (by rwa [pair_comm]) (by rwa [pair_comm]) (by simpa only [pair_comm] using hXY)
      hneX.symm hneY.symm (isRedFlat_iff_isGreenFlat.mp hX₁_red)
      hF22_green hF11_red hF_flat (hD_eq ▸ hrkF) (hD_eq ▸ hRF)

/-- **Sublemma (`notred`)**: in the binary grid configuration of Theorem 1.3 (`affinetargetq2`),
the diagonal hyperplane `(X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)` is not red. -/
theorem binaryAffMinimalNonTarget_diag_not_isRedFlat {r : ℕ}
    {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hno : ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4))
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁)
    (hX₂_green : IsGreenFlat (affGeom (ZMod 2) r) G X₂)
    (hF11_red : X₁ ∩ Y₁ ⊆ R) :
    ¬ IsRedFlat (affGeom (ZMod 2) r) R ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)) := by
  intro hD_red
  obtain ⟨u, hu22, huG⟩ := not_subset.mp (binaryAffMinimalNonTarget_F22_not_subset_green
    hc hG hno hX hY hXY hneX hneY hX₁_red hX₂_green hF11_red)
  have huR : u ∈ R := (hc.mem_or_mem (mem_univ u)).resolve_left huG
  have hr5 := binaryAffMinimalNonTarget_five_le_r_of_no_unif_four_four hG hno
  obtain ⟨hfl12, hrk12, hfl21, hrk21, hfl22, hrk22, hrkX₂, hrkY₂, hrkD⟩ :=
    binary_grid_cell_flats_and_rks hr5 hX hY hXY hneX hneY
  have hX₂_hyp := hX.isHyperplane (mem_insert_of_mem X₁ rfl)
  have hY₂_hyp := hY.isHyperplane (mem_insert_of_mem Y₁ rfl)
  have hD_hyp := affGeom_binary_diag_isHyperplane hX hY hXY hneX hneY
  have hdisjX := hX.disjoint_of_ne (mem_insert _ _) (mem_insert_of_mem _ rfl) hneX
  have hdisjY := hY.disjoint_of_ne (mem_insert _ _) (mem_insert_of_mem _ rfl) hneY
  obtain ⟨h, hhG, hh12⟩ := binary_grid_exists_green_in_F12 hc hr5 hG hX hY hF11_red
  have hGD_tgt := hG.inter_flat hD_hyp.isFlat hD_hyp.ssubset_ground
  have hor := (binaryAffRestrictTarget_rank_dichotomy hc.symm hD_hyp.isFlat
    (affGeom_hyperplane_nonempty (by omega) hD_hyp)
    ((hc.restrict_flat hD_hyp.subset_ground).isFlatTarget_iff.mp hGD_tgt)).2
    (isRedFlat_iff_isGreenFlat.mp hD_red)
    (binary_restrict_isHyperplane hD_hyp.isFlat hfl12 subset_union_left (by omega))
    (binary_restrict_isHyperplane hD_hyp.isFlat hfl21 subset_union_right (by omega))
    (hdisjX.mono inter_subset_left inter_subset_left)
  have hred21_absurd : IsRedFlat (affGeom (ZMod 2) r) R (X₂ ∩ Y₁) → False := fun h21 ↦ by
    have hX₂_red := isRedFlat_of_subflat_mem_sdiff hX₂_hyp.isFlat h21 inter_subset_left (by omega)
      huR hu22.1 fun hm ↦ disjoint_left.mp hdisjY hm.2 hu22.2
    rcases (binaryAffRestrictTarget_rank_dichotomy hc hX₂_hyp.isFlat
      (affGeom_hyperplane_nonempty (by omega) hX₂_hyp)
      (hG.inter_flat hX₂_hyp.isFlat hX₂_hyp.ssubset_ground)).1 with ⟨_, hnr⟩ | ⟨_, hng⟩ | hh
    exacts [hnr hX₂_red, hng hX₂_green, hh.not_isGreenFlat hX₂_green]
  rcases hor with h12_rk | h21_rk
  · have hred12 : IsRedFlat (affGeom (ZMod 2) r) R (X₁ ∩ Y₂) :=
      isRedFlat_iff.mpr ⟨hfl12, by omega⟩
    have h21_half : IsHalfGreenHalfRedFlat (affGeom (ZMod 2) r) G R (X₂ ∩ Y₁) := by
      rcases (binaryAffRestrictTarget_rank_dichotomy hc hfl21
        (hX.cell_nonempty_and_rk hY hXY (mem_insert_of_mem X₁ rfl) (mem_insert Y₁ _)).1
        (hG.inter_flat hfl21 (inter_subset_left.trans_ssubset hX₂_hyp.ssubset_ground))).1 with
        ⟨h21_gr, -⟩ | ⟨h21_rd, -⟩ | hh
      · have hD_gr := isGreenFlat_of_subflat_mem_sdiff hD_hyp.isFlat h21_gr subset_union_right
          (by omega) hhG (Or.inl hh12) fun hm ↦ disjoint_left.mp hdisjX hh12.1 hm.1
        rcases (binaryAffRestrictTarget_rank_dichotomy hc hD_hyp.isFlat
          (affGeom_hyperplane_nonempty (by omega) hD_hyp) hGD_tgt).1 with
          ⟨_, hnr⟩ | ⟨_, hng⟩ | hhD
        exacts [(hnr hD_red).elim, (hng hD_gr).elim, (hhD.not_isGreenFlat hD_gr).elim]
      exacts [(hred21_absurd h21_rd).elim, hh]
    have h21_gr_rk := h21_half.rk_green_add_one
    have hX₂_hor := (binaryAffRestrictTarget_rank_dichotomy hc hX₂_hyp.isFlat
      (affGeom_hyperplane_nonempty (by omega) hX₂_hyp)
      (hG.inter_flat hX₂_hyp.isFlat hX₂_hyp.ssubset_ground)).2 hX₂_green
      (binary_restrict_isHyperplane hX₂_hyp.isFlat hfl21 inter_subset_left (by omega))
      (binary_restrict_isHyperplane hX₂_hyp.isFlat hfl22 inter_subset_left (by omega))
      (hdisjY.mono inter_subset_right inter_subset_right)
    have hY₂_gr := isGreenFlat_of_subflat_mem_sdiff hY₂_hyp.isFlat
      (isGreenFlat_iff.mpr ⟨hfl22, by omega⟩) inter_subset_right (by omega)
      hhG hh12.2 fun hm ↦ disjoint_left.mp hdisjX hh12.1 hm.1
    have hY₂_rd := isRedFlat_of_subflat_mem_sdiff hY₂_hyp.isFlat hred12 inter_subset_right
      (by omega) huR hu22.2 fun hm ↦ disjoint_left.mp hdisjX hm.1 hu22.1
    rcases (binaryAffRestrictTarget_rank_dichotomy hc hY₂_hyp.isFlat
      (affGeom_hyperplane_nonempty (by omega) hY₂_hyp)
      (hG.inter_flat hY₂_hyp.isFlat hY₂_hyp.ssubset_ground)).1 with ⟨_, hnr⟩ | ⟨_, hng⟩ | hhY₂
    exacts [hnr hY₂_rd, hng hY₂_gr, hhY₂.not_isGreenFlat hY₂_gr]
  · exact hred21_absurd (isRedFlat_iff.mpr ⟨hfl21, by omega⟩)

private lemma notgreen_of_isGreenFlat_F21 {r : ℕ}
    {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hno : ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4))
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁)
    (hX₂_green : IsGreenFlat (affGeom (ZMod 2) r) G X₂)
    (hY₁_red : IsRedFlat (affGeom (ZMod 2) r) R Y₁) (hF11_red : X₁ ∩ Y₁ ⊆ R)
    (hD_green : IsGreenFlat (affGeom (ZMod 2) r) G ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)))
    (hF21_green : IsGreenFlat (affGeom (ZMod 2) r) G (X₂ ∩ Y₁)) : False := by
  have hnot22 := binaryAffMinimalNonTarget_F22_not_subset_green hc hG hno hX hY hXY hneX hneY
    hX₁_red hX₂_green hF11_red
  obtain ⟨u₁, hu₁22, hu₁G⟩ := not_subset.mp hnot22
  have hu₁R : u₁ ∈ R := (hc.mem_or_mem (mem_univ u₁)).resolve_left hu₁G
  have hr5 := binaryAffMinimalNonTarget_five_le_r_of_no_unif_four_four hG hno
  obtain ⟨hfl12, hrk12, hfl21, hrk21, hfl22, hrk22, _, hrkY₂, hrkD⟩ :=
    binary_grid_cell_flats_and_rks hr5 hX hY hXY hneX hneY
  have hX₂_hyp := hX.isHyperplane (mem_insert_of_mem X₁ rfl)
  have hY₂_hyp := hY.isHyperplane (mem_insert_of_mem Y₁ rfl)
  have hD_hyp := affGeom_binary_diag_isHyperplane hX hY hXY hneX hneY
  have hdisjX := hX.disjoint_of_ne (mem_insert _ _) (mem_insert_of_mem _ rfl) hneX
  have hY₂_un : (X₁ ∩ Y₂) ∪ (X₂ ∩ Y₂) = Y₂ := by
    rw [← union_inter_distrib_right, ← sUnion_pair, hX.sUnion_eq, univ_inter]
  obtain ⟨u₂, hu₂R, hu₂12⟩ := binary_grid_red_in_F12 hr5 hX hY hXY hX₁_red
  have hu₂G : u₂ ∉ G := fun hm ↦ disjoint_left.mp hc.disjoint hm hu₂R
  obtain ⟨u₀, hu₀R, hu₀21⟩ := binary_grid_red_in_F21 hr5 hX hY hXY hY₁_red
  obtain ⟨Z, hZ, hZGD, hrkZ⟩ := affRestrictTarget_exists_monochromatic_subflat_of_isGreenFlat
    hD_green (by linarith only [hr5, hrkD]) (hG.inter_flat hD_hyp.isFlat hD_hyp.ssubset_ground)
  obtain ⟨hrkZ12, hrkZ21⟩ := binary_grid_Z_ranks hc hr5 hX hY hXY hneX hneY hZ hZGD hrkZ
    hu₂R hu₂12 hu₀R hu₀21
  obtain ⟨V, hV, hVGX₂, hrkV, hrkV21, hrkV22, hneV22⟩ := binary_grid_V_data hc hG hr5 hX hY hXY
    hneX hneY hX₂_green hu₀R hu₀21 hu₁R hu₁22
  have hne := binary_grid_cells_ne hX hY hXY hneX hneY
  by_cases hZV : Z ∩ (X₂ ∩ Y₁) = V ∩ (X₂ ∩ Y₁)
  · have hnot_sub : ¬ G ∩ (X₂ ∩ Y₁) ⊆ Z ∩ (X₂ ∩ Y₁) := fun hsub ↦ by
      have hle := (affGeom (ZMod 2) r).rk_mono hsub; have := hF21_green.rk_inter_eq
      linarith only [hle, this, hrk21, hrkZ21]
    obtain ⟨g₁, ⟨hg₁G, hg₁21⟩, hg₁Z21⟩ := not_subset.mp hnot_sub
    obtain ⟨g₂, hg₂V22⟩ := hneV22; let g₃ := g₁ + g₂ + u₁; let g₄ := g₁ + g₃ + u₂
    have hg₃21 : g₃ ∈ X₂ ∩ Y₁ := (show g₂ + u₁ + g₁ = g₃ by dsimp [g₃]; abel) ▸
      binary_grid_cell_sum_left hX hY hXY hneX hneY (cell22 X₁ X₂ Y₁ Y₂) (cell21 X₁ X₂ Y₁ Y₂)
        hg₂V22.2 hu₁22 hg₁21
    have hg₃V : g₃ ∈ V := (show g₂ + u₁ + g₁ = g₃ by dsimp [g₃]; abel) ▸
      binary_flat_hyperplane_coset_sum hX₂_hyp.isFlat hV (hVGX₂.trans inter_subset_right) hrkV
        hg₂V22.1 hu₁22.1 (fun hm ↦ hu₁G (hVGX₂ hm).1) hg₁21.1 fun hm ↦ hg₁Z21 (hZV ▸ ⟨hm, hg₁21⟩)
    have hg₄12 : g₄ ∈ X₁ ∩ Y₂ := binary_grid_cell_sum_left hX hY hXY hneX hneY
      (cell21 X₁ X₂ Y₁ Y₂) (cell12 X₁ X₂ Y₁ Y₂) hg₁21 hg₃21 hu₂12
    have hg₄Z : g₄ ∈ Z := (show g₃ + g₁ + u₂ = g₄ by dsimp [g₄]; abel) ▸
      binary_flat_hyperplane_coset_sum hD_hyp.isFlat hZ (hZGD.trans inter_subset_right) hrkZ
        (hZV.ge (⟨hg₃V, hg₃21⟩ : g₃ ∈ V ∩ (X₂ ∩ Y₁))).1 (Or.inr hg₁21)
        (fun hm ↦ hg₁Z21 ⟨hm, hg₁21⟩) (Or.inl hu₂12) fun hm ↦ hu₂G (hZGD hm).1
    have hg₁₃ : g₁ ≠ g₃ := fun hEq ↦ zmod2_ne_add_left
      (fun h : g₂ = u₁ ↦ hu₁G (h ▸ (hVGX₂ hg₂V22.1).1)) g₁ (hEq.trans (by dsimp [g₃]; abel))
    exact hno <| hasInducedRestriction_unif_four_four_of_two_planes hc hX hY hXY hneX hneY
      (cell21 X₁ X₂ Y₁ Y₂) (cell22 X₁ X₂ Y₁ Y₂) (cell12 X₁ X₂ Y₁ Y₂)
      ⟨X₁, mem_insert _ _, Y₁, mem_insert _ _, rfl⟩ hne.1 hne.2.1
      (fun h ↦ disjoint_left.mp hc.disjoint hg₁G (hF11_red (h ▸ hg₁21))) hne.2.2
      (fun h ↦ disjoint_left.mp hc.disjoint (hVGX₂ hg₂V22.1).1 (hF11_red (h ▸ hg₂V22.2)))
      (fun h ↦ disjoint_left.mp hc.disjoint (hZGD hg₄Z).1 (hF11_red (h ▸ hg₄12))) hF11_red
      hg₁21 hg₃21 hg₁₃ hg₂V22.2 hu₂12 hg₁G (hVGX₂ hg₃V).1 (hVGX₂ hg₂V22.1).1 (hZGD hg₄Z).1
      hu₁R hu₂R (by
        rw [show g₁ + g₃ + g₂ = (g₁ + g₂) + (g₁ + g₂ + u₁) by dsimp [g₃]; abel,
          zmod2_add_cancel_two, show g₁ + g₃ + u₂ = g₄ from rfl]
        ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
      (cell21 X₁ X₂ Y₁ Y₂) (cell22 X₁ X₂ Y₁ Y₂) (cell12 X₁ X₂ Y₁ Y₂) hne.1 hne.2.1 hne.2.2
      hg₁21 hg₃21 hg₁₃ hg₂V22.2 hg₄12
  · obtain ⟨g₂, hg₂Z21, hg₂V21⟩ := binary_flat_sdiff_nonempty_of_rk_eq (hZ.inter hfl21)
      (by linarith only [hrkZ21, hrkV21]) hZV
    have hY₂_tgt := hG.inter_flat hY₂_hyp.isFlat hY₂_hyp.ssubset_ground
    obtain ⟨W, hW, hWGY₂, hrkW⟩ : ∃ W, (affGeom (ZMod 2) r).IsFlat W ∧ W ⊆ G ∩ Y₂ ∧
        (affGeom (ZMod 2) r).rk W + 1 = (affGeom (ZMod 2) r).rk Y₂ := by
      rcases (binaryAffRestrictTarget_rank_dichotomy hc hY₂_hyp.isFlat
        (affGeom_hyperplane_nonempty (by omega) hY₂_hyp) hY₂_tgt).1 with
        ⟨hgr, -⟩ | ⟨hred, -⟩ | hhalf
      · exact affRestrictTarget_exists_monochromatic_subflat_of_isGreenFlat hgr
          (by linarith only [hr5, hrkY₂]) hY₂_tgt
      · exfalso
        rcases (binaryAffRestrictTarget_rank_dichotomy hc.symm hY₂_hyp.isFlat
          (affGeom_hyperplane_nonempty (by omega) hY₂_hyp)
          ((hc.restrict_flat hY₂_hyp.subset_ground).isFlatTarget_iff.mp hY₂_tgt)).2
          (isRedFlat_iff_isGreenFlat.mp hred)
          (binary_restrict_isHyperplane hY₂_hyp.isFlat hfl12 inter_subset_right
            (by linarith only [hrk12, hrkY₂]))
          (binary_restrict_isHyperplane hY₂_hyp.isFlat hfl22 inter_subset_right
            (by linarith only [hrk22, hrkY₂]))
          (hdisjX.mono inter_subset_left inter_subset_left) with h12r | h22r
        · exact not_isRedFlat_of_green_subhyperplane hc hfl12 (hZ.inter hfl12) inter_subset_right
            (fun _ hx ↦ (hZGD hx.1).1) (by linarith only [hr5, hrk12])
            (by linarith only [hrkZ12, hrk12])
            (isRedFlat_iff.mpr ⟨hfl12, by linarith only [h12r, hrk12, hrkY₂]⟩)
        · exact not_isRedFlat_of_green_subhyperplane hc hfl22 (hV.inter hfl22) inter_subset_right
            (fun _ hx ↦ (hVGX₂ hx.1).1) (by linarith only [hr5, hrk22])
            (by linarith only [hrkV22, hrk22])
            (isRedFlat_iff.mpr ⟨hfl22, by linarith only [h22r, hrk22, hrkY₂]⟩)
      · exact ⟨G ∩ Y₂, hhalf.isFlat_green, Subset.rfl, hhalf.rk_green_add_one⟩
    obtain ⟨-, _, -, hrkW22⟩ := binary_distinct_hyperplanes_of_union hY₂_hyp.isFlat hfl12 hfl22
      hW hY₂_un (hWGY₂.trans inter_subset_right) (fun hEq ↦ hu₂G (hWGY₂ (hEq ▸ hu₂12)).1)
      (fun hEq ↦ hu₁G (hWGY₂ (hEq ▸ hu₁22)).1) (by linarith only [hr5, hrkY₂])
      (by linarith only [hrk12, hrkY₂]) (by linarith only [hrk22, hrkY₂]) hrkW
    obtain ⟨g₁, hg₁V22, hg₁W22⟩ : ((V ∩ (X₂ ∩ Y₂)) ∩ (W ∩ (X₂ ∩ Y₂))).Nonempty := by
      by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
      have hun := binary_flat_disjoint_hyperplanes_union hfl22 (hV.inter hfl22) (hW.inter hfl22)
        inter_subset_right inter_subset_right (Set.disjoint_iff_inter_eq_empty.mpr h0)
        (by linarith only [hr5, hrk22]) (by linarith only [hrkV22, hrk22])
        (by linarith only [hrkW22, hrkY₂, hrk22])
      exact hnot22 (hun ▸ union_subset (fun _ hx ↦ (hVGX₂ hx.1).1) (fun _ hx ↦ (hWGY₂ hx.1).1))
    let g₃ := g₁ + g₂ + u₁; let g₄ := g₁ + u₁ + u₂
    have hg₃21 : g₃ ∈ X₂ ∩ Y₁ := (show g₁ + u₁ + g₂ = g₃ by dsimp [g₃]; abel) ▸
      binary_grid_cell_sum_left hX hY hXY hneX hneY (cell22 X₁ X₂ Y₁ Y₂) (cell21 X₁ X₂ Y₁ Y₂)
        hg₁V22.2 hu₁22 hg₂Z21.2
    have hg₃V : g₃ ∈ V := binary_flat_hyperplane_coset_sum hX₂_hyp.isFlat hV
      (hVGX₂.trans inter_subset_right) hrkV hg₁V22.1 hg₂Z21.2.1
      (fun hm ↦ hg₂V21 ⟨hm, hg₂Z21.2⟩) hu₁22.1 fun hm ↦ hu₁G (hVGX₂ hm).1
    have hg₄12 : g₄ ∈ X₁ ∩ Y₂ := binary_grid_cell_sum_left hX hY hXY hneX hneY
      (cell22 X₁ X₂ Y₁ Y₂) (cell12 X₁ X₂ Y₁ Y₂) hg₁V22.2 hu₁22 hu₂12
    have hg₄W : g₄ ∈ W := binary_flat_hyperplane_coset_sum hY₂_hyp.isFlat hW
      (hWGY₂.trans inter_subset_right) hrkW hg₁W22.1 hu₁22.2
      (fun hm ↦ hu₁G (hWGY₂ hm).1) hu₂12.2 fun hm ↦ hu₂G (hWGY₂ hm).1
    exact hno <| u44_of_grid_caseA hc hX hY hXY hneX hneY (cell22 X₁ X₂ Y₁ Y₂)
      (cell21 X₁ X₂ Y₁ Y₂) (cell12 X₁ X₂ Y₁ Y₂) hne.1.symm hne.2.2 hne.2.1 hF11_red hg₁V22.2
      hu₁22 (hVGX₂ hg₁V22.1).1 hu₁R hg₂Z21.2 hg₃21 (hZGD hg₂Z21.1).1 (hVGX₂ hg₃V).1
      (by dsimp [g₃]; abel) hu₂12 hg₄12 hu₂R (hWGY₂ hg₄W).1 rfl

/-- **Sublemma (`notgreen`)**: in the binary grid configuration of Theorem 1.3 (`affinetargetq2`),
the diagonal hyperplane `(X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)` is not green. -/
theorem binaryAffMinimalNonTarget_diag_not_isGreenFlat {r : ℕ}
    {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hno : ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4))
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂})
    (hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂})
    (hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂}) (hneX : X₁ ≠ X₂) (hneY : Y₁ ≠ Y₂)
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁)
    (hX₂_green : IsGreenFlat (affGeom (ZMod 2) r) G X₂)
    (hY₁_red : IsRedFlat (affGeom (ZMod 2) r) R Y₁) (hF11_red : X₁ ∩ Y₁ ⊆ R) :
    ¬ IsGreenFlat (affGeom (ZMod 2) r) G ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)) := by
  intro hD_green
  have hr5 := binaryAffMinimalNonTarget_five_le_r_of_no_unif_four_four hG hno
  obtain ⟨hfl12, hrk12, hfl21, hrk21, -, hrk22, hrkX₂, hrkY₂, hrkD⟩ :=
    binary_grid_cell_flats_and_rks hr5 hX hY hXY hneX hneY
  have hD_hyp := affGeom_binary_diag_isHyperplane hX hY hXY hneX hneY
  have hdisjX := hX.disjoint_of_ne (mem_insert _ _) (mem_insert_of_mem _ rfl) hneX
  rcases (binaryAffRestrictTarget_rank_dichotomy hc hD_hyp.isFlat
    (affGeom_hyperplane_nonempty (by omega) hD_hyp)
    (hG.inter_flat hD_hyp.isFlat hD_hyp.ssubset_ground)).2 hD_green
    (binary_restrict_isHyperplane hD_hyp.isFlat hfl12 subset_union_left (by omega))
    (binary_restrict_isHyperplane hD_hyp.isFlat hfl21 subset_union_right (by omega))
    (hdisjX.mono inter_subset_left inter_subset_left) with h12_rk | h21_rk
  · have h12_green : IsGreenFlat (affGeom (ZMod 2) r) G (X₁ ∩ Y₂) :=
      isGreenFlat_iff.mpr ⟨hfl12, by omega⟩
    have hX₂_un : (X₂ ∩ Y₁) ∪ (X₂ ∩ Y₂) = X₂ := by
      rw [← inter_union_distrib_left, ← sUnion_pair, hY.sUnion_eq, inter_univ]
    obtain ⟨g, hgG, hg22⟩ :=
      nonempty_inter_of_rk_inter_eq_of_union hX₂_un hX₂_green.rk_inter_eq (by omega)
    have hY₂_green := isGreenFlat_of_subflat_mem_sdiff
      (hY.isHyperplane (mem_insert_of_mem Y₁ rfl)).isFlat h12_green inter_subset_right (by omega)
      hgG hg22.2 fun hm ↦ disjoint_left.mp hdisjX hm.1 hg22.1
    have hD_eq : (Y₁ ∩ X₂) ∪ (Y₂ ∩ X₁) = (X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁) := by
      rw [union_comm, inter_comm Y₁ X₂, inter_comm Y₂ X₁]
    exact notgreen_of_isGreenFlat_F21 hc hG hno hY hX hXY.symm hneY hneX
      hY₁_red hY₂_green hX₁_red (inter_comm X₁ Y₁ ▸ hF11_red) (hD_eq ▸ hD_green)
      (inter_comm X₁ Y₂ ▸ h12_green)
  · exact notgreen_of_isGreenFlat_F21 hc hG hno hX hY hXY hneX hneY
      hX₁_red hX₂_green hY₁_red hF11_red hD_green (isGreenFlat_iff.mpr ⟨hfl21, by omega⟩)

end GridSublemmas

/-! ### 4. Main Theorem 1.3 (`affinetargetq2`) and Concrete `AG(3, 2)` Witness -/

section MainTheorem

private lemma binary_grid_exists_Y_partition {r : ℕ}
    {G R X₁ X₂ : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G) (hr5 : 5 ≤ r)
    (hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂}) (hneX : X₁ ≠ X₂)
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁) :
    ∃ Y₁ Y₂, IsHyperplanePartition (ZMod 2) r {Y₁, Y₂} ∧ Y₁ ≠ Y₂ ∧
      IsRedFlat (affGeom (ZMod 2) r) R Y₁ ∧ Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂} ∧
      X₁ ∩ Y₁ ⊆ R := by
  obtain ⟨-, -, hrkR⟩ := affMinimalNonTarget_rk_compl_eq hc hG
  have hX₁ := hX.isHyperplane (mem_insert X₁ _)
  have hdisjX := hX.disjoint_of_ne (mem_insert _ _) (mem_insert_of_mem _ rfl) hneX
  have hrkX₁ : (affGeom (ZMod 2) r).rk X₁ + 1 = r := affGeom_hyperplane_rk (by omega) hX₁
  obtain ⟨z, hzR, hzX₁⟩ := not_subset.mp fun (hsub : R ⊆ X₁) ↦ by
    have := (affGeom (ZMod 2) r).rk_mono hsub; omega
  obtain ⟨F₁₁, hF₁₁_flat, hF₁₁_sub, hrkF₁₁⟩ :=
    affRestrictTarget_exists_monochromatic_subflat_of_isRedFlat hX₁_red (by omega)
      ((hc.restrict_flat hX₁.subset_ground).isFlatTarget_iff.mp
        (hG.inter_flat hX₁.isFlat hX₁.ssubset_ground))
  have hF₁₁_X₁ : F₁₁ ⊆ X₁ := hF₁₁_sub.trans inter_subset_right
  let Y₁ := (affGeom (ZMod 2) r).closure (insert z F₁₁)
  have hY₁_flat : (affGeom (ZMod 2) r).IsFlat Y₁ := (affGeom (ZMod 2) r).isFlat_closure _
  have hne_ins : (affGeom (ZMod 2) r).rk (insert z F₁₁) ≠ (affGeom (ZMod 2) r).rk F₁₁ := fun h ↦
    hzX₁ (hF₁₁_X₁ (hF₁₁_flat.closure ▸ ((affGeom (ZMod 2) r).mem_closure_iff_rk_insert_eq
      ((affGeom (ZMod 2) r).isRkFinite_set _) (mem_univ z)).mpr h))
  have hlt_ins := lt_of_le_of_ne ((affGeom (ZMod 2) r).rk_mono (subset_insert z _)) hne_ins.symm
  have hle_ins := (affGeom (ZMod 2) r).rk_insert_le ((affGeom (ZMod 2) r).isRkFinite_set F₁₁) z
  have hrkY₁_eq := (affGeom (ZMod 2) r).rk_closure_eq (insert z F₁₁)
  have hrkY₁ : (affGeom (ZMod 2) r).rk Y₁ + 1 = r := by
    linarith only [hrkY₁_eq, hlt_ins, hle_ins, hrkF₁₁, hrkX₁]
  have hY₁ : (affGeom (ZMod 2) r).IsHyperplane Y₁ := isHyperplane_iff_rk_add_one_eq_rank.mpr
    ⟨hY₁_flat, hrkY₁.trans (affGeom_rank (ZMod 2) (by omega)).symm⟩
  have hY₁_red : IsRedFlat (affGeom (ZMod 2) r) R Y₁ := isRedFlat_iff.mpr ⟨hY₁_flat, le_antisymm
    ((affGeom (ZMod 2) r).rk_mono inter_subset_right) <| hrkY₁_eq ▸ (affGeom (ZMod 2) r).rk_mono
      (subset_inter (insert_subset hzR (hF₁₁_sub.trans inter_subset_left))
        ((affGeom (ZMod 2) r).subset_closure _ (subset_univ _)))⟩
  let Y₂ := Set.univ \ Y₁
  have hY₂ : (affGeom (ZMod 2) r).IsHyperplane Y₂ := by
    simpa [Y₂, affGeom_ground] using affGeom_binary_compl_isHyperplane (by omega) hY₁
  have hY₁ne := affGeom_hyperplane_nonempty (by omega) hY₁
  have hdisjY : Disjoint Y₁ Y₂ := disjoint_sdiff_self_right
  have hneY : Y₁ ≠ Y₂ := fun hEq ↦ hY₁ne.ne_empty (disjoint_self.mp (hEq ▸ hdisjY))
  have hY : IsHyperplanePartition (ZMod 2) r {Y₁, Y₂} := isHyperplanePartition_iff.mpr
    ⟨by rintro H (rfl | rfl)
        exacts [⟨hY₁, hY₁ne⟩, ⟨hY₂, affGeom_hyperplane_nonempty (by omega) hY₂⟩],
     by rintro A (rfl | rfl) B (rfl | rfl) hne
        exacts [(hne rfl).elim, hdisjY, hdisjY.symm, (hne rfl).elim],
     by rw [sUnion_pair, union_sdiff_cancel (subset_univ Y₁)]⟩
  have hzY₁ : z ∈ Y₁ := (affGeom (ZMod 2) r).subset_closure _ (subset_univ _) (mem_insert z F₁₁)
  have hF₁₁_Y₁ : F₁₁ ⊆ Y₁ :=
    (subset_insert z F₁₁).trans ((affGeom (ZMod 2) r).subset_closure _ (subset_univ _))
  have hX_un : X₁ ∪ X₂ = Set.univ := by rw [← sUnion_pair, hX.sUnion_eq]
  have hXY : Disjoint ({X₁, X₂} : Set _) {Y₁, Y₂} := Set.disjoint_left.mpr fun A hA hB ↦ by
    obtain ⟨p, hp⟩ := affGeom_rk_pos_iff_nonempty.mp (by omega : 0 < (affGeom (ZMod 2) r).rk F₁₁)
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    exacts [hzX₁ hzY₁, disjoint_left.mp hdisjY (hF₁₁_Y₁ hp) (hF₁₁_X₁ hp),
      disjoint_left.mp hdisjX (hF₁₁_X₁ hp) (hF₁₁_Y₁ hp),
      hzX₁ ((hX_un ▸ mem_univ z).resolve_right fun hz2 ↦ disjoint_left.mp hdisjY hzY₁ hz2)]
  obtain ⟨-, -, hrk11⟩ := hX.cell_nonempty_and_rk hY hXY (mem_insert X₁ _) (mem_insert Y₁ _)
  have hF₁₁_eq : X₁ ∩ Y₁ = F₁₁ := eq_of_isFlat_subset_of_rk_eq hF₁₁_flat
    (subset_inter hF₁₁_X₁ hF₁₁_Y₁) (subset_univ _) (by linarith only [hrk11, hrkF₁₁, hrkX₁])
  exact ⟨Y₁, Y₂, hY, hneY, hY₁_red, hXY, hF₁₁_eq ▸ (hF₁₁_sub.trans inter_subset_left)⟩

/-- **Elimination of Binary Minimal Affine-Non-Targets**: in any `2`-coloring `(G, R)` of
`affGeom (ZMod 2) r`, if `(affGeom (ZMod 2) r) ↾ G` avoids `unif 4 4` as an induced restriction,
then `G` is not a minimal affine-non-target. -/
theorem not_binaryAffMinimalNonTarget_of_no_unif_four_four {r : ℕ}
    {G R : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hno : ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4)) :
    ¬ IsMinimalNonTarget (affGeom (ZMod 2) r) G := by
  intro hG
  have hr5 := binaryAffMinimalNonTarget_five_le_r_of_no_unif_four_four hG hno
  obtain ⟨X₁, X₂, hX₁, hX₂, hX₁_red, hX₂_green, hdisjX⟩ :=
    binaryAffMinimalNonTarget_exists_disjoint_red_green_hyperplanes hc hG
  have hX₁ne := affGeom_hyperplane_nonempty (by omega) hX₁
  obtain ⟨X, hX_part, hX₁_mem, hX₂_mem⟩ := exists_hyperplanePartition_of_disjoint_hyperplanes
    hX₁ hX₂ hX₁ne (affGeom_hyperplane_nonempty (by omega) hX₂) hdisjX
  have hneX : X₁ ≠ X₂ := fun hEq ↦ hX₁ne.ne_empty (disjoint_self.mp (hEq ▸ hdisjX))
  have hX : IsHyperplanePartition (ZMod 2) r {X₁, X₂} := by
    have hX2 : X.ncard = 2 := by simpa [ZMod.card 2] using hX_part.ncard_eq
    exact (eq_of_subset_of_ncard_le (pair_subset hX₁_mem hX₂_mem)
      (by rw [ncard_pair hneX, hX2]) (Set.finite_of_ncard_ne_zero (by omega))).symm ▸ hX_part
  obtain ⟨Y₁, Y₂, hY, hneY, hY₁_red, hXY, hF11_red⟩ :=
    binary_grid_exists_Y_partition hc hG hr5 hX hneX hX₁_red
  obtain ⟨u₁, hu₁22, hu₁G⟩ := not_subset.mp (binaryAffMinimalNonTarget_F22_not_subset_green
    hc hG hno hX hY hXY hneX hneY hX₁_red hX₂_green hF11_red)
  have hu₁R : u₁ ∈ R := (hc.mem_or_mem (mem_univ u₁)).resolve_left hu₁G
  have hD_hyp := affGeom_binary_diag_isHyperplane hX hY hXY hneX hneY
  have hD_half : IsHalfGreenHalfRedFlat (affGeom (ZMod 2) r) G R ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁)) := by
    rcases (binaryAffRestrictTarget_rank_dichotomy hc hD_hyp.isFlat
      (affGeom_hyperplane_nonempty (by omega) hD_hyp)
      (hG.inter_flat hD_hyp.isFlat hD_hyp.ssubset_ground)).1 with ⟨hgr, -⟩ | ⟨hrd, -⟩ | hh
    exacts [(binaryAffMinimalNonTarget_diag_not_isGreenFlat hc hG hno hX hY hXY hneX hneY
        hX₁_red hX₂_green hY₁_red hF11_red hgr).elim,
      (binaryAffMinimalNonTarget_diag_not_isRedFlat hc hG hno hX hY hXY hneX hneY
        hX₁_red hX₂_green hF11_red hrd).elim, hh]
  let Z := G ∩ ((X₁ ∩ Y₂) ∪ (X₂ ∩ Y₁))
  obtain ⟨-, -, hfl21, _, -, _, hrkX₂, -, -⟩ :=
    binary_grid_cell_flats_and_rks hr5 hX hY hXY hneX hneY
  obtain ⟨u₂, hu₂R, hu₂12⟩ := binary_grid_red_in_F12 hr5 hX hY hXY hX₁_red
  obtain ⟨u₀, hu₀R, hu₀21⟩ := binary_grid_red_in_F21 hr5 hX hY hXY hY₁_red
  have hu₀G : u₀ ∉ G := fun hm ↦ disjoint_left.mp hc.disjoint hm hu₀R
  obtain ⟨-, hrkZ21⟩ := binary_grid_Z_ranks hc hr5 hX hY hXY hneX hneY hD_half.isFlat_green
    Subset.rfl hD_half.rk_green_add_one hu₂R hu₂12 hu₀R hu₀21
  obtain ⟨V, hV, hVGX₂, hrkV, hrkV21, _, hneV22⟩ := binary_grid_V_data hc hG hr5 hX hY hXY
    hneX hneY hX₂_green hu₀R hu₀21 hu₁R hu₁22
  have hV21_eq_Z21 : V ∩ (X₂ ∩ Y₁) = Z ∩ (X₂ ∩ Y₁) := (eq_of_isFlat_subset_of_rk_eq
    (hV.inter hfl21) (B := Z ∩ (X₂ ∩ Y₁))
    (fun _ ⟨hxV, hx21⟩ ↦ ⟨⟨(hVGX₂ hxV).1, Or.inr hx21⟩, hx21⟩)
    (subset_univ _) (by linarith only [hrkZ21, hrkV21])).symm
  obtain ⟨g₁, ⟨hg₁G, hg₁X₂⟩, hg₁V⟩ := not_subset.mp fun (hsub : G ∩ X₂ ⊆ V) ↦ by
    have := (affGeom (ZMod 2) r).rk_mono hsub; have := hX₂_green.rk_inter_eq; omega
  have hg₁22 : g₁ ∈ X₂ ∩ Y₂ := ⟨hg₁X₂,
    ((by rw [← sUnion_pair, hY.sUnion_eq] : Y₁ ∪ Y₂ = Set.univ) ▸ mem_univ g₁).resolve_left
      fun hm ↦ hg₁V (hV21_eq_Z21.ge ⟨⟨hg₁G, Or.inr ⟨hg₁X₂, hm⟩⟩, ⟨hg₁X₂, hm⟩⟩).1⟩
  obtain ⟨g₂, hg₂V22⟩ := hneV22
  let g₃ := g₁ + g₂ + u₀
  have hg₃21 : g₃ ∈ X₂ ∩ Y₁ := binary_grid_cell_sum_left hX hY hXY hneX hneY
    (cell22 X₁ X₂ Y₁ Y₂) (cell21 X₁ X₂ Y₁ Y₂) hg₁22 hg₂V22.2 hu₀21
  have hg₃V : g₃ ∈ V := (show g₂ + g₁ + u₀ = g₃ by dsimp [g₃]; abel) ▸
    binary_flat_hyperplane_coset_sum hX₂.isFlat hV (hVGX₂.trans inter_subset_right) hrkV
      hg₂V22.1 hg₁X₂ hg₁V hu₀21.1 fun hm ↦ hu₀G (hVGX₂ hm).1
  let g₄ := g₃ + u₀ + u₂
  have hg₄12 : g₄ ∈ X₁ ∩ Y₂ := binary_grid_cell_sum_left hX hY hXY hneX hneY
    (cell21 X₁ X₂ Y₁ Y₂) (cell12 X₁ X₂ Y₁ Y₂) hg₃21 hu₀21 hu₂12
  have hg₄Z : g₄ ∈ Z := binary_flat_hyperplane_coset_sum hD_hyp.isFlat hD_half.isFlat_green
    inter_subset_right hD_half.rk_green_add_one (hV21_eq_Z21.le ⟨hg₃V, hg₃21⟩).1
    (Or.inr hu₀21) (fun hm ↦ hu₀G hm.1) (Or.inl hu₂12) fun hm ↦
      disjoint_left.mp hc.disjoint hm.1 hu₂R
  have hne := binary_grid_cells_ne hX hY hXY hneX hneY
  exact hno <| u44_of_grid_caseA hc hX hY hXY hneX hneY (cell21 X₁ X₂ Y₁ Y₂)
    (cell22 X₁ X₂ Y₁ Y₂) (cell12 X₁ X₂ Y₁ Y₂) hne.1 hne.2.1 hne.2.2 hF11_red hg₃21 hu₀21
    (hVGX₂ hg₃V).1 hu₀R hg₁22 hg₂V22.2 hg₁G (hVGX₂ hg₂V22.1).1
    (by rw [show g₃ + u₀ + g₁ = (g₁ + u₀) + (g₁ + u₀ + g₂) by dsimp [g₃]; abel,
      zmod2_add_cancel_two]) hu₂12 hg₄12 hu₂R hg₄Z.1 rfl

private lemma exists_minimalNonTarget_flat_of_not_isFlatTarget {α : Type*} {M : Matroid α}
    [RankFinite M] {G : Set α} (hGE : G ⊆ M.E) (hnot : ¬ IsFlatTarget M G) :
    ∃ F, M.IsFlat F ∧ IsMinimalNonTarget (M ↾ F) (G ∩ F) := by
  suffices ∀ (n : ℕ) {F : Set α}, M.IsFlat F → ¬ IsFlatTarget (M ↾ F) (G ∩ F) →
      M.rk F = n → ∃ K, M.IsFlat K ∧ IsMinimalNonTarget (M ↾ K) (G ∩ K) from
    this (M.rk M.E) M.ground_isFlat
      (by rwa [restrict_ground_eq_self, inter_eq_self_of_subset_left hGE]) rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro F hF hnF hrk
    if hmin : IsMinimalNonTarget (M ↾ F) (G ∩ F) then exact ⟨F, hF, hmin⟩ else
    rw [isMinimalNonTarget_iff] at hmin; push Not at hmin
    obtain ⟨K, hKF, hKss, hnK⟩ := hmin (restrict_ground_eq.symm ▸ inter_subset_right) hnF
    rw [restrict_ground_eq] at hKss; have hK : M.IsFlat K := hF.of_isFlat_restrict hKF
    rw [restrict_restrict_eq M hKss.subset, inter_assoc,
      inter_eq_self_of_subset_right hKss.subset] at hnK
    obtain ⟨e, heF, heK⟩ := exists_of_ssubset hKss
    have hlt := lt_of_le_of_ne (M.rk_mono (subset_insert e K)) fun heq ↦ heK <| hK.closure ▸
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) (hF.subset_ground heF)).mpr heq.symm
    exact ih (M.rk K) (hrk ▸ hlt.trans_le (M.rk_mono (insert_subset heF hKss.subset))) hK hnK rfl

private lemma iso_restrict_image_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {K A : Set α} (hKE : K ⊆ M.E) (hAK : A ⊆ K) :
    (e.restrict hKE).image A = e.image A := by
  ext y; simp only [Iso.image_def]
  refine ⟨?_, ?_⟩ <;> rintro ⟨_, ⟨⟨x, hx⟩, hxA, rfl⟩, rfl⟩
  · exact ⟨_, ⟨⟨x, hKE hx⟩, hxA, rfl⟩, rfl⟩
  · exact ⟨(e.restrict hKE).toEquiv ⟨x, hAK hxA⟩, ⟨⟨x, hAK hxA⟩, hxA, rfl⟩, rfl⟩

private lemma isFlatTarget_iso_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {G : Set α} (hG : IsFlatTarget M G) : IsFlatTarget N (e.image G) := by
  obtain ⟨k, F, hF, rfl⟩ := isFlatTarget_iff.mp hG
  refine isFlatTarget_iff.mpr ⟨k, fun i ↦ e.image (F i), isNestedFlatSeq_iff.mpr
    ⟨by simp [hF.zero_eq], by simp [hF.last_eq],
      fun _ _ hij hjk ↦ e.image_mono (hF.mono hij hjk),
      fun _ hi ↦ (e.isFlat_image_iff (hF.subset_ground hi)).mpr (hF.isFlat hi)⟩, ext fun y ↦ ?_⟩
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨_, ⟨⟨a, haE⟩, haU, rfl⟩, rfl⟩ := hy
    obtain ⟨i, hi, he, hx⟩ := mem_nestedUnion_iff.mp haU
    refine mem_nestedUnion_iff.mpr ⟨i, hi, he, ?_⟩
    rw [← e.image_sdiff]; exact ⟨_, ⟨⟨a, haE⟩, hx, rfl⟩, rfl⟩
  · obtain ⟨i, hi, he, hyi⟩ := mem_nestedUnion_iff.mp hy
    rw [← e.image_sdiff] at hyi; obtain ⟨_, ⟨⟨a, haE⟩, hx, rfl⟩, rfl⟩ := hyi
    exact ⟨_, ⟨⟨a, haE⟩, mem_nestedUnion_iff.mpr ⟨i, hi, he, hx⟩, rfl⟩, rfl⟩

private lemma iso_isMinimalNonTarget_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {A : Set α} (hmin : IsMinimalNonTarget M A) :
    IsMinimalNonTarget N (e.image A) := by
  refine isMinimalNonTarget_iff.mpr ⟨e.image_subset_ground A, fun ht ↦ hmin.not_isFlatTarget <|
    by simpa [e.symm_image_image hmin.subset_ground] using isFlatTarget_iso_image e.symm ht,
    fun K hK hKss ↦ ?_⟩
  let K₀ := e.symm.image K; have hK₀E : K₀ ⊆ M.E := e.symm.image_subset_ground K
  have heK₀ : e.image K₀ = K := e.image_symm_image hK.subset_ground
  have ht₀ := hmin.inter_flat ((e.symm.isFlat_image_iff hK.subset_ground).mpr hK) <|
    hK₀E.ssubset_of_ne fun hEq ↦ hKss.ne (heK₀ ▸ hEq ▸ e.image_ground)
  have ht₁ := isFlatTarget_iso_image (e.restrict hK₀E) ht₀
  rwa [iso_restrict_image_eq e hK₀E inter_subset_right, e.image_inter, heK₀] at ht₁

/-- **Theorem 1.3 (`affinetargetq2`)**: for every rank `r : ℕ` and every `2`-coloring `(G, R)` of
`affGeom (ZMod 2) r`, `G` is a binary affine target if and only if `(affGeom (ZMod 2) r) ↾ G`
contains no `unif 4 4` as an induced restriction. -/
theorem binaryAffTarget_iff {r : ℕ} {G R : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) :
    IsFlatTarget (affGeom (ZMod 2) r) G ↔
      ¬ ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction (unif 4 4) := by
  refine ⟨binaryAffTarget_not_hasInducedRestriction_unif_four_four hc, fun hno ↦ ?_⟩
  by_contra hnot
  obtain ⟨F, hF, hminF⟩ := exists_minimalNonTarget_flat_of_not_isFlatTarget (subset_univ G) hnot
  have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hminF.not_isFlatTarget (by
    subst h0; simpa [inter_empty] using
      isFlatTarget_empty (by simpa using ((affGeom (ZMod 2) r) ↾ ∅).ground_isFlat))
  set d := (affGeom (ZMod 2) r).rk F; let e := affGeomRestrictIso hF hFne
  have hIR : ((affGeom (ZMod 2) r) ↾ G).HasInducedRestriction
      ((affGeom (ZMod 2) d) ↾ e.image (G ∩ F)) := by
    refine hasInducedRestriction_iff.mpr ⟨G ∩ F, hF.restrict_inter (subset_univ G), ?_⟩
    rw [restrict_restrict_eq (affGeom (ZMod 2) r) inter_subset_left,
      ← restrict_restrict_eq (affGeom (ZMod 2) r) inter_subset_right]
    exact ⟨e.restrict (restrict_ground_eq.symm ▸ inter_subset_right)⟩
  exact not_binaryAffMinimalNonTarget_of_no_unif_four_four
    (TwoColoring.of_compl_left (M := affGeom (ZMod 2) d) (subset_univ _))
    (fun h ↦ hno (hIR.trans h)) (iso_isMinimalNonTarget_image e hminF)

/-- **Concrete Intended-Domain Witness in `AG(3, 2)`**: exhibits both a nontrivial `2`-shell
binary affine target in `affGeom (ZMod 2) 4` (avoiding `unif 4 4` as an induced restriction) and a
nontrivial `4`-point non-target realizing `unif 4 4` as an induced restriction. -/
theorem binaryAffTarget_affGeom_four_witness :
    (∃ G R : Set (Fin 3 → ZMod 2),
      TwoColoring (affGeom (ZMod 2) 4) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      IsFlatTarget (affGeom (ZMod 2) 4) G ∧
      ¬ ((affGeom (ZMod 2) 4) ↾ G).HasInducedRestriction (unif 4 4)) ∧
    (∃ G R : Set (Fin 3 → ZMod 2),
      TwoColoring (affGeom (ZMod 2) 4) G R ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      ((affGeom (ZMod 2) 4) ↾ G).HasInducedRestriction (unif 4 4) ∧
      ¬ IsFlatTarget (affGeom (ZMod 2) 4) G) := by
  let p₀ : Fin 3 → ZMod 2 := ![0, 0, 0]; let p₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let p₂ : Fin 3 → ZMod 2 := ![0, 1, 0]; let p₃ : Fin 3 → ZMod 2 := ![0, 0, 1]
  refine ⟨?_, ?_⟩
  · let H₀ : Set (Fin 3 → ZMod 2) := {v | (LinearMap.proj (R := ZMod 2) (0 : Fin 3)) v = 0}
    have hH₀ : (affGeom (ZMod 2) 4).IsHyperplane H₀ :=
      affGeom_binary_hyperplane_of_surjective (fun c ↦ ⟨fun _ ↦ c, rfl⟩) 0
    let F : ℕ → Set (Fin 3 → ZMod 2) :=
      fun i ↦ if i = 0 then ∅ else if i = 1 then {p₀} else if i = 2 then H₀ else Set.univ
    have hF_seq : IsNestedFlatSeq (affGeom (ZMod 2) 4) F 3 := by
      refine isNestedFlatSeq_iff.mpr ⟨rfl, rfl, fun i j hij _ ↦ ?_, fun i _ ↦ ?_⟩
      · dsimp only [F]; split_ifs <;> first
          | exact Subset.rfl | exact empty_subset _ | exact subset_univ _
          | exact singleton_subset_iff.mpr (by change p₀ 0 = 0; decide) | omega
      · dsimp only [F]; split_ifs
        exacts [affGeom_isFlat_empty (ZMod 2) 4,
          (simple_iff_isFlat_empty_and_singleton.mp inferInstance).2 p₀ (mem_univ p₀),
          hH₀.isFlat, (affGeom (ZMod 2) 4).ground_isFlat]
    let G_t := nestedUnion F 3
    have hG_t : IsFlatTarget (affGeom (ZMod 2) 4) G_t := isFlatTarget_iff.mpr ⟨3, F, hF_seq, rfl⟩
    let hc_t := TwoColoring.of_compl_left (M := affGeom (ZMod 2) 4) (subset_univ G_t)
    have hp₂ : p₂ ∉ G_t := fun hm ↦ by
      obtain ⟨i, hi3, ⟨t, rfl⟩, hx⟩ := mem_nestedUnion_iff.mp hm
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact (by decide : p₀ ≠ p₂) (mem_singleton_iff.mp (by simpa [F] using hx.1)).symm
      · exact (by simpa [F] using hx.2 : p₂ ∉ H₀) (by change p₂ 0 = 0; decide)
    exact ⟨G_t, (affGeom (ZMod 2) 4).E \ G_t, hc_t, ⟨p₀, sdiff_subset_nestedUnion_of_even
        (i := 0) (by omega) Even.zero ⟨mem_singleton p₀, notMem_empty _⟩⟩,
      fun hEq ↦ hp₂ (hEq ▸ mem_univ p₂), hG_t, (binaryAffTarget_iff hc_t).mp hG_t⟩
  · let G_n : Set (Fin 3 → ZMod 2) := {p₀, p₁, p₂, p₃}
    have hIR4 : ((affGeom (ZMod 2) 4) ↾ G_n).HasInducedRestriction (unif 4 4) := by
      refine (hasInducedRestriction_restrict_iff (subset_univ G_n)).mpr
        ⟨Set.univ, affGeom_ground (ZMod 2) 4 ▸ (affGeom (ZMod 2) 4).ground_isFlat, ?_⟩
      have h4 := affGeom_binary_indep_four_of_sum_ne_zero (r := 4) (g₁ := p₀) (g₂ := p₁)
        (g₃ := p₂) (g₄ := p₃) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      simpa [inter_univ] using h4
    let hc_n := TwoColoring.of_compl_left (M := affGeom (ZMod 2) 4) (subset_univ G_n)
    exact ⟨G_n, (affGeom (ZMod 2) 4).E \ G_n, hc_n, ⟨p₀, mem_insert _ _⟩, fun hEq ↦ by
      rcases (hEq ▸ mem_univ _ : (![1, 1, 1] : Fin 3 → ZMod 2) ∈ G_n) with h | h | h | h <;>
        exact absurd h (by decide), hIR4, fun ht ↦ (binaryAffTarget_iff hc_n).mp ht hIR4⟩

end MainTheorem

end Papers.arxiv_2307_02423
