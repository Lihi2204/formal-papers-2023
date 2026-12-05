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

public import Papers.arxiv_2307_02423.AffinePreliminaries
import Mathlib.LinearAlgebra.Projection

/-!
# Disjoint Colored Hyperplanes and Grid Intersections in Affine Geometries (arXiv:2307.02423)

Formalization of Section 4.2 (`main.tex`, lines 353–418) of
Matthew Mizell and James Oxley (`arXiv:2307.02423`) under standard Lean axioms: minimal affine
non-targets and small-rank bounds, binary and $q$-ary disjoint red/green hyperplanes, parallel
hyperplane partitions and grid coordinate algebra, and line/plane/two-plane intersection lemmas.

-/

public section

namespace Papers.arxiv_2307_02423

open Set Function Matroid

/-! ### 1. Induced-Restriction Dichotomies, Minimal Affine-Non-Targets, and Small-Rank Bounds -/

section MinimalNonTargets

private lemma zmod2_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod2_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := funext fun i ↦ by
  change v i + v i = 0; rcases zmod2_eq_zero_or_one (v i) with h | h <;> rw [h] <;> decide
private lemma zmod2_neg {n : ℕ} (v : Fin n → ZMod 2) : -v = v :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_add_self v)
private lemma zmod2_add_sub_add_sub {n : ℕ} (a b c : Fin n → ZMod 2) :
    a + (b - a) + (c - a) = a + b + c := by
  simp only [sub_eq_add_neg, zmod2_neg]
  rw [show a + (b + a) + (c + a) = (a + a) + a + b + c by abel, zmod2_add_self, zero_add]
private lemma zmod2_prod_eq_of_add_eq_zero {u w : ZMod 2 × ZMod 2} (h : u + w = 0) : u = w := by
  rcases u with ⟨u₁, u₂⟩; rcases w with ⟨w₁, w₂⟩; revert h
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases w₁ <;> fin_cases w₂ <;> decide

private lemma eq_of_isFlat_subset_of_rk_eq {α : Type*} {M : Matroid α} [RankFinite M]
    {A B : Set α} (hA : M.IsFlat A) (hAB : A ⊆ B) (hBE : B ⊆ M.E) (hrk : M.rk B = M.rk A) :
    B = A :=
  Subset.antisymm (fun x hxB ↦ hA.closure ▸ (M.mem_closure_iff_rk_insert_eq
    (M.isRkFinite_set A) (hBE hxB)).mpr <| le_antisymm
      (hrk ▸ M.rk_mono (insert_subset hxB hAB)) (M.rk_mono (subset_insert x A))) hAB

private lemma exists_hyperplane_superset_of_rk_lt_rank {α : Type*} {M : Matroid α} [RankFinite M]
    {X : Set α} (hX : X ⊆ M.E) (hrk : M.rk X < M.rank) : ∃ H, M.IsHyperplane H ∧ X ⊆ H := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X; obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  have hlt : I.ncard < B.ncard := by rwa [← hI.rk_eq_ncard, hB.ncard_eq_rank]
  obtain ⟨e, heB, heI⟩ := exists_of_ssubset (hIB.ssubset_of_ne fun h ↦ hlt.ne (congr_arg _ h))
  refine ⟨M.closure (B \ {e}), isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨M.isFlat_closure _, ?_⟩,
    (M.subset_closure X hX).trans <| hI.closure_eq_closure.symm.subset.trans
      (M.closure_subset_closure (subset_sdiff_singleton hIB heI))⟩
  rw [M.rk_closure_eq, (hB.indep.subset sdiff_subset).rk_eq_ncard,
    ncard_sdiff_singleton_of_mem heB, hB.ncard_eq_rank]
  have : 1 ≤ M.rank := by rw [← hB.ncard_eq_rank]; omega
  omega

private lemma iso_isFlatTarget_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {G : Set α} (hG : IsFlatTarget M G) : IsFlatTarget N (e.image G) := by
  obtain ⟨k, F, hF, rfl⟩ := isFlatTarget_iff.mp hG
  refine isFlatTarget_iff.mpr ⟨k, fun i ↦ e.image (F i), isNestedFlatSeq_iff.mpr
    ⟨by simp [hF.zero_eq], by simp [hF.last_eq], fun _ _ hij hjk ↦ e.image_mono (hF.mono hij hjk),
      fun _ hi ↦ (e.isFlat_image_iff (hF.subset_ground hi)).mpr (hF.isFlat hi)⟩, ext fun y ↦ ?_⟩
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [Iso.image_def] at hy; rcases hy with ⟨_, ⟨⟨a, haE⟩, haU, rfl⟩, rfl⟩
    obtain ⟨i, hi, he, hx⟩ := mem_nestedUnion_iff.mp haU
    exact mem_nestedUnion_iff.mpr ⟨i, hi, he, by
      rw [← e.image_sdiff, Iso.image_def]; exact ⟨_, ⟨⟨a, haE⟩, hx, rfl⟩, rfl⟩⟩
  · obtain ⟨i, hi, he, hyi⟩ := mem_nestedUnion_iff.mp hy
    rw [← e.image_sdiff, Iso.image_def] at hyi; rcases hyi with ⟨_, ⟨⟨a, haE⟩, hx, rfl⟩, rfl⟩
    rw [Iso.image_def]; exact ⟨_, ⟨⟨a, haE⟩, mem_nestedUnion_iff.mpr ⟨i, hi, he, hx⟩, rfl⟩, rfl⟩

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
private lemma restrictIso_rk_inter {K : Type*} [Field K] {r : ℕ} {F X : Set (Fin (r - 1) → K)}
    (hF : (affGeom K r).IsFlat F) (hFne : F.Nonempty) (hXF : X ⊆ F) :
    (affGeom K ((affGeom K r).rk F)).rk ((affGeomRestrictIso hF hFne).image X) =
      (affGeom K r).rk X := by
  rw [(affGeomRestrictIso hF hFne).rk_image (by rw [restrict_ground_eq]; exact hXF),
    restrict_rk_eq _ hXF]
private lemma restrictIso_isGreenFlat_iff {K : Type*} [Field K] {r : ℕ}
    {F X : Set (Fin (r - 1) → K)} (hF : (affGeom K r).IsFlat F) (hFne : F.Nonempty) :
    IsGreenFlat (affGeom K ((affGeom K r).rk F))
      ((affGeomRestrictIso hF hFne).image (X ∩ F)) Set.univ ↔ IsGreenFlat (affGeom K r) X F := by
  set d := (affGeom K r).rk F
  have hrkU : (affGeom K d).rk Set.univ = d := by
    rw [← affGeom_ground K d, rk_ground, affGeom_rank K (affGeom_rk_pos_iff_nonempty.mpr hFne)]
  rw [isGreenFlat_iff, isGreenFlat_iff, inter_univ,
    restrictIso_rk_inter hF hFne inter_subset_right, hrkU]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hF, h⟩, fun ⟨_, h⟩ ↦ ⟨affGeom_ground K d ▸ (affGeom K d).ground_isFlat, h⟩⟩
private lemma affGeom_affineSpan_mk_eq {K : Type*} [Field K] {r : ℕ}
    {a : Fin (r - 1) → K} {U : Submodule K (Fin (r - 1) → K)} {T : Set (Fin (r - 1) → K)}
    (ha : a ∈ T) (hTU : T ⊆ (AffineSubspace.mk' a U : Set _))
    (hUT : U ≤ (affineSpan K T).direction) :
    (affGeom K r).closure T = (AffineSubspace.mk' a U : Set _) := by
  rw [affGeom_def, affGeomMatroid_closure_eq]
  refine Subset.antisymm (affineSpan_le.mpr hTU) fun p hp ↦ ?_
  simpa using AffineSubspace.vadd_mem_of_mem_direction
    (hUT (AffineSubspace.mem_mk'.mp hp)) (subset_affineSpan K T ha)

/-- Every flat `F` of a matroid `M` in which `∅` is a flat is itself a flat target of `M`. -/
theorem IsFlat.isFlatTarget {α : Type*} {M : Matroid α} {F : Set α}
    (h0 : M.IsFlat ∅) (hF : M.IsFlat F) : IsFlatTarget M F := by
  let seq : ℕ → Set α := fun i ↦ if i = 0 then ∅ else if i = 1 then F else M.E
  refine isFlatTarget_iff.mpr ⟨2, seq, isNestedFlatSeq_iff.mpr ⟨rfl, rfl, fun _ _ _ _ ↦ by
      dsimp [seq]; split_ifs <;>
        first | exact Subset.rfl | exact empty_subset _ | exact hF.subset_ground | omega,
    fun _ _ ↦ by dsimp [seq]; split_ifs <;> first | exact h0 | exact hF | exact M.ground_isFlat⟩,
    ext fun x ↦ ?_⟩
  simp only [mem_nestedUnion_iff, seq]
  refine ⟨fun hx ↦ ⟨0, by omega, ⟨0, rfl⟩, by simp [hx]⟩, fun ⟨i, _, ⟨_, _⟩, hx⟩ ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  simpa using hx.1

/-- Over a finite division ring `K`, every subset of `affGeom K r` of cardinality at most `1` is a
flat, hence a flat target. -/
theorem affGeom_isFlatTarget_of_ncard_le_one {K : Type*} [DivisionRing K] [Finite K] {r : ℕ}
    {S : Set (Fin (r - 1) → K)} (hS : S.ncard ≤ 1) :
    (affGeom K r).IsFlat S ∧ IsFlatTarget (affGeom K r) S := by
  have hfl : (affGeom K r).IsFlat S := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact affGeom_isFlat_empty K r
    · exact (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hx)
        (by rw [ncard_singleton]; omega) (toFinite S)).symm ▸
        (simple_iff_isFlat_empty_and_singleton.mp
          (inferInstance : (affGeom K r).Simple)).2 x (mem_univ x)
  exact ⟨hfl, IsFlat.isFlatTarget (affGeom_isFlat_empty K r) hfl⟩
/-- Induced-restriction form of the binary affine target rank dichotomy for any nonempty flat `F`
whose restriction `G ∩ F` is a flat target of `(affGeom (ZMod 2) r) ↾ F`. -/
theorem binaryAffRestrictTarget_rank_dichotomy {r : ℕ}
    {G R F : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hF : (affGeom (ZMod 2) r).IsFlat F) (hFne : F.Nonempty)
    (hGF : IsFlatTarget ((affGeom (ZMod 2) r) ↾ F) (G ∩ F)) :
    ((IsGreenFlat (affGeom (ZMod 2) r) G F ∧ ¬ IsRedFlat (affGeom (ZMod 2) r) R F) ∨
      (IsRedFlat (affGeom (ZMod 2) r) R F ∧ ¬ IsGreenFlat (affGeom (ZMod 2) r) G F) ∨
      IsHalfGreenHalfRedFlat (affGeom (ZMod 2) r) G R F) ∧
    (∀ {H₁ H₂ : Set (Fin (r - 1) → ZMod 2)}, IsGreenFlat (affGeom (ZMod 2) r) G F →
      ((affGeom (ZMod 2) r) ↾ F).IsHyperplane H₁ →
      ((affGeom (ZMod 2) r) ↾ F).IsHyperplane H₂ → Disjoint H₁ H₂ →
      (affGeom (ZMod 2) r).rk (G ∩ H₁) + 1 = (affGeom (ZMod 2) r).rk F ∨
        (affGeom (ZMod 2) r).rk (G ∩ H₂) + 1 = (affGeom (ZMod 2) r).rk F) := by
  set d := (affGeom (ZMod 2) r).rk F; have hd : 1 ≤ d := affGeom_rk_pos_iff_nonempty.mpr hFne
  let e := affGeomRestrictIso hF hFne
  have hdich := binaryAffTarget_rank_dichotomy (iso_twoColoring_image e
    (hc.restrict_flat hF.subset_ground)) (iso_isFlatTarget_image e hGF)
    (affGeom_ground (ZMod 2) d ▸ (affGeom (ZMod 2) d).ground_isFlat) univ_nonempty
  have hrkU : (affGeom (ZMod 2) d).rk Set.univ = d := by
    rw [← affGeom_ground (ZMod 2) d, rk_ground, affGeom_rank (ZMod 2) hd]
  have hGr := restrictIso_isGreenFlat_iff (X := G) hF hFne
  have hRd : IsRedFlat (affGeom (ZMod 2) d) (e.image (R ∩ F)) Set.univ ↔
      IsRedFlat (affGeom (ZMod 2) r) R F := by
    simpa only [isRedFlat_iff_isGreenFlat] using restrictIso_isGreenFlat_iff (X := R) hF hFne
  refine ⟨?_, fun {H₁ H₂} hG hH₁ hH₂ hdisj ↦ ?_⟩
  · rcases hdich.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hh
    · exact Or.inl ⟨hGr.mp h1, fun hR ↦ h2 (hRd.mpr hR)⟩
    · exact Or.inr (Or.inl ⟨hRd.mp h1, fun hG ↦ h2 (hGr.mpr hG)⟩)
    · obtain ⟨-, -, hg1, hr1, hflG, hflR⟩ := isHalfGreenHalfRedFlat_iff.mp hh
      rw [inter_univ, restrictIso_rk_inter hF hFne inter_subset_right, hrkU] at hg1 hr1
      rw [inter_univ] at hflG hflR
      have hsub (X : Set _) : X ∩ F ⊆ ((affGeom (ZMod 2) r) ↾ F).E :=
        restrict_ground_eq.symm ▸ inter_subset_right
      exact Or.inr (Or.inr (isHalfGreenHalfRedFlat_iff.mpr ⟨hF, hd, hg1, hr1,
        hF.of_isFlat_restrict ((e.isFlat_image_iff (hsub G)).mp hflG),
        hF.of_isFlat_restrict ((e.isFlat_image_iff (hsub R)).mp hflR)⟩))
  · have hhyp {H : Set _} (hH : ((affGeom (ZMod 2) r) ↾ F).IsHyperplane H) :
        ((affGeom (ZMod 2) d) ↾ Set.univ).IsHyperplane (e.image H) := by
      rw [← affGeom_ground (ZMod 2) d, restrict_ground_eq_self]
      exact (iso_isHyperplane_image_iff e hH.subset_ground).mpr hH
    have himg {H : Set _} (hH : ((affGeom (ZMod 2) r) ↾ F).IsHyperplane H) :
        (affGeom (ZMod 2) d).rk (e.image (G ∩ F) ∩ e.image H) =
          (affGeom (ZMod 2) r).rk (G ∩ H) := by
      have hHF : H ⊆ F := restrict_ground_eq (M := affGeom (ZMod 2) r) (R := F) ▸ hH.subset_ground
      rw [← e.image_inter, inter_assoc, inter_eq_self_of_subset_right hHF,
        restrictIso_rk_inter hF hFne (inter_subset_right.trans hHF)]
    have hor := hdich.2 (hGr.mpr hG) (hhyp hH₁) (hhyp hH₂)
      (by rw [Set.disjoint_iff_inter_eq_empty, ← e.image_inter, hdisj.inter_eq, e.image_empty])
    rwa [himg hH₁, himg hH₂, hrkU] at hor
/-- Induced-restriction form of the `q`-ary (`3 ≤ |K|`) affine target full-rank dichotomy for any
nonempty flat `F` whose restriction `G ∩ F` is a flat target of `(affGeom K r) ↾ F`. -/
theorem qaryAffRestrictTarget_fullRank_dichotomy {K : Type*} [Field K] [Fintype K] {r : ℕ}
    (hq : 3 ≤ Fintype.card K) {G R F : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hF : (affGeom K r).IsFlat F) (hFne : F.Nonempty)
    (hGF : IsFlatTarget ((affGeom K r) ↾ F) (G ∩ F)) :
    (IsGreenFlat (affGeom K r) G F ∧ ¬ IsRedFlat (affGeom K r) R F) ∨
      (IsRedFlat (affGeom K r) R F ∧ ¬ IsGreenFlat (affGeom K r) G F) := by
  let e := affGeomRestrictIso hF hFne; have hGr := restrictIso_isGreenFlat_iff (X := G) hF hFne
  have hRd : IsRedFlat (affGeom K ((affGeom K r).rk F)) (e.image (R ∩ F)) Set.univ ↔
      IsRedFlat (affGeom K r) R F := by
    simpa only [isRedFlat_iff_isGreenFlat] using restrictIso_isGreenFlat_iff (X := R) hF hFne
  rcases qaryAffTarget_fullRank_dichotomy hq (iso_twoColoring_image e
    (hc.restrict_flat hF.subset_ground)) (iso_isFlatTarget_image e hGF)
    (affGeom_ground K _ ▸ (affGeom K _).ground_isFlat) univ_nonempty with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [Or.inl ⟨hGr.mp h1, fun hR ↦ h2 (hRd.mpr hR)⟩,
    Or.inr ⟨hRd.mp h1, fun hG ↦ h2 (hGr.mpr hG)⟩]
/-- Every green flat `F` of rank at least `2` in `affGeom K r` whose restriction `G ∩ F` is a flat
target contains a monochromatic green subflat `Z ⊆ G ∩ F` of rank `rk F - 1`. -/
theorem affRestrictTarget_exists_monochromatic_subflat_of_isGreenFlat {K : Type*} [Field K]
    {r : ℕ} {G F : Set (Fin (r - 1) → K)} (hGr : IsGreenFlat (affGeom K r) G F)
    (hrkF : 2 ≤ (affGeom K r).rk F) (hGF : IsFlatTarget ((affGeom K r) ↾ F) (G ∩ F)) :
    ∃ Z, (affGeom K r).IsFlat Z ∧ Z ⊆ G ∩ F ∧ (affGeom K r).rk Z + 1 = (affGeom K r).rk F := by
  have hFne : F.Nonempty := affGeom_rk_pos_iff_nonempty.mp (by omega)
  let e := affGeomRestrictIso hGr.isFlat hFne
  obtain ⟨H, hH, hHG⟩ := affTarget_exists_hyperplane_subset_of_rk_eq hrkF
    (iso_isFlatTarget_image e hGF)
    ((restrictIso_rk_inter hGr.isFlat hFne inter_subset_right).trans hGr.rk_inter_eq)
  have hZ_hyp := (iso_isHyperplane_image_iff e.symm (subset_univ H)).mpr hH
  have hrk := (isHyperplane_iff_rk_add_one_eq_rank.mp hZ_hyp).2
  rw [restrict_rk_eq _ ((e.symm.image_subset_ground H).trans restrict_ground_eq.subset),
    ← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl] at hrk
  exact ⟨e.symm.image H, hGr.isFlat.of_isFlat_restrict hZ_hyp.isFlat,
    (e.symm.image_mono hHG).trans_eq
      (e.symm_image_image (restrict_ground_eq.symm ▸ inter_subset_right)), hrk⟩
/-- Dual monochromatic red subflat existence inside a red flat `F` of rank at least `2`. -/
theorem affRestrictTarget_exists_monochromatic_subflat_of_isRedFlat {K : Type*} [Field K]
    {r : ℕ} {R F : Set (Fin (r - 1) → K)} (hRed : IsRedFlat (affGeom K r) R F)
    (hrkF : 2 ≤ (affGeom K r).rk F) (hRF : IsFlatTarget ((affGeom K r) ↾ F) (R ∩ F)) :
    ∃ Z, (affGeom K r).IsFlat Z ∧ Z ⊆ R ∩ F ∧ (affGeom K r).rk Z + 1 = (affGeom K r).rk F :=
  affRestrictTarget_exists_monochromatic_subflat_of_isGreenFlat
    (isRedFlat_iff_isGreenFlat.mp hRed) hrkF hRF
private lemma isMinimalNonTarget_compl_iff {α : Type*} {M : Matroid α} {G R : Set α}
    (hc : TwoColoring M G R) : IsMinimalNonTarget M G ↔ IsMinimalNonTarget M R := by
  simp only [Papers.arxiv_2307_02423.isMinimalNonTarget_iff, hc.isFlatTarget_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hc.subset_right, h1, fun F hF hss ↦
      (hc.restrict_flat hF.subset_ground).isFlatTarget_iff.mp (h2 F hF hss)⟩,
    fun ⟨_, h1, h2⟩ ↦ ⟨hc.subset_left, h1, fun F hF hss ↦
      (hc.restrict_flat hF.subset_ground).isFlatTarget_iff.mpr (h2 F hF hss)⟩⟩
/-- Complement symmetry of `IsMinimalNonTarget` in `affGeom K r`. -/
theorem TwoColoring.isMinimalNonTarget_affGeom_iff {K : Type*} [DivisionRing K] {r : ℕ}
    {G R : Set (Fin (r - 1) → K)} (hc : TwoColoring (affGeom K r) G R) :
    IsMinimalNonTarget (affGeom K r) G ↔ IsMinimalNonTarget (affGeom K r) R :=
  isMinimalNonTarget_compl_iff hc
/-- Every minimal affine-non-target `G` of `affGeom K r` has `2 ≤ r` and full rank `r`. -/
theorem affMinimalNonTarget_rk_eq {K : Type*} [Field K] {r : ℕ}
    {G : Set (Fin (r - 1) → K)} (hG : IsMinimalNonTarget (affGeom K r) G) :
    2 ≤ r ∧ (affGeom K r).rk G = r := by
  have hr2 : 2 ≤ r := by_contra fun _ ↦ hG.not_isFlatTarget <| by
    have : Subsingleton (Fin (r - 1) → K) := (show r - 1 = 0 by omega) ▸ inferInstance
    rcases G.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact isFlatTarget_empty_of_loopless (affGeom K r)
    · exact (eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx) ▸
        isFlatTarget_ground_of_loopless (affGeom K r)
  refine ⟨hr2, by_contra fun hne ↦ ?_⟩
  have hrank : (affGeom K r).rank = r := affGeom_rank K (by omega)
  obtain ⟨H, hH, hGH⟩ := exists_hyperplane_superset_of_rk_lt_rank hG.subset_ground
    (lt_of_le_of_ne ((affGeom K r).rk_le_rank G) (hrank.symm ▸ hne))
  have hGM := IsFlatTarget.of_monochromatic_sdiff (TwoColoring.of_compl_left hG.subset_ground)
    hH.isFlat (affGeom K r).ground_isFlat hH.subset_ground
    (hG.inter_flat hH.isFlat hH.ssubset_ground)
    (isMonochromatic_iff.mpr (Or.inr (sdiff_subset_sdiff_right hGH)))
  rw [restrict_ground_eq_self, inter_eq_self_of_subset_left hG.subset_ground] at hGM
  exact hG.not_isFlatTarget hGM
/-- **Complementary Rank of a Minimal Affine-Non-Target**: in any `2`-coloring `(G, R)` of
`affGeom K r`, if `G` is a minimal affine-non-target, then `2 ≤ r`, `(affGeom K r).rk G = r`, and
`(affGeom K r).rk R = r`. -/
theorem affMinimalNonTarget_rk_compl_eq {K : Type*} [Field K] {r : ℕ}
    {G R : Set (Fin (r - 1) → K)} (hc : TwoColoring (affGeom K r) G R)
    (hG : IsMinimalNonTarget (affGeom K r) G) :
    2 ≤ r ∧ (affGeom K r).rk G = r ∧ (affGeom K r).rk R = r :=
  ⟨(affMinimalNonTarget_rk_eq hG).1, (affMinimalNonTarget_rk_eq hG).2,
    (affMinimalNonTarget_rk_eq (hc.isMinimalNonTarget_affGeom_iff.mp hG)).2⟩
/-- Every minimal affine-non-target of `affGeom K r` has ambient rank at least `2`. -/
theorem qaryAffMinimalNonTarget_two_le_r {K : Type*} [Field K] {r : ℕ}
    {G : Set (Fin (r - 1) → K)} (hG : IsMinimalNonTarget (affGeom K r) G) : 2 ≤ r :=
  (affMinimalNonTarget_rk_eq hG).1

/-- Over any finite field `K` of cardinality `3`, every minimal affine-non-target of `affGeom K r`
satisfies `3 ≤ r`. -/
theorem qaryAffMinimalNonTarget_three_le_r_of_card_three {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K = 3) {r : ℕ} {G : Set (Fin (r - 1) → K)}
    (hG : IsMinimalNonTarget (affGeom K r) G) : 3 ≤ r := by
  have hr2 := (affMinimalNonTarget_rk_eq hG).1; by_contra hlt; obtain rfl : r = 2 := by omega
  apply hG.not_isFlatTarget
  have hsum : G.ncard + ((affGeom K 2).E \ G).ncard = 3 := by
    rw [← ncard_union_eq disjoint_sdiff_right, union_sdiff_cancel hG.subset_ground,
      affGeom_def, affGeomMatroid_ncard_ground, Module.finrank_fin_fun, hq]; norm_num
  by_cases hG1 : G.ncard ≤ 1
  · exact (affGeom_isFlatTarget_of_ncard_le_one hG1).2
  · exact (isFlatTarget_compl_iff hG.subset_ground).mpr
      (affGeom_isFlatTarget_of_ncard_le_one (by omega)).2
/-- Over `ZMod 3`, every minimal affine-non-target of `affGeom (ZMod 3) r` satisfies `3 ≤ r`. -/
theorem ternaryAffMinimalNonTarget_three_le_r {r : ℕ}
    {G : Set (Fin (r - 1) → ZMod 3)} (hG : IsMinimalNonTarget (affGeom (ZMod 3) r) G) : 3 ≤ r :=
  qaryAffMinimalNonTarget_three_le_r_of_card_three (ZMod.card 3) hG

/-- Over any field `K`, the affine closure of `{x, y}` in `affGeom K r` is
`{x + t • (y - x) | t : K}`. -/
theorem affGeom_closure_pair_eq {K : Type*} [Field K] {r : ℕ} (x y : Fin (r - 1) → K) :
    (affGeom K r).closure {x, y} = Set.range (fun t : K ↦ x + t • (y - x)) := by
  rw [affGeom_def, affGeomMatroid_closure_eq]; ext p; simp only [SetLike.mem_coe, mem_range]
  have hx := subset_affineSpan K ({x, y} : Set (Fin (r - 1) → K)) (mem_insert x {y})
  have hp : p ∈ affineSpan K ({x, y} : Set _) ↔
      p -ᵥ x ∈ (affineSpan K ({x, y} : Set _)).direction :=
    ⟨fun h ↦ AffineSubspace.vsub_mem_direction h hx,
      fun h ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction h hx⟩
  rw [hp, direction_affineSpan, mem_vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_sub_cancel]⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by subst ht; rw [add_sub_cancel_left]⟩⟩

/-- Over any field `K`, the affine closure of `{a, b, c}` in `affGeom K r` is
`{a + s • (b - a) + t • (c - a) | (s, t) : K × K}`. -/
theorem affGeom_closure_triple_eq {K : Type*} [Field K] {r : ℕ} (a b c : Fin (r - 1) → K) :
    (affGeom K r).closure {a, b, c} =
      Set.range (fun st : K × K ↦ a + st.1 • (b - a) + st.2 • (c - a)) := by
  let S := AffineSubspace.mk' a (Submodule.span K {b - a, c - a})
  have hS : (S : Set _) = Set.range (fun st : K × K ↦ a + st.1 • (b - a) + st.2 • (c - a)) := by
    ext p; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
    exact ⟨fun ⟨s, t, h⟩ ↦ ⟨(s, t), by dsimp only; rw [add_assoc, h, add_sub_cancel]⟩,
      fun ⟨⟨s, t⟩, h⟩ ↦ ⟨s, t, by subst h; dsimp only; rw [add_assoc, add_sub_cancel_left]⟩⟩
  have hmem {u : Fin (r - 1) → K} (hu : u ∈ ({a, b, c} : Set _)) := subset_affineSpan K _ hu
  exact (affGeom_affineSpan_mk_eq (r := r) (a := a) (U := Submodule.span K {b - a, c - a})
    (mem_insert a _)
    (by change ({a, b, c} : Set _) ⊆ (S : Set _); rw [hS]; rintro q (rfl | rfl | rfl) <;>
      [exact ⟨(0, 0), by simp⟩; exact ⟨(1, 0), by simp⟩; exact ⟨(0, 1), by simp⟩])
    (Submodule.span_le.mpr (insert_subset
      (AffineSubspace.vsub_mem_direction (hmem (Or.inr (Or.inl rfl))) (hmem (Or.inl rfl)))
      (singleton_subset_iff.mpr (AffineSubspace.vsub_mem_direction
        (hmem (Or.inr (Or.inr rfl))) (hmem (Or.inl rfl))))))).trans hS

/-- In the binary affine geometry `affGeom (ZMod 2) r`, every pair `{x, y}` is closed, hence
flat. -/
theorem affGeom_binary_closure_pair_eq {r : ℕ} (x y : Fin (r - 1) → ZMod 2) :
    (affGeom (ZMod 2) r).closure {x, y} = {x, y} ∧ (affGeom (ZMod 2) r).IsFlat {x, y} := by
  have hcl : (affGeom (ZMod 2) r).closure {x, y} = {x, y} := by
    rw [affGeom_closure_pair_eq]; ext p; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ by subst ht; rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp,
      fun hp ↦ hp.elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩
  exact ⟨hcl, isFlat_iff_closure_eq.mpr hcl⟩

/-- In `affGeom (ZMod 2) r`, any three pairwise distinct points `a, b, c` span the `4`-element
rank-`3` affine plane `{a, b, c, a + b + c}`. -/
theorem affGeom_binary_plane_eq_four {r : ℕ} {a b c : Fin (r - 1) → ZMod 2}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (affGeom (ZMod 2) r).closure {a, b, c} = {a, b, c, a + b + c} ∧
      (affGeom (ZMod 2) r).rk {a, b, c} = 3 ∧
      ({a, b, c, a + b + c} : Set (Fin (r - 1) → ZMod 2)).ncard = 4 := by
  have hsum := zmod2_add_sub_add_sub a b c
  have hcl : (affGeom (ZMod 2) r).closure {a, b, c} = {a, b, c, a + b + c} := by
    rw [affGeom_closure_triple_eq]; ext p; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨⟨s, t⟩, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
    · subst hp; rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one t with rfl | rfl
      exacts [Or.inl (by simp), Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inl (by simp)),
        Or.inr (Or.inr (Or.inr (by simpa only [one_smul] using hsum)))]
    · rcases hp with rfl | rfl | rfl | rfl
      exacts [⟨(0, 0), by simp⟩, ⟨(1, 0), by simp⟩, ⟨(0, 1), by simp⟩,
        ⟨(1, 1), by simpa only [one_smul] using hsum⟩]
  have hne (x y z : Fin (r - 1) → ZMod 2) (hyz : y ≠ z)
      (hp : x + (y + z) = a + b + c) : a + b + c ≠ x := fun h ↦ hyz <| by
    have h2 : y = -z := eq_neg_iff_add_eq_zero.mpr (add_left_cancel (by rw [hp, h, add_zero]))
    rwa [zmod2_neg] at h2
  have hncard : ({a, b, c, a + b + c} : Set (Fin (r - 1) → ZMod 2)).ncard = 4 := by
    rw [ncard_insert_of_notMem (by simp [hab, hac, (hne a b c hbc (by abel)).symm]),
      ncard_insert_of_notMem (by simp [hbc, (hne b a c hac (by abel)).symm]),
      ncard_insert_of_notMem (by simp [(hne c a b hab (by abel)).symm]), ncard_singleton]
  let S := affineSpan (ZMod 2) ({a, b, c} : Set (Fin (r - 1) → ZMod 2))
  have hS : (S : Set _) = {a, b, c, a + b + c} := by
    rw [← affGeomMatroid_closure_eq, ← affGeom_def, hcl]
  have hSne : (S : Set _).Nonempty := ⟨a, hS ▸ mem_insert a _⟩
  have hScard := affGeomMatroid_ncard_affineSubspace hSne; rw [ZMod.card 2, hS, hncard] at hScard
  have hdim : Module.finrank (ZMod 2) S.direction = 2 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hScard.symm)
  exact ⟨hcl, by rw [← (affGeom (ZMod 2) r).rk_closure_eq, hcl, ← hS, affGeom_def,
    affGeomMatroid_rk_affineSubspace hSne, hdim], hncard⟩

/-- Every minimal affine-non-target of `affGeom (ZMod 2) r` satisfies `4 ≤ r`. -/
theorem binaryAffMinimalNonTarget_four_le_r {r : ℕ} {G : Set (Fin (r - 1) → ZMod 2)}
    (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G) : 4 ≤ r := by
  have hr2 := (affMinimalNonTarget_rk_eq hG).1; by_contra hlt; apply hG.not_isFlatTarget
  have hle2 (S : Set (Fin (r - 1) → ZMod 2)) (hSc : S.ncard ≤ 2) :
      IsFlatTarget (affGeom (ZMod 2) r) S := by
    rcases le_or_gt S.ncard 1 with h1 | _
    · exact (affGeom_isFlatTarget_of_ncard_le_one h1).2
    · obtain ⟨x, y, -, rfl⟩ := ncard_eq_two.mp (show S.ncard = 2 by omega)
      exact IsFlat.isFlatTarget
        (affGeom_isFlat_empty (ZMod 2) r) (affGeom_binary_closure_pair_eq x y).2
  have hcardE : (affGeom (ZMod 2) r).E.ncard ≤ 4 := by
    rw [affGeom_def, affGeomMatroid_ncard_ground, ZMod.card 2, Module.finrank_fin_fun]
    exact (Nat.pow_le_pow_right (by omega) (show r - 1 ≤ 2 by omega)).trans (by norm_num)
  have hsum : G.ncard + ((affGeom (ZMod 2) r).E \ G).ncard ≤ 4 := by
    rwa [← ncard_union_eq disjoint_sdiff_right, union_sdiff_cancel hG.subset_ground]
  by_cases hGc : G.ncard ≤ 2
  · exact hle2 G hGc
  · exact (isFlatTarget_compl_iff hG.subset_ground).mpr (hle2 _ (by omega))

end MinimalNonTargets

/-! ### 2. Disjoint Red and Green Hyperplanes in Binary Minimal Affine-Non-Targets -/

section BinaryDisjointHyperplanes

/-- In any finite-rank matroid `M` of rank at least `1`, every subset `G ⊆ M.E` of full rank
`M.rk G = M.rank` meets some hyperplane `H` of `M` in a green hyperplane (`IsGreenFlat M G H`). -/
theorem exists_isGreenFlat_hyperplane_of_rk_eq_rank {α : Type*} {M : Matroid α} [RankFinite M]
    (hr : 1 ≤ M.rank) {G : Set α} (hGE : G ⊆ M.E) (hrkG : M.rk G = M.rank) :
    ∃ H, M.IsHyperplane H ∧ IsGreenFlat M G H := by
  obtain ⟨B, hB⟩ := M.exists_isBasis G hGE
  have hBc : B.ncard = M.rank := hB.rk_eq_ncard.symm.trans hrkG
  obtain ⟨e, heB⟩ : B.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hBc; omega
  have hBrk : M.rk (B \ {e}) + 1 = M.rank := by
    rw [(hB.indep.subset sdiff_subset).rk_eq_ncard, ncard_sdiff_singleton_of_mem heB, hBc]; omega
  have hH : M.IsHyperplane (M.closure (B \ {e})) :=
    isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨M.isFlat_closure _, by rwa [M.rk_closure_eq]⟩
  exact ⟨_, hH, isGreenFlat_iff.mpr ⟨hH.isFlat, le_antisymm (M.rk_mono inter_subset_right)
    ((M.rk_closure_eq (B \ {e})).symm ▸ M.rk_mono (subset_inter (sdiff_subset.trans hB.subset)
      (M.subset_closure _ (sdiff_subset.trans (hB.subset.trans hGE)))))⟩⟩
/-- Dual red-hyperplane existence for any subset `R ⊆ M.E` of full rank `M.rk R = M.rank`. -/
theorem exists_isRedFlat_hyperplane_of_rk_eq_rank {α : Type*} {M : Matroid α} [RankFinite M]
    (hr : 1 ≤ M.rank) {R : Set α} (hRE : R ⊆ M.E) (hrkR : M.rk R = M.rank) :
    ∃ H, M.IsHyperplane H ∧ IsRedFlat M R H := by
  simpa only [isRedFlat_iff_isGreenFlat] using
    exists_isGreenFlat_hyperplane_of_rk_eq_rank hr hRE hrkR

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
private lemma binary_disjoint_hyperplanes_eq_compl {r : ℕ} (hr : 2 ≤ r)
    {H₁ H₂ : Set (Fin (r - 1) → ZMod 2)} (hH₁ : (affGeom (ZMod 2) r).IsHyperplane H₁)
    (hH₂ : (affGeom (ZMod 2) r).IsHyperplane H₂) (hdisj : Disjoint H₁ H₂) :
    H₂ = Set.univ \ H₁ ∧ H₁ ∪ H₂ = Set.univ := by
  have h1 := affGeom_hyperplane_ncard hr hH₁; have h2 := affGeom_hyperplane_ncard hr hH₂
  have h3 := affGeom_hyperplane_ncard hr (affGeom_binary_compl_isHyperplane hr hH₁)
  rw [affGeom_ground] at h3
  have hEq : H₂ = Set.univ \ H₁ :=
    eq_of_subset_of_ncard_le (subset_sdiff.mpr ⟨subset_univ _, hdisj.symm⟩) (by omega)
  exact ⟨hEq, by rw [hEq, union_sdiff_cancel (subset_univ H₁)]⟩
private lemma binary_halfGreenHalfRed_ncard_eq {r : ℕ} {G R F : Set (Fin (r - 1) → ZMod 2)}
    (hhalf : IsHalfGreenHalfRedFlat (affGeom (ZMod 2) r) G R F)
    (hrk2 : 2 ≤ (affGeom (ZMod 2) r).rk F) : (G ∩ F).ncard = (R ∩ F).ncard := by
  let e := affGeomRestrictIso hhalf.isFlat (affGeom_rk_pos_iff_nonempty.mp (by omega))
  have hsub {C : Set _} : C ∩ F ⊆ ((affGeom (ZMod 2) r) ↾ F).E :=
    restrict_ground_eq.symm ▸ inter_subset_right
  rw [← e.ncard_image hsub, ← e.ncard_image hsub,
    affGeom_hyperplane_ncard hrk2 ((iso_isHyperplane_image_iff e hsub).mpr
      hhalf.isHyperplane_green),
    affGeom_hyperplane_ncard hrk2 ((iso_isHyperplane_image_iff e hsub).mpr hhalf.isHyperplane_red)]
private lemma binary_four_cells_rk {r : ℕ} {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hX₁ : (affGeom (ZMod 2) r).IsHyperplane X₁) (hX₂ : (affGeom (ZMod 2) r).IsHyperplane X₂)
    (hdisjX : Disjoint X₁ X₂) (hY₁ : (affGeom (ZMod 2) r).IsHyperplane Y₁)
    (hY₂ : (affGeom (ZMod 2) r).IsHyperplane Y₂) (hdisjY : Disjoint Y₁ Y₂)
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁)
    (hY₁_green : IsGreenFlat (affGeom (ZMod 2) r) G Y₁)
    (hX₂_ng : ¬ IsGreenFlat (affGeom (ZMod 2) r) G X₂)
    (hY₂_nr : ¬ IsRedFlat (affGeom (ZMod 2) r) R Y₂) :
    4 ≤ r ∧ X₁ ∪ X₂ = Set.univ ∧ Y₁ ∪ Y₂ = Set.univ ∧
      ¬ IsGreenFlat (affGeom (ZMod 2) r) G X₁ ∧ ¬ IsRedFlat (affGeom (ZMod 2) r) R Y₁ ∧
      ((X₁ ∩ Y₁).Nonempty ∧ (affGeom (ZMod 2) r).rk (X₁ ∩ Y₁) + 2 = r) ∧
      ((X₁ ∩ Y₂).Nonempty ∧ (affGeom (ZMod 2) r).rk (X₁ ∩ Y₂) + 2 = r) ∧
      ((X₂ ∩ Y₁).Nonempty ∧ (affGeom (ZMod 2) r).rk (X₂ ∩ Y₁) + 2 = r) ∧
      ((X₂ ∩ Y₂).Nonempty ∧ (affGeom (ZMod 2) r).rk (X₂ ∩ Y₂) + 2 = r) := by
  have hr4 := binaryAffMinimalNonTarget_four_le_r hG; have hr2 : 2 ≤ r := by omega
  obtain ⟨hX₂_eq, hX_un⟩ := binary_disjoint_hyperplanes_eq_compl hr2 hX₁ hX₂ hdisjX
  obtain ⟨hY₂_eq, hY_un⟩ := binary_disjoint_hyperplanes_eq_compl hr2 hY₁ hY₂ hdisjY
  have hdich {H : Set _} (hH : (affGeom (ZMod 2) r).IsHyperplane H) :=
    (binaryAffRestrictTarget_rank_dichotomy hc hH.isFlat (affGeom_hyperplane_nonempty hr2 hH)
      (hG.inter_flat hH.isFlat hH.ssubset_ground)).1
  have hX₁_ng : ¬ IsGreenFlat (affGeom (ZMod 2) r) G X₁ := by
    rcases hdich hX₁ with ⟨_, h⟩ | ⟨_, h⟩ | h; exacts [(h hX₁_red).elim, h, h.not_isGreenFlat]
  have hY₁_nr : ¬ IsRedFlat (affGeom (ZMod 2) r) R Y₁ := by
    rcases hdich hY₁ with ⟨_, h⟩ | ⟨_, h⟩ | h; exacts [h, (h hY₁_green).elim, h.not_isRedFlat]
  have hne11 : X₁ ≠ Y₁ := fun h ↦ hX₁_ng (h ▸ hY₁_green)
  have hne12 : X₁ ≠ Y₂ := fun h ↦ hY₂_nr (h ▸ hX₁_red)
  have hne21 : X₂ ≠ Y₁ := fun h ↦ hX₂_ng (h ▸ hY₁_green)
  have hne22 : X₂ ≠ Y₂ := fun h ↦ hne11 (by rw [← sdiff_sdiff_eq_self (subset_univ X₁),
    ← hX₂_eq, h, hY₂_eq, sdiff_sdiff_eq_self (subset_univ Y₁)])
  have hcell {A B B' : Set _} (hA : (affGeom (ZMod 2) r).IsHyperplane A)
      (hB : (affGeom (ZMod 2) r).IsHyperplane B) (hB' : (affGeom (ZMod 2) r).IsHyperplane B')
      (hun : B ∪ B' = Set.univ) (hAB : A ≠ B) (hAB' : A ≠ B') :
      (A ∩ B).Nonempty ∧ (affGeom (ZMod 2) r).rk (A ∩ B) + 2 = r :=
    (affGeom_hyperplane_inter_rk (by omega) hA hB hAB).resolve_left fun ⟨h0, _⟩ ↦ hAB' <|
      eq_of_subset_of_ncard_le (fun x hxA ↦ (hun ▸ mem_univ x).resolve_left fun hxB ↦
        by rw [← mem_empty_iff_false, ← h0]; exact ⟨hxA, hxB⟩)
        (by rw [affGeom_hyperplane_ncard hr2 hA, affGeom_hyperplane_ncard hr2 hB'])
  exact ⟨hr4, hX_un, hY_un, hX₁_ng, hY₁_nr, hcell hX₁ hY₁ hY₂ hY_un hne11 hne12,
    hcell hX₁ hY₂ hY₁ (union_comm Y₁ Y₂ ▸ hY_un) hne12 hne11,
    hcell hX₂ hY₁ hY₂ hY_un hne21 hne22, hcell hX₂ hY₂ hY₁ (union_comm Y₁ Y₂ ▸ hY_un) hne22 hne21⟩

/-- **Binary Non-Target Sublemma (`R ∩ F_{2,1}` Nonempty)**: in a minimal binary affine-non-target
where `X₁, X₂` and `Y₁, Y₂` are complementary hyperplane pairs with `X₁` red, `Y₁` green, `X₂` not
green, and `Y₂` not red, the cell `X₂ ∩ Y₁` contains at least one red point. -/
theorem binaryAffMinimalNonTarget_sublemma_red_in_F21 {r : ℕ}
    {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hX₁ : (affGeom (ZMod 2) r).IsHyperplane X₁) (hX₂ : (affGeom (ZMod 2) r).IsHyperplane X₂)
    (hdisjX : Disjoint X₁ X₂) (hY₁ : (affGeom (ZMod 2) r).IsHyperplane Y₁)
    (hY₂ : (affGeom (ZMod 2) r).IsHyperplane Y₂) (hdisjY : Disjoint Y₁ Y₂)
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁)
    (hY₁_green : IsGreenFlat (affGeom (ZMod 2) r) G Y₁)
    (hX₂_not_green : ¬ IsGreenFlat (affGeom (ZMod 2) r) G X₂)
    (hY₂_not_red : ¬ IsRedFlat (affGeom (ZMod 2) r) R Y₂) : (R ∩ (X₂ ∩ Y₁)).Nonempty := by
  obtain ⟨hr4, -, hY_un, -, -, ⟨_, hrk11⟩, ⟨_, hrk12⟩, ⟨hne21, hrk21⟩, ⟨_, hrk22⟩⟩ :=
    binary_four_cells_rk hc hG hX₁ hX₂ hdisjX hY₁ hY₂ hdisjY
      hX₁_red hY₁_green hX₂_not_green hY₂_not_red
  have hrkX₁ : (affGeom (ZMod 2) r).rk X₁ + 1 = r := affGeom_hyperplane_rk (by omega) hX₁
  have hrkX₂ : (affGeom (ZMod 2) r).rk X₂ + 1 = r := affGeom_hyperplane_rk (by omega) hX₂
  have hrkY₂ : (affGeom (ZMod 2) r).rk Y₂ + 1 = r := affGeom_hyperplane_rk (by omega) hY₂
  have hpart (H : Set _) : (H ∩ Y₁) ∪ (H ∩ Y₂) = H := by
    rw [← inter_union_distrib_left, hY_un, inter_univ]
  have hR12_ne := nonempty_inter_of_rk_inter_eq_of_union (hpart X₁) hX₁_red.rk_inter_eq (by omega)
  rcases (binaryAffRestrictTarget_rank_dichotomy hc hX₂.isFlat (hne21.mono inter_subset_left)
    (hG.inter_flat hX₂.isFlat hX₂.ssubset_ground)).1 with ⟨hgr, _⟩ | ⟨hred, _⟩ | hhalf
  · exact (hX₂_not_green hgr).elim
  · exact nonempty_inter_of_rk_inter_eq_of_union
      (union_comm (X₂ ∩ Y₁) (X₂ ∩ Y₂) ▸ hpart X₂) hred.rk_inter_eq (by omega)
  · by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hsubG : X₂ ∩ Y₁ ⊆ G ∩ X₂ := fun x hx ↦ ⟨(hc.mem_or_mem (mem_univ x)).resolve_right
      fun hxR ↦ by rw [← mem_empty_iff_false, ← hemp]; exact ⟨hxR, hx⟩, hx.1⟩
    have := hhalf.rk_green_add_one
    have hGX₂_eq : G ∩ X₂ = X₂ ∩ Y₁ :=
      eq_of_isFlat_subset_of_rk_eq (hX₂.isFlat.inter hY₁.isFlat) hsubG (subset_univ _) (by omega)
    have hF22_subR : X₂ ∩ Y₂ ⊆ R := fun x ⟨hxX₂, hxY₂⟩ ↦
      (hc.mem_or_mem (mem_univ x)).resolve_left fun hxG ↦
        disjoint_left.mp hdisjY (hGX₂_eq ▸ ⟨hxG, hxX₂⟩ : x ∈ X₂ ∩ Y₁).2 hxY₂
    obtain ⟨p, hpR, hpX₁, hpY₂⟩ := hR12_ne
    exact hY₂_not_red (isRedFlat_of_subflat_mem_sdiff hY₂.isFlat
      (IsRedFlat.of_subset (hX₂.isFlat.inter hY₂.isFlat) hF22_subR) inter_subset_right
      (by omega) hpR hpY₂ fun ⟨hpX₂, _⟩ ↦ disjoint_left.mp hdisjX hpX₁ hpX₂)

/-- **Binary Non-Target Sublemma (`F_{1,2}` Red Flat)**: in a minimal binary affine-non-target
where `X₁, X₂` and `Y₁, Y₂` are complementary hyperplane pairs with `X₁` red, `Y₁` green, `X₂` not
green, and `Y₂` not red, the cell `X₁ ∩ Y₂` is a red flat. -/
theorem binaryAffMinimalNonTarget_sublemma_F12_isRedFlat {r : ℕ}
    {G R X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hc : TwoColoring (affGeom (ZMod 2) r) G R) (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G)
    (hX₁ : (affGeom (ZMod 2) r).IsHyperplane X₁) (hX₂ : (affGeom (ZMod 2) r).IsHyperplane X₂)
    (hdisjX : Disjoint X₁ X₂) (hY₁ : (affGeom (ZMod 2) r).IsHyperplane Y₁)
    (hY₂ : (affGeom (ZMod 2) r).IsHyperplane Y₂) (hdisjY : Disjoint Y₁ Y₂)
    (hX₁_red : IsRedFlat (affGeom (ZMod 2) r) R X₁)
    (hY₁_green : IsGreenFlat (affGeom (ZMod 2) r) G Y₁)
    (hX₂_not_green : ¬ IsGreenFlat (affGeom (ZMod 2) r) G X₂)
    (hY₂_not_red : ¬ IsRedFlat (affGeom (ZMod 2) r) R Y₂) :
    IsRedFlat (affGeom (ZMod 2) r) R (X₁ ∩ Y₂) := by
  obtain ⟨hr4, hX_un, hY_un, hX₁_ng, hY₁_nr, ⟨hne11, hrk11⟩, ⟨hne12, hrk12⟩, ⟨_, hrk21⟩, -⟩ :=
    binary_four_cells_rk hc hG hX₁ hX₂ hdisjX hY₁ hY₂ hdisjY
      hX₁_red hY₁_green hX₂_not_green hY₂_not_red
  have hrkX₁ : (affGeom (ZMod 2) r).rk X₁ + 1 = r := affGeom_hyperplane_rk (by omega) hX₁
  have hrkY₁ : (affGeom (ZMod 2) r).rk Y₁ + 1 = r := affGeom_hyperplane_rk (by omega) hY₁
  have hG11_ne := nonempty_inter_of_rk_inter_eq_of_union
    (by rw [union_comm, ← union_inter_distrib_right, hX_un, univ_inter] :
      (X₂ ∩ Y₁) ∪ (X₁ ∩ Y₁) = Y₁) hY₁_green.rk_inter_eq (by omega)
  have hR21_ne := binaryAffMinimalNonTarget_sublemma_red_in_F21 hc hG hX₁ hX₂ hdisjX
    hY₁ hY₂ hdisjY hX₁_red hY₁_green hX₂_not_green hY₂_not_red
  by_contra hnot_red12
  have hhalf12 : IsHalfGreenHalfRedFlat (affGeom (ZMod 2) r) G R (X₁ ∩ Y₂) := by
    have hfl := hX₁.isFlat.inter hY₂.isFlat
    rcases (binaryAffRestrictTarget_rank_dichotomy hc hfl hne12
      (hG.inter_flat hfl (inter_subset_left.trans_ssubset hX₁.ssubset_ground))).1 with
      ⟨hgr, _⟩ | ⟨hred, _⟩ | hh
    · obtain ⟨g, hgG, hgX₁, hgY₁⟩ := hG11_ne
      exact (hX₁_ng (isGreenFlat_of_subflat_mem_sdiff hX₁.isFlat hgr inter_subset_left
        (by omega) hgG hgX₁ fun ⟨_, hgY₂⟩ ↦ disjoint_left.mp hdisjY hgY₁ hgY₂)).elim
    · exact (hnot_red12 hred).elim
    · exact hh
  have hG12_ne : (G ∩ (X₁ ∩ Y₂)).Nonempty :=
    affGeom_rk_pos_iff_nonempty.mp (by have := hhalf12.rk_green_add_one; omega)
  have hhalf11 : IsHalfGreenHalfRedFlat (affGeom (ZMod 2) r) G R (X₁ ∩ Y₁) := by
    have hfl := hX₁.isFlat.inter hY₁.isFlat
    rcases (binaryAffRestrictTarget_rank_dichotomy hc hfl hne11
      (hG.inter_flat hfl (inter_subset_left.trans_ssubset hX₁.ssubset_ground))).1 with
      ⟨hgr, _⟩ | ⟨hred, _⟩ | hh
    · obtain ⟨g, hgG, hgX₁, hgY₂⟩ := hG12_ne
      exact (hX₁_ng (isGreenFlat_of_subflat_mem_sdiff hX₁.isFlat hgr inter_subset_left (by omega)
        hgG hgX₁ fun h ↦ disjoint_right.mp hdisjY hgY₂ h.2)).elim
    · obtain ⟨z, hzR, hzX₂, hzY₁⟩ := hR21_ne
      exact (hY₁_nr (isRedFlat_of_subflat_mem_sdiff hY₁.isFlat hred inter_subset_right (by omega)
        hzR hzY₁ fun h ↦ disjoint_right.mp hdisjX hzX₂ h.1)).elim
    · exact hh
  have hsplit (C : Set _) : (C ∩ X₁).ncard = (C ∩ (X₁ ∩ Y₁)).ncard + (C ∩ (X₁ ∩ Y₂)).ncard := by
    rw [show C ∩ X₁ = (C ∩ (X₁ ∩ Y₁)) ∪ (C ∩ (X₁ ∩ Y₂)) by
        rw [← inter_union_distrib_left, ← inter_union_distrib_left, hY_un, inter_univ],
      ncard_union_eq ((hdisjY.mono inter_subset_right inter_subset_right).mono
        inter_subset_right inter_subset_right)]
  let e := affGeomRestrictIso hX₁.isFlat (hne11.mono inter_subset_left)
  have hsub {C : Set _} : C ∩ X₁ ⊆ ((affGeom (ZMod 2) r) ↾ X₁).E :=
    restrict_ground_eq.symm ▸ inter_subset_right
  have hrk_eq := affGeom_binary_rk_eq_of_ncard_eq
    (iso_twoColoring_image e (hc.restrict_flat hX₁.subset_ground))
    (by rw [e.ncard_image hsub, e.ncard_image hsub, hsplit G, hsplit R,
      binary_halfGreenHalfRed_ncard_eq hhalf11 (by omega),
      binary_halfGreenHalfRed_ncard_eq hhalf12 (by omega)])
  rw [restrictIso_rk_inter hX₁.isFlat (hne11.mono inter_subset_left) inter_subset_right,
    restrictIso_rk_inter hX₁.isFlat (hne11.mono inter_subset_left) inter_subset_right,
    hX₁_red.rk_inter_eq] at hrk_eq
  exact hX₁_ng (isGreenFlat_iff.mpr ⟨hX₁.isFlat, hrk_eq⟩)

/-- **Disjoint Red and Green Hyperplanes in Binary Minimal Affine-Non-Targets**: in any
`2`-coloring `(G, R)` of `affGeom (ZMod 2) r` where `G` is a minimal affine-non-target, there
exist disjoint hyperplanes `X₁` and `X₂` such that `X₁` is red and `X₂` is green. -/
theorem binaryAffMinimalNonTarget_exists_disjoint_red_green_hyperplanes {r : ℕ}
    {G R : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hG : IsMinimalNonTarget (affGeom (ZMod 2) r) G) :
    ∃ X₁ X₂ : Set (Fin (r - 1) → ZMod 2),
      (affGeom (ZMod 2) r).IsHyperplane X₁ ∧ (affGeom (ZMod 2) r).IsHyperplane X₂ ∧
      IsRedFlat (affGeom (ZMod 2) r) R X₁ ∧ IsGreenFlat (affGeom (ZMod 2) r) G X₂ ∧
      Disjoint X₁ X₂ := by
  obtain ⟨hr2, hrkG, hrkR⟩ := affMinimalNonTarget_rk_compl_eq hc hG
  have hrank : (affGeom (ZMod 2) r).rank = r := affGeom_rank (ZMod 2) (by omega)
  obtain ⟨X₁, hX₁, hX₁_red⟩ := exists_isRedFlat_hyperplane_of_rk_eq_rank
    (hrank.symm ▸ by omega) hc.subset_right (hrkR.trans hrank.symm)
  obtain ⟨Y₁, hY₁, hY₁_green⟩ := exists_isGreenFlat_hyperplane_of_rk_eq_rank
    (hrank.symm ▸ by omega) hc.subset_left (hrkG.trans hrank.symm)
  set X₂ : Set (Fin (r - 1) → ZMod 2) := Set.univ \ X₁
  set Y₂ : Set (Fin (r - 1) → ZMod 2) := Set.univ \ Y₁
  have hX₂ := affGeom_ground (ZMod 2) r ▸ affGeom_binary_compl_isHyperplane hr2 hX₁
  have hY₂ := affGeom_ground (ZMod 2) r ▸ affGeom_binary_compl_isHyperplane hr2 hY₁
  by_contra hno; push Not at hno
  have hX₂_ng : ¬ IsGreenFlat (affGeom (ZMod 2) r) G X₂ :=
    fun hgr ↦ hno X₁ X₂ hX₁ hX₂ hX₁_red hgr disjoint_sdiff_right
  have hY₂_nr : ¬ IsRedFlat (affGeom (ZMod 2) r) R Y₂ :=
    fun hred ↦ hno Y₂ Y₁ hY₂ hY₁ hred hY₁_green disjoint_sdiff_left
  obtain ⟨hr4, hX_un, -, -, -, ⟨_, hrk11⟩, ⟨_, hrk12⟩, -, ⟨_, hrk22⟩⟩ :=
    binary_four_cells_rk hc hG hX₁ hX₂ disjoint_sdiff_right hY₁ hY₂ disjoint_sdiff_right
      hX₁_red hY₁_green hX₂_ng hY₂_nr
  have hrkX₂ : (affGeom (ZMod 2) r).rk X₂ + 1 = r := affGeom_hyperplane_rk (by omega) hX₂
  have hrkY₁ := affGeom_hyperplane_rk (by omega) hY₁
  have hrkY₂ : (affGeom (ZMod 2) r).rk Y₂ + 1 = r := affGeom_hyperplane_rk (by omega) hY₂
  have hF12_red := binaryAffMinimalNonTarget_sublemma_F12_isRedFlat hc hG hX₁ hX₂
    disjoint_sdiff_right hY₁ hY₂ disjoint_sdiff_right hX₁_red hY₁_green hX₂_ng hY₂_nr
  have hF22_subG : X₂ ∩ Y₂ ⊆ G := fun x ⟨hxX₂, hxY₂⟩ ↦
    (hc.mem_or_mem (mem_univ x)).resolve_right fun hxR ↦ hY₂_nr
      (isRedFlat_of_subflat_mem_sdiff hY₂.isFlat hF12_red inter_subset_right (by omega)
        hxR hxY₂ fun ⟨hxX₁, _⟩ ↦ hxX₂.2 hxX₁)
  obtain ⟨g, hgG, hgX₂, hgY₁⟩ := nonempty_inter_of_rk_inter_eq_of_union
    (by rw [← union_inter_distrib_right, hX_un, univ_inter] : (X₁ ∩ Y₁) ∪ (X₂ ∩ Y₁) = Y₁)
    hY₁_green.rk_inter_eq (by omega)
  exact hX₂_ng (isGreenFlat_of_subflat_mem_sdiff hX₂.isFlat
    (IsGreenFlat.of_subset (hX₂.isFlat.inter hY₂.isFlat) hF22_subG) inter_subset_left
    (by omega) hgG hgX₂ fun ⟨_, hgY₂⟩ ↦ hgY₂.2 hgY₁)

end BinaryDisjointHyperplanes

/-! ### 3. Disjoint Red and Green Hyperplanes in `q`-ary (`|K| ≥ 3`) Minimal Affine-Non-Targets -/

section QaryDisjointHyperplanes

/-- Over `|K| ≥ 3`, if `Y` is a green flat of `affGeom K r` whose restriction `G ∩ Y` is a flat
target, and `F ⊆ Y` is a red subflat of rank `rk Y - 1`, then `Y \ F ⊆ G`. -/
theorem qaryAffRestrictTarget_sdiff_subset_green_of_isRedFlat {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {G R Y F : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hGY : IsFlatTarget ((affGeom K r) ↾ Y) (G ∩ Y))
    (hY_green : IsGreenFlat (affGeom K r) G Y) (hF_red : IsRedFlat (affGeom K r) R F)
    (hFY : F ⊆ Y) (hrk : (affGeom K r).rk F + 1 = (affGeom K r).rk Y) : Y \ F ⊆ G := by
  have hY_nr : ¬ IsRedFlat (affGeom K r) R Y := by
    rcases qaryAffRestrictTarget_fullRank_dichotomy hq hc hY_green.isFlat
      (affGeom_rk_pos_iff_nonempty.mp (by omega)) hGY with ⟨_, hnr⟩ | ⟨_, hng⟩
    exacts [hnr, (hng hY_green).elim]
  exact fun x ⟨hxY, hxF⟩ ↦ (hc.mem_or_mem (mem_univ x)).resolve_right fun hxR ↦ hY_nr
    (isRedFlat_of_subflat_mem_sdiff hY_green.isFlat hF_red hFY hrk hxR hxY hxF)
/-- Dual over `|K| ≥ 3`: if `Y` is a red flat with `G ∩ Y` a target and `F ⊆ Y` is green of rank
`rk Y - 1`, then `Y \ F ⊆ R`. -/
theorem qaryAffRestrictTarget_sdiff_subset_red_of_isGreenFlat {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {G R Y F : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hGY : IsFlatTarget ((affGeom K r) ↾ Y) (G ∩ Y))
    (hY_red : IsRedFlat (affGeom K r) R Y) (hF_green : IsGreenFlat (affGeom K r) G F)
    (hFY : F ⊆ Y) (hrk : (affGeom K r).rk F + 1 = (affGeom K r).rk Y) : Y \ F ⊆ R :=
  qaryAffRestrictTarget_sdiff_subset_green_of_isRedFlat hq hc.symm
    ((hc.restrict_flat hY_red.isFlat.subset_ground).isFlatTarget_iff.mp hGY)
    (isRedFlat_iff_isGreenFlat.mp hY_red) (isRedFlat_iff_isGreenFlat.mpr hF_green) hFY hrk

/-- Over `|K| ≥ 3`, inside a red flat `X` whose restriction `G ∩ X` is a flat target, no two
disjoint nonempty subflats `F₁, F₂ ⊆ X` with `rk F₁ + 1 = rk X` are both green. -/
theorem qaryAffRestrictTarget_not_both_isGreenFlat_of_isRedFlat {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {G R X F₁ F₂ : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hGX : IsFlatTarget ((affGeom K r) ↾ X) (G ∩ X))
    (hX_red : IsRedFlat (affGeom K r) R X)
    (hF₁X : F₁ ⊆ X) (hF₂X : F₂ ⊆ X) (hdisj : Disjoint F₁ F₂) (hF₂ne : F₂.Nonempty)
    (hrk₁ : (affGeom K r).rk F₁ + 1 = (affGeom K r).rk X)
    (hgr₁ : IsGreenFlat (affGeom K r) G F₁) (hgr₂ : IsGreenFlat (affGeom K r) G F₂) : False := by
  have hs := qaryAffRestrictTarget_sdiff_subset_red_of_isGreenFlat hq hc hGX hX_red hgr₁ hF₁X hrk₁
  have hG₂_empty : G ∩ F₂ = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hxG, hx₂⟩ ↦
    disjoint_left.mp hc.disjoint hxG (hs ⟨hF₂X hx₂, disjoint_right.mp hdisj hx₂⟩)
  have hpos := affGeom_rk_pos_iff_nonempty.mpr hF₂ne
  rw [← hgr₂.rk_inter_eq, hG₂_empty, rk_empty] at hpos; omega
/-- Dual over `|K| ≥ 3`: inside a green flat `X` with `G ∩ X` a target, no two disjoint nonempty
subflats `F₁, F₂ ⊆ X` with `rk F₁ + 1 = rk X` are both red. -/
theorem qaryAffRestrictTarget_not_both_isRedFlat_of_isGreenFlat {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {G R X F₁ F₂ : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hGX : IsFlatTarget ((affGeom K r) ↾ X) (G ∩ X))
    (hX_green : IsGreenFlat (affGeom K r) G X)
    (hF₁X : F₁ ⊆ X) (hF₂X : F₂ ⊆ X) (hdisj : Disjoint F₁ F₂) (hF₂ne : F₂.Nonempty)
    (hrk₁ : (affGeom K r).rk F₁ + 1 = (affGeom K r).rk X)
    (hred₁ : IsRedFlat (affGeom K r) R F₁) (hred₂ : IsRedFlat (affGeom K r) R F₂) : False :=
  qaryAffRestrictTarget_not_both_isGreenFlat_of_isRedFlat hq hc.symm
    ((hc.restrict_flat hX_green.isFlat.subset_ground).isFlatTarget_iff.mp hGX)
    (isRedFlat_iff_isGreenFlat.mpr hX_green) hF₁X hF₂X hdisj hF₂ne hrk₁
    (isRedFlat_iff_isGreenFlat.mp hred₁) (isRedFlat_iff_isGreenFlat.mp hred₂)

private lemma qary_parallel_all_green_of_no_disjoint {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} (hr : 2 ≤ r) {G R : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hG : IsMinimalNonTarget (affGeom K r) G)
    (hno : ∀ X₁ X₂, (affGeom K r).IsHyperplane X₁ → (affGeom K r).IsHyperplane X₂ →
      IsRedFlat (affGeom K r) R X₁ → IsGreenFlat (affGeom K r) G X₂ → ¬ Disjoint X₁ X₂)
    {Y₁ : Set (Fin (r - 1) → K)} (hY₁ : (affGeom K r).IsHyperplane Y₁)
    (hY₁_green : IsGreenFlat (affGeom K r) G Y₁) :
    ∃ HcY : K → Set (Fin (r - 1) → K), HcY 0 = Y₁ ∧
      (∀ d, (affGeom K r).IsHyperplane (HcY d)) ∧ Pairwise (Disjoint on HcY) ∧
      ∀ d, IsGreenFlat (affGeom K r) G (HcY d) ∧ ¬ IsRedFlat (affGeom K r) R (HcY d) := by
  obtain ⟨HcY, h0, hH, hdisj, -⟩ :=
    exists_parallel_hyperplane_partition hY₁ (affGeom_hyperplane_nonempty hr hY₁)
  refine ⟨HcY, h0, hH, hdisj, fun d ↦ ?_⟩
  rcases qaryAffRestrictTarget_fullRank_dichotomy hq hc (hH d).isFlat
    (affGeom_hyperplane_nonempty hr (hH d))
    (hG.inter_flat (hH d).isFlat (hH d).ssubset_ground) with hgr | ⟨hred, hng⟩
  · exact hgr
  · exact (hno (HcY d) Y₁ (hH d) hY₁ hred hY₁_green
      (h0 ▸ hdisj fun hd0 ↦ by subst hd0; exact hng (h0.symm ▸ hY₁_green))).elim

/-- **Disjoint Red and Green Hyperplanes in `q`-ary (`|K| ≥ 3`) Minimal Affine-Non-Targets**: in
any `2`-coloring `(G, R)` of `affGeom K r` (`3 ≤ Fintype.card K`) where `G` is a minimal
affine-non-target, there exist disjoint hyperplanes `X₁` and `X₂` with `X₁` red and `X₂` green. -/
theorem qaryAffMinimalNonTarget_exists_disjoint_red_green_hyperplanes
    {K : Type*} [Field K] [Fintype K] (hq : 3 ≤ Fintype.card K) {r : ℕ}
    {G R : Set (Fin (r - 1) → K)} (hc : TwoColoring (affGeom K r) G R)
    (hG : IsMinimalNonTarget (affGeom K r) G) :
    ∃ X₁ X₂ : Set (Fin (r - 1) → K),
      (affGeom K r).IsHyperplane X₁ ∧ (affGeom K r).IsHyperplane X₂ ∧
      IsRedFlat (affGeom K r) R X₁ ∧ IsGreenFlat (affGeom K r) G X₂ ∧ Disjoint X₁ X₂ := by
  classical
  obtain ⟨hr2, hrkG, hrkR⟩ := affMinimalNonTarget_rk_compl_eq hc hG
  have hrank : (affGeom K r).rank = r := affGeom_rank K (by omega)
  rcases eq_or_lt_of_le hr2 with rfl | hr3
  · obtain ⟨x₁, hx₁⟩ := affGeom_rk_pos_iff_nonempty.mp (show 0 < (affGeom K 2).rk R by omega)
    obtain ⟨x₂, hx₂⟩ := affGeom_rk_pos_iff_nonempty.mp (show 0 < (affGeom K 2).rk G by omega)
    have hsing (x : Fin 1 → K) : (affGeom K 2).IsHyperplane {x} :=
      isHyperplane_iff_rk_add_one_eq_rank.mpr
        ⟨(simple_iff_isFlat_empty_and_singleton.mp
          (inferInstance : (affGeom K 2).Simple)).2 x (mem_univ x), by
          rw [((affGeom K 2).indep_of_encard_le_two (subset_univ _) (by simp)).rk_eq_ncard,
            ncard_singleton, hrank]⟩
    exact ⟨{x₁}, {x₂}, hsing x₁, hsing x₂,
      IsRedFlat.of_subset (hsing x₁).isFlat (singleton_subset_iff.mpr hx₁),
      IsGreenFlat.of_subset (hsing x₂).isFlat (singleton_subset_iff.mpr hx₂),
      disjoint_singleton.mpr fun hEq ↦ disjoint_right.mp hc.disjoint hx₁ (hEq ▸ hx₂)⟩
  · obtain ⟨X₁, hX₁, hX₁_red⟩ := exists_isRedFlat_hyperplane_of_rk_eq_rank
      (hrank.symm ▸ by omega) hc.subset_right (hrkR.trans hrank.symm)
    obtain ⟨Y₁, hY₁, hY₁_green⟩ := exists_isGreenFlat_hyperplane_of_rk_eq_rank
      (hrank.symm ▸ by omega) hc.subset_left (hrkG.trans hrank.symm)
    by_contra hno; push Not at hno
    obtain ⟨HcY, _, hHcY, hdisjY, hY_all_green⟩ :=
      qary_parallel_all_green_of_no_disjoint hq hr2 hc hG hno hY₁ hY₁_green
    obtain ⟨HcX, hHcX0, hHcX, hdisjX, hX_all_red⟩ := qary_parallel_all_green_of_no_disjoint hq hr2
      hc.symm (hc.isMinimalNonTarget_affGeom_iff.mp hG)
      (fun A B hA hB hAg hBr hd ↦ hno B A hB hA
        (isRedFlat_iff_isGreenFlat.mpr hBr) (isRedFlat_iff_isGreenFlat.mp hAg) hd.symm)
      hX₁ (isRedFlat_iff_isGreenFlat.mp hX₁_red)
    have hX_red' (c : K) :
        IsRedFlat (affGeom K r) R (HcX c) ∧ ¬ IsGreenFlat (affGeom K r) G (HcX c) :=
      ⟨isRedFlat_iff_isGreenFlat.mpr (hX_all_red c).1,
        fun hgr ↦ (hX_all_red c).2 (isRedFlat_iff_isGreenFlat.mpr hgr)⟩
    have hcell (c d : K) :
        (HcX c ∩ HcY d).Nonempty ∧ (affGeom K r).rk (HcX c ∩ HcY d) + 2 = r :=
      (affGeom_hyperplane_inter_rk (by omega) (hHcX c) (hHcY d)
        (fun hEq ↦ (hX_red' c).2 (hEq ▸ (hY_all_green d).1))).resolve_left
        fun ⟨h0, _⟩ ↦ hno (HcX c) (HcY d) (hHcX c) (hHcY d) (hX_red' c).1 (hY_all_green d).1
          (Set.disjoint_iff_inter_eq_empty.mpr h0)
    let greenD : Finset K := Finset.univ.filter fun d ↦ IsGreenFlat (affGeom K r) G (X₁ ∩ HcY d)
    have hgreenD_le : greenD.card ≤ 1 := Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ ↦ by
      by_contra h12; have hrkX₁ := affGeom_hyperplane_rk (by omega) hX₁
      have ⟨_, hrk01⟩ := hcell 0 d₁; have ⟨hne2', _⟩ := hcell 0 d₂; rw [hHcX0] at hrk01 hne2'
      exact qaryAffRestrictTarget_not_both_isGreenFlat_of_isRedFlat hq hc
        (hG.inter_flat hX₁.isFlat hX₁.ssubset_ground) hX₁_red inter_subset_left inter_subset_left
        ((hdisjY h12).mono inter_subset_right inter_subset_right) hne2' (by omega)
        (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2
    have hredD_gt : 1 < (Finset.univ \ greenD).card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ greenD)
      rw [Finset.card_univ] at this; omega
    obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := Finset.one_lt_card.mp hredD_gt
    have hF1_subG (d : K) (hd : d ∈ Finset.univ \ greenD) : HcX 1 ∩ HcY d ⊆ G := by
      have hng : ¬ IsGreenFlat (affGeom K r) G (X₁ ∩ HcY d) := by
        simpa [greenD] using (Finset.mem_sdiff.mp hd).2
      have ⟨hne_d, hrk0d⟩ := hcell 0 d; rw [hHcX0] at hne_d hrk0d
      have hfl_d := hX₁.isFlat.inter (hHcY d).isFlat
      have hred_d := ((qaryAffRestrictTarget_fullRank_dichotomy hq hc hfl_d hne_d
        (hG.inter_flat hfl_d (inter_subset_left.trans_ssubset hX₁.ssubset_ground))).resolve_left
        fun h ↦ hng h.1).1
      have hrkYd := affGeom_hyperplane_rk (by omega) (hHcY d)
      exact fun x ⟨hx1, hxd⟩ ↦ qaryAffRestrictTarget_sdiff_subset_green_of_isRedFlat hq hc
        (hG.inter_flat (hHcY d).isFlat (hHcY d).ssubset_ground) (hY_all_green d).1 hred_d
        inter_subset_right (by omega)
        ⟨hxd, fun ⟨hx0, _⟩ ↦ disjoint_left.mp (hHcX0 ▸ hdisjX one_ne_zero) hx1 hx0⟩
    obtain ⟨p, hp⟩ := (hcell 1 d₂).1
    have hrkX₂ := affGeom_hyperplane_rk (by omega) (hHcX 1); have ⟨_, hrk1d₁⟩ := hcell 1 d₁
    exact (hX_red' 1).2 (isGreenFlat_of_subflat_mem_sdiff (hHcX 1).isFlat
      (IsGreenFlat.of_subset ((hHcX 1).isFlat.inter (hHcY d₁).isFlat) (hF1_subG d₁ hd₁))
      inter_subset_left (by omega) (hF1_subG d₂ hd₂ hp) hp.1
      fun ⟨_, hpd₁⟩ ↦ disjoint_right.mp (hdisjY hd12) hp.2 hpd₁)

end QaryDisjointHyperplanes

/-! ### 4. Parallel Hyperplane Partitions and 2D Grid Coordinate Algebra -/

section HyperplanePartitions

/-- A set `X` of subsets of `Fin (r - 1) → K` is a hyperplane partition of `affGeom K r` if every
member of `X` is a nonempty hyperplane of `affGeom K r`, the members of `X` are pairwise disjoint,
and their union is `Set.univ`. -/
@[expose] def IsHyperplanePartition (K : Type*) [DivisionRing K] (r : ℕ)
    (X : Set (Set (Fin (r - 1) → K))) : Prop :=
  (∀ H ∈ X, (affGeom K r).IsHyperplane H ∧ H.Nonempty) ∧ X.PairwiseDisjoint id ∧ ⋃₀ X = Set.univ

/-- Definitional expansion of `IsHyperplanePartition`. -/
theorem isHyperplanePartition_def (K : Type*) [DivisionRing K] (r : ℕ)
    (X : Set (Set (Fin (r - 1) → K))) : IsHyperplanePartition K r X =
      ((∀ H ∈ X, (affGeom K r).IsHyperplane H ∧ H.Nonempty) ∧
        X.PairwiseDisjoint id ∧ ⋃₀ X = Set.univ) := rfl
/-- Characterization of `IsHyperplanePartition K r X`. -/
@[simp] theorem isHyperplanePartition_iff {K : Type*} [DivisionRing K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} : IsHyperplanePartition K r X ↔
      (∀ H ∈ X, (affGeom K r).IsHyperplane H ∧ H.Nonempty) ∧
        X.PairwiseDisjoint id ∧ ⋃₀ X = Set.univ := Iff.rfl
/-- Every member of a hyperplane partition is a hyperplane of `affGeom K r`. -/
theorem IsHyperplanePartition.isHyperplane {K : Type*} [DivisionRing K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    {H : Set (Fin (r - 1) → K)} (hH : H ∈ X) : (affGeom K r).IsHyperplane H := (hX.1 H hH).1
/-- Every member of a hyperplane partition is nonempty. -/
theorem IsHyperplanePartition.nonempty_of_mem {K : Type*} [DivisionRing K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    {H : Set (Fin (r - 1) → K)} (hH : H ∈ X) : H.Nonempty := (hX.1 H hH).2
/-- Distinct members of a hyperplane partition are disjoint. -/
theorem IsHyperplanePartition.disjoint_of_ne {K : Type*} [DivisionRing K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    {H₁ H₂ : Set (Fin (r - 1) → K)} (h₁ : H₁ ∈ X) (h₂ : H₂ ∈ X) (hne : H₁ ≠ H₂) :
    Disjoint H₁ H₂ := hX.2.1 h₁ h₂ hne
/-- The union of a hyperplane partition is `Set.univ`. -/
theorem IsHyperplanePartition.sUnion_eq {K : Type*} [DivisionRing K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X) :
    ⋃₀ X = Set.univ := hX.2.2
/-- Every point of `Fin (r - 1) → K` belongs to a unique hyperplane in `X`. -/
theorem IsHyperplanePartition.exists_unique_mem {K : Type*} [DivisionRing K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (p : Fin (r - 1) → K) : ∃! H, H ∈ X ∧ p ∈ H := by
  obtain ⟨H, hHX, hpH⟩ := mem_sUnion.mp (hX.sUnion_eq ▸ mem_univ p)
  exact ⟨H, ⟨hHX, hpH⟩, fun H' ⟨hH'X, hpH'⟩ ↦ by_contra fun hne ↦
    disjoint_left.mp (hX.disjoint_of_ne hH'X hHX hne) hpH' hpH⟩
/-- Existence of a hyperplane partition of `affGeom K r` implies `2 ≤ r`. -/
theorem IsHyperplanePartition.two_le_r {K : Type*} [DivisionRing K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X) : 2 ≤ r := by
  obtain ⟨H, hHX, -⟩ := mem_sUnion.mp (hX.sUnion_eq ▸ mem_univ (0 : Fin (r - 1) → K))
  have hpos := affGeom_rk_pos_iff_nonempty.mpr (hX.nonempty_of_mem hHX)
  have hrk := (affGeomMatroid_isHyperplane_iff.mp (hX.isHyperplane hHX)).2
  rw [Module.finrank_fin_fun] at hrk; change 0 < (affGeomMatroid K _).rk H at hpos; omega

private lemma sup_eq_top_of_finrank_add_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {U W : Submodule K V} (hne : U ≠ W)
    (hU : Module.finrank K U + 1 = Module.finrank K V)
    (hW : Module.finrank K W + 1 = Module.finrank K V) : U ⊔ W = ⊤ := by
  have hnot : ¬ W ≤ U := fun h ↦ hne (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
  have := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne le_sup_left fun hEq ↦ hnot (le_sup_right.trans hEq.symm.le))
  have := Submodule.finrank_le (U ⊔ W); exact Submodule.eq_top_of_finrank_eq (by omega)
private lemma finrank_ker_of_surjective {K : Type*} [Field K] {r : ℕ}
    {φ : (Fin (r - 1) → K) →ₗ[K] K} (hs : Function.Surjective φ) :
    Module.finrank K (LinearMap.ker φ) + 1 = r - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h; omega
private lemma isHyperplanePartition_of_surjective {K : Type*} [Field K] {r : ℕ}
    {φ : (Fin (r - 1) → K) →ₗ[K] K} (hsurj : Function.Surjective φ) :
    IsHyperplanePartition K r (Set.range (fun c : K ↦ {v | φ v = c})) := by
  have hker := finrank_ker_of_surjective hsurj
  refine isHyperplanePartition_iff.mpr ⟨by
    rintro _ ⟨c, rfl⟩; obtain ⟨p, rfl⟩ := hsurj c
    have hfib : (AffineSubspace.mk' p (LinearMap.ker φ) : Set _) = {v | φ v = φ p} := by
      ext v; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
        map_sub, sub_eq_zero]; rfl
    have hne : (AffineSubspace.mk' p (LinearMap.ker φ) : Set _).Nonempty :=
      ⟨p, AffineSubspace.self_mem_mk' _ _⟩
    dsimp only; rw [← hfib]; exact ⟨affGeomMatroid_isHyperplane_iff.mpr ⟨⟨_, rfl⟩, by
      rw [affGeomMatroid_rk_affineSubspace hne, AffineSubspace.direction_mk',
        Module.finrank_fin_fun]; exact hker⟩, hne⟩,
    by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne; exact Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (congr_arg (fun c : K ↦ ({v | φ v = c} : Set _)) (h1.symm.trans h2)),
    eq_univ_of_forall fun v ↦ mem_sUnion.mpr ⟨{w | φ w = φ v}, ⟨φ v, rfl⟩, rfl⟩⟩
private lemma affGeom_hyperplane_direction_eq_of_disjoint {K : Type*} [Field K] {r : ℕ}
    {X₁ X₂ : Set (Fin (r - 1) → K)} (hX₁ : (affGeom K r).IsHyperplane X₁)
    (hX₂ : (affGeom K r).IsHyperplane X₂) (hne₁ : X₁.Nonempty) (hne₂ : X₂.Nonempty)
    (hdisj : Disjoint X₁ X₂) {S₁ S₂ : AffineSubspace K (Fin (r - 1) → K)}
    (hS₁ : (S₁ : Set (Fin (r - 1) → K)) = X₁) (hS₂ : (S₂ : Set (Fin (r - 1) → K)) = X₂) :
    S₁.direction = S₂.direction := by
  subst hS₁ hS₂
  have hrk₁ := (affGeomMatroid_isHyperplane_iff.mp hX₁).2
  have hrk₂ := (affGeomMatroid_isHyperplane_iff.mp hX₂).2
  rw [affGeomMatroid_rk_affineSubspace hne₁, Module.finrank_fin_fun] at hrk₁
  rw [affGeomMatroid_rk_affineSubspace hne₂, Module.finrank_fin_fun] at hrk₂
  by_contra hne_dir
  have htop := sup_eq_top_of_finrank_add_one hne_dir
    (by rw [Module.finrank_fin_fun]; omega) (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨p₁, hp₁⟩ := hne₁; obtain ⟨p₂, hp₂⟩ := hne₂
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ :=
    Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : p₂ -ᵥ p₁ ∈ _)
  refine disjoint_left.mp hdisj (AffineSubspace.vadd_mem_of_mem_direction hu₁ hp₁) ?_
  rw [show u₁ +ᵥ p₁ = (-u₂) +ᵥ p₂ by
    rw [vadd_eq_add, vadd_eq_add]; rw [vsub_eq_sub] at hu_eq
    rw [show u₁ + p₁ = (u₁ + u₂) + p₁ - u₂ by abel, hu_eq]; abel]
  exact AffineSubspace.vadd_mem_of_mem_direction (S₂.direction.neg_mem hu₂) hp₂
private lemma exists_linearFunctional_of_finrank_eq {K : Type*} [Field K] {r : ℕ}
    (U : Submodule K (Fin (r - 1) → K)) (hU : Module.finrank K U + 1 = r - 1)
    (v₀ : Fin (r - 1) → K) (hv₀ : v₀ ∉ U) :
    ∃ φ : (Fin (r - 1) → K) →ₗ[K] K, LinearMap.ker φ = U ∧ Function.Surjective φ := by
  let ι := LinearMap.toSpanSingleton K (Fin (r - 1) → K) v₀
  have hι_inj : Function.Injective ι := fun _ _ h ↦ sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right
      (fun h0 : v₀ = 0 ↦ hv₀ (h0 ▸ U.zero_mem)))
  have hCompl : IsCompl (LinearMap.range ι) U := by
    rw [show LinearMap.range ι = Submodule.span K {v₀} by
      ext v; simp [ι, LinearMap.mem_range, Submodule.mem_span_singleton]]
    refine IsCompl.of_eq (eq_bot_iff.mpr fun v ⟨hv1, hv2⟩ ↦ ?_)
      (Submodule.eq_top_of_finrank_eq ?_)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      by_cases hc : c = 0
      · simp [hc]
      · exact (hv₀ (inv_smul_smul₀ hc v₀ ▸ U.smul_mem c⁻¹ hv2)).elim
    · have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (le_sup_right : U ≤ Submodule.span K {v₀} ⊔ U) fun hEq ↦
          hv₀ (hEq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₀)))
      have := Submodule.finrank_le (Submodule.span K {v₀} ⊔ U)
      rw [Module.finrank_fin_fun] at this ⊢; omega
  exact ⟨LinearMap.linearProjOfIsCompl U ι hι_inj hCompl,
    LinearMap.ker_linearProjOfIsCompl U ι hι_inj hCompl,
    fun c ↦ ⟨c • v₀, LinearMap.linearProjOfIsCompl_apply_left U ι hι_inj hCompl c⟩⟩

/-- Any two disjoint nonempty hyperplanes `X₁` and `X₂` of `affGeom K r` extend to a hyperplane
partition `X` containing both `X₁` and `X₂`. -/
theorem exists_hyperplanePartition_of_disjoint_hyperplanes {K : Type*} [Field K] {r : ℕ}
    {X₁ X₂ : Set (Fin (r - 1) → K)} (hX₁ : (affGeom K r).IsHyperplane X₁)
    (hX₂ : (affGeom K r).IsHyperplane X₂) (hne₁ : X₁.Nonempty) (hne₂ : X₂.Nonempty)
    (hdisj : Disjoint X₁ X₂) : ∃ X, IsHyperplanePartition K r X ∧ X₁ ∈ X ∧ X₂ ∈ X := by
  obtain ⟨Hc, hHc0, hHc, hpw, hunion⟩ := exists_parallel_hyperplane_partition hX₁ hne₁
  have hpos : 0 < (affGeomMatroid K _).rk X₁ := affGeom_rk_pos_iff_nonempty.mpr hne₁
  have hrk₁ := (affGeomMatroid_isHyperplane_iff.mp hX₁).2
  have hne_c (c : K) : (Hc c).Nonempty := affGeom_rk_pos_iff_nonempty.mp (by
    have := (affGeomMatroid_isHyperplane_iff.mp (hHc c)).2
    change 0 < (affGeomMatroid K _).rk _; omega)
  refine ⟨Set.range Hc, isHyperplanePartition_iff.mpr
    ⟨by rintro _ ⟨c, rfl⟩; exact ⟨hHc c, hne_c c⟩,
      by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne; exact hpw fun hEq ↦ hne (congr_arg Hc hEq),
      by rw [sUnion_range, hunion]⟩, ⟨0, hHc0⟩, ?_⟩
  have ⟨p₂, hp₂⟩ := hne₂; obtain ⟨c, hpc⟩ := mem_iUnion.mp (hunion ▸ mem_univ p₂)
  obtain ⟨⟨S₁, hS₁⟩, -⟩ := affGeomMatroid_isHyperplane_iff.mp hX₁
  obtain ⟨⟨S₂, hS₂⟩, -⟩ := affGeomMatroid_isHyperplane_iff.mp hX₂
  obtain ⟨⟨Sc, hSc⟩, -⟩ := affGeomMatroid_isHyperplane_iff.mp (hHc c)
  have hc0 : c ≠ 0 := fun h0 ↦ disjoint_left.mp hdisj (hHc0 ▸ h0 ▸ hpc) hp₂
  have hdir12 := affGeom_hyperplane_direction_eq_of_disjoint hX₁ hX₂ hne₁ hne₂ hdisj hS₁ hS₂
  have hdir1c := affGeom_hyperplane_direction_eq_of_disjoint
    hX₁ (hHc c) hne₁ (hne_c c) (hHc0 ▸ hpw hc0.symm) hS₁ hSc
  exact ⟨c, hSc.symm.trans ((congr_arg SetLike.coe (AffineSubspace.ext_of_direction_eq
    (hdir1c.symm.trans hdir12) ⟨p₂, SetLike.mem_coe.mp (hSc.symm ▸ hpc),
      SetLike.mem_coe.mp (hS₂.symm ▸ hp₂)⟩)).trans hS₂)⟩

/-- Every hyperplane partition `X` of `affGeom K r` is the family of level fibers `{v | φ v = c}`
of a surjective `K`-linear functional `φ : (Fin (r - 1) → K) →ₗ[K] K`. -/
theorem IsHyperplanePartition.exists_linearFunctional {K : Type*} [Field K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X) :
    ∃ φ : (Fin (r - 1) → K) →ₗ[K] K, Function.Surjective φ ∧
      X = Set.range (fun c : K ↦ {v : Fin (r - 1) → K | φ v = c}) ∧
      Function.Injective (fun c : K ↦ ({v : Fin (r - 1) → K | φ v = c} : Set _)) := by
  have hr2 := hX.two_le_r
  obtain ⟨H₀, hH₀X, hp₀H₀⟩ := mem_sUnion.mp (hX.sUnion_eq ▸ mem_univ (0 : Fin (r - 1) → K))
  obtain ⟨⟨S₀, hS₀⟩, hrk₀⟩ := affGeomMatroid_isHyperplane_iff.mp (hX.isHyperplane hH₀X)
  rw [← hS₀, affGeomMatroid_rk_affineSubspace ⟨0, SetLike.mem_coe.mp (hS₀.symm ▸ hp₀H₀)⟩,
    Module.finrank_fin_fun] at hrk₀
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin (r - 1) → K, v₀ ∉ S₀.direction := by_contra fun hno ↦ by
    push Not at hno; have : S₀.direction = ⊤ := eq_top_iff.mpr fun v _ ↦ hno v
    rw [this, finrank_top, Module.finrank_fin_fun] at hrk₀; omega
  obtain ⟨φ, hker, hsurj⟩ := exists_linearFunctional_of_finrank_eq S₀.direction (by omega) v₀ hv₀
  have hH_eq_fiber {H : Set (Fin (r - 1) → K)} (hHX : H ∈ X) : ∃ c : K, H = {v | φ v = c} := by
    obtain ⟨⟨S, hS⟩, -⟩ := affGeomMatroid_isHyperplane_iff.mp (hX.isHyperplane hHX)
    obtain ⟨p, hp⟩ := hX.nonempty_of_mem hHX
    have hpS : p ∈ S := SetLike.mem_coe.mp (hS.symm ▸ hp)
    have hdir : S.direction = S₀.direction := by
      by_cases hHH₀ : H = H₀
      · exact (SetLike.coe_injective (hS.trans (hHH₀.trans hS₀.symm))) ▸ rfl
      · exact (affGeom_hyperplane_direction_eq_of_disjoint (hX.isHyperplane hH₀X)
          (hX.isHyperplane hHX) ⟨0, hp₀H₀⟩ ⟨p, hp⟩
          (hX.disjoint_of_ne hH₀X hHX (Ne.symm hHH₀)) hS₀ hS).symm
    refine ⟨φ p, ?_⟩; rw [← hS]; ext x; rw [SetLike.mem_coe]
    have hx : x ∈ S ↔ x -ᵥ p ∈ S.direction :=
      ⟨fun h ↦ AffineSubspace.vsub_mem_direction h hpS,
        fun h ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction h hpS⟩
    rw [hx, hdir, ← hker, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]; rfl
  refine ⟨φ, hsurj, Subset.antisymm (fun H hHX ↦ let ⟨c, hc⟩ := hH_eq_fiber hHX; ⟨c, hc.symm⟩)
    fun S ⟨c, hc⟩ ↦ ?_,
    fun c₁ c₂ hEq ↦ let ⟨v, hv⟩ := hsurj c₁; hv.symm.trans ((Set.ext_iff.mp hEq v).mp hv)⟩
  subst hc; obtain ⟨v, rfl⟩ := hsurj c
  obtain ⟨H, hHX, hmemH⟩ := mem_sUnion.mp (hX.sUnion_eq ▸ mem_univ v)
  obtain ⟨d, rfl⟩ := hH_eq_fiber hHX; exact (show φ v = d from hmemH) ▸ hHX

/-- Over a finite field `K`, every hyperplane partition `X` of `affGeom K r` has `|K|`
hyperplanes. -/
theorem IsHyperplanePartition.ncard_eq {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X) :
    X.ncard = Fintype.card K := by
  obtain ⟨φ, -, rfl, hinj⟩ := hX.exists_linearFunctional
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
/-- Two hyperplane partitions `X` and `Y` of `affGeom K r` are disjoint if and only if `X ≠ Y`. -/
theorem IsHyperplanePartition.disjoint_iff_ne {K : Type*} [Field K] {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) : Disjoint X Y ↔ X ≠ Y := by
  refine ⟨fun hdisj hEq ↦ ?_, fun hne ↦ Set.disjoint_left.mpr fun H hHX hHY ↦ hne ?_⟩
  · obtain ⟨H, hHX, -⟩ := mem_sUnion.mp (hX.sUnion_eq ▸ mem_univ (0 : Fin (r - 1) → K))
    exact disjoint_left.mp hdisj hHX (hEq ▸ hHX)
  · obtain ⟨p₀, hp₀⟩ := hX.nonempty_of_mem hHX
    obtain ⟨φX, hsurjX, hX_eq, -⟩ := hX.exists_linearFunctional
    obtain ⟨φY, hsurjY, hY_eq, -⟩ := hY.exists_linearFunctional
    obtain ⟨a, ha⟩ := hX_eq ▸ hHX; obtain ⟨b, hb⟩ := hY_eq ▸ hHY
    have hker : LinearMap.ker φX = LinearMap.ker φY := by
      have hpa : φX p₀ = a := Set.ext_iff.mp ha p₀ |>.mpr hp₀
      have hpb : φY p₀ = b := Set.ext_iff.mp hb p₀ |>.mpr hp₀
      ext u; simp only [LinearMap.mem_ker]
      exact (show φX u = 0 ↔ u + p₀ ∈ H by rw [← ha]; change _ ↔ φX (u + p₀) = a; simp [hpa]).trans
        (show φY u = 0 ↔ u + p₀ ∈ H by rw [← hb]; change _ ↔ φY (u + p₀) = b; simp [hpb]).symm
    have hfib {φ₁ φ₂ : (Fin (r - 1) → K) →ₗ[K] K} (hk : LinearMap.ker φ₁ = LinearMap.ker φ₂)
        (hs₂ : Function.Surjective φ₂) (c : K) : ∃ d : K, {v | φ₂ v = c} = {v | φ₁ v = d} := by
      obtain ⟨q, rfl⟩ := hs₂ c; refine ⟨φ₁ q, ext fun v ↦ ?_⟩
      change φ₂ v = φ₂ q ↔ φ₁ v = φ₁ q
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ← hk, LinearMap.mem_ker, map_sub,
        sub_eq_zero]
    rw [hX_eq, hY_eq]; ext S; simp only [mem_range]
    exact ⟨fun ⟨c, hc⟩ ↦ let ⟨d, hd⟩ := hfib hker.symm hsurjX c; ⟨d, hd.symm.trans hc⟩,
      fun ⟨c, hc⟩ ↦ let ⟨d, hd⟩ := hfib hker hsurjY c; ⟨d, hd.symm.trans hc⟩⟩
/-- Simultaneous linear coordinates for any two disjoint hyperplane partitions `X` and `Y` of
`affGeom K r`: `3 ≤ r`, and there exist linear functionals `φX, φY` whose level fibers are `X` and
`Y` such that `v ↦ (φX v, φY v)` is surjective onto `K × K`. -/
theorem IsHyperplanePartition.exists_joint_coords {K : Type*} [Field K] {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) (hXY : Disjoint X Y) :
    3 ≤ r ∧ ∃ φX φY : (Fin (r - 1) → K) →ₗ[K] K,
      X = Set.range (fun a : K ↦ {v : Fin (r - 1) → K | φX v = a}) ∧
      Function.Injective (fun a : K ↦ ({v : Fin (r - 1) → K | φX v = a} : Set _)) ∧
      Y = Set.range (fun b : K ↦ {v : Fin (r - 1) → K | φY v = b}) ∧
      Function.Injective (fun b : K ↦ ({v : Fin (r - 1) → K | φY v = b} : Set _)) ∧
      Function.Surjective (LinearMap.prod φX φY) := by
  have hr2 := hX.two_le_r
  obtain ⟨φX, hsurjX, hX_eq, hinjX⟩ := hX.exists_linearFunctional
  obtain ⟨φY, hsurjY, hY_eq, hinjY⟩ := hY.exists_linearFunctional
  have hkerX_dim := finrank_ker_of_surjective hsurjX
  have hkerY_dim := finrank_ker_of_surjective hsurjY
  have hker_ne : LinearMap.ker φX ≠ LinearMap.ker φY := fun hEq ↦ disjoint_left.mp hXY
    (by rw [hX_eq]; exact ⟨0, rfl⟩)
    (by rw [hY_eq]; exact ⟨0, (ext fun v ↦ SetLike.ext_iff.mp hEq v).symm⟩)
  have hr3 : 3 ≤ r := by_contra fun _ ↦ hker_ne <| by
    rw [(Submodule.finrank_eq_zero.mp (by omega) : LinearMap.ker φX = ⊥),
      (Submodule.finrank_eq_zero.mp (by omega) : LinearMap.ker φY = ⊥)]
  have hsup := sup_eq_top_of_finrank_add_one hker_ne
    (by rw [Module.finrank_fin_fun]; exact hkerX_dim)
    (by rw [Module.finrank_fin_fun]; exact hkerY_dim)
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker φX) (LinearMap.ker φY)
  rw [hsup, finrank_top, Module.finrank_fin_fun] at this
  have hker_π : LinearMap.ker (LinearMap.prod φX φY) = LinearMap.ker φX ⊓ LinearMap.ker φY := by
    ext v; simp [LinearMap.mem_ker]
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.prod φX φY)
  rw [hker_π, Module.finrank_fin_fun] at hrn
  exact ⟨hr3, φX, φY, hX_eq, hinjX, hY_eq, hinjY, LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_prod, Module.finrank_self]; omega))⟩
/-- Existence of two disjoint hyperplane partitions of `affGeom K r` implies `3 ≤ r`. -/
theorem IsHyperplanePartition.three_le_r_of_disjoint {K : Type*} [Field K] {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) (hXY : Disjoint X Y) : 3 ≤ r :=
  (hX.exists_joint_coords hY hXY).1
/-- Every grid cell `H₁ ∩ H₂` (`H₁ ∈ X`, `H₂ ∈ Y`) of two disjoint hyperplane partitions `X` and
`Y` of `affGeom K r` is a nonempty affine flat of rank `r - 2`. -/
theorem IsHyperplanePartition.cell_nonempty_and_rk {K : Type*} [Field K] {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) (hXY : Disjoint X Y)
    {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X) (hH₂ : H₂ ∈ Y) :
    (H₁ ∩ H₂).Nonempty ∧ (affGeom K r).IsFlat (H₁ ∩ H₂) ∧ (affGeom K r).rk (H₁ ∩ H₂) + 2 = r := by
  obtain ⟨hr3, φX, φY, hX_eq, -, hY_eq, -, hsurj⟩ := hX.exists_joint_coords hY hXY
  obtain ⟨a, ha⟩ := hX_eq ▸ hH₁; obtain ⟨b, hb⟩ := hY_eq ▸ hH₂
  obtain ⟨p, hp⟩ := hsurj (a, b)
  have hne : (H₁ ∩ H₂).Nonempty := ⟨p, ha ▸ congr_arg Prod.fst hp, hb ▸ congr_arg Prod.snd hp⟩
  exact ⟨hne, (hX.isHyperplane hH₁).isFlat.inter (hY.isHyperplane hH₂).isFlat,
    ((affGeom_hyperplane_inter_rk (by omega) (hX.isHyperplane hH₁) (hY.isHyperplane hH₂)
      (fun hEq ↦ disjoint_left.mp hXY hH₁ (hEq ▸ hH₂))).resolve_left fun h ↦ hne.ne_empty h.1).2⟩
/-- Over a finite field `K`, every grid cell `H₁ ∩ H₂` of two disjoint hyperplane partitions of
`affGeom K r` has cardinality `Fintype.card K ^ (r - 3)`. -/
theorem IsHyperplanePartition.cell_ncard {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) (hXY : Disjoint X Y)
    {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X) (hH₂ : H₂ ∈ Y) :
    (H₁ ∩ H₂).ncard = Fintype.card K ^ (r - 3) := by
  have hr3 := hX.three_le_r_of_disjoint hY hXY
  obtain ⟨hne, hfl, hrk⟩ := hX.cell_nonempty_and_rk hY hXY hH₁ hH₂
  obtain ⟨S, hS⟩ := affGeomMatroid_isFlat_iff.mp hfl
  have hrkS := affGeomMatroid_rk_affineSubspace (K := K) (hS.symm ▸ hne)
  change (affGeom K r).rk (S : Set _) = _ at hrkS; rw [hS] at hrkS
  rw [← hS, affGeomMatroid_ncard_affineSubspace (hS.symm ▸ hne),
    show Module.finrank K S.direction = r - 3 by omega]
/-- For `3 ≤ r`, given any hyperplane partition `X` of `affGeom K r`, there exists a hyperplane
partition `Y` of `affGeom K r` disjoint from `X`. -/
theorem exists_disjoint_hyperplanePartition {K : Type*} [Field K] {r : ℕ} (hr : 3 ≤ r)
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X) :
    ∃ Y, IsHyperplanePartition K r Y ∧ Disjoint X Y := by
  let i₀ : Fin (r - 1) := ⟨0, by omega⟩; let i₁ : Fin (r - 1) := ⟨1, by omega⟩
  let π₀ : (Fin (r - 1) → K) →ₗ[K] K := LinearMap.proj i₀
  let π₁ : (Fin (r - 1) → K) →ₗ[K] K := LinearMap.proj i₁
  have hY₀ := isHyperplanePartition_of_surjective (φ := π₀) fun c ↦ ⟨fun _ ↦ c, rfl⟩
  have hY₁ := isHyperplanePartition_of_surjective (φ := π₁) fun c ↦ ⟨fun _ ↦ c, rfl⟩
  by_cases h0 : X = Set.range (fun c : K ↦ {v | π₀ v = c})
  · refine ⟨_, hY₁, (hX.disjoint_iff_ne hY₁).mpr fun hEq ↦ ?_⟩
    obtain ⟨c, hc⟩ : {v | π₀ v = 0} ∈ Set.range (fun c : K ↦ {v | π₁ v = c}) :=
      hEq ▸ h0 ▸ ⟨0, rfl⟩
    have hc0 : (0 : K) = c := Set.ext_iff.mp hc 0 |>.mpr rfl
    have hv : π₀ (Function.update (0 : Fin (r - 1) → K) i₁ 1) = 0 := by
      simp [π₀, i₀, i₁]
    have h1 : (1 : K) = c := by simpa [π₁] using (Set.ext_iff.mp hc _ |>.mpr hv)
    exact one_ne_zero (h1.trans hc0.symm)
  · exact ⟨_, hY₀, (hX.disjoint_iff_ne hY₀).mpr h0⟩

end HyperplanePartitions

/-! ### 5. Grid Intersection Lemmas for Affine Lines, Planes, and Plane Unions -/

section GridIntersections

/-- If no member of a hyperplane partition `X` of `affGeom K r` contains `{x, y}`, then the affine
line `closure {x, y}` meets every `H ∈ X` in a unique point (`ncard = 1`). -/
theorem affGeom_partition_line_inter_ncard {K : Type*} [Field K] {r : ℕ}
    {X : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    {x y : Fin (r - 1) → K} (hnotX : ∀ H ∈ X, ¬ ({x, y} : Set _) ⊆ H)
    {H : Set (Fin (r - 1) → K)} (hH : H ∈ X) : ((affGeom K r).closure {x, y} ∩ H).ncard = 1 := by
  obtain ⟨φ, -, hX_eq, -⟩ := hX.exists_linearFunctional; rw [hX_eq] at hH; obtain ⟨c, rfl⟩ := hH
  have hφ_ne : φ (y - x) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    refine fun h ↦ hnotX {v | φ v = φ x} (by rw [hX_eq]; exact ⟨φ x, rfl⟩) ?_
    rintro z (rfl | rfl) <;> [rfl; exact h]
  let t₀ : K := (c - φ x) * (φ (y - x))⁻¹
  suffices (affGeom K r).closure {x, y} ∩ {v | φ v = c} = {x + t₀ • (y - x)} by
    rw [this, ncard_singleton]
  rw [affGeom_closure_pair_eq]; ext p
  refine ⟨fun ⟨⟨t, ht⟩, hφ⟩ ↦ ?_, fun hp ↦ ⟨⟨t₀, hp.symm⟩, ?_⟩⟩
  · subst ht; change φ (x + t • (y - x)) = c at hφ
    simp only [map_add, map_smul, smul_eq_mul] at hφ
    exact mem_singleton_iff.mpr (congr_arg (fun s ↦ x + s • (y - x))
      (by dsimp [t₀]; rw [← eq_sub_iff_add_eq'.mpr hφ, mul_inv_cancel_right₀ hφ_ne]))
  · rw [mem_singleton_iff.mp hp]; change φ (x + t₀ • (y - x)) = c
    have hsub : φ y - φ x ≠ 0 := by rwa [← map_sub]
    dsimp only [t₀]; simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rw [inv_mul_cancel_right₀ hsub]; ring

/-- **Grid Line Intersection Lemma**: for any two hyperplane partitions `X` and `Y` of
`affGeom K r` and points `x, y` contained in no single hyperplane of `X` or `Y`, the affine line
`closure {x, y}` meets every `H₁ ∈ X` and every `H₂ ∈ Y` in exactly one point. -/
theorem affGeom_grid_line_inter_ncard {K : Type*} [Field K] {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) {x y : Fin (r - 1) → K}
    (hnotX : ∀ H ∈ X, ¬ ({x, y} : Set _) ⊆ H) (hnotY : ∀ H ∈ Y, ¬ ({x, y} : Set _) ⊆ H)
    {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X) (hH₂ : H₂ ∈ Y) :
    ((affGeom K r).closure {x, y} ∩ H₁).ncard = 1 ∧
      ((affGeom K r).closure {x, y} ∩ H₂).ncard = 1 :=
  ⟨affGeom_partition_line_inter_ncard hX hnotX hH₁,
    affGeom_partition_line_inter_ncard hY hnotY hH₂⟩

/-- Cell-membership specialization of `affGeom_grid_line_inter_ncard` when `x ∈ Hx₁ ∩ Hy₁` and
`y ∈ Hx₂ ∩ Hy₂` with `Hx₁ ≠ Hx₂` in `X` and `Hy₁ ≠ Hy₂` in `Y`. -/
theorem affGeom_grid_line_inter_ncard_of_mem_cells {K : Type*} [Field K] {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) {Hx₁ Hx₂ Hy₁ Hy₂ : Set (Fin (r - 1) → K)}
    (hHx₁ : Hx₁ ∈ X) (hHx₂ : Hx₂ ∈ X) (hneX : Hx₁ ≠ Hx₂) (hHy₁ : Hy₁ ∈ Y) (hHy₂ : Hy₂ ∈ Y)
    (hneY : Hy₁ ≠ Hy₂) {x y : Fin (r - 1) → K} (hx : x ∈ Hx₁ ∩ Hy₁) (hy : y ∈ Hx₂ ∩ Hy₂)
    {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X) (hH₂ : H₂ ∈ Y) :
    ((affGeom K r).closure {x, y} ∩ H₁).ncard = 1 ∧
      ((affGeom K r).closure {x, y} ∩ H₂).ncard = 1 :=
  have hnot {Z : Set (Set (Fin (r - 1) → K))} (hZ : IsHyperplanePartition K r Z) {Z₁ Z₂}
      (h1 : Z₁ ∈ Z) (h2 : Z₂ ∈ Z) (hne : Z₁ ≠ Z₂) (hxZ : x ∈ Z₁) (hyZ : y ∈ Z₂) (H : Set _)
      (hH : H ∈ Z) (hsub : ({x, y} : Set _) ⊆ H) : False := hne
    (((hZ.exists_unique_mem x).unique ⟨hH, hsub (mem_insert x _)⟩ ⟨h1, hxZ⟩).symm.trans
      ((hZ.exists_unique_mem y).unique ⟨hH, hsub (mem_insert_of_mem x rfl)⟩ ⟨h2, hyZ⟩))
  affGeom_grid_line_inter_ncard hX hY
    (hnot hX hHx₁ hHx₂ hneX hx.1 hy.1) (hnot hY hHy₁ hHy₂ hneY hx.2 hy.2) hH₁ hH₂

/-- **Grid Plane Intersection Lemma**: for any two disjoint hyperplane partitions `X` and `Y` of
`affGeom K r` and any rank-`3` triple `{x, y, z}` meeting every grid cell `H₁ ∩ H₂` in at most `1`
point and meeting some `Hk ∈ X` in `2` points, the affine plane `closure {x, y, z}` meets every
grid cell `H₁ ∩ H₂` (`H₁ ∈ X`, `H₂ ∈ Y`) in a unique point (`ncard = 1`). -/
theorem affGeom_grid_plane_inter_ncard {K : Type*} [Field K] {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → K))} (hX : IsHyperplanePartition K r X)
    (hY : IsHyperplanePartition K r Y) (hXY : Disjoint X Y) {x y z : Fin (r - 1) → K}
    (hrk : (affGeom K r).rk {x, y, z} = 3)
    (hcell : ∀ H₁ ∈ X, ∀ H₂ ∈ Y, (({x, y, z} : Set _) ∩ (H₁ ∩ H₂)).ncard ≤ 1)
    (hXk : ∃ Hk ∈ X, (Hk ∩ ({x, y, z} : Set _)).ncard = 2)
    {H₁ H₂ : Set (Fin (r - 1) → K)} (hH₁ : H₁ ∈ X) (hH₂ : H₂ ∈ Y) :
    ((affGeom K r).closure {x, y, z} ∩ (H₁ ∩ H₂)).ncard = 1 := by
  obtain ⟨-, φX, φY, hX_eq, -, hY_eq, -, -⟩ := hX.exists_joint_coords hY hXY
  have hT_fin : ({x, y, z} : Set (Fin (r - 1) → K)).Finite :=
    ((finite_singleton z).insert y).insert x
  have hT_card : ({x, y, z} : Set _).ncard = 3 := by
    have := ncard_insert_le x {y, z}; have := ncard_insert_le y ({z} : Set _)
    have := hrk ▸ (affGeom K r).rk_le_ncard hT_fin; rw [ncard_singleton] at *; omega
  obtain ⟨Hk, hHkX, hHk_card⟩ := hXk
  have hpartT : Hk ∩ {x, y, z} ∪ {x, y, z} \ Hk = {x, y, z} := by
    rw [inter_comm, inter_union_sdiff]
  have hsdiff_card : (({x, y, z} : Set _) \ Hk).ncard = 1 := by
    have hdisj : Disjoint (Hk ∩ ({x, y, z} : Set _)) (({x, y, z} : Set _) \ Hk) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    have hadd := ncard_union_eq hdisj (hT_fin.inter_of_right Hk) hT_fin.sdiff
    rw [hpartT, hT_card, hHk_card] at hadd; omega
  obtain ⟨a, b, hab, hAB⟩ := ncard_eq_two.mp hHk_card
  obtain ⟨c, hC⟩ := ncard_eq_one.mp hsdiff_card
  have hT_eq : ({x, y, z} : Set _) = {a, b, c} := by
    rw [← hpartT, hAB, hC]; ext p; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have ha : a ∈ Hk ∩ {x, y, z} := hAB ▸ mem_insert a _
  have hb : b ∈ Hk ∩ {x, y, z} := hAB ▸ mem_insert_of_mem a rfl
  have hc : c ∈ ({x, y, z} : Set _) \ Hk := hC ▸ rfl
  have hHk_fib := hHkX; rw [hX_eq] at hHk_fib; obtain ⟨α₀, rfl⟩ := hHk_fib
  have hφX_ba : φX (b - a) = 0 := by
    rw [map_sub, show φX a = α₀ from ha.1, show φX b = α₀ from hb.1, sub_self]
  have hφX_ca : φX (c - a) ≠ 0 := by
    rw [map_sub, show φX a = α₀ from ha.1]; exact sub_ne_zero.mpr hc.2
  have hφY_ba : φY (b - a) ≠ 0 := by
    rw [map_sub, sub_ne_zero]; intro hEq
    have hsub2 : ({a, b} : Set _) ⊆
        ({x, y, z} : Set _) ∩ ({v | φX v = α₀} ∩ {v | φY v = φY b}) := by
      rintro p (rfl | rfl) <;> [exact ⟨ha.2, ha.1, hEq.symm⟩; exact ⟨hb.2, hb.1, rfl⟩]
    have hle1 := hcell {v | φX v = α₀} hHkX {v | φY v = φY b} (hY_eq ▸ ⟨φY b, rfl⟩)
    have h2le := ncard_le_ncard hsub2 (hT_fin.inter_of_left _); rw [ncard_pair hab] at h2le; omega
  rw [hX_eq] at hH₁; obtain ⟨α, rfl⟩ := hH₁; rw [hY_eq] at hH₂; obtain ⟨β, rfl⟩ := hH₂
  let t₀ : K := (α - φX a) * (φX (c - a))⁻¹
  let s₀ : K := (β - φY a - t₀ * φY (c - a)) * (φY (b - a))⁻¹
  let p₀ : Fin (r - 1) → K := a + s₀ • (b - a) + t₀ • (c - a)
  suffices (affGeom K r).closure {x, y, z} ∩ ({v | φX v = α} ∩ {v | φY v = β}) = {p₀} by
    rw [this, ncard_singleton]
  rw [hT_eq, affGeom_closure_triple_eq]; ext p
  refine ⟨fun ⟨⟨⟨s, t⟩, hp⟩, hα, hβ⟩ ↦ ?_, fun hp ↦ ⟨⟨(s₀, t₀), hp.symm⟩, ?_, ?_⟩⟩
  · subst hp; change φX (a + s • (b - a) + t • (c - a)) = α at hα
    change φY (a + s • (b - a) + t • (c - a)) = β at hβ
    simp only [map_add, map_smul, smul_eq_mul, hφX_ba, mul_zero, add_zero] at hα
    obtain rfl : t = t₀ := by
      dsimp [t₀]; rw [← eq_sub_iff_add_eq'.mpr hα, mul_inv_cancel_right₀ hφX_ca]
    simp only [map_add, map_smul, smul_eq_mul] at hβ
    have hs : s * φY (b - a) = β - φY a - t₀ * φY (c - a) := by linear_combination hβ
    exact mem_singleton_iff.mpr (by
      rw [show s = s₀ from by dsimp [s₀]; rw [← hs, mul_inv_cancel_right₀ hφY_ba]])
  · rw [mem_singleton_iff.mp hp]; change φX p₀ = α
    have hsub : φX c - φX a ≠ 0 := by rwa [← map_sub]
    dsimp only [p₀, t₀]; simp only [map_add, map_smul, smul_eq_mul, hφX_ba, mul_zero, add_zero]
    rw [map_sub, inv_mul_cancel_right₀ hsub]; ring
  · rw [mem_singleton_iff.mp hp]; change φY p₀ = β
    have hsub : φY b - φY a ≠ 0 := by rwa [← map_sub]
    dsimp only [p₀, s₀]
    simp only [map_add, map_smul, smul_eq_mul, map_sub]; rw [inv_mul_cancel_right₀ hsub]; ring

private lemma binary_grid_plane_pair_sum {r : ℕ} {C₀ : Set (Fin (r - 1) → ZMod 2)}
    {y z a b : Fin (r - 1) → ZMod 2} (hy : y ∈ C₀) (hz : z ∈ C₀) (ha : a ∉ C₀) (hb : b ∉ C₀)
    (hfl : (affGeom (ZMod 2) r).IsFlat {a, b, y, z})
    (hrk : (affGeom (ZMod 2) r).rk {a, b, y, z} = 3) : y ≠ z ∧ b = y + z + a := by
  have h4 : ({a, b, y, z} : Set (Fin (r - 1) → ZMod 2)).ncard = 4 := by
    obtain ⟨S, hS⟩ := affGeomMatroid_isFlat_iff.mp hfl
    have hSne : (S : Set (Fin (r - 1) → ZMod 2)).Nonempty :=
      hS.symm ▸ affGeom_rk_pos_iff_nonempty.mp (by omega)
    have hrkS : (affGeom (ZMod 2) r).rk (S : Set _) = Module.finrank (ZMod 2) S.direction + 1 :=
      affGeomMatroid_rk_affineSubspace hSne
    rw [← hS, affGeomMatroid_ncard_affineSubspace hSne, ZMod.card 2,
      show Module.finrank (ZMod 2) S.direction = 2 by rw [hS] at hrkS; omega]; norm_num
  have hyz : y ≠ z := fun h ↦ by
    subst h; have := ncard_insert_le a {b, y}; have := ncard_insert_le b ({y} : Set _)
    rw [pair_eq_singleton] at h4; rw [ncard_singleton] at *; omega
  have hab : a ≠ b := fun h ↦ by
    subst h; have := ncard_insert_le a {y, z}; have := ncard_insert_le y ({z} : Set _)
    rw [show ({a, a, y, z} : Set _) = {a, y, z} by ext; simp, ncard_singleton] at *; omega
  obtain ⟨hcl3, -, hnc4⟩ := affGeom_binary_plane_eq_four hyz (fun h : y = a ↦ ha (h ▸ hy))
    (fun h : z = a ↦ ha (h ▸ hz))
  have hsub3 : ({y, z, a} : Set _) ⊆ {a, b, y, z} := fun p hp ↦ by
    simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢; tauto
  have hEq4 := eq_of_subset_of_ncard_le
    (hcl3 ▸ hfl.closure ▸ (affGeom (ZMod 2) r).closure_subset_closure hsub3) (by omega)
  rcases (hEq4.symm ▸ mem_insert_of_mem a (mem_insert b _) :
    b ∈ ({y, z, a, y + z + a} : Set (Fin (r - 1) → ZMod 2))) with rfl | rfl | rfl | hsum
  exacts [(hb hy).elim, (hb hz).elim, (hab rfl).elim, ⟨hyz, hsum⟩]
private lemma binary_prod_linear_comb_inj {v₁ v₂ q₀ : ZMod 2 × ZMod 2}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv12 : v₁ ≠ v₂) :
    Function.Injective (fun c : ZMod 2 × ZMod 2 ↦ q₀ + c.1 • v₁ + c.2 • v₂) := by
  rintro ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ hEq
  have hsub : (c₁ - d₁) • v₁ + (c₂ - d₂) • v₂ = 0 := by
    dsimp only at hEq
    rw [sub_smul, sub_smul, show c₁ • v₁ - d₁ • v₁ + (c₂ • v₂ - d₂ • v₂) =
      (q₀ + c₁ • v₁ + c₂ • v₂) - (q₀ + d₁ • v₁ + d₂ • v₂) by abel, hEq, sub_self]
  rcases zmod2_eq_zero_or_one (c₁ - d₁) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c₂ - d₂) with h2 | h2
  · exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  · exact (hv₂ (by simpa [h1, h2] using hsub)).elim
  · exact (hv₁ (by simpa [h1, h2] using hsub)).elim
  · exact (hv12 (zmod2_prod_eq_of_add_eq_zero (by simpa [h1, h2] using hsub))).elim

/-- **General Three-Cell Binary Two-Plane Union Lemma**: for disjoint hyperplane partitions `X`
and `Y` of `affGeom (ZMod 2) r` and any three pairwise distinct grid cells `C₀, C₁, C₂`, if
`P₁ = {w, x, y, z}` and `P₂ = {e, f, y, z}` are rank-`3` flats of `affGeom (ZMod 2) r` with
`y, z ∈ C₀`, `w, x ∈ C₁`, and `e, f ∈ C₂`, then `closure (P₁ ∪ P₂)` is an `8`-element rank-`4`
affine flat meeting every grid cell `H₁ ∩ H₂` (`H₁ ∈ X`, `H₂ ∈ Y`) in `2` points. -/
theorem affGeom_binary_grid_two_planes_three_cells {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → ZMod 2))}
    (hX : IsHyperplanePartition (ZMod 2) r X) (hY : IsHyperplanePartition (ZMod 2) r Y)
    (hXY : Disjoint X Y) {C₀ C₁ C₂ : Set (Fin (r - 1) → ZMod 2)}
    (hC₀ : ∃ H₁ ∈ X, ∃ H₂ ∈ Y, C₀ = H₁ ∩ H₂) (hC₁ : ∃ H₁ ∈ X, ∃ H₂ ∈ Y, C₁ = H₁ ∩ H₂)
    (hC₂ : ∃ H₁ ∈ X, ∃ H₂ ∈ Y, C₂ = H₁ ∩ H₂)
    (hne01 : C₀ ≠ C₁) (hne02 : C₀ ≠ C₂) (hne12 : C₁ ≠ C₂) {w x y z e f : Fin (r - 1) → ZMod 2}
    (hy : y ∈ C₀) (hz : z ∈ C₀) (hw : w ∈ C₁) (hx : x ∈ C₁) (he : e ∈ C₂) (hf : f ∈ C₂)
    (hP₁ : (affGeom (ZMod 2) r).IsFlat {w, x, y, z})
    (hrkP₁ : (affGeom (ZMod 2) r).rk {w, x, y, z} = 3)
    (hP₂ : (affGeom (ZMod 2) r).IsFlat {e, f, y, z})
    (hrkP₂ : (affGeom (ZMod 2) r).rk {e, f, y, z} = 3) :
    (affGeom (ZMod 2) r).IsFlat ((affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z})) ∧
      (affGeom (ZMod 2) r).rk ((affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z})) = 4 ∧
      ((affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z})).ncard = 8 ∧
      ∀ H₁ ∈ X, ∀ H₂ ∈ Y,
        ((affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z}) ∩ (H₁ ∩ H₂)).ncard = 2 := by
  obtain ⟨-, φX, φY, hX_eq, -, hY_eq, -, -⟩ := hX.exists_joint_coords hY hXY
  let π := LinearMap.prod φX φY
  have hcell_fib {C : Set _} (hC : ∃ H₁ ∈ X, ∃ H₂ ∈ Y, C = H₁ ∩ H₂) :
      ∃ q : ZMod 2 × ZMod 2, C = {v | π v = q} := by
    obtain ⟨H₁, h1, H₂, h2, rfl⟩ := hC; rw [hX_eq] at h1; rw [hY_eq] at h2
    obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
    exact ⟨(a, b), ext fun v ↦
      ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩⟩⟩
  obtain ⟨q₀, hC₀_eq⟩ := hcell_fib hC₀; obtain ⟨q₁, hC₁_eq⟩ := hcell_fib hC₁
  obtain ⟨q₂, hC₂_eq⟩ := hcell_fib hC₂
  have hπ_mem {C : Set _} {q} (hC : C = {v | π v = q}) {u} (hu : u ∈ C) : π u = q := by
    rw [hC] at hu; exact hu
  have hq01 : q₀ ≠ q₁ := fun h ↦ hne01 (hC₀_eq.trans (h ▸ hC₁_eq.symm))
  have hq02 : q₀ ≠ q₂ := fun h ↦ hne02 (hC₀_eq.trans (h ▸ hC₂_eq.symm))
  have hq12 : q₁ ≠ q₂ := fun h ↦ hne12 (hC₁_eq.trans (h ▸ hC₂_eq.symm))
  obtain ⟨hyz, hx_eq⟩ := binary_grid_plane_pair_sum hy hz
    (fun h ↦ hq01 ((hπ_mem hC₀_eq h).symm.trans (hπ_mem hC₁_eq hw)))
    (fun h ↦ hq01 ((hπ_mem hC₀_eq h).symm.trans (hπ_mem hC₁_eq hx))) hP₁ hrkP₁
  obtain ⟨-, hf_eq⟩ := binary_grid_plane_pair_sum hy hz
    (fun h ↦ hq02 ((hπ_mem hC₀_eq h).symm.trans (hπ_mem hC₂_eq he)))
    (fun h ↦ hq02 ((hπ_mem hC₀_eq h).symm.trans (hπ_mem hC₂_eq hf))) hP₂ hrkP₂
  let v₀ := z - y; let v₁ := w - y; let v₂ := e - y
  let Φ : ZMod 2 × ZMod 2 × ZMod 2 → Fin (r - 1) → ZMod 2 :=
    fun c ↦ y + c.1 • v₀ + c.2.1 • v₁ + c.2.2 • v₂
  let S := AffineSubspace.mk' y (Submodule.span (ZMod 2) {v₀, v₁, v₂})
  have hS_range : (S : Set _) = Set.range Φ := by
    ext p; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_insert]
    refine ⟨fun ⟨c₀, _, hz', hp⟩ ↦ ?_, fun ⟨⟨c₀, c₁, c₂⟩, hp⟩ ↦
      ⟨c₀, c₁ • v₁ + c₂ • v₂, Submodule.mem_span_pair.mpr ⟨c₁, c₂, rfl⟩,
        by subst hp; dsimp [Φ]; abel⟩⟩
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hz'
    exact ⟨(c₀, c₁, c₂), by dsimp [Φ]; rw [eq_add_of_sub_eq hp]; abel⟩
  have hmem {u} (hu : u ∈ ({w, x, y, z} : Set _) ∪ {e, f, y, z}) := subset_affineSpan (ZMod 2) _ hu
  have hyW := hmem (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hcl_eq : (affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z}) = (S : Set _) :=
    affGeom_affineSpan_mk_eq (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      (fun u hu ↦ hS_range ▸ by
        rcases hu with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
        exacts [⟨(0, 1, 0), by simp [Φ, v₁]⟩,
          ⟨(1, 1, 0), by simpa only [Φ, one_smul, v₀, v₁, hx_eq, zero_smul, add_zero] using
            zmod2_add_sub_add_sub y z w⟩, ⟨(0, 0, 0), by simp [Φ]⟩, ⟨(1, 0, 0), by simp [Φ, v₀]⟩,
          ⟨(0, 0, 1), by simp [Φ, v₂]⟩,
          ⟨(1, 0, 1), by simpa only [Φ, one_smul, v₀, v₂, hf_eq, zero_smul, add_zero] using
            zmod2_add_sub_add_sub y z e⟩, ⟨(0, 0, 0), by simp [Φ]⟩, ⟨(1, 0, 0), by simp [Φ, v₀]⟩])
      (Submodule.span_le.mpr (insert_subset
        (AffineSubspace.vsub_mem_direction (hmem (Or.inl (Or.inr (Or.inr (Or.inr rfl))))) hyW)
        (insert_subset (AffineSubspace.vsub_mem_direction (hmem (Or.inl (Or.inl rfl))) hyW)
          (singleton_subset_iff.mpr
            (AffineSubspace.vsub_mem_direction (hmem (Or.inr (Or.inl rfl))) hyW)))))
  have hπy := hπ_mem hC₀_eq hy; have hπv₀ : π v₀ = 0 := by simp [v₀, map_sub, hπ_mem hC₀_eq hz, hπy]
  have hψ_inj := binary_prod_linear_comb_inj (q₀ := q₀)
    (show π v₁ ≠ 0 by
      dsimp only [v₁]; rw [map_sub, hπ_mem hC₁_eq hw, hπy, sub_ne_zero]; exact hq01.symm)
    (show π v₂ ≠ 0 by
      dsimp only [v₂]; rw [map_sub, hπ_mem hC₂_eq he, hπy, sub_ne_zero]; exact hq02.symm)
    (show π v₁ ≠ π v₂ by
      dsimp only [v₁, v₂]; rw [map_sub, map_sub, hπ_mem hC₁_eq hw, hπ_mem hC₂_eq he, hπy]
      exact fun h ↦ hq12 (sub_left_inj.mp h))
  have hπΦ (c : ZMod 2 × ZMod 2 × ZMod 2) : π (Φ c) = q₀ + c.2.1 • π v₁ + c.2.2 • π v₂ := by
    simp [Φ, map_add, map_smul, hπy, hπv₀]
  have hΦ_inj : Function.Injective Φ := fun ⟨c₀, c₁, c₂⟩ ⟨d₀, d₁, d₂⟩ hEq ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq c₁ c₂ d₁ d₂ ▸
      hψ_inj ((hπΦ _).symm.trans (congr_arg π hEq |>.trans (hπΦ _)))
    have hc0 : (c₀ - d₀) • v₀ = 0 := by
      dsimp [Φ] at hEq; rw [sub_smul, show c₀ • v₀ - d₀ • v₀ =
        (y + c₀ • v₀ + c₁ • v₁ + c₂ • v₂) - (y + d₀ • v₀ + c₁ • v₁ + c₂ • v₂) by abel,
        hEq, sub_self]
    exact Prod.ext
      (sub_eq_zero.mp ((smul_eq_zero.mp hc0).resolve_right (sub_ne_zero.mpr hyz.symm))) rfl
  have hnc8 : ((affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z})).ncard = 8 := by
    rw [hcl_eq, hS_range, Set.ncard_range_of_injective hΦ_inj, Nat.card_eq_fintype_card]; decide
  have hSne : (S : Set _).Nonempty := ⟨y, AffineSubspace.self_mem_mk' y _⟩
  have hScard := affGeomMatroid_ncard_affineSubspace hSne
  rw [ZMod.card 2, ← hcl_eq, hnc8] at hScard
  have hdim3 : Module.finrank (ZMod 2) S.direction = 3 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hScard.symm)
  refine ⟨(affGeom (ZMod 2) r).isFlat_closure _,
    by rw [hcl_eq, affGeom_def, affGeomMatroid_rk_affineSubspace hSne, hdim3], hnc8,
    fun H₁ hH₁ H₂ hH₂ ↦ ?_⟩
  obtain ⟨q, hcell_q⟩ := hcell_fib ⟨H₁, hH₁, H₂, hH₂, rfl⟩
  obtain ⟨⟨c₁, c₂⟩, hc12⟩ := (Finite.injective_iff_bijective.mp hψ_inj).2 q
  rw [show (affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z}) ∩ (H₁ ∩ H₂) =
      {Φ (0, c₁, c₂), Φ (1, c₁, c₂)} by
    rw [hcl_eq, hS_range, hcell_q]; ext p
    refine ⟨fun ⟨⟨⟨c₀, c₁', c₂'⟩, hp⟩, hπp⟩ ↦ ?_, fun hp ↦ ?_⟩
    · subst hp; change π (Φ (c₀, c₁', c₂')) = q at hπp; rw [hπΦ] at hπp
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq c₁' c₂' c₁ c₂ ▸ hψ_inj (hπp.trans hc12.symm)
      rcases zmod2_eq_zero_or_one c₀ with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> exact ⟨⟨_, rfl⟩, (hπΦ _).trans hc12⟩,
    ncard_pair fun hEq ↦ zero_ne_one (congr_arg Prod.fst (hΦ_inj hEq))]

/-- **Binary Two-Plane Union Grid Intersection Lemma**: for disjoint hyperplane partitions
`X` (`X₁ ≠ X₂ ∈ X`) and `Y` (`Y₁ ≠ Y₂ ∈ Y`) of `affGeom (ZMod 2) r`, if `P₁ = {w, x, y, z}` is a
rank-`3` flat with `w, x ∈ X₁ ∩ Y₂` and `y, z ∈ X₂ ∩ Y₁`, and `P₂ = {e, f, y, z}` is a rank-`3`
flat with `e, f ∈ X₂ ∩ Y₂`, then `closure (P₁ ∪ P₂)` is a rank-`4` affine flat meeting every grid
cell `H₁ ∩ H₂` (`H₁ ∈ X`, `H₂ ∈ Y`) in `2` points. -/
theorem affGeom_binary_grid_two_planes_rk_four_inter_ncard {r : ℕ}
    {X Y : Set (Set (Fin (r - 1) → ZMod 2))}
    (hX : IsHyperplanePartition (ZMod 2) r X) (hY : IsHyperplanePartition (ZMod 2) r Y)
    (hXY : Disjoint X Y) {X₁ X₂ Y₁ Y₂ : Set (Fin (r - 1) → ZMod 2)}
    (hX₁ : X₁ ∈ X) (hX₂ : X₂ ∈ X) (hneX : X₁ ≠ X₂) (hY₁ : Y₁ ∈ Y) (hY₂ : Y₂ ∈ Y) (hneY : Y₁ ≠ Y₂)
    {w x y z e f : Fin (r - 1) → ZMod 2} (hw : w ∈ X₁ ∩ Y₂) (hx : x ∈ X₁ ∩ Y₂)
    (hy : y ∈ X₂ ∩ Y₁) (hz : z ∈ X₂ ∩ Y₁) (he : e ∈ X₂ ∩ Y₂) (hf : f ∈ X₂ ∩ Y₂)
    (hP₁ : (affGeom (ZMod 2) r).IsFlat {w, x, y, z})
    (hrkP₁ : (affGeom (ZMod 2) r).rk {w, x, y, z} = 3)
    (hP₂ : (affGeom (ZMod 2) r).IsFlat {e, f, y, z})
    (hrkP₂ : (affGeom (ZMod 2) r).rk {e, f, y, z} = 3) :
    (affGeom (ZMod 2) r).IsFlat ((affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z})) ∧
      (affGeom (ZMod 2) r).rk ((affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z})) = 4 ∧
      ∀ H₁ ∈ X, ∀ H₂ ∈ Y,
        ((affGeom (ZMod 2) r).closure ({w, x, y, z} ∪ {e, f, y, z}) ∩ (H₁ ∩ H₂)).ncard = 2 := by
  obtain ⟨hfl, hrk, -, hcell⟩ := affGeom_binary_grid_two_planes_three_cells hX hY hXY
    ⟨X₂, hX₂, Y₁, hY₁, rfl⟩ ⟨X₁, hX₁, Y₂, hY₂, rfl⟩ ⟨X₂, hX₂, Y₂, hY₂, rfl⟩
    (fun h ↦ disjoint_left.mp (hX.disjoint_of_ne hX₂ hX₁ hneX.symm) hy.1 (h ▸ hy).1)
    (fun h ↦ disjoint_left.mp (hY.disjoint_of_ne hY₁ hY₂ hneY) hy.2 (h ▸ hy).2)
    (fun h ↦ disjoint_left.mp (hX.disjoint_of_ne hX₁ hX₂ hneX) hw.1 (h ▸ hw).1)
    hy hz hw hx he hf hP₁ hrkP₁ hP₂ hrkP₂
  exact ⟨hfl, hrk, hcell⟩

end GridIntersections

end Papers.arxiv_2307_02423
