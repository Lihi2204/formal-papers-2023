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

public import PaperLib.Combinatorics.Matroid.InducedMinor
public import Papers.arxiv_2307_02423.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Preliminary Results for Affine Targets (arXiv:2307.02423)

This module formalizes Section 4.1 (`main.tex`, lines 246–322) of
Matthew Mizell and James Oxley (`arXiv:2307.02423`) under standard Lean axioms.

## Main declarations

- **Affine well-definedness and induced-restriction closure**:
  `Papers.«arxiv-2307.02423».affGeomRestrictIso`,
  `Papers.«arxiv-2307.02423».affTarget_isIso_of_rk_eq`,
  `Papers.«arxiv-2307.02423».IsFlatTarget.aff_inter_flat`,
  `Papers.«arxiv-2307.02423».affTarget_closed_under_inducedRestriction`,
  `Papers.«arxiv-2307.02423».IsFlatTarget.of_monochromatic_sdiff`.
- **Affine hyperplane partitions, intersections, and binary equal-size rank equality**:
  `Papers.«arxiv-2307.02423».affGeom_partition_hyperplanes`,
  `Papers.«arxiv-2307.02423».affGeom_hyperplane_inter_rk`,
  `Papers.«arxiv-2307.02423».affGeom_binary_compl_isHyperplane`,
  `Papers.«arxiv-2307.02423».affGeom_hyperplane_ncard`,
  `Papers.«arxiv-2307.02423».affGeom_binary_rk_eq_of_ncard_eq`.
- **Binary and $q$-ary affine target rank dichotomies**:
  `Papers.«arxiv-2307.02423».affGeom_closure_sdiff_eq_of_ssubset`,
  `Papers.«arxiv-2307.02423».affTarget_exists_hyperplane_subset_of_rk_eq`,
  `Papers.«arxiv-2307.02423».binaryAffTarget_rank_dichotomy`,
  `Papers.«arxiv-2307.02423».qaryAffTarget_fullRank_dichotomy`.
- **Projective hyperplane deletion and standard projective targets**:
  `Papers.«arxiv-2307.02423».projDeleteHyperplaneIsoAffGeomStd`,
  `Papers.«arxiv-2307.02423».projTarget_sdiff_hyperplane_isAffTarget`,
  `Papers.«arxiv-2307.02423».standardProjectiveTarget`,
  `Papers.«arxiv-2307.02423».standardProjectiveTarget_isFlatTarget`,
  `Papers.«arxiv-2307.02423».standardProjectiveTarget_sdiff_iso`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02423`), lines 246–322:
lines 251–257 (`affTarget_isIso_of_rk_eq`), 263–268 (`affTarget_closed_under_inducedRestriction`),
270–286 (`\label{affinepartition}`, `\label{affinehyperplaneint}`, `\label{new}`), 288–305
(`\label{BinaryAffineRank}`, `\label{affinefullrank}`), and 310–321 (`\label{standardtarget}`).

-/

public section

namespace Papers.arxiv_2307_02423

open Set Function Matroid
open scoped LinearAlgebra.Projectivization

/-! ### 1. Isomorphism Transport, Monochromatic Shells, and Hyperplane Supersets -/

section Helpers

private lemma iso_image_nestedUnion {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (F : ℕ → Set α) (k : ℕ) :
    e.image (nestedUnion F k) = nestedUnion (fun i ↦ e.image (F i)) k := by
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [Iso.image_def] at hy; rcases hy with ⟨_, ⟨⟨a, haE⟩, haU, rfl⟩, rfl⟩
    obtain ⟨i, hi, he, hx⟩ := mem_nestedUnion_iff.mp haU
    exact mem_nestedUnion_iff.mpr ⟨i, hi, he, by
      rw [← e.image_sdiff, Iso.image_def]; exact ⟨_, ⟨⟨a, haE⟩, hx, rfl⟩, rfl⟩⟩
  · obtain ⟨i, hi, he, hyi⟩ := mem_nestedUnion_iff.mp hy
    rw [← e.image_sdiff, Iso.image_def] at hyi; rcases hyi with ⟨_, ⟨⟨a, haE⟩, hx, rfl⟩, rfl⟩
    rw [Iso.image_def]; exact ⟨_, ⟨⟨a, haE⟩, mem_nestedUnion_iff.mpr ⟨i, hi, he, hx⟩, rfl⟩, rfl⟩

private lemma iso_isNestedFlatSeq_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {F : ℕ → Set α} {k : ℕ} (hF : IsNestedFlatSeq M F k) :
    IsNestedFlatSeq N (fun i ↦ e.image (F i)) k :=
  isNestedFlatSeq_iff.mpr ⟨by simp [hF.zero_eq], by simp [hF.last_eq],
    fun _ _ hij hjk ↦ e.image_mono (hF.mono hij hjk),
    fun _ hi ↦ (e.isFlat_image_iff (hF.subset_ground hi)).mpr (hF.isFlat hi)⟩

private lemma iso_isCanonicalNestedFlatSeq_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {F : ℕ → Set α} {k : ℕ} (hF : IsCanonicalNestedFlatSeq M F k) :
    IsCanonicalNestedFlatSeq N (fun i ↦ e.image (F i)) k :=
  isCanonicalNestedFlatSeq_iff.mpr ⟨iso_isNestedFlatSeq_image e hF.isNestedFlatSeq,
    fun _ _ hi hij hjk hEq ↦ hF.ne_of_lt hi hij hjk <| by
      rw [← e.symm_image_image (hF.isNestedFlatSeq.subset_ground (hij.le.trans hjk)), hEq,
        e.symm_image_image (hF.isNestedFlatSeq.subset_ground hjk)]⟩

private lemma iso_isFlatTarget_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {G : Set α} (hG : IsFlatTarget M G) : IsFlatTarget N (e.image G) :=
  let ⟨k, F, hF, hU⟩ := isFlatTarget_iff.mp hG
  isFlatTarget_iff.mpr ⟨k, _, iso_isNestedFlatSeq_image e hF, hU ▸ iso_image_nestedUnion e F k⟩

private lemma iso_twoColoring_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {G R : Set α} (hc : TwoColoring M G R) :
    TwoColoring N (e.image G) (e.image R) :=
  twoColoring_iff.mpr ⟨by rw [← e.image_union, hc.union_eq, e.image_ground],
    by rw [Set.disjoint_iff_inter_eq_empty, ← e.image_inter, hc.disjoint.inter_eq, e.image_empty]⟩

private lemma iso_isHyperplane_image_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    [RankFinite M] [RankFinite N] (e : M.Iso N) {H : Set α} (hH : H ⊆ M.E) :
    N.IsHyperplane (e.image H) ↔ M.IsHyperplane H := by
  rw [isHyperplane_iff_rk_add_one_eq_rank, isHyperplane_iff_rk_add_one_eq_rank,
    e.isFlat_image_iff hH, e.rk_image hH, e.rank_eq]

private lemma restrict_isFlat_iff_of_isFlat {α : Type*} {M : Matroid α} {F Y : Set α}
    (hF : M.IsFlat F) (hYF : Y ⊆ F) : (M ↾ F).IsFlat Y ↔ M.IsFlat Y :=
  ⟨hF.of_isFlat_restrict, fun hY ↦ by
    simpa [inter_eq_self_of_subset_right hYF] using hY.restrict_inter hF.subset_ground⟩

private lemma eq_of_isFlat_subset_of_rk_eq {α : Type*} {M : Matroid α} [RankFinite M]
    {A B : Set α} (hA : M.IsFlat A) (hAB : A ⊆ B) (hBE : B ⊆ M.E) (hrk : M.rk B = M.rk A) :
    B = A :=
  Subset.antisymm (fun x hxB ↦ hA.closure ▸
    (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) (hBE hxB)).mpr <|
      le_antisymm (hrk ▸ M.rk_mono (insert_subset hxB hAB)) (M.rk_mono (subset_insert x A))) hAB

private lemma rk_lt_rank_of_isFlat_ssubset {α : Type*} {M : Matroid α} [RankFinite M]
    {F : Set α} (hF : M.IsFlat F) (hss : F ⊂ M.E) : M.rk F < M.rank :=
  lt_of_le_of_ne (M.rk_le_rank F) fun hrk ↦ hss.ne <|
    (eq_of_isFlat_subset_of_rk_eq hF hss.subset Subset.rfl (M.rk_ground.trans hrk.symm)).symm

private lemma exists_hyperplane_superset_of_rk_lt_rank {α : Type*} {M : Matroid α} [RankFinite M]
    {X : Set α} (hX : X ⊆ M.E) (hrk : M.rk X < M.rank) : ∃ H, M.IsHyperplane H ∧ X ⊆ H := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X; obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  have hIB_lt : I.ncard < B.ncard := by rwa [← hI.rk_eq_ncard, hB.ncard_eq_rank]
  obtain ⟨e, heB, heI⟩ := exists_of_ssubset
    (hIB.ssubset_of_ne fun hEq ↦ hIB_lt.ne (congr_arg Set.ncard hEq))
  refine ⟨M.closure (B \ {e}), isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨M.isFlat_closure _, ?_⟩,
    (M.subset_closure X hX).trans <| hI.closure_eq_closure.symm.subset.trans
      (M.closure_subset_closure (subset_sdiff_singleton hIB heI))⟩
  rw [M.rk_closure_eq, (hB.indep.subset sdiff_subset).rk_eq_ncard,
    ncard_sdiff_singleton_of_mem heB, hB.ncard_eq_rank]
  have : 1 ≤ M.rank := by rw [← hB.ncard_eq_rank]; omega
  omega

/-- A subset of `affGeom K r` has positive rank if and only if it is nonempty. -/
theorem affGeom_rk_pos_iff_nonempty {K : Type*} [DivisionRing K] {r : ℕ}
    {X : Set (Fin (r - 1) → K)} : 0 < (affGeom K r).rk X ↔ X.Nonempty := by
  refine ⟨fun h ↦ nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at h, fun ⟨p, hp⟩ ↦ ?_⟩
  have h1 : 1 ≤ (affGeom K r).rk X := by
    calc 1 = ({p} : Set (Fin (r - 1) → K)).ncard := (ncard_singleton p).symm
      _ = (affGeom K r).rk {p} :=
        ((affGeom K r).indep_of_encard_le_two (subset_univ _) (by simp)).rk_eq_ncard.symm
      _ ≤ (affGeom K r).rk X := (affGeom K r).rk_mono (singleton_subset_iff.mpr hp)
  omega

private lemma append_nestedFlatSeq {α : Type*} {M : Matroid α} {A B : Set α}
    (hA : M.IsFlat A) (hB : M.IsFlat B) (hAB : A ⊆ B)
    {Y : ℕ → Set α} {n : ℕ} (hY : IsNestedFlatSeq (M ↾ A) Y n) :
    IsNestedFlatSeq (M ↾ B) (fun i ↦ if i ≤ n then Y i else B) (n + 1) ∧
      nestedUnion (fun i ↦ if i ≤ n then Y i else B) (n + 1) =
        if Even n then nestedUnion Y n ∪ (B \ A) else nestedUnion Y n := by
  have hY_sub (i : ℕ) (hi : i ≤ n) : Y i ⊆ B :=
    (hY.subset_ground hi).trans (restrict_ground_eq.subset.trans hAB)
  refine ⟨isNestedFlatSeq_iff.mpr ⟨by simp [hY.zero_eq], by simp, fun i j hij _ ↦ by
    split_ifs <;> [exact hY.mono hij ‹_›; exact hY_sub i ‹_›; omega; exact Subset.rfl],
    fun i _ ↦ ?_⟩, ?_⟩
  · split_ifs with hin
    · exact (restrict_isFlat_iff_of_isFlat hB (hY_sub i hin)).mpr
        (hA.of_isFlat_restrict (hY.isFlat hin))
    · exact restrict_ground_eq (M := M) (R := B) ▸ (M ↾ B).ground_isFlat
  · have hUn : nestedUnion (fun i ↦ if i ≤ n then Y i else B) n = nestedUnion Y n := by
      ext x; simp only [mem_nestedUnion_iff]
      exact ⟨fun ⟨i, hi, he, hx⟩ ↦ ⟨i, hi, he, by simpa [show i ≤ n by omega, hi] using hx⟩,
        fun ⟨i, hi, he, hx⟩ ↦ ⟨i, hi, he, by simpa [show i ≤ n by omega, hi] using hx⟩⟩
    rw [nestedUnion_succ, hUn]
    by_cases hn : Even n <;> simp [hn, hY.last_eq.trans restrict_ground_eq]

/-- Extending `IsFlatTarget (M ↾ A) (G ∩ A)` across a monochromatic shell `B \ A`. -/
theorem IsFlatTarget.of_monochromatic_sdiff {α : Type*} {M : Matroid α} {G R A B : Set α}
    (hc : TwoColoring M G R) (hA : M.IsFlat A) (hB : M.IsFlat B) (hAB : A ⊆ B)
    (hGA : IsFlatTarget (M ↾ A) (G ∩ A)) (hmono : IsMonochromatic G R (B \ A)) :
    IsFlatTarget (M ↾ B) (G ∩ B) := by
  classical
  obtain ⟨n, Y, hY, hGY⟩ := isFlatTarget_iff.mp hGA
  obtain ⟨hY', hU'⟩ := append_nestedFlatSeq hA hA Subset.rfl hY
  rw [sdiff_self, union_empty, ite_self] at hU'
  rcases isMonochromatic_iff.mp hmono with hBG | hBR
  · have hGB : G ∩ B = (G ∩ A) ∪ (B \ A) := by
      ext x; simp only [mem_inter_iff, mem_union, mem_sdiff]
      exact ⟨fun ⟨hxG, hxB⟩ ↦ if hxA : x ∈ A then Or.inl ⟨hxG, hxA⟩ else Or.inr ⟨hxB, hxA⟩,
        fun h ↦ h.elim (fun ⟨hxG, hxA⟩ ↦ ⟨hxG, hAB hxA⟩) (fun hxBA ↦ ⟨hBG hxBA, hxBA.1⟩)⟩
    by_cases hn : Even n
    · obtain ⟨hseq, hU⟩ := append_nestedFlatSeq hA hB hAB hY
      exact isFlatTarget_iff.mpr ⟨n + 1, _, hseq, by simp [hU, hn, ← hGY, hGB]⟩
    · have hn1 : Even (n + 1) := let ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hn; ⟨r + 1, by omega⟩
      obtain ⟨hseq, hU⟩ := append_nestedFlatSeq hA hB hAB hY'
      exact isFlatTarget_iff.mpr ⟨n + 2, _, hseq, by simp [hU, hn1, hU', ← hGY, hGB]⟩
  · have hGB : G ∩ B = G ∩ A := Subset.antisymm
      (fun x ⟨hxG, hxB⟩ ↦ ⟨hxG, by_contra fun hxA ↦
        disjoint_left.mp hc.disjoint hxG (hBR ⟨hxB, hxA⟩)⟩) (inter_subset_inter_right G hAB)
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := let ⟨r, hr⟩ := hn; Nat.not_even_iff_odd.mpr ⟨r, by omega⟩
      obtain ⟨hseq, hU⟩ := append_nestedFlatSeq hA hB hAB hY'
      exact isFlatTarget_iff.mpr ⟨n + 2, _, hseq, by simp [hU, hn1, hU', ← hGY, hGB]⟩
    · obtain ⟨hseq, hU⟩ := append_nestedFlatSeq hA hB hAB hY
      exact isFlatTarget_iff.mpr ⟨n + 1, _, hseq, by simp [hU, hn, ← hGY, hGB]⟩

/-- Canonical isomorphism from `(affGeom K r) ↾ F` onto `affGeom K ((affGeom K r).rk F)` for any
nonempty flat `F` of `affGeom K r`. -/
noncomputable def affGeomRestrictIso {K : Type*} [Field K] {r : ℕ}
    {F : Set (Fin (r - 1) → K)} (hF : (affGeom K r).IsFlat F) (hFne : F.Nonempty) :
    ((affGeom K r) ↾ F).Iso (affGeom K ((affGeom K r).rk F)) := by
  let S : AffineSubspace K (Fin (r - 1) → K) := affGeomMatroidFlatOrderIso K _ ⟨F, hF⟩
  have hS_coe : (S : Set (Fin (r - 1) → K)) = F := coe_affGeomMatroidFlatOrderIso_apply K _ ⟨F, hF⟩
  have hSne : (S : Set (Fin (r - 1) → K)).Nonempty := hS_coe.symm ▸ hFne
  let _ : Nonempty S := hSne.to_subtype
  have hdim : Module.finrank K S.direction =
      Module.finrank K (Fin ((affGeom K r).rk F - 1) → K) := by
    have hrkS : (affGeom K r).rk F = Module.finrank K S.direction + 1 := by
      rw [← hS_coe, affGeom_def, affGeomMatroid_rk_affineSubspace hSne]
    rw [Module.finrank_fin_fun]; omega
  let eAff : S ≃ᵃ[K] (Fin ((affGeom K r).rk F - 1) → K) :=
    (AffineEquiv.vaddConst K (⟨hSne.some, hSne.some_mem⟩ : S)).symm.trans
      (LinearEquiv.ofFinrankEq _ _ hdim).toAffineEquiv
  have hM : (affGeom K r) ↾ F = (affGeomMatroid K (Fin (r - 1) → K)) ↾ (S : Set _) := by
    rw [affGeom_def, hS_coe]
  exact (hM ▸ Iso.refl ((affGeom K r) ↾ F)).trans
    ((affGeomMatroidRestrictAffineSubspaceIso K _ S).trans (affGeomMatroidIsoOfAffineEquiv eAff))

end Helpers

/-! ### 2. Well-Definedness of Affine Targets -/

section WellDefined

private lemma exists_linearEquiv_submodule_chain {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {U W : ℕ → Submodule K V}
    (hU : ∀ t, U t ≤ U (t + 1)) (hW : ∀ t, W t ≤ W (t + 1)) :
    ∀ m : ℕ, (∀ t ≤ m, Module.finrank K (U t) = Module.finrank K (W t)) →
      ∃ e : U m ≃ₗ[K] W m, ∀ s ≤ m, ∀ x : U m, (x : V) ∈ U s ↔ (e x : V) ∈ W s
  | 0, hdim => ⟨LinearEquiv.ofFinrankEq (U 0) (W 0) (hdim 0 le_rfl), fun s hs x ↦ by
      obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
      exact iff_of_true x.2 (LinearEquiv.ofFinrankEq (U 0) (W 0) (hdim 0 le_rfl) x).2⟩
  | m + 1, hdim => by
    obtain ⟨em, hem⟩ := exists_linearEquiv_submodule_chain hU hW m
      (fun t ht ↦ hdim t (Nat.le_succ_of_le ht))
    let U' : Submodule K (U (m + 1)) := (U m).comap (U (m + 1)).subtype
    let W' : Submodule K (W (m + 1)) := (W m).comap (W (m + 1)).subtype
    let iU := Submodule.comapSubtypeEquivOfLe (hU m)
    let iW := Submodule.comapSubtypeEquivOfLe (hW m)
    let em' : U' ≃ₗ[K] W' := iU.trans (em.trans iW.symm)
    obtain ⟨CU, hCU⟩ := U'.exists_isCompl; obtain ⟨CW, hCW⟩ := W'.exists_isCompl
    have hdimC : Module.finrank K CU = Module.finrank K CW := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hCU
      have h2 := Submodule.finrank_add_eq_of_isCompl hCW
      rw [iU.finrank_eq, hdim m (Nat.le_succ m), hdim (m + 1) le_rfl] at h1
      rw [iW.finrank_eq] at h2; omega
    let pU := Submodule.prodEquivOfIsCompl U' CU hCU
    let pW := Submodule.prodEquivOfIsCompl W' CW hCW
    let e := pU.symm.trans ((em'.prodCongr (LinearEquiv.ofFinrankEq CU CW hdimC)).trans pW)
    have he_val (x : U (m + 1)) (hx : x ∈ U') : (e x : V) = (em ⟨x.1, hx⟩ : V) := by
      have hp : pU.symm x = (⟨x, hx⟩, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left U' CU hCU ⟨x, hx⟩
      have h1 : e x = (em' ⟨x, hx⟩ : W (m + 1)) := by simp [e, hp, pW]
      rw [h1]; rfl
    have hx_iff (x : U (m + 1)) : x ∈ U' ↔ e x ∈ W' := by
      rw [← Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero U' CU hCU,
        ← Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero W' CW hCW]; simp [e, pU, pW]
    refine ⟨e, fun s hs x ↦ ?_⟩
    rcases Nat.of_le_succ hs with hsm | rfl
    · exact ⟨fun hxs ↦ by
        have hxU' : x ∈ U' := monotone_nat_of_le_succ hU hsm hxs
        rw [he_val x hxU']; exact (hem s hsm ⟨x.1, hxU'⟩).mp hxs,
        fun hexs ↦ by
        have hxU' : x ∈ U' := (hx_iff x).mpr (monotone_nat_of_le_succ hW hsm hexs)
        rw [he_val x hxU'] at hexs; exact (hem s hsm ⟨x.1, hxU'⟩).mpr hexs⟩
    · exact iff_of_true x.2 (e x).2

/-- **Affine Target Well-Definedness**: any two nested sequences of flats `E` and `F` of length `k`
in `affGeom K r` with matching ranks at each index define isomorphic affine target matroids. -/
theorem affTarget_isIso_of_rk_eq {K : Type*} [Field K] {r k : ℕ} (hr : 1 ≤ r)
    {E F : ℕ → Set (Fin (r - 1) → K)}
    (hE : IsNestedFlatSeq (affGeom K r) E k) (hF : IsNestedFlatSeq (affGeom K r) F k)
    (hrk : ∀ i ≤ k, (affGeom K r).rk (E i) = (affGeom K r).rk (F i)) :
    ((affGeom K r) ↾ nestedUnion E k).IsIso ((affGeom K r) ↾ nestedUnion F k) := by
  classical
  let V := Fin (r - 1) → K
  have hex : ∃ i, i ≤ k ∧ (E i).Nonempty :=
    ⟨k, le_rfl, by rw [hE.last_eq, affGeom_ground]; exact univ_nonempty⟩
  let h := Nat.find hex
  have hh_le : h ≤ k := (Nat.find_spec hex).1
  obtain ⟨p₀, hp₀⟩ := (Nat.find_spec hex).2
  obtain ⟨q₀, hq₀⟩ : (F h).Nonempty :=
    affGeom_rk_pos_iff_nonempty.mp (hrk h hh_le ▸ affGeom_rk_pos_iff_nonempty.mpr ⟨p₀, hp₀⟩)
  let SE : ℕ → AffineSubspace K V := fun t ↦
    affGeomMatroidFlatOrderIso K V ⟨E (min (h + t) k), hE.isFlat (min_le_right _ _)⟩
  let SF : ℕ → AffineSubspace K V := fun t ↦
    affGeomMatroidFlatOrderIso K V ⟨F (min (h + t) k), hF.isFlat (min_le_right _ _)⟩
  have hp_mem (t : ℕ) : p₀ ∈ SE t :=
    hE.mono (le_min (Nat.le_add_right h t) hh_le) (min_le_right _ _) hp₀
  have hq_mem (t : ℕ) : q₀ ∈ SF t :=
    hF.mono (le_min (Nat.le_add_right h t) hh_le) (min_le_right _ _) hq₀
  have hdim (t : ℕ) (ht : t ≤ k - h) :
      Module.finrank K (SE t).direction = Module.finrank K (SF t).direction := by
    have hmin : min (h + t) k = h + t := min_eq_left (by omega)
    have hrkE := affGeomMatroid_rk_affineSubspace (K := K) (P := V) ⟨p₀, hp_mem t⟩
    have hrkF := affGeomMatroid_rk_affineSubspace (K := K) (P := V) ⟨q₀, hq_mem t⟩
    change (affGeom K r).rk (E (min (h + t) k)) = _ at hrkE
    change (affGeom K r).rk (F (min (h + t) k)) = _ at hrkF
    have := hrk (h + t) (by omega); rw [hmin] at hrkE hrkF; omega
  obtain ⟨em, hem⟩ := exists_linearEquiv_submodule_chain
    (fun t ↦ AffineSubspace.direction_le (show (SE t : Set V) ⊆ SE (t + 1) from
      hE.mono (min_le_min_right k (by omega)) (min_le_right _ _)))
    (fun t ↦ AffineSubspace.direction_le (show (SF t : Set V) ⊆ SF (t + 1) from
      hF.mono (min_le_min_right k (by omega)) (min_le_right _ _))) (k - h) hdim
  have hSE_top : (SE (k - h)).direction = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrkE := affGeomMatroid_rk_affineSubspace (K := K) (P := V) ⟨p₀, hp_mem (k - h)⟩
    change (affGeom K r).rk (E (min (h + (k - h)) k)) = _ at hrkE
    rw [show min (h + (k - h)) k = k by omega, hE.last_eq, rk_ground, affGeom_rank K hr] at hrkE
    rw [Module.finrank_fin_fun]; omega
  have hSF_top : (SF (k - h)).direction = ⊤ := Submodule.eq_top_of_finrank_eq <|
    em.finrank_eq.symm.trans (by rw [hSE_top, finrank_top])
  let L : V ≃ₗ[K] V := Submodule.topEquiv.symm.trans ((LinearEquiv.ofEq _ _ hSE_top.symm).trans
    (em.trans ((LinearEquiv.ofEq _ _ hSF_top).trans Submodule.topEquiv)))
  let φ : V ≃ᵃ[K] V := (AffineEquiv.vaddConst K p₀).symm.trans
    (L.toAffineEquiv.trans (AffineEquiv.vaddConst K q₀))
  have hL_em (v : V) : (em ⟨v, hSE_top ▸ Submodule.mem_top⟩ : V) = L v := rfl
  have hφ_img (i : ℕ) (hi : i ≤ k) : φ '' (E i) = F i := by
    by_cases hih : i < h
    · have hEi0 : E i = ∅ := by_contra fun hne ↦
        Nat.find_min hex hih ⟨hi, nonempty_iff_ne_empty.mpr hne⟩
      have hFi0 : F i = ∅ := by_contra fun hne ↦ by
        have hpos := affGeom_rk_pos_iff_nonempty.mpr (nonempty_iff_ne_empty.mpr hne)
        rw [← hrk i hi, hEi0, rk_empty] at hpos; omega
      simp [hEi0, hFi0]
    · have hle : i - h ≤ k - h := by omega
      have hmin : min (h + (i - h)) k = i := by omega
      ext y; constructor
      · rintro ⟨x, hxE, rfl⟩
        have hdir : L (x -ᵥ p₀) ∈ (SF (i - h)).direction := hL_em (x -ᵥ p₀) ▸
          (hem (i - h) hle ⟨x -ᵥ p₀, hSE_top ▸ Submodule.mem_top⟩).mp
            (AffineSubspace.vsub_mem_direction (show x ∈ E _ by rwa [hmin]) (hp_mem (i - h)))
        have hyS := AffineSubspace.vadd_mem_of_mem_direction hdir (hq_mem (i - h))
        change L (x -ᵥ p₀) +ᵥ q₀ ∈ F (min (h + (i - h)) k) at hyS; simpa [φ, hmin] using hyS
      · intro hyF; refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
        have hLinv : L.symm (y -ᵥ q₀) ∈ (SE (i - h)).direction :=
          (hem (i - h) hle ⟨L.symm (y -ᵥ q₀), hSE_top ▸ Submodule.mem_top⟩).mpr (by
            rw [hL_em, L.apply_symm_apply]
            exact AffineSubspace.vsub_mem_direction (show y ∈ F _ by rwa [hmin]) (hq_mem (i - h)))
        have hxS := AffineSubspace.vadd_mem_of_mem_direction hLinv (hp_mem (i - h))
        change L.symm (y -ᵥ q₀) +ᵥ p₀ ∈ E (min (h + (i - h)) k) at hxS
        change L.symm (y -ᵥ q₀) +ᵥ p₀ ∈ E i; rwa [hmin] at hxS
  let iso : (affGeom K r).Iso (affGeom K r) := affGeomMatroidIsoOfAffineEquiv φ
  have himg_step (i : ℕ) (hi : i ≤ k) : iso.image (E i) = F i :=
    (affGeomMatroidIsoOfAffineEquiv_image φ (E i)).trans (hφ_img i hi)
  have himg : iso.image (nestedUnion E k) = nestedUnion F k := by
    rw [iso_image_nestedUnion]; ext y; simp only [mem_nestedUnion_iff]
    exact ⟨fun ⟨i, hi, he, hy⟩ ↦ ⟨i, hi, he, by rwa [← himg_step (i + 1) hi, ← himg_step i hi.le]⟩,
      fun ⟨i, hi, he, hy⟩ ↦ ⟨i, hi, he, by rwa [himg_step (i + 1) hi, himg_step i hi.le]⟩⟩
  exact ⟨himg ▸ iso.restrict (subset_univ _)⟩

end WellDefined

/-! ### 3. Closure of Affine Targets under Induced Restrictions -/

section InducedRestriction

/-- Restricting an affine target `G` of `affGeom K r` to any affine flat `X` yields a flat target
of `(affGeom K r) ↾ X`. -/
theorem IsFlatTarget.aff_inter_flat {K : Type*} [DivisionRing K] {r : ℕ}
    {G X : Set (Fin (r - 1) → K)} (hG : IsFlatTarget (affGeom K r) G)
    (hX : (affGeom K r).IsFlat X) :
    IsFlatTarget ((affGeom K r) ↾ X) (G ∩ X) := hG.inter_flat hX

/-- **Closure of Affine Targets under Induced Restrictions**: for any affine target `G` of
`affGeom K r` and any nonempty flat `X` of `affGeom K r` of rank `d = (affGeom K r).rk X`, we have
`1 ≤ d` and `(affGeom K r) ↾ (G ∩ X)` is isomorphic to `(affGeom K d) ↾ G'` for an affine target
`G'` of `affGeom K d`. -/
theorem affTarget_closed_under_inducedRestriction {K : Type*} [Field K] {r : ℕ}
    {G X : Set (Fin (r - 1) → K)} (hG : IsFlatTarget (affGeom K r) G)
    (hX : (affGeom K r).IsFlat X) (hXne : X.Nonempty) :
    1 ≤ (affGeom K r).rk X ∧
      ∃ G', IsFlatTarget (affGeom K ((affGeom K r).rk X)) G' ∧
        ((affGeom K ((affGeom K r).rk X)) ↾ G').IsIso ((affGeom K r) ↾ (G ∩ X)) := by
  let e := affGeomRestrictIso hX hXne
  have hGX : G ∩ X ⊆ ((affGeom K r) ↾ X).E := restrict_ground_eq.symm ▸ inter_subset_right
  have hrr : ((affGeom K r) ↾ X) ↾ (G ∩ X) = (affGeom K r) ↾ (G ∩ X) :=
    restrict_restrict_eq _ inter_subset_right
  exact ⟨affGeom_rk_pos_iff_nonempty.mpr hXne, e.image (G ∩ X),
    iso_isFlatTarget_image e (hG.inter_flat hX), ⟨(e.restrict hGX).symm.trans (hrr ▸ Iso.refl _)⟩⟩

end InducedRestriction

/-! ### 4. Parallel Hyperplane Partitions, Intersections, and Binary Equal-Size Rank Equality -/

section HyperplaneLemmas

/-- **Affine Parallel Hyperplane Partition**: for `2 ≤ r`, `affGeom K r` partitions into `|K|`
pairwise disjoint nonempty hyperplanes indexed by `K`. -/
theorem affGeom_partition_hyperplanes (K : Type*) [DivisionRing K] {r : ℕ} (hr : 2 ≤ r) :
    ∃ Hc : K → Set (Fin (r - 1) → K),
      (∀ c, (affGeom K r).IsHyperplane (Hc c) ∧ (Hc c).Nonempty) ∧
        Pairwise (Disjoint on Hc) ∧ (⋃ c : K, Hc c) = Set.univ := by
  rw [affGeom_def]
  exact exists_parallel_hyperplane_partition_of_one_le_finrank K (Fin (r - 1) → K)
    (by rw [Module.finrank_fin_fun]; omega)

/-- **Affine Hyperplane Intersection Dichotomy**: for `1 ≤ r`, any two distinct hyperplanes `X ≠ Y`
of `affGeom K r` either are disjoint (`rk = 0`) or intersect in a nonempty flat of rank `r - 2`. -/
theorem affGeom_hyperplane_inter_rk {K : Type*} [DivisionRing K] {r : ℕ} (hr : 1 ≤ r)
    {X Y : Set (Fin (r - 1) → K)} (hX : (affGeom K r).IsHyperplane X)
    (hY : (affGeom K r).IsHyperplane Y) (hXY : X ≠ Y) :
    (X ∩ Y = ∅ ∧ (affGeom K r).rk (X ∩ Y) = 0) ∨
      ((X ∩ Y).Nonempty ∧ (affGeom K r).rk (X ∩ Y) + 2 = r) := by
  have h := affGeomMatroid_hyperplane_inter_dichotomy (K := K) (P := Fin (r - 1) → K) hX hY hXY
  rwa [← affGeom_def, affGeom_rank K hr] at h

/-- In the binary affine geometry `affGeom (ZMod 2) r` (`2 ≤ r`), the complement of any hyperplane
is again a hyperplane. -/
theorem affGeom_binary_compl_isHyperplane {r : ℕ} (hr : 2 ≤ r)
    {H : Set (Fin (r - 1) → ZMod 2)} (hH : (affGeom (ZMod 2) r).IsHyperplane H) :
    (affGeom (ZMod 2) r).IsHyperplane ((affGeom (ZMod 2) r).E \ H) := by
  have hHrk := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2.trans
    (affGeom_rank (ZMod 2) (by omega))
  obtain ⟨Hc, hHc0, hHc, hdisj, hunion⟩ :=
    exists_parallel_hyperplane_partition hH (affGeom_rk_pos_iff_nonempty.mp (by omega))
  have hcompl : (affGeom (ZMod 2) r).E \ H = Hc 1 := by
    rw [affGeom_ground, ← hHc0]; ext x; simp only [mem_sdiff, mem_univ, true_and]
    refine ⟨fun hx0 ↦ ?_, fun hx1 hx0 ↦
      disjoint_left.mp (hdisj (by decide : (1 : ZMod 2) ≠ 0)) hx1 hx0⟩
    obtain ⟨c, hxc⟩ := mem_iUnion.mp (hunion ▸ mem_univ x)
    fin_cases c <;> [exact (hx0 hxc).elim; exact hxc]
  exact hcompl ▸ hHc 1

/-- Every hyperplane of `affGeom K r` (`2 ≤ r`) has cardinality `Fintype.card K ^ (r - 2)`. -/
theorem affGeom_hyperplane_ncard {K : Type*} [DivisionRing K] [Fintype K] {r : ℕ}
    (hr : 2 ≤ r) {H : Set (Fin (r - 1) → K)} (hH : (affGeom K r).IsHyperplane H) :
    H.ncard = Fintype.card K ^ (r - 2) := by
  obtain ⟨⟨S, rfl⟩, hrk⟩ := affGeomMatroid_isHyperplane_iff.mp hH
  rw [Module.finrank_fin_fun] at hrk
  have hSne : (S : Set (Fin (r - 1) → K)).Nonempty :=
    affGeom_rk_pos_iff_nonempty.mp (by change 0 < (affGeomMatroid K _).rk _; omega)
  rw [affGeomMatroid_rk_affineSubspace hSne] at hrk
  rw [affGeomMatroid_ncard_affineSubspace hSne, show Module.finrank K S.direction = r - 2 by omega]

/-- **Equal-Cardinality Binary Affine Rank Lemma**: in any `2`-coloring `(G, R)` of
`affGeom (ZMod 2) r` with `G.ncard = R.ncard`, `G` and `R` have equal matroid rank. -/
theorem affGeom_binary_rk_eq_of_ncard_eq {r : ℕ}
    {G R : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hcard : G.ncard = R.ncard) :
    (affGeom (ZMod 2) r).rk G = (affGeom (ZMod 2) r).rk R := by
  have hsum : G.ncard + R.ncard = 2 ^ (r - 1) := by
    rw [← ncard_union_eq hc.disjoint, hc.union_eq, affGeom_def,
      affGeomMatroid_ncard_ground, ZMod.card 2, Module.finrank_fin_fun]
  rcases lt_or_ge r 2 with hr1 | hr2
  · have : 2 ^ (r - 1) = 1 := by rw [show r - 1 = 0 by omega]; rfl
    omega
  · have hG_card : G.ncard = 2 ^ (r - 2) := by
      have : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
        rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
      omega
    have hrank : (affGeom (ZMod 2) r).rank = r := affGeom_rank (ZMod 2) (by omega)
    have hhyp {A B : Set (Fin (r - 1) → ZMod 2)} (hcAB : TwoColoring (affGeom (ZMod 2) r) A B)
        (hAc : A.ncard = 2 ^ (r - 2)) (hrkA : (affGeom (ZMod 2) r).rk A < r) :
        (affGeom (ZMod 2) r).rk A = r - 1 ∧ (affGeom (ZMod 2) r).rk B = r - 1 := by
      obtain ⟨H, hH, hAH⟩ :=
        exists_hyperplane_superset_of_rk_lt_rank (subset_univ A) (hrkA.trans_eq hrank.symm)
      have hHc : H.ncard = 2 ^ (r - 2) := by
        simpa [ZMod.card 2] using affGeom_hyperplane_ncard hr2 hH
      have hAhyp : (affGeom (ZMod 2) r).IsHyperplane A :=
        (eq_of_subset_of_ncard_le hAH (by omega)) ▸ hH
      have hBhyp : (affGeom (ZMod 2) r).IsHyperplane B :=
        hcAB.compl_left ▸ affGeom_binary_compl_isHyperplane hr2 hAhyp
      have := (isHyperplane_iff_rk_add_one_eq_rank.mp hAhyp).2.trans hrank
      have := (isHyperplane_iff_rk_add_one_eq_rank.mp hBhyp).2.trans hrank; omega
    by_cases hrkG : (affGeom (ZMod 2) r).rk G < r
    · have := hhyp hc hG_card hrkG; omega
    · by_cases hrkR : (affGeom (ZMod 2) r).rk R < r
      · have := hhyp hc.symm (hcard.symm.trans hG_card) hrkR; omega
      · have := ((affGeom (ZMod 2) r).rk_le_rank G).trans_eq hrank
        have := ((affGeom (ZMod 2) r).rk_le_rank R).trans_eq hrank; omega

end HyperplaneLemmas

/-! ### 5. Binary and `q`-ary Affine Target Rank Dichotomies -/

section RankDichotomies

/-- Over any finite field `K` with `3 ≤ Fintype.card K`, the affine closure of `A \ C` for any
strict inclusion `C ⊂ A` of affine flats equals `A`. -/
theorem affGeom_closure_sdiff_eq_of_ssubset {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r : ℕ} {C A : Set (Fin (r - 1) → K)}
    (hC : (affGeom K r).IsFlat C) (hA : (affGeom K r).IsFlat A) (hCA : C ⊂ A) :
    (affGeom K r).closure (A \ C) = A := by
  classical
  refine Subset.antisymm
    (((affGeom K r).closure_subset_closure sdiff_subset).trans hA.closure.subset) fun x hxA ↦ ?_
  rw [affGeom_def, affGeomMatroid_closure_eq]
  by_cases hxC : x ∈ C
  · obtain ⟨SA, rfl⟩ := affGeomMatroid_isFlat_iff.mp hA
    obtain ⟨SC, rfl⟩ := affGeomMatroid_isFlat_iff.mp hC
    obtain ⟨p, hpA, hpC⟩ := exists_of_ssubset hCA
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({0, 1} : Finset K)) (t := Finset.univ) (by
        have h := Finset.card_insert_le (0 : K) {1}
        rw [Finset.card_singleton] at h; rw [Finset.card_univ]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    let y : Fin (r - 1) → K := c • (p -ᵥ x) +ᵥ x
    have hyA : y ∈ SA := AffineSubspace.vadd_mem_of_mem_direction
      (SA.direction.smul_mem c (AffineSubspace.vsub_mem_direction hpA hxA)) hxA
    have hyC : y ∉ (SC : Set _) := fun hy ↦ hpC <| by
      have hdir := SC.direction.smul_mem c⁻¹ (AffineSubspace.vsub_mem_direction hy hxC)
      rw [vadd_vsub, inv_smul_smul₀ hc.1] at hdir
      simpa using AffineSubspace.vadd_mem_of_mem_direction hdir hxC
    let D := affineSpan K ((SA : Set (Fin (r - 1) → K)) \ (SC : Set (Fin (r - 1) → K)))
    have hpD : p ∈ D := subset_affineSpan K _ ⟨hpA, hpC⟩
    have hyD : y ∈ D := subset_affineSpan K _ ⟨hyA, hyC⟩
    have hyp : y -ᵥ p = (c - 1) • (p -ᵥ x) := by
      dsimp only [y]; rw [vadd_eq_add, vsub_eq_sub, vsub_eq_sub, sub_smul, one_smul]; abel
    have hpxD : p -ᵥ x ∈ D.direction := by
      have h := D.direction.smul_mem (c - 1)⁻¹ (AffineSubspace.vsub_mem_direction hyD hpD)
      rwa [hyp, inv_smul_smul₀ (sub_ne_zero.mpr hc.2)] at h
    have hxpD : x -ᵥ p ∈ D.direction := by simpa [vsub_eq_sub] using D.direction.neg_mem hpxD
    simpa using AffineSubspace.vadd_mem_of_mem_direction hxpD hpD
  · exact subset_affineSpan K _ ⟨hxA, hxC⟩

private lemma exists_proper_flat_shell_of_isFlatTarget {α : Type*} {M : Matroid α}
    {G : Set α} (hne : M.E.Nonempty) (hG : IsFlatTarget M G) :
    ∃ K, M.IsFlat K ∧ K ⊂ M.E ∧ (M.E \ K ⊆ G ∨ Disjoint (M.E \ K) G) := by
  obtain ⟨k, E, hE, rfl⟩ := hG.exists_canonical
  have hk1 : 1 ≤ k := hE.isNestedFlatSeq.pos_of_nonempty hne
  refine ⟨E (k - 1), hE.isNestedFlatSeq.isFlat (by omega), hE.pred_ssubset_ground hne, ?_⟩
  by_cases hev : Even (k - 1)
  · have h := sdiff_subset_nestedUnion_of_even (F := E) (k := k) (i := k - 1) (by omega) hev
    rw [show k - 1 + 1 = k by omega, hE.isNestedFlatSeq.last_eq] at h; exact Or.inl h
  · have h := disjoint_sdiff_nestedUnion_of_odd
      (fun a b hab hbk ↦ hE.isNestedFlatSeq.mono hab hbk) (by omega) (Nat.not_even_iff_odd.mp hev)
    rw [show k - 1 + 1 = k by omega, hE.isNestedFlatSeq.last_eq] at h; exact Or.inr h

private lemma not_rk_eq_and_rk_eq_of_isFlatTarget {α : Type*} {M : Matroid α} [RankFinite M]
    {G R : Set α} (hne : M.E.Nonempty) (hc : TwoColoring M G R) (hG : IsFlatTarget M G) :
    ¬ (M.rk G = M.rank ∧ M.rk R = M.rank) := by
  rintro ⟨hrkG, hrkR⟩
  obtain ⟨K, hKf, hKss, hsub | hdisj⟩ := exists_proper_flat_shell_of_isFlatTarget hne hG
  · exact (rk_lt_rank_of_isFlat_ssubset hKf hKss).not_ge (hrkR ▸ M.rk_mono fun x hxR ↦
      by_contra fun hxK ↦ disjoint_right.mp hc.disjoint hxR (hsub ⟨hc.subset_right hxR, hxK⟩))
  · exact (rk_lt_rank_of_isFlat_ssubset hKf hKss).not_ge (hrkG ▸ M.rk_mono fun x hxG ↦
      by_contra fun hxK ↦ disjoint_left.mp hdisj ⟨hc.subset_left hxG, hxK⟩ hxG)

/-- Every full-rank affine target `G` of `affGeom K r` (`2 ≤ r`) contains a monochromatic green
hyperplane. -/
theorem affTarget_exists_hyperplane_subset_of_rk_eq {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r)
    {G : Set (Fin (r - 1) → K)} (hG : IsFlatTarget (affGeom K r) G)
    (hrkG : (affGeom K r).rk G = r) :
    ∃ H, (affGeom K r).IsHyperplane H ∧ H ⊆ G := by
  have hrank : (affGeom K r).rank = r := affGeom_rank K (by omega)
  obtain ⟨L, hLf, hLss, hsub | hdisj⟩ :=
    exists_proper_flat_shell_of_isFlatTarget (affGeom_ground K r ▸ univ_nonempty) hG
  · obtain ⟨HR, hHR, hL_HR⟩ := exists_hyperplane_superset_of_rk_lt_rank hLf.subset_ground
      (rk_lt_rank_of_isFlat_ssubset hLf hLss)
    have hrkHR := (isHyperplane_iff_rk_add_one_eq_rank.mp hHR).2.trans hrank
    obtain ⟨Hc, hHc0, hHc, hdisjH, -⟩ :=
      exists_parallel_hyperplane_partition hHR (affGeom_rk_pos_iff_nonempty.mp (by omega))
    exact ⟨Hc 1, hHc 1, fun x hx1 ↦ hsub ⟨mem_univ x, fun hxL ↦
      disjoint_left.mp (hdisjH one_ne_zero) hx1 (hHc0 ▸ hL_HR hxL)⟩⟩
  · exfalso
    have := (rk_lt_rank_of_isFlat_ssubset hLf hLss).trans_eq hrank
    have := (affGeom K r).rk_mono (show G ⊆ L from fun x hxG ↦
      by_contra fun hxL ↦ disjoint_left.mp hdisj ⟨mem_univ x, hxL⟩ hxG); omega

private lemma binaryAffTarget_global_dichotomy {d : ℕ} (hd : 1 ≤ d)
    {G R : Set (Fin (d - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) d) G R)
    (hG : IsFlatTarget (affGeom (ZMod 2) d) G) :
    (((affGeom (ZMod 2) d).rk G = d ∧ (affGeom (ZMod 2) d).rk R ≠ d) ∨
      ((affGeom (ZMod 2) d).rk R = d ∧ (affGeom (ZMod 2) d).rk G ≠ d) ∨
      ((affGeom (ZMod 2) d).rk G + 1 = d ∧ (affGeom (ZMod 2) d).rk R + 1 = d ∧
        (affGeom (ZMod 2) d).IsFlat G ∧ (affGeom (ZMod 2) d).IsFlat R)) ∧
    (∀ {H₁ H₂ : Set (Fin (d - 1) → ZMod 2)}, (affGeom (ZMod 2) d).rk G = d →
      (affGeom (ZMod 2) d).IsHyperplane H₁ → (affGeom (ZMod 2) d).IsHyperplane H₂ →
      Disjoint H₁ H₂ →
      (affGeom (ZMod 2) d).rk (G ∩ H₁) + 1 = d ∨ (affGeom (ZMod 2) d).rk (G ∩ H₂) + 1 = d) := by
  have hrank : (affGeom (ZMod 2) d).rank = d := affGeom_rank (ZMod 2) hd
  have hnot_both : ¬ ((affGeom (ZMod 2) d).rk G = d ∧ (affGeom (ZMod 2) d).rk R = d) := by
    simpa [hrank] using not_rk_eq_and_rk_eq_of_isFlatTarget
      (affGeom_ground (ZMod 2) d ▸ univ_nonempty) hc hG
  constructor
  · by_cases hGd : (affGeom (ZMod 2) d).rk G = d
    · exact Or.inl ⟨hGd, fun hRd ↦ hnot_both ⟨hGd, hRd⟩⟩
    · by_cases hRd : (affGeom (ZMod 2) d).rk R = d
      · exact Or.inr (Or.inl ⟨hRd, hGd⟩)
      · refine Or.inr (Or.inr ?_)
        have hGd_lt : (affGeom (ZMod 2) d).rk G < (affGeom (ZMod 2) d).rank :=
          lt_of_le_of_ne ((affGeom (ZMod 2) d).rk_le_rank G) (hrank.symm ▸ hGd)
        have hRd_lt := lt_of_le_of_ne (((affGeom (ZMod 2) d).rk_le_rank R).trans_eq hrank) hRd
        have hd2 : 2 ≤ d := by_contra fun _ ↦ by
          obtain rfl : d = 1 := by omega
          rcases hc.mem_or_mem (mem_univ (0 : Fin 0 → ZMod 2)) with h0G | h0R <;>
            (have := affGeom_rk_pos_iff_nonempty.mpr ⟨0, ‹_›⟩; omega)
        obtain ⟨HG, hHG, hG_sub⟩ := exists_hyperplane_superset_of_rk_lt_rank (subset_univ G) hGd_lt
        let HR := (affGeom (ZMod 2) d).E \ HG
        have hHR := affGeom_binary_compl_isHyperplane hd2 hHG
        have hHR_sub : HR ⊆ R := hc.compl_left ▸ sdiff_subset_sdiff_right hG_sub
        have hGEq : G = HG := Subset.antisymm hG_sub fun z hzHG ↦ by_contra fun hzG ↦ by
          have hzR : z ∈ R := (hc.mem_or_mem (mem_univ z)).resolve_left hzG
          have hcl := hHR.closure_insert_eq_ground ⟨mem_univ z, fun hzHR ↦ hzHR.2 hzHG⟩
          have hrk_ins : (affGeom (ZMod 2) d).rk (insert z HR) = d := by
            rw [← (affGeom (ZMod 2) d).rk_closure_eq, hcl, rk_ground, hrank]
          have := (affGeom (ZMod 2) d).rk_mono (insert_subset hzR hHR_sub); omega
        have hREq : R = HR := by rw [hc.compl_left, hGEq]
        exact ⟨hGEq ▸ (isHyperplane_iff_rk_add_one_eq_rank.mp hHG).2.trans hrank,
          hREq ▸ (isHyperplane_iff_rk_add_one_eq_rank.mp hHR).2.trans hrank,
          hGEq ▸ hHG.isFlat, hREq ▸ hHR.isFlat⟩
  · intro H₁ H₂ hGd hH₁ hH₂ hdisj
    rcases eq_or_lt_of_le hd with rfl | hd2
    · exact Or.inl (by simp [(affGeomMatroid_isHyperplane_iff_eq_empty_of_finrank_eq_zero
        (Module.finrank_fin_fun (R := ZMod 2) (n := 0))).mp hH₁])
    · have hH₂_eq : H₂ = (affGeom (ZMod 2) d).E \ H₁ := by
        have := affGeom_hyperplane_ncard hd2 hH₁; have := affGeom_hyperplane_ncard hd2 hH₂
        have := affGeom_hyperplane_ncard hd2 (affGeom_binary_compl_isHyperplane hd2 hH₁)
        exact eq_of_subset_of_ncard_le (subset_sdiff.mpr ⟨subset_univ _, hdisj.symm⟩) (by omega)
      have hunion : H₁ ∪ H₂ = Set.univ := by
        rw [hH₂_eq, affGeom_ground, union_sdiff_cancel (subset_univ H₁)]
      obtain ⟨H', hH', hH'G⟩ := affTarget_exists_hyperplane_subset_of_rk_eq hd2 hG hGd
      by_cases h1 : H' = H₁
      · subst h1; rw [inter_eq_self_of_subset_right hH'G]
        exact Or.inl ((isHyperplane_iff_rk_add_one_eq_rank.mp hH₁).2.trans hrank)
      · by_cases h2 : H' = H₂
        · subst h2; rw [inter_eq_self_of_subset_right hH'G]
          exact Or.inr ((isHyperplane_iff_rk_add_one_eq_rank.mp hH₂).2.trans hrank)
        · by_contra hnor; push Not at hnor
          have hne1 : (H' ∩ H₁).Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ h2 <|
            eq_of_subset_of_ncard_le (hH₂_eq ▸ subset_sdiff.mpr
              ⟨subset_univ _, Set.disjoint_iff_inter_eq_empty.mpr h0⟩)
              (by rw [affGeom_hyperplane_ncard hd2 hH', affGeom_hyperplane_ncard hd2 hH₂])
          have hne2 : (H' ∩ H₂).Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ h1 <|
            eq_of_subset_of_ncard_le (fun x hx ↦ (hunion.symm ▸ mem_univ x).resolve_right
              fun hx2 ↦ (h0 ▸ ⟨hx, hx2⟩ : x ∈ (∅ : Set _)))
              (by rw [affGeom_hyperplane_ncard hd2 hH', affGeom_hyperplane_ncard hd2 hH₁])
          have := ((affGeom_hyperplane_inter_rk hd hH' hH₁ h1).resolve_left
            fun h ↦ hne1.ne_empty h.1).2
          have := ((affGeom_hyperplane_inter_rk hd hH' hH₂ h2).resolve_left
            fun h ↦ hne2.ne_empty h.1).2
          have := (isHyperplane_iff_rk_add_one_eq_rank.mp hH₁).2.trans hrank
          have := (isHyperplane_iff_rk_add_one_eq_rank.mp hH₂).2.trans hrank
          have := (affGeom (ZMod 2) d).rk_mono (inter_subset_right (s := G) (t := H₁))
          have := (affGeom (ZMod 2) d).rk_mono (inter_subset_right (s := G) (t := H₂))
          have := (affGeom (ZMod 2) d).rk_mono (inter_subset_inter_left H₁ hH'G)
          have := (affGeom (ZMod 2) d).rk_mono (inter_subset_inter_left H₂ hH'G)
          have heq1 : G ∩ H₁ = H' ∩ H₁ := eq_of_isFlat_subset_of_rk_eq
            (hH'.isFlat.inter hH₁.isFlat) (inter_subset_inter_left H₁ hH'G)
            (subset_univ _) (by omega)
          have heq2 : G ∩ H₂ = H' ∩ H₂ := eq_of_isFlat_subset_of_rk_eq
            (hH'.isFlat.inter hH₂.isFlat) (inter_subset_inter_left H₂ hH'G)
            (subset_univ _) (by omega)
          have hGEqH' : G = H' := by rw [← inter_univ G, ← hunion, inter_union_distrib_left,
            heq1, heq2, ← inter_union_distrib_left, hunion, inter_univ]
          have := (isHyperplane_iff_rk_add_one_eq_rank.mp hH').2.trans hrank
          rw [hGEqH'] at hGd; omega

/-- **Binary Affine Target Rank Dichotomy**: for any `2`-coloring `(G, R)` of `affGeom (ZMod 2) r`
where `G` is an affine target and `F` is a nonempty flat, either `F` is green and not red, or red
and not green, or half-green and half-red; moreover, if `F` is green and `H₁, H₂` are disjoint
hyperplanes of `(affGeom (ZMod 2) r) ↾ F`, then at least one of `G ∩ H₁` and `G ∩ H₂` has rank
`rk F - 1`. -/
theorem binaryAffTarget_rank_dichotomy {r : ℕ}
    {G R F : Set (Fin (r - 1) → ZMod 2)} (hc : TwoColoring (affGeom (ZMod 2) r) G R)
    (hG : IsFlatTarget (affGeom (ZMod 2) r) G) (hF : (affGeom (ZMod 2) r).IsFlat F)
    (hFne : F.Nonempty) :
    ((IsGreenFlat (affGeom (ZMod 2) r) G F ∧ ¬ IsRedFlat (affGeom (ZMod 2) r) R F) ∨
      (IsRedFlat (affGeom (ZMod 2) r) R F ∧ ¬ IsGreenFlat (affGeom (ZMod 2) r) G F) ∨
      IsHalfGreenHalfRedFlat (affGeom (ZMod 2) r) G R F) ∧
    (∀ {H₁ H₂ : Set (Fin (r - 1) → ZMod 2)}, IsGreenFlat (affGeom (ZMod 2) r) G F →
      ((affGeom (ZMod 2) r) ↾ F).IsHyperplane H₁ →
      ((affGeom (ZMod 2) r) ↾ F).IsHyperplane H₂ → Disjoint H₁ H₂ →
      (affGeom (ZMod 2) r).rk (G ∩ H₁) + 1 = (affGeom (ZMod 2) r).rk F ∨
        (affGeom (ZMod 2) r).rk (G ∩ H₂) + 1 = (affGeom (ZMod 2) r).rk F) := by
  let M := affGeom (ZMod 2) r; set d := M.rk F
  have hd : 1 ≤ d := affGeom_rk_pos_iff_nonempty.mpr hFne
  let e := affGeomRestrictIso hF hFne
  have hglob := binaryAffTarget_global_dichotomy hd
    (iso_twoColoring_image e (hc.restrict_flat hF.subset_ground))
    (iso_isFlatTarget_image e (hG.inter_flat hF))
  have hrkX (X : Set _) : (affGeom (ZMod 2) d).rk (e.image (X ∩ F)) = M.rk (X ∩ F) := by
    rw [e.rk_image (by rw [restrict_ground_eq]; exact inter_subset_right),
      restrict_rk_eq M inter_subset_right]
  constructor
  · rcases hglob.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hflG, hflR⟩
    · exact Or.inl ⟨isGreenFlat_iff.mpr ⟨hF, hrkX G ▸ h1⟩,
        fun hR ↦ h2 ((hrkX R).trans hR.rk_inter_eq)⟩
    · exact Or.inr (Or.inl ⟨isRedFlat_iff.mpr ⟨hF, hrkX R ▸ h1⟩,
        fun hGr ↦ h2 ((hrkX G).trans hGr.rk_inter_eq)⟩)
    · exact Or.inr (Or.inr (isHalfGreenHalfRedFlat_iff.mpr ⟨hF, hd, hrkX G ▸ h1, hrkX R ▸ h2,
        hF.of_isFlat_restrict
          ((e.isFlat_image_iff (by rw [restrict_ground_eq]; exact inter_subset_right)).mp hflG),
        hF.of_isFlat_restrict
          ((e.isFlat_image_iff (by rw [restrict_ground_eq]; exact inter_subset_right)).mp hflR)⟩))
  · intro H₁ H₂ hGr hH₁ hH₂ hdisj
    have hH₁F : H₁ ⊆ F := restrict_ground_eq (M := M) (R := F) ▸ hH₁.subset_ground
    have hH₂F : H₂ ⊆ F := restrict_ground_eq (M := M) (R := F) ▸ hH₂.subset_ground
    have hres := hglob.2 ((hrkX G).trans hGr.rk_inter_eq)
      ((iso_isHyperplane_image_iff e hH₁.subset_ground).mpr hH₁)
      ((iso_isHyperplane_image_iff e hH₂.subset_ground).mpr hH₂)
      (by rw [Set.disjoint_iff_inter_eq_empty, ← e.image_inter, hdisj.inter_eq, e.image_empty])
    have himg (H : Set _) (hHF : H ⊆ F) :
        (affGeom (ZMod 2) d).rk (e.image (G ∩ F) ∩ e.image H) = M.rk (G ∩ H) := by
      rw [← e.image_inter, inter_assoc, inter_eq_self_of_subset_right hHF,
        e.rk_image (by rw [restrict_ground_eq]; exact inter_subset_right.trans hHF),
        restrict_rk_eq M (inter_subset_right.trans hHF)]
    rwa [himg H₁ hH₁F, himg H₂ hH₂F] at hres

private lemma qaryAffTarget_global_dichotomy {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (hd : 1 ≤ d) (hq : 3 ≤ Fintype.card K) {G R : Set (Fin (d - 1) → K)}
    (hc : TwoColoring (affGeom K d) G R) (hG : IsFlatTarget (affGeom K d) G) :
    ((affGeom K d).rk G = d ∧ (affGeom K d).rk R ≠ d) ∨
      ((affGeom K d).rk R = d ∧ (affGeom K d).rk G ≠ d) := by
  let M := affGeom K d
  have hrank : M.rank = d := affGeom_rank K hd
  have hnot_both : ¬ (M.rk G = d ∧ M.rk R = d) := by
    simpa [M, hrank] using
      not_rk_eq_and_rk_eq_of_isFlatTarget (affGeom_ground K d ▸ univ_nonempty) hc hG
  by_cases hGd : M.rk G = d
  · exact Or.inl ⟨hGd, fun hRd ↦ hnot_both ⟨hGd, hRd⟩⟩
  · refine Or.inr ⟨?_, hGd⟩
    have hss : M.closure G ⊂ M.E := (M.closure_subset_ground G).ssubset_of_ne fun hEq ↦
      hGd (by rw [← M.rk_closure_eq, hEq, rk_ground, hrank])
    have hcl := affGeom_closure_sdiff_eq_of_ssubset hq (M.isFlat_closure G) M.ground_isFlat hss
    have hle1 := M.rk_mono (M.closure_subset_closure
      (show M.E \ M.closure G ⊆ R from
        hc.compl_left ▸ sdiff_subset_sdiff_right (M.subset_closure G (subset_univ G))))
    rw [hcl, M.rk_closure_eq, rk_ground, hrank] at hle1
    exact le_antisymm ((M.rk_le_rank R).trans_eq hrank) hle1

/-- **`q`-ary Affine Target Full-Rank Dichotomy**: for `3 ≤ Fintype.card K`, in any `2`-coloring
`(G, R)` of `affGeom K r` where `G` is an affine target and `F` is a nonempty flat, either `F` is
green and not red, or `F` is red and not green. -/
theorem qaryAffTarget_fullRank_dichotomy {K : Type*} [Field K] [Fintype K] {r : ℕ}
    (hq : 3 ≤ Fintype.card K) {G R F : Set (Fin (r - 1) → K)}
    (hc : TwoColoring (affGeom K r) G R) (hG : IsFlatTarget (affGeom K r) G)
    (hF : (affGeom K r).IsFlat F) (hFne : F.Nonempty) :
    (IsGreenFlat (affGeom K r) G F ∧ ¬ IsRedFlat (affGeom K r) R F) ∨
      (IsRedFlat (affGeom K r) R F ∧ ¬ IsGreenFlat (affGeom K r) G F) := by
  let M := affGeom K r; let e := affGeomRestrictIso hF hFne
  have hrkX (X : Set _) : (affGeom K (M.rk F)).rk (e.image (X ∩ F)) = M.rk (X ∩ F) := by
    rw [e.rk_image (by rw [restrict_ground_eq]; exact inter_subset_right),
      restrict_rk_eq M inter_subset_right]
  rcases qaryAffTarget_global_dichotomy (affGeom_rk_pos_iff_nonempty.mpr hFne) hq
    (iso_twoColoring_image e (hc.restrict_flat hF.subset_ground))
    (iso_isFlatTarget_image e (hG.inter_flat hF)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨isGreenFlat_iff.mpr ⟨hF, hrkX G ▸ h1⟩,
      fun hR ↦ h2 ((hrkX R).trans hR.rk_inter_eq)⟩
  · exact Or.inr ⟨isRedFlat_iff.mpr ⟨hF, hrkX R ▸ h1⟩,
      fun hGr ↦ h2 ((hrkX G).trans hGr.rk_inter_eq)⟩

end RankDichotomies

/-! ### 6. Projective Hyperplane Deletion and Standard Projective Targets -/

section StandardTarget

/-- Canonical isomorphism from `(projGeom K r) ＼ H` onto `affGeom K r` for any hyperplane `H` of
`projGeom K r`. -/
noncomputable def projDeleteHyperplaneIsoAffGeomStd {K : Type*} [Field K] {r : ℕ}
    {H : Set (ℙ K (Fin r → K))} (hH : (projGeom K r).IsHyperplane H) :
    ((projGeom K r) ＼ H).Iso (affGeom K r) :=
  let h := projGeomMatroid_isHyperplane_iff.mp hH
  let hdim : Module.finrank K h.choose = Module.finrank K (Fin (r - 1) → K) := by
    have hrk := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2.trans (projGeom_rank K r)
    rw [h.choose_spec.2, projGeom_def, projGeomMatroid_rk_eq_finrank,
      projGeomMatroid_span_rep_setOf_mem] at hrk; rw [Module.finrank_fin_fun]; omega
  (projGeomDeleteHyperplaneIsoAffGeom h.choose_spec.1 h.choose_spec.2).trans
    (affGeomMatroidIsoOfAffineEquiv
      (LinearEquiv.ofFinrankEq h.choose (Fin (r - 1) → K) hdim).toAffineEquiv)

/-- Deleting a projective hyperplane `H` from a projective target `G` of `projGeom K r` gives a
flat target of `(projGeom K r) ＼ H`, isomorphic to an affine target of `affGeom K r`. -/
theorem projTarget_sdiff_hyperplane_isAffTarget {K : Type*} [Field K] {r : ℕ}
    {G H : Set (ℙ K (Fin r → K))} (hG : IsFlatTarget (projGeom K r) G)
    (hH : (projGeom K r).IsHyperplane H) :
    IsFlatTarget ((projGeom K r) ＼ H) (G \ H) ∧
      ∃ G', IsFlatTarget (affGeom K r) G' ∧
        ((affGeom K r) ↾ G').IsIso ((projGeom K r) ↾ (G \ H)) := by
  have hdel : IsFlatTarget ((projGeom K r) ＼ H) (G \ H) := delete_eq_restrict _ _ ▸ hG.sdiff H
  let e := projDeleteHyperplaneIsoAffGeomStd hH
  have hsub : G \ H ⊆ ((projGeom K r) ＼ H).E :=
    delete_ground (projGeom K r) H ▸ sdiff_subset_sdiff_left (subset_univ G)
  have hrr : ((projGeom K r) ＼ H) ↾ (G \ H) = (projGeom K r) ↾ (G \ H) := by
    rw [delete_eq_restrict, projGeom_ground,
      restrict_restrict_eq _ (sdiff_subset_sdiff_left (subset_univ G))]
  exact ⟨hdel, e.image (G \ H), iso_isFlatTarget_image e hdel,
    ⟨(e.restrict hsub).symm.trans (hrr ▸ Iso.refl _)⟩⟩

/-- The standard projective target in `projGeomMatroid K (Homogenization K (Fin (r - 1) → K))`
arising from a nested sequence of affine flats `(F, k)` of `affGeom K r`. -/
noncomputable def standardProjectiveTarget (K : Type*) [DivisionRing K] {r : ℕ}
    (F : ℕ → Set (Fin (r - 1) → K)) (k : ℕ) :
    Set (ℙ K (Homogenization K (Fin (r - 1) → K))) :=
  nestedUnion (fun i ↦
    (projGeomMatroid K (Homogenization K (Fin (r - 1) → K))).closure
      ((affGeomMatroidIsoProjDeleteInfty K (Fin (r - 1) → K)).image (F i))) k

/-- Definitional expansion of `standardProjectiveTarget`. -/
theorem standardProjectiveTarget_def (K : Type*) [DivisionRing K] {r : ℕ}
    (F : ℕ → Set (Fin (r - 1) → K)) (k : ℕ) :
    standardProjectiveTarget K F k =
      nestedUnion (fun i ↦
        (projGeomMatroid K (Homogenization K (Fin (r - 1) → K))).closure
          ((affGeomMatroidIsoProjDeleteInfty K (Fin (r - 1) → K)).image (F i))) k := by rfl

/-- Projective closures of a nested affine flat sequence form a nested projective flat sequence,
making `standardProjectiveTarget K F k` a projective flat target. -/
theorem standardProjectiveTarget_isFlatTarget {K : Type*} [Field K] {r k : ℕ}
    {F : ℕ → Set (Fin (r - 1) → K)} (hF : IsNestedFlatSeq (affGeom K r) F k) :
    IsNestedFlatSeq (projGeomMatroid K (Homogenization K (Fin (r - 1) → K)))
      (fun i ↦ (projGeomMatroid K (Homogenization K (Fin (r - 1) → K))).closure
        ((affGeomMatroidIsoProjDeleteInfty K (Fin (r - 1) → K)).image (F i))) k ∧
      IsFlatTarget (projGeomMatroid K (Homogenization K (Fin (r - 1) → K)))
        (standardProjectiveTarget K F k) := by
  let P := Fin (r - 1) → K; let MP := projGeomMatroid K (Homogenization K P)
  let e := affGeomMatroidIsoProjDeleteInfty K P
  have hHP_dim : Module.finrank K (Homogenization K P) = Module.finrank K P + 1 := by
    let eqv : Homogenization K P ≃ₗ[K] P × K :=
      (Homogenization.congr (AffineEquiv.vaddConst K (0 : P)).symm).trans Homogenization.toProd
    rw [eqv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have h0 : MP.closure (e.image (F 0)) = ∅ := by
    rw [hF.zero_eq, e.image_empty]
    exact (simple_iff_isFlat_empty_and_singleton.mp (inferInstance : MP.Simple)).1.closure
  have hseq : IsNestedFlatSeq MP (fun i ↦ MP.closure (e.image (F i))) k := by
    refine isNestedFlatSeq_iff.mpr ⟨h0, ?_,
      fun _ _ hij hjk ↦ MP.closure_subset_closure (e.image_mono (hF.mono hij hjk)),
      fun _ _ ↦ MP.isFlat_closure _⟩
    rw [hF.last_eq, show (affGeom K r).E = (affGeomMatroid K P).E from rfl, e.image_ground]
    refine (eq_of_isFlat_subset_of_rk_eq (MP.isFlat_closure _) (subset_univ _) Subset.rfl ?_).symm
    rw [MP.rk_closure_eq, show (Set.univ : Set _) = MP.E from rfl, rk_ground,
      projGeomMatroid_rk_eq_delete_rk_of_delete_isFlat
        (MP ＼ affGeomInftyHyperplane K P).ground_isFlat,
      rk_ground, ← e.rank_eq, affGeomMatroid_rank_eq_finrank_add_one,
      projGeomMatroid_rank_eq_finrank, hHP_dim]
  exact ⟨hseq, isFlatTarget_iff.mpr ⟨k, _, hseq, standardProjectiveTarget_def K F k⟩⟩

/-- Deleting `affGeomInftyHyperplane` from `standardProjectiveTarget K F k` recovers a matroid
isomorphic to `(affGeom K r) ↾ nestedUnion F k`. -/
theorem standardProjectiveTarget_sdiff_iso {K : Type*} [DivisionRing K] {r k : ℕ}
    {F : ℕ → Set (Fin (r - 1) → K)} (hF : IsNestedFlatSeq (affGeom K r) F k) :
    ((projGeomMatroid K (Homogenization K (Fin (r - 1) → K))) ↾
      (standardProjectiveTarget K F k \ affGeomInftyHyperplane K (Fin (r - 1) → K))).IsIso
      ((affGeom K r) ↾ nestedUnion F k) := by
  let P := Fin (r - 1) → K; let MP := projGeomMatroid K (Homogenization K P)
  let H := affGeomInftyHyperplane K P; let e := affGeomMatroidIsoProjDeleteInfty K P
  have hsdiff : standardProjectiveTarget K F k \ H = e.image (nestedUnion F k) := by
    rw [standardProjectiveTarget_def, ← nestedUnion_sdiff, iso_image_nestedUnion]
    ext y; simp only [mem_nestedUnion_iff]
    refine ⟨fun ⟨i, hi, he, hy⟩ ↦ ⟨i, hi, he, ?_⟩, fun ⟨i, hi, he, hy⟩ ↦ ⟨i, hi, he, ?_⟩⟩
    · rw [projGeomMatroid_closure_sdiff_eq_of_delete_isFlat
        ((e.isFlat_image_iff (subset_univ _)).mpr (hF.isFlat hi)),
        projGeomMatroid_closure_sdiff_eq_of_delete_isFlat
        ((e.isFlat_image_iff (subset_univ _)).mpr (hF.isFlat hi.le))] at hy
      exact hy
    · rw [projGeomMatroid_closure_sdiff_eq_of_delete_isFlat
        ((e.isFlat_image_iff (subset_univ _)).mpr (hF.isFlat hi)),
        projGeomMatroid_closure_sdiff_eq_of_delete_isFlat
        ((e.isFlat_image_iff (subset_univ _)).mpr (hF.isFlat hi.le))]
      exact hy
  have hrr : (MP ＼ H) ↾ (standardProjectiveTarget K F k \ H) =
      MP ↾ (standardProjectiveTarget K F k \ H) := by
    rw [delete_eq_restrict, projGeomMatroid_ground,
      restrict_restrict_eq _ (sdiff_subset_sdiff_left (subset_univ _))]
  exact ⟨(hrr ▸ (hsdiff ▸ e.restrict (subset_univ (nestedUnion F k)))).symm⟩

end StandardTarget

end Papers.arxiv_2307_02423
