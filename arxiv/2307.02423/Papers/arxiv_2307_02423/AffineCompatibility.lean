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

public import Papers.arxiv_2307_02423.Defs
import Mathlib.LinearAlgebra.Projection
import Papers.arxiv_2307_02423.AffinePreliminaries

/-!
# Hyperplane Compatibility and Empty-Flat Counterexamples (arXiv:2307.02423)

This module formalizes the hyperplane compatibility characterization of Section 4.1
(`main.tex`, lines 323–350) of Matthew Mizell and James Oxley
(`arXiv:2307.02423`), together with explicit rank-`3` counterexamples for the source
discrepancies, under
standard Lean axioms.

## Main declarations

- **Hyperplane compatibility and canonical uniqueness (`|K| ≥ 3`)**:
  `Papers.«arxiv-2307.02423».proj_aff_compatibility_of_seq`,
  `Papers.«arxiv-2307.02423».proj_aff_compatibility_exists_iff`,
  `Papers.«arxiv-2307.02423».affTarget_canonical_unique_of_three_le_card`,
  `Papers.«arxiv-2307.02423».proj_aff_compatibility_iff`.
- **Counterexamples for source discrepancies**:
  `Papers.«arxiv-2307.02423».compatibility_canonical_forward_false_pg22`,
  `Papers.«arxiv-2307.02423».projTarget_fullRank_empty_flat_counterexample`,
  `Papers.«arxiv-2307.02423».affTarget_fullRank_empty_flat_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02423`), lines 323–350
(compatibility of an affine target on `PG(r - 1, q) \ H` and a projective target on `H` across a
projective hyperplane `H`), and documents counterexamples for lines 121–126 (`\label{fullrank}`)
and lines 288–305 (`\label{BinaryAffineRank}`, `\label{affinefullrank}`).

-/

public section

namespace Papers.arxiv_2307_02423

open Set Function Matroid
open scoped LinearAlgebra.Projectivization

/-! ### 1. Isomorphism and Flat-Restriction Helpers -/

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

end Helpers

/-! ### 2. Hyperplane Compatibility: Repaired Equivalence and `PG(2, 2)` Disproof -/

section Compatibility

private lemma proj_sdiff_ssubset_of_ssubset {K : Type*} [DivisionRing K] {r : ℕ}
    {A B H : Set (ℙ K (Fin r → K))} (hA : (projGeom K r).IsFlat A)
    (hB : (projGeom K r).IsFlat B) (hH : (projGeom K r).IsFlat H)
    (hAB : A ⊂ B) (hne : (A \ H).Nonempty) : A \ H ⊂ B \ H := by
  refine (sdiff_subset_sdiff_left hAB.subset).ssubset_of_ne fun hEq ↦ ?_
  obtain ⟨UA, rfl⟩ := projGeomMatroid_isFlat_iff.mp hA
  obtain ⟨UB, rfl⟩ := projGeomMatroid_isFlat_iff.mp hB
  obtain ⟨UH, rfl⟩ := projGeomMatroid_isFlat_iff.mp hH
  obtain ⟨p, hpA, hpH⟩ := hne; obtain ⟨q, hqB, hqA⟩ := exists_of_ssubset hAB
  have hqH : q.rep ∈ UH := by_contra fun hqH ↦ hqA ((hEq.symm.subset ⟨hqB, hqH⟩).1)
  have hUAB : UA ≤ UB := by
    rw [← projGeomMatroid_span_rep_setOf_mem UA, ← projGeomMatroid_span_rep_setOf_mem UB]
    exact Submodule.span_mono (Set.image_mono hAB.subset)
  let v := p.rep + q.rep
  have hvA : v ∉ UA := fun hv ↦ hqA (by simpa [v] using UA.sub_mem hv hpA)
  have hvH : v ∉ UH := fun hv ↦ hpH (by simpa [v] using UH.sub_mem hv hqH)
  have hv0 : v ≠ 0 := fun h0 ↦ hvA (h0 ▸ UA.zero_mem)
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
  have hzB : (Projectivization.mk K v hv0).rep ∈ UB :=
    hc ▸ UB.smul_mem c.1 (UB.add_mem (hUAB hpA) hqB)
  have hzA : (Projectivization.mk K v hv0).rep ∉ UA := fun hz ↦
    hvA (inv_smul_smul c v ▸ UA.smul_mem (c⁻¹ : Kˣ).1 (hc.symm ▸ hz))
  have hzH : (Projectivization.mk K v hv0).rep ∉ UH := fun hz ↦
    hvH (inv_smul_smul c v ▸ UH.smul_mem (c⁻¹ : Kˣ).1 (hc.symm ▸ hz))
  exact hzA (hEq.symm.subset ⟨hzB, hzH⟩).1

private lemma proj_closure_sdiff_eq_of_isFlat {K : Type*} [DivisionRing K] {r : ℕ}
    {X H : Set (ℙ K (Fin r → K))} (hX : (projGeom K r).IsFlat X)
    (hH : (projGeom K r).IsFlat H) (hne : (X \ H).Nonempty) :
    (projGeom K r).closure (X \ H) = X := by
  let A := (projGeom K r).closure (X \ H)
  have hAX : A ⊆ X := ((projGeom K r).closure_subset_closure sdiff_subset).trans hX.closure.subset
  have hsub : X \ H ⊆ A \ H :=
    subset_sdiff.mpr ⟨(projGeom K r).subset_closure _ (subset_univ _), disjoint_sdiff_left⟩
  exact hAX.eq_of_not_ssubset fun hss ↦
    (proj_sdiff_ssubset_of_ssubset ((projGeom K r).isFlat_closure _) hX hH hss
      (hne.mono hsub)).ne (Subset.antisymm (sdiff_subset_sdiff_left hAX) hsub)

/-- **Backward Hyperplane Compatibility**: over any field `K`, if `(F, k)` and `(S, t)` satisfy
the initial union flatness and target conditions at `(β, m)` and the stepwise union flatness and
shell monochromaticity conditions above `(β, m)`, then `G \ H` and `G ∩ H` are compatible across
`H` in `projGeom K r`. -/
theorem proj_aff_compatibility_of_seq {K : Type*} [Field K] {r : ℕ}
    {G R H : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hH : (projGeom K r).IsHyperplane H)
    {F : ℕ → Set (ℙ K (Fin r → K))} {k β : ℕ}
    (hF : IsNestedFlatSeq ((projGeom K r) ＼ H) F k) (hGH : G \ H = nestedUnion F k)
    (hβ_le : β ≤ k)
    {S : ℕ → Set (ℙ K (Fin r → K))} {t m : ℕ}
    (hS : IsNestedFlatSeq ((projGeom K r) ↾ H) S t) (hGiH : G ∩ H = nestedUnion S t)
    (hF0_flat : (projGeom K r).IsFlat (F β ∪ S m))
    (hF0_tgt : IsFlatTarget ((projGeom K r) ↾ (F β ∪ S m)) (G ∩ (F β ∪ S m)))
    (ht_eq : t = m + k - β)
    (hstep : ∀ α, 1 ≤ α → α ≤ k - β →
      (projGeom K r).IsFlat (F (β + α) ∪ S (m + α)) ∧
        IsMonochromatic G R ((F (β + α) ∪ S (m + α)) \ (F (β + α - 1) ∪ S (m + α - 1)))) :
    AreCompatibleInHyperplane (projGeom K r) H G := by
  let M := projGeom K r
  let Z : ℕ → Set (ℙ K (Fin r → K)) := fun α ↦ F (β + α) ∪ S (m + α)
  have hZ_flat (α : ℕ) (hα : α ≤ k - β) : M.IsFlat (Z α) := by
    rcases eq_or_lt_of_le (Nat.zero_le α) with rfl | hpos
    · simpa [Z] using hF0_flat
    · exact (hstep α hpos hα).1
  have hZ_tgt : ∀ α ≤ k - β, IsFlatTarget (M ↾ Z α) (G ∩ Z α) := by
    intro α hα; induction α with
    | zero => simpa [Z] using hF0_tgt
    | succ α ih =>
      have hsub : Z α ⊆ Z (α + 1) := union_subset_union
        (hF.mono (by omega) (by omega)) (hS.mono (by omega) (by omega))
      have hmono := (hstep (α + 1) (by omega) hα).2
      rw [show β + (α + 1) - 1 = β + α by omega, show m + (α + 1) - 1 = m + α by omega] at hmono
      exact IsFlatTarget.of_monochromatic_sdiff hc (hZ_flat α (by omega)) (hZ_flat (α + 1) hα)
        hsub (ih (by omega)) hmono
  have hZ_top : Z (k - β) = M.E := by
    dsimp only [Z]
    rw [show β + (k - β) = k by omega, show m + (k - β) = t by omega, hF.last_eq, hS.last_eq,
      delete_ground, restrict_ground_eq, sdiff_union_of_subset hH.subset_ground]
  have hG_tgt : IsFlatTarget M G := by
    have h := hZ_tgt (k - β) le_rfl
    rwa [hZ_top, restrict_ground_eq_self, inter_eq_self_of_subset_left hc.subset_left] at h
  exact areCompatibleInHyperplane_iff.mpr ⟨hH,
    by rw [← delete_eq_restrict]; exact isFlatTarget_iff.mpr ⟨k, F, hF, hGH⟩,
    isFlatTarget_iff.mpr ⟨t, S, hS, hGiH⟩, hG_tgt⟩

/-- **Existential Hyperplane Compatibility Equivalence**: over any field `K`, `G \ H` and `G ∩ H`
are compatible across a hyperplane `H` of `projGeom K r` if and only if there exist a canonical
nested flat sequence `(F, k)` for `G \ H` in `(projGeom K r) ＼ H` (with smallest nonempty index
`β`), a nested flat sequence `(S, t)` for `G ∩ H` in `(projGeom K r) ↾ H`, and `m ≤ t` satisfying
the base-step flatness, rank, and target conditions and stepwise shell conditions. -/
theorem proj_aff_compatibility_exists_iff {K : Type*} [Field K] {r : ℕ}
    {G R H : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hH : (projGeom K r).IsHyperplane H) :
    AreCompatibleInHyperplane (projGeom K r) H G ↔
      ∃ (k β : ℕ) (F : ℕ → Set (ℙ K (Fin r → K))) (t m : ℕ) (S : ℕ → Set (ℙ K (Fin r → K))),
        IsCanonicalNestedFlatSeq ((projGeom K r) ＼ H) F k ∧
        G \ H = nestedUnion F k ∧
        β ≤ k ∧ (F β).Nonempty ∧ (∀ j < β, F j = ∅) ∧
        IsNestedFlatSeq ((projGeom K r) ↾ H) S t ∧
        G ∩ H = nestedUnion S t ∧ m ≤ t ∧
        (projGeom K r).IsFlat (F β ∪ S m) ∧
        ((projGeom K r) ↾ H).rk (S m) + 1 = ((projGeom K r) ＼ H).rk (F β) ∧
        IsFlatTarget ((projGeom K r) ↾ (F β ∪ S m)) (G ∩ (F β ∪ S m)) ∧
        t = m + k - β ∧
        ∀ α, 1 ≤ α → α ≤ k - β →
          (projGeom K r).IsFlat (F (β + α) ∪ S (m + α)) ∧
          IsMonochromatic G R ((F (β + α) ∪ S (m + α)) \ (F (β + α - 1) ∪ S (m + α - 1))) := by
  classical
  let M := projGeom K r
  refine ⟨fun hcomp ↦ ?_, fun ⟨k, β, F, t, m, S, hF, hGH, hβ_le, _, _, hS, hGiH, _,
    hF0_flat, _, hF0_tgt, ht_eq, hstep⟩ ↦
    proj_aff_compatibility_of_seq hc hH hF.isNestedFlatSeq hGH hβ_le hS hGiH
      hF0_flat hF0_tgt ht_eq hstep⟩
  obtain ⟨s, X, hX, hGX⟩ := hcomp.isFlatTarget.exists_canonical
  have hex : ∃ h, h ≤ s ∧ (X h \ H).Nonempty :=
    ⟨s, le_rfl, hX.isNestedFlatSeq.last_eq.symm ▸ exists_of_ssubset hH.ssubset_ground⟩
  let γ := Nat.find hex
  have hγ_le : γ ≤ s := (Nat.find_spec hex).1
  have hXγ_ne : (X γ \ H).Nonempty := (Nat.find_spec hex).2
  have hγ_pos : 1 ≤ γ := by_contra fun h0 ↦ by
    have hγ0 : γ = 0 := by omega
    simp [hγ0, hX.isNestedFlatSeq.zero_eq] at hXγ_ne
  have hX_sub_H (j : ℕ) (hj : j < γ) : X j \ H = ∅ := by_contra fun hne ↦
    Nat.find_min hex hj ⟨hj.le.trans hγ_le, nonempty_iff_ne_empty.mpr hne⟩
  let S : ℕ → Set (ℙ K (Fin r → K)) := fun i ↦ X i ∩ H
  have hS_seq : IsNestedFlatSeq (M ↾ H) S s := isNestedFlatSeq_iff.mpr
    ⟨by simp [S, hX.isNestedFlatSeq.zero_eq], by simp [S, hX.isNestedFlatSeq.last_eq],
      fun i j hij hjs ↦ inter_subset_inter_left H (hX.isNestedFlatSeq.mono hij hjs),
      fun i hi ↦ (restrict_isFlat_iff_of_isFlat hH.isFlat inter_subset_right).mpr
        ((hX.isNestedFlatSeq.isFlat hi).inter hH.isFlat)⟩
  have hGiH : G ∩ H = nestedUnion S s := by rw [hGX, ← nestedUnion_inter]
  have hshell_mono (j : ℕ) (hj : j < s) : IsMonochromatic G R (X (j + 1) \ X j) := by
    by_cases hej : Even j
    · exact isMonochromatic_iff.mpr (Or.inl (hGX ▸ sdiff_subset_nestedUnion_of_even hj hej))
    · refine isMonochromatic_iff.mpr (Or.inr fun x hx ↦ ?_)
      have hdisj := disjoint_sdiff_nestedUnion_of_odd
        (fun a b hab hbk ↦ hX.isNestedFlatSeq.mono hab hbk) hj (Nat.not_even_iff_odd.mp hej)
      exact (hc.mem_or_mem (mem_univ x)).resolve_left
        fun hxG ↦ disjoint_left.mp hdisj hx (hGX ▸ hxG)
  have hdel_empty : (M ＼ H).IsFlat ∅ := by
    rw [isFlat_iff_closure_eq, delete_closure_eq_of_disjoint _ (empty_disjoint H),
      (projGeom_isFlat_empty K r).closure, empty_sdiff]
  let β : ℕ := if Even (γ - 1) then 1 else 2
  have hβ_bounds : 1 ≤ β ∧ β ≤ 2 ∧ β ≤ γ ∧ Even (γ - β) := by
    dsimp only [β]; split_ifs with hev
    · exact ⟨le_rfl, by omega, hγ_pos, hev⟩
    · obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hev
      exact ⟨by omega, le_rfl, by omega, ⟨b, by omega⟩⟩
  obtain ⟨hβ1, hβ2, hβγ, ⟨b, hb⟩⟩ := hβ_bounds
  let k : ℕ := s - γ + β
  let F : ℕ → Set (ℙ K (Fin r → K)) := fun i ↦ if i < β then ∅ else X (γ - β + i) \ H
  have hF_seq : IsNestedFlatSeq (M ＼ H) F k := isNestedFlatSeq_iff.mpr
    ⟨ite_eq_left_iff.mpr fun h ↦ (h hβ1).elim,
      by dsimp only [F]; rw [ite_eq_right_iff.mpr fun h ↦ by omega,
        show γ - β + k = s by omega, hX.isNestedFlatSeq.last_eq, delete_ground],
      fun i j hij hjk ↦ by dsimp only [F]; split_ifs <;>
        [exact Subset.rfl; exact empty_subset _; omega;
          exact sdiff_subset_sdiff_left (hX.isNestedFlatSeq.mono (by omega) (by omega))],
      fun i hi ↦ by dsimp only [F]; split_ifs <;> [exact hdel_empty;
        exact projGeomMatroid_delete_isFlat_sdiff (hX.isNestedFlatSeq.isFlat (by omega)) H]⟩
  have hF_can : IsCanonicalNestedFlatSeq (M ＼ H) F k := by
    refine isCanonicalNestedFlatSeq_iff.mpr ⟨hF_seq, fun i j hi hij hjk ↦ ?_⟩
    dsimp only [F]; by_cases hiβ : i < β
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hiβ).elim, ite_eq_right_iff.mpr fun _ ↦ by omega]
      exact (hXγ_ne.mono (sdiff_subset_sdiff_left
        (hX.isNestedFlatSeq.mono (by omega) (by omega)))).ne_empty.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ (hiβ h).elim, ite_eq_right_iff.mpr fun _ ↦ by omega]
      exact (proj_sdiff_ssubset_of_ssubset (hX.isNestedFlatSeq.isFlat (by omega))
        (hX.isNestedFlatSeq.isFlat (by omega)) hH.isFlat
        (hX.ssubset_of_lt (by omega) (by omega) (by omega))
        (hXγ_ne.mono (sdiff_subset_sdiff_left
          (hX.isNestedFlatSeq.mono (by omega) (by omega))))).ne
  have hF_even (t : ℕ) (he : Even t) (hbt : β ≤ t + 1) :
      F (t + 1) = X (γ - β + t + 1) \ H ∧ F t = X (γ - β + t) \ H := by
    refine ⟨by dsimp only [F]; rw [ite_eq_right_iff.mpr fun _ ↦ by omega,
      show γ - β + (t + 1) = γ - β + t + 1 by omega], ?_⟩
    dsimp only [F]; split_ifs with ht
    · obtain ⟨c, rfl⟩ := he; exact (hX_sub_H (γ - β + (c + c)) (by omega)).symm
    · rfl
  have hGH : G \ H = nestedUnion F k := by
    rw [hGX, ← nestedUnion_sdiff]; ext x; simp only [mem_nestedUnion_iff]; constructor
    · rintro ⟨j, hj, ⟨a, ha⟩, hxj⟩
      have hjge : γ ≤ j + 1 := by_contra fun hlt ↦ by
        rw [hX_sub_H (j + 1) (by omega)] at hxj; exact hxj.1
      have hev_t : Even (j - (γ - β)) := ⟨a - b, by omega⟩
      obtain ⟨hf1, hf0⟩ := hF_even (j - (γ - β)) hev_t (by omega)
      refine ⟨j - (γ - β), by omega, hev_t, ?_⟩
      rwa [hf1, hf0, show γ - β + (j - (γ - β)) = j by omega]
    · rintro ⟨t, ht, ⟨a, ha⟩, hxt⟩
      have hbt : β ≤ t + 1 := by_contra fun hlt ↦ by
        dsimp only [F] at hxt; rw [ite_eq_left_iff.mpr fun _ ↦ by omega] at hxt; exact hxt.1
      obtain ⟨hf1, hf0⟩ := hF_even t ⟨a, ha⟩ hbt
      exact ⟨γ - β + t, by omega, ⟨b + a, by omega⟩, by rwa [hf1, hf0] at hxt⟩
  have hF_eq (α : ℕ) : F (β + α) = X (γ + α) \ H := by
    dsimp only [F]
    rw [ite_eq_right_iff.mpr fun _ ↦ by omega, show γ - β + (β + α) = γ + α by omega]
  have hunion_eq (α : ℕ) : F (β + α) ∪ S (γ + α) = X (γ + α) := by
    rw [hF_eq α]; exact sdiff_union_inter (X (γ + α)) H
  have hFβ : F β = X γ \ H := by simpa using hF_eq 0
  have hcl_Fβ : M.closure (F β) = X γ :=
    hFβ ▸ proj_closure_sdiff_eq_of_isFlat (hX.isNestedFlatSeq.isFlat hγ_le) hH.isFlat hXγ_ne
  have hrk_eq : (M ↾ H).rk (S γ) + 1 = (M ＼ H).rk (F β) := by
    rw [restrict_rk_eq M inter_subset_right, ← hcl_Fβ]
    exact projGeomMatroid_rk_closure_inter_hyperplane_add_one hH
      (hF_can.isNestedFlatSeq.isFlat (by omega)) (hFβ ▸ hXγ_ne)
  refine ⟨k, β, F, s, γ, S, hF_can, hGH, by omega, hFβ ▸ hXγ_ne,
    fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ (h hj).elim, hS_seq, hGiH, hγ_le,
    (hunion_eq 0).symm ▸ hX.isNestedFlatSeq.isFlat hγ_le, hrk_eq,
    (hunion_eq 0).symm ▸ hcomp.isFlatTarget.inter_flat (hX.isNestedFlatSeq.isFlat hγ_le),
    by omega, fun α hα1 hα ↦ ⟨(hunion_eq α).symm ▸ hX.isNestedFlatSeq.isFlat (by omega), ?_⟩⟩
  have hu0 : F (β + α - 1) ∪ S (γ + α - 1) = X (γ + α - 1) := by
    simpa [show β + (α - 1) = β + α - 1 by omega, show γ + (α - 1) = γ + α - 1 by omega]
      using hunion_eq (α - 1)
  rw [hunion_eq α, hu0, show γ + α = (γ + α - 1) + 1 by omega]
  exact hshell_mono (γ + α - 1) (by omega)

private lemma canonical_eq_of_nestedUnion_empty {α : Type*} {M : Matroid α}
    (hne : M.E.Nonempty) {F : ℕ → Set α} {k : ℕ}
    (hF : IsCanonicalNestedFlatSeq M F k) (h0 : nestedUnion F k = ∅) :
    k = 2 ∧ F 0 = ∅ ∧ F 1 = ∅ ∧ F 2 = M.E := by
  have hk1 : 1 ≤ k := hF.isNestedFlatSeq.pos_of_nonempty hne
  have hk2 : 2 ≤ k := by_contra fun hk ↦ by
    obtain rfl : k = 1 := by omega
    have hsub := sdiff_subset_nestedUnion_of_even (F := F) (k := 1) (i := 0) (by omega) ⟨0, rfl⟩
    rw [hF.isNestedFlatSeq.last_eq, hF.isNestedFlatSeq.zero_eq, sdiff_empty, h0] at hsub
    exact hne.ne_empty (subset_empty_iff.mp hsub)
  have hkle2 : k ≤ 2 := by_contra fun hk3 ↦ by
    by_cases hev : Even (k - 1)
    · have hsub := sdiff_subset_nestedUnion_of_even (F := F) (k := k) (i := k - 1) (by omega) hev
      rw [show k - 1 + 1 = k by omega, hF.isNestedFlatSeq.last_eq, h0] at hsub
      exact (exists_of_ssubset (hF.pred_ssubset_ground hne)).elim fun _ hx ↦ hsub hx
    · obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp hev
      have hsub := sdiff_subset_nestedUnion_of_even (F := F) (k := k) (i := k - 2) (by omega)
        ⟨s, by omega⟩
      rw [show k - 2 + 1 = k - 1 by omega, h0] at hsub
      exact (exists_of_ssubset (hF.ssubset_of_lt (i := k - 2) (j := k - 1) (by omega) (by omega)
        (by omega))).elim fun _ hx ↦ hsub hx
  obtain rfl : k = 2 := by omega
  have hsub := sdiff_subset_nestedUnion_of_even (F := F) (k := 2) (i := 0) (by omega) ⟨0, rfl⟩
  rw [hF.isNestedFlatSeq.zero_eq, sdiff_empty, h0] at hsub
  exact ⟨rfl, hF.isNestedFlatSeq.zero_eq, subset_empty_iff.mp hsub, hF.isNestedFlatSeq.last_eq⟩

private lemma canonical_eq_of_nestedUnion_ground {α : Type*} {M : Matroid α}
    (hne : M.E.Nonempty) {F : ℕ → Set α} {k : ℕ}
    (hF : IsCanonicalNestedFlatSeq M F k) (hE : nestedUnion F k = M.E) :
    k = 1 ∧ F 0 = ∅ ∧ F 1 = M.E := by
  have hk1 : 1 ≤ k := hF.isNestedFlatSeq.pos_of_nonempty hne
  have hkle1 : k ≤ 1 := by_contra fun hk2 ↦ by
    have hdisj := disjoint_sdiff_nestedUnion_of_odd
      (fun a b hab hbk ↦ hF.isNestedFlatSeq.mono hab hbk) (i := 1) (by omega) ⟨0, rfl⟩
    rw [hE] at hdisj
    obtain ⟨x, hx2, hx1⟩ := exists_of_ssubset (hF.ssubset_of_lt le_rfl one_lt_two (by omega))
    exact disjoint_left.mp hdisj ⟨hx2, hx1⟩ (hF.isNestedFlatSeq.subset_ground (by omega) hx2)
  obtain rfl : k = 1 := by omega
  exact ⟨rfl, hF.isNestedFlatSeq.zero_eq, hF.isNestedFlatSeq.last_eq⟩

private lemma affTarget_canonical_pred_eq {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) {r k : ℕ} (hr : 1 ≤ r) {F : ℕ → Set (Fin (r - 1) → K)}
    (hF : IsCanonicalNestedFlatSeq (affGeom K r) F k)
    (hG0 : nestedUnion F k ≠ ∅) (hGE : nestedUnion F k ≠ (affGeom K r).E) :
    2 ≤ k ∧ (F (k - 1)).Nonempty ∧ F (k - 1) =
      if (affGeom K r).rk (nestedUnion F k) = r then
        (affGeom K r).closure ((affGeom K r).E \ nestedUnion F k)
      else (affGeom K r).closure (nestedUnion F k) := by
  classical
  let M := affGeom K r; set G := nestedUnion F k
  have hne : M.E.Nonempty := affGeom_ground K r ▸ univ_nonempty
  have hrank : M.rank = r := affGeom_rank K hr
  have hk2 : 2 ≤ k := by_contra fun hk ↦ by
    have hkpos := hF.isNestedFlatSeq.pos_of_nonempty hne
    obtain rfl : k = 1 := by omega
    apply hGE; ext x; simp only [G, mem_nestedUnion_iff]
    exact ⟨fun _ ↦ mem_univ x, fun _ ↦ ⟨0, Nat.zero_lt_one, ⟨0, rfl⟩,
      by simp [hF.isNestedFlatSeq.zero_eq, hF.isNestedFlatSeq.last_eq]⟩⟩
  let A := F (k - 1); let C := F (k - 2)
  have hAf : M.IsFlat A := hF.isNestedFlatSeq.isFlat (by omega)
  have hCf : M.IsFlat C := hF.isNestedFlatSeq.isFlat (by omega)
  have hAss : A ⊂ M.E := hF.pred_ssubset_ground hne
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr fun hA0 ↦ by
    have hk_eq2 : k = 2 := by_contra fun _ ↦
      (exists_of_ssubset (hF.ssubset_of_lt (i := 1) (j := k - 1) le_rfl (by omega)
        (by omega))).elim fun _ hx ↦ by simp [A, hA0] at hx
    subst hk_eq2; apply hG0; ext x; simp only [G, mem_nestedUnion_iff]
    refine ⟨fun ⟨i, hi, ⟨s, hs⟩, hx⟩ ↦ ?_, False.elim⟩
    obtain rfl : i = 0 := by omega
    simp [A, hA0] at hx
  have hCA : C ⊂ A := by
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · simpa [C, hF.isNestedFlatSeq.zero_eq] using hAne.empty_ssubset
    · exact hF.ssubset_of_lt (by omega) (by omega) (by omega)
  have hcl_AC := affGeom_closure_sdiff_eq_of_ssubset hq hCf hAf hCA
  have hcl_EA := affGeom_closure_sdiff_eq_of_ssubset hq hAf M.ground_isFlat hAss
  refine ⟨hk2, hAne, ?_⟩
  by_cases hev : Even (k - 1)
  · obtain ⟨s, hs⟩ := hev
    have hsubG : M.E \ A ⊆ G := by
      have h := sdiff_subset_nestedUnion_of_even (F := F) (k := k) (i := k - 1) (by omega) ⟨s, hs⟩
      rwa [show k - 1 + 1 = k by omega, hF.isNestedFlatSeq.last_eq] at h
    have hrkG : (affGeom K r).rk G = r := le_antisymm ((M.rk_le_rank G).trans_eq hrank) <| by
      have h := M.rk_mono (M.closure_subset_closure hsubG)
      rwa [hcl_EA, M.rk_closure_eq, rk_ground, hrank] at h
    have hdisj := disjoint_sdiff_nestedUnion_of_odd
      (fun a b hab hbk ↦ hF.isNestedFlatSeq.mono hab hbk) (i := k - 2) (by omega)
      ⟨s - 1, by omega⟩
    rw [show k - 2 + 1 = k - 1 by omega] at hdisj
    have hAC_sub : A \ C ⊆ M.E \ G := fun x hx ↦ ⟨mem_univ x, disjoint_left.mp hdisj hx⟩
    have hEG_sub : M.E \ G ⊆ A := fun x ⟨hxE, hxG⟩ ↦ by_contra fun hxA ↦ hxG (hsubG ⟨hxE, hxA⟩)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hrkG).elim]
    exact Subset.antisymm (hcl_AC.symm.subset.trans (M.closure_subset_closure hAC_sub))
      ((M.closure_subset_closure hEG_sub).trans hAf.closure.subset)
  · obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp hev
    have hdisj := disjoint_sdiff_nestedUnion_of_odd
      (fun a b hab hbk ↦ hF.isNestedFlatSeq.mono hab hbk) (i := k - 1) (by omega) ⟨s, hs⟩
    rw [show k - 1 + 1 = k by omega, hF.isNestedFlatSeq.last_eq] at hdisj
    have hG_sub : G ⊆ A := fun x hxG ↦ by_contra fun hxA ↦
      disjoint_left.mp hdisj ⟨mem_univ x, hxA⟩ hxG
    have hrkG_ne : (affGeom K r).rk G ≠ r := ne_of_lt <|
      (M.rk_mono hG_sub).trans_lt ((rk_lt_rank_of_isFlat_ssubset hAf hAss).trans_eq hrank)
    have hAC_sub : A \ C ⊆ G := by
      have h := sdiff_subset_nestedUnion_of_even (F := F) (k := k) (i := k - 2) (by omega)
        ⟨s, by omega⟩
      rwa [show k - 2 + 1 = k - 1 by omega] at h
    rw [ite_eq_right_iff.mpr fun h ↦ (hrkG_ne h).elim]
    exact Subset.antisymm (hcl_AC.symm.subset.trans (M.closure_subset_closure hAC_sub))
      ((M.closure_subset_closure hG_sub).trans hAf.closure.subset)

/-- For `3 ≤ Fintype.card K`, every affine target of `affGeom K r` has a unique canonical nested
sequence of flats. -/
theorem affTarget_canonical_unique_of_three_le_card {K : Type*} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) :
    ∀ {r k₁ k₂ : ℕ} {F₁ F₂ : ℕ → Set (Fin (r - 1) → K)},
      IsCanonicalNestedFlatSeq (affGeom K r) F₁ k₁ →
      IsCanonicalNestedFlatSeq (affGeom K r) F₂ k₂ →
      nestedUnion F₁ k₁ = nestedUnion F₂ k₂ →
      k₁ = k₂ ∧ ∀ i ≤ k₁, F₁ i = F₂ i := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k₁ k₂ F₁ F₂ h₁ h₂ hU
    let M := affGeom K r; set G := nestedUnion F₁ k₁
    have hne : M.E.Nonempty := affGeom_ground K r ▸ univ_nonempty
    by_cases hG0 : G = ∅
    · obtain ⟨rfl, h10, h11, h12⟩ := canonical_eq_of_nestedUnion_empty hne h₁ hG0
      obtain ⟨rfl, h20, h21, h22⟩ := canonical_eq_of_nestedUnion_empty hne h₂ (hU.symm.trans hG0)
      refine ⟨rfl, fun i hi ↦ ?_⟩
      rcases i with _ | _ | i
      · exact h10.trans h20.symm
      · exact h11.trans h21.symm
      · obtain rfl : i = 0 := by omega
        exact h12.trans h22.symm
    · by_cases hGE : G = M.E
      · obtain ⟨rfl, h10, h11⟩ := canonical_eq_of_nestedUnion_ground hne h₁ hGE
        obtain ⟨rfl, h20, h21⟩ := canonical_eq_of_nestedUnion_ground hne h₂ (hU.symm.trans hGE)
        refine ⟨rfl, fun i hi ↦ ?_⟩
        rcases i with _ | i
        · exact h10.trans h20.symm
        · obtain rfl : i = 0 := by omega
          exact h11.trans h21.symm
      · have hr2 : 2 ≤ r := by_contra fun hr1 ↦ by
          obtain ⟨x, hxG⟩ := nonempty_iff_ne_empty.mpr hG0
          obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr
            fun h0 ↦ hGE (Subset.antisymm (subset_univ _) (Set.sdiff_eq_empty.mp h0))
          have hsub : Subsingleton (Fin (r - 1) → K) := by
            rw [show r - 1 = 0 by omega]; infer_instance
          exact hy.2 (hsub.elim x y ▸ hxG)
        obtain ⟨hk1, hAne, hA1⟩ := affTarget_canonical_pred_eq hq (by omega) h₁ hG0 hGE
        obtain ⟨hk2, _, hA2⟩ := affTarget_canonical_pred_eq hq (by omega) h₂ (hU ▸ hG0) (hU ▸ hGE)
        let A := F₁ (k₁ - 1)
        have hAB : A = F₂ (k₂ - 1) := by dsimp only [A]; rw [hA1, hA2, ← hU]
        have hAf : M.IsFlat A := h₁.isNestedFlatSeq.isFlat (by omega)
        let eA := affGeomRestrictIso hAf hAne
        have hdA_lt : M.rk A < r :=
          (rk_lt_rank_of_isFlat_ssubset hAf (h₁.pred_ssubset_ground hne)).trans_eq
            (affGeom_rank K (by omega))
        have htrunc : ∀ {k : ℕ} {F : ℕ → Set (Fin (r - 1) → K)}, 2 ≤ k →
            IsCanonicalNestedFlatSeq M F k → F (k - 1) = A →
            IsCanonicalNestedFlatSeq (M ↾ A) F (k - 1) ∧
              nestedUnion F (k - 1) = nestedUnion F k ∩ A := by
          intro k F hk hF hFA
          refine ⟨isCanonicalNestedFlatSeq_iff.mpr ⟨isNestedFlatSeq_iff.mpr
            ⟨hF.isNestedFlatSeq.zero_eq, by rw [restrict_ground_eq, hFA],
              fun i j hij hjk ↦ hF.isNestedFlatSeq.mono hij (by omega),
              fun i hi ↦ (restrict_isFlat_iff_of_isFlat hAf
                (hFA ▸ hF.isNestedFlatSeq.mono hi (by omega))).mpr
                (hF.isNestedFlatSeq.isFlat (by omega))⟩,
            fun i j hi hij hjk ↦ hF.ne_of_lt hi hij (by omega)⟩, ?_⟩
          have hsucc := nestedUnion_succ F (k - 1)
          rw [show k - 1 + 1 = k by omega] at hsucc
          have hsubA : nestedUnion F (k - 1) ⊆ A :=
            hFA ▸ nestedUnion_subset fun i hi ↦ hF.isNestedFlatSeq.mono hi (by omega)
          ext x; constructor
          · intro hx; refine ⟨?_, hsubA hx⟩
            rw [hsucc]; split_ifs <;> [exact Or.inl hx; exact hx]
          · rintro ⟨hxU, hxA⟩; rw [hsucc] at hxU
            split_ifs at hxU <;> [exact hxU.resolve_right fun h ↦ h.2 (hFA.symm ▸ hxA); exact hxU]
        obtain ⟨h1A, hU1A⟩ := htrunc hk1 h₁ rfl
        obtain ⟨h2A, hU2A⟩ := htrunc hk2 h₂ hAB.symm
        have himgU : nestedUnion (fun i ↦ eA.image (F₁ i)) (k₁ - 1) =
            nestedUnion (fun i ↦ eA.image (F₂ i)) (k₂ - 1) := by
          rw [← iso_image_nestedUnion, ← iso_image_nestedUnion, hU1A, hU2A, ← hU]
        obtain ⟨hk_eq, hF_eq⟩ := ih (M.rk A) hdA_lt
          (iso_isCanonicalNestedFlatSeq_image eA h1A)
          (iso_isCanonicalNestedFlatSeq_image eA h2A) himgU
        obtain rfl : k₁ = k₂ := by omega
        refine ⟨rfl, fun i hi ↦ ?_⟩
        rcases eq_or_lt_of_le hi with rfl | hilt
        · exact h₁.isNestedFlatSeq.last_eq.trans h₂.isNestedFlatSeq.last_eq.symm
        · have h1_sub : F₁ i ⊆ (M ↾ A).E :=
            restrict_ground_eq.symm ▸ h₁.isNestedFlatSeq.mono (by omega) (by omega)
          have h2_sub : F₂ i ⊆ (M ↾ A).E :=
            restrict_ground_eq.symm ▸ (hAB ▸ h₂.isNestedFlatSeq.mono (by omega) (by omega))
          rw [← eA.symm_image_image h1_sub, hF_eq i (by omega), eA.symm_image_image h2_sub]

/-- **Repaired Hyperplane Compatibility Equivalence (`|K| ≥ 3`)**: for `3 ≤ Fintype.card K`, given
any canonical nested flat sequence `(F, k)` of `G \ H` in `(projGeom K r) ＼ H` with smallest
nonempty index `β`, compatibility of `G \ H` and `G ∩ H` across `H` holds if and only if there
exist a (not necessarily canonical) nested flat sequence `(S, t)` of `G ∩ H` in
`(projGeom K r) ↾ H` and `m ≤ t` satisfying the base-step flatness, rank, and target conditions
and stepwise shell conditions. -/
theorem proj_aff_compatibility_iff {K : Type*} [Field K] [Fintype K] {r : ℕ}
    (hq : 3 ≤ Fintype.card K)
    {G R H : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hH : (projGeom K r).IsHyperplane H)
    {F : ℕ → Set (ℙ K (Fin r → K))} {k β : ℕ}
    (hF : IsCanonicalNestedFlatSeq ((projGeom K r) ＼ H) F k) (hGH : G \ H = nestedUnion F k)
    (hβ_le : β ≤ k) (hβ_ne : (F β).Nonempty) (hβ_min : ∀ j < β, F j = ∅) :
    AreCompatibleInHyperplane (projGeom K r) H G ↔
      ∃ (t m : ℕ) (S : ℕ → Set (ℙ K (Fin r → K))),
        IsNestedFlatSeq ((projGeom K r) ↾ H) S t ∧
        G ∩ H = nestedUnion S t ∧ m ≤ t ∧
        (projGeom K r).IsFlat (F β ∪ S m) ∧
        ((projGeom K r) ↾ H).rk (S m) + 1 = ((projGeom K r) ＼ H).rk (F β) ∧
        IsFlatTarget ((projGeom K r) ↾ (F β ∪ S m)) (G ∩ (F β ∪ S m)) ∧
        t = m + k - β ∧
        ∀ α, 1 ≤ α → α ≤ k - β →
          (projGeom K r).IsFlat (F (β + α) ∪ S (m + α)) ∧
          IsMonochromatic G R ((F (β + α) ∪ S (m + α)) \ (F (β + α - 1) ∪ S (m + α - 1))) := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨t, m, S, hS, hGiH, _, hfl0, _, htgt0, ht_eq, hstep⟩ ↦
    proj_aff_compatibility_of_seq hc hH hF.isNestedFlatSeq hGH hβ_le hS hGiH
      hfl0 htgt0 ht_eq hstep⟩
  obtain ⟨k', β', F', t, m, S, hF', hGH', hβ'_le, hβ'_ne, hβ'_min,
    hS, hGiH, hm_le, hfl0, hrk0, htgt0, ht_eq, hstep⟩ :=
    (proj_aff_compatibility_exists_iff hc hH).mp hcomp
  let e := projDeleteHyperplaneIsoAffGeomStd hH
  have hU_img : nestedUnion (fun i ↦ e.image (F i)) k =
      nestedUnion (fun i ↦ e.image (F' i)) k' := by
    rw [← iso_image_nestedUnion, ← iso_image_nestedUnion, ← hGH, ← hGH']
  obtain ⟨hk_eq, hF_img_eq⟩ := affTarget_canonical_unique_of_three_le_card hq
    (iso_isCanonicalNestedFlatSeq_image e hF) (iso_isCanonicalNestedFlatSeq_image e hF') hU_img
  subst hk_eq
  have hF_eq (i : ℕ) (hi : i ≤ k) : F i = F' i := by
    rw [← e.symm_image_image (hF.isNestedFlatSeq.subset_ground hi), hF_img_eq i hi,
      e.symm_image_image (hF'.isNestedFlatSeq.subset_ground hi)]
  have hβ_eq : β = β' := by
    rcases lt_trichotomy β β' with hlt | rfl | hgt
    · exact (hβ_ne.ne_empty (hF_eq β hβ_le ▸ hβ'_min β hlt)).elim
    · rfl
    · exact (hβ'_ne.ne_empty ((hF_eq β' hβ'_le).symm ▸ hβ_min β' hgt)).elim
  subst hβ_eq
  refine ⟨t, m, S, hS, hGiH, hm_le,
    (hF_eq β hβ_le).symm ▸ hfl0, (hF_eq β hβ_le).symm ▸ hrk0, (hF_eq β hβ_le).symm ▸ htgt0,
    ht_eq, fun α hα1 hα ↦ ?_⟩
  rw [hF_eq (β + α) (by omega), hF_eq (β + α - 1) (by omega)]
  exact hstep α hα1 hα

private lemma pg22_isHyperplane_ker {φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hsurj : Function.Surjective φ) :
    (projGeom (ZMod 2) 3).IsHyperplane {x | x.rep ∈ LinearMap.ker φ} := by
  refine projGeomMatroid_isHyperplane_iff.mpr ⟨LinearMap.ker φ, ?_, rfl⟩
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker φ) + 1 = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h; omega
  refine ⟨fun htop ↦ by rw [htop, finrank_top, Module.finrank_fin_fun] at hdim; omega,
    fun W hlt ↦ Submodule.eq_top_of_finrank_eq ?_⟩
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le W
  rw [Module.finrank_fin_fun] at h2 ⊢; omega

/-- **Disproof of Literal Forward Compatibility in `PG(2, 2)`**: there exist a `2`-coloring
`(G, R)` of `projGeom (ZMod 2) 3` and a hyperplane `H` with `AreCompatibleInHyperplane` holding,
a canonical sequence `(S, 1)` for `G ∩ H`, and two canonical sequences `(F₂, 3)` (`β = 2`) and
`(F₁, 2)` (`β = 1`) for `G \ H` such that:
- for `(F₂, 3)` and canonical `(S, 1)`, no `m ≤ 1` satisfies `1 = m + 3 - 2` together with
  `rk (S m) + 1 = rk (F₂ 2)`; and
- for `(F₁, 2)`, no nested flat sequence `(S', t')` of `G ∩ H` and `m ≤ t'` satisfies the
  compatibility shell flatness and monochromaticity conditions, even when `(S', t')` is allowed to
  be non-canonical. -/
theorem compatibility_canonical_forward_false_pg22 :
    ∃ (H G R : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)))
      (F₂ F₁ S : ℕ → Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))),
      TwoColoring (projGeom (ZMod 2) 3) G R ∧
      (projGeom (ZMod 2) 3).IsHyperplane H ∧
      AreCompatibleInHyperplane (projGeom (ZMod 2) 3) H G ∧
      IsCanonicalNestedFlatSeq ((projGeom (ZMod 2) 3) ↾ H) S 1 ∧
      G ∩ H = nestedUnion S 1 ∧
      IsCanonicalNestedFlatSeq ((projGeom (ZMod 2) 3) ＼ H) F₂ 3 ∧
      G \ H = nestedUnion F₂ 3 ∧ (F₂ 2).Nonempty ∧ (∀ j < 2, F₂ j = ∅) ∧
      (¬ ∃ m ≤ 1, 1 = m + 3 - 2 ∧
        ((projGeom (ZMod 2) 3) ↾ H).rk (S m) + 1 = ((projGeom (ZMod 2) 3) ＼ H).rk (F₂ 2)) ∧
      IsCanonicalNestedFlatSeq ((projGeom (ZMod 2) 3) ＼ H) F₁ 2 ∧
      G \ H = nestedUnion F₁ 2 ∧ (F₁ 1).Nonempty ∧ (∀ j < 1, F₁ j = ∅) ∧
      (¬ ∃ (t' m : ℕ) (S' : ℕ → Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))),
        IsNestedFlatSeq ((projGeom (ZMod 2) 3) ↾ H) S' t' ∧ m ≤ t' ∧ t' = m + 2 - 1 ∧
        (projGeom (ZMod 2) 3).IsFlat (F₁ 1 ∪ S' m) ∧
        IsMonochromatic G R ((F₁ 2 ∪ S' (m + 1)) \ (F₁ 1 ∪ S' m))) := by
  classical
  let M := projGeom (ZMod 2) 3
  let φ₀ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 0
  let φ₁ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 1
  let φ₂ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 0 +
      LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 1
  let H : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := {x | x.rep ∈ LinearMap.ker φ₀}
  let L : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := {x | x.rep ∈ LinearMap.ker φ₁}
  let L' : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := {x | x.rep ∈ LinearMap.ker φ₂}
  have hH : M.IsHyperplane H := pg22_isHyperplane_ker fun c ↦ ⟨![c, 0, 0], rfl⟩
  have hL : M.IsHyperplane L := pg22_isHyperplane_ker fun c ↦ ⟨![0, c, 0], rfl⟩
  have hL' : M.IsHyperplane L' := pg22_isHyperplane_ker fun c ↦ ⟨![c, 0, 0], by simp [φ₂]⟩
  have hmk {φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2} {v : Fin 3 → ZMod 2} (hv : v ≠ 0) :
      Projectivization.mk (ZMod 2) v hv ∈ {x | x.rep ∈ LinearMap.ker φ} ↔ φ v = 0 := by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
    change φ (Projectivization.mk (ZMod 2) v hv).rep = 0 ↔ φ v = 0
    rw [← hc, Units.smul_def, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right c.ne_zero]
  have hz2 {a : ZMod 2} (h : a ≠ 0) : a = 1 := by fin_cases a <;> [exact (h rfl).elim; rfl]
  let p := Projectivization.mk (ZMod 2) (![0, 0, 1] : Fin 3 → ZMod 2) (by decide)
  let r₁ := Projectivization.mk (ZMod 2) (![1, 0, 0] : Fin 3 → ZMod 2) (by decide)
  let qG := Projectivization.mk (ZMod 2) (![0, 1, 0] : Fin 3 → ZMod 2) (by decide)
  let g₁ := Projectivization.mk (ZMod 2) (![1, 1, 0] : Fin 3 → ZMod 2) (by decide)
  have hpH : p ∈ H := (hmk _).mpr rfl
  have hpL : p ∈ L := (hmk _).mpr rfl
  have hr₁L : r₁ ∈ L \ H := ⟨(hmk _).mpr rfl, fun h ↦ by have := (hmk _).mp h; revert this; decide⟩
  have hqGH : qG ∈ H \ L := ⟨(hmk _).mpr rfl, fun h ↦ by have := (hmk _).mp h; revert this; decide⟩
  have hqG_notL' : qG ∉ L' := fun h ↦ by have := (hmk _).mp h; revert this; decide
  have hr₁_notL' : r₁ ∉ L' := fun h ↦ by have := (hmk _).mp h; revert this; decide
  have hg₁L' : g₁ ∈ L' \ (H ∪ L) := ⟨(hmk _).mpr (by decide), fun h ↦ h.elim
    (fun h0 ↦ by have := (hmk _).mp h0; revert this; decide)
    (fun h1 ↦ by have := (hmk _).mp h1; revert this; decide)⟩
  have hHL_eq : H ∩ L = {p} := Subset.antisymm (fun x ⟨hx0, hx1⟩ ↦ by
    have h0 : x.rep 0 = 0 := hx0; have h1 : x.rep 1 = 0 := hx1
    have h2 : x.rep 2 = 1 :=
      hz2 fun h20 ↦ x.rep_ne_zero (by ext i; fin_cases i <;> assumption)
    have hrep : x.rep = ![0, 0, 1] := by ext i; fin_cases i <;> assumption
    exact mem_singleton_iff.mpr ((Projectivization.mk_rep x).symm.trans (by simp [p, hrep])))
    (singleton_subset_iff.mpr ⟨hpH, hpL⟩)
  let G : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := {p} ∪ (Set.univ \ L)
  let R : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Set.univ \ G
  have hX_seq : IsNestedFlatSeq M
      (fun i ↦ match i with | 0 => ∅ | 1 => {p} | 2 => L | _ => Set.univ) 3 := by
    refine isNestedFlatSeq_iff.mpr ⟨rfl, rfl, fun i j _ _ ↦ ?_, fun i _ ↦ ?_⟩
    · rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> try omega
      all_goals simp [singleton_subset_iff, hpL]
    · rcases i with _ | _ | _ | _ <;> [exact projGeom_isFlat_empty (ZMod 2) 3;
        exact (simple_iff_isFlat_empty_and_singleton.mp (inferInstance : M.Simple)).2 p
          (mem_univ p); exact hL.isFlat; exact M.ground_isFlat]
  have hG_tgt : IsFlatTarget M G := isFlatTarget_iff.mpr ⟨3, _, hX_seq, by
    ext x; simp only [G, mem_union, mem_singleton_iff, mem_sdiff, mem_univ, true_and,
      mem_nestedUnion_iff]
    refine ⟨fun h ↦ h.elim (fun hxp ↦ ⟨0, by omega, ⟨0, rfl⟩, by simp [hxp]⟩)
      (fun hxL ↦ ⟨2, by omega, ⟨1, rfl⟩, by simp [hxL]⟩), fun ⟨i, hi, ⟨s, hs⟩, hx⟩ ↦ ?_⟩
    obtain rfl | rfl : i = 0 ∨ i = 2 := by omega
    · exact Or.inl (by simpa using hx)
    · exact Or.inr (by simpa using hx)⟩
  have hGiH : G ∩ H = H := Subset.antisymm inter_subset_right fun x hxH ↦
    if hxL : x ∈ L then ⟨Or.inl (mem_singleton_iff.mp (hHL_eq ▸ ⟨hxH, hxL⟩)), hxH⟩
    else ⟨Or.inr ⟨mem_univ x, hxL⟩, hxH⟩
  let S : ℕ → Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := fun i ↦ if i = 0 then ∅ else H
  have hS_can : IsCanonicalNestedFlatSeq (M ↾ H) S 1 := isCanonicalNestedFlatSeq_iff.mpr
    ⟨isNestedFlatSeq_iff.mpr ⟨rfl, rfl, fun _ _ _ _ ↦ by
      dsimp only [S]
      split_ifs <;> [exact Subset.rfl; exact empty_subset _; omega; exact Subset.rfl],
      fun _ _ ↦ by
        dsimp only [S]; split_ifs
        · exact (restrict_isFlat_iff_of_isFlat hH.isFlat (empty_subset H)).mpr
            (projGeom_isFlat_empty _ _)
        · exact restrict_ground_eq (M := M) (R := H) ▸ (M ↾ H).ground_isFlat⟩,
      fun _ _ _ _ _ ↦ by omega⟩
  have hGiH_U : G ∩ H = nestedUnion S 1 := by
    rw [hGiH]; ext x; simp only [mem_nestedUnion_iff, S]
    exact ⟨fun hx ↦ ⟨0, Nat.zero_lt_one, ⟨0, rfl⟩, by simp [hx]⟩,
      fun ⟨i, hi, _, hx⟩ ↦ ((by omega : i = 0) ▸ hx).1⟩
  have hGH_eq : G \ H = L' \ H := by
    ext x; simp only [G, mem_sdiff, mem_union, mem_singleton_iff, mem_univ, true_and]
    refine ⟨fun ⟨hxpL, hxH⟩ ↦ ⟨?_, hxH⟩, fun ⟨hxL', hxH⟩ ↦ ⟨Or.inr fun hxL ↦ ?_, hxH⟩⟩
    · have h0 : x.rep 0 = 1 := hz2 hxH
      have h1 : x.rep 1 = 1 := hz2 (hxpL.resolve_left fun h ↦ hxH (h ▸ hpH))
      change x.rep 0 + x.rep 1 = 0; rw [h0, h1]; decide
    · have hsum : x.rep 0 + x.rep 1 = 0 := hxL'; have h1 : x.rep 1 = 0 := hxL
      rw [h1, add_zero] at hsum; exact hxH hsum
  have hdel_empty : (M ＼ H).IsFlat ∅ := by
    rw [isFlat_iff_closure_eq, delete_closure_eq_of_disjoint _ (empty_disjoint H),
      (projGeom_isFlat_empty _ _).closure, empty_sdiff]
  let F₂ : ℕ → Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
    fun i ↦ match i with | 0 => ∅ | 1 => ∅ | 2 => L \ H | _ => Set.univ \ H
  have hF₂_can : IsCanonicalNestedFlatSeq (M ＼ H) F₂ 3 := by
    refine isCanonicalNestedFlatSeq_iff.mpr ⟨isNestedFlatSeq_iff.mpr ⟨rfl, rfl,
      fun i j _ _ ↦ ?_, fun i _ ↦ ?_⟩, fun i j _ _ _ ↦ ?_⟩
    · rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> try omega
      all_goals simp [F₂, sdiff_subset_sdiff_left (subset_univ L)]
    · rcases i with _ | _ | _ | _ <;> [exact hdel_empty; exact hdel_empty;
        exact projGeomMatroid_delete_isFlat_sdiff hL.isFlat H; exact (M ＼ H).ground_isFlat]
    · rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> try omega
      · exact (Set.Nonempty.ne_empty ⟨r₁, hr₁L⟩).symm
      · exact (Set.Nonempty.ne_empty (⟨r₁, mem_univ r₁, hr₁L.2⟩ : (Set.univ \ H).Nonempty)).symm
      · exact fun hEq ↦ hg₁L'.2 <| Or.inr
          (hEq.symm.subset ⟨mem_univ g₁, fun hgH ↦ hg₁L'.2 (Or.inl hgH)⟩).1
  have hGH_F₂ : G \ H = nestedUnion F₂ 3 := by
    ext x; simp only [G, mem_sdiff, mem_union, mem_singleton_iff, mem_univ, true_and,
      mem_nestedUnion_iff]
    refine ⟨fun ⟨hxpL, hxH⟩ ↦ ⟨2, by omega, ⟨1, rfl⟩, ⟨⟨mem_univ x, hxH⟩,
      fun ⟨hxL, _⟩ ↦ (hxpL.resolve_left fun h ↦ hxH (h ▸ hpH)) hxL⟩⟩,
      fun ⟨i, hi, ⟨s, hs⟩, hx⟩ ↦ ?_⟩
    obtain rfl | rfl : i = 0 ∨ i = 2 := by omega
    · simp [F₂] at hx
    · exact ⟨Or.inr fun hxL ↦ hx.2 ⟨hxL, hx.1.2⟩, hx.1.2⟩
  have hno_F₂ : ¬ ∃ m ≤ 1, 1 = m + 3 - 2 ∧ (M ↾ H).rk (S m) + 1 = (M ＼ H).rk (F₂ 2) := by
    rintro ⟨m, _, hm_eq, hrk_eq⟩; obtain rfl : m = 0 := by omega
    have hrkL := (isHyperplane_iff_rk_add_one_eq_rank.mp hL).2.trans (projGeom_rank (ZMod 2) 3)
    have hrkF2 : (M ＼ H).rk (F₂ 2) = M.rk L := by
      change (M ＼ H).rk (L \ H) = M.rk L
      rw [← projGeomMatroid_rk_eq_delete_rk_of_delete_isFlat
        (projGeomMatroid_delete_isFlat_sdiff hL.isFlat H), ← M.rk_closure_eq,
        proj_closure_sdiff_eq_of_isFlat hL.isFlat hH.isFlat ⟨r₁, hr₁L⟩]
    rw [show S 0 = ∅ from rfl, rk_empty, hrkF2] at hrk_eq; omega
  let F₁ : ℕ → Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
    fun i ↦ match i with | 0 => ∅ | 1 => L' \ H | _ => Set.univ \ H
  have hF₁_can : IsCanonicalNestedFlatSeq (M ＼ H) F₁ 2 := by
    refine isCanonicalNestedFlatSeq_iff.mpr ⟨isNestedFlatSeq_iff.mpr ⟨rfl, rfl,
      fun i j _ _ ↦ ?_, fun i _ ↦ ?_⟩, fun i j _ _ _ ↦ ?_⟩
    · rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> try omega
      all_goals simp [F₁, sdiff_subset_sdiff_left (subset_univ L')]
    · rcases i with _ | _ | _ <;> [exact hdel_empty;
        exact projGeomMatroid_delete_isFlat_sdiff hL'.isFlat H; exact (M ＼ H).ground_isFlat]
    · obtain rfl : i = 1 := by omega
      obtain rfl : j = 2 := by omega
      exact fun hEq ↦ hr₁_notL' (hEq.symm.subset ⟨mem_univ r₁, hr₁L.2⟩).1
  have hGH_F₁ : G \ H = nestedUnion F₁ 2 := by
    rw [hGH_eq]; ext x; simp only [mem_nestedUnion_iff]
    exact ⟨fun hx ↦ ⟨0, by omega, ⟨0, rfl⟩, by simpa [F₁] using hx⟩,
      fun ⟨i, hi, ⟨s, hs⟩, hx⟩ ↦ ((by omega : i = 0) ▸ hx).1⟩
  have hno_F₁ : ¬ ∃ (t' m : ℕ) (S' : ℕ → Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))),
      IsNestedFlatSeq (M ↾ H) S' t' ∧ m ≤ t' ∧ t' = m + 2 - 1 ∧
      M.IsFlat (F₁ 1 ∪ S' m) ∧ IsMonochromatic G R ((F₁ 2 ∪ S' (m + 1)) \ (F₁ 1 ∪ S' m)) := by
    rintro ⟨t', m, S', hS', hmt', ht'_eq, hfl1, hmono⟩
    have hcl := proj_closure_sdiff_eq_of_isFlat hL'.isFlat hH.isFlat
      ⟨g₁, hg₁L'.1, fun h ↦ hg₁L'.2 (Or.inl h)⟩
    have hL'_sub : L' ⊆ F₁ 1 ∪ S' m :=
      hcl ▸ (M.closure_subset_closure subset_union_left).trans hfl1.closure.subset
    have hSm_H : S' m ⊆ H := restrict_ground_eq (M := M) (R := H) ▸ hS'.subset_ground hmt'
    have hr₁_not : r₁ ∉ F₁ 1 ∪ S' m :=
      fun h ↦ h.elim (fun h1 ↦ hr₁_notL' h1.1) (fun h2 ↦ hr₁L.2 (hSm_H h2))
    have hEqL' : F₁ 1 ∪ S' m = L' := ((isHyperplane_def.mp hL').eq_of_subset
      ⟨hfl1, (subset_univ _).ssubset_of_ne fun hEq ↦ hr₁_not (hEq ▸ mem_univ r₁)⟩ hL'_sub).symm
    have htop : F₁ 2 ∪ S' (m + 1) = Set.univ := by
      rw [show m + 1 = t' by omega, hS'.last_eq, restrict_ground_eq]
      exact sdiff_union_of_subset (subset_univ H)
    rw [hEqL', htop] at hmono
    rcases isMonochromatic_iff.mp hmono with hsubG | hsubR
    · exact (hsubG ⟨mem_univ r₁, hr₁_notL'⟩).elim
        (fun hEqp ↦ hr₁L.2 (mem_singleton_iff.mp hEqp ▸ hpH)) (fun h ↦ h.2 hr₁L.1)
    · exact (hsubR ⟨mem_univ qG, hqG_notL'⟩).2 (Or.inr ⟨mem_univ qG, hqGH.2⟩)
  refine ⟨H, G, R, F₂, F₁, S, TwoColoring.of_compl_left (subset_univ G), hH,
    areCompatibleInHyperplane_iff.mpr ⟨hH, hG_tgt.sdiff H, hG_tgt.inter_flat hH.isFlat, hG_tgt⟩,
    hS_can, hGiH_U, hF₂_can, hGH_F₂, ⟨r₁, hr₁L⟩,
    fun j hj ↦ by rcases j with _ | j <;> [rfl; exact (by omega : j = 0) ▸ rfl], hno_F₂,
    hF₁_can, hGH_F₁, ⟨g₁, hg₁L'.1, fun h ↦ hg₁L'.2 (Or.inl h)⟩,
    fun j hj ↦ (by omega : j = 0) ▸ rfl, hno_F₁⟩

end Compatibility

/-! ### 3. Empty-Flat Counterexamples on Rank-`3` Projective and Affine Geometries -/

section EmptyFlatCounterexamples

private lemma singleton_isFlatTarget {α : Type*} {M : Matroid α} [M.Simple] {p : α}
    (hp : p ∈ M.E) : IsFlatTarget M {p} := by
  let E : ℕ → Set α := fun i ↦ match i with | 0 => ∅ | 1 => {p} | _ => M.E
  have hseq : IsNestedFlatSeq M E 2 := isNestedFlatSeq_iff.mpr
    ⟨rfl, rfl, fun i j _ _ ↦ by
      rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> try omega
      all_goals simp [E, singleton_subset_iff, hp],
    fun i _ ↦ by
      rcases i with _ | _ | _ <;>
        [exact (simple_iff_isFlat_empty_and_singleton.mp ‹M.Simple›).1;
         exact (simple_iff_isFlat_empty_and_singleton.mp ‹M.Simple›).2 p hp;
         exact M.ground_isFlat]⟩
  refine isFlatTarget_iff.mpr ⟨2, E, hseq, ?_⟩
  ext x; simp only [mem_singleton_iff, mem_nestedUnion_iff]
  exact ⟨fun hxp ↦ ⟨0, by omega, ⟨0, rfl⟩, by simp [E, hxp]⟩,
    fun ⟨i, hi, ⟨s, hs⟩, hx⟩ ↦ mem_singleton_iff.mp (((by omega : i = 0) ▸ hx).1)⟩

/-- Non-degenerate counterexample on `projGeom (ZMod 2) 3` (`PG(2, 2)`, rank `3`) showing that
without `F.Nonempty`, a projective flat `F` (`F = ∅`) can simultaneously satisfy
`rk (G ∩ F) = rk F` and `rk (R ∩ F) = rk F` (`IsGreenFlat` and `IsRedFlat`) for a `2`-coloring
`(G, R)` with `G` a projective target and both `G` and `R` nonempty. -/
theorem projTarget_fullRank_empty_flat_counterexample :
    (projGeom (ZMod 2) 3).rank = 3 ∧
      ∃ G R F : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)),
        TwoColoring (projGeom (ZMod 2) 3) G R ∧ G.Nonempty ∧ R.Nonempty ∧
        IsFlatTarget (projGeom (ZMod 2) 3) G ∧ (projGeom (ZMod 2) 3).IsFlat F ∧
        (projGeom (ZMod 2) 3).rk (G ∩ F) = (projGeom (ZMod 2) 3).rk F ∧
        (projGeom (ZMod 2) 3).rk (R ∩ F) = (projGeom (ZMod 2) 3).rk F ∧
        ¬ ((IsGreenFlat (projGeom (ZMod 2) 3) G F ∧ ¬ IsRedFlat (projGeom (ZMod 2) 3) R F) ∨
          (IsRedFlat (projGeom (ZMod 2) 3) R F ∧ ¬ IsGreenFlat (projGeom (ZMod 2) 3) G F)) := by
  let M := projGeom (ZMod 2) 3
  let p := Projectivization.mk (ZMod 2) (![1, 0, 0] : Fin 3 → ZMod 2) (by decide)
  let q := Projectivization.mk (ZMod 2) (![0, 1, 0] : Fin 3 → ZMod 2) (by decide)
  have hqp : q ≠ p := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ _ _).mp h
    exact c.ne_zero (by simpa [Units.smul_def] using congr_fun hc 0)
  refine ⟨projGeom_rank (ZMod 2) 3, {p}, Set.univ \ {p}, ∅,
    TwoColoring.of_compl_left (subset_univ {p}), ⟨p, rfl⟩, ⟨q, mem_univ q, hqp⟩,
    singleton_isFlatTarget (mem_univ p), projGeom_isFlat_empty (ZMod 2) 3,
    by simp, by simp, ?_⟩
  have hGr : IsGreenFlat M {p} ∅ := isGreenFlat_iff.mpr ⟨projGeom_isFlat_empty (ZMod 2) 3, by simp⟩
  have hRd : IsRedFlat M (Set.univ \ {p}) ∅ :=
    isRedFlat_iff.mpr ⟨projGeom_isFlat_empty (ZMod 2) 3, by simp⟩
  exact fun h ↦ h.elim (fun ⟨_, hn⟩ ↦ hn hRd) (fun ⟨_, hn⟩ ↦ hn hGr)

private lemma affGeom_empty_flat_witness (K : Type*) [DivisionRing K] :
    (affGeom K 3).rank = 3 ∧
      ∃ G R F : Set (Fin (3 - 1) → K),
        TwoColoring (affGeom K 3) G R ∧ G.Nonempty ∧ R.Nonempty ∧
        IsFlatTarget (affGeom K 3) G ∧ (affGeom K 3).IsFlat F ∧
        (affGeom K 3).rk (G ∩ F) = (affGeom K 3).rk F ∧
        (affGeom K 3).rk (R ∩ F) = (affGeom K 3).rk F ∧
        (affGeom K 3).rk (G ∩ F) + 1 ≠ (affGeom K 3).rk F ∧
        ¬ IsHalfGreenHalfRedFlat (affGeom K 3) G R F ∧
        IsGreenFlat (affGeom K 3) G F ∧ IsRedFlat (affGeom K 3) R F := by
  let p : Fin (3 - 1) → K := 0
  let q : Fin (3 - 1) → K := fun _ ↦ 1
  have hqp : q ≠ p := fun h ↦ one_ne_zero (congr_fun h 0)
  have hF : (affGeom K 3).IsFlat ∅ := affGeom_isFlat_empty K 3
  exact ⟨affGeom_rank K (by omega), {p}, Set.univ \ {p}, ∅,
    TwoColoring.of_compl_left (subset_univ {p}), ⟨p, rfl⟩, ⟨q, mem_univ q, hqp⟩,
    singleton_isFlatTarget (mem_univ p), hF, by simp, by simp, by simp,
    fun h ↦ by have := h.one_le_rk; simp at this,
    isGreenFlat_iff.mpr ⟨hF, by simp⟩, isRedFlat_iff.mpr ⟨hF, by simp⟩⟩

/-- Non-degenerate counterexamples on `affGeom (ZMod 2) 3` (`AG(2, 2)`, rank `3`) and
`affGeom (ZMod 3) 3` (`AG(2, 3)`, rank `3`, `Fintype.card (ZMod 3) = 3`) showing that without
`F.Nonempty`, an affine flat `F` (`F = ∅`) refutes both the binary affine rank dichotomy (neither
exclusively green/red nor `rk (G ∩ F) + 1 = rk F`) and the `q`-ary affine full-rank dichotomy
(`G ∩ F` and `R ∩ F` both have rank `rk F = 0`) for `2`-colorings with both colors nonempty. -/
theorem affTarget_fullRank_empty_flat_counterexample :
    ((affGeom (ZMod 2) 3).rank = 3 ∧
      ∃ G R F : Set (Fin (3 - 1) → ZMod 2),
        TwoColoring (affGeom (ZMod 2) 3) G R ∧ G.Nonempty ∧ R.Nonempty ∧
        IsFlatTarget (affGeom (ZMod 2) 3) G ∧ (affGeom (ZMod 2) 3).IsFlat F ∧
        (affGeom (ZMod 2) 3).rk (G ∩ F) = (affGeom (ZMod 2) 3).rk F ∧
        (affGeom (ZMod 2) 3).rk (R ∩ F) = (affGeom (ZMod 2) 3).rk F ∧
        (affGeom (ZMod 2) 3).rk (G ∩ F) + 1 ≠ (affGeom (ZMod 2) 3).rk F ∧
        ¬ ((IsGreenFlat (affGeom (ZMod 2) 3) G F ∧ ¬ IsRedFlat (affGeom (ZMod 2) 3) R F) ∨
          (IsRedFlat (affGeom (ZMod 2) 3) R F ∧ ¬ IsGreenFlat (affGeom (ZMod 2) 3) G F) ∨
          IsHalfGreenHalfRedFlat (affGeom (ZMod 2) 3) G R F)) ∧
    ((affGeom (ZMod 3) 3).rank = 3 ∧ Fintype.card (ZMod 3) = 3 ∧
      ∃ G R F : Set (Fin (3 - 1) → ZMod 3),
        TwoColoring (affGeom (ZMod 3) 3) G R ∧ G.Nonempty ∧ R.Nonempty ∧
        IsFlatTarget (affGeom (ZMod 3) 3) G ∧ (affGeom (ZMod 3) 3).IsFlat F ∧
        (affGeom (ZMod 3) 3).rk (G ∩ F) = (affGeom (ZMod 3) 3).rk F ∧
        (affGeom (ZMod 3) 3).rk (R ∩ F) = (affGeom (ZMod 3) 3).rk F ∧
        ¬ ((IsGreenFlat (affGeom (ZMod 3) 3) G F ∧ ¬ IsRedFlat (affGeom (ZMod 3) 3) R F) ∨
          (IsRedFlat (affGeom (ZMod 3) 3) R F ∧ ¬ IsGreenFlat (affGeom (ZMod 3) 3) G F))) := by
  obtain ⟨hr2, G₂, R₂, F₂, hc2, hG2, hR2, ht2, hF2, hrkG2, hrkR2, hne2, hnh2, hGr2, hRd2⟩ :=
    affGeom_empty_flat_witness (ZMod 2)
  obtain ⟨hr3, G₃, R₃, F₃, hc3, hG3, hR3, ht3, hF3, hrkG3, hrkR3, _, _, hGr3, hRd3⟩ :=
    affGeom_empty_flat_witness (ZMod 3)
  refine ⟨⟨hr2, G₂, R₂, F₂, hc2, hG2, hR2, ht2, hF2, hrkG2, hrkR2, hne2, ?_⟩,
    ⟨hr3, ZMod.card 3, G₃, R₃, F₃, hc3, hG3, hR3, ht3, hF3, hrkG3, hrkR3, ?_⟩⟩
  · rintro (⟨_, hn⟩ | ⟨_, hn⟩ | hh)
    · exact hn hRd2
    · exact hn hGr2
    · exact hnh2 hh
  · rintro (⟨_, hn⟩ | ⟨_, hn⟩)
    · exact hn hRd3
    · exact hn hGr3

end EmptyFlatCounterexamples

end Papers.arxiv_2307_02423
