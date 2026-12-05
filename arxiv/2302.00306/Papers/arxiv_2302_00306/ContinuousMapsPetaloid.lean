module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Uniqueness and homogeneity
   of non-separable Urysohn universal ultrametric spaces", arXiv:2302.00306,
   https://arxiv.org/abs/2302.00306. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00306.ContinuousMaps

/-!
# Petaloid structure on $(C_0(\Gamma, R), \triangledown)$ (Section 4, Example (1))

This module formalizes Theorem `thm:petaloidexam` (1) of Yoshito Ishiki, *Uniqueness and
homogeneity of non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306`), showing
that `(C₀(Γ, R), ▽)` is an $R$-petaloid ultrametric space with pieces
`Π_{C₀(Γ, R)}(S) = C₀(Γ, S)`.

## Main declarations

* `continuousMapZeroSubspace`: the $S$-piece `Π_{C₀(Γ, R)}(S) = C₀(Γ, S)` for `S ∈ TEN(R)`.
* `continuousMapZeroSubspaceEquiv`: canonical isometric bijection `Π_{C₀(Γ, R)}(S) ≃ᵢ C₀(Γ, S)`.
* `continuousMapZeroInfDist_mem`: distance from `f ∈ C₀(Γ, T)` to `C₀(Γ, S)` lies in
  `(T \ S) ∪ {0}` (`Unique.tex`, lines 1806–1835).
* `isPetaloid_continuousMapZero` (`thm:petaloidexam` (1)): `(C₀(Γ, R), ▽)` is $R$-petaloid.

## Source correspondence

* Theorem `thm:petaloidexam` (1) (`Unique.tex`, lines 1732, 1806–1835):
  `isPetaloid_continuousMapZero`.

## Formalization Notes

See `README.md#formalization-notes` for a note on the clopen-partition construction in
`Unique.tex`, lines 1814–1828 (`f⁻¹([0, r])` is a singleton when `|f⁻¹([0, r])| = 1`, so it
splits into two nonempty clopen subsets `A, B` whenever `|f⁻¹([0, r])| ≥ 2`, and otherwise we
modify `f` at a single point of `f⁻¹((r, ∞))` to produce `0` and `r`).
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

/-- The $S$-piece `Π_{C₀(Γ, R)}(S) = C₀(Γ, S)` inside `C₀(Γ, R)` for `S ∈ TEN(R)`. -/
def continuousMapZeroSubspace {R : Set ℝ} (hR : IsRangeSet R) (S : tenuousRangeSubsets R) :
    Set (ContinuousMapZero hR) :=
  { f : ContinuousMapZero hR | ∀ x : CantorSpace, (f.toFun x).1 ∈ S.1 }

/-- Canonical isometric bijection between `continuousMapZeroSubspace hR S` and
`ContinuousMapZero hS`. -/
noncomputable def continuousMapZeroSubspaceEquiv {R : Set ℝ} (hR : IsRangeSet R)
    (S : tenuousRangeSubsets R) :
    @IsometryEquiv ↑(continuousMapZeroSubspace hR S)
      (ContinuousMapZero (mem_tenuousRangeSubsets_iff.mp S.2).2.1)
      (@Subtype.metricSpace (ContinuousMapZero hR) (fun f ↦ f ∈ continuousMapZeroSubspace hR S)
        (metricSpaceContinuousMapZero hR)).toPseudoEMetricSpace
      (metricSpaceContinuousMapZero
        (mem_tenuousRangeSubsets_iff.mp S.2).2.1).toPseudoEMetricSpace := by
  classical
  have hSR : S.1 ⊆ R := (mem_tenuousRangeSubsets_iff.mp S.2).1
  have hS_rng : IsRangeSet S.1 := (mem_tenuousRangeSubsets_iff.mp S.2).2.1
  let instM := metricSpaceContinuousMapZero hR
  let mS := metricSpaceContinuousMapZero hS_rng
  let toF : ↑(continuousMapZeroSubspace hR S) → ContinuousMapZero hS_rng := fun f ↦
    ContinuousMapZero.ofClopenTenuous hS_rng (fun x ↦ ⟨(f.1.toFun x).1, f.2 x⟩)
      f.1.zero_mem_range f.1.isTenuous_range
      (fun s hs0 ↦ by
        have heq : { x : CantorSpace | (⟨(f.1.toFun x).1, f.2 x⟩ : S.1) = s } =
            { x : CantorSpace | f.1.toFun x = ⟨s.1, hSR s.2⟩ } := by
          ext x; simp [Subtype.ext_iff]
        rw [heq]
        exact f.1.isClopen_fiber ⟨s.1, hSR s.2⟩ hs0)
  let invF : ContinuousMapZero hS_rng → ↑(continuousMapZeroSubspace hR S) := fun g ↦
    ⟨ContinuousMapZero.ofClopenTenuous hR (fun x ↦ ⟨(g.toFun x).1, hSR (g.toFun x).2⟩)
      g.zero_mem_range g.isTenuous_range
      (fun r hr0 ↦ by
        by_cases hrS : r.1 ∈ S.1
        · have heq : { x : CantorSpace | (⟨(g.toFun x).1, hSR (g.toFun x).2⟩ : R) = r } =
              { x : CantorSpace | g.toFun x = ⟨r.1, hrS⟩ } := by
            ext x; simp [Subtype.ext_iff]
          rw [heq]
          exact g.isClopen_fiber ⟨r.1, hrS⟩ hr0
        · have heq : { x : CantorSpace | (⟨(g.toFun x).1, hSR (g.toFun x).2⟩ : R) = r } = ∅ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro h
            exact hrS ((congrArg Subtype.val h) ▸ (g.toFun x).2)
          rw [heq]
          exact isClopen_empty),
     fun x ↦ by
       rw [ContinuousMapZero.ofClopenTenuous_toFun]
       exact (g.toFun x).2⟩
  have hleft : Function.LeftInverse invF toF := by
    intro f
    apply Subtype.ext
    ext x
    simp only [toF, invF, ContinuousMapZero.ofClopenTenuous_toFun]
  have hright : Function.RightInverse invF toF := by
    intro g
    ext x
    simp only [toF, invF, ContinuousMapZero.ofClopenTenuous_toFun]
  have hiso : Isometry toF := by
    refine Isometry.of_dist_eq fun f₁ f₂ ↦ ?_
    change @dist (ContinuousMapZero hS_rng) mS.toDist (toF f₁) (toF f₂) =
      @dist (ContinuousMapZero hR) instM.toDist f₁.1 f₂.1
    rw [metricSpaceContinuousMapZero_dist, metricSpaceContinuousMapZero_dist]
    by_cases hf12 : f₁ = f₂
    · subst hf12
      rw [continuousMapZeroDist_eq_zero_of_eq, continuousMapZeroDist_eq_zero_of_eq]
    · have hto_ne : toF f₁ ≠ toF f₂ := fun h ↦ hf12 (hleft f₁ ▸ hleft f₂ ▸ congrArg invF h)
      have hf12_val : f₁.1 ≠ f₂.1 := fun h ↦ hf12 (Subtype.ext h)
      have h1 := @continuousMapZeroDist_isGreatest S.1 hS_rng (toF f₁) (toF f₂) hto_ne
      have h2 := @continuousMapZeroDist_isGreatest R hR f₁.1 f₂.1 hf12_val
      have hset : continuousMapZeroDiffSet (toF f₁) (toF f₂) =
          continuousMapZeroDiffSet f₁.1 f₂.1 := by
        ext r
        simp only [mem_continuousMapZeroDiffSet_iff, toF,
          ContinuousMapZero.ofClopenTenuous_toFun, ne_eq, Subtype.ext_iff]
      rw [hset] at h1
      exact h1.unique h2
  exact ⟨⟨toF, invF, hleft, hright⟩, hiso⟩

/-- Property `(P4)` for `C₀(Γ, R)` (`Unique.tex`, lines 1806–1835): for `S, T ∈ TEN(R)` and
`f ∈ C₀(Γ, T)`, `infDist f C₀(Γ, S) ∈ (T \ S) ∪ {0}`. -/
theorem continuousMapZeroInfDist_mem {R : Set ℝ} (hR : IsRangeSet R)
    (S T : tenuousRangeSubsets R) (f : ContinuousMapZero hR)
    (hfT : f ∈ continuousMapZeroSubspace hR T) :
    @Metric.infDist (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR).toPseudoMetricSpace
      f (continuousMapZeroSubspace hR S) ∈ insert (0 : ℝ) (T.1 \ S.1) := by
  let _ := metricSpaceContinuousMapZero hR
  have _ := isUltrametricDist_continuousMapZero hR
  let ImF : Set ℝ := Set.range (fun x : CantorSpace ↦ (f.toFun x).1)
  have hIm_nonneg : ImF ⊆ Set.Ici 0 := by
    rintro _ ⟨x, rfl⟩; exact hR.nonneg (f.toFun x).2
  have hIm_sub_T : ImF ⊆ T.1 := by
    rintro _ ⟨x, rfl⟩; exact hfT x
  by_cases hsub : ImF ⊆ S.1
  · have hfS : f ∈ continuousMapZeroSubspace hR S := fun x ↦ hsub ⟨x, rfl⟩
    rw [Metric.infDist_zero_of_mem hfS]
    exact Or.inl rfl
  · have hdiff_ne : (ImF \ S.1).Nonempty := Set.sdiff_nonempty.mpr hsub
    have hins_nonneg : insert (0 : ℝ) (ImF \ S.1) ⊆ Set.Ici 0 :=
      Set.insert_subset le_rfl (Set.sdiff_subset.trans hIm_nonneg)
    have hins_ten : IsTenuous (insert (0 : ℝ) (ImF \ S.1)) :=
      f.isTenuous_range.rangeSubset hIm_nonneg
        (Set.insert_subset f.zero_mem_range Set.sdiff_subset) (Or.inl rfl)
    obtain ⟨r, _, hr_ins_max⟩ :=
      exists_isGreatest_of_isTenuous hins_ten hins_nonneg Set.Subset.rfl ⟨0, Or.inl rfl⟩
    obtain ⟨y₀, hy₀_diff⟩ := hdiff_ne
    have hy₀_ne0 : y₀ ≠ 0 := fun h0 ↦
      hy₀_diff.2 (h0 ▸ (mem_tenuousRangeSubsets_iff.mp S.2).2.1.zero_mem)
    have hy₀_pos : 0 < y₀ := lt_of_le_of_ne (hIm_nonneg hy₀_diff.1) hy₀_ne0.symm
    have hr_pos : 0 < r := lt_of_lt_of_le hy₀_pos (hr_ins_max.2 (Or.inr hy₀_diff))
    have hr_ne0 : r ≠ 0 := hr_pos.ne'
    have hr_diff : r ∈ ImF \ S.1 := by
      rcases hr_ins_max.1 with rfl | hr_d
      · exact (hr_ne0 rfl).elim
      · exact hr_d
    rcases hr_diff with ⟨⟨xr, hxr_eq⟩, hr_notS⟩
    have hxr_eq' : (f.toFun xr).1 = r := hxr_eq
    let g_fun : CantorSpace → R := fun x ↦
      if r < (f.toFun x).1 then f.toFun x else ⟨0, hR.zero_mem⟩
    obtain ⟨z₀, hz₀⟩ := f.zero_mem_range
    have hz₀' : (f.toFun z₀).1 = 0 := hz₀
    have hg_zero : (0 : ℝ) ∈ Set.range (fun x ↦ (g_fun x).1) := by
      refine ⟨z₀, ?_⟩
      dsimp [g_fun]
      rw [ite_eq_right (by linarith [hz₀'])]
    have hg_ten : IsTenuous (Set.range (fun x ↦ (g_fun x).1)) := by
      refine f.isTenuous_range.rangeSubset hIm_nonneg ?_ hg_zero
      rintro _ ⟨x, rfl⟩
      dsimp [g_fun]
      split_ifs
      · exact ⟨x, rfl⟩
      · exact f.zero_mem_range
    have hg_clopen : ∀ v : R, v.1 ≠ 0 → IsClopen { x : CantorSpace | g_fun x = v } := by
      intro v hv0
      by_cases hvr : r < v.1
      · have heq : { x : CantorSpace | g_fun x = v } = { x : CantorSpace | f.toFun x = v } := by
          ext x
          simp only [Set.mem_ofPred_eq, g_fun]
          split_ifs with hgt
          · rfl
          · refine ⟨fun h0 ↦ (hv0 (congrArg Subtype.val h0).symm).elim, fun hfv ↦ ?_⟩
            rw [hfv] at hgt
            exact (hgt hvr).elim
        rw [heq]
        exact f.isClopen_fiber v hv0
      · have heq : { x : CantorSpace | g_fun x = v } = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, g_fun]
          split_ifs with hgt
          · intro hfv
            rw [hfv] at hgt
            exact hvr hgt
          · intro h0
            exact hv0 (congrArg Subtype.val h0).symm
        rw [heq]
        exact isClopen_empty
    let g : ContinuousMapZero hR :=
      ContinuousMapZero.ofClopenTenuous hR g_fun hg_zero hg_ten hg_clopen
    have hgS : g ∈ continuousMapZeroSubspace hR S := by
      intro x
      dsimp [g]
      rw [ContinuousMapZero.ofClopenTenuous_toFun]
      dsimp [g_fun]
      split_ifs with hgt
      · by_contra hxS
        exact not_lt_of_ge (hr_ins_max.2 (Or.inr ⟨⟨x, rfl⟩, hxS⟩)) hgt
      · exact (mem_tenuousRangeSubsets_iff.mp S.2).2.1.zero_mem
    have hfg_dist : dist f g = r := by
      rw [metricSpaceContinuousMapZero_dist]
      have hr_mem_R0 : r ∈ R \ {0} := ⟨by rw [← hxr_eq']; exact (f.toFun xr).2, hr_ne0⟩
      refine ((continuousMapZeroDist_eq_iff hr_mem_R0 f g).mpr ⟨?_, ?_⟩).symm
      · have hg_xr : (g.toFun xr).1 = 0 := by
          dsimp [g]
          rw [ContinuousMapZero.ofClopenTenuous_toFun]
          dsimp [g_fun]
          rw [ite_eq_right (by linarith [hxr_eq'])]
        refine ⟨xr, fun h ↦ hr_ne0 (hxr_eq'.symm.trans ((congrArg Subtype.val h).trans hg_xr)), ?_⟩
        rw [hg_xr, hxr_eq', max_eq_left hr_pos.le]
      · intro x hgt
        have hfx_gt : r < (f.toFun x).1 := by
          rcases lt_max_iff.mp hgt with h | h
          · exact h
          · dsimp [g] at h
            rw [ContinuousMapZero.ofClopenTenuous_toFun] at h
            dsimp [g_fun] at h
            split_ifs at h with hgt'
            · exact hgt'
            · linarith
        apply Subtype.ext
        dsimp [g]
        rw [ContinuousMapZero.ofClopenTenuous_toFun]
        dsimp [g_fun]
        rw [ite_eq_left hfx_gt]
    have hinf_eq : Metric.infDist f (continuousMapZeroSubspace hR S) = r := by
      apply le_antisymm
      · exact (Metric.infDist_le_dist_of_mem hgS).trans hfg_dist.le
      · refine (Metric.le_infDist ⟨g, hgS⟩).mpr fun h hhS ↦ ?_
        have hfh_ne : f ≠ h := fun heq ↦ hr_notS (by rw [← hxr_eq', heq]; exact hhS xr)
        have hfh_ne_xr : f.toFun xr ≠ h.toFun xr := fun heq ↦
          hr_notS (by rw [← hxr_eq', congrArg Subtype.val heq]; exact hhS xr)
        have hle := (continuousMapZeroDist_isGreatest hfh_ne).2 ⟨xr, hfh_ne_xr, rfl⟩
        rw [metricSpaceContinuousMapZero_dist, ← hxr_eq']
        exact (le_max_left _ _).trans hle
    rw [hinf_eq]
    exact Or.inr ⟨hIm_sub_T ⟨xr, hxr_eq⟩, hr_notS⟩

/-- **Theorem `thm:petaloidexam` (1) (`Unique.tex`, lines 1732, 1806–1835)**:
For every range set `R` (in particular, every uncountable range set), `(C₀(Γ, R), ▽)` is
$R$-petaloid. -/
theorem isPetaloid_continuousMapZero {R : Set ℝ} (hR : IsRangeSet R) :
    @IsPetaloid R (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR) := by
  let _ := metricSpaceContinuousMapZero hR
  rw [isPetaloid_iff]
  refine ⟨isUltrametricDist_continuousMapZero hR, isRValuedDist_continuousMapZero hR, ⟨?_⟩⟩
  refine
    { piece := continuousMapZeroSubspace hR
      urysohn := fun S ↦
        @IsUrysohnUniversalUltrametric.of_isometryEquiv S.1 ↑(continuousMapZeroSubspace hR S)
          (ContinuousMapZero (mem_tenuousRangeSubsets_iff.mp S.2).2.1) _
          (metricSpaceContinuousMapZero (mem_tenuousRangeSubsets_iff.mp S.2).2.1)
          (continuousMapZeroSubspaceEquiv hR S)
          (isUrysohnUniversalUltrametric_continuousMapZero
            (mem_tenuousRangeSubsets_iff.mp S.2).2.1
            (mem_tenuousRangeSubsets_iff.mp S.2).2.2.countable)
      iUnion_eq := by
        ext f
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        let S_f : tenuousRangeSubsets R := ⟨Set.range (fun x ↦ (f.toFun x).1), by
          rw [mem_tenuousRangeSubsets_iff]
          have hsubR : Set.range (fun x ↦ (f.toFun x).1) ⊆ R := by
            rintro _ ⟨x, rfl⟩; exact (f.toFun x).2
          refine ⟨hsubR, isRangeSet_iff.mpr ⟨hsubR.trans (isRangeSet_iff.mp hR).1,
            f.zero_mem_range⟩, f.isTenuous_range⟩⟩
        exact ⟨S_f, fun x ↦ ⟨x, rfl⟩⟩
      inter_eq := fun S T ↦ by
        ext f
        simp only [continuousMapZeroSubspace, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hS, hT⟩ x ↦ ⟨hS x, hT x⟩,
          fun hST ↦ ⟨fun x ↦ (hST x).1, fun x ↦ (hST x).2⟩⟩
      infDist_mem := fun S T f hfT ↦ continuousMapZeroInfDist_mem hR S T f hfT }

end Papers.arxiv_2302_00306
