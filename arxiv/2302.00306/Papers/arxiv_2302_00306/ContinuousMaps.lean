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

public import Papers.arxiv_2302_00306.CofunctionSpace

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sequences

/-!
# Spaces of continuous maps into nearly discrete range sets $(C_0(\Gamma, R), \triangledown)$

This module formalizes Example (1) in Section 4 of Yoshito Ishiki, *Uniqueness and homogeneity of
non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306`): the space
`(C₀(Γ, R), ▽)` of continuous maps `f : Γ → (R, α_R)` from the Cantor space `Γ = ℕ → Bool` into a
range set `R` equipped with the nearly discrete ultrametric `α_R(x, y) = x ∨ y` (`x ≠ y`) such
that `0 ∈ f(Γ)`, endowed with the ultrametric `▽`.

## Main declarations

* `nearlyDiscreteMetricSpace`, `isUltrametricDist_nearlyDiscrete`: the nearly discrete ultrametric
  `α_R` on a range set `R`.
* `CantorSpace`, `ContinuousMapZero`: the Cantor space `ℕ → Bool` and the space `C₀(Γ, R)`.
* `continuousMapZeroDist_eq_iff`: characterization of `r = ▽(f, g)` (`Cor. 2.17`).
* `isUrysohnUniversalUltrametric_continuousMapZero` (`thm:univ4` (1)): `(C₀(Γ, R), ▽)` is an
  $R$-Urysohn universal ultrametric space (and separable when `R` is countable).
* `isPetaloid_continuousMapZero` (`thm:petaloidexam` (1)): `(C₀(Γ, R), ▽)` is $R$-petaloid with
  pieces `Π_{C₀(Γ, R)}(S) = C₀(Γ, S)`.

## Source correspondence

* Section 4 (`Unique.tex`, lines 1590–1613): `nearlyDiscreteMetricSpace`, `ContinuousMapZero`,
  `continuousMapZeroDist`.
* Theorem `thm:univ4` (1) (`Unique.tex`, lines 1678–1684):
  `isUrysohnUniversalUltrametric_continuousMapZero`.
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

/-- The Cantor space `Γ = ℕ → Bool` equipped with the product topology. -/
abbrev CantorSpace := ℕ → Bool

/-- **Section 4 (`Unique.tex`, lines 1592–1596)**:
The nearly discrete distance `α_R(x, y) = max x y` if `x ≠ y`, and `0` otherwise. -/
noncomputable def nearlyDiscreteDist {R : Set ℝ} (x y : R) : ℝ :=
  if x = y then 0 else max x.1 y.1

lemma nearlyDiscreteDist_triangle_max {R : Set ℝ} (hR : IsRangeSet R) (x y z : R) :
    nearlyDiscreteDist x z ≤ max (nearlyDiscreteDist x y) (nearlyDiscreteDist y z) := by
  classical
  by_cases hxz : x = z
  · dsimp [nearlyDiscreteDist]
    rw [ite_eq_left hxz]
    refine le_max_of_le_left ?_
    split_ifs
    · exact le_rfl
    · exact le_max_of_le_left (hR.nonneg x.2)
  · dsimp [nearlyDiscreteDist]
    rw [ite_eq_right hxz]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, ite_eq_right hxz]
      exact le_max_right _ _
    · by_cases hyz : y = z
      · subst hyz
        rw [ite_eq_right hxy, ite_eq_left rfl]
        exact le_max_left _ _
      · rw [ite_eq_right hxy, ite_eq_right hyz]
        exact max_le
          (le_max_of_le_left (le_max_left _ _))
          (le_max_of_le_right (le_max_right _ _))

/-- The nearly discrete `MetricSpace` on a range set `R` (`Unique.tex`, lines 1592–1598). -/
@[instance_reducible]
noncomputable def nearlyDiscreteMetricSpace {R : Set ℝ} (hR : IsRangeSet R) : MetricSpace R where
  dist := nearlyDiscreteDist
  dist_self x := by classical dsimp [nearlyDiscreteDist]; exact ite_eq_left rfl
  dist_comm x y := by
    classical
    by_cases hxy : x = y
    · subst hxy; rfl
    · dsimp [nearlyDiscreteDist]
      rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), max_comm]
  dist_triangle x y z :=
    (nearlyDiscreteDist_triangle_max hR x y z).trans
      (max_le_add_of_nonneg
        (by classical dsimp [nearlyDiscreteDist]; split_ifs
            · exact le_rfl
            · exact le_max_of_le_left (hR.nonneg x.2))
        (by classical dsimp [nearlyDiscreteDist]; split_ifs
            · exact le_rfl
            · exact le_max_of_le_left (hR.nonneg y.2)))
  eq_of_dist_eq_zero {x y} h := by
    classical
    by_contra hxy
    dsimp [nearlyDiscreteDist] at h
    rw [ite_eq_right hxy] at h
    have hx0 : x.1 = 0 := le_antisymm (h ▸ le_max_left _ _) (hR.nonneg x.2)
    have hy0 : y.1 = 0 := le_antisymm (h ▸ le_max_right _ _) (hR.nonneg y.2)
    exact hxy (Subtype.ext (hx0.trans hy0.symm))

lemma isUltrametricDist_nearlyDiscrete {R : Set ℝ} (hR : IsRangeSet R) :
    @IsUltrametricDist R (nearlyDiscreteMetricSpace hR).toDist :=
  @IsUltrametricDist.mk R (nearlyDiscreteMetricSpace hR).toDist
    (nearlyDiscreteDist_triangle_max hR)

/-- **Section 4 (`Unique.tex`, lines 1599–1605)**:
`ContinuousMapZero hR` is the set `C₀(Γ, R)` of continuous maps `f : Γ → (R, α_R)` such that
`0 ∈ f(Γ)`. -/
structure ContinuousMapZero {R : Set ℝ} (hR : IsRangeSet R) where
  /-- Underlying function `Γ → R`. -/
  toFun : CantorSpace → R
  /-- Continuity with respect to the nearly discrete topology on `R`. -/
  continuous_toFun :
    @Continuous CantorSpace R inferInstance
      (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace toFun
  /-- `0` lies in the image of `toFun`. -/
  zero_mem_range : (0 : ℝ) ∈ Set.range (fun x ↦ (toFun x).1)

@[ext]
lemma ContinuousMapZero.ext {R : Set ℝ} {hR : IsRangeSet R} {f g : ContinuousMapZero hR}
    (h : ∀ x : CantorSpace, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

/-- The constant zero map in `C₀(Γ, R)`. -/
noncomputable def ContinuousMapZero.zero {R : Set ℝ} (hR : IsRangeSet R) :
    ContinuousMapZero hR where
  toFun := fun _ ↦ ⟨0, hR.zero_mem⟩
  continuous_toFun := @continuous_const CantorSpace R inferInstance
    (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace _
  zero_mem_range := ⟨fun _ ↦ false, rfl⟩

section NearlyDiscrete

/-- Every `f ∈ C₀(Γ, R)` has tenuous image `f(Γ)` in `ℝ`. -/
lemma ContinuousMapZero.isTenuous_range {R : Set ℝ} {hR : IsRangeSet R}
    (f : ContinuousMapZero hR) :
    IsTenuous (Set.range (fun x ↦ (f.toFun x).1)) := by
  classical
  let mR := (nearlyDiscreteMetricSpace hR).toPseudoMetricSpace
  let topR := (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace
  have hnonneg : Set.range (fun x ↦ (f.toFun x).1) ⊆ Set.Ici 0 := by
    rintro _ ⟨x, rfl⟩
    exact hR.nonneg (f.toFun x).2
  have hfin_Ici : ∀ c > 0, (Set.range (fun x ↦ (f.toFun x).1) ∩ Set.Ici c).Finite := by
    intro c hc
    let K : Set R := Set.range f.toFun ∩ { r : R | c ≤ r.1 }
    have hK_closed_set : @IsClosed R topR { r : R | c ≤ r.1 } := by
      rw [← @isOpen_compl_iff R _ topR]
      refine (@Metric.isOpen_iff R mR).mpr fun y hy ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
      by_cases hy0 : y.1 = 0
      · refine ⟨c, hc, fun z hz ↦ ?_⟩
        rw [@Metric.mem_ball R mR] at hz
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        by_cases hzy : z = y
        · rw [hzy]; exact hy
        · change nearlyDiscreteDist z y < c at hz
          dsimp [nearlyDiscreteDist] at hz
          rw [ite_eq_right hzy] at hz
          exact lt_of_le_of_lt (le_max_left _ _) hz
      · have hy_pos : 0 < y.1 := lt_of_le_of_ne (hR.nonneg y.2) (Ne.symm hy0)
        refine ⟨y.1, hy_pos, fun z hz ↦ ?_⟩
        rw [@Metric.mem_ball R mR] at hz
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        by_cases hzy : z = y
        · rw [hzy]; exact hy
        · exfalso
          change nearlyDiscreteDist z y < y.1 at hz
          dsimp [nearlyDiscreteDist] at hz
          rw [ite_eq_right hzy] at hz
          exact not_lt_of_ge (le_max_right z.1 y.1) hz
    have hK_comp : @IsCompact R topR K :=
      (@isCompact_range CantorSpace R inferInstance topR inferInstance
        f.toFun f.continuous_toFun).inter_right hK_closed_set
    have hK_disc : @DiscreteTopology K (@instTopologicalSpaceSubtype R (fun r ↦ r ∈ K) topR) := by
      rw [@discreteTopology_iff_isOpen_singleton K
        (@instTopologicalSpaceSubtype R (fun r ↦ r ∈ K) topR)]
      intro ⟨r, hr_mem⟩
      have hr_pos : 0 < r.1 := lt_of_lt_of_le hc hr_mem.2
      rw [@isOpen_induced_iff K R topR {⟨r, hr_mem⟩} Subtype.val]
      refine ⟨@Metric.ball R mR r r.1, @Metric.isOpen_ball R mR _ _, ?_⟩
      ext ⟨z, hz_mem⟩
      simp only [Set.mem_preimage, @Metric.mem_ball R mR, Set.mem_singleton_iff, Subtype.mk.injEq]
      refine ⟨fun hdist ↦ ?_, fun hzr ↦ by
        rw [hzr, @dist_self R mR]; exact hr_pos⟩
      by_contra hzr
      change nearlyDiscreteDist z r < r.1 at hdist
      dsimp [nearlyDiscreteDist] at hdist
      rw [ite_eq_right hzr] at hdist
      exact not_lt_of_ge (le_max_right z.1 r.1) hdist
    let instCompK : @CompactSpace K (@instTopologicalSpaceSubtype R (fun r ↦ r ∈ K) topR) :=
      (@isCompact_iff_compactSpace R topR K).mp hK_comp
    have hK_fin : K.Finite :=
      ((@IsCompact.finite_of_discrete K (@instTopologicalSpaceSubtype R (fun r ↦ r ∈ K) topR)
        Set.univ hK_disc (@isCompact_univ K (@instTopologicalSpaceSubtype R (fun r ↦ r ∈ K) topR)
          instCompK)).image Subtype.val).subset
        (fun x hx ↦ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩)
    refine (hK_fin.image Subtype.val).subset ?_
    rintro _ ⟨⟨x, rfl⟩, hxc⟩
    exact ⟨f.toFun x, ⟨⟨x, rfl⟩, hxc⟩, rfl⟩
  rw [isTenuous_iff_isClosed_and_finite_inter_Ici hnonneg]
  refine ⟨?_, hfin_Ici⟩
  rw [← isOpen_compl_iff]
  refine Metric.isOpen_iff.mpr fun l hl ↦ ?_
  rcases lt_trichotomy l 0 with hlt | rfl | hgt
  · refine ⟨-l, neg_pos.mpr hlt, fun y hy hyE ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hy0 : 0 ≤ y := hnonneg hyE
    linarith
  · exact (hl f.zero_mem_range).elim
  · have hclosed_sub : IsClosed (Set.range (fun x ↦ (f.toFun x).1) ∩ Set.Ici (l / 2)) :=
      (hfin_Ici (l / 2) (half_pos hgt)).isClosed
    have hnot : l ∉ Set.range (fun x ↦ (f.toFun x).1) ∩ Set.Ici (l / 2) := fun h ↦ hl h.1
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hclosed_sub.isOpen_compl l hnot
    refine ⟨min δ (l / 2), lt_min hδ_pos (half_pos hgt), fun y hy hyE ↦ ?_⟩
    rw [Metric.mem_ball, lt_min_iff] at hy
    have hyl2 : dist y l < l / 2 := hy.2
    rw [Real.dist_eq, abs_lt] at hyl2
    have hhalf : -(l / 2) + l = l / 2 := by ring
    have hy_ge : l / 2 ≤ y := by linarith [hyl2.1, hhalf]
    exact hδ (Metric.mem_ball.mpr hy.1) ⟨hyE, hy_ge⟩

/-- For every `f ∈ C₀(Γ, R)` and every `r ∈ R \ {0}`, the fiber `f⁻¹({r})` is clopen in `Γ`. -/
lemma ContinuousMapZero.isClopen_fiber {R : Set ℝ} {hR : IsRangeSet R}
    (f : ContinuousMapZero hR) (r : R) (hr0 : r.1 ≠ 0) :
    IsClopen { x : CantorSpace | f.toFun x = r } := by
  classical
  let mR := (nearlyDiscreteMetricSpace hR).toPseudoMetricSpace
  let topR := (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace
  have hr_pos : 0 < r.1 := lt_of_le_of_ne (hR.nonneg r.2) hr0.symm
  have hsing_clopen : @IsClopen R topR ({r} : Set R) := by
    refine ⟨?_, ?_⟩
    · rw [← @isOpen_compl_iff R _ topR]
      refine (@Metric.isOpen_iff R mR).mpr fun y hy ↦ ?_
      have hyr : y ≠ r := by simpa using hy
      refine ⟨r.1, hr_pos, fun z hz hzr ↦ ?_⟩
      rw [@Metric.mem_ball R mR] at hz
      rw [Set.mem_singleton_iff] at hzr
      subst hzr
      change nearlyDiscreteDist z y < z.1 at hz
      dsimp [nearlyDiscreteDist] at hz
      rw [ite_eq_right hyr.symm] at hz
      exact not_lt_of_ge (le_max_left z.1 y.1) hz
    · have heq : ({r} : Set R) = @Metric.ball R mR r r.1 := by
        ext z
        simp only [Set.mem_singleton_iff, @Metric.mem_ball R mR]
        refine ⟨fun hzr ↦ by rw [hzr, @dist_self R mR]; exact hr_pos, fun hdist ↦ ?_⟩
        by_contra hzr
        change nearlyDiscreteDist z r < r.1 at hdist
        dsimp [nearlyDiscreteDist] at hdist
        rw [ite_eq_right hzr] at hdist
        exact not_lt_of_ge (le_max_right z.1 r.1) hdist
      rw [heq]
      exact @Metric.isOpen_ball R mR _ _
  exact @IsClopen.preimage CantorSpace R inferInstance topR ({r} : Set R)
    hsing_clopen f.toFun f.continuous_toFun

/-- Construct an element of `C₀(Γ, R)` from a map `g : Γ → R` with tenuous image containing `0`
and clopen nonzero fibers. -/
noncomputable def ContinuousMapZero.ofClopenTenuous {R : Set ℝ} (hR : IsRangeSet R)
    (g : CantorSpace → R)
    (h0 : (0 : ℝ) ∈ Set.range (fun x ↦ (g x).1))
    (hten : IsTenuous (Set.range (fun x ↦ (g x).1)))
    (hclopen : ∀ r : R, r.1 ≠ 0 → IsClopen { x : CantorSpace | g x = r }) :
    ContinuousMapZero hR where
  toFun := g
  zero_mem_range := h0
  continuous_toFun := by
    classical
    let mR := (nearlyDiscreteMetricSpace hR).toPseudoMetricSpace
    let topR := (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace
    rw [@continuous_iff_continuousAt CantorSpace R inferInstance topR]
    intro x₀
    rw [@ContinuousAt, (@Metric.nhds_basis_ball R mR (g x₀)).tendsto_right_iff]
    intro ε hε
    simp only [@Metric.mem_ball R mR]
    by_cases hx0 : (g x₀).1 = 0
    · have hnonneg : Set.range (fun x ↦ (g x).1) ⊆ Set.Ici 0 := by
        rintro _ ⟨x, rfl⟩; exact hR.nonneg (g x).2
      have hfin : (Set.range (fun x ↦ (g x).1) ∩ Set.Ici (ε / 2)).Finite :=
        ((isTenuous_iff_isClosed_and_finite_inter_Ici hnonneg).mp hten).2 (ε / 2) (by positivity)
      let F_vals : Finset ℝ := hfin.toFinset
      let bad : Set CantorSpace := ⋃ r ∈ F_vals, { x : CantorSpace | (g x).1 = r }
      have hbad_closed : IsClosed bad := by
        refine F_vals.finite_toSet.isClosed_biUnion fun r hr ↦ ?_
        have hr_ge : ε / 2 ≤ r := (hfin.mem_toFinset.mp hr).2
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
        rcases (hfin.mem_toFinset.mp hr).1 with ⟨y, rfl⟩
        have heq : { x : CantorSpace | (g x).1 = (g y).1 } =
            { x : CantorSpace | g x = g y } := by
          ext x; simp [Subtype.ext_iff]
        rw [heq]
        exact (hclopen (g y) hr_pos.ne').isClosed
      have hx₀_not_bad : x₀ ∉ bad := by
        simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and]
        intro r hr hx_eq
        have hr_ge : ε / 2 ≤ r := (hfin.mem_toFinset.mp hr).2
        linarith
      refine Filter.eventually_of_mem (hbad_closed.isOpen_compl.mem_nhds hx₀_not_bad) fun x hxU ↦ ?_
      change nearlyDiscreteDist (g x) (g x₀) < ε
      by_cases hgx : g x = g x₀
      · dsimp [nearlyDiscreteDist]; rw [ite_eq_left hgx]; exact hε
      · dsimp [nearlyDiscreteDist]
        rw [ite_eq_right hgx, hx0]
        have hlt_half : (g x).1 < ε / 2 := by
          by_contra hge
          push Not at hge
          have hmem_F : (g x).1 ∈ F_vals := hfin.mem_toFinset.mpr ⟨⟨x, rfl⟩, hge⟩
          have hx_bad : x ∈ bad := Set.mem_iUnion₂.mpr ⟨(g x).1, hmem_F, rfl⟩
          exact hxU hx_bad
        have hmax_eq : max (g x).1 0 = (g x).1 := max_eq_left (hR.nonneg (g x).2)
        rw [hmax_eq]
        linarith
    · refine Filter.eventually_of_mem (((hclopen (g x₀) hx0).isOpen).mem_nhds rfl) fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq] at hx
      rw [hx, dist_self]
      exact hε

@[simp]
theorem ContinuousMapZero.ofClopenTenuous_toFun {R : Set ℝ} (hR : IsRangeSet R)
    (g : CantorSpace → R)
    (h0 : (0 : ℝ) ∈ Set.range (fun x ↦ (g x).1))
    (hten : IsTenuous (Set.range (fun x ↦ (g x).1)))
    (hclopen : ∀ r : R, r.1 ≠ 0 → IsClopen { x : CantorSpace | g x = r }) :
    (ContinuousMapZero.ofClopenTenuous hR g h0 hten hclopen).toFun = g := by
  dsimp [ContinuousMapZero.ofClopenTenuous]

/-- Difference set `{ r : ℝ | ∃ x, f(x) ≠ g(x) ∧ r = max (f(x)) (g(x)) }` for `f, g ∈ C₀(Γ, R)`. -/
@[expose]
def continuousMapZeroDiffSet {R : Set ℝ} {hR : IsRangeSet R} (f g : ContinuousMapZero hR) :
    Set ℝ :=
  { r : ℝ | ∃ x : CantorSpace, f.toFun x ≠ g.toFun x ∧ r = max (f.toFun x).1 (g.toFun x).1 }

@[simp]
lemma mem_continuousMapZeroDiffSet_iff {R : Set ℝ} {hR : IsRangeSet R}
    {f g : ContinuousMapZero hR} {r : ℝ} :
    r ∈ continuousMapZeroDiffSet f g ↔
      ∃ x : CantorSpace, f.toFun x ≠ g.toFun x ∧ r = max (f.toFun x).1 (g.toFun x).1 :=
  Iff.rfl

lemma isTenuous_continuousMapZeroDiffSet {R : Set ℝ} {hR : IsRangeSet R}
    (f g : ContinuousMapZero hR) :
    IsTenuous (insert (0 : ℝ) (continuousMapZeroDiffSet f g)) := by
  have hunion_ten : IsTenuous
      (Set.range (fun x ↦ (f.toFun x).1) ∪ Set.range (fun x ↦ (g.toFun x).1)) :=
    isTenuous_union f.isTenuous_range (by rintro _ ⟨x, rfl⟩; exact hR.nonneg (f.toFun x).2)
      g.isTenuous_range (by rintro _ ⟨x, rfl⟩; exact hR.nonneg (g.toFun x).2)
  have hunion_nonneg :
      Set.range (fun x ↦ (f.toFun x).1) ∪ Set.range (fun x ↦ (g.toFun x).1) ⊆ Set.Ici 0 := by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact hR.nonneg (f.toFun x).2
    · exact hR.nonneg (g.toFun x).2
  refine hunion_ten.rangeSubset hunion_nonneg ?_ (Or.inl rfl)
  rintro r (rfl | ⟨x, _, rfl⟩)
  · exact Or.inl f.zero_mem_range
  · rcases max_cases (f.toFun x).1 (g.toFun x).1 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact Or.inl ⟨x, rfl⟩
    · rw [h]; exact Or.inr ⟨x, rfl⟩

/-- **Section 4 (`Unique.tex`, lines 1606–1613)**:
The ultrametric `▽(f, g)` on `C₀(Γ, R)`, defined as the infimum of all `ε ∈ (0, ∞)` such that
`f(x) ≤ g(x) ∨ ε` and `g(x) ≤ f(x) ∨ ε` for all `x ∈ Γ`. -/
noncomputable def continuousMapZeroDist {R : Set ℝ} {hR : IsRangeSet R}
    (f g : ContinuousMapZero hR) : ℝ :=
  sInf { ε : ℝ | 0 < ε ∧ ∀ x : CantorSpace,
    (f.toFun x).1 ≤ max (g.toFun x).1 ε ∧ (g.toFun x).1 ≤ max (f.toFun x).1 ε }

lemma continuousMapZeroDist_eq_zero_of_eq {R : Set ℝ} {hR : IsRangeSet R}
    (f : ContinuousMapZero hR) : continuousMapZeroDist f f = 0 := by
  dsimp [continuousMapZeroDist]
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hmem : ε ∈ { δ : ℝ | 0 < δ ∧ ∀ x : CantorSpace,
        (f.toFun x).1 ≤ max (f.toFun x).1 δ ∧ (f.toFun x).1 ≤ max (f.toFun x).1 δ } :=
      ⟨hε, fun _ ↦ ⟨le_max_left _ _, le_max_left _ _⟩⟩
    have hle := csInf_le ⟨0, by rintro δ ⟨hδ, _⟩; exact hδ.le⟩ hmem
    linarith
  · exact le_csInf ⟨1, zero_lt_one, fun _ ↦ ⟨le_max_left _ _, le_max_left _ _⟩⟩ fun ε hε ↦ hε.1.le

lemma continuousMapZeroDist_isGreatest {R : Set ℝ} {hR : IsRangeSet R}
    {f g : ContinuousMapZero hR} (hne : f ≠ g) :
    IsGreatest (continuousMapZeroDiffSet f g) (continuousMapZeroDist f g) := by
  have hne_set : (continuousMapZeroDiffSet f g).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext x
    by_contra hval
    have hval' : f.toFun x ≠ g.toFun x := fun h ↦ hval (congrArg Subtype.val h)
    have hmem : max (f.toFun x).1 (g.toFun x).1 ∈ continuousMapZeroDiffSet f g :=
      ⟨x, hval', rfl⟩
    rw [hemp] at hmem
    exact hmem
  obtain ⟨r₀, x₀, hx₀_ne, rfl⟩ := hne_set
  have hx₀_val_ne : (f.toFun x₀).1 ≠ (g.toFun x₀).1 := fun h ↦ hx₀_ne (Subtype.ext h)
  have hr₀_pos : 0 < max (f.toFun x₀).1 (g.toFun x₀).1 := by
    rcases lt_trichotomy (f.toFun x₀).1 (g.toFun x₀).1 with hlt | heq | hgt
    · exact lt_of_le_of_lt (hR.nonneg (f.toFun x₀).2) (hlt.trans_le (le_max_right _ _))
    · exact (hx₀_val_ne heq).elim
    · exact lt_of_le_of_lt (hR.nonneg (g.toFun x₀).2) (hgt.trans_le (le_max_left _ _))
  have hins_nonneg : insert (0 : ℝ) (continuousMapZeroDiffSet f g) ⊆ Set.Ici 0 := by
    rintro r (rfl | ⟨x, _, rfl⟩)
    · exact le_rfl
    · exact le_max_of_le_left (hR.nonneg (f.toFun x).2)
  obtain ⟨m, _, hm⟩ := exists_isGreatest_of_isTenuous
    (isTenuous_continuousMapZeroDiffSet f g) hins_nonneg Set.Subset.rfl (Set.insert_nonempty 0 _)
  have hm_pos : 0 < m := lt_of_lt_of_le hr₀_pos (hm.2 (Set.mem_insert_of_mem 0 ⟨x₀, hx₀_ne, rfl⟩))
  have hm_mem : m ∈ continuousMapZeroDiffSet f g := by
    rcases hm.1 with rfl | hm'
    · exact (lt_irrefl (0 : ℝ) hm_pos).elim
    · exact hm'
  have hm_gr : IsGreatest (continuousMapZeroDiffSet f g) m :=
    ⟨hm_mem, fun y hy ↦ hm.2 (Set.mem_insert_of_mem 0 hy)⟩
  have hdist_eq : continuousMapZeroDist f g = m := by
    dsimp [continuousMapZeroDist]
    apply le_antisymm
    · refine csInf_le ⟨0, fun ε hε ↦ hε.1.le⟩ ⟨hm_pos, fun x ↦ ?_⟩
      by_cases hfgx : f.toFun x = g.toFun x
      · rw [hfgx]; exact ⟨le_max_left _ _, le_max_left _ _⟩
      · have hle : max (f.toFun x).1 (g.toFun x).1 ≤ m := hm_gr.2 ⟨x, hfgx, rfl⟩
        exact ⟨(le_max_left _ _).trans (hle.trans (le_max_right _ _)),
          (le_max_right _ _).trans (hle.trans (le_max_right _ _))⟩
    · refine le_csInf ⟨m + 1, by linarith, fun x ↦ ?_⟩ fun ε hε ↦ ?_
      · by_cases hfgx : f.toFun x = g.toFun x
        · rw [hfgx]; exact ⟨le_max_left _ _, le_max_left _ _⟩
        · have hle : max (f.toFun x).1 (g.toFun x).1 ≤ m := hm_gr.2 ⟨x, hfgx, rfl⟩
          exact ⟨(le_max_left _ _).trans (le_max_of_le_right (by linarith)),
            (le_max_right _ _).trans (le_max_of_le_right (by linarith))⟩
      · rcases hm_mem with ⟨xm, hxm_ne, rfl⟩
        have hxm_val_ne : (f.toFun xm).1 ≠ (g.toFun xm).1 := fun h ↦ hxm_ne (Subtype.ext h)
        obtain ⟨h1, h2⟩ := hε.2 xm
        rcases lt_trichotomy (f.toFun xm).1 (g.toFun xm).1 with hlt | heq | hgt
        · rw [max_eq_right hlt.le]
          rcases le_max_iff.mp h2 with hle | hle
          · linarith
          · exact hle
        · exact (hxm_val_ne heq).elim
        · rw [max_eq_left hgt.le]
          rcases le_max_iff.mp h1 with hle | hle
          · linarith
          · exact hle
  rwa [hdist_eq]

lemma continuousMapZeroDist_pos {R : Set ℝ} {hR : IsRangeSet R}
    {f g : ContinuousMapZero hR} (hne : f ≠ g) : 0 < continuousMapZeroDist f g := by
  rcases (continuousMapZeroDist_isGreatest hne).1 with ⟨x, hx_ne, hmax⟩
  have hx_val_ne : (f.toFun x).1 ≠ (g.toFun x).1 := fun h ↦ hx_ne (Subtype.ext h)
  rw [hmax]
  rcases lt_trichotomy (f.toFun x).1 (g.toFun x).1 with hlt | heq | hgt
  · exact lt_of_le_of_lt (hR.nonneg (f.toFun x).2) (hlt.trans_le (le_max_right _ _))
  · exact (hx_val_ne heq).elim
  · exact lt_of_le_of_lt (hR.nonneg (g.toFun x).2) (hgt.trans_le (le_max_left _ _))

lemma continuousMapZeroDist_eq_zero_iff {R : Set ℝ} {hR : IsRangeSet R}
    (f g : ContinuousMapZero hR) : continuousMapZeroDist f g = 0 ↔ f = g := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ continuousMapZeroDist_eq_zero_of_eq f⟩
  by_contra hne
  exact (continuousMapZeroDist_pos hne).ne' h0

lemma continuousMapZeroDist_comm {R : Set ℝ} {hR : IsRangeSet R}
    (f g : ContinuousMapZero hR) : continuousMapZeroDist f g = continuousMapZeroDist g f := by
  by_cases hfg : f = g
  · rw [hfg]
  · have h1 := continuousMapZeroDist_isGreatest hfg
    have h2 := continuousMapZeroDist_isGreatest (Ne.symm hfg)
    have hset : continuousMapZeroDiffSet f g = continuousMapZeroDiffSet g f := by
      ext r
      simp only [continuousMapZeroDiffSet, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hne, hmax⟩ ↦ ⟨x, hne.symm, hmax.trans (max_comm _ _)⟩,
        fun ⟨x, hne, hmax⟩ ↦ ⟨x, hne.symm, hmax.trans (max_comm _ _)⟩⟩
    rw [hset] at h1
    exact h1.unique h2

lemma continuousMapZeroDist_triangle_max {R : Set ℝ} {hR : IsRangeSet R}
    (f g h : ContinuousMapZero hR) :
    continuousMapZeroDist f h ≤ max (continuousMapZeroDist f g) (continuousMapZeroDist g h) := by
  by_cases hfh : f = h
  · rw [hfh, continuousMapZeroDist_eq_zero_of_eq]
    by_cases hfg : h = g
    · rw [hfg, continuousMapZeroDist_eq_zero_of_eq, max_self]
    · exact le_max_of_le_left (continuousMapZeroDist_pos hfg).le
  · rcases (continuousMapZeroDist_isGreatest hfh).1 with ⟨x, hxh_ne, hmax⟩
    rw [hmax]
    by_cases hfgx : f.toFun x = g.toFun x
    · have hgh_ne : g ≠ h := fun heq ↦
        hxh_ne (hfgx.trans (congrArg (fun k : ContinuousMapZero hR ↦ k.toFun x) heq))
      have hgh_ne_x : g.toFun x ≠ h.toFun x := hfgx ▸ hxh_ne
      rw [hfgx]
      exact le_max_of_le_right ((continuousMapZeroDist_isGreatest hgh_ne).2 ⟨x, hgh_ne_x, rfl⟩)
    · have hfg_ne : f ≠ g := fun heq ↦
        hfgx (congrArg (fun k : ContinuousMapZero hR ↦ k.toFun x) heq)
      have hfg_le : max (f.toFun x).1 (g.toFun x).1 ≤ continuousMapZeroDist f g :=
        (continuousMapZeroDist_isGreatest hfg_ne).2 ⟨x, hfgx, rfl⟩
      by_cases hghx : g.toFun x = h.toFun x
      · rw [← hghx]
        exact le_max_of_le_left hfg_le
      · have hgh_ne : g ≠ h := fun heq ↦
          hghx (congrArg (fun k : ContinuousMapZero hR ↦ k.toFun x) heq)
        have hgh_le : max (g.toFun x).1 (h.toFun x).1 ≤ continuousMapZeroDist g h :=
          (continuousMapZeroDist_isGreatest hgh_ne).2 ⟨x, hghx, rfl⟩
        exact max_le
          (le_max_of_le_left ((le_max_left _ _).trans hfg_le))
          (le_max_of_le_right ((le_max_right _ _).trans hgh_le))

/-- The `MetricSpace` structure on `C₀(Γ, R)` induced by `▽` (`Unique.tex`, lines 1606–1613). -/
@[expose, instance_reducible]
noncomputable def metricSpaceContinuousMapZero {R : Set ℝ} (hR : IsRangeSet R) :
    MetricSpace (ContinuousMapZero hR) where
  dist := continuousMapZeroDist
  dist_self f := continuousMapZeroDist_eq_zero_of_eq f
  dist_comm := continuousMapZeroDist_comm
  dist_triangle f g h :=
    (continuousMapZeroDist_triangle_max f g h).trans
      (max_le_add_of_nonneg
        (by
          by_cases hfg : f = g
          · rw [(continuousMapZeroDist_eq_zero_iff f g).mpr hfg]
          · exact (continuousMapZeroDist_pos hfg).le)
        (by
          by_cases hgh : g = h
          · rw [(continuousMapZeroDist_eq_zero_iff g h).mpr hgh]
          · exact (continuousMapZeroDist_pos hgh).le))
  eq_of_dist_eq_zero {f g} h := (continuousMapZeroDist_eq_zero_iff f g).mp h

@[simp]
theorem metricSpaceContinuousMapZero_dist {R : Set ℝ} (hR : IsRangeSet R)
    (f g : ContinuousMapZero hR) :
    @dist (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR).toDist f g =
      continuousMapZeroDist f g :=
  rfl

lemma isUltrametricDist_continuousMapZero {R : Set ℝ} (hR : IsRangeSet R) :
    @IsUltrametricDist (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR).toDist :=
  @IsUltrametricDist.mk (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR).toDist
    continuousMapZeroDist_triangle_max

lemma isRValuedDist_continuousMapZero {R : Set ℝ} (hR : IsRangeSet R) :
    @IsRValuedDist R (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR).toDist := by
  let instM : MetricSpace (ContinuousMapZero hR) := metricSpaceContinuousMapZero hR
  rw [isRValuedDist_iff]
  intro f g
  by_cases hfg : f = g
  · change continuousMapZeroDist f g ∈ R
    rw [(continuousMapZeroDist_eq_zero_iff f g).mpr hfg]
    exact hR.zero_mem
  · rcases (continuousMapZeroDist_isGreatest hfg).1 with ⟨x, _, hmax⟩
    change continuousMapZeroDist f g ∈ R
    rw [hmax]
    rcases max_cases (f.toFun x).1 (g.toFun x).1 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact (f.toFun x).2
    · rw [h]; exact (g.toFun x).2

/-- **Characterization of `r = ▽(f, g)` (`[Ishiki2023const, Cor. 2.17]`, `Unique.tex`,
line 1795)**: for `r ∈ R \ {0}` and `f, g ∈ C₀(Γ, R)`, `r = ▽(f, g)` if and only if there is
`x ∈ Γ` with `f(x) ≠ g(x)` and `max (f(x)) (g(x)) = r`, and `f(x) = g(x)` whenever
`r < max (f(x)) (g(x))`. -/
theorem continuousMapZeroDist_eq_iff {R : Set ℝ} {hR : IsRangeSet R}
    {r : ℝ} (hr : r ∈ R \ {(0 : ℝ)}) (f g : ContinuousMapZero hR) :
    r = continuousMapZeroDist f g ↔
      (∃ x : CantorSpace, f.toFun x ≠ g.toFun x ∧ max (f.toFun x).1 (g.toFun x).1 = r) ∧
        ∀ x : CantorSpace, r < max (f.toFun x).1 (g.toFun x).1 → f.toFun x = g.toFun x := by
  refine ⟨fun heq ↦ ?_, fun ⟨⟨x₀, hx₀_ne, hx₀_max⟩, hgt⟩ ↦ ?_⟩
  · have hfg : f ≠ g := fun h0 ↦
      hr.2 (heq.trans ((continuousMapZeroDist_eq_zero_iff f g).mpr h0))
    have hgr := continuousMapZeroDist_isGreatest hfg
    refine ⟨?_, fun x hrx ↦ ?_⟩
    · rcases hgr.1 with ⟨x, hx_ne, hmax⟩
      refine ⟨x, hx_ne, ?_⟩
      rw [← hmax, ← heq]
    · by_contra hval
      have hle := hgr.2 ⟨x, hval, rfl⟩
      linarith
  · have hfg : f ≠ g := fun h0 ↦
      hx₀_ne (congrArg (fun k : ContinuousMapZero hR ↦ k.toFun x₀) h0)
    have hgr := continuousMapZeroDist_isGreatest hfg
    apply le_antisymm
    · exact hx₀_max ▸ hgr.2 ⟨x₀, hx₀_ne, rfl⟩
    · by_contra hlt
      push Not at hlt
      rcases hgr.1 with ⟨x₁, hx₁_ne, hmax₁⟩
      exact hx₁_ne (hgt x₁ (hmax₁ ▸ hlt))

section CantorCylinders

private lemma exists_nat_clopen_depends_on_fin {U : Set CantorSpace} (hU : IsClopen U) :
    ∃ N : ℕ, ∀ x y : CantorSpace, (∀ i < N, x i = y i) → (x ∈ U ↔ y ∈ U) := by
  classical
  have hpoint : ∀ x ∈ U, ∃ N : ℕ, { y : CantorSpace | ∀ i < N, y i = x i } ⊆ U := by
    intro x hxU
    rcases isOpen_pi_iff.mp hU.isOpen x hxU with ⟨I, u, hxu, hsub⟩
    refine ⟨I.sup id + 1, fun y hy ↦ hsub fun i hi ↦ ?_⟩
    have hi_lt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [hy i hi_lt]
    exact (hxu i hi).2
  choose N₀ hN₀ using hpoint
  let cyl : CantorSpace → Set CantorSpace := fun x ↦
    if hx : x ∈ U then { y : CantorSpace | ∀ i < N₀ x hx, y i = x i } else ∅
  have hcyl_open : ∀ x : CantorSpace, IsOpen (cyl x) := by
    intro x
    dsimp [cyl]
    split_ifs with hx
    · have heq : { y : CantorSpace | ∀ i < N₀ x hx, y i = x i } =
          Set.pi ↑(Finset.range (N₀ x hx)) (fun i ↦ {x i}) := by
        ext y
        simp
      rw [heq]
      exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
    · exact isOpen_empty
  have hcov : U ⊆ ⋃ x ∈ U, cyl x := by
    intro x hxU
    refine Set.mem_iUnion₂.mpr ⟨x, hxU, ?_⟩
    dsimp [cyl]
    rw [dite_eq_left hxU]
    intro _ _
    rfl
  obtain ⟨F_set, hFU, ⟨hF_fin, hFcov⟩⟩ := hU.isClosed.isCompact.elim_finite_subcover_image
    (fun x _ ↦ hcyl_open x) hcov
  let F : Finset CantorSpace := hF_fin.toFinset
  let N : ℕ := F.sup (fun x ↦ if hx : x ∈ U then N₀ x hx else 0)
  have hhalf : ∀ x y : CantorSpace, (∀ i < N, x i = y i) → x ∈ U → y ∈ U := by
    intro x y hxy hxU
    rcases Set.mem_iUnion₂.mp (hFcov hxU) with ⟨z, hzF_set, hxz⟩
    have hzF : z ∈ F := hF_fin.mem_toFinset.mpr hzF_set
    have hzU : z ∈ U := hFU hzF_set
    dsimp [cyl] at hxz
    rw [dite_eq_left hzU] at hxz
    have hNz_le : N₀ z hzU ≤ N := by
      have hle := Finset.le_sup (f := fun w ↦ if hw : w ∈ U then N₀ w hw else 0) hzF
      rwa [dite_eq_left hzU] at hle
    refine hN₀ z hzU fun i hi ↦ ?_
    rw [← hxy i (lt_of_lt_of_le hi hNz_le)]
    exact hxz i hi
  exact ⟨N, fun x y hxy ↦ ⟨hhalf x y hxy, hhalf y x (fun i hi ↦ (hxy i hi).symm)⟩⟩

private noncomputable def finCylinderMap {R : Set ℝ} (hR : IsRangeSet R)
    (N : ℕ) (v : (Fin N → Bool) → R) (hv0 : ∃ w : Fin N → Bool, (v w).1 = 0) :
    ContinuousMapZero hR :=
  ContinuousMapZero.ofClopenTenuous hR (fun x ↦ v (fun i ↦ x i))
    (by
      obtain ⟨w, hw⟩ := hv0
      refine ⟨fun i ↦ if h : i < N then w ⟨i, h⟩ else false, ?_⟩
      simp only [Fin.is_lt, ↓reduceDIte]
      exact hw)
    (by
      have hfin : (Set.range (fun w : Fin N → Bool ↦ (v w).1)).Finite := Set.finite_range _
      exact isTenuous_iff.mpr (Or.inl (hfin.subset (Set.range_comp_subset_range
        (fun x : CantorSpace ↦ (fun i : Fin N ↦ x i)) (fun w ↦ (v w).1)))))
    (by
      intro r _
      have hcont : Continuous (fun x : CantorSpace ↦ (fun i : Fin N ↦ x i)) :=
        continuous_pi fun i ↦ continuous_apply i.1
      exact (isClopen_discrete { w : Fin N → Bool | v w = r }).preimage hcont)

end CantorCylinders

/-- When `R` is countable, `(C₀(Γ, R), ▽)` is separable (`thm:univ4` (1)). -/
theorem separableSpace_continuousMapZero_of_countable {R : Set ℝ} (hR : IsRangeSet R)
    (hR_cnt : R.Countable) :
    @TopologicalSpace.SeparableSpace (ContinuousMapZero hR)
      (metricSpaceContinuousMapZero hR).toUniformSpace.toTopologicalSpace := by
  classical
  let instM : MetricSpace (ContinuousMapZero hR) := metricSpaceContinuousMapZero hR
  let instCnt : Countable R := hR_cnt.to_subtype
  let D : Set (ContinuousMapZero hR) :=
    ⋃ (N : ℕ) (v : (Fin N → Bool) → R) (hv0 : ∃ w, (v w).1 = 0), {finCylinderMap hR N v hv0}
  have hD_cnt : D.Countable :=
    Set.countable_iUnion fun N ↦ Set.countable_iUnion fun v ↦
      Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  refine ⟨D, hD_cnt, fun f ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hnonneg : Set.range (fun x ↦ (f.toFun x).1) ⊆ Set.Ici 0 := by
    rintro _ ⟨x, rfl⟩; exact hR.nonneg (f.toFun x).2
  have hfin : (Set.range (fun x ↦ (f.toFun x).1) ∩ Set.Ici (ε / 2)).Finite :=
    ((isTenuous_iff_isClosed_and_finite_inter_Ici hnonneg).mp f.isTenuous_range).2
      (ε / 2) (by positivity)
  let F_vals : Finset ℝ := hfin.toFinset
  have hN_ex : ∀ r ∈ F_vals, ∃ N : ℕ, ∀ x y : CantorSpace,
      (∀ i < N, x i = y i) → ((f.toFun x).1 = r ↔ (f.toFun y).1 = r) := by
    intro r hr
    have hr_ge : ε / 2 ≤ r := (hfin.mem_toFinset.mp hr).2
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
    rcases (hfin.mem_toFinset.mp hr).1 with ⟨x₀, rfl⟩
    have hcl : IsClopen { x : CantorSpace | (f.toFun x).1 = (f.toFun x₀).1 } := by
      have heq : { x : CantorSpace | (f.toFun x).1 = (f.toFun x₀).1 } =
          { x : CantorSpace | f.toFun x = f.toFun x₀ } := by
        ext x; simp [Subtype.ext_iff]
      rw [heq]
      exact f.isClopen_fiber (f.toFun x₀) hr_pos.ne'
    exact exists_nat_clopen_depends_on_fin hcl
  choose N_of hN_of using hN_ex
  let N : ℕ := F_vals.attach.sup (fun r ↦ N_of r.1 r.2)
  obtain ⟨z₀, hz₀⟩ := f.zero_mem_range
  have hz₀' : (f.toFun z₀).1 = 0 := hz₀
  let w₀ : Fin N → Bool := fun i ↦ z₀ i
  let extW : (Fin N → Bool) → CantorSpace := fun w i ↦
    if h : i < N then w ⟨i, h⟩ else false
  let v : (Fin N → Bool) → R := fun w ↦
    if w = w₀ then ⟨0, hR.zero_mem⟩ else f.toFun (extW w)
  have hv0 : ∃ w, (v w).1 = 0 := ⟨w₀, by dsimp [v]; rw [ite_eq_left rfl]⟩
  let g : ContinuousMapZero hR := finCylinderMap hR N v hv0
  have hgD : g ∈ D := Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr
    ⟨v, Set.mem_iUnion.mpr ⟨hv0, Set.mem_singleton g⟩⟩⟩
  refine ⟨g, hgD, ?_⟩
  change continuousMapZeroDist f g < ε
  by_cases hfg : f = g
  · rw [(continuousMapZeroDist_eq_zero_iff f g).mpr hfg]; exact hε
  · rcases (continuousMapZeroDist_isGreatest hfg).1 with ⟨x, hfgx, hmax⟩
    rw [hmax]
    suffices hlt : max (f.toFun x).1 (g.toFun x).1 < ε / 2 by linarith
    have hag : ∀ y z : CantorSpace, (∀ i < N, y i = z i) →
        ε / 2 ≤ (f.toFun y).1 → f.toFun y = f.toFun z := by
      intro y z hyz hy_ge
      have hy_F : (f.toFun y).1 ∈ F_vals := hfin.mem_toFinset.mpr ⟨⟨y, rfl⟩, hy_ge⟩
      have hN_le : N_of (f.toFun y).1 hy_F ≤ N :=
        Finset.le_sup (f := fun r : { r // r ∈ F_vals } ↦ N_of r.1 r.2)
          (Finset.mem_attach F_vals ⟨(f.toFun y).1, hy_F⟩)
      have heq_val := (hN_of (f.toFun y).1 hy_F y z
        (fun i hi ↦ hyz i (lt_of_lt_of_le hi hN_le))).mp rfl
      exact Subtype.ext heq_val.symm
    by_cases hwx : (fun i : Fin N ↦ x i) = w₀
    · have hx_lt : (f.toFun x).1 < ε / 2 := by
        by_contra hge
        push Not at hge
        have heq := hag x z₀ (fun i hi ↦ congrFun hwx ⟨i, hi⟩) hge
        have h0 : (f.toFun x).1 = 0 := by rw [heq, hz₀']
        linarith
      have hgx : (g.toFun x).1 = 0 := by
        dsimp [g, finCylinderMap, ContinuousMapZero.ofClopenTenuous, v]
        rw [ite_eq_left hwx]
      rw [hgx, max_eq_left (hR.nonneg (f.toFun x).2)]
      exact hx_lt
    · have hgx : g.toFun x = f.toFun (extW (fun i : Fin N ↦ x i)) := by
        dsimp [g, finCylinderMap, ContinuousMapZero.ofClopenTenuous, v]
        exact ite_eq_right hwx
      have hagree : ∀ i < N, x i = extW (fun j : Fin N ↦ x j) i := by
        intro i hi
        dsimp [extW]
        split_ifs
        rfl
      have hfx_lt : (f.toFun x).1 < ε / 2 := by
        by_contra hge
        push Not at hge
        exact hfgx ((hag x _ hagree hge).trans hgx.symm)
      have hgx_lt : (g.toFun x).1 < ε / 2 := by
        by_contra hge
        push Not at hge
        rw [hgx] at hge
        exact hfgx ((hag _ x (fun i hi ↦ (hagree i hi).symm) hge).symm.trans hgx.symm)
      exact max_lt hfx_lt hgx_lt

/-- `(C₀(Γ, R), ▽)` is complete (`thm:univ4` (1)). -/
theorem completeSpace_continuousMapZero {R : Set ℝ} (hR : IsRangeSet R) :
    @CompleteSpace (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR).toUniformSpace := by
  classical
  let instR : MetricSpace R := nearlyDiscreteMetricSpace hR
  let instM : MetricSpace (ContinuousMapZero hR) := metricSpaceContinuousMapZero hR
  let instU : IsUltrametricDist (ContinuousMapZero hR) := isUltrametricDist_continuousMapZero hR
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let HasPosLimit (x : CantorSpace) : Prop :=
    ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N, (1 / 2 : ℝ) ^ k ≤ ((u n).toFun x).1
  have hstab : ∀ (x : CantorSpace) (hx : HasPosLimit x),
      ∃ N : ℕ, ∀ n ≥ N, (u n).toFun x = (u N).toFun x := by
    intro x ⟨k, hk⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity)
    obtain ⟨n₀, hn₀_ge, hn₀_val⟩ := hk N
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (u n).toFun x = (u n₀).toFun x := by
      by_contra hne
      have hd : continuousMapZeroDist (u n) (u n₀) < (1 / 2 : ℝ) ^ k := hN n hn n₀ hn₀_ge
      have hle := (continuousMapZeroDist_isGreatest (fun h ↦
        hne (congrArg (fun g : ContinuousMapZero hR ↦ g.toFun x) h))).2 ⟨x, hne, rfl⟩
      have hle' : ((u n₀).toFun x).1 ≤ continuousMapZeroDist (u n) (u n₀) :=
        (le_max_right _ _).trans hle
      linarith
    have h2 : (u N).toFun x = (u n₀).toFun x := by
      by_contra hne
      have hd : continuousMapZeroDist (u N) (u n₀) < (1 / 2 : ℝ) ^ k := hN N le_rfl n₀ hn₀_ge
      have hle := (continuousMapZeroDist_isGreatest (fun h ↦
        hne (congrArg (fun g : ContinuousMapZero hR ↦ g.toFun x) h))).2 ⟨x, hne, rfl⟩
      have hle' : ((u n₀).toFun x).1 ≤ continuousMapZeroDist (u N) (u n₀) :=
        (le_max_right _ _).trans hle
      linarith
    exact h1.trans h2.symm
  let f_fun : CantorSpace → R := fun x ↦
    if hx : HasPosLimit x then (u (hstab x hx).choose).toFun x else ⟨0, hR.zero_mem⟩
  have hpointwise : ∀ (x : CantorSpace) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N,
        ((u n).toFun x).1 ≤ max (f_fun x).1 ε ∧ (f_fun x).1 ≤ max ((u n).toFun x).1 ε := by
    intro x ε hε
    by_cases hx : HasPosLimit x
    · refine ⟨(hstab x hx).choose, fun n hn ↦ ?_⟩
      have heq : (u n).toFun x = f_fun x := by
        dsimp [f_fun]; rw [dite_eq_left hx]; exact (hstab x hx).choose_spec n hn
      rw [heq]
      exact ⟨le_max_left _ _, le_max_left _ _⟩
    · have hf0 : (f_fun x).1 = 0 := by dsimp [f_fun]; rw [dite_eq_right hx]
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      have hnot_k : ¬ ∀ N : ℕ, ∃ n ≥ N, (1 / 2 : ℝ) ^ k ≤ ((u n).toFun x).1 :=
        fun h ↦ hx ⟨k, h⟩
      push Not at hnot_k
      obtain ⟨N, hN⟩ := hnot_k
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hf0]
      exact ⟨le_max_of_le_right ((hN n hn).le.trans hk.le),
        le_max_of_le_right hε.le⟩
  have hf_zero : (0 : ℝ) ∈ Set.range (fun x ↦ (f_fun x).1) := by
    have hz_seq : ∀ n : ℕ, ∃ x : CantorSpace, ((u n).toFun x).1 = 0 := fun n ↦
      (u n).zero_mem_range
    choose xseq hxseq using hz_seq
    obtain ⟨x_lim, _, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_univ (X := CantorSpace)).tendsto_subseq (fun _ ↦ Set.mem_univ _)
    refine ⟨x_lim, ?_⟩
    by_contra hne0
    have hpos : 0 < (f_fun x_lim).1 := lt_of_le_of_ne (hR.nonneg (f_fun x_lim).2) (Ne.symm hne0)
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu ((f_fun x_lim).1 / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hpointwise x_lim ((f_fun x_lim).1 / 2) (by positivity)
    let N := max N₁ N₂
    have huN_eq : (u N).toFun x_lim = f_fun x_lim := by
      obtain ⟨h1, h2⟩ := hN₂ N (le_max_right _ _)
      apply Subtype.ext
      apply le_antisymm
      · rcases le_max_iff.mp h1 with h | h
        · exact h
        · linarith
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · linarith
    let mR := (nearlyDiscreteMetricSpace hR).toPseudoMetricSpace
    let topR := (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace
    have h_ev := (@Metric.nhds_basis_ball R mR ((u N).toFun x_lim)).tendsto_right_iff.mp
      ((u N).continuous_toFun.tendsto x_lim) ((f_fun x_lim).1 / 2) (by positivity)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hφ_tendsto.eventually h_ev)
    let K := max M N
    have hφK_ge : N ≤ φ K := (le_max_right M N).trans (hφ_mono.id_le K)
    have hdist_uN : nearlyDiscreteDist ((u N).toFun (xseq (φ K))) ((u N).toFun x_lim) <
        (f_fun x_lim).1 / 2 := (@Metric.mem_ball R mR).mp (hM K (le_max_left M N))
    have huN_xφK : (u N).toFun (xseq (φ K)) = f_fun x_lim := by
      rw [← huN_eq]
      by_contra hne
      dsimp [nearlyDiscreteDist] at hdist_uN
      rw [ite_eq_right hne, huN_eq] at hdist_uN
      linarith [le_max_right ((u N).toFun (xseq (φ K))).1 (f_fun x_lim).1]
    have hdist_u : continuousMapZeroDist (u (φ K)) (u N) < (f_fun x_lim).1 / 2 :=
      hN₁ (φ K) ((le_max_left N₁ N₂).trans hφK_ge) N (le_max_left N₁ N₂)
    have hne_u : (u (φ K)).toFun (xseq (φ K)) ≠ (u N).toFun (xseq (φ K)) := by
      intro heq
      have h0 : ((u N).toFun (xseq (φ K))).1 = 0 := by rw [← heq]; exact hxseq (φ K)
      rw [huN_xφK] at h0
      exact hne0 h0
    have hle_u := (continuousMapZeroDist_isGreatest (fun h ↦
      hne_u (congrArg (fun g : ContinuousMapZero hR ↦ g.toFun (xseq (φ K))) h))).2
      ⟨xseq (φ K), hne_u, rfl⟩
    rw [huN_xφK] at hle_u
    linarith [le_max_right ((u (φ K)).toFun (xseq (φ K))).1 (f_fun x_lim).1]
  have hf_cont : @Continuous CantorSpace R inferInstance
      (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace f_fun := by
    let mR := (nearlyDiscreteMetricSpace hR).toPseudoMetricSpace
    let topR := (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace
    rw [@continuous_iff_continuousAt CantorSpace R inferInstance topR]
    intro x₀
    rw [@ContinuousAt, (@Metric.nhds_basis_ball R mR (f_fun x₀)).tendsto_right_iff]
    intro ε hε
    simp only [@Metric.mem_ball R mR]
    by_cases hx₀ : (f_fun x₀).1 = 0
    · obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hpointwise x₀ (ε / 4) (by positivity)
      let N := max N₁ N₂
      have huN_x₀ : ((u N).toFun x₀).1 ≤ ε / 4 := by
        have h1 := (hN₂ N (le_max_right _ _)).1
        rw [hx₀, max_eq_right (by positivity)] at h1
        exact h1
      have h_ev := (@Metric.nhds_basis_ball R mR ((u N).toFun x₀)).tendsto_right_iff.mp
        ((u N).continuous_toFun.tendsto x₀) (ε / 4) (by positivity)
      refine h_ev.mono fun x h1 ↦ ?_
      rw [@Metric.mem_ball R mR] at h1
      have huN_x : ((u N).toFun x).1 < ε / 2 := by
        change nearlyDiscreteDist ((u N).toFun x) ((u N).toFun x₀) < ε / 4 at h1
        by_cases heq : (u N).toFun x = (u N).toFun x₀
        · rw [heq]; linarith
        · dsimp [nearlyDiscreteDist] at h1
          rw [ite_eq_right heq] at h1
          linarith [le_max_left ((u N).toFun x).1 ((u N).toFun x₀).1]
      obtain ⟨M, hM⟩ := hpointwise x (ε / 4) (by positivity)
      let K := max N M
      have hf_x : (f_fun x).1 ≤ max ((u K).toFun x).1 (ε / 4) := (hM K (le_max_right _ _)).2
      have huK_x : ((u K).toFun x).1 < ε / 2 := by
        by_cases heq : u K = u N
        · rw [heq]; exact huN_x
        · have hd : continuousMapZeroDist (u K) (u N) < ε / 4 :=
            hN₁ K ((le_max_left N₁ N₂).trans (le_max_left _ _)) N (le_max_left N₁ N₂)
          by_cases heqx : (u K).toFun x = (u N).toFun x
          · rw [heqx]; exact huN_x
          · have hle := (continuousMapZeroDist_isGreatest heq).2 ⟨x, heqx, rfl⟩
            linarith [le_max_left ((u K).toFun x).1 ((u N).toFun x).1]
      change nearlyDiscreteDist (f_fun x) (f_fun x₀) < ε
      by_cases hfx : f_fun x = f_fun x₀
      · dsimp [nearlyDiscreteDist]; rw [ite_eq_left hfx]; exact hε
      · dsimp [nearlyDiscreteDist]
        rw [ite_eq_right hfx, hx₀, max_eq_left (hR.nonneg (f_fun x).2)]
        rcases le_max_iff.mp hf_x with h1 | h1 <;> linarith
    · have hpos : 0 < (f_fun x₀).1 := lt_of_le_of_ne (hR.nonneg (f_fun x₀).2) (Ne.symm hx₀)
      let η : ℝ := min ε ((f_fun x₀).1 / 2)
      have hη_pos : 0 < η := lt_min hε (by positivity)
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (η / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hpointwise x₀ (η / 2) (by positivity)
      let N := max N₁ N₂
      have huN_x₀ : (u N).toFun x₀ = f_fun x₀ := by
        obtain ⟨h1, h2⟩ := hN₂ N (le_max_right _ _)
        have hη_lt : η / 2 < (f_fun x₀).1 := by
          have := min_le_right ε ((f_fun x₀).1 / 2)
          linarith
        apply Subtype.ext
        apply le_antisymm
        · rcases le_max_iff.mp h1 with h | h <;> linarith
        · rcases le_max_iff.mp h2 with h | h <;> linarith
      have h_ev := (@Metric.nhds_basis_ball R mR ((u N).toFun x₀)).tendsto_right_iff.mp
        ((u N).continuous_toFun.tendsto x₀) η hη_pos
      refine h_ev.mono fun x h1 ↦ ?_
      rw [@Metric.mem_ball R mR] at h1
      have huN_x : (u N).toFun x = f_fun x₀ := by
        change nearlyDiscreteDist ((u N).toFun x) ((u N).toFun x₀) < η at h1
        rw [huN_x₀] at h1
        by_contra hne
        dsimp [nearlyDiscreteDist] at h1
        rw [ite_eq_right hne] at h1
        have hη_le := min_le_right ε ((f_fun x₀).1 / 2)
        linarith [le_max_right ((u N).toFun x).1 (f_fun x₀).1]
      obtain ⟨M, hM⟩ := hpointwise x (η / 2) (by positivity)
      let K := max N M
      have huK_x : (u K).toFun x = f_fun x₀ := by
        by_cases heq : u K = u N
        · rw [heq]; exact huN_x
        · have hd : continuousMapZeroDist (u K) (u N) < η / 2 :=
            hN₁ K ((le_max_left N₁ N₂).trans (le_max_left _ _)) N (le_max_left N₁ N₂)
          by_contra hne
          have hne' : (u K).toFun x ≠ (u N).toFun x := huN_x.symm ▸ hne
          have hle := (continuousMapZeroDist_isGreatest heq).2 ⟨x, hne', rfl⟩
          rw [huN_x] at hle
          have hη_le := min_le_right ε ((f_fun x₀).1 / 2)
          linarith [le_max_right ((u K).toFun x).1 (f_fun x₀).1]
      have hf_x : f_fun x = f_fun x₀ := by
        obtain ⟨h1, h2⟩ := hM K (le_max_right _ _)
        rw [huK_x] at h1 h2
        have hη_lt : η / 2 < (f_fun x₀).1 := by
          have := min_le_right ε ((f_fun x₀).1 / 2)
          linarith
        apply Subtype.ext
        apply le_antisymm
        · rcases le_max_iff.mp h2 with h | h <;> linarith
        · rcases le_max_iff.mp h1 with h | h <;> linarith
      rw [hf_x, @dist_self R mR]
      exact hε
  let f : ContinuousMapZero hR := ⟨f_fun, hf_cont, hf_zero⟩
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  change continuousMapZeroDist (u n) f < ε
  by_cases huf : u n = f
  · rw [huf, continuousMapZeroDist_eq_zero_of_eq]; exact hε
  · rcases (continuousMapZeroDist_isGreatest huf).1 with ⟨x, hx_ne, hmax⟩
    rw [hmax]
    obtain ⟨M, hM⟩ := hpointwise x (ε / 2) (by positivity)
    let K := max n M
    have hdist_nK : continuousMapZeroDist (u n) (u K) ≤ ε / 2 :=
      (hN n hn K (hn.trans (le_max_left _ _))).le
    have h1 : ((u n).toFun x).1 ≤ max ((u K).toFun x).1 (ε / 2) := by
      by_cases heq : u n = u K
      · rw [heq]; exact le_max_left _ _
      · by_cases heqx : (u n).toFun x = (u K).toFun x
        · rw [heqx]; exact le_max_left _ _
        · have hle := (continuousMapZeroDist_isGreatest heq).2 ⟨x, heqx, rfl⟩
          exact (le_max_left _ _).trans (le_max_of_le_right (hle.trans hdist_nK))
    have h2 : ((u K).toFun x).1 ≤ max ((u n).toFun x).1 (ε / 2) := by
      by_cases heq : u n = u K
      · rw [heq]; exact le_max_left _ _
      · by_cases heqx : (u n).toFun x = (u K).toFun x
        · rw [heqx]; exact le_max_left _ _
        · have hle := (continuousMapZeroDist_isGreatest heq).2 ⟨x, heqx, rfl⟩
          exact (le_max_right _ _).trans (le_max_of_le_right (hle.trans hdist_nK))
    obtain ⟨h3, h4⟩ := hM K (le_max_right _ _)
    have hfx_bound : (f.toFun x).1 ≤ max ((u n).toFun x).1 (ε / 2) := by
      change (f_fun x).1 ≤ _
      rcases le_max_iff.mp h4 with h | h
      · exact h.trans h2
      · exact le_max_of_le_right h
    have hunx_bound : ((u n).toFun x).1 ≤ max (f.toFun x).1 (ε / 2) := by
      change _ ≤ max (f_fun x).1 (ε / 2)
      rcases le_max_iff.mp h1 with h | h
      · rcases le_max_iff.mp h3 with h' | h'
        · exact (h.trans h').trans (le_max_left _ _)
        · exact le_max_of_le_right (h.trans h')
      · exact le_max_of_le_right h
    have hx_val_ne : (f_fun x).1 ≠ ((u n).toFun x).1 := fun h ↦ hx_ne (Subtype.ext h.symm)
    rcases lt_trichotomy ((u n).toFun x).1 (f_fun x).1 with hlt | heq | hgt
    · change max ((u n).toFun x).1 (f_fun x).1 < ε
      rw [max_eq_right hlt.le]
      rcases le_max_iff.mp hfx_bound with h | h <;> linarith
    · exact (hx_val_ne heq.symm).elim
    · change max ((u n).toFun x).1 (f_fun x).1 < ε
      rw [max_eq_left hgt.le]
      rcases le_max_iff.mp hunx_bound with h | h <;> linarith

/-- `(C₀(Γ, R), ▽)` is $\mathscr{N}(R)$-injective (`thm:univ4` (1)). -/
theorem isFiniteRUltrametricInjective_continuousMapZero {R : Set ℝ} (hR : IsRangeSet R) :
    @IsFiniteRUltrametricInjective R (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR) := by
  classical
  let mR := (nearlyDiscreteMetricSpace hR).toPseudoMetricSpace
  let topR := (nearlyDiscreteMetricSpace hR).toUniformSpace.toTopologicalSpace
  let instM : MetricSpace (ContinuousMapZero hR) := metricSpaceContinuousMapZero hR
  let instU : IsUltrametricDist (ContinuousMapZero hR) := isUltrametricDist_continuousMapZero hR
  refine isFiniteRUltrametricInjective_of_onePoint ⟨ContinuousMapZero.zero hR⟩ ?_
  intro A _ _ _ hA r hr_mem hr_tri₁ hr_tri₂ ψ hψ
  by_cases hA_emp : IsEmpty A
  · exact ⟨ContinuousMapZero.zero hR, fun a ↦ hA_emp.elim a⟩
  let instNeA : Nonempty A := not_isEmpty_iff.mp hA_emp
  by_cases h0 : ∃ a : A, r a = 0
  · obtain ⟨a₀, ha₀⟩ := h0
    refine ⟨ψ a₀, fun a ↦ ?_⟩
    have hle1 : r a ≤ dist a a₀ := by
      have := hr_tri₁ a a₀
      rwa [ha₀, max_eq_left dist_nonneg] at this
    have hle2 : dist a a₀ ≤ r a := by
      have := hr_tri₂ a a₀
      rwa [ha₀, max_eq_left (hR.nonneg (hr_mem a))] at this
    rw [hψ.dist_eq, le_antisymm hle1 hle2]
  push Not at h0
  have hr_pos : ∀ a : A, 0 < r a := fun a ↦ lt_of_le_of_ne (hR.nonneg (hr_mem a)) (Ne.symm (h0 a))
  obtain ⟨a₀, _, ha₀_min⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  set r_min : ℝ := r a₀
  have hr_min_pos : 0 < r_min := hr_pos a₀
  have hr_min_le : ∀ a : A, r_min ≤ r a := fun a ↦ ha₀_min a (Finset.mem_univ a)
  obtain ⟨z₀, hz₀⟩ := (ψ a₀).zero_mem_range
  have hz₀' : ((ψ a₀).toFun z₀).1 = 0 := hz₀
  have hopen_ball :
      IsOpen ((ψ a₀).toFun ⁻¹' @Metric.ball R mR ((ψ a₀).toFun z₀) r_min) :=
    (@IsOpen.preimage CantorSpace R inferInstance topR (ψ a₀).toFun
      (ψ a₀).continuous_toFun (@Metric.ball R mR ((ψ a₀).toFun z₀) r_min)
      (@Metric.isOpen_ball R mR _ _))
  rcases isOpen_pi_iff.mp hopen_ball z₀ (by
    rw [Set.mem_preimage]
    exact (@Metric.mem_ball_self R mR ((ψ a₀).toFun z₀) r_min hr_min_pos))
    with ⟨I, uI, hz₀I, hsubI⟩
  let N : ℕ := I.sup id + 1
  let U : Set CantorSpace := { x : CantorSpace | ∀ i < N, x i = z₀ i }
  have hU_clopen : IsClopen U := by
    have heq : U = Set.pi ↑(Finset.range N) (fun i ↦ {z₀ i}) := by
      ext x; simp [U]
    rw [heq]
    exact ⟨isClosed_set_pi fun _ _ ↦ isClosed_discrete _,
      isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _⟩
  have hU_lt : ∀ x ∈ U, ((ψ a₀).toFun x).1 < r_min := by
    intro x hxU
    have hxI : x ∈ Set.pi ↑I uI := by
      intro i hi
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [hxU i hiN]
      exact (hz₀I i hi).2
    have hball := hsubI hxI
    rw [Set.mem_preimage, Metric.mem_ball] at hball
    change nearlyDiscreteDist ((ψ a₀).toFun x) ((ψ a₀).toFun z₀) < r_min at hball
    by_cases heq : (ψ a₀).toFun x = (ψ a₀).toFun z₀
    · rw [heq, hz₀']; exact hr_min_pos
    · dsimp [nearlyDiscreteDist] at hball
      rw [ite_eq_right heq, hz₀', max_eq_left (hR.nonneg ((ψ a₀).toFun x).2)] at hball
      exact hball
  let k : ℕ := Fintype.card A
  let eA : A ≃ Fin k := Fintype.equivFin A
  let piecePos : Fin k → Set CantorSpace := fun i ↦
    { x : CantorSpace | x ∈ U ∧ x N = true ∧
      (∀ j : Fin i.1, x (N + 1 + j.1) = true) ∧ x (N + 1 + i.1) = false }
  have hpiece_clopen : ∀ i : Fin k, IsClopen (piecePos i) := by
    intro i
    have heq : piecePos i = U ∩ ({ x : CantorSpace | x N = true } ∩
        ((⋂ j : Fin i.1, { x : CantorSpace | x (N + 1 + j.1) = true }) ∩
          { x : CantorSpace | x (N + 1 + i.1) = false })) := by
      ext x
      simp only [piecePos, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine hU_clopen.inter (((isClopen_discrete {true}).preimage (continuous_apply N)).inter
      ((isClopen_iInter_of_finite fun j : Fin i.1 ↦
        (isClopen_discrete {true}).preimage (continuous_apply (N + 1 + j.1))).inter
        ((isClopen_discrete {false}).preimage (continuous_apply (N + 1 + i.1)))))
  have hpiece_disj : Pairwise (fun i₁ i₂ ↦ Disjoint (piecePos i₁) (piecePos i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · have h1 := hx₁.2.2.2
      have h2 := hx₂.2.2.1 ⟨i₁.1, hlt⟩
      rw [h1] at h2
      exact Bool.false_ne_true h2
    · exact hne (Fin.ext heq)
    · have h1 := hx₁.2.2.1 ⟨i₂.1, hgt⟩
      have h2 := hx₂.2.2.2
      rw [h2] at h1
      exact Bool.false_ne_true h1
  let wPos : Fin k → CantorSpace := fun i m ↦
    if m < N then z₀ m else if m = N + 1 + i.1 then false else true
  have hwPos_mem : ∀ i : Fin k, wPos i ∈ piecePos i := by
    intro i
    refine ⟨fun m hm ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
    · dsimp [wPos]; exact ite_eq_left hm
    · dsimp [wPos]; rw [ite_eq_right (lt_irrefl N), ite_eq_right (by omega)]
    · dsimp [wPos]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · dsimp [wPos]; rw [ite_eq_right (by omega), ite_eq_left rfl]
  let valPos : Fin k → R := fun i ↦
    if ((ψ (eA.symm i)).toFun (wPos i)).1 = r_min then ⟨0, hR.zero_mem⟩
    else ⟨r_min, hr_mem a₀⟩
  let g_fun : CantorSpace → R := fun x ↦
    if h : ∃ i : Fin k, x ∈ piecePos i then valPos h.choose
    else if x ∈ U then ⟨0, hR.zero_mem⟩
    else if r_min < ((ψ a₀).toFun x).1 then (ψ a₀).toFun x
    else ⟨0, hR.zero_mem⟩
  let w₀ : CantorSpace := fun m ↦ if m < N then z₀ m else false
  have hw₀_U : w₀ ∈ U := fun m hm ↦ ite_eq_left hm
  have hw₀_not_pos : ¬ ∃ i : Fin k, w₀ ∈ piecePos i := by
    rintro ⟨i, _, hN_true, _⟩
    dsimp [w₀] at hN_true
    rw [ite_eq_right (lt_irrefl N)] at hN_true
    exact Bool.false_ne_true hN_true
  have hg_zero : (0 : ℝ) ∈ Set.range (fun x ↦ (g_fun x).1) := by
    refine ⟨w₀, ?_⟩
    dsimp [g_fun]
    rw [dite_eq_right hw₀_not_pos, ite_eq_left hw₀_U]
  have hg_ten : IsTenuous (Set.range (fun x ↦ (g_fun x).1)) := by
    have hunion_ten : IsTenuous (Set.range (fun x ↦ ((ψ a₀).toFun x).1) ∪ {0, r_min}) :=
      isTenuous_union (ψ a₀).isTenuous_range
        (by rintro _ ⟨x, rfl⟩; exact hR.nonneg ((ψ a₀).toFun x).2)
        (isTenuous_iff.mpr (Or.inl ((Set.finite_singleton r_min).insert 0)))
        (by
          rintro _ (rfl | rfl)
          · exact le_rfl
          · exact hr_min_pos.le)
    have hunion_nonneg : Set.range (fun x ↦ ((ψ a₀).toFun x).1) ∪ {0, r_min} ⊆ Set.Ici 0 := by
      rintro _ (⟨x, rfl⟩ | rfl | rfl)
      · exact hR.nonneg ((ψ a₀).toFun x).2
      · exact le_rfl
      · exact hr_min_pos.le
    refine hunion_ten.rangeSubset hunion_nonneg ?_ hg_zero
    rintro _ ⟨x, rfl⟩
    dsimp [g_fun]
    split_ifs with hpos hU hgt
    · dsimp [valPos]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hg_clopen : ∀ v : R, v.1 ≠ 0 → IsClopen { x : CantorSpace | g_fun x = v } := by
    intro v hv0
    let above : Set CantorSpace :=
      ⋃ (s : ℝ) (_ : s ∈ Set.range (fun x ↦ ((ψ a₀).toFun x).1) ∩ Set.Ioi r_min),
        { x : CantorSpace | ((ψ a₀).toFun x).1 = s }
    have habove_fin : (Set.range (fun x ↦ ((ψ a₀).toFun x).1) ∩ Set.Ioi r_min).Finite :=
      (((isTenuous_iff_isClosed_and_finite_inter_Ici
        (by rintro _ ⟨x, rfl⟩; exact hR.nonneg ((ψ a₀).toFun x).2)).mp
          (ψ a₀).isTenuous_range).2
        r_min hr_min_pos).subset (Set.inter_subset_inter_right _ Set.Ioi_subset_Ici_self)
    have habove_clopen : IsClopen above := by
      refine habove_fin.isClopen_biUnion fun s hs ↦ ?_
      rcases hs with ⟨⟨y, rfl⟩, hs_gt⟩
      have heq : { x : CantorSpace | ((ψ a₀).toFun x).1 = ((ψ a₀).toFun y).1 } =
          { x : CantorSpace | (ψ a₀).toFun x = (ψ a₀).toFun y } := by
        ext x; simp [Subtype.ext_iff]
      rw [heq]
      exact (ψ a₀).isClopen_fiber ((ψ a₀).toFun y) (lt_trans hr_min_pos hs_gt).ne'
    have habove_iff : ∀ x : CantorSpace, x ∈ above ↔ r_min < ((ψ a₀).toFun x).1 := by
      intro x
      simp only [above, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_Ioi,
        Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨_, ⟨_, hgt⟩, heq⟩ ↦ heq ▸ hgt,
        fun hgt ↦ ⟨((ψ a₀).toFun x).1, ⟨⟨x, rfl⟩, hgt⟩, rfl⟩⟩
    let tailSet : Set CantorSpace :=
      Uᶜ ∩ (above ∩ { x : CantorSpace | (ψ a₀).toFun x = v })
    have htail_clopen : IsClopen tailSet :=
      hU_clopen.compl.inter (habove_clopen.inter ((ψ a₀).isClopen_fiber v hv0))
    by_cases hvr : v.1 = r_min
    · have heq_set : { x : CantorSpace | g_fun x = v } =
          tailSet ∪ ⋃ i ∈ { i : Fin k | valPos i = v }, piecePos i := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, tailSet, Set.mem_inter_iff, Set.mem_compl_iff,
          habove_iff, Set.mem_iUnion, exists_prop]
        dsimp [g_fun]
        split_ifs with hpos hU hgt
        · refine ⟨fun hval ↦ Or.inr ⟨hpos.choose, hval, hpos.choose_spec⟩, ?_⟩
          rintro (⟨hxU, _, _⟩ | ⟨i, hval, hxi⟩)
          · exact (hxU hpos.choose_spec.1).elim
          · have hi_eq : i = hpos.choose := by
              by_contra hne
              exact Set.disjoint_left.mp (hpiece_disj hne) hxi hpos.choose_spec
            exact hi_eq ▸ hval
        · refine ⟨fun h0 ↦ (hv0 (congrArg Subtype.val h0).symm).elim, ?_⟩
          rintro (⟨hxU, _, _⟩ | ⟨i, _, hxi⟩)
          · exact (hxU hU).elim
          · exact (hpos ⟨i, hxi⟩).elim
        · refine ⟨fun hfx ↦ Or.inl ⟨hU, hgt, hfx⟩, ?_⟩
          rintro (⟨_, _, hfx⟩ | ⟨i, _, hxi⟩)
          · exact hfx
          · exact (hU hxi.1).elim
        · refine ⟨fun h0 ↦ (hv0 (congrArg Subtype.val h0).symm).elim, ?_⟩
          rintro (⟨_, hgt', _⟩ | ⟨i, _, hxi⟩)
          · exact (hgt hgt').elim
          · exact (hU hxi.1).elim
      rw [heq_set]
      exact htail_clopen.union
        ((Set.toFinite { i : Fin k | valPos i = v }).isClopen_biUnion fun i _ ↦ hpiece_clopen i)
    · have heq_set : { x : CantorSpace | g_fun x = v } = tailSet := by
        ext x
        simp only [Set.mem_ofPred_eq, tailSet, Set.mem_inter_iff, Set.mem_compl_iff, habove_iff]
        dsimp [g_fun]
        split_ifs with hpos hU hgt
        · refine ⟨fun hval ↦ ?_, fun ⟨hxU, _, _⟩ ↦ (hxU hpos.choose_spec.1).elim⟩
          exfalso
          dsimp [valPos] at hval
          split_ifs at hval
          · exact hv0 (congrArg Subtype.val hval).symm
          · exact hvr (congrArg Subtype.val hval).symm
        · exact ⟨fun h0 ↦ (hv0 (congrArg Subtype.val h0).symm).elim,
            fun ⟨hxU, _, _⟩ ↦ (hxU hU).elim⟩
        · exact ⟨fun hfx ↦ ⟨hU, hgt, hfx⟩, fun ⟨_, _, hfx⟩ ↦ hfx⟩
        · exact ⟨fun h0 ↦ (hv0 (congrArg Subtype.val h0).symm).elim,
            fun ⟨_, hgt', _⟩ ↦ (hgt hgt').elim⟩
      rw [heq_set]
      exact htail_clopen
  let g : ContinuousMapZero hR :=
    ContinuousMapZero.ofClopenTenuous hR g_fun hg_zero hg_ten hg_clopen
  have hpoint_aa₀ : ∀ (a' : A) (x : CantorSpace),
      ((ψ a').toFun x).1 ≤ max ((ψ a₀).toFun x).1 (r a') ∧
        ((ψ a₀).toFun x).1 ≤ max ((ψ a').toFun x).1 (r a') := by
    intro a' x
    have ha'_a₀_le : dist a' a₀ ≤ r a' := by
      have := hr_tri₂ a' a₀
      rwa [max_eq_left (hr_min_le a')] at this
    by_cases heq : (ψ a').toFun x = (ψ a₀).toFun x
    · rw [heq]; exact ⟨le_max_left _ _, le_max_left _ _⟩
    · have hle : max ((ψ a').toFun x).1 ((ψ a₀).toFun x).1 ≤ r a' := by
        have h1 : max ((ψ a').toFun x).1 ((ψ a₀).toFun x).1 ≤
            continuousMapZeroDist (ψ a') (ψ a₀) :=
          (continuousMapZeroDist_isGreatest (fun h ↦
            heq (congrArg (fun k : ContinuousMapZero hR ↦ k.toFun x) h))).2 ⟨x, heq, rfl⟩
        have hdist : continuousMapZeroDist (ψ a') (ψ a₀) = dist a' a₀ := hψ.dist_eq a' a₀
        linarith
      exact ⟨(le_max_left _ _).trans (hle.trans (le_max_right _ _)),
        (le_max_right _ _).trans (hle.trans (le_max_right _ _))⟩
  have hg_bound : ∀ (a' : A) (x : CantorSpace),
      ((ψ a').toFun x).1 ≤ max (g.toFun x).1 (r a') ∧
        (g.toFun x).1 ≤ max ((ψ a').toFun x).1 (r a') := by
    intro a' x
    obtain ⟨h1, h2⟩ := hpoint_aa₀ a' x
    have hmin_le : r_min ≤ r a' := hr_min_le a'
    change ((ψ a').toFun x).1 ≤ max (g_fun x).1 (r a') ∧
      (g_fun x).1 ≤ max ((ψ a').toFun x).1 (r a')
    dsimp [g_fun]
    split_ifs with hpos hU hgt
    · have hx_lt : ((ψ a₀).toFun x).1 < r_min := hU_lt x hpos.choose_spec.1
      have hψa'_le : ((ψ a').toFun x).1 ≤ r a' := by
        rcases le_max_iff.mp h1 with h | h <;> linarith [hx_lt, hmin_le]
      have hg_le : (valPos hpos.choose).1 ≤ r_min := by
        dsimp [valPos]; split_ifs
        · exact hr_min_pos.le
        · exact le_rfl
      exact ⟨le_max_of_le_right hψa'_le, le_max_of_le_right (hg_le.trans hmin_le)⟩
    · have hx_lt : ((ψ a₀).toFun x).1 < r_min := hU_lt x hU
      have hψa'_le : ((ψ a').toFun x).1 ≤ r a' := by
        rcases le_max_iff.mp h1 with h | h <;> linarith [hx_lt, hmin_le]
      exact ⟨le_max_of_le_right hψa'_le, le_max_of_le_right (hr_pos a').le⟩
    · exact ⟨h1, h2⟩
    · push Not at hgt
      have hψa'_le : ((ψ a').toFun x).1 ≤ r a' := by
        rcases le_max_iff.mp h1 with h | h <;> linarith [hgt, hmin_le]
      exact ⟨le_max_of_le_right hψa'_le, le_max_of_le_right (hr_pos a').le⟩
  refine ⟨g, fun a ↦ ?_⟩
  have hdist_aa₀ : dist (ψ a) (ψ a₀) = dist a a₀ := hψ.dist_eq a a₀
  have ha_a₀_le : dist a a₀ ≤ r a := by
    have := hr_tri₂ a a₀
    rwa [max_eq_left (hr_min_le a)] at this
  by_cases ha_eq : r a = r_min
  · refine ((continuousMapZeroDist_eq_iff ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) g).mpr ⟨?_, ?_⟩).symm
    · let i := eA a
      let wi := wPos i
      have hwi_mem : ∃ j : Fin k, wi ∈ piecePos j := ⟨i, hwPos_mem i⟩
      have hchoose_eq : hwi_mem.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hpiece_disj hne) hwi_mem.choose_spec (hwPos_mem i)
      have hg_wi : g.toFun wi = valPos i := by
        change g_fun wi = valPos i
        dsimp [g_fun]
        rw [dite_eq_left hwi_mem, hchoose_eq]
      have hψ_wi : (ψ a).toFun wi = (ψ (eA.symm i)).toFun (wPos i) := by
        have ha_i : eA.symm i = a := eA.symm_apply_apply a
        rw [ha_i]
      refine ⟨wi, ?_, ?_⟩
      · rw [hg_wi, hψ_wi]
        dsimp [valPos]
        split_ifs with heq_r
        · intro hsub
          have h0 : r_min = 0 := heq_r.symm.trans (congrArg Subtype.val hsub)
          exact hr_min_pos.ne' h0
        · intro hsub
          exact heq_r (congrArg Subtype.val hsub)
      · rw [hg_wi, hψ_wi, ha_eq]
        dsimp [valPos]
        split_ifs with heq_r
        · rw [heq_r, max_eq_left hr_min_pos.le]
        · dsimp only
          have hle_min : ((ψ (eA.symm i)).toFun (wPos i)).1 ≤ r_min := by
            have h1 := (hpoint_aa₀ (eA.symm i) (wPos i)).1
            have h2 := hU_lt (wPos i) (hwPos_mem i).1
            have hr_ei : r (eA.symm i) = r_min := by
              have : eA.symm i = a := eA.symm_apply_apply a
              rw [this, ha_eq]
            rcases le_max_iff.mp h1 with h | h <;> linarith
          exact max_eq_right hle_min
    · intro x hgt
      by_contra hne
      obtain ⟨b1, b2⟩ := hg_bound a x
      have hx_val_ne : ((ψ a).toFun x).1 ≠ (g.toFun x).1 := fun h ↦ hne (Subtype.ext h)
      rcases lt_trichotomy ((ψ a).toFun x).1 (g.toFun x).1 with hlt | heq | hgt'
      · rw [max_eq_right hlt.le] at hgt
        rcases le_max_iff.mp b2 with h | h <;> linarith
      · exact (hx_val_ne heq).elim
      · rw [max_eq_left hgt'.le] at hgt
        rcases le_max_iff.mp b1 with h | h <;> linarith
  · have ha_gt_min : r_min < r a := lt_of_le_of_ne (hr_min_le a) (Ne.symm ha_eq)
    have hra_le : r a ≤ dist a a₀ := by
      have htri := hr_tri₁ a a₀
      rcases le_max_iff.mp htri with h1 | h2
      · exact h1
      · exfalso; linarith
    have hd_aa₀ : dist (ψ a) (ψ a₀) = r a :=
      hdist_aa₀.trans (le_antisymm ha_a₀_le hra_le)
    obtain ⟨⟨xr, hxr_ne, hxr_max⟩, _⟩ :=
      (continuousMapZeroDist_eq_iff ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) (ψ a₀)).mp hd_aa₀.symm
    refine ((continuousMapZeroDist_eq_iff ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) g).mpr ⟨?_, ?_⟩).symm
    · by_cases hxrU : xr ∈ U
      · have hψa₀_lt : ((ψ a₀).toFun xr).1 < r_min := hU_lt xr hxrU
        have hψa_eq : ((ψ a).toFun xr).1 = r a := by
          rcases max_cases ((ψ a).toFun xr).1 ((ψ a₀).toFun xr).1 with ⟨h, _⟩ | ⟨h, _⟩
          · exact h.symm.trans hxr_max
          · exfalso; linarith [h.symm.trans hxr_max]
        have hg_le : (g.toFun xr).1 ≤ r_min := by
          change (g_fun xr).1 ≤ r_min
          dsimp [g_fun]
          split_ifs
          · dsimp [valPos]; split_ifs
            · exact hr_min_pos.le
            · exact le_rfl
          · exact hr_min_pos.le
        have hg_lt : (g.toFun xr).1 < ((ψ a).toFun xr).1 := by linarith
        refine ⟨xr, fun h ↦ hg_lt.ne (congrArg Subtype.val h.symm), ?_⟩
        rw [max_eq_left hg_lt.le, hψa_eq]
      · have hxr_not_pos : ¬ ∃ i : Fin k, xr ∈ piecePos i := fun ⟨i, hxi⟩ ↦ hxrU hxi.1
        by_cases hgt0 : r_min < ((ψ a₀).toFun xr).1
        · have hg_eq : g.toFun xr = (ψ a₀).toFun xr := by
            change g_fun xr = (ψ a₀).toFun xr
            dsimp [g_fun]
            rw [dite_eq_right hxr_not_pos, ite_eq_right hxrU, ite_eq_left hgt0]
          refine ⟨xr, hg_eq ▸ hxr_ne, ?_⟩
          rw [hg_eq]
          exact hxr_max
        · push Not at hgt0
          have hψa_eq : ((ψ a).toFun xr).1 = r a := by
            rcases max_cases ((ψ a).toFun xr).1 ((ψ a₀).toFun xr).1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact h.symm.trans hxr_max
            · exfalso; linarith [h.symm.trans hxr_max]
          have hg_eq : g.toFun xr = ⟨0, hR.zero_mem⟩ := by
            change g_fun xr = ⟨0, hR.zero_mem⟩
            dsimp [g_fun]
            rw [dite_eq_right hxr_not_pos, ite_eq_right hxrU, ite_eq_right (not_lt.mpr hgt0)]
          have hg_lt : (g.toFun xr).1 < ((ψ a).toFun xr).1 := by
            rw [hg_eq, hψa_eq]; exact hr_pos a
          refine ⟨xr, fun h ↦ hg_lt.ne (congrArg Subtype.val h.symm), ?_⟩
          rw [max_eq_left hg_lt.le, hψa_eq]
    · intro x hgt
      by_contra hne
      obtain ⟨b1, b2⟩ := hg_bound a x
      have hx_val_ne : ((ψ a).toFun x).1 ≠ (g.toFun x).1 := fun h ↦ hne (Subtype.ext h)
      rcases lt_trichotomy ((ψ a).toFun x).1 (g.toFun x).1 with hlt | heq | hgt'
      · rw [max_eq_right hlt.le] at hgt
        rcases le_max_iff.mp b2 with h | h <;> linarith
      · exact (hx_val_ne heq).elim
      · rw [max_eq_left hgt'.le] at hgt
        rcases le_max_iff.mp b1 with h | h <;> linarith

end NearlyDiscrete

/-- **Theorem `thm:univ4` (1) (`Unique.tex`, lines 1678–1684)**:
For every range set `R`, `(C₀(Γ, R), ▽)` is complete and $\mathscr{N}(R)$-injective, and when `R`
is countable, `(C₀(Γ, R), ▽)` is an $R$-Urysohn universal ultrametric space. -/
theorem isUrysohnUniversalUltrametric_continuousMapZero
    {R : Set ℝ} (hR : IsRangeSet R) (hR_cnt : R.Countable) :
    @IsUrysohnUniversalUltrametric R (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR) :=
  @isUrysohnUniversalUltrametric_iff R (ContinuousMapZero hR)
    (metricSpaceContinuousMapZero hR) |>.mpr
    ⟨isUltrametricDist_continuousMapZero hR, isRValuedDist_continuousMapZero hR,
      separableSpace_continuousMapZero_of_countable hR hR_cnt,
      completeSpace_continuousMapZero hR,
      isFiniteRUltrametricInjective_continuousMapZero hR⟩

end Papers.arxiv_2302_00306
