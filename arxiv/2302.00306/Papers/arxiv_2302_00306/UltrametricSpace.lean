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

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Papers.arxiv_2302_00306.ContinuousMapsPetaloid

import Mathlib.Topology.Constructions

/-!
# Spaces of continuous pseudo-ultrametrics $(Cpu(X, R), UD_X^R)$ (Section 4, Example (2))

This module formalizes Example (2) in Section 4 of Yoshito Ishiki, *Uniqueness and homogeneity of
non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306`): the space
`(Cpu(X, R), UD_X^R)` of continuous $R$-valued pseudo-ultrametrics on a compact ultrametrizable
space `X` with an accumulation point.

## Main declarations

* `ContinuousPseudoUltrametric`: continuous $R$-valued pseudo-ultrametrics `Cpu(X, R)`.
* `pseudoUltrametricDist`: the ultrametric `UD_X^R` on `Cpu(X, R)`.
* `pseudoUltrametricDist_eq_iff`: characterization of `r = UD_X^R(d, e)`
  (`[Ishiki2023const, Cor. 2.30]`).
* `IsCompactUltrametrizableWithAccPt`, `isCompactUltrametrizableWithAccPt_cantorSpace`:
  compact ultrametrizable topological space with an accumulation point, witnessed by `CantorSpace`.
* `isUrysohnUniversalUltrametric_continuousPseudoUltrametric` (`thm:univ4` (2)):
  `(Cpu(X, R), UD_X^R)` is an $R$-Urysohn universal ultrametric space (and separable when `R` is
  countable).
* `isPetaloid_continuousPseudoUltrametric` (`thm:petaloidexam` (2)): `(Cpu(X, R), UD_X^R)` is
  $R$-petaloid with pieces `Π_{Cpu(X, R)}(S) = Cpu(X, S)`.

## Source correspondence

* Section 4 (`Unique.tex`, lines 1616–1630): `ContinuousPseudoUltrametric`,
  `pseudoUltrametricDist`.
* Theorem `thm:univ4` (2) (`Unique.tex`, lines 1685–1692):
  `isUrysohnUniversalUltrametric_continuousPseudoUltrametric`.
* Theorem `thm:petaloidexam` (2) (`Unique.tex`, lines 1733, 1793–1805):
  `isPetaloid_continuousPseudoUltrametric`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

/-- **Section 4 (`Unique.tex`, lines 1616–1622)**:
The space `Cpu(X, R)` of continuous $R$-valued pseudo-ultrametrics `d : X × X → R` on a
topological space `X`, where `R` carries the Euclidean subspace topology. -/
structure ContinuousPseudoUltrametric (X : Type*) [TopologicalSpace X] {R : Set ℝ}
    (hR : IsRangeSet R) where
  /-- Underlying symmetric function `X → X → R`. -/
  toFun : X → X → R
  /-- Continuity of `(x, y) ↦ d(x, y)` on `X × X`. -/
  continuous_toFun : Continuous (fun p : X × X ↦ toFun p.1 p.2)
  /-- Zero on the diagonal. -/
  dist_self : ∀ x : X, (toFun x x).1 = 0
  /-- Symmetry. -/
  dist_comm : ∀ x y : X, toFun x y = toFun y x
  /-- Strong triangle inequality. -/
  dist_triangle_max : ∀ x y z : X, (toFun x z).1 ≤ max (toFun x y).1 (toFun y z).1

@[ext]
theorem ContinuousPseudoUltrametric.ext {X : Type*} [TopologicalSpace X] {R : Set ℝ}
    {hR : IsRangeSet R} {d e : ContinuousPseudoUltrametric X hR}
    (h : ∀ x y : X, d.toFun x y = e.toFun x y) : d = e := by
  cases d; cases e
  simp only [ContinuousPseudoUltrametric.mk.injEq]
  funext x y
  exact h x y

namespace ContinuousPseudoUltrametric

/-- The identically zero continuous pseudo-ultrametric on `X`. -/
def zero (X : Type*) [TopologicalSpace X] {R : Set ℝ} (hR : IsRangeSet R) :
    ContinuousPseudoUltrametric X hR where
  toFun := fun _ _ ↦ ⟨0, hR.zero_mem⟩
  continuous_toFun := continuous_const
  dist_self := fun _ ↦ rfl
  dist_comm := fun _ _ ↦ rfl
  dist_triangle_max := fun _ _ _ ↦ by simp

/-- Sharp ultrametric triangle inequality for a continuous pseudo-ultrametric. -/
lemma dist_eq_max_of_ne {X : Type*} [TopologicalSpace X] {R : Set ℝ} {hR : IsRangeSet R}
    (d : ContinuousPseudoUltrametric X hR) {x y z : X}
    (hne : (d.toFun x y).1 ≠ (d.toFun y z).1) :
    (d.toFun x z).1 = max (d.toFun x y).1 (d.toFun y z).1 := by
  apply le_antisymm (d.dist_triangle_max x y z)
  rcases lt_trichotomy (d.toFun x y).1 (d.toFun y z).1 with hlt | heq | hgt
  · rw [max_eq_right hlt.le]
    by_contra hlt'
    push Not at hlt'
    have htri := d.dist_triangle_max y x z
    rw [d.dist_comm y x] at htri
    linarith [max_lt hlt hlt']
  · exact (hne heq).elim
  · rw [max_eq_left hgt.le]
    by_contra hlt'
    push Not at hlt'
    have htri := d.dist_triangle_max x z y
    rw [d.dist_comm z y] at htri
    linarith [max_lt hlt' hgt]

/-- On a compact space `X`, the range of any `d ∈ Cpu(X, R)` is tenuous. -/
theorem isTenuous_range {X : Type*} [TopologicalSpace X] [CompactSpace X] {R : Set ℝ}
    {hR : IsRangeSet R} (d : ContinuousPseudoUltrametric X hR) :
    IsTenuous (Set.range (fun p : X × X ↦ (d.toFun p.1 p.2).1)) := by
  classical
  have hcont : Continuous (fun p : X × X ↦ (d.toFun p.1 p.2).1) :=
    continuous_subtype_val.comp d.continuous_toFun
  have hcomp : IsCompact (Set.range (fun p : X × X ↦ (d.toFun p.1 p.2).1)) :=
    isCompact_range hcont
  have hnonneg : Set.range (fun p : X × X ↦ (d.toFun p.1 p.2).1) ⊆ Set.Ici 0 := by
    rintro _ ⟨p, rfl⟩; exact hR.nonneg (d.toFun p.1 p.2).2
  refine (isTenuous_iff_isClosed_and_finite_inter_Ici hnonneg).mpr ⟨hcomp.isClosed, ?_⟩
  intro ε hε
  let U : X → Set X := fun x ↦ { y : X | (d.toFun x y).1 < ε }
  have hU_open : ∀ x : X, IsOpen (U x) := fun x ↦
    isOpen_lt (hcont.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hU_cov : (Set.univ : Set X) ⊆ ⋃ x : X, U x := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    change (d.toFun x x).1 < ε
    rw [d.dist_self x]
    exact hε
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  refine ((s ×ˢ s).image (fun p : X × X ↦ (d.toFun p.1 p.2).1)).finite_toSet.subset ?_
  rintro _ ⟨⟨⟨x, y⟩, rfl⟩, hge⟩
  change ε ≤ (d.toFun x y).1 at hge
  obtain ⟨xi, hxi_s, hxi_U⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  obtain ⟨yj, hyj_s, hyj_U⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  change (d.toFun xi x).1 < ε at hxi_U
  change (d.toFun yj y).1 < ε at hyj_U
  have hxi_x : (d.toFun x xi).1 < ε := by rw [d.dist_comm x xi]; exact hxi_U
  have h1 : (d.toFun xi y).1 = (d.toFun x y).1 := by
    have hne : (d.toFun xi x).1 ≠ (d.toFun x y).1 := (lt_of_lt_of_le hxi_U hge).ne
    rw [d.dist_eq_max_of_ne hne, max_eq_right (le_of_lt (lt_of_lt_of_le hxi_U hge))]
  have h2 : (d.toFun xi yj).1 = (d.toFun x y).1 := by
    have hne : (d.toFun xi y).1 ≠ (d.toFun y yj).1 := by
      rw [h1, d.dist_comm y yj]
      exact (lt_of_lt_of_le hyj_U hge).ne'
    rw [d.dist_eq_max_of_ne hne, h1, d.dist_comm y yj,
      max_eq_left (le_of_lt (lt_of_lt_of_le hyj_U hge))]
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨(xi, yj), Finset.mem_product.mpr ⟨hxi_s, hyj_s⟩, h2⟩)

/-- Construct `d ∈ Cpu(X, R)` from a tenuous-range pseudo-ultrametric whose nonzero fibers are
clopen. -/
def ofClopenTenuous {X : Type*} [TopologicalSpace X] {R : Set ℝ} (hR : IsRangeSet R)
    (f : X → X → R)
    (hself : ∀ x : X, (f x x).1 = 0)
    (hcomm : ∀ x y : X, f x y = f y x)
    (htri : ∀ x y z : X, (f x z).1 ≤ max (f x y).1 (f y z).1)
    (hten : IsTenuous (Set.range (fun p : X × X ↦ (f p.1 p.2).1)))
    (hclopen : ∀ v : R, v.1 ≠ 0 → IsClopen { p : X × X | f p.1 p.2 = v }) :
    ContinuousPseudoUltrametric X hR where
  toFun := f
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [ContinuousAt, _root_.tendsto_nhds]
    intro U hU hp₀U
    by_cases hp₀ : (f p₀.1 p₀.2).1 = 0
    · obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hU (f p₀.1 p₀.2) hp₀U
      let ImF : Set ℝ := Set.range (fun p : X × X ↦ (f p.1 p.2).1)
      have hIm_nonneg : ImF ⊆ Set.Ici 0 := by
        rintro _ ⟨p, rfl⟩; exact hR.nonneg (f p.1 p.2).2
      have hfin : (ImF ∩ Set.Ici ε).Finite :=
        ((isTenuous_iff_isClosed_and_finite_inter_Ici hIm_nonneg).mp hten).2 ε hε_pos
      let F_bad : Set (X × X) :=
        ⋃ (r : ℝ) (_ : r ∈ ImF ∩ Set.Ici ε), { p : X × X | (f p.1 p.2).1 = r }
      have hF_closed : IsClosed F_bad := by
        refine hfin.isClosed_biUnion fun r hr ↦ ?_
        have hr_pos : 0 < r := lt_of_lt_of_le hε_pos hr.2
        have hrR : r ∈ R := by
          rcases hr.1 with ⟨p, rfl⟩; exact (f p.1 p.2).2
        have heq : { p : X × X | (f p.1 p.2).1 = r } =
            { p : X × X | f p.1 p.2 = ⟨r, hrR⟩ } := by
          ext p; simp [Subtype.ext_iff]
        rw [heq]
        exact (hclopen ⟨r, hrR⟩ hr_pos.ne').isClosed
      have hp₀_not : p₀ ∉ F_bad := by
        simp only [F_bad, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ici,
          Set.mem_ofPred_eq, exists_prop]
        rintro ⟨r, ⟨_, hr_ge⟩, hp₀_eq⟩
        linarith
      refine Filter.mem_of_superset (hF_closed.isOpen_compl.mem_nhds hp₀_not) fun p hp ↦ ?_
      apply hε_ball
      change dist (f p.1 p.2) (f p₀.1 p₀.2) < ε
      rw [Subtype.dist_eq, Real.dist_eq, hp₀, sub_zero,
        abs_of_nonneg (hR.nonneg (f p.1 p.2).2)]
      by_contra hge
      push Not at hge
      exact hp (Set.mem_iUnion₂.mpr ⟨(f p.1 p.2).1, ⟨⟨p, rfl⟩, hge⟩, rfl⟩)
    · refine Filter.mem_of_superset
        ((hclopen (f p₀.1 p₀.2) hp₀).isOpen.mem_nhds rfl) fun p hp ↦ ?_
      change f p.1 p.2 = f p₀.1 p₀.2 at hp
      change f p.1 p.2 ∈ U
      rw [hp]
      exact hp₀U
  dist_self := hself
  dist_comm := hcomm
  dist_triangle_max := htri

@[simp]
theorem ofClopenTenuous_toFun {X : Type*} [TopologicalSpace X] {R : Set ℝ} (hR : IsRangeSet R)
    (f : X → X → R)
    (hself : ∀ x : X, (f x x).1 = 0)
    (hcomm : ∀ x y : X, f x y = f y x)
    (htri : ∀ x y z : X, (f x z).1 ≤ max (f x y).1 (f y z).1)
    (hten : IsTenuous (Set.range (fun p : X × X ↦ (f p.1 p.2).1)))
    (hclopen : ∀ v : R, v.1 ≠ 0 → IsClopen { p : X × X | f p.1 p.2 = v }) :
    (ofClopenTenuous hR f hself hcomm htri hten hclopen).toFun = f := by
  dsimp [ofClopenTenuous]

end ContinuousPseudoUltrametric

/-- Disagreement thresholds `{ r | ∃ x y, d(x, y) ≠ e(x, y) ∧ max (d(x, y)) (e(x, y)) = r }`
for `d, e ∈ Cpu(X, R)`. -/
@[expose]
def pseudoUltrametricDiffSet {X : Type*} [TopologicalSpace X] {R : Set ℝ} {hR : IsRangeSet R}
    (d e : ContinuousPseudoUltrametric X hR) : Set ℝ :=
  { r : ℝ | ∃ x y : X, d.toFun x y ≠ e.toFun x y ∧ max (d.toFun x y).1 (e.toFun x y).1 = r }

@[simp]
lemma mem_pseudoUltrametricDiffSet_iff {X : Type*} [TopologicalSpace X] {R : Set ℝ}
    {hR : IsRangeSet R} {d e : ContinuousPseudoUltrametric X hR} {r : ℝ} :
    r ∈ pseudoUltrametricDiffSet d e ↔
      ∃ x y : X, d.toFun x y ≠ e.toFun x y ∧ max (d.toFun x y).1 (e.toFun x y).1 = r :=
  Iff.rfl

/-- **Section 4 (`Unique.tex`, lines 1623–1627)**:
The ultrametric `UD_X^R(d, e)` on `Cpu(X, R)`. -/
noncomputable def pseudoUltrametricDist {X : Type*} [TopologicalSpace X] {R : Set ℝ}
    {hR : IsRangeSet R} (d e : ContinuousPseudoUltrametric X hR) : ℝ :=
  sSup (insert (0 : ℝ) (pseudoUltrametricDiffSet d e))

lemma pseudoUltrametricDist_eq_zero_of_eq {X : Type*} [TopologicalSpace X] {R : Set ℝ}
    {hR : IsRangeSet R} (d : ContinuousPseudoUltrametric X hR) :
    pseudoUltrametricDist d d = 0 := by
  have hemp : pseudoUltrametricDiffSet d d = ∅ := by
    ext r
    simp [pseudoUltrametricDiffSet]
  simp [pseudoUltrametricDist, hemp]

theorem pseudoUltrametricDist_isGreatest {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {R : Set ℝ} {hR : IsRangeSet R} {d e : ContinuousPseudoUltrametric X hR} (hne : d ≠ e) :
    IsGreatest (pseudoUltrametricDiffSet d e) (pseudoUltrametricDist d e) := by
  let ImD : Set ℝ := Set.range (fun p : X × X ↦ (d.toFun p.1 p.2).1)
  let ImE : Set ℝ := Set.range (fun p : X × X ↦ (e.toFun p.1 p.2).1)
  have hImD_nonneg : ImD ⊆ Set.Ici 0 := by rintro _ ⟨p, rfl⟩; exact hR.nonneg (d.toFun p.1 p.2).2
  have hImE_nonneg : ImE ⊆ Set.Ici 0 := by rintro _ ⟨p, rfl⟩; exact hR.nonneg (e.toFun p.1 p.2).2
  have hunion_nonneg : ImD ∪ ImE ⊆ Set.Ici 0 := Set.union_subset hImD_nonneg hImE_nonneg
  have hunion_ten : IsTenuous (ImD ∪ ImE) :=
    isTenuous_union d.isTenuous_range hImD_nonneg e.isTenuous_range hImE_nonneg
  have hins_sub : insert (0 : ℝ) (pseudoUltrametricDiffSet d e) ⊆ ImD ∪ ImE := by
    rintro _ (rfl | ⟨x, y, _, rfl⟩)
    · obtain ⟨x₀⟩ := show Nonempty X by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        exact hne (ContinuousPseudoUltrametric.ext fun x ↦ hemp.elim x)
      exact Or.inl ⟨(x₀, x₀), d.dist_self x₀⟩
    · rcases le_total (d.toFun x y).1 (e.toFun x y).1 with hle | hle
      · rw [max_eq_right hle]; exact Or.inr ⟨(x, y), rfl⟩
      · rw [max_eq_left hle]; exact Or.inl ⟨(x, y), rfl⟩
  have h0_mem : (0 : ℝ) ∈ insert (0 : ℝ) (pseudoUltrametricDiffSet d e) := Or.inl rfl
  have hins_nonneg : insert (0 : ℝ) (pseudoUltrametricDiffSet d e) ⊆ Set.Ici 0 :=
    hins_sub.trans hunion_nonneg
  have hins_ten : IsTenuous (insert (0 : ℝ) (pseudoUltrametricDiffSet d e)) :=
    hunion_ten.rangeSubset hunion_nonneg hins_sub h0_mem
  obtain ⟨r, hr_mem, hr_max⟩ :=
    exists_isGreatest_of_isTenuous hins_ten hins_nonneg Set.Subset.rfl ⟨0, h0_mem⟩
  have hsup_eq : pseudoUltrametricDist d e = r :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0, h0_mem⟩ hr_max.2 fun w hw ↦ ⟨r, hr_mem, hw⟩
  have hdiff_ne : (pseudoUltrametricDiffSet d e).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext x y
    by_contra hxy
    have hxy' : d.toFun x y ≠ e.toFun x y := fun h ↦ hxy (congrArg Subtype.val h)
    exact Set.notMem_empty (max (d.toFun x y).1 (e.toFun x y).1)
      (hemp ▸ ⟨x, y, hxy', rfl⟩)
  obtain ⟨r₀, x₀, y₀, hxy₀, hr₀_eq⟩ := hdiff_ne
  have hr₀_pos : 0 < r₀ := by
    rw [← hr₀_eq]
    have hval_ne : (d.toFun x₀ y₀).1 ≠ (e.toFun x₀ y₀).1 := fun h ↦ hxy₀ (Subtype.ext h)
    rcases lt_trichotomy (d.toFun x₀ y₀).1 (e.toFun x₀ y₀).1 with hlt | heq | hgt
    · rw [max_eq_right hlt.le]
      exact lt_of_le_of_lt (hR.nonneg (d.toFun x₀ y₀).2) hlt
    · exact (hval_ne heq).elim
    · rw [max_eq_left hgt.le]
      exact lt_of_le_of_lt (hR.nonneg (e.toFun x₀ y₀).2) hgt
  have hr_diff : r ∈ pseudoUltrametricDiffSet d e := by
    rcases hr_mem with rfl | hr_d
    · linarith [hr_max.2 (Or.inr ⟨x₀, y₀, hxy₀, hr₀_eq⟩)]
    · exact hr_d
  rw [hsup_eq]
  exact ⟨hr_diff, fun s hs ↦ hr_max.2 (Or.inr hs)⟩

/-- **Characterization of `UD_X^R` (`[Ishiki2023const, Cor. 2.30]`)**:
For `r ∈ R \ {0}`, `r = UD_X^R(d, e)` iff `∃ x y, d(x, y) ≠ e(x, y) ∧ max (d(x, y)) (e(x, y)) = r`
and `d(x, y) = e(x, y)` whenever `r < max (d(x, y)) (e(x, y))`. -/
theorem pseudoUltrametricDist_eq_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {R : Set ℝ} {hR : IsRangeSet R} {r : ℝ} (hr : r ∈ R \ {0})
    (d e : ContinuousPseudoUltrametric X hR) :
    r = pseudoUltrametricDist d e ↔
      (∃ x y : X, d.toFun x y ≠ e.toFun x y ∧ max (d.toFun x y).1 (e.toFun x y).1 = r) ∧
      (∀ x y : X, r < max (d.toFun x y).1 (e.toFun x y).1 → d.toFun x y = e.toFun x y) := by
  constructor
  · rintro rfl
    have hne : d ≠ e := by
      rintro rfl
      exact hr.2 (pseudoUltrametricDist_eq_zero_of_eq d)
    obtain ⟨hmem, hmax⟩ := pseudoUltrametricDist_isGreatest hne
    refine ⟨hmem, fun x y hgt ↦ ?_⟩
    by_contra hxy
    exact not_lt_of_ge (hmax ⟨x, y, hxy, rfl⟩) hgt
  · rintro ⟨⟨x₀, y₀, hxy₀, hr₀⟩, hall⟩
    have hne : d ≠ e := fun h ↦ hxy₀ (by rw [h])
    obtain ⟨hmem, hmax⟩ := pseudoUltrametricDist_isGreatest hne
    apply le_antisymm (hmax ⟨x₀, y₀, hxy₀, hr₀⟩)
    rcases hmem with ⟨x₁, y₁, hxy₁, hr₁⟩
    rw [← hr₁]
    by_contra hlt
    push Not at hlt
    exact hxy₁ (hall x₁ y₁ hlt)

/-- Equivalence with the paper's infimum definition of `UD_X^R` (`Unique.tex`, lines 1624–1627). -/
theorem pseudoUltrametricDist_eq_sInf {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {R : Set ℝ} {hR : IsRangeSet R} (d e : ContinuousPseudoUltrametric X hR) :
    pseudoUltrametricDist d e =
      sInf { ε ∈ R | ∀ x y : X,
        (d.toFun x y).1 ≤ max (e.toFun x y).1 ε ∧
        (e.toFun x y).1 ≤ max (d.toFun x y).1 ε } := by
  let S_adm : Set ℝ := { ε ∈ R | ∀ x y : X,
    (d.toFun x y).1 ≤ max (e.toFun x y).1 ε ∧
    (e.toFun x y).1 ≤ max (d.toFun x y).1 ε }
  by_cases hde : d = e
  · subst hde
    rw [pseudoUltrametricDist_eq_zero_of_eq]
    have h0_mem : (0 : ℝ) ∈ S_adm :=
      ⟨hR.zero_mem, fun x y ↦ ⟨le_max_left _ _, le_max_left _ _⟩⟩
    exact (csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨0, h0_mem⟩
      (fun ε hε ↦ hR.nonneg hε.1) (fun w hw ↦ ⟨0, h0_mem, hw⟩)).symm
  · obtain ⟨⟨x₀, y₀, hxy₀, hr₀⟩, hmax⟩ := pseudoUltrametricDist_isGreatest hde
    set r := pseudoUltrametricDist d e
    have hr_mem : r ∈ R := by
      rw [← hr₀]
      rcases le_total (d.toFun x₀ y₀).1 (e.toFun x₀ y₀).1 with hle | hle
      · rw [max_eq_right hle]; exact (e.toFun x₀ y₀).2
      · rw [max_eq_left hle]; exact (d.toFun x₀ y₀).2
    have hr_adm : r ∈ S_adm := by
      refine ⟨hr_mem, fun x y ↦ ?_⟩
      by_cases hxy : d.toFun x y = e.toFun x y
      · rw [hxy]; exact ⟨le_max_left _ _, le_max_left _ _⟩
      · have hle : max (d.toFun x y).1 (e.toFun x y).1 ≤ r := hmax ⟨x, y, hxy, rfl⟩
        exact ⟨(le_max_left _ _).trans (hle.trans (le_max_right _ _)),
          (le_max_right _ _).trans (hle.trans (le_max_right _ _))⟩
    refine (csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨r, hr_adm⟩ ?_
      (fun w hw ↦ ⟨r, hr_adm, hw⟩)).symm
    intro ε hε
    obtain ⟨h1, h2⟩ := hε.2 x₀ y₀
    have hval_ne : (d.toFun x₀ y₀).1 ≠ (e.toFun x₀ y₀).1 := fun h ↦ hxy₀ (Subtype.ext h)
    rw [← hr₀]
    rcases lt_trichotomy (d.toFun x₀ y₀).1 (e.toFun x₀ y₀).1 with hlt | heq | hgt
    · rw [max_eq_right hlt.le]
      rcases le_max_iff.mp h2 with h | h
      · linarith
      · exact h
    · exact (hval_ne heq).elim
    · rw [max_eq_left hgt.le]
      rcases le_max_iff.mp h1 with h | h
      · linarith
      · exact h

/-- Metric space structure on `Cpu(X, R)` induced by `UD_X^R` when `X` is compact. -/
@[expose, instance_reducible]
noncomputable def metricSpaceContinuousPseudoUltrametric (X : Type*) [TopologicalSpace X]
    [CompactSpace X] {R : Set ℝ} (hR : IsRangeSet R) :
    MetricSpace (ContinuousPseudoUltrametric X hR) where
  dist := pseudoUltrametricDist
  dist_self := pseudoUltrametricDist_eq_zero_of_eq
  dist_comm := fun d e ↦ by
    have hset : pseudoUltrametricDiffSet d e = pseudoUltrametricDiffSet e d := by
      ext r
      simp only [pseudoUltrametricDiffSet, Set.mem_ofPred_eq, ne_comm, max_comm]
    simp [pseudoUltrametricDist, hset]
  dist_triangle := fun d₁ d₂ d₃ ↦ by
    by_cases h13 : d₁ = d₃
    · subst h13
      rw [pseudoUltrametricDist_eq_zero_of_eq]
      by_cases h12 : d₁ = d₂
      · subst h12; simp [pseudoUltrametricDist_eq_zero_of_eq]
      · obtain ⟨⟨a₁, b₁, _, hr₁⟩, _⟩ := pseudoUltrametricDist_isGreatest h12
        obtain ⟨⟨a₂, b₂, _, hr₂⟩, _⟩ := pseudoUltrametricDist_isGreatest (Ne.symm h12)
        refine add_nonneg ?_ ?_
        · rw [← hr₁]; exact (hR.nonneg (d₁.toFun a₁ b₁).2).trans (le_max_left _ _)
        · rw [← hr₂]; exact (hR.nonneg (d₂.toFun a₂ b₂).2).trans (le_max_left _ _)
    · obtain ⟨⟨x, y, hxy, hr_eq⟩, _⟩ := pseudoUltrametricDist_isGreatest h13
      have hne_or : d₁.toFun x y ≠ d₂.toFun x y ∨ d₂.toFun x y ≠ d₃.toFun x y := by
        by_contra h
        push Not at h
        exact hxy (h.1.trans h.2)
      have h12_nonneg : 0 ≤ pseudoUltrametricDist d₁ d₂ := by
        by_cases h : d₁ = d₂
        · rw [h, pseudoUltrametricDist_eq_zero_of_eq]
        · obtain ⟨⟨a, b, _, hr⟩, _⟩ := pseudoUltrametricDist_isGreatest h
          rw [← hr]; exact (hR.nonneg (d₁.toFun a b).2).trans (le_max_left _ _)
      have h23_nonneg : 0 ≤ pseudoUltrametricDist d₂ d₃ := by
        by_cases h : d₂ = d₃
        · rw [h, pseudoUltrametricDist_eq_zero_of_eq]
        · obtain ⟨⟨a, b, _, hr⟩, _⟩ := pseudoUltrametricDist_isGreatest h
          rw [← hr]; exact (hR.nonneg (d₂.toFun a b).2).trans (le_max_left _ _)
      rw [← hr_eq]
      rcases hne_or with h12 | h23
      · have hne12 : d₁ ≠ d₂ := fun h ↦ h12 (by rw [h])
        have hle := (pseudoUltrametricDist_isGreatest hne12).2 ⟨x, y, h12, rfl⟩
        have hle3 : (d₃.toFun x y).1 ≤ max (pseudoUltrametricDist d₁ d₂)
            (pseudoUltrametricDist d₂ d₃) := by
          by_cases h23' : d₂.toFun x y = d₃.toFun x y
          · rw [← h23']; exact le_max_of_le_left ((le_max_right _ _).trans hle)
          · have hne23 : d₂ ≠ d₃ := fun h ↦ h23' (by rw [h])
            have hle' := (pseudoUltrametricDist_isGreatest hne23).2 ⟨x, y, h23', rfl⟩
            exact le_max_of_le_right ((le_max_right _ _).trans hle')
        have hmax_le : max (d₁.toFun x y).1 (d₃.toFun x y).1 ≤
            max (pseudoUltrametricDist d₁ d₂) (pseudoUltrametricDist d₂ d₃) :=
          max_le (le_max_of_le_left ((le_max_left _ _).trans hle)) hle3
        exact hmax_le.trans (max_le_add_of_nonneg h12_nonneg h23_nonneg)
      · have hne23 : d₂ ≠ d₃ := fun h ↦ h23 (by rw [h])
        have hle := (pseudoUltrametricDist_isGreatest hne23).2 ⟨x, y, h23, rfl⟩
        have hle1 : (d₁.toFun x y).1 ≤ max (pseudoUltrametricDist d₁ d₂)
            (pseudoUltrametricDist d₂ d₃) := by
          by_cases h12' : d₁.toFun x y = d₂.toFun x y
          · rw [h12']; exact le_max_of_le_right ((le_max_left _ _).trans hle)
          · have hne12 : d₁ ≠ d₂ := fun h ↦ h12' (by rw [h])
            have hle' := (pseudoUltrametricDist_isGreatest hne12).2 ⟨x, y, h12', rfl⟩
            exact le_max_of_le_left ((le_max_left _ _).trans hle')
        have hmax_le : max (d₁.toFun x y).1 (d₃.toFun x y).1 ≤
            max (pseudoUltrametricDist d₁ d₂) (pseudoUltrametricDist d₂ d₃) :=
          max_le hle1 (le_max_of_le_right ((le_max_right _ _).trans hle))
        exact hmax_le.trans (max_le_add_of_nonneg h12_nonneg h23_nonneg)
  eq_of_dist_eq_zero := by
    intro d e h0
    by_contra hne
    obtain ⟨⟨x, y, hxy, hr_eq⟩, _⟩ := pseudoUltrametricDist_isGreatest hne
    rw [h0] at hr_eq
    have hval_ne : (d.toFun x y).1 ≠ (e.toFun x y).1 := fun h ↦ hxy (Subtype.ext h)
    rcases lt_trichotomy (d.toFun x y).1 (e.toFun x y).1 with hlt | heq | hgt
    · rw [max_eq_right hlt.le] at hr_eq
      linarith [hR.nonneg (d.toFun x y).2]
    · exact (hval_ne heq).elim
    · rw [max_eq_left hgt.le] at hr_eq
      linarith [hR.nonneg (e.toFun x y).2]

@[simp]
theorem metricSpaceContinuousPseudoUltrametric_dist (X : Type*) [TopologicalSpace X]
    [CompactSpace X] {R : Set ℝ} (hR : IsRangeSet R)
    (d e : ContinuousPseudoUltrametric X hR) :
    @dist (ContinuousPseudoUltrametric X hR)
      (metricSpaceContinuousPseudoUltrametric X hR).toDist d e =
      pseudoUltrametricDist d e := by
  unfold metricSpaceContinuousPseudoUltrametric; rfl

/-- `(Cpu(X, R), UD_X^R)` is an ultrametric space. -/
theorem isUltrametricDist_continuousPseudoUltrametric (X : Type*) [TopologicalSpace X]
    [CompactSpace X] {R : Set ℝ} (hR : IsRangeSet R) :
    @IsUltrametricDist (ContinuousPseudoUltrametric X hR)
      (metricSpaceContinuousPseudoUltrametric X hR).toDist := by
  let _ := metricSpaceContinuousPseudoUltrametric X hR
  refine ⟨fun d₁ d₂ d₃ ↦ ?_⟩
  by_cases h13 : d₁ = d₃
  · subst h13
    rw [dist_self]
    exact le_max_of_le_left dist_nonneg
  · obtain ⟨⟨x, y, hxy, hr_eq⟩, _⟩ := pseudoUltrametricDist_isGreatest h13
    change pseudoUltrametricDist d₁ d₃ ≤
      max (pseudoUltrametricDist d₁ d₂) (pseudoUltrametricDist d₂ d₃)
    rw [← hr_eq]
    have hne_or : d₁.toFun x y ≠ d₂.toFun x y ∨ d₂.toFun x y ≠ d₃.toFun x y := by
      by_contra h; push Not at h; exact hxy (h.1.trans h.2)
    rcases hne_or with h12 | h23
    · have hne12 : d₁ ≠ d₂ := fun h ↦ h12 (by rw [h])
      have hle := (pseudoUltrametricDist_isGreatest hne12).2 ⟨x, y, h12, rfl⟩
      have hle3 : (d₃.toFun x y).1 ≤ max (pseudoUltrametricDist d₁ d₂)
          (pseudoUltrametricDist d₂ d₃) := by
        by_cases h23' : d₂.toFun x y = d₃.toFun x y
        · rw [← h23']; exact le_max_of_le_left ((le_max_right _ _).trans hle)
        · have hne23 : d₂ ≠ d₃ := fun h ↦ h23' (by rw [h])
          have hle' := (pseudoUltrametricDist_isGreatest hne23).2 ⟨x, y, h23', rfl⟩
          exact le_max_of_le_right ((le_max_right _ _).trans hle')
      exact max_le (le_max_of_le_left ((le_max_left _ _).trans hle)) hle3
    · have hne23 : d₂ ≠ d₃ := fun h ↦ h23 (by rw [h])
      have hle := (pseudoUltrametricDist_isGreatest hne23).2 ⟨x, y, h23, rfl⟩
      have hle1 : (d₁.toFun x y).1 ≤ max (pseudoUltrametricDist d₁ d₂)
          (pseudoUltrametricDist d₂ d₃) := by
        by_cases h12' : d₁.toFun x y = d₂.toFun x y
        · rw [h12']; exact le_max_of_le_right ((le_max_left _ _).trans hle)
        · have hne12 : d₁ ≠ d₂ := fun h ↦ h12' (by rw [h])
          have hle' := (pseudoUltrametricDist_isGreatest hne12).2 ⟨x, y, h12', rfl⟩
          exact le_max_of_le_left ((le_max_left _ _).trans hle')
      exact max_le hle1 (le_max_of_le_right ((le_max_right _ _).trans hle))

/-- `(Cpu(X, R), UD_X^R)` is $R$-valued. -/
theorem isRValuedDist_continuousPseudoUltrametric (X : Type*) [TopologicalSpace X]
    [CompactSpace X] {R : Set ℝ} (hR : IsRangeSet R) :
    @IsRValuedDist R (ContinuousPseudoUltrametric X hR)
      (metricSpaceContinuousPseudoUltrametric X hR).toDist := by
  let _ := metricSpaceContinuousPseudoUltrametric X hR
  rw [isRValuedDist_iff]
  intro d e
  change pseudoUltrametricDist d e ∈ R
  by_cases hde : d = e
  · subst hde
    rw [pseudoUltrametricDist_eq_zero_of_eq]
    exact hR.zero_mem
  · obtain ⟨⟨x, y, _, hr_eq⟩, _⟩ := pseudoUltrametricDist_isGreatest hde
    rw [← hr_eq]
    rcases le_total (d.toFun x y).1 (e.toFun x y).1 with hle | hle
    · rw [max_eq_right hle]; exact (e.toFun x y).2
    · rw [max_eq_left hle]; exact (d.toFun x y).2

/-- A compact ultrametrizable topological space with at least one accumulation point. -/
@[expose]
def IsCompactUltrametrizableWithAccPt (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧
    (∃ (m : MetricSpace X),
      m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
        @IsUltrametricDist X m.toDist) ∧
    (∃ x₀ : X, AccPt x₀ (𝓝 x₀))

/-- The Cantor space `Γ = ℕ → Bool` is compact, ultrametrizable, and has an accumulation point
(`Unique.tex`, lines 1685–1692, 1843–1849). -/
theorem isCompactUltrametrizableWithAccPt_cantorSpace :
    IsCompactUltrametrizableWithAccPt CantorSpace := by
  classical
  let d : CantorSpace → CantorSpace → ℝ := fun x y ↦
    if h : x = y then 0 else (1 / 2 : ℝ) ^ Nat.find (Function.ne_iff.mp h)
  have hd_nonneg : ∀ x y : CantorSpace, 0 ≤ d x y := by
    intro x y
    dsimp [d]
    split_ifs with h
    · exact le_rfl
    · positivity
  have hd_self : ∀ x : CantorSpace, d x x = 0 := fun x ↦ by
    dsimp [d]
    exact dite_eq_left rfl
  have hd_comm : ∀ x y : CantorSpace, d x y = d y x := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : y ≠ x := Ne.symm hxy
      dsimp [d]
      rw [dite_eq_right hxy, dite_eq_right hyx]
      congr 1
      exact Nat.find_congr' ne_comm
  have hd_ultra : ∀ x y z : CantorSpace, d x z ≤ max (d x y) (d y z) := by
    intro x y z
    by_cases hxz : x = z
    · subst hxz
      rw [hd_self]
      exact le_max_of_le_left (hd_nonneg x y)
    · by_cases hxy : x = y
      · subst hxy
        exact le_max_right _ _
      · by_cases hyz : y = z
        · subst hyz
          exact le_max_left _ _
        · dsimp [d]
          rw [dite_eq_right hxz, dite_eq_right hxy, dite_eq_right hyz]
          have hmin :
              Nat.find (Function.ne_iff.mp hxy) ≤ Nat.find (Function.ne_iff.mp hxz) ∨
                Nat.find (Function.ne_iff.mp hyz) ≤ Nat.find (Function.ne_iff.mp hxz) := by
            by_contra hnot
            push Not at hnot
            have hx_eq : x (Nat.find (Function.ne_iff.mp hxz)) =
                y (Nat.find (Function.ne_iff.mp hxz)) :=
              Classical.not_not.mp (Nat.find_min (Function.ne_iff.mp hxy) hnot.1)
            have hy_eq : y (Nat.find (Function.ne_iff.mp hxz)) =
                z (Nat.find (Function.ne_iff.mp hxz)) :=
              Classical.not_not.mp (Nat.find_min (Function.ne_iff.mp hyz) hnot.2)
            exact Nat.find_spec (Function.ne_iff.mp hxz) (hx_eq.trans hy_eq)
          rcases hmin with hle | hle
          · exact le_max_of_le_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
          · exact le_max_of_le_right
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
  let m : MetricSpace CantorSpace :=
    { dist := d
      dist_self := hd_self
      dist_comm := hd_comm
      dist_triangle := fun x y z ↦
        (hd_ultra x y z).trans (max_le_add_of_nonneg (hd_nonneg x y) (hd_nonneg y z))
      eq_of_dist_eq_zero := fun {x y} h0 ↦ by
        by_contra hxy
        change d x y = 0 at h0
        dsimp [d] at h0
        rw [dite_eq_right hxy] at h0
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ Nat.find (Function.ne_iff.mp hxy) := by positivity
        linarith }
  refine ⟨inferInstance, ⟨m, ?_, ⟨hd_ultra⟩⟩, ⟨fun _ ↦ false, ?_⟩⟩
  · apply TopologicalSpace.ext
    ext U
    rw [@Metric.isOpen_iff CantorSpace m.toPseudoMetricSpace, isOpen_pi_iff]
    constructor
    · intro hU x hxU
      obtain ⟨ε, hε, hball⟩ := hU x hxU
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpow_lt : (1 / 2 : ℝ) ^ N < ε := by
        have h1 : (1 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have h2 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
          exact_mod_cast Nat.succ_le_of_lt N.lt_two_pow_self
        have h3 : (1 / 2 : ℝ) ^ N = 1 / (2 : ℝ) ^ N := by rw [one_div_pow]
        rw [h3, div_lt_iff₀ (by positivity)]
        nlinarith
      refine ⟨Finset.range N, fun i ↦ {x i}, fun i _ ↦ ⟨isOpen_discrete _, rfl⟩, fun y hy ↦ ?_⟩
      apply hball
      rw [@Metric.mem_ball CantorSpace m.toPseudoMetricSpace]
      change d y x < ε
      by_cases hyx : y = x
      · subst hyx; rw [hd_self]; exact hε
      · dsimp [d]
        rw [dite_eq_right hyx]
        have hle : N ≤ Nat.find (Function.ne_iff.mp hyx) := by
          by_contra hlt
          push Not at hlt
          have hy_eq : y (Nat.find (Function.ne_iff.mp hyx)) =
              x (Nat.find (Function.ne_iff.mp hyx)) :=
            hy (Nat.find (Function.ne_iff.mp hyx)) (Finset.mem_range.mpr hlt)
          exact Nat.find_spec (Function.ne_iff.mp hyx) hy_eq
        exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) hpow_lt
    · intro hU x hxU
      obtain ⟨I, u, hu, hsub⟩ := hU x hxU
      let N : ℕ := I.sup id + 1
      refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun y hy ↦ hsub fun i hi ↦ ?_⟩
      rw [@Metric.mem_ball CantorSpace m.toPseudoMetricSpace] at hy
      change d y x < (1 / 2 : ℝ) ^ N at hy
      have hyx_i : y i = x i := by
        by_contra hne_i
        have hyx : y ≠ x := fun h ↦ hne_i (congrFun h i)
        dsimp [d] at hy
        rw [dite_eq_right hyx] at hy
        have hfind_le : Nat.find (Function.ne_iff.mp hyx) ≤ i :=
          Nat.find_min' (Function.ne_iff.mp hyx) hne_i
        have hi_le : i ≤ N := Nat.le_succ_of_le (Finset.le_sup (f := id) hi)
        have hpow_le : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ Nat.find (Function.ne_iff.mp hyx) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (hfind_le.trans hi_le)
        linarith
      rw [hyx_i]
      exact (hu i hi).2
  · let x₀ : CantorSpace := fun _ ↦ false
    rw [AccPt, inf_of_le_left nhdsWithin_le_nhds]
    refine clusterPt_principal_iff.mpr fun U hU ↦ ?_
    obtain ⟨V, hVU, hV_open, hx₀V⟩ := mem_nhds_iff.mp hU
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hV_open x₀ hx₀V
    let y : CantorSpace := fun n ↦ if n = I.sup id + 1 then true else false
    refine ⟨y, hVU (hsub fun i hi ↦ ?_), fun hy ↦ ?_⟩
    · have hi_ne : i ≠ I.sup id + 1 := (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).ne
      dsimp [y]
      rw [ite_eq_right hi_ne]
      exact (hu i hi).2
    · have hval := congrFun hy (I.sup id + 1)
      dsimp [y, x₀] at hval
      rw [ite_eq_left rfl] at hval
      nomatch hval

/-- `(Cpu(X, R), UD_X^R)` is separable when `X` is compact ultrametrizable and `R` is countable
(`thm:univ4` (2), `[Ishiki2023const, Prop. 4.3]`). -/
theorem separableSpace_continuousPseudoUltrametric_of_countable
    (X : Type*) [TopologicalSpace X] (hX : IsCompactUltrametrizableWithAccPt X)
    {R : Set ℝ} (hR : IsRangeSet R) (hR_cnt : R.Countable) :
    @TopologicalSpace.SeparableSpace (ContinuousPseudoUltrametric X hR)
      (@metricSpaceContinuousPseudoUltrametric X
        ‹TopologicalSpace X› hX.1 R hR).toUniformSpace.toTopologicalSpace := by
  classical
  rcases hX with ⟨hX_comp, ⟨m, hm_top, hm_ultra⟩, ⟨x₀, _⟩⟩
  let instMX : MetricSpace X := m
  let instUX : IsUltrametricDist X := hm_ultra
  let instCntR : Countable R := hR_cnt.to_subtype
  let instCompX : @CompactSpace X m.toUniformSpace.toTopologicalSpace := hm_top ▸ hX_comp
  let instCpuM := @metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX_comp R hR
  have hpart : ∀ n : ℕ, ∃ (k : ℕ) (c : Fin k → X),
      ∀ x : X, ∃ i : Fin k, dist x (c i) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, _, ht_fin, hs⟩ := @_root_.finite_cover_balls_of_compact X m.toPseudoMetricSpace
      Set.univ (@isCompact_univ X m.toUniformSpace.toTopologicalSpace instCompX)
      (1 / ((n : ℝ) + 1)) hε
    let s := ht_fin.toFinset
    let k := s.card
    let eS : Fin k ≃ s := s.equivFin.symm
    let c : Fin k → X := fun i ↦ (eS i).1
    refine ⟨k, c, fun x ↦ ?_⟩
    obtain ⟨y, hy_t, hy_ball⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    refine ⟨eS.symm ⟨y, ht_fin.mem_toFinset.mpr hy_t⟩, ?_⟩
    simpa [c, Metric.mem_ball] using hy_ball
  choose k_of c_of hcov_of using hpart
  let Param := Σ (n : ℕ),
    { M : Fin (k_of n) → Fin (k_of n) → R //
      (∀ i, (M i i).1 = 0) ∧
      (∀ i j, M i j = M j i) ∧
      (∀ i j l, (M i l).1 ≤ max (M i j).1 (M j l).1) }
  let instCntParam : Countable Param := inferInstance
  let covSet : ∀ (n : ℕ) (x : X), Finset (Fin (k_of n)) := fun n x ↦
    Finset.univ.filter (fun i : Fin (k_of n) ↦ dist x (c_of n i) < 1 / ((n : ℝ) + 1))
  have hcov_ne : ∀ (n : ℕ) (x : X), (covSet n x).Nonempty := fun n x ↦
    ⟨(hcov_of n x).choose,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcov_of n x).choose_spec⟩⟩
  let idxOf : ∀ (n : ℕ) (x : X), Fin (k_of n) := fun n x ↦
    (covSet n x).min' (hcov_ne n x)
  have hidx_ball : ∀ (n : ℕ) (x : X),
      dist x (c_of n (idxOf n x)) < 1 / ((n : ℝ) + 1) := fun n x ↦
    (Finset.mem_filter.mp (Finset.min'_mem (covSet n x) (hcov_ne n x))).2
  have hball_clopen : ∀ (y : X) (r : ℝ),
      @IsClopen X m.toUniformSpace.toTopologicalSpace
        (@Metric.ball X m.toPseudoMetricSpace y r) := by
    intro y r
    refine ⟨?_, @Metric.isOpen_ball X m.toPseudoMetricSpace y r⟩
    rw [← @isOpen_compl_iff X _ m.toUniformSpace.toTopologicalSpace]
    by_cases hr : 0 < r
    · have heq : (@Metric.ball X m.toPseudoMetricSpace y r)ᶜ =
          ⋃ (z : X) (_ : r ≤ dist z y), @Metric.ball X m.toPseudoMetricSpace z r := by
        ext x
        simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt, Set.mem_iUnion, exists_prop]
        constructor
        · intro hxy
          exact ⟨x, hxy, by rw [dist_self]; exact hr⟩
        · rintro ⟨z, hzy, hxz⟩
          have hne : dist x z ≠ dist z y := (lt_of_lt_of_le hxz hzy).ne
          have hdist : dist x y = max (dist x z) (dist z y) :=
            IsUltrametricDist.dist_eq_max_of_dist_ne_dist x z y hne
          rw [hdist]
          exact le_max_of_le_right hzy
      rw [heq]
      refine @isOpen_iUnion X _ m.toUniformSpace.toTopologicalSpace _ fun z ↦
        @isOpen_iUnion X _ m.toUniformSpace.toTopologicalSpace _ fun _ ↦
          @Metric.isOpen_ball X m.toPseudoMetricSpace z r
    · have heq : (@Metric.ball X m.toPseudoMetricSpace y r)ᶜ = Set.univ := by
        ext x
        simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt, Set.mem_univ, iff_true]
        linarith [show (0 : ℝ) ≤ dist x y from dist_nonneg]
      rw [heq]
      exact @isOpen_univ X m.toUniformSpace.toTopologicalSpace
  have hidx_open : ∀ (n : ℕ) (i : Fin (k_of n)),
      @IsOpen X m.toUniformSpace.toTopologicalSpace { x : X | idxOf n x = i } := by
    intro n i
    have heq : { x : X | idxOf n x = i } =
        @Metric.ball X m.toPseudoMetricSpace (c_of n i) (1 / ((n : ℝ) + 1)) ∩
          ⋂ (j ∈ Finset.univ.filter (fun j : Fin (k_of n) ↦ j < i)),
            (@Metric.ball X m.toPseudoMetricSpace (c_of n j) (1 / ((n : ℝ) + 1)))ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_ball, Set.mem_iInter,
        Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff, not_lt]
      constructor
      · rintro rfl
        refine ⟨hidx_ball n x, fun j hj ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        have hj_mem : j ∈ covSet n x := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
        exact not_lt_of_ge (Finset.min'_le (covSet n x) j hj_mem) hj
      · rintro ⟨hi_ball, hmin⟩
        have hi_mem : i ∈ covSet n x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ball⟩
        apply le_antisymm (Finset.min'_le (covSet n x) i hi_mem)
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge (hmin (idxOf n x) hlt) (hidx_ball n x)
    rw [heq]
    refine @IsOpen.inter X m.toUniformSpace.toTopologicalSpace _ _
      (@Metric.isOpen_ball X m.toPseudoMetricSpace _ _) ?_
    refine @Set.Finite.isOpen_biInter X (Fin (k_of n)) m.toUniformSpace.toTopologicalSpace _ _
      (Finset.finite_toSet _) fun j _ ↦ ?_
    exact (@isOpen_compl_iff X _ m.toUniformSpace.toTopologicalSpace).mpr
      (hball_clopen (c_of n j) (1 / ((n : ℝ) + 1))).1
  let toCpu : Param → ContinuousPseudoUltrametric X hR := fun ⟨n, M, hself, hcomm, htri⟩ ↦
    { toFun := fun x y ↦ M (idxOf n x) (idxOf n y)
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro ⟨x₀, y₀⟩
        rw [← hm_top]
        have hopen_x : @IsOpen X m.toUniformSpace.toTopologicalSpace
            { x : X | idxOf n x = idxOf n x₀ } := hidx_open n (idxOf n x₀)
        have hopen_y : @IsOpen X m.toUniformSpace.toTopologicalSpace
            { y : X | idxOf n y = idxOf n y₀ } := hidx_open n (idxOf n y₀)
        have hprod_open : @IsOpen (X × X)
            (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
              m.toUniformSpace.toTopologicalSpace)
            ({ x : X | idxOf n x = idxOf n x₀ } ×ˢ { y : X | idxOf n y = idxOf n y₀ }) :=
          @IsOpen.prod X X m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace
            _ _ hopen_x hopen_y
        have hmem : (x₀, y₀) ∈ { x : X | idxOf n x = idxOf n x₀ } ×ˢ
            { y : X | idxOf n y = idxOf n y₀ } := ⟨rfl, rfl⟩
        exact @ContinuousAt.congr (X × X) R
          (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
            m.toUniformSpace.toTopologicalSpace)
          inferInstance
          (f := fun _ : X × X ↦ M (idxOf n x₀) (idxOf n y₀))
          (g := fun p : X × X ↦ M (idxOf n p.1) (idxOf n p.2))
          (x := (x₀, y₀))
          (@continuousAt_const (X × X) R
            (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
              m.toUniformSpace.toTopologicalSpace)
            inferInstance (x₀, y₀) (M (idxOf n x₀) (idxOf n y₀)))
          (@Filter.eventuallyEq_of_mem (X × X) R
            (@nhds (X × X) (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
              m.toUniformSpace.toTopologicalSpace) (x₀, y₀))
            _ _ _ (@IsOpen.mem_nhds (X × X)
              (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
                m.toUniformSpace.toTopologicalSpace) _ _ hprod_open hmem)
            fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
              change M (idxOf n x₀) (idxOf n y₀) = M (idxOf n x) (idxOf n y)
              rw [hx, hy])
      dist_self := fun x ↦ hself (idxOf n x)
      dist_comm := fun x y ↦ hcomm (idxOf n x) (idxOf n y)
      dist_triangle_max := fun x y z ↦ htri (idxOf n x) (idxOf n y) (idxOf n z) }
  refine ⟨Set.range toCpu, Set.countable_range toCpu, ?_⟩
  change @DenseRange (ContinuousPseudoUltrametric X hR)
    instCpuM.toUniformSpace.toTopologicalSpace Param toCpu
  rw [@Metric.denseRange_iff _ _ instCpuM.toPseudoMetricSpace]
  intro d ε hε
  have hcont_val : @Continuous (X × X) ℝ
      (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
        m.toUniformSpace.toTopologicalSpace) inferInstance
      (fun p : X × X ↦ (d.toFun p.1 p.2).1) := by
    have h1 : @Continuous (X × X) R
        (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace) inferInstance
        (fun p : X × X ↦ d.toFun p.1 p.2) := by
      rw [hm_top]; exact d.continuous_toFun
    exact @Continuous.comp (X × X) R ℝ
      (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
        m.toUniformSpace.toTopologicalSpace) inferInstance inferInstance
      _ _ continuous_subtype_val h1
  let instCompXX : @CompactSpace (X × X)
      (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
        m.toUniformSpace.toTopologicalSpace) :=
    @instCompactSpaceProd X X m.toUniformSpace.toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace instCompX instCompX
  let ImD : Set ℝ := Set.range (fun p : X × X ↦ (d.toFun p.1 p.2).1)
  have hIm_nonneg : ImD ⊆ Set.Ici 0 := by rintro _ ⟨p, rfl⟩; exact hR.nonneg (d.toFun p.1 p.2).2
  have hIm_ten : IsTenuous ImD := d.isTenuous_range
  have hhi_fin : (ImD ∩ Set.Ici (ε / 2)).Finite :=
    ((isTenuous_iff_isClosed_and_finite_inter_Ici hIm_nonneg).mp hIm_ten).2 (ε / 2) (by positivity)
  let F_hi : Finset ℝ := hhi_fin.toFinset
  let diffs : Finset ℝ :=
    ((F_hi ×ˢ F_hi).filter (fun q ↦ q.1 ≠ q.2)).image (fun q ↦ |q.1 - q.2|)
  have hdiffs_pos : ∀ z ∈ diffs, 0 < z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)
  let η : ℝ := if h : diffs.Nonempty then min (ε / 2) (diffs.min' h) else ε / 2
  have hη_pos : 0 < η := by
    dsimp [η]
    split_ifs with h
    · exact lt_min (by positivity) (hdiffs_pos _ (Finset.min'_mem diffs h))
    · positivity
  have hη_le_eps : η ≤ ε / 2 := by
    dsimp [η]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  obtain ⟨δ, hδ_pos, hδ⟩ := (@Metric.uniformContinuous_iff (X × X) ℝ
    (@Prod.pseudoMetricSpaceMax X X m.toPseudoMetricSpace m.toPseudoMetricSpace)
    Real.pseudoMetricSpace _).mp
    (@CompactSpace.uniformContinuous_of_continuous (X × X) ℝ
      (@Prod.pseudoMetricSpaceMax X X m.toPseudoMetricSpace m.toPseudoMetricSpace).toUniformSpace
      Real.pseudoMetricSpace.toUniformSpace
      instCompXX _ hcont_val) η hη_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_lt : 1 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    nlinarith
  let c := c_of n
  let M : Fin (k_of n) → Fin (k_of n) → R := fun i j ↦ d.toFun (c i) (c j)
  let p : Param := ⟨n, ⟨M, fun i ↦ d.dist_self (c i), fun i j ↦ d.dist_comm (c i) (c j),
    fun i j l ↦ d.dist_triangle_max (c i) (c j) (c l)⟩⟩
  refine ⟨p, ?_⟩
  rw [@dist_comm _ instCpuM.toPseudoMetricSpace]
  change pseudoUltrametricDist (toCpu p) d < ε
  by_cases heq : toCpu p = d
  · rw [heq, pseudoUltrametricDist_eq_zero_of_eq]; exact hε
  · obtain ⟨⟨x, y, hxy, hr_eq⟩, _⟩ := pseudoUltrametricDist_isGreatest heq
    rw [← hr_eq]
    have hx_dist : dist x (c (idxOf n x)) < δ := (hidx_ball n x).trans hn_lt
    have hy_dist : dist y (c (idxOf n y)) < δ := (hidx_ball n y).trans hn_lt
    have hprod_dist : @dist (X × X)
        (@Prod.pseudoMetricSpaceMax X X m.toPseudoMetricSpace m.toPseudoMetricSpace).toDist
        (x, y) (c (idxOf n x), c (idxOf n y)) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hx_dist hy_dist
    have hdiff_lt := hδ hprod_dist
    rw [Real.dist_eq] at hdiff_lt
    have hto_eq : ((toCpu p).toFun x y).1 = (d.toFun (c (idxOf n x)) (c (idxOf n y))).1 := rfl
    rw [hto_eq]
    by_contra hge
    push Not at hge
    have hval_ne : (d.toFun x y).1 ≠ (d.toFun (c (idxOf n x)) (c (idxOf n y))).1 := fun h ↦
      hxy (Subtype.ext (hto_eq.trans h.symm))
    have hboth_hi : ε / 2 ≤ (d.toFun x y).1 ∧
        ε / 2 ≤ (d.toFun (c (idxOf n x)) (c (idxOf n y))).1 := by
      rcases le_max_iff.mp hge with h1 | h2
      · refine ⟨by linarith [(abs_sub_lt_iff.mp hdiff_lt).2], by linarith⟩
      · refine ⟨by linarith, by linarith [(abs_sub_lt_iff.mp hdiff_lt).1]⟩
    have hm1 : (d.toFun x y).1 ∈ F_hi :=
      hhi_fin.mem_toFinset.mpr ⟨⟨(x, y), rfl⟩, hboth_hi.1⟩
    have hm2 : (d.toFun (c (idxOf n x)) (c (idxOf n y))).1 ∈ F_hi :=
      hhi_fin.mem_toFinset.mpr ⟨⟨(c (idxOf n x), c (idxOf n y)), rfl⟩, hboth_hi.2⟩
    have hmem_diffs : |(d.toFun x y).1 - (d.toFun (c (idxOf n x)) (c (idxOf n y))).1| ∈ diffs :=
      Finset.mem_image.mpr ⟨((d.toFun x y).1, (d.toFun (c (idxOf n x)) (c (idxOf n y))).1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩, hval_ne⟩, rfl⟩
    have hne_diffs : diffs.Nonempty := ⟨_, hmem_diffs⟩
    have hle_min : diffs.min' hne_diffs ≤
        |(d.toFun x y).1 - (d.toFun (c (idxOf n x)) (c (idxOf n y))).1| :=
      Finset.min'_le diffs _ hmem_diffs
    have hη_le_min : η ≤ diffs.min' hne_diffs := by
      dsimp [η]; rw [dite_eq_left hne_diffs]; exact min_le_right _ _
    linarith

/-- `(Cpu(X, R), UD_X^R)` is complete for every compact space `X` (`thm:univ4` (2),
`[Ishiki2023const, Thm. 4.2]`). -/
theorem completeSpace_continuousPseudoUltrametric
    (X : Type*) [TopologicalSpace X] [CompactSpace X] {R : Set ℝ} (hR : IsRangeSet R) :
    @CompleteSpace (ContinuousPseudoUltrametric X hR)
      (metricSpaceContinuousPseudoUltrametric X hR).toUniformSpace := by
  classical
  let instCpuM := metricSpaceContinuousPseudoUltrametric X hR
  refine @Metric.complete_of_cauchySeq_tendsto _ instCpuM.toPseudoMetricSpace fun u hu ↦ ?_
  have hpointwise : ∀ x y : X, ∃ r : R, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ((u n).toFun x y).1 ≤ max r.1 ε ∧ r.1 ≤ max ((u n).toFun x y).1 ε := by
    intro x y
    by_cases hzero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ((u n).toFun x y).1 ≤ ε
    · refine ⟨⟨0, hR.zero_mem⟩, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hzero ε hε
      exact ⟨N, fun n hn ↦ ⟨(hN n hn).trans (le_max_right _ _), le_max_of_le_right hε.le⟩⟩
    · push Not at hzero
      obtain ⟨ε₀, hε₀_pos, hfreq⟩ := hzero
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (ε₀ / 2) (by positivity)
      obtain ⟨N₁, hN₁_ge, hN₁_gt⟩ := hfreq N₀
      let r : R := (u N₁).toFun x y
      have hr_gt : ε₀ < r.1 := hN₁_gt
      refine ⟨r, fun ε hε ↦ ?_⟩
      let η : ℝ := min ε (ε₀ / 2)
      have hη_pos : 0 < η := lt_min hε (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu η hη_pos
      let N₁₂ := max N₁ N₂
      refine ⟨N₁₂, fun n hn ↦ ?_⟩
      have hdist_lt1 : pseudoUltrametricDist (u n) (u N₁₂) < η :=
        hN₂ n ((le_max_right N₁ N₂).trans hn) N₁₂ (le_max_right N₁ N₂)
      have hdist_lt2 : pseudoUltrametricDist (u N₁₂) (u N₁) < ε₀ / 2 :=
        hN₀ N₁₂ (hN₁_ge.trans (le_max_left N₁ N₂)) N₁ hN₁_ge
      have h12_eq : (u N₁₂).toFun x y = r := by
        by_contra hne
        have hne_u : u N₁₂ ≠ u N₁ := fun h ↦ hne (by rw [h])
        have hle := (pseudoUltrametricDist_isGreatest hne_u).2 ⟨x, y, hne, rfl⟩
        linarith [le_max_right ((u N₁₂).toFun x y).1 r.1]
      have heq_val : (u n).toFun x y = r := by
        rw [← h12_eq]
        by_contra hne
        have hne_u : u n ≠ u N₁₂ := fun h ↦ hne (by rw [h])
        have hle := (pseudoUltrametricDist_isGreatest hne_u).2 ⟨x, y, hne, rfl⟩
        have hη_le : η ≤ ε₀ / 2 := min_le_right _ _
        rw [h12_eq] at hle
        linarith [le_max_right ((u n).toFun x y).1 r.1]
      rw [heq_val]
      exact ⟨le_max_left _ _, le_max_left _ _⟩
  let f_fun : X → X → R := fun x y ↦ (hpointwise x y).choose
  have hf_spec : ∀ x y : X, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ((u n).toFun x y).1 ≤ max (f_fun x y).1 ε ∧ (f_fun x y).1 ≤ max ((u n).toFun x y).1 ε :=
    fun x y ↦ (hpointwise x y).choose_spec
  have hf_self : ∀ x : X, (f_fun x x).1 = 0 := by
    intro x
    apply le_antisymm _ (hR.nonneg (f_fun x x).2)
    by_contra hpos
    push Not at hpos
    obtain ⟨N, hN⟩ := hf_spec x x ((f_fun x x).1 / 2) (by positivity)
    have h1 := (hN N le_rfl).2
    rw [(u N).dist_self x, max_eq_right (by positivity)] at h1
    linarith
  have hf_comm : ∀ x y : X, f_fun x y = f_fun y x := by
    intro x y
    apply Subtype.ext
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      set ε := ((f_fun x y).1 - (f_fun y x).1) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨N₁, hN₁⟩ := hf_spec x y ε hε
      obtain ⟨N₂, hN₂⟩ := hf_spec y x ε hε
      let N := max N₁ N₂
      have h1 := (hN₁ N (le_max_left _ _)).2
      have h2 := (hN₂ N (le_max_right _ _)).1
      rw [(u N).dist_comm x y] at h1
      have hnonneg_y := hR.nonneg (f_fun y x).2
      rcases le_max_iff.mp h1 with h1a | h1b <;> rcases le_max_iff.mp h2 with h2a | h2b <;>
        dsimp [ε] at * <;> linarith
    · by_contra hgt
      push Not at hgt
      set ε := ((f_fun y x).1 - (f_fun x y).1) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨N₁, hN₁⟩ := hf_spec x y ε hε
      obtain ⟨N₂, hN₂⟩ := hf_spec y x ε hε
      let N := max N₁ N₂
      have h1 := (hN₁ N (le_max_left _ _)).1
      have h2 := (hN₂ N (le_max_right _ _)).2
      rw [(u N).dist_comm x y] at h1
      have hnonneg_x := hR.nonneg (f_fun x y).2
      rcases le_max_iff.mp h1 with h1a | h1b <;> rcases le_max_iff.mp h2 with h2a | h2b <;>
        dsimp [ε] at * <;> linarith
  have hf_tri : ∀ x y z : X, (f_fun x z).1 ≤ max (f_fun x y).1 (f_fun y z).1 := by
    intro x y z
    by_contra hgt
    push Not at hgt
    set m := max (f_fun x y).1 (f_fun y z).1
    set ε := ((f_fun x z).1 - m) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N₁, hN₁⟩ := hf_spec x z ε hε
    obtain ⟨N₂, hN₂⟩ := hf_spec x y ε hε
    obtain ⟨N₃, hN₃⟩ := hf_spec y z ε hε
    let N := max N₁ (max N₂ N₃)
    have h1 := (hN₁ N (le_max_left _ _)).2
    have h2 := (hN₂ N ((le_max_left _ _).trans (le_max_right _ _))).1
    have h3 := (hN₃ N ((le_max_right _ _).trans (le_max_right _ _))).1
    have htri := (u N).dist_triangle_max x y z
    have hxy_le : (f_fun x y).1 ≤ m := le_max_left _ _
    have hyz_le : (f_fun y z).1 ≤ m := le_max_right _ _
    have hm_nonneg : 0 ≤ m := (hR.nonneg (f_fun x y).2).trans hxy_le
    rcases le_max_iff.mp h1 with h1a | h1b
    · rcases le_max_iff.mp htri with ha | hb
      · rcases le_max_iff.mp h2 with h2a | h2b <;> dsimp [ε] at * <;> linarith
      · rcases le_max_iff.mp h3 with h3a | h3b <;> dsimp [ε] at * <;> linarith
    · dsimp [ε] at h1b; linarith
  have hf_cont : Continuous (fun p : X × X ↦ f_fun p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [ContinuousAt, _root_.tendsto_nhds]
    intro U hU hp₀U
    obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp hU (f_fun p₀.1 p₀.2) hp₀U
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hf_spec p₀.1 p₀.2 (ε / 4) (by positivity)
    let N := max N₁ N₂
    have hopen_uN : IsOpen
        { p : X × X | dist ((u N).toFun p.1 p.2) ((u N).toFun p₀.1 p₀.2) < ε / 4 } :=
      isOpen_lt ((u N).continuous_toFun.dist continuous_const) continuous_const
    have hp₀_mem : p₀ ∈
        { p : X × X | dist ((u N).toFun p.1 p.2) ((u N).toFun p₀.1 p₀.2) < ε / 4 } := by
      simp [dist_self, show (0 : ℝ) < ε / 4 by positivity]
    refine Filter.mem_of_superset (hopen_uN.mem_nhds hp₀_mem) fun p hp ↦ ?_
    apply hε_ball
    change dist (f_fun p.1 p.2) (f_fun p₀.1 p₀.2) < ε
    obtain ⟨M, hM⟩ := hf_spec p.1 p.2 (ε / 4) (by positivity)
    let K := max N M
    have hfp_le : dist (f_fun p.1 p.2) ((u K).toFun p.1 p.2) ≤ ε / 4 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      obtain ⟨ha, hb⟩ := hM K (le_max_right _ _)
      have hn1 := hR.nonneg (f_fun p.1 p.2).2
      have hn2 := hR.nonneg ((u K).toFun p.1 p.2).2
      constructor
      · rcases le_max_iff.mp ha with h | h <;> linarith
      · rcases le_max_iff.mp hb with h | h <;> linarith
    have huKp_le : dist ((u K).toFun p.1 p.2) ((u N).toFun p.1 p.2) ≤ ε / 4 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      by_cases heq : u K = u N
      · rw [heq, sub_self, abs_zero]; positivity
      · by_cases heqp : (u K).toFun p.1 p.2 = (u N).toFun p.1 p.2
        · rw [heqp, sub_self, abs_zero]; positivity
        · have hd : pseudoUltrametricDist (u K) (u N) < ε / 4 :=
            hN₁ K ((le_max_left N₁ N₂).trans (le_max_left _ _)) N (le_max_left N₁ N₂)
          have hle := (pseudoUltrametricDist_isGreatest heq).2 ⟨p.1, p.2, heqp, rfl⟩
          rw [abs_le]
          constructor
          · linarith [hR.nonneg ((u K).toFun p.1 p.2).2,
              le_max_right ((u K).toFun p.1 p.2).1 ((u N).toFun p.1 p.2).1]
          · linarith [hR.nonneg ((u N).toFun p.1 p.2).2,
              le_max_left ((u K).toFun p.1 p.2).1 ((u N).toFun p.1 p.2).1]
    have huNp₀_le : dist ((u N).toFun p₀.1 p₀.2) (f_fun p₀.1 p₀.2) ≤ ε / 4 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      obtain ⟨ha, hb⟩ := hN₂ N (le_max_right _ _)
      have hn1 := hR.nonneg (f_fun p₀.1 p₀.2).2
      have hn2 := hR.nonneg ((u N).toFun p₀.1 p₀.2).2
      constructor
      · rcases le_max_iff.mp hb with h | h <;> linarith
      · rcases le_max_iff.mp ha with h | h <;> linarith
    have htri1 := dist_triangle (f_fun p.1 p.2) ((u K).toFun p.1 p.2) (f_fun p₀.1 p₀.2)
    have htri2 := dist_triangle ((u K).toFun p.1 p.2) ((u N).toFun p.1 p.2) (f_fun p₀.1 p₀.2)
    have htri3 := dist_triangle ((u N).toFun p.1 p.2) ((u N).toFun p₀.1 p₀.2) (f_fun p₀.1 p₀.2)
    have hp_lt : dist ((u N).toFun p.1 p.2) ((u N).toFun p₀.1 p₀.2) < ε / 4 := hp
    linarith
  let f : ContinuousPseudoUltrametric X hR := ⟨f_fun, hf_cont, hf_self, hf_comm, hf_tri⟩
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  change pseudoUltrametricDist (u n) f < ε
  by_cases huf : u n = f
  · rw [huf, pseudoUltrametricDist_eq_zero_of_eq]; exact hε
  · obtain ⟨⟨x, y, hxy_ne, hr_eq⟩, _⟩ := pseudoUltrametricDist_isGreatest huf
    rw [← hr_eq]
    obtain ⟨M, hM⟩ := hf_spec x y (ε / 2) (by positivity)
    let K := max n M
    have hdist_nK : pseudoUltrametricDist (u n) (u K) ≤ ε / 2 :=
      (hN n hn K (hn.trans (le_max_left n M))).le
    have h1 : ((u n).toFun x y).1 ≤ max ((u K).toFun x y).1 (ε / 2) := by
      by_cases heq : u n = u K
      · rw [heq]; exact le_max_left _ _
      · by_cases heqp : (u n).toFun x y = (u K).toFun x y
        · rw [heqp]; exact le_max_left _ _
        · have hle := (pseudoUltrametricDist_isGreatest heq).2 ⟨x, y, heqp, rfl⟩
          exact (le_max_left _ _).trans (le_max_of_le_right (hle.trans hdist_nK))
    have h2 : ((u K).toFun x y).1 ≤ max ((u n).toFun x y).1 (ε / 2) := by
      by_cases heq : u n = u K
      · rw [heq]; exact le_max_left _ _
      · by_cases heqp : (u n).toFun x y = (u K).toFun x y
        · rw [heqp]; exact le_max_left _ _
        · have hle := (pseudoUltrametricDist_isGreatest heq).2 ⟨x, y, heqp, rfl⟩
          exact (le_max_right _ _).trans (le_max_of_le_right (hle.trans hdist_nK))
    obtain ⟨h3, h4⟩ := hM K (le_max_right _ _)
    have hfp_bound : (f.toFun x y).1 ≤ max ((u n).toFun x y).1 (ε / 2) := by
      change (f_fun x y).1 ≤ _
      rcases le_max_iff.mp h4 with h | h
      · exact h.trans h2
      · exact le_max_of_le_right h
    have hunp_bound : ((u n).toFun x y).1 ≤ max (f.toFun x y).1 (ε / 2) := by
      change _ ≤ max (f_fun x y).1 (ε / 2)
      rcases le_max_iff.mp h1 with h | h
      · rcases le_max_iff.mp h3 with h' | h'
        · exact (h.trans h').trans (le_max_left _ _)
        · exact le_max_of_le_right (h.trans h')
      · exact le_max_of_le_right h
    have hx_val_ne : (f_fun x y).1 ≠ ((u n).toFun x y).1 := fun h ↦ hxy_ne (Subtype.ext h.symm)
    rcases lt_trichotomy ((u n).toFun x y).1 (f_fun x y).1 with hlt | heq | hgt
    · rw [max_eq_right hlt.le]
      rcases le_max_iff.mp hfp_bound with h | h <;> linarith
    · exact (hx_val_ne heq.symm).elim
    · rw [max_eq_left hgt.le]
      rcases le_max_iff.mp hunp_bound with h | h <;> linarith

end Papers.arxiv_2302_00306
