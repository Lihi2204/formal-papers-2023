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

public import Papers.arxiv_2302_00306.UltrametricSpaceInjective

public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# The Gromov–Hausdorff $R$-ultrametric space $(\mathcal{U}_R, \mathrm{NA})$ (Section 4, Example (3))

This module formalizes the Gromov–Hausdorff $R$-ultrametric space `(U_R, NA)` of isometry classes
of nonempty compact $R$-ultrametric spaces from Section 4 of Yoshito Ishiki, *Uniqueness and
homogeneity of non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306`),
together with its closed-ball quotient characterization (`[MR4282005]`, `[MR4462868, Thm. 5.1]`).

## Main declarations

* `BallQuotient`: the `r`-closed-ball quotient `X / ~_r` (`dist x y ≤ r`) of an ultrametric space.
* `UltrametricGHSpace`, `toUltrametricGHSpace`: the space `U_R` of isometry classes of nonempty
  compact $R$-ultrametric spaces inside `GromovHausdorff.GHSpace`.
* `naGromovHausdorffDist`: the non-Archimedean Gromov–Hausdorff distance `NA` on `U_R`.
* `naGromovHausdorffDist_le_iff_ballQuotient_iso`: `NA(X, Y) ≤ r` iff `X / ~_r ≃ᵢ Y / ~_r` for
  `r ∈ R`.
* `naGromovHausdorffDist_eq_iff`: characterization of `r = NA(X, Y)` (`[MR4462868, Thm. 5.1]`).
* `metricSpaceUltrametricGHSpace`, `isUltrametricDist_ultrametricGHSpace`,
  `isRValuedDist_ultrametricGHSpace`: `(U_R, NA)` is an $R$-ultrametric space.

## Source correspondence

* Section 4 (`Unique.tex`, lines 1633–1650): `UltrametricGHSpace`, `naGromovHausdorffDist`.
* Theorem `thm:petaloidexam` (3) (`Unique.tex`, lines 1793–1805): `naGromovHausdorffDist_eq_iff`
  (`[MR4462868, Thm. 5.1]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

/-- The equivalence relation `dist x y ≤ r` on an ultrametric space `X` for `0 ≤ r`. -/
def ballSetoid (X : Type*) [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r) :
    Setoid X where
  r x y := dist x y ≤ r
  iseqv :=
    { refl := fun x ↦ by rw [dist_self]; exact hr
      symm := fun h ↦ by rwa [dist_comm]
      trans := fun hxy hyz ↦ (dist_triangle_max _ _ _).trans (max_le hxy hyz) }

/-- The quotient `X / ~_r` of an ultrametric space `X` by the relation `dist x y ≤ r` (`0 ≤ r`). -/
def BallQuotient (X : Type*) [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r) :
    Type _ :=
  Quotient (ballSetoid X hr)

namespace BallQuotient

/-- Canonical projection `X → BallQuotient X hr`. -/
def mk {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r) (x : X) :
    BallQuotient X hr :=
  ⟦x⟧

/-- Lift a function respecting `dist x y ≤ r` to `BallQuotient X hr`. -/
def lift {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r)
    {α : Sort*} (f : X → α) (h : ∀ x y : X, dist x y ≤ r → f x = f y) :
    BallQuotient X hr → α :=
  Quotient.lift f h

@[simp]
theorem lift_mk {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r)
    {α : Sort*} (f : X → α) (h : ∀ x y : X, dist x y ≤ r → f x = f y) (x : X) :
    lift hr f h (mk hr x) = f x := by
  rfl

theorem sound {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r)
    {x y : X} (h : dist x y ≤ r) : mk hr x = mk hr y :=
  Quotient.sound h

theorem exact {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r)
    {x y : X} (h : mk hr x = mk hr y) : dist x y ≤ r :=
  Quotient.exact h

@[elab_as_elim]
theorem ind {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r)
    {motive : BallQuotient X hr → Prop} (h : ∀ x : X, motive (mk hr x)) (q : BallQuotient X hr) :
    motive q :=
  Quotient.ind h q

theorem exists_rep {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r)
    (q : BallQuotient X hr) : ∃ x : X, mk hr x = q :=
  Quotient.exists_rep q

/-- Distance on `BallQuotient X hr`: `0` on equal classes and `dist x y` otherwise. -/
noncomputable def distFn {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 ≤ r) : BallQuotient X hr → BallQuotient X hr → ℝ :=
  Quotient.lift₂ (fun x y ↦ if dist x y ≤ r then 0 else dist x y) (by
    intro x₁ y₁ x₂ y₂ hx hy
    change dist x₁ x₂ ≤ r at hx
    change dist y₁ y₂ ≤ r at hy
    by_cases h1 : dist x₁ y₁ ≤ r
    · have h2 : dist x₂ y₂ ≤ r := by
        have htri1 := (dist_triangle_max x₂ x₁ y₂).trans (max_le (by rwa [dist_comm])
          ((dist_triangle_max x₁ y₁ y₂).trans (max_le h1 hy)))
        exact htri1
      simp [h1, h2]
    · push Not at h1
      have hne1 : dist x₂ x₁ ≠ dist x₁ y₁ := by
        rw [dist_comm]
        exact (lt_of_le_of_lt hx h1).ne
      have hd1 : dist x₂ y₁ = dist x₁ y₁ := by
        rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist x₂ x₁ y₁ hne1, dist_comm x₂ x₁,
          max_eq_right (le_of_lt (lt_of_le_of_lt hx h1))]
      have hne2 : dist x₂ y₁ ≠ dist y₁ y₂ := by
        rw [hd1]
        exact (lt_of_le_of_lt hy h1).ne'
      have hd2 : dist x₂ y₂ = dist x₁ y₁ := by
        rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist x₂ y₁ y₂ hne2, hd1,
          max_eq_left (le_of_lt (lt_of_le_of_lt hy h1))]
      have h2 : ¬ dist x₂ y₂ ≤ r := by rw [hd2]; exact not_le.mpr h1
      simp [not_le.mpr h1, hd2])

/-- Metric space structure on `BallQuotient X hr`. -/
noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 ≤ r) : MetricSpace (BallQuotient X hr) where
  dist := distFn hr
  dist_self := by
    rintro ⟨x⟩
    change (if dist x x ≤ r then 0 else dist x x) = 0
    simp [hr]
  dist_comm := by
    rintro ⟨x⟩ ⟨y⟩
    change (if dist x y ≤ r then 0 else dist x y) = (if dist y x ≤ r then 0 else dist y x)
    simp only [dist_comm]
  dist_triangle := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    change (if dist x z ≤ r then 0 else dist x z) ≤
      (if dist x y ≤ r then 0 else dist x y) + (if dist y z ≤ r then 0 else dist y z)
    by_cases hxz : dist x z ≤ r <;> by_cases hxy : dist x y ≤ r <;> by_cases hyz : dist y z ≤ r
    · simp [hxz, hxy, hyz]
    · simp only [hxz, hxy, hyz, ↓reduceIte, zero_add]
      exact dist_nonneg
    · simp only [hxz, hxy, hyz, ↓reduceIte, add_zero]
      exact dist_nonneg
    · simp only [hxz, hxy, hyz, ↓reduceIte]
      exact add_nonneg dist_nonneg dist_nonneg
    · exfalso; exact hxz ((dist_triangle_max x y z).trans (max_le hxy hyz))
    · simp only [hxz, hxy, hyz, ↓reduceIte, zero_add]
      have := (dist_triangle_max x y z).trans (max_le_max hxy (le_rfl : dist y z ≤ dist y z))
      rcases max_cases r (dist y z) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    · simp only [hxz, hxy, hyz, ↓reduceIte, add_zero]
      have := (dist_triangle_max x y z).trans (max_le_max (le_rfl : dist x y ≤ dist x y) hyz)
      rcases max_cases (dist x y) r with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    · simp only [hxz, hxy, hyz, ↓reduceIte]
      exact dist_triangle x y z
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h0
    change (if dist x y ≤ r then 0 else dist x y) = 0 at h0
    split_ifs at h0 with hle
    · exact Quotient.sound hle
    · exact False.elim (hle (by rw [h0]; exact hr))

attribute [instance] instMetricSpace

/-- `BallQuotient X hr` is an ultrametric space. -/
instance instIsUltrametricDist {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 ≤ r) : IsUltrametricDist (BallQuotient X hr) where
  dist_triangle_max := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    change (if dist x z ≤ r then 0 else dist x z) ≤
      max (if dist x y ≤ r then 0 else dist x y) (if dist y z ≤ r then 0 else dist y z)
    by_cases hxz : dist x z ≤ r <;> by_cases hxy : dist x y ≤ r <;> by_cases hyz : dist y z ≤ r
    · simp [hxz, hxy, hyz]
    · simp only [hxz, hxy, hyz, ↓reduceIte]
      exact le_max_of_le_right dist_nonneg
    · simp only [hxz, hxy, hyz, ↓reduceIte]
      exact le_max_of_le_left dist_nonneg
    · simp only [hxz, hxy, hyz, ↓reduceIte]
      exact le_max_of_le_left dist_nonneg
    · exfalso; exact hxz ((dist_triangle_max x y z).trans (max_le hxy hyz))
    · simp only [hxz, hxy, hyz, ↓reduceIte]
      have hle : dist x z ≤ dist y z := by
        have := (dist_triangle_max x y z).trans (max_le_max hxy (le_rfl : dist y z ≤ dist y z))
        rcases max_cases r (dist y z) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      exact le_max_of_le_right hle
    · simp only [hxz, hxy, hyz, ↓reduceIte]
      have hle : dist x z ≤ dist x y := by
        have := (dist_triangle_max x y z).trans (max_le_max (le_rfl : dist x y ≤ dist x y) hyz)
        rcases max_cases (dist x y) r with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      exact le_max_of_le_left hle
    · simp only [hxz, hxy, hyz, ↓reduceIte]
      exact dist_triangle_max x y z

lemma isRValuedDist {R : Set ℝ} (hR : IsRangeSet R) {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] (hXR : IsRValuedDist R X) {r : ℝ} (hr : 0 ≤ r) :
    IsRValuedDist R (BallQuotient X hr) := by
  rw [isRValuedDist_iff]
  rintro ⟨x⟩ ⟨y⟩
  change (if dist x y ≤ r then 0 else dist x y) ∈ R
  split_ifs
  · exact hR.zero_mem
  · exact isRValuedDist_iff.mp hXR x y

lemma dist_gt_of_ne {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r)
    {a b : BallQuotient X hr} (hne : a ≠ b) : r < dist a b := by
  rcases a with ⟨x⟩; rcases b with ⟨y⟩
  change r < (if dist x y ≤ r then 0 else dist x y)
  have hnot : ¬ dist x y ≤ r := fun h ↦ hne (Quotient.sound h)
  rw [ite_eq_right hnot]
  exact lt_of_not_ge hnot

instance instNonempty {X : Type*} [MetricSpace X] [IsUltrametricDist X] [Nonempty X]
    {r : ℝ} (hr : 0 ≤ r) : Nonempty (BallQuotient X hr) :=
  ⟨⟦Classical.arbitrary X⟧⟩

theorem finite_of_pos {X : Type*} [MetricSpace X] [IsUltrametricDist X] [CompactSpace X]
    {r : ℝ} (hr : 0 < r) : Finite (BallQuotient X hr.le) := by
  classical
  obtain ⟨s, -, hs_fin, hs⟩ :=
    _root_.finite_cover_balls_of_compact (isCompact_univ : IsCompact (Set.univ : Set X)) hr
  have hsurj : Function.Surjective (fun x : s ↦ (⟦x.1⟧ : BallQuotient X hr.le)) := by
    rintro ⟨x⟩
    obtain ⟨y, hy_s, hy_ball⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    refine ⟨⟨y, hy_s⟩, Quotient.sound ?_⟩
    exact (Metric.mem_ball'.mp hy_ball).le
  have : Finite s := hs_fin.to_subtype
  exact Finite.of_surjective _ hsurj

/-- Canonical isometric equivalence `BallQuotient X 0 ≃ᵢ X`. -/
noncomputable def equivZero (X : Type*) [MetricSpace X] [IsUltrametricDist X] :
    BallQuotient X le_rfl ≃ᵢ X where
  toFun := Quotient.lift id fun x y (h : dist x y ≤ 0) ↦
    dist_eq_zero.mp (le_antisymm h dist_nonneg)
  invFun := fun x ↦ ⟦x⟧
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := fun _ ↦ rfl
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩
    change dist x y = (if dist x y ≤ 0 then 0 else dist x y)
    split_ifs with h
    · exact le_antisymm h dist_nonneg
    · rfl

@[simp]
theorem dist_mk {X : Type*} [MetricSpace X] [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r)
    (x y : X) :
    dist (mk hr x) (mk hr y) = if dist x y ≤ r then 0 else dist x y := by
  rfl

/-- Transfer `BallQuotient` along an `IsometryEquiv`. -/
noncomputable def congr {X Y : Type*} [MetricSpace X] [IsUltrametricDist X]
    [MetricSpace Y] [IsUltrametricDist Y] (e : X ≃ᵢ Y) {r : ℝ} (hr : 0 ≤ r) :
    BallQuotient X hr ≃ᵢ BallQuotient Y hr where
  toFun := Quotient.lift (fun x ↦ ⟦e x⟧) fun x₁ x₂ h ↦
    Quotient.sound (by change dist (e x₁) (e x₂) ≤ r; rwa [e.dist_eq])
  invFun := Quotient.lift (fun y ↦ ⟦e.symm y⟧) fun y₁ y₂ h ↦
    Quotient.sound (by change dist (e.symm y₁) (e.symm y₂) ≤ r; rwa [e.symm.dist_eq])
  left_inv := by rintro ⟨x⟩; exact Quotient.sound (by simp)
  right_inv := by rintro ⟨y⟩; exact Quotient.sound (by simp)
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩
    change (if dist (e x) (e y) ≤ r then 0 else dist (e x) (e y)) =
      (if dist x y ≤ r then 0 else dist x y)
    simp only [e.dist_eq]

@[simp]
theorem congr_mk {X Y : Type*} [MetricSpace X] [IsUltrametricDist X]
    [MetricSpace Y] [IsUltrametricDist Y] (e : X ≃ᵢ Y) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    congr e hr (mk hr x) = mk hr (e x) := by
  rfl

/-- When `(Im(X) ∩ Set.Ioc r s) = ∅`, `BallQuotient X hr ≃ᵢ BallQuotient X hs`. -/
noncomputable def congrOfNoDistBetween {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s)
    (hno : ∀ x y : X, dist x y ≤ s → dist x y ≤ r) :
    BallQuotient X hr ≃ᵢ BallQuotient X hs where
  toFun := Quotient.lift (fun x ↦ ⟦x⟧) fun x y h ↦ Quotient.sound (h.trans hrs)
  invFun := Quotient.lift (fun x ↦ ⟦x⟧) fun x y h ↦ Quotient.sound (hno x y h)
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by rintro ⟨x⟩; rfl
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩
    change (if dist x y ≤ s then 0 else dist x y) = (if dist x y ≤ r then 0 else dist x y)
    by_cases h1 : dist x y ≤ r
    · rw [ite_eq_left (h1.trans hrs), ite_eq_left h1]
    · rw [ite_eq_right (fun h ↦ h1 (hno x y h)), ite_eq_right h1]

end BallQuotient

/-- Compact ultrametric spaces have tenuous distance sets. -/
theorem isTenuous_range_dist_of_compact {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    [CompactSpace X] :
    IsTenuous (Set.range (fun p : X × X ↦ dist p.1 p.2)) := by
  classical
  have hcomp : IsCompact (Set.range (fun p : X × X ↦ dist p.1 p.2)) :=
    isCompact_range continuous_dist
  have hnonneg : Set.range (fun p : X × X ↦ dist p.1 p.2) ⊆ Set.Ici 0 := by
    rintro _ ⟨p, rfl⟩; exact dist_nonneg
  refine (isTenuous_iff_isClosed_and_finite_inter_Ici hnonneg).mpr ⟨hcomp.isClosed, ?_⟩
  intro ε hε
  obtain ⟨s_set, -, hs_fin, hs⟩ :=
    _root_.finite_cover_balls_of_compact (isCompact_univ : IsCompact (Set.univ : Set X)) hε
  let s := hs_fin.toFinset
  refine ((s ×ˢ s).image (fun p : X × X ↦ dist p.1 p.2)).finite_toSet.subset ?_
  rintro _ ⟨⟨⟨x, y⟩, rfl⟩, hge⟩
  change ε ≤ dist x y at hge
  obtain ⟨xi, hxi_s, hxi_ball⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  obtain ⟨yj, hyj_s, hyj_ball⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  have h1 : dist xi y = dist x y := by
    have hne : dist xi x ≠ dist x y := (lt_of_lt_of_le (Metric.mem_ball'.mp hxi_ball) hge).ne
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist xi x y hne,
      max_eq_right (le_of_lt (lt_of_lt_of_le (Metric.mem_ball'.mp hxi_ball) hge))]
  have h2 : dist xi yj = dist x y := by
    have hne : dist xi y ≠ dist y yj := by
      rw [h1]; exact (lt_of_lt_of_le (Metric.mem_ball.mp hyj_ball) hge).ne'
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist xi y yj hne, h1,
      max_eq_left (le_of_lt (lt_of_lt_of_le (Metric.mem_ball.mp hyj_ball) hge))]
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨(xi, yj),
      Finset.mem_product.mpr ⟨hs_fin.mem_toFinset.mpr hxi_s, hs_fin.mem_toFinset.mpr hyj_s⟩, h2⟩)

/-- **Section 4 (`Unique.tex`, lines 1633–1636)**:
The Gromov–Hausdorff $R$-ultrametric space `U_R` of isometry classes of nonempty compact
$R$-ultrametric spaces, realized as a subset of `GromovHausdorff.GHSpace`. -/
@[expose]
def UltrametricGHSpace (R : Set ℝ) : Set GromovHausdorff.GHSpace :=
  { p : GromovHausdorff.GHSpace | IsUltrametricDist p.Rep ∧ IsRValuedDist R p.Rep }

instance instIsUltrametricDistRep {R : Set ℝ} (p : UltrametricGHSpace R) :
    IsUltrametricDist p.1.Rep :=
  p.2.1

/-- Embed any nonempty compact $R$-ultrametric space into `UltrametricGHSpace R`. -/
@[expose]
noncomputable def toUltrametricGHSpace {R : Set ℝ} (X : Type*) [MetricSpace X]
    [CompactSpace X] [Nonempty X] [IsUltrametricDist X] (hXR : IsRValuedDist R X) :
    UltrametricGHSpace R :=
  ⟨GromovHausdorff.toGHSpace X, by
    have heq : GromovHausdorff.toGHSpace (GromovHausdorff.toGHSpace X).Rep =
        GromovHausdorff.toGHSpace X :=
      GromovHausdorff.GHSpace.toGHSpace_rep _
    obtain ⟨e⟩ := GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp heq
    refine ⟨⟨fun a b c ↦ ?_⟩, isRValuedDist_iff.mpr fun a b ↦ ?_⟩
    · rw [← e.dist_eq a c, ← e.dist_eq a b, ← e.dist_eq b c]
      exact dist_triangle_max (e a) (e b) (e c)
    · rw [← e.dist_eq a b]
      exact isRValuedDist_iff.mp hXR (e a) (e b)⟩

theorem toUltrametricGHSpace_eq_iff {R : Set ℝ}
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] [IsUltrametricDist X]
    (hXR : IsRValuedDist R X)
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [IsUltrametricDist Y]
    (hYR : IsRValuedDist R Y) :
    toUltrametricGHSpace X hXR = toUltrametricGHSpace Y hYR ↔ Nonempty (X ≃ᵢ Y) := by
  simp only [toUltrametricGHSpace, Subtype.mk.injEq]
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv

/-- The set of Hausdorff distances between isometric embeddings of `p.1.Rep` and `q.1.Rep` into
$R$-valued ultrametric spaces `(Z, h)`. -/
def naCouplingDists (R : Set ℝ) (p q : UltrametricGHSpace R) : Set ℝ :=
  { ε : ℝ | ∃ (Z : Type) (_ : MetricSpace Z) (_ : IsUltrametricDist Z) (_ : IsRValuedDist R Z)
      (i : p.1.Rep → Z) (j : q.1.Rep → Z),
      Isometry i ∧ Isometry j ∧ Metric.hausdorffDist (Set.range i) (Set.range j) ≤ ε }

/-- **Section 4 (`Unique.tex`, lines 1637–1647)**:
The non-Archimedean Gromov–Hausdorff distance `NA(p, q)` on `U_R`. -/
noncomputable def naGromovHausdorffDist {R : Set ℝ} (p q : UltrametricGHSpace R) : ℝ :=
  sInf (naCouplingDists R p q)

private lemma naCouplingDists_of_ballQuotient_iso {R : Set ℝ} (hR : IsRangeSet R)
    (p q : UltrametricGHSpace R) {r : ℝ} (hrR : r ∈ R)
    (φ : BallQuotient p.1.Rep (hR.nonneg hrR) ≃ᵢ BallQuotient q.1.Rep (hR.nonneg hrR)) :
    r ∈ naCouplingDists R p q := by
  have hXR : IsRValuedDist R p.1.Rep := p.2.2
  have hYR : IsRValuedDist R q.1.Rep := q.2.2
  have hr : 0 ≤ r := hR.nonneg hrR
  let mkX : p.1.Rep → BallQuotient p.1.Rep hr := fun x ↦ ⟦x⟧
  let mkY : q.1.Rep → BallQuotient q.1.Rep hr := fun y ↦ ⟦y⟧
  have hmkX_le : ∀ x₁ x₂ : p.1.Rep, dist (mkX x₁) (mkX x₂) ≤ dist x₁ x₂ := by
    intro x₁ x₂
    change (if dist x₁ x₂ ≤ r then 0 else dist x₁ x₂) ≤ dist x₁ x₂
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  have hmkY_le : ∀ y₁ y₂ : q.1.Rep, dist (mkY y₁) (mkY y₂) ≤ dist y₁ y₂ := by
    intro y₁ y₂
    change (if dist y₁ y₂ ≤ r then 0 else dist y₁ y₂) ≤ dist y₁ y₂
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  let dSum : p.1.Rep ⊕ q.1.Rep → p.1.Rep ⊕ q.1.Rep → ℝ := fun u v ↦
    match u, v with
    | Sum.inl x₁, Sum.inl x₂ => dist x₁ x₂
    | Sum.inr y₁, Sum.inr y₂ => dist y₁ y₂
    | Sum.inl x, Sum.inr y => max r (dist (φ (mkX x)) (mkY y))
    | Sum.inr y, Sum.inl x => max r (dist (φ (mkX x)) (mkY y))
  have hd_self : ∀ u : p.1.Rep ⊕ q.1.Rep, dSum u u = 0 := by
    rintro (x | y) <;> simp [dSum]
  have hd_comm : ∀ u v : p.1.Rep ⊕ q.1.Rep, dSum u v = dSum v u := by
    rintro (x₁ | y₁) (x₂ | y₂) <;> simp [dSum, dist_comm]
  have hd_tri_max : ∀ u v w : p.1.Rep ⊕ q.1.Rep, dSum u w ≤ max (dSum u v) (dSum v w) := by
    rintro (x₁ | y₁) (x₂ | y₂) (x₃ | y₃)
    · exact dist_triangle_max x₁ x₂ x₃
    · dsimp [dSum]
      have hphi : dist (φ (mkX x₁)) (φ (mkX x₂)) ≤ dist x₁ x₂ := by
        rw [φ.dist_eq]; exact hmkX_le x₁ x₂
      have htri := (dist_triangle_max (φ (mkX x₁)) (φ (mkX x₂)) (mkY y₃)).trans
        (max_le_max hphi (le_rfl : dist (φ (mkX x₂)) (mkY y₃) ≤ dist (φ (mkX x₂)) (mkY y₃)))
      exact max_le (le_max_of_le_right (le_max_left _ _))
        (htri.trans (max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · dsimp [dSum]
      by_cases h13 : dist x₁ x₃ ≤ r
      · exact h13.trans (le_max_of_le_left (le_max_left _ _))
      · push Not at h13
        have heq_phi : dist (φ (mkX x₁)) (φ (mkX x₃)) = dist x₁ x₃ := by
          rw [φ.dist_eq]
          change (if dist x₁ x₃ ≤ r then 0 else dist x₁ x₃) = dist x₁ x₃
          rw [ite_eq_right (not_le.mpr h13)]
        rw [← heq_phi]
        exact (dist_triangle_max (φ (mkX x₁)) (mkY y₂) (φ (mkX x₃))).trans
          (by rw [dist_comm (mkY y₂) (φ (mkX x₃))]
              exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
                (le_trans (le_max_right _ _) (le_max_right _ _)))
    · dsimp [dSum]
      have htri := (dist_triangle_max (φ (mkX x₁)) (mkY y₂) (mkY y₃)).trans
        (max_le_max (le_rfl : dist (φ (mkX x₁)) (mkY y₂) ≤ dist (φ (mkX x₁)) (mkY y₂))
          (hmkY_le y₂ y₃))
      exact max_le (le_max_of_le_left (le_max_left _ _))
        (htri.trans (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
    · dsimp [dSum]
      have hphi : dist (φ (mkX x₂)) (φ (mkX x₃)) ≤ dist x₂ x₃ := by
        rw [φ.dist_eq]; exact hmkX_le x₂ x₃
      have htri := (dist_triangle_max (mkY y₁) (φ (mkX x₂)) (φ (mkX x₃))).trans
        (max_le_max (le_rfl : dist (mkY y₁) (φ (mkX x₂)) ≤ dist (mkY y₁) (φ (mkX x₂))) hphi)
      rw [dist_comm (mkY y₁) (φ (mkX x₂))] at htri
      rw [dist_comm (φ (mkX x₃)) (mkY y₁)]
      exact max_le (le_max_of_le_left (le_max_left _ _))
        (htri.trans (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
    · dsimp [dSum]
      by_cases h13 : dist y₁ y₃ ≤ r
      · exact h13.trans (le_max_of_le_left (le_max_left _ _))
      · push Not at h13
        have heq_y : dist (mkY y₁) (mkY y₃) = dist y₁ y₃ := by
          change (if dist y₁ y₃ ≤ r then 0 else dist y₁ y₃) = dist y₁ y₃
          rw [ite_eq_right (not_le.mpr h13)]
        rw [← heq_y]
        exact (dist_triangle_max (mkY y₁) (φ (mkX x₂)) (mkY y₃)).trans
          (by rw [dist_comm (mkY y₁) (φ (mkX x₂))]
              exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
                (le_trans (le_max_right _ _) (le_max_right _ _)))
    · dsimp [dSum]
      have htri := (dist_triangle_max (mkY y₁) (mkY y₂) (φ (mkX x₃))).trans
        (max_le_max (hmkY_le y₁ y₂)
          (le_rfl : dist (mkY y₂) (φ (mkX x₃)) ≤ dist (mkY y₂) (φ (mkX x₃))))
      rw [dist_comm (mkY y₁) (φ (mkX x₃)), dist_comm (mkY y₂) (φ (mkX x₃))] at htri
      exact max_le (le_max_of_le_right (le_max_left _ _))
        (htri.trans (max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact dist_triangle_max y₁ y₂ y₃
  let pm : PseudoMetricSpace (p.1.Rep ⊕ q.1.Rep) :=
    { dist := dSum
      dist_self := hd_self
      dist_comm := hd_comm
      dist_triangle := fun u v w ↦
        (hd_tri_max u v w).trans (max_le_add_of_nonneg
          (by rcases u with a | b <;> rcases v with c | d <;> simp [dSum, hr])
          (by rcases v with a | b <;> rcases w with c | d <;> simp [dSum, hr]))
      edist_dist := fun u v ↦ by
        have hnn : 0 ≤ dSum u v := by
          rcases u with a | b <;> rcases v with c | d <;> simp [dSum, hr]
        exact (ENNReal.ofReal_eq_coe_nnreal hnn).symm }
  let Z := @SeparationQuotient (p.1.Rep ⊕ q.1.Rep) pm.toUniformSpace.toTopologicalSpace
  let mZ : MetricSpace Z := @SeparationQuotient.instMetricSpace (p.1.Rep ⊕ q.1.Rep) pm
  have huZ : @IsUltrametricDist Z mZ.toDist := by
    refine ⟨fun a b c ↦ ?_⟩
    rcases Quotient.exists_rep a with ⟨u, rfl⟩
    rcases Quotient.exists_rep b with ⟨v, rfl⟩
    rcases Quotient.exists_rep c with ⟨w, rfl⟩
    exact hd_tri_max u v w
  have hrZ : @IsRValuedDist R Z mZ.toDist := by
    rw [isRValuedDist_iff]
    intro a b
    rcases Quotient.exists_rep a with ⟨u, rfl⟩
    rcases Quotient.exists_rep b with ⟨v, rfl⟩
    change dSum u v ∈ R
    rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
    · exact isRValuedDist_iff.mp hXR x₁ x₂
    · dsimp [dSum]
      rcases le_total r (dist (φ (mkX x₁)) (mkY y₂)) with hle | hle
      · rw [max_eq_right hle]
        exact isRValuedDist_iff.mp (BallQuotient.isRValuedDist hR hYR hr) _ _
      · rw [max_eq_left hle]; exact hrR
    · dsimp [dSum]
      rcases le_total r (dist (φ (mkX x₂)) (mkY y₁)) with hle | hle
      · rw [max_eq_right hle]
        exact isRValuedDist_iff.mp (BallQuotient.isRValuedDist hR hYR hr) _ _
      · rw [max_eq_left hle]; exact hrR
    · exact isRValuedDist_iff.mp hYR y₁ y₂
  let i : p.1.Rep → Z := fun x ↦
    @SeparationQuotient.mk (p.1.Rep ⊕ q.1.Rep) pm.toUniformSpace.toTopologicalSpace (Sum.inl x)
  let j : q.1.Rep → Z := fun y ↦
    @SeparationQuotient.mk (p.1.Rep ⊕ q.1.Rep) pm.toUniformSpace.toTopologicalSpace (Sum.inr y)
  have hi_iso : @Isometry p.1.Rep Z PseudoMetricSpace.toPseudoEMetricSpace
      mZ.toPseudoEMetricSpace i :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have hj_iso : @Isometry q.1.Rep Z PseudoMetricSpace.toPseudoEMetricSpace
      mZ.toPseudoEMetricSpace j :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  refine ⟨Z, mZ, huZ, hrZ, i, j, hi_iso, hj_iso, ?_⟩
  let _ := mZ
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := Quotient.exists_rep (φ (mkX x))
    refine ⟨j y, ⟨y, rfl⟩, ?_⟩
    change max r (dist (φ (mkX x)) (mkY y)) ≤ r
    have hy' : mkY y = φ (mkX x) := hy
    rw [hy', dist_self, max_eq_left hr]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := Quotient.exists_rep (φ.symm (mkY y))
    refine ⟨i x, ⟨x, rfl⟩, ?_⟩
    change max r (dist (φ (mkX x)) (mkY y)) ≤ r
    have hx' : mkX x = φ.symm (mkY y) := hx
    have hphi_x : φ (mkX x) = mkY y := by rw [hx', φ.apply_symm_apply]
    rw [hphi_x, dist_self, max_eq_left hr]

private lemma naCouplingDists_nonempty {R : Set ℝ} (hR : IsRangeSet R)
    (p q : UltrametricGHSpace R) : (naCouplingDists R p q).Nonempty := by
  let S : Set ℝ :=
    Set.range (fun a : p.1.Rep × p.1.Rep ↦ dist a.1 a.2) ∪
      Set.range (fun b : q.1.Rep × q.1.Rep ↦ dist b.1 b.2)
  have hS_ne : S.Nonempty :=
    ⟨dist (Classical.arbitrary p.1.Rep) (Classical.arbitrary p.1.Rep), Or.inl ⟨(_, _), rfl⟩⟩
  have hS_comp : IsCompact S :=
    (isCompact_range continuous_dist).union (isCompact_range continuous_dist)
  have hSR : S ⊆ R := by
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact isRValuedDist_iff.mp p.2.2 a.1 a.2
    · exact isRValuedDist_iff.mp q.2.2 b.1 b.2
  let d := sSup S
  have hd_mem : d ∈ S := hS_comp.sSup_mem hS_ne
  have hdR : d ∈ R := hSR hd_mem
  have hd : 0 ≤ d := hR.nonneg hdR
  have hsubX : Subsingleton (BallQuotient p.1.Rep hd) :=
    ⟨fun a b ↦ by
      rcases a with ⟨x₁⟩; rcases b with ⟨x₂⟩
      exact Quotient.sound (le_csSup hS_comp.bddAbove (Or.inl ⟨(x₁, x₂), rfl⟩))⟩
  have hsubY : Subsingleton (BallQuotient q.1.Rep hd) :=
    ⟨fun a b ↦ by
      rcases a with ⟨y₁⟩; rcases b with ⟨y₂⟩
      exact Quotient.sound (le_csSup hS_comp.bddAbove (Or.inr ⟨(y₁, y₂), rfl⟩))⟩
  let φ : BallQuotient p.1.Rep hd ≃ᵢ BallQuotient q.1.Rep hd :=
    { toFun := fun _ ↦ Classical.arbitrary _
      invFun := fun _ ↦ Classical.arbitrary _
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        simp [Subsingleton.elim a b] }
  exact ⟨d, naCouplingDists_of_ballQuotient_iso hR p q hdR φ⟩

private lemma ballQuotient_iso_of_hausdorffDist_lt {R : Set ℝ}
    (p q : UltrametricGHSpace R) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hlt : ∃ ε ∈ naCouplingDists R p q, ε < s₀) :
    Nonempty (BallQuotient p.1.Rep hs₀ ≃ᵢ BallQuotient q.1.Rep hs₀) := by
  obtain ⟨ε, ⟨Z, mZ, huZ, _, i, j, hi, hj, hε⟩, hε_lt⟩ := hlt
  let _ := mZ
  have : IsUltrametricDist Z := huZ
  have hhd_lt : Metric.hausdorffDist (Set.range i) (Set.range j) < s₀ :=
    lt_of_le_of_lt hε hε_lt
  have hfin : Metric.hausdorffEDist (Set.range i) (Set.range j) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.range_nonempty i) (Set.range_nonempty j)
      (isCompact_range hi.continuous).isBounded (isCompact_range hj.continuous).isBounded
  have hxy : ∀ x : p.1.Rep, ∃ y : q.1.Rep, dist (i x) (j y) < s₀ := by
    intro x
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt (Set.mem_range_self x) hhd_lt hfin
    exact ⟨y, hy⟩
  have hyx : ∀ y : q.1.Rep, ∃ x : p.1.Rep, dist (i x) (j y) < s₀ := by
    intro y
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' (Set.mem_range_self y) hhd_lt hfin
    exact ⟨x, hx⟩
  refine ⟨
    { toFun := Quotient.lift (fun x ↦ ⟦(hxy x).choose⟧) (by
        intro x₁ x₂ hx
        change dist x₁ x₂ ≤ s₀ at hx
        have htri1 := (dist_triangle_max (j (hxy x₁).choose) (i x₁) (j (hxy x₂).choose)).trans
          (max_le (by rw [dist_comm]; exact (hxy x₁).choose_spec.le)
            ((dist_triangle_max (i x₁) (i x₂) (j (hxy x₂).choose)).trans
              (max_le (by rw [hi.dist_eq]; exact hx) (hxy x₂).choose_spec.le)))
        refine Quotient.sound ?_
        change dist (hxy x₁).choose (hxy x₂).choose ≤ s₀
        rw [← hj.dist_eq]; exact htri1)
      invFun := Quotient.lift (fun y ↦ ⟦(hyx y).choose⟧) (by
        intro y₁ y₂ hy
        change dist y₁ y₂ ≤ s₀ at hy
        have htri1 := (dist_triangle_max (i (hyx y₁).choose) (j y₁) (i (hyx y₂).choose)).trans
          (max_le (hyx y₁).choose_spec.le
            ((dist_triangle_max (j y₁) (j y₂) (i (hyx y₂).choose)).trans
              (max_le (by rw [hj.dist_eq]; exact hy)
                (by rw [dist_comm]; exact (hyx y₂).choose_spec.le))))
        refine Quotient.sound ?_
        change dist (hyx y₁).choose (hyx y₂).choose ≤ s₀
        rw [← hi.dist_eq]; exact htri1)
      left_inv := by
        rintro ⟨x⟩
        let y := (hxy x).choose
        let x' := (hyx y).choose
        have htri := (dist_triangle_max (i x') (j y) (i x)).trans
          (max_le (hyx y).choose_spec.le (by rw [dist_comm]; exact (hxy x).choose_spec.le))
        refine Quotient.sound ?_
        change dist x' x ≤ s₀
        rw [← hi.dist_eq]; exact htri
      right_inv := by
        rintro ⟨y⟩
        let x := (hyx y).choose
        let y' := (hxy x).choose
        have htri := (dist_triangle_max (j y') (i x) (j y)).trans
          (max_le (by rw [dist_comm]; exact (hxy x).choose_spec.le) (hyx y).choose_spec.le)
        refine Quotient.sound ?_
        change dist y' y ≤ s₀
        rw [← hj.dist_eq]; exact htri
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        rcases a with ⟨x₁⟩; rcases b with ⟨x₂⟩
        let y₁ := (hxy x₁).choose
        let y₂ := (hxy x₂).choose
        change (if dist y₁ y₂ ≤ s₀ then 0 else dist y₁ y₂) =
          (if dist x₁ x₂ ≤ s₀ then 0 else dist x₁ x₂)
        by_cases hx : dist x₁ x₂ ≤ s₀
        · have hy : dist y₁ y₂ ≤ s₀ := by
            rw [← hj.dist_eq]
            exact (dist_triangle_max (j y₁) (i x₁) (j y₂)).trans
              (max_le (by rw [dist_comm]; exact (hxy x₁).choose_spec.le)
                ((dist_triangle_max (i x₁) (i x₂) (j y₂)).trans
                  (max_le (by rw [hi.dist_eq]; exact hx) (hxy x₂).choose_spec.le)))
          rw [ite_eq_left hy, ite_eq_left hx]
        · push Not at hx
          have hgt_i : s₀ < dist (i x₁) (i x₂) := by rwa [hi.dist_eq]
          have hne1 : dist (j y₁) (i x₁) ≠ dist (i x₁) (i x₂) := by
            rw [dist_comm]; exact ((hxy x₁).choose_spec.trans hgt_i).ne
          have hd1 : dist (j y₁) (i x₂) = dist (i x₁) (i x₂) := by
            rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist (j y₁) (i x₁) (i x₂) hne1,
              dist_comm (j y₁) (i x₁), max_eq_right ((hxy x₁).choose_spec.trans hgt_i).le]
          have hne2 : dist (j y₁) (i x₂) ≠ dist (i x₂) (j y₂) := by
            rw [hd1]; exact ((hxy x₂).choose_spec.trans hgt_i).ne'
          have hd2 : dist y₁ y₂ = dist x₁ x₂ := by
            rw [← hj.dist_eq, ← hi.dist_eq,
              IsUltrametricDist.dist_eq_max_of_dist_ne_dist (j y₁) (i x₂) (j y₂) hne2, hd1,
              max_eq_left ((hxy x₂).choose_spec.trans hgt_i).le]
          have hy : ¬ dist y₁ y₂ ≤ s₀ := by rw [hd2]; exact not_le.mpr hx
          rw [ite_eq_right hy, ite_eq_right (not_le.mpr hx), hd2] }⟩

/-- **Characterization of `NA ≤ r` (`[MR4282005]`, `[MR4462868]`)**:
For `r ∈ R`, `NA(p, q) ≤ r` iff `BallQuotient p.1.Rep r ≃ᵢ BallQuotient q.1.Rep r`. -/
theorem naGromovHausdorffDist_le_iff_ballQuotient_iso {R : Set ℝ} (hR : IsRangeSet R)
    (p q : UltrametricGHSpace R) {r : ℝ} (hrR : r ∈ R) :
    naGromovHausdorffDist p q ≤ r ↔
      Nonempty (BallQuotient p.1.Rep (hR.nonneg hrR) ≃ᵢ BallQuotient q.1.Rep (hR.nonneg hrR)) := by
  constructor
  · intro hle
    have hr : 0 ≤ r := hR.nonneg hrR
    by_cases hr0 : r = 0
    · subst hr0
      have hdist0 : dist p.1 q.1 ≤ 0 := by
        refine (le_csInf (naCouplingDists_nonempty hR p q) ?_).trans hle
        rintro ε ⟨Z, mZ, _, _, i, j, hi, hj, hε⟩
        let _ := mZ
        exact (GromovHausdorff.dist_ghDist p.1 q.1).trans_le
          ((GromovHausdorff.ghDist_le_hausdorffDist hi hj).trans hε)
      have hpq : p = q := Subtype.ext (dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg))
      subst hpq
      exact ⟨BallQuotient.congr (IsometryEquiv.refl _) hr⟩
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      let ImX : Set ℝ := Set.range (fun a : p.1.Rep × p.1.Rep ↦ dist a.1 a.2)
      let ImY : Set ℝ := Set.range (fun b : q.1.Rep × q.1.Rep ↦ dist b.1 b.2)
      have hImX_nonneg : ImX ⊆ Set.Ici 0 := by rintro _ ⟨a, rfl⟩; exact dist_nonneg
      have hImY_nonneg : ImY ⊆ Set.Ici 0 := by rintro _ ⟨b, rfl⟩; exact dist_nonneg
      have hunion_ten : IsTenuous (ImX ∪ ImY) :=
        isTenuous_union isTenuous_range_dist_of_compact hImX_nonneg
          isTenuous_range_dist_of_compact hImY_nonneg
      have hunion_nonneg : ImX ∪ ImY ⊆ Set.Ici 0 := Set.union_subset hImX_nonneg hImY_nonneg
      have hF_fin : ((ImX ∪ ImY) ∩ Set.Ioc r (r + 1)).Finite :=
        (((isTenuous_iff_isClosed_and_finite_inter_Ici hunion_nonneg).mp hunion_ten).2
          (r / 2) (half_pos hr_pos)).subset
          (fun t ht ↦ ⟨ht.1, le_of_lt (lt_trans (half_lt_self hr_pos) ht.2.1)⟩)
      let F := hF_fin.toFinset
      have hs₀_ex : ∃ s₀ : ℝ, r < s₀ ∧ ∀ t ∈ ImX ∪ ImY, t ≤ s₀ → t ≤ r := by
        by_cases hF_emp : F = ∅
        · refine ⟨r + 1, by linarith, fun t ht htle ↦ ?_⟩
          by_contra! hgt
          have htF : t ∈ F := hF_fin.mem_toFinset.mpr ⟨ht, hgt, htle⟩
          rw [hF_emp] at htF
          exact Finset.notMem_empty t htF
        · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_emp
          let m := F.min' hF_ne
          have hm_mem : m ∈ (ImX ∪ ImY) ∩ Set.Ioc r (r + 1) :=
            hF_fin.mem_toFinset.mp (Finset.min'_mem F hF_ne)
          refine ⟨(r + m) / 2, by linarith [hm_mem.2.1], fun t ht htle ↦ ?_⟩
          by_contra! hgt
          have htF : t ∈ F :=
            hF_fin.mem_toFinset.mpr ⟨ht, hgt, htle.trans (by linarith [hm_mem.2.1, hm_mem.2.2])⟩
          have hmle : m ≤ t := Finset.min'_le F t htF
          linarith [hm_mem.2.1]
      obtain ⟨s₀, hr_lt_s₀, hno⟩ := hs₀_ex
      have hs₀ : 0 ≤ s₀ := hr.trans hr_lt_s₀.le
      obtain ⟨φ_s₀⟩ := ballQuotient_iso_of_hausdorffDist_lt p q hs₀
        (exists_lt_of_csInf_lt (naCouplingDists_nonempty hR p q) (lt_of_le_of_lt hle hr_lt_s₀))
      let eX := BallQuotient.congrOfNoDistBetween (X := p.1.Rep) hr hs₀ hr_lt_s₀.le
        (fun x₁ x₂ h ↦ hno _ (Or.inl ⟨(x₁, x₂), rfl⟩) h)
      let eY := BallQuotient.congrOfNoDistBetween (X := q.1.Rep) hr hs₀ hr_lt_s₀.le
        (fun y₁ y₂ h ↦ hno _ (Or.inr ⟨(y₁, y₂), rfl⟩) h)
      exact ⟨(eX.trans φ_s₀).trans eY.symm⟩
  · rintro ⟨φ⟩
    refine csInf_le ⟨0, ?_⟩ (naCouplingDists_of_ballQuotient_iso hR p q hrR φ)
    rintro ε ⟨_, _, _, _, _, _, _, _, hε⟩
    exact hausdorffDist_nonneg.trans hε

/-- For any `p, q : UltrametricGHSpace R`, `NA(p, q) ∈ R`. -/
theorem naGromovHausdorffDist_mem_range {R : Set ℝ} (hR : IsRangeSet R)
    (p q : UltrametricGHSpace R) : naGromovHausdorffDist p q ∈ R := by
  let d := naGromovHausdorffDist p q
  have hd_nonneg : 0 ≤ d := by
    refine Real.sInf_nonneg ?_
    rintro ε ⟨_, _, _, _, _, _, _, _, hε⟩
    exact hausdorffDist_nonneg.trans hε
  let ImX : Set ℝ := Set.range (fun a : p.1.Rep × p.1.Rep ↦ dist a.1 a.2)
  let ImY : Set ℝ := Set.range (fun b : q.1.Rep × q.1.Rep ↦ dist b.1 b.2)
  have hunion_comp : IsCompact (ImX ∪ ImY) :=
    (isCompact_range continuous_dist).union (isCompact_range continuous_dist)
  have hunion_R : ImX ∪ ImY ⊆ R := by
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact isRValuedDist_iff.mp p.2.2 a.1 a.2
    · exact isRValuedDist_iff.mp q.2.2 b.1 b.2
  let S : Set ℝ := (ImX ∪ ImY) ∩ Set.Iic d
  have hS_comp : IsCompact S := hunion_comp.inter_right isClosed_Iic
  have hS_ne : S.Nonempty :=
    ⟨0, Or.inl ⟨(Classical.arbitrary p.1.Rep, Classical.arbitrary p.1.Rep), dist_self _⟩,
      hd_nonneg⟩
  let r := sSup S
  have hr_mem : r ∈ S := hS_comp.sSup_mem hS_ne
  have hrR : r ∈ R := hunion_R hr_mem.1
  have hr_le_d : r ≤ d := hr_mem.2
  by_cases hrd : r = d
  · change d ∈ R
    rwa [← hrd]
  · exfalso
    have hr_lt_d : r < d := lt_of_le_of_ne hr_le_d hrd
    have hd_not_mem : d ∉ ImX ∪ ImY := by
      intro hd_mem
      have hd_le_r : d ≤ r := le_csSup hS_comp.bddAbove ⟨hd_mem, le_rfl⟩
      linarith
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp hunion_comp.isClosed.isOpen_compl d hd_not_mem
    let s₀ := d + δ / 2
    have hd_lt_s₀ : d < s₀ := by dsimp [s₀]; linarith
    have hs₀ : 0 ≤ s₀ := hd_nonneg.trans hd_lt_s₀.le
    obtain ⟨φ_s₀⟩ := ballQuotient_iso_of_hausdorffDist_lt p q hs₀
      (exists_lt_of_csInf_lt (naCouplingDists_nonempty hR p q) hd_lt_s₀)
    have hno : ∀ t ∈ ImX ∪ ImY, t ≤ s₀ → t ≤ r := by
      intro t ht htle
      by_cases htd : t ≤ d
      · exact le_csSup hS_comp.bddAbove ⟨ht, htd⟩
      · exfalso
        push Not at htd
        have hmem_ball : t ∈ Metric.ball d δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htd)]
          dsimp [s₀] at htle
          linarith
        exact hball hmem_ball ht
    have hr : 0 ≤ r := hR.nonneg hrR
    let eX := BallQuotient.congrOfNoDistBetween (X := p.1.Rep) hr hs₀ (hr_lt_d.le.trans hd_lt_s₀.le)
      (fun x₁ x₂ h ↦ hno _ (Or.inl ⟨(x₁, x₂), rfl⟩) h)
    let eY := BallQuotient.congrOfNoDistBetween (X := q.1.Rep) hr hs₀ (hr_lt_d.le.trans hd_lt_s₀.le)
      (fun y₁ y₂ h ↦ hno _ (Or.inr ⟨(y₁, y₂), rfl⟩) h)
    have hd_le_r := (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hrR).mpr
      ⟨(eX.trans φ_s₀).trans eY.symm⟩
    linarith

/-- **Theorem `thm:petaloidexam` (3) (`Unique.tex`, lines 1793–1805; `[MR4462868, Thm. 5.1]`)**:
For `r ∈ R`, `NA(p, q) = r` iff `BallQuotient p.1.Rep r ≃ᵢ BallQuotient q.1.Rep r` and there is
no isometric equivalence `BallQuotient p.1.Rep s ≃ᵢ BallQuotient q.1.Rep s` for any `s ∈ R` with
`s < r`. -/
theorem naGromovHausdorffDist_eq_iff {R : Set ℝ} (hR : IsRangeSet R)
    (p q : UltrametricGHSpace R) {r : ℝ} (hrR : r ∈ R) :
    naGromovHausdorffDist p q = r ↔
      Nonempty (BallQuotient p.1.Rep (hR.nonneg hrR) ≃ᵢ BallQuotient q.1.Rep (hR.nonneg hrR)) ∧
        ∀ s ∈ R, ∀ (hsR : s ∈ R), s < r →
          IsEmpty (BallQuotient p.1.Rep (hR.nonneg hsR) ≃ᵢ
            BallQuotient q.1.Rep (hR.nonneg hsR)) := by
  constructor
  · intro heq
    refine ⟨(naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hrR).mp heq.le, ?_⟩
    intro s _ hsR hsr
    refine ⟨fun φ ↦ ?_⟩
    have hle := (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hsR).mpr ⟨φ⟩
    linarith
  · rintro ⟨hiso, hnone⟩
    have hle : naGromovHausdorffDist p q ≤ r :=
      (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hrR).mpr hiso
    refine le_antisymm hle ?_
    by_contra! hlt
    have hdR : naGromovHausdorffDist p q ∈ R := naGromovHausdorffDist_mem_range hR p q
    obtain ⟨φ⟩ := (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hdR).mp le_rfl
    exact (hnone _ hdR hdR hlt).false φ

/-- **Section 4 (`Unique.tex`, lines 1637–1647)**:
`(U_R, NA)` is a metric space when `R` is a range set. -/
@[expose, instance_reducible]
noncomputable def metricSpaceUltrametricGHSpace {R : Set ℝ} (hR : IsRangeSet R) :
    MetricSpace (UltrametricGHSpace R) where
  dist := naGromovHausdorffDist
  dist_self p := by
    have hnonneg : 0 ≤ naGromovHausdorffDist p p := by
      refine Real.sInf_nonneg ?_
      rintro ε ⟨_, _, _, _, _, _, _, _, hε⟩
      exact hausdorffDist_nonneg.trans hε
    have hle : naGromovHausdorffDist p p ≤ 0 :=
      (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p p hR.zero_mem).mpr
        ⟨IsometryEquiv.refl _⟩
    exact le_antisymm hle hnonneg
  dist_comm p q := by
    have hle1 : naGromovHausdorffDist p q ≤ naGromovHausdorffDist q p := by
      have hqpR := naGromovHausdorffDist_mem_range hR q p
      obtain ⟨φ⟩ := (naGromovHausdorffDist_le_iff_ballQuotient_iso hR q p hqpR).mp le_rfl
      exact (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hqpR).mpr ⟨φ.symm⟩
    have hle2 : naGromovHausdorffDist q p ≤ naGromovHausdorffDist p q := by
      have hpqR := naGromovHausdorffDist_mem_range hR p q
      obtain ⟨φ⟩ := (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hpqR).mp le_rfl
      exact (naGromovHausdorffDist_le_iff_ballQuotient_iso hR q p hpqR).mpr ⟨φ.symm⟩
    exact le_antisymm hle1 hle2
  dist_triangle p q w := by
    let r := max (naGromovHausdorffDist p q) (naGromovHausdorffDist q w)
    have hrR : r ∈ R := by
      rcases max_cases (naGromovHausdorffDist p q) (naGromovHausdorffDist q w) with
        ⟨h, _⟩ | ⟨h, _⟩
      · dsimp [r]; rw [h]; exact naGromovHausdorffDist_mem_range hR p q
      · dsimp [r]; rw [h]; exact naGromovHausdorffDist_mem_range hR q w
    obtain ⟨φ₁⟩ :=
      (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hrR).mp (le_max_left _ _)
    obtain ⟨φ₂⟩ :=
      (naGromovHausdorffDist_le_iff_ballQuotient_iso hR q w hrR).mp (le_max_right _ _)
    have hle :=
      (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p w hrR).mpr ⟨φ₁.trans φ₂⟩
    exact hle.trans (max_le_add_of_nonneg
      (Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hε⟩ ↦ hausdorffDist_nonneg.trans hε)
      (Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hε⟩ ↦ hausdorffDist_nonneg.trans hε))
  eq_of_dist_eq_zero {p q} h0 := by
    obtain ⟨φ⟩ :=
      (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hR.zero_mem).mp h0.le
    let e : p.1.Rep ≃ᵢ q.1.Rep :=
      ((BallQuotient.equivZero p.1.Rep).symm.trans φ).trans (BallQuotient.equivZero q.1.Rep)
    have hp1 : p.1 = q.1 := by
      rw [← GromovHausdorff.GHSpace.toGHSpace_rep p.1,
        ← GromovHausdorff.GHSpace.toGHSpace_rep q.1]
      exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩
    exact Subtype.ext hp1

/-- `(U_R, NA)` is an ultrametric space. -/
theorem isUltrametricDist_ultrametricGHSpace {R : Set ℝ} (hR : IsRangeSet R) :
    @IsUltrametricDist (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR).toDist :=
  @IsUltrametricDist.mk (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR).toDist
    fun p q w ↦ by
      change naGromovHausdorffDist p w ≤
        max (naGromovHausdorffDist p q) (naGromovHausdorffDist q w)
      let r := max (naGromovHausdorffDist p q) (naGromovHausdorffDist q w)
      have hrR : r ∈ R := by
        rcases max_cases (naGromovHausdorffDist p q) (naGromovHausdorffDist q w) with
          ⟨h, _⟩ | ⟨h, _⟩
        · dsimp [r]; rw [h]; exact naGromovHausdorffDist_mem_range hR p q
        · dsimp [r]; rw [h]; exact naGromovHausdorffDist_mem_range hR q w
      obtain ⟨φ₁⟩ :=
        (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p q hrR).mp (le_max_left _ _)
      obtain ⟨φ₂⟩ :=
        (naGromovHausdorffDist_le_iff_ballQuotient_iso hR q w hrR).mp (le_max_right _ _)
      exact (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p w hrR).mpr ⟨φ₁.trans φ₂⟩

/-- `(U_R, NA)` takes values in `R`. -/
theorem isRValuedDist_ultrametricGHSpace {R : Set ℝ} (hR : IsRangeSet R) :
    @IsRValuedDist R (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR).toDist :=
  (@isRValuedDist_iff R (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR).toDist).mpr
    fun p q ↦ naGromovHausdorffDist_mem_range hR p q

@[simp]
theorem dist_ultrametricGHSpace {R : Set ℝ} (hR : IsRangeSet R)
    (p q : UltrametricGHSpace R) :
    @dist (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR).toDist p q =
      naGromovHausdorffDist p q :=
  rfl

end Papers.arxiv_2302_00306
