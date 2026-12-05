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

public import Papers.arxiv_2302_00306.GromovHausdorff

/-!
# Urysohn universality and petaloid structure of $(\mathcal{U}_R, \mathrm{NA})$

This module proves that the Gromov–Hausdorff $R$-ultrametric space `(U_R, NA)` is an $R$-Urysohn
universal ultrametric space (`thm:univ4` (3)) and is $R$-petaloid with pieces `U_S` for
`S ∈ TEN(R)` (`thm:petaloidexam` (3)), from Section 4 of Yoshito Ishiki, *Uniqueness and
homogeneity of non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306`).

## Main declarations

* `separableSpace_ultrametricGHSpace_of_countable`: `(U_R, NA)` is separable when `R` is
  countable (`thm:univ4` (3)).
* `completeSpace_ultrametricGHSpace`: `(U_R, NA)` is complete (`thm:univ4` (3)).
* `isFiniteRUltrametricInjective_ultrametricGHSpace`: `(U_R, NA)` is finitely $R$-ultrametric
  injective (`thm:univ4` (3)).
* `isUrysohnUniversalUltrametric_ultrametricGHSpace`: `(U_R, NA)` is an $R$-Urysohn universal
  ultrametric space (`thm:univ4` (3)).
* `isPetaloid_ultrametricGHSpace`: `(U_R, NA)` is $R$-petaloid with pieces
  `Π_{U_R}(S) = U_S` (`thm:petaloidexam` (3)).

## Source correspondence

* Theorem `thm:univ4` (3) (`Unique.tex`, lines 1678–1684):
  `isUrysohnUniversalUltrametric_ultrametricGHSpace`,
  `separableSpace_ultrametricGHSpace_of_countable`.
* Theorem `thm:petaloidexam` (3) (`Unique.tex`, lines 1732, 1793–1805):
  `isPetaloid_ultrametricGHSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

lemma toUltrametricGHSpace_rep_isometryEquiv {R : Set ℝ}
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] [IsUltrametricDist X]
    (hXR : IsRValuedDist R X) :
    Nonempty ((toUltrametricGHSpace X hXR).1.Rep ≃ᵢ X) :=
  GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
    (GromovHausdorff.GHSpace.toGHSpace_rep (GromovHausdorff.toGHSpace X))

lemma toUltrametricGHSpace_rep_eq {R : Set ℝ} (p : UltrametricGHSpace R) :
    toUltrametricGHSpace p.1.Rep p.2.2 = p :=
  Subtype.ext (GromovHausdorff.GHSpace.toGHSpace_rep p.1)

namespace BallQuotient

/-- When every pair of distinct points in `X` has distance `> r`, `BallQuotient X hr ≃ᵢ X`. -/
noncomputable def equivOfSeparated {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 ≤ r) (hsep : ∀ x y : X, x ≠ y → r < dist x y) :
    BallQuotient X hr ≃ᵢ X where
  toFun := BallQuotient.lift hr id fun x y (h : dist x y ≤ r) ↦ by
    by_contra hne
    linarith [hsep x y hne]
  invFun := fun x ↦ BallQuotient.mk hr x
  left_inv := by
    intro a
    induction a using BallQuotient.ind with
    | _ x => rw [BallQuotient.lift_mk]; rfl
  right_inv := fun x ↦ by rw [BallQuotient.lift_mk]; rfl
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    induction a using BallQuotient.ind with
    | _ x =>
      induction b using BallQuotient.ind with
      | _ y =>
        rw [BallQuotient.dist_mk, BallQuotient.lift_mk, BallQuotient.lift_mk]
        split_ifs with h
        · have hxy : x = y := by by_contra hne; linarith [hsep x y hne]
          rw [hxy, dist_self]
        · rfl

/-- Canonical quotient map `BallQuotient X hr → BallQuotient X hm` for `r ≤ m`. -/
noncomputable def projOfLe {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hrm : r ≤ m) :
    BallQuotient X hr → BallQuotient X hm :=
  BallQuotient.lift hr (fun x ↦ BallQuotient.mk hm x) fun _ _ h ↦
    BallQuotient.sound hm (h.trans hrm)

lemma dist_projOfLe {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hrm : r ≤ m) (a b : BallQuotient X hr) :
    dist (projOfLe hr hm hrm a) (projOfLe hr hm hrm b) =
      if dist a b ≤ m then 0 else dist a b := by
  induction a using BallQuotient.ind with
  | _ x =>
    induction b using BallQuotient.ind with
    | _ y =>
      dsimp [projOfLe]
      simp only [BallQuotient.lift_mk, BallQuotient.dist_mk]
      by_cases hxr : dist x y ≤ r
      · rw [ite_eq_left (hxr.trans hrm), ite_eq_left hxr, ite_eq_left hm]
      · rw [ite_eq_right hxr]

/-- Coarsening `BallQuotient X hr` by `m ≥ r` recovers `BallQuotient X hm`. -/
noncomputable def quotientOfLe {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hrm : r ≤ m) :
    BallQuotient (BallQuotient X hr) hm ≃ᵢ BallQuotient X hm where
  toFun := BallQuotient.lift hm (projOfLe hr hm hrm) fun a b h ↦ by
    rw [← dist_eq_zero, dist_projOfLe hr hm hrm, ite_eq_left h]
  invFun := BallQuotient.lift hm (fun x ↦ BallQuotient.mk hm (BallQuotient.mk hr x))
    fun x y h ↦ BallQuotient.sound hm (by
      rw [BallQuotient.dist_mk]
      split_ifs
      · exact hm
      · exact h)
  left_inv := fun a ↦ by
    induction a using BallQuotient.ind with
    | _ a' =>
      induction a' using BallQuotient.ind with
      | _ x =>
        rw [BallQuotient.lift_mk]
        dsimp [projOfLe]
        rw [BallQuotient.lift_mk, BallQuotient.lift_mk]
  right_inv := fun a ↦ by
    induction a using BallQuotient.ind with
    | _ x =>
      exact (congrArg (BallQuotient.lift hm (projOfLe hr hm hrm) _)
        (BallQuotient.lift_mk hm (fun z ↦ BallQuotient.mk hm (BallQuotient.mk hr z)) _ x)).trans
        ((BallQuotient.lift_mk hm (projOfLe hr hm hrm) _ (BallQuotient.mk hr x)).trans
          (BallQuotient.lift_mk hr (fun z ↦ BallQuotient.mk hm z) _ x))
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    induction a using BallQuotient.ind with
    | _ a' =>
      induction b using BallQuotient.ind with
      | _ b' =>
        simp only [BallQuotient.lift_mk, BallQuotient.dist_mk]
        exact dist_projOfLe hr hm hrm a' b'

/-- Lift an isometric equivalence `BallQuotient X hr ≃ᵢ BallQuotient Y hr` to `m ≥ r`. -/
noncomputable def liftIsoOfLe {X Y : Type*} [MetricSpace X] [IsUltrametricDist X]
    [MetricSpace Y] [IsUltrametricDist Y] {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hrm : r ≤ m)
    (e : BallQuotient X hr ≃ᵢ BallQuotient Y hr) :
    BallQuotient X hm ≃ᵢ BallQuotient Y hm :=
  (quotientOfLe hr hm hrm).symm.trans ((congr e hm).trans (quotientOfLe hr hm hrm))

lemma liftIsoOfLe_proj {X Y : Type*} [MetricSpace X] [IsUltrametricDist X]
    [MetricSpace Y] [IsUltrametricDist Y] {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hrm : r ≤ m)
    (e : BallQuotient X hr ≃ᵢ BallQuotient Y hr) (a : BallQuotient X hr) :
    liftIsoOfLe hr hm hrm e (projOfLe hr hm hrm a) = projOfLe hr hm hrm (e a) := by
  induction a using BallQuotient.ind with
  | _ x =>
    have hl : (quotientOfLe hr hm hrm).symm (projOfLe hr hm hrm (BallQuotient.mk hr x)) =
        BallQuotient.mk hm (BallQuotient.mk hr x) :=
      (congrArg (quotientOfLe hr hm hrm).symm
        (BallQuotient.lift_mk hr (fun z ↦ BallQuotient.mk hm z) _ x)).trans
        (BallQuotient.lift_mk hm (fun z ↦ BallQuotient.mk hm (BallQuotient.mk hr z)) _ x)
    simp only [liftIsoOfLe, IsometryEquiv.trans_apply]
    rw [hl, BallQuotient.congr_mk]
    obtain ⟨y, hy⟩ := BallQuotient.exists_rep hr (e (BallQuotient.mk hr x))
    rw [← hy]
    exact @BallQuotient.lift_mk (BallQuotient Y hr) _ _ m hm (BallQuotient Y hm)
      (projOfLe hr hm hrm) _ (BallQuotient.mk hr y)

/-- An isometric map `f : X → Y` that is `r`-dense (`∀ y, ∃ x, dist (f x) y ≤ r`) induces
an isometric equivalence `BallQuotient X hr ≃ᵢ BallQuotient Y hr`. -/
noncomputable def ofIsometryDense {X Y : Type*} [MetricSpace X] [IsUltrametricDist X]
    [MetricSpace Y] [IsUltrametricDist Y] {r : ℝ} (hr : 0 ≤ r)
    (f : X → Y) (hf : Isometry f) (hdense : ∀ y : Y, ∃ x : X, dist (f x) y ≤ r) :
    BallQuotient X hr ≃ᵢ BallQuotient Y hr where
  toFun := BallQuotient.lift hr (fun x ↦ BallQuotient.mk hr (f x)) fun x₁ x₂ h ↦
    BallQuotient.sound hr (by rwa [hf.dist_eq])
  invFun := BallQuotient.lift hr (fun y ↦ BallQuotient.mk hr (hdense y).choose)
    fun y₁ y₂ h ↦ BallQuotient.sound hr (by
      rw [← hf.dist_eq]
      exact (dist_triangle_max _ y₁ _).trans
        (max_le (hdense y₁).choose_spec ((dist_triangle_max y₁ y₂ _).trans
          (max_le h (by rw [dist_comm]; exact (hdense y₂).choose_spec)))))
  left_inv := by
    intro a
    induction a using BallQuotient.ind with
    | _ x =>
      rw [BallQuotient.lift_mk, BallQuotient.lift_mk]
      exact BallQuotient.sound hr (by
        rw [← hf.dist_eq]
        exact (hdense (f x)).choose_spec)
  right_inv := by
    intro b
    induction b using BallQuotient.ind with
    | _ y =>
      rw [BallQuotient.lift_mk, BallQuotient.lift_mk]
      exact BallQuotient.sound hr (hdense y).choose_spec
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    induction a using BallQuotient.ind with
    | _ x =>
      induction b using BallQuotient.ind with
      | _ y =>
        simp only [BallQuotient.lift_mk, BallQuotient.dist_mk, hf.dist_eq]

end BallQuotient

section FiniteMatrices

private def IsPseudoUltraMat {R : Set ℝ} {n : ℕ}
    (M : Fin (n + 1) → Fin (n + 1) → R) : Prop :=
  (∀ i, (M i i).1 = 0) ∧ (∀ i j, M i j = M j i) ∧
    (∀ i j k, (M i k).1 ≤ max (M i j).1 (M j k).1)

@[instance_reducible]
private noncomputable def finPseudoMetricSpace {R : Set ℝ} (hR : IsRangeSet R) {n : ℕ}
    {M : Fin (n + 1) → Fin (n + 1) → R} (hM : IsPseudoUltraMat M) :
    PseudoMetricSpace (Fin (n + 1)) where
  dist i j := (M i j).1
  dist_self i := hM.1 i
  dist_comm i j := congrArg Subtype.val (hM.2.1 i j)
  dist_triangle i j k :=
    (hM.2.2 i j k).trans
      (max_le_add_of_nonneg (hR.nonneg (M i j).2) (hR.nonneg (M j k).2))

private noncomputable def finUltraSpace {R : Set ℝ} (hR : IsRangeSet R) {n : ℕ}
    {M : Fin (n + 1) → Fin (n + 1) → R} (hM : IsPseudoUltraMat M) :
    UltrametricGHSpace R :=
  let instPM : PseudoMetricSpace (Fin (n + 1)) := finPseudoMetricSpace hR hM
  let Z := @SeparationQuotient (Fin (n + 1)) instPM.toUniformSpace.toTopologicalSpace
  let instMZ : MetricSpace Z := @SeparationQuotient.instMetricSpace (Fin (n + 1)) instPM
  let instU : @IsUltrametricDist Z instMZ.toDist :=
    ⟨by rintro ⟨i⟩ ⟨j⟩ ⟨k⟩; exact hM.2.2 i j k⟩
  let instFinZ : Finite Z := Finite.of_surjective _ Quot.exists_rep
  let instCompZ : @CompactSpace Z instMZ.toUniformSpace.toTopologicalSpace :=
    @Finite.compactSpace Z instMZ.toUniformSpace.toTopologicalSpace instFinZ
  let instNE : Nonempty Z :=
    ⟨@SeparationQuotient.mk (Fin (n + 1)) instPM.toUniformSpace.toTopologicalSpace 0⟩
  @toUltrametricGHSpace R Z instMZ instCompZ instNE instU
    ((@isRValuedDist_iff R Z instMZ.toDist).mpr (by rintro ⟨i⟩ ⟨j⟩; exact (M i j).2))

private lemma exists_finUltraSpace_eq {R : Set ℝ} (hR : IsRangeSet R)
    (Y : Type*) [MetricSpace Y] [Finite Y] [Nonempty Y] [IsUltrametricDist Y]
    (hYR : IsRValuedDist R Y) :
    ∃ (n : ℕ) (M : Fin (n + 1) → Fin (n + 1) → R) (hM : IsPseudoUltraMat M),
      toUltrametricGHSpace Y hYR = finUltraSpace hR hM := by
  classical
  let instFin : Fintype Y := Fintype.ofFinite Y
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Y))
  let e : Fin (n + 1) ≃ Y := (Fintype.equivFinOfCardEq hn).symm
  let M : Fin (n + 1) → Fin (n + 1) → R := fun i j ↦
    ⟨dist (e i) (e j), isRValuedDist_iff.mp hYR (e i) (e j)⟩
  have hM : IsPseudoUltraMat M :=
    ⟨fun i ↦ dist_self (e i),
     fun i j ↦ Subtype.ext (dist_comm (e i) (e j)),
     fun i j k ↦ dist_triangle_max (e i) (e j) (e k)⟩
  refine ⟨n, M, hM, ?_⟩
  let instPM : PseudoMetricSpace (Fin (n + 1)) := finPseudoMetricSpace hR hM
  let instTop : TopologicalSpace (Fin (n + 1)) := instPM.toUniformSpace.toTopologicalSpace
  let instSetoid : Setoid (Fin (n + 1)) := @inseparableSetoid (Fin (n + 1)) instTop
  let Z := @SeparationQuotient (Fin (n + 1)) instTop
  let instMZ : MetricSpace Z := @SeparationQuotient.instMetricSpace (Fin (n + 1)) instPM
  let instU : @IsUltrametricDist Z instMZ.toDist :=
    ⟨by rintro ⟨i⟩ ⟨j⟩ ⟨k⟩; exact hM.2.2 i j k⟩
  let instFinZ : Finite Z := Finite.of_surjective _ Quot.exists_rep
  let instCompZ : @CompactSpace Z instMZ.toUniformSpace.toTopologicalSpace :=
    @Finite.compactSpace Z instMZ.toUniformSpace.toTopologicalSpace instFinZ
  let instNE : Nonempty Z :=
    ⟨@SeparationQuotient.mk (Fin (n + 1)) instTop 0⟩
  have heq_f : finUltraSpace hR hM =
      @toUltrametricGHSpace R Z instMZ instCompZ instNE instU
        ((@isRValuedDist_iff R Z instMZ.toDist).mpr (by rintro ⟨i⟩ ⟨j⟩; exact (M i j).2)) := rfl
  rw [heq_f, toUltrametricGHSpace_eq_iff]
  refine ⟨{
    toFun := fun y ↦ @SeparationQuotient.mk (Fin (n + 1)) instTop (e.symm y)
    invFun := @Quot.lift (Fin (n + 1)) instSetoid.r Y e fun i j h ↦ by
      have hmk : @SeparationQuotient.mk (Fin (n + 1)) instTop i =
          @SeparationQuotient.mk (Fin (n + 1)) instTop j :=
        @Quot.sound (Fin (n + 1)) instSetoid i j h
      have h0 : (M i j).1 = 0 := by
        change @dist Z instMZ.toDist
          (@SeparationQuotient.mk (Fin (n + 1)) instTop i)
          (@SeparationQuotient.mk (Fin (n + 1)) instTop j) = 0
        rw [← hmk, @dist_self Z instMZ.toPseudoMetricSpace]
      exact dist_eq_zero.mp h0
    left_inv := fun y ↦ e.apply_symm_apply y
    right_inv := by
      refine Quot.ind fun i ↦ ?_
      exact @Quot.sound (Fin (n + 1)) instSetoid _ _ (by
        simp only [e.symm_apply_apply]
        exact instSetoid.refl i)
    isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦ by
      change dist (e (e.symm y₁)) (e (e.symm y₂)) = dist y₁ y₂
      simp }⟩

end FiniteMatrices

/-- **Theorem `thm:univ4` (3) (`Unique.tex`, lines 1678–1684)**:
When `R` is countable, `(U_R, NA)` is separable. -/
theorem separableSpace_ultrametricGHSpace_of_countable {R : Set ℝ} (hR : IsRangeSet R)
    (hR_cnt : R.Countable) :
    @TopologicalSpace.SeparableSpace (UltrametricGHSpace R)
      (metricSpaceUltrametricGHSpace hR).toUniformSpace.toTopologicalSpace := by
  classical
  let instCnt : Countable R := hR_cnt.to_subtype
  let D : Set (UltrametricGHSpace R) :=
    ⋃ (n : ℕ) (M : Fin (n + 1) → Fin (n + 1) → R) (hM : IsPseudoUltraMat M),
      {finUltraSpace hR hM}
  have hD_cnt : D.Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun M ↦
      Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  refine @TopologicalSpace.SeparableSpace.mk _
    (metricSpaceUltrametricGHSpace hR).toUniformSpace.toTopologicalSpace ⟨D, hD_cnt, fun p ↦ ?_⟩
  rw [@Metric.mem_closure_iff _ (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace]
  intro ε hε
  let gP : GromovHausdorff.GHSpace := p.1
  let X := gP.Rep
  obtain ⟨F_set, -, hF_fin, hF⟩ :=
    _root_.finite_cover_balls_of_compact (isCompact_univ : IsCompact (Set.univ : Set X))
      (half_pos hε)
  let F := hF_fin.toFinset
  let Y := (F : Set X)
  have hY_ne : Nonempty Y := by
    let x₀ : X := Classical.arbitrary X
    obtain ⟨y₀, hy₀F, _⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x₀))
    exact ⟨⟨y₀, hF_fin.mem_toFinset.mpr hy₀F⟩⟩
  have hYR : IsRValuedDist R Y := isRValuedDist_iff.mpr fun a b ↦ isRValuedDist_iff.mp p.2.2 a.1 b.1
  obtain ⟨n, M, hM, hq_eq⟩ := exists_finUltraSpace_eq hR Y hYR
  let q := toUltrametricGHSpace Y hYR
  have hqD : q ∈ D := by
    change toUltrametricGHSpace Y hYR ∈ D
    rw [hq_eq]
    simp only [D, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨n, M, hM, rfl⟩
  refine ⟨q, hqD, ?_⟩
  rw [dist_ultrametricGHSpace]
  let r := naGromovHausdorffDist p q
  have hrR : r ∈ R := naGromovHausdorffDist_mem_range hR p q
  by_cases hr_le : r ≤ ε / 2
  · exact lt_of_le_of_lt hr_le (half_lt_self hε)
  · exfalso
    push Not at hr_le
    let ImX : Set ℝ := Set.range (fun a : X × X ↦ dist a.1 a.2)
    have hImX_comp : IsCompact ImX := isCompact_range continuous_dist
    let S_sub : Set ℝ := ImX ∩ Set.Iic (ε / 2)
    have hS_sub_comp : IsCompact S_sub := hImX_comp.inter_right isClosed_Iic
    have hS_sub_ne : S_sub.Nonempty :=
      ⟨0, ⟨(Classical.arbitrary X, Classical.arbitrary X), dist_self _⟩, (half_pos hε).le⟩
    let r₀ := sSup S_sub
    have hr₀_mem : r₀ ∈ S_sub := hS_sub_comp.sSup_mem hS_sub_ne
    have hr₀R : r₀ ∈ R := by
      rcases hr₀_mem.1 with ⟨a, ha⟩
      rw [← ha]
      exact isRValuedDist_iff.mp p.2.2 a.1 a.2
    have hr₀_lt_r : r₀ < r := lt_of_le_of_lt hr₀_mem.2 hr_le
    have hY_dense : ∀ x : X, ∃ y : Y, dist y.1 x ≤ r₀ := by
      intro x
      obtain ⟨y, hyF, hy_ball⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
      refine ⟨⟨y, hF_fin.mem_toFinset.mpr hyF⟩, ?_⟩
      have hyx_le : dist y x ≤ ε / 2 := by
        rw [dist_comm]
        exact (Metric.mem_ball.mp hy_ball).le
      exact le_csSup hS_sub_comp.bddAbove ⟨⟨(y, x), rfl⟩, hyx_le⟩
    obtain ⟨eqY⟩ := toUltrametricGHSpace_rep_isometryEquiv Y hYR
    let e1 : BallQuotient q.1.Rep (hR.nonneg hr₀R) ≃ᵢ BallQuotient Y (hR.nonneg hr₀R) :=
      BallQuotient.congr eqY (hR.nonneg hr₀R)
    let e2 : BallQuotient Y (hR.nonneg hr₀R) ≃ᵢ BallQuotient X (hR.nonneg hr₀R) :=
      BallQuotient.ofIsometryDense (hR.nonneg hr₀R) Subtype.val
        (Isometry.of_dist_eq fun _ _ ↦ rfl) hY_dense
    have hcontra := ((naGromovHausdorffDist_eq_iff hR p q hrR).mp rfl).2 r₀ hr₀R hr₀R hr₀_lt_r
    exact hcontra.false (e1.trans e2).symm

/-- **Theorem `thm:univ4` (3) (`Unique.tex`, lines 1678–1684)**:
`(U_R, NA)` is complete for every range set `R`. -/
theorem completeSpace_ultrametricGHSpace {R : Set ℝ} (hR : IsRangeSet R) :
    @CompleteSpace (UltrametricGHSpace R)
      (metricSpaceUltrametricGHSpace hR).toUniformSpace := by
  classical
  refine @Metric.complete_of_cauchySeq_tendsto _
    (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace fun u hu ↦ ?_
  let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ by dsimp [s]; positivity
  have hs : ∀ k : ℕ, 0 ≤ s k := fun k ↦ (hs_pos k).le
  have hs_antitone : Antitone s := fun a b hab ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hab 1)
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      naGromovHausdorffDist (u m) (u n) < s (k + 1) := by
    intro k
    obtain ⟨N, hN⟩ :=
      (@Metric.cauchySeq_iff (UltrametricGHSpace R) ℕ
        (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace _ _ _).mp hu
        (s (k + 1)) (hs_pos (k + 1))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [← dist_ultrametricGHSpace hR]
    exact hN m hm n hn
  let φ : ℕ → ℕ := Nat.rec (hN_ex 0).choose
    (fun k prev ↦ max (prev + 1) (max (hN_ex k).choose (hN_ex (k + 1)).choose))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_ge : ∀ k : ℕ, (hN_ex k).choose ≤ φ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ m => exact (le_max_right _ _).trans (le_max_right _ _)
  have hφ_succ_ge : ∀ k : ℕ, (hN_ex k).choose ≤ φ (k + 1) := fun k ↦
    (le_max_left _ _).trans (le_max_right _ _)
  let v : ℕ → UltrametricGHSpace R := fun k ↦ u (φ k)
  let B : ℕ → Type := fun k ↦ BallQuotient (v k).1.Rep (hs k)
  have helift_ex : ∀ k : ℕ, ∃ e : B (k + 1) ≃ᵢ BallQuotient (v k).1.Rep (hs (k + 1)), True := by
    intro k
    have hstep : naGromovHausdorffDist (v (k + 1)) (v k) < s (k + 1) :=
      (hN_ex k).choose_spec (φ (k + 1)) (hφ_succ_ge k) (φ k) (hφ_ge k)
    let rk := naGromovHausdorffDist (v (k + 1)) (v k)
    have hrkR : rk ∈ R := naGromovHausdorffDist_mem_range hR (v (k + 1)) (v k)
    have hrk_le : rk ≤ s (k + 1) := hstep.le
    obtain ⟨erk⟩ :=
      (naGromovHausdorffDist_le_iff_ballQuotient_iso hR (v (k + 1)) (v k) hrkR).mp le_rfl
    exact ⟨BallQuotient.liftIsoOfLe (hR.nonneg hrkR) (hs (k + 1)) hrk_le erk, trivial⟩
  choose elift _ using helift_ex
  let π : ∀ k : ℕ, B (k + 1) → B k := fun k b ↦
    BallQuotient.projOfLe (hs (k + 1)) (hs k) (hs_antitone (Nat.le_succ k)) (elift k b)
  have hπ_surj : ∀ k : ℕ, Function.Surjective (π k) := by
    intro k b
    obtain ⟨y, rfl⟩ := BallQuotient.exists_rep (hs k) b
    refine ⟨(elift k).symm (BallQuotient.mk (hs (k + 1)) y), ?_⟩
    dsimp [π, BallQuotient.projOfLe]
    rw [(elift k).apply_symm_apply, BallQuotient.lift_mk]
  have hπ_dist : ∀ (k : ℕ) (a b : B (k + 1)),
      dist (π k a) (π k b) = if dist a b ≤ s k then 0 else dist a b := by
    intro k a b
    dsimp [π]
    rw [BallQuotient.dist_projOfLe, (elift k).dist_eq]
  let Z : Type := { x : ∀ k : ℕ, B k // ∀ k : ℕ, π k (x (k + 1)) = x k }
  let dZ : Z → Z → ℝ := fun x y ↦
    if h : ∃ k : ℕ, x.1 k ≠ y.1 k then dist (x.1 (Nat.find h)) (y.1 (Nat.find h)) else 0
  have hdZ_stable : ∀ (x y : Z) (k₀ : ℕ), x.1 k₀ ≠ y.1 k₀ →
      ∀ m : ℕ, k₀ ≤ m → x.1 m ≠ y.1 m ∧ dist (x.1 m) (y.1 m) = dist (x.1 k₀) (y.1 k₀) := by
    intro x y k₀ hk₀ m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => exact ⟨hk₀, rfl⟩
    | succ d ih =>
      obtain ⟨hne_d, hdist_d⟩ := ih (Nat.le_add_right k₀ d)
      have hne_succ : x.1 (k₀ + (d + 1)) ≠ y.1 (k₀ + (d + 1)) := by
        intro heq'
        apply hne_d
        have hx_eq' : x.1 (k₀ + d + 1) = y.1 (k₀ + d + 1) := by
          have hidx : k₀ + d + 1 = k₀ + (d + 1) := Nat.add_assoc k₀ d 1
          rw [hidx]
          exact heq'
        rw [← x.2 (k₀ + d), ← y.2 (k₀ + d), hx_eq']
      have hgt_s : s (k₀ + d) < dist (x.1 (k₀ + d)) (y.1 (k₀ + d)) :=
        BallQuotient.dist_gt_of_ne (hs (k₀ + d)) hne_d
      have hπ_eq : dist (x.1 (k₀ + d)) (y.1 (k₀ + d)) =
          if dist (x.1 (k₀ + (d + 1))) (y.1 (k₀ + (d + 1))) ≤ s (k₀ + d) then 0
          else dist (x.1 (k₀ + (d + 1))) (y.1 (k₀ + (d + 1))) := by
        have hidx : k₀ + d + 1 = k₀ + (d + 1) := Nat.add_assoc k₀ d 1
        rw [← x.2 (k₀ + d), ← y.2 (k₀ + d), hπ_dist, hidx]
      have hnot_le : ¬ dist (x.1 (k₀ + (d + 1))) (y.1 (k₀ + (d + 1))) ≤ s (k₀ + d) := by
        intro hle
        rw [hπ_eq, ite_eq_left hle] at hgt_s
        linarith [hs (k₀ + d)]
      rw [hπ_eq, ite_eq_right hnot_le] at hdist_d
      exact ⟨hne_succ, hdist_d⟩
  have hdZ_of_ne : ∀ (x y : Z) (k : ℕ), x.1 k ≠ y.1 k → dist (x.1 k) (y.1 k) = dZ x y := by
    intro x y k hne
    have hex : ∃ m : ℕ, x.1 m ≠ y.1 m := ⟨k, hne⟩
    dsimp [dZ]
    rw [dite_eq_left hex]
    exact (hdZ_stable x y (Nat.find hex) (Nat.find_spec hex) k (Nat.find_min' hex hne)).2
  have hdZ_le_iff : ∀ (x y : Z) (k : ℕ), dZ x y ≤ s k ↔ x.1 k = y.1 k := by
    intro x y k
    constructor
    · intro hle
      by_contra hne
      have hgt := BallQuotient.dist_gt_of_ne (hs k) hne
      rw [hdZ_of_ne x y k hne] at hgt
      linarith
    · intro heq
      by_cases hex : ∃ m : ℕ, x.1 m ≠ y.1 m
      · dsimp [dZ]
        rw [dite_eq_left hex]
        let k₀ := Nat.find hex
        have hk_lt_k₀ : k < k₀ := by
          by_contra! hle_k
          exact (hdZ_stable x y k₀ (Nat.find_spec hex) k hle_k).1 heq
        obtain ⟨m₀, hm₀⟩ :=
          Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk_lt_k₀))
        have hkm₀ : k ≤ m₀ := by omega
        have hlt_k₀ : m₀ < k₀ := by omega
        have heq_m₀ : x.1 m₀ = y.1 m₀ :=
          Classical.not_not.mp (Nat.find_min hex hlt_k₀)
        have hπ0 : dist (π m₀ (x.1 (m₀ + 1))) (π m₀ (y.1 (m₀ + 1))) = 0 := by
          rw [x.2 m₀, y.2 m₀, heq_m₀, dist_self]
        rw [hπ_dist] at hπ0
        split_ifs at hπ0 with hle_m₀
        · have hle_k₀ : dist (x.1 k₀) (y.1 k₀) ≤ s m₀ := by
            rw [hm₀]
            exact hle_m₀
          exact hle_k₀.trans (hs_antitone hkm₀)
        · exfalso
          have hne_succ : x.1 (m₀ + 1) ≠ y.1 (m₀ + 1) := by
            have hspec := Nat.find_spec hex
            change x.1 k₀ ≠ y.1 k₀ at hspec
            rwa [hm₀] at hspec
          have hgt_m₀ :=
            @BallQuotient.dist_gt_of_ne (v (m₀ + 1)).1.Rep inferInstance (v (m₀ + 1)).2.1
              (s (m₀ + 1)) (hs (m₀ + 1)) (x.1 (m₀ + 1)) (y.1 (m₀ + 1)) hne_succ
          linarith [hs (m₀ + 1)]
      · dsimp [dZ]
        rw [dite_eq_right hex]
        exact hs k
  have hdZ_nonneg : ∀ x y : Z, 0 ≤ dZ x y := by
    intro x y
    dsimp [dZ]
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  have hdist_le_dZ : ∀ (x y : Z) (k : ℕ), dist (x.1 k) (y.1 k) ≤ dZ x y := by
    intro x y k
    by_cases hne : x.1 k ≠ y.1 k
    · rw [hdZ_of_ne x y k hne]
    · push Not at hne
      rw [hne, dist_self]
      exact hdZ_nonneg x y
  have hdZ_tri_max : ∀ x y z : Z, dZ x z ≤ max (dZ x y) (dZ y z) := by
    intro x y z
    by_cases hex : ∃ k : ℕ, x.1 k ≠ z.1 k
    · obtain ⟨k, hne⟩ := hex
      rw [← hdZ_of_ne x z k hne]
      exact (dist_triangle_max (x.1 k) (y.1 k) (z.1 k)).trans
        (max_le_max (hdist_le_dZ x y k) (hdist_le_dZ y z k))
    · dsimp [dZ]
      rw [dite_eq_right hex]
      exact le_max_of_le_left (hdZ_nonneg x y)
  have hdZ_comm : ∀ x y : Z, dZ x y = dZ y x := by
    intro x y
    by_cases hex : ∃ k : ℕ, x.1 k ≠ y.1 k
    · obtain ⟨k, hne⟩ := hex
      rw [← hdZ_of_ne x y k hne, ← hdZ_of_ne y x k (Ne.symm hne), dist_comm]
    · have hex' : ¬ ∃ k : ℕ, y.1 k ≠ x.1 k := fun ⟨k, h⟩ ↦ hex ⟨k, Ne.symm h⟩
      dsimp [dZ]
      rw [dite_eq_right hex, dite_eq_right hex']
  let instMZ : MetricSpace Z := {
    dist := dZ
    dist_self := fun x ↦ by
      dsimp [dZ]
      rw [dite_eq_right (fun ⟨_, h⟩ ↦ h rfl)]
    dist_comm := hdZ_comm
    dist_triangle := fun x y z ↦
      (hdZ_tri_max x y z).trans (max_le_add_of_nonneg (hdZ_nonneg x y) (hdZ_nonneg y z))
    eq_of_dist_eq_zero := fun {x y} h0 ↦ by
      apply Subtype.ext
      funext k
      by_contra hne
      have hgt := BallQuotient.dist_gt_of_ne (hs k) hne
      rw [hdZ_of_ne x y k hne] at hgt
      change dZ x y = 0 at h0
      linarith [hs k] }
  let instUZ : IsUltrametricDist Z := ⟨hdZ_tri_max⟩
  have hZR : IsRValuedDist R Z := by
    rw [isRValuedDist_iff]
    intro x y
    change dZ x y ∈ R
    dsimp [dZ]
    by_cases hex : ∃ m : ℕ, x.1 m ≠ y.1 m
    · rw [dite_eq_left hex]
      exact isRValuedDist_iff.mp (BallQuotient.isRValuedDist hR (v (Nat.find hex)).2.2
        (hs (Nat.find hex))) _ _
    · rw [dite_eq_right hex]
      exact hR.zero_mem
  have hproj_surj : ∀ k : ℕ, Function.Surjective (fun x : Z ↦ x.1 k) := by
    intro k b₀
    let up : ∀ m : ℕ, B (k + m) := Nat.rec b₀ (fun m prev ↦ (hπ_surj (k + m) prev).choose)
    have hup_step : ∀ m : ℕ, π (k + m) (up (m + 1)) = up m :=
      fun m ↦ (hπ_surj (k + m) (up m)).choose_spec
    let down : ∀ (d : ℕ) (bd : B d) (m : ℕ), m ≤ d → B m :=
      Nat.rec (fun bd m hm ↦ (Nat.eq_zero_of_le_zero hm).symm ▸ bd)
        (fun d ih bd m hm ↦
          if hmd : m ≤ d then ih (π d bd) m hmd
          else (by omega : m = d + 1) ▸ bd)
    have hdown_self : ∀ (d : ℕ) (bd : B d), down d bd d le_rfl = bd := by
      intro d bd
      cases d with
      | zero => rfl
      | succ d =>
        change (if h : d + 1 ≤ d then down d (π d bd) (d + 1) h else _) = bd
        rw [dite_eq_right (Nat.not_succ_le_self d)]
    have hdown_step : ∀ (d : ℕ) (bd : B d) (m : ℕ) (hm : m + 1 ≤ d),
        π m (down d bd (m + 1) hm) = down d bd m (Nat.le_of_succ_le hm) := by
      intro d
      induction d with
      | zero => intro _ _ hm; omega
      | succ d ih =>
        intro bd m hm
        have hmd' : m ≤ d := Nat.le_of_succ_le_succ hm
        have h_lhs : down (d + 1) bd (m + 1) hm =
            if hmd : m + 1 ≤ d then down d (π d bd) (m + 1) hmd
            else (by omega : m + 1 = d + 1) ▸ bd := rfl
        have h_rhs : down (d + 1) bd m (Nat.le_of_succ_le hm) = down d (π d bd) m hmd' := by
          change (if h : m ≤ d then down d (π d bd) m h else _) = down d (π d bd) m hmd'
          exact dite_eq_left hmd'
        rw [h_lhs, h_rhs]
        by_cases hmd : m + 1 ≤ d
        · rw [dite_eq_left hmd]
          exact ih (π d bd) m hmd
        · rw [dite_eq_right hmd]
          have hmeq : m = d := by omega
          rcases hmeq with rfl
          rw [hdown_self]
    let seq : ∀ n : ℕ, B n := fun n ↦
      if hnk : n ≤ k then down k b₀ n hnk
      else (by omega : k + (n - k) = n) ▸ up (n - k)
    have hseq_compat : ∀ n : ℕ, π n (seq (n + 1)) = seq n := by
      intro n
      dsimp [seq]
      by_cases hnk1 : n + 1 ≤ k
      · have hnk : n ≤ k := Nat.le_of_succ_le hnk1
        rw [dite_eq_left hnk1, dite_eq_left hnk]
        exact hdown_step k b₀ n hnk1
      · rw [dite_eq_right hnk1]
        by_cases hnk : n ≤ k
        · have hneq : n = k := by omega
          rw [dite_eq_left hnk]
          rcases hneq with rfl
          rw [hdown_self]
          have hsub : n + 1 - n = 1 := by omega
          have h1 : (by omega : n + (n + 1 - n) = n + 1) ▸ up (n + 1 - n) = up 1 := by
            generalize_proofs hp
            revert hp
            rw [hsub]
            intro _
            rfl
          rw [h1]
          exact hup_step 0
        · rw [dite_eq_right hnk]
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          have h1 : (by omega : k + (n + 1 - k) = n + 1) ▸ up (n + 1 - k) =
              (by omega : k + ((n - k) + 1) = n + 1) ▸ up ((n - k) + 1) := by
            generalize_proofs hp1 hp2
            revert hp1 hp2
            rw [hsub]
            intro _ _
            rfl
          rw [h1]
          generalize_proofs hp1 hp2
          revert hp1 hp2
          have hkn : k + (n - k) = n := by omega
          generalize n - k = d at hkn ⊢
          rcases hkn with rfl
          intro _ _
          exact hup_step d
    refine ⟨⟨seq, hseq_compat⟩, ?_⟩
    change seq k = b₀
    dsimp [seq]
    rw [dite_eq_left le_rfl, hdown_self]
  have instFinB : ∀ k : ℕ, Finite (B k) := fun k ↦
    @BallQuotient.finite_of_pos (v k).1.Rep inferInstance (v k).2.1
      inferInstance (s k) (hs_pos k)
  have instCompB : ∀ k : ℕ, CompactSpace (B k) := fun k ↦
    @Finite.compactSpace (B k) _ (instFinB k)
  have instDiscB : ∀ k : ℕ, DiscreteTopology (B k) := fun k ↦
    @Finite.instDiscreteTopology (B k) _ _ (instFinB k)
  have hZ_closed_prod : IsClosed { x : ∀ k : ℕ, B k | ∀ k : ℕ, π k (x (k + 1)) = x k } := by
    have heq : { x : ∀ k : ℕ, B k | ∀ k : ℕ, π k (x (k + 1)) = x k } =
        ⋂ k : ℕ, { x : ∀ k : ℕ, B k | π k (x (k + 1)) = x k } := by
      ext x; simp
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_eq ?_ (continuous_apply k)
    exact (@continuous_of_discreteTopology (B (k + 1)) _ (instDiscB (k + 1)) (B k) _ (π k)).comp
      (continuous_apply (k + 1))
  have hZ_comp_prod : @CompactSpace Z instTopologicalSpaceSubtype :=
    isCompact_iff_compactSpace.mp (isCompact_univ.of_isClosed_subset hZ_closed_prod
      (Set.subset_univ _))
  have hm_top_Z : instMZ.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype := by
    refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
    rw [@Metric.isOpen_iff Z instMZ.toPseudoMetricSpace, isOpen_iff_mem_nhds]
    constructor
    · intro hU x hxU
      obtain ⟨ε, hε, hball⟩ := hU x hxU
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      have hsK_lt : s K < ε := by
        dsimp [s]; rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ K by positivity]
      let V : Set Z := { y : Z | y.1 K = x.1 K }
      have hV_open : @IsOpen Z instTopologicalSpaceSubtype V :=
        (@isOpen_discrete (B K) _ (instDiscB K) {x.1 K}).preimage
          ((continuous_apply K).comp continuous_subtype_val)
      have hV_sub : V ⊆ @Metric.ball Z instMZ.toPseudoMetricSpace x ε := by
        intro y hy
        change dZ y x < ε
        exact ((hdZ_le_iff y x K).mpr hy).trans_lt hsK_lt
      exact Filter.mem_of_superset (hV_open.mem_nhds (rfl : x.1 K = x.1 K)) (hV_sub.trans hball)
    · intro hU x hxU
      have hU_nhds := hU x hxU
      rw [nhds_induced, Filter.mem_comap] at hU_nhds
      obtain ⟨W, hW_nhds, hW_sub⟩ := hU_nhds
      rw [nhds_pi, Filter.mem_pi] at hW_nhds
      obtain ⟨I, hI_fin, t, ht_nhds, hIt_sub⟩ := hW_nhds
      obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = hI_fin.toFinset.sup id := ⟨_, rfl⟩
      refine ⟨s K, hs_pos K, fun y hy ↦ hW_sub (hIt_sub fun i hi ↦ ?_)⟩
      have hy_lt : dZ y x < s K := hy
      have hiK : i ≤ K := hK_def ▸ Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hi)
      have heq_K : y.1 K = x.1 K := (hdZ_le_iff y x K).mp hy_lt.le
      have heq_i : y.1 i = x.1 i := by
        have hstep : ∀ d : ℕ, y.1 (i + d) = x.1 (i + d) → y.1 i = x.1 i := by
          intro d
          induction d with
          | zero => intro h0; simpa using h0
          | succ d ih =>
            intro hsucc
            apply ih
            have hidx : i + d + 1 = i + (d + 1) := Nat.add_assoc i d 1
            have h_step : y.1 (i + d + 1) = x.1 (i + d + 1) := by
              rw [hidx]
              exact hsucc
            calc y.1 (i + d) = π (i + d) (y.1 (i + d + 1)) := (y.2 (i + d)).symm
              _ = π (i + d) (x.1 (i + d + 1)) := congrArg (π (i + d)) h_step
              _ = x.1 (i + d) := x.2 (i + d)
        obtain ⟨d, hdK⟩ := Nat.exists_eq_add_of_le hiK
        have heq_id : y.1 (i + d) = x.1 (i + d) := by
          rw [← hdK]
          exact heq_K
        exact hstep d heq_id
      exact Eq.subst (motive := fun z ↦ z ∈ t i) heq_i.symm (mem_of_mem_nhds (ht_nhds i))
  have hZ_comp_m : @IsCompact Z instMZ.toUniformSpace.toTopologicalSpace Set.univ := by
    rw [hm_top_Z]
    exact @CompactSpace.isCompact_univ Z instTopologicalSpaceSubtype hZ_comp_prod
  let instCompZ : @CompactSpace Z instMZ.toUniformSpace.toTopologicalSpace :=
    @CompactSpace.mk Z instMZ.toUniformSpace.toTopologicalSpace hZ_comp_m
  have instNEB : Nonempty (B 0) :=
    @BallQuotient.instNonempty (v 0).1.Rep inferInstance (v 0).2.1 inferInstance (s 0) (hs 0)
  obtain ⟨z₀, _⟩ := hproj_surj 0 (Classical.arbitrary (B 0))
  let instNEZ : Nonempty Z := ⟨z₀⟩
  let z_lim : UltrametricGHSpace R :=
    @toUltrametricGHSpace R Z instMZ instCompZ instNEZ instUZ hZR
  refine ⟨z_lim, ?_⟩
  rw [@Metric.tendsto_atTop (UltrametricGHSpace R) ℕ
    (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hsK_lt : s K < ε := by
    dsimp [s]
    rw [pow_succ]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ K by positivity]
  obtain ⟨N, hN⟩ :=
    (@Metric.cauchySeq_iff (UltrametricGHSpace R) ℕ
      (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace _ _ _).mp hu
      (s K) (hs_pos K)
  refine ⟨N, fun n hn ↦ ?_⟩
  let k := max K n
  have hsk_le : s k ≤ s K := hs_antitone (le_max_left K n)
  let _ := (v k).2.1
  let e_proj : BallQuotient Z (hs k) ≃ᵢ B k := {
    toFun := BallQuotient.lift (hs k) (fun x ↦ x.1 k) fun x y h ↦ (hdZ_le_iff x y k).mp h
    invFun := fun b ↦ BallQuotient.mk (hs k) (hproj_surj k b).choose
    left_inv := by
      intro a
      induction a using BallQuotient.ind with
      | _ x =>
        rw [BallQuotient.lift_mk]
        exact BallQuotient.sound (hs k) ((hdZ_le_iff _ x k).mpr (hproj_surj k (x.1 k)).choose_spec)
    right_inv := fun b ↦ by
      rw [BallQuotient.lift_mk]
      exact (hproj_surj k b).choose_spec
    isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
      induction a using BallQuotient.ind with
      | _ x =>
        induction b using BallQuotient.ind with
        | _ y =>
          simp only [BallQuotient.lift_mk, BallQuotient.dist_mk]
          change dist (x.1 k) (y.1 k) = if dZ x y ≤ s k then 0 else dZ x y
          by_cases hxy : x.1 k = y.1 k
          · rw [hxy, dist_self, ite_eq_left ((hdZ_le_iff x y k).mpr hxy)]
          · rw [ite_eq_right (fun h ↦ hxy ((hdZ_le_iff x y k).mp h)), hdZ_of_ne x y k hxy] }
  obtain ⟨ez⟩ := @toUltrametricGHSpace_rep_isometryEquiv R Z instMZ instCompZ instNEZ instUZ hZR
  let e_rep : BallQuotient z_lim.1.Rep (hs k) ≃ᵢ BallQuotient (v k).1.Rep (hs k) :=
    (BallQuotient.congr ez (hs k)).trans e_proj
  let ImZ : Set ℝ := Set.range (fun a : z_lim.1.Rep × z_lim.1.Rep ↦ dist a.1 a.2)
  let ImVk : Set ℝ := Set.range (fun a : (v k).1.Rep × (v k).1.Rep ↦ dist a.1 a.2)
  let unionIm := ImZ ∪ ImVk
  let S_t : Set ℝ := unionIm ∩ Set.Iic (s k)
  have hS_t_comp : IsCompact S_t :=
    ((isCompact_range continuous_dist).union (isCompact_range continuous_dist)).inter_right
      isClosed_Iic
  have hS_t_ne : S_t.Nonempty :=
    ⟨0, Or.inl ⟨(Classical.arbitrary _, Classical.arbitrary _), dist_self _⟩, hs k⟩
  let tk := sSup S_t
  have htk_mem : tk ∈ S_t := hS_t_comp.sSup_mem hS_t_ne
  have htkR : tk ∈ R := by
    rcases htk_mem.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [← ha]; exact isRValuedDist_iff.mp z_lim.2.2 a.1 a.2
    · rw [← ha]; exact isRValuedDist_iff.mp (v k).2.2 a.1 a.2
  have htk_le : tk ≤ s k := htk_mem.2
  have hno : ∀ t ∈ unionIm, t ≤ s k → t ≤ tk := fun t ht htle ↦
    le_csSup hS_t_comp.bddAbove ⟨ht, htle⟩
  let _ := z_lim.2.1
  let eZ_t := BallQuotient.congrOfNoDistBetween (X := z_lim.1.Rep) (hR.nonneg htkR) (hs k) htk_le
    (fun x₁ x₂ h ↦ hno _ (Or.inl ⟨(x₁, x₂), rfl⟩) h)
  let eVk_t := BallQuotient.congrOfNoDistBetween (X := (v k).1.Rep) (hR.nonneg htkR) (hs k) htk_le
    (fun y₁ y₂ h ↦ hno _ (Or.inr ⟨(y₁, y₂), rfl⟩) h)
  have hd_vk : naGromovHausdorffDist z_lim (v k) ≤ s K :=
    ((naGromovHausdorffDist_le_iff_ballQuotient_iso hR z_lim (v k) htkR).mpr
      ⟨(eZ_t.trans e_rep).trans eVk_t.symm⟩).trans (htk_le.trans hsk_le)
  have hφk_ge : N ≤ φ k := hn.trans ((le_max_right K n).trans (hφ_mono.id_le k))
  have hd_un_vk : naGromovHausdorffDist (u n) (v k) < s K := by
    rw [← dist_ultrametricGHSpace hR]
    exact hN n hn (φ k) hφk_ge
  rw [dist_ultrametricGHSpace hR]
  have htri_u : naGromovHausdorffDist (u n) z_lim ≤
      max (naGromovHausdorffDist (u n) (v k)) (naGromovHausdorffDist (v k) z_lim) := by
    rw [← dist_ultrametricGHSpace hR, ← dist_ultrametricGHSpace hR, ← dist_ultrametricGHSpace hR]
    exact @dist_triangle_max (UltrametricGHSpace R)
      (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace
      (isUltrametricDist_ultrametricGHSpace hR) (u n) (v k) z_lim
  rw [← dist_ultrametricGHSpace hR (v k) z_lim,
    @dist_comm _ (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace,
    dist_ultrametricGHSpace hR] at htri_u
  exact lt_of_le_of_lt htri_u (max_lt (lt_trans hd_un_vk hsK_lt) (lt_of_le_of_lt hd_vk hsK_lt))

/-- **Theorem `thm:univ4` (3) (`Unique.tex`, lines 1678–1684)**:
`(U_R, NA)` is finitely $R$-ultrametric injective for every range set `R`. -/
theorem isFiniteRUltrametricInjective_ultrametricGHSpace {R : Set ℝ} (hR : IsRangeSet R) :
    @IsFiniteRUltrametricInjective R (UltrametricGHSpace R)
      (metricSpaceUltrametricGHSpace hR) := by
  classical
  let instU_Unit : IsUltrametricDist Unit := ⟨fun _ _ _ ↦ by simp⟩
  let pt : UltrametricGHSpace R :=
    toUltrametricGHSpace Unit (isRValuedDist_iff.mpr fun _ _ ↦ by
      rw [dist_self]; exact hR.zero_mem)
  refine @isFiniteRUltrametricInjective_of_onePoint R (UltrametricGHSpace R)
    (metricSpaceUltrametricGHSpace hR) ⟨pt⟩
    fun A _ _ _ _ r hrR hr_tri₁ hr_tri₂ ψ hψ ↦ ?_
  by_cases hA_emp : IsEmpty A
  · exact ⟨pt, fun a ↦ IsEmpty.elim hA_emp a⟩
  · rw [not_isEmpty_iff] at hA_emp
    by_cases hzero : ∃ a₀ : A, r a₀ = 0
    · obtain ⟨a₀, ha₀⟩ := hzero
      refine ⟨ψ a₀, fun a ↦ le_antisymm ?_ ?_⟩
      · have h1 :=
          (@Isometry.dist_eq A (UltrametricGHSpace R) _
            (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace ψ hψ a a₀).trans_le
          (hr_tri₂ a a₀)
        rw [ha₀, max_eq_left (hR.nonneg (hrR a))] at h1
        exact h1
      · have h2 := hr_tri₁ a a₀
        rw [ha₀, max_eq_left dist_nonneg,
          ← @Isometry.dist_eq A (UltrametricGHSpace R) _
            (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace ψ hψ] at h2
        exact h2
    · push Not at hzero
      have hr_pos : ∀ a : A, 0 < r a := fun a ↦
        lt_of_le_of_ne (hR.nonneg (hrR a)) (Ne.symm (hzero a))
      obtain ⟨a₀, _, ha₀_min⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
      let r_min := r a₀
      have hr_min_pos : 0 < r_min := hr_pos a₀
      have hr_min_nonneg : 0 ≤ r_min := hr_min_pos.le
      let g₀ : GromovHausdorff.GHSpace := (ψ a₀).1
      let X₀ := g₀.Rep
      have hφ_ex : ∀ a : A, ∃ φ : BallQuotient (ψ a).1.Rep (hr_pos a).le ≃ᵢ
          BallQuotient X₀ (hr_pos a).le, True := by
        intro a
        have hle : naGromovHausdorffDist (ψ a) (ψ a₀) ≤ r a := by
          have h1 : @dist (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR).toDist
              (ψ a) (ψ a₀) ≤ max (r a) (r a₀) :=
            (@Isometry.dist_eq A (UltrametricGHSpace R) _
              (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace ψ hψ a a₀).trans_le
              (hr_tri₂ a a₀)
          have hmin : r a₀ ≤ r a := ha₀_min a (Finset.mem_univ a)
          rw [max_eq_left hmin] at h1
          exact h1
        obtain ⟨φ⟩ := (naGromovHausdorffDist_le_iff_ballQuotient_iso hR (ψ a) (ψ a₀) (hrR a)).mp hle
        exact ⟨φ, trivial⟩
      choose φ _ using hφ_ex
      have hcov_ex : ∀ a : A, ∃ (F : Finset (ψ a).1.Rep),
          ∀ x : (ψ a).1.Rep, ∃ c ∈ F, dist c x < r_min := by
        intro a
        obtain ⟨S_cov, -, hS_fin, hS_cov⟩ :=
          _root_.finite_cover_balls_of_compact
            (isCompact_univ : IsCompact (Set.univ : Set (ψ a).1.Rep)) hr_min_pos
        refine ⟨hS_fin.toFinset, fun x ↦ ?_⟩
        obtain ⟨c, hcS, hcx⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ x))
        exact ⟨c, hS_fin.mem_toFinset.mpr hcS, Metric.mem_ball'.mp hcx⟩
      choose Fcov hFcov using hcov_ex
      let M : ℕ := ∑ a : A, (Fcov a).card
      let B₀ := BallQuotient X₀ hr_min_nonneg
      let q0 : B₀ := Classical.arbitrary B₀
      let Z : Type := B₀ ⊕ Fin (M + 1)
      let dZ : Z → Z → ℝ := fun u v ↦
        match u, v with
        | Sum.inl q₁, Sum.inl q₂ => dist q₁ q₂
        | Sum.inr i₁, Sum.inr i₂ => if i₁ = i₂ then 0 else r_min
        | Sum.inl q, Sum.inr _ => max r_min (dist q q0)
        | Sum.inr _, Sum.inl q => max r_min (dist q q0)
      have hdZ_ge : ∀ u v : Z, u ≠ v → r_min ≤ dZ u v := by
        rintro (q₁ | i₁) (q₂ | i₂) hne
        · exact (BallQuotient.dist_gt_of_ne hr_min_nonneg (fun h ↦ hne (congrArg Sum.inl h))).le
        · exact le_max_left _ _
        · exact le_max_left _ _
        · dsimp [dZ]
          rw [ite_eq_right (fun h ↦ hne (congrArg Sum.inr h))]
      have hdZ_nonneg : ∀ u v : Z, 0 ≤ dZ u v := by
        rintro (q₁ | i₁) (q₂ | i₂)
        · exact dist_nonneg
        · exact le_max_of_le_left hr_min_nonneg
        · exact le_max_of_le_left hr_min_nonneg
        · dsimp [dZ]; split_ifs
          · exact le_rfl
          · exact hr_min_nonneg
      have hdZ_comm : ∀ u v : Z, dZ u v = dZ v u := by
        rintro (q₁ | i₁) (q₂ | i₂)
        · exact dist_comm q₁ q₂
        · rfl
        · rfl
        · dsimp [dZ]
          by_cases h : i₁ = i₂
          · rw [ite_eq_left h, ite_eq_left h.symm]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      have hdZ_tri_max : ∀ u v w : Z, dZ u w ≤ max (dZ u v) (dZ v w) := by
        rintro (q₁ | i₁) (q₂ | i₂) (q₃ | i₃)
        · exact dist_triangle_max q₁ q₂ q₃
        · dsimp [dZ]
          exact max_le (le_max_of_le_right (le_max_left _ _))
            ((dist_triangle_max q₁ q₂ q0).trans (max_le_max le_rfl (le_max_right _ _)))
        · dsimp [dZ]
          refine (dist_triangle_max q₁ q0 q₃).trans ?_
          rw [dist_comm q0 q₃]
          exact max_le_max (le_max_right _ _) (le_max_right _ _)
        · exact le_max_of_le_left le_rfl
        · dsimp [dZ]
          refine max_le (le_max_of_le_left (le_max_left _ _)) ?_
          rw [dist_comm q₃ q0, dist_comm q₂ q0]
          exact (dist_triangle_max q0 q₂ q₃).trans (max_le_max (le_max_right _ _) le_rfl)
        · dsimp [dZ]; split_ifs
          · exact le_max_of_le_left (le_max_of_le_left hr_min_nonneg)
          · exact le_max_of_le_left (le_max_left _ _)
        · exact le_max_of_le_right le_rfl
        · dsimp [dZ]
          by_cases h12 : i₁ = i₂ <;> by_cases h23 : i₂ = i₃
          · subst h12; subst h23; simp
          · subst h12; simp [h23, hr_min_nonneg]
          · subst h23; simp [h12, hr_min_nonneg]
          · by_cases h13 : i₁ = i₃ <;> simp [h12, h23, h13, hr_min_nonneg]
      let instMZ : MetricSpace Z := {
        dist := dZ
        dist_self := by rintro (q | i) <;> simp [dZ]
        dist_comm := hdZ_comm
        dist_triangle := fun u v w ↦
          (hdZ_tri_max u v w).trans (max_le_add_of_nonneg (hdZ_nonneg u v) (hdZ_nonneg v w))
        eq_of_dist_eq_zero := fun {u v} h0 ↦ by
          by_contra hne
          have hge := hdZ_ge u v hne
          change dZ u v = 0 at h0
          linarith }
      let instUZ : IsUltrametricDist Z := ⟨hdZ_tri_max⟩
      have hZR : IsRValuedDist R Z := by
        rw [isRValuedDist_iff]
        rintro (q₁ | i₁) (q₂ | i₂)
        · exact isRValuedDist_iff.mp (BallQuotient.isRValuedDist hR (ψ a₀).2.2 hr_min_nonneg) q₁ q₂
        · change max r_min (dist q₁ q0) ∈ R
          rcases le_total r_min (dist q₁ q0) with hle | hle
          · rw [max_eq_right hle]
            exact isRValuedDist_iff.mp (BallQuotient.isRValuedDist hR (ψ a₀).2.2 hr_min_nonneg) _ _
          · rw [max_eq_left hle]; exact hrR a₀
        · change max r_min (dist q₂ q0) ∈ R
          rcases le_total r_min (dist q₂ q0) with hle | hle
          · rw [max_eq_right hle]
            exact isRValuedDist_iff.mp (BallQuotient.isRValuedDist hR (ψ a₀).2.2 hr_min_nonneg) _ _
          · rw [max_eq_left hle]; exact hrR a₀
        · change (if i₁ = i₂ then 0 else r_min) ∈ R
          split_ifs
          · exact hR.zero_mem
          · exact hrR a₀
      have instFinB₀ : Finite B₀ :=
        @BallQuotient.finite_of_pos X₀ inferInstance (ψ a₀).2.1 inferInstance r_min hr_min_pos
      have instFinZ : Finite Z := inferInstance
      let instCompZ : CompactSpace Z := @Finite.compactSpace Z _ instFinZ
      let instNEZ : Nonempty Z := ⟨Sum.inl q0⟩
      let z : UltrametricGHSpace R := toUltrametricGHSpace Z hZR
      refine ⟨z, fun a ↦ ?_⟩
      obtain ⟨ez⟩ := toUltrametricGHSpace_rep_isometryEquiv Z hZR
      have hle_ra : naGromovHausdorffDist (ψ a) z ≤ r a := by
        rw [← dist_ultrametricGHSpace hR,
          @dist_comm _ (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace,
          dist_ultrametricGHSpace hR]
        have hinl_iso : Isometry (Sum.inl : B₀ → Z) := Isometry.of_dist_eq fun _ _ ↦ rfl
        have hinl_dense : ∀ u : Z, ∃ q : B₀, dist (Sum.inl q : Z) u ≤ r a := by
          rintro (q | i)
          · exact ⟨q, by rw [dist_self]; exact (hr_pos a).le⟩
          · refine ⟨q0, ?_⟩
            change max r_min (dist q0 q0) ≤ r a
            rw [dist_self, max_eq_left hr_min_nonneg]
            exact ha₀_min a (Finset.mem_univ a)
        let e1 := BallQuotient.ofIsometryDense (hr_pos a).le (Sum.inl : B₀ → Z) hinl_iso hinl_dense
        let e2 := BallQuotient.quotientOfLe (X := X₀) hr_min_nonneg (hr_pos a).le
          (ha₀_min a (Finset.mem_univ a))
        let e_rep := ((BallQuotient.congr ez (hr_pos a).le).trans e1.symm).trans
          (e2.trans (φ a).symm)
        exact (naGromovHausdorffDist_le_iff_ballQuotient_iso hR z (ψ a) (hrR a)).mpr ⟨e_rep⟩
      change naGromovHausdorffDist (ψ a) z = r a
      refine le_antisymm hle_ra ?_
      by_cases ha_gt : r_min < r a
      · have h_aa₀ : r a ≤ naGromovHausdorffDist (ψ a) (ψ a₀) := by
          have h1 := hr_tri₁ a a₀
          rw [← @Isometry.dist_eq A (UltrametricGHSpace R) _
              (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace ψ hψ,
            dist_ultrametricGHSpace] at h1
          rcases max_cases (naGromovHausdorffDist (ψ a) (ψ a₀)) r_min with ⟨_, h⟩ | ⟨_, h⟩
          · linarith
          · exfalso; linarith
        have hza₀_lt : naGromovHausdorffDist z (ψ a₀) < r a := by
          have hle₀ : naGromovHausdorffDist z (ψ a₀) ≤ r a₀ := by
            have hinl_iso : Isometry (Sum.inl : B₀ → Z) := Isometry.of_dist_eq fun _ _ ↦ rfl
            have hinl_dense : ∀ u : Z, ∃ q : B₀, dist (Sum.inl q : Z) u ≤ r a₀ := by
              rintro (q | i)
              · exact ⟨q, by rw [dist_self]; exact hr_min_nonneg⟩
              · refine ⟨q0, ?_⟩
                change max r_min (dist q0 q0) ≤ r a₀
                rw [dist_self, max_eq_left hr_min_nonneg]
            let e1 := BallQuotient.ofIsometryDense hr_min_nonneg (Sum.inl : B₀ → Z)
              hinl_iso hinl_dense
            let e2 := BallQuotient.quotientOfLe (X := X₀) hr_min_nonneg hr_min_nonneg le_rfl
            let e_rep := ((BallQuotient.congr ez hr_min_nonneg).trans e1.symm).trans e2
            exact (naGromovHausdorffDist_le_iff_ballQuotient_iso hR z (ψ a₀) (hrR a₀)).mpr ⟨e_rep⟩
          exact lt_of_le_of_lt hle₀ ha_gt
        have htri : naGromovHausdorffDist (ψ a) (ψ a₀) ≤
            max (naGromovHausdorffDist (ψ a) z) (naGromovHausdorffDist z (ψ a₀)) :=
          @dist_triangle_max (UltrametricGHSpace R)
            (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace
            (isUltrametricDist_ultrametricGHSpace hR) (ψ a) z (ψ a₀)
        by_contra! hlt_ra
        rcases max_cases (naGromovHausdorffDist (ψ a) z) (naGromovHausdorffDist z (ψ a₀)) with
          ⟨_, h⟩ | ⟨_, h⟩
        · linarith [h_aa₀, htri, hlt_ra]
        · linarith [h_aa₀, htri, hza₀_lt]
      · have ha_eq : r a = r_min := le_antisymm (not_lt.mp ha_gt) (ha₀_min a (Finset.mem_univ a))
        by_contra! hlt_ra
        let s := naGromovHausdorffDist (ψ a) z
        have hsR : s ∈ R := naGromovHausdorffDist_mem_range hR (ψ a) z
        have hs_lt : s < r_min := ha_eq ▸ hlt_ra
        obtain ⟨e_sz⟩ := (naGromovHausdorffDist_le_iff_ballQuotient_iso hR (ψ a) z hsR).mp le_rfl
        let e_Z : BallQuotient z.1.Rep (hR.nonneg hsR) ≃ᵢ Z :=
          (BallQuotient.congr ez (hR.nonneg hsR)).trans
            (BallQuotient.equivOfSeparated (hR.nonneg hsR) fun u v huv ↦
              lt_of_lt_of_le hs_lt (hdZ_ge u v huv))
        let g : Fin (M + 1) → (ψ a).1.Rep := fun i ↦
          (BallQuotient.exists_rep (hR.nonneg hsR) (e_sz.symm (e_Z.symm (Sum.inr i)))).choose
        have hg_spec : ∀ i : Fin (M + 1),
            BallQuotient.mk (hR.nonneg hsR) (g i) = e_sz.symm (e_Z.symm (Sum.inr i)) := fun i ↦
          (BallQuotient.exists_rep (hR.nonneg hsR) (e_sz.symm (e_Z.symm (Sum.inr i)))).choose_spec
        let c : Fin (M + 1) → (ψ a).1.Rep := fun i ↦ (hFcov a (g i)).choose
        have hc_mem : ∀ i : Fin (M + 1), c i ∈ Fcov a := fun i ↦ (hFcov a (g i)).choose_spec.1
        have hc_dist : ∀ i : Fin (M + 1), dist (c i) (g i) < r_min := fun i ↦
          (hFcov a (g i)).choose_spec.2
        have hcard_lt : (Fcov a).card < Fintype.card (Fin (M + 1)) := by
          rw [Fintype.card_fin]
          have hleM : (Fcov a).card ≤ M :=
            Finset.single_le_sum (f := fun b : A ↦ (Fcov b).card)
              (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a)
          omega
        obtain ⟨i, hi, j, hj, hij, hcij⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun i _ ↦ hc_mem i)
        have hdist_g : dist (g i) (g j) = r_min := by
          have hq_dist : dist (BallQuotient.mk (hR.nonneg hsR) (g i))
              (BallQuotient.mk (hR.nonneg hsR) (g j)) = r_min := by
            rw [hg_spec i, hg_spec j, e_sz.symm.dist_eq, e_Z.symm.dist_eq]
            change (if i = j then 0 else r_min) = r_min
            rw [ite_eq_right hij]
          rw [BallQuotient.dist_mk] at hq_dist
          split_ifs at hq_dist with hle_s
          · linarith
          · exact hq_dist
        let _ := (ψ a).2.1
        have htri_g := dist_triangle_max (g i) (c i) (g j)
        rw [hcij] at htri_g
        rcases max_cases (dist (g i) (c j)) (dist (c j) (g j)) with ⟨_, h⟩ | ⟨_, h⟩
        · have hi_dist : dist (g i) (c j) < r_min := by
            rw [dist_comm, ← hcij]; exact hc_dist i
          linarith [hi_dist, htri_g]
        · linarith [hc_dist j, htri_g]

/-- **Theorem `thm:univ4` (3) (`Unique.tex`, lines 1678–1684)**:
`(U_R, NA)` is an $R$-Urysohn universal ultrametric space when `R` is countable (and complete,
$\mathscr{N}(R)$-injective for every range set `R`). -/
theorem isUrysohnUniversalUltrametric_ultrametricGHSpace {R : Set ℝ} (hR : IsRangeSet R)
    (hR_cnt : R.Countable) :
    @IsUrysohnUniversalUltrametric R (UltrametricGHSpace R)
      (metricSpaceUltrametricGHSpace hR) :=
  (@isUrysohnUniversalUltrametric_iff R (UltrametricGHSpace R)
    (metricSpaceUltrametricGHSpace hR)).mpr
    ⟨isUltrametricDist_ultrametricGHSpace hR,
     isRValuedDist_ultrametricGHSpace hR,
     separableSpace_ultrametricGHSpace_of_countable hR hR_cnt,
     completeSpace_ultrametricGHSpace hR,
     isFiniteRUltrametricInjective_ultrametricGHSpace hR⟩

end Papers.arxiv_2302_00306
