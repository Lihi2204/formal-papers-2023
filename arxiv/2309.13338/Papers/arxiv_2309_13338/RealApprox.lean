module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.TakagiFunction
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2309_13338.MainTheorems

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Real Weighted Inhomogeneous Liminf Diophantine Approximation

Specializes the abstract-rational Hausdorff dimension theory to weighted inhomogeneous real
Diophantine approximation on `[0, 1]^ι` using `Real.distToInt` and shifted rational grids on
`Set.Icc (0 : ℝ) 1` (`unitInterval`, equipped with canonical `MeasureTheory.volume`), proved under
standard Lean axioms.

## Main declarations

- **Unit-interval Ahlfors regularity and shifted rational grids**:
  `Papers.arxiv_2309_13338.val_image_ball_Icc`,
  `Papers.arxiv_2309_13338.isOpenBallAhlforsRegularWith_unitInterval`,
  `Papers.arxiv_2309_13338.totallyBounded_univ_Icc`,
  `Papers.arxiv_2309_13338.shiftedUnitIntervalRatGrid`,
  `Papers.arxiv_2309_13338.unitIntervalRatGrid`,
  `Papers.arxiv_2309_13338.halfShiftedRatGrid`,
  `Papers.arxiv_2309_13338.isMaximalSeparatedSet_shiftedUnitIntervalRatGrid`,
  `Papers.arxiv_2309_13338.isMaximalSeparatedSet_unitIntervalRatGrid`,
  `Papers.arxiv_2309_13338.isMaximalSeparatedSet_halfShiftedRatGrid`.
- **Real liminf approximation sets**:
  `Papers.arxiv_2309_13338.realLiminfApproxSet`,
  `Papers.arxiv_2309_13338.eventuallyRealLiminfApproxSet`.
- **Hausdorff dimension theorems**:
  `Papers.arxiv_2309_13338.dimH_realLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_realLiminfApproxSet_eq_ciInf`,
  `Papers.arxiv_2309_13338.dimH_eventuallyRealLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_eventuallyRealLiminfApproxSet_eq_ciInf`,
  `Papers.arxiv_2309_13338.dimH_realLiminfApproxSet_const_eq`,
  `Papers.arxiv_2309_13338.dimH_eventuallyRealLiminfApproxSet_const_eq`,
  `Papers.arxiv_2309_13338.dimH_eventuallyRealLiminfApproxSet_homogeneous_tendsto`,
  `Papers.arxiv_2309_13338.dimH_iUnion_doubleExp_eventuallyRealLiminfApproxSet`.

## Source correspondence

- `liminf_approximation.tex`: Section 1 (`\label{interesting?}`
  as `dimH_eventuallyRealLiminfApproxSet_homogeneous_tendsto`, double-exponential union remark as
  `dimH_iUnion_doubleExp_eventuallyRealLiminfApproxSet`), Section 2.1 (unit-interval rational
  systems, `\label{real_corollary}` as `dimH_realLiminfApproxSet_eq`, homogeneous/unweighted
  remark as `dimH_realLiminfApproxSet_const_eq` and `dimH_eventuallyRealLiminfApproxSet_const_eq`,
  and repaired `\label{real_corollary2}` as `dimH_eventuallyRealLiminfApproxSet_eq`).

## Formalization Notes

- In `\label{real_corollary2}`, the source states the formula for `W_n^S(τ)` (`realLiminfApproxSet`)
  under a `liminf` growth condition; the theorem holds sharply for `\widehat{W}_n^S(τ)`
  (`eventuallyRealLiminfApproxSet`), and with `Filter.limsup (cumLogRatio ...)` in place of
  `liminf` for `α_S`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

/-! ### Unit-Interval Ahlfors Regularity and Shifted Rational Grids -/

section UnitIntervalHelpers

/-- Image of an open ball in `Set.Icc (0 : ℝ) 1` under `Subtype.val`. -/
theorem val_image_ball_Icc (x : Set.Icc (0 : ℝ) 1) (r : ℝ) :
    Subtype.val '' (Metric.ball x r) = Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r) ∩ Set.Icc 0 1 := by
  ext y
  simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.mem_inter_iff,
    Set.mem_Ioo, Set.mem_Icc]
  constructor
  · rintro ⟨⟨z, hz⟩, hdist, rfl⟩
    rw [abs_sub_lt_iff] at hdist
    exact ⟨⟨by linarith, by linarith⟩, hz⟩
  · rintro ⟨⟨h1, h2⟩, hy⟩
    exact ⟨⟨y, hy⟩, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩, rfl⟩

/-- Canonical `volume` on `unitInterval` (`Set.Icc (0 : ℝ) 1`) is open-ball Ahlfors `(1, 2)`-regular
up to scale `1`. -/
theorem isOpenBallAhlforsRegularWith_unitInterval :
    IsOpenBallAhlforsRegularWith (volume : Measure unitInterval) 1 2 1 := by
  rw [isOpenBallAhlforsRegularWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun x r hr hr1 ↦ ?_⟩
  rw [unitInterval.volume_apply, val_image_ball_Icc, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · have hsub : Set.Ioo (max 0 ((x : ℝ) - r)) (min 1 ((x : ℝ) + r)) ⊆
        Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r) ∩ Set.Icc 0 1 := fun y hy ↦ by
      simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hy
      exact ⟨⟨hy.1.2, hy.2.2⟩, ⟨hy.1.1.le, hy.2.1.le⟩⟩
    have hlen : (2 : ℝ)⁻¹ * r ≤ min 1 ((x : ℝ) + r) - max 0 ((x : ℝ) - r) := by
      have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      rcases le_total 1 ((x : ℝ) + r) with hhi | hhi <;>
        rcases le_total 0 ((x : ℝ) - r) with hlo | hlo
      · rw [min_eq_left hhi, max_eq_right hlo]; linarith
      · rw [min_eq_left hhi, max_eq_left hlo]; linarith
      · rw [min_eq_right hhi, max_eq_right hlo]; linarith
      · rw [min_eq_right hhi, max_eq_left hlo]; linarith
    calc ENNReal.ofReal ((2 : ℝ)⁻¹ * r)
        ≤ ENNReal.ofReal (min 1 ((x : ℝ) + r) - max 0 ((x : ℝ) - r)) :=
          ENNReal.ofReal_le_ofReal hlen
      _ = volume (Set.Ioo (max 0 ((x : ℝ) - r)) (min 1 ((x : ℝ) + r))) :=
          Real.volume_Ioo.symm
      _ ≤ volume (Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r) ∩ Set.Icc 0 1) :=
          measure_mono hsub
  · calc volume (Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r) ∩ Set.Icc 0 1)
        ≤ volume (Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r)) := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (((x : ℝ) + r) - ((x : ℝ) - r)) := Real.volume_Ioo
      _ = ENNReal.ofReal (2 * r) := by ring_nf

/-- Total boundedness of the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
theorem totallyBounded_univ_Icc : TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
  isCompact_univ.totallyBounded

/-- Shifted rational grid `{(p + θ) / q ∈ [0, 1] : p ∈ ℤ}` on `Set.Icc (0 : ℝ) 1`. -/
def shiftedUnitIntervalRatGrid (θ : ℝ) (q : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  {x : Set.Icc (0 : ℝ) 1 | ∃ p : ℤ, (x : ℝ) = ((p : ℝ) + θ) / (q : ℝ)}

/-- Definitional unfolding of `shiftedUnitIntervalRatGrid`. -/
theorem shiftedUnitIntervalRatGrid_def (θ : ℝ) (q : ℕ) :
    shiftedUnitIntervalRatGrid θ q =
      {x : Set.Icc (0 : ℝ) 1 | ∃ p : ℤ, (x : ℝ) = ((p : ℝ) + θ) / (q : ℝ)} := by rfl

/-- Membership characterization for `shiftedUnitIntervalRatGrid`. -/
@[simp, grind =]
theorem mem_shiftedUnitIntervalRatGrid_iff {θ : ℝ} {q : ℕ} {x : Set.Icc (0 : ℝ) 1} :
    x ∈ shiftedUnitIntervalRatGrid θ q ↔
      ∃ p : ℤ, (x : ℝ) = ((p : ℝ) + θ) / (q : ℝ) := by rfl

/-- Homogeneous rational grid `{p / q ∈ [0, 1] : p ∈ ℤ}` on `Set.Icc (0 : ℝ) 1`. -/
def unitIntervalRatGrid (q : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  shiftedUnitIntervalRatGrid 0 q

/-- Definitional unfolding of `unitIntervalRatGrid`. -/
theorem unitIntervalRatGrid_def (q : ℕ) :
    unitIntervalRatGrid q = shiftedUnitIntervalRatGrid 0 q := by rfl

/-- Membership characterization for `unitIntervalRatGrid`. -/
@[simp, grind =]
theorem mem_unitIntervalRatGrid_iff {q : ℕ} {x : Set.Icc (0 : ℝ) 1} :
    x ∈ unitIntervalRatGrid q ↔ ∃ p : ℤ, (x : ℝ) = (p : ℝ) / (q : ℝ) := by
  simp [unitIntervalRatGrid_def]

/-- Half-shifted rational grid `{(p + 1 / 2) / q ∈ [0, 1] : p ∈ ℤ}` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def halfShiftedRatGrid (q : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  shiftedUnitIntervalRatGrid (1 / 2) q

/-- Definitional unfolding of `halfShiftedRatGrid`. -/
theorem halfShiftedRatGrid_def (q : ℕ) :
    halfShiftedRatGrid q = shiftedUnitIntervalRatGrid (1 / 2) q := by rfl

/-- Membership characterization for `halfShiftedRatGrid`. -/
@[simp, grind =]
theorem mem_halfShiftedRatGrid_iff {q : ℕ} {x : Set.Icc (0 : ℝ) 1} :
    x ∈ halfShiftedRatGrid q ↔ ∃ p : ℤ, (x : ℝ) = ((p : ℝ) + 1 / 2) / (q : ℝ) := by
  simp [halfShiftedRatGrid_def]

/-- For every shift `θ : ℝ` and integer `q ≥ 1`, `shiftedUnitIntervalRatGrid θ q` is a maximal
`(q : ℝ)⁻¹`-separated set on `Set.Icc (0 : ℝ) 1`. -/
theorem isMaximalSeparatedSet_shiftedUnitIntervalRatGrid (θ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    IsMaximalSeparatedSet ((q : ℝ)⁻¹) (shiftedUnitIntervalRatGrid θ q) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro x hx y hy hne
    rw [mem_shiftedUnitIntervalRatGrid_iff] at hx hy
    obtain ⟨p₁, hp₁⟩ := hx; obtain ⟨p₂, hp₂⟩ := hy
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (Subtype.ext (by rw [hp₁, hp₂, h]))
    have habs : (1 : ℝ) ≤ |(p₁ : ℝ) - (p₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hp_ne)
    rw [Subtype.dist_eq, Real.dist_eq, hp₁, hp₂,
      show ((p₁ : ℝ) + θ) / (q : ℝ) - ((p₂ : ℝ) + θ) / (q : ℝ) =
        ((p₁ : ℝ) - (p₂ : ℝ)) / (q : ℝ) by ring,
      abs_div, abs_of_pos hq_pos, inv_eq_one_div]
    exact div_le_div_of_nonneg_right habs hq_pos.le
  · set θ' : ℝ := Int.fract θ
    have hθ'_nn : 0 ≤ θ' := Int.fract_nonneg θ
    have hθ'_lt : θ' < 1 := Int.fract_lt_one θ
    set u : ℝ := (x : ℝ) * (q : ℝ)
    have hu_nn : 0 ≤ u := mul_nonneg x.2.1 hq_pos.le
    have hu_le : u ≤ (q : ℝ) := mul_le_of_le_one_left hq_pos.le x.2.2
    have hchoose : ∃ p' : ℤ, 0 ≤ (p' : ℝ) + θ' ∧ (p' : ℝ) + θ' ≤ (q : ℝ) ∧
        |(p' : ℝ) + θ' - u| < 1 := by
      by_cases hu_lt : u < θ'
      · refine ⟨0, by rw [Int.cast_zero, zero_add]; exact hθ'_nn,
          by rw [Int.cast_zero, zero_add]; exact hθ'_lt.le.trans hq_ge, ?_⟩
        rw [Int.cast_zero, zero_add, abs_of_pos (sub_pos.mpr hu_lt)]; linarith
      · push Not at hu_lt
        set p' : ℤ := ⌊u - θ'⌋
        have hp'_nn : 0 ≤ (p' : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (sub_nonneg.mpr hu_lt)
        have hp'_le : (p' : ℝ) ≤ u - θ' := Int.floor_le _
        have hlt_add : u - θ' < (p' : ℝ) + 1 := Int.lt_floor_add_one _
        refine ⟨p', by linarith, by linarith, ?_⟩
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    obtain ⟨p', hp'_nn, hp'_le, hp'_dist⟩ := hchoose
    let p : ℤ := p' - ⌊θ⌋
    have hp_eq : (p : ℝ) + θ = (p' : ℝ) + θ' := by
      have hfr : (⌊θ⌋ : ℝ) + θ' = θ := Int.floor_add_fract θ
      simp only [p, Int.cast_sub]; linarith
    refine ⟨⟨((p' : ℝ) + θ') / (q : ℝ),
      ⟨div_nonneg hp'_nn hq_pos.le, (div_le_one hq_pos).mpr hp'_le⟩⟩, ⟨p, by rw [hp_eq]⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, inv_eq_one_div,
      show ((p' : ℝ) + θ') / (q : ℝ) - (x : ℝ) = ((p' : ℝ) + θ' - u) / (q : ℝ) by
        simp only [u]; field_simp [hq_pos.ne'],
      abs_div, abs_of_pos hq_pos]
    exact div_lt_div_of_pos_right hp'_dist hq_pos

/-- For `q ≥ 1`, `unitIntervalRatGrid q` is maximal `(q : ℝ)⁻¹`-separated on `Set.Icc (0 : ℝ) 1`. -/
theorem isMaximalSeparatedSet_unitIntervalRatGrid {q : ℕ} (hq : 1 ≤ q) :
    IsMaximalSeparatedSet ((q : ℝ)⁻¹) (unitIntervalRatGrid q) := by
  rw [unitIntervalRatGrid_def]
  exact isMaximalSeparatedSet_shiftedUnitIntervalRatGrid 0 hq

/-- For `q ≥ 1`, `halfShiftedRatGrid q` is maximal `(q : ℝ)⁻¹`-separated on `Set.Icc (0 : ℝ) 1`. -/
theorem isMaximalSeparatedSet_halfShiftedRatGrid {q : ℕ} (hq : 1 ≤ q) :
    IsMaximalSeparatedSet ((q : ℝ)⁻¹) (halfShiftedRatGrid q) := by
  rw [halfShiftedRatGrid_def]
  exact isMaximalSeparatedSet_shiftedUnitIntervalRatGrid (1 / 2) hq

end UnitIntervalHelpers

/-! ### Weighted Inhomogeneous Real Liminf Approximation Sets -/

section RealApproxSets

/-- Weighted inhomogeneous real liminf approximation set `W_n^S(τ)` on `[0, 1]^ι`: points `x`
satisfying `‖S j * x i - θ j i‖ < (S j) ^ (-τ i)` for all `j : ℕ` and `i : ι`. -/
noncomputable def realLiminfApproxSet {ι : Type*} (S : ℕ → ℕ) (θ : ℕ → ι → ℝ)
    (τ : ι → ℝ) : Set (ι → Set.Icc (0 : ℝ) 1) :=
  {x | ∀ j : ℕ, ∀ i : ι, Real.distToInt ((S j : ℝ) * (x i : ℝ) - θ j i) < (S j : ℝ) ^ (-τ i)}

/-- Definitional unfolding of `realLiminfApproxSet`. -/
theorem realLiminfApproxSet_def {ι : Type*} (S : ℕ → ℕ) (θ : ℕ → ι → ℝ) (τ : ι → ℝ) :
    realLiminfApproxSet S θ τ =
      {x : ι → Set.Icc (0 : ℝ) 1 | ∀ j : ℕ, ∀ i : ι,
        Real.distToInt ((S j : ℝ) * (x i : ℝ) - θ j i) < (S j : ℝ) ^ (-τ i)} := by rfl

/-- Membership characterization for `realLiminfApproxSet`. -/
@[simp, grind =]
theorem mem_realLiminfApproxSet_iff {ι : Type*} {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ}
    {x : ι → Set.Icc (0 : ℝ) 1} :
    x ∈ realLiminfApproxSet S θ τ ↔
      ∀ j : ℕ, ∀ i : ι,
        Real.distToInt ((S j : ℝ) * (x i : ℝ) - θ j i) < (S j : ℝ) ^ (-τ i) := by rfl

/-- Eventually-liminf weighted inhomogeneous real approximation set `\widehat{W}_n^S(τ)` on
`[0, 1]^ι`: points `x` satisfying `‖S j * x i - θ j i‖ < (S j) ^ (-τ i)` for all sufficiently
large `j : ℕ` and all `i : ι`. -/
noncomputable def eventuallyRealLiminfApproxSet {ι : Type*} (S : ℕ → ℕ) (θ : ℕ → ι → ℝ)
    (τ : ι → ℝ) : Set (ι → Set.Icc (0 : ℝ) 1) :=
  {x | ∀ᶠ j in Filter.atTop,
    ∀ i : ι, Real.distToInt ((S j : ℝ) * (x i : ℝ) - θ j i) < (S j : ℝ) ^ (-τ i)}

/-- Definitional unfolding of `eventuallyRealLiminfApproxSet`. -/
theorem eventuallyRealLiminfApproxSet_def {ι : Type*} (S : ℕ → ℕ) (θ : ℕ → ι → ℝ)
    (τ : ι → ℝ) :
    eventuallyRealLiminfApproxSet S θ τ =
      {x : ι → Set.Icc (0 : ℝ) 1 | ∀ᶠ j in Filter.atTop,
        ∀ i : ι, Real.distToInt ((S j : ℝ) * (x i : ℝ) - θ j i) < (S j : ℝ) ^ (-τ i)} := by rfl

/-- Membership characterization for `eventuallyRealLiminfApproxSet`. -/
@[simp, grind =]
theorem mem_eventuallyRealLiminfApproxSet_iff {ι : Type*} {S : ℕ → ℕ} {θ : ℕ → ι → ℝ}
    {τ : ι → ℝ} {x : ι → Set.Icc (0 : ℝ) 1} :
    x ∈ eventuallyRealLiminfApproxSet S θ τ ↔
      ∀ᶠ j in Filter.atTop,
        ∀ i : ι, Real.distToInt ((S j : ℝ) * (x i : ℝ) - θ j i) < (S j : ℝ) ^ (-τ i) := by rfl

/-- Every point of `realLiminfApproxSet S θ τ` lies in `eventuallyRealLiminfApproxSet S θ τ`. -/
theorem realLiminfApproxSet_subset_eventuallyRealLiminfApproxSet {ι : Type*}
    (S : ℕ → ℕ) (θ : ℕ → ι → ℝ) (τ : ι → ℝ) :
    realLiminfApproxSet S θ τ ⊆ eventuallyRealLiminfApproxSet S θ τ :=
  fun _ hx ↦ Filter.Eventually.of_forall (mem_realLiminfApproxSet_iff.mp hx)

private lemma one_le_of_one_lt_natCast {q : ℕ} (hq : 1 < (q : ℝ)) : 1 ≤ q :=
  Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hq; norm_num at hq

private lemma distToInt_lt_of_mem_shiftedBall {q : ℕ} (hq : 1 ≤ q) {θ τ : ℝ}
    {x p : Set.Icc (0 : ℝ) 1} (hp : p ∈ shiftedUnitIntervalRatGrid θ q)
    (hx : dist x p < (q : ℝ) ^ (-(τ + 1))) :
    Real.distToInt ((q : ℝ) * (x : ℝ) - θ) < (q : ℝ) ^ (-τ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  obtain ⟨z, hz⟩ := mem_shiftedUnitIntervalRatGrid_iff.mp hp
  have hmul : |(q : ℝ) * (x : ℝ) - θ - (z : ℝ)| < (q : ℝ) * (q : ℝ) ^ (-(τ + 1)) := by
    have heq : |(q : ℝ) * (x : ℝ) - θ - (z : ℝ)| = (q : ℝ) * dist x p := by
      rw [Subtype.dist_eq, Real.dist_eq, hz, ← abs_of_pos hq_pos, ← abs_mul, abs_of_pos hq_pos]
      congr 1; field_simp [hq_pos.ne']; ring
    rw [heq]; exact mul_lt_mul_of_pos_left hx hq_pos
  have hrpow : (q : ℝ) * (q : ℝ) ^ (-(τ + 1)) = (q : ℝ) ^ (-τ) := by
    have hq1 : (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    conv_lhs => lhs; rw [hq1]
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  rw [Real.distToInt_def]
  exact (round_le ((q : ℝ) * (x : ℝ) - θ) z).trans_lt (hmul.trans_eq hrpow)

private lemma mem_coordLayer_of_distToInt_lt_of_interior {q : ℕ} (hq : 1 ≤ q) {θ τ : ℝ}
    {x : Set.Icc (0 : ℝ) 1} (hr : (q : ℝ) ^ (-(τ + 1)) ≤ min (x : ℝ) (1 - (x : ℝ)))
    (hdist : Real.distToInt ((q : ℝ) * (x : ℝ) - θ) < (q : ℝ) ^ (-τ)) :
    x ∈ coordLayer (fun _ : ℕ ↦ (q : ℝ)) (fun _ ↦ shiftedUnitIntervalRatGrid θ q) 0 (τ + 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let z : ℤ := round ((q : ℝ) * (x : ℝ) - θ)
  have hz_lt : |(q : ℝ) * (x : ℝ) - θ - (z : ℝ)| < (q : ℝ) ^ (-τ) := by
    simpa only [Real.distToInt_def] using hdist
  have hdiv_lt : |(x : ℝ) - ((z : ℝ) + θ) / (q : ℝ)| < (q : ℝ) ^ (-(τ + 1)) := by
    have heq : |(x : ℝ) - ((z : ℝ) + θ) / (q : ℝ)| =
        |(q : ℝ) * (x : ℝ) - θ - (z : ℝ)| / (q : ℝ) := by
      rw [← abs_of_pos hq_pos, ← abs_div, abs_of_pos hq_pos]
      congr 1; field_simp [hq_pos.ne']; ring
    have hrpow : (q : ℝ) ^ (-τ) / (q : ℝ) = (q : ℝ) ^ (-(τ + 1)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 1; ring
    rw [heq, ← hrpow]; exact div_lt_div_of_pos_right hz_lt hq_pos
  have hp_mem : ((z : ℝ) + θ) / (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [abs_sub_lt_iff] at hdiv_lt
    exact ⟨by linarith [hr.trans (min_le_left _ _)], by linarith [hr.trans (min_le_right _ _)]⟩
  refine mem_coordLayer_iff.mpr ⟨⟨((z : ℝ) + θ) / (q : ℝ), hp_mem⟩, ⟨z, rfl⟩, ?_⟩
  simpa only [Subtype.dist_eq, Real.dist_eq] using hdiv_lt

private lemma eventuallyLiminfApproxSet_subset_eventuallyReal {ι : Type*}
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ}
    (hS_ev : ∀ᶠ j in Filter.atTop, 1 < (S j : ℝ)) :
    eventuallyLiminfApproxSet (fun j : ℕ ↦ (S j : ℝ))
      (fun i j ↦ shiftedUnitIntervalRatGrid (θ j i) (S j)) id (fun i ↦ τ i + 1) ⊆
      eventuallyRealLiminfApproxSet S θ τ := by
  intro x hx
  rw [mem_eventuallyLiminfApproxSet_iff] at hx
  rw [mem_eventuallyRealLiminfApproxSet_iff]
  filter_upwards [hx, hS_ev] with j hj hSj i
  obtain ⟨p, hp, hxp⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp hj) i)
  exact distToInt_lt_of_mem_shiftedBall (one_le_of_one_lt_natCast hSj) hp hxp

end RealApproxSets

/-! ### Explicit Dimension Formulas and Face-Projection Monotonicity -/

section FormulaHelpers

private lemma finset_inf'_eq_ciInf {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = ⨅ k : ι, f k := by
  symm
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun k ↦ Finset.inf'_le f (Finset.mem_univ k)) fun w hw ↦ ?_
  obtain ⟨k, _, hk⟩ := (Finset.inf'_lt_iff Finset.univ_nonempty).mp hw
  exact ⟨k, hk⟩

/-- Rewrites `liminfDimFormula (fun _ ↦ 1) (fun i ↦ τ i + 1) α` into its `≤`-filtered infimum
form. -/
theorem liminfDimFormula_one_add_one_eq_ciInf {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ι → ℝ) (α : ℝ) :
    liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1) α =
      ⨅ k : ι, ((Fintype.card ι : ℝ) - α * ∑ i, τ i +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ k), (τ k - τ i)) / (τ k + 1) := by
  rw [liminfDimFormula_def, finset_inf'_eq_ciInf]
  refine iInf_congr fun k ↦ ?_
  simp only [liminfDimTerm_def, add_sub_cancel_right, add_sub_add_right_eq_sub, mul_one,
    add_le_add_iff_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
    inv_mul_eq_div]

/-- Rewrites `liminfDimFormula (fun _ ↦ 1) (fun i ↦ τ i + 1) α` into its `<`-filtered infimum
form. -/
theorem liminfDimFormula_one_add_one_eq_ciInf_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ι → ℝ) (α : ℝ) :
    liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1) α =
      ⨅ k : ι, ((Fintype.card ι : ℝ) - α * ∑ i, τ i +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k), (τ k - τ i)) / (τ k + 1) := by
  rw [liminfDimFormula_def, finset_inf'_eq_ciInf]
  refine iInf_congr fun k ↦ ?_
  simp only [liminfDimTerm_eq_lt, add_sub_cancel_right, add_sub_add_right_eq_sub, mul_one,
    add_lt_add_iff_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
    inv_mul_eq_div]

/-- Simplifies `liminfDimFormula (fun _ ↦ 1) (fun _ ↦ t + 1) α` to
`((Fintype.card ι : ℝ) / (t + 1)) * (1 - α * t)`. -/
theorem liminfDimFormula_one_add_one_const {ι : Type*} [Fintype ι] [Nonempty ι] (t α : ℝ) :
    liminfDimFormula (fun _ : ι ↦ 1) (fun _ ↦ t + 1) α =
      ((Fintype.card ι : ℝ) / (t + 1)) * (1 - α * t) := by
  rw [liminfDimFormula_const_tau]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, add_sub_cancel_right]

private lemma sum_filter_le_eq_sum_max {κ : Type*} [Fintype κ] (f : κ → ℝ) (t : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ f j ≤ t), (t - f j) = ∑ j : κ, max (t - f j) 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ f j ≤ t)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ f j ≤ t), max (t - f j) 0 =
      ∑ j ∈ Finset.univ.filter (fun j ↦ f j ≤ t), (t - f j) :=
    Finset.sum_congr rfl fun j hj ↦ max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hj).2)
  have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ f j ≤ t), max (t - f j) 0 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ max_eq_right (by linarith [not_le.mp (Finset.mem_filter.mp hj).2])
  linarith

private lemma liminfDimFormula_one_add_one_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {τ : ι → ℝ} {α : ℝ} (i₀ : ι) [Nonempty {i : ι // i ≠ i₀}]
    (hα_nn : 0 ≤ α) (hτ_pos : ∀ i, 0 < τ i) (hα_le : ∀ i, α * τ i ≤ 1) :
    liminfDimFormula (fun _ : {i : ι // i ≠ i₀} ↦ 1) (fun i ↦ τ i.1 + 1) α ≤
      liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1) α := by
  let ι' := {i : ι // i ≠ i₀}
  let A' : ℝ := (Fintype.card ι' : ℝ) - α * ∑ i : ι', τ i.1
  let g : ℝ → ℝ := fun t ↦ (A' + ∑ j : ι', max (t - τ j.1) 0) / (t + 1)
  have hA'_nn : 0 ≤ A' := by
    have hsum : α * ∑ i : ι', τ i.1 ≤ (Fintype.card ι' : ℝ) := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun i _ ↦ hα_le i.1).trans_eq (by simp)
    dsimp [A']; linarith
  have hsplit_sum : ∀ f : ι → ℝ, ∑ i : ι, f i = f i₀ + ∑ i : ι', f i.1 := fun f ↦ by
    have h1 : f i₀ + ∑ i ∈ Finset.univ.erase i₀, f i = ∑ i : ι, f i :=
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
    have h2 : ∑ i : ι', f i.1 = ∑ i ∈ Finset.univ.erase i₀, f i :=
      Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    linarith
  have hcard_eq : (Fintype.card ι : ℝ) = 1 + (Fintype.card ι' : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      hsplit_sum (fun _ : ι ↦ (1 : ℝ))
  have hterm' : ∀ k' : ι',
      liminfDimTerm (fun _ : ι' ↦ 1) (fun i ↦ τ i.1 + 1) α k' = g (τ k'.1) := fun k' ↦ by
    simp only [liminfDimTerm_def, add_sub_cancel_right, add_sub_add_right_eq_sub, mul_one,
      add_le_add_iff_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
      inv_mul_eq_div, sum_filter_le_eq_sum_max (fun i : ι' ↦ τ i.1), g, A']
  have hterm_ge_g : ∀ k : ι,
      g (τ k) ≤ liminfDimTerm (fun _ : ι ↦ 1) (fun i ↦ τ i + 1) α k := fun k ↦ by
    simp only [liminfDimTerm_def, add_sub_cancel_right, add_sub_add_right_eq_sub, mul_one,
      add_le_add_iff_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
      inv_mul_eq_div, sum_filter_le_eq_sum_max τ]
    refine div_le_div_of_nonneg_right ?_ (by linarith [hτ_pos k])
    have htau := hsplit_sum τ
    have hατ : α * ∑ i : ι, τ i = α * τ i₀ + α * ∑ i : ι', τ i.1 := by rw [htau, mul_add]
    have hmax : ∑ j : ι', max (τ k - τ j.1) 0 ≤ ∑ j : ι, max (τ k - τ j) 0 := by
      rw [hsplit_sum (fun j ↦ max (τ k - τ j) 0)]
      linarith [le_max_right (τ k - τ i₀) (0 : ℝ)]
    have h0 : 0 ≤ 1 - α * τ i₀ := sub_nonneg.mpr (hα_le i₀)
    dsimp only [A']; linarith
  have hg_min : ∀ {t : ℝ}, 0 < t → ∃ k' : ι', g (τ k'.1) ≤ g t := fun {t} ht ↦ by
    let Sle := Finset.univ.filter (fun j : ι' ↦ τ j.1 ≤ t)
    let Sgt := Finset.univ.filter (fun j : ι' ↦ t < τ j.1)
    have hform : ∀ s : ℝ, (∀ j ∈ Sle, τ j.1 ≤ s) → (∀ j ∈ Sgt, s ≤ τ j.1) →
        g s = (A' - ∑ j ∈ Sle, τ j.1 + (Sle.card : ℝ) * s) / (s + 1) := fun s hs1 hs2 ↦ by
      have hmax : ∑ j : ι', max (s - τ j.1) 0 = (Sle.card : ℝ) * s - ∑ j ∈ Sle, τ j.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι' ↦ τ j.1 ≤ t)]
        have hp1 : ∑ j ∈ Sle, max (s - τ j.1) 0 = ∑ j ∈ Sle, (s - τ j.1) :=
          Finset.sum_congr rfl fun j hj ↦ max_eq_left (sub_nonneg.mpr (hs1 j hj))
        have hp2 : ∑ j ∈ Finset.univ.filter (fun j : ι' ↦ ¬ τ j.1 ≤ t), max (s - τ j.1) 0 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ max_eq_right (sub_nonpos.mpr
            (hs2 j (Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, not_le.mp (Finset.mem_filter.mp hj).2⟩)))
        rw [hp1, hp2, add_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [g]; rw [hmax]; ring_nf
    by_cases hSle : Sle.Nonempty
    · by_cases hSgt : Sgt.Nonempty
      · obtain ⟨u, hu_mem, hu_max⟩ := Sle.exists_max_image (fun j ↦ τ j.1) hSle
        obtain ⟨v, hv_mem, hv_min⟩ := Sgt.exists_min_image (fun j ↦ τ j.1) hSgt
        have hu_le : τ u.1 ≤ t := (Finset.mem_filter.mp hu_mem).2
        have hv_gt : t < τ v.1 := (Finset.mem_filter.mp hv_mem).2
        let a : ℝ := A' - ∑ j ∈ Sle, τ j.1
        let m : ℝ := (Sle.card : ℝ)
        have hgt : g t = (a + m * t) / (t + 1) :=
          hform t (fun j hj ↦ (Finset.mem_filter.mp hj).2)
            (fun j hj ↦ (Finset.mem_filter.mp hj).2.le)
        have hgu : g (τ u.1) = (a + m * τ u.1) / (τ u.1 + 1) :=
          hform (τ u.1) hu_max (fun j hj ↦ hu_le.trans (Finset.mem_filter.mp hj).2.le)
        have hgv : g (τ v.1) = (a + m * τ v.1) / (τ v.1 + 1) :=
          hform (τ v.1) (fun j hj ↦ (Finset.mem_filter.mp hj).2.trans hv_gt.le) hv_min
        rcases le_total m a with hma | ham
        · refine ⟨v, ?_⟩
          rw [hgv, hgt, div_le_div_iff₀ (by linarith [hτ_pos v.1]) (by linarith)]; nlinarith
        · refine ⟨u, ?_⟩
          rw [hgu, hgt, div_le_div_iff₀ (by linarith [hτ_pos u.1]) (by linarith)]; nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hSgt
        obtain ⟨k', _, hk'_max⟩ :=
          Finset.univ.exists_max_image (fun j : ι' ↦ τ j.1) Finset.univ_nonempty
        have hle_all : ∀ j : ι', τ j.1 ≤ t := fun j ↦ by
          by_contra hgt; push Not at hgt
          have hj : j ∈ Sgt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
          rw [hSgt] at hj; exact Finset.notMem_empty j hj
        have hSle_univ : Sle = Finset.univ := by
          ext j; simp only [Sle, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hle_all j
        have hgt : g t = (A' - ∑ j : ι', τ j.1 + (Fintype.card ι' : ℝ) * t) / (t + 1) := by
          simpa only [hSle_univ, Finset.card_univ] using
            hform t (fun j _ ↦ hle_all j) fun j hj ↦ by
              rw [hSgt] at hj; exact absurd hj (Finset.notMem_empty j)
        have hgk' : g (τ k'.1) =
            (A' - ∑ j : ι', τ j.1 + (Fintype.card ι' : ℝ) * τ k'.1) / (τ k'.1 + 1) := by
          simpa only [hSle_univ, Finset.card_univ] using
            hform (τ k'.1) (fun j _ ↦ hk'_max j (Finset.mem_univ j)) fun j hj ↦ by
              rw [hSgt] at hj; exact absurd hj (Finset.notMem_empty j)
        refine ⟨k', ?_⟩
        rw [hgk', hgt, div_le_div_iff₀ (by linarith [hτ_pos k'.1]) (by linarith)]
        have hsum_nn : 0 ≤ ∑ j : ι', τ j.1 := Finset.sum_nonneg fun j _ ↦ (hτ_pos j.1).le
        have hprod_nn : 0 ≤ (Fintype.card ι' : ℝ) - (A' - ∑ j : ι', τ j.1) := by
          rw [show (Fintype.card ι' : ℝ) - (A' - ∑ j : ι', τ j.1) = (1 + α) * ∑ j : ι', τ j.1 by
            dsimp [A']; ring]
          exact mul_nonneg (by linarith) hsum_nn
        have hk'_le_t : τ k'.1 ≤ t := hle_all k'
        nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSle
      obtain ⟨k', _, hk'_min⟩ :=
        Finset.univ.exists_min_image (fun j : ι' ↦ τ j.1) Finset.univ_nonempty
      have hgt_all : ∀ j : ι', t < τ j.1 := fun j ↦ by
        by_contra hle; push Not at hle
        have hj : j ∈ Sle := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
        rw [hSle] at hj; exact Finset.notMem_empty j hj
      have hgt : g t = A' / (t + 1) := by
        have hs0 : ∑ j : ι', max (t - τ j.1) 0 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ max_eq_right (by linarith [hgt_all j])
        dsimp only [g]; rw [hs0, add_zero]
      have hgk' : g (τ k'.1) = A' / (τ k'.1 + 1) := by
        have hs0 : ∑ j : ι', max (τ k'.1 - τ j.1) 0 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ max_eq_right (sub_nonpos.mpr (hk'_min j (Finset.mem_univ j)))
        dsimp only [g]; rw [hs0, add_zero]
      refine ⟨k', ?_⟩
      rw [hgk', hgt]
      exact div_le_div_of_nonneg_left hA'_nn (by linarith) (by linarith [hgt_all k'])
  rw [le_liminfDimFormula_iff]
  intro k
  obtain ⟨k', hk'⟩ := hg_min (hτ_pos k)
  exact ((liminfDimFormula_le _ _ _ k').trans_eq (hterm' k')).trans (hk'.trans (hterm_ge_g k))

end FormulaHelpers

/-! ### Hausdorff Dimension Upper Bound on `[0, 1]^ι` -/

section RealUpperBound

private lemma tendsto_nat_rpow_neg_zero {S : ℕ → ℕ} {e : ℝ} (he : 0 < e)
    (hS : Tendsto (fun j ↦ (S j : ℝ)) Filter.atTop Filter.atTop) :
    Tendsto (fun j ↦ (S j : ℝ) ^ (-e)) Filter.atTop (𝓝 0) := by
  have hpow : Tendsto (fun j ↦ (S j : ℝ) ^ e) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop he).comp hS
  refine (tendsto_inv_atTop_zero.comp hpow).congr' (Filter.Eventually.of_forall fun j ↦ ?_)
  exact (Real.rpow_neg (Nat.cast_nonneg _) e).symm

private lemma insertCoord_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (c : Set.Icc (0 : ℝ) 1) :
    LipschitzWith 1 (fun (y : {i : ι // i ≠ i₀} → Set.Icc (0 : ℝ) 1) (i : ι) ↦
      if h : i = i₀ then c else y ⟨i, h⟩) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  by_cases h : i = i₀
  · simp [h]
  · simp [h, dist_le_pi_dist y₁ y₂ ⟨i, h⟩]

private lemma dimH_interior_inter_eventuallyReal_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ} {h_S : ℝ}
    (hS_ev : ∀ᶠ j in Filter.atTop, 1 < (S j : ℝ)) (hh_gt : 1 < h_S)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_lt : ∀ i, τ i + 1 < h_S)
    (hgrowth : ∀ h' < h_S, 1 < h' → ∀ᶠ j in Filter.atTop, h' ≤ growthRatio (fun k ↦ (S k : ℝ)) j) :
    dimH ({x : ι → Set.Icc (0 : ℝ) 1 | ∀ i : ι, (0 : ℝ) < (x i : ℝ) ∧ (x i : ℝ) < 1} ∩
        eventuallyRealLiminfApproxSet S θ τ) ≤
      ENNReal.ofReal (liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1)
        (Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop)) := by
  have hh'_gt : 1 < (1 + h_S) / 2 := by linarith
  have hS_atTop : Tendsto (fun j ↦ (S j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_eventually_growthRatio_ge hh'_gt
      (hS_ev.and (hgrowth ((1 + h_S) / 2) (by linarith) hh'_gt))
  have hI_sub :
      {x : ι → Set.Icc (0 : ℝ) 1 | ∀ i : ι, (0 : ℝ) < (x i : ℝ) ∧ (x i : ℝ) < 1} ∩
        eventuallyRealLiminfApproxSet S θ τ ⊆
      eventuallyLiminfApproxSet (fun j ↦ (S j : ℝ))
        (fun i j ↦ shiftedUnitIntervalRatGrid (θ j i) (S j)) id (fun i ↦ τ i + 1) := by
    rintro x ⟨hxI, hxE⟩
    rw [mem_eventuallyRealLiminfApproxSet_iff] at hxE
    rw [mem_eventuallyLiminfApproxSet_iff]
    have hrad : ∀ᶠ j in Filter.atTop,
        ∀ i : ι, (S j : ℝ) ^ (-(τ i + 1)) ≤ min (x i : ℝ) (1 - (x i : ℝ)) := by
      rw [Filter.eventually_all]
      intro i
      have hpos : 0 < min (x i : ℝ) (1 - (x i : ℝ)) :=
        lt_min (hxI i).1 (sub_pos.mpr (hxI i).2)
      have htend := tendsto_nat_rpow_neg_zero (e := τ i + 1) (by linarith [hτ_pos i]) hS_atTop
      exact ((tendsto_order.mp htend).2 (min (x i : ℝ) (1 - (x i : ℝ))) hpos).mono fun _ hj ↦ hj.le
    filter_upwards [hxE, hS_ev, hrad] with j hj hSj hradj
    rw [mem_prodLayer_iff]
    intro i
    have hmem := mem_coordLayer_of_distToInt_lt_of_interior (one_le_of_one_lt_natCast hSj)
      (hradj i) (hj i)
    simpa only [coordLayer_def, id_eq] using hmem
  refine (dimH_mono hI_sub).trans ?_
  exact (dimH_eventuallyLiminfApproxSet_eq
    (F := fun _ : ι ↦ Set.Icc (0 : ℝ) 1) (μ := fun _ : ι ↦ (volume : Measure unitInterval))
    (δ := fun _ : ι ↦ 1) (C := fun _ : ι ↦ 2) (r₀ := fun _ : ι ↦ 1)
    (β := fun j : ℕ ↦ (S j : ℝ))
    (P := fun i j ↦ shiftedUnitIntervalRatGrid (θ j i) (S j))
    (S := id) (τ := fun i ↦ τ i + 1) (h := h_S)
    (fun _ ↦ totallyBounded_univ_Icc) (fun _ ↦ isOpenBallAhlforsRegularWith_unitInterval)
    hS_ev (hS_ev.mono fun j hj i ↦
      isMaximalSeparatedSet_shiftedUnitIntervalRatGrid (θ j i) (one_le_of_one_lt_natCast hj))
    (fun i ↦ by linarith [hτ_pos i]) hτ_lt hgrowth).le

private lemma eventuallyReal_subset_interior_union_faces {ι : Type*}
    (S : ℕ → ℕ) (θ : ℕ → ι → ℝ) (τ : ι → ℝ) :
    eventuallyRealLiminfApproxSet S θ τ ⊆
      ({x : ι → Set.Icc (0 : ℝ) 1 | ∀ i : ι, (0 : ℝ) < (x i : ℝ) ∧ (x i : ℝ) < 1} ∩
        eventuallyRealLiminfApproxSet S θ τ) ∪
      ⋃ i₀ : ι,
        (({x : ι → Set.Icc (0 : ℝ) 1 | (x i₀ : ℝ) = 0} ∩ eventuallyRealLiminfApproxSet S θ τ) ∪
         ({x : ι → Set.Icc (0 : ℝ) 1 | (x i₀ : ℝ) = 1} ∩ eventuallyRealLiminfApproxSet S θ τ)) := by
  intro x hx
  by_cases hI : ∀ i : ι, (0 : ℝ) < (x i : ℝ) ∧ (x i : ℝ) < 1
  · exact Or.inl ⟨hI, hx⟩
  · push Not at hI
    obtain ⟨i₀, hi₀⟩ := hI
    refine Or.inr (Set.mem_iUnion.mpr ⟨i₀, ?_⟩)
    rcases eq_or_lt_of_le (x i₀).2.1 with h0 | h0_lt
    · exact Or.inl ⟨h0.symm, hx⟩
    · exact Or.inr ⟨le_antisymm (x i₀).2.2 (hi₀ h0_lt), hx⟩

private lemma dimH_eventuallyRealLiminfApproxSet_le_aux :
    ∀ m : ℕ, ∀ {ι : Type*} [Fintype ι] [Nonempty ι], Fintype.card ι = m + 1 →
      ∀ {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ} {h_S : ℝ},
        (∀ᶠ j in Filter.atTop, 1 < (S j : ℝ)) →
        1 < h_S →
        (∀ i, 0 < τ i) →
        (∀ i, τ i + 1 < h_S) →
        (∀ h' < h_S, 1 < h' → ∀ᶠ j in Filter.atTop, h' ≤ growthRatio (fun k ↦ (S k : ℝ)) j) →
        dimH (eventuallyRealLiminfApproxSet S θ τ) ≤
          ENNReal.ofReal (liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1)
            (Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop)) := by
  intro m
  induction m with
  | zero =>
    intro ι _ _ hcard S θ τ h_S hS_ev hh_gt hτ_pos hτ_lt hgrowth
    have _ : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine (dimH_mono (eventuallyReal_subset_interior_union_faces S θ τ)).trans ?_
    rw [dimH_union, dimH_iUnion]
    refine max_le (dimH_interior_inter_eventuallyReal_le hS_ev hh_gt hτ_pos hτ_lt hgrowth)
      (iSup_le fun i₀ ↦ ?_)
    have hb0 : ({x : ι → Set.Icc (0 : ℝ) 1 | (x i₀ : ℝ) = 0} ∩
        eventuallyRealLiminfApproxSet S θ τ).Subsingleton := fun x hx y hy ↦ by
      ext i; rw [Subsingleton.elim i i₀]; exact hx.1.trans hy.1.symm
    have hb1 : ({x : ι → Set.Icc (0 : ℝ) 1 | (x i₀ : ℝ) = 1} ∩
        eventuallyRealLiminfApproxSet S θ τ).Subsingleton := fun x hx y hy ↦ by
      ext i; rw [Subsingleton.elim i i₀]; exact hx.1.trans hy.1.symm
    rw [dimH_union, hb0.dimH_zero, hb1.dimH_zero, max_self]; exact bot_le
  | succ m ih =>
    intro ι _ _ hcard S θ τ h_S hS_ev hh_gt hτ_pos hτ_lt hgrowth
    classical
    have hα_nn : 0 ≤ Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop :=
      limsup_cumLogRatio_nonneg hh_gt hS_ev hgrowth
    have hα_le : Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop ≤ 1 / (h_S - 1) :=
      limsup_cumLogRatio_le_inv_sub_one hh_gt hS_ev hgrowth
    have hα_tau : ∀ i : ι,
        Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop * τ i ≤ 1 := fun i ↦
      (mul_le_mul_of_nonneg_right hα_le (hτ_pos i).le).trans (by
        rw [one_div, inv_mul_le_iff₀ (sub_pos.mpr hh_gt), mul_one]; linarith [hτ_lt i])
    have hface_le : ∀ i₀ : ι, dimH
        (({x : ι → Set.Icc (0 : ℝ) 1 | (x i₀ : ℝ) = 0} ∩ eventuallyRealLiminfApproxSet S θ τ) ∪
         ({x : ι → Set.Icc (0 : ℝ) 1 | (x i₀ : ℝ) = 1} ∩ eventuallyRealLiminfApproxSet S θ τ)) ≤
        ENNReal.ofReal (liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1)
          (Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop)) := fun i₀ ↦ by
      let ι' := {i : ι // i ≠ i₀}
      have hcard' : Fintype.card ι' = m + 1 := by
        have h1 : Fintype.card ι' = (Finset.univ.erase i₀).card := by
          rw [← Fintype.card_coe (Finset.univ.erase i₀)]
          exact Fintype.card_congr
            ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
              fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]; omega
      have _ : Nonempty ι' := Fintype.card_pos_iff.mp (by omega)
      let θ' : ℕ → ι' → ℝ := fun j i ↦ θ j i.1
      let τ' : ι' → ℝ := fun i ↦ τ i.1
      have hdim_face : ∀ (c : Set.Icc (0 : ℝ) 1),
          dimH ({x : ι → Set.Icc (0 : ℝ) 1 | (x i₀ : ℝ) = (c : ℝ)} ∩
            eventuallyRealLiminfApproxSet S θ τ) ≤
          dimH (eventuallyRealLiminfApproxSet S θ' τ') := fun c ↦ by
        refine (dimH_mono ?_).trans
          ((insertCoord_lipschitz i₀ c).dimH_image_le (eventuallyRealLiminfApproxSet S θ' τ'))
        rintro x ⟨hxc, hxE⟩
        refine ⟨fun i' ↦ x i'.1, ?_, ?_⟩
        · rw [mem_eventuallyRealLiminfApproxSet_iff] at hxE ⊢
          exact hxE.mono fun j hj i' ↦ hj i'.1
        · ext i
          by_cases h : i = i₀
          · subst h; simp [hxc.symm]
          · simp [h]
      have hle_face : dimH (eventuallyRealLiminfApproxSet S θ' τ') ≤
          ENNReal.ofReal (liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1)
            (Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop)) :=
        (ih hcard' (S := S) (θ := θ') (τ := τ') hS_ev hh_gt (fun i' ↦ hτ_pos i'.1)
          (fun i' ↦ hτ_lt i'.1) hgrowth).trans
          (ENNReal.ofReal_le_ofReal (liminfDimFormula_one_add_one_sub_le i₀ hα_nn hτ_pos hα_tau))
      rw [dimH_union]
      exact max_le
        ((hdim_face ⟨(0 : ℝ), le_rfl, zero_le_one⟩).trans hle_face)
        ((hdim_face ⟨(1 : ℝ), zero_le_one, le_rfl⟩).trans hle_face)
    refine (dimH_mono (eventuallyReal_subset_interior_union_faces S θ τ)).trans ?_
    rw [dimH_union, dimH_iUnion]
    exact max_le (dimH_interior_inter_eventuallyReal_le hS_ev hh_gt hτ_pos hτ_lt hgrowth)
      (iSup_le hface_le)

private lemma dimH_eventuallyRealLiminfApproxSet_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ} {h_S : ℝ}
    (hS_ev : ∀ᶠ j in Filter.atTop, 1 < (S j : ℝ)) (hhS : 1 < h_S)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_lt : ∀ i, τ i + 1 < h_S)
    (hgrowth : ∀ h' < h_S, 1 < h' → ∀ᶠ j in Filter.atTop, h' ≤ growthRatio (fun k ↦ (S k : ℝ)) j) :
    dimH (eventuallyRealLiminfApproxSet S θ τ) ≤
      ENNReal.ofReal (liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1)
        (Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  exact dimH_eventuallyRealLiminfApproxSet_le_aux m hm hS_ev hhS hτ_pos hτ_lt hgrowth

end RealUpperBound

/-! ### Exact Hausdorff Dimension Theorems for Real Approximation -/

section RealMainTheorems

/-- Exact Hausdorff dimension of `eventuallyRealLiminfApproxSet S θ τ` under
`h_S ≤ Filter.liminf (growthRatio (fun k ↦ (S k : ℝ))) Filter.atTop` and
`0 < τ i < h_S - 1`. -/
theorem dimH_eventuallyRealLiminfApproxSet_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ} {h_S : ℝ}
    (hS_ev : ∀ᶠ j in Filter.atTop, 1 < (S j : ℝ)) (hhS : 1 < h_S)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_lt : ∀ i, τ i + 1 < h_S)
    (hlim : h_S ≤ Filter.liminf (growthRatio (fun k ↦ (S k : ℝ))) Filter.atTop) :
    dimH (eventuallyRealLiminfApproxSet S θ τ) =
      ENNReal.ofReal (liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1)
        (Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop)) := by
  have hgrowth : ∀ h' < h_S, 1 < h' →
      ∀ᶠ j in Filter.atTop, h' ≤ growthRatio (fun k ↦ (S k : ℝ)) j := fun h' hh' _ ↦
    eventually_le_growthRatio_of_le_liminf (isBoundedUnder_ge_growthRatio hS_ev) hlim hh'
  refine le_antisymm
    (dimH_eventuallyRealLiminfApproxSet_le hS_ev hhS hτ_pos hτ_lt hgrowth) ?_
  have hlow := dimH_eventuallyLiminfApproxSet_eq_of_le_liminf
    (F := fun _ : ι ↦ Set.Icc (0 : ℝ) 1) (μ := fun _ : ι ↦ (volume : Measure unitInterval))
    (δ := fun _ : ι ↦ 1) (C := fun _ : ι ↦ 2) (r₀ := fun _ : ι ↦ 1)
    (β := fun j : ℕ ↦ (S j : ℝ))
    (P := fun i j ↦ shiftedUnitIntervalRatGrid (θ j i) (S j))
    (S := id) (τ := fun i ↦ τ i + 1) (h := h_S)
    (fun _ ↦ totallyBounded_univ_Icc) (fun _ ↦ isOpenBallAhlforsRegularWith_unitInterval)
    hS_ev (hS_ev.mono fun j hj i ↦
      isMaximalSeparatedSet_shiftedUnitIntervalRatGrid (θ j i) (one_le_of_one_lt_natCast hj))
    (fun i ↦ by linarith [hτ_pos i]) hτ_lt hlim
  exact hlow.ge.trans (dimH_mono (eventuallyLiminfApproxSet_subset_eventuallyReal hS_ev))

/-- Explicit `⨅`-formula version of `dimH_eventuallyRealLiminfApproxSet_eq`. -/
theorem dimH_eventuallyRealLiminfApproxSet_eq_ciInf {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ} {h_S : ℝ}
    (hS_ev : ∀ᶠ j in Filter.atTop, 1 < (S j : ℝ)) (hhS : 1 < h_S)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_lt : ∀ i, τ i + 1 < h_S)
    (hlim : h_S ≤ Filter.liminf (growthRatio (fun k ↦ (S k : ℝ))) Filter.atTop) :
    dimH (eventuallyRealLiminfApproxSet S θ τ) =
      ENNReal.ofReal (⨅ k : ι, ((Fintype.card ι : ℝ) -
        Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop * ∑ i, τ i +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ k), (τ k - τ i)) / (τ k + 1)) := by
  rw [dimH_eventuallyRealLiminfApproxSet_eq hS_ev hhS hτ_pos hτ_lt hlim,
    liminfDimFormula_one_add_one_eq_ciInf]

private lemma ge_two_and_strictMono_of_growthRatio {S : ℕ → ℕ} {h_S : ℝ}
    (hS₀ : 1 < S 0) (hhS : 1 < h_S)
    (hgrowth : ∀ j : ℕ, h_S ≤ growthRatio (fun k ↦ (S k : ℝ)) j) :
    (∀ j : ℕ, 2 ≤ S j) ∧ StrictMono S := by
  have hge2 : ∀ j : ℕ, 2 ≤ S j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have hlog : 0 < Real.log (S j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S j))
      have hstep : h_S * Real.log (S j : ℝ) ≤ Real.log (S (j + 1) : ℝ) := by
        have hg := hgrowth j; rwa [growthRatio_def, le_div_iff₀ hlog] at hg
      have hpos_log : 0 < Real.log (S (j + 1) : ℝ) :=
        (mul_pos (zero_lt_one.trans hhS) hlog).trans_le hstep
      by_contra hlt; push Not at hlt
      rcases (by omega : S (j + 1) = 0 ∨ S (j + 1) = 1) with h0 | h1'
      · simp [h0] at hpos_log
      · simp [h1'] at hpos_log
  have hmono : StrictMono (fun j ↦ (S j : ℝ)) :=
    strictMono_of_forall_growthRatio_ge
      (fun j ↦ by have := hge2 j; exact_mod_cast (by omega : 0 < S j))
      (by exact_mod_cast hS₀) hhS hgrowth
  exact ⟨hge2, fun _ _ hab ↦ Nat.cast_lt.mp (hmono hab)⟩

private lemma half_inv_add_rpow_le_of_rpow_ge_two {b₁ b₂ τ h_S : ℝ}
    (hb₁ : 1 < b₁) (hb₂ : 0 < b₂) (hτ_pos : 0 < τ) (hτ_lt : τ + 1 < h_S)
    (hpow_two : 2 ≤ b₁ ^ τ) (hgrow : h_S ≤ Real.log b₂ / Real.log b₁) :
    1 / (2 * b₂) + b₂ ^ (-(τ + 1)) ≤ b₁ ^ (-(τ + 1)) := by
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans hb₁
  have hlog₁ : 0 < Real.log b₁ := Real.log_pos hb₁
  have hlog₂ : h_S * Real.log b₁ ≤ Real.log b₂ := (le_div_iff₀ hlog₁).mp hgrow
  have hb_pow : b₁ ^ (τ + 1) < b₂ := by
    rw [Real.rpow_def_of_pos hb₁_pos, ← Real.exp_log hb₂]
    exact Real.exp_lt_exp.mpr ((mul_lt_mul_of_pos_left hτ_lt hlog₁).trans_le
      ((mul_comm _ _).trans_le hlog₂))
  have hterm1 : 1 / (2 * b₂) < (1 / 2 : ℝ) * b₁ ^ (-(τ + 1)) := by
    rw [show 1 / (2 * b₂) = (1 / 2 : ℝ) * b₂⁻¹ by ring, Real.rpow_neg hb₁_pos.le]
    exact mul_lt_mul_of_pos_left
      (inv_strictAnti₀ (Real.rpow_pos_of_pos hb₁_pos (τ + 1)) hb_pow) (by norm_num)
  have hpow2 : 2 < b₁ ^ (τ * (τ + 1)) := by
    have h1 : (2 : ℝ) < (2 : ℝ) ^ (τ + 1) := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : (1 : ℝ) < τ + 1)
    have h2 : (2 : ℝ) ^ (τ + 1) ≤ b₁ ^ (τ * (τ + 1)) := by
      rw [Real.rpow_mul hb₁_pos.le]
      exact Real.rpow_le_rpow (by norm_num) hpow_two (by linarith)
    exact h1.trans_le h2
  have hterm2 : b₂ ^ (-(τ + 1)) < (1 / 2 : ℝ) * b₁ ^ (-(τ + 1)) := by
    have h1 : b₂ ^ (-(τ + 1)) < (b₁ ^ (τ + 1)) ^ (-(τ + 1)) := by
      rw [Real.rpow_neg hb₂.le, Real.rpow_neg (Real.rpow_pos_of_pos hb₁_pos (τ + 1)).le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb₁_pos _) _)
        (Real.rpow_lt_rpow (Real.rpow_pos_of_pos hb₁_pos _).le hb_pow (by linarith))
    have h2 : (b₁ ^ (τ + 1)) ^ (-(τ + 1)) = b₁ ^ (-(τ * (τ + 1))) * b₁ ^ (-(τ + 1)) := by
      rw [← Real.rpow_mul hb₁_pos.le, ← Real.rpow_add hb₁_pos]; congr 1; ring
    have h3 : b₁ ^ (-(τ * (τ + 1))) < (1 / 2 : ℝ) := by
      rw [Real.rpow_neg hb₁_pos.le, one_div]; exact inv_strictAnti₀ (by norm_num) hpow2
    linarith [mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos hb₁_pos (-(τ + 1)))]
  linarith

private lemma exists_shiftedRatGrid_dist_le_half_inv (θ : ℝ) {q : ℕ} (hq : 1 ≤ q)
    {y : Set.Icc (0 : ℝ) 1} (hy₀ : 1 / (2 * (q : ℝ)) ≤ (y : ℝ))
    (hy₁ : (y : ℝ) + 1 / (2 * (q : ℝ)) ≤ 1) :
    ∃ p ∈ shiftedUnitIntervalRatGrid θ q, |(p : ℝ) - (y : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let z : ℤ := round ((q : ℝ) * (y : ℝ) - θ)
  have hz_le : |(q : ℝ) * (y : ℝ) - θ - (z : ℝ)| ≤ 1 / 2 := by
    rw [← Real.distToInt_def]; exact Real.distToInt_le_half _
  let val : ℝ := ((z : ℝ) + θ) / (q : ℝ)
  have hdist : |val - (y : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
    have heq : val - (y : ℝ) = ((z : ℝ) - ((q : ℝ) * (y : ℝ) - θ)) / (q : ℝ) := by
      simp only [val]; field_simp [hq_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hq_pos, abs_sub_comm]
    exact (div_le_div_of_nonneg_right hz_le hq_pos.le).trans_eq (by ring)
  have hval_mem : val ∈ Set.Icc (0 : ℝ) 1 := by
    rw [abs_le] at hdist; exact ⟨by linarith, by linarith⟩
  exact ⟨⟨val, hval_mem⟩, ⟨z, rfl⟩, hdist⟩

/-- Exact Hausdorff dimension of `realLiminfApproxSet S θ τ` under `1 < S 0`, `1 < h_S`,
`0 < τ i`, `τ i + 1 < h_S`, and `∀ j, h_S ≤ growthRatio (fun k ↦ (S k : ℝ)) j`. -/
theorem dimH_realLiminfApproxSet_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ} {h_S : ℝ}
    (hS₀ : 1 < S 0) (hhS : 1 < h_S) (hτ_pos : ∀ i, 0 < τ i) (hτ_lt : ∀ i, τ i + 1 < h_S)
    (hgrowth : ∀ j : ℕ, h_S ≤ growthRatio (fun k ↦ (S k : ℝ)) j) :
    dimH (realLiminfApproxSet S θ τ) =
      ENNReal.ofReal (liminfDimFormula (fun _ : ι ↦ 1) (fun i ↦ τ i + 1)
        (Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop)) := by
  classical
  obtain ⟨hS_ge2, hS_mono⟩ := ge_two_and_strictMono_of_growthRatio hS₀ hhS hgrowth
  have hS_ge1 : ∀ j : ℕ, 1 ≤ S j := fun j ↦ Nat.one_le_of_lt (hS_ge2 j)
  have hS_one : ∀ j : ℕ, 1 < (S j : ℝ) := fun j ↦ by
    have := hS_ge2 j; exact_mod_cast (by omega : 1 < S j)
  have hS_ev : ∀ᶠ j in Filter.atTop, 1 < (S j : ℝ) := Filter.Eventually.of_forall hS_one
  have hgrowth' : ∀ h' < h_S, 1 < h' →
      ∀ᶠ j in Filter.atTop, h' ≤ growthRatio (fun k ↦ (S k : ℝ)) j := fun h' hh' _ ↦
    Filter.Eventually.of_forall fun j ↦ hh'.le.trans (hgrowth j)
  refine le_antisymm
    ((dimH_mono (realLiminfApproxSet_subset_eventuallyRealLiminfApproxSet S θ τ)).trans
      (dimH_eventuallyRealLiminfApproxSet_le hS_ev hhS hτ_pos hτ_lt hgrowth')) ?_
  have hP_cov : ∀ᶠ j in Filter.atTop, ∀ i : ι,
      Metric.IsSeparatedBy (S j : ℝ)⁻¹ (shiftedUnitIntervalRatGrid (θ j i) (S j)) ∧
        ∀ x : Set.Icc (0 : ℝ) 1, ∃ p ∈ shiftedUnitIntervalRatGrid (θ j i) (S j),
          dist p x ≤ 1 * (S j : ℝ)⁻¹ :=
    Filter.Eventually.of_forall fun j i ↦ by
      have hM := isMaximalSeparatedSet_shiftedUnitIntervalRatGrid (θ j i) (hS_ge1 j)
      exact ⟨hM.isSeparatedBy, fun x ↦
        let ⟨p, hp, hd⟩ := hM.2 x; ⟨p, hp, by simpa only [one_mul] using hd.le⟩⟩
  obtain ⟨j₀, hj₀⟩ := exists_tail_dimH_rect_inter_liminfApproxSet_ge_of_cover
    (F := fun _ : ι ↦ Set.Icc (0 : ℝ) 1) (μ := fun _ : ι ↦ (volume : Measure unitInterval))
    (δ := fun _ : ι ↦ 1) (C := fun _ : ι ↦ 2) (r₀ := fun _ : ι ↦ 1)
    (β := fun j : ℕ ↦ (S j : ℝ))
    (P := fun i j ↦ shiftedUnitIntervalRatGrid (θ j i) (S j))
    (S := id) (τ := fun i ↦ τ i + 1) (h := h_S) (κ := 1)
    (fun _ ↦ totallyBounded_univ_Icc) (fun _ ↦ isOpenBallAhlforsRegularWith_unitInterval)
    zero_lt_one hS_ev hP_cov (fun i ↦ by linarith [hτ_pos i]) hτ_lt hgrowth'
  have hS_atTop : Tendsto (fun j ↦ (S j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_eventually_growthRatio_ge hhS
      (hS_ev.and (Filter.Eventually.of_forall hgrowth))
  have hex_pow : ∀ i : ι, ∃ j : ℕ, (2 : ℝ) ≤ (S j : ℝ) ^ (τ i) := fun i ↦
    ((tendsto_rpow_atTop (hτ_pos i)).comp hS_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)) |>.exists
  let jStar : ι → ℕ := fun i ↦ Nat.find (hex_pow i)
  have hjStar_ge : ∀ i : ι, ∀ j ≥ jStar i, (2 : ℝ) ≤ (S j : ℝ) ^ (τ i) := fun i j hj ↦
    (Nat.find_spec (hex_pow i)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hS_mono.monotone hj) (hτ_pos i).le)
  have hjStar_lt : ∀ i : ι, ∀ j < jStar i, (S j : ℝ) ^ (τ i) < 2 := fun i j hj ↦
    not_le.mp (Nat.find_min (hex_pow i) hj)
  let j₁ : ℕ := max j₀ (Finset.univ.sup jStar)
  have hj₁_ge_star : ∀ i : ι, jStar i ≤ j₁ := fun i ↦
    (Finset.le_sup (f := jStar) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hchain : ∀ i : ι, ∀ d : ℕ, ∃ p : Set.Icc (0 : ℝ) 1,
      p ∈ shiftedUnitIntervalRatGrid (θ (jStar i + d) i) (S (jStar i + d)) ∧
      (S (jStar i + d) : ℝ) ^ (-(τ i + 1)) ≤ (p : ℝ) ∧
      (p : ℝ) + (S (jStar i + d) : ℝ) ^ (-(τ i + 1)) ≤ 1 ∧
      ∀ d' ≤ d, ∃ p' ∈ shiftedUnitIntervalRatGrid (θ (jStar i + d') i) (S (jStar i + d')),
        Metric.ball p ((S (jStar i + d) : ℝ) ^ (-(τ i + 1))) ⊆
          Metric.ball p' ((S (jStar i + d') : ℝ) ^ (-(τ i + 1))) := by
    intro i d
    induction d with
    | zero =>
      have hq : 2 ≤ S (jStar i) := hS_ge2 (jStar i)
      have hq_real : (2 : ℝ) ≤ (S (jStar i) : ℝ) := by exact_mod_cast hq
      have hS_pos : (0 : ℝ) < (S (jStar i) : ℝ) := zero_lt_one.trans (hS_one (jStar i))
      have hhalf_inv : 1 / (2 * (S (jStar i) : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      obtain ⟨p, hp_mem, hp_dist⟩ := exists_shiftedRatGrid_dist_le_half_inv (θ (jStar i) i)
        (hS_ge1 (jStar i)) (y := ⟨1 / 2, by norm_num, by norm_num⟩)
        (by dsimp only; exact hhalf_inv.trans (by norm_num))
        (by dsimp only; calc (1 / 2 : ℝ) + 1 / (2 * (S (jStar i) : ℝ)) ≤ 1 / 2 + 1 / 4 := by gcongr
          _ ≤ 1 := by norm_num)
      have hp_Icc : 1 / 4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 3 / 4 := by
        rw [abs_le] at hp_dist; dsimp only at hp_dist
        exact ⟨by linarith, by linarith⟩
      have hr_le : (S (jStar i) : ℝ) ^ (-(τ i + 1)) ≤ 1 / 4 := by
        have hinv1 : (S (jStar i) : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ zero_lt_two hq_real
        have hinv2 : (S (jStar i) : ℝ) ^ (-τ i) ≤ 1 / 2 := by
          rw [Real.rpow_neg hS_pos.le, one_div]
          exact inv_anti₀ zero_lt_two (hjStar_ge i (jStar i) le_rfl)
        have hsplit : (S (jStar i) : ℝ) ^ (-(τ i + 1)) =
            (S (jStar i) : ℝ)⁻¹ * (S (jStar i) : ℝ) ^ (-τ i) := by
          rw [show -(τ i + 1) = (-1 : ℝ) + (-τ i) by ring, Real.rpow_add hS_pos,
            Real.rpow_neg_one]
        rw [hsplit]
        exact (mul_le_mul hinv1 hinv2 (Real.rpow_nonneg hS_pos.le _) (by norm_num)).trans_eq
          (by norm_num)
      refine ⟨p, by simpa only [add_zero] using hp_mem,
        by simpa only [add_zero] using hr_le.trans hp_Icc.1,
        by simpa only [add_zero] using (add_le_add hp_Icc.2 hr_le).trans (by norm_num),
        fun d' hd' ↦ ?_⟩
      obtain rfl : d' = 0 := by omega
      exact ⟨p, by simpa only [add_zero] using hp_mem, Subset.rfl⟩
    | succ d ih =>
      obtain ⟨p, hp_mem, hp_lo, hp_hi, hballs⟩ := ih
      let m := jStar i + d
      have hp_lo' : (S m : ℝ) ^ (-(τ i + 1)) ≤ (p : ℝ) := hp_lo
      have hp_hi' : (p : ℝ) + (S m : ℝ) ^ (-(τ i + 1)) ≤ 1 := hp_hi
      have hstep : 1 / (2 * (S (m + 1) : ℝ)) + (S (m + 1) : ℝ) ^ (-(τ i + 1)) ≤
          (S m : ℝ) ^ (-(τ i + 1)) :=
        half_inv_add_rpow_le_of_rpow_ge_two (hS_one m)
          (zero_lt_one.trans (hS_one (m + 1)))
          (hτ_pos i) (hτ_lt i) (hjStar_ge i m (Nat.le_add_right _ _)) (hgrowth m)
      have hS1_pos : (0 : ℝ) < (S (m + 1) : ℝ) := zero_lt_one.trans (hS_one (m + 1))
      have hrad_nn : 0 < (S (m + 1) : ℝ) ^ (-(τ i + 1)) := Real.rpow_pos_of_pos hS1_pos _
      have hy₀ : 1 / (2 * (S (m + 1) : ℝ)) ≤ (p : ℝ) :=
        (le_add_of_nonneg_right hrad_nn.le).trans (hstep.trans hp_lo')
      have hy₁ : (p : ℝ) + 1 / (2 * (S (m + 1) : ℝ)) ≤ 1 :=
        calc (p : ℝ) + 1 / (2 * (S (m + 1) : ℝ))
            ≤ (p : ℝ) + (S m : ℝ) ^ (-(τ i + 1)) := by
              gcongr; exact (le_add_of_nonneg_right hrad_nn.le).trans hstep
          _ ≤ 1 := hp_hi'
      obtain ⟨p_next, hp_next_mem, hp_next_dist⟩ :=
        exists_shiftedRatGrid_dist_le_half_inv (θ (m + 1) i) (hS_ge1 (m + 1)) hy₀ hy₁
      let halfInv : ℝ := 1 / (2 * (S (m + 1) : ℝ))
      have hp_next_abs : |(p_next : ℝ) - (p : ℝ)| ≤ halfInv := hp_next_dist
      rw [abs_le] at hp_next_abs
      have hp_next_lo : (S (m + 1) : ℝ) ^ (-(τ i + 1)) ≤ (p_next : ℝ) := by
        have hstep' : halfInv + (S (m + 1) : ℝ) ^ (-(τ i + 1)) ≤ (S m : ℝ) ^ (-(τ i + 1)) := hstep
        linarith [hp_next_abs.1]
      have hp_next_hi : (p_next : ℝ) + (S (m + 1) : ℝ) ^ (-(τ i + 1)) ≤ 1 := by
        have hstep' : halfInv + (S (m + 1) : ℝ) ^ (-(τ i + 1)) ≤ (S m : ℝ) ^ (-(τ i + 1)) := hstep
        linarith [hp_next_abs.2]
      have hball_sub : Metric.ball p_next ((S (m + 1) : ℝ) ^ (-(τ i + 1))) ⊆
          Metric.ball p ((S m : ℝ) ^ (-(τ i + 1))) := fun z hz ↦ by
        rw [Metric.mem_ball] at hz ⊢
        have hp_d : dist p_next p ≤ 1 / (2 * (S (m + 1) : ℝ)) := by
          simpa only [Subtype.dist_eq, Real.dist_eq] using hp_next_dist
        calc dist z p ≤ dist z p_next + dist p_next p := dist_triangle z p_next p
          _ < (S (m + 1) : ℝ) ^ (-(τ i + 1)) + 1 / (2 * (S (m + 1) : ℝ)) :=
            add_lt_add_of_lt_of_le hz hp_d
          _ ≤ (S m : ℝ) ^ (-(τ i + 1)) := by rw [add_comm]; exact hstep
      refine ⟨p_next, by simpa only [m, add_assoc] using hp_next_mem,
        by simpa only [m, add_assoc] using hp_next_lo,
        by simpa only [m, add_assoc] using hp_next_hi, fun d' hd' ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_iff.mpr hd') with hlt | rfl
      · obtain ⟨p', hp'_mem, hp'_ball⟩ := hballs d' (Nat.lt_succ_iff.mp hlt)
        exact ⟨p', hp'_mem, hball_sub.trans hp'_ball⟩
      · exact ⟨p_next, by simpa only [m, add_assoc] using hp_next_mem, Subset.rfl⟩
  choose p_fn hp_fn using fun i : ι ↦ hchain i (j₁ - jStar i)
  have hp₀_mem : ∀ i : ι, p_fn i ∈ shiftedUnitIntervalRatGrid (θ j₁ i) (S j₁) := fun i ↦ by
    have h := (hp_fn i).1; rwa [Nat.add_sub_of_le (hj₁_ge_star i)] at h
  have hrect_sub : (Set.univ.pi fun i ↦ Metric.ball (p_fn i) ((S j₁ : ℝ) ^ (-(τ i + 1)))) ∩
      liminfApproxSet (fun j : ℕ ↦ (S j : ℝ))
        (fun i j ↦ shiftedUnitIntervalRatGrid (θ j i) (S j))
        (fun j ↦ j + j₁) (fun i ↦ τ i + 1) ⊆
      realLiminfApproxSet S θ τ := by
    rintro x ⟨hx_rect, hx_tail⟩
    rw [mem_realLiminfApproxSet_iff]
    intro j i
    by_cases hj_lt : j < jStar i
    · have hS_pos : (0 : ℝ) < (S j : ℝ) := zero_lt_one.trans (hS_one j)
      have hhalf_lt : 1 / 2 < (S j : ℝ) ^ (-τ i) := by
        rw [Real.rpow_neg hS_pos.le, one_div]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hS_pos (τ i)) (hjStar_lt i j hj_lt)
      exact (Real.distToInt_le_half _).trans_lt hhalf_lt
    · push Not at hj_lt
      by_cases hj_lt1 : j < j₁
      · obtain ⟨p', hp'_mem, hball'⟩ := (hp_fn i).2.2.2 (j - jStar i) (by omega)
        rw [Nat.add_sub_of_le hj_lt] at hp'_mem hball'
        have hx₁ : x i ∈ Metric.ball (p_fn i) ((S j₁ : ℝ) ^ (-(τ i + 1))) :=
          hx_rect i (Set.mem_univ i)
        rw [← Nat.add_sub_of_le (hj₁_ge_star i)] at hx₁
        exact distToInt_lt_of_mem_shiftedBall (hS_ge1 j) hp'_mem
          (Metric.mem_ball.mp (hball' hx₁))
      · push Not at hj_lt1
        rw [mem_liminfApproxSet_iff] at hx_tail
        have hmem := (mem_prodLayer_iff.mp (hx_tail (j - j₁))) i
        rw [Nat.sub_add_cancel hj_lt1] at hmem
        obtain ⟨p', hp'_mem, hxp'⟩ := mem_coordLayer_iff.mp hmem
        exact distToInt_lt_of_mem_shiftedBall (hS_ge1 j) hp'_mem hxp'
  exact (hj₀ j₁ (le_max_left _ _) p_fn hp₀_mem).trans (dimH_mono fun x hx ↦
    hrect_sub ⟨by simpa only [id_eq] using hx.1, by simpa only [id_eq] using hx.2⟩)

/-- Explicit `⨅`-formula version of `dimH_realLiminfApproxSet_eq`. -/
theorem dimH_realLiminfApproxSet_eq_ciInf {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {τ : ι → ℝ} {h_S : ℝ}
    (hS₀ : 1 < S 0) (hhS : 1 < h_S) (hτ_pos : ∀ i, 0 < τ i) (hτ_lt : ∀ i, τ i + 1 < h_S)
    (hgrowth : ∀ j : ℕ, h_S ≤ growthRatio (fun k ↦ (S k : ℝ)) j) :
    dimH (realLiminfApproxSet S θ τ) =
      ENNReal.ofReal (⨅ k : ι, ((Fintype.card ι : ℝ) -
        Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop * ∑ i, τ i +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ k), (τ k - τ i)) / (τ k + 1)) := by
  rw [dimH_realLiminfApproxSet_eq hS₀ hhS hτ_pos hτ_lt hgrowth,
    liminfDimFormula_one_add_one_eq_ciInf]

/-- Unweighted specialization of `realLiminfApproxSet S θ (fun _ ↦ t)`: when `τ = fun _ ↦ t`,
the Hausdorff dimension equals `(Fintype.card ι / (t + 1)) * (1 - α_S * t)`. -/
theorem dimH_realLiminfApproxSet_const_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {t h_S : ℝ}
    (hS₀ : 1 < S 0) (hhS : 1 < h_S) (ht_pos : 0 < t) (ht_lt : t + 1 < h_S)
    (hgrowth : ∀ j : ℕ, h_S ≤ growthRatio (fun k ↦ (S k : ℝ)) j) :
    dimH (realLiminfApproxSet S θ (fun _ ↦ t)) =
      ENNReal.ofReal (((Fintype.card ι : ℝ) / (t + 1)) *
        (1 - Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop * t)) := by
  rw [dimH_realLiminfApproxSet_eq hS₀ hhS (fun _ ↦ ht_pos) (fun _ ↦ ht_lt) hgrowth,
    liminfDimFormula_one_add_one_const]

/-- Unweighted specialization of `eventuallyRealLiminfApproxSet S θ (fun _ ↦ t)`: when
`τ = fun _ ↦ t`, the Hausdorff dimension equals `(Fintype.card ι / (t + 1)) * (1 - α_S * t)`. -/
theorem dimH_eventuallyRealLiminfApproxSet_const_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {θ : ℕ → ι → ℝ} {t h_S : ℝ}
    (hS_ev : ∀ᶠ j in Filter.atTop, 1 < (S j : ℝ)) (hhS : 1 < h_S)
    (ht_pos : 0 < t) (ht_lt : t + 1 < h_S)
    (hlim : h_S ≤ Filter.liminf (growthRatio (fun k ↦ (S k : ℝ))) Filter.atTop) :
    dimH (eventuallyRealLiminfApproxSet S θ (fun _ ↦ t)) =
      ENNReal.ofReal (((Fintype.card ι : ℝ) / (t + 1)) *
        (1 - Filter.limsup (cumLogRatio (fun k ↦ (S k : ℝ))) Filter.atTop * t)) := by
  rw [dimH_eventuallyRealLiminfApproxSet_eq hS_ev hhS (fun _ ↦ ht_pos) (fun _ ↦ ht_lt) hlim,
    liminfDimFormula_one_add_one_const]

/-- Exact Hausdorff dimension of the homogeneous eventually-liminf real approximation set
`eventuallyRealLiminfApproxSet S 0 τ` when `growthRatio (fun j ↦ (S j : ℝ)) j → k > 1` and
`0 < τ i < k - 1`. -/
theorem dimH_eventuallyRealLiminfApproxSet_homogeneous_tendsto {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ℕ → ℕ} {τ : ι → ℝ} {k : ℝ}
    (hk : 1 < k) (hS_ev : ∀ᶠ j in Filter.atTop, 1 < (S j : ℝ))
    (htend : Filter.Tendsto (growthRatio (fun j ↦ (S j : ℝ))) Filter.atTop (𝓝 k))
    (hτ_pos : ∀ i, 0 < τ i) (hτ_lt : ∀ i, τ i + 1 < k) :
    dimH (eventuallyRealLiminfApproxSet S 0 τ) =
      ENNReal.ofReal (⨅ j : ι, ((Fintype.card ι : ℝ) -
        (1 / (k - 1)) * ∑ i, τ i +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / (τ j + 1)) := by
  rw [dimH_eventuallyRealLiminfApproxSet_eq hS_ev hk hτ_pos hτ_lt htend.liminf_eq.ge,
    liminfDimFormula_one_add_one_eq_ciInf_lt,
    limsup_cumLogRatio_eq_of_tendsto_growthRatio hk hS_ev htend]

end RealMainTheorems

/-! ### Double-Exponential Family Union -/

section DoubleExpRemark

private lemma two_pow_le_doubleExp {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (c : ℕ) :
    2 ^ c ≤ a ^ (b ^ c) := by
  have hbc : c + 1 ≤ b ^ c := by
    induction c with
    | zero => simp
    | succ c ih =>
      have h1 : c + 2 ≤ 2 * (c + 1) := by omega
      have h2 : 2 * (c + 1) ≤ b * b ^ c := Nat.mul_le_mul hb ih
      simpa only [pow_succ'] using h1.trans h2
  exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ a) (b ^ c))

private lemma two_le_doubleExp {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (c : ℕ) :
    2 ≤ a ^ (b ^ c) :=
  (by omega : 2 ≤ a).trans (Nat.le_self_pow (Nat.ne_of_gt (Nat.one_le_pow c b (by omega))) a)

private lemma mono_doubleExp {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    Monotone (fun c : ℕ ↦ a ^ (b ^ c)) := fun _ _ hle ↦
  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hle)

private lemma round_mem_Icc_of_nonneg_le {q : ℕ} {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ (q : ℝ)) :
    0 ≤ round y ∧ round y ≤ (q : ℤ) := by
  constructor
  · by_contra hlt; push Not at hlt
    have h1 : (round y : ℝ) ≤ -1 := by exact_mod_cast (by omega : round y ≤ -1)
    have h2 := round_le y 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg hy₀, abs_of_nonneg (by linarith)] at h2
    linarith
  · by_contra hlt; push Not at hlt
    have h1 : (q : ℝ) + 1 ≤ (round y : ℝ) := by exact_mod_cast (by omega : (q : ℤ) + 1 ≤ round y)
    have h2 := round_le y (q : ℤ)
    rw [Int.cast_natCast, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h2
    linarith

private lemma dimH_doubleExp_le_term {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ℕ} (ha : 1 < a) (hb : 1 < b) {τ : ι → ℝ} (hτ_pos : ∀ i, 0 < τ i)
    (k₀ : ι) {s : ℝ}
    (hs : ((Fintype.card ι : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k₀), (τ k₀ - τ i)) / (τ k₀ + 1) < s) :
    dimH (eventuallyRealLiminfApproxSet (fun c ↦ a ^ (b ^ c)) 0 τ) ≤ ENNReal.ofReal s := by
  classical
  let q : ℕ → ℕ := fun c ↦ a ^ (b ^ c)
  let N : ℕ → ι → ℕ := fun c i ↦
    if τ i < τ k₀ then Nat.ceil ((q c : ℝ) ^ (τ k₀ - τ i)) else 1
  let CoverIdx : ℕ → Type _ := fun c ↦ ∀ i : ι, Fin (q c + 1) × Fin (N c i)
  let rad : ℕ → ℝ := fun c ↦ (q c : ℝ) ^ (-(τ k₀ + 1))
  let center : ∀ (c : ℕ) (i : ι), Fin (q c + 1) → Fin (N c i) → ℝ := fun c i p m ↦
    if τ i < τ k₀ then
      ((p : ℝ) / (q c : ℝ) - (q c : ℝ) ^ (-(τ i + 1))) + (2 * (m : ℝ) + 1) * rad c
    else (p : ℝ) / (q c : ℝ)
  let ballCover : ∀ c : ℕ, CoverIdx c → Set (ι → Set.Icc (0 : ℝ) 1) := fun c idx ↦
    Set.univ.pi fun i ↦
      {x : Set.Icc (0 : ℝ) 1 | |(x : ℝ) - center c i (idx i).1 (idx i).2| ≤ rad c}
  have hq_ge2 : ∀ c, 2 ≤ q c := fun c ↦ two_le_doubleExp ha hb c
  have hq_pos : ∀ c, (0 : ℝ) < (q c : ℝ) := fun c ↦ by
    have := hq_ge2 c; exact_mod_cast (by omega : 0 < q c)
  have hq_ge1 : ∀ c, (1 : ℝ) ≤ (q c : ℝ) := fun c ↦ by
    have := hq_ge2 c; exact_mod_cast (by omega : 1 ≤ q c)
  have hrad_pos : ∀ c, 0 < rad c := fun c ↦ Real.rpow_pos_of_pos (hq_pos c) _
  have hs_pos : 0 < s := lt_trans (div_pos (add_pos_of_pos_of_nonneg (by positivity)
    (Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le))
    (by linarith [hτ_pos k₀])) hs
  have hdiam : ∀ c idx, Metric.ediam (ballCover c idx) ≤ ENNReal.ofReal (2 * rad c) :=
    fun c idx ↦ by
    refine Metric.ediam_le_of_forall_dist_le fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [dist_pi_le_iff (by linarith [hrad_pos c])]
    intro i
    have h1 : |(x₁ i : ℝ) - center c i (idx i).1 (idx i).2| ≤ rad c := hx₁ i (Set.mem_univ i)
    have h2 : |(x₂ i : ℝ) - center c i (idx i).1 (idx i).2| ≤ rad c := hx₂ i (Set.mem_univ i)
    rw [Subtype.dist_eq, Real.dist_eq]
    calc |(x₁ i : ℝ) - (x₂ i : ℝ)|
        = |((x₁ i : ℝ) - center c i (idx i).1 (idx i).2) -
            ((x₂ i : ℝ) - center c i (idx i).1 (idx i).2)| := by ring_nf
      _ ≤ |(x₁ i : ℝ) - center c i (idx i).1 (idx i).2| +
            |(x₂ i : ℝ) - center c i (idx i).1 (idx i).2| := abs_sub _ _
      _ ≤ 2 * rad c := by linarith
  have hcov_layer : ∀ c, ∀ x : ι → Set.Icc (0 : ℝ) 1,
      (∀ i : ι, Real.distToInt ((q c : ℝ) * (x i : ℝ)) < (q c : ℝ) ^ (-τ i)) →
      ∃ idx : CoverIdx c, x ∈ ballCover c idx := fun c x hx ↦ by
    have hcoord : ∀ i : ι, ∃ pm : Fin (q c + 1) × Fin (N c i),
        |(x i : ℝ) - center c i pm.1 pm.2| ≤ rad c := fun i ↦ by
      let z : ℤ := round ((q c : ℝ) * (x i : ℝ))
      have hz_b := round_mem_Icc_of_nonneg_le
        (mul_nonneg (hq_pos c).le (x i).2.1) (mul_le_of_le_one_right (hq_pos c).le (x i).2.2)
      let p : Fin (q c + 1) := ⟨z.toNat, by omega⟩
      have hp_cast : (p : ℝ) = (z : ℝ) := by
        simp only [p]; exact_mod_cast Int.toNat_of_nonneg hz_b.1
      have hdiv_lt : |(x i : ℝ) - (p : ℝ) / (q c : ℝ)| < (q c : ℝ) ^ (-(τ i + 1)) := by
        have h1 : |(q c : ℝ) * (x i : ℝ) - (z : ℝ)| < (q c : ℝ) ^ (-τ i) := by
          simpa only [Real.distToInt_def] using hx i
        have heq : |(x i : ℝ) - (p : ℝ) / (q c : ℝ)| =
            |(q c : ℝ) * (x i : ℝ) - (z : ℝ)| / (q c : ℝ) := by
          rw [hp_cast, ← abs_of_pos (hq_pos c), ← abs_div, abs_of_pos (hq_pos c)]
          congr 1; field_simp [(hq_pos c).ne']
        have hrpow : (q c : ℝ) ^ (-τ i) / (q c : ℝ) = (q c : ℝ) ^ (-(τ i + 1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (hq_pos c)]; congr 1; ring
        rw [heq, ← hrpow]; exact div_lt_div_of_pos_right h1 (hq_pos c)
      by_cases hlt : τ i < τ k₀
      · let R : ℝ := (q c : ℝ) ^ (-(τ i + 1))
        have hR_div : R / rad c = (q c : ℝ) ^ (τ k₀ - τ i) := by
          dsimp only [R, rad]; rw [← Real.rpow_sub (hq_pos c)]; congr 1; ring
        have hN_ge : R / rad c ≤ (N c i : ℝ) := by
          rw [show N c i = Nat.ceil ((q c : ℝ) ^ (τ k₀ - τ i)) from
            ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, hR_div]
          exact Nat.le_ceil _
        let t : ℝ := (x i : ℝ) - ((p : ℝ) / (q c : ℝ) - R)
        have ht_pos : 0 < t := by rw [abs_sub_lt_iff] at hdiv_lt; dsimp only [t, R]; linarith
        have ht_lt : t < 2 * R := by rw [abs_sub_lt_iff] at hdiv_lt; dsimp only [t, R]; linarith
        have hquot_lt : t / (2 * rad c) < (N c i : ℝ) := by
          have h1 : t / (2 * rad c) < (2 * R) / (2 * rad c) :=
            div_lt_div_of_pos_right ht_lt (by linarith [hrad_pos c])
          linarith [show (2 * R) / (2 * rad c) = R / rad c by ring]
        let m_nat : ℕ := Nat.floor (t / (2 * rad c))
        have hm_lt : m_nat < N c i := by
          by_contra hge; push Not at hge
          have hle1 : (N c i : ℝ) ≤ (m_nat : ℝ) := by exact_mod_cast hge
          have hle2 : (m_nat : ℝ) ≤ t / (2 * rad c) :=
            Nat.floor_le (div_nonneg ht_pos.le (by linarith [hrad_pos c]))
          linarith
        let m : Fin (N c i) := ⟨m_nat, hm_lt⟩
        have hm_lo : (m_nat : ℝ) * (2 * rad c) ≤ t :=
          (le_div_iff₀ (by linarith [hrad_pos c])).mp
            (Nat.floor_le (div_nonneg ht_pos.le (by linarith [hrad_pos c])))
        have hm_hi : t < ((m_nat : ℝ) + 1) * (2 * rad c) :=
          (div_lt_iff₀ (by linarith [hrad_pos c])).mp (Nat.lt_floor_add_one (t / (2 * rad c)))
        refine ⟨(p, m), ?_⟩
        rw [show center c i p m = ((p : ℝ) / (q c : ℝ) - R) + (2 * (m_nat : ℝ) + 1) * rad c by
          simp only [center, m, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, R], abs_le]
        constructor <;> linarith [show (x i : ℝ) - ((p : ℝ) / (q c : ℝ) - R) = t from rfl]
      · refine ⟨(p, ⟨0, by simp [N, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]⟩), ?_⟩
        simp only [center, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
        exact hdiv_lt.le.trans
          (Real.rpow_le_rpow_of_exponent_le (hq_ge1 c) (by linarith [not_lt.mp hlt]))
    choose idx hidx using hcoord
    exact ⟨idx, fun i _ ↦ hidx i⟩
  let E : ℝ := (Fintype.card ι : ℝ) +
    ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k₀), (τ k₀ - τ i)
  let δ : ℝ := s * (τ k₀ + 1) - E
  have hδ_pos : 0 < δ := by
    have h1 := (div_lt_iff₀ (by linarith [hτ_pos k₀])).mp hs
    dsimp only [δ, E]; linarith
  let C₀ : ℝ := (4 : ℝ) ^ (Fintype.card ι) * (2 : ℝ) ^ s
  have hC₀_pos : 0 < C₀ := by positivity
  have hcover_sum : ∀ c : ℕ,
      (∑ idx : CoverIdx c, Metric.ediam (ballCover c idx) ^ s) ≤
        ENNReal.ofReal (C₀ * ((2 : ℝ) ^ (-δ)) ^ c) := fun c ↦ by
    have hcard_le :
        (Fintype.card (CoverIdx c) : ℝ) ≤ (4 : ℝ) ^ (Fintype.card ι) * (q c : ℝ) ^ E := by
      have hprod_eq : (Fintype.card (CoverIdx c) : ℝ) =
          ∏ i : ι, ((q c : ℝ) + 1) * (N c i : ℝ) := by
        simp only [CoverIdx, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
          Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hprod_eq]
      have hterm : ∀ i : ι, ((q c : ℝ) + 1) * (N c i : ℝ) ≤
          (4 : ℝ) * ((q c : ℝ) * if τ i < τ k₀ then (q c : ℝ) ^ (τ k₀ - τ i) else 1) := by
        intro i
        have hq1 : (q c : ℝ) + 1 ≤ 2 * (q c : ℝ) := by linarith [hq_ge1 c]
        by_cases hlt : τ i < τ k₀
        · have hpow_ge1 : 1 ≤ (q c : ℝ) ^ (τ k₀ - τ i) :=
            Real.one_le_rpow (hq_ge1 c) (sub_pos.mpr hlt).le
          have hN_le : (N c i : ℝ) ≤ 2 * (q c : ℝ) ^ (τ k₀ - τ i) := by
            simp only [N, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
            linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (hq_pos c).le (τ k₀ - τ i))]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
          linarith [mul_le_mul hq1 hN_le (Nat.cast_nonneg _) (by positivity)]
        · simp only [N, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim, Nat.cast_one, mul_one]
          linarith
      have hprod_le : ∏ i : ι, ((q c : ℝ) + 1) * (N c i : ℝ) ≤
          ∏ i : ι, (4 : ℝ) * ((q c : ℝ) * if τ i < τ k₀ then (q c : ℝ) ^ (τ k₀ - τ i) else 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ hterm i)
      refine hprod_le.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast (q c : ℝ)]
      have hfilt_prod : ∏ i : ι, (if τ i < τ k₀ then (q c : ℝ) ^ (τ k₀ - τ i) else 1) =
          (q c : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k₀), (τ k₀ - τ i)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ τ i < τ k₀)]
        have hp1 : ∏ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k₀),
            (if τ i < τ k₀ then (q c : ℝ) ^ (τ k₀ - τ i) else 1) =
            ∏ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k₀), (q c : ℝ) ^ (τ k₀ - τ i) :=
          Finset.prod_congr rfl fun i hi ↦
            ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hi).2).elim
        have hp2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ τ i < τ k₀),
            (if τ i < τ k₀ then (q c : ℝ) ^ (τ k₀ - τ i) else 1) = 1 :=
          Finset.prod_eq_one fun i hi ↦
            ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hi).2 h).elim
        rw [hp1, hp2, mul_one, Real.rpow_sum_of_pos (hq_pos c)]
      rw [hfilt_prod, ← Real.rpow_add (hq_pos c)]
    calc ∑ idx : CoverIdx c, Metric.ediam (ballCover c idx) ^ s
        ≤ ∑ _idx : CoverIdx c, ENNReal.ofReal (2 * rad c) ^ s :=
          Finset.sum_le_sum fun idx _ ↦ ENNReal.rpow_le_rpow (hdiam c idx) hs_pos.le
      _ = ENNReal.ofReal ((Fintype.card (CoverIdx c) : ℝ) * (2 * rad c) ^ s) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_pos (by positivity)]
      _ ≤ ENNReal.ofReal (C₀ * (q c : ℝ) ^ (-δ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrad_pow : (2 * rad c) ^ s = (2 : ℝ) ^ s * (q c : ℝ) ^ (-(s * (τ k₀ + 1))) := by
            rw [Real.mul_rpow zero_le_two (hrad_pos c).le]; congr 1
            dsimp only [rad]; rw [← Real.rpow_mul (hq_pos c).le]; congr 1; ring
          rw [hrad_pow]
          have hmul := mul_le_mul_of_nonneg_right hcard_le
            (by positivity : 0 ≤ (2 : ℝ) ^ s * (q c : ℝ) ^ (-(s * (τ k₀ + 1))))
          refine hmul.trans_eq ?_
          rw [mul_assoc, mul_left_comm ((q c : ℝ) ^ E), ← Real.rpow_add (hq_pos c), ← mul_assoc]
          congr 2; dsimp only [δ]; ring
      _ ≤ ENNReal.ofReal (C₀ * ((2 : ℝ) ^ (-δ)) ^ c) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le)
          have hq2 : (2 : ℝ) ^ c ≤ (q c : ℝ) := by exact_mod_cast two_pow_le_doubleExp ha hb c
          have hpow1 : (q c : ℝ) ^ (-δ) ≤ ((2 : ℝ) ^ c) ^ (-δ) := by
            rw [Real.rpow_neg (hq_pos c).le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hq2 hδ_pos.le)
          refine hpow1.trans_eq ?_
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)), ← Real.rpow_mul zero_le_two]
          congr 1; ring
  have h2δ_lt : (2 : ℝ) ^ (-δ) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hδ_pos)
  have hgeom : Summable (fun m : ℕ ↦ C₀ * ((2 : ℝ) ^ (-δ)) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) h2δ_lt).mul_left C₀
  have hrad_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * rad n)) Filter.atTop (𝓝 0) := by
    have hq_atTop : Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_atTop_mono (fun n ↦ by exact_mod_cast two_pow_le_doubleExp ha hb n)
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have ht : Tendsto (fun n : ℕ ↦ 2 * rad n) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_nat_rpow_neg_zero (e := τ k₀ + 1) (by linarith [hτ_pos k₀]) hq_atTop).const_mul 2
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * rad n)) Filter.atTop
        (𝓝 (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rwa [ENNReal.ofReal_zero] at h1
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum
    (ι := fun n ↦ Σ m : ℕ, CoverIdx (n + m)) hs_pos.le hrad_tend
    (fun n p ↦ ballCover (n + p.1) p.2)
    (M := ENNReal.ofReal (∑' m : ℕ, C₀ * ((2 : ℝ) ^ (-δ)) ^ m)) ENNReal.ofReal_ne_top ?_ ?_ ?_
  · intro n ⟨m, idx⟩
    have hle : rad (n + m) ≤ rad n := Real.rpow_le_rpow_of_nonpos (hq_pos n)
      (by exact_mod_cast mono_doubleExp ha hb (Nat.le_add_right n m)) (by linarith [hτ_pos k₀])
    exact (hdiam (n + m) idx).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro n x hx
    rw [mem_eventuallyRealLiminfApproxSet_iff, Filter.eventually_atTop] at hx
    obtain ⟨C, hC⟩ := hx
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_max_right C n)
    have hxc := hC (max C n) (le_max_left C n)
    simp only [Pi.zero_apply, sub_zero, hm] at hxc
    obtain ⟨idx, hidx⟩ := hcov_layer (n + m) x hxc
    exact Set.mem_iUnion.mpr ⟨⟨m, idx⟩, hidx⟩
  · intro n
    rw [tsum_sigma']
    have h1 : ∀ m : ℕ, (∑' idx : CoverIdx (n + m), Metric.ediam (ballCover (n + m) idx) ^ s) ≤
        ENNReal.ofReal (C₀ * ((2 : ℝ) ^ (-δ)) ^ m) := fun m ↦ by
      rw [tsum_fintype]
      refine (hcover_sum (n + m)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le))
      rw [pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h2δ_lt.le)
    refine (tsum_le_tsum h1).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hgeom]

/-- Hausdorff dimension of the countable union of homogeneous double-exponential
eventually-liminf sets `⋃ a > 1, b > 1, \widehat{W}_n^{\{a^{b^c}\}}(τ)` holds for any positive
weight vector `τ` with no upper bound restriction. -/
theorem dimH_iUnion_doubleExp_eventuallyRealLiminfApproxSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ : ι → ℝ} (hτ_pos : ∀ i, 0 < τ i) :
    dimH (⋃ p ∈ {p : ℕ × ℕ | 1 < p.1 ∧ 1 < p.2},
        eventuallyRealLiminfApproxSet (fun c ↦ p.1 ^ (p.2 ^ c)) 0 τ) =
      ENNReal.ofReal (⨅ j : ι, ((Fintype.card ι : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / (τ j + 1)) := by
  let R : ℝ := ⨅ j : ι, ((Fintype.card ι : ℝ) +
    ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / (τ j + 1)
  refine le_antisymm ?_ ?_
  · rw [Set.biUnion_eq_iUnion, dimH_iUnion]
    refine iSup_le fun ⟨⟨a, b⟩, ha, hb⟩ ↦ ?_
    rw [ENNReal.ofReal_iInf]
    refine le_iInf fun k₀ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · simp
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have hnn : 0 ≤ ((Fintype.card ι : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k₀), (τ k₀ - τ i)) / (τ k₀ + 1) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le))
        (by linarith [hτ_pos k₀])
    exact (dimH_doubleExp_le_term ha hb hτ_pos k₀ (lt_add_of_pos_right _ hε_pos)).trans_eq (by
      rw [ENNReal.ofReal_add hnn hε_pos.le, ENNReal.ofReal_toReal hε_top])
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · simp
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let τ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty τ
    let τ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty τ
    have hτ_min_pos : 0 < τ_min := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ
      rw [show τ_min = τ j₀ from hj₀]; exact hτ_pos j₀
    let S_τ : ℝ := ∑ i : ι, τ i
    have hS_τ_nn : 0 ≤ S_τ := Finset.sum_nonneg fun i _ ↦ (hτ_pos i).le
    obtain ⟨b, hb_gt, hb_tau_lt, hb_err⟩ : ∃ b : ℕ, 1 < b ∧ (∀ i : ι, τ i + 1 < (b : ℝ)) ∧
        (1 / ((b : ℝ) - 1)) * S_τ / (τ_min + 1) ≤ ε.toReal := by
      obtain ⟨b_nat, hb_nat⟩ := exists_nat_gt
        (max (τ_max + 1) (1 + S_τ / (ε.toReal * (τ_min + 1))))
      refine ⟨max 2 b_nat, by omega, fun i ↦ ?_, ?_⟩
      · have h1 : τ i ≤ τ_max := Finset.le_sup' τ (Finset.mem_univ i)
        have h2 : τ_max + 1 < (b_nat : ℝ) := (le_max_left _ _).trans_lt hb_nat
        have h3 : (b_nat : ℝ) ≤ ((max 2 b_nat : ℕ) : ℝ) := by exact_mod_cast le_max_right 2 b_nat
        linarith
      · have h1 : 1 + S_τ / (ε.toReal * (τ_min + 1)) < ((max 2 b_nat : ℕ) : ℝ) :=
          ((le_max_right _ _).trans_lt hb_nat).trans_le (by exact_mod_cast le_max_right 2 b_nat)
        have hb1_pos : 0 < ((max 2 b_nat : ℕ) : ℝ) - 1 := by
          have : (1 : ℕ) < max 2 b_nat := by omega
          exact sub_pos.mpr (by exact_mod_cast this)
        have hden : 0 < ε.toReal * (τ_min + 1) := mul_pos hε_pos (by linarith)
        have h2 : S_τ ≤ (((max 2 b_nat : ℕ) : ℝ) - 1) * (ε.toReal * (τ_min + 1)) :=
          (div_le_iff₀ hden).mp (le_sub_iff_add_le'.mpr (add_comm (1 : ℝ) _ ▸ h1.le))
        rw [div_le_iff₀ (by linarith : 0 < τ_min + 1), one_div, inv_mul_eq_div,
          div_le_iff₀ hb1_pos]
        exact h2.trans_eq (by ring)
    have hS_ev : ∀ᶠ c in Filter.atTop, 1 < ((2 ^ (b ^ c) : ℕ) : ℝ) :=
      Filter.Eventually.of_forall fun c ↦ by
        exact_mod_cast (by have := two_le_doubleExp (a := 2) (by norm_num) hb_gt c; omega)
    have hgrow_tend : Filter.Tendsto (growthRatio (fun c ↦ ((2 ^ (b ^ c) : ℕ) : ℝ)))
        Filter.atTop (𝓝 (b : ℝ)) := by
      have hconst : growthRatio (fun c ↦ ((2 ^ (b ^ c) : ℕ) : ℝ)) = fun _ ↦ (b : ℝ) := by
        funext c
        rw [growthRatio_def]
        have heq₁ : ((2 ^ (b ^ (c + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ ((b ^ (c + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        have heq₀ : ((2 ^ (b ^ c) : ℕ) : ℝ) = (2 : ℝ) ^ ((b ^ c : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        rw [heq₁, heq₀, Real.log_rpow zero_lt_two, Real.log_rpow zero_lt_two, pow_succ,
          Nat.cast_mul, Nat.cast_pow]
        have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [pow_ne_zero c hb_ne, (Real.log_pos one_lt_two).ne']
      rw [hconst]; exact tendsto_const_nhds
    have hthm := dimH_eventuallyRealLiminfApproxSet_homogeneous_tendsto
      (S := fun c ↦ 2 ^ (b ^ c)) (τ := τ) (by exact_mod_cast hb_gt) hS_ev hgrow_tend
      hτ_pos hb_tau_lt
    have hsub_union : eventuallyRealLiminfApproxSet (fun c ↦ 2 ^ (b ^ c)) 0 τ ⊆
        ⋃ p ∈ {p : ℕ × ℕ | 1 < p.1 ∧ 1 < p.2},
          eventuallyRealLiminfApproxSet (fun c ↦ p.1 ^ (p.2 ^ c)) 0 τ :=
      fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨(2, b), ⟨by norm_num, hb_gt⟩, hx⟩
    have hR_le : R - ε.toReal ≤
        ⨅ j : ι, ((Fintype.card ι : ℝ) - (1 / ((b : ℝ) - 1)) * S_τ +
          ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / (τ j + 1) := by
      refine le_ciInf fun j ↦ ?_
      have hterm_le : R ≤ ((Fintype.card ι : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / (τ j + 1) :=
        ciInf_le (Finite.bddBelow_range _) j
      have hmin_le : τ_min ≤ τ j := Finset.inf'_le τ (Finset.mem_univ j)
      have hb1_pos : 0 < (b : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hb_gt)
      have herr_j : (1 / ((b : ℝ) - 1)) * S_τ / (τ j + 1) ≤ ε.toReal :=
        (div_le_div_of_nonneg_left (mul_nonneg (div_nonneg zero_le_one hb1_pos.le) hS_τ_nn)
          (by linarith) (by linarith)).trans hb_err
      have hsub : ((Fintype.card ι : ℝ) +
            ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / (τ j + 1) -
          (1 / ((b : ℝ) - 1)) * S_τ / (τ j + 1) =
          ((Fintype.card ι : ℝ) - (1 / ((b : ℝ) - 1)) * S_τ +
            ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / (τ j + 1) := by ring
      exact (sub_le_sub hterm_le herr_j).trans_eq hsub
    have hENN : ENNReal.ofReal R ≤ ENNReal.ofReal (R - ε.toReal) + ε := by
      rcases le_total R ε.toReal with hRε | hεR
      · exact (ENNReal.ofReal_le_ofReal hRε).trans
          (by rw [ENNReal.ofReal_toReal hε_top]; exact le_add_self)
      · have h : ENNReal.ofReal R =
            ENNReal.ofReal (R - ε.toReal) + ENNReal.ofReal ε.toReal := by
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hεR) hε_pos.le, sub_add_cancel]
        rw [ENNReal.ofReal_toReal hε_top] at h; exact h.le
    exact hENN.trans (add_le_add_left ((ENNReal.ofReal_le_ofReal hR_le).trans
      (hthm.symm.le.trans (dimH_mono hsub_union))) ε)

end DoubleExpRemark

end Papers.arxiv_2309_13338
