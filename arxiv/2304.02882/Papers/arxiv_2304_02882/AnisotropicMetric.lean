module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2304_02882.AnisotropicBoxes

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Anisotropic Metric Space and Hausdorff Dimension Comparison

This module develops the anisotropic metric `ρ[n](x, y) = max_i (2 * |x_i - y_i|)^{1 / n_i}` on
`WithAnisoMetric n` (a type wrapper around `EuclideanSpace ℝ (Fin d)`), characterizes closed
`ρ[n]`-balls in terms of closed anisotropic dyadic boxes, and proves the Hausdorff dimension
comparison bounds in Section 9 of Bruce–Pramanik.

## Main declarations

- **Anisotropic metric `ρ[n]`**: `AnisoExponentsPos`, `instAnisoExponentsPosConst`,
  `instAnisoExponentsPosVecEmpty`, `instAnisoExponentsPosVecCons`, `WithAnisoMetric`,
  `WithAnisoMetric.ext_iff`, `anisoMetricEquiv`, `anisoDist`, `instMetricSpaceWithAnisoMetric`,
  `instMeasurableSpaceWithAnisoMetric`, `instBorelSpaceWithAnisoMetric`, `dist_withAnisoMetric`,
  `mem_closedBall_anisoMetric_iff`, `closure_toSet_eq_closedBall_anisoMetric`.
- **Hausdorff dimension comparison**: `le_dimH_anisoMetric`,
  `dimH_anisoMetric_le`, `dimH_anisoMetric_closedUnitCube_two_eq_three`,
  `dimH_anisoMetric_closedUnitCube_iso_two_eq_two`, `dimH_anisoMetric_singleton_zero_eq_zero`.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{metric space section}` (Section 9, lines 1280–1304): `AnisoExponentsPos`,
  `WithAnisoMetric`, `anisoMetricEquiv`, `anisoDist`, `mem_closedBall_anisoMetric_iff`,
  `closure_toSet_eq_closedBall_anisoMetric`.
- `\label{H dim comparison}` (Section 9, lines 1305–1316): `le_dimH_anisoMetric`,
  `dimH_anisoMetric_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2304_02882

/-! ### Anisotropic metric `ρ[n]` and Hausdorff dimension comparison (Section 9) -/

section AnisoMetric

/-- Typeclass asserting that every entry of the anisotropic exponent tuple `n : Fin d → ℕ` is
at least `1`. -/
class AnisoExponentsPos {d : ℕ} (n : Fin d → ℕ) : Prop where
  /-- Positivity of every exponent `1 ≤ n i`. -/
  one_le : ∀ i : Fin d, 1 ≤ n i

/-- Constant positive exponents (including the isotropic exponent tuple `fun _ ↦ 1`) satisfy
`AnisoExponentsPos`. -/
instance instAnisoExponentsPosConst (d k : ℕ) [NeZero k] :
    AnisoExponentsPos (fun _ : Fin d ↦ k) :=
  ⟨fun _ ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)⟩

/-- Empty exponent tuple vacuously satisfies `AnisoExponentsPos`. -/
instance instAnisoExponentsPosVecEmpty : AnisoExponentsPos (![] : Fin 0 → ℕ) :=
  ⟨fun i ↦ Fin.elim0 i⟩

/-- Cons of a positive exponent onto a positive exponent tuple satisfies `AnisoExponentsPos`. -/
instance instAnisoExponentsPosVecCons {d k : ℕ} [NeZero k] {n : Fin d → ℕ}
    [hn : AnisoExponentsPos n] : AnisoExponentsPos (Matrix.vecCons k n) :=
  ⟨Fin.cases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)) hn.one_le⟩

/-- Type wrapper equipping `EuclideanSpace ℝ (Fin d)` with the anisotropic metric
`ρ[n](x, y) = max_i (2 * |x_i - y_i|)^{1 / n_i}` (and `0` when `d = 0`), avoiding typeclass
diamonds on `EuclideanSpace ℝ (Fin d)`. -/
structure WithAnisoMetric {d : ℕ} (n : Fin d → ℕ) where
  /-- The underlying point in `EuclideanSpace ℝ (Fin d)`. -/
  toEuclidean : EuclideanSpace ℝ (Fin d)
theorem WithAnisoMetric.ext_iff {d : ℕ} {n : Fin d → ℕ} {x y : WithAnisoMetric n} :
    x = y ↔ x.toEuclidean = y.toEuclidean := by cases x; cases y; simp

/-- The canonical bijection `EuclideanSpace ℝ (Fin d) ≃ WithAnisoMetric n`. -/
def anisoMetricEquiv {d : ℕ} (n : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) ≃ WithAnisoMetric n :=
  ⟨WithAnisoMetric.mk, WithAnisoMetric.toEuclidean, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem anisoMetricEquiv_apply {d : ℕ} (n : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : (anisoMetricEquiv n x).toEuclidean = x := rfl
@[simp, grind =] theorem anisoMetricEquiv_symm_apply {d : ℕ} (n : Fin d → ℕ)
    (x : WithAnisoMetric n) : (anisoMetricEquiv n).symm x = x.toEuclidean := rfl

/-- The anisotropic distance function `ρ[n](x, y) = sup_i (2 * |x_i - y_i|)^{1 / n_i}`. -/
noncomputable def anisoDist {d : ℕ} (n : Fin d → ℕ) (x y : WithAnisoMetric n) : ℝ :=
  if h : 0 < d then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
    fun i : Fin d ↦ (2 * |x.toEuclidean i - y.toEuclidean i|) ^ (1 / (n i : ℝ)) else 0
theorem anisoDist_def {d : ℕ} (n : Fin d → ℕ) (x y : WithAnisoMetric n) :
    anisoDist n x y = if h : 0 < d then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      fun i : Fin d ↦ (2 * |x.toEuclidean i - y.toEuclidean i|) ^ (1 / (n i : ℝ)) else 0 := rfl

private lemma rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases h0 : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith, hp0.ne']
  · have hab : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
    have h1 := Real.self_le_rpow_of_le_one (div_nonneg ha hab.le)
      ((div_le_one hab).mpr (by linarith)) hp1
    have h2 := Real.self_le_rpow_of_le_one (div_nonneg hb hab.le)
      ((div_le_one hab).mpr (by linarith)) hp1
    have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
      linarith
    rwa [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hab p)] at hsum

/-- `MetricSpace` instance on `WithAnisoMetric n` whenever `[AnisoExponentsPos n]`. -/
noncomputable instance instMetricSpaceWithAnisoMetric {d : ℕ} (n : Fin d → ℕ)
    [hn : AnisoExponentsPos n] : MetricSpace (WithAnisoMetric n) where
  dist := anisoDist n
  dist_self x := by
    rw [anisoDist_def]; split_ifs with hd
    · have hz : ∀ i : Fin d, (2 * |x.toEuclidean i - x.toEuclidean i|) ^ (1 / (n i : ℝ)) = 0 :=
        fun i ↦ by rw [sub_self, abs_zero, mul_zero,
          Real.zero_rpow (one_div_pos.mpr (Nat.cast_pos.mpr (hn.one_le i))).ne']
      exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hz i).le)
        ((hz ⟨0, hd⟩).symm.le.trans (Finset.le_sup' (f := fun i : Fin d ↦
          (2 * |x.toEuclidean i - x.toEuclidean i|) ^ (1 / (n i : ℝ)))
          (Finset.mem_univ (⟨0, hd⟩ : Fin d))))
    · rfl
  dist_comm x y := by
    rw [anisoDist_def, anisoDist_def]; split_ifs with hd
    · exact le_antisymm
        (Finset.sup'_le _ _ fun i _ ↦ by rw [abs_sub_comm]; exact Finset.le_sup' (fun j ↦
          (2 * |y.toEuclidean j - x.toEuclidean j|) ^ (1 / (n j : ℝ))) (Finset.mem_univ i))
        (Finset.sup'_le _ _ fun i _ ↦ by rw [abs_sub_comm]; exact Finset.le_sup' (fun j ↦
          (2 * |x.toEuclidean j - y.toEuclidean j|) ^ (1 / (n j : ℝ))) (Finset.mem_univ i))
    · rfl
  dist_triangle x y z := by
    rw [anisoDist_def, anisoDist_def, anisoDist_def]; split_ifs with hd
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hp0 : (0 : ℝ) < 1 / (n i : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (hn.one_le i))
      have hp1 : 1 / (n i : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (hn.one_le i))).mpr (by exact_mod_cast hn.one_le i)
      have htri : 2 * |x.toEuclidean i - z.toEuclidean i| ≤
          2 * |x.toEuclidean i - y.toEuclidean i| + 2 * |y.toEuclidean i - z.toEuclidean i| := by
        linarith [abs_sub_le (x.toEuclidean i) (y.toEuclidean i) (z.toEuclidean i)]
      exact ((Real.rpow_le_rpow (by positivity) htri hp0.le).trans
        (rpow_add_le_add_rpow (by positivity) (by positivity) hp0 hp1)).trans
        (add_le_add (Finset.le_sup' (fun j ↦ (2 * |x.toEuclidean j - y.toEuclidean j|) ^
            (1 / (n j : ℝ))) (Finset.mem_univ i))
          (Finset.le_sup' (fun j ↦ (2 * |y.toEuclidean j - z.toEuclidean j|) ^ (1 / (n j : ℝ)))
            (Finset.mem_univ i)))
    · simp
  eq_of_dist_eq_zero {x y} hxy := by
    rw [WithAnisoMetric.ext_iff]; ext i; rw [anisoDist_def, dite_eq_left (Fin.pos i)] at hxy
    have hle : (2 * |x.toEuclidean i - y.toEuclidean i|) ^ (1 / (n i : ℝ)) ≤ 0 :=
      (Finset.le_sup' (fun j ↦ (2 * |x.toEuclidean j - y.toEuclidean j|) ^ (1 / (n j : ℝ)))
        (Finset.mem_univ i)).trans_eq hxy
    have hzero : 2 * |x.toEuclidean i - y.toEuclidean i| = 0 := by
      by_contra hne
      exact not_lt_of_ge hle (Real.rpow_pos_of_pos (lt_of_le_of_ne (by positivity) (Ne.symm hne)) _)
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))

/-- Borel `MeasurableSpace` instance on `WithAnisoMetric n`. -/
noncomputable instance instMeasurableSpaceWithAnisoMetric {d : ℕ} (n : Fin d → ℕ)
    [AnisoExponentsPos n] : MeasurableSpace (WithAnisoMetric n) := borel (WithAnisoMetric n)
/-- `BorelSpace` instance on `WithAnisoMetric n`. -/
instance instBorelSpaceWithAnisoMetric {d : ℕ} (n : Fin d → ℕ) [AnisoExponentsPos n] :
    BorelSpace (WithAnisoMetric n) := ⟨rfl⟩
@[simp, grind =] theorem dist_withAnisoMetric {d : ℕ} {n : Fin d → ℕ} [AnisoExponentsPos n]
    (x y : WithAnisoMetric n) : dist x y = anisoDist n x y := rfl

/-- Closed `ρ`-ball characterization: for `r ≥ 0` and `[AnisoExponentsPos n]`, a point `y` lies
in the closed anisotropic ball of radius `r` centered at `x` iff `|y_i - x_i| ≤ r^{n_i} / 2` for
every coordinate `i`. -/
theorem mem_closedBall_anisoMetric_iff {d : ℕ} {n : Fin d → ℕ} [hn : AnisoExponentsPos n]
    (x y : WithAnisoMetric n) {r : ℝ} (hr : 0 ≤ r) :
    y ∈ Metric.closedBall x r ↔ ∀ i : Fin d, y.toEuclidean i ∈
      Icc (x.toEuclidean i - r ^ n i / 2) (x.toEuclidean i + r ^ n i / 2) := by
  rw [Metric.mem_closedBall, dist_withAnisoMetric, anisoDist_def]; split_ifs with hd
  · refine ⟨fun h i ↦ ?_, fun h ↦ Finset.sup'_le _ _ fun i _ ↦ ?_⟩
    · have hi := (Finset.le_sup' (fun j ↦ (2 * |y.toEuclidean j - x.toEuclidean j|) ^
        (1 / (n j : ℝ))) (Finset.mem_univ i)).trans h
      have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn.one_le i)
      have hpow : 2 * |y.toEuclidean i - x.toEuclidean i| ≤ r ^ n i := by
        have h1 := Real.rpow_le_rpow (by positivity) hi hni_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hni_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at h1
      have habs := abs_le.mp (by linarith : |y.toEuclidean i - x.toEuclidean i| ≤ r ^ n i / 2)
      exact ⟨by linarith, by linarith⟩
    · have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn.one_le i)
      have hpow : 2 * |y.toEuclidean i - x.toEuclidean i| ≤ r ^ n i := by
        have habs : |y.toEuclidean i - x.toEuclidean i| ≤ r ^ n i / 2 :=
          abs_le.mpr ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
        linarith
      have h1 := Real.rpow_le_rpow (by positivity) hpow (one_div_pos.mpr hni_pos).le
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hr, mul_one_div_cancel hni_pos.ne',
        Real.rpow_one] at h1
  · exact ⟨fun _ i ↦ (hd (Fin.pos i)).elim, fun _ ↦ hr⟩

/-- Every closed anisotropic dyadic box equals the closed `ρ`-ball centered at `Q.center n` with
radius `Q.length`. -/
theorem closure_toSet_eq_closedBall_anisoMetric {d : ℕ} {n : Fin d → ℕ} [AnisoExponentsPos n]
    (Q : AnisoBox d) :
    anisoMetricEquiv n '' closure (Q.toSet n) =
      Metric.closedBall (anisoMetricEquiv n (Q.center n)) Q.length := by
  ext y; rw [mem_closedBall_anisoMetric_iff _ _ Q.length_pos.le]
  constructor
  · rintro ⟨x, hx, rfl⟩ i; rw [Q.closure_toSet] at hx; have hxi := hx i
    simp only [anisoMetricEquiv_apply, AnisoBox.center_apply, ← Q.sideLen_eq_length_pow n i,
      mem_Icc] at hxi ⊢
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · intro hy; refine ⟨y.toEuclidean, ?_, rfl⟩; rw [Q.closure_toSet]; intro i; have hyi := hy i
    simp only [anisoMetricEquiv_apply, AnisoBox.center_apply, ← Q.sideLen_eq_length_pow n i,
      mem_Icc] at hyi ⊢
    exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩

private lemma ediam_anisoBox_le {d : ℕ} {n : Fin d → ℕ} [AnisoExponentsPos n] (Q : AnisoBox d) :
    Metric.ediam (anisoMetricEquiv n '' Q.toSet n) ≤ ENNReal.ofReal (2 * Q.length) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  have hsub : anisoMetricEquiv n '' Q.toSet n ⊆
      Metric.closedBall (anisoMetricEquiv n (Q.center n)) Q.length := by
    rw [← closure_toSet_eq_closedBall_anisoMetric Q]; exact image_mono subset_closure
  have hx' := Metric.mem_closedBall.mp (hsub hx); have hy' := Metric.mem_closedBall.mp (hsub hy)
  calc dist x y ≤ dist x (anisoMetricEquiv n (Q.center n)) +
        dist (anisoMetricEquiv n (Q.center n)) y := dist_triangle _ _ _
    _ = dist x (anisoMetricEquiv n (Q.center n)) +
        dist y (anisoMetricEquiv n (Q.center n)) := by rw [dist_comm y]
    _ ≤ 2 * Q.length := by linarith

private lemma anisoContent_le_of_anisoMetric_set {d : ℕ} {n : Fin d → ℕ} [AnisoExponentsPos n]
    {s : ℝ} (hs : 0 ≤ s) (U : Set (WithAnisoMetric n)) (hU : Metric.ediam U ≤ 1) :
    anisoContent n s ((anisoMetricEquiv n) ⁻¹' U) ≤
      (3 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * ⨆ _ : U.Nonempty, Metric.ediam U ^ s := by
  classical
  by_cases hne : U.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hdiam_fin : Metric.ediam U ≠ ⊤ := (lt_of_le_of_lt hU ENNReal.one_lt_top).ne
    by_cases hdiam0 : Metric.ediam U = 0
    · have hsub_sing : (anisoMetricEquiv n) ⁻¹' U ⊆ {y₀.toEuclidean} := fun x hx ↦ by
        have heq : anisoMetricEquiv n x = y₀ := edist_eq_zero.mp (le_antisymm
          ((Metric.edist_le_ediam_of_mem (mem_preimage.mp hx) hy₀).trans_eq hdiam0) zero_le)
        rw [mem_singleton_iff, ← anisoMetricEquiv_apply n x, heq]
      have hzero_or : anisoContent n s {y₀.toEuclidean} ≤
          (3 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * (0 : ℝ≥0∞) ^ s := by
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have hle1 : anisoContent n 0 {y₀.toEuclidean} ≤ 1 :=
            (anisoContent_le_of_subset_toSet (Q := AnisoBox.ofPoint n 0 y₀.toEuclidean)
              (singleton_subset_iff.mpr (AnisoBox.mem_ofPoint n 0 y₀.toEuclidean))).trans (by simp)
          refine hle1.trans ?_
          simp only [ENNReal.rpow_zero, mul_one]
          exact one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 3)
        · rw [anisoContent_singleton_eq_zero n hs_pos]; exact zero_le
      refine (anisoContent_mono hsub_sing).trans (hzero_or.trans ?_); rw [hdiam0]
      exact mul_le_mul_right (le_iSup (fun _ : U.Nonempty ↦ (0 : ℝ≥0∞) ^ s) ⟨y₀, hy₀⟩) _
    · set r : ℝ := (Metric.ediam U).toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hdiam0 hdiam_fin
      have hr_ofReal : ENNReal.ofReal r = Metric.ediam U := ENNReal.ofReal_toReal hdiam_fin
      set j : ℤ := ⌊-(Real.log r / Real.log 2)⌋
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp2 : Real.exp (Real.log 2 * (-j : ℝ)) = (2 : ℝ) ^ (-j) := by
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          show (-j : ℝ) = ((-j : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]
      have hcomm : Real.log 2 * (-j : ℝ) = -((j : ℝ) * Real.log 2) := by ring
      have hpow_ge : r ≤ (2 : ℝ) ^ (-j) := by
        have hm := mul_le_mul_of_nonneg_right
          (Int.floor_le (-(Real.log r / Real.log 2))) hlog2_pos.le
        rw [neg_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at hm
        have h3 := Real.exp_le_exp.mpr (by rw [hcomm]; exact le_neg.mp hm :
          Real.log r ≤ Real.log 2 * (-j : ℝ))
        rwa [Real.exp_log hr_pos, hexp2] at h3
      have hpow_le : (2 : ℝ) ^ (-j) < 2 * r := by
        have hm := mul_lt_mul_of_pos_right
          (Int.lt_floor_add_one (-(Real.log r / Real.log 2))) hlog2_pos
        rw [add_mul, neg_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at hm
        have h2 : Real.log 2 * (-j : ℝ) < Real.log (2 * r) := by
          rw [hcomm, Real.log_mul (by norm_num) hr_pos.ne']
          have hp := sub_pos.mpr hm; rw [sub_neg_eq_add, add_assoc] at hp
          exact neg_lt_iff_pos_add'.mpr hp
        have h3 := Real.exp_lt_exp.mpr h2; rwa [Real.exp_log (by positivity), hexp2] at h3
      let Q₀ := AnisoBox.ofPoint n j y₀.toEuclidean
      let F : Finset (AnisoBox d) := (Fintype.piFinset fun i : Fin d ↦
        Finset.Icc (Q₀.coord i - 1) (Q₀.coord i + 1)).image (fun c ↦ ⟨j, c⟩)
      have hsub_F : (anisoMetricEquiv n) ⁻¹' U ⊆ ⋃ Q ∈ (F : Set (AnisoBox d)), Q.toSet n := by
        intro x hx
        have hdist : dist (anisoMetricEquiv n x) y₀ ≤ r := by
          rw [← ENNReal.ofReal_le_ofReal_iff hr_pos.le, hr_ofReal, ← edist_dist]
          exact Metric.edist_le_ediam_of_mem (mem_preimage.mp hx) hy₀
        have hball := (mem_closedBall_anisoMetric_iff y₀ (anisoMetricEquiv n x) hr_pos.le).mp
          (Metric.mem_closedBall.mpr hdist)
        let Qx := AnisoBox.ofPoint n j x
        refine mem_iUnion₂.mpr ⟨Qx, ?_, AnisoBox.mem_ofPoint n j x⟩
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨Qx.coord, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, rfl⟩
        have hxi : (Qx.coord i : ℝ) * Q₀.sideLen n i ≤ x i ∧
            x i < (Qx.coord i : ℝ) * Q₀.sideLen n i + Q₀.sideLen n i := AnisoBox.mem_ofPoint n j x i
        have hyi : (Q₀.coord i : ℝ) * Q₀.sideLen n i ≤ y₀.toEuclidean i ∧
            y₀.toEuclidean i < (Q₀.coord i : ℝ) * Q₀.sideLen n i + Q₀.sideLen n i :=
          AnisoBox.mem_ofPoint n j y₀.toEuclidean i
        have hbi : y₀.toEuclidean i - r ^ n i / 2 ≤ x i ∧ x i ≤ y₀.toEuclidean i + r ^ n i / 2 :=
          hball i
        have hrn_le : r ^ n i ≤ Q₀.sideLen n i := by
          rw [Q₀.sideLen_eq_length_pow n i]; exact pow_le_pow_left₀ hr_pos.le hpow_ge (n i)
        have hside_pos : 0 < Q₀.sideLen n i := Q₀.sideLen_pos n i
        have h1' : Q₀.coord i - 1 < Qx.coord i + 1 := by
          have h1 : ((Q₀.coord i - 1 : ℤ) : ℝ) * Q₀.sideLen n i <
              ((Qx.coord i : ℤ) + 1 : ℝ) * Q₀.sideLen n i := by
            push_cast; linarith [hxi.2, hyi.1, hbi.1, hrn_le]
          exact_mod_cast lt_of_mul_lt_mul_right h1 hside_pos.le
        have h2' : Qx.coord i < Q₀.coord i + 2 := by
          have h2 : (Qx.coord i : ℝ) * Q₀.sideLen n i <
              ((Q₀.coord i + 2 : ℤ) : ℝ) * Q₀.sideLen n i := by
            push_cast; linarith [hxi.1, hyi.2, hbi.2, hrn_le]
          exact_mod_cast lt_of_mul_lt_mul_right h2 hside_pos.le
        omega
      have hcard_F : F.card ≤ 3 ^ d := by
        refine Finset.card_image_le.trans ?_; rw [Fintype.card_piFinset]
        simp [fun i : Fin d ↦ (by rw [Int.card_Icc]; omega :
          (Finset.Icc (Q₀.coord i - 1) (Q₀.coord i + 1)).card = 3)]
      refine (iInf₂_le (F : Set (AnisoBox d)) hsub_F).trans ?_
      rw [tsum_fintype, show (∑ Q : (F : Set (AnisoBox d)), ENNReal.ofReal (Q.1.length ^ s)) =
        ∑ Q ∈ F, ENNReal.ofReal (Q.length ^ s) by
        simpa using Finset.sum_coe_sort F (fun Q ↦ ENNReal.ofReal (Q.length ^ s))]
      have hterm_Q : ∀ Q ∈ F,
          ENNReal.ofReal (Q.length ^ s) ≤ (2 : ℝ≥0∞) ^ s * Metric.ediam U ^ s := fun Q hQF ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hQF
        exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hpow_le.le hs)).trans_eq
          (by rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.ofReal_ofNat, hr_ofReal])
      have hsum_le : ∑ Q ∈ F, ENNReal.ofReal (Q.length ^ s) ≤
          (3 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * Metric.ediam U ^ s :=
        calc ∑ Q ∈ F, ENNReal.ofReal (Q.length ^ s)
            ≤ ∑ _Q ∈ F, (2 : ℝ≥0∞) ^ s * Metric.ediam U ^ s := Finset.sum_le_sum hterm_Q
          _ = (F.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s * Metric.ediam U ^ s) := by simp
          _ ≤ (3 : ℝ≥0∞) ^ d * ((2 : ℝ≥0∞) ^ s * Metric.ediam U ^ s) :=
              mul_le_mul_left (by exact_mod_cast hcard_F) _
          _ = (3 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * Metric.ediam U ^ s := by ring
      exact hsum_le.trans
        (mul_le_mul_right (le_iSup (fun _ : U.Nonempty ↦ Metric.ediam U ^ s) ⟨y₀, hy₀⟩) _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, preimage_empty, anisoContent_empty]; exact zero_le

private lemma anisoContent_le_hausdorffMeasure_anisoMetric {d : ℕ} {n : Fin d → ℕ}
    [AnisoExponentsPos n] {s : ℝ} (hs : 0 ≤ s) (E : Set (EuclideanSpace ℝ (Fin d))) :
    anisoContent n s E ≤ (3 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * μH[s] (anisoMetricEquiv n '' E) := by
  set C : ℝ≥0∞ := (3 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s
  have hC_ne0 : C ≠ 0 := mul_ne_zero (pow_ne_zero d (by norm_num))
    (ENNReal.rpow_pos (by norm_num : (0 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top).ne'
  have hC_ne_top : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofNat_ne_top)
  rw [Measure.hausdorffMeasure_apply]
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one le_rfl) _)
  rw [mul_comm C, ← ENNReal.div_le_iff_le_mul (Or.inl hC_ne0) (Or.inl hC_ne_top)]
  refine le_iInf fun t ↦ le_iInf fun hcov ↦ le_iInf fun hdiam ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hC_ne0) (Or.inl hC_ne_top), mul_comm _ C]
  have hE_sub : E ⊆ ⋃ k : ℕ, (anisoMetricEquiv n) ⁻¹' t k := fun x hx ↦
    let ⟨k, hk⟩ := mem_iUnion.mp (hcov (mem_image_of_mem _ hx)); mem_iUnion.mpr ⟨k, hk⟩
  exact ((anisoContent_mono hE_sub).trans (anisoContent_iUnion_le n s _)).trans
    ((tsum_le_tsum fun k ↦ anisoContent_le_of_anisoMetric_set hs (t k) (hdiam k)).trans_eq
      ENNReal.tsum_mul_left)

/-- **Hausdorff dimension lower comparison**: for `1 ≤ d`, `[AnisoExponentsPos n]`, and any
`E ⊆ EuclideanSpace ℝ (Fin d)`,
`ENNReal.ofReal (S[n] - (d - (dimH E).toReal) * N[n]) ≤ dimH (anisoMetricEquiv n '' E)`. -/
theorem le_dimH_anisoMetric {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ} [hn : AnisoExponentsPos n]
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal ((anisoSum n : ℝ) - ((d : ℝ) - (dimH E).toReal) * (anisoMax n : ℝ)) ≤
      dimH (anisoMetricEquiv n '' E) := by
  set B : ℝ := (anisoSum n : ℝ) - ((d : ℝ) - (dimH E).toReal) * (anisoMax n : ℝ)
  by_cases hB : B ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hB]; exact zero_le
  · push Not at hB; refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    have hx_ne_top : x ≠ ⊤ := (hx.trans_le le_top).ne; let s : ℝ≥0 := x.toNNReal
    have hpos_c : 0 < anisoContent n (s : ℝ) E := anisoContent_pos_of_lt_dimH hd hn.one_le
      s.coe_nonneg ((ENNReal.lt_ofReal_iff_toReal_lt hx_ne_top).mp hx)
    have hH_ne0 : μH[(s : ℝ)] (anisoMetricEquiv n '' E) ≠ 0 := fun h0 ↦ by
      have hle := anisoContent_le_hausdorffMeasure_anisoMetric (n := n) s.coe_nonneg E
      rw [h0, mul_zero] at hle; exact hpos_c.not_ge hle
    rw [← ENNReal.coe_toNNReal hx_ne_top]; exact le_dimH_of_hausdorffMeasure_ne_zero hH_ne0

private lemma hausdorffMeasure_anisoMetric_box_lt_top {d : ℕ} {n : Fin d → ℕ}
    [AnisoExponentsPos n] (Q : AnisoBox d) :
    μH[(anisoSum n : ℝ)] (anisoMetricEquiv n '' Q.toSet n) < ⊤ := by
  let r : ℕ → ℝ≥0∞ := fun T ↦ ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(Q.level + (T : ℤ)))))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hreal : Tendsto (fun T : ℕ ↦ 2 * (2 : ℝ) ^ (-(Q.level + (T : ℤ)))) atTop (𝓝 0) := by
      rw [show (fun T : ℕ ↦ 2 * (2 : ℝ) ^ (-(Q.level + (T : ℤ)))) =
        fun T : ℕ ↦ (2 * (2 : ℝ) ^ (-Q.level)) * ((2 : ℝ)⁻¹) ^ T from funext fun T ↦ by
        rw [neg_add, zpow_add₀ (by norm_num), zpow_neg (2 : ℝ) (T : ℤ), zpow_natCast, inv_pow,
          mul_assoc]]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num)).const_mul (2 * (2 : ℝ) ^ (-Q.level))
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  let ι : ℕ → Type := fun T ↦ {q : AnisoBox d // q ∈ Q.descendants n T}
  let t : ∀ T : ℕ, ι T → Set (WithAnisoMetric n) := fun T q ↦ anisoMetricEquiv n '' q.1.toSet n
  have ht : ∀ᶠ T in atTop, ∀ q : ι T, Metric.ediam (t T q) ≤ r T :=
    Eventually.of_forall fun T q ↦ by
      have hlev : q.1.level = Q.level + (T : ℤ) := (AnisoBox.mem_descendants_iff.mp q.2).1
      simpa [t, r, AnisoBox.length_def, hlev] using ediam_anisoBox_le (n := n) q.1
  have hcov : ∀ᶠ T in atTop, anisoMetricEquiv n '' Q.toSet n ⊆ ⋃ q : ι T, t T q :=
    Eventually.of_forall fun T _ ⟨x, hxQ, hxy⟩ ↦ by
      have hx' : x ∈ ⋃ q ∈ Q.descendants n T, q.toSet n := by
        rw [AnisoBox.biUnion_descendants]; exact hxQ
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx'
      exact hxy ▸ mem_iUnion.mpr ⟨⟨q, hq⟩, mem_image_of_mem _ hxq⟩
  have hbound : ∀ T : ℕ, ∑ q : ι T, Metric.ediam (t T q) ^ (anisoSum n : ℝ) ≤
      ENNReal.ofReal ((2 * Q.length) ^ (anisoSum n)) := fun T ↦ by
    have hterm : ∀ q : ι T, Metric.ediam (t T q) ^ (anisoSum n : ℝ) ≤
        ENNReal.ofReal ((2 * ((2 : ℝ) ^ (-(Q.level + (T : ℤ))))) ^ (anisoSum n)) := fun q ↦ by
      have hlev : q.1.level = Q.level + (T : ℤ) := (AnisoBox.mem_descendants_iff.mp q.2).1
      have hd1 : Metric.ediam (t T q) ≤
          ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(Q.level + (T : ℤ))))) := by
        simpa [t, AnisoBox.length_def, hlev] using ediam_anisoBox_le (n := n) q.1
      exact (ENNReal.rpow_le_rpow hd1 (Nat.cast_nonneg _)).trans_eq
        (by rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)])
    have hcard_ι : Fintype.card (ι T) = 2 ^ (T * anisoSum n) := by
      dsimp only [ι]; rw [Fintype.card_coe, Q.card_descendants n T]
    refine (Finset.sum_le_sum fun q _ ↦ hterm q).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ι, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show ((2 ^ (T * anisoSum n) : ℕ) : ℝ) = ((2 : ℝ) ^ T) ^ (anisoSum n) by
      push_cast; rw [pow_mul], ← mul_pow, AnisoBox.length_def]; congr 1
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg (2 : ℝ) (T : ℤ), zpow_natCast]
    have h2T : (2 : ℝ) ^ T ≠ 0 := by positivity
    field_simp [h2T]
  exact ((Measure.hausdorffMeasure_le_liminf_sum (anisoSum n : ℝ) _ r hr t ht hcov).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently)).trans_lt
      ENNReal.ofReal_lt_top

/-- **Hausdorff dimension upper bound**: for `[AnisoExponentsPos n]` and any
`E ⊆ EuclideanSpace ℝ (Fin d)`, `dimH (anisoMetricEquiv n '' E) ≤ (anisoSum n : ℝ≥0∞)`. -/
theorem dimH_anisoMetric_le {d : ℕ} {n : Fin d → ℕ} [AnisoExponentsPos n]
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH (anisoMetricEquiv n '' E) ≤ (anisoSum n : ℝ≥0∞) := by
  have hcov_univ : (Set.univ : Set (WithAnisoMetric n)) =
      ⋃ c : (Fin d → ℤ), anisoMetricEquiv n '' (AnisoBox.mk 0 c).toSet n := by
    ext y; simp only [mem_univ, mem_iUnion, true_iff]
    exact ⟨(AnisoBox.ofPoint n 0 y.toEuclidean).coord,
      y.toEuclidean, AnisoBox.mem_ofPoint n 0 y.toEuclidean, rfl⟩
  exact (dimH_mono (subset_univ _)).trans (by
    rw [hcov_univ, dimH_iUnion]
    exact iSup_le fun c ↦ dimH_le_of_hausdorffMeasure_ne_top (d := (anisoSum n : ℝ≥0))
      (hausdorffMeasure_anisoMetric_box_lt_top (n := n) ⟨0, c⟩).ne)

end AnisoMetric

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma nonempty_interior_closedUnitCube_two : (interior (closedUnitCube 2)).Nonempty := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  refine ⟨p, mem_interior.mpr ⟨Metric.ball p (1 / 4), fun x hx i ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  have hxi : |x i - p i| < 1 / 4 := (by
    rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) i :
    |x i - p i| ≤ dist x p).trans_lt (Metric.mem_ball.mp hx)
  have hpi : p i = 1 / 2 := rfl; rw [hpi, abs_lt] at hxi; exact ⟨by linarith, by linarith⟩

/-- Positive anisotropic witness: for `n = ![1, 2]` on `ℝ²`, the unit cube `[0, 1]²` has
anisotropic Hausdorff dimension exactly `S[n] = 3`. -/
theorem dimH_anisoMetric_closedUnitCube_two_eq_three :
    dimH (anisoMetricEquiv (![1, 2] : Fin 2 → ℕ) '' closedUnitCube 2) = 3 := by
  have hS : anisoSum (![1, 2] : Fin 2 → ℕ) = 3 := by rw [anisoSum_def, Fin.sum_univ_two]; rfl
  have hdim : (dimH (closedUnitCube 2)).toReal = 2 := by
    rw [Real.dimH_of_nonempty_interior nonempty_interior_closedUnitCube_two,
      finrank_euclideanSpace_fin, ENNReal.toReal_natCast]; norm_num
  refine le_antisymm ?_ ?_
  · simpa [hS] using dimH_anisoMetric_le (n := (![1, 2] : Fin 2 → ℕ)) (closedUnitCube 2)
  · have hlo := le_dimH_anisoMetric (by omega) (n := (![1, 2] : Fin 2 → ℕ)) (closedUnitCube 2)
    rw [hS, hdim] at hlo; simpa using hlo

/-- Isotropic consistency witness: for `n = fun _ ↦ 1` on `ℝ²`, the unit cube `[0, 1]²` has
anisotropic Hausdorff dimension exactly `2`. -/
theorem dimH_anisoMetric_closedUnitCube_iso_two_eq_two :
    dimH (anisoMetricEquiv (fun _ : Fin 2 ↦ 1) '' closedUnitCube 2) = 2 := by
  have hS : anisoSum (fun _ : Fin 2 ↦ 1) = 2 := by simp [anisoSum_def]
  have hdim : (dimH (closedUnitCube 2)).toReal = 2 := by
    rw [Real.dimH_of_nonempty_interior nonempty_interior_closedUnitCube_two,
      finrank_euclideanSpace_fin, ENNReal.toReal_natCast]; norm_num
  refine le_antisymm ?_ ?_
  · simpa [hS] using dimH_anisoMetric_le (n := fun _ : Fin 2 ↦ 1) (closedUnitCube 2)
  · have hlo := le_dimH_anisoMetric (by omega) (n := fun _ : Fin 2 ↦ 1) (closedUnitCube 2)
    rw [hS, hdim] at hlo; simpa using hlo

/-- Zero-dimensional negative witness: a singleton in `(ℝ², ρ[1, 2])` has Hausdorff dimension `0`,
showing the upper bound `dimH ≤ S[n]` is strict on small sets. -/
theorem dimH_anisoMetric_singleton_zero_eq_zero :
    dimH (anisoMetricEquiv (![1, 2] : Fin 2 → ℕ) '' {(0 : EuclideanSpace ℝ (Fin 2))}) = 0 := by
  rw [Set.image_singleton, dimH_singleton]

end Witnesses

end Papers.arxiv_2304_02882
