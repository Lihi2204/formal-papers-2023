module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Espínola, Maria Japón, Daniel Souza,
   "Orbital Lipschitzian mappings and semigroup actions on metric spaces", arXiv:2306.14303,
   https://arxiv.org/abs/2306.14303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14303.NormalStructureActions
public import PaperLib.Topology.MetricSpace.IsbellHull
public import PaperLib.Topology.MetricSpace.LifschitzChar

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2306_14303.LifschitzActions

/-!
# Normal-Structure Applications: Lim--Xu, Casini--Maluta, Prus's Map, and Hyperconvex Spaces

This module formalizes the Section 2 fixed-point theorems (Lim--Xu and Casini--Maluta) and the
Section 5 applications in Remark `\ref{ExP}` of Rafael Espínola, Maria Japón, and Daniel Souza,
*"Orbital Lipschitzian mappings and semigroup actions on metric spaces"* (`arXiv:2306.14303`).

## Main declarations

- `fixedPt_of_bounded_isMetricUniformNormal_hasSeqPropertyP_isUniformlyLipschitz` and
  `fixedPt_of_isClosed_convex_isBounded_banachNormalCoeff_lt_one` (in `Papers.«arxiv-2306.14303»`):
  the Lim--Xu and Casini--Maluta (`\ref{normal}`) fixed-point theorems.
- `Papers.«arxiv-2306.14303».prusMap`, `Papers.«arxiv-2306.14303».prusMap_def`,
  `Papers.«arxiv-2306.14303».prusMap_zero`, `Papers.«arxiv-2306.14303».prusMap_succ`,
  `Papers.«arxiv-2306.14303».isometry_prusMap`,
  `Papers.«arxiv-2306.14303».isUniformlyLipschitz_prusMap_one`,
  `Papers.«arxiv-2306.14303».no_fixedPt_prusMap`,
  `Papers.«arxiv-2306.14303».isBounded_iterOrbit_prusMap`,
  `Papers.«arxiv-2306.14303».not_hasSeqPropertyP_lp_top_via_prusMap`,
  `Papers.«arxiv-2306.14303».lifschitzChar_lp_top_eq_one_via_prusMap`:
  Prus's shift-limsup isometry on `\ell^\infty(\mathbb{N})` showing failure of sequential
  property (P) and `\kappa(\ell_\infty) = 1`.
- `Papers.«arxiv-2306.14303».hasNetPropertyP_piLp_top`,
  `Papers.«arxiv-2306.14303».commonFixedPt_piLp_top_of_lt_sqrt_two`,
  `Papers.«arxiv-2306.14303».fixedPt_piLp_top_of_lt_sqrt_two`,
  `Papers.«arxiv-2306.14303».lifschitzChar_piLp_top_eq_one_and_metricNormalCoeff_eq_half`:
  applications to `(\mathbb{R}^n, \|\cdot\|_\infty)`.
- `Papers.«arxiv-2306.14303».hasNetPropertyP_isbellHull`,
  `Papers.«arxiv-2306.14303».commonFixedPt_isbellHull_of_lt_sqrt_two`,
  `Papers.«arxiv-2306.14303».fixedPt_isbellHull_of_lt_sqrt_two`: applications to Isbell hyperconvex
  hulls of compact metric spaces.

## Source correspondence

- `main.tex`, Section 2:
  - Theorem `\ref{normal}` (L273, Casini--Maluta):
    `Papers.«arxiv-2306.14303».fixedPt_of_isClosed_convex_isBounded_banachNormalCoeff_lt_one`.
  - Lim--Xu Theorem (L306, in `Papers.«arxiv-2306.14303»`):
    `fixedPt_of_bounded_isMetricUniformNormal_hasSeqPropertyP_isUniformlyLipschitz`.
- `main.tex`, Section 4 (Example L796) and Section 5,
  Remark `\ref{ExP}` (L1047):
  - Prus's shift-limsup map: `Papers.«arxiv-2306.14303».prusMap`,
    `Metric.metricNormalCoeff_lp_top_eq_half`,
    `Papers.«arxiv-2306.14303».not_hasSeqPropertyP_lp_top_via_prusMap`,
    `Papers.«arxiv-2306.14303».lifschitzChar_lp_top_eq_one_via_prusMap`.
  - Finite-dimensional `\ell^\infty`: `Papers.«arxiv-2306.14303».hasNetPropertyP_piLp_top`,
    `Papers.«arxiv-2306.14303».commonFixedPt_piLp_top_of_lt_sqrt_two`,
    `Papers.«arxiv-2306.14303».fixedPt_piLp_top_of_lt_sqrt_two`,
    `Papers.«arxiv-2306.14303».lifschitzChar_piLp_top_eq_one_and_metricNormalCoeff_eq_half`.
  - Isbell hyperconvex hull: `Papers.«arxiv-2306.14303».hasNetPropertyP_isbellHull`,
    `Papers.«arxiv-2306.14303».commonFixedPt_isbellHull_of_lt_sqrt_two`,
    `Papers.«arxiv-2306.14303».fixedPt_isbellHull_of_lt_sqrt_two`.
-/

@[expose] public section

namespace Papers.arxiv_2306_14303

open Metric Filter Set
open scoped ENNReal NNReal Topology

/-! ### Lim--Xu and Casini--Maluta Theorems -/

section LimXuAndCasiniMaluta

/-- **Lim--Xu Theorem**: every uniformly `k`-Lipschitzian self-map `T` on a nonempty bounded
metric space `X` with uniform metric normal structure and sequential property (P) has a fixed point
whenever `k < \tilde{N}(X)^{-1/2}`. -/
theorem fixedPt_of_bounded_isMetricUniformNormal_hasSeqPropertyP_isUniformlyLipschitz
    {X : Type*} [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (hUN : IsMetricUniformNormal X) (hP : HasSeqPropertyP X) {T : X → X} {k : ℝ}
    (hT : IsUniformlyLipschitz T k)
    (hk : ENNReal.ofReal k < (ENNReal.ofReal (metricNormalCoeff X)) ^ (-1 / 2 : ℝ)) :
    ∃ z : X, Function.IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact fixedPt_of_isOrbitUniformlyLipschitz_of_hasSeqPropertyP hUN hP
    hT.isOrbitUniformlyLipschitz hk ⟨x₀, BoundedSpace.bounded_univ.subset (Set.subset_univ _)⟩

/-- **Casini--Maluta Theorem**: if `E` is a real Banach space with `banachNormalCoeff E < 1`,
`C : Set E` is nonempty, closed, convex, and bounded, and `T : C → C` is uniformly `k`-Lipschitzian
with `k < N(E)^{-1/2}`, then `T` has a fixed point in `C`. -/
theorem fixedPt_of_isClosed_convex_isBounded_banachNormalCoeff_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : banachNormalCoeff E < 1) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcvx : Convex ℝ C) (hCbd : Bornology.IsBounded C) {T : C → C} {k : ℝ}
    (hT : IsUniformlyLipschitz T k)
    (hk : ENNReal.ofReal k < (ENNReal.ofReal (banachNormalCoeff E)) ^ (-1 / 2 : ℝ)) :
    ∃ x : C, Function.IsFixedPt T x := by
  rcases subsingleton_or_nontrivial C with hsub | hnt
  · obtain ⟨x₀, hx₀⟩ := hCne
    exact ⟨⟨x₀, hx₀⟩, Subsingleton.elim _ _⟩
  have hRefl := surjective_inclusionInDoubleDual_of_banachNormalCoeff_lt_one hE
  have hPC : HasSeqPropertyP C := hasSeqPropertyP_of_isClosed_convex_of_reflexive hRefl C hCcl hCcvx
  have hcoeff_le : metricNormalCoeff C ≤ banachNormalCoeff E :=
    metricNormalCoeff_subtype_le_banachNormalCoeff C hCcl hCcvx
  have hUNC : IsMetricUniformNormal C := by
    rw [isMetricUniformNormal_iff]
    exact lt_of_le_of_lt hcoeff_le hE
  have hkC : ENNReal.ofReal k < (ENNReal.ofReal (metricNormalCoeff C)) ^ (-1 / 2 : ℝ) := by
    have hNC0 : 0 < metricNormalCoeff C :=
      lt_of_lt_of_le (by norm_num) (half_le_metricNormalCoeff C)
    have hpow : (ENNReal.ofReal (banachNormalCoeff E)) ^ (-1 / 2 : ℝ) ≤
        (ENNReal.ofReal (metricNormalCoeff C)) ^ (-1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le hNC0 hcoeff_le),
        ENNReal.ofReal_rpow_of_pos hNC0]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hNC0 hcoeff_le (by norm_num))
    exact lt_of_lt_of_le hk hpow
  have : Nonempty C := hCne.to_subtype
  have : BoundedSpace C := by
    refine ⟨(Metric.isBounded_iff_ediam_ne_top).mpr ?_⟩
    have hiso : Isometry (Subtype.val : C → E) := fun _ _ ↦ rfl
    rw [← hiso.ediam_image Set.univ, Set.image_univ, Subtype.range_coe]
    exact hCbd.ediam_ne_top
  exact fixedPt_of_bounded_isMetricUniformNormal_hasSeqPropertyP_isUniformlyLipschitz
    hUNC hPC hT hkC

end LimXuAndCasiniMaluta

/-! ### Prus's Map on `\ell^\infty(\mathbb{N})` and Finite-Dimensional / Isbell Applications -/

section RemarkExP

private lemma half_rpow_neg_half_eq_sqrt_two :
    (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
  rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two, Real.sqrt_eq_rpow]
  norm_num

private lemma one_lt_half_rpow_neg_half :
    ENNReal.ofReal 1 < (ENNReal.ofReal (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
  refine ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _) |>.mpr ?_
  rw [half_rpow_neg_half_eq_sqrt_two, Real.lt_sqrt (by norm_num)]
  norm_num

private lemma lp_top_isBoundedUnder (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦ (x n : ℝ)) := by
  refine Filter.isBoundedUnder_of ⟨‖x‖, fun n ↦ ?_⟩
  exact (le_abs_self (x n)).trans (by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x n)

private lemma lp_top_isCoboundedUnder (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ (x n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦ by
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero x n
    rw [Real.norm_eq_abs, abs_le] at h
    exact h.1

private lemma abs_limsup_lp_top_le (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    |Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop| ≤ ‖x‖ := by
  have hlim_le : Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop ≤ ‖x‖ := by
    refine Filter.limsup_le_of_le (lp_top_isCoboundedUnder x)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    exact (le_abs_self (x n)).trans (by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x n)
  have hlim_ge : -‖x‖ ≤ Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun n ↦ by
      have h := lp.norm_apply_le_norm ENNReal.top_ne_zero x n
      rw [Real.norm_eq_abs, abs_le] at h
      exact h.1) (lp_top_isBoundedUnder x)
  exact abs_le.mpr ⟨hlim_ge, hlim_le⟩

/-- Prus's shift-limsup map on `ℓ^∞(ℕ, ℝ)`: `(prusMap x) 0 = 1 + limsup_n x_n` and
`(prusMap x) (n + 1) = x n`. -/
noncomputable def prusMap (x : lp (fun _ : ℕ ↦ ℝ) ⊤) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun k ↦ match k with
    | 0 => 1 + Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop
    | n + 1 => x n, by
    refine memℓp_infty ⟨1 + ‖x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases k with _ | n
    · dsimp only
      rw [Real.norm_eq_abs]
      calc |1 + Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop|
          ≤ |(1 : ℝ)| + |Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop| := abs_add_le _ _
        _ ≤ 1 + ‖x‖ := by norm_num; exact abs_limsup_lp_top_le x
    · dsimp only
      calc ‖(x n : ℝ)‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x n
        _ ≤ 1 + ‖x‖ := le_add_of_nonneg_left zero_le_one⟩

/-- Definitional unfolding of `Papers.«arxiv-2306.14303».prusMap` at arbitrary coordinates. -/
theorem prusMap_def (x : lp (fun _ : ℕ ↦ ℝ) ⊤) (k : ℕ) :
    (prusMap x) k = match k with
      | 0 => 1 + Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop
      | n + 1 => x n := rfl

@[simp, grind =] theorem prusMap_zero (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    (prusMap x) 0 = 1 + Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop := rfl

@[simp, grind =] theorem prusMap_succ (x : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) :
    (prusMap x) (n + 1) = x n := rfl

/-- `Papers.«arxiv-2306.14303».prusMap` is an isometry on `lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem isometry_prusMap : Isometry prusMap := by
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ ?_
  · rw [dist_eq_norm, dist_eq_norm]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun k ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    cases k with
    | zero =>
      rw [prusMap_zero, prusMap_zero]
      have hsub : (1 + Filter.limsup (fun n ↦ (x n : ℝ)) Filter.atTop) -
          (1 + Filter.limsup (fun n ↦ (y n : ℝ)) Filter.atTop) =
          Filter.limsup (fun n ↦ (x n : ℝ)) Filter.atTop -
            Filter.limsup (fun n ↦ (y n : ℝ)) Filter.atTop := by ring
      rw [hsub, abs_sub_le_iff]
      have hxy : ∀ u v : lp (fun _ : ℕ ↦ ℝ) ⊤,
          Filter.limsup (fun n ↦ (u n : ℝ)) Filter.atTop -
            Filter.limsup (fun n ↦ (v n : ℝ)) Filter.atTop ≤ ‖u - v‖ := fun u v ↦ by
        refine sub_le_iff_le_add.mpr ?_
        have hle : Filter.limsup (fun n ↦ (u n : ℝ)) Filter.atTop ≤
            Filter.limsup (fun n ↦ ‖u - v‖ + (v n : ℝ)) Filter.atTop := by
          refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
            (lp_top_isCoboundedUnder u) ?_
          · have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero (u - v) n
            rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hcoord
            linarith [(abs_le.mp hcoord).2]
          · obtain ⟨B, hB⟩ := lp_top_isBoundedUnder v
            exact ⟨‖u - v‖ + B, hB.mono fun n hn ↦ add_le_add le_rfl hn⟩
        have hadd : Filter.limsup (fun n ↦ ‖u - v‖ + (v n : ℝ)) Filter.atTop =
            ‖u - v‖ + Filter.limsup (fun n ↦ (v n : ℝ)) Filter.atTop :=
          limsup_const_add Filter.atTop (fun n ↦ (v n : ℝ)) ‖u - v‖
            (lp_top_isBoundedUnder v) (lp_top_isCoboundedUnder v)
        linarith
      exact ⟨hxy x y, by rw [norm_sub_rev]; exact hxy y x⟩
    | succ n =>
      change |(prusMap x) (n + 1) - (prusMap y) (n + 1)| ≤ ‖x - y‖
      rw [prusMap_succ, prusMap_succ]
      simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n
  · rw [dist_eq_norm, dist_eq_norm]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ ?_
    simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, prusMap_succ] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (prusMap x - prusMap y) (n + 1)

/-- `Papers.«arxiv-2306.14303».prusMap` is uniformly `1`-Lipschitzian. -/
theorem isUniformlyLipschitz_prusMap_one : IsUniformlyLipschitz prusMap 1 := by
  have hdist : ∀ (n : ℕ) (x y : lp (fun _ : ℕ ↦ ℝ) ⊤),
      dist (prusMap^[n] x) (prusMap^[n] y) = dist x y := by
    intro n; induction n with
    | zero => intro x y; rfl
    | succ m ih =>
      intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        isometry_prusMap.dist_eq, ih]
  refine (isUniformlyLipschitz_iff_dist zero_le_one).mpr fun n _ x y ↦ ?_
  rw [one_mul, hdist n x y]

/-- `Papers.«arxiv-2306.14303».prusMap` has no fixed points in `lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem no_fixedPt_prusMap (x : lp (fun _ : ℕ ↦ ℝ) ⊤) : prusMap x ≠ x := by
  intro hfix
  have hconst : ∀ n : ℕ, x n = x 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ m ih =>
      have hm := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ f (m + 1)) hfix
      simpa [prusMap_succ] using hm.symm.trans ih
  have hlim : Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) Filter.atTop = x 0 := by
    simp only [hconst, limsup_const]
  have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ f 0) hfix
  rw [prusMap_zero, hlim] at h0
  linarith

/-- Every forward orbit of `Papers.«arxiv-2306.14303».prusMap` is bounded. -/
theorem isBounded_iterOrbit_prusMap (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    Bornology.IsBounded (iterOrbit prusMap x) := by
  have hlim_shift : ∀ y : lp (fun _ : ℕ ↦ ℝ) ⊤,
      Filter.limsup (fun k : ℕ ↦ (prusMap y k : ℝ)) Filter.atTop =
        Filter.limsup (fun k : ℕ ↦ (y k : ℝ)) Filter.atTop := fun y ↦ by
    have hmap : Filter.map (fun k : ℕ ↦ k + 1) Filter.atTop = Filter.atTop :=
      Filter.map_add_atTop_eq_nat 1
    rw [show (fun k : ℕ ↦ (y k : ℝ)) = (fun k : ℕ ↦ (prusMap y k : ℝ)) ∘ (fun k ↦ k + 1) from rfl,
      Filter.limsup_comp, hmap]
  have hnorm_iter : ∀ n : ℕ,
      ‖prusMap^[n] x‖ ≤ 1 + ‖x‖ ∧
        Filter.limsup (fun k : ℕ ↦ ((prusMap^[n] x) k : ℝ)) Filter.atTop =
          Filter.limsup (fun k : ℕ ↦ (x k : ℝ)) Filter.atTop := fun n ↦ by
    induction n with
    | zero => exact ⟨le_add_of_nonneg_left zero_le_one, rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_, (hlim_shift _).trans ih.2⟩
      cases k with
      | zero =>
        rw [prusMap_zero, ih.2, Real.norm_eq_abs]
        calc |1 + Filter.limsup (fun k : ℕ ↦ (x k : ℝ)) Filter.atTop|
            ≤ |(1 : ℝ)| + |Filter.limsup (fun k : ℕ ↦ (x k : ℝ)) Filter.atTop| := abs_add_le _ _
          _ ≤ 1 + ‖x‖ := by norm_num; exact abs_limsup_lp_top_le x
      | succ k =>
        change ‖(prusMap (prusMap^[m] x)) (k + 1)‖ ≤ 1 + ‖x‖
        rw [prusMap_succ]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (prusMap^[m] x) k).trans ih.1
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1 + ‖x‖, ?_⟩
  rintro _ hy
  obtain ⟨n, rfl⟩ := mem_iterOrbit_iff.mp hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hnorm_iter n).1

/-- Proof via `Papers.«arxiv-2306.14303».prusMap` that `ℓ^∞(ℕ, ℝ)` fails sequential
property (P). -/
theorem not_hasSeqPropertyP_lp_top_via_prusMap : ¬ HasSeqPropertyP (lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  intro hP
  have hUN : IsMetricUniformNormal (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
    isHyperconvex_lp_top.isMetricUniformNormal
  have hk_lt : ENNReal.ofReal 1 <
      (ENNReal.ofReal (metricNormalCoeff (lp (fun _ : ℕ ↦ ℝ) ⊤))) ^ (-1 / 2 : ℝ) := by
    rw [metricNormalCoeff_lp_top_eq_half]; exact one_lt_half_rpow_neg_half
  obtain ⟨z, hz⟩ := fixedPt_of_isOrbitUniformlyLipschitz_of_hasSeqPropertyP hUN hP
    isUniformlyLipschitz_prusMap_one.isOrbitUniformlyLipschitz hk_lt
    ⟨0, isBounded_iterOrbit_prusMap 0⟩
  exact no_fixedPt_prusMap z hz

/-- Proof via `Papers.«arxiv-2306.14303».prusMap` and the common fixed-point theorem for
strong-orbit Lipschitzian actions that `ℓ^∞(ℕ, ℝ)` has Lifschitz characteristic `1`. -/
theorem lifschitzChar_lp_top_eq_one_via_prusMap :
    lifschitzChar (lp (fun _ : ℕ ↦ ℝ) ⊤) = 1 := by
  refine le_antisymm ?_ (one_le_lifschitzChar _)
  by_contra hlt
  push Not at hlt
  have hlt' : ENNReal.ofReal 1 < lifschitzChar (lp (fun _ : ℕ ↦ ℝ) ⊤) := by
    simpa only [ENNReal.ofReal_one] using hlt
  let _ : SemigroupAction (Multiplicative ℕ+) (lp (fun _ : ℕ ↦ ℝ) ⊤) := pnatAction prusMap
  have hAct : IsStrongOrbitLipschitzAction (Multiplicative ℕ+) (lp (fun _ : ℕ ↦ ℝ) ⊤) 1 :=
    isUniformlyLipschitz_prusMap_one.isOrbitUniformlyLipschitz
      |>.isStrongOrbitLipschitzAction_pnatAction
  have hbd : ∃ x₀ : lp (fun _ : ℕ ↦ ℝ) ⊤,
      Bornology.IsBounded
        (@actionOrbit (Multiplicative ℕ+) (lp (fun _ : ℕ ↦ ℝ) ⊤) _ (pnatAction prusMap) x₀) :=
    ⟨0, by rw [← iterOrbit_eq_actionOrbit]; exact isBounded_iterOrbit_prusMap 0⟩
  obtain ⟨z, hz⟩ := commonFixedPt_of_isStrongOrbitLipschitzAction_lt_lifschitzChar hAct hlt' hbd
  exact no_fixedPt_prusMap z (isCommonFixedPt_pnatAction_iff.mp hz)

/-- Every finite `ℓ^∞` space `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` satisfies net property (P). -/
theorem hasNetPropertyP_piLp_top.{v} (n : ℕ) :
    HasNetPropertyP.{v, 0} (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :=
  properSpace_hasNetPropertyP

private lemma ennreal_ofReal_lt_half_rpow_of_lt_sqrt_two {k : ℝ} (hk : k < Real.sqrt 2) :
    ENNReal.ofReal k < (ENNReal.ofReal (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
  refine ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _) |>.mpr ?_
  rwa [half_rpow_neg_half_eq_sqrt_two]

/-- Common fixed-point theorem on `(ℝ^n, ‖·‖_∞)` (`n ≥ 1`) for strong-orbit `k`-Lipschitzian
actions with `k < √2` and a bounded orbit. -/
theorem commonFixedPt_piLp_top_of_lt_sqrt_two.{v} {n : ℕ} (hn : 1 ≤ n) {S : Type v} [Semigroup S]
    [SemigroupAction S (PiLp ⊤ (fun _ : Fin n ↦ ℝ))]
    (htot : ∀ s t : S,
      @LE.le S (leftIdealPreorder S).toLE s t ∨ @LE.le S (leftIdealPreorder S).toLE t s)
    {k : ℝ} (hAct : IsStrongOrbitLipschitzAction S (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) k)
    (hk : k < Real.sqrt 2)
    (hbdd : ∃ x₀ : PiLp ⊤ (fun _ : Fin n ↦ ℝ), Bornology.IsBounded (actionOrbit S x₀)) :
    ∃ z : PiLp ⊤ (fun _ : Fin n ↦ ℝ), IsCommonFixedPt S z :=
  commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP
    (isHyperconvex_piLp_top n).isMetricUniformNormal (hasNetPropertyP_piLp_top n) htot hAct
    (by rw [metricNormalCoeff_piLp_top_eq_half hn]
        exact ennreal_ofReal_lt_half_rpow_of_lt_sqrt_two hk)
    hbdd

/-- Fixed-point theorem on `(ℝ^n, ‖·‖_∞)` (`n ≥ 1`) for orbit uniformly `k`-Lipschitzian maps
with `k < √2` and a bounded orbit. -/
theorem fixedPt_piLp_top_of_lt_sqrt_two {n : ℕ} (hn : 1 ≤ n)
    {T : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → PiLp ⊤ (fun _ : Fin n ↦ ℝ)} {k : ℝ}
    (hT : IsOrbitUniformlyLipschitz T k) (hk : k < Real.sqrt 2)
    (hbdd : ∃ x₀ : PiLp ⊤ (fun _ : Fin n ↦ ℝ), Bornology.IsBounded (iterOrbit T x₀)) :
    ∃ z : PiLp ⊤ (fun _ : Fin n ↦ ℝ), Function.IsFixedPt T z :=
  fixedPt_of_isOrbitUniformlyLipschitz_of_hasSeqPropertyP
    (isHyperconvex_piLp_top n).isMetricUniformNormal
    (HasNetPropertyP.hasSeqPropertyP (hasNetPropertyP_piLp_top n)) hT
    (by rw [metricNormalCoeff_piLp_top_eq_half hn]
        exact ennreal_ofReal_lt_half_rpow_of_lt_sqrt_two hk)
    hbdd

/-- For `n ≥ 2`, `(ℝ^n, ‖·‖_∞)` has Lifschitz characteristic `1` while its metric normal
structure coefficient equals `1 / 2` (yielding fixed-point threshold `√2`). -/
theorem lifschitzChar_piLp_top_eq_one_and_metricNormalCoeff_eq_half {n : ℕ} (hn : 2 ≤ n) :
    lifschitzChar (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) = 1 ∧
      metricNormalCoeff (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) = 1 / 2 :=
  ⟨lifschitzChar_piLp_top_eq_one hn, metricNormalCoeff_piLp_top_eq_half (by omega)⟩

/-- The Isbell hyperconvex hull of any compact metric space satisfies net property (P). -/
theorem hasNetPropertyP_isbellHull.{v, u} {X : Type u} [MetricSpace X] [CompactSpace X] :
    HasNetPropertyP.{v, u} (IsbellHull X) :=
  properSpace_hasNetPropertyP

/-- Common fixed-point theorem on the Isbell hyperconvex hull `IsbellHull X` of a compact metric
space `X` for strong-orbit `k`-Lipschitzian actions with `k < √2`. -/
theorem commonFixedPt_isbellHull_of_lt_sqrt_two.{v, u} {X : Type u} [MetricSpace X] [CompactSpace X]
    {S : Type v} [Semigroup S] [SemigroupAction S (IsbellHull X)]
    (htot : ∀ s t : S,
      @LE.le S (leftIdealPreorder S).toLE s t ∨ @LE.le S (leftIdealPreorder S).toLE t s)
    {k : ℝ} (hAct : IsStrongOrbitLipschitzAction S (IsbellHull X) k) (hk : k < Real.sqrt 2) :
    ∃ z : IsbellHull X, IsCommonFixedPt S z := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have : Subsingleton (IsbellHull X) := subsingleton_isbellHull_of_subsingleton
    obtain ⟨z⟩ := (inferInstance : Nonempty (IsbellHull X))
    exact ⟨z, fun s ↦ Subsingleton.elim _ _⟩
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty (IsbellHull X))
    exact commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP
      isHyperconvex_isbellHull.isMetricUniformNormal hasNetPropertyP_isbellHull htot hAct
      (by rw [metricNormalCoeff_isbellHull_of_nontrivial]
          exact ennreal_ofReal_lt_half_rpow_of_lt_sqrt_two hk)
      ⟨x₀, BoundedSpace.bounded_univ.subset (Set.subset_univ _)⟩

/-- Fixed-point theorem on the Isbell hyperconvex hull `IsbellHull X` of a compact metric space
`X` for orbit uniformly `k`-Lipschitzian maps with `k < √2`. -/
theorem fixedPt_isbellHull_of_lt_sqrt_two {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : IsbellHull X → IsbellHull X} {k : ℝ} (hT : IsOrbitUniformlyLipschitz T k)
    (hk : k < Real.sqrt 2) :
    ∃ z : IsbellHull X, Function.IsFixedPt T z := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have : Subsingleton (IsbellHull X) := subsingleton_isbellHull_of_subsingleton
    obtain ⟨z⟩ := (inferInstance : Nonempty (IsbellHull X))
    exact ⟨z, Subsingleton.elim _ _⟩
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty (IsbellHull X))
    exact fixedPt_of_isOrbitUniformlyLipschitz_of_hasSeqPropertyP
      isHyperconvex_isbellHull.isMetricUniformNormal
      (HasNetPropertyP.hasSeqPropertyP hasNetPropertyP_isbellHull) hT
      (by rw [metricNormalCoeff_isbellHull_of_nontrivial]
          exact ennreal_ofReal_lt_half_rpow_of_lt_sqrt_two hk)
      ⟨x₀, BoundedSpace.bounded_univ.subset (Set.subset_univ _)⟩

end RemarkExP

end Papers.arxiv_2306_14303
