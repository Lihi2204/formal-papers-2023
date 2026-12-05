module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, Dinh Tuan Huynh, Song-Yan
   Xie, "Universal Entire Curves in Projective Spaces with Slow Growth", arXiv:2304.04929,
   https://arxiv.org/abs/2304.04929, DOI: https://doi.org/10.1007/s12220-023-01368-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.HyperplaneFirstMain
public import PaperLib.Analysis.Nevanlinna.ShimizuAhlfors
public import Papers.arxiv_2304_04929.Defs
public import Papers.arxiv_2304_04929.Separation
public import Papers.arxiv_2304_04929.Universality

import PaperLib.Analysis.Nevanlinna.Counting
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.DiscreteSubset
import TauCeti.Topology.ComplexProjectiveSpace.Charts

/-!
# Shimizu–Ahlfors Growth Estimates for the Patched Entire Curve

This module formalizes Section 3.3 (Lemmas 3.3, 3.4, and 3.5) of Chen–Huynh–Xie
(`arXiv:2304.04929`):

1. **Pole counts and localization (`modelPoleCount`, `poleMultiplicity_patchedCoord_of_mem_ball`,
   `coordHyperplaneCounting_patchedCurve_le`)**: localization of poles of `patchedCoord g a j` to
   the model discs `closedBall (a k) (modelRadius δ C k)`, vanishing of `coordHyperplaneCounting`
   below `‖a 0‖ - modelRadius δ C 0`, and non-containment of `patchedCurve` in `H₀`.
2. **Large-radius growth estimate (`IsGrowthSeparated`,
   `shimizuAhlforsChar_patchedCurve_le_of_growth`)**: Lemma 3.3, bounding
   `T(r, h) ≤ φ(r) log r` for all `r ≥ max (‖a 0‖ - R 0) (exp 1)` via the Coordinate Hyperplane
   First Main Theorem (`shimizuAhlforsChar_le_coordHyperplaneProximity_add_counting`).
3. **Small-curve growth control (`smallDiscEps`,
   `shimizuAhlforsChar_le_of_bound_on_closedBall_of_smallDiscEps`,
   `shimizuAhlforsChar_le_of_bound_on_closedBall`)**: Lemma 3.4,
   removing singularities via `tendsto_cobounded_iff_meromorphicOrderAt_neg` and applying
   Cauchy's derivative estimate and `shimizuAhlforsChar_le_of_norm_deriv_le`.
4. **Small-radius growth estimate (`shimizuAhlforsChar_patchedCurve_le_small`,
   `shimizuAhlforsChar_patchedCurve_le`)**: Lemma 3.5, establishing
   `T(r, h) ≤ φ(r) log r` on `[1, ‖a 0‖ - R 0)` and combining with Lemma 3.3 to cover all
   `r ≥ 1`.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), every theorem in this
module is proved directly from `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2304_04929.modelPoleCount`
* `Papers.arxiv_2304_04929.poleMultiplicity_patchedCoord_of_mem_ball`,
  `Papers.arxiv_2304_04929.poleMultiplicity_patchedCoord_of_forall_notMem_ball`
* `Papers.arxiv_2304_04929.coordHyperplaneCounting_patchedCurve_le`,
  `Papers.arxiv_2304_04929.coordHyperplaneCounting_patchedCurve_eq_zero_of_lt`,
  `Papers.arxiv_2304_04929.exists_mem_affineOpen_zero_patchedCurve`
* `Papers.arxiv_2304_04929.IsGrowthSeparated`
* `Papers.arxiv_2304_04929.shimizuAhlforsChar_patchedCurve_le_of_growth`
* `Papers.arxiv_2304_04929.smallDiscEps`
* `Papers.arxiv_2304_04929.shimizuAhlforsChar_le_of_bound_on_closedBall_of_smallDiscEps`,
  `Papers.arxiv_2304_04929.shimizuAhlforsChar_le_of_bound_on_closedBall`
* `Papers.arxiv_2304_04929.shimizuAhlforsChar_patchedCurve_le_small`,
  `Papers.arxiv_2304_04929.shimizuAhlforsChar_patchedCurve_le`

## Source correspondence

* Section 3.3 (`universal-mero.tex`, lines 337–343): `modelPoleCount`,
  `poleMultiplicity_patchedCoord_of_mem_ball`, `coordHyperplaneCounting_patchedCurve_le`,
  `coordHyperplaneCounting_patchedCurve_eq_zero_of_lt`,
  `exists_mem_affineOpen_zero_patchedCurve`.
* Lemma 3.3 and `\eqref{condition-growth}` (`universal-mero.tex`, lines 345–401):
  `IsGrowthSeparated`, `shimizuAhlforsChar_patchedCurve_le_of_growth`.
* Lemma 3.4 (`universal-mero.tex`, lines 403–435): `smallDiscEps`,
  `shimizuAhlforsChar_le_of_bound_on_closedBall_of_smallDiscEps`,
  `shimizuAhlforsChar_le_of_bound_on_closedBall`.
* Lemma 3.5 and `\eqref{condition-growth-3}` (`universal-mero.tex`, lines 437–463):
  `shimizuAhlforsChar_patchedCurve_le_small`, `shimizuAhlforsChar_patchedCurve_le`. Note that
  the statement of Lemma 3.5 (`universal-mero.tex`, line 442) prints `[1, R_1 - |a_1|)` as a
  sign typo for the intended interval `[1, |a_1| - R_1)` stated in line 403 and proved on lines
  457–463, which is formalized here as `Set.Ico 1 (‖a 0‖ - modelRadius δ C 0)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04929

open scoped Topology

/-! ### 1. Pole Counts and Localization on Model Discs -/

section PoleLocalization

/-- Total pole count (with multiplicity) of the `k`-th model tuple `g k` in the closed disc of
radius `modelRadius δ C k`. -/
noncomputable def modelPoleCount {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (δ C : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin n, ValueDistribution.unintegratedCounting (g k j) (modelRadius δ C k)

/-- Unfolding identity for `modelPoleCount`. -/
theorem modelPoleCount_def {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (δ C : ℕ → ℝ) (k : ℕ) :
    modelPoleCount g δ C k =
      ∑ j : Fin n, ValueDistribution.unintegratedCounting (g k j) (modelRadius δ C k) := by
  rfl

/-- Nonnegativity of `modelPoleCount`. -/
theorem modelPoleCount_nonneg {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (δ C : ℕ → ℝ) (k : ℕ) :
    0 ≤ modelPoleCount g δ C k :=
  Finset.sum_nonneg fun j _ ↦
    ValueDistribution.unintegratedCounting_nonneg (g k j) (modelRadius δ C k)

private lemma poleMultiplicity_add_of_analyticAt {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hf₁ : Meromorphic f₁) (hf₂ : AnalyticAt ℂ f₂ z) (hsum : Meromorphic (f₁ + f₂)) :
    ValueDistribution.poleMultiplicity (f₁ + f₂) z = ValueDistribution.poleMultiplicity f₁ z := by
  rw [ValueDistribution.poleMultiplicity_def, ValueDistribution.poleMultiplicity_def,
    MeromorphicOn.divisor_apply hsum.meromorphicOn (Set.mem_univ z),
    MeromorphicOn.divisor_apply hf₁.meromorphicOn (Set.mem_univ z)]
  by_cases h : 0 ≤ meromorphicOrderAt f₁ z
  · have hsum_nn : 0 ≤ meromorphicOrderAt (f₁ + f₂) z :=
      (le_min h hf₂.meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add (hf₁ z) hf₂.meromorphicAt)
    have h1 : 0 ≤ (meromorphicOrderAt (f₁ + f₂) z).untop₀ := WithTop.untop₀_nonneg.mpr hsum_nn
    have h2 : 0 ≤ (meromorphicOrderAt f₁ z).untop₀ := WithTop.untop₀_nonneg.mpr h
    omega
  · have hlt : meromorphicOrderAt f₁ z < meromorphicOrderAt f₂ z :=
      (not_le.mp h).trans_le hf₂.meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_add_eq_left_of_lt hf₂.meromorphicAt hlt]

/-- Inside each closed model disc `closedBall (a k) (modelRadius δ C k)`, the pole multiplicity
of `patchedCoord g a j` at `z` equals that of `g k j` at `z - a k`. -/
theorem poleMultiplicity_patchedCoord_of_mem_ball {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {δ C : ℕ → ℝ} {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {k : ℕ} {j : Fin n} {z : ℂ}
    (hz : z ∈ Metric.closedBall (a k) (modelRadius δ C k)) :
    ValueDistribution.poleMultiplicity (patchedCoord g a j) z =
      ValueDistribution.poleMultiplicity (g k j) (z - a k) := by
  let f₁ : ℂ → ℂ := fun w ↦ g k j (w - a k)
  let f₂ : ℂ → ℂ := patchedError g a k j
  have heq : patchedCoord g a j = f₁ + f₂ := by
    ext w
    exact patchedCoord_eq_add_patchedError hg ha k j w
  have hf₁_mero : Meromorphic f₁ := fun w ↦
    (hg.meromorphic k j).meromorphicAt.comp_analyticAt (analyticAt_id.sub analyticAt_const)
  have hf₂_an : AnalyticAt ℂ f₂ z := analyticOnNhd_patchedError_closedBall hg ha k j z hz
  have hsum_mero : Meromorphic (f₁ + f₂) := by
    rw [← heq]
    exact meromorphic_patchedCoord hg ha j
  rw [heq, poleMultiplicity_add_of_analyticAt hf₁_mero hf₂_an hsum_mero]
  simp [f₁, sub_eq_add_neg]

/-- Outside all open model discs `ball (a k) (modelRadius δ C k)`, `patchedCoord g a j` has pole
multiplicity zero. -/
theorem poleMultiplicity_patchedCoord_of_forall_notMem_ball {n : ℕ}
    {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ} {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {j : Fin n} {z : ℂ}
    (hz : ∀ k, z ∉ Metric.ball (a k) (modelRadius δ C k)) :
    ValueDistribution.poleMultiplicity (patchedCoord g a j) z = 0 :=
  ValueDistribution.poleMultiplicity_eq_zero_of_analyticAt
    (analyticAt_patchedCoord_outside hg ha hz)

private lemma finite_pole_support_closedBall (f : ℂ → ℂ) (r : ℝ) :
    {z : ℂ | z ∈ Metric.closedBall (0 : ℂ) r ∧
      0 < ValueDistribution.poleMultiplicity f z}.Finite := by
  refine (Function.locallyFinsuppWithin.finiteSupport
    ((MeromorphicOn.divisor f Set.univ).toClosedBall r)
    (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz ↦ ?_
  have hzr : z ∈ Metric.closedBall (0 : ℂ) |r| :=
    Metric.closedBall_subset_closedBall (le_abs_self r) hz.1
  rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
  intro h0
  have hpm : ValueDistribution.poleMultiplicity f z = 0 := by
    rw [ValueDistribution.poleMultiplicity_def, h0]
    simp
  exact hz.2.ne' hpm

/-- On any disc `closedBall 0 r` with `r < ‖a (k + 1)‖ - modelRadius δ C (k + 1)`, the
unintegrated pole count of `patchedCoord g a j` is bounded by the sum of the first `k + 1` model
pole counts. -/
theorem unintegratedCounting_patchedCoord_le {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {k : ℕ} {r : ℝ}
    (hr : r < ‖a (k + 1)‖ - modelRadius δ C (k + 1)) (j : Fin n) :
    ValueDistribution.unintegratedCounting (patchedCoord g a j) r ≤
      ∑ i ∈ Finset.range (k + 1),
        ValueDistribution.unintegratedCounting (g i j) (modelRadius δ C i) := by
  classical
  let f : ℂ → ℂ := patchedCoord g a j
  have hfin := finite_pole_support_closedBall f r
  let s : Finset ℂ := hfin.toFinset
  have hs_sub : {z : ℂ | z ∈ Metric.closedBall (0 : ℂ) r ∧
      (ValueDistribution.poleMultiplicity f z : ℝ) ≠ 0} ⊆ (s : Set ℂ) := by
    rintro z ⟨hzB, hz0⟩
    exact hfin.mem_toFinset.mpr ⟨hzB, Nat.pos_of_ne_zero (by exact_mod_cast hz0)⟩
  have hs_mem : (s : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) r := fun z hz ↦
    (hfin.mem_toFinset.mp hz).1
  rw [ValueDistribution.unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ hs_sub hs_mem]
  let s_ : ℕ → Finset ℂ := fun i ↦
    s.filter (fun z ↦ z ∈ Metric.closedBall (a i) (modelRadius δ C i))
  have hs_cov : s ⊆ (Finset.range (k + 1)).biUnion s_ := by
    intro z hz
    have hzs := hfin.mem_toFinset.mp hz
    have hball : ∃ i : ℕ, z ∈ Metric.ball (a i) (modelRadius δ C i) := by
      by_contra hnone
      push Not at hnone
      have hzero := poleMultiplicity_patchedCoord_of_forall_notMem_ball hg ha hnone (j := j)
      exact hzs.2.ne' hzero
    obtain ⟨i, hi⟩ := hball
    have hi_lt : i < k + 1 := by
      by_contra hge
      have hki : k + 1 ≤ i := Nat.le_of_not_lt hge
      have hmono : ‖a (k + 1)‖ - modelRadius δ C (k + 1) ≤ ‖a i‖ - modelRadius δ C i :=
        (norm_center_sub_radius_strictMono ha).monotone hki
      have hz_norm : ‖z‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hzs.1
      have hi_norm : ‖z - a i‖ < modelRadius δ C i := by
        simpa [Metric.mem_ball, dist_eq_norm] using hi
      have htri : ‖a i‖ ≤ ‖a i - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (a i - z) z
      rw [norm_sub_rev] at htri
      linarith
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_range.mpr hi_lt,
        Finset.mem_filter.mpr ⟨hz, Metric.ball_subset_closedBall hi⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) s_ := by
    intro i₁ _ i₂ _ hne
    change Disjoint (s_ i₁) (s_ i₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hm₁ : z ∈ Metric.closedBall (a i₁) (modelRadius δ C i₁) := (Finset.mem_filter.mp hz₁).2
    have hm₂ : z ∈ Metric.closedBall (a i₂) (modelRadius δ C i₂) := (Finset.mem_filter.mp hz₂).2
    exact (Set.disjoint_left.mp (disjoint_closedBall_of_ne ha hne) hm₁) hm₂
  have hsum_le : ∑ z ∈ s, (ValueDistribution.poleMultiplicity f z : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), ∑ z ∈ s_ i, (ValueDistribution.poleMultiplicity f z : ℝ) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs_cov fun z _ _ ↦ Nat.cast_nonneg _
  refine hsum_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hfin_i := finite_pole_support_closedBall (g i j) (modelRadius δ C i)
  let t_i : Finset ℂ := hfin_i.toFinset
  have hti_sub : {w : ℂ | w ∈ Metric.closedBall (0 : ℂ) (modelRadius δ C i) ∧
      (ValueDistribution.poleMultiplicity (g i j) w : ℝ) ≠ 0} ⊆ (t_i : Set ℂ) := by
    rintro w ⟨hwB, hw0⟩
    exact hfin_i.mem_toFinset.mpr ⟨hwB, Nat.pos_of_ne_zero (by exact_mod_cast hw0)⟩
  have hti_mem : (t_i : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) (modelRadius δ C i) := fun w hw ↦
    (hfin_i.mem_toFinset.mp hw).1
  rw [ValueDistribution.unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ hti_sub hti_mem]
  have heq_i : ∑ z ∈ s_ i, (ValueDistribution.poleMultiplicity f z : ℝ) =
      ∑ z ∈ s_ i, (ValueDistribution.poleMultiplicity (g i j) (z - a i) : ℝ) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_cb : z ∈ Metric.closedBall (a i) (modelRadius δ C i) := (Finset.mem_filter.mp hz).2
    rw [poleMultiplicity_patchedCoord_of_mem_ball hg ha hz_cb]
  rw [heq_i, ← Finset.sum_image (f := fun w ↦ (ValueDistribution.poleMultiplicity (g i j) w : ℝ))
    (fun x _ y _ hxy ↦ sub_left_inj.mp hxy)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ Nat.cast_nonneg _
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  have hzs := hfin.mem_toFinset.mp (Finset.mem_filter.mp hz).1
  have hz_cb : z ∈ Metric.closedBall (a i) (modelRadius δ C i) := (Finset.mem_filter.mp hz).2
  have hw_cb : z - a i ∈ Metric.closedBall (0 : ℂ) (modelRadius δ C i) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb
  have hw_pos : 0 < ValueDistribution.poleMultiplicity (g i j) (z - a i) := by
    rw [← poleMultiplicity_patchedCoord_of_mem_ball hg ha hz_cb]
    exact hzs.2
  exact hfin_i.mem_toFinset.mpr ⟨hw_cb, hw_pos⟩

/-- For `r < ‖a (k + 1)‖ - modelRadius δ C (k + 1)`, the unintegrated coordinate-hyperplane
counting function `n(r, H₀, patchedCurve hg ha)` is at most
`∑ i ∈ range (k + 1), modelPoleCount g δ C i`. -/
theorem coordHyperplaneCounting_patchedCurve_le {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {k : ℕ} {r : ℝ}
    (hr : r < ‖a (k + 1)‖ - modelRadius δ C (k + 1)) :
    ValueDistribution.coordHyperplaneCounting (patchedCurve hg ha) 0 r ≤
      ∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i := by
  calc
    ValueDistribution.coordHyperplaneCounting (patchedCurve hg ha) 0 r
        ≤ ∑ j : Fin n, ValueDistribution.unintegratedCounting (patchedCoord g a j) r := by
          rw [patchedCurve_def]
          exact ValueDistribution.coordHyperplaneCounting_ofMeromorphicTuple_zero_le _ _ r
    _ ≤ ∑ j : Fin n, ∑ i ∈ Finset.range (k + 1),
          ValueDistribution.unintegratedCounting (g i j) (modelRadius δ C i) :=
          Finset.sum_le_sum fun j _ ↦ unintegratedCounting_patchedCoord_le hg ha hr j
    _ = ∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i := by
          rw [Finset.sum_comm]
          simp only [modelPoleCount_def]

/-- For `r < ‖a 0‖ - modelRadius δ C 0`, the unintegrated coordinate-hyperplane counting function
`n(r, H₀, patchedCurve hg ha)` vanishes. -/
theorem coordHyperplaneCounting_patchedCurve_eq_zero_of_lt {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {δ C : ℕ → ℝ} {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {r : ℝ}
    (hr : r < ‖a 0‖ - modelRadius δ C 0) :
    ValueDistribution.coordHyperplaneCounting (patchedCurve hg ha) 0 r = 0 := by
  refine le_antisymm ?_ (ValueDistribution.coordHyperplaneCounting_nonneg _ 0 r)
  calc
    ValueDistribution.coordHyperplaneCounting (patchedCurve hg ha) 0 r
        ≤ ∑ j : Fin n, ValueDistribution.unintegratedCounting (patchedCoord g a j) r := by
          rw [patchedCurve_def]
          exact ValueDistribution.coordHyperplaneCounting_ofMeromorphicTuple_zero_le _ _ r
    _ = ∑ _j : Fin n, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ValueDistribution.unintegratedCounting_def]
          refine finsum_mem_eq_sum_of_subset (t := (∅ : Finset ℂ)) _ (fun z hz ↦ ?_) (by simp)
          exfalso
          have hnot : ∀ k : ℕ, z ∉ Metric.ball (a k) (modelRadius δ C k) := fun k hk ↦ by
            have hmono : ‖a 0‖ - modelRadius δ C 0 ≤ ‖a k‖ - modelRadius δ C k :=
              (norm_center_sub_radius_strictMono ha).monotone (Nat.zero_le k)
            have hz_norm : ‖z‖ ≤ r := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
            have hk_norm : ‖z - a k‖ < modelRadius δ C k := by
              simpa [Metric.mem_ball, dist_eq_norm] using hk
            have htri : ‖a k‖ ≤ ‖a k - z‖ + ‖z‖ := by
              simpa [sub_add_cancel] using norm_add_le (a k - z) z
            rw [norm_sub_rev] at htri
            linarith
          have hzero := poleMultiplicity_patchedCoord_of_forall_notMem_ball hg ha hnot (j := j)
          exact hz.2 (by simp [hzero])
    _ = 0 := by simp

/-- When `modelRadius δ C 0 < ‖a 0‖`, the origin `0 : ℂ` avoids all open model discs, so
`patchedCurve hg ha 0` lies in the zeroth standard affine open `affineOpen 0`. -/
theorem exists_mem_affineOpen_zero_patchedCurve {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a)
    (h0 : modelRadius δ C 0 < ‖a 0‖) :
    ∃ z₀ : ℂ, patchedCurve hg ha z₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen 0 := by
  refine ⟨0, ?_⟩
  have hnot : ∀ k : ℕ, (0 : ℂ) ∉ Metric.ball (a k) (modelRadius δ C k) := fun k hk ↦ by
    have hmono : ‖a 0‖ - modelRadius δ C 0 ≤ ‖a k‖ - modelRadius δ C k :=
      (norm_center_sub_radius_strictMono ha).monotone (Nat.zero_le k)
    have hk_norm : ‖(0 : ℂ) - a k‖ < modelRadius δ C k := by
      simpa [Metric.mem_ball, dist_eq_norm] using hk
    rw [zero_sub, norm_neg] at hk_norm
    linarith
  have han : ∀ j : Fin n, AnalyticAt ℂ (patchedCoord g a j) 0 := fun j ↦
    analyticAt_patchedCoord_outside hg ha hnot
  rw [patchedCurve_apply_of_analyticAt hg ha han,
    TauCeti.ComplexProjectiveSpace.affineParam_mem_affineOpen_iff]
  simp

end PoleLocalization

/-! ### 2. Growth Condition and Lemma 3.3 (`lem-growth`) -/

section LargeRadiusGrowth

/-- Fast-growth separation condition `\eqref{condition-growth}` together with
`R_k + 1 < ‖a_k‖` from Section 3.3 of Chen–Huynh–Xie (`arXiv:2304.04929`). -/
@[expose] def IsGrowthSeparated {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (δ C : ℕ → ℝ) (a : ℕ → ℂ)
    (φ : ℝ → ℝ) : Prop :=
  IsWellSeparatedCenters (modelRadius δ C) a ∧
    (∀ k : ℕ, modelRadius δ C k + 1 < ‖a k‖) ∧
    ∀ k : ℕ,
      ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) + Real.sqrt ((n : ℝ) + 1)) *
        (Real.log (‖a k‖ + modelRadius δ C k) / Real.log (‖a k‖ - modelRadius δ C k)) <
          φ (‖a k‖ - modelRadius δ C k)

/-- Definitional unfolding of `IsGrowthSeparated`. -/
theorem isGrowthSeparated_def {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (δ C : ℕ → ℝ) (a : ℕ → ℂ)
    (φ : ℝ → ℝ) :
    IsGrowthSeparated g δ C a φ =
      (IsWellSeparatedCenters (modelRadius δ C) a ∧
        (∀ k : ℕ, modelRadius δ C k + 1 < ‖a k‖) ∧
        ∀ k : ℕ,
          ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) + Real.sqrt ((n : ℝ) + 1)) *
            (Real.log (‖a k‖ + modelRadius δ C k) / Real.log (‖a k‖ - modelRadius δ C k)) <
              φ (‖a k‖ - modelRadius δ C k)) := by
  rfl

/-- Equivalence characterizing `IsGrowthSeparated`. -/
@[simp]
theorem isGrowthSeparated_iff {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ} {a : ℕ → ℂ}
    {φ : ℝ → ℝ} :
    IsGrowthSeparated g δ C a φ ↔
      IsWellSeparatedCenters (modelRadius δ C) a ∧
        (∀ k : ℕ, modelRadius δ C k + 1 < ‖a k‖) ∧
        ∀ k : ℕ,
          ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) + Real.sqrt ((n : ℝ) + 1)) *
            (Real.log (‖a k‖ + modelRadius δ C k) / Real.log (‖a k‖ - modelRadius δ C k)) <
              φ (‖a k‖ - modelRadius δ C k) :=
  Iff.rfl

private lemma norm_add_radius_lt_norm_sub_radius_succ' {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) (k : ℕ) :
    ‖a k‖ + R k < ‖a (k + 1)‖ - R (k + 1) := by
  have hsep := ha.center_sep (k + 1) (Nat.succ_pos k)
  simp only [Nat.add_sub_cancel] at hsep
  have hsum_pos : 0 < ∑ i ∈ Finset.range (k + 1), R i :=
    Finset.sum_pos (fun i _ ↦ ha.radius_pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hrhs_pos : 0 < (∑ i ∈ Finset.range (k + 1), R i) * ((k + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (k + 1 + 1) := by positivity
  linarith

private lemma coordHyperplaneProximity_patchedCurve_le_sqrt {n : ℕ}
    {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ} {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {r : ℝ}
    (hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) |r|,
      ∀ ℓ : ℕ, w ∉ Metric.ball (a ℓ) (modelRadius δ C ℓ)) :
    ValueDistribution.coordHyperplaneProximity (patchedCurve hg ha) 0 r ≤
      Real.sqrt ((n : ℝ) + 1) := by
  refine ValueDistribution.coordHyperplaneProximity_le_sqrt_of_ratio_le_one
    (patchedCurve hg ha) 0 r fun w hw j ↦ ?_
  have hnot := hsphere w hw
  have han : ∀ i : Fin n, AnalyticAt ℂ (patchedCoord g a i) w := fun i ↦
    analyticAt_patchedCoord_outside hg ha hnot
  rw [patchedCurve_apply_of_analyticAt hg ha han,
    ← ValueDistribution.ofHomogeneous_insertNth_one 0 (fun i ↦ patchedCoord g a i w),
    ValueDistribution.ratio_ofHomogeneous]
  simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one]
  exact (norm_patchedCoord_lt_one_outside hg hnot).le

private lemma shimizuAhlforsChar_patchedCurve_le_step {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {δ C : ℕ → ℝ} {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) (h0 : modelRadius δ C 0 < ‖a 0‖)
    {k : ℕ} {r : ℝ} (hr_exp : Real.exp 1 ≤ r)
    (hr_lt : r < ‖a (k + 1)‖ - modelRadius δ C (k + 1))
    (hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) |r|,
      ∀ ℓ : ℕ, w ∉ Metric.ball (a ℓ) (modelRadius δ C ℓ)) :
    ValueDistribution.shimizuAhlforsChar (patchedCurve hg ha) r ≤
      ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) + Real.sqrt ((n : ℝ) + 1)) *
        Real.log r := by
  have hr_ge1 : 1 ≤ r := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hr_exp
  have hlog_ge1 : 1 ≤ Real.log r := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr_exp
  have hprox : ValueDistribution.coordHyperplaneProximity (patchedCurve hg ha) 0 r ≤
      Real.sqrt ((n : ℝ) + 1) :=
    coordHyperplaneProximity_patchedCurve_le_sqrt hg ha hsphere
  have hcnt : ValueDistribution.coordHyperplaneIntCounting (patchedCurve hg ha) 0 r ≤
      (∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) * Real.log r := by
    have h1 := ValueDistribution.coordHyperplaneIntCounting_le_counting_mul_log
      (patchedCurve hg ha) 0 hr_ge1
    have h2 := coordHyperplaneCounting_patchedCurve_le hg ha hr_lt
    have hlog_nn : 0 ≤ Real.log r := zero_le_one.trans hlog_ge1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hlog_nn)
  have hfirst := ValueDistribution.shimizuAhlforsChar_le_coordHyperplaneProximity_add_counting
    (patchedCurve hg ha) 0 (exists_mem_affineOpen_zero_patchedCurve hg ha h0) hr_ge1
  have hsqrt_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) * Real.log r :=
    le_mul_of_one_le_right hsqrt_nn hlog_ge1
  linarith

/-- **Lemma 3.3**: under `IsModelDecayBound` and `IsGrowthSeparated`, for
a positive monotone growth rate `φ` on `(0, ∞)`, the Shimizu–Ahlfors characteristic satisfies
`T(r, patchedCurve hg hgs.1) ≤ φ r * log r` for every `r ≥ max (‖a 0‖ - modelRadius δ C 0) e`. -/
theorem shimizuAhlforsChar_patchedCurve_le_of_growth {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {δ C : ℕ → ℝ} {a : ℕ → ℂ} {φ : ℝ → ℝ} (hφ_pos : ∀ r > 0, 0 < φ r)
    (hφ_mono : MonotoneOn φ (Set.Ioi 0)) (hg : IsModelDecayBound g δ C)
    (hgs : IsGrowthSeparated g δ C a φ)
    {r : ℝ} (hr : max (‖a 0‖ - modelRadius δ C 0) (Real.exp 1) ≤ r) :
    ValueDistribution.shimizuAhlforsChar (patchedCurve hg hgs.1) r ≤ φ r * Real.log r := by
  classical
  have hr0 : ‖a 0‖ - modelRadius δ C 0 ≤ r := (le_max_left _ _).trans hr
  have hr_exp : Real.exp 1 ≤ r := (le_max_right _ _).trans hr
  have hr_ge1 : 1 ≤ r := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hr_exp
  have hex : ∃ m : ℕ, r < ‖a m‖ - modelRadius δ C m := by
    obtain ⟨m, hm⟩ :=
      (Filter.tendsto_atTop_atTop.mp (tendsto_norm_center_sub_radius_atTop hgs.1)) (r + 1)
    exact ⟨m, by linarith [hm m le_rfl]⟩
  let m : ℕ := Nat.find hex
  have hm_lt : r < ‖a m‖ - modelRadius δ C m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0] at hm_lt
    linarith
  let k : ℕ := m - 1
  have hk_succ : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hk_le : ‖a k‖ - modelRadius δ C k ≤ r := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos) hgt
  have hk1_lt : r < ‖a (k + 1)‖ - modelRadius δ C (k + 1) := by
    simpa only [hk_succ] using hm_lt
  have hR0 : modelRadius δ C 0 < ‖a 0‖ := by linarith [hgs.2.1 0]
  have hRk_pos : 0 < modelRadius δ C k := modelRadius_pos (hg.delta_pos k) (hg.C_pos k)
  have hak_gt1 : 1 < ‖a k‖ - modelRadius δ C k := by linarith [hgs.2.1 k]
  have hlog_lo_pos : 0 < Real.log (‖a k‖ - modelRadius δ C k) := Real.log_pos hak_gt1
  have hak_pos : 0 < ‖a k‖ - modelRadius δ C k := zero_lt_one.trans hak_gt1
  have hr_pos : 0 < r := hak_pos.trans_le hk_le
  have hφ_le : φ (‖a k‖ - modelRadius δ C k) ≤ φ r := hφ_mono hak_pos hr_pos hk_le
  have hlog_le : Real.log (‖a k‖ - modelRadius δ C k) ≤ Real.log r :=
    Real.log_le_log hak_pos hk_le
  have hdom := hgs.2.2 k
  by_cases hcase : ‖a k‖ + modelRadius δ C k < r
  · have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) |r|,
        ∀ ℓ : ℕ, w ∉ Metric.ball (a ℓ) (modelRadius δ C ℓ) := by
      intro w hw ℓ hℓ
      have hw_norm : ‖w‖ = r := by
        have hw' : ‖w‖ = |r| := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        rw [hw', abs_of_pos hr_pos]
      have hℓ_norm : ‖w - a ℓ‖ < modelRadius δ C ℓ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hℓ
      rcases lt_trichotomy ℓ k with hlt | rfl | hgt
      · have hsucc := norm_add_radius_lt_norm_sub_radius_succ' hgs.1 ℓ
        have hmono : ‖a (ℓ + 1)‖ - modelRadius δ C (ℓ + 1) ≤ ‖a k‖ - modelRadius δ C k :=
          (norm_center_sub_radius_strictMono hgs.1).monotone (Nat.succ_le_of_lt hlt)
        have htri : ‖w‖ ≤ ‖w - a ℓ‖ + ‖a ℓ‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - a ℓ) (a ℓ)
        linarith
      · have htri : ‖w‖ ≤ ‖w - a k‖ + ‖a k‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - a k) (a k)
        linarith
      · have hmono : ‖a (k + 1)‖ - modelRadius δ C (k + 1) ≤ ‖a ℓ‖ - modelRadius δ C ℓ :=
          (norm_center_sub_radius_strictMono hgs.1).monotone (Nat.succ_le_of_lt hgt)
        have htri : ‖a ℓ‖ ≤ ‖a ℓ - w‖ + ‖w‖ := by
          simpa [sub_add_cancel] using norm_add_le (a ℓ - w) w
        rw [norm_sub_rev] at htri
        linarith
    have hstep := shimizuAhlforsChar_patchedCurve_le_step hg hgs.1 hR0 hr_exp hk1_lt hsphere
    have hratio_ge1 : 1 ≤ Real.log (‖a k‖ + modelRadius δ C k) /
        Real.log (‖a k‖ - modelRadius δ C k) := by
      rw [one_le_div hlog_lo_pos]
      exact Real.log_le_log hak_pos (by linarith)
    have hsum_nn : 0 ≤ (∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) +
        Real.sqrt ((n : ℝ) + 1) :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ modelPoleCount_nonneg g δ C i) (Real.sqrt_nonneg _)
    have hmul_le : (∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) +
        Real.sqrt ((n : ℝ) + 1) ≤
        ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) + Real.sqrt ((n : ℝ) + 1)) *
          (Real.log (‖a k‖ + modelRadius δ C k) / Real.log (‖a k‖ - modelRadius δ C k)) :=
      le_mul_of_one_le_right hsum_nn hratio_ge1
    have hcoeff_lt : (∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) +
        Real.sqrt ((n : ℝ) + 1) < φ r :=
      (hmul_le.trans_lt hdom).trans_le hφ_le
    have hlog_pos : 0 < Real.log r := hlog_lo_pos.trans_le hlog_le
    exact hstep.trans (mul_le_mul_of_nonneg_right hcoeff_lt.le hlog_pos.le)
  · push Not at hcase
    let r' : ℝ := ‖a k‖ + modelRadius δ C k
    have hr'_exp : Real.exp 1 ≤ r' := hr_exp.trans hcase
    have hr'_ge1 : 1 ≤ r' := hr_ge1.trans hcase
    have hr'_lt : r' < ‖a (k + 1)‖ - modelRadius δ C (k + 1) :=
      norm_add_radius_lt_norm_sub_radius_succ' hgs.1 k
    have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) |r'|,
        ∀ ℓ : ℕ, w ∉ Metric.ball (a ℓ) (modelRadius δ C ℓ) := by
      intro w hw ℓ hℓ
      have hw_norm : ‖w‖ = r' := by
        have hw' : ‖w‖ = |r'| := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        rw [hw', abs_of_pos (zero_lt_one.trans_le hr'_ge1)]
      have hℓ_norm : ‖w - a ℓ‖ < modelRadius δ C ℓ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hℓ
      rcases lt_trichotomy ℓ k with hlt | rfl | hgt
      · have hsucc := norm_add_radius_lt_norm_sub_radius_succ' hgs.1 ℓ
        have hmono : ‖a (ℓ + 1)‖ - modelRadius δ C (ℓ + 1) ≤ ‖a k‖ - modelRadius δ C k :=
          (norm_center_sub_radius_strictMono hgs.1).monotone (Nat.succ_le_of_lt hlt)
        have htri : ‖w‖ ≤ ‖w - a ℓ‖ + ‖a ℓ‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - a ℓ) (a ℓ)
        dsimp only [r'] at hw_norm
        linarith
      · have htri : ‖w‖ ≤ ‖w - a k‖ + ‖a k‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - a k) (a k)
        dsimp only [r'] at hw_norm
        linarith
      · have hmono : ‖a (k + 1)‖ - modelRadius δ C (k + 1) ≤ ‖a ℓ‖ - modelRadius δ C ℓ :=
          (norm_center_sub_radius_strictMono hgs.1).monotone (Nat.succ_le_of_lt hgt)
        have htri : ‖a ℓ‖ ≤ ‖a ℓ - w‖ + ‖w‖ := by
          simpa [sub_add_cancel] using norm_add_le (a ℓ - w) w
        rw [norm_sub_rev] at htri
        linarith
    have hT_mono : ValueDistribution.shimizuAhlforsChar (patchedCurve hg hgs.1) r ≤
        ValueDistribution.shimizuAhlforsChar (patchedCurve hg hgs.1) r' :=
      ValueDistribution.shimizuAhlforsChar_monoOn (patchedCurve hg hgs.1) hr_ge1 hr'_ge1 hcase
    have hstep := shimizuAhlforsChar_patchedCurve_le_step hg hgs.1 hR0 hr'_exp hr'_lt hsphere
    have hmul_lt : ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) +
          Real.sqrt ((n : ℝ) + 1)) * Real.log r' <
        φ (‖a k‖ - modelRadius δ C k) * Real.log (‖a k‖ - modelRadius δ C k) := by
      have h1 := mul_lt_mul_of_pos_right hdom hlog_lo_pos
      have heq : ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) +
            Real.sqrt ((n : ℝ) + 1)) *
          (Real.log r' / Real.log (‖a k‖ - modelRadius δ C k)) *
          Real.log (‖a k‖ - modelRadius δ C k) =
          ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) +
            Real.sqrt ((n : ℝ) + 1)) * Real.log r' := by
        field_simp [hlog_lo_pos.ne']
      rwa [heq] at h1
    have hprod_le : φ (‖a k‖ - modelRadius δ C k) * Real.log (‖a k‖ - modelRadius δ C k) ≤
        φ r * Real.log r :=
      mul_le_mul hφ_le hlog_le hlog_lo_pos.le (hφ_pos _ hr_pos).le
    exact (hT_mono.trans hstep).trans (hmul_lt.le.trans hprod_le)

end LargeRadiusGrowth

/-! ### 3. Small-Disc Characteristic Bound and Lemma 3.4 (`lem-control-T`) -/

section SmallDiscControl

/-- Small-disc uniform coordinate threshold `ε₀` appearing in Lemmas 3.4 and 3.5: equal to `1`
when `n = 0` and `min 1 (sqrt (φ 1 / (n * r₀^2 * (r₀ + 1)^2)))` for `1 ≤ n`. -/
noncomputable def smallDiscEps (φ : ℝ → ℝ) (n : ℕ) (r₀ : ℝ) : ℝ :=
  if n = 0 then 1 else min 1 (Real.sqrt (φ 1 / ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2)))

/-- Unfolding identity for `smallDiscEps`. -/
theorem smallDiscEps_def (φ : ℝ → ℝ) (n : ℕ) (r₀ : ℝ) :
    smallDiscEps φ n r₀ =
      if n = 0 then 1 else min 1 (Real.sqrt (φ 1 / ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2))) := by
  rfl

/-- Evaluation of `smallDiscEps` at `n = 0`. -/
@[simp]
theorem smallDiscEps_zero (φ : ℝ → ℝ) (r₀ : ℝ) : smallDiscEps φ 0 r₀ = 1 := by
  simp [smallDiscEps_def]

/-- Positivity of `smallDiscEps φ n r₀` when `0 < φ 1` and `0 < r₀`. -/
theorem smallDiscEps_pos {φ : ℝ → ℝ} (hφ1 : 0 < φ 1) (n : ℕ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    0 < smallDiscEps φ n r₀ := by
  rw [smallDiscEps_def]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdenom : 0 < (n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2 := by positivity
    exact lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hφ1 hdenom))

/-- `smallDiscEps φ n r₀` is always at most `1`. -/
theorem smallDiscEps_le_one (φ : ℝ → ℝ) (n : ℕ) (r₀ : ℝ) : smallDiscEps φ n r₀ ≤ 1 := by
  rw [smallDiscEps_def]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact min_le_left _ _

/-- Key quadratic inequality `(n : ℝ) * (smallDiscEps φ n r₀) ^ 2 * r₀ ^ 2 * (r₀ + 1) ^ 2 ≤ φ 1`
when `0 < φ 1` and `0 < r₀`. -/
theorem mul_sq_smallDiscEps_le {φ : ℝ → ℝ} (hφ1 : 0 < φ 1) (n : ℕ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (n : ℝ) * (smallDiscEps φ n r₀) ^ 2 * r₀ ^ 2 * (r₀ + 1) ^ 2 ≤ φ 1 := by
  by_cases hn : n = 0
  · subst hn
    simp [hφ1.le]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdenom : 0 < (n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2 := by positivity
    have hle : smallDiscEps φ n r₀ ≤ Real.sqrt (φ 1 / ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2)) := by
      rw [smallDiscEps_def]
      simp only [hn, ↓reduceIte]
      exact min_le_right _ _
    have hnn : 0 ≤ smallDiscEps φ n r₀ := (smallDiscEps_pos hφ1 n hr₀).le
    have hsq : (smallDiscEps φ n r₀) ^ 2 ≤ φ 1 / ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2) := by
      calc (smallDiscEps φ n r₀) ^ 2
          ≤ (Real.sqrt (φ 1 / ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2))) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg (φ 1 / ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2))]) hle
        _ = φ 1 / ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2) :=
            Real.sq_sqrt (div_nonneg hφ1.le hdenom.le)
    calc (n : ℝ) * (smallDiscEps φ n r₀) ^ 2 * r₀ ^ 2 * (r₀ + 1) ^ 2
        = ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2) * (smallDiscEps φ n r₀) ^ 2 := by ring
      _ ≤ ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2) * (φ 1 / ((n : ℝ) * r₀ ^ 2 * (r₀ + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hdenom.le
      _ = φ 1 := mul_div_cancel₀ _ hdenom.ne'

private lemma poleMultiplicity_eq_zero_of_norm_le_closedBall {f : ℂ → ℂ}
    (hf : Meromorphic f) {R M : ℝ} (hR : 0 < R)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ValueDistribution.poleMultiplicity f z = 0 := by
  by_contra hne
  have hord_neg : meromorphicOrderAt f z < 0 := by
    by_contra hnn
    push Not at hnn
    have hdiv_nn : 0 ≤ MeromorphicOn.divisor f Set.univ z := by
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr hnn
    have hpm : ValueDistribution.poleMultiplicity f z = 0 := by
      rw [ValueDistribution.poleMultiplicity_def]
      omega
    exact hne hpm
  have htend := (tendsto_cobounded_iff_meromorphicOrderAt_neg (hf z)).mpr hord_neg
  have hcompl : (Metric.closedBall (0 : ℂ) M)ᶜ ∈ Bornology.cobounded ℂ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem (i := M) trivial
  have hev := htend.eventually hcompl
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hbad : ∃ w ∈ Metric.closedBall (0 : ℂ) R, w ≠ z ∧ dist w z < δ := by
    by_cases hz0 : z = 0
    · subst hz0
      let t : ℝ := min (δ / 2) (R / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos hR)
      let w : ℂ := (t : ℂ)
      have hw_cb : w ∈ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
        exact (min_le_right _ _).trans (by linarith)
      have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have hw_dist : dist w 0 < δ := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact (min_le_left _ _).trans_lt (by linarith)
      exact ⟨w, hw_cb, hw_ne, hw_dist⟩
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let t : ℝ := min (1 / 2) (δ / (2 * ‖z‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
      have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
      let w : ℂ := ((1 - t : ℝ) : ℂ) * z
      have hw_cb : w ∈ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        exact (mul_le_of_le_one_left hz_pos.le (by linarith)).trans hz_norm
      have hw_sub : w - z = -((t : ℝ) : ℂ) * z := by
        dsimp only [w]
        push_cast
        ring
      have hw_dist_eq : dist w z = t * ‖z‖ := by
        rw [dist_eq_norm, hw_sub, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
      have hw_ne : w ≠ z := by
        rw [ne_eq, ← dist_eq_zero, hw_dist_eq]
        exact (mul_pos ht_pos hz_pos).ne'
      have hw_dist : dist w z < δ := by
        rw [hw_dist_eq]
        have h1 : t ≤ δ / (2 * ‖z‖) := min_le_right _ _
        have h2 : t * ‖z‖ ≤ δ / (2 * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right h1 hz_pos.le
        have h3 : δ / (2 * ‖z‖) * ‖z‖ = δ / 2 := by
          field_simp [hz_pos.ne']
        linarith
      exact ⟨w, hw_cb, hw_ne, hw_dist⟩
  obtain ⟨w, hw_cb, hw_ne, hw_dist⟩ := hbad
  have hw_gt : M < ‖f w‖ := by
    have hmem := hδ hw_dist hw_ne
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hmem
  linarith [hbound w hw_cb]

private lemma coords_zero_ne_zero_of_norm_le_closedBall {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hh : ∀ j, Meromorphic (h j)) {R M : ℝ} (hR : 0 < R)
    (hbound : ∀ j, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖h j z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      (ValueDistribution.ofMeromorphicTuple h hh).2.coords 0 z ≠ 0 := by
  let rep := (ValueDistribution.ofMeromorphicTuple h hh).2
  have hmero0 : MeromorphicOn (rep.coords 0) Set.univ :=
    ((rep.differentiable 0).differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  have hnot_top : ∀ z : ℂ, meromorphicOrderAt (rep.coords 0) z ≠ ⊤ := by
    by_contra hbad
    push Not at hbad
    obtain ⟨z₀, hz₀⟩ := hbad
    have hall_top : ∀ w : ℂ, meromorphicOrderAt (rep.coords 0) w = ⊤ := by
      by_contra hne
      push Not at hne
      obtain ⟨w, hw⟩ := hne
      have hall := (hmero0.exists_meromorphicOrderAt_ne_top_iff_forall_mem
        isConnected_univ).mp ⟨w, Set.mem_univ w, hw⟩
      exact hall z₀ (Set.mem_univ z₀) hz₀
    have hzero0 : ∀ w : ℂ, rep.coords 0 w = 0 := fun w ↦ by
      have hev_nhds : rep.coords 0 =ᶠ[𝓝[≠] w] fun _ ↦ (0 : ℂ) :=
        meromorphicOrderAt_eq_top_iff.mp (hall_top w)
      have htend : Filter.Tendsto (rep.coords 0) (𝓝[≠] w) (𝓝 (rep.coords 0 w)) :=
        ((rep.differentiable 0).continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev_nhds.symm)
    have hzero_succ : ∀ j : Fin n, rep.coords j.succ 0 = 0 := fun j ↦ by
      have hev_cod : rep.coords j.succ =ᶠ[Filter.codiscrete ℂ] fun _ ↦ (0 : ℂ) := by
        filter_upwards [ValueDistribution.ofMeromorphicTuple_coords_succ_eventuallyEq h hh j]
          with w hw
        have hw' : rep.coords j.succ w = rep.coords 0 w * h j w := hw
        simp [hw', hzero0 w]
      have hev_nhds : rep.coords j.succ =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ (0 : ℂ) :=
        hev_cod.filter_mono (nhdsNE_le_codiscrete 0)
      have htend : Filter.Tendsto (rep.coords j.succ) (𝓝[≠] (0 : ℂ))
          (𝓝 (rep.coords j.succ 0)) :=
        ((rep.differentiable j.succ).continuous.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev_nhds.symm)
    obtain ⟨i, hi⟩ := rep.coprime 0
    exact Fin.cases (fun h ↦ h (hzero0 0)) (fun j h ↦ h (hzero_succ j)) i hi
  intro z hz
  have hzm : ValueDistribution.zeroMultiplicity (rep.coords 0) z = 0 := by
    rw [ValueDistribution.ofMeromorphicTuple_zeroMultiplicity_zero]
    have hpm : ∀ j : Fin n, ValueDistribution.poleMultiplicity (h j) z = 0 := fun j ↦
      poleMultiplicity_eq_zero_of_norm_le_closedBall (hh j) hR (hbound j) hz
    simp [hpm]
  have han : AnalyticAt ℂ (rep.coords 0) z :=
    (rep.differentiable 0).differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ z)
  rw [← han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff]
  have hord_nn : 0 ≤ meromorphicOrderAt (rep.coords 0) z := han.meromorphicOrderAt_nonneg
  lift meromorphicOrderAt (rep.coords 0) z to ℤ using hnot_top z with m hm
  have hm_eq : (meromorphicOrderAt (rep.coords 0) z).untop₀ = m := by rw [← hm]; rfl
  rw [ValueDistribution.zeroMultiplicity_def, MeromorphicOn.divisor_apply hmero0 (Set.mem_univ z),
    hm_eq] at hzm
  have hm_nn : 0 ≤ m := by exact_mod_cast hord_nn
  have hm0 : m = 0 := by omega
  simp [hm0]

/-- **Lemma 3.4, explicit `smallDiscEps` form**: if each meromorphic
coordinate `h j` satisfies `‖h j z‖ ≤ smallDiscEps φ n r₀` on `closedBall 0 (r₀ + 1)`, then
the Weierstrass-lifted curve `F = (ofMeromorphicTuple h hh).1` satisfies
`T(r, F) ≤ φ r * log r` for all `r ∈ [1, r₀]`. -/
theorem shimizuAhlforsChar_le_of_bound_on_closedBall_of_smallDiscEps {n : ℕ} {φ : ℝ → ℝ}
    (hφ_pos : ∀ r > 0, 0 < φ r) (hφ_mono : MonotoneOn φ (Set.Ioi 0))
    {r₀ : ℝ} (hr₀ : 1 < r₀) (h : Fin n → ℂ → ℂ) (hh : ∀ j, Meromorphic (h j))
    (hbound : ∀ j, ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ + 1), ‖h j z‖ ≤ smallDiscEps φ n r₀)
    {r : ℝ} (hr : r ∈ Set.Icc 1 r₀) :
    ValueDistribution.shimizuAhlforsChar (ValueDistribution.ofMeromorphicTuple h hh).1 r ≤
      φ r * Real.log r := by
  let ε₀ : ℝ := smallDiscEps φ n r₀
  have hφ1 : 0 < φ 1 := hφ_pos 1 zero_lt_one
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hR_pos : 0 < r₀ + 1 := by positivity
  have hε₀_pos : 0 < ε₀ := smallDiscEps_pos hφ1 n hr₀_pos
  let F := (ValueDistribution.ofMeromorphicTuple h hh).1
  let rep := (ValueDistribution.ofMeromorphicTuple h hh).2
  have hnz : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ + 1), rep.coords 0 z ≠ 0 :=
    coords_zero_ne_zero_of_norm_le_closedBall h hh hR_pos hbound
  let f : Fin n → ℂ → ℂ := fun j w ↦ TauCeti.ComplexProjectiveSpace.affineChart 0 (F w) j
  have hf_eq : ∀ j w, f j w = rep.coords j.succ w / rep.coords 0 w := fun j w ↦ by
    dsimp only [f]
    rw [rep.eq_ofHomogeneous w, ValueDistribution.affineChart_ofHomogeneous]
    simp
  have hf_an : ∀ j, AnalyticOnNhd ℂ (f j) (Metric.closedBall (0 : ℂ) (r₀ + 1)) := by
    intro j z hz
    have hnum : AnalyticAt ℂ (rep.coords j.succ) z :=
      (rep.differentiable j.succ).differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ z)
    have hden : AnalyticAt ℂ (rep.coords 0) z :=
      (rep.differentiable 0).differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ z)
    have hdiv := hnum.div hden (hnz z hz)
    exact hdiv.congr (Filter.Eventually.of_forall fun w ↦ (hf_eq j w).symm)
  have hf_ball : ∀ j, ∀ w ∈ Metric.ball (0 : ℂ) (r₀ + 1), ‖f j w‖ ≤ ε₀ := by
    intro j w hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) (r₀ + 1) := Metric.ball_subset_closedBall hw
    have hnz_nhds : ∀ᶠ u in 𝓝[≠] w, rep.coords 0 u ≠ 0 :=
      ((rep.differentiable 0).continuous.continuousAt.eventually_ne (hnz w hw_cb)).filter_mono
        nhdsWithin_le_nhds
    have hball_nhds : ∀ᶠ u in 𝓝[≠] w, u ∈ Metric.ball (0 : ℂ) (r₀ + 1) :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw)
    have heq_nhds : ∀ᶠ u in 𝓝[≠] w, rep.coords j.succ u = rep.coords 0 u * h j u :=
      (ValueDistribution.ofMeromorphicTuple_coords_succ_eventuallyEq h hh j).filter_mono
        (nhdsNE_le_codiscrete w)
    have hev_norm : ∀ᶠ u in 𝓝[≠] w, ‖f j u‖ ≤ ε₀ := by
      filter_upwards [hnz_nhds, hball_nhds, heq_nhds] with u hu0 huB huEq
      have hu_eq : f j u = h j u := by
        rw [hf_eq j u, huEq, mul_div_cancel_left₀ _ hu0]
      rw [hu_eq]
      exact hbound j u (Metric.ball_subset_closedBall huB)
    have htend : Filter.Tendsto (fun u ↦ ‖f j u‖) (𝓝[≠] w) (𝓝 ‖f j w‖) :=
      (hf_an j w hw_cb).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend hev_norm
  have hf_cb : ∀ j, ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ + 1), ‖f j z‖ ≤ ε₀ := by
    intro j z hz
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) (r₀ + 1)) := by
      rwa [closure_ball (0 : ℂ) hR_pos.ne']
    have hne : (𝓝[Metric.ball (0 : ℂ) (r₀ + 1)] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hcont : ContinuousWithinAt (fun u ↦ ‖f j u‖) (Metric.ball (0 : ℂ) (r₀ + 1)) z :=
      (hf_an j z hz).continuousAt.norm.continuousWithinAt
    have hev : ∀ᶠ u in 𝓝[Metric.ball (0 : ℂ) (r₀ + 1)] z, ‖f j u‖ ≤ ε₀ :=
      eventually_nhdsWithin_of_forall fun u hu ↦ hf_ball j u hu
    exact le_of_tendsto hcont.tendsto hev
  have hopen : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      F z ∈ TauCeti.ComplexProjectiveSpace.affineOpen 0 := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (r₀ + 1) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)
    rw [rep.eq_ofHomogeneous z, ValueDistribution.ofHomogeneous_mem_affineOpen_iff]
    exact hnz z hz_cb
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) r₀, ∀ j : Fin n,
      ‖deriv (f j) z‖ ≤ ε₀ := by
    intro z hz j
    have hz_norm : ‖z‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsub : Metric.closedBall z 1 ⊆ Metric.closedBall (0 : ℂ) (r₀ + 1) := by
      intro ζ hζ
      have hζz : ‖ζ - z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
      have htri : ‖ζ‖ ≤ ‖ζ - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (ζ - z) z
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hdiff : DiffContOnCl ℂ (f j) (Metric.ball z 1) :=
      ((hf_an j).differentiableOn.mono hsub).diffContOnCl_ball Set.Subset.rfl
    have hsph : ∀ ζ ∈ Metric.sphere z 1, ‖f j ζ‖ ≤ ε₀ := fun ζ hζ ↦
      hf_cb j ζ (hsub (Metric.sphere_subset_closedBall hζ))
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hdiff hsph
  have hchar := ValueDistribution.shimizuAhlforsChar_le_of_norm_deriv_le F 0 hr.1 hr.2
    hε₀_pos.le hopen hderiv
  have hsq_le : (n : ℝ) * ε₀ ^ 2 * r₀ ^ 2 ≤ φ 1 := by
    have h1 : (1 : ℝ) ≤ (r₀ + 1) ^ 2 := by
      have : (1 : ℝ) ≤ r₀ + 1 := by linarith
      nlinarith
    have h2 : (n : ℝ) * ε₀ ^ 2 * r₀ ^ 2 ≤ (n : ℝ) * ε₀ ^ 2 * r₀ ^ 2 * (r₀ + 1) ^ 2 :=
      le_mul_of_one_le_right (by positivity) h1
    exact h2.trans (mul_sq_smallDiscEps_le hφ1 n hr₀_pos)
  have hφ1_le : φ 1 ≤ φ r := hφ_mono zero_lt_one (zero_lt_one.trans_le hr.1) hr.1
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr.1
  exact hchar.trans (mul_le_mul_of_nonneg_right (hsq_le.trans hφ1_le) hlog_nn)

/-- **Lemma 3.4**: for any positive monotone growth rate `φ` and `r₀ > 1`,
there exists `ε₀ > 0` such that any meromorphic tuple `h` bounded by `ε₀` on `closedBall 0 (r₀ + 1)`
lifts to a curve whose Shimizu–Ahlfors characteristic satisfies `T(r, F) ≤ φ r * log r` on
`[1, r₀]`. -/
theorem shimizuAhlforsChar_le_of_bound_on_closedBall {n : ℕ} {φ : ℝ → ℝ}
    (hφ_pos : ∀ r > 0, 0 < φ r) (hφ_mono : MonotoneOn φ (Set.Ioi 0))
    {r₀ : ℝ} (hr₀ : 1 < r₀) :
    ∃ ε₀ > 0, ∀ (h : Fin n → ℂ → ℂ) (hh : ∀ j, Meromorphic (h j)),
      (∀ j, ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ + 1), ‖h j z‖ ≤ ε₀) →
        ∀ r ∈ Set.Icc 1 r₀,
          ValueDistribution.shimizuAhlforsChar (ValueDistribution.ofMeromorphicTuple h hh).1 r ≤
            φ r * Real.log r :=
  ⟨smallDiscEps φ n r₀, smallDiscEps_pos (hφ_pos 1 zero_lt_one) n (zero_lt_one.trans hr₀),
    fun h hh hbound _ hr ↦
      shimizuAhlforsChar_le_of_bound_on_closedBall_of_smallDiscEps hφ_pos hφ_mono hr₀ h hh
        hbound hr⟩

end SmallDiscControl

/-! ### 4. Small-Radius Growth Estimate and Lemma 3.5 (`dirty lemma`) -/

section SmallRadiusGrowth

/-- **Lemma 3.5**: under the origin-separation condition
`\eqref{condition-growth-3}` (`modelRadius δ C k / smallDiscEps φ n r₀ + r₀ + 1 < ‖a k‖`) and
`IsGrowthSeparated`, `T(r, patchedCurve hg hgs.1) ≤ φ r * log r` holds for all
`r ∈ [1, ‖a 0‖ - modelRadius δ C 0)`. -/
theorem shimizuAhlforsChar_patchedCurve_le_small {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {δ C : ℕ → ℝ} {a : ℕ → ℂ} {φ : ℝ → ℝ} (hφ_pos : ∀ r > 0, 0 < φ r)
    (hφ_mono : MonotoneOn φ (Set.Ioi 0)) {r₀ : ℝ} (hr₀_exp : Real.exp 1 < r₀)
    (hr₀ : ∀ r > r₀, Real.sqrt ((n : ℝ) + 1) < φ r * Real.log r)
    (hg : IsModelDecayBound g δ C) (hgs : IsGrowthSeparated g δ C a φ)
    (horig : ∀ k : ℕ, modelRadius δ C k / smallDiscEps φ n r₀ + r₀ + 1 < ‖a k‖) :
    ∀ r ∈ Set.Ico 1 (‖a 0‖ - modelRadius δ C 0),
      ValueDistribution.shimizuAhlforsChar (patchedCurve hg hgs.1) r ≤ φ r * Real.log r := by
  intro r hr
  have hr₀_gt1 : 1 < r₀ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hr₀_exp
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  have hφ1 : 0 < φ 1 := hφ_pos 1 zero_lt_one
  have hε₀_pos : 0 < smallDiscEps φ n r₀ := smallDiscEps_pos hφ1 n hr₀_pos
  have hε₀_le1 : smallDiscEps φ n r₀ ≤ 1 := smallDiscEps_le_one φ n r₀
  by_cases hr_le : r ≤ r₀
  · have hbound : ∀ j : Fin n, ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ + 1),
        ‖patchedCoord g a j z‖ ≤ smallDiscEps φ n r₀ := fun j z hz ↦
      norm_patchedCoord_le_of_origin_sep hg hε₀_pos hε₀_le1 horig j hz
    rw [patchedCurve_def]
    exact shimizuAhlforsChar_le_of_bound_on_closedBall_of_smallDiscEps hφ_pos hφ_mono hr₀_gt1
      (patchedCoord g a) (fun j ↦ meromorphic_patchedCoord hg hgs.1 j) hbound ⟨hr.1, hr_le⟩
  · push Not at hr_le
    have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
    have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) |r|,
        ∀ k : ℕ, w ∉ Metric.ball (a k) (modelRadius δ C k) := by
      intro w hw k hk
      have hw_norm : ‖w‖ = r := by
        have hw' : ‖w‖ = |r| := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        rw [hw', abs_of_pos hr_pos]
      have hmono : ‖a 0‖ - modelRadius δ C 0 ≤ ‖a k‖ - modelRadius δ C k :=
        (norm_center_sub_radius_strictMono hgs.1).monotone (Nat.zero_le k)
      have hk_norm : ‖w - a k‖ < modelRadius δ C k := by
        simpa [Metric.mem_ball, dist_eq_norm] using hk
      have htri : ‖a k‖ ≤ ‖a k - w‖ + ‖w‖ := by
        simpa [sub_add_cancel] using norm_add_le (a k - w) w
      rw [norm_sub_rev] at htri
      linarith [hr.2]
    have hR0 : modelRadius δ C 0 < ‖a 0‖ := by linarith [hgs.2.1 0]
    have hprox := coordHyperplaneProximity_patchedCurve_le_sqrt hg hgs.1 hsphere
    have hcnt : ValueDistribution.coordHyperplaneIntCounting (patchedCurve hg hgs.1) 0 r ≤ 0 := by
      have h1 := ValueDistribution.coordHyperplaneIntCounting_le_counting_mul_log
        (patchedCurve hg hgs.1) 0 hr.1
      have h2 := coordHyperplaneCounting_patchedCurve_eq_zero_of_lt hg hgs.1 hr.2
      rw [h2, zero_mul] at h1
      exact h1
    have hfirst := ValueDistribution.shimizuAhlforsChar_le_coordHyperplaneProximity_add_counting
      (patchedCurve hg hgs.1) 0 (exists_mem_affineOpen_zero_patchedCurve hg hgs.1 hR0) hr.1
    exact (hfirst.trans (by linarith)).trans (hr₀ r hr_le).le

/-- Combined global slow-growth bound covering every `r ≥ 1` under the hypotheses of Lemmas 3.3
and 3.5. -/
theorem shimizuAhlforsChar_patchedCurve_le {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} {φ : ℝ → ℝ} (hφ_pos : ∀ r > 0, 0 < φ r)
    (hφ_mono : MonotoneOn φ (Set.Ioi 0)) {r₀ : ℝ} (hr₀_exp : Real.exp 1 < r₀)
    (hr₀ : ∀ r > r₀, Real.sqrt ((n : ℝ) + 1) < φ r * Real.log r)
    (hg : IsModelDecayBound g δ C) (hgs : IsGrowthSeparated g δ C a φ)
    (horig : ∀ k : ℕ, modelRadius δ C k / smallDiscEps φ n r₀ + r₀ + 1 < ‖a k‖)
    {r : ℝ} (hr : 1 ≤ r) :
    ValueDistribution.shimizuAhlforsChar (patchedCurve hg hgs.1) r ≤ φ r * Real.log r := by
  by_cases hlt : r < ‖a 0‖ - modelRadius δ C 0
  · exact shimizuAhlforsChar_patchedCurve_le_small hφ_pos hφ_mono hr₀_exp hr₀ hg hgs horig
      r ⟨hr, hlt⟩
  · push Not at hlt
    have hr_exp : Real.exp 1 ≤ r := by
      have hφ1 : 0 < φ 1 := hφ_pos 1 zero_lt_one
      have hr₀_pos : 0 < r₀ := (Real.exp_pos 1).trans hr₀_exp
      have hε₀_pos : 0 < smallDiscEps φ n r₀ := smallDiscEps_pos hφ1 n hr₀_pos
      have hε₀_le1 : smallDiscEps φ n r₀ ≤ 1 := smallDiscEps_le_one φ n r₀
      have hR0_pos : 0 < modelRadius δ C 0 := modelRadius_pos (hg.delta_pos 0) (hg.C_pos 0)
      have hrad_div : modelRadius δ C 0 ≤ modelRadius δ C 0 / smallDiscEps φ n r₀ :=
        (le_div_iff₀ hε₀_pos).mpr (mul_le_of_le_one_right hR0_pos.le hε₀_le1)
      linarith [horig 0]
    exact shimizuAhlforsChar_patchedCurve_le_of_growth hφ_pos hφ_mono hg hgs (max_le hlt hr_exp)

end SmallRadiusGrowth

end Papers.arxiv_2304_04929
