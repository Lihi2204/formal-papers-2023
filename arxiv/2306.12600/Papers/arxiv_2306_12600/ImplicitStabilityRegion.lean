module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600 (v2), https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2306_12600.ImplicitLyapunovStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Implicit Stability Region, Practical Box, and Stepsize Scaling (§3.1)

Formalization of the third-quadrant implicit stability region `S`, practical box
`R_I = [-100, 0]^2`, practical stability, stepsize scaling, and benchmark evaluations from
Section 3.1 of J. S. C. Prentice, *"Stability analysis of an implicit and explicit numerical method
for Volterra integro-differential equations with kernel $K(x, y(t), t)$"* (`arXiv:2306.12600` v1),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_12600.implicitStabilityRegion`: third-quadrant implicit stability region
  `S`.
* `Papers.arxiv_2306_12600.implicitPracticalBox`: practical test square `R_I = [-100, 0]^2`.
* `Papers.arxiv_2306_12600.IsPracticallyStableImplicit`: practical stability up to horizon `N`.
* `Papers.arxiv_2306_12600.abs_implicitStabilityFn_lt_two` and
  `Papers.arxiv_2306_12600.implicitStabilityRegion_eq`: complete third-quadrant stability
  characterization `S = {(z, w) | z < 0, w ≤ 0} ∪ {(0, 0)}`.
* `Papers.arxiv_2306_12600.implicitPracticalBox_practicallyStable`,
  `Papers.arxiv_2306_12600.implicitPracticalBox_not_subset_region`, and
  `Papers.arxiv_2306_12600.implicitStabilityRegion_ne_implicitPracticalBox`: practical stability
  across `R_I` and literal inequality `S ≠ R_I`.
* `Papers.arxiv_2306_12600.exists_stepsize_mem_implicitPracticalBox`,
  `Papers.arxiv_2306_12600.abs_testStep_lt_two_of_nonpos`, and
  `Papers.arxiv_2306_12600.tendsto_testStep_zero`: stepsize scaling and trajectory stability.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12600

open Filter
open scoped Topology

/-! ### Stability Region `S`, Practical Box `R_I`, and Third-Quadrant Stability -/

/-- The third-quadrant implicit stability region `S`: points `(z, w)` with `z < 0`, `w ≤ 0`
satisfying `|P_i(z, w)| < 2` for all positive steps `i ≥ 1`, together with the origin `(0, 0)`. -/
def implicitStabilityRegion : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ p.2 ≤ 0 ∧ ∀ i ≥ 1, |implicitStabilityFn p.1 p.2 i| < 2} ∪ {(0, 0)}

/-- The practical test square `R_I = [-100, 0] × [-100, 0]`. -/
def implicitPracticalBox : Set (ℝ × ℝ) :=
  Set.Icc (-100 : ℝ) 0 ×ˢ Set.Icc (-100 : ℝ) 0

/-- Practical stability up to horizon `N`: no positive index `i ∈ [1, N]` violates
`|P_i(z, w)| ≤ 2`. -/
def IsPracticallyStableImplicit (N : ℕ) (p : ℝ × ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 1 N, |implicitStabilityFn p.1 p.2 i| ≤ 2

/-- Membership characterization for `implicitStabilityRegion`. -/
@[simp]
theorem mem_implicitStabilityRegion_iff (p : ℝ × ℝ) :
    p ∈ implicitStabilityRegion ↔
      (p.1 < 0 ∧ p.2 ≤ 0 ∧ ∀ i ≥ 1, |implicitStabilityFn p.1 p.2 i| < 2) ∨ p = (0, 0) := by
  rfl

/-- Membership characterization for `implicitPracticalBox`. -/
@[simp]
theorem mem_implicitPracticalBox_iff (p : ℝ × ℝ) :
    p ∈ implicitPracticalBox ↔ (-100 ≤ p.1 ∧ p.1 ≤ 0) ∧ (-100 ≤ p.2 ∧ p.2 ≤ 0) := by
  rw [implicitPracticalBox, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

/-- Unfolding lemma for `IsPracticallyStableImplicit`. -/
@[simp]
theorem isPracticallyStableImplicit_def (N : ℕ) (p : ℝ × ℝ) :
    IsPracticallyStableImplicit N p ↔
      ∀ i ∈ Finset.Icc 1 N, |implicitStabilityFn p.1 p.2 i| ≤ 2 := by
  rfl

/-- Equivalence between `IsPracticallyStableImplicit N p` and the absence of any `i ∈ [1, N]`
with `2 < |P_i(z, w)|`. -/
theorem isPracticallyStableImplicit_iff_not_exists_gt_two (N : ℕ) (p : ℝ × ℝ) :
    IsPracticallyStableImplicit N p ↔
      ¬ ∃ i ∈ Finset.Icc 1 N, 2 < |implicitStabilityFn p.1 p.2 i| := by
  rw [isPracticallyStableImplicit_def]
  simp only [not_exists, not_and, not_lt]

/-- Complete third-quadrant strict stability bound: for every `(z, w)` with `z ≤ 0`, `w ≤ 0`,
and `(z, w) ≠ (0, 0)`, and every step index `i ≥ 1`, `|P_i(z, w)| < 2`. -/
theorem abs_implicitStabilityFn_lt_two {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0)
    (hne : z < 0 ∨ w < 0) {i : ℕ} (hi : 1 ≤ i) :
    |implicitStabilityFn z w i| < 2 := by
  rcases eq_or_lt_of_le hw with rfl | hw_neg
  · have hz_neg : z < 0 := by
      rcases hne with hz' | hw'
      · exact hz'
      · exact absurd hw' (lt_irrefl 0)
    exact abs_implicitStabilityFn_w_zero_lt_two hz_neg hi
  · exact abs_implicitStabilityFn_lt_two_of_nonpos_of_neg hz hw_neg hi

/-- Non-strict bound `|P_i(z, w)| ≤ 2` across the entire closed third quadrant `z ≤ 0`, `w ≤ 0`
for all `i : ℕ` (including `i = 0` and `(z, w) = (0, 0)`). -/
theorem abs_implicitStabilityFn_le_two {z w : ℝ} (hz : z ≤ 0) (hw : w ≤ 0) (i : ℕ) :
    |implicitStabilityFn z w i| ≤ 2 := by
  cases i with
  | zero => simp
  | succ n =>
      by_cases h0 : z = 0 ∧ w = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp
      · have hne : z < 0 ∨ w < 0 := by
          rcases eq_or_lt_of_le hz with rfl | hz'
          · right
            exact lt_of_le_of_ne hw fun hw0 => h0 ⟨rfl, hw0⟩
          · left
            exact hz'
        exact (abs_implicitStabilityFn_lt_two hz hw hne (Nat.succ_pos n)).le

/-- Analytical resolution of the third-quadrant stability region: `implicitStabilityRegion`
coincides with `{p | p.1 < 0 ∧ p.2 ≤ 0} ∪ {(0, 0)}`. -/
theorem implicitStabilityRegion_eq :
    implicitStabilityRegion = {p : ℝ × ℝ | p.1 < 0 ∧ p.2 ≤ 0} ∪ {(0, 0)} := by
  ext p
  simp only [mem_implicitStabilityRegion_iff, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨hp1, hp2, _⟩ | rfl)
    · exact Or.inl ⟨hp1, hp2⟩
    · exact Or.inr rfl
  · rintro (⟨hp1, hp2⟩ | rfl)
    · exact Or.inl ⟨hp1, hp2, fun i hi => abs_implicitStabilityFn_lt_two hp1.le hp2 (Or.inl hp1) hi⟩
    · exact Or.inr rfl

/-- Including the boundary ray `{0} × (-∞, 0)`, every nonzero point in the closed third
quadrant satisfies `|P_i(z, w)| < 2` for all `i ≥ 1`. -/
theorem thirdQuadrant_closed_stability :
    {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ ∀ i ≥ 1, |implicitStabilityFn p.1 p.2 i| < 2} ∪ {(0, 0)} =
      {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0} := by
  ext p
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hp1, hp2, _⟩ | rfl)
    · exact ⟨hp1, hp2⟩
    · exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨hp1, hp2⟩
    by_cases h0 : p = (0, 0)
    · exact Or.inr h0
    · have hne : p.1 < 0 ∨ p.2 < 0 := by
        rcases eq_or_lt_of_le hp1 with hp10 | hp1'
        · right
          refine lt_of_le_of_ne hp2 fun hp20 => h0 ?_
          ext <;> simp [hp10, hp20]
        · left
          exact hp1'
      exact Or.inl ⟨hp1, hp2, fun i hi => abs_implicitStabilityFn_lt_two hp1 hp2 hne hi⟩

/-- Every point in the closed third quadrant `z ≤ 0`, `w ≤ 0` is practically stable for every
horizon `N : ℕ`. -/
theorem isPracticallyStableImplicit_of_nonpos {N : ℕ} {p : ℝ × ℝ}
    (hp1 : p.1 ≤ 0) (hp2 : p.2 ≤ 0) : IsPracticallyStableImplicit N p := by
  intro i _
  exact abs_implicitStabilityFn_le_two hp1 hp2 i

/-- Every point of the practical box `R_I = [-100, 0] × [-100, 0]` is practically stable for
every horizon `N : ℕ` (in particular for `N = 10^6`). -/
theorem implicitPracticalBox_practicallyStable (N : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ implicitPracticalBox) : IsPracticallyStableImplicit N p := by
  rw [mem_implicitPracticalBox_iff] at hp
  exact isPracticallyStableImplicit_of_nonpos hp.1.2 hp.2.2

/-- The subset of `implicitPracticalBox` excluding the boundary segment `{0} × [-100, 0)` lies
inside `implicitStabilityRegion`. -/
theorem implicitPracticalBox_strict_sub :
    {p ∈ implicitPracticalBox | p.1 < 0 ∨ p = (0, 0)} ⊆ implicitStabilityRegion := by
  intro p hp
  rw [implicitStabilityRegion_eq]
  rcases hp with ⟨hpBox, hpCond⟩
  rw [mem_implicitPracticalBox_iff] at hpBox
  rcases hpCond with hp1 | rfl
  · exact Or.inl ⟨hp1, hpBox.2.2⟩
  · exact Or.inr rfl

/-- The literal `z < 0` definition of `implicitStabilityRegion` excludes points on
`{0} × [-100, 0)`, even though every such point in `implicitPracticalBox` satisfies
`|P_i(0, w)| < 2` for `i ≥ 1`. -/
theorem implicitPracticalBox_not_subset_region :
    ¬ implicitPracticalBox ⊆ implicitStabilityRegion := by
  intro hsub
  have hmem : ((0 : ℝ), -1) ∈ implicitPracticalBox := by
    rw [mem_implicitPracticalBox_iff]
    norm_num
  have hreg := hsub hmem
  rw [implicitStabilityRegion_eq] at hreg
  rcases hreg with ⟨hlt, _⟩ | heq
  · linarith
  · have h1 : (-1 : ℝ) = 0 := congrArg Prod.snd heq
    norm_num at h1

/-- The third-quadrant stability region `S` is literally distinct from the practical box
`R_I`. -/
theorem implicitStabilityRegion_ne_implicitPracticalBox :
    implicitStabilityRegion ≠ implicitPracticalBox :=
  fun h ↦ implicitPracticalBox_not_subset_region (h ▸ Set.Subset.rfl)

/-- `implicitStabilityRegion` is unbounded in the third quadrant (so `S` strictly contains the
finite box `R_I \ ({0} × [-100, 0))`). -/
theorem implicitStabilityRegion_unbounded :
    ∀ B : ℝ, ∃ p ∈ implicitStabilityRegion, p.1 < B ∧ p.2 < B := by
  intro B
  let m := min B 0 - 1
  have hmB : m < B := by
    have hle : min B 0 ≤ B := min_le_left B 0
    dsimp [m]
    linarith
  have hm0 : m < 0 := by
    have hle : min B 0 ≤ 0 := min_le_right B 0
    dsimp [m]
    linarith
  refine ⟨(m, m), ?_, hmB, hmB⟩
  rw [implicitStabilityRegion_eq]
  left
  exact ⟨hm0, hm0.le⟩

/-- Stepsize scaling invariance in `R_I`: if `(lam, gam) ∈ R_I` and `h ∈ [0, 1]`, then
`(h * lam, h ^ 2 * gam) ∈ R_I`. -/
theorem mem_implicitPracticalBox_h_scale {lam gam h : ℝ}
    (hmem : (lam, gam) ∈ implicitPracticalBox) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (h * lam, h ^ 2 * gam) ∈ implicitPracticalBox := by
  rw [mem_implicitPracticalBox_iff] at hmem ⊢
  rcases hmem with ⟨⟨hlam_lo, hlam_hi⟩, ⟨hgam_lo, hgam_hi⟩⟩
  have hh2_nonneg : 0 ≤ h ^ 2 := sq_nonneg h
  have hh2_le : h ^ 2 ≤ 1 := by nlinarith
  refine ⟨⟨?_, mul_nonpos_of_nonneg_of_nonpos hh0 hlam_hi⟩,
    ⟨?_, mul_nonpos_of_nonneg_of_nonpos hh2_nonneg hgam_hi⟩⟩
  · nlinarith
  · nlinarith

/-- For arbitrary nonpositive test parameters `lam ≤ 0`, `gam ≤ 0`, there exists `h > 0` such
that `(h' * lam, h' ^ 2 * gam) ∈ R_I` for all `h' ∈ [0, h]`. -/
theorem exists_stepsize_mem_implicitPracticalBox {lam gam : ℝ} (hlam : lam ≤ 0) (hgam : gam ≤ 0) :
    ∃ h > 0, ∀ h' ∈ Set.Icc 0 h, (h' * lam, h' ^ 2 * gam) ∈ implicitPracticalBox := by
  have h1lam : 0 < 1 - lam := by linarith
  have h1gam : 0 < 1 - gam := by linarith
  let h := min 1 (min (100 / (1 - lam)) (100 / (1 - gam)))
  have hh_pos : 0 < h := by
    dsimp [h]
    positivity
  refine ⟨h, hh_pos, fun h' hh' => ?_⟩
  rcases hh' with ⟨hh'0, hh'h⟩
  have hh'1 : h' ≤ 1 := hh'h.trans (min_le_left _ _)
  have hh'lam : h' ≤ 100 / (1 - lam) :=
    hh'h.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh'gam : h' ≤ 100 / (1 - gam) :=
    hh'h.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh'sq_le : h' ^ 2 ≤ h' := by nlinarith
  have hmul_lam : h' * (1 - lam) ≤ 100 := by
    calc
      h' * (1 - lam) ≤ (100 / (1 - lam)) * (1 - lam) :=
        mul_le_mul_of_nonneg_right hh'lam h1lam.le
      _ = 100 := div_mul_cancel₀ _ h1lam.ne'
  have hmul_gam : h' ^ 2 * (1 - gam) ≤ 100 := by
    calc
      h' ^ 2 * (1 - gam) ≤ h' * (1 - gam) :=
        mul_le_mul_of_nonneg_right hh'sq_le h1gam.le
      _ ≤ (100 / (1 - gam)) * (1 - gam) :=
        mul_le_mul_of_nonneg_right hh'gam h1gam.le
      _ = 100 := div_mul_cancel₀ _ h1gam.ne'
  rw [mem_implicitPracticalBox_iff]
  refine ⟨⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hh'0 hlam⟩,
    ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h') hgam⟩⟩

/-- Unconditional strict stability of any implicit test-equation trajectory with `lam ≤ 0`,
`gam ≤ 0`, `(lam, gam) ≠ (0, 0)`, and positive stepsize `h > 0`. -/
theorem abs_testStep_lt_two_of_nonpos {lam gam h : ℝ} (hlam : lam ≤ 0) (hgam : gam ≤ 0)
    (hh : 0 < h) (hne : lam < 0 ∨ gam < 0) {y : ℕ → ℝ} (hy0 : y 0 = 2)
    (hstep : ∀ i, IsImplicitTestStep lam gam h y i) {i : ℕ} (hi : 1 ≤ i) :
    |y i| < 2 := by
  have hz : h * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hlam
  have hw : h ^ 2 * gam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) hgam
  have hzw : h * lam < 0 ∨ h ^ 2 * gam < 0 := by
    rcases hne with hlam' | hgam'
    · left
      exact mul_neg_of_pos_of_neg hh hlam'
    · right
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hh) hgam'
  have hden := implicitDenom_ne_zero hz hw
  have hy := (isImplicitTestStep_iff_eq_implicitStabilityFn hden).1 ⟨hy0, hstep⟩ i
  rw [hy]
  exact abs_implicitStabilityFn_lt_two hz hw hzw hi

/-- Asymptotic decay to `0` of any implicit test-equation trajectory with `lam ≤ 0`, `gam < 0`,
and positive stepsize `h > 0`. -/
theorem tendsto_testStep_zero {lam gam h : ℝ} (hlam : lam ≤ 0) (hgam : gam < 0) (hh : 0 < h)
    {y : ℕ → ℝ} (hy0 : y 0 = 2) (hstep : ∀ i, IsImplicitTestStep lam gam h y i) :
    Tendsto y atTop (𝓝 0) := by
  have hz : h * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hlam
  have hw : h ^ 2 * gam < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hh) hgam
  have hden := implicitDenom_ne_zero hz hw.le
  have heq : y = implicitStabilityFn (h * lam) (h ^ 2 * gam) := by
    ext i
    exact (isImplicitTestStep_iff_eq_implicitStabilityFn hden).1 ⟨hy0, hstep⟩ i
  rw [heq]
  exact tendsto_implicitStabilityFn_zero hz hw

/-! ### Benchmark Sanity Evaluations -/

/-- Exact benchmark evaluation at `(z, w) = (-1, -1)`: `P_1 = 4/5` and `P_2 = 0`. -/
theorem implicitStabilityFn_neg_one_neg_one :
    implicitStabilityFn (-1) (-1) 1 = 4 / 5 ∧ implicitStabilityFn (-1) (-1) 2 = 0 := by
  have h1 : implicitStabilityFn (-1) (-1) 1 = 4 / 5 := by
    rw [implicitStabilityFn_one]
    norm_num
  have h2 : implicitStabilityFn (-1) (-1) 2 = 0 := by
    rw [implicitStabilityFn_two (by norm_num), h1]
    norm_num
  exact ⟨h1, h2⟩

/-- Exact benchmark evaluation at `(z, w) = (-2, -4)`: `P_1 = 0` and `P_2 = -2/5`. -/
theorem implicitStabilityFn_neg_two_neg_four :
    implicitStabilityFn (-2) (-4) 1 = 0 ∧ implicitStabilityFn (-2) (-4) 2 = -(2 / 5) := by
  have h1 : implicitStabilityFn (-2) (-4) 1 = 0 := by
    rw [implicitStabilityFn_one]
    norm_num
  have h2 : implicitStabilityFn (-2) (-4) 2 = -(2 / 5) := by
    rw [implicitStabilityFn_two (by norm_num), h1]
    norm_num
  exact ⟨h1, h2⟩

end Papers.arxiv_2306_12600
