module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600, https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12600.ExplicitTriangleStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit h-Paths, Positive Stepsize Thresholds, and Numerical Examples (§3.2, §5)

Formalization of $h$-path stability thresholds and numerical examples 1–3 (Tables 1 and 2) from
Sections 3.2 and 5 of J. S. C. Prentice, *"Stability analysis of an implicit and explicit
numerical method for Volterra integro-differential equations with kernel $K(x, y(t), t)$"*
(`arXiv:2306.12600v2`), under standard Lean axioms.

## Main declarations

* **$h$-paths (§3.2)**: `hPath`, `hPathLocus`, `explicitThresholdStrict`,
  `explicitThresholdSchur`, `abs_explicitStabilityFn_hPath_lt_two`,
  `tendsto_explicitStabilityFn_hPath_zero`, `unbounded_explicitStabilityFn_hPath_of_gt`.
* **Numerical examples (§5)**: `example1Params`, `example2Params`, `example3Params`,
  `exampleStepsize`, `implicit_examples_unconditionally_stable`, `implicit_table1_nodes_stable`,
  `example1_explicit_stable`, `example2_explicit_stable`, `example3_explicit_stable`,
  `example3_explicit_triangle_stable`, `table2_sign_and_exponent_discrepancies`,
  `example3_table2_asymptotically_unstable`, `example3_table2_not_practicallyStable`.

## Source correspondence

* Section 3.2 (`Volterra_IDE_general.tex`): $h$-path parametrization and stepsize thresholds
  (`hPath`, `hPath_parabola`, `explicitThresholdStrict`, `explicitThresholdSchur`,
  `abs_explicitStabilityFn_hPath_lt_two`, `tendsto_explicitStabilityFn_hPath_zero`).
* Section 5 (`Volterra_IDE_general.tex`, Tables 1 and 2): Examples 1–3 parameters, unconditional
  implicit stability, explicit thresholds (`N ≥ 502`, `72`, `32502`, `65002`), and Table 2
  discrepancies (`example3_table2_not_practicallyStable`).

## Formalization Notes

* Section 5 (`Volterra_IDE_general.tex`, Tables 1 and 2): Table 2 Row 1 omits the minus sign on
  `w`; Row 2 omits both minus signs on `(z, w)`; Row 3 has a factor-of-10 exponent slip on `z`,
  omits the minus sign on `w`, and uses `N = 9501` (`h = 1 / 950`), violating `h < 1 / 3250`
  (`N ≥ 32502`) and exceeding `2` at `i = 112` (`example3_table2_not_practicallyStable`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12600

open Filter
open scoped Topology

/-! ### 1. h-Paths and Positive Stepsize Thresholds (§3.2) -/

section HPaths

/-- The `h`-path map `h ↦ (h * λ, h^2 * γ)` in the `(z, w)` stability plane. -/
def hPath (lam gam h : ℝ) : ℝ × ℝ := (h * lam, h ^ 2 * gam)

theorem hPath_def (lam gam h : ℝ) : hPath lam gam h = (h * lam, h ^ 2 * gam) := by rfl

@[simp, grind =]
theorem hPath_apply (lam gam h : ℝ) : hPath lam gam h = (h * lam, h ^ 2 * gam) := by rfl

/-- The `h`-path locus `{ (h * λ, h^2 * γ) | h ∈ [0, ∞) }`. -/
def hPathLocus (lam gam : ℝ) : Set (ℝ × ℝ) := hPath lam gam '' Set.Ici 0

/-- Membership characterization for `hPathLocus`. -/
theorem mem_hPathLocus_iff (lam gam : ℝ) (p : ℝ × ℝ) :
    p ∈ hPathLocus lam gam ↔ ∃ h ≥ 0, hPath lam gam h = p := by rfl

theorem hPath_zero (lam gam : ℝ) : hPath lam gam 0 = (0, 0) := by simp

theorem hPath_one (lam gam : ℝ) : hPath lam gam 1 = (lam, gam) := by simp

theorem zero_mem_hPathLocus (lam gam : ℝ) : (0, 0) ∈ hPathLocus lam gam :=
  ⟨0, Set.mem_Ici.mpr le_rfl, hPath_zero lam gam⟩

theorem self_mem_hPathLocus (lam gam : ℝ) : (lam, gam) ∈ hPathLocus lam gam :=
  ⟨1, zero_le_one, hPath_one lam gam⟩

/-- Every `h`-path terminates at the origin `(0, 0)` as `h → 0` (§3.2). -/
theorem tendsto_hPath_zero (lam gam : ℝ) : Tendsto (hPath lam gam) (𝓝 0) (𝓝 (0, 0)) := by
  have hc : Continuous (hPath lam gam) :=
    (continuous_id.mul continuous_const).prodMk ((continuous_id.pow 2).mul continuous_const)
  simpa only [hPath_zero] using hc.tendsto 0

/-- For `λ ≠ 0`, the `h`-path satisfies the parabolic relation `w = (γ / λ²) z²` (§3.2). -/
theorem hPath_parabola {lam : ℝ} (hlam : lam ≠ 0) (gam h : ℝ) :
    (hPath lam gam h).2 = (gam / lam ^ 2) * (hPath lam gam h).1 ^ 2 := by
  simp only [hPath_apply]; field_simp

/-- Explicit positive stepsize bound ensuring `hPath lam gam h ∈ explicitStableTriangle`. -/
def explicitThresholdStrict (lam gam : ℝ) : ℝ :=
  min (-2 / lam) (if gam = 0 then -2 / lam else lam / gam)

theorem explicitThresholdStrict_def (lam gam : ℝ) : explicitThresholdStrict lam gam =
    min (-2 / lam) (if gam = 0 then -2 / lam else lam / gam) := by rfl

/-- Explicit positive stepsize bound ensuring `hPath lam gam h ∈ explicitSchurCohnTriangle`. -/
def explicitThresholdSchur (lam gam : ℝ) : ℝ :=
  min (-2 / lam) (if gam = 0 then -2 / lam else 2 * lam / gam)

theorem explicitThresholdSchur_def (lam gam : ℝ) : explicitThresholdSchur lam gam =
    min (-2 / lam) (if gam = 0 then -2 / lam else 2 * lam / gam) := by rfl

theorem explicitThresholdStrict_pos {lam gam : ℝ} (hlam : lam < 0) (hgam : gam ≤ 0) :
    0 < explicitThresholdStrict lam gam := by
  dsimp [explicitThresholdStrict]
  have h1 : 0 < -2 / lam := div_pos_of_neg_of_neg (by norm_num) hlam
  split_ifs with h0
  · exact lt_min h1 h1
  · exact lt_min h1 (div_pos_of_neg_of_neg hlam (lt_of_le_of_ne hgam h0))

theorem explicitThresholdSchur_pos {lam gam : ℝ} (hlam : lam < 0) (hgam : gam ≤ 0) :
    0 < explicitThresholdSchur lam gam := by
  dsimp [explicitThresholdSchur]
  have h1 : 0 < -2 / lam := div_pos_of_neg_of_neg (by norm_num) hlam
  split_ifs with h0
  · exact lt_min h1 h1
  · exact lt_min h1 (div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne hgam h0))

private lemma hPath_cone_bounds {lam gam h k : ℝ} (hk : 0 < k) (hlam : lam < 0) (hgam : gam ≤ 0)
    (hh0 : 0 < h) (hh1 : h < min (-2 / lam) (if gam = 0 then -2 / lam else k * lam / gam)) :
    -2 < h * lam ∧ h * lam < 0 ∧ k * (h * lam) < h ^ 2 * gam ∧ h ^ 2 * gam ≤ 0 := by
  have hlt1 : h < -2 / lam := lt_of_lt_of_le hh1 (min_le_left _ _)
  have hlt2 : h < (if gam = 0 then -2 / lam else k * lam / gam) :=
    lt_of_lt_of_le hh1 (min_le_right _ _)
  have hz1 : -2 < h * lam := by
    have hmul := mul_lt_mul_of_neg_right hlt1 hlam; rwa [div_mul_cancel₀ _ hlam.ne] at hmul
  have hz2 : h * lam < 0 := mul_neg_of_pos_of_neg hh0 hlam
  have hw2 : h ^ 2 * gam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) hgam
  refine ⟨hz1, hz2, ?_, hw2⟩
  by_cases h0 : gam = 0
  · rw [h0, mul_zero]; exact mul_neg_of_pos_of_neg hk hz2
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h0] at hlt2
    have hmul : gam * h > gam * (k * lam / gam) :=
      mul_lt_mul_of_neg_left hlt2 (lt_of_le_of_ne hgam h0)
    rw [mul_div_cancel₀ _ h0] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hmul hh0; nlinarith

/-- For `lam < 0`, `gam ≤ 0`, and `0 < h < explicitThresholdStrict lam gam`, `hPath lam gam h`
lies inside `explicitStableTriangle`. -/
theorem hPath_mem_explicitStableTriangle {lam gam h : ℝ} (hlam : lam < 0) (hgam : gam ≤ 0)
    (hh0 : 0 < h) (hh1 : h < explicitThresholdStrict lam gam) :
    hPath lam gam h ∈ explicitStableTriangle := by
  have hh1' : h < min (-2 / lam) (if gam = 0 then -2 / lam else 1 * lam / gam) := by
    simpa [explicitThresholdStrict] using hh1
  obtain ⟨hz1, hz2, hw1, hw2⟩ := hPath_cone_bounds one_pos hlam hgam hh0 hh1'
  rw [explicitStableTriangle_def, hPath_apply]; exact ⟨hz1, hz2, by linarith, hw2⟩

/-- **Positive stepsize strict stability threshold theorem**. -/
theorem abs_explicitStabilityFn_hPath_lt_two {lam gam h : ℝ} (hlam : lam < 0) (hgam : gam ≤ 0)
    (hh0 : 0 < h) (hh1 : h < explicitThresholdStrict lam gam) {i : ℕ} (hi : 1 ≤ i) :
    |explicitStabilityFn (h * lam) (h ^ 2 * gam) i| < 2 := by
  have hmem := hPath_mem_explicitStableTriangle hlam hgam hh0 hh1
  rw [explicitStableTriangle_def, hPath_apply] at hmem
  exact abs_explicitStabilityFn_lt_two_of_triangle hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2 hi

/-- For `lam < 0`, `gam ≤ 0`, and `0 < h < explicitThresholdSchur lam gam`, `hPath lam gam h`
lies inside `explicitSchurCohnTriangle`. -/
theorem hPath_mem_explicitSchurCohnTriangle {lam gam h : ℝ} (hlam : lam < 0) (hgam : gam ≤ 0)
    (hh0 : 0 < h) (hh1 : h < explicitThresholdSchur lam gam) :
    hPath lam gam h ∈ explicitSchurCohnTriangle := by
  obtain ⟨hz1, hz2, hw1, hw2⟩ := hPath_cone_bounds two_pos hlam hgam hh0 hh1
  rw [explicitSchurCohnTriangle_def, hPath_apply]; exact ⟨hz1, hz2, hw1, hw2⟩

/-- For `lam < 0`, `gam < 0`, and `h ∈ Set.Ioo 0 (explicitThresholdSchur lam gam)`, the explicit
stability sequence converges to `0` as `i → ∞`. -/
theorem tendsto_explicitStabilityFn_hPath_zero {lam gam h : ℝ} (hlam : lam < 0) (hgam : gam < 0)
    (hh0 : 0 < h) (hh1 : h < explicitThresholdSchur lam gam) :
    Tendsto (explicitStabilityFn (h * lam) (h ^ 2 * gam)) atTop (𝓝 0) := by
  have hmem := hPath_mem_explicitSchurCohnTriangle hlam hgam.le hh0 hh1
  rw [explicitSchurCohnTriangle_def, hPath_apply] at hmem
  exact tendsto_explicitStabilityFn_zero_of_schurCohn hmem.1 hmem.2.1 hmem.2.2.1
    (mul_neg_of_pos_of_neg (sq_pos_of_pos hh0) hgam)

/-- **Instability beyond `2 * lam / gam` (`h`-path D threshold)**. -/
theorem unbounded_explicitStabilityFn_hPath_of_gt {lam gam h : ℝ} (hlam : lam < 0) (hgam : gam < 0)
    (hh : 2 * lam / gam < h)
    (hcurve : (h * lam) ^ 2 + (4 + h * lam) * (h ^ 2 * gam) ≠ 0) :
    Tendsto (fun k : ℕ ↦ max |explicitStabilityFn (h * lam) (h ^ 2 * gam) k|
      |explicitStabilityFn (h * lam) (h ^ 2 * gam) (k + 1)|) atTop atTop := by
  have hh_pos : 0 < h := lt_trans (div_pos_of_neg_of_neg (by linarith) hgam) hh
  have hmul : gam * h < gam * (2 * lam / gam) := mul_lt_mul_of_neg_left hh hgam
  rw [mul_div_cancel₀ _ hgam.ne] at hmul
  exact unbounded_explicitStabilityFn_of_offCurve hcurve (Or.inr (by nlinarith))

end HPaths

/-! ### 2. Numerical Examples 1–3 and Table 2 Analysis (§5) -/

section Section5Examples

/-- Test-equation parameters `(λ, γ) = (-100, -0.1)` for Example 1 (Tables 1 and 2). -/
def example1Params : ℝ × ℝ := (-100, -(1 / 10))

theorem example1Params_def : example1Params = (-100, -(1 / 10)) := by rfl

/-- Test-equation parameters `(λ, γ) = (-14, -15)` for Example 2 (Tables 1 and 2). -/
def example2Params : ℝ × ℝ := (-14, -15)

theorem example2Params_def : example2Params = (-14, -15) := by rfl

/-- Test-equation parameters `(λ, γ) = (-0.1, -650)` for Example 3 (Tables 1 and 2). -/
def example3Params : ℝ × ℝ := (-(1 / 10), -650)

theorem example3Params_def : example3Params = (-(1 / 10), -650) := by rfl

/-- Grid stepsize `h = 10 / (N - 1)` on `[0, 10]` for `N` equispaced nodes (§5). -/
def exampleStepsize (N : ℕ) : ℝ := 10 / ((N : ℝ) - 1)

theorem exampleStepsize_def (N : ℕ) : exampleStepsize N = 10 / ((N : ℝ) - 1) := by rfl

theorem exampleStepsize_pos {N : ℕ} (hN : 2 ≤ N) : 0 < exampleStepsize N := by
  dsimp [exampleStepsize]; have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos (by norm_num) (by linarith)

private lemma exampleStepsize_lt {N M : ℕ} {b : ℝ} (hM : 1 ≤ M) (hN : M + 2 ≤ N)
    (hb : 10 / (M : ℝ) ≤ b) : exampleStepsize N < b := by
  have hM' : (M : ℝ) < (N : ℝ) - 1 := by
    have h1 : ((M + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at h1; linarith
  exact (div_lt_div_of_pos_left (by norm_num) (Nat.cast_pos.mpr hM) hM').trans_le hb

/-- **Unconditional implicit stability on Examples 1–3 (§5, Table 1)**. -/
theorem implicit_examples_unconditionally_stable {lam gam : ℝ}
    (hp : (lam, gam) = example1Params ∨ (lam, gam) = example2Params ∨ (lam, gam) = example3Params)
    {N : ℕ} (hN : 2 ≤ N) :
    let h := exampleStepsize N
    (∀ i ≥ 1, |implicitStabilityFn (h * lam) (h ^ 2 * gam) i| < 2) ∧
      Tendsto (implicitStabilityFn (h * lam) (h ^ 2 * gam)) atTop (𝓝 0) := by
  have hneg : lam < 0 ∧ gam < 0 := by
    rcases hp with h | h | h <;> simp only [example1Params, example2Params, example3Params,
      Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;> constructor <;> norm_num
  intro h; have hh : 0 < h := exampleStepsize_pos hN
  have hz : h * lam ≤ 0 := (mul_neg_of_pos_of_neg hh hneg.1).le
  have hw : h ^ 2 * gam < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hh) hneg.2
  exact ⟨fun i hi ↦ abs_implicitStabilityFn_lt_two hz hw.le (Or.inr hw) hi,
    tendsto_implicitStabilityFn_zero hz hw⟩

/-- Table 1 node counts (`1158, 36606`, `207, 6519`, `10044, 317613`) all give strictly stable
implicit trajectories. -/
theorem implicit_table1_nodes_stable :
    ∀ p ∈ [example1Params, example2Params, example3Params],
      ∀ N ∈ [1158, 36606, 207, 6519, 10044, 317613],
        ∀ i ≥ 1, |implicitStabilityFn (exampleStepsize N * p.1)
          (exampleStepsize N ^ 2 * p.2) i| < 2 := by
  intro p hp N hN i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hN
  have hp' : p = example1Params ∨ p = example2Params ∨ p = example3Params := by
    rcases hp with rfl | rfl | rfl <;> simp
  have hN2 : 2 ≤ N := by rcases hN with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact (implicit_examples_unconditionally_stable hp' hN2).1 i hi

private lemma example_thr_eq_strict {lam gam val : ℝ} (hgam : gam ≠ 0)
    (hmin : min (-2 / lam) (lam / gam) = val) : explicitThresholdStrict lam gam = val := by
  dsimp [explicitThresholdStrict]; rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hgam)]

/-- **Example 1 explicit stability (`N ≥ 502`, including Table 2's `N = 505`)**. -/
theorem example1_explicit_stable {N : ℕ} (hN : 502 ≤ N) :
    let h := exampleStepsize N
    hPath example1Params.1 example1Params.2 h ∈ explicitStableTriangle ∧
      (∀ i ≥ 1, |explicitStabilityFn (h * example1Params.1)
        (h ^ 2 * example1Params.2) i| < 2) := by
  intro h; have hh_pos : 0 < h := exampleStepsize_pos (by omega)
  have hh_lt : h < explicitThresholdStrict example1Params.1 example1Params.2 := by
    rw [example_thr_eq_strict (val := 1 / 50) (by norm_num [example1Params])
      (by norm_num [example1Params])]
    exact exampleStepsize_lt (M := 500) (by norm_num) hN (by norm_num)
  exact ⟨hPath_mem_explicitStableTriangle (by norm_num [example1Params])
      (by norm_num [example1Params]) hh_pos hh_lt,
    fun i hi ↦ abs_explicitStabilityFn_hPath_lt_two (by norm_num [example1Params])
      (by norm_num [example1Params]) hh_pos hh_lt hi⟩

/-- For Example 1 with `N = 500`, `z = h * (-100) < -2`, outside `explicitStabilityRegion`. -/
theorem example1_N_500_unstable :
    let h := exampleStepsize 500
    h * example1Params.1 < -2 ∧
      hPath example1Params.1 example1Params.2 h ∉ explicitStabilityRegion := by
  intro h
  have hz : h * example1Params.1 = -(1000 / 499) := by
    dsimp [h, exampleStepsize, example1Params]; norm_num
  have hw : h ^ 2 * example1Params.2 = -(10 / 249001) := by
    dsimp [h, exampleStepsize, example1Params]; norm_num
  have hdom : h * example1Params.1 < -2 := by rw [hz]; norm_num
  have hcurve : (h * example1Params.1) ^ 2 +
      (4 + h * example1Params.1) * (h ^ 2 * example1Params.2) ≠ 0 := by rw [hz, hw]; norm_num
  exact ⟨hdom, not_mem_explicitStabilityRegion_of_offCurve hcurve (Or.inl hdom)⟩

/-- **Example 2 explicit stability (`N ≥ 72`, including Table 2's `N = 72`)**. -/
theorem example2_explicit_stable {N : ℕ} (hN : 72 ≤ N) :
    let h := exampleStepsize N
    hPath example2Params.1 example2Params.2 h ∈ explicitStableTriangle ∧
      (∀ i ≥ 1, |explicitStabilityFn (h * example2Params.1)
        (h ^ 2 * example2Params.2) i| < 2) := by
  intro h; have hh_pos : 0 < h := exampleStepsize_pos (by omega)
  have hh_lt : h < explicitThresholdStrict example2Params.1 example2Params.2 := by
    rw [example_thr_eq_strict (val := 1 / 7) (by norm_num [example2Params])
      (by norm_num [example2Params])]
    exact exampleStepsize_lt (M := 70) (by norm_num) hN (by norm_num)
  exact ⟨hPath_mem_explicitStableTriangle (by norm_num [example2Params])
      (by norm_num [example2Params]) hh_pos hh_lt,
    fun i hi ↦ abs_explicitStabilityFn_hPath_lt_two (by norm_num [example2Params])
      (by norm_num [example2Params]) hh_pos hh_lt hi⟩

/-- For Example 2 with `N = 70`, `z = h * (-14) = -140 / 69 < -2`, outside
`explicitStabilityRegion`. -/
theorem example2_N_70_unstable :
    let h := exampleStepsize 70
    h * example2Params.1 < -2 ∧
      hPath example2Params.1 example2Params.2 h ∉ explicitStabilityRegion := by
  intro h
  have hz : h * example2Params.1 = -(140 / 69) := by
    dsimp [h, exampleStepsize, example2Params]; norm_num
  have hw : h ^ 2 * example2Params.2 = -(500 / 1587) := by
    dsimp [h, exampleStepsize, example2Params]; norm_num
  have hdom : h * example2Params.1 < -2 := by rw [hz]; norm_num
  have hcurve : (h * example2Params.1) ^ 2 +
      (4 + h * example2Params.1) * (h ^ 2 * example2Params.2) ≠ 0 := by rw [hz, hw]; norm_num
  exact ⟨hdom, not_mem_explicitStabilityRegion_of_offCurve hcurve (Or.inl hdom)⟩

/-- **Example 3 explicit Schur–Cohn asymptotic stability (`N ≥ 32502`)**. -/
theorem example3_explicit_stable {N : ℕ} (hN : 32502 ≤ N) :
    let h := exampleStepsize N
    hPath example3Params.1 example3Params.2 h ∈ explicitSchurCohnTriangle ∧
      Tendsto (explicitStabilityFn (h * example3Params.1) (h ^ 2 * example3Params.2))
        atTop (𝓝 0) := by
  intro h; have hh_pos : 0 < h := exampleStepsize_pos (by omega)
  have hh_lt : h < explicitThresholdSchur example3Params.1 example3Params.2 := by
    have hthr : explicitThresholdSchur example3Params.1 example3Params.2 = 1 / 3250 := by
      dsimp [explicitThresholdSchur, example3Params]
      rw [ite_eq_right_iff.mpr (by norm_num)]; norm_num
    rw [hthr]; exact exampleStepsize_lt (M := 32500) (by norm_num) hN (by norm_num)
  exact ⟨hPath_mem_explicitSchurCohnTriangle (by norm_num [example3Params])
      (by norm_num [example3Params]) hh_pos hh_lt,
    tendsto_explicitStabilityFn_hPath_zero (by norm_num [example3Params])
      (by norm_num [example3Params]) hh_pos hh_lt⟩

/-- **Example 3 explicit uniform triangle stability (`N ≥ 65002`)**. -/
theorem example3_explicit_triangle_stable {N : ℕ} (hN : 65002 ≤ N) :
    let h := exampleStepsize N
    hPath example3Params.1 example3Params.2 h ∈ explicitStableTriangle ∧
      (∀ i ≥ 1, |explicitStabilityFn (h * example3Params.1)
        (h ^ 2 * example3Params.2) i| < 2) := by
  intro h; have hh_pos : 0 < h := exampleStepsize_pos (by omega)
  have hh_lt : h < explicitThresholdStrict example3Params.1 example3Params.2 := by
    rw [example_thr_eq_strict (val := 1 / 6500) (by norm_num [example3Params])
      (by norm_num [example3Params])]
    exact exampleStepsize_lt (M := 65000) (by norm_num) hN (by norm_num)
  exact ⟨hPath_mem_explicitStableTriangle (by norm_num [example3Params])
      (by norm_num [example3Params]) hh_pos hh_lt,
    fun i hi ↦ abs_explicitStabilityFn_hPath_lt_two (by norm_num [example3Params])
      (by norm_num [example3Params]) hh_pos hh_lt hi⟩

/-- **Table 2 sign and exponent discrepancies (Rows 1–3)**. -/
theorem table2_sign_and_exponent_discrepancies :
    ((exampleStepsize 505) ^ 2 * example1Params.2 < 0 ∧
      ((198 / 10000 : ℝ) ^ 2 * example1Params.2 < 0)) ∧
    ((exampleStepsize 72 * example2Params.1 < 0 ∧
      (exampleStepsize 72) ^ 2 * example2Params.2 < 0) ∧
      ((1408 / 10000 : ℝ) * example2Params.1 < 0 ∧
      (1408 / 10000 : ℝ) ^ 2 * example2Params.2 < 0) ∧
      2 < |explicitStabilityFn (197 / 100) (3 / 10) 1|) ∧
    ((11 / 10000 : ℝ) * example3Params.1 = -(11 / 100000) ∧
      (11 / 10000 : ℝ) * example3Params.1 ≠ -(11 / 1000000) ∧
      (11 / 10000 : ℝ) ^ 2 * example3Params.2 = -(7865 / 10000000) ∧
      (11 / 10000 : ℝ) ^ 2 * example3Params.2 < 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [exampleStepsize, example1Params, example2Params, example3Params,
      explicitStabilityFn_one] <;> norm_num

private def mMul2 (A B : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
    A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def mApp2 (A : ℤ × ℤ × ℤ × ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A.1 * v.1 + A.2.1 * v.2, A.2.2.1 * v.1 + A.2.2.2 * v.2)

private lemma mApp2_mMul2 (A B : ℤ × ℤ × ℤ × ℤ) (v : ℤ × ℤ) :
    mApp2 (mMul2 A B) v = mApp2 A (mApp2 B v) := by simp only [mApp2, mMul2]; ext <;> ring

private def ex3StepMat : ℤ × ℤ × ℤ × ℤ := (0, 1, -32588553000, 360916)

private def ex3MatPow : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 1)
  | k + 1 => mMul2 ex3StepMat (ex3MatPow k)

private def ex3Mat2 := mMul2 ex3StepMat ex3StepMat
private def ex3Mat4 := mMul2 ex3Mat2 ex3Mat2
private def ex3Mat7 := mMul2 ex3Mat4 (mMul2 ex3Mat2 ex3StepMat)
private def ex3Mat14 := mMul2 ex3Mat7 ex3Mat7
private def ex3Mat28 := mMul2 ex3Mat14 ex3Mat14
private def ex3Mat56 := mMul2 ex3Mat28 ex3Mat28
private def ex3Mat112 := mMul2 ex3Mat56 ex3Mat56

private lemma ex3Mat112_eq : ex3Mat112 = ex3MatPow 112 := by
  have h1 : ∀ A B C : ℤ × ℤ × ℤ × ℤ, mMul2 (mMul2 A B) C = mMul2 A (mMul2 B C) := by
    intro A B C; simp only [mMul2, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  have hpow : ∀ m n : ℕ, mMul2 (ex3MatPow m) (ex3MatPow n) = ex3MatPow (m + n) := by
    intro m n; induction m with
    | zero => simp [ex3MatPow, mMul2]
    | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega, ex3MatPow, ex3MatPow, h1, ih]
  have hm1 : ex3StepMat = ex3MatPow 1 := by simp [ex3MatPow, mMul2]
  rw [ex3Mat112, ex3Mat56, ex3Mat28, ex3Mat14, ex3Mat7, ex3Mat4, ex3Mat2, hm1]; simp only [hpow]

private lemma ex3MatPow_eq (k : ℕ) :
    let v := mApp2 (ex3MatPow k) (2, 360981)
    (v.1 : ℝ) = (180500 : ℝ) ^ k * explicitStabilityFn (-(1 / 9500)) (-(13 / 18050)) k ∧
    (v.2 : ℝ) = (180500 : ℝ) ^ (k + 1) *
      explicitStabilityFn (-(1 / 9500)) (-(13 / 18050)) (k + 1) := by
  induction k with
  | zero => simp only [ex3MatPow, mApp2, one_mul, zero_mul, add_zero, zero_add, pow_zero, pow_one,
              explicitStabilityFn_zero]; rw [explicitStabilityFn_one]; norm_num
  | succ k ih =>
      dsimp only [ex3MatPow]; rw [mApp2_mMul2]
      refine ⟨by simpa [mApp2, ex3StepMat] using ih.2, ?_⟩
      change ((ex3StepMat.2.2.1 * (mApp2 (ex3MatPow k) (2, 360981)).1 +
        ex3StepMat.2.2.2 * (mApp2 (ex3MatPow k) (2, 360981)).2 : ℤ) : ℝ) = _
      push_cast; rw [ih.1, ih.2, explicitStabilityFn_recurrence]; dsimp [ex3StepMat]; ring

private lemma ex3Mat112_gt : 2 * (180500 : ℤ) ^ 112 < |(mApp2 ex3Mat112 (2, 360981)).1| := by
  decide

/-- **Table 2 Row 3 asymptotic instability (`N = 9501`)**: `h_s = 1 / 950 > 2 * λ / γ = 1 / 3250`,
so `hPath` diverges without bound and lies outside `explicitStabilityRegion`. -/
theorem example3_table2_asymptotically_unstable :
    let h := exampleStepsize 9501
    2 * example3Params.1 / example3Params.2 < h ∧
      Tendsto (fun k : ℕ ↦ max |explicitStabilityFn (h * example3Params.1)
        (h ^ 2 * example3Params.2) k| |explicitStabilityFn (h * example3Params.1)
        (h ^ 2 * example3Params.2) (k + 1)|) atTop atTop ∧
      hPath example3Params.1 example3Params.2 h ∉ explicitStabilityRegion := by
  intro h; have hh_eq : h = 1 / 950 := by dsimp [h, exampleStepsize]; norm_num
  have hz_eq : h * example3Params.1 = -(1 / 9500) := by
    rw [hh_eq]; dsimp [example3Params]; norm_num
  have hw_eq : h ^ 2 * example3Params.2 = -(13 / 18050) := by
    rw [hh_eq]; dsimp [example3Params]; norm_num
  have hgt : 2 * example3Params.1 / example3Params.2 < h := by
    rw [hh_eq]; dsimp [example3Params]; norm_num
  have hcurve : (h * example3Params.1) ^ 2 +
      (4 + h * example3Params.1) * (h ^ 2 * example3Params.2) ≠ 0 := by rw [hz_eq, hw_eq]; norm_num
  have hw_lt : h ^ 2 * example3Params.2 < 2 * (h * example3Params.1) := by
    rw [hz_eq, hw_eq]; norm_num
  exact ⟨hgt, unbounded_explicitStabilityFn_hPath_of_gt (by norm_num [example3Params])
      (by norm_num [example3Params]) hgt hcurve,
    not_mem_explicitStabilityRegion_of_offCurve hcurve (Or.inr hw_lt)⟩

/-- **Table 2 Row 3 finite-horizon exceedance**: at `N = 9501` (`h_s = 1 / 950`), `|P_{112}| > 2`,
so the explicit trajectory is not practically stable on `[1, 9501]`. -/
theorem example3_table2_not_practicallyStable :
    let h := exampleStepsize 9501
    2 < |explicitStabilityFn (h * example3Params.1) (h ^ 2 * example3Params.2) 112| ∧
      ¬ IsPracticallyStableExplicit 9501 (hPath example3Params.1 example3Params.2 h) := by
  intro h; have hh_eq : h = 1 / 950 := by dsimp [h, exampleStepsize]; norm_num
  have hz_eq : h * example3Params.1 = -(1 / 9500) := by
    rw [hh_eq]; dsimp [example3Params]; norm_num
  have hw_eq : h ^ 2 * example3Params.2 = -(13 / 18050) := by
    rw [hh_eq]; dsimp [example3Params]; norm_num
  have hgt : 2 < |explicitStabilityFn (h * example3Params.1) (h ^ 2 * example3Params.2) 112| := by
    rw [hz_eq, hw_eq]
    have hZ : (2 * (180500 : ℝ) ^ 112) < |((mApp2 ex3Mat112 (2, 360981)).1 : ℝ)| := by
      exact_mod_cast ex3Mat112_gt
    rw [ex3Mat112_eq, (ex3MatPow_eq 112).1, abs_mul, abs_of_pos (by positivity)] at hZ
    have hpos : (0 : ℝ) < (180500 : ℝ) ^ 112 := by positivity
    nlinarith
  refine ⟨hgt, ?_⟩; rw [isPracticallyStableExplicit_iff_not_exists_gt_two, not_not]
  exact ⟨112, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by simpa [hPath_apply] using hgt⟩

end Section5Examples

end Papers.arxiv_2306_12600
