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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Disc Separation and Meromorphic Series Patching

This module formalizes the disc separation condition, infinite-series patching of decaying
rational model tuples on `ℂ`, meromorphicity of the patched coordinate functions, and the
uniform error bounds outside and inside the model discs from Section 3.2 and Section 3.3 of
Chen–Huynh–Xie (`arXiv:2304.04929`).

Under standard Lean axioms, we establish:
- the model decay estimate on `{z : ℂ | modelRadius δ C k ≤ ‖z‖}`,
- strict monotonicity, coercivity, pairwise closed-disc disjointness, and inter-disc distance
  estimates under `IsWellSeparatedCenters`,
- locally uniform holomorphic convergence of series tails `patchedTail`, yielding global
  summability, meromorphicity of `patchedCoord`, and pole confinement to the open model discs,
- the uniform bound `‖patchedCoord g a j z‖ < 1` outside the union of open model discs and the
  closed-disc error bound `‖patchedError g a k j z‖ < (1 / 2) ^ k`,
- the small-disc origin estimate `‖patchedCoord g a j z‖ ≤ ε₀` on `closedBall 0 (r₀ + 1)`.

## Main declarations

* `Papers.arxiv_2304_04929.IsModelDecayBound`: decay, meromorphicity, and exterior analyticity
  conditions for a sequence of `n`-tuples of model functions `g : ℕ → Fin n → ℂ → ℂ`.
* `Papers.arxiv_2304_04929.modelRadius`: model disc radius
  `R_k = δ_k + 2 ^ (k + 1) * C_k` (`0`-indexed `k` corresponding to `k_paper = k + 1`).
* `Papers.arxiv_2304_04929.IsWellSeparatedCenters`: fast-growing center separation condition
  on `(R : ℕ → ℝ)` and `(a : ℕ → ℂ)`.
* `Papers.arxiv_2304_04929.patchedCoord`: infinite series `h_j(z) = ∑' k, g k j (z - a k)`.
* `Papers.arxiv_2304_04929.patchedError`: punctured sum
  `ε_j^{[k]}(z) = ∑' ℓ, if ℓ = k then 0 else g ℓ j (z - a ℓ)`.
* `Papers.arxiv_2304_04929.patchedTail`: shifted tail series
  `∑' ℓ, g (K + ℓ) j (z - a (K + ℓ))`.
* `Papers.arxiv_2304_04929.norm_patchedCoord_lt_one_outside`: first estimate of Lemma 3.1.
* `Papers.arxiv_2304_04929.norm_patchedError_lt_on_closedBall`: second estimate of Lemma 3.1.
* `Papers.arxiv_2304_04929.meromorphic_patchedCoord`: global meromorphicity of `patchedCoord`.
* `Papers.arxiv_2304_04929.norm_patchedCoord_le_of_origin_sep`: origin-disc bound from the
  proof of Lemma 3.5.

## Source correspondence

* `\eqref{ineq 1}` (`universal-mero.tex`, lines 244–249):
  `modelRadius`, `analyticAt_model_of_radius_le`, `norm_model_lt_ratio_of_radius_le`,
  `norm_model_lt_of_radius_le`.
* `\eqref{condition-sep}` (`universal-mero.tex`, line 254): `IsWellSeparatedCenters`.
* `\label{lem-sep}` (`universal-mero.tex`, Lemma 3.1, lines 252–277):
  `norm_patchedCoord_lt_one_outside`, `norm_patchedError_lt_on_closedBall`.
* Meromorphicity and pole localization (`universal-mero.tex`, line 279):
  `analyticOnNhd_patchedTail_closedBall`, `exists_analytic_tail_on_closedBall`,
  `meromorphic_patchedCoord`, `analyticAt_patchedCoord_outside`.
* `\eqref{condition-growth-3}` and origin estimate in `\label{dirty lemma}`
  (`universal-mero.tex`, Lemma 3.5, lines 439–457):
  `norm_patchedCoord_le_of_origin_sep`, `analyticAt_patchedCoord_of_origin_sep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04929

/-! ### Model decay bounds and model disc radii -/

/-- Decay, meromorphicity, and exterior analyticity conditions for a sequence of `n`-tuples of
model functions `g : ℕ → Fin n → ℂ → ℂ`. -/
structure IsModelDecayBound {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (δ C : ℕ → ℝ) : Prop where
  /-- Positivity of the exterior analyticity radii `δ k`. -/
  delta_pos : ∀ k, 0 < δ k
  /-- Positivity of the decay constants `C k`. -/
  C_pos : ∀ k, 0 < C k
  /-- Global meromorphicity of each model coordinate `g k j`. -/
  meromorphic : ∀ k j, Meromorphic (g k j)
  /-- Analyticity of `g k j` outside the closed disc of radius `δ k`. -/
  analytic_outside : ∀ k j z, δ k < ‖z‖ → AnalyticAt ℂ (g k j) z
  /-- `O(1 / ‖z‖)` decay bound of `g k j` outside the closed disc of radius `δ k`. -/
  norm_lt_div : ∀ k j z, δ k < ‖z‖ → ‖g k j z‖ < C k / ‖z‖

/-- Model disc radius `R_k = δ_k + 2 ^ (k + 1) * C_k` (`0`-indexed `k` corresponding to
`1`-indexed `k + 1`). -/
noncomputable def modelRadius (δ C : ℕ → ℝ) (k : ℕ) : ℝ :=
  δ k + (2 : ℝ) ^ (k + 1) * C k

/-- Unfolding lemma for `modelRadius`. -/
theorem modelRadius_def (δ C : ℕ → ℝ) (k : ℕ) :
    modelRadius δ C k = δ k + (2 : ℝ) ^ (k + 1) * C k := by
  rfl

/-- `modelRadius δ C k` is strictly positive when `0 < δ k` and `0 < C k`. -/
theorem modelRadius_pos {δ C : ℕ → ℝ} {k : ℕ} (hδ : 0 < δ k) (hC : 0 < C k) :
    0 < modelRadius δ C k := by
  rw [modelRadius_def]
  positivity

/-- The exterior analyticity radius `δ k` is strictly smaller than `modelRadius δ C k`. -/
theorem delta_lt_modelRadius {δ C : ℕ → ℝ} {k : ℕ} (hC : 0 < C k) :
    δ k < modelRadius δ C k := by
  rw [modelRadius_def]
  linarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)) hC]

/-- The scaled decay constant `2 ^ (k + 1) * C k` is strictly less than `modelRadius δ C k`. -/
theorem two_pow_mul_C_lt_modelRadius {δ C : ℕ → ℝ} {k : ℕ} (hδ : 0 < δ k) :
    (2 : ℝ) ^ (k + 1) * C k < modelRadius δ C k := by
  rw [modelRadius_def]
  linarith

/-- Each model function `g k j` is analytic at every `z` with `modelRadius δ C k ≤ ‖z‖`. -/
theorem analyticAt_model_of_radius_le {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    (hg : IsModelDecayBound g δ C) {k : ℕ} {j : Fin n} {z : ℂ}
    (hz : modelRadius δ C k ≤ ‖z‖) : AnalyticAt ℂ (g k j) z :=
  hg.analytic_outside k j z ((delta_lt_modelRadius (hg.C_pos k)).trans_le hz)

/-- Outside the open model disc of radius `R_k = modelRadius δ C k`, the model function satisfies
`‖g k j z‖ < (1 / 2) ^ (k + 1) * (R_k / ‖z‖)`. -/
theorem norm_model_lt_ratio_of_radius_le {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    (hg : IsModelDecayBound g δ C) {k : ℕ} {j : Fin n} {z : ℂ}
    (hz : modelRadius δ C k ≤ ‖z‖) :
    ‖g k j z‖ < (1 / 2 : ℝ) ^ (k + 1) * (modelRadius δ C k / ‖z‖) := by
  have hδz : δ k < ‖z‖ := (delta_lt_modelRadius (hg.C_pos k)).trans_le hz
  have hz_pos : 0 < ‖z‖ := (hg.delta_pos k).trans hδz
  have hlt := hg.norm_lt_div k j z hδz
  have hC : C k < (1 / 2 : ℝ) ^ (k + 1) * modelRadius δ C k := by
    have hmul := two_pow_mul_C_lt_modelRadius (C := C) (hg.delta_pos k)
    calc C k = (1 / 2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * C k) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ < (1 / 2 : ℝ) ^ (k + 1) * modelRadius δ C k :=
          mul_lt_mul_of_pos_left hmul (by positivity)
  calc ‖g k j z‖ < C k / ‖z‖ := hlt
    _ < ((1 / 2 : ℝ) ^ (k + 1) * modelRadius δ C k) / ‖z‖ := div_lt_div_of_pos_right hC hz_pos
    _ = (1 / 2 : ℝ) ^ (k + 1) * (modelRadius δ C k / ‖z‖) := mul_div_assoc _ _ _

/-- Outside the open model disc of radius `modelRadius δ C k`, `‖g k j z‖ < (1 / 2) ^ (k + 1)`. -/
theorem norm_model_lt_of_radius_le {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    (hg : IsModelDecayBound g δ C) {k : ℕ} {j : Fin n} {z : ℂ}
    (hz : modelRadius δ C k ≤ ‖z‖) :
    ‖g k j z‖ < (1 / 2 : ℝ) ^ (k + 1) := by
  have hR_pos : 0 < modelRadius δ C k := modelRadius_pos (hg.delta_pos k) (hg.C_pos k)
  have hz_pos : 0 < ‖z‖ := hR_pos.trans_le hz
  have hratio : modelRadius δ C k / ‖z‖ ≤ 1 := (div_le_one hz_pos).mpr hz
  calc ‖g k j z‖ < (1 / 2 : ℝ) ^ (k + 1) * (modelRadius δ C k / ‖z‖) :=
        norm_model_lt_ratio_of_radius_le hg hz
    _ ≤ (1 / 2 : ℝ) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (1 / 2 : ℝ) ^ (k + 1) := mul_one _

/-! ### Center separation and geometric disc bounds -/

/-- Fast-growing center-separation condition on disc radii `R : ℕ → ℝ` and centers
`a : ℕ → ℂ`. -/
structure IsWellSeparatedCenters (R : ℕ → ℝ) (a : ℕ → ℂ) : Prop where
  /-- Positivity of the disc radii `R k`. -/
  radius_pos : ∀ k, 0 < R k
  /-- Lower bound on the inter-disc radial gap in terms of earlier radii. -/
  center_sep : ∀ k : ℕ, 1 ≤ k →
    ‖a k‖ - ‖a (k - 1)‖ - R k - R (k - 1) >
      (∑ i ∈ Finset.range k, R i) * (k : ℝ) * (2 : ℝ) ^ (k + 1)

private lemma norm_add_radius_lt_norm_sub_radius_succ {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) (k : ℕ) :
    ‖a k‖ + R k < ‖a (k + 1)‖ - R (k + 1) := by
  have hsep := ha.center_sep (k + 1) (Nat.succ_pos k)
  simp only [Nat.add_sub_cancel] at hsep
  have hsum_pos : 0 < ∑ i ∈ Finset.range (k + 1), R i :=
    Finset.sum_pos (fun i _ ↦ ha.radius_pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hrhs_pos : 0 < (∑ i ∈ Finset.range (k + 1), R i) * ((k + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (k + 1 + 1) := by
    positivity
  linarith

/-- Under `IsWellSeparatedCenters`, the inner radii `‖a k‖ - R k` are strictly increasing. -/
theorem norm_center_sub_radius_strictMono {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) : StrictMono (fun k ↦ ‖a k‖ - R k) := by
  refine strictMono_nat_of_lt_succ (fun k ↦ ?_)
  have hlt := norm_add_radius_lt_norm_sub_radius_succ ha k
  linarith [ha.radius_pos k]

/-- Under `IsWellSeparatedCenters`, the center norms `‖a k‖` are strictly increasing. -/
theorem norm_center_strictMono {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) : StrictMono (fun k ↦ ‖a k‖) := by
  refine strictMono_nat_of_lt_succ (fun k ↦ ?_)
  have hlt := norm_add_radius_lt_norm_sub_radius_succ ha k
  linarith [ha.radius_pos k, ha.radius_pos (k + 1)]

private lemma norm_add_radius_lt_norm_sub_radius_of_lt {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) {ℓ k : ℕ} (hℓk : ℓ < k) :
    ‖a ℓ‖ + R ℓ < ‖a k‖ - R k := by
  have hsucc := norm_add_radius_lt_norm_sub_radius_succ ha ℓ
  have hmono := (norm_center_sub_radius_strictMono ha).monotone (Nat.succ_le_of_lt hℓk)
  exact hsucc.trans_le hmono

/-- Under `IsWellSeparatedCenters`, the inner radii `‖a k‖ - R k` diverge to `+∞`. -/
theorem tendsto_norm_center_sub_radius_atTop {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) :
    Filter.Tendsto (fun k ↦ ‖a k‖ - R k) Filter.atTop Filter.atTop := by
  have hstep : ∀ k : ℕ, (‖a k‖ - R k) + 4 * R 0 ≤ ‖a (k + 1)‖ - R (k + 1) := by
    intro k
    have hsep := ha.center_sep (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hsep
    have hR0 : R 0 ≤ ∑ i ∈ Finset.range (k + 1), R i :=
      Finset.single_le_sum (fun i _ ↦ (ha.radius_pos i).le)
        (Finset.mem_range.mpr (Nat.succ_pos k))
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), R i :=
      Finset.sum_nonneg (fun i _ ↦ (ha.radius_pos i).le)
    have hmul1 : R 0 * 1 ≤ (∑ i ∈ Finset.range (k + 1), R i) * ((k + 1 : ℕ) : ℝ) :=
      mul_le_mul hR0 hk1 (by positivity) hsum_nonneg
    have hmul2 : R 0 * 1 * 4 ≤ (∑ i ∈ Finset.range (k + 1), R i) * ((k + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (k + 1 + 1) :=
      mul_le_mul hmul1 hpow (by positivity) (mul_nonneg hsum_nonneg (by positivity))
    linarith [ha.radius_pos k]
  have hlin : ∀ k : ℕ, (‖a 0‖ - R 0) + (k : ℝ) * (4 * R 0) ≤ ‖a k‖ - R k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hk := hstep k
        push_cast
        linarith
  have h4R0 : 0 < 4 * R 0 := by linarith [ha.radius_pos 0]
  have hmul : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * (4 * R 0)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h4R0
  have hbase : Filter.Tendsto (fun k : ℕ ↦ (‖a 0‖ - R 0) + (k : ℝ) * (4 * R 0))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hmul ⊢
    intro b
    obtain ⟨N, hN⟩ := hmul (b - (‖a 0‖ - R 0))
    exact ⟨N, fun k hk ↦ by linarith [hN k hk]⟩
  exact Filter.tendsto_atTop_mono hlin hbase

private lemma disjoint_closedBall_of_lt {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) {ℓ k : ℕ} (hℓk : ℓ < k) :
    Disjoint (Metric.closedBall (a k) (R k)) (Metric.closedBall (a ℓ) (R ℓ)) := by
  rw [Set.disjoint_left]
  intro z hzk hzℓ
  have hk_norm : ‖z - a k‖ ≤ R k := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzk
  have hℓ_norm : ‖z - a ℓ‖ ≤ R ℓ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzℓ
  have hlow : ‖a k‖ - R k ≤ ‖z‖ := by
    have htri : ‖a k‖ ≤ ‖a k - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (a k - z) z
    rw [norm_sub_rev] at htri
    linarith
  have hhigh : ‖z‖ ≤ ‖a ℓ‖ + R ℓ := by
    have htri : ‖z‖ ≤ ‖z - a ℓ‖ + ‖a ℓ‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - a ℓ) (a ℓ)
    linarith
  linarith [norm_add_radius_lt_norm_sub_radius_of_lt ha hℓk]

/-- Distinct closed model discs `closedBall (a k) (R k)` and `closedBall (a ℓ) (R ℓ)` are
pairwise disjoint under `IsWellSeparatedCenters`. -/
theorem disjoint_closedBall_of_ne {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) {k ℓ : ℕ} (hkℓ : k ≠ ℓ) :
    Disjoint (Metric.closedBall (a k) (R k)) (Metric.closedBall (a ℓ) (R ℓ)) := by
  rcases lt_or_gt_of_ne hkℓ with hlt | hgt
  · exact (disjoint_closedBall_of_lt ha hlt).symm
  · exact disjoint_closedBall_of_lt ha hgt

/-- For `ℓ < k` and `z ∈ closedBall (a k) (R k)`, the distance `‖z - a ℓ‖` strictly exceeds
`R ℓ * k * 2 ^ (k + 1)`. -/
theorem radius_mul_lt_norm_sub_of_lt {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) {ℓ k : ℕ} {z : ℂ} (hℓk : ℓ < k)
    (hz : z ∈ Metric.closedBall (a k) (R k)) :
    R ℓ * (k : ℝ) * (2 : ℝ) ^ (k + 1) < ‖z - a ℓ‖ := by
  have hsep := ha.center_sep k (by omega)
  have hsum : R ℓ ≤ ∑ i ∈ Finset.range k, R i :=
    Finset.single_le_sum (fun i _ ↦ (ha.radius_pos i).le) (Finset.mem_range.mpr hℓk)
  have hmul : R ℓ * (k : ℝ) * (2 : ℝ) ^ (k + 1) ≤
      (∑ i ∈ Finset.range k, R i) * (k : ℝ) * (2 : ℝ) ^ (k + 1) := by
    have hmul1 : R ℓ * (k : ℝ) ≤ (∑ i ∈ Finset.range k, R i) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    exact mul_le_mul_of_nonneg_right hmul1 (by positivity)
  have haℓ : ‖a ℓ‖ ≤ ‖a (k - 1)‖ :=
    (norm_center_strictMono ha).monotone (by omega)
  have hzk : ‖z - a k‖ ≤ R k := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hlow : ‖a k‖ - R k ≤ ‖z‖ := by
    have htri : ‖a k‖ ≤ ‖a k - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (a k - z) z
    rw [norm_sub_rev] at htri
    linarith
  have htri_ℓ : ‖z‖ ≤ ‖z - a ℓ‖ + ‖a ℓ‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - a ℓ) (a ℓ)
  have hRk1 : 0 < R (k - 1) := ha.radius_pos (k - 1)
  linarith

/-- For `k < ℓ` and `z ∈ closedBall (a k) (R k)`, the distance `‖z - a ℓ‖` strictly exceeds
`R ℓ`. -/
theorem radius_lt_norm_sub_of_gt {R : ℕ → ℝ} {a : ℕ → ℂ}
    (ha : IsWellSeparatedCenters R a) {k ℓ : ℕ} {z : ℂ} (hkℓ : k < ℓ)
    (hz : z ∈ Metric.closedBall (a k) (R k)) : R ℓ < ‖z - a ℓ‖ := by
  have hzk : ‖z - a k‖ ≤ R k := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hztri : ‖z‖ ≤ ‖z - a k‖ + ‖a k‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - a k) (a k)
  have hℓtri : ‖a ℓ‖ ≤ ‖a ℓ - z‖ + ‖z‖ := by
    simpa [sub_add_cancel] using norm_add_le (a ℓ - z) z
  rw [norm_sub_rev] at hℓtri
  linarith [norm_add_radius_lt_norm_sub_radius_of_lt ha hkℓ]

/-! ### Patched coordinate series, punctured error, and shifted tails -/

/-- Infinite patched coordinate series `h_j(z) = ∑' k, g k j (z - a k)`. -/
noncomputable def patchedCoord {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (j : Fin n)
    (z : ℂ) : ℂ :=
  ∑' k : ℕ, g k j (z - a k)

/-- Unapplied unfolding lemma for `patchedCoord`. -/
theorem patchedCoord_def {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (j : Fin n) :
    patchedCoord g a j = fun z ↦ ∑' k : ℕ, g k j (z - a k) := by
  rfl

/-- Evaluation lemma for `patchedCoord`. -/
theorem patchedCoord_apply {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (j : Fin n) (z : ℂ) :
    patchedCoord g a j z = ∑' k : ℕ, g k j (z - a k) := by
  rfl

/-- Punctured error series `ε_j^{[k]}(z) = ∑' ℓ, if ℓ = k then 0 else g ℓ j (z - a ℓ)`. -/
noncomputable def patchedError {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (k : ℕ)
    (j : Fin n) (z : ℂ) : ℂ :=
  ∑' ℓ : ℕ, if ℓ = k then 0 else g ℓ j (z - a ℓ)

/-- Unapplied unfolding lemma for `patchedError`. -/
theorem patchedError_def {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (k : ℕ) (j : Fin n) :
    patchedError g a k j = fun z ↦ ∑' ℓ : ℕ, if ℓ = k then 0 else g ℓ j (z - a ℓ) := by
  rfl

/-- Evaluation lemma for `patchedError`. -/
theorem patchedError_apply {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (k : ℕ) (j : Fin n)
    (z : ℂ) :
    patchedError g a k j z = ∑' ℓ : ℕ, if ℓ = k then 0 else g ℓ j (z - a ℓ) := by
  rfl

/-- Shifted tail series `∑' ℓ, g (K + ℓ) j (z - a (K + ℓ))`. -/
noncomputable def patchedTail {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (K : ℕ)
    (j : Fin n) (z : ℂ) : ℂ :=
  ∑' ℓ : ℕ, g (K + ℓ) j (z - a (K + ℓ))

/-- Unapplied unfolding lemma for `patchedTail`. -/
theorem patchedTail_def {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (K : ℕ) (j : Fin n) :
    patchedTail g a K j = fun z ↦ ∑' ℓ : ℕ, g (K + ℓ) j (z - a (K + ℓ)) := by
  rfl

/-- Evaluation lemma for `patchedTail`. -/
theorem patchedTail_apply {n : ℕ} (g : ℕ → Fin n → ℂ → ℂ) (a : ℕ → ℂ) (K : ℕ) (j : Fin n)
    (z : ℂ) :
    patchedTail g a K j z = ∑' ℓ : ℕ, g (K + ℓ) j (z - a (K + ℓ)) := by
  rfl

/-- Decomposition of a summable `patchedCoord` into a finite prefix plus `patchedTail`. -/
theorem patchedCoord_eq_sum_add_patchedTail {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {a : ℕ → ℂ}
    (K : ℕ) {j : Fin n} {z : ℂ} (hsum : Summable (fun k ↦ g k j (z - a k))) :
    patchedCoord g a j z = (∑ k ∈ Finset.range K, g k j (z - a k)) + patchedTail g a K j z := by
  rw [patchedCoord_apply, patchedTail_apply, ← hsum.sum_add_tsum_nat_add K]
  simp_rw [Nat.add_comm]

/-- Decomposition of a summable `patchedCoord` into term `k` plus `patchedError`. -/
theorem patchedCoord_eq_add_patchedError_of_summable {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {a : ℕ → ℂ} (k : ℕ) {j : Fin n} {z : ℂ} (hsum : Summable (fun ℓ ↦ g ℓ j (z - a ℓ))) :
    patchedCoord g a j z = g k j (z - a k) + patchedError g a k j z := by
  rw [patchedCoord_apply, patchedError_apply]
  exact hsum.tsum_eq_add_tsum_ite k

/-! ### Convergence, analyticity of tails, and global meromorphicity -/

private lemma analyticAt_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction with
  | empty => simp [analyticAt_const]
  | @insert a s has ih =>
      have hsum : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
        ext w
        exact Finset.sum_insert has
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma analyticOnNhd_patchedTail_ball {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) (K : ℕ) (j : Fin n) :
    AnalyticOnNhd ℂ (patchedTail g a K j) (Metric.ball 0 (‖a K‖ - modelRadius δ C K)) ∧
      ∀ z ∈ Metric.ball 0 (‖a K‖ - modelRadius δ C K),
        Summable (fun ℓ ↦ g (K + ℓ) j (z - a (K + ℓ))) := by
  set U : Set ℂ := Metric.ball 0 (‖a K‖ - modelRadius δ C K)
  have hradius_le : ∀ ℓ : ℕ, ∀ z ∈ U,
      modelRadius δ C (K + ℓ) ≤ ‖z - a (K + ℓ)‖ := by
    intro ℓ z hz
    have hz_lt : ‖z‖ < ‖a K‖ - modelRadius δ C K := by
      simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    have hmono : ‖a K‖ - modelRadius δ C K ≤ ‖a (K + ℓ)‖ - modelRadius δ C (K + ℓ) :=
      (norm_center_sub_radius_strictMono ha).monotone (Nat.le_add_right K ℓ)
    have htri : ‖a (K + ℓ)‖ ≤ ‖a (K + ℓ) - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (a (K + ℓ) - z) z
    rw [norm_sub_rev] at htri
    linarith
  let u : ℕ → ℝ := fun ℓ ↦ (1 / 2 : ℝ) ^ (K + ℓ + 1)
  have hu : Summable u := by
    have hgeo : Summable (fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ ℓ) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmul : Summable (fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ ℓ) :=
      hgeo.mul_left ((1 / 2 : ℝ) ^ (K + 1))
    refine hmul.congr (fun ℓ ↦ ?_)
    dsimp [u]
    rw [← pow_add]
    ring_nf
  have hbound : ∀ ℓ : ℕ, ∀ z ∈ U, ‖g (K + ℓ) j (z - a (K + ℓ))‖ ≤ u ℓ := by
    intro ℓ z hz
    exact (norm_model_lt_of_radius_le hg (hradius_le ℓ z hz)).le
  have hsum : ∀ z ∈ U, Summable (fun ℓ ↦ g (K + ℓ) j (z - a (K + ℓ))) :=
    fun z hz ↦ Summable.of_norm_bounded hu (fun ℓ ↦ hbound ℓ z hz)
  have hUnif : TendstoUniformlyOn
      (fun N z ↦ ∑ ℓ ∈ Finset.range N, g (K + ℓ) j (z - a (K + ℓ)))
      (patchedTail g a K j) Filter.atTop U := by
    rw [patchedTail_def]
    exact tendstoUniformlyOn_tsum_nat hu hbound
  have hDiff : DifferentiableOn ℂ (patchedTail g a K j) U := by
    refine hUnif.tendstoLocallyUniformlyOn.differentiableOn ?_ Metric.isOpen_ball
    refine Filter.Eventually.of_forall (fun N ↦ ?_)
    refine DifferentiableOn.fun_sum (fun ℓ _ ↦ ?_)
    intro z hz
    have hAn : AnalyticAt ℂ (fun w ↦ g (K + ℓ) j (w - a (K + ℓ))) z :=
      AnalyticAt.comp (f := fun w ↦ w - a (K + ℓ)) (g := g (K + ℓ) j)
        (analyticAt_model_of_radius_le hg (hradius_le ℓ z hz))
        (analyticAt_id.sub analyticAt_const)
    exact hAn.differentiableAt.differentiableWithinAt
  exact ⟨hDiff.analyticOnNhd Metric.isOpen_ball, hsum⟩

/-- For any `M < ‖a K‖ - modelRadius δ C K`, the tail `patchedTail g a K j` is analytic on
`closedBall 0 M` and its defining series converges on `closedBall 0 M`. -/
theorem analyticOnNhd_patchedTail_closedBall {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a)
    {K : ℕ} {M : ℝ} (hKM : M < ‖a K‖ - modelRadius δ C K) (j : Fin n) :
    AnalyticOnNhd ℂ (patchedTail g a K j) (Metric.closedBall 0 M) ∧
      ∀ z ∈ Metric.closedBall 0 M, Summable (fun ℓ ↦ g (K + ℓ) j (z - a (K + ℓ))) := by
  obtain ⟨hAn, hsum⟩ := analyticOnNhd_patchedTail_ball hg ha K j
  have hsub : Metric.closedBall (0 : ℂ) M ⊆ Metric.ball 0 (‖a K‖ - modelRadius δ C K) :=
    Metric.closedBall_subset_ball hKM
  exact ⟨hAn.mono hsub, fun z hz ↦ hsum z (hsub hz)⟩

/-- On any closed disc `closedBall 0 M`, there exists `K` such that `patchedTail g a K j` is
analytic on `closedBall 0 M`, `patchedCoord` converges everywhere on `closedBall 0 M`, and
`patchedCoord` decomposes as the `range K` prefix plus `patchedTail`. -/
theorem exists_analytic_tail_on_closedBall {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) (M : ℝ) (j : Fin n) :
    ∃ K : ℕ,
      AnalyticOnNhd ℂ (patchedTail g a K j) (Metric.closedBall 0 M) ∧
      (∀ z ∈ Metric.closedBall 0 M, Summable (fun k ↦ g k j (z - a k))) ∧
      (∀ z ∈ Metric.closedBall 0 M,
        patchedCoord g a j z =
          (∑ k ∈ Finset.range K, g k j (z - a k)) + patchedTail g a K j z) := by
  obtain ⟨K, hK⟩ :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_norm_center_sub_radius_atTop ha)) (M + 1)
  have hKM : M < ‖a K‖ - modelRadius δ C K := by linarith [hK K le_rfl]
  obtain ⟨hAn, hsumTail⟩ := analyticOnNhd_patchedTail_closedBall hg ha hKM j
  have hsum : ∀ z ∈ Metric.closedBall 0 M, Summable (fun k ↦ g k j (z - a k)) := by
    intro z hz
    rw [← summable_nat_add_iff K]
    simpa [Nat.add_comm] using hsumTail z hz
  refine ⟨K, hAn, hsum, fun z hz ↦ patchedCoord_eq_sum_add_patchedTail K (hsum z hz)⟩

/-- The defining series of `patchedCoord g a j` is summable at every `z : ℂ`. -/
theorem summable_patchedCoord {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) (j : Fin n) (z : ℂ) :
    Summable (fun k ↦ g k j (z - a k)) := by
  obtain ⟨_, _, hsum, _⟩ := exists_analytic_tail_on_closedBall hg ha ‖z‖ j
  exact hsum z (by simp [Metric.mem_closedBall, dist_eq_norm])

/-- If `M < ‖a K‖ - modelRadius δ C K` and `z ∈ closedBall 0 M`, then `patchedTail g a K j` is
analytic at `z` and `patchedCoord g a j` agrees with `(∑ k ∈ range K, g k j (· - a k)) +
patchedTail g a K j` on a neighborhood of `z`. -/
theorem poleMultiplicity_patchedCoord_le_range {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a)
    {K : ℕ} {M : ℝ} (hKM : M < ‖a K‖ - modelRadius δ C K) (j : Fin n) {z : ℂ}
    (hz : z ∈ Metric.closedBall 0 M) :
    AnalyticAt ℂ (patchedTail g a K j) z ∧
      patchedCoord g a j =ᶠ[nhds z]
        (fun w ↦ (∑ k ∈ Finset.range K, g k j (w - a k)) + patchedTail g a K j w) := by
  obtain ⟨hAn, hsumTail⟩ := analyticOnNhd_patchedTail_ball hg ha K j
  have hzU : z ∈ Metric.ball (0 : ℂ) (‖a K‖ - modelRadius δ C K) :=
    Metric.closedBall_subset_ball hKM hz
  refine ⟨hAn z hzU, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hzU] with w hw
  have hsum : Summable (fun k ↦ g k j (w - a k)) := by
    rw [← summable_nat_add_iff K]
    simpa [Nat.add_comm] using hsumTail w hw
  exact patchedCoord_eq_sum_add_patchedTail K hsum

/-- Each patched coordinate `patchedCoord g a j` is globally meromorphic on `ℂ`. -/
theorem meromorphic_patchedCoord {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) (j : Fin n) :
    Meromorphic (patchedCoord g a j) := by
  rw [← meromorphicOn_univ]
  intro z _
  obtain ⟨K, hK⟩ :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_norm_center_sub_radius_atTop ha)) (‖z‖ + 1)
  have hKM : ‖z‖ < ‖a K‖ - modelRadius δ C K := by linarith [hK K le_rfl]
  have hz : z ∈ Metric.closedBall (0 : ℂ) ‖z‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
  obtain ⟨hTail, hEq⟩ := poleMultiplicity_patchedCoord_le_range hg ha hKM j hz
  have hPrefix : MeromorphicAt (fun w ↦ ∑ k ∈ Finset.range K, g k j (w - a k)) z := by
    refine MeromorphicAt.fun_sum (fun k _ ↦ ?_)
    exact (hg.meromorphic k j).meromorphicAt.comp_analyticAt (analyticAt_id.sub analyticAt_const)
  exact (hPrefix.add hTail.meromorphicAt).congr (hEq.symm.filter_mono nhdsWithin_le_nhds)

/-- Outside the union of all open model discs `ball (a k) (modelRadius δ C k)`,
`patchedCoord g a j` is analytic at `z`. -/
theorem analyticAt_patchedCoord_outside {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {j : Fin n} {z : ℂ}
    (hz : ∀ k, z ∉ Metric.ball (a k) (modelRadius δ C k)) :
    AnalyticAt ℂ (patchedCoord g a j) z := by
  obtain ⟨K, hK⟩ :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_norm_center_sub_radius_atTop ha)) (‖z‖ + 1)
  have hKM : ‖z‖ < ‖a K‖ - modelRadius δ C K := by linarith [hK K le_rfl]
  have hzBall : z ∈ Metric.closedBall (0 : ℂ) ‖z‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
  obtain ⟨hTail, hEq⟩ := poleMultiplicity_patchedCoord_le_range hg ha hKM j hzBall
  have hPrefix : AnalyticAt ℂ (fun w ↦ ∑ k ∈ Finset.range K, g k j (w - a k)) z := by
    refine analyticAt_finset_sum (fun k _ ↦ ?_)
    have hrad : modelRadius δ C k ≤ ‖z - a k‖ := by
      have hk := hz k
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hk
    exact AnalyticAt.comp (f := fun w ↦ w - a k) (g := g k j)
      (analyticAt_model_of_radius_le hg hrad) (analyticAt_id.sub analyticAt_const)
  exact (hPrefix.add hTail).congr hEq.symm

/-! ### Lemma 3.1 estimates and Lemma 3.5 origin-disc bound -/

private lemma summable_half_pow_add_one : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  have hgeo : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ'] using hgeo.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_add_one : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  have hgeo : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1))
      = ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by simp [pow_succ']
    _ = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = (1 / 2 : ℝ) * 2 := by rw [hgeo]
    _ = 1 := by norm_num

/-- First estimate of Lemma 3.1: outside all open model discs `ball (a k) (modelRadius δ C k)`,
`‖patchedCoord g a j z‖ < 1`. -/
theorem norm_patchedCoord_lt_one_outside {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C) {j : Fin n} {z : ℂ}
    (hz : ∀ k, z ∉ Metric.ball (a k) (modelRadius δ C k)) :
    ‖patchedCoord g a j z‖ < 1 := by
  have hterm : ∀ k : ℕ, ‖g k j (z - a k)‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hrad : modelRadius δ C k ≤ ‖z - a k‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hz k
    exact norm_model_lt_of_radius_le hg hrad
  have hsum_norm : Summable (fun k ↦ ‖g k j (z - a k)‖) :=
    Summable.of_norm_bounded summable_half_pow_add_one (fun k ↦ by simpa using (hterm k).le)
  have htsum_lt : (∑' k : ℕ, ‖g k j (z - a k)‖) < ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
    hsum_norm.tsum_lt_tsum (i := 0) (fun k ↦ (hterm k).le) (hterm 0) summable_half_pow_add_one
  calc ‖patchedCoord g a j z‖
      = ‖∑' k : ℕ, g k j (z - a k)‖ := by rw [patchedCoord_apply]
    _ ≤ ∑' k : ℕ, ‖g k j (z - a k)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ < ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := htsum_lt
    _ = 1 := tsum_half_pow_add_one

/-- Second estimate of Lemma 3.1: on `closedBall (a k) (modelRadius δ C k)`, the punctured error
satisfies `‖patchedError g a k j z‖ < (1 / 2) ^ k`. -/
theorem norm_patchedError_lt_on_closedBall {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {k : ℕ} {j : Fin n} {z : ℂ}
    (hz : z ∈ Metric.closedBall (a k) (modelRadius δ C k)) :
    ‖patchedError g a k j z‖ < (1 / 2 : ℝ) ^ k := by
  let term : ℕ → ℂ := fun ℓ ↦ if ℓ = k then 0 else g ℓ j (z - a ℓ)
  let u : ℕ → ℝ := fun ℓ ↦
    if ℓ < k then (1 / 2 : ℝ) ^ (k + 1) / (k : ℝ)
    else if ℓ = k then 0
    else (1 / 2 : ℝ) ^ (ℓ + 1)
  have hterm_lt_of_lt : ∀ ℓ < k, ‖g ℓ j (z - a ℓ)‖ < (1 / 2 : ℝ) ^ (k + 1) / (k : ℝ) := by
    intro ℓ hℓk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le ℓ) hℓk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le ℓ) hℓk)
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num)
    have hRℓ_pos : 0 < modelRadius δ C ℓ := modelRadius_pos (hg.delta_pos ℓ) (hg.C_pos ℓ)
    have hdist : modelRadius δ C ℓ * (k : ℝ) * (2 : ℝ) ^ (k + 1) < ‖z - a ℓ‖ :=
      radius_mul_lt_norm_sub_of_lt ha hℓk hz
    have hrad : modelRadius δ C ℓ ≤ ‖z - a ℓ‖ := by
      have h1 : modelRadius δ C ℓ ≤ modelRadius δ C ℓ * (k : ℝ) :=
        le_mul_of_one_le_right hRℓ_pos.le hk1
      have h2 : modelRadius δ C ℓ * (k : ℝ) ≤
          modelRadius δ C ℓ * (k : ℝ) * (2 : ℝ) ^ (k + 1) :=
        le_mul_of_one_le_right (mul_nonneg hRℓ_pos.le hk_pos.le) hpow2
      exact (h1.trans h2).trans hdist.le
    have hnorm := norm_model_lt_ratio_of_radius_le hg (j := j) hrad
    have hhalf_le : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hratio_lt : modelRadius δ C ℓ / ‖z - a ℓ‖ < (1 / 2 : ℝ) ^ (k + 1) / (k : ℝ) := by
      have hdiv : modelRadius δ C ℓ / ‖z - a ℓ‖ <
          modelRadius δ C ℓ / (modelRadius δ C ℓ * (k : ℝ) * (2 : ℝ) ^ (k + 1)) := by
        refine div_lt_div_of_pos_left hRℓ_pos (by positivity) hdist
      have heq : modelRadius δ C ℓ / (modelRadius δ C ℓ * (k : ℝ) * (2 : ℝ) ^ (k + 1)) =
          (1 / 2 : ℝ) ^ (k + 1) / (k : ℝ) := by
        have hRne : modelRadius δ C ℓ ≠ 0 := hRℓ_pos.ne'
        have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp [hRne, hkne]
        rw [← mul_pow]
        norm_num
      exact hdiv.trans_eq heq
    calc ‖g ℓ j (z - a ℓ)‖
        < (1 / 2 : ℝ) ^ (ℓ + 1) * (modelRadius δ C ℓ / ‖z - a ℓ‖) := hnorm
      _ ≤ 1 * (modelRadius δ C ℓ / ‖z - a ℓ‖) :=
          mul_le_mul_of_nonneg_right hhalf_le (by positivity)
      _ = modelRadius δ C ℓ / ‖z - a ℓ‖ := one_mul _
      _ < (1 / 2 : ℝ) ^ (k + 1) / (k : ℝ) := hratio_lt
  have hterm_lt_of_gt : ∀ ℓ, k < ℓ → ‖g ℓ j (z - a ℓ)‖ < (1 / 2 : ℝ) ^ (ℓ + 1) := by
    intro ℓ hkℓ
    exact norm_model_lt_of_radius_le hg (radius_lt_norm_sub_of_gt ha hkℓ hz).le
  have hle : ∀ ℓ : ℕ, ‖term ℓ‖ ≤ u ℓ := by
    intro ℓ
    rcases lt_trichotomy ℓ k with hlt | rfl | hgt
    · simp only [term, u, hlt.ne, hlt, ↓reduceIte]
      exact (hterm_lt_of_lt ℓ hlt).le
    · simp [term, u]
    · have hne : ℓ ≠ k := hgt.ne'
      have hnlt : ¬ ℓ < k := not_lt.mpr hgt.le
      simp only [term, u, hne, hnlt, ↓reduceIte]
      exact (hterm_lt_of_gt ℓ hgt).le
  have hu_shift : (fun m : ℕ ↦ u (m + (k + 1))) = fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + k + 2) := by
    ext m
    have hnlt : ¬ m + (k + 1) < k := by omega
    have hne : m + (k + 1) ≠ k := by omega
    simp only [u, hnlt, hne, ↓reduceIte]
    ring_nf
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff (k + 1), hu_shift]
    have hmul : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hmul.congr (fun m ↦ ?_)
    rw [← pow_add]
    ring_nf
  have hsum_norm : Summable (fun ℓ ↦ ‖term ℓ‖) :=
    Summable.of_norm_bounded hu_sum (fun ℓ ↦ by simpa using hle ℓ)
  have hstrict : ‖term (k + 1)‖ < u (k + 1) := by
    have hnlt : ¬ k + 1 < k := by omega
    have hne : k + 1 ≠ k := by omega
    simp only [term, u, hnlt, hne, ↓reduceIte]
    exact hterm_lt_of_gt (k + 1) (Nat.lt_succ_self k)
  have htsum_lt : (∑' ℓ : ℕ, ‖term ℓ‖) < ∑' ℓ : ℕ, u ℓ :=
    hsum_norm.tsum_lt_tsum (i := k + 1) hle hstrict hu_sum
  have htsum_u_le : (∑' ℓ : ℕ, u ℓ) ≤ (1 / 2 : ℝ) ^ k := by
    rw [← hu_sum.sum_add_tsum_nat_add (k + 1), hu_shift]
    have htail : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + k + 2)) = (1 / 2 : ℝ) ^ (k + 1) := by
      have hcongr : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + k + 2)) =
          fun m : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ m := by
        ext m; rw [← pow_add]; ring_nf
      rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) := by rw [pow_succ]
      rw [this]
      ring
    have hhead : (∑ ℓ ∈ Finset.range (k + 1), u ℓ) =
        if k = 0 then 0 else (1 / 2 : ℝ) ^ (k + 1) := by
      rw [Finset.sum_range_succ]
      have huk : u k = 0 := by simp [u]
      rw [huk, add_zero]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        have hconst : ∑ ℓ ∈ Finset.range k, u ℓ =
            ∑ _ℓ ∈ Finset.range k, ((1 / 2 : ℝ) ^ (k + 1) / (k : ℝ)) := by
          refine Finset.sum_congr rfl (fun ℓ hℓ ↦ ?_)
          have hℓk : ℓ < k := Finset.mem_range.mp hℓ
          simp [u, hℓk]
        rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        field_simp [hkne]
    rw [htail, hhead]
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · simp only [hk0, ↓reduceIte]
      have : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; ring
      exact this.le
  calc ‖patchedError g a k j z‖
      = ‖∑' ℓ : ℕ, term ℓ‖ := by rw [patchedError_apply]
    _ ≤ ∑' ℓ : ℕ, ‖term ℓ‖ := norm_tsum_le_tsum_norm hsum_norm
    _ < ∑' ℓ : ℕ, u ℓ := htsum_lt
    _ ≤ (1 / 2 : ℝ) ^ k := htsum_u_le

/-- Unconditional decomposition `patchedCoord g a j z = g k j (z - a k) + patchedError g a k j z`
under `IsModelDecayBound` and `IsWellSeparatedCenters`. -/
theorem patchedCoord_eq_add_patchedError {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) (k : ℕ) (j : Fin n) (z : ℂ) :
    patchedCoord g a j z = g k j (z - a k) + patchedError g a k j z :=
  patchedCoord_eq_add_patchedError_of_summable k (summable_patchedCoord hg ha j z)

/-! ### Lemma 3.5 origin-disc estimate -/

/-- Strict origin-disc estimate from Lemma 3.5: if `0 < ε₀ ≤ 1` and
`modelRadius δ C k / ε₀ + r₀ + 1 < ‖a k‖` for all `k`, then `‖patchedCoord g a j z‖ < ε₀`
everywhere on `closedBall 0 (r₀ + 1)`. -/
theorem norm_patchedCoord_lt_of_origin_sep {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C) {ε₀ r₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (horig : ∀ k : ℕ, modelRadius δ C k / ε₀ + r₀ + 1 < ‖a k‖)
    (j : Fin n) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (r₀ + 1)) :
    ‖patchedCoord g a j z‖ < ε₀ := by
  have hz_norm : ‖z‖ ≤ r₀ + 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hterm : ∀ k : ℕ, ‖g k j (z - a k)‖ < (1 / 2 : ℝ) ^ (k + 1) * ε₀ := by
    intro k
    have hR_pos : 0 < modelRadius δ C k := modelRadius_pos (hg.delta_pos k) (hg.C_pos k)
    have htri : ‖a k‖ ≤ ‖a k - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (a k - z) z
    rw [norm_sub_rev] at htri
    have hsub_gt : modelRadius δ C k / ε₀ < ‖z - a k‖ := by linarith [horig k]
    have hrad_le_div : modelRadius δ C k ≤ modelRadius δ C k / ε₀ :=
      (le_div_iff₀ hε₀).mpr (mul_le_of_le_one_right hR_pos.le hε₁)
    have hrad : modelRadius δ C k ≤ ‖z - a k‖ := hrad_le_div.trans hsub_gt.le
    have hnorm := norm_model_lt_ratio_of_radius_le hg (j := j) hrad
    have hz_pos : 0 < ‖z - a k‖ := (div_pos hR_pos hε₀).trans hsub_gt
    have hratio : modelRadius δ C k / ‖z - a k‖ < ε₀ := by
      rw [div_lt_iff₀ hz_pos]
      calc modelRadius δ C k = ε₀ * (modelRadius δ C k / ε₀) := by
            field_simp [hε₀.ne']
        _ < ε₀ * ‖z - a k‖ := mul_lt_mul_of_pos_left hsub_gt hε₀
    calc ‖g k j (z - a k)‖
        < (1 / 2 : ℝ) ^ (k + 1) * (modelRadius δ C k / ‖z - a k‖) := hnorm
      _ < (1 / 2 : ℝ) ^ (k + 1) * ε₀ := mul_lt_mul_of_pos_left hratio (by positivity)
  have hu : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ε₀) :=
    summable_half_pow_add_one.mul_right ε₀
  have hsum_norm : Summable (fun k ↦ ‖g k j (z - a k)‖) :=
    Summable.of_norm_bounded hu (fun k ↦ by simpa using (hterm k).le)
  have htsum_lt : (∑' k : ℕ, ‖g k j (z - a k)‖) < ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ε₀ :=
    hsum_norm.tsum_lt_tsum (i := 0) (fun k ↦ (hterm k).le) (hterm 0) hu
  have htsum_eq : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ε₀) = ε₀ := by
    rw [tsum_mul_right, tsum_half_pow_add_one, one_mul]
  calc ‖patchedCoord g a j z‖
      = ‖∑' k : ℕ, g k j (z - a k)‖ := by rw [patchedCoord_apply]
    _ ≤ ∑' k : ℕ, ‖g k j (z - a k)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ < ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ε₀ := htsum_lt
    _ = ε₀ := htsum_eq

/-- Origin-disc estimate from Lemma 3.5: if `0 < ε₀ ≤ 1` and
`modelRadius δ C k / ε₀ + r₀ + 1 < ‖a k‖` for all `k`, then `‖patchedCoord g a j z‖ ≤ ε₀`
everywhere on `closedBall 0 (r₀ + 1)`. -/
theorem norm_patchedCoord_le_of_origin_sep {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C) {ε₀ r₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (horig : ∀ k : ℕ, modelRadius δ C k / ε₀ + r₀ + 1 < ‖a k‖)
    (j : Fin n) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (r₀ + 1)) :
    ‖patchedCoord g a j z‖ ≤ ε₀ :=
  (norm_patchedCoord_lt_of_origin_sep hg hε₀ hε₁ horig j hz).le

/-- Under the origin-separation hypothesis of Lemma 3.5 together with `IsWellSeparatedCenters`,
`patchedCoord g a j` is analytic on `closedBall 0 (r₀ + 1)`. -/
theorem analyticAt_patchedCoord_of_origin_sep {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {ε₀ r₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (horig : ∀ k : ℕ, modelRadius δ C k / ε₀ + r₀ + 1 < ‖a k‖) (j : Fin n) :
    AnalyticOnNhd ℂ (patchedCoord g a j) (Metric.closedBall (0 : ℂ) (r₀ + 1)) := by
  intro z hz
  refine analyticAt_patchedCoord_outside hg ha (fun k hk ↦ ?_)
  have hz_norm : ‖z‖ ≤ r₀ + 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hdist : ‖z - a k‖ < modelRadius δ C k := by
    simpa [Metric.mem_ball, dist_eq_norm] using hk
  have hR_pos : 0 < modelRadius δ C k := modelRadius_pos (hg.delta_pos k) (hg.C_pos k)
  have htri : ‖a k‖ ≤ ‖a k - z‖ + ‖z‖ := by
    simpa [sub_add_cancel] using norm_add_le (a k - z) z
  rw [norm_sub_rev] at htri
  have hrad_le_div : modelRadius δ C k ≤ modelRadius δ C k / ε₀ :=
    (le_div_iff₀ hε₀).mpr (mul_le_of_le_one_right hR_pos.le hε₁)
  linarith [horig k]

end Papers.arxiv_2304_04929
