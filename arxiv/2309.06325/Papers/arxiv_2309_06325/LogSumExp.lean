module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v1),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# LogSumExp Smooth Min-Approximation Theory (`arXiv:2309.06325v1`)

Analytical properties of the normalized LogSumExp smooth minimum approximation from Section IV-A
(Eq. (56)) of `arXiv:2309.06325v1` (*Distributed Precoding for Satellite-Terrestrial Integrated
Networks Without Sharing CSIT: A Rate-Splitting Approach*, by Doseon Kim, Sungyoon Cho,
Wonjae Shin, Jeonghun Park, and Dong Ku Kim) under standard Lean axioms, bridged to
`Finset.logSumExp` and `Finset.softmax`.

## Main declarations

- `lseMin`, `lseMin_def`, `lseMin_eq_logSumExp`, `lseMin_const`, `lseMin_singleton`,
  `lseMin_add_const`, `lseMin_sub_const`
- `inf'_le_lseMin`, `lseMin_le_inf'_add_mul_log`, `abs_lseMin_sub_inf'_le`,
  `lseMin_le_arithMean`
- `lseMin_monotone_mu`, `lseMin_strictMono_mu_of_not_const`
- `tendsto_lseMin_zero`, `tendsto_lseMin_atTop`
- `lseWeight`, `lseWeight_def`, `lseWeight_eq_softmax`, `lseWeight_nonneg`, `lseWeight_pos`,
  `sum_lseWeight_eq_one`, `hasFDerivAt_lseMin_comp`, `hasFDerivAt_lseMin`, `fderiv_lseMin_comp`
- `counterexample_lseMin_gt_inf'`, `counterexample_lseMin_uninterfered_tu_sum`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v1`):
- Section IV-A, Eq. (56) (`\label{LSE}`, lines 649–654): `lseMin`, bounds, monotonicity, limits,
  and Fréchet derivative.

## Formalization Notes

1. In Eq. (56) (`\label{LSE}`, line 653), the text states that setting large `μ` makes the
   LogSumExp approximation tight; for `lseMin s μ x = -μ * log ((∑ i ∈ s, exp (-x i / μ)) / |s|)`
   with `μ > 0`, `lseMin` converges to `s.inf' hs x` as `μ → 0⁺` (`tendsto_lseMin_zero`) and
   increases monotonically toward the arithmetic mean as `μ → ∞` (`lseMin_monotone_mu`,
   `tendsto_lseMin_atTop`, `counterexample_lseMin_gt_inf'`).
2. In Eq. (56) (`\label{LSE}`, line 651) and Eq. (57) (`\label{opt_prob_leak}`, line 656), the
   normalization factor uses `K^{sat} = |K_t^{int}| + K_s` while the terrestrial sum is written
   over `j = 1, ..., K_t` rather than `j ∈ K_t^{int}`; when `K_t^{int} ⊂ K_t`, non-interfered
   terrestrial users (`z_j = 0`, `Γ̄_{c,j} = 0`) drive the `μ → 0⁺` limit to `0` instead of the
   positive common-stream minimum over `K_t^{int} ∪ K_s`
   (`counterexample_lseMin_uninterfered_tu_sum`). Summing over the `K^{sat}` common-stream
   decoders `K_t^{int} ⊕ K_s` restores exact convergence.
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset
open scoped Topology

/-! ### Section 1: LogSumExp Smooth Min-Approximation Theory -/

/-- Normalized LogSumExp smooth minimum approximation
`lseMin s μ x = -μ * Real.log ((∑ i ∈ s, Real.exp (-x i / μ)) / s.card)`. -/
noncomputable def lseMin {ι : Type*} (s : Finset ι) (μ : ℝ) (x : ι → ℝ) : ℝ :=
  -μ * Real.log ((∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ))

/-- Definitional unfolding of `lseMin`. -/
theorem lseMin_def {ι : Type*} (s : Finset ι) (μ : ℝ) (x : ι → ℝ) :
    lseMin s μ x = -μ * Real.log ((∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ)) := by rfl

private lemma sum_exp_neg_div_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (μ : ℝ)
    (x : ι → ℝ) : 0 < ∑ i ∈ s, Real.exp (-x i / μ) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs

/-- Bridge expressing `lseMin` in terms of `Finset.logSumExp` for nonempty `s`. -/
theorem lseMin_eq_logSumExp {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (μ : ℝ) (x : ι → ℝ) :
    lseMin s μ x = -μ * (s.logSumExp (fun i ↦ -x i / μ) - Real.log (s.card : ℝ)) := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [lseMin_def, Finset.logSumExp_def,
    Real.log_div (sum_exp_neg_div_pos hs μ x).ne' hcard]

/-- Evaluating `lseMin` on a constant function returns the constant for nonempty `s` and
`μ ≠ 0`. -/
@[simp] theorem lseMin_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ : ℝ} (hμ : μ ≠ 0)
    (c : ℝ) : lseMin s μ (fun _ ↦ c) = c := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [lseMin_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard, Real.log_exp]
  field_simp [hμ]

/-- Evaluating `lseMin` on a singleton `{i}` returns `x i` when `μ ≠ 0`. -/
@[simp] theorem lseMin_singleton {ι : Type*} (i : ι) {μ : ℝ} (hμ : μ ≠ 0) (x : ι → ℝ) :
    lseMin {i} μ x = x i := by
  rw [lseMin_def, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one,
    Real.log_exp]
  field_simp [hμ]

/-- Adding a constant shifts `lseMin` by that constant for nonempty `s` and `μ ≠ 0`. -/
theorem lseMin_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ : ℝ} (hμ : μ ≠ 0)
    (x : ι → ℝ) (c : ℝ) : lseMin s μ (fun i ↦ x i + c) = lseMin s μ x + c := by
  have hsum : ∑ i ∈ s, Real.exp (-(x i + c) / μ) =
      (∑ i ∈ s, Real.exp (-x i / μ)) * Real.exp (-c / μ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hpos1 : 0 < (∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ) :=
    div_pos (sum_exp_neg_div_pos hs μ x) hcard
  rw [lseMin_def, hsum, mul_div_right_comm, Real.log_mul hpos1.ne' (Real.exp_pos _).ne',
    Real.log_exp, lseMin_def]
  field_simp [hμ]
  ring

/-- Subtracting a constant shifts `lseMin` by `-c` for nonempty `s` and `μ ≠ 0`. -/
theorem lseMin_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ : ℝ} (hμ : μ ≠ 0)
    (x : ι → ℝ) (c : ℝ) : lseMin s μ (fun i ↦ x i - c) = lseMin s μ x - c := by
  simpa [sub_eq_add_neg] using lseMin_add_const hs hμ x (-c)

/-- Lower bound: for nonempty `s` and `μ > 0`, `s.inf' hs x ≤ lseMin s μ x`. -/
theorem inf'_le_lseMin {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ : ℝ} (hμ : 0 < μ)
    (x : ι → ℝ) : s.inf' hs x ≤ lseMin s μ x := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum_le : ∑ i ∈ s, Real.exp (-x i / μ) ≤ (s.card : ℝ) * Real.exp (-s.inf' hs x / μ) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul s _ _ fun i hi ↦
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (Finset.inf'_le x hi)) hμ.le)
  have hdiv_le : (∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ) ≤
      Real.exp (-s.inf' hs x / μ) :=
    (div_le_iff₀ hcard).mpr (by simpa [mul_comm] using hsum_le)
  have hpos : 0 < (∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ) :=
    div_pos (sum_exp_neg_div_pos hs μ x) hcard
  have hlog : Real.log ((∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ)) ≤ -s.inf' hs x / μ :=
    (Real.log_le_log hpos hdiv_le).trans_eq (Real.log_exp _)
  rw [lseMin_def]
  have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hμ.le
  simpa [neg_div, mul_div_cancel₀ _ hμ.ne'] using hmul

/-- Upper bound: for nonempty `s` and `μ > 0`,
`lseMin s μ x ≤ s.inf' hs x + μ * Real.log s.card`. -/
theorem lseMin_le_inf'_add_mul_log {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ : ℝ}
    (hμ : 0 < μ) (x : ι → ℝ) : lseMin s μ x ≤ s.inf' hs x + μ * Real.log (s.card : ℝ) := by
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hs x
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hle_sum : Real.exp (-s.inf' hs x / μ) ≤ ∑ i ∈ s, Real.exp (-x i / μ) := by
    rw [hmin]
    exact Finset.single_le_sum (f := fun i ↦ Real.exp (-x i / μ))
      (fun _ _ ↦ (Real.exp_pos _).le) hi₀
  have hle_div : Real.exp (-s.inf' hs x / μ) / (s.card : ℝ) ≤
      (∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ) :=
    div_le_div_of_nonneg_right hle_sum hcard.le
  have hlog : -s.inf' hs x / μ - Real.log (s.card : ℝ) ≤
      Real.log ((∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ)) := by
    have hl := Real.log_le_log (div_pos (Real.exp_pos _) hcard) hle_div
    rwa [Real.log_div (Real.exp_pos _).ne' hcard.ne', Real.log_exp] at hl
  rw [lseMin_def]
  have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hμ.le
  calc -μ * Real.log ((∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ))
      = μ * -Real.log ((∑ i ∈ s, Real.exp (-x i / μ)) / (s.card : ℝ)) := by ring
    _ ≤ μ * -(-s.inf' hs x / μ - Real.log (s.card : ℝ)) := hmul
    _ = s.inf' hs x + μ * Real.log (s.card : ℝ) := by field_simp [hμ.ne']; ring

/-- Uniform error bound: `|lseMin s μ x - s.inf' hs x| ≤ μ * Real.log s.card`. -/
theorem abs_lseMin_sub_inf'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ : ℝ}
    (hμ : 0 < μ) (x : ι → ℝ) : |lseMin s μ x - s.inf' hs x| ≤ μ * Real.log (s.card : ℝ) := by
  have hlog_nn : 0 ≤ μ * Real.log (s.card : ℝ) :=
    mul_nonneg hμ.le (Real.log_nonneg (by exact_mod_cast hs.card_pos))
  exact abs_le.mpr ⟨by linarith [inf'_le_lseMin hs hμ x],
    by linarith [lseMin_le_inf'_add_mul_log hs hμ x]⟩

private lemma lseMin_rpow_mean_aux {ι : Type*} (s : Finset ι)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (x : ι → ℝ) :
    (∑ i ∈ s, (s.card : ℝ)⁻¹ * Real.exp (-x i / μ₂) =
        (∑ i ∈ s, Real.exp (-x i / μ₂)) / (s.card : ℝ)) ∧
      (∑ i ∈ s, (s.card : ℝ)⁻¹ * Real.exp (-x i / μ₂) ^ (μ₂ / μ₁) =
        (∑ i ∈ s, Real.exp (-x i / μ₁)) / (s.card : ℝ)) := by
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · simp only [← Real.exp_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (s.card : ℝ)⁻¹]
    congr 2
    field_simp [hμ₁.ne', hμ₂.ne']

/-- Monotonicity in `μ`: for nonempty `s` and `0 < μ₁ ≤ μ₂`, `lseMin s μ₁ x ≤ lseMin s μ₂ x`. -/
theorem lseMin_monotone_mu {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) (x : ι → ℝ) : lseMin s μ₁ x ≤ lseMin s μ₂ x := by
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ hμ
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow s (fun _ ↦ (s.card : ℝ)⁻¹)
    (fun i ↦ Real.exp (-x i / μ₂)) (fun _ _ ↦ by positivity) hw1
    (fun _ _ ↦ (Real.exp_pos _).le) ((one_le_div hμ₁).mpr hμ)
  obtain ⟨hl, hr⟩ := lseMin_rpow_mean_aux s hμ₁ hμ₂ x
  rw [hl, hr] at hj
  have hpos2 : 0 < (∑ i ∈ s, Real.exp (-x i / μ₂)) / (s.card : ℝ) :=
    div_pos (sum_exp_neg_div_pos hs μ₂ x) hcard
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos2 _) hj
  rw [Real.log_rpow hpos2] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hμ₁.le
  rw [← mul_assoc, mul_div_cancel₀ _ hμ₁.ne'] at hmul
  rw [lseMin_def, lseMin_def]
  linarith

/-- Strict monotonicity in `μ` when `x` is non-constant on `s` and `0 < μ₁ < μ₂`. -/
theorem lseMin_strictMono_mu_of_not_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (x : ι → ℝ)
    (hnc : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) : lseMin s μ₁ x < lseMin s μ₂ x := by
  have hμ₂ : 0 < μ₂ := lt_trans hμ₁ hμ
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := hnc
  have hzij : Real.exp (-x i₀ / μ₂) ≠ Real.exp (-x j₀ / μ₂) := by
    refine Real.exp_injective.ne fun heq ↦ hij ?_
    have hmul := congrArg (fun r : ℝ ↦ -μ₂ * r) heq
    simp only [div_eq_mul_inv] at hmul
    field_simp [hμ₂.ne'] at hmul
    exact hmul
  have hj : (∑ i ∈ s, (s.card : ℝ)⁻¹ • Real.exp (-x i / μ₂)) ^ (μ₂ / μ₁) <
      ∑ i ∈ s, (s.card : ℝ)⁻¹ • Real.exp (-x i / μ₂) ^ (μ₂ / μ₁) :=
    (strictConvexOn_rpow ((one_lt_div hμ₁).mpr hμ)).map_sum_lt
      (fun _ _ ↦ inv_pos.mpr hcard) hw1 (fun _ _ ↦ (Real.exp_pos _).le)
      ⟨i₀, hi₀, j₀, hj₀, hzij⟩
  obtain ⟨hl, hr⟩ := lseMin_rpow_mean_aux s hμ₁ hμ₂ x
  simp only [smul_eq_mul] at hj
  rw [hl, hr] at hj
  have hpos2 : 0 < (∑ i ∈ s, Real.exp (-x i / μ₂)) / (s.card : ℝ) :=
    div_pos (sum_exp_neg_div_pos hs μ₂ x) hcard
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hpos2 _) hj
  rw [Real.log_rpow hpos2] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hμ₁
  rw [← mul_assoc, mul_div_cancel₀ _ hμ₁.ne'] at hmul
  rw [lseMin_def, lseMin_def]
  linarith

/-- Small-temperature limit: `lseMin s μ x → s.inf' hs x` as `μ → 0⁺`. -/
theorem tendsto_lseMin_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Tendsto (fun μ ↦ lseMin s μ x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (s.inf' hs x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun μ : ℝ ↦ μ * Real.log (s.card : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    rw [Real.norm_eq_abs]
    exact abs_lseMin_sub_inf'_le hs hμ x
  · have hlim : Tendsto (fun μ : ℝ ↦ μ * Real.log (s.card : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 * Real.log (s.card : ℝ))) :=
      continuousWithinAt_id.tendsto.mul tendsto_const_nhds
    simpa using hlim

private lemma lseMin_nonpos_of_sum_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ : ℝ}
    (hμ : 0 < μ) {y : ι → ℝ} (hsum_y : ∑ i ∈ s, y i = 0) : lseMin s μ y ≤ 0 := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum_ge : ∑ i ∈ s, (1 - y i / μ) ≤ ∑ i ∈ s, Real.exp (-y i / μ) :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa [sub_eq_add_neg, neg_div, add_comm] using Real.add_one_le_exp (-y i / μ)
  have hsum_eq : ∑ i ∈ s, (1 - y i / μ) = (s.card : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_eq_mul_inv, ← Finset.sum_mul, hsum_y, zero_mul, sub_zero]
  rw [hsum_eq] at hsum_ge
  rw [lseMin_def]
  have hlog : 0 ≤ Real.log ((∑ i ∈ s, Real.exp (-y i / μ)) / (s.card : ℝ)) :=
    Real.log_nonneg ((one_le_div hcard).mpr hsum_ge)
  nlinarith

/-- Large-temperature limit: `lseMin s μ x → (∑ i ∈ s, x i) / s.card` as `μ → ∞`. -/
theorem tendsto_lseMin_atTop {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Tendsto (fun μ ↦ lseMin s μ x) atTop (𝓝 ((∑ i ∈ s, x i) / (s.card : ℝ))) := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let m : ℝ := (∑ i ∈ s, x i) / (s.card : ℝ)
  let y : ι → ℝ := fun i ↦ x i - m
  have hsum_y : ∑ i ∈ s, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, m]
    rw [mul_div_cancel₀ _ hcard.ne', sub_self]
  let B : ℝ := ∑ i ∈ s, |y i|
  let C : ℝ := (2 * ∑ i ∈ s, y i ^ 2) / (s.card : ℝ)
  have hC : 0 ≤ C := by positivity
  have h_ev_eq : (fun μ ↦ lseMin s μ x) =ᶠ[atTop] (fun μ ↦ lseMin s μ y + m) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    linarith [lseMin_sub_const hs hμ.ne' x m]
  rw [tendsto_congr' h_ev_eq]
  have hlim0 : Tendsto (fun μ ↦ lseMin s μ y) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := -C)).div_atTop tendsto_id)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 * B + 1)] with μ hμ
      have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hμ_pos : 0 < μ := by linarith
      have h_ub : (∑ i ∈ s, Real.exp (-y i / μ)) / (s.card : ℝ) ≤ 1 + C / μ ^ 2 := by
        have h_each : ∀ i ∈ s, Real.exp (-y i / μ) ≤ 1 - y i / μ + 2 * (y i / μ) ^ 2 := by
          intro i hi
          have habs : |y i| ≤ B :=
            Finset.single_le_sum (f := fun j ↦ |y j|) (fun _ _ ↦ abs_nonneg _) hi
          have hu1 : -y i / μ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hμ_pos zero_lt_two]
            linarith [(abs_le.mp habs).1]
          have hu2 : y i / μ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hμ_pos zero_lt_two]
            linarith [(abs_le.mp habs).2]
          have hpos_den : 0 < 1 + y i / μ := by
            rw [neg_div] at hu1
            linarith
          have hinv1 : Real.exp (-y i / μ) ≤ (1 + y i / μ)⁻¹ := by
            rw [neg_div, Real.exp_neg]
            exact inv_anti₀ hpos_den (by linarith [Real.add_one_le_exp (y i / μ)])
          have hinv2 : (1 + y i / μ)⁻¹ ≤ 1 - y i / μ + 2 * (y i / μ) ^ 2 := by
            rw [← one_div, div_le_iff₀ hpos_den]
            let u : ℝ := y i / μ
            have hu_lo : 0 ≤ 1 + 2 * u := by
              have h1 : -(y i / μ) ≤ 1 / 2 := by simpa [neg_div] using hu1
              linarith
            have hid : (1 - u + 2 * u ^ 2) * (1 + u) = 1 + u ^ 2 * (1 + 2 * u) := by ring
            have hnonneg : 0 ≤ u ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg u) hu_lo
            change 1 ≤ (1 - u + 2 * u ^ 2) * (1 + u)
            linarith
          exact hinv1.trans hinv2
        have hsum_le := Finset.sum_le_sum h_each
        have hsum_eq : ∑ i ∈ s, (1 - y i / μ + 2 * (y i / μ) ^ 2) =
            (s.card : ℝ) + (2 * ∑ i ∈ s, y i ^ 2) / μ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, mul_one, div_eq_mul_inv, ← Finset.sum_mul, hsum_y, zero_mul, sub_zero,
            ← Finset.mul_sum, mul_pow]
          ring
        rw [hsum_eq] at hsum_le
        calc (∑ i ∈ s, Real.exp (-y i / μ)) / (s.card : ℝ)
            ≤ ((s.card : ℝ) + (2 * ∑ i ∈ s, y i ^ 2) / μ ^ 2) / (s.card : ℝ) :=
              div_le_div_of_nonneg_right hsum_le hcard.le
          _ = 1 + C / μ ^ 2 := by simp only [C]; field_simp [hcard.ne']
      have hposA : 0 < (∑ i ∈ s, Real.exp (-y i / μ)) / (s.card : ℝ) :=
        div_pos (sum_exp_neg_div_pos hs μ y) hcard
      have hlog : Real.log ((∑ i ∈ s, Real.exp (-y i / μ)) / (s.card : ℝ)) ≤ C / μ ^ 2 :=
        (Real.log_le_sub_one_of_pos hposA).trans (by linarith)
      rw [lseMin_def]
      have hmul := mul_le_mul_of_nonneg_left hlog hμ_pos.le
      calc -C / μ = -(μ * (C / μ ^ 2)) := by field_simp [hμ_pos.ne']
        _ ≤ -(μ * Real.log ((∑ i ∈ s, Real.exp (-y i / μ)) / (s.card : ℝ))) := neg_le_neg hmul
        _ = -μ * Real.log ((∑ i ∈ s, Real.exp (-y i / μ)) / (s.card : ℝ)) := by ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ_pos
      exact lseMin_nonpos_of_sum_zero hs hμ_pos hsum_y
  simpa [m] using hlim0.add_const m

/-- Upper bound by the arithmetic mean: for nonempty `s` and `μ > 0`,
`lseMin s μ x ≤ (∑ i ∈ s, x i) / s.card`. -/
theorem lseMin_le_arithMean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {μ : ℝ} (hμ : 0 < μ)
    (x : ι → ℝ) : lseMin s μ x ≤ (∑ i ∈ s, x i) / (s.card : ℝ) := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let m : ℝ := (∑ i ∈ s, x i) / (s.card : ℝ)
  have hsum_y : ∑ i ∈ s, (x i - m) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, m]
    rw [mul_div_cancel₀ _ hcard.ne', sub_self]
  have hly := lseMin_nonpos_of_sum_zero hs hμ hsum_y
  rw [lseMin_sub_const hs hμ.ne' x m] at hly
  linarith

/-- Softmax weight `wᵢ(x) = exp (-xᵢ / μ) / ∑ j ∈ s, exp (-xⱼ / μ)` in the LSE gradient. -/
noncomputable def lseWeight {ι : Type*} (s : Finset ι) (μ : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  s.softmax (fun j ↦ -x j / μ) i

/-- Definitional unfolding of `lseWeight` as an explicit ratio of exponentials. -/
theorem lseWeight_def {ι : Type*} (s : Finset ι) (μ : ℝ) (x : ι → ℝ) (i : ι) :
    lseWeight s μ x i = Real.exp (-x i / μ) / ∑ j ∈ s, Real.exp (-x j / μ) :=
  s.softmax_apply (fun j ↦ -x j / μ) i

/-- Bridge identifying `lseWeight` with `Finset.softmax`. -/
@[simp] theorem lseWeight_eq_softmax {ι : Type*} (s : Finset ι) (μ : ℝ) (x : ι → ℝ) (i : ι) :
    lseWeight s μ x i = s.softmax (fun j ↦ -x j / μ) i := by rfl

/-- Nonnegativity of `lseWeight`. -/
theorem lseWeight_nonneg {ι : Type*} (s : Finset ι) (μ : ℝ) (x : ι → ℝ) (i : ι) :
    0 ≤ lseWeight s μ x i :=
  s.softmax_nonneg (fun j ↦ -x j / μ) i

/-- Strict positivity of `lseWeight` for nonempty `s`. -/
theorem lseWeight_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (μ : ℝ) (x : ι → ℝ) (i : ι) :
    0 < lseWeight s μ x i :=
  s.softmax_pos hs (fun j ↦ -x j / μ) i

/-- The LSE softmax weights sum to `1` over any nonempty `s`. -/
theorem sum_lseWeight_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (μ : ℝ)
    (x : ι → ℝ) : ∑ i ∈ s, lseWeight s μ x i = 1 :=
  s.sum_softmax hs (fun j ↦ -x j / μ)

/-- Chain-rule Fréchet derivative of `y ↦ lseMin s μ (fun i ↦ f i y)`. -/
theorem hasFDerivAt_lseMin_comp {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {μ : ℝ} (hμ : μ ≠ 0) {f : ι → E → ℝ}
    {f' : ι → E →L[ℝ] ℝ} {x : E} (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ lseMin s μ (fun i ↦ f i y))
      (∑ i ∈ s, lseWeight s μ (fun j ↦ f j x) i • f' i) x := by
  have hexp : ∀ i ∈ s, HasFDerivAt (fun y ↦ Real.exp (-f i y / μ))
      ((-Real.exp (-f i x / μ) / μ) • f' i) x := fun i hi ↦ by
    have h1 : HasFDerivAt (fun y ↦ -f i y / μ) (μ⁻¹ • (-f' i)) x := by
      convert (hf i hi).neg.const_smul μ⁻¹ using 1
      ext y
      simp [div_eq_mul_inv, mul_comm]
    convert h1.exp using 1
    ext v
    simp [smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun y ↦ ∑ i ∈ s, Real.exp (-f i y / μ))
      (∑ i ∈ s, (-Real.exp (-f i x / μ) / μ) • f' i) x := by
    convert HasFDerivAt.sum hexp
    simp
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hdiv : HasFDerivAt (fun y ↦ (∑ i ∈ s, Real.exp (-f i y / μ)) / (s.card : ℝ))
      ((s.card : ℝ)⁻¹ • ∑ i ∈ s, (-Real.exp (-f i x / μ) / μ) • f' i) x := by
    convert hsum.const_smul (s.card : ℝ)⁻¹ using 1
    ext y
    simp [div_eq_mul_inv, mul_comm]
  have hpos : 0 < (∑ i ∈ s, Real.exp (-f i x / μ)) / (s.card : ℝ) :=
    div_pos (sum_exp_neg_div_pos hs μ (fun j ↦ f j x)) hcard
  refine ((hdiv.log hpos.ne').const_mul (-μ)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, lseWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hS : ∑ j ∈ s, Real.exp (-f j x / μ) ≠ 0 :=
    (sum_exp_neg_div_pos hs μ (fun j ↦ f j x)).ne'
  field_simp [hμ, hcard.ne', hS]

/-- Fréchet derivative of `lseMin s μ : (Fin n → ℝ) → ℝ` on Euclidean coordinate space. -/
theorem hasFDerivAt_lseMin {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {μ : ℝ}
    (hμ : μ ≠ 0) (z : Fin n → ℝ) :
    HasFDerivAt (lseMin s μ)
      (∑ i ∈ s,
        lseWeight s μ z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) z :=
  hasFDerivAt_lseMin_comp hs hμ fun i _ ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i |>.hasFDerivAt

/-- Explicit formula for `fderiv ℝ (fun y ↦ lseMin s μ (fun i ↦ f i y)) x`. -/
theorem fderiv_lseMin_comp {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {μ : ℝ} (hμ : μ ≠ 0) {f : ι → E → ℝ}
    {f' : ι → E →L[ℝ] ℝ} {x : E} (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    fderiv ℝ (fun y ↦ lseMin s μ (fun i ↦ f i y)) x =
      ∑ i ∈ s, lseWeight s μ (fun j ↦ f j x) i • f' i :=
  (hasFDerivAt_lseMin_comp hs hμ hf).fderiv

/-- Explicit witness on `Fin 2` showing that normalized `lseMin` (Eq. (56)) strictly exceeds the
minimum and strictly increases with `μ` (erratum on Eq. (56), line 653). -/
theorem counterexample_lseMin_gt_inf' :
    let s : Finset (Fin 2) := Finset.univ
    let x : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    s.inf' Finset.univ_nonempty x < lseMin s 1 x ∧ lseMin s 1 x < lseMin s 2 x := by
  intro s x
  have hnc : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j :=
    ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, by simp [x]⟩
  have h_mono := lseMin_strictMono_mu_of_not_const Finset.univ_nonempty
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) x hnc
  have h_le := inf'_le_lseMin Finset.univ_nonempty (show (0 : ℝ) < 1 / 2 by norm_num) x
  have h_mono12 := lseMin_strictMono_mu_of_not_const Finset.univ_nonempty
    (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num) x hnc
  exact ⟨lt_of_le_of_lt h_le h_mono, h_mono12⟩

/-- Explicit witness (`K_s = 1`, `K_t = 2`, `K_t^{int} = {0}`, `K^{sat} = 2`) showing that
summing over all `j = 1, ..., K_t` in Eq. (56) rather than `j ∈ K_t^{int}` (where non-interfered
TU `1 ∉ K_t^{int}` has `z_1 = 0` and common rate `0`, while interfered TU `0` and SU `0` have
common rate `1`) drives the `μ → 0⁺` limit to `0` instead of the true common-stream minimum `1`. -/
theorem counterexample_lseMin_uninterfered_tu_sum :
    let sSat : Finset (Fin 2 ⊕ Fin 1) := {Sum.inl 0, Sum.inr 0}
    let hsSat : sSat.Nonempty := ⟨Sum.inl 0, Finset.mem_insert_self _ _⟩
    let rates : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim (fun j ↦ if j = 0 then 1 else 0) (fun _ ↦ 1)
    sSat.card = 2 ∧
      sSat.inf' hsSat rates = 1 ∧
      Tendsto (fun μ ↦ lseMin sSat μ rates) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
      Tendsto
        (fun μ : ℝ ↦ -μ * Real.log
          (((∑ j : Fin 2, Real.exp (-rates (Sum.inl j) / μ)) +
            ∑ i : Fin 1, Real.exp (-rates (Sum.inr i) / μ)) / (sSat.card : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  intro sSat hsSat rates
  have hcard : sSat.card = 2 := by decide
  have hinf : sSat.inf' hsSat rates = 1 := by
    apply le_antisymm
    · exact le_trans (Finset.inf'_le rates (Finset.mem_insert_self _ _)) (by simp [rates])
    · refine (Finset.le_inf'_iff hsSat rates).mpr fun x hx ↦ ?_
      simp only [sSat, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [rates]
  refine ⟨hcard, hinf, ?_, ?_⟩
  · simpa [hinf] using tendsto_lseMin_zero hsSat rates
  · have hall : ∀ μ : ℝ,
        -μ * Real.log
          (((∑ j : Fin 2, Real.exp (-rates (Sum.inl j) / μ)) +
            ∑ i : Fin 1, Real.exp (-rates (Sum.inr i) / μ)) / (sSat.card : ℝ)) =
        lseMin (Finset.univ : Finset (Fin 2 ⊕ Fin 1)) μ rates -
          μ * Real.log (3 / 2 : ℝ) := by
      intro μ
      have hsum : (∑ j : Fin 2, Real.exp (-rates (Sum.inl j) / μ)) +
          (∑ i : Fin 1, Real.exp (-rates (Sum.inr i) / μ)) =
          ∑ x : Fin 2 ⊕ Fin 1, Real.exp (-rates x / μ) :=
        (Fintype.sum_sum_type (fun x : Fin 2 ⊕ Fin 1 ↦ Real.exp (-rates x / μ))).symm
      have hpos : 0 < ∑ x : Fin 2 ⊕ Fin 1, Real.exp (-rates x / μ) :=
        sum_exp_neg_div_pos Finset.univ_nonempty μ rates
      have hdiv_eq : (∑ x : Fin 2 ⊕ Fin 1, Real.exp (-rates x / μ)) / (2 : ℝ) =
          ((∑ x : Fin 2 ⊕ Fin 1, Real.exp (-rates x / μ)) / (3 : ℝ)) * (3 / 2 : ℝ) := by ring
      have hcard_nat : (Finset.univ : Finset (Fin 2 ⊕ Fin 1)).card = 3 := by decide
      have hcard_univ : ((Finset.univ : Finset (Fin 2 ⊕ Fin 1)).card : ℝ) = 3 := by
        exact_mod_cast hcard_nat
      rw [hsum, hcard, Nat.cast_ofNat, hdiv_eq,
        Real.log_mul (div_pos hpos (by norm_num)).ne' (by norm_num),
        lseMin_def, hcard_univ]
      ring
    simp_rw [hall]
    have hinf_all : (Finset.univ : Finset (Fin 2 ⊕ Fin 1)).inf' Finset.univ_nonempty rates = 0 := by
      apply le_antisymm
      · exact le_trans (Finset.inf'_le rates (Finset.mem_univ (Sum.inl 1))) (by simp [rates])
      · refine (Finset.le_inf'_iff Finset.univ_nonempty rates).mpr fun x _ ↦ ?_
        rcases x with j | i
        · by_cases hj : j = 0 <;> simp [rates, hj]
        · simp [rates]
    have h1 : Tendsto (fun μ ↦ lseMin (Finset.univ : Finset (Fin 2 ⊕ Fin 1)) μ rates)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa [hinf_all] using tendsto_lseMin_zero Finset.univ_nonempty rates
    have h2 : Tendsto (fun μ : ℝ ↦ μ * Real.log (3 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 * Real.log (3 / 2 : ℝ))) :=
      continuousWithinAt_id.tendsto.mul tendsto_const_nhds
    have h2' : Tendsto (fun μ : ℝ ↦ μ * Real.log (3 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by simpa using h2
    simpa using h1.sub h2'

end Papers.arxiv_2309_06325
