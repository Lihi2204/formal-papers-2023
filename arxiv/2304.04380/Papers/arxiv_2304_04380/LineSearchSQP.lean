module

/- Source paper attribution (adapted work):
Title: A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-C^2 objective
Authors: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
Source: arXiv:2304.04380 (v1), https://arxiv.org/abs/2304.04380
Copyright: Copyright (c) 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2304_04380.LineSearchBounds

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stochastic Nonsmooth SQP with Equality Constraints: Merit Decrease and Global Convergence

Formalization of Lemmas 4.8–4.10 and Theorem 4.11 in Section 4
(`Sections_journal/Algorithm_linesearch.tex`) of `arXiv:2304.04380v1`:

1. **Conditional cross-term bound** (Lemma 4.8, `lem:sto-eqcons-exp-decrease-1`):
   `Papers.«arxiv-2304.04380».eqcons_condExp_cross_term_le` with the repaired bracket bound
   `(βHigh - βLow) * √M * ‖d‖` (yielding `c_β = π_u + 1 - π_l` before penalty stabilization and
   `ν_k μ_k` after stabilization).
2. **One-step conditional merit decrease** (Lemma 4.9, `lem:sto-eqcons-exp-decrease`):
   pointwise decrease `Papers.«arxiv-2304.04380».eqcons_merit_decrease_pointwise`, generalized
   conditional decrease `Papers.«arxiv-2304.04380».eqcons_condExp_merit_decrease_general`, and
   fixed-constant conditional decrease `Papers.«arxiv-2304.04380».eqcons_condExp_merit_decrease_le`.
3. **Telescoping expected merit bound** (Lemma 4.10, `lemma:sto-eqcons-merit`):
   `Papers.«arxiv-2304.04380».eqcons_telescoping_merit_bound`.
4. **Global convergence and almost-sure KKT stationarity** (Theorem 4.11,
   `thm:sto-eqcons-convg-2`, repaired):
   `Papers.«arxiv-2304.04380».eqcons_sqp_convergence`, proved end-to-end from Algorithm 2 and
   Section 4 standing hypotheses via Lemmas 4.6, 4.7, 4.8, 4.9, and 4.10 under the uniform
   positive lower bound `∃ c_ν > 0, ∀ k, c_ν ≤ ν_k`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv-2304.04380/ErrataCounterexamples.lean`
for documented statement discrepancies in Section 4 (`c_β = π_u - π_l` vs `π_u + 1 - π_l` in
Lemma 4.11; `\limsup \nu_k > 0` vs `\liminf \nu_k > 0` in
Theorem 4.14; subproblem LICQ at `(x_k, x_k + d_k)` vs LICQ at `x_k` in
Lemma 4.5 and Lemma 4.9).
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Gradient

section MeritDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

omit [CompleteSpace E] in
/-- **Lemma 4.8 (`lem:sto-eqcons-exp-decrease-1`)** (repaired general form):
if `βLow ≤ βBar ≤ βHigh` a.e. where `βLow, βHigh : Ω → ℝ` are `m₀`-measurable,
`μ[gBar | m₀] =ᵐ[μ] g`, and `μ[‖gBar - g‖^2 | m₀] ≤ᵐ[μ] M`, then
`μ[βBar * ⟪g - gBar, d⟫_ℝ | m₀] ≤ᵐ[μ] (βHigh - βLow) * √M * ‖d‖`.
When `βLow = ν_k π_l` and `βHigh = ν_k (π_u + μ_k)` with `μ_k ∈ [0, 1]`,
`βHigh - βLow ≤ (π_u + 1 - π_l) * ν_k` (repairing the paper's `c_β = π_u - π_l`), and once
`πBar_k` is `m₀`-measurable, `βHigh - βLow = ν_k * μ_k` matching equation (4.35). -/
theorem eqcons_condExp_cross_term_le [FiniteDimensional ℝ E] (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {g gBar d : Ω → E} {βBar βLow βHigh M : Ω → ℝ}
    (hd_meas : StronglyMeasurable[m₀] d)
    (hg_meas : StronglyMeasurable[m₀] g)
    (hβLow_meas : StronglyMeasurable[m₀] βLow)
    (hβHigh_meas : StronglyMeasurable[m₀] βHigh)
    (hβLow_bdd : ∃ C : ℝ, ∀ ω, ‖βLow ω‖ ≤ C)
    (hβHigh_bdd : ∃ C : ℝ, ∀ ω, ‖βHigh ω‖ ≤ C)
    (hβ_lo : βLow ≤ᵐ[μ] βBar) (hβ_hi : βBar ≤ᵐ[μ] βHigh)
    (hg_int : Integrable g μ) (hgBar_int : Integrable gBar μ)
    (hinner_int : Integrable (fun ω ↦ ⟪g ω - gBar ω, d ω⟫_ℝ) μ)
    (hprod_int : Integrable (fun ω ↦ βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ) μ)
    (hnorm_d_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖ * ‖d ω‖) μ)
    (hg1_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖) μ)
    (hg2_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) μ)
    (hunbiased : μ[gBar | m₀] =ᵐ[μ] g)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] M) :
    μ[fun ω ↦ βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ | m₀] ≤ᵐ[μ]
      fun ω ↦ (βHigh ω - βLow ω) * Real.sqrt (M ω) * ‖d ω‖ := by
  let βMid : Ω → ℝ := fun ω ↦ (βLow ω + βHigh ω) / 2
  have hβMid_meas : StronglyMeasurable[m₀] βMid :=
    (hβLow_meas.add hβHigh_meas).mul_const (2 : ℝ)⁻¹
  obtain ⟨CL, hCL⟩ := hβLow_bdd
  obtain ⟨CH, hCH⟩ := hβHigh_bdd
  have hβMid_bdd : ∀ ω, ‖βMid ω‖ ≤ (CL + CH) / 2 := fun ω ↦ by
    dsimp only [βMid]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hL := hCL ω; have hH := hCH ω
    rw [Real.norm_eq_abs] at hL hH
    linarith [abs_add_le (βLow ω) (βHigh ω)]
  have hβDiff_meas : StronglyMeasurable[m₀] (fun ω ↦ βHigh ω - βLow ω) :=
    hβHigh_meas.sub hβLow_meas
  have hβDiff_bdd : ∀ ω, ‖βHigh ω - βLow ω‖ ≤ CL + CH := fun ω ↦ by
    have hL := hCL ω; have hH := hCH ω
    exact (norm_sub_le _ _).trans (by linarith)
  have hpt : (fun ω ↦ βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ) ≤ᵐ[μ]
      fun ω ↦ βMid ω * ⟪g ω - gBar ω, d ω⟫_ℝ +
        (βHigh ω - βLow ω) * (‖gBar ω - g ω‖ * ‖d ω‖) := by
    filter_upwards [hβ_lo, hβ_hi] with ω hlo hhi
    have hdiff_nn : 0 ≤ βHigh ω - βLow ω := by linarith
    have habs_β : |βBar ω - βMid ω| ≤ βHigh ω - βLow ω := by
      dsimp only [βMid]
      rw [abs_le]
      constructor <;> linarith
    have hcs : |⟪g ω - gBar ω, d ω⟫_ℝ| ≤ ‖gBar ω - g ω‖ * ‖d ω‖ := by
      rw [norm_sub_rev]
      exact abs_real_inner_le_norm (g ω - gBar ω) (d ω)
    have hrem : (βBar ω - βMid ω) * ⟪g ω - gBar ω, d ω⟫_ℝ ≤
        (βHigh ω - βLow ω) * (‖gBar ω - g ω‖ * ‖d ω‖) := by
      calc (βBar ω - βMid ω) * ⟪g ω - gBar ω, d ω⟫_ℝ
          ≤ |(βBar ω - βMid ω) * ⟪g ω - gBar ω, d ω⟫_ℝ| := le_abs_self _
        _ = |βBar ω - βMid ω| * |⟪g ω - gBar ω, d ω⟫_ℝ| := abs_mul _ _
        _ ≤ (βHigh ω - βLow ω) * (‖gBar ω - g ω‖ * ‖d ω‖) :=
            mul_le_mul habs_β hcs (abs_nonneg _) hdiff_nn
    linarith
  have hmid_int : Integrable (fun ω ↦ βMid ω * ⟪g ω - gBar ω, d ω⟫_ℝ) μ :=
    hinner_int.bdd_mul (hβMid_meas.mono hm).aestronglyMeasurable (ae_of_all _ hβMid_bdd)
  have herr_int : Integrable (fun ω ↦ (βHigh ω - βLow ω) * (‖gBar ω - g ω‖ * ‖d ω‖)) μ :=
    hnorm_d_int.bdd_mul (hβDiff_meas.mono hm).aestronglyMeasurable (ae_of_all _ hβDiff_bdd)
  have hmono : μ[fun ω ↦ βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ | m₀] ≤ᵐ[μ]
      μ[fun ω ↦ βMid ω * ⟪g ω - gBar ω, d ω⟫_ℝ +
        (βHigh ω - βLow ω) * (‖gBar ω - g ω‖ * ‖d ω‖) | m₀] :=
    condExp_mono hprod_int (hmid_int.add herr_int) hpt
  have hce_add := condExp_add hmid_int herr_int m₀
  have hinner_neg_int : Integrable (fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ) μ := by
    refine hinner_int.neg.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.neg_apply, ← inner_neg_left, neg_sub]
  have hce_inner_zero : μ[fun ω ↦ ⟪g ω - gBar ω, d ω⟫_ℝ | m₀] =ᵐ[μ] 0 := by
    have h0 := ae_condExp_inner_sub_eq_zero hm hd_meas hg_meas hg_int hgBar_int hinner_neg_int
      hunbiased
    have hneg_eq : (fun ω ↦ ⟪g ω - gBar ω, d ω⟫_ℝ) = -fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ := by
      ext ω; simp [← inner_neg_left]
    rw [hneg_eq]
    filter_upwards [condExp_neg (μ := μ) (fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ) m₀, h0] with ω hn hz
    simp only [Pi.neg_apply, Pi.zero_apply] at hn hz ⊢; rw [hn, hz, neg_zero]
  have hce_mid_zero : μ[fun ω ↦ βMid ω * ⟪g ω - gBar ω, d ω⟫_ℝ | m₀] =ᵐ[μ] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hβMid_meas hmid_int hinner_int,
      hce_inner_zero] with ω hp hz
    simp only [Pi.mul_apply, Pi.zero_apply] at hp hz ⊢
    exact hp.trans (by rw [hz, mul_zero])
  have hpull1 := condExp_mul_of_stronglyMeasurable_left hβDiff_meas herr_int hnorm_d_int
  have hpull2 : μ[fun ω ↦ ‖gBar ω - g ω‖ * ‖d ω‖ | m₀] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ‖gBar ω' - g ω'‖ | m₀] ω * ‖d ω‖ := by
    have hcomm : (fun ω ↦ ‖gBar ω - g ω‖ * ‖d ω‖) = (fun ω ↦ ‖d ω‖) * (fun ω ↦ ‖gBar ω - g ω‖) := by
      ext ω; simp [mul_comm]
    rw [hcomm]
    have hnorm_d_int' : Integrable ((fun ω ↦ ‖d ω‖) * (fun ω ↦ ‖gBar ω - g ω‖)) μ := by
      simpa only [← hcomm] using hnorm_d_int
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hd_meas.norm hnorm_d_int' hg1_int] with
      ω hω
    simpa [mul_comm] using hω
  have hnorm_g := eqcons_condExp_norm_subgrad_le hm hg1_int hg2_int hvar
  filter_upwards [hmono, hce_add, hce_mid_zero, hpull1, hpull2, hnorm_g, hβ_lo, hβ_hi] with
    ω hm0 ha hmz hp1 hp2 hng hlo hhi
  change _ ≤ μ[(fun ω' ↦ βMid ω' * ⟪g ω' - gBar ω', d ω'⟫_ℝ) +
    fun ω' ↦ (βHigh ω' - βLow ω') * (‖gBar ω' - g ω'‖ * ‖d ω'‖) | m₀] ω at hm0
  simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hm0 ha hmz hp1 hp2 hng ⊢
  rw [ha, hmz, zero_add] at hm0
  refine hm0.trans ?_
  change μ[(fun ω' ↦ βHigh ω' - βLow ω') * fun ω' ↦ ‖gBar ω' - g ω'‖ * ‖d ω'‖ | m₀] ω ≤ _
  rw [hp1, hp2]
  have hmul : (βHigh ω - βLow ω) * (μ[fun ω' ↦ ‖gBar ω' - g ω'‖ | m₀] ω * ‖d ω‖) ≤
      (βHigh ω - βLow ω) * (Real.sqrt (M ω) * ‖d ω‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hng (norm_nonneg _)) (by linarith)
  linarith

/-- Pointwise merit-function decrease inequality (eqs. 4.44–4.51 in `lem:sto-eqcons-exp-decrease`):
if `r` is continuous and `ρ`-weakly concave, `ρ ≤ α`, `g ∈ ∂_C r(x)`, `β ∈ (0, 1]`,
`IsEqConsSubproblemKKT c C x gBar α dBar lamBar vBar`, and
`LineSearchCond c x dBar lamBar θBar α ηβ β`, then
`meritFun r c x θBar - meritFun r c (x + β • dBar) θBar ≥
  β * ⟪gBar - g, d⟫_ℝ - β * ‖gBar - g‖ * ‖dBar - d‖ + (1 - ηβ) * (α / 2) * β * ‖dBar‖^2`. -/
theorem eqcons_merit_decrease_pointwise {m : ℕ} {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ}
    {ρ α ηβ θBar β : ℝ} (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hρα : ρ ≤ α) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x g gBar d dBar vBar : E} {lamBar : Fin m → ℝ}
    (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff r x)
    (hsto : IsEqConsSubproblemKKT c C x gBar α dBar lamBar vBar)
    (hls : LineSearchCond c x dBar lamBar θBar α ηβ β) :
    β * ⟪gBar - g, d⟫_ℝ - β * ‖gBar - g‖ * ‖dBar - d‖ +
        (1 - ηβ) * (α / 2) * β * ‖dBar‖ ^ 2 ≤
      meritFun r c x θBar - meritFun r c (x + β • dBar) θBar := by
  rw [isEqConsSubproblemKKT_iff] at hsto
  have hdec := eqcons_obj_decrease_ge_model_drop (β := β) hr hcont hρα hg dBar
  rw [quadModel_zero_sub, predDecrease_def, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hβ0, mul_pow] at hdec
  have hv_ge : 0 ≤ ⟪vBar, dBar⟫_ℝ := by
    have hle := hsto.2.2.2.1.2 x hsto.1
    have hsub : x - (x + dBar) = -dBar := by abel
    rw [hsub, inner_neg_right] at hle
    linarith
  have hlin_sum : ⟪∑ j : Fin m, lamBar j • ∇ (fun y ↦ c y j) x, dBar⟫_ℝ =
      -(∑ j : Fin m, lamBar j * c x j) := by
    rw [sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left]
    have hj : ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ = -c x j := by linarith [hsto.2.2.1 j]
    rw [hj]
    ring
  have hkkt_inner : -(∑ j : Fin m, lamBar j * c x j) ≤ -⟪gBar, dBar⟫_ℝ - α * ‖dBar‖ ^ 2 := by
    have hstat : gBar + α • dBar =
        -(∑ j : Fin m, lamBar j • ∇ (fun y ↦ c y j) x) - vBar := by
      have h0 := hsto.2.2.2.2
      calc gBar + α • dBar
          = (gBar + α • dBar + (∑ j : Fin m, lamBar j • ∇ (fun y ↦ c y j) x) + vBar) -
              (∑ j : Fin m, lamBar j • ∇ (fun y ↦ c y j) x) - vBar := by abel
        _ = 0 - (∑ j : Fin m, lamBar j • ∇ (fun y ↦ c y j) x) - vBar := by rw [h0]
        _ = -(∑ j : Fin m, lamBar j • ∇ (fun y ↦ c y j) x) - vBar := by abel
    have hdot := congrArg (fun z ↦ ⟪z, -dBar⟫_ℝ) hstat
    simp only [inner_add_left, inner_sub_left, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, neg_neg, hlin_sum] at hdot
    linarith
  have hkkt_β : (α / 2) * β * ‖dBar‖ ^ 2 - β * (∑ j : Fin m, lamBar j * c x j) ≤
      -β * ⟪gBar, dBar⟫_ℝ - (α / 2) * β ^ 2 * ‖dBar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hkkt_inner hβ0
    have hβsq : β ^ 2 ≤ β := by nlinarith
    have h2 : (α / 2) * β ^ 2 * ‖dBar‖ ^ 2 ≤ (α / 2) * β * ‖dBar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβsq (by positivity)) (sq_nonneg _)
    linarith
  have hsplit : -β * ⟪g, dBar⟫_ℝ =
      β * ⟪gBar - g, d⟫_ℝ + β * ⟪gBar - g, dBar - d⟫_ℝ - β * ⟪gBar, dBar⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hcs : -β * ‖gBar - g‖ * ‖dBar - d‖ ≤ β * ⟪gBar - g, dBar - d⟫_ℝ := by
    have h1 := abs_real_inner_le_norm (gBar - g) (dBar - d)
    have h2 : -(‖gBar - g‖ * ‖dBar - d‖) ≤ ⟪gBar - g, dBar - d⟫_ℝ := (abs_le.mp h1).1
    have h3 := mul_le_mul_of_nonneg_left h2 hβ0
    linarith
  rw [lineSearchCond_iff] at hls
  have habs_lam : -β * |∑ j : Fin m, lamBar j * c x j| ≤ -β * (∑ j : Fin m, lamBar j * c x j) := by
    have h1 := neg_le_abs (∑ j : Fin m, lamBar j * c x j)
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (∑ j : Fin m, lamBar j * c x j)) hβ0
    linarith
  rw [meritFun_def, meritFun_def]
  linarith

/-- **Lemma 4.9 (`lem:sto-eqcons-exp-decrease`)** (one-step conditional merit decrease, generalized
to arbitrary `m₀`-measurable variance bound `M : Ω → ℝ` and `m₀`-measurable step-size bracket
`[ν * πLow, ν * πHigh]` with `πLow ≥ π_l`, `πHigh ≤ π_u + 1`):
`μ[meritFun r c x θBar - meritFun r c (x + βBar • dBar) θBar | m₀] ≥
  (1 - ηβ) * (α / 2) * ν * π_l * μ[‖dBar‖^2 | m₀]
  - (πHigh - πLow) * ν * √M * ‖d‖
  - (ν / 2) * (π_u + 1) * (1 + α⁻²) * M`. -/
theorem eqcons_condExp_merit_decrease_general [FiniteDimensional ℝ E] {m : ℕ}
    (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ}
    {ρ α ηβ ν πl πu : ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hρα : ρ ≤ α) (hα : 0 < α) (hηβ1 : ηβ ≤ 1)
    (hν0 : 0 ≤ ν) (hπu0 : 0 ≤ πu)
    {x g gBar d dBar v vBar : Ω → E} {lam lamBar : Ω → Fin m → ℝ}
    {θBar βBar πLow πHigh M : Ω → ℝ}
    (hg : ∀ᵐ ω ∂μ, g ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x ω))
    (hsto : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (gBar ω) α (dBar ω) (lamBar ω) (vBar ω))
    (htrue : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (g ω) α (d ω) (lam ω) (v ω))
    (hls : ∀ᵐ ω ∂μ, LineSearchCond c (x ω) (dBar ω) (lamBar ω) (θBar ω) α ηβ (βBar ω))
    (hβ_range : ∀ᵐ ω ∂μ, 0 ≤ βBar ω ∧ βBar ω ≤ 1)
    (hβ_lo : (fun ω ↦ ν * πLow ω) ≤ᵐ[μ] βBar)
    (hβ_hi : βBar ≤ᵐ[μ] fun ω ↦ ν * πHigh ω)
    (hπLow_ge : ∀ᵐ ω ∂μ, πl ≤ πLow ω)
    (hπHigh_le : ∀ᵐ ω ∂μ, πHigh ω ≤ πu + 1)
    (hd_meas : StronglyMeasurable[m₀] d)
    (hg_meas : StronglyMeasurable[m₀] g)
    (hπLow_meas : StronglyMeasurable[m₀] πLow)
    (hπHigh_meas : StronglyMeasurable[m₀] πHigh)
    (hπLow_bdd : ∃ C : ℝ, ∀ ω, ‖πLow ω‖ ≤ C)
    (hπHigh_bdd : ∃ C : ℝ, ∀ ω, ‖πHigh ω‖ ≤ C)
    (hg_int : Integrable g μ) (hgBar_int : Integrable gBar μ)
    (hinner_int : Integrable (fun ω ↦ ⟪g ω - gBar ω, d ω⟫_ℝ) μ)
    (hcross_int : Integrable (fun ω ↦ βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ) μ)
    (hnorm_d_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖ * ‖d ω‖) μ)
    (hg1_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖) μ)
    (hg2_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) μ)
    (hd1_int : Integrable (fun ω ↦ ‖dBar ω - d ω‖) μ)
    (hd2_int : Integrable (fun ω ↦ ‖dBar ω - d ω‖ ^ 2) μ)
    (hdBar2_int : Integrable (fun ω ↦ ‖dBar ω‖ ^ 2) μ)
    (hmerit_diff_int : Integrable
      (fun ω ↦ meritFun r c (x ω) (θBar ω) - meritFun r c (x ω + βBar ω • dBar ω) (θBar ω)) μ)
    (hunbiased : μ[gBar | m₀] =ᵐ[μ] g)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] M) :
    (fun ω ↦ (1 - ηβ) * (α / 2) * ν * πl * μ[fun ω' ↦ ‖dBar ω'‖ ^ 2 | m₀] ω -
        (πHigh ω - πLow ω) * ν * Real.sqrt (M ω) * ‖d ω‖ -
        ((α ^ 2 + 1) / (2 * α ^ 2) * (πu + 1)) * ν * M ω) ≤ᵐ[μ]
      μ[fun ω ↦ meritFun r c (x ω) (θBar ω) -
        meritFun r c (x ω + βBar ω • dBar ω) (θBar ω) | m₀] := by
  have hpt :
      (fun ω ↦ -(βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ) -
        (ν * (πu + 1) / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) +
        ((1 - ηβ) * (α / 2) * ν * πl) * ‖dBar ω‖ ^ 2) ≤ᵐ[μ]
      fun ω ↦ meritFun r c (x ω) (θBar ω) - meritFun r c (x ω + βBar ω • dBar ω) (θBar ω) := by
    filter_upwards [hg, hsto, hls, hβ_range, hβ_lo, hβ_hi, hπLow_ge, hπHigh_le] with
      ω hgω hsω hlsω ⟨hβ0, hβ1⟩ hlo hhi hπlω hπhω
    have hdec := eqcons_merit_decrease_pointwise hr hcont hρα hα.le hβ0 hβ1 hgω hsω hlsω (d := d ω)
    have hneg_inner : -(βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ) = βBar ω * ⟪gBar ω - g ω, d ω⟫_ℝ := by
      have : ⟪g ω - gBar ω, d ω⟫_ℝ = -⟪gBar ω - g ω, d ω⟫_ℝ := by rw [← inner_neg_left, neg_sub]
      rw [this]; ring
    have hβ_ge : ν * πl ≤ βBar ω := (mul_le_mul_of_nonneg_left hπlω hν0).trans hlo
    have hβ_le : βBar ω ≤ ν * (πu + 1) := hhi.trans (mul_le_mul_of_nonneg_left hπhω hν0)
    have hquad_dBar : ((1 - ηβ) * (α / 2) * ν * πl) * ‖dBar ω‖ ^ 2 ≤
        (1 - ηβ) * (α / 2) * βBar ω * ‖dBar ω‖ ^ 2 := by
      have hcoef_nn : 0 ≤ (1 - ηβ) * (α / 2) * ‖dBar ω‖ ^ 2 := by
        have : 0 ≤ 1 - ηβ := sub_nonneg.mpr hηβ1
        positivity
      nlinarith
    have hprod_le : βBar ω * ‖gBar ω - g ω‖ * ‖dBar ω - d ω‖ ≤
        (ν * (πu + 1) / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) := by
      have ham : ‖gBar ω - g ω‖ * ‖dBar ω - d ω‖ ≤
          (1 / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) := by
        nlinarith [sq_nonneg (‖gBar ω - g ω‖ - ‖dBar ω - d ω‖)]
      have h1 : βBar ω * (‖gBar ω - g ω‖ * ‖dBar ω - d ω‖) ≤
          (ν * (πu + 1)) * ((1 / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2)) :=
        mul_le_mul hβ_le ham (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      linarith
    linarith
  let c_mid : ℝ := ν * (πu + 1) / 2
  let c_dBar : ℝ := (1 - ηβ) * (α / 2) * ν * πl
  have h1_int : Integrable (fun ω ↦ -(βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ)) μ := hcross_int.neg
  have h2_int : Integrable (fun ω ↦ c_mid * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2)) μ :=
    (hg2_int.add hd2_int).const_mul c_mid
  have h3_int : Integrable (fun ω ↦ c_dBar * ‖dBar ω‖ ^ 2) μ := hdBar2_int.const_mul c_dBar
  have hmono : μ[fun ω ↦ -(βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ) -
      c_mid * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) + c_dBar * ‖dBar ω‖ ^ 2 | m₀] ≤ᵐ[μ]
      μ[fun ω ↦ meritFun r c (x ω) (θBar ω) -
        meritFun r c (x ω + βBar ω • dBar ω) (θBar ω) | m₀] :=
    condExp_mono ((h1_int.sub h2_int).add h3_int) hmerit_diff_int hpt
  obtain ⟨CL, hCL⟩ := hπLow_bdd
  obtain ⟨CH, hCH⟩ := hπHigh_bdd
  have hcross_bound := eqcons_condExp_cross_term_le hm hd_meas hg_meas
    (stronglyMeasurable_const.mul hπLow_meas) (stronglyMeasurable_const.mul hπHigh_meas)
    ⟨ν * CL, fun ω ↦ by
      simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg hν0]
      exact mul_le_mul_of_nonneg_left (hCL ω) hν0⟩
    ⟨ν * CH, fun ω ↦ by
      simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg hν0]
      exact mul_le_mul_of_nonneg_left (hCH ω) hν0⟩
    hβ_lo hβ_hi hg_int hgBar_int hinner_int hcross_int hnorm_d_int hg1_int hg2_int hunbiased hvar
  have hd2_bound := (eqcons_condExp_dir_diff_le hm hα hsto htrue hg1_int hg2_int hd1_int hd2_int
    hvar).2
  filter_upwards [hmono, condExp_add (h1_int.sub h2_int) h3_int m₀, condExp_sub h1_int h2_int m₀,
    condExp_neg (μ := μ) (fun ω ↦ βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ) m₀,
    condExp_smul c_mid (fun ω ↦ ‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) m₀,
    condExp_add hg2_int hd2_int m₀, condExp_smul c_dBar (fun ω ↦ ‖dBar ω‖ ^ 2) m₀,
    hcross_bound, hvar, hd2_bound] with ω hm0 ha hs hn hc2 hs2 hc3 hcb hv hd2b
  change μ[((fun ω' ↦ -(βBar ω' * ⟪g ω' - gBar ω', d ω'⟫_ℝ)) -
    fun ω' ↦ c_mid * (‖gBar ω' - g ω'‖ ^ 2 + ‖dBar ω' - d ω'‖ ^ 2)) +
    fun ω' ↦ c_dBar * ‖dBar ω'‖ ^ 2 | m₀] ω ≤ _ at hm0
  change μ[fun ω' ↦ ‖gBar ω' - g ω'‖ ^ 2 + ‖dBar ω' - d ω'‖ ^ 2 | m₀] ω = _ at hs2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    at hm0 ha hs hn hc2 hs2 hc3 hcb hv hd2b ⊢
  change μ[fun ω' ↦ c_mid * (‖gBar ω' - g ω'‖ ^ 2 + ‖dBar ω' - d ω'‖ ^ 2) | m₀] ω = _ at hc2
  change μ[fun ω' ↦ c_dBar * ‖dBar ω'‖ ^ 2 | m₀] ω = _ at hc3
  rw [ha, hs, show (fun ω' ↦ -(βBar ω' * ⟪g ω' - gBar ω', d ω'⟫_ℝ)) =
    -(fun ω' ↦ βBar ω' * ⟪g ω' - gBar ω', d ω'⟫_ℝ) from rfl, hn, hc2, hs2, hc3] at hm0
  have hc_mid_nn : 0 ≤ c_mid := by dsimp only [c_mid]; positivity
  have hcoef_eq : c_mid * (M ω + (α ^ 2)⁻¹ * M ω) =
      ((α ^ 2 + 1) / (2 * α ^ 2) * (πu + 1)) * ν * M ω := by
    dsimp only [c_mid]; field_simp [hα.ne']
  have hcross_eq : (ν * πHigh ω - ν * πLow ω) * Real.sqrt (M ω) * ‖d ω‖ =
      (πHigh ω - πLow ω) * ν * Real.sqrt (M ω) * ‖d ω‖ := by ring
  dsimp only [c_dBar] at hm0
  nlinarith

/-- **Lemma 4.9 (`lem:sto-eqcons-exp-decrease`)** (fixed-constant form with `c_1`, `c_2`, `c_d`,
and `c_k^μ` matching equation (4.42)):
when `α_0 ≤ α`, `‖d‖ ≤ c_d` a.e., `M ≥ 0` is deterministic, and `πHigh - πLow ≤ cμ` a.e.,
`μ[meritFun r c x θBar - meritFun r c (x + βBar • dBar) θBar | m₀] ≥
  c_1 * ν * μ[‖dBar‖^2 | m₀] - c_d * cμ * ν * √M - c_2 * ν * M`,
where `c_1 = (1 - ηβ) * (α₀ / 2) * πl` and `c_2 = (α₀^2 + 1) / (2 * α₀^2) * (πu + 1)`. -/
theorem eqcons_condExp_merit_decrease_le [FiniteDimensional ℝ E] {m : ℕ}
    (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ}
    {ρ α₀ α ηβ ν πl πu c_d cμ M : ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hα₀ : 0 < α₀) (hα₀α : α₀ ≤ α) (hρα : ρ ≤ α) (hηβ1 : ηβ ≤ 1)
    (hν0 : 0 ≤ ν) (hπl0 : 0 ≤ πl) (hπu0 : 0 ≤ πu) (hM0 : 0 ≤ M) (hcμ0 : 0 ≤ cμ)
    {x g gBar d dBar v vBar : Ω → E} {lam lamBar : Ω → Fin m → ℝ}
    {θBar βBar πLow πHigh : Ω → ℝ}
    (hg : ∀ᵐ ω ∂μ, g ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x ω))
    (hsto : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (gBar ω) α (dBar ω) (lamBar ω) (vBar ω))
    (htrue : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (g ω) α (d ω) (lam ω) (v ω))
    (hls : ∀ᵐ ω ∂μ, LineSearchCond c (x ω) (dBar ω) (lamBar ω) (θBar ω) α ηβ (βBar ω))
    (hd_bdd : ∀ᵐ ω ∂μ, ‖d ω‖ ≤ c_d)
    (hβ_range : ∀ᵐ ω ∂μ, 0 ≤ βBar ω ∧ βBar ω ≤ 1)
    (hβ_lo : (fun ω ↦ ν * πLow ω) ≤ᵐ[μ] βBar)
    (hβ_hi : βBar ≤ᵐ[μ] fun ω ↦ ν * πHigh ω)
    (hπLow_ge : ∀ᵐ ω ∂μ, πl ≤ πLow ω)
    (hπHigh_le : ∀ᵐ ω ∂μ, πHigh ω ≤ πu + 1)
    (hπGap : ∀ᵐ ω ∂μ, πHigh ω - πLow ω ≤ cμ)
    (hd_meas : StronglyMeasurable[m₀] d)
    (hg_meas : StronglyMeasurable[m₀] g)
    (hπLow_meas : StronglyMeasurable[m₀] πLow)
    (hπHigh_meas : StronglyMeasurable[m₀] πHigh)
    (hπLow_bdd : ∃ C : ℝ, ∀ ω, ‖πLow ω‖ ≤ C)
    (hπHigh_bdd : ∃ C : ℝ, ∀ ω, ‖πHigh ω‖ ≤ C)
    (hg_int : Integrable g μ) (hgBar_int : Integrable gBar μ)
    (hinner_int : Integrable (fun ω ↦ ⟪g ω - gBar ω, d ω⟫_ℝ) μ)
    (hcross_int : Integrable (fun ω ↦ βBar ω * ⟪g ω - gBar ω, d ω⟫_ℝ) μ)
    (hnorm_d_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖ * ‖d ω‖) μ)
    (hg1_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖) μ)
    (hg2_int : Integrable (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) μ)
    (hd1_int : Integrable (fun ω ↦ ‖dBar ω - d ω‖) μ)
    (hd2_int : Integrable (fun ω ↦ ‖dBar ω - d ω‖ ^ 2) μ)
    (hdBar2_int : Integrable (fun ω ↦ ‖dBar ω‖ ^ 2) μ)
    (hmerit_diff_int : Integrable
      (fun ω ↦ meritFun r c (x ω) (θBar ω) - meritFun r c (x ω + βBar ω • dBar ω) (θBar ω)) μ)
    (hunbiased : μ[gBar | m₀] =ᵐ[μ] g)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun _ ↦ M) :
    let c1 : ℝ := (1 - ηβ) * (α₀ / 2) * πl
    let c2 : ℝ := (α₀ ^ 2 + 1) / (2 * α₀ ^ 2) * (πu + 1)
    (fun ω ↦ c1 * ν * μ[fun ω' ↦ ‖dBar ω'‖ ^ 2 | m₀] ω - c_d * cμ * ν * Real.sqrt M -
        c2 * ν * M) ≤ᵐ[μ]
      μ[fun ω ↦ meritFun r c (x ω) (θBar ω) -
        meritFun r c (x ω + βBar ω • dBar ω) (θBar ω) | m₀] := by
  have hα : 0 < α := lt_of_lt_of_le hα₀ hα₀α
  have hgen := eqcons_condExp_merit_decrease_general hm hr hcont hρα hα hηβ1 hν0 hπu0
    hg hsto htrue hls hβ_range hβ_lo hβ_hi hπLow_ge hπHigh_le hd_meas hg_meas hπLow_meas
    hπHigh_meas hπLow_bdd hπHigh_bdd hg_int hgBar_int hinner_int hcross_int hnorm_d_int hg1_int
    hg2_int hd1_int hd2_int hdBar2_int hmerit_diff_int hunbiased hvar
  have hce_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖dBar ω'‖ ^ 2 | m₀] :=
    condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hcoef2_le : (α ^ 2 + 1) / (2 * α ^ 2) ≤ (α₀ ^ 2 + 1) / (2 * α₀ ^ 2) := by
    rw [show (α ^ 2 + 1) / (2 * α ^ 2) = 1 / 2 + (2 * α ^ 2)⁻¹ by field_simp [hα.ne'],
      show (α₀ ^ 2 + 1) / (2 * α₀ ^ 2) = 1 / 2 + (2 * α₀ ^ 2)⁻¹ by field_simp [hα₀.ne']]
    linarith [inv_anti₀ (by positivity : (0 : ℝ) < 2 * α₀ ^ 2) (by nlinarith : 2 * α₀ ^ 2 ≤
      2 * α ^ 2)]
  filter_upwards [hgen, hce_nn, hd_bdd, hπGap] with ω hω hce0 hdω hgap
  have hterm1 : (1 - ηβ) * (α₀ / 2) * πl * ν * μ[fun ω' ↦ ‖dBar ω'‖ ^ 2 | m₀] ω ≤
      (1 - ηβ) * (α / 2) * ν * πl * μ[fun ω' ↦ ‖dBar ω'‖ ^ 2 | m₀] ω := by
    have hfac : 0 ≤ (1 - ηβ) * πl * ν / 2 := by
      have : 0 ≤ 1 - ηβ := sub_nonneg.mpr hηβ1
      positivity
    exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hα₀α hfac]) hce0
  have hterm2 : (πHigh ω - πLow ω) * ν * Real.sqrt M * ‖d ω‖ ≤ c_d * cμ * ν * Real.sqrt M := by
    have h1 := mul_le_mul_of_nonneg_right hgap (mul_nonneg hν0 (Real.sqrt_nonneg M))
    have h2 := mul_le_mul_of_nonneg_left hdω (mul_nonneg hcμ0 (mul_nonneg hν0 (Real.sqrt_nonneg M)))
    nlinarith [norm_nonneg (d ω)]
  have hterm3 : ((α ^ 2 + 1) / (2 * α ^ 2) * (πu + 1)) * ν * M ≤
      ((α₀ ^ 2 + 1) / (2 * α₀ ^ 2) * (πu + 1)) * ν * M := by
    have hnn : 0 ≤ (πu + 1) * ν * M := by positivity
    nlinarith
  linarith

/-- **Lemma 4.10 (`lemma:sto-eqcons-merit`)**: telescoping bound on the expected weighted sum of
squared stochastic step norms, matching equation (4.55) (`eqn:sto-eqcons-limit-1`). -/
theorem eqcons_telescoping_merit_bound [IsProbabilityMeasure μ] {m : ℕ}
    {ℱ : Filtration ℕ mΩ} {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ}
    {H c1 c2 c_d θ₀ θU : ℝ}
    (hC : IsCompact C) (hC_ne : C.Nonempty) (hcont_r : Continuous r)
    (hc : HasLipschitzGradOn H C c)
    (hθ₀ : 0 ≤ θ₀)
    {ν cμ M : ℕ → ℝ}
    {x dBar : ℕ → Ω → E} {θBar : ℕ → Ω → ℝ}
    (hx_mem : ∀ k, ∀ᵐ ω ∂μ, x k ω ∈ C)
    (hθ_lo : ∀ k, ∀ᵐ ω ∂μ, θ₀ ≤ θBar k ω)
    (hθ_hi : ∀ k, ∀ᵐ ω ∂μ, θBar k ω ≤ θU)
    (hθ_mono : ∀ k, ∀ᵐ ω ∂μ, θBar k ω ≤ θBar (k + 1) ω)
    (hθ_int : ∀ k, Integrable (θBar k) μ)
    (hmerit_int : ∀ k, Integrable (fun ω ↦ meritFun r c (x k ω) (θBar k ω)) μ)
    (hmerit_next_int : ∀ k, Integrable (fun ω ↦ meritFun r c (x (k + 1) ω) (θBar k ω)) μ)
    (hdBar2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω‖ ^ 2) μ)
    (hstep_dec : ∀ k,
      (fun ω ↦ c1 * ν k * μ[fun ω' ↦ ‖dBar k ω'‖ ^ 2 | ℱ k] ω -
        c_d * cμ k * ν k * Real.sqrt (M k) - c2 * ν k * M k) ≤ᵐ[μ]
      μ[fun ω ↦ meritFun r c (x k ω) (θBar k ω) -
        meritFun r c (x (k + 1) ω) (θBar k ω) | ℱ k]) :
    ∃ Mφ > (0 : ℝ), ∀ k : ℕ,
      ∫ ω, (c1 * ∑ i ∈ range k, ν i * ‖dBar i ω‖ ^ 2) ∂μ ≤
        Mφ + c_d * ∑ i ∈ range k, ν i * cμ i * Real.sqrt (M i) +
          c2 * ∑ i ∈ range k, ν i * M i := by
  obtain ⟨xmin, _, hrmin⟩ := hC.exists_isMinOn hC_ne hcont_r.continuousOn
  have hl1_cont : ContinuousOn (fun y ↦ l1Norm (c y)) C :=
    continuousOn_l1Norm_comp hc.continuousOn_coord
  obtain ⟨xmax, _, hMc_max⟩ := hC.exists_isMaxOn hC_ne hl1_cont
  let rmin : ℝ := r xmin
  let Mc : ℝ := max (l1Norm (c xmax)) 0
  have hMc_nn : 0 ≤ Mc := le_max_right _ _
  have hMc_bound : ∀ y ∈ C, l1Norm (c y) ≤ Mc := fun y hy ↦
    (hMc_max hy).trans (le_max_left _ _)
  let φ0 : ℝ := ∫ ω, meritFun r c (x 0 ω) (θBar 0 ω) ∂μ
  let Mφ : ℝ := max 1 (φ0 - rmin + (θU - θ₀) * Mc)
  refine ⟨Mφ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  have hstep_tot : ∀ i : ℕ,
      c1 * ν i * (∫ ω, ‖dBar i ω‖ ^ 2 ∂μ) ≤
        (∫ ω, meritFun r c (x i ω) (θBar i ω) ∂μ) -
        (∫ ω, meritFun r c (x (i + 1) ω) (θBar i ω) ∂μ) +
        c_d * ν i * cμ i * Real.sqrt (M i) + c2 * ν i * M i := fun i ↦ by
    have h1_int : Integrable (fun ω ↦ c1 * ν i * μ[fun ω' ↦ ‖dBar i ω'‖ ^ 2 | ℱ i] ω) μ :=
      integrable_condExp.const_mul (c1 * ν i)
    have h2_int : Integrable (fun ω ↦ c1 * ν i * μ[fun ω' ↦ ‖dBar i ω'‖ ^ 2 | ℱ i] ω -
        c_d * cμ i * ν i * Real.sqrt (M i)) μ :=
      h1_int.sub (integrable_const _)
    have hint_lhs : Integrable (fun ω ↦ c1 * ν i * μ[fun ω' ↦ ‖dBar i ω'‖ ^ 2 | ℱ i] ω -
        c_d * cμ i * ν i * Real.sqrt (M i) - c2 * ν i * M i) μ :=
      h2_int.sub (integrable_const _)
    have htot := integral_mono_ae hint_lhs integrable_condExp (hstep_dec i)
    have hlhs : ∫ ω, (c1 * ν i * μ[fun ω' ↦ ‖dBar i ω'‖ ^ 2 | ℱ i] ω -
        c_d * cμ i * ν i * Real.sqrt (M i) - c2 * ν i * M i) ∂μ =
        c1 * ν i * (∫ ω, ‖dBar i ω‖ ^ 2 ∂μ) - c_d * cμ i * ν i * Real.sqrt (M i) -
          c2 * ν i * M i := by
      rw [integral_sub h2_int (integrable_const _), integral_sub h1_int (integrable_const _),
        integral_const_mul, integral_condExp (ℱ.le i), integral_const, integral_const,
        probReal_univ, one_smul, one_smul]
    have hrhs : ∫ ω, μ[fun ω' ↦ meritFun r c (x i ω') (θBar i ω') -
        meritFun r c (x (i + 1) ω') (θBar i ω') | ℱ i] ω ∂μ =
        (∫ ω, meritFun r c (x i ω) (θBar i ω) ∂μ) -
        (∫ ω, meritFun r c (x (i + 1) ω) (θBar i ω) ∂μ) := by
      rw [integral_condExp (ℱ.le i), integral_sub (hmerit_int i) (hmerit_next_int i)]
    rw [hlhs, hrhs] at htot
    linarith
  have hpen_step : ∀ i : ℕ,
      (∫ ω, meritFun r c (x (i + 1) ω) (θBar (i + 1) ω) ∂μ) -
      (∫ ω, meritFun r c (x (i + 1) ω) (θBar i ω) ∂μ) ≤
      Mc * ((∫ ω, θBar (i + 1) ω ∂μ) - (∫ ω, θBar i ω ∂μ)) := fun i ↦ by
    have hae : (fun ω ↦ meritFun r c (x (i + 1) ω) (θBar (i + 1) ω) -
        meritFun r c (x (i + 1) ω) (θBar i ω)) ≤ᵐ[μ]
        fun ω ↦ Mc * (θBar (i + 1) ω - θBar i ω) := by
      filter_upwards [hx_mem (i + 1), hθ_mono i] with ω hxω hmono
      rw [meritFun_sub_meritFun_param]
      have hle := mul_le_mul_of_nonneg_left (hMc_bound (x (i + 1) ω) hxω) (sub_nonneg.mpr hmono)
      linarith
    have htot := integral_mono_ae ((hmerit_int (i + 1)).sub (hmerit_next_int i))
      (((hθ_int (i + 1)).sub (hθ_int i)).const_mul Mc) hae
    have hlhs : ∫ ω, ((fun ω' ↦ meritFun r c (x (i + 1) ω') (θBar (i + 1) ω')) -
        fun ω' ↦ meritFun r c (x (i + 1) ω') (θBar i ω')) ω ∂μ =
        (∫ ω, meritFun r c (x (i + 1) ω) (θBar (i + 1) ω) ∂μ) -
        (∫ ω, meritFun r c (x (i + 1) ω) (θBar i ω) ∂μ) :=
      integral_sub (hmerit_int (i + 1)) (hmerit_next_int i)
    have hrhs : ∫ ω, Mc * (θBar (i + 1) - θBar i) ω ∂μ =
        Mc * ((∫ ω, θBar (i + 1) ω ∂μ) - (∫ ω, θBar i ω ∂μ)) := by
      rw [integral_const_mul]; congr 1; exact integral_sub (hθ_int (i + 1)) (hθ_int i)
    rwa [hlhs, hrhs] at htot
  have hsum_int : ∫ ω, (c1 * ∑ i ∈ range k, ν i * ‖dBar i ω‖ ^ 2) ∂μ =
      ∑ i ∈ range k, c1 * ν i * (∫ ω, ‖dBar i ω‖ ^ 2 ∂μ) := by
    rw [integral_const_mul, integral_range_sum_real k (f := fun i ω ↦ ν i * ‖dBar i ω‖ ^ 2)
      (fun i ↦ (hdBar2_int i).const_mul (ν i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, mul_assoc]
  rw [hsum_int]
  have hsum_le : ∑ i ∈ range k, c1 * ν i * (∫ ω, ‖dBar i ω‖ ^ 2 ∂μ) ≤
      (φ0 - ∫ ω, meritFun r c (x k ω) (θBar k ω) ∂μ) +
      Mc * ((∫ ω, θBar k ω ∂μ) - (∫ ω, θBar 0 ω ∂μ)) +
      c_d * ∑ i ∈ range k, ν i * cμ i * Real.sqrt (M i) +
      c2 * ∑ i ∈ range k, ν i * M i := by
    refine (Finset.sum_le_sum (g := fun i ↦
      ((∫ ω, meritFun r c (x i ω) (θBar i ω) ∂μ) -
        (∫ ω, meritFun r c (x (i + 1) ω) (θBar (i + 1) ω) ∂μ)) +
      Mc * ((∫ ω, θBar (i + 1) ω ∂μ) - (∫ ω, θBar i ω ∂μ)) +
      c_d * (ν i * cμ i * Real.sqrt (M i)) + c2 * (ν i * M i))
      fun i _ ↦ by linarith [hstep_tot i, hpen_step i]).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_range_sub'
      (fun i ↦ ∫ ω, meritFun r c (x i ω) (θBar i ω) ∂μ) k,
      Finset.sum_range_sub (fun i ↦ ∫ ω, θBar i ω ∂μ) k, ← Finset.mul_sum]
    rfl
  have hmerit_ge : rmin ≤ ∫ ω, meritFun r c (x k ω) (θBar k ω) ∂μ := by
    have hge : (fun _ : Ω ↦ rmin) ≤ᵐ[μ] fun ω ↦ meritFun r c (x k ω) (θBar k ω) := by
      filter_upwards [hx_mem k, hθ_lo k] with ω hxω hθω
      rw [meritFun_def]
      have hr_le : rmin ≤ r (x k ω) := hrmin hxω
      linarith [mul_nonneg (hθ₀.trans hθω) (l1Norm_nonneg (c (x k ω)))]
    simpa [probReal_univ] using integral_mono_ae (integrable_const rmin) (hmerit_int k) hge
  have hθk_le : ∫ ω, θBar k ω ∂μ ≤ θU := by
    simpa [probReal_univ] using integral_mono_ae (hθ_int k) (integrable_const θU) (hθ_hi k)
  have hθ0_ge : θ₀ ≤ ∫ ω, θBar 0 ω ∂μ := by
    simpa [probReal_univ] using integral_mono_ae (integrable_const θ₀) (hθ_int 0) (hθ_lo 0)
  have hpen_bound : Mc * ((∫ ω, θBar k ω ∂μ) - (∫ ω, θBar 0 ω ∂μ)) ≤ (θU - θ₀) * Mc := by
    nlinarith
  have hMφ_ge : φ0 - rmin + (θU - θ₀) * Mc ≤ Mφ := le_max_right _ _
  linarith

end MeritDecrease

/-! ### 4. Global Convergence and Almost-Sure KKT Stationarity (Theorem 4.11) -/

section EqConsConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem 4.11 (`thm:sto-eqcons-convg-2`, repaired)**: under the uniform positive lower bound
`∃ c_ν > 0, ∀ k, c_ν ≤ ν k` (replacing the printed `\limsup ν_k > 0`, which is refuted in
`ErrataCounterexamples.lean`), together with `∑_k μ_k √M_k < ∞` and `∑_k M_k < ∞`, Algorithm 2
satisfies:
1. `Summable (fun k ↦ ∫ ω, ‖dBar k ω‖^2 ∂μ)`,
2. `Tendsto (fun k ↦ ∫ ω, ‖dBar k ω‖ ∂μ) atTop (𝓝 0)`,
3. With probability 1, every accumulation point of `{x_k}` is a KKT point of
   `\min_{x ∈ C, c(x) = 0} r(x)`. -/
theorem eqcons_sqp_convergence [IsProbabilityMeasure μ] {m : ℕ}
    {ℱ : Filtration ℕ mΩ} {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ}
    {L : ℝ≥0} {H ρ ηα ηβ γ θ₀ θ₀Max Mg cν : ℝ}
    (hC : IsCompact C) (hC_ne : C.Nonempty)
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r)
    (hlip : LipschitzWith L r) (hc : HasLipschitzGradOn H C c)
    (hlicq : ∀ x ∈ C, ∀ y ∈ C,
      (∀ j : Fin m, c x j + ⟪∇ (fun z ↦ c z j) x, y - x⟫_ℝ = 0) →
      HasSubproblemLICQ c C x y)
    {α ν mu M : ℕ → ℝ} (hα₀ : 0 < α 0) (hα_mono : Monotone α)
    (hρα : ρ ≤ α 0) (hα_upper : ∀ k, α k ≤ ηα * ρ)
    (hηβ0 : 0 < ηβ) (hηβ1 : ηβ < 1) (hθ₀ : 0 < θ₀)
    (hcν : 0 < cν) (hν_lo : ∀ k, cν ≤ ν k) (hν_hi : ∀ k, ν k ≤ 1)
    (hmu_nn : ∀ k, 0 ≤ mu k) (hmu_le1 : ∀ k, mu k ≤ 1)
    (hM_nn : ∀ k, 0 ≤ M k) (hsum_mu : Summable (fun k ↦ mu k * Real.sqrt (M k)))
    (hsum_M : Summable M)
    {x g gBar d dBar v vBar : ℕ → Ω → E} {lam lamBar : ℕ → Ω → Fin m → ℝ}
    {θBar ζBar βBar : ℕ → Ω → ℝ}
    (hstep : ∀ k ω, x (k + 1) ω = x k ω + βBar k ω • dBar k ω)
    (hg_mem : ∀ k, ∀ᵐ ω ∂μ, g k ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x k ω))
    (hsto : ∀ k, ∀ᵐ ω ∂μ,
      IsEqConsSubproblemKKT c C (x k ω) (gBar k ω) (α k) (dBar k ω) (lamBar (k + 1) ω)
        (vBar k ω))
    (htrue : ∀ k, ∀ᵐ ω ∂μ,
      IsEqConsSubproblemKKT c C (x k ω) (g k ω) (α k) (d k ω) (lam (k + 1) ω) (v k ω))
    (hθ0_lo : ∀ᵐ ω ∂μ, θ₀ ≤ θBar 0 ω) (hθ0_hi : ∀ᵐ ω ∂μ, θBar 0 ω ≤ θ₀Max)
    (hθ_rec : ∀ k, ∀ᵐ ω ∂μ, θBar (k + 1) ω = max (θBar k ω) (‖lamBar (k + 1) ω‖ + γ))
    (hζ_ge : ∀ k, ∀ᵐ ω ∂μ, piThreshold ηβ (α k) H (θBar k ω) m ≤ ζBar k ω)
    (hζ_le1 : ∀ k, ∀ᵐ ω ∂μ, ζBar k ω ≤ 1)
    (hβ_def : ∀ k ω, βBar k ω =
      min (ν k * ζBar k ω) (ν k * (piThreshold ηβ (α k) H (θBar k ω) m + mu k)))
    (hls : ∀ k, ∀ᵐ ω ∂μ,
      LineSearchCond c (x k ω) (dBar k ω) (lamBar (k + 1) ω) (θBar k ω) (α k) ηβ (βBar k ω))
    (hgBar_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖gBar k ω‖ ≤ Mg)
    (hunbiased : ∀ k, μ[gBar k | ℱ k] =ᵐ[μ] g k)
    (hvar : ∀ k, μ[fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ M k)
    (hπ_stab : ∃ N : ℕ, ∀ k > N,
      StronglyMeasurable[ℱ k] (fun ω ↦ piThreshold ηβ (α k) H (θBar k ω) m))
    (hd_meas : ∀ k, StronglyMeasurable[ℱ k] (d k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ k] (g k))
    (hg_int : ∀ k, Integrable (g k) μ)
    (hgBar_int : ∀ k, Integrable (gBar k) μ)
    (hinner_int : ∀ k, Integrable (fun ω ↦ ⟪g k ω - gBar k ω, d k ω⟫_ℝ) μ)
    (hcross_int : ∀ k, Integrable (fun ω ↦ βBar k ω * ⟪g k ω - gBar k ω, d k ω⟫_ℝ) μ)
    (hnorm_d_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖ * ‖d k ω‖) μ)
    (hg1_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖) μ)
    (hg2_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2) μ)
    (hd1_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖) μ)
    (hd2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖ ^ 2) μ)
    (hθ_int : ∀ k, Integrable (θBar k) μ)
    (hmerit_int : ∀ k, Integrable (fun ω ↦ meritFun r c (x k ω) (θBar k ω)) μ)
    (hmerit_next_int : ∀ k, Integrable (fun ω ↦ meritFun r c (x (k + 1) ω) (θBar k ω)) μ)
    (hdBar1_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω‖) μ)
    (hdBar2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω‖ ^ 2) μ) :
    Summable (fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) ∧
    Tendsto (fun k ↦ ∫ ω, ‖dBar k ω‖ ∂μ) atTop (𝓝 0) ∧
    ∀ᵐ ω ∂μ, ∀ xbar : E, MapClusterPt xbar atTop (fun k ↦ x k ω) →
      IsEqConsKKTPoint r c C xbar := by
  have hH : 0 ≤ H := (hasLipschitzGradOn_iff.mp hc).1
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ (lt_of_lt_of_le hα₀ (hα_mono (Nat.zero_le k))).le
  have hν_pos : ∀ k, 0 < ν k := fun k ↦ lt_of_lt_of_le hcν (hν_lo k)
  obtain ⟨⟨_, _, hlamU_bdd⟩, ⟨θU, hθ₀_le_θU, _, hθU_bdd⟩⟩ :=
    eqcons_sto_multipliers_uniformly_bounded hC hc hθ₀ hα_nn hα_upper hθ0_hi hθ_rec hgBar_bdd hsto
      hlicq
  have hθ_mono : ∀ k, ∀ᵐ ω ∂μ, θBar k ω ≤ θBar (k + 1) ω := fun k ↦ by
    filter_upwards [hθ_rec k] with ω hrec
    rw [hrec]; exact le_max_left _ _
  have hθ_lo : ∀ k, ∀ᵐ ω ∂μ, θ₀ ≤ θBar k ω := by
    intro k
    induction k with
    | zero => exact hθ0_lo
    | succ k ih =>
      filter_upwards [ih, hθ_mono k] with ω h0 hm
      exact h0.trans hm
  have hx_mem : ∀ k, ∀ᵐ ω ∂μ, x k ω ∈ C := fun k ↦ by
    filter_upwards [hsto k] with ω hs
    exact (isEqConsSubproblemKKT_iff.mp hs).1
  obtain ⟨R0, hR0⟩ := hC.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R0 0
  let c_d : ℝ := 2 * R
  have hc_d : 0 ≤ c_d := by dsimp only [c_d, R]; positivity
  have hd_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ c_d := fun k ↦ by
    filter_upwards [htrue k] with ω ht
    rw [isEqConsSubproblemKKT_iff] at ht
    have hx_le : ‖x k ω‖ ≤ R :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 ht.1 : ‖x k ω‖ ≤ R0).trans
        (le_max_left _ _)
    have hxd_le : ‖x k ω + d k ω‖ ≤ R :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 ht.2.1 : ‖x k ω + d k ω‖ ≤
        R0).trans (le_max_left _ _)
    have hsub : d k ω = (x k ω + d k ω) - x k ω := by abel
    rw [hsub]
    exact (norm_sub_le _ _).trans (by dsimp only [c_d]; linarith)
  obtain ⟨N, hN_meas⟩ := hπ_stab
  let πl : ℝ := piThreshold ηβ (α 0) H θU m
  let πu : ℝ := piThreshold ηβ (ηα * ρ) H θ₀ m
  let c1 : ℝ := (1 - ηβ) * (α 0 / 2) * πl
  let c2 : ℝ := (α 0 ^ 2 + 1) / (2 * α 0 ^ 2) * (πu + 1)
  let cμ : ℕ → ℝ := fun j ↦ if j ≤ N then πu + 1 - πl else mu j
  obtain ⟨⟨hπl_pos, hπl_le_πu, _⟩, hstep_bds⟩ :=
    eqcons_step_size_bounds hηβ0 hH hθ₀ hθ₀_le_θU hα₀ hα_mono hα_upper hν_pos hmu_nn
      hθ_lo hθU_bdd hζ_ge hβ_def
  have hc1 : 0 < c1 := by
    have : 0 < 1 - ηβ := sub_pos.mpr hηβ1
    dsimp only [c1]; positivity
  have hc2 : 0 ≤ c2 := by
    have : 0 ≤ πu + 1 := by linarith
    dsimp only [c2]; positivity
  have hcμ_nn : ∀ k, 0 ≤ cμ k := fun k ↦ by
    dsimp only [cμ]
    split_ifs with hk
    · linarith
    · exact hmu_nn k
  have hsum_cμ : Summable (fun k ↦ cμ k * Real.sqrt (M k)) := by
    refine (summable_nat_add_iff (N + 1)).mp ?_
    have hshift : (fun j ↦ cμ (j + (N + 1)) * Real.sqrt (M (j + (N + 1)))) =
        fun j ↦ mu (j + (N + 1)) * Real.sqrt (M (j + (N + 1))) := by
      ext j
      dsimp only [cμ]
      rw [ite_eq_right_iff.mpr (by omega)]
    rw [hshift]
    exact (summable_nat_add_iff (N + 1)).mpr hsum_mu
  have hstep_dec : ∀ k,
      (fun ω ↦ c1 * ν k * μ[fun ω' ↦ ‖dBar k ω'‖ ^ 2 | ℱ k] ω -
        c_d * cμ k * ν k * Real.sqrt (M k) - c2 * ν k * M k) ≤ᵐ[μ]
      μ[fun ω ↦ meritFun r c (x k ω) (θBar k ω) -
        meritFun r c (x (k + 1) ω) (θBar k ω) | ℱ k] := by
    intro k
    let πLow : Ω → ℝ := fun ω ↦ if k ≤ N then πl else piThreshold ηβ (α k) H (θBar k ω) m
    let πHigh : Ω → ℝ :=
      fun ω ↦ if k ≤ N then πu + 1 else piThreshold ηβ (α k) H (θBar k ω) m + mu k
    have hβ_range : ∀ᵐ ω ∂μ, 0 ≤ βBar k ω ∧ βBar k ω ≤ 1 := by
      filter_upwards [hζ_ge k, hζ_le1 k] with ω hζ0 hζ1
      rw [hβ_def k ω]
      have hpi := piThreshold_pos_and_le_one ηβ (α k) H (θBar k ω) m
      have hν0 : 0 ≤ ν k := (hν_pos k).le
      exact ⟨le_min (mul_nonneg hν0 (hpi.1.le.trans hζ0))
        (mul_nonneg hν0 (add_nonneg hpi.1.le (hmu_nn k))),
        (min_le_left _ _).trans
          ((mul_le_of_le_one_left (hpi.1.le.trans hζ0) (hν_hi k)).trans hζ1)⟩
    have hβ_lo : (fun ω ↦ ν k * πLow ω) ≤ᵐ[μ] βBar k := by
      filter_upwards [hstep_bds k] with ω ⟨hb_lo, _, hpi_lo, _⟩
      dsimp only [πLow]
      split_ifs with hk
      · exact (mul_le_mul_of_nonneg_left hpi_lo (hν_pos k).le).trans hb_lo
      · exact hb_lo
    have hβ_hi : βBar k ≤ᵐ[μ] fun ω ↦ ν k * πHigh ω := by
      filter_upwards [hstep_bds k] with ω ⟨_, hb_hi, _, hpi_hi⟩
      dsimp only [πHigh]
      split_ifs with hk
      · exact hb_hi.trans (mul_le_mul_of_nonneg_left (by linarith [hmu_le1 k]) (hν_pos k).le)
      · exact hb_hi
    have hπLow_ge : ∀ᵐ ω ∂μ, πl ≤ πLow ω := by
      filter_upwards [hstep_bds k] with ω ⟨_, _, hpi_lo, _⟩
      dsimp only [πLow]
      split_ifs with hk
      · exact le_rfl
      · exact hpi_lo
    have hπHigh_le : ∀ᵐ ω ∂μ, πHigh ω ≤ πu + 1 := by
      filter_upwards [hstep_bds k] with ω ⟨_, _, _, hpi_hi⟩
      dsimp only [πHigh]
      split_ifs with hk
      · exact le_rfl
      · linarith [hmu_le1 k]
    have hπGap : ∀ᵐ ω ∂μ, πHigh ω - πLow ω ≤ cμ k :=
      ae_of_all _ fun ω ↦ by dsimp only [πLow, πHigh, cμ]; split_ifs with hk <;> linarith
    have hπLow_meas : StronglyMeasurable[ℱ k] πLow := by
      dsimp only [πLow]
      split_ifs with hk
      · exact stronglyMeasurable_const
      · exact hN_meas k (Nat.lt_of_not_ge hk)
    have hπHigh_meas : StronglyMeasurable[ℱ k] πHigh := by
      dsimp only [πHigh]
      split_ifs with hk
      · exact stronglyMeasurable_const
      · exact (hN_meas k (Nat.lt_of_not_ge hk)).add stronglyMeasurable_const
    have hπLow_bdd : ∃ C : ℝ, ∀ ω, ‖πLow ω‖ ≤ C := by
      refine ⟨max |πl| 1, fun ω ↦ ?_⟩
      dsimp only [πLow]
      split_ifs with hk
      · exact le_max_left _ _
      · have hpi := piThreshold_pos_and_le_one ηβ (α k) H (θBar k ω) m
        rw [Real.norm_of_nonneg hpi.1.le]; exact hpi.2.trans (le_max_right _ _)
    have hπHigh_bdd : ∃ C : ℝ, ∀ ω, ‖πHigh ω‖ ≤ C := by
      refine ⟨max |πu + 1| (1 + mu k), fun ω ↦ ?_⟩
      dsimp only [πHigh]
      split_ifs with hk
      · exact le_max_left _ _
      · have hpi := piThreshold_pos_and_le_one ηβ (α k) H (θBar k ω) m
        rw [Real.norm_of_nonneg (add_nonneg hpi.1.le (hmu_nn k))]
        exact (by linarith [hpi.2] :
          piThreshold ηβ (α k) H (θBar k ω) m + mu k ≤ 1 + mu k).trans (le_max_right _ _)
    have hrhs_eq : (fun ω ↦ meritFun r c (x k ω) (θBar k ω) -
        meritFun r c (x k ω + βBar k ω • dBar k ω) (θBar k ω)) =
        fun ω ↦ meritFun r c (x k ω) (θBar k ω) - meritFun r c (x (k + 1) ω) (θBar k ω) := by
      ext ω; rw [hstep k ω]
    have hmerit_diff_int : Integrable
        (fun ω ↦ meritFun r c (x k ω) (θBar k ω) -
          meritFun r c (x k ω + βBar k ω • dBar k ω) (θBar k ω)) μ := by
      rw [hrhs_eq]; exact (hmerit_int k).sub (hmerit_next_int k)
    have hdec := eqcons_condExp_merit_decrease_le (ℱ.le k) hr hlip.continuous
      (hα₀ := hα₀) (hα₀α := hα_mono (Nat.zero_le k))
      (hρα := hρα.trans (hα_mono (Nat.zero_le k))) hηβ1.le (hν_pos k).le hπl_pos.le
      (hπl_pos.le.trans hπl_le_πu) (hM_nn k) (hcμ_nn k)
      (hg_mem k) (hsto k) (htrue k) (hls k) (hd_bdd k) hβ_range hβ_lo hβ_hi hπLow_ge hπHigh_le
      hπGap (hd_meas k) (hg_meas k) hπLow_meas hπHigh_meas hπLow_bdd hπHigh_bdd
      (hg_int k) (hgBar_int k) (hinner_int k) (hcross_int k) (hnorm_d_int k)
      (hg1_int k) (hg2_int k) (hd1_int k) (hd2_int k) (hdBar2_int k) hmerit_diff_int
      (hunbiased k) (hvar k)
    simpa only [hrhs_eq] using hdec
  obtain ⟨Mφ, _, htele⟩ := eqcons_telescoping_merit_bound hC hC_ne hlip.continuous hc hθ₀.le
    hx_mem hθ_lo hθU_bdd hθ_mono hθ_int hmerit_int hmerit_next_int hdBar2_int hstep_dec
  have hpart : ∀ k : ℕ,
      ∑ i ∈ range k, ∫ ω, ‖dBar i ω‖ ^ 2 ∂μ ≤
        (Mφ + c_d * ∑' i, cμ i * Real.sqrt (M i) + c2 * ∑' i, M i) / (c1 * cν) := fun k ↦ by
    have hk := htele k
    have hsum_int : ∫ ω, (c1 * ∑ i ∈ range k, ν i * ‖dBar i ω‖ ^ 2) ∂μ =
        ∑ i ∈ range k, c1 * ν i * (∫ ω, ‖dBar i ω‖ ^ 2 ∂μ) := by
      rw [integral_const_mul, integral_range_sum_real k (f := fun i ω ↦ ν i * ‖dBar i ω‖ ^ 2)
        (fun i ↦ (hdBar2_int i).const_mul (ν i)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]; ring
    rw [hsum_int] at hk
    have hlo : c1 * cν * ∑ i ∈ range k, ∫ ω, ‖dBar i ω‖ ^ 2 ∂μ ≤
        ∑ i ∈ range k, c1 * ν i * (∫ ω, ‖dBar i ω‖ ^ 2 ∂μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hν_lo i) hc1.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum1 : ∑ i ∈ range k, ν i * cμ i * Real.sqrt (M i) ≤
        ∑' i, cμ i * Real.sqrt (M i) :=
      (Finset.sum_le_sum fun i _ ↦ by
        have hle := mul_le_of_le_one_left (mul_nonneg (hcμ_nn i) (Real.sqrt_nonneg (M i)))
          (hν_hi i)
        linarith).trans
        (hsum_cμ.sum_le_tsum (range k) fun i _ ↦ mul_nonneg (hcμ_nn i) (Real.sqrt_nonneg (M i)))
    have hsum2 : ∑ i ∈ range k, ν i * M i ≤ ∑' i, M i :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hM_nn i) (hν_hi i)).trans
        (hsum_M.sum_le_tsum (range k) fun i _ ↦ hM_nn i)
    rw [le_div_iff₀' (mul_pos hc1 hcν)]
    linarith [mul_le_mul_of_nonneg_left hsum1 hc_d, mul_le_mul_of_nonneg_left hsum2 hc2]
  have hsum_dBar2 : Summable (fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) :=
    summable_of_sum_range_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hpart
  have hjensen : ∀ k, ∫ ω, ‖dBar k ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) := fun k ↦ by
    have hce := condExp_sq_ge_sq_condExp (m₀ := ⊥) bot_le (hdBar1_int k) (hdBar2_int k)
    rw [condExp_bot (fun ω ↦ ‖dBar k ω‖), condExp_bot (fun ω ↦ ‖dBar k ω‖ ^ 2)] at hce
    exact Real.le_sqrt_of_sq_le hce.exists.choose_spec
  have hlim_dBar1 : Tendsto (fun k ↦ ∫ ω, ‖dBar k ω‖ ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hjensen ?_
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsum_dBar2.tendsto_atTop_zero
  have hae_dBar : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ dBar k ω) atTop (𝓝 0) :=
    ae_tendsto_zero_of_summable_integral_sq hdBar2_int hsum_dBar2
  have hsum_gerr2 : Summable (fun k ↦ ∫ ω, ‖gBar k ω - g k ω‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      hsum_M
    have hle := integral_mono_ae integrable_condExp (integrable_const (M k)) (hvar k)
    rwa [integral_condExp (ℱ.le k), integral_const, probReal_univ, one_smul] at hle
  have hae_gerr : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ gBar k ω - g k ω) atTop (𝓝 0) :=
    ae_tendsto_zero_of_summable_integral_sq hg2_int hsum_gerr2
  refine ⟨hsum_dBar2, hlim_dBar1, ?_⟩
  filter_upwards [hae_dBar, hae_gerr, ae_all_iff.mpr hlamU_bdd, ae_all_iff.mpr hx_mem,
    ae_all_iff.mpr hg_mem, ae_all_iff.mpr hsto] with
    ω hdBar_lim hgerr_lim hlam_ω hx_all hg_all hsto_all xbar hcluster
  exact eqcons_clusterPt_isEqConsKKTPoint hC hlip hc hα_nn hα_upper
    (x := fun k ↦ x k ω) (g := fun k ↦ g k ω) (gBar := fun k ↦ gBar k ω)
    (dBar := fun k ↦ dBar k ω) (vBar := fun k ↦ vBar k ω) (lamBar := fun k ↦ lamBar k ω)
    hx_all hg_all hsto_all ⟨_, hlam_ω⟩ hdBar_lim hgerr_lim hcluster

end EqConsConvergence

end Papers.arxiv_2304_04380
