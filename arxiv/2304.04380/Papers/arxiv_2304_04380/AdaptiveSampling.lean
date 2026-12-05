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

public import Papers.arxiv_2304_04380.LineSearchSQP

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Adaptive Sampling Stochastic SQP (Section 5)

Formalization of Section 5 (`Sections_journal/Adaptive_sampling.tex`) of `arXiv:2304.04380v1`:

1. **Adaptive sampling expected merit decrease (Lemma 5.1,
   `lem:sto-eqcons-exp-decrease-adaptive`)**:
   algebraic expansion identity `Papers.«arxiv-2304.04380».cPhiAdaptive_eq_expanded`,
   conditional expected merit decrease under Assumption 5.1
   (`E_k[‖gBar_k - g_k‖^2] ≤ η α_k ‖d_k‖^2`), and strict decrease on `{d_k ≠ 0}` when
   `0 < c_φ' < cPhiAdaptive` and `0 < ν_k`.
2. **Adaptive sampling almost-sure KKT convergence (Theorem 5.2, `thm:sto-eqcons-convg-adaptive`)**:
   end-to-end convergence theorem wired through Lemma 4.7 (`eqcons_step_size_bounds`),
   Lemma 5.1 (`adaptive_condExp_merit_decrease_le`), Lemma 4.5 (`eqcons_condExp_dir_diff_le`),
   Robbins–Siegmund supermartingale convergence (Lemma 3.7, `supermartingale_convergence_lemma`),
   and `eqcons_clusterPt_isEqConsKKTPoint` for the nonnegative Lyapunov process
   `V_k = (φ(x_k, θBar_k) - r_min) + M_c (θ_u - θBar_k)`.
3. **Unbiased sample-variance estimator (eq. 5.6, `imp:sto-eqcons-gk-norm`)**:
   for `N ≥ 2` pairwise uncorrelated `L²` random vectors `G_1, ..., G_N` with common mean `g` and
   sample mean `GBar = (1 / N) ∑_i G_i`, the sample variance of the mean
   `(1 / ((N - 1) * N)) * ∑_i ‖G_i - GBar‖^2` is an unbiased estimator of `E[‖GBar - g‖^2]`.

## Main declarations

* `Papers.«arxiv-2304.04380».cPhiAdaptive_eq_expanded`: algebraic identity for the adaptive
  decrease constant (eqs. 5.2, 5.5–5.6).
* `Papers.«arxiv-2304.04380».adaptive_condExp_merit_decrease_le`,
  `Papers.«arxiv-2304.04380».adaptive_condExp_merit_decrease_strict_of_ne_zero`: Lemma 5.1
  (`lem:sto-eqcons-exp-decrease-adaptive`).
* `Papers.«arxiv-2304.04380».adaptive_sqp_convergence`: repaired Theorem 5.2
  (`thm:sto-eqcons-convg-adaptive`).
* `Papers.«arxiv-2304.04380».sampleMeanVariance_unbiased`: unbiasedness of the sample variance
  estimator in eq. (5.6) (`imp:sto-eqcons-gk-norm`).

## Source correspondence

Anchored to `Sections_journal/Adaptive_sampling.tex`
(`arXiv:2304.04380v1`):

* `\label{eqn:sto-eqcons-exp-decrease-adaptive-1}`: `cPhiAdaptive` (in `Defs.lean`).
* `\label{lem:sto-eqcons-exp-decrease-adaptive}`: `adaptive_condExp_merit_decrease_le`.
* `\label{thm:sto-eqcons-convg-adaptive}`: `adaptive_sqp_convergence`.
* `\label{imp:sto-eqcons-gk-norm}` (line 95): `sampleMeanVariance_unbiased`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv-2304.04380/ErrataCounterexamples.lean`
for the compiled-source strict-`>` boundary case at `d_k = 0` in Lemma 5.2 and the
`\limsup ν_k > 0` vs `\liminf ν_k > 0` hypothesis in Theorem 5.3.
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Gradient

/-! ### 1. Adaptive Sampling Expected Merit Decrease (Lemma 5.1) -/

section AdaptiveDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Algebraic identity matching equations (5.5)–(5.6) in the proof of Lemma 5.1:
with `c_{1k} = (1 - ηβ) * (α / 2) * πl` and `c_{2k} = (α^2 + 1) / (2 α^2) * (πu + 1)`,
`c_{1k} (1 - 2 √(η / α)) - c_μ √(η α) - c_{2k} η α = cPhiAdaptive ηβ πl πu η α cμ`. -/
theorem cPhiAdaptive_eq_expanded {ηβ πl πu η α cμ : ℝ} (hη : 0 ≤ η) (hα : 0 < α) :
    ((1 - ηβ) * (α / 2) * πl) * (1 - 2 * Real.sqrt (η / α)) -
        cμ * Real.sqrt (η * α) -
        ((α ^ 2 + 1) / (2 * α ^ 2) * (πu + 1)) * (η * α) =
      cPhiAdaptive ηβ πl πu η α cμ := by
  rw [cPhiAdaptive_def]
  have hsqrt : α * Real.sqrt (η / α) = Real.sqrt (η * α) := by
    rw [Real.sqrt_div hη, Real.sqrt_mul hη]
    have hpos : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [hpos]
    rw [Real.sq_sqrt hα.le]
    ring
  have hterm1 : (1 - ηβ) * (α / 2) * πl * (1 - 2 * Real.sqrt (η / α)) =
      (1 - ηβ) * πl * (α / 2) - (1 - ηβ) * πl * Real.sqrt (η * α) := by
    have h1 : α / 2 * (2 * Real.sqrt (η / α)) = α * Real.sqrt (η / α) := by ring
    calc (1 - ηβ) * (α / 2) * πl * (1 - 2 * Real.sqrt (η / α))
        = (1 - ηβ) * πl * (α / 2) - (1 - ηβ) * πl * (α / 2 * (2 * Real.sqrt (η / α))) := by ring
      _ = (1 - ηβ) * πl * (α / 2) - (1 - ηβ) * πl * Real.sqrt (η * α) := by rw [h1, hsqrt]
  have hterm3 : (α ^ 2 + 1) / (2 * α ^ 2) * (πu + 1) * (η * α) =
      η * (πu + 1) * (α / 2) + 1 / (2 * α) * (πu + 1) * η := by
    field_simp [hα.ne']
  rw [hterm1, hterm3]
  ring

/-- **Lemma 5.1 (`lem:sto-eqcons-exp-decrease-adaptive`)**: under Assumption 5.1
(`μ[‖gBar - g‖^2 | m₀] ≤ᵐ[μ] η * α * ‖d‖^2`), together with the standing hypotheses of Lemma 4.9
and `πHigh - πLow ≤ cμ` a.e.,
`μ[meritFun r c x θBar - meritFun r c (x + βBar • dBar) θBar | m₀] ≥
  cPhiAdaptive ηβ πl πu η α cμ * ν * ‖d‖^2` almost everywhere. -/
theorem adaptive_condExp_merit_decrease_le [FiniteDimensional ℝ E] {m : ℕ}
    (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ}
    {ρ α ηβ ν πl πu η cμ : ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hρα : ρ ≤ α) (hα : 0 < α) (hηβ1 : ηβ ≤ 1)
    (hν0 : 0 ≤ ν) (hπl0 : 0 ≤ πl) (hπu0 : 0 ≤ πu) (hη : 0 ≤ η)
    {x g gBar d dBar v vBar : Ω → E} {lam lamBar : Ω → Fin m → ℝ}
    {θBar βBar πLow πHigh : Ω → ℝ}
    (hg : ∀ᵐ ω ∂μ, g ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x ω))
    (hsto : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (gBar ω) α (dBar ω) (lamBar ω) (vBar ω))
    (htrue : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (g ω) α (d ω) (lam ω) (v ω))
    (hls : ∀ᵐ ω ∂μ, LineSearchCond c (x ω) (dBar ω) (lamBar ω) (θBar ω) α ηβ (βBar ω))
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
    (hd_norm2_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) μ)
    (hd_diff_prod_int : Integrable (fun ω ↦ ‖dBar ω - d ω‖ * ‖d ω‖) μ)
    (hdBar2_int : Integrable (fun ω ↦ ‖dBar ω‖ ^ 2) μ)
    (hmerit_diff_int : Integrable
      (fun ω ↦ meritFun r c (x ω) (θBar ω) - meritFun r c (x ω + βBar ω • dBar ω) (θBar ω)) μ)
    (hunbiased : μ[gBar | m₀] =ᵐ[μ] g)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun ω ↦ η * α * ‖d ω‖ ^ 2) :
    (fun ω ↦ cPhiAdaptive ηβ πl πu η α cμ * ν * ‖d ω‖ ^ 2) ≤ᵐ[μ]
      μ[fun ω ↦ meritFun r c (x ω) (θBar ω) -
        meritFun r c (x ω + βBar ω • dBar ω) (θBar ω) | m₀] := by
  let M : Ω → ℝ := fun ω ↦ η * α * ‖d ω‖ ^ 2
  have hgen := eqcons_condExp_merit_decrease_general (M := M) hm hr hcont hρα hα hηβ1 hν0 hπu0
    hg hsto htrue hls hβ_range hβ_lo hβ_hi hπLow_ge hπHigh_le hd_meas hg_meas hπLow_meas
    hπHigh_meas hπLow_bdd hπHigh_bdd hg_int hgBar_int hinner_int hcross_int hnorm_d_int hg1_int
    hg2_int hd1_int hd2_int hdBar2_int hmerit_diff_int hunbiased hvar
  have hd_diff_ce := (eqcons_condExp_dir_diff_le (M := M) hm hα hsto htrue hg1_int hg2_int hd1_int
    hd2_int hvar).1
  have hdBar2_pt : (fun ω ↦ ‖d ω‖ ^ 2 - 2 * (‖dBar ω - d ω‖ * ‖d ω‖)) ≤ᵐ[μ]
      fun ω ↦ ‖dBar ω‖ ^ 2 := ae_of_all _ fun ω ↦ by
    have hrew : dBar ω = d ω + (dBar ω - d ω) := by abel
    have hnorm_sq : ‖dBar ω‖ ^ 2 = ‖d ω‖ ^ 2 + 2 * ⟪d ω, dBar ω - d ω⟫_ℝ + ‖dBar ω - d ω‖ ^ 2 := by
      conv_lhs => rw [hrew]
      rw [norm_add_sq_real]
    have hcs : -(‖dBar ω - d ω‖ * ‖d ω‖) ≤ ⟪d ω, dBar ω - d ω⟫_ℝ := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm (d ω) (dBar ω - d ω))).1
      linarith
    nlinarith [sq_nonneg ‖dBar ω - d ω‖]
  have hdBar2_mono : μ[fun ω ↦ ‖d ω‖ ^ 2 - 2 * (‖dBar ω - d ω‖ * ‖d ω‖) | m₀] ≤ᵐ[μ]
      μ[fun ω ↦ ‖dBar ω‖ ^ 2 | m₀] :=
    condExp_mono (hd_norm2_int.sub (hd_diff_prod_int.const_mul 2)) hdBar2_int hdBar2_pt
  have hce_sub := condExp_sub hd_norm2_int (hd_diff_prod_int.const_mul 2) m₀
  have hce_d2 : μ[fun ω ↦ ‖d ω‖ ^ 2 | m₀] = fun ω ↦ ‖d ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm (hd_meas.norm.pow 2) hd_norm2_int
  have hce_2mul : μ[fun ω ↦ 2 * (‖dBar ω - d ω‖ * ‖d ω‖) | m₀] =ᵐ[μ]
      (2 : ℝ) • μ[fun ω ↦ ‖dBar ω - d ω‖ * ‖d ω‖ | m₀] :=
    condExp_smul (2 : ℝ) _ m₀
  have hce_pull : μ[fun ω ↦ ‖dBar ω - d ω‖ * ‖d ω‖ | m₀] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ‖dBar ω' - d ω'‖ | m₀] ω * ‖d ω‖ := by
    have hcomm : (fun ω ↦ ‖dBar ω - d ω‖ * ‖d ω‖) = (fun ω ↦ ‖d ω‖) * (fun ω ↦ ‖dBar ω - d ω‖) := by
      ext ω; simp [mul_comm]
    rw [hcomm]
    have hint' : Integrable ((fun ω ↦ ‖d ω‖) * (fun ω ↦ ‖dBar ω - d ω‖)) μ := by
      simpa only [← hcomm] using hd_diff_prod_int
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hd_meas.norm hint' hd1_int] with ω hω
    simpa [mul_comm] using hω
  have hsqrtM : ∀ ω, Real.sqrt (M ω) = Real.sqrt (η * α) * ‖d ω‖ := fun ω ↦ by
    dsimp only [M]; rw [Real.sqrt_mul (mul_nonneg hη hα.le), Real.sqrt_sq (norm_nonneg _)]
  have hdBar2_lb : (fun ω ↦ (1 - 2 * Real.sqrt (η / α)) * ‖d ω‖ ^ 2) ≤ᵐ[μ]
      μ[fun ω ↦ ‖dBar ω‖ ^ 2 | m₀] := by
    have hratio : α⁻¹ * Real.sqrt (η * α) = Real.sqrt (η / α) := by
      rw [Real.sqrt_div hη, Real.sqrt_mul hη]
      field_simp [hα.ne', (Real.sqrt_pos.mpr hα).ne']
      rw [Real.sq_sqrt hα.le]; ring
    filter_upwards [hdBar2_mono, hce_sub, hce_2mul, hce_pull, hd_diff_ce] with
      ω hmo hs h2 hp hdd
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmo hs h2 hp hdd ⊢
    rw [show (fun ω' ↦ ‖d ω'‖ ^ 2 - 2 * (‖dBar ω' - d ω'‖ * ‖d ω'‖)) =
      (fun ω' ↦ ‖d ω'‖ ^ 2) - fun ω' ↦ 2 * (‖dBar ω' - d ω'‖ * ‖d ω'‖) from rfl,
      hs, hce_d2, h2, hp] at hmo
    have hbound : μ[fun ω' ↦ ‖dBar ω' - d ω'‖ | m₀] ω * ‖d ω‖ ≤
        Real.sqrt (η / α) * ‖d ω‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hdd (norm_nonneg (d ω))
      rw [hsqrtM] at h1
      have h2' : α⁻¹ * (Real.sqrt (η * α) * ‖d ω‖) * ‖d ω‖ = Real.sqrt (η / α) * ‖d ω‖ ^ 2 := by
        calc α⁻¹ * (Real.sqrt (η * α) * ‖d ω‖) * ‖d ω‖
            = (α⁻¹ * Real.sqrt (η * α)) * (‖d ω‖ * ‖d ω‖) := by ring
          _ = Real.sqrt (η / α) * ‖d ω‖ ^ 2 := by rw [hratio, sq]
      linarith
    linarith
  have hc1_nn : 0 ≤ (1 - ηβ) * (α / 2) * ν * πl := by
    have : 0 ≤ 1 - ηβ := sub_nonneg.mpr hηβ1; positivity
  filter_upwards [hgen, hdBar2_lb, hπGap] with ω hω hd2ω hgap
  have hterm1 : (1 - ηβ) * (α / 2) * ν * πl * ((1 - 2 * Real.sqrt (η / α)) * ‖d ω‖ ^ 2) ≤
      (1 - ηβ) * (α / 2) * ν * πl * μ[fun ω' ↦ ‖dBar ω'‖ ^ 2 | m₀] ω :=
    mul_le_mul_of_nonneg_left hd2ω hc1_nn
  have hterm2 : (πHigh ω - πLow ω) * ν * Real.sqrt (M ω) * ‖d ω‖ ≤
      cμ * ν * Real.sqrt (η * α) * ‖d ω‖ ^ 2 := by
    rw [hsqrtM]
    have hmul := mul_le_mul_of_nonneg_right hgap
      (by positivity : 0 ≤ ν * Real.sqrt (η * α) * ‖d ω‖ ^ 2)
    linarith [show (πHigh ω - πLow ω) * ν * (Real.sqrt (η * α) * ‖d ω‖) * ‖d ω‖ =
      (πHigh ω - πLow ω) * (ν * Real.sqrt (η * α) * ‖d ω‖ ^ 2) by ring]
  have hexp := cPhiAdaptive_eq_expanded (ηβ := ηβ) (πl := πl) (πu := πu) (cμ := cμ) hη hα
  have hlhs_eq :
      (1 - ηβ) * (α / 2) * ν * πl * ((1 - 2 * Real.sqrt (η / α)) * ‖d ω‖ ^ 2) -
        cμ * ν * Real.sqrt (η * α) * ‖d ω‖ ^ 2 -
        ((α ^ 2 + 1) / (2 * α ^ 2) * (πu + 1)) * ν * M ω =
      cPhiAdaptive ηβ πl πu η α cμ * ν * ‖d ω‖ ^ 2 := by
    rw [← hexp]; dsimp only [M]; ring
  linarith

/-- Strict adaptive conditional merit decrease on the non-stationary event `{ω | d ω ≠ 0}`
for any `cφ' < cPhiAdaptive ηβ πl πu η α cμ` and `0 < ν` (matching the sharp repaired form of
eq. (5.3) in `README.md#formalization-notes`). -/
theorem adaptive_condExp_merit_decrease_strict_of_ne_zero [FiniteDimensional ℝ E] {m : ℕ}
    (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ}
    {ρ α ηβ ν πl πu η cμ cφ' : ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hρα : ρ ≤ α) (hα : 0 < α) (hηβ1 : ηβ ≤ 1)
    (hν : 0 < ν) (hπl0 : 0 ≤ πl) (hπu0 : 0 ≤ πu) (hη : 0 ≤ η)
    (hcφ' : cφ' < cPhiAdaptive ηβ πl πu η α cμ)
    {x g gBar d dBar v vBar : Ω → E} {lam lamBar : Ω → Fin m → ℝ}
    {θBar βBar πLow πHigh : Ω → ℝ}
    (hg : ∀ᵐ ω ∂μ, g ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x ω))
    (hsto : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (gBar ω) α (dBar ω) (lamBar ω) (vBar ω))
    (htrue : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (g ω) α (d ω) (lam ω) (v ω))
    (hls : ∀ᵐ ω ∂μ, LineSearchCond c (x ω) (dBar ω) (lamBar ω) (θBar ω) α ηβ (βBar ω))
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
    (hd_norm2_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) μ)
    (hd_diff_prod_int : Integrable (fun ω ↦ ‖dBar ω - d ω‖ * ‖d ω‖) μ)
    (hdBar2_int : Integrable (fun ω ↦ ‖dBar ω‖ ^ 2) μ)
    (hmerit_diff_int : Integrable
      (fun ω ↦ meritFun r c (x ω) (θBar ω) - meritFun r c (x ω + βBar ω • dBar ω) (θBar ω)) μ)
    (hunbiased : μ[gBar | m₀] =ᵐ[μ] g)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun ω ↦ η * α * ‖d ω‖ ^ 2) :
    ∀ᵐ ω ∂μ, d ω ≠ 0 →
      cφ' * ν * ‖d ω‖ ^ 2 <
        μ[fun ω' ↦ meritFun r c (x ω') (θBar ω') -
          meritFun r c (x ω' + βBar ω' • dBar ω') (θBar ω') | m₀] ω := by
  have hle := adaptive_condExp_merit_decrease_le hm hr hcont hρα hα hηβ1 hν.le hπl0 hπu0 hη
    hg hsto htrue hls hβ_range hβ_lo hβ_hi hπLow_ge hπHigh_le hπGap hd_meas hg_meas hπLow_meas
    hπHigh_meas hπLow_bdd hπHigh_bdd hg_int hgBar_int hinner_int hcross_int hnorm_d_int hg1_int
    hg2_int hd1_int hd2_int hd_norm2_int hd_diff_prod_int hdBar2_int hmerit_diff_int hunbiased hvar
  filter_upwards [hle] with ω hω hd_ne
  have hd_pos : 0 < ν * ‖d ω‖ ^ 2 := mul_pos hν (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  have hlt : cφ' * (ν * ‖d ω‖ ^ 2) < cPhiAdaptive ηβ πl πu η α cμ * (ν * ‖d ω‖ ^ 2) :=
    mul_lt_mul_of_pos_right hcφ' hd_pos
  linarith

end AdaptiveDecrease

/-! ### 2. Global Almost-Sure KKT Convergence for Adaptive Sampling (Theorem 5.2) -/

section AdaptiveConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem 5.2 (`thm:sto-eqcons-convg-adaptive`, repaired)**: under the adaptive variance
condition `μ[‖gBar_k - g_k‖^2 | ℱ_k] ≤ η α_k ‖d_k‖^2`, uniform positive lower bounds
`0 < c_ν ≤ ν_k` (replacing the printed `\limsup ν_k > 0`) and `0 < c_φ ≤ cPhiAdaptive_k`,
bounded `α_k ∈ [α(0), ηα ρ]` (`0 < α(0)`), and bounded penalty updates `θBar_k ≤ θU`,
Algorithm 2 satisfies:
1. `∀ᵐ ω ∂μ, Summable (fun k ↦ ‖d k ω‖ ^ 2)`,
2. `Summable (fun k ↦ ∫ ω, ‖d k ω‖ ^ 2 ∂μ)` and `Summable (fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ)`,
3. With probability 1, every accumulation point of `{x_k}` is a KKT point of
   `\min_{x ∈ C, c(x) = 0} r(x)`. -/
theorem adaptive_sqp_convergence [IsProbabilityMeasure μ] {m : ℕ}
    {ℱ : Filtration ℕ mΩ} {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ}
    {L : ℝ≥0} {H ρ ηα ηβ γ η θ₀ θU cν cφ : ℝ} {N : ℕ}
    (hC : IsCompact C) (hC_ne : C.Nonempty)
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r)
    (hlip : LipschitzWith L r)
    (hc : HasLipschitzGradOn H C c)
    {α ν mu : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα_mono : Monotone α) (hρα : ρ ≤ α 0) (hα_upper : ∀ k, α k ≤ ηα * ρ)
    (hηβ0 : 0 < ηβ) (hηβ1 : ηβ ≤ 1) (hη : 0 ≤ η)
    (hθ₀ : 0 < θ₀) (hθU : θ₀ ≤ θU)
    (hcν : 0 < cν) (hν_lo : ∀ k, cν ≤ ν k) (hν_hi : ∀ k, ν k ≤ 1)
    (hmu_nn : ∀ k, 0 ≤ mu k) (hmu_le1 : ∀ k, mu k ≤ 1)
    (hcφ : 0 < cφ)
    (hcφ_le : let πl := piThreshold ηβ (α 0) H θU m; let πu := piThreshold ηβ (ηα * ρ) H θ₀ m;
      ∀ k, cφ ≤ cPhiAdaptive ηβ πl πu η (α k) (if k ≤ N then πu + 1 - πl else mu k))
    {x g gBar d dBar v vBar : ℕ → Ω → E}
    {lam lamBar : ℕ → Ω → Fin m → ℝ} {θBar ζBar βBar : ℕ → Ω → ℝ}
    (hstep : ∀ k ω, x (k + 1) ω = x k ω + βBar k ω • dBar k ω)
    (hg_mem : ∀ k, ∀ᵐ ω ∂μ, g k ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x k ω))
    (hsto : ∀ k, ∀ᵐ ω ∂μ,
      IsEqConsSubproblemKKT c C (x k ω) (gBar k ω) (α k) (dBar k ω) (lamBar (k + 1) ω)
        (vBar k ω))
    (htrue : ∀ k, ∀ᵐ ω ∂μ,
      IsEqConsSubproblemKKT c C (x k ω) (g k ω) (α k) (d k ω) (lam (k + 1) ω) (v k ω))
    (hθ0_lo : ∀ᵐ ω ∂μ, θ₀ ≤ θBar 0 ω)
    (hθ_hi : ∀ k, ∀ᵐ ω ∂μ, θBar k ω ≤ θU)
    (hθ_rec : ∀ k, ∀ᵐ ω ∂μ, θBar (k + 1) ω = max (θBar k ω) (‖lamBar (k + 1) ω‖ + γ))
    (hζ_ge : ∀ k, ∀ᵐ ω ∂μ, piThreshold ηβ (α k) H (θBar k ω) m ≤ ζBar k ω)
    (hζ_le1 : ∀ k, ∀ᵐ ω ∂μ, ζBar k ω ≤ 1)
    (hβ_def : ∀ k ω, βBar k ω =
      min (ν k * ζBar k ω) (ν k * (piThreshold ηβ (α k) H (θBar k ω) m + mu k)))
    (hls : ∀ k, ∀ᵐ ω ∂μ,
      LineSearchCond c (x k ω) (dBar k ω) (lamBar (k + 1) ω) (θBar k ω) (α k) ηβ (βBar k ω))
    (hπ_stab : ∀ k > N,
      StronglyMeasurable[ℱ k] (fun ω ↦ piThreshold ηβ (α k) H (θBar k ω) m))
    (hmerit_adp : StronglyAdapted ℱ (fun k ω ↦ meritFun r c (x k ω) (θBar k ω)))
    (hθ_adp : StronglyAdapted ℱ θBar)
    (hd_adp : StronglyAdapted ℱ d)
    (hg_meas : ∀ k, StronglyMeasurable[ℱ k] (g k))
    (hg_int : ∀ k, Integrable (g k) μ)
    (hgBar_int : ∀ k, Integrable (gBar k) μ)
    (hinner_int : ∀ k, Integrable (fun ω ↦ ⟪g k ω - gBar k ω, d k ω⟫_ℝ) μ)
    (hcross_int : ∀ k, Integrable (fun ω ↦ βBar k ω * ⟪g k ω - gBar k ω, d k ω⟫_ℝ) μ)
    (hnorm_d_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖ * ‖d k ω‖) μ)
    (hθ_int : ∀ k, Integrable (θBar k) μ)
    (hmerit_int : ∀ k, Integrable (fun ω ↦ meritFun r c (x k ω) (θBar k ω)) μ)
    (hmerit_next_int : ∀ k, Integrable (fun ω ↦ meritFun r c (x (k + 1) ω) (θBar k ω)) μ)
    (hd2_int : ∀ k, Integrable (fun ω ↦ ‖d k ω‖ ^ 2) μ)
    (hdBar2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω‖ ^ 2) μ)
    (hdiff2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖ ^ 2) μ)
    (hg1_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖) μ)
    (hg2_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2) μ)
    (hd1_diff_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖) μ)
    (hd_diff_prod_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖ * ‖d k ω‖) μ)
    (hunbiased : ∀ k, μ[gBar k | ℱ k] =ᵐ[μ] g k)
    (hvar : ∀ k, μ[fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ η * α k * ‖d k ω‖ ^ 2) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ ‖d k ω‖ ^ 2)) ∧
    Summable (fun k ↦ ∫ ω, ‖d k ω‖ ^ 2 ∂μ) ∧
    Summable (fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) ∧
    ∀ᵐ ω ∂μ, ∀ xbar : E, MapClusterPt xbar atTop (fun k ↦ x k ω) →
      IsEqConsKKTPoint r c C xbar := by
  have hH : 0 ≤ H := (hasLipschitzGradOn_iff.mp hc).1
  have hα_pos : ∀ k, 0 < α k := fun k ↦ lt_of_lt_of_le hα₀ (hα_mono (Nat.zero_le k))
  have hν_pos : ∀ k, 0 < ν k := fun k ↦ lt_of_lt_of_le hcν (hν_lo k)
  have hx_mem : ∀ k, ∀ᵐ ω ∂μ, x k ω ∈ C := fun k ↦ by
    filter_upwards [hsto k] with ω hs; exact (isEqConsSubproblemKKT_iff.mp hs).1
  have hθ_mono : ∀ k, ∀ᵐ ω ∂μ, θBar k ω ≤ θBar (k + 1) ω := fun k ↦ by
    filter_upwards [hθ_rec k] with ω hrec; rw [hrec]; exact le_max_left _ _
  have hθ_lo : ∀ k, ∀ᵐ ω ∂μ, θ₀ ≤ θBar k ω := by
    intro k; induction k with
    | zero => exact hθ0_lo
    | succ k ih => filter_upwards [ih, hθ_mono k] with ω h0 hm; exact h0.trans hm
  have hlam_bdd : ∀ᵐ ω ∂μ, ∃ lamU : ℝ, ∀ k, ‖lamBar (k + 1) ω‖ ≤ lamU := by
    filter_upwards [ae_all_iff.mpr hθ_rec, ae_all_iff.mpr hθ_hi] with ω hrec_all hhi_all
    refine ⟨θU - γ, fun k ↦ ?_⟩
    have h1 : ‖lamBar (k + 1) ω‖ + γ ≤ θBar (k + 1) ω := by
      rw [hrec_all k]; exact le_max_right _ _
    linarith [hhi_all (k + 1)]
  let πl : ℝ := piThreshold ηβ (α 0) H θU m
  let πu : ℝ := piThreshold ηβ (ηα * ρ) H θ₀ m
  let cμ : ℕ → ℝ := fun k ↦ if k ≤ N then πu + 1 - πl else mu k
  obtain ⟨⟨hπl_pos, hπl_le_πu, _⟩, hstep_bds⟩ :=
    eqcons_step_size_bounds hηβ0 hH hθ₀ hθU hα₀ hα_mono hα_upper hν_pos hmu_nn
      hθ_lo hθ_hi hζ_ge hβ_def
  have hstep_dec : ∀ k,
      (fun ω ↦ cφ * ν k * ‖d k ω‖ ^ 2) ≤ᵐ[μ]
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
      exact ⟨le_min (mul_nonneg (hν_pos k).le (hpi.1.le.trans hζ0))
        (mul_nonneg (hν_pos k).le (add_nonneg hpi.1.le (hmu_nn k))),
        (min_le_left _ _).trans
          ((mul_le_of_le_one_left (hpi.1.le.trans hζ0) (hν_hi k)).trans hζ1)⟩
    have hβ_lo : (fun ω ↦ ν k * πLow ω) ≤ᵐ[μ] βBar k := by
      filter_upwards [hstep_bds k] with ω ⟨hb_lo, _, hpi_lo, _⟩
      dsimp only [πLow]; split_ifs with hk
      · exact (mul_le_mul_of_nonneg_left hpi_lo (hν_pos k).le).trans hb_lo
      · exact hb_lo
    have hβ_hi : βBar k ≤ᵐ[μ] fun ω ↦ ν k * πHigh ω := by
      filter_upwards [hstep_bds k] with ω ⟨_, hb_hi, _, hpi_hi⟩
      dsimp only [πHigh]; split_ifs with hk
      · exact hb_hi.trans (mul_le_mul_of_nonneg_left (by linarith [hmu_le1 k]) (hν_pos k).le)
      · exact hb_hi
    have hπLow_ge : ∀ᵐ ω ∂μ, πl ≤ πLow ω := by
      filter_upwards [hstep_bds k] with ω ⟨_, _, hpi_lo, _⟩
      dsimp only [πLow]; split_ifs with hk; · exact le_rfl
      exact hpi_lo
    have hπHigh_le : ∀ᵐ ω ∂μ, πHigh ω ≤ πu + 1 := by
      filter_upwards [hstep_bds k] with ω ⟨_, _, _, hpi_hi⟩
      dsimp only [πHigh, πu]; split_ifs with hk; · exact le_rfl
      linarith [hmu_le1 k]
    have hπGap : ∀ᵐ ω ∂μ, πHigh ω - πLow ω ≤ cμ k :=
      ae_of_all _ fun ω ↦ by dsimp only [πLow, πHigh, cμ]; split_ifs with hk <;> linarith
    have hπLow_meas : StronglyMeasurable[ℱ k] πLow := by
      dsimp only [πLow]; split_ifs with hk
      · exact stronglyMeasurable_const
      · exact hπ_stab k (Nat.lt_of_not_ge hk)
    have hπHigh_meas : StronglyMeasurable[ℱ k] πHigh := by
      dsimp only [πHigh]; split_ifs with hk
      · exact stronglyMeasurable_const
      · exact (hπ_stab k (Nat.lt_of_not_ge hk)).add stronglyMeasurable_const
    have hπLow_bdd : ∃ C : ℝ, ∀ ω, ‖πLow ω‖ ≤ C := by
      refine ⟨max |πl| 1, fun ω ↦ ?_⟩; dsimp only [πLow]; split_ifs with hk
      · exact le_max_left _ _
      · have hpi := piThreshold_pos_and_le_one ηβ (α k) H (θBar k ω) m
        rw [Real.norm_of_nonneg hpi.1.le]; exact hpi.2.trans (le_max_right _ _)
    have hπHigh_bdd : ∃ C : ℝ, ∀ ω, ‖πHigh ω‖ ≤ C := by
      refine ⟨max |πu + 1| (1 + mu k), fun ω ↦ ?_⟩; dsimp only [πHigh]; split_ifs with hk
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
    have hdec := adaptive_condExp_merit_decrease_le (ℱ.le k) hr hlip.continuous
      (hρα.trans (hα_mono (Nat.zero_le k))) (hα_pos k) hηβ1 (hν_pos k).le hπl_pos.le
      (hπl_pos.le.trans hπl_le_πu) hη (hg_mem k) (hsto k) (htrue k) (hls k) hβ_range hβ_lo hβ_hi
      hπLow_ge hπHigh_le hπGap (hd_adp k) (hg_meas k) hπLow_meas hπHigh_meas hπLow_bdd hπHigh_bdd
      (hg_int k) (hgBar_int k) (hinner_int k) (hcross_int k) (hnorm_d_int k) (hg1_int k)
      (hg2_int k) (hd1_diff_int k) (hdiff2_int k) (hd2_int k) (hd_diff_prod_int k) (hdBar2_int k)
      hmerit_diff_int (hunbiased k) (hvar k)
    rw [hrhs_eq] at hdec
    filter_upwards [hdec] with ω hω
    have hle_cφ : cφ * (ν k * ‖d k ω‖ ^ 2) ≤
        cPhiAdaptive ηβ πl πu η (α k) (cμ k) * (ν k * ‖d k ω‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hcφ_le k) (mul_nonneg (hν_pos k).le (sq_nonneg _))
    linarith
  obtain ⟨xmin, _, hrmin⟩ := hC.exists_isMinOn hC_ne hlip.continuous.continuousOn
  obtain ⟨xmax, _, hMc_max⟩ := hC.exists_isMaxOn hC_ne
    (continuousOn_l1Norm_comp hc.continuousOn_coord)
  let rmin : ℝ := r xmin
  let Mc : ℝ := max (l1Norm (c xmax)) 0
  have hMc_nn : 0 ≤ Mc := le_max_right _ _
  have hMc_bound : ∀ y ∈ C, l1Norm (c y) ≤ Mc := fun y hy ↦ (hMc_max hy).trans (le_max_left _ _)
  let V : ℕ → Ω → ℝ := fun k ω ↦
    (meritFun r c (x k ω) (θBar k ω) - rmin) + Mc * (θU - θBar k ω)
  let u : ℕ → Ω → ℝ := fun k ω ↦ cφ * ν k * ‖d k ω‖ ^ 2
  have hV_adp : StronglyAdapted ℱ V := fun k ↦
    ((hmerit_adp k).sub stronglyMeasurable_const).add
      (stronglyMeasurable_const.mul (stronglyMeasurable_const.sub (hθ_adp k)))
  have hu_adp : StronglyAdapted ℱ u := fun k ↦
    stronglyMeasurable_const.mul ((hd_adp k).norm.pow 2)
  have hV_int : ∀ k, Integrable (V k) μ := fun k ↦
    ((hmerit_int k).sub (integrable_const rmin)).add
      (((integrable_const θU).sub (hθ_int k)).const_mul Mc)
  have hV_nn : ∀ k, 0 ≤ᵐ[μ] V k := fun k ↦ by
    filter_upwards [hx_mem k, hθ_lo k, hθ_hi k] with ω hxω hlo hhi
    simp only [Pi.zero_apply, V]; rw [meritFun_def]
    have h1 : rmin ≤ r (x k ω) := hrmin hxω
    have h2 : 0 ≤ θBar k ω * l1Norm (c (x k ω)) := mul_nonneg (hθ₀.le.trans hlo) (l1Norm_nonneg _)
    have h3 : 0 ≤ Mc * (θU - θBar k ω) := mul_nonneg hMc_nn (sub_nonneg.mpr hhi)
    linarith
  have hu_nn : ∀ k, 0 ≤ᵐ[μ] u k := fun k ↦ ae_of_all _ fun ω ↦ by
    simp only [Pi.zero_apply, u]; have hνk : 0 ≤ ν k := (hν_pos k).le; positivity
  have hV_step : ∀ k, μ[V (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + (0 : ℝ)) * V k ω - u k ω + 0 := by
    intro k
    have hpt_le : V (k + 1) ≤ᵐ[μ]
        fun ω ↦ V k ω - (meritFun r c (x k ω) (θBar k ω) -
          meritFun r c (x (k + 1) ω) (θBar k ω)) := by
      filter_upwards [hx_mem (k + 1), hθ_mono k] with ω hxω hmono
      dsimp only [V]
      have hpen := meritFun_sub_meritFun_param r c (x (k + 1) ω) (θBar k ω) (θBar (k + 1) ω)
      have hle := mul_le_mul_of_nonneg_left (hMc_bound (x (k + 1) ω) hxω) (sub_nonneg.mpr hmono)
      linarith
    have hdiff_int : Integrable (fun ω ↦ meritFun r c (x k ω) (θBar k ω) -
        meritFun r c (x (k + 1) ω) (θBar k ω)) μ := (hmerit_int k).sub (hmerit_next_int k)
    have hmono := condExp_mono (m := ℱ k) (hV_int (k + 1)) ((hV_int k).sub hdiff_int) hpt_le
    have hce_sub := condExp_sub (hV_int k) hdiff_int (ℱ k)
    have hce_V : μ[V k | ℱ k] = V k := condExp_of_stronglyMeasurable (ℱ.le k) (hV_adp k) (hV_int k)
    filter_upwards [hmono, hce_sub, hstep_dec k] with ω hm0 hs hdec
    simp only [Pi.sub_apply] at hm0 hs ⊢
    rw [hs, hce_V] at hm0
    dsimp only [u]; linarith
  have hrs := supermartingale_convergence_lemma (ℱ := ℱ) (μ := μ)
    (y := V) (a := fun _ _ ↦ 0) (u := u) (b := fun _ _ ↦ 0)
    hV_adp (fun _ ↦ stronglyMeasurable_const) hu_adp (fun _ ↦ stronglyMeasurable_const)
    hV_int hV_nn (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl) hu_nn (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    hV_step (ae_of_all _ fun _ ↦ summable_zero) (ae_of_all _ fun _ ↦ summable_zero)
  have hae_sum_d2 : ∀ᵐ ω ∂μ, Summable (fun k ↦ ‖d k ω‖ ^ 2) := by
    filter_upwards [hrs.1] with ω hω
    have hpos : 0 < cφ * cν := mul_pos hcφ hcν
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hω.mul_left (cφ * cν)⁻¹)
    dsimp only [u]
    have hmul : cφ * cν * ‖d k ω‖ ^ 2 ≤ cφ * ν k * ‖d k ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hν_lo k) hcφ.le) (sq_nonneg _)
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hinv
  have hE_step : ∀ k, cφ * cν * ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤ (∫ ω, V k ω ∂μ) - ∫ ω, V (k + 1) ω ∂μ := by
    intro k
    have htot := integral_mono_ae integrable_condExp
      (((hV_int k).sub ((hd2_int k).const_mul (cφ * ν k))).congr (ae_of_all _ fun ω ↦ by
        simp only [Pi.sub_apply, u]; ring)) (hV_step k)
    have hrhs : ∫ ω, ((1 + (0 : ℝ)) * V k ω - u k ω + 0) ∂μ =
        (∫ ω, V k ω ∂μ) - cφ * ν k * ∫ ω, ‖d k ω‖ ^ 2 ∂μ := by
      rw [show (fun ω ↦ (1 + (0 : ℝ)) * V k ω - u k ω + 0) =
        fun ω ↦ V k ω - (cφ * ν k) * ‖d k ω‖ ^ 2 by ext ω; dsimp only [u]; ring,
        integral_sub (hV_int k) ((hd2_int k).const_mul (cφ * ν k)), integral_const_mul]
    rw [integral_condExp (ℱ.le k), hrhs] at htot
    have hlo : cφ * cν * ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤ cφ * ν k * ∫ ω, ‖d k ω‖ ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hν_lo k) hcφ.le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hpart_d2 : ∀ k : ℕ,
      ∑ i ∈ range k, ∫ ω, ‖d i ω‖ ^ 2 ∂μ ≤ (∫ ω, V 0 ω ∂μ) / (cφ * cν) := fun k ↦ by
    rw [le_div_iff₀' (mul_pos hcφ hcν), Finset.mul_sum]
    have hsum_le : ∑ i ∈ range k, cφ * cν * ∫ ω, ‖d i ω‖ ^ 2 ∂μ ≤
        (∫ ω, V 0 ω ∂μ) - ∫ ω, V k ω ∂μ :=
      (Finset.sum_le_sum fun i _ ↦ hE_step i).trans_eq
        (Finset.sum_range_sub' (fun i ↦ ∫ ω, V i ω ∂μ) k)
    linarith [integral_nonneg_of_ae (hV_nn k)]
  have hsum_Ed2 : Summable (fun k ↦ ∫ ω, ‖d k ω‖ ^ 2 ∂μ) :=
    summable_of_sum_range_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hpart_d2
  let Bα : ℝ := max (ηα * ρ) 0
  have hsum_Eg2 : Summable (fun k ↦ ∫ ω, ‖gBar k ω - g k ω‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hsum_Ed2.mul_left (η * Bα))
    have htot := integral_mono_ae integrable_condExp ((hd2_int k).const_mul (η * α k)) (hvar k)
    rw [integral_condExp (ℱ.le k), integral_const_mul] at htot
    exact htot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hα_upper k).trans (le_max_left _ _)) hη)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsum_Ediff2 : Summable (fun k ↦ ∫ ω, ‖dBar k ω - d k ω‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hsum_Ed2.mul_left (η / α 0))
    have hce := (eqcons_condExp_dir_diff_le (ℱ.le k) (hα_pos k) (hsto k) (htrue k)
      (hg1_int k) (hg2_int k) (hd1_diff_int k) (hdiff2_int k) (hvar k)).2
    have htot := integral_mono_ae integrable_condExp
      (((hd2_int k).const_mul ((α k ^ 2)⁻¹ * (η * α k))).congr (ae_of_all _ fun ω ↦ by ring)) hce
    have hrhs : ∫ ω, (α k ^ 2)⁻¹ * (η * α k * ‖d k ω‖ ^ 2) ∂μ =
        (η / α k) * ∫ ω, ‖d k ω‖ ^ 2 ∂μ := by
      rw [show (fun ω ↦ (α k ^ 2)⁻¹ * (η * α k * ‖d k ω‖ ^ 2)) =
        fun ω ↦ (η / α k) * ‖d k ω‖ ^ 2 by ext ω; field_simp [(hα_pos k).ne'], integral_const_mul]
    rw [integral_condExp (ℱ.le k), hrhs] at htot
    exact htot.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hη hα₀ (hα_mono (Nat.zero_le k)))
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsum_EdBar2 : Summable (fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hsum_Ed2.add hsum_Ediff2).mul_left 2)
    have hpt : (fun ω ↦ ‖dBar k ω‖ ^ 2) ≤ᵐ[μ]
        fun ω ↦ 2 * (‖d k ω‖ ^ 2 + ‖dBar k ω - d k ω‖ ^ 2) := ae_of_all _ fun ω ↦ by
      have htri : ‖dBar k ω‖ ≤ ‖d k ω‖ + ‖dBar k ω - d k ω‖ := by
        have heq : dBar k ω = d k ω + (dBar k ω - d k ω) := by abel
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      have hsq : ‖dBar k ω‖ ^ 2 ≤ (‖d k ω‖ + ‖dBar k ω - d k ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖d k ω‖ - ‖dBar k ω - d k ω‖)]
    have htot := integral_mono_ae (hdBar2_int k) (((hd2_int k).add (hdiff2_int k)).const_mul 2) hpt
    exact htot.trans_eq (by
      rw [integral_const_mul]; congr 1; exact integral_add (hd2_int k) (hdiff2_int k))
  refine ⟨hae_sum_d2, hsum_Ed2, hsum_EdBar2, ?_⟩
  filter_upwards [ae_tendsto_zero_of_summable_integral_sq hdBar2_int hsum_EdBar2,
    ae_tendsto_zero_of_summable_integral_sq hg2_int hsum_Eg2, hlam_bdd,
    ae_all_iff.mpr hx_mem, ae_all_iff.mpr hg_mem, ae_all_iff.mpr hsto] with
    ω hdBar_lim hgerr_lim hlam_ω hx_all hg_all hsto_all xbar hcluster
  exact eqcons_clusterPt_isEqConsKKTPoint hC hlip hc (fun k ↦ (hα_pos k).le) hα_upper
    (x := fun k ↦ x k ω) (g := fun k ↦ g k ω) (gBar := fun k ↦ gBar k ω)
    (dBar := fun k ↦ dBar k ω) (vBar := fun k ↦ vBar k ω) (lamBar := fun k ↦ lamBar k ω)
    hx_all hg_all hsto_all hlam_ω hdBar_lim hgerr_lim hcluster

end AdaptiveConvergence

/-! ### 3. Unbiased Sample-Variance Estimator (Equation 5.6) -/

section SampleVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma integrable_finset_sum_fn {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Unbiasedness of the practical adaptive sample-variance estimator** (Section 5,
eq. (5.6), `imp:sto-eqcons-gk-norm`):
for `N ≥ 2` random vectors `G : Fin N → Ω → E` with common mean `g : E` and pairwise uncorrelated
centered errors `∫ ω, ⟪G i ω - g, G j ω - g⟫_ℝ ∂μ = 0` for `i ≠ j` (satisfied by i.i.d. `L²`
samples), letting `GBar ω = (N : ℝ)⁻¹ • ∑ i : Fin N, G i ω`, the sample estimator
`(1 / ((N - 1) * N)) * ∑ i, ‖G i ω - GBar ω‖^2` has expectation equal to
`∫ ω, ‖GBar ω - g‖^2 ∂μ`. -/
theorem sampleMeanVariance_unbiased {N : ℕ} (hN : 2 ≤ N)
    {G : Fin N → Ω → E} {g : E}
    (hsq_int : ∀ i : Fin N, Integrable (fun ω ↦ ‖G i ω - g‖ ^ 2) μ)
    (hcross_int : ∀ i j : Fin N, Integrable (fun ω ↦ ⟪G i ω - g, G j ω - g⟫_ℝ) μ)
    (huncorr : ∀ i j : Fin N, i ≠ j → ∫ ω, ⟪G i ω - g, G j ω - g⟫_ℝ ∂μ = 0) :
    let GBar : Ω → E := fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, G i ω
    ∫ ω, ((1 / (((N : ℝ) - 1) * (N : ℝ))) * ∑ i : Fin N, ‖G i ω - GBar ω‖ ^ 2) ∂μ =
      ∫ ω, ‖GBar ω - g‖ ^ 2 ∂μ := by
  dsimp only
  let GBar : Ω → E := fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, G i ω
  let X : Fin N → Ω → E := fun i ω ↦ G i ω - g
  let XBar : Ω → E := fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, X i ω
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hXBar_eq : ∀ ω, XBar ω = GBar ω - g := fun ω ↦ by
    dsimp only [XBar, GBar, X]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ N g, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]
  have hpointwise : ∀ ω,
      ∑ i : Fin N, ‖G i ω - GBar ω‖ ^ 2 =
        (∑ i : Fin N, ‖X i ω‖ ^ 2) - (N : ℝ) * ‖XBar ω‖ ^ 2 := fun ω ↦ by
    have hsum_X : ∑ i : Fin N, X i ω = (N : ℝ) • XBar ω := by
      dsimp only [XBar]; rw [smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul]
    calc ∑ i : Fin N, ‖G i ω - GBar ω‖ ^ 2
        = ∑ i : Fin N, ‖X i ω - XBar ω‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hXBar_eq ω]; dsimp only [X]; abel
      _ = ∑ i : Fin N, (‖X i ω‖ ^ 2 - 2 * ⟪X i ω, XBar ω⟫_ℝ + ‖XBar ω‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real _ _
      _ = (∑ i : Fin N, ‖X i ω‖ ^ 2) - 2 * (∑ i : Fin N, ⟪X i ω, XBar ω⟫_ℝ) +
            ∑ _i : Fin N, ‖XBar ω‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin N, ‖X i ω‖ ^ 2) - 2 * ⟪∑ i : Fin N, X i ω, XBar ω⟫_ℝ +
            (N : ℝ) * ‖XBar ω‖ ^ 2 := by
            rw [sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i : Fin N, ‖X i ω‖ ^ 2) - 2 * ((N : ℝ) * ‖XBar ω‖ ^ 2) +
            (N : ℝ) * ‖XBar ω‖ ^ 2 := by
            rw [hsum_X, real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = (∑ i : Fin N, ‖X i ω‖ ^ 2) - (N : ℝ) * ‖XBar ω‖ ^ 2 := by ring
  have hXBar_sq : ∀ ω,
      ‖XBar ω‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ⟪X i ω, X j ω⟫_ℝ := fun ω ↦ by
    dsimp only [XBar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_pow, inv_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hinner_int : ∀ i : Fin N, Integrable (fun ω ↦ ∑ j : Fin N, ⟪X i ω, X j ω⟫_ℝ) μ :=
    fun i ↦ integrable_finset_sum_fn Finset.univ fun j _ ↦ hcross_int i j
  have hXBar_int : Integrable (fun ω ↦ ‖XBar ω‖ ^ 2) μ := by
    rw [funext hXBar_sq]
    exact (integrable_finset_sum_fn Finset.univ fun i _ ↦ hinner_int i).const_mul _
  have hEXBar_sq : ∫ ω, ‖XBar ω‖ ^ 2 ∂μ =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
    rw [funext hXBar_sq, integral_const_mul]
    congr 1
    rw [integral_finset_sum_real Finset.univ (fun i _ ↦ hinner_int i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_real Finset.univ (fun j _ ↦ hcross_int i j), Finset.sum_eq_single i]
    · simp only [X, real_inner_self_eq_norm_sq]
    · intro j _ hji; exact huncorr i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_X2_int : Integrable (fun ω ↦ ∑ i : Fin N, ‖X i ω‖ ^ 2) μ :=
    integrable_finset_sum_fn Finset.univ fun i _ ↦ hsq_int i
  have hrewrite : (fun ω ↦ (1 / (((N : ℝ) - 1) * (N : ℝ))) * ∑ i : Fin N, ‖G i ω - GBar ω‖ ^ 2) =
      fun ω ↦ (1 / (((N : ℝ) - 1) * (N : ℝ))) *
        ((∑ i : Fin N, ‖X i ω‖ ^ 2) - (N : ℝ) * ‖XBar ω‖ ^ 2) :=
    funext fun ω ↦ by rw [hpointwise ω]
  have hGBar_eq : ∫ ω, ‖GBar ω - g‖ ^ 2 ∂μ = ∫ ω, ‖XBar ω‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hXBar_eq ω])
  rw [hrewrite, integral_const_mul, integral_sub hsum_X2_int (hXBar_int.const_mul (N : ℝ)),
    integral_finset_sum_real Finset.univ (fun i _ ↦ hsq_int i), integral_const_mul,
    hGBar_eq, hEXBar_sq]
  set S : ℝ := ∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 2 ∂μ
  field_simp [hN_pos.ne', hN1_pos.ne']

end SampleVariance

end Papers.arxiv_2304_04380
