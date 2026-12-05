module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import PaperLib.Probability.GeneratingFunction.Complex

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Inverse Branch Function, Slit-Disk Geometry, and Unit-Disk Aperiodic Injectivity

This module develops the inverse branch function `invBranchFn μ`, slit-disk geometry (`slitDisk`,
`slitSqrt`), aperiodicity predicate `IsAperiodicBranching`, and closed-unit-disk nonvanishing
derivative and injectivity properties for Boris Pittel, "Counting subtrees of the branching process
tree by the number of leaves" (`arXiv:2305.03690v1`, Section 4):

1. **Core definitions**: `invBranchFn`, `slitDisk`, `slitSqrt`, and `IsAperiodicBranching`,
   together with slit-plane and principal square-root analyticity lemmas.
2. **Derivatives at `w = 1`**: `analyticOnNhd_invBranchFn`, `invBranchFn_one`,
   `deriv_invBranchFn_one`, and `iteratedDeriv_two_invBranchFn_one`.
3. **Closed-unit-disk injectivity**: `deriv_invBranchFn_ne_zero_of_closedBall_ne_one` and
   `injOn_invBranchFn_closedBall` under `IsAperiodicBranching μ`.

## Main declarations

- `Papers.arxiv_2305_03690.invBranchFn`, `Papers.arxiv_2305_03690.slitDisk`,
  `Papers.arxiv_2305_03690.slitSqrt`, `Papers.arxiv_2305_03690.IsAperiodicBranching`.
- `Papers.arxiv_2305_03690.analyticOnNhd_invBranchFn`,
  `Papers.arxiv_2305_03690.invBranchFn_one`, `Papers.arxiv_2305_03690.deriv_invBranchFn_one`,
  `Papers.arxiv_2305_03690.iteratedDeriv_two_invBranchFn_one`.
- `Papers.arxiv_2305_03690.deriv_invBranchFn_ne_zero_of_closedBall_ne_one`,
  `Papers.arxiv_2305_03690.injOn_invBranchFn_closedBall`.

## Source correspondence

- `main.tex`:
  - Section 4, equation `\eqref{9}`: inverse branch function `w ↦ (w - P(w) + p₀) / p₀`,
    slit disk `D(0, ρ) \ [1, ρ)`, and principal square root `(1 - z)^{1/2}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03690

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory ProbabilityTheory
open scoped Nat NNReal ENNReal Topology

/-! ### Core Definitions: Inverse Branch Function, Slit Disk, and Aperiodicity -/

/-- Inverse branch function `w ↦ (w - complexPgf μ w + μ.real {0}) / μ.real {0}` associated with
the Galton–Watson leaf generating function equation `invBranchFn μ (f z) = z`. -/
noncomputable def invBranchFn (μ : Measure ℕ) (w : ℂ) : ℂ :=
  (w - complexPgf μ w + (μ.real {0} : ℂ)) / (μ.real {0} : ℂ)

/-- Unfolding formula for `invBranchFn`. -/
theorem invBranchFn_def (μ : Measure ℕ) (w : ℂ) :
    invBranchFn μ w = (w - complexPgf μ w + (μ.real {0} : ℂ)) / (μ.real {0} : ℂ) :=
  rfl

/-- Open complex disk of radius `ρ` centered at `0` slit along `[1, ∞)`. -/
noncomputable def slitDisk (ρ : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) ρ \ {z : ℂ | 1 ≤ z.re ∧ z.im = 0}

/-- Unfolding formula for `slitDisk`. -/
theorem slitDisk_def (ρ : ℝ) :
    slitDisk ρ = Metric.ball (0 : ℂ) ρ \ {z : ℂ | 1 ≤ z.re ∧ z.im = 0} :=
  rfl

/-- Membership characterization of `slitDisk`. -/
@[simp, grind =]
theorem mem_slitDisk_iff {ρ : ℝ} {z : ℂ} :
    z ∈ slitDisk ρ ↔ ‖z‖ < ρ ∧ ¬(1 ≤ z.re ∧ z.im = 0) := by
  simp [slitDisk_def, Metric.mem_ball, dist_zero_right]

/-- Principal square root `(1 - z) ^ (1 / 2 : ℂ)` on the slit plane `ℂ \ [1, ∞)`. -/
noncomputable def slitSqrt (z : ℂ) : ℂ :=
  (1 - z) ^ (1 / 2 : ℂ)

/-- Unfolding formula for `slitSqrt`. -/
theorem slitSqrt_def (z : ℂ) : slitSqrt z = (1 - z) ^ (1 / 2 : ℂ) :=
  rfl

/-- Aperiodicity of the branching offspring distribution `μ`: the integer shifts `j - 1` (`j ≥ 2`)
with positive offspring probability `0 < μ.real {j}` generate `ℤ` additively. -/
def IsAperiodicBranching (μ : Measure ℕ) : Prop :=
  AddSubgroup.closure {(j : ℤ) - 1 | (j : ℕ) (_ : 2 ≤ j) (_ : 0 < μ.real {j})} = ⊤

/-- Unfolding formula for `IsAperiodicBranching`. -/
theorem isAperiodicBranching_def (μ : Measure ℕ) :
    IsAperiodicBranching μ =
      (AddSubgroup.closure {(j : ℤ) - 1 | (j : ℕ) (_ : 2 ≤ j) (_ : 0 < μ.real {j})} = ⊤) :=
  rfl

/-! ### Slit-Disk and Principal Square-Root Properties -/

/-- `slitDisk ρ` is an open subset of `ℂ`. -/
theorem isOpen_slitDisk (ρ : ℝ) : IsOpen (slitDisk ρ) := by
  rw [slitDisk_def]
  exact Metric.isOpen_ball.sdiff
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const))

/-- `1 - z` lies in `Complex.slitPlane` if and only if `z ∉ [1, ∞)`. -/
theorem one_sub_mem_slitPlane_iff {z : ℂ} :
    1 - z ∈ Complex.slitPlane ↔ ¬(1 ≤ z.re ∧ z.im = 0) := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, sub_pos,
    neg_ne_zero]
  rw [not_and_or, not_le, ne_eq]

/-- Any `z ∈ slitDisk ρ` satisfies `1 - z ∈ Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_mem_slitDisk {ρ : ℝ} {z : ℂ} (hz : z ∈ slitDisk ρ) :
    1 - z ∈ Complex.slitPlane :=
  one_sub_mem_slitPlane_iff.mpr (mem_slitDisk_iff.mp hz).2

/-- Any `z ∈ Metric.closedBall (0 : ℂ) 1` with `z ≠ 1` satisfies `1 - z ∈ Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_norm_le_one_ne_one {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hz1 : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [one_sub_mem_slitPlane_iff]
  rintro ⟨hre, him⟩
  have hnorm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [norm_nonneg z]
  have hre1 : z.re = 1 := by nlinarith
  exact hz1 (Complex.ext hre1 him)

/-- For `1 ≤ ρ`, the open unit disk is contained in `slitDisk ρ`. -/
theorem ball_subset_slitDisk {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Metric.ball (0 : ℂ) 1 ⊆ slitDisk ρ := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [mem_slitDisk_iff]
  refine ⟨hz.trans_le hρ, fun ⟨hre, _⟩ ↦ ?_⟩
  linarith [Complex.re_le_norm z]

/-- Any `deltaDomain ang R` with `0 ≤ ang` and `R ≤ ρ` is contained in `slitDisk ρ`. -/
theorem deltaDomain_subset_slitDisk {ang R ρ : ℝ} (hang : 0 ≤ ang) (hR : R ≤ ρ) :
    deltaDomain ang R ⊆ slitDisk ρ := by
  intro z hz
  rw [mem_slitDisk_iff]
  exact ⟨(mem_deltaDomain_iff.mp hz).1.trans_le hR,
    one_sub_mem_slitPlane_iff.mp (one_sub_mem_slitPlane_of_mem_deltaDomain hang hz)⟩

/-- Squaring `slitSqrt z` recovers `1 - z`. -/
theorem slitSqrt_sq (z : ℂ) : slitSqrt z ^ 2 = 1 - z := by
  rw [slitSqrt_def]
  rcases eq_or_ne (1 - z) 0 with h0 | h0
  · simp [h0]
  · rw [Complex.cpow_def_of_ne_zero h0, ← Complex.exp_nat_mul]
    have hexp : (2 : ℕ) * (Complex.log (1 - z) * (1 / 2 : ℂ)) = Complex.log (1 - z) := by
      push_cast; ring
    rw [hexp, Complex.exp_log h0]

/-- Norm identity `‖slitSqrt z‖ = √‖1 - z‖`. -/
theorem norm_slitSqrt (z : ℂ) : ‖slitSqrt z‖ = Real.sqrt ‖1 - z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (slitSqrt z)), ← norm_pow, slitSqrt_sq]

/-- Power identity `(1 - z) ^ (-(3 / 2 : ℂ)) = (slitSqrt z)⁻¹ ^ 3` for `z ≠ 1`. -/
theorem slitSqrt_inv_pow_three {z : ℂ} (hz : z ≠ 1) :
    (1 - z) ^ (-(3 / 2 : ℂ)) = (slitSqrt z)⁻¹ ^ 3 := by
  have h0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [Complex.cpow_neg, slitSqrt_def, Complex.cpow_def_of_ne_zero h0,
    Complex.cpow_def_of_ne_zero h0, ← Complex.exp_neg, ← Complex.exp_neg,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `slitSqrt` is complex-analytic on the slit plane `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_slitSqrt :
    AnalyticOnNhd ℂ slitSqrt {z : ℂ | 1 - z ∈ Complex.slitPlane} := by
  have hopen : IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have hdiff : DifferentiableOn ℂ slitSqrt {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    ((differentiableOn_const 1).sub differentiableOn_id).cpow_const fun _ hz ↦ hz
  exact hdiff.analyticOnNhd hopen

/-- Derivative of `slitSqrt` on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem hasDerivAt_slitSqrt {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt slitSqrt (-(1 / 2 : ℂ) * (slitSqrt z)⁻¹) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have hcp := hlin.cpow_const hz (c := (1 / 2 : ℂ))
  refine hcp.congr_deriv ?_
  have hpow : (1 - z) ^ ((1 / 2 : ℂ) - 1) = (slitSqrt z)⁻¹ := by
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, Complex.cpow_neg, slitSqrt_def]
  rw [hpow]
  ring

/-! ### Inverse Branch Derivatives and Quadratic Normal Form -/

/-- The inverse branch function `invBranchFn μ` is analytic on `Metric.ball 0 (Real.exp β⁻¹)`
whenever `μ` has exponential tail `HasExpTail (Nat.cast : ℕ → ℝ) K β μ`. -/
theorem analyticOnNhd_invBranchFn {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) :
    AnalyticOnNhd ℂ (invBranchFn μ) (Metric.ball 0 (Real.exp β⁻¹)) := by
  have han : AnalyticOnNhd ℂ (complexPgf μ) (Metric.ball 0 (Real.exp β⁻¹)) :=
    analyticOnNhd_complexPgf_of_hasExpTail hTail
  intro w hw
  exact (((analyticAt_id : AnalyticAt ℂ id w).sub (han w hw)).add analyticAt_const).div_const

/-- At `w = 1`, `invBranchFn μ 1 = 1` whenever `0 < μ.real {0}`. -/
theorem invBranchFn_one {μ : Measure ℕ} [IsProbabilityMeasure μ] (hp0 : 0 < μ.real {0}) :
    invBranchFn μ 1 = 1 := by
  have hp0' : (μ.real {0} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  rw [invBranchFn_def, complexPgf_one]
  field_simp
  ring

/-- For a critical offspring distribution (`∫ k, k ∂μ = 1`) with `0 < μ.real {0}` and
exponential tail, `deriv (invBranchFn μ) 1 = 0`. -/
theorem deriv_invBranchFn_one {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1) (hp0 : 0 < μ.real {0}) :
    deriv (invBranchFn μ) 1 = 0 := by
  have han1 : AnalyticAt ℂ (complexPgf μ) 1 := analyticAt_complexPgf_one_of_hasExpTail hTail
  have hd_pgf : deriv (complexPgf μ) 1 = 1 := by
    rw [deriv_complexPgf_one_eq_integral han1, hmean, Complex.ofReal_one]
  have hhas : HasDerivAt (invBranchFn μ)
      ((1 - deriv (complexPgf μ) 1) / (μ.real {0} : ℂ)) 1 := by
    change HasDerivAt (fun w : ℂ ↦ (w - complexPgf μ w + (μ.real {0} : ℂ)) / (μ.real {0} : ℂ))
      ((1 - deriv (complexPgf μ) 1) / (μ.real {0} : ℂ)) 1
    exact (((hasDerivAt_id 1).sub han1.differentiableAt.hasDerivAt).add_const _).div_const _
  rw [hhas.deriv]
  exact div_eq_of_eq_mul (Complex.ofReal_ne_zero.mpr hp0.ne') (by rw [hd_pgf]; ring)

private lemma summable_measureReal_mul_of_integrable {μ : Measure ℕ} {f : ℕ → ℝ}
    (hf : Integrable f μ) : Summable (fun k : ℕ ↦ μ.real {k} * f k) := by
  have hs : Summable (fun k : ℕ ↦ μ.real {k} * ‖f k‖) :=
    summable_measureReal_mul_norm_of_integrable hf
  exact (hs.congr fun k ↦ by
    simp [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]).of_norm

private lemma integrable_sub_one_sq_of_expTail {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) :
    Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) μ := by
  have han1 : AnalyticAt ℂ (complexPgf μ) 1 := analyticAt_complexPgf_one_of_hasExpTail hTail
  have hint1 : Integrable (Nat.cast : ℕ → ℝ) μ := (deriv_complexPgf_one han1).1
  have hmem2 : MemLp (Nat.cast : ℕ → ℝ) 2 μ := (deriv_deriv_complexPgf_one han1).1
  have hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mp hmem2
  have heq : (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 := by
    ext k; ring
  rw [heq]
  exact (hint2.sub (hint1.const_mul 2)).add (integrable_const 1)

/-- Positivity of the variance `∫ k, (k - 1)^2 ∂μ` when `0 < μ.real {0}`. -/
theorem branchingVariance_pos_of_expTail {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) (hp0 : 0 < μ.real {0}) :
    0 < ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂μ := by
  have hint : Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) μ :=
    integrable_sub_one_sq_of_expTail hTail
  have hsum : Summable (fun k : ℕ ↦ μ.real {k} * ((k : ℝ) - 1) ^ 2) :=
    summable_measureReal_mul_of_integrable hint
  rw [integral_countable hint]
  simp_rw [smul_eq_mul]
  have hle := hsum.le_tsum 0 fun k _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  have h0 : μ.real {0} * (((0 : ℕ) : ℝ) - 1) ^ 2 = μ.real {0} := by norm_num
  exact hp0.trans_le (by linarith)

/-- Second derivative of `invBranchFn μ` at `1` equals `-σ² / p₀`. -/
theorem iteratedDeriv_two_invBranchFn_one {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1) (hp0 : 0 < μ.real {0}) :
    iteratedDeriv 2 (invBranchFn μ) 1 =
      -(((∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂μ : ℝ) : ℂ) / (μ.real {0} : ℂ)) := by
  have han1 : AnalyticAt ℂ (complexPgf μ) 1 := analyticAt_complexPgf_one_of_hasExpTail hTail
  have hint1 : Integrable (Nat.cast : ℕ → ℝ) μ := (deriv_complexPgf_one han1).1
  have hmem2 : MemLp (Nat.cast : ℕ → ℝ) 2 μ := (deriv_deriv_complexPgf_one han1).1
  have hvar : variance (Nat.cast : ℕ → ℝ) μ =
      (deriv (deriv (complexPgf μ)) 1 + deriv (complexPgf μ) 1 -
        (deriv (complexPgf μ) 1) ^ 2).re :=
    (deriv_deriv_complexPgf_one han1).2.1
  have him2 : (deriv (deriv (complexPgf μ)) 1).im = 0 :=
    (deriv_deriv_complexPgf_one han1).2.2
  have hd1 : deriv (complexPgf μ) 1 = 1 := by
    rw [deriv_complexPgf_one_eq_integral han1, hmean, Complex.ofReal_one]
  have hre2 : (deriv (deriv (complexPgf μ)) 1).re = variance (Nat.cast : ℕ → ℝ) μ := by
    rw [hvar, hd1]; simp
  have hd2_pgf : iteratedDeriv 2 (complexPgf μ) 1 =
      ((∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂μ : ℝ) : ℂ) := by
    have hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mp hmem2
    have hvar_eq : variance (Nat.cast : ℕ → ℝ) μ = ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂μ := by
      rw [variance_eq_sub hmem2]
      simp only [Pi.pow_apply]
      have heq : (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) =
          fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 := by
        ext k; ring
      have hint_sub : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ)) μ :=
        hint2.sub (hint1.const_mul 2)
      rw [heq, integral_add hint_sub (integrable_const 1),
        integral_sub hint2 (hint1.const_mul 2), integral_const_mul, integral_const,
        hmean, probReal_univ]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact Complex.ext (by rw [hre2, hvar_eq, Complex.ofReal_re])
      (by rw [him2, Complex.ofReal_im])
  have hev_deriv : deriv (invBranchFn μ) =ᶠ[𝓝 1]
      fun w ↦ (1 - deriv (complexPgf μ) w) / (μ.real {0} : ℂ) := by
    have hball : Metric.ball (0 : ℂ) (Real.exp β⁻¹) ∈ 𝓝 (1 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right, norm_one, Real.one_lt_exp_iff]
        exact inv_pos.mpr hTail.pos_scale)
    filter_upwards [hball] with w hw
    have hdw : DifferentiableAt ℂ (complexPgf μ) w :=
      (analyticOnNhd_complexPgf_of_hasExpTail hTail w hw).differentiableAt
    have hhas : HasDerivAt (invBranchFn μ)
        ((1 - deriv (complexPgf μ) w) / (μ.real {0} : ℂ)) w := by
      change HasDerivAt (fun z : ℂ ↦ (z - complexPgf μ z + (μ.real {0} : ℂ)) / (μ.real {0} : ℂ))
        ((1 - deriv (complexPgf μ) w) / (μ.real {0} : ℂ)) w
      exact (((hasDerivAt_id w).sub hdw.hasDerivAt).add_const _).div_const _
    exact hhas.deriv
  have hd2_inv : iteratedDeriv 2 (invBranchFn μ) 1 =
      -(iteratedDeriv 2 (complexPgf μ) 1) / (μ.real {0} : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq]
    have hd2_at : HasDerivAt (fun w ↦ (1 - deriv (complexPgf μ) w) / (μ.real {0} : ℂ))
        ((0 - deriv (deriv (complexPgf μ)) 1) / (μ.real {0} : ℂ)) 1 :=
      ((hasDerivAt_const 1 (1 : ℂ)).sub han1.deriv.differentiableAt.hasDerivAt).div_const _
    rw [hd2_at.deriv, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have hp0' : (μ.real {0} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  rw [hd2_inv, hd2_pgf, div_eq_iff hp0', neg_mul, div_mul_cancel₀ _ hp0']

/-! ### Aperiodic Nonvanishing Derivative and Injectivity on the Closed Unit Disk -/

private lemma eq_one_of_norm_le_one_of_re_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re = 1) :
    z = 1 := by
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [norm_nonneg z]
  have him : z.im = 0 := by nlinarith
  exact Complex.ext hre him

private lemma eq_one_of_pow_eq_one_of_aperiodic {μ : Measure ℕ}
    (haper : AddSubgroup.closure {(j : ℤ) - 1 | (j : ℕ) (_ : 2 ≤ j) (_ : 0 < μ.real {j})} = ⊤)
    {w : ℂ} (hw_norm : ‖w‖ ≤ 1)
    (hpow : ∀ j : ℕ, 2 ≤ j → 0 < μ.real {j} → (w ^ (j - 1)).re = 1) :
    w = 1 := by
  have hpowC : ∀ j : ℕ, 2 ≤ j → 0 < μ.real {j} → w ^ (j - 1) = 1 := fun j hj hμj ↦
    eq_one_of_norm_le_one_of_re_eq_one
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw_norm) (hpow j hj hμj)
  let S : Set ℤ := {(j : ℤ) - 1 | (j : ℕ) (_ : 2 ≤ j) (_ : 0 < μ.real {j})}
  have h1_mem : (1 : ℤ) ∈ AddSubgroup.closure S := by
    change (1 : ℤ) ∈ AddSubgroup.closure {(j : ℤ) - 1 | (j : ℕ) (_ : 2 ≤ j) (_ : 0 < μ.real {j})}
    rw [haper]
    exact AddSubgroup.mem_top 1
  have hw0 : w ≠ 0 := by
    by_contra hw_zero
    have hS_emp : S = ∅ := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨j, hj2, hμj, rfl⟩
      have h1 := hpowC j hj2 hμj
      rw [hw_zero, zero_pow (by omega)] at h1
      exact zero_ne_one h1
    rw [hS_emp, AddSubgroup.closure_empty, AddSubgroup.mem_bot] at h1_mem
    exact one_ne_zero h1_mem
  let u : ℂˣ := Units.mk0 w hw0
  have hu : ∀ n : ℤ, n ∈ AddSubgroup.closure S → u ^ n = 1 := by
    intro n hn
    induction hn using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj2, hμj, rfl⟩ := hx
      have hsub : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by omega
      rw [hsub, zpow_natCast]
      ext
      simpa [u] using hpowC j hj2 hμj
    | zero => exact zpow_zero u
    | add x y _ _ hx hy => rw [zpow_add, hx, hy, mul_one]
    | neg x _ hx => rw [zpow_neg, hx, inv_one]
  have hu1 := hu 1 h1_mem
  rw [zpow_one] at hu1
  simpa [u] using congrArg Units.val hu1

/-- Summability and unit-sum identity for shifted offspring weights `μ.real {j + 1} * (j + 1)`. -/
theorem tsum_nat_add_one_mul_measureReal {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {K β : ℝ} (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1) :
    Summable (fun j : ℕ ↦ μ.real {j + 1} * ((j + 1 : ℕ) : ℝ)) ∧
      (∑' j : ℕ, μ.real {j + 1} * ((j + 1 : ℕ) : ℝ)) = 1 := by
  have han1 : AnalyticAt ℂ (complexPgf μ) 1 := analyticAt_complexPgf_one_of_hasExpTail hTail
  have hint1 : Integrable (Nat.cast : ℕ → ℝ) μ := (deriv_complexPgf_one han1).1
  have hsum : Summable (fun k : ℕ ↦ μ.real {k} * (k : ℝ)) :=
    summable_measureReal_mul_of_integrable hint1
  have htsum : (∑' k : ℕ, μ.real {k} * (k : ℝ)) = 1 := by
    rw [integral_countable hint1] at hmean
    simpa [smul_eq_mul] using hmean
  refine ⟨(summable_nat_add_iff 1).mpr hsum, ?_⟩
  have h0 := hsum.tsum_eq_zero_add
  rw [htsum, Nat.cast_zero, mul_zero, zero_add] at h0
  exact h0.symm

/-- For every `w ∈ Metric.closedBall (0 : ℂ) 1` with `w ≠ 1`, `deriv (invBranchFn μ) w ≠ 0`. -/
theorem deriv_invBranchFn_ne_zero_of_closedBall_ne_one {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1) (hp0 : 0 < μ.real {0})
    (haper : IsAperiodicBranching μ)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) (hw1 : w ≠ 1) :
    deriv (invBranchFn μ) w ≠ 0 := by
  have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hR_exp : (1 : ℝ) < Real.exp β⁻¹ :=
    Real.one_lt_exp_iff.mpr (inv_pos.mpr hTail.pos_scale)
  let R_mid : ℝ := (1 + Real.exp β⁻¹) / 2
  have hR_gt : 1 < R_mid := by dsimp only [R_mid]; linarith
  have hR_lt : R_mid < Real.exp β⁻¹ := by dsimp only [R_mid]; linarith
  have hsum_R : Summable (fun k : ℕ ↦ μ.real {k} * R_mid ^ k) :=
    summable_mul_pow_of_hasExpTail hTail (by positivity) hR_lt
  have hd_pgf : deriv (complexPgf μ) w =
      ∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * (k : ℂ) * w ^ (k - 1) :=
    (hasDerivAt_complexPgf (by positivity) hsum_R (hw_norm.trans_lt hR_gt)).deriv
  have hdw : DifferentiableAt ℂ (complexPgf μ) w :=
    (analyticOnNhd_complexPgf_of_hasExpTail hTail w
      (Metric.mem_ball.mpr
        (by rw [dist_zero_right]; exact hw_norm.trans_lt hR_exp))).differentiableAt
  have hd_inv : deriv (invBranchFn μ) w = (1 - deriv (complexPgf μ) w) / (μ.real {0} : ℂ) := by
    have hhas : HasDerivAt (invBranchFn μ)
        ((1 - deriv (complexPgf μ) w) / (μ.real {0} : ℂ)) w := by
      change HasDerivAt (fun z : ℂ ↦ (z - complexPgf μ z + (μ.real {0} : ℂ)) / (μ.real {0} : ℂ))
        ((1 - deriv (complexPgf μ) w) / (μ.real {0} : ℂ)) w
      exact (((hasDerivAt_id w).sub hdw.hasDerivAt).add_const _).div_const _
    exact hhas.deriv
  intro hd0
  rw [hd_inv, div_eq_zero_iff] at hd0
  have hp0' : (μ.real {0} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hd_eq1 : deriv (complexPgf μ) w = 1 := sub_eq_zero.mp (hd0.resolve_right hp0') |>.symm
  rw [hd_pgf] at hd_eq1
  obtain ⟨hsum_mean, htsum_mean⟩ := tsum_nat_add_one_mul_measureReal hTail hmean
  have hsum_w : Summable (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * (k : ℂ) * w ^ (k - 1)) := by
    refine .of_norm_bounded (g := fun k : ℕ ↦ μ.real {k} * (k : ℝ))
      ((summable_nat_add_iff 1).mp hsum_mean) fun k ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      Complex.norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (mul_nonneg measureReal_nonneg (Nat.cast_nonneg k))
      (pow_le_one₀ (norm_nonneg w) hw_norm)
  have hshift_w : (∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * (k : ℂ) * w ^ (k - 1)) =
      ∑' j : ℕ, ((μ.real {j + 1} : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) * w ^ j := by
    have h0 := hsum_w.tsum_eq_zero_add
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_tsub_cancel_right] at h0
    exact h0
  rw [hshift_w] at hd_eq1
  have hsum_re : Summable (fun j : ℕ ↦ μ.real {j + 1} * ((j + 1 : ℕ) : ℝ) * (w ^ j).re) := by
    have hre := Complex.reCLM.summable ((summable_nat_add_iff 1).mpr hsum_w)
    refine hre.congr fun j ↦ ?_
    change (((μ.real {j + 1} : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) * w ^ j).re = _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have htsum_re : (∑' j : ℕ, μ.real {j + 1} * ((j + 1 : ℕ) : ℝ) * (w ^ j).re) = 1 := by
    have h1 := congrArg Complex.re hd_eq1
    rw [Complex.one_re] at h1
    have hre_tsum := (Complex.reCLM.hasSum ((summable_nat_add_iff 1).mpr hsum_w).hasSum).tsum_eq
    change (∑' j : ℕ, (((μ.real {j + 1} : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) * w ^ j).re) =
      (∑' j : ℕ, ((μ.real {j + 1} : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) * w ^ j).re at hre_tsum
    rw [h1] at hre_tsum
    refine Eq.trans ?_ hre_tsum
    congr 1 with j
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hdiff_sum : Summable (fun j : ℕ ↦
      μ.real {j + 1} * ((j + 1 : ℕ) : ℝ) * (1 - (w ^ j).re)) := by
    simpa [mul_sub] using hsum_mean.sub hsum_re
  have hdiff_tsum : (∑' j : ℕ, μ.real {j + 1} * ((j + 1 : ℕ) : ℝ) * (1 - (w ^ j).re)) = 0 := by
    have hsub := hsum_mean.tsum_sub hsum_re
    rw [htsum_mean, htsum_re, sub_self] at hsub
    refine Eq.trans ?_ hsub
    congr 1 with j
    ring
  have hterm_zero : ∀ j : ℕ, μ.real {j + 1} * ((j + 1 : ℕ) : ℝ) * (1 - (w ^ j).re) = 0 := by
    intro j
    have hnonneg : ∀ k : ℕ, 0 ≤ μ.real {k + 1} * ((k + 1 : ℕ) : ℝ) * (1 - (w ^ k).re) := fun k ↦
      mul_nonneg (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))
        (sub_nonneg.mpr ((Complex.re_le_norm (w ^ k)).trans
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw_norm)))
    have hle := hdiff_sum.le_tsum j fun k _ ↦ hnonneg k
    linarith [hnonneg j]
  have hw_eq1 : w = 1 := by
    refine eq_one_of_pow_eq_one_of_aperiodic haper hw_norm fun j hj2 hμj ↦ ?_
    have hj1 : j - 1 + 1 = j := by omega
    have htj := hterm_zero (j - 1)
    rw [hj1] at htj
    have hpos : 0 < μ.real {j} * (j : ℝ) := mul_pos hμj (by positivity)
    linarith [(mul_eq_zero.mp htj).resolve_left hpos.ne']
  exact hw1 hw_eq1

/-- Global injectivity of `invBranchFn μ` on the closed unit disk `Metric.closedBall (0 : ℂ) 1`
under `IsAperiodicBranching μ`. -/
theorem injOn_invBranchFn_closedBall {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1) (hp0 : 0 < μ.real {0})
    (haper : IsAperiodicBranching μ) :
    Set.InjOn (invBranchFn μ) (Metric.closedBall (0 : ℂ) 1) := by
  intro w₁ hw₁ w₂ hw₂ heq
  by_contra hne
  have hw₁_norm : ‖w₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₁
  have hw₂_norm : ‖w₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₂
  have hp0' : (μ.real {0} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  rw [invBranchFn_def, invBranchFn_def, div_left_inj₀ hp0'] at heq
  have hpgf_eq : complexPgf μ w₁ - complexPgf μ w₂ = w₁ - w₂ := by
    calc complexPgf μ w₁ - complexPgf μ w₂
        = (w₁ - (w₁ - complexPgf μ w₁ + (μ.real {0} : ℂ))) -
            (w₂ - (w₂ - complexPgf μ w₂ + (μ.real {0} : ℂ))) := by ring
      _ = w₁ - w₂ := by rw [heq]; ring
  have hs₁ : Summable (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * w₁ ^ k) :=
    (hasSum_complexPgf_of_summable_norm (summable_norm_pow_of_norm_le_one μ hw₁_norm)).summable
  have hs₂ : Summable (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * w₂ ^ k) :=
    (hasSum_complexPgf_of_summable_norm (summable_norm_pow_of_norm_le_one μ hw₂_norm)).summable
  rw [complexPgf_def, complexPgf_def, ← hs₁.tsum_sub hs₂] at hpgf_eq
  have hs_sub : Summable (fun k : ℕ ↦
      ((μ.real {k} : ℝ) : ℂ) * w₁ ^ k - ((μ.real {k} : ℝ) : ℂ) * w₂ ^ k) := hs₁.sub hs₂
  have hshift := hs_sub.tsum_eq_zero_add
  simp only [pow_zero, sub_self, zero_add] at hshift
  rw [hshift] at hpgf_eq
  let S : ℕ → ℂ := fun j ↦ ∑ m ∈ Finset.range (j + 1), w₁ ^ m * w₂ ^ (j - m)
  have hS_eq : ∀ j : ℕ,
      ((μ.real {j + 1} : ℝ) : ℂ) * w₁ ^ (j + 1) - ((μ.real {j + 1} : ℝ) : ℂ) * w₂ ^ (j + 1) =
        (w₁ - w₂) * (((μ.real {j + 1} : ℝ) : ℂ) * S j) := fun j ↦ by
    have hgeom : S j * (w₁ - w₂) = w₁ ^ (j + 1) - w₂ ^ (j + 1) :=
      (Commute.all w₁ w₂).geom_sum₂_mul (j + 1)
    calc ((μ.real {j + 1} : ℝ) : ℂ) * w₁ ^ (j + 1) -
          ((μ.real {j + 1} : ℝ) : ℂ) * w₂ ^ (j + 1)
        = ((μ.real {j + 1} : ℝ) : ℂ) * (w₁ ^ (j + 1) - w₂ ^ (j + 1)) := by ring
      _ = ((μ.real {j + 1} : ℝ) : ℂ) * (S j * (w₁ - w₂)) := by rw [hgeom]
      _ = (w₁ - w₂) * (((μ.real {j + 1} : ℝ) : ℂ) * S j) := by ring
  obtain ⟨hsum_mean, htsum_mean⟩ := tsum_nat_add_one_mul_measureReal hTail hmean
  have hS_norm : ∀ j : ℕ, ‖S j‖ ≤ ((j + 1 : ℕ) : ℝ) := fun j ↦ by
    calc ‖S j‖
        ≤ ∑ m ∈ Finset.range (j + 1), ‖w₁ ^ m * w₂ ^ (j - m)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range (j + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖w₁‖ ^ m * ‖w₂‖ ^ (j - m) ≤ 1 * 1 := by
                gcongr
                · exact pow_le_one₀ (norm_nonneg w₁) hw₁_norm
                · exact pow_le_one₀ (norm_nonneg w₂) hw₂_norm
            _ = 1 := one_mul 1
      _ = ((j + 1 : ℕ) : ℝ) := by simp
  have hsum_S : Summable (fun j : ℕ ↦ ((μ.real {j + 1} : ℝ) : ℂ) * S j) := by
    refine .of_norm_bounded (g := fun j : ℕ ↦ μ.real {j + 1} * ((j + 1 : ℕ) : ℝ))
      hsum_mean fun j ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hS_norm j) measureReal_nonneg
  have htsum_S1 : (∑' j : ℕ, ((μ.real {j + 1} : ℝ) : ℂ) * S j) = 1 := by
    have hmul : (w₁ - w₂) * (∑' j : ℕ, ((μ.real {j + 1} : ℝ) : ℂ) * S j) = (w₁ - w₂) * 1 := by
      rw [← hsum_S.tsum_mul_left, mul_one]
      refine Eq.trans ?_ hpgf_eq
      congr 1 with j
      exact (hS_eq j).symm
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne) hmul
  have hsum_re : Summable (fun j : ℕ ↦ μ.real {j + 1} * (S j).re) := by
    have hre := Complex.reCLM.summable hsum_S
    refine hre.congr fun j ↦ ?_
    change (((μ.real {j + 1} : ℝ) : ℂ) * S j).re = _
    rw [Complex.re_ofReal_mul]
  have htsum_re : (∑' j : ℕ, μ.real {j + 1} * (S j).re) = 1 := by
    have h1 := congrArg Complex.re htsum_S1
    rw [Complex.one_re] at h1
    have hre_tsum := (Complex.reCLM.hasSum hsum_S.hasSum).tsum_eq
    change (∑' j : ℕ, (((μ.real {j + 1} : ℝ) : ℂ) * S j).re) =
      (∑' j : ℕ, ((μ.real {j + 1} : ℝ) : ℂ) * S j).re at hre_tsum
    rw [h1] at hre_tsum
    refine Eq.trans ?_ hre_tsum
    congr 1 with j
    rw [Complex.re_ofReal_mul]
  have hdiff_sum : Summable (fun j : ℕ ↦ μ.real {j + 1} * (((j + 1 : ℕ) : ℝ) - (S j).re)) := by
    simpa [mul_sub] using hsum_mean.sub hsum_re
  have hdiff_tsum : (∑' j : ℕ, μ.real {j + 1} * (((j + 1 : ℕ) : ℝ) - (S j).re)) = 0 := by
    have hsub := hsum_mean.tsum_sub hsum_re
    rw [htsum_mean, htsum_re, sub_self] at hsub
    refine Eq.trans ?_ hsub
    congr 1 with j
    ring
  have hterm_zero : ∀ j : ℕ, μ.real {j + 1} * (((j + 1 : ℕ) : ℝ) - (S j).re) = 0 := by
    intro j
    have hnonneg : ∀ k : ℕ, 0 ≤ μ.real {k + 1} * (((k + 1 : ℕ) : ℝ) - (S k).re) := fun k ↦
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr ((Complex.re_le_norm (S k)).trans (hS_norm k)))
    have hle := hdiff_sum.le_tsum j fun k _ ↦ hnonneg k
    linarith [hnonneg j]
  have hsum_range_eq : ∀ j : ℕ, 2 ≤ j → 0 < μ.real {j} →
      ∑ m ∈ Finset.range j, (1 - (w₁ ^ m * w₂ ^ (j - 1 - m)).re) = 0 := by
    intro j hj2 hμj
    have hj1 : j - 1 + 1 = j := by omega
    have htj := hterm_zero (j - 1)
    rw [hj1] at htj
    have hSre : (S (j - 1)).re = (j : ℝ) := by
      linarith [(mul_eq_zero.mp htj).resolve_left hμj.ne']
    have hre_sum : (S (j - 1)).re =
        ∑ m ∈ Finset.range j, (w₁ ^ m * w₂ ^ (j - 1 - m)).re := by
      simp only [S, hj1, Complex.re_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← hre_sum, hSre, sub_self]
  have hterm_m_zero : ∀ j : ℕ, 2 ≤ j → 0 < μ.real {j} → ∀ m ∈ Finset.range j,
      (w₁ ^ m * w₂ ^ (j - 1 - m)).re = 1 := by
    intro j hj2 hμj m hm
    have hnonneg : ∀ k ∈ Finset.range j, 0 ≤ 1 - (w₁ ^ k * w₂ ^ (j - 1 - k)).re := fun k _ ↦ by
      refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖w₁‖ ^ k * ‖w₂‖ ^ (j - 1 - k) ≤ 1 * 1 := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg w₁) hw₁_norm
            · exact pow_le_one₀ (norm_nonneg w₂) hw₂_norm
        _ = 1 := one_mul 1
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hsum_range_eq j hj2 hμj) m hm
    linarith
  have hw₁_eq1 : w₁ = 1 := by
    refine eq_one_of_pow_eq_one_of_aperiodic haper hw₁_norm fun j hj2 hμj ↦ ?_
    have hm := hterm_m_zero j hj2 hμj (j - 1) (Finset.mem_range.mpr (by omega))
    simpa [Nat.sub_self] using hm
  have hw₂_eq1 : w₂ = 1 := by
    refine eq_one_of_pow_eq_one_of_aperiodic haper hw₂_norm fun j hj2 hμj ↦ ?_
    have hm := hterm_m_zero j hj2 hμj 0 (Finset.mem_range.mpr (by omega))
    simpa using hm
  exact hne (hw₁_eq1.trans hw₂_eq1.symm)

end Papers.arxiv_2305_03690
