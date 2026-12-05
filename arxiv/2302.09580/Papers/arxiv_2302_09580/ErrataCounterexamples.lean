module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, "Non-Separable
   Covariance Kernels for Spatiotemporal Gaussian Processes Based on a Hybrid Spectral Method
   and the Harmonic Oscillator", arXiv:2302.09580, https://arxiv.org/abs/2302.09580, DOI:
   https://doi.org/10.1109/tit.2023.3321215. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09580.KernelProperties

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Standing-Hypothesis Non-Vacuity and Source Discrepancy Counterexamples

Non-vacuity witnesses for every major quadratic-dispersion LDHO, linear-dispersion LDHO, and
Ornstein–Uhlenbeck covariance kernel family, together with formal disproofs of the nine literal
mathematical and typographical discrepancies in `IEEE-IT-22-0886-Final_Eprint.tex`
(`arXiv:2302.09580`), all proved under standard Lean axioms.

## Formalization Notes formalized

1. **Generative-ODE sum lower index** (`\label{eq:cov-ode-bfk}`, `L498`): omitting `p = 0` from
   the even-order differential operator `ℒ_τ` breaks the fourth-order Green's function equation for
   `ldhoTemporalUnder`.
2. **Appendix A `1 / ω₀²` & missing `σ_η²`** (`\label{eq:ldho-mean}` `L1196`/`L1202`,
   `\label{eq:eom-terms}` `L1213–1215`, `\label{eq:eom-ldho-cov}` `L1235–1236`):
   `ldhoHomogeneousSol` does not satisfy `z̄'' + (1 / τ_c) z̄' + (1 / ω₀²) z̄ = 0` when `ω₀ ≠ 1`,
   `evenCharPoly` with `ω₀⁻¹` differs from `ω₀`, and `ldhoTemporalUnder` does not satisfy the
   `1 / ω₀²` or unit-RHS distributional Green's ODE.
3. **Quadratic underdamped `g_im` phase sign & Figure 3** (`\label{theo:ldho-kernel-st-under}`
   `L661–663`, `\label{eq:ldho-under-marginal-t}` `L789–791`, `\label{eq:F1-F2-ift}` `L1330–1333`,
   `\label{fig:kernel_under_2}` `L984`): `ldhoQuadUnderPaper` disagrees with `ldhoQuadUnder` and
   `spacetimeIFT` at `τ = π / ω̃_d`, and `ldhoQuadUnder < ldhoQuadUnderPaper` at the Figure 3
   parameters `τ = 2 / 3`.
4. **Quadratic underdamped VLRT limit** (`\label{eq:ldho-kernel-st-under-tauc-infty}` `L810`):
   using signed `ω̃₀ τ` and `+` phase signs yields `ldhoQuadVLRTPaper`, which violates
   `C(0, -τ) = C(0, τ)`, `IsFullySymmetric`, `IsCovarianceKernel`, and convergence of
   `ldhoQuadUnder` as `τ̃_c → ∞`.
5. **Linear underdamped signed `τ`** (`\label{theo:ldho-kernel-st-under-linear}` `L1042–1044`,
   `\label{eq:F1-2}` `L2349–2352`, `\label{eq:C-r0-tau-under-marginal-r-ok}` `L2417`): replacing
   `ω̃_d |τ|` with signed `ω̃_d τ` yields `ldhoLinUnderPaper`, which breaks `C(0, -τ) = C(0, τ)`,
   `IsFullySymmetric`, `IsCovarianceKernel`, and space-time Fourier inversion.
6. **Linear overdamped missing `a_s, a_f` numerators** (`\label{theo:ldho-kernel-st-over-linear}`
   `L1066–1068`, `\label{theo:ldho-kernel-st-over-lin}` `L2449`, `\label{eq:Cj-r-over-lin}` `L2495`,
   `\label{eq:ldho-over-linear-marginal-r}` `L2517`, `\label{eq:ldho-over-linear-marginal-t}`
   `L2522`): `ldhoLinOver = ε * ldhoLinOverPaper` at `τ = 0`, and the Poisson Fourier inversion
   formula omits `a` whenever `a ≠ 1`.
7. **Linear critically damped `C₁`, `C₂`, and `-ξ k` typos**
   (`\label{theo:ldho-kernel-st-crtical-linear}` `L1084–1086`, `L2566`,
   `\label{eq:C1-crit-ift-linear}` `L2592`, `\label{eq:C2-crit-ift-linear}` `L2607`,
   `\label{eq:ldho-crit-marginal-r-linear}` `L2624`, `\label{eq:ldho-crit-marginal-t-linear}`
   `L2628`): `C₁` omits `a_Re`, `C₂ = -∂C₁/∂a_Re` changes sign for `r² > d a_Re²` while the
   printed `C₂` stays positive, `ldhoLinCritPaper ≠ ldhoLinCrit` even when `a_Re = 1`, and `L2566`
   misprints `exp(-ξ k)` for `exp(-ε k)` at `τ = 0`.
8. **Supplement S1 temporal marginal variogram** (`\label{eq:vario-ldho-under-marginal-t}`,
   `L2001–2004`): dividing `c₁ (1 - exp(-|τ| / (2 τ̃_c)) [...])` by `D(τ)` and printing `+ d φ / 2`
   makes the model part tend to `0` as `τ → ∞` rather than to the sill `c₁ = C(0, 0)`.
9. **Appendix B.3 critical-damping `C₂` prefactor** (`\label{eq:C2-crit}`, `L1527–1530`): the
   printed expression for `C₂(r, τ) = -∇² C₁(r, τ)` drops the normalizing factor
   `(τ̃_c / (2 π (b |τ| + 2 ε τ̃_c)))^{d/2}` carried by `C₁(r, τ)` (`\label{eq:C1-crit}`, `L1497`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09580

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace Laplacian Real SchwartzMap

/-! ### 1. Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the quadratic-dispersion underdamped LDHO kernel (`d = 2`). -/
theorem nonvacuity_ldhoQuadUnder :
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ldhoQuadUnder 2 1 1 1 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧ IsPosDefinite K ∧
      IsFullySymmetric 2 (fun r τ ↦ ldhoQuadUnder 2 1 1 1 1 1 ‖r‖ τ) ∧
      0 < ldhoQuadUnder 2 1 1 1 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ldhoQuadUnder zero_le_one one_pos one_pos zero_le_one one_pos,
    isPosDefinite_ldhoQuadUnder one_pos one_pos one_pos zero_le_one one_pos,
    isFullySymmetric_ldhoQuadUnder 2 1 1 1 1 1, ?_⟩
  have hs := ldhoQuadUnder_spatialMarginal 2 1 1 1 1 (ε := 1) one_pos 0
  rw [spatialMarginal_apply] at hs; rw [hs]; positivity

/-- Non-vacuity witness for the quadratic-dispersion overdamped LDHO kernel (`d = 2`). -/
theorem nonvacuity_ldhoQuadOver :
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ldhoQuadOver 2 1 1 (1 / 4) 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧ IsPosDefinite K ∧
      IsFullySymmetric 2 (fun r τ ↦ ldhoQuadOver 2 1 1 (1 / 4) 1 1 ‖r‖ τ) ∧
      0 < ldhoQuadOver 2 1 1 (1 / 4) 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ldhoQuadOver zero_le_one one_pos (by positivity)
      (by norm_num) zero_le_one one_pos,
    isPosDefinite_ldhoQuadOver one_pos one_pos (by positivity) (by norm_num) zero_le_one one_pos,
    isFullySymmetric_ldhoQuadOver 2 1 1 (1 / 4) 1 1, ?_⟩
  have hs := ldhoQuadOver_spatialMarginal 2 1 (τc := 1) (ωd := 1 / 4) one_pos (by norm_num) 1
    one_pos 0
  rw [spatialMarginal_apply] at hs; rw [hs]; positivity

/-- Non-vacuity witness for the quadratic-dispersion critically damped LDHO kernel (`d = 2`). -/
theorem nonvacuity_ldhoQuadCrit :
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ldhoQuadCrit 2 1 1 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧ IsPosDefinite K ∧
      IsFullySymmetric 2 (fun r τ ↦ ldhoQuadCrit 2 1 1 1 1 ‖r‖ τ) ∧
      0 < ldhoQuadCrit 2 1 1 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ldhoQuadCrit zero_le_one one_pos zero_le_one one_pos,
    isPosDefinite_ldhoQuadCrit one_pos one_pos zero_le_one one_pos,
    isFullySymmetric_ldhoQuadCrit 2 1 1 1 1, ?_⟩
  have hs := ldhoQuadCrit_spatialMarginal 2 1 one_pos 1 one_pos 0
  rw [spatialMarginal_apply] at hs; rw [hs]; positivity

/-- Non-vacuity witness for the quadratic-dispersion VLRT LDHO kernel (`d = 2`). -/
theorem nonvacuity_ldhoQuadVLRT :
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ldhoQuadVLRT 2 1 1 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧
      IsFullySymmetric 2 (fun r τ ↦ ldhoQuadVLRT 2 1 1 1 1 ‖r‖ τ) ∧
      0 < ldhoQuadVLRT 2 1 1 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ldhoQuadVLRT zero_le_one one_pos zero_le_one one_pos,
    isFullySymmetric_ldhoQuadVLRT 2 1 1 1 1, ?_⟩
  rw [ldhoQuadVLRT_def, ldhoQuadPhi0_def]
  simp only [abs_zero, mul_zero, zero_div, Real.exp_zero, Real.arctan_zero, sub_zero,
    Real.cos_zero, mul_one, add_zero, zero_pow two_ne_zero]
  positivity

/-- Non-vacuity witness for the linear-dispersion underdamped LDHO kernel (`d = 2`). -/
theorem nonvacuity_ldhoLinUnder :
    let c₀ := ldhoC0 1 1 1
    let ωd := ldhoOmegaD 1 1
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ldhoLinUnder 2 c₀ 1 ωd 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧ IsPosDefinite K ∧
      IsFullySymmetric 2 (fun r τ ↦ ldhoLinUnder 2 c₀ 1 ωd 1 1 ‖r‖ τ) ∧
      0 < ldhoLinUnder 2 c₀ 1 ωd 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ldhoLinUnder 2 1 one_pos (by norm_num) zero_le_one one_pos,
    isPosDefinite_ldhoLinUnder 2 one_ne_zero one_pos (by norm_num) zero_le_one one_pos,
    isFullySymmetric_ldhoLinUnder 2 _ 1 _ 1 1, ?_⟩
  have hs := ldhoLinUnder_spatialMarginal 2 (ldhoC0 1 1 1) 1 (ldhoOmegaD 1 1) 1 one_pos 0
  rw [spatialMarginal_apply] at hs; rw [hs, ldhoC0_apply]
  have hgam : 0 < Real.Gamma (((2 : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Non-vacuity witness for the linear-dispersion overdamped LDHO kernel (`d = 2`). -/
theorem nonvacuity_ldhoLinOver :
    let c₀ := ldhoC0 1 (1 / 4) 1
    let ωd := ldhoOmegaD (1 / 4) 1
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ldhoLinOver 2 c₀ 1 ωd 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧ IsPosDefinite K ∧
      IsFullySymmetric 2 (fun r τ ↦ ldhoLinOver 2 c₀ 1 ωd 1 1 ‖r‖ τ) ∧
      0 < ldhoLinOver 2 c₀ 1 ωd 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ldhoLinOver 2 1 (by positivity) one_pos (by norm_num) zero_le_one
      one_pos,
    isPosDefinite_ldhoLinOver 2 one_ne_zero (by positivity) one_pos (by norm_num) zero_le_one
      one_pos,
    isFullySymmetric_ldhoLinOver 2 _ 1 _ 1 1, ?_⟩
  have hs := ldhoLinOver_spatialMarginal 2 (ldhoC0 1 (1 / 4) 1) (ω₀ := 1 / 4) (τc := 1)
    (by norm_num) one_pos (by norm_num) 1 1 0
  rw [spatialMarginal_apply] at hs; rw [hs, ldhoC0_apply]
  have hgam : 0 < Real.Gamma (((2 : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Non-vacuity witness for the linear-dispersion critically damped LDHO kernel (`d = 2`). -/
theorem nonvacuity_ldhoLinCrit :
    let c₀ := ldhoC0 1 (1 / 2) 1
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ldhoLinCrit 2 c₀ 1 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧ IsPosDefinite K ∧
      IsFullySymmetric 2 (fun r τ ↦ ldhoLinCrit 2 c₀ 1 1 1 ‖r‖ τ) ∧
      0 < ldhoLinCrit 2 c₀ 1 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ldhoLinCrit 2 1 one_pos (by norm_num) zero_le_one one_pos,
    isPosDefinite_ldhoLinCrit 2 one_ne_zero one_pos (by norm_num) zero_le_one one_pos,
    isFullySymmetric_ldhoLinCrit 2 _ 1 1 1, ?_⟩
  have hs := ldhoLinCrit_spatialMarginal 2 (ldhoC0 1 (1 / 2) 1) 1 1 1 0
  rw [spatialMarginal_apply] at hs; rw [hs, ldhoC0_apply]
  have hgam : 0 < Real.Gamma (((2 : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Non-vacuity witness for the quadratic-dispersion Ornstein–Uhlenbeck kernel (`d = 2`). -/
theorem nonvacuity_ouQuadKernel :
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ouQuadKernel 2 1 1 1 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧ IsPosDefinite K ∧
      IsFullySymmetric 2 (fun r τ ↦ ouQuadKernel 2 1 1 1 1 1 ‖r‖ τ) ∧
      0 < ouQuadKernel 2 1 1 1 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ouQuadKernel 2 1 one_pos one_pos zero_le_one one_pos,
    isPosDefinite_ouQuadKernel 2 one_ne_zero one_pos one_pos zero_le_one one_pos,
    isFullySymmetric_ouQuadKernel 2 1 1 1 1 1, ?_⟩
  have hs := ouQuadKernel_spatialMarginal 2 1 1 1 1 one_pos 0
  rw [spatialMarginal_apply] at hs; rw [hs]; positivity

/-- Non-vacuity witness for the linear-dispersion Ornstein–Uhlenbeck kernel (`d = 2`). -/
theorem nonvacuity_ouLinKernel :
    let K := spatiotemporalLagKernel 2 fun r τ ↦ ouLinKernel 2 1 1 1 1 1 ‖r‖ τ
    ProbabilityTheory.IsCovarianceKernel K ∧ IsPosDefinite K ∧
      IsFullySymmetric 2 (fun r τ ↦ ouLinKernel 2 1 1 1 1 1 ‖r‖ τ) ∧
      0 < ouLinKernel 2 1 1 1 1 1 0 0 := by
  refine ⟨isCovarianceKernel_ouLinKernel 2 1 one_pos one_pos zero_le_one one_pos,
    isPosDefinite_ouLinKernel 2 one_ne_zero one_pos one_pos zero_le_one one_pos,
    isFullySymmetric_ouLinKernel 2 1 1 1 1 1, ?_⟩
  have hs := ouLinKernel_spatialMarginal 2 1 1 1 1 0 one_pos
  rw [spatialMarginal_apply] at hs; rw [hs]
  have hgam : 0 < Real.Gamma (((2 : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-! ### 2. Erratum 1: Generative-ODE Lower Summation Index (`eq:cov-ode-bfk`, `L498`) -/

/-- Exact discrepancy between `evenGenerativeODEOp P c C` (`p = 0 .. P`) and the truncated
summation starting at `p = 1` (`\label{eq:cov-ode-bfk}`, `L498`): the missing `p = 0` term is
`c 0 * C τ`. -/
theorem evenGenerativeODEOp_sub_ico_one (P : ℕ) (c : ℕ → ℝ) (C : ℝ → ℝ) (τ : ℝ) :
    evenGenerativeODEOp P c C τ -
        ∑ p ∈ Finset.Ico 1 (P + 1), c p * iteratedDeriv (2 * p) C τ =
      c 0 * C τ := by
  rw [evenGenerativeODEOp_apply, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos P)]
  simp [iteratedDeriv_zero]

/-- Disproof of the literal `p = 1` lower summation index (`\label{eq:cov-ode-bfk}`, `L498`):
omitting the `p = 0` term `ω₀⁴ φ` from `evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc)` violates
the fourth-order Green's function ODE for `ldhoTemporalUnder` across every nondegenerate
underdamped parameter tuple (`σ ≠ 0`, `0 < τ_c`, `1 / 2 < ω₀ τ_c`). -/
theorem not_greens_ode_ico_one {σ ω₀ τc : ℝ} (hσ : σ ≠ 0) (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) :
    ¬ (∀ φ : 𝓢(ℝ, ℝ),
      ∫ τ : ℝ, ldhoTemporalUnder σ ω₀ τc τ *
          (∑ p ∈ Finset.Ico 1 3, ldhoODECoeffs ω₀ τc p * iteratedDeriv (2 * p) (φ : ℝ → ℝ) τ) =
        (σ / τc) ^ 2 * φ 0) := by
  intro hbad
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  set C : ℝ → ℝ := ldhoTemporalUnder σ ω₀ τc
  set c : ℕ → ℝ := ldhoODECoeffs ω₀ τc
  have hC_int : Integrable C := integrable_ldhoTemporalUnder σ ω₀ hτc
  have hC_cont : Continuous C := continuous_ldhoTemporalUnder σ ω₀ τc
  let D := SchwartzMap.derivCLM ℝ ℝ
  have hD (ψ : 𝓢(ℝ, ℝ)) : (D ψ : ℝ → ℝ) = deriv ψ := funext (SchwartzMap.derivCLM_apply ℝ ψ)
  have hint_iter (φ : 𝓢(ℝ, ℝ)) (k : ℕ) :
      Integrable (fun τ : ℝ ↦ C τ * iteratedDeriv k (φ : ℝ → ℝ) τ) := by
    let ψ : 𝓢(ℝ, ℝ) := D^[k] φ
    have hψ : (ψ : ℝ → ℝ) = iteratedDeriv k (φ : ℝ → ℝ) := by
      clear hbad; induction k generalizing φ with
      | zero => simp [ψ, iteratedDeriv_zero]
      | succ k ih =>
        ext τ
        change (D^[k] (D φ) : ℝ → ℝ) τ = iteratedDeriv (k + 1) (φ : ℝ → ℝ) τ
        rw [ih (D φ), hD φ, iteratedDeriv_succ']
    obtain ⟨M, _, hM⟩ := ψ.decay 0 0
    refine (MeasureTheory.Integrable.bdd_mul (c := M) hC_int
      ψ.continuous.aestronglyMeasurable (.of_forall fun τ ↦ by simpa using hM τ)).congr
      (.of_forall fun τ ↦ by dsimp only; rw [hψ, mul_comm])
  have hint_full (φ : 𝓢(ℝ, ℝ)) :
      Integrable (fun τ : ℝ ↦ C τ * evenGenerativeODEOp 2 c φ τ) := by
    have heq : (fun τ : ℝ ↦ C τ * evenGenerativeODEOp 2 c φ τ) = fun τ ↦
        C τ * iteratedDeriv 4 (φ : ℝ → ℝ) τ +
          ((2 * ω₀ ^ 2 - 1 / τc ^ 2) * (C τ * iteratedDeriv 2 (φ : ℝ → ℝ) τ) +
            ω₀ ^ 4 * (C τ * iteratedDeriv 0 (φ : ℝ → ℝ) τ)) := by
      ext τ; rw [evenGenerativeODEOp_ldhoODECoeffs, iteratedDeriv_zero]; ring
    rw [heq]
    exact (hint_iter φ 4).add (((hint_iter φ 2).const_mul _).add ((hint_iter φ 0).const_mul _))
  have hint_ico (φ : 𝓢(ℝ, ℝ)) :
      Integrable (fun τ : ℝ ↦ C τ *
        ∑ p ∈ Finset.Ico 1 3, c p * iteratedDeriv (2 * p) (φ : ℝ → ℝ) τ) := by
    have heq : (fun τ : ℝ ↦ C τ *
          ∑ p ∈ Finset.Ico 1 3, c p * iteratedDeriv (2 * p) (φ : ℝ → ℝ) τ) =
        fun τ ↦ C τ * iteratedDeriv 4 (φ : ℝ → ℝ) τ +
          (2 * ω₀ ^ 2 - 1 / τc ^ 2) * (C τ * iteratedDeriv 2 (φ : ℝ → ℝ) τ) := by
      ext τ
      have hs : ∑ p ∈ Finset.Ico 1 3, c p * iteratedDeriv (2 * p) (φ : ℝ → ℝ) τ =
          c 1 * iteratedDeriv 2 (φ : ℝ → ℝ) τ + c 2 * iteratedDeriv 4 (φ : ℝ → ℝ) τ := by
        rw [show Finset.Ico 1 3 = {1, 2} from by decide, Finset.sum_pair (by decide)]
      rw [hs]; dsimp only [c]; rw [ldhoODECoeffs_one, ldhoODECoeffs_two]; ring
    rw [heq]; exact (hint_iter φ 4).add ((hint_iter φ 2).const_mul _)
  have hae : C =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hC_cont.locallyIntegrable
      fun g hg hsupp ↦ ?_
    let φ : 𝓢(ℝ, ℝ) := hsupp.toSchwartzMap hg
    have hdiff : ∫ τ : ℝ, C τ * (c 0 * φ τ) = 0 := by
      have hsub := integral_sub (hint_full φ) (hint_ico φ)
      have hcongr : (fun τ : ℝ ↦ C τ * evenGenerativeODEOp 2 c φ τ -
            C τ * ∑ p ∈ Finset.Ico 1 3, c p * iteratedDeriv (2 * p) (φ : ℝ → ℝ) τ) =
          fun τ ↦ C τ * (c 0 * φ τ) := by
        ext τ; rw [← mul_sub, evenGenerativeODEOp_sub_ico_one]
      rw [hcongr] at hsub
      rw [hsub, ldhoTemporalUnder_greens_ode σ hτc h φ, hbad φ, sub_self]
    have hpt : (fun τ : ℝ ↦ g τ • C τ) = fun τ ↦ (c 0)⁻¹ * (C τ * (c 0 * φ τ)) := by
      ext τ
      have hφτ : φ τ = g τ := rfl
      have hc0 : c 0 ≠ 0 := by dsimp [c]; rw [ldhoODECoeffs_zero]; positivity
      rw [hφτ, smul_eq_mul]; field_simp [hc0]
    rw [hpt, integral_const_mul, hdiff, mul_zero]
  have hzero : C 0 = 0 := congrFun ((hC_cont.ae_eq_iff_eq volume continuous_zero).mp hae) 0
  have hval : C 0 = σ ^ 2 / (2 * ω₀ ^ 2 * τc) := ldhoTemporalUnder_zero σ ω₀ τc
  rw [hzero] at hval
  have hpos : 0 < σ ^ 2 / (2 * ω₀ ^ 2 * τc) := by positivity
  linarith

/-! ### 3. Erratum 2: Appendix A `1 / ω₀²` Coefficient & Missing `σ_η²` (`L1196–1236`) -/

/-- Disproof of the literal Appendix A homogeneous expectation ODE (`\label{eq:ldho-mean}`,
`L1196`/`L1202`): when `ω₀ ≠ 1`, `ldhoHomogeneousSol A τc (ldhoOmegaD ω₀ τc) (π / 2)` satisfies
the true `ω₀²` equation (`ldhoHomogeneousSol_ode`) and therefore fails
`z̄'' + (1 / τ_c) z̄' + (1 / ω₀²) z̄ = 0` at `t = 0` for every nonzero amplitude `A ≠ 0`. -/
theorem ldhoHomogeneousSol_not_appA_mean_ode {ω₀ τc A : ℝ} (hω₀ : 0 < ω₀) (hω₀_ne : ω₀ ≠ 1)
    (hτc : 0 < τc) (h : 1 / 2 < ω₀ * τc) (hA : A ≠ 0) :
    let zbar := ldhoHomogeneousSol A τc (ldhoOmegaD ω₀ τc) (Real.pi / 2)
    iteratedDeriv 2 zbar 0 + (1 / τc) * deriv zbar 0 + (1 / ω₀ ^ 2) * zbar 0 ≠ 0 := by
  dsimp only
  intro heq
  have htrue := ldhoHomogeneousSol_ode hτc h A (Real.pi / 2) 0
  have hz0 : ldhoHomogeneousSol A τc (ldhoOmegaD ω₀ τc) (Real.pi / 2) 0 = A := by
    simp [ldhoHomogeneousSol_apply]
  have hdiff : (1 / ω₀ ^ 2 - ω₀ ^ 2) * A = 0 := by
    rw [← hz0]; linarith
  have hω4 : ω₀ ^ 4 - 1 ≠ 0 := by
    intro h0
    have hfact : (ω₀ - 1) * (ω₀ + 1) * (ω₀ ^ 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hω₀_ne (sub_eq_zero.mp h1)
      · linarith
    · nlinarith [sq_nonneg ω₀]
  have hcoeff : 1 / ω₀ ^ 2 - ω₀ ^ 2 ≠ 0 := by
    intro hc; apply hω4; field_simp [hω₀.ne'] at hc; linarith
  exact (mul_ne_zero hcoeff hA) hdiff

/-- Discrepancy in the Appendix A characteristic polynomial (`\label{eq:eom-terms}`, `L1213–1215`)
when `κ / m` is printed as `1 / ω₀²`: `evenCharPoly` at `ω = 0` evaluates to `ω₀⁻⁴ ≠ ω₀⁴` for
every `ω₀ > 0` with `ω₀ ≠ 1`. -/
theorem evenCharPoly_ldhoODECoeffs_inv_ne {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hω₀_ne : ω₀ ≠ 1) :
    evenCharPoly 2 (ldhoODECoeffs ω₀⁻¹ τc) 0 ≠ evenCharPoly 2 (ldhoODECoeffs ω₀ τc) 0 := by
  rw [evenCharPoly_ldhoODECoeffs, evenCharPoly_ldhoODECoeffs]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
    neg_zero, zero_add]
  intro heq
  have hpow : (ω₀ ^ 2 - 1) * (ω₀ ^ 2 + 1) * (ω₀ ^ 4 + 1) = 0 := by
    have h1 : (ω₀⁻¹) ^ 4 = ω₀ ^ 4 := heq
    have hne : ω₀ ^ 4 ≠ 0 := pow_ne_zero 4 hω₀.ne'
    have h8 : ω₀ ^ 8 = 1 := by
      calc ω₀ ^ 8 = ω₀ ^ 4 * ω₀ ^ 4 := by ring
        _ = (ω₀⁻¹) ^ 4 * ω₀ ^ 4 := by rw [← h1]
        _ = (ω₀⁻¹ * ω₀) ^ 4 := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hω₀.ne', one_pow]
    linarith
  rcases mul_eq_zero.mp hpow with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact hω₀_ne (by nlinarith)
    · nlinarith [sq_nonneg ω₀]
  · nlinarith [sq_nonneg (ω₀ ^ 2)]

/-- Disproof of the literal Appendix A Green's ODE (`\label{eq:eom-ldho-cov}`, `L1235–1236`):
replacing `ω₀` by `ω₀⁻¹` and setting RHS `ση² φ(0)` forces `σ² = ση² τ_c² ω₀⁸` via Fourier
uniqueness, so the literal equation is false for all parameters with `σ² ≠ ση² τ_c² ω₀⁸`. -/
theorem ldhoTemporalUnder_not_appA_greens_ode {ω₀ τc σ ση : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) (hne : σ ^ 2 ≠ ση ^ 2 * τc ^ 2 * ω₀ ^ 8) :
    ¬ (∀ φ : 𝓢(ℝ, ℝ),
      ∫ τ : ℝ, ldhoTemporalUnder σ ω₀ τc τ *
          evenGenerativeODEOp 2 (ldhoODECoeffs ω₀⁻¹ τc) φ τ =
        ση ^ 2 * φ 0) := by
  intro hODE
  have h1 := fourierPhys_eq_ldhoSpectralEta_of_distributional_ode
    (integrable_ldhoTemporalUnder σ ω₀ hτc) (inv_pos.mpr hω₀) hτc ση hODE 0
  have h2 := fourierPhys_ldhoTemporalUnder σ hτc h 0
  have heq := Complex.ofReal_injective (h2.symm.trans h1)
  rw [ldhoSpectral_apply, ldhoSpectralEta_apply] at heq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, neg_sq,
    add_zero] at heq
  apply hne
  field_simp [hω₀.ne', hτc.ne'] at heq
  linarith

/-- Explicit counterexample to Appendix A isolating the `1 / ω₀²`
stiffness misprint while holding `σ / τ_c = σ_η` (`ω₀ = 2, τ_c = 1, σ = 1, σ_η = 1`). -/
theorem ldhoTemporalUnder_not_appA_greens_ode_inv_omega0 :
    ¬ (∀ φ : 𝓢(ℝ, ℝ),
      ∫ τ : ℝ, ldhoTemporalUnder 1 2 1 τ *
          evenGenerativeODEOp 2 (ldhoODECoeffs (2 : ℝ)⁻¹ 1) φ τ =
        (1 : ℝ) ^ 2 * φ 0) :=
  ldhoTemporalUnder_not_appA_greens_ode (by norm_num) one_pos (by norm_num) (by norm_num)

/-- Explicit counterexample to Appendix A (`\label{eq:eom-ldho-cov}`, `L1236`) isolating the
omitted `σ_η²` factor on the delta RHS while taking `ω₀ = 1` (`1 / ω₀² = ω₀² = 1`). -/
theorem ldhoTemporalUnder_not_appA_greens_ode_missing_sigma_eta :
    ¬ (∀ φ : 𝓢(ℝ, ℝ),
      ∫ τ : ℝ, ldhoTemporalUnder 2 1 1 τ * evenGenerativeODEOp 2 (ldhoODECoeffs 1 1) φ τ =
        φ 0) := by
  simpa using ldhoTemporalUnder_not_appA_greens_ode (ω₀ := 1) (τc := 1) (σ := 2) (ση := 1)
    one_pos one_pos (by norm_num) (by norm_num)

/-! ### 4. Erratum 3: Quadratic Underdamped `g_im` Phase Sign & Figure 3 -/

/-- Exact discrepancy between the Fourier-exact `ldhoQuadUnder` and the literal printed
`ldhoQuadUnderPaper` (`\label{eq:ldho-kernel-st-under}` `L661–663`, `\label{eq:F1-F2-ift}`
`L1330–1333`): their difference isolates twice the `ldhoQuadGim` contribution. -/
theorem ldhoQuadUnder_sub_ldhoQuadUnderPaper (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) :
    ldhoQuadUnder d c₀ τc ωd b ε r τ - ldhoQuadUnderPaper d c₀ τc ωd b ε r τ =
      2 * c₀ * Real.exp (-|τ| / (2 * τc)) * ldhoQuadGim d τc ωd b ε r τ *
        (Real.sin (ωd * |τ|) - Real.cos (ωd * |τ|) / (2 * ωd * τc)) := by
  rw [ldhoQuadUnder_def, ldhoQuadUnderPaper_def]; ring

private lemma ldhoQuadPhi_mem_Ioo_neg_pi_div_two_zero {τc ωd b ε τ : ℝ} (hτc : 0 < τc)
    (hωd : 0 < ωd) (hb : 0 < b) (hε : 0 < ε) (hτ : 0 < τ) :
    ldhoQuadPhi τc ωd b ε τ ∈ Ioo (-(Real.pi / 2)) 0 := by
  rw [ldhoQuadPhi_def]
  refine ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_zero.mpr ?_⟩
  rw [abs_of_pos hτ]
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hb hωd, mul_pos hτ hτc]) (by positivity)

/-- Disproof of the literal printed `ldhoQuadUnderPaper` (`\label{theo:ldho-kernel-st-under}`
`L661–663`): for all nondegenerate positive parameters (`c₀ ≠ 0, τ_c, ω̃_d, b, ε > 0`),
`ldhoQuadUnderPaper` differs strictly from `ldhoQuadUnder` at `r = 0, τ = π / ω̃_d`. -/
theorem ldhoQuadUnderPaper_ne_ldhoQuadUnder_at_pi_div {c₀ τc ωd b ε : ℝ} (hc₀ : c₀ ≠ 0)
    (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 < b) (hε : 0 < ε) :
    ldhoQuadUnderPaper 2 c₀ τc ωd b ε 0 (Real.pi / ωd) ≠
      ldhoQuadUnder 2 c₀ τc ωd b ε 0 (Real.pi / ωd) := by
  set τ : ℝ := Real.pi / ωd
  have hτ : 0 < τ := div_pos Real.pi_pos hωd
  have hωτ : ωd * |τ| = Real.pi := by rw [abs_of_pos hτ]; dsimp [τ]; field_simp [hωd.ne']
  have hphi := ldhoQuadPhi_mem_Ioo_neg_pi_div_two_zero hτc hωd hb hε hτ
  have hsin_neg : Real.sin (ldhoQuadPhi τc ωd b ε τ) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hphi.2])
      (by linarith [hphi.1, Real.pi_pos])
  have hgim_neg : ldhoQuadGim 2 τc ωd b ε 0 τ < 0 := by
    rw [ldhoQuadGim_def, ldhoQuadKappaSq_def]
    simp only [Nat.cast_ofNat, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul,
      zero_add, show (2 : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2 = ldhoQuadPhi τc ωd b ε τ by ring]
    exact div_neg_of_neg_of_pos hsin_neg (by positivity)
  have hdiff : ldhoQuadUnder 2 c₀ τc ωd b ε 0 τ - ldhoQuadUnderPaper 2 c₀ τc ωd b ε 0 τ ≠ 0 := by
    rw [ldhoQuadUnder_sub_ldhoQuadUnderPaper, hωτ, Real.sin_pi, Real.cos_pi]
    have hfac : (0 : ℝ) - (-1 : ℝ) / (2 * ωd * τc) = 1 / (2 * ωd * τc) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc₀)
      (Real.exp_pos _).ne') hgim_neg.ne) (by positivity)
  exact Ne.symm (sub_ne_zero.mp hdiff)

/-- Disproof of the literal printed underdamped temporal marginal formula
(`\label{eq:ldho-under-marginal-t}`, `L789–791`) at `d = 2, τ = π / ω̃_d`. -/
theorem ldhoQuadUnderPaper_temporalMarginal_ne {c₀ τc ωd b ε : ℝ} (hc₀ : c₀ ≠ 0) (hτc : 0 < τc)
    (hωd : 0 < ωd) (hb : 0 < b) (hε : 0 < ε) :
    temporalMarginal (ldhoQuadUnderPaper 2 c₀ τc ωd b ε) (Real.pi / ωd) ≠
      temporalMarginal (ldhoQuadUnder 2 c₀ τc ωd b ε) (Real.pi / ωd) := by
  rw [temporalMarginal_apply, temporalMarginal_apply]
  exact ldhoQuadUnderPaper_ne_ldhoQuadUnder_at_pi_div hc₀ hτc hωd hb hε

/-- Disproof of literal `ldhoQuadUnderPaper` as the space-time inverse Fourier transform of
`ldhoQuadSpectralRadial` (`\label{theo:ldho-kernel-st-under}`, `L661–663`). -/
theorem ldhoQuadUnderPaper_ne_spacetimeIFT {σ₀ ω₀ τc b ε : ℝ} (hσ₀ : σ₀ ≠ 0) (hτc : 0 < τc)
    (hreg : 1 / 2 < ω₀ * τc) (hb : 0 < b) (hε : 0 < ε) :
    ((ldhoQuadUnderPaper 2 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) b ε ‖(0 :
        EuclideanSpace ℝ (Fin 2))‖ (Real.pi / ldhoOmegaD ω₀ τc) : ℝ) : ℂ) ≠
      spacetimeIFT 2 (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ))
        0 (Real.pi / ldhoOmegaD ω₀ τc) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  have hc₀ : ldhoC0 σ₀ ω₀ τc ≠ 0 := by rw [ldhoC0_apply]; positivity
  rw [spacetimeIFT_ldhoQuadSpectral_under 2 σ₀ hτc hreg hb.le hε 0 _, norm_zero]
  exact fun h ↦ ldhoQuadUnderPaper_ne_ldhoQuadUnder_at_pi_div hc₀ hτc
    (ldhoOmegaD_pos_of_underdamped hτc hreg) hb hε (Complex.ofReal_injective h)

/-- At the Figure 3 hyperparameters (`d = 2, τ̃_c = 3, ω̃_d = 3 π / 2, b = 2 / 5, ε = 3, r = 0,
τ = 2 / 3 = π / ω̃_d`, `\label{fig:kernel_under_2}` `L984`) with `c₀ > 0`, the Fourier-exact
kernel `ldhoQuadUnder` is strictly more negative than `ldhoQuadUnderPaper`. -/
theorem ldhoQuadUnder_fig3_lt_paper {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ldhoQuadUnder 2 c₀ 3 (3 * Real.pi / 2) (2 / 5) 3 0 (2 / 3) <
      ldhoQuadUnderPaper 2 c₀ 3 (3 * Real.pi / 2) (2 / 5) 3 0 (2 / 3) := by
  set τ : ℝ := 2 / 3
  have hτ : 0 < τ := by norm_num
  have hωd : 0 < (3 * Real.pi / 2 : ℝ) := by positivity
  have hωτ : (3 * Real.pi / 2) * |τ| = Real.pi := by
    rw [abs_of_pos hτ]; dsimp [τ]; ring
  have hphi := ldhoQuadPhi_mem_Ioo_neg_pi_div_two_zero (τc := 3) (b := 2 / 5) (ε := 3)
    (by norm_num) hωd (by norm_num) (by norm_num) hτ
  have hsin_neg : Real.sin (ldhoQuadPhi 3 (3 * Real.pi / 2) (2 / 5) 3 τ) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hphi.2])
      (by linarith [hphi.1, Real.pi_pos])
  have hgim_neg : ldhoQuadGim 2 3 (3 * Real.pi / 2) (2 / 5) 3 0 τ < 0 := by
    rw [ldhoQuadGim_def, ldhoQuadKappaSq_def]
    simp only [Nat.cast_ofNat, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul,
      zero_add, show (2 : ℝ) * ldhoQuadPhi 3 (3 * Real.pi / 2) (2 / 5) 3 τ / 2 =
        ldhoQuadPhi 3 (3 * Real.pi / 2) (2 / 5) 3 τ by ring]
    exact div_neg_of_neg_of_pos hsin_neg (by positivity)
  rw [← sub_lt_zero, ldhoQuadUnder_sub_ldhoQuadUnderPaper, hωτ, Real.sin_pi, Real.cos_pi]
  have hfac : (0 : ℝ) - (-1 : ℝ) / (2 * (3 * Real.pi / 2) * 3) = 1 / (9 * Real.pi) := by ring
  rw [hfac]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hc₀) (Real.exp_pos _)) hgim_neg)
    (by positivity)

/-! ### 5. Erratum 4: Quadratic Underdamped VLRT Formula (`eq:ldho-kernel-st-under-tauc-infty`) -/

private lemma ldhoQuadPhi0_mem_Ioo_neg_pi_div_two_zero {ω₀ b ε τ : ℝ} (hω₀ : 0 < ω₀)
    (hb : 0 < b) (hε : 0 < ε) (hτ : 0 < τ) :
    ldhoQuadPhi0 ω₀ b ε τ ∈ Ioo (-(Real.pi / 2)) 0 := by
  rw [ldhoQuadPhi0_def]
  refine ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_zero.mpr ?_⟩
  rw [abs_of_pos hτ]
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hb hω₀, hτ]) hε

/-- Disproof of temporal symmetry for `ldhoQuadVLRTPaper`
(`\label{eq:ldho-kernel-st-under-tauc-infty}`, `L810`): for all `c₀ ≠ 0, ω₀ > 0, b > 0, ε > 0`,
`C_paper(0, -τ) ≠ C_paper(0, τ)` at `τ = π / (2 ω₀)`. -/
theorem ldhoQuadVLRTPaper_neg_ne {c₀ ω₀ b ε : ℝ} (hc₀ : c₀ ≠ 0) (hω₀ : 0 < ω₀) (hb : 0 < b)
    (hε : 0 < ε) :
    ldhoQuadVLRTPaper 2 c₀ ω₀ b ε 0 (-(Real.pi / (2 * ω₀))) ≠
      ldhoQuadVLRTPaper 2 c₀ ω₀ b ε 0 (Real.pi / (2 * ω₀)) := by
  set τ : ℝ := Real.pi / (2 * ω₀)
  have hτ : 0 < τ := div_pos Real.pi_pos (by positivity)
  have hωτ : ω₀ * τ = Real.pi / 2 := by dsimp [τ]; field_simp [hω₀.ne']
  have hphi := ldhoQuadPhi0_mem_Ioo_neg_pi_div_two_zero hω₀ hb hε hτ
  have hsin_neg : Real.sin (ldhoQuadPhi0 ω₀ b ε τ) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hphi.2])
      (by linarith [hphi.1, Real.pi_pos])
  rw [ldhoQuadVLRTPaper_def, ldhoQuadVLRTPaper_def]
  simp only [Nat.cast_ofNat, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one, abs_neg,
    add_zero]
  have h1 : Real.cos (ω₀ * -τ + (2 : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2) =
      Real.sin (ldhoQuadPhi0 ω₀ b ε τ) := by
    rw [mul_neg, hωτ, show -(Real.pi / 2) + (2 : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2 =
        -(Real.pi / 2 - ldhoQuadPhi0 ω₀ b ε τ) by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub]
  have h2 : Real.cos (ω₀ * τ + (2 : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2) =
      -Real.sin (ldhoQuadPhi0 ω₀ b ε τ) := by
    rw [hωτ, show Real.pi / 2 + (2 : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2 =
        Real.pi / 2 + ldhoQuadPhi0 ω₀ b ε τ by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub]
  have hphi_neg : ldhoQuadPhi0 ω₀ b ε (-τ) = ldhoQuadPhi0 ω₀ b ε τ := by simp [ldhoQuadPhi0_def]
  rw [hphi_neg, h1, h2]
  intro heq
  have hden_ne : (4 * Real.pi) ^ ((2 : ℝ) / 2) *
      (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((2 : ℝ) / 4) ≠ 0 := by positivity
  have hmul : c₀ * Real.sin (ldhoQuadPhi0 ω₀ b ε τ) =
      -(c₀ * Real.sin (ldhoQuadPhi0 ω₀ b ε τ)) := by
    have h' := congrArg (· * ((4 * Real.pi) ^ ((2 : ℝ) / 2) *
      (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((2 : ℝ) / 4))) heq
    rw [div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne] at h'
    linarith
  have h0 : c₀ * Real.sin (ldhoQuadPhi0 ω₀ b ε τ) = 0 := by linarith
  exact (mul_ne_zero hc₀ hsin_neg.ne) h0

/-- The literal printed VLRT expression `ldhoQuadVLRTPaper` violates `IsFullySymmetric` in `d = 2`
for all `c₀ ≠ 0, ω₀ > 0, b > 0, ε > 0`. -/
theorem not_isFullySymmetric_ldhoQuadVLRTPaper {c₀ ω₀ b ε : ℝ} (hc₀ : c₀ ≠ 0) (hω₀ : 0 < ω₀)
    (hb : 0 < b) (hε : 0 < ε) :
    ¬ IsFullySymmetric 2 fun (r : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) ↦
      ldhoQuadVLRTPaper 2 c₀ ω₀ b ε ‖r‖ τ := by
  intro hsymm
  have heq := ((isFullySymmetric_iff.mp hsymm) 0 (Real.pi / (2 * ω₀))).1
  rw [norm_zero] at heq
  exact ldhoQuadVLRTPaper_neg_ne hc₀ hω₀ hb hε heq

/-- Because `ldhoQuadVLRTPaper` breaks temporal symmetry `C(0, -τ) = C(0, τ)`, it is not a
valid `IsCovarianceKernel`. -/
theorem not_isCovarianceKernel_ldhoQuadVLRTPaper {c₀ ω₀ b ε : ℝ} (hc₀ : c₀ ≠ 0) (hω₀ : 0 < ω₀)
    (hb : 0 < b) (hε : 0 < ε) :
    ¬ ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel 2 fun r τ ↦
      ldhoQuadVLRTPaper 2 c₀ ω₀ b ε ‖r‖ τ) := by
  intro hcov
  have heq := hcov.symm (0, 0) (0, Real.pi / (2 * ω₀))
  simp only [spatiotemporalLagKernel_apply, sub_self, norm_zero, zero_sub, sub_zero] at heq
  exact ldhoQuadVLRTPaper_neg_ne hc₀ hω₀ hb hε heq

/-- Discrepancy at `r = 0, τ = π / (2 ω₀)` between `ldhoQuadVLRTPaper` and the true VLRT limit
`ldhoQuadVLRT`. -/
theorem ldhoQuadVLRTPaper_ne_ldhoQuadVLRT {c₀ ω₀ b ε : ℝ} (hc₀ : c₀ ≠ 0) (hω₀ : 0 < ω₀)
    (hb : 0 < b) (hε : 0 < ε) :
    ldhoQuadVLRTPaper 2 c₀ ω₀ b ε 0 (Real.pi / (2 * ω₀)) ≠
      ldhoQuadVLRT 2 c₀ ω₀ b ε 0 (Real.pi / (2 * ω₀)) := by
  set τ : ℝ := Real.pi / (2 * ω₀)
  have hτ : 0 < τ := div_pos Real.pi_pos (by positivity)
  have hωτ : ω₀ * τ = Real.pi / 2 := by dsimp [τ]; field_simp [hω₀.ne']
  have hphi := ldhoQuadPhi0_mem_Ioo_neg_pi_div_two_zero hω₀ hb hε hτ
  have hsin_neg : Real.sin (ldhoQuadPhi0 ω₀ b ε τ) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hphi.2])
      (by linarith [hphi.1, Real.pi_pos])
  rw [ldhoQuadVLRTPaper_def, ldhoQuadVLRT_def]
  simp only [Nat.cast_ofNat, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one,
    abs_of_pos hτ, add_zero, sub_zero]
  rw [hωτ,
    show Real.pi / 2 + (2 : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2 =
      Real.pi / 2 + ldhoQuadPhi0 ω₀ b ε τ by ring,
    show Real.pi / 2 - (2 : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2 =
      Real.pi / 2 - ldhoQuadPhi0 ω₀ b ε τ by ring,
    Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
    Real.cos_pi_div_two_sub]
  intro heq
  have hden_ne : (4 * Real.pi) ^ ((2 : ℝ) / 2) *
      (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * τ ^ 2) ^ ((2 : ℝ) / 4) ≠ 0 := by positivity
  have h' := congrArg (· * ((4 * Real.pi) ^ ((2 : ℝ) / 2) *
    (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * τ ^ 2) ^ ((2 : ℝ) / 4))) heq
  rw [div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne] at h'
  have h0 : c₀ * Real.sin (ldhoQuadPhi0 ω₀ b ε τ) = 0 := by linarith
  exact (mul_ne_zero hc₀ hsin_neg.ne) h0

/-- Disproof of convergence of `ldhoQuadUnder` to `ldhoQuadVLRTPaper` as `τ̃_c → ∞`
(`\label{eq:ldho-kernel-st-under-tauc-infty}`, `L810`). -/
theorem not_tendsto_ldhoQuadUnder_ldhoQuadVLRTPaper {c₀ ω₀ b ε : ℝ} (hc₀ : c₀ ≠ 0) (hω₀ : 0 < ω₀)
    (hb : 0 < b) (hε : 0 < ε) :
    ¬ Tendsto (fun τc : ℝ ↦ ldhoQuadUnder 2 c₀ τc (ldhoOmegaD ω₀ τc) b ε 0 (Real.pi / (2 * ω₀)))
      atTop (𝓝 (ldhoQuadVLRTPaper 2 c₀ ω₀ b ε 0 (Real.pi / (2 * ω₀)))) := by
  intro ht
  exact (ldhoQuadVLRTPaper_ne_ldhoQuadVLRT hc₀ hω₀ hb hε)
    (tendsto_nhds_unique ht (tendsto_ldhoQuadUnder_atTop 2 c₀ hω₀ hb.le hε 0 _))

/-! ### 6. Erratum 5: Linear Underdamped Signed `τ` (`theo:ldho-kernel-st-under-linear`) -/

/-- Exact phase simplification `ldhoLinGamma τc ωd ξ ε 0 τ = 2 * ldhoLinPhi τc ωd ξ ε τ` at
`r = 0` for positive parameters (`0 < τ_c, 0 < ω̃_d, 0 < ξ, 0 < ε, 0 < τ`). -/
theorem ldhoLinGamma_zero_eq_two_mul_phi {τc ωd ξ ε τ : ℝ} (hτc : 0 < τc) (hωd : 0 < ωd)
    (hξ : 0 < ξ) (hε : 0 < ε) (hτ : 0 < τ) :
    ldhoLinGamma τc ωd ξ ε 0 τ = 2 * ldhoLinPhi τc ωd ξ ε τ := by
  set aRe := ldhoLinARe τc ξ ε τ
  set aIm := ldhoLinAIm ωd ξ τ
  have haRe : 0 < aRe := by dsimp [aRe]; rw [ldhoLinARe_def]; positivity
  have haIm : 0 < aIm := by
    dsimp [aIm]; rw [ldhoLinAIm_def, abs_of_pos hτ]; positivity
  set z : ℂ := ((aRe : ℂ) + Complex.I * (aIm : ℂ)) ^ 2 + (0 : ℂ) ^ 2
  have hz_im : 0 < z.im := by
    have : z.im = 2 * aRe * aIm := by dsimp [z]; simp [sq, Complex.mul_im]; ring
    rw [this]; positivity
  have hz_re : z.re = aRe ^ 2 - aIm ^ 2 := by
    dsimp [z]; simp [sq, Complex.mul_re]
  have hz_norm : ‖z‖ = aRe ^ 2 + aIm ^ 2 := by
    have hsq : ‖((aRe : ℂ) + Complex.I * (aIm : ℂ))‖ ^ 2 = aRe ^ 2 + aIm ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im]; ring
    have hzeq : z = ((aRe : ℂ) + Complex.I * (aIm : ℂ)) ^ 2 := by simp [z]
    rw [hzeq, norm_pow, hsq]
  have hphi_pos : 0 < ldhoLinPhi τc ωd ξ ε τ := by
    rw [ldhoLinPhi_def, Real.arctan_pos]; exact div_pos haIm haRe
  have hphi_lt : ldhoLinPhi τc ωd ξ ε τ < Real.pi / 2 := by
    rw [ldhoLinPhi_def]; exact Real.arctan_lt_pi_div_two _
  have hcos_eq : Real.cos (2 * ldhoLinPhi τc ωd ξ ε τ) = z.re / ‖z‖ := by
    rw [hz_re, hz_norm, ldhoLinPhi_def, Real.cos_two_mul, Real.cos_arctan]
    have hs := div_pos haIm haRe
    have hden : 0 < 1 + (aIm / aRe) ^ 2 := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt hden.le]
    field_simp [haRe.ne', hden.ne']; ring
  rw [ldhoLinGamma_def]
  change Complex.arg z = 2 * ldhoLinPhi τc ωd ξ ε τ
  rw [Complex.arg_of_im_pos hz_im, ← hcos_eq, Real.arccos_cos (by linarith) (by linarith)]

/-- Exact discrepancy `C_paper(0, τ) - C_paper(0, -τ)` in `d = 1` for `ldhoLinUnderPaper`
(`\label{theo:ldho-kernel-st-under-linear}` `L1042–1044`, `\label{eq:F1-2}` `L2349–2352`). -/
theorem ldhoLinUnderPaper_sub_neg_zero (c₀ : ℝ) {τc ωd ξ ε τ : ℝ} (hτc : 0 < τc) (hωd : 0 < ωd)
    (hξ : 0 < ξ) (hε : 0 < ε) (hτ : 0 < τ) :
    ldhoLinUnderPaper 1 c₀ τc ωd ξ ε 0 τ - ldhoLinUnderPaper 1 c₀ τc ωd ξ ε 0 (-τ) =
      2 * c₀ * Real.exp (-τ / (2 * τc)) * ldhoLinG0 1 τc ωd ξ ε 0 τ *
        Real.sin (ωd * τ) * Real.cos (ldhoLinPhi τc ωd ξ ε τ) *
        (1 / (2 * ωd * τc) - ldhoLinAIm ωd ξ τ / ldhoLinARe τc ξ ε τ) := by
  set φ := ldhoLinPhi τc ωd ξ ε τ
  have hgam_eq : ldhoLinGamma τc ωd ξ ε 0 τ = 2 * φ :=
    ldhoLinGamma_zero_eq_two_mul_phi hτc hωd hξ hε hτ
  have hgam_even : ldhoLinGamma τc ωd ξ ε 0 (-τ) = ldhoLinGamma τc ωd ξ ε 0 τ := by
    simp [ldhoLinGamma_def, ldhoLinARe_def, ldhoLinAIm_def]
  have hphi_even : ldhoLinPhi τc ωd ξ ε (-τ) = ldhoLinPhi τc ωd ξ ε τ := by
    simp [ldhoLinPhi_def, ldhoLinARe_def, ldhoLinAIm_def]
  have hg0_even : ldhoLinG0 1 τc ωd ξ ε 0 (-τ) = ldhoLinG0 1 τc ωd ξ ε 0 τ := by
    simp [ldhoLinG0_def, ldhoLinARe_def, ldhoLinAIm_def]
  have htan : Real.sin φ = (ldhoLinAIm ωd ξ τ / ldhoLinARe τc ξ ε τ) * Real.cos φ := by
    have hcos_pos : 0 < Real.cos φ := by
      dsimp [φ]; rw [ldhoLinPhi_def, Real.cos_arctan]; positivity
    rw [← div_eq_iff hcos_pos.ne', ← Real.tan_eq_sin_div_cos]
    dsimp [φ]; rw [ldhoLinPhi_def, Real.tan_arctan]
  rw [ldhoLinUnderPaper_def, ldhoLinUnderPaper_def, Nat.cast_one, abs_neg, abs_of_pos hτ,
    hgam_even, hphi_even, hg0_even, hgam_eq]
  rw [show ωd * τ + (1 + 1) * (2 * φ) / 2 - φ = φ + ωd * τ by ring,
    show ωd * -τ + (1 + 1) * (2 * φ) / 2 - φ = φ - ωd * τ by ring,
    Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  linear_combination
    -2 * c₀ * Real.exp (-τ / (2 * τc)) * ldhoLinG0 1 τc ωd ξ ε 0 τ * Real.sin (ωd * τ) * htan

private lemma exists_tau_ldhoLinUnderPaper_neg_ne_aux (c₀ : ℝ) {τc ωd ξ ε : ℝ} (hc₀ : c₀ ≠ 0)
    (hτc : 0 < τc) (hωd : 0 < ωd) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ldhoLinUnderPaper 1 c₀ τc ωd ξ ε 0 τ ≠ ldhoLinUnderPaper 1 c₀ τc ωd ξ ε 0 (-τ) := by
  have hcos_pos (τ : ℝ) : 0 < Real.cos (ldhoLinPhi τc ωd ξ ε τ) := by
    rw [ldhoLinPhi_def, Real.cos_arctan]; positivity
  have hg0_pos (τ : ℝ) : 0 < ldhoLinG0 1 τc ωd ξ ε 0 τ := by
    rw [ldhoLinG0_def]
    have haRe : 0 < ldhoLinARe τc ξ ε τ := by rw [ldhoLinARe_def]; positivity
    have hgam : 0 < Real.Gamma (((1 : ℕ) : ℝ) + 1) / 2 := by positivity
    simp only [Nat.cast_one, zero_pow two_ne_zero, add_zero, mul_zero, sub_zero]
    have hgam' : 0 < Real.Gamma (((1 : ℝ) + 1) / 2) := by
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one]; exact one_pos
    exact div_pos (mul_pos (div_pos hgam' (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
      (Real.rpow_pos_of_pos (by positivity) _)
  by_cases hcond : 2 * ωd * τc ≤ 1
  · set τ : ℝ := Real.pi / (2 * ωd)
    have hτ : 0 < τ := div_pos Real.pi_pos (by positivity)
    have hωτ : ωd * τ = Real.pi / 2 := by dsimp [τ]; field_simp [hωd.ne']
    have haRe_pos : 0 < ldhoLinARe τc ξ ε τ := by rw [ldhoLinARe_def]; positivity
    have hratio_lt : ldhoLinAIm ωd ξ τ / ldhoLinARe τc ξ ε τ < 1 / (2 * ωd * τc) := by
      rw [ldhoLinAIm_def, ldhoLinARe_def, abs_of_pos hτ]
      have h1 : ξ * τ * ωd / (ξ * τ / (2 * τc) + ε) < ξ * τ * ωd / (ξ * τ / (2 * τc)) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
      have h2 : ξ * τ * ωd / (ξ * τ / (2 * τc)) = 2 * ωd * τc := by
        field_simp [hξ.ne', hτ.ne', hτc.ne']
      have h3 : 2 * ωd * τc ≤ 1 / (2 * ωd * τc) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_pos hωd hτc]
      linarith
    refine ⟨τ, hτ, ?_⟩
    rw [← sub_ne_zero, ldhoLinUnderPaper_sub_neg_zero c₀ hτc hωd hξ hε hτ, hωτ, Real.sin_pi_div_two]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero hc₀) (Real.exp_pos _).ne') (hg0_pos τ).ne') one_ne_zero)
      (hcos_pos τ).ne') (sub_ne_zero.mpr hratio_lt.ne')
  · push Not at hcond
    have hgap : 0 < ωd - 1 / (2 * τc) := by
      rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (ε / (ξ * (ωd - 1 / (2 * τc))) * (2 * ωd / Real.pi))
    set τ : ℝ := ((4 * (k : ℝ) + 1) * Real.pi) / (2 * ωd)
    have hτ : 0 < τ := div_pos (mul_pos (by positivity) Real.pi_pos) (by positivity)
    have hωτ : ωd * τ = (k : ℝ) * (2 * Real.pi) + Real.pi / 2 := by
      dsimp [τ]; field_simp [hωd.ne']; ring
    have hsin : Real.sin (ωd * τ) = 1 := by
      rw [hωτ, show (k : ℝ) * (2 * Real.pi) + Real.pi / 2 =
          Real.pi / 2 + (k : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hτ_gt : ε / (ξ * (ωd - 1 / (2 * τc))) < τ := by
      have hk1 : (ε / (ξ * (ωd - 1 / (2 * τc)))) * (2 * ωd / Real.pi) <
          τ * (2 * ωd / Real.pi) := by
        have htau_eq : (4 * (k : ℝ) + 1) = τ * (2 * ωd / Real.pi) := by
          dsimp [τ]; field_simp [hωd.ne']
        linarith
      exact lt_of_mul_lt_mul_right hk1 (by positivity)
    have hratio_gt : 1 / (2 * ωd * τc) < ldhoLinAIm ωd ξ τ / ldhoLinARe τc ξ ε τ := by
      have haRe_pos : 0 < ldhoLinARe τc ξ ε τ := by rw [ldhoLinARe_def]; positivity
      have h1_lt : 1 < ldhoLinAIm ωd ξ τ / ldhoLinARe τc ξ ε τ := by
        rw [one_lt_div haRe_pos, ldhoLinAIm_def, ldhoLinARe_def, abs_of_pos hτ]
        have hmul := (div_lt_iff₀ (mul_pos hξ hgap)).mp hτ_gt
        linarith [show τ * (ξ * (ωd - 1 / (2 * τc))) = ξ * τ * ωd - ξ * τ / (2 * τc) by
          field_simp [hτc.ne']]
      have h2_lt : 1 / (2 * ωd * τc) < 1 := (div_lt_one (by positivity)).mpr hcond
      linarith
    refine ⟨τ, hτ, ?_⟩
    rw [← sub_ne_zero, ldhoLinUnderPaper_sub_neg_zero c₀ hτc hωd hξ hε hτ, hsin]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero hc₀) (Real.exp_pos _).ne') (hg0_pos τ).ne') one_ne_zero)
      (hcos_pos τ).ne') (sub_ne_zero.mpr hratio_gt.ne)

/-- Disproof of temporal symmetry for the literal printed linear-dispersion underdamped formula
`ldhoLinUnderPaper` (`\label{theo:ldho-kernel-st-under-linear}` `L1042–1044`): for all positive
parameters (`c₀ ≠ 0, τ_c, ω̃_d, ξ, ε > 0`), there exists `τ > 0` with
`C_paper(0, -τ) ≠ C_paper(0, τ)`. -/
theorem exists_tau_ldhoLinUnderPaper_neg_ne {c₀ τc ωd ξ ε : ℝ} (hc₀ : c₀ ≠ 0) (hτc : 0 < τc)
    (hωd : 0 < ωd) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ldhoLinUnderPaper 1 c₀ τc ωd ξ ε 0 (-τ) ≠ ldhoLinUnderPaper 1 c₀ τc ωd ξ ε 0 τ := by
  obtain ⟨τ, hτ, hne⟩ := exists_tau_ldhoLinUnderPaper_neg_ne_aux c₀ hc₀ hτc hωd hξ hε
  exact ⟨τ, hτ, hne.symm⟩

/-- `ldhoLinUnderPaper` violates `IsFullySymmetric` in `d = 1` for all
`c₀ ≠ 0, τ_c, ω̃_d, ξ, ε > 0`. -/
theorem not_isFullySymmetric_ldhoLinUnderPaper {c₀ τc ωd ξ ε : ℝ} (hc₀ : c₀ ≠ 0) (hτc : 0 < τc)
    (hωd : 0 < ωd) (hξ : 0 < ξ) (hε : 0 < ε) :
    ¬ IsFullySymmetric 1 fun (r : EuclideanSpace ℝ (Fin 1)) (τ : ℝ) ↦
      ldhoLinUnderPaper 1 c₀ τc ωd ξ ε ‖r‖ τ := by
  intro hsymm
  obtain ⟨τ, _, hne⟩ := exists_tau_ldhoLinUnderPaper_neg_ne hc₀ hτc hωd hξ hε
  have heq := ((isFullySymmetric_iff.mp hsymm) 0 τ).1
  rw [norm_zero] at heq
  exact hne heq

/-- Because `ldhoLinUnderPaper` breaks `C(0, -τ) = C(0, τ)`, it is not a valid `IsCovarianceKernel`.
-/
theorem not_isCovarianceKernel_ldhoLinUnderPaper {c₀ τc ωd ξ ε : ℝ} (hc₀ : c₀ ≠ 0) (hτc : 0 < τc)
    (hωd : 0 < ωd) (hξ : 0 < ξ) (hε : 0 < ε) :
    ¬ ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel 1 fun r τ ↦
      ldhoLinUnderPaper 1 c₀ τc ωd ξ ε ‖r‖ τ) := by
  intro hcov
  obtain ⟨τ, _, hne⟩ := exists_tau_ldhoLinUnderPaper_neg_ne hc₀ hτc hωd hξ hε
  have heq := hcov.symm (0, 0) (0, τ)
  simp only [spatiotemporalLagKernel_apply, sub_self, norm_zero, zero_sub, sub_zero] at heq
  exact hne heq

/-- Disproof of the literal `ldhoLinUnderPaper` formula as a temporal marginal
(`\label{eq:C-r0-tau-under-marginal-r-ok}`, `L2417`) and as the space-time inverse Fourier
transform of `ldhoLinSpectralRadial` (`\label{theo:ldho-kernel-st-under-linear}`, `L1042–1044`)
at negative lag `-τ`. -/
theorem exists_tau_ldhoLinUnderPaper_ne_spacetimeIFT {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hτc : 0 < τc) (hreg : 1 / 2 < ω₀ * τc) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      temporalMarginal (ldhoLinUnderPaper 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε) (-τ) ≠
          temporalMarginal (ldhoLinUnder 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε) (-τ) ∧
        ((ldhoLinUnderPaper 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε
            ‖(0 : EuclideanSpace ℝ (Fin 1))‖ (-τ) : ℝ) : ℂ) ≠
          spacetimeIFT 1 (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) 0 (-τ) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  have hc₀ : ldhoC0 σ₀ ω₀ τc ≠ 0 := by rw [ldhoC0_apply]; positivity
  obtain ⟨τ, hτ, hne⟩ := exists_tau_ldhoLinUnderPaper_neg_ne hc₀ hτc
    (ldhoOmegaD_pos_of_underdamped hτc hreg) hξ hε
  have hpos_eq : ldhoLinUnder 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε 0 τ =
      ldhoLinUnderPaper 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε 0 τ := by
    rw [ldhoLinUnder_def, ldhoLinUnderPaper_def, abs_of_pos hτ]
  have heven : ldhoLinUnder 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε 0 (-τ) =
      ldhoLinUnder 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε 0 τ := by
    simp [ldhoLinUnder_def, ldhoLinG0_def, ldhoLinGamma_def, ldhoLinPhi_def, ldhoLinARe_def,
      ldhoLinAIm_def]
  have hne_exact : ldhoLinUnderPaper 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε 0 (-τ) ≠
      ldhoLinUnder 1 (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε 0 (-τ) := by
    rw [heven, hpos_eq]; exact hne
  refine ⟨τ, hτ, ?_, ?_⟩
  · rwa [temporalMarginal_apply, temporalMarginal_apply]
  · rw [spacetimeIFT_ldhoLinSpectral_under 1 σ₀ hτc hreg hξ.le hε 0 (-τ), norm_zero]
    exact fun h ↦ hne_exact (Complex.ofReal_injective h)

/-! ### 7. Erratum 6: Linear Overdamped Missing `a_s, a_f` Numerators (`L1066–2525`) -/

/-- Exact factor `ε` omitted in `ldhoLinOverPaper` (`\label{theo:ldho-kernel-st-over-linear}`
`L1066–1068`, `\label{theo:ldho-kernel-st-over-lin}` `L2449`) at `τ = 0`:
`ldhoLinOver d c₀ τc ωd ξ ε r 0 = ε * ldhoLinOverPaper d c₀ τc ωd ξ ε r 0`. -/
theorem ldhoLinOver_tau_zero_eq_eps_mul_paper (d : ℕ) (c₀ τc ωd ξ ε r : ℝ) :
    ldhoLinOver d c₀ τc ωd ξ ε r 0 = ε * ldhoLinOverPaper d c₀ τc ωd ξ ε r 0 := by
  rw [ldhoLinOver_def, ldhoLinOverPaper_def]
  simp only [abs_zero, mul_zero, zero_div, zero_add, Real.exp_zero]
  ring

private lemma ldhoLinOver_tau_zero_eval (d : ℕ) (c₀ : ℝ) {τc ωd : ℝ} (hτc : 0 < τc)
    (hωd : ωd ≠ 0) (ξ ε r : ℝ) :
    ldhoLinOver d c₀ τc ωd ξ ε r 0 =
      c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ε / (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
  rw [ldhoLinOver_def, ldhoLinC0Star_apply, ldhoBetaFast_apply, ldhoBetaSlow_apply]
  simp only [abs_zero, mul_zero, zero_div, zero_add, Real.exp_zero]
  field_simp [hωd, hτc.ne']; ring

/-- Disproof of the literal printed overdamped linear-dispersion kernel `ldhoLinOverPaper`
at `τ = 0` for all `c₀ ≠ 0, τ_c > 0, ω̃_d ≠ 0, ε > 0, ε ≠ 1` (covering both
`\label{theo:ldho-kernel-st-over-linear}` `L1066–1068`, `\label{theo:ldho-kernel-st-over-lin}`
`L2449`, and `\label{eq:ldho-over-linear-marginal-t}` `L2522` at `r = 0`). -/
theorem ldhoLinOverPaper_ne_ldhoLinOver_tau_zero (d : ℕ) {c₀ τc ωd ξ ε r : ℝ} (hc₀ : c₀ ≠ 0)
    (hτc : 0 < τc) (hωd : ωd ≠ 0) (hε : 0 < ε) (hε1 : ε ≠ 1) :
    ldhoLinOverPaper d c₀ τc ωd ξ ε r 0 ≠ ldhoLinOver d c₀ τc ωd ξ ε r 0 := by
  intro heq
  have h0 : (ε - 1) * ldhoLinOverPaper d c₀ τc ωd ξ ε r 0 = 0 := by
    have hmul := ldhoLinOver_tau_zero_eq_eps_mul_paper d c₀ τc ωd ξ ε r
    linarith
  have hp : ldhoLinOverPaper d c₀ τc ωd ξ ε r 0 ≠ 0 := by
    intro hp0
    have h1 := ldhoLinOver_tau_zero_eq_eps_mul_paper d c₀ τc ωd ξ ε r
    rw [hp0, mul_zero, ldhoLinOver_tau_zero_eval d c₀ hτc hωd ξ ε r] at h1
    have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpi : 0 < Real.pi ^ (((d : ℝ) + 1) / 2) := by positivity
    have hden : (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hnum : c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) * ε ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc₀ (div_ne_zero hgam.ne' hpi.ne')) hε.ne'
    exact (div_ne_zero hnum hden) h1
  exact (mul_ne_zero (sub_ne_zero.mpr hε1) hp) h0

/-- Disproof of literal `ldhoLinOverPaper` as the space-time inverse Fourier transform of
`ldhoLinSpectralRadial` at `τ = 0` whenever `σ₀ ≠ 0, ε ≠ 1`. -/
theorem ldhoLinOverPaper_ne_spacetimeIFT_tau_zero (d : ℕ) {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hreg : ω₀ * τc < 1 / 2) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (hε1 : ε ≠ 1) (r : EuclideanSpace ℝ (Fin d)) :
    ((ldhoLinOverPaper d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε ‖r‖ 0 : ℝ) : ℂ) ≠
      spacetimeIFT d (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r 0 := by
  have hc₀ : ldhoC0 σ₀ ω₀ τc ≠ 0 := by rw [ldhoC0_apply]; positivity
  have hωd : ldhoOmegaD ω₀ τc ≠ 0 :=
    (pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc hreg) (by positivity)).ne'
  rw [spacetimeIFT_ldhoLinSpectral_over d σ₀ hω₀ hτc hreg hξ hε r 0]
  exact fun h ↦ ldhoLinOverPaper_ne_ldhoLinOver_tau_zero d hc₀ hτc hωd hε hε1
    (Complex.ofReal_injective h)

/-- Disproof of the literal printed overdamped spatial marginal
(`\label{eq:ldho-over-linear-marginal-r}`, `L2517`), which omits the factor `ε` and therefore
disagrees with both `spatialMarginal (ldhoLinOver ...)` and `spatialMarginal (ldhoLinUnder ...)`
(`L2525`) whenever `c₀ ≠ 0, ε > 0, ε ≠ 1`. -/
theorem ldhoLinOverPaper_spatialMarginal_ne (d : ℕ) {c₀ ω₀ τc ξ ε : ℝ} (hc₀ : c₀ ≠ 0)
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hreg : ω₀ * τc < 1 / 2) (hε : 0 < ε) (hε1 : ε ≠ 1)
    (r : ℝ) :
    let pref := c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2))
    pref / (r ^ 2 + ε ^ 2) ^ (((d : ℝ) + 1) / 2) ≠
      spatialMarginal (ldhoLinOver d c₀ τc (ldhoOmegaD ω₀ τc) ξ ε) r ∧
      pref / (r ^ 2 + ε ^ 2) ^ (((d : ℝ) + 1) / 2) ≠
        spatialMarginal (ldhoLinUnder d c₀ τc (ldhoOmegaD ω₀ τc) ξ ε) r := by
  dsimp only
  have hover := ldhoLinOver_spatialMarginal d c₀ hω₀ hτc hreg ξ ε r
  have hunder := ldhoLinUnder_spatialMarginal d c₀ τc (ldhoOmegaD ω₀ τc) ξ hε r
  have hne : c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) /
      (r ^ 2 + ε ^ 2) ^ (((d : ℝ) + 1) / 2) ≠
      c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) * ε /
        (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
    intro heq
    rw [add_comm (r ^ 2) (ε ^ 2), div_eq_div_iff (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne'] at heq
    have hpow_ne : (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h1 := mul_right_cancel₀ hpow_ne heq
    have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpref : c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) ≠ 0 :=
      mul_ne_zero hc₀ (div_ne_zero hgam.ne' (by positivity))
    have hprod : c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        (1 - ε) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | hdiff
    · exact hpref h0
    · exact hε1 (by linarith)
  exact ⟨hover ▸ hne, hunder ▸ hne⟩

/-- Disproof of the literal printed Poisson inverse Fourier transform (`\label{eq:Cj-r-over-lin}`,
`L2495`) which omits the numerator factor `a`: for every `0 < a` with `a ≠ 1` and `r : ℝ^d`, the
`a`-omitted expression disagrees with `MeasureTheory.fourierPhysInv (exp (-a ‖k‖))`. -/
theorem fourierPhysInv_exp_neg_mul_norm_ne_linOver_paper (d : ℕ) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≠ 1) (r : EuclideanSpace ℝ (Fin d)) :
    (((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) /
        (‖r‖ ^ 2 + a ^ 2) ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) ≠
      MeasureTheory.fourierPhysInv
        (fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(a : ℂ) * (‖k‖ : ℂ))) r := by
  intro heq
  have hift := MeasureTheory.fourierPhysInv_cexp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d))
    (a := (a : ℂ)) (by simpa using ha) r
  rw [hift, finrank_euclideanSpace_fin] at heq
  have hre := congrArg Complex.re heq
  have hcast : (((Real.Gamma (((d : ℝ) + 1) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
      (a : ℂ) * ((a : ℂ) ^ 2 + (‖r‖ ^ 2 : ℂ)) ^ (-(((d : ℂ) + 1) / 2))).re =
      Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) * a /
        (‖r‖ ^ 2 + a ^ 2) ^ (((d : ℝ) + 1) / 2) := by
    rw [show ((a : ℂ) ^ 2 + (‖r‖ ^ 2 : ℂ)) ^ (-(((d : ℂ) + 1) / 2)) =
        (((a ^ 2 + ‖r‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) from by
      rw [show (a : ℂ) ^ 2 + (‖r‖ ^ 2 : ℂ) = ((a ^ 2 + ‖r‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show -(((d : ℂ) + 1) / 2) = ((-(((d : ℝ) + 1) / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by positivity)]]
    simp only [Complex.ofReal_re, ← Complex.ofReal_mul]
    rw [Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (by positivity), add_comm (a ^ 2)]
    ring
  rw [Complex.ofReal_re, hcast] at hre
  have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden_ne : (‖r‖ ^ 2 + a ^ 2) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1 := mul_right_cancel₀ hden_ne
    ((div_eq_div_iff hden_ne hden_ne).mp hre)
  have hpref : Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
    div_ne_zero hgam.ne' (by positivity)
  have hprod : (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
      (1 - a) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h0 | hdiff
  · exact hpref h0
  · exact ha1 (by linarith)

/-! ### 8. Erratum 7: Linear Critically Damped `C₁`, `C₂`, and `-ξ k` Discrepancies -/

/-- Disproof of the literal printed `C₁` formula (`\label{eq:C1-crit-ift-linear}`, `L2592`) which
omits `a_Re` in the numerator whenever `a_Re ≠ 1`. -/
theorem ldhoLinCritC1_paper_ne_exact (d : ℕ) {τc ξ ε r τ : ℝ} (hτc : 0 < τc) (hξ : 0 ≤ ξ)
    (hε : 0 < ε) (ha1 : ldhoLinARe τc ξ ε τ ≠ 1) :
    (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) /
        (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 1) / 2) ≠
      ldhoLinCritC1 d τc ξ ε r τ := by
  rw [ldhoLinCritC1_def]
  intro heq
  have ha_pos : 0 < ldhoLinARe τc ξ ε τ := by rw [ldhoLinARe_def]; positivity
  have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden_ne : (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1 := mul_right_cancel₀ hden_ne ((div_eq_div_iff hden_ne hden_ne).mp heq)
  have hpref : Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
    div_ne_zero hgam.ne' (by positivity)
  have hprod : (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
      (1 - ldhoLinARe τc ξ ε τ) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h0 | hdiff
  · exact hpref h0
  · exact ha1 (by linarith)

/-- Qualitative sign error in the literal printed `C₂` formula (`\label{eq:C2-crit-ift-linear}`,
`L2607`): the exact `C₂(r, τ) = -∂ C₁ / ∂ a_Re` is strictly negative whenever `d a_Re² < r²`,
whereas the printed `(d + 1) pref a_Re / (r² + a_Re²)^{(d+3)/2}` is strictly positive for all
`r : ℝ`. -/
theorem ldhoLinCritC2_lt_zero_of_lt (d : ℕ) {τc ξ ε r τ : ℝ} (hτc : 0 < τc) (hξ : 0 ≤ ξ)
    (hε : 0 < ε) (hlt : (d : ℝ) * ldhoLinARe τc ξ ε τ ^ 2 < r ^ 2) :
    ldhoLinCritC2 d τc ξ ε r τ < 0 ∧
      0 < ((d : ℝ) + 1) * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ldhoLinARe τc ξ ε τ / (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 3) / 2) := by
  have ha_pos : 0 < ldhoLinARe τc ξ ε τ := by rw [ldhoLinARe_def]; positivity
  have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden_pos : 0 < (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 3) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [ldhoLinCritC2_def]
  refine ⟨div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hden_pos, ?_⟩
  positivity

/-- Disproof of the literal printed `C₂` formula (`\label{eq:C2-crit-ift-linear}`, `L2607`)
whenever `(d : ℝ) * a_Re^2 - r^2 ≠ ((d : ℝ) + 1) * a_Re` (for instance at `r = 0, a_Re = 1` or at
`r = √((d + 1) * a_Re^2)`). -/
theorem ldhoLinCritC2_paper_ne_exact (d : ℕ) {τc ξ ε r τ : ℝ} (hτc : 0 < τc) (hξ : 0 ≤ ξ)
    (hε : 0 < ε)
    (hne : (d : ℝ) * ldhoLinARe τc ξ ε τ ^ 2 - r ^ 2 ≠
      ((d : ℝ) + 1) * ldhoLinARe τc ξ ε τ) :
    ((d : ℝ) + 1) * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ldhoLinARe τc ξ ε τ / (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 3) / 2) ≠
      ldhoLinCritC2 d τc ξ ε r τ := by
  rw [ldhoLinCritC2_def]
  have ha_pos : 0 < ldhoLinARe τc ξ ε τ := by rw [ldhoLinARe_def]; positivity
  have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden_ne : (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 3) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  intro heq
  have h1 := mul_right_cancel₀ hden_ne ((div_eq_div_iff hden_ne hden_ne).mp heq)
  have hpref : Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
    div_ne_zero hgam.ne' (by positivity)
  have hprod : (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
      (((d : ℝ) + 1) * ldhoLinARe τc ξ ε τ -
        ((d : ℝ) * ldhoLinARe τc ξ ε τ ^ 2 - r ^ 2)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hprod with h0 | hdiff
  · exact hpref h0
  · exact hne (by linarith)

/-- Exact `τ = 0` identity `ldhoLinCrit d c₀ τc ξ ε r 0 = ε * ldhoLinCritPaper d c₀ τc ξ ε r 0`,
refuting `\label{theo:ldho-kernel-st-crtical-linear}` (`L1084–1086`) whenever `c₀ ≠ 0, ε > 0,
ε ≠ 1`. -/
theorem ldhoLinCritPaper_ne_ldhoLinCrit_tau_zero (d : ℕ) {c₀ τc ξ ε r : ℝ} (hc₀ : c₀ ≠ 0)
    (hε : 0 < ε) (hε1 : ε ≠ 1) :
    ldhoLinCrit d c₀ τc ξ ε r 0 = ε * ldhoLinCritPaper d c₀ τc ξ ε r 0 ∧
      ldhoLinCritPaper d c₀ τc ξ ε r 0 ≠ ldhoLinCrit d c₀ τc ξ ε r 0 := by
  have hmul : ldhoLinCrit d c₀ τc ξ ε r 0 = ε * ldhoLinCritPaper d c₀ τc ξ ε r 0 := by
    rw [ldhoLinCrit_def, ldhoLinCritPaper_def, ldhoLinCritC1_def, ldhoLinARe_def]
    simp only [abs_zero, mul_zero, zero_div, zero_add, neg_zero, Real.exp_zero, mul_one, add_zero]
    ring
  refine ⟨hmul, fun heq ↦ ?_⟩
  have hp : ldhoLinCritPaper d c₀ τc ξ ε r 0 ≠ 0 := by
    rw [ldhoLinCritPaper_def, ldhoLinARe_def]
    simp only [abs_zero, mul_zero, zero_div, zero_add, neg_zero, Real.exp_zero, mul_one,
      one_mul, zero_mul, add_zero]
    have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpi : Real.pi ^ (((d : ℝ) + 1) / 2) ≠ 0 := by positivity
    have hden : (r ^ 2 + ε ^ 2) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact mul_ne_zero hc₀ (div_ne_zero (div_ne_zero hgam.ne' hpi) hden)
  have h0 : (ε - 1) * ldhoLinCritPaper d c₀ τc ξ ε r 0 = 0 := by linarith
  exact (mul_ne_zero (sub_ne_zero.mpr hε1) hp) h0

/-- Disproof of `ldhoLinCritPaper` even when `a_Re = 1` (`ε = 1 / 2, ξ = 1, τ_c = 1, τ = 1,
r = 0`), where `C₁` coincides with the printed formula yet the sign error in `C₂` separates
`ldhoLinCritPaper` from `ldhoLinCrit`. -/
theorem ldhoLinCritPaper_ne_ldhoLinCrit_unit_aRe (d : ℕ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    ldhoLinCritPaper d c₀ 1 1 (1 / 2) 0 1 ≠ ldhoLinCrit d c₀ 1 1 (1 / 2) 0 1 := by
  intro heq
  have ha : ldhoLinARe 1 1 (1 / 2) 1 = 1 := by rw [ldhoLinARe_def]; norm_num
  have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  set pref : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  have hp_ne : pref ≠ 0 := by dsimp [pref]; positivity
  have hexp_ne : Real.exp (-(1 : ℝ) / (2 * 1)) ≠ 0 := (Real.exp_pos _).ne'
  rw [ldhoLinCritPaper_def, ldhoLinCrit_def, ldhoLinCritC1_def, ldhoLinCritC2_def, ha] at heq
  simp only [abs_one, zero_pow two_ne_zero, zero_add, one_pow, Real.one_rpow, div_one, mul_one,
    sub_zero] at heq
  have hdiff : c₀ * Real.exp (-1 / (2 * 1)) * ((1 / (2 * 1 : ℝ)) * pref) = 0 := by
    dsimp [pref] at *; linarith
  exact (mul_ne_zero (mul_ne_zero hc₀ hexp_ne) (mul_ne_zero (by norm_num) hp_ne)) hdiff

/-- Disproof of literal `ldhoLinCritPaper` as the space-time inverse Fourier transform of
`ldhoLinSpectralRadial` at `τ = 0` whenever `σ₀ ≠ 0, ε ≠ 1`. -/
theorem ldhoLinCritPaper_ne_spacetimeIFT (d : ℕ) {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hτc : 0 < τc) (hreg : ω₀ * τc = 1 / 2) (hξ : 0 ≤ ξ) (hε : 0 < ε) (hε1 : ε ≠ 1)
    (r : EuclideanSpace ℝ (Fin d)) :
    ((ldhoLinCritPaper d (ldhoC0 σ₀ ω₀ τc) τc ξ ε ‖r‖ 0 : ℝ) : ℂ) ≠
      spacetimeIFT d (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r 0 := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  have hc₀ : ldhoC0 σ₀ ω₀ τc ≠ 0 := by rw [ldhoC0_apply]; positivity
  rw [spacetimeIFT_ldhoLinSpectral_crit d σ₀ hτc hreg hξ hε r 0]
  exact fun h ↦ (ldhoLinCritPaper_ne_ldhoLinCrit_tau_zero d hc₀ hε hε1).2
    (Complex.ofReal_injective h)

/-- Disproof of the literal printed critically damped spatial marginal
(`\label{eq:ldho-crit-marginal-r-linear}`, `L2624`), which omits `ε` in the numerator whenever
`c₀ ≠ 0, ε > 0, ε ≠ 1`. -/
theorem ldhoLinCrit_spatialMarginal_ne_paper (d : ℕ) {c₀ τc ξ ε r : ℝ} (hc₀ : c₀ ≠ 0)
    (hε : 0 < ε) (hε1 : ε ≠ 1) :
    c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) /
        (r ^ 2 + ε ^ 2) ^ (((d : ℝ) + 1) / 2) ≠
      spatialMarginal (ldhoLinCrit d c₀ τc ξ ε) r := by
  rw [ldhoLinCrit_spatialMarginal]
  intro heq
  have hgam : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden_ne : (r ^ 2 + ε ^ 2) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1 := mul_right_cancel₀ hden_ne ((div_eq_div_iff hden_ne hden_ne).mp heq)
  have hpref : c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) ≠ 0 :=
    mul_ne_zero hc₀ (div_ne_zero hgam.ne' (by positivity))
  have hprod : c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
      (1 - ε) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hbad | hdiff
  · exact hpref hbad
  · exact hε1 (by linarith)

/-- Disproof of the literal printed critically damped temporal marginal
(`\label{eq:ldho-crit-marginal-t-linear}`, `L2628`) via `ldhoLinCritPaper` both at `τ = 0`
(`ε ≠ 1`) and at `a_Re = 1` (`ε = 1 / 2, ξ = 1, τ_c = 1, τ = 1`). -/
theorem ldhoLinCrit_temporalMarginal_ne_paper (d : ℕ) {c₀ τc ξ ε : ℝ} (hc₀ : c₀ ≠ 0)
    (hε : 0 < ε) (hε1 : ε ≠ 1) :
    temporalMarginal (ldhoLinCritPaper d c₀ τc ξ ε) 0 ≠
        temporalMarginal (ldhoLinCrit d c₀ τc ξ ε) 0 ∧
      temporalMarginal (ldhoLinCritPaper d c₀ 1 1 (1 / 2)) 1 ≠
        temporalMarginal (ldhoLinCrit d c₀ 1 1 (1 / 2)) 1 := by
  rw [temporalMarginal_apply, temporalMarginal_apply, temporalMarginal_apply,
    temporalMarginal_apply]
  exact ⟨(ldhoLinCritPaper_ne_ldhoLinCrit_tau_zero d (τc := τc) (ξ := ξ) (r := 0) hc₀ hε hε1).2,
    ldhoLinCritPaper_ne_ldhoLinCrit_unit_aRe d hc₀⟩

/-- Disproof of the `exp(-ξ k)` misprint in the critically damped temporal Fourier mode
(`IEEE-IT-22-0886-Final_Eprint.tex:L2566`): at `τ = 0` and nonzero `k : ℝ^d` (`‖k‖ ≠ 0`),
`temporalFourierMode` evaluates to `c₀ exp(-ε ‖k‖)`, which disagrees with `c₀ exp(-ξ ‖k‖)`
whenever `σ₀ ≠ 0` and `ξ ≠ ε`. -/
theorem ldhoLinCrit_mode_paper_L2566_ne {d : ℕ} {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hτc : 0 < τc) (hreg : ω₀ * τc = 1 / 2) (hξ : 0 ≤ ξ) (hne : ξ ≠ ε)
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    ((ldhoC0 σ₀ ω₀ τc * Real.exp (-ξ * ‖k‖) : ℝ) : ℂ) ≠
      temporalFourierMode
        (fun k' ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k'‖ ω : ℂ)) k 0 := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  have hc₀ : ldhoC0 σ₀ ω₀ τc ≠ 0 := by rw [ldhoC0_apply]; positivity
  rw [temporalFourierMode_ldhoLinSpectral_crit d σ₀ hτc hreg hξ ε k 0]
  intro heq
  have hre := Complex.ofReal_injective heq
  simp only [abs_zero, mul_zero, zero_div, add_zero, zero_add, neg_zero, Real.exp_zero, mul_one,
    one_mul, zero_mul, ldhoLinARe_def] at hre
  have hexp : Real.exp (-ξ * ‖k‖) = Real.exp (-ε * ‖k‖) := mul_left_cancel₀ hc₀ hre
  have hlin : -ξ * ‖k‖ = -ε * ‖k‖ := Real.exp_injective hexp
  exact hne (by linarith [mul_right_cancel₀ (norm_ne_zero_iff.mpr hk) hlin])

/-! ### 9. Erratum 8: Supplement S1 Variogram (`eq:vario-ldho-under-marginal-t`) -/

/-- Asymptotic sill limit of the exact temporal marginal variogram `C(0, 0) - C_T(τ)`: for all
`0 < τ_c`, `0 < ω̃_d`, `0 ≤ b`, `0 < ε`, the exact variogram converges as `τ → ∞` to the finite
sill `c₁ = c₀ / (4 π ε)^{d/2}`. -/
theorem tendsto_ldhoQuadUnder_marginalVariogram_t_exact (d : ℕ) (c₀ : ℝ) {τc ωd b ε : ℝ}
    (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 ≤ b) (hε : 0 < ε) :
    Tendsto (fun τ : ℝ ↦ ldhoQuadUnder d c₀ τc ωd b ε 0 0 -
        temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ)
      atTop (𝓝 (c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2))) := by
  have heq : (fun τ : ℝ ↦ ldhoQuadUnder d c₀ τc ωd b ε 0 0 -
      temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ) = fun τ ↦
      (c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) *
        (1 - Real.exp (-|τ| / (2 * τc)) *
          (Real.cos (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
            Real.sin (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)) /
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) :=
    funext (ldhoQuadUnder_marginalVariogram_t_exact d c₀ τc ωd b hε)
  rw [heq]
  set c₁ := c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)
  set K : ℝ := 1 + 1 / (2 * ωd * τc)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hzero : Tendsto (fun τ : ℝ ↦ Real.exp (-|τ| / (2 * τc)) *
      (Real.cos (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
        Real.sin (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)) /
      ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun τ : ℝ ↦ K * Real.exp (-τ / (2 * τc))) atTop (𝓝 0) := by
      have ht : Tendsto (fun τ : ℝ ↦ -τ / (2 * τc)) atTop atBot := by
        simpa [neg_div] using
          (tendsto_neg_atBot_iff.mpr (tendsto_id.atTop_div_const (by positivity : 0 < 2 * τc)))
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul K
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ (hτ : 0 ≤ τ)
    have hD_ge : 1 ≤ ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^
        ((d : ℝ) / 4) := by
      refine Real.one_le_rpow ?_ (by positivity)
      have h1 : 1 ≤ b * |τ| / (2 * τc * ε) + 1 := by
        linarith [show 0 ≤ b * |τ| / (2 * τc * ε) by positivity]
      have h1sq : 1 ≤ (b * |τ| / (2 * τc * ε) + 1) ^ 2 := by nlinarith
      linarith [sq_nonneg (b * ωd * |τ| / ε)]
    have htrig : |Real.cos (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
        Real.sin (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)| ≤ K := by
      refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) ?_)
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ωd * τc)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (lt_of_lt_of_le zero_lt_one hD_ge), abs_of_nonneg hτ]
    have hnum_le : Real.exp (-τ / (2 * τc)) *
        |Real.cos (ωd * τ - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
          Real.sin (ωd * τ - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)| ≤
        Real.exp (-τ / (2 * τc)) * K :=
      mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hτ] using htrig) (Real.exp_pos _).le
    calc Real.exp (-τ / (2 * τc)) * |Real.cos _ + Real.sin _ / (2 * ωd * τc)| /
          ((b * τ / (2 * τc * ε) + 1) ^ 2 + (b * ωd * τ / ε) ^ 2) ^ ((d : ℝ) / 4)
        ≤ (Real.exp (-τ / (2 * τc)) * K) / 1 :=
          div_le_div₀ (by positivity) hnum_le zero_lt_one (by simpa [abs_of_nonneg hτ] using hD_ge)
      _ = K * Real.exp (-τ / (2 * τc)) := by ring
  simpa using (tendsto_const_nhds (x := c₁)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero)

/-- For every `d ≥ 1` and `b > 0`, the literal printed Supplement S1 temporal marginal variogram
(`\label{eq:vario-ldho-under-marginal-t}`, `L2001–2004`, omitting the additive nugget) tends to
`0` as `τ → ∞` because the sill `1` is placed inside the numerator over `D(τ)`. -/
theorem tendsto_ldhoQuadUnder_marginalVariogram_t_paper {d : ℕ} (hd : 1 ≤ d) (c₀ : ℝ)
    {τc ωd b ε : ℝ} (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 < b) (hε : 0 < ε) :
    Tendsto (fun τ : ℝ ↦ (c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) *
        (1 - Real.exp (-|τ| / (2 * τc)) *
          (Real.cos (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
            Real.sin (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc))) /
        ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4))
      atTop (𝓝 0) := by
  set c₁ := c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)
  set K : ℝ := 1 + 1 / (2 * ωd * τc)
  set M : ℝ := |c₁| * (1 + K)
  set α : ℝ := b * ωd / ε
  have hα : 0 < α := by dsimp [α]; positivity
  have hlim : Tendsto (fun τ : ℝ ↦ M / √(α * τ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := M)).div_atTop <| Filter.tendsto_atTop_atTop.mpr fun R ↦
      ⟨max 1 (R ^ 2 / α), fun τ hτ ↦ by
        have hτ_ge : R ^ 2 / α ≤ τ := le_trans (le_max_right _ _) hτ
        have hRsq : R ^ 2 ≤ α * τ := by
          rw [mul_comm]; exact (div_le_iff₀ hα).mp hτ_ge
        have hsqrt := Real.sqrt_le_sqrt hRsq
        rw [Real.sqrt_sq_eq_abs] at hsqrt
        exact le_trans (le_abs_self R) hsqrt⟩
  have hbd : ∀ᶠ τ : ℝ in atTop,
      ‖(c₁ * (1 - Real.exp (-|τ| / (2 * τc)) *
          (Real.cos (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
            Real.sin (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)))) /
        ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)‖ ≤
      M / √(α * τ) := by
    filter_upwards [eventually_ge_atTop (1 / α)] with τ (hτ : 1 / α ≤ τ)
    have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ
    have hατ_ge : 1 ≤ α * τ := by rw [mul_comm]; exact (div_le_iff₀ hα).mp hτ
    have hD_ge : √(α * τ) ≤ ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^
        ((d : ℝ) / 4) := by
      have hsq_le : (α * τ) ^ 2 ≤
          (b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2 := by
        have hterm : (α * τ) ^ 2 = (b * ωd * |τ| / ε) ^ 2 := by
          dsimp [α]; rw [abs_of_pos hτ_pos]; ring
        linarith [sq_nonneg (b * |τ| / (2 * τc * ε) + 1)]
      have hd_ge : (1 / 4 : ℝ) ≤ (d : ℝ) / 4 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hbase_ge : 1 ≤ (α * τ) ^ 2 := by nlinarith
      calc √(α * τ) = (α * τ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = ((α * τ) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = ((α * τ) ^ 2) ^ (1 / 4 : ℝ) := by norm_cast
        _ ≤ ((α * τ) ^ 2) ^ ((d : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge hd_ge
        _ ≤ ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4) :=
            Real.rpow_le_rpow (sq_nonneg _) hsq_le (by positivity)
    set trig : ℝ := Real.cos (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
      Real.sin (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)
    have htrig : |trig| ≤ K := by
      refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) ?_)
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ωd * τc)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    have hexp_le : Real.exp (-|τ| / (2 * τc)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _))
        (by positivity))
    have hnum : |c₁ * (1 - Real.exp (-|τ| / (2 * τc)) * trig)| ≤ M := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |1 - Real.exp (-|τ| / (2 * τc)) * trig|
          ≤ 1 + |Real.exp (-|τ| / (2 * τc)) * trig| := by
            simpa using abs_sub (1 : ℝ) (Real.exp (-|τ| / (2 * τc)) * trig)
        _ = 1 + Real.exp (-|τ| / (2 * τc)) * |trig| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 + 1 * K := by gcongr
        _ = 1 + K := by ring
    have hsqrt_pos : 0 < √(α * τ) := Real.sqrt_pos.mpr (by positivity)
    have hD_pos : 0 < ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^
        ((d : ℝ) / 4) := lt_of_lt_of_le hsqrt_pos hD_ge
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
    exact div_le_div₀ (by positivity) hnum hsqrt_pos hD_ge
  exact squeeze_zero_norm' hbd hlim

/-- Disproof of the literal printed Supplement S1 temporal marginal variogram
(`\label{eq:vario-ldho-under-marginal-t}`, `L2001–2004`, omitting the additive nugget): for every
`d ≥ 1`, `c₀ ≠ 0`, `τ_c > 0`, `ω̃_d > 0`, `b > 0`, `ε > 0`, there exists `τ > 0` where the
printed formula differs from the exact temporal marginal variogram `C(0, 0) - C_T(τ)`. -/
theorem exists_tau_ldhoQuadUnder_marginalVariogram_t_paper_ne {d : ℕ} (hd : 1 ≤ d)
    {c₀ τc ωd b ε : ℝ} (hc₀ : c₀ ≠ 0) (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 < b) (hε : 0 < ε) :
    ∃ τ > 0,
      (c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) *
          (1 - Real.exp (-|τ| / (2 * τc)) *
            (Real.cos (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
              Real.sin (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc))) /
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4) ≠
        ldhoQuadUnder d c₀ τc ωd b ε 0 0 -
          temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ := by
  by_contra h
  push Not at h
  have hev : (fun τ : ℝ ↦ (c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) *
      (1 - Real.exp (-|τ| / (2 * τc)) *
        (Real.cos (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
          Real.sin (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc))) /
      ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) =ᶠ[atTop]
      (fun τ : ℝ ↦ ldhoQuadUnder d c₀ τc ωd b ε 0 0 -
        temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun τ hτ ↦ h τ hτ
  have hlim1 := (tendsto_ldhoQuadUnder_marginalVariogram_t_paper hd c₀ hτc hωd hb hε).congr' hev
  have hlim2 := tendsto_ldhoQuadUnder_marginalVariogram_t_exact d c₀ hτc hωd hb.le hε
  have hsill : (0 : ℝ) = c₀ / (4 * Real.pi * ε) ^ ((d : ℝ) / 2) := tendsto_nhds_unique hlim1 hlim2
  exact (div_ne_zero hc₀ (Real.rpow_pos_of_pos (by positivity) _).ne') hsill.symm

/-! ### 10. Erratum 9: Appendix B.3 Critical-Damping `C₂` Factor (`eq:C2-crit`, `L1527–1530`) -/

/-- Disproof of the literal printed `C₂` equation in Appendix B.3 (`\label{eq:C2-crit}`,
`L1527–1530`), which omits the prefactor `(τ̃_c / (2 π (b |τ| + 2 ε τ̃_c)))^{d/2}` carried by
`C₁` (`\label{eq:C1-crit}`, `L1497`) in `C₂(r, τ) = -∇² C₁(r, τ)` (`L1502`): for every `d ≥ 1`,
`τ_c > 0`, `b ≥ 0`, `ε > 0`, and `τ` with `τ_c / (2 π (b |τ| + 2 ε τ_c)) ≠ 1`, the printed
formula at `r = 0` differs from `-Δ C₁(·, τ)(0)`. -/
theorem ldhoQuadCrit_C2_paper_ne_neg_laplacian_C1 {d : ℕ} (hd : 1 ≤ d) {τc b ε : ℝ}
    (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε) (τ : ℝ)
    (hne : τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc)) ≠ 1) :
    ((d : ℝ) * τc / (b * |τ| + 2 * ε * τc) -
        0 ^ 2 * τc ^ 2 / (b * |τ| + 2 * ε * τc) ^ 2) *
        Real.exp (-0 ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc)) ≠
      -(Δ (fun x : EuclideanSpace ℝ (Fin d) ↦
          (τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))) ^ ((d : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc))) 0) := by
  set q : ℝ := τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))
  set c : ℝ := τc / (2 * b * |τ| + 4 * ε * τc)
  have hden : 0 < b * |τ| + 2 * ε * τc := by positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖ ^ 2)) 0 :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      q ^ ((d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc))) =
      (q ^ ((d : ℝ) / 2) : ℝ) • fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖ ^ 2) := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; congr 2; dsimp [c]; ring
  rw [hfun, InnerProductSpace.laplacian_smul _ hcd, smul_eq_mul,
    laplacian_gaussian_radial (d := d) c 0]
  simp only [zero_pow two_ne_zero, zero_mul, zero_div, sub_zero, neg_zero, Real.exp_zero,
    mul_one, norm_zero, mul_zero]
  have hval : -(q ^ ((d : ℝ) / 2) * (0 - 2 * (d : ℝ) * c)) =
      q ^ ((d : ℝ) / 2) * ((d : ℝ) * τc / (b * |τ| + 2 * ε * τc)) := by
    dsimp [c]; field_simp [hden.ne']; ring
  rw [hval]
  intro heq
  have hpos_val : 0 < (d : ℝ) * τc / (b * |τ| + 2 * ε * τc) := by positivity
  have hpow1 : q ^ ((d : ℝ) / 2) = 1 := by
    have hmul : 1 * ((d : ℝ) * τc / (b * |τ| + 2 * ε * τc)) =
        q ^ ((d : ℝ) / 2) * ((d : ℝ) * τc / (b * |τ| + 2 * ε * τc)) := by linarith
    exact (mul_right_cancel₀ hpos_val.ne' hmul).symm
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  rcases hne.lt_or_gt with hlt | hgt
  · exact (Real.rpow_lt_one hq.le hlt hd_pos).ne hpow1
  · exact (Real.one_lt_rpow hgt hd_pos).ne' hpow1

end Papers.arxiv_2302_09580

end

