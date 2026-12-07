module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Escorcia, Erwin Suazo, "On explicit
   soliton solutions and blow-up for coupled variable coefficient nonlinear Schr\"{o}dinger
   equations", arXiv:2310.14440 (v2), https://arxiv.org/abs/2310.14440. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_14440.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Finite-Time Blowup Plane-Wave Solutions for 1D Coupled VCNLS Systems

This module formalizes the one-dimensional plane-wave singular solutions of the generalized
coupled variable-coefficient nonlinear Schrödinger (VCNLS) system, their reduction to the
modified Riccati ODE system and second-order characteristic equation, their spatial `L^∞`
regularity and finite-time `L^∞` blowup, and the explicit closed-form blowup family for constant
dispersion and arbitrary nonlinearity management under standard Lean axioms.

## Main declarations

- `solvesVCNLS1D_blowupWave`: plane-wave pairs `(P.blowupWave y, P.blowupWave z)` solve the
  coupled VCNLS system whenever `P` solves `IsModifiedRiccatiSolution1D C P t` with `0 < P.μ t`.
- `modifiedRiccati_alpha_eq`, `modifiedRiccati_characteristic_ode`: logarithmic derivative
  substitution for `α` and second-order linear characteristic ODE for `μ`.
- `SimilarityTransform1D.eLpNorm_blowupWave_top`, `SimilarityTransform1D.memLp_blowupWave_top`:
  exact spatial `L^∞(ℝ)` norm `(√(μ(t)))⁻¹` and `MemLp · ⊤ volume` membership.
- `deriv_blowupGamma0_eq_wronskian`, `deriv_blowupGamma0_ne_zero_iff`: Wronskian identity and
  nonvanishing criterion for `deriv γ₀`.
- `tendsto_blowupWave_at_Tb`, `solvesVCNLS1D_and_blowup_at_Tb`: finite-time pointwise and
  spatial `L^∞` blowup as `t → T_b` when `γ₀(T_b) = -α(0)`.
- `blowupExampleCoeffs`, `blowupExampleTransform`, `isModifiedRiccatiSolution1D_blowupExample`,
  `solvesVCNLS1D_blowupExample`, `tendsto_blowupExample_at_Tb`: explicit blowup family for
  `a = 1/2`, `b = c = d = f = g = 0`, and continuous `h`, blowing up at `T_b = -1 / (2 * α₀)`.
- `not_tendsto_blowupExample_at_deriv_gamma0`, `blowupExampleTransformPaper`,
  `not_isModifiedRiccatiSolution1D_blowupExamplePaper`, `not_solvesVCNLS1D_blowupExamplePaper`:
  refutations of the two literal formula slips in the source text.

## Source correspondence

- `main2.tex` (`arXiv:2310.14440v2`):
  `\ref{Theo2}`, `\ref{vcNLS3}`–`\ref{vcNLS4}`, `\ref{SolExp1}`–`\ref{SolExp2}`,
  `\ref{Rica1}`–`\ref{Rica6}`, `\ref{Sus1}`, `\ref{carac1}`, `\ref{example9a}`–`\ref{example9b}`.
-/

public section

namespace Papers.arxiv_2310_14440

open Complex Filter MeasureTheory Real
open scoped Interval Topology

/-! ### Plane-Wave Singular Solutions and Modified Riccati Reduction (`\ref{Theo2}`) -/

private lemma hasDerivAt_blowupWave_space (P : SimilarityTransform1D) (y x t : ℝ) :
    HasDerivAt (fun z ↦ P.blowupWave y z t)
      (I * ((2 * P.α t * x + P.β t * y + P.δ t : ℝ) : ℂ) * P.blowupWave y x t) x := by
  simp_rw [SimilarityTransform1D.blowupWave_def]
  have hθ : HasDerivAt
      (fun z : ℝ ↦ P.α t * z ^ 2 + P.β t * z * y + P.γ t * y ^ 2 +
        P.δ t * z + P.ε t * y + P.κ t)
      (2 * P.α t * x + P.β t * y + P.δ t) x := by
    convert (((((hasDerivAt_pow 2 x).const_mul (P.α t)).add
      (((hasDerivAt_id x).const_mul (P.β t)).mul_const y)).add
      (hasDerivAt_const x (P.γ t * y ^ 2))).add
      ((hasDerivAt_id x).const_mul (P.δ t))).add
      (hasDerivAt_const x (P.ε t * y + P.κ t)) using 1
    · ext z; simp; ring
    · ring
  have hexp := (Complex.hasDerivAt_exp _).comp x (hθ.ofReal_comp.const_mul I)
  convert hexp.const_mul (((Real.sqrt (P.μ t))⁻¹ : ℝ) : ℂ) using 1
  · ext z; simp
  · ring

private lemma deriv_blowupWave_space (P : SimilarityTransform1D) (y x t : ℝ) :
    deriv (fun z ↦ P.blowupWave y z t) x =
      I * ((2 * P.α t * x + P.β t * y + P.δ t : ℝ) : ℂ) * P.blowupWave y x t :=
  (hasDerivAt_blowupWave_space P y x t).deriv

private lemma hasDerivAt_deriv_blowupWave_space (P : SimilarityTransform1D) (y x t : ℝ) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ P.blowupWave y w t) z)
      ((2 * I * (P.α t : ℂ) - ((2 * P.α t * x + P.β t * y + P.δ t : ℝ) : ℂ) ^ 2) *
        P.blowupWave y x t) x := by
  simp_rw [deriv_blowupWave_space]
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * P.α t * z + P.β t * y + P.δ t) (2 * P.α t) x := by
    convert (((hasDerivAt_id x).const_mul (2 * P.α t)).add
      (hasDerivAt_const x (P.β t * y))).add (hasDerivAt_const x (P.δ t)) using 1
    · ext z; simp
    · ring
  convert (hlin.ofReal_comp.const_mul I).mul (hasDerivAt_blowupWave_space P y x t) using 1
  push_cast; ring_nf; rw [I_sq]; ring

private lemma hasDerivAt_blowupWave_time (P : SimilarityTransform1D) (y x t : ℝ)
    (hα : DifferentiableAt ℝ P.α t) (hβ : DifferentiableAt ℝ P.β t)
    (hγ : DifferentiableAt ℝ P.γ t) (hδ : DifferentiableAt ℝ P.δ t)
    (hε : DifferentiableAt ℝ P.ε t) (hκ : DifferentiableAt ℝ P.κ t)
    (hμ_diff : DifferentiableAt ℝ P.μ t) (hμ : 0 < P.μ t) :
    HasDerivAt (fun τ ↦ P.blowupWave y x τ)
      ((((-deriv P.μ t / (2 * P.μ t) : ℝ) : ℂ) +
        I * ((deriv P.α t * x ^ 2 + deriv P.β t * x * y + deriv P.γ t * y ^ 2 +
          deriv P.δ t * x + deriv P.ε t * y + deriv P.κ t : ℝ) : ℂ)) *
        P.blowupWave y x t) t := by
  simp_rw [SimilarityTransform1D.blowupWave_def]
  have hsqrt_pos : 0 < Real.sqrt (P.μ t) := Real.sqrt_pos.mpr hμ
  have hsqrt := (Real.hasDerivAt_sqrt hμ.ne').comp t hμ_diff.hasDerivAt
  have hamp_real : HasDerivAt (fun τ ↦ (Real.sqrt (P.μ τ))⁻¹)
      (-deriv P.μ t / (2 * P.μ t) * (Real.sqrt (P.μ t))⁻¹) t := by
    convert hsqrt.inv hsqrt_pos.ne' using 1
    · ext τ; simp
    · dsimp only [Function.comp_apply]
      have hsq : Real.sqrt (P.μ t) ^ 2 = P.μ t := Real.sq_sqrt hμ.le
      field_simp [hμ.ne', hsqrt_pos.ne']; linear_combination -deriv P.μ t * hsq
  have hθ : HasDerivAt
      (fun τ : ℝ ↦ P.α τ * x ^ 2 + P.β τ * x * y + P.γ τ * y ^ 2 +
        P.δ τ * x + P.ε τ * y + P.κ τ)
      (deriv P.α t * x ^ 2 + deriv P.β t * x * y + deriv P.γ t * y ^ 2 +
        deriv P.δ t * x + deriv P.ε t * y + deriv P.κ t) t := by
    convert (((((hα.hasDerivAt.mul_const (x ^ 2)).add
      ((hβ.hasDerivAt.mul_const x).mul_const y)).add
      (hγ.hasDerivAt.mul_const (y ^ 2))).add
      (hδ.hasDerivAt.mul_const x)).add
      (hε.hasDerivAt.mul_const y)).add hκ.hasDerivAt using 1
  have hexp := (Complex.hasDerivAt_exp _).comp t (hθ.ofReal_comp.const_mul I)
  convert hamp_real.ofReal_comp.mul hexp using 1
  · ext τ; simp
  · dsimp only [Function.comp_apply]; push_cast; ring

private lemma blowupWave_single_pde (C : VCNLSCoefficients1D) (P : SimilarityTransform1D)
    (y z x t : ℝ) (hRic : IsModifiedRiccatiSolution1D C P t) (hμ : 0 < P.μ t) :
    DifferentiableAt ℝ (fun τ ↦ P.blowupWave y x τ) t ∧
    DifferentiableAt ℝ (fun w ↦ P.blowupWave y w t) x ∧
    DifferentiableAt ℝ (fun w ↦ deriv (fun u ↦ P.blowupWave y u t) w) x ∧
    I * deriv (fun τ ↦ P.blowupWave y x τ) t =
      -(C.a t : ℂ) * deriv (fun w ↦ deriv (fun u ↦ P.blowupWave y u t) w) x +
        ((C.b t * x ^ 2 : ℝ) - I * (C.d t : ℂ) - (x * C.f t : ℝ)) * P.blowupWave y x t +
        I * ((C.g t - C.c t * x : ℝ) : ℂ) * deriv (fun w ↦ P.blowupWave y w t) x +
        ((C.h t * (‖P.blowupWave z x t‖ ^ (2 * C.s) +
          ‖P.blowupWave y x t‖ ^ (2 * C.s)) : ℝ) : ℂ) * P.blowupWave y x t := by
  rcases (isModifiedRiccatiSolution1D_iff C P t).mp hRic with
    ⟨hα, hβ, hγ, hδ, hε, hκ, hμ_diff, hRα, hRβ, hRγ, hRδ, hRε, hRκ, hRμ⟩
  have htime := hasDerivAt_blowupWave_time P y x t hα hβ hγ hδ hε hκ hμ_diff hμ
  have hspace := hasDerivAt_blowupWave_space P y x t
  have hspace2 := hasDerivAt_deriv_blowupWave_space P y x t
  refine ⟨htime.differentiableAt, hspace.differentiableAt, hspace2.differentiableAt, ?_⟩
  rw [htime.deriv, hspace.deriv, hspace2.deriv]
  have hnorm_pow (w : ℝ) : ‖P.blowupWave w x t‖ ^ (2 * C.s) = ((P.μ t) ^ C.s)⁻¹ := by
    rw [SimilarityTransform1D.norm_blowupWave, Real.inv_rpow (Real.sqrt_nonneg _),
      Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hμ.le]
  have hμ_div : -deriv P.μ t / (2 * P.μ t) = -(2 * C.a t * P.α t + C.d t) := by
    rw [hRμ]; field_simp [hμ.ne']; ring
  have heqα : deriv P.α t = -C.b t - 2 * C.c t * P.α t - 4 * C.a t * (P.α t) ^ 2 := by linarith
  have heqβ : deriv P.β t = -(C.c t + 4 * C.a t * P.α t) * P.β t := by linarith
  have heqγ : deriv P.γ t = -C.a t * (P.β t) ^ 2 := by linarith
  have heqδ : deriv P.δ t = C.f t + 2 * P.α t * C.g t - (C.c t + 4 * C.a t * P.α t) * P.δ t := by
    linarith
  rw [hnorm_pow z, hnorm_pow y, hμ_div, heqα, heqβ, heqγ, heqδ, hRε, hRκ, div_eq_mul_inv]
  push_cast; ring_nf; rw [I_sq]; ring

/-- If `P` solves the modified one-dimensional Riccati ODE system at time `t` with `0 < P.μ t`,
then for any real parameters `y` and `z` and any spatial point `x`, the plane-wave pair
`(P.blowupWave y, P.blowupWave z)` classically solves the coupled 1D VCNLS system at `(x, t)`. -/
theorem solvesVCNLS1D_blowupWave (C : VCNLSCoefficients1D) (P : SimilarityTransform1D)
    (y z x t : ℝ) (hRic : IsModifiedRiccatiSolution1D C P t) (hμ : 0 < P.μ t) :
    SolvesVCNLS1D C (P.blowupWave y) (P.blowupWave z) x t := by
  obtain ⟨hψt, hψx, hψxx, hψeq⟩ := blowupWave_single_pde C P y z x t hRic hμ
  obtain ⟨hφt, hφx, hφxx, hφeq⟩ := blowupWave_single_pde C P z y x t hRic hμ
  rw [solvesVCNLS1D_iff]
  refine ⟨hψt, hψx, hψxx, hφt, hφx, hφxx, hψeq, ?_⟩
  rwa [add_comm (‖P.blowupWave y x t‖ ^ (2 * C.s))] at hφeq

/-- Logarithmic derivative identity expressing the chirp `P.α t` in terms of `deriv P.μ t / P.μ t`
whenever `P` solves `IsModifiedRiccatiSolution1D C P t` with `C.a t ≠ 0` and `P.μ t ≠ 0`. -/
theorem modifiedRiccati_alpha_eq (C : VCNLSCoefficients1D) (P : SimilarityTransform1D) {t : ℝ}
    (hRic : IsModifiedRiccatiSolution1D C P t) (ha : C.a t ≠ 0) (hμ : P.μ t ≠ 0) :
    P.α t = 1 / (4 * C.a t) * (deriv P.μ t / P.μ t) - C.d t / (2 * C.a t) := by
  have hRμ := ((isModifiedRiccatiSolution1D_iff C P t).mp hRic).2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hRμ]; field_simp [ha, hμ]; ring

/-- Second-order linear characteristic ODE satisfied by the amplitude modulation `P.μ` when `P`
solves `IsModifiedRiccatiSolution1D C P` in a neighborhood of `t` with `C.a` and `C.d`
differentiable at `t` and `C.a t ≠ 0`. -/
theorem modifiedRiccati_characteristic_ode (C : VCNLSCoefficients1D) (P : SimilarityTransform1D)
    {t : ℝ} (hRic : ∀ᶠ τ in 𝓝 t, IsModifiedRiccatiSolution1D C P τ)
    (ha_diff : DifferentiableAt ℝ C.a t) (hd_diff : DifferentiableAt ℝ C.d t) (ha : C.a t ≠ 0) :
    DifferentiableAt ℝ (deriv P.μ) t ∧
      deriv (deriv P.μ) t -
          (deriv C.a t / C.a t - 2 * C.c t + 4 * C.d t) * deriv P.μ t +
        4 * (C.a t * C.b t - C.c t * C.d t + (C.d t) ^ 2 +
          C.d t * deriv C.a t / (2 * C.a t) - deriv C.d t / 2) * P.μ t = 0 := by
  rcases (isModifiedRiccatiSolution1D_iff C P t).mp hRic.self_of_nhds with
    ⟨hα_diff, -, -, -, -, -, hμ_diff, hRα, -, -, -, -, -, hRμ⟩
  have hev : deriv P.μ =ᶠ[𝓝 t] fun τ ↦ (4 * C.a τ * P.α τ + 2 * C.d τ) * P.μ τ :=
    hRic.mono fun τ hτ ↦
      ((isModifiedRiccatiSolution1D_iff C P τ).mp hτ).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrhs : HasDerivAt (fun τ ↦ (4 * C.a τ * P.α τ + 2 * C.d τ) * P.μ τ)
      (((4 * deriv C.a t * P.α t + 4 * C.a t * deriv P.α t + 2 * deriv C.d t) * P.μ t) +
        (4 * C.a t * P.α t + 2 * C.d t) * deriv P.μ t) t := by
    convert (((ha_diff.hasDerivAt.const_mul 4).mul hα_diff.hasDerivAt).add
      (hd_diff.hasDerivAt.const_mul 2)).mul hμ_diff.hasDerivAt using 1
  have hdμ := hrhs.congr_of_eventuallyEq hev
  refine ⟨hdμ.differentiableAt, ?_⟩
  have heqα : deriv P.α t = -C.b t - 2 * C.c t * P.α t - 4 * C.a t * (P.α t) ^ 2 := by linarith
  rw [hdμ.deriv, heqα, hRμ]; field_simp [ha]; ring

/-! ### Spatial `L^∞` Norm, Wronskian Nonvanishing, and Finite-Time Blowup -/

/-- The spatial `L^∞` norm of `P.blowupWave y · t` with respect to Lebesgue measure on `ℝ` equals
`ENNReal.ofReal ((√(P.μ t))⁻¹)`. -/
@[simp]
theorem SimilarityTransform1D.eLpNorm_blowupWave_top (P : SimilarityTransform1D) (y t : ℝ) :
    eLpNorm (fun x ↦ P.blowupWave y x t) ⊤ volume =
      ENNReal.ofReal ((Real.sqrt (P.μ t))⁻¹) := by
  have hcont : Continuous (fun x ↦ P.blowupWave y x t) := by
    simp_rw [SimilarityTransform1D.blowupWave_def]; fun_prop
  have hvol : (volume : Measure ℝ) ≠ 0 := by
    intro h; have h1 := congr_arg (fun μ : Measure ℝ ↦ μ (Set.Ioi (0 : ℝ))) h; simp at h1
  rw [← eLpNorm_norm _ hcont.aestronglyMeasurable]
  simp_rw [SimilarityTransform1D.norm_blowupWave]
  rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ hvol,
    Real.eNorm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

/-- For every parameter `y` and time `t`, the spatial profile `x ↦ P.blowupWave y x t` belongs to
`L^∞(ℝ, volume)`. -/
theorem SimilarityTransform1D.memLp_blowupWave_top (P : SimilarityTransform1D) (y t : ℝ) :
    MemLp (fun x ↦ P.blowupWave y x t) ⊤ volume := by
  rw [MeasureTheory.memLp_iff, P.eLpNorm_blowupWave_top]; exact ENNReal.ofReal_lt_top

private lemma tendsto_inv_sqrt_atTop {f : ℝ → ℝ} {l : Filter ℝ} (hμ : Tendsto f l (𝓝[>] 0)) :
    Tendsto (fun t ↦ (Real.sqrt (f t))⁻¹) l atTop := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun u hu ↦ Real.sqrt_pos.mpr hu⟩
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (tendsto_inv_nhdsGT_zero.comp hsqrt).comp hμ

/-- Pointwise finite-time blowup: whenever `P.μ` tends to `0` through positive values along a
filter `l`, the amplitude `‖P.blowupWave y x t‖` tends to `+∞` along `l` at every point `x`. -/
theorem tendsto_norm_blowupWave_atTop (P : SimilarityTransform1D) (y x : ℝ) {l : Filter ℝ}
    (hμ : Tendsto P.μ l (𝓝[>] 0)) :
    Tendsto (fun t ↦ ‖P.blowupWave y x t‖) l atTop := by
  simp_rw [P.norm_blowupWave]; exact tendsto_inv_sqrt_atTop hμ

/-- Spatial `L^∞` finite-time blowup: whenever `P.μ` tends to `0` through positive values along a
filter `l`, the spatial `L^∞(ℝ)` norm `eLpNorm (fun x ↦ P.blowupWave y x t) ⊤ volume` tends to
`⊤` along `l`. -/
theorem tendsto_eLpNorm_blowupWave_top (P : SimilarityTransform1D) (y : ℝ) {l : Filter ℝ}
    (hμ : Tendsto P.μ l (𝓝[>] 0)) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ P.blowupWave y x t) ⊤ volume) l (𝓝 ⊤) := by
  simp_rw [P.eLpNorm_blowupWave_top]
  exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_inv_sqrt_atTop hμ)

/-- Quotient-rule Wronskian formula for `deriv γ₀ t` when `γ₀` is defined locally from two
characteristic solutions `μ₀, μ₁` by `γ₀(τ) = (1 / (2 μ₁(0))) (μ₁(τ) / μ₀(τ)) + d₀`. -/
theorem deriv_blowupGamma0_eq_wronskian {μ₀ μ₁ γ₀ : ℝ → ℝ} {d₀ t : ℝ}
    (hγ₀ : ∀ᶠ τ in 𝓝 t, γ₀ τ = 1 / (2 * μ₁ 0) * (μ₁ τ / μ₀ τ) + d₀)
    (hμ₀_diff : DifferentiableAt ℝ μ₀ t) (hμ₁_diff : DifferentiableAt ℝ μ₁ t)
    (hμ₀_ne : μ₀ t ≠ 0) :
    deriv γ₀ t = (μ₀ t * deriv μ₁ t - deriv μ₀ t * μ₁ t) / (2 * μ₁ 0 * (μ₀ t) ^ 2) := by
  have hdiv := hμ₁_diff.hasDerivAt.div hμ₀_diff.hasDerivAt hμ₀_ne
  have hrhs : HasDerivAt (fun τ ↦ 1 / (2 * μ₁ 0) * (μ₁ τ / μ₀ τ) + d₀)
      (1 / (2 * μ₁ 0) * ((deriv μ₁ t * μ₀ t - μ₁ t * deriv μ₀ t) / (μ₀ t) ^ 2)) t := by
    convert (hdiv.const_mul (1 / (2 * μ₁ 0))).add_const d₀ using 1
  rw [(hrhs.congr_of_eventuallyEq hγ₀).deriv]; ring

/-- Nonvanishing equivalence between `deriv γ₀ t` and the Wronskian
`μ₀ t * deriv μ₁ t - deriv μ₀ t * μ₁ t` when `μ₁ 0 ≠ 0` and `μ₀ t ≠ 0`. -/
theorem deriv_blowupGamma0_ne_zero_iff {μ₀ μ₁ γ₀ : ℝ → ℝ} {d₀ t : ℝ}
    (hγ₀ : ∀ᶠ τ in 𝓝 t, γ₀ τ = 1 / (2 * μ₁ 0) * (μ₁ τ / μ₀ τ) + d₀)
    (hμ₀_diff : DifferentiableAt ℝ μ₀ t) (hμ₁_diff : DifferentiableAt ℝ μ₁ t)
    (hμ₁_zero : μ₁ 0 ≠ 0) (hμ₀_ne : μ₀ t ≠ 0) :
    deriv γ₀ t ≠ 0 ↔ μ₀ t * deriv μ₁ t - deriv μ₀ t * μ₁ t ≠ 0 := by
  rw [deriv_blowupGamma0_eq_wronskian hγ₀ hμ₀_diff hμ₁_diff hμ₀_ne]
  have hden : 2 * μ₁ 0 * (μ₀ t) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hμ₁_zero) (pow_ne_zero 2 hμ₀_ne)
  exact div_ne_zero_iff.trans (and_iff_left hden)

/-- Repaired finite-time pointwise and spatial `L^∞` blowup criterion at `T_b`: if on a domain `s`
the amplitude modulation `P.μ t = 2 * μ_init * μ₀ t * (α_init + γ₀ t)` is strictly positive,
`μ₀` and `γ₀` are continuous at `T_b`, and `γ₀ T_b = -α_init`, then both plane-wave components
blow up pointwise and in `L^∞(ℝ)` as `t → T_b` within `s`. -/
theorem tendsto_blowupWave_at_Tb (P : SimilarityTransform1D) {μ₀ γ₀ : ℝ → ℝ}
    {μ_init α_init T_b : ℝ} {s : Set ℝ} (y z : ℝ)
    (hμ_eq : ∀ t ∈ s, P.μ t = 2 * μ_init * μ₀ t * (α_init + γ₀ t))
    (hμ_pos : ∀ t ∈ s, 0 < P.μ t)
    (hμ₀_cont : ContinuousAt μ₀ T_b) (hγ₀_cont : ContinuousAt γ₀ T_b)
    (hTb : γ₀ T_b = -α_init) :
    (∀ x, Tendsto (fun t ↦ ‖P.blowupWave y x t‖) (𝓝[s] T_b) atTop ∧
      Tendsto (fun t ↦ ‖P.blowupWave z x t‖) (𝓝[s] T_b) atTop) ∧
    Tendsto (fun t ↦ eLpNorm (fun x ↦ P.blowupWave y x t) ⊤ volume) (𝓝[s] T_b) (𝓝 ⊤) ∧
    Tendsto (fun t ↦ eLpNorm (fun x ↦ P.blowupWave z x t) ⊤ volume) (𝓝[s] T_b) (𝓝 ⊤) := by
  have hμ_tendsto : Tendsto P.μ (𝓝[s] T_b) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono hμ_pos⟩
    have h1 : ContinuousAt (fun t ↦ 2 * μ_init * μ₀ t) T_b :=
      (by fun_prop : Continuous (fun u ↦ 2 * μ_init * u)).continuousAt.comp hμ₀_cont
    have h2 : ContinuousAt (fun t ↦ α_init + γ₀ t) T_b :=
      (by fun_prop : Continuous (fun u ↦ α_init + u)).continuousAt.comp hγ₀_cont
    have hval : 2 * μ_init * μ₀ T_b * (α_init + γ₀ T_b) = 0 := by rw [hTb]; ring
    have hlim : Tendsto (fun t ↦ 2 * μ_init * μ₀ t * (α_init + γ₀ t)) (𝓝[s] T_b) (𝓝 0) := by
      rw [← hval]; exact (h1.mul h2).tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (hμ_eq t ht).symm)
  exact ⟨fun x ↦ ⟨tendsto_norm_blowupWave_atTop P y x hμ_tendsto,
      tendsto_norm_blowupWave_atTop P z x hμ_tendsto⟩,
    tendsto_eLpNorm_blowupWave_top P y hμ_tendsto,
    tendsto_eLpNorm_blowupWave_top P z hμ_tendsto⟩

/-- Combined classical VCNLS solution and finite-time `L^∞` blowup theorem on `s` as `t → T_b`
when `P` solves `IsModifiedRiccatiSolution1D C P` on `s` and `γ₀ T_b = -α_init`. -/
theorem solvesVCNLS1D_and_blowup_at_Tb (C : VCNLSCoefficients1D) (P : SimilarityTransform1D)
    {μ₀ γ₀ : ℝ → ℝ} {μ_init α_init T_b : ℝ} {s : Set ℝ} (y z : ℝ)
    (hRic : ∀ t ∈ s, IsModifiedRiccatiSolution1D C P t)
    (hμ_eq : ∀ t ∈ s, P.μ t = 2 * μ_init * μ₀ t * (α_init + γ₀ t))
    (hμ_pos : ∀ t ∈ s, 0 < P.μ t)
    (hμ₀_cont : ContinuousAt μ₀ T_b) (hγ₀_cont : ContinuousAt γ₀ T_b)
    (hTb : γ₀ T_b = -α_init) :
    (∀ t ∈ s, ∀ x, SolvesVCNLS1D C (P.blowupWave y) (P.blowupWave z) x t) ∧
    (∀ x, Tendsto (fun t ↦ ‖P.blowupWave y x t‖) (𝓝[s] T_b) atTop ∧
      Tendsto (fun t ↦ ‖P.blowupWave z x t‖) (𝓝[s] T_b) atTop) ∧
    Tendsto (fun t ↦ eLpNorm (fun x ↦ P.blowupWave y x t) ⊤ volume) (𝓝[s] T_b) (𝓝 ⊤) ∧
    Tendsto (fun t ↦ eLpNorm (fun x ↦ P.blowupWave z x t) ⊤ volume) (𝓝[s] T_b) (𝓝 ⊤) :=
  ⟨fun t ht x ↦ solvesVCNLS1D_blowupWave C P y z x t (hRic t ht) (hμ_pos t ht),
    tendsto_blowupWave_at_Tb P y z hμ_eq hμ_pos hμ₀_cont hγ₀_cont hTb⟩

/-! ### Explicit Blowup Example (`\ref{example9a}`–`\ref{example9b}`) and Errata Refutations -/

/-- Coefficient tuple for the coupled VCNLS system with constant dispersion `a = 1 / 2`, vanishing
potential, drift, and damping `b = c = d = f = g = 0`, and arbitrary nonlinearity `h(t)` with
exponent `s`. -/
noncomputable def blowupExampleCoeffs (h : ℝ → ℝ) (s : ℝ) : VCNLSCoefficients1D where
  a := fun _ ↦ 1 / 2
  b := fun _ ↦ 0
  c := fun _ ↦ 0
  d := fun _ ↦ 0
  f := fun _ ↦ 0
  g := fun _ ↦ 0
  h := h
  s := s

@[simp] theorem blowupExampleCoeffs_a (h : ℝ → ℝ) (s t : ℝ) :
    (blowupExampleCoeffs h s).a t = 1 / 2 := (rfl)
@[simp] theorem blowupExampleCoeffs_b (h : ℝ → ℝ) (s t : ℝ) : (blowupExampleCoeffs h s).b t = 0 :=
  (rfl)
@[simp] theorem blowupExampleCoeffs_c (h : ℝ → ℝ) (s t : ℝ) : (blowupExampleCoeffs h s).c t = 0 :=
  (rfl)
@[simp] theorem blowupExampleCoeffs_d (h : ℝ → ℝ) (s t : ℝ) : (blowupExampleCoeffs h s).d t = 0 :=
  (rfl)
@[simp] theorem blowupExampleCoeffs_f (h : ℝ → ℝ) (s t : ℝ) : (blowupExampleCoeffs h s).f t = 0 :=
  (rfl)
@[simp] theorem blowupExampleCoeffs_g (h : ℝ → ℝ) (s t : ℝ) : (blowupExampleCoeffs h s).g t = 0 :=
  (rfl)
@[simp] theorem blowupExampleCoeffs_h (h : ℝ → ℝ) (s : ℝ) :
    (blowupExampleCoeffs h s).h = h := (rfl)
@[simp] theorem blowupExampleCoeffs_s (h : ℝ → ℝ) (s : ℝ) :
    (blowupExampleCoeffs h s).s = s := (rfl)

/-- Explicit modulation parameters `(α, β, γ, δ, ε, κ, μ)` with initial data
`(α₀, β₀, γ₀, δ₀, ε₀, κ₀, μ₀)` for `blowupExampleCoeffs h s`, using the repaired phase term
`-δ₀^2 t / (2 (1 + 2 α₀ t))` in `κ(t)`. -/
noncomputable def blowupExampleTransform (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ : ℝ) :
    SimilarityTransform1D where
  α := fun t ↦ α₀ / (1 + 2 * α₀ * t)
  β := fun t ↦ β₀ / (1 + 2 * α₀ * t)
  γ := fun t ↦ γ₀ - β₀ ^ 2 * t / (2 + 4 * α₀ * t)
  δ := fun t ↦ δ₀ / (1 + 2 * α₀ * t)
  ε := fun t ↦ ε₀ - β₀ * δ₀ * t / (1 + 2 * α₀ * t)
  κ := fun t ↦ κ₀ - δ₀ ^ 2 * t / (2 * (1 + 2 * α₀ * t)) -
    2 / μ₀ ^ s * ∫ τ in (0 : ℝ)..t, h τ / (1 + 2 * α₀ * τ) ^ s
  μ := fun t ↦ μ₀ * (1 + 2 * α₀ * t)

@[simp] theorem blowupExampleTransform_α (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).α t = α₀ / (1 + 2 * α₀ * t) := (rfl)
@[simp] theorem blowupExampleTransform_β (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).β t = β₀ / (1 + 2 * α₀ * t) := (rfl)
@[simp] theorem blowupExampleTransform_γ (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).γ t =
      γ₀ - β₀ ^ 2 * t / (2 + 4 * α₀ * t) := (rfl)
@[simp] theorem blowupExampleTransform_δ (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).δ t = δ₀ / (1 + 2 * α₀ * t) := (rfl)
@[simp] theorem blowupExampleTransform_ε (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).ε t =
      ε₀ - β₀ * δ₀ * t / (1 + 2 * α₀ * t) := (rfl)
@[simp] theorem blowupExampleTransform_κ (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).κ t =
      κ₀ - δ₀ ^ 2 * t / (2 * (1 + 2 * α₀ * t)) -
        2 / μ₀ ^ s * ∫ τ in (0 : ℝ)..t, h τ / (1 + 2 * α₀ * τ) ^ s := (rfl)
@[simp] theorem blowupExampleTransform_μ (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).μ t = μ₀ * (1 + 2 * α₀ * t) := (rfl)

/-- Literal source modulation parameters `(α, β, γ, δ, ε, κ_paper, μ)` where `κ(t)` carries the
unrepaired term `+δ₀^2 t / (4 α₀ (1 + 2 α₀ t))`. -/
noncomputable def blowupExampleTransformPaper (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ : ℝ) :
    SimilarityTransform1D where
  α := fun t ↦ α₀ / (1 + 2 * α₀ * t)
  β := fun t ↦ β₀ / (1 + 2 * α₀ * t)
  γ := fun t ↦ γ₀ - β₀ ^ 2 * t / (2 + 4 * α₀ * t)
  δ := fun t ↦ δ₀ / (1 + 2 * α₀ * t)
  ε := fun t ↦ ε₀ - β₀ * δ₀ * t / (1 + 2 * α₀ * t)
  κ := fun t ↦ κ₀ + δ₀ ^ 2 * t / (4 * α₀ * (1 + 2 * α₀ * t)) -
    2 / μ₀ ^ s * ∫ τ in (0 : ℝ)..t, h τ / (1 + 2 * α₀ * τ) ^ s
  μ := fun t ↦ μ₀ * (1 + 2 * α₀ * t)

@[simp] theorem blowupExampleTransformPaper_δ (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransformPaper h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).δ t = δ₀ / (1 + 2 * α₀ * t) := (rfl)
@[simp] theorem blowupExampleTransformPaper_κ (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransformPaper h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).κ t =
      κ₀ + δ₀ ^ 2 * t / (4 * α₀ * (1 + 2 * α₀ * t)) -
        2 / μ₀ ^ s * ∫ τ in (0 : ℝ)..t, h τ / (1 + 2 * α₀ * τ) ^ s := (rfl)
@[simp] theorem blowupExampleTransformPaper_μ (h : ℝ → ℝ) (s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ) :
    (blowupExampleTransformPaper h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).μ t = μ₀ * (1 + 2 * α₀ * t) := (rfl)

private lemma one_add_two_mul_pos_on_uIcc {α₀ t τ : ℝ} (ht : 0 < 1 + 2 * α₀ * t)
    (hτ : τ ∈ Set.uIcc 0 t) : 0 < 1 + 2 * α₀ * τ := by
  rcases Set.mem_uIcc.mp hτ with ⟨_, _⟩ | ⟨_, _⟩ <;> by_cases hα : 0 ≤ α₀ <;> nlinarith

private lemma hasDerivAt_blowupExample_integral {h : ℝ → ℝ} {s α₀ t : ℝ} (hh : Continuous h)
    (ht : 0 < 1 + 2 * α₀ * t) :
    HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, h τ / (1 + 2 * α₀ * τ) ^ s)
      (h t / (1 + 2 * α₀ * t) ^ s) t := by
  let g : ℝ → ℝ := fun τ ↦ h τ / (1 + 2 * α₀ * τ) ^ s
  have hlin_cont : Continuous (fun u : ℝ ↦ 1 + 2 * α₀ * u) := by fun_prop
  have hg_contAt : ∀ τ, 0 < 1 + 2 * α₀ * τ → ContinuousAt g τ := fun τ hτ ↦
    hh.continuousAt.div (hlin_cont.continuousAt.rpow continuousAt_const (Or.inl hτ.ne'))
      (Real.rpow_pos_of_pos hτ s).ne'
  have hg_uIcc : ContinuousOn g (Set.uIcc 0 t) := fun τ hτ ↦
    (hg_contAt τ (one_add_two_mul_pos_on_uIcc ht hτ)).continuousWithinAt
  have hopen : IsOpen {τ : ℝ | 0 < 1 + 2 * α₀ * τ} := isOpen_lt continuous_const hlin_cont
  exact intervalIntegral.integral_hasDerivAt_right hg_uIcc.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter hopen hg_contAt t ht) (hg_contAt t ht)

private lemma hasDerivAt_const_div_linear (c α₀ t : ℝ) (hD_ne : 1 + 2 * α₀ * t ≠ 0) :
    HasDerivAt (fun u ↦ c / (1 + 2 * α₀ * u)) (-2 * α₀ * c / (1 + 2 * α₀ * t) ^ 2) t := by
  have hD : HasDerivAt (fun u ↦ 1 + 2 * α₀ * u) (2 * α₀) t := by
    convert ((hasDerivAt_id t).const_mul (2 * α₀)).const_add 1 using 1
    · ext u; simp
    · ring
  convert (hasDerivAt_const t c).div hD hD_ne using 1; ring

private lemma hasDerivAt_sub_mul_div_linear (c k m α₀ t : ℝ) (hm : m ≠ 0)
    (hD_ne : 1 + 2 * α₀ * t ≠ 0) :
    HasDerivAt (fun u ↦ c - k * u / (m * (1 + 2 * α₀ * u)))
      (-k / (m * (1 + 2 * α₀ * t) ^ 2)) t := by
  have hden : HasDerivAt (fun u ↦ m * (1 + 2 * α₀ * u)) (2 * m * α₀) t := by
    convert (((hasDerivAt_id t).const_mul (2 * α₀)).const_add 1).const_mul m using 1
    · ext u; simp
    · ring
  have hden_ne : m * (1 + 2 * α₀ * t) ≠ 0 := mul_ne_zero hm hD_ne
  convert (hasDerivAt_const t c).sub (((hasDerivAt_id t).const_mul k).div hden hden_ne) using 1
  · ext u; simp
  · dsimp only [id]; field_simp [hm, hD_ne]; ring

/-- For continuous `h`, positive initial amplitude `0 < μ₀`, and `0 < 1 + 2 * α₀ * t`, the
repaired modulation tuple `blowupExampleTransform` solves `IsModifiedRiccatiSolution1D` at `t`. -/
theorem isModifiedRiccatiSolution1D_blowupExample {h : ℝ → ℝ} {s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ t : ℝ}
    (hh : Continuous h) (hμ₀ : 0 < μ₀) (ht : 0 < 1 + 2 * α₀ * t) :
    IsModifiedRiccatiSolution1D (blowupExampleCoeffs h s)
      (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀) t := by
  let P := blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀
  have hD_ne : 1 + 2 * α₀ * t ≠ 0 := ht.ne'
  have hα : HasDerivAt P.α (-2 * α₀ * α₀ / (1 + 2 * α₀ * t) ^ 2) t :=
    hasDerivAt_const_div_linear α₀ α₀ t hD_ne
  have hβ : HasDerivAt P.β (-2 * α₀ * β₀ / (1 + 2 * α₀ * t) ^ 2) t :=
    hasDerivAt_const_div_linear β₀ α₀ t hD_ne
  have hγ : HasDerivAt P.γ (-β₀ ^ 2 / (2 * (1 + 2 * α₀ * t) ^ 2)) t := by
    convert hasDerivAt_sub_mul_div_linear γ₀ (β₀ ^ 2) 2 α₀ t two_ne_zero hD_ne using 1
    ext u; dsimp [P, blowupExampleTransform]; congr 2; ring
  have hδ : HasDerivAt P.δ (-2 * α₀ * δ₀ / (1 + 2 * α₀ * t) ^ 2) t :=
    hasDerivAt_const_div_linear δ₀ α₀ t hD_ne
  have hε : HasDerivAt P.ε (-β₀ * δ₀ / (1 + 2 * α₀ * t) ^ 2) t := by
    convert hasDerivAt_sub_mul_div_linear ε₀ (β₀ * δ₀) 1 α₀ t one_ne_zero hD_ne using 1
    · ext u; dsimp [P, blowupExampleTransform]; rw [one_mul]
    · ring
  have hκ : HasDerivAt P.κ (-δ₀ ^ 2 / (2 * (1 + 2 * α₀ * t) ^ 2) -
      2 / μ₀ ^ s * (h t / (1 + 2 * α₀ * t) ^ s)) t := by
    convert (hasDerivAt_sub_mul_div_linear κ₀ (δ₀ ^ 2) 2 α₀ t two_ne_zero hD_ne).sub
      ((hasDerivAt_blowupExample_integral hh ht).const_mul (2 / μ₀ ^ s)) using 1
    ext u; simp [P, blowupExampleTransform]
  have hμ : HasDerivAt P.μ (2 * α₀ * μ₀) t := by
    convert (((hasDerivAt_id t).const_mul (2 * α₀)).const_add 1).const_mul μ₀ using 1
    · ext u; dsimp [P, blowupExampleTransform]
    · ring
  rw [isModifiedRiccatiSolution1D_iff]
  refine ⟨hα.differentiableAt, hβ.differentiableAt, hγ.differentiableAt, hδ.differentiableAt,
    hε.differentiableAt, hκ.differentiableAt, hμ.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hα.deriv]; simp only [blowupExampleTransform_α, blowupExampleCoeffs_a,
      blowupExampleCoeffs_b, blowupExampleCoeffs_c]; field_simp [hD_ne]; ring
  · rw [hβ.deriv]; simp only [blowupExampleTransform_α, blowupExampleTransform_β,
      blowupExampleCoeffs_a, blowupExampleCoeffs_c]; field_simp [hD_ne]; ring
  · rw [hγ.deriv]; simp only [blowupExampleTransform_β, blowupExampleCoeffs_a]
    field_simp [hD_ne]; ring
  · rw [hδ.deriv]; simp only [blowupExampleTransform_α, blowupExampleTransform_δ,
      blowupExampleCoeffs_a, blowupExampleCoeffs_c, blowupExampleCoeffs_f, blowupExampleCoeffs_g]
    field_simp [hD_ne]; ring
  · rw [hε.deriv]; simp only [blowupExampleTransform_β, blowupExampleTransform_δ,
      blowupExampleCoeffs_a, blowupExampleCoeffs_g]; field_simp [hD_ne]; ring
  · rw [hκ.deriv]; simp only [blowupExampleTransform_δ, blowupExampleTransform_μ,
      blowupExampleCoeffs_a, blowupExampleCoeffs_g, blowupExampleCoeffs_h, blowupExampleCoeffs_s]
    rw [Real.mul_rpow hμ₀.le ht.le]
    have hμs_ne : μ₀ ^ s ≠ 0 := (Real.rpow_pos_of_pos hμ₀ s).ne'
    have hDs_ne : (1 + 2 * α₀ * t) ^ s ≠ 0 := (Real.rpow_pos_of_pos ht s).ne'
    field_simp [hD_ne, hμs_ne, hDs_ne]; ring
  · rw [hμ.deriv]; simp only [blowupExampleTransform_α, blowupExampleTransform_μ,
      blowupExampleCoeffs_a, blowupExampleCoeffs_d]; field_simp [hD_ne]; ring

/-- For continuous `h`, `0 < μ₀`, and `0 < 1 + 2 * α₀ * t`, the plane-wave pair generated by
`blowupExampleTransform` classically solves the coupled VCNLS system `blowupExampleCoeffs h s`. -/
theorem solvesVCNLS1D_blowupExample {h : ℝ → ℝ} {s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀ : ℝ} (y z x t : ℝ)
    (hh : Continuous h) (hμ₀ : 0 < μ₀) (ht : 0 < 1 + 2 * α₀ * t) :
    SolvesVCNLS1D (blowupExampleCoeffs h s)
      ((blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).blowupWave y)
      ((blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).blowupWave z) x t :=
  solvesVCNLS1D_blowupWave _ _ y z x t
    (isModifiedRiccatiSolution1D_blowupExample hh hμ₀ ht) (mul_pos hμ₀ ht)

/-- When `α₀ < 0` and `0 < μ₀`, the explicit blowup wavefunctions are defined on a left
neighborhood of `T_b = -1 / (2 * α₀)` and blow up both pointwise and in `L^∞(ℝ)` as
`t → -1 / (2 * α₀)` from the left. -/
theorem tendsto_blowupExample_at_Tb (h : ℝ → ℝ) (s : ℝ) {α₀ : ℝ} (β₀ γ₀ δ₀ ε₀ κ₀ : ℝ) {μ₀ : ℝ}
    (y z : ℝ) (hα₀ : α₀ < 0) (hμ₀ : 0 < μ₀) :
    (∀ᶠ t in 𝓝[<] (-1 / (2 * α₀)), 0 < 1 + 2 * α₀ * t) ∧
    (∀ x, Tendsto (fun t ↦
        ‖(blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).blowupWave y x t‖)
        (𝓝[<] (-1 / (2 * α₀))) atTop ∧
      Tendsto (fun t ↦
        ‖(blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).blowupWave z x t‖)
        (𝓝[<] (-1 / (2 * α₀))) atTop) ∧
    Tendsto (fun t ↦ eLpNorm (fun x ↦
        (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).blowupWave y x t) ⊤ volume)
      (𝓝[<] (-1 / (2 * α₀))) (𝓝 ⊤) ∧
    Tendsto (fun t ↦ eLpNorm (fun x ↦
        (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).blowupWave z x t) ⊤ volume)
      (𝓝[<] (-1 / (2 * α₀))) (𝓝 ⊤) := by
  have hpos_on : ∀ t ∈ Set.Iio (-1 / (2 * α₀)), 0 < 1 + 2 * α₀ * t := fun t ht ↦ by
    have hmul : 2 * α₀ * (-1 / (2 * α₀)) < 2 * α₀ * t := mul_lt_mul_of_neg_left ht (by linarith)
    have hcancel : 2 * α₀ * (-1 / (2 * α₀)) = -1 := by field_simp [hα₀.ne]
    linarith
  have hμ_tendsto : Tendsto (blowupExampleTransform h s α₀ β₀ γ₀ δ₀ ε₀ κ₀ μ₀).μ
      (𝓝[<] (-1 / (2 * α₀))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦ mul_pos hμ₀ (hpos_on t ht)⟩
    have hcont : Continuous (fun t ↦ μ₀ * (1 + 2 * α₀ * t)) := by fun_prop
    have hval : μ₀ * (1 + 2 * α₀ * (-1 / (2 * α₀))) = 0 := by field_simp [hα₀.ne]; ring
    change Tendsto (fun t ↦ μ₀ * (1 + 2 * α₀ * t)) (𝓝[<] (-1 / (2 * α₀))) (𝓝 0)
    rw [← hval]; exact (hcont.tendsto (-1 / (2 * α₀))).mono_left nhdsWithin_le_nhds
  exact ⟨eventually_mem_nhdsWithin.mono hpos_on,
    fun x ↦ ⟨tendsto_norm_blowupWave_atTop _ y x hμ_tendsto,
      tendsto_norm_blowupWave_atTop _ z x hμ_tendsto⟩,
    tendsto_eLpNorm_blowupWave_top _ y hμ_tendsto,
    tendsto_eLpNorm_blowupWave_top _ z hμ_tendsto⟩

/-- Counterexample to the literal blowup time formula `deriv γ₀ (-α₀)`: for the fundamental
characteristic solutions `μ₀(t) = t`, `μ₁(t) = 1`, `γ₀(t) = 1 / (2 t)` with `α₀ = -1 < 0` and
`μ(0) = 1`, one has `deriv γ₀ (-α₀) = -1 / 2`, where the wavefunction norm converges to `(√2)⁻¹`
and neither the pointwise norm nor the spatial `L^∞` norm blows up (whereas `γ₀(1 / 2) = -α₀`
gives true blowup at `1 / 2`). -/
theorem not_tendsto_blowupExample_at_deriv_gamma0 (h : ℝ → ℝ) (s β₀ γ₀ δ₀ ε₀ κ₀ y x : ℝ) :
    deriv (fun t : ℝ ↦ 1 / (2 * t)) (-(-1 : ℝ)) = -1 / 2 ∧
    (∀ t : ℝ, t ≠ 0 →
      (blowupExampleTransform h s (-1) β₀ γ₀ δ₀ ε₀ κ₀ 1).μ t =
        2 * 1 * t * (-1 + 1 / (2 * t))) ∧
    Tendsto (fun t ↦
        ‖(blowupExampleTransform h s (-1) β₀ γ₀ δ₀ ε₀ κ₀ 1).blowupWave y x t‖)
      (𝓝 (deriv (fun t : ℝ ↦ 1 / (2 * t)) (-(-1 : ℝ)))) (𝓝 ((Real.sqrt 2)⁻¹)) ∧
    ¬ Tendsto (fun t ↦
        ‖(blowupExampleTransform h s (-1) β₀ γ₀ δ₀ ε₀ κ₀ 1).blowupWave y x t‖)
      (𝓝 (deriv (fun t : ℝ ↦ 1 / (2 * t)) (-(-1 : ℝ)))) atTop ∧
    ¬ Tendsto (fun t ↦ eLpNorm (fun w ↦
        (blowupExampleTransform h s (-1) β₀ γ₀ δ₀ ε₀ κ₀ 1).blowupWave y w t) ⊤ volume)
      (𝓝 (deriv (fun t : ℝ ↦ 1 / (2 * t)) (-(-1 : ℝ)))) (𝓝 ⊤) := by
  have hderiv : deriv (fun t : ℝ ↦ 1 / (2 * t)) (-(-1 : ℝ)) = -1 / 2 := by
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 1 := by
      convert (hasDerivAt_id (1 : ℝ)).const_mul 2 using 1
      · ext t; simp
      · ring
    have hd : HasDerivAt (fun t : ℝ ↦ 1 / (2 * t)) (-1 / 2) 1 := by
      convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).div h2t (by norm_num) using 1; norm_num
    rw [neg_neg, hd.deriv]
  have hμ_id : ∀ t : ℝ, t ≠ 0 → (blowupExampleTransform h s (-1) β₀ γ₀ δ₀ ε₀ κ₀ 1).μ t =
      2 * 1 * t * (-1 + 1 / (2 * t)) := fun t ht ↦ by
    rw [blowupExampleTransform_μ]; field_simp [ht]; ring
  have hcont_norm : Tendsto (fun t ↦
        ‖(blowupExampleTransform h s (-1) β₀ γ₀ δ₀ ε₀ κ₀ 1).blowupWave y x t‖)
      (𝓝 (-1 / 2 : ℝ)) (𝓝 ((Real.sqrt 2)⁻¹)) := by
    simp_rw [SimilarityTransform1D.norm_blowupWave, blowupExampleTransform_μ]
    have hc : ContinuousAt (fun t : ℝ ↦ (Real.sqrt (1 * (1 + 2 * (-1) * t)))⁻¹) (-1 / 2) :=
      (Real.continuous_sqrt.continuousAt.comp (by fun_prop)).inv₀ (by norm_num)
    convert hc.tendsto using 2; norm_num
  refine ⟨hderiv, hμ_id, hderiv ▸ hcont_norm, ?_, ?_⟩
  · rw [hderiv]; intro hatTop
    have hlt := hcont_norm.eventually (gt_mem_nhds (lt_add_one ((Real.sqrt 2)⁻¹)))
    have hge := hatTop.eventually (Filter.eventually_ge_atTop ((Real.sqrt 2)⁻¹ + 1))
    obtain ⟨t, ht1, ht2⟩ := (hlt.and hge).exists; linarith
  · rw [hderiv]; intro htop
    have hlp := ENNReal.tendsto_ofReal hcont_norm
    simp_rw [SimilarityTransform1D.norm_blowupWave,
      ← SimilarityTransform1D.eLpNorm_blowupWave_top _ y] at hlp
    exact ENNReal.ofReal_ne_top (tendsto_nhds_unique hlp htop)

private lemma hasDerivAt_blowupExamplePaper_κ_zero :
    HasDerivAt (blowupExampleTransformPaper (fun _ ↦ 0) 1 (-1) 1 0 1 0 0 1).κ (-1 / 4) 0 := by
  have hfun : (blowupExampleTransformPaper (fun _ ↦ 0) 1 (-1) 1 0 1 0 0 1).κ =
      fun t : ℝ ↦ 0 - (-1) * t / (-4 * (1 + 2 * (-1) * t)) := by
    ext t; simp_rw [blowupExampleTransformPaper_κ, zero_div]
    rw [intervalIntegral.integral_zero, mul_zero, sub_zero, show (4 : ℝ) * (-1) = -4 by norm_num]
    ring
  rw [hfun]
  convert hasDerivAt_sub_mul_div_linear 0 (-1) (-4) (-1) 0 (by norm_num) (by norm_num) using 1
  norm_num

/-- Counterexample to the literal phase `κ(t)`: for `α₀ = -1 < 0`, `β₀ = 1`, `γ₀ = 0`, `δ₀ = 1`,
`ε₀ = 0`, `κ₀ = 0`, `μ₀ = 1 > 0`, `h = 0`, and `s = 1 > 0`, `blowupExampleTransformPaper` fails
`IsModifiedRiccatiSolution1D` at `t = 0`. -/
theorem not_isModifiedRiccatiSolution1D_blowupExamplePaper :
    ¬ IsModifiedRiccatiSolution1D (blowupExampleCoeffs (fun _ ↦ 0) 1)
      (blowupExampleTransformPaper (fun _ ↦ 0) 1 (-1) 1 0 1 0 0 1) 0 := by
  intro hRic
  have hRκ := ((isModifiedRiccatiSolution1D_iff _ _ 0).mp hRic).2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hasDerivAt_blowupExamplePaper_κ_zero.deriv, blowupExampleTransformPaper_δ,
    blowupExampleTransformPaper_μ] at hRκ
  simp only [blowupExampleCoeffs_a, blowupExampleCoeffs_g, blowupExampleCoeffs_h,
    blowupExampleCoeffs_s] at hRκ
  norm_num at hRκ

/-- Counterexample to the literal phase `κ(t)` at the PDE level: for `α₀ = -1 < 0`, `β₀ = 1`,
`γ₀ = 0`, `δ₀ = 1`, `ε₀ = 0`, `κ₀ = 0`, `μ₀ = 1 > 0`, `h = 0`, and `s = 1 > 0`, the plane-wave
pair generated by `blowupExampleTransformPaper` fails `SolvesVCNLS1D` at `(0, 0)`. -/
theorem not_solvesVCNLS1D_blowupExamplePaper :
    ¬ SolvesVCNLS1D (blowupExampleCoeffs (fun _ ↦ 0) 1)
      ((blowupExampleTransformPaper (fun _ ↦ 0) 1 (-1) 1 0 1 0 0 1).blowupWave 0)
      ((blowupExampleTransformPaper (fun _ ↦ 0) 1 (-1) 1 0 1 0 0 1).blowupWave 0) 0 0 := by
  intro hSol
  let C := blowupExampleCoeffs (fun _ ↦ 0) 1
  let P_rep := blowupExampleTransform (fun _ ↦ 0) 1 (-1) 1 0 1 0 0 1
  let P_pap := blowupExampleTransformPaper (fun _ ↦ 0) 1 (-1) 1 0 1 0 0 1
  have hSol_rep : SolvesVCNLS1D C (P_rep.blowupWave 0) (P_rep.blowupWave 0) 0 0 :=
    solvesVCNLS1D_blowupExample 0 0 0 0 continuous_const zero_lt_one (by norm_num)
  have hspace_eq : (fun y ↦ P_pap.blowupWave 0 y 0) = (fun y ↦ P_rep.blowupWave 0 y 0) := by
    ext x; simp [P_pap, P_rep, blowupExampleTransform, blowupExampleTransformPaper,
      SimilarityTransform1D.blowupWave_def]
  have hpde_pap := ((solvesVCNLS1D_iff C (P_pap.blowupWave 0) (P_pap.blowupWave 0) 0 0).mp
    hSol).2.2.2.2.2.2.1
  have hpde_rep := ((solvesVCNLS1D_iff C (P_rep.blowupWave 0) (P_rep.blowupWave 0) 0 0).mp
    hSol_rep).2.2.2.2.2.2.1
  have hlhs_eq : I * deriv (fun τ ↦ P_pap.blowupWave 0 0 τ) 0 =
      I * deriv (fun τ ↦ P_rep.blowupWave 0 0 τ) 0 := by
    rw [hpde_pap, hspace_eq, congr_fun hspace_eq 0, ← hpde_rep]
  have hRic_rep := isModifiedRiccatiSolution1D_blowupExample (h := fun _ ↦ (0 : ℝ)) (s := 1)
    (α₀ := -1) (β₀ := 1) (γ₀ := 0) (δ₀ := 1) (ε₀ := 0) (κ₀ := 0) (μ₀ := 1) (t := 0)
    continuous_const zero_lt_one (by norm_num)
  rcases (isModifiedRiccatiSolution1D_iff C P_rep 0).mp hRic_rep with
    ⟨hα, hβ, hγ, hδ, hε, hκ_rep, hμ_diff, -, -, -, -, -, hRκ_rep, -⟩
  have htime_rep := hasDerivAt_blowupWave_time P_rep 0 0 0 hα hβ hγ hδ hε hκ_rep hμ_diff
    (by simp [P_rep])
  have htime_pap := hasDerivAt_blowupWave_time P_pap 0 0 0 hα hβ hγ hδ hε
    hasDerivAt_blowupExamplePaper_κ_zero.differentiableAt hμ_diff (by simp [P_pap])
  have hw_pap : P_pap.blowupWave 0 0 0 = 1 := by
    simp [P_pap, SimilarityTransform1D.blowupWave_def]
  have hw_rep : P_rep.blowupWave 0 0 0 = 1 := by
    simp [P_rep, SimilarityTransform1D.blowupWave_def]
  rw [htime_pap.deriv, htime_rep.deriv, hasDerivAt_blowupExamplePaper_κ_zero.deriv, hRκ_rep,
    hw_pap, hw_rep] at hlhs_eq
  simp only [P_pap, P_rep, C, blowupExampleTransform_δ, blowupExampleTransform_μ,
    blowupExampleTransformPaper_μ, blowupExampleCoeffs_a, blowupExampleCoeffs_g,
    blowupExampleCoeffs_h, blowupExampleCoeffs_s] at hlhs_eq
  have hre := congr_arg Complex.re hlhs_eq
  norm_num at hre

end Papers.arxiv_2310_14440
