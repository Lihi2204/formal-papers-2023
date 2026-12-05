module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Reinhardt, Dean Lee, Wolfgang P.
   Schleich, Matthias Meister, "Conformal duality of the nonlinear Schr\"odinger equation:
   Theory and applications to parameter estimation", arXiv:2306.17720 (v1),
   https://arxiv.org/abs/2306.17720. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17720.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Madelung Amplitude-Phase Reduction, Discriminant Classification, and Hamiltonian Correspondence

Formalizes the Madelung amplitude-phase reduction of the dimensionless 1D time-independent
cubic-quintic nonlinear Schr\"odinger equation, the degree-reduction specializations, the
discriminant root-class trichotomy ($\Delta > 0$, $\Delta = 0$, $\Delta < 0$), and the Newtonian
Hamiltonian correspondence (including a concrete counterexample to the $-4 a_0$ energy level
claim).

## Main declarations

- `Papers.arxiv_2306_17720.stationaryNLSE_of_densityODE_phaseGradientODE`: Forward reduction from
  the coupled density and phase-gradient ODEs to the stationary cubic-quintic NLSE.
- `Papers.arxiv_2306_17720.stationaryNLSE_of_const_density`: Constant-amplitude stationary state
  at a multiple root of the quartic density polynomial.
- `Papers.arxiv_2306_17720.densityODE_phaseGradientODE_of_stationaryNLSE`: Converse reconstruction
  of the phase flux constant $a_0$ and density polynomial constant $a_1$ on an open convex
  interval.
- `Papers.arxiv_2306_17720.densityPolyVal_cubic_of_a4_eq_zero` and
  `densityPolyVal_quadratic_of_linear_schrodinger`: Degree reduction for cubic and linear
  Schr\"odinger limits.
- `Papers.arxiv_2306_17720.quarticRootDiscriminant_pos_of_four_distinct_real`,
  `quarticRootDiscriminant_eq_zero_iff`, and `quarticRootDiscriminant_conj_pair`: Root-class
  trichotomy according to the sign of the quartic discriminant $\Delta$.
- `Papers.arxiv_2306_17720.classicalHamiltonian_eq_two_mul_a0_iff` and
  `classicalHamiltonian_neg_four_a0_counterexample`: Exact energy level $2 a_0$ in the Newtonian
  Hamiltonian correspondence and counterexample for $-4 a_0$.
-/

public section

namespace Papers.arxiv_2306_17720

/-! ### Private calculus helpers for the Madelung representation -/

private noncomputable def densityPolyDerivVal (a₄ a₃ a₂ a₁ : ℝ) (σ : ℝ) : ℝ :=
  16 / 3 * a₄ * σ ^ 3 + 12 * a₃ * σ ^ 2 - 16 * a₂ * σ - 16 * a₁

private lemma hasDerivAt_densityPolyVal (a₄ a₃ a₂ a₁ a₀ σ : ℝ) :
    HasDerivAt (densityPolyVal a₄ a₃ a₂ a₁ a₀) (densityPolyDerivVal a₄ a₃ a₂ a₁ σ) σ := by
  have h4 : HasDerivAt (fun s ↦ 4 / 3 * a₄ * s ^ 4)
      (4 / 3 * a₄ * ((4 : ℕ) * σ ^ 3)) σ :=
    (hasDerivAt_pow 4 σ).const_mul (4 / 3 * a₄)
  have h3 : HasDerivAt (fun s ↦ 4 * a₃ * s ^ 3)
      (4 * a₃ * ((3 : ℕ) * σ ^ 2)) σ :=
    (hasDerivAt_pow 3 σ).const_mul (4 * a₃)
  have h2 : HasDerivAt (fun s ↦ 8 * a₂ * s ^ 2)
      (8 * a₂ * ((2 : ℕ) * σ ^ 1)) σ :=
    (hasDerivAt_pow 2 σ).const_mul (8 * a₂)
  have h1 := (hasDerivAt_id σ).const_mul (16 * a₁)
  have hall := (((h4.add h3).sub h2).sub h1).sub (hasDerivAt_const σ (4 * a₀))
  convert hall using 1
  · ext s
    simp [densityPolyVal_apply]
  · simp only [densityPolyDerivVal, Nat.cast_ofNat]
    ring

private noncomputable def ampPhaseFirstDeriv (σ φ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (((deriv σ x / (2 * Real.sqrt (σ x)) : ℝ) : ℂ) +
    ((Real.sqrt (σ x) : ℝ) : ℂ) * Complex.I * ((deriv φ x : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (φ x : ℂ))

private lemma hasDerivAt_amplitudePhaseWave {σ φ : ℝ → ℝ} {x : ℝ}
    (hσ_pos : 0 < σ x) (hσ : DifferentiableAt ℝ σ x) (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (amplitudePhaseWave σ φ) (ampPhaseFirstDeriv σ φ x) x := by
  have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (σ y))
      (deriv σ x / (2 * Real.sqrt (σ x))) x :=
    hσ.hasDerivAt.sqrt hσ_pos.ne'
  have hA : HasDerivAt (fun y ↦ ((Real.sqrt (σ y) : ℝ) : ℂ))
      (((deriv σ x / (2 * Real.sqrt (σ x)) : ℝ) : ℂ)) x :=
    hsqrt.ofReal_comp
  have hiφ := hφ.hasDerivAt.ofReal_comp.const_mul Complex.I
  have hE := hiφ.cexp
  have hmul := hA.mul hE
  have heq :
      ((fun y ↦ ((Real.sqrt (σ y) : ℝ) : ℂ)) * fun y ↦ Complex.exp (Complex.I * (φ y : ℂ))) =
        amplitudePhaseWave σ φ := by
    ext y
    simp [amplitudePhaseWave_apply]
  rw [← heq]
  convert hmul using 1
  simp only [ampPhaseFirstDeriv]
  ring

private lemma secondDeriv_amplitudePhaseWave {I : Set ℝ} (hI : IsOpen I) {σ φ : ℝ → ℝ}
    (hσ_pos : ∀ x ∈ I, 0 < σ x)
    (hσ_diff : DifferentiableOn ℝ σ I)
    (hσ'_diff : DifferentiableOn ℝ (deriv σ) I)
    (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ'_diff : DifferentiableOn ℝ (deriv φ) I)
    {x : ℝ} (hx : x ∈ I) :
    deriv (deriv (amplitudePhaseWave σ φ)) x =
      ((((2 * σ x * deriv (deriv σ) x - deriv σ x ^ 2 -
            4 * σ x ^ 2 * deriv φ x ^ 2) /
          (4 * σ x * Real.sqrt (σ x)) : ℝ) : ℂ) +
        Complex.I * (((deriv σ x * deriv φ x + σ x * deriv (deriv φ) x) /
          Real.sqrt (σ x) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φ x : ℂ)) := by
  have hx_pos := hσ_pos x hx
  have hsqrt_pos : 0 < Real.sqrt (σ x) := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ne : Real.sqrt (σ x) ≠ 0 := hsqrt_pos.ne'
  have hsq : Real.sqrt (σ x) ^ 2 = σ x := Real.sq_sqrt hx_pos.le
  have hσ_at : ∀ y ∈ I, DifferentiableAt ℝ σ y := fun y hy ↦
    hσ_diff.differentiableAt (hI.mem_nhds hy)
  have hφ_at : ∀ y ∈ I, DifferentiableAt ℝ φ y := fun y hy ↦
    hφ_diff.differentiableAt (hI.mem_nhds hy)
  have hσ₂ : DifferentiableAt ℝ (deriv σ) x := hσ'_diff.differentiableAt (hI.mem_nhds hx)
  have hφ₂ : DifferentiableAt ℝ (deriv φ) x := hφ'_diff.differentiableAt (hI.mem_nhds hx)
  have h_ev : deriv (amplitudePhaseWave σ φ) =ᶠ[nhds x] ampPhaseFirstDeriv σ φ := by
    filter_upwards [hI.mem_nhds hx] with y hy
    exact (hasDerivAt_amplitudePhaseWave (hσ_pos y hy) (hσ_at y hy) (hφ_at y hy)).deriv
  have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (σ y))
      (deriv σ x / (2 * Real.sqrt (σ x))) x :=
    (hσ_at x hx).hasDerivAt.sqrt hx_pos.ne'
  have h2sqrt : HasDerivAt (fun y ↦ 2 * Real.sqrt (σ y))
      (2 * (deriv σ x / (2 * Real.sqrt (σ x)))) x :=
    hsqrt.const_mul 2
  have hquot : HasDerivAt (fun y ↦ deriv σ y / (2 * Real.sqrt (σ y)))
      ((deriv (deriv σ) x * (2 * Real.sqrt (σ x)) -
          deriv σ x * (2 * (deriv σ x / (2 * Real.sqrt (σ x))))) /
        (2 * Real.sqrt (σ x)) ^ 2) x :=
    hσ₂.hasDerivAt.div h2sqrt (mul_ne_zero two_ne_zero hsqrt_ne)
  have hC1 : HasDerivAt (fun y ↦ ((Real.sqrt (σ y) : ℝ) : ℂ) * Complex.I)
      (((deriv σ x / (2 * Real.sqrt (σ x)) : ℝ) : ℂ) * Complex.I) x :=
    hsqrt.ofReal_comp.mul_const Complex.I
  have hφ'_c := hφ₂.hasDerivAt.ofReal_comp
  have hC2 := hC1.mul hφ'_c
  have hpref := hquot.ofReal_comp.add hC2
  have hiφ := (hφ_at x hx).hasDerivAt.ofReal_comp.const_mul Complex.I
  have hE := hiφ.cexp
  have hall := hpref.mul hE
  rw [(hall.congr_of_eventuallyEq h_ev).deriv]
  have hsq4 : Real.sqrt (σ x) ^ 4 = σ x ^ 2 := by
    calc Real.sqrt (σ x) ^ 4
        = (Real.sqrt (σ x) ^ 2) ^ 2 := by ring
      _ = σ x ^ 2 := by rw [hsq]
  have hre_id :
      (deriv (deriv σ) x * (2 * Real.sqrt (σ x)) -
          deriv σ x * (2 * (deriv σ x / (2 * Real.sqrt (σ x))))) /
        (2 * Real.sqrt (σ x)) ^ 2 -
        Real.sqrt (σ x) * deriv φ x ^ 2 =
      (2 * σ x * deriv (deriv σ) x - deriv σ x ^ 2 -
        4 * σ x ^ 2 * deriv φ x ^ 2) / (4 * σ x * Real.sqrt (σ x)) := by
    have hσ_ne : σ x ≠ 0 := hx_pos.ne'
    field_simp
    rw [hsq, hsq4]
    ring
  have him_id :
      deriv σ x / (2 * Real.sqrt (σ x)) * deriv φ x +
        Real.sqrt (σ x) * deriv (deriv φ) x +
        deriv σ x / (2 * Real.sqrt (σ x)) * deriv φ x =
      (deriv σ x * deriv φ x + σ x * deriv (deriv φ) x) / Real.sqrt (σ x) := by
    field_simp
    rw [hsq]
    ring
  rw [← hre_id, ← him_id]
  dsimp only [Pi.add_apply, Pi.mul_apply]
  push_cast
  linear_combination
    ((Real.sqrt (σ x) : ℝ) : ℂ) * ((deriv φ x : ℝ) : ℂ) ^ 2 *
      Complex.exp (Complex.I * (φ x : ℂ)) * Complex.I_sq

private lemma norm_sq_amplitudePhaseWave {σ : ℝ → ℝ} (φ : ℝ → ℝ) {x : ℝ} (hσ : 0 ≤ σ x) :
    ‖amplitudePhaseWave σ φ x‖ ^ 2 = σ x := by
  rw [amplitudePhaseWave_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    mul_one, Real.sq_sqrt hσ]

private lemma stationaryNLSE_amplitudePhaseWave_iff {I : Set ℝ} (hI : IsOpen I)
    {a₂ a₃ a₄ : ℝ} {σ φ : ℝ → ℝ}
    (hσ_pos : ∀ x ∈ I, 0 < σ x)
    (hσ_diff : DifferentiableOn ℝ σ I)
    (hσ'_diff : DifferentiableOn ℝ (deriv σ) I)
    (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ'_diff : DifferentiableOn ℝ (deriv φ) I)
    {x : ℝ} (hx : x ∈ I) :
    StationaryNLSE a₂ a₃ a₄ (amplitudePhaseWave σ φ) x ↔
      2 * σ x * deriv (deriv σ) x - deriv σ x ^ 2 - 4 * σ x ^ 2 * deriv φ x ^ 2 =
        4 * a₄ * σ x ^ 4 + 8 * a₃ * σ x ^ 3 - 8 * a₂ * σ x ^ 2 ∧
      deriv σ x * deriv φ x + σ x * deriv (deriv φ) x = 0 := by
  have hx_pos := hσ_pos x hx
  have hσ_ne : σ x ≠ 0 := hx_pos.ne'
  have hsqrt_ne : Real.sqrt (σ x) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
  have hsq : Real.sqrt (σ x) ^ 2 = σ x := Real.sq_sqrt hx_pos.le
  have hd2 := secondDeriv_amplitudePhaseWave hI hσ_pos hσ_diff hσ'_diff hφ_diff hφ'_diff hx
  have hnorm2 : ‖amplitudePhaseWave σ φ x‖ ^ 2 = σ x :=
    norm_sq_amplitudePhaseWave φ hx_pos.le
  have hnorm4 : ‖amplitudePhaseWave σ φ x‖ ^ 4 = σ x ^ 2 := by
    calc ‖amplitudePhaseWave σ φ x‖ ^ 4
        = (‖amplitudePhaseWave σ φ x‖ ^ 2) ^ 2 := by ring
      _ = σ x ^ 2 := by rw [hnorm2]
  rw [stationaryNLSE_iff, hd2, hnorm2, hnorm4, amplitudePhaseWave_apply]
  set E : ℂ := Complex.exp (Complex.I * (φ x : ℂ))
  set R₁ : ℝ :=
    (2 * σ x * deriv (deriv σ) x - deriv σ x ^ 2 - 4 * σ x ^ 2 * deriv φ x ^ 2) /
      (4 * σ x * Real.sqrt (σ x))
  set R₂ : ℝ := (deriv σ x * deriv φ x + σ x * deriv (deriv φ) x) / Real.sqrt (σ x)
  set Z : ℂ :=
    -(1 / 2 : ℂ) * ((R₁ : ℂ) + Complex.I * (R₂ : ℂ)) +
      (a₃ : ℂ) * (σ x : ℂ) * ((Real.sqrt (σ x) : ℝ) : ℂ) +
      (a₄ / 2 : ℂ) * ((σ x ^ 2 : ℝ) : ℂ) * ((Real.sqrt (σ x) : ℝ) : ℂ) -
      (a₂ : ℂ) * ((Real.sqrt (σ x) : ℝ) : ℂ)
  have hlhs :
      -(1 / 2 : ℂ) * (((R₁ : ℂ) + Complex.I * (R₂ : ℂ)) * E) +
        (a₃ : ℂ) * (σ x : ℂ) * (((Real.sqrt (σ x) : ℝ) : ℂ) * E) +
        (a₄ / 2 : ℂ) * ((σ x ^ 2 : ℝ) : ℂ) * (((Real.sqrt (σ x) : ℝ) : ℂ) * E) -
        (a₂ : ℂ) * (((Real.sqrt (σ x) : ℝ) : ℂ) * E) = Z * E := by
    simp only [Z]
    ring
  rw [← sub_eq_zero, hlhs, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _),
    Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  have hZ_re : Z.re =
      -(1 / 2) * R₁ + (a₃ * σ x + a₄ / 2 * σ x ^ 2 - a₂) * Real.sqrt (σ x) := by
    simp only [Z, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.neg_im, Complex.div_ofNat_im,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hZ_im : Z.im = -(1 / 2) * R₂ := by
    simp only [Z, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.neg_im, Complex.div_ofNat_im,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hZ_re, hZ_im]
  dsimp [R₁, R₂]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · field_simp at hre
      rw [hsq] at hre
      linarith
    · field_simp at him
      linarith
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · field_simp
      rw [hsq]
      linarith
    · field_simp
      linarith

private lemma stationaryNLSE_of_secondDeriv_eq {I : Set ℝ} (hI : IsOpen I)
    {a₄ a₃ a₂ a₁ a₀ s : ℝ} {σ φ : ℝ → ℝ}
    (hσ_pos : ∀ x ∈ I, 0 < σ x)
    (hσ_diff : DifferentiableOn ℝ σ I)
    (hσ'_diff : DifferentiableOn ℝ (deriv σ) I)
    (hφ_diff : DifferentiableOn ℝ φ I)
    (hs : s ^ 2 = 1) (ha₀ : 0 ≤ a₀)
    (hDens : ∀ x ∈ I, DensityODE a₄ a₃ a₂ a₁ a₀ σ x)
    (hPhase : ∀ x ∈ I, PhaseGradientODE s a₀ σ φ x)
    (hDeriv2 : ∀ x ∈ I, 2 * deriv (deriv σ) x = densityPolyDerivVal a₄ a₃ a₂ a₁ (σ x)) :
    ∀ x ∈ I, StationaryNLSE a₂ a₃ a₄ (amplitudePhaseWave σ φ) x := by
  have hφ'_eq : Set.EqOn (deriv φ) (fun y ↦ s * Real.sqrt a₀ / σ y) I := fun y hy ↦ by
    simpa [phaseGradientODE_iff] using hPhase y hy
  have hφ'_diff : DifferentiableOn ℝ (deriv φ) I := by
    refine DifferentiableOn.congr (fun y hy ↦ ?_) hφ'_eq
    exact ((differentiableAt_const _).div (hσ_diff.differentiableAt (hI.mem_nhds hy))
      (hσ_pos y hy).ne').differentiableWithinAt
  intro x hx
  have hx_pos := hσ_pos x hx
  have hσ_ne : σ x ≠ 0 := hx_pos.ne'
  have hφ'_has : HasDerivAt (fun y ↦ s * Real.sqrt a₀ / σ y)
      (-(s * Real.sqrt a₀) * deriv σ x / σ x ^ 2) x := by
    have h1 := ((hσ_diff.differentiableAt (hI.mem_nhds hx)).hasDerivAt.inv hσ_ne).const_mul
      (s * Real.sqrt a₀)
    convert h1 using 1
    · ext y
      simp [div_eq_mul_inv]
    · ring
  have hφ₂_has : HasDerivAt (deriv φ) (-(s * Real.sqrt a₀) * deriv σ x / σ x ^ 2) x :=
    hφ'_has.congr_of_eventuallyEq (hφ'_eq.eventuallyEq_of_mem (hI.mem_nhds hx))
  rw [stationaryNLSE_amplitudePhaseWave_iff hI hσ_pos hσ_diff hσ'_diff hφ_diff hφ'_diff hx]
  refine ⟨?_, ?_⟩
  · have hφ'_sq : 4 * σ x ^ 2 * deriv φ x ^ 2 = 4 * a₀ := by
      rw [hφ'_eq hx, div_pow, mul_pow, hs, one_mul, Real.sq_sqrt ha₀]
      field_simp
    have hd_eq : deriv σ x ^ 2 = densityPolyVal a₄ a₃ a₂ a₁ a₀ (σ x) := by
      simpa [densityODE_iff] using hDens x hx
    have h2σ : 2 * σ x * deriv (deriv σ) x =
        σ x * densityPolyDerivVal a₄ a₃ a₂ a₁ (σ x) := by
      calc 2 * σ x * deriv (deriv σ) x
          = σ x * (2 * deriv (deriv σ) x) := by ring
        _ = σ x * densityPolyDerivVal a₄ a₃ a₂ a₁ (σ x) := by rw [hDeriv2 x hx]
    rw [h2σ, hd_eq, hφ'_sq]
    simp only [densityPolyDerivVal, densityPolyVal_apply]
    ring
  · rw [hφ'_eq hx, hφ₂_has.deriv]
    field_simp
    ring

/-! ### 1. Madelung amplitude-phase reduction and reconstruction -/

/-- Forward Madelung reduction: on an open set `I` where `σ > 0` and `deriv σ ≠ 0`, solutions
`(σ, φ)` of the coupled density ODE and phase-gradient ODE assemble into a solution
$\psi(x) = \sqrt{\sigma(x)} \exp(i \phi(x))$ of the stationary cubic-quintic NLSE. -/
theorem stationaryNLSE_of_densityODE_phaseGradientODE {I : Set ℝ} (hI : IsOpen I)
    {a₄ a₃ a₂ a₁ a₀ s : ℝ} {σ φ : ℝ → ℝ}
    (hσ_pos : ∀ x ∈ I, 0 < σ x)
    (hσ_diff : DifferentiableOn ℝ σ I)
    (hσ'_diff : DifferentiableOn ℝ (deriv σ) I)
    (hφ_diff : DifferentiableOn ℝ φ I)
    (hs : s ^ 2 = 1) (ha₀ : 0 ≤ a₀)
    (hDens : ∀ x ∈ I, DensityODE a₄ a₃ a₂ a₁ a₀ σ x)
    (hPhase : ∀ x ∈ I, PhaseGradientODE s a₀ σ φ x)
    (hσ'_ne : ∀ x ∈ I, deriv σ x ≠ 0) :
    ∀ x ∈ I, StationaryNLSE a₂ a₃ a₄ (amplitudePhaseWave σ φ) x := by
  refine stationaryNLSE_of_secondDeriv_eq hI hσ_pos hσ_diff hσ'_diff hφ_diff
    hs ha₀ hDens hPhase fun x hx ↦ ?_
  have h_ev : (fun y ↦ deriv σ y ^ 2) =ᶠ[nhds x]
      (fun y ↦ densityPolyVal a₄ a₃ a₂ a₁ a₀ (σ y)) := by
    filter_upwards [hI.mem_nhds hx] with y hy
    simpa [densityODE_iff] using hDens y hy
  have hσ'_at : HasDerivAt (deriv σ) (deriv (deriv σ) x) x :=
    (hσ'_diff.differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hlhs : HasDerivAt (fun y ↦ deriv σ y ^ 2)
      (2 * deriv σ x * deriv (deriv σ) x) x := by
    convert HasDerivAt.pow hσ'_at 2 using 1
    ring
  have hrhs : HasDerivAt (fun y ↦ densityPolyVal a₄ a₃ a₂ a₁ a₀ (σ y))
      (densityPolyDerivVal a₄ a₃ a₂ a₁ (σ x) * deriv σ x) x :=
    (hasDerivAt_densityPolyVal a₄ a₃ a₂ a₁ a₀ (σ x)).comp x
      (hσ_diff.differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have heq_deriv := (hlhs.congr_of_eventuallyEq h_ev.symm).unique hrhs
  exact mul_right_cancel₀ (hσ'_ne x hx) (by linarith)

/-- Constant-amplitude stationary state at a multiple root `σ₀ > 0` of the quartic density
polynomial (`P(σ₀) = 0` and `P'(σ₀) = 0`). -/
theorem stationaryNLSE_of_const_density {I : Set ℝ} (hI : IsOpen I)
    {a₄ a₃ a₂ a₁ a₀ s σ₀ : ℝ} {φ : ℝ → ℝ}
    (hσ₀ : 0 < σ₀)
    (hroot : densityPolyVal a₄ a₃ a₂ a₁ a₀ σ₀ = 0)
    (hmult : deriv (densityPolyVal a₄ a₃ a₂ a₁ a₀) σ₀ = 0)
    (hφ_diff : DifferentiableOn ℝ φ I)
    (hs : s ^ 2 = 1) (ha₀ : 0 ≤ a₀)
    (hPhase : ∀ x ∈ I, PhaseGradientODE s a₀ (fun _ ↦ σ₀) φ x) :
    ∀ x ∈ I, StationaryNLSE a₂ a₃ a₄ (amplitudePhaseWave (fun _ ↦ σ₀) φ) x := by
  have hP' : densityPolyDerivVal a₄ a₃ a₂ a₁ σ₀ = 0 := by
    rw [← (hasDerivAt_densityPolyVal a₄ a₃ a₂ a₁ a₀ σ₀).deriv]
    exact hmult
  have h0 : deriv (fun _ : ℝ ↦ σ₀) = fun _ ↦ (0 : ℝ) := by
    ext y
    exact deriv_const y σ₀
  refine stationaryNLSE_of_secondDeriv_eq (a₁ := a₁) hI (fun _ _ ↦ hσ₀)
    (differentiableOn_const σ₀) ?_ hφ_diff hs ha₀ ?_ hPhase ?_
  · rw [h0]
    exact differentiableOn_const 0
  · intro x _
    rw [densityODE_iff, deriv_const]
    linarith [hroot]
  · intro x _
    rw [h0, deriv_const, hP']
    ring

private lemma is_const_of_deriv_eq_zero_on_open_convex {I : Set ℝ} (hI : IsOpen I)
    (hIconv : Convex ℝ I) {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I)
    (hf' : ∀ x ∈ I, deriv f x = 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x = f y := by
  refine hIconv.is_const_of_fderivWithin_eq_zero hf (fun z hz ↦ ?_) hx hy
  rw [fderivWithin_of_isOpen hI hz]
  ext
  simp [hf' z hz]

/-- Conservation of the Madelung phase flux `σ(x) * deriv φ x` along any positive-density
stationary solution on an open convex set `I`. -/
theorem phaseFlux_const_of_stationaryNLSE {I : Set ℝ} (hI : IsOpen I)
    (hIconv : Convex ℝ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) {a₂ a₃ a₄ : ℝ} {σ φ : ℝ → ℝ}
    (hσ_pos : ∀ x ∈ I, 0 < σ x) (hσ : ContDiffOn ℝ 2 σ I) (hφ : ContDiffOn ℝ 2 φ I)
    (hNLSE : ∀ x ∈ I, StationaryNLSE a₂ a₃ a₄ (amplitudePhaseWave σ φ) x) :
    ∃ c : ℝ, ∀ x ∈ I, σ x * deriv φ x = c := by
  have hσ_diff : DifferentiableOn ℝ σ I := hσ.differentiableOn (by decide)
  have hφ_diff : DifferentiableOn ℝ φ I := hφ.differentiableOn (by decide)
  have hσ'_diff : DifferentiableOn ℝ (deriv σ) I :=
    (hσ.deriv_of_isOpen hI (m := 1) le_rfl).differentiableOn (by decide)
  have hφ'_diff : DifferentiableOn ℝ (deriv φ) I :=
    (hφ.deriv_of_isOpen hI (m := 1) le_rfl).differentiableOn (by decide)
  have hflux_diff : DifferentiableOn ℝ (fun x ↦ σ x * deriv φ x) I :=
    hσ_diff.mul hφ'_diff
  have hflux_deriv : ∀ x ∈ I, deriv (fun y ↦ σ y * deriv φ y) x = 0 := by
    intro x hx
    have hnlse := (stationaryNLSE_amplitudePhaseWave_iff hI hσ_pos hσ_diff hσ'_diff
      hφ_diff hφ'_diff hx).mp (hNLSE x hx)
    have hd_prod : HasDerivAt (fun y ↦ σ y * deriv φ y)
        (deriv σ x * deriv φ x + σ x * deriv (deriv φ) x) x :=
      (hσ_diff.differentiableAt (hI.mem_nhds hx)).hasDerivAt.mul
        (hφ'_diff.differentiableAt (hI.mem_nhds hx)).hasDerivAt
    rw [hd_prod.deriv, hnlse.2]
  exact ⟨σ x₀ * deriv φ x₀, fun x hx ↦
    is_const_of_deriv_eq_zero_on_open_convex hI hIconv hflux_diff hflux_deriv hx hx₀⟩

/-- Converse Madelung reconstruction: on an open convex set `I`, any positive-density `C²`
amplitude-phase solution $\psi = \sqrt{\sigma} e^{i\phi}$ of the stationary cubic-quintic NLSE
satisfies both the phase-gradient ODE and the density ODE for suitable constants `a₀ ≥ 0`,
`s ∈ {-1, 1}`, and `a₁ ∈ ℝ`. -/
theorem densityODE_phaseGradientODE_of_stationaryNLSE {I : Set ℝ} (hI : IsOpen I)
    (hIconv : Convex ℝ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) {a₂ a₃ a₄ : ℝ} {σ φ : ℝ → ℝ}
    (hσ_pos : ∀ x ∈ I, 0 < σ x) (hσ : ContDiffOn ℝ 2 σ I) (hφ : ContDiffOn ℝ 2 φ I)
    (hNLSE : ∀ x ∈ I, StationaryNLSE a₂ a₃ a₄ (amplitudePhaseWave σ φ) x) :
    ∃ a₁ a₀ s : ℝ, s ^ 2 = 1 ∧ 0 ≤ a₀ ∧
      (∀ x ∈ I, DensityODE a₄ a₃ a₂ a₁ a₀ σ x) ∧
      (∀ x ∈ I, PhaseGradientODE s a₀ σ φ x) := by
  obtain ⟨c, hc⟩ := phaseFlux_const_of_stationaryNLSE hI hIconv hx₀ hσ_pos hσ hφ hNLSE
  set a₀ : ℝ := c ^ 2
  set s : ℝ := if 0 ≤ c then 1 else -1
  have hs : s ^ 2 = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  have ha₀ : 0 ≤ a₀ := sq_nonneg c
  have hsc : s * Real.sqrt a₀ = c := by
    dsimp [s, a₀]
    rw [Real.sqrt_sq_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · push Not at h
      rw [abs_of_neg h]
      ring
  have hPhase : ∀ x ∈ I, PhaseGradientODE s a₀ σ φ x := by
    intro x hx
    rw [phaseGradientODE_iff, hsc, eq_div_iff (hσ_pos x hx).ne', mul_comm]
    exact hc x hx
  have hσ_diff : DifferentiableOn ℝ σ I := hσ.differentiableOn (by decide)
  have hφ_diff : DifferentiableOn ℝ φ I := hφ.differentiableOn (by decide)
  have hσ'_diff : DifferentiableOn ℝ (deriv σ) I :=
    (hσ.deriv_of_isOpen hI (m := 1) le_rfl).differentiableOn (by decide)
  have hφ'_diff : DifferentiableOn ℝ (deriv φ) I :=
    (hφ.deriv_of_isOpen hI (m := 1) le_rfl).differentiableOn (by decide)
  set g : ℝ → ℝ := fun x ↦ (deriv σ x ^ 2 - densityPolyVal a₄ a₃ a₂ 0 a₀ (σ x)) / σ x
  have hg_diff : DifferentiableOn ℝ g I := by
    intro x hx
    have hnum : DifferentiableAt ℝ
        (fun y ↦ deriv σ y ^ 2 - densityPolyVal a₄ a₃ a₂ 0 a₀ (σ y)) x :=
      ((hσ'_diff.differentiableAt (hI.mem_nhds hx)).pow 2).sub
        ((hasDerivAt_densityPolyVal a₄ a₃ a₂ 0 a₀ (σ x)).differentiableAt.comp x
          (hσ_diff.differentiableAt (hI.mem_nhds hx)))
    exact (hnum.div (hσ_diff.differentiableAt (hI.mem_nhds hx))
      (hσ_pos x hx).ne').differentiableWithinAt
  have hg_deriv : ∀ x ∈ I, deriv g x = 0 := by
    intro x hx
    have hx_pos := hσ_pos x hx
    have hσ_ne : σ x ≠ 0 := hx_pos.ne'
    have hnlse := (stationaryNLSE_amplitudePhaseWave_iff hI hσ_pos hσ_diff hσ'_diff
      hφ_diff hφ'_diff hx).mp (hNLSE x hx)
    have hφ'_sq : 4 * σ x ^ 2 * deriv φ x ^ 2 = 4 * a₀ := by
      have h1 : deriv φ x = c / σ x := by
        rw [eq_div_iff hσ_ne, mul_comm]
        exact hc x hx
      rw [h1]
      dsimp [a₀]
      field_simp
    have h2σ : 2 * σ x * deriv (deriv σ) x - deriv σ x ^ 2 - 4 * a₀ =
        4 * a₄ * σ x ^ 4 + 8 * a₃ * σ x ^ 3 - 8 * a₂ * σ x ^ 2 := by
      linarith [hnlse.1, hφ'_sq]
    have hσ'_at : HasDerivAt (deriv σ) (deriv (deriv σ) x) x :=
      (hσ'_diff.differentiableAt (hI.mem_nhds hx)).hasDerivAt
    have hnum_has : HasDerivAt
        (fun y ↦ deriv σ y ^ 2 - densityPolyVal a₄ a₃ a₂ 0 a₀ (σ y))
        (2 * deriv σ x * deriv (deriv σ) x -
          densityPolyDerivVal a₄ a₃ a₂ 0 (σ x) * deriv σ x) x := by
      have h1 : HasDerivAt (fun y ↦ deriv σ y ^ 2)
          (2 * deriv σ x * deriv (deriv σ) x) x := by
        convert HasDerivAt.pow hσ'_at 2 using 1
        ring
      have h2 := (hasDerivAt_densityPolyVal a₄ a₃ a₂ 0 a₀ (σ x)).comp x
        (hσ_diff.differentiableAt (hI.mem_nhds hx)).hasDerivAt
      exact h1.sub h2
    have hg_has := hnum_has.div (hσ_diff.differentiableAt (hI.mem_nhds hx)).hasDerivAt hσ_ne
    change deriv ((fun y ↦ deriv σ y ^ 2 - densityPolyVal a₄ a₃ a₂ 0 a₀ (σ y)) / σ) x = 0
    rw [hg_has.deriv]
    have hpoly_rel :
        2 * σ x * deriv (deriv σ) x - σ x * densityPolyDerivVal a₄ a₃ a₂ 0 (σ x) -
          (deriv σ x ^ 2 - densityPolyVal a₄ a₃ a₂ 0 a₀ (σ x)) = 0 := by
      simp only [densityPolyDerivVal, densityPolyVal_apply]
      linarith [h2σ]
    field_simp
    linear_combination deriv σ x * hpoly_rel
  have hg_const : ∀ x ∈ I, g x = g x₀ := fun x hx ↦
    is_const_of_deriv_eq_zero_on_open_convex hI hIconv hg_diff hg_deriv hx hx₀
  refine ⟨-(g x₀ / 16), a₀, s, hs, ha₀, ?_, hPhase⟩
  intro x hx
  rw [densityODE_iff]
  have hgx : (deriv σ x ^ 2 - densityPolyVal a₄ a₃ a₂ 0 a₀ (σ x)) / σ x = g x₀ := hg_const x hx
  rw [div_eq_iff (hσ_pos x hx).ne'] at hgx
  simp only [densityPolyVal_apply] at hgx ⊢
  linarith

/-! ### 2. Degree reduction of the quartic density polynomial -/

/-- For the cubic NLSE (`a₄ = 0`), the density polynomial reduces to a cubic polynomial. -/
theorem densityPolyVal_cubic_of_a4_eq_zero (a₃ a₂ a₁ a₀ σ : ℝ) :
    densityPolyVal 0 a₃ a₂ a₁ a₀ σ =
      4 * a₃ * σ ^ 3 - 8 * a₂ * σ ^ 2 - 16 * a₁ * σ - 4 * a₀ := by
  simp only [densityPolyVal_apply]
  ring

/-- For the linear Schr\"odinger equation (`a₃ = a₄ = 0`), the density polynomial reduces to a
quadratic polynomial. -/
theorem densityPolyVal_quadratic_of_linear_schrodinger (a₂ a₁ a₀ σ : ℝ) :
    densityPolyVal 0 0 a₂ a₁ a₀ σ = -8 * a₂ * σ ^ 2 - 16 * a₁ * σ - 4 * a₀ := by
  simp only [densityPolyVal_apply]
  ring

/-! ### 3. Factored quartic and discriminant root-class trichotomy -/

/-- Evaluation of `densityPolyVal` when `densityPoly` factors over four roots
`σ₁, σ₂, σ₃, σ₄`. -/
theorem densityPolyVal_eq_factored {a₄ a₃ a₂ a₁ a₀ σ₁ σ₂ σ₃ σ₄ : ℝ}
    (h : densityPoly a₄ a₃ a₂ a₁ a₀ =
      Polynomial.C (4 / 3 * a₄) * (Polynomial.X - Polynomial.C σ₁) *
        (Polynomial.X - Polynomial.C σ₂) * (Polynomial.X - Polynomial.C σ₃) *
        (Polynomial.X - Polynomial.C σ₄)) (σ : ℝ) :
    densityPolyVal a₄ a₃ a₂ a₁ a₀ σ =
      4 / 3 * a₄ * (σ - σ₁) * (σ - σ₂) * (σ - σ₃) * (σ - σ₄) := by
  rw [← densityPoly_eval, h]
  simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]

/-- Agreement between the polynomial discriminant `Polynomial.quarticPolyDisc` of a factored
quartic and `quarticRootDiscriminant`. -/
theorem quarticRootDiscriminant_eq_quarticPolyDisc {𝕜 : Type*} [Field 𝕜]
    (a₄ σ₁ σ₂ σ₃ σ₄ : 𝕜) :
    (Polynomial.C a₄ * (Polynomial.X - Polynomial.C σ₁) * (Polynomial.X - Polynomial.C σ₂) *
      (Polynomial.X - Polynomial.C σ₃) * (Polynomial.X - Polynomial.C σ₄)).quarticPolyDisc =
      quarticRootDiscriminant a₄ σ₁ σ₂ σ₃ σ₄ := by
  rw [Polynomial.quarticPolyDisc_C_mul_prod_X_sub_C, quarticRootDiscriminant_apply]

/-- Root class `(0,0,0,4)`: four distinct real roots with `a₄ ≠ 0` yield a strictly positive
discriminant $\Delta > 0$. -/
theorem quarticRootDiscriminant_pos_of_four_distinct_real {a₄ σ₁ σ₂ σ₃ σ₄ : ℝ}
    (ha₄ : a₄ ≠ 0) (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h14 : σ₁ ≠ σ₄)
    (h23 : σ₂ ≠ σ₃) (h24 : σ₂ ≠ σ₄) (h34 : σ₃ ≠ σ₄) :
    0 < quarticRootDiscriminant a₄ σ₁ σ₂ σ₃ σ₄ := by
  rw [quarticRootDiscriminant_apply]
  have ha₄_pos : 0 < a₄ ^ 6 := by
    have : 0 < (a₄ ^ 3) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 3 ha₄)
    linarith [show a₄ ^ 6 = (a₄ ^ 3) ^ 2 by ring]
  have hprod_ne :
      (σ₁ - σ₂) * (σ₁ - σ₃) * (σ₁ - σ₄) * (σ₂ - σ₃) * (σ₂ - σ₄) * (σ₃ - σ₄) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h14))
      (sub_ne_zero.mpr h23)) (sub_ne_zero.mpr h24)) (sub_ne_zero.mpr h34)
  exact mul_pos ha₄_pos (sq_pos_of_ne_zero hprod_ne)

/-- Multiple-root class (including `(0,0,1,2)` and higher multiplicities): the discriminant
vanishes if and only if `a₄ = 0` or at least two roots coincide. -/
theorem quarticRootDiscriminant_eq_zero_iff {𝕜 : Type*} [Field 𝕜] (a₄ σ₁ σ₂ σ₃ σ₄ : 𝕜) :
    quarticRootDiscriminant a₄ σ₁ σ₂ σ₃ σ₄ = 0 ↔
      a₄ = 0 ∨ σ₁ = σ₂ ∨ σ₁ = σ₃ ∨ σ₁ = σ₄ ∨ σ₂ = σ₃ ∨ σ₂ = σ₄ ∨ σ₃ = σ₄ := by
  simp only [quarticRootDiscriminant_apply, mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, sub_eq_zero]
  tauto

/-- Root class `(0,0,0,2+2_ℂ)`: two distinct real roots `σ₁ ≠ σ₂` and a non-real complex
conjugate pair `z = u + i v`, `starRingEnd ℂ z` (`v ≠ 0`) with `a₄ ≠ 0` yield a real,
strictly negative discriminant $\Delta < 0$. -/
theorem quarticRootDiscriminant_conj_pair {a₄ σ₁ σ₂ u v : ℝ}
    (ha₄ : a₄ ≠ 0) (h12 : σ₁ ≠ σ₂) (hv : v ≠ 0) :
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    (quarticRootDiscriminant (a₄ : ℂ) (σ₁ : ℂ) (σ₂ : ℂ) z (starRingEnd ℂ z)).im = 0 ∧
      (quarticRootDiscriminant (a₄ : ℂ) (σ₁ : ℂ) (σ₂ : ℂ) z (starRingEnd ℂ z)).re < 0 := by
  intro z
  have h1 : ((σ₁ : ℂ) - z) * ((σ₁ : ℂ) - starRingEnd ℂ z) =
      (((σ₁ - u) ^ 2 + v ^ 2 : ℝ) : ℂ) := by
    dsimp [z]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination -(v : ℂ) ^ 2 * Complex.I_sq
  have h2 : ((σ₂ : ℂ) - z) * ((σ₂ : ℂ) - starRingEnd ℂ z) =
      (((σ₂ - u) ^ 2 + v ^ 2 : ℝ) : ℂ) := by
    dsimp [z]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination -(v : ℂ) ^ 2 * Complex.I_sq
  have h3 : z - starRingEnd ℂ z = (2 : ℂ) * (v : ℂ) * Complex.I := by
    dsimp [z]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hprod :
      ((σ₁ : ℂ) - (σ₂ : ℂ)) * ((σ₁ : ℂ) - z) * ((σ₁ : ℂ) - starRingEnd ℂ z) *
        ((σ₂ : ℂ) - z) * ((σ₂ : ℂ) - starRingEnd ℂ z) * (z - starRingEnd ℂ z) =
      ((σ₁ : ℂ) - (σ₂ : ℂ)) * (((σ₁ - u) ^ 2 + v ^ 2 : ℝ) : ℂ) *
        (((σ₂ - u) ^ 2 + v ^ 2 : ℝ) : ℂ) * ((2 : ℂ) * (v : ℂ) * Complex.I) := by
    calc ((σ₁ : ℂ) - (σ₂ : ℂ)) * ((σ₁ : ℂ) - z) * ((σ₁ : ℂ) - starRingEnd ℂ z) *
          ((σ₂ : ℂ) - z) * ((σ₂ : ℂ) - starRingEnd ℂ z) * (z - starRingEnd ℂ z)
        = ((σ₁ : ℂ) - (σ₂ : ℂ)) * (((σ₁ : ℂ) - z) * ((σ₁ : ℂ) - starRingEnd ℂ z)) *
            (((σ₂ : ℂ) - z) * ((σ₂ : ℂ) - starRingEnd ℂ z)) * (z - starRingEnd ℂ z) := by ring
      _ = ((σ₁ : ℂ) - (σ₂ : ℂ)) * (((σ₁ - u) ^ 2 + v ^ 2 : ℝ) : ℂ) *
            (((σ₂ - u) ^ 2 + v ^ 2 : ℝ) : ℂ) * ((2 : ℂ) * (v : ℂ) * Complex.I) := by
          rw [h1, h2, h3]
  have hval :
      quarticRootDiscriminant (a₄ : ℂ) (σ₁ : ℂ) (σ₂ : ℂ) z (starRingEnd ℂ z) =
        ((-4 * a₄ ^ 6 * v ^ 2 * (σ₁ - σ₂) ^ 2 *
          ((σ₁ - u) ^ 2 + v ^ 2) ^ 2 * ((σ₂ - u) ^ 2 + v ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [quarticRootDiscriminant_apply, hprod]
    push_cast
    linear_combination
      (a₄ : ℂ) ^ 6 * ((σ₁ : ℂ) - (σ₂ : ℂ)) ^ 2 *
        (((σ₁ : ℂ) - (u : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2 *
        (((σ₂ : ℂ) - (u : ℂ)) ^ 2 + (v : ℂ) ^ 2) ^ 2 * (4 * (v : ℂ) ^ 2) * Complex.I_sq
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have ha₄_pos : 0 < a₄ ^ 6 := by
    have : 0 < (a₄ ^ 3) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 3 ha₄)
    linarith [show a₄ ^ 6 = (a₄ ^ 3) ^ 2 by ring]
  have hv_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have h12_pos : 0 < (σ₁ - σ₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h12)
  have hq1_pos : 0 < (σ₁ - u) ^ 2 + v ^ 2 := by positivity
  have hq2_pos : 0 < (σ₂ - u) ^ 2 + v ^ 2 := by positivity
  have hpos :
      0 < 4 * a₄ ^ 6 * v ^ 2 * (σ₁ - σ₂) ^ 2 *
        ((σ₁ - u) ^ 2 + v ^ 2) ^ 2 * ((σ₂ - u) ^ 2 + v ^ 2) ^ 2 := by
    positivity
  linarith

/-! ### 4. Newtonian Hamiltonian correspondence and energy-level counterexample -/

/-- With potential $U(\sigma) = 2 a_0 - P(\sigma)/2$, the density ODE $(\sigma')^2 = P(\sigma)$
is equivalent to the Newtonian energy constraint $\mathcal{H}(\sigma', \sigma) = 2 a_0$. -/
theorem classicalHamiltonian_eq_two_mul_a0_iff (a₄ a₃ a₂ a₁ a₀ : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    classicalHamiltonian (nlsePotential a₄ a₃ a₂ a₁ a₀) (deriv σ x) (σ x) = 2 * a₀ ↔
      DensityODE a₄ a₃ a₂ a₁ a₀ σ x := by
  simp only [classicalHamiltonian_apply, nlsePotential_apply, densityODE_iff]
  constructor <;> intro h <;> linarith

/-- Constraining the Newtonian Hamiltonian $\mathcal{H}(v, q) = \frac{1}{2} v^2 + U(q)$ with
$U(q) = 2 a_0 - P(q)/2$ to the energy value $-4 a_0$ instead yields $v^2 = P(q) - 12 a_0$. -/
theorem classicalHamiltonian_eq_neg_four_a0_iff (a₄ a₃ a₂ a₁ a₀ v q : ℝ) :
    classicalHamiltonian (nlsePotential a₄ a₃ a₂ a₁ a₀) v q = -4 * a₀ ↔
      v ^ 2 = densityPolyVal a₄ a₃ a₂ a₁ a₀ q - 12 * a₀ := by
  simp only [classicalHamiltonian_apply, nlsePotential_apply]
  constructor <;> intro h <;> linarith

/-- Concrete counterexample showing that $\mathcal{H}(\sigma', \sigma) = -4 a_0$ with
$U(\sigma) = 2 a_0 - P(\sigma)/2$ does not recover $(\sigma')^2 = P(\sigma)$ when $a_0 \neq 0$:
for $a_4 = a_3 = a_2 = a_1 = 0$, $a_0 = -1$, and $\sigma(x) = 4 x$ at $x = 0$, we have
$\mathcal{H}(\sigma'(0), \sigma(0)) = 4 = -4 a_0$ while $(\sigma'(0))^2 = 16 \neq 4 = P(\sigma(0))$.
-/
theorem classicalHamiltonian_neg_four_a0_counterexample :
    let σ : ℝ → ℝ := fun x ↦ 4 * x
    classicalHamiltonian (nlsePotential 0 0 0 0 (-1)) (deriv σ 0) (σ 0) = -4 * (-1) ∧
      ¬ DensityODE 0 0 0 0 (-1) σ 0 := by
  intro σ
  have hderiv : deriv σ 0 = 4 := by
    have hd : HasDerivAt σ 4 0 := by
      simpa [σ] using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)
    exact hd.deriv
  simp [classicalHamiltonian_apply, nlsePotential_apply, densityODE_iff,
    densityPolyVal_apply, hderiv]
  norm_num

end Papers.arxiv_2306_17720
