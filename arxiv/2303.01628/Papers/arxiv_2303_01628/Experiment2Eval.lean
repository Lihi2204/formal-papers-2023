module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic
   Systems", arXiv:2303.01628 (v1), https://arxiv.org/abs/2303.01628. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01628.Experiment2

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Independence.Integration

/-!
# Experiment 2 Evaluation: Uniform Factorization, Initial Moments, and Covariance Eigenvalues

Companion evaluation module for Section 7.2 (`section/7exp/exp2.tex`, lines 27–33) of Weiqiao
Han, Ashkan Jasour, and Brian Williams, *Non-Gaussian Uncertainty Minimization Based Control of
Stochastic Nonlinear Robotic Systems* (`arXiv:2303.01628v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_01628.integral_exp2BasisTerm_uniform`: factorization of uniform tube
  basis expectations `𝔼[exp2BasisTerm ... (X, Y)]` into products of 1D uniform integrals.
- `Papers.arxiv_2303_01628.exp2_initNominal_moments`,
  `Papers.arxiv_2303_01628.exp2_initNominal_variance_reduction`: closed-form first and second
  moments and strict variance reduction at `(x*(0), y*(0)) = (0, 0)`.
- `Papers.arxiv_2303_01628.exp2CovMinEig`, `Papers.arxiv_2303_01628.exp2CovMaxEig`,
  `Papers.arxiv_2303_01628.exp2Cov_discriminant_nonneg`,
  `Papers.arxiv_2303_01628.exp2Cov_eigenvalues_spec`: exact `2 × 2` symmetric
  positive-semidefinite covariance eigenvalue, trace, and determinant relations.

## Source correspondence

- `section/7exp/exp2.tex:27-29`: `integral_exp2BasisTerm_uniform`, `exp2_initNominal_moments`,
  `exp2_initNominal_variance_reduction`.
- `section/7exp/exp2.tex:29, 31`: `exp2CovMinEig`, `exp2CovMaxEig`,
  `exp2Cov_discriminant_nonneg`, `exp2Cov_eigenvalues_spec`.

## Formalization Notes

None in Section 7.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_01628

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MeasureTheory NNReal ProbabilityTheory

/-! ### Uniform Product Factorization & Initial Nominal State Evaluation -/

/-- Under independent uniform state coordinates `X ~ Uniform(x* - ε, x* + ε)` and
`Y ~ Uniform(y* - ε, y* + ε)`, every basis expectation `𝔼[exp2BasisTerm ... (X, Y)]`
factorizes into a product of one-dimensional uniform polynomial–trigonometric expectations
(`section/7exp/exp2.tex:27-28`). -/
theorem integral_exp2BasisTerm_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {xStar yStar ε : ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure (xStar - ε) (xStar + ε)) P)
    (hY : HasLaw Y (TauCeti.Probability.uniformMeasure (yStar - ε) (yStar + ε)) P)
    (hind : IndepFun X Y P) (g₂₁ g₂₂ : ℝ) (p q r₁ r₂ s₁ s₂ : ℕ) :
    ∫ ω, exp2BasisTerm g₂₁ g₂₂ p q r₁ r₂ s₁ s₂ (WithLp.toLp 2 ![X ω, Y ω]) ∂P =
      (∫ x, x ^ p * Real.cos (g₂₁ * x) ^ r₁ * Real.sin (g₂₁ * x) ^ r₂
        ∂TauCeti.Probability.uniformMeasure (xStar - ε) (xStar + ε)) *
      (∫ y, y ^ q * Real.cos (g₂₂ * y) ^ s₁ * Real.sin (g₂₂ * y) ^ s₂
        ∂TauCeti.Probability.uniformMeasure (yStar - ε) (yStar + ε)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ p * Real.cos (g₂₁ * x) ^ r₁ * Real.sin (g₂₁ * x) ^ r₂
  let g : ℝ → ℝ := fun y ↦ y ^ q * Real.cos (g₂₂ * y) ^ s₁ * Real.sin (g₂₂ * y) ^ s₂
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hpt : ∀ ω, exp2BasisTerm g₂₁ g₂₂ p q r₁ r₂ s₁ s₂ (WithLp.toLp 2 ![X ω, Y ω]) =
      f (X ω) * g (Y ω) := by
    intro ω; simp only [exp2BasisTerm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, f, g]; ring
  rw [integral_congr_ae (ae_of_all _ hpt)]
  rw [hind.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable]
  have hfx := hX.integral_comp hf.aestronglyMeasurable
  have hgy := hY.integral_comp hg.aestronglyMeasurable
  simpa [Function.comp_def] using congrArg₂ (· * ·) hfx hgy

/-- Closed-form first and second moments of the 2D vehicle at the initial nominal state
`(x*(0), y*(0)) = (0, 0)`, `v* = 0, θ* = 0` under `X, Y ~ Uniform(-ε, ε)` and
`w_v, w_θ ~ N(0, v)` for velocity feedback `G = [[g₁₁, g₁₂], [0, 0]]`
(`section/7exp/exp2.tex:10-11, 28`). -/
theorem exp2_initNominal_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ΔT : ℝ) (v : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (g₁₁ g₁₂ : ℝ)
    {X Y wv wθ : Ω → ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure (-ε) ε) P)
    (hY : HasLaw Y (TauCeti.Probability.uniformMeasure (-ε) ε) P)
    (hwv : HasLaw wv (gaussianReal 0 v) P)
    (hwθ : HasLaw wθ (gaussianReal 0 v) P)
    (hind_pos : IndepFun (fun ω ↦ (WithLp.toLp 2 ![X ω, Y ω] : EuclideanSpace ℝ (Fin 2)))
      (fun ω ↦ (wv ω, wθ ω)) P)
    (hind_w : IndepFun wv wθ P)
    (hind_XY : IndepFun X Y P) :
    let next : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp2ClosedLoop ΔT (exp2GainMatrix g₁₁ g₁₂ 0 0) exp2InitNominal 0
        (WithLp.toLp 2 ![X ω, Y ω]) (WithLp.toLp 2 ![wv ω, wθ ω])
    (∫ ω, next ω 0 ∂P = 0) ∧
    (∫ ω, next ω 1 ∂P = 0) ∧
    (∫ ω, next ω 0 ^ 2 ∂P =
      (ε ^ 2 / 3) * (1 + 2 * ΔT * g₁₁ * Real.exp (-(v : ℝ) / 2) +
        ΔT ^ 2 * (g₁₁ ^ 2 + g₁₂ ^ 2) * ((1 + Real.exp (-2 * (v : ℝ))) / 2)) +
      ΔT ^ 2 * (v : ℝ) * ((1 + Real.exp (-2 * (v : ℝ))) / 2)) ∧
    (∫ ω, next ω 0 * next ω 1 ∂P =
      ΔT * Real.exp (-(v : ℝ) / 2) * g₁₂ * (ε ^ 2 / 3)) ∧
    (∫ ω, next ω 1 ^ 2 ∂P =
      (ε ^ 2 / 3) * (1 + ΔT ^ 2 * (g₁₁ ^ 2 + g₁₂ ^ 2) * ((1 - Real.exp (-2 * (v : ℝ))) / 2)) +
      ΔT ^ 2 * (v : ℝ) * ((1 - Real.exp (-2 * (v : ℝ))) / 2)) := by
  intro next
  have hU1 : ∀ {Z : Ω → ℝ}, HasLaw Z (TauCeti.Probability.uniformMeasure (-ε) ε) P →
      ∫ ω, Z ω ∂P = 0 := fun hZ ↦ by
    simpa [Function.comp_def] using (hZ.integral_comp continuous_id.aestronglyMeasurable).trans
      (by simpa using integral_pow_odd_uniformMeasure_symm hε 0)
  have hU2 : ∀ {Z : Ω → ℝ}, HasLaw Z (TauCeti.Probability.uniformMeasure (-ε) ε) P →
      ∫ ω, Z ω ^ 2 ∂P = ε ^ 2 / 3 := fun hZ ↦ by
    simpa [Function.comp_def] using (hZ.integral_comp (continuous_pow 2).aestronglyMeasurable).trans
      (integral_sq_uniformMeasure_symm hε)
  have hMemU : ∀ {Z : Ω → ℝ}, HasLaw Z (TauCeti.Probability.uniformMeasure (-ε) ε) P →
      MemLp Z 2 P := fun hZ ↦ by
    refine MemLp.of_bound hZ.aemeasurable.aestronglyMeasurable ε ?_
    filter_upwards [ae_of_ae_map hZ.aemeasurable
      (hZ.map_eq.symm ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)] with ω hω
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩
  have hX1 := hU1 hX; have hY1 := hU1 hY; have hX2 := hU2 hX; have hY2 := hU2 hY
  have hXY : ∫ ω, X ω * Y ω ∂P = 0 := by
    simpa [Function.comp_def, hX1, hY1] using hind_XY.integral_fun_comp_mul_comp hX.aemeasurable
      hY.aemeasurable continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable
  have hMemX := hMemU hX; have hMemY := hMemU hY
  have hIntX := hMemX.integrable one_le_two; have hIntY := hMemY.integrable one_le_two
  have hIntXX : Integrable (fun ω ↦ X ω ^ 2) P := by
    simpa using hMemX.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hIntYY : Integrable (fun ω ↦ Y ω ^ 2) P := by
    simpa using hMemY.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hIntXY : Integrable (fun ω ↦ X ω * Y ω) P := hMemX.integrable_mul hMemY
  let pos : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]
  have hpos_m : AEMeasurable pos P := by
    refine (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp_aemeasurable ?_
    rw [aemeasurable_pi_iff]
    intro i; fin_cases i <;> [exact hX.aemeasurable; exact hY.aemeasurable]
  have hIntQuad : ∀ a₁ a₂ a₃ a₄ : ℝ,
      ∫ ω, (a₁ * X ω ^ 2 + a₂ * (X ω * Y ω) + a₃ * Y ω ^ 2 + a₄) ∂P =
        a₁ * (ε ^ 2 / 3) + a₃ * (ε ^ 2 / 3) + a₄ := fun a₁ a₂ a₃ a₄ ↦ by
    have h1 := hIntXX.const_mul a₁; have h2 := hIntXY.const_mul a₂; have h3 := hIntYY.const_mul a₃
    rw [integral_add (f := fun ω ↦ a₁ * X ω ^ 2 + a₂ * (X ω * Y ω) + a₃ * Y ω ^ 2)
          (g := fun _ ↦ a₄) ((h1.add h2).add h3) (integrable_const a₄),
      integral_add (f := fun ω ↦ a₁ * X ω ^ 2 + a₂ * (X ω * Y ω))
          (g := fun ω ↦ a₃ * Y ω ^ 2) (h1.add h2) h3,
      integral_add (f := fun ω ↦ a₁ * X ω ^ 2) (g := fun ω ↦ a₂ * (X ω * Y ω)) h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hX2, hXY, hY2]; ring
  let G0 := exp2GainMatrix g₁₁ g₁₂ 0 0
  obtain ⟨he1, he2, he3, he4, he5⟩ := exp2_integral_noise_elim ΔT v G0 exp2InitNominal 0
    (by simpa [pos] using hMemX) (by simpa [pos] using hMemY)
    hpos_m hwv hwθ hind_pos hind_w
  have hpt_elim := fun ω ↦ exp2_noise_elim_pointwise ΔT v G0 exp2InitNominal 0 (pos ω)
  have hsimp : ∀ ω, G0 0 0 * (pos ω 0 - exp2InitNominal 0) +
        G0 0 1 * (pos ω 1 - exp2InitNominal 1) + (0 : EuclideanSpace ℝ (Fin 2)) 0 =
        g₁₁ * X ω + g₁₂ * Y ω ∧
      G0 1 0 * (pos ω 0 - exp2InitNominal 0) +
        G0 1 1 * (pos ω 1 - exp2InitNominal 1) + (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
    intro ω; dsimp only [G0, pos]
    simp only [exp2GainMatrix_zero_zero, exp2GainMatrix_zero_one, exp2GainMatrix_one_zero,
      exp2GainMatrix_one_one, exp2InitNominal_zero, exp2InitNominal_one, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_mul, add_zero, and_self]
  have hpos0 : ∀ ω, (pos ω).ofLp 0 = X ω := fun _ ↦ rfl
  have hpos1 : ∀ ω, (pos ω).ofLp 1 = Y ω := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he1, integral_congr_ae (g := fun ω ↦
        (1 + ΔT * Real.exp (-(v : ℝ) / 2) * g₁₁) * X ω +
          (ΔT * Real.exp (-(v : ℝ) / 2) * g₁₂) * Y ω) (ae_of_all _ fun ω ↦ by
        rw [(hpt_elim ω).1, (hsimp ω).1, (hsimp ω).2, Real.cos_zero, hpos0]; ring),
      integral_add (hIntX.const_mul _) (hIntY.const_mul _),
      integral_const_mul, integral_const_mul, hX1, hY1]; ring
  · rw [he2, integral_congr_ae (g := Y) (ae_of_all _ fun ω ↦ by
        rw [(hpt_elim ω).2.1, (hsimp ω).2, Real.sin_zero, hpos1]; ring)]; exact hY1
  · rw [he3]
    let c := (1 - Real.exp (-2 * (v : ℝ))) / 2 + Real.exp (-2 * (v : ℝ))
    have hc_eq : c = (1 + Real.exp (-2 * (v : ℝ))) / 2 := by dsimp only [c]; ring
    rw [integral_congr_ae (g := fun ω ↦
        (1 + 2 * ΔT * Real.exp (-(v : ℝ) / 2) * g₁₁ + ΔT ^ 2 * g₁₁ ^ 2 * c) * X ω ^ 2 +
          (2 * ΔT * Real.exp (-(v : ℝ) / 2) * g₁₂ + 2 * ΔT ^ 2 * g₁₁ * g₁₂ * c) * (X ω * Y ω) +
          (ΔT ^ 2 * g₁₂ ^ 2 * c) * Y ω ^ 2 + ΔT ^ 2 * (v : ℝ) * c) (ae_of_all _ fun ω ↦ by
        rw [(hpt_elim ω).2.2.1, (hsimp ω).1, (hsimp ω).2, Real.cos_zero, hpos0]
        dsimp only [c]; ring), hIntQuad, hc_eq]; ring
  · rw [he4, integral_congr_ae (g := fun ω ↦
        (1 + ΔT * Real.exp (-(v : ℝ) / 2) * g₁₁) * (X ω * Y ω) +
          (ΔT * Real.exp (-(v : ℝ) / 2) * g₁₂) * Y ω ^ 2) (ae_of_all _ fun ω ↦ by
        rw [(hpt_elim ω).2.2.2.1, (hsimp ω).1, (hsimp ω).2, Real.cos_zero, Real.sin_zero,
          hpos0, hpos1]; ring),
      integral_add (hIntXY.const_mul _) (hIntYY.const_mul _),
      integral_const_mul, integral_const_mul, hXY, hY2]; ring
  · rw [he5]
    let s := (1 - Real.exp (-2 * (v : ℝ))) / 2
    rw [integral_congr_ae (g := fun ω ↦
        (ΔT ^ 2 * g₁₁ ^ 2 * s) * X ω ^ 2 +
          (2 * ΔT ^ 2 * g₁₁ * g₁₂ * s) * (X ω * Y ω) +
          (1 + ΔT ^ 2 * g₁₂ ^ 2 * s) * Y ω ^ 2 + ΔT ^ 2 * (v : ℝ) * s) (ae_of_all _ fun ω ↦ by
        rw [(hpt_elim ω).2.2.2.2, (hsimp ω).1, (hsimp ω).2, Real.sin_zero, hpos1]
        dsimp only [s]; ring), hIntQuad]; ring

/-- Strict variance reduction in `x(1)` at `(x*(0), y*(0)) = (0, 0)` under deadbeat velocity
feedback `g₁₁ = -1 / ΔT = -10` vs open-loop `G = 0` (`section/7exp/exp2.tex:12, 28-29`). -/
theorem exp2_initNominal_variance_reduction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y wv wθ : Ω → ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure (-exp2TubeEps) exp2TubeEps) P)
    (hY : HasLaw Y (TauCeti.Probability.uniformMeasure (-exp2TubeEps) exp2TubeEps) P)
    (hwv : HasLaw wv (gaussianReal 0 exp2NoiseVar) P)
    (hwθ : HasLaw wθ (gaussianReal 0 exp2NoiseVar) P)
    (hind_pos : IndepFun (fun ω ↦ (WithLp.toLp 2 ![X ω, Y ω] : EuclideanSpace ℝ (Fin 2)))
      (fun ω ↦ (wv ω, wθ ω)) P)
    (hind_w : IndepFun wv wθ P)
    (hind_XY : IndepFun X Y P) :
    let nextClosed : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp2ClosedLoop exp2DeltaT (exp2GainMatrix (-10) 0 0 0) exp2InitNominal 0
        (WithLp.toLp 2 ![X ω, Y ω]) (WithLp.toLp 2 ![wv ω, wθ ω])
    let nextOpen : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp2ClosedLoop exp2DeltaT (exp2GainMatrix 0 0 0 0) exp2InitNominal 0
        (WithLp.toLp 2 ![X ω, Y ω]) (WithLp.toLp 2 ![wv ω, wθ ω])
    Var[fun ω ↦ nextClosed ω 0; P] < Var[fun ω ↦ nextOpen ω 0; P] := by
  intro nextClosed nextOpen
  have hε : 0 < exp2TubeEps := by rw [exp2TubeEps_def]; norm_num
  obtain ⟨hc1, _, hc3, _, _⟩ := exp2_initNominal_moments exp2DeltaT exp2NoiseVar hε (-10) 0
    hX hY hwv hwθ hind_pos hind_w hind_XY
  obtain ⟨ho1, _, ho3, _, _⟩ := exp2_initNominal_moments exp2DeltaT exp2NoiseVar hε 0 0
    hX hY hwv hwθ hind_pos hind_w hind_XY
  have hmeas : ∀ g₁₁ : ℝ, AEMeasurable (fun ω ↦
      exp2ClosedLoop exp2DeltaT (exp2GainMatrix g₁₁ 0 0 0) exp2InitNominal 0
        (WithLp.toLp 2 ![X ω, Y ω]) (WithLp.toLp 2 ![wv ω, wθ ω]) 0) P := fun g₁₁ ↦ by
    have := hX.aemeasurable; have := hY.aemeasurable
    have := hwv.aemeasurable; have := hwθ.aemeasurable
    simp only [exp2ClosedLoop_zero, Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop
  rw [ProbabilityTheory.variance_of_integral_eq_zero (hmeas (-10)) hc1,
    ProbabilityTheory.variance_of_integral_eq_zero (hmeas 0) ho1, hc3, ho3,
    exp2DeltaT_def, exp2NoiseVar_def, exp2TubeEps_def]
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hexp1 : (199 / 200 : ℝ) < Real.exp (-(1 / 200 : ℝ)) := by
    have h := Real.add_one_lt_exp (x := -(1 / 200 : ℝ)) (by norm_num); linarith
  have hexp2 : Real.exp (-(1 / 50 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  nlinarith

/-! ### 2×2 Symmetric Covariance Eigenvalue–Trace–Determinant Relations (`exp2.tex:29, 31`) -/

/-- Minimum eigenvalue `(tr C - √(tr C² - 4 det C)) / 2` of a 2×2 symmetric matrix. -/
def exp2CovMinEig (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (C.trace - Real.sqrt (C.trace ^ 2 - 4 * C.det)) / 2

theorem exp2CovMinEig_def (C : Matrix (Fin 2) (Fin 2) ℝ) :
    exp2CovMinEig C = (C.trace - Real.sqrt (C.trace ^ 2 - 4 * C.det)) / 2 := by rfl

/-- Maximum eigenvalue `(tr C + √(tr C² - 4 det C)) / 2` of a 2×2 symmetric matrix. -/
def exp2CovMaxEig (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (C.trace + Real.sqrt (C.trace ^ 2 - 4 * C.det)) / 2

theorem exp2CovMaxEig_def (C : Matrix (Fin 2) (Fin 2) ℝ) :
    exp2CovMaxEig C = (C.trace + Real.sqrt (C.trace ^ 2 - 4 * C.det)) / 2 := by rfl

/-- Nonnegativity of `tr(C)² - 4 det(C) = (C₀₀ - C₁₁)² + 4 C₀₁²` for symmetric `C`. -/
theorem exp2Cov_discriminant_nonneg {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) :
    0 ≤ C.trace ^ 2 - 4 * C.det := by
  have h01 : C 1 0 = C 0 1 := congrFun (congrFun hC 0) 1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, h01]
  have hid : (C 0 0 + C 1 1) ^ 2 - 4 * (C 0 0 * C 1 1 - C 0 1 * C 0 1) =
      (C 0 0 - C 1 1) ^ 2 + 4 * C 0 1 ^ 2 := by ring
  rw [hid]; positivity

/-- Exact eigenvalue–trace–determinant relations for any `2 × 2` symmetric positive-semidefinite
covariance matrix `C` (`section/7exp/exp2.tex:29, 31`). -/
theorem exp2Cov_eigenvalues_spec {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.PosSemidef) :
    exp2CovMinEig C + exp2CovMaxEig C = C.trace ∧
      exp2CovMinEig C * exp2CovMaxEig C = C.det ∧
      0 ≤ exp2CovMinEig C ∧
      exp2CovMinEig C ≤ exp2CovMaxEig C ∧
      (C - exp2CovMinEig C • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      (C - exp2CovMaxEig C • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      min (hC.1.eigenvalues 0) (hC.1.eigenvalues 1) = exp2CovMinEig C ∧
      max (hC.1.eigenvalues 0) (hC.1.eigenvalues 1) = exp2CovMaxEig C := by
  have hdisc := exp2Cov_discriminant_nonneg hC.1
  have hsq : Real.sqrt (C.trace ^ 2 - 4 * C.det) ^ 2 = C.trace ^ 2 - 4 * C.det := Real.sq_sqrt hdisc
  have htr_nonneg := hC.trace_nonneg; have hdet_nonneg := hC.det_nonneg
  have hsqrt_nonneg : 0 ≤ Real.sqrt (C.trace ^ 2 - 4 * C.det) := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt (C.trace ^ 2 - 4 * C.det) ≤ C.trace := by nlinarith [sq_nonneg C.trace]
  have hsum : exp2CovMinEig C + exp2CovMaxEig C = C.trace := by
    rw [exp2CovMinEig_def, exp2CovMaxEig_def]; ring
  have hprod : exp2CovMinEig C * exp2CovMaxEig C = C.det := by
    rw [exp2CovMinEig_def, exp2CovMaxEig_def]
    linarith [show ((C.trace - Real.sqrt (C.trace ^ 2 - 4 * C.det)) / 2) *
      ((C.trace + Real.sqrt (C.trace ^ 2 - 4 * C.det)) / 2) =
      (C.trace ^ 2 - Real.sqrt (C.trace ^ 2 - 4 * C.det) ^ 2) / 4 by ring]
  have hmin_nonneg : 0 ≤ exp2CovMinEig C := by rw [exp2CovMinEig_def]; linarith
  have hmin_le_max : exp2CovMinEig C ≤ exp2CovMaxEig C := by
    rw [exp2CovMinEig_def, exp2CovMaxEig_def]; linarith
  have hdet_root : ∀ lam : ℝ, lam ^ 2 - C.trace * lam + C.det = 0 →
      (C - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    intro lam hlam; rw [Matrix.det_fin_two]; rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hlam
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]
    linarith
  have htr_eigs : hC.1.eigenvalues 0 + hC.1.eigenvalues 1 = C.trace := by
    have htr := hC.1.trace_eq_sum_eigenvalues; rw [Fin.sum_univ_two] at htr; simpa using htr.symm
  have hdet_eigs : hC.1.eigenvalues 0 * hC.1.eigenvalues 1 = C.det := by
    have hdet := hC.1.det_eq_prod_eigenvalues; rw [Fin.prod_univ_two] at hdet; simpa using hdet.symm
  let lo := min (hC.1.eigenvalues 0) (hC.1.eigenvalues 1)
  let hi := max (hC.1.eigenvalues 0) (hC.1.eigenvalues 1)
  have hlo_add_hi : lo + hi = C.trace := by rw [min_add_max]; exact htr_eigs
  have hlo_mul_hi : lo * hi = C.det := by
    rcases le_total (hC.1.eigenvalues 0) (hC.1.eigenvalues 1) with hle | hle <;>
      simp only [lo, hi, min_eq_left, max_eq_right, min_eq_right, max_eq_left, hle] <;>
      linarith [mul_comm (hC.1.eigenvalues 1) (hC.1.eigenvalues 0)]
  have hdiff : hi - lo = Real.sqrt (C.trace ^ 2 - 4 * C.det) := by
    have hle : lo ≤ hi := min_le_max
    rw [← show (hi - lo) ^ 2 = C.trace ^ 2 - 4 * C.det by nlinarith, Real.sqrt_sq (by linarith)]
  exact ⟨hsum, hprod, hmin_nonneg, hmin_le_max,
    hdet_root _ (by nlinarith), hdet_root _ (by nlinarith),
    by rw [exp2CovMinEig_def]; linarith, by rw [exp2CovMaxEig_def]; linarith⟩

end Papers.arxiv_2303_01628
