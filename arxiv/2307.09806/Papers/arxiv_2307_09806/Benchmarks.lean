module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Rezaee, Ludovic Renson, "Noninvasive
   Adaptive Control of a Class of Nonlinear Systems With Unknown Parameters", arXiv:2307.09806,
   https://arxiv.org/abs/2307.09806, DOI: https://doi.org/10.1137/23m1587774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09806.Saturation

/-!
# Section 5 Simulation Benchmarks: Duffing Oscillator, Cross-Beam, and Cantilever Beam

This module formalizes the three nonlinear mechanical benchmark systems from Section 5 of
Rezaee–Renson (arXiv:2307.09806):

1. **Forced bi-stable Duffing oscillator**: scalar `p = 1`, `m = 3`
   regressor `Papers.arxiv_2307_09806.duffingRegressor`, true parameter vector
   `Papers.arxiv_2307_09806.duffingTheta`, exact matching
   with Eq. `\eqref{Ex1Sys}`, local Lipschitz regularity, and an explicit positive real eigenvalue
   witnessing linear instability of the origin.
2. **Cross-beam structure with 1:1 modal interaction**: `p = 2`, `m = 18`
   polynomial regressor `Papers.arxiv_2307_09806.crossBeamRegressor` built from
   `Papers.arxiv_2307_09806.crossBeamMonomial`, parameterized
   and benchmark parameter vectors `Papers.arxiv_2307_09806.crossBeamParamVec` and
   `Papers.arxiv_2307_09806.crossBeamTheta`, exact matching
   with `-Ξ ẋ - Λ x - N(x)`, and local Lipschitz regularity.
3. **Cantilever beam with tip spring mechanism**: `p = 2`, `m = 6` regressor
   `Papers.arxiv_2307_09806.cantileverRegressor` with mode shape matrix
   `Papers.arxiv_2307_09806.cantileverPhi`, invertible 2×2 input
   gain matrix `Papers.arxiv_2307_09806.cantileverInputMatrix`, tip force nonlinearity
   `Papers.arxiv_2307_09806.cantileverTipForce`,
   parameter vectors `Papers.arxiv_2307_09806.cantileverParamVec` and
   `Papers.arxiv_2307_09806.cantileverTheta`, norm approximation
   `|‖cantileverTheta‖ - 55780| ≤ 5`, exact matching with Eq. `\eqref{Swansea}`, and global/local
   Lipschitz regularity via elementary algebraic bounds.

## Main declarations

* `Papers.arxiv_2307_09806.duffingRegressor`, `Papers.arxiv_2307_09806.duffingRegressor_def`,
  `Papers.arxiv_2307_09806.duffingRegressor_apply`,
  `Papers.arxiv_2307_09806.duffingTheta`, `Papers.arxiv_2307_09806.duffingTheta_def`,
  `Papers.arxiv_2307_09806.duffingTheta_apply`, `Papers.arxiv_2307_09806.duffingRhs_eq`,
  `Papers.arxiv_2307_09806.locallyLipschitz_duffingRegressor`,
  `Papers.arxiv_2307_09806.duffing_origin_unstable_eigenvalue`.
* `Papers.arxiv_2307_09806.crossBeamMonomial`, `Papers.arxiv_2307_09806.crossBeamMonomial_def`,
  `Papers.arxiv_2307_09806.crossBeamMonomial_apply`,
  `Papers.arxiv_2307_09806.crossBeamRegressor`,
  `Papers.arxiv_2307_09806.crossBeamRegressor_def`,
  `Papers.arxiv_2307_09806.crossBeamRegressor_apply`,
  `Papers.arxiv_2307_09806.crossBeamParamVec`, `Papers.arxiv_2307_09806.crossBeamParamVec_def`,
  `Papers.arxiv_2307_09806.crossBeamParamVec_apply`,
  `Papers.arxiv_2307_09806.crossBeamTheta`, `Papers.arxiv_2307_09806.crossBeamTheta_def`,
  `Papers.arxiv_2307_09806.crossBeamRhs_eq`,
  `Papers.arxiv_2307_09806.locallyLipschitz_crossBeamRegressor`.
* `Papers.arxiv_2307_09806.cantileverPhi`, `Papers.arxiv_2307_09806.cantileverPhi_def`,
  `Papers.arxiv_2307_09806.cantileverPhi_apply`,
  `Papers.arxiv_2307_09806.cantileverA`, `Papers.arxiv_2307_09806.cantileverA_def`,
  `Papers.arxiv_2307_09806.cantileverInputMatrix`,
  `Papers.arxiv_2307_09806.cantileverInputMatrix_def`,
  `Papers.arxiv_2307_09806.cantileverInputMatrix_apply`,
  `Papers.arxiv_2307_09806.cantileverInputMatrix_det_ne_zero`,
  `Papers.arxiv_2307_09806.cantileverInputMatrix_isUnit`,
  `Papers.arxiv_2307_09806.cantileverTipForce`,
  `Papers.arxiv_2307_09806.cantileverTipForce_def`,
  `Papers.arxiv_2307_09806.cantileverRegressor`,
  `Papers.arxiv_2307_09806.cantileverRegressor_def`,
  `Papers.arxiv_2307_09806.cantileverRegressor_apply`,
  `Papers.arxiv_2307_09806.cantileverParamVec`,
  `Papers.arxiv_2307_09806.cantileverParamVec_def`,
  `Papers.arxiv_2307_09806.cantileverParamVec_apply`,
  `Papers.arxiv_2307_09806.cantileverTheta`, `Papers.arxiv_2307_09806.cantileverTheta_def`,
  `Papers.arxiv_2307_09806.cantileverRhs_eq`,
  `Papers.arxiv_2307_09806.cantileverTheta_norm_sq_approx`,
  `Papers.arxiv_2307_09806.lipschitzWith_cantileverTipForce`,
  `Papers.arxiv_2307_09806.locallyLipschitz_cantileverRegressor`.

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Section 5.1 (`\label{Ex1Sys}`, lines 526–564): Duffing oscillator declarations.
- Section 5.2 (`\label{Sec:CBS}`, lines 570–613): Cross-beam structure declarations.
- Section 5.3 (`\label{Swansea}`, lines 664–737): Cantilever beam declarations.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_09806

/-! ### 0. Local Lipschitz Helpers -/

section Helpers

private lemma locallyLipschitz_coord {ι : Type*} [Fintype ι] (idx : ι) :
    LocallyLipschitz (fun ξ : EuclideanSpace ℝ ι ↦ ξ idx) := by
  refine (LipschitzWith.mk_one fun u v ↦ ?_).locallyLipschitz
  simpa only [Real.dist_eq, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (u - v) idx

private lemma locallyLipschitz_const_mul_real {E : Type*} [PseudoEMetricSpace E]
    (c : ℝ) {f : E → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x ↦ c * f x) := by
  intro x
  obtain ⟨K, t, ht, hK⟩ := hf x
  let cNN : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  refine ⟨cNN * K, t, ht, fun u hu v hv ↦ ?_⟩
  have hc : ENNReal.ofReal |c| = (cNN : ENNReal) := by
    change ENNReal.ofReal (cNN : ℝ) = (cNN : ENNReal)
    exact ENNReal.ofReal_coe_nnreal
  calc edist (c * f u) (c * f v)
    _ = ENNReal.ofReal |c * f u - c * f v| := by simp [edist_dist, Real.dist_eq]
    _ = ENNReal.ofReal (|c| * |f u - f v|) := by rw [← mul_sub, abs_mul]
    _ = ENNReal.ofReal |c| * ENNReal.ofReal |f u - f v| :=
        ENNReal.ofReal_mul (abs_nonneg c)
    _ = (cNN : ENNReal) * edist (f u) (f v) := by
        simp [hc, edist_dist, Real.dist_eq]
    _ ≤ (cNN : ENNReal) * (K * edist u v) := by
        have h := hK hu hv
        gcongr
    _ = ((cNN * K : ℝ≥0) : ENNReal) * edist u v := by
        rw [ENNReal.coe_mul, mul_assoc]

private lemma locallyLipschitz_mul_real {E : Type*} [PseudoEMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) := by
  intro x
  obtain ⟨Kf, tf, htf, hKf⟩ := hf x
  obtain ⟨Kg, tg, htg, hKg⟩ := hg x
  have hbf : f ⁻¹' Metric.ball (f x) 1 ∈ 𝓝 x :=
    hf.continuous.continuousAt (Metric.ball_mem_nhds (f x) one_pos)
  have hbg : g ⁻¹' Metric.ball (g x) 1 ∈ 𝓝 x :=
    hg.continuous.continuousAt (Metric.ball_mem_nhds (g x) one_pos)
  let cgNN : ℝ≥0 := ⟨|g x| + 1, by positivity⟩
  let cfNN : ℝ≥0 := ⟨|f x| + 1, by positivity⟩
  let s := tf ∩ tg ∩ (f ⁻¹' Metric.ball (f x) 1) ∩ (g ⁻¹' Metric.ball (g x) 1)
  refine ⟨cgNN * Kf + cfNN * Kg, s,
    inter_mem (inter_mem (inter_mem htf htg) hbf) hbg, fun u hu v hv ↦ ?_⟩
  have hgu : |g u| ≤ |g x| + 1 := by
    have h1 : |g u - g x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu.2
    linarith [abs_sub_abs_le_abs_sub (g u) (g x)]
  have hfv : |f v| ≤ |f x| + 1 := by
    have h1 : |f v - f x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv.1.2
    linarith [abs_sub_abs_le_abs_sub (f v) (f x)]
  have hmul : |f u * g u - f v * g v| ≤
      (|g x| + 1) * |f u - f v| + (|f x| + 1) * |g u - g v| := by
    have heq : f u * g u - f v * g v = (f u - f v) * g u + f v * (g u - g v) := by ring
    rw [heq]
    calc |(f u - f v) * g u + f v * (g u - g v)|
      _ ≤ |(f u - f v) * g u| + |f v * (g u - g v)| := abs_add_le _ _
      _ = |f u - f v| * |g u| + |f v| * |g u - g v| := by simp_rw [abs_mul]
      _ ≤ |f u - f v| * (|g x| + 1) + (|f x| + 1) * |g u - g v| := by gcongr
      _ = (|g x| + 1) * |f u - f v| + (|f x| + 1) * |g u - g v| := by ring
  have hcg : ENNReal.ofReal (|g x| + 1) = (cgNN : ENNReal) := by
    change ENNReal.ofReal (cgNN : ℝ) = (cgNN : ENNReal)
    exact ENNReal.ofReal_coe_nnreal
  have hcf : ENNReal.ofReal (|f x| + 1) = (cfNN : ENNReal) := by
    change ENNReal.ofReal (cfNN : ℝ) = (cfNN : ENNReal)
    exact ENNReal.ofReal_coe_nnreal
  calc edist (f u * g u) (f v * g v)
    _ = ENNReal.ofReal |f u * g u - f v * g v| := by simp [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal ((|g x| + 1) * |f u - f v| + (|f x| + 1) * |g u - g v|) :=
        ENNReal.ofReal_le_ofReal hmul
    _ = ENNReal.ofReal (|g x| + 1) * ENNReal.ofReal |f u - f v| +
          ENNReal.ofReal (|f x| + 1) * ENNReal.ofReal |g u - g v| := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ = (cgNN : ENNReal) * edist (f u) (f v) + (cfNN : ENNReal) * edist (g u) (g v) := by
        simp [hcg, hcf, edist_dist, Real.dist_eq]
    _ ≤ (cgNN : ENNReal) * (Kf * edist u v) + (cfNN : ENNReal) * (Kg * edist u v) := by
        have hu' : edist (f u) (f v) ≤ (Kf : ENNReal) * edist u v := hKf hu.1.1.1 hv.1.1.1
        have hv' : edist (g u) (g v) ≤ (Kg : ENNReal) * edist u v := hKg hu.1.1.2 hv.1.1.2
        gcongr
    _ = ((cgNN * Kf + cfNN * Kg : ℝ≥0) : ENNReal) * edist u v := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, add_mul, mul_assoc, mul_assoc]

private lemma locallyLipschitz_pow_real {E : Type*} [PseudoEMetricSpace E]
    {f : E → ℝ} (hf : LocallyLipschitz f) : ∀ n : ℕ, LocallyLipschitz (fun x ↦ f x ^ n)
  | 0 => by simpa only [pow_zero] using LocallyLipschitz.const (1 : ℝ)
  | n + 1 => by
      simpa only [pow_succ] using
        locallyLipschitz_mul_real (locallyLipschitz_pow_real hf n) hf

end Helpers

/-! ### 1. Duffing Oscillator -/

section Duffing

/-- Regressor matrix `F(ξ) ∈ ℝ^{1×3}` for the forced bi-stable Duffing oscillator
`\eqref{Ex1Sys}`, with row `0` equal to `[ξ (0, 0), ξ (1, 0), (ξ (1, 0)) ^ 3]`. -/
noncomputable def duffingRegressor (ξ : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ ![ξ (0, 0), ξ (1, 0), (ξ (1, 0)) ^ 3] j

/-- Definitional unfolding of `Papers.arxiv_2307_09806.duffingRegressor`. -/
theorem duffingRegressor_def (ξ : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    duffingRegressor ξ =
      Matrix.of fun _ j ↦ ![ξ (0, 0), ξ (1, 0), (ξ (1, 0)) ^ 3] j := rfl

/-- Entrywise evaluation of `Papers.arxiv_2307_09806.duffingRegressor`. -/
@[simp, grind =]
theorem duffingRegressor_apply (ξ : EuclideanSpace ℝ (Fin 2 × Fin 1)) (i : Fin 1) (j : Fin 3) :
    duffingRegressor ξ i j = ![ξ (0, 0), ξ (1, 0), (ξ (1, 0)) ^ 3] j := rfl

/-- Benchmark parameter vector `θ = [-0.1, 4, -2]ᵀ` for the Duffing oscillator
`\eqref{Ex1Sys}`. -/
noncomputable def duffingTheta : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(-0.1 : ℝ), 4, -2]

/-- Definitional unfolding of `Papers.arxiv_2307_09806.duffingTheta`. -/
theorem duffingTheta_def :
    duffingTheta = WithLp.toLp 2 ![(-0.1 : ℝ), 4, -2] := rfl

/-- Coordinate evaluation of `Papers.arxiv_2307_09806.duffingTheta`. -/
@[simp, grind =]
theorem duffingTheta_apply (j : Fin 3) :
    duffingTheta j = ![(-0.1 : ℝ), 4, -2] j := rfl

/-- Exact match between `duffingRegressor ξ *ᵥ duffingTheta` and the Duffing oscillator
right-hand side `θ₁ ẋ + θ₂ x + θ₃ x³` of Eq. `\eqref{Ex1Sys}`. -/
theorem duffingRhs_eq (ξ : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    (WithLp.toLp 2 (duffingRegressor ξ *ᵥ duffingTheta.ofLp) : EuclideanSpace ℝ (Fin 1)) 0 =
      (-0.1 : ℝ) * ξ (0, 0) + 4 * ξ (1, 0) + (-2) * (ξ (1, 0)) ^ 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, duffingRegressor_apply,
    duffingTheta_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `Papers.arxiv_2307_09806.duffingRegressor` is locally Lipschitz in the `L2Operator` norm. -/
theorem locallyLipschitz_duffingRegressor : LocallyLipschitz duffingRegressor := by
  refine locallyLipschitz_matrix_of_entries fun i j ↦ ?_
  fin_cases i
  fin_cases j <;> simp only [duffingRegressor_apply, Fin.zero_eta, Fin.isValue,
    Matrix.cons_val_zero]
  · exact locallyLipschitz_coord (0, (0 : Fin 1))
  · exact locallyLipschitz_coord (1, (0 : Fin 1))
  · exact locallyLipschitz_pow_real (locallyLipschitz_coord (1, (0 : Fin 1))) 3

/-- The linearization of the uncontrolled Duffing oscillator `\eqref{Ex1Sys}` at the origin has a
strictly positive real eigenvalue `λ > 0` satisfying `λ² + 0.1 λ - 4 = 0`. -/
theorem duffing_origin_unstable_eigenvalue :
    ∃ lam : ℝ, 0 < lam ∧ lam ^ 2 + 0.1 * lam - 4 = 0 := by
  refine ⟨(-0.1 + Real.sqrt 16.01) / 2, ?_, ?_⟩
  · have hsqrt : (0.1 : ℝ) < Real.sqrt 16.01 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · have hsq : Real.sqrt 16.01 ^ 2 = 16.01 := Real.sq_sqrt (by norm_num)
    nlinarith

end Duffing

/-! ### 2. Cross-Beam Structure -/

section CrossBeam

/-- Monomial basis term `r : Fin 9` for the cross-beam modal model `\eqref{Sec:CBS}`, encoding
`[v, x₁, x₁², x₁ x₂, x₂², x₁³, x₁ x₂², x₁² x₂, x₂³]`. -/
noncomputable def crossBeamMonomial (r : Fin 9) (v x1 x2 : ℝ) : ℝ :=
  ![v, x1, x1 ^ 2, x1 * x2, x2 ^ 2, x1 ^ 3, x1 * x2 ^ 2, x1 ^ 2 * x2, x2 ^ 3] r

/-- Definitional unfolding of `Papers.arxiv_2307_09806.crossBeamMonomial`. -/
theorem crossBeamMonomial_def (r : Fin 9) (v x1 x2 : ℝ) :
    crossBeamMonomial r v x1 x2 =
      ![v, x1, x1 ^ 2, x1 * x2, x2 ^ 2, x1 ^ 3, x1 * x2 ^ 2, x1 ^ 2 * x2, x2 ^ 3] r := rfl

/-- Evaluation of `Papers.arxiv_2307_09806.crossBeamMonomial`. -/
@[simp, grind =]
theorem crossBeamMonomial_apply (r : Fin 9) (v x1 x2 : ℝ) :
    crossBeamMonomial r v x1 x2 =
      ![v, x1, x1 ^ 2, x1 * x2, x2 ^ 2, x1 ^ 3, x1 * x2 ^ 2, x1 ^ 2 * x2, x2 ^ 3] r := rfl

/-- Regressor matrix `F(ξ) ∈ ℝ^{2×18}` for the cross-beam structure `\eqref{Sec:CBS}`.
Row `0` places `[ẋ₁, x₁, x₁², x₁ x₂, x₂², x₁³, x₁ x₂², x₁² x₂, x₂³]` in columns `0..8` and
row `1` places `[ẋ₂, x₂, x₁², x₁ x₂, x₂², x₁³, x₁ x₂², x₁² x₂, x₂³]` in columns `9..17` (with
`0` off-diagonal). -/
noncomputable def crossBeamRegressor (ξ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    Matrix (Fin 2) (Fin 18) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if h : j.1 < 9 then
        crossBeamMonomial ⟨j.1, h⟩ (ξ (0, 0)) (ξ (1, 0)) (ξ (1, 1))
      else 0
    else
      if h : 9 ≤ j.1 then
        if j.1 = 10 then ξ (1, 1)
        else crossBeamMonomial ⟨j.1 - 9, by omega⟩ (ξ (0, 1)) (ξ (1, 0)) (ξ (1, 1))
      else 0

/-- Definitional unfolding of `Papers.arxiv_2307_09806.crossBeamRegressor`. -/
theorem crossBeamRegressor_def (ξ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    crossBeamRegressor ξ =
      Matrix.of fun i j ↦
        if i = 0 then
          if h : j.1 < 9 then
            crossBeamMonomial ⟨j.1, h⟩ (ξ (0, 0)) (ξ (1, 0)) (ξ (1, 1))
          else 0
        else
          if h : 9 ≤ j.1 then
            if j.1 = 10 then ξ (1, 1)
            else crossBeamMonomial ⟨j.1 - 9, by omega⟩ (ξ (0, 1)) (ξ (1, 0)) (ξ (1, 1))
          else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2307_09806.crossBeamRegressor`. -/
@[simp, grind =]
theorem crossBeamRegressor_apply (ξ : EuclideanSpace ℝ (Fin 2 × Fin 2))
    (i : Fin 2) (j : Fin 18) :
    crossBeamRegressor ξ i j =
      if i = 0 then
        if h : j.1 < 9 then
          crossBeamMonomial ⟨j.1, h⟩ (ξ (0, 0)) (ξ (1, 0)) (ξ (1, 1))
        else 0
      else
        if h : 9 ≤ j.1 then
          if j.1 = 10 then ξ (1, 1)
          else crossBeamMonomial ⟨j.1 - 9, by omega⟩ (ξ (0, 1)) (ξ (1, 0)) (ξ (1, 1))
        else 0 := rfl

/-- Parameterized unknown vector `θ ∈ ℝ^{18}` for the cross-beam structure `\eqref{Sec:CBS}`
in terms of damping ratios `ζ₁, ζ₂`, natural frequencies `ω₁, ω₂`, and nonlinear coefficients
`γ₁, γ₂ : Fin 10 → ℝ` (`γ_{1,k}..γ_{10,k}` for mode `k ∈ {1, 2}`). -/
noncomputable def crossBeamParamVec (ζ₁ ζ₂ ω₁ ω₂ : ℝ) (γ₁ γ₂ : Fin 10 → ℝ) :
    EuclideanSpace ℝ (Fin 18) :=
  WithLp.toLp 2
    ![-2 * ζ₁ * ω₁, -ω₁ ^ 2, -(1 / 2 * γ₁ 0), -(1 / 2 * (γ₁ 1 + γ₁ 2)), -(1 / 2 * γ₁ 3),
      -(1 / 3 * γ₁ 4), -(1 / 3 * (γ₁ 5 + γ₁ 6)), -(1 / 3 * (γ₁ 7 + γ₁ 8)), -(1 / 3 * γ₁ 9),
      -2 * ζ₂ * ω₂, -ω₂ ^ 2, -(1 / 2 * γ₂ 0), -(1 / 2 * (γ₂ 1 + γ₂ 2)), -(1 / 2 * γ₂ 3),
      -(1 / 3 * γ₂ 4), -(1 / 3 * (γ₂ 5 + γ₂ 6)), -(1 / 3 * (γ₂ 7 + γ₂ 8)), -(1 / 3 * γ₂ 9)]

/-- Definitional unfolding of `Papers.arxiv_2307_09806.crossBeamParamVec`. -/
theorem crossBeamParamVec_def (ζ₁ ζ₂ ω₁ ω₂ : ℝ) (γ₁ γ₂ : Fin 10 → ℝ) :
    crossBeamParamVec ζ₁ ζ₂ ω₁ ω₂ γ₁ γ₂ =
      WithLp.toLp 2
        ![-2 * ζ₁ * ω₁, -ω₁ ^ 2, -(1 / 2 * γ₁ 0), -(1 / 2 * (γ₁ 1 + γ₁ 2)), -(1 / 2 * γ₁ 3),
          -(1 / 3 * γ₁ 4), -(1 / 3 * (γ₁ 5 + γ₁ 6)), -(1 / 3 * (γ₁ 7 + γ₁ 8)), -(1 / 3 * γ₁ 9),
          -2 * ζ₂ * ω₂, -ω₂ ^ 2, -(1 / 2 * γ₂ 0), -(1 / 2 * (γ₂ 1 + γ₂ 2)), -(1 / 2 * γ₂ 3),
          -(1 / 3 * γ₂ 4), -(1 / 3 * (γ₂ 5 + γ₂ 6)), -(1 / 3 * (γ₂ 7 + γ₂ 8)),
          -(1 / 3 * γ₂ 9)] := rfl

/-- Coordinate evaluation of `Papers.arxiv_2307_09806.crossBeamParamVec`. -/
@[simp, grind =]
theorem crossBeamParamVec_apply (ζ₁ ζ₂ ω₁ ω₂ : ℝ) (γ₁ γ₂ : Fin 10 → ℝ) (j : Fin 18) :
    crossBeamParamVec ζ₁ ζ₂ ω₁ ω₂ γ₁ γ₂ j =
      ![-2 * ζ₁ * ω₁, -ω₁ ^ 2, -(1 / 2 * γ₁ 0), -(1 / 2 * (γ₁ 1 + γ₁ 2)), -(1 / 2 * γ₁ 3),
        -(1 / 3 * γ₁ 4), -(1 / 3 * (γ₁ 5 + γ₁ 6)), -(1 / 3 * (γ₁ 7 + γ₁ 8)), -(1 / 3 * γ₁ 9),
        -2 * ζ₂ * ω₂, -ω₂ ^ 2, -(1 / 2 * γ₂ 0), -(1 / 2 * (γ₂ 1 + γ₂ 2)), -(1 / 2 * γ₂ 3),
        -(1 / 3 * γ₂ 4), -(1 / 3 * (γ₂ 5 + γ₂ 6)), -(1 / 3 * (γ₂ 7 + γ₂ 8)),
        -(1 / 3 * γ₂ 9)] j := rfl

/-- Benchmark parameter vector `θ ∈ ℝ^{18}` for the cross-beam structure `\eqref{Sec:CBS}` at the
numerical values specified in Section 5.2. -/
noncomputable def crossBeamTheta : EuclideanSpace ℝ (Fin 18) :=
  crossBeamParamVec 0.0076 0.0026 101.6 104.6
    ![113.321, -104.755, -104.755, -29.740, 3.836 * 10 ^ 8,
      2.451 * 10 ^ 7, 4.902 * 10 ^ 7, 1.929 * 10 ^ 8, 9.644 * 10 ^ 7, 6.104 * 10 ^ 6]
    ![-104.755, -29.740, -29.740, 85.367, 9.644 * 10 ^ 7,
      6.104 * 10 ^ 6, 1.221 * 10 ^ 7, 4.902 * 10 ^ 7, 2.451 * 10 ^ 7, 2.351 * 10 ^ 6]

/-- Definitional unfolding of `Papers.arxiv_2307_09806.crossBeamTheta`. -/
theorem crossBeamTheta_def :
    crossBeamTheta =
      crossBeamParamVec 0.0076 0.0026 101.6 104.6
        ![113.321, -104.755, -104.755, -29.740, 3.836 * 10 ^ 8,
          2.451 * 10 ^ 7, 4.902 * 10 ^ 7, 1.929 * 10 ^ 8, 9.644 * 10 ^ 7, 6.104 * 10 ^ 6]
        ![-104.755, -29.740, -29.740, 85.367, 9.644 * 10 ^ 7,
          6.104 * 10 ^ 6, 1.221 * 10 ^ 7, 4.902 * 10 ^ 7, 2.451 * 10 ^ 7, 2.351 * 10 ^ 6] := rfl

/-- Exact agreement between `crossBeamRegressor ξ *ᵥ crossBeamParamVec ...` and
`-Ξ ẋ - Λ x - N(x)` in Eq. `\eqref{Sec:CBS}`. -/
theorem crossBeamRhs_eq (ζ₁ ζ₂ ω₁ ω₂ : ℝ) (γ₁ γ₂ : Fin 10 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    (WithLp.toLp 2 (crossBeamRegressor ξ *ᵥ
      (crossBeamParamVec ζ₁ ζ₂ ω₁ ω₂ γ₁ γ₂).ofLp) : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2
        (-(Matrix.diagonal ![2 * ζ₁ * ω₁, 2 * ζ₂ * ω₂] *ᵥ ![ξ (0, 0), ξ (0, 1)]) -
         Matrix.diagonal ![ω₁ ^ 2, ω₂ ^ 2] *ᵥ ![ξ (1, 0), ξ (1, 1)] -
         ![1 / 2 * γ₁ 0 * (ξ (1, 0)) ^ 2 + 1 / 2 * (γ₁ 1 + γ₁ 2) * (ξ (1, 0) * ξ (1, 1)) +
           1 / 2 * γ₁ 3 * (ξ (1, 1)) ^ 2 + 1 / 3 * γ₁ 4 * (ξ (1, 0)) ^ 3 +
           1 / 3 * (γ₁ 5 + γ₁ 6) * (ξ (1, 0) * (ξ (1, 1)) ^ 2) +
           1 / 3 * (γ₁ 7 + γ₁ 8) * ((ξ (1, 0)) ^ 2 * ξ (1, 1)) +
           1 / 3 * γ₁ 9 * (ξ (1, 1)) ^ 3,
           1 / 2 * γ₂ 0 * (ξ (1, 0)) ^ 2 + 1 / 2 * (γ₂ 1 + γ₂ 2) * (ξ (1, 0) * ξ (1, 1)) +
           1 / 2 * γ₂ 3 * (ξ (1, 1)) ^ 2 + 1 / 3 * γ₂ 4 * (ξ (1, 0)) ^ 3 +
           1 / 3 * (γ₂ 5 + γ₂ 6) * (ξ (1, 0) * (ξ (1, 1)) ^ 2) +
           1 / 3 * (γ₂ 7 + γ₂ 8) * ((ξ (1, 0)) ^ 2 * ξ (1, 1)) +
           1 / 3 * γ₂ 9 * (ξ (1, 1)) ^ 3]) := by
  ext i
  fin_cases i
  · simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      crossBeamRegressor_apply, crossBeamParamVec_apply, crossBeamMonomial_apply]
    norm_num
    ring
  · simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      crossBeamRegressor_apply, crossBeamParamVec_apply, crossBeamMonomial_apply]
    norm_num
    ring

private lemma locallyLipschitz_crossBeamMonomial (r : Fin 9) (vIdx x1Idx x2Idx : Fin 2 × Fin 2) :
    LocallyLipschitz (fun ξ : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
      crossBeamMonomial r (ξ vIdx) (ξ x1Idx) (ξ x2Idx)) := by
  have hv := locallyLipschitz_coord vIdx
  have hx1 := locallyLipschitz_coord x1Idx
  have hx2 := locallyLipschitz_coord x2Idx
  fin_cases r <;> simp only [crossBeamMonomial_apply]
  · exact hv
  · exact hx1
  · exact locallyLipschitz_pow_real hx1 2
  · exact locallyLipschitz_mul_real hx1 hx2
  · exact locallyLipschitz_pow_real hx2 2
  · exact locallyLipschitz_pow_real hx1 3
  · exact locallyLipschitz_mul_real hx1 (locallyLipschitz_pow_real hx2 2)
  · exact locallyLipschitz_mul_real (locallyLipschitz_pow_real hx1 2) hx2
  · exact locallyLipschitz_pow_real hx2 3

/-- `Papers.arxiv_2307_09806.crossBeamRegressor` is locally Lipschitz in the `L2Operator` norm. -/
theorem locallyLipschitz_crossBeamRegressor : LocallyLipschitz crossBeamRegressor := by
  refine locallyLipschitz_matrix_of_entries ?_
  rw [Fin.forall_fin_two]
  constructor <;> intro j
  · simp only [crossBeamRegressor_apply, ↓reduceIte]
    split_ifs with h
    · exact locallyLipschitz_crossBeamMonomial ⟨j.1, h⟩ (0, 0) (1, 0) (1, 1)
    · exact LocallyLipschitz.const 0
  · have hne : (1 : Fin 2) ≠ 0 := one_ne_zero
    simp only [crossBeamRegressor_apply, hne, ↓reduceIte]
    split_ifs with h h10
    · exact @locallyLipschitz_coord (Fin 2 × Fin 2) _ (1, 1)
    · exact locallyLipschitz_crossBeamMonomial ⟨j.1 - 9, by omega⟩ (0, 1) (1, 0) (1, 1)
    · exact LocallyLipschitz.const 0

end CrossBeam

/-! ### 3. Cantilever Beam with Tip Mechanism -/

section Cantilever

/-- Mode shape matrix `Φ ∈ ℝ^{4×2}` relating the two modal coordinates to the four physical
deflections in the cantilever beam model `\eqref{Swansea}`. -/
noncomputable def cantileverPhi : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then ![-0.1603, -0.6821] j
    else if i = 1 then ![-1.7748, -4.4598] j
    else if i = 2 then ![-5.9745, 6.1940] j
    else ![-6.1389, 7.0245] j

/-- Definitional unfolding of `Papers.arxiv_2307_09806.cantileverPhi`. -/
theorem cantileverPhi_def :
    cantileverPhi =
      Matrix.of fun i j ↦
        if i = 0 then ![-0.1603, -0.6821] j
        else if i = 1 then ![-1.7748, -4.4598] j
        else if i = 2 then ![-5.9745, 6.1940] j
        else ![-6.1389, 7.0245] j := rfl

/-- Entrywise evaluation of `Papers.arxiv_2307_09806.cantileverPhi`. -/
@[simp, grind =]
theorem cantileverPhi_apply (i : Fin 4) (j : Fin 2) :
    cantileverPhi i j =
      if i = 0 then ![-0.1603, -0.6821] j
      else if i = 1 then ![-1.7748, -4.4598] j
      else if i = 2 then ![-5.9745, 6.1940] j
      else ![-6.1389, 7.0245] j := rfl

/-- Known geometric half-span `a = 0.019` of the cantilever tip mechanism `\eqref{Swansea}`. -/
noncomputable def cantileverA : ℝ := 0.019

/-- Definitional unfolding of `Papers.arxiv_2307_09806.cantileverA`. -/
theorem cantileverA_def : cantileverA = 0.019 := rfl

/-- Effective `2 × 2` input matrix `B` mapping `[u₁, u₂]ᵀ` to `Φᵀ [u₁, u₂, 0, 0]ᵀ` in
`\eqref{Swansea}`. -/
noncomputable def cantileverInputMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ cantileverPhi ⟨j.1, by omega⟩ i

/-- Definitional unfolding of `Papers.arxiv_2307_09806.cantileverInputMatrix`. -/
theorem cantileverInputMatrix_def :
    cantileverInputMatrix = Matrix.of fun i j ↦ cantileverPhi ⟨j.1, by omega⟩ i := rfl

/-- Entrywise evaluation of `Papers.arxiv_2307_09806.cantileverInputMatrix`. -/
@[simp, grind =]
theorem cantileverInputMatrix_apply (i j : Fin 2) :
    cantileverInputMatrix i j = cantileverPhi ⟨j.1, by omega⟩ i := rfl

/-- The `2 × 2` input gain matrix `Papers.arxiv_2307_09806.cantileverInputMatrix` of Eq.
`\eqref{Swansea}` has
nonzero determinant. -/
theorem cantileverInputMatrix_det_ne_zero : cantileverInputMatrix.det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [cantileverInputMatrix_apply, cantileverPhi_apply]
  norm_num

/-- The determinant of `Papers.arxiv_2307_09806.cantileverInputMatrix` is a unit, so the input
gain is invertible. -/
theorem cantileverInputMatrix_isUnit : IsUnit cantileverInputMatrix.det :=
  isUnit_iff_ne_zero.mpr cantileverInputMatrix_det_ne_zero

/-- Scalar geometric nonlinearity `z * (1 / a - 1 / √(a² + z²))` of the tip spring mechanism in
Eq. `\eqref{Swansea}`. -/
noncomputable def cantileverTipForce (a z : ℝ) : ℝ :=
  z * (1 / a - 1 / Real.sqrt (a ^ 2 + z ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2307_09806.cantileverTipForce`. -/
theorem cantileverTipForce_def (a z : ℝ) :
    cantileverTipForce a z = z * (1 / a - 1 / Real.sqrt (a ^ 2 + z ^ 2)) := rfl

/-- Regressor matrix `F(ξ) ∈ ℝ^{2×6}` for the cantilever beam `\eqref{Swansea}` with tip
deflection `x'₄ = Φ_{3,0} x₁ + Φ_{3,1} x₂`. -/
noncomputable def cantileverRegressor (ξ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    Matrix (Fin 2) (Fin 6) ℝ :=
  let x4' := cantileverPhi 3 0 * ξ (1, 0) + cantileverPhi 3 1 * ξ (1, 1)
  Matrix.of fun i j ↦
    if i = 0 then
      ![-(ξ (0, 0)), -(ξ (1, 0)), -cantileverPhi 3 0 * cantileverTipForce cantileverA x4',
        0, 0, 0] j
    else
      ![0, 0, 0, -(ξ (0, 1)), -(ξ (1, 1)),
        -cantileverPhi 3 1 * cantileverTipForce cantileverA x4'] j

/-- Definitional unfolding of `Papers.arxiv_2307_09806.cantileverRegressor`. -/
theorem cantileverRegressor_def (ξ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    cantileverRegressor ξ =
      let x4' := cantileverPhi 3 0 * ξ (1, 0) + cantileverPhi 3 1 * ξ (1, 1)
      Matrix.of fun i j ↦
        if i = 0 then
          ![-(ξ (0, 0)), -(ξ (1, 0)), -cantileverPhi 3 0 * cantileverTipForce cantileverA x4',
            0, 0, 0] j
        else
          ![0, 0, 0, -(ξ (0, 1)), -(ξ (1, 1)),
            -cantileverPhi 3 1 * cantileverTipForce cantileverA x4'] j := rfl

/-- Entrywise evaluation of `Papers.arxiv_2307_09806.cantileverRegressor`. -/
@[simp, grind =]
theorem cantileverRegressor_apply (ξ : EuclideanSpace ℝ (Fin 2 × Fin 2))
    (i : Fin 2) (j : Fin 6) :
    cantileverRegressor ξ i j =
      let x4' := cantileverPhi 3 0 * ξ (1, 0) + cantileverPhi 3 1 * ξ (1, 1)
      if i = 0 then
        ![-(ξ (0, 0)), -(ξ (1, 0)), -cantileverPhi 3 0 * cantileverTipForce cantileverA x4',
          0, 0, 0] j
      else
        ![0, 0, 0, -(ξ (0, 1)), -(ξ (1, 1)),
          -cantileverPhi 3 1 * cantileverTipForce cantileverA x4'] j := rfl

/-- Parameterized unknown vector `θ ∈ ℝ^{6}` for the cantilever beam `\eqref{Swansea}`. -/
noncomputable def cantileverParamVec (ζ₁ ζ₂ ω₁ ω₂ k₀ ℓ₀ : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![2 * ζ₁ * ω₁, ω₁ ^ 2, 2 * k₀ * ℓ₀, 2 * ζ₂ * ω₂, ω₂ ^ 2, 2 * k₀ * ℓ₀]

/-- Definitional unfolding of `Papers.arxiv_2307_09806.cantileverParamVec`. -/
theorem cantileverParamVec_def (ζ₁ ζ₂ ω₁ ω₂ k₀ ℓ₀ : ℝ) :
    cantileverParamVec ζ₁ ζ₂ ω₁ ω₂ k₀ ℓ₀ =
      WithLp.toLp 2 ![2 * ζ₁ * ω₁, ω₁ ^ 2, 2 * k₀ * ℓ₀, 2 * ζ₂ * ω₂, ω₂ ^ 2, 2 * k₀ * ℓ₀] :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2307_09806.cantileverParamVec`. -/
@[simp, grind =]
theorem cantileverParamVec_apply (ζ₁ ζ₂ ω₁ ω₂ k₀ ℓ₀ : ℝ) (j : Fin 6) :
    cantileverParamVec ζ₁ ζ₂ ω₁ ω₂ k₀ ℓ₀ j =
      ![2 * ζ₁ * ω₁, ω₁ ^ 2, 2 * k₀ * ℓ₀, 2 * ζ₂ * ω₂, ω₂ ^ 2, 2 * k₀ * ℓ₀] j := rfl

/-- Benchmark parameter vector `θ ∈ ℝ^{6}` for the cantilever beam `\eqref{Swansea}` at the
numerical values `ζ₁ = ζ₂ = 0.01`, `ω₁ = 67.395`, `ω₂ = 235.783`, `k₀ = 910`, `ℓ₀ = 0.018`. -/
noncomputable def cantileverTheta : EuclideanSpace ℝ (Fin 6) :=
  cantileverParamVec 0.01 0.01 67.395 235.783 910 0.018

/-- Definitional unfolding of `Papers.arxiv_2307_09806.cantileverTheta`. -/
theorem cantileverTheta_def :
    cantileverTheta = cantileverParamVec 0.01 0.01 67.395 235.783 910 0.018 := rfl

/-- Exact agreement between `cantileverRegressor ξ *ᵥ cantileverParamVec ...` and
`-Ξ ẋ - Λ x - Φᵀ [0, 0, 0, 2 k₀ ℓ₀ tipForce(a, x'₄)]ᵀ` in Eq. `\eqref{Swansea}`. -/
theorem cantileverRhs_eq (ζ₁ ζ₂ ω₁ ω₂ k₀ ℓ₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    (WithLp.toLp 2 (cantileverRegressor ξ *ᵥ
      (cantileverParamVec ζ₁ ζ₂ ω₁ ω₂ k₀ ℓ₀).ofLp) : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2
        (-(Matrix.diagonal ![2 * ζ₁ * ω₁, 2 * ζ₂ * ω₂] *ᵥ ![ξ (0, 0), ξ (0, 1)]) -
         Matrix.diagonal ![ω₁ ^ 2, ω₂ ^ 2] *ᵥ ![ξ (1, 0), ξ (1, 1)] -
         cantileverPhiᵀ *ᵥ
           ![0, 0, 0,
             2 * k₀ * ℓ₀ *
               cantileverTipForce cantileverA
                 (cantileverPhi 3 0 * ξ (1, 0) + cantileverPhi 3 1 * ξ (1, 1))]) := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  constructor
  · simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_six,
      Matrix.transpose_apply, cantileverRegressor_apply, cantileverParamVec_apply, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have hne : (1 : Fin 2) ≠ 0 := one_ne_zero
    simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_six,
      Matrix.transpose_apply, cantileverRegressor_apply, cantileverParamVec_apply,
      hne, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- The Euclidean norm of `Papers.arxiv_2307_09806.cantileverTheta` approximates the paper's
`5.578 × 10⁴` within `5`:
`|‖cantileverTheta‖ - 55780| ≤ 5`. -/
theorem cantileverTheta_norm_sq_approx : |‖cantileverTheta‖ - 55780| ≤ 5 := by
  have hsq : ‖cantileverTheta‖ ^ 2 =
      (2 * 0.01 * 67.395 : ℝ) ^ 2 + (67.395 : ℝ) ^ 4 + (2 * 910 * 0.018 : ℝ) ^ 2 +
        (2 * 0.01 * 235.783 : ℝ) ^ 2 + (235.783 : ℝ) ^ 4 + (2 * 910 * 0.018 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [cantileverTheta_def, cantileverParamVec_apply, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  have hlo_sq : (55775 : ℝ) ^ 2 ≤ ‖cantileverTheta‖ ^ 2 := by rw [hsq]; norm_num
  have hhi_sq : ‖cantileverTheta‖ ^ 2 ≤ (55785 : ℝ) ^ 2 := by rw [hsq]; norm_num
  have hnorm_nn : 0 ≤ ‖cantileverTheta‖ := norm_nonneg _
  have hlo : (55775 : ℝ) ≤ ‖cantileverTheta‖ := by nlinarith
  have hhi : ‖cantileverTheta‖ ≤ (55785 : ℝ) := by nlinarith
  rw [abs_le]
  constructor <;> linarith

private lemma sqrt_sq_add_lipschitzWith_one (a : ℝ) :
    LipschitzWith 1 (fun z : ℝ ↦ Real.sqrt (a ^ 2 + z ^ 2)) := by
  refine LipschitzWith.mk_one fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  set r₁ := Real.sqrt (a ^ 2 + z₁ ^ 2)
  set r₂ := Real.sqrt (a ^ 2 + z₂ ^ 2)
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = a ^ 2 + z₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = a ^ 2 + z₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hz₁_le : |z₁| ≤ r₁ := by
    refine le_of_sq_le_sq ?_ hr₁_nn
    rw [sq_abs, hr₁_sq]
    linarith [sq_nonneg a]
  have hz₂_le : |z₂| ≤ r₂ := by
    refine le_of_sq_le_sq ?_ hr₂_nn
    rw [sq_abs, hr₂_sq]
    linarith [sq_nonneg a]
  rcases eq_or_lt_of_le (add_nonneg hr₁_nn hr₂_nn) with hsum0 | hsum_pos
  · have hr₁0 : r₁ = 0 := by linarith
    have hr₂0 : r₂ = 0 := by linarith
    have hz₁0 : z₁ = 0 := abs_nonpos_iff.mp (hz₁_le.trans_eq hr₁0)
    have hz₂0 : z₂ = 0 := abs_nonpos_iff.mp (hz₂_le.trans_eq hr₂0)
    simp [hr₁0, hr₂0, hz₁0, hz₂0]
  · have hprod : |r₁ - r₂| * (r₁ + r₂) ≤ |z₁ - z₂| * (r₁ + r₂) := by
      have hid : (r₁ - r₂) * (r₁ + r₂) = (z₁ - z₂) * (z₁ + z₂) := by linarith [hr₁_sq, hr₂_sq]
      calc |r₁ - r₂| * (r₁ + r₂)
        _ = |r₁ - r₂| * |r₁ + r₂| := by rw [abs_of_pos hsum_pos]
        _ = |(r₁ - r₂) * (r₁ + r₂)| := (abs_mul _ _).symm
        _ = |(z₁ - z₂) * (z₁ + z₂)| := by rw [hid]
        _ = |z₁ - z₂| * |z₁ + z₂| := abs_mul _ _
        _ ≤ |z₁ - z₂| * (|z₁| + |z₂|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |z₁ - z₂| * (r₁ + r₂) :=
            mul_le_mul_of_nonneg_left (add_le_add hz₁_le hz₂_le) (abs_nonneg _)
    exact le_of_mul_le_mul_right hprod hsum_pos

/-- For `a ≠ 0`, `Papers.arxiv_2307_09806.cantileverTipForce a` is globally Lipschitz with
constant `3 / |a|`. -/
theorem lipschitzWith_cantileverTipForce {a : ℝ} (ha : a ≠ 0) :
    LipschitzWith (Real.toNNReal (3 / |a|)) (cantileverTipForce a) := by
  refine LipschitzWith.of_dist_le' fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, cantileverTipForce_def, cantileverTipForce_def]
  set r₁ := Real.sqrt (a ^ 2 + z₁ ^ 2)
  set r₂ := Real.sqrt (a ^ 2 + z₂ ^ 2)
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hr₁_ge : |a| ≤ r₁ := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg z₁]
  have hr₂_ge : |a| ≤ r₂ := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg z₂]
  have hr₁_pos : 0 < r₁ := ha_pos.trans_le hr₁_ge
  have hr₂_pos : 0 < r₂ := ha_pos.trans_le hr₂_ge
  have hz₂_le : |z₂| ≤ r₂ := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg a]
  have hunit₂ : |z₂ / r₂| ≤ 1 := by
    rw [abs_div, abs_of_pos hr₂_pos]
    exact (div_le_one hr₂_pos).mpr hz₂_le
  have hsqrt_lip : |r₂ - r₁| ≤ |z₁ - z₂| := by
    have h := (sqrt_sq_add_lipschitzWith_one a).dist_le_mul z₁ z₂
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm] using h
  have hdiv : |z₁ / r₁ - z₂ / r₂| ≤ (2 / |a|) * |z₁ - z₂| := by
    have hid : z₁ / r₁ - z₂ / r₂ = (z₁ - z₂) / r₁ + (z₂ / r₂) * ((r₂ - r₁) / r₁) := by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']
      ring
    rw [hid]
    calc |(z₁ - z₂) / r₁ + (z₂ / r₂) * ((r₂ - r₁) / r₁)|
      _ ≤ |(z₁ - z₂) / r₁| + |(z₂ / r₂) * ((r₂ - r₁) / r₁)| := abs_add_le _ _
      _ = |z₁ - z₂| / r₁ + |z₂ / r₂| * (|r₂ - r₁| / r₁) := by
          have ha1 : |(z₁ - z₂) / r₁| = |z₁ - z₂| / r₁ := by rw [abs_div, abs_of_pos hr₁_pos]
          have ha2 : |(r₂ - r₁) / r₁| = |r₂ - r₁| / r₁ := by rw [abs_div, abs_of_pos hr₁_pos]
          rw [ha1, abs_mul, ha2]
      _ ≤ |z₁ - z₂| / |a| + 1 * (|z₁ - z₂| / |a|) := by
          gcongr
      _ = (2 / |a|) * |z₁ - z₂| := by ring
  have hsplit : z₁ * (1 / a - 1 / r₁) - z₂ * (1 / a - 1 / r₂) =
      (1 / a) * (z₁ - z₂) - (z₁ / r₁ - z₂ / r₂) := by
    ring
  rw [hsplit]
  calc |(1 / a) * (z₁ - z₂) - (z₁ / r₁ - z₂ / r₂)|
    _ ≤ |(1 / a) * (z₁ - z₂)| + |z₁ / r₁ - z₂ / r₂| := abs_sub _ _
    _ = (1 / |a|) * |z₁ - z₂| + |z₁ / r₁ - z₂ / r₂| := by
        rw [abs_mul, one_div, abs_inv, one_div]
    _ ≤ (1 / |a|) * |z₁ - z₂| + (2 / |a|) * |z₁ - z₂| := add_le_add le_rfl hdiv
    _ = (3 / |a|) * |z₁ - z₂| := by ring

/-- `Papers.arxiv_2307_09806.cantileverRegressor` is locally Lipschitz in the `L2Operator` norm.
-/
theorem locallyLipschitz_cantileverRegressor : LocallyLipschitz cantileverRegressor := by
  have htip_arg : LocallyLipschitz (fun ξ : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
      cantileverPhi 3 0 * ξ (1, 0) + cantileverPhi 3 1 * ξ (1, 1)) :=
    (locallyLipschitz_const_mul_real _ (locallyLipschitz_coord (1, (0 : Fin 2)))).add
      (locallyLipschitz_const_mul_real _ (locallyLipschitz_coord (1, (1 : Fin 2))))
  have ha_ne : cantileverA ≠ 0 := by rw [cantileverA_def]; norm_num
  have htip : LocallyLipschitz (fun ξ : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
      cantileverTipForce cantileverA
        (cantileverPhi 3 0 * ξ (1, 0) + cantileverPhi 3 1 * ξ (1, 1))) :=
    (lipschitzWith_cantileverTipForce ha_ne).locallyLipschitz.comp htip_arg
  refine locallyLipschitz_matrix_of_entries ?_
  rw [Fin.forall_fin_two]
  constructor <;> intro j
  · fin_cases j <;> simp only [cantileverRegressor_apply, ↓reduceIte]
    · exact (locallyLipschitz_coord (0, (0 : Fin 2))).neg
    · exact (locallyLipschitz_coord (1, (0 : Fin 2))).neg
    · exact locallyLipschitz_const_mul_real _ htip
    · exact LocallyLipschitz.const 0
    · exact LocallyLipschitz.const 0
    · exact LocallyLipschitz.const 0
  · have hne : (1 : Fin 2) ≠ 0 := one_ne_zero
    fin_cases j <;> simp only [cantileverRegressor_apply, hne, ↓reduceIte]
    · exact LocallyLipschitz.const 0
    · exact LocallyLipschitz.const 0
    · exact LocallyLipschitz.const 0
    · exact (locallyLipschitz_coord (0, (1 : Fin 2))).neg
    · exact (locallyLipschitz_coord (1, (1 : Fin 2))).neg
    · exact locallyLipschitz_const_mul_real _ htip

end Cantilever

end Papers.arxiv_2307_09806
